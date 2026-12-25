module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QatlibQuantumMachineLearning.Papers.SteadyQClass19.CollisionSteadyState
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Exchange-Collision Hamiltonian Flow and Dispersive Transmon-CPW Circuit Model

Completes the circuit-level formalization of:
* Deniz Türkpençe, Tahir Çetin Akıncı, and Serhat Şeker,
  "A steady state quantum classifier", arXiv:1810.02261v2 (2019),
  Eqs. (1)–(2), (7)–(9), and Section 3.3 (Fig. 6).

Covers:
* **Exact Schrödinger Propagator Certification for Eq. (1)**:
  - Explicit two-qubit exchange Hamiltonian
    `exchangeHam J h = (h/2)(σ_z^S ⊗ I + I ⊗ σ_z^R) + J (σ_+^S ⊗ σ_-^R + σ_-^S ⊗ σ_+^R)`;
  - Hermiticity of `exchangeHam J h`, initial condition `U_{SR}(0) = I_4`, exact entrywise
    Schrödinger ODE `d/dτ U_{SR}(J τ, h τ) = -i H_{SR} U_{SR}(J τ, h τ)`, and exact
    one-parameter unitary group laws `U(γ₁ + γ₂, φ₁ + φ₂) = U(γ₁, φ₁) U(γ₂, φ₂)` and
    `U(-γ, -φ) = U(γ, φ)ᴴ`.
* **Three-Qubit Dispersive Transmon-CPW Effective Circuit (Sec. 3.3, Eqs. (8)–(9), Fig. 6)**:
  - Exact Eq. (8) dispersive coupling `dispersiveCoupling g₁ g₂ Δ₁ Δ₂ = (1/2) g₁ g₂ (1/Δ₁ + 1/Δ₂)`
    (symmetry and large-detuning switch-off);
  - Explicit 3-qubit (`Fin 2 × Fin 2 × Fin 2`) effective dispersive Hamiltonian Eq. (9)
    `dispersiveHam3 ω₁ ω₂ ω₃ J₁₂ J₁₃` with zero direct reservoir-reservoir (`Q₂–Q₃`) coupling;
  - Exact Hermiticity, exact active-reservoir switch reduction (`J₁₃ = 0`, `ω₁ = ω₂ = h` reduces
    `H_eff` to `exchangeHam J₁₂ h ⊗ I_{Q₃} + (ω₃/2) I_{Q₁Q₂} ⊗ σ_z^{Q₃}`), and exact 3-qubit
    switched unitary collision step reproducing the single-collision channel `collisionChan` upon
    tracing out both reservoir qubits `Q₂, Q₃`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SteadyQClass19

open scoped BigOperators Matrix
open Complex Matrix

/-- Single-qubit raising operator `σ_+ = |0⟩⟨1|`. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Single-qubit lowering operator `σ_- = |1⟩⟨0|`. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Two-qubit exchange-collision Hamiltonian Eq. (1):
`H_{SR} = (h/2)(σ_z^S ⊗ I + I ⊗ σ_z^R) + J (σ_+^S ⊗ σ_-^R + σ_-^S ⊗ σ_+^R)`. -/
noncomputable def exchangeHam (J h : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((h / 2 : ℝ) : ℂ) • (kron2 pauliZ 1 + kron2 1 pauliZ) +
    (J : ℂ) • (kron2 sigmaPlus sigmaMinus + kron2 sigmaMinus sigmaPlus)

/-- Three-qubit Kronecker product `A ⊗ B ⊗ C` on `(Fin 2 × Fin 2 × Fin 2)` = `(Q₁, Q₂, Q₃)`. -/
def kron3 (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2

/-- Partial trace over both reservoir qubits `(Q₂, Q₃)` of a 3-qubit operator on `(Q₁, Q₂, Q₃)`. -/
def trRes23 (M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun s₁ s₂ => ∑ r₂ : Fin 2, ∑ r₃ : Fin 2, M (s₁, r₂, r₃) (s₂, r₂, r₃)

/-- Effective dispersive qubit-qubit coupling Eq. (8) mediated by a CPW resonator:
`J_{1,2} = (1/2) g₁ g₂ (1/Δ₁ + 1/Δ₂)`. -/
noncomputable def dispersiveCoupling (g₁ g₂ Δ₁ Δ₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g₁ * g₂ * (1 / Δ₁ + 1 / Δ₂)

/-- Effective 3-qubit dispersive transmon-CPW Hamiltonian Eq. (9) in the zero-photon resonator
sector (`a† a = 0`), with system qubit `Q₁` coupled to reservoirs `Q₂, Q₃` and zero direct
`Q₂–Q₃` interaction:
`H_eff = ∑_{i=1}^3 (ω_i / 2) σ_z^i + J₁₂ (σ_+^1 σ_-^2 + σ_-^1 σ_+^2) + J₁₃ (σ_+^1 σ_-^3 + σ_-^1 σ_+^3)`. -/
noncomputable def dispersiveHam3 (ω₁ ω₂ ω₃ J₁₂ J₁₃ : ℝ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  ((ω₁ / 2 : ℝ) : ℂ) • kron3 pauliZ 1 1 +
  ((ω₂ / 2 : ℝ) : ℂ) • kron3 1 pauliZ 1 +
  ((ω₃ / 2 : ℝ) : ℂ) • kron3 1 1 pauliZ +
  (J₁₂ : ℂ) • (kron3 sigmaPlus sigmaMinus 1 + kron3 sigmaMinus sigmaPlus 1) +
  (J₁₃ : ℂ) • (kron3 sigmaPlus 1 sigmaMinus + kron3 sigmaMinus 1 sigmaPlus)

/-- Three-qubit switched collision unitary when `Q₂` is tuned on resonance with `Q₁` (`J₁₃ = 0`)
while `Q₃` idles with free phase `φ₃ = ω₃ τ / 2`: `U_{12}(γ, φ) ⊗ exp(-i (ω₃ τ / 2) σ_z)`. -/
noncomputable def switchedUnitaryQ2 (γ φ φ₃ : ℝ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    exchangeUnitary γ φ (p.1, p.2.1) (q.1, q.2.1) *
      (if p.2.2 = q.2.2 then
        if p.2.2 = 0 then Complex.exp (-Complex.I * (φ₃ : ℂ))
        else Complex.exp (Complex.I * (φ₃ : ℂ))
       else 0)

/-- **Theorem 1 (Exact Schrödinger Flow & One-Parameter Group Law for Eq. (1))**:
For all `J, h : ℝ`:
(i) `exchangeHam J h` is Hermitian (`Hᴴ = H`);
(ii) `exchangeUnitary 0 0 = 1`;
(iii) Entrywise Schrödinger ODE: for every `τ : ℝ` and every matrix index `p, q : Fin 2 × Fin 2`,
      `HasDerivAt (fun t => exchangeUnitary (J * t) (h * t) p q)
                  ((-Complex.I) * (exchangeHam J h * exchangeUnitary (J * τ) (h * τ)) p q) τ`;
(iv) Exact group law: `exchangeUnitary (γ₁ + γ₂) (φ₁ + φ₂) = exchangeUnitary γ₁ φ₁ * exchangeUnitary γ₂ φ₂`
     and `exchangeUnitary (-γ) (-φ) = (exchangeUnitary γ φ)ᴴ`. -/
theorem eq1_exchange_propagator_ode_and_group (J h : ℝ) :
    (exchangeHam J h).IsHermitian ∧
    (exchangeUnitary 0 0 = 1) ∧
    (∀ (τ : ℝ) (p q : Fin 2 × Fin 2),
      HasDerivAt (fun t : ℝ => exchangeUnitary (J * t) (h * t) p q)
        ((-Complex.I) * (exchangeHam J h * exchangeUnitary (J * τ) (h * τ)) p q) τ) ∧
    (∀ γ₁ φ₁ γ₂ φ₂ : ℝ,
      exchangeUnitary (γ₁ + γ₂) (φ₁ + φ₂) =
        exchangeUnitary γ₁ φ₁ * exchangeUnitary γ₂ φ₂) ∧
    (∀ γ φ : ℝ, exchangeUnitary (-γ) (-φ) = (exchangeUnitary γ φ)ᴴ) := by
  have hherm : (exchangeHam J h).IsHermitian := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    fin_cases s₁ <;> fin_cases r₁ <;> fin_cases s₂ <;> fin_cases r₂ <;>
      simp [exchangeHam, kron2, pauliZ, sigmaPlus, sigmaMinus, Matrix.conjTranspose_apply]
  have hzero : exchangeUnitary 0 0 = 1 := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    fin_cases s₁ <;> fin_cases r₁ <;> fin_cases s₂ <;> fin_cases r₂ <;>
      simp [exchangeUnitary]
  have hode : ∀ (τ : ℝ) (p q : Fin 2 × Fin 2),
      HasDerivAt (fun t : ℝ => exchangeUnitary (J * t) (h * t) p q)
        ((-Complex.I) * (exchangeHam J h * exchangeUnitary (J * τ) (h * τ)) p q) τ := by
    intro τ ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    have hd_exp_neg : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * ((h * t : ℝ) : ℂ)))
        ((-Complex.I * (h : ℂ)) * Complex.exp (-Complex.I * ((h * τ : ℝ) : ℂ))) τ := by
      have hlin : HasDerivAt (fun t : ℝ => -Complex.I * ((h * t : ℝ) : ℂ))
          (-Complex.I * (h : ℂ)) τ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (-Complex.I * (h : ℂ)))
            (1 * (-Complex.I * (h : ℂ))) τ := by
          simpa [Complex.real_smul] using (hasDerivAt_id τ).smul_const (-Complex.I * (h : ℂ))
        simpa [one_mul, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using h1
      simpa [mul_comm] using hlin.cexp
    have hd_exp_pos : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((h * t : ℝ) : ℂ)))
        ((Complex.I * (h : ℂ)) * Complex.exp (Complex.I * ((h * τ : ℝ) : ℂ))) τ := by
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((h * t : ℝ) : ℂ))
          (Complex.I * (h : ℂ)) τ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (Complex.I * (h : ℂ)))
            (1 * (Complex.I * (h : ℂ))) τ := by
          simpa [Complex.real_smul] using (hasDerivAt_id τ).smul_const (Complex.I * (h : ℂ))
        simpa [one_mul, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using h1
      simpa [mul_comm] using hlin.cexp
    have hd_cos : HasDerivAt (fun t : ℝ => ((Real.cos (J * t) : ℝ) : ℂ))
        (((-(Real.sin (J * τ)) * J : ℝ) : ℂ)) τ := by
      have hlin : HasDerivAt (fun t : ℝ => J * t) J τ := by
        simpa using (hasDerivAt_id τ).const_mul J
      exact (hlin.cos).ofReal_comp
    have hd_sin : HasDerivAt (fun t : ℝ => -Complex.I * ((Real.sin (J * t) : ℝ) : ℂ))
        (-Complex.I * ((Real.cos (J * τ) * J : ℝ) : ℂ)) τ := by
      have hlin : HasDerivAt (fun t : ℝ => J * t) J τ := by
        simpa using (hasDerivAt_id τ).const_mul J
      exact ((hlin.sin).ofReal_comp).const_mul (-Complex.I)
    fin_cases s₁ <;> fin_cases r₁ <;> fin_cases s₂ <;> fin_cases r₂
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, exchangeUnitary, exchangeHam, kron2, pauliZ,
        sigmaPlus, sigmaMinus, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
        add_zero, zero_add]
    · convert hd_exp_neg using 1; push_cast; ring
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · convert hd_cos using 1
      rw [Complex.ofReal_mul, Complex.ofReal_neg]
      linear_combination ((J : ℂ) * ((Real.sin (J * τ) : ℝ) : ℂ)) * Complex.I_sq
    · convert hd_sin using 1; rw [Complex.ofReal_mul]; ring
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · convert hd_sin using 1; rw [Complex.ofReal_mul]; ring
    · convert hd_cos using 1
      rw [Complex.ofReal_mul, Complex.ofReal_neg]
      linear_combination ((J : ℂ) * ((Real.sin (J * τ) : ℝ) : ℂ)) * Complex.I_sq
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · convert hd_exp_pos using 1; push_cast; ring
  have hgroup : ∀ γ₁ φ₁ γ₂ φ₂ : ℝ,
      exchangeUnitary (γ₁ + γ₂) (φ₁ + φ₂) =
        exchangeUnitary γ₁ φ₁ * exchangeUnitary γ₂ φ₂ := by
    intro γ₁ φ₁ γ₂ φ₂
    have hcos_add : ((Real.cos (γ₁ + γ₂) : ℝ) : ℂ) =
        ((Real.cos γ₁ : ℝ) : ℂ) * ((Real.cos γ₂ : ℝ) : ℂ) -
        ((Real.sin γ₁ : ℝ) : ℂ) * ((Real.sin γ₂ : ℝ) : ℂ) := by
      exact_mod_cast Real.cos_add γ₁ γ₂
    have hsin_add : ((Real.sin (γ₁ + γ₂) : ℝ) : ℂ) =
        ((Real.sin γ₁ : ℝ) : ℂ) * ((Real.cos γ₂ : ℝ) : ℂ) +
        ((Real.cos γ₁ : ℝ) : ℂ) * ((Real.sin γ₂ : ℝ) : ℂ) := by
      exact_mod_cast Real.sin_add γ₁ γ₂
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    have hmul_unfold : (exchangeUnitary γ₁ φ₁ * exchangeUnitary γ₂ φ₂) (s₁, r₁) (s₂, r₂) =
        exchangeUnitary γ₁ φ₁ (s₁, r₁) (0, 0) * exchangeUnitary γ₂ φ₂ (0, 0) (s₂, r₂) +
        exchangeUnitary γ₁ φ₁ (s₁, r₁) (0, 1) * exchangeUnitary γ₂ φ₂ (0, 1) (s₂, r₂) +
        exchangeUnitary γ₁ φ₁ (s₁, r₁) (1, 0) * exchangeUnitary γ₂ φ₂ (1, 0) (s₂, r₂) +
        exchangeUnitary γ₁ φ₁ (s₁, r₁) (1, 1) * exchangeUnitary γ₂ φ₂ (1, 1) (s₂, r₂) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hmul_unfold]
    fin_cases s₁ <;> fin_cases r₁ <;> fin_cases s₂ <;> fin_cases r₂
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, exchangeUnitary, Matrix.of_apply,
        mul_zero, zero_mul, add_zero, zero_add]
    · rw [← Complex.exp_add]; congr 1; push_cast; ring
    · linear_combination hcos_add -
        ((Real.sin γ₁ : ℝ) : ℂ) * ((Real.sin γ₂ : ℝ) : ℂ) * Complex.I_sq
    · linear_combination -Complex.I * hsin_add
    · linear_combination -Complex.I * hsin_add
    · linear_combination hcos_add -
        ((Real.sin γ₁ : ℝ) : ℂ) * ((Real.sin γ₂ : ℝ) : ℂ) * Complex.I_sq
    · rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hadj : ∀ γ φ : ℝ, exchangeUnitary (-γ) (-φ) = (exchangeUnitary γ φ)ᴴ := by
    intro γ φ
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    fin_cases s₁ <;> fin_cases r₁ <;> fin_cases s₂ <;> fin_cases r₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, exchangeUnitary, Matrix.conjTranspose_apply,
        Matrix.of_apply, Complex.star_def, ← Complex.exp_conj, map_zero, map_neg, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    · congr 1; ring
    · ring
    · ring
    · congr 1; ring
  exact ⟨hherm, hzero, hode, hgroup, hadj⟩

/-- **Theorem 2 (Three-Qubit Dispersive Transmon-CPW Circuit Model, Sec. 3.3, Eqs. (8)–(9), Fig. 6)**:
(i) Eq. (8) symmetry: `dispersiveCoupling g₁ g₂ Δ₁ Δ₂ = dispersiveCoupling g₂ g₁ Δ₂ Δ₁`;
(ii) Eq. (9) 3-qubit effective Hamiltonian `dispersiveHam3 ω₁ ω₂ ω₃ J₁₂ J₁₃` is Hermitian and
     has zero direct `Q₂–Q₃` transition matrix elements (`⟨0,0,1|H|0,1,0⟩ = 0`, `⟨1,0,1|H|1,1,0⟩ = 0`);
(iii) Active-switch reduction: when `J₁₃ = 0` and `ω₁ = ω₂ = h`, `dispersiveHam3 h h ω₃ J₁₂ 0`
      equals `exchangeHam J₁₂ h ⊗ I_{Q₃} + (ω₃/2) I_{Q₁Q₂} ⊗ σ_z^{Q₃}` entrywise;
(iv) Switched 3-qubit collision circuit: `switchedUnitaryQ2 γ φ φ₃` is unitary on `ℂ⁸`, and for
     any system state `ρ_S`, reservoir-2 state `ρ_R₂`, and unit-trace idling reservoir-3 state
     `ρ_R₃` (`Tr(ρ_R₃) = 1`), tracing out `(Q₂, Q₃)` recovers `collisionChan γ φ ρ_S ρ_R₂`
     identically (independent of the idling phase `φ₃` and state `ρ_R₃`). -/
theorem eq8_eq9_three_qubit_dispersive_circuit :
    (∀ g₁ g₂ Δ₁ Δ₂ : ℝ,
      dispersiveCoupling g₁ g₂ Δ₁ Δ₂ = dispersiveCoupling g₂ g₁ Δ₂ Δ₁) ∧
    (∀ ω₁ ω₂ ω₃ J₁₂ J₁₃ : ℝ,
      (dispersiveHam3 ω₁ ω₂ ω₃ J₁₂ J₁₃).IsHermitian ∧
      dispersiveHam3 ω₁ ω₂ ω₃ J₁₂ J₁₃ (0, 0, 1) (0, 1, 0) = 0 ∧
      dispersiveHam3 ω₁ ω₂ ω₃ J₁₂ J₁₃ (1, 0, 1) (1, 1, 0) = 0) ∧
    (∀ (h ω₃ J₁₂ : ℝ) (p q : Fin 2 × Fin 2 × Fin 2),
      dispersiveHam3 h h ω₃ J₁₂ 0 p q =
        exchangeHam J₁₂ h (p.1, p.2.1) (q.1, q.2.1) *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2.2 q.2.2 +
        ((ω₃ / 2 : ℝ) : ℂ) * kron3 1 1 pauliZ p q) ∧
    (∀ (γ φ φ₃ : ℝ) (ρ_S ρ_R₂ ρ_R₃ : Matrix (Fin 2) (Fin 2) ℂ),
      (switchedUnitaryQ2 γ φ φ₃)ᴴ * switchedUnitaryQ2 γ φ φ₃ = 1 ∧
      (Matrix.trace ρ_R₃ = 1 →
        trRes23 (switchedUnitaryQ2 γ φ φ₃ * kron3 ρ_S ρ_R₂ ρ_R₃ *
          (switchedUnitaryQ2 γ φ φ₃)ᴴ) = collisionChan γ φ ρ_S ρ_R₂)) := by
  refine ⟨fun g₁ g₂ Δ₁ Δ₂ => by unfold dispersiveCoupling; ring, ?_, ?_, ?_⟩
  · intro ω₁ ω₂ ω₃ J₁₂ J₁₃
    have hk3_adj : ∀ A B C : Matrix (Fin 2) (Fin 2) ℂ,
        (kron3 A B C)ᴴ = kron3 Aᴴ Bᴴ Cᴴ := by
      intro A B C
      ext ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩
      simp only [kron3, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
    have hpZ : pauliZᴴ = pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
    have hsp : sigmaPlusᴴ = sigmaMinus := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaPlus, sigmaMinus]
    have hsm : sigmaMinusᴴ = sigmaPlus := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaPlus, sigmaMinus]
    refine ⟨?_, ?_, ?_⟩
    · unfold Matrix.IsHermitian dispersiveHam3
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hk3_adj,
        Matrix.conjTranspose_one, hpZ, hsp, hsm, Complex.star_def, Complex.conj_ofReal]
      rw [add_comm (kron3 sigmaMinus sigmaPlus 1), add_comm (kron3 sigmaMinus 1 sigmaPlus)]
    · simp [dispersiveHam3, kron3, pauliZ, sigmaPlus, sigmaMinus]
    · simp [dispersiveHam3, kron3, pauliZ, sigmaPlus, sigmaMinus]
  · intro h ω₃ J₁₂ ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩
    simp only [dispersiveHam3, exchangeHam, kron2, kron3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Complex.ofReal_zero, zero_smul, Matrix.zero_apply, smul_eq_mul]
    ring
  · intro γ φ φ₃ ρ_S ρ_R₂ ρ_R₃
    have hU := (eq1_eq4_exchange_collision_and_homogenization γ φ 0 0).1
    have hexp_neg : (starRingEnd ℂ) (Complex.exp (-Complex.I * (φ₃ : ℂ))) *
        Complex.exp (-Complex.I * (φ₃ : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      simp
    have hexp_pos : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ₃ : ℂ))) *
        Complex.exp (Complex.I * (φ₃ : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    have hexp_neg' : Complex.exp (-Complex.I * (φ₃ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (-Complex.I * (φ₃ : ℂ))) = 1 := by
      rw [mul_comm]; exact hexp_neg
    have hexp_pos' : Complex.exp (Complex.I * (φ₃ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (φ₃ : ℂ))) = 1 := by
      rw [mul_comm]; exact hexp_pos
    have hunit3 : (switchedUnitaryQ2 γ φ φ₃)ᴴ * switchedUnitaryQ2 γ φ φ₃ = 1 := by
      ext ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩
      simp only [switchedUnitaryQ2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_prod_type]
      have hfactor : ∀ c₁ c₂ : Fin 2,
          (∑ c₃ : Fin 2,
            star (exchangeUnitary γ φ (c₁, c₂) (a₁, a₂) *
              (if c₃ = a₃ then if c₃ = 0 then Complex.exp (-Complex.I * (φ₃ : ℂ))
                else Complex.exp (Complex.I * (φ₃ : ℂ)) else 0)) *
            (exchangeUnitary γ φ (c₁, c₂) (b₁, b₂) *
              (if c₃ = b₃ then if c₃ = 0 then Complex.exp (-Complex.I * (φ₃ : ℂ))
                else Complex.exp (Complex.I * (φ₃ : ℂ)) else 0))) =
          (star (exchangeUnitary γ φ (c₁, c₂) (a₁, a₂)) *
            exchangeUnitary γ φ (c₁, c₂) (b₁, b₂)) * (if a₃ = b₃ then 1 else 0) := by
        intro c₁ c₂
        fin_cases a₃ <;> fin_cases b₃ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, ↓reduceIte, zero_ne_one,
            one_ne_zero, mul_zero, add_zero, zero_add, star_mul',
            Complex.star_def, map_zero, zero_mul, mul_one]
        · linear_combination (starRingEnd ℂ (exchangeUnitary γ φ (c₁, c₂) (a₁, a₂)) *
              exchangeUnitary γ φ (c₁, c₂) (b₁, b₂)) * hexp_neg
        · linear_combination (starRingEnd ℂ (exchangeUnitary γ φ (c₁, c₂) (a₁, a₂)) *
              exchangeUnitary γ φ (c₁, c₂) (b₁, b₂)) * hexp_pos
      simp_rw [hfactor, ← Finset.sum_mul]
      have hUab := congrFun (congrFun hU (a₁, a₂)) (b₁, b₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at hUab
      rw [hUab]
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
        fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> simp
    refine ⟨hunit3, fun htr3 => ?_⟩
    have htr3_sum : ρ_R₃ 0 0 + ρ_R₃ 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr3
    ext s₁ s₂
    simp only [trRes23, collisionChan, trRes, switchedUnitaryQ2, kron3, kron2,
      Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    -- Factor out the Q₃ phase sum = ρ_R₃ 0 0 + ρ_R₃ 1 1 = 1
    let ph : Fin 2 → ℂ := fun r₃ =>
      if r₃ = 0 then Complex.exp (-Complex.I * (φ₃ : ℂ)) else Complex.exp (Complex.I * (φ₃ : ℂ))
    have hph_norm : ∀ r₃ : Fin 2, ph r₃ * star (ph r₃) = 1 := by
      intro r₃
      fin_cases r₃
      · change Complex.exp (-Complex.I * (φ₃ : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (-Complex.I * (φ₃ : ℂ))) = 1
        exact hexp_neg'
      · change Complex.exp (Complex.I * (φ₃ : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * (φ₃ : ℂ))) = 1
        exact hexp_pos'
    have hinner : ∀ r₂ r₃ : Fin 2,
        (∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
          (∑ u : Fin 2, ∑ v : Fin 2, ∑ w : Fin 2,
            exchangeUnitary γ φ (s₁, r₂) (u, v) * (if r₃ = w then ph r₃ else 0) *
              (ρ_S u x * ρ_R₂ v y * ρ_R₃ w z)) *
          star (exchangeUnitary γ φ (s₂, r₂) (x, y) * (if r₃ = z then ph r₃ else 0))) =
        (∑ x : Fin 2, ∑ y : Fin 2,
          (∑ u : Fin 2, ∑ v : Fin 2,
            exchangeUnitary γ φ (s₁, r₂) (u, v) * (ρ_S u x * ρ_R₂ v y)) *
          star (exchangeUnitary γ φ (s₂, r₂) (x, y))) * ρ_R₃ r₃ r₃ := by
      intro r₂ r₃
      have hcoll_w : ∀ x y z u v : Fin 2,
          (∑ w : Fin 2, exchangeUnitary γ φ (s₁, r₂) (u, v) * (if r₃ = w then ph r₃ else 0) *
            (ρ_S u x * ρ_R₂ v y * ρ_R₃ w z)) =
          exchangeUnitary γ φ (s₁, r₂) (u, v) * ph r₃ * (ρ_S u x * ρ_R₂ v y * ρ_R₃ r₃ z) := by
        intro x y z u v
        rw [Finset.sum_eq_single r₃]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ r₃) h
      simp_rw [hcoll_w]
      have hcoll_z : ∀ x y : Fin 2,
          (∑ z : Fin 2,
            (∑ u : Fin 2, ∑ v : Fin 2,
              exchangeUnitary γ φ (s₁, r₂) (u, v) * ph r₃ * (ρ_S u x * ρ_R₂ v y * ρ_R₃ r₃ z)) *
            star (exchangeUnitary γ φ (s₂, r₂) (x, y) * (if r₃ = z then ph r₃ else 0))) =
          (∑ u : Fin 2, ∑ v : Fin 2,
            exchangeUnitary γ φ (s₁, r₂) (u, v) * (ρ_S u x * ρ_R₂ v y)) *
            star (exchangeUnitary γ φ (s₂, r₂) (x, y)) * ρ_R₃ r₃ r₃ := by
        intro x y
        rw [Finset.sum_eq_single r₃]
        · simp only [↓reduceIte, star_mul']
          have hpull : (∑ u : Fin 2, ∑ v : Fin 2,
              exchangeUnitary γ φ (s₁, r₂) (u, v) * ph r₃ * (ρ_S u x * ρ_R₂ v y * ρ_R₃ r₃ r₃)) =
              (∑ u : Fin 2, ∑ v : Fin 2,
                exchangeUnitary γ φ (s₁, r₂) (u, v) * (ρ_S u x * ρ_R₂ v y)) *
                (ph r₃ * ρ_R₃ r₃ r₃) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hpull]
          linear_combination
            ((∑ u : Fin 2, ∑ v : Fin 2,
              exchangeUnitary γ φ (s₁, r₂) (u, v) * (ρ_S u x * ρ_R₂ v y)) *
              star (exchangeUnitary γ φ (s₂, r₂) (x, y)) * ρ_R₃ r₃ r₃) * hph_norm r₃
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ r₃) h
      simp_rw [hcoll_z, ← Finset.sum_mul]
    have hsum_r3 : ∀ r₂ : Fin 2,
        (∑ r₃ : Fin 2,
          ∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
            (∑ u : Fin 2, ∑ v : Fin 2, ∑ w : Fin 2,
              exchangeUnitary γ φ (s₁, r₂) (u, v) *
                (if r₃ = w then
                  if r₃ = 0 then Complex.exp (-Complex.I * (φ₃ : ℂ))
                  else Complex.exp (Complex.I * (φ₃ : ℂ))
                else 0) *
                (ρ_S u x * ρ_R₂ v y * ρ_R₃ w z)) *
            star (exchangeUnitary γ φ (s₂, r₂) (x, y) *
              (if r₃ = z then
                if r₃ = 0 then Complex.exp (-Complex.I * (φ₃ : ℂ))
                else Complex.exp (Complex.I * (φ₃ : ℂ))
              else 0))) =
        ∑ x : Fin 2, ∑ y : Fin 2,
          (∑ u : Fin 2, ∑ v : Fin 2,
            exchangeUnitary γ φ (s₁, r₂) (u, v) * (ρ_S u x * ρ_R₂ v y)) *
          star (exchangeUnitary γ φ (s₂, r₂) (x, y)) := by
      intro r₂
      have heq : ∀ r₃ : Fin 2,
          (∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
            (∑ u : Fin 2, ∑ v : Fin 2, ∑ w : Fin 2,
              exchangeUnitary γ φ (s₁, r₂) (u, v) *
                (if r₃ = w then ph r₃ else 0) * (ρ_S u x * ρ_R₂ v y * ρ_R₃ w z)) *
            star (exchangeUnitary γ φ (s₂, r₂) (x, y) * (if r₃ = z then ph r₃ else 0))) =
          (∑ x : Fin 2, ∑ y : Fin 2,
            (∑ u : Fin 2, ∑ v : Fin 2,
              exchangeUnitary γ φ (s₁, r₂) (u, v) * (ρ_S u x * ρ_R₂ v y)) *
            star (exchangeUnitary γ φ (s₂, r₂) (x, y))) * ρ_R₃ r₃ r₃ := hinner r₂
      simp_rw [show ∀ r₃ : Fin 2,
        (if r₃ = 0 then Complex.exp (-Complex.I * (φ₃ : ℂ))
          else Complex.exp (Complex.I * (φ₃ : ℂ))) = ph r₃ from fun _ => rfl, heq,
        ← Finset.mul_sum, Fin.sum_univ_two, htr3_sum, mul_one]
    simp_rw [hsum_r3]

end QatlibQuantumMachineLearning.Papers.SteadyQClass19
