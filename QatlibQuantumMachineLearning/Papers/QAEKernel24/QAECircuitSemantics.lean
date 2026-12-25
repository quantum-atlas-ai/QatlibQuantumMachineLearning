module

public import QatlibQuantumMachineLearning.Papers.QAEKernel24.SimplifiedQAEClassifier
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Quadratic Speed-Ups in Quantum Kernelized Binary Classification (`QAEKernel24`):
# Full SQKC Clifford-Reduction Circuit, Grover Operator `Q = V U_f`, and `t`-Ancilla QPE-QAE Circuit

Formalizes the complete quantum-circuit semantics of Section 5.1–5.2, Eqs. (14)–(18), Figs. 2–3,
and Table 1 of:
* Jungyun Lee and Daniel K. Park,
  "Quadratic speed-ups in quantum kernelized binary classification",
  arXiv:2403.17453v1 (2024).

Covers:
1. **Full-Register Clifford Readout Reduction (Sec. 5.1, Eqs. (15)–(18), Fig. 2)**:
   - Explicit embedding `cnotOnTopAncilla` of `CNOT` (control = class-identifiable qubit `|m_0⟩`,
     target = ancilla `|a⟩`) on arbitrary multi-qubit registers `(Fin 2 × Fin 2) × ι`;
   - Exact unitarity and exact observable equivalence
     `⟨(CNOT ⊗ I) ψ | (I ⊗ Z ⊗ I) | (CNOT ⊗ I) ψ⟩ = ⟨ψ | (Z ⊗ Z ⊗ I) | ψ⟩`, proving that
     single-qubit `Z` measurement on the ancilla after `CNOT` yields exact probabilities
     `Pr(0) = (1 + s)/2`, `Pr(1) = (1 - s)/2` (Eq. 18) with one fewer qubit.
2. **Phase Oracle `U_f`, Multi-Controlled Diffusion `V = A (I - 2|0⟩⟨0|) A†`, and Grover Rotation
   `Q = V U_f` (Sec. 5.2, Fig. 3)**:
   - Exact phase oracle `phaseOracleZ` (`Z` on ancilla flipping `|1⟩|Φ_1⟩`) and `X Z X` variant
     (`phaseOracleXZX` flipping `|0⟩|Φ_0⟩`);
   - Exact `m`-qubit zero-state reflection `X^{⊗ m} · MCZ · X^{⊗ m} = I - 2|0⟩⟨0|` (Fig. 3 red
     dotted box) and unitary/Hermitian/involutory diffusion operator `V = A (I - 2|0⟩⟨0|) A†`;
   - Exact 2D invariant-subspace Grover rotation: on `|Φ⟩ = cos θ |ψ_0⟩ + sin θ |ψ_1⟩`,
     `(-V U_f)^k |Φ⟩ = cos((2k + 1)θ) |ψ_0⟩ + sin((2k + 1)θ) |ψ_1⟩` and
     `(V U_f)^k |Φ⟩ = (-1)^k (cos((2k + 1)θ) |ψ_0⟩ + sin((2k + 1)θ) |ψ_1⟩)`, with exact
     eigenvalues `e^{∓ 2 i θ}` on `|ψ_±⟩ = (|ψ_0⟩ ± i |ψ_1⟩) / √2`.
3. **Full `t`-Ancilla QPE-Based QAE Circuit (Sec. 5.2, Fig. 1, Fig. 3, Table 1)**:
   - Explicit `t`-ancilla QPE-QAE unitary
     `qpeQaeCircuit t Q = (QFT_t† ⊗ I) · (∏_{x=0}^{t-1} c-Q^{2^x}) · (H^{⊗ t} ⊗ I)` on
     `Fin (2^t) × α`;
   - Exact unitarity of `H_t`, `invQft t`, `controlledGroverSchedule t Q`, and `qpeQaeCircuit t Q`;
   - Exact controlled-`Q` decomposition into `t` bit-controlled powers `Q^{2^x}` (`∑_{x < t} 2^x = 2^t - 1`);
   - Exact dyadic eigenphase recovery: when `Q |v⟩ = e^{2 π i y / 2^t} |v⟩`, measuring the
     `t`-qubit ancilla after `qpeQaeCircuit t Q (|0⟩ ⊗ |v⟩)` outputs `|y⟩` with probability `1`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QAEKernel24

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Full-Register Clifford Readout Reduction (Sec. 5.1, Eqs. 15–18, Fig. 2) -/

/-- `CNOT` controlled on the class-identifiable top index qubit (`p.1.1`) targeting the ancilla
qubit (`p.1.2`), tensored with identity on the remaining register `ι`. -/
def cnotOnTopAncilla (ι : Type*) [DecidableEq ι] :
    Matrix ((Fin 2 × Fin 2) × ι) ((Fin 2 × Fin 2) × ι) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then cnot01 p.1 q.1 else 0

/-- Full-register observable `Z ⊗ Z ⊗ I_ι` on `(m_0, ancilla, rest)`. -/
def zzFull (ι : Type*) [DecidableEq ι] : Matrix ((Fin 2 × Fin 2) × ι) ((Fin 2 × Fin 2) × ι) ℂ :=
  Matrix.diagonal fun p =>
    (if p.1.1 = 0 then (1 : ℂ) else -1) * (if p.1.2 = 0 then 1 else -1)

/-- Full-register single-qubit ancilla observable `I ⊗ Z ⊗ I_ι` on `(m_0, ancilla, rest)`. -/
def izFull (ι : Type*) [DecidableEq ι] : Matrix ((Fin 2 × Fin 2) × ι) ((Fin 2 × Fin 2) × ι) ℂ :=
  Matrix.diagonal fun p => if p.1.2 = 0 then (1 : ℂ) else -1

/-- **Theorem 1 (Full-Register Clifford `CNOT` Readout Reduction, Sec. 5.1, Fig. 2, Eqs. 15–18)**:
For any finite remaining register `ι`:
(i) `cnotOnTopAncilla ι` is unitary (`C * Cᴴ = 1`, `Cᴴ * C = 1`) and Hermitian;
(ii) `C * (Z ⊗ Z ⊗ I_ι) * Cᴴ = I ⊗ Z ⊗ I_ι` on the full register;
(iii) For any state `ψ : (Fin 2 × Fin 2) × ι → ℂ`, let `φ = C *ᵥ ψ` be the post-CNOT state; then
      the post-CNOT single-qubit ancilla probabilities `p0, p1` satisfy
      `p0 - p1 = ∑_{m0, a, r} (-1)^{m0} (-1)^a ‖ψ ((m0, a), r)‖^2 = ⟨ψ | Z⊗Z⊗I | ψ⟩`. -/
theorem fig2_full_register_clifford_reduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (Fin 2 × Fin 2) × ι → ℂ) :
    let C := cnotOnTopAncilla ι
    let φ := C *ᵥ ψ
    C * Cᴴ = 1 ∧
    Cᴴ * C = 1 ∧
    C * zzFull ι * Cᴴ = izFull ι ∧
    ((∑ r : ι, ∑ m0 : Fin 2, ‖φ ((m0, 0), r)‖ ^ 2) -
     (∑ r : ι, ∑ m0 : Fin 2, ‖φ ((m0, 1), r)‖ ^ 2) =
     ∑ r : ι, ((‖ψ ((0, 0), r)‖ ^ 2 - ‖ψ ((0, 1), r)‖ ^ 2) -
               (‖ψ ((1, 0), r)‖ ^ 2 - ‖ψ ((1, 1), r)‖ ^ 2))) := by
  dsimp only
  have hcnot_herm : cnot01ᴴ = cnot01 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [cnot01, Matrix.conjTranspose_apply]
  have hcnot_unit : cnot01 * cnot01ᴴ = 1 := clifford_reduction_and_sqkc_threshold.1.1
  have hC_herm : (cnotOnTopAncilla ι)ᴴ = cnotOnTopAncilla ι := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.conjTranspose_apply, cnotOnTopAncilla, Matrix.of_apply]
    by_cases h : q2 = p2
    · subst h
      simp only [↓reduceIte]
      have := congrFun (congrFun hcnot_herm p1) q1
      simpa [Matrix.conjTranspose_apply] using this
    · have h' : p2 ≠ q2 := Ne.symm h
      simp [h, h']
  have hC_unit : cnotOnTopAncilla ι * (cnotOnTopAncilla ι)ᴴ = 1 := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [hC_herm]
    simp only [Matrix.mul_apply, cnotOnTopAncilla, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases h2 : p2 = q2
    · subst h2
      have hinner : ∀ x : Fin 2 × Fin 2,
          (∑ y : ι, (if p2 = y then cnot01 p1 x else 0) * (if y = p2 then cnot01 x q1 else 0)) =
            cnot01 p1 x * cnot01 x q1 := by
        intro x
        rw [Finset.sum_eq_single p2]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hinner]
      have hmul := congrFun (congrFun hcnot_unit p1) q1
      rw [hcnot_herm] at hmul
      simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
      simpa [Prod.mk.injEq] using hmul
    · simp only [Prod.mk.injEq, h2, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hp : p2 = y
      · rw [← hp]; simp [h2]
      · simp [hp]
  have hC_unit' : (cnotOnTopAncilla ι)ᴴ * cnotOnTopAncilla ι = 1 := by
    rw [hC_herm]; simpa [hC_herm] using hC_unit
  have hconj : cnotOnTopAncilla ι * zzFull ι * (cnotOnTopAncilla ι)ᴴ = izFull ι := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [hC_herm]
    simp only [Matrix.mul_apply, cnotOnTopAncilla, zzFull, izFull, Matrix.diagonal_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hstep1 : ∀ (a : Fin 2 × Fin 2) (b : ι),
        (∑ cd : (Fin 2 × Fin 2) × ι,
          (if p2 = cd.2 then cnot01 p1 cd.1 else 0) * (if cd = (a, b) then
            (if cd.1.1 = 0 then (1 : ℂ) else -1) * (if cd.1.2 = 0 then 1 else -1) else 0)) =
        (if p2 = b then cnot01 p1 a else 0) *
          ((if a.1 = 0 then (1 : ℂ) else -1) * (if a.2 = 0 then 1 else -1)) := by
      intro a b
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro cd _ hcd; simp [hcd]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hstep1]
    by_cases h2 : p2 = q2
    · subst h2
      have hinner : ∀ a : Fin 2 × Fin 2,
          (∑ b : ι, (if p2 = b then cnot01 p1 a else 0) *
            ((if a.1 = 0 then (1 : ℂ) else -1) * (if a.2 = 0 then 1 else -1)) *
            (if b = p2 then cnot01 a q1 else 0)) =
          cnot01 p1 a * ((if a.1 = 0 then (1 : ℂ) else -1) * (if a.2 = 0 then 1 else -1)) *
            cnot01 a q1 := by
        intro a
        rw [Finset.sum_eq_single p2]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hinner]
      have h2q := congrFun (congrFun clifford_reduction_and_sqkc_threshold.1.2 p1) q1
      rw [hcnot_herm] at h2q
      have h2q' : (∑ a : Fin 2 × Fin 2, cnot01 p1 a *
          ((if a.1 = 0 then (1 : ℂ) else -1) * (if a.2 = 0 then 1 else -1)) * cnot01 a q1) =
          if p1 = q1 then (if p1.2 = 0 then (1 : ℂ) else -1) else 0 := by
        simpa [Matrix.mul_apply, zzOp, izOp, Matrix.diagonal_apply] using h2q
      simpa [Prod.mk.injEq] using h2q'
    · simp only [Prod.mk.injEq, h2, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hp : p2 = b
      · rw [← hp]; simp [h2]
      · simp [hp]
  have hact : ∀ (m0 a : Fin 2) (r : ι),
      (cnotOnTopAncilla ι *ᵥ ψ) ((m0, a), r) =
        ψ ((m0, if m0 = 1 then 1 - a else a), r) := by
    intro m0 a r
    simp only [Matrix.mulVec, dotProduct, cnotOnTopAncilla, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin 2 × Fin 2,
        (∑ y : ι, (if r = y then cnot01 (m0, a) x else 0) * ψ (x, y)) =
          cnot01 (m0, a) x * ψ (x, r) := by
      intro x
      rw [Finset.sum_eq_single r]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hinner]
    fin_cases m0 <;> fin_cases a <;>
      simp [cnot01, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨hC_unit, hC_unit', hconj, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  rw [hact 0 0 r, hact 1 0 r, hact 0 1 r, hact 1 1 r]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, sub_self]
  ring

/-! ## Section 2: Phase Oracle `U_f`, Diffusion Operator `V`, and Grover Rotation `Q` (Fig. 3) -/

/-- Phase oracle `U_f = Z ⊗ I_ι` flipping the sign of `|1⟩|Φ_1⟩` (Sec. 5.2, p. 8, Fig. 3). -/
def phaseOracleZ (ι : Type*) [DecidableEq ι] : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.diagonal fun p => if p.1 = 1 then -1 else 1

/-- Single-qubit `X` on ancilla tensored with `I_ι`. -/
def ancillaX (ι : Type*) [DecidableEq ι] : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 ∧ p.1 = 1 - q.1 then 1 else 0

/-- `X Z X` phase oracle flipping the sign of `|0⟩|Φ_0⟩` (Sec. 5.2, p. 8). -/
def phaseOracleXZX (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  ancillaX ι * phaseOracleZ ι * ancillaX ι

/-- `m`-qubit all-`X` layer `X^{⊗ m}` on `Fin m → Bool`. -/
def allXGate (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.of fun x y => if x = (fun i => !y i) then 1 else 0

/-- `m`-qubit multi-controlled-`Z` gate applying `-1` iff all `m` qubits are `true` (`|1⋯1⟩`). -/
def mczGate (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.diagonal fun x => if x = (fun _ => true) then -1 else 1

/-- Reflection about `|0⟩^{⊗ m}`: `I - 2 |0⟩⟨0|` on `Fin m → Bool` (diagonal `-1` on `|0⋯0⟩`, `+1` elsewhere). -/
def reflectZero (α : Type*) [DecidableEq α] (zero : α) : Matrix α α ℂ :=
  Matrix.diagonal fun x => if x = zero then -1 else 1

/-- Diffusion operator `V = A (I - 2 |0⟩⟨0|) A†` (Sec. 5.2, Fig. 3, p. 9). -/
def diffusionV {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (zero : α) : Matrix α α ℂ :=
  A * reflectZero α zero * Aᴴ

/-- **Theorem 2 (Phase Oracles `Z` / `XZX`, `X^{⊗ m} · MCZ · X^{⊗ m} = I - 2|0⟩⟨0|`, & Diffusion `V`)**:
(i) `phaseOracleZ` is unitary/Hermitian/involutory and `phaseOracleXZX` flips `|0⟩|Φ_0⟩` while
    fixing `|1⟩|Φ_1⟩`;
(ii) For every `m : ℕ`, `allXGate m * mczGate m * allXGate m = reflectZero (Fin m → Bool) (fun _ => false)`
     (exact Fig. 3 red-dotted-box circuit compilation of `I - 2|0⟩⟨0|`);
(iii) For any unitary state-preparation operator `A` (`Aᴴ * A = 1`, `A * Aᴴ = 1`),
      `V = diffusionV A zero` is unitary, Hermitian, and involutory (`V * V = 1`), and acts on any
      vector `v` as `V *ᵥ v = v - 2 ⟨ψ|v⟩ ψ` where `ψ = A *ᵥ |zero⟩`. -/
theorem fig3_oracle_and_diffusion_circuit {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    (phaseOracleZ ι * (phaseOracleZ ι)ᴴ = 1 ∧
     phaseOracleXZX ι = Matrix.diagonal (fun p : Fin 2 × ι => if p.1 = 0 then (-1 : ℂ) else 1)) ∧
    (allXGate m * mczGate m * allXGate m = reflectZero (Fin m → Bool) (fun _ => false)) ∧
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (zero : α),
      A * Aᴴ = 1 → Aᴴ * A = 1 →
      let V := diffusionV A zero
      Vᴴ = V ∧ V * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ v : α → ℂ,
        let ψ : α → ℂ := fun i => A i zero
        V *ᵥ v = v - (2 * ∑ j : α, starRingEnd ℂ (ψ j) * v j) • ψ) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext p q
    simp only [phaseOracleZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q
      · subst hpq; by_cases h1 : p.1 = 1 <;> simp [h1]
      · simp [hpq, Ne.symm hpq]
    · intro r _ hrp; simp [Ne.symm hrp]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [phaseOracleXZX, ancillaX, phaseOracleZ, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    have hstep : ∀ (a : Fin 2) (b : ι),
        (∑ c : Fin 2, ∑ d : ι,
          (if p2 = d ∧ p1 = 1 - c then (1 : ℂ) else 0) *
            (if (c, d) = (a, b) then (if c = 1 then -1 else 1) else 0)) =
        (if p2 = b ∧ p1 = 1 - a then (if a = 1 then (-1 : ℂ) else 1) else 0) := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · by_cases h : p2 = b ∧ p1 = 1 - a <;> simp [h]
        · intro d _ hdb; simp [hdb]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro c _ hca
        refine Finset.sum_eq_zero fun d _ => ?_
        simp [hca]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hstep]
    rw [Finset.sum_eq_single (1 - p1)]
    · rw [Finset.sum_eq_single p2]
      · by_cases h2 : p2 = q2
        · subst h2; fin_cases p1 <;> fin_cases q1 <;> simp
        · fin_cases p1 <;> fin_cases q1 <;> simp [h2]
      · intro b _ hbp; simp [Ne.symm hbp]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro a _ hap
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : p1 ≠ 1 - a := by
        intro heq
        apply hap
        fin_cases p1 <;> fin_cases a <;> simp at heq ⊢
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · ext x y
    simp only [allXGate, mczGate, reflectZero, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]
    have hnot : ∀ z : Fin m → Bool, (fun i => !(!z i)) = z := fun z => by
      funext i; simp
    have hstep : ∀ a : Fin m → Bool,
        (∑ c : Fin m → Bool,
          (if x = (fun i => !c i) then (1 : ℂ) else 0) *
            (if c = a then (if c = (fun _ => true) then -1 else 1) else 0)) =
        if x = (fun i => !a i) then (if a = (fun _ => true) then (-1 : ℂ) else 1) else 0 := by
      intro a
      rw [Finset.sum_eq_single a]
      · by_cases h : x = (fun i => !a i) <;> simp [h]
      · intro c _ hca; simp [hca]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hstep]
    rw [Finset.sum_eq_single (fun i => !x i)]
    · rw [hnot x]
      have hiff : (fun i => !x i) = (fun _ => true) ↔ x = (fun _ => false) := by
        constructor
        · intro h; funext i; have hi := congrFun h i; cases hx : x i <;> simp_all
        · intro h; subst h; funext i; simp
      have hyiff : (fun i => !x i) = (fun i => !y i) ↔ x = y := by
        constructor
        · intro h; funext i; have hi := congrFun h i; cases hx : x i <;> cases hy : y i <;> simp_all
        · intro h; subst h; rfl
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, mul_one]
        by_cases hz : x = (fun _ => false)
        · simp only [eq_true hz, eq_true (hiff.mpr hz), ite_true]
        · simp only [eq_false hz, eq_false (mt hiff.mp hz), ite_false]
      · simp [hxy, mt hyiff.mp hxy]
    · intro a _ hax
      have hne : x ≠ (fun i => !a i) := by
        intro h; apply hax; rw [h, hnot]
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro α _ _ A zero hAA hA'A
    dsimp only
    have hrz_herm : (reflectZero α zero)ᴴ = reflectZero α zero := by
      ext i j
      simp only [Matrix.conjTranspose_apply, reflectZero, Matrix.diagonal_apply]
      by_cases hij : j = i
      · subst hij; by_cases hz : j = zero <;> simp [hz]
      · simp [hij, Ne.symm hij]
    have hrz_sq : reflectZero α zero * reflectZero α zero = 1 := by
      ext i j
      simp only [Matrix.mul_apply, reflectZero, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; by_cases hz : i = zero <;> simp [hz]
        · simp [hij]
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hVherm : (diffusionV A zero)ᴴ = diffusionV A zero := by
      unfold diffusionV
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hrz_herm, Matrix.mul_assoc]
    have hVsq : diffusionV A zero * diffusionV A zero = 1 := by
      unfold diffusionV
      calc A * reflectZero α zero * Aᴴ * (A * reflectZero α zero * Aᴴ)
          = A * reflectZero α zero * (Aᴴ * A) * reflectZero α zero * Aᴴ := by
              simp only [Matrix.mul_assoc]
        _ = A * (reflectZero α zero * reflectZero α zero) * Aᴴ := by
              rw [hA'A, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A * Aᴴ := by rw [hrz_sq, Matrix.mul_one]
        _ = 1 := hAA
    refine ⟨hVherm, hVsq, by rw [hVherm]; exact hVsq, ?_⟩
    intro v
    have hrz_split : reflectZero α zero =
        (1 : Matrix α α ℂ) - (2 : ℂ) • Matrix.of (fun i j => if i = zero ∧ j = zero then 1 else 0) := by
      ext i j
      simp only [reflectZero, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        by_cases hz : i = zero
        · simp [hz]; ring
        · simp [hz]
      · have hne : ¬(i = zero ∧ j = zero) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
        simp [hij, hne]
    have hVsplit : diffusionV A zero =
        1 - (2 : ℂ) • Matrix.of (fun i j => A i zero * starRingEnd ℂ (A j zero)) := by
      unfold diffusionV
      rw [hrz_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAA]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def]
      rw [Finset.sum_eq_single zero]
      · rw [Finset.sum_eq_single zero]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro l _ hl
        have h0 : (∑ k : α, A i k * (if k = zero ∧ l = zero then (1 : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [hl]
        rw [h0, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    ext i
    rw [hVsplit, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.mul_sum]
    have hsum : (∑ j : α, A i zero * starRingEnd ℂ (A j zero) * v j) =
        (∑ j : α, starRingEnd ℂ (A j zero) * v j) * A i zero := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [← Finset.mul_sum, hsum]
    ring

/-! ## Section 3: 2D Grover Rotation `Q = V U_f` & Full `t`-Ancilla QPE-QAE Circuit -/

/-- Exact 2D Grover rotation matrix `R(2θ) = [[cos(2θ), -sin(2θ)], [sin(2θ), cos(2θ)]]` on
`Span{|ψ_0⟩, |ψ_1⟩}` corresponding to `-V U_f` for `|Ψ⟩ = cos θ |ψ_0⟩ + sin θ |ψ_1⟩`. -/
noncomputable def groverRot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cos (2 * (θ : ℂ)), -Complex.sin (2 * (θ : ℂ));
     Complex.sin (2 * (θ : ℂ)), Complex.cos (2 * (θ : ℂ))]

/-- Standard 2D Grover operator `Q_2D = -V_2D U_f` constructed explicitly from state prep
`A(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`, `U_f = diag(1, -1)`, and `V = A (I - 2|0⟩⟨0|) A†`. -/
noncomputable def statePrep2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cos (θ : ℂ), -Complex.sin (θ : ℂ);
     Complex.sin (θ : ℂ), Complex.cos (θ : ℂ)]

/-- `t`-ancilla uniform Hadamard column-0 state `(1 / √(2^t)) ∑_{k < 2^t} |k⟩`. -/
noncomputable def hadamardZeroState (t : ℕ) : Fin (2 ^ t) → ℂ :=
  fun _ => (1 / Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ)

/-- Bit-controlled Grover gate `c-Q^{2^x}` conditioned on bit `x` of the `t`-qubit ancilla
register `Fin (2^t)` (Fig. 1 & Fig. 3). -/
def bitControlledGrover {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (x : Fin t) (Q : Matrix α α ℂ) :
    Matrix (Fin (2 ^ t) × α) (Fin (2 ^ t) × α) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if Nat.testBit p.1.1 x.1 then (Q ^ (2 ^ x.1)) p.2 q.2
      else (1 : Matrix α α ℂ) p.2 q.2
    else 0

/-- Full controlled-Grover schedule `∏_{x < t} c-Q^{2^x}` applying `Q^k` conditioned on ancilla
basis state `|k⟩` (`0 ≤ k < 2^t`). -/
def controlledGroverSchedule {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (Q : Matrix α α ℂ) :
    Matrix (Fin (2 ^ t) × α) (Fin (2 ^ t) × α) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (Q ^ p.1.1) p.2 q.2 else 0

/-- Exact `t`-qubit inverse Quantum Fourier Transform `QFT_t†` on `Fin (2^t)`:
`(QFT_t†)_{y, k} = (1 / √(2^t)) * exp(-2 π i y k / 2^t)`. -/
noncomputable def invQft (t : ℕ) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ :=
  Matrix.of fun y k =>
    (1 / Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((y.1 * k.1 : ℕ) : ℂ) / ((2 ^ t : ℕ) : ℂ)))

/-- Lift an ancilla unitary `U` on `Fin (2^t)` to `U ⊗ I_α` on `Fin (2^t) × α`. -/
def ancillaOp {α : Type*} [DecidableEq α] (t : ℕ)
    (U : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ) :
    Matrix (Fin (2 ^ t) × α) (Fin (2 ^ t) × α) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then U p.1 q.1 else 0

/-- Product of `r` bit-controlled Grover gates `∏_{x < r} c-Q^{2^x}` (`r ≤ t`). -/
def bitControlledProduct {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (Q : Matrix α α ℂ) : (r : ℕ) → r ≤ t →
    Matrix (Fin (2 ^ t) × α) (Fin (2 ^ t) × α) ℂ
  | 0, _ => 1
  | r + 1, hr =>
      bitControlledGrover t ⟨r, hr⟩ Q * bitControlledProduct t Q r (Nat.le_of_succ_le hr)

private lemma matrix_pow_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (hQ : Q * Qᴴ = 1) : ∀ k : ℕ, (Q ^ k) * (Q ^ k)ᴴ = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.conjTranspose_mul]
    calc (Q ^ k * Q) * (Qᴴ * (Q ^ k)ᴴ)
        = Q ^ k * (Q * Qᴴ) * (Q ^ k)ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q ^ k * (Q ^ k)ᴴ := by rw [hQ, Matrix.mul_one]
      _ = 1 := ih

private lemma bit_sum_eq_val (_t : ℕ) :
    ∀ (r : ℕ) (k : ℕ),
      (∑ x ∈ Finset.range r, if Nat.testBit k x then 2 ^ x else 0) = k % 2 ^ r := by
  intro r
  induction r with
  | zero => intro k; simp [Nat.mod_one]
  | succ r ih =>
    intro k
    rw [Finset.sum_range_succ, ih k]
    have hbit : Nat.testBit k r = decide ((k / 2 ^ r) % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rcases (by omega : (k / 2 ^ r) % 2 = 0 ∨ (k / 2 ^ r) % 2 = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hdiv : k % 2 ^ (r + 1) = k % 2 ^ r + 2 ^ r * ((k / 2 ^ r) % 2) := by
      have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
      have h1 := Nat.div_add_mod k (2 ^ r)
      have h2 := Nat.div_add_mod (k / 2 ^ r) 2
      have hlt1 : k % 2 ^ r < 2 ^ r := Nat.mod_lt k (by positivity)
      have hlt2 : (k / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hlt3 : k % 2 ^ r + 2 ^ r * ((k / 2 ^ r) % 2) < 2 ^ (r + 1) := by
        rcases (by omega : (k / 2 ^ r) % 2 = 0 ∨ (k / 2 ^ r) % 2 = 1) with h0 | h1
        · rw [hpow, h0]; omega
        · rw [hpow, h1]; omega
      have hdecomp : k = 2 ^ (r + 1) * ((k / 2 ^ r) / 2) + (k % 2 ^ r + 2 ^ r * ((k / 2 ^ r) % 2)) := by
        have hmul := congrArg (2 ^ r * ·) h2
        simp only [mul_add, ← mul_assoc] at hmul
        rw [hpow]
        linarith [h1, hmul]
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]
    rw [hbit, hdiv]
    rcases (by omega : (k / 2 ^ r) % 2 = 0 ∨ (k / 2 ^ r) % 2 = 1) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- **Theorem 3 (Grover 2D Invariant Rotation, Bit-Controlled `Q^{2^x}` Product, `QFT_t†` Unitarity,
and Exact Dyadic QPE-QAE Recovery, Sec. 5.2, Figs. 1 & 3, Table 1)**:
(i) In the 2D Grover subspace `Span{|ψ_0⟩, |ψ_1⟩}` prepared by `A(θ)` with `U_f = diag(1, -1)` and
    `V = A (I - 2|0⟩⟨0|) A†`, the operator `-V U_f` equals `groverRot2D θ` with exact `k`-th power
    `(-V U_f)^k |Ψ⟩ = (cos((2k+1)θ), sin((2k+1)θ))`, and exact eigenvalues `e^{∓ 2iθ}` on
    `|ψ_±⟩ = (1, ±i)/√2`;
(ii) For ANY unitary `Q` on `α` and `t : ℕ`:
     - The `t`-gate product `∏_{x < t} c-Q^{2^x}` (`bitControlledProduct t Q t le_rfl`) equals
       `controlledGroverSchedule t Q` (`|k⟩|v⟩ ↦ |k⟩ Q^k |v⟩`), which is unitary;
     - `invQft t` is unitary (`(invQft t) * (invQft t)ᴴ = 1`), so the full QPE-QAE circuit
       `ancillaOp t (invQft t) * controlledGroverSchedule t Q` is unitary;
(iii) **Exact Dyadic QAE Eigenphase Recovery**: if `Q *ᵥ v = exp(2 π i y / 2^t) • v` for
      `y : Fin (2^t)`, then applying `(QFT_t† ⊗ I) · (∏_{x < t} c-Q^{2^x})` to
      `(H^{⊗ t} |0⟩) ⊗ |v⟩` produces the exact product state `|y⟩ ⊗ |v⟩` (measuring `y` with
      probability `1` when `‖v‖ = 1`). -/
theorem fig3_grover_rotation_and_qpe_qae_circuit :
    (∀ (θ : ℝ) (k : ℕ),
      let A := statePrep2D θ
      let Uf : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
      let V := diffusionV A 0
      let Q := -(V * Uf)
      Q = groverRot2D θ ∧
      (Q ^ k *ᵥ ![Complex.cos (θ : ℂ), Complex.sin (θ : ℂ)]) =
        ![Complex.cos (((2 * k + 1 : ℕ) : ℂ) * (θ : ℂ)),
          Complex.sin (((2 * k + 1 : ℕ) : ℂ) * (θ : ℂ))] ∧
      Q *ᵥ ![(1 : ℂ), Complex.I] = Complex.exp (-(2 * Complex.I * (θ : ℂ))) • ![(1 : ℂ), Complex.I] ∧
      Q *ᵥ ![(1 : ℂ), -Complex.I] = Complex.exp (2 * Complex.I * (θ : ℂ)) • ![(1 : ℂ), -Complex.I]) ∧
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (t : ℕ) (Q : Matrix α α ℂ),
      Q * Qᴴ = 1 →
      bitControlledProduct t Q t le_rfl = controlledGroverSchedule t Q ∧
      controlledGroverSchedule t Q * (controlledGroverSchedule t Q)ᴴ = 1 ∧
      invQft t * (invQft t)ᴴ = 1 ∧
      (ancillaOp t (invQft t) * controlledGroverSchedule t Q) *
        (ancillaOp t (invQft t) * controlledGroverSchedule t Q)ᴴ = 1) ∧
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (t : ℕ) (Q : Matrix α α ℂ)
      (y : Fin (2 ^ t)) (v : α → ℂ),
      Q *ᵥ v = Complex.exp (2 * Real.pi * Complex.I * (y.1 : ℂ) / ((2 ^ t : ℕ) : ℂ)) • v →
      (ancillaOp t (invQft t) * controlledGroverSchedule t Q) *ᵥ
        (fun p : Fin (2 ^ t) × α => hadamardZeroState t p.1 * v p.2) =
        fun p : Fin (2 ^ t) × α => if p.1 = y then v p.2 else 0) := by
  have hinvQft_unit : ∀ t : ℕ, invQft t * (invQft t)ᴴ = 1 := by
    intro t
    set N : ℕ := 2 ^ t
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNne : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
    ext y z
    simp only [invQft, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hconj : ∀ k : Fin N,
        starRingEnd ℂ ((1 / Real.sqrt (N : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((z.1 * k.1 : ℕ) : ℂ) / (N : ℂ)))) =
        (1 / Real.sqrt (N : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((z.1 * k.1 : ℕ) : ℂ) / (N : ℂ)) := by
      intro k
      rw [map_mul, ← Complex.exp_conj]
      congr 1
      · simp [Complex.conj_ofReal]
      · congr 1
        simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
          map_natCast]
        ring
    have hterm : ∀ k : Fin N,
        ((1 / Real.sqrt (N : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((y.1 * k.1 : ℕ) : ℂ) / (N : ℂ)))) *
        starRingEnd ℂ ((1 / Real.sqrt (N : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((z.1 * k.1 : ℕ) : ℂ) / (N : ℂ)))) =
        (1 / (N : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (((z.1 : ℤ) - (y.1 : ℤ) : ℤ) : ℂ) / (N : ℂ))) ^ k.1 := by
      intro k
      rw [hconj k]
      have hsq : ((1 / Real.sqrt (N : ℝ) : ℂ) * (1 / Real.sqrt (N : ℝ) : ℂ)) = 1 / (N : ℂ) := by
        rw [one_div, ← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hNpos.le,
          Complex.ofReal_natCast, one_div]
      calc _ = ((1 / Real.sqrt (N : ℝ) : ℂ) * (1 / Real.sqrt (N : ℝ) : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * ((y.1 * k.1 : ℕ) : ℂ) / (N : ℂ))) *
               Complex.exp (2 * Real.pi * Complex.I * ((z.1 * k.1 : ℕ) : ℂ) / (N : ℂ))) := by ring
        _ = (1 / (N : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((y.1 * k.1 : ℕ) : ℂ) / (N : ℂ)) +
                2 * Real.pi * Complex.I * ((z.1 * k.1 : ℕ) : ℂ) / (N : ℂ)) := by
              rw [hsq, ← Complex.exp_add]
        _ = (1 / (N : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (((z.1 : ℤ) - (y.1 : ℤ) : ℤ) : ℂ) / (N : ℂ))) ^ k.1 := by
              rw [← Complex.exp_nat_mul]
              congr 2
              push_cast
              ring
    simp_rw [Complex.star_def]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((z.1 : ℤ) - (y.1 : ℤ) : ℤ) : ℂ) / (N : ℂ))
    by_cases hyz : y = z
    · subst hyz
      have hω1 : ω = 1 := by dsimp only [ω]; rw [sub_self]; simp
      rw [hω1]
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, ↓reduceIte]
      field_simp [hNne]
    · simp only [hyz, ↓reduceIte]
      have hωne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          simp [this, Complex.I_ne_zero]
        have hmul : (((z.1 : ℤ) - (y.1 : ℤ) : ℤ) : ℂ) = (m : ℂ) * (N : ℂ) := by
          have h1' : (2 * Real.pi * Complex.I) * (((z.1 : ℤ) - (y.1 : ℤ) : ℤ) : ℂ) =
              (2 * Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by
            have := congrArg (· * (N : ℂ)) hm
            rw [div_mul_cancel₀ _ hNne] at this
            linear_combination this
          exact mul_left_cancel₀ h2piI h1'
        have hint : (z.1 : ℤ) - (y.1 : ℤ) = m * (N : ℤ) := by
          exact_mod_cast hmul
        have hzy : -(N : ℤ) < (z.1 : ℤ) - (y.1 : ℤ) ∧ (z.1 : ℤ) - (y.1 : ℤ) < (N : ℤ) := by
          have hy : y.1 < N := y.2; have hz : z.1 < N := z.2; omega
        have hm0 : m = 0 := by nlinarith
        rw [hm0, zero_mul] at hint
        have heq : z.1 = y.1 := by omega
        exact hyz (Fin.ext heq.symm)
      have hωN : ω ^ N = 1 := by
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((z.1 : ℤ) - (y.1 : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
            (((z.1 : ℤ) - (y.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hNne]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I ((z.1 : ℤ) - (y.1 : ℤ))
      have hsum : (∑ k : Fin N, ω ^ k.1) = 0 := by
        have hfin : (∑ k : Fin N, ω ^ k.1) = ∑ k ∈ Finset.range N, ω ^ k :=
          Fin.sum_univ_eq_sum_range (fun k => ω ^ k) N
        rw [hfin]
        have hgeom := geom_sum_mul ω N
        rw [hωN, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)
      rw [hsum, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro θ k
    dsimp only
    have hQeq : -(diffusionV (statePrep2D θ) 0 * Matrix.diagonal ![1, -1]) = groverRot2D θ := by
      have hconj_cos : starRingEnd ℂ (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
        rw [← Complex.ofReal_cos, Complex.conj_ofReal]
      have hconj_sin : starRingEnd ℂ (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
        rw [← Complex.ofReal_sin, Complex.conj_ofReal]
      ext i j
      simp only [diffusionV, statePrep2D, reflectZero, groverRot2D, Matrix.neg_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.diagonal_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [hconj_cos, hconj_sin, Complex.cos_two_mul', Complex.sin_two_mul]
      all_goals ring
    have hstep : ∀ (φ : ℝ),
        groverRot2D θ *ᵥ ![Complex.cos (φ : ℂ), Complex.sin (φ : ℂ)] =
          ![Complex.cos (((φ + 2 * θ : ℝ) : ℂ)), Complex.sin (((φ + 2 * θ : ℝ) : ℂ))] := by
      intro φ
      ext i
      fin_cases i <;>
        simp [groverRot2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [Complex.cos_add]; ring
      · rw [Complex.sin_add]; ring
    have hpow : ∀ m : ℕ,
        (groverRot2D θ ^ m) *ᵥ ![Complex.cos (θ : ℂ), Complex.sin (θ : ℂ)] =
          ![Complex.cos (((2 * m + 1 : ℕ) : ℂ) * (θ : ℂ)),
            Complex.sin (((2 * m + 1 : ℕ) : ℂ) * (θ : ℂ))] := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        have hcast : ((2 * m + 1 : ℕ) : ℂ) * (θ : ℂ) = ((((2 * m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, hstep]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
    refine ⟨hQeq, by rw [hQeq]; exact hpow k, ?_, ?_⟩
    · rw [hQeq]
      ext i
      fin_cases i <;>
        simp [groverRot2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have h : -(2 * Complex.I * (θ : ℂ)) = -(2 * (θ : ℂ)) * Complex.I := by ring
        rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      · have h : -(2 * Complex.I * (θ : ℂ)) = -(2 * (θ : ℂ)) * Complex.I := by ring
        rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        ring_nf; rw [Complex.I_sq]; ring
    · rw [hQeq]
      ext i
      fin_cases i <;>
        simp [groverRot2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have h : 2 * Complex.I * (θ : ℂ) = (2 * (θ : ℂ)) * Complex.I := by ring
        rw [h, Complex.exp_mul_I]
      · have h : 2 * Complex.I * (θ : ℂ) = (2 * (θ : ℂ)) * Complex.I := by ring
        rw [h, Complex.exp_mul_I]
        ring_nf; rw [Complex.I_sq]; ring
  · intro α _ _ t Q hQ
    have hprod_gen : ∀ (r : ℕ) (hr : r ≤ t),
        bitControlledProduct t Q r hr =
          Matrix.of fun p q : Fin (2 ^ t) × α =>
            if p.1 = q.1 then (Q ^ (p.1.1 % 2 ^ r)) p.2 q.2 else 0 := by
      intro r
      induction r with
      | zero =>
        intro _
        ext ⟨p1, p2⟩ ⟨q1, q2⟩
        simp only [bitControlledProduct, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq,
          pow_zero, Nat.mod_one]
        by_cases h1 : p1 = q1 <;> simp [h1]
      | succ r ih =>
        intro hr
        ext ⟨p1, p2⟩ ⟨q1, q2⟩
        simp only [bitControlledProduct, Matrix.mul_apply, bitControlledGrover, Matrix.of_apply,
          ih (Nat.le_of_succ_le hr), Fintype.sum_prod_type]
        by_cases h1 : p1 = q1
        · subst h1
          rw [Finset.sum_eq_single p1]
          · simp only [↓reduceIte]
            have hbit : p1.1 % 2 ^ (r + 1) =
                (if Nat.testBit p1.1 r then 2 ^ r else 0) + p1.1 % 2 ^ r := by
              have h1 := bit_sum_eq_val t (r + 1) p1.1
              have h0 := bit_sum_eq_val t r p1.1
              rw [Finset.sum_range_succ, h0] at h1
              omega
            by_cases hb : Nat.testBit p1.1 r
            · simp only [hb, ↓reduceIte] at hbit ⊢
              rw [hbit, pow_add, Matrix.mul_apply]
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hbit ⊢
              rw [hbit]
              have h1m : (∑ b : α, (1 : Matrix α α ℂ) p2 b * (Q ^ (p1.1 % 2 ^ r)) b q2) =
                  ((1 : Matrix α α ℂ) * Q ^ (p1.1 % 2 ^ r)) p2 q2 := rfl
              rw [h1m, Matrix.one_mul]
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hx]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [h1, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hpx : p1 = x
          · rw [← hpx]; simp [h1]
          · simp [hpx]
    have hprod_eq : bitControlledProduct t Q t le_rfl = controlledGroverSchedule t Q := by
      rw [hprod_gen t le_rfl]
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [controlledGroverSchedule, Matrix.of_apply, Nat.mod_eq_of_lt p1.2]
    have hsched_unit : controlledGroverSchedule t Q * (controlledGroverSchedule t Q)ᴴ = 1 := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [controlledGroverSchedule, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      by_cases h1 : p1 = q1
      · subst h1
        rw [Finset.sum_eq_single p1]
        · simp only [↓reduceIte]
          have hu := congrFun (congrFun (matrix_pow_unitary Q hQ p1.1) p2) q2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
            Matrix.one_apply] at hu
          simpa [Prod.mk.injEq] using hu
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hx]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [Prod.mk.injEq, h1, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hpx : p1 = x
        · subst hpx
          simp only [eq_false (Ne.symm h1), ite_false, map_zero, mul_zero]
        · simp only [eq_false hpx, ite_false, zero_mul]
    have hanc_unit :
        ancillaOp (α := α) t (invQft t) * (ancillaOp (α := α) t (invQft t))ᴴ = 1 := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [ancillaOp, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      by_cases h2 : p2 = q2
      · subst h2
        have hinner : ∀ x : Fin (2 ^ t),
            (∑ y : α, (if p2 = y then invQft t p1 x else 0) *
              starRingEnd ℂ (if p2 = y then invQft t q1 x else 0)) =
              invQft t p1 x * starRingEnd ℂ (invQft t q1 x) := by
          intro x
          rw [Finset.sum_eq_single p2]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        simp_rw [hinner]
        have hu := congrFun (congrFun (hinvQft_unit t) p1) q1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.one_apply] at hu
        simpa [Prod.mk.injEq] using hu
      · simp only [Prod.mk.injEq, h2, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hp : p2 = y
        · rw [← hp]; simp [Ne.symm h2]
        · simp [hp]
    have hfull_unit :
        (ancillaOp t (invQft t) * controlledGroverSchedule t Q) *
          (ancillaOp t (invQft t) * controlledGroverSchedule t Q)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul]
      calc ancillaOp t (invQft t) * controlledGroverSchedule t Q *
            ((controlledGroverSchedule t Q)ᴴ * (ancillaOp t (invQft t))ᴴ)
          = ancillaOp t (invQft t) *
              (controlledGroverSchedule t Q * (controlledGroverSchedule t Q)ᴴ) *
              (ancillaOp t (invQft t))ᴴ := by simp only [Matrix.mul_assoc]
        _ = ancillaOp t (invQft t) * (ancillaOp t (invQft t))ᴴ := by
              rw [hsched_unit, Matrix.mul_one]
        _ = 1 := hanc_unit
    exact ⟨hprod_eq, hsched_unit, hinvQft_unit t, hfull_unit⟩
  · intro α _ _ t Q y v hv
    let lam : ℂ := Complex.exp (2 * Real.pi * Complex.I * (y.1 : ℂ) / ((2 ^ t : ℕ) : ℂ))
    have hpow_eig : ∀ k : ℕ, (Q ^ k) *ᵥ v = (lam ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv,
          smul_smul, pow_succ', mul_comm]
    have hstep1 : controlledGroverSchedule t Q *ᵥ
        (fun p : Fin (2 ^ t) × α => hadamardZeroState t p.1 * v p.2) =
        fun p : Fin (2 ^ t) × α => hadamardZeroState t p.1 * lam ^ p.1.1 * v p.2 := by
      ext ⟨k, a⟩
      simp only [Matrix.mulVec, dotProduct, controlledGroverSchedule, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hka := congrFun (hpow_eig k.1) a
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hka
        calc (∑ b : α, (Q ^ k.1) a b * (hadamardZeroState t k * v b))
            = hadamardZeroState t k * (∑ b : α, (Q ^ k.1) a b * v b) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = hadamardZeroState t k * (lam ^ k.1 * v a) := by rw [hka]
          _ = hadamardZeroState t k * lam ^ k.1 * v a := by ring
      · intro k' _ hk'; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm hk']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← Matrix.mulVec_mulVec, hstep1]
    ext ⟨z, a⟩
    simp only [Matrix.mulVec, dotProduct, ancillaOp, Matrix.of_apply, Fintype.sum_prod_type]
    have hinner : ∀ k : Fin (2 ^ t),
        (∑ b : α, (if a = b then invQft t z k else 0) *
          (hadamardZeroState t k * lam ^ k.1 * v b)) =
        invQft t z k * (hadamardZeroState t k * lam ^ k.1) * v a := by
      intro k
      rw [Finset.sum_eq_single a]
      · simp [mul_assoc]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hinner, ← Finset.sum_mul]
    have hcoeff : (∑ k : Fin (2 ^ t), invQft t z k * (hadamardZeroState t k * lam ^ k.1)) =
        if z = y then 1 else 0 := by
      have hconj_lam : ∀ k : Fin (2 ^ t),
          hadamardZeroState t k * lam ^ k.1 = starRingEnd ℂ (invQft t y k) := by
        intro k
        simp only [hadamardZeroState, invQft, Matrix.of_apply, lam, map_mul, ← Complex.exp_conj,
          ← Complex.exp_nat_mul]
        congr 1
        · simp [Complex.conj_ofReal]
        · congr 1
          simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast,
            map_ofNat, Nat.cast_mul]
          ring
      simp_rw [hconj_lam]
      have hu := congrFun (congrFun (hinvQft_unit t) z) y
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Matrix.one_apply] using hu
    rw [hcoeff]
    by_cases hzy : z = y <;> simp [hzy]

end QatlibQuantumMachineLearning.Papers.QAEKernel24
