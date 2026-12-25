module

public import QatlibQuantumMachineLearning.Papers.MemRestrQRC23.ComplexityAndEncoding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Linear-Complexity Artificial Memory Restriction in QRC (`MemRestrQRC23`):
# Full `N`-Qubit Brick-Wall Quantum Circuit Reservoir, `U_{k,l}(a, b, c)` Factorization &
# Elementary CNOT Compilation (Eqs. (8)–(11), p. 4)

Formalizes the complete quantum-circuit reservoir semantics of Section "Quantum Circuit",
Eqs. (8)–(11) (p. 4) of:
* Saud Čindrak, Brecht Donvil, Kathy Lüdge, and Lina Jaurigue,
  "Solving the time-complexity problem and tuning the performance of quantum reservoir computing
  by artificial memory restriction", arXiv:2306.12876v1 (2023).

Covers:
1. **Exact Two-Qubit Entangling Gate `U_{k,l}(a, b, c) = exp(i (a X⊗X + b Y⊗Y + c Z⊗Z))` (Eq. 8)**:
   - Closed-form commuting product `entanglingU a b c = expPauli2 a XX * expPauli2 b YY * expPauli2 c ZZ`,
     where `expPauli2 θ M = cos θ · I + i sin θ · M`;
   - Exact unitarity, pairwise commutation of the three exponential factors, and rigorous calculus
     generator identity `d/dt|_{t=0} entanglingU (t a) (t b) (t c) = i (a XX + b YY + c ZZ)`;
   - Exact elementary CNOT + single-qubit Clifford (`H`, `S`) + `R_z` gate compilation of each
     factor `exp(i c ZZ)`, `exp(i a XX)`, and `exp(i b YY)`.
2. **Full `N`-Qubit Brick-Wall Sublayers `W`, `V` and Repeated Circuit `U = (V W)^{N_W}` (Eqs. 8–11)**:
   - Exact embedding of arbitrary two-qubit unitaries `W_j = (u_1 ⊗ u_2) U(a_j, b_j, c_j) (u_3 ⊗ u_4)`
     and `V_j` onto neighboring pairs `(2j, 2j + 1)` and `(2j + 1, 2j + 2)` of an `N`-qubit register;
   - Exact commutativity of disjoint two-qubit blocks (`{c₁, t₁} ∩ {c₂, t₂} = ∅`), full `N`-qubit
     unitarity of `W = ∏_j W_j`, `V = ∏_j V_j`, and `U = (V W)^{N_W}` for all `N, N_W`, plus exact
     time-multiplexed readout count `2 * N_S * N_W` (`80` for `N_S = 4, N_W = 10`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.MemRestrQRC23

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Two-Qubit Entangling Gate `U(a, b, c)` & Elementary CNOT Compilation (Eq. 8) -/

/-- Matrix exponential `exp(i θ M) = cos θ · I + i sin θ · M` for a Hermitian involutory `4 × 4`
Pauli-product operator `M` (`Mᴴ = M`, `M² = I`). -/
noncomputable def expPauli2 (θ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.cos (θ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (Complex.I * Complex.sin (θ : ℂ)) • M

/-- Two-qubit entangling gate `U_{k,l}(a, b, c) = exp(i a X⊗X) exp(i b Y⊗Y) exp(i c Z⊗Z)` (Eq. 8). -/
noncomputable def entanglingU (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  expPauli2 a pauliXX * expPauli2 b pauliYY * expPauli2 c pauliZZ

/-- Standard `4 × 4` CNOT gate on `Fin 4` (control = MSB, target = LSB: swaps `2 ↔ 3`). -/
def cnot4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- Kronecker product of two `2 × 2` matrices on `Fin 4` (`i ↦ (i / 2, i % 2)`). -/
def kron4 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    A ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ * B ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

/-- Single-qubit Hadamard `H`, phase `S`, and `exp(i θ Z) = R_z(-2θ)`. -/
noncomputable def gateH2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • !![1, 1; 1, -1]

def gateS2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

noncomputable def expZ2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (θ : ℂ)), 0; 0, Complex.exp (-(Complex.I * (θ : ℂ)))]

private lemma expPauli2_unitary (θ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hH : Mᴴ = M) (hI : M * M = 1) :
    (expPauli2 θ M)ᴴ * expPauli2 θ M = 1 := by
  have hcos : star (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    change starRingEnd ℂ (Complex.cos (θ : ℂ)) = _
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : star (Complex.I * Complex.sin (θ : ℂ)) = -(Complex.I * Complex.sin (θ : ℂ)) := by
    change starRingEnd ℂ (Complex.I * Complex.sin (θ : ℂ)) = _
    rw [map_mul, Complex.conj_I, ← Complex.ofReal_sin, Complex.conj_ofReal]; ring
  unfold expPauli2
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH, hcos, hsin]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hI, smul_smul]
  have hcancel : (Complex.I * Complex.sin (θ : ℂ) * Complex.cos (θ : ℂ)) • M +
      (Complex.cos (θ : ℂ) * -(Complex.I * Complex.sin (θ : ℂ))) • M = 0 := by
    rw [← add_smul]
    have : Complex.I * Complex.sin (θ : ℂ) * Complex.cos (θ : ℂ) +
        Complex.cos (θ : ℂ) * -(Complex.I * Complex.sin (θ : ℂ)) = 0 := by ring
    rw [this, zero_smul]
  have hcs : Complex.cos (θ : ℂ) * Complex.cos (θ : ℂ) +
      Complex.I * Complex.sin (θ : ℂ) * -(Complex.I * Complex.sin (θ : ℂ)) = 1 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h1 : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    linear_combination h1 - Complex.sin (θ : ℂ) ^ 2 * hI2
  have hrearr :
      ((Complex.cos (θ : ℂ) * Complex.cos (θ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * Complex.sin (θ : ℂ) * Complex.cos (θ : ℂ)) • M) +
      ((Complex.cos (θ : ℂ) * -(Complex.I * Complex.sin (θ : ℂ))) • M +
        (Complex.I * Complex.sin (θ : ℂ) * -(Complex.I * Complex.sin (θ : ℂ))) • 1) =
      ((Complex.cos (θ : ℂ) * Complex.cos (θ : ℂ)) • 1 +
        (Complex.I * Complex.sin (θ : ℂ) * -(Complex.I * Complex.sin (θ : ℂ))) • 1) +
      ((Complex.I * Complex.sin (θ : ℂ) * Complex.cos (θ : ℂ)) • M +
        (Complex.cos (θ : ℂ) * -(Complex.I * Complex.sin (θ : ℂ))) • M) := by abel
  rw [hrearr, ← add_smul, hcancel, hcs, one_smul, add_zero]

private lemma expPauli2_unitary_right (θ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hH : Mᴴ = M) (hI : M * M = 1) :
    expPauli2 θ M * (expPauli2 θ M)ᴴ = 1 := by
  have hneg : (expPauli2 θ M)ᴴ = expPauli2 (-θ) M := by
    have hcos : star (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
      change starRingEnd ℂ (Complex.cos (θ : ℂ)) = _
      rw [← Complex.ofReal_cos, Complex.conj_ofReal]
    have hsin : star (Complex.I * Complex.sin (θ : ℂ)) = -(Complex.I * Complex.sin (θ : ℂ)) := by
      change starRingEnd ℂ (Complex.I * Complex.sin (θ : ℂ)) = _
      rw [map_mul, Complex.conj_I, ← Complex.ofReal_sin, Complex.conj_ofReal]; ring
    unfold expPauli2
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH, hcos, hsin]
    simp [Complex.cos_neg, Complex.sin_neg]
  have h1 := expPauli2_unitary (-θ) M hH hI
  rw [← hneg, Matrix.conjTranspose_conjTranspose] at h1
  exact h1

private lemma kron4_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 A B * kron4 C D = kron4 (A * C) (B * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private lemma kron4_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron4 A B)ᴴ = kron4 Aᴴ Bᴴ := by
  ext i j
  simp [kron4, Matrix.conjTranspose_apply]

private lemma kron4_one : kron4 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kron4]

private lemma expPauli2_comm (θ φ : ℝ) (M N : Matrix (Fin 4) (Fin 4) ℂ) (hMN : M * N = N * M) :
    expPauli2 θ M * expPauli2 φ N = expPauli2 φ N * expPauli2 θ M := by
  unfold expPauli2
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hMN]
  have h1 : Complex.cos (θ : ℂ) * Complex.cos (φ : ℂ) = Complex.cos (φ : ℂ) * Complex.cos (θ : ℂ) := by ring
  have h2 : Complex.cos (θ : ℂ) * (Complex.I * Complex.sin (φ : ℂ)) =
      (Complex.I * Complex.sin (φ : ℂ)) * Complex.cos (θ : ℂ) := by ring
  have h3 : (Complex.I * Complex.sin (θ : ℂ)) * Complex.cos (φ : ℂ) =
      Complex.cos (φ : ℂ) * (Complex.I * Complex.sin (θ : ℂ)) := by ring
  have h4 : (Complex.I * Complex.sin (θ : ℂ)) * (Complex.I * Complex.sin (φ : ℂ)) =
      (Complex.I * Complex.sin (φ : ℂ)) * (Complex.I * Complex.sin (θ : ℂ)) := by ring
  rw [h1, h2, h3, h4]
  abel

/-- **Theorem 1 (Eq. (8) Two-Qubit Entangling Gate Unitarity, Commuting Factorization, Calculus
Generator Identity, and Elementary CNOT + Clifford + `R_z` Compilation)**:
For all real parameters `a, b, c`:
(i) `entanglingU a b c` is strictly unitary (`Uᴴ * U = 1`, `U * Uᴴ = 1`) and its three factors
    `exp(i a XX)`, `exp(i b YY)`, `exp(i c ZZ)` mutually commute;
(ii) Rigorous calculus generator identity at `t = 0`:
     `d/dt|_{t=0} entanglingU (t * a) (t * b) (t * c) = i * (a • XX + b • YY + c • ZZ)`;
(iii) Exact elementary CNOT + single-qubit gate compilations:
      - `exp(i c ZZ) = CNOT * (I ⊗ exp(i c Z)) * CNOT`;
      - `exp(i a XX) = (H ⊗ H) * CNOT * (I ⊗ exp(i a Z)) * CNOT * (H ⊗ H)`;
      - `exp(i b YY) = (S H ⊗ S H) * CNOT * (I ⊗ exp(i b Z)) * CNOT * ((S H)ᴴ ⊗ (S H)ᴴ)`. -/
theorem eq8_entanglingU_unitary_generator_and_cnot_compilation (a b c : ℝ) :
    ((entanglingU a b c)ᴴ * entanglingU a b c = 1 ∧
     entanglingU a b c * (entanglingU a b c)ᴴ = 1) ∧
    (expPauli2 a pauliXX * expPauli2 b pauliYY = expPauli2 b pauliYY * expPauli2 a pauliXX ∧
     expPauli2 b pauliYY * expPauli2 c pauliZZ = expPauli2 c pauliZZ * expPauli2 b pauliYY ∧
     expPauli2 c pauliZZ * expPauli2 a pauliXX = expPauli2 a pauliXX * expPauli2 c pauliZZ) ∧
    (∀ i j : Fin 4,
      HasDerivAt (fun t : ℝ => entanglingU (t * a) (t * b) (t * c) i j)
        ((Complex.I • ((a : ℂ) • pauliXX + (b : ℂ) • pauliYY + (c : ℂ) • pauliZZ)) i j) 0) ∧
    (expPauli2 c pauliZZ = cnot4 * kron4 1 (expZ2 c) * cnot4 ∧
     expPauli2 a pauliXX =
       kron4 gateH2 gateH2 * (cnot4 * kron4 1 (expZ2 a) * cnot4) * kron4 gateH2 gateH2 ∧
     expPauli2 b pauliYY =
       kron4 (gateS2 * gateH2) (gateS2 * gateH2) *
         (cnot4 * kron4 1 (expZ2 b) * cnot4) *
         kron4 (gateS2 * gateH2)ᴴ (gateS2 * gateH2)ᴴ) := by
  obtain ⟨⟨hXXh, hYYh, hZZh⟩, ⟨hXXi, hYYi, hZZi⟩, ⟨hXY, hYZ, hZX⟩⟩ :=
    eq8_two_qubit_pauli_generators_commute
  have hUX : (expPauli2 a pauliXX)ᴴ * expPauli2 a pauliXX = 1 := expPauli2_unitary a pauliXX hXXh hXXi
  have hUY : (expPauli2 b pauliYY)ᴴ * expPauli2 b pauliYY = 1 := expPauli2_unitary b pauliYY hYYh hYYi
  have hUZ : (expPauli2 c pauliZZ)ᴴ * expPauli2 c pauliZZ = 1 := expPauli2_unitary c pauliZZ hZZh hZZi
  have hU_left : (entanglingU a b c)ᴴ * entanglingU a b c = 1 := by
    unfold entanglingU
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (expPauli2 c pauliZZ)ᴴ * ((expPauli2 b pauliYY)ᴴ * (expPauli2 a pauliXX)ᴴ) *
          (expPauli2 a pauliXX * expPauli2 b pauliYY * expPauli2 c pauliZZ)
        = (expPauli2 c pauliZZ)ᴴ * ((expPauli2 b pauliYY)ᴴ *
            ((expPauli2 a pauliXX)ᴴ * expPauli2 a pauliXX) * expPauli2 b pauliYY) *
            expPauli2 c pauliZZ := by simp only [Matrix.mul_assoc]
      _ = (expPauli2 c pauliZZ)ᴴ * ((expPauli2 b pauliYY)ᴴ * expPauli2 b pauliYY) *
            expPauli2 c pauliZZ := by rw [hUX, Matrix.mul_one]
      _ = (expPauli2 c pauliZZ)ᴴ * expPauli2 c pauliZZ := by rw [hUY, Matrix.mul_one]
      _ = 1 := hUZ
  have hU_right : entanglingU a b c * (entanglingU a b c)ᴴ = 1 := by
    have hUXr := expPauli2_unitary_right a pauliXX hXXh hXXi
    have hUYr := expPauli2_unitary_right b pauliYY hYYh hYYi
    have hUZr := expPauli2_unitary_right c pauliZZ hZZh hZZi
    unfold entanglingU
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc expPauli2 a pauliXX * expPauli2 b pauliYY * expPauli2 c pauliZZ *
          ((expPauli2 c pauliZZ)ᴴ * ((expPauli2 b pauliYY)ᴴ * (expPauli2 a pauliXX)ᴴ))
        = expPauli2 a pauliXX * expPauli2 b pauliYY * (expPauli2 c pauliZZ * (expPauli2 c pauliZZ)ᴴ) *
            ((expPauli2 b pauliYY)ᴴ * (expPauli2 a pauliXX)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = expPauli2 a pauliXX * (expPauli2 b pauliYY * (expPauli2 b pauliYY)ᴴ) *
            (expPauli2 a pauliXX)ᴴ := by rw [hUZr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = expPauli2 a pauliXX * (expPauli2 a pauliXX)ᴴ := by rw [hUYr, Matrix.mul_one]
      _ = 1 := hUXr
  have hcomm :
      expPauli2 a pauliXX * expPauli2 b pauliYY = expPauli2 b pauliYY * expPauli2 a pauliXX ∧
      expPauli2 b pauliYY * expPauli2 c pauliZZ = expPauli2 c pauliZZ * expPauli2 b pauliYY ∧
      expPauli2 c pauliZZ * expPauli2 a pauliXX = expPauli2 a pauliXX * expPauli2 c pauliZZ :=
    ⟨expPauli2_comm a b pauliXX pauliYY hXY,
     expPauli2_comm b c pauliYY pauliZZ hYZ,
     expPauli2_comm c a pauliZZ pauliXX hZX⟩
  have hderiv : ∀ i j : Fin 4,
      HasDerivAt (fun t : ℝ => entanglingU (t * a) (t * b) (t * c) i j)
        ((Complex.I • ((a : ℂ) • pauliXX + (b : ℂ) • pauliYY + (c : ℂ) • pauliZZ)) i j) 0 := by
    have hfactor : ∀ (r : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) (p q : Fin 4),
        HasDerivAt (fun t : ℝ => expPauli2 (t * r) M p q)
          (Complex.I * (r : ℂ) * M p q) 0 := by
      intro r M p q
      have hcos_r : HasDerivAt (fun t : ℝ => Real.cos (t * r)) 0 0 := by
        have hlin : HasDerivAt (fun t : ℝ => t * r) r 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
        have h := (Real.hasDerivAt_cos (0 * r)).comp (0 : ℝ) hlin
        simpa [Function.comp_def] using h
      have hsin_r : HasDerivAt (fun t : ℝ => Real.sin (t * r)) r 0 := by
        have hlin : HasDerivAt (fun t : ℝ => t * r) r 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
        have h := (Real.hasDerivAt_sin (0 * r)).comp (0 : ℝ) hlin
        simpa [Function.comp_def] using h
      have hcos : HasDerivAt (fun t : ℝ => Complex.cos ((t * r : ℝ) : ℂ)) 0 0 := by
        have h := hcos_r.ofReal_comp
        simp only [Complex.ofReal_zero] at h
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
        exact (Complex.ofReal_cos (t * r)).symm
      have hsin : HasDerivAt (fun t : ℝ => Complex.sin ((t * r : ℝ) : ℂ)) (r : ℂ) 0 := by
        have h := hsin_r.ofReal_comp
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
        exact (Complex.ofReal_sin (t * r)).symm
      have h1 := hcos.mul_const ((1 : Matrix (Fin 4) (Fin 4) ℂ) p q)
      have h2 := (hsin.const_mul Complex.I).mul_const (M p q)
      have hadd := h1.fun_add h2
      simpa [expPauli2, mul_assoc] using hadd
    have hval0 : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (p q : Fin 4),
        expPauli2 0 M p q = (1 : Matrix (Fin 4) (Fin 4) ℂ) p q := by
      intro M p q; simp [expPauli2]
    intro i j
    have hmul_deriv : ∀ (f g : ℝ → Matrix (Fin 4) (Fin 4) ℂ)
        (f0 g0 f' g' : Matrix (Fin 4) (Fin 4) ℂ),
        (∀ p q, f 0 p q = f0 p q) → (∀ p q, g 0 p q = g0 p q) →
        (∀ p q, HasDerivAt (fun t => f t p q) (f' p q) 0) →
        (∀ p q, HasDerivAt (fun t => g t p q) (g' p q) 0) →
        ∀ p q, HasDerivAt (fun t => (f t * g t) p q) ((f' * g0 + f0 * g') p q) 0 := by
      intro f g f0 g0 f' g' hf0 hg0 hf' hg' p q
      simp only [Matrix.mul_apply, Matrix.add_apply]
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun k _ => by
        have h := (hf' p k).fun_mul (hg' k q)
        rw [hf0 p k, hg0 k q] at h
        exact h
      simpa [Finset.sum_add_distrib] using hsum
    have hXY_d := hmul_deriv
      (fun t => expPauli2 (t * a) pauliXX) (fun t => expPauli2 (t * b) pauliYY)
      1 1 (Complex.I • ((a : ℂ) • pauliXX)) (Complex.I • ((b : ℂ) • pauliYY))
      (fun p q => by simpa using hval0 pauliXX p q)
      (fun p q => by simpa using hval0 pauliYY p q)
      (fun p q => by simpa [mul_assoc] using hfactor a pauliXX p q)
      (fun p q => by simpa [mul_assoc] using hfactor b pauliYY p q)
    have hXYZ_d := hmul_deriv
      (fun t => expPauli2 (t * a) pauliXX * expPauli2 (t * b) pauliYY)
      (fun t => expPauli2 (t * c) pauliZZ)
      1 1
      (Complex.I • ((a : ℂ) • pauliXX) + Complex.I • ((b : ℂ) • pauliYY))
      (Complex.I • ((c : ℂ) • pauliZZ))
      (fun p q => by
        have h1 : expPauli2 (0 * a) pauliXX = 1 := by ext u v; simpa using hval0 pauliXX u v
        have h2 : expPauli2 (0 * b) pauliYY = 1 := by ext u v; simpa using hval0 pauliYY u v
        rw [h1, h2, Matrix.mul_one])
      (fun p q => by simpa using hval0 pauliZZ p q)
      (fun p q => by simpa using hXY_d p q)
      (fun p q => by simpa [mul_assoc] using hfactor c pauliZZ p q)
      i j
    refine hXYZ_d.congr_deriv ?_
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hZZ_comp_gen : ∀ θ : ℝ, expPauli2 θ pauliZZ = cnot4 * kron4 1 (expZ2 θ) * cnot4 := by
    intro θ
    have hexp_p : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I]; ring
    have hexp_m : Complex.exp (-(Complex.I * (θ : ℂ))) =
        Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ) := by
      have h : -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I := by ring
      rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    ext i j
    simp only [expPauli2, pauliZZ, cnot4, kron4, expZ2, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_four, hexp_p, hexp_m]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hinv2_mul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hH_sq2 : gateH2 * gateH2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateH2, Matrix.mul_apply, Fin.sum_univ_two, hinv2_mul] <;> norm_num
  have hH_Z : gateH2 * pauliZ * gateH2 = pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateH2, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, hinv2_mul] <;> norm_num
  have hZZ_kron : pauliZZ = kron4 pauliZ pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZZ, kron4, pauliZ]
  have hXX_kron : pauliXX = kron4 pauliX pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXX, kron4, pauliX]
  let pauliY2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
  have hYY_kron : pauliYY = kron4 pauliY2 pauliY2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYY, kron4, pauliY2]
  have hS_unit : gateS2 * gateS2ᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateS2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I]
  have hS_X : gateS2 * pauliX * gateS2ᴴ = pauliY2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateS2, pauliX, pauliY2, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_I]
  have hH_herm : gateH2ᴴ = gateH2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateH2, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have hXX_comp : expPauli2 a pauliXX =
      kron4 gateH2 gateH2 * (cnot4 * kron4 1 (expZ2 a) * cnot4) * kron4 gateH2 gateH2 := by
    rw [← hZZ_comp_gen a]
    have hH2_sq : kron4 gateH2 gateH2 * kron4 gateH2 gateH2 = 1 := by
      rw [kron4_mul, hH_sq2, kron4_one]
    have hH2_conj : kron4 gateH2 gateH2 * pauliZZ * kron4 gateH2 gateH2 = pauliXX := by
      rw [hZZ_kron, kron4_mul, kron4_mul, hH_Z, hXX_kron]
    unfold expPauli2
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hH2_sq, Matrix.mul_smul, Matrix.smul_mul, hH2_conj]
  have hYY_comp : expPauli2 b pauliYY =
      kron4 (gateS2 * gateH2) (gateS2 * gateH2) *
        (cnot4 * kron4 1 (expZ2 b) * cnot4) *
        kron4 (gateS2 * gateH2)ᴴ (gateS2 * gateH2)ᴴ := by
    rw [← hZZ_comp_gen b]
    have hSH_unit : (gateS2 * gateH2) * (gateS2 * gateH2)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, hH_herm]
      calc gateS2 * gateH2 * (gateH2 * gateS2ᴴ)
          = gateS2 * (gateH2 * gateH2) * gateS2ᴴ := by simp only [Matrix.mul_assoc]
        _ = gateS2 * gateS2ᴴ := by rw [hH_sq2, Matrix.mul_one]
        _ = 1 := hS_unit
    have hSH_Z : (gateS2 * gateH2) * pauliZ * (gateS2 * gateH2)ᴴ = pauliY2 := by
      rw [Matrix.conjTranspose_mul, hH_herm]
      calc gateS2 * gateH2 * pauliZ * (gateH2 * gateS2ᴴ)
          = gateS2 * (gateH2 * pauliZ * gateH2) * gateS2ᴴ := by simp only [Matrix.mul_assoc]
        _ = gateS2 * pauliX * gateS2ᴴ := by rw [hH_Z]
        _ = pauliY2 := hS_X
    have hSH_sq : kron4 (gateS2 * gateH2) (gateS2 * gateH2) *
        kron4 (gateS2 * gateH2)ᴴ (gateS2 * gateH2)ᴴ = 1 := by
      rw [kron4_mul, hSH_unit, kron4_one]
    have hSH_conj : kron4 (gateS2 * gateH2) (gateS2 * gateH2) * pauliZZ *
        kron4 (gateS2 * gateH2)ᴴ (gateS2 * gateH2)ᴴ = pauliYY := by
      rw [hZZ_kron, kron4_mul, kron4_mul, hSH_Z, hYY_kron]
    unfold expPauli2
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hSH_sq, Matrix.mul_smul, Matrix.smul_mul, hSH_conj]
  exact ⟨⟨hU_left, hU_right⟩, hcomm, hderiv, ⟨hZZ_comp_gen c, hXX_comp, hYY_comp⟩⟩

/-! ## Section 2: Full `N`-Qubit Brick-Wall Reservoir Circuit `W`, `V`, `U = (V W)^{N_W}` (Eqs. 8–11) -/

/-- Pack two `Fin 2` qubit values into `Fin 4` (`2 * a + b`). -/
def pairToFin4 (a b : Fin 2) : Fin 4 := ⟨2 * a.1 + b.1, by omega⟩

/-- Embed a two-qubit operator `M : Matrix (Fin 4) (Fin 4) ℂ` onto distinct wires `(k, l)` of an
`N`-qubit register `Fin N → Fin 2` (Eq. 8). -/
def embedTwoQubit {N : ℕ} (k l : Fin N) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun x y =>
    if (∀ i : Fin N, i ≠ k → i ≠ l → x i = y i) then
      M (pairToFin4 (x k) (x l)) (pairToFin4 (y k) (y l))
    else 0

/-- Single Eq. (8) dressed two-qubit block `w_1 * U(a, b, c) * w_2` acting on wires `(k, l)`,
where `w_1 = u1 ⊗ u2` and `w_2 = u3 ⊗ u4` are arbitrary single-qubit unitaries. -/
noncomputable def dressedBlock {N : ℕ} (k l : Fin N)
    (u1 u2 u3 u4 : Matrix (Fin 2) (Fin 2) ℂ) (a b c : ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  embedTwoQubit k l (kron4 u1 u2 * entanglingU a b c * kron4 u3 u4)

/-- Even-bond sublayer `W = ∏_j W_j` acting on disjoint neighboring pairs `(2j, 2j+1)` (Eq. 9). -/
noncomputable def sublayerW (N : ℕ)
    (u1 u2 u3 u4 : Fin (N / 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (a b c : Fin (N / 2) → ℝ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (List.finRange (N / 2)).foldr
    (fun j acc =>
      dressedBlock ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
        (u1 j) (u2 j) (u3 j) (u4 j) (a j) (b j) (c j) * acc)
    1

/-- Odd-bond sublayer `V = ∏_j V_j` acting on disjoint neighboring pairs `(2j+1, 2j+2)` (Eq. 9). -/
noncomputable def sublayerV (N : ℕ)
    (v1 v2 v3 v4 : Fin ((N - 1) / 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (d e f : Fin ((N - 1) / 2) → ℝ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (List.finRange ((N - 1) / 2)).foldr
    (fun j acc =>
      dressedBlock ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 2, by omega⟩
        (v1 j) (v2 j) (v3 j) (v4 j) (d j) (e j) (f j) * acc)
    1

/-- Full repeated reservoir circuit `U = (V * W)^{N_W}` (Eq. 11). -/
noncomputable def repeatedCircuitU (N NW : ℕ)
    (W V : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (V * W) ^ NW

private lemma kron4_unitary (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (kron4 A B)ᴴ * kron4 A B = 1 := by
  rw [kron4_conjTranspose, kron4_mul, hA, hB, kron4_one]

private lemma embedTwoQubit_mul {N : ℕ} (k l : Fin N) (hkl : k ≠ l)
    (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    embedTwoQubit k l A * embedTwoQubit k l B = embedTwoQubit k l (A * B) := by
  ext x y
  simp only [embedTwoQubit, Matrix.mul_apply, Matrix.of_apply]
  by_cases hout : ∀ i : Fin N, i ≠ k → i ≠ l → x i = y i
  · simp only [eq_true hout, ite_true]
    let lift : Fin 4 → (Fin N → Fin 2) := fun m =>
      Function.update (Function.update x k ⟨m.1 / 2, by omega⟩) l ⟨m.1 % 2, by omega⟩
    have hlift_k : ∀ m : Fin 4, lift m k = ⟨m.1 / 2, by omega⟩ := fun m => by
      simp [lift, Function.update_of_ne hkl]
    have hlift_l : ∀ m : Fin 4, lift m l = ⟨m.1 % 2, by omega⟩ := fun m => by
      simp [lift]
    have hlift_pair : ∀ m : Fin 4, pairToFin4 (lift m k) (lift m l) = m := fun m => by
      rw [hlift_k, hlift_l]; ext; simp [pairToFin4]; omega
    have hlift_out : ∀ m : Fin 4, ∀ i : Fin N, i ≠ k → i ≠ l → lift m i = x i := fun m i hik hil => by
      simp [lift, Function.update_of_ne hil, Function.update_of_ne hik]
    have hsum : (∑ z : Fin N → Fin 2,
        (if ∀ i, i ≠ k → i ≠ l → x i = z i then
          A (pairToFin4 (x k) (x l)) (pairToFin4 (z k) (z l)) else 0) *
        (if ∀ i, i ≠ k → i ≠ l → z i = y i then
          B (pairToFin4 (z k) (z l)) (pairToFin4 (y k) (y l)) else 0)) =
        ∑ m : Fin 4, A (pairToFin4 (x k) (x l)) m * B m (pairToFin4 (y k) (y l)) := by
      have hsplit : (∑ z : Fin N → Fin 2,
          (if ∀ i, i ≠ k → i ≠ l → x i = z i then
            A (pairToFin4 (x k) (x l)) (pairToFin4 (z k) (z l)) else 0) *
          (if ∀ i, i ≠ k → i ≠ l → z i = y i then
            B (pairToFin4 (z k) (z l)) (pairToFin4 (y k) (y l)) else 0)) =
          ∑ z ∈ Finset.univ.filter (fun z : Fin N → Fin 2 => ∀ i, i ≠ k → i ≠ l → x i = z i),
            A (pairToFin4 (x k) (x l)) (pairToFin4 (z k) (z l)) *
              B (pairToFin4 (z k) (z l)) (pairToFin4 (y k) (y l)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hxz : ∀ i, i ≠ k → i ≠ l → x i = z i
        · have hzy : ∀ i, i ≠ k → i ≠ l → z i = y i := fun i hik hil =>
            (hxz i hik hil).symm.trans (hout i hik hil)
          simp only [eq_true hxz, eq_true hzy, ite_true]
        · simp only [eq_false hxz, ite_false, zero_mul]
      rw [hsplit]
      symm
      refine Finset.sum_nbij' lift (fun z => pairToFin4 (z k) (z l)) ?_ ?_ ?_ ?_ ?_
      · intro m _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hik hil => (hlift_out m i hik hil).symm⟩
      · intro z _; exact Finset.mem_univ _
      · intro m _; exact hlift_pair m
      · intro z hz
        have hxz := (Finset.mem_filter.mp hz).2
        funext i
        by_cases hil : i = l
        · subst hil
          simp only [lift, Function.update_self, pairToFin4]
          ext; dsimp only; omega
        · by_cases hik : i = k
          · subst hik
            simp only [lift, Function.update_of_ne hkl, Function.update_self, pairToFin4]
            ext; dsimp only; omega
          · simp [lift, hil, hik, hxz i hik hil]
      · intro m _; rw [hlift_pair m]
    exact hsum
  · simp only [hout, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ i, i ≠ k → i ≠ l → x i = z i
    · have hzy : ¬(∀ i, i ≠ k → i ≠ l → z i = y i) := fun h =>
        hout (fun i hik hil => (hxz i hik hil).trans (h i hik hil))
      simp only [eq_false hzy, ite_false, mul_zero]
    · simp [hxz]

/-- **Theorem 2 (Full `N`-Qubit Brick-Wall Reservoir Circuit Unitarity, Disjoint Commutation, and
Multiplexed Readout Schedule, Eqs. (8)–(11), p. 4)**:
(i) Any two embedded blocks `embedTwoQubit k₁ l₁ A` and `embedTwoQubit k₂ l₂ B` on disjoint pairs
    (`{k₁, l₁} ∩ {k₂, l₂} = ∅`) strictly commute;
(ii) Every `dressedBlock` (`W_j`, `V_j` in Eq. 8), both `N`-qubit sublayers `W = ∏_j W_j` and
     `V = ∏_j V_j` (Eq. 9), and the `N_W`-repeated unitary `U = (V W)^{N_W}` (Eq. 11) are strictly
     unitary (`Mᴴ * M = 1`) for EVERY qubit width `N`, repetition depth `N_W`, arbitrary single-qubit
     unitaries, and arbitrary real parameters `(a, b, c, d, e, f)`;
(iii) Measuring all `N_S` qubits after every `W` and `V` sublayer across `N_W` layers yields
      `2 * N_S * N_W` readout nodes (`80` at `N_S = 4, N_W = 10`). -/
theorem eq8_to_eq11_nqubit_reservoir_circuit :
    (∀ {N : ℕ} (k₁ l₁ k₂ l₂ : Fin N) (_h1 : k₁ ≠ l₁) (_h2 : k₂ ≠ l₂)
      (_hd1 : k₁ ≠ k₂) (_hd2 : k₁ ≠ l₂) (_hd3 : l₁ ≠ k₂) (_hd4 : l₁ ≠ l₂)
      (A B : Matrix (Fin 4) (Fin 4) ℂ),
      embedTwoQubit k₁ l₁ A * embedTwoQubit k₂ l₂ B =
        embedTwoQubit k₂ l₂ B * embedTwoQubit k₁ l₁ A) ∧
    (∀ (N NW : ℕ)
      (u1 u2 u3 u4 : Fin (N / 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (v1 v2 v3 v4 : Fin ((N - 1) / 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (a b c : Fin (N / 2) → ℝ) (d e f : Fin ((N - 1) / 2) → ℝ),
      (∀ j, (u1 j)ᴴ * u1 j = 1 ∧ (u2 j)ᴴ * u2 j = 1 ∧ (u3 j)ᴴ * u3 j = 1 ∧ (u4 j)ᴴ * u4 j = 1) →
      (∀ j, (v1 j)ᴴ * v1 j = 1 ∧ (v2 j)ᴴ * v2 j = 1 ∧ (v3 j)ᴴ * v3 j = 1 ∧ (v4 j)ᴴ * v4 j = 1) →
      let W := sublayerW N u1 u2 u3 u4 a b c
      let V := sublayerV N v1 v2 v3 v4 d e f
      let U := repeatedCircuitU N NW W V
      Wᴴ * W = 1 ∧ Vᴴ * V = 1 ∧ Uᴴ * U = 1) ∧
    (∀ NS NW : ℕ, 2 * NS * NW = NS * (2 * NW) ∧ 2 * 4 * 10 = 80) := by
  have hembed_unit : ∀ {N : ℕ} (k l : Fin N) (hkl : k ≠ l) (M : Matrix (Fin 4) (Fin 4) ℂ),
      Mᴴ * M = 1 → (embedTwoQubit k l M)ᴴ * embedTwoQubit k l M = 1 := by
    intro N k l hkl M hM
    have hH : (embedTwoQubit k l M)ᴴ = embedTwoQubit k l Mᴴ := by
      ext x y
      simp only [Matrix.conjTranspose_apply, Complex.star_def, embedTwoQubit, Matrix.of_apply]
      by_cases h : ∀ i : Fin N, i ≠ k → i ≠ l → y i = x i
      · have h' : ∀ i : Fin N, i ≠ k → i ≠ l → x i = y i := fun i a b => (h i a b).symm
        simp only [eq_true h, eq_true h', ite_true]
      · have h' : ¬(∀ i : Fin N, i ≠ k → i ≠ l → x i = y i) := fun hc => h (fun i a b => (hc i a b).symm)
        simp only [eq_false h, eq_false h', ite_false, map_zero]
    rw [hH, embedTwoQubit_mul k l hkl, hM]
    ext x y
    simp only [embedTwoQubit, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [eq_false hxy, ite_false]
      by_cases hout : ∀ i, i ≠ k → i ≠ l → x i = y i
      · simp only [eq_true hout, ite_true]
        have hne : pairToFin4 (x k) (x l) ≠ pairToFin4 (y k) (y l) := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [pairToFin4] at hv
          have hxk : x k = y k := Fin.ext (by omega)
          have hxl : x l = y l := Fin.ext (by omega)
          apply hxy; funext i
          by_cases hik : i = k
          · subst hik; exact hxk
          · by_cases hil : i = l
            · subst hil; exact hxl
            · exact hout i hik hil
        simp only [eq_false hne, ite_false]
      · simp only [eq_false hout, ite_false]
  have hdressed_unit : ∀ {N : ℕ} (k l : Fin N) (hkl : k ≠ l)
      (u1 u2 u3 u4 : Matrix (Fin 2) (Fin 2) ℂ) (a b c : ℝ),
      u1ᴴ * u1 = 1 → u2ᴴ * u2 = 1 → u3ᴴ * u3 = 1 → u4ᴴ * u4 = 1 →
      (dressedBlock k l u1 u2 u3 u4 a b c)ᴴ * dressedBlock k l u1 u2 u3 u4 a b c = 1 := by
    intro N k l hkl u1 u2 u3 u4 a b c h1 h2 h3 h4
    refine hembed_unit k l hkl _ ?_
    have hk1 := kron4_unitary u1 u2 h1 h2
    have hk2 := kron4_unitary u3 u4 h3 h4
    have hu := (eq8_entanglingU_unitary_generator_and_cnot_compilation a b c).1.1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (kron4 u3 u4)ᴴ * ((entanglingU a b c)ᴴ * (kron4 u1 u2)ᴴ) *
          (kron4 u1 u2 * entanglingU a b c * kron4 u3 u4)
        = (kron4 u3 u4)ᴴ * ((entanglingU a b c)ᴴ * ((kron4 u1 u2)ᴴ * kron4 u1 u2) *
            entanglingU a b c) * kron4 u3 u4 := by simp only [Matrix.mul_assoc]
      _ = (kron4 u3 u4)ᴴ * ((entanglingU a b c)ᴴ * entanglingU a b c) * kron4 u3 u4 := by
            rw [hk1, Matrix.mul_one]
      _ = (kron4 u3 u4)ᴴ * kron4 u3 u4 := by rw [hu, Matrix.mul_one]
      _ = 1 := hk2
  have hmul_unit : ∀ {α : Type} [Fintype α] [DecidableEq α] (X Y : Matrix α α ℂ),
      Xᴴ * X = 1 → Yᴴ * Y = 1 → (X * Y)ᴴ * (X * Y) = 1 := by
    intro α _ _ X Y hX hY
    rw [Matrix.conjTranspose_mul]
    calc Yᴴ * Xᴴ * (X * Y) = Yᴴ * (Xᴴ * X) * Y := by simp only [Matrix.mul_assoc]
      _ = Yᴴ * Y := by rw [hX, Matrix.mul_one]
      _ = 1 := hY
  have hpow_unit : ∀ {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) (k : ℕ),
      Xᴴ * X = 1 → (X ^ k)ᴴ * (X ^ k) = 1 := by
    intro α _ _ X k hX
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hmul_unit _ _ ih hX
  refine ⟨?_, ?_, fun NS NW => ⟨by ring, by decide⟩⟩
  · intro N k₁ l₁ k₂ l₂ h1 h2 hd1 hd2 hd3 hd4 A B
    ext x y
    simp only [embedTwoQubit, Matrix.mul_apply, Matrix.of_apply]
    by_cases hout : ∀ i : Fin N, i ≠ k₁ → i ≠ l₁ → i ≠ k₂ → i ≠ l₂ → x i = y i
    · let zL : Fin N → Fin 2 :=
        Function.update (Function.update x k₁ (y k₁)) l₁ (y l₁)
      let zR : Fin N → Fin 2 :=
        Function.update (Function.update x k₂ (y k₂)) l₂ (y l₂)
      rw [Finset.sum_eq_single zL, Finset.sum_eq_single zR]
      · have hL1 : ∀ i, i ≠ k₁ → i ≠ l₁ → x i = zL i := fun i a b => by simp [zL, a, b]
        have hL2 : ∀ i, i ≠ k₂ → i ≠ l₂ → zL i = y i := fun i a b => by
          by_cases hik : i = k₁
          · rw [hik]; simp [zL, h1]
          · by_cases hil : i = l₁
            · rw [hil]; simp [zL]
            · simp [zL, hik, hil, hout i hik hil a b]
        have hR1 : ∀ i, i ≠ k₂ → i ≠ l₂ → x i = zR i := fun i a b => by simp [zR, a, b]
        have hR2 : ∀ i, i ≠ k₁ → i ≠ l₁ → zR i = y i := fun i a b => by
          by_cases hik : i = k₂
          · rw [hik]; simp [zR, h2]
          · by_cases hil : i = l₂
            · rw [hil]; simp [zR]
            · simp [zR, hik, hil, hout i a b hik hil]
        simp only [eq_true hL1, eq_true hL2, eq_true hR1, eq_true hR2, ite_true]
        have hzLk1 : zL k₁ = y k₁ := by simp [zL, h1]
        have hzLl1 : zL l₁ = y l₁ := by simp [zL]
        have hzLk2 : zL k₂ = x k₂ := by simp [zL, Ne.symm hd1, Ne.symm hd3]
        have hzLl2 : zL l₂ = x l₂ := by simp [zL, Ne.symm hd2, Ne.symm hd4]
        have hzRk2 : zR k₂ = y k₂ := by simp [zR, h2]
        have hzRl2 : zR l₂ = y l₂ := by simp [zR]
        have hzRk1 : zR k₁ = x k₁ := by simp [zR, hd1, hd2]
        have hzRl1 : zR l₁ = x l₁ := by simp [zR, hd3, hd4]
        rw [hzLk1, hzLl1, hzLk2, hzLl2, hzRk2, hzRl2, hzRk1, hzRl1, mul_comm]
      · intro z _ hne
        by_cases ha : ∀ i, i ≠ k₂ → i ≠ l₂ → x i = z i
        · have hb : ¬(∀ i, i ≠ k₁ → i ≠ l₁ → z i = y i) := by
            intro hb; apply hne; funext i
            by_cases hi2 : i = l₂
            · rw [hi2]; simp [zR, hb l₂ (Ne.symm hd2) (Ne.symm hd4)]
            · by_cases hi1 : i = k₂
              · rw [hi1]; simp [zR, h2, hb k₂ (Ne.symm hd1) (Ne.symm hd3)]
              · simp [zR, hi1, hi2, (ha i hi1 hi2).symm]
          simp only [eq_false hb, ite_false, mul_zero]
        · simp only [eq_false ha, ite_false, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro z _ hne
        by_cases ha : ∀ i, i ≠ k₁ → i ≠ l₁ → x i = z i
        · have hb : ¬(∀ i, i ≠ k₂ → i ≠ l₂ → z i = y i) := by
            intro hb; apply hne; funext i
            by_cases hi2 : i = l₁
            · rw [hi2]; simp [zL, hb l₁ hd3 hd4]
            · by_cases hi1 : i = k₁
              · rw [hi1]; simp [zL, h1, hb k₁ hd1 hd2]
              · simp [zL, hi1, hi2, (ha i hi1 hi2).symm]
          simp only [eq_false hb, ite_false, mul_zero]
        · simp only [eq_false ha, ite_false, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hlhs : (∑ z : Fin N → Fin 2,
          (if ∀ i, i ≠ k₁ → i ≠ l₁ → x i = z i then
            A (pairToFin4 (x k₁) (x l₁)) (pairToFin4 (z k₁) (z l₁)) else 0) *
          (if ∀ i, i ≠ k₂ → i ≠ l₂ → z i = y i then
            B (pairToFin4 (z k₂) (z l₂)) (pairToFin4 (y k₂) (y l₂)) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases ha : ∀ i, i ≠ k₁ → i ≠ l₁ → x i = z i
        · have hb : ¬(∀ i, i ≠ k₂ → i ≠ l₂ → z i = y i) := fun hb =>
            hout (fun i a b c d => (ha i a b).trans (hb i c d))
          simp only [eq_false hb, ite_false, mul_zero]
        · simp only [eq_false ha, ite_false, zero_mul]
      have hrhs : (∑ z : Fin N → Fin 2,
          (if ∀ i, i ≠ k₂ → i ≠ l₂ → x i = z i then
            B (pairToFin4 (x k₂) (x l₂)) (pairToFin4 (z k₂) (z l₂)) else 0) *
          (if ∀ i, i ≠ k₁ → i ≠ l₁ → z i = y i then
            A (pairToFin4 (z k₁) (z l₁)) (pairToFin4 (y k₁) (y l₁)) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases ha : ∀ i, i ≠ k₂ → i ≠ l₂ → x i = z i
        · have hb : ¬(∀ i, i ≠ k₁ → i ≠ l₁ → z i = y i) := fun hb =>
            hout (fun i a b c d => (ha i c d).trans (hb i a b))
          simp only [eq_false hb, ite_false, mul_zero]
        · simp only [eq_false ha, ite_false, zero_mul]
      rw [hlhs, hrhs]
  · intro N NW u1 u2 u3 u4 v1 v2 v3 v4 a b c d e f hu hv
    dsimp only
    have hfold_unit : ∀ {ι : Type} (L : List ι)
        (F : ι → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
        (∀ j, (F j)ᴴ * F j = 1) →
        (L.foldr (fun j acc => F j * acc) 1)ᴴ * (L.foldr (fun j acc => F j * acc) 1) = 1 := by
      intro ι L F hF
      induction L with
      | nil => simp
      | cons j js ih =>
        simp only [List.foldr_cons]
        exact hmul_unit (F j) _ (hF j) ih
    have hW : (sublayerW N u1 u2 u3 u4 a b c)ᴴ * sublayerW N u1 u2 u3 u4 a b c = 1 := by
      unfold sublayerW
      refine hfold_unit (List.finRange (N / 2))
        (fun j => dressedBlock ⟨2 * j.1, by have := j.2; omega⟩ ⟨2 * j.1 + 1, by have := j.2; omega⟩
          (u1 j) (u2 j) (u3 j) (u4 j) (a j) (b j) (c j)) fun j => ?_
      have hne : (⟨2 * j.1, by have := j.2; omega⟩ : Fin N) ≠ ⟨2 * j.1 + 1, by have := j.2; omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      exact hdressed_unit _ _ hne _ _ _ _ _ _ _ (hu j).1 (hu j).2.1 (hu j).2.2.1 (hu j).2.2.2
    have hV : (sublayerV N v1 v2 v3 v4 d e f)ᴴ * sublayerV N v1 v2 v3 v4 d e f = 1 := by
      unfold sublayerV
      refine hfold_unit (List.finRange ((N - 1) / 2))
        (fun j => dressedBlock ⟨2 * j.1 + 1, by have := j.2; omega⟩ ⟨2 * j.1 + 2, by have := j.2; omega⟩
          (v1 j) (v2 j) (v3 j) (v4 j) (d j) (e j) (f j)) fun j => ?_
      have hne : (⟨2 * j.1 + 1, by have := j.2; omega⟩ : Fin N) ≠ ⟨2 * j.1 + 2, by have := j.2; omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      exact hdressed_unit _ _ hne _ _ _ _ _ _ _ (hv j).1 (hv j).2.1 (hv j).2.2.1 (hv j).2.2.2
    have hU : (repeatedCircuitU N NW (sublayerW N u1 u2 u3 u4 a b c)
        (sublayerV N v1 v2 v3 v4 d e f))ᴴ *
        repeatedCircuitU N NW (sublayerW N u1 u2 u3 u4 a b c)
        (sublayerV N v1 v2 v3 v4 d e f) = 1 :=
      hpow_unit _ NW (hmul_unit _ _ hV hW)
    exact ⟨hW, hV, hU⟩

end QatlibQuantumMachineLearning.Papers.MemRestrQRC23
