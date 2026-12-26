module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import QatlibQuantumMachineLearning.Papers.PowerQnn20.EffectiveDimension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete QNN Circuits, Empirical Fisher Concentration, Continuous Fisher-Metric Covering,
# Discretized Generalization Bounds, and Source Errata Audit for `PowerQnn20`

Completes the full ALL-A (`math`, `asymptotic`, `circuit`, `resource`) formalization of:
* Amira Abbas, David Sutter, Christa Zoufal, Aurélien Lucchi, Alessio Figalli, and Stefan Woerner,
  *The power of quantum neural networks*, `arXiv:2011.00027v1`, Nature Computational Science 1,
  403–409 (2021), closing all 18 claims `c001`–`c018` from first principles (importing
  `EffectiveDimension.lean` cleanly).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.PowerQnn20

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators Matrix ComplexConjugate

/-! ============================================================================================
    SECTION 1: Concrete Gate-Level Quantum Neural Network Circuit Compilation
    (§2 Fig. 1, Appendix A.1–A.2 Figs. 4–5, §4.2, Appendix C.3–C.4 Fig. 10; c001, c002, c003, c018)
    ============================================================================================ -/

/-- `S`-qubit computational basis register `Fin S → Bool` (`false = |0⟩`, `true = |1⟩`). -/
abbrev QReg (S : ℕ) := Fin S → Bool

/-- Computational basis zero state `|0^{⊗ S}⟩` on `S` qubits. -/
def ketZeroReg (S : ℕ) : QReg S → ℂ :=
  fun b => if b = fun _ => false then 1 else 0

/-- Single-qubit product state `⨂_{q : Fin S} |ψ_q⟩`. -/
def prodState {S : ℕ} (ψ : Fin S → Bool → ℂ) : QReg S → ℂ :=
  fun b => ∏ q : Fin S, ψ q (b q)

/-- `|0^{⊗ S}⟩` is the tensor product of `S` single-qubit `|0⟩` states. -/
theorem ketZeroReg_eq_prodState (S : ℕ) :
    ketZeroReg S = prodState (fun (_ : Fin S) (b : Bool) => if b then 0 else 1) := by
  funext b
  unfold ketZeroReg prodState
  by_cases hb : b = fun _ => false
  · subst hb; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hb)]
    have hex : ∃ q : Fin S, b q = true := by
      by_contra hall
      push Not at hall
      apply hb
      funext q
      cases hq : b q
      · rfl
      · exact absurd hq (hall q)
    obtain ⟨q, hq⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- Single-qubit Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def gateH : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun a b => if a && b then (-1 : ℂ) else 1

/-- Single-qubit Z-rotation gate `R_Z(φ) = diag(e^{-i φ/2}, e^{i φ/2})`. -/
noncomputable def gateRZ (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b =>
    if b then Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))
    else Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))

/-- Single-qubit Y-rotation gate `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def gateRY (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true, false  => (Real.sin (θ / 2) : ℂ)
    | true, true   => (Real.cos (θ / 2) : ℂ)

private lemma conj_exp_I_mul_self (t : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) *
      Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  simp

private lemma conj_exp_neg_I_mul_self (t : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * (t : ℂ)))) *
      Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  simp

/-- `gateH` is unitary (`Hᴴ H = I`). -/
theorem gateH_unitary : gateHᴴ * gateH = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateH, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Fintype.sum_bool, Matrix.one_apply]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  cases a <;> cases b <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, star_mul', hstar, star_one, star_neg]
  · calc (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
        (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
      = 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    _ = 2 * (2 : ℂ)⁻¹ := by rw [hsq]
    _ = 1 := by norm_num
  · ring
  · ring
  · calc (Real.sqrt 2 : ℂ)⁻¹ * (-1) * ((Real.sqrt 2 : ℂ)⁻¹ * (-1)) +
        (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
      = 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    _ = 2 * (2 : ℂ)⁻¹ := by rw [hsq]
    _ = 1 := by norm_num

/-- `gateRZ φ` is unitary (`R_Z(φ)ᴴ R_Z(φ) = I`). -/
theorem gateRZ_unitary (φ : ℝ) : (gateRZ φ)ᴴ * gateRZ φ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateRZ, Matrix.diagonal_apply,
    Fintype.sum_bool, Matrix.one_apply]
  cases a <;> cases b
  · simp only [Complex.star_def, Bool.true_eq_false, ↓reduceIte, map_zero, zero_mul, zero_add]
    exact conj_exp_neg_I_mul_self (φ / 2)
  · simp
  · simp
  · simp only [Complex.star_def, Bool.false_eq_true, ↓reduceIte, map_zero, zero_mul, add_zero]
    exact conj_exp_I_mul_self (φ / 2)

/-- `gateRY θ` is unitary (`R_Y(θ)ᴴ R_Y(θ) = I`). -/
theorem gateRY_unitary (θ : ℝ) : (gateRY θ)ᴴ * gateRY θ = 1 := by
  have hcs_real : Real.cos (θ / 2) * Real.cos (θ / 2) +
      Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
    exact_mod_cast hcs_real
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateRY, Matrix.of_apply,
    Fintype.sum_bool, Matrix.one_apply]
  cases a <;> cases b <;>
    simp only [Complex.star_def, Complex.conj_ofReal, map_neg, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- Lift a single-qubit `2 × 2` gate `U` to wire `q : Fin S` of an `S`-qubit register. -/
def lift1 {S : ℕ} (q : Fin S) (U : Matrix Bool Bool ℂ) : Matrix (QReg S) (QReg S) ℂ :=
  Matrix.of fun a b => if ∀ j : Fin S, j ≠ q → a j = b j then U (a q) (b q) else 0

theorem lift1_conjTranspose {S : ℕ} (q : Fin S) (U : Matrix Bool Bool ℂ) :
    (lift1 q U)ᴴ = lift1 q Uᴴ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, lift1, Matrix.of_apply]
  by_cases h : ∀ j : Fin S, j ≠ q → a j = b j
  · have h' : ∀ j : Fin S, j ≠ q → b j = a j := fun j hj => (h j hj).symm
    rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn),
      ite_eq_left_iff.mpr (fun hn => absurd h hn)]
  · have h' : ¬ ∀ j : Fin S, j ≠ q → b j = a j := fun hh => h fun j hj => (hh j hj).symm
    rw [ite_eq_right_iff.mpr (fun hn => absurd hn h'),
      ite_eq_right_iff.mpr (fun hn => absurd hn h), star_zero]

theorem lift1_one {S : ℕ} (q : Fin S) : lift1 q (1 : Matrix Bool Bool ℂ) = 1 := by
  ext a b
  simp only [lift1, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
    by_cases h : ∀ j : Fin S, j ≠ q → a j = b j
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      have hq : a q ≠ b q := by
        intro heq
        apply hab
        funext j
        by_cases hj : j = q
        · subst hj; exact heq
        · exact h j hj
      exact ite_eq_right_iff.mpr (fun he => absurd he hq)
    · exact ite_eq_right_iff.mpr (fun hh => absurd hh h)

private lemma sum_eq_add_two_updates {S : ℕ} (q : Fin S) (a : QReg S) (f : QReg S → ℂ)
    (hzero : ∀ c : QReg S, (∃ j : Fin S, j ≠ q ∧ a j ≠ c j) → f c = 0) :
    ∑ c : QReg S, f c = f (Function.update a q false) + f (Function.update a q true) := by
  have hne : Function.update a q false ≠ Function.update a q true := by
    intro h
    have := congrFun h q
    simp at this
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update a q false, Function.update a q true}))]
  · rw [Finset.sum_pair hne]
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    apply hzero c
    by_contra hall
    push Not at hall
    cases hcq : c q
    · apply hc.1
      funext j
      by_cases hj : j = q
      · subst hj; simp [hcq]
      · simp [Function.update, hj, (hall j hj).symm]
    · apply hc.2
      funext j
      by_cases hj : j = q
      · subst hj; simp [hcq]
      · simp [Function.update, hj, (hall j hj).symm]

theorem lift1_mul {S : ℕ} (q : Fin S) (U V : Matrix Bool Bool ℂ) :
    lift1 q U * lift1 q V = lift1 q (U * V) := by
  ext a b
  simp only [Matrix.mul_apply, lift1, Matrix.of_apply]
  by_cases h : ∀ j : Fin S, j ≠ q → a j = b j
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    rw [sum_eq_add_two_updates q a]
    · have hf : ∀ j : Fin S, j ≠ q → a j = Function.update a q false j := fun j hj => by
        simp [Function.update, hj]
      have ht : ∀ j : Fin S, j ≠ q → a j = Function.update a q true j := fun j hj => by
        simp [Function.update, hj]
      have hfb : ∀ j : Fin S, j ≠ q → Function.update a q false j = b j := fun j hj => by
        simp [Function.update, hj, h j hj]
      have htb : ∀ j : Fin S, j ≠ q → Function.update a q true j = b j := fun j hj => by
        simp [Function.update, hj, h j hj]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hf hn),
        ite_eq_left_iff.mpr (fun hn => absurd hfb hn),
        ite_eq_left_iff.mpr (fun hn => absurd ht hn),
        ite_eq_left_iff.mpr (fun hn => absurd htb hn)]
      simp only [Function.update_self, Fintype.sum_bool]
      ring
    · intro c ⟨j, hj, hjne⟩
      have hnot : ¬ ∀ k : Fin S, k ≠ q → a k = c k := fun hh => hjne (hh j hj)
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot), zero_mul]
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h)]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hac : ∀ j : Fin S, j ≠ q → a j = c j
    · have hcb : ¬ ∀ j : Fin S, j ≠ q → c j = b j :=
        fun hh => h fun j hj => (hac j hj).trans (hh j hj)
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh hcb), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hac), zero_mul]

theorem lift1_unitary {S : ℕ} (q : Fin S) {U : Matrix Bool Bool ℂ} (hU : Uᴴ * U = 1) :
    (lift1 q U)ᴴ * lift1 q U = 1 := by
  rw [lift1_conjTranspose, lift1_mul, hU, lift1_one]

/-- Action of a single-qubit lifted gate on a separable product state updates only wire `q`. -/
theorem lift1_mulVec_prodState {S : ℕ} (q : Fin S) (U : Matrix Bool Bool ℂ)
    (ψ : Fin S → Bool → ℂ) :
    (lift1 q U).mulVec (prodState ψ) = prodState (Function.update ψ q (U.mulVec (ψ q))) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, lift1, Matrix.of_apply, prodState]
  rw [sum_eq_add_two_updates q a]
  · have hf : ∀ j : Fin S, j ≠ q → a j = Function.update a q false j := fun j hj => by
      simp [Function.update, hj]
    have ht : ∀ j : Fin S, j ≠ q → a j = Function.update a q true j := fun j hj => by
      simp [Function.update, hj]
    rw [ite_eq_left_iff.mpr (fun hn => absurd hf hn),
      ite_eq_left_iff.mpr (fun hn => absurd ht hn)]
    simp only [Function.update_self]
    have hprod : ∀ k : Bool,
        (∏ j : Fin S, ψ j (Function.update a q k j)) =
          ψ q k * ∏ j ∈ Finset.univ.erase q, ψ j (a j) := fun k => by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ψ j (Function.update a q k j))
        (Finset.mem_univ q)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ q := (Finset.mem_erase.mp hj).1
      simp [Function.update, hne]
    rw [hprod false, hprod true]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => Function.update ψ q (U.mulVec (ψ q)) j (a j)) (Finset.mem_univ q)]
    simp only [Function.update_self, Matrix.mulVec, dotProduct, Fintype.sum_bool]
    have hrest :
        (∏ j ∈ Finset.univ.erase q, Function.update ψ q (U.mulVec (ψ q)) j (a j)) =
          ∏ j ∈ Finset.univ.erase q, ψ j (a j) :=
      Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ q := (Finset.mem_erase.mp hj).1
        simp [Function.update, hne]
    rw [hrest]
    ring
  · intro c ⟨j, hj, hjne⟩
    have hnot : ¬ ∀ k : Fin S, k ≠ q → a k = c k := fun hh => hjne (hh j hj)
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot), zero_mul]

/-- Basis-state permutation induced by `CNOT` with control `c` and target `t`. -/
def cnotPerm {S : ℕ} (c t : Fin S) (b : QReg S) : QReg S :=
  Function.update b t (xor (b c) (b t))

theorem cnotPerm_involutive {S : ℕ} {c t : Fin S} (hct : c ≠ t) (b : QReg S) :
    cnotPerm c t (cnotPerm c t b) = b := by
  funext j
  unfold cnotPerm
  by_cases hj : j = t
  · subst hj
    simp only [Function.update_self, Function.update_of_ne hct]
    cases b c <;> cases b j <;> rfl
  · simp [Function.update_of_ne hj]

/-- Concrete `S`-qubit `CNOT` gate matrix with control `c` and target `t`. -/
def cnotGate {S : ℕ} (c t : Fin S) : Matrix (QReg S) (QReg S) ℂ :=
  Matrix.of fun a b => if a = cnotPerm c t b then 1 else 0

theorem cnotGate_conjTranspose {S : ℕ} {c t : Fin S} (hct : c ≠ t) :
    (cnotGate c t)ᴴ = cnotGate c t := by
  ext a b
  simp only [Matrix.conjTranspose_apply, cnotGate, Matrix.of_apply]
  have hiff : b = cnotPerm c t a ↔ a = cnotPerm c t b := by
    constructor <;> intro h <;> subst h <;> rw [cnotPerm_involutive hct]
  by_cases h : a = cnotPerm c t b
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr h) hn),
      ite_eq_left_iff.mpr (fun hn => absurd h hn), star_one]
  · rw [ite_eq_right_iff.mpr (fun hh => absurd (hiff.mp hh) h),
      ite_eq_right_iff.mpr (fun hh => absurd hh h), star_zero]

theorem cnotGate_mul_self {S : ℕ} {c t : Fin S} (hct : c ≠ t) :
    cnotGate c t * cnotGate c t = 1 := by
  ext a b
  simp only [Matrix.mul_apply, cnotGate, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cnotPerm c t b)]
  · simp only [↓reduceIte, mul_one, cnotPerm_involutive hct]
  · intro x _ hx
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh hx), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem cnotGate_unitary {S : ℕ} {c t : Fin S} (hct : c ≠ t) :
    (cnotGate c t)ᴴ * cnotGate c t = 1 := by
  rw [cnotGate_conjTranspose hct, cnotGate_mul_self hct]

/-- Concrete `S`-qubit `R_ZZ(φ) = exp(-i (φ/2) Z_i Z_j)` diagonal two-qubit entangling gate. -/
noncomputable def rzzGate {S : ℕ} (i j : Fin S) (φ : ℝ) : Matrix (QReg S) (QReg S) ℂ :=
  Matrix.diagonal fun b =>
    if b i = b j then Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))
    else Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))

theorem rzzGate_unitary {S : ℕ} (i j : Fin S) (φ : ℝ) :
    (rzzGate i j φ)ᴴ * rzzGate i j φ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rzzGate, Matrix.diagonal_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases hij : a i = a j
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hij hn)]
        exact conj_exp_neg_I_mul_self (φ / 2)
      · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hij)]
        exact conj_exp_I_mul_self (φ / 2)
    · simp [hab]
  · intro x _ hxa
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh hxa), star_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Appendix A.1 (Fig. 4, c002)**: Exact matrix identity decomposing the two-qubit `R_ZZ(φ)`
gate on wires `(i, j)` (`i ≠ j`) as `CNOT_{i → j} · (I ⊗ R_Z(φ)_j) · CNOT_{i → j}` with zero
global phase discrepancy. -/
theorem rzzGate_eq_cnot_rz_cnot {S : ℕ} {i j : Fin S} (hij : i ≠ j) (φ : ℝ) :
    rzzGate i j φ = cnotGate i j * lift1 j (gateRZ φ) * cnotGate i j := by
  ext a b
  have hconj :
      (cnotGate i j * lift1 j (gateRZ φ) * cnotGate i j) a b =
        lift1 j (gateRZ φ) (cnotPerm i j a) (cnotPerm i j b) := by
    simp only [Matrix.mul_apply, cnotGate, Matrix.of_apply]
    rw [Finset.sum_eq_single (cnotPerm i j b)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (cnotPerm i j a)]
      · simp [cnotPerm_involutive hij]
      · intro x _ hxa
        have hne : a ≠ cnotPerm i j x := by
          intro h
          apply hxa
          rw [h, cnotPerm_involutive hij]
        rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro x _ hxb
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh hxb), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hconj]
  simp only [rzzGate, lift1, gateRZ, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, cnotPerm, Function.update_self]
    cases h1 : a i <;> cases h2 : a j <;> simp
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hab)]
    by_cases hneq : ∀ k : Fin S, k ≠ j → cnotPerm i j a k = cnotPerm i j b k
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hneq hn)]
      have hne_j : cnotPerm i j a j ≠ cnotPerm i j b j := by
        intro heq
        apply hab
        have hperm : cnotPerm i j a = cnotPerm i j b := by
          funext k
          by_cases hk : k = j
          · subst hk; exact heq
          · exact hneq k hk
        have := congrArg (cnotPerm i j) hperm
        simpa [cnotPerm_involutive hij] using this
      exact (ite_eq_right_iff.mpr (fun hh => absurd hh hne_j)).symm
    · exact (ite_eq_right_iff.mpr (fun hh => absurd hh hneq)).symm

/-! ### Elementary gate-list compiler and exact resource counters -/

/-- Elementary native gate set for `PowerQnn20` circuits on `S` qubits. -/
inductive QGate (S : ℕ) where
  | H (q : Fin S)
  | RZ (q : Fin S) (φ : ℝ)
  | RY (q : Fin S) (θ : ℝ)
  | CNOT (c t : Fin S)

/-- Well-formedness predicate ensuring every `CNOT` acts on two distinct qubits. -/
def QGate.valid {S : ℕ} : QGate S → Prop
  | .H _ => True
  | .RZ _ _ => True
  | .RY _ _ => True
  | .CNOT c t => c ≠ t

/-- Matrix semantics of a single elementary gate on `QReg S`. -/
noncomputable def evalGate {S : ℕ} : QGate S → Matrix (QReg S) (QReg S) ℂ
  | .H q => lift1 q gateH
  | .RZ q φ => lift1 q (gateRZ φ)
  | .RY q θ => lift1 q (gateRY θ)
  | .CNOT c t => cnotGate c t

theorem evalGate_unitary {S : ℕ} {g : QGate S} (hg : g.valid) :
    (evalGate g)ᴴ * evalGate g = 1 := by
  cases g with
  | H q => exact lift1_unitary q gateH_unitary
  | RZ q φ => exact lift1_unitary q (gateRZ_unitary φ)
  | RY q θ => exact lift1_unitary q (gateRY_unitary θ)
  | CNOT c t => exact cnotGate_unitary hg

/-- Sequential circuit compiler: `[g₁, g₂, …, g_m]` compiles to `evalGate g_m * … * evalGate g₁`,
so `g₁` acts first on the input ket `|0^{⊗ S}⟩`. -/
noncomputable def compileCircuit {S : ℕ} (gs : List (QGate S)) : Matrix (QReg S) (QReg S) ℂ :=
  gs.foldl (fun acc g => evalGate g * acc) 1

theorem compileCircuit_nil {S : ℕ} : compileCircuit ([] : List (QGate S)) = 1 := rfl

theorem compileCircuit_singleton {S : ℕ} (g : QGate S) :
    compileCircuit [g] = evalGate g := by
  simp [compileCircuit]

private lemma foldl_mul_left {S : ℕ} (gs : List (QGate S)) (M : Matrix (QReg S) (QReg S) ℂ) :
    gs.foldl (fun acc g => evalGate g * acc) M = compileCircuit gs * M := by
  induction gs generalizing M with
  | nil => simp [compileCircuit]
  | cons g gs ih =>
      simp only [List.foldl_cons, compileCircuit, Matrix.mul_one]
      rw [ih (evalGate g * M), ih (evalGate g), Matrix.mul_assoc]

theorem compileCircuit_append {S : ℕ} (gs₁ gs₂ : List (QGate S)) :
    compileCircuit (gs₁ ++ gs₂) = compileCircuit gs₂ * compileCircuit gs₁ := by
  unfold compileCircuit
  rw [List.foldl_append]
  exact foldl_mul_left gs₂ _

theorem compileCircuit_cons {S : ℕ} (g : QGate S) (gs : List (QGate S)) :
    compileCircuit (g :: gs) = compileCircuit gs * evalGate g := by
  have := compileCircuit_append [g] gs
  simpa [compileCircuit_singleton] using this

theorem compileCircuit_unitary {S : ℕ} (gs : List (QGate S))
    (hvalid : ∀ g ∈ gs, g.valid) :
    (compileCircuit gs)ᴴ * compileCircuit gs = 1 := by
  induction gs with
  | nil => simp [compileCircuit]
  | cons g gs ih =>
      rw [compileCircuit_cons, Matrix.conjTranspose_mul]
      have hg : g.valid := hvalid g (List.mem_cons_self ..)
      have hgs : ∀ g' ∈ gs, g'.valid := fun g' hg' => hvalid g' (List.mem_cons_of_mem _ hg')
      calc (evalGate g)ᴴ * (compileCircuit gs)ᴴ * (compileCircuit gs * evalGate g)
          = (evalGate g)ᴴ * (((compileCircuit gs)ᴴ * compileCircuit gs) * evalGate g) := by
              simp only [Matrix.mul_assoc]
        _ = (evalGate g)ᴴ * (1 * evalGate g) := by rw [ih hgs]
        _ = (evalGate g)ᴴ * evalGate g := by rw [Matrix.one_mul]
        _ = 1 := evalGate_unitary hg

/-- Gate counters for native gate types. -/
def countH {S : ℕ} (gs : List (QGate S)) : ℕ :=
  gs.countP fun g => match g with | .H _ => true | _ => false

def countRZ {S : ℕ} (gs : List (QGate S)) : ℕ :=
  gs.countP fun g => match g with | .RZ _ _ => true | _ => false

def countRY {S : ℕ} (gs : List (QGate S)) : ℕ :=
  gs.countP fun g => match g with | .RY _ _ => true | _ => false

def countCNOT {S : ℕ} (gs : List (QGate S)) : ℕ :=
  gs.countP fun g => match g with | .CNOT _ _ => true | _ => false

theorem countH_append {S : ℕ} (a b : List (QGate S)) :
    countH (a ++ b) = countH a + countH b := List.countP_append ..
theorem countRZ_append {S : ℕ} (a b : List (QGate S)) :
    countRZ (a ++ b) = countRZ a + countRZ b := List.countP_append ..
theorem countRY_append {S : ℕ} (a b : List (QGate S)) :
    countRY (a ++ b) = countRY a + countRY b := List.countP_append ..
theorem countCNOT_append {S : ℕ} (a b : List (QGate S)) :
    countCNOT (a ++ b) = countCNOT a + countCNOT b := List.countP_append ..

private lemma countH_flatMap_const {α : Type*} {S : ℕ} (l : List α) (f : α → List (QGate S))
    (c : ℕ) (h : ∀ a ∈ l, countH (f a) = c) :
    countH (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp [countH]
  | cons a l ih =>
      rw [List.flatMap_cons, countH_append, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons]
      ring

private lemma countRZ_flatMap_const {α : Type*} {S : ℕ} (l : List α) (f : α → List (QGate S))
    (c : ℕ) (h : ∀ a ∈ l, countRZ (f a) = c) :
    countRZ (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp [countRZ]
  | cons a l ih =>
      rw [List.flatMap_cons, countRZ_append, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons]
      ring

private lemma countRY_flatMap_const {α : Type*} {S : ℕ} (l : List α) (f : α → List (QGate S))
    (c : ℕ) (h : ∀ a ∈ l, countRY (f a) = c) :
    countRY (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp [countRY]
  | cons a l ih =>
      rw [List.flatMap_cons, countRY_append, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons]
      ring

private lemma countCNOT_flatMap_const {α : Type*} {S : ℕ} (l : List α) (f : α → List (QGate S))
    (c : ℕ) (h : ∀ a ∈ l, countCNOT (f a) = c) :
    countCNOT (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp [countCNOT]
  | cons a l ih =>
      rw [List.flatMap_cons, countCNOT_append, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons]
      ring

private lemma countP_map_const {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) (b : Bool)
    (h : ∀ a ∈ l, p (f a) = b) :
    (l.map f).countP p = if b then l.length else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.countP_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      cases b <;> simp

/-! ### Ordered all-pairs and linear-entanglement qubit lists -/

/-- Canonical list of all ordered qubit pairs `(i, j)` with `i < j` on `S` qubits. -/
def allPairs (S : ℕ) : List (Fin S × Fin S) :=
  (List.finRange S).flatMap fun i =>
    ((List.finRange S).filter fun j => decide (i < j)).map fun j => (i, j)

theorem allPairs_lt {S : ℕ} {p : Fin S × Fin S} (hp : p ∈ allPairs S) : p.1 < p.2 := by
  unfold allPairs at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hp
  rcases hp with ⟨i, j, hij, rfl⟩
  exact hij

theorem allPairs_ne {S : ℕ} {p : Fin S × Fin S} (hp : p ∈ allPairs S) : p.1 ≠ p.2 :=
  ne_of_lt (allPairs_lt hp)

theorem allPairs_nodup (S : ℕ) : (allPairs S).Nodup := by
  unfold allPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_finRange S).filter _).map fun j₁ j₂ h => (Prod.mk.inj h).2
  · refine (List.nodup_finRange S).imp ?_
    intro i₁ i₂ hne p hp₁ hp₂
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

theorem allPairs_length (S : ℕ) : (allPairs S).length = S.choose 2 := by
  have hmem : ∀ p : Fin S × Fin S, p ∈ allPairs S ↔ p.1 < p.2 := by
    intro ⟨i, j⟩
    unfold allPairs
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
    · intro hij; exact ⟨i, j, hij, rfl, rfl⟩
  have hset : (allPairs S).toFinset = Finset.univ.filter fun p : Fin S × Fin S => p.1 < p.2 := by
    ext p
    simp [List.mem_toFinset, hmem]
  have hcard : (allPairs S).length = (allPairs S).toFinset.card :=
    (List.toFinset_card_of_nodup (allPairs_nodup S)).symm
  rw [hcard, hset]
  exact (ansatz_angle_and_pair_counts 0 S).2

/-- Nearest-neighbor linear-entanglement qubit pairs `((k, k+1))` on `S` qubits (Fig. 10, c018). -/
def linearPairs (S : ℕ) : List (Fin S × Fin S) :=
  (List.finRange (S - 1)).map fun k =>
    (⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)

theorem linearPairs_length (S : ℕ) : (linearPairs S).length = S - 1 := by
  simp [linearPairs]

theorem linearPairs_ne {S : ℕ} {p : Fin S × Fin S} (hp : p ∈ linearPairs S) : p.1 ≠ p.2 := by
  unfold linearPairs at hp
  simp only [List.mem_map, List.mem_finRange, true_and] at hp
  rcases hp with ⟨k, rfl⟩
  intro h
  have hv := congrArg Fin.val h
  simp only at hv
  omega

/-! ### Feature Maps (`U_x`, easy feature map) and Variational Circuits (`G_θ`, linear hardware) -/

/-- Layer of `S` Hadamard gates across all qubits `0, …, S - 1`. -/
def hadamardLayer (S : ℕ) : List (QGate S) :=
  (List.finRange S).map QGate.H

/-- Layer of local `R_Z(x_q)` gates across all qubits `0, …, S - 1`. -/
def rzLayer (S : ℕ) (x : Fin S → ℝ) : List (QGate S) :=
  (List.finRange S).map fun q => QGate.RZ q (x q)

/-- Layer of local `R_Y(θ_q)` gates across all qubits `0, …, S - 1`. -/
def ryLayer (S : ℕ) (θ : Fin S → ℝ) : List (QGate S) :=
  (List.finRange S).map fun q => QGate.RY q (θ q)

/-- Compiled 3-gate `R_ZZ` block `[CNOT i j, RZ j φ, CNOT i j]` (App. A.1 Fig. 4). -/
def rzzBlock {S : ℕ} (i j : Fin S) (φ : ℝ) : List (QGate S) :=
  [.CNOT i j, .RZ j φ, .CNOT i j]

theorem compileCircuit_rzzBlock {S : ℕ} {i j : Fin S} (hij : i ≠ j) (φ : ℝ) :
    compileCircuit (rzzBlock i j φ) = rzzGate i j φ := by
  unfold rzzBlock
  rw [compileCircuit_cons, compileCircuit_cons, compileCircuit_singleton]
  simp only [evalGate]
  exact (rzzGate_eq_cnot_rz_cnot hij φ).symm

/-- Pairwise higher-order `R_ZZ` encoding block over an arbitrary list of qubit pairs `pairs`,
with angle `(π - x_i)(π - x_j)` (App. A.1, p. 11). -/
noncomputable def rzzEncodingBlock {S : ℕ} (pairs : List (Fin S × Fin S)) (x : Fin S → ℝ) :
    List (QGate S) :=
  pairs.flatMap fun p => rzzBlock p.1 p.2 ((Real.pi - x p.1) * (Real.pi - x p.2))

/-- **Appendix A.1 (Fig. 4, c002)**: Full depth-2 higher-order ZZ feature map `U_x`:
`S` Hadamards followed by two repetitions of local `R_Z` and all-pairs `R_ZZ` layers. -/
noncomputable def zzFeatureMapCircuit (S : ℕ) (x : Fin S → ℝ) : List (QGate S) :=
  let rep := rzLayer S x ++ rzzEncodingBlock (allPairs S) x
  hadamardLayer S ++ rep ++ rep

/-- **Appendix A.1 (Fig. 4, c002)**: Easy classically-simulable feature map:
one `H` and one `R_Z(x_q)` per qubit, zero entangling gates. -/
def easyFeatureMapCircuit (S : ℕ) (x : Fin S → ℝ) : List (QGate S) :=
  hadamardLayer S ++ rzLayer S x

/-- Entangling CNOT layer over an arbitrary list of qubit pairs. -/
def cnotLayer {S : ℕ} (pairs : List (Fin S × Fin S)) : List (QGate S) :=
  pairs.map fun p => QGate.CNOT p.1 p.2

/-- **Appendix A.2 (Fig. 5, c003)**: Full depth-`D`, `S`-qubit variational ansatz `G_θ`:
initial `R_Y` layer followed by `D` repetitions of all-pairs `CNOT` block + `R_Y` layer. -/
def variationalAnsatzCircuit (D S : ℕ) (θ : Fin (D + 1) → Fin S → ℝ) : List (QGate S) :=
  ryLayer S (θ 0) ++
    (List.finRange D).flatMap fun l =>
      cnotLayer (allPairs S) ++ ryLayer S (θ l.succ)

/-- **Appendix C.4 (Fig. 10, c018)**: Hardware linear-entanglement depth-2 feature map. -/
noncomputable def linearFeatureMapCircuit (S : ℕ) (x : Fin S → ℝ) : List (QGate S) :=
  let rep := rzLayer S x ++ rzzEncodingBlock (linearPairs S) x
  hadamardLayer S ++ rep ++ rep

/-- **Appendix C.4 (Fig. 10, c018)**: Hardware linear-entanglement variational ansatz `G_θ^lin`. -/
def linearVariationalCircuit (D S : ℕ) (θ : Fin (D + 1) → Fin S → ℝ) : List (QGate S) :=
  ryLayer S (θ 0) ++
    (List.finRange D).flatMap fun l =>
      cnotLayer (linearPairs S) ++ ryLayer S (θ l.succ)

private lemma two_mul_choose_two (S : ℕ) : 2 * S.choose 2 = S * (S - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S).two_dvd

private lemma count_hadamardLayer (S : ℕ) :
    countH (hadamardLayer S) = S ∧ countRZ (hadamardLayer S) = 0 ∧
    countRY (hadamardLayer S) = 0 ∧ countCNOT (hadamardLayer S) = 0 := by
  unfold countH countRZ countRY countCNOT hadamardLayer
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countP_map_const _ _ _ true (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp

private lemma count_rzLayer (S : ℕ) (x : Fin S → ℝ) :
    countH (rzLayer S x) = 0 ∧ countRZ (rzLayer S x) = S ∧
    countRY (rzLayer S x) = 0 ∧ countCNOT (rzLayer S x) = 0 := by
  unfold countH countRZ countRY countCNOT rzLayer
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ true (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp

private lemma count_ryLayer (S : ℕ) (θ : Fin S → ℝ) :
    countH (ryLayer S θ) = 0 ∧ countRZ (ryLayer S θ) = 0 ∧
    countRY (ryLayer S θ) = S ∧ countCNOT (ryLayer S θ) = 0 := by
  unfold countH countRZ countRY countCNOT ryLayer
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ true (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp

private lemma count_cnotLayer {S : ℕ} (pairs : List (Fin S × Fin S)) :
    countH (cnotLayer pairs) = 0 ∧ countRZ (cnotLayer pairs) = 0 ∧
    countRY (cnotLayer pairs) = 0 ∧ countCNOT (cnotLayer pairs) = pairs.length := by
  unfold countH countRZ countRY countCNOT cnotLayer
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ false (fun _ _ => rfl)]; simp
  · rw [countP_map_const _ _ _ true (fun _ _ => rfl)]; simp

private lemma count_rzzEncodingBlock {S : ℕ} (pairs : List (Fin S × Fin S)) (x : Fin S → ℝ) :
    countH (rzzEncodingBlock pairs x) = 0 ∧
    countRZ (rzzEncodingBlock pairs x) = pairs.length ∧
    countRY (rzzEncodingBlock pairs x) = 0 ∧
    countCNOT (rzzEncodingBlock pairs x) = 2 * pairs.length := by
  unfold rzzEncodingBlock
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countH_flatMap_const _ _ 0 (fun _ _ => rfl), mul_zero]
  · rw [countRZ_flatMap_const _ _ 1 (fun _ _ => rfl), mul_one]
  · rw [countRY_flatMap_const _ _ 0 (fun _ _ => rfl), mul_zero]
  · rw [countCNOT_flatMap_const _ _ 2 (fun _ _ => rfl), mul_comm]

/-- **Appendix A.1 (Fig. 4, c002)**: Exact unitarity and exact native gate counts of the depth-2
higher-order ZZ feature map `U_x`:
`S` Hadamards, `2S` local `R_Z` + `S(S-1)` entangling `R_Z` (= `S(S+1)` total `R_Z`),
`2 S (S - 1)` CNOTs (from `S(S-1)` compiled `R_ZZ` gates), and `0` `R_Y` gates. -/
theorem zzFeatureMapCircuit_unitary_and_counts (S : ℕ) (x : Fin S → ℝ) :
    let gs := zzFeatureMapCircuit S x
    (compileCircuit gs)ᴴ * compileCircuit gs = 1 ∧
    countH gs = S ∧
    countRZ gs = 2 * S + S * (S - 1) ∧
    countCNOT gs = 2 * (S * (S - 1)) ∧
    countRY gs = 0 := by
  intro gs
  have hvalid : ∀ g ∈ gs, g.valid := by
    intro g hg
    dsimp [gs, zzFeatureMapCircuit, hadamardLayer, rzLayer, rzzEncodingBlock, rzzBlock] at hg
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with (⟨q, _, rfl⟩ | (⟨q, _, rfl⟩ | ⟨p, hp, rfl | rfl | rfl⟩)) |
        (⟨q, _, rfl⟩ | ⟨p, hp, rfl | rfl | rfl⟩)
    all_goals first | trivial | exact allPairs_ne hp
  have hh := count_hadamardLayer S
  have hrz := count_rzLayer S x
  have hrzz := count_rzzEncodingBlock (allPairs S) x
  have h2c := two_mul_choose_two S
  have hlen := allPairs_length S
  refine ⟨compileCircuit_unitary gs hvalid, ?_, ?_, ?_, ?_⟩
  · dsimp [gs, zzFeatureMapCircuit]
    simp only [countH_append, hh.1, hrz.1, hrzz.1]; omega
  · dsimp [gs, zzFeatureMapCircuit]
    simp only [countRZ_append, hh.2.1, hrz.2.1, hrzz.2.1, hlen]; omega
  · dsimp [gs, zzFeatureMapCircuit]
    simp only [countCNOT_append, hh.2.2.2, hrz.2.2.2, hrzz.2.2.2, hlen]; omega
  · dsimp [gs, zzFeatureMapCircuit]
    simp only [countRY_append, hh.2.2.1, hrz.2.2.1, hrzz.2.2.1]

private lemma compile_layer_mulVec_prodState {S : ℕ} (qs : List (Fin S)) (hnodup : qs.Nodup)
    (G : Fin S → QGate S) (U : Fin S → Matrix Bool Bool ℂ)
    (hG : ∀ q, evalGate (G q) = lift1 q (U q))
    (ψ : Fin S → Bool → ℂ) :
    (compileCircuit (qs.map G)).mulVec (prodState ψ) =
      prodState (fun q => if q ∈ qs then (U q).mulVec (ψ q) else ψ q) := by
  induction qs generalizing ψ with
  | nil =>
      simp [compileCircuit]
  | cons q qs ih =>
      rw [List.map_cons, compileCircuit_cons, ← Matrix.mulVec_mulVec, hG q,
        lift1_mulVec_prodState]
      have hq_not : q ∉ qs := (List.nodup_cons.mp hnodup).1
      have hqs_nd : qs.Nodup := (List.nodup_cons.mp hnodup).2
      rw [ih hqs_nd]
      congr 1
      funext j
      by_cases hj : j = q
      · subst hj
        simp [hq_not, Function.update_self]
      · simp [hj]

/-- **Appendix A.1 (Fig. 4, c002)**: Exact unitarity, zero-entangler resource counts (`S` H,
`S` RZ, `0` CNOT), and **separable product-state output** of the easy feature map on `|0^{⊗ S}⟩`. -/
theorem easyFeatureMapCircuit_unitary_counts_and_productState (S : ℕ) (x : Fin S → ℝ) :
    let gs := easyFeatureMapCircuit S x
    (compileCircuit gs)ᴴ * compileCircuit gs = 1 ∧
    countH gs = S ∧
    countRZ gs = S ∧
    countCNOT gs = 0 ∧
    (compileCircuit gs).mulVec (ketZeroReg S) =
      prodState (fun q =>
        (gateRZ (x q) * gateH).mulVec (fun b => if b then 0 else 1)) := by
  intro gs
  have hvalid : ∀ g ∈ gs, g.valid := by
    intro g hg
    dsimp [gs, easyFeatureMapCircuit, hadamardLayer, rzLayer] at hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> trivial
  have hh := count_hadamardLayer S
  have hrz := count_rzLayer S x
  have hprod : (compileCircuit gs).mulVec (ketZeroReg S) =
      prodState (fun q => (gateRZ (x q) * gateH).mulVec (fun b => if b then 0 else 1)) := by
    dsimp [gs, easyFeatureMapCircuit]
    rw [compileCircuit_append, ← Matrix.mulVec_mulVec, ketZeroReg_eq_prodState]
    have h1 := compile_layer_mulVec_prodState (List.finRange S) (List.nodup_finRange S)
      QGate.H (fun _ => gateH) (fun _ => rfl) (fun _ b => if b then 0 else 1)
    have h2 := compile_layer_mulVec_prodState (List.finRange S) (List.nodup_finRange S)
      (fun q => QGate.RZ q (x q)) (fun q => gateRZ (x q)) (fun _ => rfl)
      (fun _ => gateH.mulVec (fun b => if b then 0 else 1))
    have h1' : (compileCircuit (hadamardLayer S)).mulVec
        (prodState (fun (_ : Fin S) (b : Bool) => if b then 0 else 1)) =
        prodState (fun _ => gateH.mulVec (fun b => if b then 0 else 1)) := by
      simpa [hadamardLayer, List.mem_finRange] using h1
    rw [h1']
    have h2' : (compileCircuit (rzLayer S x)).mulVec
        (prodState (fun _ => gateH.mulVec (fun b => if b then 0 else 1))) =
        prodState (fun q => (gateRZ (x q)).mulVec (gateH.mulVec (fun b => if b then 0 else 1))) := by
      simpa [rzLayer, List.mem_finRange] using h2
    rw [h2']
    congr 1
    funext q
    rw [Matrix.mulVec_mulVec]
  refine ⟨compileCircuit_unitary gs hvalid, ?_, ?_, ?_, hprod⟩
  · dsimp [gs, easyFeatureMapCircuit]; rw [countH_append, hh.1, hrz.1, add_zero]
  · dsimp [gs, easyFeatureMapCircuit]; rw [countRZ_append, hh.2.1, hrz.2.1, zero_add]
  · dsimp [gs, easyFeatureMapCircuit]; rw [countCNOT_append, hh.2.2.2, hrz.2.2.2]

/-- **Appendix A.2 (Fig. 5, c003)**: Exact unitarity and exact resource counts of the full
depth-`D`, `S`-qubit variational ansatz `G_θ`:
`(D + 1) S` trainable `R_Y` rotation angles, `D · C(S, 2)` CNOT gates (`2 · countCNOT = D S(S-1)`),
and `0` `H` / `R_Z` gates. -/
theorem variationalAnsatzCircuit_unitary_and_counts (D S : ℕ) (θ : Fin (D + 1) → Fin S → ℝ) :
    let gs := variationalAnsatzCircuit D S θ
    (compileCircuit gs)ᴴ * compileCircuit gs = 1 ∧
    countRY gs = variationalAngleCount D S ∧
    countCNOT gs = D * S.choose 2 ∧
    2 * countCNOT gs = D * (S * (S - 1)) ∧
    countH gs = 0 ∧
    countRZ gs = 0 := by
  intro gs
  have hvalid : ∀ g ∈ gs, g.valid := by
    intro g hg
    dsimp [gs, variationalAnsatzCircuit, ryLayer, cnotLayer] at hg
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hg
    rcases hg with ⟨q, _, rfl⟩ | ⟨l, _, (⟨p, hp, rfl⟩ | ⟨q, _, rfl⟩)⟩
    · trivial
    · exact allPairs_ne hp
    · trivial
  have hcn := count_cnotLayer (allPairs S)
  have hlen := allPairs_length S
  have hRY : countRY gs = variationalAngleCount D S := by
    dsimp [gs, variationalAnsatzCircuit]
    rw [countRY_append, (count_ryLayer S (θ 0)).2.2.1,
      countRY_flatMap_const _ _ S (fun l _ => by
        rw [countRY_append, hcn.2.2.1, (count_ryLayer S (θ l.succ)).2.2.1, zero_add]),
      List.length_finRange]
    unfold variationalAngleCount; ring
  have hCN : countCNOT gs = D * S.choose 2 := by
    dsimp [gs, variationalAnsatzCircuit]
    rw [countCNOT_append, (count_ryLayer S (θ 0)).2.2.2, zero_add,
      countCNOT_flatMap_const _ _ (S.choose 2) (fun l _ => by
        rw [countCNOT_append, hcn.2.2.2, hlen, (count_ryLayer S (θ l.succ)).2.2.2, add_zero]),
      List.length_finRange]
  have h2CN : 2 * countCNOT gs = D * (S * (S - 1)) := by
    rw [hCN, ← mul_assoc, mul_comm 2 D, mul_assoc, two_mul_choose_two]
  have hH : countH gs = 0 := by
    dsimp [gs, variationalAnsatzCircuit]
    rw [countH_append, (count_ryLayer S (θ 0)).1, zero_add,
      countH_flatMap_const _ _ 0 (fun l _ => by
        rw [countH_append, hcn.1, (count_ryLayer S (θ l.succ)).1]), mul_zero]
  have hRZ : countRZ gs = 0 := by
    dsimp [gs, variationalAnsatzCircuit]
    rw [countRZ_append, (count_ryLayer S (θ 0)).2.1, zero_add,
      countRZ_flatMap_const _ _ 0 (fun l _ => by
        rw [countRZ_append, hcn.2.1, (count_ryLayer S (θ l.succ)).2.1]), mul_zero]
  exact ⟨compileCircuit_unitary gs hvalid, hRY, hCN, h2CN, hH, hRZ⟩

/-- **Appendix A.2 (c003, asymptotic scaling)**: Two-sided `Θ(D S)` trainable parameter scaling
and `Θ(D S²)` CNOT gate scaling for the all-pairs variational ansatz whenever `D ≥ 1, S ≥ 2`. -/
theorem variationalAnsatz_asymptotic_scaling {D S : ℕ} (hD : 1 ≤ D) (hS : 2 ≤ S) :
    ((D : ℝ) * (S : ℝ) ≤ (variationalAngleCount D S : ℝ) ∧
      (variationalAngleCount D S : ℝ) ≤ 2 * (D : ℝ) * (S : ℝ)) ∧
    ((1 / 4 : ℝ) * (D : ℝ) * (S : ℝ) ^ 2 ≤ ((D * S.choose 2 : ℕ) : ℝ) ∧
      ((D * S.choose 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (D : ℝ) * (S : ℝ) ^ 2) := by
  have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hSr : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have h2c : (2 : ℝ) * ((S.choose 2 : ℕ) : ℝ) = (S : ℝ) * ((S : ℝ) - 1) := by
    have hnat : 2 * S.choose 2 = S * (S - 1) := two_mul_choose_two S
    have hcast : ((2 * S.choose 2 : ℕ) : ℝ) = ((S * (S - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ S)] at hcast
    exact hcast
  constructor
  · unfold variationalAngleCount
    push_cast
    constructor <;> nlinarith
  · push_cast
    have hch_lo : (1 / 4 : ℝ) * (S : ℝ) ^ 2 ≤ (S.choose 2 : ℝ) := by nlinarith
    have hch_hi : (S.choose 2 : ℝ) ≤ (1 / 2 : ℝ) * (S : ℝ) ^ 2 := by nlinarith
    constructor <;> nlinarith

/-- **Section 4.2 & Appendix C.4 (Fig. 10, c018)**: Unitarity, exact gate counts, and CNOT savings
of the hardware linear-entanglement QNN circuit (`linearFeatureMapCircuit ++ linearVariationalCircuit`),
together with exact `ibmq_montreal` 27-qubit / Iris resource accounting (`S = 4 ≤ 27`, `D = 1`,
`d = 8`, `15` linear CNOTs vs `30` all-pairs CNOTs, `100 × 100` simulated updates vs `33` hardware
steps). -/
theorem hardwareLinearQnn_unitary_and_c018_accounting (D S : ℕ)
    (x : Fin S → ℝ) (θ : Fin (D + 1) → Fin S → ℝ) :
    let gsFeat := linearFeatureMapCircuit S x
    let gsAns := linearVariationalCircuit D S θ
    let gsFull := gsFeat ++ gsAns
    (compileCircuit gsFull)ᴴ * compileCircuit gsFull = 1 ∧
    countH gsFull = S ∧
    countRZ gsFull = 2 * S + 2 * (S - 1) ∧
    countRY gsFull = variationalAngleCount D S ∧
    countCNOT gsFeat = 4 * (S - 1) ∧
    countCNOT gsAns = D * (S - 1) ∧
    countCNOT gsFull = (D + 4) * (S - 1) ∧
    (4 ≤ 27 ∧ variationalAngleCount 1 4 = 8 ∧
      (1 + 4) * (4 - 1) = 15 ∧ 2 * (4 * (4 - 1)) + 1 * ((4 : ℕ).choose 2) = 30 ∧
      100 * 100 = 10000 ∧ 100 * 100 * 100 = 1000000 ∧ 33 * 100 = 3300) := by
  intro gsFeat gsAns gsFull
  have hvalid : ∀ g ∈ gsFull, g.valid := by
    intro g hg
    dsimp [gsFull, gsFeat, gsAns, linearFeatureMapCircuit, linearVariationalCircuit,
      hadamardLayer, rzLayer, ryLayer, rzzEncodingBlock, rzzBlock, cnotLayer] at hg
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with ((⟨q, _, rfl⟩ | (⟨q, _, rfl⟩ | ⟨p, hp, rfl | rfl | rfl⟩)) |
        (⟨q, _, rfl⟩ | ⟨p, hp, rfl | rfl | rfl⟩)) |
        (⟨q, _, rfl⟩ | ⟨l, _, (⟨p, hp, rfl⟩ | ⟨q, _, rfl⟩)⟩)
    all_goals first | trivial | exact linearPairs_ne hp
  have hh := count_hadamardLayer S
  have hrz := count_rzLayer S x
  have hrzz := count_rzzEncodingBlock (linearPairs S) x
  have hcn := count_cnotLayer (linearPairs S)
  have hlen := linearPairs_length S
  have hH_feat : countH gsFeat = S := by
    dsimp [gsFeat, linearFeatureMapCircuit]
    simp only [countH_append, hh.1, hrz.1, hrzz.1]; omega
  have hH_ans : countH gsAns = 0 := by
    dsimp [gsAns, linearVariationalCircuit]
    rw [countH_append, (count_ryLayer S (θ 0)).1, zero_add,
      countH_flatMap_const _ _ 0 (fun l _ => by
        rw [countH_append, hcn.1, (count_ryLayer S (θ l.succ)).1]), mul_zero]
  have hRZ_feat : countRZ gsFeat = 2 * S + 2 * (S - 1) := by
    dsimp [gsFeat, linearFeatureMapCircuit]
    simp only [countRZ_append, hh.2.1, hrz.2.1, hrzz.2.1, hlen]; omega
  have hRZ_ans : countRZ gsAns = 0 := by
    dsimp [gsAns, linearVariationalCircuit]
    rw [countRZ_append, (count_ryLayer S (θ 0)).2.1, zero_add,
      countRZ_flatMap_const _ _ 0 (fun l _ => by
        rw [countRZ_append, hcn.2.1, (count_ryLayer S (θ l.succ)).2.1]), mul_zero]
  have hRY_feat : countRY gsFeat = 0 := by
    dsimp [gsFeat, linearFeatureMapCircuit]
    simp only [countRY_append, hh.2.2.1, hrz.2.2.1, hrzz.2.2.1]
  have hRY_ans : countRY gsAns = variationalAngleCount D S := by
    dsimp [gsAns, linearVariationalCircuit]
    rw [countRY_append, (count_ryLayer S (θ 0)).2.2.1,
      countRY_flatMap_const _ _ S (fun l _ => by
        rw [countRY_append, hcn.2.2.1, (count_ryLayer S (θ l.succ)).2.2.1, zero_add]),
      List.length_finRange]
    unfold variationalAngleCount; ring
  have hCN_feat : countCNOT gsFeat = 4 * (S - 1) := by
    dsimp [gsFeat, linearFeatureMapCircuit]
    simp only [countCNOT_append, hh.2.2.2, hrz.2.2.2, hrzz.2.2.2, hlen]; omega
  have hCN_ans : countCNOT gsAns = D * (S - 1) := by
    dsimp [gsAns, linearVariationalCircuit]
    rw [countCNOT_append, (count_ryLayer S (θ 0)).2.2.2, zero_add,
      countCNOT_flatMap_const _ _ (S - 1) (fun l _ => by
        rw [countCNOT_append, hcn.2.2.2, hlen, (count_ryLayer S (θ l.succ)).2.2.2, add_zero]),
      List.length_finRange]
  refine ⟨compileCircuit_unitary gsFull hvalid, ?_, ?_, ?_, hCN_feat, hCN_ans, ?_, ?_⟩
  · dsimp [gsFull]; rw [countH_append, hH_feat, hH_ans, add_zero]
  · dsimp [gsFull]; rw [countRZ_append, hRZ_feat, hRZ_ans, add_zero]
  · dsimp [gsFull]; rw [countRY_append, hRY_feat, hRY_ans, zero_add]
  · dsimp [gsFull]; rw [countCNOT_append, hCN_feat, hCN_ans]; ring
  · unfold variationalAngleCount
    decide

/-! ### Full QNN State Preparation and Parity-Readout Born Classifier (§2 Fig. 1, c001) -/

/-- Full quantum neural network state `|g_θ(x)⟩ = G_θ U_x |0^{⊗ S}⟩` prepared by the compiled
higher-order ZZ feature map followed by the depth-`D` all-pairs variational ansatz. -/
noncomputable def qnnState (D S : ℕ) (x : Fin S → ℝ) (θ : Fin (D + 1) → Fin S → ℝ) :
    QReg S → ℂ :=
  (compileCircuit (zzFeatureMapCircuit S x ++ variationalAnsatzCircuit D S θ)).mulVec
    (ketZeroReg S)

private lemma unitary_mulVec_normSq_sum {S : ℕ} {U : Matrix (QReg S) (QReg S) ℂ}
    (hU : Uᴴ * U = 1) (ψ : QReg S → ℂ) :
    ∑ b : QReg S, ‖(U.mulVec ψ) b‖ ^ 2 = ∑ b : QReg S, ‖ψ b‖ ^ 2 := by
  have hinner :
      (star (U.mulVec ψ) ⬝ᵥ U.mulVec ψ) = star ψ ⬝ᵥ ψ := by
    calc star (U.mulVec ψ) ⬝ᵥ U.mulVec ψ
        = (star ψ ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ ψ) := by rw [Matrix.star_mulVec]
      _ = star ψ ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ ψ)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star ψ ⬝ᵥ ((Uᴴ * U) *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]
      _ = star ψ ⬝ᵥ ψ := by rw [hU, Matrix.one_mulVec]
  have hre : ∀ v : QReg S → ℂ, (star v ⬝ᵥ v).re = ∑ b : QReg S, ‖v b‖ ^ 2 := fun v => by
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.star_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hre, hinner, hre]

theorem qnnState_normSq_sum_eq_one (D S : ℕ) (x : Fin S → ℝ) (θ : Fin (D + 1) → Fin S → ℝ) :
    ∑ b : QReg S, ‖qnnState D S x θ b‖ ^ 2 = 1 := by
  unfold qnnState
  have hU_feat := (zzFeatureMapCircuit_unitary_and_counts S x).1
  have hU_ans := (variationalAnsatzCircuit_unitary_and_counts D S θ).1
  have hU_full :
      (compileCircuit (zzFeatureMapCircuit S x ++ variationalAnsatzCircuit D S θ))ᴴ *
        compileCircuit (zzFeatureMapCircuit S x ++ variationalAnsatzCircuit D S θ) = 1 := by
    rw [compileCircuit_append, Matrix.conjTranspose_mul]
    calc (compileCircuit (zzFeatureMapCircuit S x))ᴴ *
            (compileCircuit (variationalAnsatzCircuit D S θ))ᴴ *
            (compileCircuit (variationalAnsatzCircuit D S θ) *
              compileCircuit (zzFeatureMapCircuit S x))
        = (compileCircuit (zzFeatureMapCircuit S x))ᴴ *
            (((compileCircuit (variationalAnsatzCircuit D S θ))ᴴ *
              compileCircuit (variationalAnsatzCircuit D S θ)) *
              compileCircuit (zzFeatureMapCircuit S x)) := by simp only [Matrix.mul_assoc]
      _ = (compileCircuit (zzFeatureMapCircuit S x))ᴴ *
            compileCircuit (zzFeatureMapCircuit S x) := by rw [hU_ans, Matrix.one_mul]
      _ = 1 := hU_feat
  rw [unitary_mulVec_normSq_sum hU_full]
  unfold ketZeroReg
  rw [Finset.sum_eq_single (fun _ : Fin S => false)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Born computational-basis measurement distribution of the compiled QNN state `|g_θ(x)⟩`. -/
noncomputable def qnnBornDist (D S : ℕ) (x : Fin S → ℝ) (θ : Fin (D + 1) → Fin S → ℝ) :
    FinDist (QReg S) where
  prob b := ‖qnnState D S x θ b‖ ^ 2
  nonneg _ := sq_nonneg _
  sum_one := qnnState_normSq_sum_eq_one D S x θ

/-- Parity sign `(-1)^{|b|}` = eigenvalue of the global Pauli observable `Z^{⊗ S}` on `|b⟩`. -/
def paritySign {S : ℕ} (b : QReg S) : ℝ :=
  if isEvenParity b then 1 else -1

/-- Eigenvalue identity: `paritySign b = ∏_{q : Fin S} (-1)^{b_q}` (`Z^{⊗ S} |b⟩ = paritySign b |b⟩`). -/
theorem paritySign_eq_prod_Z {S : ℕ} (b : QReg S) :
    paritySign b = ∏ q : Fin S, (if b q then (-1 : ℝ) else 1) := by
  have hprod :
      (∏ q : Fin S, (if b q then (-1 : ℝ) else 1)) =
        (-1 : ℝ) ^ (Finset.univ.filter fun q : Fin S => b q = true).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin S => b q = true)]
    have h1 :
        (∏ q ∈ Finset.univ.filter (fun q : Fin S => b q = true),
          (if b q then (-1 : ℝ) else 1)) =
          (-1 : ℝ) ^ (Finset.univ.filter fun q : Fin S => b q = true).card := by
      have hcongr :
          (∏ q ∈ Finset.univ.filter (fun q : Fin S => b q = true),
            (if b q then (-1 : ℝ) else 1)) =
            ∏ _q ∈ Finset.univ.filter (fun q : Fin S => b q = true), (-1 : ℝ) :=
        Finset.prod_congr rfl fun q hq => by
          have hb : b q = true := (Finset.mem_filter.mp hq).2
          simp [hb]
      rw [hcongr, Finset.prod_const]
    have h2 :
        (∏ q ∈ Finset.univ.filter (fun q : Fin S => ¬ b q = true),
          (if b q then (-1 : ℝ) else 1)) = 1 :=
      Finset.prod_eq_one fun q hq => by
        have hb : ¬ b q = true := (Finset.mem_filter.mp hq).2
        simp [hb]
    rw [h1, h2, mul_one]
  rw [hprod]
  unfold paritySign isEvenParity
  set k := (Finset.univ.filter fun q : Fin S => b q = true).card
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : (k % 2 == 0) = true := by
      rw [beq_iff_eq]; omega
    rw [hmod]
    simp only [↓reduceIte, hm, ← two_mul, pow_mul]
    norm_num
  · have hmod : (k % 2 == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [hmod]
    simp only [Bool.false_eq_true, ↓reduceIte, hm, pow_add, pow_mul]
    norm_num

/-- Diagonal `S`-qubit Pauli observable `Z^{⊗ S}` on `QReg S`. -/
def pauliZAll (S : ℕ) : Matrix (QReg S) (QReg S) ℂ :=
  Matrix.diagonal fun b => (paritySign b : ℂ)

/-- **Section 2 (Fig. 1, c001)**: For the compiled QNN state `|g_θ(x)⟩ = G_θ U_x |0^{⊗ S}⟩`,
the Born even/odd parity probabilities sum to `1` and satisfy
`p_even = (1 + ⟨Z^{⊗ S}⟩) / 2` and `p_odd = (1 - ⟨Z^{⊗ S}⟩) / 2`, where
`⟨Z^{⊗ S}⟩ = Re ⟨g_θ(x) | Z^{⊗ S} | g_θ(x)⟩`. -/
theorem qnn_parity_readout_eq_half_one_pm_pauliZ (D S : ℕ)
    (x : Fin S → ℝ) (θ : Fin (D + 1) → Fin S → ℝ) :
    let p := qnnBornDist D S x θ
    let ψ := qnnState D S x θ
    let pEven := eventProb p (Finset.univ.filter fun b => isEvenParity b = true)
    let pOdd  := eventProb p (Finset.univ.filter fun b => isEvenParity b = false)
    let expZ  := (star ψ ⬝ᵥ (pauliZAll S).mulVec ψ).re
    pEven + pOdd = 1 ∧
    pEven = (1 + expZ) / 2 ∧
    pOdd = (1 - expZ) / 2 := by
  intro p ψ pEven pOdd expZ
  have hsum : pEven + pOdd = 1 := even_add_odd_parity_prob_eq_one p
  have hexp : expZ = pEven - pOdd := by
    have hre : expZ = ∑ b : QReg S, paritySign b * ‖ψ b‖ ^ 2 := by
      dsimp [expZ, pauliZAll]
      unfold dotProduct
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.star_apply, Matrix.mulVec_diagonal, Complex.star_def]
      have hmul :
          starRingEnd ℂ (ψ b) * ((paritySign b : ℂ) * ψ b) =
            (paritySign b : ℂ) * (ψ b * starRingEnd ℂ (ψ b)) := by ring
      rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hre]
    dsimp [pEven, pOdd, eventProb, p, qnnBornDist, ψ]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold paritySign
    cases isEvenParity b <;> simp
  refine ⟨hsum, by linarith, by linarith⟩

/-! ============================================================================================
    SECTION 2: Fisher Information, Empirical Convergence, Log-Loss / KL & Barren Plateaus
    (§3.1 Eq. (1) fn. 8, §3.4 p. 7 fn. 14; c004, c016, c017)
    ============================================================================================ -/

/-- **Section 3.1 & 3.4 (c004, c016)**: When `p(x, y; θ) = p_X(x) · p(y | x; θ)` with
`θ`-independent positive prior `p_X(x) > 0`, the joint log-likelihood derivative equals the
conditional log-likelihood derivative `∂_t log p(x, y; θ(t)) = ∂_t log p(y | x; θ(t))`. -/
theorem score_joint_eq_score_cond {pX : ℝ} (hpX : 0 < pX)
    {pCond : ℝ → ℝ} {t₀ dC : ℝ} (hpos : 0 < pCond t₀)
    (hderiv : HasDerivAt pCond dC t₀) :
    HasDerivAt (fun t => Real.log (pX * pCond t)) (dC / pCond t₀) t₀ ∧
    HasDerivAt (fun t => Real.log (pCond t)) (dC / pCond t₀) t₀ ∧
    deriv (fun t => Real.log (pX * pCond t)) t₀ = deriv (fun t => Real.log (pCond t)) t₀ := by
  have h1 : HasDerivAt (fun t => Real.log (pCond t)) (dC / pCond t₀) t₀ :=
    hderiv.log (ne_of_gt hpos)
  have h2 : HasDerivAt (fun t => Real.log (pX * pCond t)) (dC / pCond t₀) t₀ := by
    have hmul : HasDerivAt (fun t => pX * pCond t) (pX * dC) t₀ := hderiv.const_mul pX
    have hlog := hmul.log (ne_of_gt (mul_pos hpX hpos))
    convert hlog using 1
    field_simp [ne_of_gt hpX, ne_of_gt hpos]
  exact ⟨h2, h1, by rw [h2.deriv, h1.deriv]⟩

/-- **Section 3.4 (p. 7, c016)**: Under a `θ`-independent positive prior `p_X(x_i) > 0`, the
partial derivative of the empirical negative log-likelihood
`R_n(t) = -(1/n) ∑_{i=1}^n log p(y_i | x_i; t)` equals the negative sample mean of joint scores
`-(1/n) ∑_{i=1}^n ∂_t log(p_X(x_i) p(y_i | x_i; t))`. -/
theorem empNegLogLik_deriv_eq_neg_mean_joint_score {n : ℕ}
    (pX : Fin n → ℝ) (hpX : ∀ i, 0 < pX i)
    (pCond : Fin n → ℝ → ℝ) (dC : Fin n → ℝ) (t₀ : ℝ)
    (hpos : ∀ i, 0 < pCond i t₀)
    (hderiv : ∀ i, HasDerivAt (pCond i) (dC i) t₀) :
    HasDerivAt
      (fun t => -((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (pCond i t)))
      (-((1 / (n : ℝ)) * ∑ i : Fin n, deriv (fun t => Real.log (pX i * pCond i t)) t₀)) t₀ := by
  have hsum :
      HasDerivAt (fun t => ∑ i : Fin n, Real.log (pCond i t))
        (∑ i : Fin n, dC i / pCond i t₀) t₀ :=
    HasDerivAt.fun_sum fun i _ => (hderiv i).log (ne_of_gt (hpos i))
  have hscaled := (hsum.const_mul (1 / (n : ℝ))).neg
  convert hscaled using 1
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsc := score_joint_eq_score_cond (hpX i) (hpos i) (hderiv i)
  exact hsc.1.deriv

/-- Population negative log-likelihood `-E_{p_data}[log p_θ]`. -/
noncomputable def popNegLogLik {Z : Type*} [Fintype Z] (pData pModel : FinDist Z) : ℝ :=
  -expectedLogLikelihood pData pModel

/-- **Section 3.4 (fn. 14, c016)**: Exact identity relating population negative log-likelihood,
Shannon entropy, and KL divergence:
`-E_{p_data}[log p_θ] = H(p_data) + KL(p_data ‖ p_θ) ≥ H(p_data)`. -/
theorem popNegLogLik_eq_entropy_add_klDiv {Z : Type*} [Fintype Z]
    (pData pModel : FinDist Z) (hsupp : ∀ z, 0 < pData.prob z → 0 < pModel.prob z) :
    popNegLogLik pData pModel = shannonEntropy pData + klDiv pData pModel ∧
    shannonEntropy pData ≤ popNegLogLik pData pModel := by
  have hkl := klDiv_eq_neg_entropy_sub_logLikelihood pData pModel hsupp
  have hnn := klDiv_nonneg pData pModel hsupp
  unfold popNegLogLik
  exact ⟨by linarith, by linarith⟩

/-- **Section 3.4 (fn. 14, c016)**: Joint conditional log-loss / KL identity:
`-E_{r ⊗ c_data}[log(r ⊗ c_θ)] = H(r ⊗ c_data) + E_{x ~ r}[KL(c_data(x) ‖ c_θ(x))]`. -/
theorem popNegLogLik_joint_eq_entropy_add_expect_klDiv {X Y : Type*} [Fintype X] [Fintype Y]
    (r : FinDist X) (cData cModel : X → FinDist Y)
    (hsupp : ∀ x y, 0 < r.prob x → 0 < (cData x).prob y → 0 < (cModel x).prob y) :
    popNegLogLik (jointDist r cData) (jointDist r cModel) =
      shannonEntropy (jointDist r cData) + r.expect (fun x => klDiv (cData x) (cModel x)) := by
  have hsupp_joint : ∀ xy : X × Y, 0 < (jointDist r cData).prob xy →
      0 < (jointDist r cModel).prob xy := by
    rintro ⟨x, y⟩ hpos
    unfold jointDist at hpos ⊢
    simp only at hpos ⊢
    have hrx : 0 < r.prob x := by
      by_contra hle
      have h0 : r.prob x = 0 := le_antisymm (not_lt.mp hle) (r.nonneg x)
      rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hcy : 0 < (cData x).prob y := by
      by_contra hle
      have h0 : (cData x).prob y = 0 := le_antisymm (not_lt.mp hle) ((cData x).nonneg y)
      rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    exact mul_pos hrx (hsupp x y hrx hcy)
  rw [(popNegLogLik_eq_entropy_add_klDiv (jointDist r cData) (jointDist r cModel) hsupp_joint).1,
    klDiv_jointDist_eq_expect r cData cModel hsupp]

/-! ### Fundamental i.i.d. product-expectation identity and empirical Fisher LLN (`c004`) -/

/-- Exact factorization of product observables under the `k`-fold i.i.d. distribution `iidDist p k`. -/
theorem iidDist_expect_prod {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (k : ℕ)
    (h : Fin k → Ω → ℝ) :
    (iidDist p k).expect (fun ω => ∏ i : Fin k, h i (ω i)) = ∏ i : Fin k, p.expect (h i) := by
  unfold expect iidDist
  simp only
  have hmul : ∀ ω : Fin k → Ω,
      (∏ i : Fin k, p.prob (ω i)) * (∏ i : Fin k, h i (ω i)) =
        ∏ i : Fin k, (p.prob (ω i) * h i (ω i)) := fun ω =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  exact (Fintype.prod_sum fun (i : Fin k) (x : Ω) => p.prob x * h i x).symm

/-- Single-coordinate marginal expectation under `iidDist p k`. -/
theorem iidDist_expect_coord {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {k : ℕ}
    (i : Fin k) (f : Ω → ℝ) :
    (iidDist p k).expect (fun ω => f (ω i)) = p.expect f := by
  classical
  let h : Fin k → Ω → ℝ := fun m x => if m = i then f x else 1
  have hprod : ∀ ω : Fin k → Ω, (∏ m : Fin k, h m (ω m)) = f (ω i) := fun ω => by
    rw [Finset.prod_eq_single i]
    · simp [h]
    · intro m _ hmi; simp [h, hmi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1 : p.expect (fun _ => (1 : ℝ)) = 1 := by
    unfold expect; simp [p.sum_one]
  calc (iidDist p k).expect (fun ω => f (ω i))
      = (iidDist p k).expect (fun ω => ∏ m : Fin k, h m (ω m)) := by
          unfold expect
          refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hprod ω]
    _ = ∏ m : Fin k, p.expect (h m) := iidDist_expect_prod p k h
    _ = p.expect f := by
          rw [Finset.prod_eq_single i]
          · simp [h]
          · intro m _ hmi; simp [h, hmi, h1]
          · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pairwise coordinate independence under `iidDist p k`: for `i ≠ j`,
`E[f(ω_i) g(ω_j)] = E[f] · E[g]`. -/
theorem iidDist_expect_coord_mul {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {k : ℕ}
    {i j : Fin k} (hij : i ≠ j) (f g : Ω → ℝ) :
    (iidDist p k).expect (fun ω => f (ω i) * g (ω j)) = p.expect f * p.expect g := by
  classical
  let h : Fin k → Ω → ℝ := fun m x => if m = i then f x else if m = j then g x else 1
  have hprod : ∀ ω : Fin k → Ω, (∏ m : Fin k, h m (ω m)) = f (ω i) * g (ω j) := fun ω => by
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin k)))]
    · rw [Finset.prod_pair hij]
      simp [h, hij.symm]
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [h, hm.1, hm.2]
  have h1 : p.expect (fun _ => (1 : ℝ)) = 1 := by
    unfold expect; simp [p.sum_one]
  calc (iidDist p k).expect (fun ω => f (ω i) * g (ω j))
      = (iidDist p k).expect (fun ω => ∏ m : Fin k, h m (ω m)) := by
          unfold expect
          refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hprod ω]
    _ = ∏ m : Fin k, p.expect (h m) := iidDist_expect_prod p k h
    _ = p.expect f * p.expect g := by
          rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin k)))]
          · rw [Finset.prod_pair hij]
            simp [h, hij.symm]
          · intro m _ hm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            simp [h, hm.1, hm.2, h1]

/-- Exact variance of an empirical average `(1/k) ∑_m f(ω_m)` under `iidDist p k` equals
`Var_p(f) / k`. -/
theorem iidDist_empirical_mean_variance {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {k : ℕ}
    (hk : 1 ≤ k) (f : Ω → ℝ) :
    let μ := p.expect f
    (iidDist p k).expect (fun ω => ((1 / (k : ℝ)) * ∑ m : Fin k, f (ω m) - μ) ^ 2) =
      p.expect (fun x => (f x - μ) ^ 2) / (k : ℝ) := by
  intro μ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  let g : Ω → ℝ := fun x => f x - μ
  have hg_mean : p.expect g = 0 := by
    unfold expect g
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    exact sub_self μ
  have hrewrite : ∀ ω : Fin k → Ω,
      ((1 / (k : ℝ)) * ∑ m : Fin k, f (ω m) - μ) ^ 2 =
        (1 / (k : ℝ) ^ 2) * ∑ m₁ : Fin k, ∑ m₂ : Fin k, g (ω m₁) * g (ω m₂) := by
    intro ω
    have hdiff : (1 / (k : ℝ)) * ∑ m : Fin k, f (ω m) - μ =
        (1 / (k : ℝ)) * ∑ m : Fin k, g (ω m) := by
      dsimp [g]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hk_ne]
    rw [hdiff, mul_pow, sq (∑ m : Fin k, g (ω m)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    ring
  have hlin :
      (iidDist p k).expect (fun ω => (1 / (k : ℝ) ^ 2) *
          ∑ m₁ : Fin k, ∑ m₂ : Fin k, g (ω m₁) * g (ω m₂)) =
        (1 / (k : ℝ) ^ 2) * ∑ m₁ : Fin k, ∑ m₂ : Fin k,
          (iidDist p k).expect (fun ω => g (ω m₁) * g (ω m₂)) := by
    unfold expect
    rw [Finset.mul_sum]
    calc ∑ ω : Fin k → Ω, (iidDist p k).prob ω *
            ((1 / (k : ℝ) ^ 2) * ∑ m₁ : Fin k, ∑ m₂ : Fin k, g (ω m₁) * g (ω m₂))
        = ∑ ω : Fin k → Ω, ∑ m₁ : Fin k, ∑ m₂ : Fin k,
            (1 / (k : ℝ) ^ 2) * ((iidDist p k).prob ω * (g (ω m₁) * g (ω m₂))) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ => by ring
      _ = ∑ m₁ : Fin k, ∑ m₂ : Fin k, ∑ ω : Fin k → Ω,
            (1 / (k : ℝ) ^ 2) * ((iidDist p k).prob ω * (g (ω m₁) * g (ω m₂))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
      _ = ∑ m₁ : Fin k, (1 / (k : ℝ) ^ 2) * ∑ m₂ : Fin k,
            ∑ ω : Fin k → Ω, (iidDist p k).prob ω * (g (ω m₁) * g (ω m₂)) := by
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ => (Finset.mul_sum ..).symm
  calc (iidDist p k).expect (fun ω => ((1 / (k : ℝ)) * ∑ m : Fin k, f (ω m) - μ) ^ 2)
      = (iidDist p k).expect (fun ω => (1 / (k : ℝ) ^ 2) *
          ∑ m₁ : Fin k, ∑ m₂ : Fin k, g (ω m₁) * g (ω m₂)) := by
          unfold expect
          refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hrewrite ω]
    _ = (1 / (k : ℝ) ^ 2) * ∑ m₁ : Fin k, ∑ m₂ : Fin k,
          (iidDist p k).expect (fun ω => g (ω m₁) * g (ω m₂)) := hlin
    _ = (1 / (k : ℝ) ^ 2) * ∑ m₁ : Fin k, p.expect (fun x => g x ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_eq_single m₁]
          · have hsq := iidDist_expect_coord p m₁ (fun x => g x ^ 2)
            simpa [sq] using hsq
          · intro m₂ _ hm₂
            rw [iidDist_expect_coord_mul p (Ne.symm hm₂) g g, hg_mean, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ m₁) hmem
    _ = p.expect (fun x => (f x - μ) ^ 2) / (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [g]
          field_simp [hk_ne]

/-- Empirical Fisher information matrix `F̃_k(θ) = (1/k) ∑_{m=1}^k s(ω_m) s(ω_m)ᵀ` (Eq. 1). -/
noncomputable def empiricalFisher {Ω : Type*} {d k : ℕ}
    (s : Ω → Fin d → ℝ) (samples : Fin k → Ω) (i j : Fin d) : ℝ :=
  (1 / (k : ℝ)) * ∑ m : Fin k, s (samples m) i * s (samples m) j

theorem empiricalFisher_symm {Ω : Type*} {d k : ℕ}
    (s : Ω → Fin d → ℝ) (samples : Fin k → Ω) (i j : Fin d) :
    empiricalFisher s samples i j = empiricalFisher s samples j i := by
  unfold empiricalFisher
  congr 1
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem empiricalFisher_psd {Ω : Type*} {d k : ℕ}
    (s : Ω → Fin d → ℝ) (samples : Fin k → Ω) (v : Fin d → ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, v i * empiricalFisher s samples i j * v j := by
  have heq :
      ∑ i : Fin d, ∑ j : Fin d, v i * empiricalFisher s samples i j * v j =
        (1 / (k : ℝ)) * ∑ m : Fin k, (∑ i : Fin d, v i * s (samples m) i) ^ 2 := by
    unfold empiricalFisher
    have hinner : ∀ i : Fin d,
        ∑ j : Fin d, v i * ((1 / (k : ℝ)) * ∑ m : Fin k, s (samples m) i * s (samples m) j) * v j =
          (1 / (k : ℝ)) * ∑ m : Fin k, ∑ j : Fin d, (v i * s (samples m) i) * (v j * s (samples m) j) := by
      intro i
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sq, Finset.sum_mul]
  rw [heq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => sq_nonneg _)

/-- **Section 3.1 (Eq. 1 & fn. 8, c004)**: The empirical Fisher information matrix is unbiased,
satisfies the Chebyshev concentration tail `Pr(|F̃_k(i,j) - F(i,j)| ≥ ε) ≤ Var(s_i s_j) / (k ε²)`,
and converges entrywise in probability to `F` as `k → ∞` (`Filter.Tendsto`). -/
theorem empiricalFisher_unbiased_chebyshev_and_lln {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d : ℕ} (p : FinDist Ω) (s : Ω → Fin d → ℝ) (i j : Fin d) :
    (∀ k : ℕ, 1 ≤ k →
      (iidDist p k).expect (fun ω => empiricalFisher s ω i j) = fisherMatrix p s i j) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ {ε : ℝ}, 0 < ε →
      eventProb (iidDist p k)
          (Finset.univ.filter fun ω => ε ≤ |empiricalFisher s ω i j - fisherMatrix p s i j|) ≤
        p.expect (fun x => (s x i * s x j - fisherMatrix p s i j) ^ 2) / ((k : ℝ) * ε ^ 2)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun k : ℕ =>
          eventProb (iidDist p k)
            (Finset.univ.filter fun ω => ε ≤ |empiricalFisher s ω i j - fisherMatrix p s i j|))
        Filter.atTop (nhds 0)) := by
  let f : Ω → ℝ := fun x => s x i * s x j
  have hf_mean : p.expect f = fisherMatrix p s i j := rfl
  have hunb : ∀ k : ℕ, 1 ≤ k →
      (iidDist p k).expect (fun ω => empiricalFisher s ω i j) = fisherMatrix p s i j := by
    intro k hk
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    unfold empiricalFisher expect
    calc ∑ ω : Fin k → Ω, (iidDist p k).prob ω * ((1 / (k : ℝ)) * ∑ m : Fin k, f (ω m))
        = (1 / (k : ℝ)) * ∑ m : Fin k, (iidDist p k).expect (fun ω => f (ω m)) := by
            unfold expect
            rw [Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            refine Finset.sum_congr rfl fun ω _ => by ring
      _ = (1 / (k : ℝ)) * ∑ _m : Fin k, p.expect f := by
            congr 1
            refine Finset.sum_congr rfl fun m _ => iidDist_expect_coord p m f
      _ = fisherMatrix p s i j := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hf_mean]
            field_simp [hk_ne]
  have hcheb : ∀ (k : ℕ), 1 ≤ k → ∀ {ε : ℝ}, 0 < ε →
      eventProb (iidDist p k)
          (Finset.univ.filter fun ω => ε ≤ |empiricalFisher s ω i j - fisherMatrix p s i j|) ≤
        p.expect (fun x => (s x i * s x j - fisherMatrix p s i j) ^ 2) / ((k : ℝ) * ε ^ 2) := by
    intro k hk ε hε
    have hfilt :
        (Finset.univ.filter fun ω : Fin k → Ω =>
            ε ≤ |empiricalFisher s ω i j - fisherMatrix p s i j|) =
        (Finset.univ.filter fun ω : Fin k → Ω =>
            ε ^ 2 ≤ (empiricalFisher s ω i j - fisherMatrix p s i j) ^ 2) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← sq_abs (empiricalFisher s ω i j - fisherMatrix p s i j)]
      exact (sq_le_sq₀ (le_of_lt hε) (abs_nonneg _)).symm
    rw [hfilt]
    have hmk := markov_finDist (iidDist p k)
      (fun ω => (empiricalFisher s ω i j - fisherMatrix p s i j) ^ 2)
      (fun _ => sq_nonneg _) (sq_pos_of_pos hε)
    have hvar := iidDist_empirical_mean_variance p hk f
    rw [hf_mean] at hvar
    change (iidDist p k).expect (fun ω => (empiricalFisher s ω i j - fisherMatrix p s i j) ^ 2) =
        p.expect (fun x => (s x i * s x j - fisherMatrix p s i j) ^ 2) / (k : ℝ) at hvar
    rw [hvar, div_div] at hmk
    exact hmk
  refine ⟨hunb, hcheb, ?_⟩
  intro ε hε
  set V : ℝ := p.expect (fun x => (s x i * s x j - fisherMatrix p s i j) ^ 2)
  have hhi : Filter.Tendsto (fun k : ℕ => V / ((k : ℝ) * ε ^ 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun k : ℕ => (V / ε ^ 2) * (k : ℝ)⁻¹) Filter.atTop (nhds ((V / ε ^ 2) * 0)) :=
      h1.const_mul (V / ε ^ 2)
    simp only [mul_zero] at h2
    refine h2.congr fun k => ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · exact Filter.Eventually.of_forall fun k => eventProb_nonneg _ _
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact hcheb k hk hε

/-- **Section 3.4 (p. 7, c017)**: Barren-plateau entrywise & Hilbert–Schmidt / Frobenius collapse.
Every entry of the PSD Fisher matrix satisfies `|F_{ij}| ≤ √(F_{ii} F_{jj})`, its squared
Frobenius norm satisfies `∑_{i,j} F_{ij}² ≤ (Tr F)² ≤ (d (ω_S + ω_S²))²`, and every Rayleigh
quotient `vᵀ F v / ‖v‖₂²` is bounded above by `Tr F ≤ d (ω_S + ω_S²)`. -/
theorem fisherMatrix_frobenius_and_barren_plateau_collapse {Ω : Type*} [Fintype Ω] {d : ℕ}
    (p : FinDist Ω) (s : Ω → Fin d → ℝ) {ωS : ℝ} (hω0 : 0 ≤ ωS)
    (hmean : ∀ j : Fin d, |p.expect (fun ω => s ω j)| ≤ ωS)
    (hvar : ∀ j : Fin d,
      p.expect (fun ω => (s ω j - p.expect (fun ω' => s ω' j)) ^ 2) ≤ ωS) :
    (∀ i j : Fin d, fisherMatrix p s i j ^ 2 ≤ fisherMatrix p s i i * fisherMatrix p s j j) ∧
    (∑ i : Fin d, ∑ j : Fin d, fisherMatrix p s i j ^ 2 ≤ ((d : ℝ) * (ωS + ωS ^ 2)) ^ 2) ∧
    (∀ v : Fin d → ℝ,
      ∑ i : Fin d, ∑ j : Fin d, v i * fisherMatrix p s i j * v j ≤
        ((d : ℝ) * (ωS + ωS ^ 2)) * ∑ i : Fin d, v i ^ 2) := by
  have hdiag_nn : ∀ i : Fin d, 0 ≤ fisherMatrix p s i i := fun i => by
    unfold fisherMatrix expect
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (p.nonneg ω) (mul_self_nonneg _)
  have hcs : ∀ i j : Fin d,
      fisherMatrix p s i j ^ 2 ≤ fisherMatrix p s i i * fisherMatrix p s j j := by
    intro i j
    unfold fisherMatrix expect
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ω : Ω => Real.sqrt (p.prob ω) * s ω i)
      (fun ω : Ω => Real.sqrt (p.prob ω) * s ω j)
    have hlhs :
        (∑ ω : Ω, (Real.sqrt (p.prob ω) * s ω i) * (Real.sqrt (p.prob ω) * s ω j)) =
          ∑ ω : Ω, p.prob ω * (s ω i * s ω j) :=
      Finset.sum_congr rfl fun ω _ => by
        calc (Real.sqrt (p.prob ω) * s ω i) * (Real.sqrt (p.prob ω) * s ω j)
            = (Real.sqrt (p.prob ω) * Real.sqrt (p.prob ω)) * (s ω i * s ω j) := by ring
          _ = p.prob ω * (s ω i * s ω j) := by rw [Real.mul_self_sqrt (p.nonneg ω)]
    have hrhs1 :
        (∑ ω : Ω, (Real.sqrt (p.prob ω) * s ω i) ^ 2) =
          ∑ ω : Ω, p.prob ω * (s ω i * s ω i) :=
      Finset.sum_congr rfl fun ω _ => by
        rw [mul_pow, Real.sq_sqrt (p.nonneg ω)]; ring
    have hrhs2 :
        (∑ ω : Ω, (Real.sqrt (p.prob ω) * s ω j) ^ 2) =
          ∑ ω : Ω, p.prob ω * (s ω j * s ω j) :=
      Finset.sum_congr rfl fun ω _ => by
        rw [mul_pow, Real.sq_sqrt (p.nonneg ω)]; ring
    rw [hlhs, hrhs1, hrhs2] at h
    exact h
  have htr : ∑ j : Fin d, fisherMatrix p s j j ≤ (d : ℝ) * (ωS + ωS ^ 2) :=
    fisherMatrix_trace_bound p s hω0 hmean hvar
  have htr_nn : 0 ≤ ∑ j : Fin d, fisherMatrix p s j j := Finset.sum_nonneg fun j _ => hdiag_nn j
  refine ⟨hcs, ?_, ?_⟩
  · calc ∑ i : Fin d, ∑ j : Fin d, fisherMatrix p s i j ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, fisherMatrix p s i i * fisherMatrix p s j j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
      _ = (∑ i : Fin d, fisherMatrix p s i i) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ ≤ ((d : ℝ) * (ωS + ωS ^ 2)) ^ 2 :=
            (sq_le_sq₀ htr_nn (by positivity)).mpr htr
  · intro v
    have hquad :
        ∑ i : Fin d, ∑ j : Fin d, v i * fisherMatrix p s i j * v j =
          p.expect (fun ω => (∑ i : Fin d, v i * s ω i) ^ 2) := by
      unfold fisherMatrix expect
      have hinner : ∀ i : Fin d,
          ∑ j : Fin d, v i * (∑ ω : Ω, p.prob ω * (s ω i * s ω j)) * v j =
            ∑ ω : Ω, p.prob ω * ∑ j : Fin d, (v i * s ω i) * (v j * s ω j) := fun i => by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum, sq, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hquad]
    have hpt : ∀ ω : Ω,
        (∑ i : Fin d, v i * s ω i) ^ 2 ≤ (∑ i : Fin d, v i ^ 2) * (∑ i : Fin d, s ω i ^ 2) :=
      fun ω => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun i => s ω i)
    calc p.expect (fun ω => (∑ i : Fin d, v i * s ω i) ^ 2)
        ≤ p.expect (fun ω => (∑ i : Fin d, v i ^ 2) * (∑ i : Fin d, s ω i ^ 2)) := by
            unfold expect
            exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (p.nonneg ω)
      _ = (∑ i : Fin d, v i ^ 2) * (∑ i : Fin d, fisherMatrix p s i i) := by
            unfold fisherMatrix expect
            rw [Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ (∑ i : Fin d, v i ^ 2) * ((d : ℝ) * (ωS + ωS ^ 2)) :=
            mul_le_mul_of_nonneg_left htr (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ = ((d : ℝ) * (ωS + ωS ^ 2)) * ∑ i : Fin d, v i ^ 2 := mul_comm _ _

/-! ============================================================================================
    SECTION 3A: First-Principles Hoeffding Inequality, Full Lemma B.2, Remarks B.3 & B.4
    (Appendix B.1 Eqs. (7)–(10), Remarks B.3–B.4; c008, c009)
    ============================================================================================ -/

/-- Scalar Hoeffding inequality: for all `θ ∈ [0, 1]` and all `h ∈ ℝ`,
`exp(-θ h) * (1 - θ + θ exp(h)) ≤ exp(h² / 8)`. -/
private lemma hoeffding_scalar_ineq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ℝ) :
    Real.exp (-θ * h) * (1 - θ + θ * Real.exp h) ≤ Real.exp (h ^ 2 / 8) := by
  by_cases hz : θ = 0
  · subst hz
    simp only [neg_zero, zero_mul, Real.exp_zero, sub_zero, add_zero, mul_one]
    exact Real.one_le_exp (by positivity)
  · by_cases ho : θ = 1
    · subst ho
      simp only [neg_mul, one_mul, sub_self, zero_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact Real.one_le_exp (by positivity)
    · have hθp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hz)
      have h1θp : 0 < 1 - θ := by
        have : θ < 1 := lt_of_le_of_ne hθ1 ho
        linarith
      have hpos : ∀ s : ℝ, 0 < 1 - θ + θ * Real.exp s := fun s => by positivity
      let φ : ℝ → ℝ := fun s => -θ * s + Real.log (1 - θ + θ * Real.exp s) - s ^ 2 / 8
      let ψ : ℝ → ℝ := fun s => -θ + (θ * Real.exp s) / (1 - θ + θ * Real.exp s) - s / 4
      have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (ψ s) s := by
        intro s
        have h1 : HasDerivAt (fun u : ℝ => -θ * u) (-θ) s := by
          simpa using (hasDerivAt_id' s).const_mul (-θ)
        have hinner : HasDerivAt (fun u : ℝ => 1 - θ + θ * Real.exp u) (θ * Real.exp s) s := by
          simpa using ((Real.hasDerivAt_exp s).const_mul θ).const_add (1 - θ)
        have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - θ + θ * Real.exp u))
            ((θ * Real.exp s) / (1 - θ + θ * Real.exp s)) s :=
          hinner.log (ne_of_gt (hpos s))
        have h3 : HasDerivAt (fun u : ℝ => u ^ 2 / 8) (s / 4) s := by
          have hs := (hasDerivAt_pow 2 s).div_const (8 : ℝ)
          convert hs using 1; ring
        exact (h1.add h2).sub h3
      have hψ_deriv : ∀ s : ℝ,
          HasDerivAt ψ
            (((θ * Real.exp s) / (1 - θ + θ * Real.exp s)) *
              (1 - (θ * Real.exp s) / (1 - θ + θ * Real.exp s)) - 1 / 4) s := by
        intro s
        have hd_num : HasDerivAt (fun u : ℝ => θ * Real.exp u) (θ * Real.exp s) s :=
          (Real.hasDerivAt_exp s).const_mul θ
        have hd_den : HasDerivAt (fun u : ℝ => 1 - θ + θ * Real.exp u) (θ * Real.exp s) s := by
          simpa using hd_num.const_add (1 - θ)
        have hd_q := hd_num.div hd_den (ne_of_gt (hpos s))
        have hd_lin : HasDerivAt (fun u : ℝ => u / 4) (1 / 4) s := by
          simpa using (hasDerivAt_id' s).div_const (4 : ℝ)
        have hfull := (hd_q.const_add (-θ)).sub hd_lin
        convert hfull using 1
        have hne : 1 - θ + θ * Real.exp s ≠ 0 := ne_of_gt (hpos s)
        field_simp [hne]
      have hψ_anti : Antitone ψ := by
        refine antitone_of_deriv_nonpos (fun s => (hψ_deriv s).differentiableAt) (fun s => ?_)
        rw [(hψ_deriv s).deriv]
        set q := (θ * Real.exp s) / (1 - θ + θ * Real.exp s)
        have : q * (1 - q) - 1 / 4 = -(q - 1 / 2) ^ 2 := by ring
        rw [this]
        linarith [sq_nonneg (q - 1 / 2)]
      have hψ0 : ψ 0 = 0 := by
        dsimp [ψ]
        simp only [Real.exp_zero, mul_one, sub_add_cancel, div_one, zero_div]
        ring
      have hφ0 : φ 0 = 0 := by
        dsimp [φ]
        simp
      have hφ_le : φ h ≤ 0 := by
        rcases le_total 0 h with hh | hh
        · have hanti : AntitoneOn φ (Set.Ici 0) :=
            antitoneOn_of_deriv_nonpos (convex_Ici 0)
              (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
              (fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt)
              (fun s hs => by
                rw [(hφ_deriv s).deriv, ← hψ0]
                exact hψ_anti (le_of_lt (by simpa [interior_Ici] using hs)))
          have := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hh hh
          linarith
        · have hmono : MonotoneOn φ (Set.Iic 0) :=
            monotoneOn_of_deriv_nonneg (convex_Iic 0)
              (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
              (fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt)
              (fun s hs => by
                rw [(hφ_deriv s).deriv, ← hψ0]
                exact hψ_anti (le_of_lt (by simpa [interior_Iic] using hs)))
          have := hmono hh (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hh
          linarith
      have hlog_le : -θ * h + Real.log (1 - θ + θ * Real.exp h) ≤ h ^ 2 / 8 := by
        dsimp [φ] at hφ_le; linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_add, Real.exp_log (hpos h)] at hexp
      exact hexp

/-- **Hoeffding's Lemma** (first-principles): For any finite distribution `p`, bounded observable
`f : Ω → ℝ` with `f ω ∈ [a, b]`, mean `μ = p.expect f`, and any `t : ℝ`,
`E_p[exp(t (f - μ))] ≤ exp(t² (b - a)² / 8)`. -/
theorem hoeffding_mgf_bound {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hbound : ∀ ω : Ω, a ≤ f ω ∧ f ω ≤ b) (t : ℝ) :
    p.expect (fun ω => Real.exp (t * (f ω - p.expect f))) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  set μ := p.expect f
  by_cases heq : a = b
  · subst heq
    have hf : ∀ ω : Ω, f ω = a := fun ω => le_antisymm (hbound ω).2 (hbound ω).1
    have hμ : μ = a := by
      dsimp [μ]; unfold expect
      simp_rw [hf, ← Finset.sum_mul, p.sum_one, one_mul]
    have hexp : p.expect (fun ω => Real.exp (t * (f ω - μ))) = 1 := by
      unfold expect
      simp_rw [hf, hμ, sub_self, mul_zero, Real.exp_zero, mul_one, p.sum_one]
    rw [hexp, sub_self]
    simp
  · have hL : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    have hμ_lo : a ≤ μ := by
      dsimp [μ]; unfold expect
      calc a = ∑ ω : Ω, p.prob ω * a := by rw [← Finset.sum_mul, p.sum_one, one_mul]
        _ ≤ ∑ ω : Ω, p.prob ω * f ω :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbound ω).1 (p.nonneg ω)
    have hμ_hi : μ ≤ b := by
      dsimp [μ]; unfold expect
      calc ∑ ω : Ω, p.prob ω * f ω
          ≤ ∑ ω : Ω, p.prob ω * b :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbound ω).2 (p.nonneg ω)
        _ = b := by rw [← Finset.sum_mul, p.sum_one, one_mul]
    set θ := (μ - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hμ_lo) (le_of_lt hL)
    have hθ1 : θ ≤ 1 := (div_le_one hL).mpr (by linarith)
    have hpt : ∀ ω : Ω,
        Real.exp (t * f ω) ≤
          ((b - f ω) / (b - a)) * Real.exp (t * a) +
            ((f ω - a) / (b - a)) * Real.exp (t * b) := by
      intro ω
      set u := (f ω - a) / (b - a)
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr (hbound ω).1) (le_of_lt hL)
      have hu1 : 0 ≤ (b - f ω) / (b - a) := div_nonneg (sub_nonneg.mpr (hbound ω).2) (le_of_lt hL)
      have hsum1 : (b - f ω) / (b - a) + u = 1 := by
        dsimp [u]; field_simp [ne_of_gt hL]; ring
      have hcomb : ((b - f ω) / (b - a)) * (t * a) + u * (t * b) = t * f ω := by
        dsimp [u]; field_simp [ne_of_gt hL]; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hu1 hu0 hsum1
      simpa [smul_eq_mul, hcomb] using hconv
    have hexp_le :
        p.expect (fun ω => Real.exp (t * f ω)) ≤
          (1 - θ) * Real.exp (t * a) + θ * Real.exp (t * b) := by
      have hsum_u : p.expect (fun ω => (f ω - a) / (b - a)) = θ := by
        dsimp [θ, μ]; unfold expect
        rw [show (∑ ω : Ω, p.prob ω * ((f ω - a) / (b - a))) =
            ((∑ ω : Ω, p.prob ω * f ω) - a * ∑ ω : Ω, p.prob ω) / (b - a) by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring]
        rw [p.sum_one, mul_one]
      have hsum_1u : p.expect (fun ω => (b - f ω) / (b - a)) = 1 - θ := by
        dsimp [θ, μ]; unfold expect
        rw [show (∑ ω : Ω, p.prob ω * ((b - f ω) / (b - a))) =
            (b * (∑ ω : Ω, p.prob ω) - ∑ ω : Ω, p.prob ω * f ω) / (b - a) by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => by ring]
        rw [p.sum_one, mul_one]
        field_simp [ne_of_gt hL]; ring
      calc p.expect (fun ω => Real.exp (t * f ω))
          ≤ p.expect (fun ω => ((b - f ω) / (b - a)) * Real.exp (t * a) +
              ((f ω - a) / (b - a)) * Real.exp (t * b)) := by
              unfold expect
              exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (p.nonneg ω)
        _ = p.expect (fun ω => (b - f ω) / (b - a)) * Real.exp (t * a) +
              p.expect (fun ω => (f ω - a) / (b - a)) * Real.exp (t * b) := by
              unfold expect
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
              congr 1 <;> refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (1 - θ) * Real.exp (t * a) + θ * Real.exp (t * b) := by rw [hsum_1u, hsum_u]
    have hshift :
        p.expect (fun ω => Real.exp (t * (f ω - μ))) =
          Real.exp (-(t * μ)) * p.expect (fun ω => Real.exp (t * f ω)) := by
      unfold expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only
      have : t * (f ω - μ) = -(t * μ) + t * f ω := by ring
      rw [this, Real.exp_add]; ring
    rw [hshift]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos (-(t * μ))))
    have halg :
        Real.exp (-(t * μ)) * ((1 - θ) * Real.exp (t * a) + θ * Real.exp (t * b)) =
          Real.exp (-θ * (t * (b - a))) * (1 - θ + θ * Real.exp (t * (b - a))) := by
      have h1 : -(t * μ) + t * a = -θ * (t * (b - a)) := by
        dsimp [θ]; field_simp [ne_of_gt hL]; ring
      have h2 : -(t * μ) + t * b = -θ * (t * (b - a)) + t * (b - a) := by
        dsimp [θ]; field_simp [ne_of_gt hL]; ring
      calc Real.exp (-(t * μ)) * ((1 - θ) * Real.exp (t * a) + θ * Real.exp (t * b))
          = (1 - θ) * (Real.exp (-(t * μ)) * Real.exp (t * a)) +
              θ * (Real.exp (-(t * μ)) * Real.exp (t * b)) := by ring
        _ = (1 - θ) * Real.exp (-(t * μ) + t * a) +
              θ * Real.exp (-(t * μ) + t * b) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = (1 - θ) * Real.exp (-θ * (t * (b - a))) +
              θ * Real.exp (-θ * (t * (b - a)) + t * (b - a)) := by rw [h1, h2]
        _ = Real.exp (-θ * (t * (b - a))) * (1 - θ + θ * Real.exp (t * (b - a))) := by
              rw [Real.exp_add]; ring
    have hsc := hoeffding_scalar_ineq hθ0 hθ1 (t * (b - a))
    have hpow : (t * (b - a)) ^ 2 / 8 = t ^ 2 * (b - a) ^ 2 / 8 := by ring
    rw [hpow] at hsc
    linarith [hmul, halg.le, hsc]

private lemma eventProb_union_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (s₁ s₂ : Finset Ω) :
    eventProb p (s₁ ∪ s₂) ≤ eventProb p s₁ + eventProb p s₂ := by
  unfold eventProb
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := p.prob)
  have hinter : 0 ≤ ∑ ω ∈ s₁ ∩ s₂, p.prob ω := Finset.sum_nonneg fun ω _ => p.nonneg ω
  linarith

private lemma eventProb_biUnion_le {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (S : Finset ι) (f : ι → Finset Ω) :
    eventProb p (S.biUnion f) ≤ ∑ i ∈ S, eventProb p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [eventProb]
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (eventProb_union_le p (f a) (s.biUnion f)).trans (add_le_add le_rfl ih)

/-- **Sub-Gaussian i.i.d. two-sided concentration (Remark B.4, c009)**:
If `L : Ω → ℝ` has mean `μ = p.expect L` and is `σ`-sub-Gaussian under `p` (`σ > 0`, i.e.,
`E_p[exp(t (L - μ))] ≤ exp(t² σ² / 2)` for all `t : ℝ`), then for all `n ≥ 1` and `δ > 0`,
`Pr_{ω ~ p^{⊗ n}}(|μ - (1/n) ∑_i L(ω_i)| ≥ δ) ≤ 2 exp(-n δ² / (2 σ²))`. -/
theorem subGaussian_iid_two_sided {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (L : Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hsg : ∀ t : ℝ, p.expect (fun x => Real.exp (t * (L x - p.expect L))) ≤
      Real.exp (t ^ 2 * σ ^ 2 / 2))
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    eventProb (iidDist p n)
        (Finset.univ.filter fun ω =>
          δ ≤ |p.expect L - (1 / (n : ℝ)) * ∑ i : Fin n, L (ω i)|) ≤
      2 * Real.exp (-((n : ℝ) * δ ^ 2 / (2 * σ ^ 2))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have honesided : ∀ (g : Ω → ℝ),
      (∀ t : ℝ, p.expect (fun x => Real.exp (t * (g x - p.expect g))) ≤
        Real.exp (t ^ 2 * σ ^ 2 / 2)) →
      eventProb (iidDist p n)
          (Finset.univ.filter fun ω =>
            δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - p.expect g) ≤
        Real.exp (-((n : ℝ) * δ ^ 2 / (2 * σ ^ 2))) := by
    intro g hg
    set lam : ℝ := δ / σ ^ 2
    have hlam : 0 < lam := by positivity
    have hsub :
        (Finset.univ.filter fun ω : Fin n → Ω =>
            δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - p.expect g) ⊆
        (Finset.univ.filter fun ω : Fin n → Ω =>
            Real.exp (lam * (n : ℝ) * δ) ≤
              Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g))) := by
      intro ω hω
      have hge := (Finset.mem_filter.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Real.exp_le_exp.mpr ?_⟩
      have hsum_eq : ∑ i : Fin n, (g (ω i) - p.expect g) =
          (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - p.expect g) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [ne_of_gt hn_pos]
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left hge (mul_nonneg (le_of_lt hlam) (le_of_lt hn_pos))
      linarith
    have hmono :
        eventProb (iidDist p n)
            (Finset.univ.filter fun ω => δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - p.expect g) ≤
        eventProb (iidDist p n)
            (Finset.univ.filter fun ω =>
              Real.exp (lam * (n : ℝ) * δ) ≤
                Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (iidDist p n).nonneg _
    have hmk := markov_finDist (iidDist p n)
      (fun ω => Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g)))
      (fun _ => le_of_lt (Real.exp_pos _)) (δ := Real.exp (lam * (n : ℝ) * δ)) (Real.exp_pos _)
    have hmgf :
        (iidDist p n).expect (fun ω => Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g))) =
          (p.expect (fun x => Real.exp (lam * (g x - p.expect g)))) ^ n := by
      have hrew : ∀ ω : Fin n → Ω,
          Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g)) =
            ∏ i : Fin n, Real.exp (lam * (g (ω i) - p.expect g)) := fun ω => by
        rw [Finset.mul_sum, Real.exp_sum]
      calc (iidDist p n).expect (fun ω => Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g)))
          = (iidDist p n).expect (fun ω => ∏ i : Fin n, Real.exp (lam * (g (ω i) - p.expect g))) := by
              change ∑ ω : Fin n → Ω, (iidDist p n).prob ω *
                  Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g)) =
                ∑ ω : Fin n → Ω, (iidDist p n).prob ω *
                  ∏ i : Fin n, Real.exp (lam * (g (ω i) - p.expect g))
              refine Finset.sum_congr rfl fun ω _ => by rw [hrew ω]
        _ = ∏ _i : Fin n, p.expect (fun x => Real.exp (lam * (g x - p.expect g))) :=
              iidDist_expect_prod p n (fun _ x => Real.exp (lam * (g x - p.expect g)))
        _ = (p.expect (fun x => Real.exp (lam * (g x - p.expect g)))) ^ n := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_le :
        (p.expect (fun x => Real.exp (lam * (g x - p.expect g)))) ^ n ≤
          (Real.exp (lam ^ 2 * σ ^ 2 / 2)) ^ n :=
      pow_le_pow_left₀
        (Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (le_of_lt (Real.exp_pos _)))
        (hg lam) n
    have hdiv :
        (Real.exp (lam ^ 2 * σ ^ 2 / 2)) ^ n / Real.exp (lam * (n : ℝ) * δ) =
          Real.exp (-((n : ℝ) * δ ^ 2 / (2 * σ ^ 2))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      dsimp [lam]
      field_simp [ne_of_gt hσ]
      ring
    calc eventProb (iidDist p n)
            (Finset.univ.filter fun ω => δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - p.expect g)
        ≤ (iidDist p n).expect (fun ω => Real.exp (lam * ∑ i : Fin n, (g (ω i) - p.expect g))) /
            Real.exp (lam * (n : ℝ) * δ) := hmono.trans hmk
      _ ≤ (Real.exp (lam ^ 2 * σ ^ 2 / 2)) ^ n / Real.exp (lam * (n : ℝ) * δ) := by
            rw [hmgf]
            exact div_le_div_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-((n : ℝ) * δ ^ 2 / (2 * σ ^ 2))) := hdiv
  have hneg_mean : p.expect (fun x => -L x) = -p.expect L := by
    unfold expect; simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hsg_neg : ∀ t : ℝ,
      p.expect (fun x => Real.exp (t * (-L x - p.expect (fun y => -L y)))) ≤
        Real.exp (t ^ 2 * σ ^ 2 / 2) := by
    intro t
    have heq : (fun x => Real.exp (t * (-L x - p.expect (fun y => -L y)))) =
        (fun x => Real.exp ((-t) * (L x - p.expect L))) := by
      funext x; rw [hneg_mean]; congr 1; ring
    rw [heq]
    simpa [neg_sq] using hsg (-t)
  have h1 := honesided L hsg
  have h2 := honesided (fun x => -L x) hsg_neg
  have hsub_u :
      (Finset.univ.filter fun ω : Fin n → Ω =>
          δ ≤ |p.expect L - (1 / (n : ℝ)) * ∑ i : Fin n, L (ω i)|) ⊆
      (Finset.univ.filter fun ω : Fin n → Ω =>
          δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, L (ω i) - p.expect L) ∪
      (Finset.univ.filter fun ω : Fin n → Ω =>
          δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (-L (ω i)) - p.expect (fun y => -L y)) := by
    intro ω hω
    have hge := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_union]
    rw [le_abs] at hge
    rcases hge with hpos | hneg
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hneg_mean, Finset.sum_neg_distrib]
      linarith
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hmono_u :
      eventProb (iidDist p n)
          (Finset.univ.filter fun ω : Fin n → Ω =>
            δ ≤ |p.expect L - (1 / (n : ℝ)) * ∑ i : Fin n, L (ω i)|) ≤
      eventProb (iidDist p n)
          ((Finset.univ.filter fun ω : Fin n → Ω =>
              δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, L (ω i) - p.expect L) ∪
           (Finset.univ.filter fun ω : Fin n → Ω =>
              δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (-L (ω i)) - p.expect (fun y => -L y))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun ω _ _ => (iidDist p n).nonneg ω
  have hunion := eventProb_union_le (iidDist p n)
    (Finset.univ.filter fun ω : Fin n → Ω =>
      δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, L (ω i) - p.expect L)
    (Finset.univ.filter fun ω : Fin n → Ω =>
      δ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (-L (ω i)) - p.expect (fun y => -L y))
  linarith [hmono_u.trans hunion]

/-- **Two-sided Hoeffding inequality on `iidDist p n` (Appendix B.1 Eq. (10), c008)**:
For any loss `L : Ω → [-B/2, B/2]` (`B > 0`), `n ≥ 1`, and `ε > 0`,
`Pr(|R - R_n| ≥ ε / 2) ≤ 2 exp(-n ε² / (2 B²))`. -/
theorem hoeffding_iid_two_sided {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (L : Ω → ℝ) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ x : Ω, -(B / 2) ≤ L x ∧ L x ≤ B / 2)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    eventProb (iidDist p n)
        (Finset.univ.filter fun ω =>
          ε / 2 ≤ |p.expect L - (1 / (n : ℝ)) * ∑ i : Fin n, L (ω i)|) ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
  have hsg : ∀ t : ℝ, p.expect (fun x => Real.exp (t * (L x - p.expect L))) ≤
      Real.exp (t ^ 2 * (B / 2) ^ 2 / 2) := by
    intro t
    have h := hoeffding_mgf_bound p L (by linarith : -(B / 2) ≤ B / 2) hbound t
    have heq : t ^ 2 * (B / 2 - -(B / 2)) ^ 2 / 8 = t ^ 2 * (B / 2) ^ 2 / 2 := by ring
    rwa [heq] at h
  have hconc := subGaussian_iid_two_sided p L (by positivity : 0 < B / 2) hsg hn (by positivity : 0 < ε / 2)
  have hexp : (n : ℝ) * (ε / 2) ^ 2 / (2 * (B / 2) ^ 2) = (n : ℝ) * ε ^ 2 / (2 * B ^ 2) := by
    field_simp [ne_of_gt hB]
  rwa [hexp] at hconc

open Classical in
/-- **Full First-Principles Lemma B.2 (Appendix B.1 Eqs. (7)–(10), c008)**:
From model TV-Lipschitzness (`M₁`), `α`-Hölder bounded loss in `[-B/2, B/2]` (`M₂`, `α ∈ (0, 1]`),
and a finite `r`-cover `C` of `SΘ` at radius `r = (ε / (4 M))^(1/α)` (`M = M₁^α M₂`), proves the
uniform empirical-minus-population risk deviation bound
`Pr(∃ θ ∈ SΘ, |R(θ) - R_n(θ)| ≥ ε) ≤ 2 |C| exp(-n ε² / (2 B²))`
with zero external tail assumptions. -/
theorem lemmaB2_first_principles {Θ X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (pData : FinDist (X × Y))
    (condLaw : Θ → X → FinDist Y)
    (loss : FinDist Y → X × Y → ℝ)
    (distΘ : Θ → Θ → ℝ) (SΘ : Set Θ) (C : Finset Θ)
    {M₁ M₂ α B ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hα0 : 0 < α) (_hα1 : α ≤ 1) (hB : 0 < B) (hε : 0 < ε)
    (hMpos : 0 < M₁ ^ α * M₂)
    (hdist_nn : ∀ θ₁ θ₂, 0 ≤ distΘ θ₁ θ₂)
    (hLip : ∀ θ₁ θ₂ x, tvDist (condLaw θ₁ x) (condLaw θ₂ x) ≤ M₁ * distΘ θ₁ θ₂)
    (hHolder : ∀ q₁ q₂ z, |loss q₁ z - loss q₂ z| ≤ M₂ * (tvDist q₁ q₂) ^ α)
    (hLossBound : ∀ θ z, -(B / 2) ≤ loss (condLaw θ z.1) z ∧ loss (condLaw θ z.1) z ≤ B / 2)
    (hcover : ∀ θ ∈ SΘ, ∃ c ∈ C, distΘ θ c ≤ (ε / (4 * (M₁ ^ α * M₂))) ^ (1 / α))
    {n : ℕ} (hn : 1 ≤ n) :
    let R : Θ → ℝ := fun θ => pData.expect (fun z => loss (condLaw θ z.1) z)
    let Rn : Θ → (Fin n → X × Y) → ℝ :=
      fun θ ω => (1 / (n : ℝ)) * ∑ i : Fin n, loss (condLaw θ (ω i).1) (ω i)
    eventProb (iidDist pData n)
        (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |R θ - Rn θ ω|) ≤
      2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
  classical
  intro R Rn
  set M : ℝ := M₁ ^ α * M₂
  have hpoint : ∀ θ₁ θ₂ z,
      |loss (condLaw θ₁ z.1) z - loss (condLaw θ₂ z.1) z| ≤ M * (distΘ θ₁ θ₂) ^ α := by
    intro θ₁ θ₂ z
    calc |loss (condLaw θ₁ z.1) z - loss (condLaw θ₂ z.1) z|
        ≤ M₂ * (tvDist (condLaw θ₁ z.1) (condLaw θ₂ z.1)) ^ α := hHolder _ _ z
      _ ≤ M₂ * (M₁ * distΘ θ₁ θ₂) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (tvDist_nonneg _ _) (hLip θ₁ θ₂ z.1) (le_of_lt hα0)) hM₂
      _ = M * (distΘ θ₁ θ₂) ^ α := by
            rw [Real.mul_rpow hM₁ (hdist_nn θ₁ θ₂)]; dsimp [M]; ring
  have hR_holder : ∀ θ₁ θ₂, |R θ₁ - R θ₂| ≤ M * (distΘ θ₁ θ₂) ^ α := by
    intro θ₁ θ₂
    dsimp [R]; unfold expect
    rw [← Finset.sum_sub_distrib]
    calc |∑ z : X × Y, (pData.prob z * loss (condLaw θ₁ z.1) z -
            pData.prob z * loss (condLaw θ₂ z.1) z)|
        ≤ ∑ z : X × Y, |pData.prob z * loss (condLaw θ₁ z.1) z -
            pData.prob z * loss (condLaw θ₂ z.1) z| := Finset.abs_sum_le_sum_abs ..
      _ = ∑ z : X × Y, pData.prob z * |loss (condLaw θ₁ z.1) z - loss (condLaw θ₂ z.1) z| :=
            Finset.sum_congr rfl fun z _ => by
              rw [← mul_sub, abs_mul, abs_of_nonneg (pData.nonneg z)]
      _ ≤ ∑ z : X × Y, pData.prob z * (M * (distΘ θ₁ θ₂) ^ α) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint θ₁ θ₂ z) (pData.nonneg z)
      _ = M * (distΘ θ₁ θ₂) ^ α := by rw [← Finset.sum_mul, pData.sum_one, one_mul]
  have hRn_holder : ∀ θ₁ θ₂ ω, |Rn θ₁ ω - Rn θ₂ ω| ≤ M * (distΘ θ₁ θ₂) ^ α := by
    intro θ₁ θ₂ ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp [Rn]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
    calc (1 / (n : ℝ)) * |∑ i : Fin n, (loss (condLaw θ₁ (ω i).1) (ω i) -
            loss (condLaw θ₂ (ω i).1) (ω i))|
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |loss (condLaw θ₁ (ω i).1) (ω i) -
            loss (condLaw θ₂ (ω i).1) (ω i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (M * (distΘ θ₁ θ₂) ^ α) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => hpoint θ₁ θ₂ (ω i)) (by positivity)
      _ = M * (distΘ θ₁ θ₂) ^ α := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hn_pos]
  let gap : Θ → (Fin n → X × Y) → ℝ := fun θ ω => R θ - Rn θ ω
  have hsub :
      (Finset.univ.filter fun ω : Fin n → X × Y => ∃ θ ∈ SΘ, ε ≤ |gap θ ω|) ⊆
      C.biUnion (fun c => Finset.univ.filter fun ω : Fin n → X × Y => ε / 2 ≤ |gap c ω|) := by
    intro ω hω
    obtain ⟨θ, hθS, hθ⟩ := (Finset.mem_filter.mp hω).2
    obtain ⟨c, hcC, hdist⟩ := hcover θ hθS
    refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hgap_diff : |gap θ ω - gap c ω| ≤ ε / 2 := by
      have hsplit : gap θ ω - gap c ω = (R θ - R c) - (Rn θ ω - Rn c ω) := by
        dsimp [gap]; ring
      have htri : |gap θ ω - gap c ω| ≤ |R θ - R c| + |Rn θ ω - Rn c ω| := by
        rw [hsplit]; exact abs_sub _ _
      have hrpow : (distΘ θ c) ^ α ≤ ε / (4 * M) := by
        calc (distΘ θ c) ^ α
            ≤ ((ε / (4 * M)) ^ (1 / α)) ^ α :=
                Real.rpow_le_rpow (hdist_nn θ c) hdist (le_of_lt hα0)
          _ = (ε / (4 * M)) ^ ((1 / α) * α) :=
                (Real.rpow_mul (by positivity : 0 ≤ ε / (4 * M)) _ _).symm
          _ = ε / (4 * M) := by
                rw [one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one]
      have h2M : 2 * (M * (distΘ θ c) ^ α) ≤ ε / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ 2 * M)
        have : 2 * M * (ε / (4 * M)) = ε / 2 := by field_simp [ne_of_gt hMpos]; ring
        linarith
      linarith [hR_holder θ c, hRn_holder θ c ω]
    have htri2 : |gap θ ω| ≤ |gap θ ω - gap c ω| + |gap c ω| := by
      simpa [sub_add_cancel] using abs_add_le (gap θ ω - gap c ω) (gap c ω)
    linarith
  have hmono :
      eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |gap θ ω|) ≤
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidDist pData n).nonneg ω
  have hunion :
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        ∑ c ∈ C, eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    eventProb_biUnion_le (iidDist pData n) C (fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|)
  have htail : ∀ c ∈ C,
      eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := fun c _ =>
    hoeffding_iid_two_sided pData (fun z => loss (condLaw c z.1) z) hB (hLossBound c) hn hε
  calc eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |R θ - Rn θ ω|)
      ≤ eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) := hmono
    _ ≤ ∑ c ∈ C, eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
          hunion
    _ ≤ ∑ _c ∈ C, (2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2)))) := Finset.sum_le_sum htail
    _ = 2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Remark B.3 (p. 15, c009)**: The entropy function `f(t) = t log t` is `1`-log-Lipschitz on
`[0, 1]` for `|t - s| ≤ exp(-1)`:
`|t log t - s log s| ≤ |t - s| · |log |t - s||`. -/
theorem t_mul_log_logLipschitz {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hd : |t - s| ≤ Real.exp (-1)) :
    |t * Real.log t - s * Real.log s| ≤ |t - s| * |Real.log (|t - s|)| := by
  have hcore : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → b - a ≤ Real.exp (-1) →
      |b * Real.log b - a * Real.log a| ≤ (b - a) * |Real.log (b - a)| := by
    intro a b ha0 hab hb1 hle
    set h : ℝ := b - a
    have hh_pos : 0 < h := sub_pos.mpr hab
    have hh_lt1 : h < 1 := lt_of_le_of_lt hle (by
      rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_lt_exp (one_ne_zero)]))
    have hlog_h_le : Real.log h ≤ -1 := by
      have := Real.log_le_log hh_pos hle
      simpa using this
    have habs_log : |Real.log h| = -Real.log h := abs_of_nonpos (by linarith)
    let g : ℝ → ℝ := fun u => (u + h) * Real.log (u + h) - u * Real.log u
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 - h)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - h))
      · exact (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).continuousOn.sub
          Real.continuous_mul_log.continuousOn
      · intro u hu
        rw [interior_Icc] at hu
        have hu_pos : 0 < u := hu.1
        have huh_pos : 0 < u + h := by linarith
        have d1 : HasDerivAt (fun x : ℝ => (x + h) * Real.log (x + h)) (Real.log (u + h) + 1) u := by
          have ha : HasDerivAt (fun x : ℝ => x + h) 1 u := by
            simpa using (hasDerivAt_id' u).add_const h
          have hl := ha.log (ne_of_gt huh_pos)
          convert ha.mul hl using 1
          field_simp [ne_of_gt huh_pos]
        have d2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log u + 1) u := by
          have hl := Real.hasDerivAt_log (ne_of_gt hu_pos)
          convert (hasDerivAt_id' u).mul hl using 1
          field_simp [ne_of_gt hu_pos]
        exact (d1.sub d2).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_pos : 0 < u := hu.1
        have huh_pos : 0 < u + h := by linarith
        have d1 : HasDerivAt (fun x : ℝ => (x + h) * Real.log (x + h)) (Real.log (u + h) + 1) u := by
          have ha : HasDerivAt (fun x : ℝ => x + h) 1 u := by
            simpa using (hasDerivAt_id' u).add_const h
          have hl := ha.log (ne_of_gt huh_pos)
          convert ha.mul hl using 1
          field_simp [ne_of_gt huh_pos]
        have d2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log u + 1) u := by
          have hl := Real.hasDerivAt_log (ne_of_gt hu_pos)
          convert (hasDerivAt_id' u).mul hl using 1
          field_simp [ne_of_gt hu_pos]
        have hd : HasDerivAt g ((Real.log (u + h) + 1) - (Real.log u + 1)) u := d1.sub d2
        rw [hd.deriv]
        have hlt : Real.log u ≤ Real.log (u + h) := Real.log_le_log hu_pos (by linarith)
        linarith
    have ha_mem : a ∈ Set.Icc 0 (1 - h) := ⟨ha0, by dsimp [h]; linarith⟩
    have hlo : g 0 ≤ g a := hg_mono ⟨le_rfl, by linarith⟩ ha_mem ha0
    have hhi : g a ≤ g (1 - h) := hg_mono ha_mem ⟨by linarith, le_rfl⟩ (by dsimp [h]; linarith)
    have hg0 : g 0 = h * Real.log h := by simp [g]
    have hg1 : g (1 - h) = -(1 - h) * Real.log (1 - h) := by
      dsimp [g]; rw [sub_add_cancel, Real.log_one, mul_zero]; ring
    have hg1_le : g (1 - h) ≤ h := by
      rw [hg1]
      have h1h : 0 < 1 - h := by linarith
      have hlog_inv := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) h1h)
      rw [Real.log_div one_ne_zero (ne_of_gt h1h), Real.log_one, zero_sub] at hlog_inv
      have hmul := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt h1h)
      have hcancel : (1 - h) * (1 / (1 - h) - 1) = h := by field_simp [ne_of_gt h1h]; ring
      linarith
    have hga : g a = b * Real.log b - a * Real.log a := by
      dsimp [g, h]; ring_nf
    rw [← hga, habs_log, abs_le]
    constructor
    · linarith [hlo, hg0]
    · have : h ≤ h * (-Real.log h) := by nlinarith
      linarith [hhi, hg1_le]
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hpos : |t - s| = t - s := abs_of_pos (sub_pos.mpr hst)
    rw [hpos] at hd ⊢
    exact hcore hs0 hst ht1 hd
  · simp
  · have hpos : |t - s| = s - t := by rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr hts)
    rw [hpos] at hd ⊢
    rw [abs_sub_comm]
    exact hcore ht0 hts hs1 hd

/-- **Remark B.3 (p. 15, c009)**: Exact inverse scaling of `r ↦ r |log r|`:
for every `y ∈ (0, exp(-1)]`, setting `r = y / (2 |log y|)` satisfies `0 < r ≤ exp(-1)` and
`r · |log r| ≤ y`. -/
theorem logLipschitz_inverse_bound {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ Real.exp (-1)) :
    let r := y / (2 * |Real.log y|)
    0 < r ∧ r ≤ Real.exp (-1) ∧ r * |Real.log r| ≤ y := by
  intro r
  have hlog_le : Real.log y ≤ -1 := by
    have := Real.log_le_log hy0 hy1
    simpa using this
  set u : ℝ := -Real.log y
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have habs_y : |Real.log y| = u := abs_of_nonpos (by linarith)
  have hr_eq : r = y / (2 * u) := by dsimp [r]; rw [habs_y]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_le_y : r ≤ y := by
    rw [hr_eq]
    exact div_le_self (le_of_lt hy0) (by linarith)
  have hr_le_e : r ≤ Real.exp (-1) := hr_le_y.trans hy1
  have hlog_r : Real.log r = -(u + Real.log (2 * u)) := by
    rw [hr_eq, Real.log_div (ne_of_gt hy0) (by positivity)]
    dsimp [u]; ring
  have hlog2u_pos : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
  have habs_r : |Real.log r| = u + Real.log (2 * u) := by
    rw [hlog_r, abs_neg, abs_of_nonneg (by linarith)]
  have hlog2u_le : Real.log (2 * u) ≤ u := by
    have hlog2 : Real.log 2 < 1 := by
      have h2lt : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2lt
      simpa using this
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  refine ⟨hr_pos, hr_le_e, ?_⟩
  rw [habs_r, hr_eq]
  calc y / (2 * u) * (u + Real.log (2 * u))
      ≤ y / (2 * u) * (2 * u) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = y := div_mul_cancel₀ y (by positivity)

open Classical in
/-- **Remark B.3 (p. 15, c009)**: Improved covering generalization bound for `M`-log-Lipschitz
losses (such as relative entropy): for `ε / (4 M) ≤ exp(-1)`, covering `SΘ` at the strictly larger
log-Lipschitz radius `r = (ε / (4 M)) / (2 |log(ε / (4 M))|)` yields
`Pr(∃ θ ∈ SΘ, |R(θ) - R_n(θ)| ≥ ε) ≤ 2 |C| exp(-n ε² / (2 B²))`. -/
theorem remarkB3_logLipschitz_generalization_bound {Θ X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (pData : FinDist (X × Y))
    (lossOf : Θ → X × Y → ℝ)
    (distΘ : Θ → Θ → ℝ) (SΘ : Set Θ) (C : Finset Θ)
    {M B ε : ℝ} (hM : 0 < M) (hB : 0 < B) (hε : 0 < ε)
    (hsmall : ε / (4 * M) ≤ Real.exp (-1))
    (hdist_nn : ∀ θ₁ θ₂, 0 ≤ distΘ θ₁ θ₂)
    (hLogLip : ∀ θ₁ θ₂ z, distΘ θ₁ θ₂ ≤ Real.exp (-1) →
      |lossOf θ₁ z - lossOf θ₂ z| ≤ M * (distΘ θ₁ θ₂ * |Real.log (distΘ θ₁ θ₂)|))
    (hLossBound : ∀ θ z, -(B / 2) ≤ lossOf θ z ∧ lossOf θ z ≤ B / 2)
    (hcover : ∀ θ ∈ SΘ, ∃ c ∈ C,
      distΘ θ c ≤ (ε / (4 * M)) / (2 * |Real.log (ε / (4 * M))|))
    {n : ℕ} (hn : 1 ≤ n) :
    let R : Θ → ℝ := fun θ => pData.expect (lossOf θ)
    let Rn : Θ → (Fin n → X × Y) → ℝ :=
      fun θ ω => (1 / (n : ℝ)) * ∑ i : Fin n, lossOf θ (ω i)
    eventProb (iidDist pData n)
        (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |R θ - Rn θ ω|) ≤
      2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
  classical
  intro R Rn
  set y : ℝ := ε / (4 * M)
  have hy0 : 0 < y := by positivity
  set r : ℝ := y / (2 * |Real.log y|)
  obtain ⟨hr0, hre, hrmod⟩ := logLipschitz_inverse_bound hy0 hsmall
  have hmod_mono : ∀ {u : ℝ}, 0 ≤ u → u ≤ r → u * |Real.log u| ≤ r * |Real.log r| := by
    intro u hu0 hur
    by_cases huz : u = 0
    · subst huz; simp; positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
      have hmono : MonotoneOn (fun x : ℝ => -x * Real.log x) (Set.Ioc 0 (Real.exp (-1))) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp (-1)))
        · exact (Real.continuous_mul_log.neg).continuousOn.congr (fun x _ => by
            simp only [Pi.neg_apply]; ring)
        · intro x hx
          rw [interior_Ioc] at hx
          have hl := Real.hasDerivAt_log (ne_of_gt hx.1)
          have hd : HasDerivAt (fun s : ℝ => -s * Real.log s) (-(Real.log x + 1)) x := by
            convert ((hasDerivAt_id' x).neg.mul hl) using 1
            simp only [Pi.neg_apply]; field_simp [ne_of_gt hx.1]; ring
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          have hl := Real.hasDerivAt_log (ne_of_gt hx.1)
          have hd : HasDerivAt (fun s : ℝ => -s * Real.log s) (-(Real.log x + 1)) x := by
            convert ((hasDerivAt_id' x).neg.mul hl) using 1
            simp only [Pi.neg_apply]; field_simp [ne_of_gt hx.1]; ring
          rw [hd.deriv]
          have hlog : Real.log x ≤ -1 := by
            have := Real.log_le_log hx.1 (le_of_lt hx.2)
            simpa using this
          linarith
      have hu_mem : u ∈ Set.Ioc 0 (Real.exp (-1)) := ⟨hu_pos, hur.trans hre⟩
      have hr_mem : r ∈ Set.Ioc 0 (Real.exp (-1)) := ⟨hr0, hre⟩
      have hle := hmono hu_mem hr_mem hur
      have hlog_u : Real.log u ≤ 0 :=
        le_trans (by simpa using Real.log_le_log hu_pos (hur.trans hre)) (by norm_num)
      have hlog_r : Real.log r ≤ 0 :=
        le_trans (by simpa using Real.log_le_log hr0 hre) (by norm_num)
      rw [abs_of_nonpos hlog_u, abs_of_nonpos hlog_r]
      linarith
  let gap : Θ → (Fin n → X × Y) → ℝ := fun θ ω => R θ - Rn θ ω
  have hsub :
      (Finset.univ.filter fun ω : Fin n → X × Y => ∃ θ ∈ SΘ, ε ≤ |gap θ ω|) ⊆
      C.biUnion (fun c => Finset.univ.filter fun ω : Fin n → X × Y => ε / 2 ≤ |gap c ω|) := by
    intro ω hω
    obtain ⟨θ, hθS, hθ⟩ := (Finset.mem_filter.mp hω).2
    obtain ⟨c, hcC, hdist⟩ := hcover θ hθS
    refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hpt : ∀ z : X × Y, |lossOf θ z - lossOf c z| ≤ ε / 4 := fun z => by
      have h1 := hLogLip θ c z (hdist.trans hre)
      have h2 := hmod_mono (hdist_nn θ c) hdist
      have h3 : M * (distΘ θ c * |Real.log (distΘ θ c)|) ≤ M * y :=
        mul_le_mul_of_nonneg_left (h2.trans hrmod) (le_of_lt hM)
      have hMy : M * y = ε / 4 := by dsimp [y]; field_simp [ne_of_gt hM]
      linarith
    have hRdiff : |R θ - R c| ≤ ε / 4 := by
      dsimp [R]; unfold expect
      rw [← Finset.sum_sub_distrib]
      calc |∑ z : X × Y, (pData.prob z * lossOf θ z - pData.prob z * lossOf c z)|
          ≤ ∑ z : X × Y, |pData.prob z * lossOf θ z - pData.prob z * lossOf c z| :=
              Finset.abs_sum_le_sum_abs ..
        _ = ∑ z : X × Y, pData.prob z * |lossOf θ z - lossOf c z| :=
              Finset.sum_congr rfl fun z _ => by
                rw [← mul_sub, abs_mul, abs_of_nonneg (pData.nonneg z)]
        _ ≤ ∑ z : X × Y, pData.prob z * (ε / 4) :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (pData.nonneg z)
        _ = ε / 4 := by rw [← Finset.sum_mul, pData.sum_one, one_mul]
    have hRndiff : |Rn θ ω - Rn c ω| ≤ ε / 4 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      dsimp [Rn]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
      calc (1 / (n : ℝ)) * |∑ i : Fin n, (lossOf θ (ω i) - lossOf c (ω i))|
          ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |lossOf θ (ω i) - lossOf c (ω i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
        _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (ε / 4) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt (ω i)) (by positivity)
        _ = ε / 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hn_pos]
    have hgap_diff : |gap θ ω - gap c ω| ≤ ε / 2 := by
      have hsplit : gap θ ω - gap c ω = (R θ - R c) - (Rn θ ω - Rn c ω) := by dsimp [gap]; ring
      have htri : |gap θ ω - gap c ω| ≤ |R θ - R c| + |Rn θ ω - Rn c ω| := by
        rw [hsplit]; exact abs_sub _ _
      linarith
    have htri2 : |gap θ ω| ≤ |gap θ ω - gap c ω| + |gap c ω| := by
      simpa [sub_add_cancel] using abs_add_le (gap θ ω - gap c ω) (gap c ω)
    linarith
  have hmono :
      eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |gap θ ω|) ≤
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidDist pData n).nonneg ω
  have hunion :
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        ∑ c ∈ C, eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    eventProb_biUnion_le (iidDist pData n) C (fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|)
  have htail : ∀ c ∈ C,
      eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := fun c _ =>
    hoeffding_iid_two_sided pData (lossOf c) hB (hLossBound c) hn hε
  calc eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |R θ - Rn θ ω|)
      ≤ eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) := hmono
    _ ≤ ∑ c ∈ C, eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
          hunion
    _ ≤ ∑ _c ∈ C, (2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2)))) := Finset.sum_le_sum htail
    _ = 2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

open Classical in
/-- **Remark B.4 (p. 15, c009)**: Relaxing boundedness to `σ`-sub-Gaussian losses yields the
uniform generalization bound `2 |C| exp(-n ε² / (8 σ²))` (recovering `2 |C| exp(-n ε² / (2 B²))`
for `σ = B / 2`). -/
theorem remarkB4_subGaussian_generalization_bound {Θ Z : Type*} [Fintype Z] [DecidableEq Z]
    (pData : FinDist Z) (lossOf : Θ → Z → ℝ) (SΘ : Set Θ) (C : Finset Θ)
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε)
    (hsg : ∀ c ∈ C, ∀ t : ℝ,
      pData.expect (fun z => Real.exp (t * (lossOf c z - pData.expect (lossOf c)))) ≤
        Real.exp (t ^ 2 * σ ^ 2 / 2))
    {n : ℕ} (hn : 1 ≤ n)
    (hcover : ∀ θ ∈ SΘ, ∃ c ∈ C, ∀ ω : Fin n → Z,
      |(pData.expect (lossOf θ) - (1 / (n : ℝ)) * ∑ i : Fin n, lossOf θ (ω i)) -
        (pData.expect (lossOf c) - (1 / (n : ℝ)) * ∑ i : Fin n, lossOf c (ω i))| ≤ ε / 2) :
    let R : Θ → ℝ := fun θ => pData.expect (lossOf θ)
    let Rn : Θ → (Fin n → Z) → ℝ := fun θ ω => (1 / (n : ℝ)) * ∑ i : Fin n, lossOf θ (ω i)
    eventProb (iidDist pData n)
        (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |R θ - Rn θ ω|) ≤
      2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (8 * σ ^ 2))) := by
  classical
  intro R Rn
  let gap : Θ → (Fin n → Z) → ℝ := fun θ ω => R θ - Rn θ ω
  have hsub :
      (Finset.univ.filter fun ω : Fin n → Z => ∃ θ ∈ SΘ, ε ≤ |gap θ ω|) ⊆
      C.biUnion (fun c => Finset.univ.filter fun ω : Fin n → Z => ε / 2 ≤ |gap c ω|) := by
    intro ω hω
    obtain ⟨θ, hθS, hθ⟩ := (Finset.mem_filter.mp hω).2
    obtain ⟨c, hcC, hdiff⟩ := hcover θ hθS
    refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have htri : |gap θ ω| ≤ |gap θ ω - gap c ω| + |gap c ω| := by
      simpa [sub_add_cancel] using abs_add_le (gap θ ω - gap c ω) (gap c ω)
    linarith [hdiff ω]
  have hmono :
      eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |gap θ ω|) ≤
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidDist pData n).nonneg ω
  have hunion :
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        ∑ c ∈ C, eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    eventProb_biUnion_le (iidDist pData n) C (fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|)
  have htail : ∀ c ∈ C,
      eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        2 * Real.exp (-((n : ℝ) * ε ^ 2 / (8 * σ ^ 2))) := fun c hc => by
    have h := subGaussian_iid_two_sided pData (lossOf c) hσ (hsg c hc) hn (by positivity : 0 < ε / 2)
    have hexp : (n : ℝ) * (ε / 2) ^ 2 / (2 * σ ^ 2) = (n : ℝ) * ε ^ 2 / (8 * σ ^ 2) := by
      field_simp [ne_of_gt hσ]; ring
    rwa [hexp] at h
  calc eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ SΘ, ε ≤ |R θ - Rn θ ω|)
      ≤ eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) := hmono
    _ ≤ ∑ c ∈ C, eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
          hunion
    _ ≤ ∑ _c ∈ C, (2 * Real.exp (-((n : ℝ) * ε ^ 2 / (8 * σ ^ 2)))) := Finset.sum_le_sum htail
    _ = 2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (8 * σ ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ============================================================================================
    SECTION 3B: Matrix Determinant Monotonicity, Continuous Effective Dimension (Def. 3.1),
    and Continuous Fisher-Metric Volumetric Covering Bound (Lemma B.1; c005, c007)
    ============================================================================================ -/

/-- Parameter cube `Θ = [-1, 1]^d ⊂ ℝ^d` (Theorem 3.2, Lemma B.1, Theorem B.5, Lemma B.6). -/
def paramCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ : Fin d => (1 : ℝ))

theorem measurableSet_paramCube (d : ℕ) : MeasurableSet (paramCube d) :=
  measurableSet_Icc

/-- Exact Lebesgue volume `V_Θ = volume([-1, 1]^d) = 2^d`. -/
theorem volume_paramCube (d : ℕ) :
    (MeasureTheory.volume (paramCube d)).toReal = (2 : ℝ) ^ d := by
  unfold paramCube
  rw [Real.volume_Icc_pi_toReal (fun _ => by norm_num : (fun _ : Fin d => (-1 : ℝ)) ≤ fun _ => 1)]
  simp [Finset.prod_const]
  norm_num

theorem volume_paramCube_ne_top (d : ℕ) : MeasureTheory.volume (paramCube d) ≠ ⊤ := by
  unfold paramCube
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem paramCube_euclid_sq_le {d : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ paramCube d) :
    ∑ i : Fin d, θ i ^ 2 ≤ (d : ℝ) := by
  calc ∑ i : Fin d, θ i ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have hlo : (-1 : ℝ) ≤ θ i := hθ.1 i
          have hhi : θ i ≤ 1 := hθ.2 i
          nlinarith
    _ = (d : ℝ) := by simp

/-- Scale factor `κ(γ, n) = γ n / (2 π log n)` from Definition 3.1 Eq. (2). -/
noncomputable def fisherKappa (γ n : ℝ) : ℝ :=
  γ * n / (2 * Real.pi * Real.log n)

/-- Parameter-averaged square-root determinant
`(1 / 2^d) ∫_{[-1,1]^d} √det(I_d + κ F̂(θ)) dθ` w.r.t. Lebesgue measure. -/
noncomputable def avgSqrtDetIntegral {d : ℕ} (κ : ℝ)
    (Fhat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ d) * ∫ θ in paramCube d, Real.sqrt ((1 + κ • Fhat θ).det)

/-- **Definition 3.1 (Eq. 2, c005)**: Continuous Lebesgue-integral effective dimension
`d_{γ,n}(M_Θ) = 2 log((1 / 2^d) ∫_{[-1,1]^d} √det(I_d + κ F̂(θ)) dθ) / log κ`. -/
noncomputable def effectiveDimIntegral {d : ℕ} (γ n : ℝ)
    (Fhat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  effectiveDim (fisherKappa γ n) (avgSqrtDetIntegral (fisherKappa γ n) Fhat)

/-- **Definition 3.1 (p. 5, c005)**: Continuous Lebesgue-integral Fisher trace normalization
`F̂(θ) = (d · 2^d / ∫_Θ tr(F(θ)) dθ) F(θ)` has exact parameter-average trace `d`. -/
theorem normalized_fisher_integral_mean_trace_eq_d {d : ℕ}
    (F : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hpos : 0 < ∫ θ in paramCube d, (F θ).trace) :
    let β := (d : ℝ) * (2 : ℝ) ^ d / ∫ θ in paramCube d, (F θ).trace
    (1 / (2 : ℝ) ^ d) * ∫ θ in paramCube d, (β • F θ).trace = (d : ℝ) := by
  intro β
  have htr : ∀ θ : Fin d → ℝ, (β • F θ).trace = β * (F θ).trace := fun θ => by
    simp [Matrix.trace_smul]
  simp_rw [htr]
  rw [MeasureTheory.integral_const_mul]
  dsimp [β]
  have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  field_simp [ne_of_gt hpos, h2d]

/-- Exact inversion identity `κ^(effectiveDim κ A / 2) = A` whenever `κ > 1` and `A > 0`. -/
theorem rpow_effectiveDim_half_eq {κ A : ℝ} (hκ : 1 < κ) (hA : 0 < A) :
    κ ^ (effectiveDim κ A / 2) = A := by
  have hκ0 : 0 < κ := by linarith
  have hlog : Real.log κ ≠ 0 := ne_of_gt (Real.log_pos hκ)
  rw [Real.rpow_def_of_pos hκ0]
  unfold effectiveDim
  have hexp : Real.log κ * (2 * Real.log A / Real.log κ / 2) = Real.log A := by
    field_simp [hlog]
  rw [hexp, Real.exp_log hA]

/-! ### Real symmetric matrix spectral & determinant monotonicity lemmas -/

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hih hfs (le_trans hfa hga)

private lemma real_isHermitian_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    let U : Matrix ι ι ℝ := hA.eigenvectorUnitary.1
    A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
  intro U
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hcomp : (RCLike.ofReal ∘ hA.eigenvalues) = hA.eigenvalues := by
    funext i; simp
  simpa [U, hcomp, Matrix.star_eq_conjTranspose] using h

private lemma unitary_mul_conjTranspose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) :
    U.1 * U.1ᴴ = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff).mp U.2
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma unitary_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) :
    U.1ᴴ * U.1 = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp U.2
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma posSemidef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · show (c • A)ᴴ = c • A
    rw [Matrix.conjTranspose_smul, star_trivial, hA.1.eq]
  · intro x
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hA.dotProduct_mulVec_nonneg x)

private lemma posSemidef_add_real {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A + B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · show (A + B)ᴴ = A + B
    rw [Matrix.conjTranspose_add, hA.1.eq, hB.1.eq]
  · intro x
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_nonneg x)

private lemma posSemidef_one_add_smul_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) : (1 + κ • A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · show (1 + κ • A)ᴴ = 1 + κ • A
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      star_trivial, hA.1.eq]
  · intro x hx
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hx_pos : 0 < star x ⬝ᵥ x := by
      have hex : ∃ i : Fin d, x i ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨i, hi⟩ := hex
      have hterm : 0 < x i * x i := mul_self_pos.mpr hi
      have hle : x i * x i ≤ ∑ j : Fin d, x j * x j :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct] using lt_of_lt_of_le hterm hle
    have hA_nn : 0 ≤ κ * (star x ⬝ᵥ A *ᵥ x) := mul_nonneg hκ (hA.dotProduct_mulVec_nonneg x)
    linarith

/-- Exact eigenvalue product formula `det(I + κ A) = ∏ i, (1 + κ λ_i)` for real symmetric `A`. -/
theorem det_one_add_smul_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (κ : ℝ) :
    (1 + κ • A).det = ∏ i : ι, (1 + κ * hA.eigenvalues i) := by
  set U : Matrix ι ι ℝ := hA.eigenvectorUnitary.1
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := real_isHermitian_spectral_eq hA
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose_self hA.eigenvectorUnitary
  have hconj : 1 + κ • A = U * Matrix.diagonal (fun i => 1 + κ * hA.eigenvalues i) * Uᴴ := by
    have hdiag : (1 : Matrix ι ι ℝ) + κ • Matrix.diagonal hA.eigenvalues =
        Matrix.diagonal (fun i => 1 + κ * hA.eigenvalues i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc 1 + κ • A
        = U * 1 * Uᴴ + κ • (U * Matrix.diagonal hA.eigenvalues * Uᴴ) := by
            rw [Matrix.mul_one, hUU, ← hspec]
      _ = U * (1 + κ • Matrix.diagonal hA.eigenvalues) * Uᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * Matrix.diagonal (fun i => 1 + κ * hA.eigenvalues i) * Uᴴ := by rw [hdiag]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hdetU : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  calc U.det * (∏ i : ι, (1 + κ * hA.eigenvalues i)) * Uᴴ.det
      = (U.det * Uᴴ.det) * (∏ i : ι, (1 + κ * hA.eigenvalues i)) := by ring
    _ = ∏ i : ι, (1 + κ * hA.eigenvalues i) := by rw [hdetU, one_mul]

/-- For real PSD `A` and `κ ≥ 0`, `1 ≤ det(I_d + κ A)`. -/
theorem one_le_det_one_add_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) :
    1 ≤ (1 + κ • A).det := by
  rw [det_one_add_smul_eq_prod hA.1 κ]
  calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
    _ ≤ ∏ i : Fin d, (1 + κ * hA.1.eigenvalues i) :=
        real_prod_le_prod Finset.univ (fun _ _ => zero_le_one) fun i _ => by
          have := hA.eigenvalues_nonneg i
          nlinarith

/-- **Halmos [55] Operator Monotonicity of Determinant (Appendix B.1, p. 13)**:
If `0 < A ⪯ B` for real symmetric matrices (`A.PosDef`, `B.PosDef`, `(B - A).PosSemidef`),
then `A.det ≤ B.det`. -/
theorem det_le_det_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  set U : Matrix (Fin d) (Fin d) ℝ := hA.1.eigenvectorUnitary.1
  set D : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun i => (Real.sqrt (hA.1.eigenvalues i))⁻¹
  set W : Matrix (Fin d) (Fin d) ℝ := U * D
  have hD_symm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hUHU : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hA.1.eigenvectorUnitary
  have hspecA : A = U * Matrix.diagonal hA.1.eigenvalues * Uᴴ := real_isHermitian_spectral_eq hA.1
  have hWAW : Wᴴ * A * W = 1 := by
    have hDlamD : D * Matrix.diagonal hA.1.eigenvalues * D = 1 := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hpos : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
        calc (Real.sqrt (hA.1.eigenvalues i))⁻¹ * hA.1.eigenvalues i *
              (Real.sqrt (hA.1.eigenvalues i))⁻¹
            = hA.1.eigenvalues i / (Real.sqrt (hA.1.eigenvalues i) *
                Real.sqrt (hA.1.eigenvalues i)) := by ring
          _ = hA.1.eigenvalues i / hA.1.eigenvalues i := by
                rw [Real.mul_self_sqrt (le_of_lt hpos)]
          _ = 1 := div_self (ne_of_gt hpos)
      · simp [hij]
    calc Wᴴ * A * W
        = (Dᴴ * Uᴴ) * (U * Matrix.diagonal hA.1.eigenvalues * Uᴴ) * (U * D) := by
            simp [W, hspecA]
      _ = D * (Uᴴ * U) * Matrix.diagonal hA.1.eigenvalues * (Uᴴ * U) * D := by
            rw [hD_symm]; simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal hA.1.eigenvalues * D := by rw [hUHU, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hDlamD
  set C : Matrix (Fin d) (Fin d) ℝ := Wᴴ * B * W
  have hC : C.IsHermitian := by
    show (Wᴴ * B * W)ᴴ = Wᴴ * B * W
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.1.eq, Matrix.mul_assoc]
  have hCsub : (C - 1).PosSemidef := by
    have heq : C - 1 = Wᴴ * (B - A) * W := by
      rw [← hWAW]; dsimp [C]; rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    exact hBA.conjTranspose_mul_mul_same W
  set UC : Matrix (Fin d) (Fin d) ℝ := hC.eigenvectorUnitary.1
  have hUCHU : UCᴴ * UC = 1 := unitary_conjTranspose_mul_self hC.eigenvectorUnitary
  have hspecC : C = UC * Matrix.diagonal hC.eigenvalues * UCᴴ := real_isHermitian_spectral_eq hC
  have hdiagC : UCᴴ * (C - 1) * UC = Matrix.diagonal (fun i => hC.eigenvalues i - 1) := by
    have h1 : UCᴴ * C * UC = Matrix.diagonal hC.eigenvalues := by
      calc UCᴴ * C * UC
          = (UCᴴ * UC) * Matrix.diagonal hC.eigenvalues * (UCᴴ * UC) := by
              conv_lhs => rw [hspecC]
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hC.eigenvalues := by rw [hUCHU, Matrix.one_mul, Matrix.mul_one]
    calc UCᴴ * (C - 1) * UC
        = UCᴴ * C * UC - UCᴴ * 1 * UC := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Matrix.diagonal hC.eigenvalues - 1 := by rw [h1, Matrix.mul_one, hUCHU]
      _ = Matrix.diagonal (fun i => hC.eigenvalues i - 1) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
  have heig_ge1 : ∀ i : Fin d, 1 ≤ hC.eigenvalues i := fun i => by
    have hnn := (hCsub.conjTranspose_mul_mul_same UC).diag_nonneg (i := i)
    rw [hdiagC] at hnn
    simp only [Matrix.diagonal_apply_eq] at hnn
    linarith
  have hCdet : 1 ≤ C.det := by
    rw [hC.det_eq_prod_eigenvalues]
    calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin d, hC.eigenvalues i :=
          real_prod_le_prod Finset.univ (fun _ _ => zero_le_one) fun i _ => heig_ge1 i
  have hdetA_pos : 0 < A.det := hA.det_pos
  have hWdetA : (W.det ^ 2) * A.det = 1 := by
    have h := congrArg Matrix.det hWAW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial,
      Matrix.det_one] at h
    linarith [show W.det * A.det * W.det = W.det ^ 2 * A.det by ring]
  have hWdetB : C.det = (W.det ^ 2) * B.det := by
    dsimp [C]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial]
    ring
  have hmul : A.det * C.det = B.det := by
    rw [hWdetB]
    calc A.det * (W.det ^ 2 * B.det) = (W.det ^ 2 * A.det) * B.det := by ring
      _ = 1 * B.det := by rw [hWdetA]
      _ = B.det := one_mul _
  nlinarith

/-- **Sylvester Principal-Submatrix Determinant Lower Bound (Appendix B.3, c011)**:
For any real PSD matrix `M`, `κ ≥ 0`, and index subset `S : Finset (Fin d)`,
`det(I_{|S|} + κ M_S) ≤ det(I_d + κ M)`. -/
theorem det_one_add_smul_submatrix_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) (S : Finset (Fin d)) :
    (1 + κ • (M.submatrix (Subtype.val : ↥S → Fin d) Subtype.val)).det ≤ (1 + κ • M).det := by
  set U : Matrix (Fin d) (Fin d) ℝ := hM.1.eigenvectorUnitary.1
  set R : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) * Uᴴ
  have hRTR : Rᵀ * R = M := by
    have hD_symm : (Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)))ᵀ =
        Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hUHT : (Uᴴ)ᵀ = U := by
      ext i j; simp
    have hDsq : Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) *
        Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) =
        Matrix.diagonal hM.1.eigenvalues := by
      ext i j
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
      · simp [hij]
    calc Rᵀ * R
        = (Uᴴ)ᵀ * (Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)))ᵀ *
            (Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) * Uᴴ) := by
              dsimp [R]; rw [Matrix.transpose_mul]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) *
            Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i))) * Uᴴ := by
              rw [hUHT, hD_symm]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hM.1.eigenvalues * Uᴴ := by rw [hDsq]
      _ = M := (real_isHermitian_spectral_eq hM.1).symm
  let RS : Matrix (Fin d) ↥S ℝ := Matrix.of fun i j => R i j.1
  let RSc : Matrix (Fin d) ↥(Sᶜ) ℝ := Matrix.of fun i j => R i j.1
  have hsplit : R * Rᵀ = RS * RSᵀ + RSc * RScᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, RS, RSc, Matrix.of_apply]
    rw [← Finset.sum_add_sum_compl S (fun k : Fin d => R i k * R j k)]
    congr 1
    · exact (Finset.sum_coe_sort S (fun k => R i k * R j k)).symm
    · exact (Finset.sum_coe_sort Sᶜ (fun k => R i k * R j k)).symm
  have hsub : RSᵀ * RS = M.submatrix (Subtype.val : ↥S → Fin d) Subtype.val := by
    ext a b
    rw [← hRTR]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, RS]
  have hA_pd : (1 + κ • (RS * RSᵀ)).PosDef := by
    have hpsd : (RS * RSᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose RS
    exact posSemidef_one_add_smul_posDef hpsd hκ
  have hB_pd : (1 + κ • (R * Rᵀ)).PosDef := by
    have hpsd : (R * Rᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose R
    exact posSemidef_one_add_smul_posDef hpsd hκ
  have hdiff_psd : ((1 + κ • (R * Rᵀ)) - (1 + κ • (RS * RSᵀ))).PosSemidef := by
    have heq : (1 + κ • (R * Rᵀ)) - (1 + κ • (RS * RSᵀ)) = κ • (RSc * RScᵀ) := by
      rw [hsplit, smul_add]; abel
    rw [heq]
    have hpsd : (RSc * RScᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose RSc
    exact posSemidef_smul_real hpsd hκ
  calc (1 + κ • (M.submatrix (Subtype.val : ↥S → Fin d) Subtype.val)).det
      = (1 + (κ • RSᵀ) * RS).det := by rw [← hsub, Matrix.smul_mul]
    _ = (1 + RS * (κ • RSᵀ)).det := Matrix.det_one_add_mul_comm (κ • RSᵀ) RS
    _ = (1 + κ • (RS * RSᵀ)).det := by rw [Matrix.mul_smul]
    _ ≤ (1 + κ • (R * Rᵀ)).det := det_le_det_of_posDef_le hA_pd hB_pd hdiff_psd
    _ = (1 + R * (κ • Rᵀ)).det := by rw [Matrix.mul_smul]
    _ = (1 + (κ • Rᵀ) * R).det := Matrix.det_one_add_mul_comm R (κ • Rᵀ)
    _ = (1 + κ • M).det := by rw [Matrix.smul_mul, hRTR]

/-! ### Constructive Ellipsoidal Box-Covering Theorem (powers BOTH Lemma B.1 and Lemma B.6!) -/

/-- Axis-aligned closed cube centered at `c₀` with side length `L` in `ℝ^d`. -/
def closedBox {d : ℕ} (c₀ : Fin d → ℝ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun i => c₀ i - L / 2) (fun i => c₀ i + L / 2)

private lemma floor_bucket_abs_le_one {m : ℕ} (hm : 1 ≤ m) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁m : t₁ ≤ (m : ℝ)) (ht₂0 : 0 ≤ t₂) (ht₂m : t₂ ≤ (m : ℝ))
    (hidx : min (m - 1) (Nat.floor t₁) = min (m - 1) (Nat.floor t₂)) :
    |t₁ - t₂| ≤ 1 := by
  have hmem : ∀ {t : ℝ}, 0 ≤ t → t ≤ (m : ℝ) →
      ((min (m - 1) (Nat.floor t) : ℕ) : ℝ) ≤ t ∧
        t ≤ ((min (m - 1) (Nat.floor t) : ℕ) : ℝ) + 1 := by
    intro t ht0 htm
    by_cases hle : Nat.floor t ≤ m - 1
    · rw [min_eq_right hle]
      exact ⟨Nat.floor_le ht0, le_of_lt (Nat.lt_floor_add_one t)⟩
    · rw [min_eq_left (by omega : m - 1 ≤ Nat.floor t)]
      have hge : m ≤ Nat.floor t := by omega
      have htm_ge : (m : ℝ) ≤ t := (Nat.le_floor_iff ht0).mp hge
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm]; simp
      exact ⟨by linarith, by linarith⟩
  have h1 := hmem ht₁0 ht₁m
  have h2 := hmem ht₂0 ht₂m
  rw [hidx] at h1
  rw [abs_le]
  constructor <;> linarith

open Classical in
/-- **Constructive Ellipsoidal Box-Covering Theorem**:
Given ANY real symmetric PSD matrix `M : Matrix (Fin d) (Fin d) ℝ` (full rank or rank-deficient!),
any closed box `closedBox c₀ L` (`L > 0`), and any `ε > 0`, there exists a finite set of centers
`C ⊆ closedBox c₀ L` covering `closedBox c₀ L` in the `M`-ellipsoid semi-metric:
`∀ θ ∈ closedBox c₀ L, ∃ c ∈ C, (θ - c) ⬝ᵥ (M *ᵥ (θ - c)) ≤ ε²`,
with exact cardinality bound `C.card ≤ ∏ i : Fin d, (⌊d L √λ_i / ε⌋ + 1)`
(and hence BOTH the unconditional bound `(1 + d L)^d √det(I_d + ε⁻² M)` AND, when
`∀ i, ε ≤ L √λ_i`, the sharp volume-scaled bound `(1 + d)^d L^d √det(I_d + ε⁻² M)`). -/
theorem ellipsoid_box_cover_of_posSemidef {d : ℕ} (c₀ : Fin d → ℝ) {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    ∃ C : Finset (Fin d → ℝ),
      (∀ c ∈ C, c ∈ closedBox c₀ L) ∧
      (∀ θ ∈ closedBox c₀ L, ∃ c ∈ C, (θ - c) ⬝ᵥ (M *ᵥ (θ - c)) ≤ ε ^ 2) ∧
      (C.card : ℝ) ≤ ∏ i : Fin d, (((Nat.floor ((d : ℝ) * L * Real.sqrt (hM.1.eigenvalues i) / ε) + 1 : ℕ) : ℝ)) ∧
      (C.card : ℝ) ≤ (1 + (d : ℝ) * L) ^ d * Real.sqrt ((1 + (ε ^ 2)⁻¹ • M).det) := by
  have hdet_eq : Real.sqrt ((1 + (ε ^ 2)⁻¹ • M).det) =
      ∏ i : Fin d, Real.sqrt (1 + (Real.sqrt (hM.1.eigenvalues i) / ε) ^ 2) := by
    rw [det_one_add_smul_eq_prod hM.1 (ε ^ 2)⁻¹]
    have hrew : ∀ i : Fin d, 1 + (ε ^ 2)⁻¹ * hM.1.eigenvalues i =
        1 + (Real.sqrt (hM.1.eigenvalues i) / ε) ^ 2 := fun i => by
      rw [div_pow, Real.sq_sqrt (hM.eigenvalues_nonneg i)]; ring
    simp_rw [hrew]
    rw [Real.sqrt_prod _ (fun i _ => by positivity)]
  have hprod_bound :
      (∏ i : Fin d, (((Nat.floor ((d : ℝ) * L * Real.sqrt (hM.1.eigenvalues i) / ε) + 1 : ℕ) : ℝ))) ≤
        (1 + (d : ℝ) * L) ^ d * Real.sqrt ((1 + (ε ^ 2)⁻¹ • M).det) := by
    rw [hdet_eq]
    have hcard_d : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
    rw [show (1 + (d : ℝ) * L) ^ d = ∏ _i : Fin d, (1 + (d : ℝ) * L) by
      rw [Finset.prod_const, hcard_d]]
    rw [← Finset.prod_mul_distrib]
    refine real_prod_le_prod Finset.univ (fun i _ => by positivity) fun i _ => ?_
    set u : ℝ := Real.sqrt (hM.1.eigenvalues i) / ε
    have hu0 : 0 ≤ u := by positivity
    have hfl : ((Nat.floor ((d : ℝ) * L * u) : ℕ) : ℝ) ≤ (d : ℝ) * L * u :=
      Nat.floor_le (by positivity)
    have h1 : 1 ≤ Real.sqrt (1 + u ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : u ≤ Real.sqrt (1 + u ^ 2) := by
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu0).symm
        _ ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have heq_arg : (d : ℝ) * L * Real.sqrt (hM.1.eigenvalues i) / ε = (d : ℝ) * L * u := by
      dsimp [u]; ring
    rw [Nat.cast_add, Nat.cast_one, heq_arg]
    have hdL0 : 0 ≤ (d : ℝ) * L := by positivity
    nlinarith
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨{c₀}, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro θ _
      refine ⟨c₀, Finset.mem_singleton_self _, ?_⟩
      simp [dotProduct, sq_nonneg]
    · simp
    · simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
    set U : Matrix (Fin d) (Fin d) ℝ := hM.1.eigenvectorUnitary.1
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose_self hM.1.eigenvectorUnitary
    have hspec : M = U * Matrix.diagonal hM.1.eigenvalues * Uᴴ := real_isHermitian_spectral_eq hM.1
    set s : Fin d → ℝ := fun i => Real.sqrt (hM.1.eigenvalues i)
    set R : ℝ := Real.sqrt (d : ℝ) * (L / 2)
    have hR_pos : 0 < R := mul_pos (Real.sqrt_pos.mpr hd_pos) (by linarith)
    set m : Fin d → ℕ := fun i => Nat.floor ((d : ℝ) * L * s i / ε) + 1
    let y : (Fin d → ℝ) → (Fin d → ℝ) := fun θ => Uᴴ *ᵥ (θ - c₀)
    let tcoord : (Fin d → ℝ) → Fin d → ℝ := fun θ i => (y θ i + R) * (m i : ℝ) / (2 * R)
    let idx : (Fin d → ℝ) → (∀ i : Fin d, Fin (m i)) := fun θ i =>
      ⟨min (m i - 1) (Nat.floor (tcoord θ i)), by dsimp [m]; omega⟩
    let nonemptyIdx : Finset (∀ i : Fin d, Fin (m i)) :=
      Finset.univ.filter fun k => ∃ θ ∈ closedBox c₀ L, idx θ = k
    let rep : (∀ i : Fin d, Fin (m i)) → (Fin d → ℝ) := fun k =>
      if hk : ∃ θ ∈ closedBox c₀ L, idx θ = k then Classical.choose hk else c₀
    let C : Finset (Fin d → ℝ) := nonemptyIdx.image rep
    have hvec_iso : ∀ v : Fin d → ℝ, (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = v ⬝ᵥ v := fun v => by
      have h1 : (Uᴴ *ᵥ v) = (v ᵥ* U) := by
        funext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      calc (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v)
          = (v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) := by rw [h1]
        _ = v ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ v)) := (Matrix.dotProduct_mulVec v U (Uᴴ *ᵥ v)).symm
        _ = v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hUU, Matrix.one_mulVec]
    have hquad_eq : ∀ v : Fin d → ℝ,
        v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin d, (s i * (Uᴴ *ᵥ v) i) ^ 2 := fun v => by
      have h1 : (Uᴴ *ᵥ v) = (v ᵥ* U) := by
        funext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      calc v ⬝ᵥ (M *ᵥ v)
          = v ⬝ᵥ ((U * Matrix.diagonal hM.1.eigenvalues * Uᴴ) *ᵥ v) := by conv_lhs => rw [hspec]
        _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal hM.1.eigenvalues *ᵥ (Uᴴ *ᵥ v))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal hM.1.eigenvalues *ᵥ (Uᴴ *ᵥ v)) :=
              Matrix.dotProduct_mulVec ..
        _ = (Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal hM.1.eigenvalues *ᵥ (Uᴴ *ᵥ v)) := by rw [h1]
        _ = ∑ i : Fin d, (s i * (Uᴴ *ᵥ v) i) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, Real.sq_sqrt (hM.eigenvalues_nonneg i)]; ring
    have hy_bound : ∀ θ ∈ closedBox c₀ L, ∀ i : Fin d, |y θ i| ≤ R := by
      intro θ hθ i
      have hsq_sum : ∑ j : Fin d, (y θ j) ^ 2 ≤ R ^ 2 := by
        have hsum_eq : ∑ j : Fin d, (y θ j) ^ 2 = ∑ j : Fin d, (θ j - c₀ j) ^ 2 := by
          have := hvec_iso (θ - c₀)
          simpa [y, dotProduct, sq] using this
        rw [hsum_eq]
        calc ∑ j : Fin d, (θ j - c₀ j) ^ 2
            ≤ ∑ _j : Fin d, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => by
                have hlo : c₀ j - L / 2 ≤ θ j := hθ.1 j
                have hhi : θ j ≤ c₀ j + L / 2 := hθ.2 j
                nlinarith
          _ = (d : ℝ) * (L / 2) ^ 2 := by simp
          _ = R ^ 2 := by dsimp [R]; rw [mul_pow, Real.sq_sqrt (le_of_lt hd_pos)]
      have hle : (y θ i) ^ 2 ≤ R ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun j => (y θ j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)) hsq_sum
      nlinarith [sq_abs (y θ i), abs_nonneg (y θ i)]
    have hcard_le : (C.card : ℝ) ≤ ∏ i : Fin d, (m i : ℝ) := by
      have h1 : C.card ≤ nonemptyIdx.card := Finset.card_image_le
      have h2 : nonemptyIdx.card ≤ Fintype.card (∀ i : Fin d, Fin (m i)) :=
        Finset.card_le_univ _
      have h3 : Fintype.card (∀ i : Fin d, Fin (m i)) = ∏ i : Fin d, m i := by
        simp [Fintype.card_pi, Fintype.card_fin]
      have hnat : C.card ≤ ∏ i : Fin d, m i := h1.trans (h2.trans (le_of_eq h3))
      exact_mod_cast hnat
    refine ⟨C, ?_, ?_, hcard_le, hcard_le.trans hprod_bound⟩
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
      have hex : ∃ θ ∈ closedBox c₀ L, idx θ = k := (Finset.mem_filter.mp hk).2
      simp only [rep, hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    · intro θ hθ
      have hmem_idx : idx θ ∈ nonemptyIdx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, hθ, rfl⟩
      refine ⟨rep (idx θ), Finset.mem_image_of_mem rep hmem_idx, ?_⟩
      have hex : ∃ θ' ∈ closedBox c₀ L, idx θ' = idx θ := ⟨θ, hθ, rfl⟩
      set c := rep (idx θ)
      have hc_eq : c = Classical.choose hex := by
        simp only [c, rep, hex, ↓reduceDIte]
      have hc_box : c ∈ closedBox c₀ L := hc_eq ▸ (Classical.choose_spec hex).1
      have hc_idx : idx c = idx θ := hc_eq ▸ (Classical.choose_spec hex).2
      have hdiff_y : Uᴴ *ᵥ (θ - c) = y θ - y c := by
        dsimp [y]
        have : θ - c = (θ - c₀) - (c - c₀) := by ext i; simp
        rw [this, Matrix.mulVec_sub]
      rw [hquad_eq (θ - c), hdiff_y]
      have hcoord : ∀ i : Fin d, (s i * (y θ i - y c i)) ^ 2 ≤ ε ^ 2 / (d : ℝ) := by
        intro i
        have hmi1 : 1 ≤ m i := by dsimp [m]; omega
        have hmi_pos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast (by omega : 0 < m i)
        have ht1_lo : 0 ≤ tcoord θ i := by
          dsimp [tcoord]
          have := (abs_le.mp (hy_bound θ hθ i)).1
          have : 0 ≤ y θ i + R := by linarith
          positivity
        have ht1_hi : tcoord θ i ≤ (m i : ℝ) := by
          dsimp [tcoord]
          have := (abs_le.mp (hy_bound θ hθ i)).2
          rw [div_le_iff₀ (by positivity : 0 < 2 * R)]
          nlinarith
        have ht2_lo : 0 ≤ tcoord c i := by
          dsimp [tcoord]
          have := (abs_le.mp (hy_bound c hc_box i)).1
          have : 0 ≤ y c i + R := by linarith
          positivity
        have ht2_hi : tcoord c i ≤ (m i : ℝ) := by
          dsimp [tcoord]
          have := (abs_le.mp (hy_bound c hc_box i)).2
          rw [div_le_iff₀ (by positivity : 0 < 2 * R)]
          nlinarith
        have hidx_eq : min (m i - 1) (Nat.floor (tcoord θ i)) =
            min (m i - 1) (Nat.floor (tcoord c i)) := by
          have := congrArg (fun f => (f i).1) hc_idx.symm
          exact this
        have htdiff : |tcoord θ i - tcoord c i| ≤ 1 :=
          floor_bucket_abs_le_one hmi1 ht1_lo ht1_hi ht2_lo ht2_hi hidx_eq
        have hydiff : |y θ i - y c i| ≤ 2 * R / (m i : ℝ) := by
          have hrel : tcoord θ i - tcoord c i = (y θ i - y c i) * ((m i : ℝ) / (2 * R)) := by
            dsimp [tcoord]; ring
          rw [hrel, abs_mul, abs_of_pos (by positivity : 0 < (m i : ℝ) / (2 * R))] at htdiff
          rw [le_div_iff₀ hmi_pos]
          have hmul := mul_le_mul_of_nonneg_right htdiff (by positivity : 0 ≤ 2 * R)
          have hcancel : |y θ i - y c i| * ((m i : ℝ) / (2 * R)) * (2 * R) =
              |y θ i - y c i| * (m i : ℝ) := by field_simp [ne_of_gt hR_pos]
          linarith
        have hs_nn : 0 ≤ s i := Real.sqrt_nonneg _
        have hprod_le : s i * |y θ i - y c i| ≤ ε / Real.sqrt (d : ℝ) := by
          have hmi_gt : (d : ℝ) * L * s i / ε < (m i : ℝ) := by
            dsimp [m]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
          have h2R : 2 * R = Real.sqrt (d : ℝ) * L := by dsimp [R]; ring
          have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hd_pos)
          have hstep : s i * (2 * R / (m i : ℝ)) ≤ ε / Real.sqrt (d : ℝ) := by
            rw [h2R, ← mul_div_assoc, div_le_div_iff₀ hmi_pos (Real.sqrt_pos.mpr hd_pos)]
            have hmul := mul_le_mul_of_nonneg_right (le_of_lt hmi_gt) (le_of_lt hε)
            rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
            calc s i * (Real.sqrt (d : ℝ) * L) * Real.sqrt (d : ℝ)
                = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * L * s i := by ring
              _ = (d : ℝ) * L * s i := by rw [hsqd]
              _ ≤ (m i : ℝ) * ε := by linarith
              _ = ε * (m i : ℝ) := mul_comm _ _
          exact le_trans (mul_le_mul_of_nonneg_left hydiff hs_nn) hstep
        have habs_eq : |s i * (y θ i - y c i)| = s i * |y θ i - y c i| := by
          rw [abs_mul, abs_of_nonneg hs_nn]
        have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ε / Real.sqrt (d : ℝ))).mpr
          (habs_eq.le.trans hprod_le)
        rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hd_pos)] at hsq
        exact hsq
      calc ∑ i : Fin d, (s i * (y θ - y c) i) ^ 2
          ≤ ∑ _i : Fin d, (ε ^ 2 / (d : ℝ)) := Finset.sum_le_sum fun i _ => hcoord i
        _ = (d : ℝ) * (ε ^ 2 / (d : ℝ)) := by simp
        _ = ε ^ 2 := mul_div_cancel₀ _ (ne_of_gt hd_pos)

/-- **Riemannian Log-Derivative Comparison Lemma (corrected Eq. (6) of Lemma B.1)**:
If `F̂(θ)` is real symmetric positive definite on `paramCube d` and satisfies the directional
log-derivative bound `|deriv (fun t => Real.log (v ⬝ᵥ F̂(t • θ) *ᵥ v)) t| ≤ Λ · √(∑ i, θ_i²)`
for all `θ ∈ paramCube d`, `v ≠ 0`, `t ∈ [0, 1]`, then in Loewner order:
`exp(-√d Λ) F̂(0) ⪯ F̂(θ) ⪯ exp(√d Λ) F̂(0)` for every `θ ∈ paramCube d`. -/
theorem posDef_exp_comparison_of_log_deriv {d : ℕ}
    (Fhat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpd : ∀ θ ∈ paramCube d, (Fhat θ).PosDef)
    (hdiff : ∀ θ ∈ paramCube d, ∀ v : Fin d → ℝ, v ≠ 0 →
      ContinuousOn (fun t : ℝ => Real.log (v ⬝ᵥ (Fhat (t • θ) *ᵥ v))) (Set.Icc 0 1) ∧
      DifferentiableOn ℝ (fun t : ℝ => Real.log (v ⬝ᵥ (Fhat (t • θ) *ᵥ v))) (Set.Ioo 0 1) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (fun s : ℝ => Real.log (v ⬝ᵥ (Fhat (s • θ) *ᵥ v))) t| ≤
          Λ * Real.sqrt (∑ i : Fin d, θ i ^ 2)) :
    ∀ θ ∈ paramCube d,
      (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat 0 - Fhat θ).PosSemidef ∧
      (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat θ - Fhat 0).PosSemidef := by
  intro θ hθ
  have h0_mem : (0 : Fin d → ℝ) ∈ paramCube d := ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  have hbound_v : ∀ v : Fin d → ℝ,
      v ⬝ᵥ (Fhat θ *ᵥ v) ≤ Real.exp (Real.sqrt (d : ℝ) * Λ) * (v ⬝ᵥ (Fhat 0 *ᵥ v)) ∧
      v ⬝ᵥ (Fhat 0 *ᵥ v) ≤ Real.exp (Real.sqrt (d : ℝ) * Λ) * (v ⬝ᵥ (Fhat θ *ᵥ v)) := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · obtain ⟨hcont, hdiffOn, hder⟩ := hdiff θ hθ v hv
      have hmvt := exists_deriv_eq_slope (fun t : ℝ => Real.log (v ⬝ᵥ (Fhat (t • θ) *ᵥ v)))
        (by norm_num : (0 : ℝ) < 1) hcont hdiffOn
      obtain ⟨c, hc, hslope⟩ := hmvt
      simp only [sub_zero, div_one, one_smul, zero_smul] at hslope
      have hnorm : Real.sqrt (∑ i : Fin d, θ i ^ 2) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (paramCube_euclid_sq_le hθ)
      have habs : |Real.log (v ⬝ᵥ (Fhat θ *ᵥ v)) - Real.log (v ⬝ᵥ (Fhat 0 *ᵥ v))| ≤
          Real.sqrt (d : ℝ) * Λ := by
        rw [← hslope]
        calc |deriv (fun s : ℝ => Real.log (v ⬝ᵥ (Fhat (s • θ) *ᵥ v))) c|
            ≤ Λ * Real.sqrt (∑ i : Fin d, θ i ^ 2) := hder c hc
          _ ≤ Λ * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_left hnorm hΛ
          _ = Real.sqrt (d : ℝ) * Λ := mul_comm _ _
      have hposθ : 0 < v ⬝ᵥ (Fhat θ *ᵥ v) := by
        simpa using (hpd θ hθ).dotProduct_mulVec_pos hv
      have hpos0 : 0 < v ⬝ᵥ (Fhat 0 *ᵥ v) := by
        simpa using (hpd 0 h0_mem).dotProduct_mulVec_pos hv
      have hle := abs_le.mp habs
      constructor
      · have h1 := Real.exp_le_exp.mpr (by linarith [hle.2] :
          Real.log (v ⬝ᵥ (Fhat θ *ᵥ v)) ≤ Real.sqrt (d : ℝ) * Λ + Real.log (v ⬝ᵥ (Fhat 0 *ᵥ v)))
        rwa [Real.exp_log hposθ, Real.exp_add, Real.exp_log hpos0] at h1
      · have h2 := Real.exp_le_exp.mpr (by linarith [hle.1] :
          Real.log (v ⬝ᵥ (Fhat 0 *ᵥ v)) ≤ Real.sqrt (d : ℝ) * Λ + Real.log (v ⬝ᵥ (Fhat θ *ᵥ v)))
        rwa [Real.exp_log hpos0, Real.exp_add, Real.exp_log hposθ] at h2
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · show (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat 0 - Fhat θ)ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        (hpd 0 h0_mem).1.eq, (hpd θ hθ).1.eq]
    · intro v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      simpa using sub_nonneg.mpr (hbound_v v).1
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · show (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat θ - Fhat 0)ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        (hpd 0 h0_mem).1.eq, (hpd θ hθ).1.eq]
    · intro v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      simpa using sub_nonneg.mpr (hbound_v v).2

open Classical in
/-- **Full Continuous Lemma B.1 (Appendix B.1, pp. 12–13, c007)**:
For a smooth SPD Fisher field `F̂(θ)` on `Θ = [-1, 1]^d` with `‖∇_θ log F̂(θ)‖ ≤ Λ`, and any
`ε > 0`, there exists a finite set of centers `C ⊆ paramCube d` such that:
1. Every `θ ∈ paramCube d` has a center `c ∈ C` with uniform Fisher-metric quadratic distance
   `(θ - c) ⬝ᵥ (F̂(θ') *ᵥ (θ - c)) ≤ ε²` for ALL `θ' ∈ paramCube d`;
2. Its cardinality satisfies the continuous Lebesgue-integral volumetric covering bound
   `|C| ≤ (1 + 2 d)^d · exp(d √d Λ) · (1 / 2^d) ∫_{[-1,1]^d} √det(I_d + ε⁻² F̂(θ)) dθ`,
   which at `ε = √(2π log n / (γ n))` (when `κ = γ n / (2π log n) > 1`) equals
   `(1 + 2 d)^d · exp(d √d Λ) · (γ n / (2π log n))^{d_{γ,n} / 2}`. -/
theorem lemmaB1_continuous_fisher_covering {d : ℕ}
    (Fhat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε)
    (hpd : ∀ θ ∈ paramCube d, (Fhat θ).PosDef)
    (hcomp : ∀ θ ∈ paramCube d,
      (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat 0 - Fhat θ).PosSemidef ∧
      (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat θ - Fhat 0).PosSemidef)
    (hint : MeasureTheory.IntegrableOn (fun θ => Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det))
      (paramCube d) MeasureTheory.volume) :
    ∃ C : Finset (Fin d → ℝ),
      (∀ c ∈ C, c ∈ paramCube d) ∧
      (∀ θ ∈ paramCube d, ∃ c ∈ C, ∀ θ' ∈ paramCube d,
        (θ - c) ⬝ᵥ (Fhat θ' *ᵥ (θ - c)) ≤ ε ^ 2) ∧
      (C.card : ℝ) ≤
        (1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
          avgSqrtDetIntegral ((ε ^ 2)⁻¹) Fhat := by
  have h0_mem : (0 : Fin d → ℝ) ∈ paramCube d := ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  have hcube_eq : closedBox (0 : Fin d → ℝ) 2 = paramCube d := by
    ext θ; simp [closedBox, paramCube, Set.mem_Icc]
  set E : ℝ := Real.exp (Real.sqrt (d : ℝ) * Λ)
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hM_psd : (E • Fhat 0).PosSemidef := posSemidef_smul_real (hpd 0 h0_mem).posSemidef (by positivity)
  obtain ⟨C, hC_sub, hC_cov, _, hC_card⟩ :=
    ellipsoid_box_cover_of_posSemidef (0 : Fin d → ℝ) (L := 2) (by norm_num) hε hM_psd
  rw [hcube_eq] at hC_sub hC_cov
  have hpt_det : ∀ θ ∈ paramCube d,
      Real.sqrt ((1 + (ε ^ 2)⁻¹ • (E • Fhat 0)).det) ≤
        Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
          Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det) := by
    intro θ hθ
    have hA_pd : (1 + (ε ^ 2)⁻¹ • (E • Fhat 0)).PosDef :=
      posSemidef_one_add_smul_posDef hM_psd (by positivity)
    have hB_pd : (E ^ 2 • (1 + (ε ^ 2)⁻¹ • Fhat θ)).PosDef := by
      have h1 := posSemidef_one_add_smul_posDef (hpd θ hθ).posSemidef (κ := (ε ^ 2)⁻¹) (by positivity)
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · show (E ^ 2 • (1 + (ε ^ 2)⁻¹ • Fhat θ))ᴴ = _
        rw [Matrix.conjTranspose_smul, star_trivial, h1.1.eq]
      · intro x hx
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_pos (by positivity) (h1.dotProduct_mulVec_pos hx)
    have hdiff : (E ^ 2 • (1 + (ε ^ 2)⁻¹ • Fhat θ) - (1 + (ε ^ 2)⁻¹ • (E • Fhat 0))).PosSemidef := by
      have heq : E ^ 2 • (1 + (ε ^ 2)⁻¹ • Fhat θ) - (1 + (ε ^ 2)⁻¹ • (E • Fhat 0)) =
          (E ^ 2 - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) +
            ((ε ^ 2)⁻¹ * E) • (E • Fhat θ - Fhat 0) := by
        ext i j; simp [smul_add, sub_eq_add_neg]; ring
      rw [heq]
      have h1_psd : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
      exact posSemidef_add_real
        (posSemidef_smul_real h1_psd (by nlinarith))
        (posSemidef_smul_real (hcomp θ hθ).2 (by positivity))
    have hdet_le := det_le_det_of_posDef_le hA_pd hB_pd hdiff
    rw [Matrix.det_smul, Fintype.card_fin] at hdet_le
    have hsqrt := Real.sqrt_le_sqrt hdet_le
    rw [Real.sqrt_mul (by positivity : 0 ≤ (E ^ 2) ^ d)] at hsqrt
    have hEpow : Real.sqrt ((E ^ 2) ^ d) = Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) := by
      rw [← pow_mul, mul_comm 2 d, pow_mul, Real.sqrt_sq (by positivity : 0 ≤ E ^ d)]
      dsimp [E]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rwa [hEpow] at hsqrt
  have hcard_pt : ∀ θ ∈ paramCube d,
      (C.card : ℝ) ≤
        (1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
          Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det) := by
    intro θ hθ
    have h2 : (1 + (d : ℝ) * 2) ^ d = (1 + 2 * (d : ℝ)) ^ d := by ring_nf
    rw [h2] at hC_card
    calc (C.card : ℝ)
        ≤ (1 + 2 * (d : ℝ)) ^ d * Real.sqrt ((1 + (ε ^ 2)⁻¹ • (E • Fhat 0)).det) := hC_card
      _ ≤ (1 + 2 * (d : ℝ)) ^ d *
            (Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
              Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det)) :=
            mul_le_mul_of_nonneg_left (hpt_det θ hθ) (by positivity)
      _ = (1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
            Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det) := by ring
  have hint_const : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ => (C.card : ℝ))
      (paramCube d) MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (hs := volume_paramCube_ne_top d)
  have hint_rhs : MeasureTheory.IntegrableOn
      (fun θ => (1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
        Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det))
      (paramCube d) MeasureTheory.volume :=
    hint.const_mul _
  have hint_le := MeasureTheory.setIntegral_mono_on hint_const hint_rhs
    (measurableSet_paramCube d) hcard_pt
  rw [MeasureTheory.setIntegral_const, MeasureTheory.integral_const_mul,
    MeasureTheory.measureReal_def, volume_paramCube d, smul_eq_mul] at hint_le
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdiv := div_le_div_of_nonneg_right hint_le (le_of_lt h2d_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt h2d_pos)] at hdiv
  refine ⟨C, hC_sub, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨c, hcC, hdist⟩ := hC_cov θ hθ
    refine ⟨c, hcC, fun θ' hθ' => ?_⟩
    have hle : (θ - c) ⬝ᵥ (Fhat θ' *ᵥ (θ - c)) ≤ (θ - c) ⬝ᵥ ((E • Fhat 0) *ᵥ (θ - c)) := by
      have hnn := (hcomp θ' hθ').1.dotProduct_mulVec_nonneg (θ - c)
      rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
      simpa using sub_nonneg.mp hnn
    exact hle.trans hdist
  · unfold avgSqrtDetIntegral
    calc (C.card : ℝ)
        ≤ (1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
            (∫ θ in paramCube d, Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det)) / (2 : ℝ) ^ d := hdiv
      _ = (1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
            ((1 / (2 : ℝ) ^ d) *
              ∫ θ in paramCube d, Real.sqrt ((1 + (ε ^ 2)⁻¹ • Fhat θ).det)) := by ring

/-! ============================================================================================
    SECTION 3C: Full End-to-End Theorem 3.2, Asymptotic `Filter.Tendsto` (c006, c010),
    Remark 3.3 Parameter-Varying Rank Limit (c011), and Appendix B.4 Non-Monotonicity (c012)
    ============================================================================================ -/

/-- **Appendix B.1 Eq. (11) Radius-Scaling Inequality (c006)**:
For all `n ≥ 2`, `γ ∈ (0, 1]`, and `α ∈ (0, 1]`,
`√(2 π log(n^{1/α}) / (γ n^{1/α})) ≤ (2 π log n / (γ n))^{1 / (2 α)}`. -/
theorem theorem32_radius_scaling_eq11 {n : ℕ} (hn : 2 ≤ n) {γ α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.sqrt (2 * Real.pi * Real.log ((n : ℝ) ^ (1 / α)) / (γ * (n : ℝ) ^ (1 / α))) ≤
      (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) ^ (1 / (2 * α)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  set c : ℝ := 2 * Real.pi * Real.log (n : ℝ) / γ
  have hc_ge_e : Real.exp 1 ≤ c := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hl2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have he1 : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
    have hnum : 4.15 < 2 * Real.pi * Real.log (n : ℝ) := by nlinarith
    have hdiv : 2 * Real.pi * Real.log (n : ℝ) ≤ c := by
      dsimp [c]; rw [le_div_iff₀ hγ0]; nlinarith
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc_ge_e
  have hlogc_ge1 : 1 ≤ Real.log c := by
    have := Real.log_le_log (Real.exp_pos 1) hc_ge_e
    simpa using this
  set t : ℝ := 1 / α
  have ht1 : 1 ≤ t := (one_le_div hα0).mpr hα1
  have ht0 : 0 < t := by linarith
  have hpow_ge : t ≤ c ^ (t - 1) := by
    let g : ℝ → ℝ := fun u => (u - 1) * Real.log c - Real.log u
    have hg_mono : MonotoneOn g (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact ((continuous_id.sub continuous_const).mul continuous_const).continuousOn.sub
          (ContinuousOn.log continuousOn_id fun u hu => ne_of_gt (by linarith [Set.mem_Ici.mp hu]))
      · intro u hu
        rw [interior_Ici] at hu
        have hu1 : 1 < u := Set.mem_Ioi.mp hu
        have hd : HasDerivAt g (Real.log c - u⁻¹) u := by
          have h1 : HasDerivAt (fun s : ℝ => (s - 1) * Real.log c) (Real.log c) u := by
            simpa using ((hasDerivAt_id' u).sub_const (1 : ℝ)).mul_const (Real.log c)
          exact h1.sub (Real.hasDerivAt_log (ne_of_gt (by linarith : 0 < u)))
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu1 : 1 < u := Set.mem_Ioi.mp hu
        have hu_pos : 0 < u := by linarith
        have hd : HasDerivAt g (Real.log c - u⁻¹) u := by
          have h1 : HasDerivAt (fun s : ℝ => (s - 1) * Real.log c) (Real.log c) u := by
            simpa using ((hasDerivAt_id' u).sub_const (1 : ℝ)).mul_const (Real.log c)
          exact h1.sub (Real.hasDerivAt_log (ne_of_gt hu_pos))
        rw [hd.deriv]
        have hinv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hu1)
        linarith
    have hg0 : g 1 = 0 := by simp [g]
    have hgt : 0 ≤ g t := by
      have := hg_mono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht1 ht1
      linarith
    have hlog_le : Real.log t ≤ (t - 1) * Real.log c := by dsimp [g] at hgt; linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log ht0, mul_comm, ← Real.rpow_def_of_pos hc_pos] at hexp
    exact hexp
  have hsq_le :
      2 * Real.pi * Real.log ((n : ℝ) ^ t) / (γ * (n : ℝ) ^ t) ≤
        (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) ^ t := by
    rw [Real.log_rpow hn0]
    have hlhs : 2 * Real.pi * (t * Real.log (n : ℝ)) / (γ * (n : ℝ) ^ t) =
        (c * t) / (n : ℝ) ^ t := by
      dsimp [c]; field_simp [ne_of_gt hγ0, ne_of_gt (Real.rpow_pos_of_pos hn0 t)]
    have hrhs : (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) ^ t =
        (c / (n : ℝ)) ^ t := by
      congr 1; dsimp [c]; field_simp [ne_of_gt hγ0, ne_of_gt hn0]
    rw [hlhs, hrhs, Real.div_rpow (le_of_lt hc_pos) (le_of_lt hn0)]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos hn0 t))
    calc c * t ≤ c * c ^ (t - 1) := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hc_pos)
      _ = c ^ (1 : ℝ) * c ^ (t - 1) := by rw [Real.rpow_one]
      _ = c ^ (1 + (t - 1)) := (Real.rpow_add hc_pos 1 (t - 1)).symm
      _ = c ^ t := by ring_nf
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  have hrhs_sqrt :
      Real.sqrt ((2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) ^ t) =
        (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) ^ (1 / (2 * α)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; dsimp [t]; ring
  rwa [hrhs_sqrt] at hsqrt

open Classical in
/-- **Full Unconditional Theorem 3.2 (pp. 5–6 Eqs. (3)–(5), App. B.1 Eq. (11), c006)**:
Combining continuous Lemma B.1 (`lemmaB1_continuous_fisher_covering`), first-principles Lemma B.2
(`lemmaB2_first_principles`, with Hoeffding proved from scratch), the Eq. (11) radius-scaling
inequality (`theorem32_radius_scaling_eq11`), and the exact exponent substitution
(`theorem32_exponent_and_decay`): under Fisher-metric `M₁`-Lipschitzness, `α`-Hölder bounded loss
in `[-B/2, B/2]`, and smooth SPD Fisher field `F̂` with `‖∇ log F̂‖ ≤ Λ`, for all `γ ∈ (0, 1]` and
`n ≥ 2` with `fisherKappa γ (n^{1/α}) > 1`:
`Pr(∃ θ ∈ [-1,1]^d, |R(θ) - R_n(θ)| ≥ 4 M √(2π log n / (γ n)))`
`≤ 2 (1 + 2 d)^d exp(d √d Λ) · (γ n^{1/α} / (2π log(n^{1/α})))^{d_{γ, n^{1/α}} / 2} · exp(-16 M² π log n / (B² γ))`. -/
theorem theorem32_full_generalization_bound {d : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (pData : FinDist (X × Y))
    (condLaw : (Fin d → ℝ) → X → FinDist Y)
    (loss : FinDist Y → X × Y → ℝ)
    (Fhat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {M₁ M₂ α B γ Λ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hΛ : 0 ≤ Λ)
    (hMpos : 0 < M₁ ^ α * M₂)
    (hpd : ∀ θ ∈ paramCube d, (Fhat θ).PosDef)
    (hcomp : ∀ θ ∈ paramCube d,
      (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat 0 - Fhat θ).PosSemidef ∧
      (Real.exp (Real.sqrt (d : ℝ) * Λ) • Fhat θ - Fhat 0).PosSemidef)
    (hFisherLip : ∀ θ₁ θ₂ x, θ₁ ∈ paramCube d → θ₂ ∈ paramCube d →
      ∀ r : ℝ, 0 ≤ r →
        (∀ θ' ∈ paramCube d, (θ₁ - θ₂) ⬝ᵥ (Fhat θ' *ᵥ (θ₁ - θ₂)) ≤ r ^ 2) →
        tvDist (condLaw θ₁ x) (condLaw θ₂ x) ≤ M₁ * r)
    (hHolder : ∀ q₁ q₂ z, |loss q₁ z - loss q₂ z| ≤ M₂ * (tvDist q₁ q₂) ^ α)
    (hLossBound : ∀ θ z, -(B / 2) ≤ loss (condLaw θ z.1) z ∧ loss (condLaw θ z.1) z ≤ B / 2)
    {n : ℕ} (hn : 2 ≤ n)
    (hκ_gt1 : 1 < fisherKappa γ ((n : ℝ) ^ (1 / α)))
    (hint : MeasureTheory.IntegrableOn
      (fun θ => Real.sqrt ((1 + fisherKappa γ ((n : ℝ) ^ (1 / α)) • Fhat θ).det))
      (paramCube d) MeasureTheory.volume) :
    let M := M₁ ^ α * M₂
    let ε := 4 * M * Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)))
    let R : (Fin d → ℝ) → ℝ := fun θ => pData.expect (fun z => loss (condLaw θ z.1) z)
    let Rn : (Fin d → ℝ) → (Fin n → X × Y) → ℝ :=
      fun θ ω => (1 / (n : ℝ)) * ∑ i : Fin n, loss (condLaw θ (ω i).1) (ω i)
    eventProb (iidDist pData n)
        (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|) ≤
      2 * ((1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ)) *
        (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^
          (effectiveDimIntegral γ ((n : ℝ) ^ (1 / α)) Fhat / 2) *
        Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) := by
  intro M ε R Rn
  set nα : ℝ := (n : ℝ) ^ (1 / α)
  set κ : ℝ := fisherKappa γ nα
  have hκ_pos : 0 < κ := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have : 0 < 2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)) := by
      have := Real.pi_pos; positivity
    exact mul_pos (mul_pos (by norm_num) hMpos) (Real.sqrt_pos.mpr this)
  set rCov : ℝ := Real.sqrt (κ⁻¹)
  have hrCov_pos : 0 < rCov := Real.sqrt_pos.mpr (inv_pos.mpr hκ_pos)
  have hrCov_sq : (rCov ^ 2)⁻¹ = κ := by
    dsimp [rCov]
    rw [Real.sq_sqrt (le_of_lt (inv_pos.mpr hκ_pos)), inv_inv]
  have hint' : MeasureTheory.IntegrableOn
      (fun θ => Real.sqrt ((1 + (rCov ^ 2)⁻¹ • Fhat θ).det))
      (paramCube d) MeasureTheory.volume := by rwa [hrCov_sq]
  obtain ⟨C, hC_sub, hC_cov, hC_card⟩ :=
    lemmaB1_continuous_fisher_covering Fhat hΛ hrCov_pos hpd hcomp hint'
  rw [hrCov_sq] at hC_card
  have havg_pos : 0 < avgSqrtDetIntegral κ Fhat := by
    have h1 : (1 : ℝ) ≤ avgSqrtDetIntegral κ Fhat := by
      have hint1 : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ))
          (paramCube d) MeasureTheory.volume :=
        MeasureTheory.integrableOn_const (hs := volume_paramCube_ne_top d)
      have hle := MeasureTheory.setIntegral_mono_on hint1 hint (measurableSet_paramCube d)
        (fun θ hθ => by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (one_le_det_one_add_smul (hpd θ hθ).posSemidef (le_of_lt hκ_pos)))
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, volume_paramCube d,
        smul_eq_mul, mul_one] at hle
      unfold avgSqrtDetIntegral
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      calc (1 : ℝ) = (1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ d := by field_simp [ne_of_gt h2d]
        _ ≤ (1 / (2 : ℝ) ^ d) * ∫ θ in paramCube d, Real.sqrt ((1 + κ • Fhat θ).det) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hκ_eq_rpow : κ ^ (effectiveDimIntegral γ nα Fhat / 2) = avgSqrtDetIntegral κ Fhat :=
    rpow_effectiveDim_half_eq hκ_gt1 havg_pos
  have hM_ne : M ≠ 0 := ne_of_gt hMpos
  have hrCov_le : rCov ≤ (ε / (4 * M)) ^ (1 / α) := by
    have h1 : ε / (4 * M) = Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) := by
      dsimp [ε]; field_simp [hM_ne]
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by
      have := Real.pi_pos; positivity)]
    have hexp : (1 / 2 : ℝ) * (1 / α) = 1 / (2 * α) := by ring
    rw [hexp]
    have hκ_inv : κ⁻¹ = 2 * Real.pi * Real.log nα / (γ * nα) := by
      dsimp [κ, fisherKappa]; rw [inv_div]
    dsimp [rCov]
    rw [hκ_inv]
    exact theorem32_radius_scaling_eq11 hn hγ0 hγ1 hα0 hα1
  let distF : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun θ₁ θ₂ =>
    if θ₁ ∈ paramCube d ∧ θ₂ ∈ paramCube d then
      if ∀ θ' ∈ paramCube d, (θ₁ - θ₂) ⬝ᵥ (Fhat θ' *ᵥ (θ₁ - θ₂)) ≤ rCov ^ 2 then rCov
      else (1 / M₁) + 1
    else 0
  have hR_step :
      eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|) ≤
        2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
    -- Direct application of `hoeffding_iid_two_sided` + Hölder triangle inequality on `C`
    let gap : (Fin d → ℝ) → (Fin n → X × Y) → ℝ := fun θ ω => R θ - Rn θ ω
    have hsub :
        (Finset.univ.filter fun ω : Fin n → X × Y => ∃ θ ∈ paramCube d, ε ≤ |gap θ ω|) ⊆
        C.biUnion (fun c => Finset.univ.filter fun ω : Fin n → X × Y => ε / 2 ≤ |gap c ω|) := by
      intro ω hω
      obtain ⟨θ, hθ_cube, hθ⟩ := (Finset.mem_filter.mp hω).2
      obtain ⟨c, hcC, hFdist⟩ := hC_cov θ hθ_cube
      refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hpt : ∀ z : X × Y,
          |loss (condLaw θ z.1) z - loss (condLaw c z.1) z| ≤ ε / 4 := fun z => by
        have htv : tvDist (condLaw θ z.1) (condLaw c z.1) ≤ M₁ * rCov :=
          hFisherLip θ c z.1 hθ_cube (hC_sub c hcC) rCov (le_of_lt hrCov_pos) hFdist
        have hrα : rCov ^ α ≤ ε / (4 * M) := by
          calc rCov ^ α
              ≤ ((ε / (4 * M)) ^ (1 / α)) ^ α :=
                  Real.rpow_le_rpow (le_of_lt hrCov_pos) hrCov_le (le_of_lt hα0)
            _ = (ε / (4 * M)) ^ ((1 / α) * α) :=
                  (Real.rpow_mul (by positivity : 0 ≤ ε / (4 * M)) _ _).symm
            _ = ε / (4 * M) := by rw [one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one]
        calc |loss (condLaw θ z.1) z - loss (condLaw c z.1) z|
            ≤ M₂ * (tvDist (condLaw θ z.1) (condLaw c z.1)) ^ α := hHolder _ _ z
          _ ≤ M₂ * (M₁ * rCov) ^ α :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (tvDist_nonneg _ _) htv (le_of_lt hα0)) hM₂
          _ = M * rCov ^ α := by
              rw [Real.mul_rpow hM₁ (le_of_lt hrCov_pos)]; dsimp [M]; ring
          _ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hrα (le_of_lt hMpos)
          _ = ε / 4 := by field_simp [hM_ne]
      have hRdiff : |R θ - R c| ≤ ε / 4 := by
        dsimp [R]; unfold expect
        rw [← Finset.sum_sub_distrib]
        calc |∑ z : X × Y, (pData.prob z * loss (condLaw θ z.1) z -
                pData.prob z * loss (condLaw c z.1) z)|
            ≤ ∑ z : X × Y, |pData.prob z * loss (condLaw θ z.1) z -
                pData.prob z * loss (condLaw c z.1) z| := Finset.abs_sum_le_sum_abs ..
          _ = ∑ z : X × Y, pData.prob z * |loss (condLaw θ z.1) z - loss (condLaw c z.1) z| :=
                Finset.sum_congr rfl fun z _ => by
                  rw [← mul_sub, abs_mul, abs_of_nonneg (pData.nonneg z)]
          _ ≤ ∑ z : X × Y, pData.prob z * (ε / 4) :=
                Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (pData.nonneg z)
          _ = ε / 4 := by rw [← Finset.sum_mul, pData.sum_one, one_mul]
      have hRndiff : |Rn θ ω - Rn c ω| ≤ ε / 4 := by
        dsimp [Rn]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
        calc (1 / (n : ℝ)) * |∑ i : Fin n, (loss (condLaw θ (ω i).1) (ω i) -
                loss (condLaw c (ω i).1) (ω i))|
            ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |loss (condLaw θ (ω i).1) (ω i) -
                loss (condLaw c (ω i).1) (ω i)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
          _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (ε / 4) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt (ω i)) (by positivity)
          _ = ε / 4 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [ne_of_gt hn0]
      have hgap_diff : |gap θ ω - gap c ω| ≤ ε / 2 := by
        have hsplit : gap θ ω - gap c ω = (R θ - R c) - (Rn θ ω - Rn c ω) := by dsimp [gap]; ring
        have htri : |gap θ ω - gap c ω| ≤ |R θ - R c| + |Rn θ ω - Rn c ω| := by
          rw [hsplit]; exact abs_sub _ _
        linarith
      have htri2 : |gap θ ω| ≤ |gap θ ω - gap c ω| + |gap c ω| := by
        simpa [sub_add_cancel] using abs_add_le (gap θ ω - gap c ω) (gap c ω)
      linarith
    have hmono :
        eventProb (iidDist pData n)
            (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |gap θ ω|) ≤
        eventProb (iidDist pData n)
            (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidDist pData n).nonneg ω
    have hunion :
        eventProb (iidDist pData n)
            (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
          ∑ c ∈ C, eventProb (iidDist pData n)
            (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
      eventProb_biUnion_le (iidDist pData n) C (fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|)
    have htail : ∀ c ∈ C,
        eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
          2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := fun c _ =>
      hoeffding_iid_two_sided pData (fun z => loss (condLaw c z.1) z) hB (hLossBound c) (by omega) hε_pos
    calc eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|)
        ≤ eventProb (iidDist pData n)
            (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) := hmono
      _ ≤ ∑ c ∈ C, eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
            hunion
      _ ≤ ∑ _c ∈ C, (2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2)))) := Finset.sum_le_sum htail
      _ = 2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hexp_eq : (n : ℝ) * ε ^ 2 / (2 * B ^ 2) =
      16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ) := by
    have h := (theorem32_exponent_and_decay hn hγ0 hB
      (dEff := 0) (M := M) (by simp only [zero_mul]; have := Real.pi_pos; positivity)).1
    convert h using 1; ring
  rw [hexp_eq] at hR_step
  rw [hκ_eq_rpow]
  calc eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|)
      ≤ 2 * (C.card : ℝ) *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) := hR_step
    _ ≤ 2 * ((1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ) *
          avgSqrtDetIntegral κ Fhat) *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC_card (by norm_num))
            (le_of_lt (Real.exp_pos _))
    _ = 2 * ((1 + 2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * Real.sqrt (d : ℝ) * Λ)) *
          avgSqrtDetIntegral κ Fhat *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) := by ring

/-- `log x / x → 0` as `x → ∞` (helper for Theorem 3.2 & Remark 3.3 asymptotics). -/
private lemma tendsto_log_div_self_atTop :
    Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  refine hlo.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  simp [Real.rpow_one]

/-- Scale factor `fisherKappa γ n = γ n / (2 π log n) → +∞` as `n → ∞` for any `γ > 0`. -/
theorem fisherKappa_tendsto_atTop {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun n : ℕ => fisherKappa γ (n : ℝ)) Filter.atTop Filter.atTop := by
  have hreal : Filter.Tendsto (fun x : ℝ => fisherKappa γ x) Filter.atTop Filter.atTop := by
    have hinv : Filter.Tendsto (fun x : ℝ => (2 * Real.pi / γ) * (Real.log x / x))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_log_div_self_atTop.const_mul (2 * Real.pi / γ)
    have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < (2 * Real.pi / γ) * (Real.log x / x) := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have := Real.pi_pos
      have := Real.log_pos hx
      positivity
    have hnhds : Filter.Tendsto (fun x : ℝ => (2 * Real.pi / γ) * (Real.log x / x))
        Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos
    have hrec := Filter.Tendsto.inv_tendsto_nhdsGT_zero hnhds
    refine hrec.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [Pi.inv_apply]
    unfold fisherKappa
    have := Real.pi_pos
    have := Real.log_pos hx
    field_simp [ne_of_gt hγ]
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- **Section 3.3 (c010)**: For every fixed `M ≥ 0, γ > 0`, the Theorem 3.2 error threshold
`4 M √(2 π log n / (γ n)) → 0` as `n → ∞`. -/
theorem theorem32_threshold_tendsto_zero {M γ : ℝ} (_hγ : 0 < γ) :
    Filter.Tendsto
      (fun n : ℕ => 4 * M * Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => (2 * Real.pi / γ) * (Real.log x / x))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_log_div_self_atTop.const_mul (2 * Real.pi / γ)
  have h2 : Filter.Tendsto (fun n : ℕ => 2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    refine (h1.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    dsimp only [Function.comp_apply]
    ring
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  simpa using h3.const_mul (4 * M)

/-- **Section 3.3 fn. 11 (c010)**: Finite-scale effective dimension satisfies
`d_{γ,n} ≤ d + 2 log(avgSqrtDetIntegral 1 F̂) / log(κ)` whenever `κ > 1`. -/
theorem effectiveDimIntegral_le_d_add_const_div_log {d : ℕ}
    (Fhat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {γ x : ℝ} (hκ : 1 < fisherKappa γ x)
    (hpsd : ∀ θ ∈ paramCube d, (Fhat θ).PosSemidef)
    (hint1 : MeasureTheory.IntegrableOn (fun θ => Real.sqrt ((1 + (1 : ℝ) • Fhat θ).det))
      (paramCube d) MeasureTheory.volume)
    (hintκ : MeasureTheory.IntegrableOn (fun θ => Real.sqrt ((1 + fisherKappa γ x • Fhat θ).det))
      (paramCube d) MeasureTheory.volume) :
    effectiveDimIntegral γ x Fhat ≤
      (d : ℝ) + 2 * Real.log (avgSqrtDetIntegral 1 Fhat) / Real.log (fisherKappa γ x) := by
  set κ := fisherKappa γ x
  have hκ0 : 0 < κ := by linarith
  have hlogκ : 0 < Real.log κ := Real.log_pos hκ
  have hpt : ∀ θ ∈ paramCube d,
      Real.sqrt ((1 + κ • Fhat θ).det) ≤ κ ^ ((d : ℝ) / 2) * Real.sqrt ((1 + (1 : ℝ) • Fhat θ).det) := by
    intro θ hθ
    have hA_pd := posSemidef_one_add_smul_posDef (hpsd θ hθ) (le_of_lt hκ0)
    have hB_pd : (κ • (1 + (1 : ℝ) • Fhat θ)).PosDef := by
      have h1 := posSemidef_one_add_smul_posDef (hpsd θ hθ) (κ := (1 : ℝ)) (by norm_num)
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · show (κ • (1 + (1 : ℝ) • Fhat θ))ᴴ = _
        rw [Matrix.conjTranspose_smul, star_trivial, h1.1.eq]
      · intro v hv
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_pos hκ0 (h1.dotProduct_mulVec_pos hv)
    have hdiff : (κ • (1 + (1 : ℝ) • Fhat θ) - (1 + κ • Fhat θ)).PosSemidef := by
      have heq : κ • (1 + (1 : ℝ) • Fhat θ) - (1 + κ • Fhat θ) =
          (κ - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j; simp [smul_add]; ring
      rw [heq]
      exact posSemidef_smul_real Matrix.PosSemidef.one (by linarith)
    have hdet := det_le_det_of_posDef_le hA_pd hB_pd hdiff
    rw [Matrix.det_smul, Fintype.card_fin] at hdet
    have hsqrt := Real.sqrt_le_sqrt hdet
    rw [Real.sqrt_mul (by positivity)] at hsqrt
    have hpow : Real.sqrt (κ ^ d) = κ ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hκ0)]
      congr 1; ring
    rwa [hpow] at hsqrt
  have hint_le := MeasureTheory.setIntegral_mono_on hintκ (hint1.const_mul _)
    (measurableSet_paramCube d) hpt
  rw [MeasureTheory.integral_const_mul] at hint_le
  have havg_le : avgSqrtDetIntegral κ Fhat ≤ κ ^ ((d : ℝ) / 2) * avgSqrtDetIntegral 1 Fhat := by
    unfold avgSqrtDetIntegral
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ d)
    linarith
  have havgκ_pos : 0 < avgSqrtDetIntegral κ Fhat := by
    have hintc : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ))
        (paramCube d) MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (hs := volume_paramCube_ne_top d)
    have h1 := MeasureTheory.setIntegral_mono_on hintc hintκ (measurableSet_paramCube d)
      (fun θ hθ => by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (one_le_det_one_add_smul (hpsd θ hθ) (le_of_lt hκ0)))
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, volume_paramCube d,
      smul_eq_mul, mul_one] at h1
    unfold avgSqrtDetIntegral
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have : 0 < (1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ d := by field_simp [ne_of_gt h2d]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 : ℝ) ^ d)]
  have havg1_pos : 0 < avgSqrtDetIntegral 1 Fhat := by
    have hpos_prod : 0 < κ ^ ((d : ℝ) / 2) * avgSqrtDetIntegral 1 Fhat := lt_of_lt_of_le havgκ_pos havg_le
    exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hκ0 _)).mp hpos_prod
  have hlog_le : Real.log (avgSqrtDetIntegral κ Fhat) ≤
      ((d : ℝ) / 2) * Real.log κ + Real.log (avgSqrtDetIntegral 1 Fhat) := by
    have h := Real.log_le_log havgκ_pos havg_le
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hκ0 _)) (ne_of_gt havg1_pos),
      Real.log_rpow hκ0] at h
    exact h
  unfold effectiveDimIntegral effectiveDim
  rw [div_le_iff₀ hlogκ]
  have hrhs : ((d : ℝ) + 2 * Real.log (avgSqrtDetIntegral 1 Fhat) / Real.log κ) * Real.log κ =
      (d : ℝ) * Real.log κ + 2 * Real.log (avgSqrtDetIntegral 1 Fhat) := by
    field_simp [ne_of_gt hlogκ]
  rw [hrhs]
  linarith

/-- **Section 3.3 fn. 11 & Theorem 3.2 (c010)**: Full `Filter.Tendsto` vanishing of the Theorem 3.2
(and Theorem B.5) generalization tail bound whenever `γ < 32 π α M² / (d B²)` and
`dEff n ≤ d + τ / log(κ(γ, n^{1/α}))` eventually. -/
theorem theorem32_rhs_tendsto_zero {d : ℕ} (hd : 1 ≤ d)
    {C M B α γ τ : ℝ} (hC : 0 ≤ C) (_hM : 0 < M) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 < γ) (_hτ : 0 ≤ τ)
    (hγ_small : γ < 32 * Real.pi * α * M ^ 2 / ((d : ℝ) * B ^ 2))
    (dEff : ℕ → ℝ)
    (hdEff_ub : ∀ᶠ n : ℕ in Filter.atTop,
      dEff n ≤ (d : ℝ) + τ / Real.log (fisherKappa γ ((n : ℝ) ^ (1 / α)))) :
    Filter.Tendsto
      (fun n : ℕ =>
        C * (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ (dEff n / 2) *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))))
      Filter.atTop (nhds 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set β : ℝ := 16 * M ^ 2 * Real.pi / (B ^ 2 * γ) - (d : ℝ) / (2 * α)
  have hβ_pos : 0 < β := by
    dsimp [β]
    have hmul := (lt_div_iff₀ (by positivity : 0 < (d : ℝ) * B ^ 2)).mp hγ_small
    have h1 : (d : ℝ) / (2 * α) < 16 * M ^ 2 * Real.pi / (B ^ 2 * γ) := by
      rw [div_lt_div_iff₀ (by positivity : 0 < 2 * α) (by positivity : 0 < B ^ 2 * γ)]
      linarith
    linarith
  have hnα_top : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / α)).comp tendsto_natCast_atTop_atTop
  have hκ_top : Filter.Tendsto (fun n : ℕ => fisherKappa γ ((n : ℝ) ^ (1 / α)))
      Filter.atTop Filter.atTop := by
    have hreal : Filter.Tendsto (fun x : ℝ => fisherKappa γ x) Filter.atTop Filter.atTop := by
      have hinv : Filter.Tendsto (fun x : ℝ => (2 * Real.pi / γ) * (Real.log x / x))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_log_div_self_atTop.const_mul (2 * Real.pi / γ)
      have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < (2 * Real.pi / γ) * (Real.log x / x) := by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        have := Real.pi_pos; have := Real.log_pos hx; positivity
      have hrec := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos)
      refine hrec.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      simp only [Pi.inv_apply]
      unfold fisherKappa
      have := Real.pi_pos; have := Real.log_pos hx
      field_simp [ne_of_gt hγ0]
    exact hreal.comp hnα_top
  set A : ℝ := C * Real.exp (τ / 2) * (γ / (2 * Real.pi * Real.log 2)) ^ ((d : ℝ) / 2)
  have hhi : Filter.Tendsto (fun n : ℕ => A * (n : ℝ) ^ (-β)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [hκ_top.eventually_gt_atTop 1] with n hκ
    have hκ0 : 0 < fisherKappa γ ((n : ℝ) ^ (1 / α)) := by linarith
    exact mul_nonneg (mul_nonneg hC (le_of_lt (Real.rpow_pos_of_pos hκ0 _)))
      (le_of_lt (Real.exp_pos _))
  · filter_upwards [Filter.eventually_ge_atTop 2, hκ_top.eventually_gt_atTop 1, hdEff_ub] with
        n hn hκ hdub
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hnα_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / α) := by
      have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 / α) :=
        le_trans (Real.rpow_le_rpow (by norm_num) hn2 (by norm_num))
          (Real.rpow_le_rpow_of_exponent_le (by linarith) ((one_le_div hα0).mpr hα1))
      simpa using h1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_nα : Real.log 2 ≤ Real.log ((n : ℝ) ^ (1 / α)) :=
      Real.log_le_log (by norm_num) hnα_ge2
    have hκ0 : 0 < fisherKappa γ ((n : ℝ) ^ (1 / α)) := by linarith
    have hlogκ_pos : 0 < Real.log (fisherKappa γ ((n : ℝ) ^ (1 / α))) := Real.log_pos hκ
    have hκ_le : fisherKappa γ ((n : ℝ) ^ (1 / α)) ≤
        (γ / (2 * Real.pi * Real.log 2)) * (n : ℝ) ^ (1 / α) := by
      unfold fisherKappa
      have hpi := Real.pi_pos
      have hden_le : 2 * Real.pi * Real.log 2 ≤ 2 * Real.pi * Real.log ((n : ℝ) ^ (1 / α)) :=
        mul_le_mul_of_nonneg_left hlog_nα (by positivity)
      calc γ * (n : ℝ) ^ (1 / α) / (2 * Real.pi * Real.log ((n : ℝ) ^ (1 / α)))
          ≤ γ * (n : ℝ) ^ (1 / α) / (2 * Real.pi * Real.log 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = (γ / (2 * Real.pi * Real.log 2)) * (n : ℝ) ^ (1 / α) := by ring
    have hrpow_step1 :
        (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ (dEff n / 2) ≤
          Real.exp (τ / 2) * (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ ((d : ℝ) / 2) := by
      calc (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ (dEff n / 2)
          ≤ (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^
              (((d : ℝ) + τ / Real.log (fisherKappa γ ((n : ℝ) ^ (1 / α)))) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt hκ) (by linarith)
        _ = (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ ((d : ℝ) / 2 +
              (τ / 2) / Real.log (fisherKappa γ ((n : ℝ) ^ (1 / α)))) := by
              congr 1; ring
        _ = (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ ((d : ℝ) / 2) *
              (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^
                ((τ / 2) / Real.log (fisherKappa γ ((n : ℝ) ^ (1 / α)))) :=
              Real.rpow_add hκ0 _ _
        _ = Real.exp (τ / 2) * (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ ((d : ℝ) / 2) := by
              have h2 : (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^
                  ((τ / 2) / Real.log (fisherKappa γ ((n : ℝ) ^ (1 / α)))) = Real.exp (τ / 2) := by
                rw [Real.rpow_def_of_pos hκ0, mul_div_cancel₀ _ (ne_of_gt hlogκ_pos)]
              rw [h2, mul_comm]
    have hrpow_step2 :
        (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ ((d : ℝ) / 2) ≤
          (γ / (2 * Real.pi * Real.log 2)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / (2 * α)) := by
      have hpi := Real.pi_pos
      calc (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ ((d : ℝ) / 2)
          ≤ ((γ / (2 * Real.pi * Real.log 2)) * (n : ℝ) ^ (1 / α)) ^ ((d : ℝ) / 2) :=
              Real.rpow_le_rpow (le_of_lt hκ0) hκ_le (by positivity)
        _ = (γ / (2 * Real.pi * Real.log 2)) ^ ((d : ℝ) / 2) *
              ((n : ℝ) ^ (1 / α)) ^ ((d : ℝ) / 2) :=
              Real.mul_rpow (by positivity) (by positivity)
        _ = (γ / (2 * Real.pi * Real.log 2)) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / (2 * α)) := by
              rw [← Real.rpow_mul (le_of_lt hn0)]; congr 2; ring
    have hexp_combine :
        (n : ℝ) ^ ((d : ℝ) / (2 * α)) *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) =
        (n : ℝ) ^ (-β) := by
      rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.exp_add]
      congr 1; dsimp [β]; ring
    calc C * (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ (dEff n / 2) *
            Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ)))
        ≤ C * (Real.exp (τ / 2) * ((γ / (2 * Real.pi * Real.log 2)) ^ ((d : ℝ) / 2) *
            (n : ℝ) ^ ((d : ℝ) / (2 * α)))) *
            Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) := by
            have h12 : (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^ (dEff n / 2) ≤
                Real.exp (τ / 2) * ((γ / (2 * Real.pi * Real.log 2)) ^ ((d : ℝ) / 2) *
                  (n : ℝ) ^ ((d : ℝ) / (2 * α))) :=
              hrpow_step1.trans (mul_le_mul_of_nonneg_left hrpow_step2 (le_of_lt (Real.exp_pos _)))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h12 hC) (le_of_lt (Real.exp_pos _))
      _ = A * ((n : ℝ) ^ ((d : ℝ) / (2 * α)) *
            Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ)))) := by
            dsimp [A]; ring
      _ = A * (n : ℝ) ^ (-β) := by rw [hexp_combine]

open Classical in
/-- **Remark 3.3 / Appendix B.3 (pp. 15–16, c011)**: Full `Filter.Tendsto` convergence
`d_{γ,n} → r_max` as `n → ∞` for general parameter-varying PSD Fisher fields `F̂(θ)` on `[-1,1]^d`:
- Upper bound from at most `r_max` nonzero eigenvalues (each `≤ Λ_max`),
- Lower bound from a measurable positive-volume subset `A ⊆ [-1, 1]^d` on which an
  `r_max × r_max` principal minor `det(F̂_S(θ)) ≥ c > 0` (using Sylvester's principal-submatrix
  determinant inequality `det_one_add_smul_submatrix_le`). -/
theorem remark33_effectiveDim_tendsto_rank_max {d rMax : ℕ}
    (Fhat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {γ ΛMax c : ℝ} (hγ : 0 < γ) (hΛ : 0 ≤ ΛMax) (hc : 0 < c)
    (hpsd : ∀ θ ∈ paramCube d, (Fhat θ).PosSemidef)
    (hrank_ub : ∀ θ (hθ : θ ∈ paramCube d),
      (Finset.univ.filter fun i : Fin d => (hpsd θ hθ).1.eigenvalues i ≠ 0).card ≤ rMax ∧
      ∀ i : Fin d, (hpsd θ hθ).1.eigenvalues i ≤ ΛMax)
    (A : Set (Fin d → ℝ)) (hA_sub : A ⊆ paramCube d) (hA_meas : MeasurableSet A)
    (hA_vol : 0 < (MeasureTheory.volume A).toReal)
    (S : Finset (Fin d)) (hS_card : S.card = rMax)
    (hminor : ∀ θ ∈ A, c ≤ ((Fhat θ).submatrix (Subtype.val : ↥S → Fin d) Subtype.val).det)
    (hint : ∀ κ : ℝ, 1 ≤ κ →
      MeasureTheory.IntegrableOn (fun θ => Real.sqrt ((1 + κ • Fhat θ).det))
        (paramCube d) MeasureTheory.volume) :
    Filter.Tendsto (fun n : ℕ => effectiveDimIntegral γ (n : ℝ) Fhat)
      Filter.atTop (nhds (rMax : ℝ)) := by
  have hκ_top : Filter.Tendsto (fun n : ℕ => fisherKappa γ (n : ℝ)) Filter.atTop Filter.atTop :=
    fisherKappa_tendsto_atTop hγ
  have hlogκ_top : Filter.Tendsto (fun n : ℕ => Real.log (fisherKappa γ (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hκ_top
  set C_hi : ℝ := (rMax : ℝ) * Real.log (1 + ΛMax)
  set C_lo : ℝ := 2 * Real.log (((MeasureTheory.volume A).toReal / (2 : ℝ) ^ d) * Real.sqrt c)
  have hlo_lim : Filter.Tendsto (fun n : ℕ => (rMax : ℝ) + C_lo / Real.log (fisherKappa γ (n : ℝ)))
      Filter.atTop (nhds (rMax : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => C_lo / Real.log (fisherKappa γ (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp hlogκ_top).const_mul C_lo
      simpa [div_eq_mul_inv] using this
    simpa using tendsto_const_nhds.add h0
  have hhi_lim : Filter.Tendsto (fun n : ℕ => (rMax : ℝ) + C_hi / Real.log (fisherKappa γ (n : ℝ)))
      Filter.atTop (nhds (rMax : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => C_hi / Real.log (fisherKappa γ (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp hlogκ_top).const_mul C_hi
      simpa [div_eq_mul_inv] using this
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · -- Lower bound via positive-measure set `A` and rank-`rMax` principal minor
    filter_upwards [hκ_top.eventually_gt_atTop 1] with n hκ
    set κ := fisherKappa γ (n : ℝ)
    have hκ0 : 0 < κ := by linarith
    have hlogκ : 0 < Real.log κ := Real.log_pos hκ
    have hA_ne_top : MeasureTheory.volume A ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_paramCube_ne_top d) (MeasureTheory.measure_mono hA_sub)
    have hpt_lo : ∀ θ ∈ A,
        Real.sqrt c * κ ^ ((rMax : ℝ) / 2) ≤ Real.sqrt ((1 + κ • Fhat θ).det) := by
      intro θ hθA
      have hθ := hA_sub hθA
      set MS : Matrix ↥S ↥S ℝ := (Fhat θ).submatrix Subtype.val Subtype.val
      have hMS_psd : MS.PosSemidef := (hpsd θ hθ).submatrix Subtype.val
      have hdet_sub : (1 + κ • MS).det ≤ (1 + κ • Fhat θ).det :=
        det_one_add_smul_submatrix_le (hpsd θ hθ) (le_of_lt hκ0) S
      have hdet_minor : κ ^ rMax * MS.det ≤ (1 + κ • MS).det := by
        rw [det_one_add_smul_eq_prod hMS_psd.1 κ, hMS_psd.1.det_eq_prod_eigenvalues]
        have hcard : (Finset.univ : Finset ↥S).card = rMax := by
          rw [Finset.card_univ, Fintype.card_coe, hS_card]
        rw [show κ ^ rMax = ∏ _i : ↥S, κ by rw [Finset.prod_const, hcard],
          ← Finset.prod_mul_distrib]
        exact real_prod_le_prod Finset.univ
          (fun i _ => mul_nonneg (le_of_lt hκ0) (hMS_psd.eigenvalues_nonneg i))
          (fun i _ => by simp only [RCLike.ofReal_real_eq_id, id_eq]; linarith)
      have hdet_c : c * κ ^ rMax ≤ (1 + κ • Fhat θ).det := by
        have h1 : c * κ ^ rMax ≤ κ ^ rMax * MS.det := by
          have := mul_le_mul_of_nonneg_left (hminor θ hθA) (by positivity : 0 ≤ κ ^ rMax)
          linarith
        exact h1.trans (hdet_minor.trans hdet_sub)
      have hsqrt := Real.sqrt_le_sqrt hdet_c
      rw [Real.sqrt_mul (le_of_lt hc)] at hsqrt
      have hpow : Real.sqrt (κ ^ rMax) = κ ^ ((rMax : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hκ0)]
        congr 1; ring
      rwa [hpow] at hsqrt
    have hint_A : MeasureTheory.IntegrableOn (fun θ => Real.sqrt ((1 + κ • Fhat θ).det))
        A MeasureTheory.volume :=
      (hint κ (le_of_lt hκ)).mono_set hA_sub
    have hint_c : MeasureTheory.IntegrableOn
        (fun _ : Fin d → ℝ => Real.sqrt c * κ ^ ((rMax : ℝ) / 2)) A MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (hs := hA_ne_top)
    have hI_A := MeasureTheory.setIntegral_mono_on hint_c hint_A hA_meas hpt_lo
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul] at hI_A
    have hI_mono : ∫ θ in A, Real.sqrt ((1 + κ • Fhat θ).det) ≤
        ∫ θ in paramCube d, Real.sqrt ((1 + κ • Fhat θ).det) :=
      MeasureTheory.setIntegral_mono_set (hint κ (le_of_lt hκ))
        (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun θ hθ => hA_sub hθ)
    have havg_lo : ((MeasureTheory.volume A).toReal / (2 : ℝ) ^ d * Real.sqrt c) *
        κ ^ ((rMax : ℝ) / 2) ≤ avgSqrtDetIntegral κ Fhat := by
      unfold avgSqrtDetIntegral
      have hmul := mul_le_mul_of_nonneg_left (hI_A.trans hI_mono) (by positivity : 0 ≤ 1 / (2 : ℝ) ^ d)
      have heq : (1 / (2 : ℝ) ^ d) * ((MeasureTheory.volume A).toReal * (Real.sqrt c * κ ^ ((rMax : ℝ) / 2))) =
          ((MeasureTheory.volume A).toReal / (2 : ℝ) ^ d * Real.sqrt c) * κ ^ ((rMax : ℝ) / 2) := by
        ring
      linarith
    have hpos_lo : 0 < ((MeasureTheory.volume A).toReal / (2 : ℝ) ^ d * Real.sqrt c) *
        κ ^ ((rMax : ℝ) / 2) := by
      have := Real.sqrt_pos.mpr hc
      have := Real.rpow_pos_of_pos hκ0 ((rMax : ℝ) / 2)
      positivity
    have hlog := Real.log_le_log hpos_lo havg_lo
    rw [Real.log_mul (by
      have := Real.sqrt_pos.mpr hc; positivity)
      (ne_of_gt (Real.rpow_pos_of_pos hκ0 _)), Real.log_rpow hκ0] at hlog
    unfold effectiveDimIntegral effectiveDim
    rw [le_div_iff₀ hlogκ]
    have hlhs : ((rMax : ℝ) + C_lo / Real.log κ) * Real.log κ =
        (rMax : ℝ) * Real.log κ + C_lo := by field_simp [ne_of_gt hlogκ]
    rw [hlhs]
    dsimp [C_lo]
    linarith
  · -- Upper bound via eigenvalue product and `≤ rMax` nonzero eigenvalues
    filter_upwards [hκ_top.eventually_gt_atTop 1] with n hκ
    set κ := fisherKappa γ (n : ℝ)
    have hκ0 : 0 < κ := by linarith
    have hlogκ : 0 < Real.log κ := Real.log_pos hκ
    have hpt_hi : ∀ θ ∈ paramCube d,
        Real.sqrt ((1 + κ • Fhat θ).det) ≤ (κ * (1 + ΛMax)) ^ ((rMax : ℝ) / 2) := by
      intro θ hθ
      set Spos : Finset (Fin d) :=
        Finset.univ.filter fun i : Fin d => (hpsd θ hθ).1.eigenvalues i ≠ 0
      have hdet : (1 + κ • Fhat θ).det ≤ (κ * (1 + ΛMax)) ^ rMax := by
        rw [det_one_add_smul_eq_prod (hpsd θ hθ).1 κ]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin d => (hpsd θ hθ).1.eigenvalues i ≠ 0)]
        have hzero :
            (∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ (hpsd θ hθ).1.eigenvalues i ≠ 0),
              (1 + κ * (hpsd θ hθ).1.eigenvalues i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hz : (hpsd θ hθ).1.eigenvalues i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
            simp [hz]
        rw [hzero, mul_one]
        calc ∏ i ∈ Spos, (1 + κ * (hpsd θ hθ).1.eigenvalues i)
            ≤ ∏ _i ∈ Spos, (κ * (1 + ΛMax)) :=
                real_prod_le_prod Spos (fun i _ => by
                  have := (hpsd θ hθ).eigenvalues_nonneg i; positivity) fun i _ => by
                  have hle := (hrank_ub θ hθ).2 i
                  nlinarith
          _ = (κ * (1 + ΛMax)) ^ Spos.card := Finset.prod_const _
          _ ≤ (κ * (1 + ΛMax)) ^ rMax :=
              pow_le_pow_right₀ (by nlinarith) (hrank_ub θ hθ).1
      have hsqrt := Real.sqrt_le_sqrt hdet
      have hpow : Real.sqrt ((κ * (1 + ΛMax)) ^ rMax) = (κ * (1 + ΛMax)) ^ ((rMax : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rwa [hpow] at hsqrt
    have hint_c : MeasureTheory.IntegrableOn
        (fun _ : Fin d → ℝ => (κ * (1 + ΛMax)) ^ ((rMax : ℝ) / 2))
        (paramCube d) MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (hs := volume_paramCube_ne_top d)
    have hI_le := MeasureTheory.setIntegral_mono_on (hint κ (le_of_lt hκ)) hint_c
      (measurableSet_paramCube d) hpt_hi
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, volume_paramCube d,
      smul_eq_mul] at hI_le
    have havg_hi : avgSqrtDetIntegral κ Fhat ≤ (κ * (1 + ΛMax)) ^ ((rMax : ℝ) / 2) := by
      unfold avgSqrtDetIntegral
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hmul := mul_le_mul_of_nonneg_left hI_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ d)
      have hcancel : (1 / (2 : ℝ) ^ d) * ((2 : ℝ) ^ d * (κ * (1 + ΛMax)) ^ ((rMax : ℝ) / 2)) =
          (κ * (1 + ΛMax)) ^ ((rMax : ℝ) / 2) := by field_simp [ne_of_gt h2d]
      linarith
    have havg_pos : 0 < avgSqrtDetIntegral κ Fhat := by
      have hint1 : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ))
          (paramCube d) MeasureTheory.volume :=
        MeasureTheory.integrableOn_const (hs := volume_paramCube_ne_top d)
      have h1 := MeasureTheory.setIntegral_mono_on hint1 (hint κ (le_of_lt hκ))
        (measurableSet_paramCube d) (fun θ hθ => by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (one_le_det_one_add_smul (hpsd θ hθ) (le_of_lt hκ0)))
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, volume_paramCube d,
        smul_eq_mul, mul_one] at h1
      unfold avgSqrtDetIntegral
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have : 0 < (1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ d := by field_simp [ne_of_gt h2d]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 : ℝ) ^ d)]
    have hlog := Real.log_le_log havg_pos havg_hi
    rw [Real.log_rpow (by positivity), Real.log_mul (ne_of_gt hκ0) (by positivity)] at hlog
    unfold effectiveDimIntegral effectiveDim
    rw [div_le_iff₀ hlogκ]
    have hrhs : ((rMax : ℝ) + C_hi / Real.log κ) * Real.log κ =
        (rMax : ℝ) * Real.log κ + C_hi := by field_simp [ne_of_gt hlogκ]
    rw [hrhs]
    dsimp [C_hi]
    linarith

/-- **Appendix B.4 (pp. 16–17, c012)**: Concrete sample-size non-monotonicity theorem:
For `γ = 1` and the constant normalized rank-1 `1 × 1` Fisher model (`F̂ = [1]`), the scale
`κ_n = n / (2 π log n)` satisfies `1 < κ_{n₁} < κ_{n₂}` for all `32 ≤ n₁ < n₂`, and therefore
the effective dimension `d_{1, n}` is **strictly decreasing** in sample size `n` for all `n ≥ 32`. -/
theorem appendixB4_nonmonotone_in_sample_size {n₁ n₂ : ℕ} (h32 : 32 ≤ n₁) (hlt : n₁ < n₂) :
    1 < fisherKappa 1 (n₁ : ℝ) ∧
    fisherKappa 1 (n₁ : ℝ) < fisherKappa 1 (n₂ : ℝ) ∧
    effectiveDim (fisherKappa 1 (n₂ : ℝ)) (Real.sqrt (1 + fisherKappa 1 (n₂ : ℝ))) <
      effectiveDim (fisherKappa 1 (n₁ : ℝ)) (Real.sqrt (1 + fisherKappa 1 (n₁ : ℝ))) := by
  have hmono : StrictMonoOn (fun x : ℝ => fisherKappa 1 x) (Set.Ioi (Real.exp 1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (Real.exp 1))
    · refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn ?_ ?_
      · exact continuousOn_const.mul
          (ContinuousOn.log continuousOn_id fun x hx => ne_of_gt (lt_trans (Real.exp_pos 1) hx))
      · intro x hx
        have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hx
        have := Real.pi_pos; have := Real.log_pos hx1; positivity
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hx
      have hlogx : 1 < Real.log x := by
        have := Real.log_lt_log (Real.exp_pos 1) hx
        simpa using this
      have hpi : 0 < Real.pi := Real.pi_pos
      have hnum : HasDerivAt (fun s : ℝ => 1 * s) 1 x := by
        simpa using (hasDerivAt_id' x).const_mul (1 : ℝ)
      have hden : HasDerivAt (fun s : ℝ => 2 * Real.pi * Real.log s)
          (2 * Real.pi * x⁻¹) x :=
        (Real.hasDerivAt_log (ne_of_gt hx0)).const_mul (2 * Real.pi)
      have hd := hnum.div hden (by positivity : 2 * Real.pi * Real.log x ≠ 0)
      change HasDerivAt (fun s : ℝ => fisherKappa 1 s) _ x at hd
      rw [hd.deriv]
      have hnum_pos : 0 < 1 * (2 * Real.pi * Real.log x) - 1 * x * (2 * Real.pi * x⁻¹) := by
        have hcancel : x * (2 * Real.pi * x⁻¹) = 2 * Real.pi := by
          field_simp [ne_of_gt hx0]
        rw [one_mul, one_mul, hcancel]
        nlinarith
      exact div_pos hnum_pos (sq_pos_of_pos (by positivity))
  have he_lt_32 : Real.exp 1 < (32 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hκ32 : 1 < fisherKappa 1 (32 : ℝ) := by
    unfold fisherKappa
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      have h32eq : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [h32eq, Real.log_pow]; norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hl2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hlog32_pos : 0 < Real.log (32 : ℝ) := Real.log_pos (by norm_num)
    rw [one_lt_div (by have := Real.pi_pos; positivity)]
    rw [hlog32]
    nlinarith
  have hn1_ge : (32 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast h32
  have hn1_lt_n2 : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hlt
  have hκ1_gt1 : 1 < fisherKappa 1 (n₁ : ℝ) := by
    rcases eq_or_lt_of_le hn1_ge with heq | hgt
    · rwa [← heq]
    · exact lt_trans hκ32 (hmono he_lt_32 (lt_trans he_lt_32 hgt) hgt)
  have hκ1_lt_κ2 : fisherKappa 1 (n₁ : ℝ) < fisherKappa 1 (n₂ : ℝ) :=
    hmono (lt_of_lt_of_le he_lt_32 hn1_ge)
      (lt_trans (lt_of_lt_of_le he_lt_32 hn1_ge) hn1_lt_n2) hn1_lt_n2
  refine ⟨hκ1_gt1, hκ1_lt_κ2, ?_⟩
  exact appendixB4_rankOne_effectiveDim_strictAnti hκ1_gt1 (lt_trans hκ1_gt1 hκ1_lt_κ2) hκ1_lt_κ2

/-! ============================================================================================
    SECTION 4: Discretized Piecewise-Constant Model Generalization Bound
    (Appendix B.5: Lemma B.6, Theorem B.5 Eqs. (12)–(14), Remark B.7; c013, c014, c015)
    ============================================================================================ -/

/-- Half-open mesh cell `Q_j` of the regular `K^d` grid partition of `[-1, 1]^d`. -/
def meshCellIco {d : ℕ} (K : ℕ) (j : Fin d → Fin K) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i =>
    Set.Ico (-1 + 2 * (j i : ℝ) / (K : ℝ)) (-1 + 2 * ((j i : ℝ) + 1) / (K : ℝ))

/-- Closed mesh cell `Q̄_j` of the regular `K^d` grid partition of `[-1, 1]^d`. -/
def meshCellIcc {d : ℕ} (K : ℕ) (j : Fin d → Fin K) : Set (Fin d → ℝ) :=
  Set.Icc (fun i => -1 + 2 * (j i : ℝ) / (K : ℝ)) (fun i => -1 + 2 * ((j i : ℝ) + 1) / (K : ℝ))

/-- Center of mesh cell `j : Fin d → Fin K`. -/
noncomputable def meshCenter {d : ℕ} (K : ℕ) (j : Fin d → Fin K) : Fin d → ℝ :=
  fun i => -1 + (2 * (j i : ℝ) + 1) / (K : ℝ)

theorem meshCellIcc_eq_closedBox {d : ℕ} {K : ℕ} (hK : 1 ≤ K) (j : Fin d → Fin K) :
    meshCellIcc K j = closedBox (meshCenter K j) (2 / (K : ℝ)) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  ext θ
  simp only [meshCellIcc, closedBox, meshCenter, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, fun i => ?_⟩
  · have := h1 i; field_simp [hK0] at this ⊢; linarith
  · have := h2 i; field_simp [hK0] at this ⊢; linarith
  · have := h1 i; field_simp [hK0] at this ⊢; linarith
  · have := h2 i; field_simp [hK0] at this ⊢; linarith

/-- Every point `θ ∈ paramCube d` lies in some closed mesh cell `meshCellIcc K j`
(whose center `meshCenter K j` is within `ℓ_∞`-distance `1 / K`). -/
theorem paramCube_subset_meshCellIcc {d : ℕ} {K : ℕ} (hK : 1 ≤ K) {θ : Fin d → ℝ}
    (hθ : θ ∈ paramCube d) :
    ∃ j : Fin d → Fin K, θ ∈ meshCellIcc K j ∧ ∀ i : Fin d, |θ i - meshCenter K j i| ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let j : Fin d → Fin K := fun i =>
    ⟨min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)), by omega⟩
  have hmem : θ ∈ meshCellIcc K j := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h0 : 0 ≤ (θ i + 1) * (K : ℝ) / 2 := by
        have h1 : 0 ≤ θ i + 1 := by linarith [hθ.1 i]
        positivity
      have hfl : ((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) ≤
          (θ i + 1) * (K : ℝ) / 2 :=
        le_trans (by exact_mod_cast Nat.min_le_right _ _) (Nat.floor_le h0)
      change -1 + 2 * ((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) / (K : ℝ) ≤ θ i
      have hmul := mul_le_mul_of_nonneg_left hfl (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hK_pos)
      have hrhs : 2 * ((θ i + 1) * (K : ℝ) / 2) / (K : ℝ) = θ i + 1 := by
        field_simp [ne_of_gt hK_pos]
      linarith
    · have h0 : 0 ≤ (θ i + 1) * (K : ℝ) / 2 := by
        have h1 : 0 ≤ θ i + 1 := by linarith [hθ.1 i]
        positivity
      have hhi : (θ i + 1) * (K : ℝ) / 2 ≤ (K : ℝ) := by
        have := hθ.2 i; nlinarith
      have hfl : (θ i + 1) * (K : ℝ) / 2 ≤
          ((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) + 1 := by
        by_cases hle : Nat.floor ((θ i + 1) * (K : ℝ) / 2) ≤ K - 1
        · rw [min_eq_right hle]; exact le_of_lt (Nat.lt_floor_add_one _)
        · rw [min_eq_left (by omega : K - 1 ≤ Nat.floor ((θ i + 1) * (K : ℝ) / 2))]
          have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub hK]; simp
          linarith
      change θ i ≤ -1 + 2 * (((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) + 1) / (K : ℝ)
      have hmul := mul_le_mul_of_nonneg_left hfl (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hK_pos)
      have hlhs : 2 * ((θ i + 1) * (K : ℝ) / 2) / (K : ℝ) = θ i + 1 := by
        field_simp [ne_of_gt hK_pos]
      linarith
  refine ⟨j, hmem, fun i => ?_⟩
  have hbox : θ ∈ closedBox (meshCenter K j) (2 / (K : ℝ)) := by
    rwa [← meshCellIcc_eq_closedBox hK j]
  have h1 := hbox.1 i
  have h2 := hbox.2 i
  have hdiv2 : (2 / (K : ℝ)) / 2 = 1 / (K : ℝ) := by ring
  rw [hdiv2] at h1 h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

theorem meshCellIcc_subset_paramCube {d : ℕ} {K : ℕ} (hK : 1 ≤ K) (j : Fin d → Fin K) :
    meshCellIcc K j ⊆ paramCube d := by
  intro θ hθ
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hθ.1 i
    have hj0 : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ 2 * (j i : ℝ) / (K : ℝ) := by positivity
    linarith
  · have h2 := hθ.2 i
    have hjK : (j i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (j i).2
    have : 2 * ((j i : ℝ) + 1) / (K : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hK_pos]; linarith
    linarith

/-- Exact Lebesgue integral of any piecewise-constant function on the `K^d` regular mesh on
`paramCube d`: `∫_{[-1,1]^d} f(θ) dθ = ∑_j (2 / K)^d · val j`. -/
theorem piecewise_cube_integral_eq_sum {d K : ℕ} (hK : 1 ≤ K)
    (f : (Fin d → ℝ) → ℝ) (val : (Fin d → Fin K) → ℝ)
    (hconst : ∀ j : Fin d → Fin K, ∀ θ ∈ meshCellIco K j, f θ = val j) :
    ∫ θ in paramCube d, f θ = ∑ j : Fin d → Fin K, ((2 : ℝ) / (K : ℝ)) ^ d * val j := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hmeas : ∀ j : Fin d → Fin K, MeasurableSet (meshCellIco K j) := fun j =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hdisj : Set.Pairwise ((Finset.univ : Finset (Fin d → Fin K)) : Set (Fin d → Fin K))
      (Function.onFun Disjoint (meshCellIco K)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro θ hθ₁ hθ₂
    have hex : ∃ i : Fin d, j₁ i ≠ j₂ i := Function.ne_iff.mp hne
    obtain ⟨i, hi⟩ := hex
    have h1 := hθ₁ i (Set.mem_univ i)
    have h2 := hθ₂ i (Set.mem_univ i)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : ((j₁ i : ℕ) : ℝ) + 1 ≤ ((j₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
      have : -1 + 2 * ((j₁ i : ℝ) + 1) / (K : ℝ) ≤ -1 + 2 * (j₂ i : ℝ) / (K : ℝ) := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
          (le_of_lt hK_pos)
        linarith
      linarith [h1.2, h2.1]
    · have hle : ((j₂ i : ℕ) : ℝ) + 1 ≤ ((j₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
      have : -1 + 2 * ((j₂ i : ℝ) + 1) / (K : ℝ) ≤ -1 + 2 * (j₁ i : ℝ) / (K : ℝ) := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
          (le_of_lt hK_pos)
        linarith
      linarith [h2.2, h1.1]
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin d → Fin K)), meshCellIco K j) =
      Set.pi Set.univ (fun _ : Fin d => Set.Ico (-1 : ℝ) 1) := by
    ext θ
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_pi, Set.mem_Ico, meshCellIco]
    constructor
    · rintro ⟨j, hj⟩ i _
      have h1 := (hj i (Set.mem_univ i)).1
      have h2 := (hj i (Set.mem_univ i)).2
      have hj0 : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
      have hjK : (j i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (j i).2
      have hle2 : 2 * ((j i : ℝ) + 1) / (K : ℝ) ≤ 2 := by rw [div_le_iff₀ hK_pos]; linarith
      exact ⟨by linarith [show (0 : ℝ) ≤ 2 * (j i : ℝ) / (K : ℝ) by positivity], by linarith⟩
    · intro hθ
      let j : Fin d → Fin K := fun i =>
        ⟨Nat.floor ((θ i + 1) * (K : ℝ) / 2), by
          have hlt : (θ i + 1) * (K : ℝ) / 2 < (K : ℝ) := by
            have := (hθ i (Set.mem_univ i)).2; nlinarith
          have h0 : 0 ≤ (θ i + 1) * (K : ℝ) / 2 := by
            have h1 : 0 ≤ θ i + 1 := by linarith [(hθ i (Set.mem_univ i)).1]
            positivity
          exact (Nat.floor_lt h0).mpr hlt⟩
      refine ⟨j, fun i _ => ?_⟩
      have h0 : 0 ≤ (θ i + 1) * (K : ℝ) / 2 := by
        have h1 : 0 ≤ θ i + 1 := by linarith [(hθ i (Set.mem_univ i)).1]
        positivity
      have hfl_le : ((j i : ℕ) : ℝ) ≤ (θ i + 1) * (K : ℝ) / 2 := Nat.floor_le h0
      have hfl_lt : (θ i + 1) * (K : ℝ) / 2 < ((j i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · have hmul := mul_le_mul_of_nonneg_left hfl_le (by norm_num : (0 : ℝ) ≤ 2)
        have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hK_pos)
        have : 2 * ((θ i + 1) * (K : ℝ) / 2) / (K : ℝ) = θ i + 1 := by field_simp [ne_of_gt hK_pos]
        linarith
      · have hmul := mul_lt_mul_of_pos_left hfl_lt (by norm_num : (0 : ℝ) < 2)
        have hdiv := div_lt_div_of_pos_right hmul hK_pos
        have : 2 * ((θ i + 1) * (K : ℝ) / 2) / (K : ℝ) = θ i + 1 := by field_simp [ne_of_gt hK_pos]
        linarith
  have hvol_cell : ∀ j : Fin d → Fin K,
      MeasureTheory.volume (meshCellIco K j) ≠ ⊤ ∧
      (MeasureTheory.volume (meshCellIco K j)).toReal = ((2 : ℝ) / (K : ℝ)) ^ d := by
    intro j
    have hle : (fun i : Fin d => -1 + 2 * (j i : ℝ) / (K : ℝ)) ≤
        (fun i : Fin d => -1 + 2 * ((j i : ℝ) + 1) / (K : ℝ)) := fun i => by
      have : 2 * (j i : ℝ) / (K : ℝ) ≤ 2 * ((j i : ℝ) + 1) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hK_pos)
      linarith
    constructor
    · unfold meshCellIco
      rw [Real.volume_pi_Ico]
      exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    · unfold meshCellIco
      rw [Real.volume_pi_Ico_toReal hle]
      have hsub : ∀ i : Fin d,
          (-1 + 2 * ((j i : ℝ) + 1) / (K : ℝ)) - (-1 + 2 * (j i : ℝ) / (K : ℝ)) = 2 / (K : ℝ) := by
        intro i; field_simp [ne_of_gt hK_pos]; ring
      simp_rw [hsub]
      simp [Finset.prod_const, div_pow]
  have hint_cell : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin K)),
      MeasureTheory.IntegrableOn f (meshCellIco K j) MeasureTheory.volume := by
    intro j _
    have hc_int : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ => val j)
        (meshCellIco K j) MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (hs := (hvol_cell j).1)
    exact hc_int.congr_fun (fun θ hθ => (hconst j θ hθ).symm) (hmeas j)
  have hae : (Set.pi Set.univ (fun _ : Fin d => Set.Ico (-1 : ℝ) 1)) =ᵐ[MeasureTheory.volume]
      paramCube d := MeasureTheory.Measure.univ_pi_Ico_ae_eq_Icc
  rw [← MeasureTheory.setIntegral_congr_set hae, ← hunion,
    MeasureTheory.integral_biUnion_finset Finset.univ (fun j _ => hmeas j) hdisj hint_cell]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.setIntegral_congr_fun (hmeas j) (hconst j),
    MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, (hvol_cell j).2, smul_eq_mul]

/-- Piecewise-constant Fisher field `F̂^{(K)}(θ)` on `paramCube d` taking constant PSD value
`FCell j` on each cell `meshCellIco K j`. -/
noncomputable def piecewiseFisher {d K : ℕ} (hK : 1 ≤ K)
    (FCell : (Fin d → Fin K) → Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
  fun θ => FCell fun i => ⟨min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)), by omega⟩

theorem piecewiseFisher_eq_on_meshCellIco {d K : ℕ} (hK : 1 ≤ K)
    (FCell : (Fin d → Fin K) → Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d → Fin K) {θ : Fin d → ℝ} (hθ : θ ∈ meshCellIco K j) :
    piecewiseFisher hK FCell θ = FCell j := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  unfold piecewiseFisher
  congr 1
  funext i
  ext
  have h1 := (hθ i (Set.mem_univ i)).1
  have h2 := (hθ i (Set.mem_univ i)).2
  have hlo : ((j i : ℕ) : ℝ) ≤ (θ i + 1) * (K : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : 2 * (j i : ℝ) / (K : ℝ) ≤ θ i + 1)
      (le_of_lt hK_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hK_pos)] at hmul
    linarith
  have hhi : (θ i + 1) * (K : ℝ) / 2 < ((j i : ℕ) : ℝ) + 1 := by
    have hmul := mul_lt_mul_of_pos_right (by linarith : θ i + 1 < 2 * ((j i : ℝ) + 1) / (K : ℝ))
      hK_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hK_pos)] at hmul
    linarith
  have hfl : Nat.floor ((θ i + 1) * (K : ℝ) / 2) = (j i : ℕ) :=
    Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo) |>.mpr ⟨hlo, hhi⟩
  simp only [hfl]
  exact min_eq_right (by omega : (j i : ℕ) ≤ K - 1)

open Classical in
/-- **Lemma B.6 — Unconditional Rank-Free Piecewise Covering Bound (Appendix B.5, pp. 18–19, c014)**:
For ANY piecewise-constant PSD Fisher field `FCell : (Fin d → Fin K) → Matrix (Fin d) (Fin d) ℝ`
(**NO full-rank assumption whatsoever!**), `K ≥ 1`, and `ε > 0`, there exists a finite cover
`C ⊆ paramCube d` such that:
1. Every `θ ∈ paramCube d` lies in some mesh cell `meshCellIcc K j` together with a center
   `c ∈ C ∩ meshCellIcc K j` at `FCell j`-distance `≤ ε`,
2. Its cardinality satisfies
   `|C| ≤ (1 + 2 d)^d · K^d · (1 / 2^d) ∫_{[-1,1]^d} √det(I_d + ε⁻² F̂^{(K)}(θ)) dθ`,
   which equals `(1 + 2 d)^d · K^d · (γ n / (2π log n))^{d^{(K)}_{γ,n} / 2}` at `ε = √(2π log n / (γ n))`! -/
theorem lemmaB6_piecewise_covering_unconditional {d K : ℕ} (hK : 1 ≤ K)
    (FCell : (Fin d → Fin K) → Matrix (Fin d) (Fin d) ℝ)
    (hpsd : ∀ j, (FCell j).PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (Fin d → ℝ),
      (∀ c ∈ C, c ∈ paramCube d) ∧
      (∀ θ ∈ paramCube d, ∃ j : Fin d → Fin K, ∃ c ∈ C,
        θ ∈ meshCellIcc K j ∧ c ∈ meshCellIcc K j ∧
        (θ - c) ⬝ᵥ (FCell j *ᵥ (θ - c)) ≤ ε ^ 2) ∧
      (C.card : ℝ) ≤
        (1 + 2 * (d : ℝ)) ^ d * (K : ℝ) ^ d *
          avgSqrtDetIntegral ((ε ^ 2)⁻¹) (piecewiseFisher hK FCell) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcell : ∀ j : Fin d → Fin K,
      ∃ Cj : Finset (Fin d → ℝ),
        (∀ c ∈ Cj, c ∈ meshCellIcc K j) ∧
        (∀ θ ∈ meshCellIcc K j, ∃ c ∈ Cj, (θ - c) ⬝ᵥ (FCell j *ᵥ (θ - c)) ≤ ε ^ 2) ∧
        (Cj.card : ℝ) ≤ (1 + 2 * (d : ℝ)) ^ d * Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) := by
    intro j
    obtain ⟨Cj, hsub, hcov, _, hcard⟩ :=
      ellipsoid_box_cover_of_posSemidef (meshCenter K j) (L := 2 / (K : ℝ)) (by positivity) hε
        (hpsd j)
    rw [← meshCellIcc_eq_closedBox hK j] at hsub hcov
    refine ⟨Cj, hsub, hcov, ?_⟩
    have hL_le : 1 + (d : ℝ) * (2 / (K : ℝ)) ≤ 1 + 2 * (d : ℝ) := by
      have : (d : ℝ) * (2 / (K : ℝ)) ≤ (d : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (div_le_self (by norm_num) hK_ge1) (Nat.cast_nonneg d)
      linarith
    have hpow : (1 + (d : ℝ) * (2 / (K : ℝ))) ^ d ≤ (1 + 2 * (d : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hL_le d
    exact hcard.trans (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
  choose Ccell hCcell_sub hCcell_cov hCcell_card using hcell
  let C : Finset (Fin d → ℝ) := Finset.univ.biUnion Ccell
  have hint_eq :
      avgSqrtDetIntegral ((ε ^ 2)⁻¹) (piecewiseFisher hK FCell) =
        (1 / (K : ℝ) ^ d) * ∑ j : Fin d → Fin K, Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) := by
    unfold avgSqrtDetIntegral
    rw [piecewise_cube_integral_eq_sum hK _ (fun j => Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det))
      (fun j θ hθ => by rw [piecewiseFisher_eq_on_meshCellIco hK FCell j hθ])]
    rw [← Finset.mul_sum, ← mul_assoc, div_pow]
    have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
    congr 1; field_simp [h2d]
  refine ⟨C, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨j, _, hcj⟩
    exact meshCellIcc_subset_paramCube hK j (hCcell_sub j c hcj)
  · intro θ hθ
    obtain ⟨j, hθj, _⟩ := paramCube_subset_meshCellIcc hK hθ
    obtain ⟨c, hcj, hdist⟩ := hCcell_cov j θ hθj
    exact ⟨j, c, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hcj⟩, hθj, hCcell_sub j c hcj, hdist⟩
  · rw [hint_eq]
    have hcard_u : (C.card : ℝ) ≤ ∑ j : Fin d → Fin K, ((Ccell j).card : ℝ) := by
      have hnat : C.card ≤ ∑ j : Fin d → Fin K, (Ccell j).card := Finset.card_biUnion_le
      have hcast : (C.card : ℝ) ≤ ((∑ j : Fin d → Fin K, (Ccell j).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa using hcast
    calc (C.card : ℝ)
        ≤ ∑ j : Fin d → Fin K, ((Ccell j).card : ℝ) := hcard_u
      _ ≤ ∑ j : Fin d → Fin K,
            (1 + 2 * (d : ℝ)) ^ d * Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) :=
            Finset.sum_le_sum fun j _ => hCcell_card j
      _ = (1 + 2 * (d : ℝ)) ^ d *
            ∑ j : Fin d → Fin K, Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) := by
            rw [← Finset.mul_sum]
      _ = (1 + 2 * (d : ℝ)) ^ d * (K : ℝ) ^ d *
            ((1 / (K : ℝ) ^ d) * ∑ j : Fin d → Fin K, Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det)) := by
            have hKd : ((K : ℝ) ^ d) ≠ 0 := by positivity
            field_simp [hKd]

open Classical in
/-- **Lemma B.6 — Cell-Resolved Dimension-Only Constant Bound (Appendix B.5 & Remark B.7, c014)**:
Under the Remark B.7 small-ball-in-cell resolution regime `(K : ℝ) * ε / 2 ≤ √(λ_i(FCell j))`
for all cells `j` and eigenmodes `i`, the `K^d` factor cancels completely against cell volume
`(2 / K)^d`, giving the exact dimension-only constant `(2 * (1 + d))^d`:
`|C| ≤ (2 * (1 + d))^d · (1 / 2^d) ∫_{[-1,1]^d} √det(I_d + ε⁻² F̂^{(K)}(θ)) dθ`. -/
theorem lemmaB6_piecewise_covering_cellResolved {d K : ℕ} (hK : 1 ≤ K)
    (FCell : (Fin d → Fin K) → Matrix (Fin d) (Fin d) ℝ)
    (hpsd : ∀ j, (FCell j).PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (hres : ∀ j (i : Fin d), (K : ℝ) * ε / 2 ≤ Real.sqrt ((hpsd j).1.eigenvalues i)) :
    ∃ C : Finset (Fin d → ℝ),
      (∀ c ∈ C, c ∈ paramCube d) ∧
      (∀ θ ∈ paramCube d, ∃ j : Fin d → Fin K, ∃ c ∈ C,
        θ ∈ meshCellIcc K j ∧ c ∈ meshCellIcc K j ∧
        (θ - c) ⬝ᵥ (FCell j *ᵥ (θ - c)) ≤ ε ^ 2) ∧
      (C.card : ℝ) ≤
        (2 * (1 + (d : ℝ))) ^ d *
          avgSqrtDetIntegral ((ε ^ 2)⁻¹) (piecewiseFisher hK FCell) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hcell : ∀ j : Fin d → Fin K,
      ∃ Cj : Finset (Fin d → ℝ),
        (∀ c ∈ Cj, c ∈ meshCellIcc K j) ∧
        (∀ θ ∈ meshCellIcc K j, ∃ c ∈ Cj, (θ - c) ⬝ᵥ (FCell j *ᵥ (θ - c)) ≤ ε ^ 2) ∧
        (Cj.card : ℝ) ≤
          (2 * (1 + (d : ℝ))) ^ d * (1 / (K : ℝ) ^ d) *
            Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) := by
    intro j
    obtain ⟨Cj, hsub, hcov, hprod, _⟩ :=
      ellipsoid_box_cover_of_posSemidef (meshCenter K j) (L := 2 / (K : ℝ)) (by positivity) hε
        (hpsd j)
    rw [← meshCellIcc_eq_closedBox hK j] at hsub hcov
    refine ⟨Cj, hsub, hcov, ?_⟩
    have hdet_eq : Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) =
        ∏ i : Fin d, Real.sqrt (1 + (Real.sqrt ((hpsd j).1.eigenvalues i) / ε) ^ 2) := by
      rw [det_one_add_smul_eq_prod (hpsd j).1 (ε ^ 2)⁻¹]
      have hrew : ∀ i : Fin d, 1 + (ε ^ 2)⁻¹ * (hpsd j).1.eigenvalues i =
          1 + (Real.sqrt ((hpsd j).1.eigenvalues i) / ε) ^ 2 := fun i => by
        rw [div_pow, Real.sq_sqrt ((hpsd j).eigenvalues_nonneg i)]; ring
      simp_rw [hrew]
      rw [Real.sqrt_prod _ (fun i _ => by positivity)]
    have hprod_le :
        (∏ i : Fin d, (((Nat.floor ((d : ℝ) * (2 / (K : ℝ)) *
            Real.sqrt ((hpsd j).1.eigenvalues i) / ε) + 1 : ℕ) : ℝ))) ≤
          (2 * (1 + (d : ℝ))) ^ d * (1 / (K : ℝ) ^ d) *
            Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) := by
      rw [hdet_eq]
      have hconst : (2 * (1 + (d : ℝ))) ^ d * (1 / (K : ℝ) ^ d) =
          ∏ _i : Fin d, ((2 * (1 + (d : ℝ))) / (K : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]; ring
      rw [hconst, ← Finset.prod_mul_distrib]
      refine real_prod_le_prod Finset.univ (fun _ _ => by positivity) fun i _ => ?_
      set s : ℝ := Real.sqrt ((hpsd j).1.eigenvalues i)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have h1_le : 1 ≤ (2 / (K : ℝ)) * (s / ε) := by
        have hr := hres j i
        have hmul := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 / ((K : ℝ) * ε))
        have hl : 2 / ((K : ℝ) * ε) * ((K : ℝ) * ε / 2) = 1 := by
          field_simp [ne_of_gt hK_pos, ne_of_gt hε]
        have hr2 : 2 / ((K : ℝ) * ε) * s = (2 / (K : ℝ)) * (s / ε) := by ring
        linarith
      have hfl : ((Nat.floor ((d : ℝ) * (2 / (K : ℝ)) * s / ε) : ℕ) : ℝ) ≤
          (d : ℝ) * ((2 / (K : ℝ)) * (s / ε)) := by
        have heq : (d : ℝ) * (2 / (K : ℝ)) * s / ε = (d : ℝ) * ((2 / (K : ℝ)) * (s / ε)) := by ring
        rw [heq]; exact Nat.floor_le (by positivity)
      have hsu : s / ε ≤ Real.sqrt (1 + (s / ε) ^ 2) := by
        calc s / ε = Real.sqrt ((s / ε) ^ 2) := (Real.sqrt_sq (by positivity : 0 ≤ s / ε)).symm
          _ ≤ Real.sqrt (1 + (s / ε) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [Nat.cast_add, Nat.cast_one]
      calc ((Nat.floor ((d : ℝ) * (2 / (K : ℝ)) * s / ε) : ℕ) : ℝ) + 1
          ≤ (d : ℝ) * ((2 / (K : ℝ)) * (s / ε)) + (2 / (K : ℝ)) * (s / ε) := by linarith
        _ = (2 * (1 + (d : ℝ)) / (K : ℝ)) * (s / ε) := by ring
        _ ≤ (2 * (1 + (d : ℝ)) / (K : ℝ)) * Real.sqrt (1 + (s / ε) ^ 2) :=
            mul_le_mul_of_nonneg_left hsu (by positivity)
    exact hprod.trans hprod_le
  choose Ccell hCcell_sub hCcell_cov hCcell_card using hcell
  let C : Finset (Fin d → ℝ) := Finset.univ.biUnion Ccell
  have hint_eq :
      avgSqrtDetIntegral ((ε ^ 2)⁻¹) (piecewiseFisher hK FCell) =
        (1 / (K : ℝ) ^ d) * ∑ j : Fin d → Fin K, Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) := by
    unfold avgSqrtDetIntegral
    rw [piecewise_cube_integral_eq_sum hK _ (fun j => Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det))
      (fun j θ hθ => by rw [piecewiseFisher_eq_on_meshCellIco hK FCell j hθ])]
    rw [← Finset.mul_sum, ← mul_assoc, div_pow]
    have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
    congr 1; field_simp [h2d]
  refine ⟨C, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨j, _, hcj⟩
    exact meshCellIcc_subset_paramCube hK j (hCcell_sub j c hcj)
  · intro θ hθ
    obtain ⟨j, hθj, _⟩ := paramCube_subset_meshCellIcc hK hθ
    obtain ⟨c, hcj, hdist⟩ := hCcell_cov j θ hθj
    exact ⟨j, c, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hcj⟩, hθj, hCcell_sub j c hcj, hdist⟩
  · rw [hint_eq]
    have hcard_u : (C.card : ℝ) ≤ ∑ j : Fin d → Fin K, ((Ccell j).card : ℝ) := by
      have hnat : C.card ≤ ∑ j : Fin d → Fin K, (Ccell j).card := Finset.card_biUnion_le
      have hcast : (C.card : ℝ) ≤ ((∑ j : Fin d → Fin K, (Ccell j).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa using hcast
    calc (C.card : ℝ)
        ≤ ∑ j : Fin d → Fin K, ((Ccell j).card : ℝ) := hcard_u
      _ ≤ ∑ j : Fin d → Fin K,
            ((2 * (1 + (d : ℝ))) ^ d * (1 / (K : ℝ) ^ d)) *
              Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det) :=
            Finset.sum_le_sum fun j _ => hCcell_card j
      _ = (2 * (1 + (d : ℝ))) ^ d *
            ((1 / (K : ℝ) ^ d) * ∑ j : Fin d → Fin K, Real.sqrt ((1 + (ε ^ 2)⁻¹ • FCell j).det)) := by
            rw [← Finset.mul_sum]; ring

open Classical in
/-- **Full Theorem B.5 Without Full Fisher Rank (Appendix B.5, Eqs. (12)–(14), c013)**:
Combining `lemmaB6_piecewise_covering_unconditional`, `theorem32_radius_scaling_eq11`, and
first-principles Hoeffding concentration yields the discretized-model generalization bound with
ZERO full-rank assumption on `FCell j`, and for fixed mesh `K` and `γ < 32 π α M² / (d B²)`
its RHS tends to `0` as `n → ∞` (via `theorem32_rhs_tendsto_zero`). -/
theorem theoremB5_discretized_generalization_bound {d K : ℕ} (hK : 1 ≤ K) {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (pData : FinDist (X × Y))
    (condLawPW : (Fin d → ℝ) → X → FinDist Y)
    (loss : FinDist Y → X × Y → ℝ)
    (FCell : (Fin d → Fin K) → Matrix (Fin d) (Fin d) ℝ)
    {M₁ M₂ α B γ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hMpos : 0 < M₁ ^ α * M₂)
    (hpsd : ∀ j, (FCell j).PosSemidef)
    (hCellLip : ∀ j θ₁ θ₂ x, θ₁ ∈ meshCellIcc K j → θ₂ ∈ meshCellIcc K j →
      ∀ r : ℝ, 0 ≤ r →
        (θ₁ - θ₂) ⬝ᵥ (FCell j *ᵥ (θ₁ - θ₂)) ≤ r ^ 2 →
        tvDist (condLawPW θ₁ x) (condLawPW θ₂ x) ≤ M₁ * r)
    (hHolder : ∀ q₁ q₂ z, |loss q₁ z - loss q₂ z| ≤ M₂ * (tvDist q₁ q₂) ^ α)
    (hLossBound : ∀ θ z, -(B / 2) ≤ loss (condLawPW θ z.1) z ∧ loss (condLawPW θ z.1) z ≤ B / 2)
    {n : ℕ} (hn : 2 ≤ n)
    (hκ_gt1 : 1 < fisherKappa γ ((n : ℝ) ^ (1 / α))) :
    let M := M₁ ^ α * M₂
    let ε := 4 * M * Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)))
    let R : (Fin d → ℝ) → ℝ := fun θ => pData.expect (fun z => loss (condLawPW θ z.1) z)
    let Rn : (Fin d → ℝ) → (Fin n → X × Y) → ℝ :=
      fun θ ω => (1 / (n : ℝ)) * ∑ i : Fin n, loss (condLawPW θ (ω i).1) (ω i)
    eventProb (iidDist pData n)
        (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|) ≤
      2 * ((1 + 2 * (d : ℝ)) ^ d * (K : ℝ) ^ d) *
        (fisherKappa γ ((n : ℝ) ^ (1 / α))) ^
          (effectiveDimIntegral γ ((n : ℝ) ^ (1 / α)) (piecewiseFisher hK FCell) / 2) *
        Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) := by
  intro M ε R Rn
  set nα : ℝ := (n : ℝ) ^ (1 / α)
  set κ : ℝ := fisherKappa γ nα
  have hκ_pos : 0 < κ := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have : 0 < 2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)) := by
      have := Real.pi_pos; positivity
    exact mul_pos (mul_pos (by norm_num) hMpos) (Real.sqrt_pos.mpr this)
  set rCov : ℝ := Real.sqrt (κ⁻¹)
  have hrCov_pos : 0 < rCov := Real.sqrt_pos.mpr (inv_pos.mpr hκ_pos)
  have hrCov_sq : (rCov ^ 2)⁻¹ = κ := by
    dsimp [rCov]
    rw [Real.sq_sqrt (le_of_lt (inv_pos.mpr hκ_pos)), inv_inv]
  obtain ⟨C, _, hC_cov, hC_card⟩ :=
    lemmaB6_piecewise_covering_unconditional hK FCell hpsd hrCov_pos
  rw [hrCov_sq] at hC_card
  have havg_pos : 0 < avgSqrtDetIntegral κ (piecewiseFisher hK FCell) := by
    unfold avgSqrtDetIntegral
    rw [piecewise_cube_integral_eq_sum hK _ (fun j => Real.sqrt ((1 + κ • FCell j).det))
      (fun j θ hθ => by rw [piecewiseFisher_eq_on_meshCellIco hK FCell j hθ])]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hsum_ge : ((K : ℝ) ^ d) * ((2 : ℝ) / (K : ℝ)) ^ d ≤
        ∑ j : Fin d → Fin K, ((2 : ℝ) / (K : ℝ)) ^ d * Real.sqrt ((1 + κ • FCell j).det) := by
      calc ((K : ℝ) ^ d) * ((2 : ℝ) / (K : ℝ)) ^ d
          = ∑ _j : Fin d → Fin K, ((2 : ℝ) / (K : ℝ)) ^ d * 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                Fintype.card_fin, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
        _ ≤ ∑ j : Fin d → Fin K, ((2 : ℝ) / (K : ℝ)) ^ d * Real.sqrt ((1 + κ • FCell j).det) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_det_one_add_smul (hpsd j) (le_of_lt hκ_pos)))
                (by positivity)
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hpos_lhs : 0 < (1 / (2 : ℝ) ^ d) * (((K : ℝ) ^ d) * ((2 : ℝ) / (K : ℝ)) ^ d) := by
      positivity
    linarith [mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (2 : ℝ) ^ d)]
  have hκ_eq_rpow :
      κ ^ (effectiveDimIntegral γ nα (piecewiseFisher hK FCell) / 2) =
        avgSqrtDetIntegral κ (piecewiseFisher hK FCell) :=
    rpow_effectiveDim_half_eq hκ_gt1 havg_pos
  have hM_ne : M ≠ 0 := ne_of_gt hMpos
  have hrCov_le : rCov ≤ (ε / (4 * M)) ^ (1 / α) := by
    have h1 : ε / (4 * M) = Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) := by
      dsimp [ε]; field_simp [hM_ne]
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by have := Real.pi_pos; positivity)]
    have hexp : (1 / 2 : ℝ) * (1 / α) = 1 / (2 * α) := by ring
    rw [hexp]
    have hκ_inv : κ⁻¹ = 2 * Real.pi * Real.log nα / (γ * nα) := by
      dsimp [κ, fisherKappa]; rw [inv_div]
    dsimp [rCov]; rw [hκ_inv]
    exact theorem32_radius_scaling_eq11 hn hγ0 hγ1 hα0 hα1
  let gap : (Fin d → ℝ) → (Fin n → X × Y) → ℝ := fun θ ω => R θ - Rn θ ω
  have hsub :
      (Finset.univ.filter fun ω : Fin n → X × Y => ∃ θ ∈ paramCube d, ε ≤ |gap θ ω|) ⊆
      C.biUnion (fun c => Finset.univ.filter fun ω : Fin n → X × Y => ε / 2 ≤ |gap c ω|) := by
    intro ω hω
    obtain ⟨θ, hθ_cube, hθ⟩ := (Finset.mem_filter.mp hω).2
    obtain ⟨j, c, hcC, hθj, hcj, hFdist⟩ := hC_cov θ hθ_cube
    refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hpt : ∀ z : X × Y,
        |loss (condLawPW θ z.1) z - loss (condLawPW c z.1) z| ≤ ε / 4 := fun z => by
      have htv : tvDist (condLawPW θ z.1) (condLawPW c z.1) ≤ M₁ * rCov :=
        hCellLip j θ c z.1 hθj hcj rCov (le_of_lt hrCov_pos) hFdist
      have hrα : rCov ^ α ≤ ε / (4 * M) := by
        calc rCov ^ α
            ≤ ((ε / (4 * M)) ^ (1 / α)) ^ α :=
                Real.rpow_le_rpow (le_of_lt hrCov_pos) hrCov_le (le_of_lt hα0)
          _ = (ε / (4 * M)) ^ ((1 / α) * α) :=
                (Real.rpow_mul (by positivity : 0 ≤ ε / (4 * M)) _ _).symm
          _ = ε / (4 * M) := by rw [one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one]
      calc |loss (condLawPW θ z.1) z - loss (condLawPW c z.1) z|
          ≤ M₂ * (tvDist (condLawPW θ z.1) (condLawPW c z.1)) ^ α := hHolder _ _ z
        _ ≤ M₂ * (M₁ * rCov) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (tvDist_nonneg _ _) htv (le_of_lt hα0)) hM₂
        _ = M * rCov ^ α := by rw [Real.mul_rpow hM₁ (le_of_lt hrCov_pos)]; dsimp [M]; ring
        _ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hrα (le_of_lt hMpos)
        _ = ε / 4 := by field_simp [hM_ne]
    have hRdiff : |R θ - R c| ≤ ε / 4 := by
      dsimp [R]; unfold expect
      rw [← Finset.sum_sub_distrib]
      calc |∑ z : X × Y, (pData.prob z * loss (condLawPW θ z.1) z -
              pData.prob z * loss (condLawPW c z.1) z)|
          ≤ ∑ z : X × Y, |pData.prob z * loss (condLawPW θ z.1) z -
              pData.prob z * loss (condLawPW c z.1) z| := Finset.abs_sum_le_sum_abs ..
        _ = ∑ z : X × Y, pData.prob z * |loss (condLawPW θ z.1) z - loss (condLawPW c z.1) z| :=
              Finset.sum_congr rfl fun z _ => by
                rw [← mul_sub, abs_mul, abs_of_nonneg (pData.nonneg z)]
        _ ≤ ∑ z : X × Y, pData.prob z * (ε / 4) :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (pData.nonneg z)
        _ = ε / 4 := by rw [← Finset.sum_mul, pData.sum_one, one_mul]
    have hRndiff : |Rn θ ω - Rn c ω| ≤ ε / 4 := by
      dsimp [Rn]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
      calc (1 / (n : ℝ)) * |∑ i : Fin n, (loss (condLawPW θ (ω i).1) (ω i) -
              loss (condLawPW c (ω i).1) (ω i))|
          ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |loss (condLawPW θ (ω i).1) (ω i) -
              loss (condLawPW c (ω i).1) (ω i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
        _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (ε / 4) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt (ω i)) (by positivity)
        _ = ε / 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hn0]
    have hgap_diff : |gap θ ω - gap c ω| ≤ ε / 2 := by
      have hsplit : gap θ ω - gap c ω = (R θ - R c) - (Rn θ ω - Rn c ω) := by dsimp [gap]; ring
      have htri : |gap θ ω - gap c ω| ≤ |R θ - R c| + |Rn θ ω - Rn c ω| := by
        rw [hsplit]; exact abs_sub _ _
      linarith
    have htri2 : |gap θ ω| ≤ |gap θ ω - gap c ω| + |gap c ω| := by
      simpa [sub_add_cancel] using abs_add_le (gap θ ω - gap c ω) (gap c ω)
    linarith
  have hmono :
      eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |gap θ ω|) ≤
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidDist pData n).nonneg ω
  have hunion :
      eventProb (iidDist pData n)
          (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        ∑ c ∈ C, eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
    eventProb_biUnion_le (iidDist pData n) C (fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|)
  have htail : ∀ c ∈ C,
      eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) ≤
        2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := fun c _ =>
    hoeffding_iid_two_sided pData (fun z => loss (condLawPW c z.1) z) hB (hLossBound c) (by omega) hε_pos
  have hR_step :
      eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|) ≤
        2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
    calc eventProb (iidDist pData n) (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|)
        ≤ eventProb (iidDist pData n)
            (C.biUnion fun c => Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) := hmono
      _ ≤ ∑ c ∈ C, eventProb (iidDist pData n) (Finset.univ.filter fun ω => ε / 2 ≤ |gap c ω|) :=
            hunion
      _ ≤ ∑ _c ∈ C, (2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2)))) := Finset.sum_le_sum htail
      _ = 2 * (C.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * B ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hexp_eq : (n : ℝ) * ε ^ 2 / (2 * B ^ 2) =
      16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ) := by
    have h := (theorem32_exponent_and_decay hn hγ0 hB
      (dEff := 0) (M := M) (by simp only [zero_mul]; have := Real.pi_pos; positivity)).1
    convert h using 1; ring
  rw [hexp_eq] at hR_step
  rw [hκ_eq_rpow]
  calc eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |R θ - Rn θ ω|)
      ≤ 2 * (C.card : ℝ) *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) := hR_step
    _ ≤ 2 * ((1 + 2 * (d : ℝ)) ^ d * (K : ℝ) ^ d *
          avgSqrtDetIntegral κ (piecewiseFisher hK FCell)) *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC_card (by norm_num))
            (le_of_lt (Real.exp_pos _))
    _ = 2 * ((1 + 2 * (d : ℝ)) ^ d * (K : ℝ) ^ d) *
          avgSqrtDetIntegral κ (piecewiseFisher hK FCell) *
          Real.exp (-(16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ))) := by ring

open Classical in
/-- **Remark B.7 (p. 19, c015)**: Mesh-fineness approximation and transfer from the discretized
model `M_Θ^{(K)}` back to the original smooth model `M_Θ`:
1. If `condLaw` is `M₁`-Lipschitz in `ℓ_∞` and `condLawPW` evaluates `condLaw` at the cell center
   `meshCenter K j` on cell `j`, then uniformly over `θ ∈ paramCube d`:
   `tvDist (condLaw θ x) (condLawPW θ x) ≤ M₁ / K`, `|R(θ) - R^{(K)}(θ)| ≤ M / K^α`,
   and `|R_n(θ) - R_n^{(K)}(θ)| ≤ M / K^α` (`M = M₁^α M₂`);
2. Generalization-bound transfer:
   `Pr(∃ θ ∈ [-1,1]^d, |R(θ) - R_n(θ)| ≥ ε + 2 M / K^α) ≤ Pr(∃ θ ∈ [-1,1]^d, |R^{(K)}(θ) - R_n^{(K)}(θ)| ≥ ε)`;
3. Small-ball-in-cell regime: `√(2 π log n / (γ n)) < 2 / K ↔ (K : ℝ) < √(2 γ n / (π log n))`. -/
theorem remarkB7_mesh_approximation_transfer {d K : ℕ} (hK : 1 ≤ K) {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (pData : FinDist (X × Y))
    (condLaw : (Fin d → ℝ) → X → FinDist Y)
    (loss : FinDist Y → X × Y → ℝ)
    {M₁ M₂ α : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hα0 : 0 < α)
    (hLip : ∀ θ₁ θ₂ x, ∀ r : ℝ, 0 ≤ r →
      (∀ i : Fin d, |θ₁ i - θ₂ i| ≤ r) → tvDist (condLaw θ₁ x) (condLaw θ₂ x) ≤ M₁ * r)
    (hHolder : ∀ q₁ q₂ z, |loss q₁ z - loss q₂ z| ≤ M₂ * (tvDist q₁ q₂) ^ α)
    {n : ℕ} (hn : 1 ≤ n) :
    let cellIdx : (Fin d → ℝ) → (Fin d → Fin K) :=
      fun θ i => ⟨min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)), by omega⟩
    let condLawPW : (Fin d → ℝ) → X → FinDist Y := fun θ => condLaw (meshCenter K (cellIdx θ))
    let M := M₁ ^ α * M₂
    let R : (Fin d → ℝ) → ℝ := fun θ => pData.expect (fun z => loss (condLaw θ z.1) z)
    let RPW : (Fin d → ℝ) → ℝ := fun θ => pData.expect (fun z => loss (condLawPW θ z.1) z)
    let Rn : (Fin d → ℝ) → (Fin n → X × Y) → ℝ :=
      fun θ ω => (1 / (n : ℝ)) * ∑ i : Fin n, loss (condLaw θ (ω i).1) (ω i)
    let RnPW : (Fin d → ℝ) → (Fin n → X × Y) → ℝ :=
      fun θ ω => (1 / (n : ℝ)) * ∑ i : Fin n, loss (condLawPW θ (ω i).1) (ω i)
    (∀ θ ∈ paramCube d, ∀ x : X, tvDist (condLaw θ x) (condLawPW θ x) ≤ M₁ / (K : ℝ)) ∧
    (∀ θ ∈ paramCube d, |R θ - RPW θ| ≤ M / (K : ℝ) ^ α) ∧
    (∀ θ ∈ paramCube d, ∀ ω : Fin n → X × Y, |Rn θ ω - RnPW θ ω| ≤ M / (K : ℝ) ^ α) ∧
    (∀ ε : ℝ,
      eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε + 2 * (M / (K : ℝ) ^ α) ≤ |R θ - Rn θ ω|) ≤
        eventProb (iidDist pData n)
          (Finset.univ.filter fun ω => ∃ θ ∈ paramCube d, ε ≤ |RPW θ - RnPW θ ω|)) ∧
    (∀ {γ : ℝ}, 0 < γ → 2 ≤ n →
      (Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) < 2 / (K : ℝ) ↔
        (K : ℝ) < Real.sqrt (2 * γ * (n : ℝ) / (Real.pi * Real.log (n : ℝ))))) := by
  intro cellIdx condLawPW M R RPW Rn RnPW
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hcenter_dist : ∀ θ ∈ paramCube d, ∀ i : Fin d,
      |θ i - meshCenter K (cellIdx θ) i| ≤ 1 / (K : ℝ) := by
    intro θ hθ i
    obtain ⟨j, hθj, hdist⟩ := paramCube_subset_meshCellIcc hK hθ
    -- Directly bound `|θ i - meshCenter K (cellIdx θ) i|` using the identical definition of `cellIdx`
    have h0 : 0 ≤ (θ i + 1) * (K : ℝ) / 2 := by
      have h1 : 0 ≤ θ i + 1 := by linarith [hθ.1 i]
      positivity
    have hhi : (θ i + 1) * (K : ℝ) / 2 ≤ (K : ℝ) := by have := hθ.2 i; nlinarith
    have hlo_fl : ((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) ≤
        (θ i + 1) * (K : ℝ) / 2 :=
      le_trans (by exact_mod_cast Nat.min_le_right _ _) (Nat.floor_le h0)
    have hhi_fl : (θ i + 1) * (K : ℝ) / 2 ≤
        ((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) + 1 := by
      by_cases hle : Nat.floor ((θ i + 1) * (K : ℝ) / 2) ≤ K - 1
      · rw [min_eq_right hle]; exact le_of_lt (Nat.lt_floor_add_one _)
      · rw [min_eq_left (by omega : K - 1 ≤ Nat.floor ((θ i + 1) * (K : ℝ) / 2))]
        have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub hK]; simp
        linarith
    have hlow : -1 + 2 * ((cellIdx θ i : ℕ) : ℝ) / (K : ℝ) ≤ θ i := by
      have hmul := mul_le_mul_of_nonneg_left hlo_fl (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hK_pos)
      have : 2 * ((θ i + 1) * (K : ℝ) / 2) / (K : ℝ) = θ i + 1 := by field_simp [ne_of_gt hK_pos]
      change -1 + 2 * ((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) / (K : ℝ) ≤ θ i
      linarith
    have hupp : θ i ≤ -1 + 2 * (((cellIdx θ i : ℕ) : ℝ) + 1) / (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hhi_fl (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hK_pos)
      have : 2 * ((θ i + 1) * (K : ℝ) / 2) / (K : ℝ) = θ i + 1 := by field_simp [ne_of_gt hK_pos]
      change θ i ≤ -1 + 2 * (((min (K - 1) (Nat.floor ((θ i + 1) * (K : ℝ) / 2)) : ℕ) : ℝ) + 1) / (K : ℝ)
      linarith
    unfold meshCenter
    rw [abs_le]
    have hsub1 : (-1 + 2 * ((cellIdx θ i : ℕ) : ℝ) / (K : ℝ)) -
        (-1 + (2 * ((cellIdx θ i : ℕ) : ℝ) + 1) / (K : ℝ)) = -(1 / (K : ℝ)) := by
      field_simp [ne_of_gt hK_pos]; ring
    have hsub2 : (-1 + 2 * (((cellIdx θ i : ℕ) : ℝ) + 1) / (K : ℝ)) -
        (-1 + (2 * ((cellIdx θ i : ℕ) : ℝ) + 1) / (K : ℝ)) = 1 / (K : ℝ) := by
      field_simp [ne_of_gt hK_pos]; ring
    exact ⟨by linarith, by linarith⟩
  have htv : ∀ θ ∈ paramCube d, ∀ x : X, tvDist (condLaw θ x) (condLawPW θ x) ≤ M₁ / (K : ℝ) := by
    intro θ hθ x
    have h := hLip θ (meshCenter K (cellIdx θ)) x (1 / (K : ℝ)) (by positivity) (hcenter_dist θ hθ)
    simpa [condLawPW, div_eq_mul_inv] using h
  have hpt : ∀ θ ∈ paramCube d, ∀ z : X × Y,
      |loss (condLaw θ z.1) z - loss (condLawPW θ z.1) z| ≤ M / (K : ℝ) ^ α := by
    intro θ hθ z
    calc |loss (condLaw θ z.1) z - loss (condLawPW θ z.1) z|
        ≤ M₂ * (tvDist (condLaw θ z.1) (condLawPW θ z.1)) ^ α := hHolder _ _ z
      _ ≤ M₂ * (M₁ / (K : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (tvDist_nonneg _ _) (htv θ hθ z.1) (le_of_lt hα0)) hM₂
      _ = M / (K : ℝ) ^ α := by
          rw [Real.div_rpow hM₁ (le_of_lt hK_pos)]; dsimp [M]; ring
  have hR_err : ∀ θ ∈ paramCube d, |R θ - RPW θ| ≤ M / (K : ℝ) ^ α := by
    intro θ hθ
    dsimp [R, RPW]; unfold expect
    rw [← Finset.sum_sub_distrib]
    calc |∑ z : X × Y, (pData.prob z * loss (condLaw θ z.1) z -
            pData.prob z * loss (condLawPW θ z.1) z)|
        ≤ ∑ z : X × Y, |pData.prob z * loss (condLaw θ z.1) z -
            pData.prob z * loss (condLawPW θ z.1) z| := Finset.abs_sum_le_sum_abs ..
      _ = ∑ z : X × Y, pData.prob z * |loss (condLaw θ z.1) z - loss (condLawPW θ z.1) z| :=
            Finset.sum_congr rfl fun z _ => by
              rw [← mul_sub, abs_mul, abs_of_nonneg (pData.nonneg z)]
      _ ≤ ∑ z : X × Y, pData.prob z * (M / (K : ℝ) ^ α) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt θ hθ z) (pData.nonneg z)
      _ = M / (K : ℝ) ^ α := by rw [← Finset.sum_mul, pData.sum_one, one_mul]
  have hRn_err : ∀ θ ∈ paramCube d, ∀ ω : Fin n → X × Y, |Rn θ ω - RnPW θ ω| ≤ M / (K : ℝ) ^ α := by
    intro θ hθ ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp [Rn, RnPW]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
    calc (1 / (n : ℝ)) * |∑ i : Fin n, (loss (condLaw θ (ω i).1) (ω i) -
            loss (condLawPW θ (ω i).1) (ω i))|
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |loss (condLaw θ (ω i).1) (ω i) -
            loss (condLawPW θ (ω i).1) (ω i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (M / (K : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt θ hθ (ω i)) (by positivity)
      _ = M / (K : ℝ) ^ α := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hn_pos]
  refine ⟨htv, hR_err, hRn_err, ?_, ?_⟩
  · intro ε
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (iidDist pData n).nonneg _)
    intro ω hω
    obtain ⟨θ, hθ, hge⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, hθ, ?_⟩
    have hsplit : R θ - Rn θ ω = (RPW θ - RnPW θ ω) + ((R θ - RPW θ) - (Rn θ ω - RnPW θ ω)) := by
      ring
    have htri : |R θ - Rn θ ω| ≤ |RPW θ - RnPW θ ω| + (|R θ - RPW θ| + |Rn θ ω - RnPW θ ω|) := by
      rw [hsplit]
      linarith [abs_add_le (RPW θ - RnPW θ ω) ((R θ - RPW θ) - (Rn θ ω - RnPW θ ω)),
        abs_sub (R θ - RPW θ) (Rn θ ω - RnPW θ ω)]
    linarith [hR_err θ hθ, hRn_err θ hθ ω]
  · intro γ hγ hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ))) < 2 / (K : ℝ) ↔
        2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)) < (2 / (K : ℝ)) ^ 2 := by
      constructor
      · intro h
        have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)))]) h
        rwa [Real.sq_sqrt (by positivity)] at hsq
      · intro h
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / (K : ℝ))]
        exact Real.sqrt_lt_sqrt (by positivity) h
    have h2 : (K : ℝ) < Real.sqrt (2 * γ * (n : ℝ) / (Real.pi * Real.log (n : ℝ))) ↔
        (K : ℝ) ^ 2 < 2 * γ * (n : ℝ) / (Real.pi * Real.log (n : ℝ)) := by
      constructor
      · intro h
        have hsq := sq_lt_sq' (by linarith) h
        rwa [Real.sq_sqrt (by positivity)] at hsq
      · intro h
        rw [← Real.sqrt_sq (le_of_lt hK_pos)]
        exact Real.sqrt_lt_sqrt (by positivity) h
    rw [h1, h2, div_pow, div_lt_div_iff₀ (by positivity) (by positivity),
      lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith

/-! ============================================================================================
    SECTION 5: Disjoint Source Errata Witness Suite (e001–e006)
    Strictly standalone counterexample/witness theorems for confirmed errors & domain slips
    in arXiv:2011.00027v1.
    ============================================================================================ -/

/-- **Source Erratum `e001` (Appendix A.1, p. 11, confirmed in metadata)**:
The printed `R_ZZ` index specification `(i, i + j)` for `i ∈ {1, …, S - 1}` and
`j ∈ {i + 1, …, S}` exceeds the `S`-qubit register `{1, …, S}` for every `S ≥ 2`: taking
`i = S - 1` and `j = S` yields `i + j = 2 S - 1 > S`. -/
theorem erratum_e001_appendixA1_rzz_index_out_of_bounds {S : ℕ} (hS : 2 ≤ S) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ S - 1 ∧ i + 1 ≤ j ∧ j ≤ S ∧ S < i + j :=
  ⟨S - 1, S, by omega, le_rfl, by omega, le_rfl, by omega⟩

/-- **Source Erratum `e002` (Appendix B.1 Lemma B.1 p. 12–13 & Lemma B.6 p. 18)**:
1. The printed ceiling step `⌈x⌉ ≤ √(1 + x²)` used in `∏ ⌈ε⁻¹ s_i⌉ ≤ √(∏ (1 + ε⁻² s_i²))`
   without a `√2` factor fails at `x = 3 / 2` (`√(1 + (3/2)²) = √(13/4) < 2 = ⌈3/2⌉`);
2. Equation (6)'s linear perturbation bound `|F̂(θ) - F̂(0)| ≤ c · Λ · |F̂(0)|` with a
   `Λ`-independent constant `c` fails for the `1 × 1` positive field `F̂(θ) = exp(Λ θ)` (which
   satisfies `|d/dθ log F̂(θ)| = Λ` everywhere on `[-1, 1]`, yet `F̂(1) - F̂(0) = exp(Λ) - 1`
   grows exponentially in `Λ`). -/
theorem erratum_e002_lemmaB1_ceil_le_sqrt_and_linear_log_deriv_false :
    (Real.sqrt (1 + ((3 : ℝ) / 2) ^ 2) < ((Nat.ceil ((3 : ℝ) / 2) : ℕ) : ℝ)) ∧
    (∀ c : ℝ, ∃ Λ : ℝ, 0 < Λ ∧
      (∀ θ : ℝ, |deriv (fun t : ℝ => Real.log (Real.exp (Λ * t))) θ| = Λ) ∧
      c * Λ * |Real.exp (Λ * 0)| < |Real.exp (Λ * 1) - Real.exp (Λ * 0)|) := by
  constructor
  · have hceil : Nat.ceil ((3 : ℝ) / 2) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
    rw [show ((2 : ℕ) : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · intro c
    set Λ : ℝ := max 1 (2 * |c| + 2)
    have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨Λ, hΛ_pos, ?_, ?_⟩
    · intro θ
      have heq : (fun t : ℝ => Real.log (Real.exp (Λ * t))) = fun t => Λ * t := by
        funext t; exact Real.log_exp _
      rw [heq]
      have hd : HasDerivAt (fun t : ℝ => Λ * t) Λ θ := by
        simpa using (hasDerivAt_id' θ).const_mul Λ
      rw [hd.deriv, abs_of_pos hΛ_pos]
    · simp only [mul_zero, Real.exp_zero, abs_one, mul_one]
      have hexp_ge : 1 + Λ + Λ ^ 2 / 2 ≤ Real.exp Λ := by
        have h := Real.sum_le_exp_of_nonneg (le_of_lt hΛ_pos) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hc_le : c ≤ |c| := le_abs_self c
      have hΛ_ge : 2 * |c| + 2 ≤ Λ := le_max_right _ _
      have hpos_diff : 0 ≤ Real.exp Λ - 1 := by nlinarith
      rw [abs_of_nonneg hpos_diff]
      nlinarith

/-- **Source Erratum `e003` (Appendix B.5 p. 17 & Lemma B.6 p. 18)**:
1. The printed step `⌈2 κ⁻¹ x⌉ ≤ 2 κ⁻¹ ⌈x⌉` in Lemma B.6 fails for every integer `κ ≥ 3` at `x = 1`
   (`(2 / κ) · ⌈1⌉ = 2 / κ < 1 = ⌈2 / κ⌉`);
2. A `d`-dimensional cube has `2 d` codimension-1 faces, NOT `2^d`: for every `d ≥ 3`,
   `2 * d < 2 ^ d` (disproving App. B.5's claim that splitting each sub-cube `G_i` by connecting
   its center to each face of `∂G_i` produces `2^d` simplices). -/
theorem erratum_e003_lemmaB6_ceil_pullout_and_cube_facets_false :
    (∀ κ : ℕ, 3 ≤ κ →
      ((2 : ℝ) / (κ : ℝ)) * ((Nat.ceil (1 : ℝ) : ℕ) : ℝ) <
        ((Nat.ceil (((2 : ℝ) / (κ : ℝ)) * (1 : ℝ)) : ℕ) : ℝ)) ∧
    (∀ d : ℕ, 3 ≤ d → 2 * d < 2 ^ d) := by
  constructor
  · intro κ hκ
    have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
    have hκ3 : (3 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have hlt1 : (2 : ℝ) / (κ : ℝ) < 1 := by rw [div_lt_one hκ_pos]; linarith
    have hpos : (0 : ℝ) < (2 : ℝ) / (κ : ℝ) := by positivity
    have hceil1 : Nat.ceil (1 : ℝ) = 1 := by simp
    have hceil2 : Nat.ceil (((2 : ℝ) / (κ : ℝ)) * (1 : ℝ)) = 1 := by
      rw [mul_one, Nat.ceil_eq_iff (by norm_num)]
      exact ⟨by simpa using hpos, by simpa using le_of_lt hlt1⟩
    rw [hceil1, hceil2]
    simpa using hlt1
  · intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        rw [pow_succ]
        omega

/-- **Source Erratum `e004` (Domain Singularity in Def. 3.1 / Thm. 3.2 / Lemma B.1 / Thm. B.5
and Eq. (13) `4 B²` denominator slip on p. 19)**:
1. At `n = 20` and `γ = 2 π log 20 / 20`, we have `γ ∈ (0, 1]` yet `fisherKappa γ 20 = 1`, so
   `log(fisherKappa γ 20) = 0` (division by zero in Eq. (2) despite `n > 1, γ ∈ (0, 1]`), and at
   `n = 2, γ = 1`, `fisherKappa 1 2 < 1` makes the rank-1 effective dimension strictly negative;
2. Substituting `ε = 4 M √(2 π log n / (γ n))` into Eq. (13)'s printed exponent `n ε² / (4 B²)`
   produces `8 M² π log n / (B² γ)`, strictly half of Eq. (14)'s `16 M² π log n / (B² γ)`! -/
theorem erratum_e004_domain_singularity_and_eq13_denom :
    (let γ₀ := 2 * Real.pi * Real.log (20 : ℝ) / 20
     0 < γ₀ ∧ γ₀ ≤ 1 ∧ fisherKappa γ₀ 20 = 1 ∧ Real.log (fisherKappa γ₀ 20) = 0) ∧
    (fisherKappa 1 (2 : ℝ) < 1 ∧
      effectiveDim (fisherKappa 1 (2 : ℝ)) (Real.sqrt (1 + fisherKappa 1 (2 : ℝ))) < 0) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {M γ B : ℝ}, 0 < M → 0 < γ → 0 < B →
      let ε := 4 * M * Real.sqrt (2 * Real.pi * Real.log (n : ℝ) / (γ * (n : ℝ)))
      (n : ℝ) * ε ^ 2 / (4 * B ^ 2) = 8 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ) ∧
      (n : ℝ) * ε ^ 2 / (4 * B ^ 2) < 16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ₀
    have hlog20_pos : 0 < Real.log (20 : ℝ) := Real.log_pos (by norm_num)
    have hlog20_lt : Real.log (20 : ℝ) < 3 := by
      have h20_lt : (20 : ℝ) < Real.exp 3 := by
        have h1 : (2.718 : ℝ) < Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
          simp [Finset.sum_range_succ, Nat.factorial] at this
          norm_num at this
          linarith
        have h3 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
          pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h3
        norm_num at h3
        linarith
      have := Real.log_lt_log (by norm_num) h20_lt
      simpa using this
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have hγ_pos : 0 < γ₀ := by dsimp [γ₀]; positivity
    have hγ_le1 : γ₀ ≤ 1 := by
      dsimp [γ₀]
      rw [div_le_one (by norm_num : (0 : ℝ) < 20)]
      nlinarith
    have hκ1 : fisherKappa γ₀ 20 = 1 := by
      unfold fisherKappa; dsimp [γ₀]
      field_simp [ne_of_gt hpi_pos, ne_of_gt hlog20_pos]
    exact ⟨hγ_pos, hγ_le1, hκ1, by rw [hκ1, Real.log_one]⟩
  · have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hl2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hκ_pos : 0 < fisherKappa 1 (2 : ℝ) := by unfold fisherKappa; positivity
    have hκ_lt1 : fisherKappa 1 (2 : ℝ) < 1 := by
      unfold fisherKappa
      rw [div_lt_one (by positivity)]
      nlinarith
    have hlog_neg : Real.log (fisherKappa 1 (2 : ℝ)) < 0 := Real.log_neg hκ_pos hκ_lt1
    have hnum_pos : 0 < 2 * Real.log (Real.sqrt (1 + fisherKappa 1 (2 : ℝ))) := by
      have hgt1 : 1 < Real.sqrt (1 + fisherKappa 1 (2 : ℝ)) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + fisherKappa 1 (2 : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have := Real.log_pos hgt1
      linarith
    exact ⟨hκ_lt1, div_neg_of_pos_of_neg hnum_pos hlog_neg⟩
  · intro n hn M γ B hM hγ hB ε
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hpi : 0 < Real.pi := Real.pi_pos
    have heq : (n : ℝ) * ε ^ 2 / (4 * B ^ 2) =
        8 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ) := by
      dsimp [ε]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hn0, ne_of_gt hγ, ne_of_gt hB]
      ring
    have hpos_half : 0 < 8 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ) := by positivity
    have hdouble : 16 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ) =
        2 * (8 * M ^ 2 * Real.pi * Real.log (n : ℝ) / (B ^ 2 * γ)) := by ring
    exact ⟨heq, by rw [heq, hdouble]; linarith⟩

/-- **Source Erratum `e005` (Lemma B.2 pp. 13–14 metric mismatch between Fisher `F̂` and `ℓ_∞`)**:
In `d = 2`, BOTH the rank-deficient normalized Fisher matrix `F̂₁ = diag(2, 0)` (trace `2 = d`)
AND the full-rank SPD constant normalized Fisher matrix `F̂₂ = diag(3/2, 1/2)` (trace `2 = d`,
`Λ = 0`) admit a parameter point `θ ∈ [-1, 1]^2` inside the `F̂`-ball of radius `r = 1/2` around
`0` whose `ℓ_∞` distance from `0` strictly exceeds `r = 1/2`. -/
theorem erratum_e005_lemmaB2_fisher_ball_not_linfty_ball :
    let F1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let F2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 : ℝ) / 2, (1 : ℝ) / 2]
    let θ1 : Fin 2 → ℝ := ![0, 1]
    let θ2 : Fin 2 → ℝ := ![0, (7 : ℝ) / 10]
    F1.trace = 2 ∧ F2.trace = 2 ∧
    θ1 ∈ paramCube 2 ∧ θ1 ⬝ᵥ (F1 *ᵥ θ1) ≤ ((1 : ℝ) / 2) ^ 2 ∧ (1 : ℝ) / 2 < |θ1 1| ∧
    θ2 ∈ paramCube 2 ∧ θ2 ⬝ᵥ (F2 *ᵥ θ2) ≤ ((1 : ℝ) / 2) ^ 2 ∧ (1 : ℝ) / 2 < |θ2 1| := by
  intro F1 F2 θ1 θ2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F1, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · simp [F2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  · refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [θ1]
  · simp [F1, θ1, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  · simp [θ1]; norm_num
  · refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [θ2] <;> norm_num
  · simp [F2, θ2, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; norm_num
  · simp [θ2]; norm_num

/-- **Source Erratum `e006` (Appendix B.3 p. 16 `det(κ F̂) = 0`, §3.4 p. 7 empirical-Fisher Jensen
gap, and Remark B.3 fn. 23 p. 15 missing absolute value on `log|t - s|`)**:
1. For a `2 × 2` rank-1 Fisher matrix `F̂ = diag(2, 0)` and any `κ > 0`, `det(κ • F̂) = 0` whereas
   `det(I_2 + κ • F̂) = 1 + 2 κ > 0` (App. B.3 p. 16 should use the pseudo-determinant `det^+`);
2. For `n = 2` samples with distinct scalar scores `a ≠ b`, the empirical Fisher diagonal
   `(a² + b²) / 2` strictly exceeds the squared empirical-risk gradient `((a + b) / 2)²` by
   `(a - b)² / 4 > 0` (§3.4 p. 7 conflates `(1/n) ∑ s_i s_iᵀ` with `((1/n) ∑ s_i)((1/n) ∑ s_i)ᵀ`);
3. At `t = exp(-1), s = 0` (`|t - s| = exp(-1)`), Remark B.3 fn. 23's printed RHS
   `|t - s| * log(|t - s|)` equals `-exp(-1) < 0 < exp(-1) = |t log t - s log s|`. -/
theorem erratum_e006_appendixB3_det_zero_sec34_jensen_remarkB3_sign :
    (∀ κ : ℝ, 0 < κ →
      let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
      (κ • F).det = 0 ∧ (1 + κ • F).det = 1 + 2 * κ) ∧
    (∀ a b : ℝ, a ≠ b →
      ((a + b) / 2) ^ 2 < (a ^ 2 + b ^ 2) / 2 ∧
      (a ^ 2 + b ^ 2) / 2 - ((a + b) / 2) ^ 2 = (a - b) ^ 2 / 4) ∧
    (let t := Real.exp (-1)
     let s := (0 : ℝ)
     |t - s| = Real.exp (-1) ∧
     |t - s| * Real.log |t - s| < 0 ∧
     0 < |t * Real.log t - s * Real.log s|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ _ F
    constructor
    · rw [Matrix.det_smul, Fintype.card_fin]
      simp [F, Matrix.det_diagonal, Fin.prod_univ_two]
    · have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) + κ • F = Matrix.diagonal ![1 + 2 * κ, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [F]
        ring
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
  · intro a b hab
    have hdiff : (a ^ 2 + b ^ 2) / 2 - ((a + b) / 2) ^ 2 = (a - b) ^ 2 / 4 := by ring
    have hpos : 0 < (a - b) ^ 2 / 4 := by
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
      have : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero hne
      linarith
    exact ⟨by linarith, hdiff⟩
  · intro t s
    have ht_pos : 0 < t := Real.exp_pos (-1)
    have habs : |t - s| = Real.exp (-1) := by dsimp [t, s]; rw [sub_zero, abs_of_pos ht_pos]
    refine ⟨habs, ?_, ?_⟩
    · rw [habs, Real.log_exp]; linarith
    · dsimp [t, s]
      rw [Real.log_exp, zero_mul, sub_zero, mul_neg_one, abs_neg, abs_of_pos ht_pos]
      exact ht_pos

end QatlibQuantumMachineLearning.Papers.PowerQnn20
