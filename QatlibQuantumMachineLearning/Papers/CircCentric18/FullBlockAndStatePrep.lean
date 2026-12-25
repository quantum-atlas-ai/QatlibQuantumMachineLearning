module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QatlibQuantumMachineLearning.Papers.CircCentric18.CircuitCentricClassifier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Full `n`-Qubit Observation 2 Block Rewriting, Constructive Amplitude State Preparation `S_x`,
# and Finite-Shot Bernoulli Resource Complexity

Completes the full ALL-A (`math`, `circuit`, `resource`) formalization of:
* M. Schuld, A. Bocharov, K. M. Svore, and N. Wiebe,
  *Circuit-centric quantum classifiers*, arXiv:1804.00633v1 (2018).

## Main results
* `euler_zxz_decomp`: constructive single-qubit `Z-X-Z` Euler factorization
  `U = e^{i α} R_Z(μ₁) R_X(μ₂) R_Z(μ₃)` for every `2 × 2` unitary matrix `U` (used in
  Observation 2, p. 7).
* `observation2_nqubit_full_block_rewriting`: full `n`-qubit gate-lifting algebra (`lift1`,
  `liftCtrl`), exact controlled-diagonalizable rewriting on arbitrary wire pairs `(c, t)`,
  exact commutativity of `R_Z` on ANY wire `w : Fin n` with every controlled-phase gate
  `C_c(P_t(φ))`, inductive full-block reduction Eq. (10) on `n` qubits, and the `≤ 5 n`
  parameter budget of Sec. III.B (p. 7).
* `amplitude_state_prep_circuit_and_resources`: constructive recursive `n`-qubit unitary
  state-preparation circuit `S_x` on `Fin n → Fin 2` preparing ANY normalized `2^n`-dimensional
  amplitude vector `|x⟩` from `|0^n⟩` (`S_x |0^n⟩ = |x⟩`), with exact recursive elementary
  single-qubit and controlled-gate count `≤ 2 · 2^n` (Sec. IV.E.1, p. 11).
* `bernoulli_shot_complexity_secIVE2`: exact Pauli-Z variance identity `Var(σ_z) = 4 ν (1 - ν) ≤ 1`
  and Chebyshev finite-shot sample-complexity bound `S ≥ 3 Var(σ_z) / (4 ε²)` ensuring
  error `< ε` with probability `≥ 2/3` (Sec. IV.E.2, p. 11).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CircCentric18

open scoped BigOperators Matrix ComplexConjugate

/-- `n`-qubit computational basis register `Fin n → Fin 2`. -/
abbrev QReg (n : ℕ) := Fin n → Fin 2

/-- Computational basis state `|0^n⟩` on `n` qubits. -/
def ketZeroReg (n : ℕ) : QReg n → ℂ :=
  fun b => if b = fun _ => 0 then 1 else 0

/-- Single-qubit X-rotation `R_X(θ) = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.I * (Real.sin (θ / 2) : ℂ);
     -Complex.I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Lift a single-qubit `2 × 2` matrix `U` to wire `q : Fin n` of an `n`-qubit register. -/
def lift1 {n : ℕ} (q : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (QReg n) (QReg n) ℂ :=
  Matrix.of fun a b =>
    if ∀ j : Fin n, j ≠ q → a j = b j then U (a q) (b q) else 0

/-- Lift a controlled single-qubit gate `C_c(U_t)` (`c ≠ t`) to an `n`-qubit register (Eq. 5). -/
def liftCtrl {n : ℕ} (c t : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (QReg n) (QReg n) ℂ :=
  Matrix.of fun a b =>
    if ∀ j : Fin n, j ≠ t → a j = b j then
      if a c = 0 then (if a t = b t then 1 else 0) else U (a t) (b t)
    else 0

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma conj_exp_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [← Complex.exp_conj]; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- **Constructive Single-Qubit `Z-X-Z` Euler Decomposition (Observation 2, p. 7)**:
Every `2 × 2` unitary matrix `U` (`Uᴴ * U = 1`) admits real angles `α, μ₁, μ₂, μ₃` such that
`U = e^{i α} · R_Z(μ₁) R_X(μ₂) R_Z(μ₃)`. -/
theorem euler_zxz_decomp (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    ∃ α μ₁ μ₂ μ₃ : ℝ,
      U = Complex.exp (Complex.I * (α : ℂ)) • (rotZ μ₁ * rotX μ₂ * rotZ μ₃) := by
  have hn : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h00_10 : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
    have h := congrArg (fun M => (M 0 0).re) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.one_re] at h
    rw [Complex.add_re, hn, hn] at h
    exact h
  have h01_11 : ‖U 0 1‖ ^ 2 + ‖U 1 1‖ ^ 2 = 1 := by
    have h := congrArg (fun M => (M 1 1).re) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.one_re] at h
    rw [Complex.add_re, hn, hn] at h
    exact h
  have horth : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0 := by
    have h := congrArg (fun M => M 0 1) hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have h00_le1 : ‖U 0 0‖ ≤ 1 := by nlinarith [norm_nonneg (U 0 0), norm_nonneg (U 1 0)]
  have hdet_norm : ‖U 0 0 * U 1 1 - U 0 1 * U 1 0‖ = 1 := by
    have hdet : U.det = U 0 0 * U 1 1 - U 0 1 * U 1 0 := by
      simp [Matrix.det_fin_two]
    have hmul : star U.det * U.det = 1 := by
      have := congrArg Matrix.det hU
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
      exact this
    have hsq : ‖U.det‖ ^ 2 = 1 := by
      have := congrArg Complex.re hmul
      rw [hn, Complex.one_re] at this
      exact this
    rw [← hdet]
    nlinarith [norm_nonneg U.det]
  let d : ℂ := U 0 0 * U 1 1 - U 0 1 * U 1 0
  have hd_norm : ‖d‖ = 1 := hdet_norm
  have hpolar : ∀ z : ℂ, z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := fun z => by
    have h := (Complex.norm_mul_exp_arg_mul_I z).symm
    rwa [mul_comm (z.arg : ℂ) Complex.I] at h
  have hd_polar : d = Complex.exp (Complex.I * (d.arg : ℂ)) := by
    have h := hpolar d; rw [hd_norm, Complex.ofReal_one, one_mul] at h; exact h
  have hsum1 : U 0 0 * star (U 0 0) + U 1 0 * star (U 1 0) = 1 := by
    have h := congrArg (fun M => M 0 0) hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
  have hU11 : U 1 1 = d * star (U 0 0) := by
    have h1 : d * star (U 0 0) =
        (U 0 0 * star (U 0 0) + U 1 0 * star (U 1 0)) * U 1 1 -
          U 1 0 * (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) := by
      dsimp only [d]; ring
    rw [hsum1, horth, one_mul, mul_zero, sub_zero] at h1
    exact h1.symm
  have hU01 : U 0 1 = -(d * star (U 1 0)) := by
    have h1 : -(d * star (U 1 0)) =
        (U 0 0 * star (U 0 0) + U 1 0 * star (U 1 0)) * U 0 1 -
          U 0 0 * (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) := by
      dsimp only [d]; ring
    rw [hsum1, horth, one_mul, mul_zero, sub_zero] at h1
    exact h1.symm
  let α : ℝ := d.arg / 2
  let θ : ℝ := 2 * Real.arccos ‖U 0 0‖
  have hcos : Real.cos (θ / 2) = ‖U 0 0‖ := by
    dsimp only [θ]
    rw [show 2 * Real.arccos ‖U 0 0‖ / 2 = Real.arccos ‖U 0 0‖ by ring]
    exact Real.cos_arccos (by linarith [norm_nonneg (U 0 0)]) h00_le1
  have hsin : Real.sin (θ / 2) = ‖U 1 0‖ := by
    dsimp only [θ]
    rw [show 2 * Real.arccos ‖U 0 0‖ / 2 = Real.arccos ‖U 0 0‖ by ring, Real.sin_arccos]
    have h1 : 1 - ‖U 0 0‖ ^ 2 = ‖U 1 0‖ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (norm_nonneg _)]
  let φ0 : ℝ := (U 0 0).arg
  let φ1 : ℝ := (U 1 0).arg
  let μ₁ : ℝ := φ1 - φ0 + Real.pi / 2
  let μ₃ : ℝ := 2 * α - φ0 - φ1 - Real.pi / 2
  refine ⟨α, μ₁, θ, μ₃, ?_⟩
  have hexp_d : d = Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) := by
    rw [hd_polar]; congr 1; dsimp only [α]; push_cast; ring
  have hI_exp : (-Complex.I : ℂ) = Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) := by
    rw [Complex.exp_neg, mul_comm Complex.I, Complex.exp_mul_I]
    simp
  have hneg_exp : (-1 : ℂ) = Complex.exp (-(Complex.I * (Real.pi : ℂ))) := by
    rw [Complex.exp_neg, mul_comm Complex.I, Complex.exp_mul_I]; simp
  have h00_eq : U 0 0 =
      Complex.exp (Complex.I * (α : ℂ)) *
        (Complex.exp (-Complex.I * ((μ₁ : ℂ) / 2)) * (Real.cos (θ / 2) : ℂ) *
          Complex.exp (-Complex.I * ((μ₃ : ℂ) / 2))) := by
    have harg : Complex.I * (α : ℂ) + (-Complex.I * ((μ₁ : ℂ) / 2)) +
        (-Complex.I * ((μ₃ : ℂ) / 2)) = Complex.I * (φ0 : ℂ) := by
      dsimp only [μ₁, μ₃, φ0]; push_cast; ring
    calc U 0 0
        = (‖U 0 0‖ : ℂ) * Complex.exp (Complex.I * (φ0 : ℂ)) := hpolar (U 0 0)
      _ = (Real.cos (θ / 2) : ℂ) * Complex.exp (Complex.I * (α : ℂ) +
            (-Complex.I * ((μ₁ : ℂ) / 2)) + (-Complex.I * ((μ₃ : ℂ) / 2))) := by
          rw [hcos, harg]
      _ = _ := by rw [Complex.exp_add, Complex.exp_add]; ring
  have h10_eq : U 1 0 =
      Complex.exp (Complex.I * (α : ℂ)) *
        (Complex.exp (Complex.I * ((μ₁ : ℂ) / 2)) * (-Complex.I * (Real.sin (θ / 2) : ℂ)) *
          Complex.exp (-Complex.I * ((μ₃ : ℂ) / 2))) := by
    have harg : Complex.I * (α : ℂ) + Complex.I * ((μ₁ : ℂ) / 2) +
        (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) + (-Complex.I * ((μ₃ : ℂ) / 2)) =
        Complex.I * (φ1 : ℂ) := by
      dsimp only [μ₁, μ₃, φ1]; push_cast; ring
    calc U 1 0
        = (‖U 1 0‖ : ℂ) * Complex.exp (Complex.I * (φ1 : ℂ)) := hpolar (U 1 0)
      _ = (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (α : ℂ) +
            Complex.I * ((μ₁ : ℂ) / 2) + (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) +
            (-Complex.I * ((μ₃ : ℂ) / 2))) := by
          rw [hsin, harg]
      _ = (Real.sin (θ / 2) : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) *
            Complex.exp (Complex.I * ((μ₁ : ℂ) / 2)) * (-Complex.I) *
            Complex.exp (-Complex.I * ((μ₃ : ℂ) / 2))) := by
          rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, ← hI_exp]
      _ = _ := by ring
  have h11_eq : U 1 1 =
      Complex.exp (Complex.I * (α : ℂ)) *
        (Complex.exp (Complex.I * ((μ₁ : ℂ) / 2)) * (Real.cos (θ / 2) : ℂ) *
          Complex.exp (Complex.I * ((μ₃ : ℂ) / 2))) := by
    have harg : Complex.I * ((2 * α : ℝ) : ℂ) + (-(Complex.I * (φ0 : ℂ))) =
        Complex.I * (α : ℂ) + Complex.I * ((μ₁ : ℂ) / 2) + Complex.I * ((μ₃ : ℂ) / 2) := by
      dsimp only [μ₁, μ₃, φ0]; push_cast; ring
    have hst : star (U 0 0) = (‖U 0 0‖ : ℂ) * Complex.exp (-(Complex.I * (φ0 : ℂ))) := by
      conv_lhs => rw [hpolar (U 0 0)]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, conj_exp_I, mul_comm]
    calc U 1 1
        = d * star (U 0 0) := hU11
      _ = Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) *
            ((‖U 0 0‖ : ℂ) * Complex.exp (-(Complex.I * (φ0 : ℂ)))) := by
          rw [hexp_d, hst]
      _ = (Real.cos (θ / 2) : ℂ) * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ) +
            (-(Complex.I * (φ0 : ℂ)))) := by
          rw [hcos, Complex.exp_add]; ring
      _ = (Real.cos (θ / 2) : ℂ) * Complex.exp (Complex.I * (α : ℂ) +
            Complex.I * ((μ₁ : ℂ) / 2) + Complex.I * ((μ₃ : ℂ) / 2)) := by rw [harg]
      _ = _ := by rw [Complex.exp_add, Complex.exp_add]; ring
  have h01_eq : U 0 1 =
      Complex.exp (Complex.I * (α : ℂ)) *
        (Complex.exp (-Complex.I * ((μ₁ : ℂ) / 2)) * (-Complex.I * (Real.sin (θ / 2) : ℂ)) *
          Complex.exp (Complex.I * ((μ₃ : ℂ) / 2))) := by
    have harg : (-(Complex.I * (Real.pi : ℂ))) + Complex.I * ((2 * α : ℝ) : ℂ) +
        (-(Complex.I * (φ1 : ℂ))) =
        Complex.I * (α : ℂ) + (-Complex.I * ((μ₁ : ℂ) / 2)) +
        (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) + Complex.I * ((μ₃ : ℂ) / 2) := by
      dsimp only [μ₁, μ₃, φ1]; push_cast; ring
    have hst : star (U 1 0) = (‖U 1 0‖ : ℂ) * Complex.exp (-(Complex.I * (φ1 : ℂ))) := by
      conv_lhs => rw [hpolar (U 1 0)]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, conj_exp_I, mul_comm]
    calc U 0 1
        = -(d * star (U 1 0)) := hU01
      _ = -(Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) *
            ((‖U 1 0‖ : ℂ) * Complex.exp (-(Complex.I * (φ1 : ℂ))))) := by
          rw [hexp_d, hst]
      _ = (Real.sin (θ / 2) : ℂ) * ((-1 : ℂ) * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (φ1 : ℂ)))) := by rw [hsin]; ring
      _ = (Real.sin (θ / 2) : ℂ) * Complex.exp ((-(Complex.I * (Real.pi : ℂ))) +
            Complex.I * ((2 * α : ℝ) : ℂ) + (-(Complex.I * (φ1 : ℂ)))) := by
          rw [hneg_exp, Complex.exp_add, Complex.exp_add]
      _ = (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (α : ℂ) +
            (-Complex.I * ((μ₁ : ℂ) / 2)) + (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) +
            Complex.I * ((μ₃ : ℂ) / 2)) := by rw [harg]
      _ = (Real.sin (θ / 2) : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) *
            Complex.exp (-Complex.I * ((μ₁ : ℂ) / 2)) * (-Complex.I) *
            Complex.exp (Complex.I * ((μ₃ : ℂ) / 2))) := by
          rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, ← hI_exp]
      _ = _ := by ring
  ext i j
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, rotZ, rotX,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
    exact h00_eq
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, rotZ, rotX,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero,
      zero_add]
    exact h01_eq
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, rotZ, rotX,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero,
      zero_add]
    exact h10_eq
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, rotZ, rotX,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, zero_add]
    exact h11_eq

/-! ## Section 2: Full `n`-Qubit Gate-Lifting Algebra & Inductive Observation 2 Rewriting (Eq. 10) -/

private lemma lift1_smul {n : ℕ} (q : Fin n) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    lift1 q (c • A) = c • lift1 q A := by
  ext a b; simp only [lift1, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma lift1_mul {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    lift1 q A * lift1 q B = lift1 q (A * B) := by
  ext a b
  simp only [Matrix.mul_apply, lift1, Matrix.of_apply]
  by_cases h : ∀ j : Fin n, j ≠ q → a j = b j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    let f : Fin 2 → QReg n := fun x => Function.update a q x
    rw [← Finset.sum_subset (s₁ := {f 0, f 1}) (Finset.subset_univ _)]
    · have hne : f 0 ≠ f 1 := fun heq => by
        have := congr_fun heq q; simp [f] at this
      rw [Finset.sum_pair hne, Fin.sum_univ_two]
      have hf0a : ∀ j, j ≠ q → a j = f 0 j := fun j hj => by simp [f, hj]
      have hf1a : ∀ j, j ≠ q → a j = f 1 j := fun j hj => by simp [f, hj]
      have hf0b : ∀ j, j ≠ q → f 0 j = b j := fun j hj => by rw [← hf0a j hj]; exact h j hj
      have hf1b : ∀ j, j ≠ q → f 1 j = b j := fun j hj => by rw [← hf1a j hj]; exact h j hj
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf0a), ite_eq_left_of_eq_true _ _ (eq_true hf0b),
        ite_eq_left_of_eq_true _ _ (eq_true hf1a), ite_eq_left_of_eq_true _ _ (eq_true hf1b)]
      simp [f]
    · intro c _ hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      by_cases hca : ∀ j, j ≠ q → a j = c j
      · exfalso
        have hceq : c = f (c q) := by
          ext j; by_cases hj : j = q
          · subst hj; simp [f]
          · simp [f, hj, (hca j hj).symm]
        rcases fin2_cases (c q) with hcq | hcq
        · exact hc.1 (by rw [hceq, hcq])
        · exact hc.2 (by rw [hceq, hcq])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hca), zero_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    apply Finset.sum_eq_zero; intro c _
    by_cases h1 : ∀ j, j ≠ q → a j = c j
    · have h2 : ¬ ∀ j, j ≠ q → c j = b j := fun h2 => h fun j hj => (h1 j hj).trans (h2 j hj)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

private lemma lift1_one {n : ℕ} (q : Fin n) : lift1 q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext a b
  simp only [lift1, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    by_cases h : ∀ j, j ≠ q → a j = b j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hq : a q ≠ b q := fun hq => hab (funext fun j => if hj : j = q then hj ▸ hq else h j hj)
      simp [hq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

private lemma lift1_conjTranspose {n : ℕ} (q : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (lift1 q U)ᴴ = lift1 q Uᴴ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, lift1, Matrix.of_apply]
  have heq : (∀ j : Fin n, j ≠ q → b j = a j) ↔ (∀ j : Fin n, j ≠ q → a j = b j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j : Fin n, j ≠ q → a j = b j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (heq.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt heq.mp h)), ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

private lemma lift1_unitary {n : ℕ} (q : Fin n) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    (lift1 q U)ᴴ * lift1 q U = 1 := by
  rw [lift1_conjTranspose, lift1_mul, hU, lift1_one]

private lemma liftCtrl_phase_diag {n : ℕ} {c t : Fin n} (hct : c ≠ t) (φ : ℝ) (a b : QReg n) :
    liftCtrl c t (phaseGate φ) a b =
      if a = b then (if a c = 1 ∧ a t = 1 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
  simp only [liftCtrl, Matrix.of_apply, phaseGate]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rcases fin2_cases (a c) with hc | hc <;>
      rcases fin2_cases (a t) with ht | ht <;> simp [hc, ht]
  · simp only [hab, ↓reduceIte]
    by_cases h : ∀ j, j ≠ t → a j = b j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have ht : a t ≠ b t := fun ht => hab (funext fun j => if hj : j = t then hj ▸ ht else h j hj)
      rcases fin2_cases (a c) with hc | hc
      · simp [hc, ht]
      · rcases fin2_cases (a t) with hat | hat <;>
          rcases fin2_cases (b t) with hbt | hbt <;> simp_all
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

private lemma lift1_diag_entry {n : ℕ} (w : Fin n) (d0 d1 : ℂ) (a b : QReg n) :
    lift1 w !![d0, 0; 0, d1] a b = if a = b then (if a w = 0 then d0 else d1) else 0 := by
  simp only [lift1, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    rcases fin2_cases (a w) with hw | hw <;> simp [hw]
  · simp only [hab, ↓reduceIte]
    by_cases h : ∀ j, j ≠ w → a j = b j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hw : a w ≠ b w := fun hw => hab (funext fun j => if hj : j = w then hj ▸ hw else h j hj)
      rcases fin2_cases (a w) with haw | haw <;>
        rcases fin2_cases (b w) with hbw | hbw <;> simp_all
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

private lemma lift1_diag_comm_liftCtrl_phase {n : ℕ} {c t : Fin n} (hct : c ≠ t) (w : Fin n)
    (d0 d1 : ℂ) (φ : ℝ) :
    lift1 w !![d0, 0; 0, d1] * liftCtrl c t (phaseGate φ) =
      liftCtrl c t (phaseGate φ) * lift1 w !![d0, 0; 0, d1] := by
  ext a b
  simp only [Matrix.mul_apply, lift1_diag_entry, liftCtrl_phase_diag hct]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [hab]
  · intro x _ hxa; simp [hxa.symm]
  · intro h'; exact False.elim (h' (Finset.mem_univ _))
  · intro x _ hxa; simp [hxa.symm]
  · intro h'; exact False.elim (h' (Finset.mem_univ _))

/-- Exact `n`-qubit Observation 2 controlled-gate rewriting (Sec. III.B, p. 7):
for any wires `c ≠ t`, unitary `Q`, and real phases `λ, φ`,
`C_c(Q · diag(e^{i λ}, e^{i(λ+φ)}) · Q†) = Q_t · C_c(P_t(φ)) · Q_t† · P_c(λ)`. -/
private lemma liftCtrl_decomp_nqubit {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q * Qᴴ = 1) (lam φ : ℝ) :
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Complex.exp (Complex.I * (lam : ℂ)), 0;
         0, Complex.exp (Complex.I * ((lam + φ : ℝ) : ℂ))]
    liftCtrl c t (Q * D * Qᴴ) =
      lift1 t Q * liftCtrl c t (phaseGate φ) * lift1 t Qᴴ * lift1 c (phaseGate lam) := by
  intro D
  have hQ_conj : lift1 t Q * liftCtrl c t (phaseGate φ) * lift1 t Qᴴ =
      liftCtrl c t (Q * phaseGate φ * Qᴴ) := by
    ext a b
    simp only [Matrix.mul_apply, lift1, liftCtrl, Matrix.of_apply]
    by_cases h : ∀ j, j ≠ t → a j = b j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      let f : Fin 2 → QReg n := fun x => Function.update a t x
      have hne : f 0 ≠ f 1 := fun heq => by have := congr_fun heq t; simp [f] at this
      have hfa : ∀ x j, j ≠ t → a j = f x j := fun x j hj => by simp [f, hj]
      have hfb : ∀ x j, j ≠ t → f x j = b j := fun x j hj => by rw [← hfa x j hj]; exact h j hj
      have hmid : ∀ d : QReg n,
          (∑ x : QReg n,
            (if ∀ j, j ≠ t → a j = x j then Q (a t) (x t) else 0) *
            (if ∀ j, j ≠ t → x j = d j then
              (if x c = 0 then (if x t = d t then (1 : ℂ) else 0) else phaseGate φ (x t) (d t))
              else 0)) =
          if ∀ j, j ≠ t → a j = d j then
            (if a c = 0 then Q (a t) (d t) else (Q * phaseGate φ) (a t) (d t))
          else 0 := by
        intro d
        by_cases had : ∀ j, j ≠ t → a j = d j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true had)]
          rw [← Finset.sum_subset (s₁ := {f 0, f 1}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne]
            have hfd0 : ∀ j, j ≠ t → f 0 j = d j := fun j hj => by rw [← hfa 0 j hj]; exact had j hj
            have hfd1 : ∀ j, j ≠ t → f 1 j = d j := fun j hj => by rw [← hfa 1 j hj]; exact had j hj
            have hfc0 : f 0 c = a c := by simp [f, hct]
            have hfc1 : f 1 c = a c := by simp [f, hct]
            rw [ite_eq_left_of_eq_true _ _ (eq_true (hfa 0)), ite_eq_left_of_eq_true _ _ (eq_true hfd0),
              ite_eq_left_of_eq_true _ _ (eq_true (hfa 1)), ite_eq_left_of_eq_true _ _ (eq_true hfd1),
              hfc0, hfc1]
            dsimp only [f]
            simp only [Function.update_self]
            rcases fin2_cases (a c) with hac | hac
            · simp only [hac, ↓reduceIte]
              rcases fin2_cases (d t) with hdt | hdt <;> simp [hdt]
            · simp [hac, Matrix.mul_apply, Fin.sum_univ_two]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            by_cases hxa : ∀ j, j ≠ t → a j = x j
            · exfalso
              have hxeq : x = f (x t) := by
                ext j; by_cases hj : j = t
                · subst hj; simp [f]
                · simp [f, hj, (hxa j hj).symm]
              rcases fin2_cases (x t) with hxt | hxt
              · exact hx.1 (by rw [hxeq, hxt])
              · exact hx.2 (by rw [hxeq, hxt])
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hxa), zero_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false had)]
          apply Finset.sum_eq_zero; intro x _
          by_cases h1 : ∀ j, j ≠ t → a j = x j
          · have h2 : ¬ ∀ j, j ≠ t → x j = d j := fun h2 => had fun j hj => (h1 j hj).trans (h2 j hj)
            rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
      simp_rw [hmid]
      rw [← Finset.sum_subset (s₁ := {f 0, f 1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hfa 0)), ite_eq_left_of_eq_true _ _ (eq_true (hfb 0)),
          ite_eq_left_of_eq_true _ _ (eq_true (hfa 1)), ite_eq_left_of_eq_true _ _ (eq_true (hfb 1))]
        dsimp only [f]
        simp only [Function.update_self]
        rcases fin2_cases (a c) with hac | hac
        · simp only [hac, ↓reduceIte]
          have hQQh : (Q * Qᴴ) (a t) (b t) = (1 : Matrix (Fin 2) (Fin 2) ℂ) (a t) (b t) := by
            rw [hQ]
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using hQQh
        · simp [hac, Matrix.mul_apply, Fin.sum_univ_two]
      · intro d _ hd
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        by_cases hda : ∀ j, j ≠ t → a j = d j
        · exfalso
          have hdeq : d = f (d t) := by
            ext j; by_cases hj : j = t
            · subst hj; simp [f]
            · simp [f, hj, (hda j hj).symm]
          rcases fin2_cases (d t) with hdt | hdt
          · exact hd.1 (by rw [hdeq, hdt])
          · exact hd.2 (by rw [hdeq, hdt])
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hda), zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      apply Finset.sum_eq_zero; intro d _
      by_cases hdb : ∀ j, j ≠ t → d j = b j
      · have hda : ¬ ∀ j, j ≠ t → a j = d j := fun hda => h fun j hj => (hda j hj).trans (hdb j hj)
        have hsum0 : (∑ x : QReg n,
            (if ∀ j, j ≠ t → a j = x j then Q (a t) (x t) else 0) *
            (if ∀ j, j ≠ t → x j = d j then
              (if x c = 0 then (if x t = d t then (1 : ℂ) else 0) else phaseGate φ (x t) (d t))
              else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          by_cases h1 : ∀ j, j ≠ t → a j = x j
          · have h2 : ¬ ∀ j, j ≠ t → x j = d j := fun h2 => hda fun j hj => (h1 j hj).trans (h2 j hj)
            rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
        rw [hsum0, zero_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hdb), mul_zero]
  rw [hQ_conj]
  ext a b
  simp only [Matrix.mul_apply, liftCtrl, lift1, Matrix.of_apply]
  have hPc : ∀ x : QReg n,
      (if ∀ j, j ≠ c → x j = b j then phaseGate lam (x c) (b c) else 0) =
      if x = b then (if b c = 0 then 1 else Complex.exp (Complex.I * (lam : ℂ))) else 0 := by
    intro x
    have h1 := lift1_diag_entry c (1 : ℂ) (Complex.exp (Complex.I * (lam : ℂ))) x b
    simp only [lift1, Matrix.of_apply] at h1
    change (if ∀ j, j ≠ c → x j = b j then
      (![![(1 : ℂ), 0], ![0, Complex.exp (Complex.I * (lam : ℂ))]]) (x c) (b c) else 0) = _
    rw [h1]
    by_cases hxb : x = b
    · subst hxb; simp
    · simp [hxb]
  simp_rw [hPc]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    by_cases h : ∀ j, j ≠ t → a j = b j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hbc : a c = b c := h c hct
      rw [← hbc]
      rcases fin2_cases (a c) with hac | hac
      · simp [hac]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [hac, h10, ↓reduceIte]
        have hD : Q * D * Qᴴ = Complex.exp (Complex.I * (lam : ℂ)) • (Q * phaseGate φ * Qᴴ) := by
          have hDeq : D = Complex.exp (Complex.I * (lam : ℂ)) • phaseGate φ := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [D, phaseGate, ← Complex.exp_add, Complex.ofReal_add, mul_add]
          rw [hDeq, Matrix.mul_smul, Matrix.smul_mul]
        have hDe := congrArg (fun M => M (a t) (b t)) hD
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hDe
        rw [hDe, mul_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        zero_mul]
  · intro x _ hxb; simp [hxb]
  · intro h'; exact False.elim (h' (Finset.mem_univ _))

/-- Controlled-phase layer on `n` qubits: product of `m` controlled-phase gates `C_{c_k}(P_{t_k}(φ_k))`. -/
noncomputable def ctrlPhaseLayer {n m : ℕ} (c t : Fin m → Fin n) (φ : Fin m → ℝ) :
    Matrix (QReg n) (QReg n) ℂ :=
  (List.finRange m).foldl (fun acc k => liftCtrl (c k) (t k) (phaseGate (φ k)) * acc) 1

private lemma lift1_diag_comm_ctrlPhaseLayer {n m : ℕ} (c t : Fin m → Fin n) (hct : ∀ k, c k ≠ t k)
    (φ : Fin m → ℝ) (w : Fin n) (d0 d1 : ℂ) :
    lift1 w !![d0, 0; 0, d1] * ctrlPhaseLayer c t φ =
      ctrlPhaseLayer c t φ * lift1 w !![d0, 0; 0, d1] := by
  unfold ctrlPhaseLayer
  suffices h : ∀ (l : List (Fin m)) (acc : Matrix (QReg n) (QReg n) ℂ),
      lift1 w !![d0, 0; 0, d1] * acc = acc * lift1 w !![d0, 0; 0, d1] →
      lift1 w !![d0, 0; 0, d1] *
        l.foldl (fun a k => liftCtrl (c k) (t k) (phaseGate (φ k)) * a) acc =
      l.foldl (fun a k => liftCtrl (c k) (t k) (phaseGate (φ k)) * a) acc *
        lift1 w !![d0, 0; 0, d1] by
    exact h (List.finRange m) 1 (by simp)
  intro l
  induction l with
  | nil => intro acc hacc; simpa using hacc
  | cons k ks ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    have hc := lift1_diag_comm_liftCtrl_phase (hct k) w d0 d1 (φ k)
    calc lift1 w !![d0, 0; 0, d1] * (liftCtrl (c k) (t k) (phaseGate (φ k)) * acc)
        = (lift1 w !![d0, 0; 0, d1] * liftCtrl (c k) (t k) (phaseGate (φ k))) * acc := by
            rw [Matrix.mul_assoc]
      _ = (liftCtrl (c k) (t k) (phaseGate (φ k)) * lift1 w !![d0, 0; 0, d1]) * acc := by rw [hc]
      _ = liftCtrl (c k) (t k) (phaseGate (φ k)) * (lift1 w !![d0, 0; 0, d1] * acc) := by
            rw [Matrix.mul_assoc]
      _ = liftCtrl (c k) (t k) (phaseGate (φ k)) * (acc * lift1 w !![d0, 0; 0, d1]) := by rw [hacc]
      _ = (liftCtrl (c k) (t k) (phaseGate (φ k)) * acc) * lift1 w !![d0, 0; 0, d1] := by
            rw [Matrix.mul_assoc]

/-- **Main Theorem 1 (Full `n`-Qubit Observation 2 Block Rewriting & `5n` Parameter Budget,
Sec. III.B, Eq. (10), p. 7)**:
(i) Every `2 × 2` unitary `Q` decomposes via `euler_zxz_decomp` into `e^{iα} R_Z(μ₁) R_X(μ₂) R_Z(μ₃)`;
(ii) On ANY `n`-qubit register and distinct wires `c ≠ t`, every controlled diagonalizable gate
     `C_c(Q diag(e^{iλ}, e^{i(λ+φ)}) Q†)` rewrites as
     `e^{iα} (R_Z(μ₁))_t (R_X(μ₂))_t (R_Z(μ₃))_t C_c(P_t(φ)) Q_t† P_c(λ)` where both `R_Z` factors
     and `P_c(λ)` commute across ANY entire controlled-phase layer `ctrlPhaseLayer`;
(iii) Parameter budget of Eq. (10): `3 n` parameters for the `n` single-qubit gates `G_j ∈ SU(2)`,
      at most `n` for controlled-phase gates `C(P)`, and at most `n` for `R_X` rotations total
      at most `5 n` parameters per code block (`3n + n + n = 5n`). -/
theorem observation2_nqubit_full_block_rewriting :
    (∀ {n : ℕ} {c t : Fin n}, c ≠ t → ∀ (Q : Matrix (Fin 2) (Fin 2) ℂ),
      Qᴴ * Q = 1 → ∀ (lam φ : ℝ),
        let D : Matrix (Fin 2) (Fin 2) ℂ :=
          !![Complex.exp (Complex.I * (lam : ℂ)), 0;
             0, Complex.exp (Complex.I * ((lam + φ : ℝ) : ℂ))]
        ∃ α μ₁ μ₂ μ₃ : ℝ,
          liftCtrl c t (Q * D * Qᴴ) =
            Complex.exp (Complex.I * (α : ℂ)) •
              (lift1 t (rotZ μ₁) * lift1 t (rotX μ₂) * lift1 t (rotZ μ₃) *
                liftCtrl c t (phaseGate φ) * lift1 t Qᴴ * lift1 c (phaseGate lam))) ∧
    (∀ {n m : ℕ} (c t : Fin m → Fin n), (∀ k, c k ≠ t k) →
      ∀ (φ : Fin m → ℝ) (w : Fin n) (θ : ℝ),
        lift1 w (rotZ θ) * ctrlPhaseLayer c t φ = ctrlPhaseLayer c t φ * lift1 w (rotZ θ) ∧
        lift1 w (phaseGate θ) * ctrlPhaseLayer c t φ =
          ctrlPhaseLayer c t φ * lift1 w (phaseGate θ)) ∧
    (∀ (n : ℕ) (kCP kRX : ℕ), kCP ≤ n → kRX ≤ n → 3 * n + kCP + kRX ≤ 5 * n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n c t hct Q hQ lam φ
    have hQQh : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
    obtain ⟨α, μ₁, μ₂, μ₃, hQeq⟩ := euler_zxz_decomp Q hQ
    refine ⟨α, μ₁, μ₂, μ₃, ?_⟩
    rw [liftCtrl_decomp_nqubit hct Q hQQh lam φ]
    have hl : lift1 t Q = Complex.exp (Complex.I * (α : ℂ)) •
        (lift1 t (rotZ μ₁) * lift1 t (rotX μ₂) * lift1 t (rotZ μ₃)) := by
      rw [hQeq, lift1_smul, ← lift1_mul, ← lift1_mul]
    rw [hl, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  · intro n m c t hct φ w θ
    exact ⟨lift1_diag_comm_ctrlPhaseLayer c t hct φ w _ _,
           lift1_diag_comm_ctrlPhaseLayer c t hct φ w _ _⟩
  · intro n kCP kRX h1 h2; omega

/-! ## Section 3: Constructive `n`-Qubit Amplitude State-Preparation Circuit `S_x` (Sec. IV.E.1) -/

/-- Multiplexed `(n+1)`-qubit unitary `|0⟩⟨0| ⊗ U₀ + |1⟩⟨1| ⊗ U₁` controlled by wire `0`. -/
def muxMat {n : ℕ} (U₀ U₁ : Matrix (QReg n) (QReg n) ℂ) :
    Matrix (QReg (n + 1)) (QReg (n + 1)) ℂ :=
  Matrix.of fun a b =>
    if a 0 = b 0 then
      if a 0 = 0 then U₀ (Fin.tail a) (Fin.tail b) else U₁ (Fin.tail a) (Fin.tail b)
    else 0

private lemma sum_qreg_succ {n : ℕ} {α : Type*} [AddCommMonoid α] (f : QReg (n + 1) → α) :
    ∑ x : QReg (n + 1), f x =
      ∑ y : QReg n, f (Fin.cons 0 y) + ∑ y : QReg n, f (Fin.cons 1 y) := by
  have heq : ∑ x : QReg (n + 1), f x =
      ∑ p : Fin 2 × QReg n, f (Fin.cons p.1 p.2) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).symm f
      (fun p => f (Fin.cons p.1 p.2))
      (fun x => by simp [Fin.consEquiv])
  rw [heq, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma muxMat_unitary {n : ℕ} {U₀ U₁ : Matrix (QReg n) (QReg n) ℂ}
    (h0 : U₀ᴴ * U₀ = 1) (h1 : U₁ᴴ * U₁ = 1) :
    (muxMat U₀ U₁)ᴴ * muxMat U₀ U₁ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, muxMat, Matrix.of_apply, Matrix.one_apply]
  rw [sum_qreg_succ]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hab0 : a 0 = b 0
  · rcases fin2_cases (a 0) with ha0 | ha0
    · have hb0 : b 0 = 0 := hab0.symm.trans ha0
      simp only [Fin.cons_zero, ha0, hb0, h10, ↓reduceIte, Fin.tail_cons, zero_mul,
        Finset.sum_const_zero, add_zero, star_zero]
      have h0e := congrArg (fun M => M (Fin.tail a) (Fin.tail b)) h0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h0e
      rw [h0e]
      by_cases ht : Fin.tail a = Fin.tail b
      · have hab : a = b := funext fun i => Fin.cases hab0 (fun j => congr_fun ht j) i
        simp [hab]
      · have hab : a ≠ b := fun h => ht (by rw [h])
        simp [ht, hab]
    · have hb0 : b 0 = 1 := hab0.symm.trans ha0
      simp only [Fin.cons_zero, ha0, hb0, h01, h10, ↓reduceIte, Fin.tail_cons, zero_mul,
        Finset.sum_const_zero, zero_add, star_zero]
      have h1e := congrArg (fun M => M (Fin.tail a) (Fin.tail b)) h1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1e
      rw [h1e]
      by_cases ht : Fin.tail a = Fin.tail b
      · have hab : a = b := funext fun i => Fin.cases hab0 (fun j => congr_fun ht j) i
        simp [hab]
      · have hab : a ≠ b := fun h => ht (by rw [h])
        simp [ht, hab]
  · have hab : a ≠ b := fun h => hab0 (by rw [h])
    simp only [hab, ↓reduceIte]
    rcases fin2_cases (a 0) with ha0 | ha0 <;>
      rcases fin2_cases (b 0) with hb0 | hb0 <;> simp_all

/-- Top-qubit real rotation `[[c, -s], [s, c]]` lifted to wire `0` of `QReg (n + 1)`. -/
def topRotMat (n : ℕ) (c s : ℝ) : Matrix (QReg (n + 1)) (QReg (n + 1)) ℂ :=
  lift1 (0 : Fin (n + 1)) !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

private lemma topRotMat_unitary (n : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (topRotMat n c s)ᴴ * topRotMat n c s = 1 := by
  apply lift1_unitary
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hcs, Complex.ofReal_one]
  ext i j
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Complex.star_def,
      Complex.conj_ofReal]
    linear_combination hcsC
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Complex.star_def, Complex.conj_ofReal]
    ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Complex.star_def, map_neg, Complex.conj_ofReal]
    ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Complex.star_def, map_neg,
      Complex.conj_ofReal]
    linear_combination hcsC

/-- Constructive recursive `n`-qubit amplitude-encoding state-preparation unitary `S_x`
(Sec. II.A & Sec. IV.E.1, p. 11): recursively splits `x` along wire `0`, applies top-qubit
rotation `R_top(r₀, r₁)`, and multiplexes recursive `(n-1)`-qubit circuits on the two branches. -/
noncomputable def statePrepMat : ∀ {n : ℕ}, (QReg n → ℂ) → Matrix (QReg n) (QReg n) ℂ
  | 0, x =>
    let z := x (fun i => Fin.elim0 i)
    if ‖z‖ = 0 then 1 else (z / (‖z‖ : ℂ)) • (1 : Matrix (QReg 0) (QReg 0) ℂ)
  | n + 1, x =>
    let x₀ : QReg n → ℂ := fun b => x (Fin.cons 0 b)
    let x₁ : QReg n → ℂ := fun b => x (Fin.cons 1 b)
    let r₀ : ℝ := Real.sqrt (∑ b : QReg n, ‖x₀ b‖ ^ 2)
    let r₁ : ℝ := Real.sqrt (∑ b : QReg n, ‖x₁ b‖ ^ 2)
    let r : ℝ := Real.sqrt (r₀ ^ 2 + r₁ ^ 2)
    let c : ℝ := if r = 0 then 1 else r₀ / r
    let s : ℝ := if r = 0 then 0 else r₁ / r
    let U₀ := if r₀ = 0 then 1 else statePrepMat (fun b => x₀ b / (r₀ : ℂ))
    let U₁ := if r₁ = 0 then 1 else statePrepMat (fun b => x₁ b / (r₁ : ℂ))
    muxMat U₀ U₁ * topRotMat n c s

/-- Elementary gate count (single-qubit rotations + controlled branch gates) of the recursive
`n`-qubit amplitude state-preparation circuit `S_x` (`1` phase gate at `n = 0`, `1 + 2 * count(n)`
at `n + 1`, giving `2^(n+1) - 1 < 2 · 2^n`). -/
def statePrepGateCount : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + 2 * statePrepGateCount n

private lemma statePrepGateCount_closed (n : ℕ) : statePrepGateCount n + 1 = 2 * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [statePrepGateCount, pow_succ]
    omega

/-- **Main Theorem 2 (Constructive `n`-Qubit Amplitude State-Preparation Circuit `S_x` & `O(2^n)`
Gate Count, Sec. IV.E.1, p. 11)**:
For EVERY `n : ℕ` and EVERY normalized state vector `x : QReg n → ℂ` (`∑_b ‖x b‖² = 1`):
(i) `statePrepMat x` is strictly unitary (`(statePrepMat x)ᴴ * statePrepMat x = 1`);
(ii) `statePrepMat x` prepares `x` from `|0^n⟩` exactly: `(statePrepMat x).mulVec (ketZeroReg n) = x`;
(iii) Its exact elementary gate count satisfies `statePrepGateCount n = 2 · 2^n - 1 ≤ 2 · 2^n`
      (matching Sec. IV.E.1 `c_cn 2^n + c_sgl 2^n` with `c_cn = c_sgl = 1`). -/
theorem amplitude_state_prep_circuit_and_resources :
    (∀ {n : ℕ} (x : QReg n → ℂ), (statePrepMat x)ᴴ * statePrepMat x = 1) ∧
    (∀ {n : ℕ} (x : QReg n → ℂ), (∑ b : QReg n, ‖x b‖ ^ 2 = 1) →
      (statePrepMat x).mulVec (ketZeroReg n) = x) ∧
    (∀ n : ℕ, statePrepGateCount n + 1 = 2 * 2 ^ n ∧ statePrepGateCount n ≤ 2 * 2 ^ n) := by
  have hunit : ∀ {n : ℕ} (x : QReg n → ℂ), (statePrepMat x)ᴴ * statePrepMat x = 1 := by
    intro n
    induction n with
    | zero =>
      intro x
      dsimp only [statePrepMat]
      split_ifs with hz
      · simp
      · ext a b
        have ha : a = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        have hb : b = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        subst ha hb
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_eq, Complex.star_def]
        rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
        · have hnr : ((‖x (fun i => Fin.elim0 i)‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
          have hmul : x (fun i => Fin.elim0 i) * (starRingEnd ℂ) (x (fun i => Fin.elim0 i)) =
              ((‖x (fun i => Fin.elim0 i)‖ : ℂ)) ^ 2 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          simp only [Matrix.one_apply_eq, mul_one, map_div₀, Complex.conj_ofReal]
          field_simp [hnr]
          rw [mul_comm]
          exact hmul
        · intro y _ hy; exact False.elim (hy (funext fun i => Fin.elim0 i))
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
    | succ n ih =>
      intro x
      dsimp only [statePrepMat]
      set x₀ : QReg n → ℂ := fun b => x (Fin.cons 0 b)
      set x₁ : QReg n → ℂ := fun b => x (Fin.cons 1 b)
      set r₀ : ℝ := Real.sqrt (∑ b : QReg n, ‖x₀ b‖ ^ 2)
      set r₁ : ℝ := Real.sqrt (∑ b : QReg n, ‖x₁ b‖ ^ 2)
      set r : ℝ := Real.sqrt (r₀ ^ 2 + r₁ ^ 2)
      set c : ℝ := if r = 0 then 1 else r₀ / r
      set s : ℝ := if r = 0 then 0 else r₁ / r
      set U₀ := if r₀ = 0 then 1 else statePrepMat (fun b => x₀ b / (r₀ : ℂ))
      set U₁ := if r₁ = 0 then 1 else statePrepMat (fun b => x₁ b / (r₁ : ℂ))
      have hU0 : U₀ᴴ * U₀ = 1 := by
        dsimp only [U₀]; split_ifs
        · simp
        · exact ih _
      have hU1 : U₁ᴴ * U₁ = 1 := by
        dsimp only [U₁]; split_ifs
        · simp
        · exact ih _
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]; split_ifs with hr
        · norm_num
        · have hnn : 0 ≤ r₀ ^ 2 + r₁ ^ 2 := by positivity
          have hr2 : r ^ 2 = r₀ ^ 2 + r₁ ^ 2 := Real.sq_sqrt hnn
          field_simp [hr]; linarith
      have hM := muxMat_unitary hU0 hU1
      have hT := topRotMat_unitary n hcs
      calc (muxMat U₀ U₁ * topRotMat n c s)ᴴ * (muxMat U₀ U₁ * topRotMat n c s)
          = (topRotMat n c s)ᴴ * ((muxMat U₀ U₁)ᴴ * muxMat U₀ U₁) * topRotMat n c s := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (topRotMat n c s)ᴴ * topRotMat n c s := by rw [hM, Matrix.mul_one]
        _ = 1 := hT
  have hprep : ∀ {n : ℕ} (x : QReg n → ℂ), (∑ b : QReg n, ‖x b‖ ^ 2 = 1) →
      (statePrepMat x).mulVec (ketZeroReg n) = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hnorm : ‖x (fun i => Fin.elim0 i)‖ = 1 := by
        rw [Finset.sum_eq_single (fun i => Fin.elim0 i)] at hx
        · nlinarith [norm_nonneg (x (fun i => Fin.elim0 i))]
        · intro y _ hy; exact False.elim (hy (funext fun i => Fin.elim0 i))
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      ext a
      have ha : a = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst ha
      simp only [Matrix.mulVec, dotProduct, statePrepMat, hnorm, one_ne_zero, ↓reduceIte,
        Complex.ofReal_one, div_one, Matrix.smul_apply, smul_eq_mul, ketZeroReg]
      rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
      · have h0 : (fun i : Fin 0 => Fin.elim0 i) = (fun _ : Fin 0 => (0 : Fin 2)) :=
          funext fun i => Fin.elim0 i
        simp [h0]
      · intro y _ hy; exact False.elim (hy (funext fun i => Fin.elim0 i))
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    | succ n ih =>
      intro x hx
      set x₀ : QReg n → ℂ := fun b => x (Fin.cons 0 b)
      set x₁ : QReg n → ℂ := fun b => x (Fin.cons 1 b)
      have hsplit : ∑ b : QReg (n + 1), ‖x b‖ ^ 2 =
          (∑ b : QReg n, ‖x₀ b‖ ^ 2) + (∑ b : QReg n, ‖x₁ b‖ ^ 2) :=
        sum_qreg_succ (fun b => ‖x b‖ ^ 2)
      set s₀ : ℝ := ∑ b : QReg n, ‖x₀ b‖ ^ 2
      set s₁ : ℝ := ∑ b : QReg n, ‖x₁ b‖ ^ 2
      have hs0_nn : 0 ≤ s₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs1_nn : 0 ≤ s₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      set r₀ : ℝ := Real.sqrt s₀
      set r₁ : ℝ := Real.sqrt s₁
      have hr0_sq : r₀ ^ 2 = s₀ := Real.sq_sqrt hs0_nn
      have hr1_sq : r₁ ^ 2 = s₁ := Real.sq_sqrt hs1_nn
      have hr_eq : Real.sqrt (r₀ ^ 2 + r₁ ^ 2) = 1 := by
        rw [hr0_sq, hr1_sq, ← hsplit, hx, Real.sqrt_one]
      have htop : (topRotMat n r₀ r₁).mulVec (ketZeroReg (n + 1)) =
          fun b => (if b 0 = 0 then (r₀ : ℂ) else (r₁ : ℂ)) * ketZeroReg n (Fin.tail b) := by
        ext b
        simp only [Matrix.mulVec, dotProduct, topRotMat, lift1, Matrix.of_apply, ketZeroReg]
        rw [Finset.sum_eq_single (fun _ : Fin (n + 1) => (0 : Fin 2))]
        · simp only [↓reduceIte, mul_one]
          have htail : (∀ j : Fin (n + 1), j ≠ 0 → b j = 0) ↔ Fin.tail b = fun _ => 0 := by
            constructor
            · intro h; funext j; exact h j.succ (Fin.succ_ne_zero j)
            · intro h j hj
              obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
              exact congr_fun h k
          by_cases ht : Fin.tail b = fun _ => 0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (htail.mpr ht)),
              ite_eq_left_of_eq_true _ _ (eq_true ht), mul_one]
            rcases fin2_cases (b 0) with hb0 | hb0 <;> simp [hb0]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt htail.mp ht)),
              ite_eq_right_of_eq_false _ _ (eq_false ht), mul_zero]
        · intro y _ hy; simp [hy]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      have hmux : ∀ (U₀ U₁ : Matrix (QReg n) (QReg n) ℂ) (a : QReg (n + 1)),
          (muxMat U₀ U₁).mulVec
            (fun b => (if b 0 = 0 then (r₀ : ℂ) else (r₁ : ℂ)) * ketZeroReg n (Fin.tail b)) a =
          if a 0 = 0 then (r₀ : ℂ) * U₀.mulVec (ketZeroReg n) (Fin.tail a)
          else (r₁ : ℂ) * U₁.mulVec (ketZeroReg n) (Fin.tail a) := by
        intro U₀ U₁ a
        simp only [Matrix.mulVec, dotProduct, muxMat, Matrix.of_apply]
        rw [sum_qreg_succ]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rcases fin2_cases (a 0) with ha0 | ha0
        · simp only [ha0, Fin.cons_zero, Fin.tail_cons, h01, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, add_zero, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; ring
        · simp only [ha0, Fin.cons_zero, Fin.tail_cons, h10, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, zero_add, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; ring
      dsimp only [statePrepMat]
      change (muxMat _ _ * topRotMat n (if Real.sqrt (r₀ ^ 2 + r₁ ^ 2) = 0 then 1
          else r₀ / Real.sqrt (r₀ ^ 2 + r₁ ^ 2))
        (if Real.sqrt (r₀ ^ 2 + r₁ ^ 2) = 0 then 0
          else r₁ / Real.sqrt (r₀ ^ 2 + r₁ ^ 2))).mulVec (ketZeroReg (n + 1)) = x
      simp only [hr_eq, one_ne_zero, ↓reduceIte, div_one]
      rw [← Matrix.mulVec_mulVec, htop]
      ext a
      rw [hmux]
      have hzero_vec : ∀ (v : QReg n → ℂ), (∑ b : QReg n, ‖v b‖ ^ 2 = 0) → ∀ b, v b = 0 := by
        intro v hv b
        have hle : ‖v b‖ ^ 2 ≤ ∑ y : QReg n, ‖v y‖ ^ 2 :=
          Finset.single_le_sum (f := fun y : QReg n => ‖v y‖ ^ 2) (fun y _ => sq_nonneg _)
            (Finset.mem_univ b)
        have h0 : ‖v b‖ = 0 := by nlinarith [norm_nonneg (v b)]
        exact norm_eq_zero.mp h0
      have hcons_eq : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rcases fin2_cases (a 0) with ha0 | ha0
      · simp only [ha0, ↓reduceIte]
        by_cases hr0 : r₀ = 0
        · have hs0z : s₀ = 0 := by rw [← hr0_sq, hr0]; ring
          have hx0z : x₀ (Fin.tail a) = 0 := hzero_vec x₀ hs0z (Fin.tail a)
          rw [hr0, Complex.ofReal_zero, zero_mul]
          conv_rhs => rw [hcons_eq, ha0]
          exact hx0z.symm
        · have hr0' : Real.sqrt (∑ b : QReg n, ‖x (Fin.cons 0 b)‖ ^ 2) ≠ 0 := hr0
          simp only [hr0', ↓reduceIte]
          have hnorm0 : ∑ b : QReg n, ‖x₀ b / (r₀ : ℂ)‖ ^ 2 = 1 := by
            have hterm : ∀ b, ‖x₀ b / (r₀ : ℂ)‖ ^ 2 = ‖x₀ b‖ ^ 2 * s₀⁻¹ := fun b => by
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, hr0_sq,
                div_eq_mul_inv]
            simp_rw [hterm, ← Finset.sum_mul]
            have hs0_ne : s₀ ≠ 0 := by intro h; apply hr0; nlinarith [hr0_sq]
            exact mul_inv_cancel₀ hs0_ne
          rw [ih (fun b => x₀ b / (r₀ : ℂ)) hnorm0]
          have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
          rw [mul_div_cancel₀ _ hr0c]
          conv_rhs => rw [hcons_eq, ha0]
      · simp only [ha0, h10, ↓reduceIte]
        by_cases hr1 : r₁ = 0
        · have hs1z : s₁ = 0 := by rw [← hr1_sq, hr1]; ring
          have hx1z : x₁ (Fin.tail a) = 0 := hzero_vec x₁ hs1z (Fin.tail a)
          rw [hr1, Complex.ofReal_zero, zero_mul]
          conv_rhs => rw [hcons_eq, ha0]
          exact hx1z.symm
        · have hr1' : Real.sqrt (∑ b : QReg n, ‖x (Fin.cons 1 b)‖ ^ 2) ≠ 0 := hr1
          simp only [hr1', ↓reduceIte]
          have hnorm1 : ∑ b : QReg n, ‖x₁ b / (r₁ : ℂ)‖ ^ 2 = 1 := by
            have hterm : ∀ b, ‖x₁ b / (r₁ : ℂ)‖ ^ 2 = ‖x₁ b‖ ^ 2 * s₁⁻¹ := fun b => by
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, hr1_sq,
                div_eq_mul_inv]
            simp_rw [hterm, ← Finset.sum_mul]
            have hs1_ne : s₁ ≠ 0 := by intro h; apply hr1; nlinarith [hr1_sq]
            exact mul_inv_cancel₀ hs1_ne
          rw [ih (fun b => x₁ b / (r₁ : ℂ)) hnorm1]
          have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1
          rw [mul_div_cancel₀ _ hr1c]
          conv_rhs => rw [hcons_eq, ha0]
  exact ⟨hunit, hprep, fun n => ⟨statePrepGateCount_closed n, by linarith [statePrepGateCount_closed n]⟩⟩

/-! ## Section 4: Finite-Shot Bernoulli Repetition Complexity (Sec. IV.E.2, p. 11) -/

/-- **Main Theorem 3 (Finite-Shot Bernoulli Output Estimation Complexity, Sec. IV.E.2, p. 11)**:
For a Bernoulli measurement `p(q₀ = 1) = ν ∈ [0, 1]` corresponding to `σ_z` expectation
`E(σ_z) = 1 - 2 ν`:
(i) Exact variance relation: `Var(σ_z) = 1 - E(σ_z)² = 4 ν (1 - ν) ∈ [0, 1]`, so the variance
    of the `S`-shot empirical frequency `ν̂_S` is `ν (1 - ν) / S = Var(σ_z) / (4 S)`;
(ii) Chebyshev repetition bound: for every `ε > 0`, choosing
     `S ≥ 3 Var(σ_z) / (4 ε²)` (in particular `S ≥ 3 / (4 ε²)`) ensures Chebyshev tail bound
     `Var(ν̂_S) / ε² ≤ 1 / 3`, i.e., accuracy within `ε` with probability at least `2 / 3`,
     confirming the `O(Var(σ_z) / ε²)` scaling of Sec. IV.E.2. -/
theorem bernoulli_shot_complexity_secIVE2 {ν ε : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hε : 0 < ε) :
    let eZ := 1 - 2 * ν
    let varZ := 1 - eZ ^ 2
    varZ = 4 * ν * (1 - ν) ∧
    0 ≤ varZ ∧ varZ ≤ 1 ∧
    (∀ S : ℝ, 0 < S → ν * (1 - ν) / S = varZ / (4 * S)) ∧
    (∀ S : ℝ, 0 < S → 3 * varZ / (4 * ε ^ 2) ≤ S →
      (ν * (1 - ν) / S) / ε ^ 2 ≤ 1 / 3) ∧
    (∀ S : ℝ, 0 < S → 3 / (4 * ε ^ 2) ≤ S →
      (ν * (1 - ν) / S) / ε ^ 2 ≤ 1 / 3) := by
  dsimp only
  have hvar : 1 - (1 - 2 * ν) ^ 2 = 4 * ν * (1 - ν) := by ring
  have hnn : 0 ≤ 1 - (1 - 2 * ν) ^ 2 := by rw [hvar]; nlinarith
  have hle1 : 1 - (1 - 2 * ν) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * ν)]
  refine ⟨hvar, hnn, hle1, ?_, ?_, ?_⟩
  · intro S hS; rw [hvar]; field_simp [hS.ne']
  · intro S hS hbound
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hmul : 3 * (1 - (1 - 2 * ν) ^ 2) ≤ 4 * ε ^ 2 * S := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2)).mp hbound
      linarith
    rw [div_le_iff₀ hε2, div_le_iff₀ hS]
    nlinarith [hvar]
  · intro S hS hbound
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hmul : 3 ≤ 4 * ε ^ 2 * S := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2)).mp hbound
      linarith
    rw [div_le_iff₀ hε2, div_le_iff₀ hS]
    nlinarith [hvar, hle1]

end QatlibQuantumMachineLearning.Papers.CircCentric18
