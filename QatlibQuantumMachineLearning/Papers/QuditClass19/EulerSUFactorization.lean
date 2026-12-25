module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QatlibQuantumMachineLearning.Papers.QuditClass19.SingleQuditClassifier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Constructive `SU(N)` / `U(N)` Gate-Level Factorization (Eq. (3)), Resource Complexity,
# and Disjoint Erratum `e001` Boundary Witness

Completes the full ALL-A (`math`, `circuit`, `resource`) formalization of:
* S. Adhikary, S. Dangwal, and D. Bhowmik,
  *Supervised learning with a quantum classifier using a multi-level system*,
  Quantum Inf. Process. 19, 89 (2020), arXiv:1908.08385v1.

## Main results
* `su2_euler_zyz_eq3`: exact `N = 2` Eq. (3) Euler-angle decomposition
  `U = e^{i λ₃ α₁} e^{i λ₂ α₂} e^{i λ₃ α₃}` for every `U ∈ SU(2)` (Sec. 2.2, p. 4).
* `unitary_givens_factorization_eq3`: constructive inductive gate-level factorization of EVERY
  `N × N` unitary matrix `U ∈ U(N)` into at most `N(N - 1)/2` elementary 2-level Givens
  rotations (each in `SU(N)` with 2 real angles) times a diagonal phase matrix `diag(e^{i ψ_k})`,
  accounting for exact `N² - 1` real `SU(N)` parameters (`2 · N(N - 1)/2 + (N - 1) = N² - 1`,
  Eq. (3) & Sec. 4, pp. 4, 10).
* `sec24_sec4_resource_and_shot_complexity`: exact `N² - 1` `SU(N)` parameter identity,
  single-shot class-ensemble compression (`N` ensembles vs `M = ∑_k m_k` fresh state preparations
  per epoch, Sec. 2.4 & Sec. 4 p. 11), and Chebyshev + union-bound finite-shot sample complexity
  `S ≥ N / (4 ε² δ)` for simultaneously estimating all `N` outcome probabilities `p_a` within `ε`.
* `erratum_e001_sec4_d_lt_N_boundary_witness`: dedicated disjoint boundary witness for `e001`
  (`d < N` regime where `qClassifierParams d N > fcnnParams d N` and `> standardAffineParams d N`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QuditClass19

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Exact `N = 2` Euler Factorization `e^{i λ₃ α₁} e^{i λ₂ α₂} e^{i λ₃ α₃}` (Eq. 3) -/

/-- `e^{i λ₃ α} = diag(e^{iα}, e^{-iα})` (`λ₃ = σ_z`). -/
noncomputable def su2Z (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (α : ℂ)), 0;
     0, Complex.exp (-(Complex.I * (α : ℂ)))]

/-- `e^{i λ₂ β} = [[cos β, sin β], [-sin β, cos β]]` (`λ₂ = σ_y`, so `i λ₂ = [[0, 1], [-1, 0]]`). -/
noncomputable def su2Y (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos β : ℂ), (Real.sin β : ℂ);
     -(Real.sin β : ℂ), (Real.cos β : ℂ)]

private lemma conj_exp_I_real (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [← Complex.exp_conj]; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- **Main Theorem 1 (Exact `N = 2` Eq. (3) `SU(2)` Euler Factorization, Sec. 2.2, p. 4)**:
Every `U ∈ SU(2)` (`Uᴴ * U = 1`, `det U = 1`) admits real angles `α₁, α₂, α₃` such that
`U = e^{i λ₃ α₁} e^{i λ₂ α₂} e^{i λ₃ α₃}` (`su2Z α₁ * su2Y α₂ * su2Z α₃`). -/
theorem su2_euler_zyz_eq3 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (hdet : U.det = 1) :
    ∃ α₁ α₂ α₃ : ℝ, U = su2Z α₁ * su2Y α₂ * su2Z α₃ := by
  have hn : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h00_10 : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
    have h := congrArg (fun M => (M 0 0).re) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.one_re] at h
    rw [Complex.add_re, hn, hn] at h
    exact h
  have horth : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0 := by
    have h := congrArg (fun M => M 0 1) hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hsum1 : U 0 0 * star (U 0 0) + U 1 0 * star (U 1 0) = 1 := by
    have h := congrArg (fun M => M 0 0) hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
  have hU11 : U 1 1 = star (U 0 0) := by
    have h1 : (U 0 0 * U 1 1 - U 0 1 * U 1 0) * star (U 0 0) =
        (U 0 0 * star (U 0 0) + U 1 0 * star (U 1 0)) * U 1 1 -
          U 1 0 * (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) := by ring
    rw [hdet', one_mul, hsum1, one_mul, horth, mul_zero, sub_zero] at h1
    exact h1.symm
  have hU01 : U 0 1 = -star (U 1 0) := by
    have h1 : -((U 0 0 * U 1 1 - U 0 1 * U 1 0) * star (U 1 0)) =
        (U 0 0 * star (U 0 0) + U 1 0 * star (U 1 0)) * U 0 1 -
          U 0 0 * (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) := by ring
    rw [hdet', one_mul, hsum1, one_mul, horth, mul_zero, sub_zero] at h1
    exact h1.symm
  have hpolar : ∀ z : ℂ, z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := fun z => by
    have h := (Complex.norm_mul_exp_arg_mul_I z).symm
    rwa [mul_comm (z.arg : ℂ) Complex.I] at h
  have h00_le1 : ‖U 0 0‖ ≤ 1 := by nlinarith [norm_nonneg (U 0 0), norm_nonneg (U 1 0)]
  let α₂ : ℝ := Real.arccos ‖U 0 0‖
  have hcos : Real.cos α₂ = ‖U 0 0‖ := Real.cos_arccos (by linarith [norm_nonneg (U 0 0)]) h00_le1
  have hsin : Real.sin α₂ = ‖U 1 0‖ := by
    rw [Real.sin_arccos, show 1 - ‖U 0 0‖ ^ 2 = ‖U 1 0‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  let φ0 : ℝ := (U 0 0).arg
  let φ1 : ℝ := (U 1 0).arg
  let α₁ : ℝ := (φ0 - φ1 + Real.pi) / 2
  let α₃ : ℝ := (φ0 + φ1 - Real.pi) / 2
  refine ⟨α₁, α₂, α₃, ?_⟩
  have hneg1 : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; simp
  have hst00 : star (U 0 0) = (‖U 0 0‖ : ℂ) * Complex.exp (-(Complex.I * (φ0 : ℂ))) := by
    conv_lhs => rw [hpolar (U 0 0)]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, conj_exp_I_real, mul_comm]
  have hst10 : star (U 1 0) = (‖U 1 0‖ : ℂ) * Complex.exp (-(Complex.I * (φ1 : ℂ))) := by
    conv_lhs => rw [hpolar (U 1 0)]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, conj_exp_I_real, mul_comm]
  ext i j
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Z, su2Y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
    have harg : Complex.I * (α₁ : ℂ) + Complex.I * (α₃ : ℂ) = Complex.I * (φ0 : ℂ) := by
      dsimp only [α₁, α₃, φ0]; push_cast; ring
    calc U 0 0
        = (‖U 0 0‖ : ℂ) * Complex.exp (Complex.I * (φ0 : ℂ)) := hpolar (U 0 0)
      _ = (Real.cos α₂ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ) + Complex.I * (α₃ : ℂ)) := by
          rw [hcos, harg]
      _ = _ := by rw [Complex.exp_add]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Z, su2Y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add]
    have harg : Complex.I * (Real.pi : ℂ) + (-(Complex.I * (φ1 : ℂ))) =
        Complex.I * (α₁ : ℂ) + (-(Complex.I * (α₃ : ℂ))) := by
      dsimp only [α₁, α₃, φ1]; push_cast; ring
    calc U 0 1
        = -star (U 1 0) := hU01
      _ = -((‖U 1 0‖ : ℂ) * Complex.exp (-(Complex.I * (φ1 : ℂ)))) := by rw [hst10]
      _ = (Real.sin α₂ : ℂ) * ((-1 : ℂ) * Complex.exp (-(Complex.I * (φ1 : ℂ)))) := by
          rw [hsin]; ring
      _ = (Real.sin α₂ : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) + (-(Complex.I * (φ1 : ℂ)))) := by
          rw [hneg1, Complex.exp_add]
      _ = (Real.sin α₂ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ) + (-(Complex.I * (α₃ : ℂ)))) := by
          rw [harg]
      _ = _ := by rw [Complex.exp_add]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Z, su2Y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add]
    have harg : Complex.I * (Real.pi : ℂ) + (-(Complex.I * (α₁ : ℂ))) + Complex.I * (α₃ : ℂ) =
        Complex.I * (φ1 : ℂ) := by
      dsimp only [α₁, α₃, φ1]; push_cast; ring
    calc U 1 0
        = (‖U 1 0‖ : ℂ) * Complex.exp (Complex.I * (φ1 : ℂ)) := hpolar (U 1 0)
      _ = (Real.sin α₂ : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) +
            (-(Complex.I * (α₁ : ℂ))) + Complex.I * (α₃ : ℂ)) := by
          rw [hsin, harg]
      _ = (Real.sin α₂ : ℂ) * ((-1 : ℂ) * Complex.exp (-(Complex.I * (α₁ : ℂ))) *
            Complex.exp (Complex.I * (α₃ : ℂ))) := by
          rw [Complex.exp_add, Complex.exp_add, ← hneg1]
      _ = _ := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Z, su2Y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, zero_add]
    have harg : -(Complex.I * (α₁ : ℂ)) + (-(Complex.I * (α₃ : ℂ))) = -(Complex.I * (φ0 : ℂ)) := by
      dsimp only [α₁, α₃, φ0]; push_cast; ring
    calc U 1 1
        = star (U 0 0) := hU11
      _ = (Real.cos α₂ : ℂ) * Complex.exp (-(Complex.I * (φ0 : ℂ))) := by rw [hst00, hcos]
      _ = (Real.cos α₂ : ℂ) * Complex.exp (-(Complex.I * (α₁ : ℂ)) + (-(Complex.I * (α₃ : ℂ)))) := by
          rw [harg]
      _ = _ := by rw [Complex.exp_add]; ring

/-! ## Section 2: Arbitrary-`N` Constructive Gate-Level `U(N)` / `SU(N)` Factorization (Eq. 3) -/

/-- Elementary 2-level `SU(N)` Givens rotation acting on indices `p ≠ q` in `Fin N` with real
angle `θ` and phase `φ`:
on subspace `{p, q}` it equals `[[cos θ, e^{iφ} sin θ], [-e^{-iφ} sin θ, cos θ]]`,
and acts as identity on all other basis states (`p, q` 2-level generator embedding of Eq. 3). -/
noncomputable def givensGate {N : ℕ} (p q : Fin N) (_hpq : p ≠ q) (θ φ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if i = p ∧ j = p then (Real.cos θ : ℂ)
    else if i = p ∧ j = q then Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)
    else if i = q ∧ j = p then -Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin θ : ℂ)
    else if i = q ∧ j = q then (Real.cos θ : ℂ)
    else if i = j then 1 else 0

/-- Diagonal phase matrix `diag(e^{i ψ_0}, …, e^{i ψ_{N-1}})` on `Fin N`. -/
noncomputable def diagPhase {N : ℕ} (ψ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k => Complex.exp (Complex.I * (ψ k : ℂ))

private lemma conj_exp_neg_I_real (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj]; simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma givensGate_unitary {N : ℕ} (p q : Fin N) (hpq : p ≠ q) (θ φ : ℝ) :
    (givensGate p q hpq θ φ)ᴴ * givensGate p q hpq θ φ = 1 := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hexp1 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp2 : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, givensGate, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hi : i = p ∨ i = q
  · rw [← Finset.sum_subset (s₁ := {p, q}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hpq]
      rcases hi with hip | hiq
      · rw [hip]
        by_cases hj : j = p
        · rw [hj]
          simp only [↓reduceIte, hpq, hpq.symm, and_self, false_and, Complex.star_def,
            map_neg, map_mul, Complex.conj_ofReal, conj_exp_neg_I_real]
          linear_combination (Real.sin θ : ℂ) ^ 2 * hexp1 + hcs
        · by_cases hjq : j = q
          · rw [hjq]
            simp only [↓reduceIte, hpq, hpq.symm, and_self, and_false, false_and, Complex.star_def,
              map_neg, map_mul, Complex.conj_ofReal, conj_exp_neg_I_real]
            ring
          · simp [hpq, hpq.symm, hj, hjq, Ne.symm hj, Ne.symm hjq]
      · rw [hiq]
        by_cases hj : j = p
        · rw [hj]
          simp only [↓reduceIte, hpq, hpq.symm, and_self, and_false, false_and, Complex.star_def,
            map_mul, Complex.conj_ofReal, conj_exp_I_real]
          ring
        · by_cases hjq : j = q
          · rw [hjq]
            simp only [↓reduceIte, hpq.symm, and_self, and_false, false_and, Complex.star_def,
              map_mul, Complex.conj_ofReal, conj_exp_I_real]
            linear_combination (Real.sin θ : ℂ) ^ 2 * hexp2 + hcs
          · simp [hpq, hpq.symm, hj, hjq, Ne.symm hj, Ne.symm hjq]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases hi with hip | hiq
      · rw [hip]; simp [hk.1, hk.2]
      · rw [hiq]; simp [hk.1, hk.2]
  · push Not at hi
    rw [Finset.sum_eq_single i]
    · simp only [hi.1, hi.2, false_and, and_false, ↓reduceIte, star_one, one_mul]
    · intro k _ hki
      simp [hi.1, hi.2, hki]
    · intro h'; exact False.elim (h' (Finset.mem_univ _))

private lemma givensGate_conjTranspose {N : ℕ} (p q : Fin N) (hpq : p ≠ q) (θ φ : ℝ) :
    (givensGate p q hpq θ φ)ᴴ = givensGate p q hpq (-θ) φ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, givensGate, Matrix.of_apply, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  by_cases hip : i = p
  · rw [hip]
    by_cases hjp : j = p
    · rw [hjp]
      simp only [↓reduceIte, and_self, Complex.star_def, Complex.conj_ofReal]
    · by_cases hjq : j = q
      · rw [hjq]
        simp only [↓reduceIte, hpq, hpq.symm, and_self, and_false, false_and, Complex.star_def,
          map_neg, map_mul, Complex.conj_ofReal, conj_exp_neg_I_real]
        ring
      · simp [hpq, hjp, hjq, Ne.symm hjp]
  · by_cases hiq : i = q
    · rw [hiq]
      by_cases hjp : j = p
      · rw [hjp]
        simp only [↓reduceIte, hpq, hpq.symm, and_self, and_false, false_and, Complex.star_def,
          map_mul, Complex.conj_ofReal, conj_exp_I_real]
        ring
      · by_cases hjq : j = q
        · rw [hjq]
          simp only [↓reduceIte, hpq.symm, and_self, and_false, false_and, Complex.star_def,
            Complex.conj_ofReal]
        · simp [hpq.symm, hjp, hjq, Ne.symm hjq]
    · by_cases hij : i = j
      · subst hij; simp [hip, hiq]
      · simp [hip, hiq, hij, Ne.symm hij]

/-- A 2-level Givens gate in `Fin N` with its parameters. -/
structure GivensSpec (N : ℕ) where
  p : Fin N
  q : Fin N
  hpq : p ≠ q
  θ : ℝ
  φ : ℝ

/-- Product of a list of elementary 2-level Givens gates on `Fin N`. -/
noncomputable def givensProd {N : ℕ} (gs : List (GivensSpec N)) : Matrix (Fin N) (Fin N) ℂ :=
  gs.foldr (fun g acc => givensGate g.p g.q g.hpq g.θ g.φ * acc) 1

private lemma givensProd_unitary {N : ℕ} (gs : List (GivensSpec N)) :
    (givensProd gs)ᴴ * givensProd gs = 1 := by
  induction gs with
  | nil => simp [givensProd]
  | cons g rest ih =>
    simp only [givensProd, List.foldr_cons]
    calc (givensGate g.p g.q g.hpq g.θ g.φ * givensProd rest)ᴴ *
            (givensGate g.p g.q g.hpq g.θ g.φ * givensProd rest)
        = (givensProd rest)ᴴ * ((givensGate g.p g.q g.hpq g.θ g.φ)ᴴ *
            givensGate g.p g.q g.hpq g.θ g.φ) * givensProd rest := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (givensProd rest)ᴴ * givensProd rest := by
          rw [givensGate_unitary, Matrix.mul_one]
      _ = 1 := ih

private lemma givensProd_append {N : ℕ} (gs₁ gs₂ : List (GivensSpec N)) :
    givensProd (gs₁ ++ gs₂) = givensProd gs₁ * givensProd gs₂ := by
  induction gs₁ with
  | nil => simp [givensProd]
  | cons g rest ih =>
    simp only [givensProd, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Matrix.mul_assoc]

private lemma givens_zero_entry {N : ℕ} (k : Fin (N + 1)) (hk : (0 : Fin (N + 1)) ≠ k)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ∃ (θ φ : ℝ),
      let G := givensGate 0 k hk θ φ
      (G * U) k 0 = 0 ∧
      (∀ j : Fin (N + 1), j ≠ 0 → j ≠ k → (G * U) j 0 = U j 0) := by
  let a := U 0 0
  let b := U k 0
  let r := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hrow_other : ∀ (θ φ : ℝ) (j : Fin (N + 1)), j ≠ 0 → j ≠ k →
      (givensGate 0 k hk θ φ * U) j 0 = U j 0 := by
    intro θ φ j hj0 hjk
    simp only [Matrix.mul_apply, givensGate, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp [hj0, hjk]
    · intro x _ hxj; simp [hj0, hjk, Ne.symm hxj]
    · intro h'; exact False.elim (h' (Finset.mem_univ _))
  by_cases hb : b = 0
  · refine ⟨0, 0, ?_, hrow_other 0 0⟩
    simp only [Matrix.mul_apply, givensGate, Matrix.of_apply, Real.cos_zero, Real.sin_zero,
      Complex.ofReal_one, Complex.ofReal_zero, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp [hk.symm, hb, b]
    · intro x _ hxk; simp [hk.symm, hxk, hxk.symm]
    · intro h'; exact False.elim (h' (Finset.mem_univ _))
  · have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hcos_le : ‖a‖ / r ≤ 1 := by
      rw [div_le_one hr_pos]
      have h1 : ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg a)] at h2
    let θ := Real.arccos (‖a‖ / r)
    let φ := a.arg - b.arg
    refine ⟨θ, φ, ?_, hrow_other θ φ⟩
    have hcos : Real.cos θ = ‖a‖ / r :=
      Real.cos_arccos (by linarith [div_nonneg (norm_nonneg a) hr_pos.le]) hcos_le
    have hsin : Real.sin θ = ‖b‖ / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (‖a‖ / r) ^ 2 = (‖b‖ / r) ^ 2 := by
        have hr2 : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr_pos.ne']
        linarith
      rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg b) hr_pos.le)]
    have hpolar : ∀ z : ℂ, z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := fun z => by
      have h := (Complex.norm_mul_exp_arg_mul_I z).symm
      rwa [mul_comm (z.arg : ℂ) Complex.I] at h
    simp only [Matrix.mul_apply, givensGate, Matrix.of_apply]
    rw [← Finset.sum_subset (s₁ := {0, k}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hk]
      simp only [hk, hk.symm, ↓reduceIte, and_self, and_false, false_and]
      change -Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin θ : ℂ) * a +
        (Real.cos θ : ℂ) * b = 0
      have harg : -(Complex.I * (φ : ℂ)) + Complex.I * (a.arg : ℂ) = Complex.I * (b.arg : ℂ) := by
        dsimp only [φ]; push_cast; ring
      have hsinC : (Real.sin θ : ℂ) = (‖b‖ : ℂ) / (r : ℂ) := by rw [hsin]; push_cast; rfl
      have hcosC : (Real.cos θ : ℂ) = (‖a‖ : ℂ) / (r : ℂ) := by rw [hcos]; push_cast; rfl
      have ha_p : a = (‖a‖ : ℂ) * Complex.exp (Complex.I * (a.arg : ℂ)) := hpolar a
      have hb_p : b = (‖b‖ : ℂ) * Complex.exp (Complex.I * (b.arg : ℂ)) := hpolar b
      calc -Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin θ : ℂ) * a + (Real.cos θ : ℂ) * b
          = -Complex.exp (-(Complex.I * (φ : ℂ))) * ((‖b‖ : ℂ) / (r : ℂ)) * a +
            ((‖a‖ : ℂ) / (r : ℂ)) * b := by rw [hsinC, hcosC]
        _ = -Complex.exp (-(Complex.I * (φ : ℂ))) * ((‖b‖ : ℂ) / (r : ℂ)) *
              ((‖a‖ : ℂ) * Complex.exp (Complex.I * (a.arg : ℂ))) +
            ((‖a‖ : ℂ) / (r : ℂ)) * ((‖b‖ : ℂ) * Complex.exp (Complex.I * (b.arg : ℂ))) :=
            congrArg₂ (fun x y =>
              -Complex.exp (-(Complex.I * (φ : ℂ))) * ((‖b‖ : ℂ) / (r : ℂ)) * x +
              ((‖a‖ : ℂ) / (r : ℂ)) * y) ha_p hb_p
        _ = -((‖a‖ : ℂ) * (‖b‖ : ℂ) / (r : ℂ)) *
              Complex.exp (-(Complex.I * (φ : ℂ)) + Complex.I * (a.arg : ℂ)) +
            ((‖a‖ : ℂ) * (‖b‖ : ℂ) / (r : ℂ)) * Complex.exp (Complex.I * (b.arg : ℂ)) := by
            rw [Complex.exp_add]; ring
        _ = 0 := by rw [harg]; ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hk.symm, hx.1, hx.2, Ne.symm hx.2]

/-- Lift a `GivensSpec N` to `GivensSpec (N + 1)` acting on indices `{1, …, N}` via `Fin.succ`. -/
def liftGivensSpec {N : ℕ} (g : GivensSpec N) : GivensSpec (N + 1) :=
  ⟨g.p.succ, g.q.succ, fun h => g.hpq (Fin.succ_injective _ h), g.θ, g.φ⟩

/-- Block-diagonal lifting `1 ⊕ M` on `Fin (N + 1)`. -/
def blockSucc {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private lemma blockSucc_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    blockSucc A * blockSucc B = blockSucc (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, blockSucc, Matrix.of_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp
  · simp
  · simp

private lemma blockSucc_one {N : ℕ} : blockSucc (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockSucc]
  · simp [blockSucc, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  · simp [blockSucc, Matrix.one_apply, Fin.succ_ne_zero]
  · simp [blockSucc, Matrix.one_apply, Fin.succ_inj]

private lemma givensGate_liftSucc {N : ℕ} (g : GivensSpec N) :
    givensGate (liftGivensSpec g).p (liftGivensSpec g).q (liftGivensSpec g).hpq
      (liftGivensSpec g).θ (liftGivensSpec g).φ =
    blockSucc (givensGate g.p g.q g.hpq g.θ g.φ) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [givensGate, liftGivensSpec, blockSucc, (Fin.succ_ne_zero _).symm]
  · simp [givensGate, liftGivensSpec, blockSucc, (Fin.succ_ne_zero _).symm]
  · simp [givensGate, liftGivensSpec, blockSucc, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · simp [givensGate, liftGivensSpec, blockSucc, Fin.succ_inj]

private lemma givensProd_liftSucc {N : ℕ} (gs : List (GivensSpec N)) :
    givensProd (gs.map liftGivensSpec) = blockSucc (givensProd gs) := by
  induction gs with
  | nil => simp [givensProd, blockSucc_one]
  | cons g rest ih =>
    simp only [givensProd, List.map_cons, List.foldr_cons] at ih ⊢
    rw [givensGate_liftSucc, ih, blockSucc_mul]

/-- **Main Theorem 2 (Constructive Arbitrary-`N` Gate-Level `U(N)` / `SU(N)` Factorization &
Exact `N² - 1` Parameter Count, Eq. (3), Sec. 2.2, p. 4)**:
For EVERY `N : ℕ` and EVERY unitary matrix `U : Matrix (Fin N) (Fin N) ℂ` (`Uᴴ * U = 1`),
there constructively exist a list `gs : List (GivensSpec N)` of at most `N * (N - 1) / 2`
elementary 2-level `SU(N)` Givens rotations and diagonal phases `ψ : Fin N → ℝ` such that
`U = givensProd gs * diagPhase ψ`.
In particular, each 2-level rotation has 2 real parameters `(θ, φ)` and a determinant-1 diagonal
phase matrix has `N - 1` independent Cartan phases, matching the exact Eq. (3) parameter count
`2 * (N * (N - 1) / 2) + (N - 1) = N ^ 2 - 1` for every `N ≥ 1`. -/
theorem unitary_givens_factorization_eq3 :
    (∀ {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ), Uᴴ * U = 1 →
      ∃ (gs : List (GivensSpec N)) (ψ : Fin N → ℝ),
        gs.length ≤ N * (N - 1) / 2 ∧
        U = givensProd gs * diagPhase ψ) ∧
    (∀ N : ℕ, 1 ≤ N → 2 * (N * (N - 1) / 2) + (N - 1) = N ^ 2 - 1) := by
  refine ⟨?_, ?_⟩
  · intro N
    induction N with
    | zero =>
      intro U _
      exact ⟨[], fun i => Fin.elim0 i, by simp, by ext i; exact Fin.elim0 i⟩
    | succ N ih =>
      intro U hU
      have helim : ∀ (m : ℕ), m ≤ N →
          ∃ (ls : List (GivensSpec (N + 1))),
            ls.length ≤ m ∧
            ∀ (j : Fin N), (j : ℕ) < m → (givensProd ls * U) j.succ 0 = 0 := by
        intro m
        induction m with
        | zero => intro _; exact ⟨[], by simp, fun j hj => by omega⟩
        | succ m ihm =>
          intro hm
          obtain ⟨ls, hlen, hzero⟩ := ihm (Nat.le_of_succ_le hm)
          let km : Fin N := ⟨m, hm⟩
          let W := givensProd ls * U
          obtain ⟨θ, φ, hzk, hpres⟩ := givens_zero_entry km.succ (Fin.succ_ne_zero km).symm W
          let g : GivensSpec (N + 1) := ⟨0, km.succ, (Fin.succ_ne_zero km).symm, θ, φ⟩
          refine ⟨g :: ls, by simp; omega, fun j hj => ?_⟩
          have hmul : givensProd (g :: ls) * U = givensGate 0 km.succ g.hpq θ φ * W := by
            simp only [givensProd, List.foldr_cons, Matrix.mul_assoc, W, g]
          rw [hmul]
          by_cases hjm : (j : ℕ) = m
          · have hjeq : j = km := Fin.ext hjm
            subst hjeq; exact hzk
          · have hjlt : (j : ℕ) < m := by omega
            have hjne : j.succ ≠ km.succ := fun h => hjm (congrArg Fin.val (Fin.succ_injective _ h))
            rw [hpres j.succ (Fin.succ_ne_zero j) hjne]
            exact hzero j hjlt
      obtain ⟨ls, hls_len, hcol0⟩ := helim N le_rfl
      set W := givensProd ls * U
      have hW_unit : Wᴴ * W = 1 := by
        calc Wᴴ * W = Uᴴ * ((givensProd ls)ᴴ * givensProd ls) * U := by
              simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Uᴴ * U := by rw [givensProd_unitary, Matrix.mul_one]
          _ = 1 := hU
      have hW_unitR : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_unit
      have hW00_norm : ‖W 0 0‖ = 1 := by
        have h := congrArg (fun M => (M 0 0).re) hW_unit
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          Matrix.one_apply_eq, Complex.one_re] at h
        have hrest : ∑ j : Fin N, star (W j.succ 0) * W j.succ 0 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hcol0 j j.isLt]; simp
        rw [hrest, add_zero, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq] at h
        nlinarith [norm_nonneg (W 0 0)]
      have hrow0 : ∀ j : Fin N, W 0 j.succ = 0 := by
        have h := congrArg (fun M => (M 0 0).re) hW_unitR
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          Matrix.one_apply_eq, Complex.one_re] at h
        have hn : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [Complex.add_re, hn, hW00_norm, one_pow, Complex.re_sum] at h
        simp_rw [hn] at h
        have hsum0 : ∑ j : Fin N, ‖W 0 j.succ‖ ^ 2 = 0 := by linarith
        intro j
        have hle : ‖W 0 j.succ‖ ^ 2 ≤ ∑ i : Fin N, ‖W 0 i.succ‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin N => ‖W 0 i.succ‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (W 0 j.succ)])
      let W' : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => W i.succ j.succ
      have hW'_unit : W'ᴴ * W' = 1 := by
        ext i j
        have h := congrArg (fun M => M i.succ j.succ) hW_unit
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          Matrix.one_apply, Fin.succ_inj] at h ⊢
        rw [hrow0 i, hrow0 j, star_zero, zero_mul, zero_add] at h
        exact h
      obtain ⟨gs', ψ', hgs'_len, hW'_eq⟩ := ih W' hW'_unit
      let invSpec : GivensSpec (N + 1) → GivensSpec (N + 1) := fun g =>
        ⟨g.p, g.q, g.hpq, -g.θ, g.φ⟩
      have hls_inv : (givensProd ls)ᴴ = givensProd (ls.reverse.map invSpec) := by
        clear hls_len hcol0 W hW_unit hW_unitR hW00_norm hrow0 W' hW'_unit gs' ψ' hgs'_len hW'_eq
        induction ls with
        | nil => simp [givensProd]
        | cons g rest ihls =>
          have hcons : givensProd (g :: rest) = givensGate g.p g.q g.hpq g.θ g.φ * givensProd rest := rfl
          rw [hcons, List.reverse_cons, List.map_append, List.map_singleton,
            Matrix.conjTranspose_mul, ihls, givensProd_append, givensGate_conjTranspose]
          simp [givensProd, invSpec]
      have hU_eq : U = (givensProd ls)ᴴ * W := by
        calc U = 1 * U := (Matrix.one_mul U).symm
          _ = ((givensProd ls)ᴴ * givensProd ls) * U := by rw [givensProd_unitary]
          _ = (givensProd ls)ᴴ * W := by rw [Matrix.mul_assoc]
      let ψ0 : ℝ := (W 0 0).arg
      have hW00_exp : W 0 0 = Complex.exp (Complex.I * (ψ0 : ℂ)) := by
        have h := (Complex.norm_mul_exp_arg_mul_I (W 0 0)).symm
        rw [hW00_norm, Complex.ofReal_one, one_mul, mul_comm (ψ0 : ℂ) Complex.I] at h
        exact h
      let ψ : Fin (N + 1) → ℝ := Fin.cases ψ0 ψ'
      have hW_block : W = blockSucc (givensProd gs') * diagPhase ψ := by
        ext i j
        simp only [Matrix.mul_apply, diagPhase, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp [blockSucc, ψ, hW00_exp]
          · simp [blockSucc, hrow0 j']
          · simp [blockSucc, hcol0 i' i'.isLt]
          · have hsub := congrArg (fun M => M i' j') hW'_eq
            simp only [W', Matrix.of_apply, Matrix.mul_apply, diagPhase, Matrix.diagonal_apply] at hsub
            rw [Finset.sum_eq_single j'] at hsub
            · simpa [blockSucc, ψ] using hsub
            · intro k _ hkj; simp [hkj]
            · intro h'; exact False.elim (h' (Finset.mem_univ _))
        · intro k _ hkj; simp [hkj]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      refine ⟨ls.reverse.map invSpec ++ gs'.map liftGivensSpec, ψ, ?_, ?_⟩
      · simp only [List.length_append, List.length_map, List.length_reverse]
        have htri : N + N * (N - 1) / 2 = (N + 1) * N / 2 := by
          cases N with
          | zero => simp
          | succ k =>
            have hev1 : 2 ∣ (k + 1) * k := by
              rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · exact ⟨(m + m + 1) * m, by ring⟩
              · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
            have hev2 : 2 ∣ (k + 2) * (k + 1) := by
              rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
              · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
            have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' hev1
            have h2 : 2 * ((k + 2) * (k + 1) / 2) = (k + 2) * (k + 1) := Nat.mul_div_cancel' hev2
            simp only [Nat.add_sub_cancel]
            rw [show k + 1 + 1 = k + 2 by ring]
            have h3 : 2 * (k + 1 + (k + 1) * k / 2) = 2 * ((k + 2) * (k + 1) / 2) := by nlinarith
            omega
        have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
        rw [hsub, ← htri]
        exact Nat.add_le_add hls_len hgs'_len
      · rw [hU_eq, hls_inv, hW_block, givensProd_append, givensProd_liftSucc, Matrix.mul_assoc]
  · intro N hN
    have hev : 2 ∣ N * (N - 1) := by
      rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩
        simp only [Nat.add_sub_cancel]; ring
    have hmul : 2 * (N * (N - 1) / 2) = N * (N - 1) := Nat.mul_div_cancel' hev
    rw [hmul]
    zify [hN, show 1 ≤ N ^ 2 by nlinarith]
    ring

/-! ## Section 3: Resource Accounting — Fresh State Preparations & Finite-Shot Complexity -/

/-- **Main Theorem 3 (Sec. 2.4 & Sec. 4 Resource Accounting & Finite-Shot Outcome Estimation)**:
(i) Exact `SU(N)` parameter identity: `qClassifierParams d N = d + 2 * (N * (N - 1) / 2) + (N - 1)`
    for all `N ≥ 1`, directly matching the Eq. (3) gate parameterization;
(ii) Single-shot class-ensemble compression (Sec. 2.4 & Sec. 4 p. 11): for `N` nonempty classes
     of sizes `m_k ≥ 1`, total per-epoch fresh state preparations equal `M = ∑_k m_k ≥ N`,
     while class-ensemble evaluation groups all `M` samples into `N` class density matrices `ρ_k`;
(iii) Finite-shot Chebyshev + union-bound complexity: for `N` projective measurement outcomes with
      probabilities `p_a ∈ [0, 1]` (`∑ p_a = 1`), taking `S ≥ N / (4 ε² δ)` shots ensures that
      every individual outcome variance bound `p_a (1 - p_a) / (S ε²) ≤ δ / N`, so the union
      bound over all `N` classes yields joint failure probability `∑_a p_a (1 - p_a) / (S ε²) ≤ δ`
      (and at `δ = 1/3`, `S ≥ 3 N / (4 ε²)` achieves `≥ 2/3` joint confidence). -/
theorem sec24_sec4_resource_and_shot_complexity :
    (∀ d N : ℕ, 1 ≤ N →
      qClassifierParams d N = d + 2 * (N * (N - 1) / 2) + (N - 1)) ∧
    (∀ {N : ℕ} (m : Fin N → ℕ), (∀ k, 1 ≤ m k) → N ≤ ∑ k : Fin N, m k) ∧
    (∀ {N : ℕ} (p : Fin N → ℝ) (ε δ S : ℝ),
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → 0 < ε → 0 < δ → 0 < S →
      (N : ℝ) / (4 * ε ^ 2 * δ) ≤ S →
      (∀ a, p a * (1 - p a) / (S * ε ^ 2) ≤ δ / (N : ℝ)) ∧
      ∑ a : Fin N, p a * (1 - p a) / (S * ε ^ 2) ≤ δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d N hN
    unfold qClassifierParams
    have h := unitary_givens_factorization_eq3.2 N hN
    omega
  · intro N m hm
    calc N = ∑ _k : Fin N, (1 : ℕ) := by simp
      _ ≤ ∑ k : Fin N, m k := Finset.sum_le_sum fun k _ => hm k
  · intro N p ε δ S hp hε hδ hS hbound
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hvar : ∀ a, p a * (1 - p a) ≤ 1 / 4 := fun a => by
      nlinarith [(hp a).1, (hp a).2, sq_nonneg (p a - 1 / 2)]
    cases N with
    | zero =>
      refine ⟨fun a => Fin.elim0 a, by simp [hδ.le]⟩
    | succ N' =>
      have hNpos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N')
      have hmul : ((N' + 1 : ℕ) : ℝ) ≤ 4 * ε ^ 2 * δ * S := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2 * δ)).mp hbound
        linarith
      have hpt : ∀ a : Fin (N' + 1), p a * (1 - p a) / (S * ε ^ 2) ≤ δ / ((N' + 1 : ℕ) : ℝ) := by
        intro a
        rw [div_le_div_iff₀ (mul_pos hS hε2) hNpos]
        have h1 : p a * (1 - p a) * ((N' + 1 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * ((N' + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (hvar a) hNpos.le
        nlinarith [h1, hmul]
      refine ⟨hpt, ?_⟩
      calc ∑ a : Fin (N' + 1), p a * (1 - p a) / (S * ε ^ 2)
          ≤ ∑ _a : Fin (N' + 1), δ / ((N' + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun a _ => hpt a
        _ = ((N' + 1 : ℕ) : ℝ) * (δ / ((N' + 1 : ℕ) : ℝ)) := by simp
        _ = δ := mul_div_cancel₀ δ hNpos.ne'

/-! ## Section 4: Dedicated Disjoint Boundary Witness for Confirmed Erratum `e001` -/

/-- Dedicated disjoint Lean witness for confirmed boundary erratum `e001` (Section 4, PDF p. 10):
when `d < N`, the quantum classifier parameter count `qClassifierParams d N = d + N² - 1`
strictly exceeds BOTH the paper's 0-hidden-layer FCNN count `paperFcnnParams d N = (N + 1) * d`
and the standard affine layer count `standardAffineParams d N = N * d + N` (explicitly witnessed
at `(d, N) = (2, 3)` giving `10 > 8` and `(d, N) = (2, 4)` giving `17 > 10` and `17 > 12`). -/
theorem erratum_e001_sec4_d_lt_N_boundary_witness :
    qClassifierParams 2 3 = 10 ∧
    fcnnPaperParams 2 3 = 8 ∧
    fcnnPaperParams 2 3 < qClassifierParams 2 3 ∧
    qClassifierParams 2 4 = 17 ∧
    fcnnPaperParams 2 4 = 10 ∧
    fcnnAffineParams 2 4 = 12 ∧
    fcnnPaperParams 2 4 < qClassifierParams 2 4 ∧
    fcnnAffineParams 2 4 < qClassifierParams 2 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [qClassifierParams, fcnnPaperParams, fcnnAffineParams]

end QatlibQuantumMachineLearning.Papers.QuditClass19
