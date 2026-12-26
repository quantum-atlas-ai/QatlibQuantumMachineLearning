module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import QatlibQuantumMachineLearning.Papers.NoisyQKernel24.NoisyKernelPower
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Principles Matrix-Hoeffding, Finite-Shot Kernel Concentration, and Rademacher Generalization (`NoisyQKernel24`)

Closes all remaining external mathematical hypotheses for Yabo Wang, Bo Qi, Xin Wang, Tongliang Liu,
and Daoyi Dong, "Power Characterization of Noisy Quantum Kernels" (`arXiv:2401.17526v1`):

1. **First-Principles Matrix-Hoeffding Inequality (Lemma A.2 / Mackey et al. 2014 Cor. 4.2 & Tropp 2012 Thm. 1.3)**:
   Proved completely from first principles for finite-dimensional Hermitian / real-symmetric matrices
   over any `[RCLike 𝕜]` via the spectral mean-value trace inequality
   `Re Tr((A - B)(e^A - e^B)) ≤ (1/2) Re Tr((e^A + e^B)(A - B)^2)` and the exchangeable-pairs
   differential inequality on finite product probability spaces.
2. **Unconditional Finite-Shot Quantum Kernel Concentration (Lemma E.1, Eqs. E13–E14, Thm. III.5)**:
   Instantiates Matrix-Hoeffding directly on the actual symmetric finite-shot Bernoulli empirical
   kernel matrix `K̂_m` over `n(n+1)/2` unordered pairs and `m` independent shots, recovering the exact
   paper invertibility bound `P(K̂_m + (λ/2) I ⪰ K̃ ⪰ 0) ≥ 1 - n exp(-λ^2 m / (4 n))` via the exact
   Bernoulli variance-plus-square identity `(V - μ)^2 + μ(1 - μ) ≤ 1`, together with both the sharper
   Matrix-Hoeffding spectral tail `2 n exp(-m ε^2 / n)`, the paper's Frobenius+Hoeffding tail
   `2 n^2 exp(-2 m ε^2 / n^2)` (Eq. E13), Eq. (E14) resolvent deviation, and an explicit audit of
   Appendix E Eqs. (E5)/(E7)'s independence-vs-symmetry inconsistency.
3. **First-Principles McDiarmid, Hoeffding, Rademacher Generalization, Talagrand Contraction & Kernel Ball Bound**:
   Proves Hoeffding's lemma, McDiarmid's bounded-differences inequality, Lemma A.1, Lemma A.3
   (Mohri et al. Thm. 3.3), Lemma A.4 (Talagrand contraction), and the kernel-ball empirical
   Rademacher complexity bound `R̂_S(F_B) ≤ (B / n) √(Tr K)` (Eqs. B6–B9) on finite probability spaces.
4. **Appendix B Quadratic Perturbation, Lemma C.1, Confirmed Erratum `e003` Witness (Eq. B23 Ceiling Omission),
   and Complete End-to-End Theorems III.1, Corollary III.4, and Theorem III.5**.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NoisyQKernel24

open scoped BigOperators Matrix ComplexOrder Classical

/-! ## Section 1: First-Principles Matrix-Hoeffding Inequality (Lemma A.2) -/

/-- Product probability weight on a finite product space `∀ r : ι, Ω r`. -/
def prodPMF {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (p : ∀ r : ι, Ω r → ℝ) (ω : ∀ r : ι, Ω r) : ℝ :=
  ∏ r : ι, p r (ω r)

/-- Spectral matrix exponential `exp(A)` for a Hermitian matrix via functional calculus. -/
noncomputable def hermExp {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) : Matrix n n 𝕜 :=
  hA.cfc Real.exp

/-! ### Private spectral functional-calculus and trace-inequality helpers -/

private lemma isHermitian_finset_sum {ι n : Type*} {𝕜 : Type*} [AddCommMonoid 𝕜] [StarAddMonoid 𝕜]
    (s : Finset ι) (f : ι → Matrix n n 𝕜) (hf : ∀ r ∈ s, (f r).IsHermitian) :
    (∑ r ∈ s, f r).IsHermitian := by
  change (∑ r ∈ s, f r)ᴴ = ∑ r ∈ s, f r
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r hr => hf r hr

private lemma re_real_smul {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (z : 𝕜) :
    RCLike.re (r • z) = r * RCLike.re z := by
  simp [RCLike.real_smul_eq_coe_mul, RCLike.mul_re]

private lemma prodPMF_nonneg {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {p : ∀ r : ι, Ω r → ℝ} (hp0 : ∀ r x, 0 ≤ p r x) (ω : ∀ r : ι, Ω r) :
    0 ≤ prodPMF p ω :=
  Finset.prod_nonneg fun r _ => hp0 r (ω r)

private lemma prodPMF_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ r, Fintype (Ω r)]
    {p : ∀ r : ι, Ω r → ℝ} (hp1 : ∀ r, ∑ x : Ω r, p r x = 1) :
    ∑ ω : ∀ r : ι, Ω r, prodPMF p ω = 1 := by
  unfold prodPMF
  rw [← Fintype.prod_sum p]
  simp [hp1]

private lemma prodPMF_update_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} (p : ∀ r : ι, Ω r → ℝ) (ω : ∀ r : ι, Ω r) (r : ι) (x' : Ω r) :
    prodPMF p (Function.update ω r x') * p r (ω r) = prodPMF p ω * p r x' := by
  unfold prodPMF
  rw [← Finset.mul_prod_erase Finset.univ (fun s => p s (Function.update ω r x' s)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun s => p s (ω s)) (Finset.mem_univ r)]
  simp only [Function.update_self]
  have hrest :
      ∏ s ∈ Finset.univ.erase r, p s (Function.update ω r x' s) =
      ∏ s ∈ Finset.univ.erase r, p s (ω s) := by
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [hrest]
  ring

private lemma hermitian_cfc_mul_eq {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma hermitian_cfc_id_eq {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.cfc (fun x => x) = A :=
  hA.spectral_theorem.symm

private lemma hermitian_cfc_one_eq {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.cfc (fun _ => 1) = 1 := by
  simp only [Matrix.IsHermitian.cfc]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hA.eigenvalues) =
      (1 : Matrix n n 𝕜) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [hdiag, map_one]

private lemma hermitian_cfc_trace_eq {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i : n, (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

private lemma hermitian_cfc_posSemidef_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (hA.cfc f).PosSemidef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) : Matrix n n 𝕜).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    simp only [Function.comp_apply]
    exact RCLike.ofReal_nonneg.mpr (hf i)
  simpa [Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n 𝕜)

/-- Core spectral trace formula: for any two Hermitian matrices `A, B` and real functions `f, g`,
`Re Tr(f(A) g(B)) = ∑ i j, f(λ_i(A)) g(λ_j(B)) ‖(U_Aᴴ U_B)_{ij}‖²`. -/
private lemma hermitian_cfc_mul_cfc_re_trace {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f g : ℝ → ℝ) :
    RCLike.re ((hA.cfc f * hB.cfc g).trace) =
      ∑ i : n, ∑ j : n,
        f (hA.eigenvalues i) * g (hB.eigenvalues j) *
          ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
            (hB.eigenvectorUnitary : Matrix n n 𝕜)) i j‖ ^ 2 := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  set V : Matrix n n 𝕜 := (hB.eigenvectorUnitary : Matrix n n 𝕜)
  set DA : Matrix n n 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)
  set DB : Matrix n n 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ g ∘ hB.eigenvalues)
  set W : Matrix n n 𝕜 := Uᴴ * V
  have htr : (hA.cfc f * hB.cfc g).trace = (DA * W * DB * Wᴴ).trace := by
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    calc
      (U * DA * Uᴴ * (V * DB * Vᴴ)).trace
          = (U * (DA * (Uᴴ * V) * DB) * Vᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Vᴴ * U * (DA * (Uᴴ * V) * DB)).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = (DA * (Uᴴ * V) * DB * (Vᴴ * U)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (DA * W * DB * Wᴴ).trace := by
            have hWH : Wᴴ = Vᴴ * U := by
              simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            rw [hWH]
  rw [htr]
  have hdiag_expand :
      (DA * W * DB * Wᴴ).trace =
        ∑ i : n, ∑ j : n,
          (RCLike.ofReal (f (hA.eigenvalues i) * g (hB.eigenvalues j) * ‖W i j‖ ^ 2) : 𝕜) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, DA, DB, Matrix.diagonal_apply,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner :
        (∑ k : n, (∑ l : n, (if i = l then (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) else 0) * W l k) *
          (if k = j then (RCLike.ofReal (g (hB.eigenvalues k)) : 𝕜) else 0)) =
        (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) * W i j *
          (RCLike.ofReal (g (hB.eigenvalues j)) : 𝕜) := by
      have h1 : ∀ k : n,
          (∑ l : n, (if i = l then (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) else 0) * W l k) =
          (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) * W i k := by
        intro k
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [h1]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hinner]
    have hWconj : Wᴴ j i = star (W i j) := rfl
    rw [hWconj]
    have hmul : W i j * star (W i j) = (RCLike.ofReal (‖W i j‖ ^ 2) : 𝕜) := by
      rw [RCLike.star_def, RCLike.mul_conj]
      simp
    calc
      (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) * W i j *
          (RCLike.ofReal (g (hB.eigenvalues j)) : 𝕜) * star (W i j)
          = (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) *
            (RCLike.ofReal (g (hB.eigenvalues j)) : 𝕜) * (W i j * star (W i j)) := by ring
      _ = (RCLike.ofReal (f (hA.eigenvalues i) * g (hB.eigenvalues j) * ‖W i j‖ ^ 2) : 𝕜) := by
            rw [hmul]; simp [map_mul]
  rw [hdiag_expand, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Positivity of `Re Tr(P Q)` for PSD matrices `P, Q`. -/
private lemma re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ RCLike.re ((P * Q).trace) := by
  have h := hermitian_cfc_mul_cfc_re_trace hP.isHermitian hQ.isHermitian (fun x => x) (fun x => x)
  rw [hermitian_cfc_id_eq, hermitian_cfc_id_eq] at h
  rw [h]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (hP.eigenvalues_nonneg i) (hQ.eigenvalues_nonneg j)) (sq_nonneg _)

/-- Monotonicity of `Re Tr(P ·)` under the Loewner order for PSD `P`. -/
private lemma re_trace_mul_le_of_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {P A B : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hBA : (B - A).PosSemidef) :
    RCLike.re ((P * A).trace) ≤ RCLike.re ((P * B).trace) := by
  have hnn := re_trace_mul_nonneg_of_posSemidef hP hBA
  rw [Matrix.mul_sub, Matrix.trace_sub, map_sub] at hnn
  linarith

/-- Scalar mean-value inequality underlying Mackey et al. (2014):
for all `a, b : ℝ`, `(e^a - e^b)(a - b) ≤ ((e^a + e^b) / 2)(a - b)^2`. -/
private lemma scalar_exp_mean_value_ineq (a b : ℝ) :
    (Real.exp a - Real.exp b) * (a - b) ≤ ((Real.exp a + Real.exp b) / 2) * (a - b) ^ 2 := by
  have haux : ∀ d : ℝ, 0 ≤ d → 0 ≤ (d / 2) * (Real.exp d + 1) - (Real.exp d - 1) := by
    intro d hd
    let g : ℝ → ℝ := fun x => (x / 2) * (Real.exp x + 1) - (Real.exp x - 1)
    let g' : ℝ → ℝ := fun x => (1 + (x - 1) * Real.exp x) / 2
    have hg_d : ∀ x : ℝ, HasDerivAt g (g' x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
        simpa using (hasDerivAt_id' x).div_const 2
      have h2 : HasDerivAt (fun y : ℝ => Real.exp y + 1) (Real.exp x) x :=
        (Real.hasDerivAt_exp x).add_const 1
      have h3 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
        (Real.hasDerivAt_exp x).sub_const 1
      convert (h1.mul h2).sub h3 using 1
      simp only [g']; ring
    have hg'_d : ∀ x : ℝ, HasDerivAt g' (x * Real.exp x / 2) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
      have h2 : HasDerivAt (fun y : ℝ => (y - 1) * Real.exp y)
          (1 * Real.exp x + (x - 1) * Real.exp x) x :=
        h1.mul (Real.hasDerivAt_exp x)
      convert ((hasDerivAt_const x (1 : ℝ)).add h2).div_const 2 using 1
      ring
    have hg'_mono : MonotoneOn g' (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hg'_d x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg'_d x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hg'_d x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
        positivity
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hg_d x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg_d x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hg_d x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
        have hge : g' 0 ≤ g' x := hg'_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0
        have hg'0 : g' 0 = 0 := by simp [g']
        linarith
    have hge : g 0 ≤ g d := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hd hd
    simp only [g] at hge
    have hg0 : (0 : ℝ) / 2 * (Real.exp 0 + 1) - (Real.exp 0 - 1) = 0 := by simp
    linarith
  rcases le_total b a with hba | hab
  · have hd : 0 ≤ a - b := sub_nonneg.mpr hba
    have h1 := haux (a - b) hd
    have hmul : 0 ≤ Real.exp b * (a - b) * ((a - b) / 2 * (Real.exp (a - b) + 1) - (Real.exp (a - b) - 1)) :=
      mul_nonneg (mul_nonneg (Real.exp_pos b).le hd) h1
    have hexp : Real.exp b * Real.exp (a - b) = Real.exp a := by
      rw [← Real.exp_add]; ring_nf
    have hident :
        ((Real.exp a + Real.exp b) / 2) * (a - b) ^ 2 - (Real.exp a - Real.exp b) * (a - b) =
        Real.exp b * (a - b) * ((a - b) / 2 * (Real.exp (a - b) + 1) - (Real.exp (a - b) - 1)) := by
      rw [← hexp]; ring
    linarith
  · have hd : 0 ≤ b - a := sub_nonneg.mpr hab
    have h1 := haux (b - a) hd
    have hmul : 0 ≤ Real.exp a * (b - a) * ((b - a) / 2 * (Real.exp (b - a) + 1) - (Real.exp (b - a) - 1)) :=
      mul_nonneg (mul_nonneg (Real.exp_pos a).le hd) h1
    have hexp : Real.exp a * Real.exp (b - a) = Real.exp b := by
      rw [← Real.exp_add]; ring_nf
    have hident :
        ((Real.exp a + Real.exp b) / 2) * (a - b) ^ 2 - (Real.exp a - Real.exp b) * (a - b) =
        Real.exp a * (b - a) * ((b - a) / 2 * (Real.exp (b - a) + 1) - (Real.exp (b - a) - 1)) := by
      rw [← hexp]; ring
    linarith

/-- **Matrix Exponential Mean-Value Trace Inequality (Mackey et al. 2014)**:
for all Hermitian `A, B`, `Re Tr((A - B)(e^A - e^B)) ≤ (1/2) Re Tr((e^A + e^B)(A - B)^2)`. -/
private lemma trace_exp_mean_value_ineq {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (((A - B) * (hermExp hA - hermExp hB)).trace) ≤
      (1 / 2 : ℝ) * RCLike.re (((hermExp hA + hermExp hB) * ((A - B) * (A - B))).trace) := by
  set W : Matrix n n 𝕜 :=
    (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hB.eigenvectorUnitary : Matrix n n 𝕜)
  have hAB : ∀ f g : ℝ → ℝ,
      RCLike.re ((hA.cfc f * hB.cfc g).trace) =
        ∑ i : n, ∑ j : n, f (hA.eigenvalues i) * g (hB.eigenvalues j) * ‖W i j‖ ^ 2 :=
    fun f g => hermitian_cfc_mul_cfc_re_trace hA hB f g
  have hAid : A = hA.cfc (fun x => x) := (hermitian_cfc_id_eq hA).symm
  have hBid : B = hB.cfc (fun x => x) := (hermitian_cfc_id_eq hB).symm
  have hA2 : A * A = hA.cfc (fun x => x ^ 2) := by
    calc A * A = hA.cfc (fun x => x) * hA.cfc (fun x => x) := by rw [← hAid]
      _ = hA.cfc (fun x => x * x) := hermitian_cfc_mul_eq hA _ _
      _ = hA.cfc (fun x => x ^ 2) := by simp only [sq]
  have hB2 : B * B = hB.cfc (fun x => x ^ 2) := by
    calc B * B = hB.cfc (fun x => x) * hB.cfc (fun x => x) := by rw [← hBid]
      _ = hB.cfc (fun x => x * x) := hermitian_cfc_mul_eq hB _ _
      _ = hB.cfc (fun x => x ^ 2) := by simp only [sq]
  have hAeA : RCLike.re ((A * hermExp hA).trace) =
      ∑ i : n, ∑ j : n, (hA.eigenvalues i * Real.exp (hA.eigenvalues i)) * ‖W i j‖ ^ 2 := by
    have h1 : A * hermExp hA = hA.cfc (fun x => x * Real.exp x) * hB.cfc (fun _ => 1) := by
      rw [hermitian_cfc_one_eq hB, Matrix.mul_one]
      calc A * hermExp hA = hA.cfc (fun x => x) * hA.cfc Real.exp := by rw [← hAid]; rfl
        _ = hA.cfc (fun x => x * Real.exp x) := hermitian_cfc_mul_eq hA _ _
    rw [h1, hAB]; simp
  have hAeB : RCLike.re ((A * hermExp hB).trace) =
      ∑ i : n, ∑ j : n, (hA.eigenvalues i * Real.exp (hB.eigenvalues j)) * ‖W i j‖ ^ 2 := by
    have h1 : A * hermExp hB = hA.cfc (fun x => x) * hB.cfc Real.exp := by rw [← hAid]; rfl
    rw [h1, hAB]
  have hBeA : RCLike.re ((B * hermExp hA).trace) =
      ∑ i : n, ∑ j : n, (Real.exp (hA.eigenvalues i) * hB.eigenvalues j) * ‖W i j‖ ^ 2 := by
    rw [Matrix.trace_mul_comm]
    have h1 : hermExp hA * B = hA.cfc Real.exp * hB.cfc (fun x => x) := by rw [← hBid]; rfl
    rw [h1, hAB]
  have hBeB : RCLike.re ((B * hermExp hB).trace) =
      ∑ i : n, ∑ j : n, (hB.eigenvalues j * Real.exp (hB.eigenvalues j)) * ‖W i j‖ ^ 2 := by
    have h1 : B * hermExp hB = hA.cfc (fun _ => 1) * hB.cfc (fun y => y * Real.exp y) := by
      rw [hermitian_cfc_one_eq hA, Matrix.one_mul]
      calc B * hermExp hB = hB.cfc (fun y => y) * hB.cfc Real.exp := by rw [← hBid]; rfl
        _ = hB.cfc (fun y => y * Real.exp y) := hermitian_cfc_mul_eq hB _ _
    rw [h1, hAB]; simp
  have heAA2 : RCLike.re ((hermExp hA * (A * A)).trace) =
      ∑ i : n, ∑ j : n, (Real.exp (hA.eigenvalues i) * (hA.eigenvalues i) ^ 2) * ‖W i j‖ ^ 2 := by
    have h1 : hermExp hA * (A * A) =
        hA.cfc (fun x => Real.exp x * x ^ 2) * hB.cfc (fun _ => 1) := by
      rw [hermitian_cfc_one_eq hB, Matrix.mul_one, hA2]
      exact hermitian_cfc_mul_eq hA Real.exp (fun x => x ^ 2)
    rw [h1, hAB]; simp
  have heAAB : RCLike.re ((hermExp hA * (A * B)).trace) =
      ∑ i : n, ∑ j : n, (Real.exp (hA.eigenvalues i) * hA.eigenvalues i * hB.eigenvalues j) * ‖W i j‖ ^ 2 := by
    rw [← Matrix.mul_assoc]
    have h1 : hermExp hA * A * B = hA.cfc (fun x => Real.exp x * x) * hB.cfc (fun x => x) := by
      calc hermExp hA * A * B = (hA.cfc Real.exp * hA.cfc (fun x => x)) * hB.cfc (fun x => x) := by
            rw [← hAid, ← hBid]; rfl
        _ = hA.cfc (fun x => Real.exp x * x) * hB.cfc (fun x => x) := by
            rw [hermitian_cfc_mul_eq hA]
    rw [h1, hAB]
  have heABA : RCLike.re ((hermExp hA * (B * A)).trace) =
      ∑ i : n, ∑ j : n, (Real.exp (hA.eigenvalues i) * hA.eigenvalues i * hB.eigenvalues j) * ‖W i j‖ ^ 2 := by
    have hcyc : (hermExp hA * (B * A)).trace = (A * hermExp hA * B).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [hcyc]
    have h1 : A * hermExp hA * B = hA.cfc (fun x => x * Real.exp x) * hB.cfc (fun x => x) := by
      calc A * hermExp hA * B = (hA.cfc (fun x => x) * hA.cfc Real.exp) * hB.cfc (fun x => x) := by
            rw [← hAid, ← hBid]; rfl
        _ = hA.cfc (fun x => x * Real.exp x) * hB.cfc (fun x => x) := by
            rw [hermitian_cfc_mul_eq hA]
    rw [h1, hAB]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have heAB2 : RCLike.re ((hermExp hA * (B * B)).trace) =
      ∑ i : n, ∑ j : n, (Real.exp (hA.eigenvalues i) * (hB.eigenvalues j) ^ 2) * ‖W i j‖ ^ 2 := by
    have h1 : hermExp hA * (B * B) = hA.cfc Real.exp * hB.cfc (fun y => y ^ 2) := by
      rw [hB2]; rfl
    rw [h1, hAB]
  have heBA2 : RCLike.re ((hermExp hB * (A * A)).trace) =
      ∑ i : n, ∑ j : n, ((hA.eigenvalues i) ^ 2 * Real.exp (hB.eigenvalues j)) * ‖W i j‖ ^ 2 := by
    rw [Matrix.trace_mul_comm]
    have h1 : A * A * hermExp hB = hA.cfc (fun x => x ^ 2) * hB.cfc Real.exp := by
      rw [hA2]; rfl
    rw [h1, hAB]
  have heBAB : RCLike.re ((hermExp hB * (A * B)).trace) =
      ∑ i : n, ∑ j : n, (hA.eigenvalues i * (hB.eigenvalues j * Real.exp (hB.eigenvalues j))) * ‖W i j‖ ^ 2 := by
    have hcyc : (hermExp hB * (A * B)).trace = (A * (B * hermExp hB)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hcyc]
    have h1 : A * (B * hermExp hB) = hA.cfc (fun x => x) * hB.cfc (fun y => y * Real.exp y) := by
      calc A * (B * hermExp hB) = hA.cfc (fun x => x) * (hB.cfc (fun y => y) * hB.cfc Real.exp) := by
            rw [← hAid, ← hBid]; rfl
        _ = hA.cfc (fun x => x) * hB.cfc (fun y => y * Real.exp y) := by
            rw [hermitian_cfc_mul_eq hB]
    rw [h1, hAB]
  have heBBA : RCLike.re ((hermExp hB * (B * A)).trace) =
      ∑ i : n, ∑ j : n, (hA.eigenvalues i * (hB.eigenvalues j * Real.exp (hB.eigenvalues j))) * ‖W i j‖ ^ 2 := by
    have hcyc : (hermExp hB * (B * A)).trace = (A * (hermExp hB * B)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hcyc]
    have h1 : A * (hermExp hB * B) = hA.cfc (fun x => x) * hB.cfc (fun y => Real.exp y * y) := by
      calc A * (hermExp hB * B) = hA.cfc (fun x => x) * (hB.cfc Real.exp * hB.cfc (fun y => y)) := by
            rw [← hAid, ← hBid]; rfl
        _ = hA.cfc (fun x => x) * hB.cfc (fun y => Real.exp y * y) := by
            rw [hermitian_cfc_mul_eq hB]
    rw [h1, hAB]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have heBB2 : RCLike.re ((hermExp hB * (B * B)).trace) =
      ∑ i : n, ∑ j : n, (Real.exp (hB.eigenvalues j) * (hB.eigenvalues j) ^ 2) * ‖W i j‖ ^ 2 := by
    have h1 : hermExp hB * (B * B) =
        hA.cfc (fun _ => 1) * hB.cfc (fun y => Real.exp y * y ^ 2) := by
      rw [hermitian_cfc_one_eq hA, Matrix.one_mul, hB2]
      exact hermitian_cfc_mul_eq hB Real.exp (fun y => y ^ 2)
    rw [h1, hAB]; simp
  have hlhs : RCLike.re (((A - B) * (hermExp hA - hermExp hB)).trace) =
      ∑ i : n, ∑ j : n,
        (Real.exp (hA.eigenvalues i) - Real.exp (hB.eigenvalues j)) *
          (hA.eigenvalues i - hB.eigenvalues j) * ‖W i j‖ ^ 2 := by
    have hexp : (A - B) * (hermExp hA - hermExp hB) =
        A * hermExp hA - A * hermExp hB - (B * hermExp hA - B * hermExp hB) := by
      noncomm_ring
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, map_sub, map_sub, map_sub,
      hAeA, hAeB, hBeA, hBeB]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrhs : (1 / 2 : ℝ) * RCLike.re (((hermExp hA + hermExp hB) * ((A - B) * (A - B))).trace) =
      ∑ i : n, ∑ j : n,
        ((Real.exp (hA.eigenvalues i) + Real.exp (hB.eigenvalues j)) / 2) *
          (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * ‖W i j‖ ^ 2 := by
    have hexp : (hermExp hA + hermExp hB) * ((A - B) * (A - B)) =
        (hermExp hA * (A * A) - hermExp hA * (A * B) - hermExp hA * (B * A) + hermExp hA * (B * B)) +
        (hermExp hB * (A * A) - hermExp hB * (A * B) - hermExp hB * (B * A) + hermExp hB * (B * B)) := by
      noncomm_ring
    rw [hexp]
    simp only [Matrix.trace_add, Matrix.trace_sub, map_add, map_sub,
      heAA2, heAAB, heABA, heAB2, heBA2, heBAB, heBBA, heBB2]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right
    (scalar_exp_mean_value_ineq (hA.eigenvalues i) (hB.eigenvalues j)) (sq_nonneg _)

/-- Scaling compatibility `hermExp (θ • A) = hA.cfc (fun x => exp(θ * x))`. -/
private lemma hermExp_smul_eq {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    hermExp (hA.smul (IsSelfAdjoint.all θ)) = hA.cfc (fun x => Real.exp (θ * x)) := by
  unfold hermExp
  rw [← Matrix.IsHermitian.cfc_eq, ← Matrix.IsHermitian.cfc_eq]
  exact (cfc_comp_smul (R := ℝ) θ Real.exp A).symm

/-- Exact derivative of `θ ↦ Re Tr(exp(θ • A))`. -/
private lemma hasDerivAt_re_trace_hermExp_smul {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    HasDerivAt
      (fun t => RCLike.re (hermExp (hA.smul (IsSelfAdjoint.all t))).trace)
      (RCLike.re ((A * hermExp (hA.smul (IsSelfAdjoint.all θ))).trace)) θ := by
  have hfun : (fun t : ℝ => RCLike.re (hermExp (hA.smul (IsSelfAdjoint.all t))).trace) =
      fun t : ℝ => ∑ i : n, Real.exp (t * hA.eigenvalues i) := by
    funext t
    rw [hermExp_smul_eq hA t, hermitian_cfc_trace_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hval : RCLike.re ((A * hermExp (hA.smul (IsSelfAdjoint.all θ))).trace) =
      ∑ i : n, hA.eigenvalues i * Real.exp (θ * hA.eigenvalues i) := by
    have hmul : A * hermExp (hA.smul (IsSelfAdjoint.all θ)) =
        hA.cfc (fun x => x * Real.exp (θ * x)) := by
      rw [hermExp_smul_eq hA θ]
      calc A * hA.cfc (fun x => Real.exp (θ * x))
          = hA.cfc (fun x => x) * hA.cfc (fun x => Real.exp (θ * x)) := by
              rw [hermitian_cfc_id_eq hA]
        _ = hA.cfc (fun x => x * Real.exp (θ * x)) := hermitian_cfc_mul_eq hA _ _
    rw [hmul, hermitian_cfc_trace_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hfun, hval]
  have hd : HasDerivAt (fun t : ℝ => ∑ i : n, Real.exp (t * hA.eigenvalues i))
      (∑ i : n, Real.exp (θ * hA.eigenvalues i) * hA.eigenvalues i) θ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => t * hA.eigenvalues i) (hA.eigenvalues i) θ := by
      simpa using (hasDerivAt_id' θ).mul_const (hA.eigenvalues i)
    exact (Real.hasDerivAt_exp (θ * hA.eigenvalues i)).comp θ hlin
  convert hd using 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Master Matrix-MGF Bound via Exchangeable Pairs (Mackey et al. 2014)**:
If independent mean-zero Hermitian summands `Y r` satisfy the conditional variance bound
`(1/2) ∑ r, (Y r (ω r)^2 + E[Y r^2]) ⪯ σ² I` for every outcome `ω`, then for every `θ ≥ 0`:
`E[Re Tr exp(θ ∑ Y_r)] ≤ |n| * exp(θ² σ² / 2)`. -/
private lemma matrix_mgf_exchangeable_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ r, Fintype (Ω r)]
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜]
    (p : ∀ r : ι, Ω r → ℝ)
    (hp0 : ∀ r x, 0 ≤ p r x)
    (hp1 : ∀ r, ∑ x : Ω r, p r x = 1)
    (Y : ∀ r : ι, Ω r → Matrix n n 𝕜)
    (hYherm : ∀ r x, (Y r x).IsHermitian)
    (hYmean : ∀ r, ∑ x : Ω r, p r x • Y r x = 0)
    (σ2 : ℝ)
    (hvar : ∀ ω : ∀ r : ι, Ω r,
      ((σ2 • (1 : Matrix n n 𝕜)) -
        ((1 / 2 : ℝ) • ∑ r : ι,
          (Y r (ω r) * Y r (ω r) + ∑ x : Ω r, p r x • (Y r x * Y r x)))).PosSemidef)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ ω : ∀ r : ι, Ω r,
      prodPMF p ω *
        RCLike.re (hermExp
          ((isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
            hYherm r (ω r)).smul (IsSelfAdjoint.all θ))).trace ≤
      (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * σ2 / 2) := by
  let X : (∀ r : ι, Ω r) → Matrix n n 𝕜 := fun ω => ∑ r : ι, Y r (ω r)
  have hXherm : ∀ ω, (X ω).IsHermitian := fun ω =>
    isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ => hYherm r (ω r)
  let m : ℝ → ℝ := fun t =>
    ∑ ω : ∀ r : ι, Ω r,
      prodPMF p ω * RCLike.re (hermExp ((hXherm ω).smul (IsSelfAdjoint.all t))).trace
  let m' : ℝ → ℝ := fun t =>
    ∑ ω : ∀ r : ι, Ω r,
      prodPMF p ω * RCLike.re ((X ω * hermExp ((hXherm ω).smul (IsSelfAdjoint.all t))).trace)
  have hm_deriv : ∀ t : ℝ, HasDerivAt m (m' t) t := by
    intro t
    refine HasDerivAt.fun_sum fun ω _ => ?_
    exact (hasDerivAt_re_trace_hermExp_smul (hXherm ω) t).const_mul (prodPMF p ω)
  have hm_diff_ineq : ∀ t : ℝ, 0 ≤ t → m' t ≤ t * σ2 * m t := by
    intro t ht
    have hm'_split :
        m' t = ∑ r : ι, ∑ ω : ∀ s : ι, Ω s,
          prodPMF p ω *
            RCLike.re ((Y r (ω r) * hermExp ((hXherm ω).smul (IsSelfAdjoint.all t))).trace) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [X, Finset.sum_mul, Matrix.trace_sum, map_sum, Finset.mul_sum]
    rw [hm'_split]
    have hcoord : ∀ r : ι,
        (∑ ω : ∀ s : ι, Ω s,
          prodPMF p ω *
            RCLike.re ((Y r (ω r) * hermExp ((hXherm ω).smul (IsSelfAdjoint.all t))).trace)) ≤
        (t / 2) * ∑ ω : ∀ s : ι, Ω s,
          prodPMF p ω *
            RCLike.re ((hermExp ((hXherm ω).smul (IsSelfAdjoint.all t)) *
              (Y r (ω r) * Y r (ω r) + ∑ x' : Ω r, p r x' • (Y r x' * Y r x'))).trace) := by
      intro r
      let eX : (∀ s : ι, Ω s) → Matrix n n 𝕜 := fun ω =>
        hermExp ((hXherm ω).smul (IsSelfAdjoint.all t))
      have hzero :
          (∑ ω : ∀ s : ι, Ω s, prodPMF p ω *
            ∑ x' : Ω r, p r x' * RCLike.re ((Y r x' * eX ω).trace)) = 0 := by
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hsum : ∑ x' : Ω r, p r x' * RCLike.re ((Y r x' * eX ω).trace) =
            RCLike.re (((∑ x' : Ω r, p r x' • Y r x') * eX ω).trace) := by
          rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, re_real_smul]
        rw [hsum, hYmean r, Matrix.zero_mul, Matrix.trace_zero, map_zero, mul_zero]
      have hstep1 :
          (∑ ω : ∀ s : ι, Ω s, prodPMF p ω * RCLike.re ((Y r (ω r) * eX ω).trace)) =
          ∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
            (prodPMF p ω * p r x') * RCLike.re (((Y r (ω r) - Y r x') * eX ω).trace) := by
        have h1 : (∑ ω : ∀ s : ι, Ω s, prodPMF p ω * RCLike.re ((Y r (ω r) * eX ω).trace)) =
            (∑ ω : ∀ s : ι, Ω s, prodPMF p ω *
              ∑ x' : Ω r, p r x' * RCLike.re ((Y r (ω r) * eX ω).trace)) -
            (∑ ω : ∀ s : ι, Ω s, prodPMF p ω *
              ∑ x' : Ω r, p r x' * RCLike.re ((Y r x' * eX ω).trace)) := by
          rw [hzero, sub_zero]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.sum_mul, hp1 r, one_mul]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Matrix.sub_mul, Matrix.trace_sub, map_sub]
        ring
      let sw : (∀ s : ι, Ω s) × Ω r ≃ (∀ s : ι, Ω s) × Ω r :=
        { toFun := fun q => (Function.update q.1 r q.2, q.1 r)
          invFun := fun q => (Function.update q.1 r q.2, q.1 r)
          left_inv := fun ⟨ω, x'⟩ => by
            ext s
            · by_cases hs : s = r
              · subst hs; simp
              · simp [hs]
            · simp
          right_inv := fun ⟨ω, x'⟩ => by
            ext s
            · by_cases hs : s = r
              · subst hs; simp
              · simp [hs]
            · simp }
      have hXdiff : ∀ (ω : ∀ s : ι, Ω s) (x' : Ω r),
          X ω - X (Function.update ω r x') = Y r (ω r) - Y r x' := by
        intro ω x'
        simp only [X, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [hsr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hsw_sym :
          (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
            (prodPMF p ω * p r x') * RCLike.re (((Y r (ω r) - Y r x') * eX ω).trace)) =
          (1 / 2 : ℝ) * ∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
            (prodPMF p ω * p r x') *
              RCLike.re (((X ω - X (Function.update ω r x')) *
                (eX ω - eX (Function.update ω r x'))).trace) := by
        have hswap_eq :
            (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') * RCLike.re (((Y r (ω r) - Y r x') * eX ω).trace)) =
            ∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') *
                RCLike.re (((Y r x' - Y r (ω r)) * eX (Function.update ω r x')).trace) := by
          rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          refine (Fintype.sum_equiv sw _ _ fun ⟨ω, x'⟩ => ?_).symm
          simp only [sw, Equiv.coe_fn_mk, Function.update_self]
          rw [prodPMF_update_mul]
        have havg : ∀ a b : ℝ, a = b → a = (1 / 2 : ℝ) * (a + b) := fun a b h => by linarith
        rw [havg _ _ hswap_eq, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [hXdiff ω x']
        have hmat : (Y r (ω r) - Y r x') * (eX ω - eX (Function.update ω r x')) =
            (Y r (ω r) - Y r x') * eX ω + (Y r x' - Y r (ω r)) * eX (Function.update ω r x') := by
          noncomm_ring
        rw [hmat, Matrix.trace_add, map_add]
        ring
      have hstep2 :
          (1 / 2 : ℝ) * ∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
            (prodPMF p ω * p r x') *
              RCLike.re (((X ω - X (Function.update ω r x')) *
                (eX ω - eX (Function.update ω r x'))).trace) ≤
          (t / 4) * ∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
            (prodPMF p ω * p r x') *
              RCLike.re (((eX ω + eX (Function.update ω r x')) *
                ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace) := by
        by_cases ht0 : t = 0
        · subst ht0
          have he0 : ∀ ω, eX ω = 1 := fun ω => by
            change hermExp ((hXherm ω).smul (IsSelfAdjoint.all (0 : ℝ))) = 1
            rw [hermExp_smul_eq (hXherm ω) 0]
            simp only [zero_mul, Real.exp_zero, hermitian_cfc_one_eq]
          simp [he0]
        have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x' _ => ?_
        have hwt : 0 ≤ prodPMF p ω * p r x' := mul_nonneg (prodPMF_nonneg hp0 ω) (hp0 r x')
        have htr_ineq := trace_exp_mean_value_ineq
          ((hXherm ω).smul (IsSelfAdjoint.all t))
          ((hXherm (Function.update ω r x')).smul (IsSelfAdjoint.all t))
        have hdiff_smul : t • X ω - t • X (Function.update ω r x') =
            t • (X ω - X (Function.update ω r x')) := (smul_sub t _ _).symm
        rw [hdiff_smul] at htr_ineq
        have hlhs_sc :
            RCLike.re (((t • (X ω - X (Function.update ω r x'))) *
              (eX ω - eX (Function.update ω r x'))).trace) =
            t * RCLike.re (((X ω - X (Function.update ω r x')) *
              (eX ω - eX (Function.update ω r x'))).trace) := by
          rw [Matrix.smul_mul, Matrix.trace_smul, re_real_smul]
        have hrhs_sc :
            RCLike.re (((eX ω + eX (Function.update ω r x')) *
              (t • (X ω - X (Function.update ω r x')) *
                t • (X ω - X (Function.update ω r x')))).trace) =
            t ^ 2 * RCLike.re (((eX ω + eX (Function.update ω r x')) *
              ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace) := by
          rw [hXdiff ω x']
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
            Matrix.trace_smul, re_real_smul, ← sq]
        have htr_bound :
            t * RCLike.re (((X ω - X (Function.update ω r x')) *
              (eX ω - eX (Function.update ω r x'))).trace) ≤
            (1 / 2 : ℝ) * (t ^ 2 * RCLike.re (((eX ω + eX (Function.update ω r x')) *
              ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace)) := by
          rw [← hlhs_sc, ← hrhs_sc]
          exact htr_ineq
        have hdiv :
            RCLike.re (((X ω - X (Function.update ω r x')) *
              (eX ω - eX (Function.update ω r x'))).trace) ≤
            (t / 2) * RCLike.re (((eX ω + eX (Function.update ω r x')) *
              ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace) := by
          nlinarith
        have := mul_le_mul_of_nonneg_left hdiv hwt
        linarith
      have hstep3 :
          (t / 4) * ∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
            (prodPMF p ω * p r x') *
              RCLike.re (((eX ω + eX (Function.update ω r x')) *
                ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace) =
          (t / 2) * ∑ ω : ∀ s : ι, Ω s,
            prodPMF p ω *
              RCLike.re ((eX ω *
                (Y r (ω r) * Y r (ω r) + ∑ x' : Ω r, p r x' • (Y r x' * Y r x'))).trace) := by
        have hsplit :
            (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') *
                RCLike.re (((eX ω + eX (Function.update ω r x')) *
                  ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace)) =
            (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') *
                RCLike.re ((eX ω * ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace)) +
            (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') *
                RCLike.re ((eX (Function.update ω r x') *
                  ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Matrix.add_mul, Matrix.trace_add, map_add]
          ring
        have hswap2 :
            (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') *
                RCLike.re ((eX (Function.update ω r x') *
                  ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace)) =
            (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') *
                RCLike.re ((eX ω * ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace)) := by
          rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          refine Fintype.sum_equiv sw _ _ fun ⟨ω, x'⟩ => ?_
          simp only [sw, Equiv.coe_fn_mk, Function.update_self]
          rw [prodPMF_update_mul]
          have hsq : (Y r (ω r) - Y r x') * (Y r (ω r) - Y r x') =
              (Y r x' - Y r (ω r)) * (Y r x' - Y r (ω r)) := by noncomm_ring
          rw [hsq]
        have hexpand_inner : ∀ ω : ∀ s : ι, Ω s,
            (∑ x' : Ω r, p r x' • ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))) =
            Y r (ω r) * Y r (ω r) + ∑ x' : Ω r, p r x' • (Y r x' * Y r x') := by
          intro ω
          have hterm : ∀ x' : Ω r,
              p r x' • ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x')) =
              p r x' • (Y r (ω r) * Y r (ω r)) - Y r (ω r) * (p r x' • Y r x') -
                (p r x' • Y r x') * Y r (ω r) + p r x' • (Y r x' * Y r x') := by
            intro x'
            rw [Matrix.mul_smul, Matrix.smul_mul]
            simp only [← smul_sub, ← smul_add]
            congr 1; noncomm_ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_smul, ← Finset.mul_sum, ← Finset.sum_mul, hp1 r, one_smul, hYmean r,
            Matrix.mul_zero, Matrix.zero_mul, sub_zero]
        rw [hsplit, hswap2]
        have hcollapse :
            (∑ ω : ∀ s : ι, Ω s, ∑ x' : Ω r,
              (prodPMF p ω * p r x') *
                RCLike.re ((eX ω * ((Y r (ω r) - Y r x') * (Y r (ω r) - Y r x'))).trace)) =
            ∑ ω : ∀ s : ι, Ω s,
              prodPMF p ω *
                RCLike.re ((eX ω *
                  (Y r (ω r) * Y r (ω r) + ∑ x' : Ω r, p r x' • (Y r x' * Y r x'))).trace) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← hexpand_inner ω, Finset.mul_sum, Matrix.trace_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, re_real_smul, mul_assoc]
        rw [hcollapse]
        ring
      rw [hstep1, hsw_sym]
      exact hstep2.trans_eq hstep3
    calc
      (∑ r : ι, ∑ ω : ∀ s : ι, Ω s,
          prodPMF p ω *
            RCLike.re ((Y r (ω r) * hermExp ((hXherm ω).smul (IsSelfAdjoint.all t))).trace))
          ≤ ∑ r : ι, (t / 2) * ∑ ω : ∀ s : ι, Ω s,
              prodPMF p ω *
                RCLike.re ((hermExp ((hXherm ω).smul (IsSelfAdjoint.all t)) *
                  (Y r (ω r) * Y r (ω r) + ∑ x' : Ω r, p r x' • (Y r x' * Y r x'))).trace) :=
            Finset.sum_le_sum fun r _ => hcoord r
      _ = t * ∑ ω : ∀ s : ι, Ω s,
            prodPMF p ω *
              RCLike.re ((hermExp ((hXherm ω).smul (IsSelfAdjoint.all t)) *
                ((1 / 2 : ℝ) • ∑ r : ι,
                  (Y r (ω r) * Y r (ω r) + ∑ x' : Ω r, p r x' • (Y r x' * Y r x')))).trace) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hhalf : (t / 2 : ℝ) = t * (1 / 2 : ℝ) := by ring
            rw [hhalf, mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, re_real_smul, Matrix.mul_sum,
              Matrix.trace_sum, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ t * ∑ ω : ∀ s : ι, Ω s,
            prodPMF p ω *
              RCLike.re ((hermExp ((hXherm ω).smul (IsSelfAdjoint.all t)) *
                (σ2 • (1 : Matrix n n 𝕜))).trace) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ht
            refine mul_le_mul_of_nonneg_left ?_ (prodPMF_nonneg hp0 ω)
            have hePos : (hermExp ((hXherm ω).smul (IsSelfAdjoint.all t))).PosSemidef := by
              rw [hermExp_smul_eq (hXherm ω) t]
              exact hermitian_cfc_posSemidef_of_nonneg (hXherm ω) fun i => (Real.exp_pos _).le
            exact re_trace_mul_le_of_sub_posSemidef hePos (hvar ω)
      _ = t * σ2 * m t := by
            simp only [m, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, re_real_smul]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by ring
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 * σ2 / 2)) * m t
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (Real.exp (-(t ^ 2 * σ2 / 2)) * (m' t - t * σ2 * m t)) t := by
    intro t
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 * σ2 / 2)))
        (Real.exp (-(t ^ 2 * σ2 / 2)) * (-(t * σ2))) t := by
      have hpoly : HasDerivAt (fun s : ℝ => -(s ^ 2 * σ2 / 2)) (-(t * σ2)) t := by
        convert (((hasDerivAt_pow 2 t).mul_const σ2).div_const 2).neg using 1; ring
      exact (Real.hasDerivAt_exp _).comp t hpoly
    convert hexp_d.mul (hm_deriv t) using 1
    ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg_deriv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hm_diff_ineq t ht0))
  have hg_le : g θ ≤ g 0 := hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hθ hθ
  have hm0 : m 0 = (Fintype.card n : ℝ) := by
    simp only [m]
    have htr0 : ∀ ω : ∀ r : ι, Ω r,
        RCLike.re (hermExp ((hXherm ω).smul (IsSelfAdjoint.all (0 : ℝ)))).trace =
        (Fintype.card n : ℝ) := by
      intro ω
      rw [hermExp_smul_eq (hXherm ω) 0, hermitian_cfc_trace_eq, map_sum]
      simp
    simp_rw [htr0, ← Finset.sum_mul, prodPMF_sum_one hp1, one_mul]
  have hg0 : g 0 = (Fintype.card n : ℝ) := by simp [g, hm0]
  rw [hg0] at hg_le
  have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (θ ^ 2 * σ2 / 2)).le
  simp only [g] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact le_trans hmul (by rw [mul_comm])

/-- Master Matrix-Hoeffding upper tail under the conditional variance condition. -/
private lemma matrix_hoeffding_upper_of_cond_var
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ r, Fintype (Ω r)]
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜]
    (p : ∀ r : ι, Ω r → ℝ)
    (hp0 : ∀ r x, 0 ≤ p r x)
    (hp1 : ∀ r, ∑ x : Ω r, p r x = 1)
    (Y : ∀ r : ι, Ω r → Matrix n n 𝕜)
    (hYherm : ∀ r x, (Y r x).IsHermitian)
    (hYmean : ∀ r, ∑ x : Ω r, p r x • Y r x = 0)
    (σ2 : ℝ) (hσ2 : 0 < σ2)
    (hvar : ∀ ω : ∀ r : ι, Ω r,
      ((σ2 • (1 : Matrix n n 𝕜)) -
        ((1 / 2 : ℝ) • ∑ r : ι,
          (Y r (ω r) * Y r (ω r) + ∑ x : Ω r, p r x • (Y r x * Y r x)))).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ ω : ∀ r : ι, Ω r,
      if ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
        hYherm r (ω r)).eigenvalues i
      then prodPMF p ω else 0) ≤
      (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) := by
  let θ : ℝ := t / σ2
  have hθ : 0 ≤ θ := div_nonneg ht hσ2.le
  have hmarkov :
      (∑ ω : ∀ r : ι, Ω r,
        if ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
          hYherm r (ω r)).eigenvalues i
        then prodPMF p ω else 0) * Real.exp (θ * t) ≤
      ∑ ω : ∀ r : ι, Ω r,
        prodPMF p ω *
          RCLike.re (hermExp
            ((isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
              hYherm r (ω r)).smul (IsSelfAdjoint.all θ))).trace := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ => ?_
    set hX := isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ => hYherm r (ω r)
    have htr :
        RCLike.re (hermExp (hX.smul (IsSelfAdjoint.all θ))).trace =
        ∑ j : n, Real.exp (θ * hX.eigenvalues j) := by
      rw [hermExp_smul_eq hX θ, hermitian_cfc_trace_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [htr]
    split_ifs with hex
    · rcases hex with ⟨i, hi⟩
      refine mul_le_mul_of_nonneg_left ?_ (prodPMF_nonneg hp0 ω)
      calc
        Real.exp (θ * t)
            ≤ Real.exp (θ * hX.eigenvalues i) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hθ)
        _ ≤ ∑ j : n, Real.exp (θ * hX.eigenvalues j) :=
              Finset.single_le_sum (f := fun j => Real.exp (θ * hX.eigenvalues j))
                (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    · rw [zero_mul]
      exact mul_nonneg (prodPMF_nonneg hp0 ω)
        (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
  have hmgf := matrix_mgf_exchangeable_bound p hp0 hp1 Y hYherm hYmean σ2 hvar θ hθ
  have hcomb := le_trans hmarkov hmgf
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-(θ * t))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    mul_assoc, ← Real.exp_add] at hmul
  refine le_trans hmul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hident : θ ^ 2 * σ2 / 2 + -(θ * t) = -(t ^ 2 / (2 * σ2)) := by
    simp only [θ]; field_simp [hσ2.ne']; ring
  linarith

/-- Helper expressing `t • 1 - A` via spectral functional calculus. -/
private lemma smul_one_sub_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    t • (1 : Matrix n n 𝕜) - A = hA.cfc (fun x => t - x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag :
      Matrix.diagonal (RCLike.ofReal ∘ (fun x => t - x) ∘ hA.eigenvalues) =
      t • (1 : Matrix n n 𝕜) - Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [RCLike.real_smul_eq_coe_mul]
    · simp [h]
  have hU : (hA.eigenvectorUnitary : Matrix n n 𝕜) * star (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hsp := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hsp
  rw [← hsp]

/-- Helper expressing `A + t • 1` via spectral functional calculus. -/
private lemma add_smul_one_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    A + t • (1 : Matrix n n 𝕜) = hA.cfc (fun x => x + t) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag :
      Matrix.diagonal (RCLike.ofReal ∘ (fun x => x + t) ∘ hA.eigenvalues) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) + t • (1 : Matrix n n 𝕜) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [RCLike.real_smul_eq_coe_mul]
    · simp [h]
  have hU : (hA.eigenvectorUnitary : Matrix n n 𝕜) * star (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hsp := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hsp
  rw [← hsp]

/-- Equivalence between `(t • 1 - A).PosSemidef` and `∀ i, λ_i(A) ≤ t`. -/
private lemma smul_one_sub_posSemidef_iff {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix n n 𝕜) - A).PosSemidef ↔ ∀ i : n, hA.eigenvalues i ≤ t := by
  rw [smul_one_sub_eq_cfc hA t]
  constructor
  · intro hpsd i
    have hdiag_psd : (Matrix.diagonal (RCLike.ofReal ∘ (fun x => t - x) ∘ hA.eigenvalues) :
        Matrix n n 𝕜).PosSemidef := by
      have hconj := hpsd.conjTranspose_mul_mul_same (hA.eigenvectorUnitary : Matrix n n 𝕜)
      simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hconj
      have hmul :
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
            ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
              Matrix.diagonal (RCLike.ofReal ∘ (fun x => t - x) ∘ hA.eigenvalues) *
              (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜) =
          Matrix.diagonal (RCLike.ofReal ∘ (fun x => t - x) ∘ hA.eigenvalues) := by
        have hU : (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
            (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
          Unitary.coe_star_mul_self hA.eigenvectorUnitary
        calc
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
              ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
                Matrix.diagonal (RCLike.ofReal ∘ (fun x => t - x) ∘ hA.eigenvalues) *
                (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
              (hA.eigenvectorUnitary : Matrix n n 𝕜)
              = ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜)) *
                Matrix.diagonal (RCLike.ofReal ∘ (fun x => t - x) ∘ hA.eigenvalues) *
                ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜)) := by
                  simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (RCLike.ofReal ∘ (fun x => t - x) ∘ hA.eigenvalues) := by
                  rw [hU, Matrix.one_mul, Matrix.mul_one]
      rwa [hmul] at hconj
    rw [Matrix.posSemidef_diagonal_iff] at hdiag_psd
    have hi : 0 ≤ t - hA.eigenvalues i :=
      (RCLike.ofReal_nonneg (K := 𝕜)).mp (by simpa using hdiag_psd i)
    linarith
  · intro hle
    exact hermitian_cfc_posSemidef_of_nonneg hA fun i => sub_nonneg.mpr (hle i)

/-- Unitary conjugation preserves positive definiteness (`U * D * Uᴴ` is `PosDef` iff `D` is `PosDef`). -/
private lemma unitary_conj_posDef_iff {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (U : Matrix.unitaryGroup n 𝕜) (D : Matrix n n 𝕜) :
    ((U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ).PosDef ↔ D.PosDef := by
  have hU1 : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hU2 : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hmul_inj : ∀ (M : Matrix n n 𝕜) (v : n → 𝕜),
      (U : Matrix n n 𝕜)ᴴ *ᵥ v = 0 → v = 0 := by
    intro _ v hv
    have h1 := congrArg (fun w => (U : Matrix n n 𝕜) *ᵥ w) hv
    simp only [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hmul_inj' : ∀ (v : n → 𝕜), (U : Matrix n n 𝕜) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h1 := congrArg (fun w => (U : Matrix n n 𝕜)ᴴ *ᵥ w) hv
    simp only [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  constructor
  · intro hPD
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hPD ⊢
    have hHerm : D.IsHermitian := by
      have h1 := congrArg (fun M => (U : Matrix n n 𝕜)ᴴ * M * (U : Matrix n n 𝕜)) hPD.1
      change (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ)ᴴ * (U : Matrix n n 𝕜) =
        (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ) * (U : Matrix n n 𝕜) at h1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at h1
      have hL : (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) * (Dᴴ * ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)))) = Dᴴ := by
        rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      have hR : (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) * (D * ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)))) = D := by
        rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      rw [hL, hR] at h1
      exact h1
    refine ⟨hHerm, fun v hv => ?_⟩
    have hUv : (U : Matrix n n 𝕜) *ᵥ v ≠ 0 := fun h0 => hv (hmul_inj' v h0)
    have hpos := hPD.2 hUv
    have hqf : star ((U : Matrix n n 𝕜) *ᵥ v) ⬝ᵥ (((U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ) *ᵥ ((U : Matrix n n 𝕜) *ᵥ v)) =
        star v ⬝ᵥ (D *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hU1, Matrix.vecMul_one]
    rwa [hqf] at hpos
  · intro hD
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hD ⊢
    have hHerm : ((U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ).IsHermitian := by
      change ((U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ)ᴴ = (U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD.1.eq, Matrix.mul_assoc]
    refine ⟨hHerm, fun v hv => ?_⟩
    have hUv : (U : Matrix n n 𝕜)ᴴ *ᵥ v ≠ 0 := fun h0 => hv (hmul_inj D v h0)
    have hpos := hD.2 hUv
    have hqf : star ((U : Matrix n n 𝕜)ᴴ *ᵥ v) ⬝ᵥ (D *ᵥ ((U : Matrix n n 𝕜)ᴴ *ᵥ v)) =
        star v ⬝ᵥ (((U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ) *ᵥ v) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rwa [hqf] at hpos

/-- Master lower-tail and two-sided Matrix-Hoeffding bounds under the conditional variance condition. -/
private lemma matrix_hoeffding_all_of_cond_var
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ r, Fintype (Ω r)]
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜]
    (p : ∀ r : ι, Ω r → ℝ)
    (hp0 : ∀ r x, 0 ≤ p r x)
    (hp1 : ∀ r, ∑ x : Ω r, p r x = 1)
    (Y : ∀ r : ι, Ω r → Matrix n n 𝕜)
    (hYherm : ∀ r x, (Y r x).IsHermitian)
    (hYmean : ∀ r, ∑ x : Ω r, p r x • Y r x = 0)
    (σ2 : ℝ) (hσ2 : 0 < σ2)
    (hvar : ∀ ω : ∀ r : ι, Ω r,
      ((σ2 • (1 : Matrix n n 𝕜)) -
        ((1 / 2 : ℝ) • ∑ r : ι,
          (Y r (ω r) * Y r (ω r) + ∑ x : Ω r, p r x • (Y r x * Y r x)))).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ ω : ∀ r : ι, Ω r,
      if ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
        hYherm r (ω r)).eigenvalues i
      then prodPMF p ω else 0) ≤
      (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) ∧
    1 - (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) ≤
      (∑ ω : ∀ r : ι, Ω r,
        if ((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef
        then prodPMF p ω else 0) ∧
    (∑ ω : ∀ r : ι, Ω r,
      if ∃ i : n, t ≤ |(isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
        hYherm r (ω r)).eigenvalues i|
      then prodPMF p ω else 0) ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) := by
  have hup := matrix_hoeffding_upper_of_cond_var p hp0 hp1 Y hYherm hYmean σ2 hσ2 hvar t ht
  let Yneg : ∀ r : ι, Ω r → Matrix n n 𝕜 := fun r x => -(Y r x)
  have hYneg_herm : ∀ r x, (Yneg r x).IsHermitian := fun r x => (hYherm r x).neg
  have hYneg_mean : ∀ r, ∑ x : Ω r, p r x • Yneg r x = 0 := by
    intro r
    simp only [Yneg, smul_neg, Finset.sum_neg_distrib, hYmean r, neg_zero]
  have hYneg_var : ∀ ω : ∀ r : ι, Ω r,
      ((σ2 • (1 : Matrix n n 𝕜)) -
        ((1 / 2 : ℝ) • ∑ r : ι,
          (Yneg r (ω r) * Yneg r (ω r) + ∑ x : Ω r, p r x • (Yneg r x * Yneg r x)))).PosSemidef := by
    intro ω
    simpa only [Yneg, neg_mul_neg] using hvar ω
  have hlo_raw := matrix_hoeffding_upper_of_cond_var p hp0 hp1 Yneg hYneg_herm hYneg_mean
    σ2 hσ2 hYneg_var t ht
  have hlo_psd :
      1 - (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) ≤
        (∑ ω : ∀ r : ι, Ω r,
          if ((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef
          then prodPMF p ω else 0) := by
    have hcomp :
        (∑ ω : ∀ r : ι, Ω r,
          if ((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef
          then prodPMF p ω else 0) +
        (∑ ω : ∀ r : ι, Ω r,
          if ¬((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef
          then prodPMF p ω else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ ω : ∀ r : ι, Ω r,
          (if ((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef then prodPMF p ω else 0) +
          (if ¬((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef then prodPMF p ω else 0) =
          prodPMF p ω := fun ω => by split_ifs <;> ring
      simp_rw [h1]
      exact prodPMF_sum_one hp1
    have hnot_le :
        (∑ ω : ∀ r : ι, Ω r,
          if ¬((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef
          then prodPMF p ω else 0) ≤
        (∑ ω : ∀ r : ι, Ω r,
          if ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Yneg r (ω r)) fun r _ =>
            hYneg_herm r (ω r)).eigenvalues i
          then prodPMF p ω else 0) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hpsd : ((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef
      · by_cases hex : ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Yneg r (ω r)) fun r _ =>
            hYneg_herm r (ω r)).eigenvalues i
        · simp [hpsd, hex, prodPMF_nonneg hp0 ω]
        · simp [hpsd, hex]
      · by_cases hex : ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Yneg r (ω r)) fun r _ =>
            hYneg_herm r (ω r)).eigenvalues i
        · simp [hpsd, hex]
        · exfalso
          apply hpsd
          have hall : ∀ i : n,
              (isHermitian_finset_sum Finset.univ (fun r => Yneg r (ω r)) fun r _ =>
                hYneg_herm r (ω r)).eigenvalues i ≤ t := fun i =>
            le_of_not_ge fun hgt => hex ⟨i, hgt⟩
          have hpsd' := (smul_one_sub_posSemidef_iff
            (isHermitian_finset_sum Finset.univ (fun r => Yneg r (ω r)) fun r _ =>
              hYneg_herm r (ω r)) t).mpr hall
          have hsum_neg : (∑ r : ι, Yneg r (ω r)) = -(∑ r : ι, Y r (ω r)) := by
            simp [Yneg, Finset.sum_neg_distrib]
          rw [hsum_neg, sub_neg_eq_add, add_comm] at hpsd'
          exact hpsd'
    linarith
  have htwo :
      (∑ ω : ∀ r : ι, Ω r,
        if ∃ i : n, t ≤ |(isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
          hYherm r (ω r)).eigenvalues i|
        then prodPMF p ω else 0) ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) := by
    have hunion :
        (∑ ω : ∀ r : ι, Ω r,
          if ∃ i : n, t ≤ |(isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
            hYherm r (ω r)).eigenvalues i|
          then prodPMF p ω else 0) ≤
        (∑ ω : ∀ r : ι, Ω r,
          if ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
            hYherm r (ω r)).eigenvalues i
          then prodPMF p ω else 0) +
        (∑ ω : ∀ r : ι, Ω r,
          if ∃ i : n, t ≤ (isHermitian_finset_sum Finset.univ (fun r => Yneg r (ω r)) fun r _ =>
            hYneg_herm r (ω r)).eigenvalues i
          then prodPMF p ω else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := prodPMF_nonneg hp0 ω
      set hX := isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ => hYherm r (ω r)
      set hXn := isHermitian_finset_sum Finset.univ (fun r => Yneg r (ω r)) fun r _ => hYneg_herm r (ω r)
      by_cases h1 : ∃ i : n, t ≤ hX.eigenvalues i
      · by_cases h2 : ∃ i : n, t ≤ hXn.eigenvalues i
        · by_cases ha : ∃ i : n, t ≤ |hX.eigenvalues i| <;> (simp [h1, h2, ha]; try linarith)
        · by_cases ha : ∃ i : n, t ≤ |hX.eigenvalues i| <;> (simp [h1, h2, ha]; try linarith)
      · by_cases h2 : ∃ i : n, t ≤ hXn.eigenvalues i
        · by_cases ha : ∃ i : n, t ≤ |hX.eigenvalues i| <;> (simp [h1, h2, ha]; try linarith)
        · have hnot : ¬∃ i : n, t ≤ |hX.eigenvalues i| := by
            rintro ⟨i, hi⟩
            rcases le_abs.mp hi with hpos | hneg
            · exact h1 ⟨i, hpos⟩
            · have hall_neg : ∀ j : n, hXn.eigenvalues j < t := fun j =>
                lt_of_not_ge fun hj => h2 ⟨j, hj⟩
              have hpd : (t • (1 : Matrix n n 𝕜) - (∑ r : ι, Yneg r (ω r))).PosDef := by
                rw [smul_one_sub_eq_cfc hXn t]
                simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
                  Matrix.star_eq_conjTranspose]
                rw [unitary_conj_posDef_iff, Matrix.posDef_diagonal_iff]
                intro j
                simp only [Function.comp_apply]
                exact (RCLike.ofReal_pos (K := 𝕜)).mpr (sub_pos.mpr (hall_neg j))
              have hsum_neg : (∑ r : ι, Yneg r (ω r)) = -(∑ r : ι, Y r (ω r)) := by
                simp [Yneg, Finset.sum_neg_distrib]
              rw [hsum_neg, sub_neg_eq_add, add_comm, add_smul_one_eq_cfc hX t] at hpd
              simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
                Matrix.star_eq_conjTranspose] at hpd
              rw [unitary_conj_posDef_iff, Matrix.posDef_diagonal_iff] at hpd
              have hgt : 0 < hX.eigenvalues i + t :=
                (RCLike.ofReal_pos (K := 𝕜)).mp (by simpa using hpd i)
              linarith
          simp [h1, h2, hnot]
    linarith
  exact ⟨hup, hlo_psd, htwo⟩

/-- **Theorem 1 (First-Principles Matrix-Hoeffding Inequality — Lemma A.2 / Mackey et al. 2014 Cor. 4.2 & Tropp 2012 Thm. 1.3)**:
Let `Y r` (`r : ι`) be independent mean-zero Hermitian `n × n` random matrices over `𝕜` (`ℝ` or `ℂ`)
with deterministic Hermitian bounds `Y r (x)^2 ⪯ A r^2` and variance parameter `σ² > 0` obeying
`(1 / 2) ∑ r, (A r^2 + E[Y r^2]) ⪯ σ² I`. Then for every `t ≥ 0`:
(i) **Upper tail (Eq. A1)**: `P(∃ i, λ_i(∑ Y_r) ≥ t) ≤ |n| * exp(-t² / (2 σ²))`;
(ii) **Lower Loewner PSD bound (Eqs. A2–A3)**: `P((∑ Y_r + t I) ⪰ 0) ≥ 1 - |n| * exp(-t² / (2 σ²))`;
(iii) **Two-sided operator-norm tail**: `P(∃ i, |λ_i(∑ Y_r)| ≥ t) ≤ 2 |n| * exp(-t² / (2 σ²))`. -/
theorem matrix_hoeffding_mackey_and_tropp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ r, Fintype (Ω r)]
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜]
    (p : ∀ r : ι, Ω r → ℝ)
    (hp0 : ∀ r x, 0 ≤ p r x)
    (hp1 : ∀ r, ∑ x : Ω r, p r x = 1)
    (Y : ∀ r : ι, Ω r → Matrix n n 𝕜)
    (A : ι → Matrix n n 𝕜)
    (hYherm : ∀ r x, (Y r x).IsHermitian)
    (hYmean : ∀ r, ∑ x : Ω r, p r x • Y r x = 0)
    (hYsq : ∀ r x, (A r * A r - Y r x * Y r x).PosSemidef)
    (σ2 : ℝ) (hσ2 : 0 < σ2)
    (hσ_bound : ((σ2 • (1 : Matrix n n 𝕜)) -
      ((1 / 2 : ℝ) • ∑ r : ι,
        (A r * A r + ∑ x : Ω r, p r x • (Y r x * Y r x)))).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ ω : ∀ r : ι, Ω r,
      if ∃ hX : (∑ r : ι, Y r (ω r)).IsHermitian, ∃ i : n, t ≤ hX.eigenvalues i
      then prodPMF p ω else 0) ≤
      (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) ∧
    1 - (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) ≤
      (∑ ω : ∀ r : ι, Ω r,
        if ((∑ r : ι, Y r (ω r)) + t • (1 : Matrix n n 𝕜)).PosSemidef
        then prodPMF p ω else 0) ∧
    (∑ ω : ∀ r : ι, Ω r,
      if ∃ hX : (∑ r : ι, Y r (ω r)).IsHermitian, ∃ i : n, t ≤ |hX.eigenvalues i|
      then prodPMF p ω else 0) ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * σ2))) := by
  have hvar : ∀ ω : ∀ r : ι, Ω r,
      ((σ2 • (1 : Matrix n n 𝕜)) -
        ((1 / 2 : ℝ) • ∑ r : ι,
          (Y r (ω r) * Y r (ω r) + ∑ x : Ω r, p r x • (Y r x * Y r x)))).PosSemidef := by
    intro ω
    have hdiff_psd :
        ((1 / 2 : ℝ) • ∑ r : ι, (A r * A r - Y r (ω r) * Y r (ω r))).PosSemidef := by
      have hsum_psd : ∀ s : Finset ι,
          (∑ r ∈ s, (A r * A r - Y r (ω r) * Y r (ω r))).PosSemidef := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n 𝕜).PosSemidef)
        | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact (hYsq a (ω a)).add ih
      exact (hsum_psd Finset.univ).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrew :
        (σ2 • (1 : Matrix n n 𝕜)) -
          ((1 / 2 : ℝ) • ∑ r : ι,
            (Y r (ω r) * Y r (ω r) + ∑ x : Ω r, p r x • (Y r x * Y r x))) =
        ((σ2 • (1 : Matrix n n 𝕜)) -
          ((1 / 2 : ℝ) • ∑ r : ι,
            (A r * A r + ∑ x : Ω r, p r x • (Y r x * Y r x)))) +
        ((1 / 2 : ℝ) • ∑ r : ι, (A r * A r - Y r (ω r) * Y r (ω r))) := by
      have hsum_eq :
          (∑ r : ι, (A r * A r + ∑ x : Ω r, p r x • (Y r x * Y r x))) -
          (∑ r : ι, (A r * A r - Y r (ω r) * Y r (ω r))) =
          ∑ r : ι, (Y r (ω r) * Y r (ω r) + ∑ x : Ω r, p r x • (Y r x * Y r x)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by abel
      rw [← hsum_eq, smul_sub]
      abel
    rw [hrew]
    exact hσ_bound.add hdiff_psd
  rcases matrix_hoeffding_all_of_cond_var p hp0 hp1 Y hYherm hYmean σ2 hσ2 hvar t ht with
    ⟨h1, h2, h3⟩
  refine ⟨?_, h2, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun ω _ => ?_) h1
    split_ifs with ha hb
    · exact le_rfl
    · exfalso; rcases ha with ⟨hX, i, hi⟩; exact hb ⟨i, hi⟩
    · exact prodPMF_nonneg hp0 ω
    · exact le_rfl
  · refine le_trans (Finset.sum_le_sum fun ω _ => ?_) h3
    split_ifs with ha hb
    · exact le_rfl
    · exfalso; rcases ha with ⟨hX, i, hi⟩; exact hb ⟨i, hi⟩
    · exact prodPMF_nonneg hp0 ω
    · exact le_rfl

/-! ## Section 2: Real Symmetric Spectral Norm, Lemma C.1, and Unconditional Lemma E.1 / Finite-Shot Kernel Concentration -/

/-- Exact spectral norm `‖A‖₂ = max_i |λ_i(A)|` of a real symmetric `n × n` matrix (`n ≥ 1`),
defined as `0` outside the symmetric `n ≥ 1` domain so it needs no proof arguments in theorem types. -/
noncomputable def symSpectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 1 ≤ n ∧ A.IsHermitian then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i : Fin n => |h.2.eigenvalues i|)
  else 0

/-- Unordered index pairs `(i, j)` with `i ≤ j` for symmetric `n × n` matrices. -/
abbrev SymPair (n : ℕ) : Type := { q : Fin n × Fin n // q.1 ≤ q.2 }

/-- Symmetric elementary basis matrix indexed by an unordered pair `q = (i, j)` with `i ≤ j`:
`E^{(ij)} = |i⟩⟨j| + |j⟩⟨i|` for `i < j`, and `|i⟩⟨i|` for `i = j`. -/
def symBasisMat {n : ℕ} (q : SymPair n) : Matrix (Fin n) (Fin n) ℝ :=
  if q.1.1 = q.1.2 then
    Matrix.of fun a b => if a = q.1.1 ∧ b = q.1.1 then 1 else 0
  else
    symElemE q.1.1 q.1.2

/-- Product Bernoulli probability weight on `SymPair n × Fin m → Bool` for `m` independent
measurement shots per unordered pair `(i, j)` (`i ≤ j`) with mean `K i j`. -/
def finiteShotPMF {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (ω : SymPair n × Fin m → Bool) : ℝ :=
  prodPMF (fun (r : SymPair n × Fin m) (b : Bool) =>
    if b then K r.1.1.1 r.1.1.2 else 1 - K r.1.1.1 r.1.1.2) ω

/-- Symmetric finite-shot empirical kernel matrix `K̂_m` obtained by averaging `m` independent
Bernoulli measurements per unordered entry `q = (i, j)` (`i ≤ j`). -/
noncomputable def empKernelMat {n : ℕ} (m : ℕ) (ω : SymPair n × Fin m → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ q : SymPair n,
    ((1 / (m : ℝ)) * ∑ k : Fin m, if ω (q, k) then (1 : ℝ) else 0) • symBasisMat q

/-- Clipping function `min 1 (max (-1) t)` used in Eqs. (11), (15), (19). -/
def clipUnit (t : ℝ) : ℝ := min 1 (max (-1) t)

/-! ### Private spectral norm and Lemma C.1 helpers -/

private lemma symSpectralNorm_eq_sup {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    symSpectralNorm A =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n => |hA.eigenvalues i|) := by
  simp only [symSpectralNorm, hn, hA, and_self, ↓reduceDIte]

private lemma abs_eigenvalue_le_symSpectralNorm {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (i : Fin n) :
    |hA.eigenvalues i| ≤ symSpectralNorm A := by
  rw [symSpectralNorm_eq_sup hn hA]
  exact Finset.le_sup' (f := fun j : Fin n => |hA.eigenvalues j|) (Finset.mem_univ i)

private lemma symSpectralNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ symSpectralNorm A := by
  unfold symSpectralNorm
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun j : Fin n => |h.2.eigenvalues j|) (Finset.mem_univ ⟨0, by omega⟩))
  · exact le_rfl

private lemma symSpectralNorm_le_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    symSpectralNorm A ≤ c ↔ ∀ i : Fin n, |hA.eigenvalues i| ≤ c := by
  rw [symSpectralNorm_eq_sup hn hA]
  simp [Finset.sup'_le_iff]

private lemma symSpectralNorm_lt_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    symSpectralNorm A < c ↔ ∀ i : Fin n, |hA.eigenvalues i| < c := by
  rw [symSpectralNorm_eq_sup hn hA]
  simp [Finset.sup'_lt_iff]

private lemma ortho_mulVec_normSq {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) i ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  have h1 : ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) =
      v ⬝ᵥ v := by
    have hU : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [Matrix.dotProduct_mulVec]
    have htr : ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ᵥ* (U : Matrix (Fin n) (Fin n) ℝ) =
        ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec]
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [htr, hU, Matrix.one_mulVec]
  simpa only [dotProduct, sq] using h1

private lemma ortho_conjTranspose_mulVec_normSq {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ v) i ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  have h1 : ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ v) ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ v) =
      v ⬝ᵥ v := by
    have hU : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    rw [Matrix.dotProduct_mulVec]
    have htr : ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ v) ᵥ* (U : Matrix (Fin n) (Fin n) ℝ)ᴴ =
        ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec]
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [htr, hU, Matrix.one_mulVec]
  simpa only [dotProduct, sq] using h1

private lemma mulVec_normSq_le_symSpectralNorm {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (v : Fin n → ℝ) :
    ∑ i : Fin n, (A *ᵥ v) i ^ 2 ≤ (symSpectralNorm A) ^ 2 * ∑ i : Fin n, (v i) ^ 2 := by
  set U := hA.eigenvectorUnitary
  set w : Fin n → ℝ := (U : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ v
  have hAv : A *ᵥ v = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      (Matrix.diagonal hA.eigenvalues *ᵥ w) := by
    have hsp := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] at hsp
    conv_lhs => rw [hsp]
    simp only [U, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hAv, ortho_mulVec_normSq U]
  have hw : ∑ i : Fin n, (w i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 :=
    ortho_conjTranspose_mulVec_normSq U v
  rw [← hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec_diagonal]
  rw [mul_pow]
  have hle : (hA.eigenvalues i) ^ 2 ≤ (symSpectralNorm A) ^ 2 := by
    rw [← sq_abs (hA.eigenvalues i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue_le_symSpectralNorm hn hA i) 2
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma symSpectralNorm_le_of_mulVec {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ v : Fin n → ℝ, ∑ i : Fin n, (A *ᵥ v) i ^ 2 ≤ c ^ 2 * ∑ i : Fin n, (v i) ^ 2) :
    symSpectralNorm A ≤ c := by
  rw [symSpectralNorm_le_iff hn hA]
  intro k
  set U := hA.eigenvectorUnitary
  set e : Fin n → ℝ := Pi.single k (1 : ℝ)
  set v : Fin n → ℝ := (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e
  have hv_norm : ∑ i : Fin n, (v i) ^ 2 = 1 := by
    rw [ortho_mulVec_normSq U]
    simp [e, Pi.single_apply]
  have hAv : A *ᵥ v = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (hA.eigenvalues k • e) := by
    have hsp := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] at hsp
    have hU : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    calc A *ᵥ v
        = ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
            (U : Matrix (Fin n) (Fin n) ℝ)ᴴ) *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e) := by
            conv_lhs => rw [hsp]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ e) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ (hA.eigenvalues k • e) := by
            congr 1; ext i
            simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
            split_ifs with hik
            · subst hik; simp
            · simp
  have hAv_norm : ∑ i : Fin n, (A *ᵥ v) i ^ 2 = (hA.eigenvalues k) ^ 2 := by
    rw [hAv, ortho_mulVec_normSq U]
    simp [e, Pi.single_apply]
  have hsq : (hA.eigenvalues k) ^ 2 ≤ c ^ 2 := by
    have h1 := hbound v
    rw [hAv_norm, hv_norm, mul_one] at h1
    exact h1
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (hA.eigenvalues k)]

private lemma symSpectralNorm_le_frobenius {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    symSpectralNorm A ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) := by
  rw [symSpectralNorm_le_iff hn hA]
  intro k
  have htr_eig : ∑ i : Fin n, (hA.eigenvalues i) ^ 2 = (A * A).trace := by
    have hA2 : A * A = hA.cfc (fun x => x ^ 2) := by
      calc A * A = hA.cfc (fun x => x) * hA.cfc (fun x => x) := by rw [hermitian_cfc_id_eq hA]
        _ = hA.cfc (fun x => x * x) := hermitian_cfc_mul_eq hA _ _
        _ = hA.cfc (fun x => x ^ 2) := by simp only [sq]
    rw [hA2, hermitian_cfc_trace_eq]
    simp
  have htr_frob : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : A j i = A i j := by
      have h := congrFun (congrFun hA.eq i) j
      simpa [Matrix.conjTranspose_apply] using h
    rw [hsym, sq]
  have hsq_le : (hA.eigenvalues k) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    rw [← htr_frob, ← htr_eig]
    exact Finset.single_le_sum (f := fun i => (hA.eigenvalues i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  calc |hA.eigenvalues k|
      = Real.sqrt ((hA.eigenvalues k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) := Real.sqrt_le_sqrt hsq_le

private lemma cauchy_schwarz_fin {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, (u i) ^ 2) * (∑ i : Fin n, (v i) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private lemma abs_dotProduct_le_sqrt_mul {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (∑ i : Fin n, (u i) ^ 2) * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  have hu : 0 ≤ ∑ i : Fin n, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : |u ⬝ᵥ v| ^ 2 ≤ (Real.sqrt (∑ i : Fin n, (u i) ^ 2) *
      Real.sqrt (∑ i : Fin n, (v i) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    exact cauchy_schwarz_fin u v
  have hrhs : 0 ≤ Real.sqrt (∑ i : Fin n, (u i) ^ 2) * Real.sqrt (∑ i : Fin n, (v i) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (u ⬝ᵥ v)]

private lemma symSpectralNorm_add_le {n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    symSpectralNorm (A + B) ≤ symSpectralNorm A + symSpectralNorm B := by
  refine symSpectralNorm_le_of_mulVec hn (hA.add hB)
    (add_nonneg (symSpectralNorm_nonneg A) (symSpectralNorm_nonneg B)) fun v => ?_
  have h1 := mulVec_normSq_le_symSpectralNorm hn hA v
  have h2 := mulVec_normSq_le_symSpectralNorm hn hB v
  have hcs := abs_dotProduct_le_sqrt_mul (A *ᵥ v) (B *ᵥ v)
  have hv_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA_nn : 0 ≤ symSpectralNorm A := symSpectralNorm_nonneg A
  have hB_nn : 0 ≤ symSpectralNorm B := symSpectralNorm_nonneg B
  have hsqA : Real.sqrt (∑ i : Fin n, (A *ᵥ v) i ^ 2) ≤
      symSpectralNorm A * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
    calc Real.sqrt (∑ i : Fin n, (A *ᵥ v) i ^ 2)
        ≤ Real.sqrt ((symSpectralNorm A) ^ 2 * ∑ i : Fin n, (v i) ^ 2) := Real.sqrt_le_sqrt h1
      _ = symSpectralNorm A * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_nn]
  have hsqB : Real.sqrt (∑ i : Fin n, (B *ᵥ v) i ^ 2) ≤
      symSpectralNorm B * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
    calc Real.sqrt (∑ i : Fin n, (B *ᵥ v) i ^ 2)
        ≤ Real.sqrt ((symSpectralNorm B) ^ 2 * ∑ i : Fin n, (v i) ^ 2) := Real.sqrt_le_sqrt h2
      _ = symSpectralNorm B * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_nn]
  have hcross : (A *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤
      symSpectralNorm A * symSpectralNorm B * ∑ i : Fin n, (v i) ^ 2 := by
    calc (A *ᵥ v) ⬝ᵥ (B *ᵥ v)
        ≤ |(A *ᵥ v) ⬝ᵥ (B *ᵥ v)| := le_abs_self _
      _ ≤ Real.sqrt (∑ i : Fin n, (A *ᵥ v) i ^ 2) * Real.sqrt (∑ i : Fin n, (B *ᵥ v) i ^ 2) := hcs
      _ ≤ (symSpectralNorm A * Real.sqrt (∑ i : Fin n, (v i) ^ 2)) *
          (symSpectralNorm B * Real.sqrt (∑ i : Fin n, (v i) ^ 2)) :=
            mul_le_mul hsqA hsqB (Real.sqrt_nonneg _) (mul_nonneg hA_nn (Real.sqrt_nonneg _))
      _ = (symSpectralNorm A * symSpectralNorm B) *
          (Real.sqrt (∑ i : Fin n, (v i) ^ 2) * Real.sqrt (∑ i : Fin n, (v i) ^ 2)) := by ring
      _ = symSpectralNorm A * symSpectralNorm B * ∑ i : Fin n, (v i) ^ 2 := by
            rw [Real.mul_self_sqrt hv_nn]
  have hexp : ∑ i : Fin n, ((A + B) *ᵥ v) i ^ 2 =
      (∑ i : Fin n, (A *ᵥ v) i ^ 2) + 2 * ((A *ᵥ v) ⬝ᵥ (B *ᵥ v)) +
      (∑ i : Fin n, (B *ᵥ v) i ^ 2) := by
    simp only [Matrix.add_mulVec, Pi.add_apply, dotProduct, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  nlinarith

private lemma symSpectralNorm_neg {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    symSpectralNorm (-A) = symSpectralNorm A := by
  apply le_antisymm
  · refine symSpectralNorm_le_of_mulVec hn hA.neg (symSpectralNorm_nonneg A) fun v => ?_
    have h := mulVec_normSq_le_symSpectralNorm hn hA v
    simpa [Matrix.neg_mulVec] using h
  · refine symSpectralNorm_le_of_mulVec hn hA (symSpectralNorm_nonneg (-A)) fun v => ?_
    have h := mulVec_normSq_le_symSpectralNorm hn hA.neg v
    simpa [Matrix.neg_mulVec] using h

private lemma symSpectralNorm_smul {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    symSpectralNorm (c • A) = |c| * symSpectralNorm A := by
  apply le_antisymm
  · refine symSpectralNorm_le_of_mulVec hn (hA.smul (IsSelfAdjoint.all c))
      (mul_nonneg (abs_nonneg c) (symSpectralNorm_nonneg A)) fun v => ?_
    have h := mulVec_normSq_le_symSpectralNorm hn hA v
    have hsc : ∑ i : Fin n, ((c • A) *ᵥ v) i ^ 2 = c ^ 2 * ∑ i : Fin n, (A *ᵥ v) i ^ 2 := by
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [hsc, mul_pow, sq_abs]
    nlinarith [sq_nonneg c]
  · by_cases hc : c = 0
    · subst hc
      simp [symSpectralNorm_nonneg]
    · have hcinv : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcinv]
      refine symSpectralNorm_le_of_mulVec hn hA
        (div_nonneg (symSpectralNorm_nonneg (c • A)) hcinv.le) fun v => ?_
      have h := mulVec_normSq_le_symSpectralNorm hn (hA.smul (IsSelfAdjoint.all c)) v
      have hsc : ∑ i : Fin n, ((c • A) *ᵥ v) i ^ 2 = c ^ 2 * ∑ i : Fin n, (A *ᵥ v) i ^ 2 := by
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
      rw [hsc] at h
      rw [div_pow, sq_abs, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hc)]
      linarith

private lemma symSpectralNorm_sub_le {n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    symSpectralNorm (A - B) ≤ symSpectralNorm A + symSpectralNorm B := by
  rw [sub_eq_add_neg]
  have h1 := symSpectralNorm_add_le hn hA hB.neg
  rwa [symSpectralNorm_neg hn hB] at h1

private lemma symSpectralNorm_triple_le {n : ℕ} (hn : 1 ≤ n)
    {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hABC : (A * B * C).IsHermitian) :
    symSpectralNorm (A * B * C) ≤
      symSpectralNorm A * symSpectralNorm B * symSpectralNorm C := by
  have hA_nn := symSpectralNorm_nonneg A
  have hB_nn := symSpectralNorm_nonneg B
  have hC_nn := symSpectralNorm_nonneg C
  refine symSpectralNorm_le_of_mulVec hn hABC (by positivity) fun v => ?_
  have h1 := mulVec_normSq_le_symSpectralNorm hn hA (B *ᵥ (C *ᵥ v))
  have h2 := mulVec_normSq_le_symSpectralNorm hn hB (C *ᵥ v)
  have h3 := mulVec_normSq_le_symSpectralNorm hn hC v
  have hrew : (A * B * C) *ᵥ v = A *ᵥ (B *ᵥ (C *ᵥ v)) := by
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hrew]
  calc ∑ i : Fin n, (A *ᵥ (B *ᵥ (C *ᵥ v))) i ^ 2
      ≤ (symSpectralNorm A) ^ 2 * ∑ i : Fin n, (B *ᵥ (C *ᵥ v)) i ^ 2 := h1
    _ ≤ (symSpectralNorm A) ^ 2 * ((symSpectralNorm B) ^ 2 * ∑ i : Fin n, (C *ᵥ v) i ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ ≤ (symSpectralNorm A) ^ 2 *
          ((symSpectralNorm B) ^ 2 * ((symSpectralNorm C) ^ 2 * ∑ i : Fin n, (v i) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (sq_nonneg _)
    _ = (symSpectralNorm A * symSpectralNorm B * symSpectralNorm C) ^ 2 *
          ∑ i : Fin n, (v i) ^ 2 := by ring

/-- **Lemma C.1 (Neumann Resolvent Spectral Perturbation Bound)**:
For symmetric invertible `A, B ∈ ℝ^{n × n}` with `‖A⁻¹‖₂ * ‖A - B‖₂ < 1`,
`‖A⁻¹ - B⁻¹‖₂ ≤ (‖A⁻¹‖₂² * ‖A - B‖₂) / (1 - ‖A⁻¹‖₂ * ‖A - B‖₂)`. -/
private lemma lemmaC1_resolvent_spectral_bound {n : ℕ} (hn : 1 ≤ n)
    {A B A_inv B_inv : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAi : A_inv.IsHermitian) (hBi : B_inv.IsHermitian)
    (hAiA : A_inv * A = 1) (hBBi : B * B_inv = 1)
    (hlt : symSpectralNorm A_inv * symSpectralNorm (A - B) < 1) :
    symSpectralNorm (A_inv - B_inv) ≤
      (symSpectralNorm A_inv ^ 2 * symSpectralNorm (A - B)) /
        (1 - symSpectralNorm A_inv * symSpectralNorm (A - B)) := by
  have hres : A_inv - B_inv = A_inv * (B - A) * B_inv :=
    (depolarized_kernel_resolvent_and_domain_audit.2.1 A B A_inv B_inv hAiA hBBi)
  have hBA_herm : (B - A).IsHermitian := hB.sub hA
  have hprod_herm : (A_inv * (B - A) * B_inv).IsHermitian := by
    rw [← hres]; exact hAi.sub hBi
  have htriple := symSpectralNorm_triple_le hn hAi hBA_herm hBi hprod_herm
  have hBA_eq : symSpectralNorm (B - A) = symSpectralNorm (A - B) := by
    have hneg : B - A = -(A - B) := by abel
    rw [hneg, symSpectralNorm_neg hn (hA.sub hB)]
  have hBi_le : symSpectralNorm B_inv ≤ symSpectralNorm A_inv + symSpectralNorm (A_inv - B_inv) := by
    have hrew : B_inv = A_inv - (A_inv - B_inv) := by abel
    conv_lhs => rw [hrew]
    exact symSpectralNorm_sub_le hn hAi (hAi.sub hBi)
  have hAi_nn := symSpectralNorm_nonneg A_inv
  have hAB_nn := symSpectralNorm_nonneg (A - B)
  have hstep : symSpectralNorm (A_inv - B_inv) ≤
      symSpectralNorm A_inv * symSpectralNorm (A - B) *
        (symSpectralNorm A_inv + symSpectralNorm (A_inv - B_inv)) := by
    rw [hres]
    refine le_trans htriple ?_
    rw [hBA_eq, ← hres]
    exact mul_le_mul_of_nonneg_left hBi_le (mul_nonneg hAi_nn hAB_nn)
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  nlinarith

private lemma onesMat_isHermitian (n : ℕ) : (onesMat n).IsHermitian := by
  ext i j; simp [onesMat]

private lemma worstRegMat_isHermitian (n : ℕ) (D lam : ℝ) :
    (worstRegMat n D lam).IsHermitian := by
  unfold worstRegMat
  exact ((onesMat_isHermitian n).smul (IsSelfAdjoint.all _)).add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))

private lemma worstRegInv_isHermitian (n : ℕ) (D lam : ℝ) :
    (worstRegInv n D lam).IsHermitian := by
  unfold worstRegInv
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
    ((onesMat_isHermitian n).smul (IsSelfAdjoint.all _))

private lemma worstKernel_spectralNorm_le {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 0 < D) :
    symSpectralNorm ((1 / D) • onesMat n) ≤ (n : ℝ) / D := by
  refine symSpectralNorm_le_of_mulVec hn
    ((onesMat_isHermitian n).smul (IsSelfAdjoint.all (1 / D))) (by positivity) fun v => ?_
  have hmv : ∀ i : Fin n, (((1 / D) • onesMat n) *ᵥ v) i = (1 / D) * ∑ j : Fin n, v j := by
    intro i
    simp [Matrix.mulVec, dotProduct, onesMat, ← Finset.mul_sum]
  simp_rw [hmv, mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcs : (∑ j : Fin n, v j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (v j) ^ 2 := by
    have h := cauchy_schwarz_fin (fun _ : Fin n => (1 : ℝ)) v
    simpa using h
  have h1 : (n : ℝ) * ((1 / D) ^ 2 * (∑ j : Fin n, v j) ^ 2) ≤
      (n : ℝ) * ((1 / D) ^ 2 * ((n : ℝ) * ∑ j : Fin n, (v j) ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)) (Nat.cast_nonneg _)
  refine le_trans h1 ?_
  have heq : (n : ℝ) * ((1 / D) ^ 2 * ((n : ℝ) * ∑ j : Fin n, (v j) ^ 2)) =
      ((n : ℝ) / D) ^ 2 * ∑ j : Fin n, (v j) ^ 2 := by ring
  linarith

private lemma psd_unitDiag_spectralNorm_le {n : ℕ} (hn : 1 ≤ n)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (hdiag : ∀ i : Fin n, K i i ≤ 1) :
    symSpectralNorm K ≤ (n : ℝ) := by
  rw [symSpectralNorm_le_iff hn hK.isHermitian]
  intro k
  have hk0 : 0 ≤ hK.isHermitian.eigenvalues k := hK.eigenvalues_nonneg k
  rw [abs_of_nonneg hk0]
  have htr : ∑ i : Fin n, hK.isHermitian.eigenvalues i = K.trace := by
    have h := hermitian_cfc_trace_eq hK.isHermitian (fun x => x)
    rw [hermitian_cfc_id_eq hK.isHermitian] at h
    simpa using h.symm
  calc hK.isHermitian.eigenvalues k
      ≤ ∑ i : Fin n, hK.isHermitian.eigenvalues i :=
          Finset.single_le_sum (f := fun i => hK.isHermitian.eigenvalues i)
            (fun i _ => hK.eigenvalues_nonneg i) (Finset.mem_univ k)
    _ = ∑ i : Fin n, K i i := htr
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
    _ = (n : ℝ) := by simp

private lemma worstRegInv_spectralNorm_le {n : ℕ} (hn : 1 ≤ n) {D lam : ℝ}
    (hD : 0 < D) (hlam : 0 < lam) :
    symSpectralNorm (worstRegInv n D lam) ≤ 1 / lam := by
  refine symSpectralNorm_le_of_mulVec hn (worstRegInv_isHermitian n D lam) (by positivity) fun v => ?_
  set c : ℝ := 1 / (lam * (D * lam + (n : ℝ)))
  set S : ℝ := ∑ j : Fin n, v j
  have hmv : ∀ i : Fin n, (worstRegInv n D lam *ᵥ v) i = (1 / lam) * v i - c * S := by
    intro i
    simp only [worstRegInv, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, c, S]
    congr 2
    simp [Matrix.mulVec, dotProduct, onesMat]
  have hexp : ∑ i : Fin n, (worstRegInv n D lam *ᵥ v) i ^ 2 =
      (1 / lam) ^ 2 * (∑ i : Fin n, (v i) ^ 2) - (2 * c / lam - c ^ 2 * (n : ℝ)) * S ^ 2 := by
    simp_rw [hmv]
    have hterm : ∀ i : Fin n, ((1 / lam) * v i - c * S) ^ 2 =
        (1 / lam) ^ 2 * (v i) ^ 2 - (2 * c / lam) * S * v i + c ^ 2 * S ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [S]
    ring
  rw [hexp]
  have hden : 0 < D * lam + (n : ℝ) := by positivity
  have hcoeff : 0 ≤ 2 * c / lam - c ^ 2 * (n : ℝ) := by
    have hrew : 2 * c / lam - c ^ 2 * (n : ℝ) =
        (2 * D * lam + (n : ℝ)) / (lam ^ 2 * (D * lam + (n : ℝ)) ^ 2) := by
      simp only [c]; field_simp [hlam.ne', hden.ne']; ring
    rw [hrew]
    positivity
  nlinarith [sq_nonneg S]

private lemma one_sub_two_lam_worstRegInv_spectralNorm_le {n : ℕ} (hn : 1 ≤ n)
    {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    symSpectralNorm (1 - (2 * lam) • worstRegInv n D lam) ≤ 1 := by
  have hden : 0 < D * lam + (n : ℝ) := by positivity
  set a : ℝ := 2 / (D * lam + (n : ℝ))
  have hmat_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - (2 * lam) • worstRegInv n D lam =
      (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + a • onesMat n := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      worstRegInv, onesMat, Matrix.of_apply, a]
    field_simp [hlam.ne', hden.ne']
    ring
  refine symSpectralNorm_le_of_mulVec hn
    (Matrix.isHermitian_one.sub ((worstRegInv_isHermitian n D lam).smul (IsSelfAdjoint.all (2 * lam))))
    (by norm_num) fun v => ?_
  rw [hmat_eq]
  set S : ℝ := ∑ j : Fin n, v j
  have hmv : ∀ i : Fin n,
      (((-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + a • onesMat n) *ᵥ v) i = -v i + a * S := by
    intro i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, onesMat, S]
  have hexp : ∑ i : Fin n,
      (((-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + a • onesMat n) *ᵥ v) i ^ 2 =
      (∑ i : Fin n, (v i) ^ 2) + a * (a * (n : ℝ) - 2) * S ^ 2 := by
    simp_rw [hmv]
    have hterm : ∀ i : Fin n, (-v i + a * S) ^ 2 =
        (v i) ^ 2 - 2 * a * S * v i + a ^ 2 * S ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [S]
    ring
  rw [hexp, one_pow, one_mul]
  have ha_nn : 0 ≤ a := by positivity
  have han : a * (n : ℝ) - 2 ≤ 0 := by
    have hrew : a * (n : ℝ) - 2 = -(2 * D * lam) / (D * lam + (n : ℝ)) := by
      simp only [a]; field_simp [hden.ne']; ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le
  nlinarith [sq_nonneg S, mul_nonpos_of_nonneg_of_nonpos ha_nn han]

/-! ### Private finite-shot Bernoulli & symmetric basis helpers -/

private lemma symElemE_isHermitian {n : ℕ} (i j : Fin n) : (symElemE i j).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, symElemE, Matrix.of_apply]
  by_cases h1 : a = i ∧ b = j <;> by_cases h2 : a = j ∧ b = i <;>
    simp [h1, h2, and_comm, add_comm]

private lemma symBasisMat_isHermitian {n : ℕ} (q : SymPair n) : (symBasisMat q).IsHermitian := by
  unfold symBasisMat
  split_ifs with heq
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    by_cases h1 : a = q.1.1 ∧ b = q.1.1 <;> simp [h1, and_comm]
  · exact symElemE_isHermitian q.1.1 q.1.2

private lemma symBasisMat_sq {n : ℕ} (q : SymPair n) :
    symBasisMat q * symBasisMat q =
      if q.1.1 = q.1.2 then
        Matrix.of fun a b => if a = q.1.1 ∧ b = q.1.1 then (1 : ℝ) else 0
      else
        Matrix.of fun a b =>
          (if a = q.1.1 ∧ b = q.1.1 then (1 : ℝ) else 0) +
          (if a = q.1.2 ∧ b = q.1.2 then (1 : ℝ) else 0) := by
  unfold symBasisMat
  split_ifs with heq
  · ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single q.1.1]
    · by_cases ha : a = q.1.1 <;> by_cases hb : b = q.1.1 <;> simp [ha, hb]
    · intro c _ hcq; simp [hcq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h := lemmaE1_diagonal_audit_and_shot_budgets.1 q.1.1 q.1.2 heq
    rw [h]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, symElemE, Matrix.of_apply]
    by_cases ha1 : a = q.1.1 <;> by_cases hb1 : b = q.1.1 <;>
      by_cases ha2 : a = q.1.2 <;> by_cases hb2 : b = q.1.2 <;>
      simp [heq, Ne.symm heq, ha1, hb1, ha2, hb2] <;> norm_num

private lemma symBasisMat_sum_sq (n : ℕ) :
    ∑ q : SymPair n, symBasisMat q * symBasisMat q = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [symBasisMat_sq]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one]
    have hterm : ∀ q : SymPair n,
        (if q.1.1 = q.1.2 then Matrix.of (fun x y => if x = q.1.1 ∧ y = q.1.1 then (1 : ℝ) else 0)
         else Matrix.of (fun x y =>
            (if x = q.1.1 ∧ y = q.1.1 then (1 : ℝ) else 0) +
            (if x = q.1.2 ∧ y = q.1.2 then (1 : ℝ) else 0))) a a =
        if q.1.1 = a ∨ q.1.2 = a then 1 else 0 := by
      intro ⟨⟨i, j⟩, hij⟩
      by_cases h : i = j
      · subst h
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia, Ne.symm hia]
      · by_cases hia : i = a
        · subst hia; simp [h, Ne.symm h]
        · by_cases hja : j = a
          · subst hja; simp [h, Ne.symm h]
          · simp [h, hia, hja, Ne.symm hia, Ne.symm hja]
    simp_rw [hterm]
    -- Count pairs (i, j) with i ≤ j and (i = a ∨ j = a): in bijection with Fin n!
    let e : Fin n ≃ { q : SymPair n // q.1.1 = a ∨ q.1.2 = a } :=
      { toFun := fun k =>
          if hk : k ≤ a then ⟨⟨(k, a), hk⟩, Or.inr rfl⟩
          else ⟨⟨(a, k), le_of_not_ge hk⟩, Or.inl rfl⟩
        invFun := fun ⟨⟨⟨i, j⟩, _⟩, _⟩ => if i = a then j else i
        left_inv := fun k => by
          by_cases hk : k ≤ a
          · simp only [hk, ↓reduceDIte]
            by_cases hka : k = a <;> simp [hka]
          · simp [hk]
        right_inv := fun ⟨⟨⟨i, j⟩, hij⟩, hmem⟩ => by
          rcases hmem with rfl | rfl
          · by_cases hja : j ≤ i
            · have heq : j = i := le_antisymm hja hij
              subst heq; simp
            · simp [hja]
          · by_cases hia : i = j
            · subst hia; simp
            · simp [hia, hij] }
    have hcount :
        (∑ q : SymPair n, if q.1.1 = a ∨ q.1.2 = a then (1 : ℝ) else 0) =
        ∑ _ : { q : SymPair n // q.1.1 = a ∨ q.1.2 = a }, (1 : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_subtype]
    rw [hcount, ← Fintype.sum_equiv e (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => rfl)]
    simp
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, _⟩ _ => ?_
    split_ifs with hij
    · simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro ha hb; exact hab (ha.trans hb.symm)
    · simp only [Matrix.of_apply]
      have h1 : ¬(a = i ∧ b = i) := fun ⟨ha, hb⟩ => hab (ha.trans hb.symm)
      have h2 : ¬(a = j ∧ b = j) := fun ⟨ha, hb⟩ => hab (ha.trans hb.symm)
      simp [h1, h2]

private lemma symBasisMat_reconstruct {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    ∑ q : SymPair n, M q.1.1 q.1.2 • symBasisMat q = M := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases le_total a b with hab | hba
  · let q0 : SymPair n := ⟨(a, b), hab⟩
    rw [Finset.sum_eq_single q0]
    · simp only [q0, symBasisMat]
      split_ifs with heq
      · subst heq; simp
      · simp [symElemE, heq, Ne.symm heq]
    · intro ⟨⟨i, j⟩, hij⟩ _ hne
      have hzero : symBasisMat ⟨(i, j), hij⟩ a b = 0 := by
        simp only [symBasisMat]
        split_ifs with heq
        · simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro hai hbi
          apply hne
          ext <;> simp [q0, hai, hbi, heq]
        · simp only [symElemE, Matrix.of_apply]
          have h1 : ¬(a = i ∧ b = j) := by
            rintro ⟨rfl, rfl⟩; exact hne rfl
          have h2 : ¬(a = j ∧ b = i) := by
            rintro ⟨rfl, rfl⟩
            exact heq (le_antisymm hij hab)
          simp [h1, h2]
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let q0 : SymPair n := ⟨(b, a), hba⟩
    rw [Finset.sum_eq_single q0]
    · have hsym : M b a = M a b := by
        have h := congrFun (congrFun hM.eq a) b
        simpa [Matrix.conjTranspose_apply] using h
      simp only [q0, symBasisMat, hsym]
      split_ifs with heq
      · subst heq; simp
      · simp [symElemE, heq, Ne.symm heq]
    · intro ⟨⟨i, j⟩, hij⟩ _ hne
      have hzero : symBasisMat ⟨(i, j), hij⟩ a b = 0 := by
        simp only [symBasisMat]
        split_ifs with heq
        · simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro hai hbi
          apply hne
          ext <;> simp [q0, hai, hbi, heq]
        · simp only [symElemE, Matrix.of_apply]
          have h1 : ¬(a = i ∧ b = j) := by
            rintro ⟨rfl, rfl⟩
            exact heq (le_antisymm hij hba)
          have h2 : ¬(a = j ∧ b = i) := by
            rintro ⟨rfl, rfl⟩; exact hne rfl
          simp [h1, h2]
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma empKernelMat_isHermitian {n : ℕ} (m : ℕ) (ω : SymPair n × Fin m → Bool) :
    (empKernelMat m ω).IsHermitian :=
  isHermitian_finset_sum Finset.univ _ fun q _ =>
    (symBasisMat_isHermitian q).smul (IsSelfAdjoint.all _)

private lemma empKernelMat_sub_eq_sum {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) {m : ℕ} (hm : 1 ≤ m) (ω : SymPair n × Fin m → Bool) :
    empKernelMat m ω - K =
      ∑ r : SymPair n × Fin m,
        ((1 / (m : ℝ)) * ((if ω r then (1 : ℝ) else 0) - K r.1.1.1 r.1.1.2)) •
          symBasisMat r.1 := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  conv_lhs => rw [← symBasisMat_reconstruct hK]
  unfold empKernelMat
  rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [← sub_smul, ← Finset.sum_smul]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub]
  field_simp [hm_ne]

/-- Exact Bernoulli variance-plus-square identity:
for every `b : Bool` and `μ ∈ [0, 1]`, `((if b then 1 else 0) - μ)² + μ (1 - μ) ≤ 1`. -/
private lemma bernoulli_sq_add_var_le_one (b : Bool) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ((if b then (1 : ℝ) else 0) - μ) ^ 2 + μ * (1 - μ) ≤ 1 := by
  cases b <;> simp <;> nlinarith

/-- First-principles scalar Hoeffding MGF lemma for `Bernoulli(p)` (`p ∈ [0, 1]`):
`p * exp t + (1 - p) ≤ exp (t * p + t² / 8)`. -/
private lemma hoeffding_bernoulli_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp t + (1 - p) ≤ Real.exp (t * p + t ^ 2 / 8) := by
  by_cases hp_zero : p = 0
  · subst hp_zero
    simp only [zero_mul, sub_zero, zero_add, mul_zero]
    exact Real.one_le_exp (by positivity)
  by_cases hp_one : p = 1
  · subst hp_one
    simp only [one_mul, sub_self, add_zero, mul_one]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg t])
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
  have h1mp_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp_one]
  let denom : ℝ → ℝ := fun x => p * Real.exp x + (1 - p)
  have hden_pos : ∀ x : ℝ, 0 < denom x := fun x => by
    have : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
    linarith
  let ψ : ℝ → ℝ := fun x => x * p + x ^ 2 / 8 - Real.log (denom x)
  let ψ' : ℝ → ℝ := fun x => p + x / 4 - p * Real.exp x / denom x
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := by
    intro x
    have hden_d : HasDerivAt denom (p * Real.exp x) x := by
      have h := ((Real.hasDerivAt_exp x).const_mul p).add (hasDerivAt_const x (1 - p))
      convert h using 1; ring
    have hlog_d : HasDerivAt (fun y => Real.log (denom y)) (p * Real.exp x / denom x) x :=
      hden_d.log (ne_of_gt (hden_pos x))
    have hpoly_d : HasDerivAt (fun y : ℝ => y * p + y ^ 2 / 8) (p + x / 4) x := by
      have h1 : HasDerivAt (fun y : ℝ => y * p) p x := by
        simpa using (hasDerivAt_id' x).mul_const p
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (x / 4) x := by
        convert (hasDerivAt_pow 2 x).div_const 8 using 1; ring
      exact h1.add h2
    exact hpoly_d.sub hlog_d
  have hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ'
      (1 / 4 - (p * Real.exp x / denom x) * (1 - p * Real.exp x / denom x)) x := by
    intro x
    have hden_ne : denom x ≠ 0 := ne_of_gt (hden_pos x)
    have hnum_d : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden_d : HasDerivAt denom (p * Real.exp x) x := by
      have h := hnum_d.add (hasDerivAt_const x (1 - p))
      convert h using 1; ring
    have hq_d := hnum_d.div hden_d hden_ne
    have hlin_d : HasDerivAt (fun y : ℝ => p + y / 4) (1 / 4) x := by
      have h := (hasDerivAt_const x p).add ((hasDerivAt_id' x).div_const 4)
      convert h using 1; ring
    convert hlin_d.sub hq_d using 1
    simp only [denom]
    field_simp [hden_ne]
  have hψ'_mono : Monotone ψ' := by
    apply monotone_of_deriv_nonneg
    · intro x; exact (hψ'_deriv x).differentiableAt
    · intro x
      rw [(hψ'_deriv x).deriv]
      set q := p * Real.exp x / denom x
      nlinarith [sq_nonneg (q - 1 / 2)]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', denom]
  have hψ0 : ψ 0 = 0 := by simp [ψ, denom]
  have hψ_nonneg : 0 ≤ ψ t := by
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn ψ (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hψ_deriv x).deriv]
          have hge : ψ' 0 ≤ ψ' x := hψ'_mono (le_of_lt (by simpa using hx))
          linarith
      have := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
      linarith
    · have hanti : AntitoneOn ψ (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hψ_deriv x).deriv]
          have hle : ψ' x ≤ ψ' 0 := hψ'_mono (le_of_lt (by simpa using hx))
          linarith
      have := hanti ht (le_rfl : (0 : ℝ) ∈ Set.Iic 0) ht
      linarith
  have hlog_le : Real.log (denom t) ≤ t * p + t ^ 2 / 8 := by
    simp only [ψ] at hψ_nonneg; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (hden_pos t)] at hexp

/-- First-principles two-sided scalar Hoeffding inequality on `Fin m → Bool`. -/
private lemma hoeffding_bernoulli_two_sided_bool {m : ℕ} {p η : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) :
    (∑ τ : Fin m → Bool,
      if |(1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p| ≥ η
      then ∏ k : Fin m, (if τ k then p else 1 - p) else 0) ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hprob_nn : ∀ τ : Fin m → Bool, 0 ≤ ∏ k : Fin m, (if τ k then p else 1 - p) := fun τ =>
    Finset.prod_nonneg fun k _ => by split_ifs <;> linarith
  have hmgf : ∀ t : ℝ,
      (∑ τ : Fin m → Bool,
        (∏ k : Fin m, (if τ k then p else 1 - p)) *
          Real.exp (t * ∑ k : Fin m, if τ k then (1 : ℝ) else 0)) =
      (p * Real.exp t + (1 - p)) ^ m := by
    intro t
    have hterm : ∀ τ : Fin m → Bool,
        (∏ k : Fin m, (if τ k then p else 1 - p)) *
          Real.exp (t * ∑ k : Fin m, if τ k then (1 : ℝ) else 0) =
        ∏ k : Fin m, (if τ k then p * Real.exp t else 1 - p) := by
      intro τ
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by cases τ k <;> simp
    simp_rw [hterm]
    exact (Fintype.prod_sum (fun (_ : Fin m) (b : Bool) =>
      if b then p * Real.exp t else 1 - p)).symm.trans (by simp [add_comm])
  have hone : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      (∑ τ : Fin m → Bool,
        if sgn * ((1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p) ≥ η
        then ∏ k : Fin m, (if τ k then p else 1 - p) else 0) ≤
      Real.exp (-2 * (m : ℝ) * η ^ 2) := by
    intro sgn hsgn
    set t : ℝ := sgn * (4 * η)
    have hmarkov :
        (∑ τ : Fin m → Bool,
          if sgn * ((1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p) ≥ η
          then ∏ k : Fin m, (if τ k then p else 1 - p) else 0) *
          Real.exp (t * (m : ℝ) * p + 4 * (m : ℝ) * η ^ 2) ≤
        ∑ τ : Fin m → Bool,
          (∏ k : Fin m, (if τ k then p else 1 - p)) *
            Real.exp (t * ∑ k : Fin m, if τ k then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun τ _ => ?_
      split_ifs with hge
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hprob_nn τ)
        have h1 : (m : ℝ) * η ≤ sgn * ((∑ k : Fin m, if τ k then (1 : ℝ) else 0) - (m : ℝ) * p) := by
          have := mul_le_mul_of_nonneg_left hge hm_pos.le
          have hrew : (m : ℝ) * (sgn * (1 / (m : ℝ) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p)) =
              sgn * ((∑ k : Fin m, if τ k then (1 : ℝ) else 0) - (m : ℝ) * p) := by
            field_simp [hm_pos.ne']
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * η)
        simp only [t]
        linarith
      · rw [zero_mul]
        exact mul_nonneg (hprob_nn τ) (Real.exp_pos _).le
    rw [hmgf t] at hmarkov
    have hbase_nn : 0 ≤ p * Real.exp t + (1 - p) := by
      have := mul_nonneg hp0 (Real.exp_pos t).le; linarith
    have hmgf_le : (p * Real.exp t + (1 - p)) ^ m ≤ Real.exp ((m : ℝ) * (t * p + t ^ 2 / 8)) := by
      calc (p * Real.exp t + (1 - p)) ^ m
          ≤ (Real.exp (t * p + t ^ 2 / 8)) ^ m :=
            pow_le_pow_left₀ hbase_nn (hoeffding_bernoulli_mgf hp0 hp1 t) m
        _ = Real.exp ((m : ℝ) * (t * p + t ^ 2 / 8)) := (Real.exp_nat_mul _ m).symm
    have h1 := le_trans hmarkov hmgf_le
    have hmul := mul_le_mul_of_nonneg_right h1
      (Real.exp_pos (-(t * (m : ℝ) * p + 4 * (m : ℝ) * η ^ 2))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
    refine le_trans hmul (Real.exp_le_exp.mpr ?_)
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have ht2 : t ^ 2 = 16 * η ^ 2 := by
      simp only [t]; linear_combination 16 * η ^ 2 * hsgn2
    nlinarith
  have hup := hone 1 (Or.inl rfl)
  have hlo := hone (-1) (Or.inr rfl)
  have hunion :
      (∑ τ : Fin m → Bool,
        if |(1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p| ≥ η
        then ∏ k : Fin m, (if τ k then p else 1 - p) else 0) ≤
      (∑ τ : Fin m → Bool,
        if 1 * ((1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p) ≥ η
        then ∏ k : Fin m, (if τ k then p else 1 - p) else 0) +
      (∑ τ : Fin m → Bool,
        if (-1) * ((1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p) ≥ η
        then ∏ k : Fin m, (if τ k then p else 1 - p) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hnn := hprob_nn τ
    set x := (1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) - p
    have h1eq : (1 : ℝ) * x = x := one_mul x
    have h2eq : (-1 : ℝ) * x = -x := neg_one_mul x
    rw [h1eq, h2eq]
    by_cases ha : |x| ≥ η
    · rcases le_abs.mp ha with hpos | hneg
      · have hpos' : x ≥ η := hpos
        by_cases hneg' : -x ≥ η
        · simp [ha, hpos', hneg']; linarith
        · simp [ha, hpos', hneg']
      · have hneg' : -x ≥ η := hneg
        by_cases hpos' : x ≥ η
        · simp [ha, hpos', hneg']; linarith
        · simp [ha, hpos', hneg']
    · simp only [ha, ↓reduceIte]
      split_ifs <;> linarith
  linarith

/-- Marginalization of `finiteShotPMF` onto the `m` shots of a single unordered pair `q : SymPair n`. -/
private lemma finiteShotPMF_marginal_pair {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (m : ℕ) (q0 : SymPair n) (F : (Fin m → Bool) → ℝ) :
    (∑ ω : SymPair n × Fin m → Bool, finiteShotPMF K m ω * F (fun k => ω (q0, k))) =
      ∑ τ : Fin m → Bool,
        (∏ k : Fin m, if τ k then K q0.1.1 q0.1.2 else 1 - K q0.1.1 q0.1.2) * F τ := by
  let R := { r : SymPair n × Fin m // r.1 ≠ q0 }
  let e : (SymPair n × Fin m → Bool) ≃ (Fin m → Bool) × (R → Bool) :=
    { toFun := fun ω => (fun k => ω (q0, k), fun r => ω r.1)
      invFun := fun ⟨τ, ρ⟩ r => if h : r.1 = q0 then τ r.2 else ρ ⟨r, h⟩
      left_inv := fun ω => by
        funext ⟨q, k⟩
        by_cases h : q = q0
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨τ, ρ⟩ => by
        ext k
        · simp
        · simp [k.2] }
  rw [Fintype.sum_equiv e _ (fun z : (Fin m → Bool) × (R → Bool) =>
    finiteShotPMF K m (e.symm z) * F z.1) (fun ω => by
      have hinv : e.symm (e ω) = ω := e.symm_apply_apply ω
      rw [hinv]; rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsplit : ∀ ρ : R → Bool,
      finiteShotPMF K m (e.symm (τ, ρ)) =
        (∏ k : Fin m, if τ k then K q0.1.1 q0.1.2 else 1 - K q0.1.1 q0.1.2) *
        (∏ r : R, if ρ r then K r.1.1.1.1 r.1.1.1.2 else 1 - K r.1.1.1.1 r.1.1.1.2) := by
    intro ρ
    unfold finiteShotPMF prodPMF
    rw [Fintype.prod_prod_type]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0)]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => by simp [e]
    · have hrest :
          (∏ q ∈ Finset.univ.erase q0, ∏ k : Fin m,
            if e.symm (τ, ρ) (q, k) then K q.1.1 q.1.2 else 1 - K q.1.1 q.1.2) =
          ∏ r : R, if ρ r then K r.1.1.1.1 r.1.1.1.2 else 1 - K r.1.1.1.1 r.1.1.1.2 := by
        let eR : { q : SymPair n // q ≠ q0 } × Fin m ≃ R :=
          { toFun := fun ⟨⟨q, hq⟩, k⟩ => ⟨(q, k), hq⟩
            invFun := fun ⟨⟨q, k⟩, hq⟩ => (⟨q, hq⟩, k)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [← Fintype.prod_equiv eR _ _ (fun _ => rfl), Fintype.prod_prod_type]
        have hsub :
            (∏ q ∈ Finset.univ.erase q0, ∏ k : Fin m,
              if e.symm (τ, ρ) (q, k) then K q.1.1 q.1.2 else 1 - K q.1.1 q.1.2) =
            ∏ q : { q : SymPair n // q ≠ q0 }, ∏ k : Fin m,
              if ρ (eR (q, k)) then K (eR (q, k)).1.1.1.1 (eR (q, k)).1.1.1.2
              else 1 - K (eR (q, k)).1.1.1.1 (eR (q, k)).1.1.1.2 := by
          rw [Finset.prod_subtype (Finset.univ.erase q0) (p := fun q => q ≠ q0) (by intro x; simp)]
          refine Finset.prod_congr rfl fun ⟨q, hq⟩ _ => Finset.prod_congr rfl fun k _ => ?_
          simp [e, eR, hq]
        exact hsub
      exact hrest
  have hsplit' : ∀ ρ : R → Bool,
      finiteShotPMF K m (e.symm (τ, ρ)) * F τ =
        (∏ r : R, if ρ r then K r.1.1.1.1 r.1.1.1.2 else 1 - K r.1.1.1.1 r.1.1.1.2) *
        ((∏ k : Fin m, if τ k then K q0.1.1 q0.1.2 else 1 - K q0.1.1 q0.1.2) * F τ) := fun ρ => by
    rw [hsplit ρ]; ring
  simp_rw [hsplit', ← Finset.sum_mul]
  have hsum_R : (∑ ρ : R → Bool,
      ∏ r : R, if ρ r then K r.1.1.1.1 r.1.1.1.2 else 1 - K r.1.1.1.1 r.1.1.1.2) = 1 := by
    rw [← Fintype.prod_sum (fun (r : R) (b : Bool) =>
      if b then K r.1.1.1.1 r.1.1.1.2 else 1 - K r.1.1.1.1 r.1.1.1.2)]
    refine Finset.prod_eq_one fun r _ => by simp
  rw [hsum_R, one_mul]

/-- Exact entry evaluation of `empKernelMat` at `(i, j)`. -/
private lemma empKernelMat_apply {n : ℕ} (m : ℕ) (ω : SymPair n × Fin m → Bool) (i j : Fin n) :
    empKernelMat m ω i j =
      if hij : i ≤ j then
        (1 / (m : ℝ)) * ∑ k : Fin m, if ω (⟨(i, j), hij⟩, k) then (1 : ℝ) else 0
      else
        (1 / (m : ℝ)) * ∑ k : Fin m, if ω (⟨(j, i), le_of_not_ge hij⟩, k) then (1 : ℝ) else 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
    if hab : a ≤ b then
      (1 / (m : ℝ)) * ∑ k : Fin m, if ω (⟨(a, b), hab⟩, k) then (1 : ℝ) else 0
    else
      (1 / (m : ℝ)) * ∑ k : Fin m, if ω (⟨(b, a), le_of_not_ge hab⟩, k) then (1 : ℝ) else 0
  have hM : M.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
    by_cases hba : b ≤ a <;> by_cases hab : a ≤ b
    · have heq : a = b := le_antisymm hab hba
      subst heq; simp
    · simp [hba, hab]
    · simp [hba, hab]
    · exfalso; exact hba (le_of_not_ge hab)
  have hrec := symBasisMat_reconstruct hM
  have heq : empKernelMat m ω = M := by
    rw [← hrec]
    unfold empKernelMat
    refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ => by simp [M, hab]
  rw [heq]
  simp [M]

private lemma finiteShotPMF_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK01 : ∀ i j : Fin n, 0 ≤ K i j ∧ K i j ≤ 1) (m : ℕ) (ω : SymPair n × Fin m → Bool) :
    0 ≤ finiteShotPMF K m ω :=
  prodPMF_nonneg (fun r b => by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · linarith [(hK01 r.1.1.1 r.1.1.2).2]
    · exact (hK01 r.1.1.1 r.1.1.2).1) ω

private lemma finiteShot_matrix_hoeffding_bounds
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    {Ktilde : Matrix (Fin n) (Fin n) ℝ} (hKtilde_herm : Ktilde.IsHermitian)
    (hKtilde_01 : ∀ i j : Fin n, 0 ≤ Ktilde i j ∧ Ktilde i j ≤ 1) :
    (∀ lam : ℝ, 0 < lam →
      1 - (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) ≤
        ∑ ω : SymPair n × Fin m → Bool,
          if (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef
          then finiteShotPMF Ktilde m ω else 0) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      (∑ ω : SymPair n × Fin m → Bool,
        if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
        then finiteShotPMF Ktilde m ω else 0) ≤
        2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let pB : ∀ r : SymPair n × Fin m, Bool → ℝ := fun r b =>
    if b then Ktilde r.1.1.1 r.1.1.2 else 1 - Ktilde r.1.1.1 r.1.1.2
  have hpB0 : ∀ r b, 0 ≤ pB r b := fun r b => by
    cases b <;> simp only [pB, ↓reduceIte, Bool.false_eq_true]
    · linarith [(hKtilde_01 r.1.1.1 r.1.1.2).2]
    · exact (hKtilde_01 r.1.1.1 r.1.1.2).1
  have hpB1 : ∀ r, ∑ b : Bool, pB r b = 1 := fun r => by simp [pB]
  let Y : ∀ r : SymPair n × Fin m, Bool → Matrix (Fin n) (Fin n) ℝ := fun r b =>
    ((1 / (m : ℝ)) * ((if b then (1 : ℝ) else 0) - Ktilde r.1.1.1 r.1.1.2)) • symBasisMat r.1
  have hYherm : ∀ r b, (Y r b).IsHermitian := fun r b =>
    (symBasisMat_isHermitian r.1).smul (IsSelfAdjoint.all _)
  have hYmean : ∀ r, ∑ b : Bool, pB r b • Y r b = 0 := fun r => by
    simp only [Fintype.sum_bool, pB, Y, ↓reduceIte, Bool.false_eq_true, smul_smul, ← add_smul]
    have h0 : Ktilde r.1.1.1 r.1.1.2 * (1 / (m : ℝ) * (1 - Ktilde r.1.1.1 r.1.1.2)) +
        (1 - Ktilde r.1.1.1 r.1.1.2) * (1 / (m : ℝ) * (0 - Ktilde r.1.1.1 r.1.1.2)) = 0 := by
      ring
    rw [h0, zero_smul]
  have hσ2_pos : 0 < (n : ℝ) / (2 * (m : ℝ)) := by positivity
  have hvar : ∀ ω : SymPair n × Fin m → Bool,
      ((((n : ℝ) / (2 * (m : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ)) -
        ((1 / 2 : ℝ) • ∑ r : SymPair n × Fin m,
          (Y r (ω r) * Y r (ω r) + ∑ b : Bool, pB r b • (Y r b * Y r b)))).PosSemidef := by
    intro ω
    have hterm_le : ∀ r : SymPair n × Fin m,
        ((1 / (m : ℝ) ^ 2) • (symBasisMat r.1 * symBasisMat r.1) -
          (Y r (ω r) * Y r (ω r) + ∑ b : Bool, pB r b • (Y r b * Y r b))).PosSemidef := by
      intro r
      set μ := Ktilde r.1.1.1 r.1.1.2
      have hμ := hKtilde_01 r.1.1.1 r.1.1.2
      have hsq_b : ∀ b : Bool, Y r b * Y r b =
          ((1 / (m : ℝ) ^ 2) * ((if b then (1 : ℝ) else 0) - μ) ^ 2) •
            (symBasisMat r.1 * symBasisMat r.1) := fun b => by
        simp only [Y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, μ]
        congr 1; ring
      have hEsq : ∑ b : Bool, pB r b • (Y r b * Y r b) =
          ((1 / (m : ℝ) ^ 2) * (μ * (1 - μ))) • (symBasisMat r.1 * symBasisMat r.1) := by
        simp only [Fintype.sum_bool, pB, hsq_b, smul_smul, ← add_smul, μ]
        congr 1; simp; ring
      rw [hsq_b (ω r), hEsq, ← add_smul, ← sub_smul]
      have hcoeff : 0 ≤ 1 / (m : ℝ) ^ 2 -
          (1 / (m : ℝ) ^ 2 * ((if ω r then (1 : ℝ) else 0) - μ) ^ 2 +
            1 / (m : ℝ) ^ 2 * (μ * (1 - μ))) := by
        have h1 := bernoulli_sq_add_var_le_one (ω r) hμ.1 hμ.2
        have hm2 : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
        nlinarith
      have hBsq_psd : (symBasisMat r.1 * symBasisMat r.1).PosSemidef := by
        have h := (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)).conjTranspose_mul_mul_same
          (symBasisMat r.1)
        have hT : (symBasisMat r.1)ᴴ = symBasisMat r.1 := (symBasisMat_isHermitian r.1).eq
        rw [hT, Matrix.mul_one] at h
        exact h
      exact hBsq_psd.smul hcoeff
    have hsum_psd : ∀ s : Finset (SymPair n × Fin m),
        (∑ r ∈ s, ((1 / (m : ℝ) ^ 2) • (symBasisMat r.1 * symBasisMat r.1) -
          (Y r (ω r) * Y r (ω r) + ∑ b : Bool, pB r b • (Y r b * Y r b)))).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hterm_le a).add ih
    have htot :
        ∑ r : SymPair n × Fin m, (1 / (m : ℝ) ^ 2) • (symBasisMat r.1 * symBasisMat r.1) =
        ((n : ℝ) / (m : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ q : SymPair n,
          (∑ _k : Fin m, (1 / (m : ℝ) ^ 2) • (symBasisMat q * symBasisMat q)) =
          ((m : ℝ) * (1 / (m : ℝ) ^ 2)) • (symBasisMat q * symBasisMat q) := fun q => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul]
      simp_rw [hinner, ← Finset.smul_sum, symBasisMat_sum_sq, smul_smul]
      congr 1; field_simp [hm_pos.ne']
    have hrew :
        ((n : ℝ) / (2 * (m : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (1 / 2 : ℝ) • ∑ r : SymPair n × Fin m,
            (Y r (ω r) * Y r (ω r) + ∑ b : Bool, pB r b • (Y r b * Y r b)) =
        (1 / 2 : ℝ) • ∑ r : SymPair n × Fin m,
          ((1 / (m : ℝ) ^ 2) • (symBasisMat r.1 * symBasisMat r.1) -
            (Y r (ω r) * Y r (ω r) + ∑ b : Bool, pB r b • (Y r b * Y r b))) := by
      rw [Finset.sum_sub_distrib, htot, smul_sub, smul_smul]
      congr 2; ring
    rw [hrew]
    exact (hsum_psd Finset.univ).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨?_, ?_⟩
  · intro lam hlam
    have hmh := (matrix_hoeffding_all_of_cond_var pB hpB0 hpB1 Y hYherm hYmean
      ((n : ℝ) / (2 * (m : ℝ))) hσ2_pos hvar (lam / 2) (by positivity)).2.1
    have hexp : -((lam / 2) ^ 2 / (2 * ((n : ℝ) / (2 * (m : ℝ))))) =
        -(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ))) := by
      field_simp [hn_pos.ne', hm_pos.ne']; ring
    rw [Fintype.card_fin, hexp] at hmh
    refine le_trans hmh (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hrew : (∑ r : SymPair n × Fin m, Y r (ω r)) + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde := by
      rw [← empKernelMat_sub_eq_sum hKtilde_herm hm ω]; abel
    rw [hrew]; rfl
  · intro ε hε
    have hmh := (matrix_hoeffding_all_of_cond_var pB hpB0 hpB1 Y hYherm hYmean
      ((n : ℝ) / (2 * (m : ℝ))) hσ2_pos hvar ε hε).2.2
    have hexp : -(ε ^ 2 / (2 * ((n : ℝ) / (2 * (m : ℝ))))) = -((m : ℝ) * ε ^ 2 / (n : ℝ)) := by
      field_simp [hn_pos.ne', hm_pos.ne']
    rw [Fintype.card_fin, hexp] at hmh
    refine le_trans (Finset.sum_le_sum fun ω _ => ?_) hmh
    have hmat_eq : empKernelMat m ω - Ktilde = ∑ r : SymPair n × Fin m, Y r (ω r) :=
      empKernelMat_sub_eq_sum hKtilde_herm hm ω
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hall : ∀ i : Fin n,
          |((empKernelMat_isHermitian m ω).sub hKtilde_herm).eigenvalues i| < ε := by
        intro i
        have hi : ¬(ε ≤ |(isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
            hYherm r (ω r)).eigenvalues i|) := fun hge => h2 ⟨i, hge⟩
        have heq_eig :
            ((empKernelMat_isHermitian m ω).sub hKtilde_herm).eigenvalues i =
            (isHermitian_finset_sum Finset.univ (fun r => Y r (ω r)) fun r _ =>
              hYherm r (ω r)).eigenvalues i := by congr 1
        rw [heq_eig]
        exact lt_of_not_ge hi
      have hlt : symSpectralNorm (empKernelMat m ω - Ktilde) < ε :=
        (symSpectralNorm_lt_iff hn ((empKernelMat_isHermitian m ω).sub hKtilde_herm) ε).mpr hall
      linarith
    · exact prodPMF_nonneg hpB0 ω
    · exact le_rfl

private lemma finiteShot_posDef_of_lemmaE1
    {n : ℕ} {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {Ktilde : Matrix (Fin n) (Fin n) ℝ} (hKtilde_psd : Ktilde.PosSemidef)
    (ω : SymPair n × Fin m → Bool)
    (hpsd : (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef) :
    (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hrew : empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
      ((empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde) + Ktilde) +
      (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_add_cancel, add_assoc, ← add_smul]
    have hhalf : lam / 2 + lam / 2 = lam := by ring
    rw [hhalf]
  rw [hrew]
  have h1 : ((empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde) + Ktilde).PosSemidef :=
    hpsd.add hKtilde_psd
  have h2 : ((lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all _), fun v hv => ?_⟩
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hv_pos : 0 < star v ⬝ᵥ v := by
      have hsum : 0 < ∑ i : Fin n, (v i) ^ 2 := by
        obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv (funext hall)
        exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
          ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      simpa [dotProduct, sq] using hsum
    exact mul_pos (by positivity) hv_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec] at h2 ⊢
  refine ⟨h1.isHermitian.add h2.1, fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1v : 0 ≤ star v ⬝ᵥ (((empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde) + Ktilde) *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 v
  linarith [h2.2 hv]

private lemma finiteShot_frob_spectral_tail
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    {Ktilde : Matrix (Fin n) (Fin n) ℝ} (hKtilde_herm : Ktilde.IsHermitian)
    (hKtilde_01 : ∀ i j : Fin n, 0 ≤ Ktilde i j ∧ Ktilde i j ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ ω : SymPair n × Fin m → Bool,
      if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
      then finiteShotPMF Ktilde m ω else 0) ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2 / (n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpoint : ∀ (ω : SymPair n × Fin m → Bool),
      ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde) →
      ∃ i j : Fin n, ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j| := by
    intro ω hge
    have hfrob := symSpectralNorm_le_frobenius hn ((empKernelMat_isHermitian m ω).sub hKtilde_herm)
    have hsq : ε ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (empKernelMat m ω i j - Ktilde i j) ^ 2 := by
      have h1 : ε ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (empKernelMat m ω i j - Ktilde i j) ^ 2) :=
        le_trans hge (by simpa [Matrix.sub_apply] using hfrob)
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (empKernelMat m ω i j - Ktilde i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ε ^ 2 ≤ (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (empKernelMat m ω i j - Ktilde i j) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hε h1 2
        _ = ∑ i : Fin n, ∑ j : Fin n, (empKernelMat m ω i j - Ktilde i j) ^ 2 := Real.sq_sqrt hnn
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ i : Fin n, ∑ j : Fin n, (empKernelMat m ω i j - Ktilde i j) ^ 2 < ε ^ 2 := by
      have hterm : ∀ i j : Fin n,
          (empKernelMat m ω i j - Ktilde i j) ^ 2 < (ε / (n : ℝ)) ^ 2 := by
        intro i j
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (empKernelMat m ω i j - Ktilde i j), hall i j]) (hall i j)
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have h1 : ∑ i : Fin n, ∑ j : Fin n, (empKernelMat m ω i j - Ktilde i j) ^ 2 <
          ∑ _i : Fin n, ∑ _j : Fin n, (ε / (n : ℝ)) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ =>
          Finset.sum_lt_sum_of_nonempty hne fun j _ => hterm i j
      have h2 : ∑ _i : Fin n, ∑ _j : Fin n, (ε / (n : ℝ)) ^ 2 = ε ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      linarith
    linarith
  have hunion :
      (∑ ω : SymPair n × Fin m → Bool,
        if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
        then finiteShotPMF Ktilde m ω else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        ∑ ω : SymPair n × Fin m → Bool,
          if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
          then finiteShotPMF Ktilde m ω else 0 := by
    calc (∑ ω : SymPair n × Fin m → Bool,
          if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
          then finiteShotPMF Ktilde m ω else 0)
        ≤ ∑ ω : SymPair n × Fin m → Bool,
            ∑ i : Fin n, ∑ j : Fin n,
              if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
              then finiteShotPMF Ktilde m ω else 0 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs with hge
            · rcases hpoint ω hge with ⟨i0, j0, hij0⟩
              calc finiteShotPMF Ktilde m ω
                  = (if ε / (n : ℝ) ≤ |empKernelMat m ω i0 j0 - Ktilde i0 j0|
                      then finiteShotPMF Ktilde m ω else 0) := by simp [hij0]
                _ ≤ ∑ j : Fin n,
                      if ε / (n : ℝ) ≤ |empKernelMat m ω i0 j - Ktilde i0 j|
                      then finiteShotPMF Ktilde m ω else 0 :=
                    Finset.single_le_sum
                      (f := fun j => if ε / (n : ℝ) ≤ |empKernelMat m ω i0 j - Ktilde i0 j|
                        then finiteShotPMF Ktilde m ω else 0)
                      (fun j _ => by split_ifs <;> [exact finiteShotPMF_nonneg hKtilde_01 m ω; exact le_rfl])
                      (Finset.mem_univ j0)
                _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                      if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
                      then finiteShotPMF Ktilde m ω else 0 :=
                    Finset.single_le_sum
                      (f := fun i => ∑ j : Fin n,
                        if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
                        then finiteShotPMF Ktilde m ω else 0)
                      (fun i _ => Finset.sum_nonneg fun j _ => by
                        split_ifs <;> [exact finiteShotPMF_nonneg hKtilde_01 m ω; exact le_rfl])
                      (Finset.mem_univ i0)
            · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
                split_ifs <;> [exact finiteShotPMF_nonneg hKtilde_01 m ω; exact le_rfl]
      _ = ∑ i : Fin n, ∑ ω : SymPair n × Fin m → Bool, ∑ j : Fin n,
            if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
            then finiteShotPMF Ktilde m ω else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ω : SymPair n × Fin m → Bool,
            if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
            then finiteShotPMF Ktilde m ω else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hentry : ∀ i j : Fin n,
      (∑ ω : SymPair n × Fin m → Bool,
        if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
        then finiteShotPMF Ktilde m ω else 0) ≤
      2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2 / (n : ℝ) ^ 2)) := by
    intro i j
    let q0 : SymPair n :=
      if hij : i ≤ j then ⟨(i, j), hij⟩ else ⟨(j, i), le_of_not_ge hij⟩
    have hK_eq : Ktilde i j = Ktilde q0.1.1 q0.1.2 := by
      simp only [q0]
      split_ifs with hij
      · rfl
      · have h := congrFun (congrFun hKtilde_herm.eq i) j
        simpa [Matrix.conjTranspose_apply] using h.symm
    have hentry_eq : ∀ ω : SymPair n × Fin m → Bool,
        empKernelMat m ω i j =
          (1 / (m : ℝ)) * ∑ k : Fin m, if ω (q0, k) then (1 : ℝ) else 0 := by
      intro ω
      rw [empKernelMat_apply]
      simp only [q0]
      split_ifs with hij <;> rfl
    have hrew :
        (∑ ω : SymPair n × Fin m → Bool,
          if ε / (n : ℝ) ≤ |empKernelMat m ω i j - Ktilde i j|
          then finiteShotPMF Ktilde m ω else 0) =
        ∑ ω : SymPair n × Fin m → Bool,
          finiteShotPMF Ktilde m ω *
            (if |(1 / (m : ℝ)) * (∑ k : Fin m, if ω (q0, k) then (1 : ℝ) else 0) -
                  Ktilde q0.1.1 q0.1.2| ≥ ε / (n : ℝ)
             then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hentry_eq ω, hK_eq]
      split_ifs <;> ring
    rw [hrew, finiteShotPMF_marginal_pair m q0 (fun τ : Fin m → Bool =>
      if |(1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) -
            Ktilde q0.1.1 q0.1.2| ≥ ε / (n : ℝ)
      then (1 : ℝ) else 0)]
    have hrew2 :
        (∑ τ : Fin m → Bool,
          (∏ k : Fin m, if τ k then Ktilde q0.1.1 q0.1.2 else 1 - Ktilde q0.1.1 q0.1.2) *
            (if |(1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) -
                  Ktilde q0.1.1 q0.1.2| ≥ ε / (n : ℝ)
             then (1 : ℝ) else 0)) =
        ∑ τ : Fin m → Bool,
          if |(1 / (m : ℝ)) * (∑ k : Fin m, if τ k then (1 : ℝ) else 0) -
                Ktilde q0.1.1 q0.1.2| ≥ ε / (n : ℝ)
          then (∏ k : Fin m, if τ k then Ktilde q0.1.1 q0.1.2 else 1 - Ktilde q0.1.1 q0.1.2)
          else 0 := by
      refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
    rw [hrew2]
    have hq0 := hKtilde_01 q0.1.1 q0.1.2
    have hhb := hoeffding_bernoulli_two_sided_bool hm hq0.1 hq0.2 (div_nonneg hε hn_pos.le)
    have hexp : -2 * (m : ℝ) * (ε / (n : ℝ)) ^ 2 = -(2 * (m : ℝ) * ε ^ 2 / (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne']
    rwa [hexp] at hhb
  calc (∑ ω : SymPair n × Fin m → Bool,
        if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
        then finiteShotPMF Ktilde m ω else 0)
      ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2 / (n : ℝ) ^ 2)) :=
        le_trans hunion (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j)
    _ = 2 * (n : ℝ) ^ 2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2 / (n : ℝ) ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma clipUnit_lipschitz (a b : ℝ) : |clipUnit a - clipUnit b| ≤ |a - b| := by
  simp only [clipUnit, min_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- Deterministic Appendix B Eq. (B17) empirical difference bound for any symmetric invertible `Kh + λ I`. -/
private lemma emp_diff_le_lam_mul_resolvent
    {n : ℕ} (hn : 1 ≤ n) {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {Kh : Matrix (Fin n) (Fin n) ℝ}
    (hpd : (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
    (y : Fin n → ℝ) (hy : ∀ j : Fin n, |y j| ≤ 1) :
    (1 / (n : ℝ)) * ∑ k : Fin n,
      |clipUnit (((Kh * (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
        worstHypothesis D lam y| ≤
      lam * symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D lam) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbar_abs : |worstHypothesis D lam y| ≤ 1 := by
    have h1 := sherman_morrison_worst_hypothesis_and_balanced_labels.2.2.1 D lam y hD hlam hy
    have hden : 0 < D * lam + (n : ℝ) := by positivity
    have hle1 : (n : ℝ) / (D * lam + (n : ℝ)) ≤ 1 := by rw [div_le_one hden]; nlinarith
    exact le_trans h1 hle1
  have hclip_bar : clipUnit (worstHypothesis D lam y) = worstHypothesis D lam y := by
    unfold clipUnit
    have hb := abs_le.mp hbar_abs
    rw [max_eq_right hb.1, min_eq_right hb.2]
  have hKh_id : Kh * (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      1 - lam • (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
    have hinv : (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit)
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hinv
    exact eq_sub_of_add_eq hinv
  have hKbar_id : ((1 / D) • onesMat n) * worstRegInv n D lam =
      1 - lam • worstRegInv n D lam := by
    have hinv : worstRegMat n D lam * worstRegInv n D lam = 1 :=
      sherman_morrison_worst_hypothesis_and_balanced_labels.1 n D lam hD hlam
    unfold worstRegMat at hinv
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.smul_mul] at hinv
    exact eq_sub_of_add_eq hinv
  have hbar_vec : ∀ k : Fin n,
      ((((1 / D) • onesMat n) * worstRegInv n D lam) *ᵥ y) k = worstHypothesis D lam y := by
    intro k
    rw [← Matrix.mulVec_mulVec]
    unfold worstHypothesis
    simp [Matrix.mulVec, dotProduct, onesMat, Finset.mul_sum]
  set M := (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D lam
  have hM_herm : M.IsHermitian := hpd.inv.isHermitian.sub (worstRegInv_isHermitian n D lam)
  have hdiff_k : ∀ k : Fin n,
      |clipUnit (((Kh * (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
        worstHypothesis D lam y| ≤ lam * |(M *ᵥ y) k| := by
    intro k
    rw [← hclip_bar]
    refine le_trans (clipUnit_lipschitz _ _) ?_
    rw [← hbar_vec k, hKh_id, hKbar_id]
    have hsub : (1 - lam • (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y -
        (1 - lam • worstRegInv n D lam) *ᵥ y = -(lam • (M *ᵥ y)) := by
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
      ext i; simp; ring
    have hk := congrFun hsub k
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk, abs_neg, abs_mul, abs_of_pos hlam]
  have hl1_l2 : (∑ k : Fin n, |(M *ᵥ y) k|) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, (M *ᵥ y) k ^ 2 := by
    have h := cauchy_schwarz_fin (fun _ : Fin n => (1 : ℝ)) (fun k => |(M *ᵥ y) k|)
    simpa [sq_abs] using h
  have hy_norm : ∑ j : Fin n, (y j) ^ 2 ≤ (n : ℝ) := by
    calc ∑ j : Fin n, (y j) ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; nlinarith [hy j, abs_nonneg (y j)]
      _ = (n : ℝ) := by simp
  have hMy_norm : ∑ k : Fin n, (M *ᵥ y) k ^ 2 ≤ (symSpectralNorm M) ^ 2 * (n : ℝ) :=
    le_trans (mulVec_normSq_le_symSpectralNorm hn hM_herm y)
      (mul_le_mul_of_nonneg_left hy_norm (sq_nonneg _))
  have hsum_abs : ∑ k : Fin n, |(M *ᵥ y) k| ≤ (n : ℝ) * symSpectralNorm M := by
    have hsq : (∑ k : Fin n, |(M *ᵥ y) k|) ^ 2 ≤ ((n : ℝ) * symSpectralNorm M) ^ 2 := by
      calc (∑ k : Fin n, |(M *ᵥ y) k|) ^ 2
          ≤ (n : ℝ) * ∑ k : Fin n, (M *ᵥ y) k ^ 2 := hl1_l2
        _ ≤ (n : ℝ) * ((symSpectralNorm M) ^ 2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hMy_norm hn_pos.le
        _ = ((n : ℝ) * symSpectralNorm M) ^ 2 := by ring
    have hnn1 : 0 ≤ ∑ k : Fin n, |(M *ᵥ y) k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ (n : ℝ) * symSpectralNorm M :=
      mul_nonneg hn_pos.le (symSpectralNorm_nonneg M)
    nlinarith
  calc (1 / (n : ℝ)) * ∑ k : Fin n,
        |clipUnit (((Kh * (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
          worstHypothesis D lam y|
      ≤ (1 / (n : ℝ)) * ∑ k : Fin n, lam * |(M *ᵥ y) k| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hdiff_k k) (by positivity)
    _ = (lam / (n : ℝ)) * ∑ k : Fin n, |(M *ᵥ y) k| := by rw [← Finset.mul_sum]; ring
    _ ≤ (lam / (n : ℝ)) * ((n : ℝ) * symSpectralNorm M) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = lam * symSpectralNorm M := by field_simp [hn_pos.ne']

/-- Deterministic spectral perturbation bound for `‖(K̄ + λI)⁻¹ - (Kh + λI)⁻¹‖₂` (Eqs. C3 & E14). -/
private lemma resolvent_diff_bound_of_norm_bound
    {n : ℕ} (hn : 1 ≤ n) {D lam z : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    {Kh : Matrix (Fin n) (Fin n) ℝ}
    (hpd : (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
    (hnorm : symSpectralNorm ((1 / D) • onesMat n - Kh) ≤ lam * z) :
    symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D lam) ≤
      (z / lam) / (1 - z) := by
  have hdiff_reg : worstRegMat n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 / D) • onesMat n - Kh := by unfold worstRegMat; abel
  have hBi_norm := worstRegInv_spectralNorm_le hn hD hlam
  have hBi_nn := symSpectralNorm_nonneg (worstRegInv n D lam)
  have hd_nn := symSpectralNorm_nonneg (worstRegMat n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)))
  have hnorm' : symSpectralNorm (worstRegMat n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) ≤ lam * z := by
    rwa [hdiff_reg]
  have hprod_le :
      symSpectralNorm (worstRegInv n D lam) *
        symSpectralNorm (worstRegMat n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) ≤ z := by
    calc symSpectralNorm (worstRegInv n D lam) *
          symSpectralNorm (worstRegMat n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)))
        ≤ (1 / lam) * (lam * z) := mul_le_mul hBi_norm hnorm' hd_nn (by positivity)
      _ = z := by field_simp [hlam.ne']
  have hsm_mul : worstRegMat n D lam * worstRegInv n D lam = 1 :=
    sherman_morrison_worst_hypothesis_and_balanced_labels.1 n D lam hD hlam
  have hsm_mul_left : worstRegInv n D lam * worstRegMat n D lam = 1 := by
    have h1 := congrArg Matrix.conjTranspose hsm_mul
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      (worstRegMat_isHermitian n D lam).eq, (worstRegInv_isHermitian n D lam).eq] at h1
    exact h1
  have hKh_inv :
      (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit)
  have hC1 := lemmaC1_resolvent_spectral_bound hn
    (worstRegMat_isHermitian n D lam) hpd.isHermitian
    (worstRegInv_isHermitian n D lam) hpd.inv.isHermitian
    hsm_mul_left hKh_inv (lt_of_le_of_lt hprod_le hz1)
  have hneg_same :
      symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D lam) =
      symSpectralNorm (worstRegInv n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) := by
    have hneg : (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D lam =
        -(worstRegInv n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) := by abel
    rw [hneg, symSpectralNorm_neg hn ((worstRegInv_isHermitian n D lam).sub hpd.inv.isHermitian)]
  rw [hneg_same]
  refine le_trans hC1 ?_
  have hnum :
      symSpectralNorm (worstRegInv n D lam) ^ 2 *
        symSpectralNorm (worstRegMat n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) ≤ z / lam := by
    calc symSpectralNorm (worstRegInv n D lam) ^ 2 *
          symSpectralNorm (worstRegMat n D lam - (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)))
        ≤ (1 / lam) ^ 2 * (lam * z) :=
          mul_le_mul (pow_le_pow_left₀ hBi_nn hBi_norm 2) hnorm' hd_nn (by positivity)
      _ = z / lam := by field_simp [hlam.ne']
  exact div_le_div₀ (by positivity) hnum (sub_pos.mpr hz1) (by linarith)

private lemma depol_worst_spectralNorm_le
    {n : ℕ} (hn : 1 ≤ n) {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 < D)
    {K Ktilde : Matrix (Fin n) (Fin n) ℝ} (hK_psd : K.PosSemidef) (hK_diag : ∀ i, K i i ≤ 1)
    (hKtilde_eq : Ktilde = (1 - p) • K + (p / D) • onesMat n) :
    symSpectralNorm ((1 / D) • onesMat n - Ktilde) ≤ (n : ℝ) * (1 - p) * (1 + 1 / D) := by
  have hdiff_eq : (1 / D) • onesMat n - Ktilde = (1 - p) • ((1 / D) • onesMat n - K) := by
    rw [hKtilde_eq, smul_sub, smul_smul]
    ext i j; simp [onesMat]; ring
  rw [hdiff_eq, symSpectralNorm_smul hn (1 - p)
    (((onesMat_isHermitian n).smul (IsSelfAdjoint.all (1 / D))).sub hK_psd.isHermitian),
    abs_of_nonneg (by linarith)]
  have h2 := symSpectralNorm_sub_le hn
    ((onesMat_isHermitian n).smul (IsSelfAdjoint.all (1 / D))) hK_psd.isHermitian
  have h3 := worstKernel_spectralNorm_le hn hD
  have h4 := psd_unitDiag_spectralNorm_le hn hK_psd hK_diag
  have hsum : (n : ℝ) / D + (n : ℝ) = (n : ℝ) * (1 + 1 / D) := by ring
  nlinarith

private lemma finiteShot_eqE14_resolvent_and_emp
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {Ktilde : Matrix (Fin n) (Fin n) ℝ} (hKtilde_psd : Ktilde.PosSemidef)
    (hKtilde_01 : ∀ i j : Fin n, 0 ≤ Ktilde i j ∧ Ktilde i j ≤ 1)
    {p D δ₁ : ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 < D) (hK_psd : K.PosSemidef) (hK_diag : ∀ i, K i i ≤ 1)
    (hKtilde_eq : Ktilde = (1 - p) • K + (p / D) • onesMat n)
    (hδ1_pos : 0 < δ₁) (hδ1_le : δ₁ ≤ 2 * (n : ℝ) ^ 2)
    (hz_lt : ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D) +
      ((n : ℝ) / lam) * Real.sqrt (Real.log (2 * (n : ℝ) ^ 2 / δ₁) / (2 * (m : ℝ))) < 1) :
    let z_hat := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D) +
      ((n : ℝ) / lam) * Real.sqrt (Real.log (2 * (n : ℝ) ^ 2 / δ₁) / (2 * (m : ℝ)))
    1 - δ₁ - (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) ≤
      ∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
          symSpectralNorm ((empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
            worstRegInv n D lam) ≤ (z_hat / lam) / (1 - z_hat) ∧
          ∀ y : Fin n → ℝ, (∀ j, |y j| ≤ 1) →
            (1 / (n : ℝ)) * ∑ k : Fin n,
              |clipUnit (((empKernelMat m ω *
                (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
                worstHypothesis D lam y| ≤ z_hat / (1 - z_hat)
        then finiteShotPMF Ktilde m ω else 0 := by
  intro z_hat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set ε : ℝ := (n : ℝ) * Real.sqrt (Real.log (2 * (n : ℝ) ^ 2 / δ₁) / (2 * (m : ℝ)))
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) ^ 2 / δ₁) :=
    Real.log_nonneg ((one_le_div hδ1_pos).mpr hδ1_le)
  have hε_nn : 0 ≤ ε := by positivity
  have hE1 := (finiteShot_matrix_hoeffding_bounds hn hm hKtilde_psd.isHermitian hKtilde_01).1 lam hlam
  have hFrob := finiteShot_frob_spectral_tail hn hm hKtilde_psd.isHermitian hKtilde_01 hε_nn
  have htail_ε : (∑ ω : SymPair n × Fin m → Bool,
      if ε < symSpectralNorm (empKernelMat m ω - Ktilde)
      then finiteShotPMF Ktilde m ω else 0) ≤ δ₁ := by
    have hmono :
        (∑ ω : SymPair n × Fin m → Bool,
          if ε < symSpectralNorm (empKernelMat m ω - Ktilde)
          then finiteShotPMF Ktilde m ω else 0) ≤
        ∑ ω : SymPair n × Fin m → Bool,
          if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
          then finiteShotPMF Ktilde m ω else 0 := by
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with hlt hle
      · exact le_rfl
      · exact absurd (le_of_lt hlt) hle
      · exact finiteShotPMF_nonneg hKtilde_01 m ω
      · exact le_rfl
    have hexp_eq : 2 * (n : ℝ) ^ 2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2 / (n : ℝ) ^ 2)) = δ₁ := by
      have hε2 : ε ^ 2 = (n : ℝ) ^ 2 * (Real.log (2 * (n : ℝ) ^ 2 / δ₁) / (2 * (m : ℝ))) := by
        simp only [ε, mul_pow]
        rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
      rw [hε2]
      have harg : -(2 * (m : ℝ) * ((n : ℝ) ^ 2 * (Real.log (2 * (n : ℝ) ^ 2 / δ₁) / (2 * (m : ℝ)))) /
          (n : ℝ) ^ 2) = -Real.log (2 * (n : ℝ) ^ 2 / δ₁) := by
        field_simp [hn_pos.ne', hm_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hn_pos.ne', hδ1_pos.ne']
    linarith
  have hKbar_Ktilde := depol_worst_spectralNorm_le hn hp0 hp1 hD hK_psd hK_diag hKtilde_eq
  have hz_nn : 0 ≤ z_hat := by
    have h1mp : 0 ≤ 1 - p := by linarith
    have h1 : 0 ≤ ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D) := by positivity
    have h2 : 0 ≤ ((n : ℝ) / lam) * Real.sqrt (Real.log (2 * (n : ℝ) ^ 2 / δ₁) / (2 * (m : ℝ))) := by
      positivity
    linarith
  have hgood : ∀ ω : SymPair n × Fin m → Bool,
      (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef →
      symSpectralNorm (empKernelMat m ω - Ktilde) ≤ ε →
      (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      symSpectralNorm ((empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
        worstRegInv n D lam) ≤ (z_hat / lam) / (1 - z_hat) ∧
      ∀ y : Fin n → ℝ, (∀ j, |y j| ≤ 1) →
        (1 / (n : ℝ)) * ∑ k : Fin n,
          |clipUnit (((empKernelMat m ω *
            (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
            worstHypothesis D lam y| ≤ z_hat / (1 - z_hat) := by
    intro ω hE1_ω hε_ω
    have hpd := finiteShot_posDef_of_lemmaE1 hlam hKtilde_psd ω hE1_ω
    have hdiff_split : (1 / D) • onesMat n - empKernelMat m ω =
        ((1 / D) • onesMat n - Ktilde) - (empKernelMat m ω - Ktilde) := by abel
    have hnorm : symSpectralNorm ((1 / D) • onesMat n - empKernelMat m ω) ≤ lam * z_hat := by
      rw [hdiff_split]
      have htri := symSpectralNorm_sub_le hn
        (((onesMat_isHermitian n).smul (IsSelfAdjoint.all (1 / D))).sub hKtilde_psd.isHermitian)
        ((empKernelMat_isHermitian m ω).sub hKtilde_psd.isHermitian)
      have hlamz : lam * z_hat = (n : ℝ) * (1 - p) * (1 + 1 / D) + ε := by
        simp only [z_hat, ε]; field_simp [hlam.ne']
      linarith
    have hM := resolvent_diff_bound_of_norm_bound hn hD hlam hz_nn hz_lt hpd hnorm
    refine ⟨hpd, hM, fun y hy => ?_⟩
    have hemp := emp_diff_le_lam_mul_resolvent hn hD hlam hpd y hy
    calc (1 / (n : ℝ)) * ∑ k : Fin n,
          |clipUnit (((empKernelMat m ω *
            (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
            worstHypothesis D lam y|
        ≤ lam * symSpectralNorm ((empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
            worstRegInv n D lam) := hemp
      _ ≤ lam * ((z_hat / lam) / (1 - z_hat)) := mul_le_mul_of_nonneg_left hM hlam.le
      _ = z_hat / (1 - z_hat) := by field_simp [hlam.ne']
  have hcomb :
      (∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef
        then finiteShotPMF Ktilde m ω else 0) -
      (∑ ω : SymPair n × Fin m → Bool,
        if ε < symSpectralNorm (empKernelMat m ω - Ktilde)
        then finiteShotPMF Ktilde m ω else 0) ≤
      ∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
          symSpectralNorm ((empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
            worstRegInv n D lam) ≤ (z_hat / lam) / (1 - z_hat) ∧
          ∀ y : Fin n → ℝ, (∀ j, |y j| ≤ 1) →
            (1 / (n : ℝ)) * ∑ k : Fin n,
              |clipUnit (((empKernelMat m ω *
                (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
                worstHypothesis D lam y| ≤ z_hat / (1 - z_hat)
        then finiteShotPMF Ktilde m ω else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hnn := finiteShotPMF_nonneg hKtilde_01 m ω
    by_cases h1 : (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef
    · by_cases h2 : ε < symSpectralNorm (empKernelMat m ω - Ktilde)
      · simp only [h1, h2, ↓reduceIte, sub_self]
        split_ifs <;> linarith
      · have hle : symSpectralNorm (empKernelMat m ω - Ktilde) ≤ ε := le_of_not_gt h2
        have hg := hgood ω h1 hle
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_right_iff.mpr fun h => absurd h h2,
          sub_zero, ite_eq_left_iff.mpr fun h => absurd hg h]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> linarith
  linarith

private lemma symElemE_sum_eq_add_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, M i j • symElemE i j = M + Mᵀ := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, symElemE, Matrix.of_apply]
  have hterm : ∀ i j : Fin n,
      M i j * ((if a = i ∧ b = j then (1 : ℝ) else 0) + (if a = j ∧ b = i then 1 else 0)) =
      (if i = a ∧ j = b then M a b else 0) + (if i = b ∧ j = a then M b a else 0) := by
    intro i j
    by_cases h1 : i = a ∧ j = b <;> by_cases h2 : i = b ∧ j = a
    · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, _⟩; simp; ring
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : i ≠ j := fun h => h2 ⟨h, h.symm⟩
      simp [hne, Ne.symm hne]
    · rcases h2 with ⟨rfl, rfl⟩
      have hne : i ≠ j := fun h => h1 ⟨h, h.symm⟩
      simp [hne, Ne.symm hne]
    · have h1' : ¬(a = i ∧ b = j) := fun ⟨ha, hb⟩ => h1 ⟨ha.symm, hb.symm⟩
      have h2' : ¬(a = j ∧ b = i) := fun ⟨ha, hb⟩ => h2 ⟨hb.symm, ha.symm⟩
      simp [h1, h2, h1', h2']
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i = a ∧ j = b then M a b else 0) = M a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = b ∧ j = a then M b a else 0) = M b a := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hib; exact Finset.sum_eq_zero fun j _ => by simp [hib]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

/-- **Theorem 2 (Unconditional Lemma E.1, Finite-Shot Kernel Spectral Concentration, Eq. E14 & Appendix E Audit)**:
For any `n ≥ 1`, `m ≥ 1`, `λ > 0`, and symmetric PSD noisy kernel matrix `K̃` with entries in `[0, 1]`:
(i) **Unconditional Lemma E.1 (exact Eq. E1 / E8)**:
    `P((empKernelMat m ω + (λ / 2) • 1 - K̃).PosSemidef) ≥ 1 - n * exp(-(λ² * m / (4 * n)))`;
    and on this event `empKernelMat m ω + λ • 1` is strictly positive definite (`PosDef`), hence
    invertible; in particular `m ≥ (4 * n / λ²) * log (n / δ₀)` implies `P((K̂ + λ I).PosDef) ≥ 1 - δ₀`;
(ii) **Unconditional Matrix-Hoeffding Spectral Tail (sharper `O(n / ε²)` rate)**:
    For every `ε ≥ 0`, `P(symSpectralNorm (K̂ - K̃) ≥ ε) ≤ 2 * n * exp(-(m * ε² / n))`;
(iii) **Unconditional Paper Eq. (E12)–(E13) Frobenius + Scalar Hoeffding Spectral Tail**:
    For every `ε ≥ 0`, `P(symSpectralNorm (K̂ - K̃) ≥ ε) ≤ 2 * n² * exp(-(2 * m * ε² / n²))`;
(iv) **Unconditional Paper Eq. (E14) Resolvent Perturbation & Training Empirical Deviation**:
    For `p ∈ [0, 1]`, `D > 0`, PSD `K` with `K i i ≤ 1`, `K̃ = (1 - p) • K + (p / D) • J`,
    `0 < δ₁ ≤ 2 n²`, letting `z_hat = (n / λ) * (1 - p) * (1 + 1 / D) + (n / λ) * √(log (2 n² / δ₁) / (2 m))`,
    whenever `z_hat < 1`, with probability `≥ 1 - δ₁ - n * exp(-(λ² * m / (4 * n)))`,
    `K̂ + λ I` is strictly positive definite, its inverse satisfies
    `‖(K̂ + λ I)⁻¹ - (K̄ + λ I)⁻¹‖₂ ≤ (z_hat / λ) / (1 - z_hat)`, and for all labels `|y j| ≤ 1`,
    `(1 / n) ∑ k, |clipUnit (((K̂ * (K̂ + λ I)⁻¹) *ᵥ y) k) - worstHypothesis D lam y| ≤ z_hat / (1 - z_hat)`;
(v) **Appendix E Eq. (E5)/(E7) Independence-vs-Symmetry Audit**:
    `∑ i, ∑ j, M i j • symElemE i j = M + Mᵀ` (so Eq. E7's `= 2 • M` holds iff `M` is symmetric,
    contradicting independence of `Y^{(k;ij)}` and `Y^{(k;ji)}` in Eq. E5), whereas the repaired
    `SymPair n` basis satisfies `∑ q, M q.1.1 q.1.2 • symBasisMat q = M` for symmetric `M` with
    independent summands and `∑ q, (symBasisMat q)^2 = n • 1`. -/
theorem lemmaE1_and_finite_shot_kernel_concentration
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {Ktilde : Matrix (Fin n) (Fin n) ℝ} (hKtilde_psd : Ktilde.PosSemidef)
    (hKtilde_01 : ∀ i j : Fin n, 0 ≤ Ktilde i j ∧ Ktilde i j ≤ 1) :
    (1 - (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) ≤
      ∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef
        then finiteShotPMF Ktilde m ω else 0) ∧
    (∀ ω : SymPair n × Fin m → Bool,
      (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef →
      (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) ∧
    (∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ (n : ℝ) →
      (4 * (n : ℝ) / lam ^ 2) * Real.log ((n : ℝ) / δ₀) ≤ (m : ℝ) →
      1 - δ₀ ≤ ∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef
        then finiteShotPMF Ktilde m ω else 0) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      (∑ ω : SymPair n × Fin m → Bool,
        if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
        then finiteShotPMF Ktilde m ω else 0) ≤
        2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 / (n : ℝ)))) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      (∑ ω : SymPair n × Fin m → Bool,
        if ε ≤ symSpectralNorm (empKernelMat m ω - Ktilde)
        then finiteShotPMF Ktilde m ω else 0) ≤
        2 * (n : ℝ) ^ 2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2 / (n : ℝ) ^ 2))) ∧
    (∀ (p D δ₁ : ℝ) (K : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ p → p ≤ 1 → 0 < D → K.PosSemidef → (∀ i, K i i ≤ 1) →
      Ktilde = (1 - p) • K + (p / D) • onesMat n →
      0 < δ₁ → δ₁ ≤ 2 * (n : ℝ) ^ 2 →
      let z_hat := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D) +
        ((n : ℝ) / lam) * Real.sqrt (Real.log (2 * (n : ℝ) ^ 2 / δ₁) / (2 * (m : ℝ)))
      z_hat < 1 →
      1 - δ₁ - (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) ≤
        ∑ ω : SymPair n × Fin m → Bool,
          if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
            symSpectralNorm ((empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
              worstRegInv n D lam) ≤ (z_hat / lam) / (1 - z_hat) ∧
            ∀ y : Fin n → ℝ, (∀ j, |y j| ≤ 1) →
              (1 / (n : ℝ)) * ∑ k : Fin n,
                |clipUnit (((empKernelMat m ω *
                  (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
                  worstHypothesis D lam y| ≤ z_hat / (1 - z_hat)
          then finiteShotPMF Ktilde m ω else 0) ∧
    ((∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∑ i : Fin n, ∑ j : Fin n, M i j • symElemE i j = M + Mᵀ) ∧
     (∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsHermitian →
      ∑ q : SymPair n, M q.1.1 q.1.2 • symBasisMat q = M) ∧
     (∑ q : SymPair n, symBasisMat q * symBasisMat q =
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have hmh := finiteShot_matrix_hoeffding_bounds hn hm hKtilde_psd.isHermitian hKtilde_01
  refine ⟨hmh.1 lam hlam, finiteShot_posDef_of_lemmaE1 hlam hKtilde_psd, ?_, hmh.2,
    fun ε hε => finiteShot_frob_spectral_tail hn hm hKtilde_psd.isHermitian hKtilde_01 hε,
    fun p D δ₁ K hp0 hp1 hD hK hKd hKt hδ1 hδ2 hz =>
      finiteShot_eqE14_resolvent_and_emp hn hm hlam hKtilde_psd hKtilde_01
        hp0 hp1 hD hK hKd hKt hδ1 hδ2 hz,
    ⟨symElemE_sum_eq_add_transpose, fun _ hM => symBasisMat_reconstruct hM, symBasisMat_sum_sq n⟩⟩
  intro δ₀ hδ0 hδn hmb
  have hE1 := hmh.1 lam hlam
  have htail := lemmaE1_diagonal_audit_and_shot_budgets.2.2.2.1 n lam δ₀ (m : ℝ) hn hlam hδ0 hδn hmb
  have hmono :
      (∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef
        then finiteShotPMF Ktilde m ω else 0) ≤
      ∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef
        then finiteShotPMF Ktilde m ω else 0 := by
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (finiteShot_posDef_of_lemmaE1 hlam hKtilde_psd ω h1) h2
    · exact finiteShotPMF_nonneg hKtilde_01 m ω
    · exact le_rfl
  linarith

/-! ## Section 3: First-Principles McDiarmid, Hoeffding, Rademacher Generalization & Talagrand Contraction -/

/-- i.i.d. product probability weight `D^n(S) = ∏_{k=1}^n D(S_k)` on `Fin n → Z`. -/
def iidPMF {Z : Type*} (n : ℕ) (D : Z → ℝ) (S : Fin n → Z) : ℝ :=
  ∏ k : Fin n, D (S k)

/-- Population expectation `E_{z ~ D}[f(z)] = ∑_z D(z) f(z)` on a finite sample space `Z`. -/
def popMean {Z : Type*} [Fintype Z] (D : Z → ℝ) (f : Z → ℝ) : ℝ :=
  ∑ z : Z, D z * f z

/-- Empirical average `(1 / n) ∑_{k=1}^n f(S_k)` on a sample `S : Fin n → Z`. -/
noncomputable def empMean {Z : Type*} {n : ℕ} (S : Fin n → Z) (f : Z → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, f (S k)

/-- Rademacher sign `±1` encoded by `Bool`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Empirical Rademacher complexity `R̂_S(G) = E_σ [sup_{i : ι} (1 / n) ∑_k σ_k g_i(S_k)]`
for an arbitrary (possibly infinite) indexed function family `g : ι → Z → ℝ`. -/
noncomputable def empRademacher {Z : Type*} {n : ℕ} {ι : Type*}
    (g : ι → Z → ℝ) (S : Fin n → Z) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
    ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S k)

/-! ### Private Hoeffding, McDiarmid, Symmetrization, Talagrand & Kernel-Ball helpers -/

private lemma iidPMF_nonneg {Z : Type*} {n : ℕ} {D : Z → ℝ}
    (hD0 : ∀ z, 0 ≤ D z) (S : Fin n → Z) : 0 ≤ iidPMF n D S :=
  Finset.prod_nonneg fun k _ => hD0 (S k)

private lemma iidPMF_sum_one {Z : Type*} [Fintype Z] (n : ℕ) {D : Z → ℝ}
    (hD1 : ∑ z : Z, D z = 1) : ∑ S : Fin n → Z, iidPMF n D S = 1 := by
  unfold iidPMF
  rw [← Fintype.prod_sum (fun (_ : Fin n) (z : Z) => D z)]
  simp [hD1]

/-- General scalar Hoeffding's Lemma: for any `X : Z → ℝ` taking values in `[a, b]` and PMF `D`
with mean `μ = ∑ z, D z * X z`, `∑ z, D z * exp(t * (X z - μ)) ≤ exp(t² * (b - a)² / 8)`. -/
private lemma hoeffding_bounded_mgf {Z : Type*} [Fintype Z]
    {D : Z → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : Z, D z = 1)
    {X : Z → ℝ} {a b : ℝ} (hab : ∀ z, a ≤ X z ∧ X z ≤ b) (t : ℝ) :
    (∑ z : Z, D z * Real.exp (t * (X z - ∑ w : Z, D w * X w))) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  set μ : ℝ := ∑ w : Z, D w * X w
  have hZne : Nonempty Z := by
    by_contra h
    have h0 : ∑ z : Z, D z = 0 := Finset.sum_eq_zero fun z _ => (h ⟨z⟩).elim
    linarith
  obtain ⟨z0⟩ := hZne
  have ha_le_b : a ≤ b := le_trans (hab z0).1 (hab z0).2
  by_cases hba : a = b
  · subst hba
    have hX : ∀ z, X z = a := fun z => le_antisymm (hab z).2 (hab z).1
    have hμ : μ = a := by simp only [μ, hX, ← Finset.sum_mul, hD1, one_mul]
    simp only [hX, hμ, sub_self, mul_zero, Real.exp_zero, mul_one, hD1, zero_pow two_ne_zero,
      zero_div, le_rfl]
  have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne ha_le_b hba)
  have hμ_ge : a ≤ μ := by
    calc a = ∑ w : Z, D w * a := by rw [← Finset.sum_mul, hD1, one_mul]
      _ ≤ ∑ w : Z, D w * X w :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hab w).1 (hD0 w)
  have hμ_le : μ ≤ b := by
    calc ∑ w : Z, D w * X w
        ≤ ∑ w : Z, D w * b :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hab w).2 (hD0 w)
      _ = b := by rw [← Finset.sum_mul, hD1, one_mul]
  -- Elementary convexity of exp on [0, t * (b - a)] via monotone/antitone derivative
  have hexp_conv : ∀ z : Z,
      Real.exp (t * (X z - a)) ≤
        ((b - X z) / (b - a)) * 1 + ((X z - a) / (b - a)) * Real.exp (t * (b - a)) := by
    intro z
    set α : ℝ := (X z - a) / (b - a)
    set u : ℝ := t * (b - a)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (hab z).1) hba_pos.le
    have h1mα : (b - X z) / (b - a) = 1 - α := by
      simp only [α]; field_simp [hba_pos.ne']; ring
    have hα1 : α ≤ 1 := by
      have : 0 ≤ (b - X z) / (b - a) := div_nonneg (sub_nonneg.mpr (hab z).2) hba_pos.le
      linarith
    have hcomb : α * u = t * (X z - a) := by
      simp only [α, u]; field_simp [hba_pos.ne']
    rw [h1mα, ← hcomb, mul_one]
    let φ : ℝ → ℝ := fun x => (1 - x) + x * Real.exp u - Real.exp (x * u)
    let φ' : ℝ → ℝ := fun x => Real.exp u - 1 - u * Real.exp (x * u)
    have hφ_d : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => y * Real.exp u) (Real.exp u) x := by
        simpa using (hasDerivAt_id' x).mul_const (Real.exp u)
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (y * u)) (Real.exp (x * u) * u) x :=
        ((hasDerivAt_id' x).mul_const u).exp.congr_deriv (by ring)
      convert (h1.fun_add h2).fun_sub h3 using 1
      simp only [φ']; ring
    have hφ'_d : ∀ x : ℝ, HasDerivAt φ' (-(u ^ 2 * Real.exp (x * u))) x := by
      intro x
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (y * u)) (Real.exp (x * u) * u) x :=
        ((hasDerivAt_id' x).mul_const u).exp.congr_deriv (by ring)
      convert (hasDerivAt_const x (Real.exp u - 1)).fun_sub (h3.const_mul u) using 1
      ring
    have hφ'_anti : Antitone φ' := by
      apply antitone_of_deriv_nonpos
      · intro x; exact (hφ'_d x).differentiableAt
      · intro x
        rw [(hφ'_d x).deriv]
        exact neg_nonpos.mpr (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)
    have hφ_nn : 0 ≤ φ α := by
      rcases le_total 0 (φ' α) with hpos | hneg
      · have hmono : MonotoneOn φ (Set.Icc 0 α) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
          · exact fun x _ => (hφ_d x).continuousAt.continuousWithinAt
          · exact fun x _ => (hφ_d x).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [(hφ_d x).deriv]
            have hle : x ≤ α := (interior_subset hx).2
            exact le_trans hpos (hφ'_anti hle)
        have hge := hmono ⟨le_rfl, hα0⟩ ⟨hα0, le_rfl⟩ hα0
        have hφ0 : φ 0 = 0 := by simp [φ]
        linarith
      · have hanti : AntitoneOn φ (Set.Icc α 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc α 1)
          · exact fun x _ => (hφ_d x).continuousAt.continuousWithinAt
          · exact fun x _ => (hφ_d x).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [(hφ_d x).deriv]
            have hge : α ≤ x := (interior_subset hx).1
            exact le_trans (hφ'_anti hge) hneg
        have hge := hanti ⟨le_rfl, hα1⟩ ⟨hα1, le_rfl⟩ hα1
        have hφ1 : φ 1 = 0 := by simp [φ]
        linarith
    simp only [φ] at hφ_nn
    linarith
  set q : ℝ := (μ - a) / (b - a)
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hμ_ge) hba_pos.le
  have hq1 : q ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hμ_le a)
  have hsum_le : ∑ z : Z, D z * Real.exp (t * (X z - a)) ≤
      q * Real.exp (t * (b - a)) + (1 - q) := by
    calc ∑ z : Z, D z * Real.exp (t * (X z - a))
        ≤ ∑ z : Z, D z * (((b - X z) / (b - a)) * 1 +
            ((X z - a) / (b - a)) * Real.exp (t * (b - a))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hexp_conv z) (hD0 z)
      _ = ((∑ z : Z, D z * (b - X z)) / (b - a)) +
          ((∑ z : Z, D z * (X z - a)) / (b - a)) * Real.exp (t * (b - a)) := by
          simp only [mul_one, mul_add, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun z _ => by ring
      _ = q * Real.exp (t * (b - a)) + (1 - q) := by
          have hs1 : ∑ z : Z, D z * (X z - a) = μ - a := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hD1, one_mul, μ]
          have hs2 : ∑ z : Z, D z * (b - X z) = b - μ := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hD1, one_mul, μ]
          rw [hs1, hs2]
          simp only [q]; field_simp [hba_pos.ne']; ring
  have hbern := hoeffding_bernoulli_mgf hq0 hq1 (t * (b - a))
  have htot := le_trans hsum_le hbern
  have hshift :
      (∑ z : Z, D z * Real.exp (t * (X z - μ))) =
      Real.exp (-(t * (μ - a))) * ∑ z : Z, D z * Real.exp (t * (X z - a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [hshift]
  have hmul := mul_le_mul_of_nonneg_left htot (Real.exp_pos (-(t * (μ - a)))).le
  refine le_trans hmul ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hqmul : t * (b - a) * q = t * (μ - a) := by
    simp only [q]; field_simp [hba_pos.ne']
  rw [hqmul]
  ring_nf; exact le_rfl

/-- McDiarmid's MGF bound on `Fin n → Z` proved by induction on `n`. -/
private lemma mcdiarmid_mgf {Z : Type*} [Fintype Z]
    (D : Z → ℝ) (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : Z, D z = 1) :
    ∀ (n : ℕ) (f : (Fin n → Z) → ℝ) (c : Fin n → ℝ),
      (∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f (Function.update S i z') - f S| ≤ c i) →
      ∀ t : ℝ,
        (∑ S : Fin n → Z, iidPMF n D S *
          Real.exp (t * (f S - ∑ T : Fin n → Z, iidPMF n D T * f T))) ≤
        Real.exp ((t ^ 2 / 8) * ∑ i : Fin n, (c i) ^ 2) := by
  have hZne : (Finset.univ : Finset Z).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ z : Z, D z = 0 := by rw [← Finset.sum_empty (f := D), ← h]
    linarith
  intro n
  induction n with
  | zero =>
      intro f c _ t
      have huniq : ∀ S : Fin 0 → Z, S = Fin.elim0 := fun S => funext fun i => Fin.elim0 i
      have hsum_eq : ∀ h : (Fin 0 → Z) → ℝ, ∑ S : Fin 0 → Z, h S = h Fin.elim0 := fun h => by
        rw [Finset.sum_eq_single Fin.elim0]
        · intro S _ hne; exact absurd (huniq S) hne
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp [iidPMF]
  | succ n ih =>
      intro f c hbd t
      -- Equivalence (Fin (n + 1) → Z) ≃ Z × (Fin n → Z)
      let e : (Fin (n + 1) → Z) ≃ Z × (Fin n → Z) :=
        { toFun := fun S => (S 0, fun i : Fin n => S i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun S => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨z, S'⟩ => by
            ext
            · simp
            · simp }
      have he_pmf : ∀ (z : Z) (S' : Fin n → Z),
          iidPMF (n + 1) D (Fin.cons z S') = D z * iidPMF n D S' := fun z S' => by
        unfold iidPMF
        rw [Fin.prod_univ_succ]
        simp
      -- Conditional expectation g(S') = E_{z ~ D}[f(Fin.cons z S')]
      let g : (Fin n → Z) → ℝ := fun S' => ∑ z : Z, D z * f (Fin.cons z S')
      have hmean_eq : (∑ T : Fin (n + 1) → Z, iidPMF (n + 1) D T * f T) =
          ∑ S' : Fin n → Z, iidPMF n D S' * g S' := by
        rw [Fintype.sum_equiv e _ (fun p : Z × (Fin n → Z) =>
          iidPMF (n + 1) D (e.symm p) * f (e.symm p)) (fun S => by rw [e.symm_apply_apply])]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun S' _ => ?_
        simp only [e, Equiv.coe_fn_symm_mk, he_pmf, g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
      have hg_bd : ∀ (S' : Fin n → Z) (i : Fin n) (z' : Z),
          |g (Function.update S' i z') - g S'| ≤ c i.succ := by
        intro S' i z'
        simp only [g, ← Finset.sum_sub_distrib, ← mul_sub]
        calc |∑ z : Z, D z * (f (Fin.cons z (Function.update S' i z')) - f (Fin.cons z S'))|
            ≤ ∑ z : Z, |D z * (f (Fin.cons z (Function.update S' i z')) - f (Fin.cons z S'))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ z : Z, D z * c i.succ := by
              refine Finset.sum_le_sum fun z _ => ?_
              rw [abs_mul, abs_of_nonneg (hD0 z)]
              refine mul_le_mul_of_nonneg_left ?_ (hD0 z)
              have hupd : (Fin.cons z (Function.update S' i z') : Fin (n + 1) → Z) =
                  Function.update (Fin.cons z S' : Fin (n + 1) → Z) i.succ z' := by
                funext k
                refine Fin.cases ?_ ?_ k
                · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
                · intro j
                  by_cases hji : j = i
                  · subst hji; simp
                  · simp [hji, Fin.succ_inj]
              rw [hupd]
              exact hbd (Fin.cons z S') i.succ z'
          _ = c i.succ := by rw [← Finset.sum_mul, hD1, one_mul]
      -- Condition on S' and apply hoeffding_bounded_mgf to z ↦ f(Fin.cons z S')
      have hcond : ∀ S' : Fin n → Z,
          (∑ z : Z, D z * Real.exp (t * (f (Fin.cons z S') - g S'))) ≤
            Real.exp (t ^ 2 * (c 0) ^ 2 / 8) := by
        intro S'
        let a := Finset.univ.inf' hZne (fun z : Z => f (Fin.cons z S'))
        let b := Finset.univ.sup' hZne (fun z : Z => f (Fin.cons z S'))
        have hab : ∀ z : Z, a ≤ f (Fin.cons z S') ∧ f (Fin.cons z S') ≤ b := fun z =>
          ⟨Finset.inf'_le (f := fun w : Z => f (Fin.cons w S')) (Finset.mem_univ z),
           Finset.le_sup' (f := fun w : Z => f (Fin.cons w S')) (Finset.mem_univ z)⟩
        obtain ⟨zmin, _, hzmin⟩ := Finset.exists_mem_eq_inf' hZne (fun z : Z => f (Fin.cons z S'))
        obtain ⟨zmax, _, hzmax⟩ := Finset.exists_mem_eq_sup' hZne (fun z : Z => f (Fin.cons z S'))
        have hba_le : b - a ≤ c 0 := by
          have hupd : (Fin.cons zmax S' : Fin (n + 1) → Z) =
              Function.update (Fin.cons zmin S' : Fin (n + 1) → Z) 0 zmax := by
            funext k; refine Fin.cases ?_ ?_ k <;> simp
          have h1 := hbd (Fin.cons zmin S') 0 zmax
          rw [← hupd] at h1
          have hle : f (Fin.cons zmax S') - f (Fin.cons zmin S') ≤ c 0 :=
            le_trans (le_abs_self _) h1
          simp only [a, b, hzmin, hzmax]
          exact hle
        have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (le_trans (hab zmin).1 (hab zmin).2)
        have hsq : (b - a) ^ 2 ≤ (c 0) ^ 2 := pow_le_pow_left₀ hba_nn hba_le 2
        calc (∑ z : Z, D z * Real.exp (t * (f (Fin.cons z S') - g S')))
            ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := hoeffding_bounded_mgf hD0 hD1 hab t
          _ ≤ Real.exp (t ^ 2 * (c 0) ^ 2 / 8) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      set μ : ℝ := ∑ S' : Fin n → Z, iidPMF n D S' * g S'
      rw [hmean_eq]
      rw [Fintype.sum_equiv e _ (fun p : Z × (Fin n → Z) =>
        iidPMF (n + 1) D (e.symm p) * Real.exp (t * (f (e.symm p) - μ)))
        (fun S => by rw [e.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hfactor : ∀ S' : Fin n → Z,
          (∑ z : Z, iidPMF (n + 1) D (e.symm (z, S')) * Real.exp (t * (f (e.symm (z, S')) - μ))) =
          iidPMF n D S' * Real.exp (t * (g S' - μ)) *
            ∑ z : Z, D z * Real.exp (t * (f (Fin.cons z S') - g S')) := by
        intro S'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [e, Equiv.coe_fn_symm_mk, he_pmf]
        have hexp : Real.exp (t * (g S' - μ)) * Real.exp (t * (f (Fin.cons z S') - g S')) =
            Real.exp (t * (f (Fin.cons z S') - μ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc D z * iidPMF n D S' * Real.exp (t * (f (Fin.cons z S') - μ))
            = D z * iidPMF n D S' *
                (Real.exp (t * (g S' - μ)) * Real.exp (t * (f (Fin.cons z S') - g S'))) := by
              rw [hexp]
          _ = iidPMF n D S' * Real.exp (t * (g S' - μ)) *
                (D z * Real.exp (t * (f (Fin.cons z S') - g S'))) := by ring
      simp_rw [hfactor]
      calc (∑ S' : Fin n → Z, iidPMF n D S' * Real.exp (t * (g S' - μ)) *
              ∑ z : Z, D z * Real.exp (t * (f (Fin.cons z S') - g S')))
          ≤ ∑ S' : Fin n → Z, iidPMF n D S' * Real.exp (t * (g S' - μ)) *
              Real.exp (t ^ 2 * (c 0) ^ 2 / 8) :=
            Finset.sum_le_sum fun S' _ =>
              mul_le_mul_of_nonneg_left (hcond S')
                (mul_nonneg (iidPMF_nonneg hD0 S') (Real.exp_pos _).le)
        _ = (∑ S' : Fin n → Z, iidPMF n D S' * Real.exp (t * (g S' - μ))) *
              Real.exp (t ^ 2 * (c 0) ^ 2 / 8) := (Finset.sum_mul ..).symm
        _ ≤ Real.exp ((t ^ 2 / 8) * ∑ i : Fin n, (c i.succ) ^ 2) *
              Real.exp (t ^ 2 * (c 0) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right (ih g (fun i => c i.succ) hg_bd t) (Real.exp_pos _).le
        _ = Real.exp ((t ^ 2 / 8) * ∑ i : Fin (n + 1), (c i) ^ 2) := by
            rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

/-- First-principles McDiarmid's inequality (upper and lower tails) on `Fin n → Z`. -/
private lemma mcdiarmid_tails {Z : Type*} [Fintype Z] {n : ℕ}
    {D : Z → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : Z, D z = 1)
    {f : (Fin n → Z) → ℝ} {c : Fin n → ℝ}
    (hbd : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f (Function.update S i z') - f S| ≤ c i)
    (hc_pos : 0 < ∑ i : Fin n, (c i) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ S : Fin n → Z,
      if ε ≤ f S - ∑ T : Fin n → Z, iidPMF n D T * f T then iidPMF n D S else 0) ≤
      Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2)) ∧
    (∑ S : Fin n → Z,
      if ε ≤ (∑ T : Fin n → Z, iidPMF n D T * f T) - f S then iidPMF n D S else 0) ≤
      Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2)) := by
  have hone : ∀ (g : (Fin n → Z) → ℝ),
      (∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |g (Function.update S i z') - g S| ≤ c i) →
      (∑ S : Fin n → Z,
        if ε ≤ g S - ∑ T : Fin n → Z, iidPMF n D T * g T then iidPMF n D S else 0) ≤
        Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2)) := by
    intro g hg
    set V : ℝ := ∑ i : Fin n, (c i) ^ 2
    set t : ℝ := 4 * ε / V
    have ht : 0 ≤ t := div_nonneg (by positivity) hc_pos.le
    set μ := ∑ T : Fin n → Z, iidPMF n D T * g T
    have hmarkov :
        (∑ S : Fin n → Z, if ε ≤ g S - μ then iidPMF n D S else 0) * Real.exp (t * ε) ≤
        ∑ S : Fin n → Z, iidPMF n D S * Real.exp (t * (g S - μ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      split_ifs with hge
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht)) (iidPMF_nonneg hD0 S)
      · rw [zero_mul]; exact mul_nonneg (iidPMF_nonneg hD0 S) (Real.exp_pos _).le
    have hmgf := mcdiarmid_mgf D hD0 hD1 n g c hg t
    have hcomb := le_trans hmarkov hmgf
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-(t * ε))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
    refine le_trans hmul (Real.exp_le_exp.mpr ?_)
    have hident : t ^ 2 / 8 * V + -(t * ε) = -(2 * ε ^ 2 / V) := by
      simp only [t]; field_simp [hc_pos.ne']; ring
    linarith
  refine ⟨hone f hbd, ?_⟩
  have hneg_bd : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z),
      |(-f (Function.update S i z')) - (-f S)| ≤ c i := fun S i z' => by
    have hrew : -f (Function.update S i z') - -f S = -(f (Function.update S i z') - f S) := by ring
    rw [hrew, abs_neg]
    exact hbd S i z'
  have hlo := hone (fun S => -f S) hneg_bd
  have hrew_sum : (∑ T : Fin n → Z, iidPMF n D T * (-f T)) = -(∑ T : Fin n → Z, iidPMF n D T * f T) := by
    simp [mul_neg, Finset.sum_neg_distrib]
  refine le_trans (le_of_eq ?_) hlo
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hrew_sum]
  have hsub : -f S - -(∑ T : Fin n → Z, iidPMF n D T * f T) =
      (∑ T : Fin n → Z, iidPMF n D T * f T) - f S := by ring
  rw [hsub]

/-- First-principles Lemma A.1 (General Hoeffding inequality on `Fin n → Z`). -/
private lemma hoeffding_sum_bounded {Z : Type*} [Fintype Z] {n : ℕ}
    {D : Z → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : Z, D z = 1)
    {X : Fin n → Z → ℝ} {a b : Fin n → ℝ}
    (hX : ∀ i z, a i ≤ X i z ∧ X i z ≤ b i)
    (hV : 0 < ∑ i : Fin n, (b i - a i) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ S : Fin n → Z,
      if ε ≤ (∑ i : Fin n, X i (S i)) - ∑ i : Fin n, popMean D (X i)
      then iidPMF n D S else 0) ≤
      Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2)) ∧
    (∑ S : Fin n → Z,
      if ε ≤ (∑ i : Fin n, popMean D (X i)) - ∑ i : Fin n, X i (S i)
      then iidPMF n D S else 0) ≤
      Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2)) := by
  let f : (Fin n → Z) → ℝ := fun S => ∑ i : Fin n, X i (S i)
  have hbd : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z),
      |f (Function.update S i z') - f S| ≤ b i - a i := by
    intro S i z'
    have hdiff : f (Function.update S i z') - f S = X i z' - X i (S i) := by
      simp only [f, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiff, abs_le]
    constructor <;> linarith [(hX i z').1, (hX i z').2, (hX i (S i)).1, (hX i (S i)).2]
  have hmean : (∑ T : Fin n → Z, iidPMF n D T * f T) = ∑ i : Fin n, popMean D (X i) := by
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Marginalize iidPMF n D onto coordinate i
    let e : (Fin n → Z) ≃ Z × ({ j : Fin n // j ≠ i } → Z) :=
      { toFun := fun T => (T i, fun j => T j.1)
        invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
        left_inv := fun T => by
          funext k; by_cases h : k = i
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨z, r⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
    rw [Fintype.sum_equiv e _ (fun p => iidPMF n D (e.symm p) * X i p.1)
      (fun T => by rw [e.symm_apply_apply]; rfl)]
    rw [Fintype.sum_prod_type]
    unfold popMean
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsplit : ∀ r : { j : Fin n // j ≠ i } → Z,
        iidPMF n D (e.symm (z, r)) * X i z =
        (∏ j : { j : Fin n // j ≠ i }, D (r j)) * (D z * X i z) := by
      intro r
      unfold iidPMF
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : D (e.symm (z, r) i) = D z := by simp [e]
      have hrest : (∏ k ∈ Finset.univ.erase i, D (e.symm (z, r) k)) =
          ∏ j : { j : Fin n // j ≠ i }, D (r j) := by
        rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun k => k ≠ i) (by intro x; simp)]
        refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => by simp [e, hk]
      rw [h0, hrest]; ring
    simp_rw [hsplit, ← Finset.sum_mul]
    have hsum1 : (∑ r : { j : Fin n // j ≠ i } → Z, ∏ j : { j : Fin n // j ≠ i }, D (r j)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : { j : Fin n // j ≠ i }) (w : Z) => D w)]
      simp [hD1]
    rw [hsum1, one_mul]
  have hmcd := mcdiarmid_tails hD0 hD1 hbd hV hε
  simpa only [hmean] using hmcd

/-- **First-Principles Lemma A.3 (Mohri et al. Thm. 3.3 — Uniform Rademacher Generalization Bound)**:
For any nonempty (possibly infinite) class `g : ι → Z → ℝ` with values in `[0, 1]`, any finite
distribution `D` on `Z`, `n ≥ 1`, and `0 < δ < 1`: with probability `≥ 1 - δ` over `S ~ D^n`,
every `i : ι` obeys `popMean D (g i) ≤ empMean S (g i) + 2 * empRademacher g S + 3 * √(log(2/δ) / (2n))`. -/
private lemma rademacher_generalization_lemmaA3
    {Z : Type*} [Fintype Z] {ι : Type*} [Nonempty ι] {n : ℕ} (hn : 1 ≤ n)
    {D : Z → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : Z, D z = 1)
    {g : ι → Z → ℝ} (hg : ∀ i z, 0 ≤ g i z ∧ g i z ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ∑ S : Fin n → Z,
      if ∀ i : ι, popMean D (g i) ≤
          empMean S (g i) + 2 * empRademacher g S + 3 * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))
      then iidPMF n D S else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let Φ : (Fin n → Z) → ℝ := fun S => ⨆ i : ι, (popMean D (g i) - empMean S (g i))
  have hpop_01 : ∀ i : ι, 0 ≤ popMean D (g i) ∧ popMean D (g i) ≤ 1 := fun i => by
    constructor
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (hD0 z) (hg i z).1
    · calc popMean D (g i) ≤ ∑ z : Z, D z * 1 :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hg i z).2 (hD0 z)
        _ = 1 := by simp [hD1]
  have hemp_01 : ∀ (S : Fin n → Z) (i : ι), 0 ≤ empMean S (g i) ∧ empMean S (g i) ≤ 1 := fun S i => by
    unfold empMean
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hg i (S k)).1)
    · calc (1 / (n : ℝ)) * ∑ k : Fin n, g i (S k)
          ≤ (1 / (n : ℝ)) * ∑ _k : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hg i (S k)).2) (by positivity)
        _ = 1 := by simp [hn_pos.ne']
  have hΦ_bdd : ∀ S : Fin n → Z, BddAbove (Set.range fun i : ι => popMean D (g i) - empMean S (g i)) :=
    fun S => ⟨1, by rintro _ ⟨i, rfl⟩; linarith [(hpop_01 i).2, (hemp_01 S i).1]⟩
  have hΦ_bd : ∀ (S : Fin n → Z) (k : Fin n) (z' : Z),
      |Φ (Function.update S k z') - Φ S| ≤ 1 / (n : ℝ) := by
    have hone_dir : ∀ (S₁ S₂ : Fin n → Z) (k : Fin n),
        (∀ j, j ≠ k → S₁ j = S₂ j) → Φ S₁ - Φ S₂ ≤ 1 / (n : ℝ) := by
      intro S₁ S₂ k hagree
      have hle : Φ S₁ ≤ Φ S₂ + 1 / (n : ℝ) := by
        refine ciSup_le fun i => ?_
        have hi : popMean D (g i) - empMean S₂ (g i) ≤ Φ S₂ := le_ciSup (hΦ_bdd S₂) i
        have hdiff : empMean S₂ (g i) - empMean S₁ (g i) ≤ 1 / (n : ℝ) := by
          unfold empMean
          rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
          · have h1 : g i (S₂ k) - g i (S₁ k) ≤ 1 := by linarith [(hg i (S₂ k)).2, (hg i (S₁ k)).1]
            nlinarith [div_nonneg zero_le_one hn_pos.le]
          · intro j _ hjk; rw [hagree j hjk, sub_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      linarith
    intro S k z'
    rw [abs_le]
    constructor
    · have := hone_dir S (Function.update S k z') k (fun j hj => (Function.update_of_ne hj z' S).symm)
      linarith
    · exact hone_dir (Function.update S k z') S k (fun j hj => Function.update_of_ne hj z' S)
  -- Bounded differences of empRademacher g
  have hR_bdd : ∀ (S : Fin n → Z) (σ : Fin n → Bool),
      BddAbove (Set.range fun i : ι => (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S k)) := by
    intro S σ
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hterm : ∀ k : Fin n, radSign (σ k) * g i (S k) ≤ 1 := fun k => by
      cases σ k <;> simp only [radSign, ↓reduceIte, Bool.false_eq_true] <;>
        linarith [(hg i (S k)).1, (hg i (S k)).2]
    calc (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S k)
        ≤ (1 / (n : ℝ)) * ∑ _k : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
      _ = 1 := by simp [hn_pos.ne']
  have hR_bd : ∀ (S : Fin n → Z) (k : Fin n) (z' : Z),
      |empRademacher g (Function.update S k z') - empRademacher g S| ≤ 1 / (n : ℝ) := by
    have hone_dir : ∀ (S₁ S₂ : Fin n → Z) (k : Fin n),
        (∀ j, j ≠ k → S₁ j = S₂ j) → empRademacher g S₁ - empRademacher g S₂ ≤ 1 / (n : ℝ) := by
      intro S₁ S₂ k hagree
      unfold empRademacher
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ σ : Fin n → Bool,
          (⨆ i : ι, (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₁ j)) -
          (⨆ i : ι, (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₂ j)) ≤ 1 / (n : ℝ) := by
        intro σ
        have hle : (⨆ i : ι, (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₁ j)) ≤
            (⨆ i : ι, (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₂ j)) + 1 / (n : ℝ) := by
          refine ciSup_le fun i => ?_
          have hi := le_ciSup (hR_bdd S₂ σ) i
          have hdiff : (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₁ j) -
              (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₂ j) ≤ 1 / (n : ℝ) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
            · have h1 : radSign (σ k) * g i (S₁ k) - radSign (σ k) * g i (S₂ k) ≤ 1 := by
                cases σ k <;> simp only [radSign, ↓reduceIte, Bool.false_eq_true] <;>
                  linarith [(hg i (S₁ k)).1, (hg i (S₁ k)).2, (hg i (S₂ k)).1, (hg i (S₂ k)).2]
              nlinarith [div_nonneg zero_le_one hn_pos.le]
            · intro j _ hjk; rw [hagree j hjk, sub_self]
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith
        linarith
      calc (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
            ((⨆ i : ι, (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₁ j)) -
             (⨆ i : ι, (1 / (n : ℝ)) * ∑ j : Fin n, radSign (σ j) * g i (S₂ j)))
          ≤ (1 / (2 ^ n : ℝ)) * ∑ _σ : Fin n → Bool, (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hterm σ) (by positivity)
        _ = 1 / (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2]
    intro S k z'
    rw [abs_le]
    constructor
    · have := hone_dir S (Function.update S k z') k (fun j hj => (Function.update_of_ne hj z' S).symm)
      linarith
    · exact hone_dir (Function.update S k z') S k (fun j hj => Function.update_of_ne hj z' S)
  -- Symmetrization: E_S[Φ(S)] ≤ 2 * E_S[empRademacher g S]
  have hsymm :
      (∑ S : Fin n → Z, iidPMF n D S * Φ S) ≤
      2 * ∑ S : Fin n → Z, iidPMF n D S * empRademacher g S := by
    have hpop_eq_exp : ∀ i : ι,
        popMean D (g i) = ∑ S' : Fin n → Z, iidPMF n D S' * empMean S' (g i) := by
      intro i
      unfold empMean
      have hpull : (∑ S' : Fin n → Z, iidPMF n D S' * ((1 / (n : ℝ)) * ∑ k : Fin n, g i (S' k))) =
          (1 / (n : ℝ)) * ∑ k : Fin n, ∑ S' : Fin n → Z, iidPMF n D S' * g i (S' k) := by
        calc (∑ S' : Fin n → Z, iidPMF n D S' * ((1 / (n : ℝ)) * ∑ k : Fin n, g i (S' k)))
            = (1 / (n : ℝ)) * ∑ S' : Fin n → Z, ∑ k : Fin n, iidPMF n D S' * g i (S' k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S' _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = (1 / (n : ℝ)) * ∑ k : Fin n, ∑ S' : Fin n → Z, iidPMF n D S' * g i (S' k) := by
              rw [Finset.sum_comm]
      rw [hpull]
      have hcoord : ∀ k : Fin n, ∑ S' : Fin n → Z, iidPMF n D S' * g i (S' k) = popMean D (g i) := by
        intro k
        let e : (Fin n → Z) ≃ Z × ({ j : Fin n // j ≠ k } → Z) :=
          { toFun := fun T => (T k, fun j => T j.1)
            invFun := fun p j => if h : j = k then p.1 else p.2 ⟨j, h⟩
            left_inv := fun T => by
              funext j; by_cases h : j = k
              · subst h; simp
              · simp [h]
            right_inv := fun ⟨z, r⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
        rw [Fintype.sum_equiv e _ (fun p => iidPMF n D (e.symm p) * g i p.1)
          (fun T => by rw [e.symm_apply_apply]; rfl), Fintype.sum_prod_type]
        unfold popMean
        refine Finset.sum_congr rfl fun z _ => ?_
        have hsp : ∀ r : { j : Fin n // j ≠ k } → Z,
            iidPMF n D (e.symm (z, r)) * g i z =
            (∏ j : { j : Fin n // j ≠ k }, D (r j)) * (D z * g i z) := fun r => by
          unfold iidPMF
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have h0 : D (e.symm (z, r) k) = D z := by simp [e]
          have hrest : (∏ j ∈ Finset.univ.erase k, D (e.symm (z, r) j)) =
              ∏ j : { j : Fin n // j ≠ k }, D (r j) := by
            rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun j => j ≠ k) (by intro x; simp)]
            refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [e, hj]
          rw [h0, hrest]; ring
        simp_rw [hsp, ← Finset.sum_mul]
        have h1 : (∑ r : { j : Fin n // j ≠ k } → Z, ∏ j : { j : Fin n // j ≠ k }, D (r j)) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : { j : Fin n // j ≠ k }) (w : Z) => D w)]
          exact Finset.prod_eq_one fun _ _ => hD1
        rw [h1, one_mul]
      simp_rw [hcoord]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hdiff_bdd : ∀ (S S' : Fin n → Z) (σ : Fin n → Bool),
        BddAbove (Set.range fun i : ι =>
          (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k))) := by
      intro S S' σ
      refine ⟨1, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hterm : ∀ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k)) ≤ 1 := fun k => by
        cases σ k <;> simp only [radSign, ↓reduceIte, Bool.false_eq_true] <;>
          linarith [(hg i (S' k)).1, (hg i (S' k)).2, (hg i (S k)).1, (hg i (S k)).2]
      calc (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k))
          ≤ (1 / (n : ℝ)) * ∑ _k : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
        _ = 1 := by simp [hn_pos.ne']
    -- Step 1: Jensen on sup: Φ(S) ≤ E_{S'}[sup_i (empMean S' g_i - empMean S g_i)]
    have hstep1 : ∀ S : Fin n → Z,
        Φ S ≤ ∑ S' : Fin n → Z, iidPMF n D S' *
          ⨆ i : ι, (empMean S' (g i) - empMean S (g i)) := by
      intro S
      refine ciSup_le fun i => ?_
      rw [hpop_eq_exp i]
      have hconst : empMean S (g i) = ∑ S' : Fin n → Z, iidPMF n D S' * empMean S (g i) := by
        rw [← Finset.sum_mul, iidPMF_sum_one n hD1, one_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun S' _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (iidPMF_nonneg hD0 S')
      have hbdd : BddAbove (Set.range fun j : ι => empMean S' (g j) - empMean S (g j)) :=
        ⟨1, by rintro _ ⟨j, rfl⟩; linarith [(hemp_01 S' j).2, (hemp_01 S j).1]⟩
      exact le_ciSup hbdd i
    -- Step 2: For every sign vector σ, swapping coordinates where σ k = false preserves D^n × D^n
    have hstep2 : ∀ σ : Fin n → Bool,
        (∑ S : Fin n → Z, ∑ S' : Fin n → Z,
          (iidPMF n D S * iidPMF n D S') * ⨆ i : ι, (empMean S' (g i) - empMean S (g i))) =
        ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
          (iidPMF n D S * iidPMF n D S') *
            ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k)) := by
      intro σ
      let sw : (Fin n → Z) × (Fin n → Z) ≃ (Fin n → Z) × (Fin n → Z) :=
        { toFun := fun p =>
            (fun k => if σ k then p.1 k else p.2 k, fun k => if σ k then p.2 k else p.1 k)
          invFun := fun p =>
            (fun k => if σ k then p.1 k else p.2 k, fun k => if σ k then p.2 k else p.1 k)
          left_inv := fun ⟨S, S'⟩ => by
            ext k <;> (by_cases h : σ k <;> simp [h])
          right_inv := fun ⟨S, S'⟩ => by
            ext k <;> (by_cases h : σ k <;> simp [h]) }
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv sw _ _ fun ⟨S, S'⟩ => ?_).symm
      simp only [sw, Equiv.coe_fn_mk]
      have hpmf_sw :
          iidPMF n D (fun k => if σ k then S k else S' k) *
            iidPMF n D (fun k => if σ k then S' k else S k) =
          iidPMF n D S * iidPMF n D S' := by
        unfold iidPMF
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => by
          cases h : σ k
          · simp [h, mul_comm]
          · simp [h]
      rw [hpmf_sw]
      congr 1
      refine congrArg iSup (funext fun i => ?_)
      unfold empMean
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by
        cases h : σ k
        · simp [h, radSign]
        · simp [h, radSign]
    -- Step 3: Average over σ and split sup(a - b) ≤ sup(a) + sup(-b)
    have hstep3 :
        (∑ S : Fin n → Z, ∑ S' : Fin n → Z,
          (iidPMF n D S * iidPMF n D S') * ⨆ i : ι, (empMean S' (g i) - empMean S (g i))) ≤
        2 * ∑ S : Fin n → Z, iidPMF n D S * empRademacher g S := by
      have havg :
          (∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (iidPMF n D S * iidPMF n D S') * ⨆ i : ι, (empMean S' (g i) - empMean S (g i))) =
          (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (iidPMF n D S * iidPMF n D S') *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k)) := by
        have hconst : ∀ x : ℝ, x = (1 / (2 ^ n : ℝ)) * ∑ _σ : Fin n → Bool, x := fun x => by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2]
        conv_lhs => rw [hconst (∑ S : Fin n → Z, ∑ S' : Fin n → Z,
          (iidPMF n D S * iidPMF n D S') * ⨆ i : ι, (empMean S' (g i) - empMean S (g i)))]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => hstep2 σ
      rw [havg]
      have hsplit_sup : ∀ (σ : Fin n → Bool) (S S' : Fin n → Z),
          (⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k))) ≤
          (⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k)) +
          (⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k)) := by
        intro σ S S'
        refine ciSup_le fun i => ?_
        have h1 := le_ciSup (hR_bdd S' σ) i
        have h2 := le_ciSup (hR_bdd S (fun k => !(σ k))) i
        have hrew : (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k)) =
            (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k) +
            (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by cases σ k <;> simp [radSign] <;> ring
        linarith
      have hle_split :
          (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (iidPMF n D S * iidPMF n D S') *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (g i (S' k) - g i (S k)) ≤
          (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (iidPMF n D S * iidPMF n D S') *
              ((⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k)) +
               (⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun S' _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hsplit_sup σ S S')
          (mul_nonneg (iidPMF_nonneg hD0 S) (iidPMF_nonneg hD0 S'))
      refine le_trans hle_split (le_of_eq ?_)
      simp only [mul_add, Finset.sum_add_distrib]
      have hterm1 :
          (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (iidPMF n D S * iidPMF n D S') *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k) =
          ∑ S' : Fin n → Z, iidPMF n D S' * empRademacher g S' := by
        unfold empRademacher
        have hinner : ∀ σ : Fin n → Bool,
            (∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              (iidPMF n D S * iidPMF n D S') *
                ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k)) =
            ∑ S' : Fin n → Z, iidPMF n D S' *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k) := by
          intro σ
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S' _ => ?_
          have h1 : ∀ S : Fin n → Z, (iidPMF n D S * iidPMF n D S') *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k) =
              iidPMF n D S * (iidPMF n D S' *
                ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * g i (S' k)) := fun _ => by ring
          simp_rw [h1, ← Finset.sum_mul, iidPMF_sum_one n hD1, one_mul]
        simp_rw [hinner]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S' _ => ?_
        rw [← Finset.mul_sum]; ring
      have hterm2 :
          (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (iidPMF n D S * iidPMF n D S') *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k) =
          ∑ S : Fin n → Z, iidPMF n D S * empRademacher g S := by
        unfold empRademacher
        have hinner : ∀ σ : Fin n → Bool,
            (∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              (iidPMF n D S * iidPMF n D S') *
                ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k)) =
            ∑ S : Fin n → Z, iidPMF n D S *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k) := by
          intro σ
          refine Finset.sum_congr rfl fun S _ => ?_
          have h1 : ∀ S' : Fin n → Z, (iidPMF n D S * iidPMF n D S') *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k) =
              iidPMF n D S' * (iidPMF n D S *
                ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k)) := fun _ => by ring
          simp_rw [h1, ← Finset.sum_mul, iidPMF_sum_one n hD1, one_mul]
        simp_rw [hinner]
        let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun σ k => !(σ k)
            invFun := fun σ k => !(σ k)
            left_inv := fun σ => funext fun k => Bool.not_not (σ k)
            right_inv := fun σ => funext fun k => Bool.not_not (σ k) }
        have hflip_eq :
            (∑ σ : Fin n → Bool, ∑ S : Fin n → Z, iidPMF n D S *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k)) =
            ∑ τ : Fin n → Bool, ∑ S : Fin n → Z, iidPMF n D S *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (τ k) * g i (S k) :=
          Fintype.sum_equiv flip
            (fun σ : Fin n → Bool => ∑ S : Fin n → Z, iidPMF n D S *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (!(σ k)) * g i (S k))
            (fun τ : Fin n → Bool => ∑ S : Fin n → Z, iidPMF n D S *
              ⨆ i : ι, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (τ k) * g i (S k))
            (fun _ => rfl)
        rw [hflip_eq, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.mul_sum]; ring
      rw [hterm1, hterm2]; ring
    calc (∑ S : Fin n → Z, iidPMF n D S * Φ S)
        ≤ ∑ S : Fin n → Z, iidPMF n D S *
            ∑ S' : Fin n → Z, iidPMF n D S' * ⨆ i : ι, (empMean S' (g i) - empMean S (g i)) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hstep1 S) (iidPMF_nonneg hD0 S)
      _ = ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (iidPMF n D S * iidPMF n D S') * ⨆ i : ι, (empMean S' (g i) - empMean S (g i)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S' _ => by ring
      _ ≤ 2 * ∑ S : Fin n → Z, iidPMF n D S * empRademacher g S := hstep3
  -- Combine McDiarmid tails for Φ and empRademacher g with ε = √(log(2/δ) / (2n))
  set ε : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hV_eq : ∑ _k : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hV_pos : 0 < ∑ _k : Fin n, (1 / (n : ℝ)) ^ 2 := by rw [hV_eq]; positivity
  have hexp_δ : Real.exp (-(2 * ε ^ 2 / ∑ _k : Fin n, (1 / (n : ℝ)) ^ 2)) = δ / 2 := by
    rw [hV_eq]
    have hε2 : ε ^ 2 = Real.log (2 / δ) / (2 * (n : ℝ)) :=
      Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
    rw [hε2]
    have harg : -(2 * (Real.log (2 / δ) / (2 * (n : ℝ))) / (1 / (n : ℝ))) = -Real.log (2 / δ) := by
      field_simp [hn_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0)]
    field_simp [hδ0.ne']
  have htail1 := (mcdiarmid_tails hD0 hD1 hΦ_bd hV_pos hε_nn).1
  have htail2 := (mcdiarmid_tails hD0 hD1 hR_bd hV_pos hε_nn).2
  rw [hexp_δ] at htail1 htail2
  set μΦ := ∑ T : Fin n → Z, iidPMF n D T * Φ T
  set μR := ∑ T : Fin n → Z, iidPMF n D T * empRademacher g T
  have hbad_le :
      (∑ S : Fin n → Z,
        if ¬(∀ i : ι, popMean D (g i) ≤ empMean S (g i) + 2 * empRademacher g S + 3 * ε)
        then iidPMF n D S else 0) ≤
      (∑ S : Fin n → Z, if ε ≤ Φ S - μΦ then iidPMF n D S else 0) +
      (∑ S : Fin n → Z, if ε ≤ μR - empRademacher g S then iidPMF n D S else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hnn := iidPMF_nonneg hD0 S
    by_cases hall : ∀ i : ι, popMean D (g i) ≤ empMean S (g i) + 2 * empRademacher g S + 3 * ε
    · rw [ite_eq_right_iff.mpr fun h => absurd hall h]
      split_ifs <;> linarith
    · by_cases h1 : ε ≤ Φ S - μΦ
      · rw [ite_eq_left_iff.mpr fun h => absurd hall h, ite_eq_left_iff.mpr fun h => absurd h1 h]
        split_ifs <;> linarith
      · by_cases h2 : ε ≤ μR - empRademacher g S
        · rw [ite_eq_left_iff.mpr fun h => absurd hall h, ite_eq_right_iff.mpr fun h => absurd h h1,
            ite_eq_left_iff.mpr fun h => absurd h2 h, zero_add]
        · exfalso
          apply hall
          intro i
          have hgi : popMean D (g i) - empMean S (g i) ≤ Φ S := le_ciSup (hΦ_bdd S) i
          linarith
  have hcomp :
      (∑ S : Fin n → Z,
        if ∀ i : ι, popMean D (g i) ≤ empMean S (g i) + 2 * empRademacher g S + 3 * ε
        then iidPMF n D S else 0) +
      (∑ S : Fin n → Z,
        if ¬(∀ i : ι, popMean D (g i) ≤ empMean S (g i) + 2 * empRademacher g S + 3 * ε)
        then iidPMF n D S else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ S : Fin n → Z,
        (if ∀ i : ι, popMean D (g i) ≤ empMean S (g i) + 2 * empRademacher g S + 3 * ε
          then iidPMF n D S else 0) +
        (if ¬(∀ i : ι, popMean D (g i) ≤ empMean S (g i) + 2 * empRademacher g S + 3 * ε)
          then iidPMF n D S else 0) = iidPMF n D S := fun S => by split_ifs <;> ring
    simp_rw [h1]
    exact iidPMF_sum_one n hD1
  linarith

/-- **First-Principles Lemma A.4 (Talagrand's Contraction Lemma — Mohri et al. Lemma 5.7)**:
For any nonempty class `ι`, `ℓ`-Lipschitz functions `Φ_k` (`ℓ ≥ 0`), and bounded functions
`h : ι → Fin n → ℝ`,
`E_σ[sup_i (1/n) ∑_k σ_k Φ_k(h_i(k))] ≤ ℓ * E_σ[sup_i (1/n) ∑_k σ_k h_i(k)]`. -/
private lemma talagrand_contraction_sum
    {ι : Type*} [Nonempty ι] {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ (m : ℕ) (u : ι → ℝ) (h : ι → Fin m → ℝ) (Φ : Fin m → ℝ → ℝ),
      (∃ M : ℝ, ∀ i : ι, |u i| ≤ M) →
      (∃ B : ℝ, ∀ (i : ι) (k : Fin m), |h i k| ≤ B) →
      (∀ (k : Fin m) (a b : ℝ), |Φ k a - Φ k b| ≤ ℓ * |a - b|) →
      (∑ σ : Fin m → Bool, ⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ k) * Φ k (h i k))) ≤
      ∑ σ : Fin m → Bool, ⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ k) * (ℓ * h i k)) := by
  intro m
  induction m with
  | zero =>
      intro u _ _ _ _ _
      simp
  | succ m ih =>
      intro u h Φ ⟨M, hM⟩ ⟨B, hB⟩ hLip
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun σ => (σ 0, fun k : Fin m => σ k.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun σ => by funext k; refine Fin.cases ?_ ?_ k <;> simp
          right_inv := fun ⟨b, σ'⟩ => Prod.ext (by simp) (funext fun k => by simp) }
      -- Rewrite both sides via e, sum over b : Bool inside σ'
      have hrew_side : ∀ (ψ : Fin (m + 1) → ℝ → ℝ),
          (∑ σ : Fin (m + 1) → Bool, ⨆ i : ι, (u i + ∑ k : Fin (m + 1), radSign (σ k) * ψ k (h i k))) =
          ∑ σ' : Fin m → Bool,
            ((⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * ψ k.succ (h i k.succ) + ψ 0 (h i 0))) +
             (⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * ψ k.succ (h i k.succ) - ψ 0 (h i 0)))) := by
        intro ψ
        rw [Fintype.sum_equiv e _ (fun p : Bool × (Fin m → Bool) =>
          ⨆ i : ι, (u i + ∑ k : Fin (m + 1), radSign (e.symm p k) * ψ k (h i k)))
          (fun σ => by rw [e.symm_apply_apply])]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ' _ => ?_
        rw [Fintype.sum_bool]
        congr 1 <;> refine congrArg iSup (funext fun i => ?_) <;>
          (simp only [e, Equiv.coe_fn_symm_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            radSign, ↓reduceIte, Bool.false_eq_true]; ring)
      rw [hrew_side Φ]
      -- Step 1: peel coordinate 0 using Lipschitz contraction
      have hpeel : ∀ σ' : Fin m → Bool,
          (⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ) + Φ 0 (h i 0))) +
          (⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ) - Φ 0 (h i 0))) ≤
          (⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ) + ℓ * h i 0)) +
          (⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ) - ℓ * h i 0)) := by
        intro σ'
        let v : ι → ℝ := fun i => u i + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ)
        have hΦ_bdd : ∀ k : Fin (m + 1), ∃ C : ℝ, ∀ i : ι, |Φ k (h i k)| ≤ C := fun k => by
          refine ⟨|Φ k 0| + ℓ * B, fun i => ?_⟩
          have h1 := hLip k (h i k) 0
          rw [sub_zero] at h1
          have h2 : |Φ k (h i k)| - |Φ k 0| ≤ |Φ k (h i k) - Φ k 0| := abs_sub_abs_le_abs_sub _ _
          have h3 : ℓ * |h i k| ≤ ℓ * B := mul_le_mul_of_nonneg_left (hB i k) hℓ
          linarith
        have hv_bdd : ∃ V : ℝ, ∀ i : ι, |v i| ≤ V := by
          let C : Fin m → ℝ := fun k => |Φ k.succ 0| + ℓ * B
          refine ⟨M + ∑ k : Fin m, C k, fun i => ?_⟩
          have h1 : |∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ)| ≤ ∑ k : Fin m, C k := by
            calc |∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ)|
                ≤ ∑ k : Fin m, |radSign (σ' k) * Φ k.succ (h i k.succ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin m, C k := Finset.sum_le_sum fun k _ => by
                  have hrs : |radSign (σ' k)| = 1 := by cases σ' k <;> simp [radSign]
                  rw [abs_mul, hrs, one_mul]
                  have hl := hLip k.succ (h i k.succ) 0
                  rw [sub_zero] at hl
                  have hsub := abs_sub_abs_le_abs_sub (Φ k.succ (h i k.succ)) (Φ k.succ 0)
                  have hB' := mul_le_mul_of_nonneg_left (hB i k.succ) hℓ
                  linarith
          have htri := abs_add_le (u i) (∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ))
          linarith [hM i]
        obtain ⟨V, hV⟩ := hv_bdd
        have hbdd_pos : BddAbove (Set.range fun i : ι => v i + ℓ * h i 0) :=
          ⟨V + ℓ * B, by rintro _ ⟨i, rfl⟩; linarith [(abs_le.mp (hV i)).2, mul_le_mul_of_nonneg_left (abs_le.mp (hB i 0)).2 hℓ]⟩
        have hbdd_neg : BddAbove (Set.range fun i : ι => v i - ℓ * h i 0) :=
          ⟨V + ℓ * B, by rintro _ ⟨i, rfl⟩; linarith [(abs_le.mp (hV i)).2, mul_le_mul_of_nonneg_left (abs_le.mp (hB i 0)).1 hℓ]⟩
        set R := (⨆ i : ι, (v i + ℓ * h i 0)) + (⨆ i : ι, (v i - ℓ * h i 0))
        have hpair : ∀ i j : ι, (v i + Φ 0 (h i 0)) + (v j - Φ 0 (h j 0)) ≤ R := by
          intro i j
          have hLip_ij := hLip 0 (h i 0) (h j 0)
          rcases le_total (h j 0) (h i 0) with hji | hij
          · have habs : |h i 0 - h j 0| = h i 0 - h j 0 := abs_of_nonneg (sub_nonneg.mpr hji)
            rw [habs] at hLip_ij
            have hle : Φ 0 (h i 0) - Φ 0 (h j 0) ≤ ℓ * (h i 0 - h j 0) :=
              le_trans (le_abs_self _) hLip_ij
            have hi := le_ciSup hbdd_pos i
            have hj := le_ciSup hbdd_neg j
            linarith
          · have habs : |h i 0 - h j 0| = h j 0 - h i 0 := by
              rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hij)
            rw [habs] at hLip_ij
            have hle : Φ 0 (h i 0) - Φ 0 (h j 0) ≤ ℓ * (h j 0 - h i 0) :=
              le_trans (le_abs_self _) hLip_ij
            have hj := le_ciSup hbdd_pos j
            have hi := le_ciSup hbdd_neg i
            linarith
        have hsup1 : (⨆ i : ι, (v i + Φ 0 (h i 0))) ≤ R - (⨆ j : ι, (v j - Φ 0 (h j 0))) := by
          refine ciSup_le fun i => ?_
          have hsup2 : (⨆ j : ι, (v j - Φ 0 (h j 0))) ≤ R - (v i + Φ 0 (h i 0)) :=
            ciSup_le fun j => by linarith [hpair i j]
          linarith
        linarith
      -- Step 2: apply IH to u + ℓ h_0 and u - ℓ h_0
      have hstep1 := Finset.sum_le_sum fun σ' (_ : σ' ∈ Finset.univ) => hpeel σ'
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hstep1
      have hu_pos_bdd : ∃ M', ∀ i : ι, |u i + ℓ * h i 0| ≤ M' :=
        ⟨M + ℓ * B, fun i => le_trans (abs_add_le _ _)
          (by rw [abs_mul, abs_of_nonneg hℓ]; linarith [hM i, mul_le_mul_of_nonneg_left (hB i 0) hℓ])⟩
      have hu_neg_bdd : ∃ M', ∀ i : ι, |u i - ℓ * h i 0| ≤ M' :=
        ⟨M + ℓ * B, fun i => by
          have h1 : |u i - ℓ * h i 0| = |u i + -(ℓ * h i 0)| := by ring_nf
          rw [h1]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_neg, abs_mul, abs_of_nonneg hℓ]
          linarith [hM i, mul_le_mul_of_nonneg_left (hB i 0) hℓ]⟩
      have hih_pos := ih (fun i => u i + ℓ * h i 0) (fun i k => h i k.succ) (fun k => Φ k.succ)
        hu_pos_bdd ⟨B, fun i k => hB i k.succ⟩ (fun k => hLip k.succ)
      have hih_neg := ih (fun i => u i - ℓ * h i 0) (fun i k => h i k.succ) (fun k => Φ k.succ)
        hu_neg_bdd ⟨B, fun i k => hB i k.succ⟩ (fun k => hLip k.succ)
      have hadd_comm_pos :
          (∑ σ' : Fin m → Bool, ⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ) + ℓ * h i 0)) =
          ∑ σ' : Fin m → Bool, ⨆ i : ι, ((u i + ℓ * h i 0) + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ)) :=
        Finset.sum_congr rfl fun σ' _ => congrArg iSup (funext fun i => by ring)
      have hadd_comm_neg :
          (∑ σ' : Fin m → Bool, ⨆ i : ι, (u i + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ) - ℓ * h i 0)) =
          ∑ σ' : Fin m → Bool, ⨆ i : ι, ((u i - ℓ * h i 0) + ∑ k : Fin m, radSign (σ' k) * Φ k.succ (h i k.succ)) :=
        Finset.sum_congr rfl fun σ' _ => congrArg iSup (funext fun i => by ring)
      rw [hadd_comm_pos, hadd_comm_neg] at hstep1
      have hcomb := le_trans hstep1 (add_le_add hih_pos hih_neg)
      rw [hrew_side (fun _ x => ℓ * x), Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine le_trans hcomb (le_of_eq ?_)
      congr 1 <;> refine Finset.sum_congr rfl fun σ' _ => congrArg iSup (funext fun i => by ring)

/-- Exact finite-average Jensen inequality for `Real.sqrt`. -/
private lemma avg_sqrt_le_sqrt_avg {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ((1 / (Fintype.card α : ℝ)) * ∑ a : α, Real.sqrt (f a)) ≤
      Real.sqrt ((1 / (Fintype.card α : ℝ)) * ∑ a : α, f a) := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α => (1 : ℝ)) (fun a => Real.sqrt (f a))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq_eq : ∑ a : α, Real.sqrt (f a) ^ 2 = ∑ a : α, f a :=
    Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hf a)
  rw [hsq_eq] at hcs
  have hlhs_nn : 0 ≤ (1 / (Fintype.card α : ℝ)) * ∑ a : α, Real.sqrt (f a) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _)
  have hsum_nn : 0 ≤ (1 / (Fintype.card α : ℝ)) * ∑ a : α, f a :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hf a)
  have hsq : ((1 / (Fintype.card α : ℝ)) * ∑ a : α, Real.sqrt (f a)) ^ 2 ≤
      (Real.sqrt ((1 / (Fintype.card α : ℝ)) * ∑ a : α, f a)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nn]
    calc (1 / (Fintype.card α : ℝ)) ^ 2 * (∑ a : α, Real.sqrt (f a)) ^ 2
        ≤ (1 / (Fintype.card α : ℝ)) ^ 2 * ((Fintype.card α : ℝ) * ∑ a : α, f a) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (1 / (Fintype.card α : ℝ)) * ∑ a : α, f a := by field_simp [hcard.ne']
  nlinarith [Real.sqrt_nonneg ((1 / (Fintype.card α : ℝ)) * ∑ a : α, f a)]

/-- Rademacher orthogonality `∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j) = if i = j then 2^n else 0`. -/
private lemma rademacher_orthogonality {n : ℕ} (i j : Fin n) :
    (∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j)) = if i = j then (2 ^ n : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ σ : Fin n → Bool, radSign (σ i) * radSign (σ i) = 1 := fun σ => by
      cases σ i <;> simp [radSign]
    simp_rw [hsq]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hij, ↓reduceIte]
    let flipi : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun σ => Function.update σ i (!(σ i))
        invFun := fun σ => Function.update σ i (!(σ i))
        left_inv := fun σ => by
          funext k; by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        right_inv := fun σ => by
          funext k; by_cases hk : k = i
          · subst hk; simp
          · simp [hk] }
    have hneg :
        (∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j)) =
        -(∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j)) := by
      conv_lhs => rw [Fintype.sum_equiv flipi
        (fun σ : Fin n → Bool => radSign (σ i) * radSign (σ j))
        (fun σ : Fin n → Bool => radSign (flipi σ i) * radSign (flipi σ j))
        (fun σ => by
          have hfi : flipi (flipi σ) = σ := flipi.left_inv σ
          rw [hfi])]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hj : flipi σ j = σ j := Function.update_of_ne (Ne.symm hij) _ _
      have hi : flipi σ i = !(σ i) := Function.update_self i _ _
      rw [hi, hj]
      cases σ i <;> cases σ j <;> simp [radSign]
    linarith

/-- **First-Principles Kernel-Ball Empirical Rademacher Complexity Bound (Eqs. B6–B9)**:
For any feature vectors `φ : Fin n → Fin d → ℝ` and radius `B ≥ 0`,
`E_σ [sup_{‖v‖₂ ≤ B} (1 / n) ∑_k σ_k ⟨v, φ_k⟩] ≤ (B / n) * √(∑_k ⟨φ_k, φ_k⟩)`. -/
private lemma kernel_ball_rademacher_bound {n d : ℕ} (hn : 1 ≤ n)
    (φ : Fin n → Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
      ⨆ v : { v : Fin d → ℝ // ∑ a : Fin d, (v a) ^ 2 ≤ B ^ 2 },
        (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ k)) ≤
      (B / (n : ℝ)) * Real.sqrt (∑ k : Fin n, φ k ⬝ᵥ φ k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hne : Nonempty { v : Fin d → ℝ // ∑ a : Fin d, (v a) ^ 2 ≤ B ^ 2 } :=
    ⟨⟨0, by simp [sq_nonneg B]⟩⟩
  -- Pointwise Cauchy-Schwarz bound for each sign vector σ
  have hcs_σ : ∀ σ : Fin n → Bool,
      (⨆ v : { v : Fin d → ℝ // ∑ a : Fin d, (v a) ^ 2 ≤ B ^ 2 },
        (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ k)) ≤
      (B / (n : ℝ)) * Real.sqrt (∑ a : Fin d, (∑ k : Fin n, radSign (σ k) * φ k a) ^ 2) := by
    intro σ
    refine ciSup_le fun ⟨v, hv⟩ => ?_
    set w : Fin d → ℝ := fun a => ∑ k : Fin n, radSign (σ k) * φ k a
    have hdot : ∑ k : Fin n, radSign (σ k) * (v ⬝ᵥ φ k) = v ⬝ᵥ w := by
      simp only [dotProduct, w, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hdot]
    have h1 := abs_dotProduct_le_sqrt_mul v w
    have hv_rt : Real.sqrt (∑ a : Fin d, (v a) ^ 2) ≤ B := by
      calc Real.sqrt (∑ a : Fin d, (v a) ^ 2) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hv
        _ = B := Real.sqrt_sq hB
    have h2 : v ⬝ᵥ w ≤ B * Real.sqrt (∑ a : Fin d, (w a) ^ 2) :=
      le_trans (le_abs_self _) (le_trans h1
        (mul_le_mul_of_nonneg_right hv_rt (Real.sqrt_nonneg _)))
    calc (1 / (n : ℝ)) * (v ⬝ᵥ w)
        ≤ (1 / (n : ℝ)) * (B * Real.sqrt (∑ a : Fin d, (w a) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (B / (n : ℝ)) * Real.sqrt (∑ a : Fin d, (w a) ^ 2) := by ring
  -- Jensen on √· + Rademacher orthogonality
  have hcard_eq : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hjensen := avg_sqrt_le_sqrt_avg (α := Fin n → Bool)
    (by rw [Fintype.card_pi]; positivity)
    (f := fun σ : Fin n → Bool => ∑ a : Fin d, (∑ k : Fin n, radSign (σ k) * φ k a) ^ 2)
    (fun σ => Finset.sum_nonneg fun a _ => sq_nonneg _)
  rw [hcard_eq] at hjensen
  have hortho :
      (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ∑ a : Fin d, (∑ k : Fin n, radSign (σ k) * φ k a) ^ 2 =
      ∑ k : Fin n, φ k ⬝ᵥ φ k := by
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin d,
        (∑ σ : Fin n → Bool, (∑ k : Fin n, radSign (σ k) * φ k a) ^ 2) =
        (2 ^ n : ℝ) * ∑ k : Fin n, (φ k a) ^ 2 := by
      intro a
      have hsq : ∀ σ : Fin n → Bool,
          (∑ k : Fin n, radSign (σ k) * φ k a) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (radSign (σ i) * radSign (σ j)) * (φ i a * φ j a) := by
        intro σ
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have h2 : ∀ i : Fin n,
          (∑ σ : Fin n → Bool, ∑ j : Fin n, (radSign (σ i) * radSign (σ j)) * (φ i a * φ j a)) =
          (2 ^ n : ℝ) * (φ i a) ^ 2 := by
        intro i
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, rademacher_orthogonality]
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h2, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← mul_assoc, one_div_mul_cancel h2, one_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by simp [dotProduct, sq]
  rw [hortho] at hjensen
  calc (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ v : { v : Fin d → ℝ // ∑ a : Fin d, (v a) ^ 2 ≤ B ^ 2 },
          (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ k)
      ≤ (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
          (B / (n : ℝ)) * Real.sqrt (∑ a : Fin d, (∑ k : Fin n, radSign (σ k) * φ k a) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hcs_σ σ) (by positivity)
    _ = (B / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
          Real.sqrt (∑ a : Fin d, (∑ k : Fin n, radSign (σ k) * φ k a) ^ 2)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (B / (n : ℝ)) * Real.sqrt (∑ k : Fin n, φ k ⬝ᵥ φ k) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)

/-- **Theorem 3 (First-Principles McDiarmid, Hoeffding, Uniform Rademacher Generalization,
Talagrand Contraction & Kernel-Ball Rademacher Complexity — Lemmas A.1, A.3, A.4, Eqs. B6–B9)**:
Completely self-contained on finite probability spaces with zero external hypotheses:
(i) **McDiarmid's bounded-differences inequality** (both upper and lower tails);
(ii) **General scalar Hoeffding inequality (Lemma A.1)**;
(iii) **Uniform Rademacher generalization bound (Lemma A.3 / Mohri et al. Thm. 3.3)** for any
      nonempty (possibly infinite) `[0, 1]`-valued function family `g : ι → Z → ℝ`;
(iv) **Talagrand's contraction lemma (Lemma A.4 / Mohri et al. Lemma 5.7)**;
(v) **Kernel-ball empirical Rademacher complexity bound (Eqs. B6–B9)**:
    `R̂_S(F_B) ≤ (B / n) * √(∑_k ⟨φ_k, φ_k⟩)` (and `≤ B / √n` when `∀ k, ⟨φ_k, φ_k⟩ ≤ 1`). -/
theorem mcdiarmid_hoeffding_and_rademacher_generalization :
    -- (i) McDiarmid's inequality
    (∀ {Z : Type*} [Fintype Z] {n : ℕ} {D : Z → ℝ},
      (∀ z, 0 ≤ D z) → (∑ z : Z, D z = 1) →
      ∀ {f : (Fin n → Z) → ℝ} {c : Fin n → ℝ},
      (∀ S i z', |f (Function.update S i z') - f S| ≤ c i) →
      0 < ∑ i : Fin n, (c i) ^ 2 →
      ∀ {ε : ℝ}, 0 ≤ ε →
      (∑ S : Fin n → Z,
        if ε ≤ f S - ∑ T : Fin n → Z, iidPMF n D T * f T then iidPMF n D S else 0) ≤
        Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2)) ∧
      (∑ S : Fin n → Z,
        if ε ≤ (∑ T : Fin n → Z, iidPMF n D T * f T) - f S then iidPMF n D S else 0) ≤
        Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2))) ∧
    -- (ii) General scalar Hoeffding (Lemma A.1)
    (∀ {Z : Type*} [Fintype Z] {n : ℕ} {D : Z → ℝ},
      (∀ z, 0 ≤ D z) → (∑ z : Z, D z = 1) →
      ∀ {X : Fin n → Z → ℝ} {a b : Fin n → ℝ},
      (∀ i z, a i ≤ X i z ∧ X i z ≤ b i) →
      0 < ∑ i : Fin n, (b i - a i) ^ 2 →
      ∀ {ε : ℝ}, 0 ≤ ε →
      (∑ S : Fin n → Z,
        if ε ≤ (∑ i : Fin n, X i (S i)) - ∑ i : Fin n, popMean D (X i)
        then iidPMF n D S else 0) ≤
        Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2)) ∧
      (∑ S : Fin n → Z,
        if ε ≤ (∑ i : Fin n, popMean D (X i)) - ∑ i : Fin n, X i (S i)
        then iidPMF n D S else 0) ≤
        Real.exp (-(2 * ε ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2))) ∧
    -- (iii) Uniform Rademacher generalization (Lemma A.3)
    (∀ {Z : Type*} [Fintype Z] {ι : Type*} [Nonempty ι] {n : ℕ}, 1 ≤ n →
      ∀ {D : Z → ℝ}, (∀ z, 0 ≤ D z) → (∑ z : Z, D z = 1) →
      ∀ {g : ι → Z → ℝ}, (∀ i z, 0 ≤ g i z ∧ g i z ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      1 - δ ≤ ∑ S : Fin n → Z,
        if ∀ i : ι, popMean D (g i) ≤
            empMean S (g i) + 2 * empRademacher g S + 3 * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))
        then iidPMF n D S else 0) ∧
    -- (iv) Talagrand contraction (Lemma A.4)
    (∀ {ι : Type*} [Nonempty ι] {n : ℕ} {ℓ : ℝ}, 0 ≤ ℓ →
      ∀ {h : ι → Fin n → ℝ} {Φ : Fin n → ℝ → ℝ},
      (∃ B : ℝ, ∀ i k, |h i k| ≤ B) →
      (∀ k a b, |Φ k a - Φ k b| ≤ ℓ * |a - b|) →
      ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ i : ι, ∑ k : Fin n, radSign (σ k) * Φ k (h i k)) ≤
      ℓ * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ i : ι, ∑ k : Fin n, radSign (σ k) * h i k)) ∧
    -- (v) Kernel-ball Rademacher complexity bound (Eqs. B6–B9)
    (∀ {n d : ℕ}, 1 ≤ n → ∀ (φ : Fin n → Fin d → ℝ) {B : ℝ}, 0 ≤ B →
      ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ v : { v : Fin d → ℝ // ∑ a : Fin d, (v a) ^ 2 ≤ B ^ 2 },
          (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ k)) ≤
        (B / (n : ℝ)) * Real.sqrt (∑ k : Fin n, φ k ⬝ᵥ φ k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z _ n D hD0 hD1 f c hbd hV ε hε
    exact mcdiarmid_tails hD0 hD1 hbd hV hε
  · intro Z _ n D hD0 hD1 X a b hX hV ε hε
    exact hoeffding_sum_bounded hD0 hD1 hX hV hε
  · intro Z _ ι _ n hn D hD0 hD1 g hg δ hδ0 hδ1
    exact rademacher_generalization_lemmaA3 hn hD0 hD1 hg hδ0 hδ1
  · intro ι _ n ℓ hℓ h Φ hB hLip
    have hsum := talagrand_contraction_sum hℓ n (fun _ => 0) h Φ ⟨0, fun _ => by simp⟩ hB hLip
    simp only [zero_add] at hsum
    have hfactor :
        (∑ σ : Fin n → Bool, ⨆ i : ι, ∑ k : Fin n, radSign (σ k) * (ℓ * h i k)) =
        ℓ * ∑ σ : Fin n → Bool, ⨆ i : ι, ∑ k : Fin n, radSign (σ k) * h i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hrew : (fun i : ι => ∑ k : Fin n, radSign (σ k) * (ℓ * h i k)) =
          fun i : ι => ℓ * ∑ k : Fin n, radSign (σ k) * h i k := funext fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      exact (Real.mul_iSup_of_nonneg hℓ _).symm
    rw [hfactor] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 ^ n : ℝ))
    linarith
  · intro n d hn φ B hB
    exact kernel_ball_rademacher_bound hn φ hB

/-! ## Section 4: Appendix B Quadratic Perturbation (Eqs. B19–B22), Lemma C.1 & Confirmed Erratum `e003` -/

/-- Exact worst-case RKHS quadratic form identity (Appendix B Eq. B19):
`(K̄ + λ I)⁻¹ K̄ (K̄ + λ I)⁻¹ = (D / (D λ + n)²) J`. -/
private lemma worst_rkhs_matrix_eq (n : ℕ) {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    worstRegInv n D lam * ((1 / D) • onesMat n) * worstRegInv n D lam =
      (D / (D * lam + (n : ℝ)) ^ 2) • onesMat n := by
  have hden : 0 < D * lam + (n : ℝ) := by positivity
  have hJ2 : onesMat n * onesMat n = (n : ℝ) • onesMat n := by
    ext i j; simp [onesMat, Matrix.mul_apply, nsmul_eq_mul]
  have h1 : ((1 / D) • onesMat n) * worstRegInv n D lam =
      (1 / (D * lam + (n : ℝ))) • onesMat n := by
    unfold worstRegInv
    rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, hJ2, smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1
    field_simp [hD.ne', hlam.ne', hden.ne']
    ring
  rw [Matrix.mul_assoc, h1]
  unfold worstRegInv
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, hJ2, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  field_simp [hD.ne', hlam.ne', hden.ne']
  ring

/-- Appendix B Eq. (B19) exact RKHS norm formula for `K̄`. -/
private lemma worst_rkhs_quad_eq {n : ℕ} {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    (y : Fin n → ℝ) :
    y ⬝ᵥ ((worstRegInv n D lam * ((1 / D) • onesMat n) * worstRegInv n D lam) *ᵥ y) =
      (D / (D * lam + (n : ℝ)) ^ 2) * (∑ i : Fin n, y i) ^ 2 := by
  rw [worst_rkhs_matrix_eq n hD hlam, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp [dotProduct, Matrix.mulVec, onesMat, ← Finset.sum_mul, sq]

/-- Appendix B Eqs. (B20)–(B22): exact quadratic-form perturbation bound for ANY symmetric `Kh`
with `(Kh + λ I).PosDef` and `∀ j, |y j| ≤ 1`. -/
private lemma appendixB_rkhs_quad_diff_bound
    {n : ℕ} (hn : 1 ≤ n) {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {Kh : Matrix (Fin n) (Fin n) ℝ}
    (hpd : (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
    (y : Fin n → ℝ) (hy : ∀ j : Fin n, |y j| ≤ 1) :
    |y ⬝ᵥ (((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Kh *
        (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) -
      y ⬝ᵥ ((worstRegInv n D lam * ((1 / D) • onesMat n) * worstRegInv n D lam) *ᵥ y)| ≤
      (n : ℝ) * (1 + lam * symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
        worstRegInv n D lam)) *
        symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D lam) := by
  set A_inv := (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
  set B_inv := worstRegInv n D lam
  set M := A_inv - B_inv
  have hAi_herm : A_inv.IsHermitian := hpd.inv.isHermitian
  have hBi_herm : B_inv.IsHermitian := worstRegInv_isHermitian n D lam
  have hM_herm : M.IsHermitian := hAi_herm.sub hBi_herm
  have hA_id : A_inv * Kh * A_inv = A_inv - lam • (A_inv * A_inv) := by
    have hinv : (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * A_inv = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit)
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hinv
    have hKA : Kh * A_inv = 1 - lam • A_inv := eq_sub_of_add_eq hinv
    rw [Matrix.mul_assoc, hKA, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hB_id : B_inv * ((1 / D) • onesMat n) * B_inv = B_inv - lam • (B_inv * B_inv) := by
    have hinv : worstRegMat n D lam * B_inv = 1 :=
      sherman_morrison_worst_hypothesis_and_balanced_labels.1 n D lam hD hlam
    unfold worstRegMat at hinv
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.smul_mul] at hinv
    have hKB : ((1 / D) • onesMat n) * B_inv = 1 - lam • B_inv := eq_sub_of_add_eq hinv
    rw [Matrix.mul_assoc, hKB, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hmat_diff :
      A_inv * Kh * A_inv - B_inv * ((1 / D) • onesMat n) * B_inv =
      M - lam • (M * M + M * B_inv + B_inv * M) := by
    rw [hA_id, hB_id]
    have hA_eq : A_inv = M + B_inv := by simp [M]
    conv_lhs => rw [hA_eq]
    have hsq : (M + B_inv) * (M + B_inv) = M * M + M * B_inv + B_inv * M + B_inv * B_inv := by
      noncomm_ring
    rw [hsq]
    simp only [smul_add]
    abel
  -- Symmetry: y ⬝ᵥ (M * B_inv *ᵥ y) = y ⬝ᵥ (B_inv * M *ᵥ y) = (B_inv *ᵥ y) ⬝ᵥ (M *ᵥ y)
  have hsym_dot : ∀ (P Q : Matrix (Fin n) (Fin n) ℝ), P.IsHermitian →
      y ⬝ᵥ ((P * Q) *ᵥ y) = (P *ᵥ y) ⬝ᵥ (Q *ᵥ y) := by
    intro P Q hP
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hPT : y ᵥ* P = P *ᵥ y := by
      ext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : P j i = P i j := by
        have h := congrFun (congrFun hP.eq i) j
        simpa [Matrix.conjTranspose_apply] using h
      rw [hij, mul_comm]
    rw [hPT]
  have hqf_eq :
      y ⬝ᵥ ((A_inv * Kh * A_inv) *ᵥ y) - y ⬝ᵥ ((B_inv * ((1 / D) • onesMat n) * B_inv) *ᵥ y) =
      ((1 - (2 * lam) • B_inv) *ᵥ y) ⬝ᵥ (M *ᵥ y) - lam * ((M *ᵥ y) ⬝ᵥ (M *ᵥ y)) := by
    have hsub_qf :
        y ⬝ᵥ ((A_inv * Kh * A_inv) *ᵥ y) - y ⬝ᵥ ((B_inv * ((1 / D) • onesMat n) * B_inv) *ᵥ y) =
        y ⬝ᵥ ((A_inv * Kh * A_inv - B_inv * ((1 / D) • onesMat n) * B_inv) *ᵥ y) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub_qf, hmat_diff, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_add,
      smul_eq_mul, hsym_dot M M hM_herm, hsym_dot M B_inv hM_herm, hsym_dot B_inv M hBi_herm,
      dotProduct_comm (M *ᵥ y) (B_inv *ᵥ y)]
    conv_rhs =>
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_dotProduct, smul_dotProduct,
        smul_eq_mul]
    ring
  rw [hqf_eq]
  set P := (1 : Matrix (Fin n) (Fin n) ℝ) - (2 * lam) • B_inv
  have hP_herm : P.IsHermitian :=
    Matrix.isHermitian_one.sub (hBi_herm.smul (IsSelfAdjoint.all (2 * lam)))
  have hP_norm : symSpectralNorm P ≤ 1 := one_sub_two_lam_worstRegInv_spectralNorm_le hn hD hlam
  have hy_norm : ∑ j : Fin n, (y j) ^ 2 ≤ (n : ℝ) := by
    calc ∑ j : Fin n, (y j) ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; nlinarith [hy j, abs_nonneg (y j)]
      _ = (n : ℝ) := by simp
  have hPy_norm : ∑ i : Fin n, (P *ᵥ y) i ^ 2 ≤ (n : ℝ) := by
    have h1 := mulVec_normSq_le_symSpectralNorm hn hP_herm y
    have hP2 : symSpectralNorm P ^ 2 ≤ 1 := by
      nlinarith [symSpectralNorm_nonneg P]
    calc ∑ i : Fin n, (P *ᵥ y) i ^ 2
        ≤ symSpectralNorm P ^ 2 * ∑ j : Fin n, (y j) ^ 2 := h1
      _ ≤ 1 * (n : ℝ) := mul_le_mul hP2 hy_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = (n : ℝ) := one_mul _
  have hMy_norm : ∑ i : Fin n, (M *ᵥ y) i ^ 2 ≤ symSpectralNorm M ^ 2 * (n : ℝ) :=
    le_trans (mulVec_normSq_le_symSpectralNorm hn hM_herm y)
      (mul_le_mul_of_nonneg_left hy_norm (sq_nonneg _))
  have hterm1 : |(P *ᵥ y) ⬝ᵥ (M *ᵥ y)| ≤ (n : ℝ) * symSpectralNorm M := by
    have hcs := abs_dotProduct_le_sqrt_mul (P *ᵥ y) (M *ᵥ y)
    have h1 : Real.sqrt (∑ i : Fin n, (P *ᵥ y) i ^ 2) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hPy_norm
    have h2 : Real.sqrt (∑ i : Fin n, (M *ᵥ y) i ^ 2) ≤ symSpectralNorm M * Real.sqrt (n : ℝ) := by
      calc Real.sqrt (∑ i : Fin n, (M *ᵥ y) i ^ 2)
          ≤ Real.sqrt (symSpectralNorm M ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt hMy_norm
        _ = symSpectralNorm M * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (symSpectralNorm_nonneg M)]
    calc |(P *ᵥ y) ⬝ᵥ (M *ᵥ y)|
        ≤ Real.sqrt (∑ i : Fin n, (P *ᵥ y) i ^ 2) * Real.sqrt (∑ i : Fin n, (M *ᵥ y) i ^ 2) := hcs
      _ ≤ Real.sqrt (n : ℝ) * (symSpectralNorm M * Real.sqrt (n : ℝ)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * symSpectralNorm M := by ring
      _ = (n : ℝ) * symSpectralNorm M := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hterm2 : |lam * ((M *ᵥ y) ⬝ᵥ (M *ᵥ y))| ≤ lam * (symSpectralNorm M ^ 2 * (n : ℝ)) := by
    have hdot_eq : (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = ∑ i : Fin n, (M *ᵥ y) i ^ 2 := by
      simp [dotProduct, sq]
    rw [hdot_eq, abs_mul, abs_of_pos hlam,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hMy_norm hlam.le
  have htri := abs_sub ((P *ᵥ y) ⬝ᵥ (M *ᵥ y)) (lam * ((M *ᵥ y) ⬝ᵥ (M *ᵥ y)))
  have hrew : (n : ℝ) * symSpectralNorm M + lam * (symSpectralNorm M ^ 2 * (n : ℝ)) =
      (n : ℝ) * (1 + lam * symSpectralNorm M) * symSpectralNorm M := by ring
  linarith

/-- **Theorem 4 (Lemma C.1, Appendix B Eqs. B17–B22 Quadratic Perturbation, & Confirmed Erratum `e003` Witness on Eq. B23)**:
(i) **Lemma C.1**: For symmetric invertible `A, B` with `‖A⁻¹‖₂ * ‖A - B‖₂ < 1`,
    `‖A⁻¹ - B⁻¹‖₂ ≤ ‖A⁻¹‖₂² * ‖A - B‖₂ / (1 - ‖A⁻¹‖₂ * ‖A - B‖₂)`;
(ii) **Appendix B Eq. (B17)**: For any symmetric `Kh` with `(Kh + λ I).PosDef` and `|y j| ≤ 1`,
     the empirical deviation is `≤ λ * ‖(Kh + λ I)⁻¹ - (K̄ + λ I)⁻¹‖₂`;
(iii) **Appendix B Eq. (B19) & Eq. (B22)**: Exact worst-case RKHS quadratic form
      `Yᵀ (K̄ + λ I)⁻¹ K̄ (K̄ + λ I)⁻¹ Y = (D / (D λ + n)²) (∑ y_i)²` and exact perturbation bound
      `|Yᵀ (Kh + λ I)⁻¹ Kh (Kh + λ I)⁻¹ Y - Yᵀ (K̄ + λ I)⁻¹ K̄ (K̄ + λ I)⁻¹ Y| ≤ n (1 + λ ‖M‖₂) ‖M‖₂`;
(iv) **Confirmed Erratum `e003` (Appendix B Eq. B23 Ceiling Omission)**:
     At `n = 1, D = 16, λ = 1, Kh = K̄ = (1 / 16) J₁, Y = [1]`, we have `M = 0`,
     `Yᵀ (Kh + λ I)⁻¹ Kh (Kh + λ I)⁻¹ Y = 16 / 289`, so Eq. (B23)'s LHS
     `(8 / √1) * ⌈√(16 / 289)⌉ = 8`, strictly exceeding Eq. (B23)'s RHS
     `8 √((1 + λ ‖M‖₂) ‖M‖₂) + 8 √(D n) / (D λ + n) = 32 / 17 < 8`, refuting Eq. (B23) as printed. -/
theorem appendixB_quadratic_bound_and_erratum_e003 :
    (∀ {n : ℕ}, 1 ≤ n →
      ∀ {A B A_inv B_inv : Matrix (Fin n) (Fin n) ℝ},
      A.IsHermitian → B.IsHermitian → A_inv.IsHermitian → B_inv.IsHermitian →
      A_inv * A = 1 → B * B_inv = 1 →
      symSpectralNorm A_inv * symSpectralNorm (A - B) < 1 →
      symSpectralNorm (A_inv - B_inv) ≤
        (symSpectralNorm A_inv ^ 2 * symSpectralNorm (A - B)) /
          (1 - symSpectralNorm A_inv * symSpectralNorm (A - B))) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {D lam : ℝ}, 0 < D → 0 < lam →
      ∀ {Kh : Matrix (Fin n) (Fin n) ℝ},
      (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef →
      ∀ (y : Fin n → ℝ), (∀ j, |y j| ≤ 1) →
      (1 / (n : ℝ)) * ∑ k : Fin n,
        |clipUnit (((Kh * (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) k) -
          worstHypothesis D lam y| ≤
        lam * symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
          worstRegInv n D lam)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {D lam : ℝ}, 0 < D → 0 < lam →
      ∀ {Kh : Matrix (Fin n) (Fin n) ℝ},
      (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef →
      ∀ (y : Fin n → ℝ), (∀ j, |y j| ≤ 1) →
      y ⬝ᵥ ((worstRegInv n D lam * ((1 / D) • onesMat n) * worstRegInv n D lam) *ᵥ y) =
        (D / (D * lam + (n : ℝ)) ^ 2) * (∑ i : Fin n, y i) ^ 2 ∧
      |y ⬝ᵥ (((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Kh *
          (Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ y) -
        y ⬝ᵥ ((worstRegInv n D lam * ((1 / D) • onesMat n) * worstRegInv n D lam) *ᵥ y)| ≤
        (n : ℝ) * (1 + lam * symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
          worstRegInv n D lam)) *
          symSpectralNorm ((Kh + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
            worstRegInv n D lam)) ∧
    -- (iv) Concrete counterexample witnessing Erratum e003 (Eq. B23 ceiling omission)
    (let Kh : Matrix (Fin 1) (Fin 1) ℝ := (1 / 16 : ℝ) • onesMat 1
     let y : Fin 1 → ℝ := fun _ => 1
     let qf : ℝ := y ⬝ᵥ (((Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * Kh *
       (Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) *ᵥ y)
     let Mnorm : ℝ := symSpectralNorm
       ((Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ - worstRegInv 1 16 1)
     Mnorm = 0 ∧
     qf = 16 / 289 ∧
     (8 / Real.sqrt 1) * (⌈Real.sqrt qf⌉₊ : ℝ) = 8 ∧
     8 * Real.sqrt ((1 + 1 * Mnorm) * Mnorm) + 8 * Real.sqrt (16 * 1) / (16 * 1 + 1) = 32 / 17 ∧
     8 * Real.sqrt ((1 + 1 * Mnorm) * Mnorm) + 8 * Real.sqrt (16 * 1) / (16 * 1 + 1) <
       (8 / Real.sqrt 1) * (⌈Real.sqrt qf⌉₊ : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn A B A_inv B_inv hA hB hAi hBi hAiA hBBi hlt
    exact lemmaC1_resolvent_spectral_bound hn hA hB hAi hBi hAiA hBBi hlt
  · intro n hn D lam hD hlam Kh hpd y hy
    exact emp_diff_le_lam_mul_resolvent hn hD hlam hpd y hy
  · intro n hn D lam hD hlam Kh hpd y hy
    exact ⟨worst_rkhs_quad_eq hD hlam y, appendixB_rkhs_quad_diff_bound hn hD hlam hpd y hy⟩
  -- Counterexample e003 at n = 1, D = 16, lam = 1, Kh = (1/16) J_1, y = [1]
  dsimp only
  set Kh : Matrix (Fin 1) (Fin 1) ℝ := (1 / 16 : ℝ) • onesMat 1
  set y : Fin 1 → ℝ := fun _ => 1
  have hKh_reg : Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = worstRegMat 1 16 1 := rfl
  have hmul : worstRegMat 1 16 1 * worstRegInv 1 16 1 = 1 :=
    sherman_morrison_worst_hypothesis_and_balanced_labels.1 1 16 1 (by norm_num) (by norm_num)
  have hinv_eq : (Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = worstRegInv 1 16 1 := by
    rw [hKh_reg]
    have hunit : IsUnit (worstRegMat 1 16 1).det := by
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    have hleft := Matrix.nonsing_inv_mul (worstRegMat 1 16 1) hunit
    calc (worstRegMat 1 16 1)⁻¹
        = (worstRegMat 1 16 1)⁻¹ * (worstRegMat 1 16 1 * worstRegInv 1 16 1) := by
            rw [hmul, Matrix.mul_one]
      _ = ((worstRegMat 1 16 1)⁻¹ * worstRegMat 1 16 1) * worstRegInv 1 16 1 := by
            rw [Matrix.mul_assoc]
      _ = worstRegInv 1 16 1 := by rw [hleft, Matrix.one_mul]
  have hM0 : symSpectralNorm
      ((Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ - worstRegInv 1 16 1) = 0 := by
    rw [hinv_eq, sub_self]
    apply le_antisymm
    · refine symSpectralNorm_le_of_mulVec (by omega) Matrix.isHermitian_zero le_rfl fun v => by simp
    · exact symSpectralNorm_nonneg 0
  have hqf : y ⬝ᵥ (((Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * Kh *
      (Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) *ᵥ y) = 16 / 289 := by
    rw [hinv_eq]
    have h := worst_rkhs_quad_eq (n := 1) (D := 16) (lam := 1) (by norm_num) (by norm_num) y
    simpa [Kh, y] using h.trans (by norm_num)
  have hsqrt_qf : Real.sqrt (16 / 289 : ℝ) = 4 / 17 := by
    have h1 : (16 / 289 : ℝ) = (4 / 17 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hceil : ⌈Real.sqrt (16 / 289 : ℝ)⌉₊ = 1 := by
    rw [hsqrt_qf]
    exact Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0) |>.mpr (by norm_num)
  have hsqrt16 : Real.sqrt (16 * 1 : ℝ) = 4 := by
    have h1 : (16 * 1 : ℝ) = 4 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  refine ⟨hM0, hqf, ?_, ?_, ?_⟩
  · rw [hqf, hceil]; norm_num
  · rw [hM0, hsqrt16]; norm_num
  · rw [hM0, hqf, hceil, hsqrt16]; norm_num

/-! ## Section 5: End-to-End Unconditional Theorems III.1, Corollary III.4, Theorem III.5 & Non-PSD Audit (`e004`) -/

/-- Depolarized feature map `Φ̃(x) = (√(1 - p) Φ(x), √(p / D))` reproducing
`K̃(x, x') = (1 - p) K(x, x') + p / D = depolKernel p D (Φ(x) ⬝ᵥ Φ(x'))`. -/
noncomputable def depolFeatureMap {X : Type*} {d : ℕ}
    (φ : X → Fin d → ℝ) (p D_dim : ℝ) (x : X) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun a => Real.sqrt (1 - p) * φ x a) (Real.sqrt (p / D_dim))

/-- Empirical Gram matrix `K_{ij} = φ(x_i) ⬝ᵥ φ(x_j)` on training inputs `xs : Fin n → X`. -/
def gramMatrix {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => φ (xs i) ⬝ᵥ φ (xs j)

/-- RKHS weight vector `ω = ∑_i α_i φ(x_i)` induced by dual coefficients `α : Fin n → ℝ`. -/
def rkhsWeight {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) (α : Fin n → ℝ) : Fin d → ℝ :=
  fun a => ∑ i : Fin n, α i * φ (xs i) a

/-- Clipped optimal kernel ridge hypothesis `h(x) = clipUnit(⟨ω⋆, φ(x)⟩)` with
`ω⋆ = ∑_i ((K + λ I)⁻¹ y)_i φ(x_i)` (Eqs. 11 & 15). -/
noncomputable def kernelHypothesis {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (x : X) : ℝ :=
  clipUnit (rkhsWeight φ xs ((gramMatrix φ xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y) ⬝ᵥ φ x)

/-- Clipped RKHS hypothesis induced by finite-shot dual weights `α̂ = (K̂ + λ I)⁻¹ y`
acting in the genuine noisy RKHS `H_{K̃}`: `ĥ_{RKHS}(x) = clipUnit(∑_i α̂_i K̃(x_i, x))`. -/
noncomputable def finiteShotHypothesis {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) (y : Fin n → ℝ) (lam : ℝ)
    (Khat : Matrix (Fin n) (Fin n) ℝ) (x : X) : ℝ :=
  clipUnit (rkhsWeight φ xs ((Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y) ⬝ᵥ φ x)

/-! ### Private peeling, RKHS, and end-to-end helper lemmas -/

private lemma telescoping_inv_sq_sum (Γ : ℕ) (hΓ : 1 ≤ Γ) :
    ∑ γ ∈ Finset.Icc 1 Γ, (1 : ℝ) / (γ : ℝ) ^ 2 ≤ 2 - 1 / (Γ : ℝ) := by
  induction Γ, hΓ using Nat.le_induction with
  | base =>
      simp
      norm_num
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hsub : (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]; ring
        rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

private lemma peeled_rademacher_algebra {γ : ℝ} (hγ : 1 ≤ γ) :
    2 * (γ + 1) + 6 * Real.sqrt (Real.log γ) ≤ 8 * γ := by
  have hlog_nn : 0 ≤ Real.log γ := Real.log_nonneg hγ
  have hlog_le : Real.log γ ≤ γ - 1 := by
    have h1 := Real.add_one_le_exp (Real.log γ)
    rw [Real.exp_log (by linarith : 0 < γ)] at h1
    linarith
  have hsq : (3 * Real.sqrt (Real.log γ)) ^ 2 ≤ (3 * γ - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlog_nn]
    nlinarith [sq_nonneg (3 * γ - 5 / 2)]
  have hnn1 : 0 ≤ 3 * Real.sqrt (Real.log γ) := by positivity
  have hnn2 : 0 ≤ 3 * γ - 1 := by linarith
  have h3 : 3 * Real.sqrt (Real.log γ) ≤ 3 * γ - 1 := by nlinarith
  linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : (Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hmul : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  have hnn1 : 0 ≤ Real.sqrt (a + b) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private lemma ceil_max_one_le_add_one {x : ℝ} (hx : 0 ≤ x) :
    (max 1 ⌈x⌉₊ : ℝ) ≤ x + 1 :=
  max_le (by linarith) (Nat.ceil_lt_add_one hx).le

/-- Empirical Rademacher complexity of `{ (1/2) |clipUnit(v ⬝ᵥ φ(x)) - c| : ‖v‖₂ ≤ B, |c| ≤ 1 }`. -/
private lemma rkhs_ball_const_rademacher
    {X Y : Type*} {n d : ℕ} (hn : 1 ≤ n)
    {φ : X → Fin d → ℝ} (hφ_norm : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1)
    (S : Fin n → X × Y) {B : ℝ} (hB : 0 ≤ B) :
    empRademacher
      (fun (p : { p : (Fin d → ℝ) × ℝ // ∑ a : Fin d, (p.1 a) ^ 2 ≤ B ^ 2 ∧ |p.2| ≤ 1 })
        (z : X × Y) => (1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ z.1) - p.1.2|) S ≤
      (1 / 2 : ℝ) * ((B + 1) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let ιB := { p : (Fin d → ℝ) × ℝ // ∑ a : Fin d, (p.1 a) ^ 2 ≤ B ^ 2 ∧ |p.2| ≤ 1 }
  let ιV := { v : Fin d → ℝ // ∑ a : Fin d, (v a) ^ 2 ≤ B ^ 2 }
  let ιC := { c : ℝ // |c| ≤ 1 }
  have hneB : Nonempty ιB := ⟨⟨(0, 0), by simp [sq_nonneg B]⟩⟩
  have hneV : Nonempty ιV := ⟨⟨0, by simp [sq_nonneg B]⟩⟩
  have hneC : Nonempty ιC := ⟨⟨0, by simp⟩⟩
  have hclip_abs : ∀ t : ℝ, |clipUnit t| ≤ 1 := fun t => by
    unfold clipUnit
    rw [abs_le]
    constructor
    · exact le_min (by norm_num) (le_max_left (-1) t)
    · exact min_le_left 1 _
  -- Step 1: Factor (1 / n) out of sup and contract Φ₁(u) = (1/2)|u| with ℓ = 1/2
  have hpull_n :
      empRademacher
        (fun (p : ιB) (z : X × Y) => (1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ z.1) - p.1.2|) S =
      (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ p : ιB, ∑ k : Fin n,
          radSign (σ k) * ((1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2|)) := by
    unfold empRademacher
    have hinner : ∀ σ : Fin n → Bool,
        (⨆ p : ιB, (1 / (n : ℝ)) * ∑ k : Fin n,
          radSign (σ k) * ((1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2|)) =
        (1 / (n : ℝ)) * ⨆ p : ιB, ∑ k : Fin n,
          radSign (σ k) * ((1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2|) := fun σ =>
      (Real.mul_iSup_of_nonneg (by positivity) _).symm
    simp_rw [hinner, ← Finset.mul_sum]; ring
  rw [hpull_n]
  have hcontr1 :
      (∑ σ : Fin n → Bool, ⨆ p : ιB, ∑ k : Fin n,
        radSign (σ k) * ((1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2|)) ≤
      (1 / 2 : ℝ) * ∑ σ : Fin n → Bool, ⨆ p : ιB, ∑ k : Fin n,
        radSign (σ k) * (clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2) := by
    have h1 := talagrand_contraction_sum (ι := ιB) (ℓ := 1 / 2) (by norm_num) n (fun _ => 0)
      (fun p k => clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2)
      (fun _ t => (1 / 2 : ℝ) * |t|)
      ⟨0, fun _ => by simp⟩
      ⟨2, fun p k => by
        have hsub : |clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2| ≤
            |clipUnit (p.1.1 ⬝ᵥ φ (S k).1)| + |p.1.2| := abs_sub _ _
        linarith [hclip_abs (p.1.1 ⬝ᵥ φ (S k).1), p.2.2]⟩
      (fun _ a b => by
        have hrew : (1 / 2 : ℝ) * |a| - (1 / 2 : ℝ) * |b| = (1 / 2 : ℝ) * (|a| - |b|) := by ring
        rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by norm_num))
    simp only [zero_add] at h1
    refine le_trans h1 (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hrew : (fun p : ιB => ∑ k : Fin n,
        radSign (σ k) * ((1 / 2 : ℝ) * (clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2))) =
        fun p : ιB => (1 / 2 : ℝ) * ∑ k : Fin n,
          radSign (σ k) * (clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2) := funext fun p => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    exact (Real.mul_iSup_of_nonneg (by norm_num) _).symm
  -- Step 2: Split sup over (v, c) into sup over v plus sup over c
  have hsplit : ∀ σ : Fin n → Bool,
      (⨆ p : ιB, ∑ k : Fin n, radSign (σ k) * (clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2)) ≤
      (⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1)) +
      (⨆ c : ιC, ∑ k : Fin n, radSign (σ k) * (-c.1)) := by
    intro σ
    have hbddV : BddAbove (Set.range fun v : ιV => ∑ k : Fin n, radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1)) := by
      refine ⟨(n : ℝ), ?_⟩
      rintro _ ⟨v, rfl⟩
      calc ∑ k : Fin n, radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1)
          ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              have hrs : |radSign (σ k)| = 1 := by cases σ k <;> simp [radSign]
              have hle := le_abs_self (radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1))
              rw [abs_mul, hrs, one_mul] at hle
              exact le_trans hle (hclip_abs _)
        _ = (n : ℝ) := by simp
    have hbddC : BddAbove (Set.range fun c : ιC => ∑ k : Fin n, radSign (σ k) * (-c.1)) := by
      refine ⟨(n : ℝ), ?_⟩
      rintro _ ⟨c, rfl⟩
      calc ∑ k : Fin n, radSign (σ k) * (-c.1)
          ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              have hrs : |radSign (σ k)| = 1 := by cases σ k <;> simp [radSign]
              have hle := le_abs_self (radSign (σ k) * (-c.1))
              rw [abs_mul, hrs, one_mul, abs_neg] at hle
              exact le_trans hle c.2
        _ = (n : ℝ) := by simp
    refine ciSup_le fun p => ?_
    have hrew : ∑ k : Fin n, radSign (σ k) * (clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2) =
        (∑ k : Fin n, radSign (σ k) * clipUnit (p.1.1 ⬝ᵥ φ (S k).1)) +
        (∑ k : Fin n, radSign (σ k) * (-p.1.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    exact add_le_add (le_ciSup hbddV ⟨p.1.1, p.2.1⟩) (le_ciSup hbddC ⟨p.1.2, p.2.2⟩)
  -- Step 3: Contract clipUnit (ℓ = 1) and apply kernel_ball_rademacher_bound
  have hV_bound :
      (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1)) ≤
      B / Real.sqrt (n : ℝ) := by
    have hcontr2 := talagrand_contraction_sum (ι := ιV) (ℓ := 1) zero_le_one n (fun _ => 0)
      (fun v k => v.1 ⬝ᵥ φ (S k).1)
      (fun _ t => clipUnit t)
      ⟨0, fun _ => by simp⟩
      ⟨B, fun v k => by
        have hcs := abs_dotProduct_le_sqrt_mul v.1 (φ (S k).1)
        have hv : Real.sqrt (∑ a : Fin d, (v.1 a) ^ 2) ≤ B := by
          calc Real.sqrt (∑ a : Fin d, (v.1 a) ^ 2) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt v.2
            _ = B := Real.sqrt_sq hB
        have hφk : Real.sqrt (∑ a : Fin d, (φ (S k).1 a) ^ 2) ≤ 1 := by
          have hsq : ∑ a : Fin d, (φ (S k).1 a) ^ 2 ≤ 1 := by
            simpa [dotProduct, sq] using hφ_norm (S k).1
          calc Real.sqrt (∑ a : Fin d, (φ (S k).1 a) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
            _ = 1 := Real.sqrt_one
        calc |v.1 ⬝ᵥ φ (S k).1|
            ≤ Real.sqrt (∑ a : Fin d, (v.1 a) ^ 2) * Real.sqrt (∑ a : Fin d, (φ (S k).1 a) ^ 2) := hcs
          _ ≤ B * 1 := mul_le_mul hv hφk (Real.sqrt_nonneg _) hB
          _ = B := mul_one B⟩
      (fun _ a b => by simpa using clipUnit_lipschitz a b)
    simp only [zero_add, one_mul] at hcontr2
    have hkb := kernel_ball_rademacher_bound hn (fun k => φ (S k).1) hB
    have hkb_rew :
        (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
          ⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ (S k).1)) =
        (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
          ⨆ v : ιV, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ (S k).1) := by
      have hinner : ∀ σ : Fin n → Bool,
          (⨆ v : ιV, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ (S k).1)) =
          (1 / (n : ℝ)) * ⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ (S k).1) := fun σ =>
        (Real.mul_iSup_of_nonneg (by positivity) _).symm
      simp_rw [hinner, ← Finset.mul_sum]; ring
    have htr : ∑ k : Fin n, φ (S k).1 ⬝ᵥ φ (S k).1 ≤ (n : ℝ) := by
      calc ∑ k : Fin n, φ (S k).1 ⬝ᵥ φ (S k).1
          ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hφ_norm (S k).1
        _ = (n : ℝ) := by simp
    calc (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
            ⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1))
        ≤ (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
            ⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ (S k).1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcontr2 (by positivity)) (by positivity)
      _ = (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
            ⨆ v : ιV, (1 / (n : ℝ)) * ∑ k : Fin n, radSign (σ k) * (v.1 ⬝ᵥ φ (S k).1) := hkb_rew
      _ ≤ (B / (n : ℝ)) * Real.sqrt (∑ k : Fin n, φ (S k).1 ⬝ᵥ φ (S k).1) := hkb
      _ ≤ (B / (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htr) (by positivity)
      _ = B / Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hn_pos.ne', hrt_ne]
          nlinarith
  -- Step 4: Bound the constant c ∈ [-1, 1] term by 1 / √n
  have hC_bound :
      (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ c : ιC, ∑ k : Fin n, radSign (σ k) * (-c.1)) ≤
      1 / Real.sqrt (n : ℝ) := by
    have hpt : ∀ σ : Fin n → Bool,
        (⨆ c : ιC, ∑ k : Fin n, radSign (σ k) * (-c.1)) ≤
        Real.sqrt ((∑ k : Fin n, radSign (σ k)) ^ 2) := by
      intro σ
      rw [Real.sqrt_sq_eq_abs]
      refine ciSup_le fun c => ?_
      have hrew : ∑ k : Fin n, radSign (σ k) * (-c.1) = (-c.1) * ∑ k : Fin n, radSign (σ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      calc (-c.1) * ∑ k : Fin n, radSign (σ k)
          ≤ |(-c.1) * ∑ k : Fin n, radSign (σ k)| := le_abs_self _
        _ = |c.1| * |∑ k : Fin n, radSign (σ k)| := by rw [abs_mul, abs_neg]
        _ ≤ 1 * |∑ k : Fin n, radSign (σ k)| :=
            mul_le_mul_of_nonneg_right c.2 (abs_nonneg _)
        _ = |∑ k : Fin n, radSign (σ k)| := one_mul _
    have hcard_eq : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hjensen := avg_sqrt_le_sqrt_avg (α := Fin n → Bool)
      (by rw [Fintype.card_pi]; positivity)
      (f := fun σ : Fin n → Bool => (∑ k : Fin n, radSign (σ k)) ^ 2)
      (fun σ => sq_nonneg _)
    rw [hcard_eq] at hjensen
    have hortho :
        (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, (∑ k : Fin n, radSign (σ k)) ^ 2 = (n : ℝ) := by
      have hsq : ∀ σ : Fin n → Bool,
          (∑ k : Fin n, radSign (σ k)) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, radSign (σ i) * radSign (σ j) := fun σ => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin n,
          (∑ σ : Fin n → Bool, ∑ j : Fin n, radSign (σ i) * radSign (σ j)) = (2 ^ n : ℝ) := by
        intro i
        rw [Finset.sum_comm]
        simp_rw [rademacher_orthogonality]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2]
    rw [hortho] at hjensen
    calc (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
            ⨆ c : ιC, ∑ k : Fin n, radSign (σ k) * (-c.1))
        ≤ (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
            Real.sqrt ((∑ k : Fin n, radSign (σ k)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpt σ) (by positivity))
            (by positivity)
      _ ≤ (1 / (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = 1 / Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hn_pos.ne', hrt_ne]
          nlinarith
  -- Step 5: Combine all four steps
  have hsum_split :
      (∑ σ : Fin n → Bool, ⨆ p : ιB, ∑ k : Fin n,
        radSign (σ k) * (clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2)) ≤
      (∑ σ : Fin n → Bool, ⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1)) +
      (∑ σ : Fin n → Bool, ⨆ c : ιC, ∑ k : Fin n, radSign (σ k) * (-c.1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hsplit σ
  have hcomb :
      (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ p : ιB, ∑ k : Fin n,
          radSign (σ k) * ((1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ (S k).1) - p.1.2|)) ≤
      (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ v : ιV, ∑ k : Fin n, radSign (σ k) * clipUnit (v.1 ⬝ᵥ φ (S k).1)) +
      (1 / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool,
        ⨆ c : ιC, ∑ k : Fin n, radSign (σ k) * (-c.1))) := by
    have hle := le_trans hcontr1 (mul_le_mul_of_nonneg_left hsum_split (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 ^ n : ℝ)))
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    linarith
  have hrhs : (1 / 2 : ℝ) * (B / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ)) =
      (1 / 2 : ℝ) * ((B + 1) / Real.sqrt (n : ℝ)) := by ring
  linarith

/-- **Finite Peeling Generalization Bound (Appendix B Eq. B10 — repaired for data-dependent `c = h̄(S)`)**:
For any finite peeling radius `Γ ≥ 1`, with `iidPMF n D`-probability `≥ 1 - δ`, simultaneously for
EVERY `w ∈ ℝ^d` with `‖w‖₂ ≤ Γ` and EVERY `c ∈ [-1, 1]`,
`E_D[|clip(⟨w, φ(x)⟩) - c|] ≤ (1/n) ∑ |clip(⟨w, φ(x_k)⟩) - c| + (8 / √n) max(1, ⌈‖w‖₂⌉) + 6 √(log(4/δ)/(2n))`. -/
private lemma peeled_rkhs_generalization_bound
    {X Y : Type*} [Fintype X] [Fintype Y] {n d : ℕ} (hn : 1 ≤ n)
    {D : X × Y → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : X × Y, D z = 1)
    {φ : X → Fin d → ℝ} (hφ_norm : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    1 - δ ≤ ∑ S : Fin n → X × Y,
      if ∀ (w : Fin d → ℝ) (c : ℝ),
          Real.sqrt (∑ a : Fin d, (w a) ^ 2) ≤ (Γ : ℝ) → |c| ≤ 1 →
          popMean D (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) ≤
            empMean S (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) +
            (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin d, (w a) ^ 2)⌉₊ : ℝ) +
            6 * Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ)))
      then iidPMF n D S else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hclip_abs : ∀ t : ℝ, |clipUnit t| ≤ 1 := fun t => by
    unfold clipUnit; rw [abs_le]
    exact ⟨le_min (by norm_num) (le_max_left (-1) t), min_le_left 1 _⟩
  let Goodγ : ℕ → (Fin n → X × Y) → Prop := fun γ S =>
    ∀ (w : Fin d → ℝ) (c : ℝ),
      ∑ a : Fin d, (w a) ^ 2 ≤ (γ : ℝ) ^ 2 → |c| ≤ 1 →
      popMean D (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) ≤
        empMean S (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) +
        (8 / Real.sqrt (n : ℝ)) * (γ : ℝ) +
        6 * Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ)))
  -- For each γ ∈ [1, Γ], P(¬Goodγ γ S) ≤ δ / (2 γ²)
  have hbad_γ : ∀ γ ∈ Finset.Icc 1 Γ,
      (∑ S : Fin n → X × Y, if ¬Goodγ γ S then iidPMF n D S else 0) ≤
        δ / (2 * (γ : ℝ) ^ 2) := by
    intro γ hγ_mem
    have hγ1 : 1 ≤ γ := (Finset.mem_Icc.mp hγ_mem).1
    have hγ_ge : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ1
    have hγ_pos : (0 : ℝ) < (γ : ℝ) := by linarith
    set δγ : ℝ := δ / (2 * (γ : ℝ) ^ 2)
    have hδγ0 : 0 < δγ := by positivity
    have hδγ1 : δγ < 1 := by
      have hden : 1 ≤ 2 * (γ : ℝ) ^ 2 := by nlinarith
      rw [div_lt_one (by positivity)]; linarith
    let ιγ := { p : (Fin d → ℝ) × ℝ // ∑ a : Fin d, (p.1 a) ^ 2 ≤ (γ : ℝ) ^ 2 ∧ |p.2| ≤ 1 }
    have hne : Nonempty ιγ := ⟨⟨(0, 0), by simp [sq_nonneg (γ : ℝ)]⟩⟩
    let gγ : ιγ → X × Y → ℝ := fun p z => (1 / 2 : ℝ) * |clipUnit (p.1.1 ⬝ᵥ φ z.1) - p.1.2|
    have hg01 : ∀ (p : ιγ) (z : X × Y), 0 ≤ gγ p z ∧ gγ p z ≤ 1 := fun p z => by
      dsimp only [gγ]
      refine ⟨by positivity, ?_⟩
      have hsub : |clipUnit (p.1.1 ⬝ᵥ φ z.1) - p.1.2| ≤
          |clipUnit (p.1.1 ⬝ᵥ φ z.1)| + |p.1.2| := abs_sub _ _
      linarith [hclip_abs (p.1.1 ⬝ᵥ φ z.1), p.2.2]
    have hA3 := rademacher_generalization_lemmaA3 hn hD0 hD1 hg01 hδγ0 hδγ1
    -- Any S satisfying Lemma A.3's inequality satisfies Goodγ γ S
    have himp : ∀ S : Fin n → X × Y,
        (∀ p : ιγ, popMean D (gγ p) ≤
          empMean S (gγ p) + 2 * empRademacher gγ S +
            3 * Real.sqrt (Real.log (2 / δγ) / (2 * (n : ℝ)))) →
        Goodγ γ S := by
      intro S hS w c hw hc
      have hp := hS ⟨(w, c), hw, hc⟩
      have hpop2 : popMean D (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) = 2 * popMean D (gγ ⟨(w, c), hw, hc⟩) := by
        unfold popMean gγ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      have hemp2 : empMean S (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) = 2 * empMean S (gγ ⟨(w, c), hw, hc⟩) := by
        unfold empMean gγ
        rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hrad : empRademacher gγ S ≤ (1 / 2 : ℝ) * (((γ : ℝ) + 1) / Real.sqrt (n : ℝ)) :=
        rkhs_ball_const_rademacher hn hφ_norm S hγ_pos.le
      have hlog_eq : Real.log (2 / δγ) / (2 * (n : ℝ)) =
          Real.log (γ : ℝ) / (n : ℝ) + Real.log (4 / δ) / (2 * (n : ℝ)) := by
        have h2d : 2 / δγ = (γ : ℝ) ^ 2 * (4 / δ) := by
          dsimp only [δγ]; field_simp [hδ0.ne', hγ_pos.ne']; ring
        rw [h2d, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; field_simp [hn_pos.ne']
      have hlog4_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      have hsqrt_le :
          Real.sqrt (Real.log (2 / δγ) / (2 * (n : ℝ))) ≤
          Real.sqrt (Real.log (γ : ℝ)) / Real.sqrt (n : ℝ) +
          Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ))) := by
        rw [hlog_eq]
        have h1 := sqrt_add_le_sqrt_add_sqrt
          (a := Real.log (γ : ℝ) / (n : ℝ)) (b := Real.log (4 / δ) / (2 * (n : ℝ)))
          (div_nonneg (Real.log_nonneg hγ_ge) hn_pos.le)
          (div_nonneg hlog4_nn (by positivity))
        rw [Real.sqrt_div (Real.log_nonneg hγ_ge)] at h1
        exact h1
      have halg := peeled_rademacher_algebra hγ_ge
      have hcomb : 4 * empRademacher gγ S + 6 * (Real.sqrt (Real.log (γ : ℝ)) / Real.sqrt (n : ℝ)) ≤
          (8 / Real.sqrt (n : ℝ)) * (γ : ℝ) := by
        have h4 : 4 * empRademacher gγ S ≤ 2 * ((γ : ℝ) + 1) / Real.sqrt (n : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hrad (by norm_num : (0 : ℝ) ≤ 4)
          have hrew : 4 * ((1 / 2 : ℝ) * (((γ : ℝ) + 1) / Real.sqrt (n : ℝ))) =
              2 * ((γ : ℝ) + 1) / Real.sqrt (n : ℝ) := by ring
          linarith
        have hdiv : (2 * ((γ : ℝ) + 1) + 6 * Real.sqrt (Real.log (γ : ℝ))) / Real.sqrt (n : ℝ) ≤
            (8 * (γ : ℝ)) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right halg hrt_pos.le
        have hrew1 : 2 * ((γ : ℝ) + 1) / Real.sqrt (n : ℝ) +
            6 * (Real.sqrt (Real.log (γ : ℝ)) / Real.sqrt (n : ℝ)) =
            (2 * ((γ : ℝ) + 1) + 6 * Real.sqrt (Real.log (γ : ℝ))) / Real.sqrt (n : ℝ) := by ring
        have hrew2 : (8 * (γ : ℝ)) / Real.sqrt (n : ℝ) = (8 / Real.sqrt (n : ℝ)) * (γ : ℝ) := by ring
        linarith
      linarith
    have hgood_ge : 1 - δγ ≤ ∑ S : Fin n → X × Y, if Goodγ γ S then iidPMF n D S else 0 := by
      refine le_trans hA3 (Finset.sum_le_sum fun S _ => ?_)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (himp S h1) h2
      · exact iidPMF_nonneg hD0 S
      · exact le_rfl
    have hcomp :
        (∑ S : Fin n → X × Y, if Goodγ γ S then iidPMF n D S else 0) +
        (∑ S : Fin n → X × Y, if ¬Goodγ γ S then iidPMF n D S else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ S : Fin n → X × Y,
          (if Goodγ γ S then iidPMF n D S else 0) +
          (if ¬Goodγ γ S then iidPMF n D S else 0) = iidPMF n D S := fun S => by split_ifs <;> ring
      simp_rw [h1]
      exact iidPMF_sum_one n hD1
    linarith
  -- Union bound over γ ∈ Finset.Icc 1 Γ
  let GoodAll : (Fin n → X × Y) → Prop := fun S =>
    ∀ (w : Fin d → ℝ) (c : ℝ),
      Real.sqrt (∑ a : Fin d, (w a) ^ 2) ≤ (Γ : ℝ) → |c| ≤ 1 →
      popMean D (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) ≤
        empMean S (fun z => |clipUnit (w ⬝ᵥ φ z.1) - c|) +
        (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin d, (w a) ^ 2)⌉₊ : ℝ) +
        6 * Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ)))
  have hbad_le :
      (∑ S : Fin n → X × Y, if ¬GoodAll S then iidPMF n D S else 0) ≤
      ∑ γ ∈ Finset.Icc 1 Γ, ∑ S : Fin n → X × Y, if ¬Goodγ γ S then iidPMF n D S else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hall : GoodAll S
    · rw [ite_eq_right_iff.mpr fun h => absurd hall h]
      exact Finset.sum_nonneg fun γ _ => by split_ifs <;> [exact le_rfl; exact iidPMF_nonneg hD0 S]
    · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
      have hex : ∃ γ ∈ Finset.Icc 1 Γ, ¬Goodγ γ S := by
        by_contra hno
        push Not at hno
        apply hall
        intro w c hw hc
        set γ : ℕ := max 1 ⌈Real.sqrt (∑ a : Fin d, (w a) ^ 2)⌉₊
        have hγ_mem : γ ∈ Finset.Icc 1 Γ := by
          rw [Finset.mem_Icc]
          refine ⟨le_max_left _ _, max_le hΓ (Nat.ceil_le.mpr hw)⟩
        have hw_sq : ∑ a : Fin d, (w a) ^ 2 ≤ (γ : ℝ) ^ 2 := by
          have h1 : Real.sqrt (∑ a : Fin d, (w a) ^ 2) ≤ (γ : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
          have hnn : 0 ≤ ∑ a : Fin d, (w a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          calc ∑ a : Fin d, (w a) ^ 2
              = (Real.sqrt (∑ a : Fin d, (w a) ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
            _ ≤ (γ : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        simpa only [γ, Nat.cast_max, Nat.cast_one] using hno γ hγ_mem w c hw_sq hc
      obtain ⟨γ₀, hγ0_mem, hγ0_bad⟩ := hex
      calc iidPMF n D S
          = if ¬Goodγ γ₀ S then iidPMF n D S else 0 := by
              rw [ite_eq_left_iff.mpr fun h => absurd hγ0_bad h]
        _ ≤ ∑ γ ∈ Finset.Icc 1 Γ, if ¬Goodγ γ S then iidPMF n D S else 0 :=
            Finset.single_le_sum (f := fun γ => if ¬Goodγ γ S then iidPMF n D S else 0)
              (fun γ _ => by split_ifs <;> [exact le_rfl; exact iidPMF_nonneg hD0 S]) hγ0_mem
  have hsum_δ : ∑ γ ∈ Finset.Icc 1 Γ, δ / (2 * (γ : ℝ) ^ 2) ≤ δ := by
    have hrew : ∑ γ ∈ Finset.Icc 1 Γ, δ / (2 * (γ : ℝ) ^ 2) =
        (δ / 2) * ∑ γ ∈ Finset.Icc 1 Γ, (1 : ℝ) / (γ : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => by ring
    rw [hrew]
    have htel := telescoping_inv_sq_sum Γ hΓ
    have hΓ_pos : (0 : ℝ) < (Γ : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : ∑ γ ∈ Finset.Icc 1 Γ, (1 : ℝ) / (γ : ℝ) ^ 2 ≤ 2 := by
      have hpos : 0 < 1 / (Γ : ℝ) := div_pos one_pos hΓ_pos
      linarith
    nlinarith
  have hbad_δ : (∑ S : Fin n → X × Y, if ¬GoodAll S then iidPMF n D S else 0) ≤ δ :=
    le_trans hbad_le (le_trans (Finset.sum_le_sum fun γ hγ => hbad_γ γ hγ) hsum_δ)
  have hcomp :
      (∑ S : Fin n → X × Y, if GoodAll S then iidPMF n D S else 0) +
      (∑ S : Fin n → X × Y, if ¬GoodAll S then iidPMF n D S else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ S : Fin n → X × Y,
        (if GoodAll S then iidPMF n D S else 0) +
        (if ¬GoodAll S then iidPMF n D S else 0) = iidPMF n D S := fun S => by split_ifs <;> ring
    simp_rw [h1]
    exact iidPMF_sum_one n hD1
  linarith

/-! ### RKHS and depolarized feature map identities -/

private lemma depolFeatureMap_dot {X : Type*} {d : ℕ}
    (φ : X → Fin d → ℝ) {p D_dim : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 < D_dim)
    (x x' : X) :
    depolFeatureMap φ p D_dim x ⬝ᵥ depolFeatureMap φ p D_dim x' =
      depolKernel p D_dim (φ x ⬝ᵥ φ x') := by
  unfold depolFeatureMap depolKernel dotProduct
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h1 : (∑ i : Fin d, Real.sqrt (1 - p) * φ x i * (Real.sqrt (1 - p) * φ x' i)) =
      (1 - p) * ∑ i : Fin d, φ x i * φ x' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt (by linarith)
    calc Real.sqrt (1 - p) * φ x i * (Real.sqrt (1 - p) * φ x' i)
        = (Real.sqrt (1 - p) * Real.sqrt (1 - p)) * (φ x i * φ x' i) := by ring
      _ = (1 - p) * (φ x i * φ x' i) := by rw [hs]
  have h2 : Real.sqrt (p / D_dim) * Real.sqrt (p / D_dim) = p / D_dim :=
    Real.mul_self_sqrt (div_nonneg hp0 hD.le)
  rw [h1, h2]

private lemma depolFeatureMap_norm_le_one {X : Type*} {d : ℕ}
    (φ : X → Fin d → ℝ) {p D_dim : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD1 : 1 ≤ D_dim)
    (hφ : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1) (x : X) :
    depolFeatureMap φ p D_dim x ⬝ᵥ depolFeatureMap φ p D_dim x ≤ 1 := by
  rw [depolFeatureMap_dot φ hp0 hp1 (by linarith) x x]
  unfold depolKernel
  have h1 : p / D_dim ≤ p := div_le_self hp0 hD1
  nlinarith [hφ x]

private lemma gramMatrix_posSemidef {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) : (gramMatrix φ xs).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, gramMatrix, dotProduct_comm]
  · have heq : star v ⬝ᵥ (gramMatrix φ xs *ᵥ v) =
        ∑ a : Fin d, (∑ i : Fin n, v i * φ (xs i) a) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, gramMatrix, Matrix.of_apply]
      have h1 : (∑ i : Fin n, v i * ∑ j : Fin n, (∑ a : Fin d, φ (xs i) a * φ (xs j) a) * v j) =
          ∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n, (v i * φ (xs i) a) * (v j * φ (xs j) a) := by
        have hstep1 :
            (∑ i : Fin n, v i * ∑ j : Fin n, (∑ a : Fin d, φ (xs i) a * φ (xs j) a) * v j) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, (v i * φ (xs i) a) * (v j * φ (xs j) a) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hstep1]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma gramMatrix_depol_eq {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) {p D_dim : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 < D_dim)
    (xs : Fin n → X) :
    gramMatrix (depolFeatureMap φ p D_dim) xs =
      (1 - p) • gramMatrix φ xs + (p / D_dim) • onesMat n := by
  ext i j
  simp only [gramMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    onesMat, mul_one]
  rw [depolFeatureMap_dot φ hp0 hp1 hD]
  rfl

private lemma gramMatrix_add_lam_posDef {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    (gramMatrix φ xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hpsd := gramMatrix_posSemidef φ xs
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have h1 : 0 ≤ star v ⬝ᵥ (gramMatrix φ xs *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have hv_pos : 0 < star v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    have hsum : 0 < ∑ j : Fin n, (v j) ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa [dotProduct, sq] using hsum
  linarith [mul_pos hlam hv_pos]

private lemma rkhsWeight_dot_eq {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) (α : Fin n → ℝ) (x : X) :
    rkhsWeight φ xs α ⬝ᵥ φ x = ∑ i : Fin n, α i * (φ (xs i) ⬝ᵥ φ x) := by
  unfold rkhsWeight dotProduct
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

private lemma rkhsWeight_dot_train {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) (α : Fin n → ℝ) (k : Fin n) :
    rkhsWeight φ xs α ⬝ᵥ φ (xs k) = (gramMatrix φ xs *ᵥ α) k := by
  rw [rkhsWeight_dot_eq]
  simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma rkhsWeight_normSq_eq {X : Type*} {n d : ℕ}
    (φ : X → Fin d → ℝ) (xs : Fin n → X) (α : Fin n → ℝ) :
    ∑ a : Fin d, (rkhsWeight φ xs α a) ^ 2 = α ⬝ᵥ (gramMatrix φ xs *ᵥ α) := by
  have h1 : ∑ a : Fin d, (rkhsWeight φ xs α a) ^ 2 = rkhsWeight φ xs α ⬝ᵥ rkhsWeight φ xs α := by
    simp [dotProduct, sq]
  rw [h1]
  unfold rkhsWeight dotProduct
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

private lemma rkhs_opt_normSq_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (y : Fin n → ℝ) (hy : ∀ j : Fin n, |y j| ≤ 1) :
    let v := (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y
    v ⬝ᵥ (K *ᵥ v) ≤ (n : ℝ) / (4 * lam) := by
  have hpd : (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hK.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun w hw => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    have h1 : 0 ≤ star w ⬝ᵥ (K *ᵥ w) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK).2 w
    have hw_pos : 0 < star w ⬝ᵥ w := by
      obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      simpa [dotProduct, sq] using Finset.sum_pos' (fun j _ => sq_nonneg (w j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    linarith [mul_pos hlam hw_pos]
  dsimp only
  set v := (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y
  have hmul : (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = y := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit), Matrix.one_mulVec]
  have hid : v ⬝ᵥ (K *ᵥ v) + lam * (v ⬝ᵥ v) = v ⬝ᵥ y := by
    have h1 := congrArg (fun w => v ⬝ᵥ w) hmul
    simpa [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] using h1
  have hpt : ∀ i : Fin n, v i * y i - lam * (v i * v i) ≤ 1 / (4 * lam) := by
    intro i
    have hy2 : (y i) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hy i, abs_nonneg (y i)]
    have hsq : 0 ≤ lam * (v i - y i / (2 * lam)) ^ 2 := by positivity
    have hexp : lam * (v i - y i / (2 * lam)) ^ 2 =
        lam * (v i * v i) - v i * y i + (y i) ^ 2 / (4 * lam) := by
      field_simp [hlam.ne']; ring
    have hdiv : (y i) ^ 2 / (4 * lam) ≤ 1 / (4 * lam) :=
      div_le_div_of_nonneg_right hy2 (by positivity)
    linarith
  have hsum : v ⬝ᵥ y - lam * (v ⬝ᵥ v) ≤ (n : ℝ) / (4 * lam) := by
    have hrew : v ⬝ᵥ y - lam * (v ⬝ᵥ v) = ∑ i : Fin n, (v i * y i - lam * (v i * v i)) := by
      simp [dotProduct, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hrew]
    calc ∑ i : Fin n, (v i * y i - lam * (v i * v i))
        ≤ ∑ _i : Fin n, (1 / (4 * lam)) := Finset.sum_le_sum fun i _ => hpt i
      _ = (n : ℝ) / (4 * lam) := by simp [div_eq_mul_inv]
  linarith

private lemma rkhs_finiteshot_normSq_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {Ktilde Khat : Matrix (Fin n) (Fin n) ℝ}
    (hKtilde_psd : Ktilde.PosSemidef) (hKtilde_diag : ∀ i, Ktilde i i ≤ 1)
    (hE1 : (Khat + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde).PosSemidef)
    (y : Fin n → ℝ) (hy : ∀ j : Fin n, |y j| ≤ 1) :
    let v := (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y
    v ⬝ᵥ (Ktilde *ᵥ v) ≤ (2 * (n : ℝ) / lam) ^ 2 := by
  have hpd : (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    have hrew : Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
        ((Khat + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde) + Ktilde) +
        (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [sub_add_cancel, add_assoc, ← add_smul]
      have hh : lam / 2 + lam / 2 = lam := by ring
      rw [hh]
    rw [hrew, Matrix.posDef_iff_dotProduct_mulVec]
    have h1 := hE1.add hKtilde_psd
    refine ⟨h1.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun w hw => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    have h1w : 0 ≤ star w ⬝ᵥ (((Khat + (lam / 2) • 1 - Ktilde) + Ktilde) *ᵥ w) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 w
    have hw_pos : 0 < star w ⬝ᵥ w := by
      obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      simpa [dotProduct, sq] using Finset.sum_pos' (fun j _ => sq_nonneg (w j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    linarith [mul_pos (by positivity : 0 < lam / 2) hw_pos]
  dsimp only
  set v := (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y
  have hmul : (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = y := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit), Matrix.one_mulVec]
  have hlb : (lam / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ y := by
    have hrew : Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
        ((Khat + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ktilde) + Ktilde) +
        (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [sub_add_cancel, add_assoc, ← add_smul]
      have hh : lam / 2 + lam / 2 = lam := by ring
      rw [hh]
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hE1.add hKtilde_psd)).2 v
    have h2 : v ⬝ᵥ y = v ⬝ᵥ (((Khat + (lam / 2) • 1 - Ktilde) + Ktilde) *ᵥ v) +
        (lam / 2) * (v ⬝ᵥ v) := by
      rw [← hmul, hrew, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    simp only [star_trivial] at h1
    linarith
  have hv_norm : ∑ i : Fin n, (v i) ^ 2 ≤ 4 * (n : ℝ) / lam ^ 2 := by
    have hy_norm : ∑ j : Fin n, (y j) ^ 2 ≤ (n : ℝ) := by
      calc ∑ j : Fin n, (y j) ^ 2
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]; nlinarith [hy j, abs_nonneg (y j)]
        _ = (n : ℝ) := by simp
    have hcs := abs_dotProduct_le_sqrt_mul v y
    have hvv : v ⬝ᵥ v = ∑ i : Fin n, (v i) ^ 2 := by simp [dotProduct, sq]
    have hv_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrt_y : Real.sqrt (∑ j : Fin n, (y j) ^ 2) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hy_norm
    have hle1 : (lam / 2) * (Real.sqrt (∑ i : Fin n, (v i) ^ 2)) ^ 2 ≤
        Real.sqrt (∑ i : Fin n, (v i) ^ 2) * Real.sqrt (n : ℝ) := by
      have hsq_eq : (lam / 2) * (Real.sqrt (∑ i : Fin n, (v i) ^ 2)) ^ 2 = (lam / 2) * (v ⬝ᵥ v) := by
        rw [Real.sq_sqrt hv_nn, hvv]
      rw [hsq_eq]
      exact le_trans hlb (le_trans (le_abs_self _) (le_trans hcs
        (mul_le_mul_of_nonneg_left hrt_y (Real.sqrt_nonneg _))))
    have hrt_v : Real.sqrt (∑ i : Fin n, (v i) ^ 2) ≤ 2 * Real.sqrt (n : ℝ) / lam := by
      by_cases h0 : Real.sqrt (∑ i : Fin n, (v i) ^ 2) = 0
      · rw [h0]; positivity
      · have hpos : 0 < Real.sqrt (∑ i : Fin n, (v i) ^ 2) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        rw [le_div_iff₀ hlam]
        nlinarith
    calc ∑ i : Fin n, (v i) ^ 2
        = (Real.sqrt (∑ i : Fin n, (v i) ^ 2)) ^ 2 := (Real.sq_sqrt hv_nn).symm
      _ ≤ (2 * Real.sqrt (n : ℝ) / lam) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_v 2
      _ = 4 * (n : ℝ) / lam ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hK_norm := psd_unitDiag_spectralNorm_le hn hKtilde_psd hKtilde_diag
  have hKv_norm := mulVec_normSq_le_symSpectralNorm hn hKtilde_psd.isHermitian v
  have hcs_Kv := abs_dotProduct_le_sqrt_mul v (Ktilde *ᵥ v)
  have hrt_Kv : Real.sqrt (∑ i : Fin n, (Ktilde *ᵥ v) i ^ 2) ≤
      (n : ℝ) * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
    calc Real.sqrt (∑ i : Fin n, (Ktilde *ᵥ v) i ^ 2)
        ≤ Real.sqrt (symSpectralNorm Ktilde ^ 2 * ∑ i : Fin n, (v i) ^ 2) :=
          Real.sqrt_le_sqrt hKv_norm
      _ = symSpectralNorm Ktilde * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (symSpectralNorm_nonneg Ktilde)]
      _ ≤ (n : ℝ) * Real.sqrt (∑ i : Fin n, (v i) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_norm (Real.sqrt_nonneg _)
  have hv_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc v ⬝ᵥ (Ktilde *ᵥ v)
      ≤ |v ⬝ᵥ (Ktilde *ᵥ v)| := le_abs_self _
    _ ≤ Real.sqrt (∑ i : Fin n, (v i) ^ 2) * Real.sqrt (∑ i : Fin n, (Ktilde *ᵥ v) i ^ 2) := hcs_Kv
    _ ≤ Real.sqrt (∑ i : Fin n, (v i) ^ 2) * ((n : ℝ) * Real.sqrt (∑ i : Fin n, (v i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hrt_Kv (Real.sqrt_nonneg _)
    _ = (n : ℝ) * (Real.sqrt (∑ i : Fin n, (v i) ^ 2)) ^ 2 := by ring
    _ = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by rw [Real.sq_sqrt hv_nn]
    _ ≤ (n : ℝ) * (4 * (n : ℝ) / lam ^ 2) := mul_le_mul_of_nonneg_left hv_norm (Nat.cast_nonneg n)
    _ = (2 * (n : ℝ) / lam) ^ 2 := by ring

private lemma eq20Wrapper_of_resolvent_bound {lam z M_norm : ℝ}
    (hlam : 0 < lam) (hz0 : 0 ≤ z) (hz1 : z < 1) (hM0 : 0 ≤ M_norm)
    (hM : M_norm ≤ (z / lam) / (1 - z)) :
    lam * M_norm + 8 * Real.sqrt ((1 + lam * M_norm) * M_norm) ≤ eq20Wrapper lam z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hlamM : lam * M_norm ≤ z / (1 - z) := by
    calc lam * M_norm ≤ lam * ((z / lam) / (1 - z)) := mul_le_mul_of_nonneg_left hM hlam.le
      _ = z / (1 - z) := by field_simp [hlam.ne', h1z.ne']
  have h1lamM : 1 + lam * M_norm ≤ 1 / (1 - z) := by
    have h1 : 1 + z / (1 - z) = 1 / (1 - z) := by field_simp [h1z.ne']; ring
    linarith
  have hprod : (1 + lam * M_norm) * M_norm ≤ (z / lam) / (1 - z) ^ 2 := by
    calc (1 + lam * M_norm) * M_norm
        ≤ (1 / (1 - z)) * ((z / lam) / (1 - z)) :=
          mul_le_mul h1lamM hM hM0 (by positivity)
      _ = (z / lam) / (1 - z) ^ 2 := by field_simp [hlam.ne', h1z.ne']
  have hrt : Real.sqrt ((1 + lam * M_norm) * M_norm) ≤ Real.sqrt (z / lam) / (1 - z) := by
    calc Real.sqrt ((1 + lam * M_norm) * M_norm)
        ≤ Real.sqrt ((z / lam) / (1 - z) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (z / lam) / Real.sqrt ((1 - z) ^ 2) := Real.sqrt_div (div_nonneg hz0 hlam.le) _
      _ = Real.sqrt (z / lam) / (1 - z) := by rw [Real.sqrt_sq h1z.le]
  unfold eq20Wrapper
  have hrew : z / (1 - z) + 8 * (Real.sqrt (z / lam) / (1 - z)) =
      (z + 8 * Real.sqrt (z / lam)) / (1 - z) := by ring
  linarith

private lemma finiteshot_wrapper_of_resolvent_bound {lam z z_shot M_norm eps : ℝ}
    (hlam : 0 < lam) (hz0 : 0 ≤ z) (hz1 : z < 1) (hzs0 : 0 ≤ z_shot)
    (hM0 : 0 ≤ M_norm) (hM : M_norm ≤ (z / lam) / (1 - z))
    (heps : eps ≤ lam * z_shot) :
    lam * M_norm + eps * (1 / lam + M_norm) +
      8 * Real.sqrt ((1 + lam * M_norm) * M_norm + eps * (1 / lam + M_norm) ^ 2) ≤
      ((z + z_shot) + 8 * Real.sqrt ((z + z_shot) / lam)) / (1 - z) := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hlamM : lam * M_norm ≤ z / (1 - z) := by
    calc lam * M_norm ≤ lam * ((z / lam) / (1 - z)) := mul_le_mul_of_nonneg_left hM hlam.le
      _ = z / (1 - z) := by field_simp [hlam.ne', h1z.ne']
  have hinv_le : 1 / lam + M_norm ≤ (1 / lam) / (1 - z) := by
    have h1 : 1 / lam + (z / lam) / (1 - z) = (1 / lam) / (1 - z) := by
      field_simp [hlam.ne', h1z.ne']; ring
    linarith
  have heps1 : eps * (1 / lam + M_norm) ≤ z_shot / (1 - z) := by
    calc eps * (1 / lam + M_norm)
        ≤ (lam * z_shot) * ((1 / lam) / (1 - z)) :=
          mul_le_mul heps hinv_le (by positivity) (by positivity)
      _ = z_shot / (1 - z) := by field_simp [hlam.ne', h1z.ne']
  have h1lamM : 1 + lam * M_norm ≤ 1 / (1 - z) := by
    have h1 : 1 + z / (1 - z) = 1 / (1 - z) := by field_simp [h1z.ne']; ring
    linarith
  have hprod1 : (1 + lam * M_norm) * M_norm ≤ (z / lam) / (1 - z) ^ 2 := by
    calc (1 + lam * M_norm) * M_norm
        ≤ (1 / (1 - z)) * ((z / lam) / (1 - z)) :=
          mul_le_mul h1lamM hM hM0 (by positivity)
      _ = (z / lam) / (1 - z) ^ 2 := by field_simp [hlam.ne', h1z.ne']
  have hprod2 : eps * (1 / lam + M_norm) ^ 2 ≤ (z_shot / lam) / (1 - z) ^ 2 := by
    have hsq : (1 / lam + M_norm) ^ 2 ≤ ((1 / lam) / (1 - z)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_le 2
    calc eps * (1 / lam + M_norm) ^ 2
        ≤ (lam * z_shot) * ((1 / lam) / (1 - z)) ^ 2 :=
          mul_le_mul heps hsq (sq_nonneg _) (by positivity)
      _ = (z_shot / lam) / (1 - z) ^ 2 := by field_simp [hlam.ne', h1z.ne']
  have hrt :
      Real.sqrt ((1 + lam * M_norm) * M_norm + eps * (1 / lam + M_norm) ^ 2) ≤
      Real.sqrt ((z + z_shot) / lam) / (1 - z) := by
    have hsum_le : (1 + lam * M_norm) * M_norm + eps * (1 / lam + M_norm) ^ 2 ≤
        ((z + z_shot) / lam) / (1 - z) ^ 2 := by
      have hrew : (z / lam) / (1 - z) ^ 2 + (z_shot / lam) / (1 - z) ^ 2 =
          ((z + z_shot) / lam) / (1 - z) ^ 2 := by ring
      linarith
    calc Real.sqrt ((1 + lam * M_norm) * M_norm + eps * (1 / lam + M_norm) ^ 2)
        ≤ Real.sqrt (((z + z_shot) / lam) / (1 - z) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt ((z + z_shot) / lam) / Real.sqrt ((1 - z) ^ 2) :=
          Real.sqrt_div (div_nonneg (add_nonneg hz0 hzs0) hlam.le) _
      _ = Real.sqrt ((z + z_shot) / lam) / (1 - z) := by rw [Real.sqrt_sq h1z.le]
  have hrew : z / (1 - z) + z_shot / (1 - z) + 8 * (Real.sqrt ((z + z_shot) / lam) / (1 - z)) =
      ((z + z_shot) + 8 * Real.sqrt ((z + z_shot) / lam)) / (1 - z) := by ring
  linarith

/-- Deterministic sample-wise step connecting `peeled_rkhs_generalization_bound` to Theorem III.1
and Corollary III.4. -/
private lemma noisy_kernel_pointwise_bound
    {X Y : Type*} [Fintype X] [Fintype Y] {n d : ℕ} (hn : 1 ≤ n)
    {D : X × Y → ℝ} {φ : X → Fin d → ℝ} (hφ_norm : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1)
    {label : Y → ℝ} (hlabel : ∀ b : Y, |label b| ≤ 1)
    {p D_dim lam δ' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD1 : 1 ≤ D_dim) (hlam : 0 < lam)
    (hz_lt : ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) < 1)
    (S : Fin n → X × Y)
    (hgen : ∀ (w : Fin (d + 1) → ℝ) (c : ℝ),
      Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤ ((max 1 ⌈Real.sqrt ((n : ℝ) / (4 * lam))⌉₊ : ℕ) : ℝ) →
      |c| ≤ 1 →
      popMean D (fun z => |clipUnit (w ⬝ᵥ depolFeatureMap φ p D_dim z.1) - c|) ≤
        empMean S (fun z => |clipUnit (w ⬝ᵥ depolFeatureMap φ p D_dim z.1) - c|) +
        (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) +
        6 * Real.sqrt (Real.log (4 / δ') / (2 * (n : ℝ)))) :
    let xs : Fin n → X := fun i => (S i).1
    let ys : Fin n → ℝ := fun i => label (S i).2
    let z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim)
    popMean D (fun xy =>
      |kernelHypothesis (depolFeatureMap φ p D_dim) xs ys lam xy.1 -
        worstHypothesis D_dim lam ys|) ≤
      eq20Wrapper lam z +
      (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) * |∑ i : Fin n, ys i| +
      8 / Real.sqrt (n : ℝ) +
      6 * Real.sqrt (Real.log (4 / δ') / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_pos : 0 < D_dim := by linarith
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  dsimp only
  set φt := depolFeatureMap φ p D_dim
  set xs : Fin n → X := fun i => (S i).1
  set ys : Fin n → ℝ := fun i => label (S i).2
  set K := gramMatrix φ xs
  set Kt := gramMatrix φt xs
  set α := (Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ys
  set w := rkhsWeight φt xs α
  set c := worstHypothesis D_dim lam ys
  set z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim)
  have hys : ∀ j : Fin n, |ys j| ≤ 1 := fun j => hlabel (S j).2
  have hK_psd : K.PosSemidef := gramMatrix_posSemidef φ xs
  have hK_diag : ∀ i : Fin n, K i i ≤ 1 := fun i => hφ_norm (xs i)
  have hKt_psd : Kt.PosSemidef := gramMatrix_posSemidef φt xs
  have hKt_eq : Kt = (1 - p) • K + (p / D_dim) • onesMat n :=
    gramMatrix_depol_eq φ hp0 hp1 hD_pos xs
  have hKt_pd : (Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    gramMatrix_add_lam_posDef φt xs hlam
  have hw_sq_eq : ∑ a : Fin (d + 1), (w a) ^ 2 = α ⬝ᵥ (Kt *ᵥ α) := rkhsWeight_normSq_eq φt xs α
  have hw_qf_eq : α ⬝ᵥ (Kt *ᵥ α) =
      ys ⬝ᵥ (((Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Kt *
        (Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ ys) := by
    have hAi_herm : (Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.IsHermitian :=
      hKt_pd.inv.isHermitian
    have hvecMul : ys ᵥ* (Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = α := by
      ext i
      simp only [α, Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij := congrFun (congrFun hAi_herm.eq i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hij
      rw [hij, mul_comm]
    symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvecMul,
      ← Matrix.mulVec_mulVec]
  have hw_bound : Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤
      ((max 1 ⌈Real.sqrt ((n : ℝ) / (4 * lam))⌉₊ : ℕ) : ℝ) := by
    have hle := rkhs_opt_normSq_le hlam hKt_psd ys hys
    have hrt : Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤ Real.sqrt ((n : ℝ) / (4 * lam)) := by
      rw [hw_sq_eq]; exact Real.sqrt_le_sqrt hle
    exact le_trans hrt (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _))
  have hc_abs : |c| ≤ 1 := by
    have h1 := sherman_morrison_worst_hypothesis_and_balanced_labels.2.2.1 D_dim lam ys hD_pos hlam hys
    have hden : 0 < D_dim * lam + (n : ℝ) := by positivity
    have hle1 : (n : ℝ) / (D_dim * lam + (n : ℝ)) ≤ 1 := by rw [div_le_one hden]; nlinarith
    exact le_trans h1 hle1
  have hG := hgen w c hw_bound hc_abs
  -- Rewrite empirical mean in terms of Kt * (Kt + lam • 1)⁻¹
  have hemp_eq :
      empMean S (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) =
      (1 / (n : ℝ)) * ∑ k : Fin n,
        |clipUnit (((Kt * (Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ ys) k) - c| := by
    unfold empMean
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : w ⬝ᵥ φt (xs k) = ((Kt * (Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ ys) k := by
      rw [rkhsWeight_dot_train φt xs α k, ← Matrix.mulVec_mulVec]
    simpa [xs] using congrArg (fun t => |clipUnit t - c|) hk
  set M_norm := symSpectralNorm ((Kt + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D_dim lam)
  have hemp_le : empMean S (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) ≤ lam * M_norm := by
    rw [hemp_eq]
    exact emp_diff_le_lam_mul_resolvent hn hD_pos hlam hKt_pd ys hys
  -- Bound ‖w‖₂ via appendixB_rkhs_quad_diff_bound + worst_rkhs_quad_eq
  have hM_le : M_norm ≤ (z / lam) / (1 - z) := by
    have hnorm := depol_worst_spectralNorm_le hn hp0 hp1 hD_pos hK_psd hK_diag hKt_eq
    have hrew : (n : ℝ) * (1 - p) * (1 + 1 / D_dim) = lam * z := by
      dsimp only [z]; field_simp [hlam.ne']
    rw [hrew] at hnorm
    exact resolvent_diff_bound_of_norm_bound hn hD_pos hlam (by positivity) hz_lt hKt_pd hnorm
  have hqf_diff := appendixB_rkhs_quad_diff_bound hn hD_pos hlam hKt_pd ys hys
  have hworst_qf := worst_rkhs_quad_eq (n := n) hD_pos hlam ys
  have hw_norm_le :
      Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤
      Real.sqrt ((n : ℝ) * (1 + lam * M_norm) * M_norm) +
      (Real.sqrt D_dim / (D_dim * lam + (n : ℝ))) * |∑ i : Fin n, ys i| := by
    have hle_sum : ∑ a : Fin (d + 1), (w a) ^ 2 ≤
        (n : ℝ) * (1 + lam * M_norm) * M_norm +
        (D_dim / (D_dim * lam + (n : ℝ)) ^ 2) * (∑ i : Fin n, ys i) ^ 2 := by
      rw [hw_sq_eq, hw_qf_eq]
      have h1 := (abs_le.mp hqf_diff).2
      rw [hworst_qf] at h1
      linarith
    have hrt1 := Real.sqrt_le_sqrt hle_sum
    have hrt2 := sqrt_add_le_sqrt_add_sqrt
      (a := (n : ℝ) * (1 + lam * M_norm) * M_norm)
      (b := (D_dim / (D_dim * lam + (n : ℝ)) ^ 2) * (∑ i : Fin n, ys i) ^ 2)
      (by have hM0 : 0 ≤ M_norm := symSpectralNorm_nonneg _
          exact mul_nonneg (mul_nonneg hn_pos.le (by nlinarith)) hM0)
      (by positivity)
    have hrt_second :
        Real.sqrt ((D_dim / (D_dim * lam + (n : ℝ)) ^ 2) * (∑ i : Fin n, ys i) ^ 2) =
        (Real.sqrt D_dim / (D_dim * lam + (n : ℝ))) * |∑ i : Fin n, ys i| := by
      have hden_pos : 0 < D_dim * lam + (n : ℝ) := by positivity
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div hD_pos.le,
        Real.sqrt_sq hden_pos.le, Real.sqrt_sq_eq_abs]
    rw [hrt_second] at hrt2
    exact le_trans hrt1 hrt2
  -- Ceiling + wrapper algebra
  have hceil_le := ceil_max_one_le_add_one (Real.sqrt_nonneg (∑ a : Fin (d + 1), (w a) ^ 2))
  have h8_bound :
      (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) ≤
      8 * Real.sqrt ((1 + lam * M_norm) * M_norm) +
      (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) * |∑ i : Fin n, ys i| +
      8 / Real.sqrt (n : ℝ) := by
    have htot : (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) ≤
        Real.sqrt ((n : ℝ) * (1 + lam * M_norm) * M_norm) +
        (Real.sqrt D_dim / (D_dim * lam + (n : ℝ))) * |∑ i : Fin n, ys i| + 1 := by
      linarith [hceil_le, hw_norm_le]
    have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 8 / Real.sqrt (n : ℝ))
    have hsqrt_n :
        (8 / Real.sqrt (n : ℝ)) * Real.sqrt ((n : ℝ) * (1 + lam * M_norm) * M_norm) =
        8 * Real.sqrt ((1 + lam * M_norm) * M_norm) := by
      have hrew : (n : ℝ) * (1 + lam * M_norm) * M_norm = (n : ℝ) * ((1 + lam * M_norm) * M_norm) := by ring
      rw [hrew, Real.sqrt_mul hn_pos.le]
      field_simp [hrt_pos.ne']
    have hrew2 :
        (8 / Real.sqrt (n : ℝ)) *
          ((Real.sqrt D_dim / (D_dim * lam + (n : ℝ))) * |∑ i : Fin n, ys i|) =
        (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) * |∑ i : Fin n, ys i| := by
      have hden_ne : D_dim * lam + (n : ℝ) ≠ 0 := by positivity
      field_simp [hrt_pos.ne', hden_ne]
    linarith [h1, hsqrt_n, hrew2]
  have hwrap := eq20Wrapper_of_resolvent_bound hlam (by positivity : 0 ≤ z) hz_lt
    (symSpectralNorm_nonneg _) hM_le
  have hpop_eq :
      popMean D (fun xy => |kernelHypothesis φt xs ys lam xy.1 - c|) =
      popMean D (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) := rfl
  rw [hpop_eq]
  linarith

/-- End-to-end unconditional **Theorem III.1** (repaired with `z < 1` from `e001` & `+ 8/√n` from `e003`). -/
private lemma theorem_III_1_core
    {X Y : Type*} [Fintype X] [Fintype Y] {n d : ℕ} (hn : 1 ≤ n)
    {D : X × Y → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : X × Y, D z = 1)
    {φ : X → Fin d → ℝ} (hφ_norm : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1)
    {label : Y → ℝ} (hlabel : ∀ b : Y, |label b| ≤ 1)
    {p D_dim lam δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD1' : 1 ≤ D_dim) (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hz_lt : ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) < 1) :
    1 - δ ≤ ∑ S : Fin n → X × Y,
      if popMean D (fun xy =>
          |kernelHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
              (fun i => label (S i).2) lam xy.1 -
            worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
          eq20Wrapper lam (((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim)) +
          8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
          8 / Real.sqrt (n : ℝ) +
          6 * Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ)))
      then iidPMF n D S else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_pos : 0 < D_dim := by linarith
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpeel := peeled_rkhs_generalization_bound hn hD0 hD1
    (depolFeatureMap_norm_le_one φ hp0 hp1 hD1' hφ_norm) hδ0 hδ1
    (le_max_left 1 ⌈Real.sqrt ((n : ℝ) / (4 * lam))⌉₊)
  refine le_trans hpeel (Finset.sum_le_sum fun S _ => ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    have hpt := noisy_kernel_pointwise_bound hn hφ_norm hlabel hp0 hp1 hD1' hlam hz_lt S h1
    have hsum_y : |∑ i : Fin n, label (S i).2| ≤ (n : ℝ) := by
      calc |∑ i : Fin n, label (S i).2|
          ≤ ∑ i : Fin n, |label (S i).2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hlabel (S i).2
        _ = (n : ℝ) := by simp
    have hterm_le :
        (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) *
          |∑ i : Fin n, label (S i).2| ≤
        8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) := by
      have hden_pos : 0 < D_dim * lam + (n : ℝ) := by positivity
      calc (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) *
            |∑ i : Fin n, label (S i).2|
          ≤ (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_y (by positivity)
        _ = 8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) := by
            rw [Real.sqrt_mul hD_pos.le]
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            field_simp [hrt_pos.ne', hden_pos.ne']
            nlinarith
    linarith
  · exact iidPMF_nonneg hD0 S
  · exact le_rfl

/-- End-to-end unconditional **Corollary III.4** (balanced labels `E[y] = 0`, repaired with `z < 1`
and `+ 8/√n` ceiling term). -/
private lemma corollary_III_4_core
    {X Y : Type*} [Fintype X] [Fintype Y] {n d : ℕ} (hn : 1 ≤ n)
    {D : X × Y → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : X × Y, D z = 1)
    {φ : X → Fin d → ℝ} (hφ_norm : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1)
    {label : Y → ℝ} (hlabel : ∀ b : Y, |label b| ≤ 1)
    (hbal : popMean D (fun xy => label xy.2) = 0)
    {p D_dim lam δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD1' : 1 ≤ D_dim) (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hz_lt : ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) < 1) :
    1 - δ ≤ ∑ S : Fin n → X × Y,
      if popMean D (fun xy =>
          |kernelHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
              (fun i => label (S i).2) lam xy.1 -
            worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
          eq20Wrapper lam (((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim)) +
          8 * Real.sqrt (2 * D_dim * Real.log (4 / δ)) / (D_dim * lam + (n : ℝ)) +
          8 / Real.sqrt (n : ℝ) +
          6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
      then iidPMF n D S else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_pos : 0 < D_dim := by linarith
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  have hlog4_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have h4_div : 4 / (δ / 2) = 8 / δ := by field_simp [hδ0.ne']; ring
  -- Event 1: peeled Rademacher at δ/2
  have hpeel := peeled_rkhs_generalization_bound hn hD0 hD1
    (depolFeatureMap_norm_le_one φ hp0 hp1 hD1' hφ_norm) hδ2_pos hδ2_lt1
    (le_max_left 1 ⌈Real.sqrt ((n : ℝ) / (4 * lam))⌉₊)
  -- Event 2: Hoeffding on ∑ y_i at δ/2
  set εy : ℝ := Real.sqrt (2 * (n : ℝ) * Real.log (4 / δ))
  have hV_eq : ∑ _i : Fin n, ((1 : ℝ) - (-1 : ℝ)) ^ 2 = 4 * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hhoeff := hoeffding_sum_bounded (n := n) hD0 hD1
    (X := fun (_ : Fin n) (z : X × Y) => label z.2)
    (a := fun _ => -1) (b := fun _ => 1)
    (fun _ z => abs_le.mp (hlabel z.2))
    (by rw [hV_eq]; positivity)
    (ε := εy) (Real.sqrt_nonneg _)
  have hexp_eq : Real.exp (-(2 * εy ^ 2 / ∑ _i : Fin n, ((1 : ℝ) - (-1 : ℝ)) ^ 2)) = δ / 4 := by
    rw [hV_eq, Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ) * Real.log (4 / δ))]
    have harg : -(2 * (2 * (n : ℝ) * Real.log (4 / δ)) / (4 * (n : ℝ))) = -Real.log (4 / δ) := by
      field_simp [hn_pos.ne']; norm_num
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0)]
    field_simp [hδ0.ne']
  rw [hexp_eq] at hhoeff
  -- Union bound over ¬Event1 and ¬Event2
  let E1 : (Fin n → X × Y) → Prop := fun S =>
    ∀ (w : Fin (d + 1) → ℝ) (c : ℝ),
      Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤ ((max 1 ⌈Real.sqrt ((n : ℝ) / (4 * lam))⌉₊ : ℕ) : ℝ) →
      |c| ≤ 1 →
      popMean D (fun z => |clipUnit (w ⬝ᵥ depolFeatureMap φ p D_dim z.1) - c|) ≤
        empMean S (fun z => |clipUnit (w ⬝ᵥ depolFeatureMap φ p D_dim z.1) - c|) +
        (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) +
        6 * Real.sqrt (Real.log (4 / (δ / 2)) / (2 * (n : ℝ)))
  let Goal : (Fin n → X × Y) → Prop := fun S =>
    popMean D (fun xy =>
        |kernelHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
            (fun i => label (S i).2) lam xy.1 -
          worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
      eq20Wrapper lam (((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim)) +
      8 * Real.sqrt (2 * D_dim * Real.log (4 / δ)) / (D_dim * lam + (n : ℝ)) +
      8 / Real.sqrt (n : ℝ) +
      6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
  have hbad_E1 : (∑ S : Fin n → X × Y, if ¬E1 S then iidPMF n D S else 0) ≤ δ / 2 := by
    have hpeel' : 1 - δ / 2 ≤ ∑ S : Fin n → X × Y, if E1 S then iidPMF n D S else 0 := hpeel
    have hcomp : (∑ S : Fin n → X × Y, if E1 S then iidPMF n D S else 0) +
        (∑ S : Fin n → X × Y, if ¬E1 S then iidPMF n D S else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ S, (if E1 S then iidPMF n D S else 0) +
          (if ¬E1 S then iidPMF n D S else 0) = iidPMF n D S := fun S => by split_ifs <;> ring
      simp_rw [h1]; exact iidPMF_sum_one n hD1
    linarith
  have hbad_Goal :
      (∑ S : Fin n → X × Y, if ¬Goal S then iidPMF n D S else 0) ≤
      (∑ S : Fin n → X × Y, if ¬E1 S then iidPMF n D S else 0) +
      (∑ S : Fin n → X × Y, if εy ≤ (∑ i : Fin n, label (S i).2) -
          ∑ _i : Fin n, popMean D (fun z => label z.2) then iidPMF n D S else 0) +
      (∑ S : Fin n → X × Y, if εy ≤ (∑ _i : Fin n, popMean D (fun z => label z.2)) -
          ∑ i : Fin n, label (S i).2 then iidPMF n D S else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hnn := iidPMF_nonneg hD0 S
    by_cases hg : Goal S
    · rw [ite_eq_right_iff.mpr fun h => absurd hg h]
      split_ifs <;> linarith
    · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
      by_cases h1 : E1 S
      · by_cases h2 : εy ≤ (∑ i : Fin n, label (S i).2) - ∑ _i : Fin n, popMean D (fun z => label z.2)
        · rw [ite_eq_right_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
          split_ifs <;> linarith
        · by_cases h3 : εy ≤ (∑ _i : Fin n, popMean D (fun z => label z.2)) - ∑ i : Fin n, label (S i).2
          · rw [ite_eq_right_iff.mpr fun h => absurd h1 h, ite_eq_right_iff.mpr fun h => absurd h h2,
              ite_eq_left_iff.mpr fun h => absurd h3 h]; linarith
          · exfalso; apply hg
            have hsum_abs : |∑ i : Fin n, label (S i).2| ≤ εy := by
              simp only [hbal, Finset.sum_const_zero, sub_zero, zero_sub] at h2 h3
              rw [abs_le]; constructor <;> linarith
            have hpt := noisy_kernel_pointwise_bound hn hφ_norm hlabel hp0 hp1 hD1' hlam hz_lt S h1
            rw [h4_div] at hpt
            have hden_pos : 0 < D_dim * lam + (n : ℝ) := by positivity
            have hterm_le :
                (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) *
                  |∑ i : Fin n, label (S i).2| ≤
                8 * Real.sqrt (2 * D_dim * Real.log (4 / δ)) / (D_dim * lam + (n : ℝ)) := by
              calc (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) *
                    |∑ i : Fin n, label (S i).2|
                  ≤ (8 * Real.sqrt D_dim / (Real.sqrt (n : ℝ) * (D_dim * lam + (n : ℝ)))) * εy :=
                    mul_le_mul_of_nonneg_left hsum_abs (by positivity)
                _ = 8 * Real.sqrt (2 * D_dim * Real.log (4 / δ)) / (D_dim * lam + (n : ℝ)) := by
                    dsimp only [εy]
                    have hr1 : Real.sqrt (2 * (n : ℝ) * Real.log (4 / δ)) =
                        Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.log (4 / δ)) := by
                      rw [show (2 : ℝ) * (n : ℝ) * Real.log (4 / δ) = (n : ℝ) * (2 * Real.log (4 / δ)) by ring,
                        Real.sqrt_mul hn_pos.le]
                    have hr2 : Real.sqrt (2 * D_dim * Real.log (4 / δ)) =
                        Real.sqrt D_dim * Real.sqrt (2 * Real.log (4 / δ)) := by
                      rw [show (2 : ℝ) * D_dim * Real.log (4 / δ) = D_dim * (2 * Real.log (4 / δ)) by ring,
                        Real.sqrt_mul hD_pos.le]
                    rw [hr1, hr2]
                    field_simp [hrt_pos.ne', hden_pos.ne']
            dsimp only [Goal]
            linarith
      · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
        split_ifs <;> linarith
  have hcomp : (∑ S : Fin n → X × Y, if Goal S then iidPMF n D S else 0) +
      (∑ S : Fin n → X × Y, if ¬Goal S then iidPMF n D S else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ S, (if Goal S then iidPMF n D S else 0) +
        (if ¬Goal S then iidPMF n D S else 0) = iidPMF n D S := fun S => by split_ifs <;> ring
    simp_rw [h1]; exact iidPMF_sum_one n hD1
  linarith [hhoeff.1, hhoeff.2]

/-- Matrix-level empirical deviation & RKHS norm perturbation bounds for finite-shot weights
`α = (Khat + λ I)⁻¹ y` evaluated against the genuine noisy Gram matrix `Kt`. -/
private lemma finiteshot_emp_and_norm_bounds
    {n : ℕ} (hn : 1 ≤ n) {D_dim lam : ℝ} (hD_pos : 0 < D_dim) (hlam : 0 < lam)
    {Kt Khat : Matrix (Fin n) (Fin n) ℝ}
    (hKt_herm : Kt.IsHermitian) (hKhat_herm : Khat.IsHermitian)
    (hpd : (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
    (ys : Fin n → ℝ) (hys : ∀ j : Fin n, |ys j| ≤ 1) :
    let A_inv := (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let α := A_inv *ᵥ ys
    let Δ := Kt - Khat
    let M := A_inv - worstRegInv n D_dim lam
    ((1 / (n : ℝ)) * ∑ k : Fin n, |clipUnit ((Kt *ᵥ α) k) - worstHypothesis D_dim lam ys| ≤
      lam * symSpectralNorm M + symSpectralNorm Δ * (1 / lam + symSpectralNorm M)) ∧
    (Real.sqrt (α ⬝ᵥ (Kt *ᵥ α)) ≤
      Real.sqrt ((n : ℝ) * ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
        symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2)) +
      Real.sqrt D_dim * (n : ℝ) / (D_dim * lam + (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  dsimp only
  set A_inv := (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
  set α := A_inv *ᵥ ys
  set Δ := Kt - Khat
  set M := A_inv - worstRegInv n D_dim lam
  have hAi_herm : A_inv.IsHermitian := hpd.inv.isHermitian
  have hBi_herm : (worstRegInv n D_dim lam).IsHermitian := worstRegInv_isHermitian n D_dim lam
  have hΔ_herm : Δ.IsHermitian := hKt_herm.sub hKhat_herm
  have hAi_norm_le : symSpectralNorm A_inv ≤ 1 / lam + symSpectralNorm M := by
    have hrew : A_inv = worstRegInv n D_dim lam + M := by dsimp only [M]; abel
    rw [hrew]
    have h1 := symSpectralNorm_add_le hn hBi_herm (hAi_herm.sub hBi_herm)
    have h2 := worstRegInv_spectralNorm_le hn hD_pos hlam
    linarith
  have hy_norm : ∑ j : Fin n, (ys j) ^ 2 ≤ (n : ℝ) := by
    calc ∑ j : Fin n, (ys j) ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; nlinarith [hys j, abs_nonneg (ys j)]
      _ = (n : ℝ) := by simp
  have hα_normSq : ∑ i : Fin n, (α i) ^ 2 ≤ (1 / lam + symSpectralNorm M) ^ 2 * (n : ℝ) := by
    have h1 := mulVec_normSq_le_symSpectralNorm hn hAi_herm ys
    have hsq : symSpectralNorm A_inv ^ 2 ≤ (1 / lam + symSpectralNorm M) ^ 2 :=
      pow_le_pow_left₀ (symSpectralNorm_nonneg _) hAi_norm_le 2
    calc ∑ i : Fin n, (α i) ^ 2
        ≤ symSpectralNorm A_inv ^ 2 * ∑ j : Fin n, (ys j) ^ 2 := h1
      _ ≤ (1 / lam + symSpectralNorm M) ^ 2 * (n : ℝ) :=
          mul_le_mul hsq hy_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  constructor
  · have hpt_k : ∀ k : Fin n,
        |clipUnit ((Kt *ᵥ α) k) - worstHypothesis D_dim lam ys| ≤
        |clipUnit (((Khat * A_inv) *ᵥ ys) k) - worstHypothesis D_dim lam ys| + |(Δ *ᵥ α) k| := by
      intro k
      have hk2 : (Kt *ᵥ α) k = ((Khat * A_inv) *ᵥ ys) k + (Δ *ᵥ α) k := by
        have hsum : Kt = Khat + Δ := by dsimp only [Δ]; abel
        rw [hsum, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec]
      rw [hk2]
      have htri := abs_sub_le (clipUnit (((Khat * A_inv) *ᵥ ys) k + (Δ *ᵥ α) k))
        (clipUnit (((Khat * A_inv) *ᵥ ys) k)) (worstHypothesis D_dim lam ys)
      have hlip := clipUnit_lipschitz (((Khat * A_inv) *ᵥ ys) k + (Δ *ᵥ α) k)
        (((Khat * A_inv) *ᵥ ys) k)
      have hsub : ((Khat * A_inv) *ᵥ ys) k + (Δ *ᵥ α) k - ((Khat * A_inv) *ᵥ ys) k = (Δ *ᵥ α) k := by ring
      rw [hsub] at hlip
      linarith
    have hpart1 := emp_diff_le_lam_mul_resolvent hn hD_pos hlam hpd ys hys
    have hpart2 : (1 / (n : ℝ)) * ∑ k : Fin n, |(Δ *ᵥ α) k| ≤
        symSpectralNorm Δ * (1 / lam + symSpectralNorm M) := by
      have hl1_l2 : (∑ k : Fin n, |(Δ *ᵥ α) k|) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, (Δ *ᵥ α) k ^ 2 := by
        simpa [sq_abs] using cauchy_schwarz_fin (fun _ : Fin n => (1 : ℝ)) (fun k => |(Δ *ᵥ α) k|)
      have hΔα := mulVec_normSq_le_symSpectralNorm hn hΔ_herm α
      have hsq : (∑ k : Fin n, |(Δ *ᵥ α) k|) ^ 2 ≤
          ((n : ℝ) * symSpectralNorm Δ * (1 / lam + symSpectralNorm M)) ^ 2 := by
        calc (∑ k : Fin n, |(Δ *ᵥ α) k|) ^ 2
            ≤ (n : ℝ) * ∑ k : Fin n, (Δ *ᵥ α) k ^ 2 := hl1_l2
          _ ≤ (n : ℝ) * (symSpectralNorm Δ ^ 2 * ∑ i : Fin n, (α i) ^ 2) :=
              mul_le_mul_of_nonneg_left hΔα hn_pos.le
          _ ≤ (n : ℝ) * (symSpectralNorm Δ ^ 2 * ((1 / lam + symSpectralNorm M) ^ 2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_normSq (sq_nonneg _)) hn_pos.le
          _ = ((n : ℝ) * symSpectralNorm Δ * (1 / lam + symSpectralNorm M)) ^ 2 := by ring
      have hnn1 : 0 ≤ ∑ k : Fin n, |(Δ *ᵥ α) k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ (n : ℝ) * symSpectralNorm Δ * (1 / lam + symSpectralNorm M) :=
        mul_nonneg (mul_nonneg hn_pos.le (symSpectralNorm_nonneg Δ))
          (add_nonneg (by positivity) (symSpectralNorm_nonneg M))
      have hsum_le : ∑ k : Fin n, |(Δ *ᵥ α) k| ≤
          (n : ℝ) * symSpectralNorm Δ * (1 / lam + symSpectralNorm M) := by nlinarith
      calc (1 / (n : ℝ)) * ∑ k : Fin n, |(Δ *ᵥ α) k|
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * symSpectralNorm Δ * (1 / lam + symSpectralNorm M)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = symSpectralNorm Δ * (1 / lam + symSpectralNorm M) := by field_simp [hn_pos.ne']
    have hsum_le :
        (1 / (n : ℝ)) * ∑ k : Fin n, |clipUnit ((Kt *ᵥ α) k) - worstHypothesis D_dim lam ys| ≤
        (1 / (n : ℝ)) * ∑ k : Fin n, |clipUnit (((Khat * A_inv) *ᵥ ys) k) - worstHypothesis D_dim lam ys| +
        (1 / (n : ℝ)) * ∑ k : Fin n, |(Δ *ᵥ α) k| := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt_k k) (by positivity)
    linarith only [hsum_le, hpart1, hpart2]
  · have hα_Khat : α ⬝ᵥ (Khat *ᵥ α) = ys ⬝ᵥ ((A_inv * Khat * A_inv) *ᵥ ys) := by
      have hvecMul : ys ᵥ* A_inv = α := by
        ext i; simp only [α, Matrix.vecMul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hAi_herm.eq i) j
        simp only [Matrix.conjTranspose_apply, star_trivial] at hij
        rw [hij, mul_comm]
      symm
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvecMul,
        ← Matrix.mulVec_mulVec]
    have hα_Δ_le : α ⬝ᵥ (Δ *ᵥ α) ≤
        (n : ℝ) * symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2 := by
      have hcs := abs_dotProduct_le_sqrt_mul α (Δ *ᵥ α)
      have hΔα := mulVec_normSq_le_symSpectralNorm hn hΔ_herm α
      have hrt_Δα : Real.sqrt (∑ i : Fin n, (Δ *ᵥ α) i ^ 2) ≤
          symSpectralNorm Δ * Real.sqrt (∑ i : Fin n, (α i) ^ 2) := by
        calc Real.sqrt (∑ i : Fin n, (Δ *ᵥ α) i ^ 2)
            ≤ Real.sqrt (symSpectralNorm Δ ^ 2 * ∑ i : Fin n, (α i) ^ 2) := Real.sqrt_le_sqrt hΔα
          _ = symSpectralNorm Δ * Real.sqrt (∑ i : Fin n, (α i) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (symSpectralNorm_nonneg Δ)]
      have hα_nn : 0 ≤ ∑ i : Fin n, (α i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc α ⬝ᵥ (Δ *ᵥ α)
          ≤ |α ⬝ᵥ (Δ *ᵥ α)| := le_abs_self _
        _ ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2) * Real.sqrt (∑ i : Fin n, (Δ *ᵥ α) i ^ 2) := hcs
        _ ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2) * (symSpectralNorm Δ * Real.sqrt (∑ i : Fin n, (α i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hrt_Δα (Real.sqrt_nonneg _)
        _ = symSpectralNorm Δ * (Real.sqrt (∑ i : Fin n, (α i) ^ 2)) ^ 2 := by ring
        _ = symSpectralNorm Δ * ∑ i : Fin n, (α i) ^ 2 := by rw [Real.sq_sqrt hα_nn]
        _ ≤ symSpectralNorm Δ * ((1 / lam + symSpectralNorm M) ^ 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hα_normSq (symSpectralNorm_nonneg Δ)
        _ = (n : ℝ) * symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2 := by ring
    have hqf_diff := appendixB_rkhs_quad_diff_bound hn hD_pos hlam hpd ys hys
    have hworst_qf := worst_rkhs_quad_eq (n := n) hD_pos hlam ys
    have hsplit_qf : α ⬝ᵥ (Kt *ᵥ α) = α ⬝ᵥ (Khat *ᵥ α) + α ⬝ᵥ (Δ *ᵥ α) := by
      have hsum : Kt = Khat + Δ := by dsimp only [Δ]; abel
      rw [hsum, Matrix.add_mulVec, dotProduct_add]
    have hsum_y : |∑ i : Fin n, ys i| ≤ (n : ℝ) := by
      calc |∑ i : Fin n, ys i| ≤ ∑ i : Fin n, |ys i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hys i
        _ = (n : ℝ) := by simp
    have hle_sum : α ⬝ᵥ (Kt *ᵥ α) ≤
        (n : ℝ) * ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
          symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2) +
        (D_dim / (D_dim * lam + (n : ℝ)) ^ 2) * (∑ i : Fin n, ys i) ^ 2 := by
      rw [hsplit_qf, hα_Khat]
      have h1 := (abs_le.mp hqf_diff).2
      rw [hworst_qf] at h1
      linarith only [h1, hα_Δ_le]
    have hnn1 : 0 ≤ (n : ℝ) * ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
        symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2) := by
      have hM0 := symSpectralNorm_nonneg M
      have hΔ0 := symSpectralNorm_nonneg Δ
      exact mul_nonneg hn_pos.le
        (add_nonneg (mul_nonneg (by nlinarith) hM0) (mul_nonneg hΔ0 (sq_nonneg _)))
    have hrt1 := le_trans (Real.sqrt_le_sqrt hle_sum)
      (sqrt_add_le_sqrt_add_sqrt hnn1 (by positivity))
    have hden_pos : 0 < D_dim * lam + (n : ℝ) := by positivity
    have hrt_second :
        Real.sqrt ((D_dim / (D_dim * lam + (n : ℝ)) ^ 2) * (∑ i : Fin n, ys i) ^ 2) ≤
        Real.sqrt D_dim * (n : ℝ) / (D_dim * lam + (n : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div hD_pos.le,
        Real.sqrt_sq hden_pos.le, Real.sqrt_sq_eq_abs]
      calc (Real.sqrt D_dim / (D_dim * lam + (n : ℝ))) * |∑ i : Fin n, ys i|
          ≤ (Real.sqrt D_dim / (D_dim * lam + (n : ℝ))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_y (by positivity)
        _ = Real.sqrt D_dim * (n : ℝ) / (D_dim * lam + (n : ℝ)) := by ring
    linarith only [hrt1, hrt_second]

/-- Sample-and-shot deterministic reduction for **Theorem III.5** on the genuine noisy RKHS `H_{K̃}`. -/
private lemma finiteshot_pointwise_bound
    {X Y : Type*} [Fintype X] [Fintype Y] {n d m : ℕ} (hn : 1 ≤ n)
    {D : X × Y → ℝ} {φ : X → Fin d → ℝ}
    (hφ_norm : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1)
    {label : Y → ℝ} (hlabel : ∀ b : Y, |label b| ≤ 1)
    {p D_dim lam δ eps_bd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD1 : 1 ≤ D_dim) (hlam : 0 < lam)
    (heps0 : 0 ≤ eps_bd)
    (hz_lt : ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + eps_bd / lam < 1)
    (S : Fin n → X × Y) (ω : SymPair n × Fin m → Bool)
    (hgen : ∀ (w : Fin (d + 1) → ℝ) (c : ℝ),
      Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤ ((max 1 ⌈2 * (n : ℝ) / lam⌉₊ : ℕ) : ℝ) →
      |c| ≤ 1 →
      popMean D (fun z => |clipUnit (w ⬝ᵥ depolFeatureMap φ p D_dim z.1) - c|) ≤
        empMean S (fun z => |clipUnit (w ⬝ᵥ depolFeatureMap φ p D_dim z.1) - c|) +
        (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) +
        6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ))))
    (hE1 : (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        gramMatrix (depolFeatureMap φ p D_dim) (fun i => (S i).1)).PosSemidef)
    (hconc : symSpectralNorm (empKernelMat m ω -
        gramMatrix (depolFeatureMap φ p D_dim) (fun i => (S i).1)) ≤ eps_bd) :
    let xs : Fin n → X := fun i => (S i).1
    let ys : Fin n → ℝ := fun i => label (S i).2
    let z_shot : ℝ := eps_bd / lam
    let z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + z_shot
    (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
    popMean D (fun xy =>
      |finiteShotHypothesis (depolFeatureMap φ p D_dim) xs ys lam (empKernelMat m ω) xy.1 -
        worstHypothesis D_dim lam ys|) ≤
      ((z + z_shot) + 8 * Real.sqrt ((z + z_shot) / lam)) / (1 - z) +
      8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
      8 / Real.sqrt (n : ℝ) +
      6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_pos : 0 < D_dim := by linarith
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  dsimp only
  set φt := depolFeatureMap φ p D_dim
  set xs : Fin n → X := fun i => (S i).1
  set ys : Fin n → ℝ := fun i => label (S i).2
  set K := gramMatrix φ xs
  set Kt := gramMatrix φt xs
  set Khat := empKernelMat m ω
  set α := (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ys
  set w := rkhsWeight φt xs α
  set c := worstHypothesis D_dim lam ys
  set z_shot : ℝ := eps_bd / lam
  set z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + z_shot
  have hys : ∀ j : Fin n, |ys j| ≤ 1 := fun j => hlabel (S j).2
  have hK_psd : K.PosSemidef := gramMatrix_posSemidef φ xs
  have hK_diag : ∀ i : Fin n, K i i ≤ 1 := fun i => hφ_norm (xs i)
  have hKt_psd : Kt.PosSemidef := gramMatrix_posSemidef φt xs
  have hKt_diag : ∀ i : Fin n, Kt i i ≤ 1 := fun i =>
    depolFeatureMap_norm_le_one φ hp0 hp1 hD1 hφ_norm (xs i)
  have hKt_eq : Kt = (1 - p) • K + (p / D_dim) • onesMat n :=
    gramMatrix_depol_eq φ hp0 hp1 hD_pos xs
  have hpd : (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    finiteShot_posDef_of_lemmaE1 hlam hKt_psd ω hE1
  refine ⟨hpd, ?_⟩
  set Δ := Kt - Khat
  set M := (Khat + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - worstRegInv n D_dim lam
  have hΔ_herm : Δ.IsHermitian := hKt_psd.isHermitian.sub (empKernelMat_isHermitian m ω)
  have hΔ_norm : symSpectralNorm Δ ≤ eps_bd := by
    have hneg : Δ = -(Khat - Kt) := by dsimp only [Δ]; abel
    rw [hneg, symSpectralNorm_neg hn ((empKernelMat_isHermitian m ω).sub hKt_psd.isHermitian)]
    exact hconc
  have hM_norm_le : symSpectralNorm M ≤ (z / lam) / (1 - z) := by
    have htri : symSpectralNorm ((1 / D_dim) • onesMat n - Khat) ≤ lam * z := by
      have hsplit : (1 / D_dim) • onesMat n - Khat = ((1 / D_dim) • onesMat n - Kt) + Δ := by
        dsimp only [Δ]; abel
      rw [hsplit]
      have h1 := symSpectralNorm_add_le hn
        (((onesMat_isHermitian n).smul (IsSelfAdjoint.all (1 / D_dim))).sub hKt_psd.isHermitian) hΔ_herm
      have h2 := depol_worst_spectralNorm_le hn hp0 hp1 hD_pos hK_psd hK_diag hKt_eq
      have hrew : (n : ℝ) * (1 - p) * (1 + 1 / D_dim) + eps_bd = lam * z := by
        dsimp only [z, z_shot]; field_simp [hlam.ne']
      linarith only [h1, h2, hΔ_norm, hrew]
    exact resolvent_diff_bound_of_norm_bound hn hD_pos hlam (by positivity) hz_lt hpd htri
  have hw_sq_eq : ∑ a : Fin (d + 1), (w a) ^ 2 = α ⬝ᵥ (Kt *ᵥ α) := rkhsWeight_normSq_eq φt xs α
  have hw_bound : Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤
      ((max 1 ⌈2 * (n : ℝ) / lam⌉₊ : ℕ) : ℝ) := by
    have h1 := rkhs_finiteshot_normSq_le hn hlam hKt_psd hKt_diag hE1 ys hys
    have hrt : Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤ 2 * (n : ℝ) / lam := by
      rw [hw_sq_eq]
      calc Real.sqrt (α ⬝ᵥ (Kt *ᵥ α)) ≤ Real.sqrt ((2 * (n : ℝ) / lam) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * (n : ℝ) / lam := Real.sqrt_sq (by positivity)
    exact le_trans hrt (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _))
  have hc_abs : |c| ≤ 1 := by
    have h1 := sherman_morrison_worst_hypothesis_and_balanced_labels.2.2.1 D_dim lam ys hD_pos hlam hys
    have hden : 0 < D_dim * lam + (n : ℝ) := by positivity
    exact le_trans h1 (by rw [div_le_one hden]; nlinarith)
  have hG := hgen w c hw_bound hc_abs
  have hmat := finiteshot_emp_and_norm_bounds hn hD_pos hlam hKt_psd.isHermitian
    (empKernelMat_isHermitian m ω) hpd ys hys
  have hemp_le : empMean S (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) ≤
      lam * symSpectralNorm M + symSpectralNorm Δ * (1 / lam + symSpectralNorm M) := by
    have heq : empMean S (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) =
        (1 / (n : ℝ)) * ∑ k : Fin n, |clipUnit ((Kt *ᵥ α) k) - c| := by
      unfold empMean; congr 1
      refine Finset.sum_congr rfl fun k _ => by
        simpa [xs] using congrArg (fun t => |clipUnit t - c|) (rkhsWeight_dot_train φt xs α k)
    rw [heq]; exact hmat.1
  have h8_bound :
      (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) ≤
      8 * Real.sqrt ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
        symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2) +
      8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
      8 / Real.sqrt (n : ℝ) := by
    have hceil_le := ceil_max_one_le_add_one (Real.sqrt_nonneg (∑ a : Fin (d + 1), (w a) ^ 2))
    have hw_norm_le : Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤
        Real.sqrt ((n : ℝ) * ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
          symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2)) +
        Real.sqrt D_dim * (n : ℝ) / (D_dim * lam + (n : ℝ)) := by
      rw [hw_sq_eq]; exact hmat.2
    have htot : (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) ≤
        Real.sqrt ((n : ℝ) * ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
          symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2)) +
        Real.sqrt D_dim * (n : ℝ) / (D_dim * lam + (n : ℝ)) + 1 := by
      linarith only [hceil_le, hw_norm_le]
    have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 8 / Real.sqrt (n : ℝ))
    rw [mul_add, mul_add, mul_one] at h1
    have hsqrt_n :
        (8 / Real.sqrt (n : ℝ)) * Real.sqrt ((n : ℝ) * ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
          symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2)) =
        8 * Real.sqrt ((1 + lam * symSpectralNorm M) * symSpectralNorm M +
          symSpectralNorm Δ * (1 / lam + symSpectralNorm M) ^ 2) := by
      rw [Real.sqrt_mul hn_pos.le]; field_simp [hrt_pos.ne']
    have hden_pos : 0 < D_dim * lam + (n : ℝ) := by positivity
    have hrew_D :
        (8 / Real.sqrt (n : ℝ)) * (Real.sqrt D_dim * (n : ℝ) / (D_dim * lam + (n : ℝ))) =
        8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) := by
      rw [Real.sqrt_mul hD_pos.le]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hrt_pos.ne', hden_pos.ne']; nlinarith
    rw [hsqrt_n, hrew_D] at h1
    exact h1
  have hwrap := finiteshot_wrapper_of_resolvent_bound (eps := symSpectralNorm Δ)
    hlam (by positivity : 0 ≤ z) hz_lt
    (by positivity : 0 ≤ z_shot) (symSpectralNorm_nonneg M) hM_norm_le
    (by dsimp only [z_shot]; rw [mul_div_cancel₀ _ hlam.ne']; exact hΔ_norm)
  have hpop_eq :
      popMean D (fun xy => |finiteShotHypothesis φt xs ys lam Khat xy.1 - c|) =
      popMean D (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) := rfl
  rw [hpop_eq]
  linarith only [hG, hemp_le, h8_bound, hwrap]

/-- Joint-distribution **Theorem III.5** parameterized by any shot spectral-concentration bound
`(eps_bd, hconc_tail)` — instantiated below for BOTH Eq. (24)'s Frobenius+Hoeffding scaling AND
the sharper Matrix-Hoeffding scaling. -/
private lemma theorem_III_5_parametric
    {X Y : Type*} [Fintype X] [Fintype Y] {n d m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {D : X × Y → ℝ} (hD0 : ∀ z, 0 ≤ D z) (hD1 : ∑ z : X × Y, D z = 1)
    {φ : X → Fin d → ℝ} (hφ01 : ∀ x x' : X, 0 ≤ φ x ⬝ᵥ φ x' ∧ φ x ⬝ᵥ φ x' ≤ 1)
    {label : Y → ℝ} (hlabel : ∀ b : Y, |label b| ≤ 1)
    {p D_dim lam δ eps_bd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD1' : 1 ≤ D_dim) (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (heps0 : 0 ≤ eps_bd)
    (hz_lt : ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + eps_bd / lam < 1)
    (hconc_tail : ∀ S : Fin n → X × Y,
      (∑ ω : SymPair n × Fin m → Bool,
        if eps_bd ≤ symSpectralNorm (empKernelMat m ω -
            gramMatrix (depolFeatureMap φ p D_dim) (fun i => (S i).1))
        then finiteShotPMF (gramMatrix (depolFeatureMap φ p D_dim) (fun i => (S i).1)) m ω
        else 0) ≤ δ / 2) :
    let z_shot : ℝ := eps_bd / lam
    let z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + z_shot
    1 - δ - (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) ≤
      ∑ S : Fin n → X × Y, ∑ ω : SymPair n × Fin m → Bool,
        if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
           popMean D (fun xy =>
              |finiteShotHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
                  (fun i => label (S i).2) lam (empKernelMat m ω) xy.1 -
                worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
            ((z + z_shot) + 8 * Real.sqrt ((z + z_shot) / lam)) / (1 - z) +
            8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
            8 / Real.sqrt (n : ℝ) +
            6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
        then iidPMF n D S *
          finiteShotPMF (gramMatrix (depolFeatureMap φ p D_dim) (fun i => (S i).1)) m ω
        else 0 := by
  have hD_pos : 0 < D_dim := by linarith
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  have h4_div : 4 / (δ / 2) = 8 / δ := by field_simp [hδ0.ne']; ring
  have hφ_norm : ∀ x : X, φ x ⬝ᵥ φ x ≤ 1 := fun x => (hφ01 x x).2
  set φt := depolFeatureMap φ p D_dim
  have hKt01 : ∀ (S : Fin n → X × Y) (i j : Fin n),
      0 ≤ gramMatrix φt (fun k => (S k).1) i j ∧ gramMatrix φt (fun k => (S k).1) i j ≤ 1 := by
    intro S i j
    simp only [gramMatrix, Matrix.of_apply]
    rw [depolFeatureMap_dot φ hp0 hp1 hD_pos]
    unfold depolKernel
    have h01 := hφ01 (S i).1 (S j).1
    have hpD : p / D_dim ≤ p := div_le_self hp0 hD1'
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) h01.1) (div_nonneg hp0 hD_pos.le)
    · nlinarith
  have hshot_sum1 : ∀ S : Fin n → X × Y,
      ∑ ω : SymPair n × Fin m → Bool, finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω = 1 :=
    fun S => prodPMF_sum_one (fun _ => by simp)
  -- Peeling bound on S at δ / 2
  have hpeel := peeled_rkhs_generalization_bound hn hD0 hD1
    (depolFeatureMap_norm_le_one φ hp0 hp1 hD1' hφ_norm) hδ2_pos hδ2_lt1
    (le_max_left 1 ⌈2 * (n : ℝ) / lam⌉₊)
  rw [h4_div] at hpeel
  dsimp only
  set z_shot : ℝ := eps_bd / lam
  set z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + z_shot
  let GoodS : (Fin n → X × Y) → Prop := fun S =>
    ∀ (w : Fin (d + 1) → ℝ) (c : ℝ),
      Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2) ≤ ((max 1 ⌈2 * (n : ℝ) / lam⌉₊ : ℕ) : ℝ) →
      |c| ≤ 1 →
      popMean D (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) ≤
        empMean S (fun xy => |clipUnit (w ⬝ᵥ φt xy.1) - c|) +
        (8 / Real.sqrt (n : ℝ)) * (max 1 ⌈Real.sqrt (∑ a : Fin (d + 1), (w a) ^ 2)⌉₊ : ℝ) +
        6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
  let Goal : (Fin n → X × Y) → (SymPair n × Fin m → Bool) → Prop := fun S ω =>
    (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
    popMean D (fun xy =>
        |finiteShotHypothesis φt (fun i => (S i).1) (fun i => label (S i).2) lam
            (empKernelMat m ω) xy.1 -
          worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
      ((z + z_shot) + 8 * Real.sqrt ((z + z_shot) / lam)) / (1 - z) +
      8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
      8 / Real.sqrt (n : ℝ) +
      6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
  -- For each S, conditional failure probability over shots when GoodS S holds
  have hcond_bad : ∀ S : Fin n → X × Y, GoodS S →
      (∑ ω : SymPair n × Fin m → Bool,
        if ¬Goal S ω then finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) ≤
      δ / 2 + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) := by
    intro S hGS
    set Kt := gramMatrix φt (fun k => (S k).1)
    have hE1_prob := (finiteShot_matrix_hoeffding_bounds hn hm (gramMatrix_posSemidef φt _).isHermitian
      (hKt01 S)).1 lam hlam
    have hE1_bad :
        (∑ ω : SymPair n × Fin m → Bool,
          if ¬(empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Kt).PosSemidef
          then finiteShotPMF Kt m ω else 0) ≤
        (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) := by
      have hcomp :
          (∑ ω : SymPair n × Fin m → Bool,
            if (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Kt).PosSemidef
            then finiteShotPMF Kt m ω else 0) +
          (∑ ω : SymPair n × Fin m → Bool,
            if ¬(empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Kt).PosSemidef
            then finiteShotPMF Kt m ω else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ ω,
            (if (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Kt).PosSemidef
              then finiteShotPMF Kt m ω else 0) +
            (if ¬(empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Kt).PosSemidef
              then finiteShotPMF Kt m ω else 0) = finiteShotPMF Kt m ω := fun _ => by split_ifs <;> ring
        simp_rw [h1]; exact hshot_sum1 S
      linarith
    have hsplit :
        (∑ ω : SymPair n × Fin m → Bool,
          if ¬Goal S ω then finiteShotPMF Kt m ω else 0) ≤
        (∑ ω : SymPair n × Fin m → Bool,
          if eps_bd ≤ symSpectralNorm (empKernelMat m ω - Kt)
          then finiteShotPMF Kt m ω else 0) +
        (∑ ω : SymPair n × Fin m → Bool,
          if ¬(empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Kt).PosSemidef
          then finiteShotPMF Kt m ω else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := finiteShotPMF_nonneg (hKt01 S) m ω
      by_cases hg : Goal S ω
      · rw [ite_eq_right_iff.mpr fun h => absurd hg h]
        split_ifs <;> linarith
      · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
        by_cases hc : eps_bd ≤ symSpectralNorm (empKernelMat m ω - Kt)
        · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
          split_ifs <;> linarith
        · by_cases he : (empKernelMat m ω + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Kt).PosSemidef
          · exfalso; apply hg
            exact finiteshot_pointwise_bound hn hφ_norm hlabel hp0 hp1 hD1' hlam heps0 hz_lt S ω
              hGS he (le_of_not_ge hc)
          · rw [ite_eq_right_iff.mpr fun h => absurd h hc,
              ite_eq_left_iff.mpr fun h => absurd he h, zero_add]
    linarith [hconc_tail S, hE1_bad]
  -- Integrate over S
  have hbad_S : (∑ S : Fin n → X × Y, if ¬GoodS S then iidPMF n D S else 0) ≤ δ / 2 := by
    have hcomp : (∑ S : Fin n → X × Y, if GoodS S then iidPMF n D S else 0) +
        (∑ S : Fin n → X × Y, if ¬GoodS S then iidPMF n D S else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ S, (if GoodS S then iidPMF n D S else 0) +
          (if ¬GoodS S then iidPMF n D S else 0) = iidPMF n D S := fun S => by split_ifs <;> ring
      simp_rw [h1]; exact iidPMF_sum_one n hD1
    linarith
  have hjoint_bad :
      (∑ S : Fin n → X × Y, ∑ ω : SymPair n × Fin m → Bool,
        if ¬Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) ≤
      δ + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) := by
    have hperS : ∀ S : Fin n → X × Y,
        (∑ ω : SymPair n × Fin m → Bool,
          if ¬Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) ≤
        (if ¬GoodS S then iidPMF n D S else 0) +
        iidPMF n D S * (δ / 2 + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ))))) := by
      intro S
      have hpull :
          (∑ ω : SymPair n × Fin m → Bool,
            if ¬Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) =
          iidPMF n D S * ∑ ω : SymPair n × Fin m → Bool,
            if ¬Goal S ω then finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [hpull]
      have hS_nn := iidPMF_nonneg hD0 S
      by_cases hGS : GoodS S
      · rw [ite_eq_right_iff.mpr fun h => absurd hGS h, zero_add]
        exact mul_le_mul_of_nonneg_left (hcond_bad S hGS) hS_nn
      · rw [ite_eq_left_iff.mpr fun h => absurd hGS h]
        have hle1 : (∑ ω : SymPair n × Fin m → Bool,
            if ¬Goal S ω then finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) ≤ 1 := by
          calc (∑ ω : SymPair n × Fin m → Bool,
                if ¬Goal S ω then finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0)
              ≤ ∑ ω : SymPair n × Fin m → Bool,
                  finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω :=
                Finset.sum_le_sum fun ω _ => by
                  split_ifs
                  · exact finiteShotPMF_nonneg (hKt01 S) m ω
                  · exact le_rfl
            _ = 1 := hshot_sum1 S
        have h1 : iidPMF n D S * (∑ ω : SymPair n × Fin m → Bool,
            if ¬Goal S ω then finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) ≤
            iidPMF n D S := by
          calc iidPMF n D S * _ ≤ iidPMF n D S * 1 := mul_le_mul_of_nonneg_left hle1 hS_nn
            _ = iidPMF n D S := mul_one _
        have h2 : 0 ≤ iidPMF n D S * (δ / 2 + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ))))) :=
          mul_nonneg hS_nn (by positivity)
        linarith
    calc (∑ S : Fin n → X × Y, ∑ ω : SymPair n × Fin m → Bool,
            if ¬Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0)
        ≤ ∑ S : Fin n → X × Y,
            ((if ¬GoodS S then iidPMF n D S else 0) +
             iidPMF n D S * (δ / 2 + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))))) :=
          Finset.sum_le_sum fun S _ => hperS S
      _ = (∑ S : Fin n → X × Y, if ¬GoodS S then iidPMF n D S else 0) +
          (∑ S : Fin n → X × Y, iidPMF n D S) *
            (δ / 2 + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ))))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ δ / 2 + 1 * (δ / 2 + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ))))) := by
          rw [iidPMF_sum_one n hD1]; linarith
      _ = δ + (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) := by ring
  have hjoint_tot :
      (∑ S : Fin n → X × Y, ∑ ω : SymPair n × Fin m → Bool,
        if Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) +
      (∑ S : Fin n → X × Y, ∑ ω : SymPair n × Fin m → Bool,
        if ¬Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ S : Fin n → X × Y,
        (∑ ω : SymPair n × Fin m → Bool,
          if Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) +
        (∑ ω : SymPair n × Fin m → Bool,
          if ¬Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) =
        iidPMF n D S := fun S => by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ ω,
          (if Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) +
          (if ¬Goal S ω then iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω else 0) =
          iidPMF n D S * finiteShotPMF (gramMatrix φt (fun k => (S k).1)) m ω := fun _ => by split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum, hshot_sum1 S, mul_one]
    simp_rw [hinner]
    exact iidPMF_sum_one n hD1
  linarith

/-- **Theorem 5 (Complete End-to-End Unconditional Theorems III.1, Corollary III.4, Theorem III.5
& Finite-Shot Non-PSD Audit `e004`)**:
Closes `math.c002` completely from first principles with zero external hypotheses:
(i) **Theorem III.1 (Repaired with `z < 1` from `e001` & `+ 8 / √n` ceiling correction from `e003`)**:
    For any finite data distribution `D` over `X × Y`, bounded labels `|label b| ≤ 1`, unit-norm
    feature map `φ(x) ⬝ᵥ φ(x) ≤ 1`, depolarization rate `p ∈ [0, 1]`, Hilbert dimension `D_dim ≥ 1`,
    regularization `λ > 0`, and Neumann domain `z = (n / λ)(1 - p)(1 + 1 / D_dim) < 1`,
    with `iidPMF n D`-probability `≥ 1 - δ`:
    `E_D[|h̃(x) - h̄|] ≤ eq20Wrapper λ z + 8 √(D_dim n) / (D_dim λ + n) + 8 / √n + 6 √(log(4/δ) / (2n))`.
(ii) **Corollary III.4 (Balanced Labels `E_D[y] = 0`)**:
     Under balanced labels, with `iidPMF n D`-probability `≥ 1 - δ`, the second term sharpens to
     `8 √(2 D_dim log(4/δ)) / (D_dim λ + n)` (with `6 √(log(8/δ) / (2n))` and `+ 8 / √n`).
(iii) **Theorem III.5 (Joint Sample-and-Shot Bound in the Genuine Noisy RKHS `H_{K̃}`)**:
      Over the exact conditional joint law `iidPMF n D S * finiteShotPMF (K̃(S)) m ω`, with
      probability `≥ 1 - δ - n exp(-λ² m / (4 n))`, `(K̂_m + λ I).PosDef` AND the expected
      deviation `E_D[|ĥ_{RKHS}(x) - h̄|]` obeys BOTH:
      - Paper Eq. (24) Frobenius+Hoeffding scaling `z_shot = (n / λ) √(log(4 n² / δ) / (2 m))`; AND
      - Sharper Matrix-Hoeffding scaling `z_shot = (1 / λ) √((n / m) log(4 n / δ))`
        (which removes a factor of `n` from the shot budget!).
(iv) **Confirmed Erratum `e004` Witness (Appendix E Non-PSD Finite-Shot Kernel Gap)**:
     For `n = 2, D = 16, p = 1, λ = 3, m = 1`, the realizable symmetric finite-shot sample
     `ω₀` (`K̂ = [[0, 1], [1, 0]]`, `K̃ = (1/16) J₂`, `y = [1, -1]`) satisfies Lemma E.1's event
     `K̂ + (λ/2) I ⪰ K̃ ⪰ 0` and `(K̂ + λ I).PosDef`, yet its formal RKHS quadratic form
     `yᵀ (K̂ + λ I)⁻¹ K̂ (K̂ + λ I)⁻¹ y = -1/2 < 0`, proving that Appendix E p. 17 cannot apply
     Lemma III.2 / Lemma B.1 directly to `K_h = K̂` and certifying why working in `H_{K̃}`
     (`finiteShotHypothesis`) is necessary for a sound Theorem III.5 proof. -/
theorem theorem_III_1_cor_III_4_and_thm_III_5_end_to_end :
    -- (i) Unconditional Theorem III.1 (repaired with z < 1 and + 8/√n)
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] {n d : ℕ}, 1 ≤ n →
      ∀ {D : X × Y → ℝ}, (∀ z, 0 ≤ D z) → (∑ z : X × Y, D z = 1) →
      ∀ {φ : X → Fin d → ℝ}, (∀ x : X, φ x ⬝ᵥ φ x ≤ 1) →
      ∀ {label : Y → ℝ}, (∀ b : Y, |label b| ≤ 1) →
      ∀ {p D_dim lam δ : ℝ}, 0 ≤ p → p ≤ 1 → 1 ≤ D_dim → 0 < lam → 0 < δ → δ < 1 →
      ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) < 1 →
      1 - δ ≤ ∑ S : Fin n → X × Y,
        if popMean D (fun xy =>
            |kernelHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
                (fun i => label (S i).2) lam xy.1 -
              worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
            eq20Wrapper lam (((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim)) +
            8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
            8 / Real.sqrt (n : ℝ) +
            6 * Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ)))
        then iidPMF n D S else 0) ∧
    -- (ii) Unconditional Corollary III.4 (balanced labels)
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] {n d : ℕ}, 1 ≤ n →
      ∀ {D : X × Y → ℝ}, (∀ z, 0 ≤ D z) → (∑ z : X × Y, D z = 1) →
      ∀ {φ : X → Fin d → ℝ}, (∀ x : X, φ x ⬝ᵥ φ x ≤ 1) →
      ∀ {label : Y → ℝ}, (∀ b : Y, |label b| ≤ 1) →
      popMean D (fun xy => label xy.2) = 0 →
      ∀ {p D_dim lam δ : ℝ}, 0 ≤ p → p ≤ 1 → 1 ≤ D_dim → 0 < lam → 0 < δ → δ < 1 →
      ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) < 1 →
      1 - δ ≤ ∑ S : Fin n → X × Y,
        if popMean D (fun xy =>
            |kernelHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
                (fun i => label (S i).2) lam xy.1 -
              worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
            eq20Wrapper lam (((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim)) +
            8 * Real.sqrt (2 * D_dim * Real.log (4 / δ)) / (D_dim * lam + (n : ℝ)) +
            8 / Real.sqrt (n : ℝ) +
            6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
        then iidPMF n D S else 0) ∧
    -- (iii-a) Unconditional Theorem III.5 (Eq. 24 Frobenius+Hoeffding shot scaling)
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] {n d m : ℕ}, 1 ≤ n → 1 ≤ m →
      ∀ {D : X × Y → ℝ}, (∀ z, 0 ≤ D z) → (∑ z : X × Y, D z = 1) →
      ∀ {φ : X → Fin d → ℝ}, (∀ x x' : X, 0 ≤ φ x ⬝ᵥ φ x' ∧ φ x ⬝ᵥ φ x' ≤ 1) →
      ∀ {label : Y → ℝ}, (∀ b : Y, |label b| ≤ 1) →
      ∀ {p D_dim lam δ : ℝ}, 0 ≤ p → p ≤ 1 → 1 ≤ D_dim → 0 < lam → 0 < δ → δ < 1 →
      let z_shot : ℝ := ((n : ℝ) / lam) * Real.sqrt (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * (m : ℝ)))
      let z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + z_shot
      z < 1 →
      1 - δ - (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) ≤
        ∑ S : Fin n → X × Y, ∑ ω : SymPair n × Fin m → Bool,
          if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
             popMean D (fun xy =>
                |finiteShotHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
                    (fun i => label (S i).2) lam (empKernelMat m ω) xy.1 -
                  worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
              ((z + z_shot) + 8 * Real.sqrt ((z + z_shot) / lam)) / (1 - z) +
              8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
              8 / Real.sqrt (n : ℝ) +
              6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
          then iidPMF n D S *
            finiteShotPMF (gramMatrix (depolFeatureMap φ p D_dim) (fun i => (S i).1)) m ω
          else 0) ∧
    -- (iii-b) Unconditional Theorem III.5 (sharper Matrix-Hoeffding shot scaling)
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] {n d m : ℕ}, 1 ≤ n → 1 ≤ m →
      ∀ {D : X × Y → ℝ}, (∀ z, 0 ≤ D z) → (∑ z : X × Y, D z = 1) →
      ∀ {φ : X → Fin d → ℝ}, (∀ x x' : X, 0 ≤ φ x ⬝ᵥ φ x' ∧ φ x ⬝ᵥ φ x' ≤ 1) →
      ∀ {label : Y → ℝ}, (∀ b : Y, |label b| ≤ 1) →
      ∀ {p D_dim lam δ : ℝ}, 0 ≤ p → p ≤ 1 → 1 ≤ D_dim → 0 < lam → 0 < δ → δ < 1 →
      let z_shot : ℝ := (1 / lam) * Real.sqrt (((n : ℝ) / (m : ℝ)) * Real.log (4 * (n : ℝ) / δ))
      let z : ℝ := ((n : ℝ) / lam) * (1 - p) * (1 + 1 / D_dim) + z_shot
      z < 1 →
      1 - δ - (n : ℝ) * Real.exp (-(lam ^ 2 * (m : ℝ) / (4 * (n : ℝ)))) ≤
        ∑ S : Fin n → X × Y, ∑ ω : SymPair n × Fin m → Bool,
          if (empKernelMat m ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
             popMean D (fun xy =>
                |finiteShotHypothesis (depolFeatureMap φ p D_dim) (fun i => (S i).1)
                    (fun i => label (S i).2) lam (empKernelMat m ω) xy.1 -
                  worstHypothesis D_dim lam (fun i => label (S i).2)|) ≤
              ((z + z_shot) + 8 * Real.sqrt ((z + z_shot) / lam)) / (1 - z) +
              8 * Real.sqrt (D_dim * (n : ℝ)) / (D_dim * lam + (n : ℝ)) +
              8 / Real.sqrt (n : ℝ) +
              6 * Real.sqrt (Real.log (8 / δ) / (2 * (n : ℝ)))
          then iidPMF n D S *
            finiteShotPMF (gramMatrix (depolFeatureMap φ p D_dim) (fun i => (S i).1)) m ω
          else 0) ∧
    -- (iv) Concrete counterexample witnessing Erratum e004 (Appendix E non-PSD K̂ gap)
    (let ω₀ : SymPair 2 × Fin 1 → Bool := fun r => decide (r.1.1.1 ≠ r.1.1.2)
     let Khat : Matrix (Fin 2) (Fin 2) ℝ := empKernelMat 1 ω₀
     let Ktilde : Matrix (Fin 2) (Fin 2) ℝ := (1 / 16 : ℝ) • onesMat 2
     let y : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
     (Khat + (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Ktilde).PosSemidef ∧
     (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
     y ⬝ᵥ (((Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Khat *
       (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) *ᵥ y) = -(1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y _ _ n d hn D hD0 hD1 φ hφ label hlabel p D_dim lam δ hp0 hp1 hD1' hlam hδ0 hδ1 hz
    exact theorem_III_1_core hn hD0 hD1 hφ hlabel hp0 hp1 hD1' hlam hδ0 hδ1 hz
  · intro X Y _ _ n d hn D hD0 hD1 φ hφ label hlabel hbal p D_dim lam δ hp0 hp1 hD1' hlam hδ0 hδ1 hz
    exact corollary_III_4_core hn hD0 hD1 hφ hlabel hbal hp0 hp1 hD1' hlam hδ0 hδ1 hz
  · intro X Y _ _ n d m hn hm D hD0 hD1 φ hφ01 label hlabel p D_dim lam δ hp0 hp1 hD1' hlam hδ0 hδ1
    dsimp only
    intro hz
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hD_pos : 0 < D_dim := by linarith
    have hlog_pos : 0 < Real.log (4 * (n : ℝ) ^ 2 / δ) :=
      Real.log_pos (by rw [one_lt_div hδ0]; nlinarith)
    set eps_bd : ℝ := (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * (m : ℝ)))
    have hz_rew : ((n : ℝ) / lam) * Real.sqrt (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * (m : ℝ))) =
        eps_bd / lam := by dsimp only [eps_bd]; ring
    have hres := theorem_III_5_parametric hn hm hD0 hD1 hφ01 hlabel hp0 hp1 hD1' hlam hδ0 hδ1
      (by positivity : 0 ≤ eps_bd) (by rwa [← hz_rew]) (fun S => by
        have hKt01 : ∀ i j : Fin n,
            0 ≤ gramMatrix (depolFeatureMap φ p D_dim) (fun k => (S k).1) i j ∧
            gramMatrix (depolFeatureMap φ p D_dim) (fun k => (S k).1) i j ≤ 1 := by
          intro i j; simp only [gramMatrix, Matrix.of_apply]
          rw [depolFeatureMap_dot φ hp0 hp1 hD_pos]; unfold depolKernel
          have h01 := hφ01 (S i).1 (S j).1
          have hpD : p / D_dim ≤ p := div_le_self hp0 hD1'
          exact ⟨add_nonneg (mul_nonneg (by linarith) h01.1) (div_nonneg hp0 hD_pos.le), by nlinarith⟩
        have htail := finiteShot_frob_spectral_tail hn hm
          (gramMatrix_posSemidef (depolFeatureMap φ p D_dim) (fun k => (S k).1)).isHermitian
          hKt01 (by positivity : 0 ≤ eps_bd)
        refine le_trans htail (le_of_eq ?_)
        have hsq : eps_bd ^ 2 = (n : ℝ) ^ 2 * (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * (m : ℝ))) := by
          dsimp only [eps_bd]
          rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))]
        rw [hsq]
        have harg : -(2 * (m : ℝ) * ((n : ℝ) ^ 2 * (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * (m : ℝ)))) /
            (n : ℝ) ^ 2) = -Real.log (4 * (n : ℝ) ^ 2 / δ) := by
          field_simp [hn_pos.ne', hm_pos.ne']
        rw [harg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0)]
        field_simp [hn_pos.ne', hδ0.ne']; ring)
    have hz_rew' : eps_bd / lam =
        ((n : ℝ) / lam) * Real.sqrt (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * (m : ℝ))) :=
      hz_rew.symm
    simpa only [hz_rew'] using hres
  · intro X Y _ _ n d m hn hm D hD0 hD1 φ hφ01 label hlabel p D_dim lam δ hp0 hp1 hD1' hlam hδ0 hδ1
    dsimp only
    intro hz
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hD_pos : 0 < D_dim := by linarith
    have hlog_pos : 0 < Real.log (4 * (n : ℝ) / δ) :=
      Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    set eps_bd : ℝ := Real.sqrt (((n : ℝ) / (m : ℝ)) * Real.log (4 * (n : ℝ) / δ))
    have hz_rew : (1 / lam) * Real.sqrt (((n : ℝ) / (m : ℝ)) * Real.log (4 * (n : ℝ) / δ)) =
        eps_bd / lam := by dsimp only [eps_bd]; ring
    have hres := theorem_III_5_parametric hn hm hD0 hD1 hφ01 hlabel hp0 hp1 hD1' hlam hδ0 hδ1
      (by positivity : 0 ≤ eps_bd) (by rwa [← hz_rew]) (fun S => by
        have hKt01 : ∀ i j : Fin n,
            0 ≤ gramMatrix (depolFeatureMap φ p D_dim) (fun k => (S k).1) i j ∧
            gramMatrix (depolFeatureMap φ p D_dim) (fun k => (S k).1) i j ≤ 1 := by
          intro i j; simp only [gramMatrix, Matrix.of_apply]
          rw [depolFeatureMap_dot φ hp0 hp1 hD_pos]; unfold depolKernel
          have h01 := hφ01 (S i).1 (S j).1
          have hpD : p / D_dim ≤ p := div_le_self hp0 hD1'
          exact ⟨add_nonneg (mul_nonneg (by linarith) h01.1) (div_nonneg hp0 hD_pos.le), by nlinarith⟩
        have htail := (finiteShot_matrix_hoeffding_bounds hn hm
          (gramMatrix_posSemidef (depolFeatureMap φ p D_dim) (fun k => (S k).1)).isHermitian
          hKt01).2 eps_bd (by positivity)
        refine le_trans htail (le_of_eq ?_)
        have hsq : eps_bd ^ 2 = ((n : ℝ) / (m : ℝ)) * Real.log (4 * (n : ℝ) / δ) := by
          dsimp only [eps_bd]; exact Real.sq_sqrt (by positivity)
        rw [hsq]
        have harg : -((m : ℝ) * (((n : ℝ) / (m : ℝ)) * Real.log (4 * (n : ℝ) / δ)) / (n : ℝ)) =
            -Real.log (4 * (n : ℝ) / δ) := by
          field_simp [hn_pos.ne', hm_pos.ne']
        rw [harg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0)]
        field_simp [hn_pos.ne', hδ0.ne']; ring)
    have hz_rew' : eps_bd / lam = (1 / lam) * Real.sqrt (((n : ℝ) / (m : ℝ)) * Real.log (4 * (n : ℝ) / δ)) :=
      hz_rew.symm
    simpa only [hz_rew'] using hres
  · -- Concrete 2×2 counterexample witnessing Erratum e004
    dsimp only
    set ω₀ : SymPair 2 × Fin 1 → Bool := fun r => decide (r.1.1.1 ≠ r.1.1.2)
    set Khat : Matrix (Fin 2) (Fin 2) ℝ := empKernelMat 1 ω₀
    set Ktilde : Matrix (Fin 2) (Fin 2) ℝ := (1 / 16 : ℝ) • onesMat 2
    set y : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    have hKhat_entry : ∀ i j : Fin 2, Khat i j = if i = j then 0 else 1 := by
      intro i j
      dsimp only [Khat]
      rw [empKernelMat_apply 1 ω₀ i j]
      fin_cases i <;> fin_cases j <;> simp [ω₀]
    have hKhat_herm : Khat.IsHermitian := empKernelMat_isHermitian 1 ω₀
    have hKtilde_herm : Ktilde.IsHermitian :=
      (onesMat_isHermitian 2).smul (IsSelfAdjoint.all (1 / 16 : ℝ))
    have hE1_psd : (Khat + (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Ktilde).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(hKhat_herm.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))).sub hKtilde_herm,
        fun v => ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hKhat_entry, Ktilde,
        onesMat, Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
    have hpd : (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hKhat_herm.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun v hv => ?_⟩
      have hne : v 0 ^ 2 + v 1 ^ 2 > 0 := by
        by_contra hle; push Not at hle
        have h0 : v 0 = 0 := by nlinarith
        have h1 : v 1 = 0 := by nlinarith
        apply hv; ext i; fin_cases i <;> assumption
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hKhat_entry]
      norm_num
      nlinarith [sq_nonneg (v 0 + v 1)]
    have hinv_y : (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ y = (1 / 2 : ℝ) • y := by
      have hmul_y : (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ((1 / 2 : ℝ) • y) = y := by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hKhat_entry, y] <;> norm_num
      have hleft := Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit)
      calc (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ y
          = (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
              ((Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ((1 / 2 : ℝ) • y)) := by
              rw [hmul_y]
        _ = (((Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
              (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ ((1 / 2 : ℝ) • y)) := by
              rw [Matrix.mulVec_mulVec]
        _ = (1 / 2 : ℝ) • y := by rw [hleft, Matrix.one_mulVec]
    refine ⟨hE1_psd, hpd, ?_⟩
    have hvecMul : y ᵥ* (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 2 : ℝ) • y := by
      have hAi_herm := hpd.inv.isHermitian
      ext i
      rw [← hinv_y]
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij := congrFun (congrFun hAi_herm.eq i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hij
      rw [hij, mul_comm]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvecMul,
      ← Matrix.mulVec_mulVec, hinv_y]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      hKhat_entry, y]
    norm_num

/-- Disjoint erratum witness for **Erratum `e001`** (Eqs. 20/22 Neumann-domain omission `z < 1`):
at `λ = 1, z = 2`, the printed upper-bound wrapper `(z + 8 √(z / λ)) / (1 - z)` is strictly negative. -/
theorem erratum_e001_eq20_neumann_domain_witness :
    eq20Wrapper 1 2 < 0 :=
  depolarized_kernel_resolvent_and_domain_audit.2.2.2

/-- Disjoint erratum witness for **Erratum `e002`** (Appendix E Lemma E.1 Eq. E4 diagonal factor-2 slip):
for `i = j`, `(E^{(ii)})²` has diagonal entry `4` rather than `2`. -/
theorem erratum_e002_eqE4_diagonal_factor2_witness {n : ℕ} (i : Fin n) :
    (symElemE i i * symElemE i i) i i = 4 ∧
    ((1 / 2 : ℝ) • (symElemE i i + symElemE i i)) i i = 2 :=
  ⟨(lemmaE1_diagonal_audit_and_shot_budgets.2.1 i).2.1,
   (lemmaE1_diagonal_audit_and_shot_budgets.2.1 i).2.2⟩

/-- Disjoint erratum witness for **Erratum `e003`** (Appendix B Eq. B23 dropped ceiling):
for `n = 1, D = 16, λ = 1, K_h = (1/16) J_1, y = (1)`, the true ceiling bound is `8` while
printed Eq. (B23) evaluates to `32 / 17 < 8`. -/
theorem erratum_e003_eqB23_ceiling_witness :
    let Kh : Matrix (Fin 1) (Fin 1) ℝ := (1 / 16 : ℝ) • onesMat 1
    let y : Fin 1 → ℝ := fun _ => 1
    let qf : ℝ := y ⬝ᵥ (((Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * Kh *
      (Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) *ᵥ y)
    let Mnorm : ℝ := symSpectralNorm
      ((Kh + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ - worstRegInv 1 16 1)
    Mnorm = 0 ∧
    qf = 16 / 289 ∧
    (8 / Real.sqrt 1) * (⌈Real.sqrt qf⌉₊ : ℝ) = 8 ∧
    8 * Real.sqrt ((1 + 1 * Mnorm) * Mnorm) + 8 * Real.sqrt (16 * 1) / (16 * 1 + 1) = 32 / 17 ∧
    8 * Real.sqrt ((1 + 1 * Mnorm) * Mnorm) + 8 * Real.sqrt (16 * 1) / (16 * 1 + 1) <
      (8 / Real.sqrt 1) * (⌈Real.sqrt qf⌉₊ : ℝ) :=
  appendixB_quadratic_bound_and_erratum_e003.2.2.2

/-- Disjoint erratum witness for **Erratum `e004`** (Appendix E p. 17 non-PSD `K̂` RKHS gap):
a concrete `2 × 2` single-shot matrix `K̂` satisfies Lemma E.1 and `K̂ + 3 I > 0` yet yields
`yᵀ (K̂ + 3 I)⁻¹ K̂ (K̂ + 3 I)⁻¹ y = -1/2 < 0`. -/
theorem erratum_e004_appE_nonpsd_finite_shot_witness :
    let ω₀ : SymPair 2 × Fin 1 → Bool := fun r => decide (r.1.1.1 ≠ r.1.1.2)
    let Khat : Matrix (Fin 2) (Fin 2) ℝ := empKernelMat 1 ω₀
    let Ktilde : Matrix (Fin 2) (Fin 2) ℝ := (1 / 16 : ℝ) • onesMat 2
    let y : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    (Khat + (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Ktilde).PosSemidef ∧
    (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
    y ⬝ᵥ (((Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Khat *
      (Khat + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) *ᵥ y) = -(1 / 2 : ℝ) :=
  theorem_III_1_cor_III_4_and_thm_III_5_end_to_end.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2

end QatlibQuantumMachineLearning.Papers.NoisyQKernel24
