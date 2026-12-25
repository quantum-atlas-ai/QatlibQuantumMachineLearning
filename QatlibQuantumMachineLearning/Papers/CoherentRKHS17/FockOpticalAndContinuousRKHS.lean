module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bosonic Fock-Space Optical Interferometry & Continuous-Measure Coherent-State RKHS (`CoherentRKHS17`)

First-principles infinite-dimensional formalization closing the remaining `circuit.c002` and
`math.c003` gaps of:
* Rupak Chatterjee and Ting Yu,
  "Generalized Coherent States, Reproducing Kernels, and Quantum Support Vector Machines",
  arXiv:1612.03713v2 (2017).

Covers:
1. **Infinite-dimensional bosonic Fock space, canonical coherent states, Weyl displacement `D(α)`,
   and 50-50 beam splitter `B₁₂` (Section III, Eqs. 34–39)**;
2. **Exact four-outcome optical photodetection POVM on Fock space reproducing the Gaussian radial
   kernel (Section III, Eqs. 40–54)**;
3. **Continuous-measure Bargmann–Fock resolution of the identity and reproducing kernel property
   over `(ℂ, d²α / π)` (Section V, p. 7)**;
4. **Infinite-dimensional continuous-measure Klauder–Gazeau generalized coherent-state RKHS,
   radial moment-condition instantiation, and infinite-rank Mercer PSD/sum/Schur closure
   (Sections IV–V, Eqs. 56–75)**;
5. **Active source-errata witnesses** for the Eq. (75) RHS complex-conjugation/argument-order
   defect and the Fig. 3 / Eq. (38) Schrödinger-picture displacement sign defect.
-/

set_option autoImplicit false

public section

namespace QatlibQuantumMachineLearning.Papers.CoherentRKHS17

open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal Topology
open Filter MeasureTheory

/-! ## Section 1: Bosonic Fock Space & Canonical Coherent States (Eqs. 34–37) -/

/-- Single-mode bosonic Fock space `ℓ²(ℕ, ℂ)`. -/
abbrev FockSpace : Type := lp (fun _ : ℕ => ℂ) 2

/-- Two-mode bosonic Fock space `ℓ²(ℕ × ℕ, ℂ)`. -/
abbrev TwoModeFockSpace : Type := lp (fun _ : ℕ × ℕ => ℂ) 2

/-- Single-mode Fock number basis state `|n⟩`. -/
@[expose] noncomputable def fockBasis (n : ℕ) : FockSpace := lp.single 2 n (1 : ℂ)

/-- Two-mode Fock number basis state `|m, n⟩`. -/
@[expose] noncomputable def twoModeBasis (m n : ℕ) : TwoModeFockSpace := lp.single 2 (m, n) (1 : ℂ)

private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]

private noncomputable def spanUnitIsometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) (hv : ‖v‖ = 1) : ℂ →ₗᵢ[ℂ] E where
  toFun c := c • v
  map_add' c₁ c₂ := add_smul c₁ c₂ v
  map_smul' a c := mul_smul a c v
  norm_map' c := by change ‖c • v‖ = ‖c‖; rw [norm_smul, hv, mul_one]

private lemma memℓp_two_iff {ι : Type*} (f : ι → ℂ) :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma fock_inner_eq_tsum (ψ φ : FockSpace) :
    ⟪ψ, φ⟫_ℂ = ∑' n : ℕ, starRingEnd ℂ (ψ n) * φ n := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp [mul_comm]

private lemma twoMode_inner_eq_tsum (Ψ Φ : TwoModeFockSpace) :
    ⟪Ψ, Φ⟫_ℂ = ∑' p : ℕ × ℕ, starRingEnd ℂ (Ψ p) * Φ p := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun p => ?_
  simp [mul_comm]

private lemma fockBasis_inner_right (n : ℕ) (ψ : FockSpace) :
    ⟪fockBasis n, ψ⟫_ℂ = ψ n := by
  unfold fockBasis
  rw [lp.inner_single_left]
  simp

private lemma fockBasis_inner_left (ψ : FockSpace) (n : ℕ) :
    ⟪ψ, fockBasis n⟫_ℂ = starRingEnd ℂ (ψ n) := by
  unfold fockBasis
  rw [lp.inner_single_right]
  simp

private lemma fockBasis_orthonormal : Orthonormal ℂ fockBasis := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [fockBasis_inner_right]
  unfold fockBasis
  rw [lp.coeFn_single]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

private lemma twoModeBasis_inner_right (m n : ℕ) (Ψ : TwoModeFockSpace) :
    ⟪twoModeBasis m n, Ψ⟫_ℂ = Ψ (m, n) := by
  unfold twoModeBasis
  rw [lp.inner_single_left]
  simp

private lemma fock_ext_inner {ψ φ : FockSpace}
    (h : ∀ n : ℕ, ⟪fockBasis n, ψ⟫_ℂ = ⟪fockBasis n, φ⟫_ℂ) : ψ = φ := by
  ext n
  simpa only [fockBasis_inner_right] using h n

private lemma twoMode_ext_inner {Ψ Φ : TwoModeFockSpace}
    (h : ∀ m n : ℕ, ⟪twoModeBasis m n, Ψ⟫_ℂ = ⟪twoModeBasis m n, Φ⟫_ℂ) : Ψ = Φ := by
  ext ⟨m, n⟩
  simpa only [twoModeBasis_inner_right] using h m n

private lemma fock_hasSum_basis (ψ : FockSpace) :
    HasSum (fun n : ℕ => ψ n • fockBasis n) ψ := by
  have horth : OrthogonalFamily ℂ (fun _ : ℕ => ℂ)
      (fun n => spanUnitIsometry (fockBasis n) (fockBasis_orthonormal.1 n)) := by
    intro m n hmn a b
    change ⟪a • fockBasis m, b • fockBasis n⟫_ℂ = 0
    simp [inner_smul_left, inner_smul_right, fockBasis_orthonormal.2 hmn]
  have hV : Summable (fun n : ℕ => ψ n • fockBasis n) := horth.summable_of_lp ψ
  have htsum : (∑' n : ℕ, ψ n • fockBasis n) = ψ := by
    apply fock_ext_inner
    intro k
    have hs : HasSum (fun n : ℕ => ⟪fockBasis k, ψ n • fockBasis n⟫_ℂ)
        ⟪fockBasis k, ∑' n : ℕ, ψ n • fockBasis n⟫_ℂ :=
      hV.hasSum.map (innerSL ℂ (fockBasis k)) (continuous_const.inner continuous_id)
    rw [← hs.tsum_eq, fockBasis_inner_right]
    rw [tsum_eq_single k]
    · simp [inner_smul_right, fockBasis]
    · intro n hnk
      simp [inner_smul_right, fockBasis_orthonormal.2 (Ne.symm hnk)]
  have hs := hV.hasSum
  rwa [htsum] at hs

private lemma fockTensor_memℓp (ψ φ : FockSpace) :
    Memℓp (fun p : ℕ × ℕ => ψ p.1 * φ p.2) 2 := by
  rw [memℓp_two_iff]
  have hψ : Summable (fun m : ℕ => ‖ψ m‖ ^ 2) := (memℓp_two_iff ψ).mp ψ.2
  have hφ : Summable (fun n : ℕ => ‖φ n‖ ^ 2) := (memℓp_two_iff φ).mp φ.2
  have hmul := hψ.mul_of_nonneg hφ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  refine hmul.congr fun p => ?_
  rw [norm_mul, mul_pow]

/-- Tensor product `|ψ⟩ ⊗ |φ⟩ ∈ TwoModeFockSpace` of two single-mode bosonic Fock states. -/
noncomputable def fockTensor (ψ φ : FockSpace) : TwoModeFockSpace :=
  ⟨fun p : ℕ × ℕ => ψ p.1 * φ p.2, fockTensor_memℓp ψ φ⟩

@[simp] private lemma fockTensor_apply (ψ φ : FockSpace) (p : ℕ × ℕ) :
    fockTensor ψ φ p = ψ p.1 * φ p.2 := rfl

private lemma fockTensor_inner (ψ₁ φ₁ ψ₂ φ₂ : FockSpace) :
    ⟪fockTensor ψ₁ φ₁, fockTensor ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  rw [twoMode_inner_eq_tsum, fock_inner_eq_tsum, fock_inner_eq_tsum]
  have h1 : Summable (fun m : ℕ => ‖starRingEnd ℂ (ψ₁ m) * ψ₂ m‖) := by
    refine (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) ψ₁ ψ₂).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun m => by simp
  have h2 : Summable (fun n : ℕ => ‖starRingEnd ℂ (φ₁ n) * φ₂ n‖) := by
    refine (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) φ₁ φ₂).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => by simp
  rw [tsum_mul_tsum_of_summable_norm h1 h2]
  refine tsum_congr fun p => ?_
  simp only [fockTensor_apply, map_mul]
  ring

private lemma fockTensor_norm (ψ φ : FockSpace) :
    ‖fockTensor ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖fockTensor ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [← @RCLike.ofReal_inj ℂ]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, fockTensor_inner,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    ring
  nlinarith [norm_nonneg (fockTensor ψ φ), mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)]

private lemma fockTensor_basis (m n : ℕ) :
    fockTensor (fockBasis m) (fockBasis n) = twoModeBasis m n := by
  ext ⟨a, b⟩
  simp only [fockTensor_apply, fockBasis, twoModeBasis, lp.coeFn_single]
  by_cases ha : a = m <;> by_cases hb : b = n
  · subst ha; subst hb; simp
  · subst ha
    simp [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne (show (a, b) ≠ (a, n) by simp [hb])]
  · subst hb
    simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (show (a, b) ≠ (m, b) by simp [ha])]
  · simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (show (a, b) ≠ (m, n) by simp [ha])]

private lemma complex_hasSum_exp_div (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private lemma real_hasSum_exp_div (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private noncomputable def coherentCoeff (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)

private lemma coherentCoeff_hasSum_norm_sq (α : ℂ) :
    HasSum (fun n : ℕ => ‖coherentCoeff α n‖ ^ 2) 1 := by
  have hexp := (real_hasSum_exp_div (‖α‖ ^ 2)).mul_left (Real.exp (-(‖α‖ ^ 2)))
  have hprod : Real.exp (-(‖α‖ ^ 2)) * Real.exp (‖α‖ ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hprod] at hexp
  refine hexp.congr_fun fun n => ?_
  unfold coherentCoeff
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul, ← pow_mul, mul_comm n 2, pow_mul]
  have h2 : ((2 : ℕ) : ℝ) * (-(‖α‖ ^ 2 / 2)) = -(‖α‖ ^ 2) := by push_cast; ring
  rw [h2]
  ring

private lemma coherentCoeff_memℓp (α : ℂ) : Memℓp (coherentCoeff α) 2 :=
  (memℓp_two_iff _).mpr (coherentCoeff_hasSum_norm_sq α).summable

/-- Canonical bosonic coherent state `|α⟩_n = exp(-|α|²/2) * α^n / √(n!)` in `FockSpace`. -/
noncomputable def coherentState (α : ℂ) : FockSpace :=
  ⟨coherentCoeff α, coherentCoeff_memℓp α⟩

@[simp] private lemma coherentState_apply (α : ℂ) (n : ℕ) :
    coherentState α n =
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := rfl

private lemma coherentState_zero : coherentState 0 = fockBasis 0 := by
  ext n
  cases n with
  | zero => simp [coherentState, coherentCoeff, fockBasis]
  | succ k => simp [coherentState, coherentCoeff, fockBasis, Pi.single_eq_of_ne]

private lemma coherentState_inner (α β : ℂ) :
    ⟪coherentState α, coherentState β⟫_ℂ =
      Complex.exp (starRingEnd ℂ α * β - (((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  rw [fock_inner_eq_tsum]
  have hsum := (complex_hasSum_exp_div (starRingEnd ℂ α * β)).mul_left
    (Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)))
  have hval :
      Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) *
        Complex.exp (starRingEnd ℂ α * β) =
      Complex.exp (starRingEnd ℂ α * β - (((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; ring
  rw [hval] at hsum
  refine (hsum.congr_fun fun n => ?_).tsum_eq
  simp only [coherentState_apply, map_div₀, map_mul, map_pow, Complex.conj_ofReal]
  have hfac : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) =
      (n.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hexp :
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) =
        Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [div_mul_div_comm, hfac, mul_pow]
  symm
  calc
    Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) *
        (starRingEnd ℂ α ^ n * β ^ n / (n.factorial : ℂ))
      = ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ)) *
          (starRingEnd ℂ α ^ n * β ^ n / (n.factorial : ℂ)) := by rw [hexp]
    _ = ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * starRingEnd ℂ α ^ n *
          ((Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) * β ^ n)) / (n.factorial : ℂ) := by ring

private lemma coherentState_norm_sq_overlap (α β : ℂ) :
    ‖⟪coherentState α, coherentState β⟫_ℂ‖ ^ 2 = Real.exp (-(‖α - β‖ ^ 2)) := by
  rw [coherentState_inner, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have hre : (starRingEnd ℂ α * β - (((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)).re =
      -(‖α - β‖ ^ 2 / 2) := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add]
    have h1 : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : ‖α - β‖ ^ 2 = (α.re - β.re) ^ 2 + (α.im - β.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [h1, h2, h3]
    ring
  rw [hre]
  push_cast
  ring

private lemma coherentState_norm_eq_one (α : ℂ) : ‖coherentState α‖ = 1 := by
  have hsq : ‖coherentState α‖ ^ 2 = 1 := by
    rw [← @RCLike.ofReal_inj ℂ]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, coherentState_inner, conj_mul_self_eq_norm_sq]
    have h0 : ((‖α‖ ^ 2 : ℝ) : ℂ) - (((‖α‖ ^ 2 + ‖α‖ ^ 2) / 2 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  nlinarith [norm_nonneg (coherentState α)]

/-! ## Section 2: Infinite-Dimensional Weyl Displacement Unitary `D(α)` (Eq. 38) -/

/-- Exact Fock-space matrix element `⟨m | D(α) | n⟩` of `D(α) = exp(α a† - α* a)`. -/
private noncomputable def dispMat (α : ℂ) (m n : ℕ) : ℂ :=
  (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) *
    (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range (min m n + 1),
      α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
        ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ)

private lemma dispMat_zero (m n : ℕ) :
    dispMat 0 m n = if m = n then 1 else 0 := by
  unfold dispMat
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    Complex.ofReal_one, one_mul, map_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [min_self, ↓reduceIte]
    have hsum : (∑ k ∈ Finset.range (m + 1),
        (0 : ℂ) ^ (m - k) * (0 : ℂ) ^ (m - k) /
          ((k.factorial * (m - k).factorial * (m - k).factorial : ℕ) : ℂ)) =
        (1 : ℂ) / (m.factorial : ℂ) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k hk hne
        have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
        have hpos : m - k ≠ 0 := Nat.sub_ne_zero_of_lt hlt
        simp [zero_pow hpos]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    rw [hsum]
    have hsqrt : (Real.sqrt ((m.factorial * m.factorial : ℕ) : ℝ) : ℂ) = (m.factorial : ℂ) := by
      rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [hsqrt, mul_one_div, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  · simp only [hmn, ↓reduceIte]
    have hsum : (∑ k ∈ Finset.range (min m n + 1),
        (0 : ℂ) ^ (m - k) * (0 : ℂ) ^ (n - k) /
          ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : k ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkm : k ≤ m := le_trans hk' (min_le_left _ _)
      have hkn : k ≤ n := le_trans hk' (min_le_right _ _)
      by_cases hm : m - k = 0
      · have hmk : m = k := le_antisymm (Nat.sub_eq_zero_iff_le.mp hm) hkm
        have hne : n - k ≠ 0 := by omega
        simp [zero_pow hne]
      · simp [zero_pow hm]
    rw [hsum, mul_zero]

private lemma dispMat_conj (α : ℂ) (m n : ℕ) :
    starRingEnd ℂ (dispMat α m n) = dispMat (-α) n m := by
  unfold dispMat
  simp only [map_mul, Complex.conj_ofReal, norm_neg, min_comm n m, mul_comm n.factorial m.factorial,
    map_sum, map_div₀, map_pow, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (k.factorial * (m - k).factorial * (n - k).factorial : ℕ) =
      k.factorial * (n - k).factorial * (m - k).factorial := by ring
  rw [hfac, neg_neg, mul_comm (starRingEnd ℂ α ^ (m - k))]

/-- Vandermonde factorial identity used in the Weyl displacement composition law. -/
private lemma vandermonde_factorial_div (r a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    (r.factorial : ℂ) / ((a.factorial * (r - a).factorial * b.factorial * (r - b).factorial : ℕ) : ℂ) =
      ∑ c ∈ Finset.range (min a b + 1),
        if a + b ≤ r + c then
          (1 : ℂ) /
            ((c.factorial * (a - c).factorial * (b - c).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
        else 0 := by
  have hvand : Nat.choose r a =
      ∑ p ∈ Finset.antidiagonal a, Nat.choose (r - b) p.1 * Nat.choose b p.2 := by
    have h := Nat.add_choose_eq (r - b) b a
    rwa [Nat.sub_add_cancel hb] at h
  have h1 : (Nat.choose r a : ℂ) =
      (r.factorial : ℂ) / ((a.factorial * (r - a).factorial : ℕ) : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial ha
    have hcast : ((Nat.choose r a * a.factorial * (r - a).factorial : ℕ) : ℂ) = (r.factorial : ℂ) :=
      congrArg (Nat.cast : ℕ → ℂ) hnat
    push_cast at hcast ⊢
    have hd : (a.factorial : ℂ) * ((r - a).factorial : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [eq_div_iff hd]
    simpa [mul_assoc] using hcast
  have hdiv :
      (r.factorial : ℂ) / ((a.factorial * (r - a).factorial * b.factorial * (r - b).factorial : ℕ) : ℂ) =
        (Nat.choose r a : ℂ) / ((b.factorial * (r - b).factorial : ℕ) : ℂ) := by
    rw [h1, div_div]
    congr 1
    push_cast
    ring
  rw [hdiv, hvand]
  push_cast
  rw [Finset.sum_div]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
    ((Nat.choose (r - b) x : ℂ) * (Nat.choose b y : ℂ)) /
      (((b.factorial : ℂ) * ((r - b).factorial : ℂ))))]
  have href :
      (∑ x ∈ Finset.range (a + 1),
        (Nat.choose (r - b) x : ℂ) * (Nat.choose b (a - x) : ℂ) /
          ((b.factorial : ℂ) * ((r - b).factorial : ℂ))) =
      ∑ c ∈ Finset.range (a + 1),
        (Nat.choose (r - b) (a - c) : ℂ) * (Nat.choose b c : ℂ) /
          ((b.factorial : ℂ) * ((r - b).factorial : ℂ)) := by
    rw [← Finset.sum_range_reflect (fun x =>
      (Nat.choose (r - b) x : ℂ) * (Nat.choose b (a - x) : ℂ) /
        ((b.factorial : ℂ) * ((r - b).factorial : ℂ))) (a + 1)]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hca : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have h1' : a + 1 - 1 - c = a - c := by omega
    have h2' : a - (a - c) = c := Nat.sub_sub_self hca
    rw [h1', h2']
  rw [href]
  have hterm : ∀ c ∈ Finset.range (a + 1),
      (Nat.choose (r - b) (a - c) : ℂ) * (Nat.choose b c : ℂ) /
        ((b.factorial : ℂ) * ((r - b).factorial : ℂ)) =
      if c ≤ b ∧ a + b ≤ r + c then
        (1 : ℂ) /
          ((c.factorial * (a - c).factorial * (b - c).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
      else 0 := by
    intro c hc
    have hca : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    by_cases hcb : c ≤ b
    · by_cases hle : a + b ≤ r + c
      · simp only [hcb, hle, and_self, ↓reduceIte]
        have hsub : a - c ≤ r - b := by omega
        have hsub_eq : (r - b) - (a - c) = r + c - a - b := by omega
        have hcb_nat := Nat.choose_mul_factorial_mul_factorial hcb
        have hsub_nat := Nat.choose_mul_factorial_mul_factorial hsub
        rw [hsub_eq] at hsub_nat
        have hc1 : (Nat.choose b c : ℂ) =
            (b.factorial : ℂ) / ((c.factorial : ℂ) * ((b - c).factorial : ℂ)) := by
          have hcast : ((Nat.choose b c * c.factorial * (b - c).factorial : ℕ) : ℂ) =
              (b.factorial : ℂ) := congrArg (Nat.cast : ℕ → ℂ) hcb_nat
          push_cast at hcast
          rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
          simpa [mul_assoc] using hcast
        have hc2 : (Nat.choose (r - b) (a - c) : ℂ) =
            ((r - b).factorial : ℂ) /
              (((a - c).factorial : ℂ) * ((r + c - a - b).factorial : ℂ)) := by
          have hcast : ((Nat.choose (r - b) (a - c) * (a - c).factorial *
              (r + c - a - b).factorial : ℕ) : ℂ) = ((r - b).factorial : ℂ) :=
            congrArg (Nat.cast : ℕ → ℂ) hsub_nat
          push_cast at hcast
          rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
          simpa [mul_assoc] using hcast
        rw [hc1, hc2]
        have hb0 : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrb0 : ((r - b).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf1 : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((a - c).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((b - c).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf4 : ((r + c - a - b).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp [hb0, hrb0, hf1, hf2, hf3, hf4]
      · simp only [hcb, hle, and_false, ↓reduceIte]
        have hgt : r - b < a - c := by omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    · simp only [hcb, false_and, ↓reduceIte]
      have hgt : b < c := Nat.lt_of_not_ge hcb
      simp [Nat.choose_eq_zero_of_lt hgt]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left a b)))]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hcb : c ≤ b := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)) (min_le_right _ _)
    simp [hcb]
  · intro c hc hnot
    have hcb : ¬ c ≤ b := by
      intro hle
      apply hnot
      rw [Finset.mem_range] at hc ⊢
      omega
    simp [hcb]

/-- Exact finite-reindexing identity expressing `dispMat α m r * dispMat γ r n` as a finite sum
over `(c, p, q)` with `c + p + q ≤ r`. -/
private lemma dispMat_mul_eq_triple_sum (α γ : ℂ) (m n r : ℕ) :
    dispMat α m r * dispMat γ r n =
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
        (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
        ∑ c ∈ Finset.range (min m n + 1),
          ∑ p ∈ Finset.range (m - c + 1),
            ∑ q ∈ Finset.range (n - c + 1),
              if c + p + q ≤ r then
                (α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
                  (-(starRingEnd ℂ γ)) ^ (n - c - q) /
                  ((c.factorial * p.factorial * (m - c - p).factorial *
                    q.factorial * (n - c - q).factorial : ℕ) : ℂ)) *
                  ((-(starRingEnd ℂ α) * γ) ^ (r - (c + p + q)) /
                    ((r - (c + p + q)).factorial : ℂ))
              else 0 := by
  unfold dispMat
  have hsqrt :
      (Real.sqrt ((m.factorial * r.factorial : ℕ) : ℝ) : ℂ) *
        (Real.sqrt ((r.factorial * n.factorial : ℕ) : ℝ) : ℂ) =
      (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) * (r.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hmul : ((m.factorial * r.factorial : ℕ) : ℝ) * ((r.factorial * n.factorial : ℕ) : ℝ) =
        ((m.factorial * n.factorial : ℕ) : ℝ) * ((r.factorial : ℝ) * (r.factorial : ℝ)) := by
      push_cast; ring
    rw [hmul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]
  have hpref :
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.sqrt ((m.factorial * r.factorial : ℕ) : ℝ) : ℂ) *
        (∑ a ∈ Finset.range (min m r + 1),
          α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) /
            ((a.factorial * (m - a).factorial * (r - a).factorial : ℕ) : ℂ)) *
      ((Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) * (Real.sqrt ((r.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
        (∑ b ∈ Finset.range (min r n + 1),
          γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b) /
            ((b.factorial * (r - b).factorial * (n - b).factorial : ℕ) : ℂ))) =
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
        (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
        ((r.factorial : ℂ) *
          ((∑ a ∈ Finset.range (min m r + 1),
            α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) /
              ((a.factorial * (m - a).factorial * (r - a).factorial : ℕ) : ℂ)) *
          (∑ b ∈ Finset.range (min r n + 1),
            γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b) /
              ((b.factorial * (r - b).factorial * (n - b).factorial : ℕ) : ℂ)))) := by
    calc
      _ = (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
            ((Real.sqrt ((m.factorial * r.factorial : ℕ) : ℝ) : ℂ) *
              (Real.sqrt ((r.factorial * n.factorial : ℕ) : ℝ) : ℂ)) *
            ((∑ a ∈ Finset.range (min m r + 1),
              α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) /
                ((a.factorial * (m - a).factorial * (r - a).factorial : ℕ) : ℂ)) *
            (∑ b ∈ Finset.range (min r n + 1),
              γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b) /
                ((b.factorial * (r - b).factorial * (n - b).factorial : ℕ) : ℂ))) := by ring
      _ = _ := by rw [hsqrt]; ring
  rw [hpref]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  have hab :
      (∑ a ∈ Finset.range (min m r + 1),
        (r.factorial : ℂ) *
          (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) /
            ((a.factorial * (m - a).factorial * (r - a).factorial : ℕ) : ℂ) *
          ∑ b ∈ Finset.range (min r n + 1),
            γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b) /
              ((b.factorial * (r - b).factorial * (n - b).factorial : ℕ) : ℂ))) =
      ∑ a ∈ Finset.range (min m r + 1),
        ∑ b ∈ Finset.range (min r n + 1),
          ∑ c ∈ Finset.range (min a b + 1),
            if a + b ≤ r + c then
              (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
                γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
                ((c.factorial * (a - c).factorial * (m - a).factorial *
                  (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
            else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have har : a ≤ r := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) (min_le_right _ _)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbr : b ≤ r := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) (min_le_left _ _)
    have hterm :
        (r.factorial : ℂ) *
          (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) /
            ((a.factorial * (m - a).factorial * (r - a).factorial : ℕ) : ℂ) *
          (γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b) /
            ((b.factorial * (r - b).factorial * (n - b).factorial : ℕ) : ℂ))) =
        (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
          γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b) /
          (((m - a).factorial * (n - b).factorial : ℕ) : ℂ)) *
        ((r.factorial : ℂ) /
          ((a.factorial * (r - a).factorial * b.factorial * (r - b).factorial : ℕ) : ℂ)) := by
      push_cast; ring
    rw [hterm, vandermonde_factorial_div r a b har hbr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · push_cast; ring
    · simp
  rw [hab]
  have hlhs :
      (∑ a ∈ Finset.range (min m r + 1),
        ∑ b ∈ Finset.range (min r n + 1),
          ∑ c ∈ Finset.range (min a b + 1),
            if a + b ≤ r + c then
              (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
                γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
                ((c.factorial * (a - c).factorial * (m - a).factorial *
                  (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
            else 0) =
      ∑ c ∈ Finset.range (min m n + 1),
        ∑ a ∈ Finset.range (m + 1),
          ∑ b ∈ Finset.range (n + 1),
            if c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c then
              (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
                γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
                ((c.factorial * (a - c).factorial * (m - a).factorial *
                  (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
            else 0 := by
    have hstep1 :
        (∑ a ∈ Finset.range (min m r + 1),
          ∑ b ∈ Finset.range (min r n + 1),
            ∑ c ∈ Finset.range (min a b + 1),
              if a + b ≤ r + c then
                (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
                  γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
                  ((c.factorial * (a - c).factorial * (m - a).factorial *
                    (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
              else 0) =
        ∑ a ∈ Finset.range (m + 1),
          ∑ b ∈ Finset.range (n + 1),
            ∑ c ∈ Finset.range (min m n + 1),
              if c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c then
                (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
                  γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
                  ((c.factorial * (a - c).factorial * (m - a).factorial *
                    (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
              else 0 := by
      refine Finset.sum_subset_zero_on_sdiff
        (Finset.range_mono (Nat.succ_le_succ (min_le_left m r))) ?_ ?_
      · intro a ha
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        have hnot : ¬ (c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c) := by omega
        simp [hnot]
      · intro a ha
        refine Finset.sum_subset_zero_on_sdiff
          (Finset.range_mono (Nat.succ_le_succ (min_le_right r n))) ?_ ?_
        · intro b hb
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hb
          refine Finset.sum_eq_zero fun c _ => ?_
          have hnot : ¬ (c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c) := by omega
          simp [hnot]
        · intro b hb
          have ham : a ≤ m := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) (min_le_left _ _)
          have hbn : b ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) (min_le_right _ _)
          have hsub : Finset.range (min a b + 1) ⊆ Finset.range (min m n + 1) :=
            Finset.range_mono (Nat.succ_le_succ (min_le_min ham hbn))
          refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
          · intro c hc
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hc
            have hnot : ¬ (c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c) := by omega
            simp [hnot]
          · intro c hc
            have hcab : c ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
            have hca : c ≤ a := le_trans hcab (min_le_left _ _)
            have hcb : c ≤ b := le_trans hcab (min_le_right _ _)
            simp [hca, hcb]
    rw [hstep1]
    calc
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (min m n + 1),
          (if c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c then
            (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
              γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
              ((c.factorial * (a - c).factorial * (m - a).factorial *
                (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
          else 0)
        = ∑ a ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (min m n + 1), ∑ b ∈ Finset.range (n + 1),
            (if c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c then
              (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
                γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
                ((c.factorial * (a - c).factorial * (m - a).factorial *
                  (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
            else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcmn : c ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hcm : c ≤ m := le_trans hcmn (min_le_left _ _)
  have hcn : c ≤ n := le_trans hcmn (min_le_right _ _)
  have hshift_a :
      (∑ a ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (n + 1),
          if c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c then
            (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
              γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
              ((c.factorial * (a - c).factorial * (m - a).factorial *
                (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
          else 0) =
      ∑ p ∈ Finset.range (m - c + 1),
        ∑ b ∈ Finset.range (n + 1),
          if c ≤ b ∧ (c + p) + b ≤ r + c then
            (α ^ (m - (c + p)) * (-(starRingEnd ℂ α)) ^ (r - (c + p)) *
              γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
              ((c.factorial * ((c + p) - c).factorial * (m - (c + p)).factorial *
                (b - c).factorial * (n - b).factorial * (r + c - (c + p) - b).factorial : ℕ) : ℂ)
          else 0 := by
    have hm_eq : m + 1 = c + (m - c + 1) := by omega
    rw [hm_eq, Finset.sum_range_add]
    have hzero :
        (∑ a ∈ Finset.range c,
          ∑ b ∈ Finset.range (n + 1),
            if c ≤ a ∧ c ≤ b ∧ a + b ≤ r + c then
              (α ^ (m - a) * (-(starRingEnd ℂ α)) ^ (r - a) *
                γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
                ((c.factorial * (a - c).factorial * (m - a).factorial *
                  (b - c).factorial * (n - b).factorial * (r + c - a - b).factorial : ℕ) : ℂ)
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
      have hlt : ¬ c ≤ a := by rw [Finset.mem_range] at ha; omega
      simp [hlt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by simp
  rw [hshift_a]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hn_eq : n + 1 = c + (n - c + 1) := by omega
  rw [hn_eq, Finset.sum_range_add]
  have hzero :
      (∑ b ∈ Finset.range c,
        if c ≤ b ∧ (c + p) + b ≤ r + c then
          (α ^ (m - (c + p)) * (-(starRingEnd ℂ α)) ^ (r - (c + p)) *
            γ ^ (r - b) * (-(starRingEnd ℂ γ)) ^ (n - b)) /
            ((c.factorial * ((c + p) - c).factorial * (m - (c + p)).factorial *
              (b - c).factorial * (n - b).factorial * (r + c - (c + p) - b).factorial : ℕ) : ℂ)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : ¬ c ≤ b := by rw [Finset.mem_range] at hb; omega
    simp [hlt]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hiff : (c ≤ c + q ∧ (c + p) + (c + q) ≤ r + c) ↔ c + p + q ≤ r := by omega
  by_cases hle : c + p + q ≤ r
  · have hlhs_cond : c ≤ c + q ∧ (c + p) + (c + q) ≤ r + c := hiff.mpr hle
    simp only [hlhs_cond, hle, and_self, ↓reduceIte]
    set j := r - (c + p + q)
    have h1 : m - (c + p) = m - c - p := by omega
    have h2 : n - (c + q) = n - c - q := by omega
    have h3 : (c + p) - c = p := by omega
    have h4 : (c + q) - c = q := by omega
    have h5 : r + c - (c + p) - (c + q) = j := by omega
    have h6 : r - (c + p) = q + j := by omega
    have h7 : r - (c + q) = p + j := by omega
    rw [h1, h2, h3, h4, h5, h6, h7, pow_add, pow_add, mul_pow]
    push_cast
    ring
  · have hlhs_cond : ¬ (c ≤ c + q ∧ (c + p) + (c + q) ≤ r + c) := mt hiff.mp hle
    simp only [hlhs_cond, hle, ↓reduceIte]

/-- Exact Weyl displacement matrix-element composition law:
`∑' r, D_{m,r}(α) D_{r,n}(γ) = exp((α γ* - α* γ)/2) D_{m,n}(α + γ)`. -/
private lemma dispMat_mul_hasSum (α γ : ℂ) (m n : ℕ) :
    HasSum (fun r : ℕ => dispMat α m r * dispMat γ r n)
      (Complex.exp ((α * starRingEnd ℂ γ - starRingEnd ℂ α * γ) / 2) * dispMat (α + γ) m n) := by
  have hinner : ∀ (c p q : ℕ),
      HasSum (fun r : ℕ =>
        if c + p + q ≤ r then
          (α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
            (-(starRingEnd ℂ γ)) ^ (n - c - q) /
            ((c.factorial * p.factorial * (m - c - p).factorial *
              q.factorial * (n - c - q).factorial : ℕ) : ℂ)) *
            ((-(starRingEnd ℂ α) * γ) ^ (r - (c + p + q)) /
              ((r - (c + p + q)).factorial : ℂ))
        else 0)
        ((α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
          (-(starRingEnd ℂ γ)) ^ (n - c - q) /
          ((c.factorial * p.factorial * (m - c - p).factorial *
            q.factorial * (n - c - q).factorial : ℕ) : ℂ)) *
          Complex.exp (-(starRingEnd ℂ α) * γ)) := by
    intro c p q
    set k := c + p + q
    set coeff := α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
      (-(starRingEnd ℂ γ)) ^ (n - c - q) /
      ((c.factorial * p.factorial * (m - c - p).factorial *
        q.factorial * (n - c - q).factorial : ℕ) : ℂ)
    rw [← hasSum_nat_add_iff' k]
    have hzero : (∑ i ∈ Finset.range k,
        if k ≤ i then coeff * ((-(starRingEnd ℂ α) * γ) ^ (i - k) / ((i - k).factorial : ℂ))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : ¬ k ≤ i := Nat.not_le_of_gt (Finset.mem_range.mp hi)
      simp [hlt]
    rw [hzero, sub_zero]
    have hbase := (complex_hasSum_exp_div (-(starRingEnd ℂ α) * γ)).mul_left coeff
    refine hbase.congr_fun fun j => ?_
    simp
  have htriple := hasSum_sum fun c (_ : c ∈ Finset.range (min m n + 1)) =>
    hasSum_sum fun p (_ : p ∈ Finset.range (m - c + 1)) =>
      hasSum_sum fun q (_ : q ∈ Finset.range (n - c + 1)) => hinner c p q
  have hscaled := htriple.mul_left
    ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
      (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ))
  have hcongr :
      HasSum (fun r : ℕ => dispMat α m r * dispMat γ r n)
        ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
          (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
          ∑ c ∈ Finset.range (min m n + 1),
            ∑ p ∈ Finset.range (m - c + 1),
              ∑ q ∈ Finset.range (n - c + 1),
                (α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
                  (-(starRingEnd ℂ γ)) ^ (n - c - q) /
                  ((c.factorial * p.factorial * (m - c - p).factorial *
                    q.factorial * (n - c - q).factorial : ℕ) : ℂ)) *
                  Complex.exp (-(starRingEnd ℂ α) * γ)) :=
    hscaled.congr_fun fun r => dispMat_mul_eq_triple_sum α γ m n r
  have hbinom_div : ∀ (x y : ℂ) (d : ℕ),
      (∑ j ∈ Finset.range (d + 1),
        x ^ (d - j) * y ^ j / (((d - j).factorial * j.factorial : ℕ) : ℂ)) =
      (x + y) ^ d / (d.factorial : ℂ) := by
    intro x y d
    rw [add_comm x y, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat := Nat.choose_mul_factorial_mul_factorial hjd
    have hcast : ((Nat.choose d j * j.factorial * (d - j).factorial : ℕ) : ℂ) = (d.factorial : ℂ) :=
      congrArg (Nat.cast : ℕ → ℂ) hnat
    push_cast at hcast ⊢
    have hd0 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdj0 : ((d - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_div_iff (mul_ne_zero hdj0 hj0) hd0, ← hcast]
    ring
  have hsimp_target :
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
        (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
        (∑ c ∈ Finset.range (min m n + 1),
          ∑ p ∈ Finset.range (m - c + 1),
            ∑ q ∈ Finset.range (n - c + 1),
              (α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
                (-(starRingEnd ℂ γ)) ^ (n - c - q) /
                ((c.factorial * p.factorial * (m - c - p).factorial *
                  q.factorial * (n - c - q).factorial : ℕ) : ℂ)) *
                Complex.exp (-(starRingEnd ℂ α) * γ)) =
      Complex.exp ((α * starRingEnd ℂ γ - starRingEnd ℂ α * γ) / 2) * dispMat (α + γ) m n := by
    have hsum_c : ∀ c : ℕ,
        (∑ p ∈ Finset.range (m - c + 1),
          ∑ q ∈ Finset.range (n - c + 1),
            (α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
              (-(starRingEnd ℂ γ)) ^ (n - c - q) /
              ((c.factorial * p.factorial * (m - c - p).factorial *
                q.factorial * (n - c - q).factorial : ℕ) : ℂ)) *
              Complex.exp (-(starRingEnd ℂ α) * γ)) =
        Complex.exp (-(starRingEnd ℂ α) * γ) *
          ((α + γ) ^ (m - c) * (-(starRingEnd ℂ (α + γ))) ^ (n - c) /
            ((c.factorial * (m - c).factorial * (n - c).factorial : ℕ) : ℂ)) := by
      intro c
      have hfactor :
          (∑ p ∈ Finset.range (m - c + 1),
            ∑ q ∈ Finset.range (n - c + 1),
              (α ^ (m - c - p) * γ ^ p * (-(starRingEnd ℂ α)) ^ q *
                (-(starRingEnd ℂ γ)) ^ (n - c - q) /
                ((c.factorial * p.factorial * (m - c - p).factorial *
                  q.factorial * (n - c - q).factorial : ℕ) : ℂ)) *
                Complex.exp (-(starRingEnd ℂ α) * γ)) =
          Complex.exp (-(starRingEnd ℂ α) * γ) * ((1 : ℂ) / (c.factorial : ℂ)) *
            ((∑ p ∈ Finset.range (m - c + 1),
              α ^ (m - c - p) * γ ^ p / (((m - c - p).factorial * p.factorial : ℕ) : ℂ)) *
            (∑ q ∈ Finset.range (n - c + 1),
              (-(starRingEnd ℂ γ)) ^ (n - c - q) * (-(starRingEnd ℂ α)) ^ q /
                (((n - c - q).factorial * q.factorial : ℕ) : ℂ))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        push_cast
        ring
      rw [hfactor, hbinom_div α γ (m - c), hbinom_div (-(starRingEnd ℂ γ)) (-(starRingEnd ℂ α)) (n - c)]
      have hneg : -(starRingEnd ℂ γ) + -(starRingEnd ℂ α) = -(starRingEnd ℂ (α + γ)) := by
        rw [map_add]; ring
      rw [hneg]
      push_cast
      ring
    simp_rw [hsum_c, ← Finset.mul_sum]
    unfold dispMat
    have hexp_eq :
        (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
          Complex.exp (-(starRingEnd ℂ α) * γ) =
        Complex.exp ((α * starRingEnd ℂ γ - starRingEnd ℂ α * γ) / 2) *
          (Real.exp (-(‖α + γ‖ ^ 2 / 2)) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hnorm : ((‖α + γ‖ ^ 2 : ℝ) : ℂ) =
          ((‖α‖ ^ 2 : ℝ) : ℂ) + ((‖γ‖ ^ 2 : ℝ) : ℂ) + α * starRingEnd ℂ γ + starRingEnd ℂ α * γ := by
        have h1 : ((‖α + γ‖ ^ 2 : ℝ) : ℂ) = (α + γ) * starRingEnd ℂ (α + γ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : ((‖α‖ ^ 2 : ℝ) : ℂ) = α * starRingEnd ℂ α := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h3 : ((‖γ‖ ^ 2 : ℝ) : ℂ) = γ * starRingEnd ℂ γ := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, h2, h3, map_add]
        ring
      push_cast at hnorm ⊢
      linear_combination (1 / 2 : ℂ) * hnorm
    calc
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
          (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
          (Complex.exp (-(starRingEnd ℂ α) * γ) *
            ∑ c ∈ Finset.range (min m n + 1),
              (α + γ) ^ (m - c) * (-(starRingEnd ℂ (α + γ))) ^ (n - c) /
                ((c.factorial * (m - c).factorial * (n - c).factorial : ℕ) : ℂ))
        = ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖γ‖ ^ 2 / 2)) : ℂ) *
            Complex.exp (-(starRingEnd ℂ α) * γ)) *
          (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
          ∑ c ∈ Finset.range (min m n + 1),
            (α + γ) ^ (m - c) * (-(starRingEnd ℂ (α + γ))) ^ (n - c) /
              ((c.factorial * (m - c).factorial * (n - c).factorial : ℕ) : ℂ) := by ring
      _ = _ := by rw [hexp_eq]; ring
  rw [hsimp_target] at hcongr
  exact hcongr

private lemma dispCol_hasSum_inner (α : ℂ) (m n : ℕ) :
    HasSum (fun r : ℕ => starRingEnd ℂ (dispMat α r m) * dispMat α r n)
      (if m = n then 1 else 0) := by
  have h := dispMat_mul_hasSum (-α) α m n
  have hexp : (-α * starRingEnd ℂ α - starRingEnd ℂ (-α) * α) / 2 = 0 := by
    rw [map_neg]; ring
  rw [hexp, Complex.exp_zero, one_mul, neg_add_cancel, dispMat_zero] at h
  refine h.congr_fun fun r => ?_
  rw [← dispMat_conj]

private lemma dispCol_memℓp (α : ℂ) (n : ℕ) : Memℓp (fun r : ℕ => dispMat α r n) 2 := by
  rw [memℓp_two_iff]
  have h := (dispCol_hasSum_inner α n n).summable
  have hre : Summable (fun r : ℕ => (starRingEnd ℂ (dispMat α r n) * dispMat α r n).re) :=
    Complex.reCLM.summable h
  refine hre.congr fun r => ?_
  rw [conj_mul_self_eq_norm_sq, Complex.ofReal_re]

private noncomputable def dispCol (α : ℂ) (n : ℕ) : FockSpace :=
  ⟨fun r : ℕ => dispMat α r n, dispCol_memℓp α n⟩

private lemma dispCol_orthonormal (α : ℂ) : Orthonormal ℂ (dispCol α) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [fock_inner_eq_tsum]
  exact (dispCol_hasSum_inner α m n).tsum_eq

private noncomputable def dispLinearIsometry (α : ℂ) : FockSpace →ₗᵢ[ℂ] FockSpace :=
  let V : ℕ → ℂ →ₗᵢ[ℂ] FockSpace := fun n =>
    spanUnitIsometry (dispCol α n) ((dispCol_orthonormal α).1 n)
  have hV : OrthogonalFamily ℂ (fun _ : ℕ => ℂ) V := by
    intro m n hmn a b
    change ⟪a • dispCol α m, b • dispCol α n⟫_ℂ = 0
    simp [inner_smul_left, inner_smul_right, (dispCol_orthonormal α).2 hmn]
  hV.linearIsometry

private lemma dispLinearIsometry_basis (α : ℂ) (n : ℕ) :
    dispLinearIsometry α (fockBasis n) = dispCol α n := by
  unfold dispLinearIsometry
  change (∑' k : ℕ, (fockBasis n k) • dispCol α k) = dispCol α n
  rw [tsum_eq_single n]
  · simp [fockBasis]
  · intro k hkn
    simp [fockBasis, Pi.single_eq_of_ne hkn]

private lemma dispLinearIsometry_apply_coord (α : ℂ) (ψ : FockSpace) (m : ℕ) :
    dispLinearIsometry α ψ m = ∑' n : ℕ, dispMat α m n * ψ n := by
  have h := fock_hasSum_basis ψ
  have hmap := h.map (dispLinearIsometry α).toContinuousLinearMap (dispLinearIsometry α).continuous
  have hcoord := hmap.map (innerSL ℂ (fockBasis m)) (continuous_const.inner continuous_id)
  have hcoord' : HasSum (fun n : ℕ => dispMat α m n * ψ n) (dispLinearIsometry α ψ m) := by
    rw [show (innerSL ℂ (fockBasis m)) ((dispLinearIsometry α).toContinuousLinearMap ψ) =
        dispLinearIsometry α ψ m by
      simp [fockBasis_inner_right]] at hcoord
    refine hcoord.congr_fun fun n => ?_
    simp only [Function.comp_apply, innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
      map_smul, dispLinearIsometry_basis, fockBasis_inner_right, smul_eq_mul]
    exact mul_comm _ _
  exact hcoord'.tsum_eq.symm

private lemma dispLinearIsometry_adjoint (α : ℂ) (φ ψ : FockSpace) :
    ⟪dispLinearIsometry α φ, ψ⟫_ℂ = ⟪φ, dispLinearIsometry (-α) ψ⟫_ℂ := by
  have hbasis : ∀ m n : ℕ,
      ⟪dispLinearIsometry α (fockBasis m), fockBasis n⟫_ℂ =
        ⟪fockBasis m, dispLinearIsometry (-α) (fockBasis n)⟫_ℂ := by
    intro m n
    rw [dispLinearIsometry_basis, dispLinearIsometry_basis, fockBasis_inner_left,
      fockBasis_inner_right]
    exact dispMat_conj α n m
  have hright : ∀ m : ℕ, ⟪dispLinearIsometry α (fockBasis m), ψ⟫_ℂ =
      ⟪fockBasis m, dispLinearIsometry (-α) ψ⟫_ℂ := by
    intro m
    have h1 := (fock_hasSum_basis ψ).map (innerSL ℂ (dispLinearIsometry α (fockBasis m)))
      (continuous_const.inner continuous_id)
    have h2 := ((fock_hasSum_basis ψ).map (dispLinearIsometry (-α)).toContinuousLinearMap
      (dispLinearIsometry (-α)).continuous).map (innerSL ℂ (fockBasis m))
      (continuous_const.inner continuous_id)
    refine h1.unique ?_
    refine h2.congr_fun fun n => ?_
    simp [inner_smul_right, map_smul, hbasis m n]
  have hleft1 : HasSum (fun m : ℕ => starRingEnd ℂ (φ m) * ⟪dispLinearIsometry α (fockBasis m), ψ⟫_ℂ)
      ⟪dispLinearIsometry α φ, ψ⟫_ℂ := by
    have h1 := ((fock_hasSum_basis φ).map (dispLinearIsometry α).toContinuousLinearMap
      (dispLinearIsometry α).continuous).map (innerSL ℂ ψ) (continuous_const.inner continuous_id)
    have hconj := h1.map (starRingEnd ℂ) Complex.continuous_conj
    simp only [innerSL_apply_apply, inner_conj_symm] at hconj
    refine hconj.congr_fun fun m => ?_
    simp [map_smul, inner_smul_left]
  have hleft2 : HasSum (fun m : ℕ => starRingEnd ℂ (φ m) * ⟪fockBasis m, dispLinearIsometry (-α) ψ⟫_ℂ)
      ⟪φ, dispLinearIsometry (-α) ψ⟫_ℂ := by
    have h1 := (fock_hasSum_basis φ).map (innerSL ℂ (dispLinearIsometry (-α) ψ))
      (continuous_const.inner continuous_id)
    have hconj := h1.map (starRingEnd ℂ) Complex.continuous_conj
    simp only [innerSL_apply_apply, inner_conj_symm] at hconj
    refine hconj.congr_fun fun m => ?_
    simp [inner_smul_left]
  refine hleft1.unique ?_
  exact hleft2.congr_fun fun m => by rw [hright m]

private lemma dispLinearIsometry_comp_neg (α : ℂ) (ψ : FockSpace) :
    dispLinearIsometry (-α) (dispLinearIsometry α ψ) = ψ := by
  apply fock_ext_inner
  intro k
  rw [← dispLinearIsometry_adjoint α (fockBasis k), LinearIsometry.inner_map_map]

/-- Infinite-dimensional unitary Weyl displacement operator `D(α) = exp(α a† - α* a)` on
bosonic `FockSpace` (Eq. 38). -/
noncomputable def weylDisplacement (α : ℂ) : FockSpace ≃ₗᵢ[ℂ] FockSpace :=
  LinearIsometryEquiv.ofLinearIsometry (dispLinearIsometry α)
    (dispLinearIsometry (-α)).toLinearMap
    (LinearMap.ext fun ψ => by
      simpa using dispLinearIsometry_comp_neg (-α) ψ)
    (LinearMap.ext fun ψ => dispLinearIsometry_comp_neg α ψ)

private lemma weylDisplacement_symm (α : ℂ) :
    (weylDisplacement α).symm = weylDisplacement (-α) := by
  ext ψ n
  rfl

private lemma weylDisplacement_basis_matrix (α : ℂ) (m n : ℕ) :
    ⟪fockBasis m, weylDisplacement α (fockBasis n)⟫_ℂ = dispMat α m n := by
  change ⟪fockBasis m, dispLinearIsometry α (fockBasis n)⟫_ℂ = dispMat α m n
  rw [dispLinearIsometry_basis, fockBasis_inner_right]
  rfl

private lemma weylDisplacement_adjoint (α : ℂ) (φ ψ : FockSpace) :
    ⟪weylDisplacement α φ, ψ⟫_ℂ = ⟪φ, weylDisplacement (-α) ψ⟫_ℂ :=
  dispLinearIsometry_adjoint α φ ψ

private lemma weylDisplacement_weyl_law (α β : ℂ) (ψ : FockSpace) :
    weylDisplacement α (weylDisplacement β ψ) =
      Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2) •
        weylDisplacement (α + β) ψ := by
  have hbasis : ∀ n : ℕ,
      weylDisplacement α (weylDisplacement β (fockBasis n)) =
        Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2) •
          weylDisplacement (α + β) (fockBasis n) := by
    intro n
    apply fock_ext_inner
    intro m
    rw [inner_smul_right, weylDisplacement_basis_matrix, fockBasis_inner_right]
    change (dispLinearIsometry α (dispLinearIsometry β (fockBasis n))) m = _
    rw [dispLinearIsometry_apply_coord, dispLinearIsometry_basis]
    exact (dispMat_mul_hasSum α β m n).tsum_eq
  have h1 := ((fock_hasSum_basis ψ).map
    (weylDisplacement β).toLinearIsometry.toContinuousLinearMap (weylDisplacement β).continuous).map
    (weylDisplacement α).toLinearIsometry.toContinuousLinearMap (weylDisplacement α).continuous
  let scaleCLM : FockSpace →L[ℂ] FockSpace :=
    Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2) •
      ContinuousLinearMap.id ℂ FockSpace
  have h2 := ((fock_hasSum_basis ψ).map
    (weylDisplacement (α + β)).toLinearIsometry.toContinuousLinearMap
    (weylDisplacement (α + β)).continuous).map scaleCLM scaleCLM.continuous
  refine h1.unique ?_
  refine h2.congr_fun fun n => ?_
  simp only [scaleCLM, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, map_smul, hbasis n]
  exact smul_comm _ _ _

private lemma weylDisplacement_coherent (α β : ℂ) :
    weylDisplacement α (coherentState β) =
      Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2) •
        coherentState (α + β) := by
  have hvac : ∀ γ : ℂ, weylDisplacement γ (fockBasis 0) = coherentState γ := by
    intro γ
    apply fock_ext_inner
    intro m
    rw [weylDisplacement_basis_matrix, fockBasis_inner_right, coherentState_apply]
    unfold dispMat
    simp only [Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.factorial_zero, mul_one, one_mul, pow_zero]
    have hsqrt : (Real.sqrt (m.factorial : ℝ) : ℂ) * (Real.sqrt (m.factorial : ℝ) : ℂ) =
        (m.factorial : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hne : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hne, hm0]
    rw [sq, hsqrt, mul_comm]
  rw [← hvac β, weylDisplacement_weyl_law, hvac (α + β)]

private lemma weylDisplacement_vacuum (α : ℂ) :
    weylDisplacement α (fockBasis 0) = coherentState α := by
  rw [← coherentState_zero, weylDisplacement_coherent]
  simp

private lemma weylDisplacement_generator_hasDerivAt (α : ℂ) (m n : ℕ) :
    HasDerivAt (fun t : ℝ => ⟪fockBasis m, weylDisplacement ((t : ℂ) * α) (fockBasis n)⟫_ℂ)
      (if m = n + 1 then α * (Real.sqrt (m : ℝ) : ℂ)
       else if n = m + 1 then -(starRingEnd ℂ α) * (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ)
       else 0) 0 := by
  have hfun : (fun t : ℝ => ⟪fockBasis m, weylDisplacement ((t : ℂ) * α) (fockBasis n)⟫_ℂ) =
      (fun t : ℝ =>
        Complex.exp (-((t : ℂ) ^ 2 * (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)))) *
          ((Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (min m n + 1),
              (t : ℂ) ^ ((m - k) + (n - k)) *
                (α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
                  ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ)))) := by
    ext t
    rw [weylDisplacement_basis_matrix]
    unfold dispMat
    have hexp : (Real.exp (-(‖(t : ℂ) * α‖ ^ 2 / 2)) : ℂ) =
        Complex.exp (-((t : ℂ) ^ 2 * (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)))) := by
      rw [Complex.ofReal_exp]
      congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      ring
    rw [hexp, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_pow, neg_mul_eq_mul_neg, mul_pow, pow_add]
    ring
  rw [hfun]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hg : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2 * (((‖α‖ ^ 2 / 2 : ℝ) : ℂ))))) 0 0 := by
    have ht2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) 0 0 := by
      simpa using ht.fun_pow 2
    have hmul : HasDerivAt (fun t : ℝ => -((t : ℂ) ^ 2 * (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)))) 0 0 :=
      (ht2.mul_const (((‖α‖ ^ 2 / 2 : ℝ) : ℂ))).fun_neg.congr_deriv (by simp)
    simpa using hmul.cexp
  have hpow_deriv : ∀ d : ℕ,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ d) (if d = 1 then 1 else 0) 0 := by
    intro d
    cases d with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
    | succ d' =>
      cases d' with
      | zero => simpa using ht
      | succ d'' =>
        simpa using ht.fun_pow (d'' + 2)
  have hsum_deriv :
      HasDerivAt
        (fun t : ℝ => ∑ k ∈ Finset.range (min m n + 1),
          (t : ℂ) ^ ((m - k) + (n - k)) *
            (α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
              ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ)))
        (∑ k ∈ Finset.range (min m n + 1),
          (if (m - k) + (n - k) = 1 then (1 : ℂ) else 0) *
            (α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
              ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ))) 0 := by
    exact HasDerivAt.fun_sum fun k _ => (hpow_deriv ((m - k) + (n - k))).mul_const _
  have hh := hsum_deriv.const_mul (Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ)
  have hprod := hg.mul hh
  have hval :
      0 * ((Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (min m n + 1),
          ((0 : ℝ) : ℂ) ^ ((m - k) + (n - k)) *
            (α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
              ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ))) +
      Complex.exp (-(((0 : ℝ) : ℂ) ^ 2 * (((‖α‖ ^ 2 / 2 : ℝ) : ℂ)))) *
        ((Real.sqrt ((m.factorial * n.factorial : ℕ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (min m n + 1),
            (if (m - k) + (n - k) = 1 then (1 : ℂ) else 0) *
              (α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
                ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ))) =
      if m = n + 1 then α * (Real.sqrt (m : ℝ) : ℂ)
      else if n = m + 1 then -(starRingEnd ℂ α) * (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ)
      else 0 := by
    simp only [zero_mul, zero_add, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0),
      neg_zero, Complex.exp_zero, one_mul]
    by_cases h1 : m = n + 1
    · subst h1
      simp only [↓reduceIte, show min (n + 1) n = n by omega]
      rw [Finset.sum_eq_single n]
      · simp only [Nat.add_sub_cancel_left, Nat.sub_self, add_zero, ↓reduceIte, one_mul, pow_one,
          pow_zero, mul_one, Nat.factorial_one, Nat.factorial_zero]
        have hsq : (Real.sqrt (((n + 1).factorial * n.factorial : ℕ) : ℝ) : ℂ) =
            (n.factorial : ℂ) * (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
          rw [Nat.factorial_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
          congr 1
          have hmul : (((n + 1) * n.factorial * n.factorial : ℕ) : ℝ) =
              ((n.factorial : ℝ) * (n.factorial : ℝ)) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hmul, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]
        rw [hsq, mul_div_assoc']
        have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn0]
      · intro k hk hne
        have hk' : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
        have hne1 : (n + 1 - k) + (n - k) ≠ 1 := by omega
        simp [hne1]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    · by_cases h2 : n = m + 1
      · subst h2
        simp only [h1, ↓reduceIte, show min m (m + 1) = m by omega]
        rw [Finset.sum_eq_single m]
        · simp only [Nat.sub_self, Nat.add_sub_cancel_left, zero_add, ↓reduceIte, one_mul,
            pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, mul_one]
          have hsq : (Real.sqrt ((m.factorial * (m + 1).factorial : ℕ) : ℝ) : ℂ) =
              (m.factorial : ℂ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) := by
            rw [Nat.factorial_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
            congr 1
            have hmul : ((m.factorial * ((m + 1) * m.factorial) : ℕ) : ℝ) =
                ((m.factorial : ℝ) * (m.factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hmul, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]
          rw [hsq, mul_div_assoc']
          have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm0]
        · intro k hk hne
          have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
          have hne1 : (m - k) + (m + 1 - k) ≠ 1 := by omega
          simp [hne1]
        · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
      · simp only [h1, h2, ↓reduceIte]
        have hzero : (∑ k ∈ Finset.range (min m n + 1),
            (if (m - k) + (n - k) = 1 then (1 : ℂ) else 0) *
              (α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
                ((k.factorial * (m - k).factorial * (n - k).factorial : ℕ) : ℂ))) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk' : k ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hne1 : (m - k) + (n - k) ≠ 1 := by omega
          simp [hne1]
        rw [hzero, mul_zero]
  rwa [hval] at hprod

/-! ## Section 3: Exact Two-Mode 50-50 Beam-Splitter Unitary `B₁₂` (Eq. 39) -/

/-- Real-symmetric Fock-space matrix element `⟨m₁, m₂ | B₁₂ | k₁, k₂⟩` of the 50-50 Hadamard
beam splitter mapping `|α₁⟩ ⊗ |α₂⟩ ↦ |(α₁ + α₂)/√2⟩ ⊗ |(α₁ - α₂)/√2⟩`. -/
private noncomputable def bsMat (m₁ m₂ k₁ k₂ : ℕ) : ℝ :=
  if m₁ + m₂ = k₁ + k₂ then
    let N := m₁ + m₂
    (Real.sqrt 2)⁻¹ ^ N *
      Real.sqrt ((m₁.factorial * m₂.factorial * k₁.factorial * k₂.factorial : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (min m₁ k₁ + 1),
        if m₁ + k₁ ≤ N + r then
          (-1 : ℝ) ^ (N + r - m₁ - k₁) /
            ((r.factorial * (m₁ - r).factorial * (k₁ - r).factorial *
              (N + r - m₁ - k₁).factorial : ℕ) : ℝ)
        else 0
  else 0

private lemma bsMat_symm (m₁ m₂ k₁ k₂ : ℕ) :
    bsMat m₁ m₂ k₁ k₂ = bsMat k₁ k₂ m₁ m₂ := by
  unfold bsMat
  by_cases h : m₁ + m₂ = k₁ + k₂
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
      ite_eq_left_iff.mpr (fun hn => absurd h.symm hn)]
    dsimp only
    rw [h, min_comm m₁ k₁]
    congr 1
    · congr 1
      have hfac : m₁.factorial * m₂.factorial * k₁.factorial * k₂.factorial =
          k₁.factorial * k₂.factorial * m₁.factorial * m₂.factorial := by ring
      rw [hfac]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hcond : (m₁ + k₁ ≤ k₁ + k₂ + r) ↔ (k₁ + m₁ ≤ k₁ + k₂ + r) := by rw [add_comm m₁ k₁]
      by_cases h1 : m₁ + k₁ ≤ k₁ + k₂ + r
      · have h2 : k₁ + m₁ ≤ k₁ + k₂ + r := hcond.mp h1
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
        have hsub : k₁ + k₂ + r - m₁ - k₁ = k₁ + k₂ + r - k₁ - m₁ := by omega
        rw [hsub]
        congr 2
        ring
      · have h2 : ¬ (k₁ + m₁ ≤ k₁ + k₂ + r) := mt hcond.mpr h1
        rw [ite_eq_right_iff.mpr (fun hy => absurd hy h1),
          ite_eq_right_iff.mpr (fun hy => absurd hy h2)]
  · rw [ite_eq_right_iff.mpr (fun hy => absurd hy h),
      ite_eq_right_iff.mpr (fun hy => absurd hy.symm h)]

/-- Action of the `N`-photon block of `bsMat` on the degree-`N` monomial basis
`x^k * y^(N - k) / √(k! * (N - k)!)`. -/
private lemma bsMat_action_monomial (m₁ m₂ : ℕ) (x y : ℂ) :
    (∑ k ∈ Finset.range (m₁ + m₂ + 1),
      (bsMat m₁ m₂ k (m₁ + m₂ - k) : ℂ) *
        (x ^ k * y ^ (m₁ + m₂ - k) /
          (Real.sqrt ((k.factorial * (m₁ + m₂ - k).factorial : ℕ) : ℝ) : ℂ))) =
    ((x + y) / (Real.sqrt 2 : ℂ)) ^ m₁ * ((x - y) / (Real.sqrt 2 : ℂ)) ^ m₂ /
      (Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ) := by
  set N := m₁ + m₂
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (bsMat m₁ m₂ k (N - k) : ℂ) *
        (x ^ k * y ^ (N - k) / (Real.sqrt ((k.factorial * (N - k).factorial : ℕ) : ℝ) : ℂ)) =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ N * (Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ)) *
        ∑ r ∈ Finset.range (min m₁ k + 1),
          if m₁ + k ≤ N + r then
            ((-1 : ℂ) ^ (N + r - m₁ - k) * x ^ k * y ^ (N - k)) /
              ((r.factorial * (m₁ - r).factorial * (k - r).factorial *
                (N + r - m₁ - k).factorial : ℕ) : ℂ)
          else 0 := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold bsMat
    have heq : m₁ + m₂ = k + (N - k) := by omega
    rw [ite_eq_left_iff.mpr (fun hn => absurd heq hn)]
    dsimp only
    have hsqrt_split :
        (Real.sqrt ((m₁.factorial * m₂.factorial * k.factorial * (N - k).factorial : ℕ) : ℝ) : ℂ) =
        (Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ) *
          (Real.sqrt ((k.factorial * (N - k).factorial : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      ring
    have hne : (Real.sqrt ((k.factorial * (N - k).factorial : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))).ne'
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_sum]
    rw [hsqrt_split]
    have hcancel :
        ((Real.sqrt 2 : ℂ)⁻¹ ^ N *
          ((Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ) *
            (Real.sqrt ((k.factorial * (N - k).factorial : ℕ) : ℝ) : ℂ)) *
          (∑ r ∈ Finset.range (min m₁ k + 1),
            ((if m₁ + k ≤ N + r then
              (-1 : ℝ) ^ (N + r - m₁ - k) /
                ((r.factorial * (m₁ - r).factorial * (k - r).factorial *
                  (N + r - m₁ - k).factorial : ℕ) : ℝ)
            else 0 : ℝ) : ℂ))) *
        (x ^ k * y ^ (N - k) / (Real.sqrt ((k.factorial * (N - k).factorial : ℕ) : ℝ) : ℂ)) =
        ((Real.sqrt 2 : ℂ)⁻¹ ^ N * (Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ)) *
          ((∑ r ∈ Finset.range (min m₁ k + 1),
            ((if m₁ + k ≤ N + r then
              (-1 : ℝ) ^ (N + r - m₁ - k) /
                ((r.factorial * (m₁ - r).factorial * (k - r).factorial *
                  (N + r - m₁ - k).factorial : ℕ) : ℝ)
            else 0 : ℝ) : ℂ)) * (x ^ k * y ^ (N - k))) := by
      field_simp [hne]
    rw [hcancel, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hdouble :
      (∑ k ∈ Finset.range (N + 1),
        ∑ r ∈ Finset.range (min m₁ k + 1),
          if m₁ + k ≤ N + r then
            ((-1 : ℂ) ^ (N + r - m₁ - k) * x ^ k * y ^ (N - k)) /
              ((r.factorial * (m₁ - r).factorial * (k - r).factorial *
                (N + r - m₁ - k).factorial : ℕ) : ℂ)
          else 0) =
      (∑ r ∈ Finset.range (m₁ + 1),
        x ^ r * y ^ (m₁ - r) / ((r.factorial * (m₁ - r).factorial : ℕ) : ℂ)) *
      (∑ r' ∈ Finset.range (m₂ + 1),
        x ^ r' * (-y) ^ (m₂ - r') / ((r'.factorial * (m₂ - r').factorial : ℕ) : ℂ)) := by
    have hstep1 :
        (∑ k ∈ Finset.range (N + 1),
          ∑ r ∈ Finset.range (min m₁ k + 1),
            if m₁ + k ≤ N + r then
              ((-1 : ℂ) ^ (N + r - m₁ - k) * x ^ k * y ^ (N - k)) /
                ((r.factorial * (m₁ - r).factorial * (k - r).factorial *
                  (N + r - m₁ - k).factorial : ℕ) : ℂ)
            else 0) =
        ∑ r ∈ Finset.range (m₁ + 1),
          ∑ k ∈ Finset.range (N + 1),
            if r ≤ k ∧ m₁ + k ≤ N + r then
              ((-1 : ℂ) ^ (N + r - m₁ - k) * x ^ k * y ^ (N - k)) /
                ((r.factorial * (m₁ - r).factorial * (k - r).factorial *
                  (N + r - m₁ - k).factorial : ℕ) : ℂ)
            else 0 := by
      rw [Finset.sum_comm (s := Finset.range (m₁ + 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_subset_zero_on_sdiff
        (Finset.range_mono (Nat.succ_le_succ (min_le_left m₁ k))) ?_ ?_
      · intro r hr
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
        have hnot : ¬ (r ≤ k ∧ m₁ + k ≤ N + r) := by omega
        simp [hnot]
      · intro r hr
        have hrk : r ≤ k := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (min_le_right _ _)
        simp [hrk]
    rw [hstep1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm1 : r ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.mul_sum]
    have hsplit : N + 1 = r + (m₂ + 1) + (m₁ - r) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
    have hzero1 :
        (∑ k ∈ Finset.range r,
          if r ≤ k ∧ m₁ + k ≤ N + r then
            ((-1 : ℂ) ^ (N + r - m₁ - k) * x ^ k * y ^ (N - k)) /
              ((r.factorial * (m₁ - r).factorial * (k - r).factorial *
                (N + r - m₁ - k).factorial : ℕ) : ℂ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hlt : ¬ r ≤ k := Nat.not_le_of_gt (Finset.mem_range.mp hk)
      simp [hlt]
    have hzero2 :
        (∑ j ∈ Finset.range (m₁ - r),
          if r ≤ r + (m₂ + 1) + j ∧ m₁ + (r + (m₂ + 1) + j) ≤ N + r then
            ((-1 : ℂ) ^ (N + r - m₁ - (r + (m₂ + 1) + j)) *
              x ^ (r + (m₂ + 1) + j) * y ^ (N - (r + (m₂ + 1) + j))) /
              ((r.factorial * (m₁ - r).factorial * ((r + (m₂ + 1) + j) - r).factorial *
                (N + r - m₁ - (r + (m₂ + 1) + j)).factorial : ℕ) : ℂ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (r ≤ r + (m₂ + 1) + j ∧ m₁ + (r + (m₂ + 1) + j) ≤ N + r) := by omega
      simp [hnot]
    rw [hzero1, zero_add, hzero2, add_zero]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    have hr'm2 : r' ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
    have hcond : r ≤ r + r' ∧ m₁ + (r + r') ≤ N + r := by omega
    rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
    have h1 : N + r - m₁ - (r + r') = m₂ - r' := by omega
    have h2 : r + r' - r = r' := by omega
    have h3 : N - (r + r') = (m₁ - r) + (m₂ - r') := by omega
    rw [h1, h2, h3, pow_add, pow_add, neg_eq_neg_one_mul y, mul_pow]
    push_cast
    ring
  rw [hdouble]
  have hbinom_div' : ∀ (a b : ℂ) (d : ℕ),
      (∑ j ∈ Finset.range (d + 1),
        a ^ j * b ^ (d - j) / ((j.factorial * (d - j).factorial : ℕ) : ℂ)) =
      (a + b) ^ d / (d.factorial : ℂ) := by
    intro a b d
    rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat := Nat.choose_mul_factorial_mul_factorial hjd
    have hcast : ((Nat.choose d j * j.factorial * (d - j).factorial : ℕ) : ℂ) = (d.factorial : ℂ) :=
      congrArg (Nat.cast : ℕ → ℂ) hnat
    push_cast at hcast ⊢
    have hd0 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdj0 : ((d - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_div_iff (mul_ne_zero hj0 hdj0) hd0, ← hcast]
    ring
  rw [hbinom_div' x y m₁, hbinom_div' x (-y) m₂, ← sub_eq_add_neg]
  have hsq : (Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ) ^ 2 =
      (m₁.factorial : ℂ) * (m₂.factorial : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hs0 : (Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))).ne'
  have hm10 : (m₁.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm20 : (m₂.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h20 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [div_pow, div_pow, show N = m₁ + m₂ from rfl, pow_add]
  field_simp [hs0, hm10, hm20, h20]
  rw [hsq]
  have hinv1 : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) ^ m₁ * (Real.sqrt 2 : ℂ) ^ m₁ = 1 := by
    rw [← mul_pow, one_div_mul_cancel h20, one_pow]
  have hinv2 : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) ^ m₂ * (Real.sqrt 2 : ℂ) ^ m₂ = 1 := by
    rw [← mul_pow, one_div_mul_cancel h20, one_pow]
  linear_combination
    ((m₁.factorial : ℂ) * (m₂.factorial : ℂ) * (x + y) ^ m₁ * (x - y) ^ m₂ *
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) ^ m₂ * (Real.sqrt 2 : ℂ) ^ m₂) * hinv1 +
    ((m₁.factorial : ℂ) * (m₂.factorial : ℂ) * (x + y) ^ m₁ * (x - y) ^ m₂) * hinv2

/-- Every `N`-photon block of `bsMat` is an involution: `(B^{(N)})^2 = I_{N+1}`. -/
private lemma bsMat_block_sq (N m₁ j : ℕ) (hm₁ : m₁ ≤ N) (hj : j ≤ N) :
    (∑ k ∈ Finset.range (N + 1),
      bsMat m₁ (N - m₁) k (N - k) * bsMat k (N - k) j (N - j)) =
    if m₁ = j then 1 else 0 := by
  have hpoly : ∀ x : ℂ,
      (∑ j' ∈ Finset.range (N + 1),
        ((∑ k ∈ Finset.range (N + 1),
          (bsMat m₁ (N - m₁) k (N - k) : ℂ) * (bsMat k (N - k) j' (N - j') : ℂ)) /
          (Real.sqrt ((j'.factorial * (N - j').factorial : ℕ) : ℝ) : ℂ)) * x ^ j') =
      ((1 : ℂ) / (Real.sqrt ((m₁.factorial * (N - m₁).factorial : ℕ) : ℝ) : ℂ)) * x ^ m₁ := by
    intro x
    have h1 :
        (∑ j' ∈ Finset.range (N + 1),
          ((∑ k ∈ Finset.range (N + 1),
            (bsMat m₁ (N - m₁) k (N - k) : ℂ) * (bsMat k (N - k) j' (N - j') : ℂ)) /
            (Real.sqrt ((j'.factorial * (N - j').factorial : ℕ) : ℝ) : ℂ)) * x ^ j') =
        ∑ k ∈ Finset.range (N + 1),
          (bsMat m₁ (N - m₁) k (N - k) : ℂ) *
            ∑ j' ∈ Finset.range (N + 1),
              (bsMat k (N - k) j' (N - j') : ℂ) *
                (x ^ j' * (1 : ℂ) ^ (N - j') /
                  (Real.sqrt ((j'.factorial * (N - j').factorial : ℕ) : ℝ) : ℂ)) := by
      simp_rw [Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [one_pow, mul_one]
      ring
    rw [h1]
    have hinner : ∀ k ∈ Finset.range (N + 1),
        (∑ j' ∈ Finset.range (N + 1),
          (bsMat k (N - k) j' (N - j') : ℂ) *
            (x ^ j' * (1 : ℂ) ^ (N - j') /
              (Real.sqrt ((j'.factorial * (N - j').factorial : ℕ) : ℝ) : ℂ))) =
        ((x + 1) / (Real.sqrt 2 : ℂ)) ^ k * ((x - 1) / (Real.sqrt 2 : ℂ)) ^ (N - k) /
          (Real.sqrt ((k.factorial * (N - k).factorial : ℕ) : ℝ) : ℂ) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hact := bsMat_action_monomial k (N - k) x 1
      have hadd : k + (N - k) = N := Nat.add_sub_of_le hkN
      simpa only [hadd] using hact
    rw [Finset.sum_congr rfl fun k hk => by rw [hinner k hk]]
    have hact2 := bsMat_action_monomial m₁ (N - m₁) ((x + 1) / (Real.sqrt 2 : ℂ))
      ((x - 1) / (Real.sqrt 2 : ℂ))
    have hadd : m₁ + (N - m₁) = N := Nat.add_sub_of_le hm₁
    rw [hadd] at hact2
    rw [hact2]
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h20 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hplus : ((x + 1) / (Real.sqrt 2 : ℂ) + (x - 1) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = x := by
      field_simp [h20]
      rw [h2]; ring
    have hminus : ((x + 1) / (Real.sqrt 2 : ℂ) - (x - 1) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ) = 1 := by
      field_simp [h20]
      rw [h2]; ring
    rw [hplus, hminus, one_pow, mul_one, one_div_mul_eq_div]
  let P : Polynomial ℂ := ∑ j' ∈ Finset.range (N + 1),
    Polynomial.C ((∑ k ∈ Finset.range (N + 1),
      (bsMat m₁ (N - m₁) k (N - k) : ℂ) * (bsMat k (N - k) j' (N - j') : ℂ)) /
      (Real.sqrt ((j'.factorial * (N - j').factorial : ℕ) : ℝ) : ℂ)) * Polynomial.X ^ j'
  let Q : Polynomial ℂ :=
    Polynomial.C ((1 : ℂ) / (Real.sqrt ((m₁.factorial * (N - m₁).factorial : ℕ) : ℝ) : ℂ)) *
      Polynomial.X ^ m₁
  have hPQ : P = Q := by
    apply Polynomial.funext
    intro x
    simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using hpoly x
  have hcoeff := congrArg (fun f : Polynomial ℂ => f.coeff j) hPQ
  simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    have hne : (Real.sqrt ((j.factorial * (N - j).factorial : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))).ne'
    have hC : (∑ k ∈ Finset.range (N + 1),
        (bsMat m₁ (N - m₁) k (N - k) : ℂ) * (bsMat k (N - k) j (N - j) : ℂ)) =
        if m₁ = j then 1 else 0 := by
      by_cases hmj : m₁ = j
      · subst hmj
        simp only [↓reduceIte] at hcoeff ⊢
        rw [div_eq_div_iff hne hne] at hcoeff
        exact mul_right_cancel₀ hne hcoeff
      · have hjm : j ≠ m₁ := Ne.symm hmj
        simp only [hjm, hmj, ↓reduceIte] at hcoeff ⊢
        exact (div_eq_zero_iff.mp hcoeff).resolve_right hne
    rw [← @RCLike.ofReal_inj ℂ]
    push_cast
    simpa [apply_ite] using hC
  · intro j' _ hne
    simp [Ne.symm hne]
  · intro hjnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjnot

/-- Raw action of `B₁₂` on a two-mode sequence `Ψ : TwoModeFockSpace` (finite sum per coordinate). -/
private noncomputable def bsFun (Ψ : TwoModeFockSpace) (p : ℕ × ℕ) : ℂ :=
  ∑ k ∈ Finset.range (p.1 + p.2 + 1),
    (bsMat p.1 p.2 k (p.1 + p.2 - k) : ℂ) * Ψ (k, p.1 + p.2 - k)

private lemma bsFun_slice_norm_sq (Ψ : TwoModeFockSpace) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), ‖bsFun Ψ (m, N - m)‖ ^ 2) =
    ∑ k ∈ Finset.range (N + 1), ‖Ψ (k, N - k)‖ ^ 2 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_sum, Complex.ofReal_sum]
  have hlhs : ∀ m ∈ Finset.range (N + 1),
      ((‖bsFun Ψ (m, N - m)‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ Finset.range (N + 1), ∑ k₂ ∈ Finset.range (N + 1),
          (bsMat m (N - m) k₁ (N - k₁) : ℂ) * (bsMat m (N - m) k₂ (N - k₂) : ℂ) *
            (starRingEnd ℂ (Ψ (k₁, N - k₁)) * Ψ (k₂, N - k₂)) := by
    intro m hm
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hadd : m + (N - m) = N := Nat.add_sub_of_le hmN
    rw [← conj_mul_self_eq_norm_sq]
    unfold bsFun
    simp only [hadd, map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  rw [Finset.sum_congr rfl hlhs]
  calc
    ∑ m ∈ Finset.range (N + 1), ∑ k₁ ∈ Finset.range (N + 1), ∑ k₂ ∈ Finset.range (N + 1),
        (bsMat m (N - m) k₁ (N - k₁) : ℂ) * (bsMat m (N - m) k₂ (N - k₂) : ℂ) *
          (starRingEnd ℂ (Ψ (k₁, N - k₁)) * Ψ (k₂, N - k₂))
      = ∑ k₁ ∈ Finset.range (N + 1), ∑ k₂ ∈ Finset.range (N + 1),
          (∑ m ∈ Finset.range (N + 1),
            (bsMat k₁ (N - k₁) m (N - m) : ℂ) * (bsMat m (N - m) k₂ (N - k₂) : ℂ)) *
          (starRingEnd ℂ (Ψ (k₁, N - k₁)) * Ψ (k₂, N - k₂)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [bsMat_symm k₁ (N - k₁) m (N - m)]
    _ = ∑ k₁ ∈ Finset.range (N + 1), ∑ k₂ ∈ Finset.range (N + 1),
          (if k₁ = k₂ then (1 : ℂ) else 0) *
          (starRingEnd ℂ (Ψ (k₁, N - k₁)) * Ψ (k₂, N - k₂)) := by
        refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
        have h1 : k₁ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
        have h2 : k₂ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
        have hsq := congrArg (Complex.ofReal : ℝ → ℂ) (bsMat_block_sq N k₁ k₂ h1 h2)
        simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hsq
        rw [hsq]
        split_ifs <;> simp
    _ = ∑ k ∈ Finset.range (N + 1), ((‖Ψ (k, N - k)‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_eq_single k]
        · simp [conj_mul_self_eq_norm_sq]
        · intro k₂ _ hne
          simp [Ne.symm hne]
        · intro hknot
          exact absurd hk hknot

/-- Bijection `ℕ × ℕ ≃ Σ N : ℕ, Fin (N + 1)` grouping two-mode Fock states by total photon number. -/
private def photonShellEquiv : (ℕ × ℕ) ≃ (Σ N : ℕ, Fin (N + 1)) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun q := (q.2.1, q.1 - q.2.1)
  left_inv p := by
    ext <;> dsimp
    exact Nat.add_sub_cancel_left _ _
  right_inv q := by
    cases q with
    | mk N k =>
      have hk : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
      have hN : k.1 + (N - k.1) = N := Nat.add_sub_of_le hk
      refine Sigma.ext hN ?_
      exact (Fin.heq_ext_iff (congrArg (· + 1) hN)).mpr rfl

private lemma bsFun_hasSum_norm_sq (Ψ : TwoModeFockSpace) :
    HasSum (fun p : ℕ × ℕ => ‖bsFun Ψ p‖ ^ 2) (‖Ψ‖ ^ 2) := by
  have hΨ : HasSum (fun p : ℕ × ℕ => ‖Ψ p‖ ^ 2) (‖Ψ‖ ^ 2) := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Ψ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    have hs := ((memℓp_two_iff Ψ).mp Ψ.2).hasSum
    rwa [← h] at hs
  have hΨ_sigma : HasSum (fun q : Σ N : ℕ, Fin (N + 1) => ‖Ψ (photonShellEquiv.symm q)‖ ^ 2)
      (‖Ψ‖ ^ 2) :=
    (photonShellEquiv.symm.hasSum_iff).mpr hΨ
  have hslice_sum : HasSum (fun N : ℕ => ∑ k : Fin (N + 1), ‖Ψ (k.1, N - k.1)‖ ^ 2) (‖Ψ‖ ^ 2) :=
    hΨ_sigma.sigma fun N => hasSum_fintype _
  have hslice_bs : HasSum (fun N : ℕ => ∑ m : Fin (N + 1), ‖bsFun Ψ (m.1, N - m.1)‖ ^ 2) (‖Ψ‖ ^ 2) := by
    refine hslice_sum.congr_fun fun N => ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => ‖Ψ (k, N - k)‖ ^ 2),
      Fin.sum_univ_eq_sum_range (fun m => ‖bsFun Ψ (m, N - m)‖ ^ 2)]
    exact bsFun_slice_norm_sq Ψ N
  have hbs_sigma : HasSum (fun q : Σ N : ℕ, Fin (N + 1) => ‖bsFun Ψ (photonShellEquiv.symm q)‖ ^ 2)
      (‖Ψ‖ ^ 2) := by
    have hsumm : Summable (fun q : Σ N : ℕ, Fin (N + 1) => ‖bsFun Ψ (photonShellEquiv.symm q)‖ ^ 2) :=
      (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨fun _ => (hasSum_fintype _).summable,
         hslice_bs.summable.congr fun N => (tsum_fintype _).symm⟩
    have h1 := hsumm.hasSum.sigma fun N => hasSum_fintype _
    have hval := h1.unique hslice_bs
    have hs := hsumm.hasSum
    rwa [hval] at hs
  exact (photonShellEquiv.symm.hasSum_iff).mp hbs_sigma

private lemma bsFun_memℓp (Ψ : TwoModeFockSpace) : Memℓp (bsFun Ψ) 2 :=
  (memℓp_two_iff _).mpr (bsFun_hasSum_norm_sq Ψ).summable

private lemma bsFun_invol (Ψ : TwoModeFockSpace) (p : ℕ × ℕ) :
    bsFun ⟨bsFun Ψ, bsFun_memℓp Ψ⟩ p = Ψ p := by
  rcases p with ⟨m₁, m₂⟩
  set N := m₁ + m₂
  unfold bsFun
  dsimp only
  have hexp :
      (∑ k ∈ Finset.range (N + 1),
        (bsMat m₁ m₂ k (N - k) : ℂ) *
          ∑ j ∈ Finset.range (k + (N - k) + 1),
            (bsMat k (N - k) j (k + (N - k) - j) : ℂ) * Ψ (j, k + (N - k) - j)) =
      ∑ j ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (N + 1),
          (bsMat m₁ (N - m₁) k (N - k) : ℂ) * (bsMat k (N - k) j (N - j) : ℂ)) * Ψ (j, N - j) := by
    have hsub : N - m₁ = m₂ := Nat.add_sub_cancel_left m₁ m₂
    have hinner : ∀ k ∈ Finset.range (N + 1),
        (bsMat m₁ m₂ k (N - k) : ℂ) *
          (∑ j ∈ Finset.range (k + (N - k) + 1),
            (bsMat k (N - k) j (k + (N - k) - j) : ℂ) * Ψ (j, k + (N - k) - j)) =
        ∑ j ∈ Finset.range (N + 1),
          ((bsMat m₁ (N - m₁) k (N - k) : ℂ) * (bsMat k (N - k) j (N - j) : ℂ)) * Ψ (j, N - j) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hadd : k + (N - k) = N := Nat.add_sub_of_le hkN
      rw [hadd, hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  rw [hexp]
  rw [Finset.sum_eq_single m₁]
  · have hsq := congrArg (Complex.ofReal : ℝ → ℂ)
      (bsMat_block_sq N m₁ m₁ (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, ↓reduceIte, Complex.ofReal_one] at hsq
    rw [hsq, one_mul, Nat.add_sub_cancel_left]
  · intro j hj hne
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsq := congrArg (Complex.ofReal : ℝ → ℂ)
      (bsMat_block_sq N m₁ j (Nat.le_add_right _ _) hjN)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Ne.symm hne, ↓reduceIte,
      Complex.ofReal_zero] at hsq
    rw [hsq, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right _ _))) hnot

/-- Exact infinite-dimensional 50-50 optical beam-splitter unitary `B₁₂` on `TwoModeFockSpace`
(Eq. 39), mapping `|α₁⟩ ⊗ |α₂⟩ ↦ |(α₁ + α₂)/√2⟩ ⊗ |(α₁ - α₂)/√2⟩`. -/
noncomputable def beamSplitter5050 : TwoModeFockSpace ≃ₗᵢ[ℂ] TwoModeFockSpace where
  toFun Ψ := ⟨bsFun Ψ, bsFun_memℓp Ψ⟩
  invFun Ψ := ⟨bsFun Ψ, bsFun_memℓp Ψ⟩
  map_add' Ψ Φ := by
    ext ⟨m₁, m₂⟩
    change bsFun (Ψ + Φ) (m₁, m₂) = bsFun Ψ (m₁, m₂) + bsFun Φ (m₁, m₂)
    unfold bsFun
    simp only [lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Ψ := by
    ext ⟨m₁, m₂⟩
    change bsFun (c • Ψ) (m₁, m₂) = c * bsFun Ψ (m₁, m₂)
    unfold bsFun
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  left_inv Ψ := by
    ext p
    exact bsFun_invol Ψ p
  right_inv Ψ := by
    ext p
    exact bsFun_invol Ψ p
  norm_map' Ψ := by
    change ‖(⟨bsFun Ψ, bsFun_memℓp Ψ⟩ : TwoModeFockSpace)‖ = ‖Ψ‖
    have hsq : ‖(⟨bsFun Ψ, bsFun_memℓp Ψ⟩ : TwoModeFockSpace)‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (⟨bsFun Ψ, bsFun_memℓp Ψ⟩ : TwoModeFockSpace)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h.trans (bsFun_hasSum_norm_sq Ψ).tsum_eq
    nlinarith [norm_nonneg (⟨bsFun Ψ, bsFun_memℓp Ψ⟩ : TwoModeFockSpace), norm_nonneg Ψ]

private lemma beamSplitter5050_symm :
    beamSplitter5050.symm = beamSplitter5050 := rfl

private lemma beamSplitter5050_selfAdjoint (Ψ Φ : TwoModeFockSpace) :
    ⟪beamSplitter5050 Ψ, Φ⟫_ℂ = ⟪Ψ, beamSplitter5050 Φ⟫_ℂ := by
  calc
    ⟪beamSplitter5050 Ψ, Φ⟫_ℂ
      = ⟪beamSplitter5050 (beamSplitter5050 Ψ), beamSplitter5050 Φ⟫_ℂ :=
        (beamSplitter5050.inner_map_map _ _).symm
    _ = ⟪Ψ, beamSplitter5050 Φ⟫_ℂ := by
        rw [show beamSplitter5050 (beamSplitter5050 Ψ) = Ψ from beamSplitter5050.left_inv Ψ]

private lemma beamSplitter5050_coherent (α₁ α₂ : ℂ) :
    beamSplitter5050 (fockTensor (coherentState α₁) (coherentState α₂)) =
      fockTensor (coherentState ((α₁ + α₂) / (Real.sqrt 2 : ℂ)))
        (coherentState ((α₁ - α₂) / (Real.sqrt 2 : ℂ))) := by
  ext ⟨m₁, m₂⟩
  change bsFun (fockTensor (coherentState α₁) (coherentState α₂)) (m₁, m₂) =
    coherentState ((α₁ + α₂) / (Real.sqrt 2 : ℂ)) m₁ *
      coherentState ((α₁ - α₂) / (Real.sqrt 2 : ℂ)) m₂
  unfold bsFun
  have hexp_par :
      (Real.exp (-(‖α₁‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α₂‖ ^ 2 / 2)) : ℂ) =
      (Real.exp (-(‖(α₁ + α₂) / (Real.sqrt 2 : ℂ)‖ ^ 2 / 2)) : ℂ) *
        (Real.exp (-(‖(α₁ - α₂) / (Real.sqrt 2 : ℂ)‖ ^ 2 / 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpar : ‖(α₁ + α₂) / (Real.sqrt 2 : ℂ)‖ ^ 2 + ‖(α₁ - α₂) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
        ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow, h2]
      have h1 : ‖α₁ + α₂‖ ^ 2 = (α₁.re + α₂.re) ^ 2 + (α₁.im + α₂.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have h2' : ‖α₁ - α₂‖ ^ 2 = (α₁.re - α₂.re) ^ 2 + (α₁.im - α₂.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have ha : ‖α₁‖ ^ 2 = α₁.re ^ 2 + α₁.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hb : ‖α₂‖ ^ 2 = α₂.re ^ 2 + α₂.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, h2', ha, hb]
      ring
    linarith
  have hfactor :
      (∑ k ∈ Finset.range (m₁ + m₂ + 1),
        (bsMat m₁ m₂ k (m₁ + m₂ - k) : ℂ) *
          (fockTensor (coherentState α₁) (coherentState α₂) (k, m₁ + m₂ - k))) =
      ((Real.exp (-(‖α₁‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α₂‖ ^ 2 / 2)) : ℂ)) *
        ∑ k ∈ Finset.range (m₁ + m₂ + 1),
          (bsMat m₁ m₂ k (m₁ + m₂ - k) : ℂ) *
            (α₁ ^ k * α₂ ^ (m₁ + m₂ - k) /
              (Real.sqrt ((k.factorial * (m₁ + m₂ - k).factorial : ℕ) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [fockTensor_apply, coherentState_apply]
    have hsqrt :
        (Real.sqrt (k.factorial : ℝ) : ℂ) * (Real.sqrt ((m₁ + m₂ - k).factorial : ℝ) : ℂ) =
        (Real.sqrt ((k.factorial * (m₁ + m₂ - k).factorial : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_mul]
    rw [div_mul_div_comm, hsqrt]
    ring
  rw [hfactor, bsMat_action_monomial, hexp_par]
  simp only [coherentState_apply]
  have hsqrt :
      (Real.sqrt (m₁.factorial : ℝ) : ℂ) * (Real.sqrt (m₂.factorial : ℝ) : ℂ) =
      (Real.sqrt ((m₁.factorial * m₂.factorial : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_mul]
  rw [div_mul_div_comm, hsqrt]
  ring

/-! ## Section 4: Optical Interferometer & Four-Outcome Fock-Space POVM (Eqs. 40–54) -/

private noncomputable def twoModeLocalIsometry (U₁ U₂ : FockSpace ≃ₗᵢ[ℂ] FockSpace) :
    TwoModeFockSpace →ₗᵢ[ℂ] TwoModeFockSpace :=
  let e : ℕ × ℕ → TwoModeFockSpace := fun p => fockTensor (U₁ (fockBasis p.1)) (U₂ (fockBasis p.2))
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro p q
    simp only [e, fockTensor_inner, LinearIsometryEquiv.inner_map_map]
    by_cases hp : p = q
    · subst hp
      simp [fockBasis_orthonormal.1]
    · simp only [hp, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h => hp (Prod.ext h1 h)
        simp [fockBasis_orthonormal.2 h2]
      · simp [fockBasis_orthonormal.2 h1]
  let V : ℕ × ℕ → ℂ →ₗᵢ[ℂ] TwoModeFockSpace := fun p =>
    spanUnitIsometry (e p) (he_orth.1 p)
  have hV : OrthogonalFamily ℂ (fun _ : ℕ × ℕ => ℂ) V := by
    intro p q hpq a b
    change ⟪a • e p, b • e q⟫_ℂ = 0
    simp [inner_smul_left, inner_smul_right, he_orth.2 hpq]
  hV.linearIsometry

private lemma twoModeLocalIsometry_basis (U₁ U₂ : FockSpace ≃ₗᵢ[ℂ] FockSpace) (m n : ℕ) :
    twoModeLocalIsometry U₁ U₂ (twoModeBasis m n) =
      fockTensor (U₁ (fockBasis m)) (U₂ (fockBasis n)) := by
  unfold twoModeLocalIsometry
  change (∑' p : ℕ × ℕ, (twoModeBasis m n p) •
      fockTensor (U₁ (fockBasis p.1)) (U₂ (fockBasis p.2))) =
    fockTensor (U₁ (fockBasis m)) (U₂ (fockBasis n))
  rw [tsum_eq_single (m, n)]
  · simp [twoModeBasis]
  · intro p hp
    simp [twoModeBasis, Pi.single_eq_of_ne hp]

private lemma twoMode_hasSum_basis (Ψ : TwoModeFockSpace) :
    HasSum (fun p : ℕ × ℕ => Ψ p • twoModeBasis p.1 p.2) Ψ := by
  have horth_basis : Orthonormal ℂ (fun p : ℕ × ℕ => twoModeBasis p.1 p.2) := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [twoModeBasis_inner_right]
    unfold twoModeBasis
    rw [lp.coeFn_single]
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  have horth : OrthogonalFamily ℂ (fun _ : ℕ × ℕ => ℂ)
      (fun p => spanUnitIsometry (twoModeBasis p.1 p.2) (horth_basis.1 p)) := by
    intro p q hpq a b
    change ⟪a • twoModeBasis p.1 p.2, b • twoModeBasis q.1 q.2⟫_ℂ = 0
    simp [inner_smul_left, inner_smul_right, horth_basis.2 hpq]
  have hV : Summable (fun p : ℕ × ℕ => Ψ p • twoModeBasis p.1 p.2) := horth.summable_of_lp Ψ
  have htsum : (∑' p : ℕ × ℕ, Ψ p • twoModeBasis p.1 p.2) = Ψ := by
    apply twoMode_ext_inner
    intro m n
    have hs : HasSum (fun p : ℕ × ℕ => ⟪twoModeBasis m n, Ψ p • twoModeBasis p.1 p.2⟫_ℂ)
        ⟪twoModeBasis m n, ∑' p : ℕ × ℕ, Ψ p • twoModeBasis p.1 p.2⟫_ℂ :=
      hV.hasSum.map (innerSL ℂ (twoModeBasis m n)) (continuous_const.inner continuous_id)
    rw [← hs.tsum_eq, twoModeBasis_inner_right]
    rw [tsum_eq_single (m, n)]
    · simp [inner_smul_right, twoModeBasis]
    · intro p hp
      simp [inner_smul_right, horth_basis.2 (Ne.symm hp)]
  have hs := hV.hasSum
  rwa [htsum] at hs

private lemma twoModeLocalIsometry_tensor (U₁ U₂ : FockSpace ≃ₗᵢ[ℂ] FockSpace)
    (ψ φ : FockSpace) :
    twoModeLocalIsometry U₁ U₂ (fockTensor ψ φ) = fockTensor (U₁ ψ) (U₂ φ) := by
  apply twoMode_ext_inner
  intro m n
  have hL : HasSum (fun p : ℕ × ℕ =>
      (ψ p.1 * φ p.2) * ⟪twoModeBasis m n, fockTensor (U₁ (fockBasis p.1)) (U₂ (fockBasis p.2))⟫_ℂ)
      ⟪twoModeBasis m n, twoModeLocalIsometry U₁ U₂ (fockTensor ψ φ)⟫_ℂ := by
    have h1 := ((twoMode_hasSum_basis (fockTensor ψ φ)).map
      (twoModeLocalIsometry U₁ U₂).toContinuousLinearMap
      (twoModeLocalIsometry U₁ U₂).continuous).map (innerSL ℂ (twoModeBasis m n))
      (continuous_const.inner continuous_id)
    refine h1.congr_fun fun p => ?_
    simp [map_smul, twoModeLocalIsometry_basis, inner_smul_right]
  have h1 : HasSum (fun a : ℕ => ψ a * (U₁ (fockBasis a) m)) (U₁ ψ m) := by
    have hs := ((fock_hasSum_basis ψ).map U₁.toLinearIsometry.toContinuousLinearMap U₁.continuous).map
      (innerSL ℂ (fockBasis m)) (continuous_const.inner continuous_id)
    rw [show (innerSL ℂ (fockBasis m)) (U₁.toLinearIsometry.toContinuousLinearMap ψ) = U₁ ψ m by
      simp [fockBasis_inner_right]] at hs
    refine hs.congr_fun fun a => ?_
    simp [map_smul, fockBasis_inner_right]
  have h2 : HasSum (fun b : ℕ => φ b * (U₂ (fockBasis b) n)) (U₂ φ n) := by
    have hs := ((fock_hasSum_basis φ).map U₂.toLinearIsometry.toContinuousLinearMap U₂.continuous).map
      (innerSL ℂ (fockBasis n)) (continuous_const.inner continuous_id)
    rw [show (innerSL ℂ (fockBasis n)) (U₂.toLinearIsometry.toContinuousLinearMap φ) = U₂ φ n by
      simp [fockBasis_inner_right]] at hs
    refine hs.congr_fun fun b => ?_
    simp [map_smul, fockBasis_inner_right]
  have h1_norm : Summable (fun a : ℕ => ‖ψ a * (U₁ (fockBasis a) m)‖) := by
    have hmul := lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) ψ (U₁.symm (fockBasis m))
    refine hmul.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
    rw [norm_mul]
    have hinner : U₁ (fockBasis a) m = starRingEnd ℂ (U₁.symm (fockBasis m) a) := by
      calc
        U₁ (fockBasis a) m = ⟪fockBasis m, U₁ (fockBasis a)⟫_ℂ := (fockBasis_inner_right m _).symm
        _ = ⟪U₁ (U₁.symm (fockBasis m)), U₁ (fockBasis a)⟫_ℂ := by rw [U₁.apply_symm_apply]
        _ = ⟪U₁.symm (fockBasis m), fockBasis a⟫_ℂ := U₁.inner_map_map _ _
        _ = starRingEnd ℂ (U₁.symm (fockBasis m) a) := fockBasis_inner_left _ a
    rw [hinner, RCLike.norm_conj]
  have h2_norm : Summable (fun b : ℕ => ‖φ b * (U₂ (fockBasis b) n)‖) := by
    have hmul := lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) φ (U₂.symm (fockBasis n))
    refine hmul.of_nonneg_of_le (fun _ => norm_nonneg _) fun b => ?_
    rw [norm_mul]
    have hinner : U₂ (fockBasis b) n = starRingEnd ℂ (U₂.symm (fockBasis n) b) := by
      calc
        U₂ (fockBasis b) n = ⟪fockBasis n, U₂ (fockBasis b)⟫_ℂ := (fockBasis_inner_right n _).symm
        _ = ⟪U₂ (U₂.symm (fockBasis n)), U₂ (fockBasis b)⟫_ℂ := by rw [U₂.apply_symm_apply]
        _ = ⟪U₂.symm (fockBasis n), fockBasis b⟫_ℂ := U₂.inner_map_map _ _
        _ = starRingEnd ℂ (U₂.symm (fockBasis n) b) := fockBasis_inner_left _ b
    rw [hinner, RCLike.norm_conj]
  have hR : HasSum (fun p : ℕ × ℕ =>
      (ψ p.1 * (U₁ (fockBasis p.1) m)) * (φ p.2 * (U₂ (fockBasis p.2) n)))
      (U₁ ψ m * U₂ φ n) := by
    rw [← h1.tsum_eq, ← h2.tsum_eq]
    have hprod := (tsum_mul_tsum_of_summable_norm h1_norm h2_norm).symm
    have hsumm : Summable (fun p : ℕ × ℕ =>
        (ψ p.1 * (U₁ (fockBasis p.1) m)) * (φ p.2 * (U₂ (fockBasis p.2) n))) :=
      (h1_norm.mul_of_nonneg h2_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
        fun p => by simp
    rw [← hprod]
    exact hsumm.hasSum
  rw [twoModeBasis_inner_right m n (fockTensor (U₁ ψ) (U₂ φ)), fockTensor_apply]
  refine hL.unique ?_
  refine hR.congr_fun fun p => ?_
  rw [twoModeBasis_inner_right, fockTensor_apply]
  ring

private lemma twoModeLocalIsometry_comp_symm (U₁ U₂ : FockSpace ≃ₗᵢ[ℂ] FockSpace)
    (Ψ : TwoModeFockSpace) :
    twoModeLocalIsometry U₁.symm U₂.symm (twoModeLocalIsometry U₁ U₂ Ψ) = Ψ := by
  have h1 := ((twoMode_hasSum_basis Ψ).map (twoModeLocalIsometry U₁ U₂).toContinuousLinearMap
    (twoModeLocalIsometry U₁ U₂).continuous).map
    (twoModeLocalIsometry U₁.symm U₂.symm).toContinuousLinearMap
    (twoModeLocalIsometry U₁.symm U₂.symm).continuous
  refine h1.unique ?_
  refine (twoMode_hasSum_basis Ψ).congr_fun fun p => ?_
  simp [map_smul, twoModeLocalIsometry_basis, twoModeLocalIsometry_tensor, fockTensor_basis]

/-- Tensor product `U₁ ⊗ U₂` of two single-mode bosonic unitaries on `TwoModeFockSpace`. -/
noncomputable def twoModeUnitary (U₁ U₂ : FockSpace ≃ₗᵢ[ℂ] FockSpace) :
    TwoModeFockSpace ≃ₗᵢ[ℂ] TwoModeFockSpace :=
  LinearIsometryEquiv.ofLinearIsometry (twoModeLocalIsometry U₁ U₂)
    (twoModeLocalIsometry U₁.symm U₂.symm).toLinearMap
    (LinearMap.ext fun Ψ => by
      simpa using twoModeLocalIsometry_comp_symm U₁.symm U₂.symm Ψ)
    (LinearMap.ext fun Ψ => twoModeLocalIsometry_comp_symm U₁ U₂ Ψ)

private lemma twoModeUnitary_tensor (U₁ U₂ : FockSpace ≃ₗᵢ[ℂ] FockSpace) (ψ φ : FockSpace) :
    twoModeUnitary U₁ U₂ (fockTensor ψ φ) = fockTensor (U₁ ψ) (U₂ φ) :=
  twoModeLocalIsometry_tensor U₁ U₂ ψ φ

/-- Full optical interferometer unitary of Section III (Fig. 3 & Eqs. 38–44):
50-50 beam splitter `B₁₂` followed by arm displacements `D(-α₁/√2) ⊗ D(-α₂/√2)`. -/
noncomputable def opticalInterferometer (α₁ α₂ : ℂ) :
    TwoModeFockSpace ≃ₗᵢ[ℂ] TwoModeFockSpace :=
  beamSplitter5050.trans
    (twoModeUnitary (weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))))
      (weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ)))))

/-- Isometric vacuum-ancilla embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |0⟩` into `TwoModeFockSpace`. -/
private noncomputable def vacuumEmbed : FockSpace →ₗᵢ[ℂ] TwoModeFockSpace where
  toFun ψ := fockTensor ψ (fockBasis 0)
  map_add' ψ φ := by ext ⟨m, n⟩; simp [add_mul]
  map_smul' c ψ := by ext ⟨m, n⟩; simp [mul_assoc]
  norm_map' ψ := by
    change ‖fockTensor ψ (fockBasis 0)‖ = ‖ψ‖
    rw [fockTensor_norm, fockBasis_orthonormal.1 0, mul_one]

/-- Boolean indicator of the 4 disjoint photon-number click regions for two on/off detectors:
- `0`: arm 1 vacuum (`n₁ = 0`), arm 2 click (`n₂ ≠ 0`)  (`P₁`, Eq. 40)
- `1`: arm 1 click (`n₁ ≠ 0`), arm 2 vacuum (`n₂ = 0`)  (`P₂`, Eq. 41)
- `2`: both vacuum (`n₁ = 0 ∧ n₂ = 0`)                  (`P₃`, Eq. 42)
- `3`: both click (`n₁ ≠ 0 ∧ n₂ ≠ 0`)                   (`P₄`, Eq. 43) -/
private def detectorRegionBool (outcome : Fin 4) (p : ℕ × ℕ) : Bool :=
  match outcome.1 with
  | 0 => decide (p.1 = 0 ∧ p.2 ≠ 0)
  | 1 => decide (p.1 ≠ 0 ∧ p.2 = 0)
  | 2 => decide (p.1 = 0 ∧ p.2 = 0)
  | _ => decide (p.1 ≠ 0 ∧ p.2 ≠ 0)

private lemma detectorProj_memℓp (outcome : Fin 4) (Ψ : TwoModeFockSpace) :
    Memℓp (fun p : ℕ × ℕ => if detectorRegionBool outcome p then Ψ p else 0) 2 := by
  rw [memℓp_two_iff]
  refine ((memℓp_two_iff Ψ).mp Ψ.2).of_nonneg_of_le (fun _ => sq_nonneg _) fun p => ?_
  split_ifs <;> simp

private noncomputable def detectorProj (outcome : Fin 4) :
    TwoModeFockSpace →L[ℂ] TwoModeFockSpace :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => ⟨fun p => if detectorRegionBool outcome p then Ψ p else 0,
        detectorProj_memℓp outcome Ψ⟩
      map_add' := fun Ψ Φ => by
        ext p
        change (if detectorRegionBool outcome p then Ψ p + Φ p else 0) =
          (if detectorRegionBool outcome p then Ψ p else 0) +
            (if detectorRegionBool outcome p then Φ p else 0)
        split_ifs <;> simp
      map_smul' := fun c Ψ => by
        ext p
        change (if detectorRegionBool outcome p then c * Ψ p else 0) =
          c * (if detectorRegionBool outcome p then Ψ p else 0)
        split_ifs <;> simp }
    1
    (fun Ψ => by
      change ‖(⟨fun p => if detectorRegionBool outcome p then Ψ p else 0,
        detectorProj_memℓp outcome Ψ⟩ : TwoModeFockSpace)‖ ≤ 1 * ‖Ψ‖
      rw [one_mul]
      have hsq : ‖(⟨fun p => if detectorRegionBool outcome p then Ψ p else 0,
          detectorProj_memℓp outcome Ψ⟩ : TwoModeFockSpace)‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (⟨fun p => if detectorRegionBool outcome p then Ψ p else 0,
            detectorProj_memℓp outcome Ψ⟩ : TwoModeFockSpace)
        have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Ψ
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
        rw [h1, h2]
        refine Summable.tsum_le_tsum (fun p => by split_ifs <;> simp)
          ((memℓp_two_iff _).mp (detectorProj_memℓp outcome Ψ))
          ((memℓp_two_iff Ψ).mp Ψ.2)
      nlinarith [norm_nonneg (⟨fun p => if detectorRegionBool outcome p then Ψ p else 0,
          detectorProj_memℓp outcome Ψ⟩ : TwoModeFockSpace), norm_nonneg Ψ])

private lemma detectorProj_apply (outcome : Fin 4) (Ψ : TwoModeFockSpace) (p : ℕ × ℕ) :
    detectorProj outcome Ψ p = if detectorRegionBool outcome p then Ψ p else 0 := rfl

private lemma detectorProj_sum_eq_id :
    detectorProj 0 + detectorProj 1 + detectorProj 2 + detectorProj 3 =
      ContinuousLinearMap.id ℂ TwoModeFockSpace := by
  ext Ψ ⟨m, n⟩
  simp only [add_apply, ContinuousLinearMap.id_apply, lp.coeFn_add,
    Pi.add_apply, detectorProj_apply, detectorRegionBool]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

private lemma detectorProj_selfAdjoint (outcome : Fin 4) (Ψ Φ : TwoModeFockSpace) :
    ⟪Ψ, detectorProj outcome Φ⟫_ℂ = ⟪detectorProj outcome Ψ, Φ⟫_ℂ := by
  rw [twoMode_inner_eq_tsum, twoMode_inner_eq_tsum]
  refine tsum_congr fun p => ?_
  simp only [detectorProj_apply]
  split_ifs <;> simp

private lemma detectorProj_idempotent (outcome : Fin 4) (Ψ : TwoModeFockSpace) :
    detectorProj outcome (detectorProj outcome Ψ) = detectorProj outcome Ψ := by
  ext p
  simp only [detectorProj_apply]
  split_ifs <;> rfl

/-- Four-outcome optical photodetection POVM operators `Π₁, Π₂, Π₃, Π₄ : FockSpace →L[ℂ] FockSpace`
(Eqs. 40–54) realized directly as `W† Q_k W` where `W = (D(-α₁/√2) ⊗ D(-α₂/√2)) ∘ B₁₂ ∘ (· ⊗ |0⟩)`. -/
noncomputable def opticalPOVM (α₁ α₂ : ℂ) (outcome : Fin 4) : FockSpace →L[ℂ] FockSpace :=
  let W : FockSpace →L[ℂ] TwoModeFockSpace :=
    (opticalInterferometer α₁ α₂).toLinearIsometry.toContinuousLinearMap.comp
      vacuumEmbed.toContinuousLinearMap
  (ContinuousLinearMap.adjoint W).comp ((detectorProj outcome).comp W)

private lemma detectorProj_inner_tensor (u₁ u₂ v₁ v₂ : FockSpace) :
    ⟪fockTensor u₁ u₂, detectorProj 0 (fockTensor v₁ v₂)⟫_ℂ =
      (starRingEnd ℂ (u₁ 0) * v₁ 0) * (⟪u₂, v₂⟫_ℂ - starRingEnd ℂ (u₂ 0) * v₂ 0) ∧
    ⟪fockTensor u₁ u₂, detectorProj 1 (fockTensor v₁ v₂)⟫_ℂ =
      (⟪u₁, v₁⟫_ℂ - starRingEnd ℂ (u₁ 0) * v₁ 0) * (starRingEnd ℂ (u₂ 0) * v₂ 0) ∧
    ⟪fockTensor u₁ u₂, detectorProj 2 (fockTensor v₁ v₂)⟫_ℂ =
      (starRingEnd ℂ (u₁ 0) * v₁ 0) * (starRingEnd ℂ (u₂ 0) * v₂ 0) ∧
    ⟪fockTensor u₁ u₂, detectorProj 3 (fockTensor v₁ v₂)⟫_ℂ =
      (⟪u₁, v₁⟫_ℂ - starRingEnd ℂ (u₁ 0) * v₁ 0) *
        (⟪u₂, v₂⟫_ℂ - starRingEnd ℂ (u₂ 0) * v₂ 0) := by
  have hnorm_inner : ∀ a b : FockSpace, Summable (fun m : ℕ => ‖starRingEnd ℂ (a m) * b m‖) :=
    fun a b => (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) a b).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun m => by simp
  have htail : ∀ a b : FockSpace,
      (∑' m : ℕ, if m ≠ 0 then starRingEnd ℂ (a m) * b m else 0) =
        ⟪a, b⟫_ℂ - starRingEnd ℂ (a 0) * b 0 := by
    intro a b
    rw [fock_inner_eq_tsum, eq_sub_iff_add_eq]
    have hsingle : HasSum (fun m : ℕ => if m = 0 then starRingEnd ℂ (a m) * b m else 0)
        (starRingEnd ℂ (a 0) * b 0) :=
      (hasSum_ite_eq 0 (starRingEnd ℂ (a 0) * b 0)).congr_fun fun m => by
        by_cases hm : m = 0 <;> simp [hm]
    have hsne : Summable (fun m : ℕ => if m ≠ 0 then starRingEnd ℂ (a m) * b m else 0) :=
      Summable.of_norm ((hnorm_inner a b).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        split_ifs
        · exact le_rfl
        · simp; positivity)
    have hfull : Summable (fun m : ℕ => starRingEnd ℂ (a m) * b m) :=
      Summable.of_norm (hnorm_inner a b)
    have hadd : HasSum (fun m : ℕ => starRingEnd ℂ (a m) * b m)
        ((∑' m : ℕ, if m ≠ 0 then starRingEnd ℂ (a m) * b m else 0) +
          starRingEnd ℂ (a 0) * b 0) :=
      (hsne.hasSum.add hsingle).congr_fun fun m => by by_cases hm : m = 0 <;> simp [hm]
    exact hadd.unique hfull.hasSum
  have hfactor : ∀ (P Q : ℕ → Bool),
      (∑' p : ℕ × ℕ,
        starRingEnd ℂ (u₁ p.1 * u₂ p.2) *
          if (P p.1 && Q p.2) then v₁ p.1 * v₂ p.2 else 0) =
      (∑' m : ℕ, if P m then starRingEnd ℂ (u₁ m) * v₁ m else 0) *
        (∑' n : ℕ, if Q n then starRingEnd ℂ (u₂ n) * v₂ n else 0) := by
    intro P Q
    have hn1 : Summable (fun m : ℕ => ‖if P m then starRingEnd ℂ (u₁ m) * v₁ m else 0‖) :=
      (hnorm_inner u₁ v₁).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        split_ifs
        · exact le_rfl
        · simp; positivity
    have hn2 : Summable (fun n : ℕ => ‖if Q n then starRingEnd ℂ (u₂ n) * v₂ n else 0‖) :=
      (hnorm_inner u₂ v₂).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs
        · exact le_rfl
        · simp; positivity
    rw [tsum_mul_tsum_of_summable_norm hn1 hn2]
    refine tsum_congr fun p => ?_
    cases hP : P p.1 <;> cases hQ : Q p.2 <;> simp [map_mul]
    ring
  have hsingle0 : ∀ (a b : FockSpace),
      (∑' m : ℕ, if decide (m = 0) then starRingEnd ℂ (a m) * b m else 0) =
        starRingEnd ℂ (a 0) * b 0 := by
    intro a b
    have hs : HasSum (fun m : ℕ => if decide (m = 0) then starRingEnd ℂ (a m) * b m else 0)
        (starRingEnd ℂ (a 0) * b 0) :=
      (hasSum_ite_eq 0 (starRingEnd ℂ (a 0) * b 0)).congr_fun fun m => by
        by_cases hm : m = 0 <;> simp [hm]
    exact hs.tsum_eq
  have hne0 : ∀ (a b : FockSpace),
      (∑' m : ℕ, if decide (m ≠ 0) then starRingEnd ℂ (a m) * b m else 0) =
        ⟪a, b⟫_ℂ - starRingEnd ℂ (a 0) * b 0 := by
    intro a b
    simpa only [decide_eq_true_eq] using htail a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoMode_inner_eq_tsum]
    have h := hfactor (fun m => decide (m = 0)) (fun n => decide (n ≠ 0))
    rw [hsingle0, hne0] at h
    rw [← h]
    refine tsum_congr fun p => ?_
    simp [detectorProj_apply, detectorRegionBool]
  · rw [twoMode_inner_eq_tsum]
    have h := hfactor (fun m => decide (m ≠ 0)) (fun n => decide (n = 0))
    rw [hne0, hsingle0] at h
    rw [← h]
    refine tsum_congr fun p => ?_
    simp [detectorProj_apply, detectorRegionBool]
  · rw [twoMode_inner_eq_tsum]
    have h := hfactor (fun m => decide (m = 0)) (fun n => decide (n = 0))
    rw [hsingle0, hsingle0] at h
    rw [← h]
    refine tsum_congr fun p => ?_
    simp [detectorProj_apply, detectorRegionBool]
  · rw [twoMode_inner_eq_tsum]
    have h := hfactor (fun m => decide (m ≠ 0)) (fun n => decide (n ≠ 0))
    rw [hne0, hne0] at h
    rw [← h]
    refine tsum_congr fun p => ?_
    simp [detectorProj_apply, detectorRegionBool]

/-- Normal-ordered coherent-state factor `R_j(γ, δ) = exp(-(γ* - α_j*)(δ - α_j)/2)` (Eq. 47). -/
private noncomputable def normalOrderedR (α γ δ : ℂ) : ℂ :=
  Complex.exp (-((starRingEnd ℂ γ - starRingEnd ℂ α) * (δ - α)) / 2)

private lemma optical_vacuum_overlap_eq_R (α γ δ : ℂ) :
    let u := weylDisplacement (-(α / (Real.sqrt 2 : ℂ))) (coherentState (γ / (Real.sqrt 2 : ℂ)))
    let v := weylDisplacement (-(α / (Real.sqrt 2 : ℂ))) (coherentState (δ / (Real.sqrt 2 : ℂ)))
    starRingEnd ℂ (u 0) * v 0 =
      ⟪coherentState (γ / (Real.sqrt 2 : ℂ)), coherentState (δ / (Real.sqrt 2 : ℂ))⟫_ℂ *
        normalOrderedR α γ δ := by
  dsimp only
  have hu : starRingEnd ℂ ((weylDisplacement (-(α / (Real.sqrt 2 : ℂ)))
      (coherentState (γ / (Real.sqrt 2 : ℂ)))) 0) =
      ⟪coherentState (γ / (Real.sqrt 2 : ℂ)), coherentState (α / (Real.sqrt 2 : ℂ))⟫_ℂ := by
    rw [← fockBasis_inner_right, inner_conj_symm, weylDisplacement_adjoint, neg_neg,
      weylDisplacement_vacuum]
  have hv : (weylDisplacement (-(α / (Real.sqrt 2 : ℂ)))
      (coherentState (δ / (Real.sqrt 2 : ℂ)))) 0 =
      ⟪coherentState (α / (Real.sqrt 2 : ℂ)), coherentState (δ / (Real.sqrt 2 : ℂ))⟫_ℂ := by
    rw [← fockBasis_inner_right, ← weylDisplacement_adjoint (α / (Real.sqrt 2 : ℂ)),
      weylDisplacement_vacuum]
  rw [hu, hv, coherentState_inner, coherentState_inner, coherentState_inner]
  unfold normalOrderedR
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_div : ∀ z : ℂ, ((‖z / (Real.sqrt 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) / 2 := by
    intro z
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, h2]
    push_cast; rfl
  have hα2 : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := conj_mul_self_eq_norm_sq α
  have hconj2 : starRingEnd ℂ (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hsq2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hmul_div : ∀ a b : ℂ, (a / (Real.sqrt 2 : ℂ)) * (b / (Real.sqrt 2 : ℂ)) = a * b / 2 := by
    intro a b
    rw [div_mul_div_comm, hsq2C]
  simp only [map_div₀, hconj2, Complex.ofReal_div, Complex.ofReal_add, hnorm_div,
    Complex.ofReal_ofNat]
  rw [hmul_div, hmul_div, hmul_div]
  linear_combination (1 / 2 : ℂ) * hα2

private lemma coherentState_half_sq (γ δ : ℂ) :
    ⟪coherentState (γ / (Real.sqrt 2 : ℂ)), coherentState (δ / (Real.sqrt 2 : ℂ))⟫_ℂ *
      ⟪coherentState (γ / (Real.sqrt 2 : ℂ)), coherentState (δ / (Real.sqrt 2 : ℂ))⟫_ℂ =
    ⟪coherentState γ, coherentState δ⟫_ℂ := by
  rw [coherentState_inner, coherentState_inner, ← Complex.exp_add]
  congr 1
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_div : ∀ z : ℂ, ((‖z / (Real.sqrt 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) / 2 := by
    intro z
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, h2]
    push_cast; rfl
  have hconj2 : starRingEnd ℂ (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hsq2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  simp only [map_div₀, hconj2, Complex.ofReal_div, Complex.ofReal_add, hnorm_div,
    Complex.ofReal_ofNat]
  rw [div_mul_div_comm, hsq2C]
  ring

private lemma opticalPOVM_coherent_matrix_elems (α₁ α₂ γ δ : ℂ) :
    let R₁ := normalOrderedR α₁ γ δ
    let R₂ := normalOrderedR α₂ γ δ
    ⟪coherentState γ, opticalPOVM α₁ α₂ 0 (coherentState δ)⟫_ℂ =
      ⟪coherentState γ, coherentState δ⟫_ℂ * (R₁ - R₁ * R₂) ∧
    ⟪coherentState γ, opticalPOVM α₁ α₂ 1 (coherentState δ)⟫_ℂ =
      ⟪coherentState γ, coherentState δ⟫_ℂ * (R₂ - R₁ * R₂) ∧
    ⟪coherentState γ, opticalPOVM α₁ α₂ 2 (coherentState δ)⟫_ℂ =
      ⟪coherentState γ, coherentState δ⟫_ℂ * (R₁ * R₂) ∧
    ⟪coherentState γ, opticalPOVM α₁ α₂ 3 (coherentState δ)⟫_ℂ =
      ⟪coherentState γ, coherentState δ⟫_ℂ * (1 - R₁ - R₂ + R₁ * R₂) := by
  dsimp only
  have hW : ∀ z : ℂ,
      opticalInterferometer α₁ α₂ (vacuumEmbed (coherentState z)) =
        fockTensor
          (weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))) (coherentState (z / (Real.sqrt 2 : ℂ))))
          (weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ))) (coherentState (z / (Real.sqrt 2 : ℂ)))) := by
    intro z
    unfold opticalInterferometer vacuumEmbed
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, ← coherentState_zero, beamSplitter5050_coherent, add_zero, sub_zero,
      twoModeUnitary_tensor]
  have hinner_eq : ∀ outcome : Fin 4,
      ⟪coherentState γ, opticalPOVM α₁ α₂ outcome (coherentState δ)⟫_ℂ =
        ⟪fockTensor
            (weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))) (coherentState (γ / (Real.sqrt 2 : ℂ))))
            (weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ))) (coherentState (γ / (Real.sqrt 2 : ℂ)))),
          detectorProj outcome (fockTensor
            (weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))) (coherentState (δ / (Real.sqrt 2 : ℂ))))
            (weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ))) (coherentState (δ / (Real.sqrt 2 : ℂ)))))⟫_ℂ := by
    intro outcome
    unfold opticalPOVM
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪opticalInterferometer α₁ α₂ (vacuumEmbed (coherentState γ)),
      detectorProj outcome (opticalInterferometer α₁ α₂ (vacuumEmbed (coherentState δ)))⟫_ℂ = _
    rw [hW γ, hW δ]
  have hdet := detectorProj_inner_tensor
    (weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))) (coherentState (γ / (Real.sqrt 2 : ℂ))))
    (weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ))) (coherentState (γ / (Real.sqrt 2 : ℂ))))
    (weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))) (coherentState (δ / (Real.sqrt 2 : ℂ))))
    (weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ))) (coherentState (δ / (Real.sqrt 2 : ℂ))))
  have hu1 : ⟪weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))) (coherentState (γ / (Real.sqrt 2 : ℂ))),
      weylDisplacement (-(α₁ / (Real.sqrt 2 : ℂ))) (coherentState (δ / (Real.sqrt 2 : ℂ)))⟫_ℂ =
      ⟪coherentState (γ / (Real.sqrt 2 : ℂ)), coherentState (δ / (Real.sqrt 2 : ℂ))⟫_ℂ :=
    (weylDisplacement _).inner_map_map _ _
  have hu2 : ⟪weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ))) (coherentState (γ / (Real.sqrt 2 : ℂ))),
      weylDisplacement (-(α₂ / (Real.sqrt 2 : ℂ))) (coherentState (δ / (Real.sqrt 2 : ℂ)))⟫_ℂ =
      ⟪coherentState (γ / (Real.sqrt 2 : ℂ)), coherentState (δ / (Real.sqrt 2 : ℂ))⟫_ℂ :=
    (weylDisplacement _).inner_map_map _ _
  have hR1 := optical_vacuum_overlap_eq_R α₁ γ δ
  have hR2 := optical_vacuum_overlap_eq_R α₂ γ δ
  have hsq := coherentState_half_sq γ δ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinner_eq 0, hdet.1, hu2, hR1, hR2]
    linear_combination (normalOrderedR α₁ γ δ - normalOrderedR α₁ γ δ * normalOrderedR α₂ γ δ) * hsq
  · rw [hinner_eq 1, hdet.2.1, hu1, hR1, hR2]
    linear_combination (normalOrderedR α₂ γ δ - normalOrderedR α₁ γ δ * normalOrderedR α₂ γ δ) * hsq
  · rw [hinner_eq 2, hdet.2.2.1, hR1, hR2]
    linear_combination (normalOrderedR α₁ γ δ * normalOrderedR α₂ γ δ) * hsq
  · rw [hinner_eq 3, hdet.2.2.2, hu1, hu2, hR1, hR2]
    linear_combination (1 - normalOrderedR α₁ γ δ - normalOrderedR α₂ γ δ +
      normalOrderedR α₁ γ δ * normalOrderedR α₂ γ δ) * hsq

/-- **Theorem 1 (Infinite-Dimensional Fock-Space Coherent States, Weyl Displacement `D(α)`,
and 50-50 Beam-Splitter Unitary `B₁₂`, Sec. III Eqs. 34–39)**:
Establishes from first principles in infinite-dimensional bosonic Fock space `ℓ²(ℕ, ℂ)` and
two-mode Fock space `ℓ²(ℕ × ℕ, ℂ)`:
1. Coherent states `|α⟩` have unit norm `‖|α⟩‖ = 1`, exact overlap
   `⟨α | β⟩ = exp(α* β - (|α|² + |β|²)/2)`, squared overlap `|⟨α | β⟩|² = exp(-‖α - β‖²)`,
   and `P`-mode tensor-product Gaussian radial kernel `∏_p |⟨α₁ p | α₂ p⟩|² = exp(-∑_p ‖α₁ p - α₂ p‖²)`
   (Eqs. 34–37).
2. The Weyl displacement `weylDisplacement α : FockSpace ≃ₗᵢ[ℂ] FockSpace` is a genuine unitary
   operator with inverse/adjoint `weylDisplacement (-α)`, exact Weyl CCR group law
   `D(α) D(β) = exp((α β* - α* β)/2) D(α + β)`, exact coherent-state action
   `D(α) |β⟩ = exp((α β* - α* β)/2) |α + β⟩` (`D(α) |0⟩ = |α⟩`), and exact Fock-space generator
   derivative `d/dt ⟨m | D(tα) | n⟩|_{t=0} = ⟨m | (α a† - α* a) | n⟩` (Eq. 38).
3. The two-mode 50-50 beam splitter `beamSplitter5050 : TwoModeFockSpace ≃ₗᵢ[ℂ] TwoModeFockSpace`
   is a self-adjoint unitary involution mapping
   `|α₁⟩ ⊗ |α₂⟩ ↦ |(α₁ + α₂)/√2⟩ ⊗ |(α₁ - α₂)/√2⟩` (Eq. 39). -/
theorem fock_coherent_weyl_and_beamsplitter :
    (∀ α : ℂ, ‖coherentState α‖ = 1 ∧ ⟪coherentState α, coherentState α⟫_ℂ = 1) ∧
    (∀ α β : ℂ,
      ⟪coherentState α, coherentState β⟫_ℂ =
        Complex.exp (starRingEnd ℂ α * β - (((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ)) ∧
      ‖⟪coherentState α, coherentState β⟫_ℂ‖ ^ 2 = Real.exp (-(‖α - β‖ ^ 2))) ∧
    (∀ {P : ℕ} (α₁ α₂ : Fin P → ℂ),
      (∏ p : Fin P, ‖⟪coherentState (α₁ p), coherentState (α₂ p)⟫_ℂ‖ ^ 2) =
        Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2))) ∧
    (∀ α β : ℂ, ∀ φ ψ : FockSpace,
      (weylDisplacement α).symm = weylDisplacement (-α) ∧
      ⟪weylDisplacement α φ, ψ⟫_ℂ = ⟪φ, weylDisplacement (-α) ψ⟫_ℂ ∧
      weylDisplacement α (weylDisplacement β ψ) =
        Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2) •
          weylDisplacement (α + β) ψ ∧
      weylDisplacement α (coherentState β) =
        Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2) •
          coherentState (α + β) ∧
      weylDisplacement α (fockBasis 0) = coherentState α) ∧
    (∀ (α : ℂ) (m n : ℕ),
      HasDerivAt (fun t : ℝ => ⟪fockBasis m, weylDisplacement ((t : ℂ) * α) (fockBasis n)⟫_ℂ)
        (if m = n + 1 then α * (Real.sqrt (m : ℝ) : ℂ)
         else if n = m + 1 then -(starRingEnd ℂ α) * (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ)
         else 0) 0) ∧
    (beamSplitter5050.symm = beamSplitter5050 ∧
      (∀ Ψ Φ : TwoModeFockSpace,
        ⟪beamSplitter5050 Ψ, Φ⟫_ℂ = ⟪Ψ, beamSplitter5050 Φ⟫_ℂ) ∧
      (∀ α₁ α₂ : ℂ,
        beamSplitter5050 (fockTensor (coherentState α₁) (coherentState α₂)) =
          fockTensor (coherentState ((α₁ + α₂) / (Real.sqrt 2 : ℂ)))
            (coherentState ((α₁ - α₂) / (Real.sqrt 2 : ℂ))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    refine ⟨coherentState_norm_eq_one α, ?_⟩
    rw [inner_self_eq_norm_sq_to_K, coherentState_norm_eq_one]
    simp
  · intro α β
    exact ⟨coherentState_inner α β, coherentState_norm_sq_overlap α β⟩
  · intro P α₁ α₂
    simp_rw [coherentState_norm_sq_overlap, ← Real.exp_sum, Finset.sum_neg_distrib]
  · intro α β φ ψ
    exact ⟨weylDisplacement_symm α, weylDisplacement_adjoint α φ ψ,
      weylDisplacement_weyl_law α β ψ, weylDisplacement_coherent α β,
      weylDisplacement_vacuum α⟩
  · exact weylDisplacement_generator_hasDerivAt
  · exact ⟨beamSplitter5050_symm, beamSplitter5050_selfAdjoint, beamSplitter5050_coherent⟩

/-- **Theorem 2 (Four-Outcome Optical Photodetection POVM on Bosonic Fock Space & Radial Kernel
Recovery, Sec. III Eqs. 40–54)**:
For all coherent reference states `α₁, α₂ : ℂ`, the Fock-space optical POVM operators
`opticalPOVM α₁ α₂ k : FockSpace →L[ℂ] FockSpace` (`k = 0, 1, 2, 3` for `Π₁, Π₂, Π₃, Π₄`) satisfy:
1. Exact operator completeness `Π₁ + Π₂ + Π₃ + Π₄ = I` on infinite-dimensional `FockSpace`,
   self-adjointness, and positivity `0 ≤ (⟨ψ | Π_k | ψ⟩).re` for all `ψ ∈ FockSpace` (Eqs. 40–44).
2. Exact normal-ordered coherent-state matrix elements matching Eqs. (45)–(51) for all `γ, δ ∈ ℂ`.
3. Exact four-outcome Born probabilities on `|α₁⟩` and `|α₂⟩` reproducing Eqs. (52)–(54):
   - `⟨α₁ | Π₁ | α₁⟩ = ⟨α₂ | Π₂ | α₂⟩ = 1 - exp(-‖α₁ - α₂‖² / 2)`,
   - `⟨α₂ | Π₁ | α₂⟩ = ⟨α₁ | Π₂ | α₁⟩ = 0` (unambiguous discrimination),
   - `⟨α₁ | Π₃ | α₁⟩ = ⟨α₂ | Π₃ | α₂⟩ = exp(-‖α₁ - α₂‖² / 2)`,
   - `⟨α₁ | Π₄ | α₁⟩ = ⟨α₂ | Π₄ | α₂⟩ = 0`,
   and squaring the outcome-3 probability recovers the exact Gaussian radial kernel
   `((⟨α₁ | Π₃ | α₁⟩).re)² = |⟨α₁ | α₂⟩|² = exp(-‖α₁ - α₂‖²)` (and `P`-mode tensor product). -/
theorem optical_fock_povm_radial_kernel :
    (∀ α₁ α₂ : ℂ,
      opticalPOVM α₁ α₂ 0 + opticalPOVM α₁ α₂ 1 + opticalPOVM α₁ α₂ 2 + opticalPOVM α₁ α₂ 3 =
        ContinuousLinearMap.id ℂ FockSpace) ∧
    (∀ (α₁ α₂ : ℂ) (k : Fin 4) (φ ψ : FockSpace),
      ⟪φ, opticalPOVM α₁ α₂ k ψ⟫_ℂ = ⟪opticalPOVM α₁ α₂ k φ, ψ⟫_ℂ ∧
      0 ≤ (⟪ψ, opticalPOVM α₁ α₂ k ψ⟫_ℂ).re) ∧
    (∀ α₁ α₂ γ δ : ℂ,
      let R₁ := Complex.exp (-((starRingEnd ℂ γ - starRingEnd ℂ α₁) * (δ - α₁)) / 2)
      let R₂ := Complex.exp (-((starRingEnd ℂ γ - starRingEnd ℂ α₂) * (δ - α₂)) / 2)
      ⟪coherentState γ, opticalPOVM α₁ α₂ 0 (coherentState δ)⟫_ℂ =
        ⟪coherentState γ, coherentState δ⟫_ℂ * (R₁ - R₁ * R₂) ∧
      ⟪coherentState γ, opticalPOVM α₁ α₂ 1 (coherentState δ)⟫_ℂ =
        ⟪coherentState γ, coherentState δ⟫_ℂ * (R₂ - R₁ * R₂) ∧
      ⟪coherentState γ, opticalPOVM α₁ α₂ 2 (coherentState δ)⟫_ℂ =
        ⟪coherentState γ, coherentState δ⟫_ℂ * (R₁ * R₂) ∧
      ⟪coherentState γ, opticalPOVM α₁ α₂ 3 (coherentState δ)⟫_ℂ =
        ⟪coherentState γ, coherentState δ⟫_ℂ * (1 - R₁ - R₂ + R₁ * R₂)) ∧
    (∀ α₁ α₂ : ℂ,
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 0 (coherentState α₁)⟫_ℂ =
        ((1 - Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 0 (coherentState α₂)⟫_ℂ = 0 ∧
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 1 (coherentState α₁)⟫_ℂ = 0 ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 1 (coherentState α₂)⟫_ℂ =
        ((1 - Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 2 (coherentState α₁)⟫_ℂ =
        ((Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 2 (coherentState α₂)⟫_ℂ =
        ((Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 3 (coherentState α₁)⟫_ℂ = 0 ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 3 (coherentState α₂)⟫_ℂ = 0 ∧
      ((⟪coherentState α₁, opticalPOVM α₁ α₂ 2 (coherentState α₁)⟫_ℂ).re) ^ 2 =
        ‖⟪coherentState α₁, coherentState α₂⟫_ℂ‖ ^ 2) ∧
    (∀ {P : ℕ} (α₁ α₂ : Fin P → ℂ),
      (∏ p : Fin P,
        ((⟪coherentState (α₁ p), opticalPOVM (α₁ p) (α₂ p) 2 (coherentState (α₁ p))⟫_ℂ).re) ^ 2) =
        Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2))) := by
  have hcomp : ∀ α₁ α₂ : ℂ,
      opticalPOVM α₁ α₂ 0 + opticalPOVM α₁ α₂ 1 + opticalPOVM α₁ α₂ 2 + opticalPOVM α₁ α₂ 3 =
        ContinuousLinearMap.id ℂ FockSpace := by
    intro α₁ α₂
    let W : FockSpace →L[ℂ] TwoModeFockSpace :=
      (opticalInterferometer α₁ α₂).toLinearIsometry.toContinuousLinearMap.comp
        vacuumEmbed.toContinuousLinearMap
    have hW_iso : ∀ φ ψ : FockSpace, ⟪W φ, W ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
      intro φ ψ
      change ⟪opticalInterferometer α₁ α₂ (vacuumEmbed φ),
        opticalInterferometer α₁ α₂ (vacuumEmbed ψ)⟫_ℂ = ⟪φ, ψ⟫_ℂ
      rw [(opticalInterferometer α₁ α₂).inner_map_map, vacuumEmbed.inner_map_map]
    ext ψ n
    have hsum :
        (opticalPOVM α₁ α₂ 0 + opticalPOVM α₁ α₂ 1 + opticalPOVM α₁ α₂ 2 + opticalPOVM α₁ α₂ 3) ψ =
          (ContinuousLinearMap.adjoint W) ((detectorProj 0 + detectorProj 1 + detectorProj 2 + detectorProj 3) (W ψ)) := by
      unfold opticalPOVM
      simp [W, map_add]
    rw [hsum, detectorProj_sum_eq_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    rw [← fockBasis_inner_right, ← fockBasis_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hW_iso]
  have hpos : ∀ (α₁ α₂ : ℂ) (k : Fin 4) (φ ψ : FockSpace),
      ⟪φ, opticalPOVM α₁ α₂ k ψ⟫_ℂ = ⟪opticalPOVM α₁ α₂ k φ, ψ⟫_ℂ ∧
      0 ≤ (⟪ψ, opticalPOVM α₁ α₂ k ψ⟫_ℂ).re := by
    intro α₁ α₂ k φ ψ
    let W : FockSpace →L[ℂ] TwoModeFockSpace :=
      (opticalInterferometer α₁ α₂).toLinearIsometry.toContinuousLinearMap.comp
        vacuumEmbed.toContinuousLinearMap
    constructor
    · unfold opticalPOVM
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_left]
      exact detectorProj_selfAdjoint k (W φ) (W ψ)
    · unfold opticalPOVM
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      change 0 ≤ (⟪W ψ, detectorProj k (W ψ)⟫_ℂ).re
      have hsq : ⟪W ψ, detectorProj k (W ψ)⟫_ℂ = ⟪detectorProj k (W ψ), detectorProj k (W ψ)⟫_ℂ := by
        calc
          ⟪W ψ, detectorProj k (W ψ)⟫_ℂ
            = ⟪W ψ, detectorProj k (detectorProj k (W ψ))⟫_ℂ := by rw [detectorProj_idempotent]
          _ = ⟪detectorProj k (W ψ), detectorProj k (W ψ)⟫_ℂ := detectorProj_selfAdjoint k _ _
      rw [hsq, inner_self_eq_norm_sq_to_K]
      change 0 ≤ ((‖detectorProj k (W ψ)‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
  have hborn : ∀ α₁ α₂ : ℂ,
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 0 (coherentState α₁)⟫_ℂ =
        ((1 - Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 0 (coherentState α₂)⟫_ℂ = 0 ∧
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 1 (coherentState α₁)⟫_ℂ = 0 ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 1 (coherentState α₂)⟫_ℂ =
        ((1 - Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 2 (coherentState α₁)⟫_ℂ =
        ((Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 2 (coherentState α₂)⟫_ℂ =
        ((Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) ∧
      ⟪coherentState α₁, opticalPOVM α₁ α₂ 3 (coherentState α₁)⟫_ℂ = 0 ∧
      ⟪coherentState α₂, opticalPOVM α₁ α₂ 3 (coherentState α₂)⟫_ℂ = 0 ∧
      ((⟪coherentState α₁, opticalPOVM α₁ α₂ 2 (coherentState α₁)⟫_ℂ).re) ^ 2 =
        ‖⟪coherentState α₁, coherentState α₂⟫_ℂ‖ ^ 2 := by
    intro α₁ α₂
    have h1 := opticalPOVM_coherent_matrix_elems α₁ α₂ α₁ α₁
    have h2 := opticalPOVM_coherent_matrix_elems α₁ α₂ α₂ α₂
    have hn1 : ⟪coherentState α₁, coherentState α₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, coherentState_norm_eq_one]; simp
    have hn2 : ⟪coherentState α₂, coherentState α₂⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, coherentState_norm_eq_one]; simp
    have hRself : ∀ α : ℂ, normalOrderedR α α α = 1 := by
      intro α; unfold normalOrderedR; simp
    have hRcross1 : normalOrderedR α₂ α₁ α₁ = ((Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) := by
      unfold normalOrderedR
      rw [Complex.ofReal_exp]
      congr 1
      have hmul : (starRingEnd ℂ α₁ - starRingEnd ℂ α₂) * (α₁ - α₂) =
          ((‖α₁ - α₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [← map_sub, conj_mul_self_eq_norm_sq]
      rw [hmul]
      push_cast
      ring
    have hRcross2 : normalOrderedR α₁ α₂ α₂ = ((Real.exp (-(‖α₁ - α₂‖ ^ 2 / 2)) : ℝ) : ℂ) := by
      unfold normalOrderedR
      rw [Complex.ofReal_exp]
      congr 1
      have hmul : (starRingEnd ℂ α₂ - starRingEnd ℂ α₁) * (α₂ - α₁) =
          ((‖α₁ - α₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [← map_sub, conj_mul_self_eq_norm_sq, norm_sub_rev]
      rw [hmul]
      push_cast
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1.1, hn1, hRself, hRcross1]; push_cast; ring
    · rw [h2.1, hn2, hRself, hRcross2]; ring
    · rw [h1.2.1, hn1, hRself, hRcross1]; ring
    · rw [h2.2.1, hn2, hRself, hRcross2]; push_cast; ring
    · rw [h1.2.2.1, hn1, hRself, hRcross1]; ring
    · rw [h2.2.2.1, hn2, hRself, hRcross2]; ring
    · rw [h1.2.2.2, hn1, hRself, hRcross1]; ring
    · rw [h2.2.2.2, hn2, hRself, hRcross2]; ring
    · rw [h1.2.2.1, hn1, hRself, hRcross1, one_mul, one_mul, Complex.ofReal_re,
        coherentState_norm_sq_overlap, sq, ← Real.exp_add]
      congr 1; ring
  refine ⟨hcomp, hpos, opticalPOVM_coherent_matrix_elems, hborn, ?_⟩
  intro P α₁ α₂
  have hterm : ∀ p : Fin P,
      ((⟪coherentState (α₁ p), opticalPOVM (α₁ p) (α₂ p) 2 (coherentState (α₁ p))⟫_ℂ).re) ^ 2 =
        Real.exp (-(‖α₁ p - α₂ p‖ ^ 2)) := by
    intro p
    rw [(hborn (α₁ p) (α₂ p)).2.2.2.2.2.2.2.2, coherentState_norm_sq_overlap]
  simp_rw [hterm, ← Real.exp_sum, Finset.sum_neg_distrib]

/-! ## Section 5: Continuous-Measure Klauder–Gazeau Generalized Coherent-State RKHS (Eqs. 64–75) -/

/-- Normalization factor `N(x) = ∑' n, ‖ψ n x‖²` of generalized coherent states (Eq. 67). -/
@[expose] noncomputable def genNorm {X : Type*} (ψ : ℕ → X → ℂ) (x : X) : ℝ :=
  ∑' n : ℕ, ‖ψ n x‖ ^ 2

private lemma genCoherentInf_memℓp {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2)) (x : X) :
    Memℓp (fun n : ℕ => starRingEnd ℂ (ψ n x) / (Real.sqrt (genNorm ψ x) : ℂ)) 2 := by
  rw [memℓp_two_iff]
  have hdiv : Summable (fun n : ℕ => ‖ψ n x‖ ^ 2 / genNorm ψ x) :=
    (hSumm x).div_const (genNorm ψ x)
  refine hdiv.congr fun n => ?_
  rw [norm_div, div_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (show 0 ≤ genNorm ψ x from tsum_nonneg fun _ => sq_nonneg _)]

/-- Infinite-dimensional Klauder–Gazeau generalized coherent state
`|x⟩ = (1 / √N(x)) ∑' n, ψ_n*(x) |n⟩` in `FockSpace` (Eq. 66). -/
noncomputable def genCoherentInf {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2)) (x : X) : FockSpace :=
  ⟨fun n : ℕ => starRingEnd ℂ (ψ n x) / (Real.sqrt (genNorm ψ x) : ℂ),
    genCoherentInf_memℓp ψ hSumm x⟩

@[simp] private lemma genCoherentInf_apply {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2)) (x : X) (n : ℕ) :
    genCoherentInf ψ hSumm x n = starRingEnd ℂ (ψ n x) / (Real.sqrt (genNorm ψ x) : ℂ) := rfl

/-- Infinite-dimensional generalized coherent-state reproducing kernel
`K(x', x) = √(N(x) N(x')) ⟨x | x'⟩` (Eq. 74). -/
@[expose] noncomputable def genKernelInf {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2)) (x' x : X) : ℂ :=
  ((Real.sqrt (genNorm ψ x * genNorm ψ x') : ℝ) : ℂ) *
    ⟪genCoherentInf ψ hSumm x, genCoherentInf ψ hSumm x'⟫_ℂ

private lemma genCoherentInf_norm_eq_one {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2))
    (hPos : ∀ x, 0 < genNorm ψ x) (x : X) :
    ‖genCoherentInf ψ hSumm x‖ = 1 := by
  have hsq : ‖genCoherentInf ψ hSumm x‖ ^ 2 = 1 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (genCoherentInf ψ hSumm x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h]
    have hterm : (fun n : ℕ => ‖genCoherentInf ψ hSumm x n‖ ^ 2) =
        fun n : ℕ => ‖ψ n x‖ ^ 2 / genNorm ψ x := by
      ext n
      simp only [genCoherentInf_apply, norm_div, div_pow, RCLike.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hPos x).le]
    rw [hterm, tsum_div_const]
    exact div_self (hPos x).ne'
  nlinarith [norm_nonneg (genCoherentInf ψ hSumm x)]

private lemma genCoherentInf_basis_correspondence {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2))
    (hPos : ∀ x, 0 < genNorm ψ x) (n : ℕ) (x : X) :
    ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, fockBasis n⟫_ℂ = ψ n x := by
  rw [fockBasis_inner_left, genCoherentInf_apply, map_div₀, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hne : ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hPos x)).ne'
  exact mul_div_cancel₀ _ hne

private lemma genCoherentInf_hasSum_eval {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2))
    (hPos : ∀ x, 0 < genNorm ψ x) (v : FockSpace) (x : X) :
    HasSum (fun n : ℕ => v n * ψ n x)
      (((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) (genCoherentInf ψ hSumm x) v).mul_left
    ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ)
  refine h.congr_fun fun n => ?_
  have hne : ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hPos x)).ne'
  simp only [RCLike.inner_apply, genCoherentInf_apply, map_div₀, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  field_simp [hne]

private lemma genKernelInf_eq_tsum {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2))
    (hPos : ∀ x, 0 < genNorm ψ x) (x' x : X) :
    genKernelInf ψ hSumm x' x = ∑' n : ℕ, ψ n x * starRingEnd ℂ (ψ n x') := by
  unfold genKernelInf
  rw [fock_inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hsx : ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hPos x)).ne'
  have hsx' : ((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hPos x')).ne'
  rw [Real.sqrt_mul (hPos x).le, Complex.ofReal_mul]
  simp only [genCoherentInf_apply, map_div₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  field_simp [hsx, hsx']

private lemma genKernelInf_conj_symm {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2)) (x' x : X) :
    starRingEnd ℂ (genKernelInf ψ hSumm x' x) = genKernelInf ψ hSumm x x' := by
  unfold genKernelInf
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm, mul_comm (genNorm ψ x)]

private lemma genKernelInf_finite_psd {X : Type*} (ψ : ℕ → X → ℂ)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2))
    (hPos : ∀ x, 0 < genNorm ψ x) {k : ℕ} (xs : Fin k → X) (c : Fin k → ℂ) :
    0 ≤ (∑ i : Fin k, ∑ j : Fin k,
      starRingEnd ℂ (c i) * genKernelInf ψ hSumm (xs j) (xs i) * c j).re := by
  have hsumm_pair : ∀ i j : Fin k,
      Summable (fun n : ℕ => starRingEnd ℂ (c i) * (ψ n (xs i) * starRingEnd ℂ (ψ n (xs j))) * c j) := by
    intro i j
    have hi := (lp.summable_inner (𝕜 := ℂ) (genCoherentInf ψ hSumm (xs i))
      (genCoherentInf ψ hSumm (xs j)))
    have hscaled := hi.mul_left
      (starRingEnd ℂ (c i) * c j * ((Real.sqrt (genNorm ψ (xs i) * genNorm ψ (xs j)) : ℝ) : ℂ))
    refine hscaled.congr fun n => ?_
    have hs1 : ((Real.sqrt (genNorm ψ (xs i)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hPos (xs i))).ne'
    have hs2 : ((Real.sqrt (genNorm ψ (xs j)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hPos (xs j))).ne'
    rw [Real.sqrt_mul (hPos (xs i)).le, Complex.ofReal_mul]
    simp only [RCLike.inner_apply, genCoherentInf_apply, map_div₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    field_simp [hs1, hs2]
  have hquad :
      (∑ i : Fin k, ∑ j : Fin k,
        starRingEnd ℂ (c i) * genKernelInf ψ hSumm (xs j) (xs i) * c j) =
      ∑' n : ℕ, ((‖∑ j : Fin k, c j * starRingEnd ℂ (ψ n (xs j))‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [genKernelInf_eq_tsum ψ hSumm hPos, ← tsum_mul_left, ← tsum_mul_right]
    have hswap1 : ∀ i : Fin k,
        (∑ j : Fin k, ∑' n : ℕ, starRingEnd ℂ (c i) * (ψ n (xs i) * starRingEnd ℂ (ψ n (xs j))) * c j) =
        ∑' n : ℕ, ∑ j : Fin k, starRingEnd ℂ (c i) * (ψ n (xs i) * starRingEnd ℂ (ψ n (xs j))) * c j :=
      fun i => (Summable.tsum_finsetSum fun j _ => hsumm_pair i j).symm
    simp_rw [hswap1]
    have hsumm_i : ∀ i : Fin k,
        Summable (fun n : ℕ => ∑ j : Fin k,
          starRingEnd ℂ (c i) * (ψ n (xs i) * starRingEnd ℂ (ψ n (xs j))) * c j) :=
      fun i => (hasSum_sum fun j _ => (hsumm_pair i j).hasSum).summable
    rw [← Summable.tsum_finsetSum fun i _ => hsumm_i i]
    refine tsum_congr fun n => ?_
    rw [← conj_mul_self_eq_norm_sq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hquad]
  have hsumm_norm : Summable (fun n : ℕ => ‖∑ j : Fin k, c j * starRingEnd ℂ (ψ n (xs j))‖ ^ 2) := by
    have hsum : Summable (fun n : ℕ => ∑ i : Fin k, ∑ j : Fin k,
        starRingEnd ℂ (c i) * (ψ n (xs i) * starRingEnd ℂ (ψ n (xs j))) * c j) :=
      (hasSum_sum fun i _ => hasSum_sum fun j _ => (hsumm_pair i j).hasSum).summable
    have hre := Complex.reCLM.summable hsum
    refine hre.congr fun n => ?_
    have heq : (∑ i : Fin k, ∑ j : Fin k,
        starRingEnd ℂ (c i) * (ψ n (xs i) * starRingEnd ℂ (ψ n (xs j))) * c j) =
        ((‖∑ j : Fin k, c j * starRingEnd ℂ (ψ n (xs j))‖ ^ 2 : ℝ) : ℂ) := by
      rw [← conj_mul_self_eq_norm_sq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    change (∑ i : Fin k, ∑ j : Fin k,
      starRingEnd ℂ (c i) * (ψ n (xs i) * starRingEnd ℂ (ψ n (xs j))) * c j).re = _
    rw [heq, Complex.ofReal_re]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  exact tsum_nonneg fun _ => sq_nonneg _

/-- Core isometric transform `FockSpace →ₗᵢ[ℂ] L²(X, μ)` and a.e. pointwise identification
for arbitrary continuous-measure Klauder–Gazeau generalized coherent states (Eqs. 64–75). -/
private lemma genCoherentInf_continuous_rkhs_core {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ψ : ℕ → X → ℂ) (hMem : ∀ n, MemLp (ψ n) 2 μ)
    (horth : ∀ m n : ℕ, ∫ x, starRingEnd ℂ (ψ m x) * ψ n x ∂μ = if m = n then 1 else 0)
    (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2))
    (hPos : ∀ x, 0 < genNorm ψ x) :
    (∀ v : FockSpace,
      MemLp (fun x => ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ) 2 μ) ∧
    (∀ u v : FockSpace,
      Integrable (fun x =>
        ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ * (genNorm ψ x : ℂ)) μ ∧
      ∫ x, ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ * (genNorm ψ x : ℂ) ∂μ =
        ⟪u, v⟫_ℂ) ∧
    (∀ x : X, MemLp (fun x' => genKernelInf ψ hSumm x x') 2 μ) ∧
    (∀ (v : FockSpace) (x : X),
      let f : X → ℂ := fun y =>
        ((Real.sqrt (genNorm ψ y) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm y, v⟫_ℂ
      ∫ x', genKernelInf ψ hSumm x' x * f x' ∂μ = f x ∧
      ∫ x', starRingEnd ℂ (genKernelInf ψ hSumm x x') * f x' ∂μ = f x) := by
  let e : ℕ → Lp ℂ 2 μ := fun n => (hMem n).toLp (ψ n)
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [L2.inner_def]
    have hae : (fun x => ⟪e m x, e n x⟫_ℂ) =ᵐ[μ] (fun x => starRingEnd ℂ (ψ m x) * ψ n x) := by
      filter_upwards [(hMem m).coeFn_toLp, (hMem n).coeFn_toLp] with x hxm hxn
      simp only [e, RCLike.inner_apply, hxm, hxn, mul_comm]
    rw [integral_congr_ae hae, horth m n]
  let V : ℕ → ℂ →ₗᵢ[ℂ] Lp ℂ 2 μ := fun n => spanUnitIsometry (e n) (he_orth.1 n)
  have hV : OrthogonalFamily ℂ (fun _ : ℕ => ℂ) V := by
    intro m n hmn a b
    change ⟪a • e m, b • e n⟫_ℂ = 0
    simp [inner_smul_left, inner_smul_right, he_orth.2 hmn]
  let T : FockSpace →ₗᵢ[ℂ] Lp ℂ 2 μ := hV.linearIsometry
  have hT_basis : ∀ n : ℕ, T (fockBasis n) = e n := by
    intro n
    change (∑' k : ℕ, (fockBasis n k) • e k) = e n
    rw [tsum_eq_single n]
    · simp [fockBasis]
    · intro k hkn
      simp [fockBasis, Pi.single_eq_of_ne hkn]
  have hT_ae : ∀ v : FockSpace,
      (⇑(T v) : X → ℂ) =ᵐ[μ]
        (fun x => ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ) := by
    intro v
    have hsum_Lp : HasSum (fun n : ℕ => v n • e n) (T v) := by
      have h1 := (fock_hasSum_basis v).map T.toContinuousLinearMap T.continuous
      refine h1.congr_fun fun n => ?_
      simp [map_smul, hT_basis n]
    have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, v n • e n) atTop (𝓝 (T v)) :=
      hsum_Lp.tendsto_sum_nat
    obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
    have hfin_ae : ∀ᵐ x ∂μ, ∀ N : ℕ,
        (⇑(∑ n ∈ Finset.range N, v n • e n : Lp ℂ 2 μ) x) = ∑ n ∈ Finset.range N, v n * ψ n x := by
      rw [ae_all_iff]
      intro N
      have hsum_coe := Lp.coeFn_fun_finsetSum (Finset.range N) (fun n => v n • e n)
      have hterm_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, (⇑(v n • e n) : X → ℂ) x = v n * ψ n x := by
        rw [ae_all_iff]
        intro n
        filter_upwards [Lp.coeFn_smul (v n) (e n), (hMem n).coeFn_toLp] with x hx1 hx2
        simp [e, hx1, hx2]
      filter_upwards [hsum_coe, hterm_ae] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun n _ => hx2 n
    filter_upwards [hns_ae, hfin_ae] with x hx_lim hx_fin
    have hx_sub : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (ns k), v n * ψ n x)
        atTop (𝓝 ((⇑(T v) : X → ℂ) x)) := by
      refine hx_lim.congr fun k => ?_
      exact hx_fin (ns k)
    have hx_pt : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (ns k), v n * ψ n x)
        atTop (𝓝 (((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ)) :=
      (genCoherentInf_hasSum_eval ψ hSumm hPos v x).tendsto_sum_nat.comp hns.tendsto_atTop
    exact tendsto_nhds_unique hx_sub hx_pt
  have hMem_f : ∀ v : FockSpace,
      MemLp (fun x => ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ) 2 μ :=
    fun v => (Lp.memLp (T v)).ae_eq (hT_ae v)
  have hres : ∀ u v : FockSpace,
      Integrable (fun x =>
        ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ * (genNorm ψ x : ℂ)) μ ∧
      ∫ x, ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ * (genNorm ψ x : ℂ) ∂μ =
        ⟪u, v⟫_ℂ := by
    intro u v
    have hae : (fun x => ⟪(T u : X → ℂ) x, (T v : X → ℂ) x⟫_ℂ) =ᵐ[μ]
        (fun x => ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ *
          (genNorm ψ x : ℂ)) := by
      filter_upwards [hT_ae u, hT_ae v] with x hxu hxv
      simp only [RCLike.inner_apply, hxu, hxv, map_mul, Complex.conj_ofReal, inner_conj_symm]
      have hsq : ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) =
          (genNorm ψ x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPos x).le]
      calc
        ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ *
            (((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪u, genCoherentInf ψ hSumm x⟫_ℂ)
          = ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ *
              (((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hsq]
    constructor
    · exact (L2.integrable_inner (T u) (T v)).congr hae
    · rw [← integral_congr_ae hae, ← L2.inner_def, T.inner_map_map]
  have hker_eq_f : ∀ x : X,
      (fun x' => genKernelInf ψ hSumm x x') =
        (fun x' => ((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) *
          ⟪genCoherentInf ψ hSumm x',
            ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) • genCoherentInf ψ hSumm x⟫_ℂ) := by
    intro x
    ext x'
    unfold genKernelInf
    rw [inner_smul_right, Real.sqrt_mul (hPos x').le, Complex.ofReal_mul]
    ring
  refine ⟨hMem_f, hres, ?_, ?_⟩
  · intro x
    rw [hker_eq_f x]
    exact hMem_f _
  · intro v x
    dsimp only
    let u : FockSpace := ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) • genCoherentInf ψ hSumm x
    have hrepro : ∫ x', genKernelInf ψ hSumm x' x *
        (((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x', v⟫_ℂ) ∂μ =
        ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ := by
      have hres_uv := (hres u v).2
      have hu_rhs : ⟪u, v⟫_ℂ =
          ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ := by
        simp only [u, inner_smul_left, Complex.conj_ofReal]
      rw [hu_rhs] at hres_uv
      rw [← hres_uv]
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      unfold genKernelInf
      simp only [u, inner_smul_left, Complex.conj_ofReal]
      rw [Real.sqrt_mul (hPos x).le, Complex.ofReal_mul]
      have hsq : ((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) * ((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) =
          (genNorm ψ x' : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPos x').le]
      calc
        ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) *
            ⟪genCoherentInf ψ hSumm x, genCoherentInf ψ hSumm x'⟫_ℂ *
            (((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x', v⟫_ℂ)
          = ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) *
              ⟪genCoherentInf ψ hSumm x, genCoherentInf ψ hSumm x'⟫_ℂ *
              ⟪genCoherentInf ψ hSumm x', v⟫_ℂ *
              (((Real.sqrt (genNorm ψ x') : ℝ) : ℂ) * ((Real.sqrt (genNorm ψ x') : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hsq]
    refine ⟨hrepro, ?_⟩
    simpa only [genKernelInf_conj_symm] using hrepro

/-! ## Section 6: Polar-Coordinate Bargmann–Fock Resolution of the Identity & RKHS (Sec. V, p. 7) -/

/-- Canonical coherent-state Bargmann–Fock basis function `ψ_n(α) = ⟨α | n⟩ = e^{-|α|²/2} (α*)^n / √(n!)`
from Section V, p. 7. -/
@[expose] noncomputable def canonicalPsi (n : ℕ) (α : ℂ) : ℂ :=
  ⟪coherentState α, fockBasis n⟫_ℂ

/-- Canonical coherent-state reproducing kernel `K(α', α) = ⟨α | α'⟩` (Section V, p. 7). -/
@[expose] noncomputable def canonicalRKHSKernel (α' α : ℂ) : ℂ :=
  ⟪coherentState α, coherentState α'⟫_ℂ

/-- Angular Fourier orthogonality integral `∫_{-π}^{π} exp(i k θ) dθ = 2π δ_{k, 0}` for `k : ℤ`. -/
private lemma integral_Ioo_exp_int_mul_I (k : ℤ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte, intervalIntegral.integral_const,
      Complex.real_smul, mul_one, sub_neg_eq_add, ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · simp only [hk, ↓reduceIte]
    have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    simp only [Complex.ofReal_neg] at hint
    rw [hint]
    have hper : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((k : ℂ) * Complex.I * -(Real.pi : ℂ)) := by
      have hdiff : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
          (k : ℂ) * Complex.I * -(Real.pi : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

private lemma integrable_complex_monomial_gaussian (m n : ℕ) :
    Integrable (fun α : ℂ => (Real.exp (-(‖α‖ ^ 2)) : ℂ) * α ^ m * (starRingEnd ℂ α) ^ n) := by
  have hcont : Continuous (fun α : ℂ =>
      (Real.exp (-(‖α‖ ^ 2)) : ℂ) * α ^ m * (starRingEnd ℂ α) ^ n) := by
    fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hpolar :
      (∫⁻ α : ℂ, ENNReal.ofReal ‖(Real.exp (-(‖α‖ ^ 2)) : ℂ) * α ^ m * (starRingEnd ℂ α) ^ n‖) =
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 •
          ENNReal.ofReal (|p.1| ^ (m + n) * Real.exp (-(|p.1| ^ 2))) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ => ?_
    congr 1
    simp only [norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_polarCoord_symm, ← pow_add, mul_assoc]
    rw [mul_comm (Real.exp _)]
  rw [hpolar, polarCoord_target, Measure.volume_eq_prod]
  have hprod :
      (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 • ENNReal.ofReal (|p.1| ^ (m + n) * Real.exp (-(|p.1| ^ 2)))
        ∂(volume.prod volume)) =
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ ((m + n + 1 : ℕ) : ℝ) * Real.exp (-(r ^ (2 : ℝ))))) *
        (∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) := by
    rw [← Measure.prod_restrict]
    have hmul1 :
        (∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal p.1 • ENNReal.ofReal (|p.1| ^ (m + n) * Real.exp (-(|p.1| ^ 2)))
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)))) =
        ∫⁻ p : ℝ × ℝ,
          (ENNReal.ofReal p.1 * ENNReal.ofReal (|p.1| ^ (m + n) * Real.exp (-(|p.1| ^ 2)))) * (1 : ℝ≥0∞)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      simp only [smul_eq_mul, mul_one]
    rw [hmul1, lintegral_prod_mul (f := fun r : ℝ =>
        ENNReal.ofReal r * ENNReal.ofReal (|r| ^ (m + n) * Real.exp (-(|r| ^ 2))))
      (g := fun _ : ℝ => (1 : ℝ≥0∞)) (by fun_prop) aemeasurable_const]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [Set.mem_Ioi] at hr
    rw [← ENNReal.ofReal_mul hr.le, abs_of_pos hr,
      Real.rpow_natCast, Real.rpow_two, pow_succ]
    congr 1; ring
  rw [hprod]
  have hrad_int : IntegrableOn (fun r : ℝ => r ^ ((m + n + 1 : ℕ) : ℝ) * Real.exp (-(r ^ (2 : ℝ))))
      (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) (m + n + 1)] : (-1 : ℝ) < ((m + n + 1 : ℕ) : ℝ)) two_pos
  have hrad_lt : (∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ ((m + n + 1 : ℕ) : ℝ) * Real.exp (-(r ^ (2 : ℝ))))) < ∞ := by
    have hfin := hrad_int.2
    rw [hasFiniteIntegral_iff_norm] at hfin
    refine lt_of_le_of_lt ?_ hfin
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)]
  have hang_lt : (∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) < ∞ := by
    rw [setLIntegral_const, one_mul, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top hrad_lt hang_lt

/-- Exact polar-coordinate + Gamma integral for Bargmann–Fock monomials over `ℂ`:
`∫_ℂ exp(-‖α‖²) α^m (α*)^n d²α = π * n! * δ_{m, n}`. -/
private lemma integral_complex_monomial_gaussian (m n : ℕ) :
    (∫ α : ℂ, (Real.exp (-(‖α‖ ^ 2)) : ℂ) * α ^ m * (starRingEnd ℂ α) ^ n) =
      if m = n then ((Real.pi * (n.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  have hcongr :
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • ((Real.exp (-(‖Complex.polarCoord.symm p‖ ^ 2)) : ℂ) *
          (Complex.polarCoord.symm p) ^ m * (starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n)
        ∂(volume.prod volume)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (((p.1 ^ (m + n + 1) * Real.exp (-(p.1 ^ 2)) : ℝ) : ℂ)) *
          Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * Complex.I * (p.2 : ℂ))
        ∂(volume.prod volume) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hr : 0 < p.1 := hp.1
    have hpolar : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hconj_exp : starRingEnd ℂ (Complex.exp ((p.2 : ℂ) * Complex.I)) =
        Complex.exp (-((p.2 : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    rw [Complex.real_smul, Complex.norm_polarCoord_symm, abs_of_pos hr, hpolar, map_mul,
      Complex.conj_ofReal, hconj_exp, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp_mul :
        Complex.exp ((m : ℂ) * ((p.2 : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * -((p.2 : ℂ) * Complex.I)) =
        Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * Complex.I * (p.2 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hp_pow : ((p.1 ^ (m + n + 1) * Real.exp (-(p.1 ^ 2)) : ℝ) : ℂ) =
        (p.1 : ℂ) ^ m * (p.1 : ℂ) ^ n * (p.1 : ℂ) * (Real.exp (-(p.1 ^ 2)) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, pow_succ, pow_add]
    rw [hp_pow]
    calc
      (p.1 : ℂ) * ((Real.exp (-(p.1 ^ 2)) : ℂ) *
          ((p.1 : ℂ) ^ m * Complex.exp ((m : ℂ) * ((p.2 : ℂ) * Complex.I))) *
          ((p.1 : ℂ) ^ n * Complex.exp ((n : ℂ) * -((p.2 : ℂ) * Complex.I))))
        = ((p.1 : ℂ) ^ m * (p.1 : ℂ) ^ n * (p.1 : ℂ) * (Real.exp (-(p.1 ^ 2)) : ℂ)) *
            (Complex.exp ((m : ℂ) * ((p.2 : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * -((p.2 : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hexp_mul]
  rw [hcongr, setIntegral_prod_mul
    (f := fun r : ℝ => ((r ^ (m + n + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ))
    (g := fun θ : ℝ => Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ : ℂ))),
    integral_Ioo_exp_int_mul_I ((m : ℤ) - n)]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte]
    have hrad :
        (∫ r in Set.Ioi (0 : ℝ), ((r ^ (m + m + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ)) =
          (((m.factorial : ℝ) / 2 : ℝ) : ℂ) := by
      have hint_r : IntegrableOn (fun r : ℝ => r ^ (m + m + 1) * Real.exp (-(r ^ 2)))
          (Set.Ioi (0 : ℝ)) := by
        have hbase := integrableOn_rpow_mul_exp_neg_rpow
          (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)] : (-1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ))
          two_pos
        refine hbase.congr_fun (fun r _ => ?_) measurableSet_Ioi
        dsimp only
        rw [Real.rpow_natCast, Real.rpow_two, two_mul]
      have hcomm :
          (∫ r in Set.Ioi (0 : ℝ), ((r ^ (m + m + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ)) =
          ((∫ r in Set.Ioi (0 : ℝ), r ^ (m + m + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hint_r
      rw [hcomm]
      congr 1
      have hcongr_r :
          (∫ r in Set.Ioi (0 : ℝ), r ^ (m + m + 1) * Real.exp (-(r ^ 2))) =
          ∫ r in Set.Ioi (0 : ℝ), r ^ ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-(r ^ (2 : ℝ))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        rw [Real.rpow_natCast, Real.rpow_two, two_mul]
      rw [hcongr_r, integral_rpow_mul_exp_neg_rpow two_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)] : (-1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ))]
      have harg : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_nat_eq_factorial]
      ring
    rw [hrad]
    push_cast
    ring
  · have hne : ((m : ℤ) - n) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hmn)
    simp [hmn, hne]

/-- Exact Bargmann–Fock continuous-measure orthogonality on `(ℂ, d²α / π)` (Sec. V, p. 7). -/
private lemma canonicalPsi_orthonormal_integral (m n : ℕ) :
    ((Real.pi : ℂ)⁻¹) * ∫ α : ℂ, starRingEnd ℂ (canonicalPsi m α) * canonicalPsi n α =
      if m = n then 1 else 0 := by
  have hfun : (fun α : ℂ => starRingEnd ℂ (canonicalPsi m α) * canonicalPsi n α) =
      fun α : ℂ =>
        ((1 / (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(‖α‖ ^ 2)) : ℂ) * α ^ m * (starRingEnd ℂ α) ^ n) := by
    ext α
    unfold canonicalPsi
    rw [fockBasis_inner_left, fockBasis_inner_left, RingHomCompTriple.comp_apply, RingHom.id_apply]
    simp only [coherentState_apply, map_div₀, map_mul, map_pow, Complex.conj_ofReal]
    have hexp : (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) =
        (Real.exp (-(‖α‖ ^ 2)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
    calc
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * α ^ m / (Real.sqrt (m.factorial : ℝ) : ℂ) *
          ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (starRingEnd ℂ α) ^ n /
            (Real.sqrt (n.factorial : ℝ) : ℂ))
        = (1 / ((Real.sqrt (m.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ))) *
            (((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ)) *
              α ^ m * (starRingEnd ℂ α) ^ n) := by ring
      _ = _ := by rw [hexp]
  rw [hfun, integral_const_mul, integral_complex_monomial_gaussian m n]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hpi, hfac]
  · simp [hmn]

private lemma canonicalPsi_memLp (n : ℕ) :
    MemLp (canonicalPsi n) 2 (ENNReal.ofReal (Real.pi⁻¹) • (volume : Measure ℂ)) := by
  have hcont : Continuous (canonicalPsi n) := by
    have heq : canonicalPsi n = fun α : ℂ =>
        (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (starRingEnd ℂ α) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
      ext α
      unfold canonicalPsi
      rw [fockBasis_inner_left, coherentState_apply, map_div₀, map_mul, map_pow, Complex.conj_ofReal,
        Complex.conj_ofReal]
    rw [heq]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hint_vol : Integrable (fun α : ℂ => ‖canonicalPsi n α‖ ^ 2) volume := by
    have h1 := (integrable_complex_monomial_gaussian n n).norm
    have hscaled := h1.const_mul (1 / (n.factorial : ℝ))
    refine hscaled.congr (Eventually.of_forall fun α => ?_)
    dsimp only
    unfold canonicalPsi
    rw [fockBasis_inner_left, RCLike.norm_conj, coherentState_apply]
    simp only [norm_div, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * (-(‖α‖ ^ 2 / 2)) = -(‖α‖ ^ 2) := by push_cast; ring
    rw [h2]
    ring
  exact hint_vol.smul_measure ENNReal.ofReal_ne_top

private lemma canonicalPsi_norm_eq_one (α : ℂ) :
    genNorm canonicalPsi α = 1 := by
  unfold genNorm
  have h : (fun n : ℕ => ‖canonicalPsi n α‖ ^ 2) = fun n : ℕ => ‖coherentCoeff α n‖ ^ 2 := by
    ext n
    unfold canonicalPsi
    rw [fockBasis_inner_left, RCLike.norm_conj]
    rfl
  rw [h]
  exact (coherentCoeff_hasSum_norm_sq α).tsum_eq

private lemma canonicalPsi_summable (α : ℂ) :
    Summable (fun n : ℕ => ‖canonicalPsi n α‖ ^ 2) := by
  have h : (fun n : ℕ => ‖canonicalPsi n α‖ ^ 2) = fun n : ℕ => ‖coherentCoeff α n‖ ^ 2 := by
    ext n
    unfold canonicalPsi
    rw [fockBasis_inner_left, RCLike.norm_conj]
    rfl
  rw [h]
  exact (coherentCoeff_hasSum_norm_sq α).summable

/-- **Theorem 3 (Continuous-Measure Bargmann–Fock Resolution of the Identity & Reproducing Kernel
Property over `(ℂ, d²α / π)`, Sec. V p. 7)**:
1. Exact polar-coordinate & Gamma Fock-basis resolution of the identity:
   `(1/π) ∫_ℂ ⟨m | α⟩ ⟨α | n⟩ d²α = δ_{m, n}` for all `m, n : ℕ`.
2. Full infinite-dimensional continuous-measure resolution of the identity on `FockSpace`:
   for all `φ, ψ : FockSpace`, `α ↦ ⟨φ | α⟩ ⟨α | ψ⟩` is integrable over `ℂ` and
   `(1/π) ∫_ℂ ⟨φ | α⟩ ⟨α | ψ⟩ d²α = ⟨φ | ψ⟩`.
3. Full continuous-measure Bargmann–Fock RKHS reproducing property:
   for all `ψ : FockSpace` and `β : ℂ`,
   `(1/π) ∫_ℂ K(α, β) ⟨α | ψ⟩ d²α = ⟨β | ψ⟩` and
   `(1/π) ∫_ℂ K(β, α)* ⟨α | ψ⟩ d²α = ⟨β | ψ⟩`,
   where `K(α, β) = ⟨β | α⟩ = exp(β* α - (|β|² + |α|²)/2)`.
4. Finite-sample Hermitian positive-definiteness of `K(α, β) = ⟨β | α⟩` and Gaussian radial
   kernel `|⟨α | β⟩|² = exp(-‖α - β‖²)`. -/
theorem canonical_coherent_continuous_resolution_and_rkhs :
    (∀ m n : ℕ,
      ((Real.pi : ℂ)⁻¹) *
        ∫ α : ℂ, ⟪fockBasis m, coherentState α⟫_ℂ * ⟪coherentState α, fockBasis n⟫_ℂ =
        if m = n then 1 else 0) ∧
    (∀ φ ψ : FockSpace,
      Integrable (fun α : ℂ => ⟪φ, coherentState α⟫_ℂ * ⟪coherentState α, ψ⟫_ℂ) ∧
      ((Real.pi : ℂ)⁻¹) *
        ∫ α : ℂ, ⟪φ, coherentState α⟫_ℂ * ⟪coherentState α, ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ) ∧
    (∀ (ψ : FockSpace) (β : ℂ),
      ((Real.pi : ℂ)⁻¹) * ∫ α : ℂ, canonicalRKHSKernel α β * ⟪coherentState α, ψ⟫_ℂ =
        ⟪coherentState β, ψ⟫_ℂ ∧
      ((Real.pi : ℂ)⁻¹) * ∫ α : ℂ, starRingEnd ℂ (canonicalRKHSKernel β α) * ⟪coherentState α, ψ⟫_ℂ =
        ⟪coherentState β, ψ⟫_ℂ) ∧
    (∀ {k : ℕ} (αs : Fin k → ℂ) (c : Fin k → ℂ),
      0 ≤ (∑ i : Fin k, ∑ j : Fin k,
        starRingEnd ℂ (c i) * canonicalRKHSKernel (αs j) (αs i) * c j).re) ∧
    (∀ {k : ℕ} (αs : Fin k → ℂ) (c : Fin k → ℝ),
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, c i * c j * Real.exp (-(‖αs i - αs j‖ ^ 2))) := by
  let μC : Measure ℂ := ENNReal.ofReal (Real.pi⁻¹) • (volume : Measure ℂ)
  have hsmul_int : ∀ f : ℂ → ℂ, ∫ α, f α ∂μC = ((Real.pi : ℂ)⁻¹) * ∫ α : ℂ, f α := by
    intro f
    simp only [μC, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
      Complex.real_smul, Complex.ofReal_inv]
  have horth : ∀ m n : ℕ, ∫ α, starRingEnd ℂ (canonicalPsi m α) * canonicalPsi n α ∂μC =
      if m = n then 1 else 0 := by
    intro m n
    rw [hsmul_int]
    exact canonicalPsi_orthonormal_integral m n
  have hPos : ∀ α : ℂ, 0 < genNorm canonicalPsi α := fun α => by
    rw [canonicalPsi_norm_eq_one]; norm_num
  have hcore := genCoherentInf_continuous_rkhs_core μC canonicalPsi canonicalPsi_memLp horth
    canonicalPsi_summable hPos
  have hgen_eq : ∀ α : ℂ, genCoherentInf canonicalPsi canonicalPsi_summable α = coherentState α := by
    intro α
    ext n
    simp only [genCoherentInf_apply, canonicalPsi_norm_eq_one, Real.sqrt_one, Complex.ofReal_one,
      div_one]
    unfold canonicalPsi
    rw [fockBasis_inner_left, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hker_eq : ∀ α' α : ℂ,
      genKernelInf canonicalPsi canonicalPsi_summable α' α = canonicalRKHSKernel α' α := by
    intro α' α
    unfold genKernelInf canonicalRKHSKernel
    simp [canonicalPsi_norm_eq_one, hgen_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    have h := canonicalPsi_orthonormal_integral m n
    refine Eq.trans ?_ h
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun α => ?_)
    dsimp only
    unfold canonicalPsi
    rw [inner_conj_symm]
  · intro φ ψ
    obtain ⟨hint, heq⟩ := hcore.2.1 φ ψ
    have hint_eq : (fun α : ℂ =>
        ⟪φ, genCoherentInf canonicalPsi canonicalPsi_summable α⟫_ℂ *
          ⟪genCoherentInf canonicalPsi canonicalPsi_summable α, ψ⟫_ℂ *
          (genNorm canonicalPsi α : ℂ)) =
        fun α : ℂ => ⟪φ, coherentState α⟫_ℂ * ⟪coherentState α, ψ⟫_ℂ := by
      ext α
      simp [hgen_eq, canonicalPsi_norm_eq_one]
    rw [hint_eq] at hint heq
    rw [hsmul_int] at heq
    have hint_vol : Integrable (fun α : ℂ => ⟪φ, coherentState α⟫_ℂ * ⟪coherentState α, ψ⟫_ℂ) := by
      have hne : ENNReal.ofReal (Real.pi⁻¹) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
      exact (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp hint
    exact ⟨hint_vol, heq⟩
  · intro ψ β
    have hrepro := hcore.2.2.2 ψ β
    dsimp only at hrepro
    simp only [hker_eq, hgen_eq, canonicalPsi_norm_eq_one, Real.sqrt_one, Complex.ofReal_one,
      one_mul, hsmul_int] at hrepro
    exact hrepro
  · intro k αs c
    have hpsd := genKernelInf_finite_psd canonicalPsi canonicalPsi_summable hPos αs c
    simpa only [hker_eq] using hpsd
  · intro k αs c
    have hsum_eq :
        (∑ i : Fin k, ∑ j : Fin k, c i * c j * Real.exp (-(‖αs i - αs j‖ ^ 2))) =
        ‖∑ i : Fin k, (c i : ℂ) •
          fockTensor (coherentState (αs i)) (coherentState (starRingEnd ℂ (αs i)))‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      have hinner :
          ((‖∑ i : Fin k, (c i : ℂ) •
            fockTensor (coherentState (αs i)) (coherentState (starRingEnd ℂ (αs i)))‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ i : Fin k, (c i : ℂ) •
            fockTensor (coherentState (αs i)) (coherentState (starRingEnd ℂ (αs i))),
           ∑ j : Fin k, (c j : ℂ) •
            fockTensor (coherentState (αs j)) (coherentState (starRingEnd ℂ (αs j)))⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := TwoModeFockSpace) _).symm
      rw [hinner, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hreal_ov :
          ⟪fockTensor (coherentState (αs i)) (coherentState (starRingEnd ℂ (αs i))),
            fockTensor (coherentState (αs j)) (coherentState (starRingEnd ℂ (αs j)))⟫_ℂ =
          ((Real.exp (-(‖αs i - αs j‖ ^ 2)) : ℝ) : ℂ) := by
        rw [fockTensor_inner, coherentState_inner, coherentState_inner, ← Complex.exp_add,
          Complex.ofReal_exp]
        congr 1
        simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, RCLike.norm_conj]
        have h1 : ((‖αs i - αs j‖ ^ 2 : ℝ) : ℂ) =
            (starRingEnd ℂ (αs i) - starRingEnd ℂ (αs j)) * (αs i - αs j) := by
          rw [← map_sub, conj_mul_self_eq_norm_sq]
        have hi : ((‖αs i‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (αs i) * αs i :=
          (conj_mul_self_eq_norm_sq _).symm
        have hj : ((‖αs j‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (αs j) * αs j :=
          (conj_mul_self_eq_norm_sq _).symm
        push_cast at h1 hi hj ⊢
        linear_combination h1 - hi - hj
      rw [hreal_ov]
      push_cast
      ring
    rw [hsum_eq]
    exact sq_nonneg _

/-! ## Section 7: Radial Moment-Condition Gazeau–Klauder RKHS & Infinite-Rank Mercer Closure -/

/-- Infinite-rank real Mercer kernel `K(x', x) = ∑' n, w n * φ n x' * φ n x` (Eq. 58). -/
@[expose] noncomputable def mercerKernelInf {X : Type*} (w : ℕ → ℝ) (φ : ℕ → X → ℝ) (x' x : X) : ℝ :=
  ∑' n : ℕ, w n * φ n x' * φ n x

/-- Radial-angular Gazeau–Klauder orthonormal basis `ψ_n(r, θ) = r^n e^{-i n θ} / √(ρ_n)`
associated with positive radial moments `ρ_n = ∫ r^(2n) dν(r)`. -/
@[expose] noncomputable def gazeauKlauderPsi {S : Set ℝ} (ρ : ℕ → ℝ) (n : ℕ) (p : S × ℝ) : ℂ :=
  ((p.1 : ℝ) : ℂ) ^ n * Complex.exp (-((n : ℂ) * (p.2 : ℂ) * Complex.I)) / (Real.sqrt (ρ n) : ℂ)

/-- Normalized uniform angular measure `dθ / (2π)` on `(-π, π)`. -/
@[expose] noncomputable def angularMeasure : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)

private lemma gazeauKlauder_orthonormal_and_memLp {S : Set ℝ} (ν : Measure S) [SFinite ν]
    (hInt : ∀ n : ℕ, Integrable (fun r : S => (r : ℝ) ^ (2 * n)) ν)
    (hMomPos : ∀ n : ℕ, 0 < ∫ r : S, (r : ℝ) ^ (2 * n) ∂ν) :
    let ρ : ℕ → ℝ := fun n => ∫ r : S, (r : ℝ) ^ (2 * n) ∂ν
    (∀ n : ℕ, MemLp (gazeauKlauderPsi ρ n) 2 (ν.prod angularMeasure)) ∧
    (∀ m n : ℕ,
      ∫ p : S × ℝ, starRingEnd ℂ (gazeauKlauderPsi ρ m p) * gazeauKlauderPsi ρ n p
        ∂(ν.prod angularMeasure) = if m = n then 1 else 0) := by
  dsimp only
  set ρ : ℕ → ℝ := fun n => ∫ r : S, (r : ℝ) ^ (2 * n) ∂ν
  have hFin_ang : IsFiniteMeasure angularMeasure := by
    refine ⟨?_⟩
    unfold angularMeasure
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hSFin_ang : SFinite angularMeasure := inferInstance
  have hang_int : ∀ k : ℤ,
      ∫ θ : ℝ, Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) ∂angularMeasure =
        if k = 0 then 1 else 0 := by
    intro k
    unfold angularMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      Complex.real_smul, integral_Ioo_exp_int_mul_I k]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact inv_mul_cancel₀ hne
    · simp [hk]
  constructor
  · intro n
    have hmeas : AEStronglyMeasurable (gazeauKlauderPsi ρ n) (ν.prod angularMeasure) := by
      have hcont : Continuous (gazeauKlauderPsi (S := S) ρ n) := by
        unfold gazeauKlauderPsi
        fun_prop
      exact hcont.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hnorm : (fun p : S × ℝ => ‖gazeauKlauderPsi ρ n p‖ ^ 2) =
        fun p : S × ℝ => ((p.1 : ℝ) ^ (2 * n) / ρ n) * (1 : ℝ) := by
      ext ⟨r, θ⟩
      unfold gazeauKlauderPsi
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Complex.norm_real]
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hre : (-((n : ℂ) * (θ : ℂ) * Complex.I)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero, mul_one, div_pow, Real.sq_sqrt (hMomPos n).le, mul_one,
        ← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
    rw [hnorm]
    have h1 : Integrable (fun r : S => (r : ℝ) ^ (2 * n) / ρ n) ν := (hInt n).div_const (ρ n)
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) angularMeasure := by
      unfold angularMeasure
      refine (integrableOn_const (hs := ?_)).smul_measure ENNReal.ofReal_ne_top
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    exact h1.mul_prod h2
  · intro m n
    have hprod_fn :
        (fun p : S × ℝ => starRingEnd ℂ (gazeauKlauderPsi ρ m p) * gazeauKlauderPsi ρ n p) =
        fun p : S × ℝ =>
          ((((p.1 : ℝ) ^ (m + n) : ℝ) : ℂ) /
            ((Real.sqrt (ρ m) : ℂ) * (Real.sqrt (ρ n) : ℂ))) *
          Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * Complex.I * (p.2 : ℂ)) := by
      ext ⟨r, θ⟩
      unfold gazeauKlauderPsi
      simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal]
      have hconj_exp : starRingEnd ℂ (Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))) =
          Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj, map_neg, map_mul, map_mul, Complex.conj_natCast,
          Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      rw [hconj_exp, Complex.ofReal_pow, pow_add]
      have hexp :
          Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) =
          Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        ((r : ℝ) : ℂ) ^ m * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) / (Real.sqrt (ρ m) : ℂ) *
            (((r : ℝ) : ℂ) ^ n * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) /
              (Real.sqrt (ρ n) : ℂ))
          = (((r : ℝ) : ℂ) ^ m * ((r : ℝ) : ℂ) ^ n /
              ((Real.sqrt (ρ m) : ℂ) * (Real.sqrt (ρ n) : ℂ))) *
            (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [hexp]
    rw [hprod_fn, integral_prod_mul
      (f := fun r : S => (((r : ℝ) ^ (m + n) : ℝ) : ℂ) / ((Real.sqrt (ρ m) : ℂ) * (Real.sqrt (ρ n) : ℂ)))
      (g := fun θ : ℝ => Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ : ℂ))),
      hang_int ((m : ℤ) - n)]
    by_cases hmn : m = n
    · subst hmn
      simp only [sub_self, ↓reduceIte, mul_one]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hMomPos m).le, integral_div]
      simp_rw [← two_mul]
      have hcomm : (∫ a : S, (((a : ℝ) ^ (2 * m) : ℝ) : ℂ) ∂ν) =
          ((∫ r : S, (r : ℝ) ^ (2 * m) ∂ν : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (hInt m)
      rw [hcomm]
      exact div_self (Complex.ofReal_ne_zero.mpr (hMomPos m).ne')
    · have hne : ((m : ℤ) - n) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hmn)
      simp [hmn, hne]

/-- Continuous-measure Mercer positive-semidefiniteness (Eq. 56) for any trace-class infinite-rank
Mercer kernel `K(x', x) = ∑' n, w n * φ n x' * φ n x` on an arbitrary σ/s-finite measure space. -/
private lemma mercerKernelInf_integral_psd {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (w : ℕ → ℝ) (φ : ℕ → X → ℝ)
    (hw : ∀ n, 0 ≤ w n)
    (hMem : ∀ n, MemLp (φ n) 2 μ)
    (hTrace : Summable (fun n : ℕ => w n * ∫ x, (φ n x) ^ 2 ∂μ))
    (f : X → ℝ) (hf : MemLp f 2 μ) :
    0 ≤ ∫ x', ∫ x, f x' * mercerKernelInf w φ x' x * f x ∂μ ∂μ := by
  have hterm_int : ∀ n : ℕ,
      Integrable (fun p : X × X => w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)) (μ.prod μ) := by
    intro n
    have h1 : Integrable (fun x => f x * φ n x) μ := hf.integrable_mul (hMem n)
    have hprod := h1.mul_prod h1
    have hscaled := hprod.const_mul (w n)
    refine hscaled.congr (Eventually.of_forall fun p => ?_)
    ring
  have hcs : ∀ n : ℕ,
      (∫ x, ‖f x * φ n x‖ ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (φ n x) ^ 2 ∂μ) := by
    intro n
    have hinner := norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) ((hMem n).toLp (φ n))
    have hsq : (∫ x, ‖f x * φ n x‖ ∂μ) ≤ ‖hf.toLp f‖ * ‖(hMem n).toLp (φ n)‖ := by
      have hle : ∫ x, ‖f x * φ n x‖ ∂μ = ∫ x, ‖(hf.toLp f) x‖ * ‖((hMem n).toLp (φ n)) x‖ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp, (hMem n).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, norm_mul]
      rw [hle]
      have hpos_f : MemLp (fun x => ‖(hf.toLp f) x‖) 2 μ := (Lp.memLp (hf.toLp f)).norm
      have hpos_g : MemLp (fun x => ‖((hMem n).toLp (φ n)) x‖) 2 μ :=
        (Lp.memLp ((hMem n).toLp (φ n))).norm
      have hcs' := norm_inner_le_norm (𝕜 := ℝ) (hpos_f.toLp _) (hpos_g.toLp _)
      have hlhs : ‖⟪hpos_f.toLp _, hpos_g.toLp _⟫_ℝ‖ =
          ∫ x, ‖(hf.toLp f) x‖ * ‖((hMem n).toLp (φ n)) x‖ ∂μ := by
        rw [L2.inner_def]
        have hae : (fun x => ⟪(hpos_f.toLp _) x, (hpos_g.toLp _) x⟫_ℝ) =ᵐ[μ]
            fun x => ‖(hf.toLp f) x‖ * ‖((hMem n).toLp (φ n)) x‖ := by
          filter_upwards [hpos_f.coeFn_toLp, hpos_g.coeFn_toLp] with x hx1 hx2
          rw [RCLike.inner_apply, hx1, hx2, starRingEnd_apply, star_trivial, mul_comm]
        rw [integral_congr_ae hae, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      have hnf : ‖hpos_f.toLp _‖ = ‖hf.toLp f‖ := by
        rw [Lp.norm_toLp _ hpos_f, eLpNorm_norm, ← Lp.norm_def]
        exact Lp.aestronglyMeasurable _
      have hng : ‖hpos_g.toLp _‖ = ‖(hMem n).toLp (φ n)‖ := by
        rw [Lp.norm_toLp _ hpos_g, eLpNorm_norm, ← Lp.norm_def]
        exact Lp.aestronglyMeasurable _
      rwa [hlhs, hnf, hng] at hcs'
    have hnf2 : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      simp [hx, sq]
    have hng2 : ‖(hMem n).toLp (φ n)‖ ^ 2 = ∫ x, (φ n x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hMem n).coeFn_toLp] with x hx
      simp [hx, sq]
    calc
      (∫ x, ‖f x * φ n x‖ ∂μ) ^ 2
        ≤ (‖hf.toLp f‖ * ‖(hMem n).toLp (φ n)‖) ^ 2 :=
          pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hsq 2
      _ = ‖hf.toLp f‖ ^ 2 * ‖(hMem n).toLp (φ n)‖ ^ 2 := mul_pow _ _ _
      _ = (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (φ n x) ^ 2 ∂μ) := by rw [hnf2, hng2]
  have hsumm_norm : Summable (fun n : ℕ =>
      ∫ p : X × X, ‖w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖ ∂(μ.prod μ)) := by
    refine (hTrace.mul_left (∫ x, (f x) ^ 2 ∂μ)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    have heq : (fun p : X × X => ‖w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖) =
        fun p : X × X => (w n * ‖f p.1 * φ n p.1‖) * ‖f p.2 * φ n p.2‖ := by
      ext p
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hw n)]
    rw [heq, integral_prod_mul (f := fun x => w n * ‖f x * φ n x‖) (g := fun x => ‖f x * φ n x‖),
      integral_const_mul, mul_assoc, ← sq]
    have hle := mul_le_mul_of_nonneg_left (hcs n) (hw n)
    linarith
  have htsum_eq :
      (∫ p : X × X, ∑' n : ℕ, w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2) ∂(μ.prod μ)) =
      ∑' n : ℕ, ∫ p : X × X, w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2) ∂(μ.prod μ) :=
    (integral_tsum_of_summable_integral_norm hterm_int hsumm_norm).symm
  have hprod_int : Integrable (fun p : X × X => f p.1 * mercerKernelInf w φ p.1 p.2 * f p.2)
      (μ.prod μ) := by
    have hfun : (fun p : X × X => f p.1 * mercerKernelInf w φ p.1 p.2 * f p.2) =
        fun p : X × X => ∑' n : ℕ, w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2) := by
      ext p
      unfold mercerKernelInf
      rw [← tsum_mul_left, ← tsum_mul_right]
      exact tsum_congr fun n => by ring
    rw [hfun]
    have hae_meas : AEStronglyMeasurable
        (fun p : X × X => ∑' n : ℕ, w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)) (μ.prod μ) :=
      AEStronglyMeasurable.tsum fun n => (hterm_int n).1
    refine ⟨hae_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hmono :
        (∫⁻ p : X × X, ENNReal.ofReal ‖∑' n : ℕ, w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖
          ∂(μ.prod μ)) ≤
        ∑' n : ℕ, ∫⁻ p : X × X, ENNReal.ofReal ‖w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖
          ∂(μ.prod μ) := by
      rw [← lintegral_tsum (fun n => (hterm_int n).1.norm.aemeasurable.ennreal_ofReal)]
      refine lintegral_mono fun p => ?_
      by_cases hs : Summable (fun n : ℕ => ‖w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
        exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
      · have htop : (∑' n : ℕ, ENNReal.ofReal ‖w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖) = ∞ := by
          by_contra hne
          exact hs (tsum_enorm_ne_top_iff_summable_norm.mp (by simpa only [ofReal_norm] using hne))
        rw [htop]
        exact le_top
    refine lt_of_le_of_lt hmono ?_
    have hfin : (∑' n : ℕ, ∫⁻ p : X × X,
        ENNReal.ofReal ‖w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖ ∂(μ.prod μ)) =
        ENNReal.ofReal (∑' n : ℕ,
          ∫ p : X × X, ‖w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)‖ ∂(μ.prod μ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsumm_norm]
      refine tsum_congr fun n => ?_
      rw [ofReal_integral_norm_eq_lintegral_enorm (hterm_int n)]
      simp only [ofReal_norm]
    rw [hfin]
    exact ENNReal.ofReal_lt_top
  have hfubini :
      (∫ x', ∫ x, f x' * mercerKernelInf w φ x' x * f x ∂μ ∂μ) =
      ∫ p : X × X, f p.1 * mercerKernelInf w φ p.1 p.2 * f p.2 ∂(μ.prod μ) :=
    (integral_prod _ hprod_int).symm
  rw [hfubini]
  have hfun : (fun p : X × X => f p.1 * mercerKernelInf w φ p.1 p.2 * f p.2) =
      fun p : X × X => ∑' n : ℕ, w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2) := by
    ext p
    unfold mercerKernelInf
    rw [← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun n => by ring
  rw [hfun, htsum_eq]
  refine tsum_nonneg fun n => ?_
  have hterm_eq : (fun p : X × X => w n * (f p.1 * φ n p.1) * (f p.2 * φ n p.2)) =
      fun p : X × X => (w n * (f p.1 * φ n p.1)) * (f p.2 * φ n p.2) := by
    ext p; ring
  rw [hterm_eq, integral_prod_mul (f := fun x => w n * (f x * φ n x)) (g := fun x => f x * φ n x),
    integral_const_mul, mul_assoc, ← sq]
  exact mul_nonneg (hw n) (sq_nonneg _)

/-- **Theorem 4 (Infinite-Dimensional Continuous-Measure Generalized Coherent-State RKHS,
Radial Moment-Condition Gazeau–Klauder Coherent States, and Infinite-Rank Mercer Closure,
Secs. IV–V Eqs. 56–75)**:
1. **Arbitrary continuous measure space `(X, μ)` Klauder–Gazeau RKHS (Eqs. 64–75)**:
   For any countable orthonormal family `ψ : ℕ → X → ℂ` in `L²(X, μ)` with
   `0 < N(x) = ∑' n, ‖ψ n x‖² < ∞`, the infinite-dimensional generalized coherent states
   `|x⟩ ∈ FockSpace` satisfy unit normalization `‖|x⟩‖ = 1` (Eq. 67), basis correspondence
   `√N(x) ⟨x | n⟩ = ψ_n(x)` (Eq. 70), continuous-measure resolution of the identity
   `∫_X ⟨u | x⟩ ⟨x | v⟩ N(x) dμ(x) = ⟨u | v⟩` for all `u, v ∈ FockSpace` (Eq. 68),
   kernel expansion `K(x', x) = ∑' n, ψ_n(x) ψ_n*(x')` & Hermitian symmetry (Eq. 74),
   RKHS membership `K(x, ·) ∈ L²(X, μ)` (Eq. 59), finite-sample Hermitian PSD, and exact
   continuous-measure RKHS reproducing property `∫_X K(x', x) f(x') dμ(x') = f(x)` and
   `∫_X K(x, x')* f(x') dμ(x') = f(x)` for every `f(y) = √N(y) ⟨y | v⟩` (Eqs. 73, 75).
2. **Radial moment-condition Gazeau–Klauder instantiation**:
   For any s-finite radial measure `ν` on `S ⊆ ℝ` with positive finite moments
   `ρ_n = ∫_S r^(2n) dν(r) > 0` and convergent series `∑' n, r^(2n) / ρ_n < ∞` on `S`,
   `ψ_n(r, θ) = r^n e^{-i n θ} / √ρ_n` on `(S × ℝ, ν × dθ/(2π))` satisfies unit normalization,
   continuous-measure resolution of the identity, and continuous-measure RKHS reproducing property.
3. **Infinite-rank continuous-measure Mercer PSD & sum/Schur closure (Eqs. 56–62)**:
   For trace-class infinite-rank Mercer kernels `K₁ = ∑' a, w₁ a · φ₁ a ⊗ φ₁ a` and
   `K₂ = ∑' b, w₂ b · φ₂ b ⊗ φ₂ b`, `K₁`, `K₁ + K₂` (Eq. 61), and the Schur/Hadamard product
   `K₁ · K₂` (Eq. 62) satisfy continuous-measure integral PSD `0 ≤ ∫∫ f(x') K(x', x) f(x) dμ dμ`
   (Eq. 56) for all `f ∈ L²(X, μ)`. -/
theorem generalized_coherent_continuous_rkhs_and_mercer :
    (∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (ψ : ℕ → X → ℂ)
      (_hMem : ∀ n, MemLp (ψ n) 2 μ)
      (_horth : ∀ m n : ℕ, ∫ x, starRingEnd ℂ (ψ m x) * ψ n x ∂μ = if m = n then 1 else 0)
      (hSumm : ∀ x, Summable (fun n : ℕ => ‖ψ n x‖ ^ 2))
      (_hPos : ∀ x, 0 < genNorm ψ x),
      (∀ x : X, ‖genCoherentInf ψ hSumm x‖ = 1) ∧
      (∀ (n : ℕ) (x : X),
        ((Real.sqrt (genNorm ψ x) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm x, fockBasis n⟫_ℂ = ψ n x) ∧
      (∀ u v : FockSpace,
        Integrable (fun x =>
          ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ * (genNorm ψ x : ℂ)) μ ∧
        ∫ x, ⟪u, genCoherentInf ψ hSumm x⟫_ℂ * ⟪genCoherentInf ψ hSumm x, v⟫_ℂ * (genNorm ψ x : ℂ) ∂μ =
          ⟪u, v⟫_ℂ) ∧
      (∀ x' x : X,
        genKernelInf ψ hSumm x' x = ∑' n : ℕ, ψ n x * starRingEnd ℂ (ψ n x') ∧
        starRingEnd ℂ (genKernelInf ψ hSumm x' x) = genKernelInf ψ hSumm x x') ∧
      (∀ x : X, MemLp (fun x' => genKernelInf ψ hSumm x x') 2 μ) ∧
      (∀ (v : FockSpace) (x : X),
        let f : X → ℂ := fun y =>
          ((Real.sqrt (genNorm ψ y) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm y, v⟫_ℂ
        MemLp f 2 μ ∧
        ∫ x', genKernelInf ψ hSumm x' x * f x' ∂μ = f x ∧
        ∫ x', starRingEnd ℂ (genKernelInf ψ hSumm x x') * f x' ∂μ = f x) ∧
      (∀ {k : ℕ} (xs : Fin k → X) (c : Fin k → ℂ),
        0 ≤ (∑ i : Fin k, ∑ j : Fin k,
          starRingEnd ℂ (c i) * genKernelInf ψ hSumm (xs j) (xs i) * c j).re)) ∧
    (∀ {S : Set ℝ} (ν : Measure S) [SFinite ν]
      (_hInt : ∀ n : ℕ, Integrable (fun r : S => (r : ℝ) ^ (2 * n)) ν)
      (_hMomPos : ∀ n : ℕ, 0 < ∫ r : S, (r : ℝ) ^ (2 * n) ∂ν)
      (_hRadSumm : ∀ r : S, Summable (fun n : ℕ =>
        (r : ℝ) ^ (2 * n) / (∫ t : S, (t : ℝ) ^ (2 * n) ∂ν))),
      let ρ : ℕ → ℝ := fun n => ∫ r : S, (r : ℝ) ^ (2 * n) ∂ν
      let ψ : ℕ → S × ℝ → ℂ := gazeauKlauderPsi ρ
      ∃ hSumm : ∀ p : S × ℝ, Summable (fun n : ℕ => ‖ψ n p‖ ^ 2),
        (∀ p : S × ℝ, ‖genCoherentInf ψ hSumm p‖ = 1) ∧
        (∀ u v : FockSpace,
          ∫ p : S × ℝ,
            ⟪u, genCoherentInf ψ hSumm p⟫_ℂ * ⟪genCoherentInf ψ hSumm p, v⟫_ℂ * (genNorm ψ p : ℂ)
            ∂(ν.prod angularMeasure) = ⟪u, v⟫_ℂ) ∧
        (∀ (v : FockSpace) (p : S × ℝ),
          let f : S × ℝ → ℂ := fun q =>
            ((Real.sqrt (genNorm ψ q) : ℝ) : ℂ) * ⟪genCoherentInf ψ hSumm q, v⟫_ℂ
          ∫ q : S × ℝ, genKernelInf ψ hSumm q p * f q ∂(ν.prod angularMeasure) = f p)) ∧
    (∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
      (w₁ w₂ : ℕ → ℝ) (φ₁ φ₂ : ℕ → X → ℝ),
      (∀ a, 0 ≤ w₁ a) → (∀ b, 0 ≤ w₂ b) →
      (∀ a, MemLp (φ₁ a) 2 μ) → (∀ b, MemLp (φ₂ b) 2 μ) →
      Summable (fun a : ℕ => w₁ a * ∫ x, (φ₁ a x) ^ 2 ∂μ) →
      Summable (fun b : ℕ => w₂ b * ∫ x, (φ₂ b x) ^ 2 ∂μ) →
      (∀ a b, MemLp (fun x => φ₁ a x * φ₂ b x) 2 μ) →
      Summable (fun p : ℕ × ℕ => w₁ p.1 * w₂ p.2 * ∫ x, (φ₁ p.1 x * φ₂ p.2 x) ^ 2 ∂μ) →
      (∀ x' x : X, Summable (fun a : ℕ => ‖w₁ a * φ₁ a x' * φ₁ a x‖)) →
      (∀ x' x : X, Summable (fun b : ℕ => ‖w₂ b * φ₂ b x' * φ₂ b x‖)) →
      ∀ f : X → ℝ, MemLp f 2 μ →
        0 ≤ ∫ x', ∫ x, f x' * mercerKernelInf w₁ φ₁ x' x * f x ∂μ ∂μ ∧
        0 ≤ ∫ x', ∫ x, f x' * (mercerKernelInf w₁ φ₁ x' x + mercerKernelInf w₂ φ₂ x' x) * f x ∂μ ∂μ ∧
        0 ≤ ∫ x', ∫ x, f x' * (mercerKernelInf w₁ φ₁ x' x * mercerKernelInf w₂ φ₂ x' x) * f x ∂μ ∂μ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ μ ψ hMem horth hSumm hPos
    have hcore := genCoherentInf_continuous_rkhs_core μ ψ hMem horth hSumm hPos
    refine ⟨genCoherentInf_norm_eq_one ψ hSumm hPos,
      genCoherentInf_basis_correspondence ψ hSumm hPos,
      hcore.2.1,
      fun x' x => ⟨genKernelInf_eq_tsum ψ hSumm hPos x' x, genKernelInf_conj_symm ψ hSumm x' x⟩,
      hcore.2.2.1,
      fun v x => ⟨hcore.1 v, (hcore.2.2.2 v x).1, (hcore.2.2.2 v x).2⟩,
      fun xs c => genKernelInf_finite_psd ψ hSumm hPos xs c⟩
  · intro S ν _ hInt hMomPos hRadSumm
    dsimp only
    set ρ : ℕ → ℝ := fun n => ∫ r : S, (r : ℝ) ^ (2 * n) ∂ν
    set ψ : ℕ → S × ℝ → ℂ := gazeauKlauderPsi ρ
    have hgk := gazeauKlauder_orthonormal_and_memLp ν hInt hMomPos
    have hnorm_eq : ∀ (p : S × ℝ) (n : ℕ), ‖ψ n p‖ ^ 2 = (p.1 : ℝ) ^ (2 * n) / ρ n := by
      intro ⟨r, θ⟩ n
      unfold ψ gazeauKlauderPsi
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Complex.norm_real]
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hre : (-((n : ℂ) * (θ : ℂ) * Complex.I)).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero, mul_one, div_pow, Real.sq_sqrt (hMomPos n).le,
        ← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
    have hSumm : ∀ p : S × ℝ, Summable (fun n : ℕ => ‖ψ n p‖ ^ 2) := fun p =>
      (hRadSumm p.1).congr fun n => (hnorm_eq p n).symm
    have hPos : ∀ p : S × ℝ, 0 < genNorm ψ p := by
      intro p
      unfold genNorm
      have h0 : 0 < ‖ψ 0 p‖ ^ 2 := by
        rw [hnorm_eq p 0, mul_zero, pow_zero]
        exact div_pos one_pos (hMomPos 0)
      exact lt_of_lt_of_le h0 (Summable.le_tsum (hSumm p) 0 fun n _ => sq_nonneg _)
    have hcore := genCoherentInf_continuous_rkhs_core (ν.prod angularMeasure) ψ hgk.1 hgk.2 hSumm hPos
    exact ⟨hSumm, genCoherentInf_norm_eq_one ψ hSumm hPos,
      fun u v => (hcore.2.1 u v).2,
      fun v p => (hcore.2.2.2 v p).1⟩
  · intro X _ μ _ w₁ w₂ φ₁ φ₂ hw₁ hw₂ hMem₁ hMem₂ hTr₁ hTr₂ hMemP hTrP hs₁ hs₂ f hf
    have h1 := mercerKernelInf_integral_psd μ w₁ φ₁ hw₁ hMem₁ hTr₁ f hf
    -- Sum kernel `K₁ + K₂` is a single Mercer series via even/odd interleaving!
    let wSum : ℕ → ℝ := fun n => if Even n then w₁ (n / 2) else w₂ (n / 2)
    let φSum : ℕ → X → ℝ := fun n => if Even n then φ₁ (n / 2) else φ₂ (n / 2)
    have hinterleave : ∀ (g₁ g₂ : ℕ → ℝ), Summable g₁ → Summable g₂ →
        HasSum (fun n : ℕ => if Even n then g₁ (n / 2) else g₂ (n / 2))
          ((∑' a : ℕ, g₁ a) + (∑' b : ℕ, g₂ b)) := by
      intro g₁ g₂ hg₁ hg₂
      have heven : HasSum (fun n : ℕ => if Even n then g₁ (n / 2) else 0) (∑' a : ℕ, g₁ a) := by
        have hinj : Function.Injective (fun a : ℕ => 2 * a) := fun a b h => by dsimp at h; omega
        rw [← hinj.hasSum_iff]
        · refine hg₁.hasSum.congr_fun fun a => ?_
          have hE : Even (2 * a) := ⟨a, by ring⟩
          simp [hE]
        · intro n hn
          have hnot : ¬ Even n := by
            rintro ⟨k, rfl⟩
            exact hn ⟨k, by ring⟩
          simp [hnot]
      have hodd : HasSum (fun n : ℕ => if Even n then 0 else g₂ (n / 2)) (∑' b : ℕ, g₂ b) := by
        have hinj : Function.Injective (fun b : ℕ => 2 * b + 1) := fun a b h => by dsimp at h; omega
        rw [← hinj.hasSum_iff]
        · refine hg₂.hasSum.congr_fun fun b => ?_
          have hnot : ¬ Even (2 * b + 1) := by
            rintro ⟨k, hk⟩; omega
          have hdiv : (2 * b + 1) / 2 = b := by omega
          simp [hnot, hdiv]
        · intro n hn
          have hE : Even n := by
            by_contra hnot
            rw [Nat.not_even_iff_odd] at hnot
            obtain ⟨k, rfl⟩ := hnot
            exact hn ⟨k, rfl⟩
          simp [hE]
      refine (heven.add hodd).congr_fun fun n => ?_
      by_cases hE : Even n <;> simp [hE]
    have hsum_eq : ∀ x' x : X,
        mercerKernelInf w₁ φ₁ x' x + mercerKernelInf w₂ φ₂ x' x = mercerKernelInf wSum φSum x' x := by
      intro x' x
      have h1s : Summable (fun a : ℕ => w₁ a * φ₁ a x' * φ₁ a x) := Summable.of_norm (hs₁ x' x)
      have h2s : Summable (fun b : ℕ => w₂ b * φ₂ b x' * φ₂ b x) := Summable.of_norm (hs₂ x' x)
      unfold mercerKernelInf
      have hhas := hinterleave (fun a => w₁ a * φ₁ a x' * φ₁ a x)
        (fun b => w₂ b * φ₂ b x' * φ₂ b x) h1s h2s
      refine (hhas.congr_fun fun n => ?_).tsum_eq.symm
      dsimp only [wSum, φSum]
      split_ifs <;> rfl
    have hwSum : ∀ n, 0 ≤ wSum n := fun n => by
      dsimp only [wSum]; split_ifs <;> [exact hw₁ _; exact hw₂ _]
    have hMemSum : ∀ n, MemLp (φSum n) 2 μ := fun n => by
      dsimp only [φSum]; split_ifs <;> [exact hMem₁ _; exact hMem₂ _]
    have hTrSum : Summable (fun n : ℕ => wSum n * ∫ x, (φSum n x) ^ 2 ∂μ) := by
      have hhas := hinterleave (fun a => w₁ a * ∫ x, (φ₁ a x) ^ 2 ∂μ)
        (fun b => w₂ b * ∫ x, (φ₂ b x) ^ 2 ∂μ) hTr₁ hTr₂
      exact (hhas.congr_fun fun n => by dsimp only [wSum, φSum]; split_ifs <;> rfl).summable
    have h2 : 0 ≤ ∫ x', ∫ x, f x' * (mercerKernelInf w₁ φ₁ x' x + mercerKernelInf w₂ φ₂ x' x) * f x ∂μ ∂μ := by
      have hcongr : (fun x' => ∫ x, f x' * (mercerKernelInf w₁ φ₁ x' x + mercerKernelInf w₂ φ₂ x' x) * f x ∂μ) =
          fun x' => ∫ x, f x' * mercerKernelInf wSum φSum x' x * f x ∂μ := by
        ext x'
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hsum_eq x' x]
      rw [hcongr]
      exact mercerKernelInf_integral_psd μ wSum φSum hwSum hMemSum hTrSum f hf
    -- Schur product kernel `K₁ · K₂` is a single Mercer series via `Nat.pairEquiv`!
    let eP : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    let wProd : ℕ → ℝ := fun n => w₁ (eP n).1 * w₂ (eP n).2
    let φProd : ℕ → X → ℝ := fun n x => φ₁ (eP n).1 x * φ₂ (eP n).2 x
    have hprod_eq : ∀ x' x : X,
        mercerKernelInf w₁ φ₁ x' x * mercerKernelInf w₂ φ₂ x' x =
          mercerKernelInf wProd φProd x' x := by
      intro x' x
      unfold mercerKernelInf
      rw [tsum_mul_tsum_of_summable_norm (hs₁ x' x) (hs₂ x' x), ← eP.tsum_eq]
      refine tsum_congr fun n => ?_
      dsimp only [wProd, φProd]
      ring
    have hwProd : ∀ n, 0 ≤ wProd n := fun n => mul_nonneg (hw₁ _) (hw₂ _)
    have hMemProd : ∀ n, MemLp (φProd n) 2 μ := fun n => hMemP (eP n).1 (eP n).2
    have hTrProd : Summable (fun n : ℕ => wProd n * ∫ x, (φProd n x) ^ 2 ∂μ) :=
      (eP.summable_iff).mpr hTrP
    have h3 : 0 ≤ ∫ x', ∫ x, f x' * (mercerKernelInf w₁ φ₁ x' x * mercerKernelInf w₂ φ₂ x' x) * f x ∂μ ∂μ := by
      have hcongr : (fun x' => ∫ x, f x' * (mercerKernelInf w₁ φ₁ x' x * mercerKernelInf w₂ φ₂ x' x) * f x ∂μ) =
          fun x' => ∫ x, f x' * mercerKernelInf wProd φProd x' x * f x ∂μ := by
        ext x'
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hprod_eq x' x]
      rw [hcongr]
      exact mercerKernelInf_integral_psd μ wProd φProd hwProd hMemProd hTrProd f hf
    exact ⟨h1, h2, h3⟩

/-! ## Section 8: Active Source-Errata Witnesses -/

/-- **Theorem 5 (Active Source-Errata Witnesses for `arXiv:1612.03713v2`)**:
Disjoint formal witnesses of two concrete mathematical defects audited in the fixed PDF:
1. **Eq. (75) RHS complex-conjugation / argument-order defect (Sec. V, p. 7)**:
   Under the paper's own `L²` inner product Eq. (65) `⟨g | f⟩ = ∫ g* f dμ` and kernel Eq. (74)
   `K(α', α) = ⟨α | α'⟩`, evaluating on the canonical coherent-state basis function
   `ψ₁(α) = e^{-|α|²/2} α*` at `α = 1` gives `ψ₁(1) ≠ 0` and
   `(1/π) ∫_ℂ K(α', 1) ψ₁(α') d²α' = ψ₁(1)`, **whereas** the Eq. (75) RHS inner product
   `⟨K(·, 1) | ψ₁(·)⟩ = (1/π) ∫_ℂ K(α', 1)* ψ₁(α') d²α' = 0 ≠ ψ₁(1)`.
   (The true inner-product reproducing identity is `⟨K(1, ·) | ψ₁(·)⟩ = ψ₁(1)`.)
2. **Fig. 3 / Eq. (38) Schrödinger-picture displacement sign defect (Sec. III, p. 5)**:
   Applying `D(+α₁/√2)` (as drawn on the output arm in Fig. 3 and stated after Eq. 38) rather than
   the inverse displacement `D(-α₁/√2) = D(α₁/√2)†` to the 50-50 beam-splitter output of
   `|α₁⟩ ⊗ |0⟩` with `α₁ = 1, α₂ = 0` yields vacuum-vacuum detection probability `exp(-5/2)`
   rather than Eq. (54)'s `exp(-1/2)`. -/
theorem source_errata_witnesses :
    (canonicalPsi 1 1 ≠ 0 ∧
      ((Real.pi : ℂ)⁻¹) * ∫ α' : ℂ, canonicalRKHSKernel α' 1 * canonicalPsi 1 α' =
        canonicalPsi 1 1 ∧
      ((Real.pi : ℂ)⁻¹) * ∫ α' : ℂ, starRingEnd ℂ (canonicalRKHSKernel α' 1) * canonicalPsi 1 α' = 0 ∧
      ((Real.pi : ℂ)⁻¹) * ∫ α' : ℂ, starRingEnd ℂ (canonicalRKHSKernel α' 1) * canonicalPsi 1 α' ≠
        canonicalPsi 1 1) ∧
    (‖⟪twoModeBasis 0 0,
        twoModeUnitary (weylDisplacement ((1 : ℂ) / (Real.sqrt 2 : ℂ))) (weylDisplacement 0)
          (beamSplitter5050 (fockTensor (coherentState 1) (fockBasis 0)))⟫_ℂ‖ ^ 2 =
        Real.exp (-(5 / 2 : ℝ)) ∧
      Real.exp (-(5 / 2 : ℝ)) ≠ Real.exp (-(‖(1 : ℂ) - 0‖ ^ 2 / 2))) := by
  constructor
  · have hne0 : canonicalPsi 1 1 ≠ 0 := by
      unfold canonicalPsi
      rw [fockBasis_inner_left, coherentState_apply]
      simp only [norm_one, one_pow, mul_one, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, div_one, Complex.conj_ofReal]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have htrue : ((Real.pi : ℂ)⁻¹) * ∫ α' : ℂ, canonicalRKHSKernel α' 1 * canonicalPsi 1 α' =
        canonicalPsi 1 1 := by
      simpa only [canonicalPsi] using
        (canonical_coherent_continuous_resolution_and_rkhs.2.2.1 (fockBasis 1) 1).1
    have hzero : ((Real.pi : ℂ)⁻¹) *
        ∫ α' : ℂ, starRingEnd ℂ (canonicalRKHSKernel α' 1) * canonicalPsi 1 α' = 0 := by
      suffices hint0 :
          (∫ α' : ℂ, starRingEnd ℂ (canonicalRKHSKernel α' 1) * canonicalPsi 1 α') = 0 by
        rw [hint0, mul_zero]
      -- Expand `K(α', 1)* · ψ₁(α') = ∑' n, (e^{-1/2}/n!) · (e^{-‖α'‖²} · (α'*)^{n+1})`
      -- and apply dominated convergence for series!
      let F : ℕ → ℂ → ℂ := fun n α' =>
        ((Real.exp (-(1 / 2 : ℝ)) : ℂ) / (n.factorial : ℂ)) *
          ((Real.exp (-(‖α'‖ ^ 2)) : ℂ) * (1 : ℂ) ^ 0 * (starRingEnd ℂ α') ^ (n + 1))
      let B : ℕ → ℂ → ℝ := fun n α' =>
        Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(‖α'‖ ^ 2)) * ‖α'‖ ^ (n + 1) / (n.factorial : ℝ)
      have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
        have hcont : Continuous (F n) := by unfold F; fun_prop
        exact hcont.aestronglyMeasurable
      have hF_bound : ∀ n : ℕ, ∀ᵐ α' ∂volume, ‖F n α'‖ ≤ B n α' := fun n =>
        Eventually.of_forall fun α' => by
          dsimp only [F, B]
          rw [pow_zero, mul_one, norm_mul, norm_div, norm_mul, norm_pow, RCLike.norm_conj,
            Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          ring_nf
          exact le_rfl
      have hB_sum : ∀ᵐ α' ∂volume, Summable (fun n : ℕ => B n α') :=
        Eventually.of_forall fun α' => by
          have hs := (real_hasSum_exp_div ‖α'‖).mul_left
            (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(‖α'‖ ^ 2)) * ‖α'‖)
          refine hs.summable.congr fun n => ?_
          dsimp only [B]
          rw [pow_succ']
          ring
      have hB_tsum : ∀ α' : ℂ, (∑' n : ℕ, B n α') =
          Real.exp (-(1 / 2 : ℝ)) * (‖α'‖ * Real.exp (-(‖α'‖ ^ 2) + ‖α'‖)) := by
        intro α'
        have hs := (real_hasSum_exp_div ‖α'‖).mul_left
          (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(‖α'‖ ^ 2)) * ‖α'‖)
        have heq : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(‖α'‖ ^ 2)) * ‖α'‖ * Real.exp ‖α'‖ =
            Real.exp (-(1 / 2 : ℝ)) * (‖α'‖ * Real.exp (-(‖α'‖ ^ 2) + ‖α'‖)) := by
          rw [Real.exp_add]; ring
        rw [heq] at hs
        refine (hs.congr_fun fun n => ?_).tsum_eq
        dsimp only [B]
        rw [pow_succ']
        ring
      have hB_int : Integrable (fun α' : ℂ => ∑' n : ℕ, B n α') volume := by
        simp_rw [hB_tsum]
        have hdom : Integrable (fun α' : ℂ =>
            Real.exp (1 / 2 : ℝ) * (‖α'‖ ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖α'‖ ^ (2 : ℝ))))
            volume := by
          have hcont : Continuous (fun α' : ℂ =>
              ‖α'‖ ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖α'‖ ^ (2 : ℝ))) := by
            simp only [Real.rpow_one, Real.rpow_two]; fun_prop
          refine Integrable.const_mul ⟨hcont.aestronglyMeasurable, ?_⟩ _
          rw [hasFiniteIntegral_iff_norm]
          have hpolar :
              (∫⁻ α' : ℂ, ENNReal.ofReal ‖‖α'‖ ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖α'‖ ^ (2 : ℝ))‖) =
              (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * r ^ (2 : ℝ)))) *
                (∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) := by
            rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
              Measure.volume_eq_prod, ← Measure.prod_restrict]
            have hmul1 :
                (∫⁻ p : ℝ × ℝ,
                  ENNReal.ofReal p.1 •
                    ENNReal.ofReal ‖‖Complex.polarCoord.symm p‖ ^ (1 : ℝ) *
                      Real.exp (-(1 / 2 : ℝ) * ‖Complex.polarCoord.symm p‖ ^ (2 : ℝ))‖
                  ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)))) =
                ∫⁻ p : ℝ × ℝ,
                  (ENNReal.ofReal p.1 *
                    ENNReal.ofReal ‖|p.1| ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * |p.1| ^ (2 : ℝ))‖) * (1 : ℝ≥0∞)
                  ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
              simp only [Complex.norm_polarCoord_symm, smul_eq_mul, mul_one]
            rw [hmul1, lintegral_prod_mul (f := fun r : ℝ =>
                ENNReal.ofReal r * ENNReal.ofReal ‖|r| ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * |r| ^ (2 : ℝ))‖)
              (g := fun _ : ℝ => (1 : ℝ≥0∞)) (by fun_prop) aemeasurable_const]
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
            rw [Set.mem_Ioi] at hr
            simp only [abs_of_pos hr, Real.rpow_one, Real.rpow_two,
              Real.norm_of_nonneg (mul_nonneg hr.le (Real.exp_pos _).le),
              ← ENNReal.ofReal_mul hr.le]
            congr 1; ring
          rw [hpolar]
          have hrad : IntegrableOn (fun r : ℝ => r ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * r ^ (2 : ℝ)))
              (Set.Ioi 0) :=
            integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) two_pos (by norm_num)
          have hrad_lt : (∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * r ^ (2 : ℝ)))) < ∞ := by
            have hfin := hrad.2
            rw [hasFiniteIntegral_iff_norm] at hfin
            refine lt_of_le_of_lt ?_ hfin
            refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)]
          have hang_lt : (∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) < ∞ := by
            rw [setLIntegral_const, one_mul, Real.volume_Ioo]
            exact ENNReal.ofReal_lt_top
          exact ENNReal.mul_lt_top hrad_lt hang_lt
        refine (hdom.const_mul (Real.exp (-(1 / 2 : ℝ)))).mono' (by fun_prop)
          (Eventually.of_forall fun α' => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        simp only [Real.rpow_one, Real.rpow_two]
        have hquad : -(‖α'‖ ^ 2) + ‖α'‖ ≤ 1 / 2 + -(1 / 2 : ℝ) * ‖α'‖ ^ 2 := by
          nlinarith [sq_nonneg (‖α'‖ - 1)]
        have hexp_le : Real.exp (-(‖α'‖ ^ 2) + ‖α'‖) ≤
            Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖α'‖ ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr hquad
        have := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg α')
        linarith
      have hlim : ∀ᵐ α' ∂volume,
          HasSum (fun n : ℕ => F n α')
            (starRingEnd ℂ (canonicalRKHSKernel α' 1) * canonicalPsi 1 α') :=
        Eventually.of_forall fun α' => by
          have hs := (complex_hasSum_exp_div (starRingEnd ℂ α')).mul_left
            ((Real.exp (-(1 / 2 : ℝ)) : ℂ) * (Real.exp (-(‖α'‖ ^ 2)) : ℂ) * starRingEnd ℂ α')
          have hval :
              (Real.exp (-(1 / 2 : ℝ)) : ℂ) * (Real.exp (-(‖α'‖ ^ 2)) : ℂ) * starRingEnd ℂ α' *
                Complex.exp (starRingEnd ℂ α') =
              starRingEnd ℂ (canonicalRKHSKernel α' 1) * canonicalPsi 1 α' := by
            unfold canonicalRKHSKernel canonicalPsi
            rw [coherentState_inner, fockBasis_inner_left, coherentState_apply]
            simp only [map_one, one_mul, norm_one, one_pow, Nat.factorial_one, Nat.cast_one,
              Real.sqrt_one, Complex.ofReal_one, div_one, pow_one, map_mul, Complex.conj_ofReal,
              ← Complex.exp_conj, map_sub, Complex.ofReal_exp]
            rw [mul_right_comm _ (starRingEnd ℂ α'), ← Complex.exp_add,
              ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
            congr 2
            push_cast
            ring
          rw [hval] at hs
          refine hs.congr_fun fun n => ?_
          dsimp only [F]
          rw [pow_zero, mul_one, pow_succ']
          ring
      have hhas := hasSum_integral_of_dominated_convergence B hF_meas hF_bound hB_sum hB_int hlim
      have hterm0 : ∀ n : ℕ, ∫ α' : ℂ, F n α' = 0 := by
        intro n
        dsimp only [F]
        rw [integral_const_mul]
        have h0 := integral_complex_monomial_gaussian 0 (n + 1)
        simp only [Nat.zero_ne_add_one, ↓reduceIte] at h0
        have hcongr : (fun a : ℂ => (Real.exp (-(‖a‖ ^ 2)) : ℂ) * (1 : ℂ) ^ 0 * (starRingEnd ℂ a) ^ (n + 1)) =
            fun a : ℂ => (Real.exp (-(‖a‖ ^ 2)) : ℂ) * a ^ 0 * (starRingEnd ℂ a) ^ (n + 1) := by
          ext a; simp
        rw [hcongr, h0, mul_zero]
      have hzero_sum : HasSum (fun n : ℕ => ∫ α' : ℂ, F n α') 0 := by
        simpa only [hterm0] using hasSum_zero
      exact hhas.unique hzero_sum
    exact ⟨hne0, htrue, hzero, by rw [hzero]; exact hne0.symm⟩
  · have hstate :
        twoModeUnitary (weylDisplacement ((1 : ℂ) / (Real.sqrt 2 : ℂ))) (weylDisplacement 0)
          (beamSplitter5050 (fockTensor (coherentState 1) (fockBasis 0))) =
        fockTensor (coherentState ((2 : ℂ) / (Real.sqrt 2 : ℂ)))
          (coherentState ((1 : ℂ) / (Real.sqrt 2 : ℂ))) := by
      rw [← coherentState_zero, beamSplitter5050_coherent, add_zero, sub_zero,
        twoModeUnitary_tensor, weylDisplacement_coherent, weylDisplacement_coherent]
      have hph1 : ((1 : ℂ) / (Real.sqrt 2 : ℂ) * starRingEnd ℂ ((1 : ℂ) / (Real.sqrt 2 : ℂ)) -
          starRingEnd ℂ ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ))) / 2 = 0 := by
        ring
      have hadd : (1 : ℂ) / (Real.sqrt 2 : ℂ) + (1 : ℂ) / (Real.sqrt 2 : ℂ) =
          (2 : ℂ) / (Real.sqrt 2 : ℂ) := by ring
      rw [hph1, hadd]
      simp
    rw [hstate, ← fockTensor_basis, fockTensor_inner, ← coherentState_zero, coherentState_inner,
      coherentState_inner]
    simp only [map_zero, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_sub,
      norm_mul, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hn1 : ‖(2 : ℂ) / (Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, h2]
      norm_num
    have hn2 : ‖(1 : ℂ) / (Real.sqrt 2 : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, h2]
    have hre1 : (-(((‖(2 : ℂ) / (Real.sqrt 2 : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ))).re = -1 := by
      rw [hn1]; norm_num
    have hre2 : (-(((‖(1 : ℂ) / (Real.sqrt 2 : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ))).re = -(1 / 4 : ℝ) := by
      rw [hn2]; norm_num
    rw [hre1, hre2]
    constructor
    · congr 1; push_cast; ring
    · simp only [sub_zero, norm_one, one_pow]
      intro h
      have hlin := Real.exp_injective h
      linarith

end QatlibQuantumMachineLearning.Papers.CoherentRKHS17
