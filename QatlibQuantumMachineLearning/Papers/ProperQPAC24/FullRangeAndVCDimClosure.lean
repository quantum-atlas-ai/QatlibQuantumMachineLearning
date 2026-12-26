module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACConfidence
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACClassVC
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACBasisReadout
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-range proper vs. improper quantum PAC separation and VC-dimension closure

Closes claim `c011` and Theorem 1.3 of Pulkit Sinha and Ashwin Nayak,
*Proper versus Improper Quantum PAC Learning* (`arXiv:2403.03295v1`, 2024):

1. **Exact VC-dimension `= d`** on both the `Finset` set-family representation (`paddedPACClass`)
   and the Boolean-function representation (`paddedPACConceptSet`), extending Corollary 4.3's
   `ε ≤ 1/40` bound to the sharp `ε ≤ 1/5` threshold and to the full-range padded family for
   all `ε > 0`.
2. **Full-range confidence lower bound** `((1 - ε)^t)^2 ≤ 4 δ (1 - δ)` for all `0 < ε < 1`,
   `0 < δ < 1/2`, giving `log(1/δ) / (16 ε) ≤ t` for all `0 < ε ≤ 1/4`, `0 < δ ≤ 1/4`.
3. **Full-range `Ω(d / ε)` quantum PAC lower bound** on the padded concept class for all
   `d ≥ 5`, `k ≥ d + 1`, `0 < ε ≤ 1/4`, `0 < δ ≤ 1/4`, via symmetric-subspace truncation and
   Cauchy–Schwarz on the finite POVM factorization.
4. **Two-run proper PAC confidence boosting** via tensor-product POVMs and Chebyshev empirical
   validation, closing the full-range two-term proper lower bound
   `((d log(1/ε) + log(1/δ)) / (5000000 ε)) ≤ t` uniformly for all `d ≥ 5`, `0 < ε ≤ 1/4`,
   `0 < δ ≤ 1/4` with a fixed concept class depending only on `(d, ε)` (independent of `δ`).
5. **Verbatim Theorem 1.3 and asymptotic `Ω(log(1/ε))` divergence** (`Filter.Tendsto ... atTop`
   as `ε → 0+`) comparing every proper quantum learner to the computational-basis improper
   memorizing learner.
6. **Active errata audit witnesses** for Theorem 1.3's printed `ε < 1` boundary (refuted as
   `ε → 1⁻` by an explicit proper ERM `FinitePOVM` on every finite padded concept class) and
   Corollary 4.3's omitted upper bound on `ε`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

/-! ### Part A: Exact VC-dimension `= d` on `paddedPACClass` and `paddedPACConceptSet` -/

/-- A concept class of Boolean functions shatters a finite set `T` if every Boolean labeling of
`T` is realized by some concept in the class. -/
def BoolShatters {X : Type} [DecidableEq X] (C : Set (X → Bool)) (T : Finset X) : Prop :=
  ∀ f : T → Bool, ∃ c ∈ C, ∀ x : T, c x.1 = f x

/-- Exact VC-dimension `= d` for a class of Boolean functions: some size-`d` set is shattered
and no set of size `> d` is shattered. -/
def BooleanVCDimEq {X : Type} [DecidableEq X] (C : Set (X → Bool)) (d : ℕ) : Prop :=
  (∃ T : Finset X, T.card = d ∧ BoolShatters C T) ∧
  (∀ T : Finset X, BoolShatters C T → T.card ≤ d)

/-- The padded concept class viewed as a set of Boolean functions `Fin n × ZMod p → Bool`. -/
def paddedPACConceptSet (n k p : ℕ) : Set ((Fin n × ZMod p) → Bool) :=
  {c | ∃ S ∈ couponSetChoices n k, c = paddedPACConcept S}

/-- Full-range coupon count `max (d + 1) ⌈d / (20 ε)⌉`, ensuring `d + 1 ≤ k` for all `ε > 0`
and matching `corollary43CouponCount d (4 * ε)` whenever `0 < ε ≤ 1 / 24` and `5 ≤ d`. -/
noncomputable def fullRangeCouponCount (d : ℕ) (ε : ℝ) : ℕ :=
  max (d + 1) (corollary43CouponCount d (4 * ε))

/-- Fixed padding target for the full-range concept class (depends only on `d` and `ε`,
completely independent of `δ`). -/
noncomputable def fullRangePaddingTarget (d : ℕ) (ε : ℝ) : ℝ :=
  let k := fullRangeCouponCount d ε
  corollary43PaddingTarget k (Nat.floor (4 * ε * (k : ℝ)))

/-- Explicit sample count of the computational-basis memorizing improper learner. -/
noncomputable def improperPACSampleCount (d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (((d : ℝ) * Real.log 2 + Real.log (1 / δ)) / ε)

private theorem boolShatters_iff_finsetShatters {n k p : ℕ} [NeZero p]
    (T : Finset (Fin n × ZMod p)) :
    BoolShatters (paddedPACConceptSet n k p) T ↔ (paddedPACClass n k p).Shatters T := by
  classical
  constructor
  · intro h U hU
    obtain ⟨c, ⟨S, hS, rfl⟩, hc⟩ := h (fun x => decide (x.1 ∈ U))
    refine ⟨paddedPositiveRegion S, mem_image.mpr ⟨S, hS, rfl⟩, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxT, hxS⟩ := mem_inter.mp hx
      have hEq := hc ⟨x, hxT⟩
      have htrue : paddedPACConcept S x = true :=
        decide_eq_true_eq.mpr ((mem_paddedPositiveRegion S x).mp hxS)
      exact decide_eq_true_eq.mp (htrue ▸ hEq.symm)
    · intro hx
      have hxT : x ∈ T := hU hx
      have hEq := hc ⟨x, hxT⟩
      have htrue : paddedPACConcept S x = true := hEq.trans (decide_eq_true_eq.mpr hx)
      exact mem_inter.mpr ⟨hxT, (mem_paddedPositiveRegion S x).mpr (decide_eq_true_eq.mp htrue)⟩
  · intro h f
    let U : Finset (Fin n × ZMod p) := T.filter (fun x => ∃ hx : x ∈ T, f ⟨x, hx⟩ = true)
    have hU : U ⊆ T := filter_subset _ _
    obtain ⟨V, hV, htrace⟩ := h hU
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hV
    refine ⟨paddedPACConcept S, ⟨S, hS, rfl⟩, ?_⟩
    intro ⟨x, hxT⟩
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro htrue
      have hxInter : x ∈ T ∩ paddedPositiveRegion S :=
        mem_inter.mpr ⟨hxT, (mem_paddedPositiveRegion S x).mpr (decide_eq_true_eq.mp htrue)⟩
      rw [htrace] at hxInter
      obtain ⟨_, _, hf⟩ := mem_filter.mp hxInter
      exact hf
    · intro hf
      have hxU : x ∈ U := mem_filter.mpr ⟨hxT, hxT, hf⟩
      rw [← htrace] at hxU
      exact decide_eq_true_eq.mpr ((mem_paddedPositiveRegion S x).mp (mem_inter.mp hxU).2)

/-- For every `d ≤ k` and `[NeZero p]`, the Boolean concept class `paddedPACConceptSet (k + d) k p`
has exact VC-dimension `d`, matching `(paddedPACClass (k + d) k p).vcDim = d`. -/
theorem paddedPACConceptSet_vcDimEq {k d p : ℕ} [NeZero p] (hdk : d ≤ k) :
    (paddedPACClass (k + d) k p).vcDim = d ∧
    BooleanVCDimEq (paddedPACConceptSet (k + d) k p) d := by
  refine ⟨paddedPACClass_vcDim hdk, ?_, ?_⟩
  · obtain ⟨T, hT, hS⟩ := paddedPACClass_has_shattered_size (p := p) hdk
    exact ⟨T, hT, (boolShatters_iff_finsetShatters T).mpr hS⟩
  · intro T hT
    have hle := paddedPACClass_shatters_card_le ((boolShatters_iff_finsetShatters T).mp hT)
    simpa only [Nat.add_sub_cancel_left] using hle

/-- Sharp extension of `paddedPACClass_corollary43_vcDim`: for all `0 < ε ≤ 1 / 5`, the
Corollary 4.3 concept class has exact VC-dimension `d`. -/
theorem paddedPACClass_corollary43_vcDim_full {d p : ℕ} [NeZero p] {ε : ℝ}
    (hε : 0 < ε) (hε5 : ε ≤ 1 / 5) :
    let k := corollary43CouponCount d ε
    (paddedPACClass (k + d) k p).vcDim = d ∧
    BooleanVCDimEq (paddedPACConceptSet (k + d) k p) d := by
  intro k
  apply paddedPACConceptSet_vcDimEq
  have hquot : (d : ℝ) ≤ (d : ℝ) / (5 * ε) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hscale : 5 * ε ≤ 1 := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg d)
  have hk : (d : ℝ) ≤ (k : ℝ) := hquot.trans (Nat.le_ceil _)
  exact_mod_cast hk

/-- For every `d : ℕ`, every `ε : ℝ`, and every `[NeZero p]`, the full-range padded concept
class has exact VC-dimension `d`. -/
theorem paddedPACClass_fullRange_vcDim (d p : ℕ) [NeZero p] (ε : ℝ) :
    let k := fullRangeCouponCount d ε
    (paddedPACClass (k + d) k p).vcDim = d ∧
    BooleanVCDimEq (paddedPACConceptSet (k + d) k p) d := by
  intro k
  apply paddedPACConceptSet_vcDimEq
  have hdk : d ≤ d + 1 := Nat.le_succ d
  exact hdk.trans (le_max_left _ _)

/-! ### Part B: Full-range confidence lower bound (`0 < ε < 1`, `0 < δ < 1/2` / `δ ≤ 1/4`) -/

private theorem confidence_overlap_at_margin {n p t D k : ℕ} [NeZero p]
    (q : Fin D ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) D)
    {ε δ η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hα1 : ε + η ≤ 1) (hd : δ ≤ 1 / 2)
    (hPAC : IsPaddedProperPAC q M ε δ) (S T : ↥(couponSetChoices n k))
    (x y : Fin n × ZMod p) (hcommon : paddedPACConcept S.val x = paddedPACConcept T.val x)
    (hdiff : paddedPACConcept S.val y ≠ paddedPACConcept T.val y) :
    ((1 - (ε + η)) ^ t) ^ 2 ≤ 4 * δ * (1 - δ) := by
  classical
  have hxy : x ≠ y := fun h => hdiff (by simpa only [h] using hcommon)
  let α : ℝ := ε + η
  let P := pacTwoPointLaw x y α (by linarith) hα1
  have hy : ε < P.prob y := by
    change ε < (if y = x then 1 - α else 0) + (if y = y then α else 0)
    rw [ite_eq_right hxy.symm, ite_eq_left rfl, zero_add]
    dsimp only [α]
    linarith
  have ha : (∑ z, if paddedPACConcept S.val z = paddedPACConcept T.val z then P.prob z else 0) =
      1 - α := by
    have hterm (z : Fin n × ZMod p) :
        (if paddedPACConcept S.val z = paddedPACConcept T.val z then P.prob z else 0) =
          if z = x then 1 - α else 0 := by
      by_cases hx : z = x
      · subst z
        simp [P, pacTwoPointLaw, hcommon, hxy]
      · by_cases hz : z = y
        · subst z
          simp [hdiff, hxy.symm]
        · simp [P, pacTwoPointLaw, hx, hz]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  have hgap := (paddedPAC_testGap_ge_of_two_labels q M hPAC P S T y hy hdiff).trans
    (paddedPAC_testGap_le_inner q M P S.val T.val _)
  rw [paddedPACCopies_inner_eq, ha] at hgap
  have hbase : 0 ≤ 1 - α := by linarith
  have hpower : (1 - α) ^ t ≤ 1 := pow_le_one₀ hbase (by dsimp only [α]; linarith)
  have hsq : ((1 - α) ^ t) ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (pow_nonneg hbase t) zero_le_one).mpr hpower
  have hq := (sq_le_sq₀ (by linarith : 0 ≤ 1 - 2 * δ) (Real.sqrt_nonneg _)).mpr hgap
  rw [Real.sq_sqrt (sub_nonneg.mpr hsq)] at hq
  dsimp only [α] at hq
  nlinarith

/-- Full-range Helstrom overlap bound for proper quantum PAC learning on the padded class:
holds for every `0 < ε < 1` and `0 < δ < 1 / 2` by taking `η → 0+` in the two-point hard law. -/
theorem paddedPAC_confidence_overlap_full {k d p t D : ℕ} [NeZero p] (hk : 2 ≤ k) (hd : 1 ≤ d)
    (q : Fin D ≃ PACBasis (k + d) p t) (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε < 1) (hδ : δ < 1 / 2)
    (hPAC : IsPaddedProperPAC q M ε δ) :
    ((1 - ε) ^ t) ^ 2 ≤ 4 * δ * (1 - δ) := by
  obtain ⟨S, T, x, y, hcommon, hdiff⟩ := paddedPAC_two_point_concepts (p := p) hk hd
  let f : ℝ → ℝ := fun η => ((1 - (ε + η)) ^ t) ^ 2
  have hcont : Continuous f := by
    dsimp only [f]
    fun_prop
  have htend : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), f η ≤ 4 * δ * (1 - δ) := by
    have hmem : Set.Ioo (0 : ℝ) (1 - ε) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (sub_pos.mpr he)
    filter_upwards [hmem] with η hη
    exact confidence_overlap_at_margin q M hε hη.1 (by linarith [hη.2]) hδ.le hPAC S T x y
      hcommon hdiff
  have hlim : f 0 ≤ 4 * δ * (1 - δ) :=
    le_of_tendsto htend hev
  simpa only [f, add_zero] using hlim

private theorem four_delta_pow_six_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    (4 * δ * (1 - δ)) ^ 6 ≤ δ := by
  let v : ℝ := 1 - 4 * δ
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hv1 : v ≤ 1 := by dsimp only [v]; linarith
  have hprod_le : (1 - v) * (3 + v) ≤ 3 := by nlinarith
  have hprod_nn : 0 ≤ (1 - v) * (3 + v) := by nlinarith
  have hpow5 : ((1 - v) * (3 + v)) ^ 5 ≤ (3 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hprod_nn hprod_le 5
  have h3v : 3 + v ≤ 4 := by linarith
  have h972 : ((1 - v) * (3 + v)) ^ 5 * (3 + v) ≤ 1024 := by
    have h1 := mul_le_mul hpow5 h3v (by linarith) (by positivity)
    linarith [show (3 : ℝ) ^ 5 * 4 = 972 by norm_num]
  have hid : (4 * δ * (1 - δ)) ^ 6 = ((1 - v) * (3 + v)) ^ 5 * (3 + v) * δ / 1024 := by
    dsimp only [v]; ring
  rw [hid, div_le_iff₀ (by norm_num : (0 : ℝ) < 1024)]
  nlinarith

/-- Full-range logarithmic confidence lower bound on the padded concept class: extends
`paddedPAC_confidence_lower_bound` from `δ ≤ 1 / 16` to all `0 < δ ≤ 1 / 4` (with the same
sharp `1 / (16 ε)` constant). -/
theorem paddedPAC_confidence_lower_bound_full {k d p t D : ℕ} [NeZero p] (hk : 2 ≤ k) (hd : 1 ≤ d)
    (q : Fin D ≃ PACBasis (k + d) p t) (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hPAC : IsPaddedProperPAC q M ε δ) :
    Real.log (1 / δ) / (16 * ε) ≤ (t : ℝ) := by
  have hov := paddedPAC_confidence_overlap_full hk hd q M hε (by linarith) (by linarith) hPAC
  have hbase : 0 < 1 - ε := by linarith
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hpow6 : (((1 - ε) ^ t) ^ 2) ^ 6 ≤ δ :=
    (pow_le_pow_left₀ (by positivity) hov 6).trans (four_delta_pow_six_le hδ hδ4)
  have hlog := Real.log_le_log (by positivity) hpow6
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hinv : (1 - ε)⁻¹ - 1 ≤ (4 / 3 : ℝ) * ε := by
    apply sub_le_iff_le_add.mpr
    rw [inv_eq_one_div, div_le_iff₀ hbase]
    nlinarith
  have hlogbase := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase)
  rw [Real.log_inv] at hlogbase
  have hmul := mul_le_mul_of_nonneg_left (hlogbase.trans hinv) (Nat.cast_nonneg t)
  rw [div_le_iff₀ (by positivity), one_div, Real.log_inv]
  linarith

/-! ### Part C: Full-range `Ω(d / ε)` quantum PAC lower bound on the padded class -/

/-- Quadratic form `⟨v | M.effect o | v⟩` expressed via `M.weight o` and `M.factor o`. -/
private noncomputable def povmQForm {O : Type} [Fintype O] {D : ℕ}
    (M : FinitePOVM O D) (o : O) (v : Fin D → ℂ) : ℝ :=
  M.weight o * ∑ j : Fin D, ‖(M.factor o).mulVec v j‖ ^ 2

private theorem povmQForm_nonneg {O : Type} [Fintype O] {D : ℕ}
    (M : FinitePOVM O D) (o : O) (v : Fin D → ℂ) : 0 ≤ povmQForm M o v :=
  mul_nonneg (M.weight_nonneg o) (sum_nonneg fun _ _ => sq_nonneg _)

private theorem trace_effect_outerProduct {O : Type} [Fintype O] {D : ℕ}
    (M : FinitePOVM O D) (o : O) (v : Fin D → ℂ) :
    (M.effect o * outerProduct v).trace = ((povmQForm M o v : ℝ) : ℂ) := by
  let F : Matrix (Fin D) (Fin D) ℂ := M.factor o
  rw [M.effect_eq_factor o]
  simp only [povmQForm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, outerProduct_apply, Matrix.conjTranspose_apply, Complex.ofReal_mul,
    Complex.ofReal_sum]
  change (∑ i : Fin D, ∑ k : Fin D,
      ((M.weight o : ℂ) * ∑ j : Fin D, star (F j i) * F j k) * (v k * star (v i))) =
    (M.weight o : ℂ) * ∑ j : Fin D, ((‖F.mulVec v j‖ ^ 2 : ℝ) : ℂ)
  calc
    (∑ i : Fin D, ∑ k : Fin D,
        ((M.weight o : ℂ) * ∑ j : Fin D, star (F j i) * F j k) * (v k * star (v i)))
      = (M.weight o : ℂ) * ∑ i : Fin D, ∑ k : Fin D, ∑ j : Fin D,
          (F j k * v k) * (star (F j i) * star (v i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (M.weight o : ℂ) * ∑ j : Fin D,
          (∑ k : Fin D, F j k * v k) * (∑ i : Fin D, star (F j i) * star (v i)) := by
        congr 1
        have hswap1 :
            (∑ i : Fin D, ∑ k : Fin D, ∑ j : Fin D, (F j k * v k) * (star (F j i) * star (v i))) =
            ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, (F j k * v k) * (star (F j i) * star (v i)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ = (M.weight o : ℂ) * ∑ j : Fin D, ((‖F.mulVec v j‖ ^ 2 : ℝ) : ℂ) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconj : (∑ i : Fin D, star (F j i) * star (v i)) = star (F.mulVec v j) := by
          simp only [Matrix.mulVec, dotProduct, Complex.star_def, map_sum, map_mul]
        rw [hconj]
        change (F.mulVec v j) * star (F.mulVec v j) = _
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem povmRecordLaw_prob_eq_qForm {n p t D k : ℕ} [NeZero p]
    (q : Fin D ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) D)
    (S : Finset (Fin n)) (P : FinDist (Fin n × ZMod p)) (o : ↥(couponSetChoices n k)) :
    (povmRecordLaw M _ (paddedPACCopies_density q S P)).prob o =
      povmQForm M o (paddedPACCopies S P ∘ q) := by
  rw [povmRecordLaw_prob]
  have hsub : (outerProduct (paddedPACCopies (t := t) S P)).submatrix q q =
      outerProduct (paddedPACCopies (t := t) S P ∘ q) := by
    ext i j
    rfl
  rw [hsub, trace_effect_outerProduct, Complex.ofReal_re]

private theorem povmQForm_add_le {O : Type} [Fintype O] {D : ℕ}
    (M : FinitePOVM O D) (o : O) (w e : Fin D → ℂ) :
    povmQForm M o (w + e) ≤ 2 * povmQForm M o w + 2 * povmQForm M o e := by
  unfold povmQForm
  have hsum : ∑ j : Fin D, ‖(M.factor o).mulVec (w + e) j‖ ^ 2 ≤
      2 * (∑ j : Fin D, ‖(M.factor o).mulVec w j‖ ^ 2) +
      2 * (∑ j : Fin D, ‖(M.factor o).mulVec e j‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mulVec_add, Pi.add_apply]
    have htri : ‖(M.factor o).mulVec w j + (M.factor o).mulVec e j‖ ≤
        ‖(M.factor o).mulVec w j‖ + ‖(M.factor o).mulVec e j‖ := norm_add_le _ _
    have hsq : ‖(M.factor o).mulVec w j + (M.factor o).mulVec e j‖ ^ 2 ≤
        (‖(M.factor o).mulVec w j‖ + ‖(M.factor o).mulVec e j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(M.factor o).mulVec w j‖ - ‖(M.factor o).mulVec e j‖)]
  have hw := M.weight_nonneg o
  nlinarith

private theorem sum_povmQForm_eq_norm_sq {O : Type} [Fintype O] {D : ℕ}
    (M : FinitePOVM O D) (v : Fin D → ℂ) :
    (∑ o : O, povmQForm M o v) = ∑ i : Fin D, ‖v i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  calc
    (∑ o : O, ((povmQForm M o v : ℝ) : ℂ))
      = ∑ o : O, (M.effect o * outerProduct v).trace := by
        refine Finset.sum_congr rfl fun o _ => (trace_effect_outerProduct M o v).symm
    _ = ((∑ o : O, M.effect o) * outerProduct v).trace := by
        rw [Finset.sum_mul, Matrix.trace_sum]
    _ = (outerProduct v).trace := by rw [M.effect_sum, one_mul]
    _ = ∑ i : Fin D, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, outerProduct_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem povmQForm_linComb_le {O ι : Type} [Fintype O] [Fintype ι] {D : ℕ}
    (M : FinitePOVM O D) (o : O) (c : ι → ℂ) (u : ι → Fin D → ℂ) (v : Fin D → ℂ)
    (hv : ∀ i : Fin D, v i = ∑ μ : ι, c μ * u μ i)
    (hc : ∑ μ : ι, ‖c μ‖ ^ 2 ≤ 1) :
    povmQForm M o v ≤ ∑ μ : ι, povmQForm M o (u μ) := by
  unfold povmQForm
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (M.weight_nonneg o)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hlin : (M.factor o).mulVec v j = ∑ μ : ι, c μ * ((M.factor o).mulVec (u μ) j) := by
    let F : Matrix (Fin D) (Fin D) ℂ := M.factor o
    change F.mulVec v j = ∑ μ : ι, c μ * (F.mulVec (u μ) j)
    simp only [Matrix.mulVec, dotProduct, hv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]
  have htri : ‖∑ μ : ι, c μ * ((M.factor o).mulVec (u μ) j)‖ ≤
      ∑ μ : ι, ‖c μ‖ * ‖(M.factor o).mulVec (u μ) j‖ := by
    calc
      ‖∑ μ : ι, c μ * ((M.factor o).mulVec (u μ) j)‖
        ≤ ∑ μ : ι, ‖c μ * ((M.factor o).mulVec (u μ) j)‖ := norm_sum_le _ _
      _ = ∑ μ : ι, ‖c μ‖ * ‖(M.factor o).mulVec (u μ) j‖ := by
        refine Finset.sum_congr rfl fun μ _ => norm_mul _ _
  have hsq : ‖∑ μ : ι, c μ * ((M.factor o).mulVec (u μ) j)‖ ^ 2 ≤
      (∑ μ : ι, ‖c μ‖ * ‖(M.factor o).mulVec (u μ) j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun μ => ‖c μ‖) (fun μ => ‖(M.factor o).mulVec (u μ) j‖)
  calc
    ‖∑ μ : ι, c μ * ((M.factor o).mulVec (u μ) j)‖ ^ 2
      ≤ (∑ μ : ι, ‖c μ‖ ^ 2) * (∑ μ : ι, ‖(M.factor o).mulVec (u μ) j‖ ^ 2) := hsq.trans hcs
    _ ≤ 1 * (∑ μ : ι, ‖(M.factor o).mulVec (u μ) j‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ μ : ι, ‖(M.factor o).mulVec (u μ) j‖ ^ 2 := one_mul _

/-- For `d + 1 ≤ k`, there exists a family of size-`k` subsets indexed by `b : Fin d → Bool`
that realizes every Boolean labeling on `{0, …, d - 1}` and always contains coupon `d`. -/
private theorem exists_shatterSet_with_anchor {k d : ℕ} (hdk : d + 1 ≤ k) (b : Fin d → Bool) :
    ∃ S : ↥(couponSetChoices (k + d) k),
      (∀ i : Fin d, (⟨i.val, by omega⟩ : Fin (k + d)) ∈ S.val ↔ b i = true) ∧
      (⟨d, by omega⟩ : Fin (k + d)) ∈ S.val := by
  classical
  let B : Finset (Fin (k + d)) :=
    (univ.filter fun i : Fin d => b i = true).map (Fin.castLEEmb (by omega : d ≤ k + d))
  let anchor : Fin (k + d) := ⟨d, by omega⟩
  let rest : Finset (Fin (k + d)) := univ.filter fun j : Fin (k + d) => d + 1 ≤ j.val
  have hBcard : B.card ≤ d := by
    simpa [B] using card_filter_le (univ : Finset (Fin d)) (fun i => b i = true)
  have hrest_card : rest.card = k - 1 := by
    have hbij : rest.card = (univ : Finset (Fin (k - 1))).card := by
      refine card_bij (fun j hj => ⟨j.val - (d + 1), by
          have h1 : j.val < k + d := j.isLt
          have h2 : d + 1 ≤ j.val := (mem_filter.mp hj).2
          omega⟩) ?_ ?_ ?_
      · intro j _; exact mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 : d + 1 ≤ j₁.val := (mem_filter.mp hj₁).2
        have h2 : d + 1 ≤ j₂.val := (mem_filter.mp hj₂).2
        have hv : j₁.val - (d + 1) = j₂.val - (d + 1) := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro r _
        have hrlt : r.val < k - 1 := r.isLt
        refine ⟨⟨r.val + (d + 1), by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
        exact Fin.ext (by simp)
    simpa using hbij
  have hroom : k - 1 - B.card ≤ rest.card := by omega
  obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq hroom
  have hanchor_notB : anchor ∉ B := by
    intro hmem
    obtain ⟨i, _, hi⟩ := mem_map.mp hmem
    have : i.val = d := congrArg Fin.val hi
    omega
  have hanchor_notC : anchor ∉ C := by
    intro hmem
    have : d + 1 ≤ anchor.val := (mem_filter.mp (hCsub hmem)).2
    change d + 1 ≤ d at this
    omega
  have hdisBC : Disjoint B C := by
    refine disjoint_left.mpr fun j hjB hjC => ?_
    obtain ⟨i, _, rfl⟩ := mem_map.mp hjB
    have hgt : d + 1 ≤ i.val := (mem_filter.mp (hCsub hjC)).2
    omega
  let S : Finset (Fin (k + d)) := insert anchor (B ∪ C)
  have hScard : S.card = k := by
    have hnotBC : anchor ∉ B ∪ C := by simp [hanchor_notB, hanchor_notC]
    rw [card_insert_of_notMem hnotBC, card_union_of_disjoint hdisBC, hCcard]
    omega
  refine ⟨⟨S, mem_couponSetChoices.mpr hScard⟩, ?_, mem_insert_self _ _⟩
  intro i
  constructor
  · intro hiS
    rcases mem_insert.mp hiS with heq | hBC
    · have : i.val = d := congrArg Fin.val heq
      omega
    · rcases mem_union.mp hBC with hB | hC
      · obtain ⟨i', hi', hEq⟩ := mem_map.mp hB
        have hval : i' = i := Fin.ext (by simpa using congrArg Fin.val hEq)
        exact hval ▸ (mem_filter.mp hi').2
      · have hgt : d + 1 ≤ i.val := (mem_filter.mp (hCsub hC)).2
        omega
  · intro hbi
    apply mem_insert_of_mem
    apply mem_union_left
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hbi⟩, rfl⟩

/-- The hard distribution for the `Ω(d / ε)` lower bound: puts mass `1 - 4 ε` on the anchor
`(d, 0)` and mass `4 ε / d` on each of the `d` shattered points `(0, 0), …, (d - 1, 0)`. -/
private noncomputable def vcHardLaw {k d p : ℕ} [NeZero p] (hd : 0 < d) (hdk : d + 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) : FinDist (Fin (k + d) × ZMod p) where
  prob z :=
    if z = (⟨d, by omega⟩, 0) then 1 - 4 * ε
    else if z.1.val < d ∧ z.2 = 0 then (4 * ε) / (d : ℝ)
    else 0
  nonneg z := by
    split_ifs <;> first | positivity | linarith
  sum_one := by
    classical
    rw [Fintype.sum_prod_type]
    have hinner (i : Fin (k + d)) :
        (∑ y : ZMod p,
          if (i, y) = (⟨d, by omega⟩, (0 : ZMod p)) then 1 - 4 * ε
          else if i.val < d ∧ y = 0 then (4 * ε) / (d : ℝ)
          else 0) =
        if i = ⟨d, by omega⟩ then 1 - 4 * ε
        else if i.val < d then (4 * ε) / (d : ℝ)
        else 0 := by
      have hterm (y : ZMod p) :
          (if (i, y) = (⟨d, by omega⟩, (0 : ZMod p)) then 1 - 4 * ε
           else if i.val < d ∧ y = 0 then (4 * ε) / (d : ℝ)
           else 0) =
          if y = 0 then (if i = ⟨d, by omega⟩ then 1 - 4 * ε
            else if i.val < d then (4 * ε) / (d : ℝ) else 0) else 0 := by
        by_cases hy : y = 0
        · subst hy
          simp only [ite_true, Prod.mk.injEq, and_true]
        · simp [hy]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq']
    simp_rw [hinner]
    have hsplit : (∑ i : Fin (k + d),
        if i = ⟨d, by omega⟩ then 1 - 4 * ε
        else if i.val < d then (4 * ε) / (d : ℝ) else 0) =
        (1 - 4 * ε) + ∑ i : Fin (k + d), if i.val < d then (4 * ε) / (d : ℝ) else 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨d, by omega⟩ : Fin (k + d)))]
      simp only [ite_true]
      congr 1
      have h1 : (∑ i ∈ univ.erase (⟨d, by omega⟩ : Fin (k + d)),
          if i = ⟨d, by omega⟩ then 1 - 4 * ε
          else if i.val < d then (4 * ε) / (d : ℝ) else 0) =
          ∑ i ∈ univ.erase (⟨d, by omega⟩ : Fin (k + d)),
            if i.val < d then (4 * ε) / (d : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (mem_erase.mp hi).1]
      rw [h1]
      symm
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨d, by omega⟩ : Fin (k + d)))]
      simp
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (univ.filter fun i : Fin (k + d) => i.val < d).card = d := by
      have hbij : (univ.filter fun i : Fin (k + d) => i.val < d).card =
          (univ : Finset (Fin d)).card := by
        refine card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · intro j _; exact ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      simpa using hbij
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [hcard]
    field_simp [hd_ne]
    ring

private theorem hammingBall_card_eq {d r : ℕ} (h : Fin d → Bool) :
    (univ.filter fun b : Fin d → Bool =>
      (univ.filter fun i : Fin d => b i ≠ h i).card ≤ r).card =
    ∑ j ∈ Finset.range (r + 1), d.choose j := by
  classical
  let diffSet (b : Fin d → Bool) : Finset (Fin d) := univ.filter fun i => b i ≠ h i
  have hbij : (univ.filter fun b : Fin d → Bool => (diffSet b).card ≤ r).card =
      ((univ : Finset (Fin d)).powerset.filter fun A => A.card ≤ r).card := by
    refine card_bij (fun b _ => diffSet b) ?_ ?_ ?_
    · intro b hb
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (mem_filter.mp hb).2⟩
    · intro b₁ _ b₂ _ hEq
      funext i
      have hi : i ∈ diffSet b₁ ↔ i ∈ diffSet b₂ := by rw [hEq]
      simp only [diffSet, mem_filter, mem_univ, true_and] at hi
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> cases hh : h i <;> simp_all
    · intro A hA
      let b : Fin d → Bool := fun i => if i ∈ A then !(h i) else h i
      have hdiff : diffSet b = A := by
        ext i
        simp only [diffSet, mem_filter, mem_univ, true_and, b]
        by_cases hi : i ∈ A <;> simp [hi]
      exact ⟨b, mem_filter.mpr ⟨mem_univ _, hdiff ▸ (mem_filter.mp hA).2⟩, hdiff⟩
  rw [hbij]
  have hdecomp : ((univ : Finset (Fin d)).powerset.filter fun A => A.card ≤ r) =
      (Finset.range (r + 1)).biUnion (fun j => (univ : Finset (Fin d)).powersetCard j) := by
    ext A
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion, mem_range,
      mem_powersetCard, Nat.lt_succ_iff]
    constructor
    · intro hle; exact ⟨A.card, hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  rw [hdecomp, card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => by simp [card_powersetCard]
  · intro j₁ _ j₂ _ hne
    refine disjoint_left.mpr fun A hA₁ hA₂ => hne ?_
    exact (mem_powersetCard.mp hA₁).2.symm.trans (mem_powersetCard.mp hA₂).2

private theorem hammingBall_fourth_pow_le (d : ℕ) :
    ((∑ j ∈ Finset.range (d / 4 + 1), d.choose j : ℕ) : ℝ) ^ 4 ≤ (256 / 27 : ℝ) ^ d := by
  have hbase : (0 : ℝ) < 1 / 3 := by norm_num
  have hsum :
      (1 / 3 : ℝ) ^ ((d : ℝ) / 4) * ((∑ j ∈ Finset.range (d / 4 + 1), d.choose j : ℕ) : ℝ) ≤
        (4 / 3 : ℝ) ^ d := by
    rw [Nat.cast_sum, Finset.mul_sum]
    calc
      (∑ j ∈ Finset.range (d / 4 + 1), (1 / 3 : ℝ) ^ ((d : ℝ) / 4) * (d.choose j : ℝ))
        ≤ ∑ j ∈ Finset.range (d / 4 + 1), (1 / 3 : ℝ) ^ j * (d.choose j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_ge hbase (by norm_num)
          have hjle : j ≤ d / 4 := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have h4 : (4 * j : ℕ) ≤ d := by omega
          have h4R : 4 * (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast h4
          linarith
      _ ≤ ∑ j ∈ Finset.range (d + 1), (1 / 3 : ℝ) ^ j * (d.choose j : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            simp only [mem_range] at hj ⊢
            omega
          · intro j _ _; positivity
      _ = (1 / 3 + 1 : ℝ) ^ d := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (4 / 3 : ℝ) ^ d := by norm_num
  have hpow4 := pow_le_pow_left₀ (by positivity) hsum 4
  rw [mul_pow] at hpow4
  have hleft : ((1 / 3 : ℝ) ^ ((d : ℝ) / 4)) ^ 4 = (1 / 3 : ℝ) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    have h4 : ((d : ℝ) / 4) * (4 : ℕ) = (d : ℝ) := by push_cast; ring
    rw [h4, Real.rpow_natCast]
  rw [hleft] at hpow4
  have hright : ((4 / 3 : ℝ) ^ d) ^ 4 = (1 / 3 : ℝ) ^ d * (256 / 27 : ℝ) ^ d := by
    rw [← pow_mul, mul_comm d 4, pow_mul, ← mul_pow]
    congr 1
    norm_num
  rw [hright] at hpow4
  exact le_of_mul_le_mul_left hpow4 (pow_pos hbase d)

private theorem multichoose_upper_bound (d s : ℕ) :
    ((2 * d + s).choose s : ℝ) ≤ (441 / 400 : ℝ) ^ d * (21 : ℝ) ^ s := by
  have hterm : ((2 * d + s).choose s : ℝ) * (1 / 20 : ℝ) ^ s ≤ (21 / 20 : ℝ) ^ (2 * d + s) := by
    have hmem : s ∈ Finset.range (2 * d + s + 1) := mem_range.mpr (by omega)
    calc
      ((2 * d + s).choose s : ℝ) * (1 / 20 : ℝ) ^ s
        = (1 / 20 : ℝ) ^ s * (1 : ℝ) ^ (2 * d + s - s) * ((2 * d + s).choose s : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.range (2 * d + s + 1),
            (1 / 20 : ℝ) ^ j * (1 : ℝ) ^ (2 * d + s - j) * ((2 * d + s).choose j : ℝ) :=
          Finset.single_le_sum
            (f := fun j => (1 / 20 : ℝ) ^ j * (1 : ℝ) ^ (2 * d + s - j) * ((2 * d + s).choose j : ℝ))
            (fun _ _ => by positivity) hmem
      _ = (1 / 20 + 1 : ℝ) ^ (2 * d + s) := (add_pow _ _ _).symm
      _ = (21 / 20 : ℝ) ^ (2 * d + s) := by norm_num
  have hrhs : (21 / 20 : ℝ) ^ (2 * d + s) =
      ((441 / 400 : ℝ) ^ d * (21 : ℝ) ^ s) * (1 / 20 : ℝ) ^ s := by
    rw [pow_add, pow_mul, mul_assoc, ← mul_pow]
    congr 1 <;> norm_num
  rw [hrhs] at hterm
  exact le_of_mul_le_mul_right hterm (by positivity)

private theorem exp_one_ge_eight_thirds : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  exact h

private theorem log_nine_eighths_ge : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9)
  have hinv : Real.log (9 / 8) = -Real.log (8 / 9) := by
    rw [← Real.log_inv]
    norm_num
  linarith

private theorem log_256_le_six : Real.log 256 ≤ 6 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp : ((8 / 3 : ℝ) ^ 6) ≤ Real.exp 6 := by
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h6]
    exact pow_le_pow_left₀ (by norm_num) exp_one_ge_eight_thirds 6
  linarith [show (256 : ℝ) ≤ (8 / 3 : ℝ) ^ 6 by norm_num]

private theorem log_21_le_four : Real.log 21 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp : ((8 / 3 : ℝ) ^ 4) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    exact pow_le_pow_left₀ (by norm_num) exp_one_ge_eight_thirds 4
  linarith [show (21 : ℝ) ≤ (8 / 3 : ℝ) ^ 4 by norm_num]

private theorem log_88_le_five : Real.log 88 ≤ 5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp : ((8 / 3 : ℝ) ^ 5) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h5]
    exact pow_le_pow_left₀ (by norm_num) exp_one_ge_eight_thirds 5
  linarith [show (88 : ℝ) ≤ (8 / 3 : ℝ) ^ 5 by norm_num]

private theorem expected_indicator_count {X : Type} [Fintype X] (P : FinDist X)
    (pred : X → Prop) [DecidablePred pred] (t : ℕ) :
    (∑ w : Fin t → X, ((univ.filter fun r : Fin t => pred (w r)).card : ℝ) * P.probOf w) =
      (t : ℝ) * ∑ x : X, if pred x then P.prob x else 0 := by
  classical
  have hcard (w : Fin t → X) :
      ((univ.filter fun r : Fin t => pred (w r)).card : ℝ) =
        ∑ r : Fin t, if pred (w r) then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  simp_rw [hcard, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcoord (r : Fin t) :
      (∑ w : Fin t → X, (if pred (w r) then (1 : ℝ) else 0) * P.probOf w) =
        ∑ x : X, if pred x then P.prob x else 0 := by
    let g (j : Fin t) (x : X) : ℝ :=
      if j = r then (if pred x then P.prob x else 0) else P.prob x
    have hprod (w : Fin t → X) :
        (if pred (w r) then (1 : ℝ) else 0) * P.probOf w = ∏ j : Fin t, g j (w j) := by
      unfold FinDist.probOf
      rw [← Finset.mul_prod_erase univ (fun j => P.prob (w j)) (mem_univ r)]
      rw [← Finset.mul_prod_erase univ (fun j => g j (w j)) (mem_univ r)]
      have hrest : (∏ j ∈ univ.erase r, g j (w j)) = ∏ j ∈ univ.erase r, P.prob (w j) :=
        Finset.prod_congr rfl fun j hj => by simp [g, (mem_erase.mp hj).1]
      rw [hrest, ← mul_assoc]
      congr 1
      by_cases hp : pred (w r) <;> simp [g, hp]
    simp_rw [hprod]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase univ _ (mem_univ r)]
    have hones : (∏ j ∈ univ.erase r, ∑ x : X, g j x) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [g, (mem_erase.mp hj).1, P.sum_one]
    rw [hones, mul_one]
    simp [g]
  simp_rw [hcoord]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Full-range `Ω(d / ε)` quantum PAC lower bound on `paddedPACClass (k + d) k p`:
holds for every `d ≥ 5`, `d + 1 ≤ k`, `[NeZero p]`, `0 < ε ≤ 1 / 4`, and `0 < δ ≤ 1 / 4`,
with no lower bound on the padding size `p`. -/
theorem paddedPAC_vc_lower_bound {k d p t D : ℕ} [NeZero p] (hd : 5 ≤ d) (hdk : d + 1 ≤ k)
    (q : Fin D ≃ PACBasis (k + d) p t) (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hPAC : IsPaddedProperPAC q M ε δ) :
    (d : ℝ) / (9216 * ε) ≤ (t : ℝ) := by
  classical
  -- Small `d < 108` follows immediately from the full-range confidence lower bound.
  by_cases hd108 : d < 108
  · have hconf := paddedPAC_confidence_lower_bound_full (by omega : 2 ≤ k) (by omega : 1 ≤ d)
      q M hε he hδ hδ4 hPAC
    have hlog4 : (1 : ℝ) ≤ Real.log (1 / δ) := by
      have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at hhalf
          linarith
        have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hsq]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp1
        _ ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h4
    have hdle : (d : ℝ) ≤ 108 := by exact_mod_cast hd108.le
    calc
      (d : ℝ) / (9216 * ε) ≤ 1 / (16 * ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ ≤ Real.log (1 / δ) / (16 * ε) := div_le_div_of_nonneg_right hlog4 (by positivity)
      _ ≤ (t : ℝ) := hconf
  -- Large `d ≥ 108`: symmetric-subspace truncation + Cauchy–Schwarz + Hamming-ball counting.
  push Not at hd108
  have hd_pos : 0 < d := by omega
  let P := vcHardLaw (p := p) hd_pos hdk hε he
  choose S_b hSb_shat hSb_anch using fun b : Fin d → Bool => exists_shatterSet_with_anchor hdk b
  let s : ℕ := Nat.floor (32 * ε * (t : ℝ))
  let tCount (a : PACBasis (k + d) p t) : ℕ :=
    (univ.filter fun r : Fin t => (a r).1.1.val < d).card
  let validWord (a : PACBasis (k + d) p t) : Prop :=
    ∀ r : Fin t,
      ((a r).1 = (⟨d, by omega⟩, (0 : ZMod p)) ∧ (a r).2 = true) ∨
      ((a r).1.1.val < d ∧ (a r).1.2 = 0)
  -- Type map sending a valid word with `tCount a ≤ s` to `Sym (Option (Fin d × Bool)) s`.
  let SymT := Sym (Option (Fin d × Bool)) s
  let wordSym (a : PACBasis (k + d) p t) (h : tCount a ≤ s) : SymT :=
    let active : Finset (Fin t) := univ.filter fun r : Fin t => (a r).1.1.val < d
    let msActive : Multiset (Option (Fin d × Bool)) :=
      active.val.map fun r =>
        if hr : (a r).1.1.val < d then some (⟨(a r).1.1.val, hr⟩, (a r).2) else none
    let ms : Multiset (Option (Fin d × Bool)) :=
      msActive + Multiset.replicate (s - tCount a) none
    ⟨ms, by
      simp only [ms, msActive, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      change tCount a + (s - tCount a) = s
      omega⟩
  -- Fiber of valid words with `tCount ≤ s` having type `μ`.
  let fiber (μ : SymT) : Finset (PACBasis (k + d) p t) :=
    univ.filter fun a => validWord a ∧ ∃ h : tCount a ≤ s, wordSym a h = μ
  -- Orthonormal basis vector for each type `μ`, in `Fin D` coordinates.
  let uBasis (μ : SymT) (idx : Fin D) : ℂ :=
    if q idx ∈ fiber μ then ((Real.sqrt ((fiber μ).card : ℝ))⁻¹ : ℂ) else 0
  have huNorm (μ : SymT) : (∑ idx : Fin D, ‖uBasis μ idx‖ ^ 2) ≤ 1 := by
    have hsum : (∑ idx : Fin D, ‖uBasis μ idx‖ ^ 2) =
        ∑ a : PACBasis (k + d) p t,
          if a ∈ fiber μ then (Real.sqrt ((fiber μ).card : ℝ))⁻¹ ^ 2 else 0 := by
      rw [← Fintype.sum_equiv q (fun idx => ‖uBasis μ idx‖ ^ 2)
        (fun a => if a ∈ fiber μ then (Real.sqrt ((fiber μ).card : ℝ))⁻¹ ^ 2 else 0)]
      intro idx
      dsimp only [uBasis]
      split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp
    rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    by_cases hc : (fiber μ).card = 0
    · simp [hc]
    · have hpos : ((fiber μ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      rw [mul_inv_cancel₀ hpos]
  -- Evaluate `paddedPACCopies` on valid words: depends only on `wordSym` and `b`.
  let symAmp (b : Fin d → Bool) (μ : SymT) : ℂ :=
    let r := (μ.val.filter fun x : Option (Fin d × Bool) => x.isSome).card
    if ∀ (i : Fin d) (β : Bool), some (i, β) ∈ μ.val → β = b i then
      ((Real.sqrt (1 - 4 * ε) ^ (t - r) * Real.sqrt ((4 * ε) / (d : ℝ)) ^ r : ℝ) : ℂ)
    else 0
  have hamp_zero_invalid (b : Fin d → Bool) (a : PACBasis (k + d) p t) (hinv : ¬ validWord a) :
      paddedPACCopies (S_b b).val P a = 0 := by
    unfold validWord at hinv
    push Not at hinv
    obtain ⟨r, hr1, hr2⟩ := hinv
    unfold paddedPACCopies
    apply Finset.prod_eq_zero (mem_univ r)
    have hprob0 : (paddedPACExampleLaw (S_b b).val P).prob (a r) = 0 := by
      simp only [paddedPACExampleLaw]
      by_cases hlab : (a r).2 = paddedPACConcept (S_b b).val (a r).1
      · rw [ite_eq_left hlab]
        by_cases hanch : (a r).1 = (⟨d, by omega⟩, (0 : ZMod p))
        · exfalso
          apply hr1 hanch
          rw [hlab, hanch, paddedPACConcept, decide_eq_true_eq]
          exact hSb_anch b
        · simp only [P, vcHardLaw]
          rw [ite_eq_right hanch]
          by_cases hlt : (a r).1.1.val < d
          · have hz : (a r).1.2 ≠ 0 := hr2 hlt
            simp [hlt, hz]
          · simp [hlt]
      · simp [hlab]
    simp [hprob0]
  have hamp_on_fiber (b : Fin d → Bool) (μ : SymT) (a : PACBasis (k + d) p t)
      (ha : a ∈ fiber μ) :
      paddedPACCopies (S_b b).val P a = symAmp b μ := by
    obtain ⟨_, hval, hle, hsym⟩ := mem_filter.mp ha
    -- Count of `isSome` in `wordSym a hle` equals `tCount a`.
    have hr_eq : (μ.val.filter fun x : Option (Fin d × Bool) => x.isSome).card = tCount a := by
      rw [← hsym]
      change ((Multiset.map _ (univ.filter fun r : Fin t => (a r).1.1.val < d).val +
        Multiset.replicate (s - tCount a) none).filter fun x : Option (Fin d × Bool) => x.isSome).card = tCount a
      rw [Multiset.filter_add, Multiset.card_add]
      have hrep : (Multiset.filter (fun x : Option (Fin d × Bool) => x.isSome)
          (Multiset.replicate (s - tCount a) none)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
        intro x hx
        obtain ⟨hmem, hsome⟩ := Multiset.mem_filter.mp hx
        rw [Multiset.eq_of_mem_replicate hmem] at hsome
        simp at hsome
      have hmap : (Multiset.filter (fun x : Option (Fin d × Bool) => x.isSome)
          ((univ.filter fun r : Fin t => (a r).1.1.val < d).val.map fun r =>
            if hr : (a r).1.1.val < d then some ((⟨(a r).1.1.val, hr⟩ : Fin d), (a r).2) else none)).card =
          tCount a := by
        rw [Multiset.filter_map, Multiset.card_map]
        have hpred : ∀ r ∈ (univ.filter fun r : Fin t => (a r).1.1.val < d).val,
            (if hr : (a r).1.1.val < d then some ((⟨(a r).1.1.val, hr⟩ : Fin d), (a r).2) else none).isSome =
              true := by
          intro r hr
          have hr' : r ∈ univ.filter fun r : Fin t => (a r).1.1.val < d := hr
          have hlt : (a r).1.1.val < d := (Finset.mem_filter.mp hr').2
          simp [hlt]
        have hfilt : Multiset.filter
            ((fun x : Option (Fin d × Bool) => x.isSome = true) ∘ fun r =>
              if hr : (a r).1.1.val < d then some ((⟨(a r).1.1.val, hr⟩ : Fin d), (a r).2) else none)
            (univ.filter fun r : Fin t => (a r).1.1.val < d).val =
            (univ.filter fun r : Fin t => (a r).1.1.val < d).val :=
          Multiset.filter_eq_self.mpr hpred
        rw [hfilt]
        rfl
      omega
    -- Membership of `some (i, β)` in `μ.val` iff realized at some active position.
    have hmem_some (i : Fin d) (β : Bool) :
        some (i, β) ∈ μ.val ↔
          ∃ r : Fin t, ∃ hr : (a r).1.1.val < d, (⟨(a r).1.1.val, hr⟩ : Fin d) = i ∧ (a r).2 = β := by
      rw [← hsym]
      change some (i, β) ∈ (Multiset.map _ (univ.filter fun r : Fin t => (a r).1.1.val < d).val +
        Multiset.replicate (s - tCount a) none) ↔ _
      rw [Multiset.mem_add, Multiset.mem_replicate]
      have hnotnone : ¬ ((s - tCount a ≠ 0) ∧ some (i, β) = none) := by simp
      simp only [hnotnone, or_false, Multiset.mem_map]
      constructor
      · rintro ⟨r, hr, hEq⟩
        have hlt : (a r).1.1.val < d := (Finset.mem_filter.mp (Finset.mem_def.mpr hr)).2
        rw [dite_eq_left hlt] at hEq
        have hpair := Option.some.inj hEq
        exact ⟨r, hlt, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
      · rintro ⟨r, hlt, hi, hβ⟩
        refine ⟨r, Finset.mem_def.mp (Finset.mem_filter.mpr ⟨mem_univ r, hlt⟩), ?_⟩
        rw [dite_eq_left hlt, hi, hβ]
    -- Check label consistency across all active positions.
    have hcons :
        (∀ (i : Fin d) (β : Bool), some (i, β) ∈ μ.val → β = b i) ↔
          ∀ r : Fin t, ∀ hr : (a r).1.1.val < d, (a r).2 = b ⟨(a r).1.1.val, hr⟩ := by
      constructor
      · intro h r hr
        exact h ⟨(a r).1.1.val, hr⟩ (a r).2 ((hmem_some _ _).mpr ⟨r, hr, rfl, rfl⟩)
      · intro h i β hmem
        obtain ⟨r, hr, rfl, rfl⟩ := (hmem_some i β).mp hmem
        exact h r hr
    dsimp only [symAmp]
    rw [hr_eq]
    by_cases hok : ∀ (i : Fin d) (β : Bool), some (i, β) ∈ μ.val → β = b i
    · rw [ite_eq_left hok]
      have hok' := hcons.mp hok
      unfold paddedPACCopies
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun r : Fin t => (a r).1.1.val < d)]
      have hact :
          (∏ r ∈ univ.filter fun r : Fin t => (a r).1.1.val < d,
              (Real.sqrt ((paddedPACExampleLaw (S_b b).val P).prob (a r)) : ℂ)) =
            ((Real.sqrt ((4 * ε) / (d : ℝ)) ^ tCount a : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hlt : (a r).1.1.val < d := (mem_filter.mp hr).2
        have hpad : (a r).1.2 = 0 := by
          rcases hval r with ⟨hanch, _⟩ | ⟨_, hz⟩
          · have : (a r).1.1.val = d := congrArg (fun z => z.1.val) hanch
            omega
          · exact hz
        have hlab : (a r).2 = paddedPACConcept (S_b b).val (a r).1 := by
          rw [hok' r hlt, paddedPACConcept]
          symm
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq]
          have hmem_eq : (a r).1.1 ∈ (S_b b).val ↔ (⟨(a r).1.1.val, by omega⟩ : Fin (k + d)) ∈ (S_b b).val :=
            Iff.rfl
          exact hmem_eq.trans (hSb_shat b ⟨(a r).1.1.val, hlt⟩)
        have hne_anch : (a r).1 ≠ (⟨d, by omega⟩, (0 : ZMod p)) := by
          intro hEq
          have : (a r).1.1.val = d := congrArg (fun z => z.1.val) hEq
          omega
        have hprob_eq : (paddedPACExampleLaw (S_b b).val P).prob (a r) = (4 * ε) / (d : ℝ) := by
          simp only [paddedPACExampleLaw, hlab, ite_true, P, vcHardLaw, hne_anch, ite_false, hlt,
            hpad, and_self]
        rw [hprob_eq]
      have hanch_prod :
          (∏ r ∈ univ.filter fun r : Fin t => ¬ (a r).1.1.val < d,
              (Real.sqrt ((paddedPACExampleLaw (S_b b).val P).prob (a r)) : ℂ)) =
            ((Real.sqrt (1 - 4 * ε) ^ (t - tCount a) : ℝ) : ℂ) := by
        have hcard_not : (univ.filter fun r : Fin t => ¬ (a r).1.1.val < d).card = t - tCount a := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (univ : Finset (Fin t))) (p := fun r : Fin t => (a r).1.1.val < d)
          simp only [card_univ, Fintype.card_fin] at hadd
          change tCount a + (univ.filter fun r : Fin t => ¬ (a r).1.1.val < d).card = t at hadd
          omega
        rw [← hcard_not, Complex.ofReal_pow, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hnotlt : ¬ (a r).1.1.val < d := (mem_filter.mp hr).2
        rcases hval r with ⟨hanch, htrue⟩ | ⟨hlt, _⟩
        · have hlab : (a r).2 = paddedPACConcept (S_b b).val (a r).1 := by
            rw [htrue, hanch, paddedPACConcept]
            symm
            exact decide_eq_true_eq.mpr (hSb_anch b)
          have hprob_eq : (paddedPACExampleLaw (S_b b).val P).prob (a r) = 1 - 4 * ε := by
            simp only [paddedPACExampleLaw, hlab, ite_true, P, vcHardLaw, hanch]
          rw [hprob_eq]
        · exact (hnotlt hlt).elim
      rw [hact, hanch_prod, Complex.ofReal_mul]
      ring
    · rw [ite_eq_right hok]
      have hbad : ¬ ∀ r : Fin t, ∀ hr : (a r).1.1.val < d, (a r).2 = b ⟨(a r).1.1.val, hr⟩ :=
        fun h => hok (hcons.mpr h)
      push Not at hbad
      obtain ⟨r, hr, hne⟩ := hbad
      unfold paddedPACCopies
      apply Finset.prod_eq_zero (mem_univ r)
      have hlab : (a r).2 ≠ paddedPACConcept (S_b b).val (a r).1 := by
        intro hEq
        apply hne
        rw [hEq, paddedPACConcept]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        have hmem_eq : (a r).1.1 ∈ (S_b b).val ↔ (⟨(a r).1.1.val, by omega⟩ : Fin (k + d)) ∈ (S_b b).val :=
          Iff.rfl
        exact hmem_eq.trans (hSb_shat b ⟨(a r).1.1.val, hr⟩)
      simp [paddedPACExampleLaw, hlab]
  -- For each `b`, truncate `v_b = w_b + e_b` at `tCount ≤ s`, bound `‖e_b‖² ≤ 1/8`, and expand `w_b`.
  let vVec (b : Fin d → Bool) (idx : Fin D) : ℂ := paddedPACCopies (S_b b).val P (q idx)
  let wVec (b : Fin d → Bool) (idx : Fin D) : ℂ :=
    if tCount (q idx) ≤ s then vVec b idx else 0
  let eVec (b : Fin d → Bool) (idx : Fin D) : ℂ :=
    if tCount (q idx) ≤ s then 0 else vVec b idx
  have hsplit (b : Fin d → Bool) : vVec b = wVec b + eVec b := by
    funext idx
    dsimp only [Pi.add_apply, wVec, eVec]
    split_ifs <;> simp
  have heNorm (b : Fin d → Bool) : (∑ idx : Fin D, ‖eVec b idx‖ ^ 2) ≤ 1 / 8 := by
    have hsum : (∑ idx : Fin D, ‖eVec b idx‖ ^ 2) =
        MeasureProb (paddedPACCopies (S_b b).val P)
          (univ.filter fun a : PACBasis (k + d) p t => s < tCount a) := by
      unfold MeasureProb
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv q (fun idx => ‖eVec b idx‖ ^ 2)
        (fun a => if s < tCount a then BornProb (paddedPACCopies (S_b b).val P) a else 0) ?_
      intro idx
      dsimp only [eVec, vVec, BornProb]
      by_cases hle : tCount (q idx) ≤ s
      · have hnot : ¬ s < tCount (q idx) := not_lt.mpr hle
        simp [hle, hnot]
      · have hlt : s < tCount (q idx) := lt_of_not_ge hle
        simp [hle, hlt]
    rw [hsum, measureProb_paddedPAC_event]
    have hmarkov : ((s + 1 : ℕ) : ℝ) *
        (∑ w : Fin t → Fin (k + d) × ZMod p,
          if s < (univ.filter fun r : Fin t => (w r).1.val < d).card then P.probOf w else 0) ≤
        (t : ℝ) * (4 * ε) := by
      rw [Finset.mul_sum]
      calc
        (∑ w : Fin t → Fin (k + d) × ZMod p,
            ((s + 1 : ℕ) : ℝ) *
              if s < (univ.filter fun r : Fin t => (w r).1.val < d).card then P.probOf w else 0)
          ≤ ∑ w : Fin t → Fin (k + d) × ZMod p,
              ((univ.filter fun r : Fin t => (w r).1.val < d).card : ℝ) * P.probOf w := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs with hlt
            · apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun r _ => P.nonneg _)
              exact_mod_cast (Nat.succ_le_of_lt hlt)
            · rw [mul_zero]
              exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun r _ => P.nonneg _)
        _ = (t : ℝ) * ∑ x : Fin (k + d) × ZMod p, if x.1.val < d then P.prob x else 0 :=
            expected_indicator_count P (fun x => x.1.val < d) t
        _ = (t : ℝ) * (4 * ε) := by
            congr 1
            rw [Fintype.sum_prod_type]
            have hinner (i : Fin (k + d)) :
                (∑ y : ZMod p, if i.val < d then P.prob (i, y) else 0) =
                  if i.val < d then (4 * ε) / (d : ℝ) else 0 := by
              by_cases hi : i.val < d
              · have hne : i ≠ ⟨d, by omega⟩ := fun h => by
                  have : i.val = d := congrArg Fin.val h; omega
                have hterm (y : ZMod p) :
                    P.prob (i, y) = if y = 0 then (4 * ε) / (d : ℝ) else 0 := by
                  dsimp only [P, vcHardLaw]
                  have hne' : (i, y) ≠ (⟨d, by omega⟩, (0 : ZMod p)) := fun h =>
                    hne (congrArg Prod.fst h)
                  rw [ite_eq_right hne']
                  by_cases hy : y = 0 <;> simp [hi, hy]
                simp only [ite_true, hi, hterm, Finset.sum_ite_eq', mem_univ]
              · simp [hi]
            simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (univ.filter fun i : Fin (k + d) => i.val < d).card = d := by
              have hbij : (univ.filter fun i : Fin (k + d) => i.val < d).card =
                  (univ : Finset (Fin d)).card := by
                refine card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
                · intro _ _; exact mem_univ _
                · intro a _ b _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
                · intro j _; exact ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩
              simpa using hbij
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            rw [hcard]
            field_simp [hd_ne]
    have hs1 : 32 * ε * (t : ℝ) < ((s + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (32 * ε * (t : ℝ))
    have hpos_s1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hsum_nonneg : 0 ≤ ∑ w : Fin t → Fin (k + d) × ZMod p,
        if s < (univ.filter fun r : Fin t => (w r).1.val < d).card then P.probOf w else 0 := by
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · exact Finset.prod_nonneg fun r _ => P.nonneg _
      · rfl
    nlinarith
  -- Expand `wVec b` in `{uBasis μ}` with `∑ μ, ‖c_b μ‖² ≤ 1`.
  have hwBound (b : Fin d → Bool) (G : ↥(couponSetChoices (k + d) k)) :
      povmQForm M G (wVec b) ≤ ∑ μ : SymT, povmQForm M G (uBasis μ) := by
    let coeff (μ : SymT) : ℂ := ((Real.sqrt ((fiber μ).card : ℝ) : ℝ) : ℂ) * symAmp b μ
    refine povmQForm_linComb_le M G coeff uBasis (wVec b) ?_ ?_
    · intro idx
      by_cases hle : tCount (q idx) ≤ s
      · by_cases hval : validWord (q idx)
        · let μ₀ : SymT := wordSym (q idx) hle
          have hmem₀ : q idx ∈ fiber μ₀ := mem_filter.mpr ⟨mem_univ _, hval, hle, rfl⟩
          have hcard_pos : 0 < (fiber μ₀).card := Finset.card_pos.mpr ⟨q idx, hmem₀⟩
          have hsqrt_ne : (Real.sqrt ((fiber μ₀).card : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hcard_pos))
          have hsingle (μ : SymT) :
              coeff μ * uBasis μ idx = if μ = μ₀ then symAmp b μ₀ else 0 := by
            by_cases hμ : μ = μ₀
            · subst hμ
              simp only [ite_true, coeff, uBasis, hmem₀]
              field_simp [hsqrt_ne]
            · have hnotmem : q idx ∉ fiber μ := by
                intro hm
                obtain ⟨_, _, hle', hEq⟩ := mem_filter.mp hm
                exact hμ hEq.symm
              simp only [uBasis, hnotmem, ite_false, mul_zero, ite_eq_right hμ]
          simp_rw [hsingle]
          rw [Finset.sum_ite_eq' (univ : Finset SymT) μ₀ (fun _ => symAmp b μ₀),
            ite_eq_left (mem_univ μ₀)]
          simp only [wVec, hle, ite_true, vVec]
          exact hamp_on_fiber b μ₀ (q idx) hmem₀
        · have hzero : ∀ μ : SymT, q idx ∉ fiber μ := fun μ hm => hval (mem_filter.mp hm).2.1
          simp only [wVec, hle, ite_true, vVec, hamp_zero_invalid b (q idx) hval]
          symm
          exact Finset.sum_eq_zero fun μ _ => by simp [uBasis, hzero μ]
      · have hzero : ∀ μ : SymT, q idx ∉ fiber μ := fun μ hm => hle (mem_filter.mp hm).2.2.choose
        simp only [wVec, hle, ite_false]
        symm
        exact Finset.sum_eq_zero fun μ _ => by simp [uBasis, hzero μ]
    · have hnorm_coeff (μ : SymT) :
          ‖coeff μ‖ ^ 2 = ∑ a ∈ fiber μ, ‖paddedPACCopies (S_b b).val P a‖ ^ 2 := by
        have hconst : ∀ a ∈ fiber μ, ‖paddedPACCopies (S_b b).val P a‖ ^ 2 = ‖symAmp b μ‖ ^ 2 :=
          fun a ha => by rw [hamp_on_fiber b μ a ha]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        dsimp only [coeff]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)]
      simp_rw [hnorm_coeff]
      have hdisj : Set.PairwiseDisjoint (univ : Finset SymT) fiber := by
        intro μ₁ _ μ₂ _ hne
        refine disjoint_left.mpr fun a h1 h2 => hne ?_
        obtain ⟨_, _, _, hEq1⟩ := mem_filter.mp h1
        obtain ⟨_, _, _, hEq2⟩ := mem_filter.mp h2
        exact hEq1.symm.trans hEq2
      rw [← Finset.sum_biUnion hdisj]
      calc
        (∑ a ∈ univ.biUnion fiber, ‖paddedPACCopies (S_b b).val P a‖ ^ 2)
          ≤ ∑ a : PACBasis (k + d) p t, ‖paddedPACCopies (S_b b).val P a‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = 1 := normalized_paddedPACCopies (S_b b).val P
  -- For each `b`, lower-bound `∑_{G good for b} povmQForm M G (wVec b) ≥ 1 / 4`.
  let goodG (b : Fin d → Bool) (G : ↥(couponSetChoices (k + d) k)) : Prop :=
    paddedPACError P (S_b b).val G.val ≤ ε
  have hgood_quarter (b : Fin d → Bool) :
      (1 / 4 : ℝ) ≤ ∑ G with goodG b G, povmQForm M G (wVec b) := by
    have hsucc := hPAC (S_b b) P
    unfold paddedPACSuccess at hsucc
    simp_rw [povmRecordLaw_prob_eq_qForm] at hsucc
    have htri :
        (∑ G with goodG b G, povmQForm M G (vVec b)) ≤
          2 * (∑ G with goodG b G, povmQForm M G (wVec b)) +
          2 * (∑ G with goodG b G, povmQForm M G (eVec b)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun G _ => ?_
      rw [hsplit b]
      exact povmQForm_add_le M G (wVec b) (eVec b)
    have herr_sum : (∑ G with goodG b G, povmQForm M G (eVec b)) ≤ 1 / 8 := by
      calc
        (∑ G with goodG b G, povmQForm M G (eVec b))
          ≤ ∑ G : ↥(couponSetChoices (k + d) k), povmQForm M G (eVec b) :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun G _ _ => povmQForm_nonneg M G (eVec b))
        _ = ∑ idx : Fin D, ‖eVec b idx‖ ^ 2 := sum_povmQForm_eq_norm_sq M (eVec b)
        _ ≤ 1 / 8 := heNorm b
    change 1 - δ ≤ ∑ G with goodG b G, povmQForm M G (vVec b) at hsucc
    linarith
  -- Count how many `b` each fixed `G` can be `ε`-good for: at most `∑_{j ≤ d/4} C(d, j)`.
  have hcount_b (G : ↥(couponSetChoices (k + d) k)) :
      (univ.filter fun b : Fin d → Bool => goodG b G).card ≤
        ∑ j ∈ Finset.range (d / 4 + 1), d.choose j := by
    let hG : Fin d → Bool := fun i => paddedPACConcept G.val (⟨i.val, by omega⟩, (0 : ZMod p))
    rw [← hammingBall_card_eq (r := d / 4) hG]
    refine Finset.card_le_card fun b hb => ?_
    have herr : paddedPACError P (S_b b).val G.val ≤ ε := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have herr_ge : ((univ.filter fun i : Fin d => b i ≠ hG i).card : ℝ) * ((4 * ε) / (d : ℝ)) ≤
        paddedPACError P (S_b b).val G.val := by
      let emb : Fin d ↪ Fin (k + d) × ZMod p :=
        ⟨fun i => (⟨i.val, by omega⟩, 0), fun i₁ i₂ h => Fin.ext (congrArg (fun z => z.1.val) h)⟩
      let mis := univ.filter fun i : Fin d => b i ≠ hG i
      calc
        (mis.card : ℝ) * ((4 * ε) / (d : ℝ))
          = ∑ i ∈ mis, (4 * ε) / (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ z ∈ mis.map emb,
              if paddedPACConcept (S_b b).val z = paddedPACConcept G.val z then 0 else P.prob z := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hemb : emb i = (⟨i.val, by omega⟩, (0 : ZMod p)) := rfl
            have hbi : paddedPACConcept (S_b b).val (emb i) = b i := by
              rw [hemb, paddedPACConcept]
              exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hSb_shat b i)
            have hne : paddedPACConcept (S_b b).val (emb i) ≠ paddedPACConcept G.val (emb i) := by
              rw [hbi]
              exact (mem_filter.mp hi).2
            rw [ite_eq_right hne]
            have hne_anch : emb i ≠ (⟨d, by omega⟩, (0 : ZMod p)) := fun h => by
              have : i.val = d := congrArg (fun z => z.1.val) h; omega
            rw [hemb] at hne_anch ⊢
            simp only [P, vcHardLaw, ite_eq_right hne_anch, i.isLt, and_self, ite_true]
        _ ≤ paddedPACError P (S_b b).val G.val := by
            unfold paddedPACError
            refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => ?_
            split_ifs
            · rfl
            · exact P.nonneg z
    have h4mul : ((univ.filter fun i : Fin d => b i ≠ hG i).card : ℝ) * 4 ≤ (d : ℝ) := by
      have h1 : ((univ.filter fun i : Fin d => b i ≠ hG i).card : ℝ) * ((4 * ε) / (d : ℝ)) ≤ ε :=
        herr_ge.trans herr
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have h2 := (mul_le_mul_iff_of_pos_right hdR).mpr h1
      have h3 : ((univ.filter fun i : Fin d => b i ≠ hG i).card : ℝ) * ((4 * ε) / (d : ℝ)) * (d : ℝ) =
          ((univ.filter fun i : Fin d => b i ≠ hG i).card : ℝ) * 4 * ε := by
        field_simp [hdR.ne']
      rw [h3] at h2
      nlinarith
    have h4nat : (univ.filter fun i : Fin d => b i ≠ hG i).card * 4 ≤ d := by exact_mod_cast h4mul
    omega
  -- Sum over all `2^d` bitstrings `b`.
  let Bball : ℕ := ∑ j ∈ Finset.range (d / 4 + 1), d.choose j
  have hmain : (1 / 4 : ℝ) * (2 : ℝ) ^ d ≤ (Bball : ℝ) * ((2 * d + s).choose s : ℝ) := by
    have hcardSym : Fintype.card SymT = (2 * d + s).choose s := by
      dsimp only [SymT]
      rw [Sym.card_sym_eq_choose]
      simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      congr 1
      omega
    calc
      (1 / 4 : ℝ) * (2 : ℝ) ^ d
        = ∑ _b : Fin d → Bool, (1 / 4 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_bool, Fintype.card_fin]
          ring
      _ ≤ ∑ b : Fin d → Bool, ∑ G with goodG b G, povmQForm M G (wVec b) :=
          Finset.sum_le_sum fun b _ => hgood_quarter b
      _ = ∑ G : ↥(couponSetChoices (k + d) k), ∑ b with goodG b G, povmQForm M G (wVec b) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
      _ ≤ ∑ G : ↥(couponSetChoices (k + d) k),
            (Bball : ℝ) * ∑ μ : SymT, povmQForm M G (uBasis μ) := by
          refine Finset.sum_le_sum fun G _ => ?_
          calc
            (∑ b with goodG b G, povmQForm M G (wVec b))
              ≤ ∑ _b with goodG _b G, ∑ μ : SymT, povmQForm M G (uBasis μ) :=
                Finset.sum_le_sum fun b _ => hwBound b G
            _ = ((univ.filter fun b : Fin d → Bool => goodG b G).card : ℝ) *
                  ∑ μ : SymT, povmQForm M G (uBasis μ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Bball : ℝ) * ∑ μ : SymT, povmQForm M G (uBasis μ) := by
                apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcount_b G)
                exact sum_nonneg fun μ _ => povmQForm_nonneg M G (uBasis μ)
      _ = (Bball : ℝ) * ∑ μ : SymT, ∑ G : ↥(couponSetChoices (k + d) k), povmQForm M G (uBasis μ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (Bball : ℝ) * (Fintype.card SymT : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          calc
            (∑ μ : SymT, ∑ G : ↥(couponSetChoices (k + d) k), povmQForm M G (uBasis μ))
              = ∑ μ : SymT, ∑ idx : Fin D, ‖uBasis μ idx‖ ^ 2 := by
                refine Finset.sum_congr rfl fun μ _ => sum_povmQForm_eq_norm_sq M (uBasis μ)
            _ ≤ ∑ _μ : SymT, (1 : ℝ) := Finset.sum_le_sum fun μ _ => huNorm μ
            _ = (Fintype.card SymT : ℝ) := by simp
      _ = (Bball : ℝ) * ((2 * d + s).choose s : ℝ) := by rw [hcardSym]
  -- Extract the linear lower bound `s ≥ d / 288`, hence `t ≥ d / (9216 ε)`.
  have hpow4 : (1 / 256 : ℝ) * (16 : ℝ) ^ d ≤
      (256 / 27 : ℝ) ^ d * ((441 / 400 : ℝ) ^ (4 * d) * (21 : ℝ) ^ (4 * s)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hmain 4
    have hL : ((1 / 4 : ℝ) * (2 : ℝ) ^ d) ^ 4 = (1 / 256 : ℝ) * (16 : ℝ) ^ d := by
      rw [mul_pow, ← pow_mul, mul_comm d 4, pow_mul]
      norm_num
    rw [hL, mul_pow] at h1
    have hB : (Bball : ℝ) ^ 4 ≤ (256 / 27 : ℝ) ^ d := hammingBall_fourth_pow_le d
    have hC : (((2 * d + s).choose s : ℝ)) ^ 4 ≤ (441 / 400 : ℝ) ^ (4 * d) * (21 : ℝ) ^ (4 * s) := by
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (multichoose_upper_bound d s) 4
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 4, mul_comm s 4] at h2
      exact h2
    exact h1.trans (mul_le_mul hB hC (by positivity) (by positivity))
  have hratio : (1 / 256 : ℝ) * (9 / 8 : ℝ) ^ d ≤ (21 : ℝ) ^ (4 * s) := by
    have hbase_le : (9 / 8 : ℝ) * ((256 / 27 : ℝ) * (441 / 400 : ℝ) ^ 4) ≤ 16 := by norm_num
    have hpow_le : (9 / 8 : ℝ) ^ d * ((256 / 27 : ℝ) ^ d * (441 / 400 : ℝ) ^ (4 * d)) ≤ (16 : ℝ) ^ d := by
      have hrew : (9 / 8 : ℝ) ^ d * ((256 / 27 : ℝ) ^ d * (441 / 400 : ℝ) ^ (4 * d)) =
          ((9 / 8 : ℝ) * ((256 / 27 : ℝ) * (441 / 400 : ℝ) ^ 4)) ^ d := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm 4 d]
      rw [hrew]
      exact pow_le_pow_left₀ (by positivity) hbase_le d
    have hmul : (1 / 256 : ℝ) * (9 / 8 : ℝ) ^ d *
        ((256 / 27 : ℝ) ^ d * (441 / 400 : ℝ) ^ (4 * d)) ≤
        (21 : ℝ) ^ (4 * s) * ((256 / 27 : ℝ) ^ d * (441 / 400 : ℝ) ^ (4 * d)) := by
      calc
        _ = (1 / 256 : ℝ) * ((9 / 8 : ℝ) ^ d * ((256 / 27 : ℝ) ^ d * (441 / 400 : ℝ) ^ (4 * d))) := by ring
        _ ≤ (1 / 256 : ℝ) * (16 : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ ≤ (256 / 27 : ℝ) ^ d * ((441 / 400 : ℝ) ^ (4 * d) * (21 : ℝ) ^ (4 * s)) := hpow4
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hlog := Real.log_le_log (by positivity) hratio
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
    one_div, Real.log_inv] at hlog
  push_cast at hlog
  have h98 := log_nine_eighths_ge
  have h256 := log_256_le_six
  have h21 := log_21_le_four
  have hd108R : (108 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd108
  have hs_ge : (d : ℝ) / 288 ≤ (s : ℝ) := by
    have h1 : (d : ℝ) / 9 ≤ (d : ℝ) * Real.log (9 / 8) := by nlinarith
    have h2 : 4 * (s : ℝ) * Real.log 21 ≤ 16 * (s : ℝ) := by
      have : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    linarith
  have hs_le : (s : ℝ) ≤ 32 * ε * (t : ℝ) := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Part D: Tensor-product POVM boosting and full-range two-term lower bound -/

/-- Tensor product of two finite POVMs using `finProdFinEquiv`. -/
private noncomputable def tensorPOVM {O₁ O₂ : Type} [Fintype O₁] [Fintype O₂] {D₁ D₂ : ℕ}
    (M₁ : FinitePOVM O₁ D₁) (M₂ : FinitePOVM O₂ D₂) : FinitePOVM (O₁ × O₂) (D₁ * D₂) where
  effect o := Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let r := finProdFinEquiv.symm j
    M₁.effect o.1 p.1 r.1 * M₂.effect o.2 p.2 r.2
  effect_sum := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    let p := finProdFinEquiv.symm i
    let r := finProdFinEquiv.symm j
    have hfac :
        (∑ o₁ : O₁, ∑ o₂ : O₂, M₁.effect o₁ p.1 r.1 * M₂.effect o₂ p.2 r.2) =
          (∑ o₁ : O₁, M₁.effect o₁ p.1 r.1) * (∑ o₂ : O₂, M₂.effect o₂ p.2 r.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o₁ _ => (Finset.mul_sum _ _ _).symm
    change (∑ o₁ : O₁, ∑ o₂ : O₂, M₁.effect o₁ p.1 r.1 * M₂.effect o₂ p.2 r.2) = _
    rw [hfac]
    have h1 : (∑ o₁ : O₁, M₁.effect o₁ p.1 r.1) = if p.1 = r.1 then 1 else 0 := by
      have := congrArg (fun A : Operator D₁ => A p.1 r.1) M₁.effect_sum
      simpa [Matrix.sum_apply, Matrix.one_apply] using this
    have h2 : (∑ o₂ : O₂, M₂.effect o₂ p.2 r.2) = if p.2 = r.2 then 1 else 0 := by
      have := congrArg (fun A : Operator D₂ => A p.2 r.2) M₂.effect_sum
      simpa [Matrix.sum_apply, Matrix.one_apply] using this
    rw [h1, h2]
    have hij : i = j ↔ p.1 = r.1 ∧ p.2 = r.2 := by
      rw [← finProdFinEquiv.symm.injective.eq_iff, Prod.ext_iff]
    by_cases h : i = j
    · obtain ⟨h1', h2'⟩ := hij.mp h
      simp [h, h1', h2']
    · have hnot : ¬ (p.1 = r.1 ∧ p.2 = r.2) := fun hc => h (hij.mpr hc)
      simp only [h, ite_false]
      by_cases h1' : p.1 = r.1
      · have h2' : p.2 ≠ r.2 := fun h2' => hnot ⟨h1', h2'⟩
        simp [h1', h2']
      · simp [h1']
  weight o := M₁.weight o.1 * M₂.weight o.2
  weight_nonneg o := mul_nonneg (M₁.weight_nonneg o.1) (M₂.weight_nonneg o.2)
  factor o := Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let r := finProdFinEquiv.symm j
    M₁.factor o.1 p.1 r.1 * M₂.factor o.2 p.2 r.2
  effect_eq_factor o := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Complex.ofReal_mul]
    let p := finProdFinEquiv.symm i
    let r := finProdFinEquiv.symm j
    have hsum :
        (∑ k : Fin (D₁ * D₂),
            star (M₁.factor o.1 (finProdFinEquiv.symm k).1 p.1 *
              M₂.factor o.2 (finProdFinEquiv.symm k).2 p.2) *
            (M₁.factor o.1 (finProdFinEquiv.symm k).1 r.1 *
              M₂.factor o.2 (finProdFinEquiv.symm k).2 r.2)) =
          (∑ k₁ : Fin D₁, star (M₁.factor o.1 k₁ p.1) * M₁.factor o.1 k₁ r.1) *
          (∑ k₂ : Fin D₂, star (M₂.factor o.2 k₂ p.2) * M₂.factor o.2 k₂ r.2) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin D₁ × Fin D₂ =>
        star (M₁.factor o.1 q.1 p.1 * M₂.factor o.2 q.2 p.2) *
          (M₁.factor o.1 q.1 r.1 * M₂.factor o.2 q.2 r.2)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [star_mul]
      ring
    change M₁.effect o.1 p.1 r.1 * M₂.effect o.2 p.2 r.2 =
      ((M₁.weight o.1 : ℂ) * (M₂.weight o.2 : ℂ)) *
        (∑ k : Fin (D₁ * D₂),
          star (M₁.factor o.1 (finProdFinEquiv.symm k).1 p.1 *
            M₂.factor o.2 (finProdFinEquiv.symm k).2 p.2) *
          (M₁.factor o.1 (finProdFinEquiv.symm k).1 r.1 *
            M₂.factor o.2 (finProdFinEquiv.symm k).2 r.2))
    rw [hsum, M₁.effect_eq_factor o.1, M₂.effect_eq_factor o.2]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
    ring

private theorem tensorPOVM_prob_pure {O₁ O₂ : Type} [Fintype O₁] [Fintype O₂] {D₁ D₂ : ℕ}
    (M₁ : FinitePOVM O₁ D₁) (M₂ : FinitePOVM O₂ D₂)
    (v₁ : Fin D₁ → ℂ) (v₂ : Fin D₂ → ℂ) (v : Fin (D₁ * D₂) → ℂ)
    (hv : ∀ i : Fin (D₁ * D₂), v i = v₁ (finProdFinEquiv.symm i).1 * v₂ (finProdFinEquiv.symm i).2)
    (hρ₁ : IsDensityOperator (outerProduct v₁))
    (hρ₂ : IsDensityOperator (outerProduct v₂))
    (hρ : IsDensityOperator (outerProduct v)) (o₁ : O₁) (o₂ : O₂) :
    (povmRecordLaw (tensorPOVM M₁ M₂) (outerProduct v) hρ).prob (o₁, o₂) =
      (povmRecordLaw M₁ (outerProduct v₁) hρ₁).prob o₁ *
      (povmRecordLaw M₂ (outerProduct v₂) hρ₂).prob o₂ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, povmRecordLaw_prob_complex, povmRecordLaw_prob_complex,
    povmRecordLaw_prob_complex]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProduct_apply, tensorPOVM,
    Matrix.of_apply, ← Complex.star_def]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin D₁ × Fin D₂ =>
    ∑ j : Fin (D₁ * D₂),
      (M₁.effect o₁ p.1 (finProdFinEquiv.symm j).1 * M₂.effect o₂ p.2 (finProdFinEquiv.symm j).2) *
      (v j * star (v (finProdFinEquiv p))))
    (fun i => by simp only [Equiv.apply_symm_apply])]
  have hinner (p : Fin D₁ × Fin D₂) :
      (∑ j : Fin (D₁ * D₂),
          (M₁.effect o₁ p.1 (finProdFinEquiv.symm j).1 * M₂.effect o₂ p.2 (finProdFinEquiv.symm j).2) *
          (v j * star (v (finProdFinEquiv p)))) =
        (∑ j₁ : Fin D₁, M₁.effect o₁ p.1 j₁ * (v₁ j₁ * star (v₁ p.1))) *
        (∑ j₂ : Fin D₂, M₂.effect o₂ p.2 j₂ * (v₂ j₂ * star (v₂ p.2))) := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun r : Fin D₁ × Fin D₂ =>
      (M₁.effect o₁ p.1 r.1 * M₂.effect o₂ p.2 r.2) *
        (v (finProdFinEquiv r) * star (v (finProdFinEquiv p))))
      (fun j => by simp only [Equiv.apply_symm_apply])]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [hv (finProdFinEquiv (j₁, j₂)), hv (finProdFinEquiv p)]
    simp only [Equiv.symm_apply_apply, star_mul]
    ring
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]

/-- Computational-basis projective measurement as a `FinitePOVM`. -/
private noncomputable def compBasisPOVM (D : ℕ) : FinitePOVM (Fin D) D where
  effect k := Matrix.of fun i j => if i = k ∧ j = k then 1 else 0
  effect_sum := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp only [h, ite_false]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hi : i = k
      · subst hi
        simp [Ne.symm h]
      · simp [hi]
  weight _ := 1
  weight_nonneg _ := zero_le_one
  factor k := Matrix.of fun i j => if i = k ∧ j = k then 1 else 0
  effect_eq_factor k := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : i = k ∧ j = k
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro r _
      by_cases hi : i = k
      · have hj : j ≠ k := fun hj => h ⟨hi, hj⟩
        simp [hj]
      · simp [hi]

private theorem compBasisPOVM_prob_pure {D : ℕ} (v : Fin D → ℂ)
    (hρ : IsDensityOperator (outerProduct v)) (k : Fin D) :
    (povmRecordLaw (compBasisPOVM D) (outerProduct v) hρ).prob k = ‖v k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [povmRecordLaw_prob_complex]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProduct_apply, compBasisPOVM,
    Matrix.of_apply, ← Complex.star_def]
  have hterm (i : Fin D) :
      (∑ j : Fin D, (if i = k ∧ j = k then (1 : ℂ) else 0) * (v j * star (v i))) =
        if i = k then v k * star (v k) else 0 := by
    by_cases hi : i = k
    · subst hi
      simp [Finset.sum_ite_eq']
    · simp [hi]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Splitting `Fin (a + b) → α` into `(Fin a → α) × (Fin b → α)`. -/
private def splitFinFun {α : Type} (a b : ℕ) : (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) α)

private theorem paddedPACCopies_split {n p a b : ℕ} [NeZero p] (S : Finset (Fin n))
    (P : FinDist (Fin n × ZMod p)) (w : PACBasis n p (a + b)) :
    paddedPACCopies S P w =
      paddedPACCopies S P (splitFinFun a b w).1 *
      paddedPACCopies S P (splitFinFun a b w).2 := by
  unfold paddedPACCopies
  rw [Fin.prod_univ_add]
  rfl

/-- Variance of the empirical mismatch count of `m` i.i.d. draws from `P` equals `m p (1 - p) ≤ m p`. -/
private theorem empirical_variance_le {X : Type} [Fintype X] (P : FinDist X)
    (err : X → Bool) (m : ℕ) :
    let ind : X → ℝ := fun x => if err x then 1 else 0
    let p : ℝ := ∑ x : X, P.prob x * ind x
    (∑ w : Fin m → X, P.probOf w * ((∑ r : Fin m, ind (w r)) - (m : ℝ) * p) ^ 2) ≤
      (m : ℝ) * p := by
  classical
  intro ind p
  have hmean : ∑ x : X, P.prob x * (ind x - p) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
    exact sub_self p
  have hvar1 : ∑ x : X, P.prob x * (ind x - p) ^ 2 ≤ p := by
    have hsq (x : X) : P.prob x * (ind x - p) ^ 2 =
        P.prob x * ind x - 2 * p * (P.prob x * ind x) + p ^ 2 * P.prob x := by
      dsimp only [ind]
      by_cases hx : err x <;> simp [hx] <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one]
    nlinarith [sq_nonneg p]
  have hcent (w : Fin m → X) :
      ((∑ r : Fin m, ind (w r)) - (m : ℝ) * p) ^ 2 =
        ∑ r₁ : Fin m, ∑ r₂ : Fin m, (ind (w r₁) - p) * (ind (w r₂) - p) := by
    have h1 : (∑ r : Fin m, ind (w r)) - (m : ℝ) * p = ∑ r : Fin m, (ind (w r) - p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
  simp_rw [hcent, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter :
      (∑ r₁ : Fin m, ∑ w : Fin m → X,
          ∑ r₂ : Fin m, P.probOf w * ((ind (w r₁) - p) * (ind (w r₂) - p))) =
        ∑ r₁ : Fin m, ∑ r₂ : Fin m,
          ∑ w : Fin m → X, P.probOf w * ((ind (w r₁) - p) * (ind (w r₂) - p)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [houter]
  have hpair (r₁ r₂ : Fin m) :
      (∑ w : Fin m → X, P.probOf w * ((ind (w r₁) - p) * (ind (w r₂) - p))) =
        if r₁ = r₂ then ∑ x : X, P.prob x * (ind x - p) ^ 2 else 0 := by
    by_cases hEq : r₁ = r₂
    · subst hEq
      simp only [ite_true]
      let g (j : Fin m) (x : X) : ℝ :=
        if j = r₁ then P.prob x * (ind x - p) ^ 2 else P.prob x
      have hprod (w : Fin m → X) :
          P.probOf w * ((ind (w r₁) - p) * (ind (w r₁) - p)) = ∏ j : Fin m, g j (w j) := by
        unfold FinDist.probOf
        rw [← Finset.mul_prod_erase univ (fun j => P.prob (w j)) (mem_univ r₁)]
        rw [← Finset.mul_prod_erase univ (fun j => g j (w j)) (mem_univ r₁)]
        have hrest : (∏ j ∈ univ.erase r₁, g j (w j)) = ∏ j ∈ univ.erase r₁, P.prob (w j) :=
          Finset.prod_congr rfl fun j hj => by simp [g, (mem_erase.mp hj).1]
        rw [hrest]
        simp only [g, ite_true]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase univ _ (mem_univ r₁)]
      have hones : (∏ j ∈ univ.erase r₁, ∑ x : X, g j x) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [g, (mem_erase.mp hj).1, P.sum_one]
      rw [hones, mul_one]
      simp [g]
    · rw [ite_eq_right hEq]
      let g (j : Fin m) (x : X) : ℝ :=
        if j = r₁ then P.prob x * (ind x - p)
        else if j = r₂ then P.prob x * (ind x - p)
        else P.prob x
      have hprod (w : Fin m → X) :
          P.probOf w * ((ind (w r₁) - p) * (ind (w r₂) - p)) = ∏ j : Fin m, g j (w j) := by
        unfold FinDist.probOf
        have hr2mem : r₂ ∈ univ.erase r₁ := mem_erase.mpr ⟨Ne.symm hEq, mem_univ _⟩
        rw [← Finset.mul_prod_erase univ (fun j => P.prob (w j)) (mem_univ r₁),
          ← Finset.mul_prod_erase (univ.erase r₁) (fun j => P.prob (w j)) hr2mem]
        rw [← Finset.mul_prod_erase univ (fun j => g j (w j)) (mem_univ r₁),
          ← Finset.mul_prod_erase (univ.erase r₁) (fun j => g j (w j)) hr2mem]
        have hrest : (∏ j ∈ (univ.erase r₁).erase r₂, g j (w j)) =
            ∏ j ∈ (univ.erase r₁).erase r₂, P.prob (w j) :=
          Finset.prod_congr rfl fun j hj => by
            have h2 := (mem_erase.mp hj).1
            have h1 := (mem_erase.mp (mem_erase.mp hj).2).1
            simp [g, h1, h2]
        rw [hrest]
        simp only [g, ite_true, ite_eq_right (Ne.symm hEq)]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum g]
      apply Finset.prod_eq_zero (mem_univ r₁)
      simpa [g] using hmean
  simp_rw [hpair, Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hvar1 (Nat.cast_nonneg m)

private theorem chebyshev_good_empErr {n p m : ℕ} [NeZero p] (hm : 0 < m)
    (P : FinDist (Fin n × ZMod p)) (S G : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hgood : paddedPACError P S G ≤ ε) :
    MeasureProb (paddedPACCopies (t := m) S P)
      (univ.filter fun a : PACBasis n p m =>
        2 * ε * (m : ℝ) ≤ ((univ.filter fun r : Fin m => paddedPACConcept G (a r).1 ≠ (a r).2).card : ℝ)) ≤
      1 / ((m : ℝ) * ε) := by
  classical
  rw [measureProb_paddedPAC_event]
  dsimp only
  let err (x : Fin n × ZMod p) : Bool := decide (paddedPACConcept G x ≠ paddedPACConcept S x)
  let ind (x : Fin n × ZMod p) : ℝ := if err x then 1 else 0
  have hp_eq : (∑ x, P.prob x * ind x) = paddedPACError P S G := by
    unfold paddedPACError
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : paddedPACConcept S x = paddedPACConcept G x
    · simp [ind, err, h]
    · have h' : paddedPACConcept G x ≠ paddedPACConcept S x := Ne.symm h
      simp [ind, err, h, h']
  have hvar := empirical_variance_le P err m
  dsimp only at hvar
  change (∑ w : Fin m → Fin n × ZMod p, P.probOf w * ((∑ r : Fin m, ind (w r)) - (m : ℝ) * (∑ x, P.prob x * ind x)) ^ 2) ≤ (m : ℝ) * (∑ x, P.prob x * ind x) at hvar
  rw [hp_eq] at hvar
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmark : (ε * (m : ℝ)) ^ 2 *
      (∑ w : Fin m → Fin n × ZMod p,
        if 2 * ε * (m : ℝ) ≤
            ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ)
        then P.probOf w else 0) ≤ (m : ℝ) * paddedPACError P S G := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun w _ => ?_).trans hvar
    have hcnt : ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ) =
        ∑ r : Fin m, ind (w r) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : paddedPACConcept G (w r) = paddedPACConcept S (w r) <;> simp [ind, err, h]
    rw [hcnt]
    split_ifs with hge
    · have hdiff : ε * (m : ℝ) ≤ (∑ r : Fin m, ind (w r)) - (m : ℝ) * paddedPACError P S G := by
        nlinarith
      have hsq : (ε * (m : ℝ)) ^ 2 ≤ ((∑ r : Fin m, ind (w r)) - (m : ℝ) * paddedPACError P S G) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg fun _ _ => P.nonneg _)
    · rw [mul_zero]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => P.nonneg _) (sq_nonneg _)
  have hstep : (ε * (m : ℝ)) ^ 2 *
      (∑ w : Fin m → Fin n × ZMod p,
        if 2 * ε * (m : ℝ) ≤
            ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ)
        then P.probOf w else 0) ≤ (m : ℝ) * ε :=
    hmark.trans (mul_le_mul_of_nonneg_left hgood hmR.le)
  rw [le_div_iff₀ (by positivity)]
  have hstep' : ((m : ℝ) * ε) *
      ((∑ w : Fin m → Fin n × ZMod p,
          if 2 * ε * (m : ℝ) ≤
              ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ)
          then P.probOf w else 0) * ((m : ℝ) * ε)) ≤ ((m : ℝ) * ε) * 1 := by
    linarith [show (ε * (m : ℝ)) ^ 2 = ((m : ℝ) * ε) * ((m : ℝ) * ε) by ring]
  exact le_of_mul_le_mul_left hstep' (by positivity)

private theorem chebyshev_bad_empErr {n p m : ℕ} [NeZero p] (hm : 0 < m)
    (P : FinDist (Fin n × ZMod p)) (S G : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hbad : 4 * ε < paddedPACError P S G) :
    MeasureProb (paddedPACCopies (t := m) S P)
      (univ.filter fun a : PACBasis n p m =>
        ((univ.filter fun r : Fin m => paddedPACConcept G (a r).1 ≠ (a r).2).card : ℝ) ≤ 2 * ε * (m : ℝ)) ≤
      1 / ((m : ℝ) * ε) := by
  classical
  rw [measureProb_paddedPAC_event]
  dsimp only
  let err (x : Fin n × ZMod p) : Bool := decide (paddedPACConcept G x ≠ paddedPACConcept S x)
  let ind (x : Fin n × ZMod p) : ℝ := if err x then 1 else 0
  have hp_eq : (∑ x, P.prob x * ind x) = paddedPACError P S G := by
    unfold paddedPACError
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : paddedPACConcept S x = paddedPACConcept G x
    · simp [ind, err, h]
    · have h' : paddedPACConcept G x ≠ paddedPACConcept S x := Ne.symm h
      simp [ind, err, h, h']
  have hvar := empirical_variance_le P err m
  dsimp only at hvar
  change (∑ w : Fin m → Fin n × ZMod p, P.probOf w * ((∑ r : Fin m, ind (w r)) - (m : ℝ) * (∑ x, P.prob x * ind x)) ^ 2) ≤ (m : ℝ) * (∑ x, P.prob x * ind x) at hvar
  rw [hp_eq] at hvar
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : 0 < paddedPACError P S G := by linarith
  have hmark : ((m : ℝ) * paddedPACError P S G / 2) ^ 2 *
      (∑ w : Fin m → Fin n × ZMod p,
        if ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ) ≤
            2 * ε * (m : ℝ)
        then P.probOf w else 0) ≤ (m : ℝ) * paddedPACError P S G := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun w _ => ?_).trans hvar
    have hcnt : ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ) =
        ∑ r : Fin m, ind (w r) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : paddedPACConcept G (w r) = paddedPACConcept S (w r) <;> simp [ind, err, h]
    rw [hcnt]
    split_ifs with hle
    · have hdiff : (m : ℝ) * paddedPACError P S G / 2 ≤
          (m : ℝ) * paddedPACError P S G - (∑ r : Fin m, ind (w r)) := by
        nlinarith
      have hsq : ((m : ℝ) * paddedPACError P S G / 2) ^ 2 ≤
          ((∑ r : Fin m, ind (w r)) - (m : ℝ) * paddedPACError P S G) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdiff 2
        linarith [show ((m : ℝ) * paddedPACError P S G - (∑ r : Fin m, ind (w r))) ^ 2 =
          ((∑ r : Fin m, ind (w r)) - (m : ℝ) * paddedPACError P S G) ^ 2 by ring]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg fun _ _ => P.nonneg _)
    · rw [mul_zero]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => P.nonneg _) (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ w : Fin m → Fin n × ZMod p,
      if ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ) ≤
          2 * ε * (m : ℝ)
      then P.probOf w else 0 := by
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun _ _ => P.nonneg _
    · rfl
  rw [le_div_iff₀ (by positivity)]
  have hmul : (m : ℝ) * paddedPACError P S G *
      ((∑ w : Fin m → Fin n × ZMod p,
          if ((univ.filter fun r : Fin m => paddedPACConcept G (w r) ≠ paddedPACConcept S (w r)).card : ℝ) ≤
              2 * ε * (m : ℝ)
          then P.probOf w else 0) * ((m : ℝ) * ε)) ≤ (m : ℝ) * paddedPACError P S G * 1 := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 * paddedPACError P S G) hsum_nn]
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- Two-run proper PAC confidence amplification: turns any proper `(ε, δ)`-PAC quantum learner
on `t` samples into a proper `(4 ε, δ² + 1 / 16)`-PAC quantum learner on `t + t + m` samples
where `m = ⌈32 / ε⌉`. -/
private theorem boostProperPAC_two {n p t D k : ℕ} [NeZero p]
    (q : Fin D ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) D)
    {ε δ : ℝ} (hε : 0 < ε) (hPAC : IsPaddedProperPAC q M ε δ) :
    let m : ℕ := Nat.ceil (32 / ε)
    ∃ (D' : ℕ) (q' : Fin D' ≃ PACBasis n p (t + t + m))
      (M' : FinitePOVM (↥(couponSetChoices n k)) D'),
      IsPaddedProperPAC q' M' (4 * ε) (δ ^ 2 + 1 / 16) := by
  classical
  intro m
  have hm_pos : 0 < m := by
    have h1 : (0 : ℝ) < 32 / ε := by positivity
    exact Nat.ceil_pos.mpr h1
  have hm_ge : 32 / ε ≤ (m : ℝ) := Nat.le_ceil _
  let O := ↥(couponSetChoices n k)
  let Dm := Fintype.card (PACBasis n p m)
  let qm : Fin Dm ≃ PACBasis n p m := (Fintype.equivFin _).symm
  let D' := (D * D) * Dm
  let qPair : Fin (D * D) ≃ PACBasis n p (t + t) :=
    finProdFinEquiv.symm.trans ((q.prodCongr q).trans (splitFinFun t t).symm)
  let q' : Fin D' ≃ PACBasis n p (t + t + m) :=
    finProdFinEquiv.symm.trans ((qPair.prodCongr qm).trans (splitFinFun (t + t) m).symm)
  let M_pair : FinitePOVM (O × O) (D * D) := tensorPOVM M M
  let M_all : FinitePOVM ((O × O) × Fin Dm) D' := tensorPOVM M_pair (compBasisPOVM Dm)
  let empCount (G : O) (a : PACBasis n p m) : ℕ :=
    (univ.filter fun r : Fin m => paddedPACConcept G.val (a r).1 ≠ (a r).2).card
  let selectBest (o : (O × O) × Fin Dm) : O :=
    if empCount o.1.1 (qm o.2) ≤ empCount o.1.2 (qm o.2) then o.1.1 else o.1.2
  let M' : FinitePOVM O D' := relabelCouponPOVM selectBest M_all
  refine ⟨D', q', M', ?_⟩
  intro S P
  let v1 : Fin D → ℂ := paddedPACCopies (t := t) S.val P ∘ q
  let vPair : Fin (D * D) → ℂ := paddedPACCopies (t := t + t) S.val P ∘ qPair
  let v3 : Fin Dm → ℂ := paddedPACCopies (t := m) S.val P ∘ qm
  let vAll : Fin D' → ℂ := paddedPACCopies (t := t + t + m) S.val P ∘ q'
  have hvPair (i : Fin (D * D)) :
      vPair i = v1 (finProdFinEquiv.symm i).1 * v1 (finProdFinEquiv.symm i).2 := by
    dsimp only [vPair, v1, Function.comp_apply]
    rw [paddedPACCopies_split (a := t) (b := t)]
    simp [qPair]
  have hvAll (i : Fin D') :
      vAll i = vPair (finProdFinEquiv.symm i).1 * v3 (finProdFinEquiv.symm i).2 := by
    dsimp only [vAll, vPair, v3, Function.comp_apply]
    rw [paddedPACCopies_split (a := t + t) (b := m)]
    simp only [q', Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd]
  have hρ1 : IsDensityOperator (outerProduct v1) := paddedPACCopies_density q S.val P
  have hρPair : IsDensityOperator (outerProduct vPair) := paddedPACCopies_density qPair S.val P
  have hρ3 : IsDensityOperator (outerProduct v3) := paddedPACCopies_density qm S.val P
  have hρAll : IsDensityOperator (outerProduct vAll) := paddedPACCopies_density q' S.val P
  let L1 := povmRecordLaw M (outerProduct v1) hρ1
  let LAll := povmRecordLaw M_all (outerProduct vAll) hρAll
  have hprobAll (G₁ G₂ : O) (idx : Fin Dm) :
      LAll.prob ((G₁, G₂), idx) = L1.prob G₁ * L1.prob G₂ * BornProb (paddedPACCopies S.val P) (qm idx) := by
    have h1 := tensorPOVM_prob_pure M_pair (compBasisPOVM Dm) vPair v3 vAll hvAll
      hρPair hρ3 hρAll (G₁, G₂) idx
    have h2 := tensorPOVM_prob_pure M M v1 v1 vPair hvPair hρ1 hρ1 hρPair G₁ G₂
    have h3 := compBasisPOVM_prob_pure v3 hρ3 idx
    change (povmRecordLaw M_all (outerProduct vAll) hρAll).prob ((G₁, G₂), idx) = _
    rw [h1, h2, h3]
    rfl
  -- Express failure probability `1 - paddedPACSuccess` as a sum over bad outcomes.
  let isBad4 (G : O) : Bool := decide (4 * ε < paddedPACError P S.val G.val)
  have hfail_eq :
      1 - paddedPACSuccess q' M' (4 * ε) S.val P =
        ∑ o : (O × O) × Fin Dm with isBad4 (selectBest o) = true, LAll.prob o := by
    have hcomp :
        (∑ G : O with paddedPACError P S.val G.val ≤ 4 * ε,
            (povmRecordLaw M' (outerProduct vAll) hρAll).prob G) +
        (∑ G : O with isBad4 G = true,
            (povmRecordLaw M' (outerProduct vAll) hρAll).prob G) = 1 := by
      have hnot : (univ.filter fun G : O => isBad4 G = true) =
          (univ.filter fun G : O => ¬ paddedPACError P S.val G.val ≤ 4 * ε) := by
        ext G; simp [isBad4]
      rw [hnot, Finset.sum_filter_add_sum_filter_not,
        (povmRecordLaw M' (outerProduct vAll) hρAll).sum_one]
    have htest := relabelCouponPOVM_test selectBest M_all (outerProduct vAll) hρAll isBad4
    unfold paddedPACSuccess
    change 1 - (∑ G with paddedPACError P S.val G.val ≤ 4 * ε,
      (povmRecordLaw M' (outerProduct vAll) hρAll).prob G) = _
    linarith
  -- Bound the failure sum by `δ² + 1 / 16`.
  have hfail_le :
      (∑ o : (O × O) × Fin Dm with isBad4 (selectBest o) = true, LAll.prob o) ≤
        δ ^ 2 + 1 / 16 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hrewrite :
        (∑ G₁ : O, ∑ G₂ : O, ∑ idx : Fin Dm,
            if isBad4 (selectBest ((G₁, G₂), idx)) = true then LAll.prob ((G₁, G₂), idx) else 0) =
        ∑ G₁ : O, ∑ G₂ : O,
            L1.prob G₁ * L1.prob G₂ *
              ∑ a : PACBasis n p m,
                if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
                then BornProb (paddedPACCopies S.val P) a else 0 := by
      refine Finset.sum_congr rfl fun G₁ _ => Finset.sum_congr rfl fun G₂ _ => ?_
      rw [Finset.mul_sum]
      rw [Fintype.sum_equiv qm _ (fun a =>
        L1.prob G₁ * L1.prob G₂ *
          if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
          then BornProb (paddedPACCopies S.val P) a else 0)]
      intro idx
      rw [hprobAll]
      simp only [isBad4, selectBest, decide_eq_true_eq]
      split_ifs <;> ring
    rw [hrewrite]
    -- Inner bound for each `(G₁, G₂)`.
    have hinner_one (G₁ G₂ : O) :
        (∑ a : PACBasis n p m,
            if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
            then BornProb (paddedPACCopies S.val P) a else 0) ≤ 1 := by
      calc
        _ ≤ ∑ a : PACBasis n p m, BornProb (paddedPACCopies S.val P) a := by
            refine Finset.sum_le_sum fun a _ => ?_
            split_ifs <;> first | exact le_rfl | exact sq_nonneg _
        _ = 1 := normalized_paddedPACCopies S.val P
    have hinner_good (G₁ G₂ : O)
        (hgood : paddedPACError P S.val G₁.val ≤ ε ∨ paddedPACError P S.val G₂.val ≤ ε) :
        (∑ a : PACBasis n p m,
            if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
            then BornProb (paddedPACCopies S.val P) a else 0) ≤ 1 / 16 := by
      have h2m : 2 / ((m : ℝ) * ε) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have : 32 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
        linarith
      rcases hgood with hg1 | hg2
      · by_cases hb2 : 4 * ε < paddedPACError P S.val G₂.val
        · have hsub :
              (∑ a : PACBasis n p m,
                  if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
                  then BornProb (paddedPACCopies S.val P) a else 0) ≤
                MeasureProb (paddedPACCopies (t := m) S.val P)
                  (univ.filter fun a => 2 * ε * (m : ℝ) ≤ (empCount G₁ a : ℝ)) +
                MeasureProb (paddedPACCopies (t := m) S.val P)
                  (univ.filter fun a => (empCount G₂ a : ℝ) ≤ 2 * ε * (m : ℝ)) := by
            unfold MeasureProb
            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun a _ => ?_
            have hbp : 0 ≤ BornProb (paddedPACCopies (t := m) S.val P) a := sq_nonneg _
            by_cases hsel : empCount G₁ a ≤ empCount G₂ a
            · have hnot : ¬ 4 * ε < paddedPACError P S.val G₁.val := by linarith
              simp only [hsel, ite_true, hnot, ite_false]
              split_ifs <;> linarith
            · have hgt : (empCount G₂ a : ℝ) < (empCount G₁ a : ℝ) := by
                exact_mod_cast (lt_of_not_ge hsel)
              simp only [hsel, ite_false, hb2, ite_true]
              by_cases h1 : 2 * ε * (m : ℝ) ≤ (empCount G₁ a : ℝ)
              · simp only [h1, ite_true]; split_ifs <;> linarith
              · have h2 : (empCount G₂ a : ℝ) ≤ 2 * ε * (m : ℝ) := by linarith
                simp only [h1, h2, ite_false, ite_true]; linarith
          have hc1 := chebyshev_good_empErr hm_pos P S.val G₁.val hε hg1
          have hc2 := chebyshev_bad_empErr hm_pos P S.val G₂.val hε hb2
          calc
            _ ≤ 1 / ((m : ℝ) * ε) + 1 / ((m : ℝ) * ε) := hsub.trans (add_le_add hc1 hc2)
            _ = 2 / ((m : ℝ) * ε) := by ring
            _ ≤ 1 / 16 := h2m
        · have hzero : ∀ a : PACBasis n p m,
              ¬ 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val := by
            intro a
            split_ifs
            · linarith
            · exact hb2
          have hsum0 : (∑ a : PACBasis n p m,
              if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
              then BornProb (paddedPACCopies S.val P) a else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => ite_eq_right (hzero a)
          rw [hsum0]
          norm_num
      · by_cases hb1 : 4 * ε < paddedPACError P S.val G₁.val
        · have hsub :
              (∑ a : PACBasis n p m,
                  if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
                  then BornProb (paddedPACCopies S.val P) a else 0) ≤
                MeasureProb (paddedPACCopies (t := m) S.val P)
                  (univ.filter fun a => 2 * ε * (m : ℝ) ≤ (empCount G₂ a : ℝ)) +
                MeasureProb (paddedPACCopies (t := m) S.val P)
                  (univ.filter fun a => (empCount G₁ a : ℝ) ≤ 2 * ε * (m : ℝ)) := by
            unfold MeasureProb
            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun a _ => ?_
            have hbp : 0 ≤ BornProb (paddedPACCopies (t := m) S.val P) a := sq_nonneg _
            by_cases hsel : empCount G₁ a ≤ empCount G₂ a
            · have hle : (empCount G₁ a : ℝ) ≤ (empCount G₂ a : ℝ) := by exact_mod_cast hsel
              simp only [hsel, ite_true, ite_eq_left hb1]
              by_cases h1 : 2 * ε * (m : ℝ) ≤ (empCount G₂ a : ℝ)
              · simp only [h1, ite_true]; split_ifs <;> linarith
              · have h2 : (empCount G₁ a : ℝ) ≤ 2 * ε * (m : ℝ) := by linarith
                simp only [h1, h2, ite_false, ite_true]; linarith
            · have hnot : ¬ 4 * ε < paddedPACError P S.val G₂.val := by linarith
              simp only [hsel, ite_false, ite_eq_right hnot]
              split_ifs <;> linarith
          have hc2 := chebyshev_good_empErr hm_pos P S.val G₂.val hε hg2
          have hc1 := chebyshev_bad_empErr hm_pos P S.val G₁.val hε hb1
          calc
            _ ≤ 1 / ((m : ℝ) * ε) + 1 / ((m : ℝ) * ε) := hsub.trans (add_le_add hc2 hc1)
            _ = 2 / ((m : ℝ) * ε) := by ring
            _ ≤ 1 / 16 := h2m
        · have hzero : ∀ a : PACBasis n p m,
              ¬ 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val := by
            intro a
            split_ifs
            · exact hb1
            · linarith
          have hsum0 : (∑ a : PACBasis n p m,
              if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
              then BornProb (paddedPACCopies S.val P) a else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => ite_eq_right (hzero a)
          rw [hsum0]
          norm_num
    -- Combine the "both bad" and "at least one good" branches.
    have hbad1_le : (∑ G : O, if ¬ paddedPACError P S.val G.val ≤ ε then L1.prob G else 0) ≤ δ := by
      have hsucc := hPAC S P
      unfold paddedPACSuccess at hsucc
      have htot := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset O))
        (p := fun G : O => paddedPACError P S.val G.val ≤ ε) (f := L1.prob)
      rw [L1.sum_one] at htot
      rw [← Finset.sum_filter]
      change 1 - δ ≤ ∑ G with paddedPACError P S.val G.val ≤ ε, L1.prob G at hsucc
      linarith
    calc
      (∑ G₁ : O, ∑ G₂ : O,
          L1.prob G₁ * L1.prob G₂ *
            ∑ a : PACBasis n p m,
              if 4 * ε < paddedPACError P S.val (if empCount G₁ a ≤ empCount G₂ a then G₁ else G₂).val
              then BornProb (paddedPACCopies S.val P) a else 0)
        ≤ ∑ G₁ : O, ∑ G₂ : O,
            ((if ¬ paddedPACError P S.val G₁.val ≤ ε ∧ ¬ paddedPACError P S.val G₂.val ≤ ε
              then L1.prob G₁ * L1.prob G₂ else 0) +
             L1.prob G₁ * L1.prob G₂ * (1 / 16)) := by
          refine Finset.sum_le_sum fun G₁ _ => Finset.sum_le_sum fun G₂ _ => ?_
          have hp12 : 0 ≤ L1.prob G₁ * L1.prob G₂ := mul_nonneg (L1.nonneg G₁) (L1.nonneg G₂)
          by_cases hboth : ¬ paddedPACError P S.val G₁.val ≤ ε ∧ ¬ paddedPACError P S.val G₂.val ≤ ε
          · rw [ite_eq_left hboth]
            have := mul_le_mul_of_nonneg_left (hinner_one G₁ G₂) hp12
            linarith
          · rw [ite_eq_right hboth, zero_add]
            have hgood : paddedPACError P S.val G₁.val ≤ ε ∨ paddedPACError P S.val G₂.val ≤ ε := by
              tauto
            exact mul_le_mul_of_nonneg_left (hinner_good G₁ G₂ hgood) hp12
      _ = (∑ G₁ : O, if ¬ paddedPACError P S.val G₁.val ≤ ε then L1.prob G₁ else 0) ^ 2 + 1 / 16 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun G₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun G₂ _ => ?_
            by_cases h1 : paddedPACError P S.val G₁.val ≤ ε <;>
            by_cases h2 : paddedPACError P S.val G₂.val ≤ ε <;> simp [h1, h2]
          · calc
              (∑ G₁ : O, ∑ G₂ : O, L1.prob G₁ * L1.prob G₂ * (1 / 16))
                = (∑ G₁ : O, L1.prob G₁) * (∑ G₂ : O, L1.prob G₂) * (1 / 16) := by
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun G₁ _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
              _ = 1 / 16 := by rw [L1.sum_one]; ring
      _ ≤ δ ^ 2 + 1 / 16 := by
          have hnn : 0 ≤ ∑ G : O, if ¬ paddedPACError P S.val G.val ≤ ε then L1.prob G else 0 :=
            Finset.sum_nonneg fun G _ => by split_ifs <;> first | exact L1.nonneg G | exact le_rfl
          have hsq := pow_le_pow_left₀ hnn hbad1_le 2
          linarith
  linarith

/-- **Full-range two-term proper quantum PAC lower bound (closes `c011` across `math`,
`asymptotic`, `resource`)**:
For EVERY `d ≥ 5`, EVERY `0 < ε ≤ 1 / 4`, and EVERY `0 < δ ≤ 1 / 4`, on the fixed padded
concept class `C_{k + d, k, p}` with `k = fullRangeCouponCount d ε` (VC-dimension `= d`,
independent of `δ`) and `p ≥ fullRangePaddingTarget d ε`, every proper `(ε, δ)`-PAC quantum
learner uses at least `((d log(1/ε) + log(1/δ)) / (5000000 ε))` quantum samples. -/
theorem paddedPAC_two_term_lower_bound_full {d p t D : ℕ} [NeZero p] (hd : 5 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    let k := fullRangeCouponCount d ε
    ∀ (q : Fin D ≃ PACBasis (k + d) p t), fullRangePaddingTarget d ε ≤ (p : ℝ) →
      ∀ (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D), IsPaddedProperPAC q M ε δ →
        ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) / (5000000 * ε) ≤ (t : ℝ) := by
  intro k q hp M hPAC
  have hdk : d + 1 ≤ k := le_max_left _ _
  have hright : Real.log (1 / δ) / (16 * ε) ≤ (t : ℝ) :=
    paddedPAC_confidence_lower_bound_full (by omega) (by omega) q M hε he hδ hδ4 hPAC
  have hleft : ((d : ℝ) * Real.log (1 / ε)) / (2500000 * ε) ≤ (t : ℝ) := by
    by_cases hsmall : ε ≤ Real.exp (-270)
    · -- Very small `ε ≤ exp(-270)`: boost to `(4 ε, 1/8)` and apply Corollary 4.3.
      have h4ε40 : 4 * ε ≤ 1 / 40 := by
        have h270 : Real.exp 270 ≥ 160 := by
          calc
            (160 : ℝ) ≤ 1 + 270 := by norm_num
            _ ≤ Real.exp 270 := by linarith [Real.add_one_le_exp (270 : ℝ)]
        have hinv : Real.exp (-270) ≤ 1 / 160 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h270
        linarith
      have hk_eq : k = corollary43CouponCount d (4 * ε) := by
        apply max_eq_right
        have hquot : ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) / (5 * (4 * ε)) := by
          rw [le_div_iff₀ (by positivity)]
          have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          push_cast
          nlinarith
        have hk' : ((d + 1 : ℕ) : ℝ) ≤ (corollary43CouponCount d (4 * ε) : ℝ) :=
          hquot.trans (Nat.le_ceil _)
        exact_mod_cast hk'
      obtain ⟨D', q', M', hboost⟩ := boostProperPAC_two q M hε hPAC
      have hδ' : δ ^ 2 + 1 / 16 ≤ 1 / 8 := by nlinarith
      have hcor : ((d : ℝ) / (5 * (4 * ε))) * Real.log (1 / (22 * (4 * ε))) ≤
          ((t + t + Nat.ceil (32 / ε) : ℕ) : ℝ) := by
        have happly : ∀ {k₁ : ℕ} (hk1 : k₁ = corollary43CouponCount d (4 * ε))
            (q₁ : Fin D' ≃ PACBasis (k₁ + d) p (t + t + Nat.ceil (32 / ε)))
            (M₁ : FinitePOVM (↥(couponSetChoices (k₁ + d) k₁)) D'),
            corollary43PaddingTarget k₁ (Nat.floor (4 * ε * (k₁ : ℝ))) ≤ (p : ℝ) →
            IsPaddedProperPAC q₁ M₁ (4 * ε) (δ ^ 2 + 1 / 16) →
            ((d : ℝ) / (5 * (4 * ε))) * Real.log (1 / (22 * (4 * ε))) ≤
              ((t + t + Nat.ceil (32 / ε) : ℕ) : ℝ) := by
          rintro k₁ rfl q₁ M₁ hp₁ hM₁
          exact paddedPAC_lower_bound_corollary43 hd (by positivity : 0 < 4 * ε) h4ε40 hδ'
            q₁ hp₁ M₁ hM₁
        exact happly hk_eq q' M' hp hboost
      have hlog_ge : 270 ≤ Real.log (1 / ε) := by
        have h1 : Real.exp 270 ≤ 1 / ε := by
          rw [le_div_iff₀ hε]
          have hmul := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos 270).le
          rw [← Real.exp_add] at hmul
          simpa using hmul
        calc
          (270 : ℝ) = Real.log (Real.exp 270) := (Real.log_exp 270).symm
          _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 270) h1
      have hlog88 : Real.log (1 / (22 * (4 * ε))) = Real.log (1 / ε) - Real.log 88 := by
        have harg : 1 / (22 * (4 * ε)) = (1 / ε) / 88 := by
          rw [div_div]; ring_nf
        rw [harg, Real.log_div (div_ne_zero one_ne_zero hε.ne') (by norm_num)]
      rw [hlog88] at hcor
      have h88 := log_88_le_five
      have hhalf : Real.log (1 / ε) / 2 ≤ Real.log (1 / ε) - Real.log 88 := by linarith
      have hm_le : (Nat.ceil (32 / ε) : ℝ) ≤ 33 / ε := by
        have h1 : (Nat.ceil (32 / ε) : ℝ) < 32 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ 1 / ε := by rw [one_le_div hε]; linarith
        have h3 : 32 / ε + 1 / ε = 33 / ε := by ring
        linarith
      have hsub : (Nat.ceil (32 / ε) : ℝ) ≤ ((d : ℝ) / (40 * ε)) * (Real.log (1 / ε) - Real.log 88) := by
        have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h265 : (265 : ℝ) ≤ Real.log (1 / ε) - Real.log 88 := by linarith
        have hprod1 : (1325 : ℝ) ≤ (d : ℝ) * (Real.log (1 / ε) - Real.log 88) := by nlinarith
        have hprod : (33 : ℝ) / ε ≤ ((d : ℝ) / (40 * ε)) * (Real.log (1 / ε) - Real.log 88) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hε (by positivity)]
          nlinarith
        exact hm_le.trans hprod
      have hcast : ((t + t + Nat.ceil (32 / ε) : ℕ) : ℝ) = 2 * (t : ℝ) + (Nat.ceil (32 / ε) : ℝ) := by
        push_cast; ring
      rw [hcast] at hcor
      have h2t : ((d : ℝ) / (40 * ε)) * (Real.log (1 / ε) - Real.log 88) ≤ 2 * (t : ℝ) := by
        have hscale : (d : ℝ) / (5 * (4 * ε)) = 2 * ((d : ℝ) / (40 * ε)) := by ring
        rw [hscale] at hcor
        linarith
      have h2t' : ((d : ℝ) / (80 * ε)) * Real.log (1 / ε) ≤ 2 * (t : ℝ) := by
        calc
          ((d : ℝ) / (80 * ε)) * Real.log (1 / ε)
            = ((d : ℝ) / (40 * ε)) * (Real.log (1 / ε) / 2) := by ring
          _ ≤ ((d : ℝ) / (40 * ε)) * (Real.log (1 / ε) - Real.log 88) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ ≤ 2 * (t : ℝ) := h2t
      have hlog_nn : 0 ≤ Real.log (1 / ε) := by linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2t'
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hlog_nn]
    · -- Moderate `exp(-270) < ε ≤ 1/4`: apply the `Ω(d / ε)` VC lower bound.
      push Not at hsmall
      have hvc := paddedPAC_vc_lower_bound hd hdk q M hε he hδ hδ4 hPAC
      have hlog_lt : Real.log (1 / ε) ≤ 270 := by
        have h1 : 1 / ε ≤ Real.exp 270 := by
          rw [div_le_iff₀ hε]
          have hmul := mul_le_mul_of_nonneg_left hsmall.le (Real.exp_pos 270).le
          rw [← Real.exp_add] at hmul
          simpa using hmul
        calc
          Real.log (1 / ε) ≤ Real.log (Real.exp 270) := Real.log_le_log (by positivity) h1
          _ = 270 := Real.log_exp 270
      calc
        ((d : ℝ) * Real.log (1 / ε)) / (2500000 * ε)
          ≤ ((d : ℝ) * 270) / (2500000 * ε) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_lt (Nat.cast_nonneg d)) (by positivity)
        _ ≤ (d : ℝ) / (9216 * ε) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            nlinarith
        _ ≤ (t : ℝ) := hvc
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hright' : Real.log (1 / δ) / (2500000 * ε) ≤ (t : ℝ) := by
    refine le_trans ?_ hright
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hleft hright'
  linarith

/-! ### Part E: Verbatim Theorem 1.3 and Asymptotic `Ω(log(1/ε))` Divergence -/

/-- **Theorem 1.3 (verbatim existential separation on the valid domain `d ≥ 5, 0 < ε ≤ 1/4, 0 < δ ≤ 1/4`)**:
For every `d ≥ 5` and `0 < ε ≤ 1 / 4`, there exists a finite padded concept class
`C_{k + d, k, p}` (depending ONLY on `d` and `ε`, independent of `δ`) of exact VC-dimension `d`
such that for EVERY `0 < δ ≤ 1 / 4`:
1. Every proper `(ε, δ)`-PAC quantum learner requires at least
   `((d log(1/ε) + log(1/δ)) / (5000000 ε))` quantum samples;
2. The computational-basis memorizing improper quantum learner succeeds with failure probability
   `≤ δ` using `improperPACSampleCount d ε δ = ⌈(d log 2 + log(1/δ)) / ε⌉` quantum samples. -/
theorem theorem13_proper_vs_improper_separation {d : ℕ} (hd : 5 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) :
    ∃ (k p : ℕ), 0 < p ∧
      ∀ [NeZero p],
        ((paddedPACClass (k + d) k p).vcDim = d ∧
         BooleanVCDimEq (paddedPACConceptSet (k + d) k p) d) ∧
        (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
          (∀ {t D : ℕ} (q : Fin D ≃ PACBasis (k + d) p t)
              (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D),
              IsPaddedProperPAC q M ε δ →
                ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) / (5000000 * ε) ≤ (t : ℝ)) ∧
          (∀ (S : ↥(couponSetChoices (k + d) k)) (P : FinDist (Fin (k + d) × ZMod p)),
              MeasureProb (paddedPACCopies (t := improperPACSampleCount d ε δ) S.val P)
                (univ.filter fun a : PACBasis (k + d) p (improperPACSampleCount d ε δ) =>
                  ε < ∑ x, if memorizingHypothesis Prod.fst a x ≠ paddedPACConcept S.val x
                    then P.prob x else 0) ≤ δ)) := by
  let k := fullRangeCouponCount d ε
  let l := Nat.floor (4 * ε * (k : ℝ))
  obtain ⟨p, hp_pos, hp_ge⟩ := exists_corollary43Padding k l
  refine ⟨k, p, hp_pos, ?_⟩
  intro _
  refine ⟨paddedPACClass_fullRange_vcDim d p ε, ?_⟩
  intro δ hδ hδ4
  refine ⟨?_, ?_⟩
  · intro t D q M hPAC
    exact paddedPAC_two_term_lower_bound_full hd hε he hδ hδ4 q hp_ge M hPAC
  · intro S P
    have hScard : S.valᶜ.card ≤ d := by
      rw [Finset.card_compl, Fintype.card_fin, mem_couponSetChoices.mp S.property]
      omega
    have hsize : (d : ℝ) * Real.log 2 - Real.log δ ≤ ε * (improperPACSampleCount d ε δ : ℝ) := by
      have hceil : ((d : ℝ) * Real.log 2 + Real.log (1 / δ)) / ε ≤
          (improperPACSampleCount d ε δ : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ hε).mp hceil
      rw [one_div, Real.log_inv] at hmul
      linarith
    exact improperQuantumPAC_failure_le S.val P hScard (by linarith) hδ hsize

/-- Explicit `Ω(log(1/ε))` proper-to-improper sample-complexity ratio lower bound for every
`d ≥ 5`, `0 < ε ≤ 1 / 4`, and `0 < δ ≤ 1 / 4`. -/
theorem theorem13_asymptotic_separation_ratio {d p t D : ℕ} [NeZero p] (hd : 5 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    let k := fullRangeCouponCount d ε
    ∀ (q : Fin D ≃ PACBasis (k + d) p t), fullRangePaddingTarget d ε ≤ (p : ℝ) →
      ∀ (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D), IsPaddedProperPAC q M ε δ →
        ((d : ℝ) / (5000000 * ((d : ℝ) * Real.log 2 + Real.log (1 / δ) + 1 / 4))) *
            Real.log (1 / ε) ≤
          (t : ℝ) / (improperPACSampleCount d ε δ : ℝ) := by
  intro k q hp M hPAC
  have hlb := paddedPAC_two_term_lower_bound_full hd hε he hδ hδ4 q hp M hPAC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let Cden : ℝ := (d : ℝ) * Real.log 2 + Real.log (1 / δ) + 1 / 4
  have hCden_pos : 0 < Cden := by dsimp only [Cden]; positivity
  have himp_pos : (0 : ℝ) < (improperPACSampleCount d ε δ : ℝ) := by
    have hnum : 0 < ((d : ℝ) * Real.log 2 + Real.log (1 / δ)) / ε := by positivity
    exact hnum.trans_le (Nat.le_ceil _)
  have himp_le : (improperPACSampleCount d ε δ : ℝ) ≤ Cden / ε := by
    have hlt : (improperPACSampleCount d ε δ : ℝ) <
        ((d : ℝ) * Real.log 2 + Real.log (1 / δ)) / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hrew : ((d : ℝ) * Real.log 2 + Real.log (1 / δ)) / ε + 1 =
        ((d : ℝ) * Real.log 2 + Real.log (1 / δ) + ε) / ε := by
      field_simp [hε.ne']
    rw [hrew] at hlt
    have hle' : ((d : ℝ) * Real.log 2 + Real.log (1 / δ) + ε) / ε ≤ Cden / ε :=
      div_le_div_of_nonneg_right (by dsimp only [Cden]; linarith) hε.le
    exact hlt.le.trans hle'
  have hlogε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hlb' : ((d : ℝ) * Real.log (1 / ε)) / (5000000 * ε) ≤ (t : ℝ) := by
    refine le_trans ?_ hlb
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ himp_pos]
  calc
    ((d : ℝ) * Real.log (1 / ε)) / (5000000 * Cden) * (improperPACSampleCount d ε δ : ℝ)
      ≤ ((d : ℝ) * Real.log (1 / ε)) / (5000000 * Cden) * (Cden / ε) :=
        mul_le_mul_of_nonneg_left himp_le (by positivity)
    _ = ((d : ℝ) * Real.log (1 / ε)) / (5000000 * ε) := by
        field_simp [hCden_pos.ne', hε.ne']
    _ ≤ (t : ℝ) := hlb'

/-- **Asymptotic divergence `t_proper / t_improper → ∞` as `ε → 0+`**:
For every `d ≥ 5` and fixed `0 < δ ≤ 1 / 4`, for any family of proper `(ε, δ)`-PAC quantum
learners on the padded concept class with sample complexity `t_prop ε`, the ratio
`t_prop ε / improperPACSampleCount d ε δ` diverges to `+∞` as `ε → 0+`. -/
theorem theorem13_asymptotic_separation_tendsto {d : ℕ} (hd : 5 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (t_prop : ℝ → ℕ)
    (hproper : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∃ (p : ℕ) (_ : NeZero p) (D : ℕ)
        (q : Fin D ≃ PACBasis (fullRangeCouponCount d ε + d) p (t_prop ε))
        (M : FinitePOVM (↥(couponSetChoices (fullRangeCouponCount d ε + d)
          (fullRangeCouponCount d ε))) D),
        fullRangePaddingTarget d ε ≤ (p : ℝ) ∧ IsPaddedProperPAC q M ε δ) :
    Filter.Tendsto (fun ε : ℝ => (t_prop ε : ℝ) / (improperPACSampleCount d ε δ : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let c : ℝ := (d : ℝ) / (5000000 * ((d : ℝ) * Real.log 2 + Real.log (1 / δ) + 1 / 4))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlog_tend : Filter.Tendsto (fun ε : ℝ => c * Real.log (1 / ε))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hinv : Filter.Tendsto (fun ε : ℝ => (1 : ℝ) / ε)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    exact Filter.Tendsto.const_mul_atTop hc_pos (Real.tendsto_log_atTop.comp hinv)
  refine Filter.tendsto_atTop_mono' _ ?_ hlog_tend
  have hmem : Set.Ioc (0 : ℝ) (1 / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with ε ⟨hε_pos, hε_le⟩
  obtain ⟨p, hp_nz, D, q, M, hp_ge, hM⟩ := hproper ε hε_pos hε_le
  exact theorem13_asymptotic_separation_ratio hd hε_pos hε_le hδ hδ4 q hp_ge M hM

/-! ### Part F: Active Errata Audit Witnesses (Theorem 1.3 `ε < 1` & Corollary 4.3 `ε` bound) -/

/-- Proper ERM decision rule on a labeled sample word: outputs any concept in
`couponSetChoices n k` consistent with all `t` measured examples. -/
private noncomputable def properERMPadded {n k p t : ℕ} (hkn : k ≤ n)
    (a : PACBasis n p t) : ↥(couponSetChoices n k) := by
  classical
  by_cases h : ∃ G : ↥(couponSetChoices n k), ∀ r : Fin t, paddedPACConcept G.val (a r).1 = (a r).2
  · exact h.choose
  · have hne : (couponSetChoices n k).Nonempty := by
      rw [← Finset.card_pos, couponSetChoices, Finset.card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_pos hkn
    exact ⟨hne.choose, hne.choose_spec⟩

private theorem properERMPadded_consistent {n k p t : ℕ} (hkn : k ≤ n)
    (S : ↥(couponSetChoices n k)) (w : Fin t → Fin n × ZMod p) (r : Fin t) :
    paddedPACConcept (properERMPadded hkn (fun i => (w i, paddedPACConcept S.val (w i)))).val (w r) =
      paddedPACConcept S.val (w r) := by
  classical
  have hex : ∃ G : ↥(couponSetChoices n k),
      ∀ i : Fin t, paddedPACConcept G.val (w i) = paddedPACConcept S.val (w i) :=
    ⟨S, fun _ => rfl⟩
  unfold properERMPadded
  rw [dite_eq_left hex]
  exact hex.choose_spec r

private theorem properERMPadded_failure_le {n k p t : ℕ} [NeZero p] (hkn : k ≤ n)
    {ε : ℝ} (hε1 : ε ≤ 1) :
    ∃ (D : ℕ) (q : Fin D ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) D),
      ∀ (S : ↥(couponSetChoices n k)) (P : FinDist (Fin n × ZMod p)),
        1 - ((couponSetChoices n k).card : ℝ) * (1 - ε) ^ t ≤
          paddedPACSuccess q M ε S.val P := by
  classical
  let D := Fintype.card (PACBasis n p t)
  let q : Fin D ≃ PACBasis n p t := (Fintype.equivFin _).symm
  let M : FinitePOVM (↥(couponSetChoices n k)) D :=
    relabelCouponPOVM (fun idx => properERMPadded hkn (q idx)) (compBasisPOVM D)
  refine ⟨D, q, M, ?_⟩
  intro S P
  let v : Fin D → ℂ := paddedPACCopies (t := t) S.val P ∘ q
  have hρ : IsDensityOperator (outerProduct v) := paddedPACCopies_density q S.val P
  let isBad (G : ↥(couponSetChoices n k)) : Bool := decide (ε < paddedPACError P S.val G.val)
  have hfail_eq :
      1 - paddedPACSuccess q M ε S.val P =
        MeasureProb (paddedPACCopies (t := t) S.val P)
          (univ.filter fun a : PACBasis n p t => ε < paddedPACError P S.val (properERMPadded hkn a).val) := by
    have hcomp :
        (∑ G with paddedPACError P S.val G.val ≤ ε, (povmRecordLaw M (outerProduct v) hρ).prob G) +
        (∑ G with isBad G = true, (povmRecordLaw M (outerProduct v) hρ).prob G) = 1 := by
      have hnot : (univ.filter fun G : ↥(couponSetChoices n k) => isBad G = true) =
          (univ.filter fun G : ↥(couponSetChoices n k) => ¬ paddedPACError P S.val G.val ≤ ε) := by
        ext G; simp [isBad]
      rw [hnot, Finset.sum_filter_add_sum_filter_not, (povmRecordLaw M (outerProduct v) hρ).sum_one]
    have htest := relabelCouponPOVM_test (fun idx => properERMPadded hkn (q idx))
      (compBasisPOVM D) (outerProduct v) hρ isBad
    have hprob :
        (∑ idx : Fin D with isBad (properERMPadded hkn (q idx)) = true,
            (povmRecordLaw (compBasisPOVM D) (outerProduct v) hρ).prob idx) =
          MeasureProb (paddedPACCopies (t := t) S.val P)
            (univ.filter fun a : PACBasis n p t =>
              ε < paddedPACError P S.val (properERMPadded hkn a).val) := by
      unfold MeasureProb
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv q _ _ fun idx => ?_
      rw [compBasisPOVM_prob_pure v hρ idx]
      simp [isBad, BornProb, v]
    unfold paddedPACSuccess
    change 1 - (∑ G with paddedPACError P S.val G.val ≤ ε,
      (povmRecordLaw M (outerProduct v) hρ).prob G) = _
    linarith
  rw [measureProb_paddedPAC_event] at hfail_eq
  have hfail_le :
      (∑ w : Fin t → Fin n × ZMod p,
          if ε < paddedPACError P S.val
            (properERMPadded hkn (fun i => (w i, paddedPACConcept S.val (w i)))).val
          then P.probOf w else 0) ≤
        ((couponSetChoices n k).card : ℝ) * (1 - ε) ^ t := by
    let agree (G : Finset (Fin n)) (w : Fin t → Fin n × ZMod p) : Prop :=
      ∀ r : Fin t, paddedPACConcept G (w r) = paddedPACConcept S.val (w r)
    calc
      _ ≤ ∑ w : Fin t → Fin n × ZMod p,
            ∑ G ∈ couponSetChoices n k,
              if ε < paddedPACError P S.val G ∧ agree G w then P.probOf w else 0 := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with hbad
          · let G₀ := properERMPadded hkn (fun i => (w i, paddedPACConcept S.val (w i)))
            have hbad' : ε < paddedPACError P S.val G₀.val := hbad
            have hag : agree G₀.val w := fun r => properERMPadded_consistent hkn S w r
            calc
              P.probOf w = if ε < paddedPACError P S.val G₀.val ∧ agree G₀.val w
                  then P.probOf w else 0 := by simp only [hbad', hag, and_self, ite_true]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun G => if ε < paddedPACError P S.val G ∧ agree G w then P.probOf w else 0)
                  (fun G _ => by
                    split_ifs
                    · exact Finset.prod_nonneg fun _ _ => P.nonneg _
                    · exact le_rfl) G₀.property
          · exact Finset.sum_nonneg fun G _ => by
              split_ifs
              · exact Finset.prod_nonneg fun _ _ => P.nonneg _
              · rfl
      _ = ∑ G ∈ couponSetChoices n k,
            ∑ w : Fin t → Fin n × ZMod p,
              if ε < paddedPACError P S.val G ∧ agree G w then P.probOf w else 0 := Finset.sum_comm
      _ ≤ ∑ _G ∈ couponSetChoices n k, (1 - ε) ^ t := by
          refine Finset.sum_le_sum fun G _ => ?_
          by_cases hbadG : ε < paddedPACError P S.val G
          · have hrew :
                (∑ w : Fin t → Fin n × ZMod p,
                    if ε < paddedPACError P S.val G ∧ agree G w then P.probOf w else 0) =
                  (1 - paddedPACError P S.val G) ^ t := by
              have hterm (w : Fin t → Fin n × ZMod p) :
                  (if ε < paddedPACError P S.val G ∧ agree G w then P.probOf w else 0) =
                    ∏ r : Fin t, if paddedPACConcept G (w r) = paddedPACConcept S.val (w r)
                      then P.prob (w r) else 0 := by
                by_cases hag : agree G w
                · simp only [hbadG, hag, and_self, ite_true, FinDist.probOf]
                  exact Finset.prod_congr rfl fun r _ => by simp [hag r]
                · simp only [hbadG, hag, and_false, ite_false]
                  obtain ⟨r, hr⟩ := Classical.not_forall.mp hag
                  symm
                  exact Finset.prod_eq_zero (mem_univ r) (by simp [hr])
              simp_rw [hterm]
              rw [← Fintype.prod_sum (fun (_ : Fin t) (x : Fin n × ZMod p) =>
                if paddedPACConcept G x = paddedPACConcept S.val x then P.prob x else 0)]
              have hone :
                  (∑ x : Fin n × ZMod p,
                      if paddedPACConcept G x = paddedPACConcept S.val x then P.prob x else 0) =
                    1 - paddedPACError P S.val G := by
                rw [eq_sub_iff_add_eq, paddedPACError, ← Finset.sum_add_distrib, ← P.sum_one]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases h : paddedPACConcept S.val x = paddedPACConcept G x
                · simp [h]
                · have h' : paddedPACConcept G x ≠ paddedPACConcept S.val x := Ne.symm h
                  simp [h, h']
              simp [hone]
            rw [hrew]
            have herr_le1 : paddedPACError P S.val G ≤ 1 := by
              rw [← P.sum_one]
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs <;> simp [P.nonneg]
            exact pow_le_pow_left₀ (by linarith) (by linarith) t
          · simp only [hbadG, false_and, ite_false, Finset.sum_const_zero]
            exact pow_nonneg (by linarith) t
      _ = ((couponSetChoices n k).card : ℝ) * (1 - ε) ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Erratum witness for Theorem 1.3's printed `ε < 1` boundary (PDF p. 4)**:
No universal `Ω((d log(1/ε) + log(1/δ)) / ε)` lower bound can hold uniformly over all
`ε ∈ (0, 1)` on any finite padded concept class `C_{n, k, p}` (fixed independently of `δ`):
for every proposed constant `c > 0` and every `d ≥ 5`, taking `ε = 1 - exp(-3 / c) ∈ (0, 1)`,
for ANY `k ≤ n` and `[NeZero p]`, there exist `δ ∈ (0, 1 / 4]` and a concrete proper
`(ε, δ)`-PAC quantum learner `M` (computational-basis ERM) whose sample count `t` is strictly
smaller than `c * ((d log(1/ε) + log(1/δ)) / ε)`. -/
theorem erratum_theorem13_eps_near_one_proper_erm {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 5 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ {n k p : ℕ} [NeZero p], k ≤ n →
        ∃ (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧
          ∃ (t D : ℕ) (q : Fin D ≃ PACBasis n p t)
            (M : FinitePOVM (↥(couponSetChoices n k)) D),
            IsPaddedProperPAC q M ε δ ∧
            (t : ℝ) < c * ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) / ε := by
  let ε : ℝ := 1 - Real.exp (-(3 / c))
  have hexp_lt1 : Real.exp (-(3 / c)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hε_pos : 0 < ε := sub_pos.mpr hexp_lt1
  have hε_lt1 : ε < 1 := by dsimp only [ε]; linarith [Real.exp_pos (-(3 / c))]
  refine ⟨ε, hε_pos, hε_lt1, ?_⟩
  intro n k p _ hkn
  let Mcard : ℕ := (couponSetChoices n k).card
  have hMcard_pos : 0 < Mcard := by
    dsimp only [Mcard, couponSetChoices]
    rw [Finset.card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  have hMcard_ge1 : (1 : ℝ) ≤ (Mcard : ℝ) := by exact_mod_cast hMcard_pos
  have hlogM_nn : 0 ≤ Real.log (Mcard : ℝ) := Real.log_nonneg hMcard_ge1
  let B : ℝ := max 2 (Real.log (Mcard : ℝ) + 3 / c + 1)
  let δ : ℝ := Real.exp (-B)
  have hB_ge2 : 2 ≤ B := le_max_left _ _
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le4 : δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      nlinarith
    exact h2.trans (Real.exp_le_exp.mpr hB_ge2)
  have hlogδ_eq : Real.log (1 / δ) = B := by
    dsimp only [δ]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  let t : ℕ := Nat.ceil ((Real.log (Mcard : ℝ) + B) / (3 / c))
  obtain ⟨D, q, M, hERM⟩ := properERMPadded_failure_le (p := p) (t := t) hkn hε_lt1.le
  refine ⟨δ, hδ_pos, hδ_le4, t, D, q, M, ?_, ?_⟩
  · -- Proper `(ε, δ)`-PAC soundness via `Mcard * (1 - ε)^t ≤ δ`.
    intro S P
    have hbound : ((Mcard : ℝ) * (1 - ε) ^ t) ≤ δ := by
      have h1ε : 1 - ε = Real.exp (-(3 / c)) := by dsimp only [ε]; ring
      rw [h1ε, ← Real.exp_nat_mul]
      have hMpos : (0 : ℝ) < Mcard := by exact_mod_cast hMcard_pos
      rw [← Real.exp_log hMpos, ← Real.exp_add]
      dsimp only [δ]
      apply Real.exp_le_exp.mpr
      have ht_ge : (Real.log (Mcard : ℝ) + B) / (3 / c) ≤ (t : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ (by positivity : 0 < 3 / c)).mp ht_ge
      linarith
    exact (by linarith : 1 - δ ≤ 1 - (Mcard : ℝ) * (1 - ε) ^ t).trans (hERM S P)
  · -- Strictly beats `c * ((d log(1/ε) + log(1/δ)) / ε)`.
    have ht_lt : (t : ℝ) < (Real.log (Mcard : ℝ) + B) / (3 / c) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hB_ge : Real.log (Mcard : ℝ) + 3 / c + 1 ≤ B := le_max_right _ _
    have hrew : (Real.log (Mcard : ℝ) + B) / (3 / c) + 1 =
        (c / 3) * (Real.log (Mcard : ℝ) + B + 3 / c) := by
      field_simp [hc.ne']
    have hlt_cB : (t : ℝ) < c * B := by
      rw [hrew] at ht_lt
      have hsum : Real.log (Mcard : ℝ) + B + 3 / c < 3 * B := by linarith
      have hmul := mul_lt_mul_of_pos_left hsum (by positivity : 0 < c / 3)
      linarith
    have hlogε_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hnum_gt : c * B < c * ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) := by
      rw [hlogδ_eq]
      nlinarith [mul_pos hd_pos hlogε_pos]
    have hdiv_ge : c * ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) ≤
        c * ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) / ε := by
      rw [le_div_iff₀ hε_pos]
      have hpos_num : 0 ≤ c * ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) := by
        rw [hlogδ_eq]; positivity
      nlinarith
    linarith

private theorem paddedPACClass_vcDim_le_left {n k p : ℕ} [NeZero p] :
    (paddedPACClass n k p).vcDim ≤ k := by
  classical
  rw [Finset.vcDim, Finset.sup_le_iff]
  intro T hT
  have hshat := Finset.mem_shatterer.mp hT
  have hinj : Set.InjOn (Prod.fst : Fin n × ZMod p → Fin n)
      (T : Set (Fin n × ZMod p)) := by
    intro a ha b hb hab
    obtain ⟨U, hU, htrace⟩ := hshat.exists_inter_eq_singleton ha
    obtain ⟨S, _, rfl⟩ := mem_image.mp hU
    have haU : a ∈ paddedPositiveRegion S := (mem_inter.mp (by rw [htrace]; simp)).2
    have hbU : b ∈ paddedPositiveRegion S := (mem_paddedPositiveRegion S b).mpr (hab ▸
      (mem_paddedPositiveRegion S a).mp haU)
    have hb' : b ∈ T ∩ paddedPositiveRegion S := mem_inter.mpr ⟨hb, hbU⟩
    rw [htrace] at hb'
    exact (mem_singleton.mp hb').symm
  obtain ⟨U, hU, htrace⟩ := hshat (t := T) (subset_refl T)
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
  have hsub : T.image Prod.fst ⊆ S := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    have hx' : x ∈ T ∩ paddedPositiveRegion S := by rw [htrace]; exact hx
    exact (mem_paddedPositiveRegion S x).mp (mem_inter.mp hx').2
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, mem_couponSetChoices.mp hS] at hcard
  exact hcard

/-- **Boundary witnesses for Corollary 4.3's omitted upper bound on `ε` (PDF p. 17)**:
1. At `d = 5, ε = 1 / 10, δ = 1 / 8`, `k = d / (5 ε) = 10` and `l = ⌊ε k⌋ = 1` are exact
   integers satisfying `k + 5 l = k + d`, yet Theorem 1.4's lower bound `t₀` is strictly
   negative (`t₀ = -10 ln 2 < 0`).
2. At `d = 5, ε = 1 / 2`, `k = d / (5 ε) = 2 < d`, and the VC-dimension of
   `paddedPACClass (k + d) k p` is at most `2 < 5 = d`. -/
theorem erratum_corollary43_boundary_witnesses (p : ℕ) [NeZero p] :
    (corollary43CouponCount 5 (1 / 10 : ℝ) = 10 ∧
     Nat.floor ((1 / 10 : ℝ) * 10) = 1 ∧
     qpccLowerBound 10 1 (1 / 8 : ℝ) < 0) ∧
    (corollary43CouponCount 5 (1 / 2 : ℝ) = 2 ∧
     (paddedPACClass (2 + 5) 2 p).vcDim ≤ 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold corollary43CouponCount
    norm_num
  · norm_num
  · unfold qpccLowerBound
    have h1 : (((10 : ℕ) : ℝ) + 1) / (10 * ((1 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [h1, Real.log_one, mul_zero, zero_add]
    have hlog_neg : Real.log (1 - 4 * (1 / 8 : ℝ)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    norm_num at hlog_neg ⊢
    linarith
  · unfold corollary43CouponCount
    norm_num
  · exact paddedPACClass_vcDim_le_left (n := 2 + 5) (k := 2) (p := p)

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
