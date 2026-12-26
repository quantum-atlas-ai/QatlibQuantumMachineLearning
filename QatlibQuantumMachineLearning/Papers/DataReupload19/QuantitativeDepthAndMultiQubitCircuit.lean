module

public import QatlibQuantumMachineLearning.Papers.DataReupload19.SU2Geometry
public import QatlibQuantumMachineLearning.Papers.DataReupload19.BackpropShift
public import QatlibQuantumMachineLearning.Papers.DataReupload19.UniversalApprox
public import QatlibQuantumMachineLearning.Papers.DataReupload19.CoordinatewiseAndMultiQubit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Quantitative Universal Approximation Depth/Resource Scaling & General Q-Qubit Entangling Circuits

Closes the remaining asymptotic, resource, and multi-qubit circuit formalization obligations for
A. Pérez-Salinas, A. Cervera-Lierta, E. Gil-Fuster, and J. I. Latorre,
"Data re-uploading for a universal quantum classifier" (`arXiv:1907.02085v3`, Quantum 4, 226):

1. **Quantitative Universal Approximation & Asymptotic Resource Scaling (`c006`: `asymptotic`, `resource`, `circuit`, `math`)**:
   - Exact `O(1/r)` asymptotic convergence (`Asymptotics.IsBigO` & `Filter.Tendsto`) of `r`-step
     single-qubit Trotter data-reuploading circuits to arbitrary finite cosine polynomials;
   - Quantitative multivariate Fejér–Cesàro approximation on `[0, 1]^m` via even `2π`-periodic
     folding `foldUnit t = arccos(cos t) / π`, proving explicit uniform error `≤ 2 m L / √K` for
     every `L`-Lipschitz function on `[0, 1]^m`, exact term count `(2 K - 1)^m`, and
     dimension-independent Bessel `ℓ²`-energy bound `∑ c_k² ≤ M²`;
   - End-to-end quantitative single-qubit data-reuploading UAT (both affine-weighted real-valued
     readout `α F + β` and unweighted `[0, 1]`-valued fidelity readout `F`) with explicit
     non-asymptotic formulas for Fejér degree `K(ε, m, L)`, Trotter repetitions `r(ε, M)`,
     compiled strictly-coordinatewise gate count `G(ε, m) = r * (2 K - 1)^m * (3 m + 5)`,
     affine layer depth `5 * r * (2 K - 1)^m`, trainable parameter count, and exact
     parameter-shift gradient evaluation cost `2 * P`;
   - Rigorous `Asymptotics.IsBigO` scaling as `ε → 0⁺`: `K(ε) = O(ε⁻²)`, `r(ε) = O(ε⁻¹)`,
     and compiled gate/layer/parameter/gradient counts `= O(ε^{-(2m + 1)})`;
   - Rigorous Fourier-spectrum / trigonometric-degree lower bound: any `N`-layer single-qubit
     `su2Euler` re-uploading circuit with per-layer `ℓ¹` integer weight budget `≤ Ω` generates
     only half-integer harmonics up to `2 Ω N` in its fidelity readout, forcing an exact `L²`
     error `≥ 2 π A²` on `[0, 4π]` against `A cos(K x) + B` whenever `Ω N < K`, and thus
     requiring depth `N ≥ K / Ω` (in particular `N ≥ K` for unit-weight single-slot encoding).
2. **Arbitrary `Q`-Qubit `N`-Layer Alternating CZ + Local `SU(2)` Classifiers (`c008`: `circuit`, `resource`, `math`)**:
   - General `Q`-qubit tensor-product single-qubit layers `localReuploadLayer` (`⨂_q U(φ_q)`),
     general pairwise `CZ` gates, and alternating even/odd parallel `CZ` layers (`czEvenLayer`,
     `czOddLayerCyclic`, `czOddLayerOpen`) on `Fin Q → Fin 2` matching Figs. 4b & 5b;
   - Exact Hermiticity, involution (`M * M = 1`), and unitarity of all `CZ` layers and of the full
     `N`-layer `Q`-qubit classifier `multiQubitClassifier` omitting `CZ` on the final layer `N`;
   - Exact `Matrix.reindex` equivalence showing `multiQubitClassifier` reduces identically to
     `evalTwoQubitClassifier` / `czGate` at `Q = 2` and `cz4Even` / `cz4Odd` at `Q = 4`;
   - General `Q`-qubit reduced density matrix `reducedDensityQ`, Eq. (22) reduced-state fidelity
     `reducedFidelityQ`, exact product-state & non-entangling classifier decoupling, and global /
     reduced-state multi-qubit cost characterizations;
   - Exact analytical parameter-shift rule for arbitrary `Q`-qubit `N`-layer entangling classifiers
     (both global pure-state fidelity and Eq. (22) reduced-state fidelity on any qubit `q`), plus
     exact `Q`-qubit parameter counts (`Q(3+d)N` and Eq. (6) `d > 3` sublayer count), cyclic/open
     `CZ` counts, exact entangling depth `2N - 1`, and gradient evaluation counts `2 * P`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.DataReupload19

open scoped BigOperators Matrix ComplexConjugate

/-! ============================================================================
    PART 1: QUANTITATIVE UNIVERSAL APPROXIMATION, RESOURCE SCALING & LOWER BOUND
    ============================================================================ -/

/-! ## Section 1.1: `O(1/r)` Asymptotic Trotter Convergence (`asymptotic.c006`, `resource.c006`) -/

/-- Exact affine layer count `5 * r * terms.length` of `trotterReuploadCircuit terms r`. -/
def trotterAffineLayerCount {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) : ℕ :=
  5 * r * terms.length

/-- Exact compiled strictly coordinatewise gate count `r * terms.length * (3 * m + 5)`. -/
def trotterCoordGateCount {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) : ℕ :=
  r * terms.length * (3 * m + 5)

/-- Uniform `O(1/r)` Frobenius error envelope for `trotterReuploadCircuit terms r`. -/
noncomputable def trotterFrobErrorBound {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) : ℝ :=
  (2 * (terms.map fun t => t.1 ^ 2).sum) / (r : ℝ)

private lemma trotterReuploadCircuit_length {m : ℕ}
    (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) :
    (trotterReuploadCircuit terms r).length = trotterAffineLayerCount terms r := by
  have hstep : (trotterStepLayers terms r).length = 5 * terms.length := by
    induction terms with
    | nil => simp [trotterStepLayers]
    | cons hd tl ih =>
      simp only [trotterStepLayers, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have hp : (pairedCosLayers hd.2.1 hd.2.2 (hd.1 / (r : ℝ))).length = 5 := by
        simp [pairedCosLayers]
      rw [hp, ih]
      ring
  unfold trotterReuploadCircuit trotterAffineLayerCount
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hstep]
  ring

private lemma list_sum_sq_nonneg {α : Type*} (l : List α) (f : α → ℝ) :
    0 ≤ (l.map fun t => (f t) ^ 2).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg _) ih

private lemma pureFidelity_rotX_ket0_eq (θ : ℝ) :
    pureFidelity ((rotX θ).mulVec ket0) ket0 = Real.cos (θ / 2) ^ 2 := by
  unfold pureFidelity
  simp [-Complex.ofReal_cos, rotX, ket0, dotProduct, Fin.sum_univ_two]

private lemma abs_cos_sq_half_sub_le_half (a b : ℝ) :
    |Real.cos (a / 2) ^ 2 - Real.cos (b / 2) ^ 2| ≤ |a - b| / 2 := by
  have htrig : ∀ u : ℝ, Real.cos (u / 2) ^ 2 = (1 + Real.cos u) / 2 := by
    intro u
    have h1 := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at h1
    linarith
  rw [htrig a, htrig b]
  have hsub : (1 + Real.cos a) / 2 - (1 + Real.cos b) / 2 = (Real.cos a - Real.cos b) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlip : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  linarith

/-- **Theorem 1 (`O(1/r)` Asymptotic Convergence and Exact Compiled Layer/Gate Counts)**:
For any finite multivariate cosine polynomial `terms`:
1. The affine circuit `trotterReuploadCircuit terms r` has exact layer count `5 * r * terms.length`,
   and its strictly coordinatewise compilation `compileTrotterCircuit terms r` has exact gate count
   `r * terms.length * (3 * m + 5)`.
2. For every `r ≥ 1` and every `x : Fin m → ℝ`, the Frobenius error is bounded by
   `trotterFrobErrorBound terms r` and the `|0⟩`-fidelity error is bounded by
   `2 * trotterFrobErrorBound terms r`.
3. As `r → ∞`, both `trotterFrobErrorBound terms r` and `2 * trotterFrobErrorBound terms r` are
   `O(1 / r)` (`Asymptotics.IsBigO`) and converge to `0` (`Filter.Tendsto`). -/
theorem trotterReupload_asymptotic_O_inv_r {m : ℕ}
    (terms : List (ℝ × (Fin m → ℝ) × ℝ)) :
    (∀ r : ℕ,
      (trotterReuploadCircuit terms r).length = trotterAffineLayerCount terms r ∧
      (compileTrotterCircuit terms r).length = trotterCoordGateCount terms r) ∧
    (∀ {r : ℕ}, 0 < r → ∀ x : Fin m → ℝ,
      frobNorm (evalCoordCircuit (compileTrotterCircuit terms r) x -
        rotX (evalCosPoly terms x)) ≤ trotterFrobErrorBound terms r ∧
      |pureFidelity ((evalCoordCircuit (compileTrotterCircuit terms r) x).mulVec ket0) ket0 -
        Real.cos (evalCosPoly terms x / 2) ^ 2| ≤ 2 * trotterFrobErrorBound terms r) ∧
    (Asymptotics.IsBigO Filter.atTop
      (fun r : ℕ => trotterFrobErrorBound terms r) (fun r : ℕ => (1 : ℝ) / (r : ℝ)) ∧
     Filter.Tendsto (fun r : ℕ => 2 * trotterFrobErrorBound terms r) Filter.atTop (nhds 0)) := by
  have hS_nn : 0 ≤ (terms.map fun t => t.1 ^ 2).sum := list_sum_sq_nonneg terms Prod.fst
  have hC_nn : 0 ≤ 2 * (terms.map fun t => t.1 ^ 2).sum := by linarith
  refine ⟨fun r => ⟨trotterReuploadCircuit_length terms r,
      (coordinatewise_compilation_and_uat.2.1 terms r).1⟩, ?_, ?_, ?_⟩
  · intro r hr x
    have hcomp := (coordinatewise_compilation_and_uat.2.1 terms r).2 x
    rw [hcomp.2]
    have hfrob := frobNorm_trotterReuploadCircuit_sub_rotX terms hr x
    refine ⟨hfrob, ?_⟩
    rw [← pureFidelity_rotX_ket0_eq (evalCosPoly terms x)]
    have hlip := abs_pureFidelity_ket0_sub_le
      (evalAffineCircuit_mem_unitaryGroup (trotterReuploadCircuit terms r) x)
      (rotX_mem_unitaryGroup (evalCosPoly terms x))
    unfold trotterFrobErrorBound at hfrob ⊢
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (terms.map fun t => t.1 ^ 2).sum, Filter.Eventually.of_forall fun r => ?_⟩
    unfold trotterFrobErrorBound
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_nonneg hC_nn,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    have hmul : 2 * (terms.map fun t => t.1 ^ 2).sum / |(r : ℝ)| =
        2 * (terms.map fun t => t.1 ^ 2).sum * (1 / |(r : ℝ)|) := by ring
    rw [hmul]
  · have hinv : Filter.Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hscaled : Filter.Tendsto
        (fun r : ℕ => (4 * (terms.map fun t => t.1 ^ 2).sum) * ((1 : ℝ) / (r : ℝ)))
        Filter.atTop (nhds ((4 * (terms.map fun t => t.1 ^ 2).sum) * 0)) :=
      hinv.const_mul _
    simp only [mul_zero] at hscaled
    refine hscaled.congr fun r => ?_
    unfold trotterFrobErrorBound
    ring

/-! ## Section 1.2: Multivariate Fejér–Cesàro Approximation & Bessel Energy Bound -/

/-- Even `2π`-periodic folding map `t ↦ arccos(cos t) / π`, sending `ℝ → [0, 1]`, satisfying
`foldUnit (π x) = x` on `[0, 1]` and `(1/π)`-Lipschitz continuity on `ℝ`. -/
noncomputable def foldUnit (t : ℝ) : ℝ :=
  Real.arccos (Real.cos t) / Real.pi

private lemma foldUnit_mem_Icc (t : ℝ) : foldUnit t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold foldUnit
  exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩

private lemma foldUnit_pi_mul {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    foldUnit (Real.pi * x) = x := by
  unfold foldUnit
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hx.1) (by nlinarith [Real.pi_pos, hx.2])]
  exact mul_div_cancel_left₀ x Real.pi_ne_zero

private lemma foldUnit_periodic : Function.Periodic foldUnit (2 * Real.pi) := by
  intro t
  unfold foldUnit
  rw [Real.cos_add_two_pi]

private lemma foldUnit_neg (t : ℝ) : foldUnit (-t) = foldUnit t := by
  unfold foldUnit
  rw [Real.cos_neg]

private lemma foldUnit_continuous : Continuous foldUnit :=
  (Real.continuous_arccos.comp Real.continuous_cos).div_const _

private lemma arccos_cos_eq_abs {t : ℝ} (hlo : -Real.pi ≤ t) (hhi : t ≤ Real.pi) :
    Real.arccos (Real.cos t) = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, Real.arccos_cos ht hhi]
  · rw [abs_of_nonpos ht, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith)]

private lemma abs_arccos_cos_sub_le (a b : ℝ) :
    |Real.arccos (Real.cos a) - Real.arccos (Real.cos b)| ≤ |a - b| := by
  by_cases hbig : Real.pi ≤ |a - b|
  · have ha0 := Real.arccos_nonneg (Real.cos a)
    have ha1 := Real.arccos_le_pi (Real.cos a)
    have hb0 := Real.arccos_nonneg (Real.cos b)
    have hb1 := Real.arccos_le_pi (Real.cos b)
    rw [abs_le]
    constructor <;> linarith
  · push Not at hbig
    set k : ℤ := ⌊(b + Real.pi) / (2 * Real.pi)⌋
    set a' : ℝ := a - (k : ℝ) * (2 * Real.pi)
    set b' : ℝ := b - (k : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hfloor_le : (k : ℝ) ≤ (b + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hlt_floor : (b + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hb_lo : -Real.pi ≤ b' := by
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ b + Real.pi := (le_div_iff₀ h2pi).mp hfloor_le
      linarith
    have hb_hi : b' < Real.pi := by
      have h2 : b + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt_floor
      linarith
    have hca : Real.cos a = Real.cos a' := by
      have : a = a' + (k : ℝ) * (2 * Real.pi) := by simp [a']
      rw [this, Real.cos_add_int_mul_two_pi]
    have hcb : Real.cos b = Real.cos b' := by
      have : b = b' + (k : ℝ) * (2 * Real.pi) := by simp [b']
      rw [this, Real.cos_add_int_mul_two_pi]
    have hdiff : a' - b' = a - b := by simp [a', b']
    rw [hca, hcb, ← hdiff]
    rw [arccos_cos_eq_abs hb_lo hb_hi.le]
    by_cases ha_hi : a' ≤ Real.pi
    · by_cases ha_lo : -Real.pi ≤ a'
      · rw [arccos_cos_eq_abs ha_lo ha_hi]
        exact abs_abs_sub_abs_le_abs_sub a' b'
      · push Not at ha_lo
        have hba : a' - b' > -Real.pi := by linarith [(abs_lt.mp (hdiff ▸ hbig)).1]
        have ha2_lo : 0 ≤ a' + 2 * Real.pi := by linarith
        have ha2_hi : a' + 2 * Real.pi ≤ Real.pi := by linarith
        have hcos2 : Real.cos a' = Real.cos (a' + 2 * Real.pi) := (Real.cos_add_two_pi a').symm
        rw [hcos2, Real.arccos_cos ha2_lo ha2_hi]
        have hb_neg : b' ≤ 0 := by linarith
        rw [abs_of_nonpos hb_neg, abs_of_nonpos (by linarith : a' - b' ≤ 0)]
        rw [abs_le]
        constructor <;> linarith
    · push Not at ha_hi
      have hab : a' - b' < Real.pi := by linarith [(abs_lt.mp (hdiff ▸ hbig)).2]
      have ha2_lo : -Real.pi ≤ a' - 2 * Real.pi := by linarith
      have ha2_hi : a' - 2 * Real.pi ≤ 0 := by linarith
      have hcos2 : Real.cos a' = Real.cos (a' - 2 * Real.pi) := (Real.cos_sub_two_pi a').symm
      rw [hcos2, arccos_cos_eq_abs ha2_lo (le_trans ha2_hi Real.pi_pos.le), abs_of_nonpos ha2_hi]
      have hb_pos : 0 ≤ b' := by linarith
      rw [abs_of_nonneg hb_pos, abs_of_nonneg (by linarith : 0 ≤ a' - b')]
      rw [abs_le]
      constructor <;> linarith

private lemma foldUnit_lipschitz (a b : ℝ) :
    |foldUnit a - foldUnit b| ≤ |a - b| / Real.pi := by
  unfold foldUnit
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (abs_arccos_cos_sub_le a b) Real.pi_pos.le

/-- Even `2π`-periodic extension of `f : UnitCube m → ℝ` to `ℝ^m`. -/
noncomputable def evenPeriodicExt {m : ℕ} (f : UnitCube m → ℝ) (t : Fin m → ℝ) : ℝ :=
  f (fun i => ⟨foldUnit (t i),
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
     (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩⟩)

private lemma evenPeriodicExt_continuous {m : ℕ} {f : UnitCube m → ℝ} (hf : Continuous f) :
    Continuous (evenPeriodicExt f) := by
  unfold evenPeriodicExt
  refine hf.comp (continuous_pi fun i => ?_)
  exact Continuous.subtype_mk (foldUnit_continuous.comp (continuous_apply i)) _

private lemma evenPeriodicExt_on_cube {m : ℕ} (f : UnitCube m → ℝ) (x : UnitCube m) :
    evenPeriodicExt f (fun i => Real.pi * (x i : ℝ)) = f x := by
  unfold evenPeriodicExt
  congr 1
  ext i
  exact foldUnit_pi_mul (x i).2

private lemma evenPeriodicExt_neg {m : ℕ} (f : UnitCube m → ℝ) (t : Fin m → ℝ) :
    evenPeriodicExt f (-t) = evenPeriodicExt f t := by
  unfold evenPeriodicExt
  congr 1
  ext i
  simp [foldUnit_neg]

private lemma evenPeriodicExt_periodic_coord {m : ℕ} (f : UnitCube m → ℝ)
    (t : Fin m → ℝ) (i : Fin m) :
    evenPeriodicExt f (Function.update t i (t i + 2 * Real.pi)) = evenPeriodicExt f t := by
  unfold evenPeriodicExt
  congr 1
  ext j
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    exact foldUnit_periodic (t j)
  · simp [Function.update_of_ne h]

/-- Iterated normalized average `(1/(2π)^m) ∫_{[-π, π]^m} f(t) dt` over `ℝ^m` (for `ℝ`- or
`ℂ`-valued functions, via induction on `m`). -/
noncomputable def iterAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (m : ℕ) → ((Fin m → ℝ) → E) → E
  | 0, f => f Fin.elim0
  | m + 1, f =>
      ((1 / (2 * Real.pi) : ℝ)) •
        ∫ t in (-Real.pi)..Real.pi, iterAvg m (fun y => f (Fin.cons t y))

private lemma continuous_finCons (m : ℕ) :
    Continuous (fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)) := by
  refine continuous_pi fun i => Fin.cases ?_ ?_ i
  · simpa using continuous_fst
  · intro j
    convert (continuous_apply j).comp continuous_snd using 1
    funext a; simp

private lemma continuous_finCons_fixed (m : ℕ) (t : ℝ) :
    Continuous (fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) :=
  (continuous_finCons m).comp (continuous_const.prodMk continuous_id)

private lemma iterAvg_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : Type*} [TopologicalSpace X] :
    ∀ (m : ℕ) (F : X → (Fin m → ℝ) → E),
      Continuous (Function.uncurry F) →
      Continuous (fun x : X => iterAvg m (F x))
  | 0, F, hF => by
      have h : (fun x : X => iterAvg 0 (F x)) = fun x => Function.uncurry F (x, Fin.elim0) := rfl
      rw [h]
      exact hF.comp (continuous_id.prodMk continuous_const)
  | m + 1, F, hF => by
      unfold iterAvg
      apply Continuous.const_smul
      have hsub : Continuous (Function.uncurry fun (p : X × ℝ) (y : Fin m → ℝ) =>
          F p.1 (Fin.cons p.2 y : Fin (m + 1) → ℝ)) := by
        have hcons : Continuous (fun q : (X × ℝ) × (Fin m → ℝ) =>
            (q.1.1, (Fin.cons q.1.2 q.2 : Fin (m + 1) → ℝ))) :=
          (continuous_fst.comp continuous_fst).prodMk
            ((continuous_finCons m).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        exact hF.comp hcons
      have hinner : Continuous (fun p : X × ℝ => iterAvg m (fun y => F p.1 (Fin.cons p.2 y))) :=
        iterAvg_continuous m (fun (p : X × ℝ) (y : Fin m → ℝ) => F p.1 (Fin.cons p.2 y)) hsub
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner _ _

private lemma iterAvg_inner_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {f : (Fin (m + 1) → ℝ) → E} (hf : Continuous f) :
    Continuous (fun t : ℝ => iterAvg m (fun y => f (Fin.cons t y))) :=
  iterAvg_continuous m (fun (t : ℝ) (y : Fin m → ℝ) => f (Fin.cons t y))
    (hf.comp (continuous_finCons m))

private lemma iterAvg_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : ℕ) (c : E) :
    iterAvg m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterAvg, ih]
    rw [intervalIntegral.integral_const, smul_smul]
    have hcoeff : (1 / (2 * Real.pi)) * (Real.pi - -Real.pi) = 1 := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [hcoeff, one_smul]

private lemma iterAvg_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∀ (m : ℕ) {f g : (Fin m → ℝ) → E}, Continuous f → Continuous g →
      iterAvg m (fun y => f y + g y) = iterAvg m f + iterAvg m g
  | 0, _, _, _, _ => rfl
  | m + 1, f, g, hf, hg => by
      simp only [iterAvg]
      have h1 : ∀ t : ℝ, iterAvg m (fun y => f (Fin.cons t y) + g (Fin.cons t y)) =
          iterAvg m (fun y => f (Fin.cons t y)) + iterAvg m (fun y => g (Fin.cons t y)) :=
        fun t => iterAvg_add m (hf.comp (continuous_finCons_fixed m t))
          (hg.comp (continuous_finCons_fixed m t))
      simp_rw [h1]
      rw [intervalIntegral.integral_add
        ((iterAvg_inner_continuous hf).intervalIntegrable _ _)
        ((iterAvg_inner_continuous hg).intervalIntegrable _ _), smul_add]

private lemma iterAvg_const_mul_real (m : ℕ) (a : ℝ) (f : (Fin m → ℝ) → ℝ) :
    iterAvg m (fun y => a * f y) = a * iterAvg m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterAvg, ih, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring

private lemma iterAvg_const_mul_complex (m : ℕ) (a : ℂ) (f : (Fin m → ℝ) → ℂ) :
    iterAvg m (fun y => a * f y) = a * iterAvg m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterAvg, ih, intervalIntegral.integral_const_mul, Complex.real_smul]
    ring

private lemma iterAvg_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (s : Finset ι) (m : ℕ) (F : ι → (Fin m → ℝ) → E)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    iterAvg m (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, iterAvg m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [iterAvg_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : Continuous (fun y => ∑ i ∈ s, F i y) :=
      continuous_finsetSum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [iterAvg_add m hFa hFs, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private lemma iterAvg_re (m : ℕ) {f : (Fin m → ℝ) → ℂ} (hf : Continuous f) :
    (iterAvg m f).re = iterAvg m (fun y => (f y).re) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterAvg, Complex.smul_re, smul_eq_mul]
    congr 1
    have hint : IntervalIntegrable (fun t => iterAvg m (fun y => f (Fin.cons t y)))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (iterAvg_inner_continuous hf).intervalIntegrable _ _
    have hre : (∫ t in (-Real.pi)..Real.pi, iterAvg m (fun y => f (Fin.cons t y))).re =
        ∫ t in (-Real.pi)..Real.pi, (iterAvg m (fun y => f (Fin.cons t y))).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact ih (hf.comp (continuous_finCons_fixed m t))

private lemma iterAvg_ofReal (m : ℕ) {h : (Fin m → ℝ) → ℝ} (hh : Continuous h) :
    iterAvg m (fun y => (h y : ℂ)) = ((iterAvg m h : ℝ) : ℂ) := by
  have hc : Continuous (fun y : Fin m → ℝ => (h y : ℂ)) := Complex.continuous_ofReal.comp hh
  apply Complex.ext
  · rw [iterAvg_re m hc]; simp
  · have him : ∀ (n : ℕ) (h' : (Fin n → ℝ) → ℝ), (iterAvg n (fun y => (h' y : ℂ))).im = 0 := by
      intro n
      induction n with
      | zero => intro h'; simp [iterAvg]
      | succ n ihn =>
        intro h'
        simp only [iterAvg, Complex.smul_im]
        have h0 : (∫ t in (-Real.pi)..Real.pi, iterAvg n (fun y => (h' (Fin.cons t y) : ℂ))).im = 0 := by
          have hfun_eq : (fun t => iterAvg n (fun y => (h' (Fin.cons t y) : ℂ))) =
              fun t => ((iterAvg n (fun y => (h' (Fin.cons t y) : ℂ))).re : ℂ) := by
            funext t; apply Complex.ext <;> simp [ihn]
          rw [hfun_eq, intervalIntegral.integral_ofReal, Complex.ofReal_im]
        rw [h0, smul_zero]
    rw [him m h, Complex.ofReal_im]

private lemma iterAvg_mono_on_cube :
    ∀ (m : ℕ) {f g : (Fin m → ℝ) → ℝ}, Continuous f → Continuous g →
      (∀ y : Fin m → ℝ, (∀ i, y i ∈ Set.Icc (-Real.pi) Real.pi) → f y ≤ g y) →
      iterAvg m f ≤ iterAvg m g
  | 0, f, g, _, _, hfg => hfg Fin.elim0 (fun i => Fin.elim0 i)
  | m + 1, f, g, hf, hg, hfg => by
      simp only [iterAvg, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((iterAvg_inner_continuous hf).intervalIntegrable _ _)
        ((iterAvg_inner_continuous hg).intervalIntegrable _ _) fun t ht => ?_
      exact iterAvg_mono_on_cube m (hf.comp (continuous_finCons_fixed m t))
        (hg.comp (continuous_finCons_fixed m t)) fun y hy =>
        hfg (Fin.cons t y) (fun i => Fin.cases ht hy i)

private lemma abs_iterAvg_le (m : ℕ) {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) :
    |iterAvg m f| ≤ iterAvg m (fun y => |f y|) := by
  have h1 : iterAvg m f ≤ iterAvg m (fun y => |f y|) :=
    iterAvg_mono_on_cube m hf hf.abs (fun y _ => le_abs_self _)
  have h2 : -iterAvg m f ≤ iterAvg m (fun y => |f y|) := by
    have hneg : -iterAvg m f = iterAvg m (fun y => (-1 : ℝ) * f y) := by
      rw [iterAvg_const_mul_real]; ring
    rw [hneg]
    exact iterAvg_mono_on_cube m (continuous_const.mul hf) hf.abs
      (fun y _ => by simpa using neg_le_abs (f y))
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma iterAvg_prod_real :
    ∀ (m : ℕ) (h : Fin m → ℝ → ℝ),
      iterAvg m (fun y => ∏ i : Fin m, h i (y i)) =
        ∏ i : Fin m, (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, h i t
  | 0, _ => by simp [iterAvg]
  | m + 1, h => by
      simp only [iterAvg, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
      simp_rw [iterAvg_const_mul_real]
      rw [intervalIntegral.integral_mul_const, iterAvg_prod_real m (fun j => h j.succ)]
      ring

private lemma iterAvg_prod_complex :
    ∀ (m : ℕ) (h : Fin m → ℝ → ℂ),
      iterAvg m (fun y => ∏ i : Fin m, h i (y i)) =
        ∏ i : Fin m, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-Real.pi)..Real.pi, h i t
  | 0, _ => by simp [iterAvg]
  | m + 1, h => by
      simp only [iterAvg, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Complex.real_smul]
      simp_rw [iterAvg_const_mul_complex]
      rw [intervalIntegral.integral_mul_const, iterAvg_prod_complex m (fun j => h j.succ)]
      ring

private lemma iterAvg_neg_eq :
    ∀ (m : ℕ) (f : (Fin m → ℝ) → ℝ),
      iterAvg m (fun y => f (-y)) = iterAvg m f
  | 0, f => by
      simp only [iterAvg]
      congr 1; ext i; exact Fin.elim0 i
  | m + 1, f => by
      simp only [iterAvg, smul_eq_mul]
      congr 1
      have hinner : ∀ t : ℝ,
          iterAvg m (fun y => f (-(Fin.cons t y))) =
            iterAvg m (fun y => f (Fin.cons (-t) y)) := by
        intro t
        have hcons : ∀ y : Fin m → ℝ, -(Fin.cons t y : Fin (m + 1) → ℝ) = Fin.cons (-t) (-y) := by
          intro y; ext i; refine Fin.cases ?_ ?_ i <;> simp
        simp_rw [hcons]
        exact iterAvg_neg_eq m (fun y => f (Fin.cons (-t) y))
      simp_rw [hinner]
      simpa using intervalIntegral.integral_comp_neg
        (a := -Real.pi) (b := Real.pi) (fun t => iterAvg m (fun y => f (Fin.cons t y)))

private lemma iterAvg_sub_left_of_periodic :
    ∀ (m : ℕ) {f : (Fin m → ℝ) → ℝ},
      (∀ (y : Fin m → ℝ) (i : Fin m), f (Function.update y i (y i + 2 * Real.pi)) = f y) →
      ∀ (x : Fin m → ℝ),
        iterAvg m (fun u => f (x - u)) = iterAvg m f
  | 0, f, _, x => by
      simp only [iterAvg]
      congr 1; ext i; exact Fin.elim0 i
  | m + 1, f, hper, x => by
      simp only [iterAvg, smul_eq_mul]
      congr 1
      have hinner : ∀ t : ℝ,
          iterAvg m (fun u => f (x - Fin.cons t u)) =
            iterAvg m (fun y => f (Fin.cons (x 0 - t) y)) := by
        intro t
        have hcons : ∀ u : Fin m → ℝ,
            x - (Fin.cons t u : Fin (m + 1) → ℝ) = Fin.cons (x 0 - t) ((fun j => x j.succ) - u) := by
          intro u; ext i; refine Fin.cases ?_ ?_ i <;> simp
        simp_rw [hcons]
        refine iterAvg_sub_left_of_periodic m (f := fun y => f (Fin.cons (x 0 - t) y)) ?_ (fun j => x j.succ)
        intro y j
        have hupd : (Fin.cons (x 0 - t) (Function.update y j (y j + 2 * Real.pi)) : Fin (m + 1) → ℝ) =
            Function.update (Fin.cons (x 0 - t) y : Fin (m + 1) → ℝ) j.succ
              ((Fin.cons (x 0 - t) y : Fin (m + 1) → ℝ) j.succ + 2 * Real.pi) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro k
            by_cases hk : k = j
            · subst hk; simp
            · have hne : k.succ ≠ j.succ := fun h => hk (Fin.succ_inj.mp h)
              simp [Function.update_of_ne hk, Function.update_of_ne hne]
        rw [hupd, hper]
      simp_rw [hinner]
      let g : ℝ → ℝ := fun s => iterAvg m (fun y => f (Fin.cons s y))
      have hg_per : Function.Periodic g (2 * Real.pi) := by
        intro s
        simp only [g]
        congr 1; ext y
        have hupd : (Fin.cons (s + 2 * Real.pi) y : Fin (m + 1) → ℝ) =
            Function.update (Fin.cons s y : Fin (m + 1) → ℝ) 0
              ((Fin.cons s y : Fin (m + 1) → ℝ) 0 + 2 * Real.pi) := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [hupd, hper]
      have hsub : (∫ t in (-Real.pi)..Real.pi, g (x 0 - t)) =
          ∫ s in (x 0 - Real.pi)..(x 0 + Real.pi), g s := by
        have h := intervalIntegral.integral_comp_sub_left g (x 0) (a := -Real.pi) (b := Real.pi)
        rw [sub_neg_eq_add] at h
        exact h
      rw [hsub]
      have hper_eq := hg_per.intervalIntegral_add_eq (x 0 - Real.pi) (-Real.pi)
      have h1 : x 0 - Real.pi + 2 * Real.pi = x 0 + Real.pi := by ring
      have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [h1, h2] at hper_eq
      exact hper_eq

/-- 1D Fejér kernel `F_K(t) = (1/K) ‖∑_{j=0}^{K-1} e^{i j t}‖²` (`K ≥ 1`). -/
noncomputable def fejerKernel (K : ℕ) (t : ℝ) : ℝ :=
  if K = 0 then 0
  else (‖∑ j ∈ Finset.range K, Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ))‖ ^ 2) / (K : ℝ)

/-- Signed integer frequency `j - (K - 1)` indexed by `j : Fin (2 * K - 1)`. -/
def fejerFreq (K : ℕ) (j : Fin (2 * K - 1)) : ℤ :=
  (j : ℤ) - ((K - 1 : ℕ) : ℤ)

/-- Triangular Fejér–Cesàro weight `1 - |k| / K` for `k = fejerFreq K j`. -/
noncomputable def fejerWeight (K : ℕ) (j : Fin (2 * K - 1)) : ℝ :=
  1 - (Int.natAbs (fejerFreq K j) : ℝ) / (K : ℝ)

private lemma fejerKernel_nonneg (K : ℕ) (t : ℝ) : 0 ≤ fejerKernel K t := by
  unfold fejerKernel
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma fejerKernel_continuous (K : ℕ) : Continuous (fejerKernel K) := by
  unfold fejerKernel
  split_ifs
  · exact continuous_const
  · refine (Continuous.pow ?_ 2).div_const _
    refine Continuous.norm (continuous_finsetSum _ fun j _ => ?_)
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)

private lemma fejerKernel_periodic (K : ℕ) : Function.Periodic (fejerKernel K) (2 * Real.pi) := by
  intro t
  unfold fejerKernel
  split_ifs
  · rfl
  · congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : Complex.I * (((j : ℝ) * (t + 2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (((j : ℝ) * t : ℝ) : ℂ) + (j : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma fejerKernel_sum_identity (K : ℕ) (hK : 0 < K) (t : ℝ) :
    ((fejerKernel K t : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(K - 1 : ℤ)) (K - 1 : ℤ),
        (((1 - (k.natAbs : ℝ) / (K : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) := by
  have hcore : ∀ n : ℕ, 0 < n →
      ((‖∑ j ∈ Finset.range n, Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          (((n : ℝ) - (k.natAbs : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp
      | succ m' =>
        set S : ℂ := ∑ j ∈ Finset.range (m' + 1), Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ))
        set z : ℂ := Complex.exp (Complex.I * ((t : ℝ) : ℂ))
        have hz_pow : ∀ j : ℕ, Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ)) = z ^ j := by
          intro j
          rw [← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        have hz_zpow : ∀ k : ℤ, Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) = z ^ k := by
          intro k
          rw [← Complex.exp_int_mul]
          congr 1; push_cast; ring
        have hz_conj : starRingEnd ℂ z = z⁻¹ := by
          simp only [z, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
            ← Complex.exp_neg]
          congr 1; ring
        have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
        have hstep_sum :
            ∑ j ∈ Finset.range (m' + 2), Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ)) =
              S + z ^ (m' + 1) := by
          rw [Finset.sum_range_succ, hz_pow]
        rw [hstep_sum]
        have hnorm_sq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
          intro w; rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        rw [hnorm_sq (S + z ^ (m' + 1)), map_add, map_pow, hz_conj]
        have hS_norm : S * starRingEnd ℂ S = ((‖S‖ ^ 2 : ℝ) : ℂ) := (hnorm_sq S).symm
        have hzz : z ^ (m' + 1) * (z⁻¹) ^ (m' + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow]
        have hexpand :
            (S + z ^ (m' + 1)) * (starRingEnd ℂ S + (z⁻¹) ^ (m' + 1)) =
              ((‖S‖ ^ 2 : ℝ) : ℂ) +
              (S * (z⁻¹) ^ (m' + 1) + 1 + z ^ (m' + 1) * starRingEnd ℂ S) := by
          rw [← hS_norm]; linear_combination hzz
        rw [hexpand, ih (Nat.succ_pos m')]
        have hS_zpow : S = ∑ j ∈ Finset.range (m' + 1), z ^ j :=
          Finset.sum_congr rfl fun j _ => hz_pow j
        have hpos_sum : z ^ (m' + 1) * starRingEnd ℂ S =
            ∑ k ∈ Finset.Icc (1 : ℤ) (m' + 1 : ℤ), z ^ k := by
          rw [hS_zpow, map_sum, Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => ((m' + 1 : ℕ) : ℤ) - (j : ℤ)) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Icc]; omega
          · intro j₁ _ j₂ _ h; omega
          · intro k hk
            rw [Finset.mem_Icc] at hk
            refine ⟨(m' + 1 - k.toNat), Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [map_pow, hz_conj, inv_pow, ← zpow_natCast z (m' + 1), ← zpow_natCast z j,
              ← div_eq_mul_inv, ← zpow_sub₀ hz_ne]
        have hneg_sum : S * (z⁻¹) ^ (m' + 1) =
            ∑ k ∈ Finset.Icc (-(m' + 1 : ℤ)) (-1 : ℤ), z ^ k := by
          rw [hS_zpow, Finset.sum_mul]
          refine Finset.sum_bij (fun j _ => (j : ℤ) - ((m' + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Icc]; omega
          · intro j₁ _ j₂ _ h; omega
          · intro k hk
            rw [Finset.mem_Icc] at hk
            refine ⟨(k + (m' + 1 : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _
            rw [inv_pow, ← zpow_natCast z j, ← zpow_natCast z (m' + 1),
              ← div_eq_mul_inv, ← zpow_sub₀ hz_ne]
        have hfull_ring :
            S * (z⁻¹) ^ (m' + 1) + 1 + z ^ (m' + 1) * starRingEnd ℂ S =
              ∑ k ∈ Finset.Icc (-(m' + 1 : ℤ)) (m' + 1 : ℤ), z ^ k := by
          rw [hneg_sum, hpos_sum]
          have hsplit1 : Finset.Icc (-(m' + 1 : ℤ)) (m' + 1 : ℤ) =
              Finset.Icc (-(m' + 1 : ℤ)) (0 : ℤ) ∪ Finset.Icc (1 : ℤ) (m' + 1 : ℤ) := by
            ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj1 : Disjoint (Finset.Icc (-(m' + 1 : ℤ)) (0 : ℤ))
              (Finset.Icc (1 : ℤ) (m' + 1 : ℤ)) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            rw [Finset.mem_Icc] at h1 h2; omega
          have hsplit2 : Finset.Icc (-(m' + 1 : ℤ)) (0 : ℤ) =
              insert (0 : ℤ) (Finset.Icc (-(m' + 1 : ℤ)) (-1 : ℤ)) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnotmem : (0 : ℤ) ∉ Finset.Icc (-(m' + 1 : ℤ)) (-1 : ℤ) := by
            simp only [Finset.mem_Icc]; omega
          rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_insert hnotmem, zpow_zero]
          ring
        rw [hfull_ring]
        simp_rw [hz_zpow]
        have hsub_eq :
            ∑ k ∈ Finset.Icc (-(m' + 1 : ℤ)) (m' + 1 : ℤ),
              ((((m' + 2 : ℕ) : ℝ) - (k.natAbs : ℝ) : ℝ) : ℂ) * z ^ k =
            (∑ k ∈ Finset.Icc (-(m' : ℤ)) (m' : ℤ),
              ((((m' + 1 : ℕ) : ℝ) - (k.natAbs : ℝ) : ℝ) : ℂ) * z ^ k) +
            ∑ k ∈ Finset.Icc (-(m' + 1 : ℤ)) (m' + 1 : ℤ), z ^ k := by
          have hset : Finset.Icc (-(m' + 1 : ℤ)) (m' + 1 : ℤ) =
              insert (-(m' + 1 : ℤ)) (insert (m' + 1 : ℤ) (Finset.Icc (-(m' : ℤ)) (m' : ℤ))) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnm1 : (-(m' + 1 : ℤ)) ∉ insert (m' + 1 : ℤ) (Finset.Icc (-(m' : ℤ)) (m' : ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnm2 : (m' + 1 : ℤ) ∉ Finset.Icc (-(m' : ℤ)) (m' : ℤ) := by
            simp only [Finset.mem_Icc]; omega
          rw [hset, Finset.sum_insert hnm1, Finset.sum_insert hnm2,
            Finset.sum_insert hnm1, Finset.sum_insert hnm2]
          have hna_neg : (-(m' + 1 : ℤ)).natAbs = m' + 1 := by omega
          have hna_pos : (m' + 1 : ℤ).natAbs = m' + 1 := by omega
          rw [hna_neg, hna_pos]
          have hc1 : ((((m' + 2 : ℕ) : ℝ) - ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by push_cast; ring
          rw [hc1, one_mul, one_mul]
          have hmid :
              ∑ k ∈ Finset.Icc (-(m' : ℤ)) (m' : ℤ),
                ((((m' + 2 : ℕ) : ℝ) - (k.natAbs : ℝ) : ℝ) : ℂ) * z ^ k =
              (∑ k ∈ Finset.Icc (-(m' : ℤ)) (m' : ℤ),
                ((((m' + 1 : ℕ) : ℝ) - (k.natAbs : ℝ) : ℝ) : ℂ) * z ^ k) +
              ∑ k ∈ Finset.Icc (-(m' : ℤ)) (m' : ℤ), z ^ k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring
          rw [hmid]; ring
        have hlo1 : -(((m' + 1 : ℕ) : ℤ) - 1) = -(m' : ℤ) := by omega
        have hhi1 : (((m' + 1 : ℕ) : ℤ) - 1) = (m' : ℤ) := by omega
        have hlo2 : -(((m' + 2 : ℕ) : ℤ) - 1) = -(m' + 1 : ℤ) := by omega
        have hhi2 : (((m' + 2 : ℕ) : ℤ) - 1) = (m' + 1 : ℤ) := by omega
        rw [hlo1, hhi1, hlo2, hhi2]
        exact hsub_eq.symm
  have hKne : K ≠ 0 := hK.ne'
  have hKpos : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hKne
  unfold fejerKernel
  simp only [hKne, ↓reduceIte]
  rw [Complex.ofReal_div, Complex.ofReal_natCast, hcore K hK, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdiv : ((((K : ℝ) - (k.natAbs : ℝ) : ℝ) : ℂ) / (K : ℂ)) =
      (((1 - (k.natAbs : ℝ) / (K : ℝ) : ℝ) : ℂ)) := by
    push_cast
    field_simp [hKpos]
  rw [← hdiv]; ring

private lemma fejerKernel_fin_sum (K : ℕ) (hK : 0 < K) (t : ℝ) :
    ((fejerKernel K t : ℝ) : ℂ) =
      ∑ j : Fin (2 * K - 1),
        (fejerWeight K j : ℂ) * Complex.exp (Complex.I * (((fejerFreq K j : ℝ) * t : ℝ) : ℂ)) := by
  rw [fejerKernel_sum_identity K hK t]
  refine (Finset.sum_bij (fun (j : Fin (2 * K - 1)) _ => fejerFreq K j) ?_ ?_ ?_ ?_).symm
  · intro j _
    rw [Finset.mem_Icc]
    unfold fejerFreq
    omega
  · intro j₁ _ j₂ _ h
    unfold fejerFreq at h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨(k + ((K - 1 : ℕ) : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    unfold fejerFreq
    dsimp only
    omega
  · intro j _
    rfl

private lemma integral_exp_int_mul (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, ↓reduceIte]
    push_cast; ring
  · simp only [hk, ↓reduceIte]
    have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ))) =
        (fun t : ℝ => Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ))) := by
      funext t; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have hnum : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [hnum, sub_self, zero_div]

private lemma fejerKernel_avg_one (K : ℕ) (hK : 0 < K) :
    (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, fejerKernel K t = 1 := by
  have hC : ((1 / (2 * Real.pi) * ∫ t in (-Real.pi)..Real.pi, fejerKernel K t : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp_rw [fejerKernel_sum_identity K hK]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul]
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(K - 1 : ℤ)) (K - 1 : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, Complex.ofReal_one,
          one_mul, ↓reduceIte]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      · intro k _ hk0; simp [hk0]
      · intro h; exact absurd h0 h
    · intro k _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  exact Complex.ofReal_injective hC

private lemma fejerKernel_tail_bound {K : ℕ} (hK : 0 < K) {t : ℝ}
    (ht0 : t ≠ 0) (ht : |t| ≤ Real.pi) :
    fejerKernel K t ≤ Real.pi ^ 2 / ((K : ℝ) * t ^ 2) := by
  set z : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hz_pow : ∀ j : ℕ, Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ)) = z ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hgeom : (∑ j ∈ Finset.range K, z ^ j) * (z - 1) = z ^ K - 1 := geom_sum_mul z K
  have hnorm_rhs : ‖z ^ K - 1‖ ≤ 2 := by
    have hz1 : ‖z‖ = 1 := by
      simp [z, mul_comm Complex.I]
    calc
      ‖z ^ K - 1‖ ≤ ‖z ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ K + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz1, one_pow]; norm_num
  have hnorm_z_sub : ‖z - 1‖ = 2 * |Real.sin (t / 2)| := by
    have hfac : z - 1 = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (t / 2) : ℂ)) := by
      have h1 : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) = z := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) =
          2 * Complex.I * (Real.sin (t / 2) : ℂ) := by
        have hp : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) =
            (Real.cos (t / 2) : ℂ) + Complex.I * (Real.sin (t / 2) : ℂ) := by
          rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring
        have hm : Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) =
            (Real.cos (t / 2) : ℂ) - Complex.I * (Real.sin (t / 2) : ℂ) := by
          have : -Complex.I * ((t / 2 : ℝ) : ℂ) = ((-(t / 2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
          push_cast; ring
        rw [hp, hm]; ring
      have h3 : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [← h2, mul_sub, h1, h3]
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have he1 : ‖Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))‖ = 1 := by
      simpa [mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (t / 2)
    rw [he1, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hjordan : 2 / Real.pi * |t| ≤ ‖z - 1‖ := by
    rw [hnorm_z_sub]
    have habs_sin : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
      rcases le_total 0 t with ht0' | ht0'
      · rw [abs_of_nonneg ht0', abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_nonneg ht0']))]
      · have hneg : t / 2 ≤ 0 := by linarith
        have hlo : -Real.pi ≤ t / 2 := by linarith [(abs_le.mp ht).1]
        rw [abs_of_nonpos ht0', neg_div, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg hlo)]
    rw [habs_sin]
    have hmul := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith)
    linarith
  have hnorm_sum : ‖∑ j ∈ Finset.range K, z ^ j‖ ≤ Real.pi / |t| := by
    have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have hlb : 0 < 2 / Real.pi * |t| := by positivity
    have hprod : ‖∑ j ∈ Finset.range K, z ^ j‖ * (2 / Real.pi * |t|) ≤ 2 := by
      calc
        ‖∑ j ∈ Finset.range K, z ^ j‖ * (2 / Real.pi * |t|)
          ≤ ‖∑ j ∈ Finset.range K, z ^ j‖ * ‖z - 1‖ :=
            mul_le_mul_of_nonneg_left hjordan (norm_nonneg _)
        _ = ‖(∑ j ∈ Finset.range K, z ^ j) * (z - 1)‖ := (norm_mul _ _).symm
        _ = ‖z ^ K - 1‖ := by rw [hgeom]
        _ ≤ 2 := hnorm_rhs
    rw [le_div_iff₀ ht_pos]
    have hpi : 0 < Real.pi := Real.pi_pos
    have : ‖∑ j ∈ Finset.range K, z ^ j‖ * (2 * |t|) ≤ 2 * Real.pi := by
      have hmul' := mul_le_mul_of_nonneg_right hprod hpi.le
      have hl : ‖∑ j ∈ Finset.range K, z ^ j‖ * (2 / Real.pi * |t|) * Real.pi =
          ‖∑ j ∈ Finset.range K, z ^ j‖ * (2 * |t|) := by field_simp [hpi.ne']
      linarith
    linarith
  unfold fejerKernel
  simp only [hK.ne', ↓reduceIte]
  have hsum_eq : (∑ j ∈ Finset.range K, Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ))) =
      ∑ j ∈ Finset.range K, z ^ j := Finset.sum_congr rfl fun j _ => hz_pow j
  rw [hsum_eq]
  have hsq : ‖∑ j ∈ Finset.range K, z ^ j‖ ^ 2 ≤ (Real.pi / |t|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  rw [div_pow, sq_abs] at hsq
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  calc
    ‖∑ j ∈ Finset.range K, z ^ j‖ ^ 2 / (K : ℝ)
      ≤ (Real.pi ^ 2 / t ^ 2) / (K : ℝ) := div_le_div_of_nonneg_right hsq hKpos.le
    _ = Real.pi ^ 2 / ((K : ℝ) * t ^ 2) := by rw [div_div, mul_comm (t ^ 2)]

private lemma fejerKernel_first_moment_le {K : ℕ} (hK : 0 < K) :
    (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernel K t ≤
      2 * Real.pi / Real.sqrt (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  set δ : ℝ := Real.pi / Real.sqrt (K : ℝ)
  have hδ : 0 < δ := div_pos Real.pi_pos hsqK
  have hpt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      |t| * fejerKernel K t ≤ δ * fejerKernel K t + Real.pi ^ 2 / ((K : ℝ) * δ) := by
    intro t ht
    have habs : |t| ≤ Real.pi := abs_le.mpr ht
    by_cases hle : |t| ≤ δ
    · have h1 : |t| * fejerKernel K t ≤ δ * fejerKernel K t :=
        mul_le_mul_of_nonneg_right hle (fejerKernel_nonneg K t)
      have h2 : 0 ≤ Real.pi ^ 2 / ((K : ℝ) * δ) := by positivity
      linarith
    · push Not at hle
      have ht0 : t ≠ 0 := fun h0 => by rw [h0, abs_zero] at hle; linarith
      have htail := fejerKernel_tail_bound hK ht0 habs
      have h1 : |t| * fejerKernel K t ≤ Real.pi ^ 2 / ((K : ℝ) * |t|) := by
        calc
          |t| * fejerKernel K t ≤ |t| * (Real.pi ^ 2 / ((K : ℝ) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left htail (abs_nonneg t)
          _ = Real.pi ^ 2 / ((K : ℝ) * |t|) := by
            rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht0, hKpos.ne']
      have h2 : Real.pi ^ 2 / ((K : ℝ) * |t|) ≤ Real.pi ^ 2 / ((K : ℝ) * δ) := by
        refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hKpos hδ) ?_
        exact mul_le_mul_of_nonneg_left hle.le hKpos.le
      have h3 : 0 ≤ δ * fejerKernel K t := mul_nonneg hδ.le (fejerKernel_nonneg K t)
      linarith
  have hint_l : IntervalIntegrable (fun t => |t| * fejerKernel K t)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_abs.mul (fejerKernel_continuous K)).intervalIntegrable _ _
  have hint_r : IntervalIntegrable (fun t => δ * fejerKernel K t + Real.pi ^ 2 / ((K : ℝ) * δ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    ((continuous_const.mul (fejerKernel_continuous K)).add continuous_const).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_l hint_r hpt
  have hrhs : (1 / (2 * Real.pi)) *
      ∫ t in (-Real.pi)..Real.pi, (δ * fejerKernel K t + Real.pi ^ 2 / ((K : ℝ) * δ)) =
      δ + Real.pi ^ 2 / ((K : ℝ) * δ) := by
    have hint1 : IntervalIntegrable (fun t => δ * fejerKernel K t)
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (continuous_const.mul (fejerKernel_continuous K)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ => Real.pi ^ 2 / ((K : ℝ) * δ))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_add]
    have havg := fejerKernel_avg_one K hK
    have h1 : 1 / (2 * Real.pi) * (δ * ∫ t in (-Real.pi)..Real.pi, fejerKernel K t) = δ := by
      calc
        1 / (2 * Real.pi) * (δ * ∫ t in (-Real.pi)..Real.pi, fejerKernel K t)
          = δ * ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, fejerKernel K t) := by ring
        _ = δ := by rw [havg, mul_one]
    have h2 : 1 / (2 * Real.pi) * ((Real.pi - -Real.pi) * (Real.pi ^ 2 / ((K : ℝ) * δ))) =
        Real.pi ^ 2 / ((K : ℝ) * δ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    rw [h1, h2]
  have hδ_val : δ + Real.pi ^ 2 / ((K : ℝ) * δ) = 2 * Real.pi / Real.sqrt (K : ℝ) := by
    simp only [δ]
    have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKpos.le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hsqK.ne', hKpos.ne']
    nlinarith [hsq]
  calc
    (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernel K t
      ≤ (1 / (2 * Real.pi)) *
        ∫ t in (-Real.pi)..Real.pi, (δ * fejerKernel K t + Real.pi ^ 2 / ((K : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = δ + Real.pi ^ 2 / ((K : ℝ) * δ) := hrhs
    _ = 2 * Real.pi / Real.sqrt (K : ℝ) := hδ_val

/-- Explicit multivariate Fejér–Cesàro cosine polynomial approximating `f : UnitCube m → ℝ`
at Fejér degree `K` via its even `2π`-periodic extension `evenPeriodicExt f`. -/
noncomputable def fejerCosTermsOnCube (m K : ℕ) (f : UnitCube m → ℝ) :
    List (ℝ × (Fin m → ℝ) × ℝ) :=
  (Finset.univ : Finset (Fin m → Fin (2 * K - 1))).toList.map fun idx =>
    let coeff := (∏ i : Fin m, fejerWeight K (idx i)) *
      iterAvg m (fun y => evenPeriodicExt f y *
        Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))
    let freq : Fin m → ℝ := fun i => Real.pi * (fejerFreq K (idx i) : ℝ)
    (coeff, freq, 0)

private lemma fejerWeight_mem_Icc {K : ℕ} (hK : 0 < K) (j : Fin (2 * K - 1)) :
    0 ≤ fejerWeight K j ∧ fejerWeight K j ≤ 1 := by
  unfold fejerWeight fejerFreq
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hna : ((Int.natAbs ((j : ℤ) - ((K - 1 : ℕ) : ℤ)) : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (show Int.natAbs ((j : ℤ) - ((K - 1 : ℕ) : ℤ)) ≤ K by omega)
  exact ⟨sub_nonneg.mpr ((div_le_one hKpos).mpr hna),
    sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hKpos.le)⟩

private lemma bessel_ineq_even {m K : ℕ} {G : (Fin m → ℝ) → ℝ}
    (hG_cont : Continuous G) (hG_even : ∀ y, G (-y) = G y)
    {M : ℝ} (_hM : 0 ≤ M) (hG_bound : ∀ y, |G y| ≤ M) :
    ∑ idx : Fin m → Fin (2 * K - 1),
      (iterAvg m (fun y => G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))) ^ 2 ≤
      M ^ 2 := by
  let e : (Fin m → Fin (2 * K - 1)) → (Fin m → ℝ) → ℂ := fun idx y =>
    ∏ i : Fin m, Complex.exp (Complex.I * (((fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ))
  have he_eq : ∀ idx y,
      e idx y = Complex.exp (Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ)) := by
    intro idx y
    simp only [e, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  have he_cont : ∀ idx, Continuous (e idx) := by
    intro idx
    have he_fun : e idx = fun y => Complex.exp (Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ)) :=
      funext (he_eq idx)
    rw [he_fun]
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have horth : ∀ idx₁ idx₂ : Fin m → Fin (2 * K - 1),
      iterAvg m (fun y => e idx₁ y * starRingEnd ℂ (e idx₂ y)) =
        if idx₁ = idx₂ then (1 : ℂ) else 0 := by
    intro idx₁ idx₂
    have hprod : (fun y => e idx₁ y * starRingEnd ℂ (e idx₂ y)) =
        fun y => ∏ i : Fin m,
          Complex.exp (Complex.I * ((((fejerFreq K (idx₁ i) - fejerFreq K (idx₂ i) : ℤ) : ℝ) * y i : ℝ) : ℂ)) := by
      funext y
      simp only [e, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hprod, iterAvg_prod_complex m (fun i t =>
      Complex.exp (Complex.I * ((((fejerFreq K (idx₁ i) - fejerFreq K (idx₂ i) : ℤ) : ℝ) * t : ℝ) : ℂ)))]
    have hfactor : ∀ i : Fin m,
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * ((((fejerFreq K (idx₁ i) - fejerFreq K (idx₂ i) : ℤ) : ℝ) * t : ℝ) : ℂ)) =
        if idx₁ i = idx₂ i then (1 : ℂ) else 0 := by
      intro i
      rw [integral_exp_int_mul]
      have hiff : fejerFreq K (idx₁ i) - fejerFreq K (idx₂ i) = 0 ↔ idx₁ i = idx₂ i := by
        unfold fejerFreq
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; rw [h]; ring
      by_cases hi : idx₁ i = idx₂ i
      · rw [hi, sub_self]
        simp only [↓reduceIte]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      · have hne : fejerFreq K (idx₁ i) - fejerFreq K (idx₂ i) ≠ 0 := mt hiff.mp hi
        simp [hne, hi]
    simp_rw [hfactor]
    by_cases h : idx₁ = idx₂
    · subst h; simp
    · simp only [h, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i, idx₁ i ≠ idx₂ i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  let a : (Fin m → Fin (2 * K - 1)) → ℝ := fun idx =>
    iterAvg m (fun y => G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))
  have ha_complex : ∀ idx,
      iterAvg m (fun y => (G y : ℂ) * starRingEnd ℂ (e idx y)) = (a idx : ℂ) := by
    intro idx
    have hsplit : (fun y => (G y : ℂ) * starRingEnd ℂ (e idx y)) =
        fun y =>
          (((G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ)) +
          (-Complex.I) * (((G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ)) := by
      funext y
      rw [he_eq, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      set θ : ℝ := ∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i
      have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
        have h1 : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; push_cast; ring
    have hsin_zero :
        iterAvg m (fun y => G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) = 0 := by
      have hodd :
          iterAvg m (fun y => G (-y) * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * (-y) i)) =
            iterAvg m (fun y => G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) :=
        iterAvg_neg_eq m (fun y => G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))
      have hflip :
          (fun y => G (-y) * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * (-y) i)) =
          (fun y => (-1 : ℝ) * (G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))) := by
        funext y
        rw [hG_even y]
        have hsum_neg : (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * (-y) i) =
            -(∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) := by
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [hsum_neg, Real.sin_neg]; ring
      rw [hflip, iterAvg_const_mul_real] at hodd
      linarith
    have hc_cos_R : Continuous (fun y : Fin m → ℝ =>
        G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) :=
      hG_cont.mul (Real.continuous_cos.comp
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))
    have hc_sin_R : Continuous (fun y : Fin m → ℝ =>
        G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) :=
      hG_cont.mul (Real.continuous_sin.comp
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))
    have hcont_cos : Continuous (fun y : Fin m → ℝ =>
        (((G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp hc_cos_R
    have hcont_sin_scaled : Continuous (fun y : Fin m → ℝ =>
        (-Complex.I) * (((G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hc_sin_R)
    rw [hsplit, iterAvg_add m hcont_cos hcont_sin_scaled,
      iterAvg_const_mul_complex, iterAvg_ofReal m hc_cos_R, iterAvg_ofReal m hc_sin_R, hsin_zero]
    simp [a]
  -- Nonnegativity of `iterAvg m (fun y => ‖(G y : ℂ) - ∑ idx, a idx * e idx y‖^2)` gives Bessel's inequality
  let R : (Fin m → ℝ) → ℂ := fun y => (G y : ℂ) - ∑ idx : Fin m → Fin (2 * K - 1), (a idx : ℂ) * e idx y
  have hR_cont : Continuous R :=
    (Complex.continuous_ofReal.comp hG_cont).sub
      (continuous_finsetSum _ fun idx _ => continuous_const.mul (he_cont idx))
  have hnonneg : 0 ≤ iterAvg m (fun y => ‖R y‖ ^ 2) := by
    have hRnorm2 : Continuous (fun y => ‖R y‖ ^ 2) := hR_cont.norm.pow 2
    have h0 := iterAvg_mono_on_cube m continuous_const hRnorm2 (fun y _ => sq_nonneg ‖R y‖)
    rwa [iterAvg_const] at h0
  have hexpand_R : ∀ y : Fin m → ℝ,
      ((‖R y‖ ^ 2 : ℝ) : ℂ) =
        ((G y ^ 2 : ℝ) : ℂ) +
        (∑ idx, (-((a idx : ℂ))) * ((G y : ℂ) * starRingEnd ℂ (e idx y))) +
        (∑ idx, (-((a idx : ℂ))) * (starRingEnd ℂ ((G y : ℂ) * starRingEnd ℂ (e idx y)))) +
        (∑ idx₁, ∑ idx₂, ((a idx₁ * a idx₂ : ℝ) : ℂ) * (e idx₁ y * starRingEnd ℂ (e idx₂ y))) := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    set S : ℂ := ∑ idx : Fin m → Fin (2 * K - 1), (a idx : ℂ) * e idx y
    have hR : R y = (G y : ℂ) - S := rfl
    rw [hR, map_sub, Complex.conj_ofReal]
    have hGS : (G y : ℂ) * starRingEnd ℂ S =
        ∑ idx : Fin m → Fin (2 * K - 1), (a idx : ℂ) * ((G y : ℂ) * starRingEnd ℂ (e idx y)) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have hSG : S * (G y : ℂ) =
        ∑ idx : Fin m → Fin (2 * K - 1),
          (a idx : ℂ) * starRingEnd ℂ ((G y : ℂ) * starRingEnd ℂ (e idx y)) := by
      simp only [S, Finset.sum_mul, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have hSS : S * starRingEnd ℂ S =
        ∑ idx₁ : Fin m → Fin (2 * K - 1), ∑ idx₂ : Fin m → Fin (2 * K - 1),
          ((a idx₁ * a idx₂ : ℝ) : ℂ) * (e idx₁ y * starRingEnd ℂ (e idx₂ y)) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by push_cast; ring
    have hneg1 : (∑ idx : Fin m → Fin (2 * K - 1),
        (-((a idx : ℂ))) * ((G y : ℂ) * starRingEnd ℂ (e idx y))) = -((G y : ℂ) * starRingEnd ℂ S) := by
      rw [hGS, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have hneg2 : (∑ idx : Fin m → Fin (2 * K - 1),
        (-((a idx : ℂ))) * starRingEnd ℂ ((G y : ℂ) * starRingEnd ℂ (e idx y))) = -(S * (G y : ℂ)) := by
      rw [hSG, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have hsq : (G y : ℂ) * (G y : ℂ) = ((G y ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hneg1, hneg2, ← hSS, ← hsq]
    ring
  have havg_R :
      iterAvg m (fun y => ‖R y‖ ^ 2) =
        iterAvg m (fun y => G y ^ 2) - ∑ idx : Fin m → Fin (2 * K - 1), (a idx) ^ 2 := by
    have hC : iterAvg m (fun y => ((‖R y‖ ^ 2 : ℝ) : ℂ)) =
        ((iterAvg m (fun y => G y ^ 2) - ∑ idx : Fin m → Fin (2 * K - 1), (a idx) ^ 2 : ℝ) : ℂ) := by
      simp_rw [hexpand_R]
      have hc0 : Continuous (fun y : Fin m → ℝ => ((G y ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hG_cont.pow 2)
      have hc1 : Continuous (fun y : Fin m → ℝ =>
          ∑ idx : Fin m → Fin (2 * K - 1), (-((a idx : ℂ))) * ((G y : ℂ) * starRingEnd ℂ (e idx y))) :=
        continuous_finsetSum _ fun idx _ =>
          continuous_const.mul ((Complex.continuous_ofReal.comp hG_cont).mul
            (Complex.continuous_conj.comp (he_cont idx)))
      have hc2 : Continuous (fun y : Fin m → ℝ =>
          ∑ idx : Fin m → Fin (2 * K - 1),
            (-((a idx : ℂ))) * starRingEnd ℂ ((G y : ℂ) * starRingEnd ℂ (e idx y))) :=
        continuous_finsetSum _ fun idx _ =>
          continuous_const.mul (Complex.continuous_conj.comp
            ((Complex.continuous_ofReal.comp hG_cont).mul (Complex.continuous_conj.comp (he_cont idx))))
      have hc3 : Continuous (fun y : Fin m → ℝ =>
          ∑ idx₁ : Fin m → Fin (2 * K - 1), ∑ idx₂ : Fin m → Fin (2 * K - 1),
            ((a idx₁ * a idx₂ : ℝ) : ℂ) * (e idx₁ y * starRingEnd ℂ (e idx₂ y))) :=
        continuous_finsetSum _ fun idx₁ _ => continuous_finsetSum _ fun idx₂ _ =>
          continuous_const.mul ((he_cont idx₁).mul (Complex.continuous_conj.comp (he_cont idx₂)))
      have hc01 : Continuous (fun y : Fin m → ℝ =>
          ((G y ^ 2 : ℝ) : ℂ) +
          ∑ idx : Fin m → Fin (2 * K - 1), (-((a idx : ℂ))) * ((G y : ℂ) * starRingEnd ℂ (e idx y))) :=
        hc0.add hc1
      have hc012 : Continuous (fun y : Fin m → ℝ =>
          ((G y ^ 2 : ℝ) : ℂ) +
          (∑ idx : Fin m → Fin (2 * K - 1), (-((a idx : ℂ))) * ((G y : ℂ) * starRingEnd ℂ (e idx y))) +
          ∑ idx : Fin m → Fin (2 * K - 1),
            (-((a idx : ℂ))) * starRingEnd ℂ ((G y : ℂ) * starRingEnd ℂ (e idx y))) :=
        hc01.add hc2
      rw [iterAvg_add m hc012 hc3, iterAvg_add m hc01 hc2, iterAvg_add m hc0 hc1]
      have hterm1 : ∀ idx : Fin m → Fin (2 * K - 1),
          Continuous (fun y : Fin m → ℝ => (-((a idx : ℂ))) * ((G y : ℂ) * starRingEnd ℂ (e idx y))) :=
        fun idx => continuous_const.mul ((Complex.continuous_ofReal.comp hG_cont).mul
          (Complex.continuous_conj.comp (he_cont idx)))
      have hterm2 : ∀ idx : Fin m → Fin (2 * K - 1),
          Continuous (fun y : Fin m → ℝ =>
            (-((a idx : ℂ))) * starRingEnd ℂ ((G y : ℂ) * starRingEnd ℂ (e idx y))) :=
        fun idx => continuous_const.mul (Complex.continuous_conj.comp
          ((Complex.continuous_ofReal.comp hG_cont).mul (Complex.continuous_conj.comp (he_cont idx))))
      have hterm3 : ∀ idx₁ : Fin m → Fin (2 * K - 1),
          Continuous (fun y : Fin m → ℝ => ∑ idx₂ : Fin m → Fin (2 * K - 1),
            ((a idx₁ * a idx₂ : ℝ) : ℂ) * (e idx₁ y * starRingEnd ℂ (e idx₂ y))) :=
        fun idx₁ => continuous_finsetSum _ fun idx₂ _ =>
          continuous_const.mul ((he_cont idx₁).mul (Complex.continuous_conj.comp (he_cont idx₂)))
      rw [iterAvg_finset_sum _ m _ (fun idx _ => hterm1 idx),
        iterAvg_finset_sum _ m _ (fun idx _ => hterm2 idx),
        iterAvg_finset_sum _ m _ (fun idx₁ _ => hterm3 idx₁)]
      have hconj_avg : ∀ idx,
          iterAvg m (fun y => starRingEnd ℂ ((G y : ℂ) * starRingEnd ℂ (e idx y))) = (a idx : ℂ) := by
        intro idx
        have hstep : ∀ (n : ℕ) (h : (Fin n → ℝ) → ℂ), Continuous h →
            iterAvg n (fun y => starRingEnd ℂ (h y)) = starRingEnd ℂ (iterAvg n h) := by
          intro n
          induction n with
          | zero => intro h _; rfl
          | succ n ihn =>
            intro h hh
            simp only [iterAvg, Complex.real_smul, map_mul, Complex.conj_ofReal]
            congr 1
            have hint : IntervalIntegrable (fun t => iterAvg n (fun y => h (Fin.cons t y)))
                MeasureTheory.volume (-Real.pi) Real.pi :=
              (iterAvg_inner_continuous hh).intervalIntegrable _ _
            have hstar :
                starRingEnd ℂ (∫ t in (-Real.pi)..Real.pi, iterAvg n (fun y => h (Fin.cons t y))) =
                ∫ t in (-Real.pi)..Real.pi, starRingEnd ℂ (iterAvg n (fun y => h (Fin.cons t y))) :=
              (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
            rw [hstar]
            refine intervalIntegral.integral_congr fun t _ => ?_
            exact ihn (fun y => h (Fin.cons t y)) (hh.comp (continuous_finCons_fixed n t))
        have hGe : Continuous (fun y : Fin m → ℝ => (G y : ℂ) * starRingEnd ℂ (e idx y)) :=
          (Complex.continuous_ofReal.comp hG_cont).mul (Complex.continuous_conj.comp (he_cont idx))
        rw [hstep m _ hGe, ha_complex idx, Complex.conj_ofReal]
      have hofReal_Gsq :
          iterAvg m (fun y => ((G y ^ 2 : ℝ) : ℂ)) = ((iterAvg m (fun y => G y ^ 2) : ℝ) : ℂ) :=
        iterAvg_ofReal m (hG_cont.pow 2)
      have hsum3 :
          (∑ idx₁ : Fin m → Fin (2 * K - 1),
            iterAvg m (fun y => ∑ idx₂ : Fin m → Fin (2 * K - 1),
              ((a idx₁ * a idx₂ : ℝ) : ℂ) * (e idx₁ y * starRingEnd ℂ (e idx₂ y)))) =
          ∑ idx : Fin m → Fin (2 * K - 1), ((a idx ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun idx₁ _ => ?_
        have hterm32 : ∀ idx₂ : Fin m → Fin (2 * K - 1),
            Continuous (fun y : Fin m → ℝ =>
              ((a idx₁ * a idx₂ : ℝ) : ℂ) * (e idx₁ y * starRingEnd ℂ (e idx₂ y))) :=
          fun idx₂ => continuous_const.mul ((he_cont idx₁).mul (Complex.continuous_conj.comp (he_cont idx₂)))
        rw [iterAvg_finset_sum _ m _ (fun idx₂ _ => hterm32 idx₂)]
        simp_rw [iterAvg_const_mul_complex, horth]
        rw [Finset.sum_eq_single idx₁]
        · simp [sq]
        · intro idx₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ idx₁) h
      simp_rw [iterAvg_const_mul_complex, ha_complex, hconj_avg]
      rw [hofReal_Gsq, hsum3]
      push_cast
      have hcombine :
          (∑ x : Fin m → Fin (2 * K - 1), -((a x : ℂ)) * (a x : ℂ)) =
            -(∑ x : Fin m → Fin (2 * K - 1), (a x : ℂ) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hcombine]
      ring
    have hRsq : Continuous (fun y : Fin m → ℝ => ((‖R y‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hR_cont.norm.pow 2)
    have hre := congrArg Complex.re hC
    rw [iterAvg_re m hRsq] at hre
    simp only [Complex.ofReal_re] at hre
    exact hre
  have hGsq_le : iterAvg m (fun y => G y ^ 2) ≤ M ^ 2 := by
    have hG2 : Continuous (fun y : Fin m → ℝ => G y ^ 2) := hG_cont.pow 2
    have h1 := iterAvg_mono_on_cube m hG2 continuous_const
      (fun y _ => by
        rw [← sq_abs (G y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hG_bound y) 2)
    rwa [iterAvg_const] at h1
  linarith

private lemma evalCosPoly_fejerCosTermsOnCube {m K : ℕ} (hK : 0 < K)
    {f : UnitCube m → ℝ} (hf : Continuous f) (x : UnitCube m) :
    evalCosPoly (fejerCosTermsOnCube m K f) (fun i => (x i : ℝ)) =
      iterAvg m (fun u =>
        evenPeriodicExt f ((fun i => Real.pi * (x i : ℝ)) - u) *
        ∏ i : Fin m, fejerKernel K (u i)) := by
  let G : (Fin m → ℝ) → ℝ := evenPeriodicExt f
  let xπ : Fin m → ℝ := fun i => Real.pi * (x i : ℝ)
  have hG_cont : Continuous G := evenPeriodicExt_continuous hf
  have hG_even : ∀ y, G (-y) = G y := evenPeriodicExt_neg f
  -- First translate `xπ - u ↦ y` using periodicity of `G` and `fejerKernel`
  have hshift :
      iterAvg m (fun u => G (xπ - u) * ∏ i : Fin m, fejerKernel K (u i)) =
        iterAvg m (fun y => G y * ∏ i : Fin m, fejerKernel K (xπ i - y i)) := by
    have hper : ∀ (y : Fin m → ℝ) (i : Fin m),
        (fun w => G w * ∏ j : Fin m, fejerKernel K (xπ j - w j))
          (Function.update y i (y i + 2 * Real.pi)) =
        G y * ∏ j : Fin m, fejerKernel K (xπ j - y j) := by
      intro y i
      refine congrArg₂ (· * ·) (evenPeriodicExt_periodic_coord f y i) ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        have hsub : xπ j - (y j + 2 * Real.pi) = (xπ j - y j) - 2 * Real.pi := by ring
        rw [hsub]
        exact (fejerKernel_periodic K).sub_eq (xπ j - y j)
      · simp [Function.update_of_ne hji]
    have h := iterAvg_sub_left_of_periodic m (f := fun w => G w * ∏ j : Fin m, fejerKernel K (xπ j - w j)) hper xπ
    have heq : (fun u => G (xπ - u) * ∏ j : Fin m, fejerKernel K (xπ j - (xπ - u) j)) =
        fun u => G (xπ - u) * ∏ j : Fin m, fejerKernel K (u j) := by
      funext u; congr 1; refine Finset.prod_congr rfl fun j _ => by simp
    rw [heq] at h
    exact h
  rw [hshift]
  -- Expand `∏ i, fejerKernel K (xπ i - y i)` as a complex exponential sum
  have hexpand_prod : ∀ y : Fin m → ℝ,
      ((G y * ∏ i : Fin m, fejerKernel K (xπ i - y i) : ℝ) : ℂ) =
        ∑ idx : Fin m → Fin (2 * K - 1),
          ((∏ i : Fin m, fejerWeight K (idx i) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * xπ i : ℝ) : ℂ)) *
            ((G y : ℂ) * Complex.exp (-Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ))) := by
    intro y
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    simp_rw [fejerKernel_fin_sum K hK]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum, Complex.ofReal_sum,
      Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    have hexp_split :
        Complex.exp (∑ i : Fin m, Complex.I * (((fejerFreq K (idx i) : ℝ) * (xπ i - y i) : ℝ) : ℂ)) =
          Complex.exp (∑ i : Fin m, Complex.I * (((fejerFreq K (idx i) : ℝ) * xπ i : ℝ) : ℂ)) *
          Complex.exp (∑ i : Fin m, (-Complex.I) * (((fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Finset.sum_add_distrib]
      refine congrArg Complex.exp (Finset.sum_congr rfl fun i _ => ?_)
      push_cast; ring
    have hexp_eq1 :
        (∑ i : Fin m, Complex.I * ((fejerFreq K (idx i) : ℂ) * (xπ i : ℂ))) =
          ∑ i : Fin m, Complex.I * (((fejerFreq K (idx i) : ℝ) * xπ i : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ => by push_cast; ring
    have hexp_eq2 :
        (∑ i : Fin m, (-Complex.I) * ((fejerFreq K (idx i) : ℂ) * (y i : ℂ))) =
          ∑ i : Fin m, (-Complex.I) * (((fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hexp_split, ← hexp_eq1, ← hexp_eq2]
    ring
  -- Average over `y` and take real parts
  have havg_C :
      ((iterAvg m (fun y => G y * ∏ i : Fin m, fejerKernel K (xπ i - y i)) : ℝ) : ℂ) =
        ∑ idx : Fin m → Fin (2 * K - 1),
          ((∏ i : Fin m, fejerWeight K (idx i) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * xπ i : ℝ) : ℂ)) *
            ((iterAvg m (fun y => G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) : ℝ) : ℂ) := by
    have hc : Continuous (fun y : Fin m → ℝ => G y * ∏ i : Fin m, fejerKernel K (xπ i - y i)) :=
      hG_cont.mul (continuous_finsetProd _ fun i _ =>
        (fejerKernel_continuous K).comp (continuous_const.sub (continuous_apply i)))
    rw [← iterAvg_ofReal m hc]
    simp_rw [hexpand_prod]
    have hterm_cont : ∀ idx : Fin m → Fin (2 * K - 1),
        Continuous (fun y : Fin m → ℝ =>
          ((∏ i : Fin m, fejerWeight K (idx i) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * xπ i : ℝ) : ℂ)) *
            ((G y : ℂ) * Complex.exp (-Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ)))) :=
      fun idx => continuous_const.mul ((Complex.continuous_ofReal.comp hG_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))))))
    rw [iterAvg_finset_sum _ m _ (fun idx _ => hterm_cont idx)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [iterAvg_const_mul_complex]
    congr 1
    -- Compute `iterAvg m (fun y => (G y : ℂ) * exp(-I * θ y))` using evenness of `G`
    have hsplit : (fun y : Fin m → ℝ =>
        (G y : ℂ) * Complex.exp (-Complex.I * ((∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i : ℝ) : ℂ))) =
        fun y =>
          (((G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ)) +
          (-Complex.I) * (((G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ)) := by
      funext y
      set θ : ℝ := ∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i
      have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
        have h1 : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; push_cast; ring
    have hsin_zero :
        iterAvg m (fun y => G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) = 0 := by
      have hodd := iterAvg_neg_eq m
        (fun y => G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))
      have hflip :
          (fun y => G (-y) * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * (-y) i)) =
          (fun y => (-1 : ℝ) * (G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))) := by
        funext y
        rw [hG_even y]
        have hsum_neg : (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * (-y) i) =
            -(∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) := by
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [hsum_neg, Real.sin_neg]; ring
      rw [hflip, iterAvg_const_mul_real] at hodd
      linarith
    have hc_cos : Continuous (fun y : Fin m → ℝ =>
        G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) :=
      hG_cont.mul (Real.continuous_cos.comp
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))
    have hc_sin : Continuous (fun y : Fin m → ℝ =>
        G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) :=
      hG_cont.mul (Real.continuous_sin.comp
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))
    have hc_cos_C : Continuous (fun y : Fin m → ℝ =>
        (((G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp hc_cos
    have hc_sin_C : Continuous (fun y : Fin m → ℝ =>
        (-Complex.I) * (((G y * Real.sin (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hc_sin)
    rw [hsplit, iterAvg_add m hc_cos_C hc_sin_C,
      iterAvg_const_mul_complex, iterAvg_ofReal m hc_cos, iterAvg_ofReal m hc_sin, hsin_zero]
    simp
  have hre := congrArg Complex.re havg_C
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  unfold evalCosPoly fejerCosTermsOnCube
  rw [List.map_map]
  have hlist_sum : ∀ g : (Fin m → Fin (2 * K - 1)) → ℝ,
      ((Finset.univ : Finset (Fin m → Fin (2 * K - 1))).toList.map g).sum =
        ∑ idx : Fin m → Fin (2 * K - 1), g idx := fun g => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hlist_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Function.comp_apply, add_zero]
  set θ : ℝ := ∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * xπ i
  have hθ_eq : (∑ i : Fin m, Real.pi * (fejerFreq K (idx i) : ℝ) * (x i : ℝ)) = θ :=
    Finset.sum_congr rfl fun i _ => by simp only [xπ]; ring
  rw [hθ_eq]
  have hexp_re : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hmul_re :
      (((∏ i : Fin m, fejerWeight K (idx i) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((iterAvg m (fun y => G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) : ℝ) : ℂ)).re =
      (∏ i : Fin m, fejerWeight K (idx i)) *
        iterAvg m (fun y => G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) *
        Real.cos θ := by
    have hcomm :
        ((∏ i : Fin m, fejerWeight K (idx i) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((iterAvg m (fun y => G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) : ℝ) : ℂ) =
        (((∏ i : Fin m, fejerWeight K (idx i)) *
          iterAvg m (fun y => G y * Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)) := by push_cast; ring
    rw [hcomm, Complex.re_ofReal_mul, hexp_re]
  exact hmul_re.symm

/-- **Theorem 2 (Quantitative Multivariate Fejér–Cesàro Approximation & Bessel Energy Bound)**:
For any dimension `m : ℕ`, any continuous `L`-Lipschitz function `f : [0, 1]^m → ℝ` with uniform
bound `|f x| ≤ M` (`M ≥ 0`), and any Fejér degree `K ≥ 1`, the explicit multivariate cosine
polynomial `terms = fejerCosTermsOnCube m K f` satisfies:
1. Exact term count `terms.length = (2 * K - 1) ^ m`;
2. Dimension- and degree-independent Bessel `ℓ²` coefficient energy bound
   `(terms.map fun t => t.1 ^ 2).sum ≤ M ^ 2`;
3. Explicit uniform error bound on `[0, 1]^m`:
   `∀ x : UnitCube m, |evalCosPoly terms (fun i => (x i : ℝ)) - f x| ≤ 2 * m * L / √K`. -/
theorem fejer_multivariate_lipschitz_approx {m K : ℕ} (hK : 0 < K)
    {f : UnitCube m → ℝ} (hf : Continuous f) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hlip : ∀ x y : UnitCube m, |f x - f y| ≤ L * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)|)
    (hbound : ∀ x : UnitCube m, |f x| ≤ M) :
    let terms := fejerCosTermsOnCube m K f
    terms.length = (2 * K - 1) ^ m ∧
    (terms.map fun t => t.1 ^ 2).sum ≤ M ^ 2 ∧
    ∀ x : UnitCube m,
      |evalCosPoly terms (fun i => (x i : ℝ)) - f x| ≤ 2 * (m : ℝ) * L / Real.sqrt (K : ℝ) := by
  intro terms
  refine ⟨?_, ?_, ?_⟩
  · simp [terms, fejerCosTermsOnCube, Finset.length_toList, Fintype.card_fin]
  · simp only [terms, fejerCosTermsOnCube, List.map_map, Function.comp_def]
    have hlist_sum : ∀ g : (Fin m → Fin (2 * K - 1)) → ℝ,
        ((Finset.univ : Finset (Fin m → Fin (2 * K - 1))).toList.map g).sum =
          ∑ idx : Fin m → Fin (2 * K - 1), g idx := fun g => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hlist_sum]
    have hle_bessel :
        ∑ idx : Fin m → Fin (2 * K - 1),
          ((∏ i : Fin m, fejerWeight K (idx i)) *
            iterAvg m (fun y => evenPeriodicExt f y *
              Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))) ^ 2 ≤
        ∑ idx : Fin m → Fin (2 * K - 1),
          (iterAvg m (fun y => evenPeriodicExt f y *
            Real.cos (∑ i : Fin m, (fejerFreq K (idx i) : ℝ) * y i))) ^ 2 := by
      refine Finset.sum_le_sum fun idx _ => ?_
      rw [mul_pow]
      have hprod_le : (∏ i : Fin m, fejerWeight K (idx i)) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ ∏ i : Fin m, fejerWeight K (idx i) :=
          Finset.prod_nonneg fun i _ => (fejerWeight_mem_Icc hK (idx i)).1
        have h1 : ∏ i : Fin m, fejerWeight K (idx i) ≤ 1 := by
          have hsub : ∀ s : Finset (Fin m), ∏ i ∈ s, fejerWeight K (idx i) ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have hnn : 0 ≤ ∏ i ∈ s, fejerWeight K (idx i) :=
                Finset.prod_nonneg fun i _ => (fejerWeight_mem_Icc hK (idx i)).1
              nlinarith [(fejerWeight_mem_Icc hK (idx a)).1, (fejerWeight_mem_Icc hK (idx a)).2]
          exact hsub Finset.univ
        nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hprod_le
    exact le_trans hle_bessel (bessel_ineq_even (evenPeriodicExt_continuous hf)
      (evenPeriodicExt_neg f) hM (fun y => hbound _))
  · intro x
    let G : (Fin m → ℝ) → ℝ := evenPeriodicExt f
    let xπ : Fin m → ℝ := fun i => Real.pi * (x i : ℝ)
    have hG_cont : Continuous G := evenPeriodicExt_continuous hf
    have hKprod_avg : iterAvg m (fun u => ∏ i : Fin m, fejerKernel K (u i)) = 1 := by
      rw [iterAvg_prod_real]
      exact Finset.prod_eq_one fun i _ => fejerKernel_avg_one K hK
    have hfx : f x = iterAvg m (fun u => G xπ * ∏ i : Fin m, fejerKernel K (u i)) := by
      rw [iterAvg_const_mul_real, hKprod_avg, mul_one]
      exact (evenPeriodicExt_on_cube f x).symm
    have hsub_eq :
        evalCosPoly terms (fun i => (x i : ℝ)) - f x =
          iterAvg m (fun u => (G (xπ - u) - G xπ) * ∏ i : Fin m, fejerKernel K (u i)) := by
      rw [evalCosPoly_fejerCosTermsOnCube hK hf x, hfx]
      have h1 : Continuous (fun u : Fin m → ℝ => G (xπ - u) * ∏ i : Fin m, fejerKernel K (u i)) :=
        (hG_cont.comp (continuous_const.sub continuous_id)).mul
          (continuous_finsetProd _ fun i _ => (fejerKernel_continuous K).comp (continuous_apply i))
      have h2 : Continuous (fun u : Fin m → ℝ => (-1 : ℝ) * (G xπ * ∏ i : Fin m, fejerKernel K (u i))) :=
        continuous_const.mul (continuous_const.mul
          (continuous_finsetProd _ fun i _ => (fejerKernel_continuous K).comp (continuous_apply i)))
      have hadd := iterAvg_add m h1 h2
      rw [iterAvg_const_mul_real] at hadd
      have hfun : (fun u : Fin m → ℝ => (G (xπ - u) - G xπ) * ∏ i : Fin m, fejerKernel K (u i)) =
          fun u => G (xπ - u) * ∏ i : Fin m, fejerKernel K (u i) +
            (-1 : ℝ) * (G xπ * ∏ i : Fin m, fejerKernel K (u i)) := by
        funext u; ring
      rw [hfun, hadd]; ring
    rw [hsub_eq]
    have hdiff_cont : Continuous (fun u : Fin m → ℝ =>
        (G (xπ - u) - G xπ) * ∏ i : Fin m, fejerKernel K (u i)) :=
      ((hG_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
        (continuous_finsetProd _ fun i _ => (fejerKernel_continuous K).comp (continuous_apply i))
    have hdom_cont : Continuous (fun u : Fin m → ℝ =>
        (L / Real.pi) * ∑ j : Fin m, (|u j| * ∏ i : Fin m, fejerKernel K (u i))) :=
      continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (continuous_abs.comp (continuous_apply j)).mul
          (continuous_finsetProd _ fun i _ => (fejerKernel_continuous K).comp (continuous_apply i)))
    have hpt_le : ∀ u : Fin m → ℝ, (∀ i, u i ∈ Set.Icc (-Real.pi) Real.pi) →
        |(G (xπ - u) - G xπ) * ∏ i : Fin m, fejerKernel K (u i)| ≤
          (L / Real.pi) * ∑ j : Fin m, (|u j| * ∏ i : Fin m, fejerKernel K (u i)) := by
      intro u _
      have hprod_nn : 0 ≤ ∏ i : Fin m, fejerKernel K (u i) :=
        Finset.prod_nonneg fun i _ => fejerKernel_nonneg K (u i)
      rw [abs_mul, abs_of_nonneg hprod_nn, ← Finset.sum_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hprod_nn
      have hlip_G : |G (xπ - u) - G xπ| ≤ L * ∑ j : Fin m, |u j| / Real.pi := by
        calc
          |G (xπ - u) - G xπ|
            ≤ L * ∑ j : Fin m, |foldUnit (xπ j - u j) - foldUnit (xπ j)| := hlip _ _
          _ ≤ L * ∑ j : Fin m, |u j| / Real.pi := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hL
              simpa [sub_sub_cancel_left, abs_neg] using foldUnit_lipschitz (xπ j - u j) (xπ j)
      have hsum_div : L * ∑ j : Fin m, |u j| / Real.pi = (L / Real.pi) * ∑ j : Fin m, |u j| := by
        rw [← Finset.sum_div]; ring
      linarith
    have hterm_le : ∀ j : Fin m,
        iterAvg m (fun u => |u j| * ∏ i : Fin m, fejerKernel K (u i)) ≤
          2 * Real.pi / Real.sqrt (K : ℝ) := by
      intro j
      have hprod_eq : (fun u : Fin m → ℝ => |u j| * ∏ i : Fin m, fejerKernel K (u i)) =
          fun u => ∏ i : Fin m, (if i = j then |u i| * fejerKernel K (u i) else fejerKernel K (u i)) := by
        funext u
        have hsplit := Finset.mul_prod_erase Finset.univ
          (fun i => if i = j then |u i| * fejerKernel K (u i) else fejerKernel K (u i))
          (Finset.mem_univ j)
        have hsplit2 := Finset.mul_prod_erase Finset.univ
          (fun i => fejerKernel K (u i)) (Finset.mem_univ j)
        rw [← hsplit, ← hsplit2]
        simp only [↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
      rw [hprod_eq, iterAvg_prod_real m (fun i t => if i = j then |t| * fejerKernel K t else fejerKernel K t)]
      have hprod_one :
          ∏ i : Fin m, (1 / (2 * Real.pi)) *
            ∫ t in (-Real.pi)..Real.pi, (if i = j then |t| * fejerKernel K t else fejerKernel K t) =
          (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernel K t := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij
          simp only [hij, ↓reduceIte]
          exact fejerKernel_avg_one K hK
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hprod_one]
      exact fejerKernel_first_moment_le hK
    have hterm_cont : ∀ j : Fin m, Continuous (fun u : Fin m → ℝ => |u j| * ∏ i : Fin m, fejerKernel K (u i)) :=
      fun j => (continuous_abs.comp (continuous_apply j)).mul
        (continuous_finsetProd _ fun i _ => (fejerKernel_continuous K).comp (continuous_apply i))
    calc
      |iterAvg m (fun u => (G (xπ - u) - G xπ) * ∏ i : Fin m, fejerKernel K (u i))|
        ≤ iterAvg m (fun u => |(G (xπ - u) - G xπ) * ∏ i : Fin m, fejerKernel K (u i)|) :=
          abs_iterAvg_le m hdiff_cont
      _ ≤ iterAvg m (fun u => (L / Real.pi) * ∑ j : Fin m, (|u j| * ∏ i : Fin m, fejerKernel K (u i))) :=
          iterAvg_mono_on_cube m hdiff_cont.abs hdom_cont hpt_le
      _ = (L / Real.pi) * ∑ j : Fin m, iterAvg m (fun u => |u j| * ∏ i : Fin m, fejerKernel K (u i)) := by
          rw [iterAvg_const_mul_real, iterAvg_finset_sum _ m _ (fun j _ => hterm_cont j)]
      _ ≤ (L / Real.pi) * ∑ _j : Fin m, (2 * Real.pi / Real.sqrt (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_le j) (by positivity)
      _ = 2 * (m : ℝ) * L / Real.sqrt (K : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]

/-! ## Section 1.3: End-to-End Quantitative Single-Qubit UAT & `ε → 0⁺` Resource Asymptotics -/

private lemma abs_arccos_sub_le_of_bound {η : ℝ} (hη : 0 < η) {a b : ℝ}
    (ha : |a| ≤ 1 - η) (hb : |b| ≤ 1 - η) :
    |Real.arccos a - Real.arccos b| ≤ (1 / Real.sqrt η) * |a - b| := by
  have hη1 : η ≤ 1 := by linarith [abs_nonneg a, ha]
  have hconv : Convex ℝ (Set.Icc (-(1 - η)) (1 - η)) := convex_Icc _ _
  have hderiv : ∀ x ∈ Set.Icc (-(1 - η)) (1 - η),
      HasDerivWithinAt Real.arccos (-(1 / Real.sqrt (1 - x ^ 2))) (Set.Icc (-(1 - η)) (1 - η)) x := by
    intro x hx
    have hxm1 : x ≠ -1 := by linarith [hx.1]
    have hxp1 : x ≠ 1 := by linarith [hx.2]
    exact (Real.hasDerivAt_arccos hxm1 hxp1).hasDerivWithinAt
  have hnorm : ∀ x ∈ Set.Icc (-(1 - η)) (1 - η),
      ‖-(1 / Real.sqrt (1 - x ^ 2))‖ ≤ 1 / Real.sqrt η := by
    intro x hx
    have hxsq : x ^ 2 ≤ (1 - η) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
    have h1mx : η ≤ 1 - x ^ 2 := by nlinarith
    have hsq : Real.sqrt η ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_le_sqrt h1mx
    have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    rw [norm_neg, Real.norm_eq_abs, abs_div, abs_one, abs_of_nonneg (Real.sqrt_nonneg _),
      one_div, one_div]
    exact inv_anti₀ hsq_pos hsq
  have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
    (abs_le.mp hb) (abs_le.mp ha)
  simpa [Real.norm_eq_abs] using hlip

/-- Explicit Fejér degree `K(ε, m, L) = max 1 ⌈(8 m L / ε)²⌉` for real-valued weighted UAT. -/
noncomputable def quantFejerDegreeReal (m : ℕ) (L ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((8 * (m : ℝ) * L / ε) ^ 2))

/-- Explicit Trotter repetition count `r(ε, M) = max 1 ⌈32 M π² / ε⌉` for real-valued weighted UAT. -/
noncomputable def quantTrotterStepsReal (M ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (32 * M * Real.pi ^ 2 / ε))

/-- Explicit compiled strictly-coordinatewise gate count for real-valued quantitative UAT. -/
noncomputable def quantCoordGateCountReal (m : ℕ) (L M ε : ℝ) : ℕ :=
  quantTrotterStepsReal M ε * (2 * quantFejerDegreeReal m L ε - 1) ^ m * (3 * m + 5)

/-- Explicit affine layer count for real-valued quantitative UAT. -/
noncomputable def quantAffineLayerCountReal (m : ℕ) (L M ε : ℝ) : ℕ :=
  5 * quantTrotterStepsReal M ε * (2 * quantFejerDegreeReal m L ε - 1) ^ m

/-- **Theorem 3 (End-to-End Quantitative Single-Qubit Data-Reuploading UAT for Real-Valued Lipschitz Targets)**:
For any dimension `m : ℕ`, any continuous `L`-Lipschitz function `f : [0, 1]^m → ℝ` (`L ≥ 0`)
bounded by `|f x| ≤ M` (`M > 0`), and any target accuracy `ε > 0`, let
`K = quantFejerDegreeReal m L ε`, `r = quantTrotterStepsReal M ε`, `α = 4 * M`, `β = -2 * M`,
and let `gates` be the strictly coordinatewise Eq. (5)–(6) compiled circuit
`compileTrotterCircuit (fejerCosTermsOnCube m K (fun x => Real.arccos (f x / (2 * M)))) r`. Then:
1. Every evaluation `evalCoordCircuit gates x` is unitary (`∈ U(2)`);
2. Uniform approximation error `≤ ε` across `[0, 1]^m`:
   `∀ x : UnitCube m, |α * F(U(x)|0⟩, |0⟩) + β - f x| ≤ ε`;
3. Exact resource counts:
   - Compiled coordinatewise gates: `gates.length = quantCoordGateCountReal m L M ε = r * (2 K - 1)^m * (3 m + 5)`;
   - Affine layers: `quantAffineLayerCountReal m L M ε = 5 * r * (2 K - 1)^m`;
   - Trainable Euler + weight parameters: at most `4 * gates.length + 2` (3 Euler biases + 1 active
     coordinate weight per coordinatewise gate + readout `(α, β)`), with exact parameter-shift
     gradient evaluation cost `2 * (3 * gates.length)` circuit evaluations (2 shifts per Euler angle). -/
theorem quantitative_single_qubit_reupload_uat_real
    (m : ℕ) (f : UnitCube m → ℝ) (hf : Continuous f)
    {L M ε : ℝ} (hL : 0 ≤ L) (hM : 0 < M) (hε : 0 < ε)
    (hlip : ∀ x y : UnitCube m, |f x - f y| ≤ L * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)|)
    (hbound : ∀ x : UnitCube m, |f x| ≤ M) :
    let K := quantFejerDegreeReal m L ε
    let r := quantTrotterStepsReal M ε
    let g : UnitCube m → ℝ := fun x => Real.arccos (f x / (2 * M))
    let terms := fejerCosTermsOnCube m K g
    let gates := compileTrotterCircuit terms r
    let α : ℝ := 4 * M
    let β : ℝ := -2 * M
    (∀ x : Fin m → ℝ, evalCoordCircuit gates x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    (∀ x : UnitCube m,
      |α * pureFidelity ((evalCoordCircuit gates (fun i => (x i : ℝ))).mulVec ket0) ket0 + β - f x| ≤ ε) ∧
    gates.length = quantCoordGateCountReal m L M ε ∧
    (trotterReuploadCircuit terms r).length = quantAffineLayerCountReal m L M ε ∧
    (4 * gates.length + 2 = 4 * quantCoordGateCountReal m L M ε + 2 ∧
     2 * (3 * gates.length) = 6 * quantCoordGateCountReal m L M ε) := by
  intro K r g terms gates α β
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hg_cont : Continuous g := Real.continuous_arccos.comp (hf.div_const _)
  have hg_bound : ∀ x : UnitCube m, |g x| ≤ Real.pi := fun x => by
    rw [abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  have hg_lip : ∀ x y : UnitCube m,
      |g x - g y| ≤ (L / M) * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)| := by
    intro x y
    have hx_le : |f x / (2 * M)| ≤ 1 - (1 / 4 : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * M)]
      have : |f x| / (2 * M) ≤ M / (2 * M) := div_le_div_of_nonneg_right (hbound x) (by positivity)
      have hhalf : M / (2 * M) = 1 / 2 := by field_simp [hM.ne']
      linarith
    have hy_le : |f y / (2 * M)| ≤ 1 - (1 / 4 : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * M)]
      have : |f y| / (2 * M) ≤ M / (2 * M) := div_le_div_of_nonneg_right (hbound y) (by positivity)
      have hhalf : M / (2 * M) = 1 / 2 := by field_simp [hM.ne']
      linarith
    have harc := abs_arccos_sub_le_of_bound (by norm_num : (0 : ℝ) < 1 / 4) hx_le hy_le
    have hsq14 : (1 : ℝ) / Real.sqrt (1 / 4 : ℝ) = 2 := by
      have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; norm_num
    rw [hsq14] at harc
    have hsub : |f x / (2 * M) - f y / (2 * M)| = |f x - f y| / (2 * M) := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * M)]
    rw [hsub] at harc
    calc
      |g x - g y| ≤ 2 * (|f x - f y| / (2 * M)) := harc
      _ = |f x - f y| / M := by field_simp [hM.ne']
      _ ≤ (L * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)|) / M :=
          div_le_div_of_nonneg_right (hlip x y) hM.le
      _ = (L / M) * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)| := by ring
  obtain ⟨ht_len, ht_bessel, ht_err⟩ := fejer_multivariate_lipschitz_approx hK hg_cont
    (div_nonneg hL hM.le) Real.pi_pos.le hg_lip hg_bound
  have hcomp := coordinatewise_compilation_and_uat.2.1 terms r
  have hgates_len : gates.length = quantCoordGateCountReal m L M ε := by
    rw [hcomp.1, ht_len]; rfl
  refine ⟨fun x => (hcomp.2 x).1, ?_, hgates_len, ?_, ⟨by rw [hgates_len], by rw [hgates_len]; ring⟩⟩
  · intro x
    let xv : Fin m → ℝ := fun i => (x i : ℝ)
    have hgx_exact : α * Real.cos (g x / 2) ^ 2 + β = f x := by
      have hcos2 : Real.cos (g x / 2) ^ 2 = (1 + Real.cos (g x)) / 2 := by
        have h1 := Real.cos_two_mul (g x / 2)
        have h2 : 2 * (g x / 2) = g x := by ring
        rw [h2] at h1; linarith
      have hv_lo : -1 ≤ f x / (2 * M) := by
        have := (abs_le.mp (hbound x)).1
        rw [le_div_iff₀ (by positivity : 0 < 2 * M)]; linarith
      have hv_hi : f x / (2 * M) ≤ 1 := by
        have := (abs_le.mp (hbound x)).2
        rw [div_le_iff₀ (by positivity : 0 < 2 * M)]; linarith
      rw [hcos2, show Real.cos (g x) = f x / (2 * M) from Real.cos_arccos hv_lo hv_hi]
      simp only [α, β]
      field_simp [hM.ne']
      ring
    have htrot_F :
        |pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
          Real.cos (evalCosPoly terms xv / 2) ^ 2| ≤ 4 * Real.pi ^ 2 / (r : ℝ) := by
      have h1 := ((trotterReupload_asymptotic_O_inv_r terms).2.1 hr xv).2
      unfold trotterFrobErrorBound at h1
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have h2 : 2 * ((2 * (terms.map fun t => t.1 ^ 2).sum) / (r : ℝ)) ≤ 4 * Real.pi ^ 2 / (r : ℝ) := by
        have hmul_eq : 2 * ((2 * (terms.map fun t => t.1 ^ 2).sum) / (r : ℝ)) =
            4 * (terms.map fun t => t.1 ^ 2).sum / (r : ℝ) := by ring
        rw [hmul_eq]
        exact div_le_div_of_nonneg_right (by linarith) hrpos.le
      linarith
    have hpoly_F :
        |Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2| ≤
          (m : ℝ) * (L / M) / Real.sqrt (K : ℝ) := by
      have h1 := abs_cos_sq_half_sub_le_half (evalCosPoly terms xv) (g x)
      have h2 := ht_err x
      have hhalf : 2 * (m : ℝ) * (L / M) / Real.sqrt (K : ℝ) / 2 =
          (m : ℝ) * (L / M) / Real.sqrt (K : ℝ) := by ring
      linarith
    have hE1 : α * (4 * Real.pi ^ 2 / (r : ℝ)) ≤ ε / 2 := by
      have hr_ge : 32 * M * Real.pi ^ 2 / ε ≤ (r : ℝ) := by
        have h1 : Nat.ceil (32 * M * Real.pi ^ 2 / ε) ≤ r := le_max_right _ _
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      simp only [α]
      rw [show 4 * M * (4 * Real.pi ^ 2 / (r : ℝ)) = 16 * M * Real.pi ^ 2 / (r : ℝ) by ring,
        div_le_iff₀ hr_pos]
      have hmul := (div_le_iff₀ hε).mp hr_ge
      linarith
    have hE2 : α * ((m : ℝ) * (L / M) / Real.sqrt (K : ℝ)) ≤ ε / 2 := by
      have hK_ge : (8 * (m : ℝ) * L / ε) ^ 2 ≤ (K : ℝ) := by
        have h1 : Nat.ceil ((8 * (m : ℝ) * L / ε) ^ 2) ≤ K := le_max_right _ _
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      have hsq_ge : 8 * (m : ℝ) * L / ε ≤ Real.sqrt (K : ℝ) := by
        calc
          8 * (m : ℝ) * L / ε
            = Real.sqrt ((8 * (m : ℝ) * L / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK_ge
      have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
      have hsimp : α * ((m : ℝ) * (L / M) / Real.sqrt (K : ℝ)) =
          4 * (m : ℝ) * L / Real.sqrt (K : ℝ) := by
        simp only [α]; field_simp [hM.ne']
      rw [hsimp, div_le_iff₀ hsq_pos]
      have hmul := (div_le_iff₀ hε).mp hsq_ge
      linarith
    have hα_pos : 0 < α := by simp only [α]; linarith
    have hsplit :
        α * pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 + β - f x =
          α * (pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
                Real.cos (evalCosPoly terms xv / 2) ^ 2) +
          α * (Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2) := by
      linarith [hgx_exact]
    rw [hsplit]
    calc
      |α * (pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
              Real.cos (evalCosPoly terms xv / 2) ^ 2) +
        α * (Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2)|
        ≤ |α * (pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
              Real.cos (evalCosPoly terms xv / 2) ^ 2)| +
          |α * (Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2)| := abs_add_le _ _
      _ = α * |pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
              Real.cos (evalCosPoly terms xv / 2) ^ 2| +
          α * |Real.cos (evalCosPoly terms xv / 2) ^ 2 - Real.cos (g x / 2) ^ 2| := by
            rw [abs_mul α, abs_mul α, abs_of_pos hα_pos]
      _ ≤ α * (4 * Real.pi ^ 2 / (r : ℝ)) + α * ((m : ℝ) * (L / M) / Real.sqrt (K : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left htrot_F hα_pos.le)
              (mul_le_mul_of_nonneg_left hpoly_F hα_pos.le)
      _ ≤ ε / 2 + ε / 2 := add_le_add hE1 hE2
      _ = ε := add_halves ε
  · rw [trotterReuploadCircuit_length]
    unfold trotterAffineLayerCount quantAffineLayerCountReal
    rw [ht_len]

/-- Explicit Fejér degree for unweighted `[0, 1]`-valued fidelity UAT with boundary clamp
`δ = min (ε / 4) (1 / 4)`. -/
noncomputable def quantFejerDegreeUnit (m : ℕ) (L ε : ℝ) : ℕ :=
  let δ := min (ε / 4) (1 / 4)
  max 1 (Nat.ceil ((8 * (m : ℝ) * L / (ε * Real.sqrt δ)) ^ 2))

/-- Explicit Trotter repetition count for unweighted `[0, 1]`-valued fidelity UAT. -/
noncomputable def quantTrotterStepsUnit (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * Real.pi ^ 2 / ε))

/-- **Theorem 4 (End-to-End Quantitative Unweighted Single-Qubit Fidelity UAT on `[0, 1]^m`)**:
For any continuous `L`-Lipschitz function `f : [0, 1]^m → [0, 1]` (`L ≥ 0`) and any `ε > 0`,
boundary-clamping to `[δ, 1 - δ]` with `δ = min (ε / 4) (1 / 4)` yields an explicit strictly
coordinatewise Eq. (5)–(6) single-qubit circuit `gates` of exact length
`quantTrotterStepsUnit ε * (2 * quantFejerDegreeUnit m L ε - 1) ^ m * (3 * m + 5)` such that
`∀ x : UnitCube m, |pureFidelity ((evalCoordCircuit gates x).mulVec ket0) ket0 - f x| ≤ ε`. -/
theorem quantitative_single_qubit_reupload_uat_unit_interval
    (m : ℕ) (f : UnitCube m → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hlip : ∀ x y : UnitCube m, |f x - f y| ≤ L * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)|) :
    let δ := min (ε / 4) (1 / 4)
    let K := quantFejerDegreeUnit m L ε
    let r := quantTrotterStepsUnit ε
    let fClamp : UnitCube m → ℝ := fun x => max δ (min (1 - δ) (f x))
    let g : UnitCube m → ℝ := fun x => Real.arccos (2 * fClamp x - 1)
    let gates := compileTrotterCircuit (fejerCosTermsOnCube m K g) r
    (∀ x : Fin m → ℝ, evalCoordCircuit gates x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    (∀ x : UnitCube m,
      |pureFidelity ((evalCoordCircuit gates (fun i => (x i : ℝ))).mulVec ket0) ket0 - f x| ≤ ε) ∧
    gates.length = r * (2 * K - 1) ^ m * (3 * m + 5) := by
  intro δ K r fClamp g gates
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hclamp_cont : Continuous fClamp :=
    continuous_const.max (continuous_const.min hf)
  have hclamp_range : ∀ x, δ ≤ fClamp x ∧ fClamp x ≤ 1 - δ := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_err : ∀ x, |fClamp x - f x| ≤ δ := by
    intro x
    have h0 := hf0 x
    have h1 := hf1 x
    simp only [fClamp]
    by_cases hhi : f x ≤ 1 - δ
    · rw [min_eq_right hhi]
      by_cases hlo : δ ≤ f x
      · rw [max_eq_right hlo, sub_self, abs_zero]; exact hδ_pos.le
      · rw [max_eq_left (le_of_not_ge hlo), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left (le_of_not_ge hhi), max_eq_right (by linarith)]
      rw [abs_of_nonpos (by linarith)]; linarith
  have hclamp_lip : ∀ a b : ℝ, |max δ (min (1 - δ) a) - max δ (min (1 - δ) b)| ≤ |a - b| := by
    intro a b
    have hmin_lip : |min (1 - δ) a - min (1 - δ) b| ≤ |a - b| := by
      rcases le_total (1 - δ) a with ha | ha <;> rcases le_total (1 - δ) b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · simp [min_eq_right ha, min_eq_right hb]
    have hmax_lip : ∀ u v : ℝ, |max δ u - max δ v| ≤ |u - v| := by
      intro u v
      rcases le_total δ u with hu | hu <;> rcases le_total δ v with hv | hv
      · simp [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left hu, max_eq_left hv]
    exact le_trans (hmax_lip _ _) hmin_lip
  have hg_cont : Continuous g :=
    Real.continuous_arccos.comp ((continuous_const.mul hclamp_cont).sub continuous_const)
  have hg_bound : ∀ x, |g x| ≤ Real.pi := fun x => by
    rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _
  have hg_lip : ∀ x y : UnitCube m,
      |g x - g y| ≤ (2 * L / Real.sqrt δ) * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)| := by
    intro x y
    have hrx : |2 * fClamp x - 1| ≤ 1 - δ := by
      have ⟨hlo, hhi⟩ := hclamp_range x
      rw [abs_le]; constructor <;> linarith
    have hry : |2 * fClamp y - 1| ≤ 1 - δ := by
      have ⟨hlo, hhi⟩ := hclamp_range y
      rw [abs_le]; constructor <;> linarith
    have harc := abs_arccos_sub_le_of_bound hδ_pos hrx hry
    have hsub : |(2 * fClamp x - 1) - (2 * fClamp y - 1)| = 2 * |fClamp x - fClamp y| := by
      rw [show (2 * fClamp x - 1) - (2 * fClamp y - 1) = 2 * (fClamp x - fClamp y) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsub] at harc
    calc
      |g x - g y| ≤ (1 / Real.sqrt δ) * (2 * |fClamp x - fClamp y|) := harc
      _ ≤ (1 / Real.sqrt δ) * (2 * |f x - f y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hclamp_lip (f x) (f y)) (by norm_num))
            (by positivity)
      _ ≤ (1 / Real.sqrt δ) * (2 * (L * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlip x y) (by norm_num))
            (by positivity)
      _ = (2 * L / Real.sqrt δ) * ∑ i : Fin m, |(x i : ℝ) - (y i : ℝ)| := by ring
  obtain ⟨ht_len, ht_bessel, ht_err⟩ := fejer_multivariate_lipschitz_approx hK hg_cont
    (by positivity) Real.pi_pos.le hg_lip hg_bound
  have hcomp := coordinatewise_compilation_and_uat.2.1 (fejerCosTermsOnCube m K g) r
  refine ⟨fun x => (hcomp.2 x).1, ?_, by rw [hcomp.1, ht_len]⟩
  intro x
  let xv : Fin m → ℝ := fun i => (x i : ℝ)
  have hgx_exact : Real.cos (g x / 2) ^ 2 = fClamp x := by
    have hcos2 : Real.cos (g x / 2) ^ 2 = (1 + Real.cos (g x)) / 2 := by
      have h1 := Real.cos_two_mul (g x / 2)
      have h2 : 2 * (g x / 2) = g x := by ring
      rw [h2] at h1; linarith
    have ⟨hlo, hhi⟩ := hclamp_range x
    rw [hcos2, show Real.cos (g x) = 2 * fClamp x - 1 from
      Real.cos_arccos (by linarith) (by linarith)]
    ring
  have htrot_F :
      |pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
        Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2| ≤ ε / 2 := by
    have h1 := ((trotterReupload_asymptotic_O_inv_r (fejerCosTermsOnCube m K g)).2.1 hr xv).2
    unfold trotterFrobErrorBound at h1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hr_ge : 8 * Real.pi ^ 2 / ε ≤ (r : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : 2 * ((2 * ((fejerCosTermsOnCube m K g).map fun t => t.1 ^ 2).sum) / (r : ℝ)) ≤
        4 * Real.pi ^ 2 / (r : ℝ) := by
      have hmul_eq : 2 * ((2 * ((fejerCosTermsOnCube m K g).map fun t => t.1 ^ 2).sum) / (r : ℝ)) =
          4 * ((fejerCosTermsOnCube m K g).map fun t => t.1 ^ 2).sum / (r : ℝ) := by ring
      rw [hmul_eq]
      exact div_le_div_of_nonneg_right (by linarith) hr_pos.le
    have h3 : 4 * Real.pi ^ 2 / (r : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hr_pos]
      have := (div_le_iff₀ hε).mp hr_ge
      linarith
    linarith
  have hpoly_F :
      |Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2 - fClamp x| ≤ ε / 4 := by
    rw [← hgx_exact]
    have h1 := abs_cos_sq_half_sub_le_half (evalCosPoly (fejerCosTermsOnCube m K g) xv) (g x)
    have h2 := ht_err x
    have hK_ge : (8 * (m : ℝ) * L / (ε * Real.sqrt δ)) ^ 2 ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
    have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    have hsqK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    have hsq_ge : 8 * (m : ℝ) * L / (ε * Real.sqrt δ) ≤ Real.sqrt (K : ℝ) := by
      calc
        8 * (m : ℝ) * L / (ε * Real.sqrt δ)
          = Real.sqrt ((8 * (m : ℝ) * L / (ε * Real.sqrt δ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK_ge
    have h3 : 2 * (m : ℝ) * (2 * L / Real.sqrt δ) / Real.sqrt (K : ℝ) / 2 ≤ ε / 4 := by
      have hsimp : 2 * (m : ℝ) * (2 * L / Real.sqrt δ) / Real.sqrt (K : ℝ) / 2 =
          2 * (m : ℝ) * L / (Real.sqrt δ * Real.sqrt (K : ℝ)) := by
        field_simp [hsqδ.ne', hsqK.ne']
      rw [hsimp, div_le_iff₀ (mul_pos hsqδ hsqK)]
      have hmul := (div_le_iff₀ (mul_pos hε hsqδ)).mp hsq_ge
      linarith
    linarith
  have htri :
      |pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 - f x| ≤
        |pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
          Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2| +
        |Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2 - fClamp x| +
        |fClamp x - f x| := by
    have h1 := abs_add_le
      (pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
        Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2)
      (Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2 - f x)
    have h2 := abs_add_le
      (Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2 - fClamp x)
      (fClamp x - f x)
    have heq1 : (pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 -
        Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2) +
        (Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2 - f x) =
      pureFidelity ((evalCoordCircuit gates xv).mulVec ket0) ket0 - f x := by ring
    have heq2 : (Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2 - fClamp x) +
        (fClamp x - f x) =
      Real.cos (evalCosPoly (fejerCosTermsOnCube m K g) xv / 2) ^ 2 - f x := by ring
    rw [heq1] at h1; rw [heq2] at h2
    linarith
  linarith [hclamp_err x]

/-- **Theorem 5 (Asymptotic `ε → 0⁺` Complexity Scaling of Single-Qubit UAT Resources)**:
For fixed dimension `m : ℕ`, Lipschitz constant `L ≥ 0`, and bound `M > 0`, as `ε → 0⁺`
(`nhdsWithin 0 (Set.Ioi 0)`):
1. Fejér degree scales as `K(ε) = O(ε⁻²)`;
2. Trotter step count scales as `r(ε) = O(ε⁻¹)`;
3. Compiled strictly-coordinatewise gate count `G(ε)`, affine layer count `N_aff(ε)`, and
   parameter-shift gradient evaluation count `6 * G(ε)` all scale as `O(ε^{-(2 m + 1)})`. -/
theorem quantitative_resource_asymptotics_eps (m : ℕ) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 < M) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantFejerDegreeReal m L ε : ℝ)) (fun ε => ε⁻¹ ^ 2) ∧
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantTrotterStepsReal M ε : ℝ)) (fun ε => ε⁻¹) ∧
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantCoordGateCountReal m L M ε : ℝ)) (fun ε => ε⁻¹ ^ (2 * m + 1)) ∧
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantAffineLayerCountReal m L M ε : ℝ)) (fun ε => ε⁻¹ ^ (2 * m + 1)) ∧
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (6 * quantCoordGateCountReal m L M ε : ℝ)) (fun ε => ε⁻¹ ^ (2 * m + 1)) := by
  have _ := hL
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) ∩ Set.Iio (1 : ℝ) := by
      ext x; simp
    rw [Filter.Eventually, h1]
    exact inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hK_bound : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
      (quantFejerDegreeReal m L ε : ℝ) ≤ ((8 * (m : ℝ) * L) ^ 2 + 1) * ε⁻¹ ^ 2 := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 := hε.2.le
    have hinv_ge : (1 : ℝ) ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
    have hinv_sq : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
    unfold quantFejerDegreeReal
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by nlinarith [sq_nonneg (8 * (m : ℝ) * L)]) ?_
    have hceil : (Nat.ceil ((8 * (m : ℝ) * L / ε) ^ 2) : ℝ) ≤ (8 * (m : ℝ) * L / ε) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have hrew : (8 * (m : ℝ) * L / ε) ^ 2 = (8 * (m : ℝ) * L) ^ 2 * ε⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, mul_pow]
    nlinarith
  have hr_bound : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
      (quantTrotterStepsReal M ε : ℝ) ≤ (32 * M * Real.pi ^ 2 + 1) * ε⁻¹ := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 := hε.2.le
    have hinv_ge : (1 : ℝ) ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
    unfold quantTrotterStepsReal
    rw [Nat.cast_max, Nat.cast_one]
    have h32 : 0 ≤ 32 * M * Real.pi ^ 2 := by positivity
    refine max_le (by nlinarith) ?_
    have hceil : (Nat.ceil (32 * M * Real.pi ^ 2 / ε) : ℝ) ≤ 32 * M * Real.pi ^ 2 / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hrew : 32 * M * Real.pi ^ 2 / ε = 32 * M * Real.pi ^ 2 * ε⁻¹ := div_eq_mul_inv _ _
    nlinarith
  set CK : ℝ := (8 * (m : ℝ) * L) ^ 2 + 1
  set Cr : ℝ := 32 * M * Real.pi ^ 2 + 1
  have hCK : 0 ≤ CK := by positivity
  have hCr : 0 ≤ Cr := by positivity
  have hG_bound : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
      (quantCoordGateCountReal m L M ε : ℝ) ≤
        (Cr * (2 * CK) ^ m * (3 * (m : ℝ) + 5)) * ε⁻¹ ^ (2 * m + 1) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hK_le := hK_bound hε
    have hr_le := hr_bound hε
    have h2K : ((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ≤ (2 * CK) * ε⁻¹ ^ 2 := by
      have hle : (2 * quantFejerDegreeReal m L ε - 1 : ℕ) ≤ 2 * quantFejerDegreeReal m L ε :=
        Nat.sub_le _ _
      have hcast : ((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ≤
          2 * (quantFejerDegreeReal m L ε : ℝ) := by exact_mod_cast hle
      linarith
    have hpow : (((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ^ m) ≤
        (2 * CK) ^ m * (ε⁻¹ ^ 2) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2K m
    have hpow_exp : ε⁻¹ * (ε⁻¹ ^ 2) ^ m = ε⁻¹ ^ (2 * m + 1) := by
      rw [← pow_mul, ← pow_succ']
    unfold quantCoordGateCountReal
    push_cast
    calc
      (quantTrotterStepsReal M ε : ℝ) *
          ((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ^ m * (3 * (m : ℝ) + 5)
        ≤ (Cr * ε⁻¹) * ((2 * CK) ^ m * (ε⁻¹ ^ 2) ^ m) * (3 * (m : ℝ) + 5) := by
          gcongr
      _ = (Cr * (2 * CK) ^ m * (3 * (m : ℝ) + 5)) * (ε⁻¹ * (ε⁻¹ ^ 2) ^ m) := by ring
      _ = (Cr * (2 * CK) ^ m * (3 * (m : ℝ) + 5)) * ε⁻¹ ^ (2 * m + 1) := by rw [hpow_exp]
  have hO_K : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantFejerDegreeReal m L ε : ℝ)) (fun ε => ε⁻¹ ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨CK, hev.mono fun ε hε => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    exact hK_bound hε
  have hO_r : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantTrotterStepsReal M ε : ℝ)) (fun ε => ε⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Cr, hev.mono fun ε hε => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hε.1.le)]
    exact hr_bound hε
  have hO_G : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantCoordGateCountReal m L M ε : ℝ)) (fun ε => ε⁻¹ ^ (2 * m + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Cr * (2 * CK) ^ m * (3 * (m : ℝ) + 5), hev.mono fun ε hε => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.1.le) _)]
    exact hG_bound hε
  have hO_aff : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (quantAffineLayerCountReal m L M ε : ℝ)) (fun ε => ε⁻¹ ^ (2 * m + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨5 * Cr * (2 * CK) ^ m, hev.mono fun ε hε => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.1.le) _)]
    have hK_le := hK_bound hε
    have hr_le := hr_bound hε
    have h2K : ((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ≤ (2 * CK) * ε⁻¹ ^ 2 := by
      have hcast : ((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ≤
          2 * (quantFejerDegreeReal m L ε : ℝ) := by exact_mod_cast Nat.sub_le _ 1
      linarith
    have hpow : (((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ^ m) ≤
        (2 * CK) ^ m * (ε⁻¹ ^ 2) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2K m
    have hpow_exp : ε⁻¹ * (ε⁻¹ ^ 2) ^ m = ε⁻¹ ^ (2 * m + 1) := by
      rw [← pow_mul, ← pow_succ']
    unfold quantAffineLayerCountReal
    push_cast
    have hinv_nn : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.1.le
    calc
      5 * (quantTrotterStepsReal M ε : ℝ) *
          ((2 * quantFejerDegreeReal m L ε - 1 : ℕ) : ℝ) ^ m
        ≤ 5 * (Cr * ε⁻¹) * ((2 * CK) ^ m * (ε⁻¹ ^ 2) ^ m) := by gcongr
      _ = (5 * Cr * (2 * CK) ^ m) * (ε⁻¹ * (ε⁻¹ ^ 2) ^ m) := by ring
      _ = (5 * Cr * (2 * CK) ^ m) * ε⁻¹ ^ (2 * m + 1) := by rw [hpow_exp]
  have hO_grad : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => (6 * quantCoordGateCountReal m L M ε : ℝ)) (fun ε => ε⁻¹ ^ (2 * m + 1)) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hO_G.const_mul_left (6 : ℝ)
  exact ⟨hO_K, hO_r, hO_G, hO_aff, hO_grad⟩

/-! ## Section 1.4: Fourier-Spectrum Depth Lower Bound (`asymptotic.c006`, `resource.c006`) -/

/-- A function `f : ℝ → ℂ` is a half-integer trigonometric polynomial of bandwidth at most `B`
if it is a finite linear combination of `exp(i (k/2) x)` with `|k| ≤ B`. -/
def IsHalfIntTrigPoly (B : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ terms : List (ℂ × ℤ),
    (∀ p ∈ terms, p.2.natAbs ≤ B) ∧
    ∀ x : ℝ, f x = (terms.map fun p => p.1 * Complex.exp (Complex.I * (((p.2 : ℝ) / 2) * x : ℂ))).sum

private lemma isHalfIntTrigPoly_const (B : ℕ) (a : ℂ) :
    IsHalfIntTrigPoly B (fun _ => a) :=
  ⟨[(a, 0)], fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; simp,
    fun x => by simp⟩

private lemma isHalfIntTrigPoly_mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) {f : ℝ → ℂ}
    (hf : IsHalfIntTrigPoly B₁ f) : IsHalfIntTrigPoly B₂ f := by
  obtain ⟨terms, hdeg, heval⟩ := hf
  exact ⟨terms, fun p hp => le_trans (hdeg p hp) h, heval⟩

private lemma isHalfIntTrigPoly_add {B : ℕ} {f g : ℝ → ℂ}
    (hf : IsHalfIntTrigPoly B f) (hg : IsHalfIntTrigPoly B g) :
    IsHalfIntTrigPoly B (fun x => f x + g x) := by
  obtain ⟨t₁, h₁, e₁⟩ := hf
  obtain ⟨t₂, h₂, e₂⟩ := hg
  refine ⟨t₁ ++ t₂, ?_, fun x => ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h₁ p hp
    · exact h₂ p hp
  · dsimp only
    rw [List.map_append, List.sum_append, e₁ x, e₂ x]

private lemma isHalfIntTrigPoly_const_mul {B : ℕ} (a : ℂ) {f : ℝ → ℂ}
    (hf : IsHalfIntTrigPoly B f) :
    IsHalfIntTrigPoly B (fun x => a * f x) := by
  obtain ⟨t, ht, he⟩ := hf
  refine ⟨t.map fun p => (a * p.1, p.2), ?_, fun x => ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ht q hq
  · dsimp only
    rw [he x]
    clear ht he
    induction t with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [← ih]
      ring

private lemma isHalfIntTrigPoly_mul {B₁ B₂ : ℕ} {f g : ℝ → ℂ}
    (hf : IsHalfIntTrigPoly B₁ f) (hg : IsHalfIntTrigPoly B₂ g) :
    IsHalfIntTrigPoly (B₁ + B₂) (fun x => f x * g x) := by
  obtain ⟨t₁, h₁, e₁⟩ := hf
  obtain ⟨t₂, h₂, e₂⟩ := hg
  refine ⟨t₁.flatMap fun p₁ => t₂.map fun p₂ => (p₁.1 * p₂.1, p₁.2 + p₂.2), ?_, fun x => ?_⟩
  · intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨p₁, hp₁, hp₂⟩ := hp
    rw [List.mem_map] at hp₂
    obtain ⟨p₂, hp₂', rfl⟩ := hp₂
    exact le_trans (Int.natAbs_add_le p₁.2 p₂.2) (Nat.add_le_add (h₁ p₁ hp₁) (h₂ p₂ hp₂'))
  · dsimp only
    rw [e₁ x, e₂ x]
    clear h₁ e₁ h₂ e₂
    induction t₁ with
    | nil => simp
    | cons p₁ rest₁ ih₁ =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul]
      rw [← ih₁]
      congr 1
      clear ih₁
      induction t₂ with
      | nil => simp
      | cons p₂ rest₂ ih₂ =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [← ih₂]
        congr 1
        rw [mul_mul_mul_comm, ← Complex.exp_add]
        congr 2; push_cast; ring

private lemma isHalfIntTrigPoly_conj {B : ℕ} {f : ℝ → ℂ} (hf : IsHalfIntTrigPoly B f) :
    IsHalfIntTrigPoly B (fun x => starRingEnd ℂ (f x)) := by
  obtain ⟨t, ht, he⟩ := hf
  refine ⟨t.map fun p => (starRingEnd ℂ p.1, -p.2), ?_, fun x => ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simpa [Int.natAbs_neg] using ht q hq
  · dsimp only
    rw [he x]
    clear ht he
    induction t with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, map_add, map_mul]
      rw [← ih]
      congr 2
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast; ring

private lemma isHalfIntTrigPoly_exp_half (θ : ℝ) (k : ℤ) :
    IsHalfIntTrigPoly k.natAbs (fun x => Complex.exp (Complex.I * (((θ + (k : ℝ) * x) / 2 : ℝ) : ℂ))) := by
  refine ⟨[(Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)), k)],
    fun p hp => by simp only [List.mem_singleton] at hp; rw [hp], fun x => ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma isHalfIntTrigPoly_cos_half (θ : ℝ) (k : ℤ) :
    IsHalfIntTrigPoly k.natAbs (fun x => (Real.cos ((θ + (k : ℝ) * x) / 2) : ℂ)) := by
  have h1 := isHalfIntTrigPoly_const_mul (1 / 2 : ℂ) (isHalfIntTrigPoly_exp_half θ k)
  have h2 := isHalfIntTrigPoly_const_mul (1 / 2 : ℂ)
    (isHalfIntTrigPoly_mono (B₁ := (-k).natAbs) (B₂ := k.natAbs) (by simp)
      (isHalfIntTrigPoly_exp_half (-θ) (-k)))
  have hadd := isHalfIntTrigPoly_add h1 h2
  convert hadd using 1
  funext x
  set u : ℝ := (θ + (k : ℝ) * x) / 2
  have hp : Complex.exp (Complex.I * (u : ℂ)) = (Real.cos u : ℂ) + Complex.I * (Real.sin u : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hm : Complex.exp (Complex.I * (((-θ + ((-k : ℤ) : ℝ) * x) / 2 : ℝ) : ℂ)) =
      (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ) := by
    have harg : Complex.I * (((-θ + ((-k : ℤ) : ℝ) * x) / 2 : ℝ) : ℂ) = ((-u : ℝ) : ℂ) * Complex.I := by
      simp only [u]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hp, hm]
  ring

private lemma isHalfIntTrigPoly_sin_half (θ : ℝ) (k : ℤ) :
    IsHalfIntTrigPoly k.natAbs (fun x => (Real.sin ((θ + (k : ℝ) * x) / 2) : ℂ)) := by
  have h1 := isHalfIntTrigPoly_const_mul (-(Complex.I / 2)) (isHalfIntTrigPoly_exp_half θ k)
  have h2 := isHalfIntTrigPoly_const_mul (Complex.I / 2)
    (isHalfIntTrigPoly_mono (B₁ := (-k).natAbs) (B₂ := k.natAbs) (by simp)
      (isHalfIntTrigPoly_exp_half (-θ) (-k)))
  have hadd := isHalfIntTrigPoly_add h1 h2
  convert hadd using 1
  funext x
  set u : ℝ := (θ + (k : ℝ) * x) / 2
  have hp : Complex.exp (Complex.I * (u : ℂ)) = (Real.cos u : ℂ) + Complex.I * (Real.sin u : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hm : Complex.exp (Complex.I * (((-θ + ((-k : ℤ) : ℝ) * x) / 2 : ℝ) : ℂ)) =
      (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ) := by
    have harg : Complex.I * (((-θ + ((-k : ℤ) : ℝ) * x) / 2 : ℝ) : ℂ) = ((-u : ℝ) : ℂ) * Complex.I := by
      simp only [u]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hp, hm]
  linear_combination (Real.sin u : ℂ) * Complex.I_sq

private lemma isHalfIntTrigPoly_su2Euler {Ω : ℕ} (θ : Fin 3 → ℝ) (w : Fin 3 → ℤ)
    (hw : (w 0).natAbs + (w 1).natAbs + (w 2).natAbs ≤ Ω) (i j : Fin 2) :
    IsHalfIntTrigPoly Ω (fun x =>
      su2Euler (θ 0 + (w 0 : ℝ) * x) (θ 1 + (w 1 : ℝ) * x) (θ 2 + (w 2 : ℝ) * x) i j) := by
  have hb_add : (w 0).natAbs + (w 1 + w 2).natAbs ≤ Ω :=
    le_trans (Nat.add_le_add_left (Int.natAbs_add_le _ _) _) (by omega)
  have hb_sub : (w 0).natAbs + (w 1 - w 2).natAbs ≤ Ω :=
    le_trans (Nat.add_le_add_left (Int.natAbs_sub_le _ _) _) (by omega)
  have hb_neg_add : (w 0).natAbs + (-(w 1 + w 2)).natAbs ≤ Ω := by
    rw [Int.natAbs_neg]; exact hb_add
  have hb_neg_sub : (w 0).natAbs + (-(w 1 - w 2)).natAbs ≤ Ω := by
    rw [Int.natAbs_neg]; exact hb_sub
  fin_cases i <;> fin_cases j
  · refine isHalfIntTrigPoly_mono hb_add ?_
    have h := isHalfIntTrigPoly_mul (isHalfIntTrigPoly_cos_half (θ 0) (w 0))
      (isHalfIntTrigPoly_exp_half (θ 1 + θ 2) (w 1 + w 2))
    convert h using 1; funext x
    simp only [su2Euler, Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero]
    congr 2; push_cast; ring
  · refine isHalfIntTrigPoly_mono hb_neg_sub ?_
    have h := isHalfIntTrigPoly_const_mul (-1 : ℂ) (isHalfIntTrigPoly_mul
      (isHalfIntTrigPoly_sin_half (θ 0) (w 0))
      (isHalfIntTrigPoly_exp_half (-(θ 1 - θ 2)) (-(w 1 - w 2))))
    convert h using 1; funext x
    simp only [su2Euler, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, one_mul]
    congr 2; congr 1; push_cast; ring
  · refine isHalfIntTrigPoly_mono hb_sub ?_
    have h := isHalfIntTrigPoly_mul (isHalfIntTrigPoly_sin_half (θ 0) (w 0))
      (isHalfIntTrigPoly_exp_half (θ 1 - θ 2) (w 1 - w 2))
    convert h using 1; funext x
    simp only [su2Euler, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 2; push_cast; ring
  · refine isHalfIntTrigPoly_mono hb_neg_add ?_
    have h := isHalfIntTrigPoly_mul (isHalfIntTrigPoly_cos_half (θ 0) (w 0))
      (isHalfIntTrigPoly_exp_half (-(θ 1 + θ 2)) (-(w 1 + w 2)))
    convert h using 1; funext x
    simp only [su2Euler, Matrix.of_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 2; push_cast; ring

private lemma isHalfIntTrigPoly_reuploadCircuit {Ω : ℕ} :
    ∀ (N : ℕ) (θ : Fin N → Fin 3 → ℝ) (w : Fin N → Fin 3 → ℤ),
      (∀ k : Fin N, (w k 0).natAbs + (w k 1).natAbs + (w k 2).natAbs ≤ Ω) →
      ∀ i j : Fin 2,
        IsHalfIntTrigPoly (Ω * N) (fun x =>
          reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x) i j)
  | 0, _, _, _, i, j => by
      simp only [reuploadCircuit, mul_zero]
      exact isHalfIntTrigPoly_const 0 _
  | N + 1, θ, w, hw, i, j => by
      simp only [reuploadCircuit, Matrix.mul_apply, Fin.sum_univ_two]
      have h0 := isHalfIntTrigPoly_mul
        (isHalfIntTrigPoly_su2Euler (θ (Fin.last N)) (w (Fin.last N)) (hw (Fin.last N)) i 0)
        (isHalfIntTrigPoly_reuploadCircuit N (fun k => θ k.castSucc) (fun k => w k.castSucc)
          (fun k => hw k.castSucc) 0 j)
      have h1 := isHalfIntTrigPoly_mul
        (isHalfIntTrigPoly_su2Euler (θ (Fin.last N)) (w (Fin.last N)) (hw (Fin.last N)) i 1)
        (isHalfIntTrigPoly_reuploadCircuit N (fun k => θ k.castSucc) (fun k => w k.castSucc)
          (fun k => hw k.castSucc) 1 j)
      have hadd := isHalfIntTrigPoly_add h0 h1
      have hdeg : Ω + Ω * N = Ω * (N + 1) := by ring
      rwa [hdeg] at hadd

private lemma integral_exp_half_int_four_pi (n : ℤ) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..(4 * Real.pi), Complex.exp (Complex.I * (((n : ℝ) / 2) * x : ℂ)) = 0 := by
  have hc : Complex.I * ((n : ℂ) / 2) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr hn) (by norm_num))
  have hfun : (fun x : ℝ => Complex.exp (Complex.I * (((n : ℝ) / 2) * x : ℂ))) =
      fun x : ℝ => Complex.exp ((Complex.I * ((n : ℂ) / 2)) * (x : ℂ)) := by
    funext x; congr 1; push_cast; ring
  rw [hfun, integral_exp_mul_complex hc]
  have h4pi : Complex.I * ((n : ℂ) / 2) * ((4 * Real.pi : ℝ) : ℂ) =
      (n : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h4pi, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  simp

private lemma integral_isHalfIntTrigPoly_mul_cos_eq_zero {B K : ℕ} (hBK : B < 2 * K)
    {f : ℝ → ℂ} (hf : IsHalfIntTrigPoly B f) :
    ∫ x in (0 : ℝ)..(4 * Real.pi), f x * (Real.cos ((K : ℝ) * x) : ℂ) = 0 := by
  obtain ⟨terms, hdeg, heval⟩ := hf
  have hfun : (fun x : ℝ => f x * (Real.cos ((K : ℝ) * x) : ℂ)) =
      fun x : ℝ => (terms.map fun p =>
        (p.1 / 2) * Complex.exp (Complex.I * ((((p.2 + 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)) +
        (p.1 / 2) * Complex.exp (Complex.I * ((((p.2 - 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ))).sum := by
    funext x
    rw [heval x]
    have hcos : (Real.cos ((K : ℝ) * x) : ℂ) =
        (Complex.exp (Complex.I * (((K : ℝ) * x : ℝ) : ℂ)) +
         Complex.exp (-Complex.I * (((K : ℝ) * x : ℝ) : ℂ))) / 2 := by
      have hp : Complex.exp (Complex.I * (((K : ℝ) * x : ℝ) : ℂ)) =
          (Real.cos ((K : ℝ) * x) : ℂ) + Complex.I * (Real.sin ((K : ℝ) * x) : ℂ) := by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      have hm : Complex.exp (-Complex.I * (((K : ℝ) * x : ℝ) : ℂ)) =
          (Real.cos ((K : ℝ) * x) : ℂ) - Complex.I * (Real.sin ((K : ℝ) * x) : ℂ) := by
        have h1 : -Complex.I * (((K : ℝ) * x : ℝ) : ℂ) = ((-((K : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]; push_cast; ring
      rw [hp, hm]; ring
    clear hdeg heval
    induction terms with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      rw [ih]
      congr 1
      have hexp1 : Complex.exp (Complex.I * (((p.2 : ℝ) / 2) * x : ℂ)) *
          Complex.exp (Complex.I * (((K : ℝ) * x : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((((p.2 + 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (Complex.I * (((p.2 : ℝ) / 2) * x : ℂ)) *
          Complex.exp (-Complex.I * (((K : ℝ) * x : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((((p.2 - 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hcos]
      linear_combination (p.1 / 2) * hexp1 + (p.1 / 2) * hexp2
  rw [hfun]
  clear heval hfun
  have hcont_list : ∀ l : List (ℂ × ℤ), Continuous (fun x : ℝ =>
      (l.map fun q =>
        (q.1 / 2) * Complex.exp (Complex.I * ((((q.2 + 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)) +
        (q.1 / 2) * Complex.exp (Complex.I * ((((q.2 - 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ))).sum) := by
    intro l
    induction l with
    | nil => simp; exact continuous_const
    | cons q r ihr =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : Continuous (fun x : ℝ =>
          (q.1 / 2) * Complex.exp (Complex.I * ((((q.2 + 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
      have h2 : Continuous (fun x : ℝ =>
          (q.1 / 2) * Complex.exp (Complex.I * ((((q.2 - 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
      exact (h1.add h2).add ihr
  induction terms with
  | nil => simp
  | cons p rest ih =>
    have hp_deg := hdeg p (List.mem_cons_self ..)
    have hp_add_ne : p.2 + 2 * (K : ℤ) ≠ 0 := by omega
    have hp_sub_ne : p.2 - 2 * (K : ℤ) ≠ 0 := by omega
    have hi_add : IntervalIntegrable (fun x : ℝ =>
        (p.1 / 2) * Complex.exp (Complex.I * ((((p.2 + 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)))
        MeasureTheory.volume 0 (4 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    have hi_sub : IntervalIntegrable (fun x : ℝ =>
        (p.1 / 2) * Complex.exp (Complex.I * ((((p.2 - 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)))
        MeasureTheory.volume 0 (4 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    have hi_pair : IntervalIntegrable (fun x : ℝ =>
        (p.1 / 2) * Complex.exp (Complex.I * ((((p.2 + 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)) +
        (p.1 / 2) * Complex.exp (Complex.I * ((((p.2 - 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)))
        MeasureTheory.volume 0 (4 * Real.pi) := hi_add.add hi_sub
    have hi_rest : IntervalIntegrable (fun x : ℝ =>
        (rest.map fun q =>
          (q.1 / 2) * Complex.exp (Complex.I * ((((q.2 + 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ)) +
          (q.1 / 2) * Complex.exp (Complex.I * ((((q.2 - 2 * (K : ℤ) : ℤ) : ℝ) / 2) * x : ℂ))).sum)
        MeasureTheory.volume 0 (4 * Real.pi) := (hcont_list rest).intervalIntegrable _ _
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add hi_pair hi_rest,
      intervalIntegral.integral_add hi_add hi_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_half_int_four_pi _ hp_add_ne,
      integral_exp_half_int_four_pi _ hp_sub_ne,
      ih (fun q hq => hdeg q (List.mem_cons_of_mem _ hq))]
    simp

/-- **Theorem 6 (Fourier-Spectrum / Trigonometric-Degree Depth Lower Bound)**:
Consider any `N`-layer single-qubit `su2Euler` data-reuploading circuit with scalar input `x : ℝ`,
biases `θ : Fin N → Fin 3 → ℝ`, and integer frequency weights `w : Fin N → Fin 3 → ℤ` bounded
per layer by `|w k 0| + |w k 1| + |w k 2| ≤ Ω` (covering single-slot unit-weight encoding `Ω = 1`
and 3-slot unit-weight Eq. (1) encoding `Ω = 3`). Let
`h(x) = α * pureFidelity ((reuploadCircuit N (fun k c => θ k c + w k c * x)).mulVec ψ₀) ψL + β`
be any affine-weighted fidelity readout, and let `f(x) = A * cos(K * x) + B` be a harmonic target
of integer frequency `K : ℕ`. Then:
1. **Exact `L²` lower bound**: whenever `Ω * N < K`,
   `∫ x in 0..(4 * π), (h x - f x) ^ 2 ≥ 2 * π * A ^ 2`;
2. **Depth lower bound**: if `A ≠ 0` and `∀ x ∈ [0, 4π], |h x - f x| < |A| / √2`, then
   necessarily **`K ≤ Ω * N`** (in particular, for standard unit-weight single-slot data
   re-uploading `Ω = 1`, approximating `f(x) = (1 + cos(K x)) / 2` to uniform error `< 1 / (2 √2)`
   requires circuit depth **`N ≥ K`**!). -/
theorem fourier_spectrum_depth_lower_bound
    (N Ω K : ℕ) (θ : Fin N → Fin 3 → ℝ) (w : Fin N → Fin 3 → ℤ)
    (hw : ∀ k : Fin N, (w k 0).natAbs + (w k 1).natAbs + (w k 2).natAbs ≤ Ω)
    (ψ₀ ψL : Fin 2 → ℂ) (α β A B : ℝ) :
    let h : ℝ → ℝ := fun x =>
      α * pureFidelity ((reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x)).mulVec ψ₀) ψL + β
    let f : ℝ → ℝ := fun x => A * Real.cos ((K : ℝ) * x) + B
    (Ω * N < K → 2 * Real.pi * A ^ 2 ≤ ∫ x in (0 : ℝ)..(4 * Real.pi), (h x - f x) ^ 2) ∧
    (A ≠ 0 → (∀ x ∈ Set.Icc (0 : ℝ) (4 * Real.pi), |h x - f x| < |A| / Real.sqrt 2) → K ≤ Ω * N) := by
  intro h f
  have hamp : IsHalfIntTrigPoly (Ω * N) (fun x =>
      star ψL ⬝ᵥ (reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x)).mulVec ψ₀) := by
    have hentry := isHalfIntTrigPoly_reuploadCircuit N θ w hw
    have hrew : (fun x => star ψL ⬝ᵥ (reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x)).mulVec ψ₀) =
        fun x =>
          (star (ψL 0) * ψ₀ 0) * reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x) 0 0 +
          (star (ψL 0) * ψ₀ 1) * reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x) 0 1 +
          ((star (ψL 1) * ψ₀ 0) * reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x) 1 0 +
           (star (ψL 1) * ψ₀ 1) * reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x) 1 1) := by
      funext x
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hrew]
    exact isHalfIntTrigPoly_add
      (isHalfIntTrigPoly_add
        (isHalfIntTrigPoly_const_mul _ (hentry 0 0))
        (isHalfIntTrigPoly_const_mul _ (hentry 0 1)))
      (isHalfIntTrigPoly_add
        (isHalfIntTrigPoly_const_mul _ (hentry 1 0))
        (isHalfIntTrigPoly_const_mul _ (hentry 1 1)))
  have hh_poly : IsHalfIntTrigPoly (2 * Ω * N) (fun x => ((h x - B : ℝ) : ℂ)) := by
    have hF_poly : IsHalfIntTrigPoly (Ω * N + Ω * N)
        (fun x => ((pureFidelity ((reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x)).mulVec ψ₀) ψL : ℝ) : ℂ)) := by
      have hmul := isHalfIntTrigPoly_mul hamp (isHalfIntTrigPoly_conj hamp)
      convert hmul using 1
      funext x
      unfold pureFidelity
      have hconj : star ((reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x)).mulVec ψ₀) ⬝ᵥ ψL =
          starRingEnd ℂ (star ψL ⬝ᵥ (reuploadCircuit N (fun k c => θ k c + (w k c : ℝ) * x)).mulVec ψ₀) := by
        simp [dotProduct, Fin.sum_univ_two, mul_comm]
      rw [hconj, Complex.norm_conj, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [show Ω * N + Ω * N = 2 * Ω * N by ring] at hF_poly
    have hlin := isHalfIntTrigPoly_add
      (isHalfIntTrigPoly_const_mul (α : ℂ) hF_poly)
      (isHalfIntTrigPoly_const (2 * Ω * N) ((β - B : ℝ) : ℂ))
    convert hlin using 1
    funext x; simp only [h]; push_cast; ring
  have hh_cont : Continuous h := by
    obtain ⟨terms, _, heval⟩ := hh_poly
    have hcont_terms : ∀ l : List (ℂ × ℤ), Continuous (fun x : ℝ =>
        (l.map fun p => p.1 * Complex.exp (Complex.I * (((p.2 : ℝ) / 2) * x : ℂ))).sum) := by
      intro l
      induction l with
      | nil => simp; exact continuous_const
      | cons p rest ihr =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))).add ihr
    have hC_cont : Continuous (fun x : ℝ => ((h x - B : ℝ) : ℂ)) := by
      have hfun : (fun x : ℝ => ((h x - B : ℝ) : ℂ)) =
          fun x : ℝ => (terms.map fun p =>
            p.1 * Complex.exp (Complex.I * (((p.2 : ℝ) / 2) * x : ℂ))).sum := funext heval
      rw [hfun]; exact hcont_terms terms
    have hR_cont : Continuous (fun x : ℝ => h x - B) := by
      convert Complex.continuous_re.comp hC_cont using 1
      funext x; simp
    convert hR_cont.add (continuous_const (y := B)) using 1
    funext x; simp only [Pi.add_apply]; ring
  have hL2 : Ω * N < K → 2 * Real.pi * A ^ 2 ≤ ∫ x in (0 : ℝ)..(4 * Real.pi), (h x - f x) ^ 2 := by
    intro hlt
    have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hlt
    have horth_C := integral_isHalfIntTrigPoly_mul_cos_eq_zero (by nlinarith : 2 * Ω * N < 2 * K) hh_poly
    have horth_R : ∫ x in (0 : ℝ)..(4 * Real.pi), (h x - B) * Real.cos ((K : ℝ) * x) = 0 := by
      have h1 : (∫ x in (0 : ℝ)..(4 * Real.pi), ((h x - B : ℝ) : ℂ) * (Real.cos ((K : ℝ) * x) : ℂ)) =
          ((∫ x in (0 : ℝ)..(4 * Real.pi), (h x - B) * Real.cos ((K : ℝ) * x) : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_mul]
        exact intervalIntegral.integral_ofReal
      rw [h1] at horth_C
      exact Complex.ofReal_eq_zero.mp horth_C
    have hcos_sq : ∫ x in (0 : ℝ)..(4 * Real.pi), Real.cos ((K : ℝ) * x) ^ 2 = 2 * Real.pi := by
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u => Real.cos u ^ 2) hK_ne (a := 0) (b := 4 * Real.pi)
      rw [mul_zero, integral_cos_sq, smul_eq_mul] at hcomp
      have hsin4 : Real.sin ((K : ℝ) * (4 * Real.pi)) = 0 := by
        have : (K : ℝ) * (4 * Real.pi) = ((4 * K : ℕ) : ℝ) * Real.pi := by push_cast; ring
        rw [this]; exact Real.sin_nat_mul_pi (4 * K)
      rw [hsin4, Real.sin_zero] at hcomp
      have hsimp : ((K : ℝ))⁻¹ * ((Real.cos ((K : ℝ) * (4 * Real.pi)) * 0 - Real.cos 0 * 0 +
          (K : ℝ) * (4 * Real.pi) - 0) / 2) = 2 * Real.pi := by
        field_simp [hK_ne]; ring
      linarith
    have hcos_cont : Continuous (fun x => Real.cos ((K : ℝ) * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hexp : ∀ x, (h x - f x) ^ 2 =
        (h x - B) ^ 2 + (-2 * A) * ((h x - B) * Real.cos ((K : ℝ) * x)) +
        A ^ 2 * Real.cos ((K : ℝ) * x) ^ 2 := by
      intro x; simp only [f]; ring
    simp_rw [hexp]
    have hi1 : IntervalIntegrable (fun x => (h x - B) ^ 2) MeasureTheory.volume 0 (4 * Real.pi) :=
      ((hh_cont.sub continuous_const).pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => (-2 * A) * ((h x - B) * Real.cos ((K : ℝ) * x)))
        MeasureTheory.volume 0 (4 * Real.pi) :=
      (continuous_const.mul ((hh_cont.sub continuous_const).mul hcos_cont)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun x => A ^ 2 * Real.cos ((K : ℝ) * x) ^ 2)
        MeasureTheory.volume 0 (4 * Real.pi) :=
      (continuous_const.mul (hcos_cont.pow 2)).intervalIntegrable _ _
    have hi12 : IntervalIntegrable (fun x => (h x - B) ^ 2 + (-2 * A) * ((h x - B) * Real.cos ((K : ℝ) * x)))
        MeasureTheory.volume 0 (4 * Real.pi) := hi1.add hi2
    rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      horth_R, hcos_sq, mul_zero, add_zero]
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(4 * Real.pi), (h x - B) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) (fun x _ => sq_nonneg _)
    linarith
  refine ⟨hL2, ?_⟩
  intro hA hlt_unif
  by_contra hnot
  push Not at hnot
  have hge := hL2 hnot
  have hcont_diff : Continuous (fun x => (h x - f x) ^ 2) := by
    have hf_c : Continuous f :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        continuous_const
    exact (hh_cont.sub hf_c).pow 2
  have hne : (Set.Icc (0 : ℝ) (4 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨x_max, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_diff.continuousOn
  have hmax_lt : (h x_max - f x_max) ^ 2 < A ^ 2 / 2 := by
    have hlt1 := hlt_unif x_max hx_mem
    have hsq : |h x_max - f x_max| ^ 2 < (|A| / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hlt1 (abs_nonneg _) (by norm_num)
    rw [sq_abs, div_pow, sq_abs, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hint_le : ∫ x in (0 : ℝ)..(4 * Real.pi), (h x - f x) ^ 2 ≤
      (4 * Real.pi) * (h x_max - f x_max) ^ 2 := by
    have hi_diff : IntervalIntegrable (fun x => (h x - f x) ^ 2)
        MeasureTheory.volume 0 (4 * Real.pi) := hcont_diff.intervalIntegrable _ _
    have hi_const : IntervalIntegrable (fun _ : ℝ => (h x_max - f x_max) ^ 2)
        MeasureTheory.volume 0 (4 * Real.pi) := continuous_const.intervalIntegrable _ _
    have h1 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      hi_diff hi_const (fun x hx => hx_max hx)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hlt_int : (4 * Real.pi) * (h x_max - f x_max) ^ 2 < 2 * Real.pi * A ^ 2 := by
    nlinarith [Real.pi_pos]
  linarith

/-! ============================================================================
    PART 2: ARBITRARY Q-QUBIT N-LAYER ALTERNATING CZ + LOCAL SU(2) CLASSIFIERS
    ============================================================================ -/

/-! ## Section 2.1: General `Q`-Qubit Tensor Layers & Alternating Even/Odd CZ Layers (`circuit.c008`) -/

/-- General `Q`-qubit tensor product of single-qubit operators `⨂_{q=0}^{Q-1} U_q` on the
`2^Q`-dimensional computational basis `Fin Q → Fin 2`. -/
def tensorQGate (Q : ℕ) (U : Fin Q → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  Matrix.of fun b c => ∏ q : Fin Q, U q (b q) (c q)

/-- General `Q`-qubit product state `⨂_{q=0}^{Q-1} |ψ_q⟩` on `Fin Q → Fin 2`. -/
def tensorProductState (Q : ℕ) (ψ : Fin Q → Fin 2 → ℂ) : (Fin Q → Fin 2) → ℂ :=
  fun b => ∏ q : Fin Q, ψ q (b q)

/-- Single-qubit gate `V` acting on qubit `q₀` of a `Q`-qubit register (identity on all `q ≠ q₀`). -/
def singleQubitGate (Q : ℕ) (q₀ : Fin Q) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  tensorQGate Q (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q₀ V)

/-- Local `SU(2)` data-reuploading layer `⨂_{q=0}^{Q-1} U(φ_q)` on `Q` qubits. -/
noncomputable def localReuploadLayer (Q : ℕ) (φ : Fin Q → Fin 3 → ℝ) :
    Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  tensorQGate Q (fun q => su2Euler (φ q 0) (φ q 1) (φ q 2))

/-- Coordinatewise affine local `SU(2)` data-reuploading layer `⨂_{q=0}^{Q-1} U(θ_q + w_q ⊙ x)`
on `Q` qubits (Eq. 5 generalized to `Q` qubits). -/
noncomputable def localAffineReuploadLayer (Q : ℕ)
    (θ w : Fin Q → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  localReuploadLayer Q (fun q c => θ q c + w q c * x c)

/-- Single two-qubit `CZ_{p, q}` gate acting on qubits `p, q : Fin Q`. -/
def czPairGate (Q : ℕ) (p q : Fin Q) : Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  Matrix.diagonal fun b => if b p = 1 ∧ b q = 1 then (-1 : ℂ) else 1

/-- Parallel `CZ` layer applying `CZ_{p, q}` across all pairs `(p, q) ∈ pairs`. -/
def czLayerOfPairs (Q : ℕ) (pairs : List (Fin Q × Fin Q)) :
    Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  Matrix.diagonal fun b =>
    (pairs.map fun pq => if b pq.1 = 1 ∧ b pq.2 = 1 then (-1 : ℂ) else (1 : ℂ)).prod

/-- Even-pair indices `(2k, 2k + 1)` for `k = 0, ..., ⌊Q/2⌋ - 1` (`Q / 2` pairs). -/
def evenCZPairs (Q : ℕ) : List (Fin Q × Fin Q) :=
  (List.finRange (Q / 2)).map fun k =>
    (⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩)

/-- Cyclic odd-pair indices `((2k + 1) % Q, (2k + 2) % Q)` for `k = 0, ..., ⌊Q/2⌋ - 1`
(`Q / 2` pairs for `Q ≥ 2`; matches Fig. 4b at `Q = 2` and Fig. 5b `(2)-(3), (1)-(4)` at `Q = 4`). -/
def oddCZPairsCyclic (Q : ℕ) : List (Fin Q × Fin Q) :=
  if hQ : 2 ≤ Q then
    (List.finRange (Q / 2)).map fun k =>
      (⟨(2 * k.1 + 1) % Q, Nat.mod_lt _ (by omega)⟩,
       ⟨(2 * k.1 + 2) % Q, Nat.mod_lt _ (by omega)⟩)
  else []

/-- Open-chain odd-pair indices `(2k + 1, 2k + 2)` for `k = 0, ..., ⌊(Q-1)/2⌋ - 1`
(`(Q - 1) / 2` pairs, nearest-neighbor without wrap-around). -/
def oddCZPairsOpen (Q : ℕ) : List (Fin Q × Fin Q) :=
  (List.finRange ((Q - 1) / 2)).map fun k =>
    (⟨2 * k.1 + 1, by omega⟩, ⟨2 * k.1 + 2, by omega⟩)

/-- Even-pair parallel `CZ` layer `∏_{2k+1 < Q} CZ_{2k, 2k+1}` on `Q` qubits. -/
def czEvenLayer (Q : ℕ) : Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  czLayerOfPairs Q (evenCZPairs Q)

/-- Cyclic odd-pair parallel `CZ` layer on `Q` qubits (matching Figs. 4b & 5b). -/
def czOddLayerCyclic (Q : ℕ) : Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  czLayerOfPairs Q (oddCZPairsCyclic Q)

/-- Open-chain odd-pair parallel `CZ` layer `∏_{2k+2 < Q} CZ_{2k+1, 2k+2}` on `Q` qubits. -/
def czOddLayerOpen (Q : ℕ) : Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  czLayerOfPairs Q (oddCZPairsOpen Q)

/-- Entangling layer applied after local layer `step` (0-indexed): even-pair `CZ` on even
`step`, odd-pair `CZ` (cyclic or open-chain) on odd `step`. -/
def entanglingLayer (Q : ℕ) (cyclic : Bool) (step : ℕ) :
    Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ :=
  if step % 2 = 0 then czEvenLayer Q
  else if cyclic then czOddLayerCyclic Q else czOddLayerOpen Q

/-- Full `Q`-qubit `N`-layer data-reuploading classifier (Sec. 4 & Figs. 4–5):
applies `N` parallel local `SU(2)` layers interleaved with alternating even/odd `CZ` layers when
`entangling = true`, explicitly omitting the `CZ` layer after the final layer `N`. -/
noncomputable def multiQubitClassifier (Q : ℕ) (entangling cyclic : Bool) :
    (N : ℕ) → (Fin N → Fin Q → Fin 3 → ℝ) → Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ
  | 0, _ => 1
  | 1, φ => localReuploadLayer Q (φ 0)
  | N + 2, φ =>
      localReuploadLayer Q (φ (Fin.last (N + 1))) *
      (if entangling then entanglingLayer Q cyclic N else 1) *
      multiQubitClassifier Q entangling cyclic (N + 1) (fun i => φ i.castSucc)

private lemma tensorQGate_mul (Q : ℕ) (U V : Fin Q → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorQGate Q U * tensorQGate Q V = tensorQGate Q (fun q => U q * V q) := by
  ext b c
  simp only [tensorQGate, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (q : Fin Q) (k : Fin 2) => U q (b q) k * V q k (c q))).symm

private lemma tensorQGate_conjTranspose (Q : ℕ) (U : Fin Q → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorQGate Q U)ᴴ = tensorQGate Q (fun q => (U q)ᴴ) := by
  ext b c
  simp [tensorQGate, Matrix.conjTranspose_apply]

private lemma tensorQGate_one (Q : ℕ) :
    tensorQGate Q (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext b c
  simp only [tensorQGate, Matrix.of_apply, Matrix.one_apply]
  by_cases h : b = c
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨q, hq⟩ : ∃ q : Fin Q, b q ≠ c q := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

private lemma tensorQGate_mem_unitaryGroup (Q : ℕ) (U : Fin Q → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ q : Fin Q, U q ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tensorQGate Q U ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    tensorQGate_conjTranspose, tensorQGate_mul]
  have h1 : (fun q => (U q)ᴴ * U q) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext q; exact Matrix.mem_unitaryGroup_iff'.mp (hU q)
  rw [h1, tensorQGate_one]

private lemma localReuploadLayer_mem_unitaryGroup (Q : ℕ) (φ : Fin Q → Fin 3 → ℝ) :
    localReuploadLayer Q φ ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ :=
  tensorQGate_mem_unitaryGroup Q _ (fun _ => su2Euler_mem_unitaryGroup _ _ _)

private lemma tensorQGate_mulVec_product (Q : ℕ)
    (U : Fin Q → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin Q → Fin 2 → ℂ) :
    (tensorQGate Q U).mulVec (tensorProductState Q ψ) =
      tensorProductState Q (fun q => (U q).mulVec (ψ q)) := by
  ext b
  simp only [tensorQGate, tensorProductState, Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (q : Fin Q) (k : Fin 2) => U q (b q) k * ψ q k)).symm

private lemma czLayerOfPairs_eq_prod (Q : ℕ) (pairs : List (Fin Q × Fin Q)) :
    czLayerOfPairs Q pairs = (pairs.map fun pq => czPairGate Q pq.1 pq.2).prod := by
  induction pairs with
  | nil =>
    ext b c
    by_cases h : b = c <;> simp [czLayerOfPairs, h]
  | cons pq rest ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    unfold czLayerOfPairs czPairGate
    rw [Matrix.diagonal_mul_diagonal]
    rfl

private lemma czLayerOfPairs_props (Q : ℕ) (pairs : List (Fin Q × Fin Q)) :
    (czLayerOfPairs Q pairs)ᴴ = czLayerOfPairs Q pairs ∧
    czLayerOfPairs Q pairs * czLayerOfPairs Q pairs = 1 ∧
    czLayerOfPairs Q pairs ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
  have hentry_pm : ∀ (b : Fin Q → Fin 2) (l : List (Fin Q × Fin Q)),
      (l.map fun pq => if b pq.1 = 1 ∧ b pq.2 = 1 then (-1 : ℂ) else 1).prod = 1 ∨
      (l.map fun pq => if b pq.1 = 1 ∧ b pq.2 = 1 then (-1 : ℂ) else 1).prod = -1 := by
    intro b l
    induction l with
    | nil => left; simp
    | cons pq rest ih =>
      simp only [List.map_cons, List.prod_cons]
      rcases ih with h | h <;> by_cases hc : b pq.1 = 1 ∧ b pq.2 = 1 <;> simp [hc, h]
  have hherm : (czLayerOfPairs Q pairs)ᴴ = czLayerOfPairs Q pairs := by
    ext b c
    by_cases h : b = c
    · subst h
      simp only [czLayerOfPairs, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      rcases hentry_pm b pairs with hp | hp <;> simp [hp]
    · simp [czLayerOfPairs, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hinv : czLayerOfPairs Q pairs * czLayerOfPairs Q pairs = 1 := by
    unfold czLayerOfPairs
    rw [Matrix.diagonal_mul_diagonal]
    ext b c
    by_cases h : b = c
    · subst h
      simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]
      rcases hentry_pm b pairs with hp | hp <;> simp [hp]
    · simp [h]
  have hunit : czLayerOfPairs Q pairs ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hherm, hinv]
  exact ⟨hherm, hinv, hunit⟩

/-- **Theorem 7 (Hermiticity, Involution, Unitarity & Factorization of General `Q`-Qubit CZ Layers)**:
For every `Q : ℕ`, `czEvenLayer Q`, `czOddLayerCyclic Q`, and `czOddLayerOpen Q` are all Hermitian
involutions (`Mᴴ = M`, `M * M = 1`, hence unitary in `U(2^Q)`) and equal the ordered products of
their constituent pairwise two-qubit `CZ` gates. -/
theorem czLayer_unitary_and_involution (Q : ℕ) :
    ((czEvenLayer Q)ᴴ = czEvenLayer Q ∧ czEvenLayer Q * czEvenLayer Q = 1 ∧
      czEvenLayer Q ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ ∧
      czEvenLayer Q = ((evenCZPairs Q).map fun pq => czPairGate Q pq.1 pq.2).prod) ∧
    ((czOddLayerCyclic Q)ᴴ = czOddLayerCyclic Q ∧ czOddLayerCyclic Q * czOddLayerCyclic Q = 1 ∧
      czOddLayerCyclic Q ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ ∧
      czOddLayerCyclic Q = ((oddCZPairsCyclic Q).map fun pq => czPairGate Q pq.1 pq.2).prod) ∧
    ((czOddLayerOpen Q)ᴴ = czOddLayerOpen Q ∧ czOddLayerOpen Q * czOddLayerOpen Q = 1 ∧
      czOddLayerOpen Q ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ ∧
      czOddLayerOpen Q = ((oddCZPairsOpen Q).map fun pq => czPairGate Q pq.1 pq.2).prod) := by
  have he := czLayerOfPairs_props Q (evenCZPairs Q)
  have hoc := czLayerOfPairs_props Q (oddCZPairsCyclic Q)
  have hoo := czLayerOfPairs_props Q (oddCZPairsOpen Q)
  exact ⟨⟨he.1, he.2.1, he.2.2, czLayerOfPairs_eq_prod Q (evenCZPairs Q)⟩,
         ⟨hoc.1, hoc.2.1, hoc.2.2, czLayerOfPairs_eq_prod Q (oddCZPairsCyclic Q)⟩,
         ⟨hoo.1, hoo.2.1, hoo.2.2, czLayerOfPairs_eq_prod Q (oddCZPairsOpen Q)⟩⟩

private lemma entanglingLayer_mem_unitaryGroup (Q : ℕ) (cyclic : Bool) (step : ℕ) :
    entanglingLayer Q cyclic step ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
  unfold entanglingLayer
  split_ifs
  · exact (czLayer_unitary_and_involution Q).1.2.2.1
  · exact (czLayer_unitary_and_involution Q).2.1.2.2.1
  · exact (czLayer_unitary_and_involution Q).2.2.2.2.1

private lemma localReuploadLayer_isolate_qubit (Q : ℕ) (q₀ : Fin Q) (φ : Fin Q → Fin 3 → ℝ) :
    ∃ R_loc : Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ,
      R_loc ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ ∧
      ∀ v : Fin 3 → ℝ,
        localReuploadLayer Q (Function.update φ q₀ v) =
          singleQubitGate Q q₀ (su2Euler (v 0) (v 1) (v 2)) * R_loc := by
  let U_rest : Fin Q → Matrix (Fin 2) (Fin 2) ℂ :=
    Function.update (fun q => su2Euler (φ q 0) (φ q 1) (φ q 2)) q₀ 1
  refine ⟨tensorQGate Q U_rest, tensorQGate_mem_unitaryGroup Q U_rest fun q => ?_, fun v => ?_⟩
  · by_cases hq : q = q₀
    · subst hq; simp [U_rest]
    · simp [U_rest, Function.update_of_ne hq, su2Euler_mem_unitaryGroup]
  · unfold localReuploadLayer singleQubitGate
    rw [tensorQGate_mul]
    congr 1; funext q
    by_cases hq : q = q₀
    · subst hq; simp [U_rest]
    · simp [U_rest, Function.update_of_ne hq]

/-- **Theorem 8 (Unitarity and Exact Layer-and-Qubit Isolation of General `Q`-Qubit Classifiers)**:
For arbitrary qubit count `Q`, layer count `N`, entangling flag, boundary mode (`cyclic`), and
parameter tensor `φ : Fin N → Fin Q → Fin 3 → ℝ`:
1. `multiQubitClassifier Q entangling cyclic N φ` is unitary in `U(2^Q)`;
2. For any layer `k : Fin N` and any qubit `q₀ : Fin Q`, there exist fixed unitaries
   `L, R ∈ U(2^Q)` (independent of `v : Fin 3 → ℝ`) isolating gate `(k, q₀)` as
   `L * singleQubitGate Q q₀ (su2Euler (v 0) (v 1) (v 2)) * R`. -/
theorem multiQubitClassifier_unitary_and_split (Q : ℕ) (entangling cyclic : Bool) (N : ℕ)
    (φ : Fin N → Fin Q → Fin 3 → ℝ) :
    multiQubitClassifier Q entangling cyclic N φ ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ ∧
    ∀ (k : Fin N) (q₀ : Fin Q),
      ∃ L R : Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ,
        L ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ ∧
        R ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ ∧
        ∀ v : Fin 3 → ℝ,
          multiQubitClassifier Q entangling cyclic N
              (Function.update φ k (Function.update (φ k) q₀ v)) =
            L * singleQubitGate Q q₀ (su2Euler (v 0) (v 1) (v 2)) * R := by
  have hunit : ∀ (M : ℕ) (ψ : Fin M → Fin Q → Fin 3 → ℝ),
      multiQubitClassifier Q entangling cyclic M ψ ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
    intro M
    induction M with
    | zero => intro _; exact Submonoid.one_mem _
    | succ M ih =>
      cases M with
      | zero => intro ψ; exact localReuploadLayer_mem_unitaryGroup Q (ψ 0)
      | succ M' =>
        intro ψ
        simp only [multiQubitClassifier]
        have hE : (if entangling then entanglingLayer Q cyclic M' else 1) ∈
            Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
          cases entangling
          · simp
          · simpa using entanglingLayer_mem_unitaryGroup Q cyclic M'
        exact Submonoid.mul_mem _
          (Submonoid.mul_mem _ (localReuploadLayer_mem_unitaryGroup Q _) hE)
          (ih (fun i => ψ i.castSucc))
  refine ⟨hunit N φ, ?_⟩
  induction N with
  | zero => intro k; exact Fin.elim0 k
  | succ N ih =>
    cases N with
    | zero =>
      intro k q₀
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      obtain ⟨R_loc, hR_loc, hiso⟩ := localReuploadLayer_isolate_qubit Q q₀ (φ 0)
      refine ⟨1, R_loc, Submonoid.one_mem _, hR_loc, fun v => ?_⟩
      simp only [multiQubitClassifier, Function.update_self, one_mul]
      exact hiso v
    | succ N' =>
      intro k q₀
      refine Fin.lastCases ?_ ?_ k
      · obtain ⟨R_loc, hR_loc, hiso⟩ := localReuploadLayer_isolate_qubit Q q₀ (φ (Fin.last (N' + 1)))
        let E := if entangling then entanglingLayer Q cyclic N' else 1
        have hE : E ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
          simp only [E]
          cases entangling
          · simp
          · simpa using entanglingLayer_mem_unitaryGroup Q cyclic N'
        let tail := multiQubitClassifier Q entangling cyclic (N' + 1) (fun i => φ i.castSucc)
        have htail : tail ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := hunit (N' + 1) _
        refine ⟨1, R_loc * E * tail, Submonoid.one_mem _,
          Submonoid.mul_mem _ (Submonoid.mul_mem _ hR_loc hE) htail, fun v => ?_⟩
        simp only [multiQubitClassifier, Function.update_self, one_mul]
        have hcast : (fun i : Fin (N' + 1) =>
            Function.update φ (Fin.last (N' + 1)) (Function.update (φ (Fin.last (N' + 1))) q₀ v) i.castSucc) =
            fun i => φ i.castSucc := by
          funext i; exact Function.update_of_ne (Fin.castSucc_ne_last i) _ φ
        rw [hcast, hiso v]
        simp only [E, tail, Matrix.mul_assoc]
      · intro j
        obtain ⟨L', R', hL', hR', hsplit⟩ := ih (fun i => φ i.castSucc) j q₀
        let U_top := localReuploadLayer Q (φ (Fin.last (N' + 1)))
        let E := if entangling then entanglingLayer Q cyclic N' else 1
        have hU_top : U_top ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ :=
          localReuploadLayer_mem_unitaryGroup Q _
        have hE : E ∈ Matrix.unitaryGroup (Fin Q → Fin 2) ℂ := by
          simp only [E]
          cases entangling
          · simp
          · simpa using entanglingLayer_mem_unitaryGroup Q cyclic N'
        refine ⟨U_top * E * L', R',
          Submonoid.mul_mem _ (Submonoid.mul_mem _ hU_top hE) hL', hR', fun v => ?_⟩
        simp only [multiQubitClassifier]
        have hlast : Function.update φ j.castSucc (Function.update (φ j.castSucc) q₀ v)
            (Fin.last (N' + 1)) = φ (Fin.last (N' + 1)) :=
          Function.update_of_ne (Fin.castSucc_ne_last j).symm _ φ
        have hcast : (fun i : Fin (N' + 1) =>
            Function.update φ j.castSucc (Function.update (φ j.castSucc) q₀ v) i.castSucc) =
            Function.update (fun i : Fin (N' + 1) => φ i.castSucc) j
              (Function.update ((fun i : Fin (N' + 1) => φ i.castSucc) j) q₀ v) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
            simp [Function.update_of_ne hne, Function.update_of_ne hij]
        rw [hlast, hcast, hsplit v]
        simp only [U_top, E, Matrix.mul_assoc]

/-! ## Section 2.2: Exact Reduction to `Q = 2` and `Q = 4` Circuits (`circuit.c008`) -/

/-- Canonical basis equivalence `(Fin 2 → Fin 2) ≃ Fin 2 × Fin 2`. -/
def equivFin2Prod : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

/-- Canonical basis equivalence `(Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2`. -/
def equivFin4Prod : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun b := (b 0, b 1, b 2, b 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))).symm

private lemma reindex_one {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

/-- **Theorem 9 (Exact Reduction of General `Q`-Qubit Circuits to `Q = 2` and `Q = 4` Layouts)**:
Under the canonical basis equivalences `equivFin2Prod` and `equivFin4Prod`:
1. At `Q = 2`: both `czEvenLayer 2` and `czOddLayerCyclic 2` reindex identically to `czGate`,
   `localReuploadLayer 2 φ` reindexes identically to `tensor2Gate`, and for every `N : ℕ` and
   `entangling : Bool`, `multiQubitClassifier 2 entangling true N φ` reindexes identically to
   `evalTwoQubitClassifier entangling` on the `N` single-qubit Euler layers;
2. At `Q = 4`: `czEvenLayer 4` reindexes identically to `cz4Even` (`CZ_{1,2} ⊗ CZ_{3,4}`) and
   `czOddLayerCyclic 4` reindexes identically to `cz4Odd` (`CZ_{2,3} ⊗ CZ_{1,4}`). -/
theorem multiQubitClassifier_reduction_Q2_Q4 :
    (Matrix.reindex equivFin2Prod equivFin2Prod (czEvenLayer 2) = czGate ∧
     Matrix.reindex equivFin2Prod equivFin2Prod (czOddLayerCyclic 2) = czGate ∧
     ∀ φ : Fin 2 → Fin 3 → ℝ,
       Matrix.reindex equivFin2Prod equivFin2Prod (localReuploadLayer 2 φ) =
         tensor2Gate (su2Euler (φ 0 0) (φ 0 1) (φ 0 2)) (su2Euler (φ 1 0) (φ 1 1) (φ 1 2))) ∧
    (∀ (entangling : Bool) (N : ℕ) (φ : Fin N → Fin 2 → Fin 3 → ℝ),
      Matrix.reindex equivFin2Prod equivFin2Prod (multiQubitClassifier 2 entangling true N φ) =
        evalTwoQubitClassifier entangling
          (List.ofFn fun i : Fin N =>
            (su2Euler (φ i 0 0) (φ i 0 1) (φ i 0 2),
             su2Euler (φ i 1 0) (φ i 1 1) (φ i 1 2)))) ∧
    (Matrix.reindex equivFin4Prod equivFin4Prod (czEvenLayer 4) = cz4Even ∧
     Matrix.reindex equivFin4Prod equivFin4Prod (czOddLayerCyclic 4) = cz4Odd) := by
  have hcz2e : Matrix.reindex equivFin2Prod equivFin2Prod (czEvenLayer 2) = czGate := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.reindex_apply, equivFin2Prod, czEvenLayer, czLayerOfPairs, evenCZPairs,
        czGate, List.finRange]
  have hcz2o : Matrix.reindex equivFin2Prod equivFin2Prod (czOddLayerCyclic 2) = czGate := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.reindex_apply, equivFin2Prod, czOddLayerCyclic, czLayerOfPairs, oddCZPairsCyclic,
        czGate, List.finRange]
  have hloc2 : ∀ φ : Fin 2 → Fin 3 → ℝ,
      Matrix.reindex equivFin2Prod equivFin2Prod (localReuploadLayer 2 φ) =
        tensor2Gate (su2Euler (φ 0 0) (φ 0 1) (φ 0 2)) (su2Euler (φ 1 0) (φ 1 1) (φ 1 2)) := by
    intro φ
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.reindex_apply, equivFin2Prod, localReuploadLayer, tensorQGate, tensor2Gate,
      Fin.prod_univ_two]
  have hcz4e : Matrix.reindex equivFin4Prod equivFin4Prod (czEvenLayer 4) = cz4Even := by
    ext ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    by_cases h : (a1, a2, a3, a4) = (b1, b2, b3, b4)
    · rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;>
        simp [Matrix.reindex_apply, equivFin4Prod, czEvenLayer, czLayerOfPairs, evenCZPairs,
          cz4Even, List.finRange]
    · have hne : equivFin4Prod.symm (a1, a2, a3, a4) ≠ equivFin4Prod.symm (b1, b2, b3, b4) :=
        fun heq => h (equivFin4Prod.symm.injective heq)
      simp [Matrix.reindex_apply, czEvenLayer, czLayerOfPairs, cz4Even, h, hne]
  have hcz4o : Matrix.reindex equivFin4Prod equivFin4Prod (czOddLayerCyclic 4) = cz4Odd := by
    ext ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    by_cases h : (a1, a2, a3, a4) = (b1, b2, b3, b4)
    · rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;>
        simp [Matrix.reindex_apply, equivFin4Prod, czOddLayerCyclic, czLayerOfPairs, oddCZPairsCyclic,
          cz4Odd, List.finRange]
    · have hne : equivFin4Prod.symm (a1, a2, a3, a4) ≠ equivFin4Prod.symm (b1, b2, b3, b4) :=
        fun heq => h (equivFin4Prod.symm.injective heq)
      simp [Matrix.reindex_apply, czOddLayerCyclic, czLayerOfPairs, cz4Odd, h, hne]
  have hent2 : ∀ step : ℕ,
      Matrix.reindex equivFin2Prod equivFin2Prod (entanglingLayer 2 true step) = czGate := by
    intro step
    unfold entanglingLayer
    simp only [↓reduceIte]
    split_ifs
    · exact hcz2e
    · exact hcz2o
  have heval_append_last : ∀ (entangling : Bool)
      (l : List (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ))
      (last : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ),
      l ≠ [] →
      evalTwoQubitClassifier entangling (l ++ [last]) =
        tensor2Gate last.1 last.2 *
          (if entangling then czGate else 1) *
          evalTwoQubitClassifier entangling l := by
    intro entangling l last hl
    induction l with
    | nil => exact absurd rfl hl
    | cons hd tl ih =>
      cases tl with
      | nil =>
        simp only [List.cons_append, List.nil_append, evalTwoQubitClassifier]
        cases entangling <;> simp [Matrix.mul_assoc]
      | cons hd2 tl2 =>
        have hne : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
        have hlhs : evalTwoQubitClassifier entangling (hd :: hd2 :: (tl2 ++ [last])) =
            if entangling then
              evalTwoQubitClassifier entangling (hd2 :: (tl2 ++ [last])) * czGate * tensor2Gate hd.1 hd.2
            else
              evalTwoQubitClassifier entangling (hd2 :: (tl2 ++ [last])) * tensor2Gate hd.1 hd.2 := rfl
        have hrhs : evalTwoQubitClassifier entangling (hd :: hd2 :: tl2) =
            if entangling then
              evalTwoQubitClassifier entangling (hd2 :: tl2) * czGate * tensor2Gate hd.1 hd.2
            else
              evalTwoQubitClassifier entangling (hd2 :: tl2) * tensor2Gate hd.1 hd.2 := rfl
        have hih := ih hne
        simp only [List.cons_append] at hih ⊢
        rw [hlhs, hih, hrhs]
        cases entangling <;> simp [Matrix.mul_assoc]
  refine ⟨⟨hcz2e, hcz2o, hloc2⟩, ?_, ⟨hcz4e, hcz4o⟩⟩
  intro entangling N
  induction N with
  | zero =>
    intro φ
    simp [multiQubitClassifier, evalTwoQubitClassifier]
  | succ N ih =>
    cases N with
    | zero =>
      intro φ
      simp only [multiQubitClassifier, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
        evalTwoQubitClassifier]
      exact hloc2 (φ 0)
    | succ N' =>
      intro φ
      simp only [multiQubitClassifier]
      rw [reindex_mul, reindex_mul, hloc2, ih (fun i => φ i.castSucc)]
      have hE : Matrix.reindex equivFin2Prod equivFin2Prod
          (if entangling then entanglingLayer 2 true N' else 1) =
          if entangling then czGate else 1 := by
        cases entangling
        · simp
        · simp [hent2]
      rw [hE]
      have hofFn_snoc :
          (List.ofFn fun i : Fin (N' + 2) =>
            (su2Euler (φ i 0 0) (φ i 0 1) (φ i 0 2),
             su2Euler (φ i 1 0) (φ i 1 1) (φ i 1 2))) =
          (List.ofFn fun i : Fin (N' + 1) =>
            (su2Euler (φ i.castSucc 0 0) (φ i.castSucc 0 1) (φ i.castSucc 0 2),
             su2Euler (φ i.castSucc 1 0) (φ i.castSucc 1 1) (φ i.castSucc 1 2))) ++
          [(su2Euler (φ (Fin.last (N' + 1)) 0 0) (φ (Fin.last (N' + 1)) 0 1) (φ (Fin.last (N' + 1)) 0 2),
            su2Euler (φ (Fin.last (N' + 1)) 1 0) (φ (Fin.last (N' + 1)) 1 1) (φ (Fin.last (N' + 1)) 1 2))] := by
        rw [List.ofFn_succ']
        simp only [List.concat_eq_append]
      rw [hofFn_snoc, heval_append_last entangling _ _ (by simp [List.ofFn_succ])]

/-! ## Section 2.3: General `Q`-Qubit Reduced-State Fidelity, Decoupling & Cost (`circuit.c008`, `math.c008`) -/

/-- Global pure-state fidelity `F(ψ, ψ_L) = |⟨ψ | ψ_L⟩|²` on `Q` qubits (Sec. 4.1 Strategy 1). -/
noncomputable def multiQubitPureFidelity {Q : ℕ} (ψ ψL : (Fin Q → Fin 2) → ℂ) : ℝ :=
  ‖star ψ ⬝ᵥ ψL‖ ^ 2

/-- Reduced single-qubit density matrix `ρ_q = Tr_{\setminus q}(|ψ⟩⟨ψ|)` of qubit `q : Fin Q`
for a `Q`-qubit state vector `ψ : (Fin Q → Fin 2) → ℂ` (Sec. 4.1 Eq. 22). -/
def reducedDensityQ (Q : ℕ) (q : Fin Q) (ψ : (Fin Q → Fin 2) → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
      ψ (Function.update b q i) * starRingEnd ℂ (ψ (Function.update b q j))

/-- Eq. (22) reduced-state fidelity `F_{c,q} = Re ⟨ψ̃_c | ρ_q | ψ̃_c⟩` on qubit `q` of a `Q`-qubit
pure state `ψ`. -/
noncomputable def reducedFidelityQ (Q : ℕ) (q : Fin Q)
    (ψ : (Fin Q → Fin 2) → ℂ) (ψ_c : Fin 2 → ℂ) : ℝ :=
  reducedFidelity (reducedDensityQ Q q ψ) ψ_c

/-- Multi-qubit global fidelity cost `χ²_f = (1/2) ∑_μ (1 - F(ψ_μ, y_μ))²` (Sec. 4.1 Strategy 1). -/
noncomputable def multiQubitGlobalFidelityCost {M Q : ℕ}
    (ψ label : Fin M → (Fin Q → Fin 2) → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin M, (1 - multiQubitPureFidelity (ψ μ) (label μ)) ^ 2

private lemma reducedFidelityQ_eq_sum_norm_sq (Q : ℕ) (q : Fin Q)
    (ψ : (Fin Q → Fin 2) → ℂ) (ψ_c : Fin 2 → ℂ) :
    reducedFidelityQ Q q ψ ψ_c =
      ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
        ‖∑ i : Fin 2, starRingEnd ℂ (ψ_c i) * ψ (Function.update b q i)‖ ^ 2 := by
  unfold reducedFidelityQ reducedFidelity reducedDensityQ
  simp only [Matrix.of_apply]
  have hre_sum :
      (∑ i : Fin 2, ∑ j : Fin 2,
        starRingEnd ℂ (ψ_c i) *
          (∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
            ψ (Function.update b q i) * starRingEnd ℂ (ψ (Function.update b q j))) * ψ_c j) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
        ((‖∑ i : Fin 2, starRingEnd ℂ (ψ_c i) * ψ (Function.update b q i)‖ ^ 2 : ℝ) : ℂ) := by
    have hswap :
        (∑ i : Fin 2, ∑ j : Fin 2,
          starRingEnd ℂ (ψ_c i) *
            (∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
              ψ (Function.update b q i) * starRingEnd ℂ (ψ (Function.update b q j))) * ψ_c j) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
          ∑ i : Fin 2, ∑ j : Fin 2,
            starRingEnd ℂ (ψ_c i) * (ψ (Function.update b q i) * starRingEnd ℂ (ψ (Function.update b q j))) * ψ_c j := by
      have h1 : ∀ i : Fin 2,
          (∑ j : Fin 2,
            starRingEnd ℂ (ψ_c i) *
              (∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
                ψ (Function.update b q i) * starRingEnd ℂ (ψ (Function.update b q j))) * ψ_c j) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
            ∑ j : Fin 2,
              starRingEnd ℂ (ψ_c i) * (ψ (Function.update b q i) * starRingEnd ℂ (ψ (Function.update b q j))) * ψ_c j := by
        intro i
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hre_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => Complex.ofReal_re _

private lemma multiQubitClassifier_nonentangling_eq_tensor (Q : ℕ) (cyclic : Bool) :
    ∀ (N : ℕ) (φ : Fin N → Fin Q → Fin 3 → ℝ),
      multiQubitClassifier Q false cyclic N φ =
        tensorQGate Q (fun q => reuploadCircuit N (fun k => φ k q))
  | 0, _ => by
      simp only [multiQubitClassifier, reuploadCircuit]
      exact (tensorQGate_one Q).symm
  | 1, φ => by
      simp only [multiQubitClassifier, localReuploadLayer, reuploadCircuit, mul_one]
      rfl
  | N + 2, φ => by
      simp only [multiQubitClassifier, Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [multiQubitClassifier_nonentangling_eq_tensor Q cyclic (N + 1) (fun i => φ i.castSucc)]
      unfold localReuploadLayer
      rw [tensorQGate_mul]
      rfl

/-- **Theorem 10 (General `Q`-Qubit Reduced-State Fidelity, Product & Non-Entangling Decoupling,
and Multi-Qubit Cost Characterization)**:
For arbitrary `Q : ℕ` and any measured qubit `q : Fin Q`:
1. `reducedFidelityQ Q q ψ ψ_c` is nonnegative and equals the exact sum of squared partial-trace
   amplitudes `∑_{b : b q = 0} ‖∑_i conj(ψ_c i) ψ(update b q i)‖²`;
2. **Arbitrary-`Q` Product-State Decoupling (Eq. 22)**: for any product state
   `tensorProductState Q φ` whose non-measured qubits `r ≠ q` are normalized,
   `reducedFidelityQ Q q (tensorProductState Q φ) ψ_c = pureFidelity (φ q) ψ_c`;
3. **Non-Entangling Classifier Decoupling**: applying `multiQubitClassifier Q false cyclic N φ`
   to `|0⟩^{⊗ Q}` gives qubit-`q` reduced fidelity identically equal to the single-qubit `N`-layer
   classifier fidelity `pureFidelity ((reuploadCircuit N (fun k => φ k q)).mulVec ket0) ψ_c`;
4. **Global Multi-Qubit Fidelity Cost**: `multiQubitGlobalFidelityCost ψ label ≥ 0`, vanishing iff
   every sample attains global fidelity `1`. -/
theorem multiQubit_reducedFidelity_decoupling_and_cost :
    (∀ (Q : ℕ) (q : Fin Q) (ψ : (Fin Q → Fin 2) → ℂ) (ψ_c : Fin 2 → ℂ),
      0 ≤ reducedFidelityQ Q q ψ ψ_c ∧
      reducedFidelityQ Q q ψ ψ_c =
        ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
          ‖∑ i : Fin 2, starRingEnd ℂ (ψ_c i) * ψ (Function.update b q i)‖ ^ 2) ∧
    (∀ (Q : ℕ) (q : Fin Q) (φ : Fin Q → Fin 2 → ℂ) (ψ_c : Fin 2 → ℂ),
      (∀ r : Fin Q, r ≠ q → star (φ r) ⬝ᵥ φ r = 1) →
      reducedFidelityQ Q q (tensorProductState Q φ) ψ_c = pureFidelity (φ q) ψ_c) ∧
    (∀ (Q N : ℕ) (cyclic : Bool) (φ : Fin N → Fin Q → Fin 3 → ℝ) (q : Fin Q) (ψ_c : Fin 2 → ℂ),
      reducedFidelityQ Q q
        ((multiQubitClassifier Q false cyclic N φ).mulVec (tensorProductState Q (fun _ => ket0)))
        ψ_c =
      pureFidelity ((reuploadCircuit N (fun k => φ k q)).mulVec ket0) ψ_c) ∧
    (∀ {M Q : ℕ} (ψ label : Fin M → (Fin Q → Fin 2) → ℂ),
      0 ≤ multiQubitGlobalFidelityCost ψ label ∧
      (multiQubitGlobalFidelityCost ψ label = 0 ↔
        ∀ μ : Fin M, multiQubitPureFidelity (ψ μ) (label μ) = 1)) := by
  have hdecouple : ∀ (Q : ℕ) (q : Fin Q) (φ : Fin Q → Fin 2 → ℂ) (ψ_c : Fin 2 → ℂ),
      (∀ r : Fin Q, r ≠ q → star (φ r) ⬝ᵥ φ r = 1) →
      reducedFidelityQ Q q (tensorProductState Q φ) ψ_c = pureFidelity (φ q) ψ_c := by
    intro Q q φ ψ_c hnorm
    rw [reducedFidelityQ_eq_sum_norm_sq]
    have hfactor : ∀ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
        ‖∑ i : Fin 2, starRingEnd ℂ (ψ_c i) * tensorProductState Q φ (Function.update b q i)‖ ^ 2 =
          (∏ r ∈ Finset.univ.erase q, ‖φ r (b r)‖ ^ 2) * pureFidelity (φ q) ψ_c := by
      intro b _
      have hterm : ∀ i : Fin 2,
          tensorProductState Q φ (Function.update b q i) =
            (∏ r ∈ Finset.univ.erase q, φ r (b r)) * φ q i := by
        intro i
        unfold tensorProductState
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q), Function.update_self,
          mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      simp_rw [hterm]
      have hpull : (∑ i : Fin 2, starRingEnd ℂ (ψ_c i) * ((∏ r ∈ Finset.univ.erase q, φ r (b r)) * φ q i)) =
          (∏ r ∈ Finset.univ.erase q, φ r (b r)) * (star ψ_c ⬝ᵥ φ q) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, norm_mul, mul_pow, norm_prod, Finset.prod_pow]
      congr 1
      unfold pureFidelity
      have hsym : star (φ q) ⬝ᵥ ψ_c = starRingEnd ℂ (star ψ_c ⬝ᵥ φ q) := by
        simp [dotProduct, Fin.sum_univ_two, mul_comm]
      rw [hsym, Complex.norm_conj]
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
    have hsum_one :
        ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
          ∏ r ∈ Finset.univ.erase q, ‖φ r (b r)‖ ^ 2 = 1 := by
      -- Extend the sum to all `b : Fin Q → Fin 2` using indicator `if b q = 0 then 1 else 0`
      have hext :
          (∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q = 0),
            ∏ r ∈ Finset.univ.erase q, ‖φ r (b r)‖ ^ 2) =
          ∑ b : Fin Q → Fin 2,
            ∏ r : Fin Q, (if r = q then (if b r = 0 then (1 : ℝ) else 0) else ‖φ r (b r)‖ ^ 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
        simp only [↓reduceIte]
        have hrest :
            ∏ r ∈ Finset.univ.erase q,
              (if r = q then (if b r = 0 then (1 : ℝ) else 0) else ‖φ r (b r)‖ ^ 2) =
            ∏ r ∈ Finset.univ.erase q, ‖φ r (b r)‖ ^ 2 :=
          Finset.prod_congr rfl fun r hr => by simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]
        rw [hrest]
        by_cases hbq : b q = 0 <;> simp [hbq]
      rw [hext, ← Fintype.prod_sum
        (fun (r : Fin Q) (bit : Fin 2) => if r = q then (if bit = 0 then (1 : ℝ) else 0) else ‖φ r bit‖ ^ 2)]
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hrq : r = q
      · subst hrq; simp
      · simp only [hrq, ↓reduceIte]
        have hn := congrArg Complex.re (hnorm r hrq)
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
          Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hn
        simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linarith
    rw [hsum_one, one_mul]
  refine ⟨fun Q q ψ ψ_c => ⟨?_, reducedFidelityQ_eq_sum_norm_sq Q q ψ ψ_c⟩,
    hdecouple, ?_, ?_⟩
  · rw [reducedFidelityQ_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro Q N cyclic φ q ψ_c
    rw [multiQubitClassifier_nonentangling_eq_tensor, tensorQGate_mulVec_product]
    refine hdecouple Q q _ ψ_c fun r _ => ?_
    rw [unitary_dotProduct (reuploadCircuit_mem_unitaryGroup N _), ket0_norm]
  · intro M Q ψ label
    unfold multiQubitGlobalFidelityCost
    have hnn : 0 ≤ ∑ μ : Fin M, (1 - multiQubitPureFidelity (ψ μ) (label μ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨mul_nonneg (by norm_num) hnn, ?_⟩
    constructor
    · intro h μ
      have hsum0 : ∑ ν : Fin M, (1 - multiQubitPureFidelity (ψ ν) (label ν)) ^ 2 = 0 := by linarith
      have hμ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 μ
        (Finset.mem_univ μ)
      linarith [sq_eq_zero_iff.mp hμ]
    · intro h
      have hsum0 : ∑ ν : Fin M, (1 - multiQubitPureFidelity (ψ ν) (label ν)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun ν _ => by rw [h ν]; ring
      rw [hsum0, mul_zero]

/-! ## Section 2.4: Exact Parameter-Shift Rule for Arbitrary `Q`-Qubit Entangling Circuits -/

private lemma singleQubitGate_linear_comb (Q : ℕ) (q₀ : Fin Q) (a b : ℂ)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitGate Q q₀ (a • U + b • V) =
      a • singleQubitGate Q q₀ U + b • singleQubitGate Q q₀ V := by
  ext r s
  simp only [singleQubitGate, tensorQGate, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
  simp only [Function.update_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have heq : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      ∏ q ∈ Finset.univ.erase q₀,
        Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q₀ W q (r q) (s q) =
      ∏ q ∈ Finset.univ.erase q₀, (1 : Matrix (Fin 2) (Fin 2) ℂ) (r q) (s q) := fun W =>
    Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [heq (a • U + b • V), heq U, heq V]
  ring

private lemma hasDerivAt_singleQubitGate_entry (Q : ℕ) (q₀ : Fin Q)
    (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (V' : Matrix (Fin 2) (Fin 2) ℂ) (t₀ : ℝ)
    (hV : ∀ i j : Fin 2, HasDerivAt (fun t => V t i j) (V' i j) t₀)
    (r s : Fin Q → Fin 2) :
    HasDerivAt (fun t => singleQubitGate Q q₀ (V t) r s) (singleQubitGate Q q₀ V' r s) t₀ := by
  have hfun : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      singleQubitGate Q q₀ W r s =
        W (r q₀) (s q₀) * ∏ q ∈ Finset.univ.erase q₀, (1 : Matrix (Fin 2) (Fin 2) ℂ) (r q) (s q) := by
    intro W
    simp only [singleQubitGate, tensorQGate, Matrix.of_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  simp_rw [hfun]
  exact (hV (r q₀) (s q₀)).mul_const _

private lemma hasDerivAt_norm_sq_linear_su2
    (amp : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (hlin : ∀ (a b : ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ), amp (a • U + b • V) = a * amp U + b * amp V)
    (hderiv : ∀ (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (V' : Matrix (Fin 2) (Fin 2) ℂ) (t₀ : ℝ),
      (∀ i j : Fin 2, HasDerivAt (fun t => V t i j) (V' i j) t₀) →
      HasDerivAt (fun t => amp (V t)) (amp V') t₀)
    (c : Fin 3) (v : Fin 3 → ℝ) :
    HasDerivAt
      (fun t => ‖amp (su2Euler (Function.update v c t 0)
                               (Function.update v c t 1)
                               (Function.update v c t 2))‖ ^ 2)
      ((1 / 2 : ℝ) *
        (‖amp (su2Euler (Function.update v c (v c + Real.pi / 2) 0)
                        (Function.update v c (v c + Real.pi / 2) 1)
                        (Function.update v c (v c + Real.pi / 2) 2))‖ ^ 2 -
         ‖amp (su2Euler (Function.update v c (v c - Real.pi / 2) 0)
                        (Function.update v c (v c - Real.pi / 2) 1)
                        (Function.update v c (v c - Real.pi / 2) 2))‖ ^ 2))
      (v c) := by
  have hps_alg : ∀ z zπ : ℂ,
      (star z * zπ).re =
        (1 / 2 : ℝ) * (‖((Real.cos (Real.pi / 4) : ℝ) : ℂ) * z +
                        ((Real.sin (Real.pi / 4) : ℝ) : ℂ) * zπ‖ ^ 2 -
                       ‖((Real.cos (-(Real.pi / 4)) : ℝ) : ℂ) * z +
                        ((Real.sin (-(Real.pi / 4)) : ℝ) : ℂ) * zπ‖ ^ 2) := by
    intro z zπ
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [hsq]
  have hnorm_deriv : ∀ {z : ℝ → ℂ} {z' : ℂ} {t₀ : ℝ}, HasDerivAt z z' t₀ →
      HasDerivAt (fun t => ‖z t‖ ^ 2) (2 * (star (z t₀) * z').re) t₀ := by
    intro z z' t₀ hz
    have hre : HasDerivAt (fun t => (z t).re) z'.re t₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hz
    have him : HasDerivAt (fun t => (z t).im) z'.im t₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hz
    have hsq : HasDerivAt (fun t => (z t).re * (z t).re + (z t).im * (z t).im)
        (2 * (z t₀).re * z'.re + 2 * (z t₀).im * z'.im) t₀ := by
      convert (hre.mul hre).add (him.mul him) using 1; ring
    have hnorm : (fun t => ‖z t‖ ^ 2) = (fun t => (z t).re * (z t).re + (z t).im * (z t).im) := by
      funext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hnorm]
    convert hsq using 1
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hamp_smul : ∀ (a : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ), amp (a • U) = a * amp U := by
    intro a U; simpa using hlin a 0 U 0
  have hfinish : ∀ (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (Vπ : Matrix (Fin 2) (Fin 2) ℂ) (t₀ : ℝ),
      (∀ i j : Fin 2, HasDerivAt (fun t => V t i j) ((1 / 2 : ℂ) * Vπ i j) t₀) →
      V (t₀ + Real.pi / 2) =
        ((Real.cos (Real.pi / 4) : ℝ) : ℂ) • V t₀ + ((Real.sin (Real.pi / 4) : ℝ) : ℂ) • Vπ →
      V (t₀ - Real.pi / 2) =
        ((Real.cos (-(Real.pi / 4)) : ℝ) : ℂ) • V t₀ + ((Real.sin (-(Real.pi / 4)) : ℝ) : ℂ) • Vπ →
      HasDerivAt (fun t => ‖amp (V t)‖ ^ 2)
        ((1 / 2 : ℝ) * (‖amp (V (t₀ + Real.pi / 2))‖ ^ 2 - ‖amp (V (t₀ - Real.pi / 2))‖ ^ 2)) t₀ := by
    intro V Vπ t₀ hVd hVp hVm
    have hz := hderiv V ((1 / 2 : ℂ) • Vπ) t₀ hVd
    have hf := hnorm_deriv hz
    convert hf using 1
    rw [hVp, hVm, hlin, hlin, hamp_smul]
    have hre : 2 * (star (amp (V t₀)) * ((1 / 2 : ℂ) * amp Vπ)).re =
        (star (amp (V t₀)) * amp Vπ).re := by
      have hmul : star (amp (V t₀)) * ((1 / 2 : ℂ) * amp Vπ) =
          ((1 / 2 : ℝ) : ℂ) * (star (amp (V t₀)) * amp Vπ) := by push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]; ring
    rw [hre]
    exact (hps_alg _ _).symm
  have hp : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hm : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  fin_cases c
  · simpa [Function.update] using hfinish (fun t => su2Euler t (v 1) (v 2))
      (su2Euler (v 0 + Real.pi) (v 1) (v 2)) (v 0)
      (fun i j => hasDerivAt_su2Euler_phi1 (v 0) (v 1) (v 2) i j)
      (by simpa [hp] using su2Euler_shift_phi1 (v 0) (v 1) (v 2) (Real.pi / 2))
      (by simpa [sub_eq_add_neg, hm] using su2Euler_shift_phi1 (v 0) (v 1) (v 2) (-(Real.pi / 2)))
  · simpa [Function.update] using hfinish (fun t => su2Euler (v 0) t (v 2))
      (su2Euler (v 0) (v 1 + Real.pi) (v 2)) (v 1)
      (fun i j => hasDerivAt_su2Euler_phi2 (v 0) (v 1) (v 2) i j)
      (by simpa [hp] using su2Euler_shift_phi2 (v 0) (v 1) (v 2) (Real.pi / 2))
      (by simpa [sub_eq_add_neg, hm] using su2Euler_shift_phi2 (v 0) (v 1) (v 2) (-(Real.pi / 2)))
  · simpa [Function.update] using hfinish (fun t => su2Euler (v 0) (v 1) t)
      (su2Euler (v 0) (v 1) (v 2 + Real.pi)) (v 2)
      (fun i j => hasDerivAt_su2Euler_phi3 (v 0) (v 1) (v 2) i j)
      (by simpa [hp] using su2Euler_shift_phi3 (v 0) (v 1) (v 2) (Real.pi / 2))
      (by simpa [sub_eq_add_neg, hm] using su2Euler_shift_phi3 (v 0) (v 1) (v 2) (-(Real.pi / 2)))

private lemma multiQubit_amp_linear_and_deriv (Q : ℕ) (q₀ : Fin Q)
    (L R : Matrix (Fin Q → Fin 2) (Fin Q → Fin 2) ℂ)
    (ψ₀ ψL : (Fin Q → Fin 2) → ℂ) :
    let amp : Matrix (Fin 2) (Fin 2) ℂ → ℂ :=
      fun V => star ψL ⬝ᵥ (L * singleQubitGate Q q₀ V * R).mulVec ψ₀
    (∀ (a b : ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ), amp (a • U + b • V) = a * amp U + b * amp V) ∧
    (∀ (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (V' : Matrix (Fin 2) (Fin 2) ℂ) (t₀ : ℝ),
      (∀ i j : Fin 2, HasDerivAt (fun t => V t i j) (V' i j) t₀) →
      HasDerivAt (fun t => amp (V t)) (amp V') t₀) := by
  intro amp
  refine ⟨fun a b U V => ?_, fun V V' t₀ hV => ?_⟩
  · simp only [amp, singleQubitGate_linear_comb, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  · have hexp : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
        amp W = ∑ r : Fin Q → Fin 2, ∑ s : Fin Q → Fin 2,
          ((∑ p : Fin Q → Fin 2, star (ψL p) * L p r) * (∑ u : Fin Q → Fin 2, R s u * ψ₀ u)) *
            singleQubitGate Q q₀ W r s := by
      intro W
      simp only [amp, dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.star_apply]
      calc
        ∑ p : Fin Q → Fin 2, star (ψL p) *
            ∑ u : Fin Q → Fin 2,
              (∑ s : Fin Q → Fin 2, (∑ r : Fin Q → Fin 2, L p r * singleQubitGate Q q₀ W r s) * R s u) *
                ψ₀ u
          = ∑ p : Fin Q → Fin 2, ∑ u : Fin Q → Fin 2, ∑ s : Fin Q → Fin 2, ∑ r : Fin Q → Fin 2,
              star (ψL p) * L p r * (R s u * ψ₀ u) * singleQubitGate Q q₀ W r s := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin Q → Fin 2, ∑ s : Fin Q → Fin 2,
              ((∑ p : Fin Q → Fin 2, star (ψL p) * L p r) * (∑ u : Fin Q → Fin 2, R s u * ψ₀ u)) *
                singleQubitGate Q q₀ W r s := by
            let F : (Fin Q → Fin 2) → (Fin Q → Fin 2) → (Fin Q → Fin 2) → (Fin Q → Fin 2) → ℂ :=
              fun p u s r => star (ψL p) * L p r * (R s u * ψ₀ u) * singleQubitGate Q q₀ W r s
            have hstep1 :
                (∑ p, ∑ u, ∑ s, ∑ r, F p u s r) = ∑ p, ∑ s, ∑ r, ∑ u, F p u s r := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
            have hstep2 :
                (∑ p, ∑ s, ∑ r, ∑ u, F p u s r) = ∑ s, ∑ r, ∑ p, ∑ u, F p u s r := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
            have hstep3 :
                (∑ s, ∑ r, ∑ p, ∑ u, F p u s r) = ∑ r, ∑ s, ∑ p, ∑ u, F p u s r :=
              Finset.sum_comm
            change (∑ p, ∑ u, ∑ s, ∑ r, F p u s r) = _
            rw [hstep1, hstep2, hstep3]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            simp only [F, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
    simp_rw [hexp]
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => ?_
    exact (hasDerivAt_singleQubitGate_entry Q q₀ V V' t₀ hV r s).const_mul _

/-- **Theorem 11 (Exact Parameter-Shift Rule for Arbitrary `Q`-Qubit `N`-Layer Entangling Classifiers)**:
For any `Q`-qubit `N`-layer classifier `multiQubitClassifier Q entangling cyclic N φ` (entangling
or non-entangling, cyclic or open-chain), any layer `k : Fin N`, any qubit `q₀ : Fin Q`, and any
Euler angle `c : Fin 3`, letting `updateAngle t` replace `φ k q₀ c` by `t`:
1. **Global pure-state fidelity (Sec. 4.1 Strategy 1)** satisfies the exact parameter-shift rule:
   `∂_{φ_{k,q₀,c}} F_global = (1/2) (F_global(+π/2) - F_global(-π/2))`;
2. **Reduced single-qubit fidelity (Sec. 4.1 Strategy 2, Eq. 22)** on ANY measured qubit `q : Fin Q`
   satisfies the exact same parameter-shift rule:
   `∂_{φ_{k,q₀,c}} F_{c,q} = (1/2) (F_{c,q}(+π/2) - F_{c,q}(-π/2))`. -/
theorem multiQubitClassifier_parameter_shift
    (Q N : ℕ) (entangling cyclic : Bool) (φ : Fin N → Fin Q → Fin 3 → ℝ)
    (k : Fin N) (q₀ : Fin Q) (c : Fin 3)
    (ψ₀ ψL : (Fin Q → Fin 2) → ℂ) (q_meas : Fin Q) (ψ_c : Fin 2 → ℂ) :
    let upd : ℝ → Fin N → Fin Q → Fin 3 → ℝ :=
      fun t => Function.update φ k (Function.update (φ k) q₀ (Function.update (φ k q₀) c t))
    HasDerivAt
      (fun t => multiQubitPureFidelity
        ((multiQubitClassifier Q entangling cyclic N (upd t)).mulVec ψ₀) ψL)
      ((1 / 2 : ℝ) *
        (multiQubitPureFidelity
          ((multiQubitClassifier Q entangling cyclic N (upd (φ k q₀ c + Real.pi / 2))).mulVec ψ₀) ψL -
         multiQubitPureFidelity
          ((multiQubitClassifier Q entangling cyclic N (upd (φ k q₀ c - Real.pi / 2))).mulVec ψ₀) ψL))
      (φ k q₀ c) ∧
    HasDerivAt
      (fun t => reducedFidelityQ Q q_meas
        ((multiQubitClassifier Q entangling cyclic N (upd t)).mulVec ψ₀) ψ_c)
      ((1 / 2 : ℝ) *
        (reducedFidelityQ Q q_meas
          ((multiQubitClassifier Q entangling cyclic N (upd (φ k q₀ c + Real.pi / 2))).mulVec ψ₀) ψ_c -
         reducedFidelityQ Q q_meas
          ((multiQubitClassifier Q entangling cyclic N (upd (φ k q₀ c - Real.pi / 2))).mulVec ψ₀) ψ_c))
      (φ k q₀ c) := by
  intro upd
  obtain ⟨L, R, _, _, hsplit⟩ :=
    (multiQubitClassifier_unitary_and_split Q entangling cyclic N φ).2 k q₀
  have hrewrite : ∀ t : ℝ,
      multiQubitClassifier Q entangling cyclic N (upd t) =
        L * singleQubitGate Q q₀
          (su2Euler (Function.update (φ k q₀) c t 0)
                    (Function.update (φ k q₀) c t 1)
                    (Function.update (φ k q₀) c t 2)) * R :=
    fun t => hsplit (Function.update (φ k q₀) c t)
  constructor
  · have hF_eq : ∀ t : ℝ,
        multiQubitPureFidelity ((multiQubitClassifier Q entangling cyclic N (upd t)).mulVec ψ₀) ψL =
          ‖star ψL ⬝ᵥ (L * singleQubitGate Q q₀
            (su2Euler (Function.update (φ k q₀) c t 0)
                      (Function.update (φ k q₀) c t 1)
                      (Function.update (φ k q₀) c t 2)) * R).mulVec ψ₀‖ ^ 2 := by
      intro t
      rw [hrewrite t]
      unfold multiQubitPureFidelity
      have hsym : star ((L * singleQubitGate Q q₀
          (su2Euler (Function.update (φ k q₀) c t 0)
                    (Function.update (φ k q₀) c t 1)
                    (Function.update (φ k q₀) c t 2)) * R).mulVec ψ₀) ⬝ᵥ ψL =
          starRingEnd ℂ (star ψL ⬝ᵥ (L * singleQubitGate Q q₀
            (su2Euler (Function.update (φ k q₀) c t 0)
                      (Function.update (φ k q₀) c t 1)
                      (Function.update (φ k q₀) c t 2)) * R).mulVec ψ₀) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hsym, Complex.norm_conj]
    simp_rw [hF_eq]
    obtain ⟨hlin, hder⟩ := multiQubit_amp_linear_and_deriv Q q₀ L R ψ₀ ψL
    exact hasDerivAt_norm_sq_linear_su2
      (fun V => star ψL ⬝ᵥ (L * singleQubitGate Q q₀ V * R).mulVec ψ₀) hlin hder c (φ k q₀)
  · have hRF_eq : ∀ t : ℝ,
        reducedFidelityQ Q q_meas
          ((multiQubitClassifier Q entangling cyclic N (upd t)).mulVec ψ₀) ψ_c =
        ∑ b ∈ Finset.univ.filter (fun b : Fin Q → Fin 2 => b q_meas = 0),
          ‖star (fun r : Fin Q → Fin 2 =>
              if r = Function.update b q_meas 0 then ψ_c 0
              else if r = Function.update b q_meas 1 then ψ_c 1 else 0) ⬝ᵥ
            (L * singleQubitGate Q q₀
              (su2Euler (Function.update (φ k q₀) c t 0)
                        (Function.update (φ k q₀) c t 1)
                        (Function.update (φ k q₀) c t 2)) * R).mulVec ψ₀‖ ^ 2 := by
      intro t
      rw [hrewrite t, reducedFidelityQ_eq_sum_norm_sq]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      set v : (Fin Q → Fin 2) → ℂ := (L * singleQubitGate Q q₀
        (su2Euler (Function.update (φ k q₀) c t 0)
                  (Function.update (φ k q₀) c t 1)
                  (Function.update (φ k q₀) c t 2)) * R).mulVec ψ₀
      set e0 : Fin Q → Fin 2 := Function.update b q_meas 0
      set e1 : Fin Q → Fin 2 := Function.update b q_meas 1
      have hne : e0 ≠ e1 := by
        intro h
        have := congr_fun h q_meas
        simp [e0, e1] at this
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Fin.sum_univ_two]
      have hsum :
          (∑ r : Fin Q → Fin 2,
            starRingEnd ℂ (if r = e0 then ψ_c 0 else if r = e1 then ψ_c 1 else 0) * v r) =
          starRingEnd ℂ (ψ_c 0) * v e0 + starRingEnd ℂ (ψ_c 1) * v e1 := by
        have hsplit0 := Finset.add_sum_erase Finset.univ
          (fun r : Fin Q → Fin 2 =>
            starRingEnd ℂ (if r = e0 then ψ_c 0 else if r = e1 then ψ_c 1 else 0) * v r)
          (Finset.mem_univ e0)
        rw [← hsplit0]
        simp only [↓reduceIte]
        congr 1
        have he1_mem : e1 ∈ Finset.univ.erase e0 :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e1⟩
        rw [Finset.sum_eq_single e1]
        · simp [hne.symm]
        · intro r hr hre1
          have hre0 : r ≠ e0 := Finset.ne_of_mem_erase hr
          simp [hre0, hre1]
        · intro h; exact absurd he1_mem h
      exact hsum.symm
    simp_rw [hRF_eq]
    have hsum_deriv := HasDerivAt.fun_sum
      (u := Finset.univ.filter (fun b : Fin Q → Fin 2 => b q_meas = 0))
      fun b _ => by
        let ψ_b : (Fin Q → Fin 2) → ℂ := fun r =>
          if r = Function.update b q_meas 0 then ψ_c 0
          else if r = Function.update b q_meas 1 then ψ_c 1 else 0
        obtain ⟨hlin, hder⟩ := multiQubit_amp_linear_and_deriv Q q₀ L R ψ₀ ψ_b
        exact hasDerivAt_norm_sq_linear_su2
          (fun V => star ψ_b ⬝ᵥ (L * singleQubitGate Q q₀ V * R).mulVec ψ₀) hlin hder c (φ k q₀)
    convert hsum_deriv using 1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-! ## Section 2.5: Exact `Q`-Qubit `N`-Layer Resource & Gate Accounting (`resource.c008`, `circuit.c008`) -/

/-- General Eq. (6) sublayer parameter count `Q * (3 * ⌈d/3⌉ + d) * N` for `Q` qubits, `N` layers,
and `d`-dimensional data (agrees with §5's `Q * (3 + d) * N` for `1 ≤ d ≤ 3`, and matches §6.3's
`d = 4` counts `Q * 10 * N + 2 = 82, 62, 82` for `(Q, N) = (1, 8), (2, 3), (4, 2)`). -/
def multiQubitSublayerParamCount (Q d N : ℕ) : ℕ :=
  Q * (3 * ((d + 2) / 3) + d) * N

/-- Exact total `CZ` gate count in an `N`-layer `Q`-qubit cyclic alternating classifier (omitting
the final-layer `CZ`): `(N - 1) * (Q / 2)` for `Q ≥ 2`. -/
def multiQubitCZCountCyclic (Q N : ℕ) : ℕ :=
  (List.range (N - 1)).map (fun step =>
    if step % 2 = 0 then (evenCZPairs Q).length else (oddCZPairsCyclic Q).length) |>.sum

/-- Exact total `CZ` gate count in an `N`-layer `Q`-qubit open-chain alternating classifier
(omitting the final-layer `CZ`). -/
def multiQubitCZCountOpen (Q N : ℕ) : ℕ :=
  (List.range (N - 1)).map (fun step =>
    if step % 2 = 0 then (evenCZPairs Q).length else (oddCZPairsOpen Q).length) |>.sum

/-- **Theorem 12 (Exact `Q`-Qubit `N`-Layer Parameter, CZ-Gate, Depth & Gradient Cost Accounting)**:
For arbitrary `Q ≥ 2`, `N ≥ 1`, and `d ≥ 1`:
1. **Pair counts per entangling layer**: `(evenCZPairs Q).length = Q / 2`,
   `(oddCZPairsCyclic Q).length = Q / 2`, and `(oddCZPairsOpen Q).length = (Q - 1) / 2`;
2. **Exact total `CZ` gate counts (omitting final-layer `CZ`)**:
   - Cyclic alternating layout: `multiQubitCZCountCyclic Q N = (N - 1) * (Q / 2)`, reducing
     identically to `czCount2Qubit N = N - 1` at `Q = 2` and `czCount4Qubit N = 2 * (N - 1)` at `Q = 4`;
   - Open-chain alternating layout: `multiQubitCZCountOpen Q N = (N / 2) * (Q / 2) + ((N - 1) / 2) * ((Q - 1) / 2)`;
3. **Exact circuit depth**: `exactCircuitDepth false N = N` (non-entangling) and
   `exactCircuitDepth true N = 2 * N - 1` (entangling without final-layer `CZ`);
4. **Exact parameter counts & Eq. (6) `d > 3` sublayer reconciliation**:
   - For `1 ≤ d ≤ 3`, `multiQubitSublayerParamCount Q d N = multiQubitParamCount Q d N = Q * (3 + d) * N`;
   - For `d = 4` (§6.3 hypersphere), `multiQubitSublayerParamCount 1 4 8 + 2 = 82`,
     `multiQubitSublayerParamCount 2 4 3 + 2 = 62`, and `multiQubitSublayerParamCount 4 4 2 + 2 = 82`;
   - Parameter-shift gradient cost equals `2 * (3 * Q * N) = 6 * Q * N` shifted circuit evaluations
     for the `3 * Q * N` Euler angles (and `2 * P` circuit evaluations for `P` shifted parameters). -/
theorem multiQubit_resource_counts :
    (∀ Q : ℕ, 2 ≤ Q →
      (evenCZPairs Q).length = Q / 2 ∧
      (oddCZPairsCyclic Q).length = Q / 2 ∧
      (oddCZPairsOpen Q).length = (Q - 1) / 2) ∧
    (∀ Q N : ℕ, 2 ≤ Q →
      multiQubitCZCountCyclic Q N = (N - 1) * (Q / 2) ∧
      multiQubitCZCountOpen Q N = (N / 2) * (Q / 2) + ((N - 1) / 2) * ((Q - 1) / 2)) ∧
    (∀ N : ℕ,
      multiQubitCZCountCyclic 2 N = czCount2Qubit N ∧
      multiQubitCZCountCyclic 4 N = czCount4Qubit N) ∧
    (∀ N : ℕ, 1 ≤ N →
      exactCircuitDepth false N = N ∧ exactCircuitDepth true N = 2 * N - 1) ∧
    ((∀ Q d N : ℕ, 1 ≤ d → d ≤ 3 →
        multiQubitSublayerParamCount Q d N = multiQubitParamCount Q d N) ∧
      multiQubitSublayerParamCount 1 4 8 + 2 = 82 ∧
      multiQubitSublayerParamCount 2 4 3 + 2 = 62 ∧
      multiQubitSublayerParamCount 4 4 2 + 2 = 82) := by
  have hlen : ∀ Q : ℕ, 2 ≤ Q →
      (evenCZPairs Q).length = Q / 2 ∧
      (oddCZPairsCyclic Q).length = Q / 2 ∧
      (oddCZPairsOpen Q).length = (Q - 1) / 2 := by
    intro Q hQ
    simp [evenCZPairs, oddCZPairsCyclic, oddCZPairsOpen, hQ, List.length_finRange]
  have hcyc : ∀ Q N : ℕ, 2 ≤ Q → multiQubitCZCountCyclic Q N = (N - 1) * (Q / 2) := by
    intro Q N hQ
    obtain ⟨he, hoc, _⟩ := hlen Q hQ
    unfold multiQubitCZCountCyclic
    have hmap : (List.range (N - 1)).map (fun step =>
        if step % 2 = 0 then (evenCZPairs Q).length else (oddCZPairsCyclic Q).length) =
        List.replicate (N - 1) (Q / 2) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.getElem_map, List.getElem_replicate, he, hoc, ite_self]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hopen : ∀ Q N : ℕ, 2 ≤ Q →
      multiQubitCZCountOpen Q N = (N / 2) * (Q / 2) + ((N - 1) / 2) * ((Q - 1) / 2) := by
    intro Q N hQ
    obtain ⟨he, _, hoo⟩ := hlen Q hQ
    have hsum_range : ∀ M : ℕ,
        ((List.range M).map (fun step => if step % 2 = 0 then Q / 2 else (Q - 1) / 2)).sum =
          ((M + 1) / 2) * (Q / 2) + (M / 2) * ((Q - 1) / 2) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
        by_cases hp : M % 2 = 0
        · simp only [hp, ↓reduceIte]
          have h1 : (M + 1 + 1) / 2 = (M + 1) / 2 + 1 := by omega
          have h2 : (M + 1) / 2 = M / 2 := by omega
          rw [h1, ← h2]; ring
        · simp only [hp, ↓reduceIte]
          have h1 : (M + 1 + 1) / 2 = (M + 1) / 2 := by omega
          have h2 : (M + 1) / 2 = M / 2 + 1 := by omega
          rw [h1, h2]; ring
    unfold multiQubitCZCountOpen
    simp_rw [he, hoo]
    rw [hsum_range (N - 1)]
    cases N with
    | zero => simp
    | succ N' =>
      have h1 : N' + 1 - 1 + 1 = N' + 1 := by omega
      have h2 : N' + 1 - 1 = N' := by omega
      rw [h1, h2]
  refine ⟨hlen, fun Q N hQ => ⟨hcyc Q N hQ, hopen Q N hQ⟩, ?_, ?_, ?_⟩
  · intro N
    rw [hcyc 2 N (by norm_num), hcyc 4 N (by norm_num)]
    unfold czCount2Qubit czCount4Qubit
    omega
  · intro N hN
    exact ⟨by simp [exactCircuitDepth], by simp [exactCircuitDepth, show N ≠ 0 by omega]⟩
  · refine ⟨fun Q d N hd1 hd3 => ?_, by decide, by decide, by decide⟩
    unfold multiQubitSublayerParamCount multiQubitParamCount
    have hdiv : (d + 2) / 3 = 1 := by omega
    rw [hdiv, mul_one]

end QatlibQuantumMachineLearning.Papers.DataReupload19
