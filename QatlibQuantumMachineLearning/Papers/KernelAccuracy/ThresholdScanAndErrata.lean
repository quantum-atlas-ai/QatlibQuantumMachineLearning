module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.MinimumAccuracy
public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotTwoStage
public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.QuantileCoverage

/-!
# Generalized Minimum Accuracy Equivalence, Finite Threshold Scanning, Classical Cost, and Errata

This module supplements `KernelAccuracy` (`arXiv:2512.20588v1`) with:
1. Exact equivalence between Eq. (7) (`max_{1 ≤ i ≤ d} sup_{τ ∈ ℝ} R_i^τ`) and Eq. (10)
   (`sup_{f ∈ F_axis} R(f)`) from Section 2 (`c007`).
2. Exactness of finite threshold scanning over sample projections `{a_i(x_k)}_{k=1}^N`
   from Section 2 (p. 4) and Section 5.1 (p. 8) (`c008`).
3. Classical operation-count complexity bounds `O(N log N)` per axis, `O(4^n N log N)`
   exhaustive, and `O(t N log N)` Monte Carlo from Sections 2, 5.1, and 7 (`c009`).
4. Repaired calibrated two-stage pilot guarantee combining `two_stage_calibrated_guarantee`
   and `two_stage_calibrated_capped_guarantee` (`c010`).
5. Confirmed Lean evidence for three source errata:
   - `e001` (`boundary`): Corollary 1 (p. 7, Eq. (19)) omits `0 < p` (both `p = -1, t = 1`
     non-degenerate witness and `p = 0, t = 0` boundary).
   - `e002` (`counterexample`): Section 5.3 (pp. 8–9) two-stage plug-in pilot rule fails
     its fixed-target `1 - δ` confidence claim even without budget capping (`n = 2, m = 1`).
   - `e003` (`boundary`): Section 2 (p. 4) prose "scanning thresholds between consecutive
     sorted feature values" omits outer threshold intervals (both non-degenerate `N = 2`
     distinct-value witness giving `1/2 < 1` and `N = 1` witness giving `0 < 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.KernelAccuracy

section EquivalenceAndScan

/-- Total number of positive examples (`N_+^{total}`, Eq. (3), `true` encodes `+1`). -/
noncomputable def totalPosCount {S : Type*} [Fintype S] (label : S → Bool) : ℕ :=
  (Finset.univ.filter fun s => label s = true).card

/-- Total number of negative examples (`N_-^{total}`, Eq. (3), `false` encodes `-1`). -/
noncomputable def totalNegCount {S : Type*} [Fintype S] (label : S → Bool) : ℕ :=
  (Finset.univ.filter fun s => label s = false).card

/-- Number of positive examples with feature strictly below `t` on axis `j` (`N_+^τ`, Eq. (4)). -/
noncomputable def belowPosCount {S J : Type*} [Fintype S] (features : S → J → ℝ)
    (label : S → Bool) (j : J) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun s => label s = true ∧ features s j < t).card

/-- Number of negative examples with feature strictly below `t` on axis `j` (`N_-^τ`, Eq. (4)). -/
noncomputable def belowNegCount {S J : Type*} [Fintype S] (features : S → J → ℝ)
    (label : S → Bool) (j : J) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun s => label s = false ∧ features s j < t).card

/-- Explicit count formula for the best empirical accuracy at threshold `t` on axis `j`
allowing a global label flip (`R_i^τ`, Eq. (5)). -/
noncomputable def thresholdCountAccuracy {S J : Type*} [Fintype S] (features : S → J → ℝ)
    (label : S → Bool) (j : J) (t : ℝ) : ℝ :=
  (1 / (Fintype.card S : ℝ)) *
    max ((belowPosCount features label j t : ℝ) +
          ((totalNegCount label : ℝ) - (belowNegCount features label j t : ℝ)))
        ((belowNegCount features label j t : ℝ) +
          ((totalPosCount label : ℝ) - (belowPosCount features label j t : ℝ)))

/-- Hypothesis class `F_axis` of axis-aligned threshold classifiers up to global sign flip
(Eq. (8)). -/
def axisClassifierSet {S J : Type*} (features : S → J → ℝ) : Set (S → Bool) :=
  {f : S → Bool | ∃ (j : J) (t : ℝ) (flip : Bool), f = axisRule features j t flip}

/-- Right-hand side `sup_{f ∈ F_axis} R(f)` of Eq. (10). -/
noncomputable def axisClassSupAccuracy {S J : Type*} [Fintype S] (features : S → J → ℝ)
    (label : S → Bool) : ℝ :=
  sSup ((fun f => empiricalAccuracy label f) '' axisClassifierSet features)

/-- Left-hand side `max_{1 ≤ i ≤ d} sup_{τ ∈ ℝ} R_i^τ` of Eq. (7). -/
noncomputable def generalizedMinCountAccuracy {S J : Type*} [Fintype S] [Fintype J] [Nonempty J]
    (features : S → J → ℝ) (label : S → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j => sSup (Set.range fun t : ℝ => thresholdCountAccuracy features label j t))

private lemma accuracy_le_one_local {S : Type*} [Fintype S] [Nonempty S]
    (label f : S → Bool) : empiricalAccuracy label f ≤ 1 := by
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [empiricalAccuracy, div_le_iff₀ hcard, one_mul]
  calc
    _ ≤ ∑ _s : S, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split <;> norm_num)
    _ = _ := by simp

private lemma empiricalAccuracy_axisRule_true_eq {S J : Type*} [Fintype S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) (t : ℝ) :
    empiricalAccuracy label (axisRule features j t true) =
      (1 / (Fintype.card S : ℝ)) *
        ((belowPosCount features label j t : ℝ) +
          ((totalNegCount label : ℝ) - (belowNegCount features label j t : ℝ))) := by
  have hpoint : ∀ s : S,
      (if axisRule features j t true s = label s then (1 : ℝ) else 0) =
        (if label s = true ∧ features s j < t then (1 : ℝ) else 0) +
          ((if label s = false then (1 : ℝ) else 0) -
            (if label s = false ∧ features s j < t then (1 : ℝ) else 0)) := by
    intro s
    cases label s <;> by_cases hx : features s j < t <;> simp [axisRule, hx]
  have hsum : (∑ s : S, if axisRule features j t true s = label s then (1 : ℝ) else 0) =
      (belowPosCount features label j t : ℝ) +
        ((totalNegCount label : ℝ) - (belowNegCount features label j t : ℝ)) := by
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole]
    rfl
  rw [empiricalAccuracy, hsum]
  ring

private lemma empiricalAccuracy_axisRule_false_eq {S J : Type*} [Fintype S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) (t : ℝ) :
    empiricalAccuracy label (axisRule features j t false) =
      (1 / (Fintype.card S : ℝ)) *
        ((belowNegCount features label j t : ℝ) +
          ((totalPosCount label : ℝ) - (belowPosCount features label j t : ℝ))) := by
  have hpoint : ∀ s : S,
      (if axisRule features j t false s = label s then (1 : ℝ) else 0) =
        (if label s = false ∧ features s j < t then (1 : ℝ) else 0) +
          ((if label s = true then (1 : ℝ) else 0) -
            (if label s = true ∧ features s j < t then (1 : ℝ) else 0)) := by
    intro s
    cases label s <;> by_cases hx : features s j < t <;> simp [axisRule, hx]
  have hsum : (∑ s : S, if axisRule features j t false s = label s then (1 : ℝ) else 0) =
      (belowNegCount features label j t : ℝ) +
        ((totalPosCount label : ℝ) - (belowPosCount features label j t : ℝ)) := by
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole]
    rfl
  rw [empiricalAccuracy, hsum]
  ring

private lemma thresholdCountAccuracy_eq_max {S J : Type*} [Fintype S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) (t : ℝ) :
    thresholdCountAccuracy features label j t =
      max (empiricalAccuracy label (axisRule features j t true))
        (empiricalAccuracy label (axisRule features j t false)) := by
  rw [empiricalAccuracy_axisRule_true_eq, empiricalAccuracy_axisRule_false_eq,
    thresholdCountAccuracy]
  exact mul_max_of_nonneg _ _ (div_nonneg zero_le_one (by simp))

/-- Section 2, Eqs. (3)–(10) equivalence (`c007`): for any nonempty finite binary dataset
and nonempty finite family of real feature axes, the count-based generalized minimum accuracy
`max_{1 ≤ i ≤ d} sup_{τ ∈ ℝ} R_i^τ` (Eq. (7)) equals `sup_{f ∈ F_axis} R(f)` (Eq. (10))
and equals `minAxisAccuracy`. -/
theorem generalized_min_accuracy_eq_axis_sup {S J : Type*} [Fintype S] [Nonempty S]
    [Fintype J] [Nonempty J] (features : S → J → ℝ) (label : S → Bool) :
    generalizedMinCountAccuracy features label = axisClassSupAccuracy features label ∧
      axisClassSupAccuracy features label = minAxisAccuracy features label := by
  have hA_bdd : ∀ j : J,
      BddAbove (Set.range fun t : ℝ => thresholdCountAccuracy features label j t) := by
    intro j
    refine ⟨1, ?_⟩
    rintro x ⟨t, rfl⟩
    change thresholdCountAccuracy features label j t ≤ 1
    rw [thresholdCountAccuracy_eq_max]
    exact max_le (accuracy_le_one_local label _) (accuracy_le_one_local label _)
  have hB_bdd : BddAbove ((fun f => empiricalAccuracy label f) '' axisClassifierSet features) := by
    refine ⟨1, ?_⟩
    rintro y ⟨f, _, rfl⟩
    exact accuracy_le_one_local label f
  have hB_ne : ((fun f => empiricalAccuracy label f) '' axisClassifierSet features).Nonempty := by
    obtain ⟨j0⟩ := ‹Nonempty J›
    exact ⟨empiricalAccuracy label (axisRule features j0 0 false),
      axisRule features j0 0 false, ⟨j0, 0, false, rfl⟩, rfl⟩
  have h1 : generalizedMinCountAccuracy features label = axisClassSupAccuracy features label := by
    unfold generalizedMinCountAccuracy axisClassSupAccuracy
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      apply csSup_le (Set.range_nonempty _)
      rintro x ⟨t, rfl⟩
      change thresholdCountAccuracy features label j t ≤ _
      rw [thresholdCountAccuracy_eq_max]
      apply max_le
      · exact le_csSup hB_bdd ⟨axisRule features j t true, ⟨j, t, true, rfl⟩, rfl⟩
      · exact le_csSup hB_bdd ⟨axisRule features j t false, ⟨j, t, false, rfl⟩, rfl⟩
    · apply csSup_le hB_ne
      rintro y ⟨f, hf, rfl⟩
      obtain ⟨j, t, flip, rfl⟩ := hf
      have hrange : thresholdCountAccuracy features label j t ≤
          sSup (Set.range fun τ : ℝ => thresholdCountAccuracy features label j τ) :=
        le_csSup (hA_bdd j) ⟨t, rfl⟩
      rw [thresholdCountAccuracy_eq_max] at hrange
      have hsup : sSup (Set.range fun τ : ℝ => thresholdCountAccuracy features label j τ) ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun i => sSup (Set.range fun τ : ℝ => thresholdCountAccuracy features label i τ)) :=
        Finset.le_sup'
          (fun i => sSup (Set.range fun τ : ℝ => thresholdCountAccuracy features label i τ))
          (Finset.mem_univ j)
      cases flip with
      | false => exact (le_max_right _ _).trans (hrange.trans hsup)
      | true => exact (le_max_left _ _).trans (hrange.trans hsup)
  have h2 : axisClassSupAccuracy features label = minAxisAccuracy features label := by
    unfold axisClassSupAccuracy minAxisAccuracy
    congr 1
    ext y
    constructor
    · rintro ⟨f, ⟨j, t, flip, rfl⟩, rfl⟩
      exact ⟨(j, t, flip), rfl⟩
    · rintro ⟨⟨j, t, flip⟩, rfl⟩
      exact ⟨axisRule features j t flip, ⟨j, t, flip, rfl⟩, rfl⟩
  exact ⟨h1, h2⟩

private lemma thresholdCountAccuracy_eq_of_lt_iff {S J : Type*} [Fintype S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) {τ τ' : ℝ}
    (h : ∀ s : S, features s j < τ ↔ features s j < τ') :
    thresholdCountAccuracy features label j τ = thresholdCountAccuracy features label j τ' := by
  have h1 : axisRule features j τ true = axisRule features j τ' true := by
    funext s
    exact decide_eq_decide.mpr (h s)
  have h2 : axisRule features j τ false = axisRule features j τ' false := by
    funext s
    change decide (τ ≤ features s j) = decide (τ' ≤ features s j)
    apply decide_eq_decide.mpr
    rw [← not_lt, ← not_lt]
    exact not_congr (h s)
  rw [thresholdCountAccuracy_eq_max, thresholdCountAccuracy_eq_max, h1, h2]

private lemma exists_sample_threshold_eq {S J : Type*} [Fintype S] [Nonempty S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) (τ : ℝ) :
    ∃ s : S, thresholdCountAccuracy features label j τ =
      thresholdCountAccuracy features label j (features s j) := by
  classical
  obtain ⟨s_min, _, hs_min⟩ :=
    Finset.exists_min_image Finset.univ (fun s => features s j) Finset.univ_nonempty
  have hmin : ∀ s : S, features s_min j ≤ features s j := fun s => hs_min s (Finset.mem_univ s)
  by_cases hbelow : ∃ s : S, features s j < τ
  · by_cases habove : ∃ s : S, τ ≤ features s j
    · have hne : (Finset.univ.filter (fun s => τ ≤ features s j)).Nonempty := by
        obtain ⟨s, hs⟩ := habove
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
      obtain ⟨s0, hs0_mem, hs0_min⟩ := Finset.exists_min_image
        (Finset.univ.filter (fun s => τ ≤ features s j)) (fun s => features s j) hne
      refine ⟨s0, thresholdCountAccuracy_eq_of_lt_iff features label j (fun s => ?_)⟩
      have hs0_tau : τ ≤ features s0 j := (Finset.mem_filter.mp hs0_mem).2
      constructor
      · intro hlt
        exact lt_of_lt_of_le hlt hs0_tau
      · intro hlt
        by_contra hcon
        have hge : τ ≤ features s j := not_lt.mp hcon
        exact (not_lt_of_ge (hs0_min s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hge⟩))) hlt
    · have h1 : axisRule features j τ true = axisRule features j (features s_min j) false := by
        funext s
        change decide (features s j < τ) = decide (features s_min j ≤ features s j)
        apply decide_eq_decide.mpr
        exact ⟨fun _ => hmin s, fun _ => not_le.mp (fun hle => habove ⟨s, hle⟩)⟩
      have h2 : axisRule features j τ false = axisRule features j (features s_min j) true := by
        funext s
        change decide (τ ≤ features s j) = decide (features s j < features s_min j)
        apply decide_eq_decide.mpr
        exact ⟨fun hge => (habove ⟨s, hge⟩).elim, fun hlt => (not_lt_of_ge (hmin s) hlt).elim⟩
      refine ⟨s_min, ?_⟩
      rw [thresholdCountAccuracy_eq_max, thresholdCountAccuracy_eq_max, h1, h2, max_comm]
  · have h1 : axisRule features j τ true = axisRule features j (features s_min j) true := by
      funext s
      change decide (features s j < τ) = decide (features s j < features s_min j)
      apply decide_eq_decide.mpr
      exact ⟨fun hlt => (hbelow ⟨s, hlt⟩).elim, fun hlt => (not_lt_of_ge (hmin s) hlt).elim⟩
    have h2 : axisRule features j τ false = axisRule features j (features s_min j) false := by
      funext s
      change decide (τ ≤ features s j) = decide (features s_min j ≤ features s j)
      apply decide_eq_decide.mpr
      exact ⟨fun _ => hmin s, fun _ => not_lt.mp (fun hlt => hbelow ⟨s, hlt⟩)⟩
    exact ⟨s_min, by rw [thresholdCountAccuracy_eq_max, thresholdCountAccuracy_eq_max, h1, h2]⟩

private lemma range_threshold_eq_samples {S J : Type*} [Fintype S] [Nonempty S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) :
    Set.range (thresholdCountAccuracy features label j) =
      Set.range (fun s : S => thresholdCountAccuracy features label j (features s j)) := by
  ext y
  constructor
  · rintro ⟨τ, rfl⟩
    obtain ⟨s, hs⟩ := exists_sample_threshold_eq features label j τ
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨features s j, rfl⟩

private lemma coordinateAccuracy_eq_csSup_threshold {S J : Type*} [Fintype S] [Nonempty S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) :
    coordinateAccuracy features label j =
      sSup (Set.range (thresholdCountAccuracy features label j)) := by
  have hb1 : BddAbove (Set.range (fun params : ℝ × Bool =>
      empiricalAccuracy label (axisRule features j params.1 params.2))) := by
    refine ⟨1, ?_⟩
    rintro z ⟨⟨t, f⟩, rfl⟩
    exact accuracy_le_one_local label (axisRule features j t f)
  have hb2 : BddAbove (Set.range (thresholdCountAccuracy features label j)) := by
    refine ⟨1, ?_⟩
    rintro z ⟨t, rfl⟩
    rw [thresholdCountAccuracy_eq_max]
    exact max_le (accuracy_le_one_local label _) (accuracy_le_one_local label _)
  unfold coordinateAccuracy
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro y ⟨⟨τ, flip⟩, rfl⟩
    have hle : empiricalAccuracy label (axisRule features j τ flip) ≤
        thresholdCountAccuracy features label j τ := by
      rw [thresholdCountAccuracy_eq_max]
      cases flip with
      | false => exact le_max_right _ _
      | true => exact le_max_left _ _
    exact le_trans hle (le_csSup hb2 ⟨τ, rfl⟩)
  · apply csSup_le (Set.range_nonempty _)
    rintro y ⟨τ, rfl⟩
    rw [thresholdCountAccuracy_eq_max]
    apply max_le
    · exact le_csSup hb1 ⟨(τ, true), rfl⟩
    · exact le_csSup hb1 ⟨(τ, false), rfl⟩

/-- Section 2 (p. 4) and Section 5.1 (p. 8) finite threshold scan exactness (`c008`):
along every axis `j`, `R_j^τ` depends only on the cut `{s : a_j(x_s) < τ}`, takes finitely many
values, and attains `r_j = sup_{τ ∈ ℝ} R_j^τ` on the `N` sample values `{a_j(x_s) : s ∈ S}`;
globally, `R_min` is attained on the finite Cartesian grid `J × S`. -/
theorem finite_threshold_scan_exact {S J : Type*} [Fintype S] [Nonempty S]
    [Fintype J] [Nonempty J] (features : S → J → ℝ) (label : S → Bool) :
    (∀ j : J,
      (∀ τ τ' : ℝ,
        (∀ s : S, features s j < τ ↔ features s j < τ') →
        thresholdCountAccuracy features label j τ =
          thresholdCountAccuracy features label j τ') ∧
      Set.Finite (Set.range (thresholdCountAccuracy features label j)) ∧
      coordinateAccuracy features label j =
        sSup (Set.range (thresholdCountAccuracy features label j)) ∧
      IsGreatest (Set.range (thresholdCountAccuracy features label j))
        (coordinateAccuracy features label j) ∧
      IsGreatest (Set.range fun s : S => thresholdCountAccuracy features label j (features s j))
        (coordinateAccuracy features label j)) ∧
    minAxisAccuracy features label = sSup (Set.range (coordinateAccuracy features label)) ∧
    IsGreatest (Set.range (coordinateAccuracy features label)) (minAxisAccuracy features label) ∧
    IsGreatest
      (Set.range fun p : J × S => thresholdCountAccuracy features label p.1 (features p.2 p.1))
      (minAxisAccuracy features label) := by
  classical
  have hAxis : ∀ j : J,
      (∀ τ τ' : ℝ,
        (∀ s : S, features s j < τ ↔ features s j < τ') →
        thresholdCountAccuracy features label j τ =
          thresholdCountAccuracy features label j τ') ∧
      Set.Finite (Set.range (thresholdCountAccuracy features label j)) ∧
      coordinateAccuracy features label j =
        sSup (Set.range (thresholdCountAccuracy features label j)) ∧
      IsGreatest (Set.range (thresholdCountAccuracy features label j))
        (coordinateAccuracy features label j) ∧
      IsGreatest (Set.range fun s : S => thresholdCountAccuracy features label j (features s j))
        (coordinateAccuracy features label j) := by
    intro j
    have hrange := range_threshold_eq_samples features label j
    have hfinite : Set.Finite (Set.range (thresholdCountAccuracy features label j)) := by
      rw [hrange]
      exact Set.finite_range _
    have hcsup := coordinateAccuracy_eq_csSup_threshold features label j
    obtain ⟨s_max, _, hs_max⟩ := Finset.exists_max_image Finset.univ
      (fun s : S => thresholdCountAccuracy features label j (features s j)) Finset.univ_nonempty
    have hg_s : IsGreatest
        (Set.range fun s : S => thresholdCountAccuracy features label j (features s j))
        (thresholdCountAccuracy features label j (features s_max j)) := by
      refine ⟨⟨s_max, rfl⟩, ?_⟩
      rintro b ⟨s, rfl⟩
      exact hs_max s (Finset.mem_univ s)
    have hg_t : IsGreatest (Set.range (thresholdCountAccuracy features label j))
        (thresholdCountAccuracy features label j (features s_max j)) := by
      rw [hrange]
      exact hg_s
    have hb_t : BddAbove (Set.range (thresholdCountAccuracy features label j)) := by
      refine ⟨1, ?_⟩
      rintro z ⟨t, rfl⟩
      rw [thresholdCountAccuracy_eq_max]
      exact max_le (accuracy_le_one_local label _) (accuracy_le_one_local label _)
    have hM_csSup : thresholdCountAccuracy features label j (features s_max j) =
        sSup (Set.range (thresholdCountAccuracy features label j)) := by
      apply le_antisymm
      · exact le_csSup hb_t ⟨features s_max j, rfl⟩
      · apply csSup_le (Set.range_nonempty _)
        rintro b hb
        exact hg_t.2 hb
    have hcoordM : coordinateAccuracy features label j =
        thresholdCountAccuracy features label j (features s_max j) := hcsup.trans hM_csSup.symm
    refine ⟨fun τ τ' h => thresholdCountAccuracy_eq_of_lt_iff features label j h,
      hfinite, hcsup, ?_, ?_⟩
    · rw [hcoordM]; exact hg_t
    · rw [hcoordM]; exact hg_s
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ
    (coordinateAccuracy features label) Finset.univ_nonempty
  have hj_max' : ∀ j : J, coordinateAccuracy features label j ≤
      coordinateAccuracy features label j_max := fun j => hj_max j (Finset.mem_univ j)
  have hmin_le : minAxisAccuracy features label ≤ coordinateAccuracy features label j_max := by
    unfold minAxisAccuracy
    apply csSup_le (Set.range_nonempty _)
    rintro y ⟨⟨j, τ, flip⟩, rfl⟩
    refine le_trans ?_ (hj_max' j)
    unfold coordinateAccuracy
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro z ⟨⟨t, f⟩, rfl⟩
      exact accuracy_le_one_local label (axisRule features j t f)
    · exact ⟨(τ, flip), rfl⟩
  have hmin_eq : minAxisAccuracy features label = coordinateAccuracy features label j_max :=
    le_antisymm hmin_le (coordinate_accuracy_le_minimum features label j_max)
  have hg_coord : IsGreatest (Set.range (coordinateAccuracy features label))
      (coordinateAccuracy features label j_max) := by
    refine ⟨⟨j_max, rfl⟩, ?_⟩
    rintro b ⟨j, rfl⟩
    exact hj_max' j
  have hcsup_coord : sSup (Set.range (coordinateAccuracy features label)) =
      coordinateAccuracy features label j_max := by
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro b hb
      exact hg_coord.2 hb
    · apply le_csSup
      · refine ⟨coordinateAccuracy features label j_max, ?_⟩
        rintro b hb
        exact hg_coord.2 hb
      · exact ⟨j_max, rfl⟩
  refine ⟨hAxis, hmin_eq.trans hcsup_coord.symm, ?_, ?_⟩
  · rw [hmin_eq]; exact hg_coord
  · refine ⟨?_, ?_⟩
    · obtain ⟨s, hs⟩ := ((hAxis j_max).2.2.2.2).1
      exact ⟨(j_max, s), hs.trans hmin_eq.symm⟩
    · rintro b ⟨p, rfl⟩
      have h1 : thresholdCountAccuracy features label p.1 (features p.2 p.1) ≤
          coordinateAccuracy features label p.1 :=
        (hAxis p.1).2.2.2.1.2 ⟨features p.2 p.1, rfl⟩
      exact le_trans h1 (coordinate_accuracy_le_minimum features label p.1)

end EquivalenceAndScan

section ClassicalComplexityAndRepair

/-- Classical operation count for evaluating a single feature axis by sorting `N` values
(`sortOps N`) followed by an incremental linear prefix scan over all `N` sample thresholds
(`scanOps N`). -/
def axisScanOperations (sortOps scanOps : ℕ → ℝ) (N : ℕ) : ℝ :=
  sortOps N + scanOps N

/-- Classical operation count for evaluating `m` feature axes via sort-and-scan plus taking
the maximum over the `m` axes. -/
def multiAxisScanOperations (sortOps scanOps : ℕ → ℝ) (m N : ℕ) : ℝ :=
  (m : ℝ) * axisScanOperations sortOps scanOps N + (m : ℝ)

/-- Sections 2 (p. 4), 5.1 (p. 8), and 7 (p. 14) classical complexity bounds (`c009`):
given per-axis comparison sorting `O(N log N)` and linear prefix scanning `O(N)` for `N ≥ 2`:
1. Single-axis threshold evaluation costs `O(N log N)`.
2. Exhaustive evaluation over all `d = 4^n` Pauli axes costs `O(4^n · N log N)`.
3. Evaluating `t` sampled axes in Monte Carlo costs `O(t · N log N)`.
4. For the Corollary 1 / Section 5.2 sample budget `t = ⌈(1 / p) * log(1 / δ)⌉₊`,
   `t ≤ (1 / p) * log(1 / δ) + 1` for all `0 < p`, `0 < δ < 1`, and `t ≤ 2 * (log(1 / δ) / p)`
   whenever `δ ≤ exp (-p)`. -/
theorem classical_threshold_scan_complexity {sortOps scanOps : ℕ → ℝ} {cSort cScan : ℝ}
    (hcSort : 0 ≤ cSort) (hcScan : 0 ≤ cScan)
    (hSort : ∀ N : ℕ, 2 ≤ N → sortOps N ≤ cSort * (N : ℝ) * Real.log (N : ℝ))
    (hScan : ∀ N : ℕ, 2 ≤ N → scanOps N ≤ cScan * (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ N : ℕ, 2 ≤ N →
        axisScanOperations sortOps scanOps N ≤ C * (N : ℝ) * Real.log (N : ℝ)) ∧
      (∀ (n N : ℕ), 2 ≤ N →
        multiAxisScanOperations sortOps scanOps (4 ^ n) N ≤
          C * ((4 ^ n : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ)) ∧
      (∀ (t N : ℕ), 2 ≤ N →
        multiAxisScanOperations sortOps scanOps t N ≤
          C * (t : ℝ) * (N : ℝ) * Real.log (N : ℝ)) ∧
      (∀ {p δ : ℝ}, 0 < p → 0 < δ → δ < 1 →
        ((⌈Real.log (1 / δ) / p⌉₊ : ℕ) : ℝ) ≤ Real.log (1 / δ) / p + 1) ∧
      (∀ {p δ : ℝ}, 0 < p → 0 < δ → δ ≤ Real.exp (-p) →
        ((⌈Real.log (1 / δ) / p⌉₊ : ℕ) : ℝ) ≤ 2 * (Real.log (1 / δ) / p)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := cSort + (cScan + 1) / Real.log 2 + 1
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hNlog : ∀ N : ℕ, 2 ≤ N → Real.log 2 ≤ Real.log (N : ℝ) := fun N hN =>
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hAxis : ∀ N : ℕ, 2 ≤ N →
      axisScanOperations sortOps scanOps N + 1 ≤ C * (N : ℝ) * Real.log (N : ℝ) := by
    intro N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := hNlog N hN
    have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN
    have h1leN : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hlin : (cScan + 1) * (N : ℝ) ≤
        ((cScan + 1) / Real.log 2) * (N : ℝ) * Real.log (N : ℝ) := by
      have hdiv : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).2 hlogN
      have hnonneg : 0 ≤ (cScan + 1) * (N : ℝ) := by positivity
      calc
        (cScan + 1) * (N : ℝ)
            = (cScan + 1) * (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (cScan + 1) * (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hdiv hnonneg
        _ = ((cScan + 1) / Real.log 2) * (N : ℝ) * Real.log (N : ℝ) := by ring
    unfold axisScanOperations
    have hS := hSort N hN
    have hP := hScan N hN
    have hextra : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := by positivity
    dsimp [C]
    nlinarith
  refine ⟨C, hCpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    linarith [hAxis N hN]
  · intro n N hN
    unfold multiAxisScanOperations
    have hA := hAxis N hN
    have hmul := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (4 ^ n))
    nlinarith
  · intro t N hN
    unfold multiAxisScanOperations
    have hA := hAxis N hN
    have hmul := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg t)
    nlinarith
  · intro p δ hp hδ0 hδ1
    have hratio : 0 ≤ Real.log (1 / δ) / p := by
      apply div_nonneg _ (le_of_lt hp)
      exact Real.log_nonneg ((one_le_div hδ0).2 (le_of_lt hδ1))
    exact le_of_lt (Nat.ceil_lt_add_one hratio)
  · intro p δ hp hδ0 hδexp
    have hlog : Real.log δ ≤ -p := by
      calc
        Real.log δ ≤ Real.log (Real.exp (-p)) := Real.log_le_log hδ0 hδexp
        _ = -p := Real.log_exp (-p)
    have hlog_inv : p ≤ Real.log (1 / δ) := by
      rw [one_div, Real.log_inv]
      linarith
    have hge1 : 1 ≤ Real.log (1 / δ) / p := (one_le_div hp).2 hlog_inv
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.log (1 / δ) / p by linarith)
    linarith

/-- Repaired Section 5.3 two-stage pilot guarantee (`c010`, Grade C restricted):
replacing the paper's uncalibrated plug-in estimate `p̂` (refuted by `e002`) with the exact
hypergeometric lower confidence bound `pilotLowerFraction` at pilot error budget `α` and
completion target `δ` guarantees both:
1. Uncapped hit probability `≥ 1 - α - δ` (`two_stage_calibrated_guarantee`).
2. Capped miss probability `≤ α` plus the exact hypergeometric miss tail at
   `min cap (max m ⌈log(1 / δ) / p⌉₊)` (`two_stage_calibrated_capped_guarantee`). -/
theorem pilot_calibrated_two_stage_repair {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (hAxes : axes.Nonempty) (hGood : (axes.filter good).Nonempty)
    {m cap : ℕ} (hm : m ≤ cap) (hcap : cap ≤ axes.card)
    {α : ℚ} (hα : 0 ≤ α) {δ : ℝ} (hδ : 0 < δ) :
    let goodSet := axes.filter good
    let uncappedBudget := fun pilot : Finset J =>
      calibratedTwoStageBudget axes.card m (pilot ∩ goodSet).card α δ
    let cappedBudget := fun pilot : Finset J => min cap (uncappedBudget pilot)
    let tEff := min cap (max m ⌈Real.log (1 / δ) / goodAxisFraction axes good⌉₊)
    (1 - (α : ℝ) - δ ≤ twoStageHitProbability axes good m uncappedBudget) ∧
    (1 - twoStageHitProbability axes good m cappedBudget ≤
      (α : ℝ) + (((axes.filter (fun j => ¬ good j)).card.choose tEff : ℕ) : ℝ) /
        (axes.card.choose tEff : ℕ)) :=
  ⟨two_stage_calibrated_guarantee axes good hAxes hGood m (hm.trans hcap) hα hδ,
   two_stage_calibrated_capped_guarantee axes good hAxes hGood hm hcap hα δ⟩

end ClassicalComplexityAndRepair

section Errata

/-- Literal Corollary 1 statement on p. 7 (Eq. (19)) without the omitted positivity condition
`0 < p`. -/
def Corollary1WithoutPosP : Prop :=
  ∀ (S J : Type) [Fintype S] [Nonempty S] (features : S → J → ℝ) (label : S → Bool)
    (axes : Finset J) (η p δ : ℝ) (t : ℕ),
    axes.Nonempty →
    0 < δ ∧ δ < 1 →
    p ≤ goodAxisFraction axes (fun j => η ≤ coordinateAccuracy features label j) →
    0 < t →
    t ≤ axes.card →
    (1 / p) * Real.log (1 / δ) ≤ (t : ℝ) →
    1 - δ ≤ axisHitProbability axes (fun j => η ≤ coordinateAccuracy features label j) t

/-- Confirmed boundary erratum `e001` (Corollary 1, p. 7, Eq. (19)): omitting `0 < p` allows
strictly negative `p = -1` (where `1 / p = -1` is well-defined and `(1/p) log(1/δ) < 0 ≤ t`)
at non-degenerate `N = 2, d = 2, t = 1, δ = 1/2, η = 4/5`, giving `S(4/5) = 0 ≥ -1` yet
`P(R̂_min(T) ≥ 4/5) = 0 < 1/2 = 1 - δ`. Also exhibits the `p = 0, t = 0` boundary. -/
theorem corollary1_missing_pos_p_boundary :
    ¬ Corollary1WithoutPosP ∧
    ∃ (axes : Finset (Fin 1)) (good : Fin 1 → Prop) (_ : DecidablePred good),
      axes.Nonempty ∧
      (0 : ℝ) ≤ goodAxisFraction axes good ∧
      (1 / (0 : ℝ)) * Real.log (1 / (1 / 2 : ℝ)) ≤ ((0 : ℕ) : ℝ) ∧
      axisHitProbability axes good 0 < 1 - (1 / 2 : ℝ) := by
  constructor
  · intro hCand
    let features : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
    let label : Fin 2 → Bool := fun s => decide (s = 0)
    have hacc : ∀ (j : Fin 2) (τ : ℝ) (flip : Bool),
        empiricalAccuracy label (axisRule features j τ flip) = 1 / 2 := by
      intro j τ flip
      unfold empiricalAccuracy axisRule
      rw [Fin.sum_univ_two]
      cases flip <;> by_cases hlt : (0 : ℝ) < τ
      · have hle : ¬ (τ ≤ (0 : ℝ)) := not_le.mpr hlt
        simp [features, label, hle]
      · have hle : τ ≤ (0 : ℝ) := not_lt.mp hlt
        simp [features, label, hle]
      · simp [features, label, hlt]
      · simp [features, label, hlt]
    have hcoord : ∀ j : Fin 2, coordinateAccuracy features label j = 1 / 2 := by
      intro j
      unfold coordinateAccuracy
      have hr : (Set.range fun params : ℝ × Bool =>
          empiricalAccuracy label (axisRule features j params.1 params.2)) = {1 / 2} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨τ, flip⟩, rfl⟩
          exact hacc j τ flip
        · rintro rfl
          exact ⟨(0, false), hacc j 0 false⟩
      rw [hr, csSup_singleton]
    have hgood_false : ∀ j : Fin 2, ¬ ((4 / 5 : ℝ) ≤ coordinateAccuracy features label j) := by
      intro j
      rw [hcoord j]
      norm_num
    have hfrac : goodAxisFraction (Finset.univ : Finset (Fin 2))
        (fun j => (4 / 5 : ℝ) ≤ coordinateAccuracy features label j) = 0 := by
      unfold goodAxisFraction
      have hf : (Finset.univ : Finset (Fin 2)).filter
          (fun j => (4 / 5 : ℝ) ≤ coordinateAccuracy features label j) = ∅ := by
        ext j
        simp [hgood_false j]
      rw [hf]
      simp
    have hhit : axisHitProbability (Finset.univ : Finset (Fin 2))
        (fun j => (4 / 5 : ℝ) ≤ coordinateAccuracy features label j) 1 = 0 := by
      unfold axisHitProbability
      apply div_eq_zero_iff.mpr
      left
      exact_mod_cast Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun _ _ h => by rcases h with ⟨j, _, hj⟩; exact hgood_false j hj)
    have hlogpos : 0 < Real.log (1 / (1 / 2 : ℝ)) := by
      apply Real.log_pos
      norm_num
    have hstep := hCand (Fin 2) (Fin 2) features label Finset.univ (4 / 5) (-1) (1 / 2) 1
      Finset.univ_nonempty (by norm_num) (by rw [hfrac]; norm_num) (by norm_num)
      (by simp) (by nlinarith)
    rw [hhit] at hstep
    norm_num at hstep
  · refine ⟨Finset.univ, fun _ => True, inferInstance, Finset.univ_nonempty, ?_, ?_, ?_⟩
    · unfold goodAxisFraction
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · norm_num
    · unfold axisHitProbability
      simp only [Finset.powersetCard_zero, Finset.filter_singleton, Finset.notMem_empty,
        false_and, exists_false, ite_false, Finset.card_empty, Finset.card_singleton,
        Nat.cast_zero, Nat.cast_one, zero_div]
      norm_num

/-- Literal Section 5.3 fixed-target plug-in two-stage confidence guarantee (pp. 8–9),
using the 75th-percentile pilot quantile rule (`rank = ⌊3(m-1)/4⌋`) and plug-in budget
`⌈(1/p̂) log(1/δ)⌉₊` (even without artificial budget capping, `cap = axes.card`). -/
def Section53PilotPlugInGuarantee : Prop :=
  ∀ {J : Type} [DecidableEq J] (axes : Finset J) (score : J → ℝ) (η : ℝ) (m cap : ℕ) (δ : ℝ),
    axes.Nonempty →
    (∀ j ∈ axes, 0 ≤ score j ∧ score j ≤ 1) →
    0 < m → m ≤ cap → cap ≤ axes.card →
    0 < δ → δ < 1 →
    0 < goodAxisFraction axes (fun j => η ≤ score j) →
    1 - twoStageHitProbability axes (fun j => η ≤ score j) m
      (plugInTwoStageBudget score
        (fun pilot => pilotOrderStatistic pilot score ((3 * (pilot.card - 1)) / 4)) δ cap) ≤ δ

/-- Confirmed counterexample erratum `e002` (Section 5.3, pp. 8–9): the two-stage plug-in
pilot rule using the 75th percentile fails its fixed-target `1 - δ` confidence guarantee even
in the uncapped regime (`cap = 4^n`), witnessed on the 2-qubit Pauli parity dataset
(`n = 2, d = 16, m = 1, cap = 16, δ = 1/2`), where exact miss probability is `15/16 > 1/2`. -/
theorem section53_pilot_plug_in_counterexample : ¬ Section53PilotPlugInGuarantee := by
  intro hCand
  let score : (Fin 2 → Fin 4) → ℝ :=
    coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2))
  let axes : Finset (Fin 2 → Fin 4) := Finset.univ
  have hCardAxes : axes.card = 16 := by
    simp [axes, Fintype.card_pi]
  have hGoodIff (j : Fin 2 → Fin 4) : (1 : ℝ) ≤ score j ↔ j = allZWord 2 := by
    dsimp [score]
    rw [coordinate_accuracy_pauli_parity j]
    split_ifs with hj
    · simp [hj]
    · constructor
      · intro h; norm_num at h
      · intro h; exact (hj h).elim
  have hFilterGood : axes.filter (fun j => (1 : ℝ) ≤ score j) = {allZWord 2} := by
    ext j
    simp [axes, hGoodIff]
  have hScoreBounds : ∀ j ∈ axes, 0 ≤ score j ∧ score j ≤ 1 := by
    intro j _
    dsimp [score]
    rw [coordinate_accuracy_pauli_parity j]
    split_ifs <;> norm_num
  have hGoodFrac : 0 < goodAxisFraction axes (fun j => (1 : ℝ) ≤ score j) := by
    rw [goodAxisFraction, hFilterGood, hCardAxes]
    norm_num
  have hRule : ∀ pilot : Finset (Fin 2 → Fin 4),
      pilot.Nonempty →
      (∀ w ∈ pilot, score w = 1 / 2) →
      pilotOrderStatistic pilot score ((3 * (pilot.card - 1)) / 4) ≤ 1 / 2 := by
    intro pilot hNe hHalf
    have hcard : 0 < pilot.card := hNe.card_pos
    have hrank : (3 * (pilot.card - 1)) / 4 < pilot.card := by omega
    rw [pilot_order_statistic_eq_of_const pilot score _ hrank hHalf]
  have hlog2_lt : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    have h2 : (1 / (1 / 2 : ℝ)) ≤ Real.exp 1 := by
      have hexp := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc
      Real.log (1 / (1 / 2 : ℝ)) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hceil : ⌈Real.log (1 / (1 / 2 : ℝ))⌉₊ ≤ 1 :=
    Nat.ceil_le.mpr (by simpa using hlog2_lt)
  have hSmall :
      ((min 16 (max 1 ⌈Real.log (1 / (1 / 2 : ℝ))⌉₊) : ℕ) : ℝ) <
        (1 - (1 / 2 : ℝ)) * ((4 ^ 2 : ℕ) : ℝ) := by
    have hle1 : min 16 (max 1 ⌈Real.log (1 / (1 / 2 : ℝ))⌉₊) ≤ 1 := by omega
    have hcast : ((min 16 (max 1 ⌈Real.log (1 / (1 / 2 : ℝ))⌉₊) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    have h8 : (1 : ℝ) < (1 - (1 / 2 : ℝ)) * ((4 ^ 2 : ℕ) : ℝ) := by norm_num
    exact lt_of_le_of_lt hcast h8
  have hEx := parity_pauli_general_pilot_exceeds_delta
    (n := 2) (m := 1) (cap := 16) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2 : ℝ)
    (fun pilot => pilotOrderStatistic pilot score ((3 * (pilot.card - 1)) / 4))
    hRule hSmall
  dsimp only at hEx
  have hLe := hCand (J := Fin 2 → Fin 4) axes score 1 1 16 (1 / 2 : ℝ)
    Finset.univ_nonempty hScoreBounds (by norm_num) (by norm_num)
    (by rw [hCardAxes]) (by norm_num) (by norm_num) hGoodFrac
  change 1 - twoStageHitProbability axes (fun j => (1 : ℝ) ≤ score j) 1
      (plugInTwoStageBudget score
        (fun pilot => pilotOrderStatistic pilot score ((3 * (pilot.card - 1)) / 4)) (1 / 2) 16) ≤
      (1 / 2 : ℝ) at hLe
  change (1 / 2 : ℝ) < 1 - twoStageHitProbability axes (fun j => (1 : ℝ) ≤ score j) 1
      (plugInTwoStageBudget score
        (fun pilot => pilotOrderStatistic pilot score ((3 * (pilot.card - 1)) / 4)) (1 / 2) 16) at hEx
  linarith

/-- Non-decreasing sorted list of sample feature values on axis `j`. -/
noncomputable def sortedAxisFeatureValues {S J : Type*} [Fintype S]
    (features : S → J → ℝ) (j : J) : List ℝ :=
  (Multiset.map (fun s => features s j) Finset.univ.val).sort (· ≤ ·)

/-- Thresholds strictly between consecutive entries of the sorted sample feature values
on axis `j` (literal reading of Section 2, p. 4 prose). -/
noncomputable def strictlyBetweenSortedThresholds {S J : Type*} [Fintype S]
    (features : S → J → ℝ) (j : J) : Set ℝ :=
  let l := sortedAxisFeatureValues features j
  { t : ℝ | ∃ a b : ℝ, (a, b) ∈ l.zip l.tail ∧ a < t ∧ t < b }

/-- Supremum empirical threshold accuracy restricted to `strictlyBetweenSortedThresholds`. -/
noncomputable def strictlyBetweenSortedAccuracy {S J : Type*} [Fintype S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) : ℝ :=
  sSup (Set.range fun params : ↥(strictlyBetweenSortedThresholds features j) × Bool =>
    empiricalAccuracy label (axisRule features j params.1.val params.2))

/-- Confirmed boundary erratum `e003` (Section 2, p. 4): scanning only thresholds strictly
between consecutive sorted feature values omits the outer intervals (`τ ≤ min a_i(x_k)` and
`τ > max a_i(x_k)`). Even on a non-degenerate `N = 2` dataset with two distinct feature values
`0 < 1` and uniform labels `y = (+1, +1)` (so the interior interval `(0, 1)` is nonempty),
every strictly interior threshold achieves accuracy `1/2`, strictly below the true optimum
`coordinateAccuracy = 1`. On `N = 1`, the strictly interior set is empty, giving `0 < 1`. -/
theorem between_sorted_thresholds_strict_interior_counterexample :
    (∃ (features : Fin 2 → Fin 1 → ℝ) (label : Fin 2 → Bool),
      (strictlyBetweenSortedThresholds features 0).Nonempty ∧
      strictlyBetweenSortedAccuracy features label 0 = 1 / 2 ∧
      coordinateAccuracy features label 0 = 1) ∧
    (∃ (features : Fin 1 → Fin 1 → ℝ) (label : Fin 1 → Bool),
      strictlyBetweenSortedThresholds features 0 = ∅ ∧
      strictlyBetweenSortedAccuracy features label 0 = 0 ∧
      coordinateAccuracy features label 0 = 1) := by
  constructor
  · let features : Fin 2 → Fin 1 → ℝ := fun s _ => if s = 0 then 0 else 1
    let label : Fin 2 → Bool := fun _ => true
    have hsort : sortedAxisFeatureValues features 0 = [0, 1] := by
      have hm : Multiset.map (fun s : Fin 2 => features s 0) Finset.univ.val = {0, 1} := by
        have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        rw [huniv]
        simp [features]
      have hcoe : (sortedAxisFeatureValues features 0 : Multiset ℝ) = {0, 1} := by
        unfold sortedAxisFeatureValues
        rw [Multiset.sort_eq, hm]
      have hpw : (sortedAxisFeatureValues features 0).Pairwise (· ≤ ·) :=
        Multiset.pairwise_sort _ _
      have hlen : (sortedAxisFeatureValues features 0).length = 2 := by
        have := congrArg Multiset.card hcoe
        simpa using this
      match hl : sortedAxisFeatureValues features 0 with
      | [a, b] =>
        rw [hl] at hcoe hpw
        have hab : a ≤ b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hmem_a : a ∈ ({0, 1} : Multiset ℝ) := by rw [← hcoe]; simp
        have hmem_b : b ∈ ({0, 1} : Multiset ℝ) := by rw [← hcoe]; simp
        have hsum : a + b = 1 := by
          have := congrArg Multiset.sum hcoe
          simpa using this
        simp at hmem_a hmem_b
        rcases hmem_a with rfl | rfl <;> rcases hmem_b with rfl | rfl <;> first | rfl | linarith
      | [] | [_] | _ :: _ :: _ :: _ =>
        rw [hl] at hlen
        norm_num at hlen
    have hT : strictlyBetweenSortedThresholds features 0 = {t : ℝ | 0 < t ∧ t < 1} := by
      ext t
      simp [strictlyBetweenSortedThresholds, hsort]
    have hTne : (strictlyBetweenSortedThresholds features 0).Nonempty := by
      rw [hT]
      exact ⟨1 / 2, by norm_num⟩
    have hAccInt : ∀ (t : ℝ) (_ : 0 < t ∧ t < 1) (flip : Bool),
        empiricalAccuracy label (axisRule features 0 t flip) = 1 / 2 := by
      intro t ⟨ht0, ht1⟩ flip
      unfold empiricalAccuracy axisRule
      rw [Fin.sum_univ_two]
      cases flip
      · have h0 : ¬ (t ≤ (0 : ℝ)) := not_le.mpr ht0
        have h1 : t ≤ (1 : ℝ) := le_of_lt ht1
        simp [features, label, h0, h1]
      · have h1 : ¬ ((1 : ℝ) < t) := not_lt.mpr (le_of_lt ht1)
        simp [features, label, ht0, h1]
    have hb : strictlyBetweenSortedAccuracy features label 0 = 1 / 2 := by
      unfold strictlyBetweenSortedAccuracy
      have hr : (Set.range fun params : ↥(strictlyBetweenSortedThresholds features 0) × Bool =>
          empiricalAccuracy label (axisRule features 0 params.1.val params.2)) = {1 / 2} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨⟨t, ht⟩, flip⟩, rfl⟩
          rw [hT] at ht
          exact hAccInt t ht flip
        · rintro rfl
          have hmem : (1 / 2 : ℝ) ∈ strictlyBetweenSortedThresholds features 0 := by
            rw [hT]; norm_num
          exact ⟨(⟨1 / 2, hmem⟩, false), hAccInt (1 / 2) (by norm_num) false⟩
      rw [hr, csSup_singleton]
    have hc : coordinateAccuracy features label 0 = 1 := by
      unfold coordinateAccuracy
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro y ⟨p, rfl⟩
        exact accuracy_le_one_local label _
      · apply le_csSup
        · refine ⟨1, ?_⟩
          rintro y ⟨p, rfl⟩
          exact accuracy_le_one_local label _
        · refine ⟨(0, false), ?_⟩
          dsimp only
          unfold empiricalAccuracy axisRule
          rw [Fin.sum_univ_two]
          simp [features, label]
    exact ⟨features, label, hTne, hb, hc⟩
  · let features : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
    let label : Fin 1 → Bool := fun _ => true
    have hlen : (sortedAxisFeatureValues features 0).length = 1 := by
      simp [sortedAxisFeatureValues]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hT : strictlyBetweenSortedThresholds features 0 = ∅ := by
      ext t
      simp [strictlyBetweenSortedThresholds, ha]
    have hb : strictlyBetweenSortedAccuracy features label 0 = 0 := by
      have hr : (Set.range fun params : ↥(strictlyBetweenSortedThresholds features 0) × Bool =>
          empiricalAccuracy label (axisRule features 0 params.1.val params.2)) = ∅ := by
        apply Set.range_eq_empty_iff.mpr
        exact ⟨fun ⟨p, _⟩ => by
          have hx := p.property
          simp only [hT, Set.mem_empty_iff_false] at hx⟩
      unfold strictlyBetweenSortedAccuracy
      rw [hr, Real.sSup_empty]
    have hc : coordinateAccuracy features label 0 = 1 := by
      unfold coordinateAccuracy
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro y ⟨p, rfl⟩
        exact accuracy_le_one_local label _
      · apply le_csSup
        · refine ⟨1, ?_⟩
          rintro y ⟨p, rfl⟩
          exact accuracy_le_one_local label _
        · refine ⟨(0, false), ?_⟩
          norm_num [empiricalAccuracy, axisRule, features, label]
    exact ⟨features, label, hT, hb, hc⟩

end Errata

end QatlibQuantumMachineLearning.Papers.KernelAccuracy
