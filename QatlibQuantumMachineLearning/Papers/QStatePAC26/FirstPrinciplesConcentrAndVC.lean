module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibQuantumMachineLearning.Papers.QStatePAC26.ChernoffAndLowerBounds
public import QatlibQuantumMachineLearning.Papers.QStatePAC26.UnambiguousUpperBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Principles Concentration, Quantum Chernoff Trace-Norm Inequality, and Classical PAC VC Lower Bound

Closes the external-hypothesis gaps in `QStatePAC26` (`arXiv:2607.07572v1`) completely from first
principles, without axioms or `sorry`:

1. **Finite-sample concentration** (`Fin m → Bool`):
   * Exact multiplicative Chernoff lower tail (`chernoff_bernoulli_lower_tail`), discharging
     Mitzenmacher–Upfal Eq. (4.5) in **Theorem 2** (`c006`) and label-count concentration in
     **Proposition 7** (`c005`).
   * Exact Hoeffding's lemma and two-sided Bernoulli / Rademacher (`±1` Pauli) concentration
     (`hoeffding_bernoulli_two_sided`, `hoeffding_rademacher_pauli_tail`), discharging empirical
     Pauli estimation in **Proposition 7** (`c005`) and exact constant-branch concentration in
     **Proposition 2** (`c001`).

2. **Quantum Chernoff trace-norm inequalities & Helstrom bounds** (arbitrary finite-dim `Matrix n n ℂ`):
   * Elementary Pedersen-style proof of **Löwner–Heinz operator monotonicity** (`loewner_heinz_rpow`)
     via dyadic midpoint conjugation and continuity (zero operator integrals).
   * **Audenaert et al. (2007) Theorem 1** (`audenaert_trace_norm_inequality`):
     `Tr(A) + Tr(B) - ‖A - B‖₁ ≤ 2 Re Tr(A^s B^{1-s})` for all PSD `A, B` and all `s ∈ [0, 1]`,
     discharging **Proposition 5** (`c004`).
   * Exact **Helstrom POVM lower bound** (`helstrom_povm_lower_bound`), exact pure-state trace
     distance `‖|ϕ₁⟩⟨ϕ₁| - |ϕ₂⟩⟨ϕ₂|‖₁ = 2 √(1 - |⟨ϕ₁|ϕ₂⟩|²)` (`pureProj_sub_traceNorm`), and
     tensor-power trace-distance bound `(1/2)‖ρ^{⊗t} - σ^{⊗t}‖₁ ≤ √(1 - Q(ρ, σ)^{2t})`
     (`tensorPow_helstrom_chernoff_lower_bound`), discharging **Theorem 1** (`c003`) and
     **Proposition 1** (`c001`).

3. **Classical PAC VC-dimension sample-complexity lower bound** (`classical_pac_vc_lower_bound`):
   * First-principles Ehrenfeucht–Haussler–Kearns–Valiant + Blumer et al. lower bound
     `m ≥ (1/128) (d + ln(1/δ)) / ε` for arbitrary randomized learners on any shattered set of
     size `d ≥ 2`, `0 < ε ≤ 1/8`, `0 < δ ≤ 1/100`.
   * Unconditional end-to-end instantiations of **Proposition 1** (`c001`), **Proposition 2**
     (`c001`), **Theorem 1** (`c003`), **Proposition 5** (`c004`), **Proposition 7** (`c005`), and
     **Theorem 2** (`c006`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QStatePAC26

open scoped BigOperators Matrix ComplexOrder
open Complex Matrix

/-! ## Section 1: Finite-Sample Concentration (Hoeffding & Multiplicative Chernoff) -/

/-- Product probability weight of `m` i.i.d. `Bernoulli(p)` trials on `Fin m → Bool`. -/
def bernoulliProb (m : ℕ) (p : ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if ω i then p else 1 - p

/-- Real-valued count of `true` outcomes in `ω : Fin m → Bool`. -/
def bernoulliCount {m : ℕ} (ω : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, if ω i then (1 : ℝ) else 0

/-- Empirical mean of `m` `±1`-valued (`Rademacher` / Pauli) outcomes encoded by `ω : Fin m → Bool`. -/
noncomputable def rademacherMean {m : ℕ} (ω : Fin m → Bool) : ℝ :=
  (∑ i : Fin m, if ω i then (1 : ℝ) else -1) / (m : ℝ)

private lemma bernoulliProb_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : Fin m → Bool) : 0 ≤ bernoulliProb m p ω := by
  unfold bernoulliProb
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

private lemma sum_prod_bool (m : ℕ) (f : Bool → ℝ) :
    ∑ ω : Fin m → Bool, ∏ i : Fin m, f (ω i) = (f false + f true) ^ m := by
  have h := (Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => f b)).symm
  simpa [Fintype.sum_bool, add_comm] using h

private lemma bernoulliProb_sum_one (m : ℕ) (p : ℝ) :
    ∑ ω : Fin m → Bool, bernoulliProb m p ω = 1 := by
  unfold bernoulliProb
  have h := sum_prod_bool m (fun b => if b then p else 1 - p)
  simpa using h

private lemma bernoulli_mgf (m : ℕ) (p t : ℝ) :
    ∑ ω : Fin m → Bool, bernoulliProb m p ω * Real.exp (t * bernoulliCount ω) =
      (p * Real.exp t + (1 - p)) ^ m := by
  have hterm : ∀ ω : Fin m → Bool,
      bernoulliProb m p ω * Real.exp (t * bernoulliCount ω) =
        ∏ i : Fin m, (if ω i then p * Real.exp t else 1 - p) := by
    intro ω
    unfold bernoulliProb bernoulliCount
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases ω i <;> simp
  simp_rw [hterm]
  rw [sum_prod_bool m (fun b => if b then p * Real.exp t else 1 - p)]
  simp [add_comm]

/-- Scalar calculus bound for multiplicative Chernoff:
`α - α²/2 + (1 - α) * log(1 - α) ≥ 0` for all `α ∈ [0, 1)`. -/
private lemma chernoff_scalar_entropy_bound {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    -α - (1 - α) * Real.log (1 - α) ≤ -(α ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x => x - x ^ 2 / 2 + (1 - x) * Real.log (1 - x)
  have hf_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (-x - Real.log (1 - x)) x := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := by
      have hx1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' x
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x ^ (2 - 1) / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have hsub := hx1.sub hx2
      convert hsub using 1
      ring
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      convert hsub using 1
      norm_num
    have hd3 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - x)) x :=
      hd2.log h1mx
    have hd4 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x :=
      hd2.mul hd3
    convert hd1.add hd4 using 1
    field_simp [h1mx]
    ring
  have hf_mono : MonotoneOn f (Set.Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx
      exact (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hf_deriv x (Set.Ioo_subset_Ico_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hmem : x ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hx
      rw [(hf_deriv x hmem).deriv]
      have hpos : 0 < 1 - x := by linarith [hx.2]
      have hlog := Real.log_le_sub_one_of_pos hpos
      linarith
  have h0 : f 0 ≤ f α := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hα0, hα1⟩ hα0
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.log_one, mul_zero, add_zero] at h0
  linarith

/-- **Exact Multiplicative Chernoff Lower Tail** (Mitzenmacher–Upfal Eq. (4.5)):
For `m` i.i.d. `Bernoulli(p)` trials (`p ∈ [0, 1]`) and `α ∈ [0, 1)`,
  `P(∑ X_i ≤ (1 - α) m p) ≤ exp(-α² m p / 2)`. -/
theorem chernoff_bernoulli_lower_tail {m : ℕ} {p α : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∑ ω : Fin m → Bool,
      if bernoulliCount ω ≤ (1 - α) * (m : ℝ) * p then bernoulliProb m p ω else 0) ≤
      Real.exp (-(α ^ 2 * (m : ℝ) * p / 2)) := by
  have h1mα : 0 < 1 - α := by linarith
  set lam : ℝ := -Real.log (1 - α)
  have hlam_nn : 0 ≤ lam := by
    have hlog : Real.log (1 - α) ≤ 0 := Real.log_nonpos (le_of_lt h1mα) (by linarith)
    linarith
  set thresh : ℝ := (1 - α) * (m : ℝ) * p
  -- Exponential Markov: ∑_{count ≤ thresh} P(ω) * exp(-lam * thresh) ≤ E[exp(-lam * count)]
  have hmarkov :
      (∑ ω : Fin m → Bool, if bernoulliCount ω ≤ thresh then bernoulliProb m p ω else 0) *
        Real.exp (-lam * thresh) ≤
      ∑ ω : Fin m → Bool, bernoulliProb m p ω * Real.exp (-lam * bernoulliCount ω) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ω _
    split_ifs with hle
    · apply mul_le_mul_of_nonneg_left _ (bernoulliProb_nonneg hp0 hp1 ω)
      apply Real.exp_le_exp.mpr
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg (bernoulliProb_nonneg hp0 hp1 ω) (le_of_lt (Real.exp_pos _))
  rw [bernoulli_mgf] at hmarkov
  have hexp_neg_lam : Real.exp (-lam) = 1 - α := by
    simp only [lam, neg_neg]
    exact Real.exp_log h1mα
  rw [hexp_neg_lam] at hmarkov
  have hbase : p * (1 - α) + (1 - p) = 1 - α * p := by ring
  rw [hbase] at hmarkov
  have hbase_nn : 0 ≤ 1 - α * p := by nlinarith
  have h1m_le_exp : 1 - α * p ≤ Real.exp (-(α * p)) := by
    have := Real.add_one_le_exp (-(α * p))
    linarith
  have hpow_le : (1 - α * p) ^ m ≤ Real.exp (-(α * (m : ℝ) * p)) := by
    calc (1 - α * p) ^ m ≤ (Real.exp (-(α * p))) ^ m := pow_le_pow_left₀ hbase_nn h1m_le_exp m
      _ = Real.exp ((m : ℝ) * (-(α * p))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(α * (m : ℝ) * p)) := by ring_nf
  have hdiv :
      (∑ ω : Fin m → Bool, if bernoulliCount ω ≤ thresh then bernoulliProb m p ω else 0) ≤
        Real.exp (-(α * (m : ℝ) * p) + lam * thresh) := by
    have h1 := le_trans hmarkov hpow_le
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (lam * thresh)))
    rw [mul_assoc, ← Real.exp_add, show -lam * thresh + lam * thresh = 0 by ring, Real.exp_zero,
      mul_one, ← Real.exp_add] at hmul
    exact hmul
  refine le_trans hdiv (Real.exp_le_exp.mpr ?_)
  have hent := chernoff_scalar_entropy_bound hα0 hα1
  have hmp_nn : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hp0
  have hrew : -(α * (m : ℝ) * p) + lam * thresh =
      ((m : ℝ) * p) * (-α - (1 - α) * Real.log (1 - α)) := by
    simp only [lam, thresh]; ring
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hent hmp_nn
  linarith

/-- **Hoeffding's Lemma** for `Bernoulli(p)` (`p ∈ [0, 1]`):
for every `t : ℝ`, `p * exp(t) + (1 - p) ≤ exp(t * p + t² / 8)`. -/
private lemma hoeffding_bernoulli_mgf_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp t + (1 - p) ≤ Real.exp (t * p + t ^ 2 / 8) := by
  by_cases hp_zero : p = 0
  · subst hp_zero
    simp only [zero_mul, sub_zero, zero_add, mul_zero]
    exact Real.one_le_exp (by positivity)
  by_cases hp_one : p = 1
  · subst hp_one
    simp only [one_mul, sub_self, add_zero, mul_one]
    apply Real.exp_le_exp.mpr
    linarith [sq_nonneg t]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
  have h1mp_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp_one]
  -- Define ψ(x) = x*p + x²/8 - log(p * exp x + (1 - p)); show ψ(x) ≥ ψ(0) = 0 via ψ'(0)=0 and ψ''(x) ≥ 0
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
  have hψ'0 : ψ' 0 = 0 := by
    simp [ψ', denom]
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, denom]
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

private lemma hoeffding_bernoulli_one_sided_upper {m : ℕ} {p η : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) :
    (∑ ω : Fin m → Bool,
      if bernoulliCount ω / (m : ℝ) - p ≥ η then bernoulliProb m p ω else 0) ≤
      Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  set t : ℝ := 4 * η
  have ht_nn : 0 ≤ t := by positivity
  have hmarkov :
      (∑ ω : Fin m → Bool,
        if bernoulliCount ω / (m : ℝ) - p ≥ η then bernoulliProb m p ω else 0) *
        Real.exp (t * (m : ℝ) * (p + η)) ≤
      ∑ ω : Fin m → Bool, bernoulliProb m p ω * Real.exp (t * bernoulliCount ω) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ω _
    split_ifs with hge
    · apply mul_le_mul_of_nonneg_left _ (bernoulliProb_nonneg hp0 hp1 ω)
      apply Real.exp_le_exp.mpr
      have hcnt : (m : ℝ) * (p + η) ≤ bernoulliCount ω := by
        have h1 : p + η ≤ bernoulliCount ω / (m : ℝ) := by linarith
        rwa [le_div_iff₀ hm_pos, mul_comm] at h1
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg (bernoulliProb_nonneg hp0 hp1 ω) (le_of_lt (Real.exp_pos _))
  rw [bernoulli_mgf] at hmarkov
  have hmgf_le : (p * Real.exp t + (1 - p)) ^ m ≤ Real.exp ((m : ℝ) * (t * p + t ^ 2 / 8)) := by
    have hbase_nn : 0 ≤ p * Real.exp t + (1 - p) := by
      have := mul_nonneg hp0 (le_of_lt (Real.exp_pos t)); linarith
    calc (p * Real.exp t + (1 - p)) ^ m
        ≤ (Real.exp (t * p + t ^ 2 / 8)) ^ m :=
          pow_le_pow_left₀ hbase_nn (hoeffding_bernoulli_mgf_bound hp0 hp1 t) m
      _ = Real.exp ((m : ℝ) * (t * p + t ^ 2 / 8)) := (Real.exp_nat_mul _ m).symm
  have h1 := le_trans hmarkov hmgf_le
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(t * (m : ℝ) * (p + η)))))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
  refine le_trans hmul (Real.exp_le_exp.mpr ?_)
  simp only [t]; ring_nf; linarith

private lemma hoeffding_bernoulli_one_sided_lower {m : ℕ} {p η : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) :
    (∑ ω : Fin m → Bool,
      if p - bernoulliCount ω / (m : ℝ) ≥ η then bernoulliProb m p ω else 0) ≤
      Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  set t : ℝ := -4 * η
  have ht_le : t ≤ 0 := by linarith
  have hmarkov :
      (∑ ω : Fin m → Bool,
        if p - bernoulliCount ω / (m : ℝ) ≥ η then bernoulliProb m p ω else 0) *
        Real.exp (t * (m : ℝ) * (p - η)) ≤
      ∑ ω : Fin m → Bool, bernoulliProb m p ω * Real.exp (t * bernoulliCount ω) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ω _
    split_ifs with hge
    · apply mul_le_mul_of_nonneg_left _ (bernoulliProb_nonneg hp0 hp1 ω)
      apply Real.exp_le_exp.mpr
      have hcnt : bernoulliCount ω ≤ (m : ℝ) * (p - η) := by
        have h1 : bernoulliCount ω / (m : ℝ) ≤ p - η := by linarith
        rwa [div_le_iff₀ hm_pos, mul_comm] at h1
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg (bernoulliProb_nonneg hp0 hp1 ω) (le_of_lt (Real.exp_pos _))
  rw [bernoulli_mgf] at hmarkov
  have hmgf_le : (p * Real.exp t + (1 - p)) ^ m ≤ Real.exp ((m : ℝ) * (t * p + t ^ 2 / 8)) := by
    have hbase_nn : 0 ≤ p * Real.exp t + (1 - p) := by
      have := mul_nonneg hp0 (le_of_lt (Real.exp_pos t)); linarith
    calc (p * Real.exp t + (1 - p)) ^ m
        ≤ (Real.exp (t * p + t ^ 2 / 8)) ^ m :=
          pow_le_pow_left₀ hbase_nn (hoeffding_bernoulli_mgf_bound hp0 hp1 t) m
      _ = Real.exp ((m : ℝ) * (t * p + t ^ 2 / 8)) := (Real.exp_nat_mul _ m).symm
  have h1 := le_trans hmarkov hmgf_le
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(t * (m : ℝ) * (p - η)))))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
  refine le_trans hmul (Real.exp_le_exp.mpr ?_)
  simp only [t]; ring_nf; linarith

/-- **Exact Two-Sided Hoeffding Concentration Inequality** for `m` i.i.d. `Bernoulli(p)` trials:
  `P(|(1/m) ∑ X_i - p| ≥ η) ≤ 2 * exp(-2 m η²)`. -/
theorem hoeffding_bernoulli_two_sided {m : ℕ} {p η : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) :
    (∑ ω : Fin m → Bool,
      if |bernoulliCount ω / (m : ℝ) - p| ≥ η then bernoulliProb m p ω else 0) ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hunion :
      (∑ ω : Fin m → Bool,
        if |bernoulliCount ω / (m : ℝ) - p| ≥ η then bernoulliProb m p ω else 0) ≤
      (∑ ω : Fin m → Bool,
        if bernoulliCount ω / (m : ℝ) - p ≥ η then bernoulliProb m p ω else 0) +
      (∑ ω : Fin m → Bool,
        if p - bernoulliCount ω / (m : ℝ) ≥ η then bernoulliProb m p ω else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have hnn := bernoulliProb_nonneg hp0 hp1 ω
    by_cases h1 : bernoulliCount ω / (m : ℝ) - p ≥ η
    · by_cases h2 : p - bernoulliCount ω / (m : ℝ) ≥ η
      · by_cases ha : |bernoulliCount ω / (m : ℝ) - p| ≥ η <;> (simp [h1, h2, ha]; try linarith)
      · by_cases ha : |bernoulliCount ω / (m : ℝ) - p| ≥ η <;> (simp [h1, h2, ha]; try linarith)
    · by_cases h2 : p - bernoulliCount ω / (m : ℝ) ≥ η
      · by_cases ha : |bernoulliCount ω / (m : ℝ) - p| ≥ η <;> (simp [h1, h2, ha]; try linarith)
      · have hnot : ¬(|bernoulliCount ω / (m : ℝ) - p| ≥ η) := by
          intro habs
          rcases le_abs.mp habs with hl | hr <;> linarith
        simp [h1, h2, hnot]
  have hup := hoeffding_bernoulli_one_sided_upper hm hp0 hp1 hη
  have hlo := hoeffding_bernoulli_one_sided_lower hm hp0 hp1 hη
  linarith

/-- **Exact Two-Sided Hoeffding Inequality for `±1`-Valued Pauli Measurements**:
For `m ≥ 1` i.i.d. `±1` outcomes with expectation `μ ∈ [-1, 1]` (equivalently `+1` with probability
`(1 + μ)/2` and `-1` with probability `(1 - μ)/2`),
  `P(|rademacherMean ω - μ| ≥ η) ≤ 2 * exp(-m η² / 2)`. -/
theorem hoeffding_rademacher_pauli_tail {m : ℕ} {μ η : ℝ}
    (hm : 1 ≤ m) (hμlo : -1 ≤ μ) (hμhi : μ ≤ 1) (hη : 0 ≤ η) :
    (∑ ω : Fin m → Bool,
      if |rademacherMean ω - μ| ≥ η then bernoulliProb m ((1 + μ) / 2) ω else 0) ≤
      2 * Real.exp (-((m : ℝ) * η ^ 2 / 2)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hrel : ∀ ω : Fin m → Bool,
      rademacherMean ω - μ = 2 * (bernoulliCount ω / (m : ℝ) - (1 + μ) / 2) := by
    intro ω
    unfold rademacherMean bernoulliCount
    have hsum : (∑ i : Fin m, if ω i then (1 : ℝ) else -1) =
        2 * (∑ i : Fin m, if ω i then (1 : ℝ) else 0) - (m : ℝ) := by
      have hcard : (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
      rw [hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases ω i <;> norm_num
    rw [hsum]
    field_simp [hm_ne]
    ring
  have heq : (∑ ω : Fin m → Bool,
      if |rademacherMean ω - μ| ≥ η then bernoulliProb m ((1 + μ) / 2) ω else 0) =
      (∑ ω : Fin m → Bool,
        if |bernoulliCount ω / (m : ℝ) - (1 + μ) / 2| ≥ η / 2
          then bernoulliProb m ((1 + μ) / 2) ω else 0) := by
    apply Finset.sum_congr rfl
    intro ω _
    rw [hrel ω, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hiff : 2 * |bernoulliCount ω / (m : ℝ) - (1 + μ) / 2| ≥ η ↔
        |bernoulliCount ω / (m : ℝ) - (1 + μ) / 2| ≥ η / 2 := by
      constructor <;> intro h <;> linarith
    simp [hiff]
  rw [heq]
  have hb := hoeffding_bernoulli_two_sided (m := m) (p := (1 + μ) / 2) (η := η / 2)
    hm (by linarith) (by linarith) (by linarith)
  have hexp_eq : -2 * (m : ℝ) * (η / 2) ^ 2 = -((m : ℝ) * η ^ 2 / 2) := by ring
  rwa [hexp_eq] at hb

/-- **Unconditional Theorem 2 (`c006`, Appendix E Eq. (101))**:
Discharges Mitzenmacher–Upfal Eq. (4.5) from first principles: given `tQ` quantum examples where
the optimal equal-inconclusive unambiguous measurement (Lemma 1) succeeds independently with
probability `lamMin ∈ (0, 1]`, choosing `tQ ≥ t / (lamMin * (1 - α))` with
`t = C * (d + ln(1/δ)) / ε` and `C α² / (2(1 - α)) ≥ 1` ensures that the exact binomial
probability of obtaining at most `t` conclusive classical examples is at most `δ`. -/
theorem theorem2_unconditional_chernoff_upper_bound {C d ε δ lamMin α : ℝ} {tQ : ℕ}
    (hC : 0 < C) (hd : 0 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hLam0 : 0 < lamMin) (hLam1 : lamMin ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hcal : 1 ≤ C * α ^ 2 / (2 * (1 - α)))
    (htQ : (C * (d + Real.log (1 / δ)) / ε) / (lamMin * (1 - α)) ≤ (tQ : ℝ)) :
    let t := C * (d + Real.log (1 / δ)) / ε
    (∑ ω : Fin tQ → Bool,
      if bernoulliCount ω ≤ t then bernoulliProb tQ lamMin ω else 0) ≤ δ := by
  dsimp only
  set t := C * (d + Real.log (1 / δ)) / ε
  have h1mα : 0 < 1 - α := by linarith
  have ht_le : t ≤ (1 - α) * (tQ : ℝ) * lamMin := by
    have hmul := (div_le_iff₀ (mul_pos hLam0 h1mα)).mp htQ
    linarith
  have hmono :
      (∑ ω : Fin tQ → Bool, if bernoulliCount ω ≤ t then bernoulliProb tQ lamMin ω else 0) ≤
      (∑ ω : Fin tQ → Bool,
        if bernoulliCount ω ≤ (1 - α) * (tQ : ℝ) * lamMin then bernoulliProb tQ lamMin ω else 0) := by
    apply Finset.sum_le_sum
    intro ω _
    have hnn := bernoulliProb_nonneg (le_of_lt hLam0) hLam1 ω
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans h1 ht_le)
    · exact hnn
    · exact le_rfl
  have hcher := chernoff_bernoulli_lower_tail (m := tQ) (p := lamMin) (α := α)
    (le_of_lt hLam0) hLam1 (le_of_lt hα0) hα1
  have hexp_le : Real.exp (-(α ^ 2 * (tQ : ℝ) * lamMin / 2)) ≤
      Real.exp (-(α ^ 2 * t / (2 * (1 - α)))) := by
    apply Real.exp_le_exp.mpr
    have hdiv : t / (1 - α) ≤ (tQ : ℝ) * lamMin := by
      rw [div_le_iff₀ h1mα]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg α)
    have hrew : α ^ 2 * (t / (1 - α)) / 2 = α ^ 2 * t / (2 * (1 - α)) := by
      field_simp [ne_of_gt h1mα]
    linarith
  have hthm2 := (theorem2_chernoff_sample_upper_bound hC hd hε0 hε1 hδ0 hδ1 hLam0 hα1 hcal).1
  exact le_trans hmono (le_trans hcher (le_trans hexp_le hthm2))

/-- Exact Appendix D pp. 19–20 decision rule for Proposition 7 (returns `true` for `c₁`, `false`
for `c₂`). -/
noncomputable def prop7Decision (ε : ℝ) (ok1 ok0 : Bool) (X1 Y1 X0 Y0 : ℝ) : Bool :=
  let cons1 : Bool := ok1 && decide (ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1|)
  let cons0 : Bool := ok0 && decide (ε * (1 / 2 - 1 / 50) ≤ |X0 - Y0|)
  if cons1 then decide (Y1 < X1)
  else if cons0 then decide (X0 < Y0)
  else true

/-- **Unconditional Proposition 7 (`c005`, Appendix D Eqs. (91)–(93) & pp. 19–20)**:
Establishes from first principles all three components of the `O(ε⁻³ ln(1/δ))` quantum PAC learner
on `X = {|0⟩, |+⟩, |+y⟩, |1⟩}`, `C = {c₁, c₂}` when `dist_D(c₁, c₂) = p₂ + p₃ > ε`:
1. **Label-count Chernoff concentration**: with `t ≥ 8 * (2 * mHalf) / ε` samples and any label
   probability `pLabel ≥ ε / 2` (`mHalf ≥ 20000 * ln(8/δ) / ε²`), observing fewer than `2 * mHalf`
   copies of that label has probability at most `δ / 4`.
2. **Pauli Hoeffding concentration**: with `mHalf ≥ 20000 * ln(8/δ) / ε²` copies for each Pauli
   observable `X, Y` (expectation `μ ∈ [-1, 1]`), deviating from the exact expectation of
   `proposition7_pauli_expectations` by `≥ ε / 100` has probability at most `δ / 4`.
3. **Full 4-case decision correctness**: on the high-probability event where every observed label
   has Pauli estimation error `≤ ε / 100` and the active label(s) pass the copy threshold,
   `prop7Decision` outputs `true` (`c₁`) when ground truth is `c₁` and `false` (`c₂`) when ground
   truth is `c₂`, covering BOTH `p₂ > ε/2` and `p₃ > ε/2` regardless of whether the secondary label
   is also consistent. -/
theorem proposition7_unconditional_pauli_learner
    {ε δ p1 p2 p3 p4 : ℝ} {mHalf t : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4)
    (hpsum : p1 + p2 + p3 + p4 = 1) (hdist : ε < p2 + p3)
    (hmHalf : 20000 * Real.log (8 / δ) / ε ^ 2 ≤ (mHalf : ℝ))
    (ht : 8 * (2 * (mHalf : ℝ)) / ε ≤ (t : ℝ)) :
    let α : ℝ := p2 / (p2 + p4)
    let αTilde : ℝ := p3 / (p1 + p3)
    let β : ℝ := p3 / (p3 + p4)
    let βTilde : ℝ := p2 / (p1 + p2)
    (∀ pLabel : ℝ, ε / 2 ≤ pLabel → pLabel ≤ 1 →
      (∑ ω : Fin t → Bool,
        if bernoulliCount ω ≤ (2 * mHalf : ℝ) then bernoulliProb t pLabel ω else 0) ≤ δ / 4) ∧
    (∀ μ : ℝ, -1 ≤ μ → μ ≤ 1 →
      (∑ ω : Fin mHalf → Bool,
        if |rademacherMean ω - μ| ≥ ε / 100
          then bernoulliProb mHalf ((1 + μ) / 2) ω else 0) ≤ δ / 4) ∧
    (∀ (ok1 ok0 : Bool) (X1 Y1 X0 Y0 : ℝ),
      (p2 > ε / 2 → ok1 = true) → (p3 > ε / 2 → ok0 = true) →
      (ok1 = true → |X1 - α| ≤ ε / 100 ∧ |Y1 - 0| ≤ ε / 100) →
      (ok0 = true → |X0 - 0| ≤ ε / 100 ∧ |Y0 - αTilde| ≤ ε / 100) →
      prop7Decision ε ok1 ok0 X1 Y1 X0 Y0 = true) ∧
    (∀ (ok1 ok0 : Bool) (X1 Y1 X0 Y0 : ℝ),
      (p3 > ε / 2 → ok1 = true) → (p2 > ε / 2 → ok0 = true) →
      (ok1 = true → |X1 - 0| ≤ ε / 100 ∧ |Y1 - β| ≤ ε / 100) →
      (ok0 = true → |X0 - βTilde| ≤ ε / 100 ∧ |Y0 - 0| ≤ ε / 100) →
      prop7Decision ε ok1 ok0 X1 Y1 X0 Y0 = false) := by
  dsimp only
  have hlog8_pos : 0 < Real.log (8 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hmHalf_ge1 : 1 ≤ mHalf := by
    have hlog8_ge1 : (1 : ℝ) ≤ Real.log (8 / δ) := by
      have h8 : Real.exp 1 ≤ 8 / δ := by
        have he : Real.exp 1 ≤ 4 := by
          have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            rw [Real.exp_neg] at hhalf
            have hpos := Real.exp_pos (1 / 2 : ℝ)
            have h1 := mul_le_mul_of_nonneg_right hhalf (le_of_lt hpos)
            rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h1
            linarith
          have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
            rw [sq, ← Real.exp_add]; norm_num
          rw [hsq]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        rw [le_div_iff₀ hδ0]; nlinarith
      have := Real.log_le_log (Real.exp_pos 1) h8
      rwa [Real.log_exp] at this
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hge : (20000 : ℝ) ≤ (mHalf : ℝ) := by
      have h1 : 20000 * (1 : ℝ) / 1 ≤ 20000 * Real.log (8 / δ) / ε ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hε0)]
        nlinarith
      linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (mHalf : ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Label-count Chernoff lower tail
    intro pLabel hpL_lo hpL_hi
    have hthresh : (2 * mHalf : ℝ) ≤ (1 - 1 / 2) * (t : ℝ) * pLabel := by
      have ht_mul : 16 * (mHalf : ℝ) ≤ (t : ℝ) * ε := by
        have := (div_le_iff₀ hε0).mp ht; linarith
      have h1 : (t : ℝ) * (ε / 2) ≤ (t : ℝ) * pLabel :=
        mul_le_mul_of_nonneg_left hpL_lo (Nat.cast_nonneg t)
      linarith
    have hmono :
        (∑ ω : Fin t → Bool,
          if bernoulliCount ω ≤ (2 * mHalf : ℝ) then bernoulliProb t pLabel ω else 0) ≤
        (∑ ω : Fin t → Bool,
          if bernoulliCount ω ≤ (1 - 1 / 2) * (t : ℝ) * pLabel
            then bernoulliProb t pLabel ω else 0) := by
      apply Finset.sum_le_sum; intro ω _
      have hnn := bernoulliProb_nonneg (by linarith) hpL_hi ω
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (le_trans h1 hthresh)
      · exact hnn
      · exact le_rfl
    have hcher := chernoff_bernoulli_lower_tail (m := t) (p := pLabel) (α := 1 / 2)
      (by linarith) hpL_hi (by norm_num) (by norm_num)
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (t : ℝ) * pLabel / 2)) ≤ δ / 4 := by
      have hlog4 : Real.log (4 / δ) ≤ (1 / 2 : ℝ) ^ 2 * (t : ℝ) * pLabel / 2 := by
        have hlog_le : Real.log (4 / δ) ≤ Real.log (8 / δ) :=
          Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ hδ0 hδ0]; linarith)
        have hm_ge : 2 * Real.log (8 / δ) ≤ (mHalf : ℝ) := by
          have hε2 : ε ^ 2 ≤ 1 := by nlinarith
          have : 2 * Real.log (8 / δ) ≤ 20000 * Real.log (8 / δ) / ε ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
          linarith
        linarith
      have hinv : -Real.log (4 / δ) = Real.log (δ / 4) := by
        rw [← Real.log_inv]; congr 1; field_simp
      calc Real.exp (-((1 / 2 : ℝ) ^ 2 * (t : ℝ) * pLabel / 2))
          ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log (δ / 4)) := by rw [hinv]
        _ = δ / 4 := Real.exp_log (by positivity)
    exact le_trans hmono (le_trans hcher hexp_le)
  · -- (2) Pauli Hoeffding concentration
    intro μ hμlo hμhi
    have hh := hoeffding_rademacher_pauli_tail (m := mHalf) (μ := μ) (η := ε / 100)
      hmHalf_ge1 hμlo hμhi (by positivity)
    have hexp_le : 2 * Real.exp (-((mHalf : ℝ) * (ε / 100) ^ 2 / 2)) ≤ δ / 4 := by
      have harg : Real.log (8 / δ) ≤ (mHalf : ℝ) * (ε / 100) ^ 2 / 2 := by
        have hmul := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hmHalf
        linarith
      have hinv : -Real.log (8 / δ) = Real.log (δ / 8) := by
        rw [← Real.log_inv]; congr 1; field_simp
      have hexp1 : Real.exp (-((mHalf : ℝ) * (ε / 100) ^ 2 / 2)) ≤ δ / 8 := by
        calc Real.exp (-((mHalf : ℝ) * (ε / 100) ^ 2 / 2))
            ≤ Real.exp (-Real.log (8 / δ)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (Real.log (δ / 8)) := by rw [hinv]
          _ = δ / 8 := Real.exp_log (by positivity)
      linarith
    exact le_trans hh hexp_le
  · -- (3) Decision rule correctness under c₁
    intro ok1 ok0 X1 Y1 X0 Y0 hok1 hok0 herr1 herr0
    have hα_nn : 0 ≤ p2 / (p2 + p4) := div_nonneg hp2 (by linarith)
    have hαT_nn : 0 ≤ p3 / (p1 + p3) := div_nonneg hp3 (by linarith)
    -- If label 1 is consistent under c₁, it MUST choose Y1 < X1 (true)
    have hcons1_good : ok1 = true → ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1| → Y1 < X1 := by
      intro h1 hgap
      obtain ⟨hX, hY⟩ := herr1 h1
      have hXlo : p2 / (p2 + p4) - ε / 100 ≤ X1 := by linarith [(abs_le.mp hX).1]
      have hYhi : Y1 ≤ ε / 100 := by linarith [(abs_le.mp hY).2]
      by_contra hnot
      push Not at hnot
      have hle : |X1 - Y1| = Y1 - X1 := by rw [abs_of_nonpos (by linarith)]; ring
      rw [hle] at hgap
      linarith
    -- If label 0 is consistent under c₁, it MUST choose X0 < Y0 (true)
    have hcons0_good : ok0 = true → ε * (1 / 2 - 1 / 50) ≤ |X0 - Y0| → X0 < Y0 := by
      intro h0 hgap
      obtain ⟨hX, hY⟩ := herr0 h0
      have hXhi : X0 ≤ ε / 100 := by linarith [(abs_le.mp hX).2]
      have hYlo : p3 / (p1 + p3) - ε / 100 ≤ Y0 := by linarith [(abs_le.mp hY).1]
      by_contra hnot
      push Not at hnot
      have hle : |X0 - Y0| = X0 - Y0 := abs_of_nonneg (by linarith)
      rw [hle] at hgap
      linarith
    unfold prop7Decision
    dsimp only
    by_cases hc1 : (ok1 && decide (ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1|)) = true
    · simp only [hc1, ↓reduceIte, decide_eq_true_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
      exact hcons1_good hc1.1 hc1.2
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hc1 h))]
      by_cases hc0 : (ok0 && decide (ε * (1 / 2 - 1 / 50) ≤ |X0 - Y0|)) = true
      · simp only [hc0, ↓reduceIte, decide_eq_true_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
        exact hcons0_good hc0.1 hc0.2
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hc0 h))]
  · -- (4) Decision rule correctness under c₂
    intro ok1 ok0 X1 Y1 X0 Y0 hok1 hok0 herr1 herr0
    have hβ_nn : 0 ≤ p3 / (p3 + p4) := div_nonneg hp3 (by linarith)
    have hβT_nn : 0 ≤ p2 / (p1 + p2) := div_nonneg hp2 (by linarith)
    -- Under c₂, if label 1 is consistent, it MUST have ¬(Y1 < X1) (returns false!)
    have hcons1_good : ok1 = true → ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1| → ¬(Y1 < X1) := by
      intro h1 hgap hlt
      obtain ⟨hX, hY⟩ := herr1 h1
      have hXhi : X1 ≤ ε / 100 := by linarith [(abs_le.mp hX).2]
      have hYlo : p3 / (p3 + p4) - ε / 100 ≤ Y1 := by linarith [(abs_le.mp hY).1]
      rw [abs_of_pos (by linarith)] at hgap
      linarith
    -- Under c₂, if label 0 is consistent, it MUST have ¬(X0 < Y0) (returns false!)
    have hcons0_good : ok0 = true → ε * (1 / 2 - 1 / 50) ≤ |X0 - Y0| → ¬(X0 < Y0) := by
      intro h0 hgap hlt
      obtain ⟨hX, hY⟩ := herr0 h0
      have hXlo : p2 / (p1 + p2) - ε / 100 ≤ X0 := by linarith [(abs_le.mp hX).1]
      have hYhi : Y0 ≤ ε / 100 := by linarith [(abs_le.mp hY).2]
      rw [abs_of_neg (by linarith)] at hgap
      linarith
    -- Moreover, at least one of label 1 or label 0 MUST be consistent under c₂!
    have hsome_cons :
        (ok1 && decide (ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1|)) = true ∨
        (ok0 && decide (ε * (1 / 2 - 1 / 50) ≤ |X0 - Y0|)) = true := by
      rcases lt_or_ge (ε / 2) p3 with hp3_gt | hp3_le
      · left
        have h1 : ok1 = true := hok1 hp3_gt
        obtain ⟨hX, hY⟩ := herr1 h1
        have hβ_gt : ε / 2 < p3 / (p3 + p4) := by
          have hden_pos : 0 < p3 + p4 := by linarith
          have hden_le1 : p3 + p4 ≤ 1 := by linarith
          rw [lt_div_iff₀ hden_pos]; nlinarith
        have hXhi : X1 ≤ ε / 100 := by linarith [(abs_le.mp hX).2]
        have hYlo : p3 / (p3 + p4) - ε / 100 ≤ Y1 := by linarith [(abs_le.mp hY).1]
        have hgap : ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1| := by
          rw [abs_of_neg (by linarith)]; linarith
        simp only [h1, Bool.true_and, decide_eq_true_eq]
        exact hgap
      · right
        have hp2_gt : ε / 2 < p2 := by linarith
        have h0 : ok0 = true := hok0 hp2_gt
        obtain ⟨hX, hY⟩ := herr0 h0
        have hβT_gt : ε / 2 < p2 / (p1 + p2) := by
          have hden_pos : 0 < p1 + p2 := by linarith
          have hden_le1 : p1 + p2 ≤ 1 := by linarith
          rw [lt_div_iff₀ hden_pos]; nlinarith
        have hXlo : p2 / (p1 + p2) - ε / 100 ≤ X0 := by linarith [(abs_le.mp hX).1]
        have hYhi : Y0 ≤ ε / 100 := by linarith [(abs_le.mp hY).2]
        have hgap : ε * (1 / 2 - 1 / 50) ≤ |X0 - Y0| := by
          rw [abs_of_pos (by linarith)]; linarith
        simp only [h0, Bool.true_and, decide_eq_true_eq]
        exact hgap
    unfold prop7Decision
    dsimp only
    by_cases hc1 : (ok1 && decide (ε * (1 / 2 - 1 / 50) ≤ |X1 - Y1|)) = true
    · simp only [hc1, ↓reduceIte, decide_eq_false_iff_not]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
      exact hcons1_good hc1.1 hc1.2
    · rcases hsome_cons with h | hc0
      · exact False.elim (hc1 h)
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc0, decide_eq_false_iff_not]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
        exact hcons0_good hc0.1 hc0.2

/-! ## Section 2: Löwner–Heinz, Audenaert Quantum Chernoff Inequality & Helstrom Bounds -/

/-- Trace norm (Schatten 1-norm) `‖H‖₁ = ∑_i |λ_i(H)|` of a finite-dimensional Hermitian matrix. -/
noncomputable def hermitianTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : ℝ :=
  ∑ i : n, |hH.eigenvalues i|

/-- Real matrix power `A^s` of a positive semidefinite matrix via spectral functional calculus. -/
noncomputable def posSemidefPow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (s : ℝ) : Matrix n n ℂ :=
  hA.isHermitian.cfc (fun x => x ^ s)

/-- Quantum Chernoff affinity `Q(ρ, σ) = inf_{s ∈ [0, 1]} Re Tr(ρ^s σ^{1-s})`. -/
noncomputable def quantumChernoffAffinity {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : ℝ :=
  sInf ((fun s => ((posSemidefPow hρ s * posSemidefPow hσ (1 - s)).trace).re) '' Set.Icc (0 : ℝ) 1)

/-- Quantum Chernoff distance `C_Q(ρ, σ) = -ln Q(ρ, σ)`. -/
noncomputable def quantumChernoffDist {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : ℝ :=
  -Real.log (quantumChernoffAffinity hρ hσ)

/-- `t`-fold Kronecker tensor power `A^{⊗t}` on `Fin t → n`. -/
def tensorPowMatrix {n : Type*} (A : Matrix n n ℂ) (t : ℕ) :
    Matrix (Fin t → n) (Fin t → n) ℂ :=
  Matrix.of fun f g => ∏ k : Fin t, A (f k) (g k)

/-! ### Private spectral & functional-calculus helpers -/

private lemma hermitian_cfc_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  change star (hA.cfc f) = hA.cfc f
  simp only [Matrix.IsHermitian.cfc, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma hermitian_cfc_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 1; ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma hermitian_cfc_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_add, diagonal_add]
  congr 1; ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma hermitian_cfc_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f - hA.cfc g = hA.cfc (fun x => f x - g x) := by
  simp only [Matrix.IsHermitian.cfc, ← map_sub, diagonal_sub]
  congr 1; ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma hermitian_cfc_id {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.cfc id = A :=
  hA.spectral_theorem.symm

private lemma hermitian_cfc_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => 1) = 1 := by
  simp only [Matrix.IsHermitian.cfc]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hA.eigenvalues) =
      (1 : Matrix n n ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [hdiag, map_one]

private lemma hermitian_cfc_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hA.cfc f = hA.cfc g := by
  simp only [Matrix.IsHermitian.cfc]
  congr 1; ext i j
  by_cases h : i = j
  · subst h; simp [hfg i]
  · simp [h]

private lemma hermitian_cfc_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i : n, (f (hA.eigenvalues i) : ℂ) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

private lemma hermitian_cfc_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (hA.cfc f).PosSemidef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) : Matrix n n ℂ).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; simp [hf i]
  simpa [star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n ℂ)

private lemma hermitian_cfc_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) :
    (hA.cfc f).PosDef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) : Matrix n n ℂ).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; simp [hf i]
  exact Unitary.isUnit_coe.posDef_star_right_conjugate_iff.mpr hd

/-- Uniqueness of `cfc` on any unitary diagonalization `M = U * diagonal(d) * Uᴴ`. -/
private lemma cfc_eq_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hdiag : M = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (RCLike.ofReal ∘ d)))
    (f : ℝ → ℝ) :
    hM.cfc f = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (RCLike.ofReal ∘ f ∘ d)) := by
  have hd_mem : ∀ i, d i ∈ spectrum ℝ M := by
    intro i
    rw [hdiag, ← spectrum.algebraMap_mem_iff ℂ]
    simp only [Unitary.conjStarAlgAut_apply, Unitary.spectrum_star_right_conjugate]
    simp [spectrum_diagonal]
  let φ : C(spectrum ℝ M, ℝ) →⋆ₐ[ℝ] Matrix n n ℂ :=
    { toFun := fun g => Unitary.conjStarAlgAut ℂ _ U
        (Matrix.diagonal (RCLike.ofReal ∘ g ∘ fun i => ⟨d i, hd_mem i⟩))
      map_zero' := by simp [Pi.zero_def, Function.comp_def]
      map_one' := by simp [Pi.one_def, Function.comp_def]
      map_mul' := fun g₁ g₂ => by
        simp only [ContinuousMap.coe_mul, ← map_mul, diagonal_mul_diagonal, Function.comp_apply]; rfl
      map_add' := fun g₁ g₂ => by
        simp only [ContinuousMap.coe_add, ← map_add, diagonal_add, Function.comp_apply]; rfl
      commutes' := fun r => by
        simp only [Function.comp_def, algebraMap_apply, smul_eq_mul, mul_one]
        rw [← mul_one (algebraMap _ _ _), ← Unitary.coe_mul_star_self U,
          ← Algebra.left_comm, Unitary.coe_star, ← mul_assoc, Unitary.conjStarAlgAut_apply]
        rfl
      map_star' := fun g => by
        simp only [star_trivial, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose,
          Pi.star_def, Function.comp_apply, RCLike.star_def, RCLike.conj_ofReal]
        rfl }
  have hφ_cont : Continuous φ := by
    have hlin : Continuous (fun g : C(spectrum ℝ M, ℝ) =>
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ g ∘ fun i => ⟨d i, hd_mem i⟩)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        exact Complex.continuous_ofReal.comp (continuous_eval_const _)
      · simp only [Matrix.diagonal_apply_ne _ h]; exact continuous_const
    have hconj : Continuous (fun X : Matrix n n ℂ => (U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hconj.comp hlin
  have hφ_id : φ (.restrict (spectrum ℝ M) (.id ℝ)) = M := by
    change Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (RCLike.ofReal ∘ d)) = M
    exact hdiag.symm
  have hM' : IsSelfAdjoint M := hM
  have hhom : cfcHom (R := ℝ) hM' = φ :=
    cfcHom_eq_of_continuous_of_map_id hM' φ hφ_cont hφ_id
  rw [← hM.cfc_eq f, cfc_apply f M hM' (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop),
    hhom]
  rfl

private lemma hermitian_dotProduct_mulVec_im_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have hst : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hAij : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
    rw [hAij]; ring
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma posSemidef_of_re_dotProduct_nonneg {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hre : ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA (fun x => ?_)
  rw [Complex.nonneg_iff]
  exact ⟨hre x, (hermitian_dotProduct_mulVec_im_zero hA x).symm⟩

private lemma trace_conjTranspose_mul_self_eq {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (Xᴴ * X).trace = ∑ i : n, ∑ j : n, ((‖X j i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma trace_conjTranspose_mul_self_re_nonneg {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  rw [trace_conjTranspose_mul_self_eq]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

private lemma posSemidef_trace_mul_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  let R := hP.isHermitian.cfc Real.sqrt
  let S := hQ.isHermitian.cfc Real.sqrt
  have hR_sq : R * R = P := by
    rw [hermitian_cfc_mul]
    have h1 : hP.isHermitian.cfc (fun x => Real.sqrt x * Real.sqrt x) = hP.isHermitian.cfc id :=
      hermitian_cfc_congr hP.isHermitian (fun i => Real.mul_self_sqrt (hP.eigenvalues_nonneg i))
    rw [h1, hermitian_cfc_id]
  have hS_sq : S * S = Q := by
    rw [hermitian_cfc_mul]
    have h1 : hQ.isHermitian.cfc (fun x => Real.sqrt x * Real.sqrt x) = hQ.isHermitian.cfc id :=
      hermitian_cfc_congr hQ.isHermitian (fun i => Real.mul_self_sqrt (hQ.eigenvalues_nonneg i))
    rw [h1, hermitian_cfc_id]
  have hRH : Rᴴ = R := hermitian_cfc_isHermitian hP.isHermitian Real.sqrt
  have hSH : Sᴴ = S := hermitian_cfc_isHermitian hQ.isHermitian Real.sqrt
  have htr : (P * Q).trace = ((R * S)ᴴ * (R * S)).trace := by
    rw [← hR_sq, ← hS_sq, Matrix.conjTranspose_mul, hRH, hSH]
    calc (R * R * (S * S)).trace = (R * R * S * S).trace := by simp [Matrix.mul_assoc]
      _ = (S * (R * R * S)).trace := Matrix.trace_mul_comm _ _
      _ = (S * R * (R * S)).trace := by simp [Matrix.mul_assoc]
  rw [htr]
  exact trace_conjTranspose_mul_self_re_nonneg (R * S)

private lemma hs_cauchy_schwarz {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    |(Xᴴ * Y).trace.re| ≤
      Real.sqrt (Xᴴ * X).trace.re * Real.sqrt (Yᴴ * Y).trace.re := by
  set a : ℝ := (Xᴴ * X).trace.re
  set b : ℝ := (Xᴴ * Y).trace.re
  set c : ℝ := (Yᴴ * Y).trace.re
  have ha : 0 ≤ a := trace_conjTranspose_mul_self_re_nonneg X
  have hc : 0 ≤ c := trace_conjTranspose_mul_self_re_nonneg Y
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    let Z : Matrix n n ℂ := X + (t : ℂ) • Y
    have hnn := trace_conjTranspose_mul_self_re_nonneg Z
    have hZ : (Zᴴ * Z).trace.re = a + 2 * t * b + t ^ 2 * c := by
      have hconj : Zᴴ = Xᴴ + (t : ℂ) • Yᴴ := by
        simp [Z, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
      have hmul : Zᴴ * Z = Xᴴ * X + (t : ℂ) • (Xᴴ * Y) + (t : ℂ) • (Yᴴ * X) +
          ((t * t : ℝ) : ℂ) • (Yᴴ * Y) := by
        rw [hconj]
        simp only [Z, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          smul_smul]
        push_cast; abel
      have hsym : (Yᴴ * X).trace.re = (Xᴴ * Y).trace.re := by
        have hst : ((Yᴴ * X).trace) = star ((Xᴴ * Y).trace) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hst]; simp
      rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
      simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hsym]
      simp only [a, b, c]; ring
    linarith
  have hsq : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · have hlin : ∀ t : ℝ, 0 ≤ a + 2 * t * b := fun t => by
        have := hquad t; rw [hc0, mul_zero, add_zero] at this; exact this
      have hb0 : b = 0 := by
        by_contra hb_ne
        have hbad := hlin (-(a + 1) / (2 * b))
        have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [hb_ne]; ring
        linarith
      rw [hb0, hc0]; norm_num
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hmin := hquad (-b / c)
      have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
        field_simp [ne_of_gt hc_pos]; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha] at hsqrt
  exact hsqrt

private lemma posSemidefPow_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    posSemidefPow hA 0 = 1 := by
  unfold posSemidefPow
  have h1 : hA.isHermitian.cfc (fun x => x ^ (0 : ℝ)) = hA.isHermitian.cfc (fun _ => 1) :=
    hermitian_cfc_congr hA.isHermitian (fun i => Real.rpow_zero _)
  rw [h1, hermitian_cfc_one]

private lemma posSemidefPow_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    posSemidefPow hA 1 = A := by
  unfold posSemidefPow
  have h1 : hA.isHermitian.cfc (fun x => x ^ (1 : ℝ)) = hA.isHermitian.cfc id :=
    hermitian_cfc_congr hA.isHermitian (fun i => Real.rpow_one _)
  rw [h1, hermitian_cfc_id]

private lemma posSemidefPow_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (s : ℝ) :
    (posSemidefPow hA s).PosSemidef :=
  hermitian_cfc_posSemidef hA.isHermitian (fun i => Real.rpow_nonneg (hA.eigenvalues_nonneg i) s)

private lemma posSemidefPow_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (s : ℝ) :
    (posSemidefPow hA.posSemidef s).PosDef :=
  hermitian_cfc_posDef hA.isHermitian (fun i => Real.rpow_pos_of_pos (hA.eigenvalues_pos i) s)

private lemma posSemidefPow_mul_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (a b : ℝ) :
    posSemidefPow hA.posSemidef a * posSemidefPow hA.posSemidef b =
      posSemidefPow hA.posSemidef (a + b) := by
  unfold posSemidefPow
  rw [hermitian_cfc_mul]
  exact hermitian_cfc_congr hA.isHermitian
    (fun i => (Real.rpow_add (hA.eigenvalues_pos i) a b).symm)

private lemma posSemidefPow_mul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    posSemidefPow hA s * posSemidefPow hA (1 - s) = A := by
  unfold posSemidefPow
  rw [hermitian_cfc_mul]
  have h1 : hA.isHermitian.cfc (fun x => x ^ s * x ^ (1 - s)) = hA.isHermitian.cfc id := by
    apply hermitian_cfc_congr hA.isHermitian
    intro i
    have hnn := hA.eigenvalues_nonneg i
    by_cases h0 : hA.isHermitian.eigenvalues i = 0
    · rw [h0, id_eq]
      by_cases hs_z : s = 0
      · subst hs_z; simp
      · by_cases hs_o : s = 1
        · subst hs_o; simp
        · rw [Real.zero_rpow hs_z, zero_mul]
    · have hpos : 0 < hA.isHermitian.eigenvalues i := lt_of_le_of_ne hnn (Ne.symm h0)
      rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one, id_eq]
  rw [h1, hermitian_cfc_id]

private lemma vecNormSq_eq_dotProduct {n : Type*} [Fintype n] (v : n → ℂ) :
    (vecNormSq v : ℂ) = star v ⬝ᵥ v := by
  unfold vecNormSq dotProduct
  push_cast
  apply Finset.sum_congr rfl; intro i _
  simp only [Pi.star_apply]
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma vecNormSq_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma vecNormSq_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℂ) :
    vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hle : ‖v i‖ ^ 2 ≤ vecNormSq v :=
      Finset.single_le_sum (fun j _ => sq_nonneg (‖v j‖)) (Finset.mem_univ i)
    have h0 : ‖v i‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl; simp [vecNormSq]

private lemma dotProduct_re_cauchy_schwarz {n : Type*} [Fintype n] (u v : n → ℂ) :
    |(star u ⬝ᵥ v).re| ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  have hquad : ∀ t : ℝ, 0 ≤ vecNormSq u + 2 * t * (star u ⬝ᵥ v).re + t ^ 2 * vecNormSq v := by
    intro t
    have hnn := vecNormSq_nonneg (fun i => u i + (t : ℂ) * v i)
    have hexp : (vecNormSq (fun i => u i + (t : ℂ) * v i) : ℂ) =
        (vecNormSq u : ℂ) + (t : ℂ) * (star u ⬝ᵥ v) + (t : ℂ) * (star v ⬝ᵥ u) +
        ((t ^ 2 : ℝ) : ℂ) * (vecNormSq v : ℂ) := by
      rw [vecNormSq_eq_dotProduct, vecNormSq_eq_dotProduct, vecNormSq_eq_dotProduct]
      simp only [dotProduct, Pi.star_apply, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; push_cast; ring
    have hre := congrArg Complex.re hexp
    have hsym : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
      have hst : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
        rw [star_dotProduct, star_star, dotProduct_comm]
      have := congrArg Complex.re hst
      simpa [Complex.star_def] using this.symm
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, hsym] at hre
    linarith
  set a := vecNormSq u; set b := (star u ⬝ᵥ v).re; set c := vecNormSq v
  have ha : 0 ≤ a := vecNormSq_nonneg u
  have hc : 0 ≤ c := vecNormSq_nonneg v
  have hsq : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · have hb0 : b = 0 := by
        by_contra hb_ne
        have hbad := hquad (-(a + 1) / (2 * b))
        rw [hc0, mul_zero, add_zero] at hbad
        have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [hb_ne]; ring
        linarith
      rw [hb0, hc0]; norm_num
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hmin := hquad (-b / c)
      have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
        field_simp [ne_of_gt hc_pos]; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha] at hsqrt
  exact hsqrt

/-- Helper identity: `‖M *ᵥ y‖² = Re (yᴴ Mᴴ M y)`. -/
private lemma vecNormSq_mulVec_eq_re {n : Type*} [Fintype n] (M : Matrix n n ℂ) (y : n → ℂ) :
    vecNormSq (M *ᵥ y) = (star y ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ y))).re := by
  have hc : (vecNormSq (M *ᵥ y) : ℂ) = star y ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ y)) := by
    rw [vecNormSq_eq_dotProduct]
    calc star (M *ᵥ y) ⬝ᵥ (M *ᵥ y)
        = ∑ i : n, ∑ j : n, star (y j) * star (M i j) * (M *ᵥ y) i := by
            simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, Finset.sum_mul]
      _ = ∑ j : n, ∑ i : n, star (y j) * (star (M i j) * (M *ᵥ y) i) := by
            rw [Finset.sum_comm]
            simp_rw [mul_assoc]
      _ = star y ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ y)) := by
            simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  simpa using congrArg Complex.re hc

/-- Adjoint contraction lemma: if `‖Mᴴ w‖² ≤ ‖w‖²` for all `w`, then `‖M y‖² ≤ ‖y‖²` for all `y`. -/
private lemma contraction_of_conjTranspose_contraction {n : Type*} [Fintype n]
    {M : Matrix n n ℂ}
    (hM : ∀ w : n → ℂ, vecNormSq (Mᴴ *ᵥ w) ≤ vecNormSq w) :
    ∀ y : n → ℂ, vecNormSq (M *ᵥ y) ≤ vecNormSq y := by
  intro y
  have hid' : vecNormSq (M *ᵥ y) = (star y ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ y))).re :=
    vecNormSq_mulVec_eq_re M y
  have hcs := dotProduct_re_cauchy_schwarz y (Mᴴ *ᵥ (M *ᵥ y))
  have habs : vecNormSq (M *ᵥ y) ≤ |(star y ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ y))).re| := by
    rw [← hid']; exact le_abs_self _
  have hstep1 : vecNormSq (M *ᵥ y) ≤
      Real.sqrt (vecNormSq y) * Real.sqrt (vecNormSq (Mᴴ *ᵥ (M *ᵥ y))) := le_trans habs hcs
  have hstep2 : Real.sqrt (vecNormSq (Mᴴ *ᵥ (M *ᵥ y))) ≤ Real.sqrt (vecNormSq (M *ᵥ y)) :=
    Real.sqrt_le_sqrt (hM (M *ᵥ y))
  have hstep3 : vecNormSq (M *ᵥ y) ≤ Real.sqrt (vecNormSq y) * Real.sqrt (vecNormSq (M *ᵥ y)) :=
    le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (Real.sqrt_nonneg _))
  have hnn_My := vecNormSq_nonneg (M *ᵥ y)
  by_cases h0 : vecNormSq (M *ᵥ y) = 0
  · rw [h0]; exact vecNormSq_nonneg y
  · have hpos : 0 < Real.sqrt (vecNormSq (M *ᵥ y)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hnn_My (Ne.symm h0))
    have hle_sqrt : Real.sqrt (vecNormSq (M *ᵥ y)) ≤ Real.sqrt (vecNormSq y) := by
      nlinarith [Real.mul_self_sqrt hnn_My]
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle_sqrt
    rwa [Real.mul_self_sqrt hnn_My, Real.mul_self_sqrt (vecNormSq_nonneg y)] at hsq

/-- Pedersen midpoint lemma for positive definite matrices:
if `A^s ≤ B^s` and `A^t ≤ B^t`, then `A^{(s+t)/2} ≤ B^{(s+t)/2}`. -/
private lemma loewner_heinz_midpoint_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) {s t : ℝ}
    (hs : (posSemidefPow hB.posSemidef s - posSemidefPow hA.posSemidef s).PosSemidef)
    (ht : (posSemidefPow hB.posSemidef t - posSemidefPow hA.posSemidef t).PosSemidef) :
    (posSemidefPow hB.posSemidef ((s + t) / 2) -
      posSemidefPow hA.posSemidef ((s + t) / 2)).PosSemidef := by
  let Ap : ℝ → Matrix n n ℂ := fun r => posSemidefPow hA.posSemidef r
  let Bp : ℝ → Matrix n n ℂ := fun r => posSemidefPow hB.posSemidef r
  have hApH : ∀ r, (Ap r)ᴴ = Ap r := fun r => (posSemidefPow_posSemidef hA.posSemidef r).isHermitian
  have hBpH : ∀ r, (Bp r)ᴴ = Bp r := fun r => (posSemidefPow_posSemidef hB.posSemidef r).isHermitian
  have hAp_mul : ∀ a b, Ap a * Ap b = Ap (a + b) := posSemidefPow_mul_posDef hA
  have hBp_mul : ∀ a b, Bp a * Bp b = Bp (a + b) := posSemidefPow_mul_posDef hB
  have hBp0 : Bp 0 = 1 := posSemidefPow_zero hB.posSemidef
  -- Helper: A^r ≤ B^r implies ‖A^{r/2} B^{-r/2} w‖² ≤ ‖w‖²
  have hcontr : ∀ r : ℝ, (Bp r - Ap r).PosSemidef →
      ∀ w : n → ℂ, vecNormSq ((Ap (r / 2) * Bp (-(r / 2))) *ᵥ w) ≤ vecNormSq w := by
    intro r hr w
    let K := Ap (r / 2) * Bp (-(r / 2))
    have hKK : Kᴴ * K = Bp (-(r / 2)) * Ap r * Bp (-(r / 2)) := by
      simp only [K, Matrix.conjTranspose_mul, hApH, hBpH, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Ap (r / 2)), hAp_mul, add_halves]
    have hnormK : vecNormSq (K *ᵥ w) = (star w ⬝ᵥ ((Kᴴ * K) *ᵥ w)).re := by
      rw [vecNormSq_mulVec_eq_re K w, mulVec_mulVec]
    have hconj : (1 - Kᴴ * K).PosSemidef := by
      have hsub : 1 - Kᴴ * K = (Bp (-(r / 2)))ᴴ * (Bp r - Ap r) * Bp (-(r / 2)) := by
        rw [hBpH, Matrix.mul_sub, Matrix.sub_mul, ← hKK]
        congr 1
        rw [Matrix.mul_assoc, hBp_mul, show r + -(r / 2) = r / 2 by ring, hBp_mul,
          show -(r / 2) + r / 2 = 0 by ring, hBp0]
      rw [hsub]
      exact hr.conjTranspose_mul_mul_same (Bp (-(r / 2)))
    have hnn := (Complex.nonneg_iff.mp (hconj.dotProduct_mulVec_nonneg w)).1
    have hsplit : (star w ⬝ᵥ ((1 - Kᴴ * K) *ᵥ w)).re =
        vecNormSq w - vecNormSq (K *ᵥ w) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, hnormK,
        ← vecNormSq_eq_dotProduct, Complex.ofReal_re]
    linarith
  have hK : ∀ w : n → ℂ, vecNormSq ((Ap (s / 2) * Bp (-(s / 2))) *ᵥ w) ≤ vecNormSq w :=
    hcontr s hs
  have hL_adj : ∀ w : n → ℂ, vecNormSq ((Bp (-(t / 2)) * Ap (t / 2))ᴴ *ᵥ w) ≤ vecNormSq w := by
    intro w
    have hH : (Bp (-(t / 2)) * Ap (t / 2))ᴴ = Ap (t / 2) * Bp (-(t / 2)) := by
      rw [Matrix.conjTranspose_mul, hApH, hBpH]
    rw [hH]
    exact hcontr t ht w
  have hL : ∀ y : n → ℂ, vecNormSq ((Bp (-(t / 2)) * Ap (t / 2)) *ᵥ y) ≤ vecNormSq y :=
    contraction_of_conjTranspose_contraction hL_adj
  -- Now study M = B^{-u/2} A^u B^{-u/2} where u = (s + t) / 2
  set u : ℝ := (s + t) / 2
  let M : Matrix n n ℂ := Bp (-(u / 2)) * Ap u * Bp (-(u / 2))
  have hMH : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_mul, hApH, hBpH, Matrix.mul_assoc]
  -- Every eigenvalue of M is ≤ 1
  have heig_le : ∀ i : n, hMH.eigenvalues i ≤ 1 := by
    intro i
    let v : n → ℂ := ⇑(hMH.eigenvectorBasis i)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := hMH.eigenvectorBasis.orthonormal.1 i
      have hv0 : hMH.eigenvectorBasis i = 0 := by
        ext j; exact congrFun h0 j
      rw [hv0, norm_zero] at h1; norm_num at h1
    have hMv : M *ᵥ v = (hMH.eigenvalues i : ℂ) • v := by
      simpa [RCLike.real_smul_eq_coe_smul] using hMH.mulVec_eigenvectorBasis i
    set d : ℝ := (t - s) / 4
    let z : n → ℂ := Bp (-d) *ᵥ v
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hback : Bp d *ᵥ z = v := by
        simp only [z, mulVec_mulVec, hBp_mul, add_neg_cancel, hBp0, one_mulVec]
      rw [hz0, mulVec_zero] at hback
      exact hv_ne hback.symm
    -- Key similarity: (B^{-t/2} A^{t/2}) (A^{s/2} B^{-s/2}) B^{-d} = B^{-d} M
    have hsim : (Bp (-(t / 2)) * Ap (t / 2)) * ((Ap (s / 2) * Bp (-(s / 2))) * Bp (-d)) =
        Bp (-d) * M := by
      have hA_eq : Ap (t / 2) * (Ap (s / 2) * (Bp (-(s / 2)) * Bp (-d))) =
          Ap u * Bp (-(u / 2)) := by
        rw [← Matrix.mul_assoc (Ap (t / 2)), hAp_mul, hBp_mul]
        congr 1
        · congr 1; simp only [u]; ring
        · congr 1; simp only [u, d]; ring
      have hB_left : Bp (-(t / 2)) = Bp (-d) * Bp (-(u / 2)) := by
        rw [hBp_mul]; congr 1; simp only [u, d]; ring
      calc (Bp (-(t / 2)) * Ap (t / 2)) * ((Ap (s / 2) * Bp (-(s / 2))) * Bp (-d))
          = Bp (-(t / 2)) * (Ap (t / 2) * (Ap (s / 2) * (Bp (-(s / 2)) * Bp (-d)))) := by
            simp only [Matrix.mul_assoc]
        _ = Bp (-(t / 2)) * (Ap u * Bp (-(u / 2))) := by rw [hA_eq]
        _ = (Bp (-d) * Bp (-(u / 2))) * (Ap u * Bp (-(u / 2))) := by rw [hB_left]
        _ = Bp (-d) * M := by simp only [M, Matrix.mul_assoc]
    have hLKz : (Bp (-(t / 2)) * Ap (t / 2)) *ᵥ ((Ap (s / 2) * Bp (-(s / 2))) *ᵥ z) =
        (hMH.eigenvalues i : ℂ) • z := by
      calc (Bp (-(t / 2)) * Ap (t / 2)) *ᵥ ((Ap (s / 2) * Bp (-(s / 2))) *ᵥ (Bp (-d) *ᵥ v))
          = ((Bp (-(t / 2)) * Ap (t / 2)) * ((Ap (s / 2) * Bp (-(s / 2))) * Bp (-d))) *ᵥ v := by
            simp only [mulVec_mulVec]
        _ = (Bp (-d) * M) *ᵥ v := by rw [hsim]
        _ = Bp (-d) *ᵥ (M *ᵥ v) := by rw [mulVec_mulVec]
        _ = Bp (-d) *ᵥ ((hMH.eigenvalues i : ℂ) • v) := by rw [hMv]
        _ = (hMH.eigenvalues i : ℂ) • z := by rw [mulVec_smul]
    have hnorm_le : vecNormSq ((hMH.eigenvalues i : ℂ) • z) ≤ vecNormSq z := by
      rw [← hLKz]
      exact le_trans (hL _) (hK z)
    have hnorm_smul : vecNormSq ((hMH.eigenvalues i : ℂ) • z) =
        (hMH.eigenvalues i) ^ 2 * vecNormSq z := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    rw [hnorm_smul] at hnorm_le
    have hz_pos : 0 < vecNormSq z :=
      lt_of_le_of_ne (vecNormSq_nonneg z) (Ne.symm (mt (vecNormSq_eq_zero_iff z).mp hz_ne))
    have hsq1 : (hMH.eigenvalues i) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (hMH.eigenvalues i - 1)]
  -- Hence 1 - M is PSD, and conjugating by B^{u/2} yields B^u - A^u PSD!
  have h1mM : (1 - M).PosSemidef := by
    have h1 : 1 - M = hMH.cfc (fun x => 1 - x) := by
      rw [← hermitian_cfc_sub, hermitian_cfc_one]
      change 1 - M = 1 - hMH.cfc id
      rw [hermitian_cfc_id]
    rw [h1]
    exact hermitian_cfc_posSemidef hMH (fun i => by linarith [heig_le i])
  have hconj : Bp u - Ap u = (Bp (u / 2))ᴴ * (1 - M) * Bp (u / 2) := by
    rw [hBpH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBp_mul, add_halves]
    congr 1
    simp only [M, Matrix.mul_assoc]
    rw [hBp_mul, show -(u / 2) + u / 2 = 0 by ring, hBp0, Matrix.mul_one,
      ← Matrix.mul_assoc (Bp (u / 2)), hBp_mul, show u / 2 + -(u / 2) = 0 by ring, hBp0,
      Matrix.one_mul]
  rw [hconj]
  exact h1mM.conjTranspose_mul_mul_same (Bp (u / 2))

private lemma loewner_heinz_dyadic_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) :
    ∀ k m : ℕ, m ≤ 2 ^ k →
      (posSemidefPow hB.posSemidef ((m : ℝ) / (2 : ℝ) ^ k) -
        posSemidefPow hA.posSemidef ((m : ℝ) / (2 : ℝ) ^ k)).PosSemidef := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have h01 : m = 0 ∨ m = 1 := by omega
    rcases h01 with rfl | rfl
    · simp only [Nat.cast_zero, pow_zero, div_one, posSemidefPow_zero, sub_self]
      exact Matrix.PosSemidef.zero
    · simp only [Nat.cast_one, pow_zero, div_one, posSemidefPow_one]
      exact hAB
  | succ k ih =>
    intro m hm
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hj : j ≤ 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hrew : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (j : ℝ) / (2 : ℝ) ^ k := by
        push_cast; rw [pow_succ]; ring
      rw [hrew]
      exact ih j hj
    · have hj1 : j + 1 ≤ 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hj : j ≤ 2 ^ k := Nat.le_of_succ_le hj1
      have hrew : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) =
          ((j : ℝ) / (2 : ℝ) ^ k + ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) / 2 := by
        push_cast; rw [pow_succ]; ring
      rw [hrew]
      exact loewner_heinz_midpoint_posDef hA hB (ih j hj) (ih (j + 1) hj1)

private lemma loewner_heinz_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (posSemidefPow hB.posSemidef s - posSemidefPow hA.posSemidef s).PosSemidef := by
  have hH : (posSemidefPow hB.posSemidef s - posSemidefPow hA.posSemidef s).IsHermitian :=
    (posSemidefPow_posSemidef hB.posSemidef s).isHermitian.sub
      (posSemidefPow_posSemidef hA.posSemidef s).isHermitian
  apply posSemidef_of_re_dotProduct_nonneg hH
  intro x
  -- Approximate s by dyadic rationals s_k = ⌊s * 2^k⌋₊ / 2^k → s
  let m : ℕ → ℕ := fun k => Nat.floor (s * (2 : ℝ) ^ k)
  let sk : ℕ → ℝ := fun k => (m k : ℝ) / (2 : ℝ) ^ k
  have hsk_le : ∀ k, m k ≤ 2 ^ k := by
    intro k
    have h1 : s * (2 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    exact Nat.floor_le_of_le h1
  have hsk_tendsto : Filter.Tendsto sk Filter.atTop (nhds s) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlo : (m k : ℝ) ≤ s * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hhi : s * (2 : ℝ) ^ k < (m k : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |sk k - s| < 1 / (2 : ℝ) ^ k := by
      have h1 : sk k - s ≤ 0 := by
        simp only [sk]; rw [sub_nonpos, div_le_iff₀ h2pos]; exact hlo
      have h2 : s - sk k < 1 / (2 : ℝ) ^ k := by
        simp only [sk]
        rw [show s - (m k : ℝ) / (2 : ℝ) ^ k = (s * (2 : ℝ) ^ k - (m k : ℝ)) / (2 : ℝ) ^ k by
          field_simp [ne_of_gt h2pos]]
        exact div_lt_div_of_pos_right (by linarith) h2pos
      rw [abs_of_nonpos h1]; linarith
    have h2gt : (1 / ε : ℝ) < (2 : ℝ) ^ k := by
      have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hnat : (k : ℝ) < (2 : ℝ) ^ k := by
        have : k < 2 ^ k := Nat.lt_two_pow_self
        exact_mod_cast this
      linarith
    have hinv : 1 / (2 : ℝ) ^ k < ε := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hε).mp h2gt
      linarith
    linarith
  -- Continuity of r ↦ (star x ⬝ᵥ ((B^r - A^r) *ᵥ x)).re
  let q : ℝ → ℝ := fun r =>
    (star x ⬝ᵥ ((posSemidefPow hB.posSemidef r - posSemidefPow hA.posSemidef r) *ᵥ x)).re
  have hq_cont : Continuous q := by
    have hmat_cont : ∀ {M : Matrix n n ℂ} (hM : M.PosDef),
        Continuous (fun r : ℝ => posSemidefPow hM.posSemidef r) := by
      intro M hM
      unfold posSemidefPow Matrix.IsHermitian.cfc
      have hdiag_cont : Continuous (fun r : ℝ =>
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (fun x : ℝ => x ^ r) ∘ hM.isHermitian.eigenvalues)) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          exact Complex.continuous_ofReal.comp
            (continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt (hM.eigenvalues_pos i))))
        · simp only [Matrix.diagonal_apply_ne _ h]; exact continuous_const
      exact (continuous_const.mul hdiag_cont).mul continuous_const
    have hdiff : Continuous (fun r : ℝ => posSemidefPow hB.posSemidef r - posSemidefPow hA.posSemidef r) :=
      (hmat_cont hB).sub (hmat_cont hA)
    have hdot : Continuous (fun M : Matrix n n ℂ => (star x ⬝ᵥ (M *ᵥ x)).re) := by
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, mulVec]
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ => ?_
      have hentry : Continuous (fun M : Matrix n n ℂ => M i j) :=
        (continuous_apply (A := fun _ => ℂ) j).comp (continuous_apply (A := fun _ => n → ℂ) i)
      exact hentry.mul continuous_const
    exact hdot.comp hdiff
  have hq_nn : ∀ k, 0 ≤ q (sk k) := fun k =>
    (Complex.nonneg_iff.mp ((loewner_heinz_dyadic_posDef hA hB hAB k (m k) (hsk_le k)).dotProduct_mulVec_nonneg x)).1
  exact ge_of_tendsto (hq_cont.continuousAt.tendsto.comp hsk_tendsto)
    (Filter.Eventually.of_forall hq_nn)

/-- **Löwner–Heinz Operator Monotonicity Theorem** (first-principles Pedersen dyadic proof):
For any finite-dimensional positive semidefinite matrices `0 ≤ A ≤ B` and any `s ∈ [0, 1]`,
  `A^s ≤ B^s` (i.e., `B^s - A^s` is positive semidefinite). -/
theorem loewner_heinz_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : (B - A).PosSemidef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (posSemidefPow hB s - posSemidefPow hA s).PosSemidef := by
  by_cases hs_zero : s = 0
  · subst hs_zero
    rw [posSemidefPow_zero, posSemidefPow_zero, sub_self]
    exact Matrix.PosSemidef.zero
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
  have hH : (posSemidefPow hB s - posSemidefPow hA s).IsHermitian :=
    (posSemidefPow_posSemidef hB s).isHermitian.sub (posSemidefPow_posSemidef hA s).isHermitian
  apply posSemidef_of_re_dotProduct_nonneg hH
  intro x
  -- Perturb by ε_k = 1 / (k + 1) > 0: A_k = A + ε_k I > 0, B_k = B + ε_k I > 0, B_k - A_k = B - A ≥ 0
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
  have hshift_cfc : ∀ {M : Matrix n n ℂ} (hM : M.PosSemidef) (c : ℝ) (hc : 0 < c),
      ∃ hMc : (M + (c : ℂ) • (1 : Matrix n n ℂ)).PosDef,
        posSemidefPow hMc.posSemidef s = hM.isHermitian.cfc (fun y => (y + c) ^ s) := by
    intro M hM c hc
    have hcI : ((c : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
      have h1 : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
      have hcC : (0 : ℂ) < (c : ℂ) := by exact_mod_cast hc
      exact h1.smul hcC
    have hMc : (M + (c : ℂ) • (1 : Matrix n n ℂ)).PosDef := hcI.posSemidef_add hM
    refine ⟨hMc, ?_⟩
    have hdiag : M + (c : ℂ) • (1 : Matrix n n ℂ) =
        Unitary.conjStarAlgAut ℂ _ hM.isHermitian.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ (fun i => hM.isHermitian.eigenvalues i + c))) := by
      have hI : (c : ℂ) • (1 : Matrix n n ℂ) =
          Unitary.conjStarAlgAut ℂ _ hM.isHermitian.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ (fun _ : n => c))) := by
        have hdiag_c : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : n => c)) =
            (c : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hdiag_c, map_smul, map_one]
      conv_lhs => rw [hM.isHermitian.spectral_theorem, hI]
      rw [← map_add, Matrix.diagonal_add]
      congr 1; ext i j; by_cases h : i = j <;> simp [h]
    exact cfc_eq_of_unitary_diag hMc.isHermitian hM.isHermitian.eigenvectorUnitary
      (fun i => hM.isHermitian.eigenvalues i + c) hdiag (fun y => y ^ s)
  -- Sequence of quadratic forms at ε_k ≥ 0 converges to target quadratic form
  let qA : ℝ → ℝ := fun c => (star x ⬝ᵥ (hA.isHermitian.cfc (fun y => (y + c) ^ s) *ᵥ x)).re
  let qB : ℝ → ℝ := fun c => (star x ⬝ᵥ (hB.isHermitian.cfc (fun y => (y + c) ^ s) *ᵥ x)).re
  have hq_nn : ∀ k : ℕ, 0 ≤ qB (ε k) - qA (ε k) := by
    intro k
    obtain ⟨hAk, hAk_eq⟩ := hshift_cfc hA (ε k) (hε_pos k)
    obtain ⟨hBk, hBk_eq⟩ := hshift_cfc hB (ε k) (hε_pos k)
    have hdiff : (B + ((ε k : ℝ) : ℂ) • 1) - (A + ((ε k : ℝ) : ℂ) • 1) = B - A := by abel
    have hle := loewner_heinz_posDef hAk hBk (hdiff ▸ hAB) hs0 hs1
    have hnn := (Complex.nonneg_iff.mp (hle.dotProduct_mulVec_nonneg x)).1
    rw [hAk_eq, hBk_eq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
    exact hnn
  have hcont_shift : ∀ {M : Matrix n n ℂ} (hM : M.PosSemidef),
      Continuous (fun c : ℝ => (star x ⬝ᵥ (hM.isHermitian.cfc (fun y => (y + c) ^ s) *ᵥ x)).re) := by
    intro M hM
    have hmat : Continuous (fun c : ℝ => hM.isHermitian.cfc (fun y => (y + c) ^ s)) := by
      unfold Matrix.IsHermitian.cfc
      have hdiag_cont : Continuous (fun c : ℝ =>
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (fun y : ℝ => (y + c) ^ s) ∘ hM.isHermitian.eigenvalues)) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          exact Complex.continuous_ofReal.comp
            ((Real.continuous_rpow_const hs0).comp (continuous_const.add continuous_id))
        · simp only [Matrix.diagonal_apply_ne _ h]; exact continuous_const
      exact (continuous_const.mul hdiag_cont).mul continuous_const
    have hdot : Continuous (fun X : Matrix n n ℂ => (star x ⬝ᵥ (X *ᵥ x)).re) := by
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, mulVec]
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ => ?_
      have hentry : Continuous (fun X : Matrix n n ℂ => X i j) :=
        (continuous_apply (A := fun _ => ℂ) j).comp (continuous_apply (A := fun _ => n → ℂ) i)
      exact hentry.mul continuous_const
    exact hdot.comp hmat
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : 0 ≤ qB 0 - qA 0 :=
    ge_of_tendsto (((hcont_shift hB).sub (hcont_shift hA)).continuousAt.tendsto.comp hε_tendsto)
      (Filter.Eventually.of_forall hq_nn)
  have h0_eq : qB 0 - qA 0 =
      (star x ⬝ᵥ ((posSemidefPow hB s - posSemidefPow hA s) *ᵥ x)).re := by
    simp only [qA, qB, add_zero, posSemidefPow]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  linarith

/-- **Audenaert et al. (2007) Theorem 1 (Quantum Chernoff Trace-Norm Inequality)**:
For ANY finite-dimensional positive semidefinite matrices `A, B : Matrix n n ℂ` and ANY `s ∈ [0, 1]`,
  `Tr(A) + Tr(B) - ‖A - B‖₁ ≤ 2 * Re Tr(A^s B^{1-s})`. -/
theorem audenaert_trace_norm_inequality {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    A.trace.re + B.trace.re - hermitianTraceNorm (hA.isHermitian.sub hB.isHermitian) ≤
      2 * ((posSemidefPow hA s * posSemidefPow hB (1 - s)).trace).re := by
  set hD : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  let Dpos : Matrix n n ℂ := hD.cfc (fun x => max x 0)
  let Dneg : Matrix n n ℂ := hD.cfc (fun x => max (-x) 0)
  have hDpos_psd : Dpos.PosSemidef := hermitian_cfc_posSemidef hD (fun _ => le_max_right _ _)
  have hDneg_psd : Dneg.PosSemidef := hermitian_cfc_posSemidef hD (fun _ => le_max_right _ _)
  have hD_split : Dpos - Dneg = A - B := by
    rw [hermitian_cfc_sub]
    have h1 : hD.cfc (fun x => max x 0 - max (-x) 0) = hD.cfc id :=
      hermitian_cfc_congr hD (fun i => by
        rcases le_total 0 (hD.eigenvalues i) with h | h
        · simp [max_eq_left h, max_eq_right (by linarith : -hD.eigenvalues i ≤ 0)]
        · simp [max_eq_right h, max_eq_left (by linarith : 0 ≤ -hD.eigenvalues i)])
    rw [h1, hermitian_cfc_id]
  have hD_abs_tr : (Dpos + Dneg).trace.re = hermitianTraceNorm hD := by
    rw [hermitian_cfc_add, hermitian_cfc_trace]
    simp only [Complex.re_sum, Complex.ofReal_re, hermitianTraceNorm]
    apply Finset.sum_congr rfl; intro i _
    rcases le_total 0 (hD.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  -- Define C = A + Dneg = B + Dpos ≥ A, B
  let C : Matrix n n ℂ := A + Dneg
  have hC_eq_B : C = B + Dpos := by
    have : A + Dneg - (B + Dpos) = (A - B) - (Dpos - Dneg) := by abel
    rw [hD_split, sub_self] at this
    exact sub_eq_zero.mp this
  have hC_psd : C.PosSemidef := hA.add hDneg_psd
  have hCA : (C - A).PosSemidef := by
    have : C - A = Dneg := by simp [C]
    rw [this]; exact hDneg_psd
  have hCB : (C - B).PosSemidef := by
    have : C - B = Dpos := by rw [hC_eq_B]; abel
    rw [this]; exact hDpos_psd
  have h2C_tr : 2 * C.trace.re = A.trace.re + B.trace.re + hermitianTraceNorm hD := by
    have h1 : C.trace.re = A.trace.re + Dneg.trace.re := by simp [C, Matrix.trace_add]
    have h2 : C.trace.re = B.trace.re + Dpos.trace.re := by rw [hC_eq_B]; simp [Matrix.trace_add]
    have h3 : Dpos.trace.re + Dneg.trace.re = hermitianTraceNorm hD := by
      rw [← hD_abs_tr, Matrix.trace_add, Complex.add_re]
    linarith
  -- Apply Löwner–Heinz to 0 ≤ A ≤ C and 0 ≤ B ≤ C for exponents s and 1 - s
  have hCs_ge_As : (posSemidefPow hC_psd s - posSemidefPow hA s).PosSemidef :=
    loewner_heinz_rpow hA hC_psd hCA hs0 hs1
  have hC1ms_ge_B1ms : (posSemidefPow hC_psd (1 - s) - posSemidefPow hB (1 - s)).PosSemidef :=
    loewner_heinz_rpow hB hC_psd hCB (by linarith) (by linarith)
  have hCs_ge_Bs : (posSemidefPow hC_psd s - posSemidefPow hB s).PosSemidef :=
    loewner_heinz_rpow hB hC_psd hCB hs0 hs1
  have hC1ms_ge_A1ms : (posSemidefPow hC_psd (1 - s) - posSemidefPow hA (1 - s)).PosSemidef :=
    loewner_heinz_rpow hA hC_psd hCA (by linarith) (by linarith)
  -- Three nonnegative PSD-product traces!
  have ht1 := posSemidef_trace_mul_re_nonneg hCs_ge_As hC1ms_ge_B1ms
  have ht2 := posSemidef_trace_mul_re_nonneg hCs_ge_Bs (posSemidefPow_posSemidef hB (1 - s))
  have ht3 := posSemidef_trace_mul_re_nonneg (posSemidefPow_posSemidef hA s) hC1ms_ge_A1ms
  have hCC : posSemidefPow hC_psd s * posSemidefPow hC_psd (1 - s) = C :=
    posSemidefPow_mul_one_sub hC_psd hs0 hs1
  have hAA : posSemidefPow hA s * posSemidefPow hA (1 - s) = A :=
    posSemidefPow_mul_one_sub hA hs0 hs1
  have hBB : posSemidefPow hB s * posSemidefPow hB (1 - s) = B :=
    posSemidefPow_mul_one_sub hB hs0 hs1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hCC, hAA, hBB]
    at ht1 ht2 ht3
  linarith

/-- **Unconditional Proposition 5 (`c004`, Section 4 Eqs. (19)–(21))**:
Discharges Audenaert et al. [20] Eq. (6) from first principles: for ANY finite-dimensional density
matrices `ρ, σ : Matrix n n ℂ` (`PosSemidef`, `trace = 1`) with `d₁ = ‖ρ - σ‖₁ ≤ 1`,
  `1 - d₁ / 2 ≤ Q(ρ, σ)` and `C_Q(ρ, σ) ≤ -ln(1 - d₁ / 2) ≤ d₁`. -/
theorem proposition5_unconditional_chernoff_le_trace_norm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hd1 : hermitianTraceNorm (hρ.isHermitian.sub hσ.isHermitian) ≤ 1) :
    let d₁ := hermitianTraceNorm (hρ.isHermitian.sub hσ.isHermitian)
    1 - d₁ / 2 ≤ quantumChernoffAffinity hρ hσ ∧
    quantumChernoffDist hρ hσ ≤ -Real.log (1 - d₁ / 2) ∧
    quantumChernoffDist hρ hσ ≤ d₁ := by
  dsimp only
  set d₁ := hermitianTraceNorm (hρ.isHermitian.sub hσ.isHermitian)
  have hd0 : 0 ≤ d₁ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hQ_ge : 1 - d₁ / 2 ≤ quantumChernoffAffinity hρ hσ := by
    unfold quantumChernoffAffinity
    apply le_csInf
    · exact ⟨_, ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have haud := audenaert_trace_norm_inequality hρ hσ hs0 hs1
      rw [hρ1, hσ1] at haud
      simp only [Complex.one_re] at haud
      linarith
  have hpos : 0 < 1 - d₁ / 2 := by linarith
  have hlog : Real.log (1 - d₁ / 2) ≤ Real.log (quantumChernoffAffinity hρ hσ) :=
    Real.log_le_log hpos hQ_ge
  have hCQ_le_log : quantumChernoffDist hρ hσ ≤ -Real.log (1 - d₁ / 2) := by
    unfold quantumChernoffDist; linarith
  have hp5 := proposition5_chernoff_le_trace_norm hd0 hd1
  exact ⟨hQ_ge, hCQ_le_log, le_trans hCQ_le_log (le_trans hp5.1 hp5.2)⟩

/-- **Exact Helstrom POVM Lower Bound**:
For ANY density matrices `ρ, σ : Matrix n n ℂ` (`PosSemidef`, `trace = 1`) and ANY POVM element
`M` (`0 ≤ M ≤ 1`), the average hypothesis-testing error satisfies
  `(1/2) (1 - ‖ρ - σ‖₁ / 2) ≤ (1/2) (Re Tr((1 - M) ρ) + Re Tr(M σ))`. -/
theorem helstrom_povm_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ M : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    (1 / 2 : ℝ) * (1 - hermitianTraceNorm (hρ.isHermitian.sub hσ.isHermitian) / 2) ≤
      (1 / 2 : ℝ) * (((1 - M) * ρ).trace.re + (M * σ).trace.re) := by
  set hD : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let Dpos := hD.cfc (fun x => max x 0)
  let Dneg := hD.cfc (fun x => max (-x) 0)
  have hDpos_psd : Dpos.PosSemidef := hermitian_cfc_posSemidef hD (fun _ => le_max_right _ _)
  have hDneg_psd : Dneg.PosSemidef := hermitian_cfc_posSemidef hD (fun _ => le_max_right _ _)
  have hD_split : Dpos - Dneg = ρ - σ := by
    rw [hermitian_cfc_sub]
    have h1 : hD.cfc (fun x => max x 0 - max (-x) 0) = hD.cfc id :=
      hermitian_cfc_congr hD (fun i => by
        rcases le_total 0 (hD.eigenvalues i) with h | h
        · simp [max_eq_left h, max_eq_right (by linarith : -hD.eigenvalues i ≤ 0)]
        · simp [max_eq_right h, max_eq_left (by linarith : 0 ≤ -hD.eigenvalues i)])
    rw [h1, hermitian_cfc_id]
  have hD_abs : (Dpos + Dneg).trace.re = hermitianTraceNorm hD := by
    rw [hermitian_cfc_add, hermitian_cfc_trace]
    simp only [Complex.re_sum, Complex.ofReal_re, hermitianTraceNorm]
    apply Finset.sum_congr rfl; intro i _
    rcases le_total 0 (hD.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  have hD_tr0 : Dpos.trace.re - Dneg.trace.re = 0 := by
    have : (Dpos - Dneg).trace = (ρ - σ).trace := congrArg Matrix.trace hD_split
    rw [Matrix.trace_sub, Matrix.trace_sub, hρ1, hσ1, sub_self] at this
    have hre := congrArg Complex.re this
    simpa using hre
  have hDpos_tr : Dpos.trace.re = hermitianTraceNorm hD / 2 := by
    rw [Matrix.trace_add, Complex.add_re] at hD_abs; linarith
  -- Tr(M (ρ - σ)) = Tr(M Dpos) - Tr(M Dneg) ≤ Tr(M Dpos) ≤ Tr(Dpos) = ‖ρ - σ‖₁ / 2
  have h1 : 0 ≤ (M * Dneg).trace.re := posSemidef_trace_mul_re_nonneg hM0 hDneg_psd
  have h2 : 0 ≤ ((1 - M) * Dpos).trace.re := posSemidef_trace_mul_re_nonneg hM1 hDpos_psd
  have hM_diff : (M * (ρ - σ)).trace.re ≤ Dpos.trace.re := by
    rw [← hD_split, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h2
    linarith
  have herr_eq : ((1 - M) * ρ).trace.re + (M * σ).trace.re = 1 - (M * (ρ - σ)).trace.re := by
    have h1' : (1 - M) * ρ = ρ - M * ρ := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1', Matrix.trace_sub, hρ1, Complex.sub_re, Complex.one_re,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  rw [herr_eq]
  linarith

/-- **Exact Pure-State Trace Distance** via the cubic identity `(P - Q)³ = (1 - F)(P - Q)`:
for any two unit vectors `ϕ₁, ϕ₂ : n → ℂ`,
  `‖|ϕ₁⟩⟨ϕ₁| - |ϕ₂⟩⟨ϕ₂|‖₁ = 2 √(1 - |⟨ϕ₁|ϕ₂⟩|²)`. -/
theorem pureProj_sub_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {ϕ₁ ϕ₂ : n → ℂ} (h1 : vecNormSq ϕ₁ = 1) (h2 : vecNormSq ϕ₂ = 1) :
    let P1 := pureProj ϕ₁
    let P2 := pureProj ϕ₂
    have hH : (P1 - P2).IsHermitian := by
      have hP : ∀ ψ : n → ℂ, (pureProj ψ).IsHermitian := fun ψ => by
        ext i j; simp [Matrix.conjTranspose_apply, pureProj, mul_comm]
      exact (hP ϕ₁).sub (hP ϕ₂)
    hermitianTraceNorm hH = 2 * Real.sqrt (1 - ‖∑ i : n, star (ϕ₁ i) * ϕ₂ i‖ ^ 2) := by
  intro P1 P2 hH
  set ip : ℂ := ∑ i : n, star (ϕ₁ i) * ϕ₂ i
  set f : ℝ := ‖ip‖ ^ 2
  have hip_conj : ∑ i : n, star (ϕ₂ i) * ϕ₁ i = star ip := by
    simp only [ip, star_sum, star_mul, star_star]
  have hnorm_sum : ∀ ψ : n → ℂ, vecNormSq ψ = 1 → ∑ i : n, star (ψ i) * ψ i = 1 := by
    intro ψ hψ
    have := vecNormSq_eq_dotProduct ψ
    rw [hψ] at this
    simpa [dotProduct] using this.symm
  have hP1sq : P1 * P1 = P1 := by
    ext i j
    simp only [P1, Matrix.mul_apply, pureProj, Matrix.of_apply]
    calc ∑ k : n, ϕ₁ i * star (ϕ₁ k) * (ϕ₁ k * star (ϕ₁ j))
        = ϕ₁ i * (∑ k : n, star (ϕ₁ k) * ϕ₁ k) * star (ϕ₁ j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ϕ₁ i * star (ϕ₁ j) := by rw [hnorm_sum ϕ₁ h1, mul_one]
  have hP2sq : P2 * P2 = P2 := by
    ext i j
    simp only [P2, Matrix.mul_apply, pureProj, Matrix.of_apply]
    calc ∑ k : n, ϕ₂ i * star (ϕ₂ k) * (ϕ₂ k * star (ϕ₂ j))
        = ϕ₂ i * (∑ k : n, star (ϕ₂ k) * ϕ₂ k) * star (ϕ₂ j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ϕ₂ i * star (ϕ₂ j) := by rw [hnorm_sum ϕ₂ h2, mul_one]
  have hP121 : P1 * P2 * P1 = (f : ℂ) • P1 := by
    have hP12 : ∀ i j, (P1 * P2) i j = ip * (ϕ₁ i * star (ϕ₂ j)) := by
      intro i j
      simp only [P1, P2, Matrix.mul_apply, pureProj, Matrix.of_apply, ip]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hP12]
    simp only [P1, pureProj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k : n, ip * (ϕ₁ i * star (ϕ₂ k)) * (ϕ₁ k * star (ϕ₁ j))
        = (ip * ∑ k : n, star (ϕ₂ k) * ϕ₁ k) * (ϕ₁ i * star (ϕ₁ j)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = (f : ℂ) * (ϕ₁ i * star (ϕ₁ j)) := by
            rw [hip_conj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hP212 : P2 * P1 * P2 = (f : ℂ) • P2 := by
    have hP21 : ∀ i j, (P2 * P1) i j = star ip * (ϕ₂ i * star (ϕ₁ j)) := by
      intro i j
      simp only [P1, P2, Matrix.mul_apply, pureProj, Matrix.of_apply, ← hip_conj]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hP21]
    simp only [P2, pureProj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k : n, star ip * (ϕ₂ i * star (ϕ₁ k)) * (ϕ₂ k * star (ϕ₂ j))
        = (star ip * ∑ k : n, star (ϕ₁ k) * ϕ₂ k) * (ϕ₂ i * star (ϕ₂ j)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = (f : ℂ) * (ϕ₂ i * star (ϕ₂ j)) := by
            change (star ip * ip) * _ = _
            have hip_sq : star ip * ip = (f : ℂ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hip_sq]
  -- Exact cubic identity: (P1 - P2)^3 = (1 - f) • (P1 - P2)
  have hcubic : (P1 - P2) * (P1 - P2) * (P1 - P2) = ((1 - f : ℝ) : ℂ) • (P1 - P2) := by
    have hsq : (P1 - P2) * (P1 - P2) = P1 - P1 * P2 - P2 * P1 + P2 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, hP1sq, hP2sq]; abel
    rw [hsq]
    have hexp : (P1 - P1 * P2 - P2 * P1 + P2) * (P1 - P2) =
        P1 - P1 * P2 * P1 - P2 * P1 + P2 * P1 * P2 + P2 * P1 - P2 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, hP1sq, hP2sq]
      rw [Matrix.mul_assoc P1 P2 P2, hP2sq, Matrix.mul_assoc P2 P1 P1, hP1sq]
      abel
    rw [hexp, hP121, hP212]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  -- Exact trace of (P1 - P2)^2 = 2 * (1 - f)
  have htr_sq : ((P1 - P2) * (P1 - P2)).trace.re = 2 * (1 - f) := by
    have hP1tr : P1.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, P1, pureProj, Matrix.of_apply]
      have := hnorm_sum ϕ₁ h1
      simpa [mul_comm] using this
    have hP2tr : P2.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, P2, pureProj, Matrix.of_apply]
      have := hnorm_sum ϕ₂ h2
      simpa [mul_comm] using this
    have hP12tr : (P1 * P2).trace = (f : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P1, P2, pureProj, Matrix.of_apply]
      calc ∑ i : n, ∑ k : n, ϕ₁ i * star (ϕ₁ k) * (ϕ₂ k * star (ϕ₂ i))
          = (∑ i : n, star (ϕ₂ i) * ϕ₁ i) * (∑ k : n, star (ϕ₁ k) * ϕ₂ k) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _; ring
        _ = (f : ℂ) := by
              rw [hip_conj]
              change star ip * ip = _
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsq : (P1 - P2) * (P1 - P2) = P1 - P1 * P2 - P2 * P1 + P2 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, hP1sq, hP2sq]; abel
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hP1tr, hP2tr,
      Matrix.trace_mul_comm P2 P1, hP12tr]
    simp; ring
  have htr_eig_sq : ∑ i : n, (hH.eigenvalues i) ^ 2 = 2 * (1 - f) := by
    have h2 : (P1 - P2) * (P1 - P2) = hH.cfc (fun x => x ^ 2) := by
      conv_lhs => rw [← hermitian_cfc_id hH]
      rw [hermitian_cfc_mul]
      exact hermitian_cfc_congr hH (fun i => (sq _).symm)
    rw [← htr_sq, h2, hermitian_cfc_trace]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have h1mf_nn : 0 ≤ 1 - f := by
    have hnn : 0 ≤ ∑ i : n, (hH.eigenvalues i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  -- From cubic identity, every eigenvalue λ satisfies λ³ = (1 - f) λ, so |λ| * √(1 - f) = λ²
  have heig_cubic : ∀ i : n, (hH.eigenvalues i) ^ 3 = (1 - f) * hH.eigenvalues i := by
    intro i
    have h3 : hH.cfc (fun x => x ^ 3) = hH.cfc (fun x => (1 - f) * x) := by
      have hlhs : hH.cfc (fun x => x ^ 3) = (P1 - P2) * (P1 - P2) * (P1 - P2) := by
        conv_rhs => rw [← hermitian_cfc_id hH]
        rw [hermitian_cfc_mul, hermitian_cfc_mul]
        exact hermitian_cfc_congr hH (fun j => by simp [pow_succ, mul_assoc])
      have hrhs : hH.cfc (fun x => (1 - f) * x) = ((1 - f : ℝ) : ℂ) • (P1 - P2) := by
        conv_rhs => rw [← hermitian_cfc_id hH]
        simp only [Matrix.IsHermitian.cfc, ← map_smul]
        congr 1; ext a b; by_cases h : a = b <;> simp [h]
      rw [hlhs, hrhs, hcubic]
    have hdiag_eq :
        Matrix.diagonal (RCLike.ofReal ∘ (fun x => x ^ 3) ∘ hH.eigenvalues) =
        Matrix.diagonal (RCLike.ofReal ∘ (fun x => (1 - f) * x) ∘ hH.eigenvalues) :=
      (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary).injective h3
    have hi := congrFun (congrFun hdiag_eq i) i
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hi
    exact_mod_cast hi
  by_cases hf1 : 1 - f = 0
  · have hsum0 : ∑ i : n, (hH.eigenvalues i) ^ 2 = 0 := by linarith
    have hall0 : ∀ i : n, hH.eigenvalues i = 0 := fun i => by
      have hle : (hH.eigenvalues i) ^ 2 ≤ ∑ j : n, (hH.eigenvalues j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    unfold hermitianTraceNorm
    simp [hall0, hf1]
  · have h1mf_pos : 0 < 1 - f := lt_of_le_of_ne h1mf_nn (Ne.symm hf1)
    have hr_pos : 0 < Real.sqrt (1 - f) := Real.sqrt_pos.mpr h1mf_pos
    have hprod : Real.sqrt (1 - f) * hermitianTraceNorm hH = 2 * (1 - f) := by
      unfold hermitianTraceNorm
      rw [Finset.mul_sum, ← htr_eig_sq]
      apply Finset.sum_congr rfl; intro i _
      have hcub := heig_cubic i
      by_cases h0 : hH.eigenvalues i = 0
      · simp [h0]
      · have hsq_eq : (hH.eigenvalues i) ^ 2 = 1 - f := by
          have : hH.eigenvalues i * ((hH.eigenvalues i) ^ 2 - (1 - f)) = 0 := by linarith
          rcases mul_eq_zero.mp this with hl | hr
          · exact False.elim (h0 hl)
          · linarith
        have habs_eq : |hH.eigenvalues i| = Real.sqrt (1 - f) := by
          rw [← hsq_eq, Real.sqrt_sq_eq_abs]
        rw [habs_eq, Real.mul_self_sqrt h1mf_nn, hsq_eq]
    have hsq_r : Real.sqrt (1 - f) * Real.sqrt (1 - f) = 1 - f := Real.mul_self_sqrt h1mf_nn
    nlinarith

/-- Bhattacharyya / Holevo–Helstrom trace-distance upper bound for any two density matrices
`ρ = S²`, `σ = T²` (`S, T` Hermitian): `(1/2) ‖ρ - σ‖₁ ≤ √(1 - (Re Tr(S T))²)`. -/
private lemma traceNorm_le_two_sqrt_one_sub_sq_bhattacharyya {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ S T : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hSH : Sᴴ = S) (hTH : Tᴴ = T) (hS2 : S * S = ρ) (hT2 : T * T = σ) :
    hermitianTraceNorm (hρ.sub hσ) ≤
      2 * Real.sqrt (1 - ((S * T).trace.re) ^ 2) := by
  set hD : (ρ - σ).IsHermitian := hρ.sub hσ
  -- Sign unitary U = hD.cfc (fun x => if 0 ≤ x then 1 else -1): Uᴴ = U, U² = 1, Tr(U D) = ‖D‖₁
  let U : Matrix n n ℂ := hD.cfc (fun x => if 0 ≤ x then 1 else -1)
  have hUH : Uᴴ = U := hermitian_cfc_isHermitian hD _
  have hU2 : U * U = 1 := by
    rw [hermitian_cfc_mul]
    have h1 : hD.cfc (fun x => (if 0 ≤ x then (1 : ℝ) else -1) * (if 0 ≤ x then 1 else -1)) =
        hD.cfc (fun _ => 1) :=
      hermitian_cfc_congr hD (fun i => by split_ifs <;> norm_num)
    rw [h1, hermitian_cfc_one]
  have htr_UD : (U * (ρ - σ)).trace.re = hermitianTraceNorm hD := by
    have hmul : U * (ρ - σ) = hD.cfc (fun x => |x|) := by
      conv_lhs => rw [← hermitian_cfc_id hD]
      rw [hermitian_cfc_mul]
      exact hermitian_cfc_congr hD (fun i => by
        by_cases h : 0 ≤ hD.eigenvalues i
        · simp [h, abs_of_nonneg h]
        · push Not at h; simp [not_le.mpr h, abs_of_neg h])
    rw [hmul, hermitian_cfc_trace]
    simp [hermitianTraceNorm]
  -- Algebraic identity: 2 (ρ - σ) = (S - T)(S + T) + (S + T)(S - T)
  have halg : (2 : ℂ) • (ρ - σ) = (S - T) * (S + T) + (S + T) * (S - T) := by
    rw [← hS2, ← hT2]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, two_smul]
    abel
  have htr2 : 2 * hermitianTraceNorm hD =
      (U * ((S - T) * (S + T))).trace.re + (U * ((S + T) * (S - T))).trace.re := by
    have h1 : (U * ((2 : ℂ) • (ρ - σ))).trace = (2 : ℂ) * (U * (ρ - σ)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h2 : (U * ((2 : ℂ) • (ρ - σ))).trace =
        (U * ((S - T) * (S + T))).trace + (U * ((S + T) * (S - T))).trace := by
      rw [halg, Matrix.mul_add, Matrix.trace_add]
    have hre := congrArg Complex.re (h1.symm.trans h2)
    simp only [Complex.mul_re, Complex.add_re] at hre
    have h2re : ((2 : ℂ)).re = 2 := by norm_num
    have h2im : ((2 : ℂ)).im = 0 := by norm_num
    rw [h2re, h2im, zero_mul, sub_zero, htr_UD] at hre
    exact hre
  -- Apply Hilbert–Schmidt Cauchy–Schwarz to both terms
  let X := (S - T) * U
  let Y := S + T
  have hterm1 : (U * ((S - T) * (S + T))).trace.re ≤
      Real.sqrt ((S - T)ᴴ * (S - T)).trace.re * Real.sqrt ((S + T)ᴴ * (S + T)).trace.re := by
    have hX_norm : (Xᴴ * X).trace = ((S - T)ᴴ * (S - T)).trace := by
      simp only [X, Matrix.conjTranspose_mul, hUH]
      calc (U * (S - T)ᴴ * ((S - T) * U)).trace
          = (U * ((S - T)ᴴ * (S - T)) * U).trace := by simp [Matrix.mul_assoc]
        _ = (U * U * ((S - T)ᴴ * (S - T))).trace := by rw [Matrix.trace_mul_cycle]
        _ = ((S - T)ᴴ * (S - T)).trace := by rw [hU2, Matrix.one_mul]
    have hrew : (U * ((S - T) * (S + T))).trace = (Xᴴ * Y).trace := by
      simp only [X, Y, Matrix.conjTranspose_mul, hUH, Matrix.conjTranspose_sub, hSH, hTH]
      simp [Matrix.mul_assoc]
    rw [hrew]
    have hcs := hs_cauchy_schwarz X Y
    rw [hX_norm] at hcs
    exact le_trans (le_abs_self _) hcs
  let X2 := (S + T) * U
  let Y2 := S - T
  have hterm2 : (U * ((S + T) * (S - T))).trace.re ≤
      Real.sqrt ((S + T)ᴴ * (S + T)).trace.re * Real.sqrt ((S - T)ᴴ * (S - T)).trace.re := by
    have hX2_norm : (X2ᴴ * X2).trace = ((S + T)ᴴ * (S + T)).trace := by
      simp only [X2, Matrix.conjTranspose_mul, hUH]
      calc (U * (S + T)ᴴ * ((S + T) * U)).trace
          = (U * ((S + T)ᴴ * (S + T)) * U).trace := by simp [Matrix.mul_assoc]
        _ = (U * U * ((S + T)ᴴ * (S + T))).trace := by rw [Matrix.trace_mul_cycle]
        _ = ((S + T)ᴴ * (S + T)).trace := by rw [hU2, Matrix.one_mul]
    have hrew : (U * ((S + T) * (S - T))).trace = (X2ᴴ * Y2).trace := by
      simp only [X2, Y2, Matrix.conjTranspose_mul, hUH, Matrix.conjTranspose_add, hSH, hTH]
      simp [Matrix.mul_assoc]
    rw [hrew]
    have hcs := hs_cauchy_schwarz X2 Y2
    rw [hX2_norm] at hcs
    exact le_trans (le_abs_self _) hcs
  have hnorm_sub : ((S - T)ᴴ * (S - T)).trace.re = 2 - 2 * (S * T).trace.re := by
    rw [Matrix.conjTranspose_sub, hSH, hTH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hS2, hT2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hρ1, hσ1,
      Matrix.trace_mul_comm T S]
    simp; ring
  have hnorm_add : ((S + T)ᴴ * (S + T)).trace.re = 2 + 2 * (S * T).trace.re := by
    rw [Matrix.conjTranspose_add, hSH, hTH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hS2, hT2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hρ1, hσ1,
      Matrix.trace_mul_comm T S]
    simp; ring
  have hnn_sub : 0 ≤ 2 - 2 * (S * T).trace.re := by
    rw [← hnorm_sub]; exact trace_conjTranspose_mul_self_re_nonneg (S - T)
  have hprod_sqrt :
      Real.sqrt (2 - 2 * (S * T).trace.re) * Real.sqrt (2 + 2 * (S * T).trace.re) =
        2 * Real.sqrt (1 - ((S * T).trace.re) ^ 2) := by
    rw [← Real.sqrt_mul hnn_sub,
      show (2 - 2 * (S * T).trace.re) * (2 + 2 * (S * T).trace.re) =
        2 ^ 2 * (1 - ((S * T).trace.re) ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hnorm_sub, hnorm_add] at hterm1 hterm2
  linarith

private lemma tensorPowMatrix_mul {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (t : ℕ) :
    tensorPowMatrix A t * tensorPowMatrix B t = tensorPowMatrix (A * B) t := by
  ext f g
  simp only [tensorPowMatrix, Matrix.mul_apply, Matrix.of_apply]
  have h := (Fintype.prod_sum (fun (k : Fin t) (x : n) => A (f k) x * B x (g k))).symm
  simpa [Finset.prod_mul_distrib] using h

private lemma tensorPowMatrix_conjTranspose {n : Type*}
    (A : Matrix n n ℂ) (t : ℕ) :
    (tensorPowMatrix A t)ᴴ = tensorPowMatrix Aᴴ t := by
  ext f g
  simp [tensorPowMatrix, Matrix.conjTranspose_apply, star_prod]

private lemma tensorPowMatrix_trace {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (t : ℕ) :
    (tensorPowMatrix A t).trace = (A.trace) ^ t := by
  simp only [Matrix.trace, Matrix.diag, tensorPowMatrix, Matrix.of_apply]
  have h := (Fintype.prod_sum (fun (_ : Fin t) (x : n) => A x x)).symm
  simpa using h

private lemma tensorPowMatrix_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (t : ℕ) :
    (tensorPowMatrix A t).PosSemidef := by
  let S := hA.isHermitian.cfc Real.sqrt
  have hSH : Sᴴ = S := hermitian_cfc_isHermitian hA.isHermitian Real.sqrt
  have hS2 : S * S = A := by
    rw [hermitian_cfc_mul]
    have h1 : hA.isHermitian.cfc (fun x => Real.sqrt x * Real.sqrt x) = hA.isHermitian.cfc id :=
      hermitian_cfc_congr hA.isHermitian (fun i => Real.mul_self_sqrt (hA.eigenvalues_nonneg i))
    rw [h1, hermitian_cfc_id]
  have hfac : tensorPowMatrix A t = (tensorPowMatrix S t)ᴴ * tensorPowMatrix S t := by
    rw [tensorPowMatrix_conjTranspose, hSH, tensorPowMatrix_mul, hS2]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **First-Principles Tensor-Power Quantum Chernoff Helstrom Lower Bound** (Appendix B Eq. (53)):
For ANY finite-dimensional density matrices `ρ, σ : Matrix n n ℂ` with `Q(ρ, σ) > 0`, ANY `t : ℕ`,
and ANY `t`-copy POVM element `M` (`0 ≤ M ≤ 1`),
  `(1/2) * (1 - √(1 - exp(-C_Q(ρ, σ))^(2t))) ≤ (1/2) * (Re Tr((1 - M) ρ^{⊗t}) + Re Tr(M σ^{⊗t}))`. -/
theorem tensorPow_helstrom_chernoff_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hQpos : 0 < quantumChernoffAffinity hρ hσ)
    (t : ℕ) {M : Matrix (Fin t → n) (Fin t → n) ℂ}
    (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    (1 / 2 : ℝ) * (1 - Real.sqrt (1 - (Real.exp (-quantumChernoffDist hρ hσ)) ^ (2 * (t : ℝ)))) ≤
      (1 / 2 : ℝ) * (((1 - M) * tensorPowMatrix ρ t).trace.re +
        (M * tensorPowMatrix σ t).trace.re) := by
  let S := posSemidefPow hρ (1 / 2)
  let T := posSemidefPow hσ (1 / 2)
  have hSH : Sᴴ = S := (posSemidefPow_posSemidef hρ (1 / 2)).isHermitian
  have hTH : Tᴴ = T := (posSemidefPow_posSemidef hσ (1 / 2)).isHermitian
  have hS2 : S * S = ρ := by
    have := posSemidefPow_mul_one_sub hρ (s := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hT2 : T * T = σ := by
    have := posSemidefPow_mul_one_sub hσ (s := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this; exact this
  -- Trace of S * T is real and ≥ 0
  have hST_im : (S * T).trace.im = 0 := by
    have hst : star ((S * T).trace) = (S * T).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hSH, hTH, Matrix.trace_mul_comm]
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hST_eq_ofReal : (S * T).trace = (((S * T).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hST_im])
  have hST_nn : 0 ≤ (S * T).trace.re :=
    posSemidef_trace_mul_re_nonneg (posSemidefPow_posSemidef hρ (1 / 2))
      (posSemidefPow_posSemidef hσ (1 / 2))
  -- Q(ρ, σ) ≤ Re Tr(√ρ √σ) (evaluating sInf at s = 1/2 ∈ [0, 1])
  have hQ_le_ST : quantumChernoffAffinity hρ hσ ≤ (S * T).trace.re := by
    unfold quantumChernoffAffinity
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨s, ⟨_, _⟩, rfl⟩
      exact posSemidef_trace_mul_re_nonneg (posSemidefPow_posSemidef hρ s)
        (posSemidefPow_posSemidef hσ (1 - s))
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      norm_num [S, T]
  -- Tensor-power square roots
  have hρt := tensorPowMatrix_posSemidef hρ t
  have hσt := tensorPowMatrix_posSemidef hσ t
  have hρt1 : (tensorPowMatrix ρ t).trace = 1 := by rw [tensorPowMatrix_trace, hρ1, one_pow]
  have hσt1 : (tensorPowMatrix σ t).trace = 1 := by rw [tensorPowMatrix_trace, hσ1, one_pow]
  have hStH : (tensorPowMatrix S t)ᴴ = tensorPowMatrix S t := by
    rw [tensorPowMatrix_conjTranspose, hSH]
  have hTtH : (tensorPowMatrix T t)ᴴ = tensorPowMatrix T t := by
    rw [tensorPowMatrix_conjTranspose, hTH]
  have hSt2 : tensorPowMatrix S t * tensorPowMatrix S t = tensorPowMatrix ρ t := by
    rw [tensorPowMatrix_mul, hS2]
  have hTt2 : tensorPowMatrix T t * tensorPowMatrix T t = tensorPowMatrix σ t := by
    rw [tensorPowMatrix_mul, hT2]
  have hStTt_tr : (tensorPowMatrix S t * tensorPowMatrix T t).trace.re = ((S * T).trace.re) ^ t := by
    rw [tensorPowMatrix_mul, tensorPowMatrix_trace, hST_eq_ofReal]
    norm_cast
  -- Combine Helstrom lower bound + Bhattacharyya upper bound on tensor powers
  have hhel := helstrom_povm_lower_bound hρt hσt hρt1 hσt1 hM0 hM1
  have hbhat := traceNorm_le_two_sqrt_one_sub_sq_bhattacharyya hρt.isHermitian hσt.isHermitian
    hρt1 hσt1 hStH hTtH hSt2 hTt2
  rw [hStTt_tr] at hbhat
  -- Compare Q(ρ, σ)^{2t} ≤ (Re Tr(√ρ √σ))^{2t}
  have hexp_CQ : Real.exp (-quantumChernoffDist hρ hσ) = quantumChernoffAffinity hρ hσ := by
    unfold quantumChernoffDist; rw [neg_neg, Real.exp_log hQpos]
  have hpow_le : (Real.exp (-quantumChernoffDist hρ hσ)) ^ (2 * (t : ℝ)) ≤
      (((S * T).trace.re) ^ t) ^ 2 := by
    rw [hexp_CQ]
    have hrpow : (quantumChernoffAffinity hρ hσ) ^ (2 * (t : ℝ)) =
        ((quantumChernoffAffinity hρ hσ) ^ t) ^ 2 := by
      have : (2 * (t : ℝ)) = ((2 * t : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast, pow_mul']
    rw [hrpow]
    exact pow_le_pow_left₀ (pow_nonneg (le_of_lt hQpos) t)
      (pow_le_pow_left₀ (le_of_lt hQpos) hQ_le_ST t) 2
  have hsqrt_le : Real.sqrt (1 - (((S * T).trace.re) ^ t) ^ 2) ≤
      Real.sqrt (1 - (Real.exp (-quantumChernoffDist hρ hσ)) ^ (2 * (t : ℝ))) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-! ## Section 3: Classical PAC VC-Dimension Lower Bound & End-to-End Unconditional Theorems -/

/-- A general randomized (or classically simulated quantum) learner on a shattered domain `Fin d`
taking `m` labeled examples and outputting a probability distribution over hypotheses `Fin d → Bool`. -/
structure RandomizedLearner (d m : ℕ) where
  hypDist : (Fin m → Fin d × Bool) → FiniteDist (Fin d → Bool)

/-- Exact finite-sample PAC failure probability `P_{S ∼ D^m, h ∼ L(S, c∘S)}(dist_D(h, c) > ε)`. -/
noncomputable def pacFailureProb {d m : ℕ} (L : RandomizedLearner d m)
    (D : FiniteDist (Fin d)) (c : Fin d → Bool) (ε : ℝ) : ℝ :=
  ∑ S : Fin m → Fin d,
    (∏ i : Fin m, D.prob (S i)) *
    ∑ h : Fin d → Bool,
      if conceptDist D h c > ε then (L.hypDist (fun i => (S i, c (S i)))).prob h else 0

/-- Reverse Markov on `u ≥ 1` uniform fair bits: for ANY target bitstring `g : Fin u → Bool`,
at least `1/3` of all `2^u` bitstrings `b` disagree with `g` on strictly more than `u/4` coordinates. -/
private lemma fair_coins_reverse_markov {u : ℕ} (hu : 1 ≤ u) (g : Fin u → Bool) :
    (1 / 3 : ℝ) * (2 : ℝ) ^ u ≤
      ∑ b : Fin u → Bool,
        if ((u : ℝ) / 4) < ∑ j : Fin u, (if g j ≠ b j then (1 : ℝ) else 0) then 1 else 0 := by
  let ham : (Fin u → Bool) → ℝ := fun b => ∑ j : Fin u, if g j ≠ b j then (1 : ℝ) else 0
  have hsum_ham : ∑ b : Fin u → Bool, ham b = ((u : ℝ) / 2) * (2 : ℝ) ^ u := by
    simp only [ham]
    rw [Finset.sum_comm]
    have hcoord : ∀ j : Fin u,
        (∑ b : Fin u → Bool, if g j ≠ b j then (1 : ℝ) else 0) = (2 : ℝ) ^ u / 2 := by
      intro j
      -- Bijection flipping bit j pairs every matching b with a disagreeing b
      let flip : (Fin u → Bool) → (Fin u → Bool) := fun b i => if i = j then !(b i) else b i
      have hflip_inv : Function.Involutive flip := by
        intro b; ext i; by_cases h : i = j <;> simp [flip, h]
      have hsum_flip :
          (∑ b : Fin u → Bool, if g j ≠ b j then (1 : ℝ) else 0) =
          (∑ b : Fin u → Bool, if g j ≠ (flip b) j then (1 : ℝ) else 0) :=
        Fintype.sum_equiv (hflip_inv.toPerm)
          (fun b => if g j ≠ b j then (1 : ℝ) else 0)
          (fun b => if g j ≠ flip b j then (1 : ℝ) else 0)
          (fun b => by
            change (if g j ≠ b j then (1 : ℝ) else 0) =
              if g j ≠ flip (flip b) j then (1 : ℝ) else 0
            rw [hflip_inv b])
      have hadd :
          (∑ b : Fin u → Bool, if g j ≠ b j then (1 : ℝ) else 0) +
          (∑ b : Fin u → Bool, if g j ≠ (flip b) j then (1 : ℝ) else 0) = (2 : ℝ) ^ u := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ b : Fin u → Bool,
            (if g j ≠ b j then (1 : ℝ) else 0) + (if g j ≠ (flip b) j then (1 : ℝ) else 0) = 1 := by
          intro b; simp only [flip, ↓reduceIte]
          cases g j <;> cases b j <;> norm_num
        simp_rw [h1]
        simp
      linarith
    simp_rw [hcoord]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hupper : ∑ b : Fin u → Bool, ham b ≤
      ((u : ℝ) / 4) * (2 : ℝ) ^ u +
      (3 * (u : ℝ) / 4) *
        ∑ b : Fin u → Bool, if (u : ℝ) / 4 < ham b then (1 : ℝ) else 0 := by
    have hcard : (2 : ℝ) ^ u = ∑ _b : Fin u → Bool, (1 : ℝ) := by simp
    rw [hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    have hham_le : ham b ≤ (u : ℝ) := by
      have : (u : ℝ) = ∑ _j : Fin u, (1 : ℝ) := by simp
      rw [this]; apply Finset.sum_le_sum; intro j _; split_ifs <;> norm_num
    split_ifs with hgt
    · linarith
    · push Not at hgt; linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hu)
  nlinarith

/-- First-principles `Ω(ln(1/δ) / ε)` classical PAC lower bound (Blumer et al. 1989) for any
`RandomizedLearner d m` (`d ≥ 2`, `0 < ε ≤ 1/8`, `0 < δ ≤ 1/100`). -/
private lemma classical_pac_log_delta_lower {d m : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ100 : δ ≤ 1 / 100)
    (L : RandomizedLearner d m)
    (hpac : ∀ (D : FiniteDist (Fin d)) (c : Fin d → Bool), pacFailureProb L D c ε ≤ δ) :
    (1 / 8 : ℝ) * (Real.log (1 / δ) / ε) ≤ (m : ℝ) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
  have hD_sum : ∑ i : Fin d, (if i = i0 then (1 - 2 * ε) else if i = i1 then 2 * ε else 0) = 1 := by
    have hsub : ∑ i : Fin d, (if i = i0 then (1 - 2 * ε) else if i = i1 then 2 * ε else 0) =
        ∑ i ∈ ({i0, i1} : Finset (Fin d)),
          (if i = i0 then (1 - 2 * ε) else if i = i1 then 2 * ε else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2]
    rw [hsub, Finset.sum_pair hi01]
    simp [Ne.symm hi01]
  let D' : FiniteDist (Fin d) :=
    { prob := fun i => if i = i0 then 1 - 2 * ε else if i = i1 then 2 * ε else 0
      nonneg := fun i => by split_ifs <;> linarith
      sum_one := hD_sum }
  let c0 : Fin d → Bool := fun _ => false
  let c1 : Fin d → Bool := fun i => decide (i = i1)
  have h0 := hpac D' c0
  have h1 := hpac D' c1
  -- Restrict to the all-i0 sample S0
  let S0 : Fin m → Fin d := fun _ => i0
  have hprobS0 : (∏ i : Fin m, D'.prob (S0 i)) = (1 - 2 * ε) ^ m := by
    simp [D', S0]
  have hsame_input : (fun i : Fin m => (S0 i, c0 (S0 i))) = (fun i : Fin m => (S0 i, c1 (S0 i))) := by
    funext i
    exact Prod.ext rfl (by simp [S0, c0, c1, hi01])
  let q := L.hypDist (fun i : Fin m => (S0 i, c0 (S0 i)))
  have hterm_le : ∀ c : Fin d → Bool,
      (∏ i : Fin m, D'.prob (S0 i)) *
        (∑ h : Fin d → Bool,
          if conceptDist D' h c > ε then (L.hypDist (fun i => (S0 i, c (S0 i)))).prob h else 0) ≤
      pacFailureProb L D' c ε := by
    intro c
    unfold pacFailureProb
    apply Finset.single_le_sum (f := fun S : Fin m → Fin d =>
      (∏ i : Fin m, D'.prob (S i)) *
      ∑ h : Fin d → Bool,
        if conceptDist D' h c > ε then (L.hypDist (fun i => (S i, c (S i)))).prob h else 0)
    · intro S _
      apply mul_nonneg (Finset.prod_nonneg (fun i _ => D'.nonneg _))
      apply Finset.sum_nonneg; intro h _; split_ifs
      · exact (L.hypDist _).nonneg h
      · exact le_rfl
    · exact Finset.mem_univ S0
  have hge_one : (1 : ℝ) ≤
      (∑ h : Fin d → Bool, if conceptDist D' h c0 > ε then q.prob h else 0) +
      (∑ h : Fin d → Bool, if conceptDist D' h c1 > ε then q.prob h else 0) := by
    rw [← q.sum_one, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    have hnn := q.nonneg h
    have hd_ge : ∀ c : Fin d → Bool, h i1 ≠ c i1 → conceptDist D' h c > ε := by
      intro c hne
      have hsingle : (if h i1 ≠ c i1 then D'.prob i1 else 0) ≤ conceptDist D' h c := by
        unfold conceptDist
        exact Finset.single_le_sum (f := fun x : Fin d => if h x ≠ c x then D'.prob x else 0)
          (fun x _ => by split_ifs; exact D'.nonneg x; exact le_rfl)
          (Finset.mem_univ i1)
      have hprob1 : D'.prob i1 = 2 * ε := by simp [D', Ne.symm hi01]
      rw [ite_eq_left_iff.mpr (fun hnot => False.elim (hnot hne)), hprob1] at hsingle
      linarith
    cases hval : h i1
    · have hc1_bad : conceptDist D' h c1 > ε := hd_ge c1 (by simp [hval, c1])
      split_ifs <;> linarith
    · have hc0_bad : conceptDist D' h c0 > ε := hd_ge c0 (by simp [hval, c0])
      split_ifs <;> linarith
  have hfail_sum : (1 - 2 * ε) ^ m ≤ 2 * δ := by
    have hle0 := hterm_le c0
    have hle1 := hterm_le c1
    rw [← hsame_input] at hle1
    rw [hprobS0] at hle0 hle1
    have hpow_nn : 0 ≤ (1 - 2 * ε) ^ m := pow_nonneg (by linarith) m
    have h1' : (1 - 2 * ε) ^ m * 1 ≤ (1 - 2 * ε) ^ m *
        ((∑ h : Fin d → Bool, if conceptDist D' h c0 > ε then q.prob h else 0) +
         (∑ h : Fin d → Bool, if conceptDist D' h c1 > ε then q.prob h else 0)) :=
      mul_le_mul_of_nonneg_left hge_one hpow_nn
    linarith
  -- Use 1 - 2ε ≥ exp(-4ε) for ε ≤ 1/8
  have h1m2ε_ge : Real.exp (-(4 * ε)) ≤ 1 - 2 * ε := by
    have h1 : 1 + 4 * ε ≤ Real.exp (4 * ε) := by linarith [Real.add_one_le_exp (4 * ε)]
    have hprod : 1 ≤ (1 - 2 * ε) * Real.exp (4 * ε) := by
      have h3 : 1 ≤ (1 - 2 * ε) * (1 + 4 * ε) := by nlinarith
      have h4 : (1 - 2 * ε) * (1 + 4 * ε) ≤ (1 - 2 * ε) * Real.exp (4 * ε) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hexp_le : Real.exp (-(4 * (m : ℝ) * ε)) ≤ 2 * δ := by
    calc Real.exp (-(4 * (m : ℝ) * ε))
        = (Real.exp (-(4 * ε))) ^ m := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 2 * ε) ^ m := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1m2ε_ge m
      _ ≤ 2 * δ := hfail_sum
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  -- For δ ≤ 1/100, -log(2δ) = log(1/(2δ)) ≥ (1/2) log(1/δ)
  have hlog_half : (1 / 2 : ℝ) * Real.log (1 / δ) ≤ -Real.log (2 * δ) := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog2 : Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (1 / δ) := by
      have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 2 ≤ 1 / δ by linarith)
      rw [Real.log_pow] at h; push_cast at h; linarith
    have hrew : -Real.log (2 * δ) = Real.log (1 / δ) - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hδ0), one_div, Real.log_inv]; ring
    linarith
  rw [show (1 / 8 : ℝ) * (Real.log (1 / δ) / ε) = ((1 / 2 : ℝ) * Real.log (1 / δ)) / (4 * ε) by ring,
    div_le_iff₀ (by positivity)]
  linarith

/-- First-principles `Ω(d / ε)` classical PAC lower bound (Ehrenfeucht–Haussler–Kearns–Valiant
1989) for any `RandomizedLearner d m` (`d ≥ 2`, `0 < ε ≤ 1/8`, `0 < δ ≤ 1/100`). -/
private lemma classical_pac_vc_dim_lower {d m : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hδ100 : δ ≤ 1 / 100)
    (L : RandomizedLearner d m)
    (hpac : ∀ (D : FiniteDist (Fin d)) (c : Fin d → Bool), pacFailureProb L D c ε ≤ δ) :
    (1 / 64 : ℝ) * ((d : ℝ) / ε) ≤ (m : ℝ) := by
  -- Write d = k + 1 with k ≥ 1
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk1)
  -- Distribution D: prob 0 = 1 - 8ε, prob (j.succ) = 8ε / k
  let D : FiniteDist (Fin (k + 1)) :=
    { prob := Fin.cases (1 - 8 * ε) (fun _ => 8 * ε / (k : ℝ))
      nonneg := fun x => by
        refine Fin.cases ?_ ?_ x
        · simp only [Fin.cases_zero]; linarith
        · intro _; simp only [Fin.cases_succ]; positivity
      sum_one := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hk_pos]; ring }
  -- Target concepts c_b : Fin (k+1) → Bool with c_b 0 = false, c_b (j.succ) = b j
  let cb : (Fin k → Bool) → (Fin (k + 1) → Bool) := fun b => Fin.cases false b
  -- Suppose for contradiction that m ≤ k / (32 ε)
  by_contra hlt
  push Not at hlt
  have hm_small : (m : ℝ) ≤ (k : ℝ) / (32 * ε) := by
    have hk_ge : ((k + 1 : ℕ) : ℝ) / 2 ≤ (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      push_cast; linarith
    have : (1 / 64 : ℝ) * (((k + 1 : ℕ) : ℝ) / ε) ≤ (k : ℝ) / (32 * ε) := by
      rw [show (1 / 64 : ℝ) * (((k + 1 : ℕ) : ℝ) / ε) = (((k + 1 : ℕ) : ℝ) / 2) / (32 * ε) by ring]
      exact div_le_div_of_nonneg_right hk_ge (by positivity)
    linarith
  -- Step 1: Average failure probability over uniform b : Fin k → Bool is ≤ δ
  have havg_le : (∑ b : Fin k → Bool, pacFailureProb L D (cb b) ε) ≤ (2 : ℝ) ^ k * δ := by
    calc ∑ b : Fin k → Bool, pacFailureProb L D (cb b) ε
        ≤ ∑ _b : Fin k → Bool, δ := Finset.sum_le_sum (fun b _ => hpac D (cb b))
      _ = (2 : ℝ) ^ k * δ := by simp
  -- Step 2: Swap sums (Fubini): ∑_b pacFailureProb = ∑_S D^m(S) * (∑_b fail(S, b))
  have hfubini :
      (∑ b : Fin k → Bool, pacFailureProb L D (cb b) ε) =
      ∑ S : Fin m → Fin (k + 1), (∏ i : Fin m, D.prob (S i)) *
        ∑ b : Fin k → Bool, ∑ h : Fin (k + 1) → Bool,
          if conceptDist D h (cb b) > ε then
            (L.hypDist (fun i => (S i, cb b (S i)))).prob h else 0 := by
    unfold pacFailureProb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    rw [← Finset.mul_sum]
  -- Count of nonzero draws M(S) = #{i : Fin m | S i ≠ 0}
  let nzCount : (Fin m → Fin (k + 1)) → ℝ :=
    fun S => ∑ i : Fin m, if S i ≠ 0 then (1 : ℝ) else 0
  -- Step 3: For ANY sample S with nzCount S ≤ k / 2, the inner sum over b is ≥ (1/3) * 2^k!
  have hgood_sample : ∀ S : Fin m → Fin (k + 1), nzCount S ≤ (k : ℝ) / 2 →
      (1 / 3 : ℝ) * (2 : ℝ) ^ k ≤
        ∑ b : Fin k → Bool, ∑ h : Fin (k + 1) → Bool,
          if conceptDist D h (cb b) > ε then
            (L.hypDist (fun i => (S i, cb b (S i)))).prob h else 0 := by
    intro S hS_small
    let U : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => ∀ i : Fin m, S i ≠ j.succ)
    let V : Finset (Fin k) := Uᶜ
    let NZ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => S i ≠ 0)
    have hnz_card : (NZ.card : ℝ) = nzCount S := by
      simp only [NZ, nzCount, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    have hV_le_NZ : V.card ≤ NZ.card := by
      have hsub : V.image Fin.succ ⊆ NZ.image S := by
        intro y hy
        obtain ⟨j, hjV, rfl⟩ := Finset.mem_image.mp hy
        have hjNotU : j ∉ U := (Finset.mem_compl.mp hjV)
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hjNotU
        obtain ⟨i, hi⟩ := hjNotU
        refine Finset.mem_image.mpr ⟨i, ?_, hi⟩
        simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, hi]
        exact Fin.succ_ne_zero j
      calc V.card = (V.image Fin.succ).card :=
            (Finset.card_image_of_injective V (Fin.succ_injective k)).symm
        _ ≤ (NZ.image S).card := Finset.card_le_card hsub
        _ ≤ NZ.card := Finset.card_image_le
    have hVU_card : V.card + U.card = k := by
      have := Finset.card_add_card_compl U
      simp only [V, Fintype.card_fin, add_comm] at this ⊢
      exact this
    have hU_card_real : (k : ℝ) / 2 ≤ (U.card : ℝ) := by
      have h1 : (V.card : ℝ) ≤ (NZ.card : ℝ) := by exact_mod_cast hV_le_NZ
      have h2 : (V.card : ℝ) + (U.card : ℝ) = (k : ℝ) := by exact_mod_cast hVU_card
      linarith
    have hU_ge1 : 1 ≤ U.card := by
      have : (0 : ℝ) < (U.card : ℝ) := by linarith
      exact_mod_cast (Nat.pos_of_ne_zero (by intro h; rw [h] at this; simp at this))
    -- Equivalence splitting Fin k → Bool into seen V and unseen U coordinates
    let eUV : (Fin k → Bool) ≃ (({j // j ∈ V} → Bool) × ({j // j ∈ U} → Bool)) :=
      { toFun := fun b => (fun j => b j.1, fun j => b j.1)
        invFun := fun p j =>
          if hj : j ∈ V then p.1 ⟨j, hj⟩
          else p.2 ⟨j, by simpa [V] using hj⟩
        left_inv := fun b => by ext j; by_cases hj : j ∈ V <;> simp [hj]
        right_inv := fun ⟨pV, pU⟩ => by
          ext j
          · simp [j.2]
          · have hnotV : j.1 ∉ V := by simp [V]
            simp [hnotV] }
    let eFinU : {j // j ∈ U} ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
    -- Rewrite sum over b as double sum over (pV, pU)
    have hsplit :
        (∑ b : Fin k → Bool, ∑ h : Fin (k + 1) → Bool,
          if conceptDist D h (cb b) > ε then
            (L.hypDist (fun i => (S i, cb b (S i)))).prob h else 0) =
        ∑ pV : {j // j ∈ V} → Bool, ∑ pU : {j // j ∈ U} → Bool, ∑ h : Fin (k + 1) → Bool,
          if conceptDist D h (cb (eUV.symm (pV, pU))) > ε then
            (L.hypDist (fun i => (S i, cb (eUV.symm (pV, pU)) (S i)))).prob h else 0 := by
      conv_rhs => rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eUV _ _ (fun b => by rw [eUV.symm_apply_apply])
    rw [hsplit]
    -- For each fixed pV, the labeled sample is independent of pU!
    have hinner : ∀ pV : {j // j ∈ V} → Bool,
        (1 / 3 : ℝ) * (2 : ℝ) ^ U.card ≤
        ∑ pU : {j // j ∈ U} → Bool, ∑ h : Fin (k + 1) → Bool,
          if conceptDist D h (cb (eUV.symm (pV, pU))) > ε then
            (L.hypDist (fun i => (S i, cb (eUV.symm (pV, pU)) (S i)))).prob h else 0 := by
      intro pV
      let pU0 : {j // j ∈ U} → Bool := fun _ => false
      let q : FiniteDist (Fin (k + 1) → Bool) :=
        L.hypDist (fun i => (S i, cb (eUV.symm (pV, pU0)) (S i)))
      have hsample_eq' : ∀ pU : {j // j ∈ U} → Bool,
          (fun i : Fin m => (S i, cb (eUV.symm (pV, pU)) (S i))) =
          (fun i : Fin m => (S i, cb (eUV.symm (pV, pU0)) (S i))) := by
        intro pU; ext i
        · rfl
        · cases hSi : S i using Fin.cases with
          | zero => simp [cb]
          | succ j =>
            have hjV : j ∈ V := by
              simp only [V, Finset.mem_compl, U, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall, not_not]
              exact ⟨i, hSi⟩
            simp [cb, eUV, hjV]
      have hrew :
          (∑ pU : {j // j ∈ U} → Bool, ∑ h : Fin (k + 1) → Bool,
            if conceptDist D h (cb (eUV.symm (pV, pU))) > ε then
              (L.hypDist (fun i => (S i, cb (eUV.symm (pV, pU)) (S i)))).prob h else 0) =
          ∑ h : Fin (k + 1) → Bool, q.prob h *
            ∑ pU : {j // j ∈ U} → Bool,
              if conceptDist D h (cb (eUV.symm (pV, pU))) > ε then (1 : ℝ) else 0 := by
        simp_rw [hsample_eq']
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro pU _
        split_ifs <;> ring
      rw [hrew]
      -- For every fixed h, at least (1/3) * 2^{U.card} choices of pU give conceptDist > ε!
      have hh_ge : ∀ h : Fin (k + 1) → Bool,
          (1 / 3 : ℝ) * (2 : ℝ) ^ U.card ≤
          ∑ pU : {j // j ∈ U} → Bool,
            if conceptDist D h (cb (eUV.symm (pV, pU))) > ε then (1 : ℝ) else 0 := by
        intro h
        let g : Fin U.card → Bool := fun idx => h (eFinU.symm idx).1.succ
        have hrm := fair_coins_reverse_markov hU_ge1 g
        -- Transport sum over Fin U.card → Bool to {j // j ∈ U} → Bool
        let eBits : ({j // j ∈ U} → Bool) ≃ (Fin U.card → Bool) :=
          Equiv.arrowCongr eFinU (Equiv.refl Bool)
        have htrans :
            (∑ b : Fin U.card → Bool,
              if (U.card : ℝ) / 4 < ∑ idx : Fin U.card, (if g idx ≠ b idx then (1 : ℝ) else 0)
                then (1 : ℝ) else 0) =
            ∑ pU : {j // j ∈ U} → Bool,
              if (U.card : ℝ) / 4 < ∑ j : {j // j ∈ U}, (if h j.1.succ ≠ pU j then (1 : ℝ) else 0)
                then (1 : ℝ) else 0 := by
          symm
          refine Fintype.sum_equiv eBits _ _ (fun pU => ?_)
          have hsum_eq :
              (∑ j : {j // j ∈ U}, if h j.1.succ ≠ pU j then (1 : ℝ) else 0) =
              ∑ idx : Fin U.card, if g idx ≠ eBits pU idx then (1 : ℝ) else 0 := by
            refine Fintype.sum_equiv eFinU _ _ (fun j => ?_)
            simp [g, eBits]
          rw [hsum_eq]
        rw [htrans] at hrm
        refine le_trans hrm (Finset.sum_le_sum fun pU _ => ?_)
        split_ifs with hgt hdist
        · exact le_rfl
        · exfalso
          apply hdist
          -- conceptDist D h (cb (eUV.symm (pV, pU))) ≥ (8ε / k) * (# disagreements in U) > ε
          have hdist_ge :
              (8 * ε / (k : ℝ)) *
                (∑ j : {j // j ∈ U}, if h j.1.succ ≠ pU j then (1 : ℝ) else 0) ≤
              conceptDist D h (cb (eUV.symm (pV, pU))) := by
            unfold conceptDist
            rw [Fin.sum_univ_succ]
            have h0_nn : 0 ≤ (if h 0 ≠ cb (eUV.symm (pV, pU)) 0 then D.prob 0 else 0) := by
              split_ifs; exact D.nonneg 0; exact le_rfl
            have hsub_sum :
                (8 * ε / (k : ℝ)) *
                  (∑ j : {j // j ∈ U}, if h j.1.succ ≠ pU j then (1 : ℝ) else 0) ≤
                ∑ j : Fin k, if h j.succ ≠ cb (eUV.symm (pV, pU)) j.succ
                  then D.prob j.succ else 0 := by
              rw [Finset.mul_sum]
              have hcoe :
                  (∑ j : {j // j ∈ U}, (8 * ε / (k : ℝ)) * (if h j.1.succ ≠ pU j then (1 : ℝ) else 0)) =
                  ∑ j ∈ U, if h j.succ ≠ cb (eUV.symm (pV, pU)) j.succ then D.prob j.succ else 0 := by
                rw [← Finset.sum_coe_sort U]
                apply Finset.sum_congr rfl; intro j _
                have hnotV : j.1 ∉ V := by simp [V]
                have hcb_eq : cb (eUV.symm (pV, pU)) j.1.succ = pU j := by
                  simp [cb, eUV, hnotV]
                rw [hcb_eq]
                simp only [D, Fin.cases_succ]
                split_ifs <;> ring
              rw [hcoe]
              apply Finset.sum_le_univ_sum_of_nonneg
              intro j; split_ifs; exact D.nonneg j.succ; exact le_rfl
            linarith
          have hstrict2 : (8 * ε / (k : ℝ)) * ((U.card : ℝ) / 4) <
              (8 * ε / (k : ℝ)) * (∑ j : {j // j ∈ U}, if h j.1.succ ≠ pU j then (1 : ℝ) else 0) :=
            mul_lt_mul_of_pos_left hgt (by positivity)
          have hbound : ε ≤ (8 * ε / (k : ℝ)) * ((U.card : ℝ) / 4) := by
            have h1 : (k : ℝ) / 8 ≤ (U.card : ℝ) / 4 := by linarith
            have h2 : (8 * ε / (k : ℝ)) * ((k : ℝ) / 8) = ε := by field_simp [ne_of_gt hk_pos]
            have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * ε / (k : ℝ))
            linarith
          linarith
        · norm_num
        · exact le_rfl
      calc (1 / 3 : ℝ) * (2 : ℝ) ^ U.card
          = (∑ h : Fin (k + 1) → Bool, q.prob h) * ((1 / 3 : ℝ) * (2 : ℝ) ^ U.card) := by
              rw [q.sum_one, one_mul]
        _ = ∑ h : Fin (k + 1) → Bool, q.prob h * ((1 / 3 : ℝ) * (2 : ℝ) ^ U.card) :=
              Finset.sum_mul _ _ _
        _ ≤ ∑ h : Fin (k + 1) → Bool, q.prob h *
              ∑ pU : {j // j ∈ U} → Bool,
                if conceptDist D h (cb (eUV.symm (pV, pU))) > ε then (1 : ℝ) else 0 :=
              Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hh_ge h) (q.nonneg h))
    -- Sum hinner over all 2^{V.card} choices of pV
    have hsum_V := Finset.sum_le_sum (s := (Finset.univ : Finset ({j // j ∈ V} → Bool)))
      (fun pV _ => hinner pV)
    have hcard_V : (∑ _pV : {j // j ∈ V} → Bool, (1 / 3 : ℝ) * (2 : ℝ) ^ U.card) =
        (1 / 3 : ℝ) * (2 : ℝ) ^ k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, nsmul_eq_mul]
      push_cast
      rw [mul_left_comm, ← pow_add, hVU_card]
    linarith
  -- Step 4: Markov on nzCount S gives P(nzCount S ≤ k/2) ≥ 1/2!
  have hprob_sum1 : ∑ S : Fin m → Fin (k + 1), ∏ i : Fin m, D.prob (S i) = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin m) (x : Fin (k + 1)) => D.prob x)).symm
    simpa [D.sum_one] using h
  have hnz_exp :
      ∑ S : Fin m → Fin (k + 1), (∏ i : Fin m, D.prob (S i)) * nzCount S =
        (m : ℝ) * (8 * ε) := by
    simp only [nzCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin m,
        ∑ S : Fin m → Fin (k + 1), (∏ j : Fin m, D.prob (S j)) * (if S i ≠ 0 then (1 : ℝ) else 0) =
          8 * ε := by
      intro i
      have hfac : ∀ S : Fin m → Fin (k + 1),
          (∏ j : Fin m, D.prob (S j)) * (if S i ≠ 0 then (1 : ℝ) else 0) =
          ∏ j : Fin m, (if j = i then (if S j ≠ 0 then D.prob (S j) else 0) else D.prob (S j)) := by
        intro S
        have h1 : ∀ j : Fin m,
            (if j = i then (if S j ≠ 0 then D.prob (S j) else 0) else D.prob (S j)) =
            D.prob (S j) * (if j = i then (if S j ≠ 0 then (1 : ℝ) else 0) else 1) := by
          intro j; by_cases hj : j = i <;> simp [hj]
        simp_rw [h1, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro habs; exact False.elim (habs (Finset.mem_univ i))
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun (j : Fin m) (x : Fin (k + 1)) =>
        if j = i then (if x ≠ 0 then D.prob x else 0) else D.prob x)]
      rw [Finset.prod_eq_single i]
      · simp only [↓reduceIte]
        rw [Fin.sum_univ_succ]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.succ_ne_zero, not_false_eq_true,
          zero_add, D, Fin.cases_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [ne_of_gt hk_pos]
      · intro j _ hne; simp [hne, D.sum_one]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    simp_rw [hcoord]
    simp
  have hmarkov_nz :
      ((k : ℝ) / 2) *
        (∑ S : Fin m → Fin (k + 1), if (k : ℝ) / 2 < nzCount S then ∏ i : Fin m, D.prob (S i) else 0) ≤
      (m : ℝ) * (8 * ε) := by
    rw [← hnz_exp, Finset.mul_sum]
    apply Finset.sum_le_sum; intro S _
    have hprod_nn : 0 ≤ ∏ i : Fin m, D.prob (S i) := Finset.prod_nonneg (fun i _ => D.nonneg _)
    have hnz_nn : 0 ≤ nzCount S := Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    split_ifs with hgt
    · nlinarith
    · rw [mul_zero]; exact mul_nonneg hprod_nn hnz_nn
  have hprob_good :
      (1 / 2 : ℝ) ≤
      ∑ S : Fin m → Fin (k + 1), if nzCount S ≤ (k : ℝ) / 2 then ∏ i : Fin m, D.prob (S i) else 0 := by
    have hsplit_prob :
        (∑ S : Fin m → Fin (k + 1), if nzCount S ≤ (k : ℝ) / 2 then ∏ i : Fin m, D.prob (S i) else 0) +
        (∑ S : Fin m → Fin (k + 1), if (k : ℝ) / 2 < nzCount S then ∏ i : Fin m, D.prob (S i) else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hprob_sum1]
      apply Finset.sum_congr rfl; intro S _
      by_cases h : nzCount S ≤ (k : ℝ) / 2
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have hm8 : (m : ℝ) * (8 * ε) ≤ (k : ℝ) / 4 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * ε)).mp hm_small
      linarith
    have hbad_le : (∑ S : Fin m → Fin (k + 1),
        if (k : ℝ) / 2 < nzCount S then ∏ i : Fin m, D.prob (S i) else 0) ≤ 1 / 2 := by
      nlinarith
    linarith
  -- Step 5: Combine Fubini + hgood_sample + hprob_good → contradiction with δ ≤ 1/100!
  have htotal_ge : (1 / 6 : ℝ) * (2 : ℝ) ^ k ≤ ∑ b : Fin k → Bool, pacFailureProb L D (cb b) ε := by
    rw [hfubini]
    have hstep1 :
        ∑ S : Fin m → Fin (k + 1),
          (if nzCount S ≤ (k : ℝ) / 2 then ∏ i : Fin m, D.prob (S i) else 0) * ((1 / 3 : ℝ) * (2 : ℝ) ^ k) ≤
        ∑ S : Fin m → Fin (k + 1), (∏ i : Fin m, D.prob (S i)) *
          ∑ b : Fin k → Bool, ∑ h : Fin (k + 1) → Bool,
            if conceptDist D h (cb b) > ε then
              (L.hypDist (fun i => (S i, cb b (S i)))).prob h else 0 := by
      apply Finset.sum_le_sum; intro S _
      have hprod_nn : 0 ≤ ∏ i : Fin m, D.prob (S i) := Finset.prod_nonneg (fun i _ => D.nonneg _)
      split_ifs with hle
      · exact mul_le_mul_of_nonneg_left (hgood_sample S hle) hprod_nn
      · rw [zero_mul]
        apply mul_nonneg hprod_nn
        apply Finset.sum_nonneg; intro b _
        apply Finset.sum_nonneg; intro h _
        split_ifs
        · exact (L.hypDist _).nonneg h
        · exact le_rfl
    rw [← Finset.sum_mul] at hstep1
    have hstep2 : (1 / 2 : ℝ) * ((1 / 3 : ℝ) * (2 : ℝ) ^ k) ≤
        (∑ S : Fin m → Fin (k + 1),
          if nzCount S ≤ (k : ℝ) / 2 then ∏ i : Fin m, D.prob (S i) else 0) *
          ((1 / 3 : ℝ) * (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hprob_good (by positivity)
    linarith
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  nlinarith

/-- **Classical PAC VC-Dimension Sample-Complexity Lower Bound** (first principles):
For ANY randomized learner `L : RandomizedLearner d m` on a shattered set of size `d ≥ 2`,
and ANY `0 < ε ≤ 1/8`, `0 < δ ≤ 1/100`, if `L` achieves `(ε, δ)`-PAC accuracy across all
distributions `D` and concepts `c` on `Fin d`, then
  `(1 / 128) * ((d + ln(1/δ)) / ε) ≤ m`. -/
theorem classical_pac_vc_lower_bound {d m : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ100 : δ ≤ 1 / 100)
    (L : RandomizedLearner d m)
    (hpac : ∀ (D : FiniteDist (Fin d)) (c : Fin d → Bool), pacFailureProb L D c ε ≤ δ) :
    (1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε) ≤ (m : ℝ) := by
  have h1 := classical_pac_vc_dim_lower hd hε0 hε8 hδ100 L hpac
  have h2 := classical_pac_log_delta_lower hd hε0 hε8 hδ0 hδ100 L hpac
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hdiv_nn : 0 ≤ Real.log (1 / δ) / ε := div_nonneg hlog_nn (le_of_lt hε0)
  have h2' : (1 / 64 : ℝ) * (Real.log (1 / δ) / ε) ≤ (m : ℝ) := by linarith
  have halg : (1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε) =
      ((1 / 64 : ℝ) * ((d : ℝ) / ε) + (1 / 64 : ℝ) * (Real.log (1 / δ) / ε)) / 2 := by ring
  rw [halg]; linarith

/-- Tensor product pure state `⨂_{k=1}^m |ψ_{b_k}⟩` on `Fin m → n`, choosing `ψ₁` where
`b k = true` and `ψ₂` where `b k = false` (Appendix A Eq. (38)). -/
def tensorPureState {n : Type*} {m : ℕ} (ψ₁ ψ₂ : n → ℂ) (b : Fin m → Bool) :
    (Fin m → n) → ℂ :=
  fun f => ∏ k : Fin m, if b k then ψ₁ (f k) else ψ₂ (f k)

private lemma tensorPureState_unit {n : Type*} [Fintype n] {m : ℕ}
    {ψ₁ ψ₂ : n → ℂ} (h1 : vecNormSq ψ₁ = 1) (h2 : vecNormSq ψ₂ = 1) (b : Fin m → Bool) :
    vecNormSq (tensorPureState ψ₁ ψ₂ b) = 1 := by
  unfold vecNormSq tensorPureState
  have hfac : ∀ f : Fin m → n,
      ‖∏ k : Fin m, (if b k then ψ₁ (f k) else ψ₂ (f k))‖ ^ 2 =
      ∏ k : Fin m, ‖if b k then ψ₁ (f k) else ψ₂ (f k)‖ ^ 2 := by
    intro f; rw [norm_prod, Finset.prod_pow]
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (k : Fin m) (x : n) => ‖if b k then ψ₁ x else ψ₂ x‖ ^ 2)]
  have hterm : ∀ k : Fin m, ∑ x : n, ‖if b k then ψ₁ x else ψ₂ x‖ ^ 2 = 1 := by
    intro k
    cases b k
    · exact h2
    · exact h1
  simp [hterm]

private lemma tensorPureState_overlap_sq {n : Type*} [Fintype n] {m : ℕ}
    (ψ₁ ψ₂ : n → ℂ) (b : Fin m → Bool) :
    ‖∑ f : Fin m → n, star (tensorPureState ψ₁ ψ₂ b f) * tensorPureState ψ₂ ψ₁ b f‖ ^ 2 =
      (‖∑ i : n, star (ψ₁ i) * ψ₂ i‖ ^ 2) ^ m := by
  have hprod :
      (∑ f : Fin m → n, star (tensorPureState ψ₁ ψ₂ b f) * tensorPureState ψ₂ ψ₁ b f) =
      ∏ k : Fin m, ∑ x : n,
        star (if b k then ψ₁ x else ψ₂ x) * (if b k then ψ₂ x else ψ₁ x) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro f _
    unfold tensorPureState
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hprod, norm_prod, ← Finset.prod_pow]
  have hcoord : ∀ k : Fin m,
      ‖∑ x : n, star (if b k then ψ₁ x else ψ₂ x) * (if b k then ψ₂ x else ψ₁ x)‖ ^ 2 =
        ‖∑ i : n, star (ψ₁ i) * ψ₂ i‖ ^ 2 := by
    intro k
    cases b k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : ∑ x : n, star (ψ₂ x) * ψ₁ x = star (∑ i : n, star (ψ₁ i) * ψ₂ i) := by
        rw [star_sum]; apply Finset.sum_congr rfl; intro i _; rw [star_mul, star_star]
      rw [hst, norm_star]
    · simp
  simp_rw [hcoord]
  simp

/-- **Unconditional Proposition 1 (`c001`, Section 3 Eq. (6) & Appendix A Eqs. (35)–(41))**:
Discharges BOTH the classical VC lower bound AND the pure-state Helstrom lower bound completely
from first principles (zero external hypotheses):
for ANY `(ε, δ)`-PAC learner on a shattered set of size `d ≥ 2` (`0 < ε ≤ 1/8`, `0 < δ ≤ 1/100`)
and ANY opposite pair of unit states `ψ₁, ψ₂ : n → ℂ` with fidelity `F = |⟨ψ₁|ψ₂⟩|² ∈ (0, 1)`
whose `m`-copy states `|ϕ₁(b)⟩ = ⨂ |ψ_{b_k}⟩` and `|ϕ₂(b)⟩ = ⨂ |ψ_{¬b_k}⟩` are discriminated with
average error `≤ δ` by some POVM `0 ≤ M ≤ 1`,
  `(1 / 256) * (d / ε + ln(1/δ) * (1 / ε + 1 / (-ln F))) ≤ m`. -/
theorem proposition1_unconditional_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {d m : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ100 : δ ≤ 1 / 100)
    (L : RandomizedLearner d m)
    (hpac : ∀ (D : FiniteDist (Fin d)) (c : Fin d → Bool), pacFailureProb L D c ε ≤ δ)
    {ψ₁ ψ₂ : n → ℂ} (hψ1 : vecNormSq ψ₁ = 1) (hψ2 : vecNormSq ψ₂ = 1)
    (hF0 : 0 < ‖∑ i : n, star (ψ₁ i) * ψ₂ i‖ ^ 2)
    (hF1 : ‖∑ i : n, star (ψ₁ i) * ψ₂ i‖ ^ 2 < 1)
    (b : Fin m → Bool) {M : Matrix (Fin m → n) (Fin m → n) ℂ}
    (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hdisc : (1 / 2 : ℝ) *
      (((1 - M) * pureProj (tensorPureState ψ₁ ψ₂ b)).trace.re +
        (M * pureProj (tensorPureState ψ₂ ψ₁ b)).trace.re) ≤ δ) :
    let F := ‖∑ i : n, star (ψ₁ i) * ψ₂ i‖ ^ 2
    (1 / 256 : ℝ) * ((d : ℝ) / ε + Real.log (1 / δ) * (1 / ε + 1 / (-Real.log F))) ≤ (m : ℝ) := by
  dsimp only
  set F := ‖∑ i : n, star (ψ₁ i) * ψ₂ i‖ ^ 2
  have hclass := classical_pac_vc_lower_bound hd hε0 hε8 hδ0 hδ100 L hpac
  -- Prove Helstrom error bound from first principles
  let ϕ₁ := tensorPureState ψ₁ ψ₂ b
  let ϕ₂ := tensorPureState ψ₂ ψ₁ b
  have hϕ1 := tensorPureState_unit hψ1 hψ2 b
  have hϕ2 := tensorPureState_unit hψ2 hψ1 b
  have hP_psd : ∀ ϕ : (Fin m → n) → ℂ, (pureProj ϕ).PosSemidef := fun ϕ => by
    have hH : (pureProj ϕ).IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, pureProj, mul_comm]
    refine posSemidef_of_re_dotProduct_nonneg hH (fun x => ?_)
    have hq : star x ⬝ᵥ (pureProj ϕ *ᵥ x) = star (∑ i, star (ϕ i) * x i) * (∑ j, star (ϕ j) * x j) := by
      simp only [dotProduct, mulVec, pureProj, Matrix.of_apply, Pi.star_apply, star_sum, star_mul,
        star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : ((‖∑ j, (starRingEnd ℂ) (ϕ j) * x j‖ ^ 2 : ℝ) : ℂ).re =
        ‖∑ j, (starRingEnd ℂ) (ϕ j) * x j‖ ^ 2 := Complex.ofReal_re _
    norm_cast
    exact sq_nonneg _
  have hP_tr : ∀ ϕ : (Fin m → n) → ℂ, vecNormSq ϕ = 1 → (pureProj ϕ).trace = 1 := fun ϕ hϕ => by
    simp only [Matrix.trace, Matrix.diag, pureProj, Matrix.of_apply]
    have h := vecNormSq_eq_dotProduct ϕ
    rw [hϕ] at h
    simpa [dotProduct, mul_comm] using h.symm
  have hhel := helstrom_povm_lower_bound (hP_psd ϕ₁) (hP_psd ϕ₂) (hP_tr ϕ₁ hϕ1) (hP_tr ϕ₂ hϕ2)
    hM0 hM1
  have htn := pureProj_sub_traceNorm hϕ1 hϕ2
  have hov := tensorPureState_overlap_sq ψ₁ ψ₂ b
  have herr : (1 / 2 : ℝ) * (1 - Real.sqrt (1 - F ^ (m : ℝ))) ≤ δ := by
    rw [Real.rpow_natCast]
    have h1 : (1 / 2 : ℝ) * (1 - Real.sqrt (1 - F ^ m)) =
        (1 / 2 : ℝ) * (1 - (2 * Real.sqrt (1 - F ^ m)) / 2) := by ring
    rw [h1, ← hov, ← htn]
    exact le_trans hhel hdisc
  have hp1 := proposition1_opposite_pair_lower_bound (d := (d : ℝ)) (ε := ε) (δ := δ) (F := F)
    (t := (m : ℝ)) (cL := 1 / 128) (by norm_num) hF0 hF1 (Nat.cast_nonneg m) hδ0 hδ100 hclass herr
  have hmin : min (1 / 128 : ℝ) (1 / 2) / 2 = 1 / 256 := by norm_num
  rwa [hmin] at hp1

/-- Exact finite-sample PAC failure probability of the Proposition 2 two-branch algorithm
(Eqs. (7)–(9)) on a non-constant concept (`[0, 1]` or `[1, 0]`) over `{|ψ₁⟩, |ψ₂⟩}` where
`p = P_D(label = 1) ∈ [0, 1]` and squared overlap `F = |⟨ψ₁|ψ₂⟩|²`:
- if all `m` labels are `false` (prob `(1 - p)^m`, output `[0, 0]`): error `p`, fails iff `p > ε`;
- if all `m` labels are `true` (prob `p^m`, output `[1, 1]`): error `1 - p`, fails iff `1 - p > ε`;
- otherwise (mixed labels): Helstrom discrimination error per concept at most `1 - √(1 - F^m)`. -/
noncomputable def prop2TwoBranchFailProb (m : ℕ) (p ε F : ℝ) : ℝ :=
  ∑ ω : Fin m → Bool, bernoulliProb m p ω *
    if (∀ i : Fin m, ω i = false) then (if p > ε then (1 : ℝ) else 0)
    else if (∀ i : Fin m, ω i = true) then (if 1 - p > ε then (1 : ℝ) else 0)
    else (1 - Real.sqrt (1 - F ^ (m : ℝ)))

/-- **Unconditional Proposition 2 (`c001`, Section 3 Eqs. (7)–(9))**:
For ANY `0 < ε < 1`, `0 < δ < 1`, `0 < F < 1`, ANY label-1 probability `p ∈ [0, 1]` over
`{|ψ₁⟩, |ψ₂⟩}`, and ANY sample count `m : ℕ` satisfying
  `ln(4 / δ) / ε ≤ m` and `2 ln(2 / δ) / (-ln F) ≤ m`,
the exact finite-sample total failure probability of the two-branch constant/Helstrom algorithm
satisfies `prop2TwoBranchFailProb m p ε F ≤ δ`. (For constant concepts `[0, 0]` and `[1, 1]`,
all `m` labels always agree and the algorithm outputs the exact concept with failure probability `0 ≤ δ`.) -/
theorem proposition2_unconditional_two_state_pac {m : ℕ} {p ε δ F : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hF0 : 0 < F) (hF1 : F < 1)
    (ht_const : Real.log (4 / δ) / ε ≤ (m : ℝ))
    (ht_hel : 2 * Real.log (2 / δ) / (-Real.log F) ≤ (m : ℝ)) :
    prop2TwoBranchFailProb m p ε F ≤ δ := by
  have hm_ge0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_pos : 1 ≤ m := by
    have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hm_gt0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hlog4 hε0) ht_const
    exact Nat.pos_of_ne_zero (by intro h; rw [h] at hm_gt0; simp at hm_gt0)
  -- Constant-branch bound: (1 - ε)^m ≤ δ / 4
  have hconst_le : (1 - ε) ^ m ≤ δ / 4 := by
    have hneglogF : 0 < -Real.log F := by have := Real.log_neg hF0 hF1; linarith
    have hhel_weak : 2 * Real.log (1 / δ) / (-Real.log F) ≤ (m : ℝ) := by
      have hlog_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
        Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ hδ0 hδ0]; linarith)
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hneglogF)) ht_hel
    have h1 := (proposition2_two_state_upper_bound hε0 hε1 hδ0 hF0 hF1 hm_ge0 ht_const hhel_weak).1
    rwa [Real.rpow_natCast] at h1
  -- Helstrom-branch bound: 1 - √(1 - F^m) ≤ δ / 2
  have hhel_le : 1 - Real.sqrt (1 - F ^ (m : ℝ)) ≤ δ / 2 := by
    have hFt_pos : 0 < F ^ (m : ℝ) := Real.rpow_pos_of_pos hF0 _
    have hFt_le1 : F ^ (m : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt hF0) (le_of_lt hF1) hm_ge0
    have hneglogF : 0 < -Real.log F := by have := Real.log_neg hF0 hF1; linarith
    have hstep1 : 1 - Real.sqrt (1 - F ^ (m : ℝ)) ≤ Real.sqrt (F ^ (m : ℝ)) := by
      have hu0 : 0 ≤ F ^ (m : ℝ) := le_of_lt hFt_pos
      have hle : F ^ (m : ℝ) ≤ Real.sqrt (F ^ (m : ℝ)) := by
        have h1 := Real.sqrt_le_sqrt (show (F ^ (m : ℝ)) ^ 2 ≤ F ^ (m : ℝ) by nlinarith)
        rwa [Real.sqrt_sq hu0] at h1
      have hsq : (1 - Real.sqrt (F ^ (m : ℝ))) ^ 2 ≤ 1 - F ^ (m : ℝ) := by
        nlinarith [Real.sq_sqrt hu0]
      have h1msq_nn : 0 ≤ 1 - Real.sqrt (F ^ (m : ℝ)) := by
        have : Real.sqrt (F ^ (m : ℝ)) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hFt_le1
        linarith
      have hle_sqrt : 1 - Real.sqrt (F ^ (m : ℝ)) ≤ Real.sqrt (1 - F ^ (m : ℝ)) := by
        rw [← Real.sqrt_sq h1msq_nn]; exact Real.sqrt_le_sqrt hsq
      linarith
    have hm_logF : (m : ℝ) * Real.log F ≤ -2 * Real.log (2 / δ) := by
      have := (div_le_iff₀ hneglogF).mp ht_hel; linarith
    have hFt_le_sq : F ^ (m : ℝ) ≤ (δ / 2) ^ 2 := by
      have hlog_sq : Real.log ((δ / 2) ^ 2) = -2 * Real.log (2 / δ) := by
        rw [Real.log_pow]; push_cast
        have hinv : Real.log (δ / 2) = -Real.log (2 / δ) := by
          rw [← Real.log_inv]; congr 1; field_simp [ne_of_gt hδ0]
        rw [hinv]; ring
      have hexp := Real.exp_le_exp.mpr (by linarith : (m : ℝ) * Real.log F ≤ Real.log ((δ / 2) ^ 2))
      rw [Real.exp_log (by positivity)] at hexp
      rwa [Real.rpow_def_of_pos hF0, mul_comm]
    have hsqrt_le : Real.sqrt (F ^ (m : ℝ)) ≤ δ / 2 := by
      have h := Real.sqrt_le_sqrt hFt_le_sq
      rwa [Real.sqrt_sq (by positivity)] at h
    exact le_trans hstep1 hsqrt_le
  -- Split prop2TwoBranchFailProb into allFalse, allTrue, and mixed outcomes
  let ωF : Fin m → Bool := fun _ => false
  let ωT : Fin m → Bool := fun _ => true
  have hωFT : ωF ≠ ωT := by
    intro h
    have h0 := congrFun h ⟨0, hm_pos⟩
    simp [ωF, ωT] at h0
  have hhel_nn : 0 ≤ 1 - Real.sqrt (1 - F ^ (m : ℝ)) := by
    have hFt_pos : 0 < F ^ (m : ℝ) := Real.rpow_pos_of_pos hF0 _
    have hsq1 : Real.sqrt (1 - F ^ (m : ℝ)) ≤ 1 := by
      calc Real.sqrt (1 - F ^ (m : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    linarith
  have hupper : prop2TwoBranchFailProb m p ε F ≤
      (bernoulliProb m p ωF * (if p > ε then (1 : ℝ) else 0) +
       bernoulliProb m p ωT * (if 1 - p > ε then (1 : ℝ) else 0)) +
      (1 - Real.sqrt (1 - F ^ (m : ℝ))) := by
    unfold prop2TwoBranchFailProb
    have hpointwise : ∀ ω : Fin m → Bool,
        bernoulliProb m p ω *
          (if (∀ i : Fin m, ω i = false) then (if p > ε then (1 : ℝ) else 0)
           else if (∀ i : Fin m, ω i = true) then (if 1 - p > ε then (1 : ℝ) else 0)
           else (1 - Real.sqrt (1 - F ^ (m : ℝ)))) ≤
        (if ω = ωF then bernoulliProb m p ωF * (if p > ε then (1 : ℝ) else 0) else 0) +
        (if ω = ωT then bernoulliProb m p ωT * (if 1 - p > ε then (1 : ℝ) else 0) else 0) +
        bernoulliProb m p ω * (1 - Real.sqrt (1 - F ^ (m : ℝ))) := by
      intro ω
      have hnn := bernoulliProb_nonneg hp0 hp1 ω
      by_cases hF : ∀ i : Fin m, ω i = false
      · have hω : ω = ωF := funext hF
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hF))]
        subst hω
        simp only [↓reduceIte, hωFT, add_zero]
        nlinarith [mul_nonneg hnn hhel_nn]
      · by_cases hT : ∀ i : Fin m, ω i = true
        · have hω : ω = ωT := funext hT
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hF h)),
            ite_eq_left_iff.mpr (fun h => False.elim (h hT))]
          subst hω
          simp only [↓reduceIte, Ne.symm hωFT, zero_add]
          nlinarith [mul_nonneg hnn hhel_nn]
        · have hnotF : ω ≠ ωF := fun h => hF (fun i => by rw [h])
          have hnotT : ω ≠ ωT := fun h => hT (fun i => by rw [h])
          simp [hF, hT, hnotF, hnotT]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Bool)))
      (fun ω _ => hpointwise ω)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul, bernoulliProb_sum_one, one_mul] at hsum
    exact hsum
  have hωF_prob : bernoulliProb m p ωF = (1 - p) ^ m := by
    simp [bernoulliProb, ωF]
  have hωT_prob : bernoulliProb m p ωT = p ^ m := by
    simp [bernoulliProb, ωT]
  have hbranchF : bernoulliProb m p ωF * (if p > ε then (1 : ℝ) else 0) ≤ δ / 4 := by
    rw [hωF_prob]
    split_ifs with hgt
    · rw [mul_one]
      exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) m) hconst_le
    · linarith
  have hbranchT : bernoulliProb m p ωT * (if 1 - p > ε then (1 : ℝ) else 0) ≤ δ / 4 := by
    rw [hωT_prob]
    split_ifs with hgt
    · rw [mul_one]
      exact le_trans (pow_le_pow_left₀ hp0 (by linarith) m) hconst_le
    · linarith
  linarith

/-- **Unconditional Theorem 1 (`c003`, Section 4 Eq. (12) & Appendix B Eqs. (42)–(55))**:
Discharges BOTH the classical VC lower bound AND Audenaert's quantum Chernoff trace-norm lower
bound (Eq. (53)) completely from first principles (zero external hypotheses):
for ANY `(ε, δ)`-PAC learner `L : RandomizedLearner d t` on a shattered set of size `d ≥ 2`
(`0 < ε ≤ 1/8`, `0 < δ ≤ 1/100`), ANY density matrices `ρ, σ : Matrix n n ℂ` with
`0 < Q(ρ, σ) < 1` (so `C_Q(ρ, σ) > 0`), and ANY `t`-copy POVM `0 ≤ M ≤ 1` discriminating
`ρ^{⊗t}` from `σ^{⊗t}` with average error `≤ δ`,
  `ln(1 / (4 δ (1 - δ))) / (2 C_Q(ρ, σ)) ≤ t` AND
  `(1 / 512) * (d / ε + ln(1/δ) * (1 / ε + 1 / C_Q(ρ, σ))) ≤ t`. -/
theorem theorem1_unconditional_chernoff_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {d t : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ100 : δ ≤ 1 / 100)
    (L : RandomizedLearner d t)
    (hpac : ∀ (D : FiniteDist (Fin d)) (c : Fin d → Bool), pacFailureProb L D c ε ≤ δ)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hQ0 : 0 < quantumChernoffAffinity hρ hσ) (hQ1 : quantumChernoffAffinity hρ hσ < 1)
    {M : Matrix (Fin t → n) (Fin t → n) ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hdisc : (1 / 2 : ℝ) *
      (((1 - M) * tensorPowMatrix ρ t).trace.re +
        (M * tensorPowMatrix σ t).trace.re) ≤ δ) :
    Real.log (1 / (4 * δ * (1 - δ))) / (2 * quantumChernoffDist hρ hσ) ≤ (t : ℝ) ∧
    (1 / 512 : ℝ) * ((d : ℝ) / ε +
      Real.log (1 / δ) * (1 / ε + 1 / quantumChernoffDist hρ hσ)) ≤ (t : ℝ) := by
  have hCQ_pos : 0 < quantumChernoffDist hρ hσ := by
    unfold quantumChernoffDist
    have := Real.log_neg hQ0 hQ1
    linarith
  have hAud : (1 / 2 : ℝ) *
      (1 - Real.sqrt (1 - (Real.exp (-quantumChernoffDist hρ hσ)) ^ (2 * (t : ℝ)))) ≤ δ :=
    le_trans (tensorPow_helstrom_chernoff_lower_bound hρ hσ hρ1 hσ1 hQ0 t hM0 hM1) hdisc
  have hchern := theorem1_chernoff_sample_lower_bound hCQ_pos (Nat.cast_nonneg t) hδ0 (by linarith) hAud
  have hclass := classical_pac_vc_lower_bound hd hε0 hε8 hδ0 hδ100 L hpac
  refine ⟨hchern, ?_⟩
  -- Combine hclass : (1/128) * ((d + ln(1/δ)) / ε) ≤ t and hchern with ln(1/(4δ(1-δ))) ≥ (1/2) ln(1/δ)
  have hlog_half : (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log (1 / (4 * δ * (1 - δ))) := by
    have h16 : (16 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h4_le : 4 * δ * (1 - δ) ≤ 4 * δ := by nlinarith
    have h4δ_pos : 0 < 4 * δ * (1 - δ) := by nlinarith
    have hinv_ge : 1 / (4 * δ) ≤ 1 / (4 * δ * (1 - δ)) :=
      one_div_le_one_div_of_le h4δ_pos h4_le
    have hlog1 : Real.log (1 / (4 * δ)) ≤ Real.log (1 / (4 * δ * (1 - δ))) :=
      Real.log_le_log (by positivity) hinv_ge
    have hlog2 : Real.log (1 / (4 * δ)) = Real.log (1 / δ) - Real.log 4 := by
      have : (1 / (4 * δ) : ℝ) = (1 / δ) / 4 := by ring
      rw [this, Real.log_div (by positivity) (by norm_num)]
    have hlog4_le : Real.log 4 ≤ (1 / 2 : ℝ) * Real.log (1 / δ) := by
      have h := Real.log_le_log (by positivity) (show (4 : ℝ) ^ 2 ≤ 1 / δ by linarith)
      rw [Real.log_pow] at h; push_cast at h; linarith
    linarith
  have hchern2 : (1 / 4 : ℝ) * (Real.log (1 / δ) / quantumChernoffDist hρ hσ) ≤ (t : ℝ) := by
    have h1 : (1 / 2 : ℝ) * Real.log (1 / δ) / (2 * quantumChernoffDist hρ hσ) ≤
        Real.log (1 / (4 * δ * (1 - δ))) / (2 * quantumChernoffDist hρ hσ) :=
      div_le_div_of_nonneg_right hlog_half (by positivity)
    have hrew : (1 / 4 : ℝ) * (Real.log (1 / δ) / quantumChernoffDist hρ hσ) =
        (1 / 2 : ℝ) * Real.log (1 / δ) / (2 * quantumChernoffDist hρ hσ) := by ring
    linarith
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hcq_nn : 0 ≤ Real.log (1 / δ) / quantumChernoffDist hρ hσ := div_nonneg hlogδ_nn (le_of_lt hCQ_pos)
  have havg : ((1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε) +
      (1 / 128 : ℝ) * (Real.log (1 / δ) / quantumChernoffDist hρ hσ)) / 2 ≤ (t : ℝ) := by
    linarith
  have halg : (1 / 512 : ℝ) * ((d : ℝ) / ε +
      Real.log (1 / δ) * (1 / ε + 1 / quantumChernoffDist hρ hσ)) =
      (((1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε) +
        (1 / 128 : ℝ) * (Real.log (1 / δ) / quantumChernoffDist hρ hσ)) / 2) / 2 := by ring
  have hnn_rhs : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have hnn_lhs : 0 ≤ ((1 / 128 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / ε) +
      (1 / 128 : ℝ) * (Real.log (1 / δ) / quantumChernoffDist hρ hσ)) / 2 := by positivity
  linarith

end QatlibQuantumMachineLearning.Papers.QStatePAC26
