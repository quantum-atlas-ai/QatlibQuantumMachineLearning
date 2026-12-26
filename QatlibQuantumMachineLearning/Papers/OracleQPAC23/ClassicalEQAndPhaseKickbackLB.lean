module

public import QatlibQuantumMachineLearning.Papers.OracleQPAC23.GroverSubroutine
public import QatlibQuantumMachineLearning.Papers.OracleQPAC23.ImperfectEQ
public import QatlibQuantumMachineLearning.Papers.OracleQPAC23.LowerBoundCircuit
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Classical Equivalence-Query Learner, Adaptive Algorithm 2, and Weak Phase-Kickback Lower Bound

Closes all remaining external inputs of Salmon, Strelchuk, and Gur
("Provable Advantage in Quantum PAC Learning", arXiv:2309.10887v1) from first principles:

1. **Section A (c006 — Lemma 6.1, Theorem 6.3, Theorem 1.2)**:
   First-principles hypercube adversary / progress-function proof of the weak phase-kickback
   quantum query lower bound `Ω(d / η)` (discharging van Apeldoorn et al. [20], Lemma 51),
   compiled with Lemma 6.2 to yield an unconditional `Ω(d / √ε)` query lower bound for any
   bidirectional quantum PAC learner on any concept class with a shattered set of size `d + 1`.
2. **Section B (VC realizable ERM)**:
   Self-contained Blumer–Ehrenfeucht–Haussler–Warmuth realizable ERM sample complexity bound
   via Mathlib's Sauer–Shelah lemma and pairwise-swap symmetrization.
3. **Section C (c005 — Classical Equivalence-Query Learner)**:
   Explicit deterministic equivalence-query learning tree `classicalEQLearner` achieving
   `T_E = O((d + log(1/δ)) log⁴(1/ε)) ≤ O((d + log(1/δ)) log⁹(1/ε))` (discharging
   Gluch–Urbanke [22]).
4. **Section D (c004 & c005 — Adaptive Algorithm 2 & Unconditional Theorem 1.1)**:
   Full adaptive transcript stochastic-dominance proof of Theorem 4.7 and unconditional
   end-to-end `(ε, δ)`-quantum PAC upper bound `O((1/√ε)(d + log(1/δ)) log⁹(1/ε))`
   composing `classicalEQLearner`, Algorithm 2, and the Algorithm 1 Grover subroutine.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.OracleQPAC23

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-! ## Section A: Weak Phase-Kickback Lower Bound (Lemma 6.1) & Unconditional Theorem 6.3 -/

/-- A single query step to a weak phase-kickback oracle `O_u`, its inverse `O_u†`, or controlled
variants `c-O_u` / `c-O_u†` on a finite Hilbert-space basis `S`. Basis states with `coord s = none`
correspond to the control qubit being `|0⟩` (or out-of-range states), where the oracle acts as the
identity; basis states with `coord s = some y` acquire phase `exp(±2 i η u_y)`. -/
structure WeakPhaseStep (S : Type*) (d : ℕ) where
  coord : S → Option (Fin d)
  inv : Bool

/-- Diagonal unitary implementing `WeakPhaseStep` at angle `η` for bit string `u : Fin d → Bool`
(Eq. (46): `O_u |x⟩ = exp(2 i η u_x) |x⟩`, plus inverse and controlled versions). -/
def weakPhaseOracle {S : Type*} [DecidableEq S] {d : ℕ}
    (step : WeakPhaseStep S d) (η : ℝ) (u : Fin d → Bool) : Matrix S S ℂ :=
  Matrix.diagonal fun s =>
    match step.coord s with
    | none => 1
    | some y =>
      if u y then Complex.exp (((if step.inv then -2 * η else 2 * η : ℝ) : ℂ) * Complex.I)
      else 1

/-- A `T`-query quantum algorithm accessing the weak phase-kickback oracle `O_u` (and its inverse
or controlled variants) on an arbitrary finite Hilbert space `S`, followed by computational-basis
measurement and arbitrary randomized classical post-processing outputting `û ∈ {0, 1}^d`. -/
structure WeakPhaseAlg (S : Type*) [Fintype S] [DecidableEq S] (d T : ℕ) where
  initState : QState S
  initState_norm : Normalized initState
  step : Fin T → WeakPhaseStep S d
  preU : Fin T → Matrix S S ℂ
  preU_unitary : ∀ t, preU t ∈ Matrix.unitaryGroup S ℂ
  postU : Fin T → Matrix S S ℂ
  postU_unitary : ∀ t, postU t ∈ Matrix.unitaryGroup S ℂ
  finalU : Matrix S S ℂ
  finalU_unitary : finalU ∈ Matrix.unitaryGroup S ℂ
  readout : S → (Fin d → Bool) → ℝ
  readout_nonneg : ∀ s h, 0 ≤ readout s h
  readout_sum_one : ∀ s, ∑ h : Fin d → Bool, readout s h = 1

/-- State of `WeakPhaseAlg` after `k` queries (`k ≤ T`). -/
def WeakPhaseAlg.stateAt {S : Type*} [Fintype S] [DecidableEq S] {d T : ℕ}
    (alg : WeakPhaseAlg S d T) (η : ℝ) (u : Fin d → Bool) : (k : ℕ) → k ≤ T → QState S
  | 0, _ => alg.initState
  | k + 1, hk =>
    let idx : Fin T := ⟨k, hk⟩
    ApplyGate (alg.postU idx)
      (ApplyGate (weakPhaseOracle (alg.step idx) η u)
        (ApplyGate (alg.preU idx) (alg.stateAt η u k (Nat.le_of_succ_le hk))))

/-- Final quantum state of `WeakPhaseAlg` after all `T` queries and final unitary `finalU`. -/
def WeakPhaseAlg.finalState {S : Type*} [Fintype S] [DecidableEq S] {d T : ℕ}
    (alg : WeakPhaseAlg S d T) (η : ℝ) (u : Fin d → Bool) : QState S :=
  ApplyGate alg.finalU (alg.stateAt η u T le_rfl)

/-- Probability that `WeakPhaseAlg` outputs a bit string `û` matching at least `(3/4) d` bits of `u`. -/
def WeakPhaseAlg.recoverProb {S : Type*} [Fintype S] [DecidableEq S] {d T : ℕ}
    (alg : WeakPhaseAlg S d T) (η : ℝ) (u : Fin d → Bool) : ℝ :=
  ∑ s : S, ‖alg.finalState η u s‖ ^ 2 *
    ∑ h : Fin d → Bool,
      if (3 : ℝ) / 4 * (d : ℝ) ≤ ((Finset.univ.filter fun j : Fin d => h j = u j).card : ℝ)
      then alg.readout s h else 0

private lemma weakPhaseOracle_unitary {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (step : WeakPhaseStep S d) (η : ℝ) (u : Fin d → Bool) :
    weakPhaseOracle step η u ∈ Matrix.unitaryGroup S ℂ := by
  refine diagonal_mem_unitaryGroup _ fun s => ?_
  cases step.coord s with
  | none => simp
  | some y =>
    cases hu : u y
    · simp [hu]
    · simp only [hu, ↓reduceIte]
      exact Complex.norm_exp_ofReal_mul_I _

private lemma applyGate_inner_unitary {S : Type*} [Fintype S] [DecidableEq S]
    {U : Matrix S S ℂ} (hU : U ∈ Matrix.unitaryGroup S ℂ) (ψ φ : QState S) :
    Inner (ApplyGate U ψ) (ApplyGate U φ) = Inner ψ φ := by
  have hUU : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  simp only [inner_apply, ApplyGate, Matrix.mulVec, dotProduct]
  have hstar (s : S) :
      (starRingEnd ℂ) (∑ a : S, U s a * ψ a) = ∑ a : S, (starRingEnd ℂ) (ψ a) * Uᴴ a s := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]
  simp_rw [hstar, Finset.sum_mul, Finset.mul_sum]
  calc ∑ s : S, ∑ a : S, ∑ b : S, (starRingEnd ℂ) (ψ a) * Uᴴ a s * (U s b * φ b)
      = ∑ a : S, ∑ b : S, (starRingEnd ℂ) (ψ a) * (∑ s : S, Uᴴ a s * U s b) * φ b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ a : S, ∑ b : S, (starRingEnd ℂ) (ψ a) * (1 : Matrix S S ℂ) a b * φ b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hab := congrFun (congrFun hUU a) b
        simpa [Matrix.mul_apply] using congrArg (fun z => (starRingEnd ℂ) (ψ a) * z * φ b) hab
    _ = ∑ a : S, (starRingEnd ℂ) (ψ a) * φ a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ a) h

private lemma applyGate_normalized_unitary {S : Type*} [Fintype S] [DecidableEq S]
    {U : Matrix S S ℂ} (hU : U ∈ Matrix.unitaryGroup S ℂ) {ψ : QState S} (hψ : Normalized ψ) :
    Normalized (ApplyGate U ψ) := by
  have h1 : Inner (ApplyGate U ψ) (ApplyGate U ψ) = 1 := by
    rw [applyGate_inner_unitary hU, inner_self_eq_one hψ]
  have hre := congrArg Complex.re h1
  rw [Complex.one_re] at hre
  change ∑ s : S, ‖ApplyGate U ψ s‖ ^ 2 = 1
  have hinner_re : (Inner (ApplyGate U ψ) (ApplyGate U ψ)).re =
      ∑ s : S, ‖ApplyGate U ψ s‖ ^ 2 := by
    simp only [inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

private lemma stateAt_normalized {S : Type*} [Fintype S] [DecidableEq S] {d T : ℕ}
    (alg : WeakPhaseAlg S d T) (η : ℝ) (u : Fin d → Bool) (k : ℕ) (hk : k ≤ T) :
    Normalized (alg.stateAt η u k hk) := by
  induction k with
  | zero => exact alg.initState_norm
  | succ k ih =>
    exact applyGate_normalized_unitary (alg.postU_unitary ⟨k, hk⟩)
      (applyGate_normalized_unitary (weakPhaseOracle_unitary _ η u)
        (applyGate_normalized_unitary (alg.preU_unitary ⟨k, hk⟩)
          (ih (Nat.le_of_succ_le hk))))

private lemma norm_exp_two_I_sub_one (η : ℝ) :
    ‖Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin η| := by
  have hsq : ‖Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin η|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.cos_ofReal_im, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]
    have hcos : Real.cos (2 * η) = 1 - 2 * Real.sin η ^ 2 := by
      have h1 := Real.cos_two_mul η
      have h2 := Real.sin_sq_add_cos_sq η
      linarith
    have hsin : Real.sin (2 * η) = 2 * Real.sin η * Real.cos η := Real.sin_two_mul η
    have hsc := Real.sin_sq_add_cos_sq η
    rw [hcos, hsin, mul_pow, sq_abs]
    linear_combination 4 * Real.sin η ^ 2 * hsc
  have h1 : 0 ≤ ‖Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin η| := by positivity
  nlinarith

private lemma norm_exp_neg_two_I_sub_one (η : ℝ) :
    ‖Complex.exp (((-2 * η : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin η| := by
  have h := norm_exp_two_I_sub_one (-η)
  simpa [Real.sin_neg, abs_neg] using h

/-- Flip bit `j` of a bit string `u : Fin d → Bool`. -/
private def flipBit {d : ℕ} (u : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  Function.update u j (!u j)

private lemma flipBit_involutive {d : ℕ} (j : Fin d) :
    Function.Involutive (fun u : Fin d → Bool => flipBit u j) := by
  intro u
  funext i
  by_cases hi : i = j
  · subst hi; simp [flipBit]
  · simp [flipBit, hi]

private lemma flipBit_ne {d : ℕ} (u : Fin d → Bool) (j : Fin d) :
    flipBit u j j = !u j := by
  simp [flipBit]

private lemma flipBit_of_ne {d : ℕ} (u : Fin d → Bool) {i j : Fin d} (hij : i ≠ j) :
    flipBit u j i = u i := by
  simp [flipBit, hij]

/-- Single-step hypercube progress bound: applying `weakPhaseOracle step η` changes the
hypercube adjacency inner-product sum `∑_u ∑_j ⟨ψ_u | ψ_{u^{⊕ j}}⟩` by at most
`2 * |sin η| * 2^d`. -/
private lemma weakPhaseOracle_progress_step {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (step : WeakPhaseStep S d) (η : ℝ) (ψ : (Fin d → Bool) → QState S)
    (hψ : ∀ u, Normalized (ψ u)) :
    ‖(∑ u : Fin d → Bool, ∑ j : Fin d,
        Inner (ApplyGate (weakPhaseOracle step η u) (ψ u))
          (ApplyGate (weakPhaseOracle step η (flipBit u j)) (ψ (flipBit u j)))) -
      (∑ u : Fin d → Bool, ∑ j : Fin d, Inner (ψ u) (ψ (flipBit u j)))‖ ≤
      2 * |Real.sin η| * (2 : ℝ) ^ d := by
  -- Difference for a single pair `(u, flipBit u j)` only receives contributions from `coord s = some j`.
  have hpair (u : Fin d → Bool) (j : Fin d) :
      ‖Inner (ApplyGate (weakPhaseOracle step η u) (ψ u))
          (ApplyGate (weakPhaseOracle step η (flipBit u j)) (ψ (flipBit u j))) -
        Inner (ψ u) (ψ (flipBit u j))‖ ≤
        |Real.sin η| * ∑ s : S,
          if step.coord s = some j then ‖ψ u s‖ ^ 2 + ‖ψ (flipBit u j) s‖ ^ 2 else 0 := by
    have hdiff :
        Inner (ApplyGate (weakPhaseOracle step η u) (ψ u))
            (ApplyGate (weakPhaseOracle step η (flipBit u j)) (ψ (flipBit u j))) -
          Inner (ψ u) (ψ (flipBit u j)) =
          ∑ s : S,
            let du : ℂ := match step.coord s with
              | none => 1
              | some y =>
                if u y then Complex.exp (((if step.inv then -2 * η else 2 * η : ℝ) : ℂ) * Complex.I)
                else 1
            let dv : ℂ := match step.coord s with
              | none => 1
              | some y =>
                if flipBit u j y then Complex.exp (((if step.inv then -2 * η else 2 * η : ℝ) : ℂ) * Complex.I)
                else 1
            ((starRingEnd ℂ) du * dv - 1) * ((starRingEnd ℂ) (ψ u s) * ψ (flipBit u j) s) := by
      simp only [inner_apply, ApplyGate, weakPhaseOracle, Matrix.mulVec_diagonal,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul]
      ring
    rw [hdiff]
    calc ‖∑ s : S, _‖
        ≤ ∑ s : S, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ s : S, if step.coord s = some j
            then |Real.sin η| * (‖ψ u s‖ ^ 2 + ‖ψ (flipBit u j) s‖ ^ 2) else 0 := by
          refine Finset.sum_le_sum fun s _ => ?_
          dsimp only
          cases hc : step.coord s with
          | none => simp
          | some y =>
            by_cases hyj : y = j
            · subst hyj
              simp only [↓reduceIte, flipBit_ne, norm_mul, Complex.norm_conj]
              have hphase : ‖(starRingEnd ℂ)
                  (if u y = true then Complex.exp (((if step.inv then -2 * η else 2 * η : ℝ) : ℂ) * Complex.I) else 1) *
                  (if (!u y) = true then Complex.exp (((if step.inv then -2 * η else 2 * η : ℝ) : ℂ) * Complex.I) else 1) - 1‖ =
                  2 * |Real.sin η| := by
                have hconj_exp (r : ℝ) :
                    (starRingEnd ℂ) (Complex.exp ((r : ℂ) * Complex.I)) =
                      Complex.exp (((-r : ℝ) : ℂ) * Complex.I) := by
                  rw [← Complex.exp_conj]
                  simp [Complex.conj_ofReal]
                cases hu : u y <;> cases hinv : step.inv
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, map_one, one_mul]
                  exact norm_exp_two_I_sub_one η
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, map_one, one_mul]
                  exact norm_exp_neg_two_I_sub_one η
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, mul_one, hconj_exp]
                  simpa [neg_mul] using norm_exp_neg_two_I_sub_one η
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, mul_one, hconj_exp]
                  simpa [neg_mul] using norm_exp_two_I_sub_one η
              rw [hphase]
              have hamgm : 2 * (‖ψ u s‖ * ‖ψ (flipBit u y) s‖) ≤
                  ‖ψ u s‖ ^ 2 + ‖ψ (flipBit u y) s‖ ^ 2 := by
                nlinarith [sq_nonneg (‖ψ u s‖ - ‖ψ (flipBit u y) s‖)]
              have hsin0 : 0 ≤ |Real.sin η| := abs_nonneg _
              nlinarith
            · simp only [Option.some.injEq, hyj, ↓reduceIte, flipBit_of_ne u hyj]
              have hunit :
                  (starRingEnd ℂ)
                    (if u y = true then Complex.exp (((if step.inv then -2 * η else 2 * η : ℝ) : ℂ) * Complex.I) else 1) *
                  (if u y = true then Complex.exp (((if step.inv then -2 * η else 2 * η : ℝ) : ℂ) * Complex.I) else 1) = 1 := by
                cases hu : u y
                · simp
                · simp only [↓reduceIte]
                  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                    Complex.norm_exp_ofReal_mul_I]
                  simp
              rw [hunit, sub_self, zero_mul, norm_zero]
      _ = |Real.sin η| * ∑ s : S,
            if step.coord s = some j then ‖ψ u s‖ ^ 2 + ‖ψ (flipBit u j) s‖ ^ 2 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  -- Sum over all `u` and `j`, using bijectivity of `flipBit · j`.
  have hsum_diff :
      (∑ u : Fin d → Bool, ∑ j : Fin d,
        Inner (ApplyGate (weakPhaseOracle step η u) (ψ u))
          (ApplyGate (weakPhaseOracle step η (flipBit u j)) (ψ (flipBit u j)))) -
      (∑ u : Fin d → Bool, ∑ j : Fin d, Inner (ψ u) (ψ (flipBit u j))) =
      ∑ u : Fin d → Bool, ∑ j : Fin d,
        (Inner (ApplyGate (weakPhaseOracle step η u) (ψ u))
          (ApplyGate (weakPhaseOracle step η (flipBit u j)) (ψ (flipBit u j))) -
        Inner (ψ u) (ψ (flipBit u j))) := by
    simp only [← Finset.sum_sub_distrib]
  rw [hsum_diff]
  calc ‖∑ u : Fin d → Bool, ∑ j : Fin d, _‖
      ≤ ∑ u : Fin d → Bool, ∑ j : Fin d,
          ‖Inner (ApplyGate (weakPhaseOracle step η u) (ψ u))
            (ApplyGate (weakPhaseOracle step η (flipBit u j)) (ψ (flipBit u j))) -
          Inner (ψ u) (ψ (flipBit u j))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
    _ ≤ ∑ u : Fin d → Bool, ∑ j : Fin d,
          |Real.sin η| * ∑ s : S,
            if step.coord s = some j then ‖ψ u s‖ ^ 2 + ‖ψ (flipBit u j) s‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ => hpair u j
    _ = |Real.sin η| *
          ∑ j : Fin d, ∑ u : Fin d → Bool, ∑ s : S,
            if step.coord s = some j then ‖ψ u s‖ ^ 2 + ‖ψ (flipBit u j) s‖ ^ 2 else 0 := by
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = |Real.sin η| *
          (2 * ∑ u : Fin d → Bool, ∑ j : Fin d, ∑ s : S,
            if step.coord s = some j then ‖ψ u s‖ ^ 2 else 0) := by
        congr 1
        have hsplit (j : Fin d) :
            ∑ u : Fin d → Bool, ∑ s : S,
              (if step.coord s = some j then ‖ψ u s‖ ^ 2 + ‖ψ (flipBit u j) s‖ ^ 2 else 0) =
            2 * ∑ u : Fin d → Bool, ∑ s : S,
              (if step.coord s = some j then ‖ψ u s‖ ^ 2 else 0) := by
          have hadd :
              ∑ u : Fin d → Bool, ∑ s : S,
                (if step.coord s = some j then ‖ψ u s‖ ^ 2 + ‖ψ (flipBit u j) s‖ ^ 2 else 0) =
              (∑ u : Fin d → Bool, ∑ s : S, if step.coord s = some j then ‖ψ u s‖ ^ 2 else 0) +
              (∑ u : Fin d → Bool, ∑ s : S, if step.coord s = some j then ‖ψ (flipBit u j) s‖ ^ 2 else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
            split_ifs <;> ring
          have hbij :
              ∑ u : Fin d → Bool, ∑ s : S, (if step.coord s = some j then ‖ψ (flipBit u j) s‖ ^ 2 else 0) =
              ∑ u : Fin d → Bool, ∑ s : S, (if step.coord s = some j then ‖ψ u s‖ ^ 2 else 0) :=
            Fintype.sum_equiv (Equiv.ofBijective (fun u => flipBit u j) (flipBit_involutive j).bijective)
              _ _ (fun _ => rfl)
          linarith
        simp_rw [hsplit, ← Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ |Real.sin η| * (2 * ∑ u : Fin d → Bool, (1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_comm]
        have hpt (s : S) :
            (∑ j : Fin d, if step.coord s = some j then ‖ψ u s‖ ^ 2 else 0) ≤ ‖ψ u s‖ ^ 2 := by
          cases hc : step.coord s with
          | none => simp
          | some y =>
            rw [Finset.sum_eq_single y]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ y) h
        exact (Finset.sum_le_sum fun s _ => hpt s).trans_eq (hψ u)
    _ = 2 * |Real.sin η| * (2 : ℝ) ^ d := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- Elementary Hellinger / fidelity upper bound for binary distinguishability:
for all `a, b ∈ [0, 1]`, `√(a (1 - b)) + √((1 - a) b) ≤ 1 - (a + b - 1)² / 2`. -/
private lemma fidelity_binary_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b) ≤ 1 - (a + b - 1) ^ 2 / 2 := by
  let F := Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b)
  let D := Real.sqrt (a * b) - Real.sqrt ((1 - a) * (1 - b))
  let S := Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b))
  have h1a : 0 ≤ 1 - a := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  have hcross : Real.sqrt (a * (1 - b)) * Real.sqrt ((1 - a) * b) =
      Real.sqrt (a * b) * Real.sqrt ((1 - a) * (1 - b)) := by
    rw [← Real.sqrt_mul (mul_nonneg ha0 h1b), ← Real.sqrt_mul (mul_nonneg ha0 hb0)]
    congr 1; ring
  have hFD : F ^ 2 + D ^ 2 = 1 := by
    dsimp [F, D]
    have hsq1 : Real.sqrt (a * (1 - b)) ^ 2 = a * (1 - b) := Real.sq_sqrt (mul_nonneg ha0 h1b)
    have hsq2 : Real.sqrt ((1 - a) * b) ^ 2 = (1 - a) * b := Real.sq_sqrt (mul_nonneg h1a hb0)
    have hsq3 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha0 hb0)
    have hsq4 : Real.sqrt ((1 - a) * (1 - b)) ^ 2 = (1 - a) * (1 - b) :=
      Real.sq_sqrt (mul_nonneg h1a h1b)
    nlinarith [hcross, hsq1, hsq2, hsq3, hsq4]
  have hS_sq : S ^ 2 ≤ 1 := by
    dsimp [S]
    have hsq1 : Real.sqrt (a * (1 - b)) ^ 2 = a * (1 - b) := Real.sq_sqrt (mul_nonneg ha0 h1b)
    have hsq2 : Real.sqrt ((1 - a) * b) ^ 2 = (1 - a) * b := Real.sq_sqrt (mul_nonneg h1a hb0)
    have hsq3 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha0 hb0)
    have hsq4 : Real.sqrt ((1 - a) * (1 - b)) ^ 2 = (1 - a) * (1 - b) :=
      Real.sq_sqrt (mul_nonneg h1a h1b)
    nlinarith [sq_nonneg (Real.sqrt (a * (1 - b)) - Real.sqrt ((1 - a) * b)),
      hcross, hsq1, hsq2, hsq3, hsq4]
  have hDS : D * S = a + b - 1 := by
    dsimp [D, S]
    have hsq3 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha0 hb0)
    have hsq4 : Real.sqrt ((1 - a) * (1 - b)) ^ 2 = (1 - a) * (1 - b) :=
      Real.sq_sqrt (mul_nonneg h1a h1b)
    nlinarith [hsq3, hsq4]
  have hD_ge : (a + b - 1) ^ 2 ≤ D ^ 2 := by
    have : (a + b - 1) ^ 2 = D ^ 2 * S ^ 2 := by rw [← hDS]; ring
    nlinarith [sq_nonneg D]
  have hF_sq : F ^ 2 ≤ (1 - (a + b - 1) ^ 2 / 2) ^ 2 := by
    nlinarith [sq_nonneg ((a + b - 1) ^ 2 / 2)]
  have hF0 : 0 ≤ F := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR0 : 0 ≤ 1 - (a + b - 1) ^ 2 / 2 := by nlinarith
  nlinarith

/-- Inner-product upper bound from single-bit distinguishability via randomized classical readout. -/
private lemma inner_re_le_of_bit_probs {S : Type*} [Fintype S]
    (ψ φ : QState S) (q : S → ℝ) (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∀ s, q s ≤ 1)
    (b : Bool) :
    let p1 : ℝ := ∑ s : S, ‖ψ s‖ ^ 2 * (if b then q s else 1 - q s)
    let p2 : ℝ := ∑ s : S, ‖φ s‖ ^ 2 * (if b then 1 - q s else q s)
    Normalized ψ → Normalized φ →
    (Inner ψ φ).re ≤ 1 - (p1 + p2 - 1) ^ 2 / 2 := by
  intro p1 p2 hψ hφ
  have h1p1 : 1 - p1 = ∑ s : S, ‖ψ s‖ ^ 2 * (if b then 1 - q s else q s) := by
    have hadd : p1 + ∑ s : S, ‖ψ s‖ ^ 2 * (if b then 1 - q s else q s) = 1 := by
      dsimp [p1]
      rw [← Finset.sum_add_distrib]
      calc ∑ s : S, (‖ψ s‖ ^ 2 * (if b then q s else 1 - q s) +
              ‖ψ s‖ ^ 2 * (if b then 1 - q s else q s))
          = ∑ s : S, ‖ψ s‖ ^ 2 :=
            Finset.sum_congr rfl fun s _ => by cases b <;> simp <;> ring
        _ = 1 := hψ
    linarith
  have h1p2 : 1 - p2 = ∑ s : S, ‖φ s‖ ^ 2 * (if b then q s else 1 - q s) := by
    have hadd : p2 + ∑ s : S, ‖φ s‖ ^ 2 * (if b then q s else 1 - q s) = 1 := by
      dsimp [p2]
      rw [← Finset.sum_add_distrib]
      calc ∑ s : S, (‖φ s‖ ^ 2 * (if b then 1 - q s else q s) +
              ‖φ s‖ ^ 2 * (if b then q s else 1 - q s))
          = ∑ s : S, ‖φ s‖ ^ 2 :=
            Finset.sum_congr rfl fun s _ => by cases b <;> simp <;> ring
        _ = 1 := hφ
    linarith
  have hp1_0 : 0 ≤ p1 := Finset.sum_nonneg fun s _ =>
    mul_nonneg (sq_nonneg _) (by cases b <;> simp [hq0 s, sub_nonneg.mpr (hq1 s)])
  have hp1_1 : p1 ≤ 1 := by
    have : 0 ≤ 1 - p1 := by
      rw [h1p1]
      exact Finset.sum_nonneg fun s _ =>
        mul_nonneg (sq_nonneg _) (by cases b <;> simp [hq0 s, sub_nonneg.mpr (hq1 s)])
    linarith
  have hp2_0 : 0 ≤ p2 := Finset.sum_nonneg fun s _ =>
    mul_nonneg (sq_nonneg _) (by cases b <;> simp [hq0 s, sub_nonneg.mpr (hq1 s)])
  have hp2_1 : p2 ≤ 1 := by
    have : 0 ≤ 1 - p2 := by
      rw [h1p2]
      exact Finset.sum_nonneg fun s _ =>
        mul_nonneg (sq_nonneg _) (by cases b <;> simp [hq0 s, sub_nonneg.mpr (hq1 s)])
    linarith
  -- Cauchy-Schwarz on the two weighted sums `q s` and `1 - q s`.
  have hcs (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) :
      ∑ s : S, ‖ψ s‖ * ‖φ s‖ * w s ≤
        Real.sqrt (∑ s : S, ‖ψ s‖ ^ 2 * w s) * Real.sqrt (∑ s : S, ‖φ s‖ ^ 2 * w s) := by
    have hterm (s : S) :
        ‖ψ s‖ * ‖φ s‖ * w s = (‖ψ s‖ * Real.sqrt (w s)) * (‖φ s‖ * Real.sqrt (w s)) := by
      rw [show (‖ψ s‖ * Real.sqrt (w s)) * (‖φ s‖ * Real.sqrt (w s)) =
        ‖ψ s‖ * ‖φ s‖ * (Real.sqrt (w s) * Real.sqrt (w s)) by ring,
        Real.mul_self_sqrt (hw s)]
    simp_rw [hterm]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : S => ‖ψ s‖ * Real.sqrt (w s)) (fun s : S => ‖φ s‖ * Real.sqrt (w s))
    have hsq1 : ∑ s : S, (‖ψ s‖ * Real.sqrt (w s)) ^ 2 = ∑ s : S, ‖ψ s‖ ^ 2 * w s := by
      refine Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (hw s)]
    have hsq2 : ∑ s : S, (‖φ s‖ * Real.sqrt (w s)) ^ 2 = ∑ s : S, ‖φ s‖ ^ 2 * w s := by
      refine Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (hw s)]
    rw [hsq1, hsq2] at hsq
    have hprod_nonneg : 0 ≤ Real.sqrt (∑ s : S, ‖ψ s‖ ^ 2 * w s) *
        Real.sqrt (∑ s : S, ‖φ s‖ ^ 2 * w s) := by positivity
    have hlhs_nonneg : 0 ≤ ∑ s : S, (‖ψ s‖ * Real.sqrt (w s)) * (‖φ s‖ * Real.sqrt (w s)) :=
      Finset.sum_nonneg fun s _ => by positivity
    have hprod_sq :
        (Real.sqrt (∑ s : S, ‖ψ s‖ ^ 2 * w s) * Real.sqrt (∑ s : S, ‖φ s‖ ^ 2 * w s)) ^ 2 =
        (∑ s : S, ‖ψ s‖ ^ 2 * w s) * (∑ s : S, ‖φ s‖ ^ 2 * w s) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (hw s)),
        Real.sq_sqrt (Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (hw s))]
    nlinarith
  have hre_le : (Inner ψ φ).re ≤
      Real.sqrt (p1 * (1 - p2)) + Real.sqrt ((1 - p1) * p2) := by
    calc (Inner ψ φ).re
        ≤ ‖Inner ψ φ‖ := Complex.re_le_norm _
      _ ≤ ∑ s : S, ‖ψ s‖ * ‖φ s‖ := by
          rw [inner_apply]
          calc ‖∑ s : S, (starRingEnd ℂ) (ψ s) * φ s‖
              ≤ ∑ s : S, ‖(starRingEnd ℂ) (ψ s) * φ s‖ := norm_sum_le _ _
            _ = ∑ s : S, ‖ψ s‖ * ‖φ s‖ := by
                refine Finset.sum_congr rfl fun s _ => by rw [norm_mul, Complex.norm_conj]
      _ = (∑ s : S, ‖ψ s‖ * ‖φ s‖ * q s) + (∑ s : S, ‖ψ s‖ * ‖φ s‖ * (1 - q s)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ Real.sqrt (∑ s : S, ‖ψ s‖ ^ 2 * q s) * Real.sqrt (∑ s : S, ‖φ s‖ ^ 2 * q s) +
          Real.sqrt (∑ s : S, ‖ψ s‖ ^ 2 * (1 - q s)) * Real.sqrt (∑ s : S, ‖φ s‖ ^ 2 * (1 - q s)) :=
          add_le_add (hcs q hq0) (hcs (fun s => 1 - q s) (fun s => by linarith [hq1 s]))
      _ = Real.sqrt (p1 * (1 - p2)) + Real.sqrt ((1 - p1) * p2) := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at p1 p2 h1p1 h1p2
            have hA : ∑ s : S, ‖ψ s‖ ^ 2 * q s = 1 - p1 := h1p1.symm
            have hB : ∑ s : S, ‖φ s‖ ^ 2 * q s = p2 := rfl
            have hC : ∑ s : S, ‖ψ s‖ ^ 2 * (1 - q s) = p1 := rfl
            have hD : ∑ s : S, ‖φ s‖ ^ 2 * (1 - q s) = 1 - p2 := h1p2.symm
            rw [hA, hB, hC, hD, ← Real.sqrt_mul (by linarith), ← Real.sqrt_mul hp1_0, add_comm]
          · simp only [↓reduceIte] at p1 p2 h1p1 h1p2
            have hA : ∑ s : S, ‖ψ s‖ ^ 2 * q s = p1 := rfl
            have hB : ∑ s : S, ‖φ s‖ ^ 2 * q s = 1 - p2 := h1p2.symm
            have hC : ∑ s : S, ‖ψ s‖ ^ 2 * (1 - q s) = 1 - p1 := h1p1.symm
            have hD : ∑ s : S, ‖φ s‖ ^ 2 * (1 - q s) = p2 := rfl
            rw [hA, hB, hC, hD, ← Real.sqrt_mul hp1_0, ← Real.sqrt_mul (by linarith)]
  exact hre_le.trans (fidelity_binary_le hp1_0 hp1_1 hp2_0 hp2_1)

/-- **Lemma 6.1 (Unconditional weak phase-kickback quantum query lower bound, discharging
van Apeldoorn et al. [20] Lemma 51)**:
Any `T`-query quantum algorithm accessing the weak phase-kickback oracle `O_u |x⟩ = exp(2iη u_x) |x⟩`
(and its inverse or controlled versions) that recovers at least `3/4` of the `d` bits of every
`u ∈ {0, 1}^d` with probability at least `1 - δ` (`0 ≤ δ < 1/3`) satisfies
`T ≥ ((1 - 3δ)² / 16) * (d / |sin η|) ≥ ((1 - 3δ)² / 16) * (d / η) = Ω(d / η)`. -/
theorem lemma6_1_weak_phase_kickback_lb {S : Type*} [Fintype S] [DecidableEq S]
    {d T : ℕ} (hd : 0 < d) {η δ : ℝ} (hη : 0 < η) (hδ : 3 * δ < 1)
    (alg : WeakPhaseAlg S d T)
    (hrec : ∀ u : Fin d → Bool, 1 - δ ≤ alg.recoverProb η u) :
    ((1 - 3 * δ) ^ 2 / 16) * (d : ℝ) ≤ (T : ℝ) * |Real.sin η| ∧
    ((1 - 3 * δ) ^ 2 / 16) * ((d : ℝ) / η) ≤ (T : ℝ) := by
  let W : (k : ℕ) → k ≤ T → ℂ := fun k hk =>
    ∑ u : Fin d → Bool, ∑ j : Fin d,
      Inner (alg.stateAt η u k hk) (alg.stateAt η (flipBit u j) k hk)
  -- Step 1: W(0) = d * 2^d
  have hW0 : W 0 (Nat.zero_le T) = ((d : ℝ) * (2 : ℝ) ^ d : ℂ) := by
    dsimp [W, WeakPhaseAlg.stateAt]
    have h1 : Inner alg.initState alg.initState = 1 := inner_self_eq_one alg.initState_norm
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    ring
  -- Step 2: Telescoping bound ‖W(T) - W(0)‖ ≤ 2 * |sin η| * T * 2^d
  have hW_step (k : ℕ) (hk : k ≤ T) :
      ‖W k hk - W 0 (Nat.zero_le T)‖ ≤ 2 * |Real.sin η| * (k : ℝ) * (2 : ℝ) ^ d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      have hpre (u : Fin d → Bool) :
          Normalized (ApplyGate (alg.preU ⟨k, hk⟩) (alg.stateAt η u k hk')) :=
        applyGate_normalized_unitary (alg.preU_unitary ⟨k, hk⟩) (stateAt_normalized alg η u k hk')
      have hstep_eq :
          W (k + 1) hk - W k hk' =
            (∑ u : Fin d → Bool, ∑ j : Fin d,
              Inner (ApplyGate (weakPhaseOracle (alg.step ⟨k, hk⟩) η u)
                  (ApplyGate (alg.preU ⟨k, hk⟩) (alg.stateAt η u k hk')))
                (ApplyGate (weakPhaseOracle (alg.step ⟨k, hk⟩) η (flipBit u j))
                  (ApplyGate (alg.preU ⟨k, hk⟩) (alg.stateAt η (flipBit u j) k hk')))) -
            (∑ u : Fin d → Bool, ∑ j : Fin d,
              Inner (ApplyGate (alg.preU ⟨k, hk⟩) (alg.stateAt η u k hk'))
                (ApplyGate (alg.preU ⟨k, hk⟩) (alg.stateAt η (flipBit u j) k hk'))) := by
        dsimp [W, WeakPhaseAlg.stateAt]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
          exact applyGate_inner_unitary (alg.postU_unitary ⟨k, hk⟩) _ _
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
          exact (applyGate_inner_unitary (alg.preU_unitary ⟨k, hk⟩) _ _).symm
      have hsingle : ‖W (k + 1) hk - W k hk'‖ ≤ 2 * |Real.sin η| * (2 : ℝ) ^ d := by
        rw [hstep_eq]
        exact weakPhaseOracle_progress_step (alg.step ⟨k, hk⟩) η _ hpre
      have htri : ‖W (k + 1) hk - W 0 (Nat.zero_le T)‖ ≤
          ‖W (k + 1) hk - W k hk'‖ + ‖W k hk' - W 0 (Nat.zero_le T)‖ := by
        have : W (k + 1) hk - W 0 (Nat.zero_le T) =
            (W (k + 1) hk - W k hk') + (W k hk' - W 0 (Nat.zero_le T)) := by ring
        rw [this]
        exact norm_add_le _ _
      have ih' := ih hk'
      push_cast
      linarith
  -- Step 3: Final unitary preserves W, so W(0).re - W_final.re ≤ 2 * |sin η| * T * 2^d
  let Wfin : ℂ :=
    ∑ u : Fin d → Bool, ∑ j : Fin d,
      Inner (alg.finalState η u) (alg.finalState η (flipBit u j))
  have hWfin_eq : Wfin = W T le_rfl := by
    dsimp [Wfin, W, WeakPhaseAlg.finalState]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
    exact applyGate_inner_unitary alg.finalU_unitary _ _
  have hprogress : (d : ℝ) * (2 : ℝ) ^ d - Wfin.re ≤ 2 * |Real.sin η| * (T : ℝ) * (2 : ℝ) ^ d := by
    have hW0_re : (W 0 (Nat.zero_le T)).re = (d : ℝ) * (2 : ℝ) ^ d := by
      rw [hW0]
      norm_cast
    have hre_diff : (d : ℝ) * (2 : ℝ) ^ d - Wfin.re = (W 0 (Nat.zero_le T) - W T le_rfl).re := by
      rw [← hWfin_eq, Complex.sub_re, hW0_re]
    rw [hre_diff]
    calc (W 0 (Nat.zero_le T) - W T le_rfl).re
        ≤ ‖W 0 (Nat.zero_le T) - W T le_rfl‖ := Complex.re_le_norm _
      _ = ‖W T le_rfl - W 0 (Nat.zero_le T)‖ := norm_sub_rev _ _
      _ ≤ 2 * |Real.sin η| * (T : ℝ) * (2 : ℝ) ^ d := hW_step T le_rfl
  -- Step 4: Upper bound Wfin.re via marginal bit-recovery probabilities p(u, j)
  let qBit (j : Fin d) (s : S) : ℝ := ∑ h : Fin d → Bool, if h j = true then alg.readout s h else 0
  have hqBit0 (j : Fin d) (s : S) : 0 ≤ qBit j s :=
    Finset.sum_nonneg fun h _ => by split_ifs <;> [exact alg.readout_nonneg s h; exact le_rfl]
  have hqBit1 (j : Fin d) (s : S) : qBit j s ≤ 1 := by
    dsimp [qBit]
    calc ∑ h : Fin d → Bool, (if h j = true then alg.readout s h else 0)
        ≤ ∑ h : Fin d → Bool, alg.readout s h :=
          Finset.sum_le_sum fun h _ => by split_ifs <;> [exact le_rfl; exact alg.readout_nonneg s h]
      _ = 1 := alg.readout_sum_one s
  have hqBit_compl (j : Fin d) (s : S) :
      1 - qBit j s = ∑ h : Fin d → Bool, if h j = false then alg.readout s h else 0 := by
    have hadd : qBit j s + ∑ h : Fin d → Bool, (if h j = false then alg.readout s h else 0) = 1 := by
      dsimp [qBit]
      rw [← Finset.sum_add_distrib, ← alg.readout_sum_one s]
      refine Finset.sum_congr rfl fun h _ => by cases h j <;> simp
    linarith
  let pBit (u : Fin d → Bool) (j : Fin d) : ℝ :=
    ∑ s : S, ‖alg.finalState η u s‖ ^ 2 * (if u j then qBit j s else 1 - qBit j s)
  have hfin_norm (u : Fin d → Bool) : Normalized (alg.finalState η u) :=
    applyGate_normalized_unitary alg.finalU_unitary (stateAt_normalized alg η u T le_rfl)
  have hWfin_ub :
      Wfin.re ≤ (d : ℝ) * (2 : ℝ) ^ d -
        (1 / 2) * ∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1) ^ 2 := by
    have hterm (u : Fin d → Bool) (j : Fin d) :
        (Inner (alg.finalState η u) (alg.finalState η (flipBit u j))).re ≤
          1 - (pBit u j + pBit (flipBit u j) j - 1) ^ 2 / 2 := by
      have h := inner_re_le_of_bit_probs (alg.finalState η u) (alg.finalState η (flipBit u j))
        (qBit j) (hqBit0 j) (hqBit1 j) (u j) (hfin_norm u) (hfin_norm (flipBit u j))
      have hp2 :
          (∑ s : S, ‖alg.finalState η (flipBit u j) s‖ ^ 2 *
            (if u j = true then 1 - qBit j s else qBit j s)) = pBit (flipBit u j) j := by
        dsimp [pBit]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [flipBit_ne]; cases u j <;> simp
      rw [hp2] at h
      exact h
    have hre : Wfin.re = ∑ u : Fin d → Bool, ∑ j : Fin d,
        (Inner (alg.finalState η u) (alg.finalState η (flipBit u j))).re := by
      dsimp [Wfin]
      simp only [Complex.re_sum]
    rw [hre]
    calc ∑ u : Fin d → Bool, ∑ j : Fin d,
            (Inner (alg.finalState η u) (alg.finalState η (flipBit u j))).re
        ≤ ∑ u : Fin d → Bool, ∑ j : Fin d, (1 - (pBit u j + pBit (flipBit u j) j - 1) ^ 2 / 2) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ => hterm u j
      _ = (d : ℝ) * (2 : ℝ) ^ d -
            (1 / 2) * ∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1) ^ 2 := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat]
          ring
  -- Step 5: Lower bound ∑_j pBit u j ≥ (1 - δ) * (3/4) d for every u
  have hpBit_sum (u : Fin d → Bool) :
      (1 - δ) * ((3 : ℝ) / 4 * (d : ℝ)) ≤ ∑ j : Fin d, pBit u j := by
    have hexact : ∑ j : Fin d, pBit u j =
        ∑ s : S, ‖alg.finalState η u s‖ ^ 2 *
          ∑ h : Fin d → Bool,
            ((Finset.univ.filter fun j : Fin d => h j = u j).card : ℝ) * alg.readout s h := by
      dsimp [pBit]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hterm (j : Fin d) :
          (if u j = true then qBit j s else 1 - qBit j s) =
            ∑ h : Fin d → Bool, if h j = u j then alg.readout s h else 0 := by
        cases huj : u j
        · simp only [Bool.false_eq_true, ↓reduceIte, hqBit_compl j s]
        · simp only [↓reduceIte, qBit]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hexact]
    have hrec_u := hrec u
    dsimp [WeakPhaseAlg.recoverProb] at hrec_u
    calc (1 - δ) * ((3 : ℝ) / 4 * (d : ℝ))
        ≤ alg.recoverProb η u * ((3 : ℝ) / 4 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hrec_u (by positivity)
      _ = ∑ s : S, ‖alg.finalState η u s‖ ^ 2 *
            ∑ h : Fin d → Bool,
              (if (3 : ℝ) / 4 * (d : ℝ) ≤ ((Finset.univ.filter fun j : Fin d => h j = u j).card : ℝ)
               then (3 : ℝ) / 4 * (d : ℝ) * alg.readout s h else 0) := by
          dsimp [WeakPhaseAlg.recoverProb]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      _ ≤ ∑ s : S, ‖alg.finalState η u s‖ ^ 2 *
            ∑ h : Fin d → Bool,
              ((Finset.univ.filter fun j : Fin d => h j = u j).card : ℝ) * alg.readout s h := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Finset.sum_le_sum fun h _ => ?_
          split_ifs with hgood
          · exact mul_le_mul_of_nonneg_right hgood (alg.readout_nonneg s h)
          · exact mul_nonneg (Nat.cast_nonneg _) (alg.readout_nonneg s h)
  -- Step 6: Average margin lower bound and Cauchy-Schwarz over `(u, j)`
  have hmargin :
      ((1 - 3 * δ) / 2) * ((d : ℝ) * (2 : ℝ) ^ d) ≤
        ∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1) := by
    have hbij (j : Fin d) :
        ∑ u : Fin d → Bool, pBit (flipBit u j) j = ∑ u : Fin d → Bool, pBit u j :=
      Fintype.sum_equiv (Equiv.ofBijective (fun u => flipBit u j) (flipBit_involutive j).bijective)
        _ _ (fun _ => rfl)
    have hsum_eq :
        ∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1) =
          2 * (∑ u : Fin d → Bool, ∑ j : Fin d, pBit u j) - (d : ℝ) * (2 : ℝ) ^ d := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hswap :
          ∑ u : Fin d → Bool, ∑ j : Fin d, pBit (flipBit u j) j =
            ∑ u : Fin d → Bool, ∑ j : Fin d, pBit u j := by
        rw [Finset.sum_comm]
        simp_rw [hbij]
        rw [Finset.sum_comm]
      rw [hswap]; ring
    rw [hsum_eq]
    have htot : (2 : ℝ) ^ d * ((1 - δ) * ((3 : ℝ) / 4 * (d : ℝ))) ≤
        ∑ u : Fin d → Bool, ∑ j : Fin d, pBit u j := by
      calc (2 : ℝ) ^ d * ((1 - δ) * ((3 : ℝ) / 4 * (d : ℝ)))
          = ∑ _u : Fin d → Bool, ((1 - δ) * ((3 : ℝ) / 4 * (d : ℝ))) := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
        _ ≤ ∑ u : Fin d → Bool, ∑ j : Fin d, pBit u j :=
            Finset.sum_le_sum fun u _ => hpBit_sum u
    linarith
  -- Cauchy-Schwarz: (∑_{u, j} f)^2 ≤ (d * 2^d) * ∑_{u, j} f^2
  have hcs_prod :
      (∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1)) ^ 2 ≤
        ((d : ℝ) * (2 : ℝ) ^ d) *
          ∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ((Fin d → Bool) × Fin d)))
      (f := fun p : (Fin d → Bool) × Fin d => pBit p.1 p.2 + pBit (flipBit p.1 p.2) p.2 - 1)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Fintype.sum_prod_type] at h
    simpa [mul_comm] using h
  have hsq_ub :
      ∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1) ^ 2 ≤
        4 * |Real.sin η| * (T : ℝ) * (2 : ℝ) ^ d := by
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hmargin_nonneg : 0 ≤ ((1 - 3 * δ) / 2) * ((d : ℝ) * (2 : ℝ) ^ d) := by
    have : 0 ≤ 1 - 3 * δ := by linarith
    positivity
  have hsq_lb :
      (((1 - 3 * δ) / 2) * ((d : ℝ) * (2 : ℝ) ^ d)) ^ 2 ≤
        ((d : ℝ) * (2 : ℝ) ^ d) * (4 * |Real.sin η| * (T : ℝ) * (2 : ℝ) ^ d) := by
    have h1 : (((1 - 3 * δ) / 2) * ((d : ℝ) * (2 : ℝ) ^ d)) ^ 2 ≤
        (∑ u : Fin d → Bool, ∑ j : Fin d, (pBit u j + pBit (flipBit u j) j - 1)) ^ 2 :=
      pow_le_pow_left₀ hmargin_nonneg hmargin 2
    exact h1.trans (hcs_prod.trans (mul_le_mul_of_nonneg_left hsq_ub (by positivity)))
  have hfactor_pos : (0 : ℝ) < (d : ℝ) * ((2 : ℝ) ^ d) ^ 2 := by positivity
  have hsin_bound : ((1 - 3 * δ) ^ 2 / 16) * (d : ℝ) ≤ (T : ℝ) * |Real.sin η| := by
    have hcancel :
        ((d : ℝ) * ((2 : ℝ) ^ d) ^ 2) * (((1 - 3 * δ) ^ 2 / 16) * (d : ℝ)) ≤
          ((d : ℝ) * ((2 : ℝ) ^ d) ^ 2) * ((T : ℝ) * |Real.sin η|) := by
      nlinarith [hsq_lb]
    exact le_of_mul_le_mul_left hcancel hfactor_pos
  refine ⟨hsin_bound, ?_⟩
  have hsin_le_η : |Real.sin η| ≤ η := by
    simpa [abs_of_pos hη] using Real.abs_sin_le_abs (x := η)
  have hη_bound : ((1 - 3 * δ) ^ 2 / 16) * (d : ℝ) ≤ (T : ℝ) * η :=
    hsin_bound.trans (mul_le_mul_of_nonneg_left hsin_le_η (Nat.cast_nonneg T))
  rw [mul_div_assoc', div_le_iff₀ hη]
  linarith

/-! ### Bidirectional Quantum PAC Learner Model & Unconditional Theorem 6.3 / Theorem 1.2 -/

/-- Lift an operator `U` on register `I` to `U ⊗ I_A` on `I × A`. -/
def liftToWork {I A : Type*} [DecidableEq A] (U : Matrix I I ℂ) : Matrix (I × A) (I × A) ℂ :=
  Matrix.of fun s t => if s.2 = t.2 then U s.1 t.1 else 0

/-- A `T`-query bidirectional quantum PAC learner on domain `X` with arbitrary finite workspace
`A`, making `T` calls to either `Q_c ⊗ I_A` or `Q_c† ⊗ I_A` (where `Q_c` acts on `X × Bool × Bool`,
preparing `|ψ_c⟩ ⊗ |+⟩` from a fixed concept-independent input state `|IN⟩`), interleaved with
arbitrary concept-independent unitaries and ending in computational-basis measurement + randomized
classical hypothesis output. -/
structure BidirPACQueryAlg (X A : Type*) [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (T : ℕ) where
  initState : QState (X × Bool × Bool × A)
  initState_norm : Normalized initState
  isInv : Fin T → Bool
  preU : Fin T → Matrix (X × Bool × Bool × A) (X × Bool × Bool × A) ℂ
  preU_unitary : ∀ t, preU t ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ
  finalU : Matrix (X × Bool × Bool × A) (X × Bool × Bool × A) ℂ
  finalU_unitary : finalU ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ
  readout : (X × Bool × Bool × A) → (X → Bool) → ℝ
  readout_nonneg : ∀ s h, 0 ≤ readout s h
  readout_sum_one : ∀ s, ∑ h : X → Bool, readout s h = 1

/-- Re-associate `(X × Bool × Bool) × A` with `X × Bool × Bool × A`. -/
def liftOracleToWork {X A : Type*} [DecidableEq A]
    (Q : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ) :
    Matrix (X × Bool × Bool × A) (X × Bool × Bool × A) ℂ :=
  Matrix.of fun s t =>
    if s.2.2.2 = t.2.2.2 then Q (s.1, s.2.1, s.2.2.1) (t.1, t.2.1, t.2.2.1) else 0

/-- State of `BidirPACQueryAlg` after `k` bidirectional calls to `Q` / `Q†`. -/
def BidirPACQueryAlg.stateAt {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {T : ℕ} (alg : BidirPACQueryAlg X A T)
    (Q : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ) :
    (k : ℕ) → k ≤ T → QState (X × Bool × Bool × A)
  | 0, _ => alg.initState
  | k + 1, hk =>
    let idx : Fin T := ⟨k, hk⟩
    let op := if alg.isInv idx then Qᴴ else Q
    ApplyGate (liftOracleToWork op)
      (ApplyGate (alg.preU idx) (alg.stateAt Q k (Nat.le_of_succ_le hk)))

/-- Final quantum state of `BidirPACQueryAlg` after `T` calls to `Q` / `Q†`. -/
def BidirPACQueryAlg.finalState {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {T : ℕ} (alg : BidirPACQueryAlg X A T)
    (Q : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ) : QState (X × Bool × Bool × A) :=
  ApplyGate alg.finalU (alg.stateAt Q T le_rfl)

/-- Probability that `BidirPACQueryAlg` outputs an `ε`-approximately correct hypothesis `h` for
concept `c` under distribution `D` when given bidirectional access to `Q`. -/
def BidirPACQueryAlg.pacSuccessProb {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] {T : ℕ} (alg : BidirPACQueryAlg X A T)
    (Q : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ)
    (D : X → ℝ) (c : X → Bool) (ε : ℝ) : ℝ :=
  ∑ s : X × Bool × Bool × A, ‖alg.finalState Q s‖ ^ 2 *
    ∑ h : X → Bool, if disagreeDist D h c ≤ ε then alg.readout s h else 0

/-- Target quantum-example-plus-`|+⟩` state on `X × Bool × Bool`:
`(quantumExample D c) ⊗ |+⟩`. -/
def quantumExampleWithPlus {X : Type*} (D : X → ℝ) (c : X → Bool) : QState (X × Bool × Bool) :=
  fun s => ((Real.sqrt 2)⁻¹ : ℂ) * quantumExample D c (s.1, s.2.1)

/-- Partial inverse of an embedding `emb : Option (Fin d) ↪ X`. -/
private def invEmb {X : Type*} {d : ℕ} (emb : Option (Fin d) ↪ X) (x : X) :
    Option (Option (Fin d)) := by
  classical
  exact if h : ∃ z, emb z = x then some (Classical.choose h) else none

private lemma invEmb_apply {X : Type*} {d : ℕ} (emb : Option (Fin d) ↪ X) (z : Option (Fin d)) :
    invEmb emb (emb z) = some z := by
  classical
  unfold invEmb
  have hex : ∃ w, emb w = emb z := ⟨z, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact emb.injective (Classical.choose_spec hex)

private lemma invEmb_eq_some_iff {X : Type*} {d : ℕ} (emb : Option (Fin d) ↪ X)
    {x : X} {z : Option (Fin d)} :
    invEmb emb x = some z ↔ emb z = x := by
  classical
  constructor
  · intro h
    unfold invEmb at h
    by_cases hex : ∃ w, emb w = x
    · rw [dite_eq_left hex] at h
      have hz : Classical.choose hex = z := Option.some.inj h
      rw [← hz]
      exact Classical.choose_spec hex
    · rw [dite_eq_right hex] at h
      cases h
  · rintro rfl
    exact invEmb_apply emb z

/-- Pushforward distribution of `D₀` on `Option (Fin d)` along `emb : Option (Fin d) ↪ X`. -/
private def pushforwardDist {X : Type*} {d : ℕ} (emb : Option (Fin d) ↪ X)
    (D₀ : Option (Fin d) → ℝ) (x : X) : ℝ :=
  match invEmb emb x with
  | none => 0
  | some z => D₀ z

private lemma pushforwardDist_valid {X : Type*} [Fintype X] {d : ℕ}
    (emb : Option (Fin d) ↪ X) {D₀ : Option (Fin d) → ℝ}
    (h0 : ∀ z, 0 ≤ D₀ z) (h1 : ∑ z, D₀ z = 1) :
    (∀ x, 0 ≤ pushforwardDist emb D₀ x) ∧ ∑ x : X, pushforwardDist emb D₀ x = 1 := by
  constructor
  · intro x
    unfold pushforwardDist
    cases invEmb emb x with
    | none => exact le_rfl
    | some z => exact h0 z
  · calc ∑ x : X, pushforwardDist emb D₀ x
        = ∑ x ∈ Finset.univ.map emb, pushforwardDist emb D₀ x := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          unfold pushforwardDist
          cases hinv : invEmb emb x with
          | none => rfl
          | some z =>
            exfalso
            have hxz : emb z = x := (invEmb_eq_some_iff emb).mp hinv
            exact hx (Finset.mem_map.mpr ⟨z, Finset.mem_univ z, hxz⟩)
      _ = ∑ z : Option (Fin d), pushforwardDist emb D₀ (emb z) := by
          rw [Finset.sum_map]
      _ = ∑ z : Option (Fin d), D₀ z := by
          refine Finset.sum_congr rfl fun z _ => by simp [pushforwardDist, invEmb_apply]
      _ = 1 := h1

/-- Block-diagonal embedding of a matrix on `Option (Fin d) × Bool × Bool` into `X × Bool × Bool`,
acting as identity outside `emb.range`. -/
private def embedBlock {X : Type*} [DecidableEq X] {d : ℕ} (emb : Option (Fin d) ↪ X)
    (M : Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ) :
    Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ :=
  Matrix.of fun s t =>
    match invEmb emb s.1, invEmb emb t.1 with
    | some a, some b => M (a, s.2.1, s.2.2) (b, t.2.1, t.2.2)
    | none, none => if s = t then 1 else 0
    | _, _ => 0

private lemma embedBlock_mul {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (emb : Option (Fin d) ↪ X)
    (M N : Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ) :
    embedBlock emb (M * N) = embedBlock emb M * embedBlock emb N := by
  ext ⟨x, b1, b2⟩ ⟨y, c1, c2⟩
  simp only [embedBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  cases hx : invEmb emb x <;> cases hy : invEmb emb y
  · -- both none
    rw [Finset.sum_eq_single x]
    · simp only [hx, Prod.mk.injEq, true_and]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.sum_eq_single b1]
        · rw [Finset.sum_eq_single b2]
          · by_cases hbc : b1 = c1 ∧ b2 = c2 <;> simp [hbc]
          · intro d2 _ hd2; simp [Ne.symm hd2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d1 _ hd1; simp [Ne.symm hd1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hxy]
    · intro a _ ha
      cases invEmb emb a with
      | none => simp [Ne.symm ha]
      | some _ => simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- none, some
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    cases invEmb emb a <;> simp
  · -- some, none
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    cases invEmb emb a <;> simp
  · -- some za, some zb
    rename_i za zb
    have hsum_x :
        (∑ a : X, ∑ d1 : Bool, ∑ d2 : Bool,
          (match invEmb emb a with
           | some b => M (za, b1, b2) (b, d1, d2)
           | none => 0) *
          (match invEmb emb a with
           | some b => N (b, d1, d2) (zb, c1, c2)
           | none => 0)) =
        ∑ z : Option (Fin d), ∑ d1 : Bool, ∑ d2 : Bool,
          M (za, b1, b2) (z, d1, d2) * N (z, d1, d2) (zb, c1, c2) := by
      calc ∑ a : X, _
          = ∑ a ∈ Finset.univ.map emb, _ := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
            cases hinv : invEmb emb a with
            | none => simp
            | some z =>
              exfalso
              exact ha (Finset.mem_map.mpr ⟨z, Finset.mem_univ z, (invEmb_eq_some_iff emb).mp hinv⟩)
        _ = ∑ z : Option (Fin d), _ := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun z _ => by simp [invEmb_apply]
    refine hsum_x.symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d1 _ =>
      Finset.sum_congr rfl fun d2 _ => ?_
    cases invEmb emb a <;> rfl

private lemma embedBlock_one {X : Type*} [DecidableEq X] {d : ℕ} (emb : Option (Fin d) ↪ X) :
    embedBlock emb (1 : Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ) =
      1 := by
  ext ⟨x, b1, b2⟩ ⟨y, c1, c2⟩
  simp only [embedBlock, Matrix.of_apply, Matrix.one_apply]
  cases hx : invEmb emb x <;> cases hy : invEmb emb y
  · rfl
  · rename_i zb
    have hxy : x ≠ y := by
      rintro rfl; rw [hx] at hy; cases hy
    simp [hxy]
  · rename_i za
    have hxy : x ≠ y := by
      rintro rfl; rw [hx] at hy; cases hy
    simp [hxy]
  · rename_i za zb
    have heq : (za = zb) ↔ (x = y) := by
      have h1 := (invEmb_eq_some_iff emb).mp hx
      have h2 := (invEmb_eq_some_iff emb).mp hy
      constructor
      · rintro rfl; rw [← h1, ← h2]
      · rintro rfl; exact emb.injective (h1.trans h2.symm)
    simp [Prod.mk.injEq, heq]

private lemma embedBlock_conjTranspose {X : Type*} [DecidableEq X] {d : ℕ}
    (emb : Option (Fin d) ↪ X)
    (M : Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ) :
    (embedBlock emb M)ᴴ = embedBlock emb Mᴴ := by
  ext ⟨x, b1, b2⟩ ⟨y, c1, c2⟩
  simp only [embedBlock, Matrix.conjTranspose_apply, Matrix.of_apply]
  cases hx : invEmb emb x <;> cases hy : invEmb emb y
  · by_cases h : (x, b1, b2) = (y, c1, c2)
    · rw [h]; simp
    · have h' : (y, c1, c2) ≠ (x, b1, b2) := Ne.symm h
      simp [h, h']
  · simp
  · simp
  · simp

private lemma embedBlock_unitary {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (emb : Option (Fin d) ↪ X)
    {M : Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ) :
    embedBlock emb M ∈ Matrix.unitaryGroup (X × Bool × Bool) ℂ := by
  have hMM := Matrix.mem_unitaryGroup_iff.mp hM
  rw [Matrix.star_eq_conjTranspose] at hMM
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedBlock_conjTranspose,
    ← embedBlock_mul, hMM, embedBlock_one]

private lemma liftOracleToWork_mul {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (P Q : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ) :
    liftOracleToWork (A := A) (P * Q) = liftOracleToWork P * liftOracleToWork Q := by
  ext ⟨x, b1, b2, a⟩ ⟨y, c1, c2, a'⟩
  simp only [liftOracleToWork, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner (x' : X) (d1 d2 : Bool) :
      (∑ a'' : A, (if a = a'' then P (x, b1, b2) (x', d1, d2) else 0) *
          (if a'' = a' then Q (x', d1, d2) (y, c1, c2) else 0)) =
        if a = a' then P (x, b1, b2) (x', d1, d2) * Q (x', d1, d2) (y, c1, c2) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = a' <;> simp [h]
    · intro a'' _ ha''; simp [Ne.symm ha'']
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hinner]
  by_cases h : a = a' <;> simp [h]

private lemma liftOracleToWork_one {X A : Type*} [DecidableEq X] [DecidableEq A] :
    liftOracleToWork (X := X) (A := A) 1 = 1 := by
  ext ⟨x, b1, b2, a⟩ ⟨y, c1, c2, a'⟩
  simp only [liftOracleToWork, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a = a' <;> simp [h]

private lemma liftOracleToWork_conjTranspose {X A : Type*} [DecidableEq A]
    (P : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ) :
    (liftOracleToWork (A := A) P)ᴴ = liftOracleToWork Pᴴ := by
  ext ⟨x, b1, b2, a⟩ ⟨y, c1, c2, a'⟩
  simp only [liftOracleToWork, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : a = a'
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma liftOracleToWork_unitary {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] {P : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ}
    (hP : P ∈ Matrix.unitaryGroup (X × Bool × Bool) ℂ) :
    liftOracleToWork (A := A) P ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ := by
  have hPP := Matrix.mem_unitaryGroup_iff.mp hP
  rw [Matrix.star_eq_conjTranspose] at hPP
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, liftOracleToWork_conjTranspose,
    ← liftOracleToWork_mul, hPP, liftOracleToWork_one]

/-- Fixed (concept-independent) post-oracle portion of Lemma 6.2's circuit. -/
private def lemma6_2_fixedPost (d : ℕ) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  onAnc2 d hGate * ctrlNotX0Anc2 d * ctrlUnifToX0 d *
    onAnc1 d hGate * onAnc2 d sdgGate * onAnc2 d hGate

private lemma lemma6_2_fixedPost_unitary {d : ℕ} (hd : 0 < d) :
    lemma6_2_fixedPost d ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (Submonoid.mul_mem _
            (onAnc2_unitary d hGate_unitary)
            (ctrlNotX0Anc2_unitary d))
          (ctrlUnifToX0_unitary hd))
        (onAnc1_unitary d hGate_unitary))
      (onAnc2_unitary d sdgGate_unitary))
    (onAnc2_unitary d hGate_unitary)

/-- Concept-independent diagonal phase `P_η` / `P_{-η}` factor of `phaseKickbackStage`. -/
private def fixedPhaseDiag (d : ℕ) (η : ℝ) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  Matrix.diagonal fun s =>
    match s with
    | (none, _, _) => 1
    | (some _, _, false) => Complex.exp (Complex.I * (η : ℂ))
    | (some _, _, true) => Complex.exp (-Complex.I * (η : ℂ))

private lemma fixedPhaseDiag_unitary (d : ℕ) (η : ℝ) :
    fixedPhaseDiag d η ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ := by
  refine diagonal_mem_unitaryGroup _ fun ⟨x, b1, b2⟩ => ?_
  cases x with
  | none => simp
  | some _ =>
    cases b2
    · change ‖Complex.exp (Complex.I * (η : ℂ))‖ = 1
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I η
    · change ‖Complex.exp (-Complex.I * (η : ℂ))‖ = 1
      rw [show -Complex.I * (η : ℂ) = ((-η : ℝ) : ℂ) * Complex.I by simp [mul_comm]]
      exact Complex.norm_exp_ofReal_mul_I (-η)

/-- Exact decomposition of `phaseKickbackStage d η u` into a concept-independent phase gate
plus 1 call to `c-O_u` and 1 call to `c-O_u†`. -/
private def stepPlus (d : ℕ) : WeakPhaseStep (Option (Fin d) × Bool × Bool) d where
  coord := fun s => match s with
    | (some y, true, true) => some y
    | _ => none
  inv := false

private def stepMinus (d : ℕ) : WeakPhaseStep (Option (Fin d) × Bool × Bool) d where
  coord := fun s => match s with
    | (some y, true, false) => some y
    | _ => none
  inv := true

private lemma phaseKickbackStage_decomp (d : ℕ) (η : ℝ) (u : Fin d → Bool) :
    phaseKickbackStage d η u =
      fixedPhaseDiag d η * weakPhaseOracle (stepPlus d) η u * weakPhaseOracle (stepMinus d) η u := by
  unfold phaseKickbackStage fixedPhaseDiag weakPhaseOracle stepPlus stepMinus
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ⟨x, b1, b2⟩
  cases x with
  | none => simp
  | some y =>
    cases b1 <;> cases b2
    · simp
    · simp
    · cases hu : u y
      · simp [hu, signedBit]
      · simp only [hu, ↓reduceIte, mul_one, signedBit, mul_neg_one, Complex.ofReal_neg,
          ← Complex.exp_add]
        congr 1; push_cast; ring
    · cases hu : u y
      · simp [hu, signedBit]
      · simp only [hu, ↓reduceIte, mul_one, signedBit, mul_neg_one, Complex.ofReal_neg,
          ← Complex.exp_add]
        congr 1; push_cast; ring

private lemma weakPhaseOracle_conjTranspose {S : Type*} [DecidableEq S] {d : ℕ}
    (step : WeakPhaseStep S d) (η : ℝ) (u : Fin d → Bool) :
    (weakPhaseOracle step η u)ᴴ = weakPhaseOracle ⟨step.coord, !step.inv⟩ η u := by
  ext s t
  simp only [weakPhaseOracle, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    cases step.coord s with
    | none => simp
    | some y =>
      cases hu : u y
      · simp [hu]
      · cases hinv : step.inv
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, Bool.not_false, RCLike.star_def]
          rw [← Complex.exp_conj]
          simp [Complex.conj_ofReal, map_ofNat]
        · simp only [hu, ↓reduceIte, Bool.not_true, Bool.false_eq_true, RCLike.star_def]
          rw [← Complex.exp_conj]
          simp [Complex.conj_ofReal, map_ofNat]
  · simp [hst, Ne.symm hst]

/-- Lift a `WeakPhaseStep` on `Option (Fin d) × Bool × Bool` to `X × Bool × Bool × A` via `emb`. -/
private def liftStep {X A : Type*} {d : ℕ} (emb : Option (Fin d) ↪ X)
    (step : WeakPhaseStep (Option (Fin d) × Bool × Bool) d) :
    WeakPhaseStep (X × Bool × Bool × A) d where
  coord := fun s =>
    match invEmb emb s.1 with
    | none => none
    | some z => step.coord (z, s.2.1, s.2.2.1)
  inv := step.inv

private lemma liftOracleToWork_embedBlock_weakPhaseOracle {X A : Type*}
    [DecidableEq X] [DecidableEq A] {d : ℕ} (emb : Option (Fin d) ↪ X)
    (step : WeakPhaseStep (Option (Fin d) × Bool × Bool) d) (η : ℝ) (u : Fin d → Bool) :
    liftOracleToWork (A := A) (embedBlock emb (weakPhaseOracle step η u)) =
      weakPhaseOracle (liftStep emb step) η u := by
  ext ⟨x, b1, b2, a⟩ ⟨y, c1, c2, a'⟩
  simp only [liftOracleToWork, embedBlock, weakPhaseOracle, liftStep, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases ha : a = a'
  · subst ha
    simp only [↓reduceIte]
    cases hx : invEmb emb x <;> cases hy : invEmb emb y
    · by_cases h : (x, b1, b2) = (y, c1, c2)
      · rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp
      · have h' : (x, b1, b2, a) ≠ (y, c1, c2, a) := fun heq =>
          h (by rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩;
                rcases Prod.mk.inj h3 with ⟨rfl, _⟩; rfl)
        simp [h, h']
    · have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
      simp [hxy]
    · have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
      simp [hxy]
    · rename_i za zb
      have heq : (za = zb) ↔ (x = y) := by
        have h1 := (invEmb_eq_some_iff emb).mp hx
        have h2 := (invEmb_eq_some_iff emb).mp hy
        exact ⟨fun h => by rw [← h1, ← h2, h], fun h => emb.injective (by rw [h1, h2, h])⟩
      by_cases h : (za, b1, b2) = (zb, c1, c2)
      · rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hxy : x = y := heq.mp rfl
        subst hxy; simp
      · have h' : (x, b1, b2, a) ≠ (y, c1, c2, a) := fun heq' => by
          rcases Prod.mk.inj heq' with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, _⟩
          exact h (by simp [heq.mpr rfl])
        simp [h, h']
  · simp [ha]

/-- Any two normalized quantum states on a finite basis are connected by a unitary matrix
(complex Householder reflection with phase alignment). -/
private lemma exists_unitary_map_state {I : Type*} [Fintype I] [DecidableEq I]
    {ψ₁ ψ₂ : QState I} (h₁ : Normalized ψ₁) (h₂ : Normalized ψ₂) :
    ∃ U : Matrix I I ℂ, U ∈ Matrix.unitaryGroup I ℂ ∧ ApplyGate U ψ₁ = ψ₂ := by
  let z : ℂ := Inner ψ₁ ψ₂
  let α : ℂ := if z = 0 then 1 else -((starRingEnd ℂ) z / (‖z‖ : ℂ))
  have hα_norm : ‖α‖ = 1 := by
    dsimp [α]
    split_ifs with hz
    · simp
    · rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hz), div_self (norm_ne_zero_iff.mpr hz)]
  have hα_mul_conj : (starRingEnd ℂ) α * α = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; simp
  have hαz : α * z = -(‖z‖ : ℂ) := by
    dsimp [α]
    split_ifs with hz
    · simp [hz]
    · have hmul : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      calc -((starRingEnd ℂ) z / (‖z‖ : ℂ)) * z
          = -(((starRingEnd ℂ) z * z) / (‖z‖ : ℂ)) := by ring
        _ = -(((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ)) := by rw [hmul]
        _ = -(‖z‖ : ℂ) := by push_cast; field_simp [hnz]
  let v : QState I := ψ₁ - α • ψ₂
  have hInner_symm (a b : QState I) : Inner b a = (starRingEnd ℂ) (Inner a b) := by
    simp only [inner_apply, map_sum, map_mul, Complex.conj_conj]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h11 : Inner ψ₁ ψ₁ = 1 := inner_self_eq_one h₁
  have h22 : Inner ψ₂ ψ₂ = 1 := inner_self_eq_one h₂
  have hv1 : Inner v ψ₁ = ((1 + ‖z‖ : ℝ) : ℂ) := by
    have hlin : Inner v ψ₁ = Inner ψ₁ ψ₁ - (starRingEnd ℂ) α * Inner ψ₂ ψ₁ := by
      simp only [inner_apply, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
        sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, h11, hInner_symm ψ₁ ψ₂, ← map_mul, show α * Inner ψ₁ ψ₂ = α * z from rfl, hαz,
      map_neg, Complex.conj_ofReal]
    push_cast; ring
  have hvv : Inner v v = ((2 * (1 + ‖z‖) : ℝ) : ℂ) := by
    have hlin : Inner v v = Inner ψ₁ ψ₁ - α * Inner ψ₁ ψ₂ - (starRingEnd ℂ) α * Inner ψ₂ ψ₁ +
        ((starRingEnd ℂ) α * α) * Inner ψ₂ ψ₂ := by
      simp only [inner_apply, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]
      have hpt (i : I) :
          ((starRingEnd ℂ) (ψ₁ i) - (starRingEnd ℂ) α * (starRingEnd ℂ) (ψ₂ i)) *
              (ψ₁ i - α * ψ₂ i) =
            (starRingEnd ℂ) (ψ₁ i) * ψ₁ i - α * ((starRingEnd ℂ) (ψ₁ i) * ψ₂ i) -
            (starRingEnd ℂ) α * ((starRingEnd ℂ) (ψ₂ i) * ψ₁ i) +
            ((starRingEnd ℂ) α * α) * ((starRingEnd ℂ) (ψ₂ i) * ψ₂ i) := by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin, h11, h22, hα_mul_conj, one_mul, hInner_symm ψ₁ ψ₂, ← map_mul,
      show α * Inner ψ₁ ψ₂ = α * z from rfl, hαz, map_neg, Complex.conj_ofReal]
    push_cast; ring
  have hnorm_pos : 0 < 2 * (1 + ‖z‖) := by positivity
  let r : ℝ := Real.sqrt (2 * (1 + ‖z‖))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  let w : QState I := ((r⁻¹ : ℝ) : ℂ) • v
  have hw_norm : Normalized w := by
    change ∑ i : I, ‖w i‖ ^ 2 = 1
    have hsum_v : ∑ i : I, ‖v i‖ ^ 2 = 2 * (1 + ‖z‖) := by
      have hre := congrArg Complex.re hvv
      rw [Complex.ofReal_re] at hre
      have hinner_re : (Inner v v).re = ∑ i : I, ‖v i‖ ^ 2 := by
        simp only [inner_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      linarith
    have hpt (i : I) : ‖w i‖ ^ 2 = (r ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
      simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos), mul_pow, inv_pow]
    simp_rw [hpt, ← Finset.mul_sum, hsum_v]
    dsimp [r]
    rw [Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  let U : Matrix I I ℂ := (starRingEnd ℂ) α • reflectPerp (outerProduct w)
  have hR_u : reflectPerp (outerProduct w) ∈ Matrix.unitaryGroup I ℂ :=
    reflectPerp_unitary (isOrthogonalProjector_outerProduct hw_norm)
  have hU_u : U ∈ Matrix.unitaryGroup I ℂ := by
    have hRR := Matrix.mem_unitaryGroup_iff.mp hR_u
    rw [Matrix.star_eq_conjTranspose] at hRR
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp [U]
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_conj, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hα_mul_conj, one_smul, hRR]
  refine ⟨U, hU_u, ?_⟩
  have hR_apply : ApplyGate (reflectPerp (outerProduct w)) ψ₁ = α • ψ₂ := by
    unfold reflectPerp ApplyGate
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outerProduct_mulVec]
    have hInner_w1 : Inner w ψ₁ = ((r⁻¹ : ℝ) : ℂ) * ((1 + ‖z‖ : ℝ) : ℂ) := by
      have hlin : Inner w ψ₁ = ((r⁻¹ : ℝ) : ℂ) * Inner v ψ₁ := by
        simp only [inner_apply, w, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin, hv1]
    have hcoef : (2 : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ((1 + ‖z‖ : ℝ) : ℂ)) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
      have hr2 : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = (((2 * (1 + ‖z‖))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hnorm_pos.le]
      calc (2 : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ((1 + ‖z‖ : ℝ) : ℂ)) * ((r⁻¹ : ℝ) : ℂ)
          = (2 : ℂ) * ((1 + ‖z‖ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) := by ring
        _ = ((2 * (1 + ‖z‖) : ℝ) : ℂ) * (((2 * (1 + ‖z‖))⁻¹ : ℝ) : ℂ) := by rw [hr2]; push_cast; ring
        _ = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hInner_w1, w, v]
    linear_combination -(ψ₁ i - α * ψ₂ i) * hcoef
  unfold ApplyGate at hR_apply ⊢
  dsimp [U]
  rw [Matrix.smul_mulVec]
  change (starRingEnd ℂ) α • (reflectPerp (outerProduct w) *ᵥ ψ₁) = ψ₂
  rw [hR_apply, smul_smul, hα_mul_conj, one_smul]

/-- **Theorem 6.3 / Theorem 1.2 (Unconditional Bidirectional Quantum PAC Query Lower Bound,
closing `c006`)**:
Let `C` be any concept class on a finite domain `X` that shatters a subset of size `d + 1`
(`d ≥ 1`, witnessed by `emb : Option (Fin d) ↪ X`), let `ψ_in` be ANY fixed known
concept-independent normalized input state `|IN⟩` on `X × Bool × Bool` (Eq. (10)), let
`0 < ε ≤ 1/4`, and let `3 * δ < 1`.
If a `T`-query bidirectional quantum algorithm `alg` is an `(ε, δ)`-PAC learner for `C`
(succeeding with probability `≥ 1 - δ` for every `c ∈ C`, every distribution `D` on `X`, and every
state-preparation unitary `Q` satisfying `Q |IN⟩ = (quantumExample D c) ⊗ |+⟩`), then:
`T ≥ ((1 - 3δ)² / 64) * (d / √ε) ≥ ((1 - 3δ)² / (32 π)) * (d / √ε) = Ω(d / √ε)`. -/
theorem theorem6_3_unconditional_quantum_pac_lb {X A : Type*}
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {d T : ℕ} (hd : 0 < d) {ε δ : ℝ} (hε0 : 0 < ε) (hε4 : 4 * ε ≤ 1)
    (hδ : 3 * δ < 1)
    (C : Finset (X → Bool)) (emb : Option (Fin d) ↪ X)
    (hshat : ∀ f : Option (Fin d) → Bool, ∃ c ∈ C, ∀ z : Option (Fin d), c (emb z) = f z)
    (ψ_in : QState (X × Bool × Bool)) (hψ_in : Normalized ψ_in)
    (alg : BidirPACQueryAlg X A T)
    (hlearn : ∀ (D : X → ℝ), (∀ x, 0 ≤ D x) → (∑ x, D x = 1) →
      ∀ c ∈ C, ∀ (Q : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ),
        Q ∈ Matrix.unitaryGroup (X × Bool × Bool) ℂ →
        ApplyGate Q ψ_in = quantumExampleWithPlus D c →
        1 - δ ≤ alg.pacSuccessProb Q D c ε) :
    ((1 - 3 * δ) ^ 2 / 64) * ((d : ℝ) / Real.sqrt ε) ≤ (T : ℝ) ∧
    ((1 - 3 * δ) ^ 2 / (32 * Real.pi)) * ((d : ℝ) / Real.sqrt ε) ≤ (T : ℝ) := by
  let η : ℝ := Real.arcsin (Real.sqrt (4 * ε))
  have hscal := theorem6_3_arcsin_scaling (d := d) hε0 hε4
  have hη_pos : 0 < η := hscal.1
  have hsinη : Real.sin η = Real.sqrt (4 * ε) := hscal.2.1
  have hcosη : Real.cos η = Real.sqrt (1 - 4 * ε) := hscal.2.2.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let D : X → ℝ := pushforwardDist emb (perturbedDelta d ε)
  have hD_valid := pushforwardDist_valid emb (perturbedDelta_valid hd hε0.le hε4).1
    (perturbedDelta_valid hd hε0.le hε4).2
  -- Concept-independent embedded initial state for Lemma 6.2 and unitary aligning `ψ_in` with it
  let ψ_emb : QState (X × Bool × Bool) := fun s =>
    match invEmb emb s.1 with
    | none => 0
    | some z => lemma6_2_initState d (z, s.2.1, s.2.2)
  have hψ_emb_norm : Normalized ψ_emb := by
    change ∑ s : X × Bool × Bool, ‖ψ_emb s‖ ^ 2 = 1
    rw [Fintype.sum_prod_type]
    have hsum_x :
        (∑ x : X, ∑ bc : Bool × Bool, ‖ψ_emb (x, bc)‖ ^ 2) =
        ∑ z : Option (Fin d), ∑ bc : Bool × Bool, ‖lemma6_2_initState d (z, bc.1, bc.2)‖ ^ 2 := by
      calc ∑ x : X, ∑ bc : Bool × Bool, ‖ψ_emb (x, bc)‖ ^ 2
          = ∑ x ∈ Finset.univ.map emb, ∑ bc : Bool × Bool, ‖ψ_emb (x, bc)‖ ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            refine Finset.sum_eq_zero fun bc _ => ?_
            dsimp [ψ_emb]
            cases hinv : invEmb emb x with
            | none => simp
            | some z =>
              exfalso
              exact hx (Finset.mem_map.mpr ⟨z, Finset.mem_univ z, (invEmb_eq_some_iff emb).mp hinv⟩)
        _ = ∑ z : Option (Fin d), ∑ bc : Bool × Bool, ‖lemma6_2_initState d (z, bc.1, bc.2)‖ ^ 2 := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun bc _ => ?_
            simp [ψ_emb, invEmb_apply]
    rw [hsum_x, Fintype.sum_option]
    have hnone : ∑ bc : Bool × Bool, ‖lemma6_2_initState d (none, bc.1, bc.2)‖ ^ 2 = 0 := by
      simp [lemma6_2_initState]
    have hsome (y : Fin d) :
        ∑ bc : Bool × Bool, ‖lemma6_2_initState d (some y, bc.1, bc.2)‖ ^ 2 = (d : ℝ)⁻¹ := by
      have hsq : ‖((2 : ℂ) * (Real.sqrt (d : ℝ) : ℂ))‖ ^ 2 = 4 * (d : ℝ) := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hd_pos.le]
        ring
      rw [Fintype.sum_prod_type]
      simp only [lemma6_2_initState, Fintype.sum_bool, norm_inv, inv_pow, hsq]
      field_simp [hd_pos.ne']
      ring
    rw [hnone, zero_add]
    simp_rw [hsome]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd_pos.ne'
  obtain ⟨V_in, hV_in_u, hV_in_eq⟩ := exists_unitary_map_state hψ_in hψ_emb_norm
  let V_work : Matrix (X × Bool × Bool × A) (X × Bool × Bool × A) ℂ := liftOracleToWork V_in
  have hV_work_u : V_work ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ :=
    liftOracleToWork_unitary hV_in_u
  have hV_work_adj_u : V_workᴴ ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ := by
    have h' := Matrix.mem_unitaryGroup_iff'.mp hV_work_u
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using h'
  -- Fixed post-oracle unitary `F = liftOracleToWork (embedBlock emb (lemma6_2_fixedPost d * fixedPhaseDiag d η))`
  let fixedMat : Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
    lemma6_2_fixedPost d * fixedPhaseDiag d η
  have hfixed_u : fixedMat ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ :=
    Submonoid.mul_mem _ (lemma6_2_fixedPost_unitary hd) (fixedPhaseDiag_unitary d η)
  let F : Matrix (X × Bool × Bool × A) (X × Bool × Bool × A) ℂ :=
    liftOracleToWork (embedBlock emb fixedMat)
  have hF_u : F ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ :=
    liftOracleToWork_unitary (embedBlock_unitary emb hfixed_u)
  have hF_adj_u : Fᴴ ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ := by
    have h' := Matrix.mem_unitaryGroup_iff'.mp hF_u
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using h'
  -- Compile `alg` (T calls to Q/Q† where `Q = embedBlock emb (lemma6_2_circuit d η u) * V_in`)
  -- into a `2 * T`-query `WeakPhaseAlg`
  let sPlus : WeakPhaseStep (X × Bool × Bool × A) d := liftStep emb (stepPlus d)
  let sMinus : WeakPhaseStep (X × Bool × Bool × A) d := liftStep emb (stepMinus d)
  let sPlusInv : WeakPhaseStep (X × Bool × Bool × A) d := ⟨sPlus.coord, !sPlus.inv⟩
  let sMinusInv : WeakPhaseStep (X × Bool × Bool × A) d := ⟨sMinus.coord, !sMinus.inv⟩
  let compiledStep : Fin (2 * T) → WeakPhaseStep (X × Bool × Bool × A) d := fun idx =>
    let t : Fin T := ⟨idx.1 / 2, by omega⟩
    if idx.1 % 2 = 0 then
      if alg.isInv t then sPlusInv else sMinus
    else
      if alg.isInv t then sMinusInv else sPlus
  let compiledPreU : Fin (2 * T) → Matrix (X × Bool × Bool × A) (X × Bool × Bool × A) ℂ := fun idx =>
    let t : Fin T := ⟨idx.1 / 2, by omega⟩
    if idx.1 % 2 = 0 then
      if alg.isInv t then Fᴴ * alg.preU t else V_work * alg.preU t
    else 1
  let compiledPostU : Fin (2 * T) → Matrix (X × Bool × Bool × A) (X × Bool × Bool × A) ℂ := fun idx =>
    let t : Fin T := ⟨idx.1 / 2, by omega⟩
    if idx.1 % 2 = 0 then 1
    else if alg.isInv t then V_workᴴ else F
  have hpreU_u (idx : Fin (2 * T)) :
      compiledPreU idx ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ := by
    dsimp [compiledPreU]
    split_ifs
    · exact Submonoid.mul_mem _ hF_adj_u (alg.preU_unitary _)
    · exact Submonoid.mul_mem _ hV_work_u (alg.preU_unitary _)
    · exact Submonoid.one_mem _
  have hpostU_u (idx : Fin (2 * T)) :
      compiledPostU idx ∈ Matrix.unitaryGroup (X × Bool × Bool × A) ℂ := by
    dsimp [compiledPostU]
    split_ifs
    · exact Submonoid.one_mem _
    · exact hV_work_adj_u
    · exact hF_u
  -- Marginalize readout on `X → Bool` to `Fin d → Bool` by restricting along `fun y => emb (some y)`
  let projReadout (s : X × Bool × Bool × A) (v : Fin d → Bool) : ℝ :=
    ∑ h : X → Bool, if (fun y : Fin d => h (emb (some y))) = v then alg.readout s h else 0
  have hproj_nonneg (s : X × Bool × Bool × A) (v : Fin d → Bool) : 0 ≤ projReadout s v :=
    Finset.sum_nonneg fun h _ => by split_ifs <;> [exact alg.readout_nonneg s h; exact le_rfl]
  have hproj_sum (s : X × Bool × Bool × A) : ∑ v : Fin d → Bool, projReadout s v = 1 := by
    dsimp [projReadout]
    rw [Finset.sum_comm]
    have hinner (h : X → Bool) :
        (∑ v : Fin d → Bool, if (fun y : Fin d => h (emb (some y))) = v then alg.readout s h else 0) =
          alg.readout s h := by
      rw [Finset.sum_eq_single (fun y : Fin d => h (emb (some y)))]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]
    exact alg.readout_sum_one s
  let wAlg : WeakPhaseAlg (X × Bool × Bool × A) d (2 * T) := {
    initState := alg.initState
    initState_norm := alg.initState_norm
    step := compiledStep
    preU := compiledPreU
    preU_unitary := hpreU_u
    postU := compiledPostU
    postU_unitary := hpostU_u
    finalU := alg.finalU
    finalU_unitary := alg.finalU_unitary
    readout := projReadout
    readout_nonneg := hproj_nonneg
    readout_sum_one := hproj_sum
  }
  -- Show `wAlg.finalState η u = alg.finalState (embedBlock emb (lemma6_2_circuit d η u) * V_in)`
  let Qof (u : Fin d → Bool) : Matrix (X × Bool × Bool) (X × Bool × Bool) ℂ :=
    embedBlock emb (lemma6_2_circuit d η u) * V_in
  have hQ_decomp (u : Fin d → Bool) :
      liftOracleToWork (A := A) (Qof u) =
        F * weakPhaseOracle sPlus η u * weakPhaseOracle sMinus η u * V_work := by
    have hcirc : lemma6_2_circuit d η u =
        fixedMat * weakPhaseOracle (stepPlus d) η u * weakPhaseOracle (stepMinus d) η u := by
      unfold lemma6_2_circuit fixedMat lemma6_2_fixedPost
      rw [phaseKickbackStage_decomp]
      simp [Matrix.mul_assoc]
    dsimp [Qof, V_work]
    rw [liftOracleToWork_mul, hcirc, embedBlock_mul, embedBlock_mul, liftOracleToWork_mul,
      liftOracleToWork_mul, liftOracleToWork_embedBlock_weakPhaseOracle,
      liftOracleToWork_embedBlock_weakPhaseOracle]
  have hQadj_decomp (u : Fin d → Bool) :
      liftOracleToWork (A := A) (Qof u)ᴴ =
        V_workᴴ * weakPhaseOracle sMinusInv η u * weakPhaseOracle sPlusInv η u * Fᴴ := by
    rw [← liftOracleToWork_conjTranspose, hQ_decomp u]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      weakPhaseOracle_conjTranspose, weakPhaseOracle_conjTranspose]
    simp [sPlusInv, sMinusInv, Matrix.mul_assoc]
  have hstate_eq (u : Fin d → Bool) (k : ℕ) (hk : k ≤ T) :
      wAlg.stateAt η u (2 * k) (by omega) = alg.stateAt (Qof u) k hk := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      change wAlg.stateAt η u ((2 * k + 1) + 1) (by omega) = _
      simp only [WeakPhaseAlg.stateAt, BidirPACQueryAlg.stateAt, wAlg]
      rw [ih hk']
      have hdiv0 : (2 * k) / 2 = k := by omega
      have hmod0 : (2 * k) % 2 = 0 := by omega
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have hmod1 : (2 * k + 1) % 2 = 1 := by omega
      dsimp only [compiledStep, compiledPreU, compiledPostU]
      simp only [hdiv0, hmod0, hdiv1, hmod1, ↓reduceIte, one_ne_zero]
      cases hinv : alg.isInv ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [ApplyGate, Matrix.mulVec_mulVec, Matrix.one_mul]
        rw [hQ_decomp u, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      · simp only [↓reduceIte]
        simp only [ApplyGate, Matrix.mulVec_mulVec, Matrix.one_mul]
        rw [hQadj_decomp u, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hfinal_eq (u : Fin d → Bool) :
      wAlg.finalState η u = alg.finalState (Qof u) := by
    unfold WeakPhaseAlg.finalState BidirPACQueryAlg.finalState
    exact congrArg (ApplyGate alg.finalU) (hstate_eq u T le_rfl)
  -- For every `u : Fin d → Bool`, instantiate `hlearn` on `c_u ∈ C` and `Qof u`.
  have hrec (u : Fin d → Bool) : 1 - δ ≤ wAlg.recoverProb η u := by
    obtain ⟨c, hcC, hc_eq⟩ := hshat (fun z => Option.elim z false u)
    have hQ_u : Qof u ∈ Matrix.unitaryGroup (X × Bool × Bool) ℂ :=
      Submonoid.mul_mem _ (embedBlock_unitary emb (lemma6_2_circuit_unitary hd η u)) hV_in_u
    have hQ_prep : ApplyGate (Qof u) ψ_in = quantumExampleWithPlus D c := by
      have hstep0 : ApplyGate (Qof u) ψ_in = ApplyGate (embedBlock emb (lemma6_2_circuit d η u)) ψ_emb := by
        dsimp [Qof, ApplyGate] at hV_in_eq ⊢
        rw [← Matrix.mulVec_mulVec, hV_in_eq]
      rw [hstep0]
      have h1 : ApplyGate (embedBlock emb (lemma6_2_circuit d η u)) ψ_emb = fun s =>
          match invEmb emb s.1 with
          | none => 0
          | some z => lemma6_2_targetState d η u (z, s.2.1, s.2.2) := by
        funext ⟨x, b1, b2⟩
        dsimp [ApplyGate, Matrix.mulVec, dotProduct, embedBlock, ψ_emb]
        rw [Fintype.sum_prod_type]
        cases hx : invEmb emb x with
        | none =>
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ => ?_
          cases invEmb emb y <;> simp
        | some za =>
          have hsum_y :
              (∑ y : X, ∑ bc : Bool × Bool,
                (match invEmb emb y with
                 | some zb => lemma6_2_circuit d η u (za, b1, b2) (zb, bc.1, bc.2)
                 | none => 0) *
                (match invEmb emb y with
                 | some zb => lemma6_2_initState d (zb, bc.1, bc.2)
                 | none => 0)) =
              ∑ zb : Option (Fin d), ∑ bc : Bool × Bool,
                lemma6_2_circuit d η u (za, b1, b2) (zb, bc.1, bc.2) *
                  lemma6_2_initState d (zb, bc.1, bc.2) := by
            calc ∑ y : X, _
                = ∑ y ∈ Finset.univ.map emb, _ := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
                  cases hinv : invEmb emb y with
                  | none => simp
                  | some zb =>
                    exfalso
                    exact hy (Finset.mem_map.mpr ⟨zb, Finset.mem_univ zb, (invEmb_eq_some_iff emb).mp hinv⟩)
              _ = ∑ zb : Option (Fin d), _ := by
                  rw [Finset.sum_map]
                  refine Finset.sum_congr rfl fun zb _ => by simp [invEmb_apply]
          have hmatch :
              (∑ x_1 : X, ∑ x_2 : Bool × Bool,
                (match some za, invEmb emb x_1 with
                 | some a, some b => lemma6_2_circuit d η u (a, b1, b2) (b, x_2.1, x_2.2)
                 | none, none => if (x, b1, b2) = (x_1, x_2) then 1 else 0
                 | _, _ => 0) *
                (match invEmb emb x_1 with
                 | none => 0
                 | some z => lemma6_2_initState d (z, x_2.1, x_2.2))) =
              ∑ y : X, ∑ bc : Bool × Bool,
                (match invEmb emb y with
                 | some zb => lemma6_2_circuit d η u (za, b1, b2) (zb, bc.1, bc.2)
                 | none => 0) *
                (match invEmb emb y with
                 | some zb => lemma6_2_initState d (zb, bc.1, bc.2)
                 | none => 0) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun bc _ => ?_
            cases invEmb emb y <;> rfl
          rw [hmatch, hsum_y]
          have hlt := congrFun (lemma6_2_circuit_eq hd η u) (za, b1, b2)
          simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hlt
          simpa [Fintype.sum_prod_type] using hlt
      rw [h1]
      funext ⟨x, b1, b2⟩
      simp only [quantumExampleWithPlus, quantumExample, D, pushforwardDist]
      cases hx : invEmb emb x with
      | none => simp
      | some z =>
        have hxz : emb z = x := (invEmb_eq_some_iff emb).mp hx
        have hcx : c x = Option.elim z false u := by rw [← hxz]; exact hc_eq z
        rw [hcx]
        cases z with
        | none =>
          cases b1
          · simp [lemma6_2_targetState, perturbedDelta, hcosη]
          · simp [lemma6_2_targetState]
        | some y =>
          simp only [lemma6_2_targetState, perturbedDelta, Option.elim_some]
          by_cases hb : b1 = u y
          · simp only [hb, ↓reduceIte, hsinη, Real.sqrt_div (by linarith : (0 : ℝ) ≤ 4 * ε)]
            push_cast; rfl
          · simp [hb]
    have hpac := hlearn D hD_valid.1 hD_valid.2 c hcC (Qof u) hQ_u hQ_prep
    refine hpac.trans ?_
    dsimp [BidirPACQueryAlg.pacSuccessProb, WeakPhaseAlg.recoverProb, wAlg]
    rw [hfinal_eq u]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    -- Show every `ε`-accurate hypothesis `h` contributes to `recoverProb`
    dsimp [projReadout]
    have hswap :
        ∑ v : Fin d → Bool,
          (if (3 : ℝ) / 4 * (d : ℝ) ≤ ((Finset.univ.filter fun j : Fin d => v j = u j).card : ℝ)
           then ∑ h : X → Bool, if (fun y : Fin d => h (emb (some y))) = v then alg.readout s h else 0
           else 0) =
        ∑ h : X → Bool,
          if (3 : ℝ) / 4 * (d : ℝ) ≤
              ((Finset.univ.filter fun j : Fin d => h (emb (some j)) = u j).card : ℝ)
          then alg.readout s h else 0 := by
      have hpush (v : Fin d → Bool) :
          (if (3 : ℝ) / 4 * (d : ℝ) ≤ ((Finset.univ.filter fun j : Fin d => v j = u j).card : ℝ)
           then ∑ h : X → Bool, if (fun y : Fin d => h (emb (some y))) = v then alg.readout s h else 0
           else 0) =
          ∑ h : X → Bool,
            if (fun y : Fin d => h (emb (some y))) = v ∧
                (3 : ℝ) / 4 * (d : ℝ) ≤ ((Finset.univ.filter fun j : Fin d => v j = u j).card : ℝ)
            then alg.readout s h else 0 := by
        split_ifs with hv
        · refine Finset.sum_congr rfl fun h _ => by simp [hv]
        · symm; refine Finset.sum_eq_zero fun h _ => by simp [hv]
      simp_rw [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single (fun y : Fin d => h (emb (some y)))]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hswap]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases herr : disagreeDist D h c ≤ ε
    · have herr0 : (∑ z : Option (Fin d),
          if h (emb z) ≠ Option.elim z false u then perturbedDelta d ε z else 0) ≤ ε := by
        refine le_trans ?_ herr
        dsimp [disagreeDist, D, pushforwardDist]
        have hsub :
            ∑ z : Option (Fin d),
              (if h (emb z) ≠ Option.elim z false u then perturbedDelta d ε z else 0) =
            ∑ x ∈ Finset.univ.map emb,
              if h x ≠ c x then pushforwardDist emb (perturbedDelta d ε) x else 0 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp [pushforwardDist, invEmb_apply, hc_eq z]
        rw [hsub]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
          split_ifs
          · exact hD_valid.1 x
          · exact le_rfl
      have h34 := pac_error_implies_three_quarters_recovery hd hε0 hε4 u (fun z => h (emb z)) herr0
      simp [herr, h34]
    · simp only [herr, ↓reduceIte]
      split_ifs <;> [exact alg.readout_nonneg s h; exact le_rfl]
  -- Apply Lemma 6.1 to `wAlg` (2 * T queries)
  have hlb := lemma6_1_weak_phase_kickback_lb hd hη_pos hδ wAlg hrec
  have hsq4 : Real.sqrt (4 * ε) = 2 * Real.sqrt ε := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have habs_sin : |Real.sin η| = 2 * Real.sqrt ε := by
    rw [hsinη, hsq4, abs_of_pos (by positivity)]
  have h1 : ((1 - 3 * δ) ^ 2 / 64) * ((d : ℝ) / Real.sqrt ε) ≤ (T : ℝ) := by
    have hsin_b := hlb.1
    rw [habs_sin, Nat.cast_mul, Nat.cast_ofNat] at hsin_b
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    rw [mul_div_assoc', div_le_iff₀ hsq_pos]
    linarith
  refine ⟨h1, ?_⟩
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hle : ((1 - 3 * δ) ^ 2 / (32 * Real.pi)) * ((d : ℝ) / Real.sqrt ε) ≤
      ((1 - 3 * δ) ^ 2 / 64) * ((d : ℝ) / Real.sqrt ε) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  exact hle.trans h1

/-! ## Section B: Realizable VC-Dimension ERM Sample Complexity (Sauer–Shelah + Symmetrization) -/

/-- Set-family view of a Boolean concept class `C : Finset (X → Bool)` for Mathlib's `Finset.vcDim`. -/
def conceptClassSets {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)) :
    Finset (Finset X) :=
  C.image fun h => Finset.univ.filter fun x => h x = true

/-- Exact i.i.d. product probability `∏_{i : Fin m} Q (s i)` on `Fin m → X`. -/
def prodProb {X : Type*} (Q : X → ℝ) (m : ℕ) (s : Fin m → X) : ℝ :=
  ∏ i : Fin m, Q (s i)

private lemma binomPMF_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binomPMF m p k := by
  unfold binomPMF
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)

/-- Exact Pascal recurrence for expectations under `Binomial(m + 1, p)`. -/
private lemma binomPMF_succ_sum (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ range (m + 2), f k * binomPMF (m + 1) p k =
      p * (∑ k ∈ range (m + 1), f (k + 1) * binomPMF m p k) +
      (1 - p) * (∑ k ∈ range (m + 1), f k * binomPMF m p k) := by
  rw [Finset.sum_range_succ']
  have h0 : binomPMF (m + 1) p 0 = (1 - p) * binomPMF m p 0 := by
    simp [binomPMF, pow_succ]
    ring
  have hstep (k : ℕ) (hk : k ∈ range (m + 1)) :
      binomPMF (m + 1) p (k + 1) =
        p * binomPMF m p k + (1 - p) * binomPMF m p (k + 1) := by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkeq : k = m
    · subst hkeq
      simp [binomPMF, pow_succ]
      ring
    · have hklt : k < m := lt_of_le_of_ne hkm hkeq
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      unfold binomPMF
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ p k,
        hsub, pow_succ (1 - p) (m - (k + 1))]
      ring
  calc ∑ k ∈ range (m + 1), f (k + 1) * binomPMF (m + 1) p (k + 1) + f 0 * binomPMF (m + 1) p 0
      = ∑ k ∈ range (m + 1), f (k + 1) * (p * binomPMF m p k + (1 - p) * binomPMF m p (k + 1)) +
          f 0 * ((1 - p) * binomPMF m p 0) := by
        rw [h0]
        congr 1
        refine Finset.sum_congr rfl fun k hk => by rw [hstep k hk]
    _ = p * (∑ k ∈ range (m + 1), f (k + 1) * binomPMF m p k) +
        (1 - p) * (∑ k ∈ range (m + 1), f (k + 1) * binomPMF m p (k + 1) + f 0 * binomPMF m p 0) := by
        have hsplit :
            ∑ k ∈ range (m + 1), f (k + 1) * (p * binomPMF m p k + (1 - p) * binomPMF m p (k + 1)) =
              p * (∑ k ∈ range (m + 1), f (k + 1) * binomPMF m p k) +
              (1 - p) * (∑ k ∈ range (m + 1), f (k + 1) * binomPMF m p (k + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsplit]; ring
    _ = p * (∑ k ∈ range (m + 1), f (k + 1) * binomPMF m p k) +
        (1 - p) * (∑ k ∈ range (m + 1), f k * binomPMF m p k) := by
        congr 2
        have htop : f (m + 1) * binomPMF m p (m + 1) = 0 := by
          simp [binomPMF]
        have h1 : ∑ k ∈ range (m + 1), f (k + 1) * binomPMF m p (k + 1) + f 0 * binomPMF m p 0 =
            ∑ k ∈ range (m + 2), f k * binomPMF m p k :=
          (Finset.sum_range_succ' (fun k => f k * binomPMF m p k) (m + 1)).symm
        rw [h1, Finset.sum_range_succ, htop, add_zero]

private lemma binomPMF_mean (m : ℕ) (p : ℝ) :
    ∑ k ∈ range (m + 1), (k : ℝ) * binomPMF m p k = (m : ℝ) * p := by
  induction m with
  | zero => simp [binomPMF]
  | succ m ih =>
    rw [binomPMF_succ_sum]
    have hshift :
        ∑ k ∈ range (m + 1), ((k + 1 : ℕ) : ℝ) * binomPMF m p k =
          (∑ k ∈ range (m + 1), (k : ℝ) * binomPMF m p k) + ∑ k ∈ range (m + 1), binomPMF m p k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hshift, ih, binomPMF_sum_one]
    push_cast; ring

private lemma binomPMF_var (m : ℕ) (p : ℝ) :
    ∑ k ∈ range (m + 1), ((k : ℝ) - (m : ℝ) * p) ^ 2 * binomPMF m p k =
      (m : ℝ) * p * (1 - p) := by
  induction m with
  | zero => simp [binomPMF]
  | succ m ih =>
    rw [binomPMF_succ_sum]
    have h1 :
        ∑ k ∈ range (m + 1), (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2 * binomPMF m p k =
          (∑ k ∈ range (m + 1), ((k : ℝ) - (m : ℝ) * p) ^ 2 * binomPMF m p k) +
          2 * (1 - p) * (∑ k ∈ range (m + 1), (k : ℝ) * binomPMF m p k -
            (m : ℝ) * p * ∑ k ∈ range (m + 1), binomPMF m p k) +
          (1 - p) ^ 2 * ∑ k ∈ range (m + 1), binomPMF m p k := by
      have hmid :
          2 * (1 - p) * (∑ k ∈ range (m + 1), (k : ℝ) * binomPMF m p k -
            (m : ℝ) * p * ∑ k ∈ range (m + 1), binomPMF m p k) =
          ∑ k ∈ range (m + 1), 2 * (1 - p) * ((k : ℝ) - (m : ℝ) * p) * binomPMF m p k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmid, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    have h2 :
        ∑ k ∈ range (m + 1), ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2 * binomPMF m p k =
          (∑ k ∈ range (m + 1), ((k : ℝ) - (m : ℝ) * p) ^ 2 * binomPMF m p k) -
          2 * p * (∑ k ∈ range (m + 1), (k : ℝ) * binomPMF m p k -
            (m : ℝ) * p * ∑ k ∈ range (m + 1), binomPMF m p k) +
          p ^ 2 * ∑ k ∈ range (m + 1), binomPMF m p k := by
      have hmid :
          2 * p * (∑ k ∈ range (m + 1), (k : ℝ) * binomPMF m p k -
            (m : ℝ) * p * ∑ k ∈ range (m + 1), binomPMF m p k) =
          ∑ k ∈ range (m + 1), 2 * p * ((k : ℝ) - (m : ℝ) * p) * binomPMF m p k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmid, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [h1, h2, ih, binomPMF_mean, binomPMF_sum_one]
    push_cast; ring

/-- Chebyshev lower-tail bound for `Binomial(m, q)` when `q > α` and `m ≥ 8 / α`. -/
private lemma binom_chebyshev_lower {m : ℕ} {q α : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hq : α < q) (hm : 8 / α ≤ (m : ℝ)) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ℝ) < α * (m : ℝ) / 2), binomPMF m q k ≤
      1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < 8 / α := div_pos (by norm_num) hα
    linarith
  have hq_pos : 0 < q := lt_trans hα hq
  have hmq_pos : 0 < (m : ℝ) * q := mul_pos hm_pos hq_pos
  have hstep :
      (((m : ℝ) * q / 2) ^ 2) *
          ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ℝ) < α * (m : ℝ) / 2), binomPMF m q k ≤
        (m : ℝ) * q * (1 - q) := by
    rw [Finset.mul_sum, ← binomPMF_var m q]
    calc ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ℝ) < α * (m : ℝ) / 2),
            ((m : ℝ) * q / 2) ^ 2 * binomPMF m q k
        ≤ ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ℝ) < α * (m : ℝ) / 2),
            ((k : ℝ) - (m : ℝ) * q) ^ 2 * binomPMF m q k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hlt : (k : ℝ) < α * (m : ℝ) / 2 := (Finset.mem_filter.mp hk).2
          have hdiff : (m : ℝ) * q / 2 ≤ (m : ℝ) * q - (k : ℝ) := by nlinarith
          have hsq : ((m : ℝ) * q / 2) ^ 2 ≤ ((k : ℝ) - (m : ℝ) * q) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hsq (binomPMF_nonneg hq0 hq1 k)
      _ ≤ ∑ k ∈ range (m + 1), ((k : ℝ) - (m : ℝ) * q) ^ 2 * binomPMF m q k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            mul_nonneg (sq_nonneg _) (binomPMF_nonneg hq0 hq1 k)
  have hle_mq : (m : ℝ) * q * (1 - q) ≤ (m : ℝ) * q := by nlinarith
  have h8 : 8 ≤ (m : ℝ) * α := (div_le_iff₀ hα).mp hm
  have h8q : 8 ≤ (m : ℝ) * q := by nlinarith
  have hfin : ((m : ℝ) * q / 2) ^ 2 *
      ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ℝ) < α * (m : ℝ) / 2), binomPMF m q k ≤
      ((m : ℝ) * q / 2) ^ 2 * (1 / 2) := by
    have : (m : ℝ) * q ≤ ((m : ℝ) * q / 2) ^ 2 * (1 / 2) := by nlinarith
    linarith
  exact le_of_mul_le_mul_left hfin (by positivity)

private lemma prodProb_nonneg {X : Type*} {Q : X → ℝ} (hQ0 : ∀ x, 0 ≤ Q x) (m : ℕ)
    (s : Fin m → X) : 0 ≤ prodProb Q m s :=
  Finset.prod_nonneg fun i _ => hQ0 (s i)

private lemma prodProb_sum_one {X : Type*} [Fintype X] {Q : X → ℝ} (hQ1 : ∑ x : X, Q x = 1)
    (m : ℕ) : ∑ s : Fin m → X, prodProb Q m s = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : X) => Q x)]
  simp [hQ1]

/-- Exact Binomial law for the number of hits in `S : Finset X` among `m` i.i.d. draws from `Q`. -/
private lemma prodProb_count_eq_binomPMF {X : Type*} [Fintype X] [DecidableEq X]
    {Q : X → ℝ} (hQ1 : ∑ x : X, Q x = 1) (m : ℕ) (S : Finset X) (f : ℕ → ℝ) :
    ∑ s : Fin m → X,
        prodProb Q m s * f ((Finset.univ.filter fun i : Fin m => s i ∈ S).card) =
      ∑ k ∈ range (m + 1), f k * binomPMF m (∑ x ∈ S, Q x) k := by
  induction m generalizing f with
  | zero =>
    simp [prodProb, binomPMF]
  | succ m ih =>
    let q : ℝ := ∑ x ∈ S, Q x
    have hcomp : ∑ x ∈ Sᶜ, Q x = 1 - q := by
      have htot := Finset.sum_add_sum_compl S Q
      rw [hQ1] at htot
      dsimp [q]; linarith
    have heq := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => X))
      (fun p : X × (Fin m → X) =>
        prodProb Q (m + 1) (Fin.cons (α := fun _ : Fin (m + 1) => X) p.1 p.2) *
          f ((Finset.univ.filter fun i : Fin (m + 1) =>
            Fin.cons (α := fun _ : Fin (m + 1) => X) p.1 p.2 i ∈ S).card))
      (fun s : Fin (m + 1) → X =>
        prodProb Q (m + 1) s * f ((Finset.univ.filter fun i : Fin (m + 1) => s i ∈ S).card))
      (fun _ => rfl)
    rw [← heq, Fintype.sum_prod_type]
    have hcard (x : X) (s : Fin m → X) :
        (Finset.univ.filter fun i : Fin (m + 1) =>
            Fin.cons (α := fun _ : Fin (m + 1) => X) x s i ∈ S).card =
          (if x ∈ S then 1 else 0) + (Finset.univ.filter fun i : Fin m => s i ∈ S).card := by
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hprod (x : X) (s : Fin m → X) :
        prodProb Q (m + 1) (Fin.cons (α := fun _ : Fin (m + 1) => X) x s) = Q x * prodProb Q m s := by
      unfold prodProb
      rw [Fin.prod_univ_succ]
      simp
    have hrewrite :
        ∑ x : X, ∑ s : Fin m → X,
          prodProb Q (m + 1) (Fin.cons (α := fun _ : Fin (m + 1) => X) x s) *
            f ((Finset.univ.filter fun i : Fin (m + 1) =>
              Fin.cons (α := fun _ : Fin (m + 1) => X) x s i ∈ S).card) =
        ∑ x : X, Q x * ∑ s : Fin m → X, prodProb Q m s *
          f ((if x ∈ S then 1 else 0) + (Finset.univ.filter fun i : Fin m => s i ∈ S).card) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hprod, hcard, mul_assoc]
    rw [hrewrite, ← Finset.sum_add_sum_compl S]
    have hin :
        ∑ x ∈ S, Q x * ∑ s : Fin m → X, prodProb Q m s *
          f ((if x ∈ S then 1 else 0) + (Finset.univ.filter fun i : Fin m => s i ∈ S).card) =
        q * ∑ k ∈ range (m + 1), f (k + 1) * binomPMF m q k := by
      have h1 :
          ∑ x ∈ S, Q x * ∑ s : Fin m → X, prodProb Q m s *
            f ((if x ∈ S then 1 else 0) + (Finset.univ.filter fun i : Fin m => s i ∈ S).card) =
          (∑ x ∈ S, Q x) * ∑ s : Fin m → X, prodProb Q m s *
            f ((Finset.univ.filter fun i : Fin m => s i ∈ S).card + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        congr 1
        refine Finset.sum_congr rfl fun s _ => by simp [hx, add_comm]
      rw [h1, ih (fun k => f (k + 1))]
    have hout :
        ∑ x ∈ Sᶜ, Q x * ∑ s : Fin m → X, prodProb Q m s *
          f ((if x ∈ S then 1 else 0) + (Finset.univ.filter fun i : Fin m => s i ∈ S).card) =
        (1 - q) * ∑ k ∈ range (m + 1), f k * binomPMF m q k := by
      have h1 :
          ∑ x ∈ Sᶜ, Q x * ∑ s : Fin m → X, prodProb Q m s *
            f ((if x ∈ S then 1 else 0) + (Finset.univ.filter fun i : Fin m => s i ∈ S).card) =
          (∑ x ∈ Sᶜ, Q x) * ∑ s : Fin m → X, prodProb Q m s *
            f ((Finset.univ.filter fun i : Fin m => s i ∈ S).card) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hnot : x ∉ S := Finset.mem_compl.mp hx
        congr 1
        refine Finset.sum_congr rfl fun s _ => by simp [hnot]
      rw [h1, hcomp, ih f]
    rw [hin, hout, ← binomPMF_succ_sum]

/-- Sauer–Shelah binomial-sum upper bound `∑_{k ≤ d} (n choose k) ≤ (e n / d)^d` for `1 ≤ d ≤ n`. -/
private lemma sum_choose_le_exp_pow {n d : ℕ} (hd : 0 < d) (hnd : d ≤ n) :
    (∑ k ∈ Finset.Iic d, (Nat.choose n k : ℝ)) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hd hnd)
  have hdn_pos : (0 : ℝ) < (d : ℝ) / (n : ℝ) := div_pos hd_pos hn_pos
  have hdn_le1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hnd)
  have hpow_le (k : ℕ) (hk : k ≤ d) : ((d : ℝ) / (n : ℝ)) ^ d ≤ ((d : ℝ) / (n : ℝ)) ^ k :=
    pow_le_pow_of_le_one hdn_pos.le hdn_le1 hk
  have h1 : ((d : ℝ) / (n : ℝ)) ^ d * ∑ k ∈ Finset.Iic d, (Nat.choose n k : ℝ) ≤
      ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * ((d : ℝ) / (n : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Iic d, ((d : ℝ) / (n : ℝ)) ^ d * (Nat.choose n k : ℝ)
        ≤ ∑ k ∈ Finset.Iic d, (Nat.choose n k : ℝ) * ((d : ℝ) / (n : ℝ)) ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hpow_le k (Finset.mem_Iic.mp hk)) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * ((d : ℝ) / (n : ℝ)) ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity
          intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Iic.mp hk).trans hnd))
  have hbinom :
      ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * ((d : ℝ) / (n : ℝ)) ^ k =
        (1 + (d : ℝ) / (n : ℝ)) ^ n := by
    rw [add_comm (1 : ℝ) ((d : ℝ) / (n : ℝ)), add_pow ((d : ℝ) / (n : ℝ)) 1 n]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hexp : (1 + (d : ℝ) / (n : ℝ)) ^ n ≤ (Real.exp 1) ^ d := by
    calc (1 + (d : ℝ) / (n : ℝ)) ^ n
        ≤ (Real.exp ((d : ℝ) / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((d : ℝ) / (n : ℝ))]) n
      _ = Real.exp ((n : ℝ) * ((d : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (d : ℝ) := by congr 1; field_simp [hn_pos.ne']
      _ = (Real.exp 1) ^ d := by rw [← Real.exp_nat_mul, mul_one]
  have hmul : ((d : ℝ) / (n : ℝ)) ^ d * ∑ k ∈ Finset.Iic d, (Nat.choose n k : ℝ) ≤
      (Real.exp 1) ^ d := h1.trans (hbinom.symm ▸ hexp)
  have hdiv : ∑ k ∈ Finset.Iic d, (Nat.choose n k : ℝ) ≤
      (Real.exp 1) ^ d / ((d : ℝ) / (n : ℝ)) ^ d :=
    (le_div_iff₀ (pow_pos hdn_pos d)).mpr (by linarith)
  refine hdiv.trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp [hd_pos.ne', hn_pos.ne']

/-- Sauer–Shelah growth-function bound on any subset `U ⊆ X` via Mathlib's `Finset.vcDim`. -/
private lemma sauer_shelah_restrict_card {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (U : Finset X) {d : ℕ} (hvc : (conceptClassSets C).vcDim ≤ d) :
    (C.image (fun h => Finset.univ.filter (fun u : ↥U => h u.1 = true))).card ≤
      ∑ k ∈ Finset.Iic d, U.card.choose k := by
  let 𝒜 : Finset (Finset ↥U) := C.image (fun h => Finset.univ.filter (fun u : ↥U => h u.1 = true))
  have hvc_le : 𝒜.vcDim ≤ d := by
    refine le_trans ?_ hvc
    rw [Finset.vcDim, Finset.sup_le_iff]
    intro T hT
    have hsh : 𝒜.Shatters T := Finset.mem_shatterer.mp hT
    let embU : ↥U ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    have hshX : (conceptClassSets C).Shatters (T.map embU) := by
      intro S hS
      let S' : Finset ↥U := T.filter fun u => u.1 ∈ S
      have hS'_sub : S' ⊆ T := Finset.filter_subset _ _
      obtain ⟨A, hA_mem, hTA⟩ := hsh hS'_sub
      obtain ⟨h, hhC, rfl⟩ := Finset.mem_image.mp hA_mem
      refine ⟨Finset.univ.filter (fun x => h x = true),
        Finset.mem_image.mpr ⟨h, hhC, rfl⟩, ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        embU, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨u, huT, rfl⟩, hhu⟩
        have huA : u ∈ T ∩ Finset.univ.filter (fun u : ↥U => h u.1 = true) :=
          Finset.mem_inter.mpr ⟨huT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhu⟩⟩
        rw [hTA] at huA
        exact (Finset.mem_filter.mp huA).2
      · intro hxS
        have hxT := hS hxS
        obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hxT
        have huS' : u ∈ S' := Finset.mem_filter.mpr ⟨huT, hxS⟩
        rw [← hTA] at huS'
        exact ⟨⟨u, huT, rfl⟩, (Finset.mem_filter.mp (Finset.mem_inter.mp huS').2).2⟩
    have hcard := hshX.card_le_vcDim
    simpa [Finset.card_map] using hcard
  have h1 := Finset.card_le_card_shatterer 𝒜
  have h2 := Finset.card_shatterer_le_sum_vcDim (𝒜 := 𝒜)
  rw [Fintype.card_coe] at h2
  refine (h1.trans h2).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc_le)

/-- Counting bound on Boolean assignments with `r` forced coordinates. -/
private lemma card_filter_forced_bits {m : ℕ} (S : Finset (Fin m)) (f : Fin m → Bool) :
    (Finset.univ.filter fun σ : Fin m → Bool => ∀ i ∈ S, σ i = f i).card ≤ 2 ^ (m - S.card) := by
  let g : (Fin m → Bool) → ({i : Fin m // i ∉ S} → Bool) := fun σ i => σ i.1
  have hinj : Set.InjOn g ↑(Finset.univ.filter fun σ : Fin m → Bool => ∀ i ∈ S, σ i = f i) := by
    intro σ₁ h₁ σ₂ h₂ hEq
    have h1 : ∀ i ∈ S, σ₁ i = f i := (Finset.mem_filter.mp h₁).2
    have h2 : ∀ i ∈ S, σ₂ i = f i := (Finset.mem_filter.mp h₂).2
    funext i
    by_cases hi : i ∈ S
    · rw [h1 i hi, h2 i hi]
    · exact congrFun hEq ⟨i, hi⟩
  calc (Finset.univ.filter fun σ : Fin m → Bool => ∀ i ∈ S, σ i = f i).card
      = ((Finset.univ.filter fun σ : Fin m → Bool => ∀ i ∈ S, σ i = f i).image g).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset ({i : Fin m // i ∉ S} → Bool)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (m - S.card) := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
        congr 1
        have hcompl : Fintype.card {i : Fin m // i ∉ S} = Sᶜ.card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun a => ⟨a.1, Finset.mem_compl.mpr a.2⟩
              invFun := fun b => ⟨b.1, Finset.mem_compl.mp b.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcompl, Finset.card_compl, Fintype.card_fin]

/-- Double-sample pairwise-swap symmetrization for realizable ERM. -/
private lemma vc_erm_symmetrization_bound {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) {d m : ℕ} (hvc : (conceptClassSets C).vcDim ≤ d)
    {Q : X → ℝ} (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x : X, Q x = 1)
    (c : X → Bool) {α : ℝ} (hα : 0 < α) (hm : 8 / α ≤ (m : ℝ)) :
    (∑ s : Fin m → X,
      if ∃ h ∈ C, (∀ i : Fin m, h (s i) = c (s i)) ∧ α < disagreeDist Q h c
      then prodProb Q m s else 0) ≤
      2 * (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
        Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) := by
  classical
  -- Step 1: Ghost-sample Chebyshev lower bound: Pr[E_1] ≤ 2 * Pr[E_2]
  let E1 (s : Fin m → X) : Prop :=
    ∃ h ∈ C, (∀ i : Fin m, h (s i) = c (s i)) ∧ α < disagreeDist Q h c
  let E2 (s s' : Fin m → X) : Prop :=
    ∃ h ∈ C, (∀ i : Fin m, h (s i) = c (s i)) ∧
      α * (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ)
  have hghost :
      (∑ s : Fin m → X, if E1 s then prodProb Q m s else 0) ≤
        2 * ∑ p : (Fin m → X) × (Fin m → X),
          if E2 p.1 p.2 then prodProb Q m p.1 * prodProb Q m p.2 else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : E1 s
    · simp only [hs, ↓reduceIte]
      obtain ⟨h, hhC, hcons, herr⟩ := hs
      let B : Finset X := Finset.univ.filter fun x => h x ≠ c x
      have hq_eq : ∑ x ∈ B, Q x = disagreeDist Q h c := by
        simp [B, disagreeDist, Finset.sum_filter]
      have hq0 : 0 ≤ ∑ x ∈ B, Q x := Finset.sum_nonneg fun x _ => hQ0 x
      have hq1 : ∑ x ∈ B, Q x ≤ 1 := by
        calc ∑ x ∈ B, Q x ≤ ∑ x : X, Q x := Finset.sum_le_univ_sum_of_nonneg hQ0
          _ = 1 := hQ1
      have hcheb := binom_chebyshev_lower hq0 hq1 hα (hq_eq.symm ▸ herr) hm
      have hge_half :
          (1 : ℝ) / 2 ≤ ∑ s' : Fin m → X,
            if α * (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ)
            then prodProb Q m s' else 0 := by
        have htot :
            (∑ s' : Fin m → X,
              if α * (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ)
              then prodProb Q m s' else 0) +
            (∑ s' : Fin m → X,
              if ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ) < α * (m : ℝ) / 2
              then prodProb Q m s' else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← prodProb_sum_one hQ1 m]
          refine Finset.sum_congr rfl fun s' _ => by
            by_cases hle : α * (m : ℝ) / 2 ≤
                ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ)
            · simp [hle, not_lt.mpr hle]
            · simp [hle, lt_of_not_ge hle]
        have hlt_eq :
            (∑ s' : Fin m → X,
              if ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ) < α * (m : ℝ) / 2
              then prodProb Q m s' else 0) =
            ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ℝ) < α * (m : ℝ) / 2),
              binomPMF m (∑ x ∈ B, Q x) k := by
          have hlaw := prodProb_count_eq_binomPMF hQ1 m B
            (fun k => if (k : ℝ) < α * (m : ℝ) / 2 then (1 : ℝ) else 0)
          have hlhs :
              ∑ s' : Fin m → X, prodProb Q m s' *
                (if ((Finset.univ.filter fun i : Fin m => s' i ∈ B).card : ℝ) < α * (m : ℝ) / 2
                 then (1 : ℝ) else 0) =
              ∑ s' : Fin m → X,
                if ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ) < α * (m : ℝ) / 2
                then prodProb Q m s' else 0 := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            have hf : (Finset.univ.filter fun i : Fin m => s' i ∈ B) =
                (Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)) := by
              ext i; simp [B]
            rw [hf]; split_ifs <;> ring
          rw [← hlhs, hlaw, Finset.sum_filter (s := range (m + 1))]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        linarith
      have hmono :
          ∑ s' : Fin m → X,
            (if α * (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ)
             then prodProb Q m s' else 0) ≤
          ∑ s' : Fin m → X, if E2 s s' then prodProb Q m s' else 0 := by
        refine Finset.sum_le_sum fun s' _ => ?_
        by_cases hgood : α * (m : ℝ) / 2 ≤
            ((Finset.univ.filter fun i : Fin m => h (s' i) ≠ c (s' i)).card : ℝ)
        · have he2 : E2 s s' := ⟨h, hhC, hcons, hgood⟩
          simp [hgood, he2]
        · simp only [hgood, ↓reduceIte]
          split_ifs
          · exact prodProb_nonneg hQ0 m s'
          · exact le_rfl
      have hfactor :
          (∑ s' : Fin m → X, if E2 s s' then prodProb Q m s * prodProb Q m s' else 0) =
            prodProb Q m s * ∑ s' : Fin m → X, if E2 s s' then prodProb Q m s' else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> ring
      rw [hfactor]
      have hps0 : 0 ≤ prodProb Q m s := prodProb_nonneg hQ0 m s
      nlinarith
    · simp only [hs, ↓reduceIte]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s' _ => by
        split_ifs
        · exact mul_nonneg (prodProb_nonneg hQ0 m s) (prodProb_nonneg hQ0 m s')
        · exact le_rfl)
  -- Step 2: Pairwise-swap symmetrization bounding Pr[E_2]
  let swapL (s s' : Fin m → X) (σ : Fin m → Bool) : Fin m → X :=
    fun i => if σ i then s' i else s i
  let swapR (s s' : Fin m → X) (σ : Fin m → Bool) : Fin m → X :=
    fun i => if σ i then s i else s' i
  have hswap_prob (s s' : Fin m → X) (σ : Fin m → Bool) :
      prodProb Q m (swapL s s' σ) * prodProb Q m (swapR s s' σ) =
        prodProb Q m s * prodProb Q m s' := by
    unfold prodProb
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [swapL, swapR]
    cases σ i <;> simp [mul_comm]
  have hswap_inv (σ : Fin m → Bool) :
      Function.Involutive (fun p : (Fin m → X) × (Fin m → X) =>
        (swapL p.1 p.2 σ, swapR p.1 p.2 σ)) := by
    rintro ⟨s, s'⟩
    ext i <;> dsimp [swapL, swapR] <;> cases σ i <;> rfl
  have hsymm_eq (σ : Fin m → Bool) :
      (∑ p : (Fin m → X) × (Fin m → X),
        if E2 p.1 p.2 then prodProb Q m p.1 * prodProb Q m p.2 else 0) =
      ∑ p : (Fin m → X) × (Fin m → X),
        if E2 (swapL p.1 p.2 σ) (swapR p.1 p.2 σ) then prodProb Q m p.1 * prodProb Q m p.2 else 0 := by
    symm
    refine Fintype.sum_equiv
      (Equiv.ofBijective _ (hswap_inv σ).bijective) _ _ fun ⟨s, s'⟩ => ?_
    simp only [Equiv.ofBijective_apply]
    rw [hswap_prob]
  -- Pointwise bound over σ for fixed (s, s')
  have hpoint_swap (s s' : Fin m → X) :
      ((Finset.univ.filter fun σ : Fin m → Bool => E2 (swapL s s' σ) (swapR s s' σ)).card : ℝ) ≤
        (2 : ℝ) ^ m * (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
          Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) := by
    let U : Finset X := (Finset.univ.image s) ∪ (Finset.univ.image s')
    have hU_card : U.card ≤ 2 * m := by
      calc U.card ≤ (Finset.univ.image s).card + (Finset.univ.image s').card := Finset.card_union_le _ _
        _ ≤ m + m := Nat.add_le_add
            ((Finset.card_image_le).trans_eq (by simp))
            ((Finset.card_image_le).trans_eq (by simp))
        _ = 2 * m := by omega
    let restr : (X → Bool) → Finset ↥U := fun h => Finset.univ.filter (fun u : ↥U => h u.1 = true)
    let R : Finset (Finset ↥U) := C.image restr
    have hR_card : (R.card : ℝ) ≤ ∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ) := by
      have h1 := sauer_shelah_restrict_card C U hvc
      have h2 : ∑ k ∈ Finset.Iic d, U.card.choose k ≤ ∑ k ∈ Finset.Iic d, (2 * m).choose k :=
        Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hU_card
      exact_mod_cast h1.trans h2
    -- Each signature `A ∈ R` has a single representative `rep A ∈ C`, and any `σ` satisfying `E2`
    -- for some `h ∈ C` satisfies the per-function condition for `rep (restr h)`.
    have hsingle (h : X → Bool) :
        ((Finset.univ.filter fun σ : Fin m → Bool =>
            (∀ i : Fin m, h (swapL s s' σ i) = c (swapL s s' σ i)) ∧
            α * (m : ℝ) / 2 ≤
              ((Finset.univ.filter fun i : Fin m =>
                h (swapR s s' σ i) ≠ c (swapR s s' σ i)).card : ℝ)).card : ℝ) ≤
          (2 : ℝ) ^ m * Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) := by
      let xorSet : Finset (Fin m) :=
        Finset.univ.filter fun i : Fin m => (h (s i) ≠ c (s i)) ≠ (h (s' i) ≠ c (s' i))
      by_cases hxor : α * (m : ℝ) / 2 ≤ (xorSet.card : ℝ)
      · let forced (i : Fin m) : Bool := decide (h (s i) ≠ c (s i))
        have hsub :
            (Finset.univ.filter fun σ : Fin m → Bool =>
              (∀ i : Fin m, h (swapL s s' σ i) = c (swapL s s' σ i)) ∧
              α * (m : ℝ) / 2 ≤
                ((Finset.univ.filter fun i : Fin m =>
                  h (swapR s s' σ i) ≠ c (swapR s s' σ i)).card : ℝ)) ⊆
            Finset.univ.filter fun σ : Fin m → Bool => ∀ i ∈ xorSet, σ i = forced i := by
          intro σ hσ
          have hcons := (Finset.mem_filter.mp hσ).2.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
          have hneq := (Finset.mem_filter.mp hi).2
          have hci := hcons i
          dsimp [swapL, forced] at hci ⊢
          by_cases h1 : h (s i) ≠ c (s i)
          · have h2 : h (s' i) = c (s' i) := by
              by_contra h2'; exact hneq (by simp [h1, h2'])
            cases hσi : σ i
            · rw [hσi] at hci; exact absurd hci h1
            · simp [h1]
          · push Not at h1
            have h2 : h (s' i) ≠ c (s' i) := by
              intro h2'; exact hneq (by simp [h1, h2'])
            cases hσi : σ i
            · simp [h1]
            · rw [hσi] at hci; exact absurd hci h2
        have hcard_le :
            ((Finset.univ.filter fun σ : Fin m → Bool =>
              (∀ i : Fin m, h (swapL s s' σ i) = c (swapL s s' σ i)) ∧
              α * (m : ℝ) / 2 ≤
                ((Finset.univ.filter fun i : Fin m =>
                  h (swapR s s' σ i) ≠ c (swapR s s' σ i)).card : ℝ)).card : ℝ) ≤
              (2 : ℝ) ^ (m - xorSet.card) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_forced_bits xorSet forced)
        refine hcard_le.trans ?_
        have hle_m : xorSet.card ≤ m :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
        have hpow_eq : (2 : ℝ) ^ (m - xorSet.card) =
            (2 : ℝ) ^ m * Real.exp (-(xorSet.card : ℝ) * Real.log 2) := by
          have hcast : ((m - xorSet.card : ℕ) : ℝ) = (m : ℝ) - (xorSet.card : ℝ) := by
            rw [Nat.cast_sub hle_m]
          rw [← Real.rpow_natCast (2 : ℝ) (m - xorSet.card), hcast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast (2 : ℝ) m,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
          congr 1; ring
        rw [hpow_eq]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      · -- No `σ` can have ≥ α m / 2 errors in `swapR` when `xorSet.card < α m / 2`!
        have hempty :
            (Finset.univ.filter fun σ : Fin m → Bool =>
              (∀ i : Fin m, h (swapL s s' σ i) = c (swapL s s' σ i)) ∧
              α * (m : ℝ) / 2 ≤
                ((Finset.univ.filter fun i : Fin m =>
                  h (swapR s s' σ i) ≠ c (swapR s s' σ i)).card : ℝ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro σ _ ⟨hcons, herr⟩
          have hsub_xor :
              (Finset.univ.filter fun i : Fin m => h (swapR s s' σ i) ≠ c (swapR s s' σ i)) ⊆
                xorSet := by
            intro i hi
            have hR := (Finset.mem_filter.mp hi).2
            have hL := hcons i
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [swapL, swapR] at hL hR
            cases hσi : σ i
            · rw [hσi] at hL hR; simp only [Bool.false_eq_true, ↓reduceIte] at hL hR
              intro heq; exact (heq.mpr hR) hL
            · rw [hσi] at hL hR; simp only [↓reduceIte] at hL hR
              intro heq; exact (heq.mp hR) hL
          have hcard_le :
              ((Finset.univ.filter fun i : Fin m =>
                h (swapR s s' σ i) ≠ c (swapR s s' σ i)).card : ℝ) ≤ (xorSet.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_xor
          linarith
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
    -- Union bound over `A ∈ R`
    let rep (A : Finset ↥U) : X → Bool :=
      if h : ∃ f ∈ C, restr f = A then Classical.choose h else fun _ => false
    have hcover :
        (Finset.univ.filter fun σ : Fin m → Bool => E2 (swapL s s' σ) (swapR s s' σ)) ⊆
          R.biUnion fun A =>
            Finset.univ.filter fun σ : Fin m → Bool =>
              (∀ i : Fin m, rep A (swapL s s' σ i) = c (swapL s s' σ i)) ∧
              α * (m : ℝ) / 2 ≤
                ((Finset.univ.filter fun i : Fin m =>
                  rep A (swapR s s' σ i) ≠ c (swapR s s' σ i)).card : ℝ) := by
      intro σ hσ
      obtain ⟨h, hhC, hcons, herr⟩ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_biUnion.mpr ⟨restr h, Finset.mem_image.mpr ⟨h, hhC, rfl⟩, ?_⟩
      have hex : ∃ f ∈ C, restr f = restr h := ⟨h, hhC, rfl⟩
      have hrep_eq : restr (rep (restr h)) = restr h := by
        dsimp [rep]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).2
      have hagree (x : X) (hx : x ∈ U) : rep (restr h) x = h x := by
        have hmem := Finset.ext_iff.mp hrep_eq ⟨x, hx⟩
        simp only [restr, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        change rep (restr h) x = true ↔ h x = true at hmem
        cases h1 : rep (restr h) x <;> cases h2 : h x <;> simp_all
      have hL_in (i : Fin m) : swapL s s' σ i ∈ U := by
        dsimp [swapL, U]; cases σ i
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hR_in (i : Fin m) : swapR s s' σ i ∈ U := by
        dsimp [swapR, U]; cases σ i
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i; rw [hagree _ (hL_in i)]; exact hcons i
      · convert herr using 3
        ext i
        simp [hagree _ (hR_in i)]
    have hbi := Finset.card_le_card hcover |>.trans Finset.card_biUnion_le
    have hbiR :
        ((Finset.univ.filter fun σ : Fin m → Bool => E2 (swapL s s' σ) (swapR s s' σ)).card : ℝ) ≤
          ∑ A ∈ R, ((Finset.univ.filter fun σ : Fin m → Bool =>
              (∀ i : Fin m, rep A (swapL s s' σ i) = c (swapL s s' σ i)) ∧
              α * (m : ℝ) / 2 ≤
                ((Finset.univ.filter fun i : Fin m =>
                  rep A (swapR s s' σ i) ≠ c (swapR s s' σ i)).card : ℝ)).card : ℝ) := by
      exact_mod_cast hbi
    calc ((Finset.univ.filter fun σ : Fin m → Bool => E2 (swapL s s' σ) (swapR s s' σ)).card : ℝ)
        ≤ ∑ _A ∈ R, ((2 : ℝ) ^ m * Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) :=
          hbiR.trans (Finset.sum_le_sum fun A _ => hsingle (rep A))
      _ = (R.card : ℝ) * ((2 : ℝ) ^ m * Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
            ((2 : ℝ) ^ m * Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) :=
          mul_le_mul_of_nonneg_right hR_card (by positivity)
      _ = (2 : ℝ) ^ m * (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
            Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) := by ring
  -- Average over `σ : Fin m → Bool`
  have hE2_le :
      (∑ p : (Fin m → X) × (Fin m → X),
        if E2 p.1 p.2 then prodProb Q m p.1 * prodProb Q m p.2 else 0) ≤
      (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
        Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) := by
    have hmul2m :
        (2 : ℝ) ^ m * (∑ p : (Fin m → X) × (Fin m → X),
            if E2 p.1 p.2 then prodProb Q m p.1 * prodProb Q m p.2 else 0) =
          ∑ p : (Fin m → X) × (Fin m → X),
            (prodProb Q m p.1 * prodProb Q m p.2) *
              ((Finset.univ.filter fun σ : Fin m → Bool =>
                E2 (swapL p.1 p.2 σ) (swapR p.1 p.2 σ)).card : ℝ) := by
      calc (2 : ℝ) ^ m * _
          = ∑ _σ : Fin m → Bool, ∑ p : (Fin m → X) × (Fin m → X),
              if E2 p.1 p.2 then prodProb Q m p.1 * prodProb Q m p.2 else 0 := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
        _ = ∑ σ : Fin m → Bool, ∑ p : (Fin m → X) × (Fin m → X),
              if E2 (swapL p.1 p.2 σ) (swapR p.1 p.2 σ)
              then prodProb Q m p.1 * prodProb Q m p.2 else 0 :=
            Finset.sum_congr rfl fun σ _ => hsymm_eq σ
        _ = ∑ p : (Fin m → X) × (Fin m → X), ∑ σ : Fin m → Bool,
              if E2 (swapL p.1 p.2 σ) (swapR p.1 p.2 σ)
              then prodProb Q m p.1 * prodProb Q m p.2 else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter]
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hprod_sum :
        ∑ p : (Fin m → X) × (Fin m → X), prodProb Q m p.1 * prodProb Q m p.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, prodProb_sum_one hQ1 m, mul_one, prodProb_sum_one hQ1 m]
    have hbound :
        (2 : ℝ) ^ m * (∑ p : (Fin m → X) × (Fin m → X),
            if E2 p.1 p.2 then prodProb Q m p.1 * prodProb Q m p.2 else 0) ≤
          (2 : ℝ) ^ m * ((∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
            Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) := by
      rw [hmul2m]
      calc ∑ p : (Fin m → X) × (Fin m → X),
              (prodProb Q m p.1 * prodProb Q m p.2) *
                ((Finset.univ.filter fun σ : Fin m → Bool =>
                  E2 (swapL p.1 p.2 σ) (swapR p.1 p.2 σ)).card : ℝ)
          ≤ ∑ p : (Fin m → X) × (Fin m → X),
              (prodProb Q m p.1 * prodProb Q m p.2) *
                ((2 : ℝ) ^ m * (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
                  Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpoint_swap p.1 p.2)
              (mul_nonneg (prodProb_nonneg hQ0 m p.1) (prodProb_nonneg hQ0 m p.2))
        _ = (∑ p : (Fin m → X) × (Fin m → X), prodProb Q m p.1 * prodProb Q m p.2) *
              ((2 : ℝ) ^ m * (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
                Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) := (Finset.sum_mul _ _ _).symm
        _ = (2 : ℝ) ^ m * ((∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
              Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) := by rw [hprod_sum, one_mul]; ring
    exact le_of_mul_le_mul_left hbound (by positivity)
  calc (∑ s : Fin m → X, if E1 s then prodProb Q m s else 0)
      ≤ 2 * ∑ p : (Fin m → X) × (Fin m → X),
          if E2 p.1 p.2 then prodProb Q m p.1 * prodProb Q m p.2 else 0 := hghost
    _ ≤ 2 * ((∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
          Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hE2_le (by norm_num)
    _ = 2 * (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
          Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) := by ring

/-- **Realizable VC-Dimension ERM Sample Complexity Bound (Blumer–Ehrenfeucht–Haussler–Warmuth)**:
For any finite concept class `C` of VC dimension `≤ d`, any distribution `Q` on `X`, any target
`c : X → Bool`, `0 < α ≤ 1`, `0 < δ ≤ 1`, and sample size
`m ≥ (8 / α) * (d * log(16 / α) + log(2 / δ) + 1)`,
the probability over `m` i.i.d. draws from `Q` that some `h ∈ C` is consistent with `c` on all `m`
samples yet has true error `d_Q(h, c) > α` is at most `δ`. -/
theorem vc_realizable_erm_bound {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) {d m : ℕ} (hvc : (conceptClassSets C).vcDim ≤ d)
    {Q : X → ℝ} (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x : X, Q x = 1)
    (c : X → Bool) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (8 / α) * ((d : ℝ) * Real.log (16 / α) + Real.log (2 / δ) + 1) ≤ (m : ℝ)) :
    (∑ s : Fin m → X,
      if ∃ h ∈ C, (∀ i : Fin m, h (s i) = c (s i)) ∧ α < disagreeDist Q h c
      then prodProb Q m s else 0) ≤ δ := by
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog16 : 2 ≤ Real.log (16 / α) := by
    have h16 : (16 : ℝ) ≤ 16 / α := (le_div_iff₀ hα0).mpr (by nlinarith)
    have hpow : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle := Real.log_le_log (by norm_num) h16
    linarith
  have hlog2δ : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hm_ge_8 : 8 / α ≤ (m : ℝ) := by
    have hinner : 1 ≤ (d : ℝ) * Real.log (16 / α) + Real.log (2 / δ) + 1 := by
      have : 0 ≤ (d : ℝ) * Real.log (16 / α) := by positivity
      linarith
    have h1 := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ 8 / α by positivity)
    linarith
  have hsym := vc_erm_symmetrization_bound C hvc hQ0 hQ1 c hα0 hm_ge_8
  refine hsym.trans ?_
  have hαm_ge : 8 * ((d : ℝ) * Real.log (16 / α) + Real.log (2 / δ) + 1) ≤ α * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm hα0.le
    field_simp [hα0.ne'] at this ⊢
    linarith
  by_cases hd0 : d = 0
  · subst hd0
    have hIic0 : (Finset.Iic (0 : ℕ)) = {0} := by ext k; simp
    rw [hIic0, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one, mul_one]
    simp only [Nat.cast_zero, zero_mul, zero_add] at hαm_ge
    have hexp_le : Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) ≤ δ / 2 := by
      have harg : -(α * (m : ℝ) / 2) * Real.log 2 ≤ Real.log (δ / 2) := by
        have hinv : Real.log (δ / 2) = -Real.log (2 / δ) := by
          rw [← Real.log_inv]; congr 1; field_simp [hδ0.ne']
        rw [hinv]
        nlinarith [hlog2_gt, hαm_ge, hlog2δ]
      calc Real.exp (-(α * (m : ℝ) / 2) * Real.log 2)
          ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr harg
        _ = δ / 2 := Real.exp_log (by positivity)
    linarith
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_le_2m : d ≤ 2 * m := by
      have hm_ge_d : (d : ℝ) ≤ 2 * (m : ℝ) := by
        have h8d : 16 * (d : ℝ) ≤ α * (m : ℝ) := by nlinarith
        have hαm_le : α * (m : ℝ) ≤ (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      exact_mod_cast hm_ge_d
    have hch := sum_choose_le_exp_pow hd_pos hd_le_2m
    have hch_pos : 0 < (Real.exp 1 * ((2 * m : ℕ) : ℝ) / (d : ℝ)) ^ d := by
      have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      positivity
    have h1 : 2 * (∑ k ∈ Finset.Iic d, (Nat.choose (2 * m) k : ℝ)) *
        Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) ≤
        2 * (Real.exp 1 * (2 * (m : ℝ)) / (d : ℝ)) ^ d *
          Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) := by
      have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hcast] at hch
      have := mul_le_mul_of_nonneg_left hch (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    refine h1.trans ?_
    -- Take logs: log(2 / δ) + d * log(2 e m / d) ≤ (α m / 2) * log 2
    have harg_pos : 0 < Real.exp 1 * (2 * (m : ℝ)) / (d : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := by
        have : 0 < 8 / α := div_pos (by norm_num) hα0
        linarith
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      positivity
    have hlog_step :
        (d : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (d : ℝ)) ≤
          (d : ℝ) * Real.log (16 / α) + α * (m : ℝ) / 8 := by
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hmR : (0 : ℝ) < (m : ℝ) := by
        have : 0 < 8 / α := div_pos (by norm_num) hα0; linarith
      have hratio_pos : 0 < α * (m : ℝ) / (8 * (d : ℝ)) := by positivity
      have hdecomp :
          Real.exp 1 * (2 * (m : ℝ)) / (d : ℝ) =
            (16 / α) * Real.exp 1 * (α * (m : ℝ) / (8 * (d : ℝ))) := by
        field_simp [hα0.ne', hdR.ne']; ring
      rw [hdecomp, Real.log_mul (by positivity) hratio_pos.ne',
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      have hlog_x := Real.log_le_sub_one_of_pos hratio_pos
      have hmul := mul_le_mul_of_nonneg_left
        (show Real.log (16 / α) + 1 + Real.log (α * (m : ℝ) / (8 * (d : ℝ))) ≤
          Real.log (16 / α) + α * (m : ℝ) / (8 * (d : ℝ)) by linarith) hdR.le
      have hcancel : (d : ℝ) * (α * (m : ℝ) / (8 * (d : ℝ))) = α * (m : ℝ) / 8 := by
        field_simp [hdR.ne']
      linarith
    have hpow_exp :
        2 * (Real.exp 1 * (2 * (m : ℝ)) / (d : ℝ)) ^ d *
          Real.exp (-(α * (m : ℝ) / 2) * Real.log 2) =
        δ * Real.exp (Real.log (2 / δ) +
          (d : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (d : ℝ)) -
          (α * (m : ℝ) / 2) * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity),
        Real.exp_nat_mul, Real.exp_log harg_pos, neg_mul, Real.exp_neg]
      field_simp [hδ0.ne']
    rw [hpow_exp]
    have hαm_nonneg : 0 ≤ α * (m : ℝ) := mul_nonneg hα0.le (Nat.cast_nonneg m)
    have hexp_nonpos :
        Real.log (2 / δ) + (d : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (d : ℝ)) -
          (α * (m : ℝ) / 2) * Real.log 2 ≤ 0 := by
      nlinarith [hlog_step, hαm_ge, hlog2_gt, hαm_nonneg]
    calc δ * Real.exp _ ≤ δ * Real.exp 0 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_nonpos) hδ0.le
      _ = δ := by simp

/-! ## Section C: Classical Equivalence-Query Learner (Discharging Gluch–Urbanke [22], c005) -/

/-- A finite adaptive classical equivalence-query decision tree over domain `X`.
At `.query h onYes next`, the learner submits hypothesis `h` to the ideal equivalence query
oracle (Definition 4.1): if `d_D(h, c) = 0` it outputs `onYes`, otherwise it receives a random
counterexample `(x, c x)` distributed as `D(x) / d_D(h, c)` and continues with `next (x, c x)`. -/
inductive EQTree (X : Type*) : Type _
  | output (h : X → Bool) : EQTree X
  | query (h : X → Bool) (onYes : X → Bool) (onCounter : X × Bool → EQTree X) : EQTree X

/-- Worst-case equivalence-query depth budget for an `EQTree`. -/
def EQTree.WithinBudget {X : Type*} : ℕ → EQTree X → Prop
  | _, .output _ => True
  | 0, .query _ _ _ => False
  | n + 1, .query _ _ next => ∀ xb, (next xb).WithinBudget n

/-- Exact probability that an `EQTree` interacting with the ideal equivalence query oracle
`EQ_{D, c}` (Definition 4.1) outputs a hypothesis satisfying predicate `P`. -/
def eqSuccessProb {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool)
    (P : (X → Bool) → Prop) [DecidablePred P] : EQTree X → ℝ
  | .output h => if P h then 1 else 0
  | .query h onYes next =>
    let err := disagreeDist D h c
    if err = 0 then
      if P onYes then 1 else 0
    else
      ∑ x : X, if h x ≠ c x then (D x / err) * eqSuccessProb D c P (next (x, c x)) else 0

/-- Exact failure probability `1 - eqSuccessProb` of an `EQTree` under `EQ_{D, c}`. -/
private def eqFailProb {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool)
    (P : (X → Bool) → Prop) [DecidablePred P] : EQTree X → ℝ
  | .output h => if P h then 0 else 1
  | .query h onYes next =>
    let err := disagreeDist D h c
    if err = 0 then
      if P onYes then 0 else 1
    else
      ∑ x : X, if h x ≠ c x then (D x / err) * eqFailProb D c P (next (x, c x)) else 0

private lemma EQTree.WithinBudget.mono {X : Type*} {m n : ℕ} {t : EQTree X}
    (hmn : m ≤ n) (ht : t.WithinBudget m) : t.WithinBudget n := by
  induction t generalizing m n with
  | output _ => simp [EQTree.WithinBudget]
  | query h onYes next ih =>
    cases m with
    | zero => cases ht
    | succ m' =>
      cases n with
      | zero => omega
      | succ n' => exact fun xb => ih xb (Nat.le_of_succ_le_succ hmn) (ht xb)

private lemma condDist_sum_one {X : Type*} [Fintype X] {D : X → ℝ} (c h : X → Bool)
    (herr : disagreeDist D h c ≠ 0) :
    ∑ x : X, (if h x ≠ c x then D x / disagreeDist D h c else 0) = 1 := by
  have h1 : (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c else 0) =
      disagreeDist D h c / disagreeDist D h c := by
    unfold disagreeDist
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [h1, div_self herr]

private lemma eqSuccessProb_add_eqFailProb {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool)
    (P : (X → Bool) → Prop) [DecidablePred P] (t : EQTree X) :
    eqSuccessProb D c P t + eqFailProb D c P t = 1 := by
  induction t with
  | output h =>
    dsimp [eqSuccessProb, eqFailProb]
    split_ifs <;> ring
  | query h onYes next ih =>
    dsimp only [eqSuccessProb, eqFailProb]
    by_cases herr : disagreeDist D h c = 0
    · simp only [herr, ↓reduceIte]; split_ifs <;> ring
    · simp only [herr, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      have hterm (x : X) :
          (if h x ≠ c x then D x / disagreeDist D h c * eqSuccessProb D c P (next (x, c x)) else 0) +
          (if h x ≠ c x then D x / disagreeDist D h c * eqFailProb D c P (next (x, c x)) else 0) =
          if h x ≠ c x then D x / disagreeDist D h c else 0 := by
        split_ifs
        · rw [← mul_add, ih (x, c x), mul_one]
        · ring
      simp_rw [hterm]
      exact condDist_sum_one c h herr

private lemma eqFailProb_nonneg {X : Type*} [Fintype X] {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (c : X → Bool) (P : (X → Bool) → Prop) [DecidablePred P] (t : EQTree X) :
    0 ≤ eqFailProb D c P t := by
  induction t with
  | output h => dsimp [eqFailProb]; split_ifs <;> norm_num
  | query h onYes next ih =>
    dsimp only [eqFailProb]
    by_cases herr : disagreeDist D h c = 0
    · simp only [herr, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [herr, ↓reduceIte]
      have herr_nonneg : 0 ≤ disagreeDist D h c :=
        Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD0 x; exact le_rfl]
      exact Finset.sum_nonneg fun x _ => by
        split_ifs
        · exact mul_nonneg (div_nonneg (hD0 x) herr_nonneg) (ih (x, c x))
        · exact le_rfl

private lemma eqFailProb_le_one {X : Type*} [Fintype X] {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (c : X → Bool) (P : (X → Bool) → Prop) [DecidablePred P] (t : EQTree X) :
    eqFailProb D c P t ≤ 1 := by
  induction t with
  | output h => dsimp [eqFailProb]; split_ifs <;> norm_num
  | query h onYes next ih =>
    dsimp only [eqFailProb]
    by_cases herr : disagreeDist D h c = 0
    · simp only [herr, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [herr, ↓reduceIte]
      have herr_nonneg : 0 ≤ disagreeDist D h c :=
        Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD0 x; exact le_rfl]
      calc ∑ x : X, (if h x ≠ c x then D x / disagreeDist D h c * eqFailProb D c P (next (x, c x)) else 0)
          ≤ ∑ x : X, (if h x ≠ c x then D x / disagreeDist D h c else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs
            · exact mul_le_of_le_one_right (div_nonneg (hD0 x) herr_nonneg) (ih (x, c x))
            · exact le_rfl
        _ = 1 := condDist_sum_one c h herr

/-- Conditional distribution `D |_{h ≠ c}` sampled by an ideal equivalence query on `h`. -/
private def condDist {X : Type*} [Fintype X] (D : X → ℝ) (c h : X → Bool) (x : X) : ℝ :=
  if h x ≠ c x then D x / disagreeDist D h c else 0

private lemma condDist_nonneg {X : Type*} [Fintype X] {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (c h : X → Bool) (x : X) : 0 ≤ condDist D c h x := by
  unfold condDist
  have herr : 0 ≤ disagreeDist D h c :=
    Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hD0 y; exact le_rfl]
  split_ifs
  · exact div_nonneg (hD0 x) herr
  · exact le_rfl

/-- Batch of `n` consecutive ideal equivalence queries to the same hypothesis `h`, outputting `h`
immediately if the oracle replies `YES` and passing the `n` counterexamples to `cont`. -/
def buildBatch {X : Type*} (h : X → Bool) :
    (n : ℕ) → ((Fin n → X × Bool) → EQTree X) → EQTree X
  | 0, cont => cont Fin.elim0
  | n + 1, cont =>
    .query h h fun xb =>
      buildBatch h n fun rest => cont (Fin.cons (α := fun _ => X × Bool) xb rest)

private lemma buildBatch_withinBudget {X : Type*} (h : X → Bool) (n b : ℕ)
    (cont : (Fin n → X × Bool) → EQTree X) (hcont : ∀ f, (cont f).WithinBudget b) :
    (buildBatch h n cont).WithinBudget (n + b) := by
  induction n with
  | zero => simpa [buildBatch] using hcont Fin.elim0
  | succ n ih =>
    rw [show n + 1 + b = (n + b) + 1 by omega]
    intro xb
    exact ih (fun rest => cont (Fin.cons (α := fun _ => X × Bool) xb rest)) (fun rest => hcont _)

private lemma buildBatch_eqFailProb_zero {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool)
    (P : (X → Bool) → Prop) [DecidablePred P] (h : X → Bool) {n : ℕ} (hn : 0 < n)
    (cont : (Fin n → X × Bool) → EQTree X)
    (herr : disagreeDist D h c = 0) (hPh : P h) :
    eqFailProb D c P (buildBatch h n cont) = 0 := by
  cases n with
  | zero => omega
  | succ n' =>
    simp [buildBatch, eqFailProb, herr, hPh]

private lemma buildBatch_eqFailProb_pos {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool)
    (P : (X → Bool) → Prop) [DecidablePred P] (h : X → Bool) (n : ℕ)
    (cont : (Fin n → X × Bool) → EQTree X)
    (herr : disagreeDist D h c ≠ 0) :
    eqFailProb D c P (buildBatch h n cont) =
      ∑ w : Fin n → X, prodProb (condDist D c h) n w *
        eqFailProb D c P (cont (fun i => (w i, c (w i)))) := by
  induction n with
  | zero =>
    simp only [buildBatch, prodProb, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Fintype.sum_unique]
    congr 2
    funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [buildBatch, eqFailProb, herr, ↓reduceIte]
    have hstep (x : X) :
        eqFailProb D c P (buildBatch h n fun rest => cont (Fin.cons (α := fun _ => X × Bool) (x, c x) rest)) =
          ∑ w : Fin n → X, prodProb (condDist D c h) n w *
            eqFailProb D c P (cont (fun i => (Fin.cons (α := fun _ => X) x w i,
              c (Fin.cons (α := fun _ => X) x w i)))) := by
      rw [ih]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 3
      funext i
      refine Fin.cases ?_ ?_ i <;> simp
    have hsum_eq := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X))
      (fun p : X × (Fin n → X) =>
        prodProb (condDist D c h) (n + 1) (Fin.cons (α := fun _ => X) p.1 p.2) *
          eqFailProb D c P (cont (fun i =>
            (Fin.cons (α := fun _ => X) p.1 p.2 i, c (Fin.cons (α := fun _ => X) p.1 p.2 i)))))
      (fun w : Fin (n + 1) → X =>
        prodProb (condDist D c h) (n + 1) w *
          eqFailProb D c P (cont (fun i => (w i, c (w i)))))
      (fun _ => rfl)
    rw [← hsum_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hstep x]
    by_cases hx : h x ≠ c x
    · rw [ite_eq_left hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hprod : prodProb (condDist D c h) (n + 1) (Fin.cons (α := fun _ => X) x w) =
          (D x / disagreeDist D h c) * prodProb (condDist D c h) n w := by
        unfold prodProb
        rw [Fin.prod_univ_succ]
        simp [condDist, hx]
      rw [hprod, mul_assoc]
    · rw [ite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun w _ => ?_
      have hprod : prodProb (condDist D c h) (n + 1) (Fin.cons (α := fun _ => X) x w) = 0 := by
        unfold prodProb
        rw [Fin.prod_univ_succ]
        simp [condDist, hx]
      rw [hprod, zero_mul]

/-- Extract the first `m` accepted samples falling inside `S` from a batch `w : Fin B → X`. -/
private def takeAccepted {X : Type*} [DecidableEq X] {B m : ℕ}
    (S : Finset X) (w : Fin B → X)
    (hm : m ≤ (Finset.univ.filter fun i : Fin B => w i ∈ S).card) : Fin m → X :=
  fun j => w (((Finset.univ.filter fun i : Fin B => w i ∈ S).orderEmbOfFin rfl) (Fin.castLE hm j))

/-- Extract the first `m` accepted labeled pairs falling inside `S` from a batch `w : Fin B → X × Bool`. -/
def takeAcceptedPairs {X : Type*} [DecidableEq X] {B m : ℕ}
    (S : Finset X) (w : Fin B → X × Bool)
    (hm : m ≤ (Finset.univ.filter fun i : Fin B => (w i).1 ∈ S).card) : Fin m → X × Bool :=
  fun j => w (((Finset.univ.filter fun i : Fin B => (w i).1 ∈ S).orderEmbOfFin rfl) (Fin.castLE hm j))

/-- Filter-and-take i.i.d. rejection-sampling bound: taking the first `m` accepted samples in `S`
from `B` i.i.d. draws of `Q` yields exact i.i.d. draws from `Q |_S`, so any bad event of
`Q|_S^{⊗ m}`-probability at most `δ'` occurs on the accepted `m`-tuple with unconditional
probability at most `δ'` (including the degenerate case `Q(S) = 0`). -/
private lemma prodProb_filter_take_bad_le {X : Type*} [Fintype X] [DecidableEq X]
    {Q : X → ℝ} (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x : X, Q x = 1)
    (S : Finset X) {B m : ℕ} (hm_pos : 0 < m)
    (Bad : (Fin m → X) → Prop) [DecidablePred Bad] {δ' : ℝ} (hδ' : 0 ≤ δ')
    (hBad : 0 < ∑ x ∈ S, Q x →
      let q := ∑ x ∈ S, Q x
      let QS : X → ℝ := fun x => if x ∈ S then Q x / q else 0
      (∑ u : Fin m → X, if Bad u then prodProb QS m u else 0) ≤ δ') :
    (∑ w : Fin B → X,
      if hm : m ≤ (Finset.univ.filter fun i : Fin B => w i ∈ S).card then
        if Bad (takeAccepted S w hm) then prodProb Q B w else 0
      else 0) ≤ δ' := by
  classical
  let q : ℝ := ∑ x ∈ S, Q x
  by_cases hq0 : q = 0
  · -- When q = 0 and m > 0, every batch with ≥ m hits in S has zero product probability
    have hzero :
        (∑ w : Fin B → X,
          if hm : m ≤ (Finset.univ.filter fun i : Fin B => w i ∈ S).card then
            if Bad (takeAccepted S w hm) then prodProb Q B w else 0
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with hm _
      · have hne : (Finset.univ.filter fun i : Fin B => w i ∈ S).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le hm_pos hm)
        obtain ⟨i0, hi0⟩ := hne
        have hwS : w i0 ∈ S := (Finset.mem_filter.mp hi0).2
        have hQzero : Q (w i0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hQ0 x)).mp hq0 (w i0) hwS
        exact Finset.prod_eq_zero (Finset.mem_univ i0) hQzero
      · rfl
      · rfl
    rw [hzero]; exact hδ'
  · have hq_pos : 0 < q := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hQ0 x) (Ne.symm hq0)
    let QS : X → ℝ := fun x => if x ∈ S then Q x / q else 0
    have hBad_q := hBad hq_pos
    -- Partition `w : Fin B → X` by its exact accept set `A = {i : w i ∈ S}`.
    have hpart (A : Finset (Fin B)) (hA : m ≤ A.card) :
        (∑ w : Fin B → X,
          if hEq : (Finset.univ.filter fun i : Fin B => w i ∈ S) = A then
            if Bad (takeAccepted S w (hEq.symm ▸ hA)) then prodProb Q B w else 0
          else 0) ≤
        (∑ w : Fin B → X,
          if (Finset.univ.filter fun i : Fin B => w i ∈ S) = A then prodProb Q B w else 0) * δ' := by
      let e : Fin m ↪ Fin B := (Fin.castLEEmb hA).trans (A.orderEmbOfFin rfl).toEmbedding
      let I1 : Finset (Fin B) := Finset.univ.map e
      have he_mem (j : Fin m) : e j ∈ A := by
        dsimp [e]; exact Finset.orderEmbOfFin_mem A rfl _
      let splitEq : (Fin B → X) ≃ (Fin m → X) × ({i : Fin B // i ∉ I1} → X) := {
        toFun := fun w => (fun j => w (e j), fun i => w i.1)
        invFun := fun p i =>
          if hi : i ∈ I1 then p.1 (Classical.choose (Finset.mem_map.mp hi)) else p.2 ⟨i, hi⟩
        left_inv := fun w => by
          funext i
          dsimp only
          by_cases hi : i ∈ I1
          · rw [dite_eq_left hi]
            exact congrArg w (Classical.choose_spec (Finset.mem_map.mp hi)).2
          · rw [dite_eq_right hi]
        right_inv := fun ⟨u, v⟩ => by
          ext j
          · dsimp only
            have hj : e j ∈ I1 := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
            rw [dite_eq_left hj]
            have hch := (Classical.choose_spec (Finset.mem_map.mp hj)).2
            exact congrArg u (e.injective hch)
          · dsimp only
            rw [dite_eq_right j.2]
      }
      have hprod_split (w : Fin B → X) :
          prodProb Q B w =
            prodProb Q m (fun j => w (e j)) * ∏ i : {i : Fin B // i ∉ I1}, Q (w i.1) := by
        unfold prodProb
        rw [← Finset.prod_mul_prod_compl I1 (fun i => Q (w i))]
        congr 1
        · dsimp [I1]; rw [Finset.prod_map]
        · refine Finset.prod_bij (fun i hi => ⟨i, Finset.mem_compl.mp hi⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun b _ => ⟨b.1, Finset.mem_compl.mpr b.2, rfl⟩)
            (fun _ _ => rfl)
      have hcompat (w : Fin B → X) :
          ((Finset.univ.filter fun i : Fin B => w i ∈ S) = A) ↔
            ((∀ j : Fin m, w (e j) ∈ S) ∧
              (∀ i : {i : Fin B // i ∉ I1}, w i.1 ∈ S ↔ i.1 ∈ A)) := by
        constructor
        · intro hEq
          refine ⟨fun j => ?_, fun i => ?_⟩
          · have hmem : e j ∈ Finset.univ.filter fun i : Fin B => w i ∈ S := hEq.symm ▸ he_mem j
            exact (Finset.mem_filter.mp hmem).2
          · have := Finset.ext_iff.mp hEq i.1
            simpa using this
        · rintro ⟨hu, hv⟩
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ I1
          · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
            exact ⟨fun _ => he_mem j, fun _ => hu j⟩
          · exact hv ⟨i, hi⟩
      have htake_eq (w : Fin B → X) (hEq : (Finset.univ.filter fun i : Fin B => w i ∈ S) = A) :
          takeAccepted S w (hEq.symm ▸ hA) = fun j => w (e j) := by
        funext j
        unfold takeAccepted
        dsimp [e]
        congr 1
        subst hEq
        rfl
      let Cv : ℝ := ∑ v : {i : Fin B // i ∉ I1} → X,
        if ∀ i : {i : Fin B // i ∉ I1}, v i ∈ S ↔ i.1 ∈ A
        then ∏ i : {i : Fin B // i ∉ I1}, Q (v i) else 0
      have hCv0 : 0 ≤ Cv := Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact Finset.prod_nonneg fun i _ => hQ0 (v i)
        · exact le_rfl
      have hsum_all_u :
          (∑ u : Fin m → X, if ∀ j : Fin m, u j ∈ S then prodProb Q m u else 0) = q ^ m := by
        have h1 : (∑ u : Fin m → X, if ∀ j : Fin m, u j ∈ S then prodProb Q m u else 0) =
            ∑ u : Fin m → X, ∏ j : Fin m, (if u j ∈ S then Q (u j) else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : ∀ j : Fin m, u j ∈ S
          · rw [ite_eq_left hu]
            unfold prodProb
            refine Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (hu j)]
          · rw [ite_eq_right hu]
            push Not at hu
            obtain ⟨j0, hj0⟩ := hu
            exact (Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [ite_eq_right hj0])).symm
        rw [h1, ← Fintype.prod_sum (fun (_ : Fin m) (x : X) => if x ∈ S then Q x else 0)]
        have hsumS : (∑ x : X, if x ∈ S then Q x else 0) = q := by
          rw [← Finset.sum_filter]; simp [q]
        simp [hsumS]
      have hsum_bad_u :
          (∑ u : Fin m → X, if (∀ j : Fin m, u j ∈ S) ∧ Bad u then prodProb Q m u else 0) ≤
            q ^ m * δ' := by
        have heq_QS :
            (∑ u : Fin m → X, if (∀ j : Fin m, u j ∈ S) ∧ Bad u then prodProb Q m u else 0) =
              q ^ m * ∑ u : Fin m → X, if Bad u then prodProb QS m u else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : ∀ j : Fin m, u j ∈ S
          · by_cases hbu : Bad u
            · rw [ite_eq_left ⟨hu, hbu⟩, ite_eq_left hbu]
              have hpm : prodProb Q m u = q ^ m * prodProb QS m u := by
                unfold prodProb
                have hconst : q ^ m = ∏ _j : Fin m, q := by simp
                rw [hconst, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun j _ => ?_
                simp only [QS, hu j, ↓reduceIte]
                field_simp [hq_pos.ne']
              exact hpm
            · rw [ite_eq_right (fun h => hbu h.2), ite_eq_right hbu, mul_zero]
          · rw [ite_eq_right (fun h => hu h.1)]
            by_cases hbu : Bad u
            · rw [ite_eq_left hbu]
              push Not at hu
              obtain ⟨j0, hj0⟩ := hu
              have hp0 : prodProb QS m u = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [QS, hj0])
              rw [hp0, mul_zero]
            · rw [ite_eq_right hbu, mul_zero]
        rw [heq_QS]
        exact mul_le_mul_of_nonneg_left hBad_q (pow_nonneg hq_pos.le m)
      -- Rewrite both LHS and RHS via `splitEq`
      have hlhs_eq :
          (∑ w : Fin B → X,
            if hEq : (Finset.univ.filter fun i : Fin B => w i ∈ S) = A then
              if Bad (takeAccepted S w (hEq.symm ▸ hA)) then prodProb Q B w else 0
            else 0) =
          (∑ u : Fin m → X, if (∀ j : Fin m, u j ∈ S) ∧ Bad u then prodProb Q m u else 0) * Cv := by
        rw [← Fintype.sum_equiv splitEq.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp [Cv]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hback := splitEq.right_inv (u, v)
        have hu_eq : (fun j => splitEq.symm (u, v) (e j)) = u := congrArg Prod.fst hback
        have hv_eq : (fun i : {i : Fin B // i ∉ I1} => splitEq.symm (u, v) i.1) = v :=
          congrArg Prod.snd hback
        have hu_pt (j : Fin m) : splitEq.symm (u, v) (e j) = u j := congrFun hu_eq j
        have hv_pt (i : {i : Fin B // i ∉ I1}) : splitEq.symm (u, v) i.1 = v i := congrFun hv_eq i
        have hcomp_uv := hcompat (splitEq.symm (u, v))
        simp_rw [hu_pt, hv_pt] at hcomp_uv
        have hps := hprod_split (splitEq.symm (u, v))
        rw [hu_eq] at hps
        simp_rw [hv_pt] at hps
        by_cases hEq : (Finset.univ.filter fun i : Fin B => splitEq.symm (u, v) i ∈ S) = A
        · have huv := hcomp_uv.mp hEq
          have ht := htake_eq (splitEq.symm (u, v)) hEq
          rw [hu_eq] at ht
          rw [dite_eq_left hEq, ht, hps, ite_eq_left huv.2]
          by_cases hbu : Bad u
          · rw [ite_eq_left hbu, ite_eq_left ⟨huv.1, hbu⟩]
          · rw [ite_eq_right hbu, ite_eq_right (fun h => hbu h.2), zero_mul]
        · rw [dite_eq_right hEq]
          have hnot : ¬((∀ j : Fin m, u j ∈ S) ∧ (∀ i : {i : Fin B // i ∉ I1}, v i ∈ S ↔ i.1 ∈ A)) :=
            fun h => hEq (hcomp_uv.mpr h)
          by_cases hu : ∀ j : Fin m, u j ∈ S
          · have hv : ¬∀ i : {i : Fin B // i ∉ I1}, v i ∈ S ↔ i.1 ∈ A := fun hv => hnot ⟨hu, hv⟩
            rw [ite_eq_right hv, mul_zero]
          · rw [ite_eq_right (fun h => hu h.1), zero_mul]
      have hrhs_eq :
          (∑ w : Fin B → X,
            if (Finset.univ.filter fun i : Fin B => w i ∈ S) = A then prodProb Q B w else 0) =
          q ^ m * Cv := by
        rw [← hsum_all_u, ← Fintype.sum_equiv splitEq.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp [Cv]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hback := splitEq.right_inv (u, v)
        have hu_eq : (fun j => splitEq.symm (u, v) (e j)) = u := congrArg Prod.fst hback
        have hv_eq : (fun i : {i : Fin B // i ∉ I1} => splitEq.symm (u, v) i.1) = v :=
          congrArg Prod.snd hback
        have hu_pt (j : Fin m) : splitEq.symm (u, v) (e j) = u j := congrFun hu_eq j
        have hv_pt (i : {i : Fin B // i ∉ I1}) : splitEq.symm (u, v) i.1 = v i := congrFun hv_eq i
        have hcomp_uv := hcompat (splitEq.symm (u, v))
        simp_rw [hu_pt, hv_pt] at hcomp_uv
        have hps := hprod_split (splitEq.symm (u, v))
        rw [hu_eq] at hps
        simp_rw [hv_pt] at hps
        by_cases hEq : (Finset.univ.filter fun i : Fin B => splitEq.symm (u, v) i ∈ S) = A
        · have huv := hcomp_uv.mp hEq
          rw [ite_eq_left hEq, hps, ite_eq_left huv.1, ite_eq_left huv.2]
        · rw [ite_eq_right hEq]
          have hnot : ¬((∀ j : Fin m, u j ∈ S) ∧ (∀ i : {i : Fin B // i ∉ I1}, v i ∈ S ↔ i.1 ∈ A)) :=
            fun h => hEq (hcomp_uv.mpr h)
          by_cases hu : ∀ j : Fin m, u j ∈ S
          · have hv : ¬∀ i : {i : Fin B // i ∉ I1}, v i ∈ S ↔ i.1 ∈ A := fun hv => hnot ⟨hu, hv⟩
            rw [ite_eq_right hv, mul_zero]
          · rw [ite_eq_right hu, zero_mul]
      rw [hlhs_eq, hrhs_eq]
      nlinarith [hsum_bad_u, hCv0]
    -- Sum `hpart` over all `A : Finset (Fin B)` with `m ≤ A.card`.
    calc (∑ w : Fin B → X,
            if hm : m ≤ (Finset.univ.filter fun i : Fin B => w i ∈ S).card then
              if Bad (takeAccepted S w hm) then prodProb Q B w else 0
            else 0)
        = ∑ w : Fin B → X, ∑ A : Finset (Fin B),
            if hA : m ≤ A.card then
              if hEq : (Finset.univ.filter fun i : Fin B => w i ∈ S) = A then
                if Bad (takeAccepted S w (hEq.symm ▸ hA)) then prodProb Q B w else 0
              else 0
            else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single (Finset.univ.filter fun i : Fin B => w i ∈ S)]
          · by_cases hm : m ≤ (Finset.univ.filter fun i : Fin B => w i ∈ S).card
            · rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left rfl]
            · rw [dite_eq_right hm, dite_eq_right hm]
          · intro A _ hne
            by_cases hA : m ≤ A.card
            · rw [dite_eq_left hA, dite_eq_right (fun hEq => hne hEq.symm)]
            · rw [dite_eq_right hA]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ A : Finset (Fin B),
            if hA : m ≤ A.card then
              ∑ w : Fin B → X,
                if hEq : (Finset.univ.filter fun i : Fin B => w i ∈ S) = A then
                  if Bad (takeAccepted S w (hEq.symm ▸ hA)) then prodProb Q B w else 0
                else 0
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hA : m ≤ A.card
          · simp only [dite_eq_left hA]
          · simp only [dite_eq_right hA, Finset.sum_const_zero]
      _ ≤ ∑ A : Finset (Fin B),
            (∑ w : Fin B → X,
              if (Finset.univ.filter fun i : Fin B => w i ∈ S) = A then prodProb Q B w else 0) * δ' := by
          refine Finset.sum_le_sum fun A _ => ?_
          by_cases hA : m ≤ A.card
          · rw [dite_eq_left hA]; exact hpart A hA
          · rw [dite_eq_right hA]
            exact mul_nonneg (Finset.sum_nonneg fun w _ => by
              split_ifs <;> [exact prodProb_nonneg hQ0 B w; exact le_rfl]) hδ'
      _ = (∑ w : Fin B → X, prodProb Q B w) * δ' := by
          rw [← Finset.sum_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single (Finset.univ.filter fun i : Fin B => w i ∈ S)]
          · simp
          · intro A _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = δ' := by rw [prodProb_sum_one hQ1 B, one_mul]

/-- Deterministic ERM picker on a finite concept class `C` given two labeled datasets. -/
def pickERM {X : Type*} {m1 m2 : ℕ} (C : Finset (X → Bool))
    (u : Fin m1 → X × Bool) (v : Fin m2 → X × Bool) : X → Bool := by
  classical
  exact if h : ∃ f ∈ C, (∀ i, f (u i).1 = (u i).2) ∧ (∀ j, f (v j).1 = (v j).2)
    then Classical.choose h else fun _ => false

private lemma pickERM_spec {X : Type*} {m1 m2 : ℕ} (C : Finset (X → Bool))
    {c : X → Bool} (hcC : c ∈ C) (u : Fin m1 → X) (v : Fin m2 → X) :
    let h := pickERM C (fun i => (u i, c (u i))) (fun j => (v j, c (v j)))
    h ∈ C ∧ (∀ i, h (u i) = c (u i)) ∧ (∀ j, h (v j) = c (v j)) := by
  classical
  have hex : ∃ f ∈ C, (∀ i : Fin m1, f (u i) = c (u i)) ∧ (∀ j : Fin m2, f (v j) = c (v j)) :=
    ⟨c, hcC, fun _ => rfl, fun _ => rfl⟩
  dsimp [pickERM]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Outer error-halving phase count `L = ⌈2 log(2 / ε)⌉ + 1` satisfying `2^{-L} ≤ ε / 2`. -/
def eqOuterPhases (ε : ℝ) : ℕ := Nat.ceil (2 * Real.log (2 / ε)) + 1

/-- Inner support-shrinking step count `K = ⌈2 log(4 / ε)⌉ + 1` satisfying `2^{-K} ≤ ε / 4`. -/
def eqInnerSteps (ε : ℝ) : ℕ := Nat.ceil (2 * Real.log (4 / ε)) + 1

/-- Per-event failure probability `δ' = δ / (4 L K)`. -/
def eqStepDelta (ε δ : ℝ) : ℝ := δ / (4 * (eqOuterPhases ε : ℝ) * (eqInnerSteps ε : ℝ))

/-- Sample count `m_E` on `D |_{E ∩ S_k}` for error `1 / (4 K)`. -/
def eqSampleE (d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (32 * (eqInnerSteps ε : ℝ) *
    ((d : ℝ) * Real.log (64 * (eqInnerSteps ε : ℝ)) + Real.log (2 / eqStepDelta ε δ) + 1)) + 1

/-- Sample count `m_G` on `D |_{G ∩ S_k}` for error `1 / 2`. -/
def eqSampleG (d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (16 * ((d : ℝ) * Real.log 32 + Real.log (2 / eqStepDelta ε δ) + 1)) + 1

/-- Equivalence-query batch size `B_E` for `H` (`≥ 3 m_E + ⌈log(1/δ')⌉ + 1`). -/
def eqBatchE (d : ℕ) (ε δ : ℝ) : ℕ :=
  3 * eqSampleE d ε δ + Nat.ceil (Real.log (1 / eqStepDelta ε δ)) + 1

/-- Equivalence-query batch size `B_G` for `H_k` (`≥ 4 m_G + 2 ⌈log(1/δ')⌉ + 1`). -/
def eqBatchG (d : ℕ) (ε δ : ℝ) : ℕ :=
  4 * eqSampleG d ε δ + 2 * Nat.ceil (Real.log (1 / eqStepDelta ε δ)) + 1

/-- Total worst-case equivalence-query budget `T_E(d, ε, δ) = L * K * (B_E + B_G)`. -/
def classicalEQBudget (d : ℕ) (ε δ : ℝ) : ℕ :=
  eqOuterPhases ε * (eqInnerSteps ε * (eqBatchE d ε δ + eqBatchG d ε δ))

/-- Inner shrinking loop maintaining candidate flip region `S ⊆ X` for one error-halving phase. -/
def eqInnerLoop {X : Type*} [DecidableEq X]
    (C : Finset (X → Bool)) (H : X → Bool) (B_E B_G m_E m_G : ℕ)
    (nextPhase : (X → Bool) → EQTree X) : ℕ → Finset X → EQTree X
  | 0, S => nextPhase (fun x => if x ∈ S then !H x else H x)
  | rem + 1, S =>
    let Hk : X → Bool := fun x => if x ∈ S then !H x else H x
    buildBatch H B_E fun w =>
      if hE : m_E ≤ (Finset.univ.filter fun i : Fin B_E => (w i).1 ∈ S).card then
        let uSamp := takeAcceptedPairs S w hE
        buildBatch Hk B_G fun y =>
          if hG : m_G ≤ (Finset.univ.filter fun i : Fin B_G => (y i).1 ∈ S).card then
            let zSamp := takeAcceptedPairs S y hG
            let hk := pickERM C uSamp zSamp
            eqInnerLoop C H B_E B_G m_E m_G nextPhase rem (S.filter fun x => hk x ≠ H x)
          else
            nextPhase Hk
      else
        .output H

/-- Outer error-halving loop repeating `L` phases starting from `H₀ = const false`. -/
def eqOuterLoop {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (K B_E B_G m_E m_G : ℕ) : ℕ → (X → Bool) → EQTree X
  | 0, H => .output H
  | remL + 1, H =>
    eqInnerLoop C H B_E B_G m_E m_G
      (eqOuterLoop C K B_E B_G m_E m_G remL) K Finset.univ

/-- Explicit deterministic classical equivalence-query learner for any finite concept class `C`
of VC dimension `≤ d` (discharging Gluch–Urbanke [22] with `T_E = O((d + log(1/δ)) log⁴(1/ε))`). -/
def classicalEQLearner {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (d : ℕ) (ε δ : ℝ) : EQTree X :=
  eqOuterLoop C (eqInnerSteps ε) (eqBatchE d ε δ) (eqBatchG d ε δ)
    (eqSampleE d ε δ) (eqSampleG d ε δ) (eqOuterPhases ε) (fun _ => false)

private lemma eqInnerLoop_withinBudget {X : Type*} [DecidableEq X]
    (C : Finset (X → Bool)) (H : X → Bool) (B_E B_G m_E m_G rem bNext : ℕ)
    (nextPhase : (X → Bool) → EQTree X)
    (hnext : ∀ H', (nextPhase H').WithinBudget bNext) (S : Finset X) :
    (eqInnerLoop C H B_E B_G m_E m_G nextPhase rem S).WithinBudget
      (rem * (B_E + B_G) + bNext) := by
  induction rem generalizing S with
  | zero => simpa [eqInnerLoop] using hnext _
  | succ rem ih =>
    unfold eqInnerLoop
    rw [show (rem + 1) * (B_E + B_G) + bNext = B_E + (B_G + (rem * (B_E + B_G) + bNext)) by ring]
    refine buildBatch_withinBudget H B_E _ _ fun w => ?_
    split_ifs with hE
    · refine buildBatch_withinBudget _ B_G _ _ fun y => ?_
      split_ifs with hG
      · exact ih _
      · exact (hnext _).mono (Nat.le_add_left bNext _)
    · simp [EQTree.WithinBudget]

private lemma eqOuterLoop_withinBudget {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (K B_E B_G m_E m_G remL : ℕ) (H : X → Bool) :
    (eqOuterLoop C K B_E B_G m_E m_G remL H).WithinBudget
      (remL * (K * (B_E + B_G))) := by
  induction remL generalizing H with
  | zero => simp [eqOuterLoop, EQTree.WithinBudget]
  | succ remL ih =>
    unfold eqOuterLoop
    rw [show (remL + 1) * (K * (B_E + B_G)) = K * (B_E + B_G) + remL * (K * (B_E + B_G)) by ring]
    exact eqInnerLoop_withinBudget C H B_E B_G m_E m_G K _ _ ih Finset.univ

/-- Lower-tail acceptance count bound for `B` i.i.d. draws from `Q` hitting `S` when `Q(S) ≥ p`. -/
private lemma prodProb_accept_lt_le {X : Type*} [Fintype X] [DecidableEq X]
    {Q : X → ℝ} (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x : X, Q x = 1)
    (S : Finset X) {B m : ℕ} (hB : 0 < B) {p δ' : ℝ}
    (hp0 : 0 < p) (hδ' : 0 < δ')
    (hq_ge : p ≤ ∑ x ∈ S, Q x)
    (hB_ge : 2 * (m : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ') ≤ (B : ℝ)) :
    (∑ w : Fin B → X,
      if (Finset.univ.filter fun i : Fin B => w i ∈ S).card < m then prodProb Q B w else 0) ≤
      δ' := by
  let q : ℝ := ∑ x ∈ S, Q x
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hq_ge
  have hq1 : q ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hQ0).trans_eq hQ1
  have hlaw := prodProb_count_eq_binomPMF hQ1 B S (fun k => if k < m then (1 : ℝ) else 0)
  have hlhs :
      (∑ w : Fin B → X,
        if (Finset.univ.filter fun i : Fin B => w i ∈ S).card < m then prodProb Q B w else 0) =
      ∑ k ∈ (range (B + 1)).filter (fun k : ℕ => k < m), binomPMF B q k := by
    have h1 :
        (∑ w : Fin B → X,
          if (Finset.univ.filter fun i : Fin B => w i ∈ S).card < m then prodProb Q B w else 0) =
        ∑ w : Fin B → X, prodProb Q B w *
          (if (Finset.univ.filter fun i : Fin B => w i ∈ S).card < m then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [h1, hlaw, Finset.sum_filter (s := range (B + 1))]
    refine Finset.sum_congr rfl fun k _ => by dsimp [q]; split_ifs <;> simp
  rw [hlhs]
  have hsub :
      ∑ k ∈ (range (B + 1)).filter (fun k : ℕ => k < m), binomPMF B q k ≤
      ∑ k ∈ (range (B + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (m : ℝ)), binomPMF B q k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => binomPMF_nonneg hq0.le hq1 k
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hr, hlt⟩
    exact Finset.mem_filter.mpr ⟨hr, Nat.cast_le.mpr hlt.le⟩
  refine hsub.trans ?_
  by_cases hδ1 : δ' ≤ 1
  · have hB_q : 2 * (m : ℝ) / q + (1 / (2 * q ^ 2)) * Real.log (1 / δ') ≤ (B : ℝ) := by
      have h1 : 2 * (m : ℝ) / q ≤ 2 * (m : ℝ) / p :=
        div_le_div_of_nonneg_left (by positivity) hp0 hq_ge
      have hlog0 : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ').mpr hδ1)
      have h2 : (1 / (2 * q ^ 2)) * Real.log (1 / δ') ≤ (1 / (2 * p ^ 2)) * Real.log (1 / δ') := by
        refine mul_le_mul_of_nonneg_right ?_ hlog0
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    exact lemma4_5_feasible_query_budget hB hq0 hq1 (Nat.cast_nonneg m) hδ' hB_q
  · push Not at hδ1
    calc ∑ k ∈ (range (B + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (m : ℝ)), binomPMF B q k
        ≤ ∑ k ∈ range (B + 1), binomPMF B q k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => binomPMF_nonneg hq0.le hq1 k
      _ = 1 := binomPMF_sum_one B q
      _ ≤ δ' := hδ1.le

/-- Core phase-shrinking invariant for `eqInnerLoop`:
starting from any `H` with `p = d_D(H, c) > 0` and any `S` with `D(E \ S) ≤ ((K - rem) / (4K)) p`
and `D(G ∩ S) ≤ 2^{-(K - rem)}`, running the remaining `rem` inner steps incurs at most
`4 * rem * δ'` additional failure probability over the worst-case failure of `nextPhase` on
hypotheses `H'` with `d_D(H', c) ≤ p / 2 + ε / 4`. -/
private lemma eqInnerLoop_failProb_le {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) {d : ℕ} (hvc : (conceptClassSets C).vcDim ≤ d)
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    {c : X → Bool} (hcC : c ∈ C) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (H : X → Bool) (nextPhase : (X → Bool) → EQTree X)
    {baseFail : ℝ} (hbase0 : 0 ≤ baseFail)
    (hnext : ∀ H' : X → Bool, disagreeDist D H' c ≤ disagreeDist D H c / 2 + ε / 4 →
      eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (nextPhase H') ≤ baseFail)
    (rem : ℕ) (hrem : rem ≤ eqInnerSteps ε) (S : Finset X)
    (hE_loss : (∑ x : X, if H x ≠ c x ∧ x ∉ S then D x else 0) ≤
      ((eqInnerSteps ε - rem : ℕ) : ℝ) / (4 * (eqInnerSteps ε : ℝ)) * disagreeDist D H c)
    (hG_mass : (∑ x : X, if H x = c x ∧ x ∈ S then D x else 0) ≤
      (2 : ℝ) ^ (-(eqInnerSteps ε - rem : ℤ))) :
    eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
      (eqInnerLoop C H (eqBatchE d ε δ) (eqBatchG d ε δ) (eqSampleE d ε δ) (eqSampleG d ε δ)
        nextPhase rem S) ≤
      baseFail + 4 * (rem : ℝ) * eqStepDelta ε δ := by
  classical
  let K := eqInnerSteps ε
  let δ' := eqStepDelta ε δ
  let mE := eqSampleE d ε δ
  let mG := eqSampleG d ε δ
  let BE := eqBatchE d ε δ
  let BG := eqBatchG d ε δ
  have hK_pos : 0 < K := Nat.succ_pos _
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hL_pos : 0 < eqOuterPhases ε := Nat.succ_pos _
  have hδ'_pos : 0 < δ' := by dsimp [δ', eqStepDelta]; positivity
  have hδ'_le1 : δ' ≤ 1 := by
    dsimp [δ', eqStepDelta]
    have hden : (1 : ℝ) ≤ 4 * (eqOuterPhases ε : ℝ) * (K : ℝ) := by
      have h1 : (1 : ℝ) ≤ (eqOuterPhases ε : ℝ) := Nat.one_le_cast.mpr hL_pos
      have h2 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
      nlinarith
    exact (div_le_one (by positivity)).mpr (hδ1.trans hden)
  have hmE_pos : 0 < mE := Nat.succ_pos _
  have hmG_pos : 0 < mG := Nat.succ_pos _
  have hBE_pos : 0 < BE := Nat.succ_pos _
  have hBG_pos : 0 < BG := Nat.succ_pos _
  -- Helper: `2^{-K} ≤ ε / 4`
  have h2K : (2 : ℝ) ^ (-(K : ℤ)) ≤ ε / 4 := by
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hK_ge : 2 * Real.log (4 / ε) ≤ (K : ℝ) := by
      dsimp [K, eqInnerSteps]
      have := Nat.le_ceil (2 * Real.log (4 / ε))
      push_cast; linarith
    have hlog4ε : 0 ≤ Real.log (4 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
    have hpow : (2 : ℝ) ^ (-(K : ℤ)) = Real.exp (-(K : ℝ) * Real.log 2) := by
      rw [_root_.zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_neg]
      congr 1; ring
    rw [hpow]
    have harg : -(K : ℝ) * Real.log 2 ≤ Real.log (ε / 4) := by
      have hinv : Real.log (ε / 4) = -Real.log (4 / ε) := by
        rw [← Real.log_inv]; congr 1; field_simp [hε0.ne']
      rw [hinv]
      nlinarith
    calc Real.exp (-(K : ℝ) * Real.log 2)
        ≤ Real.exp (Real.log (ε / 4)) := Real.exp_le_exp.mpr harg
      _ = ε / 4 := Real.exp_log (by positivity)
  -- Helper: `d_D(Hk, c) = D(E \ S) + D(G ∩ S)` for any `S`
  have herr_Hk (T : Finset X) :
      disagreeDist D (fun x => if x ∈ T then !H x else H x) c =
        (∑ x : X, if H x ≠ c x ∧ x ∉ T then D x else 0) +
        (∑ x : X, if H x = c x ∧ x ∈ T then D x else 0) := by
    unfold disagreeDist
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxT : x ∈ T <;> cases hH : H x <;> cases c x <;> simp [hxT, hH]
  induction rem generalizing S with
  | zero =>
    dsimp [eqInnerLoop]
    have herr_le : disagreeDist D (fun x => if x ∈ S then !H x else H x) c ≤
        disagreeDist D H c / 2 + ε / 4 := by
      rw [herr_Hk S]
      simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at hE_loss hG_mass
      have hK_div : (K : ℝ) / (4 * (K : ℝ)) = 1 / 4 := by field_simp [hKR.ne']
      rw [hK_div] at hE_loss
      have hp0 : 0 ≤ disagreeDist D H c :=
        Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD0 x; exact le_rfl]
      linarith
    simpa using hnext _ herr_le
  | succ rem ih =>
    let Hk : X → Bool := fun x => if x ∈ S then !H x else H x
    by_cases hp0 : disagreeDist D H c = 0
    · -- Ideal oracle replies YES immediately on the first query to `H`
      dsimp only [eqInnerLoop]
      rw [buildBatch_eqFailProb_zero D c _ H hBE_pos _ hp0 (by linarith)]
      have : 0 ≤ 4 * ((rem + 1 : ℕ) : ℝ) * δ' := by positivity
      linarith
    · have hp_pos : 0 < disagreeDist D H c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD0 x; exact le_rfl])
          (Ne.symm hp0)
      -- Setup `Q_E = condDist D c H`
      let QE : X → ℝ := condDist D c H
      have hQE0 : ∀ x, 0 ≤ QE x := condDist_nonneg hD0 c H
      have hQE1 : ∑ x : X, QE x = 1 := condDist_sum_one c H hp0
      have hE_split :
          (∑ x : X, if H x ≠ c x ∧ x ∈ S then D x else 0) +
          (∑ x : X, if H x ≠ c x ∧ x ∉ S then D x else 0) = disagreeDist D H c := by
        unfold disagreeDist
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
      have hQE_S : ∑ x ∈ S, QE x = (∑ x : X, if H x ≠ c x ∧ x ∈ S then D x else 0) / disagreeDist D H c := by
        dsimp [QE, condDist]
        rw [Finset.sum_div]
        calc ∑ x ∈ S, (if H x ≠ c x then D x / disagreeDist D H c else 0)
            = ∑ x : X, if x ∈ S then (if H x ≠ c x then D x / disagreeDist D H c else 0) else 0 := by
              rw [← Finset.sum_filter (s := Finset.univ), Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ x : X, (if H x ≠ c x ∧ x ∈ S then D x else 0) / disagreeDist D H c := by
              refine Finset.sum_congr rfl fun x _ => by
                by_cases hx : x ∈ S <;> by_cases hne : H x ≠ c x <;> simp [hx, hne]
      have hE_loss_le_quarter : (∑ x : X, if H x ≠ c x ∧ x ∉ S then D x else 0) ≤
          disagreeDist D H c / 4 := by
        have hfrac : ((K - (rem + 1) : ℕ) : ℝ) / (4 * (K : ℝ)) ≤ 1 / 4 := by
          have hsub : ((K - (rem + 1) : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        exact hE_loss.trans (by nlinarith)
      have hQE_ge : (3 : ℝ) / 4 ≤ ∑ x ∈ S, QE x := by
        rw [hQE_S, le_div_iff₀ hp_pos]
        linarith
      -- Batch E acceptance failure ≤ δ'
      have hBE_ge : 2 * (mE : ℝ) / ((3 : ℝ) / 4) +
          (1 / (2 * ((3 : ℝ) / 4) ^ 2)) * Real.log (1 / δ') ≤ (BE : ℝ) := by
        dsimp [BE, eqBatchE]
        have hlog0 : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ'_pos).mpr hδ'_le1)
        have hceil := Nat.le_ceil (Real.log (1 / δ'))
        push_cast
        nlinarith
      have hfail_E_acc :
          (∑ w : Fin BE → X,
            if (Finset.univ.filter fun i : Fin BE => w i ∈ S).card < mE then prodProb QE BE w else 0) ≤
          δ' := prodProb_accept_lt_le hQE0 hQE1 S hBE_pos (by norm_num) hδ'_pos hQE_ge hBE_ge
      -- Batch E ERM failure ≤ δ'
      let BadE (u : Fin mE → X) : Prop :=
        ∃ h ∈ C, (∀ i : Fin mE, h (u i) = c (u i)) ∧
          (1 / (4 * (K : ℝ))) <
            disagreeDist (fun x => if x ∈ S then QE x / (∑ y ∈ S, QE y) else 0) h c
      have hfail_E_erm :
          (∑ w : Fin BE → X,
            if hE : mE ≤ (Finset.univ.filter fun i : Fin BE => w i ∈ S).card then
              if BadE (takeAccepted S w hE) then prodProb QE BE w else 0
            else 0) ≤ δ' := by
        refine prodProb_filter_take_bad_le hQE0 hQE1 S hmE_pos BadE hδ'_pos.le fun hq_pos => ?_
        have hQS0 (x : X) : 0 ≤ (if x ∈ S then QE x / (∑ y ∈ S, QE y) else 0) := by
          split_ifs
          · exact div_nonneg (hQE0 x) hq_pos.le
          · exact le_rfl
        have hQS1 : ∑ x : X, (if x ∈ S then QE x / (∑ y ∈ S, QE y) else 0) = 1 := by
          have : (∑ x : X, if x ∈ S then QE x / (∑ y ∈ S, QE y) else 0) =
              (∑ x ∈ S, QE x) / (∑ y ∈ S, QE y) := by
            rw [Finset.sum_div, ← Finset.sum_filter]; simp
          rw [this, div_self hq_pos.ne']
        have hmE_ge : (8 / (1 / (4 * (K : ℝ)))) *
            ((d : ℝ) * Real.log (16 / (1 / (4 * (K : ℝ)))) + Real.log (2 / δ') + 1) ≤ (mE : ℝ) := by
          have h1 : 8 / (1 / (4 * (K : ℝ))) = 32 * (K : ℝ) := by field_simp [hKR.ne']; ring
          have h2 : 16 / (1 / (4 * (K : ℝ))) = 64 * (K : ℝ) := by field_simp [hKR.ne']; ring
          rw [h1, h2]
          dsimp [mE, eqSampleE]
          have := Nat.le_ceil (32 * (K : ℝ) *
            ((d : ℝ) * Real.log (64 * (K : ℝ)) + Real.log (2 / δ') + 1))
          push_cast; linarith
        have hα1 : 1 / (4 * (K : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
          linarith
        exact vc_realizable_erm_bound C hvc hQS0 hQS1 c (by positivity) hα1 hδ'_pos hδ'_le1 hmE_ge
      -- Bound the continuation after Batch E for any "good" `w` (accepted ≥ mE and ¬BadE)
      let innerCont (w : Fin BE → X) : EQTree X :=
        if hE : mE ≤ (Finset.univ.filter fun i : Fin BE => w i ∈ S).card then
          let uSamp := takeAcceptedPairs S (fun i => (w i, c (w i))) hE
          buildBatch Hk BG fun y =>
            if hG : mG ≤ (Finset.univ.filter fun i : Fin BG => (y i).1 ∈ S).card then
              let zSamp := takeAcceptedPairs S y hG
              let hk := pickERM C uSamp zSamp
              eqInnerLoop C H BE BG mE mG nextPhase rem (S.filter fun x => hk x ≠ H x)
            else
              nextPhase Hk
        else .output H
      have hgood_w (w : Fin BE → X)
          (hE : mE ≤ (Finset.univ.filter fun i : Fin BE => w i ∈ S).card)
          (hnotBadE : ¬BadE (takeAccepted S w hE)) :
          eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (innerCont w) ≤
            baseFail + 4 * (rem : ℝ) * δ' + 2 * δ' := by
        dsimp only [innerCont]
        rw [dite_eq_left hE]
        by_cases hHk0 : disagreeDist D Hk c = 0
        · rw [buildBatch_eqFailProb_zero D c _ Hk hBG_pos _ hHk0 (by linarith)]
          have : 0 ≤ 4 * (rem : ℝ) * δ' + 2 * δ' := by positivity
          linarith
        · have hHk_pos : 0 < disagreeDist D Hk c :=
            lt_of_le_of_ne (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD0 x; exact le_rfl])
              (Ne.symm hHk0)
          rw [buildBatch_eqFailProb_pos D c _ Hk BG _ hHk0]
          let QG : X → ℝ := condDist D c Hk
          have hQG0 : ∀ x, 0 ≤ QG x := condDist_nonneg hD0 c Hk
          have hQG1 : ∑ x : X, QG x = 1 := condDist_sum_one c Hk hHk0
          have hHk_at (x : X) (hx : x ∈ S) : Hk x = !H x := by simp [Hk, hx]
          have hQG_S : ∑ x ∈ S, QG x =
              (∑ x : X, if H x = c x ∧ x ∈ S then D x else 0) / disagreeDist D Hk c := by
            rw [Finset.sum_div]
            calc ∑ x ∈ S, QG x
                = ∑ x : X, if x ∈ S then QG x else 0 := by
                  rw [← Finset.sum_filter (s := Finset.univ), Finset.filter_mem_eq_inter, Finset.univ_inter]
              _ = ∑ x : X, (if H x = c x ∧ x ∈ S then D x else 0) / disagreeDist D Hk c := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hx : x ∈ S
                  · simp only [hx, and_true, ↓reduceIte, QG, condDist, hHk_at x hx]
                    cases H x <;> cases c x <;> simp
                  · simp [hx]
          -- Batch G ERM failure ≤ δ'
          let BadG (z : Fin mG → X) : Prop :=
            ∃ h ∈ C, (∀ j : Fin mG, h (z j) = c (z j)) ∧
              (1 : ℝ) / 2 <
                disagreeDist (fun x => if x ∈ S then QG x / (∑ y ∈ S, QG y) else 0) h c
          have hfail_G_erm :
              (∑ y : Fin BG → X,
                if hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card then
                  if BadG (takeAccepted S y hG) then prodProb QG BG y else 0
                else 0) ≤ δ' := by
            refine prodProb_filter_take_bad_le hQG0 hQG1 S hmG_pos BadG hδ'_pos.le fun hq_pos => ?_
            have hQS0 (x : X) : 0 ≤ (if x ∈ S then QG x / (∑ y ∈ S, QG y) else 0) := by
              split_ifs
              · exact div_nonneg (hQG0 x) hq_pos.le
              · exact le_rfl
            have hQS1 : ∑ x : X, (if x ∈ S then QG x / (∑ y ∈ S, QG y) else 0) = 1 := by
              have : (∑ x : X, if x ∈ S then QG x / (∑ y ∈ S, QG y) else 0) =
                  (∑ x ∈ S, QG x) / (∑ y ∈ S, QG y) := by
                rw [Finset.sum_div, ← Finset.sum_filter]; simp
              rw [this, div_self hq_pos.ne']
            have hmG_ge : (8 / ((1 : ℝ) / 2)) *
                ((d : ℝ) * Real.log (16 / ((1 : ℝ) / 2)) + Real.log (2 / δ') + 1) ≤ (mG : ℝ) := by
              have h1 : (8 : ℝ) / ((1 : ℝ) / 2) = 16 := by norm_num
              have h2 : (16 : ℝ) / ((1 : ℝ) / 2) = 32 := by norm_num
              rw [h1, h2]
              dsimp [mG, eqSampleG]
              have := Nat.le_ceil (16 * ((d : ℝ) * Real.log 32 + Real.log (2 / δ') + 1))
              push_cast; linarith
            exact vc_realizable_erm_bound C hvc hQS0 hQS1 c (by norm_num) (by norm_num)
              hδ'_pos hδ'_le1 hmG_ge
          -- Helper: on any good `y` (accepted ≥ mG and ¬BadG), `pickERM` satisfies both invariants for `rem`!
          have hgood_y (y : Fin BG → X)
              (hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card)
              (hnotBadG : ¬BadG (takeAccepted S y hG))
              (hQG_S_pos : 0 < ∑ x ∈ S, QG x) :
              let hk := pickERM C
                (takeAcceptedPairs S (fun i => (w i, c (w i))) hE)
                (takeAcceptedPairs S (fun i => (y i, c (y i))) hG)
              eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
                (eqInnerLoop C H BE BG mE mG nextPhase rem (S.filter fun x => hk x ≠ H x)) ≤
                baseFail + 4 * (rem : ℝ) * δ' := by
            intro hk
            have hspec := pickERM_spec C hcC (takeAccepted S w hE) (takeAccepted S y hG)
            have hhkC : hk ∈ C := hspec.1
            have hhkE : ∀ j, hk (takeAccepted S w hE j) = c (takeAccepted S w hE j) := hspec.2.1
            have hhkG : ∀ j, hk (takeAccepted S y hG j) = c (takeAccepted S y hG j) := hspec.2.2
            have hErrE : disagreeDist (fun x => if x ∈ S then QE x / (∑ z ∈ S, QE z) else 0) hk c ≤
                1 / (4 * (K : ℝ)) := by
              by_contra hgt; push Not at hgt
              exact hnotBadE ⟨hk, hhkC, hhkE, hgt⟩
            have hErrG : disagreeDist (fun x => if x ∈ S then QG x / (∑ z ∈ S, QG z) else 0) hk c ≤
                1 / 2 := by
              by_contra hgt; push Not at hgt
              exact hnotBadG ⟨hk, hhkC, hhkG, hgt⟩
            -- Invariant 1 for `S' = S.filter (fun x => hk x ≠ H x)`
            have hnewE :
                (∑ x : X, if H x ≠ c x ∧ x ∉ S.filter (fun x => hk x ≠ H x) then D x else 0) ≤
                  ((K - rem : ℕ) : ℝ) / (4 * (K : ℝ)) * disagreeDist D H c := by
              have hsplit_new :
                  (∑ x : X, if H x ≠ c x ∧ x ∉ S.filter (fun x => hk x ≠ H x) then D x else 0) =
                  (∑ x : X, if H x ≠ c x ∧ x ∉ S then D x else 0) +
                  (∑ x : X, if H x ≠ c x ∧ x ∈ S ∧ hk x ≠ c x then D x else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hxS : x ∈ S <;> cases hH : H x <;> cases c x <;> cases hhk : hk x <;>
                  simp [hxS, hH, hhk]
              have hstep_E :
                  (∑ x : X, if H x ≠ c x ∧ x ∈ S ∧ hk x ≠ c x then D x else 0) ≤
                    (1 / (4 * (K : ℝ))) * disagreeDist D H c := by
                have hqE_pos : 0 < ∑ z ∈ S, QE z := by linarith
                have hqE_le1 : ∑ z ∈ S, QE z ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hQE0).trans_eq hQE1
                have heq_E :
                    disagreeDist (fun x => if x ∈ S then QE x / (∑ z ∈ S, QE z) else 0) hk c *
                      ((∑ z ∈ S, QE z) * disagreeDist D H c) =
                    ∑ x : X, if H x ≠ c x ∧ x ∈ S ∧ hk x ≠ c x then D x else 0 := by
                  change (∑ x : X, if hk x ≠ c x then
                      (if x ∈ S then QE x / (∑ z ∈ S, QE z) else 0) else 0) *
                      ((∑ z ∈ S, QE z) * disagreeDist D H c) = _
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hxS : x ∈ S
                  · by_cases hne : H x ≠ c x
                    · by_cases hhk : hk x ≠ c x
                      · have hQEx : QE x = D x / disagreeDist D H c := by simp [QE, condDist, hne]
                        rw [ite_eq_left hhk, ite_eq_left hxS, ite_eq_left ⟨hne, hxS, hhk⟩, hQEx]
                        field_simp [hqE_pos.ne', hp_pos.ne']
                      · simp [hxS, hne, hhk]
                    · have hQEx : QE x = 0 := by simp [QE, condDist, hne]
                      by_cases hhk : hk x ≠ c x <;> simp [hxS, hne, hhk, hQEx]
                  · simp [hxS]
                have hmul := mul_le_mul_of_nonneg_right hErrE (mul_nonneg hqE_pos.le hp_pos.le)
                rw [heq_E] at hmul
                have h1 : (1 / (4 * (K : ℝ))) * ((∑ z ∈ S, QE z) * disagreeDist D H c) ≤
                    (1 / (4 * (K : ℝ))) * disagreeDist D H c := by
                  have hpos : 0 ≤ (1 / (4 * (K : ℝ))) * disagreeDist D H c := by positivity
                  nlinarith only [hqE_le1, hpos]
                exact hmul.trans h1
              rw [hsplit_new]
              have hsub_eq : ((K - rem : ℕ) : ℝ) = ((K - (rem + 1) : ℕ) : ℝ) + 1 := by
                have : K - rem = K - (rem + 1) + 1 := by omega
                rw [this]; push_cast; ring
              have hsum_frac :
                  ((K - (rem + 1) : ℕ) : ℝ) / (4 * (K : ℝ)) * disagreeDist D H c +
                    (1 / (4 * (K : ℝ))) * disagreeDist D H c =
                  ((K - rem : ℕ) : ℝ) / (4 * (K : ℝ)) * disagreeDist D H c := by
                rw [hsub_eq]; ring
              linarith only [hE_loss, hstep_E, hsum_frac]
            -- Invariant 2 for `S' = S.filter (fun x => hk x ≠ H x)`
            have hnewG :
                (∑ x : X, if H x = c x ∧ x ∈ S.filter (fun x => hk x ≠ H x) then D x else 0) ≤
                  (2 : ℝ) ^ (-(K - rem : ℤ)) := by
              have heq_G :
                  disagreeDist (fun x => if x ∈ S then QG x / (∑ z ∈ S, QG z) else 0) hk c *
                    ((∑ z ∈ S, QG z) * disagreeDist D Hk c) =
                  ∑ x : X, if H x = c x ∧ x ∈ S.filter (fun x => hk x ≠ H x) then D x else 0 := by
                change (∑ x : X, if hk x ≠ c x then
                    (if x ∈ S then QG x / (∑ z ∈ S, QG z) else 0) else 0) *
                    ((∑ z ∈ S, QG z) * disagreeDist D Hk c) = _
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hxS : x ∈ S
                · have hQGx : QG x = if H x = c x then D x / disagreeDist D Hk c else 0 := by
                    dsimp only [QG, condDist]
                    rw [hHk_at x hxS]
                    cases H x <;> cases c x <;> simp
                  simp only [hxS, ↓reduceIte, Finset.mem_filter, true_and]
                  rw [hQGx]
                  cases hH : H x <;> cases hc : c x <;> cases hhk : hk x <;> simp
                  · field_simp [hQG_S_pos.ne', hHk_pos.ne']
                  · field_simp [hQG_S_pos.ne', hHk_pos.ne']
                · simp [hxS]
              have hmass_eq : (∑ z ∈ S, QG z) * disagreeDist D Hk c =
                  ∑ x : X, if H x = c x ∧ x ∈ S then D x else 0 := by
                rw [hQG_S, div_mul_cancel₀ _ hHk_pos.ne']
              have hmul := mul_le_mul_of_nonneg_right hErrG
                (mul_nonneg hQG_S_pos.le hHk_pos.le)
              rw [heq_G, hmass_eq] at hmul
              have hpow_step : (1 : ℝ) / 2 * (2 : ℝ) ^ (-(K - (rem + 1) : ℤ)) =
                  (2 : ℝ) ^ (-(K - rem : ℤ)) := by
                have hexp : -(K - rem : ℤ) = -(K - (rem + 1) : ℤ) - 1 := by omega
                rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
                ring
              calc ∑ x : X, (if H x = c x ∧ x ∈ S.filter (fun x => hk x ≠ H x) then D x else 0)
                  ≤ (1 / 2) * ∑ x : X, if H x = c x ∧ x ∈ S then D x else 0 := hmul
                _ ≤ (1 / 2) * (2 : ℝ) ^ (-(K - (rem + 1) : ℤ)) :=
                    mul_le_mul_of_nonneg_left hG_mass (by norm_num)
                _ = (2 : ℝ) ^ (-(K - rem : ℤ)) := hpow_step
            exact ih (Nat.le_of_succ_le hrem) _ hnewE hnewG
          -- Now split on `q_G = ∑ x ∈ S, QG x ≥ 1/2` vs `< 1/2`!
          dsimp only
          by_cases hqG_half : (1 : ℝ) / 2 ≤ ∑ x ∈ S, QG x
          · -- Case 1: `q_G ≥ 1/2`, so early-stop probability `Pr[N_G < m_G] ≤ δ'`!
            have hBG_ge : 2 * (mG : ℝ) / ((1 : ℝ) / 2) +
                (1 / (2 * ((1 : ℝ) / 2) ^ 2)) * Real.log (1 / δ') ≤ (BG : ℝ) := by
              dsimp [BG, eqBatchG]
              have hlog0 : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ'_pos).mpr hδ'_le1)
              have hceil := Nat.le_ceil (Real.log (1 / δ'))
              push_cast
              linarith only [hlog0, hceil]
            have hfail_G_acc :
                (∑ y : Fin BG → X,
                  if (Finset.univ.filter fun i : Fin BG => y i ∈ S).card < mG
                  then prodProb QG BG y else 0) ≤ δ' :=
              prodProb_accept_lt_le hQG0 hQG1 S hBG_pos (by norm_num)
                hδ'_pos hqG_half hBG_ge
            have hterm_y (y : Fin BG → X) :
                prodProb QG BG y *
                  eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
                    (if hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card then
                      let zSamp := takeAcceptedPairs S (fun i => (y i, c (y i))) hG
                      let hk := pickERM C (takeAcceptedPairs S (fun i => (w i, c (w i))) hE) zSamp
                      eqInnerLoop C H BE BG mE mG nextPhase rem (S.filter fun x => hk x ≠ H x)
                     else nextPhase Hk) ≤
                (if (Finset.univ.filter fun i : Fin BG => y i ∈ S).card < mG
                 then prodProb QG BG y else 0) +
                (if hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card then
                   if BadG (takeAccepted S y hG) then prodProb QG BG y else 0
                 else 0) +
                prodProb QG BG y * (baseFail + 4 * (rem : ℝ) * δ') := by
              have hpy0 : 0 ≤ prodProb QG BG y := prodProb_nonneg hQG0 BG y
              have hrem0 : 0 ≤ baseFail + 4 * (rem : ℝ) * δ' := by positivity
              by_cases hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card
              · rw [dite_eq_left hG, dite_eq_left hG]
                have hnotlt : ¬(Finset.univ.filter fun i : Fin BG => y i ∈ S).card < mG :=
                  not_lt.mpr hG
                rw [ite_eq_right hnotlt, zero_add]
                by_cases hbg : BadG (takeAccepted S y hG)
                · rw [ite_eq_left hbg]
                  have hle1 := eqFailProb_le_one hD0 c (fun h => disagreeDist D h c ≤ ε)
                    (eqInnerLoop C H BE BG mE mG nextPhase rem (S.filter fun x =>
                      pickERM C (takeAcceptedPairs S (fun i => (w i, c (w i))) hE)
                        (takeAcceptedPairs S (fun i => (y i, c (y i))) hG) x ≠ H x))
                  nlinarith only [hle1, hpy0, hrem0]
                · rw [ite_eq_right hbg, zero_add]
                  exact mul_le_mul_of_nonneg_left
                    (hgood_y y hG hbg (by linarith only [hqG_half])) hpy0
              · rw [dite_eq_right hG, dite_eq_right hG]
                have hlt : (Finset.univ.filter fun i : Fin BG => y i ∈ S).card < mG :=
                  lt_of_not_ge hG
                rw [ite_eq_left hlt, add_zero]
                have hle1 := eqFailProb_le_one hD0 c (fun h => disagreeDist D h c ≤ ε) (nextPhase Hk)
                nlinarith only [hle1, hpy0, hrem0]
            have hsum_y := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin BG → X)))
              fun y _ => hterm_y y
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              prodProb_sum_one hQG1 BG, one_mul] at hsum_y
            exact hsum_y.trans (by linarith only [hfail_G_acc, hfail_G_erm])
          · -- Case 2: `q_G < 1/2`, so `D(G ∩ S) < D(E \ S) ≤ p / 4` and `Hk` ALREADY satisfies `d_D(Hk, c) ≤ p/2`!
            push Not at hqG_half
            have hHk_good : disagreeDist D Hk c ≤ disagreeDist D H c / 2 + ε / 4 := by
              rw [herr_Hk S]
              have hG_lt : (∑ x : X, if H x = c x ∧ x ∈ S then D x else 0) <
                  disagreeDist D Hk c / 2 := by
                rw [hQG_S, div_lt_iff₀ hHk_pos] at hqG_half
                linarith only [hqG_half]
              rw [herr_Hk S] at hG_lt
              linarith only [hG_lt, hE_loss_le_quarter, hε0]
            have hnext_Hk := hnext Hk hHk_good
            have hterm_y (y : Fin BG → X) :
                prodProb QG BG y *
                  eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
                    (if hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card then
                      let zSamp := takeAcceptedPairs S (fun i => (y i, c (y i))) hG
                      let hk := pickERM C (takeAcceptedPairs S (fun i => (w i, c (w i))) hE) zSamp
                      eqInnerLoop C H BE BG mE mG nextPhase rem (S.filter fun x => hk x ≠ H x)
                     else nextPhase Hk) ≤
                (if hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card then
                   if BadG (takeAccepted S y hG) then prodProb QG BG y else 0
                 else 0) +
                prodProb QG BG y * (baseFail + 4 * (rem : ℝ) * δ') := by
              have hpy0 : 0 ≤ prodProb QG BG y := prodProb_nonneg hQG0 BG y
              have hrem0 : 0 ≤ baseFail + 4 * (rem : ℝ) * δ' := by positivity
              by_cases hG : mG ≤ (Finset.univ.filter fun i : Fin BG => y i ∈ S).card
              · rw [dite_eq_left hG, dite_eq_left hG]
                by_cases hq0 : ∑ x ∈ S, QG x = 0
                · -- Impossible for positive-probability `y`: `prodProb QG BG y = 0`!
                  have hne : (Finset.univ.filter fun i : Fin BG => y i ∈ S).Nonempty :=
                    Finset.card_pos.mp (lt_of_lt_of_le hmG_pos hG)
                  obtain ⟨i0, hi0⟩ := hne
                  have hyS : y i0 ∈ S := (Finset.mem_filter.mp hi0).2
                  have hQz : QG (y i0) = 0 :=
                    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hQG0 x)).mp hq0 (y i0) hyS
                  have hpz : prodProb QG BG y = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) hQz
                  rw [hpz, zero_mul, zero_mul, add_zero]
                  split_ifs <;> rfl
                · have hq_pos : 0 < ∑ x ∈ S, QG x :=
                    lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hQG0 x) (Ne.symm hq0)
                  by_cases hbg : BadG (takeAccepted S y hG)
                  · rw [ite_eq_left hbg]
                    have hle1 := eqFailProb_le_one hD0 c (fun h => disagreeDist D h c ≤ ε)
                      (eqInnerLoop C H BE BG mE mG nextPhase rem (S.filter fun x =>
                        pickERM C (takeAcceptedPairs S (fun i => (w i, c (w i))) hE)
                          (takeAcceptedPairs S (fun i => (y i, c (y i))) hG) x ≠ H x))
                    nlinarith only [hle1, hpy0, hrem0]
                  · rw [ite_eq_right hbg, zero_add]
                    exact mul_le_mul_of_nonneg_left (hgood_y y hG hbg hq_pos) hpy0
              · rw [dite_eq_right hG, dite_eq_right hG, zero_add]
                refine mul_le_mul_of_nonneg_left ?_ hpy0
                have h4 : 0 ≤ 4 * (rem : ℝ) * δ' := by positivity
                linarith only [hnext_Hk, h4]
            have hsum_y := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin BG → X)))
              fun y _ => hterm_y y
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, prodProb_sum_one hQG1 BG, one_mul] at hsum_y
            exact hsum_y.trans (by linarith only [hfail_G_erm, hδ'_pos])
      -- Finally integrate over Batch E (`w : Fin BE → X`)
      dsimp only [eqInnerLoop]
      rw [buildBatch_eqFailProb_pos D c _ H BE _ hp0]
      dsimp only
      have hterm_w (w : Fin BE → X) :
          prodProb QE BE w *
            eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (innerCont w) ≤
          (if (Finset.univ.filter fun i : Fin BE => w i ∈ S).card < mE
           then prodProb QE BE w else 0) +
          (if hE : mE ≤ (Finset.univ.filter fun i : Fin BE => w i ∈ S).card then
             if BadE (takeAccepted S w hE) then prodProb QE BE w else 0
           else 0) +
          prodProb QE BE w * (baseFail + 4 * (rem : ℝ) * δ' + 2 * δ') := by
        have hpw0 : 0 ≤ prodProb QE BE w := prodProb_nonneg hQE0 BE w
        have hrem0 : 0 ≤ baseFail + 4 * (rem : ℝ) * δ' + 2 * δ' := by positivity
        by_cases hE : mE ≤ (Finset.univ.filter fun i : Fin BE => w i ∈ S).card
        · have hnotlt : ¬(Finset.univ.filter fun i : Fin BE => w i ∈ S).card < mE := not_lt.mpr hE
          rw [ite_eq_right hnotlt, zero_add, dite_eq_left hE]
          by_cases hbe : BadE (takeAccepted S w hE)
          · rw [ite_eq_left hbe]
            have hle1 := eqFailProb_le_one hD0 c (fun h => disagreeDist D h c ≤ ε) (innerCont w)
            nlinarith only [hle1, hpw0, hrem0]
          · rw [ite_eq_right hbe, zero_add]
            exact mul_le_mul_of_nonneg_left (hgood_w w hE hbe) hpw0
        · have hlt : (Finset.univ.filter fun i : Fin BE => w i ∈ S).card < mE := lt_of_not_ge hE
          rw [ite_eq_left hlt, dite_eq_right hE, add_zero]
          have hle1 := eqFailProb_le_one hD0 c (fun h => disagreeDist D h c ≤ ε) (innerCont w)
          nlinarith only [hle1, hpw0, hrem0]
      have hsum_w := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin BE → X)))
        fun w _ => hterm_w w
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        prodProb_sum_one hQE1 BE, one_mul] at hsum_w
      have hfin_arith :
          δ' + δ' + (baseFail + 4 * (rem : ℝ) * δ' + 2 * δ') =
            baseFail + 4 * ((rem + 1 : ℕ) : ℝ) * δ' := by push_cast; ring
      exact hsum_w.trans (by linarith only [hfail_E_acc, hfail_E_erm, hfin_arith])

/-- **Classical Equivalence-Query Learner Guarantee (discharging Gluch–Urbanke [22], `c005`)**:
For any finite concept class `C` of VC dimension `≤ d`, any `0 < ε ≤ 1`, `0 < δ ≤ 1`, any
probability distribution `D` on `X`, and any target concept `c ∈ C`, `classicalEQLearner C d ε δ`
uses at most `classicalEQBudget d ε δ` ideal equivalence queries and outputs an `ε`-approximately
correct hypothesis with probability at least `1 - δ`. -/
theorem classicalEQLearner_guarantee {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) {d : ℕ} (hvc : (conceptClassSets C).vcDim ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x : X, D x = 1)
    {c : X → Bool} (hcC : c ∈ C) :
    (classicalEQLearner C d ε δ).WithinBudget (classicalEQBudget d ε δ) ∧
    1 - δ ≤ eqSuccessProb D c (fun h => disagreeDist D h c ≤ ε) (classicalEQLearner C d ε δ) := by
  classical
  refine ⟨eqOuterLoop_withinBudget C _ _ _ _ _ _ _, ?_⟩
  have hcomp := eqSuccessProb_add_eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
    (classicalEQLearner C d ε δ)
  suffices hfail : eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
      (classicalEQLearner C d ε δ) ≤ δ by linarith
  let L := eqOuterPhases ε
  let K := eqInnerSteps ε
  let δ' := eqStepDelta ε δ
  have hL_pos : 0 < L := Nat.succ_pos _
  have hK_pos : 0 < K := Nat.succ_pos _
  have hδ'_pos : 0 < δ' := by dsimp [δ', eqStepDelta]; positivity
  -- Helper: `2^{-L} ≤ ε / 2`
  have h2L : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε / 2 := by
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL_ge : 2 * Real.log (2 / ε) ≤ (L : ℝ) := by
      dsimp [L, eqOuterPhases]
      have := Nat.le_ceil (2 * Real.log (2 / ε))
      push_cast; linarith
    have hlog2ε : 0 ≤ Real.log (2 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
    have hpow : (2 : ℝ) ^ (-(L : ℤ)) = Real.exp (-(L : ℝ) * Real.log 2) := by
      rw [_root_.zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_neg]
      congr 1; ring
    rw [hpow]
    have harg : -(L : ℝ) * Real.log 2 ≤ Real.log (ε / 2) := by
      have hinv : Real.log (ε / 2) = -Real.log (2 / ε) := by
        rw [← Real.log_inv]; congr 1; field_simp [hε0.ne']
      rw [hinv]; nlinarith
    calc Real.exp (-(L : ℝ) * Real.log 2)
        ≤ Real.exp (Real.log (ε / 2)) := Real.exp_le_exp.mpr harg
      _ = ε / 2 := Real.exp_log (by positivity)
  -- Induction on remaining outer phases `remL`: if `d_D(H, c) ≤ 2^{-(L - remL)} + ε / 2`,
  -- failure probability is at most `4 * remL * K * δ'`.
  have houter (remL : ℕ) (hremL : remL ≤ L) (H : X → Bool)
      (hH_err : disagreeDist D H c ≤ (2 : ℝ) ^ (-(L - remL : ℤ)) + ε / 2) :
      eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
        (eqOuterLoop C K (eqBatchE d ε δ) (eqBatchG d ε δ) (eqSampleE d ε δ) (eqSampleG d ε δ)
          remL H) ≤ 4 * (remL : ℝ) * (K : ℝ) * δ' := by
    induction remL generalizing H with
    | zero =>
      simp only [Nat.cast_zero, sub_zero] at hH_err
      have herr_le : disagreeDist D H c ≤ ε := by linarith
      dsimp [eqOuterLoop, eqFailProb]
      rw [ite_eq_left herr_le]
      positivity
    | succ remL ih =>
      unfold eqOuterLoop
      have hbase0 : 0 ≤ 4 * (remL : ℝ) * (K : ℝ) * δ' := by positivity
      have hnext : ∀ H' : X → Bool, disagreeDist D H' c ≤ disagreeDist D H c / 2 + ε / 4 →
          eqFailProb D c (fun h => disagreeDist D h c ≤ ε)
            (eqOuterLoop C K (eqBatchE d ε δ) (eqBatchG d ε δ) (eqSampleE d ε δ) (eqSampleG d ε δ)
              remL H') ≤ 4 * (remL : ℝ) * (K : ℝ) * δ' := by
        intro H' hH'
        refine ih (Nat.le_of_succ_le hremL) H' ?_
        have hstep_pow : (2 : ℝ) ^ (-(L - (remL + 1 : ℕ) : ℤ)) / 2 = (2 : ℝ) ^ (-(L - remL : ℤ)) := by
          have hexp : -(L - remL : ℤ) = -(L - (remL + 1 : ℕ) : ℤ) - 1 := by omega
          rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        linarith only [hH_err, hH', hstep_pow]
      have hE0 : (∑ x : X, if H x ≠ c x ∧ x ∉ (Finset.univ : Finset X) then D x else 0) ≤
          ((K - K : ℕ) : ℝ) / (4 * (K : ℝ)) * disagreeDist D H c := by
        simp
      have hG0 : (∑ x : X, if H x = c x ∧ x ∈ (Finset.univ : Finset X) then D x else 0) ≤
          (2 : ℝ) ^ (-(K - K : ℤ)) := by
        simp only [sub_self, neg_zero, zpow_zero, Finset.mem_univ, and_true]
        calc ∑ x : X, (if H x = c x then D x else 0)
            ≤ ∑ x : X, D x := Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact hD0 x]
          _ = 1 := hD1
      have hstep := eqInnerLoop_failProb_le C hvc hD0 hcC hε0 hε1 hδ0 hδ1 H _ hbase0
        hnext K le_rfl Finset.univ hE0 hG0
      refine hstep.trans_eq ?_
      push_cast; ring
  have hinit_err : disagreeDist D (fun _ => false) c ≤ (2 : ℝ) ^ (-(L - L : ℤ)) + ε / 2 := by
    simp only [sub_self, neg_zero, zpow_zero]
    have hle1 : disagreeDist D (fun _ => false) c ≤ 1 := by
      unfold disagreeDist
      calc ∑ x : X, (if false ≠ c x then D x else 0)
          ≤ ∑ x : X, D x := Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact hD0 x]
        _ = 1 := hD1
    linarith
  have hres := houter L le_rfl (fun _ => false) hinit_err
  refine hres.trans_eq ?_
  dsimp [δ', eqStepDelta, L, K]
  have hLR : (eqOuterPhases ε : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hKR : (eqInnerSteps ε : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  field_simp [hLR, hKR]

/-- **Polylogarithmic Query-Complexity Bound for `classicalEQBudget` (`c005`)**:
For all `d : ℕ`, `0 < ε ≤ e⁻¹`, and `0 < δ ≤ e⁻¹`, the worst-case equivalence-query count of
`classicalEQLearner` satisfies
`T_E(d, ε, δ) ≤ 720000 * (d + log(1/δ)) * (log(1/ε))⁴ ≤ 720000 * (d + log(1/δ)) * (log(1/ε))⁹`,
strictly improving upon the `O((d + log(1/δ)) log⁹(1/ε))` citation [22] in Eq. (42). -/
theorem classicalEQBudget_polylog_bound (d : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-1)) :
    (classicalEQBudget d ε δ : ℝ) ≤
      720000 * ((d : ℝ) + Real.log (1 / δ)) * Real.log (1 / ε) ^ 4 ∧
    (classicalEQBudget d ε δ : ℝ) ≤
      720000 * ((d : ℝ) + Real.log (1 / δ)) * Real.log (1 / ε) ^ 9 := by
  let u := Real.log (1 / ε)
  let v := Real.log (1 / δ)
  have hu : 1 ≤ u := by
    have h1 : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have hmul := mul_le_mul_of_nonneg_left hεe (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hv : 1 ≤ v := by
    have h1 : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_left hδe (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdv : 1 ≤ (d : ℝ) + v := by linarith
  -- Bound `L = eqOuterPhases ε ≤ 6 u` and `K = eqInnerSteps ε ≤ 8 u`
  have hlog2ε : Real.log (2 / ε) = Real.log 2 + u := by
    rw [show 2 / ε = 2 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hlog4ε : Real.log (4 / ε) = 2 * Real.log 2 + u := by
    rw [show 4 / ε = 2 ^ (2 : ℕ) * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast; ring
  have hL_le : (eqOuterPhases ε : ℝ) ≤ 6 * u := by
    dsimp [eqOuterPhases]
    have hnonneg : 0 ≤ 2 * Real.log (2 / ε) := by rw [hlog2ε]; linarith
    have hlt := Nat.ceil_lt_add_one hnonneg
    push_cast; linarith
  have hK_le : (eqInnerSteps ε : ℝ) ≤ 8 * u := by
    dsimp [eqInnerSteps]
    have hnonneg : 0 ≤ 2 * Real.log (4 / ε) := by rw [hlog4ε]; linarith
    have hlt := Nat.ceil_lt_add_one hnonneg
    push_cast; linarith
  have hL_pos : (0 : ℝ) < (eqOuterPhases ε : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hK_pos : (0 : ℝ) < (eqInnerSteps ε : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hlog_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
  -- Bound `log(64 K) ≤ 10 u` and `log(2 / δ') ≤ 11 u + v`
  have hlog64K : Real.log (64 * (eqInnerSteps ε : ℝ)) ≤ 10 * u := by
    have hle : 64 * (eqInnerSteps ε : ℝ) ≤ 512 * u := by linarith
    have h1 := Real.log_le_log (by positivity) hle
    have h512 : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h512u : Real.log (512 * u) = 9 * Real.log 2 + Real.log u := by
      rw [Real.log_mul (by norm_num) (by linarith), h512]
    rw [h512u] at h1
    linarith
  have hδ'_pos : 0 < eqStepDelta ε δ := by dsimp [eqStepDelta]; positivity
  have hLK : (eqOuterPhases ε : ℝ) * (eqInnerSteps ε : ℝ) ≤ 48 * u ^ 2 := by
    calc (eqOuterPhases ε : ℝ) * (eqInnerSteps ε : ℝ)
        ≤ (6 * u) * (8 * u) := mul_le_mul hL_le hK_le hK_pos.le (by linarith)
      _ = 48 * u ^ 2 := by ring
  have hlog2δ' : Real.log (2 / eqStepDelta ε δ) ≤ 11 * u + v := by
    have heq : 2 / eqStepDelta ε δ = 8 * (eqOuterPhases ε : ℝ) * (eqInnerSteps ε : ℝ) * (1 / δ) := by
      dsimp [eqStepDelta]; field_simp [hδ0.ne', hL_pos.ne', hK_pos.ne']; ring
    have hle : 2 / eqStepDelta ε δ ≤ 512 * u ^ 2 * (1 / δ) := by
      rw [heq]
      have h1 : 8 * (eqOuterPhases ε : ℝ) * (eqInnerSteps ε : ℝ) ≤ 512 * u ^ 2 := by
        have : 0 ≤ u ^ 2 := sq_nonneg u; linarith [hLK]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h1 := Real.log_le_log (by positivity) hle
    have h512 : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hrhs : Real.log (512 * u ^ 2 * (1 / δ)) = 9 * Real.log 2 + 2 * Real.log u + v := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, h512]
      push_cast; rfl
    rw [hrhs] at h1
    linarith
  have hlog1δ' : Real.log (1 / eqStepDelta ε δ) ≤ 11 * u + v := by
    have h1 : 1 / eqStepDelta ε δ ≤ 2 / eqStepDelta ε δ :=
      div_le_div_of_nonneg_right (by norm_num) hδ'_pos.le
    exact (Real.log_le_log (by positivity) h1).trans hlog2δ'
  have hlog1δ'_nonneg : 0 ≤ Real.log (1 / eqStepDelta ε δ) := by
    have hδ'_le1 : eqStepDelta ε δ ≤ 1 := by
      dsimp [eqStepDelta]
      have hδ1 : δ ≤ 1 := hδe.trans (Real.exp_le_one_iff.mpr (by norm_num))
      have hden : (1 : ℝ) ≤ 4 * (eqOuterPhases ε : ℝ) * (eqInnerSteps ε : ℝ) := by
        have h1 : (1 : ℝ) ≤ (eqOuterPhases ε : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
        have h2 : (1 : ℝ) ≤ (eqInnerSteps ε : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
        nlinarith only [h1, h2]
      exact (div_le_one (by positivity)).mpr (hδ1.trans hden)
    exact Real.log_nonneg ((one_le_div hδ'_pos).mpr hδ'_le1)
  have hlog2δ'_nonneg : 0 ≤ Real.log (2 / eqStepDelta ε δ) :=
    hlog1δ'_nonneg.trans (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) hδ'_pos.le))
  have h1_le_dvu : (1 : ℝ) ≤ ((d : ℝ) + v) * u := by nlinarith only [hdv, hu]
  have h1_le_dvu2 : (1 : ℝ) ≤ ((d : ℝ) + v) * u ^ 2 := by nlinarith only [h1_le_dvu, hu]
  have hdv_u : 11 * u + v + 1 ≤ 13 * ((d : ℝ) + v) * u := by nlinarith only [hd0, hv, hu]
  have hu_le_u2 : u ≤ u ^ 2 := by nlinarith only [hu]
  have hdvu_le_dvu2 : ((d : ℝ) + v) * u ≤ ((d : ℝ) + v) * u ^ 2 :=
    mul_le_mul_of_nonneg_left hu_le_u2 (by linarith)
  -- Tight direct bounds on `mE`, `mG`, `BE`, `BG` without large `nlinarith` contexts
  have hmE_le : (eqSampleE d ε δ : ℝ) ≤ 3330 * ((d : ℝ) + v) * u ^ 2 := by
    dsimp [eqSampleE]
    have h64 : 1 ≤ 64 * (eqInnerSteps ε : ℝ) := by
      have : (1 : ℝ) ≤ (eqInnerSteps ε : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _); linarith
    have hlog64_0 : 0 ≤ Real.log (64 * (eqInnerSteps ε : ℝ)) := Real.log_nonneg h64
    have hinner_nonneg :
        0 ≤ 32 * (eqInnerSteps ε : ℝ) *
          ((d : ℝ) * Real.log (64 * (eqInnerSteps ε : ℝ)) + Real.log (2 / eqStepDelta ε δ) + 1) := by
      positivity
    have hlt := Nat.ceil_lt_add_one hinner_nonneg
    have hbr : (d : ℝ) * Real.log (64 * (eqInnerSteps ε : ℝ)) + Real.log (2 / eqStepDelta ε δ) + 1 ≤
        13 * ((d : ℝ) + v) * u := by
      have hdu : (d : ℝ) * Real.log (64 * (eqInnerSteps ε : ℝ)) ≤ (d : ℝ) * (10 * u) :=
        mul_le_mul_of_nonneg_left hlog64K hd0
      have hvu : 11 * u + v + 1 ≤ 13 * v * u := by nlinarith only [hv, hu]
      nlinarith only [hdu, hlog2δ', hvu, hd0, hu]
    have hmul : 32 * (eqInnerSteps ε : ℝ) *
        ((d : ℝ) * Real.log (64 * (eqInnerSteps ε : ℝ)) + Real.log (2 / eqStepDelta ε δ) + 1) ≤
        3328 * ((d : ℝ) + v) * u ^ 2 := by
      calc 32 * (eqInnerSteps ε : ℝ) * _
          ≤ (32 * (8 * u)) * (13 * ((d : ℝ) + v) * u) :=
            mul_le_mul (by linarith) hbr (by positivity) (by positivity)
        _ = 3328 * ((d : ℝ) + v) * u ^ 2 := by ring
    push_cast
    linarith [hlt, hmul, h1_le_dvu2]
  have hmG_le : (eqSampleG d ε δ : ℝ) ≤ 290 * ((d : ℝ) + v) * u := by
    dsimp [eqSampleG]
    have hlog32_le : Real.log 32 ≤ 5 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    have hlog32_0 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    have hlt := Nat.ceil_lt_add_one (by positivity :
      0 ≤ 16 * ((d : ℝ) * Real.log 32 + Real.log (2 / eqStepDelta ε δ) + 1))
    have hd5 : (d : ℝ) * Real.log 32 ≤ 5 * ((d : ℝ) + v) * u := by
      have h1 : (d : ℝ) * Real.log 32 ≤ (d : ℝ) * 5 := mul_le_mul_of_nonneg_left hlog32_le hd0
      nlinarith only [h1, hd0, hv, hu]
    push_cast
    linarith [hlt, hd5, hlog2δ', hdv_u, h1_le_dvu]
  have hceil_log_le : (Nat.ceil (Real.log (1 / eqStepDelta ε δ)) : ℝ) ≤ 14 * ((d : ℝ) + v) * u := by
    have hlt := Nat.ceil_lt_add_one hlog1δ'_nonneg
    linarith [hlt, hlog1δ', hdv_u, h1_le_dvu]
  have hBE_le : (eqBatchE d ε δ : ℝ) ≤ 10005 * ((d : ℝ) + v) * u ^ 2 := by
    dsimp [eqBatchE]; push_cast
    linarith [hmE_le, hceil_log_le, hdvu_le_dvu2, h1_le_dvu2]
  have hBG_le : (eqBatchG d ε δ : ℝ) ≤ 1190 * ((d : ℝ) + v) * u ^ 2 := by
    dsimp [eqBatchG]; push_cast
    linarith [hmG_le, hceil_log_le, hdvu_le_dvu2, h1_le_dvu2]
  have h4 : (classicalEQBudget d ε δ : ℝ) ≤ 720000 * ((d : ℝ) + v) * u ^ 4 := by
    unfold classicalEQBudget
    push_cast
    have hsum : (eqBatchE d ε δ : ℝ) + (eqBatchG d ε δ : ℝ) ≤ 11195 * ((d : ℝ) + v) * u ^ 2 := by
      linarith [hBE_le, hBG_le]
    have hprod : (eqOuterPhases ε : ℝ) * ((eqInnerSteps ε : ℝ) *
        ((eqBatchE d ε δ : ℝ) + (eqBatchG d ε δ : ℝ))) ≤
        (48 * u ^ 2) * (11195 * ((d : ℝ) + v) * u ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul hLK hsum (by positivity) (by positivity)
    have hnum : (48 * u ^ 2) * (11195 * ((d : ℝ) + v) * u ^ 2) =
        537360 * ((d : ℝ) + v) * u ^ 4 := by ring
    have hpos : 0 ≤ ((d : ℝ) + v) * u ^ 4 := by positivity
    linarith [hprod, hnum, hpos]
  refine ⟨h4, h4.trans ?_⟩
  have hu49 : u ^ 4 ≤ u ^ 9 := pow_le_pow_right₀ hu (by norm_num)
  have hpos : 0 ≤ 720000 * ((d : ℝ) + v) := by positivity
  exact mul_le_mul_of_nonneg_left hu49 hpos

/-! ## Section D: Full Adaptive Algorithm 2 (Theorem 4.7, c004) & Unconditional Theorem 1.1 (c005) -/

/-- Weighted majority vote of a transcript history list `hist : List (X → Bool)` under the
uniform time-spent distribution on `Fin hist.length` (Algorithm 2 Step 3, Definition 4.3). -/
def wmvOfList {X : Type*} (hist : List (X → Bool)) : X → Bool :=
  if _h : hist.length = 0 then fun _ => false
  else weightedMajorityVote (fun i : Fin hist.length => hist.get i)
    (fun _ : Fin hist.length => (1 : ℝ) / (hist.length : ℝ))

/-- Exact probability that Algorithm 2 (running `t : EQTree X` with remaining imperfect-EQ budget
`r`, accumulated transcript `hist`, and imperfect-EQ success-probability oracle `q`) outputs a
hypothesis satisfying predicate `P`. -/
def alg2SuccessProb {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool) (q : (X → Bool) → ℝ)
    (P : (X → Bool) → Prop) [DecidablePred P] :
    ℕ → List (X → Bool) → EQTree X → ℝ
  | _, _, .output h => if P h then 1 else 0
  | 0, hist, .query _ _ _ => if P (wmvOfList hist) then 1 else 0
  | r + 1, hist, .query h onYes next =>
    let err := disagreeDist D h c
    if err = 0 then
      alg2SuccessProb D c q P r (h :: hist) (.query h onYes next)
    else
      q h * (∑ x : X, if h x ≠ c x
        then (D x / err) * alg2SuccessProb D c q P r (h :: hist) (next (x, c x)) else 0) +
      (1 - q h) * alg2SuccessProb D c q P r (h :: hist) (.query h onYes next)

/-- Exact failure probability `1 - alg2SuccessProb` of Algorithm 2. -/
private def alg2FailProb {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool) (q : (X → Bool) → ℝ)
    (P : (X → Bool) → Prop) [DecidablePred P] :
    ℕ → List (X → Bool) → EQTree X → ℝ
  | _, _, .output h => if P h then 0 else 1
  | 0, hist, .query _ _ _ => if P (wmvOfList hist) then 0 else 1
  | r + 1, hist, .query h onYes next =>
    let err := disagreeDist D h c
    if err = 0 then
      alg2FailProb D c q P r (h :: hist) (.query h onYes next)
    else
      q h * (∑ x : X, if h x ≠ c x
        then (D x / err) * alg2FailProb D c q P r (h :: hist) (next (x, c x)) else 0) +
      (1 - q h) * alg2FailProb D c q P r (h :: hist) (.query h onYes next)

private lemma alg2SuccessProb_add_alg2FailProb {X : Type*} [Fintype X]
    (D : X → ℝ) (c : X → Bool) (q : (X → Bool) → ℝ)
    (P : (X → Bool) → Prop) [DecidablePred P]
    (r : ℕ) (hist : List (X → Bool)) (t : EQTree X) :
    alg2SuccessProb D c q P r hist t + alg2FailProb D c q P r hist t = 1 := by
  induction r generalizing hist t with
  | zero =>
    cases t <;> dsimp [alg2SuccessProb, alg2FailProb] <;> split_ifs <;> ring
  | succ r ih =>
    cases t with
    | output h => dsimp [alg2SuccessProb, alg2FailProb]; split_ifs <;> ring
    | query h onYes next =>
      dsimp only [alg2SuccessProb, alg2FailProb]
      by_cases herr : disagreeDist D h c = 0
      · simp only [herr, ↓reduceIte]; exact ih (h :: hist) (.query h onYes next)
      · simp only [herr, ↓reduceIte]
        have hsum :
            (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c *
              alg2SuccessProb D c q P r (h :: hist) (next (x, c x)) else 0) +
            (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c *
              alg2FailProb D c q P r (h :: hist) (next (x, c x)) else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have hterm (x : X) :
              (if h x ≠ c x then D x / disagreeDist D h c *
                alg2SuccessProb D c q P r (h :: hist) (next (x, c x)) else 0) +
              (if h x ≠ c x then D x / disagreeDist D h c *
                alg2FailProb D c q P r (h :: hist) (next (x, c x)) else 0) =
              if h x ≠ c x then D x / disagreeDist D h c else 0 := by
            split_ifs
            · rw [← mul_add, ih (h :: hist) (next (x, c x)), mul_one]
            · ring
          simp_rw [hterm]
          exact condDist_sum_one c h herr
        have hstay := ih (h :: hist) (.query h onYes next)
        linear_combination q h * hsum + (1 - q h) * hstay

private lemma alg2FailProb_le_one {X : Type*} [Fintype X]
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (c : X → Bool) {q : (X → Bool) → ℝ}
    (hq0 : ∀ h, 0 ≤ q h) (hq1 : ∀ h, q h ≤ 1)
    (P : (X → Bool) → Prop) [DecidablePred P]
    (r : ℕ) (hist : List (X → Bool)) (t : EQTree X) :
    alg2FailProb D c q P r hist t ≤ 1 := by
  induction r generalizing hist t with
  | zero =>
    cases t <;> dsimp [alg2FailProb] <;> split_ifs <;> norm_num
  | succ r ih =>
    cases t with
    | output h => dsimp [alg2FailProb]; split_ifs <;> norm_num
    | query h onYes next =>
      dsimp only [alg2FailProb]
      by_cases herr : disagreeDist D h c = 0
      · simp only [herr, ↓reduceIte]; exact ih (h :: hist) (.query h onYes next)
      · simp only [herr, ↓reduceIte]
        have herr0 : 0 ≤ disagreeDist D h c :=
          Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD0 x; exact le_rfl]
        have hsum_le1 :
            (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c *
              alg2FailProb D c q P r (h :: hist) (next (x, c x)) else 0) ≤ 1 := by
          calc ∑ x : X, _
              ≤ ∑ x : X, (if h x ≠ c x then D x / disagreeDist D h c else 0) := by
                refine Finset.sum_le_sum fun x _ => ?_
                split_ifs
                · exact mul_le_of_le_one_right (div_nonneg (hD0 x) herr0) (ih _ _)
                · exact le_rfl
            _ = 1 := condDist_sum_one c h herr
        have hstay := ih (h :: hist) (.query h onYes next)
        nlinarith [hq0 h, hq1 h]

/-- Binomial failure probability `Pr[Binomial(b, p) < k]`. -/
private def binomFail (b k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ (range (b + 1)).filter (· < k), binomPMF b p j

private lemma binomFail_zero_right (b : ℕ) (p : ℝ) : binomFail b 0 p = 0 := by
  simp [binomFail]

private lemma binomFail_zero_left {k : ℕ} (hk : 0 < k) (p : ℝ) : binomFail 0 k p = 1 := by
  unfold binomFail
  have hfilt : (range 1).filter (· < k) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton]
  simp [binomPMF]

private lemma binomFail_mono_k (b k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomFail b k p ≤ binomFail b (k + 1) p := by
  unfold binomFail
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => binomPMF_nonneg hp0 hp1 j
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hr, hlt⟩
  exact Finset.mem_filter.mpr ⟨hr, Nat.lt_succ_of_lt hlt⟩

private lemma binomFail_succ (b k : ℕ) (p : ℝ) :
    binomFail (b + 1) (k + 1) p = p * binomFail b k p + (1 - p) * binomFail b (k + 1) p := by
  have hstep := binomPMF_succ_sum b p (fun j => if j < k + 1 then (1 : ℝ) else 0)
  have hlhs :
      ∑ j ∈ range (b + 2), (if j < k + 1 then (1 : ℝ) else 0) * binomPMF (b + 1) p j =
        binomFail (b + 1) (k + 1) p := by
    unfold binomFail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hr1 :
      ∑ j ∈ range (b + 1), (if j + 1 < k + 1 then (1 : ℝ) else 0) * binomPMF b p j =
        binomFail b k p := by
    unfold binomFail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by
      have : (j + 1 < k + 1) ↔ (j < k) := Nat.succ_lt_succ_iff
      simp [this]
  have hr2 :
      ∑ j ∈ range (b + 1), (if j < k + 1 then (1 : ℝ) else 0) * binomPMF b p j =
        binomFail b (k + 1) p := by
    unfold binomFail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hlhs, hr1, hr2] at hstep
  exact hstep

private lemma card_filter_get_eq_countP {α : Type*} (p : α → Bool) (l : List α) :
    (Finset.univ.filter fun i : Fin l.length => p (l.get i) = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hsum : (∑ i : Fin (a :: l).length, if p ((a :: l).get i) = true then 1 else 0) =
        (if p a = true then 1 else 0) +
          ∑ i : Fin l.length, if p (l.get i) = true then 1 else 0 := by
      exact Fin.sum_univ_succ (n := l.length)
        (f := fun i : Fin (l.length + 1) => if p ((a :: l).get i) = true then 1 else 0)
    rw [hsum, ← Finset.sum_filter, ← Finset.card_eq_sum_ones, ih]
    cases p a <;> simp [add_comm]

/-- **Theorem 4.7 (Full Adaptive Transcript Stochastic Dominance, closing `c004`)**:
For any finite `EQTree` `t` with worst-case query budget `T_E` and ideal PAC success probability
`≥ 1 - δ` at accuracy `ε`, any imperfect equivalence-query oracle `q` with feasible success
probability `≥ p` (`d_D(h, c) ≥ ε → q h ≥ p`), and any budget `R ≥ 3 m` with `R > 0` and
`m ≥ 2 T_E / p + (1 / (2 p²)) log(1 / δ)`, Algorithm 2 outputs a `4 ε`-approximately correct
hypothesis with probability at least `1 - 2 δ`. -/
theorem theorem4_7_adaptive_algorithm2 {X : Type*} [Fintype X]
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (c : X → Bool)
    {q : (X → Bool) → ℝ} (hq0 : ∀ h, 0 ≤ q h) (hq1 : ∀ h, q h ≤ 1)
    {p ε δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hq_feas : ∀ h, ε ≤ disagreeDist D h c → p ≤ q h)
    {T_E m R : ℕ} (hR_pos : 0 < R) (hRm : 3 * m ≤ R)
    (hm_ge : 2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤ (m : ℝ))
    (t : EQTree X) (hbud : t.WithinBudget T_E)
    (hideal : 1 - δ ≤ eqSuccessProb D c (fun h => disagreeDist D h c ≤ ε) t) :
    1 - 2 * δ ≤ alg2SuccessProb D c q (fun h => disagreeDist D h c ≤ 4 * ε) R [] t := by
  classical
  have hcomp := alg2SuccessProb_add_alg2FailProb D c q (fun h => disagreeDist D h c ≤ 4 * ε) R [] t
  have hideal_comp := eqSuccessProb_add_eqFailProb D c (fun h => disagreeDist D h c ≤ ε) t
  have hfail_ideal : eqFailProb D c (fun h => disagreeDist D h c ≤ ε) t ≤ δ := by linarith
  -- Inductive stochastic dominance invariant on remaining budget `r`
  let feasCount (hist : List (X → Bool)) : ℕ :=
    hist.countP fun h => decide (ε ≤ disagreeDist D h c)
  have hind (r : ℕ) (hist : List (X → Bool)) (hlen : hist.length + r = R)
      (k : ℕ) (t' : EQTree X) (hk : t'.WithinBudget k) :
      alg2FailProb D c q (fun h => disagreeDist D h c ≤ 4 * ε) r hist t' ≤
        eqFailProb D c (fun h => disagreeDist D h c ≤ ε) t' +
          binomFail (m + 1 - feasCount hist) k p := by
    induction r generalizing hist k t' with
    | zero =>
      cases t' with
      | output h =>
        dsimp [alg2FailProb, eqFailProb]
        have hb0 : 0 ≤ binomFail (m + 1 - feasCount hist) k p :=
          Finset.sum_nonneg fun j _ => binomPMF_nonneg hp0.le hp1 j
        by_cases h1 : disagreeDist D h c ≤ ε
        · have h4 : disagreeDist D h c ≤ 4 * ε := by linarith
          simp [h1, h4, hb0]
        · simp only [h1, ↓reduceIte]
          split_ifs <;> linarith
      | query h onYes next =>
        cases k with
        | zero => cases hk
        | succ k' =>
          by_cases hf : feasCount hist ≤ m
          · -- Feasible count ≤ m ≤ R / 3 ⇒ infeasible mass ≥ 2 / 3 ⇒ WMV error < 4 ε by Lemma 4.6!
            have hhist_len : hist.length = R := by omega
            have hlen_pos : 0 < hist.length := by omega
            have hwmv_lt : disagreeDist D (wmvOfList hist) c < 4 * ε := by
              unfold wmvOfList
              rw [dite_eq_right hlen_pos.ne']
              let ρ : Fin hist.length → ℝ := fun _ => (1 : ℝ) / (hist.length : ℝ)
              let I : Finset (Fin hist.length) :=
                Finset.univ.filter fun i => disagreeDist D (hist.get i) c < ε
              have hρ0 : ∀ i, 0 ≤ ρ i := fun _ => by dsimp [ρ]; positivity
              have hρ1 : ∑ i : Fin hist.length, ρ i = 1 := by
                dsimp [ρ]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hne : (hist.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen_pos.ne'
                field_simp [hne]
              have hI_card :
                  I.card + (Finset.univ.filter fun i : Fin hist.length =>
                    ε ≤ disagreeDist D (hist.get i) c).card = hist.length := by
                have hpart := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin hist.length)))
                  (p := fun i : Fin hist.length => disagreeDist D (hist.get i) c < ε)
                simpa [I, not_lt] using hpart
              have hfeas_eq :
                  (Finset.univ.filter fun i : Fin hist.length =>
                    ε ≤ disagreeDist D (hist.get i) c).card = feasCount hist := by
                have h1 := card_filter_get_eq_countP (fun h => decide (ε ≤ disagreeDist D h c)) hist
                simpa [feasCount] using h1
              have hI_mass : (2 : ℝ) / 3 ≤ ∑ i ∈ I, ρ i := by
                dsimp [ρ]
                simp only [Finset.sum_const, nsmul_eq_mul]
                have hlenR : (0 : ℝ) < (hist.length : ℝ) := Nat.cast_pos.mpr hlen_pos
                have hI_ge : 2 * (hist.length : ℝ) ≤ 3 * (I.card : ℝ) := by
                  have hnat : 2 * hist.length ≤ 3 * I.card := by omega
                  exact_mod_cast hnat
                rw [mul_one_div, le_div_iff₀ hlenR]
                linarith
              exact lemma4_6_wmv_error_lt hD0 c (fun i => hist.get i) hρ0 hρ1 I hI_mass
                (fun i hi => (Finset.mem_filter.mp hi).2)
            dsimp [alg2FailProb]
            rw [ite_eq_left hwmv_lt.le]
            exact add_nonneg (eqFailProb_nonneg hD0 c _ _)
              (Finset.sum_nonneg fun j _ => binomPMF_nonneg hp0.le hp1 j)
          · -- Feasible count ≥ m + 1 ⇒ `m + 1 - feasCount hist = 0`, `binomFail 0 (k' + 1) p = 1`!
            have hzero : m + 1 - feasCount hist = 0 := by omega
            rw [hzero, binomFail_zero_left (Nat.succ_pos k')]
            have h1 := alg2FailProb_le_one hD0 c hq0 hq1 (fun h => disagreeDist D h c ≤ 4 * ε)
              0 hist (.query h onYes next)
            have h2 := eqFailProb_nonneg hD0 c (fun h => disagreeDist D h c ≤ ε) (.query h onYes next)
            linarith
    | succ r ih =>
      cases t' with
      | output h =>
        dsimp [alg2FailProb, eqFailProb]
        have hb0 : 0 ≤ binomFail (m + 1 - feasCount hist) k p :=
          Finset.sum_nonneg fun j _ => binomPMF_nonneg hp0.le hp1 j
        by_cases h1 : disagreeDist D h c ≤ ε
        · have h4 : disagreeDist D h c ≤ 4 * ε := by linarith
          simp [h1, h4, hb0]
        · simp only [h1, ↓reduceIte]
          split_ifs <;> linarith
      | query h onYes next =>
        cases k with
        | zero => cases hk
        | succ k' =>
          have hlen' : (h :: hist).length + r = R := by simp; omega
          by_cases hfeas : ε ≤ disagreeDist D h c
          · -- Feasible query: `err ≥ ε > 0`, `q h ≥ p`, `feasCount (h :: hist) = feasCount hist + 1`
            have herr_pos : 0 < disagreeDist D h c := lt_of_lt_of_le hε0 hfeas
            have herr_ne : disagreeDist D h c ≠ 0 := herr_pos.ne'
            have hfc : feasCount (h :: hist) = feasCount hist + 1 := by
              dsimp [feasCount]; simp [hfeas]
            by_cases hf : feasCount hist ≤ m
            · have hsub : m + 1 - feasCount hist = (m + 1 - feasCount (h :: hist)) + 1 := by omega
              dsimp only [alg2FailProb]
              rw [ite_eq_right herr_ne]
              have hstep_succ :
                  (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c *
                    alg2FailProb D c q (fun h => disagreeDist D h c ≤ 4 * ε) r (h :: hist)
                      (next (x, c x)) else 0) ≤
                  eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (.query h onYes next) +
                    binomFail (m + 1 - feasCount (h :: hist)) k' p := by
                have hpt (x : X) :
                    (if h x ≠ c x then D x / disagreeDist D h c *
                      alg2FailProb D c q (fun h => disagreeDist D h c ≤ 4 * ε) r (h :: hist)
                        (next (x, c x)) else 0) ≤
                    (if h x ≠ c x then D x / disagreeDist D h c *
                      eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (next (x, c x)) else 0) +
                    (if h x ≠ c x then D x / disagreeDist D h c else 0) *
                      binomFail (m + 1 - feasCount (h :: hist)) k' p := by
                  split_ifs
                  · have hih := ih (h :: hist) hlen' k' (next (x, c x)) (hk (x, c x))
                    have hd0 : 0 ≤ D x / disagreeDist D h c := div_nonneg (hD0 x) herr_pos.le
                    nlinarith
                  · simp
                calc ∑ x : X, _
                    ≤ ∑ x : X, ((if h x ≠ c x then D x / disagreeDist D h c *
                          eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (next (x, c x)) else 0) +
                        (if h x ≠ c x then D x / disagreeDist D h c else 0) *
                          binomFail (m + 1 - feasCount (h :: hist)) k' p) :=
                      Finset.sum_le_sum fun x _ => hpt x
                  _ = (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c *
                          eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (next (x, c x)) else 0) +
                      (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c else 0) *
                        binomFail (m + 1 - feasCount (h :: hist)) k' p := by
                      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                  _ = eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (.query h onYes next) +
                      binomFail (m + 1 - feasCount (h :: hist)) k' p := by
                      rw [condDist_sum_one c h herr_ne, one_mul]
                      simp [eqFailProb, herr_ne]
              have hstep_stay := ih (h :: hist) hlen' (k' + 1) (.query h onYes next) hk
              have hmono := binomFail_mono_k (m + 1 - feasCount (h :: hist)) k' hp0.le hp1
              have hqp := hq_feas h hfeas
              rw [hsub, binomFail_succ]
              nlinarith [hq0 h, hq1 h, hstep_succ, hstep_stay, hmono, hqp]
            · have hzero : m + 1 - feasCount hist = 0 := by omega
              rw [hzero, binomFail_zero_left (Nat.succ_pos k')]
              have h1 := alg2FailProb_le_one hD0 c hq0 hq1 (fun h => disagreeDist D h c ≤ 4 * ε)
                (r + 1) hist (.query h onYes next)
              have h2 := eqFailProb_nonneg hD0 c (fun h => disagreeDist D h c ≤ ε) (.query h onYes next)
              linarith
          · -- Infeasible query: `feasCount (h :: hist) = feasCount hist`!
            have hfc : feasCount (h :: hist) = feasCount hist := by
              dsimp [feasCount]; simp [hfeas]
            dsimp only [alg2FailProb]
            by_cases herr : disagreeDist D h c = 0
            · rw [ite_eq_left herr]
              have hstay := ih (h :: hist) hlen' (k' + 1) (.query h onYes next) hk
              rwa [hfc] at hstay
            · rw [ite_eq_right herr]
              have herr_pos : 0 < disagreeDist D h c :=
                lt_of_le_of_ne
                  (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD0 x; exact le_rfl])
                  (Ne.symm herr)
              have hstep_succ :
                  (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c *
                    alg2FailProb D c q (fun h => disagreeDist D h c ≤ 4 * ε) r (h :: hist)
                      (next (x, c x)) else 0) ≤
                  eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (.query h onYes next) +
                    binomFail (m + 1 - feasCount hist) k' p := by
                have hpt (x : X) :
                    (if h x ≠ c x then D x / disagreeDist D h c *
                      alg2FailProb D c q (fun h => disagreeDist D h c ≤ 4 * ε) r (h :: hist)
                        (next (x, c x)) else 0) ≤
                    (if h x ≠ c x then D x / disagreeDist D h c *
                      eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (next (x, c x)) else 0) +
                    (if h x ≠ c x then D x / disagreeDist D h c else 0) *
                      binomFail (m + 1 - feasCount hist) k' p := by
                  split_ifs
                  · have hih := ih (h :: hist) hlen' k' (next (x, c x)) (hk (x, c x))
                    rw [hfc] at hih
                    have hd0 : 0 ≤ D x / disagreeDist D h c := div_nonneg (hD0 x) herr_pos.le
                    nlinarith
                  · simp
                calc ∑ x : X, _
                    ≤ ∑ x : X, ((if h x ≠ c x then D x / disagreeDist D h c *
                          eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (next (x, c x)) else 0) +
                        (if h x ≠ c x then D x / disagreeDist D h c else 0) *
                          binomFail (m + 1 - feasCount hist) k' p) :=
                      Finset.sum_le_sum fun x _ => hpt x
                  _ = (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c *
                          eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (next (x, c x)) else 0) +
                      (∑ x : X, if h x ≠ c x then D x / disagreeDist D h c else 0) *
                        binomFail (m + 1 - feasCount hist) k' p := by
                      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                  _ = eqFailProb D c (fun h => disagreeDist D h c ≤ ε) (.query h onYes next) +
                      binomFail (m + 1 - feasCount hist) k' p := by
                      rw [condDist_sum_one c h herr, one_mul]
                      simp [eqFailProb, herr]
              have hstep_stay := ih (h :: hist) hlen' (k' + 1) (.query h onYes next) hk
              rw [hfc] at hstep_stay
              have hmono := binomFail_mono_k (m + 1 - feasCount hist) k' hp0.le hp1
              nlinarith [hq0 h, hq1 h, hstep_succ, hstep_stay, hmono]
  have hmain := hind R [] (by simp) T_E t hbud
  have hfc0 : feasCount [] = 0 := rfl
  rw [hfc0, Nat.sub_zero] at hmain
  have hbinom_le : binomFail (m + 1) T_E p ≤ δ := by
    unfold binomFail
    have hsub :
        ∑ j ∈ (range (m + 2)).filter (· < T_E), binomPMF (m + 1) p j ≤
        ∑ j ∈ (range (m + 2)).filter (fun j : ℕ => (j : ℝ) ≤ (T_E : ℝ)), binomPMF (m + 1) p j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => binomPMF_nonneg hp0.le hp1 j
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hr, hlt⟩
      exact Finset.mem_filter.mpr ⟨hr, Nat.cast_le.mpr hlt.le⟩
    refine hsub.trans ?_
    have hm1_ge : 2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact lemma4_5_feasible_query_budget (Nat.succ_pos m) hp0 hp1 (Nat.cast_nonneg T_E) hδ0 hm1_ge
  linarith

/-- Average success probability of Algorithm 1 (Grover subroutine, `GroverSubroutine.lean`)
implementing an imperfect equivalence query on hypothesis `h` at tolerance `ε`. -/
def groverEQSuccessProb {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool) (ε : ℝ)
    (h : X → Bool) : ℝ :=
  let M := Nat.ceil (2 / Real.sqrt ε)
  let θ := Real.arcsin (Real.sqrt (disagreeDist D h c))
  (∑ N ∈ Finset.range M, Real.sin ((2 * (N : ℝ) + 1) * θ) ^ 2) / (M : ℝ)

/-- **Grover Imperfect Equivalence-Query Oracle Bridge**:
Algorithm 1 (`GroverSubroutine.lean`, Theorem 3.2) satisfies all imperfect equivalence-query
promises (Definition 4.2) with constant `p = 9 / 100` and exact conditional counterexample law
`D(x) / d_D(h, c)`. -/
theorem groverEQ_is_imperfect_oracle {X : Type*} [Fintype X] [DecidableEq X]
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x : X, D x = 1) (c : X → Bool)
    {ε : ℝ} (hε0 : 0 < ε) :
    (∀ h, 0 ≤ groverEQSuccessProb D c ε h ∧ groverEQSuccessProb D c ε h ≤ 1) ∧
    (∀ h, disagreeDist D h c = 0 → groverEQSuccessProb D c ε h = 0) ∧
    (∀ h, ε ≤ disagreeDist D h c → (9 : ℝ) / 100 ≤ groverEQSuccessProb D c ε h) ∧
    (∀ h, 0 < disagreeDist D h c → disagreeDist D h c < 1 →
      let G : Finset (X × Bool) := Finset.univ.filter fun xb => xb.2 ≠ h xb.1
      let M := Nat.ceil (2 / Real.sqrt ε)
      ∀ x : X, h x ≠ c x →
        ((∑ N ∈ Finset.range M,
          ‖ApplyGate (groverOp (quantumExample D c) (goodProjector G) ^ N)
              (quantumExample D c) (x, c x)‖ ^ 2) / (M : ℝ)) =
        groverEQSuccessProb D c ε h * (D x / disagreeDist D h c)) := by
  let M := Nat.ceil (2 / Real.sqrt ε)
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos (by norm_num) hsq_pos)
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  refine ⟨fun h => ?_, fun h hz => ?_, fun h hge => ?_, fun h hpos hlt1 => ?_⟩
  · dsimp only [groverEQSuccessProb]
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun N _ => sq_nonneg _) hMR.le
    · rw [div_le_one hMR]
      calc ∑ N ∈ Finset.range M, Real.sin ((2 * (N : ℝ) + 1) * Real.arcsin (Real.sqrt (disagreeDist D h c))) ^ 2
          ≤ ∑ _N ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun N _ => by
              have := Real.sin_sq_add_cos_sq ((2 * (N : ℝ) + 1) * Real.arcsin (Real.sqrt (disagreeDist D h c)))
              nlinarith [sq_nonneg (Real.cos ((2 * (N : ℝ) + 1) * Real.arcsin (Real.sqrt (disagreeDist D h c))))]
        _ = (M : ℝ) := by simp
  · simp [groverEQSuccessProb, hz]
  · have hdist_le1 : disagreeDist D h c ≤ 1 := by
      unfold disagreeDist
      calc ∑ x : X, (if h x ≠ c x then D x else 0)
          ≤ ∑ x : X, D x := Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact hD0 x]
        _ = 1 := hD1
    have hdist_pos : 0 < disagreeDist D h c := lt_of_lt_of_le hε0 hge
    have hsqd_pos : 0 < Real.sqrt (disagreeDist D h c) := Real.sqrt_pos.mpr hdist_pos
    have hsqd_le1 : Real.sqrt (disagreeDist D h c) ≤ 1 :=
      (Real.sqrt_le_sqrt hdist_le1).trans_eq Real.sqrt_one
    let θ := Real.arcsin (Real.sqrt (disagreeDist D h c))
    have hθ0 : 0 < θ := Real.arcsin_pos.mpr hsqd_pos
    have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsinθ : Real.sin θ = Real.sqrt (disagreeDist D h c) :=
      Real.sin_arcsin (by linarith) hsqd_le1
    have hMge : 2 / Real.sin θ ≤ (M : ℝ) := by
      rw [hsinθ]
      calc 2 / Real.sqrt (disagreeDist D h c)
          ≤ 2 / Real.sqrt ε := div_le_div_of_nonneg_left (by norm_num) hsq_pos (Real.sqrt_le_sqrt hge)
        _ ≤ (M : ℝ) := Nat.le_ceil _
    exact (theorem3_2_success_prob_lower_bound M hM_pos θ hθ0 hθpi hMge).le
  · intro G M' x hx
    have hpG_eq : (∑ y : X, if (y, c y) ∈ G then D y else 0) = disagreeDist D h c := by
      unfold disagreeDist
      refine Finset.sum_congr rfl fun y _ => by simp [G, ne_comm]
    have hlaw := theorem3_2_part3_conditional_law hD0 hD1 c G (hpG_eq.symm ▸ hpos) (hpG_eq.symm ▸ hlt1)
    have hxG : (x, c x) ∈ G := by simp [G, hx.symm]
    have hpt (N : ℕ) :
        ‖ApplyGate (groverOp (quantumExample D c) (goodProjector G) ^ N)
            (quantumExample D c) (x, c x)‖ ^ 2 =
        Real.sin ((2 * (N : ℝ) + 1) * Real.arcsin (Real.sqrt (disagreeDist D h c))) ^ 2 *
          (D x / disagreeDist D h c) := by
      have h1 := hlaw.2 N x hxG
      simpa [hpG_eq] using h1
    simp_rw [hpt, ← Finset.sum_mul]
    dsimp [groverEQSuccessProb]
    ring

/-- Feasible-query threshold `m` for Algorithm 2 at `(ε/4, δ/2)` with `p = 9/100`. -/
def quantumPACBudgetM (d : ℕ) (ε δ : ℝ) : ℕ :=
  let p : ℝ := 9 / 100
  Nat.ceil (2 * (classicalEQBudget d (ε / 4) (δ / 2) : ℝ) / p +
    (1 / (2 * p ^ 2)) * Real.log (2 / δ)) + 1

/-- Total imperfect equivalence-query budget `R = 3 m` of Algorithm 2 in Theorem 1.1. -/
def quantumPACBudgetR (d : ℕ) (ε δ : ℝ) : ℕ := 3 * quantumPACBudgetM d ε δ

/-- Total worst-case bidirectional oracle calls to `Q_c` / `Q_c†` in Theorem 1.1:
`E(ε/4) * R(T_E(d, ε/4, δ/2), δ/2)`. -/
def quantumPACOracleCalls (d : ℕ) (ε δ : ℝ) : ℕ :=
  (2 * Nat.ceil (2 / Real.sqrt (ε / 4)) - 1) * quantumPACBudgetR d ε δ

/-- **Theorem 1.1 (Unconditional Bidirectional Quantum PAC Learning Upper Bound, closing `c005`)**:
For any finite concept class `C` of VC dimension `≤ d`, any `0 < ε ≤ e⁻¹`, `0 < δ ≤ e⁻¹`, any
probability distribution `D` on `X`, and any target concept `c ∈ C`, composing `classicalEQLearner`
at `(ε/4, δ/2)` with Algorithm 2 (budget `quantumPACBudgetR d ε δ`) and Algorithm 1's Grover
imperfect equivalence-query subroutine at tolerance `ε/4`:
1. Outputs an `ε`-approximately correct hypothesis (`d_D(h, c) ≤ ε`) with probability at least `1 - δ`;
2. Makes at most `quantumPACOracleCalls d ε δ` bidirectional calls to `Q_c` and `Q_c†`, satisfying
   `O((1/√ε) (d + log(1/δ)) log⁴(1/ε)) ≤ O((1/√ε) (d + log(1/δ)) log⁹(1/ε))` with explicit constant
   `8 * 10^{10}` and ZERO external hypotheses. -/
theorem theorem1_1_unconditional_quantum_pac {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) {d : ℕ} (hvc : (conceptClassSets C).vcDim ≤ d)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-1))
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x : X, D x = 1)
    {c : X → Bool} (hcC : c ∈ C) :
    1 - δ ≤ alg2SuccessProb D c (groverEQSuccessProb D c (ε / 4))
      (fun h => disagreeDist D h c ≤ ε) (quantumPACBudgetR d ε δ) []
      (classicalEQLearner C d (ε / 4) (δ / 2)) ∧
    (quantumPACOracleCalls d ε δ : ℝ) ≤
      (8 : ℝ) * 10 ^ 10 * (1 / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) * Real.log (1 / ε) ^ 4 ∧
    (quantumPACOracleCalls d ε δ : ℝ) ≤
      (8 : ℝ) * 10 ^ 10 * (1 / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) * Real.log (1 / ε) ^ 9 := by
  have he_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hε4_pos : 0 < ε / 4 := by linarith
  have hε4_le : ε / 4 ≤ Real.exp (-1) := by linarith
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_le : δ / 2 ≤ Real.exp (-1) := by linarith
  -- Part 1: End-to-end PAC success probability ≥ 1 - δ
  have hcl := classicalEQLearner_guarantee C hvc hε4_pos (hε4_le.trans he_le1)
    hδ2_pos (hδ2_le.trans he_le1) hD0 hD1 hcC
  have hgr := groverEQ_is_imperfect_oracle hD0 hD1 c hε4_pos
  have hR_pos : 0 < quantumPACBudgetR d ε δ := by
    dsimp [quantumPACBudgetR, quantumPACBudgetM]; omega
  have hm_ge : 2 * (classicalEQBudget d (ε / 4) (δ / 2) : ℝ) / ((9 : ℝ) / 100) +
      (1 / (2 * ((9 : ℝ) / 100) ^ 2)) * Real.log (1 / (δ / 2)) ≤
      (quantumPACBudgetM d ε δ : ℝ) := by
    have hlog_eq : 1 / (δ / 2) = 2 / δ := by field_simp [hδ0.ne']
    rw [hlog_eq]
    dsimp [quantumPACBudgetM]
    have := Nat.le_ceil (2 * (classicalEQBudget d (ε / 4) (δ / 2) : ℝ) / ((9 : ℝ) / 100) +
      (1 / (2 * ((9 : ℝ) / 100) ^ 2)) * Real.log (2 / δ))
    push_cast; linarith
  have hpac := theorem4_7_adaptive_algorithm2 hD0 c
    (fun h => (hgr.1 h).1) (fun h => (hgr.1 h).2)
    (by norm_num : (0 : ℝ) < 9 / 100) (by norm_num : (9 : ℝ) / 100 ≤ 1)
    hε4_pos hδ2_pos hgr.2.2.1 hR_pos le_rfl hm_ge _ hcl.1 hcl.2
  have hacc : 4 * (ε / 4) = ε := by ring
  have hconf : 1 - 2 * (δ / 2) = 1 - δ := by ring
  rw [hacc, hconf] at hpac
  -- Part 2: Explicit query complexity bound
  let u := Real.log (1 / ε)
  let v := Real.log (1 / δ)
  have hu : 1 ≤ u := by
    have h1 : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have hmul := mul_le_mul_of_nonneg_left hεe (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hv : 1 ≤ v := by
    have h1 : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_left hδe (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_ε4 : Real.log (1 / (ε / 4)) ≤ 3 * u := by
    have heq : 1 / (ε / 4) = 2 ^ (2 : ℕ) * (1 / ε) := by field_simp [hε0.ne']; ring
    rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; linarith
  have hlog_δ2 : Real.log (1 / (δ / 2)) ≤ 2 * v := by
    have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ0.ne']
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hTE_bound := (classicalEQBudget_polylog_bound d hε4_pos hε4_le hδ2_pos hδ2_le).1
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hTE_uv : (classicalEQBudget d (ε / 4) (δ / 2) : ℝ) ≤
      116640000 * ((d : ℝ) + v) * u ^ 4 := by
    have hu4 : Real.log (1 / (ε / 4)) ^ 4 ≤ (3 * u) ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg ((one_le_div hε4_pos).mpr (hε4_le.trans he_le1))) hlog_ε4 4
    have hdv2 : (d : ℝ) + Real.log (1 / (δ / 2)) ≤ 2 * ((d : ℝ) + v) := by linarith
    have h1 : 720000 * ((d : ℝ) + Real.log (1 / (δ / 2))) * Real.log (1 / (ε / 4)) ^ 4 ≤
        720000 * (2 * ((d : ℝ) + v)) * (3 * u) ^ 4 := by
      have hpos1 : 0 ≤ (d : ℝ) + Real.log (1 / (δ / 2)) :=
        add_nonneg hd0 (Real.log_nonneg ((one_le_div hδ2_pos).mpr (hδ2_le.trans he_le1)))
      have hpos2 : 0 ≤ Real.log (1 / (ε / 4)) ^ 4 := by positivity
      have hmul := mul_le_mul hdv2 hu4 hpos2 (by positivity)
      nlinarith
    have h2 : 720000 * (2 * ((d : ℝ) + v)) * (3 * u) ^ 4 =
        116640000 * ((d : ℝ) + v) * u ^ 4 := by ring
    linarith
  have hE_le : ((2 * Nat.ceil (2 / Real.sqrt (ε / 4)) - 1 : ℕ) : ℝ) ≤ 9 * (1 / Real.sqrt ε) := by
    have hcall := (theorem3_2_part1_oracle_calls hε4_pos (Nat.ceil (2 / Real.sqrt (ε / 4))) rfl).2.2
    have hsq : Real.sqrt (ε / 4) = Real.sqrt ε / 2 := by
      rw [Real.sqrt_div hε0.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h4eq : 4 / Real.sqrt (ε / 4) = 8 * (1 / Real.sqrt ε) := by
      rw [hsq]
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
      field_simp [hsq_pos.ne']; ring
    have h1_le : (1 : ℝ) ≤ 1 / Real.sqrt ε := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0), one_mul]
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hεe.trans he_le1)
        _ = 1 := Real.sqrt_one
    linarith
  have hR_le : (quantumPACBudgetR d ε δ : ℝ) ≤ (8 : ℝ) * 10 ^ 9 * ((d : ℝ) + v) * u ^ 4 := by
    have hlog2δ_eq : Real.log (2 / δ) = Real.log (1 / (δ / 2)) := by
      congr 1; field_simp [hδ0.ne']
    have hlog2δ_nonneg : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hm_lt : (quantumPACBudgetM d ε δ : ℝ) <
        2 * (classicalEQBudget d (ε / 4) (δ / 2) : ℝ) / ((9 : ℝ) / 100) +
          (1 / (2 * ((9 : ℝ) / 100) ^ 2)) * Real.log (2 / δ) + 2 := by
      dsimp [quantumPACBudgetM]
      have hlt := Nat.ceil_lt_add_one (by positivity :
        0 ≤ 2 * (classicalEQBudget d (ε / 4) (δ / 2) : ℝ) / ((9 : ℝ) / 100) +
          (1 / (2 * ((9 : ℝ) / 100) ^ 2)) * Real.log (2 / δ))
      push_cast; linarith
    have h1_le : (1 : ℝ) ≤ ((d : ℝ) + v) * u ^ 4 := by
      have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
      nlinarith
    have hv_le : Real.log (2 / δ) ≤ 2 * ((d : ℝ) + v) * u ^ 4 := by
      rw [hlog2δ_eq]
      have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
      nlinarith
    dsimp [quantumPACBudgetR]
    push_cast
    nlinarith
  have hcalls4 :
      (quantumPACOracleCalls d ε δ : ℝ) ≤
        (8 : ℝ) * 10 ^ 10 * (1 / Real.sqrt ε) * ((d : ℝ) + v) * u ^ 4 := by
    unfold quantumPACOracleCalls
    rw [Nat.cast_mul]
    have hprod := mul_le_mul hE_le hR_le (Nat.cast_nonneg _) (by positivity)
    have hnum : 9 * (1 / Real.sqrt ε) * ((8 : ℝ) * 10 ^ 9 * ((d : ℝ) + v) * u ^ 4) ≤
        (8 : ℝ) * 10 ^ 10 * (1 / Real.sqrt ε) * ((d : ℝ) + v) * u ^ 4 := by
      have hpos : 0 ≤ (1 / Real.sqrt ε) * ((d : ℝ) + v) * u ^ 4 := by positivity
      nlinarith
    exact hprod.trans hnum
  refine ⟨hpac, hcalls4, hcalls4.trans ?_⟩
  have hu49 : u ^ 4 ≤ u ^ 9 := pow_le_pow_right₀ hu (by norm_num)
  have hpos : 0 ≤ (8 : ℝ) * 10 ^ 10 * (1 / Real.sqrt ε) * ((d : ℝ) + v) := by positivity
  nlinarith

end QatlibQuantumMachineLearning.Papers.OracleQPAC23
