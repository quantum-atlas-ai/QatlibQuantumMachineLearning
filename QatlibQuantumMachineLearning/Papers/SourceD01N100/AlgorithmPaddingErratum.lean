module

public import Mathlib.Basic.Real.Basic

/-!
# Confirmed Typo Erratum for Singh et al. (2026)

arXiv:2604.03469v1, p. 3 Eq. (8) vs p. 5 Algorithm line 5.
-/

section E001

@[expose] public section

namespace RecurrentQFeatureMapRC26E001

/-!
# Erratum e001: Algorithm 1 line 5 applies `U†` to the unpadded feedback vector

Fixed edition 2604.03469v1. Eq. (8) (`p3-18`) reads `U_t = U†(Π(z̃_{t−1})) U(x_t)` with `Π` the
padding operation of `p3-19`, and the supplementary Algorithm (`p11-10`) line 5 applies
`U†(Π(z̃_{t−1}))`. The main-text Algorithm (`p5-1`), the mechanism behind every main-text result
(`p4-4`), instead applies `U†(z̃_{t−1})`. `p3-31`: for CPMap the feedback section needs more
parameters than qubits, so `z̃` is zero-padded; for ZZFeatureMap the counts match and no padding
is needed.

Both literal texts are kept. The target only records, for a feature map `U` whose feedback
section consumes `d` real parameters (the same `d` for `U†`) and a scaled feedback
`zt ∈ ℝ^{n_q}` (Eq. 7), which of the two literal calls is well-formed and what it evaluates to.
-/

/-- Zero-padding `Π` of `p3-19`: the `nq`-vector `z` is extended to a `d`-vector by zeros.
`z` occupies the first `nq` coordinates; an extension requires `nq ≤ d`. -/
def pad {nq d : ℕ} (z : Fin nq → ℝ) : Fin d → ℝ :=
  fun i => if h : (i : ℕ) < nq then z ⟨i, h⟩ else 0

/-- Typed reading of a literal pseudocode call `U(v)` where `U` takes `d` real parameters and
`v` has `m` coordinates (`m` is passed explicitly as the arity of `v`). The call parses only if
`m = d`, i.e. the argument already has the parameter count; no padding is inserted. Its value is
then `U` applied to `v` along that identification. -/
def evaluatesTo {d : ℕ} {α : Type} (U : (Fin d → ℝ) → α) (m : ℕ) (v : Fin m → ℝ) (w : α) : Prop :=
  ∃ h : m = d, w = U (h ▸ v)

/-- Erratum obligation e001 (anchors `p3-18`, `p3-19`, `p3-31`, `p4-4`, `p5-1`, `p11-10`).
Within the two regimes of `p3-31` (`nq ≤ d`), for every feature map `U : (Fin d → ℝ) → α` and
every scaled feedback vector `zt : Fin nq → ℝ`:

* Eq. (8) / supplementary Algorithm line 5: `U(Π zt)`, a `d`-vector argument, is well-formed
  and evaluates to `U (pad zt)`.
* Main-text Algorithm line 5: `U(zt)`, an `nq`-vector argument, is well-formed with value `w`
  iff `nq = d` (the ZZFeatureMap case, where it coincides with Eq. (8)) and `w = U (pad zt)`.
  In the CPMap case `nq < d` the literal call has no value. -/
def Candidate : Prop :=
  (∀ (nq d : ℕ), nq ≤ d → ∀ (α : Type) (U : (Fin d → ℝ) → α) (zt : Fin nq → ℝ) (w : α),
      evaluatesTo U d (pad zt) w ↔ w = U (pad zt)) ∧
    (∀ (nq d : ℕ), nq ≤ d → ∀ (α : Type) (U : (Fin d → ℝ) → α) (zt : Fin nq → ℝ) (w : α),
      evaluatesTo U nq zt w ↔ nq = d ∧ w = U (pad zt))

end RecurrentQFeatureMapRC26E001

end

/-- Confirmed typo erratum e001 (§III, p. 5, Algorithm line 5 vs p. 3 Eq. (8)): Algorithm line 5 applies U†(z̃_{t-1}) without padding Π, which only matches U†'s input dimension when n_q = d (failing for CPMap where d > n_q). -/
public theorem QatlibQuantumMachineLearning.Papers.SourceD01N100.alg1_unpadded_feedback_dimension_mismatch : RecurrentQFeatureMapRC26E001.Candidate := by
  constructor
  · intro nq d hn α U zt w
    constructor
    · rintro ⟨_, hw⟩
      exact hw
    · intro hw
      exact ⟨rfl, hw⟩
  · intro nq d hn α U zt w
    constructor
    · rintro ⟨h, hw⟩
      subst h
      have hpad : RecurrentQFeatureMapRC26E001.pad zt = zt := by
        funext i
        simp [RecurrentQFeatureMapRC26E001.pad]
      rw [hpad]
      exact ⟨rfl, hw⟩
    · rintro ⟨h, hw⟩
      subst h
      have hpad : RecurrentQFeatureMapRC26E001.pad zt = zt := by
        funext i
        simp [RecurrentQFeatureMapRC26E001.pad]
      rw [hpad] at hw
      exact ⟨rfl, hw⟩

end E001
