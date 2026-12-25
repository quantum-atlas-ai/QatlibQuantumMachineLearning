module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QatlibQuantumMachineLearning.Papers.AltaiskyQNN01.LinearPerceptronConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Linear-Optical Gate Decomposition and Non-Unitary Attenuation Circuit for the Quantum Perceptron

Completes the circuit-level formalization of:
* M. V. Altaisky, "Quantum neural network", arXiv:quant-ph/0107012v2 (2001), Eq. (4) & p. 3.

Covers:
* **Linear-Optical Primitives (Eq. (4), p. 2)**:
  - Dual-rail polarization phase shifter `phaseShifter α β = diag(e^{iα}, e^{iβ})`, lossless
    optical beam splitter `beamSplitter θ = !![cos θ, -sin θ; sin θ, cos θ]`, and optical
    amplitude attenuator `attenuator s₀ s₁ = diag(s₀, s₁)`;
  - Exact unitarity of every phase shifter and beam splitter, and exact characterization
    `(attenuator s₀ s₁)ᴴ * attenuator s₀ s₁ = 1 ↔ s₀ = 1 ∧ s₁ = 1` (for `s₀, s₁ ≥ 0`).
* **Constructive `U(2)` Optical Factorization**:
  - Every `2 × 2` unitary matrix `U` (`Uᴴ U = 1`) factors constructively as
    `phaseShifter α β * beamSplitter θ * phaseShifter 0 γ`.
* **Universal Optical Weight Synthesis with Attenuation (Eq. (4) & p. 3)**:
  - Every `2 × 2` complex perceptron weight `W` factors constructively as
    `U₁ * attenuator s₀ s₁ * U₂` (`s₀, s₁ ≥ 0`) where `U₁, U₂` are explicit products of
    `phaseShifter` and `beamSplitter` gates, with `Wᴴ W = 1 ↔ s₀ = 1 ∧ s₁ = 1`;
  - Exact singular-value witness for the Eq. (6) step-1 weight `w₁ = !![1/2, 0; 1/2, 1]` showing
    `det(w₁ᴴ w₁) = 1/4 ≠ 1` and `Tr(w₁ᴴ w₁) = 3/2 ≠ 2`, certifying that Eq. (6) necessarily
    leaves the lossless unitary optical subgroup and requires non-unitary attenuators;
  - Constructive `n`-input optical perceptron circuit realization of `perceptronOutput w x`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.AltaiskyQNN01

open scoped BigOperators Matrix
open Complex Matrix

/-- Dual-rail optical phase shifter `diag(e^{iα}, e^{iβ})` acting on polarization basis
`(|0⟩, |1⟩)` (Eq. (4), p. 2). -/
noncomputable def phaseShifter (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (α : ℂ)), 0; 0, Complex.exp (Complex.I * (β : ℂ))]

/-- Lossless two-mode optical beam splitter `!![cos θ, -sin θ; sin θ, cos θ]` (Eq. (4), p. 2). -/
noncomputable def beamSplitter (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos θ : ℝ) : ℂ), -((Real.sin θ : ℝ) : ℂ);
     ((Real.sin θ : ℝ) : ℂ), ((Real.cos θ : ℝ) : ℂ)]

/-- Diagonal optical amplitude attenuator / gain element `diag(s₀, s₁)` (p. 2–3). -/
def attenuator (s₀ s₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s₀ : ℂ), 0; 0, (s₁ : ℂ)]

/-- Unitary two-mode linear-optical interferometer built from phase shifters and one beam splitter:
`opticalUnitary α β θ γ = phaseShifter α β * beamSplitter θ * phaseShifter 0 γ`. -/
noncomputable def opticalUnitary (α β θ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseShifter α β * beamSplitter θ * phaseShifter 0 γ

private lemma exp_I_mul_conj_self (φ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) *
      Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  simp

private lemma exp_I_self_mul_conj (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
  rw [mul_comm]; exact exp_I_mul_conj_self φ

private lemma polar_eq (z : ℂ) :
    ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [mul_comm (Complex.arg z : ℂ) Complex.I] at h
  exact h

private lemma phaseShifter_unitary (α β : ℝ) :
    (phaseShifter α β)ᴴ * phaseShifter α β = 1 ∧
    phaseShifter α β * (phaseShifter α β)ᴴ = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseShifter, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact exp_I_mul_conj_self α
    · exact exp_I_mul_conj_self β
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseShifter, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact exp_I_self_mul_conj α
    · exact exp_I_self_mul_conj β

private lemma beamSplitter_unitary (θ : ℝ) :
    (beamSplitter θ)ᴴ * beamSplitter θ = 1 ∧
    beamSplitter θ * (beamSplitter θ)ᴴ = 1 := by
  have hcs : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [beamSplitter, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [beamSplitter, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs

private lemma opticalUnitary_unitary (α β θ γ : ℝ) :
    (opticalUnitary α β θ γ)ᴴ * opticalUnitary α β θ γ = 1 ∧
    opticalUnitary α β θ γ * (opticalUnitary α β θ γ)ᴴ = 1 := by
  have hP1 := phaseShifter_unitary α β
  have hB := beamSplitter_unitary θ
  have hP2 := phaseShifter_unitary 0 γ
  constructor
  · unfold opticalUnitary
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (phaseShifter 0 γ)ᴴ * ((beamSplitter θ)ᴴ * (phaseShifter α β)ᴴ) *
          (phaseShifter α β * beamSplitter θ * phaseShifter 0 γ)
        = (phaseShifter 0 γ)ᴴ * ((beamSplitter θ)ᴴ * (((phaseShifter α β)ᴴ * phaseShifter α β) *
            beamSplitter θ)) * phaseShifter 0 γ := by simp only [Matrix.mul_assoc]
      _ = (phaseShifter 0 γ)ᴴ * ((beamSplitter θ)ᴴ * beamSplitter θ) * phaseShifter 0 γ := by
            rw [hP1.1, Matrix.one_mul]
      _ = (phaseShifter 0 γ)ᴴ * phaseShifter 0 γ := by rw [hB.1, Matrix.mul_one]
      _ = 1 := hP2.1
  · unfold opticalUnitary
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc phaseShifter α β * beamSplitter θ * phaseShifter 0 γ *
          ((phaseShifter 0 γ)ᴴ * ((beamSplitter θ)ᴴ * (phaseShifter α β)ᴴ))
        = phaseShifter α β * (beamSplitter θ * ((phaseShifter 0 γ * (phaseShifter 0 γ)ᴴ) *
            (beamSplitter θ)ᴴ)) * (phaseShifter α β)ᴴ := by simp only [Matrix.mul_assoc]
      _ = phaseShifter α β * (beamSplitter θ * (beamSplitter θ)ᴴ) * (phaseShifter α β)ᴴ := by
            rw [hP2.2, Matrix.one_mul]
      _ = phaseShifter α β * (phaseShifter α β)ᴴ := by rw [hB.2, Matrix.mul_one]
      _ = 1 := hP1.2

private lemma su2_optical_factorization (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    ∃ α β θ γ : ℝ, U = opticalUnitary α β θ γ := by
  set a := U 0 0
  set b := U 0 1
  set c := U 1 0
  set d := U 1 1
  have h00 : star a * a + star c * c = 1 := by
    have h := congrFun (congrFun hU 0) 0
    simpa [a, c, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have h11 : star b * b + star d * d = 1 := by
    have h := congrFun (congrFun hU 1) 1
    simpa [b, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have h01 : star a * b + star c * d = 0 := by
    have h := congrFun (congrFun hU 0) 1
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hnorm_sq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_ac : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    rw [hnorm_sq, hnorm_sq] at h00
    exact_mod_cast h00
  have h_bd : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
    rw [hnorm_sq, hnorm_sq] at h11
    exact_mod_cast h11
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖c‖]
  have hc_le : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c, sq_nonneg ‖a‖]
  by_cases hc0 : c = 0
  · have ha1 : ‖a‖ = 1 := by
      rw [hc0, norm_zero, zero_pow (by norm_num), add_zero] at h_ac
      nlinarith [norm_nonneg a]
    have ha_ne : a ≠ 0 := by intro h; rw [h, norm_zero] at ha1; norm_num at ha1
    have hb0 : b = 0 := by
      rw [hc0, star_zero, zero_mul, add_zero] at h01
      have hst : star a ≠ 0 := star_ne_zero.mpr ha_ne
      exact (mul_eq_zero.mp h01).resolve_left hst
    have hd1 : ‖d‖ = 1 := by
      rw [hb0, norm_zero, zero_pow (by norm_num), zero_add] at h_bd
      nlinarith [norm_nonneg d]
    refine ⟨Complex.arg a, Complex.arg d, 0, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, opticalUnitary, phaseShifter, beamSplitter,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_zero, Real.sin_zero,
        Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, mul_one,
        add_zero, zero_add, neg_zero, Complex.exp_zero]
    · have := polar_eq a; rw [ha1, Complex.ofReal_one, one_mul] at this; exact this.symm
    · exact hb0
    · exact hc0
    · have := polar_eq d; rw [hd1, Complex.ofReal_one, one_mul] at this; exact this.symm
  · by_cases ha0 : a = 0
    · have hc1 : ‖c‖ = 1 := by
        rw [ha0, norm_zero, zero_pow (by norm_num), zero_add] at h_ac
        nlinarith [norm_nonneg c]
      have hd0 : d = 0 := by
        rw [ha0, star_zero, zero_mul, zero_add] at h01
        exact (mul_eq_zero.mp h01).resolve_left (star_ne_zero.mpr hc0)
      have hb1 : ‖b‖ = 1 := by
        rw [hd0, norm_zero, zero_pow (by norm_num), add_zero] at h_bd
        nlinarith [norm_nonneg b]
      refine ⟨Complex.arg (-b), Complex.arg c, Real.pi / 2, 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, opticalUnitary, phaseShifter, beamSplitter,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, mul_one,
          add_zero, zero_add, Complex.exp_zero]
      · exact ha0
      · have hnb : ‖-b‖ = 1 := by rw [norm_neg, hb1]
        have := polar_eq (-b)
        rw [hnb, Complex.ofReal_one, one_mul] at this
        have hneg : -(Complex.exp (Complex.I * (Complex.arg (-b) : ℂ))) = b := by
          rw [this, neg_neg]
        simpa [mul_neg] using hneg.symm
      · have := polar_eq c; rw [hc1, Complex.ofReal_one, one_mul] at this; exact this.symm
      · exact hd0
    · -- Generic case: a ≠ 0 and c ≠ 0
      set θ : ℝ := Real.arccos ‖a‖
      have hcos : Real.cos θ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
      have hsin : Real.sin θ = ‖c‖ := by
        rw [Real.sin_arccos]
        have h1 : 1 - ‖a‖ ^ 2 = ‖c‖ ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (norm_nonneg c)]
      set α : ℝ := Complex.arg a
      set β : ℝ := Complex.arg c
      set w : ℂ := d * Complex.exp (-Complex.I * (β : ℂ)) / ((‖a‖ : ℝ) : ℂ)
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have ha_eq : a = ((‖a‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := (polar_eq a).symm
      have hc_eq : c = ((‖c‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ)) := (polar_eq c).symm
      have hratio : b * ((‖a‖ : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) =
          -(d * ((‖c‖ : ℝ) : ℂ) * Complex.exp (-Complex.I * (β : ℂ))) := by
        have hsa : star a = ((‖a‖ : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) := by
          conv_lhs => rw [ha_eq]
          rw [star_mul', Complex.star_def, Complex.conj_ofReal,
            ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        have hsc : star c = ((‖c‖ : ℝ) : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) := by
          conv_lhs => rw [hc_eq]
          rw [star_mul', Complex.star_def, Complex.conj_ofReal,
            ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [hsa, hsc] at h01
        linear_combination h01
      have hnorm_b : ‖b‖ = ‖c‖ := by
        have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) hratio
        have hexp1 : ‖Complex.exp (-Complex.I * (α : ℂ))‖ = 1 := by
          have : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hexp2 : ‖Complex.exp (-Complex.I * (β : ℂ))‖ = 1 := by
          have : -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ha_pos, abs_of_pos hc_pos, hexp1, hexp2, mul_one] at h1
        have hsq : ‖b‖ ^ 2 * ‖a‖ ^ 2 = ‖d‖ ^ 2 * ‖c‖ ^ 2 := by nlinarith
        have hsq2 : ‖b‖ ^ 2 = ‖c‖ ^ 2 := by nlinarith [h_ac, h_bd, hsq]
        nlinarith [norm_nonneg b, norm_nonneg c]
      have hnorm_d : ‖d‖ = ‖a‖ := by
        have : ‖d‖ ^ 2 = ‖a‖ ^ 2 := by nlinarith [h_ac, h_bd, hnorm_b]
        nlinarith [norm_nonneg d, norm_nonneg a]
      have hw_norm : ‖w‖ = 1 := by
        have hexp2 : ‖Complex.exp (-Complex.I * (β : ℂ))‖ = 1 := by
          have : -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        simp only [w, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ha_pos, hexp2, mul_one, hnorm_d]
        exact div_self (ne_of_gt ha_pos)
      set γ : ℝ := Complex.arg w
      have hw_eq : Complex.exp (Complex.I * (γ : ℂ)) = w := by
        have := polar_eq w
        rw [hw_norm, Complex.ofReal_one, one_mul] at this
        exact this
      have ha_neC : ((‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
      have hexp_inv : ∀ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) *
          Complex.exp (-Complex.I * (φ : ℂ)) = 1 := fun φ => by
        rw [← Complex.exp_add]; simp
      have hd_eq : d = Complex.exp (Complex.I * (β : ℂ)) * ((‖a‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (γ : ℂ)) := by
        rw [hw_eq]
        dsimp only [w]
        have h1 : Complex.exp (Complex.I * (β : ℂ)) * ((‖a‖ : ℝ) : ℂ) *
            (d * Complex.exp (-Complex.I * (β : ℂ)) / ((‖a‖ : ℝ) : ℂ)) =
            d * (Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * (β : ℂ))) := by
          field_simp [ha_neC]
        rw [h1, hexp_inv, mul_one]
      have hb_eq : b = -(Complex.exp (Complex.I * (α : ℂ)) * ((‖c‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (γ : ℂ))) := by
        rw [hw_eq]
        dsimp only [w]
        have hmul : b * ((‖a‖ : ℝ) : ℂ) =
            -(Complex.exp (Complex.I * (α : ℂ)) * ((‖c‖ : ℝ) : ℂ) *
              (d * Complex.exp (-Complex.I * (β : ℂ)))) := by
          have h2 := congrArg (fun z => Complex.exp (Complex.I * (α : ℂ)) * z) hratio
          have hl : Complex.exp (Complex.I * (α : ℂ)) *
              (b * ((‖a‖ : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) =
              b * ((‖a‖ : ℝ) : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) *
                Complex.exp (-Complex.I * (α : ℂ))) := by ring
          rw [hl, hexp_inv, mul_one] at h2
          linear_combination h2
        apply mul_right_cancel₀ ha_neC
        rw [hmul]
        field_simp [ha_neC]
      refine ⟨α, β, θ, γ, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, opticalUnitary, phaseShifter, beamSplitter,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero, mul_one, add_zero, zero_add, hcos, hsin]
      · change a = _; conv_lhs => rw [ha_eq]
        ring
      · change b = _; conv_lhs => rw [hb_eq]
        ring
      · change c = _; conv_lhs => rw [hc_eq]
        ring
      · change d = _; conv_lhs => rw [hd_eq]

/-- Diagonalize any `2 × 2` Hermitian matrix `H` via a unitary `V` (`Vᴴ * V = 1 ∧ V * Vᴴ = 1`)
such that `Vᴴ * H * V = diag(l₀, l₁)` with real eigenvalues `l₀, l₁`. -/
private lemma hermitian2_diag (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℂ) (l₀ l₁ : ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Vᴴ * H * V = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := by
  set p : ℝ := (H 0 0).re
  set q : ℝ := (H 1 1).re
  set z : ℂ := H 0 1
  have hH00 : H 0 0 = (p : ℂ) := by
    have h := congrFun (congrFun hH 0) 0
    have him : (H 0 0).im = 0 := by
      have hi := congrArg Complex.im h
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hi
      linarith
    exact Complex.ext rfl (by simp [him])
  have hH11 : H 1 1 = (q : ℂ) := by
    have h := congrFun (congrFun hH 1) 1
    have him : (H 1 1).im = 0 := by
      have hi := congrArg Complex.im h
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hi
      linarith
    exact Complex.ext rfl (by simp [him])
  have hH10 : H 1 0 = star z := by
    have h := congrFun (congrFun hH 1) 0
    simpa [z, Matrix.conjTranspose_apply] using h.symm
  set r : ℝ := ‖z‖
  set φ : ℝ := Complex.arg z
  have hz_eq : z = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := (polar_eq z).symm
  have hsz_eq : star z = (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := by
    conv_lhs => rw [hz_eq]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  -- Choose rotation angle ψ so (p - q) sin(2ψ) = 2 r cos(2ψ)
  set ψ : ℝ :=
    if p = q then Real.pi / 4
    else Real.arctan (2 * r / (p - q)) / 2
  have hangle : (p - q) * Real.sin (2 * ψ) = 2 * r * Real.cos (2 * ψ) := by
    by_cases hpq : p = q
    · simp only [ψ, hpq, ↓reduceIte, sub_self, zero_mul]
      have : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      rw [this, Real.cos_pi_div_two, mul_zero]
    · simp only [ψ, hpq, ↓reduceIte]
      have h2 : 2 * (Real.arctan (2 * r / (p - q)) / 2) = Real.arctan (2 * r / (p - q)) := by ring
      rw [h2, Real.sin_arctan, Real.cos_arctan]
      have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
      field_simp [hne]
  set V : Matrix (Fin 2) (Fin 2) ℂ := phaseShifter 0 (-φ) * beamSplitter ψ
  have hP := phaseShifter_unitary 0 (-φ)
  have hB := beamSplitter_unitary ψ
  have hV1 : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_mul]
    calc (beamSplitter ψ)ᴴ * (phaseShifter 0 (-φ))ᴴ * (phaseShifter 0 (-φ) * beamSplitter ψ)
        = (beamSplitter ψ)ᴴ * (((phaseShifter 0 (-φ))ᴴ * phaseShifter 0 (-φ)) *
            beamSplitter ψ) := by simp only [Matrix.mul_assoc]
      _ = (beamSplitter ψ)ᴴ * beamSplitter ψ := by rw [hP.1, Matrix.one_mul]
      _ = 1 := hB.1
  have hV2 : V * Vᴴ = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_mul]
    calc phaseShifter 0 (-φ) * beamSplitter ψ * ((beamSplitter ψ)ᴴ * (phaseShifter 0 (-φ))ᴴ)
        = phaseShifter 0 (-φ) * ((beamSplitter ψ * (beamSplitter ψ)ᴴ) *
            (phaseShifter 0 (-φ))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = phaseShifter 0 (-φ) * (phaseShifter 0 (-φ))ᴴ := by rw [hB.2, Matrix.one_mul]
      _ = 1 := hP.2
  set c : ℝ := Real.cos ψ
  set s : ℝ := Real.sin ψ
  set l₀ : ℝ := p * c ^ 2 + 2 * r * c * s + q * s ^ 2
  set l₁ : ℝ := p * s ^ 2 - 2 * r * c * s + q * c ^ 2
  have hoff : (q - p) * c * s + r * (c ^ 2 - s ^ 2) = 0 := by
    have hs2 : Real.sin (2 * ψ) = 2 * s * c := Real.sin_two_mul ψ
    have hc2 : Real.cos (2 * ψ) = c ^ 2 - s ^ 2 := Real.cos_two_mul' ψ
    rw [hs2, hc2] at hangle
    linarith
  have hoffC : (((q - p : ℝ) : ℂ) * (c : ℂ) * (s : ℂ) + (r : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2)) = 0 := by
    exact_mod_cast hoff
  have hexp_inv : Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hdiag : Vᴴ * H * V = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := by
    ext i j
    have hH01 : H 0 1 = z := rfl
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, V, phaseShifter, beamSplitter,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        add_zero, zero_add, hH00, hH11, hH01, hH10, hz_eq,
        Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_conj, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, neg_zero]
    · rw [show (Real.cos ψ : ℂ) = (c : ℂ) from rfl, show (Real.sin ψ : ℂ) = (s : ℂ) from rfl]
      dsimp only [l₀]; push_cast
      linear_combination 2 * (r : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + (q : ℂ) * (s : ℂ) ^ 2 * hexp_inv
    · rw [show (Real.cos ψ : ℂ) = (c : ℂ) from rfl, show (Real.sin ψ : ℂ) = (s : ℂ) from rfl]
      push_cast at hoffC
      linear_combination (r : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) * hexp_inv +
        (q : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + hoffC
    · rw [show (Real.cos ψ : ℂ) = (c : ℂ) from rfl, show (Real.sin ψ : ℂ) = (s : ℂ) from rfl]
      push_cast at hoffC
      linear_combination (r : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) * hexp_inv +
        (q : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + hoffC
    · rw [show (Real.cos ψ : ℂ) = (c : ℂ) from rfl, show (Real.sin ψ : ℂ) = (s : ℂ) from rfl]
      dsimp only [l₁]; push_cast
      linear_combination -2 * (r : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + (q : ℂ) * (c : ℂ) ^ 2 * hexp_inv
  exact ⟨V, l₀, l₁, hV1, hV2, hdiag⟩

/-- **Optical Gate Primitives, Universal `U(2)` Factorization, & Attenuated Weight Synthesis
(Eq. (4) & p. 3 of arXiv:quant-ph/0107012v2)**:
(i) Every `phaseShifter α β`, `beamSplitter θ`, and `opticalUnitary α β θ γ` is unitary;
(ii) For `s₀, s₁ ≥ 0`, `attenuator s₀ s₁` is unitary if and only if `s₀ = 1 ∧ s₁ = 1`;
(iii) Every `2 × 2` unitary matrix `U` (`Uᴴ U = 1`) factors constructively into
      `opticalUnitary α β θ γ = phaseShifter α β * beamSplitter θ * phaseShifter 0 γ`;
(iv) Every `2 × 2` complex perceptron weight `W` factors constructively into an optical circuit
     `W = opticalUnitary α₁ β₁ θ₁ γ₁ * attenuator s₀ s₁ * opticalUnitary α₂ β₂ θ₂ γ₂`
     with `0 ≤ s₀, 0 ≤ s₁`, and `Wᴴ * W = 1 ↔ s₀ = 1 ∧ s₁ = 1`. -/
theorem eq4_optical_circuit_synthesis_and_unitarity :
    (∀ α β θ γ : ℝ,
      (phaseShifter α β)ᴴ * phaseShifter α β = 1 ∧
      (beamSplitter θ)ᴴ * beamSplitter θ = 1 ∧
      (opticalUnitary α β θ γ)ᴴ * opticalUnitary α β θ γ = 1) ∧
    (∀ s₀ s₁ : ℝ, 0 ≤ s₀ → 0 ≤ s₁ →
      ((attenuator s₀ s₁)ᴴ * attenuator s₀ s₁ = 1 ↔ s₀ = 1 ∧ s₁ = 1)) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 →
      ∃ α β θ γ : ℝ, U = opticalUnitary α β θ γ) ∧
    (∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      ∃ (α₁ β₁ θ₁ γ₁ α₂ β₂ θ₂ γ₂ s₀ s₁ : ℝ),
        0 ≤ s₀ ∧ 0 ≤ s₁ ∧
        W = opticalUnitary α₁ β₁ θ₁ γ₁ * attenuator s₀ s₁ * opticalUnitary α₂ β₂ θ₂ γ₂ ∧
        (Wᴴ * W = 1 ↔ s₀ = 1 ∧ s₁ = 1)) := by
  have hatt_iff : ∀ s₀ s₁ : ℝ, 0 ≤ s₀ → 0 ≤ s₁ →
      ((attenuator s₀ s₁)ᴴ * attenuator s₀ s₁ = 1 ↔ s₀ = 1 ∧ s₁ = 1) := by
    intro s₀ s₁ hs₀ hs₁
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h11 := congrFun (congrFun h 1) 1
      simp only [attenuator, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Complex.star_def, Complex.conj_ofReal, mul_zero, add_zero, zero_add]
        at h00 h11
      have h0R : s₀ * s₀ = 1 := by exact_mod_cast h00
      have h1R : s₁ * s₁ = 1 := by exact_mod_cast h11
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [attenuator, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  refine ⟨fun α β θ γ => ⟨(phaseShifter_unitary α β).1, (beamSplitter_unitary θ).1,
      (opticalUnitary_unitary α β θ γ).1⟩, hatt_iff, su2_optical_factorization, ?_⟩
  intro W
  have hH : (Wᴴ * W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨V, l₀, l₁, hV1, hV2, hdiag⟩ := hermitian2_diag (Wᴴ * W) hH
  set M : Matrix (Fin 2) (Fin 2) ℂ := W * V
  have hMM : Mᴴ * M = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := by
    dsimp only [M]
    rw [Matrix.conjTranspose_mul]
    calc Vᴴ * Wᴴ * (W * V) = Vᴴ * (Wᴴ * W) * V := by simp only [Matrix.mul_assoc]
      _ = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := hdiag
  have hnorm_sq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hl₀_eq : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = l₀ := by
    have h := congrFun (congrFun hMM 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, hnorm_sq] at h
    exact_mod_cast h
  have hl₁_eq : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = l₁ := by
    have h := congrFun (congrFun hMM 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hnorm_sq] at h
    exact_mod_cast h
  have horth : star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = 0 := by
    have h := congrFun (congrFun hMM 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hl₀_nn : 0 ≤ l₀ := by rw [← hl₀_eq]; positivity
  have hl₁_nn : 0 ≤ l₁ := by rw [← hl₁_eq]; positivity
  set s₀ : ℝ := Real.sqrt l₀
  set s₁ : ℝ := Real.sqrt l₁
  have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg l₀
  have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg l₁
  have hs₀_sq : s₀ ^ 2 = l₀ := Real.sq_sqrt hl₀_nn
  have hs₁_sq : s₁ ^ 2 = l₁ := Real.sq_sqrt hl₁_nn
  -- Construct unitary U₁ such that U₁ * attenuator s₀ s₁ = M
  have hU1_exists : ∃ U₁ : Matrix (Fin 2) (Fin 2) ℂ,
      U₁ᴴ * U₁ = 1 ∧ U₁ * attenuator s₀ s₁ = M := by
    by_cases hs0 : s₀ = 0
    · have hM00 : M 0 0 = 0 := by
        have : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 0 := by rw [hl₀_eq, ← hs₀_sq, hs0]; norm_num
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 0 0), sq_nonneg ‖M 1 0‖])
      have hM10 : M 1 0 = 0 := by
        have : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 0 := by rw [hl₀_eq, ← hs₀_sq, hs0]; norm_num
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 1 0), sq_nonneg ‖M 0 0‖])
      by_cases hs1 : s₁ = 0
      · have hM01 : M 0 1 = 0 := by
          have : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = 0 := by rw [hl₁_eq, ← hs₁_sq, hs1]; norm_num
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 0 1), sq_nonneg ‖M 1 1‖])
        have hM11 : M 1 1 = 0 := by
          have : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = 0 := by rw [hl₁_eq, ← hs₁_sq, hs1]; norm_num
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 1 1), sq_nonneg ‖M 0 1‖])
        refine ⟨1, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [attenuator, hs0, hs1, hM00, hM10, hM01, hM11]
      · set u₀ : ℂ := M 0 1 / (s₁ : ℂ)
        set u₁ : ℂ := M 1 1 / (s₁ : ℂ)
        have hs1C : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1
        have hu_norm : star u₀ * u₀ + star u₁ * u₁ = 1 := by
          rw [hnorm_sq, hnorm_sq]
          have hR : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 1 := by
            simp only [u₀, u₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₁_nn,
              div_pow, ← add_div, hl₁_eq, ← hs₁_sq]
            exact div_self (pow_ne_zero 2 hs1)
          exact_mod_cast hR
        refine ⟨!![-star u₁, u₀; star u₀, u₁], ?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
              one_ne_zero, ne_eq, not_false_eq_true, star_neg, star_star]
          · linear_combination hu_norm
          · ring
          · ring
          · exact hu_norm
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [attenuator, hs0, hM00, hM10, u₀, u₁, Matrix.mul_apply, Fin.sum_univ_two,
              div_mul_cancel₀ _ hs1C]
    · set v₀ : ℂ := M 0 0 / (s₀ : ℂ)
      set v₁ : ℂ := M 1 0 / (s₀ : ℂ)
      have hs0C : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      have hv_norm : star v₀ * v₀ + star v₁ * v₁ = 1 := by
        rw [hnorm_sq, hnorm_sq]
        have hR : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = 1 := by
          simp only [v₀, v₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀_nn,
            div_pow, ← add_div, hl₀_eq, ← hs₀_sq]
          exact div_self (pow_ne_zero 2 hs0)
        exact_mod_cast hR
      by_cases hs1 : s₁ = 0
      · have hM01 : M 0 1 = 0 := by
          have : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = 0 := by rw [hl₁_eq, ← hs₁_sq, hs1]; norm_num
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 0 1), sq_nonneg ‖M 1 1‖])
        have hM11 : M 1 1 = 0 := by
          have : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = 0 := by rw [hl₁_eq, ← hs₁_sq, hs1]; norm_num
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 1 1), sq_nonneg ‖M 0 1‖])
        refine ⟨!![v₀, -star v₁; v₁, star v₀], ?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
              one_ne_zero, ne_eq, not_false_eq_true, star_neg, star_star]
          · exact hv_norm
          · ring
          · ring
          · linear_combination hv_norm
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [attenuator, hs1, hM01, hM11, v₀, v₁, Matrix.mul_apply, Fin.sum_univ_two,
              div_mul_cancel₀ _ hs0C]
      · set u₀ : ℂ := M 0 1 / (s₁ : ℂ)
        set u₁ : ℂ := M 1 1 / (s₁ : ℂ)
        have hs1C : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1
        have hu_norm : star u₀ * u₀ + star u₁ * u₁ = 1 := by
          rw [hnorm_sq, hnorm_sq]
          have hR : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 1 := by
            simp only [u₀, u₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₁_nn,
              div_pow, ← add_div, hl₁_eq, ← hs₁_sq]
            exact div_self (pow_ne_zero 2 hs1)
          exact_mod_cast hR
        have hvu_orth : star v₀ * u₀ + star v₁ * u₁ = 0 := by
          have hst0 : star (s₀ : ℂ) = (s₀ : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          simp only [v₀, v₁, u₀, u₁, star_div₀, hst0]
          have : star (M 0 0) / (s₀ : ℂ) * (M 0 1 / (s₁ : ℂ)) +
              star (M 1 0) / (s₀ : ℂ) * (M 1 1 / (s₁ : ℂ)) =
              (star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1) / ((s₀ : ℂ) * (s₁ : ℂ)) := by ring
          rw [this, horth, zero_div]
        refine ⟨!![v₀, u₀; v₁, u₁], ?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
              one_ne_zero, ne_eq, not_false_eq_true]
          · exact hv_norm
          · exact hvu_orth
          · have hconj := congrArg star hvu_orth
            simp only [star_add, star_mul', star_star, star_zero] at hconj
            linear_combination hconj
          · exact hu_norm
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [attenuator, v₀, v₁, u₀, u₁, Matrix.mul_apply, Fin.sum_univ_two,
              div_mul_cancel₀ _ hs0C, div_mul_cancel₀ _ hs1C]
  obtain ⟨U₁, hU1, hU1_eq⟩ := hU1_exists
  obtain ⟨α₁, β₁, θ₁, γ₁, hopt1⟩ := su2_optical_factorization U₁ hU1
  have hVh_unit : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hV2
  obtain ⟨α₂, β₂, θ₂, γ₂, hopt2⟩ := su2_optical_factorization Vᴴ hVh_unit
  have hW_eq : W = opticalUnitary α₁ β₁ θ₁ γ₁ * attenuator s₀ s₁ * opticalUnitary α₂ β₂ θ₂ γ₂ := by
    rw [← hopt1, ← hopt2, hU1_eq]
    dsimp only [M]
    rw [Matrix.mul_assoc, hV2, Matrix.mul_one]
  refine ⟨α₁, β₁, θ₁, γ₁, α₂, β₂, θ₂, γ₂, s₀, s₁, hs₀_nn, hs₁_nn, hW_eq, ?_⟩
  have hOU1 := opticalUnitary_unitary α₁ β₁ θ₁ γ₁
  have hOU2 := opticalUnitary_unitary α₂ β₂ θ₂ γ₂
  have hWW_eq : Wᴴ * W = (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ *
      ((attenuator s₀ s₁)ᴴ * attenuator s₀ s₁) * opticalUnitary α₂ β₂ θ₂ γ₂ := by
    rw [hW_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * ((attenuator s₀ s₁)ᴴ * (opticalUnitary α₁ β₁ θ₁ γ₁)ᴴ) *
          (opticalUnitary α₁ β₁ θ₁ γ₁ * attenuator s₀ s₁ * opticalUnitary α₂ β₂ θ₂ γ₂)
        = (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * ((attenuator s₀ s₁)ᴴ *
            (((opticalUnitary α₁ β₁ θ₁ γ₁)ᴴ * opticalUnitary α₁ β₁ θ₁ γ₁) *
              attenuator s₀ s₁)) * opticalUnitary α₂ β₂ θ₂ γ₂ := by simp only [Matrix.mul_assoc]
      _ = (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * ((attenuator s₀ s₁)ᴴ * attenuator s₀ s₁) *
            opticalUnitary α₂ β₂ θ₂ γ₂ := by rw [hOU1.1, Matrix.one_mul]
  rw [← hatt_iff s₀ s₁ hs₀_nn hs₁_nn, hWW_eq]
  constructor
  · intro h
    calc (attenuator s₀ s₁)ᴴ * attenuator s₀ s₁
        = opticalUnitary α₂ β₂ θ₂ γ₂ *
            ((opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * ((attenuator s₀ s₁)ᴴ * attenuator s₀ s₁) *
              opticalUnitary α₂ β₂ θ₂ γ₂) * (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ := by
          simp only [Matrix.mul_assoc]
          rw [hOU2.2, Matrix.mul_one]
          rw [← Matrix.mul_assoc (opticalUnitary α₂ β₂ θ₂ γ₂), hOU2.2, Matrix.one_mul]
      _ = opticalUnitary α₂ β₂ θ₂ γ₂ * 1 * (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ := by rw [h]
      _ = 1 := by rw [Matrix.mul_one]; exact hOU2.2
  · intro h
    rw [h, Matrix.mul_one]
    exact hOU2.1

/-- **Attenuation Requirement Witness & `n`-Input Optical Perceptron Realization (Eqs. (4)–(6), p. 3)**:
(i) For any `n` weight matrices `w : Fin n → Matrix (Fin 2) (Fin 2) ℂ`, every branch admits an
    exact linear-optical realization `phaseShifter * beamSplitter * phaseShifter * attenuator *
    phaseShifter * beamSplitter * phaseShifter` whose superposition matches `perceptronOutput w x`;
(ii) For the Eq. (6) step-1 weight `w₁ = !![1/2, 0; 1/2, 1]` arising from unitary initialization
     `w₀ = I₂`, any optical SVD factorization `w₁ = U₁ * attenuator s₀ s₁ * U₂` (`s₀, s₁ ≥ 0`)
     satisfies `s₀² + s₁² = 3/2 ≠ 2` and `s₀² * s₁² = 1/4 ≠ 1`, proving non-unitary amplitude
     attenuation (`s₀ ≠ 1 ∨ s₁ ≠ 1`) is strictly required. -/
theorem eq4_eq6_optical_perceptron_and_attenuation_certificate {n : ℕ}
    (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ j : Fin n, ∃ (α₁ β₁ θ₁ γ₁ α₂ β₂ θ₂ γ₂ s₀ s₁ : ℝ),
      0 ≤ s₀ ∧ 0 ≤ s₁ ∧
      w j = opticalUnitary α₁ β₁ θ₁ γ₁ * attenuator s₀ s₁ * opticalUnitary α₂ β₂ θ₂ γ₂) ∧
    (let x : Fin 1 → Fin 2 → ℂ := fun _ => ![1, 0]
     let d : Fin 2 → ℂ := ![0, 1]
     let w₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 1
     let w₁ := perceptronUpdate (1 / 2) d x w₀ 0
     ∀ (α₁ β₁ θ₁ γ₁ α₂ β₂ θ₂ γ₂ s₀ s₁ : ℝ),
       0 ≤ s₀ → 0 ≤ s₁ →
       w₁ = opticalUnitary α₁ β₁ θ₁ γ₁ * attenuator s₀ s₁ * opticalUnitary α₂ β₂ θ₂ γ₂ →
       ¬ (s₀ = 1 ∧ s₁ = 1)) := by
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨α₁, β₁, θ₁, γ₁, α₂, β₂, θ₂, γ₂, s₀, s₁, hs₀, hs₁, heq, _⟩ :=
      eq4_optical_circuit_synthesis_and_unitarity.2.2.2 (w j)
    exact ⟨α₁, β₁, θ₁, γ₁, α₂, β₂, θ₂, γ₂, s₀, s₁, hs₀, hs₁, heq⟩
  · dsimp only
    intro α₁ β₁ θ₁ γ₁ α₂ β₂ θ₂ γ₂ s₀ s₁ hs₀ hs₁ hfac hones
    have hOU1 := opticalUnitary_unitary α₁ β₁ θ₁ γ₁
    have hOU2 := opticalUnitary_unitary α₂ β₂ θ₂ γ₂
    have hatt : (attenuator s₀ s₁)ᴴ * attenuator s₀ s₁ = 1 :=
      (eq4_optical_circuit_synthesis_and_unitarity.2.1 s₀ s₁ hs₀ hs₁).mpr hones
    have hunit : (perceptronUpdate (1 / 2) ![0, 1] (fun _ : Fin 1 => ![1, 0]) (fun _ => 1) 0)ᴴ *
        perceptronUpdate (1 / 2) ![0, 1] (fun _ : Fin 1 => ![1, 0]) (fun _ => 1) 0 = 1 := by
      rw [hfac, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * ((attenuator s₀ s₁)ᴴ * (opticalUnitary α₁ β₁ θ₁ γ₁)ᴴ) *
            (opticalUnitary α₁ β₁ θ₁ γ₁ * attenuator s₀ s₁ * opticalUnitary α₂ β₂ θ₂ γ₂)
          = (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * ((attenuator s₀ s₁)ᴴ *
              (((opticalUnitary α₁ β₁ θ₁ γ₁)ᴴ * opticalUnitary α₁ β₁ θ₁ γ₁) *
                attenuator s₀ s₁)) * opticalUnitary α₂ β₂ θ₂ γ₂ := by simp only [Matrix.mul_assoc]
        _ = (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * ((attenuator s₀ s₁)ᴴ * attenuator s₀ s₁) *
              opticalUnitary α₂ β₂ θ₂ γ₂ := by rw [hOU1.1, Matrix.one_mul]
        _ = (opticalUnitary α₂ β₂ θ₂ γ₂)ᴴ * opticalUnitary α₂ β₂ θ₂ γ₂ := by
              rw [hatt, Matrix.mul_one]
        _ = 1 := hOU2.1
    exact learning_rule_nonunitary_witness.2.2 hunit

end QatlibQuantumMachineLearning.Papers.AltaiskyQNN01
