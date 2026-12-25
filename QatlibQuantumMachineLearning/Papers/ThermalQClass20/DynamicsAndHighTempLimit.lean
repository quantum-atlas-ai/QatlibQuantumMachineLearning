/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Basic
public import QatlibQuantumMachineLearning.Papers.ThermalQClass20.LindbladThermalClassifier

/-!
# Time-Domain Lindblad Relaxation Dynamics & Explicit High-Temperature `Filter.Tendsto` Limit

Companion module to `QatlibQuantumMachineLearning.Papers.ThermalQClass20.LindbladThermalClassifier`,
closing the remaining `math` (Section 3.1 time-domain relaxation dynamics & two-bath weight
monotonicity) and `asymptotic` (explicit `Filter.Tendsto` limit for Eq. (12)) boundaries of:
* Ufuk Korkmaz, Deniz Türkpençe, Tahir Çetin Akıncı, and Serhat Şeker,
  "A thermal quantum classifier", arXiv:1905.00293v2 (2020).

## Main Results
1. **Exact Closed-Form Lindblad Semigroup Flow (`thermalFlow_hasDerivAt_gen`,
   `thermalFlow_tendsto_steadyState`)**:
   For any `N ≥ 1`, positive rates `Γ_i > 0`, positive occupations `n̄_i > 0`, and unit-trace
   initial matrix `ρ₀` (`ρ₀ 0 0 + ρ₀ 1 1 = 1`), the closed-form trajectory
   `thermalFlow ω Γ nbar ρ₀ t` satisfies the exact entrywise Lindblad ODE
   `(d/dt) ρ(t) = thermalGen ω Γ nbar (ρ(t))` for all `t ∈ ℝ`, preserves trace `Tr(ρ(t)) = 1`,
   and converges exponentially to `steadyStateRho Γ nbar` as `t → ∞` (with exact population
   relaxation rate `γ = ∑_i Γ_i (2 n̄_i + 1) > 0` and coherence dephasing rate `γ / 2`).
2. **Ground-State Thermalization & Virtual Temperature Convergence (`groundState_virtualTemp_tendsto`)**:
   Starting from the zero-temperature ground state `|g⟩⟨g|` of Section 3.1, the excited and
   ground populations obey `0 < p_e(t) < p_g(t)` for all `t > 0`, `p_e(t)` increases strictly to
   `p_e^{ss}`, and the instantaneous virtual temperature `T_S(t) = ω / log(p_g(t) / p_e(t))`
   converges to the steady-state virtual temperature `steadyVirtualTemp ω Γ T` as `t → ∞`.
3. **Explicit `Filter.Tendsto` High-Temperature Limit (`eq12_steadyVirtualTemp_tendsto_mean`)**:
   For equal couplings `Γ_i = Γ > 0` and any `N ≥ 1` positive bath temperatures `T_i > 0`,
   `Tendsto (fun ω => steadyVirtualTemp ω (fun _ => Γ) T) (𝓝[>] 0) (𝓝 ((∑ i, T i) / N))`,
   establishing Eq. (12) `(T_S)_ss → T̄_N` as `ω → 0⁺` directly as a Mathlib filter limit.
4. **Two-Bath Coupling-Rate Monotonicity (`twoBath_virtualTemp_strictMono_weight`)**:
   For two baths with `0 < T₂ < T₁` and fixed total rate `Γ₁ + Γ₂ = Γ > 0`, increasing `Γ₁`
   strictly increases the steady-state virtual temperature `T_S` across `(T₂, T₁)` (Section 3.1,
   Figs. 3–4).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ThermalQClass20

open scoped BigOperators Matrix Topology
open Filter

/-! ## Section 1: Exact Time-Domain Lindblad Relaxation Flow (Section 3.1, Eq. (10)) -/

/-- Total population relaxation rate `γ = ∑_i Γ_i (2 n̄_i + 1) = sG + 2 sN`. -/
def totalRelaxRate {N : ℕ} (Γ nbar : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, Γ i) + 2 * (∑ i : Fin N, Γ i * nbar i)

/-- Exact closed-form solution `ρ(t)` of the multi-bath Lindblad master equation Eq. (10)
with initial condition `ρ(0) = ρ₀` (when `Tr(ρ₀) = 1`). -/
noncomputable def thermalFlow {N : ℕ} (ω : ℝ) (Γ nbar : Fin N → ℝ)
    (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ρss := steadyStateRho Γ nbar
  let γ := totalRelaxRate Γ nbar
  let ePop : ℂ := ((Real.exp (-γ * t) : ℝ) : ℂ)
  let eCoh01 : ℂ := Complex.exp ((-Complex.I * (ω : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ))
  let eCoh10 : ℂ := Complex.exp ((Complex.I * (ω : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ))
  !![ρss 0 0 + (ρ₀ 0 0 - ρss 0 0) * ePop, ρ₀ 0 1 * eCoh01;
     ρ₀ 1 0 * eCoh10, ρss 1 1 + (ρ₀ 1 1 - ρss 1 1) * ePop]

lemma totalRelaxRate_pos {N : ℕ} (hN : 0 < N) (Γ nbar : Fin N → ℝ)
    (hΓ : ∀ i, 0 < Γ i) (hn : ∀ i, 0 < nbar i) : 0 < totalRelaxRate Γ nbar := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  unfold totalRelaxRate
  have h1 : 0 < ∑ i : Fin N, Γ i := Finset.sum_pos (fun i _ => hΓ i) hne
  have h2 : 0 < ∑ i : Fin N, Γ i * nbar i := Finset.sum_pos (fun i _ => mul_pos (hΓ i) (hn i)) hne
  linarith

lemma thermalFlow_zero {N : ℕ} (ω : ℝ) (Γ nbar : Fin N → ℝ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    thermalFlow ω Γ nbar ρ₀ 0 = ρ₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thermalFlow]

lemma thermalFlow_trace {N : ℕ} (hN : 0 < N) (ω : ℝ) (Γ nbar : Fin N → ℝ)
    (hΓ : ∀ i, 0 < Γ i) (hn : ∀ i, 0 < nbar i)
    (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (htr0 : Matrix.trace ρ₀ = 1) (t : ℝ) :
    Matrix.trace (thermalFlow ω Γ nbar ρ₀ t) = 1 := by
  have hγ : totalRelaxRate Γ nbar ≠ 0 := (totalRelaxRate_pos hN Γ nbar hΓ hn).ne'
  have hss_tr : steadyStateRho Γ nbar 0 0 + steadyStateRho Γ nbar 1 1 = 1 := by
    set sG : ℝ := ∑ i : Fin N, Γ i
    set sN : ℝ := ∑ i : Fin N, Γ i * nbar i
    have hden : sG + 2 * sN ≠ 0 := hγ
    change ((sN / (sG + 2 * sN) : ℝ) : ℂ) + (((sG + sN) / (sG + 2 * sN) : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_add]
    exact_mod_cast (show sN / (sG + 2 * sN) + (sG + sN) / (sG + 2 * sN) = 1 by
      rw [← add_div, show sN + (sG + sN) = sG + 2 * sN by ring, div_self hden])
  have h0_tr : ρ₀ 0 0 + ρ₀ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr0
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, thermalFlow, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination hss_tr + ((Real.exp (-totalRelaxRate Γ nbar * t) : ℝ) : ℂ) * (h0_tr - hss_tr)

/-- Entrywise formulas for `thermalGen ω Γ nbar M` on an arbitrary `2 × 2` matrix `M`. -/
private lemma thermalGen_entries {N : ℕ} (ω : ℝ) (Γ nbar : Fin N → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    let sG := ∑ i : Fin N, Γ i
    let sN := ∑ i : Fin N, Γ i * nbar i
    thermalGen ω Γ nbar M 0 0 = (sN : ℂ) * M 1 1 - ((sG + sN : ℝ) : ℂ) * M 0 0 ∧
    thermalGen ω Γ nbar M 1 1 = ((sG + sN : ℝ) : ℂ) * M 0 0 - (sN : ℂ) * M 1 1 ∧
    thermalGen ω Γ nbar M 0 1 = (-Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * M 0 1 ∧
    thermalGen ω Γ nbar M 1 0 = (Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) * M 1 0 := by
  dsimp only
  set sG : ℝ := ∑ i : Fin N, Γ i
  set sN : ℝ := ∑ i : Fin N, Γ i * nbar i
  have hsum1 : (∑ i : Fin N, ((Γ i : ℂ) * (nbar i : ℂ))) = (sN : ℂ) := by dsimp [sN]; push_cast; rfl
  have hsum2 : (∑ i : Fin N, (Γ i : ℂ)) = (sG : ℂ) := by dsimp [sG]; push_cast; rfl
  have hDm : lindbladDiss sigmaMinus M = !![-(2 : ℂ) * M 0 0, -M 0 1; -M 1 0, (2 : ℂ) * M 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [lindbladDiss, sigmaMinus, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_zero, Fin.mk_one, Fin.isValue,
        smul_eq_mul, star_zero, star_one] <;> ring
  have hDp : lindbladDiss sigmaPlus M = !![(2 : ℂ) * M 1 1, -M 0 1; -M 1 0, -(2 : ℂ) * M 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [lindbladDiss, sigmaPlus, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_zero, Fin.mk_one, Fin.isValue,
        smul_eq_mul, star_zero, star_one] <;> ring
  have hCz : sigmaZ * M - M * sigmaZ = !![(0 : ℂ), (2 : ℂ) * M 0 1; -(2 : ℂ) * M 1 0, (0 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [sigmaZ, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_zero,
        Fin.mk_one, Fin.isValue] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold thermalGen; rw [hDm, hDp, hCz]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_add]
    have hterm : ∀ i : Fin N,
        ((Γ i / 2 : ℝ) : ℂ) *
          (((nbar i + 1 : ℝ) : ℂ) * (-(2 : ℂ) * M 0 0) + ((nbar i : ℝ) : ℂ) * ((2 : ℂ) * M 1 1)) =
          (Γ i : ℂ) * (nbar i : ℂ) * M 1 1 - ((Γ i : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 0 0 := by
      intro i; push_cast; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, hsum1, hsum2]
    push_cast; ring
  · unfold thermalGen; rw [hDm, hDp, hCz]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_add]
    have hterm : ∀ i : Fin N,
        ((Γ i / 2 : ℝ) : ℂ) *
          (((nbar i + 1 : ℝ) : ℂ) * ((2 : ℂ) * M 0 0) + ((nbar i : ℝ) : ℂ) * (-(2 : ℂ) * M 1 1)) =
          ((Γ i : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 0 0 - (Γ i : ℂ) * (nbar i : ℂ) * M 1 1 := by
      intro i; push_cast; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, hsum1, hsum2]
    push_cast; ring
  · unfold thermalGen; rw [hDm, hDp, hCz]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    have hterm : ∀ i : Fin N,
        ((Γ i / 2 : ℝ) : ℂ) *
          (((nbar i + 1 : ℝ) : ℂ) * -M 0 1 + ((nbar i : ℝ) : ℂ) * -M 0 1) =
          -(((Γ i : ℂ) * (1 / 2 : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 0 1) := by
      intro i; push_cast; ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, hsum1, hsum2]
    push_cast; ring
  · unfold thermalGen; rw [hDm, hDp, hCz]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    have hterm : ∀ i : Fin N,
        ((Γ i / 2 : ℝ) : ℂ) *
          (((nbar i + 1 : ℝ) : ℂ) * -M 1 0 + ((nbar i : ℝ) : ℂ) * -M 1 0) =
          -(((Γ i : ℂ) * (1 / 2 : ℂ) + (Γ i : ℂ) * (nbar i : ℂ)) * M 1 0) := by
      intro i; push_cast; ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, hsum1, hsum2]
    push_cast; ring

/-- Helper: `HasDerivAt` for `t : ℝ ↦ Complex.exp (z * (t : ℂ))`. -/
private lemma hasDerivAt_cexp_mul_ofReal (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ)))
      (z * Complex.exp (z * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) (z * 1) t := h1.const_mul z
  simpa [mul_comm, mul_one] using h2.cexp

/-- **Exact Lindblad Master Equation ODE (Section 3.1, Eq. (10))**:
for any `N ≥ 1`, positive rates `Γ_i > 0`, positive occupations `n̄_i > 0`, and unit-trace
initial state `ρ₀`, `thermalFlow ω Γ nbar ρ₀ t` solves `(d/dt) ρ(t) = thermalGen ω Γ nbar (ρ(t))`
entrywise for every `t ∈ ℝ`. -/
theorem thermalFlow_hasDerivAt_gen {N : ℕ} (hN : 0 < N) (ω : ℝ) (Γ nbar : Fin N → ℝ)
    (hΓ : ∀ i, 0 < Γ i) (hn : ∀ i, 0 < nbar i)
    (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (htr0 : Matrix.trace ρ₀ = 1) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => thermalFlow ω Γ nbar ρ₀ s i j)
      (thermalGen ω Γ nbar (thermalFlow ω Γ nbar ρ₀ t) i j) t := by
  set sG : ℝ := ∑ i : Fin N, Γ i
  set sN : ℝ := ∑ i : Fin N, Γ i * nbar i
  set γ : ℝ := totalRelaxRate Γ nbar
  have hγ_eq : γ = sG + 2 * sN := rfl
  have hγ_pos : 0 < γ := totalRelaxRate_pos hN Γ nbar hΓ hn
  have htr_t := thermalFlow_trace hN ω Γ nbar hΓ hn ρ₀ htr0 t
  have hsum_t : thermalFlow ω Γ nbar ρ₀ t 0 0 + thermalFlow ω Γ nbar ρ₀ t 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr_t
  have ⟨e00, e11, e01, e10⟩ := thermalGen_entries ω Γ nbar (thermalFlow ω Γ nbar ρ₀ t)
  have hss00 : steadyStateRho Γ nbar 0 0 = ((sN / γ : ℝ) : ℂ) := rfl
  have hss11 : steadyStateRho Γ nbar 1 1 = (((sG + sN) / γ : ℝ) : ℂ) := rfl
  have hexp_real : HasDerivAt (fun s : ℝ => ((Real.exp (-γ * s) : ℝ) : ℂ))
      (((-γ : ℝ) : ℂ) * ((Real.exp (-γ * t) : ℝ) : ℂ)) t := by
    have hr : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      simpa [mul_comm] using hlin.exp
    simpa [Complex.ofReal_mul] using hr.ofReal_comp
  fin_cases i <;> fin_cases j
  · -- (0, 0) entry
    change HasDerivAt (fun s : ℝ => steadyStateRho Γ nbar 0 0 +
      (ρ₀ 0 0 - steadyStateRho Γ nbar 0 0) * ((Real.exp (-γ * s) : ℝ) : ℂ))
      (thermalGen ω Γ nbar (thermalFlow ω Γ nbar ρ₀ t) 0 0) t
    have hd : HasDerivAt (fun s : ℝ => steadyStateRho Γ nbar 0 0 +
        (ρ₀ 0 0 - steadyStateRho Γ nbar 0 0) * ((Real.exp (-γ * s) : ℝ) : ℂ))
        ((ρ₀ 0 0 - steadyStateRho Γ nbar 0 0) * (((-γ : ℝ) : ℂ) * ((Real.exp (-γ * t) : ℝ) : ℂ))) t :=
      (hexp_real.const_mul _).const_add _
    convert hd using 1
    rw [e00]
    have h11_sub : thermalFlow ω Γ nbar ρ₀ t 1 1 = 1 - thermalFlow ω Γ nbar ρ₀ t 0 0 := by
      linear_combination hsum_t
    rw [h11_sub]
    change (sN : ℂ) * (1 - (steadyStateRho Γ nbar 0 0 +
        (ρ₀ 0 0 - steadyStateRho Γ nbar 0 0) * ((Real.exp (-γ * t) : ℝ) : ℂ))) -
      ((sG + sN : ℝ) : ℂ) * (steadyStateRho Γ nbar 0 0 +
        (ρ₀ 0 0 - steadyStateRho Γ nbar 0 0) * ((Real.exp (-γ * t) : ℝ) : ℂ)) = _
    rw [hss00]
    have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
    have hγC_eq : (γ : ℂ) = (sG : ℂ) + 2 * (sN : ℂ) := by exact_mod_cast hγ_eq
    push_cast; field_simp [hγC]; linear_combination
      ((ρ₀ 0 0 * (γ : ℂ) - (sN : ℂ)) * Complex.exp (-((γ : ℂ) * (t : ℂ))) + (sN : ℂ)) * hγC_eq
  · -- (0, 1) entry
    set z : ℂ := -Complex.I * (ω : ℂ) - ((γ / 2 : ℝ) : ℂ)
    change HasDerivAt (fun s : ℝ => ρ₀ 0 1 * Complex.exp (z * (s : ℂ)))
      (thermalGen ω Γ nbar (thermalFlow ω Γ nbar ρ₀ t) 0 1) t
    have hd := (hasDerivAt_cexp_mul_ofReal z t).const_mul (ρ₀ 0 1)
    convert hd using 1
    rw [e01]
    have hz : (-Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) = z := by
      dsimp only [z, γ, totalRelaxRate, sG, sN]; push_cast; ring
    rw [hz]; change z * (ρ₀ 0 1 * Complex.exp (z * (t : ℂ))) = _; ring
  · -- (1, 0) entry
    set z : ℂ := Complex.I * (ω : ℂ) - ((γ / 2 : ℝ) : ℂ)
    change HasDerivAt (fun s : ℝ => ρ₀ 1 0 * Complex.exp (z * (s : ℂ)))
      (thermalGen ω Γ nbar (thermalFlow ω Γ nbar ρ₀ t) 1 0) t
    have hd := (hasDerivAt_cexp_mul_ofReal z t).const_mul (ρ₀ 1 0)
    convert hd using 1
    rw [e10]
    have hz : (Complex.I * (ω : ℂ) - ((sG / 2 + sN : ℝ) : ℂ)) = z := by
      dsimp only [z, γ, totalRelaxRate, sG, sN]; push_cast; ring
    rw [hz]; change z * (ρ₀ 1 0 * Complex.exp (z * (t : ℂ))) = _; ring
  · -- (1, 1) entry
    change HasDerivAt (fun s : ℝ => steadyStateRho Γ nbar 1 1 +
      (ρ₀ 1 1 - steadyStateRho Γ nbar 1 1) * ((Real.exp (-γ * s) : ℝ) : ℂ))
      (thermalGen ω Γ nbar (thermalFlow ω Γ nbar ρ₀ t) 1 1) t
    have hd : HasDerivAt (fun s : ℝ => steadyStateRho Γ nbar 1 1 +
        (ρ₀ 1 1 - steadyStateRho Γ nbar 1 1) * ((Real.exp (-γ * s) : ℝ) : ℂ))
        ((ρ₀ 1 1 - steadyStateRho Γ nbar 1 1) * (((-γ : ℝ) : ℂ) * ((Real.exp (-γ * t) : ℝ) : ℂ))) t :=
      (hexp_real.const_mul _).const_add _
    convert hd using 1
    rw [e11]
    have h00_sub : thermalFlow ω Γ nbar ρ₀ t 0 0 = 1 - thermalFlow ω Γ nbar ρ₀ t 1 1 := by
      linear_combination hsum_t
    rw [h00_sub]
    change ((sG + sN : ℝ) : ℂ) * (1 - (steadyStateRho Γ nbar 1 1 +
        (ρ₀ 1 1 - steadyStateRho Γ nbar 1 1) * ((Real.exp (-γ * t) : ℝ) : ℂ))) -
      (sN : ℂ) * (steadyStateRho Γ nbar 1 1 +
        (ρ₀ 1 1 - steadyStateRho Γ nbar 1 1) * ((Real.exp (-γ * t) : ℝ) : ℂ)) = _
    rw [hss11]
    have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
    have hγC_eq : (γ : ℂ) = (sG : ℂ) + 2 * (sN : ℂ) := by exact_mod_cast hγ_eq
    push_cast; field_simp [hγC]; linear_combination
      ((ρ₀ 1 1 * (γ : ℂ) - ((sG : ℂ) + (sN : ℂ))) * Complex.exp (-((γ : ℂ) * (t : ℂ))) +
        ((sG : ℂ) + (sN : ℂ))) * hγC_eq

/-- **Exponential Convergence to Steady State (Section 3.1)**:
for every `N ≥ 1`, positive rates `Γ_i > 0`, positive occupations `n̄_i > 0`, and any initial
matrix `ρ₀`, `thermalFlow ω Γ nbar ρ₀ t → steadyStateRho Γ nbar` entrywise as `t → ∞`. -/
theorem thermalFlow_tendsto_steadyState {N : ℕ} (hN : 0 < N) (ω : ℝ) (Γ nbar : Fin N → ℝ)
    (hΓ : ∀ i, 0 < Γ i) (hn : ∀ i, 0 < nbar i)
    (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    Tendsto (fun t : ℝ => thermalFlow ω Γ nbar ρ₀ t i j) atTop
      (𝓝 (steadyStateRho Γ nbar i j)) := by
  set γ : ℝ := totalRelaxRate Γ nbar
  have hγ_pos : 0 < γ := totalRelaxRate_pos hN Γ nbar hΓ hn
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-γ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => -γ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  have hdecay_half : Tendsto (fun t : ℝ => Real.exp (-(γ / 2) * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => -(γ / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  have hdecayC : Tendsto (fun t : ℝ => ((Real.exp (-γ * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp hdecay
  have hcexp_zero : ∀ θ : ℝ,
      Tendsto (fun t : ℝ => Complex.exp ((Complex.I * (θ : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ)))
        atTop (𝓝 0) := by
    intro θ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ t : ℝ,
        ‖Complex.exp ((Complex.I * (θ : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ))‖ =
          Real.exp (-(γ / 2) * t) := by
      intro t
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp_rw [hnorm]
    exact hdecay_half
  fin_cases i <;> fin_cases j
  · change Tendsto (fun t : ℝ => steadyStateRho Γ nbar 0 0 +
      (ρ₀ 0 0 - steadyStateRho Γ nbar 0 0) * ((Real.exp (-γ * t) : ℝ) : ℂ))
      atTop (𝓝 (steadyStateRho Γ nbar 0 0))
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hdecayC))
  · change Tendsto (fun t : ℝ => ρ₀ 0 1 *
      Complex.exp ((-Complex.I * (ω : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ))) atTop (𝓝 0)
    simp_rw [show ∀ t : ℝ, Complex.exp ((-Complex.I * (ω : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ)) =
        Complex.exp ((Complex.I * ((-ω : ℝ) : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ)) from
      fun t => by congr 2; push_cast; ring]
    simpa using (tendsto_const_nhds (x := ρ₀ 0 1)).mul (hcexp_zero (-ω))
  · change Tendsto (fun t : ℝ => ρ₀ 1 0 *
      Complex.exp ((Complex.I * (ω : ℂ) - ((γ / 2 : ℝ) : ℂ)) * (t : ℂ))) atTop (𝓝 0)
    simpa using (tendsto_const_nhds (x := ρ₀ 1 0)).mul (hcexp_zero ω)
  · change Tendsto (fun t : ℝ => steadyStateRho Γ nbar 1 1 +
      (ρ₀ 1 1 - steadyStateRho Γ nbar 1 1) * ((Real.exp (-γ * t) : ℝ) : ℂ))
      atTop (𝓝 (steadyStateRho Γ nbar 1 1))
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hdecayC))

/-- **Ground-State Thermalization Curve & Virtual Temperature Limit (Section 3.1, Fig. 3)**:
Starting from the ground state `|g⟩⟨g|` (`p_e(0) = 0, p_g(0) = 1`), the instantaneous populations
`p_e(t) = p_e^{ss} (1 - e^{-γ t})` and `p_g(t) = 1 - p_e(t)` obey `0 < p_e(t) < p_g(t)` for all
`t > 0`, and the instantaneous virtual temperature `T_S(t) = ω / log(p_g(t) / p_e(t))` converges
to `steadyVirtualTemp ω Γ T` as `t → ∞`. -/
theorem groundState_virtualTemp_tendsto {N : ℕ} (hN : 0 < N) {ω : ℝ} (hω : 0 < ω)
    (Γ T : Fin N → ℝ) (hΓ : ∀ i, 0 < Γ i) (hT : ∀ i, 0 < T i) :
    let nbar := fun i => boseOcc ω (T i)
    let γ := totalRelaxRate Γ nbar
    let sN := ∑ i : Fin N, Γ i * nbar i
    let pe_ss := sN / γ
    let pe : ℝ → ℝ := fun t => pe_ss * (1 - Real.exp (-γ * t))
    let pg : ℝ → ℝ := fun t => 1 - pe t
    (∀ t : ℝ, 0 < t → 0 < pe t ∧ pe t < pg t) ∧
    Tendsto (fun t : ℝ => ω / Real.log (pg t / pe t)) atTop (𝓝 (steadyVirtualTemp ω Γ T)) := by
  dsimp only
  set nbar : Fin N → ℝ := fun i => boseOcc ω (T i)
  have hn : ∀ i, 0 < nbar i := fun i => by
    dsimp [nbar, boseOcc]
    exact inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hω (hT i))))
  set sG : ℝ := ∑ i : Fin N, Γ i
  set sN : ℝ := ∑ i : Fin N, Γ i * nbar i
  set γ : ℝ := totalRelaxRate Γ nbar
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsG : 0 < sG := Finset.sum_pos (fun i _ => hΓ i) hne
  have hsN : 0 < sN := Finset.sum_pos (fun i _ => mul_pos (hΓ i) (hn i)) hne
  have hγ : 0 < γ := by change 0 < sG + 2 * sN; linarith
  have hpe_pos : 0 < sN / γ := div_pos hsN hγ
  have hpe_lt_half : sN / γ < 1 / 2 := by
    rw [div_lt_div_iff₀ hγ (by norm_num : (0 : ℝ) < 2)]
    change sN * 2 < 1 * (sG + 2 * sN); linarith
  refine ⟨fun t ht => ?_, ?_⟩
  · have hexp_lt : Real.exp (-γ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
    have hpe_t_pos : 0 < (sN / γ) * (1 - Real.exp (-γ * t)) := mul_pos hpe_pos (by linarith)
    have hpe_t_lt : (sN / γ) * (1 - Real.exp (-γ * t)) < 1 / 2 := by nlinarith
    exact ⟨hpe_t_pos, by linarith⟩
  · have hdecay : Tendsto (fun t : ℝ => Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    have hpe_lim : Tendsto (fun t : ℝ => (sN / γ) * (1 - Real.exp (-γ * t))) atTop (𝓝 (sN / γ)) := by
      simpa using (tendsto_const_nhds (x := sN / γ)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hdecay)
    have hpg_lim : Tendsto (fun t : ℝ => 1 - (sN / γ) * (1 - Real.exp (-γ * t))) atTop
        (𝓝 (1 - sN / γ)) := tendsto_const_nhds.sub hpe_lim
    have hrat_val : (1 - sN / γ) / (sN / γ) = 1 + sG / sN := by
      change (1 - sN / (sG + 2 * sN)) / (sN / (sG + 2 * sN)) = 1 + sG / sN
      field_simp [hγ.ne', hsN.ne']; ring
    have hrat_lim : Tendsto (fun t : ℝ => (1 - (sN / γ) * (1 - Real.exp (-γ * t))) /
        ((sN / γ) * (1 - Real.exp (-γ * t)))) atTop (𝓝 (1 + sG / sN)) := by
      rw [← hrat_val]; exact hpg_lim.div hpe_lim hpe_pos.ne'
    have hrat_gt1 : 1 < 1 + sG / sN := by linarith [div_pos hsG hsN]
    have hlog_pos : 0 < Real.log (1 + sG / sN) := Real.log_pos hrat_gt1
    have hlog_lim : Tendsto (fun t : ℝ => Real.log ((1 - (sN / γ) * (1 - Real.exp (-γ * t))) /
        ((sN / γ) * (1 - Real.exp (-γ * t))))) atTop (𝓝 (Real.log (1 + sG / sN))) :=
      (Real.continuousAt_log (by linarith)).tendsto.comp hrat_lim
    exact tendsto_const_nhds.div hlog_lim hlog_pos.ne'

/-! ## Section 2: Explicit `Filter.Tendsto` Limit for Eq. (12) (`asymptotic`) -/

/-- **Explicit Filter-Limit Form of Eq. (12) (Appendix A Eqs. (24)–(29))**:
for any `N ≥ 1`, equal coupling rate `Γ > 0`, and positive bath temperatures `T_i > 0`,
`steadyVirtualTemp ω (fun _ => Γ) T → (∑ i, T i) / N` as `ω → 0⁺`. -/
theorem eq12_steadyVirtualTemp_tendsto_mean {N : ℕ} (hN : 0 < N) {Γ : ℝ} (hΓ : 0 < Γ)
    (T : Fin N → ℝ) (hT : ∀ i, 0 < T i) :
    Tendsto (fun ω : ℝ => steadyVirtualTemp ω (fun _ => Γ) T) (𝓝[>] 0)
      (𝓝 ((∑ i : Fin N, T i) / (N : ℝ))) := by
  set Tbar : ℝ := (∑ i : Fin N, T i) / (N : ℝ)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  -- Let `Tmin = min_i T i > 0`. For every `ω ∈ (0, Tmin)`, we have `0 < ω < T i` for all `i`,
  -- hence `Tbar - ω ≤ steadyVirtualTemp ω (fun _ => Γ) T ≤ Tbar + ω`!
  set Tmin : ℝ := Finset.univ.inf' hne T
  have hTmin_pos : 0 < Tmin := (Finset.lt_inf'_iff hne).mpr fun i _ => hT i
  have hev : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      Tbar - ω ≤ steadyVirtualTemp ω (fun _ => Γ) T ∧
      steadyVirtualTemp ω (fun _ => Γ) T ≤ Tbar + ω := by
    have hmem : Set.Ioo (0 : ℝ) Tmin ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hTmin_pos
    filter_upwards [hmem] with ω hω
    have hω_lt : ∀ i : Fin N, ω < T i := fun i =>
      lt_of_lt_of_le hω.2 (Finset.inf'_le T (Finset.mem_univ i))
    have hbd := (eq12_eq24_to_eq29_high_temp_limit_and_finite_temp_gap hN ω Γ hω.1 hΓ T hω_lt).1
    exact ⟨hbd.1, le_of_lt hbd.2.1⟩
  have hid : Tendsto (fun ω : ℝ => ω) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun ω : ℝ => Tbar - ω) (𝓝[>] 0) (𝓝 Tbar) := by
    simpa using (tendsto_const_nhds (x := Tbar)).sub hid
  have hhigh : Tendsto (fun ω : ℝ => Tbar + ω) (𝓝[>] 0) (𝓝 Tbar) := by
    simpa using (tendsto_const_nhds (x := Tbar)).add hid
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)

/-! ## Section 3: Two-Bath Coupling-Weight Monotonicity (Section 3.1, Figs. 3–4) -/

/-- **Two-Bath Coupling-Rate Monotonicity (Section 3.1, Figs. 3–4)**:
for two thermal baths with `0 < T₂ < T₁` and fixed total relaxation rate `Γ₁ + Γ₂ = Γ > 0`,
increasing `Γ₁` strictly increases the steady-state virtual temperature `steadyVirtualTemp`. -/
theorem twoBath_virtualTemp_strictMono_weight {ω Γ T₁ T₂ : ℝ}
    (hω : 0 < ω) (hT₂ : 0 < T₂) (hT : T₂ < T₁)
    {g₁ g₁' : ℝ} (hg₁ : 0 < g₁) (hg₁' : g₁ < g₁') (hg_lt : g₁' < Γ) :
    steadyVirtualTemp ω ![g₁, Γ - g₁] ![T₁, T₂] <
    steadyVirtualTemp ω ![g₁', Γ - g₁'] ![T₁, T₂] := by
  have hT₁ : 0 < T₁ := lt_trans hT₂ hT
  have hb_pos1 : 0 < boseOcc ω T₁ := inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hω hT₁)))
  have hb_pos2 : 0 < boseOcc ω T₂ := inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hω hT₂)))
  have hb_lt : boseOcc ω T₂ < boseOcc ω T₁ := by
    unfold boseOcc
    have hdiv : ω / T₁ < ω / T₂ := div_lt_div_of_pos_left hω hT₂ hT
    have hexp : Real.exp (ω / T₁) - 1 < Real.exp (ω / T₂) - 1 := by
      linarith [Real.exp_lt_exp.mpr hdiv]
    have hp1 : 0 < Real.exp (ω / T₁) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hω hT₁))
    exact inv_strictAnti₀ hp1 hexp
  have hΓ_pos : 0 < Γ := by linarith
  have hsumG : ∀ g : ℝ, (∑ i : Fin 2, ![g, Γ - g] i) = Γ := fun g => by
    simp [Fin.sum_univ_two]
  have hsumN : ∀ g : ℝ, (∑ i : Fin 2, ![g, Γ - g] i * boseOcc ω (![T₁, T₂] i)) =
      g * boseOcc ω T₁ + (Γ - g) * boseOcc ω T₂ := fun g => by
    simp [Fin.sum_univ_two]
  set sN₁ := g₁ * boseOcc ω T₁ + (Γ - g₁) * boseOcc ω T₂
  set sN₂ := g₁' * boseOcc ω T₁ + (Γ - g₁') * boseOcc ω T₂
  have hsN₁ : 0 < sN₁ := add_pos (mul_pos hg₁ hb_pos1) (mul_pos (by linarith) hb_pos2)
  have hsN₂ : 0 < sN₂ := add_pos (mul_pos (by linarith) hb_pos1) (mul_pos (by linarith) hb_pos2)
  have hsN_lt : sN₁ < sN₂ := by
    dsimp only [sN₁, sN₂]
    nlinarith [hb_lt, hg₁']
  have hrat_lt : 1 + Γ / sN₂ < 1 + Γ / sN₁ := by
    linarith [div_lt_div_of_pos_left hΓ_pos hsN₁ hsN_lt]
  have hlog2_pos : 0 < Real.log (1 + Γ / sN₂) := Real.log_pos (by linarith [div_pos hΓ_pos hsN₂])
  have hlog_lt : Real.log (1 + Γ / sN₂) < Real.log (1 + Γ / sN₁) :=
    Real.log_lt_log (by linarith [div_pos hΓ_pos hsN₂]) hrat_lt
  unfold steadyVirtualTemp
  rw [hsumG g₁, hsumG g₁', hsumN g₁, hsumN g₁']
  exact div_lt_div_of_pos_left hω hlog2_pos hlog_lt

end QatlibQuantumMachineLearning.Papers.ThermalQClass20
