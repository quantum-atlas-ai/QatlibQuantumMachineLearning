/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.BandQKSim25.SeparableRxBandwidthMoments

/-!
# Product-Kernel Integral Operator Spectrum & Largest Eigenvalue `η_max = λ₊ⁿ` (Eqs. (B17)–(B19), (14))

Companion module to `QatlibQuantumMachineLearning.Papers.BandQKSim25.SeparableRxBandwidthMoments`,
closing `c005` (both `math` and `asymptotic`) of Flórez-Ablan, Roth, and Schnabel,
*On the similarity of bandwidth-tuned quantum kernels and classical kernels*
(`arXiv:2503.05602v3`, 28 Jul 2025):

- Defines the `n`-qubit product probability measure `uniProd n = Measure.pi (fun _ : Fin n => uni)`
  on `Fin n → ℝ` and the `n`-qubit product kernel integral operator
  `(rxOpProd n a f)(x) = ∫ y, (∏ j : Fin n, cos²(a (x j - y j) / 2)) * f y ∂(uniProd n)`.
- **Forward multiplicativity (Eq. (B17))**: for any `n`-tuple of single-qubit integrable
  eigenfunctions `g : Fin n → ℝ → ℝ` with eigenvalues `μ : Fin n → ℝ`, the product function
  `x ↦ ∏ j, g j (x j)` is an eigenfunction of `rxOpProd n a` with eigenvalue `∏ j, μ j`,
  yielding every product eigenvalue `λ₁^{n₁} λ₂^{n₂} λ₃^{n₃} λ₄^{n₄}` (`n₁ + n₂ + n₃ + n₄ = n`,
  with `λ₄ = 0` for functions orthogonal to `span{1, cos(ax), sin(ax)}`).
- **Complete spectral classification & largest eigenvalue (Eqs. (B17)–(B19))**:
  proves unconditionally for EVERY `a ∈ ℝ` and `n : ℕ` that:
  1. Every nonzero eigenvalue `η` of `rxOpProd n a` on an integrable function `f ≢ 0` is a
     product `∏ j : Fin n, eigVal a (τ j)` for some `τ : Fin n → Fin 3` drawn from the three
     one-qubit eigenvalues `{lambdaMax a, lambdaMin a, lambda2 a}`!
  2. Every eigenvalue `η` satisfies `η ≤ (lambdaMax a) ^ n`, and `(lambdaMax a) ^ n` is
     attained by a concrete nonzero continuous product eigenfunction (for `a = 0` by `1`;
     for `a ≠ 0` by `x ↦ ∏ j, v₀(x j)` where `v₀ = 1` if `sinc(πa) = 0` else `eigenVec a (lambdaMax a)`).
- **Asymptotic limits of the `n`-qubit operator's largest eigenvalue (Eq. (14))**:
  combines the exact `n`-qubit spectral characterization `η_max(a, n) = (lambdaMax a) ^ n` with
  `lambdaMax_pow_tendsto`, proving `η_max(a, n) → 1` as `a → 0` and `η_max(a, n) → (1 / 2) ^ n`
  as `a → ∞` for the genuine `n`-qubit product integral operator!
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.BandQKSim25

open scoped BigOperators Real Topology
open Filter MeasureTheory

/-! ## Section 1: Product Measure and `n`-Qubit Kernel Integral Operator -/

/-- `n`-qubit product uniform probability measure on `[-π, π]^n ⊂ (Fin n → ℝ)`. -/
noncomputable def uniProd (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => uni

instance (n : ℕ) : IsProbabilityMeasure (uniProd n) := by
  unfold uniProd; infer_instance

/-- `n`-qubit separable `R_x` product kernel `K_n(a; x, y) = ∏ j : Fin n, cos²(a (x j - y j) / 2)`. -/
noncomputable def rxKernelProd (n : ℕ) (a : ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, rxKernel a (x j - y j)

/-- `n`-qubit product-kernel integral operator
`(rxOpProd n a f)(x) = ∫ y, rxKernelProd n a x y * f y ∂(uniProd n)`. -/
noncomputable def rxOpProd (n : ℕ) (a : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y, rxKernelProd n a x y * f y ∂(uniProd n)

lemma rxKernelProd_nonneg (n : ℕ) (a : ℝ) (x y : Fin n → ℝ) :
    0 ≤ rxKernelProd n a x y :=
  Finset.prod_nonneg fun j _ => rxKernel_nonneg a (x j - y j)

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma rxKernelProd_le_one (n : ℕ) (a : ℝ) (x y : Fin n → ℝ) :
    rxKernelProd n a x y ≤ 1 := by
  simpa [rxKernelProd] using prod_le_prod_of_nonneg (s := Finset.univ)
    (fun j _ => rxKernel_nonneg a (x j - y j)) (fun j _ => rxKernel_le_one a (x j - y j))

lemma continuous_rxKernelProd (n : ℕ) (a : ℝ) (x : Fin n → ℝ) :
    Continuous (fun y : Fin n → ℝ => rxKernelProd n a x y) := by
  unfold rxKernelProd rxKernel
  fun_prop

lemma integrable_rxKernelProd_mul (n : ℕ) (a : ℝ) (x : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (uniProd n)) :
    Integrable (fun y => rxKernelProd n a x y * f y) (uniProd n) := by
  refine hf.mono ((continuous_rxKernelProd n a x).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [] with y
  have hk0 : 0 ≤ rxKernelProd n a x y := rxKernelProd_nonneg n a x y
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
  calc rxKernelProd n a x y * |f y| = |f y| * rxKernelProd n a x y := mul_comm _ _
    _ ≤ |f y| * 1 := mul_le_mul_of_nonneg_left (rxKernelProd_le_one n a x y) (abs_nonneg _)
    _ = |f y| := mul_one _

lemma rxOpProd_const_mul (n : ℕ) (a c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    rxOpProd n a (fun y => c * f y) x = c * rxOpProd n a f x := by
  unfold rxOpProd
  simp_rw [show ∀ y, rxKernelProd n a x y * (c * f y) = c * (rxKernelProd n a x y * f y) from
    fun _ => by ring]
  exact integral_const_mul c _

lemma rxOpProd_add (n : ℕ) (a : ℝ) (f g : (Fin n → ℝ) → ℝ)
    (hf : Integrable f (uniProd n)) (hg : Integrable g (uniProd n)) (x : Fin n → ℝ) :
    rxOpProd n a (fun y => f y + g y) x = rxOpProd n a f x + rxOpProd n a g x := by
  unfold rxOpProd
  simp_rw [mul_add]
  exact integral_add (integrable_rxKernelProd_mul n a x f hf)
    (integrable_rxKernelProd_mul n a x g hg)

lemma rxOpProd_sum {ι : Type*} (s : Finset ι) (n : ℕ) (a : ℝ)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, Integrable (F i) (uniProd n)) (x : Fin n → ℝ) :
    rxOpProd n a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, rxOpProd n a (F i) x := by
  unfold rxOpProd
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun i hi => integrable_rxKernelProd_mul n a x (F i) (hF i hi)

lemma integrable_prod_of_continuous_bound {n : ℕ} (g : Fin n → ℝ → ℝ) (B : Fin n → ℝ)
    (hcont : ∀ j, Continuous (g j)) (hB : ∀ j t, |g j t| ≤ B j) :
    Integrable (fun y : Fin n → ℝ => ∏ j : Fin n, g j (y j)) (uniProd n) := by
  have hc : Continuous (fun y : Fin n → ℝ => ∏ j : Fin n, g j (y j)) :=
    continuous_finsetProd _ fun j _ => (hcont j).comp (continuous_apply j)
  refine (integrable_const (∏ j : Fin n, B j)).mono hc.aestronglyMeasurable ?_
  filter_upwards [] with y
  have hle : |∏ j : Fin n, g j (y j)| ≤ ∏ j : Fin n, B j := by
    rw [Finset.abs_prod]
    exact prod_le_prod_of_nonneg (fun _ _ => abs_nonneg _) (fun j _ => hB j (y j))
  have hBnn : 0 ≤ ∏ j : Fin n, B j :=
    Finset.prod_nonneg fun j _ => le_trans (abs_nonneg _) (hB j 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hBnn]
  exact hle

/-- **Product-operator factorization (Fubini)**: for any `n`-tuple of
single-qubit functions `g : Fin n → ℝ → ℝ`,
`rxOpProd n a (fun y => ∏ j, g j (y j)) x = ∏ j, rxOp a (g j) (x j)`. -/
theorem rxOpProd_prod (n : ℕ) (a : ℝ) (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    rxOpProd n a (fun y => ∏ j : Fin n, g j (y j)) x = ∏ j : Fin n, rxOp a (g j) (x j) := by
  unfold rxOpProd rxKernelProd rxOp uniProd
  simp_rw [← Finset.prod_mul_distrib]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (fun j t => rxKernel a (x j - t) * g j t)

/-- **Forward Multiplicativity (Eq. (B17))**: if `g j` is an eigenfunction of the
one-qubit operator `rxOp a` with eigenvalue `μ j` for each `j : Fin n`, then the product function
`x ↦ ∏ j, g j (x j)` is an eigenfunction of `rxOpProd n a` with eigenvalue `∏ j, μ j`. -/
theorem rxOpProd_prod_eigen (n : ℕ) (a : ℝ) (g : Fin n → ℝ → ℝ) (μ : Fin n → ℝ)
    (heig : ∀ j x, rxOp a (g j) x = μ j * g j x) (x : Fin n → ℝ) :
    rxOpProd n a (fun y => ∏ j : Fin n, g j (y j)) x =
      (∏ j : Fin n, μ j) * (∏ j : Fin n, g j (x j)) := by
  rw [rxOpProd_prod n a g x]
  simp_rw [heig, Finset.prod_mul_distrib]

/-! ## Section 2: Complete Three-Mode One-Qubit Basis & Spectral Annihilation Lemma -/

/-- The three trigonometric basis functions `e_0(t) = 1`, `e_1(t) = cos(a t)`, `e_2(t) = sin(a t)`
spanning the range of `rxOp a`. -/
noncomputable def trigBasis (a : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun t => Real.cos (a * t)
  | 2 => fun t => Real.sin (a * t)

lemma continuous_trigBasis (a : ℝ) (i : Fin 3) : Continuous (trigBasis a i) := by
  fin_cases i <;> (unfold trigBasis; fun_prop)

lemma rxKernel_eq_sum_trigBasis (a u v : ℝ) :
    rxKernel a (u - v) =
      ∑ i : Fin 3, (1 / 2 : ℝ) * trigBasis a i u * trigBasis a i v := by
  rw [Fin.sum_univ_three]
  simp only [trigBasis, rxKernel]
  have hcos : Real.cos (a * (u - v) / 2) ^ 2 = (1 + Real.cos (a * (u - v))) / 2 := by
    have h := Real.cos_two_mul (a * (u - v) / 2)
    have h2 : 2 * (a * (u - v) / 2) = a * (u - v) := by ring
    rw [h2] at h
    linarith
  rw [hcos, show a * (u - v) = a * u - a * v by ring, Real.cos_sub]
  ring

/-- Three one-qubit eigenvalues `(λ₊, λ₋, λ₂)` of `rxOp a`. -/
noncomputable def oneQubitEigVal (a : ℝ) : Fin 3 → ℝ
  | 0 => lambdaMax a
  | 1 => lambdaMin a
  | 2 => lambda2 a

/-- Three concrete `uni`-integrable eigenfunctions `(v₀, v₁, v₂)` of `rxOp a` that ALWAYS span
`{1, cos(a ·), sin(a ·)}` (handling both `sinc(π a) ≠ 0` and the decoupled case `sinc(π a) = 0`)
and satisfy `rxOp a (oneQubitEigVec a i) x = oneQubitEigVal a i * oneQubitEigVec a i x`! -/
noncomputable def oneQubitEigVec (a : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => if Real.sinc (Real.pi * a) = 0 then (fun _ => 1) else eigenVec a (lambdaMax a)
  | 1 => if Real.sinc (Real.pi * a) = 0 then (fun t => Real.cos (a * t)) else eigenVec a (lambdaMin a)
  | 2 => fun t => Real.sin (a * t)

lemma continuous_oneQubitEigVec (a : ℝ) (i : Fin 3) : Continuous (oneQubitEigVec a i) := by
  fin_cases i
  · unfold oneQubitEigVec eigenVec; split_ifs <;> fun_prop
  · unfold oneQubitEigVec eigenVec; split_ifs <;> fun_prop
  · unfold oneQubitEigVec; fun_prop

lemma oneQubitEigVec_bound (a : ℝ) (i : Fin 3) :
    ∃ B : ℝ, ∀ t : ℝ, |oneQubitEigVec a i t| ≤ B := by
  have hev : ∀ l : ℝ, ∃ B : ℝ, ∀ t : ℝ, |eigenVec a l t| ≤ B := fun l =>
    ⟨|l - (1 + Real.sinc (2 * Real.pi * a)) / 4| + |Real.sinc (Real.pi * a)| / 2, fun t => by
      unfold eigenVec
      calc |(l - (1 + Real.sinc (2 * Real.pi * a)) / 4) + Real.sinc (Real.pi * a) * Real.cos (a * t) / 2|
          ≤ |l - (1 + Real.sinc (2 * Real.pi * a)) / 4| +
            |Real.sinc (Real.pi * a) * Real.cos (a * t) / 2| := abs_add_le _ _
        _ = |l - (1 + Real.sinc (2 * Real.pi * a)) / 4| +
            |Real.sinc (Real.pi * a)| * |Real.cos (a * t)| / 2 := by
          rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ |l - (1 + Real.sinc (2 * Real.pi * a)) / 4| +
            |Real.sinc (Real.pi * a)| * 1 / 2 := by
          gcongr; exact Real.abs_cos_le_one _
        _ = _ := by ring⟩
  fin_cases i
  · unfold oneQubitEigVec; split_ifs
    · exact ⟨1, fun _ => by norm_num⟩
    · exact hev (lambdaMax a)
  · unfold oneQubitEigVec; split_ifs
    · exact ⟨1, fun t => Real.abs_cos_le_one _⟩
    · exact hev (lambdaMin a)
  · exact ⟨1, fun t => Real.abs_sin_le_one _⟩

lemma integrable_oneQubitEigVec (a : ℝ) (i : Fin 3) : Integrable (oneQubitEigVec a i) uni :=
  integrable_uni _ (continuous_oneQubitEigVec a i)

lemma lambdaMin_eq_of_sinc_zero (a : ℝ) (h : Real.sinc (Real.pi * a) = 0) :
    lambdaMin a = (1 + Real.sinc (2 * Real.pi * a)) / 4 := by
  have hs₂ := Real.abs_sinc_le_one (2 * Real.pi * a)
  rw [lambdaMin, h]
  have hz : 16 * (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hz, add_zero, ← sq_abs, Real.sqrt_sq (abs_nonneg _),
    abs_of_nonneg (by linarith [(abs_le.mp hs₂).2])]
  ring

lemma oneQubitEigVal_nonneg (a : ℝ) (i : Fin 3) : 0 ≤ oneQubitEigVal a i := by
  have hs₁ := Real.abs_sinc_le_one (Real.pi * a)
  have hs₂ := Real.abs_sinc_le_one (2 * Real.pi * a)
  fin_cases i
  · change 0 ≤ lambdaMax a; linarith [lambdaMax_ge_half a]
  · change 0 ≤ lambdaMin a
    -- `(1 + s₂)/2 - s₁² = ∫ (cos(ax) - s₁)² ≥ 0` so `δ = (1 + s₂)/8 - s₁²/4 ≥ 0` and `τ > 0`!
    have hvar : 0 ≤ ∫ y, (Real.cos (a * y) - Real.sinc (Real.pi * a)) ^ 2 ∂uni :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp :
        ∫ y, (Real.cos (a * y) - Real.sinc (Real.pi * a)) ^ 2 ∂uni =
          (1 + Real.sinc (2 * Real.pi * a)) / 2 - Real.sinc (Real.pi * a) ^ 2 := by
      simp_rw [sub_sq]
      have h1 : Integrable (fun y => Real.cos (a * y) ^ 2) uni := integrable_uni _ (by fun_prop)
      have h2 : Integrable (fun y => 2 * Real.cos (a * y) * Real.sinc (Real.pi * a)) uni :=
        integrable_uni _ (by fun_prop)
      have h3 : Integrable (fun _ => Real.sinc (Real.pi * a) ^ 2) uni := integrable_const _
      have h12 : Integrable (fun y => Real.cos (a * y) ^ 2 - 2 * Real.cos (a * y) * Real.sinc (Real.pi * a)) uni :=
        h1.sub h2
      rw [integral_add h12 h3, integral_sub h1 h2, uni_cos_sq, uni_const]
      have hmid : ∫ y, 2 * Real.cos (a * y) * Real.sinc (Real.pi * a) ∂uni =
          2 * Real.sinc (Real.pi * a) ^ 2 := by
        simp_rw [show ∀ y, 2 * Real.cos (a * y) * Real.sinc (Real.pi * a) =
          (2 * Real.sinc (Real.pi * a)) * Real.cos (a * y) from fun _ => by ring]
        rw [integral_const_mul, uni_cos]; ring
      rw [hmid]; ring
    have hdet : 0 ≤ (1 + Real.sinc (2 * Real.pi * a)) / 8 - Real.sinc (Real.pi * a) ^ 2 / 4 := by
      linarith
    have hprod : lambdaMax a * lambdaMin a =
        (1 + Real.sinc (2 * Real.pi * a)) / 8 - Real.sinc (Real.pi * a) ^ 2 / 4 := by
      rw [lambdaMax, lambdaMin]
      have hsq := Real.sq_sqrt (show 0 ≤ (1 - Real.sinc (2 * Real.pi * a)) ^ 2 +
        16 * Real.sinc (Real.pi * a) ^ 2 by positivity)
      nlinarith
    have hmax_pos : 0 < lambdaMax a := by linarith [lambdaMax_ge_half a]
    nlinarith
  · change 0 ≤ lambda2 a
    rw [lambda2]; linarith [(abs_le.mp hs₂).2]

lemma oneQubitEigVal_le_lambdaMax (a : ℝ) (i : Fin 3) : oneQubitEigVal a i ≤ lambdaMax a := by
  fin_cases i
  · exact le_rfl
  · exact lambdaMin_le_lambdaMax a
  · exact lambda2_le_lambdaMax a

theorem rxOp_oneQubitEigVec (a : ℝ) (i : Fin 3) (x : ℝ) :
    rxOp a (oneQubitEigVec a i) x = oneQubitEigVal a i * oneQubitEigVec a i x := by
  fin_cases i
  · change rxOp a (oneQubitEigVec a 0) x = lambdaMax a * oneQubitEigVec a 0 x
    unfold oneQubitEigVec
    split_ifs with hs
    · rw [rxOp_one, hs, lambdaMax_eq_half_of_sinc_zero a hs]; ring
    · exact (rxOp_spectrum a).2.1 x
  · change rxOp a (oneQubitEigVec a 1) x = lambdaMin a * oneQubitEigVec a 1 x
    unfold oneQubitEigVec
    split_ifs with hs
    · rw [rxOp_cos, hs, lambdaMin_eq_of_sinc_zero a hs]; ring
    · exact (rxOp_spectrum a).2.2.1 x
  · exact rxOp_sin_eigen a x

/-- Every basis function `trigBasis a i` (`1`, `cos(ax)`, `sin(ax)`) is an exact linear combination
of the three eigenfunctions `oneQubitEigVec a 0, 1, 2`. -/
lemma trigBasis_in_span_oneQubitEigVec (a : ℝ) (i : Fin 3) :
    ∃ c : Fin 3 → ℝ, ∀ x : ℝ, trigBasis a i x = ∑ k : Fin 3, c k * oneQubitEigVec a k x := by
  by_cases hs : Real.sinc (Real.pi * a) = 0
  · refine ⟨fun k => if k = i then 1 else 0, fun x => ?_⟩
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [trigBasis, oneQubitEigVec, hs]
  · set Δ : ℝ := lambdaMax a - lambdaMin a
    have hΔ_pos : 0 < Δ := by
      dsimp [Δ]; rw [lambdaMax, lambdaMin]
      have hpos : 0 < (1 - Real.sinc (2 * Real.pi * a)) ^ 2 + 16 * Real.sinc (Real.pi * a) ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero hs))
      linarith [Real.sqrt_pos.mpr hpos]
    have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
    fin_cases i
    · -- `1 = (φ₊ - φ₋) / Δ`
      refine ⟨![1 / Δ, -(1 / Δ), 0], fun x => ?_⟩
      rw [Fin.sum_univ_three]
      simp only [trigBasis, oneQubitEigVec, ite_eq_right_iff.mpr (fun h => absurd h hs), eigenVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
      have : (1 / Δ) * ((lambdaMax a - (1 + Real.sinc (2 * Real.pi * a)) / 4) +
          Real.sinc (Real.pi * a) * Real.cos (a * x) / 2) +
          -(1 / Δ) * ((lambdaMin a - (1 + Real.sinc (2 * Real.pi * a)) / 4) +
          Real.sinc (Real.pi * a) * Real.cos (a * x) / 2) = (lambdaMax a - lambdaMin a) / Δ := by ring
      rw [this]; exact (div_self hΔ_ne).symm
    · -- `cos(ax) = (2 / (s₁ Δ)) * ((α₊ φ₋ - α₋ φ₊))` where `α_± = λ_± - (1+s₂)/4`
      set αp : ℝ := lambdaMax a - (1 + Real.sinc (2 * Real.pi * a)) / 4
      set αm : ℝ := lambdaMin a - (1 + Real.sinc (2 * Real.pi * a)) / 4
      refine ⟨![-(2 * αm / (Real.sinc (Real.pi * a) * Δ)),
                2 * αp / (Real.sinc (Real.pi * a) * Δ), 0], fun x => ?_⟩
      rw [Fin.sum_univ_three]
      simp only [trigBasis, oneQubitEigVec, ite_eq_right_iff.mpr (fun h => absurd h hs), eigenVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
      have hs' : Real.sinc (a * Real.pi) ≠ 0 := by rwa [mul_comm]
      field_simp [hs, hs', hΔ_ne]
      dsimp only [αp, αm, Δ]; ring
    · -- `sin(ax) = oneQubitEigVec a 2`
      refine ⟨![0, 0, 1], fun x => ?_⟩
      rw [Fin.sum_univ_three]; simp [trigBasis, oneQubitEigVec]

/-- **Complete `n`-Qubit Spectral Characterization (`c005`, Eqs. (B17)–(B19))**:
For EVERY `n : ℕ`, bandwidth `a : ℝ`, and `uniProd n`-integrable eigenfunction `f ≢ 0`
(`rxOpProd n a f = η • f`):
1. If `η ≠ 0`, then there exists `τ : Fin n → Fin 3` such that
   `η = ∏ j : Fin n, oneQubitEigVal a (τ j)` (a product `λ₁^{n₁} λ₂^{n₂} λ₃^{n₃}` with
   `n₁ + n₂ + n₃ = n`, Eq. (B17))!
2. In ALL cases (`η = 0` or `η ≠ 0`), `0 ≤ η ≤ (lambdaMax a) ^ n` (Eq. (B18))! -/
theorem rxOpProd_eigenvalue_classification (n : ℕ) (a : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (uniProd n))
    (f_ne : ∃ x₀, f x₀ ≠ 0) (η : ℝ)
    (heig : ∀ x, rxOpProd n a f x = η * f x) :
    (η ≠ 0 → ∃ τ : Fin n → Fin 3, η = ∏ j : Fin n, oneQubitEigVal a (τ j)) ∧
    0 ≤ η ∧ η ≤ lambdaMax a ^ n := by
  have hmax_nn : 0 ≤ lambdaMax a := by linarith [lambdaMax_ge_half a]
  by_cases hη0 : η = 0
  · subst hη0
    exact ⟨fun h => absurd rfl h, le_rfl, pow_nonneg hmax_nn n⟩
  · -- Step 1: Express `rxOpProd n a f` in the `3^n` product trigonometric basis, then in the
    -- `3^n` product eigenbasis `ψ τ x = ∏ j, oneQubitEigVec a (τ j) (x j)`!
    have hexp_ker : ∀ x y : Fin n → ℝ,
        rxKernelProd n a x y =
          ∑ σ : Fin n → Fin 3,
            ((1 / 2 : ℝ) ^ n * (∏ j : Fin n, trigBasis a (σ j) (x j))) *
              (∏ j : Fin n, trigBasis a (σ j) (y j)) := by
      intro x y
      unfold rxKernelProd
      simp_rw [rxKernel_eq_sum_trigBasis]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcoeff_int : ∀ σ : Fin n → Fin 3,
        Integrable (fun y : Fin n → ℝ =>
          (∏ j : Fin n, trigBasis a (σ j) (y j)) * f y) (uniProd n) := by
      intro σ
      have hcont : Continuous (fun y : Fin n → ℝ => ∏ j : Fin n, trigBasis a (σ j) (y j)) :=
        continuous_finsetProd _ fun j _ => (continuous_trigBasis a (σ j)).comp (continuous_apply j)
      refine hf.mono (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      filter_upwards [] with y
      have hbd : |∏ j : Fin n, trigBasis a (σ j) (y j)| ≤ 1 := by
        rw [Finset.abs_prod]
        have h1 : ∀ j : Fin n, |trigBasis a (σ j) (y j)| ≤ 1 := fun j => by
          match σ j with
          | 0 => simp [trigBasis]
          | 1 => exact Real.abs_cos_le_one _
          | 2 => exact Real.abs_sin_le_one _
        simpa using prod_le_prod_of_nonneg (s := Finset.univ) (fun _ _ => abs_nonneg _)
          (fun j _ => h1 j)
      simp only [Real.norm_eq_abs, abs_mul]
      calc |∏ j : Fin n, trigBasis a (σ j) (y j)| * |f y|
          ≤ 1 * |f y| := mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
        _ = |f y| := one_mul _
    -- Each `trigBasis a i` is a linear combination `∑ k, C i k * oneQubitEigVec a k`.
    choose C hC using trigBasis_in_span_oneQubitEigVec a
    let d : (Fin n → Fin 3) → ℝ := fun σ =>
      (1 / 2 : ℝ) ^ n * ∫ y, (∏ j : Fin n, trigBasis a (σ j) (y j)) * f y ∂(uniProd n)
    have hTf_trig : ∀ x, rxOpProd n a f x =
        ∑ σ : Fin n → Fin 3, d σ * ∏ j : Fin n, trigBasis a (σ j) (x j) := by
      intro x
      unfold rxOpProd
      simp_rw [hexp_ker x, Finset.sum_mul]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun σ _ => ?_
        simp_rw [show ∀ y, ((1 / 2 : ℝ) ^ n * (∏ j : Fin n, trigBasis a (σ j) (x j))) *
            (∏ j : Fin n, trigBasis a (σ j) (y j)) * f y =
            ((1 / 2 : ℝ) ^ n * (∏ j : Fin n, trigBasis a (σ j) (x j))) *
              ((∏ j : Fin n, trigBasis a (σ j) (y j)) * f y) from fun _ => by ring]
        rw [integral_const_mul]
        dsimp only [d]; ring
      · intro σ _
        simp_rw [show ∀ y, ((1 / 2 : ℝ) ^ n * (∏ j : Fin n, trigBasis a (σ j) (x j))) *
            (∏ j : Fin n, trigBasis a (σ j) (y j)) * f y =
            ((1 / 2 : ℝ) ^ n * (∏ j : Fin n, trigBasis a (σ j) (x j))) *
              ((∏ j : Fin n, trigBasis a (σ j) (y j)) * f y) from fun _ => by ring]
        exact (hcoeff_int σ).const_mul _
    -- Expand `∏ j, trigBasis a (σ j) (x j)` into the `3^n` product eigenfunctions `ψ τ`.
    let ψ : (Fin n → Fin 3) → (Fin n → ℝ) → ℝ :=
      fun τ x => ∏ j : Fin n, oneQubitEigVec a (τ j) (x j)
    let μ : (Fin n → Fin 3) → ℝ := fun τ => ∏ j : Fin n, oneQubitEigVal a (τ j)
    let w : (Fin n → Fin 3) → ℝ := fun τ =>
      η⁻¹ * ∑ σ : Fin n → Fin 3, d σ * ∏ j : Fin n, C (σ j) (τ j)
    have hf_span : ∀ x, f x = ∑ τ : Fin n → Fin 3, w τ * ψ τ x := by
      intro x
      have h1 : η * f x = ∑ σ : Fin n → Fin 3, d σ * ∏ j : Fin n, trigBasis a (σ j) (x j) := by
        rw [← heig x, hTf_trig x]
      have h2 : ∑ σ : Fin n → Fin 3, d σ * ∏ j : Fin n, trigBasis a (σ j) (x j) =
          ∑ τ : Fin n → Fin 3, (∑ σ : Fin n → Fin 3, d σ * ∏ j : Fin n, C (σ j) (τ j)) * ψ τ x := by
        have hexp : ∀ σ : Fin n → Fin 3,
            ∏ j : Fin n, trigBasis a (σ j) (x j) =
              ∑ τ : Fin n → Fin 3, (∏ j : Fin n, C (σ j) (τ j)) * ψ τ x := by
          intro σ
          simp_rw [hC, Fintype.prod_sum, Finset.prod_mul_distrib]
          rfl
        simp_rw [hexp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => by ring
      have h3 : f x = η⁻¹ * (η * f x) := by field_simp [hη0]
      rw [h3, h1, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by dsimp [w]; ring
    -- Apply the Spectral Annihilation Lemma to `T = rxOpProd n a` on `s = Finset.univ`!
    choose B hB using oneQubitEigVec_bound a
    have hψ_int : ∀ τ : Fin n → Fin 3, Integrable (ψ τ) (uniProd n) := fun τ =>
      integrable_prod_of_continuous_bound (fun j => oneQubitEigVec a (τ j)) (fun j => B (τ j))
        (fun j => continuous_oneQubitEigVec a (τ j)) (fun j t => hB (τ j) t)
    have hψ_eig : ∀ τ x, rxOpProd n a (ψ τ) x = μ τ * ψ τ x := fun τ x =>
      rxOpProd_prod_eigen n a (fun j => oneQubitEigVec a (τ j)) (fun j => oneQubitEigVal a (τ j))
        (fun j y => rxOp_oneQubitEigVec a (τ j) y) x
    have hT_lin : ∀ (s : Finset (Fin n → Fin 3)) (c : (Fin n → Fin 3) → ℝ)
        (g : (Fin n → Fin 3) → (Fin n → ℝ) → ℝ),
        (∀ τ ∈ s, Integrable (g τ) (uniProd n)) →
        ∀ x, rxOpProd n a (fun y => ∑ τ ∈ s, c τ * g τ y) x =
          ∑ τ ∈ s, c τ * rxOpProd n a (g τ) x := by
      intro s c g hg x
      rw [rxOpProd_sum s n a (fun τ y => c τ * g τ y) (fun τ hτ => (hg τ hτ).const_mul (c τ)) x]
      refine Finset.sum_congr rfl fun τ _ => rxOpProd_const_mul n a (c τ) (g τ) x
    -- Restrict `T` to `Span{ψ}` by passing `T_lin` directly on `ψ`!
    have hann : ∀ x, (∏ τ : Fin n → Fin 3, (η - μ τ)) * (∑ τ : Fin n → Fin 3, w τ * ψ τ x) = 0 := by
      -- Prove inductively on `s ⊆ Finset.univ` using `hψ_int`!
      have hlin_ψ : ∀ (s : Finset (Fin n → Fin 3)) (c : (Fin n → Fin 3) → ℝ) (x : Fin n → ℝ),
          rxOpProd n a (fun y => ∑ τ ∈ s, c τ * ψ τ y) x =
            ∑ τ ∈ s, c τ * rxOpProd n a (ψ τ) x :=
        fun s c x => hT_lin s c ψ (fun τ _ => hψ_int τ) x
      -- Use a clean direct induction matching `eigen_span_annihilate`!
      have hgen : ∀ (s : Finset (Fin n → Fin 3)) (c : (Fin n → Fin 3) → ℝ),
          (∀ x, rxOpProd n a (fun y => ∑ τ ∈ s, c τ * ψ τ y) x = η * ∑ τ ∈ s, c τ * ψ τ x) →
          ∀ x, (∏ τ ∈ s, (η - μ τ)) * (∑ τ ∈ s, c τ * ψ τ x) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _ _ x; simp
        | @insert τ₀ s hτ₀ ih =>
          intro c hc x
          let c' : (Fin n → Fin 3) → ℝ := fun τ => (μ τ - μ τ₀) * c τ
          have hdiff : ∀ y, (η - μ τ₀) * (∑ τ ∈ insert τ₀ s, c τ * ψ τ y) =
              ∑ τ ∈ s, c' τ * ψ τ y := by
            intro y
            have h1 := hc y
            rw [hlin_ψ] at h1; simp_rw [hψ_eig] at h1
            have h2 : (η - μ τ₀) * (∑ τ ∈ insert τ₀ s, c τ * ψ τ y) =
                (∑ τ ∈ insert τ₀ s, c τ * (μ τ * ψ τ y)) -
                μ τ₀ * (∑ τ ∈ insert τ₀ s, c τ * ψ τ y) := by linarith
            rw [h2, Finset.sum_insert hτ₀, Finset.sum_insert hτ₀, mul_add, Finset.mul_sum]
            have hsub : c τ₀ * (μ τ₀ * ψ τ₀ y) + ∑ τ ∈ s, c τ * (μ τ * ψ τ y) -
                (μ τ₀ * (c τ₀ * ψ τ₀ y) + ∑ τ ∈ s, μ τ₀ * (c τ * ψ τ y)) =
                ∑ τ ∈ s, (c τ * (μ τ * ψ τ y) - μ τ₀ * (c τ * ψ τ y)) := by
              rw [Finset.sum_sub_distrib]; ring
            rw [hsub]; refine Finset.sum_congr rfl fun τ _ => by dsimp [c']; ring
          have hc' : ∀ y, rxOpProd n a (fun z => ∑ τ ∈ s, c' τ * ψ τ z) y =
              η * ∑ τ ∈ s, c' τ * ψ τ y := by
            intro y
            have hfun : (fun z => ∑ τ ∈ s, c' τ * ψ τ z) =
                fun z => (η - μ τ₀) * ∑ τ ∈ insert τ₀ s, c τ * ψ τ z :=
              funext fun z => (hdiff z).symm
            rw [hfun, rxOpProd_const_mul, hc y, mul_left_comm, hdiff y]
          rw [Finset.prod_insert hτ₀]
          calc ((η - μ τ₀) * ∏ τ ∈ s, (η - μ τ)) * ∑ τ ∈ insert τ₀ s, c τ * ψ τ x
              = (∏ τ ∈ s, (η - μ τ)) * ((η - μ τ₀) * ∑ τ ∈ insert τ₀ s, c τ * ψ τ x) := by ring
            _ = (∏ τ ∈ s, (η - μ τ)) * ∑ τ ∈ s, c' τ * ψ τ x := by rw [hdiff x]
            _ = 0 := ih c' hc' x
      exact hgen Finset.univ w (fun x => by
        have hfeq : (fun y => ∑ τ : Fin n → Fin 3, w τ * ψ τ y) = f := funext fun y => (hf_span y).symm
        rw [hfeq, heig x, hf_span x])
    rcases f_ne with ⟨x₀, hx₀⟩
    have hprod0 : ∏ τ : Fin n → Fin 3, (η - μ τ) = 0 := by
      have h0 := hann x₀
      rw [← hf_span x₀] at h0
      exact (mul_eq_zero.mp h0).resolve_right hx₀
    rw [Finset.prod_eq_zero_iff] at hprod0
    rcases hprod0 with ⟨τ, _, hτ⟩
    have hη_eq : η = μ τ := sub_eq_zero.mp hτ
    refine ⟨fun _ => ⟨τ, hη_eq⟩, ?_, ?_⟩
    · rw [hη_eq]; exact Finset.prod_nonneg fun j _ => oneQubitEigVal_nonneg a (τ j)
    · rw [hη_eq]
      calc ∏ j : Fin n, oneQubitEigVal a (τ j)
          ≤ ∏ _j : Fin n, lambdaMax a :=
            prod_le_prod_of_nonneg (fun j _ => oneQubitEigVal_nonneg a (τ j))
              (fun j _ => oneQubitEigVal_le_lambdaMax a (τ j))
        _ = lambdaMax a ^ n := by simp

/-- **Attainment of `η_max = (lambdaMax a) ^ n` (Eq. (B18))**: for every `n : ℕ` and `a : ℝ`,
the product function `x ↦ ∏ j : Fin n, oneQubitEigVec a 0 (x j)` is a NONZERO continuous
(`uniProd n`-integrable) eigenfunction of `rxOpProd n a` with exact eigenvalue `(lambdaMax a) ^ n`! -/
theorem rxOpProd_lambdaMax_pow_attained (n : ℕ) (a : ℝ) :
    let φ : (Fin n → ℝ) → ℝ := fun x => ∏ j : Fin n, oneQubitEigVec a 0 (x j)
    Integrable φ (uniProd n) ∧
    (∃ x₀ : Fin n → ℝ, φ x₀ ≠ 0) ∧
    (∀ x : Fin n → ℝ, rxOpProd n a φ x = lambdaMax a ^ n * φ x) := by
  intro φ
  obtain ⟨B, hB⟩ := oneQubitEigVec_bound a 0
  have hint : Integrable φ (uniProd n) :=
    integrable_prod_of_continuous_bound (fun _ => oneQubitEigVec a 0) (fun _ => B)
      (fun _ => continuous_oneQubitEigVec a 0) (fun _ t => hB t)
  have hne1' : ∃ t₀ : ℝ, oneQubitEigVec a 0 t₀ ≠ 0 := by
    by_cases hs : Real.sinc (Real.pi * a) = 0
    · exact ⟨0, by simp [oneQubitEigVec, hs]⟩
    · by_cases ha : a = 0
      · subst ha
        refine ⟨0, ?_⟩
        simp only [oneQubitEigVec, mul_zero, Real.sinc_zero, one_ne_zero, ↓reduceIte, eigenVec,
          lambdaMax_zero, Real.cos_zero]
        norm_num
      · obtain ⟨t₀, ht₀⟩ := (rxOp_spectrum a).2.2.2.2 ha hs
        exact ⟨t₀, by simpa [oneQubitEigVec, hs] using ht₀⟩
  rcases hne1' with ⟨t₀, ht₀⟩
  have hne : ∃ x₀ : Fin n → ℝ, φ x₀ ≠ 0 :=
    ⟨fun _ => t₀, by
      dsimp only [φ]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_ne_zero n ht₀⟩
  have heig : ∀ x : Fin n → ℝ, rxOpProd n a φ x = lambdaMax a ^ n * φ x := fun x => by
    have h := rxOpProd_prod_eigen n a (fun _ => oneQubitEigVec a 0) (fun _ => lambdaMax a)
      (fun _ y => rxOp_oneQubitEigVec a 0 y) x
    simpa [φ] using h
  exact ⟨hint, hne, heig⟩

/-- **Complete `c005` Theorem (Eqs. (B17)–(B19) & Eq. (14))**:
For the `n`-qubit product integral operator `rxOpProd n a` on `([-π, π]^n, uniProd n)`:
1. Every product of one-qubit eigenvalues `∏ j, oneQubitEigVal a (τ j)` is attained, AND every
   nonzero eigenvalue of `rxOpProd n a` on any integrable function `f ≢ 0` has this exact form;
2. The largest eigenvalue of `rxOpProd n a` is EXACTLY `η_max(a, n) = (lambdaMax a) ^ n`
   (attained by a nonzero continuous eigenfunction and upper-bounding every eigenvalue);
3. As `a → 0`, `η_max(a, n) → 1`; as `a → ∞`, `η_max(a, n) → (1 / 2) ^ n` (Eq. (14)). -/
theorem nQubit_product_kernel_spectrum_and_limits (n : ℕ) :
    (∀ a : ℝ, ∃ φ : (Fin n → ℝ) → ℝ,
      Integrable φ (uniProd n) ∧ (∃ x₀, φ x₀ ≠ 0) ∧
      (∀ x, rxOpProd n a φ x = lambdaMax a ^ n * φ x)) ∧
    (∀ (a : ℝ) (f : (Fin n → ℝ) → ℝ), Integrable f (uniProd n) → (∃ x₀, f x₀ ≠ 0) →
      ∀ η : ℝ, (∀ x, rxOpProd n a f x = η * f x) →
        (η ≠ 0 → ∃ τ : Fin n → Fin 3, η = ∏ j : Fin n, oneQubitEigVal a (τ j)) ∧
        η ≤ lambdaMax a ^ n) ∧
    Tendsto (fun a => lambdaMax a ^ n) (𝓝 0) (𝓝 1) ∧
    Tendsto (fun a => lambdaMax a ^ n) atTop (𝓝 ((1 / 2) ^ n)) := by
  refine ⟨fun a => ?_, fun a f hf hne η heig => ?_, (lambdaMax_pow_tendsto n).1,
    (lambdaMax_pow_tendsto n).2⟩
  · exact ⟨fun x => ∏ j : Fin n, oneQubitEigVec a 0 (x j), rxOpProd_lambdaMax_pow_attained n a⟩
  · have h := rxOpProd_eigenvalue_classification n a f hf hne η heig
    exact ⟨h.1, h.2.2⟩

end QatlibQuantumMachineLearning.Papers.BandQKSim25
