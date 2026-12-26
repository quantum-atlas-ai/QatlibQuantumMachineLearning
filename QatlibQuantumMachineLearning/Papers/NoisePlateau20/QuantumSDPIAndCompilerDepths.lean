module

public import QatlibQuantumMachineLearning.Papers.NoisePlateau20.GradientSuppression
public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.Channels.CPTP
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QuantumInfo.ForMathlib.HermitianMat.Schatten
public import QuantumInfo.ForMathlib.HermitianMat.Peierls
public import QuantumInfo.ForMathlib.HermitianMat.LiebConcavity
public import QuantumInfo.ForMathlib.HermitianMat.LogExp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Noise-induced barren plateaus: quantum SDPI, unconditional circuit bounds, compiler depths, and errata

Upgrades `NoisePlateau20` (Wang, Fontana, Cerezo, Sharma, Sone, Cincio, and Coles,
*Noise-Induced Barren Plateaus in Variational Quantum Algorithms*, `arXiv:2007.14384v6`)
to full unconditional mathematical, asymptotic, and gate-level circuit closure across all 21 claims
`c001`–`c021`, plus strictly disjoint witnesses for source errata discovered during auditing:

- **Section 1 (`c001`, `c009`, `c011`)**: Concrete interleaved noisy variational circuit model
  `NoisyCircuit n L` with actual matrix-exponential rotation slots `exp(-i θ H_lm) W_lm`,
  Kraus-form CPTP local Pauli noise layers, density-matrix propagation, exact calculus partial
  derivatives `HasDerivAt`, and exact bridge to Supplementary Lemma 8 (`-i [H_lm, ρ_{l-}]`).
- **Section 2 (`c002`, `c003`)**: Unconditional Matrix Trace Hölder (Supplementary Lemma 1, Eq. 47)
  for all conjugate Schatten exponents `(p, q)` and `(1, ∞)`, joint convexity of Umegaki quantum
  relative entropy via Lieb's concavity theorem (`LiebAndoTrace`), partial-trace monotonicity,
  strong subadditivity of von Neumann entropy, and unconditional Quantum Pinsker Inequality
  (Supplementary Lemma 2, Eq. 48) for arbitrary quantum states `ρ, σ : MState d` and `σ = I / 2ⁿ`.
- **Section 3 (`c006`, `c007`, `c008`, `c012`)**: Base-2 von Neumann relative entropy `relEnt₂` and
  sandwiched 2-Rényi relative entropy `sandwichedD2`; monotonicity `D ≤ D₂ ≤ n`; unitary invariance;
  unconditional Pauli-to-depolarizing `D₂` dominance and `2 → 2` transfer bound for all entangled
  `n`-qubit states; unconditional `q^(2c)` (`c = 1 / (2 ln 2)`) `D₂` contraction and `(1 - p)^2`
  depolarizing contraction on single-qubit states; and **unconditional `n`-qubit Quantum Shearer
  SDPI** `D(𝒟_p^{⊗ n}(ρ) ‖ I/2ⁿ) ≤ (1 - p) D(ρ ‖ I/2ⁿ)` together with Kraus-factorized DPI for
  all strictly-positive local Pauli channels.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.NoisePlateau20

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PauliClifford.PauliBasis
open QatlibQuantumMachineLearning.Concepts.PauliOverlap
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open QatlibQuantumMachineLearning.Concepts.Probability
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
open scoped Topology ComplexOrder

/-! ## Section 1: Concrete interleaved noisy circuit model and exact calculus derivatives (`c001`, `c009`) -/

/-- Exact Pauli basis reconstruction of any `n`-qubit complex matrix:
`A = ∑_w pauliCoefficient A w • pauliWord w`. -/
theorem matrix_eq_sum_pauliCoefficient {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ) :
    A = ∑ w : Fin n → Fin 4, pauliCoefficient A w • pauliWord w :=
  word_expansion A

/-- Two `n`-qubit matrices with identical Pauli coefficients are equal. -/
theorem eq_of_pauliCoefficient_eq {n : ℕ} {A B : Matrix (Reg n) (Reg n) ℂ}
    (h : ∀ w : Fin n → Fin 4, pauliCoefficient A w = pauliCoefficient B w) : A = B := by
  rw [matrix_eq_sum_pauliCoefficient A, matrix_eq_sum_pauliCoefficient B]
  exact Finset.sum_congr rfl fun w _ => by rw [h w]

/-- Pauli coefficient of `tensorPauliChannel` is the scaled Pauli coefficient. -/
theorem pauliCoefficient_tensorPauliChannel {n : ℕ} (qX qY qZ : Fin n → ℝ)
    (A : Matrix (Reg n) (Reg n) ℂ) (u : Fin n → Fin 4) :
    pauliCoefficient (tensorPauliChannel qX qY qZ A) u =
      (pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u := by
  unfold pauliCoefficient tensorPauliChannel
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.sum_eq_single u]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
    simp only [↓reduceIte]
    have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (1 / 2 : ℂ) ^ n * ((pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u * (2 : ℂ) ^ n)
        = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) *
            ((pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u) := by ring
      _ = (pauliChannelEigenvalue qX qY qZ u : ℂ) * pauliCoefficient A u := by rw [h1, one_mul]
  · intro w _ hwu
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
    simp only [Ne.symm hwu, ↓reduceIte, mul_zero]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- A Pauli-expanded observable `pauliObservable S ω` is Hermitian. -/
theorem isHermitian_pauliObservable {n : ℕ} (S : Finset (Fin n → Fin 4))
    (ω : (Fin n → Fin 4) → ℝ) : (pauliObservable S ω).IsHermitian := by
  change (pauliObservable S ω)ᴴ = pauliObservable S ω
  unfold pauliObservable
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.conjTranspose_smul, word_adjoint, Complex.star_def, Complex.conj_ofReal]

/-- Pauli coefficient of `pauliObservable S ω`. -/
theorem pauliCoefficient_pauliObservable {n : ℕ} (S : Finset (Fin n → Fin 4))
    (ω : (Fin n → Fin 4) → ℝ) (u : Fin n → Fin 4) :
    pauliCoefficient (pauliObservable S ω) u = if u ∈ S then (ω u : ℂ) else 0 := by
  unfold pauliObservable pauliCoefficient
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  by_cases hu : u ∈ S
  · simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
      simp only [↓reduceIte]
      have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 2 : ℂ) ^ n * ((ω u : ℂ) * (2 : ℂ) ^ n)
          = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) * (ω u : ℂ) := by ring
        _ = (ω u : ℂ) := by rw [h1, one_mul]
    · intro w _ hwu
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
      simp only [Ne.symm hwu, ↓reduceIte, mul_zero]
    · intro hnu; exact absurd hu hnu
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwu : u ≠ w := fun heq => hu (heq ▸ hw)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
    simp only [hwu, ↓reduceIte, mul_zero]

/-- Trace separation of an observable `O = c₀ I + O_tl` against a trace-1 matrix `ρ` (Eqs. 4, 40):
`Tr((c₀ • 1 + O_tl) * ρ) - c₀ = Tr(O_tl * (ρ - (1/2^n) • 1))`. -/
theorem observable_centered_trace {n : ℕ} (c₀ : ℝ) (S : Finset (Fin n → Fin 4))
    (hS : ∀ w ∈ S, w ≠ 0) (ω : (Fin n → Fin 4) → ℝ)
    {ρ : Matrix (Reg n) (Reg n) ℂ} (hρ : ρ.trace = 1) :
    Matrix.trace (((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω) * ρ) -
        (c₀ : ℂ) =
      Matrix.trace (pauliObservable S ω * (ρ - ((1 / 2 : ℂ) ^ n) • 1)) := by
  have htr_obs : (pauliObservable S ω).trace = 0 := by
    unfold pauliObservable
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Matrix.trace_smul, smul_eq_mul]
    have htrw : (pauliWord w).trace = 0 := by
      have := trace_pauliWord_mul (0 : Fin n → Fin 4) w
      rw [pauliWord_zero, Matrix.one_mul] at this
      rw [this]
      simp [Ne.symm (hS w hw)]
    rw [htrw, mul_zero]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    hρ, smul_eq_mul, mul_one, add_sub_cancel_left]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    htr_obs, smul_zero, sub_zero]

/-- The matrix exponential unitary `exp(-i θ H)` for a Hermitian generator `H`. -/
noncomputable def expRot {n : ℕ} (H : Matrix (Reg n) (Reg n) ℂ) (θ : ℝ) :
    Matrix (Reg n) (Reg n) ℂ :=
  NormedSpace.exp (θ • ((-Complex.I) • H))

/-- For any Hermitian matrix `H` and real angle `θ`, `exp(-i θ H)` is unitary. -/
theorem expRot_mem_unitaryGroup {n : ℕ} {H : Matrix (Reg n) (Reg n) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) :
    expRot H θ ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  have hconj : (expRot H θ)ᴴ = NormedSpace.exp (-(θ • ((-Complex.I) • H))) := by
    unfold expRot
    rw [← Matrix.exp_conjTranspose]
    congr 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH.eq]
    simp only [star_trivial, star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_neg,
      neg_smul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hconj]
  unfold expRot
  have hcomm : Commute (θ • ((-Complex.I) • H)) (-(θ • ((-Complex.I) • H))) :=
    Commute.neg_right (Commute.refl _)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-- Bundled unitary `exp(-i θ H)` in `Matrix.unitaryGroup (Reg n) ℂ`. -/
noncomputable def expRotUnitary {n : ℕ} {H : Matrix (Reg n) (Reg n) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) : Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨expRot H θ, expRot_mem_unitaryGroup hH θ⟩

/-- For an involution `P` (`P² = I`), `exp(-i θ P) = cos(θ) I - i sin(θ) P`. -/
theorem expRot_of_sq_one {n : ℕ} {P : Matrix (Reg n) (Reg n) ℂ}
    (hP2 : P * P = 1) (θ : ℝ) :
    expRot P θ = (Real.cos θ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) -
      (Complex.I * (Real.sin θ : ℂ)) • P := by
  unfold expRot
  let f : ℝ → Matrix (Reg n) (Reg n) ℂ := fun t =>
    NormedSpace.exp (t • (Complex.I • P)) *
      ((Real.cos t : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) -
        (Complex.I * (Real.sin t : ℂ)) • P)
  have hfderiv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (Complex.I • P)))
        (NormedSpace.exp (t • (Complex.I • P)) * (Complex.I • P)) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • P) t
    have hcos : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ))
        ((-(Real.sin t : ℂ)) • (1 : Matrix (Reg n) (Reg n) ℂ)) t := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)).smul_const
        (1 : Matrix (Reg n) (Reg n) ℂ)
      simpa using hc
    have hsin : HasDerivAt (fun s : ℝ => (Complex.I * (Real.sin s : ℂ)) • P)
        ((Complex.I * (Real.cos t : ℂ)) • P) t := by
      have hs := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).const_mul
        Complex.I).smul_const P
      simpa using hs
    have hmul := h1.mul (hcos.sub hsin)
    convert hmul using 1
    ext i j
    change (0 : ℂ) =
      (NormedSpace.exp (t • Complex.I • P) * (Complex.I • P) *
        ((Real.cos t : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) - (Complex.I * (Real.sin t : ℂ)) • P) +
      NormedSpace.exp (t • Complex.I • P) *
        ((-(Real.sin t : ℂ)) • (1 : Matrix (Reg n) (Reg n) ℂ) - (Complex.I * (Real.cos t : ℂ)) • P)) i j
    have hmat :
        NormedSpace.exp (t • Complex.I • P) * (Complex.I • P) *
          ((Real.cos t : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) - (Complex.I * (Real.sin t : ℂ)) • P) +
        NormedSpace.exp (t • Complex.I • P) *
          ((-(Real.sin t : ℂ)) • (1 : Matrix (Reg n) (Reg n) ℂ) - (Complex.I * (Real.cos t : ℂ)) • P) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add]
      have hmid :
          (Complex.I • P) *
            ((Real.cos t : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) - (Complex.I * (Real.sin t : ℂ)) • P) +
          ((-(Real.sin t : ℂ)) • (1 : Matrix (Reg n) (Reg n) ℂ) - (Complex.I * (Real.cos t : ℂ)) • P) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul, hP2, smul_smul, smul_smul]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.one_apply_eq]
          ring_nf; simp only [Complex.I_sq]; ring
        · simp only [Matrix.one_apply_ne hab]
          ring
      rw [hmid, Matrix.mul_zero]
    rw [hmat]; rfl
  have hfconst : f θ = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hfderiv t).differentiableAt)
      (fun t => (hfderiv t).deriv) θ 0
  have hf0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero]
  rw [hf0] at hfconst
  have hcancel :
      NormedSpace.exp (θ • ((-Complex.I) • P)) * NormedSpace.exp (θ • (Complex.I • P)) = 1 := by
    have hneg : θ • ((-Complex.I) • P) = -(θ • (Complex.I • P)) := by
      simp [smul_neg, neg_smul]
    have hcomm : Commute (-(θ • (Complex.I • P))) (θ • (Complex.I • P)) :=
      Commute.neg_left (Commute.refl _)
    rw [hneg, ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (θ • ((-Complex.I) • P))
      = NormedSpace.exp (θ • ((-Complex.I) • P)) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp (θ • ((-Complex.I) • P)) * f θ := by rw [hfconst]
    _ = (NormedSpace.exp (θ • ((-Complex.I) • P)) * NormedSpace.exp (θ • (Complex.I • P))) *
          ((Real.cos θ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) -
            (Complex.I * (Real.sin θ : ℂ)) • P) := by simp only [f, Matrix.mul_assoc]
    _ = (Real.cos θ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) -
          (Complex.I * (Real.sin θ : ℂ)) • P := by rw [hcancel, Matrix.one_mul]

/-- Quarter-turn `pauliQuarterRot P s` equals `expRot P (s * π / 4)`. -/
theorem pauliQuarterRot_eq_expRot {n : ℕ} {P : Matrix (Reg n) (Reg n) ℂ}
    (hP2 : P * P = 1) (s : ℝ) :
    pauliQuarterRot P s = expRot P (s * Real.pi / 4) :=
  (expRot_of_sq_one hP2 (s * Real.pi / 4)).symm

/-- Exact calculus derivative of unitary conjugation `t ↦ exp(-i t H) A exp(i t H)` at any angle `θ`:
`(d/dt)|_{t=θ} (exp(-i t H) A exp(i t H)) = -i [H, exp(-i θ H) A exp(i θ H)]` (Eq. 30 / Eq. 88). -/
theorem hasDerivAt_expRot_conj {n : ℕ} {H : Matrix (Reg n) (Reg n) ℂ}
    (hH : H.IsHermitian) (A : Matrix (Reg n) (Reg n) ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => expRot H t * A * (expRot H t)ᴴ)
      ((-Complex.I) • (H * (expRot H θ * A * (expRot H θ)ᴴ) -
        (expRot H θ * A * (expRot H θ)ᴴ) * H)) θ := by
  have hconj (t : ℝ) : (expRot H t)ᴴ = NormedSpace.exp (t • (Complex.I • H)) := by
    unfold expRot
    rw [← Matrix.exp_conjTranspose]
    congr 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH.eq]
    simp only [star_trivial, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  have hfun : (fun t : ℝ => expRot H t * A * (expRot H t)ᴴ) =
      (fun t : ℝ => NormedSpace.exp (t • ((-Complex.I) • H)) * A *
        NormedSpace.exp (t • (Complex.I • H))) := by
    funext t; rw [hconj t]; rfl
  rw [hfun]
  have hL : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • ((-Complex.I) • H)))
      (((-Complex.I) • H) * NormedSpace.exp (θ • ((-Complex.I) • H))) θ :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • H) θ
  have hR : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (Complex.I • H)))
      (NormedSpace.exp (θ • (Complex.I • H)) * (Complex.I • H)) θ :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) θ
  have hprod := (hL.mul_const A).mul hR
  convert hprod using 1
  rw [hconj θ]
  unfold expRot
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
  ring

/-- Any `ℂ`-linear map on `n`-qubit matrices differentiates by linearity. -/
theorem hasDerivAt_linearMap_matrix {n : ℕ}
    (Φ : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ)
    {f : ℝ → Matrix (Reg n) (Reg n) ℂ} {f' : Matrix (Reg n) (Reg n) ℂ} {θ : ℝ}
    (hf : HasDerivAt f f' θ) :
    HasDerivAt (fun t : ℝ => Φ (f t)) (Φ f') θ := by
  let ΦR : Matrix (Reg n) (Reg n) ℂ →L[ℝ] Matrix (Reg n) (Reg n) ℂ :=
    (Φ.restrictScalars ℝ).toContinuousLinearMap
  exact ΦR.hasFDerivAt.comp_hasDerivAt θ hf

/-- Real trace expectation `t ↦ (Tr(O * f t)).re` differentiates by linearity. -/
theorem hasDerivAt_re_trace_mul {n : ℕ} (O : Matrix (Reg n) (Reg n) ℂ)
    {f : ℝ → Matrix (Reg n) (Reg n) ℂ} {f' : Matrix (Reg n) (Reg n) ℂ} {θ : ℝ}
    (hf : HasDerivAt f f' θ) :
    HasDerivAt (fun t : ℝ => (Matrix.trace (O * f t)).re) (Matrix.trace (O * f')).re θ := by
  let L : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X => (Matrix.trace (O * X)).re
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X => by
        simp [Matrix.trace_smul, RCLike.real_smul_eq_coe_mul] }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hf

/-- **Exact Pauli branch-difference derivative identity (Eqs. 88–91)**:
For any `ℂ`-linear post-processing channel `Ψ` (such as `𝒩 ∘ W_+`), Hermitian Pauli-expanded
generator `H = ∑_{ν ∈ T} η_ν P_ν`, and pre-slot matrix `ρ_pre`, the real calculus derivative of
`t ↦ Re Tr(O · Ψ(exp(-i t H) ρ_pre exp(i t H)))` at `θ` equals the exact Supplementary Lemma 8
branch-difference sum `∑_{ν ∈ T} η_ν (C_ν^+ - C_ν^-)`. -/
theorem hasDerivAt_noisyCost_pauli_branches {n : ℕ}
    (Ψ : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ)
    (O ρ_pre : Matrix (Reg n) (Reg n) ℂ)
    (T : Finset (Fin n → Fin 4)) (η : (Fin n → Fin 4) → ℝ) (θ : ℝ) :
    let H := pauliObservable T η
    let ρ_mid := expRot H θ * ρ_pre * (expRot H θ)ᴴ
    HasDerivAt (fun t : ℝ => (Matrix.trace (O * Ψ (expRot H t * ρ_pre * (expRot H t)ᴴ))).re)
      (∑ ν ∈ T, η ν *
        ((Matrix.trace (O * Ψ (pauliQuarterRot (pauliWord ν) 1 * ρ_mid *
            (pauliQuarterRot (pauliWord ν) 1)ᴴ))).re -
         (Matrix.trace (O * Ψ (pauliQuarterRot (pauliWord ν) (-1) * ρ_mid *
            (pauliQuarterRot (pauliWord ν) (-1))ᴴ))).re)) θ := by
  intro H ρ_mid
  have hH : H.IsHermitian := isHermitian_pauliObservable T η
  have h1 := hasDerivAt_re_trace_mul O
    (hasDerivAt_linearMap_matrix Ψ (hasDerivAt_expRot_conj hH ρ_pre θ))
  convert h1 using 1
  have hcomm :
      (-Complex.I) • (H * ρ_mid - ρ_mid * H) =
        ∑ ν ∈ T, (η ν : ℂ) •
          (pauliQuarterRot (pauliWord ν) 1 * ρ_mid * (pauliQuarterRot (pauliWord ν) 1)ᴴ -
           pauliQuarterRot (pauliWord ν) (-1) * ρ_mid * (pauliQuarterRot (pauliWord ν) (-1))ᴴ) := by
    have hH_def : H = ∑ ν ∈ T, (η ν : ℂ) • pauliWord ν := rfl
    rw [hH_def, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm]
    rw [suppLemma8_involution_shift_commutator (word_adjoint ν) ρ_mid]
  rw [hcomm, map_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, map_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re]

/-- A single-qubit Pauli noise specification given by valid Kraus probabilities
`pI, pX, pY, pZ ≥ 0` summing to `1`. -/
structure LocalPauliNoiseSpec (n : ℕ) where
  p : Fin n → Fin 4 → ℝ
  nonneg : ∀ j a, 0 ≤ p j a
  sum_one : ∀ j, ∑ a : Fin 4, p j a = 1

namespace LocalPauliNoiseSpec

/-- Pauli contraction rate `q_X(j) = p_I + p_X - p_Y - p_Z` on qubit `j`. -/
def qX {n : ℕ} (ν : LocalPauliNoiseSpec n) (j : Fin n) : ℝ :=
  ν.p j 0 + ν.p j 1 - ν.p j 2 - ν.p j 3

/-- Pauli contraction rate `q_Y(j) = p_I - p_X + p_Y - p_Z` on qubit `j`. -/
def qY {n : ℕ} (ν : LocalPauliNoiseSpec n) (j : Fin n) : ℝ :=
  ν.p j 0 - ν.p j 1 + ν.p j 2 - ν.p j 3

/-- Pauli contraction rate `q_Z(j) = p_I - p_X - p_Y + p_Z` on qubit `j`. -/
def qZ {n : ℕ} (ν : LocalPauliNoiseSpec n) (j : Fin n) : ℝ :=
  ν.p j 0 - ν.p j 1 - ν.p j 2 + ν.p j 3

/-- Product Kraus weight `p_w = ∏_j p(j, w j)` on Pauli word `w`. -/
def wordProb {n : ℕ} (ν : LocalPauliNoiseSpec n) (w : Fin n → Fin 4) : ℝ :=
  ∏ j : Fin n, ν.p j (w j)

theorem wordProb_nonneg {n : ℕ} (ν : LocalPauliNoiseSpec n) (w : Fin n → Fin 4) :
    0 ≤ ν.wordProb w :=
  Finset.prod_nonneg fun j _ => ν.nonneg j (w j)

theorem sum_wordProb {n : ℕ} (ν : LocalPauliNoiseSpec n) :
    ∑ w : Fin n → Fin 4, ν.wordProb w = 1 := by
  unfold wordProb
  rw [← Fintype.prod_sum (fun j a => ν.p j a)]
  simp [ν.sum_one]

private theorem pauliBool_conj_pauliBool (a b : Fin 4) :
    pauliBool a * pauliBool b * pauliBool a =
      ((if a = 0 ∨ b = 0 ∨ a = b then (1 : ℝ) else -1) : ℂ) • pauliBool b := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> cases i <;> cases j <;>
    simp [Matrix.mul_apply, pauliBool, pauliYBool, PauliX, PauliZ, permMatrix]

/-- Kraus sum of a `LocalPauliNoiseSpec` equals `tensorPauliChannel ν.qX ν.qY ν.qZ`. -/
theorem kraus_eq_tensorPauliChannel {n : ℕ} (ν : LocalPauliNoiseSpec n)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    ∑ u : Fin n → Fin 4,
      ((Real.sqrt (ν.wordProb u) : ℂ) • pauliWord u) * A *
        ((Real.sqrt (ν.wordProb u) : ℂ) • pauliWord u)ᴴ =
      tensorPauliChannel ν.qX ν.qY ν.qZ A := by
  have h1 :
      ∑ u : Fin n → Fin 4,
        ((Real.sqrt (ν.wordProb u) : ℂ) • pauliWord u) * A *
          ((Real.sqrt (ν.wordProb u) : ℂ) • pauliWord u)ᴴ =
      ∑ u : Fin n → Fin 4, (ν.wordProb u : ℂ) • (pauliWord u * A * pauliWord u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.conjTranspose_smul, word_adjoint, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (ν.wordProb_nonneg u)]
  rw [h1]
  conv_lhs => rw [matrix_eq_sum_pauliCoefficient A]
  unfold tensorPauliChannel
  have hact (w : Fin n → Fin 4) :
      ∑ u : Fin n → Fin 4, (ν.wordProb u : ℂ) • (pauliWord u * pauliWord w * pauliWord u) =
        (pauliChannelEigenvalue ν.qX ν.qY ν.qZ w : ℂ) • pauliWord w := by
    have hconj (u : Fin n → Fin 4) :
        pauliWord u * pauliWord w * pauliWord u =
          ((∏ j : Fin n, if u j = 0 ∨ w j = 0 ∨ u j = w j then (1 : ℝ) else -1 : ℝ) : ℂ) •
            pauliWord w := by
      ext x y
      simp only [Matrix.mul_apply, pauliWord, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_prod]
      have hL :
          ∑ z : Reg n,
            (∑ t : Reg n, (∏ j : Fin n, pauliBool (u j) (x j) (t j)) *
              (∏ j : Fin n, pauliBool (w j) (t j) (z j))) *
            (∏ j : Fin n, pauliBool (u j) (z j) (y j)) =
          ∏ j : Fin n, (pauliBool (u j) * pauliBool (w j) * pauliBool (u j)) (x j) (y j) := by
        have hstep1 (z : Reg n) :
            (∑ t : Reg n, (∏ j : Fin n, pauliBool (u j) (x j) (t j)) *
              (∏ j : Fin n, pauliBool (w j) (t j) (z j))) =
            ∏ j : Fin n, (pauliBool (u j) * pauliBool (w j)) (x j) (z j) := by
          simp_rw [← Finset.prod_mul_distrib]
          simpa [Matrix.mul_apply] using
            (Fintype.prod_sum (fun j b => pauliBool (u j) (x j) b * pauliBool (w j) b (z j))).symm
        simp_rw [hstep1, ← Finset.prod_mul_distrib]
        simpa [Matrix.mul_apply] using
          (Fintype.prod_sum (fun j b =>
            (pauliBool (u j) * pauliBool (w j)) (x j) b * pauliBool (u j) b (y j))).symm
      rw [hL]
      simp_rw [pauliBool_conj_pauliBool, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    simp_rw [hconj, smul_smul, ← Finset.sum_smul]
    congr 1
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    congr 1
    simp only [wordProb, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j a =>
      ν.p j a * if a = 0 ∨ w j = 0 ∨ a = w j then (1 : ℝ) else -1)]
    unfold pauliChannelEigenvalue
    refine Finset.prod_congr rfl fun j _ => ?_
    have hsumj := ν.sum_one j
    rw [Fin.sum_univ_four] at hsumj ⊢
    generalize h : w j = b
    fin_cases b
    · simp [pauliSiteRate, hsumj]
    · simp [pauliSiteRate, qX]; ring
    · simp [pauliSiteRate, qY]; ring
    · simp [pauliSiteRate, qZ]; ring
  calc ∑ u : Fin n → Fin 4, (ν.wordProb u : ℂ) •
        (pauliWord u * (∑ w : Fin n → Fin 4, pauliCoefficient A w • pauliWord w) * pauliWord u)
      = ∑ u : Fin n → Fin 4, ∑ w : Fin n → Fin 4,
          pauliCoefficient A w •
            ((ν.wordProb u : ℂ) • (pauliWord u * pauliWord w * pauliWord u)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
    _ = ∑ w : Fin n → Fin 4, pauliCoefficient A w •
          ∑ u : Fin n → Fin 4, (ν.wordProb u : ℂ) • (pauliWord u * pauliWord w * pauliWord u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => by rw [Finset.smul_sum]
    _ = ∑ w : Fin n → Fin 4,
          ((pauliChannelEigenvalue ν.qX ν.qY ν.qZ w : ℂ) * pauliCoefficient A w) • pauliWord w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hact w, smul_smul, mul_comm]

/-- Bundled `CPTPMap` on `Reg n` for any `LocalPauliNoiseSpec n`. -/
noncomputable def toCPTPMap {n : ℕ} (ν : LocalPauliNoiseSpec n) : CPTPMap (Reg n) (Reg n) :=
  CPTPMap.of_kraus_CPTPMap
    (fun u : Fin n → Fin 4 => (Real.sqrt (ν.wordProb u) : ℂ) • pauliWord u)
    (by
      have h1 :
          ∑ u : Fin n → Fin 4,
            ((Real.sqrt (ν.wordProb u) : ℂ) • pauliWord u)ᴴ *
              ((Real.sqrt (ν.wordProb u) : ℂ) • pauliWord u) =
          ∑ u : Fin n → Fin 4, (ν.wordProb u : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu := word_unitary u
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
        rw [Matrix.conjTranspose_smul, word_adjoint, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (ν.wordProb_nonneg u), hu]
      rw [h1, ← Finset.sum_smul, ← Complex.ofReal_sum, ν.sum_wordProb, Complex.ofReal_one,
        one_smul])

theorem toCPTPMap_apply_m {n : ℕ} (ν : LocalPauliNoiseSpec n) (ρ : MState (Reg n)) :
    (ν.toCPTPMap ρ).m = tensorPauliChannel ν.qX ν.qY ν.qZ ρ.m := by
  rw [CPTPMap.mat_coe_eq_apply_mat]
  simpa [toCPTPMap, CPTPMap.of_kraus_CPTPMap, HPMap.map, MatrixMap.of_kraus] using
    ν.kraus_eq_tensorPauliChannel ρ.m

/-- Convex-combination form `(ν.toCPTPMap ρ).M = ∑_u p_u • (ρ.uConj P_u).M`. -/
theorem toCPTPMap_M_eq_sum_uConj {n : ℕ} (ν : LocalPauliNoiseSpec n) (ρ : MState (Reg n)) :
    (ν.toCPTPMap ρ).M =
      ∑ u : Fin n → Fin 4, ν.wordProb u • (ρ.uConj ⟨pauliWord u, word_unitary u⟩).M := by
  apply Subtype.ext
  change (ν.toCPTPMap ρ).m = (∑ u : Fin n → Fin 4, ν.wordProb u • (ρ.uConj ⟨pauliWord u, word_unitary u⟩).M).mat
  rw [HermitianMat.mat_finset_sum, ν.toCPTPMap_apply_m, ← ν.kraus_eq_tensorPauliChannel ρ.m]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [HermitianMat.mat_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (ν.wordProb_nonneg u), RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- Every `LocalPauliNoiseSpec` is unital: it preserves `MState.uniform`. -/
theorem toCPTPMap_uniform {n : ℕ} (ν : LocalPauliNoiseSpec n) :
    ν.toCPTPMap (MState.uniform (d := Reg n)) = MState.uniform := by
  apply MState.ext_m
  rw [ν.toCPTPMap_apply_m]
  have hunif : (MState.uniform (d := Reg n)).m = ((1 / 2 : ℂ) ^ n) • pauliWord 0 := by
    rw [pauliWord_zero]
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) = (1 / 2 : ℂ) ^ n
      simp [ProbDistribution.uniform, hcard]
    · rfl
  rw [hunif]
  have hlin : tensorPauliChannel ν.qX ν.qY ν.qZ (((1 / 2 : ℂ) ^ n) • pauliWord 0) =
      ((1 / 2 : ℂ) ^ n) • tensorPauliChannel ν.qX ν.qY ν.qZ (pauliWord 0) := by
    unfold tensorPauliChannel
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold pauliCoefficient
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
    congr 1; ring
  rw [hlin, suppLemma4_tensorPauliChannel_pauliWord]
  have heig0 : pauliChannelEigenvalue ν.qX ν.qY ν.qZ 0 = 1 := by
    unfold pauliChannelEigenvalue pauliSiteRate; simp
  rw [heig0, Complex.ofReal_one, one_smul]

/-- Uniform `n`-qubit depolarizing noise specification with probability `p ∈ [0, 1]`. -/
noncomputable def depolarizing (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : LocalPauliNoiseSpec n where
  p _ a := if a = 0 then 1 - 3 * p / 4 else p / 4
  nonneg _ a := by fin_cases a <;> simp <;> linarith
  sum_one _ := by rw [Fin.sum_univ_four]; simp; ring

theorem depolarizing_qX {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n) :
    (depolarizing n p hp0 hp1).qX j = 1 - p := by simp [depolarizing, qX]; ring

theorem depolarizing_qY {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n) :
    (depolarizing n p hp0 hp1).qY j = 1 - p := by simp [depolarizing, qY]; ring

theorem depolarizing_qZ {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n) :
    (depolarizing n p hp0 hp1).qZ j = 1 - p := by simp [depolarizing, qZ]; ring

end LocalPauliNoiseSpec

/-- A single parameterized rotation slot `e^{-i θ H} W` inside an ansatz layer (Eq. 3 / Eq. 42). -/
structure RotationSlot (n : ℕ) where
  support : Finset (Fin n → Fin 4)
  eta : (Fin n → Fin 4) → ℝ
  fixedUnitary : Matrix.unitaryGroup (Reg n) ℂ

namespace RotationSlot

/-- Hermitian generator `H = ∑_{w ∈ support} eta_w P_w` of the slot. -/
noncomputable def generator {n : ℕ} (s : RotationSlot n) : Matrix (Reg n) (Reg n) ℂ :=
  pauliObservable s.support s.eta

theorem generator_isHermitian {n : ℕ} (s : RotationSlot n) : s.generator.IsHermitian :=
  isHermitian_pauliObservable s.support s.eta

/-- `ℓ₁` norm `‖η‖₁ = ∑_{w ∈ support} |η_w|` of the slot generator coefficients. -/
noncomputable def etaL1 {n : ℕ} (s : RotationSlot n) : ℝ :=
  ∑ w ∈ s.support, |s.eta w|

/-- Unitary matrix `exp(-i θ H) W` realized by the slot at parameter `θ`. -/
noncomputable def evalUnitary {n : ℕ} (s : RotationSlot n) (θ : ℝ) :
    Matrix.unitaryGroup (Reg n) ℂ :=
  expRotUnitary s.generator_isHermitian θ * s.fixedUnitary

end RotationSlot

/-- An ordered ansatz layer `U_l(θ_l) = ∏_m e^{-i θ_{lm} H_{lm}} W_{lm}` (Eqs. 1, 3). -/
abbrev AnsatzLayer (n : ℕ) := List (RotationSlot n)

/-- Evaluate an ordered list of rotation slots with corresponding angles as a single unitary. -/
noncomputable def evalAnsatzLayer {n : ℕ} :
    (slots : AnsatzLayer n) → (Fin slots.length → ℝ) → Matrix.unitaryGroup (Reg n) ℂ
  | [], _ => 1
  | s :: rest, θ =>
      evalAnsatzLayer rest (fun i => θ i.succ) * s.evalUnitary (θ 0)

/-- Concrete `L`-layer interleaved noisy variational circuit (Eqs. 1–8, Figs. 2 & 7):
`L` ordered unitary layers interleaved with `L + 1` tensor local Pauli noise layers `𝒩_0, …, 𝒩_L`. -/
structure NoisyCircuit (n L : ℕ) where
  layers : Fin L → AnsatzLayer n
  noise : Fin (L + 1) → LocalPauliNoiseSpec n

namespace NoisyCircuit

/-- Propagate an initial density matrix `ρ₀` through the first `k` layers (`0 ≤ k ≤ L`). -/
noncomputable def stateAfter {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    (k : ℕ) → k ≤ L → MState (Reg n)
  | 0, _ => (C.noise 0).toCPTPMap ρ₀
  | k + 1, hk =>
      let prev := C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)
      let U := evalAnsatzLayer (C.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)
      (C.noise ⟨k + 1, Nat.succ_lt_succ hk⟩).toCPTPMap (prev.uConj U)

/-- Final noisy output state `ρ_L(θ)` after all `L` unitary layers and `L + 1` noise layers. -/
noncomputable def finalState {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) : MState (Reg n) :=
  C.stateAfter θ ρ₀ L le_rfl

/-- State immediately before the final noise layer `𝒩_L`. -/
noncomputable def preFinalState {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) : MState (Reg n) :=
  match L with
  | 0 => ρ₀
  | L' + 1 =>
      let prev := C.stateAfter θ ρ₀ L' (Nat.le_succ L')
      let U := evalAnsatzLayer (C.layers ⟨L', Nat.lt_succ_self L'⟩) (θ ⟨L', Nat.lt_succ_self L'⟩)
      prev.uConj U

theorem finalState_eq_noise_preFinalState {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    C.finalState θ ρ₀ = (C.noise (Fin.last L)).toCPTPMap (C.preFinalState θ ρ₀) := by
  cases L with
  | zero => rfl
  | succ L' => rfl

/-- Noisy cost function `C̃(θ) = Re Tr(O · ρ_L(θ))` (Eq. 8 / Eq. 41). -/
noncomputable def noisyCost {n L : ℕ} (C : NoisyCircuit n L)
    (O : Matrix (Reg n) (Reg n) ℂ)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) : ℝ :=
  (Matrix.trace (O * (C.finalState θ ρ₀).m)).re

end NoisyCircuit

/-! ## Section 2: Unconditional Matrix Trace Hölder (`c002`), Lieb Joint Convexity, SSA, and Quantum Pinsker (`c003`) -/

/-- **Supplementary Lemma 1 (Eq. 47, general finite conjugate Schatten `(p, q)` trace Hölder, `c002`)**:
For any `A, B : Matrix (Reg n) (Reg n) ℂ` and conjugate exponents `p, q > 0` with `1/p + 1/q = 1`,
`‖Tr(Bᴴ * A)‖ ≤ ‖A‖_p · ‖B‖_q`. -/
theorem suppLemma1_schatten_trace_holder {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 / p + 1 / q = 1) (A B : Matrix (Reg n) (Reg n) ℂ) :
    ‖Matrix.trace (Bᴴ * A)‖ ≤ schattenNorm A p * schattenNorm B q := by
  have h1 : (Bᴴ * A).traceNorm = schattenNorm (Bᴴ * A) 1 := by
    rw [Matrix.traceNorm_eq_sum_singularValues, schattenNorm_eq_sum_singularValues_rpow _ zero_lt_one]
    simp
  have hB : schattenNorm Bᴴ q = schattenNorm B q := by
    rw [schattenNorm_eq_sum_singularValues_rpow Bᴴ hq, schattenNorm_eq_sum_singularValues_rpow B hq]
    -- Singular values of Bᴴ and B have equal p-th power sums via AB/BA nonzero eigenvalues.
    congr 1
    have hpos_sum (M : Matrix (Reg n) (Reg n) ℂ) :
        let X : HermitianMat (Reg n) ℂ := ⟨Mᴴ * M, Matrix.isHermitian_conjTranspose_mul_self M⟩
        ∑ i : Reg n, singularValues M i ^ q = (X ^ (q / 2)).trace := by
      intro X
      rw [HermitianMat.trace_rpow_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold singularValues
      have heig_eq :
          (Matrix.isHermitian_mul_conjTranspose_self Mᴴ).eigenvalues i = X.H.eigenvalues i := by
        have hM : (Mᴴ * (Mᴴ)ᴴ) = Mᴴ * M := by simp
        congr! 1
      rw [heig_eq, Real.sqrt_eq_rpow]
      have hnn : 0 ≤ X.H.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg M i
      rw [← Real.rpow_mul hnn]
      congr 1; ring
    let X1 : HermitianMat (Reg n) ℂ := ⟨(Bᴴ)ᴴ * Bᴴ, Matrix.isHermitian_conjTranspose_mul_self Bᴴ⟩
    let X2 : HermitianMat (Reg n) ℂ := ⟨Bᴴ * B, Matrix.isHermitian_conjTranspose_mul_self B⟩
    have hAB_BA : (X1 ^ (q / 2)).trace = (X2 ^ (q / 2)).trace := by
      obtain ⟨V, W, hB_svd⟩ := Matrix.exists_svd_sqrt_eigenvalues B
      let hH := Matrix.isHermitian_conjTranspose_mul_self B
      set D : HermitianMat (Reg n) ℂ := HermitianMat.diagonal ℂ (fun i => hH.eigenvalues i)
      have hB1 : X1 = D.conj V.val := by
        apply Subtype.ext
        change (Bᴴ)ᴴ * Bᴴ = (D.conj V.val).mat
        rw [Matrix.conjTranspose_conjTranspose]
        conv_lhs => rw [hB_svd]
        simp only [HermitianMat.conj_apply_mat, D, HermitianMat.diagonal_mat, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc W.valᴴ W.val, show W.valᴴ * W.val = 1 from W.2.1, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul]
          congr 1
          change Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i
          exact Real.mul_self_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i)
        · simp [Matrix.diagonal_apply_ne _ hij]
      have hB2 : X2 = D.conj W.val := by
        apply Subtype.ext
        change Bᴴ * B = (D.conj W.val).mat
        conv_lhs => rw [hB_svd]
        simp only [HermitianMat.conj_apply_mat, D, HermitianMat.diagonal_mat, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V.valᴴ V.val, show V.valᴴ * V.val = 1 from V.2.1, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul]
          congr 1
          change Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i
          exact Real.mul_self_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i)
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hB1, hB2, HermitianMat.rpow_conj_unitary D V, HermitianMat.rpow_conj_unitary D W,
        HermitianMat.trace_conj_unitary, HermitianMat.trace_conj_unitary]
    rw [hpos_sum Bᴴ, hpos_sum B]
    exact hAB_BA
  calc ‖Matrix.trace (Bᴴ * A)‖
      ≤ (Bᴴ * A).traceNorm := Matrix.abs_trace_le_traceNorm (Bᴴ * A)
    _ = schattenNorm (Bᴴ * A) 1 := h1
    _ ≤ schattenNorm Bᴴ q * schattenNorm A p :=
        schattenNorm_mul_le Bᴴ A zero_lt_one hq hp (by linarith)
    _ = schattenNorm A p * schattenNorm B q := by rw [hB, mul_comm]

/-- **Supplementary Lemma 1 (`(1, ∞)` specialization, `c002`)**:
`|Re Tr(O * A)| ≤ ‖A‖₁ · ‖O‖_op` unconditionally for all `O, A : Matrix (Reg n) (Reg n) ℂ`. -/
theorem suppLemma1_trace_opNorm_holder {n : ℕ} (O A : Matrix (Reg n) (Reg n) ℂ) :
    |(Matrix.trace (O * A)).re| ≤ A.traceNorm * ‖O‖ := by
  calc |(Matrix.trace (O * A)).re|
      ≤ ‖Matrix.trace (O * A)‖ := Complex.abs_re_le_norm _
    _ ≤ (O * A).traceNorm := Matrix.abs_trace_le_traceNorm (O * A)
    _ ≤ ‖O‖ * A.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm O A
    _ = A.traceNorm * ‖O‖ := mul_comm _ _

/-- Von Neumann entropy `S(ρ) = -Tr[ρ log ρ] = ∑_i -λ_i log λ_i` (in nats). -/
noncomputable def vNEntropy {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) : ℝ :=
  -⟪ρ.M, ρ.M.log⟫_ℝ

/-- Umegaki quantum relative entropy `D(A ‖ B) = Tr[A (log A - log B)]` (in nats). -/
noncomputable def umegakiRelEnt {d : Type*} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) : ℝ :=
  ⟪A, A.log - B.log⟫_ℝ

/-- Base-2 quantum relative entropy `D_2^{vN}(ρ ‖ σ) = D(ρ ‖ σ) / ln 2` (in bits). -/
noncomputable def qRelEntLog2 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : MState d) : ℝ :=
  umegakiRelEnt ρ.M σ.M / Real.log 2

/-- Spectral formula for `vNEntropy`: `S(ρ) = -∑_i λ_i log λ_i`. -/
theorem vNEntropy_eq_neg_sum_eig_log {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    vNEntropy ρ = -∑ i : d, ρ.Hermitian.eigenvalues i * Real.log (ρ.Hermitian.eigenvalues i) := by
  unfold vNEntropy
  congr 1
  rw [HermitianMat.inner_comm, HermitianMat.log, HermitianMat.inner_eq_re_trace]
  nth_rw 2 [← ρ.M.cfc_id]
  rw [← ρ.M.mat_cfc_mul, ← HermitianMat.trace_eq_re_trace, ← HermitianMat.sum_eigenvalues_eq_trace]
  obtain ⟨e, he⟩ := ρ.M.cfc_eigenvalues (Real.log * _root_.id)
  rw [he]
  simp only [Function.comp_apply, Pi.mul_apply, id_eq]
  rw [Equiv.sum_comp e (fun i => Real.log (ρ.M.H.eigenvalues i) * ρ.M.H.eigenvalues i)]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `vNEntropy ρ` equals the trace of `cfc (fun x => -x * Real.log x)`. -/
theorem vNEntropy_eq_trace_cfc {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    vNEntropy ρ = (ρ.M.cfc (fun x : ℝ => -(x * Real.log x))).trace := by
  rw [vNEntropy_eq_neg_sum_eig_log, HermitianMat.trace_cfc_eq, ← Finset.sum_neg_distrib]
  rfl

/-- Von Neumann entropy is nonnegative: `0 ≤ vNEntropy ρ`. -/
theorem vNEntropy_nonneg {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    0 ≤ vNEntropy ρ := by
  rw [vNEntropy_eq_neg_sum_eig_log, neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have h0 := ρ.eigenvalue_nonneg i
  have h1 := ρ.eigenvalue_le_one i
  rcases h0.eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonpos_of_nonneg_of_nonpos h.le (Real.log_nonpos h.le h1)

/-- Von Neumann entropy vanishes on a `Unique` (dimension-1) system. -/
theorem vNEntropy_unit_zero {d : Type*} [Fintype d] [DecidableEq d] [Unique d] (ρ : MState d) :
    vNEntropy ρ = 0 := by
  rw [vNEntropy_eq_neg_sum_eig_log]
  have hsum : ∑ i : d, ρ.Hermitian.eigenvalues i = 1 := by
    have h := ρ.M.sum_eigenvalues_eq_trace
    simpa [HermitianMat.trace_eq_re_trace, ρ.tr'] using h
  rw [Fintype.sum_unique] at hsum ⊢
  rw [hsum, Real.log_one, mul_zero, neg_zero]

/-- Von Neumann entropy is invariant under basis relabeling. -/
theorem vNEntropy_relabel {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (ρ : MState d₁) (e : d₂ ≃ d₁) :
    vNEntropy (ρ.relabel e) = vNEntropy ρ := by
  unfold vNEntropy
  change -⟪ρ.M.reindex e.symm, (ρ.M.reindex e.symm).log⟫_ℝ = -⟪ρ.M, ρ.M.log⟫_ℝ
  rw [HermitianMat.reindex_log, HermitianMat.reindex_inner, HermitianMat.reindex_reindex,
    Equiv.symm_symm, Equiv.symm_trans_self, HermitianMat.reindex_refl]

/-- Von Neumann entropy is invariant under unitary conjugation. -/
theorem vNEntropy_uConj {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U : Matrix.unitaryGroup d ℂ) :
    vNEntropy (ρ.uConj U) = vNEntropy ρ := by
  rw [vNEntropy_eq_trace_cfc, vNEntropy_eq_trace_cfc]
  exact HermitianMat.trace_cfc_conj_unitary ρ.M _ U

/-- Von Neumann entropy is additive on product states: `S(ρ₁ ⊗ ρ₂) = S(ρ₁) + S(ρ₂)`. -/
theorem vNEntropy_prod {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (ρ₁ : MState d₁) (ρ₂ : MState d₂) :
    vNEntropy (ρ₁ ⊗ᴹ ρ₂) = vNEntropy ρ₁ + vNEntropy ρ₂ := by
  obtain ⟨σ, hσ⟩ := MState.spectrum_prod ρ₁ ρ₂
  rw [vNEntropy_eq_neg_sum_eig_log, vNEntropy_eq_neg_sum_eig_log, vNEntropy_eq_neg_sum_eig_log]
  have hsum1 : ∑ i : d₁, ρ₁.Hermitian.eigenvalues i = 1 := by
    have h := ρ₁.M.sum_eigenvalues_eq_trace
    simpa [HermitianMat.trace_eq_re_trace, ρ₁.tr'] using h
  have hsum2 : ∑ j : d₂, ρ₂.Hermitian.eigenvalues j = 1 := by
    have h := ρ₂.M.sum_eigenvalues_eq_trace
    simpa [HermitianMat.trace_eq_re_trace, ρ₂.tr'] using h
  have heig : ∑ x : d₁ × d₂, (ρ₁ ⊗ᴹ ρ₂).Hermitian.eigenvalues x *
        Real.log ((ρ₁ ⊗ᴹ ρ₂).Hermitian.eigenvalues x) =
      ∑ i : d₁, ∑ j : d₂, (ρ₁.Hermitian.eigenvalues i * ρ₂.Hermitian.eigenvalues j) *
        Real.log (ρ₁.Hermitian.eigenvalues i * ρ₂.Hermitian.eigenvalues j) := by
    rw [← Fintype.sum_prod_type (f := fun p : d₁ × d₂ =>
      (ρ₁.Hermitian.eigenvalues p.1 * ρ₂.Hermitian.eigenvalues p.2) *
        Real.log (ρ₁.Hermitian.eigenvalues p.1 * ρ₂.Hermitian.eigenvalues p.2))]
    refine (Fintype.sum_equiv σ _ _ fun p => ?_).symm
    have hp := congrArg Subtype.val (hσ p.1 p.2)
    change (ρ₁ ⊗ᴹ ρ₂).Hermitian.eigenvalues (σ p) =
      ρ₁.Hermitian.eigenvalues p.1 * ρ₂.Hermitian.eigenvalues p.2 at hp
    rw [hp]
  rw [heig]
  have hsplit :
      ∑ i : d₁, ∑ j : d₂, (ρ₁.Hermitian.eigenvalues i * ρ₂.Hermitian.eigenvalues j) *
          Real.log (ρ₁.Hermitian.eigenvalues i * ρ₂.Hermitian.eigenvalues j) =
      (∑ i : d₁, ρ₁.Hermitian.eigenvalues i * Real.log (ρ₁.Hermitian.eigenvalues i)) *
        (∑ j : d₂, ρ₂.Hermitian.eigenvalues j) +
      (∑ i : d₁, ρ₁.Hermitian.eigenvalues i) *
        (∑ j : d₂, ρ₂.Hermitian.eigenvalues j * Real.log (ρ₂.Hermitian.eigenvalues j)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : ρ₁.Hermitian.eigenvalues i = 0
    · simp [hi]
    · by_cases hj : ρ₂.Hermitian.eigenvalues j = 0
      · simp [hj]
      · rw [Real.log_mul hi hj]; ring
  rw [hsplit, hsum1, hsum2, mul_one, one_mul, neg_add]

/-- Entropy of the maximally mixed state `MState.uniform` equals `Real.log (Fintype.card d)`. -/
theorem vNEntropy_uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    vNEntropy (MState.uniform (d := d)) = Real.log (Fintype.card d : ℝ) := by
  unfold vNEntropy
  have hlog : (MState.uniform (d := d)).M.log =
      (-Real.log (Fintype.card d : ℝ)) • (1 : HermitianMat d ℂ) := by
    rw [MState.uniform, MState.coe_ofClassical, HermitianMat.log, HermitianMat.cfc_diagonal]
    apply Subtype.ext
    ext x y
    change (Matrix.diagonal (fun i : d => (Real.log (ProbDistribution.uniform (α := d) i) : ℂ))) x y =
      (((-Real.log (Fintype.card d : ℝ)) • (1 : HermitianMat d ℂ)).mat) x y
    rw [HermitianMat.mat_smul, HermitianMat.mat_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    split_ifs
    · simp [ProbDistribution.uniform, Real.log_inv]
    · rfl
  rw [hlog, inner_smul_right, HermitianMat.inner_one, MState.tr, mul_one, neg_neg]

/-- Continuity of `A ↦ (A.cfc (fun x => x * Real.log x)).trace` on `HermitianMat d ℂ`,
giving continuity of `vNEntropy`. -/
theorem neg_vNEntropy_continuous {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (fun A : HermitianMat d ℂ => (A.cfc (fun x : ℝ => x * Real.log x)).trace) := by
  have htr : Continuous (HermitianMat.trace (n := d) (α := ℂ)) := by
    rw [funext HermitianMat.trace_eq_re_trace]
    fun_prop
  have hcfc : Continuous (fun A : HermitianMat d ℂ => A.cfc (fun x : ℝ => x * Real.log x)) :=
    HermitianMat.cfc_continuous Real.continuous_mul_log
  exact htr.comp hcfc

/-- Convexity of `-vNEntropy` on PSD matrices: `A ↦ Tr[A log A]` is convex on `0 ≤ A`,
directly from `HermitianMat.trace_function_convex_ici` (`Peierls`). -/
theorem neg_vNEntropy_convex_psd {d : Type*} [Fintype d] [DecidableEq d] :
    ConvexOn ℝ {A : HermitianMat d ℂ | 0 ≤ A}
      (fun A : HermitianMat d ℂ => (A.cfc (fun x : ℝ => x * Real.log x)).trace) :=
  HermitianMat.trace_function_convex_ici Real.convexOn_mul_log

/-- Unitary invariance of `umegakiRelEnt`. -/
theorem umegakiRelEnt_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    umegakiRelEnt (A.conj U.val) (B.conj U.val) = umegakiRelEnt A B := by
  unfold umegakiRelEnt
  rw [HermitianMat.log, HermitianMat.log, HermitianMat.cfc_conj_unitary,
    HermitianMat.cfc_conj_unitary, ← map_sub]
  simp only [HermitianMat.inner_eq_re_trace, HermitianMat.conj_apply_mat]
  congr 1
  calc (U.val * A.mat * U.valᴴ * (U.val * (A.cfc Real.log - B.cfc Real.log).mat * U.valᴴ)).trace
      = (U.val * A.mat * (U.valᴴ * U.val) * (A.cfc Real.log - B.cfc Real.log).mat * U.valᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((U.val * (A.mat * (A.cfc Real.log - B.cfc Real.log).mat)) * U.valᴴ).trace := by
          rw [show U.valᴴ * U.val = 1 from U.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U.valᴴ * (U.val * (A.mat * (A.cfc Real.log - B.cfc Real.log).mat))).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((U.valᴴ * U.val) * (A.mat * (A.cfc Real.log - B.cfc Real.log).mat)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (A.mat * (A.cfc Real.log - B.cfc Real.log).mat).trace := by
          rw [show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul]

/-- **Joint convexity of Umegaki relative entropy on positive definite matrices**:
proved directly from Lieb's concavity theorem (`LiebAndoTrace.liebTrace_jointlyConcaveOn_pdSet`)
by differentiating `s ↦ Tr[A^s B^{1-s}]` at `s = 1⁻`. -/
theorem umegakiRelEnt_jointlyConvex_pd {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (A₁ A₂ B₁ B₂ : HermitianMat d ℂ)
    (hA₁ : A₁.mat.PosDef) (hA₂ : A₂.mat.PosDef) (hB₁ : B₁.mat.PosDef) (hB₂ : B₂.mat.PosDef)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    umegakiRelEnt ((1 - θ) • A₁ + θ • A₂) ((1 - θ) • B₁ + θ • B₂) ≤
      (1 - θ) * umegakiRelEnt A₁ B₁ + θ * umegakiRelEnt A₂ B₂ := by
  -- Helper: bridge `⟪A^s, B^(1-s)⟫_ℝ` to `liebTraceMap s 1 (Φ A) (Φ B)`.
  let g (A B : HermitianMat d ℂ) (s : ℝ) : ℝ := ⟪A ^ s, B ^ (1 - s)⟫_ℝ
  have hg_lieb (A B : HermitianMat d ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) (s : ℝ) :
      g A B s = LiebAndoTrace.liebTraceMap (ℋ := EuclideanSpace ℂ d) s 1
        (HermitianMatBridge.Φ A.mat) (HermitianMatBridge.Φ B.mat) := by
    dsimp [g, LiebAndoTrace.liebTraceMap]
    rw [star_one, mul_one, mul_one, ← HermitianMatBridge.Φ_rpow A hA s,
      ← HermitianMatBridge.Φ_rpow B hB (1 - s), ← map_mul, HermitianMatBridge.traceRe_Φ_general,
      HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  -- Spectral formula and exact derivative at s = 1 for `g A B`.
  have hg_spec (A B : HermitianMat d ℂ) (hA : A.mat.PosDef) (hB : B.mat.PosDef) (s : ℝ) :
      g A B s = ∑ i : d, ∑ j : d,
        (A.H.eigenvalues i) ^ s * (B.H.eigenvalues j) ^ (1 - s) *
          ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 := by
    dsimp [g]
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, HermitianMat.rpow_eq_cfc,
      HermitianMat.rpow_eq_cfc, HermitianMat.mat_cfc, HermitianMat.mat_cfc,
      Matrix.IsHermitian.cfc_eq A.H, Matrix.IsHermitian.cfc_eq B.H]
    set UA := A.H.eigenvectorUnitary
    set UB := B.H.eigenvectorUnitary
    set C := UA.valᴴ * UB.val
    have htr :
        Matrix.trace ((A.H.cfc (· ^ s)) * (B.H.cfc (· ^ (1 - s)))) =
          ∑ i : d, ∑ j : d,
            (((A.H.eigenvalues i) ^ s : ℝ) : ℂ) * (((B.H.eigenvalues j) ^ (1 - s) : ℝ) : ℂ) *
              ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      have hcy :
          (UA.val * Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => x ^ s) ∘ A.H.eigenvalues) * UA.valᴴ *
            (UB.val * Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => x ^ (1 - s)) ∘ B.H.eigenvalues) * UB.valᴴ)).trace =
          (Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => x ^ s) ∘ A.H.eigenvalues) * C *
            Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => x ^ (1 - s)) ∘ B.H.eigenvalues) * Cᴴ).trace := by
        have hCstar : Cᴴ = UB.valᴴ * UA.val := by simp [C, Matrix.conjTranspose_mul]
        rw [hCstar]
        simp only [C, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm UA.val]
        simp only [Matrix.mul_assoc]
      rw [hcy]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, Complex.coe_algebraMap, mul_ite, ite_mul,
        zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hCij : C i j * Cᴴ j i = ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      change (((A.H.eigenvalues i ^ s : ℝ) : ℂ) * C i j * ((B.H.eigenvalues j ^ (1 - s) : ℝ) : ℂ)) * Cᴴ j i = _
      calc (((A.H.eigenvalues i ^ s : ℝ) : ℂ) * C i j * ((B.H.eigenvalues j ^ (1 - s) : ℝ) : ℂ)) * Cᴴ j i
          = ((A.H.eigenvalues i ^ s : ℝ) : ℂ) * ((B.H.eigenvalues j ^ (1 - s) : ℝ) : ℂ) *
              (C i j * Cᴴ j i) := by ring
        _ = ((A.H.eigenvalues i ^ s : ℝ) : ℂ) * ((B.H.eigenvalues j ^ (1 - s) : ℝ) : ℂ) *
              ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by rw [hCij]
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hg_at_one (A B : HermitianMat d ℂ) (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
      g A B 1 = A.trace := by
    rw [hg_spec A B hA hB 1]
    have hrow : ∀ i : d, ∑ j : d, ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 = 1 := by
      intro i
      have hU : (A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) *
          (A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val)ᴴ = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc B.H.eigenvectorUnitary.val,
          show B.H.eigenvectorUnitary.val * B.H.eigenvectorUnitary.valᴴ = 1 from B.H.eigenvectorUnitary.2.2,
          Matrix.one_mul, show A.H.eigenvectorUnitary.valᴴ * A.H.eigenvectorUnitary.val = 1 from A.H.eigenvectorUnitary.2.1]
      exact Matrix.unitary_row_sum_norm_sq _ hU i
    simp_rw [sub_self, Real.rpow_one, Real.rpow_zero, mul_one, ← Finset.mul_sum, hrow, mul_one]
    exact A.sum_eigenvalues_eq_trace
  have hg_deriv (A B : HermitianMat d ℂ) (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
      HasDerivAt (g A B) (umegakiRelEnt A B) 1 := by
    have hfun : g A B = fun s => ∑ i : d, ∑ j : d,
        (A.H.eigenvalues i) ^ s * (B.H.eigenvalues j) ^ (1 - s) *
          ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 :=
      funext (hg_spec A B hA hB)
    rw [hfun]
    have hterm (i j : d) :
        HasDerivAt
          (fun s : ℝ => (A.H.eigenvalues i) ^ s * (B.H.eigenvalues j) ^ (1 - s) *
            ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2)
          ((A.H.eigenvalues i * (Real.log (A.H.eigenvalues i) - Real.log (B.H.eigenvalues j))) *
            ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2) 1 := by
      have ha_pos : 0 < A.H.eigenvalues i := hA.eigenvalues_pos i
      have hb_pos : 0 < B.H.eigenvalues j := hB.eigenvalues_pos j
      have h1 : HasDerivAt (fun s : ℝ => (A.H.eigenvalues i) ^ s)
          ((A.H.eigenvalues i) ^ (1 : ℝ) * Real.log (A.H.eigenvalues i)) 1 := by
        have heq : (fun s : ℝ => (A.H.eigenvalues i) ^ s) =
            fun s : ℝ => Real.exp (Real.log (A.H.eigenvalues i) * s) := by
          funext s; rw [Real.rpow_def_of_pos ha_pos]
        rw [heq]
        have hd : HasDerivAt (fun s : ℝ => Real.exp (Real.log (A.H.eigenvalues i) * s))
            (Real.exp (Real.log (A.H.eigenvalues i) * 1) * (Real.log (A.H.eigenvalues i) * 1)) 1 :=
          ((hasDerivAt_id' (1 : ℝ)).const_mul (Real.log (A.H.eigenvalues i))).exp
        convert hd using 1
        rw [Real.rpow_one, mul_one, Real.exp_log ha_pos]
      have h2 : HasDerivAt (fun s : ℝ => (B.H.eigenvalues j) ^ (1 - s))
          (-((B.H.eigenvalues j) ^ (1 - (1 : ℝ)) * Real.log (B.H.eigenvalues j))) 1 := by
        have heq : (fun s : ℝ => (B.H.eigenvalues j) ^ (1 - s)) =
            fun s : ℝ => Real.exp (Real.log (B.H.eigenvalues j) * (1 - s)) := by
          funext s; rw [Real.rpow_def_of_pos hb_pos]
        rw [heq]
        have hd : HasDerivAt (fun s : ℝ => Real.exp (Real.log (B.H.eigenvalues j) * (1 - s)))
            (Real.exp (Real.log (B.H.eigenvalues j) * (1 - 1)) * (Real.log (B.H.eigenvalues j) * (-1))) 1 :=
          (((hasDerivAt_id' (1 : ℝ)).const_sub 1).const_mul (Real.log (B.H.eigenvalues j))).exp
        convert hd using 1
        simp only [sub_self, mul_zero, Real.exp_zero, Real.rpow_zero]
        ring
      convert (h1.mul h2).mul_const _ using 1
      simp only [sub_self, Real.rpow_one, Real.rpow_zero]
      ring
    have hsum_d := HasDerivAt.fun_sum (u := (Finset.univ : Finset d)) fun i _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset d)) fun j _ => hterm i j
    convert hsum_d using 1
    -- Identify the sum with `umegakiRelEnt A B = ⟪A, A.log - B.log⟫_ℝ`.
    unfold umegakiRelEnt
    rw [inner_sub_right]
    have hrow : ∀ i : d, ∑ j : d, ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 = 1 := by
      intro i
      have hU : (A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) *
          (A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val)ᴴ = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc B.H.eigenvectorUnitary.val,
          show B.H.eigenvectorUnitary.val * B.H.eigenvectorUnitary.valᴴ = 1 from B.H.eigenvectorUnitary.2.2,
          Matrix.one_mul, show A.H.eigenvectorUnitary.valᴴ * A.H.eigenvectorUnitary.val = 1 from A.H.eigenvectorUnitary.2.1]
      exact Matrix.unitary_row_sum_norm_sq _ hU i
    have hAlog : ⟪A, A.log⟫_ℝ = ∑ i : d, A.H.eigenvalues i * Real.log (A.H.eigenvalues i) := by
      rw [HermitianMat.inner_comm, HermitianMat.log, HermitianMat.inner_eq_re_trace]
      nth_rw 2 [← A.cfc_id]
      rw [← A.mat_cfc_mul, ← HermitianMat.trace_eq_re_trace, ← HermitianMat.sum_eigenvalues_eq_trace]
      obtain ⟨e, he⟩ := A.cfc_eigenvalues (Real.log * _root_.id)
      rw [he]
      simp only [Function.comp_apply, Pi.mul_apply, id_eq]
      rw [Equiv.sum_comp e (fun i => Real.log (A.H.eigenvalues i) * A.H.eigenvalues i)]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hBlog : ⟪A, B.log⟫_ℝ = ∑ i : d, ∑ j : d,
        A.H.eigenvalues i * Real.log (B.H.eigenvalues j) *
          ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 := by
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, HermitianMat.log,
        HermitianMat.mat_cfc, Matrix.IsHermitian.cfc_eq B.H]
      set UA := A.H.eigenvectorUnitary
      set UB := B.H.eigenvectorUnitary
      set C := UA.valᴴ * UB.val
      have htr :
          Matrix.trace (A.mat * B.H.cfc Real.log) =
            ∑ i : d, ∑ j : d,
              ((A.H.eigenvalues i : ℝ) : ℂ) * ((Real.log (B.H.eigenvalues j) : ℝ) : ℂ) *
                ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [A.H.spectral_theorem]
        simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
        have hcy :
            (UA.val * Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) * UA.valᴴ *
              (UB.val * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ B.H.eigenvalues) * UB.valᴴ)).trace =
            (Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) * C *
              Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ B.H.eigenvalues) * Cᴴ).trace := by
          have hCstar : Cᴴ = UB.valᴴ * UA.val := by simp [C, Matrix.conjTranspose_mul]
          rw [hCstar]; simp only [C, Matrix.mul_assoc]; rw [Matrix.trace_mul_comm UA.val]; simp only [Matrix.mul_assoc]
        rw [hcy]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Function.comp_apply, Complex.coe_algebraMap, mul_ite, ite_mul,
          zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hCij : C i j * Cᴴ j i = ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        change (((A.H.eigenvalues i : ℝ) : ℂ) * C i j * ((Real.log (B.H.eigenvalues j) : ℝ) : ℂ)) * Cᴴ j i = _
        calc (((A.H.eigenvalues i : ℝ) : ℂ) * C i j * ((Real.log (B.H.eigenvalues j) : ℝ) : ℂ)) * Cᴴ j i
            = ((A.H.eigenvalues i : ℝ) : ℂ) * ((Real.log (B.H.eigenvalues j) : ℝ) : ℂ) *
                (C i j * Cᴴ j i) := by ring
          _ = ((A.H.eigenvalues i : ℝ) : ℂ) * ((Real.log (B.H.eigenvalues j) : ℝ) : ℂ) *
                ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by rw [hCij]
      rw [htr, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hAlog, hBlog]
    have hsplit :
        ∑ i : d, ∑ j : d,
          A.H.eigenvalues i * (Real.log (A.H.eigenvalues i) - Real.log (B.H.eigenvalues j)) *
            ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 =
        (∑ i : d, A.H.eigenvalues i * Real.log (A.H.eigenvalues i) *
            ∑ j : d, ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2) -
        ∑ i : d, ∑ j : d,
          A.H.eigenvalues i * Real.log (B.H.eigenvalues j) *
            ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    simp_rw [hrow, mul_one]
  -- Now apply Lieb concavity on `s ∈ (0, 1)` and pass `s → 1⁻`!
  set Aθ := (1 - θ) • A₁ + θ • A₂
  set Bθ := (1 - θ) • B₁ + θ • B₂
  have hAθ : Aθ.mat.PosDef := by
    have h1 : 0 ≤ 1 - θ := by linarith
    rcases hθ0.eq_or_lt with rfl | hθ_pos
    · simpa [Aθ] using hA₁
    · rcases hθ1.eq_or_lt with rfl | hθ_lt1
      · simpa [Aθ] using hA₂
      · exact (hA₁.smul (by linarith)).add (hA₂.smul hθ_pos)
  have hBθ : Bθ.mat.PosDef := by
    rcases hθ0.eq_or_lt with rfl | hθ_pos
    · simpa [Bθ] using hB₁
    · rcases hθ1.eq_or_lt with rfl | hθ_lt1
      · simpa [Bθ] using hB₂
      · exact (hB₁.smul (by linarith)).add (hB₂.smul hθ_pos)
  have htend (A B : HermitianMat d ℂ) (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
      Filter.Tendsto (fun s : ℝ => (A.trace - g A B s) / (1 - s)) (𝓝[<] 1) (𝓝 (umegakiRelEnt A B)) := by
    have hd := (hasDerivAt_iff_tendsto_slope.mp (hg_deriv A B hA hB)).mono_left
      (nhdsWithin_mono 1 fun s hs => ne_of_lt hs)
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    rw [slope_def_field, hg_at_one A B hA hB]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hs)
    have hne' : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
    field_simp [hne, hne']; ring
  have hL := htend Aθ Bθ hAθ hBθ
  have hR := ((htend A₁ B₁ hA₁ hB₁).const_mul (1 - θ)).add ((htend A₂ B₂ hA₂ hB₂).const_mul θ)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s ⟨hs0, hs1⟩
  have hconc := LiebAndoTrace.liebTrace_jointlyConcaveOn_pdSet (ℋ := EuclideanSpace ℂ d)
    hs0 hs1 (1 : EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d)
    (HermitianMatBridge.Φ_mem_pdSet A₁ hA₁) (HermitianMatBridge.Φ_mem_pdSet A₂ hA₂)
    (HermitianMatBridge.Φ_mem_pdSet B₁ hB₁) (HermitianMatBridge.Φ_mem_pdSet B₂ hB₂) hθ0 hθ1
  have hΦA : (1 - θ) • HermitianMatBridge.Φ A₁.mat + θ • HermitianMatBridge.Φ A₂.mat =
      HermitianMatBridge.Φ Aθ.mat := by
    change ((1 - θ : ℝ) : ℂ) • HermitianMatBridge.Φ A₁.mat + ((θ : ℝ) : ℂ) • HermitianMatBridge.Φ A₂.mat =
      HermitianMatBridge.Φ (((1 - θ : ℝ) : ℂ) • A₁.mat + ((θ : ℝ) : ℂ) • A₂.mat)
    rw [map_add, map_smul, map_smul]
  have hΦB : (1 - θ) • HermitianMatBridge.Φ B₁.mat + θ • HermitianMatBridge.Φ B₂.mat =
      HermitianMatBridge.Φ Bθ.mat := by
    change ((1 - θ : ℝ) : ℂ) • HermitianMatBridge.Φ B₁.mat + ((θ : ℝ) : ℂ) • HermitianMatBridge.Φ B₂.mat =
      HermitianMatBridge.Φ (((1 - θ : ℝ) : ℂ) • B₁.mat + ((θ : ℝ) : ℂ) • B₂.mat)
    rw [map_add, map_smul, map_smul]
  rw [hΦA, hΦB] at hconc
  rw [← hg_lieb Aθ Bθ (HermitianMat.zero_le_iff.mpr hAθ.posSemidef)
        (HermitianMat.zero_le_iff.mpr hBθ.posSemidef) s,
      ← hg_lieb A₁ B₁ (HermitianMat.zero_le_iff.mpr hA₁.posSemidef)
        (HermitianMat.zero_le_iff.mpr hB₁.posSemidef) s,
      ← hg_lieb A₂ B₂ (HermitianMat.zero_le_iff.mpr hA₂.posSemidef)
        (HermitianMat.zero_le_iff.mpr hB₂.posSemidef) s] at hconc
  have htr_lin : Aθ.trace = (1 - θ) * A₁.trace + θ * A₂.trace := by
    simp [Aθ, HermitianMat.trace_add, HermitianMat.trace_smul]
  rw [htr_lin]
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  simp only [smul_eq_mul] at hconc
  have hnum : ((1 - θ) * A₁.trace + θ * A₂.trace) - g Aθ Bθ s ≤
      (1 - θ) * (A₁.trace - g A₁ B₁ s) + θ * (A₂.trace - g A₂ B₂ s) := by linarith
  calc (((1 - θ) * A₁.trace + θ * A₂.trace) - g Aθ Bθ s) / (1 - s)
      ≤ ((1 - θ) * (A₁.trace - g A₁ B₁ s) + θ * (A₂.trace - g A₂ B₂ s)) / (1 - s) :=
        div_le_div_of_nonneg_right hnum h1ms.le
    _ = (1 - θ) * ((A₁.trace - g A₁ B₁ s) / (1 - s)) +
        θ * ((A₂.trace - g A₂ B₂ s) / (1 - s)) := by ring

/-- Continuity limit `umegakiRelEnt (A + ε I) (B + ε I) → umegakiRelEnt A B` as `ε → 0⁺`
whenever `0 ≤ A, B` and `B.ker ≤ A.ker`. -/
theorem tendsto_umegakiRelEnt_add_eps {d : Type*} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) (_hA : 0 ≤ A) (hB : 0 ≤ B) (hker : B.ker ≤ A.ker) :
    Filter.Tendsto (fun ε : ℝ => umegakiRelEnt (A + ε • 1) (B + ε • 1))
      (𝓝[>] 0) (𝓝 (umegakiRelEnt A B)) := by
  unfold umegakiRelEnt
  simp_rw [inner_sub_right]
  refine Filter.Tendsto.sub ?_ ?_
  · -- First term: `⟪A + ε I, (A + ε I).log⟫ = ((A + ε I).cfc (x ↦ x log x)).trace`.
    have hEq (X : HermitianMat d ℂ) :
        ⟪X, X.log⟫_ℝ = (X.cfc (fun x : ℝ => x * Real.log x)).trace := by
      rw [HermitianMat.inner_comm, HermitianMat.log, HermitianMat.inner_eq_re_trace]
      nth_rw 2 [← X.cfc_id]
      rw [← X.mat_cfc_mul, ← HermitianMat.trace_eq_re_trace, ← HermitianMat.sum_eigenvalues_eq_trace,
        HermitianMat.trace_cfc_eq]
      obtain ⟨e, he⟩ := X.cfc_eigenvalues (Real.log * _root_.id)
      rw [he]
      simp only [Function.comp_apply, Pi.mul_apply, id_eq]
      rw [Equiv.sum_comp e (fun i => Real.log (X.H.eigenvalues i) * X.H.eigenvalues i)]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [hEq]
    have hcont : Continuous (fun ε : ℝ => A + ε • (1 : HermitianMat d ℂ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht := ((neg_vNEntropy_continuous.comp hcont).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    change Filter.Tendsto (fun ε : ℝ => ((A + ε • (1 : HermitianMat d ℂ)).cfc (fun x : ℝ => x * Real.log x)).trace)
      (𝓝[>] 0) (𝓝 (((A + (0 : ℝ) • (1 : HermitianMat d ℂ)).cfc (fun x : ℝ => x * Real.log x)).trace)) at ht
    simpa only [zero_smul, add_zero] using ht
  · -- Second term: expand in B's eigenbasis!
    have hBlog_eq (ε : ℝ) : (B + ε • (1 : HermitianMat d ℂ)).log = B.cfc (fun x => Real.log (x + ε)) := by
      have hadd : B + ε • (1 : HermitianMat d ℂ) = B.cfc (fun x => x + ε) := by
        rw [B.cfc_add_apply, HermitianMat.cfc_id', HermitianMat.cfc_const]
      rw [hadd, HermitianMat.log, B.cfc_comp_apply]
    have hinner_cfc (C : HermitianMat d ℂ) (f : ℝ → ℝ) :
        ⟪C, B.cfc f⟫_ℝ = ∑ i : d,
          ((B.H.eigenvectorUnitary.valᴴ * C.mat * B.H.eigenvectorUnitary.val) i i).re *
            f (B.H.eigenvalues i) := by
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, HermitianMat.mat_cfc,
        Matrix.IsHermitian.cfc_eq B.H]
      set U := B.H.eigenvectorUnitary
      have htr : Matrix.trace (C.mat * B.H.cfc f) =
          Matrix.trace ((U.valᴴ * C.mat * U.val) * Matrix.diagonal (RCLike.ofReal ∘ f ∘ B.H.eigenvalues)) := by
        simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
        calc (C.mat * (U.val * Matrix.diagonal (RCLike.ofReal ∘ f ∘ B.H.eigenvalues) * U.valᴴ)).trace
            = ((C.mat * U.val * Matrix.diagonal (RCLike.ofReal ∘ f ∘ B.H.eigenvalues)) * U.valᴴ).trace := by
                simp only [Matrix.mul_assoc]
          _ = (U.valᴴ * (C.mat * U.val * Matrix.diagonal (RCLike.ofReal ∘ f ∘ B.H.eigenvalues))).trace :=
                Matrix.trace_mul_comm _ _
          _ = (U.valᴴ * C.mat * U.val * Matrix.diagonal (RCLike.ofReal ∘ f ∘ B.H.eigenvalues)).trace := by
                simp only [Matrix.mul_assoc]
      rw [htr, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
        Complex.coe_algebraMap, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have hdiag_add (ε : ℝ) (i : d) :
        ((B.H.eigenvectorUnitary.valᴴ * (A + ε • (1 : HermitianMat d ℂ)).mat *
            B.H.eigenvectorUnitary.val) i i).re =
          ((B.H.eigenvectorUnitary.valᴴ * A.mat * B.H.eigenvectorUnitary.val) i i).re + ε := by
      have hU : B.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val = 1 := B.H.eigenvectorUnitary.2.1
      have hmat :
          B.H.eigenvectorUnitary.valᴴ * (A + ε • (1 : HermitianMat d ℂ)).mat * B.H.eigenvectorUnitary.val =
            B.H.eigenvectorUnitary.valᴴ * A.mat * B.H.eigenvectorUnitary.val +
              ε • (1 : Matrix d d ℂ) := by
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
      rw [hmat]; simp [Complex.real_smul]
    simp_rw [hBlog_eq, hinner_cfc, hdiag_add]
    rw [HermitianMat.log, hinner_cfc]
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hi : B.H.eigenvalues i = 0
    · -- Since `v_i ∈ ker B ≤ ker A`, diagonal entry `(Uᴴ A U)_{ii} = 0`, so term is `ε * log ε → 0`.
      have hAii : ((B.H.eigenvectorUnitary.valᴴ * A.mat * B.H.eigenvectorUnitary.val) i i).re = 0 := by
        let v : EuclideanSpace ℂ d := B.H.eigenvectorBasis i
        have hvB : v ∈ B.ker := by
          rw [HermitianMat.mem_ker_iff_mulVec_zero]
          have hmv := B.H.mulVec_eigenvectorBasis i
          simpa [v, hi] using hmv
        have hvA : v ∈ A.ker := hker hvB
        rw [HermitianMat.mem_ker_iff_mulVec_zero] at hvA
        have hcalc : (B.H.eigenvectorUnitary.valᴴ * A.mat * B.H.eigenvectorUnitary.val) i i =
            star v.ofLp ⬝ᵥ (A.mat.mulVec v.ofLp) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
            Pi.star_apply, v, Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hcalc, hvA, dotProduct_zero, Complex.zero_re]
      rw [hi, hAii, zero_mul]
      simp_rw [zero_add]
      have h0 : Filter.Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h0
    · have hpos : 0 < B.H.eigenvalues i :=
        lt_of_le_of_ne ((HermitianMat.zero_le_iff.mp hB).eigenvalues_nonneg i) (Ne.symm hi)
      have h1 : Filter.Tendsto
          (fun ε : ℝ => ((B.H.eigenvectorUnitary.valᴴ * A.mat * B.H.eigenvectorUnitary.val) i i).re + ε)
          (𝓝[>] 0) (𝓝 ((B.H.eigenvectorUnitary.valᴴ * A.mat * B.H.eigenvectorUnitary.val) i i).re) := by
        have ht := (tendsto_const_nhds (x := ((B.H.eigenvectorUnitary.valᴴ * A.mat * B.H.eigenvectorUnitary.val) i i).re)).add
          (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))))
        simpa only [id_eq, add_zero] using ht
      have h2 : Filter.Tendsto (fun ε : ℝ => Real.log (B.H.eigenvalues i + ε))
          (𝓝[>] 0) (𝓝 (Real.log (B.H.eigenvalues i))) := by
        have ht : Filter.Tendsto (fun ε : ℝ => B.H.eigenvalues i + ε)
            (𝓝[>] 0) (𝓝 (B.H.eigenvalues i)) := by
          have ht' := (tendsto_const_nhds (x := B.H.eigenvalues i)).add
            (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))))
          simpa only [id_eq, add_zero] using ht'
        exact (Real.continuousAt_log hpos.ne').tendsto.comp ht
      exact h1.mul h2

/-- Helper: if `A ≥ 0` and `⟨v, A v⟩ = 0`, then `v ∈ A.ker`. -/
private theorem mem_ker_of_dotProduct_eq_zero {d : Type*} [Fintype d] [DecidableEq d]
    {A : HermitianMat d ℂ} (hA : 0 ≤ A) (v : EuclideanSpace ℂ d)
    (hquad0 : star v.ofLp ⬝ᵥ (A.mat.mulVec v.ofLp) = 0) : v ∈ A.ker := by
  rw [HermitianMat.mem_ker_iff_mulVec_zero]
  open MatrixOrder in
  have hpsd : 0 ≤ A.mat := Matrix.nonneg_iff_posSemidef.mpr (HermitianMat.zero_le_iff.mp hA)
  have hsq : (CFC.sqrt A.mat)ᴴ * CFC.sqrt A.mat = A.mat := by
    have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A.mat)).1
    rw [hs.eq, CFC.sqrt_mul_sqrt_self A.mat hpsd]
  have hsqrt0 : (CFC.sqrt A.mat).mulVec v.ofLp = 0 := by
    have hinner0 : star ((CFC.sqrt A.mat).mulVec v.ofLp) ⬝ᵥ ((CFC.sqrt A.mat).mulVec v.ofLp) = 0 := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hsq,
        ← Matrix.dotProduct_mulVec]
      exact hquad0
    ext j
    have hsum0 : ∑ k : d, ‖((CFC.sqrt A.mat).mulVec v.ofLp) k‖ ^ 2 = 0 := by
      have := congrArg Complex.re hinner0
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at this
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)))
  rw [← CFC.sqrt_mul_sqrt_self A.mat hpsd, ← Matrix.mulVec_mulVec, hsqrt0, Matrix.mulVec_zero]

/-- **Joint convexity of Umegaki relative entropy for ALL PSD matrices** with `Bᵢ.ker ≤ Aᵢ.ker`. -/
theorem umegakiRelEnt_jointlyConvex_psd {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (A₁ A₂ B₁ B₂ : HermitianMat d ℂ)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hker₁ : B₁.ker ≤ A₁.ker) (hker₂ : B₂.ker ≤ A₂.ker)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    umegakiRelEnt ((1 - θ) • A₁ + θ • A₂) ((1 - θ) • B₁ + θ • B₂) ≤
      (1 - θ) * umegakiRelEnt A₁ B₁ + θ * umegakiRelEnt A₂ B₂ := by
  have hker_mix : ((1 - θ) • B₁ + θ • B₂).ker ≤ ((1 - θ) • A₁ + θ • A₂).ker := by
    intro v hv
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
    have hterm_zero (B : HermitianMat d ℂ) (hB : 0 ≤ B) {c : ℝ} (hc : 0 < c)
        (hsum : star v.ofLp ⬝ᵥ (((1 - θ) • B₁ + θ • B₂).mat.mulVec v.ofLp) = 0)
        (hle : (c * (star v.ofLp ⬝ᵥ (B.mat.mulVec v.ofLp)).re) ≤
          (star v.ofLp ⬝ᵥ (((1 - θ) • B₁ + θ • B₂).mat.mulVec v.ofLp)).re) :
        v ∈ B.ker := by
      have hnonneg : 0 ≤ star v.ofLp ⬝ᵥ (B.mat.mulVec v.ofLp) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp hB)).2 v.ofLp
      have h0 : 0 ≤ (star v.ofLp ⬝ᵥ (B.mat.mulVec v.ofLp)).re := (Complex.nonneg_iff.mp hnonneg).1
      have hre0 : (star v.ofLp ⬝ᵥ (B.mat.mulVec v.ofLp)).re = 0 := by
        rw [hsum, Complex.zero_re] at hle; nlinarith
      exact mem_ker_of_dotProduct_eq_zero hB v (Complex.ext hre0 (Complex.nonneg_iff.mp hnonneg).2.symm)
    have hq0 : star v.ofLp ⬝ᵥ (((1 - θ) • B₁ + θ • B₂).mat.mulVec v.ofLp) = 0 := by
      rw [hv, dotProduct_zero]
    have hsplit : (star v.ofLp ⬝ᵥ (((1 - θ) • B₁ + θ • B₂).mat.mulVec v.ofLp)).re =
        (1 - θ) * (star v.ofLp ⬝ᵥ (B₁.mat.mulVec v.ofLp)).re +
        θ * (star v.ofLp ⬝ᵥ (B₂.mat.mulVec v.ofLp)).re := by
      simp [HermitianMat.mat_add, HermitianMat.mat_smul,
        Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    have hb1_nn : 0 ≤ (star v.ofLp ⬝ᵥ (B₁.mat.mulVec v.ofLp)).re :=
      (Complex.nonneg_iff.mp
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp hB₁)).2 v.ofLp)).1
    have hb2_nn : 0 ≤ (star v.ofLp ⬝ᵥ (B₂.mat.mulVec v.ofLp)).re :=
      (Complex.nonneg_iff.mp
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp hB₂)).2 v.ofLp)).1
    have hA1 : (1 - θ) • (A₁.mat.mulVec v.ofLp) = 0 := by
      rcases (sub_nonneg.mpr hθ1).eq_or_lt with h0 | hpos
      · rw [← h0, zero_smul]
      · have hv1 : v ∈ A₁.ker := hker₁ (hterm_zero B₁ hB₁ hpos hq0 (by nlinarith))
        rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv1
        rw [hv1, smul_zero]
    have hA2 : θ • (A₂.mat.mulVec v.ofLp) = 0 := by
      rcases hθ0.eq_or_lt with rfl | hpos
      · rw [zero_smul]
      · have hv2 : v ∈ A₂.ker := hker₂ (hterm_zero B₂ hB₂ hpos hq0 (by nlinarith))
        rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv2
        rw [hv2, smul_zero]
    simp only [HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hA1, hA2, add_zero]
  have hpd (X : HermitianMat d ℂ) (hX : 0 ≤ X) {ε : ℝ} (hε : 0 < ε) : (X + ε • 1).mat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(X + ε • 1).H, fun x hx => ?_⟩
    have h1 : 0 ≤ star x ⬝ᵥ (X.mat.mulVec x) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp hX)).2 x
    have h2 : star x ⬝ᵥ (ε • (1 : Matrix d d ℂ)).mulVec x = ((ε : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
      simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
    have h3 : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
    have h4 : 0 < ((ε : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
      rw [Complex.pos_iff] at h3 ⊢
      refine ⟨by simp [Complex.mul_re, ← h3.2, mul_pos hε h3.1], by simp [Complex.mul_im, ← h3.2]⟩
    simpa [HermitianMat.mat_add, HermitianMat.mat_smul,
      Matrix.add_mulVec, dotProduct_add, h2] using add_pos_of_nonneg_of_pos h1 h4
  have hL := tendsto_umegakiRelEnt_add_eps ((1 - θ) • A₁ + θ • A₂) ((1 - θ) • B₁ + θ • B₂)
    (add_nonneg (smul_nonneg (by linarith) hA₁) (smul_nonneg hθ0 hA₂))
    (add_nonneg (smul_nonneg (by linarith) hB₁) (smul_nonneg hθ0 hB₂)) hker_mix
  have hR := ((tendsto_umegakiRelEnt_add_eps A₁ B₁ hA₁ hB₁ hker₁).const_mul (1 - θ)).add
    ((tendsto_umegakiRelEnt_add_eps A₂ B₂ hA₂ hB₂ hker₂).const_mul θ)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hcomb (X₁ X₂ : HermitianMat d ℂ) :
      ((1 - θ) • X₁ + θ • X₂) + ε • (1 : HermitianMat d ℂ) =
        (1 - θ) • (X₁ + ε • 1) + θ • (X₂ + ε • 1) := by
    module
  rw [hcomb A₁ A₂, hcomb B₁ B₂]
  exact umegakiRelEnt_jointlyConvex_pd (A₁ + ε • 1) (A₂ + ε • 1) (B₁ + ε • 1) (B₂ + ε • 1)
    (hpd A₁ hA₁ hε) (hpd A₂ hA₂ hε) (hpd B₁ hB₁ hε) (hpd B₂ hB₂ hε) hθ0 hθ1

/-- Iterated joint convexity of `umegakiRelEnt` over any finite convex combination of PSD pairs. -/
theorem umegakiRelEnt_jointlyConvex_finset {d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (s : Finset ι) (w : ι → ℝ) (As Bs : ι → HermitianMat d ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hA : ∀ i ∈ s, 0 ≤ As i) (hB : ∀ i ∈ s, 0 ≤ Bs i)
    (hker : ∀ i ∈ s, (Bs i).ker ≤ (As i).ker) :
    umegakiRelEnt (∑ i ∈ s, w i • As i) (∑ i ∈ s, w i • Bs i) ≤
      ∑ i ∈ s, w i * umegakiRelEnt (As i) (Bs i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    rw [Finset.sum_insert ha] at hsum
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i hi => hw i (Finset.mem_insert_of_mem hi)
    rcases hws.eq_or_lt with hs0 | hs_pos
    · have hwa1 : w a = 1 := by linarith
      have hwi0 : ∀ i ∈ s, w i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          hw j (Finset.mem_insert_of_mem hj)).mp hs0.symm i hi
      have hsA : ∑ i ∈ s, w i • As i = 0 := Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_smul]
      have hsB : ∑ i ∈ s, w i • Bs i = 0 := Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_smul]
      have hsD : ∑ i ∈ s, w i * umegakiRelEnt (As i) (Bs i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul]
      rw [hwa1, one_smul, one_smul, one_mul, hsA, hsB, hsD, add_zero, add_zero, add_zero]
    · set r := ∑ i ∈ s, w i
      have hr : r = 1 - w a := by dsimp [r]; linarith
      let w' : ι → ℝ := fun i => w i / r
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi => div_nonneg (hw i (Finset.mem_insert_of_mem hi)) hs_pos.le
      have hsum' : ∑ i ∈ s, w' i = 1 := by dsimp [w']; rw [← Finset.sum_div]; exact div_self hs_pos.ne'
      have hArest : 0 ≤ ∑ i ∈ s, w' i • As i :=
        Finset.sum_nonneg fun i hi => smul_nonneg (hw' i hi) (hA i (Finset.mem_insert_of_mem hi))
      have hBrest : 0 ≤ ∑ i ∈ s, w' i • Bs i :=
        Finset.sum_nonneg fun i hi => smul_nonneg (hw' i hi) (hB i (Finset.mem_insert_of_mem hi))
      have hker_rest : (∑ i ∈ s, w' i • Bs i).ker ≤ (∑ i ∈ s, w' i • As i).ker := by
        -- Prove ker(∑ w'_i B_i) ≤ ker(∑ w'_i A_i) via quadratic form!
        intro v hv
        rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
        have hq0 : (star v.ofLp ⬝ᵥ ((∑ i ∈ s, w' i • Bs i).mat.mulVec v.ofLp)).re = 0 := by
          rw [hv, dotProduct_zero, Complex.zero_re]
        have hq_sum : (star v.ofLp ⬝ᵥ ((∑ i ∈ s, w' i • Bs i).mat.mulVec v.ofLp)).re =
            ∑ i ∈ s, w' i * (star v.ofLp ⬝ᵥ ((Bs i).mat.mulVec v.ofLp)).re := by
          rw [HermitianMat.mat_finset_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [HermitianMat.mat_smul, Matrix.smul_mulVec, dotProduct_smul]
        rw [hq_sum] at hq0
        have heach : ∀ i ∈ s, w' i • ((As i).mat.mulVec v.ofLp) = 0 := by
          intro i hi
          rcases (hw' i hi).eq_or_lt with h0 | hpos
          · rw [← h0, zero_smul]
          · have hnonneg (j : ι) (hj : j ∈ s) :
                0 ≤ star v.ofLp ⬝ᵥ ((Bs j).mat.mulVec v.ofLp) :=
              (Matrix.posSemidef_iff_dotProduct_mulVec.mp
                (HermitianMat.zero_le_iff.mp (hB j (Finset.mem_insert_of_mem hj)))).2 v.ofLp
            have hterm0 : w' i * (star v.ofLp ⬝ᵥ ((Bs i).mat.mulVec v.ofLp)).re = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
                mul_nonneg (hw' j hj) (Complex.nonneg_iff.mp (hnonneg j hj)).1).mp hq0 i hi
            have hre0 : (star v.ofLp ⬝ᵥ ((Bs i).mat.mulVec v.ofLp)).re = 0 :=
              (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
            have hquad0 : star v.ofLp ⬝ᵥ ((Bs i).mat.mulVec v.ofLp) = 0 :=
              Complex.ext hre0 (Complex.nonneg_iff.mp (hnonneg i hi)).2.symm
            have hvB : v ∈ (Bs i).ker :=
              mem_ker_of_dotProduct_eq_zero (hB i (Finset.mem_insert_of_mem hi)) v hquad0
            have hvA := hker i (Finset.mem_insert_of_mem hi) hvB
            rw [HermitianMat.mem_ker_iff_mulVec_zero] at hvA
            rw [hvA, smul_zero]
        rw [HermitianMat.mat_finset_sum, Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun i hi => ?_
        simpa [HermitianMat.mat_smul, Matrix.smul_mulVec] using heach i hi
      have hscale (Xs : ι → HermitianMat d ℂ) :
          ∑ i ∈ s, w i • Xs i = r • ∑ i ∈ s, w' i • Xs i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [w']; rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      rw [hscale As, hscale Bs]
      have hjc := umegakiRelEnt_jointlyConvex_psd (As a) (∑ i ∈ s, w' i • As i)
        (Bs a) (∑ i ∈ s, w' i • Bs i)
        (hA a (Finset.mem_insert_self a s)) hArest
        (hB a (Finset.mem_insert_self a s)) hBrest
        (hker a (Finset.mem_insert_self a s)) hker_rest
        (θ := r) hs_pos.le (by linarith)
      rw [show 1 - r = w a by linarith] at hjc
      have hih := ih w' hw' hsum' (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (fun i hi => hB i (Finset.mem_insert_of_mem hi)) (fun i hi => hker i (Finset.mem_insert_of_mem hi))
      calc umegakiRelEnt (w a • As a + r • ∑ i ∈ s, w' i • As i)
              (w a • Bs a + r • ∑ i ∈ s, w' i • Bs i)
          ≤ w a * umegakiRelEnt (As a) (Bs a) +
            r * umegakiRelEnt (∑ i ∈ s, w' i • As i) (∑ i ∈ s, w' i • Bs i) := hjc
        _ ≤ w a * umegakiRelEnt (As a) (Bs a) +
            r * ∑ i ∈ s, w' i * umegakiRelEnt (As i) (Bs i) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hs_pos.le)
        _ = w a * umegakiRelEnt (As a) (Bs a) + ∑ i ∈ s, w i * umegakiRelEnt (As i) (Bs i) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [w']; rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']

/-- **Supplementary Lemma 2 (Eq. 48, unconditional Quantum Pinsker Inequality, `c003`)**:
For arbitrary quantum states `ρ, σ : MState d` with `σ.M.ker ≤ ρ.M.ker`,
`‖ρ - σ‖₁² ≤ (2 ln 2) · D_2^{vN}(ρ ‖ σ)` (equivalently `‖ρ - σ‖₁² ≤ 2 · D(ρ ‖ σ)` in nats).
Proved directly via diagonal dephasing as a convex average of phase unitaries + Lieb joint convexity
+ classical Pinsker (`FiniteDistDivergence.two_mul_tvDist_sq_le_klDiv`). -/
theorem suppLemma2_quantum_pinsker {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) (hker : σ.M.ker ≤ ρ.M.ker) :
    (ρ.m - σ.m).traceNorm ^ 2 ≤ (2 * Real.log 2) * qRelEntLog2 ρ σ := by
  have : Nonempty d := ρ.nonempty
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices hnat : (ρ.m - σ.m).traceNorm ^ 2 ≤ 2 * umegakiRelEnt ρ.M σ.M by
    unfold qRelEntLog2
    have hmul : (2 * Real.log 2) * (umegakiRelEnt ρ.M σ.M / Real.log 2) = 2 * umegakiRelEnt ρ.M σ.M := by
      field_simp [hlog2.ne']
    linarith
  -- Diagonalize Hermitian Δ = ρ - σ = U D Uᴴ, rotate both states by Uᴴ, then dephase via N phase unitaries!
  let hΔ : (ρ.m - σ.m).IsHermitian := ρ.Hermitian.sub σ.Hermitian
  let U : Matrix.unitaryGroup d ℂ := hΔ.eigenvectorUnitary
  let N := Fintype.card d
  have hN : 0 < N := Fintype.card_pos
  let e : d ≃ Fin N := Fintype.equivFin d
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ω = Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) by rw [← harg]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_mul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hω_norm]; norm_num
  have hω_pow_N : ω ^ N = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have hmul : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [Nat.cast_ne_zero.mpr hN.ne']
    rw [hmul, Complex.exp_two_pi_mul_I]
  let V : Fin N → Matrix.unitaryGroup d ℂ := fun s =>
    ⟨Matrix.diagonal (fun i => ω ^ (s.val * (e i).val)), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      split_ifs
      · rw [star_pow, ← mul_pow, hω_mul, one_pow]
      · rfl⟩
  have hdeph (X : HermitianMat d ℂ) :
      (∑ s : Fin N, ((N : ℝ)⁻¹) • (X.conj (V s).val)) =
        HermitianMat.diagonal ℂ (fun i => (X.mat i i).re) := by
    apply Subtype.ext
    change (∑ s : Fin N, ((N : ℝ)⁻¹) • (X.conj (V s).val)).mat =
      (HermitianMat.diagonal ℂ (fun i => (X.mat i i).re)).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.diagonal_mat]
    ext i j
    simp only [Matrix.sum_apply, HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
      Matrix.smul_apply, Matrix.diagonal_apply, V,
      Matrix.diagonal_conjTranspose, Matrix.mul_apply, Pi.star_apply, mul_ite, ite_mul, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      RCLike.real_smul_eq_coe_mul]
    have hphase (s : Fin N) :
        ω ^ (s.val * (e i).val) * X.mat i j * star (ω ^ (s.val * (e j).val)) =
          X.mat i j * (ω ^ (e i).val * star (ω ^ (e j).val)) ^ s.val := by
      rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul, mul_comm s.val (e i).val, mul_comm s.val (e j).val]
      ring
    have hsum_eq :
        ∑ s : Fin N, (↑(N : ℝ)⁻¹ : ℂ) * (ω ^ (s.val * (e i).val) * X.mat i j * star (ω ^ (s.val * (e j).val))) =
        (↑(N : ℝ)⁻¹ : ℂ) * X.mat i j * ∑ s : Fin N, (ω ^ (e i).val * star (ω ^ (e j).val)) ^ s.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hphase s]; ring
    change (∑ s : Fin N, (↑(N : ℝ)⁻¹ : ℂ) * (ω ^ (s.val * (e i).val) * X.mat i j * star (ω ^ (s.val * (e j).val)))) =
      if i = j then ((X.mat i i).re : ℂ) else 0
    rw [hsum_eq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have h1 : ω ^ (e i).val * star (ω ^ (e i).val) = 1 := by
        rw [star_pow, ← mul_pow, hω_mul, one_pow]
      rw [h1]
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hreal : ((X.mat i i).re : ℂ) = X.mat i i :=
        Complex.conj_eq_iff_re.mp (by
          have := congrFun (congrFun X.H.eq i) i; simpa [Matrix.conjTranspose_apply] using this)
      rw [hreal]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp [hNne]
    · simp only [hij, ↓reduceIte]
      set z : ℂ := ω ^ (e i).val * star (ω ^ (e j).val)
      have hz_ne : z ≠ 1 := by
        intro h1
        have harg : z = Complex.exp (((((e i).val : ℤ) - ((e j).val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))) := by
          dsimp [z, ω]
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = _
          rw [← Complex.exp_conj, ← Complex.exp_add]
          congr 1
          simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [harg, Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : ((((e i).val : ℤ) - ((e j).val : ℤ)) : ℂ) = (k : ℂ) * (N : ℂ) := by
          have : ((((e i).val : ℤ) - ((e j).val : ℤ)) : ℂ) / (N : ℂ) = (k : ℂ) := by
            apply mul_right_cancel₀ hpi
            calc ((((e i).val : ℤ) - ((e j).val : ℤ)) : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I)
                = ((((e i).val : ℤ) - ((e j).val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
              _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          field_simp [hNne] at this; linear_combination this
        have hint : ((e i).val : ℤ) - ((e j).val : ℤ) = k * (N : ℤ) := by exact_mod_cast hdiv
        have hi_lt : (e i).val < N := (e i).isLt
        have hj_lt : (e j).val < N := (e j).isLt
        have hlt1 : -((N : ℤ)) < ((e i).val : ℤ) - ((e j).val : ℤ) := by omega
        have hlt2 : ((e i).val : ℤ) - ((e j).val : ℤ) < (N : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, zero_mul] at hint
        have heq : (e i).val = (e j).val := by omega
        exact hij (e.injective (Fin.ext heq))
      have hzN : z ^ N = 1 := by
        dsimp [z]
        rw [mul_pow, ← pow_mul, mul_comm (e i).val N, pow_mul, hω_pow_N, one_pow, one_mul]
        change (starRingEnd ℂ) (ω ^ (e j).val) ^ N = 1
        rw [← map_pow, ← pow_mul, mul_comm (e j).val N, pow_mul, hω_pow_N, one_pow, map_one]
      have hgeom : ∑ s : Fin N, z ^ s.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k), geom_sum_eq hz_ne, hzN, sub_self, zero_div]
      rw [hgeom, mul_zero]
  -- Apply `umegakiRelEnt_jointlyConvex_finset` to `(ρ.M.conj Uᴴ, σ.M.conj Uᴴ)` under `V s`.
  let ρU := ρ.M.conj U.valᴴ
  let σU := σ.M.conj U.valᴴ
  have hkerU : σU.ker ≤ ρU.ker := by
    intro v hv
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
    have h1 : σ.m.mulVec (U.val.mulVec v.ofLp) = 0 := by
      have hU2 : U.val * U.valᴴ = 1 := U.2.2
      have h := congrArg (U.val.mulVec ·) hv
      simp only [σU, HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.mulVec_zero] at h
      simpa [Matrix.mulVec_mulVec] using h
    have h2 : (WithLp.toLp 2 (U.val.mulVec v.ofLp)) ∈ ρ.M.ker :=
      hker (by rw [HermitianMat.mem_ker_iff_mulVec_zero]; exact h1)
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at h2
    simp only [ρU, HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  have hkerV (s : Fin N) : (σU.conj (V s).val).ker ≤ (ρU.conj (V s).val).ker := by
    intro v hv
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
    have h1 : σU.mat.mulVec ((V s).valᴴ.mulVec v.ofLp) = 0 := by
      have h := congrArg ((V s).valᴴ.mulVec ·) hv
      simp only [HermitianMat.conj_apply_mat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        show (V s).valᴴ * (V s).val = 1 from (V s).2.1, Matrix.one_mul, Matrix.mulVec_zero] at h
      simpa [Matrix.mulVec_mulVec] using h
    have h2 : (WithLp.toLp 2 ((V s).valᴴ.mulVec v.ofLp)) ∈ ρU.ker :=
      hkerU (by rw [HermitianMat.mem_ker_iff_mulVec_zero]; exact h1)
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at h2
    simp only [HermitianMat.conj_apply_mat]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  have hconv := umegakiRelEnt_jointlyConvex_finset Finset.univ
    (fun _ : Fin N => (N : ℝ)⁻¹)
    (fun s => ρU.conj (V s).val) (fun s => σU.conj (V s).val)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg N))
    (by simp [N])
    (fun s _ => HermitianMat.conj_nonneg _ (HermitianMat.conj_nonneg _ ρ.nonneg))
    (fun s _ => HermitianMat.conj_nonneg _ (HermitianMat.conj_nonneg _ σ.nonneg))
    (fun s _ => hkerV s)
  rw [hdeph ρU, hdeph σU] at hconv
  have hconst : ∑ s : Fin N, (N : ℝ)⁻¹ * umegakiRelEnt (ρU.conj (V s).val) (σU.conj (V s).val) =
      umegakiRelEnt ρ.M σ.M := by
    have h1 : ∀ s : Fin N, umegakiRelEnt (ρU.conj (V s).val) (σU.conj (V s).val) =
        umegakiRelEnt ρ.M σ.M := fun s => by
      rw [umegakiRelEnt_conj_unitary _ _ (V s)]
      exact umegakiRelEnt_conj_unitary ρ.M σ.M (star U)
    simp_rw [h1, ← Finset.sum_mul]
    simp [N]
  rw [hconst] at hconv
  -- Build classical distributions `p, q` from diagonals of `ρU, σU` and apply classical Pinsker!
  have hdiag_nn (τ : MState d) (i : d) : 0 ≤ ((τ.M.conj U.valᴴ).mat i i).re := by
    have hpsd : (τ.M.conj U.valᴴ).mat.PosSemidef :=
      HermitianMat.zero_le_iff.mp (HermitianMat.conj_nonneg _ τ.nonneg)
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single i 1)
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (τ.M.conj U.valᴴ).mat.mulVec (Pi.single i 1) =
        (τ.M.conj U.valᴴ).mat i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at h0
    exact (Complex.nonneg_iff.mp h0).1
  have hdiag_sum (τ : MState d) : ∑ i : d, ((τ.M.conj U.valᴴ).mat i i).re = 1 := by
    have htr : (τ.M.conj U.valᴴ).trace = 1 := by
      have := HermitianMat.trace_conj_unitary τ.M (star U)
      simpa [Matrix.star_eq_conjTranspose, τ.tr] using this
    rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex, Matrix.trace, Complex.re_sum] at htr
    simpa only [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose, Matrix.diag_apply] using htr
  let p : FinDist d := ⟨fun i => (ρU.mat i i).re, hdiag_nn ρ, hdiag_sum ρ⟩
  let q : FinDist d := ⟨fun i => (σU.mat i i).re, hdiag_nn σ, hdiag_sum σ⟩
  have hsupp : ∀ i : d, 0 < p.prob i → 0 < q.prob i := by
    intro i hpi
    by_contra hqi
    have hq0 : q.prob i = 0 := le_antisymm (not_lt.mp hqi) (q.nonneg i)
    have hquad0 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (σU.mat.mulVec (Pi.single i 1)) = 0 := by
      have hreal : ((σU.mat i i).re : ℂ) = σU.mat i i :=
        Complex.conj_eq_iff_re.mp (by
          have := congrFun (congrFun σU.H.eq i) i; simpa [Matrix.conjTranspose_apply] using this)
      have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (σU.mat.mulVec (Pi.single i 1)) = σU.mat i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval, ← hreal]; change ((q.prob i : ℝ) : ℂ) = 0; simp [hq0]
    let v : EuclideanSpace ℂ d := WithLp.toLp 2 (Pi.single i 1)
    have hvσ : v ∈ σU.ker :=
      mem_ker_of_dotProduct_eq_zero (HermitianMat.conj_nonneg _ σ.nonneg) v hquad0
    have hvρ := hkerU hvσ
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hvρ
    have hp0 : p.prob i = 0 := by
      have hval : (ρU.mat i i) = star v.ofLp ⬝ᵥ (ρU.mat.mulVec v.ofLp) := by
        simp [v, dotProduct, Matrix.mulVec, Pi.single_apply]
      change (ρU.mat i i).re = 0
      rw [hval, hvρ, dotProduct_zero, Complex.zero_re]
    linarith
  have hkl : klDiv p q = umegakiRelEnt (HermitianMat.diagonal ℂ p.prob) (HermitianMat.diagonal ℂ q.prob) := by
    unfold umegakiRelEnt klDiv
    rw [HermitianMat.log, HermitianMat.log, HermitianMat.cfc_diagonal, HermitianMat.cfc_diagonal,
      inner_sub_right]
    have hinner_d (f : d → ℝ) :
        ⟪HermitianMat.diagonal ℂ p.prob, HermitianMat.diagonal ℂ f⟫_ℝ = ∑ i : d, p.prob i * f i := by
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
      simp [HermitianMat.diagonal_mat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Complex.re_sum]
    rw [hinner_d, hinner_d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    by_cases hpi : p.prob i = 0
    · simp [hpi]
    · simp only [hpi, ↓reduceIte]
      have hppos : 0 < p.prob i := lt_of_le_of_ne (p.nonneg i) (Ne.symm hpi)
      have hqpos : 0 < q.prob i := hsupp i hppos
      rw [Real.log_div hppos.ne' hqpos.ne']; ring
  have htv : 2 * tvDist p q = (ρ.m - σ.m).traceNorm := by
    rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hΔ]
    unfold tvDist
    ring_nf
    refine Finset.sum_congr rfl fun i _ => ?_
    have heig : (U.valᴴ * (ρ.m - σ.m) * U.val) i i = (hΔ.eigenvalues i : ℂ) := by
      have hmat : U.valᴴ * (ρ.m - σ.m) * U.val = Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) := by
        conv_lhs => rw [hΔ.spectral_theorem]
        simp only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.valᴴ U.val, show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul,
          Matrix.mul_one]
      rw [hmat, Matrix.diagonal_apply_eq]; rfl
    have hdiff : p.prob i - q.prob i = hΔ.eigenvalues i := by
      have hsub : U.valᴴ * (ρ.m - σ.m) * U.val = ρU.mat - σU.mat := by
        simp [ρU, σU, HermitianMat.conj_apply_mat, Matrix.mul_sub, Matrix.sub_mul]
      have := congrArg Complex.re (hsub ▸ heig)
      simpa [p, q] using this
    exact congrArg abs hdiff
  have hpinsk := two_mul_tvDist_sq_le_klDiv p q hsupp
  rw [hkl] at hpinsk
  have hconv' : umegakiRelEnt (HermitianMat.diagonal ℂ p.prob) (HermitianMat.diagonal ℂ q.prob) ≤
      umegakiRelEnt ρ.M σ.M := hconv
  calc (ρ.m - σ.m).traceNorm ^ 2
      = (2 * tvDist p q) ^ 2 := by rw [htv]
    _ = 2 * (2 * tvDist p q ^ 2) := by ring
    _ ≤ 2 * umegakiRelEnt (HermitianMat.diagonal ℂ p.prob) (HermitianMat.diagonal ℂ q.prob) := by linarith
    _ ≤ 2 * umegakiRelEnt ρ.M σ.M := by linarith

/-- **Partial-trace monotonicity of Umegaki relative entropy on positive definite matrices**:
`D(A.traceRight ‖ B.traceRight) ≤ D(A ‖ B)`, proved via clock-shift unitary twirling + Lieb joint convexity. -/
theorem umegakiRelEnt_traceRight_le_pd {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Nonempty d₁]
    [Fintype d₂] [DecidableEq d₂] [Nonempty d₂]
    (A B : HermitianMat (d₁ × d₂) ℂ) (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
    umegakiRelEnt A.traceRight B.traceRight ≤ umegakiRelEnt A B := by
  let N := Fintype.card d₂
  have hN : 0 < N := Fintype.card_pos
  let e : d₂ ≃ Fin N := Fintype.equivFin d₂
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ω = Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) by rw [← harg]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_mul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hω_norm]; norm_num
  have hω_pow_N : ω ^ N = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have hmul : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [Nat.cast_ne_zero.mpr hN.ne']
    rw [hmul, Complex.exp_two_pi_mul_I]
  -- Generalized Weyl-Heisenberg (clock-shift) unitaries `U(a, b) = X^a Z^b` on `d₂`, tensored with `1` on `d₁`.
  let W : Fin N × Fin N → Matrix.unitaryGroup (d₁ × d₂) ℂ := fun ab =>
    ⟨Matrix.of fun p q =>
        if p.1 = q.1 ∧ e p.2 = e q.2 + ab.1 then ω ^ (ab.2.val * (e q.2).val) else 0, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      let r₀ : d₁ × d₂ := (p.1, e.symm (e p.2 - ab.1))
      rw [Finset.sum_eq_single r₀]
      · have hr : p.1 = r₀.1 ∧ e p.2 = e r₀.2 + ab.1 := by simp [r₀]
        simp only [hr, and_self, ↓reduceIte]
        by_cases hpq : p = q
        · subst hpq
          simp only [hr, and_self, ↓reduceIte]
          rw [star_pow, ← mul_pow, hω_mul, one_pow]
        · have hnot : ¬(q.1 = r₀.1 ∧ e q.2 = e r₀.2 + ab.1) := by
            rintro ⟨h1, h2⟩
            apply hpq
            ext
            · exact h1.symm
            · exact e.injective (by rw [hr.2, h2])
          simp [hnot, hpq]
      · intro r _ hne
        have hnot : ¬(p.1 = r.1 ∧ e p.2 = e r.2 + ab.1) := by
          rintro ⟨h1, h2⟩
          apply hne
          ext
          · exact h1.symm
          · dsimp [r₀]; apply e.injective; rw [Equiv.apply_symm_apply, h2, add_sub_cancel_right]
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ r₀) h⟩
  -- Average over `Fin N × Fin N` equals `X.traceRight ⊗ (1 / N) • 1`.
  have htwirl (X : HermitianMat (d₁ × d₂) ℂ) :
      (∑ ab : Fin N × Fin N, ((N * N : ℝ)⁻¹) • (X.conj (W ab).val)) =
        X.traceRight.kronecker (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)) := by
    apply Subtype.ext
    change (∑ ab : Fin N × Fin N, ((N * N : ℝ)⁻¹) • (X.conj (W ab).val)).mat =
      (X.traceRight.kronecker (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ))).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat]
    ext p q
    simp only [Matrix.sum_apply, HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
      Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    have hconj_entry (ab : Fin N × Fin N) :
        ((W ab).val * X.mat * (W ab).valᴴ) p q =
          X.mat (p.1, e.symm (e p.2 - ab.1)) (q.1, e.symm (e q.2 - ab.1)) *
            (ω ^ (ab.2.val * (e p.2 - ab.1).val) * star (ω ^ (ab.2.val * (e q.2 - ab.1).val))) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
      let r₀ : d₁ × d₂ := (p.1, e.symm (e p.2 - ab.1))
      let s₀ : d₁ × d₂ := (q.1, e.symm (e q.2 - ab.1))
      rw [Finset.sum_eq_single s₀]
      · rw [Finset.sum_eq_single r₀]
        · have hr : p.1 = r₀.1 ∧ e p.2 = e r₀.2 + ab.1 := by simp [r₀]
          have hs : q.1 = s₀.1 ∧ e q.2 = e s₀.2 + ab.1 := by simp [s₀]
          rw [ite_eq_left_iff.mpr (fun h => absurd hr h), ite_eq_left_iff.mpr (fun h => absurd hs h)]
          change ω ^ (ab.2.val * (e (e.symm (e p.2 - ab.1))).val) *
              X.mat (p.1, e.symm (e p.2 - ab.1)) (q.1, e.symm (e q.2 - ab.1)) *
              star (ω ^ (ab.2.val * (e (e.symm (e q.2 - ab.1))).val)) = _
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          ring
        · intro r _ hne
          have hnot : ¬(p.1 = r.1 ∧ e p.2 = e r.2 + ab.1) := by
            rintro ⟨h1, h2⟩; apply hne; ext; exact h1.symm
            dsimp [r₀]; apply e.injective; rw [Equiv.apply_symm_apply, h2, add_sub_cancel_right]
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · intro s _ hne
        have hnot : ¬(q.1 = s.1 ∧ e q.2 = e s.2 + ab.1) := by
          rintro ⟨h1, h2⟩; apply hne; ext; exact h1.symm
          dsimp [s₀]; apply e.injective; rw [Equiv.apply_symm_apply, h2, add_sub_cancel_right]
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    simp_rw [hconj_entry, Fintype.sum_prod_type]
    have hb_sum (a : Fin N) :
        ∑ b : Fin N, ω ^ (b.val * (e p.2 - a).val) * star (ω ^ (b.val * (e q.2 - a).val)) =
          if p.2 = q.2 then (N : ℂ) else 0 := by
      have hfac (b : Fin N) :
          ω ^ (b.val * (e p.2 - a).val) * star (ω ^ (b.val * (e q.2 - a).val)) =
            (ω ^ (e p.2 - a).val * star (ω ^ (e q.2 - a).val)) ^ b.val := by
        rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul, mul_comm b.val _, mul_comm b.val _]
      simp_rw [hfac]
      by_cases hpq2 : p.2 = q.2
      · rw [hpq2]; simp only [↓reduceIte]
        have h1 : ω ^ (e q.2 - a).val * star (ω ^ (e q.2 - a).val) = 1 := by
          rw [star_pow, ← mul_pow, hω_mul, one_pow]
        rw [h1]; simp
      · simp only [hpq2, ↓reduceIte]
        set z := ω ^ (e p.2 - a).val * star (ω ^ (e q.2 - a).val)
        have hz_ne : z ≠ 1 := by
          intro h1
          have harg : z = Complex.exp (((((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ)) : ℂ) *
              (2 * Real.pi * Complex.I / (N : ℂ))) := by
            dsimp [z, ω]
            rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
            change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = _
            rw [← Complex.exp_conj, ← Complex.exp_add]
            congr 1
            simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
            push_cast; ring
          rw [harg, Complex.exp_eq_one_iff] at h1
          obtain ⟨k, hk⟩ := h1
          have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hdiv : ((((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ)) : ℂ) = (k : ℂ) * (N : ℂ) := by
            have : ((((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ)) : ℂ) / (N : ℂ) = (k : ℂ) := by
              apply mul_right_cancel₀ hpi
              calc ((((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ)) : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I)
                  = ((((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
                _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            field_simp [hNne] at this; linear_combination this
          have hint : ((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ) = k * (N : ℤ) := by exact_mod_cast hdiv
          have hp_lt : (e p.2 - a).val < N := (e p.2 - a).isLt
          have hq_lt : (e q.2 - a).val < N := (e q.2 - a).isLt
          have hlt1 : -((N : ℤ)) < ((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ) := by omega
          have hlt2 : ((e p.2 - a).val : ℤ) - ((e q.2 - a).val : ℤ) < (N : ℤ) := by omega
          have hk0 : k = 0 := by nlinarith
          rw [hk0, zero_mul] at hint
          have heq : e p.2 - a = e q.2 - a := Fin.ext (by omega)
          exact hpq2 (e.injective (sub_left_inj.mp heq))
        have hzN : z ^ N = 1 := by
          dsimp [z]
          rw [mul_pow, ← pow_mul, mul_comm _ N, pow_mul, hω_pow_N, one_pow, one_mul]
          change (starRingEnd ℂ) (ω ^ (e q.2 - a).val) ^ N = 1
          rw [← map_pow, ← pow_mul, mul_comm _ N, pow_mul, hω_pow_N, one_pow, map_one]
        rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k), geom_sum_eq hz_ne, hzN, sub_self, zero_div]
    have hfactor_b (a : Fin N) :
        ∑ b : Fin N,
          (((N * N : ℝ)⁻¹ : ℝ) : ℂ) *
            (X.mat (p.1, e.symm (e p.2 - a)) (q.1, e.symm (e q.2 - a)) *
              (ω ^ (b.val * (e p.2 - a).val) * star (ω ^ (b.val * (e q.2 - a).val)))) =
        (((N * N : ℝ)⁻¹ : ℝ) : ℂ) * X.mat (p.1, e.symm (e p.2 - a)) (q.1, e.symm (e q.2 - a)) *
          (if p.2 = q.2 then (N : ℂ) else 0) := by
      rw [← hb_sum a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    change (∑ a : Fin N, ∑ b : Fin N,
      (((N * N : ℝ)⁻¹ : ℝ) : ℂ) *
        (X.mat (p.1, e.symm (e p.2 - a)) (q.1, e.symm (e q.2 - a)) *
          (ω ^ (b.val * (e p.2 - a).val) * star (ω ^ (b.val * (e q.2 - a).val))))) =
      Matrix.kroneckerMap (· * ·) X.traceRight.mat ((((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)).mat) p q
    simp_rw [hfactor_b]
    rw [Matrix.kroneckerMap_apply, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, Matrix.one_apply]
    change (∑ a : Fin N, (((N * N : ℝ)⁻¹ : ℝ) : ℂ) *
        X.mat (p.1, e.symm (e p.2 - a)) (q.1, e.symm (e q.2 - a)) *
        if p.2 = q.2 then (N : ℂ) else 0) =
      (∑ k : d₂, X.mat (p.1, k) (q.1, k)) * ((((N : ℝ)⁻¹ : ℝ) : ℂ) * if p.2 = q.2 then 1 else 0)
    by_cases hpq2 : p.2 = q.2
    · simp only [hpq2, ↓reduceIte, mul_one]
      let eShift : Fin N ≃ d₂ :=
        { toFun := fun a => e.symm (e q.2 - a)
          invFun := fun k => e q.2 - e k
          left_inv := fun a => by simp
          right_inv := fun k => by simp }
      have hsum_a :
          ∑ a : Fin N, X.mat (p.1, e.symm (e q.2 - a)) (q.1, e.symm (e q.2 - a)) =
            ∑ k : d₂, X.mat (p.1, k) (q.1, k) :=
        Fintype.sum_equiv eShift _ _ (fun _ => rfl)
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_a]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hNne]
    · simp only [hpq2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  -- Now apply `umegakiRelEnt_jointlyConvex_finset` + unitary invariance!
  have hconv := umegakiRelEnt_jointlyConvex_finset Finset.univ
    (fun _ : Fin N × Fin N => (N * N : ℝ)⁻¹)
    (fun ab => A.conj (W ab).val) (fun ab => B.conj (W ab).val)
    (fun _ _ => by positivity)
    (by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp [hNne])
    (fun ab _ => HermitianMat.conj_nonneg _ (HermitianMat.zero_le_iff.mpr hA.posSemidef))
    (fun ab _ => HermitianMat.conj_nonneg _ (HermitianMat.zero_le_iff.mpr hB.posSemidef))
    (fun ab _ => by
      intro v hv
      rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
      have h1 : B.mat.mulVec ((W ab).valᴴ.mulVec v.ofLp) = 0 := by
        have h := congrArg ((W ab).valᴴ.mulVec ·) hv
        simp only [HermitianMat.conj_apply_mat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          show (W ab).valᴴ * (W ab).val = 1 from (W ab).2.1, Matrix.one_mul, Matrix.mulVec_zero] at h
        simpa [Matrix.mulVec_mulVec] using h
      have hu0 : (W ab).valᴴ.mulVec v.ofLp = 0 := by
        by_contra hne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hne
        rw [h1, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      simp only [HermitianMat.conj_apply_mat]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu0, Matrix.mulVec_zero,
        Matrix.mulVec_zero])
  rw [htwirl A, htwirl B] at hconv
  have hconst : ∑ ab : Fin N × Fin N, (N * N : ℝ)⁻¹ * umegakiRelEnt (A.conj (W ab).val) (B.conj (W ab).val) =
      umegakiRelEnt A B := by
    have h1 : ∀ ab : Fin N × Fin N, umegakiRelEnt (A.conj (W ab).val) (B.conj (W ab).val) = umegakiRelEnt A B :=
      fun ab => umegakiRelEnt_conj_unitary A B (W ab)
    simp_rw [h1, ← Finset.sum_mul]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hNne]
  rw [hconst] at hconv
  -- Finally show `umegakiRelEnt (A.traceRight ⊗ (1/N) I) (B.traceRight ⊗ (1/N) I) = umegakiRelEnt A.traceRight B.traceRight`!
  have htr_pd (X : HermitianMat (d₁ × d₂) ℂ) (hX : X.mat.PosDef) : X.traceRight.mat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨X.traceRight.H, fun x hx => ?_⟩
    obtain ⟨j₀⟩ := ‹Nonempty d₂›
    have hsum : star x ⬝ᵥ (X.traceRight.mat.mulVec x) =
        ∑ j : d₂, star (fun p : d₁ × d₂ => if p.2 = j then x p.1 else 0) ⬝ᵥ
          (X.mat.mulVec (fun p : d₁ × d₂ => if p.2 = j then x p.1 else 0)) := by
      have hL : star x ⬝ᵥ (X.traceRight.mat.mulVec x) =
          ∑ j : d₂, ∑ i₁ : d₁, ∑ i₂ : d₁, star (x i₁) * (X.mat (i₁, j) (i₂, j) * x i₂) := by
        change ∑ i₁ : d₁, star (x i₁) * ∑ i₂ : d₁, (∑ j : d₂, X.mat (i₁, j) (i₂, j)) * x i₂ = _
        simp only [Finset.mul_sum, Finset.sum_mul]
        calc ∑ i₁ : d₁, ∑ i₂ : d₁, ∑ j : d₂, star (x i₁) * (X.mat (i₁, j) (i₂, j) * x i₂)
            = ∑ i₁ : d₁, ∑ j : d₂, ∑ i₂ : d₁, star (x i₁) * (X.mat (i₁, j) (i₂, j) * x i₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : d₂, ∑ i₁ : d₁, ∑ i₂ : d₁, star (x i₁) * (X.mat (i₁, j) (i₂, j) * x i₂) :=
              Finset.sum_comm
      rw [hL]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum]
    have hne : (fun p : d₁ × d₂ => if p.2 = j₀ then x p.1 else 0) ≠ 0 := by
      intro h0
      apply hx; funext i
      have := congrFun h0 (i, j₀); simpa using this
    exact Finset.sum_pos'
      (fun j _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX.posSemidef).2 _)
      ⟨j₀, Finset.mem_univ j₀, (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hne⟩
  have hlog_kron (X : HermitianMat d₁ ℂ) (hX : X.mat.PosDef) :
      (X.kronecker (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ))).log =
        X.log.kronecker (1 : HermitianMat d₂ ℂ) +
          (Real.log ((N : ℝ)⁻¹)) • ((1 : HermitianMat d₁ ℂ).kronecker (1 : HermitianMat d₂ ℂ)) := by
    have hX_ns : X.NonSingular := ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hX.det_pos.ne')⟩
    have hX1 : X.supportProj = 1 := by simp
    have hI_ns : (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)).NonSingular := by
      refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
      have hpd : (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)).mat.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨(((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)).H, fun x hx => ?_⟩
        have hpos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
        have h3 : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
        have h4 : 0 < (((N : ℝ)⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
          rw [Complex.pos_iff] at h3 ⊢
          exact ⟨by simp [Complex.mul_re, ← h3.2, mul_pos hpos h3.1], by simp [Complex.mul_im, ← h3.2]⟩
        simpa [HermitianMat.mat_smul, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] using h4
      exact IsUnit.mk0 _ hpd.det_pos.ne'
    have hI_sup : (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)).supportProj = 1 := by simp
    have hI_log : (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)).log =
        (Real.log ((N : ℝ)⁻¹)) • (1 : HermitianMat d₂ ℂ) := by
      rw [HermitianMat.log_smul (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')), HermitianMat.log_one,
        add_zero]
    rw [HermitianMat.log_kron_with_proj, hX1, hI_sup, hI_log]
    congr 1
    apply Subtype.ext
    change ((1 : HermitianMat d₁ ℂ).kronecker (Real.log (N : ℝ)⁻¹ • (1 : HermitianMat d₂ ℂ))).mat =
      (Real.log (N : ℝ)⁻¹ • ((1 : HermitianMat d₁ ℂ).kronecker (1 : HermitianMat d₂ ℂ))).mat
    rw [HermitianMat.kronecker_mat, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.kronecker_mat]
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul,
      mul_left_comm]
  have hEq :
      umegakiRelEnt (A.traceRight.kronecker (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)))
        (B.traceRight.kronecker (((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ))) =
      umegakiRelEnt A.traceRight B.traceRight := by
    unfold umegakiRelEnt
    rw [hlog_kron A.traceRight (htr_pd A hA), hlog_kron B.traceRight (htr_pd B hB),
      add_sub_add_right_eq_sub]
    have hsub : A.traceRight.log.kronecker (1 : HermitianMat d₂ ℂ) -
        B.traceRight.log.kronecker (1 : HermitianMat d₂ ℂ) =
        (A.traceRight.log - B.traceRight.log).kronecker (1 : HermitianMat d₂ ℂ) := by
      apply Subtype.ext
      change (A.traceRight.log.kronecker (1 : HermitianMat d₂ ℂ) -
        B.traceRight.log.kronecker (1 : HermitianMat d₂ ℂ)).mat =
        ((A.traceRight.log - B.traceRight.log).kronecker (1 : HermitianMat d₂ ℂ)).mat
      rw [HermitianMat.mat_sub, HermitianMat.kronecker_mat, HermitianMat.kronecker_mat,
        HermitianMat.kronecker_mat, HermitianMat.mat_sub]
      ext p q
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, sub_mul]
    rw [hsub, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
      HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker]
    have htr_N : ((((N : ℝ)⁻¹) • (1 : HermitianMat d₂ ℂ)).mat * (1 : HermitianMat d₂ ℂ).mat).trace = 1 := by
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp only [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_one, Matrix.trace_smul,
        Matrix.trace_one, Complex.real_smul, N]
      push_cast; field_simp [hNne]
    rw [htr_N, mul_one]
  rwa [hEq] at hconv

private theorem mState_traceRight_posDef {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b]
    (X : MState (a × b)) (hX : X.m.PosDef) : X.traceRight.m.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨X.traceRight.Hermitian, fun x hx => ?_⟩
  obtain ⟨j₀⟩ := ‹Nonempty b›
  have hsum : star x ⬝ᵥ (X.traceRight.m.mulVec x) =
      ∑ j : b, star (fun p : a × b => if p.2 = j then x p.1 else 0) ⬝ᵥ
        (X.m.mulVec (fun p : a × b => if p.2 = j then x p.1 else 0)) := by
    have hL : star x ⬝ᵥ (X.traceRight.m.mulVec x) =
        ∑ j : b, ∑ i₁ : a, ∑ i₂ : a, star (x i₁) * (X.m (i₁, j) (i₂, j) * x i₂) := by
      change ∑ i₁ : a, star (x i₁) * ∑ i₂ : a, (∑ j : b, X.m (i₁, j) (i₂, j)) * x i₂ = _
      simp only [Finset.mul_sum, Finset.sum_mul]
      calc ∑ i₁ : a, ∑ i₂ : a, ∑ j : b, star (x i₁) * (X.m (i₁, j) (i₂, j) * x i₂)
          = ∑ i₁ : a, ∑ j : b, ∑ i₂ : a, star (x i₁) * (X.m (i₁, j) (i₂, j) * x i₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : b, ∑ i₁ : a, ∑ i₂ : a, star (x i₁) * (X.m (i₁, j) (i₂, j) * x i₂) :=
            Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum]
  have hne : (fun p : a × b => if p.2 = j₀ then x p.1 else 0) ≠ 0 := by
    intro h0; apply hx; funext i; have := congrFun h0 (i, j₀); simpa using this
  exact Finset.sum_pos'
    (fun j _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX.posSemidef).2 _)
    ⟨j₀, Finset.mem_univ j₀, (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hne⟩

private theorem mState_relabel_posDef {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : MState a) (hX : X.m.PosDef) (e : b ≃ a) : (X.relabel e).m.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(X.relabel e).Hermitian, fun x hx => ?_⟩
  have hne : (fun i : a => x (e.symm i)) ≠ 0 := by
    intro h0; apply hx; funext j; have := congrFun h0 (e j); simpa using this
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hne
  convert h using 1
  simp only [dotProduct, Matrix.mulVec, MState.m, MState.relabel, HermitianMat.mat_reindex,
    Matrix.reindex_apply, Matrix.submatrix_apply, Pi.star_apply]
  refine Fintype.sum_equiv e
    (fun j => star (x j) * ∑ k, X.m (e j) (e k) * x k)
    (fun i => star (x (e.symm i)) * ∑ k, X.m i k * x (e.symm k)) fun j => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  exact Fintype.sum_equiv e (fun k => X.m (e j) (e k) * x k)
    (fun i => X.m (e j) i * x (e.symm i)) (fun k => by simp)

private theorem mState_traceLeft_posDef {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (X : MState (a × b)) (hX : X.m.PosDef) : X.traceLeft.m.PosDef := by
  have hswap : X.SWAP.m.PosDef := mState_relabel_posDef X hX (Equiv.prodComm b a)
  simpa [MState.traceRight_SWAP] using mState_traceRight_posDef X.SWAP hswap

private theorem mState_prod_posDef {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : MState a) (Y : MState b) (hX : X.m.PosDef) (hY : Y.m.PosDef) : (X ⊗ᴹ Y).m.PosDef := by
  obtain ⟨σ, hσ⟩ := MState.spectrum_prod X Y
  rw [(X ⊗ᴹ Y).Hermitian.posDef_iff_eigenvalues_pos]
  intro p
  have hp := congrArg Subtype.val (hσ (σ.symm p).1 (σ.symm p).2)
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hp
  change (X ⊗ᴹ Y).Hermitian.eigenvalues p =
    X.Hermitian.eigenvalues (σ.symm p).1 * Y.Hermitian.eigenvalues (σ.symm p).2 at hp
  rw [hp]
  exact mul_pos (hX.eigenvalues_pos _) (hY.eigenvalues_pos _)

private theorem umegakiRelEnt_prod_marginals {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : MState (a × b)) (hXR : X.traceRight.m.PosDef) (hXL : X.traceLeft.m.PosDef) :
    umegakiRelEnt X.M (X.traceRight ⊗ᴹ X.traceLeft).M =
      vNEntropy X.traceRight + vNEntropy X.traceLeft - vNEntropy X := by
  unfold umegakiRelEnt vNEntropy
  rw [inner_sub_right]
  have hR_ns : X.M.traceRight.NonSingular :=
    ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hXR.det_pos.ne')⟩
  have hL_ns : X.M.traceLeft.NonSingular :=
    ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hXL.det_pos.ne')⟩
  have hlog : (X.traceRight ⊗ᴹ X.traceLeft).M.log =
      X.traceRight.M.log.kronecker (1 : HermitianMat b ℂ) +
        (1 : HermitianMat a ℂ).kronecker X.traceLeft.M.log := by
    have hR1 : X.M.traceRight.supportProj = 1 := by simp
    have hL1 : X.M.traceLeft.supportProj = 1 := by simp
    change (X.M.traceRight.kronecker X.M.traceLeft).log = _
    rw [HermitianMat.log_kron_with_proj, hR1, hL1]; rfl
  rw [hlog, inner_add_right]
  have h1 : ⟪X.M, X.traceRight.M.log.kronecker (1 : HermitianMat b ℂ)⟫_ℝ =
      ⟪X.traceRight.M, X.traceRight.M.log⟫_ℝ := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    congr 1
    change (X.M.mat * (X.traceRight.M.log.kronecker (1 : HermitianMat b ℂ)).mat).trace =
      (X.M.traceRight.mat * X.traceRight.M.log.mat).trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HermitianMat.kronecker_mat,
      Matrix.kroneckerMap_apply, HermitianMat.mat_one, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (∑ j : b, ∑ l : b, if j = l then X.M.mat (i, l) (k, j) * X.traceRight.M.log.mat k i else 0) =
      (∑ j : b, X.M.mat (i, j) (k, j)) * X.traceRight.M.log.mat k i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h2 : ⟪X.M, (1 : HermitianMat a ℂ).kronecker X.traceLeft.M.log⟫_ℝ =
      ⟪X.traceLeft.M, X.traceLeft.M.log⟫_ℝ := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    congr 1
    change (X.M.mat * ((1 : HermitianMat a ℂ).kronecker X.traceLeft.M.log).mat).trace =
      (X.M.traceLeft.mat * X.traceLeft.M.log.mat).trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HermitianMat.kronecker_mat,
      Matrix.kroneckerMap_apply, HermitianMat.mat_one, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    change (∑ k : a, ∑ i : a, ∑ l : b, X.M.mat (i, j) (k, l) *
        if k = i then X.traceLeft.M.log.mat l j else 0) =
      ∑ l : b, (∑ i : a, X.M.mat (i, j) (i, l)) * X.traceLeft.M.log.mat l j
    rw [Finset.sum_comm]
    have hinner (i : a) :
        (∑ k : a, ∑ l : b, X.M.mat (i, j) (k, l) * if k = i then X.traceLeft.M.log.mat l j else 0) =
        ∑ l : b, X.M.mat (i, j) (i, l) * X.traceLeft.M.log.mat l j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  rw [h1, h2]; ring

private theorem continuous_hermitianMat_traceRight {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Continuous (fun X : HermitianMat (a × b) ℂ => X.traceRight) := by
  let L : HermitianMat (a × b) ℂ →ₗ[ℝ] HermitianMat a ℂ :=
    { toFun := HermitianMat.traceRight
      map_add' := fun X Y => by
        apply Subtype.ext
        change (X + Y).traceRight.mat = (X.traceRight + Y.traceRight).mat
        rw [HermitianMat.mat_add]; ext i j
        change ∑ k : b, (X.mat + Y.mat) (i, k) (j, k) =
          (∑ k : b, X.mat (i, k) (j, k)) + ∑ k : b, Y.mat (i, k) (j, k)
        simp only [Matrix.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r X => by
        apply Subtype.ext
        change (r • X).traceRight.mat = (r • X.traceRight).mat
        rw [HermitianMat.mat_smul]; ext i j
        change ∑ k : b, (r • X.mat) (i, k) (j, k) = r • ∑ k : b, X.mat (i, k) (j, k)
        simp only [Matrix.smul_apply, Complex.real_smul, Finset.mul_sum] }
  exact L.continuous_of_finiteDimensional

private theorem continuous_hermitianMat_traceLeft {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Continuous (fun X : HermitianMat (a × b) ℂ => X.traceLeft) := by
  let L : HermitianMat (a × b) ℂ →ₗ[ℝ] HermitianMat b ℂ :=
    { toFun := HermitianMat.traceLeft
      map_add' := fun X Y => by
        apply Subtype.ext
        change (X + Y).traceLeft.mat = (X.traceLeft + Y.traceLeft).mat
        rw [HermitianMat.mat_add]; ext i j
        change ∑ k : a, (X.mat + Y.mat) (k, i) (k, j) =
          (∑ k : a, X.mat (k, i) (k, j)) + ∑ k : a, Y.mat (k, i) (k, j)
        simp only [Matrix.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r X => by
        apply Subtype.ext
        change (r • X).traceLeft.mat = (r • X.traceLeft).mat
        rw [HermitianMat.mat_smul]; ext i j
        change ∑ k : a, (r • X.mat) (k, i) (k, j) = r • ∑ k : a, X.mat (k, i) (k, j)
        simp only [Matrix.smul_apply, Complex.real_smul, Finset.mul_sum] }
  exact L.continuous_of_finiteDimensional

private theorem continuous_hermitianMat_reindex {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (e : a ≃ b) :
    Continuous (fun X : HermitianMat a ℂ => X.reindex e) := by
  let L : HermitianMat a ℂ →ₗ[ℝ] HermitianMat b ℂ :=
    { toFun := fun X => X.reindex e
      map_add' := fun X Y => by
        apply Subtype.ext
        change ((X + Y).reindex e).mat = (X.reindex e + Y.reindex e).mat
        rw [HermitianMat.mat_add, HermitianMat.mat_reindex,
          HermitianMat.mat_reindex, HermitianMat.mat_reindex, HermitianMat.mat_add]
        ext i j; simp
      map_smul' := fun r X => by
        apply Subtype.ext
        change ((r • X).reindex e).mat = (r • X.reindex e).mat
        rw [HermitianMat.mat_smul, HermitianMat.mat_reindex,
          HermitianMat.mat_reindex, HermitianMat.mat_smul]
        ext i j; simp }
  exact L.continuous_of_finiteDimensional

private theorem tendsto_vNEntropy_of_tendsto_M {a : Type*} [Fintype a] [DecidableEq a]
    (f : ℕ → MState a) (X : MState a)
    (hf : Filter.Tendsto (fun k => (f k).M) Filter.atTop (𝓝 X.M)) :
    Filter.Tendsto (fun k => vNEntropy (f k)) Filter.atTop (𝓝 (vNEntropy X)) := by
  have heq (τ : MState a) : vNEntropy τ = -(τ.M.cfc (fun x : ℝ => x * Real.log x)).trace := by
    rw [vNEntropy_eq_trace_cfc]
    have : (fun x : ℝ => -(x * Real.log x)) = -(fun x : ℝ => x * Real.log x) := rfl
    rw [this, HermitianMat.cfc_neg, HermitianMat.trace_neg]
  simp_rw [heq]
  exact (neg_vNEntropy_continuous.tendsto X.M |>.comp hf).neg

/-- **Strong subadditivity of von Neumann entropy (unconditional for ALL tripartite states `ρ`)**:
`S(ρ_ABC) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)`. -/
theorem vNEntropy_strong_subadditivity {d₁ d₂ d₃ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]
    (ρ : MState (d₁ × d₂ × d₃)) :
    vNEntropy ρ + vNEntropy ρ.traceLeft.traceRight ≤
      vNEntropy ρ.assoc'.traceRight + vNEntropy ρ.traceLeft := by
  have : Nonempty (d₁ × d₂ × d₃) := ρ.nonempty
  have : Nonempty d₁ := ⟨(Classical.arbitrary (d₁ × d₂ × d₃)).1⟩
  have : Nonempty d₂ := ⟨(Classical.arbitrary (d₁ × d₂ × d₃)).2.1⟩
  have : Nonempty d₃ := ⟨(Classical.arbitrary (d₁ × d₂ × d₃)).2.2⟩
  have hassoc'_eq (X : MState (d₁ × d₂ × d₃)) :
      X.assoc'.M = X.M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm := by
    apply Subtype.ext
    change X.assoc'.M.mat = (X.M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm).mat
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
    rfl
  -- First prove for any strictly positive definite state `τ`, then pass `τ_ε = (1 - ε) ρ + ε uniform` as `ε → 0⁺`.
  have hpd_case : ∀ τ : MState (d₁ × d₂ × d₃), τ.m.PosDef →
      vNEntropy τ + vNEntropy τ.traceLeft.traceRight ≤
        vNEntropy τ.assoc'.traceRight + vNEntropy τ.traceLeft := by
    intro τ hτ
    let A : MState ((d₁ × d₂) × d₃) := τ.assoc'
    let B : MState ((d₁ × d₂) × d₃) := (τ.traceRight ⊗ᴹ τ.traceLeft).assoc'
    have hA_pd : A.m.PosDef := by
      have : A = τ.relabel (Equiv.prodAssoc d₁ d₂ d₃) := MState.ext (hassoc'_eq τ)
      rw [this]; exact mState_relabel_posDef τ hτ (Equiv.prodAssoc d₁ d₂ d₃)
    have hB_pd : B.m.PosDef := by
      have : B = (τ.traceRight ⊗ᴹ τ.traceLeft).relabel (Equiv.prodAssoc d₁ d₂ d₃) :=
        MState.ext (hassoc'_eq (τ.traceRight ⊗ᴹ τ.traceLeft))
      rw [this]
      exact mState_relabel_posDef _
        (mState_prod_posDef τ.traceRight τ.traceLeft
          (mState_traceRight_posDef τ hτ) (mState_traceLeft_posDef τ hτ))
        (Equiv.prodAssoc d₁ d₂ d₃)
    have hmono := umegakiRelEnt_traceRight_le_pd A.M B.M hA_pd hB_pd
    -- Identify `B.traceRight = τ.traceRight ⊗ᴹ τ.traceLeft.traceRight`!
    have hB_trR : B.traceRight = τ.traceRight ⊗ᴹ τ.traceLeft.traceRight := by
      apply MState.ext
      apply Subtype.ext
      change B.M.traceRight.mat = (τ.traceRight.M.kronecker τ.traceLeft.M.traceRight).mat
      rw [show B.M = (τ.traceRight ⊗ᴹ τ.traceLeft).M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm from
        hassoc'_eq (τ.traceRight ⊗ᴹ τ.traceLeft), HermitianMat.kronecker_mat]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change ∑ k : d₃, Matrix.kroneckerMap (· * ·) τ.traceRight.M.mat τ.traceLeft.M.mat (i₁, i₂, k) (j₁, j₂, k) =
        Matrix.kroneckerMap (· * ·) τ.traceRight.M.mat τ.traceLeft.M.traceRight.mat (i₁, i₂) (j₁, j₂)
      simp only [Matrix.kroneckerMap_apply]
      rw [← Finset.mul_sum]; rfl
    have hRHS : umegakiRelEnt A.M B.M = vNEntropy τ.traceRight + vNEntropy τ.traceLeft - vNEntropy τ := by
      have hrel : umegakiRelEnt A.M B.M = umegakiRelEnt τ.M (τ.traceRight ⊗ᴹ τ.traceLeft).M := by
        unfold umegakiRelEnt
        rw [show A.M = τ.M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm from hassoc'_eq τ,
          show B.M = (τ.traceRight ⊗ᴹ τ.traceLeft).M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm from
            hassoc'_eq (τ.traceRight ⊗ᴹ τ.traceLeft),
          HermitianMat.reindex_log, HermitianMat.reindex_log, inner_sub_right, inner_sub_right,
          HermitianMat.reindex_inner, HermitianMat.reindex_inner, HermitianMat.reindex_reindex,
          HermitianMat.reindex_reindex, Equiv.symm_symm, Equiv.symm_trans_self,
          HermitianMat.reindex_refl, HermitianMat.reindex_refl]
      rw [hrel]
      exact umegakiRelEnt_prod_marginals τ (mState_traceRight_posDef τ hτ) (mState_traceLeft_posDef τ hτ)
    have hLHS : umegakiRelEnt A.traceRight.M B.traceRight.M =
        vNEntropy τ.traceRight + vNEntropy τ.traceLeft.traceRight - vNEntropy τ.assoc'.traceRight := by
      have hAR : A.traceRight.traceRight = τ.traceRight := by
        apply MState.ext; apply Subtype.ext
        change A.M.traceRight.traceRight.mat = τ.M.traceRight.mat
        rw [show A.M = τ.M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm from hassoc'_eq τ]
        ext i₁ j₁
        change ∑ i₂ : d₂, ∑ i₃ : d₃, τ.M.mat (i₁, i₂, i₃) (j₁, i₂, i₃) =
          ∑ p : d₂ × d₃, τ.M.mat (i₁, p) (j₁, p)
        exact (Fintype.sum_prod_type (fun p : d₂ × d₃ => τ.M.mat (i₁, p) (j₁, p))).symm
      have hAL : A.traceRight.traceLeft = τ.traceLeft.traceRight := by
        apply MState.ext; apply Subtype.ext
        change A.M.traceRight.traceLeft.mat = τ.M.traceLeft.traceRight.mat
        rw [show A.M = τ.M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm from hassoc'_eq τ]
        ext i₂ j₂
        change ∑ i₁ : d₁, ∑ i₃ : d₃, τ.M.mat (i₁, i₂, i₃) (i₁, j₂, i₃) =
          ∑ i₃ : d₃, ∑ i₁ : d₁, τ.M.mat (i₁, i₂, i₃) (i₁, j₂, i₃)
        exact Finset.sum_comm
      rw [hB_trR, ← hAR, ← hAL]
      have hA_tr_pd := mState_traceRight_posDef A hA_pd
      have h := umegakiRelEnt_prod_marginals A.traceRight
        (mState_traceRight_posDef A.traceRight hA_tr_pd)
        (mState_traceLeft_posDef A.traceRight hA_tr_pd)
      simpa [A, hAR, hAL] using h
    change umegakiRelEnt A.traceRight.M B.traceRight.M ≤ umegakiRelEnt A.M B.M at hmono
    rw [hLHS, hRHS] at hmono
    linarith
  -- Approximate arbitrary `ρ` by `ρ_n = (1 - 1/(n+2)) ρ + (1/(n+2)) uniform` (strictly PosDef)!
  have ht_le_one (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [div_le_one (by linarith)]; linarith
  let seq : ℕ → MState (d₁ × d₂ × d₃) := fun k =>
    let t : ℝ := 1 / ((k : ℝ) + 2)
    ⟨(1 - t) • ρ.M + t • (MState.uniform (d := d₁ × d₂ × d₃)).M,
      add_nonneg (smul_nonneg (sub_nonneg.mpr (ht_le_one k)) ρ.nonneg)
        (smul_nonneg (by dsimp [t]; positivity) MState.uniform.nonneg),
      by rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, ρ.tr, MState.uniform.tr]; ring⟩
  have hseq_pd (k : ℕ) : (seq k).m.PosDef := by
    let t : ℝ := 1 / ((k : ℝ) + 2)
    have ht : 0 < t := by dsimp [t]; positivity
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr (ht_le_one k)
    have hunif_pd : (MState.uniform (d := d₁ × d₂ × d₃)).m.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨MState.uniform.Hermitian, fun x hx => ?_⟩
      have hcard : 0 < (Fintype.card (d₁ × d₂ × d₃) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hm : (MState.uniform (d := d₁ × d₂ × d₃)).m =
          (((Fintype.card (d₁ × d₂ × d₃) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
        ext i j
        simp only [MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
          Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, ProbDistribution.uniform,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs <;> simp [Finset.card_univ]
      rw [hm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have h3 : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
      rw [Complex.pos_iff] at h3 ⊢
      refine ⟨?_, by simp [Complex.mul_im, ← h3.2]⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← h3.2, zero_mul, sub_zero]
      exact mul_pos (inv_pos.mpr hcard) h3.1
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(seq k).Hermitian, fun x hx => ?_⟩
    have h1 : 0 ≤ star x ⬝ᵥ (ρ.m.mulVec x) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 x
    have h2 : 0 < star x ⬝ᵥ ((MState.uniform (d := d₁ × d₂ × d₃)).m.mulVec x) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hunif_pd).2 hx
    have h1' : 0 ≤ ((1 - t : ℝ) : ℂ) * (star x ⬝ᵥ (ρ.m.mulVec x)) := by
      rw [Complex.nonneg_iff] at h1 ⊢
      exact ⟨by simp [Complex.mul_re, ← h1.2, mul_nonneg h1t h1.1], by simp [Complex.mul_im, ← h1.2]⟩
    have h2' : 0 < ((t : ℝ) : ℂ) * (star x ⬝ᵥ ((MState.uniform (d := d₁ × d₂ × d₃)).m.mulVec x)) := by
      rw [Complex.pos_iff] at h2 ⊢
      exact ⟨by simp [Complex.mul_re, ← h2.2, mul_pos ht h2.1], by simp [Complex.mul_im, ← h2.2]⟩
    have hval : star x ⬝ᵥ ((seq k).m.mulVec x) =
        ((1 - t : ℝ) : ℂ) * (star x ⬝ᵥ (ρ.m.mulVec x)) +
        ((t : ℝ) : ℂ) * (star x ⬝ᵥ ((MState.uniform (d := d₁ × d₂ × d₃)).m.mulVec x)) := by
      change star x ⬝ᵥ (((1 - t) • ρ.M + t • (MState.uniform (d := d₁ × d₂ × d₃)).M).mat.mulVec x) = _
      rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
      simp only [Complex.real_smul]; rfl
    rw [hval]
    exact add_pos_of_nonneg_of_pos h1' h2'
  have ht_tend : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    exact h.congr fun k => by simp only [Nat.cast_add, Nat.cast_one]; ring
  have hM_tend : Filter.Tendsto (fun k : ℕ => (seq k).M) Filter.atTop (𝓝 ρ.M) := by
    have hcont : Continuous (fun t : ℝ =>
        (1 - t) • ρ.M + t • (MState.uniform (d := d₁ × d₂ × d₃)).M) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp ht_tend
    change Filter.Tendsto (fun k : ℕ => (seq k).M) Filter.atTop
      (𝓝 ((1 - (0 : ℝ)) • ρ.M + (0 : ℝ) • (MState.uniform (d := d₁ × d₂ × d₃)).M)) at ht
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using ht
  have hLHS2_M : Filter.Tendsto (fun k => (seq k).traceLeft.traceRight.M) Filter.atTop
      (𝓝 ρ.traceLeft.traceRight.M) :=
    ((continuous_hermitianMat_traceRight (a := d₂) (b := d₃)).comp
      (continuous_hermitianMat_traceLeft (a := d₁) (b := d₂ × d₃))).continuousAt.tendsto.comp hM_tend
  have hLHS_t := (tendsto_vNEntropy_of_tendsto_M seq ρ hM_tend).add
    (tendsto_vNEntropy_of_tendsto_M (fun k => (seq k).traceLeft.traceRight) ρ.traceLeft.traceRight hLHS2_M)
  have hRHS_assoc_M : Filter.Tendsto (fun k => (seq k).assoc'.traceRight.M) Filter.atTop
      (𝓝 ρ.assoc'.traceRight.M) := by
    have hcont := (continuous_hermitianMat_traceRight (a := d₁ × d₂) (b := d₃)).comp
      (continuous_hermitianMat_reindex (Equiv.prodAssoc d₁ d₂ d₃).symm)
    have ht := hcont.continuousAt.tendsto.comp hM_tend
    dsimp only [Function.comp_apply] at ht
    have hlim : (ρ.M.reindex (Equiv.prodAssoc d₁ d₂ d₃).symm).traceRight = ρ.assoc'.traceRight.M := by
      rw [← hassoc'_eq]; rfl
    rw [hlim] at ht
    exact ht.congr fun k => by dsimp only [Function.comp_apply]; rw [← hassoc'_eq]; rfl
  have hRHS2_M : Filter.Tendsto (fun k => (seq k).traceLeft.M) Filter.atTop (𝓝 ρ.traceLeft.M) :=
    (continuous_hermitianMat_traceLeft (a := d₁) (b := d₂ × d₃)).continuousAt.tendsto.comp hM_tend
  have hRHS_t := (tendsto_vNEntropy_of_tendsto_M (fun k => (seq k).assoc'.traceRight) ρ.assoc'.traceRight hRHS_assoc_M).add
    (tendsto_vNEntropy_of_tendsto_M (fun k => (seq k).traceLeft) ρ.traceLeft hRHS2_M)
  exact le_of_tendsto_of_tendsto' hLHS_t hRHS_t fun k => hpd_case (seq k) (hseq_pd k)

/-- **Supplementary Lemma 2 (`σ = I / 2ⁿ` specialization, `c003`)**:
`‖ρ - I/2ⁿ‖₁² ≤ (2 ln 2) · D_2^{vN}(ρ ‖ I/2ⁿ)` unconditionally for EVERY `n`-qubit state `ρ`. -/
theorem suppLemma2_quantum_pinsker_uniform {n : ℕ} (ρ : MState (Reg n)) :
    (ρ.m - (MState.uniform (d := Reg n)).m).traceNorm ^ 2 ≤
      (2 * Real.log 2) * qRelEntLog2 ρ MState.uniform := by
  refine suppLemma2_quantum_pinsker ρ MState.uniform ?_
  intro v hv
  rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
  have hv0 : v.ofLp = 0 := by
    ext x
    have hx := congrFun hv x
    simp only [MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.mulVec_diagonal, Pi.zero_apply] at hx
    have hne : ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by simp [ProbDistribution.uniform])
    exact (mul_eq_zero.mp hx).resolve_left hne
  rw [hv0, Matrix.mulVec_zero]

/-! ## Section 3: Sandwiched `D₂`, Quantum Shearer SDPI, and unconditional entropy contraction (`c006`–`c008`, `c012`) -/

/-- Base-2 von Neumann relative entropy to the maximally mixed state: `D(ρ ‖ I/2ⁿ) = n - S(ρ)/ln 2`. -/
noncomputable def relEnt₂ {n : ℕ} (ρ : MState (Reg n)) : ℝ :=
  qRelEntLog2 ρ MState.uniform

/-- Base-2 sandwiched 2-Rényi relative entropy to the maximally mixed state:
`D₂(ρ ‖ I/2ⁿ) = log₂(2ⁿ · Tr(ρ²))`. -/
noncomputable def sandwichedD2 {n : ℕ} (ρ : MState (Reg n)) : ℝ :=
  Real.logb 2 ((2 : ℝ) ^ n * (ρ.m * ρ.m).trace.re)

/-- Exact formula `umegakiRelEnt ρ.M MState.uniform.M = n * ln 2 - vNEntropy ρ`. -/
theorem umegakiRelEnt_uniform {n : ℕ} (ρ : MState (Reg n)) :
    umegakiRelEnt ρ.M (MState.uniform (d := Reg n)).M = (n : ℝ) * Real.log 2 - vNEntropy ρ := by
  unfold umegakiRelEnt vNEntropy
  rw [inner_sub_right]
  have hlog : (MState.uniform (d := Reg n)).M.log =
      (-((n : ℝ) * Real.log 2)) • (1 : HermitianMat (Reg n) ℂ) := by
    rw [MState.uniform, MState.coe_ofClassical, HermitianMat.log, HermitianMat.cfc_diagonal]
    apply Subtype.ext
    ext x y
    change (Matrix.diagonal (fun i : Reg n => (Real.log (ProbDistribution.uniform (α := Reg n) i) : ℂ))) x y =
      (((-((n : ℝ) * Real.log 2)) • (1 : HermitianMat (Reg n) ℂ)).mat) x y
    rw [HermitianMat.mat_smul, HermitianMat.mat_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      simp [ProbDistribution.uniform, hcard, Real.log_inv, Real.log_pow]
    · rfl
  rw [hlog, inner_smul_right, HermitianMat.inner_one, ρ.tr]
  ring

/-- Nonnegativity of `relEnt₂ ρ`. -/
theorem relEnt₂_nonneg {n : ℕ} (ρ : MState (Reg n)) : 0 ≤ relEnt₂ ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := suppLemma2_quantum_pinsker_uniform ρ
  have hsq : 0 ≤ (ρ.m - (MState.uniform (d := Reg n)).m).traceNorm ^ 2 := sq_nonneg _
  unfold relEnt₂
  nlinarith

/-- Upper bound `relEnt₂ ρ ≤ n` (Supplementary Lemma 5 initial bound). -/
theorem relEnt₂_le_n {n : ℕ} (ρ : MState (Reg n)) : relEnt₂ ρ ≤ (n : ℝ) := by
  unfold relEnt₂ qRelEntLog2
  rw [umegakiRelEnt_uniform]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2]
  linarith [vNEntropy_nonneg ρ]

/-- Unitary invariance of `relEnt₂`. -/
theorem relEnt₂_uConj {n : ℕ} (ρ : MState (Reg n)) (U : Matrix.unitaryGroup (Reg n) ℂ) :
    relEnt₂ (ρ.uConj U) = relEnt₂ ρ := by
  unfold relEnt₂ qRelEntLog2
  rw [umegakiRelEnt_uniform, umegakiRelEnt_uniform, vNEntropy_uConj]

/-- Spectral formula for purity: `(ρ.m * ρ.m).trace.re = ∑_i λ_i²`. -/
private theorem trace_sq_eq_sum_sq_eigenvalues {n : ℕ} (ρ : MState (Reg n)) :
    (ρ.m * ρ.m).trace.re = ∑ i : Reg n, ρ.Hermitian.eigenvalues i ^ 2 := by
  have hspec := ρ.Hermitian.spectral_theorem
  set U := ρ.Hermitian.eigenvectorUnitary
  have hsq : ρ.m * ρ.m =
      U.val * Matrix.diagonal (fun i => ((ρ.Hermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
    conv_lhs => rw [hspec]
    simp only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 2; ext i; simp [sq, Complex.ofReal_mul]
  rw [hsq, Matrix.trace_mul_cycle, show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- Purity lower bound `Tr(ρ²) ≥ 1 / 2ⁿ` and upper bound `Tr(ρ²) ≤ 1`. -/
theorem purity_bounds {n : ℕ} (ρ : MState (Reg n)) :
    (1 / (2 : ℝ) ^ n) ≤ (ρ.m * ρ.m).trace.re ∧ (ρ.m * ρ.m).trace.re ≤ 1 := by
  have heig_sum : ∑ i : Reg n, ρ.Hermitian.eigenvalues i = 1 := by
    have h := ρ.M.sum_eigenvalues_eq_trace
    simpa [HermitianMat.trace_eq_re_trace, ρ.tr'] using h
  rw [trace_sq_eq_sum_sq_eigenvalues ρ]
  constructor
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Reg n))
      (fun _ => (1 : ℝ)) ρ.Hermitian.eigenvalues
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hcard : (Fintype.card (Reg n) : ℝ) = (2 : ℝ) ^ n := by simp [Reg]
    rw [heig_sum, hcard, one_pow] at hcs
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    simpa [mul_comm] using hcs
  · calc ∑ i : Reg n, ρ.Hermitian.eigenvalues i ^ 2
        ≤ ∑ i : Reg n, ρ.Hermitian.eigenvalues i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h0 := ρ.eigenvalue_nonneg i
            have h1 := ρ.eigenvalue_le_one i
            nlinarith
      _ = 1 := heig_sum

/-- **Monotonicity `D(ρ ‖ I/2ⁿ) ≤ D₂(ρ ‖ I/2ⁿ)` (Supplementary Lemma 7 ingredient, `c008`)**. -/
theorem relEnt₂_le_sandwichedD2 {n : ℕ} (ρ : MState (Reg n)) :
    relEnt₂ ρ ≤ sandwichedD2 ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htr2 := trace_sq_eq_sum_sq_eigenvalues ρ
  have hpos : 0 < (ρ.m * ρ.m).trace.re :=
    lt_of_lt_of_le (by positivity) (purity_bounds ρ).1
  unfold relEnt₂ qRelEntLog2 sandwichedD2
  rw [umegakiRelEnt_uniform, Real.logb, div_le_div_iff_of_pos_right hlog2]
  rw [Real.log_mul (by positivity) (ne_of_gt hpos), Real.log_pow, vNEntropy_eq_neg_sum_eig_log]
  have heig_sum : ∑ i : Reg n, ρ.Hermitian.eigenvalues i = 1 := by
    have h := ρ.M.sum_eigenvalues_eq_trace
    simpa [HermitianMat.trace_eq_re_trace, ρ.tr'] using h
  have hineq :
      ∑ i : Reg n, ρ.Hermitian.eigenvalues i * Real.log (ρ.Hermitian.eigenvalues i) -
        Real.log (ρ.m * ρ.m).trace.re ≤ 0 := by
    have hrew :
        ∑ i : Reg n, ρ.Hermitian.eigenvalues i * Real.log (ρ.Hermitian.eigenvalues i) -
          Real.log (ρ.m * ρ.m).trace.re =
        ∑ i : Reg n, ρ.Hermitian.eigenvalues i *
          (if ρ.Hermitian.eigenvalues i = 0 then 0
           else Real.log (ρ.Hermitian.eigenvalues i / (ρ.m * ρ.m).trace.re)) := by
      have h1 : Real.log (ρ.m * ρ.m).trace.re =
          ∑ i : Reg n, ρ.Hermitian.eigenvalues i * Real.log (ρ.m * ρ.m).trace.re := by
        rw [← Finset.sum_mul, heig_sum, one_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ρ.Hermitian.eigenvalues i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        rw [Real.log_div hi (ne_of_gt hpos)]
        ring
    rw [hrew]
    calc ∑ i : Reg n, ρ.Hermitian.eigenvalues i *
          (if ρ.Hermitian.eigenvalues i = 0 then 0
           else Real.log (ρ.Hermitian.eigenvalues i / (ρ.m * ρ.m).trace.re))
        ≤ ∑ i : Reg n, ρ.Hermitian.eigenvalues i *
            (ρ.Hermitian.eigenvalues i / (ρ.m * ρ.m).trace.re - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : ρ.Hermitian.eigenvalues i = 0
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            have hipos : 0 < ρ.Hermitian.eigenvalues i :=
              lt_of_le_of_ne (ρ.eigenvalue_nonneg i) (Ne.symm hi)
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hipos hpos)) (le_of_lt hipos)
      _ = (∑ i : Reg n, ρ.Hermitian.eigenvalues i ^ 2) / (ρ.m * ρ.m).trace.re -
            ∑ i : Reg n, ρ.Hermitian.eigenvalues i := by
          simp_rw [mul_sub, mul_div_assoc', ← sq, mul_one, Finset.sum_sub_distrib, ← Finset.sum_div]
      _ = 0 := by rw [← htr2, div_self (ne_of_gt hpos), heig_sum, sub_self]
  linarith [hineq]

/-- **Upper bound `0 ≤ D₂(ρ ‖ I/2ⁿ) ≤ n` (Supplementary Lemma 7 ingredient, `c008`)**. -/
theorem sandwichedD2_bounds {n : ℕ} (ρ : MState (Reg n)) :
    0 ≤ sandwichedD2 ρ ∧ sandwichedD2 ρ ≤ (n : ℝ) := by
  have hb := purity_bounds ρ
  unfold sandwichedD2
  have h1 : 1 ≤ (2 : ℝ) ^ n * (ρ.m * ρ.m).trace.re := by
    have := mul_le_mul_of_nonneg_left hb.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    rwa [mul_one_div_cancel (by positivity)] at this
  have h2 : (2 : ℝ) ^ n * (ρ.m * ρ.m).trace.re ≤ (2 : ℝ) ^ n := by
    have := mul_le_mul_of_nonneg_left hb.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    rwa [mul_one] at this
  constructor
  · exact Real.logb_nonneg (by norm_num) h1
  · calc Real.logb 2 ((2 : ℝ) ^ n * (ρ.m * ρ.m).trace.re)
        ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h2
      _ = (n : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Unitary invariance of `sandwichedD2`. -/
theorem sandwichedD2_uConj {n : ℕ} (ρ : MState (Reg n)) (U : Matrix.unitaryGroup (Reg n) ℂ) :
    sandwichedD2 (ρ.uConj U) = sandwichedD2 ρ := by
  unfold sandwichedD2
  congr 2
  have h : ((ρ.uConj U).m * (ρ.uConj U).m).trace = (ρ.m * ρ.m).trace := by
    change ((U.val * ρ.m * U.valᴴ) * (U.val * ρ.m * U.valᴴ)).trace = _
    have hU : U.valᴴ * U.val = 1 := U.2.1
    calc ((U.val * ρ.m * U.valᴴ) * (U.val * ρ.m * U.valᴴ)).trace
        = (U.val * ρ.m * (U.valᴴ * U.val) * ρ.m * U.valᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((U.val * (ρ.m * ρ.m)) * U.valᴴ).trace := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U.valᴴ * (U.val * (ρ.m * ρ.m))).trace := Matrix.trace_mul_comm _ _
      _ = ((U.valᴴ * U.val) * (ρ.m * ρ.m)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ.m * ρ.m).trace := by rw [hU, Matrix.one_mul]
  rw [h]

/-- Exact formula `2ⁿ Tr(ρ²) = 4ⁿ ∑_w a_w²`. -/
theorem purity_eq_pauli_sum {n : ℕ} (ρ : MState (Reg n)) :
    (2 : ℝ) ^ n * (ρ.m * ρ.m).trace.re =
      (4 : ℝ) ^ n * ∑ w : Fin n → Fin 4, (pauliCoefficient ρ.m w).re ^ 2 := by
  have hhs := suppLemma3_hsNormSq_eq_pauli_sum ρ.Hermitian
  unfold hsNormSq at hhs
  rw [ρ.Hermitian.eq] at hhs
  rw [hhs]
  have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, h4]

/-- **Supplementary Lemma 6 Pauli-to-depolarizing `D₂` dominance (Eqs. 61–66, `c007`)**:
For ANY entangled `n`-qubit state `ρ` and ANY tensor local Pauli channel `ν` with uniform local
bound `|q_X(j)|, |q_Y(j)|, |q_Z(j)| ≤ q ∈ [0, 1]`,
`D₂(ν(ρ) ‖ I/2ⁿ) ≤ D₂(𝒟_{1-q}^{⊗ n}(ρ) ‖ I/2ⁿ)`. -/
theorem suppLemma6_pauli_le_depolarizing_sandwichedD2 {n : ℕ}
    (ν : LocalPauliNoiseSpec n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX : ∀ j, |ν.qX j| ≤ q) (hY : ∀ j, |ν.qY j| ≤ q) (hZ : ∀ j, |ν.qZ j| ≤ q)
    (ρ : MState (Reg n)) :
    sandwichedD2 (ν.toCPTPMap ρ) ≤
      sandwichedD2 ((LocalPauliNoiseSpec.depolarizing n (1 - q) (by linarith) (by linarith)).toCPTPMap ρ) := by
  set D := LocalPauliNoiseSpec.depolarizing n (1 - q) (by linarith) (by linarith)
  unfold sandwichedD2
  have hpos : 0 < (2 : ℝ) ^ n * ((ν.toCPTPMap ρ).m * (ν.toCPTPMap ρ).m).trace.re :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by
      have := mul_le_mul_of_nonneg_left (purity_bounds (ν.toCPTPMap ρ)).1
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [mul_one_div_cancel (by positivity)] at this
      exact this)
  refine Real.logb_le_logb_of_le (by norm_num) hpos ?_
  rw [purity_eq_pauli_sum, purity_eq_pauli_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  rw [ν.toCPTPMap_apply_m, D.toCPTPMap_apply_m, pauliCoefficient_tensorPauliChannel,
    pauliCoefficient_tensorPauliChannel, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_pow, mul_pow]
  have hDeig : pauliChannelEigenvalue D.qX D.qY D.qZ w = q ^ pauliWeight w := by
    unfold pauliChannelEigenvalue pauliWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => w j ≠ 0)]
    have h1 :
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
          pauliSiteRate D.qX D.qY D.qZ j (w j) =
        q ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
            pauliSiteRate D.qX D.qY D.qZ j (w j)
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0), q := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
              unfold pauliSiteRate; simp only [hne, ↓reduceIte]
              split_ifs
              · simp [D, LocalPauliNoiseSpec.depolarizing_qX]
              · simp [D, LocalPauliNoiseSpec.depolarizing_qY]
              · simp [D, LocalPauliNoiseSpec.depolarizing_qZ]
        _ = q ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by simp
    have h2 :
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬w j ≠ 0),
          pauliSiteRate D.qX D.qY D.qZ j (w j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hz : w j = 0 := by simpa [Finset.mem_filter] using hj
      simp [pauliSiteRate, hz]
    rw [h1, h2, mul_one]
  rw [hDeig]
  have habs := abs_pauliChannelEigenvalue_le_pow_weight ν.qX ν.qY ν.qZ hq0 hX hY hZ w
  have hsq : pauliChannelEigenvalue ν.qX ν.qY ν.qZ w ^ 2 ≤ (q ^ pauliWeight w) ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hq0 _)).mpr habs
    simpa [sq_abs] using this
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Supplementary Lemma 6 inverse-depolarizing `2 → 2` transfer bound (Eq. 62, `c007`)**:
For `0 < q ≤ 1`, every Pauli transfer eigenvalue of `𝒩 ∘ 𝒟_{1-q}^{-1}` has magnitude `≤ 1`. -/
theorem suppLemma6_inverse_depolarizing_transfer_le_one {n : ℕ}
    (qX qY qZ : Fin n → ℝ) {q : ℝ} (hq0 : 0 < q)
    (hX : ∀ j, |qX j| ≤ q) (hY : ∀ j, |qY j| ≤ q) (hZ : ∀ j, |qZ j| ≤ q)
    (w : Fin n → Fin 4) :
    |pauliChannelEigenvalue qX qY qZ w / q ^ pauliWeight w| ≤ 1 := by
  rw [abs_div, abs_of_pos (pow_pos hq0 _), div_le_one (pow_pos hq0 _)]
  exact abs_pauliChannelEigenvalue_le_pow_weight qX qY qZ (le_of_lt hq0) hX hY hZ w

/-- Elementary real-analysis inequality: for `s ∈ [0, 1]` and `c = 1 / (2 ln 2)`,
`log₂(1 + s) ≤ s^c`. -/
theorem logb_two_one_add_le_rpow_c {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.logb 2 (1 + s) ≤ s ^ (1 / (2 * Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9; norm_num at h; linarith
  have hlog2_lt : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9; norm_num at h; linarith
  set p : ℝ := 1 / (2 * Real.log 2)
  have hp_gt : (1 / 2 : ℝ) < p := by
    dsimp [p]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hp_lt : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]; linarith
  have hp0 : 0 < p := by linarith
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp [Real.zero_rpow (ne_of_gt hp0)]
  rcases hs1.eq_or_lt with rfl | hs_lt1
  · simp [show (1 : ℝ) + 1 = 2 by norm_num]
  rw [Real.logb, div_le_iff₀ hlog2]
  set k : ℝ → ℝ := fun x => Real.log 2 * x ^ p - Real.log (1 + x)
  suffices hk : 0 ≤ k s by dsimp [k] at hk; linarith
  have hk_cont : ContinuousOn k (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr hp0.le)
    · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by linarith [hx.1]
  have hk_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt k ((1 + x - 2 * x ^ (1 - p)) / (2 * x ^ (1 - p) * (1 + x))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => Real.log 2 * t ^ p)
        (Real.log 2 * (p * x ^ (p - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx0))).const_mul (Real.log 2)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log (ne_of_gt h1x)
    convert h1.sub h2 using 1
    have hpl : Real.log 2 * p = 1 / 2 := by dsimp [p]; field_simp [ne_of_gt hlog2]
    have hxp : x ^ (p - 1) = (x ^ (1 - p))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hx0)]; congr 1; ring
    have hx1p : 0 < x ^ (1 - p) := Real.rpow_pos_of_pos hx0 _
    rw [← mul_assoc, hpl, hxp]
    field_simp [ne_of_gt hx1p, ne_of_gt h1x]
  by_contra hneg
  push Not at hneg
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨s, hs0, hs1⟩ hk_cont
  have hk0 : k 0 = 0 := by simp [k, Real.zero_rpow (ne_of_gt hp0)]
  have hk1 : k 1 = 0 := by simp [k, show (1 : ℝ) + 1 = 2 by norm_num]
  have hks₀_neg : k s₀ < 0 := lt_of_le_of_lt (hs₀_min ⟨hs0, hs1⟩) hneg
  have hs₀_gt0 : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h => by rw [← h, hk0] at hks₀_neg; linarith
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_mem.2 fun h => by rw [h, hk1] at hks₀_neg; linarith
  have hlocmin : IsLocalMin k s₀ := hs₀_min.isLocalMin (Icc_mem_nhds hs₀_gt0 hs₀_lt1)
  have hderiv0 : (1 + s₀ - 2 * s₀ ^ (1 - p)) / (2 * s₀ ^ (1 - p) * (1 + s₀)) = 0 :=
    hlocmin.hasDerivAt_eq_zero (hk_deriv s₀ ⟨hs₀_gt0, hs₀_lt1⟩)
  have hdenom0 : 0 < 2 * s₀ ^ (1 - p) * (1 + s₀) := by
    have := Real.rpow_pos_of_pos hs₀_gt0 (1 - p); positivity
  have hm0 : 1 + s₀ - 2 * s₀ ^ (1 - p) = 0 :=
    (div_eq_zero_iff.mp hderiv0).resolve_right (ne_of_gt hdenom0)
  have hm_neg : ∀ t ∈ Set.Ioo s₀ 1, 1 + t - 2 * t ^ (1 - p) < 0 := by
    intro t ht
    set m : ℝ → ℝ := fun x => 1 + x - 2 * x ^ (1 - p)
    have hm_s₀ : m s₀ = 0 := hm0
    have hm_one : m 1 = 0 := by simp [m]; ring
    have hm_cont : ContinuousOn m (Set.Icc s₀ 1) :=
      (continuousOn_const.add continuousOn_id).sub
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx =>
          Or.inl (ne_of_gt (lt_of_lt_of_le hs₀_gt0 hx.1))))
    have hm_deriv : ∀ x ∈ Set.Ioo s₀ 1, HasDerivAt m (1 - 2 * (1 - p) * x ^ (-p)) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans hs₀_gt0 hx.1
      have hd1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
      have hd2 : HasDerivAt (fun y : ℝ => 2 * y ^ (1 - p)) (2 * ((1 - p) * x ^ (1 - p - 1))) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul 2
      convert hd1.sub hd2 using 1
      have hexp : 1 - p - 1 = -p := by ring
      rw [hexp]; ring
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope m (fun x => 1 - 2 * (1 - p) * x ^ (-p))
      ht.1 (hm_cont.mono (Set.Icc_subset_Icc le_rfl ht.2.le))
      fun x hx => hm_deriv x ⟨hx.1, lt_trans hx.2 ht.2⟩
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope m (fun x => 1 - 2 * (1 - p) * x ^ (-p))
      ht.2 (hm_cont.mono (Set.Icc_subset_Icc ht.1.le le_rfl))
      fun x hx => hm_deriv x ⟨lt_trans ht.1 hx.1, hx.2⟩
    have hc₁_pos : 0 < c₁ := lt_trans hs₀_gt0 hc₁.1
    have hc₁₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hpow_lt : c₂ ^ (-p) < c₁ ^ (-p) :=
      Real.rpow_lt_rpow_of_neg hc₁_pos hc₁₂ (by linarith)
    have hderiv_lt : 1 - 2 * (1 - p) * c₁ ^ (-p) < 1 - 2 * (1 - p) * c₂ ^ (-p) := by
      have h1mp : 0 < 1 - p := by linarith
      nlinarith
    rw [hslope₁, hslope₂, hm_s₀, hm_one, sub_zero, zero_sub] at hderiv_lt
    have hd1 : 0 < t - s₀ := sub_pos.mpr ht.1
    have hd2 : 0 < 1 - t := sub_pos.mpr ht.2
    rw [div_lt_div_iff₀ hd1 hd2] at hderiv_lt
    have : m t * (1 - s₀) < 0 := by nlinarith
    have h1ms₀ : 0 < 1 - s₀ := by linarith
    nlinarith
  have hk_anti : AntitoneOn k (Set.Icc s₀ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ 1)
      (hk_cont.mono (Set.Icc_subset_Icc hs₀_gt0.le le_rfl)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (hk_deriv t ⟨lt_trans hs₀_gt0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hk_deriv t ⟨lt_trans hs₀_gt0 ht.1, ht.2⟩).deriv]
      have hdt : 0 < 2 * t ^ (1 - p) * (1 + t) := by
        have ht0 : 0 < t := lt_trans hs₀_gt0 ht.1
        have := Real.rpow_pos_of_pos ht0 (1 - p); positivity
      exact div_nonpos_of_nonpos_of_nonneg (le_of_lt (hm_neg t ht)) hdt.le
  have hk1_le : k 1 ≤ k s₀ := hk_anti ⟨le_rfl, hs₀_lt1.le⟩ ⟨hs₀_lt1.le, le_rfl⟩ hs₀_lt1.le
  linarith [hk1, hks₀_neg, hk1_le]

/-- Concavity inequality: for `s, u ∈ [0, 1]`, `log₂(1 + s u) ≤ log₂(1 + s) · log₂(1 + u)`. -/
theorem logb_two_one_add_mul_le {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.logb 2 (1 + s * u) ≤ Real.logb 2 (1 + s) * Real.logb 2 (1 + u) := by
  set α := Real.logb 2 (1 + s)
  have hα0 : 0 ≤ α := Real.logb_nonneg (by norm_num) (by linarith)
  have hα1 : α ≤ 1 := by
    calc α = Real.logb 2 (1 + s) := rfl
      _ ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have h2α : (2 : ℝ) ^ α = 1 + s := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hineq : 1 + s * u ≤ (1 + u) ^ α := by
    rcases hu0.eq_or_lt with rfl | hu_pos
    · simp
    rcases hu1.eq_or_lt with rfl | hu_lt1
    · rw [show (1 : ℝ) + 1 = 2 by norm_num, h2α]; ring_nf; exact le_rfl
    set h : ℝ → ℝ := fun x => (1 + x) ^ α - (1 + s * x)
    have hh0 : h 0 = 0 := by simp [h]
    have hh1 : h 1 = 0 := by dsimp [h]; rw [show (1 : ℝ) + 1 = 2 by norm_num, h2α]; ring
    have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx =>
        Or.inl (by dsimp; linarith [hx.1])).sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    have hh_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (α * (1 + x) ^ (α - 1) - s) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun y : ℝ => (1 + y) ^ α) (α * (1 + x) ^ (α - 1)) x := by
        have h := ((Real.hasDerivAt_rpow_const (p := α) (x := 1 + x) (Or.inl h1x.ne')).comp x
          ((hasDerivAt_id' x).const_add 1))
        simpa [Function.comp_def] using h
      have hd2 : HasDerivAt (fun y : ℝ => 1 + s * y) s x := by
        simpa using ((hasDerivAt_id' x).const_mul s).const_add 1
      exact hd1.sub hd2
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope h (fun x => α * (1 + x) ^ (α - 1) - s)
      hu_pos (hh_cont.mono (Set.Icc_subset_Icc le_rfl hu1))
      fun x hx => hh_deriv x ⟨hx.1, lt_trans hx.2 hu_lt1⟩
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope h (fun x => α * (1 + x) ^ (α - 1) - s)
      hu_lt1 (hh_cont.mono (Set.Icc_subset_Icc hu0 le_rfl))
      fun x hx => hh_deriv x ⟨lt_trans hu_pos hx.1, hx.2⟩
    have hpow_le : (1 + c₂) ^ (α - 1) ≤ (1 + c₁) ^ (α - 1) := by
      rcases hα1.eq_or_lt with h1 | hlt
      · simp [h1]
      · exact le_of_lt (Real.rpow_lt_rpow_of_neg (by linarith [hc₁.1]) (by linarith [hc₁.2, hc₂.1])
          (by linarith))
    have hderiv_le : α * (1 + c₂) ^ (α - 1) - s ≤ α * (1 + c₁) ^ (α - 1) - s := by nlinarith
    rw [hslope₁, hslope₂, hh0, hh1, sub_zero, sub_zero, zero_sub] at hderiv_le
    rw [div_le_div_iff₀ (sub_pos.mpr hu_lt1) hu_pos] at hderiv_le
    have : 0 ≤ h u := by nlinarith
    dsimp [h] at this; linarith
  calc Real.logb 2 (1 + s * u)
      ≤ Real.logb 2 ((1 + u) ^ α) := Real.logb_le_logb_of_le (by norm_num) (by nlinarith) hineq
    _ = α * Real.logb 2 (1 + u) := Real.logb_rpow_eq_mul_logb_of_pos (by linarith)

/-- **Unconditional single-qubit Supplementary Lemma 6 (`c007`)**:
For EVERY 1-qubit state `ρ : MState (Reg 1)` and ANY local Pauli channel `ν` with
`|q_X|, |q_Y|, |q_Z| ≤ q ∈ (0, 1]`,
`D₂(ν(ρ) ‖ I/2) ≤ q^(2c) D₂(ρ ‖ I/2)` (`c = 1 / (2 ln 2)`). -/
theorem suppLemma6_qubit_sandwichedD2_contraction
    (ν : LocalPauliNoiseSpec 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hX : ∀ j, |ν.qX j| ≤ q) (hY : ∀ j, |ν.qY j| ≤ q) (hZ : ∀ j, |ν.qZ j| ≤ q)
    (ρ : MState (Reg 1)) :
    sandwichedD2 (ν.toCPTPMap ρ) ≤ q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 ρ := by
  have htl_eq (τ : MState (Reg 1)) : hsNormSq (tracelessPart τ.m) = (τ.m * τ.m).trace.re - 1 / 2 := by
    have htr : τ.m.trace = 1 := τ.tr'
    unfold hsNormSq tracelessPart
    have hcard : (Fintype.card (Reg 1) : ℂ) = 2 := by simp [Reg]
    rw [hcard, htr]
    have hh : (τ.m - (1 / (2 : ℂ)) • (1 : Matrix (Reg 1) (Reg 1) ℂ)).IsHermitian := by
      refine τ.Hermitian.sub ?_
      change ((1 / (2 : ℂ)) • (1 : Matrix (Reg 1) (Reg 1) ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
    rw [hh.eq]
    have hexp :
        (τ.m - (1 / (2 : ℂ)) • 1) * (τ.m - (1 / (2 : ℂ)) • 1) =
          τ.m * τ.m - τ.m + (1 / (4 : ℂ)) • 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      ext i j; simp; ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, htr, hcard]
    simp; ring
  have hcomm : tracelessPart (ν.toCPTPMap ρ).m =
      tensorPauliChannel ν.qX ν.qY ν.qZ (tracelessPart ρ.m) := by
    apply eq_of_pauliCoefficient_eq
    intro w
    rw [pauliCoefficient_tensorPauliChannel]
    have htp (τ : MState (Reg 1)) :
        pauliCoefficient (tracelessPart τ.m) w = if w = 0 then 0 else pauliCoefficient τ.m w := by
      unfold tracelessPart pauliCoefficient
      have hcard : (Fintype.card (Reg 1) : ℂ) = 2 := by simp [Reg]
      rw [hcard, τ.tr', Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul]
      by_cases hw : w = 0
      · subst hw; rw [pauliWord_zero, Matrix.one_mul, τ.tr', Matrix.trace_one, hcard]; simp
      · have htw : (pauliWord w).trace = 0 := by
          have := trace_pauliWord_mul (0 : Fin 1 → Fin 4) w
          rw [pauliWord_zero, Matrix.one_mul] at this
          rw [this]; simp [Ne.symm hw]
        simp [hw, htw]
    rw [htp (ν.toCPTPMap ρ), htp ρ, ν.toCPTPMap_apply_m, pauliCoefficient_tensorPauliChannel]
    split_ifs <;> simp
  have htl_herm : (tracelessPart ρ.m).IsHermitian := by
    unfold tracelessPart
    have hcard : (Fintype.card (Reg 1) : ℂ) = 2 := by simp [Reg]
    rw [hcard, ρ.tr']
    refine ρ.Hermitian.sub ?_
    change ((1 / (2 : ℂ)) • (1 : Matrix (Reg 1) (Reg 1) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
  have htl_tr : (tracelessPart ρ.m).trace = 0 := by
    unfold tracelessPart
    have hcard : (Fintype.card (Reg 1) : ℂ) = 2 := by simp [Reg]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hcard, ρ.tr']; simp
  have hcont := tensorPauliChannel_traceless_hsNormSq_le ν.qX ν.qY ν.qZ hq0.le hq1 hX hY hZ
    htl_herm htl_tr
  rw [← hcomm, htl_eq (ν.toCPTPMap ρ), htl_eq ρ] at hcont
  set u := 2 * ((ρ.m * ρ.m).trace.re - 1 / 2)
  have hb := purity_bounds ρ
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hb.1]
  have hu1 : u ≤ 1 := by dsimp [u]; linarith [hb.2]
  have hN_le : (2 : ℝ) ^ 1 * ((ν.toCPTPMap ρ).m * (ν.toCPTPMap ρ).m).trace.re ≤ 1 + q ^ 2 * u := by
    dsimp [u]; linarith
  have hN_pos : 0 < (2 : ℝ) ^ 1 * ((ν.toCPTPMap ρ).m * (ν.toCPTPMap ρ).m).trace.re := by
    have := (purity_bounds (ν.toCPTPMap ρ)).1; norm_num at this ⊢; linarith
  have hρ_eq : (2 : ℝ) ^ 1 * (ρ.m * ρ.m).trace.re = 1 + u := by dsimp [u]; ring
  have hD2_nonneg : 0 ≤ sandwichedD2 ρ := (sandwichedD2_bounds ρ).1
  have hq2_pow : (q ^ 2) ^ (1 / (2 * Real.log 2)) = q ^ (2 * (1 / (2 * Real.log 2))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_cast
  calc sandwichedD2 (ν.toCPTPMap ρ)
      ≤ Real.logb 2 (1 + q ^ 2 * u) := Real.logb_le_logb_of_le (by norm_num) hN_pos hN_le
    _ ≤ Real.logb 2 (1 + q ^ 2) * Real.logb 2 (1 + u) :=
        logb_two_one_add_mul_le (sq_nonneg q) (by nlinarith) hu0 hu1
    _ = Real.logb 2 (1 + q ^ 2) * sandwichedD2 ρ := by unfold sandwichedD2; rw [hρ_eq]
    _ ≤ (q ^ 2) ^ (1 / (2 * Real.log 2)) * sandwichedD2 ρ :=
        mul_le_mul_of_nonneg_right (logb_two_one_add_le_rpow_c (sq_nonneg q) (by nlinarith))
          hD2_nonneg
    _ = q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 ρ := by rw [hq2_pow]

/-- **Unconditional single-qubit Supplementary Lemma 5 (`c006`)**:
For EVERY 1-qubit state `ρ : MState (Reg 1)` and ANY depolarizing probability `p ∈ [0, 1]`,
`D(𝒟_p(ρ) ‖ I/2) ≤ (1 - p)² D(ρ ‖ I/2)`. -/
theorem suppLemma5_qubit_depolarizing_sq_contraction
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : MState (Reg 1)) :
    relEnt₂ ((LocalPauliNoiseSpec.depolarizing 1 p hp0 hp1).toCPTPMap ρ) ≤
      (1 - p) ^ 2 * relEnt₂ ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set f : ℝ → ℝ := fun x => ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x)
  have hrel_eq (τ : MState (Reg 1)) :
      ∃ s ∈ Set.Icc (0 : ℝ) 1,
        s ^ 2 = 2 * (τ.m * τ.m).trace.re - 1 ∧
        umegakiRelEnt τ.M MState.uniform.M = f s := by
    have heig_sum : ∑ i : Reg 1, τ.Hermitian.eigenvalues i = 1 := by
      have h := τ.M.sum_eigenvalues_eq_trace
      simpa [HermitianMat.trace_eq_re_trace, τ.tr'] using h
    have htr2 := trace_sq_eq_sum_sq_eigenvalues τ
    let b0 : Reg 1 := fun _ => false
    let b1 : Reg 1 := fun _ => true
    have huniv : (Finset.univ : Finset (Reg 1)) = {b0, b1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; funext j; fin_cases j; exact hx
      · right; funext j; fin_cases j; exact hx
    have hne : b0 ≠ b1 := fun h => by have := congrFun h 0; simp [b0, b1] at this
    have hsum2 : τ.Hermitian.eigenvalues b0 + τ.Hermitian.eigenvalues b1 = 1 := by
      simpa [huniv, Finset.sum_pair hne] using heig_sum
    have hsq2 : (τ.m * τ.m).trace.re =
        τ.Hermitian.eigenvalues b0 ^ 2 + τ.Hermitian.eigenvalues b1 ^ 2 := by
      simpa [huniv, Finset.sum_pair hne] using htr2
    set a := τ.Hermitian.eigenvalues b0
    set b := τ.Hermitian.eigenvalues b1
    have ha0 : 0 ≤ a := τ.eigenvalue_nonneg b0
    have hb0 : 0 ≤ b := τ.eigenvalue_nonneg b1
    refine ⟨|a - b|, ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · rw [sq_abs, hsq2]; nlinarith [hsum2]
    · rw [umegakiRelEnt_uniform, vNEntropy_eq_neg_sum_eig_log]
      have hS : ∑ i : Reg 1, τ.Hermitian.eigenvalues i * Real.log (τ.Hermitian.eigenvalues i) =
          a * Real.log a + b * Real.log b := by
        rw [huniv, Finset.sum_pair hne]
      rw [hS, Nat.cast_one, one_mul, sub_neg_eq_add]
      have hfeven (x : ℝ) : f (-x) = f x := by dsimp [f]; ring_nf
      have hfabs : f |a - b| = f (a - b) := by
        rcases le_total 0 (a - b) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, hfeven]
      rw [hfabs]
      have h1a : (1 + (a - b)) / 2 = a := by linarith
      have h1b : (1 - (a - b)) / 2 = b := by linarith
      have h2a : 1 + (a - b) = 2 * a := by linarith
      have h2b : 1 - (a - b) = 2 * b := by linarith
      dsimp [f]
      rw [h1a, h1b, h2a, h2b]
      by_cases ha : a = 0
      · have hb1 : b = 1 := by linarith
        simp [ha, hb1]
      · by_cases hb : b = 0
        · have ha1 : a = 1 := by linarith
          simp [ha1, hb]
        · rw [Real.log_mul (by norm_num) ha, Real.log_mul (by norm_num) hb]
          linear_combination -Real.log 2 * hsum2
  have hf_scale : ∀ {r s : ℝ}, 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 → f (r * s) ≤ r ^ 2 * f s := by
    intro r s hr0 hr1 hs0 hs1
    rcases hr0.eq_or_lt with rfl | hr_pos
    · simp [f]
    rcases hs0.eq_or_lt with rfl | hs_pos
    · simp [f]
    have hcont : ContinuousOn (fun x => f x / x ^ 2) (Set.Icc (r * s) s) := by
      have hfc : ContinuousOn f (Set.Icc 0 1) := by
        refine ContinuousOn.add ?_ ?_
        · exact (continuousOn_const.add continuousOn_id |>.div_const 2).mul
            (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by linarith [hx.1])
        · have hcl : ContinuousOn (fun x => (1 - x) * Real.log (1 - x)) (Set.Icc 0 1) :=
            (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
          have hrew : (fun x => ((1 - x) / 2) * Real.log (1 - x)) =
              fun x => ((1 - x) * Real.log (1 - x)) / 2 := by funext x; ring
          rw [hrew]; exact hcl.div_const 2
      refine (hfc.mono fun x hx => ⟨le_trans (mul_nonneg hr0 hs0) hx.1, le_trans hx.2 hs1⟩).div
        (continuousOn_pow 2) fun x hx => ?_
      have hxpos : 0 < x := lt_of_lt_of_le (mul_pos hr_pos hs_pos) hx.1; positivity
    have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (Real.log ((1 + x) / (1 - x)) / 2) x := by
      intro x hx
      have h1x : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
      have h1mx : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
      have ha : HasDerivAt (fun y : ℝ => (1 + y) / 2) (1 / 2) x :=
        ((hasDerivAt_id' x).const_add 1).div_const 2
      have hla : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
        ((hasDerivAt_id' x).const_add 1).log h1x
      have hb : HasDerivAt (fun y : ℝ => (1 - y) / 2) (-1 / 2) x := by
        simpa [neg_div] using ((hasDerivAt_id' x).const_sub 1).div_const 2
      have hlb : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x :=
        ((hasDerivAt_id' x).const_sub 1).log h1mx
      have hsum : HasDerivAt f
          ((1 / 2) * Real.log (1 + x) + ((1 + x) / 2) * (1 / (1 + x)) +
            ((-1 / 2) * Real.log (1 - x) + ((1 - x) / 2) * (-1 / (1 - x)))) x :=
        (ha.mul hla).add (hb.mul hlb)
      convert hsum using 1
      rw [Real.log_div h1x h1mx]
      field_simp [h1x, h1mx]; ring
    have hmono : MonotoneOn (fun x => f x / x ^ 2) (Set.Icc (r * s) s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (r * s) s) hcont ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans (mul_pos hr_pos hs_pos) hx.1
        have hx1 : x < 1 := lt_of_lt_of_le hx.2 hs1
        have hq : HasDerivAt (fun y => f y / y ^ 2) _ x :=
          (hf_deriv x ⟨hx0, hx1⟩).div (hasDerivAt_pow 2 x) (by positivity)
        exact hq.differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans (mul_pos hr_pos hs_pos) hx.1
        have hx1 : x < 1 := lt_of_lt_of_le hx.2 hs1
        have hq : HasDerivAt (fun y => f y / y ^ 2)
            ((Real.log ((1 + x) / (1 - x)) / 2 * x ^ 2 - f x * (2 * x ^ (2 - 1))) / (x ^ 2) ^ 2) x :=
          (hf_deriv x ⟨hx0, hx1⟩).div (hasDerivAt_pow 2 x) (by positivity)
        rw [hq.deriv]
        set g : ℝ → ℝ := fun t => t * (Real.log ((1 + t) / (1 - t)) / 2) - 2 * f t
        have hg0 : g 0 = 0 := by simp [g, f]
        have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
          have hgd : ∀ t ∈ Set.Ioo (0 : ℝ) x,
              HasDerivAt g (t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t)) / 2) t := by
            intro t ht
            have ht1 : t < 1 := lt_trans ht.2 hx1
            have h1t : 0 < 1 + t := by linarith [ht.1]
            have h1mt : 0 < 1 - t := by linarith
            have hlog_d : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u)) / 2) (1 / (1 - t ^ 2)) t := by
              have hl1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t :=
                ((hasDerivAt_id' t).const_add 1).log h1t.ne'
              have hl2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - t)) t :=
                ((hasDerivAt_id' t).const_sub 1).log h1mt.ne'
              have hfun : (fun u => Real.log ((1 + u) / (1 - u)) / 2) =ᶠ[nhds t]
                  fun u => (Real.log (1 + u) - Real.log (1 - u)) / 2 := by
                filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -1 < t) ht1] with u hu
                rw [Real.log_div (by linarith [hu.1]) (by linarith [hu.2])]
              have hsub : HasDerivAt (fun u => (Real.log (1 + u) - Real.log (1 - u)) / 2)
                  ((1 / (1 + t) - (-1 / (1 - t))) / 2) t := (hl1.sub hl2).div_const 2
              convert hsub.congr_of_eventuallyEq hfun using 1
              field_simp [h1t.ne', h1mt.ne', show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith]; ring
            have hft := hf_deriv t ⟨ht.1, ht1⟩
            have hd_all : HasDerivAt g
                ((1 * (Real.log ((1 + t) / (1 - t)) / 2) + t * (1 / (1 - t ^ 2))) -
                  2 * (Real.log ((1 + t) / (1 - t)) / 2)) t :=
              ((hasDerivAt_id' t).mul hlog_d).sub (hft.const_mul 2)
            convert hd_all using 1; ring
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
          · refine ContinuousOn.sub ?_ ?_
            · refine continuousOn_id.mul (ContinuousOn.div_const (ContinuousOn.log ?_ fun t ht => ?_) 2)
              · exact (continuousOn_const.add continuousOn_id).div
                  (continuousOn_const.sub continuousOn_id) fun t ht => by linarith [ht.2, hx1]
              · exact ne_of_gt (div_pos (by linarith [ht.1]) (by linarith [ht.2, hx1]))
            · refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
              · exact (continuousOn_const.add continuousOn_id |>.div_const 2).mul
                  (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => by linarith [ht.1])
              · exact (continuousOn_const.sub continuousOn_id |>.div_const 2).mul
                  (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht => by linarith [ht.2, hx1])
          · intro t ht; rw [interior_Icc] at ht
            exact (hgd t ht).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Icc] at ht
            rw [(hgd t ht).deriv]
            set k2 : ℝ → ℝ := fun u => u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u)) / 2
            have hk2_0 : k2 0 = 0 := by simp [k2]
            have hk2_d : ∀ u ∈ Set.Ioo (0 : ℝ) t, HasDerivAt k2 (2 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
              intro u hu
              have hu1 : u < 1 := lt_trans (lt_trans hu.2 ht.2) hx1
              have h1u : 0 < 1 + u := by linarith [hu.1]
              have h1mu : 0 < 1 - u := by linarith
              have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
              have hd1 : HasDerivAt (fun v => v / (1 - v ^ 2)) ((1 + u ^ 2) / (1 - u ^ 2) ^ 2) u := by
                have hden : HasDerivAt (fun v => 1 - v ^ 2) (-(2 * u)) u := by
                  simpa using ((hasDerivAt_pow 2 u).const_sub 1)
                have hq1 : HasDerivAt (fun v => v / (1 - v ^ 2))
                    ((1 * (1 - u ^ 2) - u * (-(2 * u))) / (1 - u ^ 2) ^ 2) u :=
                  (hasDerivAt_id' u).div hden h1u2
                convert hq1 using 1; field_simp [h1u2]; ring
              have hd2 : HasDerivAt (fun v => Real.log ((1 + v) / (1 - v)) / 2) (1 / (1 - u ^ 2)) u := by
                have hl1 : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u :=
                  ((hasDerivAt_id' u).const_add 1).log h1u.ne'
                have hl2 : HasDerivAt (fun v => Real.log (1 - v)) (-1 / (1 - u)) u :=
                  ((hasDerivAt_id' u).const_sub 1).log h1mu.ne'
                have hfun : (fun v => Real.log ((1 + v) / (1 - v)) / 2) =ᶠ[nhds u]
                    fun v => (Real.log (1 + v) - Real.log (1 - v)) / 2 := by
                  filter_upwards [Ioo_mem_nhds (by linarith [hu.1] : -1 < u) hu1] with v hv
                  rw [Real.log_div (by linarith [hv.1]) (by linarith [hv.2])]
                have hsub : HasDerivAt (fun v => (Real.log (1 + v) - Real.log (1 - v)) / 2)
                    ((1 / (1 + u) - (-1 / (1 - u))) / 2) u := (hl1.sub hl2).div_const 2
                convert hsub.congr_of_eventuallyEq hfun using 1
                field_simp [h1u.ne', h1mu.ne', h1u2]; ring
              convert hd1.sub hd2 using 1; field_simp [h1u2]; ring
            have hk2_mono : MonotoneOn k2 (Set.Icc 0 t) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
              · refine ContinuousOn.sub ?_ ?_
                · exact continuousOn_id.div (continuousOn_const.sub (continuousOn_pow 2))
                    fun u hu => by nlinarith [hu.1, hu.2, ht.2, hx1]
                · refine ContinuousOn.div_const (ContinuousOn.log ?_ fun u hu => ?_) 2
                  · exact (continuousOn_const.add continuousOn_id).div
                      (continuousOn_const.sub continuousOn_id) fun u hu => by linarith [hu.2, ht.2, hx1]
                  · exact ne_of_gt (div_pos (by linarith [hu.1]) (by linarith [hu.2, ht.2, hx1]))
              · intro u hu; rw [interior_Icc] at hu
                exact (hk2_d u hu).differentiableAt.differentiableWithinAt
              · intro u hu; rw [interior_Icc] at hu; rw [(hk2_d u hu).deriv]; positivity
            have := hk2_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
            rw [hk2_0] at this; exact this
        have hgx : 0 ≤ g x := by
          have := hg_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le; linarith [hg0]
        have hnum : 0 ≤ Real.log ((1 + x) / (1 - x)) / 2 * x ^ 2 - f x * (2 * x ^ (2 - 1)) := by
          dsimp [g] at hgx
          have heq : Real.log ((1 + x) / (1 - x)) / 2 * x ^ 2 - f x * (2 * x ^ (2 - 1)) =
              x * (x * (Real.log ((1 + x) / (1 - x)) / 2) - 2 * f x) := by norm_num; ring
          rw [heq]; exact mul_nonneg hx0.le hgx
        exact div_nonneg hnum (sq_nonneg _)
    have hle := hmono ⟨le_rfl, mul_le_of_le_one_left hs0 hr1⟩
      ⟨mul_le_of_le_one_left hs0 hr1, le_rfl⟩ (mul_le_of_le_one_left hs0 hr1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
    nlinarith [sq_pos_of_pos hs_pos]
  set D := LocalPauliNoiseSpec.depolarizing 1 p hp0 hp1
  obtain ⟨s, ⟨hs0, hs1⟩, hs_sq, hDρ⟩ := hrel_eq ρ
  obtain ⟨s', ⟨hs'0, hs'1⟩, hs'_sq, hDDρ⟩ := hrel_eq (D.toCPTPMap ρ)
  have hs'_eq : s' = (1 - p) * s := by
    have hsq_eq : s' ^ 2 = ((1 - p) * s) ^ 2 := by
      rw [hs'_sq, mul_pow, hs_sq]
      have hDeig (w : Fin 1 → Fin 4) :
          pauliChannelEigenvalue D.qX D.qY D.qZ w = if w = 0 then 1 else 1 - p := by
        unfold pauliChannelEigenvalue pauliSiteRate; rw [Fin.prod_univ_one]
        by_cases hw : w = 0
        · subst hw; simp
        · have hne : w 0 ≠ 0 := fun h => hw (by funext j; fin_cases j; exact h)
          simp only [hw, ↓reduceIte, hne]
          split_ifs
          · exact LocalPauliNoiseSpec.depolarizing_qX hp0 hp1 0
          · exact LocalPauliNoiseSpec.depolarizing_qY hp0 hp1 0
          · exact LocalPauliNoiseSpec.depolarizing_qZ hp0 hp1 0
      have hc0 (τ : MState (Reg 1)) : (pauliCoefficient τ.m 0).re = 1 / 2 := by
        rw [pauliCoefficient_zero, τ.tr']; norm_num
      have hsplit (τ : MState (Reg 1)) :
          (2 : ℝ) * (τ.m * τ.m).trace.re - 1 =
            4 * ∑ w ∈ Finset.univ.erase (0 : Fin 1 → Fin 4), (pauliCoefficient τ.m w).re ^ 2 := by
        have hp := purity_eq_pauli_sum τ; norm_num at hp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 1 → Fin 4)), hc0 τ] at hp
        linarith
      rw [hsplit (D.toCPTPMap ρ), hsplit ρ]
      have hsum :
          ∑ w ∈ Finset.univ.erase (0 : Fin 1 → Fin 4), (pauliCoefficient (D.toCPTPMap ρ).m w).re ^ 2 =
            (1 - p) ^ 2 * ∑ w ∈ Finset.univ.erase (0 : Fin 1 → Fin 4), (pauliCoefficient ρ.m w).re ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hne : w ≠ 0 := (Finset.mem_erase.mp hw).1
        rw [D.toCPTPMap_apply_m, pauliCoefficient_tensorPauliChannel, hDeig w]
        simp only [hne, ↓reduceIte, Complex.re_ofReal_mul, mul_pow]
      rw [hsum]; ring
    exact (sq_eq_sq₀ hs'0 (mul_nonneg (by linarith) hs0)).mp hsq_eq
  unfold relEnt₂ qRelEntLog2
  rw [hDρ, hDDρ, hs'_eq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hf_scale (by linarith) (by linarith) hs0 hs1) hlog2.le

/-! ### Unconditional `n`-qubit Quantum Shearer SDPI (`c006`, `c012`) -/

/-- Canonical equivalence splitting `Reg n = (Fin n → Bool)` along a subset `S : Finset (Fin n)`. -/
def splitSubsetEquiv {n : ℕ} (S : Finset (Fin n)) :
    (S → Bool) × ({j : Fin n // j ∉ S} → Bool) ≃ Reg n where
  toFun xy j := if h : j ∈ S then xy.1 ⟨j, h⟩ else xy.2 ⟨j, h⟩
  invFun f := (fun j => f j.1, fun j => f j.1)
  left_inv := fun ⟨x, y⟩ => by ext j <;> simp [j.2]
  right_inv f := by funext j; by_cases h : j ∈ S <;> simp [h]

/-- Marginal quantum state `ρ_S = Tr_{Sᶜ}(ρ)` on qubit subset `S : Finset (Fin n)`. -/
noncomputable def marginalState {n : ℕ} (ρ : MState (Reg n)) (S : Finset (Fin n)) :
    MState (S → Bool) :=
  (ρ.relabel (splitSubsetEquiv S)).traceRight

/-- State obtained from `ρ` by completely depolarizing all qubits outside `S`:
`ρ_S ⊗ (I/2)^{⊗ Sᶜ}`. -/
noncomputable def depolarizeCompl {n : ℕ} (ρ : MState (Reg n)) (S : Finset (Fin n)) :
    MState (Reg n) :=
  (marginalState ρ S ⊗ᴹ MState.uniform).relabel (splitSubsetEquiv S).symm

/-- Relative entropy of `depolarizeCompl ρ S` to `MState.uniform` equals
`|S| ln 2 - vNEntropy (marginalState ρ S)`. -/
theorem umegakiRelEnt_depolarizeCompl {n : ℕ} (ρ : MState (Reg n)) (S : Finset (Fin n)) :
    umegakiRelEnt (depolarizeCompl ρ S).M MState.uniform.M =
      (S.card : ℝ) * Real.log 2 - vNEntropy (marginalState ρ S) := by
  rw [umegakiRelEnt_uniform]
  unfold depolarizeCompl
  rw [vNEntropy_relabel, vNEntropy_prod, vNEntropy_uniform]
  have hcard : Fintype.card ({j : Fin n // j ∉ S} → Bool) = 2 ^ (n - S.card) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    congr 1
    have hcompl : Fintype.card {j : Fin n // j ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
        fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hcompl, Finset.card_compl, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [Nat.cast_sub hle]; ring

/-- Pauli coefficient of `depolarizeCompl ρ S`: preserves words supported inside `S`, kills others. -/
theorem pauliCoefficient_depolarizeCompl {n : ℕ} (ρ : MState (Reg n))
    (S : Finset (Fin n)) (w : Fin n → Fin 4) :
    pauliCoefficient (depolarizeCompl ρ S).m w =
      if ∀ j : Fin n, w j ≠ 0 → j ∈ S then pauliCoefficient ρ.m w else 0 := by
  unfold pauliCoefficient
  have htr : Matrix.trace (pauliWord w * (depolarizeCompl ρ S).m) =
      if ∀ j : Fin n, w j ≠ 0 → j ∈ S then Matrix.trace (pauliWord w * ρ.m) else 0 := by
    let e := splitSubsetEquiv S
    have hm_entry (a b : Reg n) :
        (depolarizeCompl ρ S).m a b =
          if ∀ j : {j : Fin n // j ∉ S}, a j.1 = b j.1 then
            ((1 / 2 : ℂ) ^ (Fintype.card {j : Fin n // j ∉ S})) *
              ∑ z : ({j : Fin n // j ∉ S} → Bool),
                ρ.m (e (fun j => a j.1, z)) (e (fun j => b j.1, z))
          else 0 := by
      have hcard_c : Fintype.card ({j : Fin n // j ∉ S} → Bool) =
          2 ^ Fintype.card {j : Fin n // j ∉ S} := by rw [Fintype.card_fun, Fintype.card_bool]
      have hunif :
          (MState.uniform (d := {j : Fin n // j ∉ S} → Bool)).m (e.symm a).2 (e.symm b).2 =
            if (e.symm a).2 = (e.symm b).2 then
              (((2 ^ Fintype.card {j // j ∉ S} : ℕ) : ℝ)⁻¹ : ℂ)
            else 0 := by
        simp only [MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
          Matrix.diagonal_apply, ProbDistribution.uniform, Finset.card_univ, hcard_c, one_div]
        split_ifs <;> simp
      have hprod_entry :
          (depolarizeCompl ρ S).m a b =
            (marginalState ρ S).m (e.symm a).1 (e.symm b).1 *
              (MState.uniform (d := {j : Fin n // j ∉ S} → Bool)).m (e.symm a).2 (e.symm b).2 := by
        change ((marginalState ρ S ⊗ᴹ MState.uniform).relabel e.symm).m a b = _
        simp only [MState.m, MState.relabel, HermitianMat.mat_reindex, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, MState.prod, HermitianMat.kronecker_mat,
          Matrix.kroneckerMap_apply]
      rw [hprod_entry, hunif]
      have heq_iff : (e.symm a).2 = (e.symm b).2 ↔ ∀ j : {j : Fin n // j ∉ S}, a j.1 = b j.1 := by
        simp [funext_iff, e, splitSubsetEquiv]
      by_cases h1 : (e.symm a).2 = (e.symm b).2
      · have h2 : ∀ j : {j : Fin n // j ∉ S}, a j.1 = b j.1 := heq_iff.mp h1
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        have hmarg : (marginalState ρ S).m (e.symm a).1 (e.symm b).1 =
            ∑ z : ({j : Fin n // j ∉ S} → Bool),
              ρ.m (e (fun j => a j.1, z)) (e (fun j => b j.1, z)) := rfl
        rw [hmarg, mul_comm]; congr 1; push_cast; rw [one_div, inv_pow]
      · have h2 : ¬∀ j : {j : Fin n // j ∉ S}, a j.1 = b j.1 := mt heq_iff.mpr h1
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2),
          mul_zero]
    have hP_split (x y : S → Bool) (u v : {j : Fin n // j ∉ S} → Bool) :
        pauliWord w (e (x, u)) (e (y, v)) =
          (∏ j : S, pauliBool (w j.1) (x j) (y j)) *
          (∏ j : {j : Fin n // j ∉ S}, pauliBool (w j.1) (u j) (v j)) := by
      unfold pauliWord
      rw [(Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ S)
        (fun j => pauliBool (w j) (e (x, u) j) (e (y, v) j))).symm]
      congr 1
      · refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : S))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          fun j hj => by simp [e, splitSubsetEquiv, (Finset.mem_filter.mp hj).2]
      · refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j // j ∉ S}))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          fun j hj => by simp [e, splitSubsetEquiv, (Finset.mem_filter.mp hj).2]
    have htrace_rewrite (M : Matrix (Reg n) (Reg n) ℂ) :
        Matrix.trace (pauliWord w * M) =
          ∑ x : S → Bool, ∑ u : {j // j ∉ S} → Bool,
            ∑ y : S → Bool, ∑ v : {j // j ∉ S} → Bool,
              pauliWord w (e (x, u)) (e (y, v)) * M (e (y, v)) (e (x, u)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [htrace_rewrite (depolarizeCompl ρ S).m]
    have hinner (x y : S → Bool) (u : {j // j ∉ S} → Bool) :
        (∑ v : {j // j ∉ S} → Bool,
          pauliWord w (e (x, u)) (e (y, v)) * (depolarizeCompl ρ S).m (e (y, v)) (e (x, u))) =
        (∏ j : S, pauliBool (w j.1) (x j) (y j)) *
        (∏ j : {j // j ∉ S}, pauliBool (w j.1) (u j) (u j)) *
        (((1 / 2 : ℂ) ^ Fintype.card {j // j ∉ S}) *
          ∑ z : {j // j ∉ S} → Bool, ρ.m (e (y, z)) (e (x, z))) := by
      rw [Finset.sum_eq_single u]
      · rw [hP_split, hm_entry]
        have hcond : ∀ j : {j : Fin n // j ∉ S}, e (y, u) j.1 = e (x, u) j.1 :=
          fun j => by simp [e, splitSubsetEquiv, j.2]
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hproj : (fun j : S => e (y, u) j.1) = y := by funext j; simp [e, splitSubsetEquiv, j.2]
        have hproj' : (fun j : S => e (x, u) j.1) = x := by funext j; simp [e, splitSubsetEquiv, j.2]
        rw [hproj, hproj']
      · intro v _ hvu
        rw [hm_entry]
        have hnot : ¬(∀ j : {j : Fin n // j ∉ S}, e (y, v) j.1 = e (x, u) j.1) := fun hall =>
          hvu (funext fun j => by simpa [e, splitSubsetEquiv, j.2] using hall j)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    simp_rw [hinner]
    have hu_sum :
        ∑ u : {j // j ∉ S} → Bool, ∏ j : {j // j ∉ S}, pauliBool (w j.1) (u j) (u j) =
          if ∀ j : Fin n, w j ≠ 0 → j ∈ S then (2 : ℂ) ^ Fintype.card {j // j ∉ S} else 0 := by
      rw [← Fintype.prod_sum (fun (j : {j // j ∉ S}) (b : Bool) => pauliBool (w j.1) b b)]
      have hsite (j : {j // j ∉ S}) :
          ∑ b : Bool, pauliBool (w j.1) b b = if w j.1 = 0 then (2 : ℂ) else 0 := by
        have htrb := trace_pauliBool_mul 0 (w j.1)
        have h0 : pauliBool (0 : Fin 4) = 1 := by ext a b; cases a <;> cases b <;> simp [pauliBool]
        rw [h0, Matrix.one_mul] at htrb
        simpa [Matrix.trace, Matrix.diag_apply, eq_comm] using htrb
      simp_rw [hsite]
      by_cases hall : ∀ j : Fin n, w j ≠ 0 → j ∈ S
      · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
        have hzero : ∀ j : {j // j ∉ S}, w j.1 = 0 := fun j => by
          by_contra hne; exact j.2 (hall j.1 hne)
        calc ∏ j : {j // j ∉ S}, (if w j.1 = 0 then (2 : ℂ) else 0)
            = ∏ _j : {j // j ∉ S}, (2 : ℂ) := Finset.prod_congr rfl fun j _ => by simp [hzero j]
          _ = (2 : ℂ) ^ Fintype.card {j // j ∉ S} := by rw [Finset.prod_const, Finset.card_univ]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]; push Not at hall
        obtain ⟨j₀, hj₀_ne, hj₀_notin⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀_notin⟩ : {j // j ∉ S})) (by simp [hj₀_ne])
    have hrearrange' :
        ∑ x : S → Bool, ∑ u : {j // j ∉ S} → Bool, ∑ y : S → Bool,
          (∏ j : S, pauliBool (w j.1) (x j) (y j)) *
          (∏ j : {j // j ∉ S}, pauliBool (w j.1) (u j) (u j)) *
          (((1 / 2 : ℂ) ^ Fintype.card {j // j ∉ S}) *
            ∑ z : {j // j ∉ S} → Bool, ρ.m (e (y, z)) (e (x, z))) =
        (∑ u : {j // j ∉ S} → Bool, ∏ j : {j // j ∉ S}, pauliBool (w j.1) (u j) (u j)) *
        ((1 / 2 : ℂ) ^ Fintype.card {j // j ∉ S}) *
        ∑ x : S → Bool, ∑ y : S → Bool,
          (∏ j : S, pauliBool (w j.1) (x j) (y j)) *
            ∑ z : {j // j ∉ S} → Bool, ρ.m (e (y, z)) (e (x, z)) := by
      have h1 (x : S → Bool) :
          ∑ u : {j // j ∉ S} → Bool, ∑ y : S → Bool,
            (∏ j : S, pauliBool (w j.1) (x j) (y j)) *
            (∏ j : {j // j ∉ S}, pauliBool (w j.1) (u j) (u j)) *
            (((1 / 2 : ℂ) ^ Fintype.card {j // j ∉ S}) *
              ∑ z : {j // j ∉ S} → Bool, ρ.m (e (y, z)) (e (x, z))) =
          (∑ u : {j // j ∉ S} → Bool, ∏ j : {j // j ∉ S}, pauliBool (w j.1) (u j) (u j)) *
          ((1 / 2 : ℂ) ^ Fintype.card {j // j ∉ S}) *
          ∑ y : S → Bool,
            (∏ j : S, pauliBool (w j.1) (x j) (y j)) *
              ∑ z : {j // j ∉ S} → Bool, ρ.m (e (y, z)) (e (x, z)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
    rw [hrearrange', hu_sum]
    by_cases hall : ∀ j : Fin n, w j ≠ 0 → j ∈ S
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), ite_eq_left_iff.mpr (fun h => absurd hall h)]
      have hcancel : (2 : ℂ) ^ Fintype.card {j // j ∉ S} *
          (1 / 2 : ℂ) ^ Fintype.card {j // j ∉ S} = 1 := by rw [← mul_pow]; norm_num
      rw [hcancel, one_mul, htrace_rewrite ρ.m]
      have hzero : ∀ j : {j // j ∉ S}, w j.1 = 0 := fun j => by by_contra hne; exact j.2 (hall j.1 hne)
      have h0 : pauliBool (0 : Fin 4) = 1 := by ext a b; cases a <;> cases b <;> simp [pauliBool]
      have hprod_delta (u v : {j // j ∉ S} → Bool) :
          (∏ j : {j // j ∉ S}, pauliBool (w j.1) (u j) (v j)) = if u = v then 1 else 0 := by
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          exact Finset.prod_eq_one fun j _ => by rw [hzero j, h0, Matrix.one_apply_eq]
        · simp only [huv, ↓reduceIte]
          obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hzero j, h0, hj])
      simp_rw [hP_split, hprod_delta]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z]
      · simp
      · intro v _ hvz; simp [Ne.symm hvz]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    · simp [hall]
  rw [htr]; split_ifs <;> simp

/-- Exact binomial subset convex decomposition of `n`-qubit tensor depolarizing channel:
`𝒟_p^{⊗ n}(ρ) = ∑_{S ⊆ Fin n} (1 - p)^|S| p^(n - |S|) depolarizeCompl ρ S`. -/
theorem depolarizing_eq_sum_depolarizeCompl {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : MState (Reg n)) :
    ((LocalPauliNoiseSpec.depolarizing n p hp0 hp1).toCPTPMap ρ).M =
      ∑ S : Finset (Fin n),
        ((1 - p) ^ S.card * p ^ (n - S.card)) • (depolarizeCompl ρ S).M := by
  apply Subtype.ext
  change ((LocalPauliNoiseSpec.depolarizing n p hp0 hp1).toCPTPMap ρ).m =
    (∑ S : Finset (Fin n), ((1 - p) ^ S.card * p ^ (n - S.card)) • (depolarizeCompl ρ S).M).mat
  rw [HermitianMat.mat_finset_sum]
  simp_rw [HermitianMat.mat_smul]
  apply eq_of_pauliCoefficient_eq
  intro w
  set D := LocalPauliNoiseSpec.depolarizing n p hp0 hp1
  rw [D.toCPTPMap_apply_m, pauliCoefficient_tensorPauliChannel]
  have hsum_coeff :
      pauliCoefficient
        (∑ S : Finset (Fin n),
          ((1 - p) ^ S.card * p ^ (n - S.card)) • (depolarizeCompl ρ S).M.mat) w =
      ∑ S : Finset (Fin n),
        (((1 - p) ^ S.card * p ^ (n - S.card) : ℝ) : ℂ) *
          pauliCoefficient (depolarizeCompl ρ S).m w := by
    unfold pauliCoefficient
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    change (1 / 2 : ℂ) ^ n * (pauliWord w * (((1 - p) ^ S.card * p ^ (n - S.card)) • (depolarizeCompl ρ S).m)).trace = _
    have hsmul : ((1 - p) ^ S.card * p ^ (n - S.card)) • (depolarizeCompl ρ S).m =
        (((1 - p) ^ S.card * p ^ (n - S.card) : ℝ) : ℂ) • (depolarizeCompl ρ S).m := by
      ext a b; simp [Complex.real_smul]
    rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [hsum_coeff]
  simp_rw [pauliCoefficient_depolarizeCompl]
  set supp : Finset (Fin n) := Finset.univ.filter fun j => w j ≠ 0
  have hiff (S : Finset (Fin n)) : (∀ j : Fin n, w j ≠ 0 → j ∈ S) ↔ supp ⊆ S := by
    simp [supp, Finset.subset_iff]
  simp_rw [hiff]
  have hsum_sup :
      ∑ S : Finset (Fin n),
        ((1 - p) ^ S.card * p ^ (n - S.card)) * (if supp ⊆ S then (1 : ℝ) else 0) =
      (1 - p) ^ pauliWeight w := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => supp ⊆ S)]
    have hbij :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => supp ⊆ S),
          (1 - p) ^ S.card * p ^ (n - S.card) =
        (1 - p) ^ supp.card *
          ∑ T ∈ suppᶜ.powerset, (1 - p) ^ T.card * p ^ (suppᶜ.card - T.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S \ supp) ?_ ?_ ?_ ?_
      · intro S _; rw [Finset.mem_powerset]; intro j hj
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, heq]
      · intro T hT
        have hdisj : Disjoint supp T :=
          Finset.disjoint_left.mpr fun j hj1 hj2 =>
            (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hj2)) hj1
        exact ⟨supp ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left hdisj⟩
      · intro S hS
        have hsub : supp ⊆ S := (Finset.mem_filter.mp hS).2
        have hcard : S.card = supp.card + (S \ supp).card := by
          have := Finset.card_sdiff_add_card_eq_card hsub; omega
        have hc_sub : n - S.card = suppᶜ.card - (S \ supp).card := by
          have hc : suppᶜ.card = n - supp.card := by rw [Finset.card_compl, Fintype.card_fin]
          omega
        rw [hc_sub, hcard, pow_add]; ring
    rw [hbij]
    have hbinom : ∑ T ∈ suppᶜ.powerset, (1 - p) ^ T.card * p ^ (suppᶜ.card - T.card) = 1 := by
      rw [Finset.sum_powerset_apply_card (x := suppᶜ)
        (fun k => (1 - p) ^ k * p ^ (suppᶜ.card - k))]
      have hadd := add_pow (1 - p) p suppᶜ.card
      rw [show (1 - p) + p = 1 by ring, one_pow] at hadd
      conv_rhs => rw [hadd]
      refine Finset.sum_congr rfl fun k _ => by simp only [nsmul_eq_mul]; ring
    rw [hbinom, mul_one]; rfl
  have hDeig : pauliChannelEigenvalue D.qX D.qY D.qZ w = (1 - p) ^ pauliWeight w := by
    unfold pauliChannelEigenvalue pauliWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => w j ≠ 0)]
    have h1 :
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
          pauliSiteRate D.qX D.qY D.qZ j (w j) =
        (1 - p) ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
            pauliSiteRate D.qX D.qY D.qZ j (w j)
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0), (1 - p) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
              unfold pauliSiteRate; simp only [hne, ↓reduceIte]
              split_ifs
              · exact LocalPauliNoiseSpec.depolarizing_qX hp0 hp1 j
              · exact LocalPauliNoiseSpec.depolarizing_qY hp0 hp1 j
              · exact LocalPauliNoiseSpec.depolarizing_qZ hp0 hp1 j
        _ = (1 - p) ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by simp
    have h2 :
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬w j ≠ 0),
          pauliSiteRate D.qX D.qY D.qZ j (w j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hz : w j = 0 := by simpa [Finset.mem_filter] using hj
      simp [pauliSiteRate, hz]
    rw [h1, h2, mul_one]
  rw [hDeig]
  have hcast :
      ∑ S : Finset (Fin n),
        (((1 - p) ^ S.card * p ^ (n - S.card) : ℝ) : ℂ) *
          (if supp ⊆ S then pauliCoefficient ρ.m w else 0) =
      ((∑ S : Finset (Fin n),
        ((1 - p) ^ S.card * p ^ (n - S.card)) * (if supp ⊆ S then (1 : ℝ) else 0) : ℝ) : ℂ) *
        pauliCoefficient ρ.m w := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [hcast, hsum_sup]

/-- **Strong subadditivity step for qubit subsets**:
If `B ⊆ P` and `k ∉ P`, then
`S(ρ_{insert k P}) - S(ρ_P) ≤ S(ρ_{insert k B}) - S(ρ_B)`. -/
theorem vNEntropy_marginal_submodular {n : ℕ} (ρ : MState (Reg n))
    (k : Fin n) (B P : Finset (Fin n)) (hBP : B ⊆ P) (hkP : k ∉ P) :
    vNEntropy (marginalState ρ (insert k P)) - vNEntropy (marginalState ρ P) ≤
      vNEntropy (marginalState ρ (insert k B)) - vNEntropy (marginalState ρ B) := by
  have hkB : k ∉ B := fun h => hkP (hBP h)
  let C : Finset (Fin n) := P \ B
  let eABC : Bool × (B → Bool) × (C → Bool) ≃ (↥(insert k P) → Bool) :=
    { toFun := fun ⟨a, b, c⟩ j =>
        if h1 : j.1 = k then a
        else if h2 : j.1 ∈ B then b ⟨j.1, h2⟩
        else c ⟨j.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp j.2).resolve_left h1, h2⟩⟩
      invFun := fun f =>
        (f ⟨k, Finset.mem_insert_self k P⟩,
         fun j => f ⟨j.1, Finset.mem_insert_of_mem (hBP j.2)⟩,
         fun j => f ⟨j.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mp j.2).1⟩)
      left_inv := fun ⟨a, b, c⟩ => by
        ext
        · simp
        · rename_i j; have hne : j.1 ≠ k := fun h => hkB (h ▸ j.2); simp [hne, j.2]
        · rename_i j
          have hP := (Finset.mem_sdiff.mp j.2).1
          have hnotB := (Finset.mem_sdiff.mp j.2).2
          have hne : j.1 ≠ k := fun h => hkP (h ▸ hP)
          simp [hne, hnotB]
      right_inv := fun f => by
        funext j
        by_cases h1 : j.1 = k
        · simp only [h1, ↓reduceDIte]; congr 1; exact Subtype.ext h1.symm
        · by_cases h2 : j.1 ∈ B
          · simp only [h1, h2, ↓reduceDIte]
          · simp only [h1, h2, ↓reduceDIte] }
  let ρ₁₂₃ : MState (Bool × (B → Bool) × (C → Bool)) := (marginalState ρ (insert k P)).relabel eABC
  have hssa := vNEntropy_strong_subadditivity ρ₁₂₃
  have h123 : vNEntropy ρ₁₂₃ = vNEntropy (marginalState ρ (insert k P)) := vNEntropy_relabel _ _
  have h12 : vNEntropy ρ₁₂₃.assoc'.traceRight = vNEntropy (marginalState ρ (insert k B)) := by
    let eAB : Bool × (B → Bool) ≃ (↥(insert k B) → Bool) :=
      { toFun := fun ⟨a, b⟩ j =>
          if h1 : j.1 = k then a else b ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h1⟩
        invFun := fun f => (f ⟨k, Finset.mem_insert_self k B⟩, fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        left_inv := fun ⟨a, b⟩ => by
          ext; simp; rename_i j; have hne : j.1 ≠ k := fun h => hkB (h ▸ j.2); simp [hne]
        right_inv := fun f => by
          funext j; by_cases h1 : j.1 = k
          · simp only [h1, ↓reduceDIte]; congr 1; exact Subtype.ext h1.symm
          · simp only [h1, ↓reduceDIte] }
    rw [← vNEntropy_relabel (marginalState ρ (insert k B)) eAB]
    congr 1; apply MState.ext; apply Subtype.ext
    change ρ₁₂₃.assoc'.traceRight.M.mat = ((marginalState ρ (insert k B)).relabel eAB).M.mat
    ext x y
    change (∑ c : C → Bool, ∑ r : {j : Fin n // j ∉ insert k P} → Bool,
      ρ.m (splitSubsetEquiv (insert k P) (eABC (x.1, x.2, c), r))
          (splitSubsetEquiv (insert k P) (eABC (y.1, y.2, c), r))) =
      ∑ z : {j : Fin n // j ∉ insert k B} → Bool,
        ρ.m (splitSubsetEquiv (insert k B) (eAB x, z))
            (splitSubsetEquiv (insert k B) (eAB y, z))
    let eC : (C → Bool) × ({j : Fin n // j ∉ insert k P} → Bool) ≃ ({j : Fin n // j ∉ insert k B} → Bool) :=
      { toFun := fun ⟨c, r⟩ j =>
          if hP : j.1 ∈ P then c ⟨j.1, Finset.mem_sdiff.mpr ⟨hP, fun hB => j.2 (Finset.mem_insert_of_mem hB)⟩⟩
          else r ⟨j.1, fun h => by
            rcases Finset.mem_insert.mp h with h1 | h'
            · exact j.2 (by rw [h1]; exact Finset.mem_insert_self k B)
            · exact hP h'⟩
        invFun := fun z =>
          (fun j => z ⟨j.1, fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hkP (h1 ▸ (Finset.mem_sdiff.mp j.2).1)
            · exact (Finset.mem_sdiff.mp j.2).2 h2⟩,
           fun j => z ⟨j.1, fun h => j.2 (by
            rcases Finset.mem_insert.mp h with h1 | h2
            · rw [h1]; exact Finset.mem_insert_self k P
            · exact Finset.mem_insert_of_mem (hBP h2))⟩)
        left_inv := fun ⟨c, r⟩ => by
          ext j; simp [(Finset.mem_sdiff.mp j.2).1]
          have hnotP : j.1 ∉ P := fun h => j.2 (Finset.mem_insert_of_mem h); simp [hnotP]
        right_inv := fun z => by funext j; by_cases hP : j.1 ∈ P <;> simp [hP] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eC _ _ fun cr => ?_
    have hpt (u : Bool × (B → Bool)) :
        splitSubsetEquiv (insert k P) (eABC (u.1, u.2, cr.1), cr.2) =
          splitSubsetEquiv (insert k B) (eAB u, eC cr) := by
      funext j
      by_cases h1 : j = k
      · subst h1
        have h1P : j ∈ insert j P := Finset.mem_insert_self j P
        have h1B : j ∈ insert j B := Finset.mem_insert_self j B
        simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h1P, h1B, ↓reduceDIte, eABC, eAB]
      · by_cases h2 : j ∈ B
        · have h2P : j ∈ insert k P := Finset.mem_insert_of_mem (hBP h2)
          have h2B : j ∈ insert k B := Finset.mem_insert_of_mem h2
          simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h2P, h2B, ↓reduceDIte, eABC, eAB, h1, h2]
        · have h2nB : j ∉ insert k B := fun h => (Finset.mem_insert.mp h).elim h1 h2
          by_cases h3 : j ∈ P
          · have h3P : j ∈ insert k P := Finset.mem_insert_of_mem h3
            simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h3P, h2nB, ↓reduceDIte, eABC, eC, h1, h2, h3]
          · have h3nP : j ∉ insert k P := fun h => (Finset.mem_insert.mp h).elim h1 h3
            simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h3nP, h2nB, ↓reduceDIte, eC, h3]
    rw [hpt x, hpt y]
  have h23 : vNEntropy ρ₁₂₃.traceLeft = vNEntropy (marginalState ρ P) := by
    let eBC : (B → Bool) × (C → Bool) ≃ (P → Bool) :=
      { toFun := fun ⟨b, c⟩ j =>
          if h2 : j.1 ∈ B then b ⟨j.1, h2⟩ else c ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, h2⟩⟩
        invFun := fun f => (fun j => f ⟨j.1, hBP j.2⟩, fun j => f ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)
        left_inv := fun ⟨b, c⟩ => by ext j; simp [j.2]; simp [(Finset.mem_sdiff.mp j.2).2]
        right_inv := fun f => by funext j; by_cases h2 : j.1 ∈ B <;> simp [h2] }
    rw [← vNEntropy_relabel (marginalState ρ P) eBC]
    congr 1; apply MState.ext; apply Subtype.ext
    change ρ₁₂₃.traceLeft.M.mat = ((marginalState ρ P).relabel eBC).M.mat
    ext x y
    change (∑ a : Bool, ∑ r : {j : Fin n // j ∉ insert k P} → Bool,
      ρ.m (splitSubsetEquiv (insert k P) (eABC (a, x.1, x.2), r))
          (splitSubsetEquiv (insert k P) (eABC (a, y.1, y.2), r))) =
      ∑ z : {j : Fin n // j ∉ P} → Bool,
        ρ.m (splitSubsetEquiv P (eBC x, z))
            (splitSubsetEquiv P (eBC y, z))
    let eK : Bool × ({j : Fin n // j ∉ insert k P} → Bool) ≃ ({j : Fin n // j ∉ P} → Bool) :=
      { toFun := fun ⟨a, r⟩ j =>
          if h1 : j.1 = k then a else r ⟨j.1, fun h => by
            rcases Finset.mem_insert.mp h with h' | h'; exact h1 h'; exact j.2 h'⟩
        invFun := fun z => (z ⟨k, hkP⟩, fun j => z ⟨j.1, fun h => j.2 (Finset.mem_insert_of_mem h)⟩)
        left_inv := fun ⟨a, r⟩ => by
          ext; simp; rename_i j
          have hne : j.1 ≠ k := fun h => j.2 (by rw [h]; exact Finset.mem_insert_self k P)
          simp [hne]
        right_inv := fun z => by
          funext j; by_cases h1 : j.1 = k
          · simp only [h1, ↓reduceDIte]; congr 1; exact Subtype.ext h1.symm
          · simp only [h1, ↓reduceDIte] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eK _ _ fun ar => ?_
    have hpt (u : (B → Bool) × (C → Bool)) :
        splitSubsetEquiv (insert k P) (eABC (ar.1, u.1, u.2), ar.2) =
          splitSubsetEquiv P (eBC u, eK ar) := by
      funext j
      by_cases h1 : j = k
      · subst h1
        have h1P : j ∈ insert j P := Finset.mem_insert_self j P
        simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h1P, hkP, ↓reduceDIte, eABC, eK]
      · by_cases h2 : j ∈ B
        · have h2P : j ∈ insert k P := Finset.mem_insert_of_mem (hBP h2)
          have h2P' : j ∈ P := hBP h2
          simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h2P, h2P', ↓reduceDIte, eABC, eBC, h1, h2]
        · by_cases h3 : j ∈ P
          · have h3P : j ∈ insert k P := Finset.mem_insert_of_mem h3
            simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h3P, h3, ↓reduceDIte, eABC, eBC, h1, h2]
          · have h3nP : j ∉ insert k P := fun h => (Finset.mem_insert.mp h).elim h1 h3
            simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h3nP, h3, ↓reduceDIte, eK, h1]
    rw [hpt x, hpt y]
  have h2 : vNEntropy ρ₁₂₃.traceLeft.traceRight = vNEntropy (marginalState ρ B) := by
    congr 1; apply MState.ext; apply Subtype.ext
    change ρ₁₂₃.traceLeft.traceRight.M.mat = (marginalState ρ B).M.mat
    ext x y
    change (∑ c : C → Bool, ∑ a : Bool, ∑ r : {j : Fin n // j ∉ insert k P} → Bool,
      ρ.m (splitSubsetEquiv (insert k P) (eABC (a, x, c), r))
          (splitSubsetEquiv (insert k P) (eABC (a, y, c), r))) =
      ∑ z : {j : Fin n // j ∉ B} → Bool,
        ρ.m (splitSubsetEquiv B (x, z))
            (splitSubsetEquiv B (y, z))
    let eKC : (Bool × (C → Bool)) × ({j : Fin n // j ∉ insert k P} → Bool) ≃ ({j : Fin n // j ∉ B} → Bool) :=
      { toFun := fun ⟨⟨a, c⟩, r⟩ j =>
          if h1 : j.1 = k then a
          else if hP : j.1 ∈ P then c ⟨j.1, Finset.mem_sdiff.mpr ⟨hP, j.2⟩⟩
          else r ⟨j.1, fun h => by rcases Finset.mem_insert.mp h with h' | h'; exact h1 h'; exact hP h'⟩
        invFun := fun z =>
          ((z ⟨k, hkB⟩, fun j => z ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩),
           fun j => z ⟨j.1, fun h => j.2 (Finset.mem_insert_of_mem (hBP h))⟩)
        left_inv := fun ⟨⟨a, c⟩, r⟩ => by
          ext; simp
          · rename_i j; have hP := (Finset.mem_sdiff.mp j.2).1
            have hne : j.1 ≠ k := fun h => hkP (h ▸ hP); simp [hne, hP]
          · rename_i j; have hne : j.1 ≠ k := fun h => j.2 (by rw [h]; exact Finset.mem_insert_self k P)
            have hnotP : j.1 ∉ P := fun h => j.2 (Finset.mem_insert_of_mem h); simp [hne, hnotP]
        right_inv := fun z => by
          funext j; by_cases h1 : j.1 = k
          · simp only [h1, ↓reduceDIte]; congr 1; exact Subtype.ext h1.symm
          · by_cases hP : j.1 ∈ P <;> simp only [h1, hP, ↓reduceDIte] }
    have hnest :
        (∑ c : C → Bool, ∑ a : Bool, ∑ r : {j : Fin n // j ∉ insert k P} → Bool,
          ρ.m (splitSubsetEquiv (insert k P) (eABC (a, x, c), r))
              (splitSubsetEquiv (insert k P) (eABC (a, y, c), r))) =
        ∑ p : (Bool × (C → Bool)) × ({j : Fin n // j ∉ insert k P} → Bool),
          ρ.m (splitSubsetEquiv (insert k P) (eABC (p.1.1, x, p.1.2), p.2))
              (splitSubsetEquiv (insert k P) (eABC (p.1.1, y, p.1.2), p.2)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hnest]
    refine Fintype.sum_equiv eKC _ _ fun acr => ?_
    have hpt (u : B → Bool) :
        splitSubsetEquiv (insert k P) (eABC (acr.1.1, u, acr.1.2), acr.2) =
          splitSubsetEquiv B (u, eKC acr) := by
      funext j
      by_cases h1 : j = k
      · subst h1
        have h1P : j ∈ insert j P := Finset.mem_insert_self j P
        simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h1P, hkB, ↓reduceDIte, eABC, eKC]
      · by_cases h2 : j ∈ B
        · have h2P : j ∈ insert k P := Finset.mem_insert_of_mem (hBP h2)
          simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h2P, h2, ↓reduceDIte, eABC, h1]
        · by_cases h3 : j ∈ P
          · have h3P : j ∈ insert k P := Finset.mem_insert_of_mem h3
            simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h3P, h2, ↓reduceDIte, eABC, eKC, h1, h3]
          · have h3nP : j ∉ insert k P := fun h => (Finset.mem_insert.mp h).elim h1 h3
            simp only [splitSubsetEquiv, Equiv.coe_fn_mk, h3nP, h2, ↓reduceDIte, eKC, h1, h3]
    rw [hpt x, hpt y]
  linarith [hssa, h123, h12, h23, h2]

/-- **Chain-rule conditional entropy lower bound for every subset `S : Finset (Fin n)`**. -/
theorem vNEntropy_marginal_ge_prefix_sum {n : ℕ} (ρ : MState (Reg n)) (S : Finset (Fin n)) :
    ∑ k ∈ S,
      (vNEntropy (marginalState ρ (Finset.univ.filter fun j : Fin n => j.val < k.val + 1)) -
       vNEntropy (marginalState ρ (Finset.univ.filter fun j : Fin n => j.val < k.val))) ≤
    vNEntropy (marginalState ρ S) := by
  let P : ℕ → Finset (Fin n) := fun m => Finset.univ.filter fun j : Fin n => j.val < m
  let T : ℕ → Finset (Fin n) := fun m => S.filter fun j : Fin n => j.val < m
  have hstep : ∀ m : ℕ, m ≤ n →
      ∑ k ∈ T m, (vNEntropy (marginalState ρ (P (k.val + 1))) - vNEntropy (marginalState ρ (P k.val))) ≤
        vNEntropy (marginalState ρ (T m)) := by
    intro m hm
    induction m with
    | zero =>
      have hT0 : T 0 = ∅ := by ext j; simp [T]
      rw [hT0, Finset.sum_empty]; exact vNEntropy_nonneg _
    | succ m ih =>
      let k₀ : Fin n := ⟨m, hm⟩
      have ih' := ih (Nat.le_of_succ_le hm)
      by_cases hk : k₀ ∈ S
      · have hTsucc : T (m + 1) = insert k₀ (T m) := by
          ext j; simp only [T, Finset.mem_filter, Finset.mem_insert, k₀, Fin.ext_iff]
          constructor
          · rintro ⟨hjS, hjm⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
            · exact Or.inr ⟨hjS, hlt⟩
            · exact Or.inl heq
          · rintro (h | ⟨hjS, hlt⟩)
            · have hjk : j = k₀ := Fin.ext h
              exact ⟨by rwa [hjk], by rw [h]; exact Nat.lt_succ_self m⟩
            · exact ⟨hjS, Nat.lt_succ_of_lt hlt⟩
        have hkNotTm : k₀ ∉ T m := by simp [T, k₀]
        have hPsucc : P (m + 1) = insert k₀ (P m) := by
          ext j; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀,
            Fin.ext_iff]
          exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
        have hkNotPm : k₀ ∉ P m := by simp [P, k₀]
        have hsub : T m ⊆ P m := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        have hssa := vNEntropy_marginal_submodular ρ k₀ (T m) (P m) hsub hkNotPm
        rw [hTsucc, Finset.sum_insert hkNotTm]; rw [← hPsucc] at hssa; linarith
      · have hTsucc : T (m + 1) = T m := by
          ext j; simp only [T, Finset.mem_filter]
          constructor
          · rintro ⟨hjS, hjm⟩
            refine ⟨hjS, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
            · exact hlt
            · exfalso; apply hk; convert hjS; exact Fin.ext heq.symm
          · rintro ⟨hjS, hlt⟩; exact ⟨hjS, Nat.lt_succ_of_lt hlt⟩
        rw [hTsucc]; exact ih'
  have hTn : T n = S := by ext j; simp [T]
  have h := hstep n le_rfl
  rw [hTn] at h
  exact h

/-- Convexity of `relEnt₂` over any finite convex combination of `n`-qubit states (from Peierls convexity
of `A ↦ Tr[A log A]`). -/
theorem relEnt₂_convex_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (ρs : ι → MState (Reg n)) (ρ : MState (Reg n))
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hM : ρ.M = ∑ i ∈ s, w i • (ρs i).M) :
    relEnt₂ ρ ≤ ∑ i ∈ s, w i * relEnt₂ (ρs i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold relEnt₂ qRelEntLog2
  simp_rw [umegakiRelEnt_uniform, mul_div_assoc', ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have hconv := neg_vNEntropy_convex_psd.map_sum_le
    (t := s) (w := w) (p := fun i => (ρs i).M) hw hsum (fun i _ => (ρs i).nonneg)
  rw [← hM] at hconv
  have hEq (τ : MState (Reg n)) :
      (τ.M.cfc (fun x : ℝ => x * Real.log x)).trace = -vNEntropy τ := by
    rw [vNEntropy_eq_trace_cfc]
    have : (fun x : ℝ => -(x * Real.log x)) = -(fun x : ℝ => x * Real.log x) := rfl
    rw [this, HermitianMat.cfc_neg, HermitianMat.trace_neg, neg_neg]
  simp only [smul_eq_mul, hEq] at hconv
  have hlin : ∑ i ∈ s, w i * ((n : ℝ) * Real.log 2 - vNEntropy (ρs i)) =
      (n : ℝ) * Real.log 2 + ∑ i ∈ s, w i * (-vNEntropy (ρs i)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, mul_neg,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hlin]
  linarith

/-- **Unconditional `n`-qubit Quantum Shearer Strong Data-Processing Inequality (MHW [105] Thm. 6.1, `c006`, `c012`)**:
For EVERY `n : ℕ`, EVERY (possibly arbitrarily entangled) `n`-qubit state `ρ : MState (Reg n)`,
and EVERY depolarizing probability `p ∈ [0, 1]`:
`D(𝒟_p^{⊗ n}(ρ) ‖ I/2ⁿ) ≤ (1 - p) · D(ρ ‖ I/2ⁿ)`. -/
theorem quantum_shearer_depolarizing_sdpi {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : MState (Reg n)) :
    relEnt₂ ((LocalPauliNoiseSpec.depolarizing n p hp0 hp1).toCPTPMap ρ) ≤
      (1 - p) * relEnt₂ ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D := LocalPauliNoiseSpec.depolarizing n p hp0 hp1
  set w : Finset (Fin n) → ℝ := fun S => (1 - p) ^ S.card * p ^ (n - S.card)
  have hw_nonneg : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), 0 ≤ w S := fun S _ =>
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hp0 _)
  have hw_sum : ∑ S : Finset (Fin n), w S = 1 := by
    have h := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n)))
      (fun k => (1 - p) ^ k * p ^ (n - k))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
    change ∑ S : Finset (Fin n), (1 - p) ^ S.card * p ^ (n - S.card) = 1
    rw [h]
    have hadd := add_pow (1 - p) p n
    rw [show (1 - p) + p = 1 by ring, one_pow] at hadd
    conv_rhs => rw [hadd]
    refine Finset.sum_congr rfl fun k _ => by simp only [nsmul_eq_mul]; ring
  have hconv := relEnt₂_convex_finset Finset.univ w (fun S => depolarizeCompl ρ S)
    (D.toCPTPMap ρ) hw_nonneg hw_sum (depolarizing_eq_sum_depolarizeCompl hp0 hp1 ρ)
  unfold relEnt₂ qRelEntLog2 at hconv ⊢
  simp_rw [umegakiRelEnt_depolarizeCompl] at hconv
  rw [umegakiRelEnt_uniform, umegakiRelEnt_uniform, ← mul_div_assoc]
  have hconv_nat :
      umegakiRelEnt (D.toCPTPMap ρ).M MState.uniform.M ≤
        ∑ S : Finset (Fin n), w S * ((S.card : ℝ) * Real.log 2 - vNEntropy (marginalState ρ S)) := by
    have h1 := mul_le_mul_of_nonneg_right hconv hlog2.le
    rw [div_mul_cancel₀ _ hlog2.ne'] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by field_simp [hlog2.ne']
  -- Marginal inclusion probability `∑_{S ∋ k} w S = 1 - p`.
  have hmarg_prob (k : Fin n) :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ∈ S), w S = 1 - p := by
    let sk : Finset (Fin n) := Finset.univ.erase k
    have hcard_sk : sk.card = n - 1 := by simp [sk, Finset.card_erase_of_mem]
    have hbij :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ∈ S), w S =
        (1 - p) * ∑ T ∈ sk.powerset, (1 - p) ^ T.card * p ^ (sk.card - T.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase k) ?_ ?_ ?_ ?_
      · intro S _; rw [Finset.mem_powerset]; intro j hj
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
      · intro T hT
        have hkT : k ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        exact ⟨insert k T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self k T⟩,
          Finset.erase_insert hkT⟩
      · intro S hS
        have hc1 : S.card = (S.erase k).card + 1 := (Finset.card_erase_add_one (Finset.mem_filter.mp hS).2).symm
        have hc2 : n - S.card = sk.card - (S.erase k).card := by
          have hle : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) k.isLt; omega
        dsimp [w]; rw [hc2, hc1, pow_succ']; ring
    rw [hbij]
    have hbinom : ∑ T ∈ sk.powerset, (1 - p) ^ T.card * p ^ (sk.card - T.card) = 1 := by
      rw [Finset.sum_powerset_apply_card (x := sk) (fun m => (1 - p) ^ m * p ^ (sk.card - m))]
      have hadd := add_pow (1 - p) p sk.card
      rw [show (1 - p) + p = 1 by ring, one_pow] at hadd
      conv_rhs => rw [hadd]
      refine Finset.sum_congr rfl fun m _ => by simp only [nsmul_eq_mul]; ring
    rw [hbinom, mul_one]
  have hmean_card : ∑ S : Finset (Fin n), w S * (S.card : ℝ) = (1 - p) * (n : ℝ) := by
    have h1 : ∀ S : Finset (Fin n), w S * (S.card : ℝ) = ∑ _k ∈ S, w S := fun S => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h1]
    have hswap :
        ∑ S : Finset (Fin n), ∑ _k ∈ S, w S =
          ∑ k : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ∈ S), w S := by
      calc ∑ S : Finset (Fin n), ∑ _k ∈ S, w S
          = ∑ S : Finset (Fin n), ∑ k : Fin n, if k ∈ S then w S else 0 := by
              refine Finset.sum_congr rfl fun S _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ k : Fin n, ∑ S : Finset (Fin n), if k ∈ S then w S else 0 := Finset.sum_comm
        _ = ∑ k : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ∈ S), w S := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
    rw [hswap]; simp_rw [hmarg_prob]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hshearer : (1 - p) * vNEntropy ρ ≤ ∑ S : Finset (Fin n), w S * vNEntropy (marginalState ρ S) := by
    let P : ℕ → Finset (Fin n) := fun m => Finset.univ.filter fun j : Fin n => j.val < m
    let Δ : Fin n → ℝ := fun k =>
      vNEntropy (marginalState ρ (P (k.val + 1))) - vNEntropy (marginalState ρ (P k.val))
    have htele : ∑ k : Fin n, Δ k = vNEntropy ρ := by
      have hrec : ∀ m : ℕ, m ≤ n → ∑ k ∈ P m, Δ k = vNEntropy (marginalState ρ (P m)) := by
        intro m hm
        induction m with
        | zero =>
          have hP0 : P 0 = ∅ := by ext j; simp [P]
          rw [hP0, Finset.sum_empty]
          let _ : Unique ((∅ : Finset (Fin n)) → Bool) :=
            ⟨⟨fun j => False.elim (Finset.notMem_empty _ j.2)⟩,
              fun f => funext fun j => False.elim (Finset.notMem_empty _ j.2)⟩
          exact (vNEntropy_unit_zero _).symm
        | succ m ih =>
          let k₀ : Fin n := ⟨m, hm⟩
          have hPsucc : P (m + 1) = insert k₀ (P m) := by
            ext j; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀,
              Fin.ext_iff]
            exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
          have hkNot : k₀ ∉ P m := by simp [P, k₀]
          conv_lhs => rw [hPsucc]
          rw [Finset.sum_insert hkNot, ih (Nat.le_of_succ_le hm)]
          dsimp [Δ, k₀]; ring
      have hPn : P n = Finset.univ := by ext j; simp [P]
      have hfull : vNEntropy (marginalState ρ Finset.univ) = vNEntropy ρ := by
        let eAll : (Finset.univ → Bool) ≃ Reg n :=
          { toFun := fun f j => f ⟨j, Finset.mem_univ j⟩
            invFun := fun f j => f j.1
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← vNEntropy_relabel ρ eAll]
        congr 1; apply MState.ext; apply Subtype.ext
        change (marginalState ρ Finset.univ).M.mat = (ρ.relabel eAll).M.mat
        ext x y
        change (∑ r : {j : Fin n // j ∉ (Finset.univ : Finset (Fin n))} → Bool,
          ρ.m (splitSubsetEquiv Finset.univ (x, r)) (splitSubsetEquiv Finset.univ (y, r))) =
          ρ.m (eAll x) (eAll y)
        let _ : Unique ({j : Fin n // j ∉ (Finset.univ : Finset (Fin n))} → Bool) :=
          ⟨⟨fun j => False.elim (j.2 (Finset.mem_univ j.1))⟩,
            fun f => funext fun j => False.elim (j.2 (Finset.mem_univ j.1))⟩
        rw [Fintype.sum_unique]
        congr 1 <;> funext j <;> simp [splitSubsetEquiv, eAll]
      have h := hrec n le_rfl
      rw [hPn, hfull] at h
      exact h
    calc (1 - p) * vNEntropy ρ
        = ∑ k : Fin n, (1 - p) * Δ k := by rw [← Finset.mul_sum, htele]
      _ = ∑ k : Fin n,
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ∈ S), w S) * Δ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [hmarg_prob k]
      _ = ∑ S : Finset (Fin n), w S * ∑ k ∈ S, Δ k := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            calc ∑ k : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ∈ S), w S * Δ k
                = ∑ k : Fin n, ∑ S : Finset (Fin n), if k ∈ S then w S * Δ k else 0 := by
                    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
              _ = ∑ S : Finset (Fin n), ∑ k : Fin n, if k ∈ S then w S * Δ k else 0 := Finset.sum_comm
              _ = ∑ S : Finset (Fin n), ∑ k ∈ S, w S * Δ k := by
                    refine Finset.sum_congr rfl fun S _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ S : Finset (Fin n), w S * vNEntropy (marginalState ρ S) :=
            Finset.sum_le_sum fun S _ =>
              mul_le_mul_of_nonneg_left (vNEntropy_marginal_ge_prefix_sum ρ S)
                (hw_nonneg S (Finset.mem_univ S))
  have hexpand :
      ∑ S : Finset (Fin n), w S * ((S.card : ℝ) * Real.log 2 - vNEntropy (marginalState ρ S)) =
        (∑ S : Finset (Fin n), w S * (S.card : ℝ)) * Real.log 2 -
          ∑ S : Finset (Fin n), w S * vNEntropy (marginalState ρ S) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hexpand, hmean_card, umegakiRelEnt_uniform] at hconv_nat
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  linarith [hconv_nat, hshearer]

/-- Data processing of `relEnt₂` under ANY local Pauli channel `ν` (proved directly from convexity
of `relEnt₂` on its Pauli unitary-conjugation mixture). -/
theorem relEnt₂_localPauli_le {n : ℕ} (ν : LocalPauliNoiseSpec n) (ρ : MState (Reg n)) :
    relEnt₂ (ν.toCPTPMap ρ) ≤ relEnt₂ ρ := by
  have h := relEnt₂_convex_finset Finset.univ ν.wordProb
    (fun u => ρ.uConj ⟨pauliWord u, word_unitary u⟩) (ν.toCPTPMap ρ)
    (fun u _ => ν.wordProb_nonneg u) ν.sum_wordProb (ν.toCPTPMap_M_eq_sum_uConj ρ)
  refine h.trans (le_of_eq ?_)
  simp_rw [relEnt₂_uConj, ← Finset.sum_mul, ν.sum_wordProb, one_mul]

/-- **Unconditional `n`-qubit SDPI for ANY strictly-positive tensor local Pauli channel (`c012`)**:
If every site Pauli probability satisfies `p(j, a) ≥ pMin ≥ 0` with `4 pMin ≤ 1`, then factoring
`ν = ν_res ∘ 𝒟_{4 pMin}^{⊗ n}` yields:
`D(ν(ρ) ‖ I/2ⁿ) ≤ (1 - 4 pMin) · D(ρ ‖ I/2ⁿ)` for ALL entangled `n`-qubit states `ρ`! -/
theorem localPauli_sdpi_of_minProb {n : ℕ} (ν : LocalPauliNoiseSpec n)
    {pMin : ℝ} (hmin : ∀ j a, pMin ≤ ν.p j a) (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (ρ : MState (Reg n)) :
    relEnt₂ (ν.toCPTPMap ρ) ≤ (1 - 4 * pMin) * relEnt₂ ρ := by
  rcases hdep.eq_or_lt with h1 | hlt
  · have hp_eq : ∀ j a, ν.p j a = 1 / 4 := by
      intro j a
      have hge : ∀ b : Fin 4, 1 / 4 ≤ ν.p j b := fun b => by linarith [hmin j b]
      have hsum := ν.sum_one j; rw [Fin.sum_univ_four] at hsum
      fin_cases a <;> dsimp <;> linarith [hge 0, hge 1, hge 2, hge 3]
    have hEq : ν.toCPTPMap ρ =
        (LocalPauliNoiseSpec.depolarizing n 1 (by norm_num) le_rfl).toCPTPMap ρ := by
      apply MState.ext_m; rw [ν.toCPTPMap_apply_m, LocalPauliNoiseSpec.toCPTPMap_apply_m]
      apply eq_of_pauliCoefficient_eq; intro w
      rw [pauliCoefficient_tensorPauliChannel, pauliCoefficient_tensorPauliChannel]; congr 2
      unfold pauliChannelEigenvalue; refine Finset.prod_congr rfl fun j _ => ?_
      have hqX : ν.qX j = 0 := by simp [LocalPauliNoiseSpec.qX, hp_eq]
      have hqY : ν.qY j = 0 := by simp [LocalPauliNoiseSpec.qY, hp_eq]
      have hqZ : ν.qZ j = 0 := by simp [LocalPauliNoiseSpec.qZ, hp_eq]
      unfold pauliSiteRate
      split_ifs <;> simp [hqX, hqY, hqZ, LocalPauliNoiseSpec.depolarizing_qX,
        LocalPauliNoiseSpec.depolarizing_qY, LocalPauliNoiseSpec.depolarizing_qZ]
    rw [hEq, h1, sub_self, zero_mul]
    simpa using quantum_shearer_depolarizing_sdpi (n := n) (p := 1) (by norm_num) le_rfl ρ
  · let dep := 4 * pMin
    let qHat := 1 - dep
    have hqHat : 0 < qHat := by dsimp [qHat, dep]; linarith
    let νRes : LocalPauliNoiseSpec n :=
      { p := fun j a => (ν.p j a - dep / 4) / qHat
        nonneg := fun j a => (pauli_mixture_depolarizing_factorization (ν.p j) (ν.sum_one j)
          (hmin j) hmin0 hlt).2.1 a
        sum_one := fun j => (pauli_mixture_depolarizing_factorization (ν.p j) (ν.sum_one j)
          (hmin j) hmin0 hlt).2.2.1 }
    let D := LocalPauliNoiseSpec.depolarizing n dep (by dsimp [dep]; linarith) hlt.le
    have hfactor : ν.toCPTPMap ρ = νRes.toCPTPMap (D.toCPTPMap ρ) := by
      apply MState.ext_m
      rw [ν.toCPTPMap_apply_m, νRes.toCPTPMap_apply_m, D.toCPTPMap_apply_m]
      apply eq_of_pauliCoefficient_eq; intro w
      rw [pauliCoefficient_tensorPauliChannel, pauliCoefficient_tensorPauliChannel,
        pauliCoefficient_tensorPauliChannel, ← mul_assoc]
      congr 1; rw [← Complex.ofReal_mul]; congr 1
      unfold pauliChannelEigenvalue; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hqX : νRes.qX j * qHat = ν.qX j := by
        unfold LocalPauliNoiseSpec.qX; simp only [νRes, qHat, dep]; field_simp [hqHat.ne']; ring
      have hqY : νRes.qY j * qHat = ν.qY j := by
        unfold LocalPauliNoiseSpec.qY; simp only [νRes, qHat, dep]; field_simp [hqHat.ne']; ring
      have hqZ : νRes.qZ j * qHat = ν.qZ j := by
        unfold LocalPauliNoiseSpec.qZ; simp only [νRes, qHat, dep]; field_simp [hqHat.ne']; ring
      unfold pauliSiteRate; split_ifs
      · ring
      · rw [LocalPauliNoiseSpec.depolarizing_qX]; exact hqX.symm
      · rw [LocalPauliNoiseSpec.depolarizing_qY]; exact hqY.symm
      · rw [LocalPauliNoiseSpec.depolarizing_qZ]; exact hqZ.symm
    rw [hfactor]
    exact (relEnt₂_localPauli_le νRes (D.toCPTPMap ρ)).trans
      (quantum_shearer_depolarizing_sdpi (by linarith) hlt.le ρ)

/-! ## Section 4: Product-state exact contractions (`c006`, `c007`) and unconditional end-to-end circuit bounds (`c008`, `c010`–`c014`, `c016`, `c021`) -/

/-- Equivalence splitting `Reg (n + 1)` into the head qubit `Reg 1` and tail register `Reg n`. -/
def regSuccEquiv (n : ℕ) : Reg (n + 1) ≃ Reg 1 × Reg n where
  toFun f := (fun _ => f 0, fun j => f j.succ)
  invFun p := Fin.cases (p.1 0) p.2
  left_inv f := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i; simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext j
    · fin_cases j; simp
    · simp

/-- `n`-qubit product state `⨂_{j : Fin n} ρs j` built by iterated Kronecker product. -/
noncomputable def productMState : {n : ℕ} → (Fin n → MState (Reg 1)) → MState (Reg n)
  | 0, _ => MState.uniform (d := Reg 0)
  | n + 1, ρs => (ρs 0 ⊗ᴹ productMState (fun j => ρs j.succ)).relabel (regSuccEquiv n)

/-- Pauli coefficients of a product state factor across sites:
`pauliCoefficient (productMState ρs).m w = ∏ j, pauliCoefficient (ρs j).m (fun _ => w j)`. -/
theorem pauliCoefficient_productMState {n : ℕ} (ρs : Fin n → MState (Reg 1))
    (w : Fin n → Fin 4) :
    pauliCoefficient (productMState ρs).m w =
      ∏ j : Fin n, pauliCoefficient (ρs j).m (fun _ => w j) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hw : w = 0 := funext fun j => Fin.elim0 j
    subst hw
    rw [pauliCoefficient_zero, (productMState ρs).tr']
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih (fun j => ρs j.succ) (fun j => w j.succ)]
    unfold pauliCoefficient
    have hpow : (1 / 2 : ℂ) ^ (n + 1) = (1 / 2 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ n := by
      rw [pow_succ', pow_one]
    rw [hpow]
    have htr :
        Matrix.trace (pauliWord w * (productMState ρs).m) =
          Matrix.trace (pauliWord (fun _ : Fin 1 => w 0) * (ρs 0).m) *
            Matrix.trace (pauliWord (fun j : Fin n => w j.succ) *
              (productMState (fun j => ρs j.succ)).m) := by
      set e := regSuccEquiv n
      set σ := productMState (fun j => ρs j.succ)
      have hP (x y : Reg (n + 1)) :
          pauliWord w x y =
            pauliWord (fun _ : Fin 1 => w 0) (e x).1 (e y).1 *
              pauliWord (fun j : Fin n => w j.succ) (e x).2 (e y).2 := by
        unfold pauliWord
        rw [Fin.prod_univ_succ, Fin.prod_univ_one]
        rfl
      have hM (x y : Reg (n + 1)) :
          (productMState ρs).m x y = (ρs 0).m (e x).1 (e y).1 * σ.m (e x).2 (e y).2 := by
        change ((ρs 0 ⊗ᴹ σ).relabel e).m x y = _
        simp only [MState.m, MState.relabel, HermitianMat.mat_reindex, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, MState.prod, HermitianMat.kronecker_mat,
          Matrix.kroneckerMap_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      calc ∑ x : Reg (n + 1), ∑ y : Reg (n + 1), pauliWord w x y * (productMState ρs).m y x
          = ∑ x : Reg (n + 1), ∑ y : Reg (n + 1),
              (pauliWord (fun _ : Fin 1 => w 0) (e x).1 (e y).1 * (ρs 0).m (e y).1 (e x).1) *
              (pauliWord (fun j : Fin n => w j.succ) (e x).2 (e y).2 * σ.m (e y).2 (e x).2) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [hP x y, hM y x]; ring
        _ = ∑ a : Reg 1 × Reg n, ∑ b : Reg 1 × Reg n,
              (pauliWord (fun _ : Fin 1 => w 0) a.1 b.1 * (ρs 0).m b.1 a.1) *
              (pauliWord (fun j : Fin n => w j.succ) a.2 b.2 * σ.m b.2 a.2) := by
            refine Fintype.sum_equiv e _ _ fun x =>
              Fintype.sum_equiv e _ _ fun y => rfl
        _ = (∑ x₁ : Reg 1, ∑ y₁ : Reg 1,
              pauliWord (fun _ : Fin 1 => w 0) x₁ y₁ * (ρs 0).m y₁ x₁) *
            (∑ x₂ : Reg n, ∑ y₂ : Reg n,
              pauliWord (fun j : Fin n => w j.succ) x₂ y₂ * σ.m y₂ x₂) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
    rw [htr]; ring

/-- Purity of a product state factors: `Tr((⨂_j ρ_j)²) = ∏_j Tr(ρ_j²)`. -/
theorem purity_productMState {n : ℕ} (ρs : Fin n → MState (Reg 1)) :
    ((productMState ρs).m * (productMState ρs).m).trace.re =
      ∏ j : Fin n, ((ρs j).m * (ρs j).m).trace.re := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ hpow
  rw [purity_eq_pauli_sum]
  have hprod :
      (2 : ℝ) ^ n * ∏ j : Fin n, ((ρs j).m * (ρs j).m).trace.re =
        ∏ j : Fin n, ((2 : ℝ) ^ 1 * ((ρs j).m * (ρs j).m).trace.re) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  rw [hprod]
  simp_rw [purity_eq_pauli_sum, pow_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hre (j : Fin n) (a : Fin 4) :
      (pauliCoefficient (ρs j).m (fun _ => a)).im = 0 := by
    have hstar : star (pauliCoefficient (ρs j).m (fun _ => a)) =
        pauliCoefficient (ρs j).m (fun _ => a) := by
      unfold pauliCoefficient
      rw [star_mul, star_pow, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        (ρs j).Hermitian.eq, word_adjoint, Matrix.trace_mul_comm]
      have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [hhalf, mul_comm]
    have hconj := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at hconj
    linarith
  have hcoeff_re (w : Fin n → Fin 4) :
      (pauliCoefficient (productMState ρs).m w).re =
        ∏ j : Fin n, (pauliCoefficient (ρs j).m (fun _ => w j)).re := by
    rw [pauliCoefficient_productMState]
    have hcast :
        ∏ j : Fin n, pauliCoefficient (ρs j).m (fun _ => w j) =
          ((∏ j : Fin n, (pauliCoefficient (ρs j).m (fun _ => w j)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact Complex.ext rfl (by simp [hre j (w j)])
    rw [hcast, Complex.ofReal_re]
  simp_rw [hcoeff_re, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j (a : Fin 4) => (pauliCoefficient (ρs j).m (fun _ => a)).re ^ 2)]
  refine Finset.prod_congr rfl fun j _ => ?_
  let e1 : (Fin 1 → Fin 4) ≃ Fin 4 :=
    { toFun := fun f => f 0
      invFun := fun a _ => a
      left_inv := fun f => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  exact (Fintype.sum_equiv e1 _ _ fun w => by
    have hw : (fun _ : Fin 1 => w 0) = w := funext fun i => by fin_cases i; rfl
    change (pauliCoefficient (ρs j).m w).re ^ 2 = (pauliCoefficient (ρs j).m (fun _ => w 0)).re ^ 2
    rw [hw]).symm

/-- Additivity of `sandwichedD2` on product states: `D₂(⨂_j ρ_j ‖ I/2ⁿ) = ∑_j D₂(ρ_j ‖ I/2)`. -/
theorem sandwichedD2_productMState {n : ℕ} (ρs : Fin n → MState (Reg 1)) :
    sandwichedD2 (productMState ρs) = ∑ j : Fin n, sandwichedD2 (ρs j) := by
  unfold sandwichedD2
  rw [purity_productMState]
  have hmul :
      (2 : ℝ) ^ n * ∏ j : Fin n, ((ρs j).m * (ρs j).m).trace.re =
        ∏ j : Fin n, ((2 : ℝ) ^ 1 * ((ρs j).m * (ρs j).m).trace.re) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  rw [hmul]
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (2 : ℝ) ^ 1 * ((ρs j).m * (ρs j).m).trace.re ≠ 0 := fun j _ => by
    have hb := (purity_bounds (ρs j)).1
    norm_num at hb ⊢; linarith
  exact Real.logb_prod (b := 2) Finset.univ _ hne

/-- Additivity of `relEnt₂` on product states: `D(⨂_j ρ_j ‖ I/2ⁿ) = ∑_j D(ρ_j ‖ I/2)`. -/
theorem relEnt₂_productMState {n : ℕ} (ρs : Fin n → MState (Reg 1)) :
    relEnt₂ (productMState ρs) = ∑ j : Fin n, relEnt₂ (ρs j) := by
  unfold relEnt₂ qRelEntLog2
  simp_rw [umegakiRelEnt_uniform]
  have hvN : vNEntropy (productMState ρs) = ∑ j : Fin n, vNEntropy (ρs j) := by
    induction n with
    | zero =>
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact vNEntropy_unit_zero _
    | succ n ih =>
      rw [Fin.sum_univ_succ, ← ih (fun j => ρs j.succ)]
      change vNEntropy ((ρs 0 ⊗ᴹ productMState (fun j => ρs j.succ)).relabel (regSuccEquiv n)) = _
      rw [vNEntropy_relabel, vNEntropy_prod]
  rw [hvN, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]

/-- Extract the single-qubit local Pauli noise specification at site `j`. -/
def LocalPauliNoiseSpec.siteSpec {n : ℕ} (ν : LocalPauliNoiseSpec n) (j : Fin n) :
    LocalPauliNoiseSpec 1 where
  p _ a := ν.p j a
  nonneg _ a := ν.nonneg j a
  sum_one _ := ν.sum_one j

/-- A tensor local Pauli channel maps a product state componentwise. -/
theorem localPauli_apply_productMState {n : ℕ} (ν : LocalPauliNoiseSpec n)
    (ρs : Fin n → MState (Reg 1)) :
    ν.toCPTPMap (productMState ρs) =
      productMState (fun j => (ν.siteSpec j).toCPTPMap (ρs j)) := by
  apply MState.ext_m
  apply eq_of_pauliCoefficient_eq
  intro w
  rw [ν.toCPTPMap_apply_m, pauliCoefficient_tensorPauliChannel, pauliCoefficient_productMState,
    pauliCoefficient_productMState]
  have heig :
      (pauliChannelEigenvalue ν.qX ν.qY ν.qZ w : ℂ) =
        ∏ j : Fin n,
          (pauliChannelEigenvalue (ν.siteSpec j).qX (ν.siteSpec j).qY (ν.siteSpec j).qZ
            (fun _ => w j) : ℂ) := by
    rw [← Complex.ofReal_prod]
    congr 1
    unfold pauliChannelEigenvalue
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_one]
    unfold pauliSiteRate LocalPauliNoiseSpec.siteSpec LocalPauliNoiseSpec.qX
      LocalPauliNoiseSpec.qY LocalPauliNoiseSpec.qZ
    rfl
  rw [heig, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [(ν.siteSpec j).toCPTPMap_apply_m, pauliCoefficient_tensorPauliChannel]

/-- **Unconditional multi-qubit product-state Supplementary Lemma 6 (`c007`)**:
For every `n`-qubit product state `ρ = ⨂_j ρ_j` and every local Pauli channel `ν` with
`|q_X(j)|, |q_Y(j)|, |q_Z(j)| ≤ q ∈ (0, 1]`,
`D₂(ν(ρ) ‖ I/2ⁿ) ≤ q^(2c) D₂(ρ ‖ I/2ⁿ)` with exact exponent `c = 1 / (2 ln 2)`. -/
theorem suppLemma6_product_sandwichedD2_contraction {n : ℕ}
    (ν : LocalPauliNoiseSpec n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hX : ∀ j, |ν.qX j| ≤ q) (hY : ∀ j, |ν.qY j| ≤ q) (hZ : ∀ j, |ν.qZ j| ≤ q)
    (ρs : Fin n → MState (Reg 1)) :
    sandwichedD2 (ν.toCPTPMap (productMState ρs)) ≤
      q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 (productMState ρs) := by
  rw [localPauli_apply_productMState, sandwichedD2_productMState, sandwichedD2_productMState,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact suppLemma6_qubit_sandwichedD2_contraction (ν.siteSpec j) hq0 hq1
    (fun _ => hX j) (fun _ => hY j) (fun _ => hZ j) (ρs j)

/-- **Unconditional multi-qubit product-state Supplementary Lemma 5 (`c006`)**:
For every `n`-qubit product state `ρ = ⨂_j ρ_j` and every depolarizing probability `p ∈ [0, 1]`,
`D(𝒟_p^{⊗ n}(ρ) ‖ I/2ⁿ) ≤ (1 - p)² D(ρ ‖ I/2ⁿ)`. -/
theorem suppLemma5_product_depolarizing_sq_contraction {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρs : Fin n → MState (Reg 1)) :
    relEnt₂ ((LocalPauliNoiseSpec.depolarizing n p hp0 hp1).toCPTPMap (productMState ρs)) ≤
      (1 - p) ^ 2 * relEnt₂ (productMState ρs) := by
  rw [localPauli_apply_productMState, relEnt₂_productMState, relEnt₂_productMState, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsite : (LocalPauliNoiseSpec.depolarizing n p hp0 hp1).siteSpec j =
      LocalPauliNoiseSpec.depolarizing 1 p hp0 hp1 := rfl
  rw [hsite]
  exact suppLemma5_qubit_depolarizing_sq_contraction hp0 hp1 (ρs j)

/-! ### Unconditional `NoisyCircuit n L` entropy and trace-norm decay (`c006`, `c008`, `c012`) -/

/-- Elementary identity `√(r ^ L) = r ^ (L / 2)` for `r ≥ 0` and `L : ℕ`. -/
private theorem sqrt_pow_eq_rpow_half {r : ℝ} (hr : 0 ≤ r) (L : ℕ) :
    Real.sqrt (r ^ L) = r ^ ((L : ℝ) / 2) := by
  rcases hr.eq_or_lt with rfl | hpos
  · cases L with
    | zero => simp
    | succ k =>
      have hne : ((k + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
      rw [zero_pow (Nat.succ_ne_zero k), Real.sqrt_zero, Real.zero_rpow hne]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1; ring

/-- **Unconditional `NoisyCircuit` relative-entropy decay (`c006`, `c012`)**:
After `k` unitary layers and `k + 1` local Pauli noise layers with weight floor `pMin`
(`4 pMin ≤ 1`), `D(ρ_k ‖ I/2ⁿ) ≤ (1 - 4 pMin)^(k + 1) D(ρ₀ ‖ I/2ⁿ) ≤ (1 - 4 pMin)^(k + 1) n`
for EVERY entangled `n`-qubit input state `ρ₀` and EVERY parameter assignment `θ`. -/
theorem noisyCircuit_relEnt₂_stateAfter_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    {pMin : ℝ} (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ L),
      relEnt₂ (C.stateAfter θ ρ₀ k hk) ≤ (1 - 4 * pMin) ^ (k + 1) * relEnt₂ ρ₀ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [NoisyCircuit.stateAfter, zero_add, pow_one]
    exact localPauli_sdpi_of_minProb (C.noise 0) (hmin 0) hmin0 hdep ρ₀
  | succ k ih =>
    intro hk
    have hstep := localPauli_sdpi_of_minProb (C.noise ⟨k + 1, Nat.succ_lt_succ hk⟩)
      (hmin ⟨k + 1, Nat.succ_lt_succ hk⟩) hmin0 hdep
      ((C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).uConj
        (evalAnsatzLayer (C.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)))
    rw [relEnt₂_uConj] at hstep
    have hih := ih (Nat.le_of_succ_le hk)
    calc relEnt₂ (C.stateAfter θ ρ₀ (k + 1) hk)
        ≤ (1 - 4 * pMin) * relEnt₂ (C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)) := hstep
      _ ≤ (1 - 4 * pMin) * ((1 - 4 * pMin) ^ (k + 1) * relEnt₂ ρ₀) :=
          mul_le_mul_of_nonneg_left hih (by linarith)
      _ = (1 - 4 * pMin) ^ (k + 2) * relEnt₂ ρ₀ := by rw [pow_succ']; ring

/-- Unconditional pre-final relative-entropy decay after `L` noise layers:
`D(preFinalState θ ρ₀ ‖ I/2ⁿ) ≤ (1 - 4 pMin)^L · n`. -/
theorem noisyCircuit_relEnt₂_preFinal_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    {pMin : ℝ} (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1) :
    relEnt₂ (C.preFinalState θ ρ₀) ≤ (1 - 4 * pMin) ^ L * (n : ℝ) := by
  have hbound : relEnt₂ (C.preFinalState θ ρ₀) ≤ (1 - 4 * pMin) ^ L * relEnt₂ ρ₀ := by
    cases L with
    | zero => simp [NoisyCircuit.preFinalState]
    | succ L' =>
      change relEnt₂ ((C.stateAfter θ ρ₀ L' (Nat.le_succ L')).uConj _) ≤ _
      rw [relEnt₂_uConj]
      exact noisyCircuit_relEnt₂_stateAfter_unconditional C θ ρ₀ hmin hmin0 hdep L' (Nat.le_succ L')
  exact hbound.trans (mul_le_mul_of_nonneg_left (relEnt₂_le_n ρ₀) (pow_nonneg (by linarith) L))

/-- **Unconditional trace-norm decay (Supplementary Lemma 7 analog via Quantum Shearer SDPI, `c008`, `c012`)**:
For EVERY `n`-qubit `NoisyCircuit n L` with local Pauli weight floor `pMin` (`4 pMin ≤ 1`),
`‖preFinalState θ ρ₀ - I/2ⁿ‖₁ ≤ √(2 ln 2 · n) · (1 - 4 pMin)^(L / 2)`. -/
theorem noisyCircuit_traceNorm_preFinal_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    {pMin : ℝ} (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1) :
    ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m).traceNorm ≤
      Real.sqrt (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ ((L : ℝ) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpinsker := suppLemma2_quantum_pinsker_uniform (C.preFinalState θ ρ₀)
  have hrel := noisyCircuit_relEnt₂_preFinal_unconditional C θ ρ₀ hmin hmin0 hdep
  have hsq :
      ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m).traceNorm ^ 2 ≤
        (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ L := by
    calc ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m).traceNorm ^ 2
        ≤ (2 * Real.log 2) * relEnt₂ (C.preFinalState θ ρ₀) := hpinsker
      _ ≤ (2 * Real.log 2) * ((1 - 4 * pMin) ^ L * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrel (by linarith)
      _ = (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ L := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Matrix.traceNorm_nonneg _), Real.sqrt_mul (by positivity),
    sqrt_pow_eq_rpow_half (by linarith) L] at hsqrt
  exact hsqrt

/-- Cauchy–Schwarz bound relating trace norm and Hilbert–Schmidt norm on Hermitian `n`-qubit matrices:
`‖A‖₁ ≤ √(2ⁿ · ‖A‖_HS²)`. -/
theorem traceNorm_le_sqrt_dim_mul_hsNormSq {n : ℕ}
    {A : Matrix (Reg n) (Reg n) ℂ} (hA : A.IsHermitian) :
    A.traceNorm ≤ Real.sqrt ((2 : ℝ) ^ n * hsNormSq A) := by
  have htr_norm : A.traceNorm = ∑ i : Reg n, |hA.eigenvalues i| := by
    have hspec := hA.spectral_theorem
    set U := hA.eigenvectorUnitary
    have hdiag : A = U.val * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
    rw [Matrix.traceNorm_eq_sum_singularValues]
    have hA2 : A * Aᴴ = U.val * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
      rw [hA.eq]; conv_lhs => rw [hdiag]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.valᴴ U.val, show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext i; simp [sq, Complex.ofReal_mul]
    set X : HermitianMat (Reg n) ℂ := ⟨A * Aᴴ, Matrix.isHermitian_mul_conjTranspose_self A⟩
    set D : HermitianMat (Reg n) ℂ := HermitianMat.diagonal ℂ (fun i => hA.eigenvalues i ^ 2)
    have hXD : X = D.conj U.val := by
      apply Subtype.ext; change A * Aᴴ = (D.conj U.val).mat; exact hA2
    have hsum_sv : ∑ i : Reg n, singularValues A i = (X.cfc Real.sqrt).trace := by
      rw [HermitianMat.trace_cfc_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold singularValues
      have heig_eq :
          (Matrix.isHermitian_mul_conjTranspose_self Aᴴ).eigenvalues i = X.H.eigenvalues i := by
        have hM : Aᴴ * (Aᴴ)ᴴ = A * Aᴴ := by simp [hA.eq]
        congr! 1
      rw [heig_eq]
    rw [hsum_sv, hXD, HermitianMat.trace_cfc_conj_unitary D Real.sqrt U,
      HermitianMat.cfc_diagonal]
    simp only [HermitianMat.trace_eq_re_trace, HermitianMat.diagonal_mat, Matrix.trace_diagonal,
      Function.comp_apply]
    rw [RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Real.sqrt_sq_eq_abs]
  have hhs : hsNormSq A = ∑ i : Reg n, hA.eigenvalues i ^ 2 := by
    have hspec := hA.spectral_theorem
    set U := hA.eigenvectorUnitary
    have hdiag : A = U.val * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
    unfold hsNormSq
    rw [hA.eq]; conv_lhs => rw [hdiag]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc U.val, Matrix.trace_mul_cycle,
      show U.valᴴ * U.val = 1 from U.2.1, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Reg n))
    (fun _ => (1 : ℝ)) (fun i => |hA.eigenvalues i|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have hcard : (Fintype.card (Reg n) : ℝ) = (2 : ℝ) ^ n := by simp [Reg]
  rw [hcard, ← htr_norm, ← hhs] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq (Matrix.traceNorm_nonneg A)] at hsqrt

/-- Unconditional Hilbert–Schmidt trace-norm decay on `NoisyCircuit n L` requiring ONLY the
uniform Pauli contraction bound `|q_X|, |q_Y|, |q_Z| ≤ q ∈ [0, 1]` (works even when `pMin = 0`):
`‖preFinalState θ ρ₀ - I/2ⁿ‖₁ ≤ 2^(n / 2) · q^L`. -/
theorem noisyCircuit_traceNorm_preFinal_hs_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qX j| ≤ q)
    (hY : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qY j| ≤ q)
    (hZ : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qZ j| ≤ q) :
    ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m).traceNorm ≤
      Real.sqrt ((2 : ℝ) ^ n) * q ^ L := by
  have hunif_m : (MState.uniform (d := Reg n)).m =
      ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) = (1 / 2 : ℂ) ^ n
      simp [ProbDistribution.uniform, hcard]
    · rfl
  have hdiff_herm (τ : MState (Reg n)) :
      (τ.m - (MState.uniform (d := Reg n)).m).IsHermitian :=
    τ.Hermitian.sub MState.uniform.Hermitian
  have hdiff_tr (τ : MState (Reg n)) :
      (τ.m - (MState.uniform (d := Reg n)).m).trace = 0 := by
    rw [Matrix.trace_sub, τ.tr', MState.uniform.tr', sub_self]
  have hstep_noise (l : Fin (L + 1)) (τ : MState (Reg n)) :
      hsNormSq (((C.noise l).toCPTPMap τ).m - MState.uniform.m) ≤
        q ^ 2 * hsNormSq (τ.m - MState.uniform.m) := by
    have hlin : ((C.noise l).toCPTPMap τ).m - (MState.uniform (d := Reg n)).m =
        tensorPauliChannel (C.noise l).qX (C.noise l).qY (C.noise l).qZ
          (τ.m - MState.uniform.m) := by
      have h1 := (C.noise l).toCPTPMap_apply_m τ
      have h2 : (MState.uniform (d := Reg n)).m =
          tensorPauliChannel (C.noise l).qX (C.noise l).qY (C.noise l).qZ
            (MState.uniform (d := Reg n)).m := by
        rw [← (C.noise l).toCPTPMap_apply_m, (C.noise l).toCPTPMap_uniform]
      rw [h1]; conv_lhs => rw [h2]
      unfold tensorPauliChannel
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← sub_smul]
      congr 1; unfold pauliCoefficient
      rw [Matrix.mul_sub, Matrix.trace_sub]; ring
    rw [hlin]
    exact tensorPauliChannel_traceless_hsNormSq_le (C.noise l).qX (C.noise l).qY (C.noise l).qZ
      hq0 hq1 (hX l) (hY l) (hZ l) (hdiff_herm τ) (hdiff_tr τ)
  have hstep_u (τ : MState (Reg n)) (U : Matrix.unitaryGroup (Reg n) ℂ) :
      hsNormSq ((τ.uConj U).m - (MState.uniform (d := Reg n)).m) =
        hsNormSq (τ.m - (MState.uniform (d := Reg n)).m) := by
    have hU : (τ.uConj U).m - (MState.uniform (d := Reg n)).m =
        U.val * (τ.m - (MState.uniform (d := Reg n)).m) * U.valᴴ := by
      change U.val * τ.m * U.valᴴ - (MState.uniform (d := Reg n)).m = _
      rw [Matrix.mul_sub, Matrix.sub_mul, hunif_m, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, show U.val * U.valᴴ = 1 from U.2.2]
    rw [hU]
    exact suppLemma3_unitary_preserves_hsNormSq U.2 _
  have hrec : ∀ (k : ℕ) (hk : k ≤ L),
      hsNormSq ((C.stateAfter θ ρ₀ k hk).m - MState.uniform.m) ≤
        (q ^ 2) ^ (k + 1) * hsNormSq (ρ₀.m - MState.uniform.m) := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [NoisyCircuit.stateAfter, zero_add, pow_one]; exact hstep_noise 0 ρ₀
    | succ k ih =>
      intro hk
      have hs := hstep_noise ⟨k + 1, Nat.succ_lt_succ hk⟩
        ((C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).uConj
          (evalAnsatzLayer (C.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)))
      rw [hstep_u] at hs
      calc hsNormSq ((C.stateAfter θ ρ₀ (k + 1) hk).m - MState.uniform.m)
          ≤ q ^ 2 * hsNormSq ((C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).m - MState.uniform.m) := hs
        _ ≤ q ^ 2 * ((q ^ 2) ^ (k + 1) * hsNormSq (ρ₀.m - MState.uniform.m)) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (sq_nonneg q)
        _ = (q ^ 2) ^ (k + 2) * hsNormSq (ρ₀.m - MState.uniform.m) := by rw [pow_succ']; ring
  have hhs_init : hsNormSq (ρ₀.m - (MState.uniform (d := Reg n)).m) ≤ 1 := by
    unfold hsNormSq
    rw [(hdiff_herm ρ₀).eq]
    have hexp :
        (ρ₀.m - (MState.uniform (d := Reg n)).m) * (ρ₀.m - (MState.uniform (d := Reg n)).m) =
          ρ₀.m * ρ₀.m - ((2 : ℂ) * (1 / 2 : ℂ) ^ n) • ρ₀.m +
            ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
      rw [hunif_m, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      ρ₀.tr', Matrix.trace_one]
    have hcard : (Fintype.card (Reg n) : ℂ) = (2 : ℂ) ^ n := by simp [Reg]
    rw [hcard]
    have hcancel : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hre :
        (ρ₀.m * ρ₀.m).trace.re - (((2 : ℂ) * (1 / 2 : ℂ) ^ n) • (1 : ℂ)).re +
            (((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • (2 : ℂ) ^ n).re =
          (ρ₀.m * ρ₀.m).trace.re - (1 / 2 : ℝ) ^ n := by
      have h1 : ((2 : ℂ) * (1 / 2 : ℂ) ^ n) • (1 : ℂ) = (((2 : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
        simp
      have h2 : ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • (2 : ℂ) ^ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
        calc ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • (2 : ℂ) ^ n
            = (1 / 2 : ℂ) ^ n * ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) := by simp [smul_eq_mul]
          _ = (1 / 2 : ℂ) ^ n := by rw [hcancel, mul_one]
          _ = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]; ring
    simp only [Complex.add_re, Complex.sub_re]
    rw [hre]
    have hpur := (purity_bounds ρ₀).2
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hhs_pre : hsNormSq ((C.preFinalState θ ρ₀).m - MState.uniform.m) ≤ (q ^ L) ^ 2 := by
    have h1 : hsNormSq ((C.preFinalState θ ρ₀).m - MState.uniform.m) ≤
        (q ^ 2) ^ L * hsNormSq (ρ₀.m - MState.uniform.m) := by
      cases L with
      | zero => simp [NoisyCircuit.preFinalState]
      | succ L' =>
        change hsNormSq (((C.stateAfter θ ρ₀ L' (Nat.le_succ L')).uConj _).m - MState.uniform.m) ≤ _
        rw [hstep_u]
        exact hrec L' (Nat.le_succ L')
    calc hsNormSq ((C.preFinalState θ ρ₀).m - MState.uniform.m)
        ≤ (q ^ 2) ^ L * hsNormSq (ρ₀.m - MState.uniform.m) := h1
      _ ≤ (q ^ 2) ^ L * 1 := mul_le_mul_of_nonneg_left hhs_init (pow_nonneg (sq_nonneg q) L)
      _ = (q ^ L) ^ 2 := by rw [mul_one, ← pow_mul, ← pow_mul, mul_comm]
  calc ((C.preFinalState θ ρ₀).m - MState.uniform.m).traceNorm
      ≤ Real.sqrt ((2 : ℝ) ^ n * hsNormSq ((C.preFinalState θ ρ₀).m - MState.uniform.m)) :=
        traceNorm_le_sqrt_dim_mul_hsNormSq (hdiff_herm _)
    _ ≤ Real.sqrt ((2 : ℝ) ^ n * (q ^ L) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhs_pre (by positivity))
    _ = Real.sqrt ((2 : ℝ) ^ n) * q ^ L := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hq0 L)]

/-- **Exact-exponent Supplementary Lemma 7 on `NoisyCircuit n L` (`c008`, Eqs. 67–71)**:
Whenever each noise layer contracts `sandwichedD2` by `q^(2c)` (`c = 1 / (2 ln 2)` — discharged
unconditionally for `n = 1` by `suppLemma6_qubit_sandwichedD2_contraction`), the pre-final state
satisfies `‖preFinalState θ ρ₀ - I/2ⁿ‖₁ ≤ √(2 ln 2 · n) · q^(c L)`. -/
theorem noisyCircuit_traceNorm_preFinal_of_D2_contraction {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    {q : ℝ} (hq0 : 0 < q)
    (hD2 : ∀ (l : Fin (L + 1)) (τ : MState (Reg n)),
      sandwichedD2 ((C.noise l).toCPTPMap τ) ≤
        q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 τ) :
    ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m).traceNorm ≤
      Real.sqrt (2 * Real.log 2 * (n : ℝ)) * q ^ ((1 / (2 * Real.log 2)) * (L : ℝ)) := by
  set c : ℝ := 1 / (2 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrec : ∀ (k : ℕ) (hk : k ≤ L),
      sandwichedD2 (C.stateAfter θ ρ₀ k hk) ≤ (q ^ (2 * c)) ^ (k + 1) * sandwichedD2 ρ₀ := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [NoisyCircuit.stateAfter, zero_add, pow_one]; exact hD2 0 ρ₀
    | succ k ih =>
      intro hk
      have hs := hD2 ⟨k + 1, Nat.succ_lt_succ hk⟩
        ((C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).uConj
          (evalAnsatzLayer (C.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)))
      rw [sandwichedD2_uConj] at hs
      calc sandwichedD2 (C.stateAfter θ ρ₀ (k + 1) hk)
          ≤ q ^ (2 * c) * sandwichedD2 (C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)) := hs
        _ ≤ q ^ (2 * c) * ((q ^ (2 * c)) ^ (k + 1) * sandwichedD2 ρ₀) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (Real.rpow_nonneg hq0.le _)
        _ = (q ^ (2 * c)) ^ (k + 2) * sandwichedD2 ρ₀ := by rw [pow_succ']; ring
  have hD2_pre : sandwichedD2 (C.preFinalState θ ρ₀) ≤ (q ^ (2 * c)) ^ L * (n : ℝ) := by
    have h1 : sandwichedD2 (C.preFinalState θ ρ₀) ≤ (q ^ (2 * c)) ^ L * sandwichedD2 ρ₀ := by
      cases L with
      | zero => simp [NoisyCircuit.preFinalState]
      | succ L' =>
        change sandwichedD2 ((C.stateAfter θ ρ₀ L' (Nat.le_succ L')).uConj _) ≤ _
        rw [sandwichedD2_uConj]
        exact hrec L' (Nat.le_succ L')
    exact h1.trans (mul_le_mul_of_nonneg_left (sandwichedD2_bounds ρ₀).2
      (pow_nonneg (Real.rpow_nonneg hq0.le _) L))
  have hsq :
      ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m).traceNorm ^ 2 ≤
        (2 * Real.log 2 * (n : ℝ)) * (q ^ (c * (L : ℝ))) ^ 2 := by
    have hpow : (q ^ (2 * c)) ^ L = (q ^ (c * (L : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast (q ^ (2 * c)) L, ← Real.rpow_mul hq0.le,
        ← Real.rpow_natCast (q ^ (c * (L : ℝ))) 2, ← Real.rpow_mul hq0.le]
      congr 1; push_cast; ring
    calc ((C.preFinalState θ ρ₀).m - MState.uniform.m).traceNorm ^ 2
        ≤ (2 * Real.log 2) * relEnt₂ (C.preFinalState θ ρ₀) :=
          suppLemma2_quantum_pinsker_uniform _
      _ ≤ (2 * Real.log 2) * sandwichedD2 (C.preFinalState θ ρ₀) :=
          mul_le_mul_of_nonneg_left (relEnt₂_le_sandwichedD2 _) (by linarith)
      _ ≤ (2 * Real.log 2) * ((q ^ (2 * c)) ^ L * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hD2_pre (by linarith)
      _ = (2 * Real.log 2 * (n : ℝ)) * (q ^ (c * (L : ℝ))) ^ 2 := by rw [hpow]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Matrix.traceNorm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Real.rpow_nonneg hq0.le _)] at hsqrt
  exact hsqrt

/-! ### Unconditional Lemma 1 on `NoisyCircuit n L` (`c010`, `c012`) -/

/-- Exact centered cost identity moving the final self-adjoint Pauli noise layer onto `O_tl`:
`C.noisyCost (c₀ I + O_tl) θ ρ₀ - c₀ = Re Tr(𝒩_L(O_tl) · (preFinalState θ ρ₀ - I/2ⁿ))`. -/
theorem noisyCircuit_cost_sub_center {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω) θ ρ₀ - c₀ =
      (Matrix.trace (tensorPauliChannel (C.noise (Fin.last L)).qX (C.noise (Fin.last L)).qY
          (C.noise (Fin.last L)).qZ (pauliObservable S ω) *
        ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m))).re := by
  unfold NoisyCircuit.noisyCost
  have hsub := congrArg Complex.re
    (observable_centered_trace c₀ S hS ω (C.finalState θ ρ₀).tr')
  simp only [Complex.sub_re, Complex.ofReal_re] at hsub
  rw [hsub]
  have hunif : ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) =
      (MState.uniform (d := Reg n)).m := by
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change (1 / 2 : ℂ) ^ n = ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ)
      simp [ProbDistribution.uniform, hcard]
    · rfl
  rw [hunif, C.finalState_eq_noise_preFinalState θ ρ₀]
  set νL := C.noise (Fin.last L)
  have hlin : (νL.toCPTPMap (C.preFinalState θ ρ₀)).m - (MState.uniform (d := Reg n)).m =
      tensorPauliChannel νL.qX νL.qY νL.qZ
        ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m) := by
    have h1 := νL.toCPTPMap_apply_m (C.preFinalState θ ρ₀)
    have h2 : (MState.uniform (d := Reg n)).m =
        tensorPauliChannel νL.qX νL.qY νL.qZ (MState.uniform (d := Reg n)).m := by
      rw [← νL.toCPTPMap_apply_m, νL.toCPTPMap_uniform]
    rw [h1]; conv_lhs => rw [h2]
    unfold tensorPauliChannel
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← sub_smul]; congr 1; unfold pauliCoefficient
    rw [Matrix.mul_sub, Matrix.trace_sub]; ring
  rw [hlin, tensorPauliChannel_selfAdjoint]

/-- Cost-concentration bound on `NoisyCircuit n L` directly from any pre-final trace-norm bound
via unconditional Matrix Trace Hölder (`suppLemma1_trace_opNorm_holder`). -/
theorem lemma1_noisyCircuit_of_traceNorm {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q B : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (hB : ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m).traceNorm ≤ B) :
    |C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω) θ ρ₀ - c₀| ≤
      B * (q * (S.card : ℝ) * ωMax) := by
  rw [noisyCircuit_cost_sub_center C c₀ S hS ω θ ρ₀]
  have hholder := suppLemma1_trace_opNorm_holder
    (tensorPauliChannel (C.noise (Fin.last L)).qX (C.noise (Fin.last L)).qY
      (C.noise (Fin.last L)).qZ (pauliObservable S ω))
    ((C.preFinalState θ ρ₀).m - (MState.uniform (d := Reg n)).m)
  have hop := opNorm_tensorPauliChannel_pauliObservable_le
    (C.noise (Fin.last L)).qX (C.noise (Fin.last L)).qY (C.noise (Fin.last L)).qZ
    hq0 hq1 hXL hYL hZL S hS ω hω
  exact hholder.trans (mul_le_mul hB hop (norm_nonneg _) (le_trans (Matrix.traceNorm_nonneg _) hB))

/-- **Unconditional Lemma 1 on concrete `NoisyCircuit n L` (`c010`, `c012`)**:
With zero external assumptions, for EVERY `n`-qubit noisy variational circuit `C`, EVERY input state
`ρ₀`, EVERY parameter vector `θ`, and EVERY observable `O = c₀ I + ∑_{w ∈ S} ω_w P_w`,
`|C̃(θ) - c₀| ≤ √(2 ln 2) · N_O · ‖ω‖_∞ · √n · q · (1 - 4 pMin)^(L / 2)`. -/
theorem lemma1_noisyCircuit_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    |C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω) θ ρ₀ - c₀| ≤
      Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        q * (1 - 4 * pMin) ^ ((L : ℝ) / 2) := by
  have h1 := lemma1_noisyCircuit_of_traceNorm C c₀ S hS ω hω hq0 hq1 hXL hYL hZL θ ρ₀
    (noisyCircuit_traceNorm_preFinal_unconditional C θ ρ₀ hmin hmin0 hdep)
  refine h1.trans (le_of_eq ?_)
  have hlog2 : 0 ≤ 2 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  rw [Real.sqrt_mul hlog2 (n : ℝ)]
  ring

/-- **Exact-exponent Lemma 1 on `NoisyCircuit n L` (`c010`, Eqs. 9–10)**:
Under single-step `D₂` contraction (unconditionally discharged for `n = 1` by
`suppLemma6_qubit_sandwichedD2_contraction`),
`|C̃(θ) - c₀| ≤ √(2 ln 2) · N_O · ‖ω‖_∞ · √n · q^(c L + 1)`. -/
theorem lemma1_noisyCircuit_exact_D2 {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hD2 : ∀ (l : Fin (L + 1)) (τ : MState (Reg n)),
      sandwichedD2 ((C.noise l).toCPTPMap τ) ≤
        q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 τ)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    |C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω) θ ρ₀ - c₀| ≤
      Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1) := by
  have h1 := lemma1_noisyCircuit_of_traceNorm C c₀ S hS ω hω hq0.le hq1 hXL hYL hZL θ ρ₀
    (noisyCircuit_traceNorm_preFinal_of_D2_contraction C θ ρ₀ hq0 hD2)
  refine h1.trans (le_of_eq ?_)
  have hlog2 : 0 ≤ 2 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  rw [Real.sqrt_mul hlog2 (n : ℝ), Real.rpow_add hq0, Real.rpow_one]
  ring

/-! ### Circuit splitting, exact calculus partial derivatives, and Theorem 1 (`c009`, `c011`, `c013`, `c014`, `c016`, `c021`) -/

namespace NoisyCircuit

/-- Update the single parameter at layer `l₀` and slot `m₀` to value `t`. -/
def updateParam {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ)
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) (t : ℝ) :
    (l : Fin L) → Fin (C.layers l).length → ℝ :=
  Function.update θ l₀ (Function.update (θ l₀) m₀ t)

@[simp] theorem updateParam_self {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ)
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) :
    C.updateParam θ l₀ m₀ (θ l₀ m₀) = θ := by
  unfold updateParam; simp

/-- Propagate an intermediate state `σ` (right after unitary layer `k - 1`, before noise layer `k`)
forward to the pre-final state immediately before the final noise layer `L`. -/
noncomputable def preFinalFrom {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) :
    (k : ℕ) → (hk : k ≤ L) → MState (Reg n) → MState (Reg n)
  | k, _hk, σ =>
      if h : k < L then
        let σ' := (C.noise ⟨k, Nat.lt_succ_of_lt h⟩).toCPTPMap σ
        let U := evalAnsatzLayer (C.layers ⟨k, h⟩) (θ ⟨k, h⟩)
        C.preFinalFrom θ (k + 1) h (σ'.uConj U)
      else σ
termination_by k => L - k

/-- Underlying `ℂ`-linear matrix map of `preFinalFrom`. -/
noncomputable def preFinalFromLin {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) :
    (k : ℕ) → (hk : k ≤ L) →
      (Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ)
  | k, _hk =>
      if h : k < L then
        let ν := C.noise ⟨k, Nat.lt_succ_of_lt h⟩
        let U := evalAnsatzLayer (C.layers ⟨k, h⟩) (θ ⟨k, h⟩)
        let stepLin : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
          { toFun := fun X => U.val * tensorPauliChannel ν.qX ν.qY ν.qZ X * U.valᴴ
            map_add' := fun X Y => by
              have hadd : tensorPauliChannel ν.qX ν.qY ν.qZ (X + Y) =
                  tensorPauliChannel ν.qX ν.qY ν.qZ X + tensorPauliChannel ν.qX ν.qY ν.qZ Y := by
                unfold tensorPauliChannel
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [← add_smul]; congr 1; unfold pauliCoefficient
                rw [Matrix.mul_add, Matrix.trace_add]; ring
              rw [hadd, Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c X => by
              have hsm : tensorPauliChannel ν.qX ν.qY ν.qZ (c • X) =
                  c • tensorPauliChannel ν.qX ν.qY ν.qZ X := by
                unfold tensorPauliChannel
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [smul_smul]; congr 1; unfold pauliCoefficient
                rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
              simp only [RingHom.id_apply, hsm, Matrix.mul_smul, Matrix.smul_mul] }
        (C.preFinalFromLin θ (k + 1) h).comp stepLin
      else LinearMap.id
termination_by k => L - k

theorem preFinalFrom_m {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)),
      (C.preFinalFrom θ k hk σ).m = C.preFinalFromLin θ k hk σ.m := by
  intro k hk σ
  generalize hm : L - k = m
  induction m generalizing k σ with
  | zero =>
    have hnot : ¬ k < L := by omega
    rw [preFinalFrom, preFinalFromLin]; simp [hnot]
  | succ m ih =>
    have hlt : k < L := by omega
    rw [preFinalFrom, preFinalFromLin]; simp only [hlt, ↓reduceDIte, LinearMap.comp_apply]
    rw [ih (k + 1) hlt _ (by omega)]
    congr 1
    change (evalAnsatzLayer (C.layers ⟨k, hlt⟩) (θ ⟨k, hlt⟩)).val *
      ((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).m *
      (evalAnsatzLayer (C.layers ⟨k, hlt⟩) (θ ⟨k, hlt⟩)).valᴴ = _
    rw [(C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap_apply_m]
    rfl

/-- `preFinalFrom` reproduces `preFinalState` from any intermediate layer `k ≤ L`. -/
theorem preFinalFrom_stateAfter_uConj {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    ∀ (k : ℕ) (hk : k < L),
      C.preFinalFrom θ (k + 1) hk
        ((C.stateAfter θ ρ₀ k (le_of_lt hk)).uConj (evalAnsatzLayer (C.layers ⟨k, hk⟩) (θ ⟨k, hk⟩))) =
        C.preFinalState θ ρ₀ := by
  intro k hk
  generalize hm : L - (k + 1) = m
  induction m generalizing k with
  | zero =>
    have heq : k + 1 = L := by omega
    cases L with
    | zero => omega
    | succ L' =>
      have hkL : k = L' := by omega
      subst hkL
      rw [preFinalFrom]
      simp only [lt_self_iff_false, ↓reduceDIte]
      rfl
  | succ m ih =>
    have hlt : k + 1 < L := by omega
    rw [preFinalFrom]
    simp only [hlt, ↓reduceDIte]
    exact ih (k + 1) hlt (by omega)

/-- `preFinalFrom` contracts `relEnt₂` by `(1 - 4 pMin)^(L - k)`. -/
theorem relEnt₂_preFinalFrom_le {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ)
    {pMin : ℝ} (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)),
      relEnt₂ (C.preFinalFrom θ k hk σ) ≤ (1 - 4 * pMin) ^ (L - k) * relEnt₂ σ := by
  intro k hk σ
  generalize hm : L - k = m
  induction m generalizing k σ with
  | zero =>
    have hnot : ¬ k < L := by omega
    rw [preFinalFrom]; simp [hnot]
  | succ m ih =>
    have hlt : k < L := by omega
    rw [preFinalFrom]; simp only [hlt, ↓reduceDIte]
    have hih := ih (k + 1) hlt
      (((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).uConj
        (evalAnsatzLayer (C.layers ⟨k, hlt⟩) (θ ⟨k, hlt⟩))) (by omega)
    rw [relEnt₂_uConj] at hih
    have hstep := localPauli_sdpi_of_minProb (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩)
      (hmin ⟨k, Nat.lt_succ_of_lt hlt⟩) hmin0 hdep σ
    calc relEnt₂ _
        ≤ (1 - 4 * pMin) ^ m * relEnt₂ ((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ) := hih
      _ ≤ (1 - 4 * pMin) ^ m * ((1 - 4 * pMin) * relEnt₂ σ) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) m)
      _ = (1 - 4 * pMin) ^ (m + 1) * relEnt₂ σ := by rw [pow_succ]; ring

/-- `preFinalFrom` contracts `hsNormSq (· - I/2ⁿ)` by `(q^2)^(L - k)`. -/
theorem hsNormSq_preFinalFrom_le {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qX j| ≤ q)
    (hY : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qY j| ≤ q)
    (hZ : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qZ j| ≤ q) :
    ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)),
      hsNormSq ((C.preFinalFrom θ k hk σ).m - MState.uniform.m) ≤
        (q ^ 2) ^ (L - k) * hsNormSq (σ.m - MState.uniform.m) := by
  intro k hk σ
  have hunif_m : (MState.uniform (d := Reg n)).m =
      ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) = (1 / 2 : ℂ) ^ n
      simp [ProbDistribution.uniform, hcard]
    · rfl
  generalize hm : L - k = m
  induction m generalizing k σ with
  | zero =>
    have hnot : ¬ k < L := by omega
    rw [preFinalFrom]; simp [hnot]
  | succ m ih =>
    have hlt : k < L := by omega
    rw [preFinalFrom]; simp only [hlt, ↓reduceDIte]
    set U := evalAnsatzLayer (C.layers ⟨k, hlt⟩) (θ ⟨k, hlt⟩)
    have hih := ih (k + 1) hlt (((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).uConj U) (by omega)
    have hUeq : (((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).uConj U).m - MState.uniform.m =
        U.val * (((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).m - MState.uniform.m) * U.valᴴ := by
      change U.val * ((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).m * U.valᴴ -
        (MState.uniform (d := Reg n)).m = _
      rw [Matrix.mul_sub, Matrix.sub_mul, hunif_m, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, show U.val * U.valᴴ = 1 from U.2.2]
    rw [hUeq, suppLemma3_unitary_preserves_hsNormSq U.2] at hih
    have hlin : ((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).m - MState.uniform.m =
        tensorPauliChannel (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).qX
          (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).qY (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).qZ
          (σ.m - MState.uniform.m) := by
      have h1 := (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap_apply_m σ
      have h2 : (MState.uniform (d := Reg n)).m =
          tensorPauliChannel (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).qX
            (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).qY (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).qZ
            (MState.uniform (d := Reg n)).m := by
        rw [← (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap_apply_m,
          (C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap_uniform]
      rw [h1]; conv_lhs => rw [h2]
      unfold tensorPauliChannel; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← sub_smul]; congr 1; unfold pauliCoefficient
      rw [Matrix.mul_sub, Matrix.trace_sub]; ring
    have hstep : hsNormSq (((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).m - MState.uniform.m) ≤
        q ^ 2 * hsNormSq (σ.m - MState.uniform.m) := by
      rw [hlin]
      exact tensorPauliChannel_traceless_hsNormSq_le _ _ _ hq0 hq1
        (hX ⟨k, Nat.lt_succ_of_lt hlt⟩) (hY ⟨k, Nat.lt_succ_of_lt hlt⟩)
        (hZ ⟨k, Nat.lt_succ_of_lt hlt⟩)
        (σ.Hermitian.sub MState.uniform.Hermitian)
        (by rw [Matrix.trace_sub, σ.tr', MState.uniform.tr', sub_self])
    calc hsNormSq _
        ≤ (q ^ 2) ^ m * hsNormSq (((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).m - MState.uniform.m) := hih
      _ ≤ (q ^ 2) ^ m * (q ^ 2 * hsNormSq (σ.m - MState.uniform.m)) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (sq_nonneg q) m)
      _ = (q ^ 2) ^ (m + 1) * hsNormSq (σ.m - MState.uniform.m) := by rw [pow_succ]; ring

/-- `preFinalFrom` contracts `sandwichedD2` by `(q^(2c))^(L - k)` under single-step `D₂` contraction. -/
theorem sandwichedD2_preFinalFrom_le {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ)
    {q : ℝ} (hq0 : 0 < q)
    (hD2 : ∀ (l : Fin (L + 1)) (τ : MState (Reg n)),
      sandwichedD2 ((C.noise l).toCPTPMap τ) ≤
        q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 τ) :
    ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)),
      sandwichedD2 (C.preFinalFrom θ k hk σ) ≤
        (q ^ (2 * (1 / (2 * Real.log 2)))) ^ (L - k) * sandwichedD2 σ := by
  intro k hk σ
  generalize hm : L - k = m
  induction m generalizing k σ with
  | zero =>
    have hnot : ¬ k < L := by omega
    rw [preFinalFrom]; simp [hnot]
  | succ m ih =>
    have hlt : k < L := by omega
    rw [preFinalFrom]; simp only [hlt, ↓reduceDIte]
    have hih := ih (k + 1) hlt
      (((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ).uConj
        (evalAnsatzLayer (C.layers ⟨k, hlt⟩) (θ ⟨k, hlt⟩))) (by omega)
    rw [sandwichedD2_uConj] at hih
    have hstep := hD2 ⟨k, Nat.lt_succ_of_lt hlt⟩ σ
    calc sandwichedD2 _
        ≤ (q ^ (2 * (1 / (2 * Real.log 2)))) ^ m *
            sandwichedD2 ((C.noise ⟨k, Nat.lt_succ_of_lt hlt⟩).toCPTPMap σ) := hih
      _ ≤ (q ^ (2 * (1 / (2 * Real.log 2)))) ^ m *
            (q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 σ) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (Real.rpow_nonneg hq0.le _) m)
      _ = (q ^ (2 * (1 / (2 * Real.log 2)))) ^ (m + 1) * sandwichedD2 σ := by rw [pow_succ]; ring

theorem stateAfter_updateParam_of_le {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) (t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L), k ≤ l₀.1 →
      C.stateAfter (C.updateParam θ l₀ m₀ t) ρ₀ k hk = C.stateAfter θ ρ₀ k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hkle
    have hne : (⟨k, hk⟩ : Fin L) ≠ l₀ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hθ : C.updateParam θ l₀ m₀ t ⟨k, hk⟩ = θ ⟨k, hk⟩ :=
      Function.update_of_ne hne _ θ
    simp only [NoisyCircuit.stateAfter, hθ, ih (Nat.le_of_succ_le hk) (by omega)]

theorem preFinalFrom_updateParam_of_gt {n L : ℕ} (C : NoisyCircuit n L)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ)
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) (t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)), l₀.1 < k →
      C.preFinalFrom (C.updateParam θ l₀ m₀ t) k hk σ = C.preFinalFrom θ k hk σ := by
  intro k hk σ hgt
  generalize hm : L - k = m
  induction m generalizing k σ with
  | zero =>
    have hnot : ¬ k < L := by omega
    rw [preFinalFrom, preFinalFrom]; simp [hnot]
  | succ m ih =>
    have hlt : k < L := by omega
    have hne : (⟨k, hlt⟩ : Fin L) ≠ l₀ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hθ : C.updateParam θ l₀ m₀ t ⟨k, hlt⟩ = θ ⟨k, hlt⟩ :=
      Function.update_of_ne hne _ θ
    rw [preFinalFrom, preFinalFrom]; simp only [hlt, ↓reduceDIte, hθ]
    exact ih (k + 1) hlt _ (by omega) (by omega)

end NoisyCircuit

/-- Exact unitary splitting of an ansatz layer around slot `m₀`:
`evalAnsatzLayer slots (Function.update φ m₀ t) = U_after * exp(-i t H_{m₀}) * U_before`. -/
theorem evalAnsatzLayer_split {n : ℕ} (slots : AnsatzLayer n) (φ : Fin slots.length → ℝ)
    (m₀ : Fin slots.length) :
    ∃ (U_before U_after : Matrix.unitaryGroup (Reg n) ℂ),
      ∀ t : ℝ,
        evalAnsatzLayer slots (Function.update φ m₀ t) =
          U_after * expRotUnitary (slots.get m₀).generator_isHermitian t * U_before := by
  induction slots with
  | nil => exact Fin.elim0 m₀
  | cons s rest ih =>
    refine Fin.cases ?_ ?_ m₀
    · refine ⟨s.fixedUnitary, evalAnsatzLayer rest (fun i => φ i.succ), fun t => ?_⟩
      change evalAnsatzLayer rest (fun i => Function.update φ 0 t i.succ) *
          (expRotUnitary s.generator_isHermitian (Function.update φ 0 t 0) * s.fixedUnitary) = _
      have htail : (fun i : Fin rest.length => Function.update φ 0 t i.succ) =
          fun i => φ i.succ := funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) t φ
      rw [htail, Function.update_self, mul_assoc]
      rfl
    · intro m'
      obtain ⟨Ub, Ua, hrest⟩ := ih (fun i => φ i.succ) m'
      refine ⟨Ub * s.evalUnitary (φ 0), Ua, fun t => ?_⟩
      change evalAnsatzLayer rest (fun i => Function.update φ m'.succ t i.succ) *
          s.evalUnitary (Function.update φ m'.succ t 0) = _
      have h0 : Function.update φ m'.succ t 0 = φ 0 :=
        Function.update_of_ne (Fin.succ_ne_zero m').symm t φ
      have htail : (fun i : Fin rest.length => Function.update φ m'.succ t i.succ) =
          Function.update (fun i => φ i.succ) m' t := by
        funext i
        by_cases hi : i = m'
        · subst hi; simp
        · rw [Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
            Function.update_of_ne hi]
      rw [h0, htail, hrest t]
      simp only [mul_assoc]

/-- Unitary bundling of `pauliQuarterRot (pauliWord ν) s`. -/
noncomputable def pauliQuarterRotUnitary {n : ℕ} (ν : Fin n → Fin 4) (s : ℝ) :
    Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨pauliQuarterRot (pauliWord ν) s, by
    have hP2 : pauliWord ν * pauliWord ν = 1 := by
      have hu := word_unitary ν
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
      exact hu
    rw [pauliQuarterRot_eq_expRot hP2 s]
    exact expRot_mem_unitaryGroup (word_adjoint ν) (s * Real.pi / 4)⟩

/-- **Exact calculus derivative = Supplementary Lemma 8 Pauli branch sum on `NoisyCircuit n L` (`c009`, `c011`)**:
For ANY `NoisyCircuit n L`, ANY observable `O`, ANY input `ρ₀`, and ANY slot `(l₀, m₀)`, there exist
explicit pre-slot state `ρ_mid` and post-slot unitary `U_after` such that `t ↦ C.noisyCost O (C.updateParam θ l₀ m₀ t) ρ₀`
has exact real derivative at `θ l₀ m₀` equal to the Supplementary Lemma 8 Pauli branch-difference sum
`∑_{ν ∈ T} η_ν (C_ν^+ - C_ν^-)`, where each branch state passes through all `L + 1` noise layers! -/
theorem hasDerivAt_noisyCircuit_updateParam {n L : ℕ} (C : NoisyCircuit n L)
    (O : Matrix (Reg n) (Reg n) ℂ)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) :
    ∃ (ρ_mid : MState (Reg n)) (U_after : Matrix.unitaryGroup (Reg n) ℂ),
      relEnt₂ ρ_mid = relEnt₂ (C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)) ∧
      sandwichedD2 ρ_mid = sandwichedD2 (C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)) ∧
      hsNormSq (ρ_mid.m - MState.uniform.m) =
        hsNormSq ((C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)).m - MState.uniform.m) ∧
      HasDerivAt (fun t : ℝ => C.noisyCost O (C.updateParam θ l₀ m₀ t) ρ₀)
        (∑ ν ∈ ((C.layers l₀).get m₀).support,
          ((C.layers l₀).get m₀).eta ν *
            ((Matrix.trace (O * ((C.noise (Fin.last L)).toCPTPMap
              (C.preFinalFrom θ (l₀.1 + 1) l₀.2
                ((ρ_mid.uConj (pauliQuarterRotUnitary ν 1)).uConj U_after))).m)).re -
             (Matrix.trace (O * ((C.noise (Fin.last L)).toCPTPMap
              (C.preFinalFrom θ (l₀.1 + 1) l₀.2
                ((ρ_mid.uConj (pauliQuarterRotUnitary ν (-1))).uConj U_after))).m)).re))
        (θ l₀ m₀) := by
  set slot := (C.layers l₀).get m₀
  obtain ⟨U_before, U_after, hsplit⟩ := evalAnsatzLayer_split (C.layers l₀) (θ l₀) m₀
  set σ_prev := C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)
  set ρ_pre := σ_prev.uConj U_before
  set ρ_mid := ρ_pre.uConj (expRotUnitary slot.generator_isHermitian (θ l₀ m₀))
  have hunif_m : (MState.uniform (d := Reg n)).m =
      ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) = (1 / 2 : ℂ) ^ n
      simp [ProbDistribution.uniform, hcard]
    · rfl
  have hhs_u (τ : MState (Reg n)) (U : Matrix.unitaryGroup (Reg n) ℂ) :
      hsNormSq ((τ.uConj U).m - MState.uniform.m) = hsNormSq (τ.m - MState.uniform.m) := by
    have hU : (τ.uConj U).m - MState.uniform.m = U.val * (τ.m - MState.uniform.m) * U.valᴴ := by
      change U.val * τ.m * U.valᴴ - (MState.uniform (d := Reg n)).m = _
      rw [Matrix.mul_sub, Matrix.sub_mul, hunif_m, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, show U.val * U.valᴴ = 1 from U.2.2]
    rw [hU]
    exact suppLemma3_unitary_preserves_hsNormSq U.2 _
  refine ⟨ρ_mid, U_after, ?_, ?_, ?_, ?_⟩
  · simp only [ρ_mid, ρ_pre, relEnt₂_uConj]
  · simp only [ρ_mid, ρ_pre, sandwichedD2_uConj]
  · simp only [ρ_mid, ρ_pre, hhs_u]
  · set νL := C.noise (Fin.last L)
    let conjAfterLin : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
      { toFun := fun X => U_after.val * X * U_after.valᴴ
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    let noiseLastLin : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
      { toFun := fun X => tensorPauliChannel νL.qX νL.qY νL.qZ X
        map_add' := fun X Y => by
          unfold tensorPauliChannel; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← add_smul]; congr 1; unfold pauliCoefficient
          rw [Matrix.mul_add, Matrix.trace_add]; ring
        map_smul' := fun c X => by
          unfold tensorPauliChannel; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [RingHom.id_apply, smul_smul]; congr 1; unfold pauliCoefficient
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring }
    let Ψ : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
      noiseLastLin.comp ((C.preFinalFromLin θ (l₀.1 + 1) l₀.2).comp conjAfterLin)
    have hΨ_state (τ : MState (Reg n)) :
        Ψ τ.m = (νL.toCPTPMap (C.preFinalFrom θ (l₀.1 + 1) l₀.2 (τ.uConj U_after))).m := by
      simp only [Ψ, LinearMap.comp_apply, noiseLastLin, conjAfterLin, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [νL.toCPTPMap_apply_m, C.preFinalFrom_m θ (l₀.1 + 1) l₀.2 (τ.uConj U_after)]
      rfl
    have hfun : (fun t : ℝ => C.noisyCost O (C.updateParam θ l₀ m₀ t) ρ₀) =
        fun t : ℝ => (Matrix.trace (O * Ψ (expRot slot.generator t * ρ_pre.m *
          (expRot slot.generator t)ᴴ))).re := by
      funext t
      unfold NoisyCircuit.noisyCost
      rw [C.finalState_eq_noise_preFinalState,
        ← C.preFinalFrom_stateAfter_uConj (C.updateParam θ l₀ m₀ t) ρ₀ l₀.1 l₀.2,
        C.stateAfter_updateParam_of_le θ ρ₀ l₀ m₀ t l₀.1 (le_of_lt l₀.2) le_rfl,
        C.preFinalFrom_updateParam_of_gt θ l₀ m₀ t (l₀.1 + 1) l₀.2 _ (Nat.lt_succ_self l₀.1)]
      have hθl : C.updateParam θ l₀ m₀ t l₀ = Function.update (θ l₀) m₀ t :=
        Function.update_self l₀ _ θ
      have hlayer :
          (σ_prev.uConj (evalAnsatzLayer (C.layers l₀) (C.updateParam θ l₀ m₀ t l₀))) =
            (ρ_pre.uConj (expRotUnitary slot.generator_isHermitian t)).uConj U_after := by
        rw [hθl, hsplit t]
        apply MState.ext_m
        change (U_after.val * expRot slot.generator t * U_before.val) * σ_prev.m *
            (U_after.val * expRot slot.generator t * U_before.val)ᴴ =
          U_after.val * (expRot slot.generator t * (U_before.val * σ_prev.m * U_before.valᴴ) *
            (expRot slot.generator t)ᴴ) * U_after.valᴴ
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hlayer, ← hΨ_state (ρ_pre.uConj (expRotUnitary slot.generator_isHermitian t))]
      rfl
    rw [hfun]
    have hderiv := hasDerivAt_noisyCost_pauli_branches Ψ O ρ_pre.m slot.support slot.eta (θ l₀ m₀)
    dsimp only [RotationSlot.generator]
    convert hderiv using 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    have hbranch (s : ℝ) :
        Ψ (pauliQuarterRot (pauliWord ν) s *
            (expRot (pauliObservable slot.support slot.eta) (θ l₀ m₀) * ρ_pre.m *
              (expRot (pauliObservable slot.support slot.eta) (θ l₀ m₀))ᴴ) *
            (pauliQuarterRot (pauliWord ν) s)ᴴ) =
          (νL.toCPTPMap (C.preFinalFrom θ (l₀.1 + 1) l₀.2
            ((ρ_mid.uConj (pauliQuarterRotUnitary ν s)).uConj U_after))).m :=
      hΨ_state (ρ_mid.uConj (pauliQuarterRotUnitary ν s))
    rw [hbranch 1, hbranch (-1)]

/-- Helper: branch-difference concentration bound from any pre-final trace-norm bound `B` on every
Pauli-shifted branch state. -/
private theorem theorem1_noisyCircuit_deriv_of_branch_traceNorm {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q B : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length)
    (hB : ∀ (σ : MState (Reg n)),
      relEnt₂ σ = relEnt₂ (C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)) →
      sandwichedD2 σ = sandwichedD2 (C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)) →
      hsNormSq (σ.m - MState.uniform.m) =
        hsNormSq ((C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)).m - MState.uniform.m) →
      ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ).m - (MState.uniform (d := Reg n)).m).traceNorm ≤ B) :
    |deriv (fun t : ℝ =>
        C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω)
          (C.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
      2 * B * (q * (S.card : ℝ) * ωMax) * ((C.layers l₀).get m₀).etaL1 := by
  set O := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
  set slot := (C.layers l₀).get m₀
  obtain ⟨ρ_mid, U_after, hrel, hD2, hhs, hd⟩ :=
    hasDerivAt_noisyCircuit_updateParam C O θ ρ₀ l₀ m₀
  rw [hd.deriv]
  set νL := C.noise (Fin.last L)
  have hbranch_dev (τ : MState (Reg n))
      (hτB : ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 τ).m - MState.uniform.m).traceNorm ≤ B) :
      |(Matrix.trace (O * (νL.toCPTPMap (C.preFinalFrom θ (l₀.1 + 1) l₀.2 τ)).m)).re - c₀| ≤
        B * (q * (S.card : ℝ) * ωMax) := by
    have hsub := congrArg Complex.re
      (observable_centered_trace c₀ S hS ω
        (νL.toCPTPMap (C.preFinalFrom θ (l₀.1 + 1) l₀.2 τ)).tr')
    simp only [Complex.sub_re, Complex.ofReal_re] at hsub
    rw [hsub]
    have hunif : ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) =
        (MState.uniform (d := Reg n)).m := by
      ext x y
      simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      split_ifs
      · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
        change (1 / 2 : ℂ) ^ n = ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ)
        simp [ProbDistribution.uniform, hcard]
      · rfl
    rw [hunif]
    have hlin : (νL.toCPTPMap (C.preFinalFrom θ (l₀.1 + 1) l₀.2 τ)).m - MState.uniform.m =
        tensorPauliChannel νL.qX νL.qY νL.qZ
          ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 τ).m - MState.uniform.m) := by
      have h1 := νL.toCPTPMap_apply_m (C.preFinalFrom θ (l₀.1 + 1) l₀.2 τ)
      have h2 : (MState.uniform (d := Reg n)).m =
          tensorPauliChannel νL.qX νL.qY νL.qZ (MState.uniform (d := Reg n)).m := by
        rw [← νL.toCPTPMap_apply_m, νL.toCPTPMap_uniform]
      rw [h1]; conv_lhs => rw [h2]
      unfold tensorPauliChannel; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← sub_smul]; congr 1; unfold pauliCoefficient
      rw [Matrix.mul_sub, Matrix.trace_sub]; ring
    rw [hlin, tensorPauliChannel_selfAdjoint]
    have hh := suppLemma1_trace_opNorm_holder
      (tensorPauliChannel νL.qX νL.qY νL.qZ (pauliObservable S ω))
      ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 τ).m - MState.uniform.m)
    have hop := opNorm_tensorPauliChannel_pauliObservable_le
      νL.qX νL.qY νL.qZ hq0 hq1 hXL hYL hZL S hS ω hω
    exact hh.trans (mul_le_mul hτB hop (norm_nonneg _) (le_trans (Matrix.traceNorm_nonneg _) hτB))
  have hunif_m : (MState.uniform (d := Reg n)).m =
      ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) = (1 / 2 : ℂ) ^ n
      simp [ProbDistribution.uniform, hcard]
    · rfl
  have hhs_u (τ : MState (Reg n)) (U : Matrix.unitaryGroup (Reg n) ℂ) :
      hsNormSq ((τ.uConj U).m - MState.uniform.m) = hsNormSq (τ.m - MState.uniform.m) := by
    have hU : (τ.uConj U).m - MState.uniform.m = U.val * (τ.m - MState.uniform.m) * U.valᴴ := by
      change U.val * τ.m * U.valᴴ - (MState.uniform (d := Reg n)).m = _
      rw [Matrix.mul_sub, Matrix.sub_mul, hunif_m, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, show U.val * U.valᴴ = 1 from U.2.2]
    rw [hU]
    exact suppLemma3_unitary_preserves_hsNormSq U.2 _
  calc |∑ ν ∈ slot.support, slot.eta ν * _|
      ≤ ∑ ν ∈ slot.support, |slot.eta ν * _| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ν ∈ slot.support, |slot.eta ν| * |_| :=
        Finset.sum_congr rfl fun ν _ => abs_mul _ _
    _ ≤ ∑ ν ∈ slot.support, |slot.eta ν| * (2 * (B * (q * (S.card : ℝ) * ωMax))) := by
        refine Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        set cP := (Matrix.trace (O * (νL.toCPTPMap (C.preFinalFrom θ (l₀.1 + 1) l₀.2
          ((ρ_mid.uConj (pauliQuarterRotUnitary ν 1)).uConj U_after))).m)).re
        set cM := (Matrix.trace (O * (νL.toCPTPMap (C.preFinalFrom θ (l₀.1 + 1) l₀.2
          ((ρ_mid.uConj (pauliQuarterRotUnitary ν (-1))).uConj U_after))).m)).re
        have hP := hbranch_dev ((ρ_mid.uConj (pauliQuarterRotUnitary ν 1)).uConj U_after)
          (hB _ (by simp [relEnt₂_uConj, hrel]) (by simp [sandwichedD2_uConj, hD2])
            (by simp [hhs_u, hhs]))
        have hM := hbranch_dev ((ρ_mid.uConj (pauliQuarterRotUnitary ν (-1))).uConj U_after)
          (hB _ (by simp [relEnt₂_uConj, hrel]) (by simp [sandwichedD2_uConj, hD2])
            (by simp [hhs_u, hhs]))
        have hsp : cP - cM = (cP - c₀) - (cM - c₀) := by ring
        rw [hsp]
        linarith [abs_sub (cP - c₀) (cM - c₀), hP, hM]
    _ = 2 * B * (q * (S.card : ℝ) * ωMax) * slot.etaL1 := by
        rw [← Finset.sum_mul]; unfold RotationSlot.etaL1; ring

/-- **Unconditional Theorem 1 on concrete `NoisyCircuit n L` (`c011`, `c012`)**:
With zero external assumptions, for EVERY `n`-qubit `NoisyCircuit n L` with local Pauli weight
floor `pMin` (`4 pMin ≤ 1`), EVERY observable `O = c₀ I + ∑_{w ∈ S} ω_w P_w`, EVERY input `ρ₀`,
and EVERY slot `(l₀, m₀)`, the exact calculus partial derivative satisfies:
`|∂_{l₀ m₀} C̃(θ)| ≤ √(8 ln 2) · N_O · ‖ω‖_∞ · ‖η_{l₀ m₀}‖₁ · √n · q · (1 - 4 pMin)^(L / 2)`. -/
theorem theorem1_noisyCircuit_deriv_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) :
    |deriv (fun t : ℝ =>
        C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω)
          (C.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
      Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * ((C.layers l₀).get m₀).etaL1 *
        Real.sqrt (n : ℝ) * q * (1 - 4 * pMin) ^ ((L : ℝ) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := theorem1_noisyCircuit_deriv_of_branch_traceNorm C c₀ S hS ω hω hq0 hq1 hXL hYL hZL
    θ ρ₀ l₀ m₀ (B := Real.sqrt (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ ((L : ℝ) / 2))
    fun σ hrel _ _ => by
      have h1 := C.relEnt₂_preFinalFrom_le θ hmin hmin0 hdep (l₀.1 + 1) l₀.2 σ
      rw [hrel] at h1
      have h2 := noisyCircuit_relEnt₂_stateAfter_unconditional C θ ρ₀ hmin hmin0 hdep
        l₀.1 (le_of_lt l₀.2)
      have hrel_tot : relEnt₂ (C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ) ≤
          (1 - 4 * pMin) ^ L * (n : ℝ) := by
        calc relEnt₂ (C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ)
            ≤ (1 - 4 * pMin) ^ (L - (l₀.1 + 1)) * relEnt₂ (C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)) := h1
          _ ≤ (1 - 4 * pMin) ^ (L - (l₀.1 + 1)) * ((1 - 4 * pMin) ^ (l₀.1 + 1) * relEnt₂ ρ₀) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
          _ = (1 - 4 * pMin) ^ ((L - (l₀.1 + 1)) + (l₀.1 + 1)) * relEnt₂ ρ₀ := by
              rw [← mul_assoc, ← pow_add]
          _ = (1 - 4 * pMin) ^ L * relEnt₂ ρ₀ := by
              rw [Nat.sub_add_cancel l₀.2]
          _ ≤ (1 - 4 * pMin) ^ L * (n : ℝ) :=
              mul_le_mul_of_nonneg_left (relEnt₂_le_n ρ₀) (pow_nonneg (by linarith) L)
      have hsq :
          ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ).m - MState.uniform.m).traceNorm ^ 2 ≤
            (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ L := by
        calc _ ≤ (2 * Real.log 2) * relEnt₂ (C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ) :=
                suppLemma2_quantum_pinsker_uniform _
          _ ≤ (2 * Real.log 2) * ((1 - 4 * pMin) ^ L * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hrel_tot (by linarith)
          _ = (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ L := by ring
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Matrix.traceNorm_nonneg _), Real.sqrt_mul (by positivity),
        sqrt_pow_eq_rpow_half (by linarith) L] at hsqrt
      exact hsqrt
  refine hB.trans (le_of_eq ?_)
  have hsqrt8 : Real.sqrt (8 * Real.log 2) = 2 * Real.sqrt (2 * Real.log 2) := by
    calc Real.sqrt (8 * Real.log 2)
        = Real.sqrt (4 * (2 * Real.log 2)) := by ring_nf
      _ = Real.sqrt 4 * Real.sqrt (2 * Real.log 2) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (2 * Real.log 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by linarith) (n : ℝ), hsqrt8]
  ring

/-- **Unconditional Hilbert–Schmidt Theorem 1 on `NoisyCircuit n L` (`c011`)**:
Works for EVERY local Pauli noise channel with `|q_X|, |q_Y|, |q_Z| ≤ q ∈ [0, 1]` (even when
`pMin = 0`):
`|∂_{l₀ m₀} C̃(θ)| ≤ 2 · N_O · ‖ω‖_∞ · ‖η_{l₀ m₀}‖₁ · 2^(n / 2) · q^(L + 1)`. -/
theorem theorem1_noisyCircuit_deriv_hs_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qX j| ≤ q)
    (hY : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qY j| ≤ q)
    (hZ : ∀ l : Fin (L + 1), ∀ j, |(C.noise l).qZ j| ≤ q)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) :
    |deriv (fun t : ℝ =>
        C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω)
          (C.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
      2 * (S.card : ℝ) * ωMax * ((C.layers l₀).get m₀).etaL1 *
        Real.sqrt ((2 : ℝ) ^ n) * q ^ (L + 1) := by
  have hunif_m : (MState.uniform (d := Reg n)).m =
      ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) = (1 / 2 : ℂ) ^ n
      simp [ProbDistribution.uniform, hcard]
    · rfl
  have hhs_init : hsNormSq (ρ₀.m - (MState.uniform (d := Reg n)).m) ≤ 1 := by
    unfold hsNormSq
    rw [(ρ₀.Hermitian.sub MState.uniform.Hermitian).eq]
    have hexp :
        (ρ₀.m - (MState.uniform (d := Reg n)).m) * (ρ₀.m - (MState.uniform (d := Reg n)).m) =
          ρ₀.m * ρ₀.m - ((2 : ℂ) * (1 / 2 : ℂ) ^ n) • ρ₀.m +
            ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
      rw [hunif_m, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      ρ₀.tr', Matrix.trace_one]
    have hcard : (Fintype.card (Reg n) : ℂ) = (2 : ℂ) ^ n := by simp [Reg]
    rw [hcard]
    have hcancel : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h1 : ((2 : ℂ) * (1 / 2 : ℂ) ^ n) • (1 : ℂ) = (((2 : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
      simp
    have h2 : ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • (2 : ℂ) ^ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
      calc ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • (2 : ℂ) ^ n
          = (1 / 2 : ℂ) ^ n * ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) := by simp [smul_eq_mul]
        _ = (1 / 2 : ℂ) ^ n := by rw [hcancel, mul_one]
        _ = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    simp only [Complex.add_re, Complex.sub_re]
    rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
    have hpur := (purity_bounds ρ₀).2
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hhs_after : hsNormSq ((C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)).m - MState.uniform.m) ≤
      (q ^ 2) ^ (l₀.1 + 1) * hsNormSq (ρ₀.m - MState.uniform.m) := by
    have hstep_noise (l : Fin (L + 1)) (τ : MState (Reg n)) :
        hsNormSq (((C.noise l).toCPTPMap τ).m - MState.uniform.m) ≤
          q ^ 2 * hsNormSq (τ.m - MState.uniform.m) := by
      have hlin : ((C.noise l).toCPTPMap τ).m - MState.uniform.m =
          tensorPauliChannel (C.noise l).qX (C.noise l).qY (C.noise l).qZ
            (τ.m - MState.uniform.m) := by
        have h1 := (C.noise l).toCPTPMap_apply_m τ
        have h2 : (MState.uniform (d := Reg n)).m =
            tensorPauliChannel (C.noise l).qX (C.noise l).qY (C.noise l).qZ
              (MState.uniform (d := Reg n)).m := by
          rw [← (C.noise l).toCPTPMap_apply_m, (C.noise l).toCPTPMap_uniform]
        rw [h1]; conv_lhs => rw [h2]
        unfold tensorPauliChannel; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← sub_smul]; congr 1; unfold pauliCoefficient
        rw [Matrix.mul_sub, Matrix.trace_sub]; ring
      rw [hlin]
      exact tensorPauliChannel_traceless_hsNormSq_le _ _ _ hq0 hq1 (hX l) (hY l) (hZ l)
        (τ.Hermitian.sub MState.uniform.Hermitian)
        (by rw [Matrix.trace_sub, τ.tr', MState.uniform.tr', sub_self])
    have hstep_u (τ : MState (Reg n)) (U : Matrix.unitaryGroup (Reg n) ℂ) :
        hsNormSq ((τ.uConj U).m - MState.uniform.m) = hsNormSq (τ.m - MState.uniform.m) := by
      have hU : (τ.uConj U).m - MState.uniform.m = U.val * (τ.m - MState.uniform.m) * U.valᴴ := by
        change U.val * τ.m * U.valᴴ - (MState.uniform (d := Reg n)).m = _
        rw [Matrix.mul_sub, Matrix.sub_mul, hunif_m, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, show U.val * U.valᴴ = 1 from U.2.2]
      rw [hU]
      exact suppLemma3_unitary_preserves_hsNormSq U.2 _
    have hrec : ∀ (k : ℕ) (hk : k ≤ L),
        hsNormSq ((C.stateAfter θ ρ₀ k hk).m - MState.uniform.m) ≤
          (q ^ 2) ^ (k + 1) * hsNormSq (ρ₀.m - MState.uniform.m) := by
      intro k
      induction k with
      | zero => intro _; simp only [NoisyCircuit.stateAfter, zero_add, pow_one]; exact hstep_noise 0 ρ₀
      | succ k ih =>
        intro hk
        have hs := hstep_noise ⟨k + 1, Nat.succ_lt_succ hk⟩
          ((C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).uConj
            (evalAnsatzLayer (C.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)))
        rw [hstep_u] at hs
        calc hsNormSq _
            ≤ q ^ 2 * hsNormSq ((C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).m - MState.uniform.m) := hs
          _ ≤ q ^ 2 * ((q ^ 2) ^ (k + 1) * hsNormSq (ρ₀.m - MState.uniform.m)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (sq_nonneg q)
          _ = (q ^ 2) ^ (k + 2) * hsNormSq (ρ₀.m - MState.uniform.m) := by rw [pow_succ']; ring
    exact hrec l₀.1 (le_of_lt l₀.2)
  have hB := theorem1_noisyCircuit_deriv_of_branch_traceNorm C c₀ S hS ω hω hq0 hq1
    (hX (Fin.last L)) (hY (Fin.last L)) (hZ (Fin.last L)) θ ρ₀ l₀ m₀
    (B := Real.sqrt ((2 : ℝ) ^ n) * q ^ L) fun σ _ _ hhs => by
      have h1 := C.hsNormSq_preFinalFrom_le θ hq0 hq1 hX hY hZ (l₀.1 + 1) l₀.2 σ
      rw [hhs] at h1
      have hhs_tot : hsNormSq ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ).m - MState.uniform.m) ≤
          (q ^ L) ^ 2 := by
        calc hsNormSq _
            ≤ (q ^ 2) ^ (L - (l₀.1 + 1)) * hsNormSq ((C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)).m - MState.uniform.m) := h1
          _ ≤ (q ^ 2) ^ (L - (l₀.1 + 1)) * ((q ^ 2) ^ (l₀.1 + 1) * hsNormSq (ρ₀.m - MState.uniform.m)) :=
              mul_le_mul_of_nonneg_left hhs_after (pow_nonneg (sq_nonneg q) _)
          _ = (q ^ 2) ^ L * hsNormSq (ρ₀.m - MState.uniform.m) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel l₀.2]
          _ ≤ (q ^ 2) ^ L * 1 := mul_le_mul_of_nonneg_left hhs_init (pow_nonneg (sq_nonneg q) L)
          _ = (q ^ L) ^ 2 := by rw [mul_one, ← pow_mul, ← pow_mul, mul_comm]
      calc ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ).m - MState.uniform.m).traceNorm
          ≤ Real.sqrt ((2 : ℝ) ^ n * hsNormSq ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ).m - MState.uniform.m)) :=
            traceNorm_le_sqrt_dim_mul_hsNormSq ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ).Hermitian.sub MState.uniform.Hermitian)
        _ ≤ Real.sqrt ((2 : ℝ) ^ n * (q ^ L) ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhs_tot (by positivity))
        _ = Real.sqrt ((2 : ℝ) ^ n) * q ^ L := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hq0 L)]
  refine hB.trans (le_of_eq ?_)
  rw [pow_succ]; ring

/-- **Exact-exponent Theorem 1 on concrete `NoisyCircuit n L` (`c011`, Eqs. 11–12)**:
Under single-step `D₂` contraction (unconditionally discharged for `n = 1` by
`suppLemma6_qubit_sandwichedD2_contraction`),
`|∂_{l₀ m₀} C̃(θ)| ≤ √(8 ln 2) · N_O · ‖ω‖_∞ · ‖η_{l₀ m₀}‖₁ · √n · q^(c L + 1)`. -/
theorem theorem1_noisyCircuit_deriv_exact_D2 {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hD2 : ∀ (l : Fin (L + 1)) (τ : MState (Reg n)),
      sandwichedD2 ((C.noise l).toCPTPMap τ) ≤
        q ^ (2 * (1 / (2 * Real.log 2))) * sandwichedD2 τ)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length) :
    |deriv (fun t : ℝ =>
        C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω)
          (C.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
      Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * ((C.layers l₀).get m₀).etaL1 *
        Real.sqrt (n : ℝ) * q ^ ((1 / (2 * Real.log 2)) * (L : ℝ) + 1) := by
  set c : ℝ := 1 / (2 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD2_after : sandwichedD2 (C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)) ≤
      (q ^ (2 * c)) ^ (l₀.1 + 1) * sandwichedD2 ρ₀ := by
    have hrec : ∀ (k : ℕ) (hk : k ≤ L),
        sandwichedD2 (C.stateAfter θ ρ₀ k hk) ≤ (q ^ (2 * c)) ^ (k + 1) * sandwichedD2 ρ₀ := by
      intro k
      induction k with
      | zero => intro _; simp only [NoisyCircuit.stateAfter, zero_add, pow_one]; exact hD2 0 ρ₀
      | succ k ih =>
        intro hk
        have hs := hD2 ⟨k + 1, Nat.succ_lt_succ hk⟩
          ((C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).uConj
            (evalAnsatzLayer (C.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)))
        rw [sandwichedD2_uConj] at hs
        calc sandwichedD2 _
            ≤ q ^ (2 * c) * sandwichedD2 (C.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)) := hs
          _ ≤ q ^ (2 * c) * ((q ^ (2 * c)) ^ (k + 1) * sandwichedD2 ρ₀) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (Real.rpow_nonneg hq0.le _)
          _ = (q ^ (2 * c)) ^ (k + 2) * sandwichedD2 ρ₀ := by rw [pow_succ']; ring
    exact hrec l₀.1 (le_of_lt l₀.2)
  have hB := theorem1_noisyCircuit_deriv_of_branch_traceNorm C c₀ S hS ω hω hq0.le hq1
    hXL hYL hZL θ ρ₀ l₀ m₀
    (B := Real.sqrt (2 * Real.log 2 * (n : ℝ)) * q ^ (c * (L : ℝ))) fun σ _ hD2σ _ => by
      have h1 := C.sandwichedD2_preFinalFrom_le θ hq0 hD2 (l₀.1 + 1) l₀.2 σ
      rw [hD2σ] at h1
      have htot : sandwichedD2 (C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ) ≤
          (q ^ (2 * c)) ^ L * (n : ℝ) := by
        calc sandwichedD2 _
            ≤ (q ^ (2 * c)) ^ (L - (l₀.1 + 1)) * sandwichedD2 (C.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)) := h1
          _ ≤ (q ^ (2 * c)) ^ (L - (l₀.1 + 1)) * ((q ^ (2 * c)) ^ (l₀.1 + 1) * sandwichedD2 ρ₀) :=
              mul_le_mul_of_nonneg_left hD2_after (pow_nonneg (Real.rpow_nonneg hq0.le _) _)
          _ = (q ^ (2 * c)) ^ L * sandwichedD2 ρ₀ := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel l₀.2]
          _ ≤ (q ^ (2 * c)) ^ L * (n : ℝ) :=
              mul_le_mul_of_nonneg_left (sandwichedD2_bounds ρ₀).2
                (pow_nonneg (Real.rpow_nonneg hq0.le _) L)
      have hpow : (q ^ (2 * c)) ^ L = (q ^ (c * (L : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast (q ^ (2 * c)) L, ← Real.rpow_mul hq0.le,
          ← Real.rpow_natCast (q ^ (c * (L : ℝ))) 2, ← Real.rpow_mul hq0.le]
        congr 1; push_cast; ring
      have hsq :
          ((C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ).m - MState.uniform.m).traceNorm ^ 2 ≤
            (2 * Real.log 2 * (n : ℝ)) * (q ^ (c * (L : ℝ))) ^ 2 := by
        calc _ ≤ (2 * Real.log 2) * relEnt₂ (C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ) :=
                suppLemma2_quantum_pinsker_uniform _
          _ ≤ (2 * Real.log 2) * sandwichedD2 (C.preFinalFrom θ (l₀.1 + 1) l₀.2 σ) :=
                mul_le_mul_of_nonneg_left (relEnt₂_le_sandwichedD2 _) (by linarith)
          _ ≤ (2 * Real.log 2) * ((q ^ (2 * c)) ^ L * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left htot (by linarith)
          _ = (2 * Real.log 2 * (n : ℝ)) * (q ^ (c * (L : ℝ))) ^ 2 := by rw [hpow]; ring
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Matrix.traceNorm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (Real.rpow_nonneg hq0.le _)] at hsqrt
      exact hsqrt
  refine hB.trans (le_of_eq ?_)
  have hsqrt8 : Real.sqrt (8 * Real.log 2) = 2 * Real.sqrt (2 * Real.log 2) := by
    calc Real.sqrt (8 * Real.log 2)
        = Real.sqrt (4 * (2 * Real.log 2)) := by ring_nf
      _ = Real.sqrt 4 * Real.sqrt (2 * Real.log 2) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (2 * Real.log 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by linarith) (n : ℝ), hsqrt8, Real.rpow_add hq0, Real.rpow_one]
  ring

/-- **Unconditional Corollary 1 on concrete `NoisyCircuit n L` (`c013`, Eqs. 13–14)**:
For fixed local Pauli noise with `0 < pMin` (`qHat = 1 - 4 pMin < 1`), ANY linear depth
`L ≥ γ n` (`γ > 0`), and ANY prefactor `P ≤ C₀ · 2^(β n)` with `β < (1/2) γ (-log₂ qHat)`,
the exact calculus cost gradient decays exponentially in `n` uniformly over all `θ` and `ρ₀`:
`|∂_{l₀ m₀} C̃(θ)| ≤ (C₀ q) · 2^(-α n)` with `α = (1/2) γ (-log₂ qHat) - β > 0`. -/
theorem corollary1_noisyCircuit_exponential_suppression_unconditional {n L : ℕ}
    (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin γ C₀ β : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax) (hω0 : 0 ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin_pos : 0 < pMin) (hdep : 4 * pMin < 1)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length)
    (hL : γ * (n : ℝ) ≤ (L : ℝ))
    (hpref : Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax *
        ((C.layers l₀).get m₀).etaL1 * Real.sqrt (n : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (n : ℝ)))
    (hβ : β < (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin))) :
    let α := (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin)) - β
    0 < α ∧
    |deriv (fun t : ℝ =>
        C.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω)
          (C.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
      (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
  intro α
  set qHat : ℝ := 1 - 4 * pMin
  have hqHat0 : 0 < qHat := by dsimp [qHat]; linarith
  have hqHat1 : qHat < 1 := by dsimp [qHat]; linarith
  have hα : 0 < α := by dsimp [α, qHat]; linarith
  refine ⟨hα, ?_⟩
  have hth1 := theorem1_noisyCircuit_deriv_unconditional C c₀ S hS ω hω hq0 hq1 hXL hYL hZL
    hmin hmin_pos.le hdep.le θ ρ₀ l₀ m₀
  have hqHatL : qHat ^ ((L : ℝ) / 2) ≤ qHat ^ ((1 / 2) * γ * (n : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hqHat0 hqHat1.le ?_
    linarith
  have hqHat_eq :
      qHat ^ ((1 / 2) * γ * (n : ℝ)) =
        (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)) := by
    have hbase : qHat = (2 : ℝ) ^ Real.logb 2 qHat :=
      (Real.rpow_logb (by norm_num) (by norm_num) hqHat0).symm
    conv_lhs => rw [hbase]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hP0 : 0 ≤ Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax *
      ((C.layers l₀).get m₀).etaL1 * Real.sqrt (n : ℝ) := by
    have heta0 : 0 ≤ ((C.layers l₀).get m₀).etaL1 :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hstep :
      Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * ((C.layers l₀).get m₀).etaL1 *
        Real.sqrt (n : ℝ) * q * qHat ^ ((L : ℝ) / 2) ≤
      (C₀ * (2 : ℝ) ^ (β * (n : ℝ))) * (q * qHat ^ ((1 / 2) * γ * (n : ℝ))) := by
    rw [mul_assoc _ q]
    exact mul_le_mul hpref (mul_le_mul_of_nonneg_left hqHatL hq0)
      (mul_nonneg hq0 (Real.rpow_nonneg hqHat0.le _)) (le_trans hP0 hpref)
  refine hth1.trans (hstep.trans (le_of_eq ?_))
  rw [hqHat_eq]
  have hcomb :
      (2 : ℝ) ^ (β * (n : ℝ)) * (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)) =
        (2 : ℝ) ^ (-α * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; dsimp [α, qHat]; ring
  calc (C₀ * (2 : ℝ) ^ (β * (n : ℝ))) * (q * (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)))
      = (C₀ * q) * ((2 : ℝ) ^ (β * (n : ℝ)) *
          (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ))) := by ring
    _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by rw [hcomb]

/-! ### Exact calculus chain rule for affine-tied parameters (`c014`, Remark 1) -/

/-- Exact matrix derivative of an ansatz layer along an affine schedule `t ↦ a i * t + b i`:
`(d/dt) U(t) = ∑_m a_m • (d/ds)|_{s = a_m t₀ + b_m} U(update (a·t₀+b) m s)`. -/
theorem hasDerivAt_evalAnsatzLayer_affine {n : ℕ} (slots : AnsatzLayer n)
    (a b : Fin slots.length → ℝ) (t₀ : ℝ) :
    let φ₀ : Fin slots.length → ℝ := fun i => a i * t₀ + b i
    ∃ D : Fin slots.length → Matrix (Reg n) (Reg n) ℂ,
      (∀ m : Fin slots.length,
        HasDerivAt (fun s : ℝ => (evalAnsatzLayer slots (Function.update φ₀ m s)).val)
          (D m) (φ₀ m)) ∧
      HasDerivAt (fun t : ℝ => (evalAnsatzLayer slots (fun i => a i * t + b i)).val)
        (∑ m : Fin slots.length, a m • D m) t₀ := by
  induction slots with
  | nil =>
    intro φ₀
    refine ⟨fun m => Fin.elim0 m, fun m => Fin.elim0 m, ?_⟩
    simpa [evalAnsatzLayer] using
      hasDerivAt_const t₀ (1 : Matrix (Reg n) (Reg n) ℂ)
  | cons s rest ih =>
    intro φ₀
    obtain ⟨Drest, hDrest_slot, hDrest_aff⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
    set Urest₀ : Matrix (Reg n) (Reg n) ℂ :=
      (evalAnsatzLayer rest (fun i => a i.succ * t₀ + b i.succ)).val
    set Uhead₀ : Matrix (Reg n) (Reg n) ℂ := (s.evalUnitary (φ₀ 0)).val
    have hhead_s :
        HasDerivAt (fun r : ℝ => (s.evalUnitary r).val)
          (((-Complex.I) • s.generator * expRot s.generator (φ₀ 0)) * s.fixedUnitary.val) (φ₀ 0) := by
      have he := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • s.generator) (φ₀ 0)
      exact he.mul_const s.fixedUnitary.val
    set D0 : Matrix (Reg n) (Reg n) ℂ :=
      Urest₀ * (((-Complex.I) • s.generator * expRot s.generator (φ₀ 0)) * s.fixedUnitary.val)
    let D : Fin (s :: rest).length → Matrix (Reg n) (Reg n) ℂ :=
      Fin.cases D0 (fun m' => Drest m' * Uhead₀)
    refine ⟨D, ?_, ?_⟩
    · intro m
      refine Fin.cases ?_ ?_ m
      · have hfun :
            (fun r : ℝ => (evalAnsatzLayer (s :: rest) (Function.update φ₀ 0 r)).val) =
              fun r : ℝ => Urest₀ * (s.evalUnitary r).val := by
          funext r
          change (evalAnsatzLayer rest (fun i => Function.update φ₀ 0 r i.succ)).val *
            (s.evalUnitary (Function.update φ₀ 0 r 0)).val = _
          have htail : (fun i : Fin rest.length => Function.update φ₀ 0 r i.succ) =
              fun i => a i.succ * t₀ + b i.succ :=
            funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) r φ₀
          rw [htail, Function.update_self]
        rw [hfun]
        simpa [D, D0] using hhead_s.const_mul Urest₀
      · intro m'
        have hfun :
            (fun r : ℝ => (evalAnsatzLayer (s :: rest) (Function.update φ₀ m'.succ r)).val) =
              fun r : ℝ => (evalAnsatzLayer rest
                (Function.update (fun i => a i.succ * t₀ + b i.succ) m' r)).val * Uhead₀ := by
          funext r
          change (evalAnsatzLayer rest (fun i => Function.update φ₀ m'.succ r i.succ)).val *
            (s.evalUnitary (Function.update φ₀ m'.succ r 0)).val = _
          have h0 : Function.update φ₀ m'.succ r 0 = φ₀ 0 :=
            Function.update_of_ne (Fin.succ_ne_zero m').symm r φ₀
          have htail : (fun i : Fin rest.length => Function.update φ₀ m'.succ r i.succ) =
              Function.update (fun i => a i.succ * t₀ + b i.succ) m' r := by
            funext i
            by_cases hi : i = m'
            · subst hi; simp
            · rw [Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                Function.update_of_ne hi]
          rw [h0, htail]
        rw [hfun]
        simpa [D] using (hDrest_slot m').mul_const Uhead₀
    · have hhead_t :
          HasDerivAt (fun t : ℝ => (s.evalUnitary (a 0 * t + b 0)).val)
            (a 0 • (((-Complex.I) • s.generator * expRot s.generator (φ₀ 0)) *
              s.fixedUnitary.val)) t₀ := by
        have hlin : HasDerivAt (fun t : ℝ => a 0 * t + b 0) (a 0) t₀ := by
          simpa using ((hasDerivAt_id' t₀).const_mul (a 0)).add_const (b 0)
        have hhead_s' : HasDerivAt (fun r : ℝ => (s.evalUnitary r).val)
            (((-Complex.I) • s.generator * expRot s.generator (φ₀ 0)) * s.fixedUnitary.val)
            (a 0 * t₀ + b 0) := hhead_s
        have hc := hhead_s'.scomp t₀ hlin
        simpa [Function.comp_def] using hc
      have hmul : HasDerivAt (fun t : ℝ => (evalAnsatzLayer (s :: rest) (fun i => a i * t + b i)).val)
          ((∑ m : Fin rest.length, a m.succ • Drest m) * Uhead₀ +
            Urest₀ * (a 0 • (((-Complex.I) • s.generator * expRot s.generator (φ₀ 0)) *
              s.fixedUnitary.val))) t₀ := hDrest_aff.mul hhead_t
      convert hmul using 1
      change ∑ m : Fin (rest.length + 1), a m • D m = _
      rw [Fin.sum_univ_succ, Finset.sum_mul]
      simp only [D, Fin.cases_zero, Fin.cases_succ, D0, Matrix.mul_smul, Matrix.smul_mul]
      rw [add_comm]

/-- Helper: conjugate transpose is `ℝ`-linear, so `HasDerivAt f f' t₀` implies
`HasDerivAt (fun t => (f t)ᴴ) (f'ᴴ) t₀`. -/
private theorem hasDerivAt_conjTranspose {n : ℕ}
    {f : ℝ → Matrix (Reg n) (Reg n) ℂ} {f' : Matrix (Reg n) (Reg n) ℂ} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t : ℝ => (f t)ᴴ) (f'ᴴ) t₀ := by
  let L : Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] Matrix (Reg n) (Reg n) ℂ :=
    { toFun := fun X => Xᴴ
      map_add' := fun X Y => Matrix.conjTranspose_add X Y
      map_smul' := fun r X => by
        rw [Matrix.conjTranspose_smul, RingHom.id_apply, star_trivial] }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hf

/-- **Exact calculus chain rule for affine-tied schedules on `NoisyCircuit n L` (`c014`, Remark 1)**:
For ANY affine parameter schedule `sched t l m = slope l m * t + offset l m`, the total derivative
of `t ↦ C.noisyCost O (sched t) ρ₀` at `t₀` exists and equals
`∑ l : Fin L, ∑ m : Fin (C.layers l).length, slope l m * ∂_{lm} C̃(sched t₀)`. -/
theorem hasDerivAt_noisyCircuit_affine_tied {n L : ℕ} (C : NoisyCircuit n L)
    (O : Matrix (Reg n) (Reg n) ℂ) (ρ₀ : MState (Reg n))
    (slope offset : (l : Fin L) → Fin (C.layers l).length → ℝ) (t₀ : ℝ) :
    let sched : ℝ → (l : Fin L) → Fin (C.layers l).length → ℝ :=
      fun t l m => slope l m * t + offset l m
    HasDerivAt (fun t : ℝ => C.noisyCost O (sched t) ρ₀)
      (∑ l : Fin L, ∑ m : Fin (C.layers l).length,
        slope l m *
          deriv (fun s : ℝ => C.noisyCost O (C.updateParam (sched t₀) l m s) ρ₀)
            (sched t₀ l m)) t₀ := by
  intro sched
  let hnoiseLin (ν : LocalPauliNoiseSpec n) :
      Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
    { toFun := fun X => tensorPauliChannel ν.qX ν.qY ν.qZ X
      map_add' := fun X Y => by
        unfold tensorPauliChannel; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← add_smul]; congr 1; unfold pauliCoefficient
        rw [Matrix.mul_add, Matrix.trace_add]; ring
      map_smul' := fun c X => by
        unfold tensorPauliChannel; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [RingHom.id_apply, smul_smul]; congr 1; unfold pauliCoefficient
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring }
  have hstate :
      ∀ (k : ℕ) (hk : k ≤ L),
        ∃ M : (l : Fin L) → Fin (C.layers l).length → Matrix (Reg n) (Reg n) ℂ,
          (∀ (l : Fin L) (m : Fin (C.layers l).length),
            l.1 < k →
            HasDerivAt (fun s : ℝ => (C.stateAfter (C.updateParam (sched t₀) l m s) ρ₀ k hk).m)
              (M l m) (sched t₀ l m)) ∧
          HasDerivAt (fun t : ℝ => (C.stateAfter (sched t) ρ₀ k hk).m)
            (∑ l : Fin L, if l.1 < k then ∑ m : Fin (C.layers l).length, slope l m • M l m else 0)
            t₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0, fun l _ hlt => absurd hlt (Nat.not_lt_zero _), ?_⟩
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      exact hasDerivAt_const t₀ ((C.noise 0).toCPTPMap ρ₀).m
    | succ k ih =>
      intro hk
      obtain ⟨Mprev, hMprev_slot, hMprev_aff⟩ := ih (Nat.le_of_succ_le hk)
      set lk : Fin L := ⟨k, hk⟩
      set νnext := C.noise ⟨k + 1, Nat.succ_lt_succ hk⟩
      set Nlin := hnoiseLin νnext
      set U₀ := evalAnsatzLayer (C.layers lk) (sched t₀ lk)
      set X₀ := (C.stateAfter (sched t₀) ρ₀ k (Nat.le_of_succ_le hk)).m
      obtain ⟨D, hD_slot, hD_aff⟩ :=
        hasDerivAt_evalAnsatzLayer_affine (C.layers lk) (slope lk) (offset lk) t₀
      let M : (l : Fin L) → Fin (C.layers l).length → Matrix (Reg n) (Reg n) ℂ :=
        fun l m =>
          if hEq : l = lk then
            Nlin (D (hEq ▸ m) * X₀ * U₀.valᴴ + U₀.val * X₀ * (D (hEq ▸ m))ᴴ)
          else
            Nlin (U₀.val * Mprev l m * U₀.valᴴ)
      refine ⟨M, ?_, ?_⟩
      · intro l m hlt
        have hstep_m (φ : (j : Fin L) → Fin (C.layers j).length → ℝ) :
            (C.stateAfter φ ρ₀ (k + 1) hk).m =
              Nlin ((evalAnsatzLayer (C.layers lk) (φ lk)).val *
                (C.stateAfter φ ρ₀ k (Nat.le_of_succ_le hk)).m *
                (evalAnsatzLayer (C.layers lk) (φ lk)).valᴴ) := by
          change (νnext.toCPTPMap ((C.stateAfter φ ρ₀ k (Nat.le_of_succ_le hk)).uConj
            (evalAnsatzLayer (C.layers lk) (φ lk)))).m = _
          rw [νnext.toCPTPMap_apply_m]; rfl
        simp_rw [hstep_m]
        by_cases hEq : l = lk
        · subst hEq
          have hprev_const (s : ℝ) :
              (C.stateAfter (C.updateParam (sched t₀) lk m s) ρ₀ k (Nat.le_of_succ_le hk)).m = X₀ := by
            rw [C.stateAfter_updateParam_of_le (sched t₀) ρ₀ lk m s k (Nat.le_of_succ_le hk) le_rfl]
          have hupd (s : ℝ) : C.updateParam (sched t₀) lk m s lk = Function.update (sched t₀ lk) m s :=
            Function.update_self lk _ (sched t₀)
          simp_rw [hprev_const, hupd]
          have hL := (hD_slot m).mul_const X₀
          have hR := hasDerivAt_conjTranspose (hD_slot m)
          have hprod := hL.mul hR
          have h0 : Function.update (sched t₀ lk) m (sched t₀ lk m) = sched t₀ lk :=
            Function.update_eq_self m (sched t₀ lk)
          have hd' : HasDerivAt (fun s : ℝ =>
                ((evalAnsatzLayer (C.layers lk) (Function.update (sched t₀ lk) m s)).val * X₀) *
                  (evalAnsatzLayer (C.layers lk) (Function.update (sched t₀ lk) m s)).valᴴ)
                (D m * X₀ * U₀.valᴴ + U₀.val * X₀ * (D m)ᴴ) (sched t₀ lk m) := by
            convert hprod using 1; rw [h0]
          simpa [M] using hasDerivAt_linearMap_matrix Nlin hd'
        · have hlt' : l.1 < k := by
            have hne : l.1 ≠ k := fun h => hEq (Fin.ext h)
            omega
          have hupd (s : ℝ) : C.updateParam (sched t₀) l m s lk = sched t₀ lk :=
            Function.update_of_ne (Ne.symm hEq) _ (sched t₀)
          simp_rw [hupd]
          have hd := ((hMprev_slot l m hlt').const_mul U₀.val).mul_const U₀.valᴴ
          have hd2 := hasDerivAt_linearMap_matrix Nlin hd
          simpa [M, hEq] using hd2
      · have hstep_m (t : ℝ) :
            (C.stateAfter (sched t) ρ₀ (k + 1) hk).m =
              Nlin ((evalAnsatzLayer (C.layers lk) (sched t lk)).val *
                (C.stateAfter (sched t) ρ₀ k (Nat.le_of_succ_le hk)).m *
                (evalAnsatzLayer (C.layers lk) (sched t lk)).valᴴ) := by
          change (νnext.toCPTPMap ((C.stateAfter (sched t) ρ₀ k (Nat.le_of_succ_le hk)).uConj
            (evalAnsatzLayer (C.layers lk) (sched t lk)))).m = _
          rw [νnext.toCPTPMap_apply_m]; rfl
        simp_rw [hstep_m]
        have hU_t : HasDerivAt (fun t : ℝ => (evalAnsatzLayer (C.layers lk) (sched t lk)).val)
            (∑ m : Fin (C.layers lk).length, slope lk m • D m) t₀ := hD_aff
        have hUX := hU_t.mul hMprev_aff
        have hUXU := hUX.mul (hasDerivAt_conjTranspose hU_t)
        have hN := hasDerivAt_linearMap_matrix Nlin hUXU
        convert hN using 1
        have hsplit_sum :
            (∑ l : Fin L, if l.1 < k + 1 then ∑ m : Fin (C.layers l).length, slope l m • M l m else 0) =
            (∑ m : Fin (C.layers lk).length, slope lk m • M lk m) +
            (∑ l : Fin L, if l.1 < k then ∑ m : Fin (C.layers l).length, slope l m • M l m else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lk)]
          have hlk_lt : lk.1 < k + 1 := Nat.lt_succ_self k
          have hlk_nlt : ¬ lk.1 < k := Nat.lt_irrefl k
          simp only [hlk_lt, ↓reduceIte]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lk)]
          simp only [hlk_nlt, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hne : l.1 ≠ k := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
          by_cases hlt : l.1 < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬ l.1 < k + 1 := by omega
            simp [hlt, hnot]
        rw [hsplit_sum]
        have hpart1 :
            ∑ m : Fin (C.layers lk).length, slope lk m • M lk m =
              Nlin ((∑ m : Fin (C.layers lk).length, slope lk m • D m) * X₀ * U₀.valᴴ +
                U₀.val * X₀ * (∑ m : Fin (C.layers lk).length, slope lk m • D m)ᴴ) := by
          have hsm (r : ℝ) (Y : Matrix (Reg n) (Reg n) ℂ) :
              Nlin (r • Y) = r • Nlin Y := by
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
              map_smul]
          rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.conjTranspose_sum, Matrix.mul_sum,
            ← Finset.sum_add_distrib, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [M, ↓reduceDIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
            star_trivial, ← smul_add, hsm]
        have hpart2 :
            (∑ l : Fin L, if l.1 < k then ∑ m : Fin (C.layers l).length, slope l m • M l m else 0) =
              Nlin (U₀.val *
                (∑ l : Fin L, if l.1 < k then ∑ m : Fin (C.layers l).length, slope l m • Mprev l m else 0) *
                U₀.valᴴ) := by
          have hsm (r : ℝ) (Y : Matrix (Reg n) (Reg n) ℂ) :
              Nlin (r • Y) = r • Nlin Y := by
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
              map_smul]
          rw [Matrix.mul_sum, Matrix.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hlt : l.1 < k
          · have hne : l ≠ lk := fun h => by have := congrArg Fin.val h; dsimp only [lk] at this; omega
            simp only [hlt, ↓reduceIte]
            rw [Matrix.mul_sum, Matrix.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [M, hne, ↓reduceDIte, Matrix.mul_smul, Matrix.smul_mul, hsm]
          · simp [hlt]
        rw [hpart1, hpart2, ← map_add, Matrix.add_mul]
        congr 1
        dsimp only [Pi.mul_apply, U₀, X₀]
        abel
  obtain ⟨M, hM_slot, hM_aff⟩ := hstate L le_rfl
  have hcost_aff := hasDerivAt_re_trace_mul O hM_aff
  change HasDerivAt (fun t : ℝ => (Matrix.trace (O * (C.stateAfter (sched t) ρ₀ L le_rfl).m)).re) _ t₀
  convert hcost_aff using 1
  have hsum_re :
      (Matrix.trace (O * ∑ l : Fin L,
        if l.1 < L then ∑ m : Fin (C.layers l).length, slope l m • M l m else 0)).re =
      ∑ l : Fin L, ∑ m : Fin (C.layers l).length,
        slope l m * (Matrix.trace (O * M l m)).re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [l.2, ↓reduceIte, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [hsum_re]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  congr 1
  exact (hasDerivAt_re_trace_mul O (hM_slot l m l.2)).deriv

/-- **Unconditional Remark 1 on concrete `NoisyCircuit n L` (`c014`, Eqs. 15–16, 108–112)**:
For ANY affine-tied parameter schedule `sched t l m = slope l m * t + offset l m` (such as shared
parameters across `g` slots where `slope = 1` on tied slots and `0` elsewhere), the exact total
calculus derivative satisfies:
`|(d/dt) C̃(sched t)| ≤ (∑ l m, |slope l m| · ‖η_{lm}‖₁) · √(8 ln 2) · N_O · ‖ω‖_∞ · √n · q · (1 - 4 pMin)^(L / 2)`. -/
theorem remark1_noisyCircuit_affine_tied_deriv_bound {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (ρ₀ : MState (Reg n))
    (slope offset : (l : Fin L) → Fin (C.layers l).length → ℝ) (t₀ : ℝ) :
    let O := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    let sched : ℝ → (l : Fin L) → Fin (C.layers l).length → ℝ :=
      fun t l m => slope l m * t + offset l m
    |deriv (fun t : ℝ => C.noisyCost O (sched t) ρ₀) t₀| ≤
      (∑ l : Fin L, ∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) *
        (Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
          q * (1 - 4 * pMin) ^ ((L : ℝ) / 2)) := by
  intro O sched
  rw [(hasDerivAt_noisyCircuit_affine_tied C O ρ₀ slope offset t₀).deriv]
  set G : ℝ := Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
    q * (1 - 4 * pMin) ^ ((L : ℝ) / 2)
  calc |∑ l : Fin L, ∑ m : Fin (C.layers l).length,
          slope l m * deriv (fun s => C.noisyCost O (C.updateParam (sched t₀) l m s) ρ₀) (sched t₀ l m)|
      ≤ ∑ l : Fin L, |∑ m : Fin (C.layers l).length,
          slope l m * deriv (fun s => C.noisyCost O (C.updateParam (sched t₀) l m s) ρ₀) (sched t₀ l m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin L, ∑ m : Fin (C.layers l).length,
          |slope l m * deriv (fun s => C.noisyCost O (C.updateParam (sched t₀) l m s) ρ₀) (sched t₀ l m)| :=
        Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin L, ∑ m : Fin (C.layers l).length,
          |slope l m| * (((C.layers l).get m).etaL1 * G) := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hth := theorem1_noisyCircuit_deriv_unconditional C c₀ S hS ω hω hq0 hq1 hXL hYL hZL
          hmin hmin0 hdep (sched t₀) ρ₀ l m
        exact hth.trans (le_of_eq (by dsimp [G]; ring))
    _ = (∑ l : Fin L, ∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) * G := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring

/-! ### Unconditional Proposition 1 (readout noise, `c016`) and Remark 4 (training dataset sum, `c021`) -/

/-- Noisy cost under additional independent symmetric local bit-flip readout noise with contraction
parameter `qM ∈ [0, 1]` (flip probability `(1 - qM) / 2`, Proposition 1 / Eqs. 17–18, 130–150). -/
noncomputable def NoisyCircuit.readoutCost {n L : ℕ} (C : NoisyCircuit n L)
    {qM : ℝ} (hqM0 : 0 ≤ qM) (hqM1 : qM ≤ 1)
    (O : Matrix (Reg n) (Reg n) ℂ)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) : ℝ :=
  (Matrix.trace (O *
    ((LocalPauliNoiseSpec.depolarizing n (1 - qM) (by linarith) (by linarith)).toCPTPMap
      (C.finalState θ ρ₀)).m)).re

/-- **Unconditional Proposition 1 on concrete `NoisyCircuit n L` (`c016`, Eqs. 17–18, 130–150)**:
Independent symmetric local bit-flip readout noise with parameter `qM ∈ [0, 1]` multiplies BOTH the
centered cost deviation AND the exact calculus partial derivative by `qM ^ wMin`, where `wMin` is
the minimum Pauli weight among all non-identity strings in `S`. -/
theorem proposition1_noisyCircuit_readout_unconditional {n L : ℕ} (C : NoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (wMin : ℕ)
    (hS : ∀ w ∈ S, w ≠ 0 ∧ wMin ≤ pauliWeight w)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q qM pMin : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqM0 : 0 ≤ qM) (hqM1 : qM ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (θ : (l : Fin L) → Fin (C.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    let O := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    |C.readoutCost hqM0 hqM1 O θ ρ₀ - c₀| ≤
      qM ^ wMin * Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        q * (1 - 4 * pMin) ^ ((L : ℝ) / 2) ∧
    ∀ (l₀ : Fin L) (m₀ : Fin (C.layers l₀).length),
      |deriv (fun t : ℝ => C.readoutCost hqM0 hqM1 O (C.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
        qM ^ wMin * Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax *
          ((C.layers l₀).get m₀).etaL1 * Real.sqrt (n : ℝ) *
          q * (1 - 4 * pMin) ^ ((L : ℝ) / 2) := by
  intro O
  set ω' : (Fin n → Fin 4) → ℝ := fun w => qM ^ pauliWeight w * ω w
  set O' : Matrix (Reg n) (Reg n) ℂ :=
    (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω'
  have hread_eq (φ : (l : Fin L) → Fin (C.layers l).length → ℝ) :
      C.readoutCost hqM0 hqM1 O φ ρ₀ = C.noisyCost O' φ ρ₀ := by
    unfold NoisyCircuit.readoutCost NoisyCircuit.noisyCost
    set Dm := LocalPauliNoiseSpec.depolarizing n (1 - qM) (by linarith) (by linarith)
    rw [Dm.toCPTPMap_apply_m, tensorPauliChannel_selfAdjoint]
    congr 3
    apply eq_of_pauliCoefficient_eq
    intro w
    rw [pauliCoefficient_tensorPauliChannel]
    have hD_eig : pauliChannelEigenvalue Dm.qX Dm.qY Dm.qZ w = qM ^ pauliWeight w := by
      unfold pauliChannelEigenvalue pauliWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => w j ≠ 0)]
      have h1 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0),
            pauliSiteRate Dm.qX Dm.qY Dm.qZ j (w j) =
          qM ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by
        calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0), qM := by
                refine Finset.prod_congr rfl fun j hj => ?_
                have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
                unfold pauliSiteRate; simp only [hne, ↓reduceIte]
                split_ifs <;> simp [Dm, LocalPauliNoiseSpec.depolarizing_qX,
                  LocalPauliNoiseSpec.depolarizing_qY, LocalPauliNoiseSpec.depolarizing_qZ]
          _ = qM ^ (Finset.univ.filter fun j : Fin n => w j ≠ 0).card := by simp
      have h2 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬w j ≠ 0),
            pauliSiteRate Dm.qX Dm.qY Dm.qZ j (w j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hz : w j = 0 := by simpa [Finset.mem_filter] using hj
        simp [pauliSiteRate, hz]
      rw [h1, h2, mul_one]
    rw [hD_eig]
    have hcoeff_add (f : (Fin n → Fin 4) → ℝ) :
        pauliCoefficient ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S f) w =
          (if w = 0 then (c₀ : ℂ) else 0) + (if w ∈ S then (f w : ℂ) else 0) := by
      have hlin :
          pauliCoefficient ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S f) w =
            pauliCoefficient ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ)) w +
              pauliCoefficient (pauliObservable S f) w := by
        unfold pauliCoefficient
        rw [Matrix.mul_add, Matrix.trace_add, mul_add]
      rw [hlin, pauliCoefficient_pauliObservable]
      congr 1
      unfold pauliCoefficient
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      have htrw : (pauliWord w).trace = if w = 0 then (2 : ℂ) ^ n else 0 := by
        have := trace_pauliWord_mul w (0 : Fin n → Fin 4)
        rw [pauliWord_zero, Matrix.mul_one] at this; exact this
      rw [htrw]
      by_cases hw : w = 0
      · subst hw; simp only [↓reduceIte]
        have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc (1 / 2 : ℂ) ^ n * ((c₀ : ℂ) * (2 : ℂ) ^ n)
            = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) * (c₀ : ℂ) := by ring
          _ = (c₀ : ℂ) := by rw [h1, one_mul]
      · simp [hw]
    rw [hcoeff_add ω, hcoeff_add ω']
    by_cases hw0 : w = 0
    · subst hw0
      have hnotS : (0 : Fin n → Fin 4) ∉ S := fun h => (hS 0 h).1 rfl
      have hwt0 : pauliWeight (0 : Fin n → Fin 4) = 0 := by simp [pauliWeight]
      simp [hnotS, hwt0]
    · simp only [hw0, ↓reduceIte, zero_add]
      by_cases hwS : w ∈ S
      · simp only [hwS, ↓reduceIte, ω']; push_cast; rfl
      · simp [hwS]
  have hω' : ∀ w ∈ S, |ω' w| ≤ qM ^ wMin * ωMax := fun w hw => by
    dsimp [ω']
    rw [abs_mul, abs_of_nonneg (pow_nonneg hqM0 _)]
    exact mul_le_mul (pow_le_pow_of_le_one hqM0 hqM1 (hS w hw).2) (hω w hw)
      (abs_nonneg _) (pow_nonneg hqM0 _)
  constructor
  · rw [hread_eq θ]
    have h1 := lemma1_noisyCircuit_unconditional C c₀ S (fun w hw => (hS w hw).1) ω' hω'
      hq0 hq1 hXL hYL hZL hmin hmin0 hdep θ ρ₀
    exact h1.trans (le_of_eq (by ring))
  · intro l₀ m₀
    have hfun : (fun t : ℝ => C.readoutCost hqM0 hqM1 O (C.updateParam θ l₀ m₀ t) ρ₀) =
        fun t : ℝ => C.noisyCost O' (C.updateParam θ l₀ m₀ t) ρ₀ :=
      funext fun t => hread_eq _
    rw [hfun]
    have h2 := theorem1_noisyCircuit_deriv_unconditional C c₀ S (fun w hw => (hS w hw).1) ω' hω'
      hq0 hq1 hXL hYL hZL hmin hmin0 hdep θ ρ₀ l₀ m₀
    exact h2.trans (le_of_eq (by ring))

/-- **Unconditional Remark 4 on concrete `NoisyCircuit n L` (`c021`, Eqs. 125–129)**:
For any finite training dataset `D : Finset I` with distinct inputs `ρs i` and observables
`O_i = c₀ i • I + pauliObservable (S i) (ω i)` evaluated through a common noisy circuit `C`
along any affine-tied parameter schedule `sched`, the exact total derivative of the dataset sum
`∑_{i ∈ D} C.noisyCost (O_i) (sched t) (ρs i)` satisfies the Remark 4 bound replacing
`N_O ‖ω‖_∞` with `∑_{i ∈ D} N_{O_i} ‖ω_i‖_∞`. -/
theorem remark4_noisyCircuit_training_sum_unconditional {I : Type*} {n L : ℕ}
    (C : NoisyCircuit n L) (D : Finset I)
    (c₀ : I → ℝ) (S : I → Finset (Fin n → Fin 4))
    (hS : ∀ i ∈ D, ∀ w ∈ S i, w ≠ 0)
    (ω : I → (Fin n → Fin 4) → ℝ) (ωMax : I → ℝ)
    (hω : ∀ i ∈ D, ∀ w ∈ S i, |ω i w| ≤ ωMax i)
    (ρs : I → MState (Reg n))
    {q pMin : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(C.noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(C.noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(C.noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (C.noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (slope offset : (l : Fin L) → Fin (C.layers l).length → ℝ) (t₀ : ℝ) :
    let O : I → Matrix (Reg n) (Reg n) ℂ :=
      fun i => (c₀ i : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable (S i) (ω i)
    let sched : ℝ → (l : Fin L) → Fin (C.layers l).length → ℝ :=
      fun t l m => slope l m * t + offset l m
    |deriv (fun t : ℝ => ∑ i ∈ D, C.noisyCost (O i) (sched t) (ρs i)) t₀| ≤
      (∑ l : Fin L, ∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) *
        Real.sqrt (8 * Real.log 2) * (∑ i ∈ D, ((S i).card : ℝ) * ωMax i) * Real.sqrt (n : ℝ) *
        q * (1 - 4 * pMin) ^ ((L : ℝ) / 2) := by
  intro O sched
  have hd_sum :
      HasDerivAt (fun t : ℝ => ∑ i ∈ D, C.noisyCost (O i) (sched t) (ρs i))
        (∑ i ∈ D, deriv (fun t : ℝ => C.noisyCost (O i) (sched t) (ρs i)) t₀) t₀ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hi := hasDerivAt_noisyCircuit_affine_tied C (O i) (ρs i) slope offset t₀
    dsimp only at hi
    rw [hi.deriv]
    exact hi
  rw [hd_sum.deriv]
  calc |∑ i ∈ D, deriv (fun t => C.noisyCost (O i) (sched t) (ρs i)) t₀|
      ≤ ∑ i ∈ D, |deriv (fun t => C.noisyCost (O i) (sched t) (ρs i)) t₀| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ D,
          (∑ l : Fin L, ∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) *
            (Real.sqrt (8 * Real.log 2) * ((S i).card : ℝ) * ωMax i * Real.sqrt (n : ℝ) *
              q * (1 - 4 * pMin) ^ ((L : ℝ) / 2)) :=
        Finset.sum_le_sum fun i hi =>
          remark1_noisyCircuit_affine_tied_deriv_bound C (c₀ i) (S i) (hS i hi) (ω i) (hω i hi)
            hq0 hq1 hXL hYL hZL hmin hmin0 hdep (ρs i) slope offset t₀
    _ = (∑ l : Fin L, ∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) *
          Real.sqrt (8 * Real.log 2) * (∑ i ∈ D, ((S i).card : ℝ) * ωMax i) * Real.sqrt (n : ℝ) *
          q * (1 - 4 * pMin) ^ ((L : ℝ) / 2) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring

/-! ## Section 5: Global Pauli noise and coherent unitaries (`c015`, Remark 2, Eqs. 113–117) -/

/-- Every unitary matrix on `Reg n` has `L2` operator norm at most `1`. -/
theorem opNorm_unitary_le_one {n : ℕ} {U : Matrix (Reg n) (Reg n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖Matrix.toEuclideanLin U x‖ ≤ ‖x‖
  have hsq : ‖Matrix.toEuclideanLin U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot :
        ((∑ i : Reg n, ‖(Matrix.toEuclideanLin U x) i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Reg n, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      have hlhs :
          ((∑ i : Reg n, ‖(Matrix.toEuclideanLin U x) i‖ ^ 2 : ℝ) : ℂ) =
          dotProduct (star (U *ᵥ x.ofLp)) (U *ᵥ x.ofLp) := by
        simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : star ((U *ᵥ x.ofLp) i) * (U *ᵥ x.ofLp) i =
            ((‖(U *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        exact hmul.symm
      have hrhs :
          ((∑ i : Reg n, ‖x i‖ ^ 2 : ℝ) : ℂ) = dotProduct (star x.ofLp) x.ofLp := by
        simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : star (x.ofLp i) * x.ofLp i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        exact hmul.symm
      rw [hlhs, hrhs, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one]
    exact_mod_cast hdot
  have h1 : ‖Matrix.toEuclideanLin U x‖ ^ 2 ≤ ‖x‖ ^ 2 := le_of_eq hsq
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U x), norm_nonneg x]

/-- Operator norm is invariant under unitary conjugation: `‖Vᴴ * A * V‖ ≤ ‖A‖`. -/
theorem opNorm_conj_unitary_le {n : ℕ} (V : Matrix.unitaryGroup (Reg n) ℂ)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    ‖V.valᴴ * A * V.val‖ ≤ ‖A‖ := by
  have hV : ‖V.val‖ ≤ 1 := opNorm_unitary_le_one V.2
  have hVh : ‖V.valᴴ‖ ≤ 1 := by
    have hm : V.valᴴ ∈ Matrix.unitaryGroup (Reg n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact V.2.1
    exact opNorm_unitary_le_one hm
  calc ‖V.valᴴ * A * V.val‖
      ≤ ‖V.valᴴ * A‖ * ‖V.val‖ := norm_mul_le _ _
    _ ≤ (‖V.valᴴ‖ * ‖A‖) * ‖V.val‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hVh (norm_nonneg A)) hV (norm_nonneg _) (by positivity)
    _ = ‖A‖ := by ring

/-- A global (possibly correlated across all `n` qubits) Pauli channel `𝒫(ρ) = ∑_u p_u P_u ρ P_u`
(Remark 2, Eq. 113–114). -/
structure GlobalPauliNoiseSpec (n : ℕ) where
  prob : (Fin n → Fin 4) → ℝ
  nonneg : ∀ u, 0 ≤ prob u
  sum_one : ∑ u : Fin n → Fin 4, prob u = 1

namespace GlobalPauliNoiseSpec

/-- Pauli-basis eigenvalue of `𝒫` on Pauli word `w`: `q_w = ∑_u p_u · (±1)`. -/
def eig {n : ℕ} (γ : GlobalPauliNoiseSpec n) (w : Fin n → Fin 4) : ℝ :=
  ∑ u : Fin n → Fin 4,
    γ.prob u * ∏ j : Fin n, if u j = 0 ∨ w j = 0 ∨ u j = w j then (1 : ℝ) else -1

theorem abs_eig_le_one {n : ℕ} (γ : GlobalPauliNoiseSpec n) (w : Fin n → Fin 4) :
    |γ.eig w| ≤ 1 := by
  unfold eig
  calc |∑ u : Fin n → Fin 4,
          γ.prob u * ∏ j : Fin n, if u j = 0 ∨ w j = 0 ∨ u j = w j then (1 : ℝ) else -1|
      ≤ ∑ u : Fin n → Fin 4,
          |γ.prob u * ∏ j : Fin n, if u j = 0 ∨ w j = 0 ∨ u j = w j then (1 : ℝ) else -1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : Fin n → Fin 4, γ.prob u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [abs_mul, abs_of_nonneg (γ.nonneg u), Finset.abs_prod]
        have h1 : ∏ j : Fin n, |(if u j = 0 ∨ w j = 0 ∨ u j = w j then (1 : ℝ) else -1)| = 1 :=
          Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num
        rw [h1, mul_one]
    _ = 1 := γ.sum_one

theorem eig_zero {n : ℕ} (γ : GlobalPauliNoiseSpec n) : γ.eig 0 = 1 := by
  unfold eig
  simp only [Pi.zero_apply, true_or, or_true, ↓reduceIte, Finset.prod_const_one, mul_one]
  exact γ.sum_one

/-- Diagonal Pauli-basis matrix action `𝒫(A) = ∑_w (eig w * pauliCoefficient A w) P_w`. -/
noncomputable def applyMatrix {n : ℕ} (γ : GlobalPauliNoiseSpec n)
    (A : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ w : Fin n → Fin 4, ((γ.eig w : ℂ) * pauliCoefficient A w) • pauliWord w

theorem pauliCoefficient_applyMatrix {n : ℕ} (γ : GlobalPauliNoiseSpec n)
    (A : Matrix (Reg n) (Reg n) ℂ) (u : Fin n → Fin 4) :
    pauliCoefficient (γ.applyMatrix A) u = (γ.eig u : ℂ) * pauliCoefficient A u := by
  unfold pauliCoefficient applyMatrix
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.sum_eq_single u]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
    simp only [↓reduceIte]
    have h1 : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (1 / 2 : ℂ) ^ n * ((γ.eig u : ℂ) * pauliCoefficient A u * (2 : ℂ) ^ n)
        = ((1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n) * ((γ.eig u : ℂ) * pauliCoefficient A u) := by ring
      _ = (γ.eig u : ℂ) * pauliCoefficient A u := by rw [h1, one_mul]
  · intro w _ hwu
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliWord_mul]
    simp only [Ne.symm hwu, ↓reduceIte, mul_zero]
  · intro hu; exact absurd (Finset.mem_univ u) hu

theorem kraus_eq_applyMatrix {n : ℕ} (γ : GlobalPauliNoiseSpec n)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    ∑ u : Fin n → Fin 4,
      ((Real.sqrt (γ.prob u) : ℂ) • pauliWord u) * A *
        ((Real.sqrt (γ.prob u) : ℂ) • pauliWord u)ᴴ =
      γ.applyMatrix A := by
  have h1 :
      ∑ u : Fin n → Fin 4,
        ((Real.sqrt (γ.prob u) : ℂ) • pauliWord u) * A *
          ((Real.sqrt (γ.prob u) : ℂ) • pauliWord u)ᴴ =
      ∑ u : Fin n → Fin 4, (γ.prob u : ℂ) • (pauliWord u * A * pauliWord u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.conjTranspose_smul, word_adjoint, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (γ.nonneg u)]
  rw [h1]
  conv_lhs => rw [matrix_eq_sum_pauliCoefficient A]
  unfold applyMatrix
  have hpb (a b : Fin 4) :
      pauliBool a * pauliBool b * pauliBool a =
        ((if a = 0 ∨ b = 0 ∨ a = b then (1 : ℝ) else -1) : ℂ) • pauliBool b := by
    fin_cases a <;> fin_cases b <;>
      ext i j <;> cases i <;> cases j <;>
      simp [Matrix.mul_apply, pauliBool, pauliYBool, PauliX, PauliZ, permMatrix]
  have hconj (u w : Fin n → Fin 4) :
      pauliWord u * pauliWord w * pauliWord u =
        ((∏ j : Fin n, if u j = 0 ∨ w j = 0 ∨ u j = w j then (1 : ℝ) else -1 : ℝ) : ℂ) •
          pauliWord w := by
    ext x y
    simp only [Matrix.mul_apply, pauliWord, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_prod]
    have hL :
        ∑ z : Reg n,
          (∑ t : Reg n, (∏ j : Fin n, pauliBool (u j) (x j) (t j)) *
            (∏ j : Fin n, pauliBool (w j) (t j) (z j))) *
          (∏ j : Fin n, pauliBool (u j) (z j) (y j)) =
        ∏ j : Fin n, (pauliBool (u j) * pauliBool (w j) * pauliBool (u j)) (x j) (y j) := by
      have hs1 (z : Reg n) :
          (∑ t : Reg n, (∏ j : Fin n, pauliBool (u j) (x j) (t j)) *
            (∏ j : Fin n, pauliBool (w j) (t j) (z j))) =
          ∏ j : Fin n, (pauliBool (u j) * pauliBool (w j)) (x j) (z j) := by
        simp_rw [← Finset.prod_mul_distrib]
        simpa [Matrix.mul_apply] using
          (Fintype.prod_sum (fun j b => pauliBool (u j) (x j) b * pauliBool (w j) b (z j))).symm
      simp_rw [hs1, ← Finset.prod_mul_distrib]
      simpa [Matrix.mul_apply] using
        (Fintype.prod_sum (fun j b =>
          (pauliBool (u j) * pauliBool (w j)) (x j) b * pauliBool (u j) b (y j))).symm
    rw [hL]
    simp_rw [hpb, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
  calc ∑ u : Fin n → Fin 4, (γ.prob u : ℂ) •
        (pauliWord u * (∑ w : Fin n → Fin 4, pauliCoefficient A w • pauliWord w) * pauliWord u)
      = ∑ w : Fin n → Fin 4, pauliCoefficient A w •
          ∑ u : Fin n → Fin 4, (γ.prob u : ℂ) • (pauliWord u * pauliWord w * pauliWord u) := by
          trans (∑ u : Fin n → Fin 4, ∑ w : Fin n → Fin 4,
            pauliCoefficient A w • ((γ.prob u : ℂ) • (pauliWord u * pauliWord w * pauliWord u)))
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => by rw [Finset.smul_sum]
    _ = ∑ w : Fin n → Fin 4, ((γ.eig w : ℂ) * pauliCoefficient A w) • pauliWord w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp_rw [hconj, smul_smul, ← Finset.sum_smul, ← Complex.ofReal_mul,
            ← Complex.ofReal_sum]
          rw [smul_smul, mul_comm]; rfl

/-- Bundled `CPTPMap` for a global Pauli channel. -/
noncomputable def toCPTPMap {n : ℕ} (γ : GlobalPauliNoiseSpec n) : CPTPMap (Reg n) (Reg n) :=
  CPTPMap.of_kraus_CPTPMap
    (fun u : Fin n → Fin 4 => (Real.sqrt (γ.prob u) : ℂ) • pauliWord u)
    (by
      have h1 :
          ∑ u : Fin n → Fin 4,
            ((Real.sqrt (γ.prob u) : ℂ) • pauliWord u)ᴴ *
              ((Real.sqrt (γ.prob u) : ℂ) • pauliWord u) =
          ∑ u : Fin n → Fin 4, (γ.prob u : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu := word_unitary u
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
        rw [Matrix.conjTranspose_smul, word_adjoint, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (γ.nonneg u), hu]
      rw [h1, ← Finset.sum_smul, ← Complex.ofReal_sum, γ.sum_one, Complex.ofReal_one, one_smul])

theorem toCPTPMap_apply_m {n : ℕ} (γ : GlobalPauliNoiseSpec n) (ρ : MState (Reg n)) :
    (γ.toCPTPMap ρ).m = γ.applyMatrix ρ.m := by
  rw [CPTPMap.mat_coe_eq_apply_mat]
  simpa [toCPTPMap, CPTPMap.of_kraus_CPTPMap, HPMap.map, MatrixMap.of_kraus] using
    γ.kraus_eq_applyMatrix ρ.m

theorem toCPTPMap_M_eq_sum_uConj {n : ℕ} (γ : GlobalPauliNoiseSpec n) (ρ : MState (Reg n)) :
    (γ.toCPTPMap ρ).M =
      ∑ u : Fin n → Fin 4, γ.prob u • (ρ.uConj ⟨pauliWord u, word_unitary u⟩).M := by
  apply Subtype.ext
  change (γ.toCPTPMap ρ).m =
    (∑ u : Fin n → Fin 4, γ.prob u • (ρ.uConj ⟨pauliWord u, word_unitary u⟩).M).mat
  rw [HermitianMat.mat_finset_sum, γ.toCPTPMap_apply_m, ← γ.kraus_eq_applyMatrix ρ.m]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [HermitianMat.mat_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (γ.nonneg u), RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem toCPTPMap_uniform {n : ℕ} (γ : GlobalPauliNoiseSpec n) :
    γ.toCPTPMap (MState.uniform (d := Reg n)) = MState.uniform := by
  apply MState.ext_m
  apply eq_of_pauliCoefficient_eq
  intro w
  rw [γ.toCPTPMap_apply_m, γ.pauliCoefficient_applyMatrix]
  have hunif : (MState.uniform (d := Reg n)).m =
      ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
    ext x y
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs
    · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
      change ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ) = (1 / 2 : ℂ) ^ n
      simp [ProbDistribution.uniform, hcard]
    · rfl
  by_cases hw : w = 0
  · subst hw; rw [γ.eig_zero, Complex.ofReal_one, one_mul]
  · have hcoeff0 : pauliCoefficient (MState.uniform (d := Reg n)).m w = 0 := by
      rw [hunif]; unfold pauliCoefficient
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      have htrw : (pauliWord w).trace = 0 := by
        have := trace_pauliWord_mul w (0 : Fin n → Fin 4)
        rw [pauliWord_zero, Matrix.mul_one] at this; simp [hw] at this; exact this
      rw [htrw, mul_zero, mul_zero]
    rw [hcoeff0, mul_zero]

theorem applyMatrix_selfAdjoint {n : ℕ} (γ : GlobalPauliNoiseSpec n)
    (O A : Matrix (Reg n) (Reg n) ℂ) :
    Matrix.trace (O * γ.applyMatrix A) = Matrix.trace (γ.applyMatrix O * A) := by
  have hL : Matrix.trace (O * γ.applyMatrix A) =
      ∑ w : Fin n → Fin 4, (γ.eig w : ℂ) * pauliCoefficient A w * Matrix.trace (pauliWord w * O) := by
    unfold applyMatrix; rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm O (pauliWord w)]
  have hR : Matrix.trace (γ.applyMatrix O * A) =
      ∑ w : Fin n → Fin 4, (γ.eig w : ℂ) * pauliCoefficient O w * Matrix.trace (pauliWord w * A) := by
    unfold applyMatrix; rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun w _ => by unfold pauliCoefficient; ring

/-- Data processing of `relEnt₂` under ANY global Pauli channel `γ`. -/
theorem relEnt₂_le {n : ℕ} (γ : GlobalPauliNoiseSpec n) (ρ : MState (Reg n)) :
    relEnt₂ (γ.toCPTPMap ρ) ≤ relEnt₂ ρ := by
  have h := relEnt₂_convex_finset Finset.univ γ.prob
    (fun u => ρ.uConj ⟨pauliWord u, word_unitary u⟩) (γ.toCPTPMap ρ)
    (fun u _ => γ.nonneg u) γ.sum_one (γ.toCPTPMap_M_eq_sum_uConj ρ)
  refine h.trans (le_of_eq ?_)
  simp_rw [relEnt₂_uConj, ← Finset.sum_mul, γ.sum_one, one_mul]

/-- Data processing of `sandwichedD2` under ANY global Pauli channel `γ`. -/
theorem sandwichedD2_le {n : ℕ} (γ : GlobalPauliNoiseSpec n) (ρ : MState (Reg n)) :
    sandwichedD2 (γ.toCPTPMap ρ) ≤ sandwichedD2 ρ := by
  unfold sandwichedD2
  have hpos : 0 < (2 : ℝ) ^ n * ((γ.toCPTPMap ρ).m * (γ.toCPTPMap ρ).m).trace.re :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by
      have := mul_le_mul_of_nonneg_left (purity_bounds (γ.toCPTPMap ρ)).1
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rwa [mul_one_div_cancel (by positivity)] at this)
  refine Real.logb_le_logb_of_le (by norm_num) hpos ?_
  rw [purity_eq_pauli_sum, purity_eq_pauli_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  rw [γ.toCPTPMap_apply_m, γ.pauliCoefficient_applyMatrix, Complex.re_ofReal_mul, mul_pow]
  have hsq : γ.eig w ^ 2 ≤ 1 := by
    have := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (γ.abs_eig_le_one w)
    simpa [sq_abs] using this
  nlinarith [sq_nonneg (pauliCoefficient ρ.m w).re]

end GlobalPauliNoiseSpec

/-- Extended noisy variational circuit incorporating per-layer local Pauli noise `𝒩_i`, global
diagonal Pauli noise `𝒫_i`, and coherent unitary errors `𝒱_i` (`𝒩̃_i = 𝒱_i ∘ 𝒫_i ∘ 𝒩_i`,
Remark 2, Eqs. 113–117). -/
structure ExtendedNoisyCircuit (n L : ℕ) where
  layers : Fin L → AnsatzLayer n
  locNoise : Fin (L + 1) → LocalPauliNoiseSpec n
  globNoise : Fin (L + 1) → GlobalPauliNoiseSpec n
  coherentU : Fin (L + 1) → Matrix.unitaryGroup (Reg n) ℂ

namespace ExtendedNoisyCircuit

/-- Single extended noise step `𝒩̃_l(ρ) = 𝒱_l(𝒫_l(𝒩_l(ρ)))`. -/
noncomputable def applyNoiseStep {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (l : Fin (L + 1)) (ρ : MState (Reg n)) : MState (Reg n) :=
  ((E.globNoise l).toCPTPMap ((E.locNoise l).toCPTPMap ρ)).uConj (E.coherentU l)

/-- Underlying `ℂ`-linear matrix map of `applyNoiseStep`. -/
noncomputable def applyNoiseStepLin {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (l : Fin (L + 1)) : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
  let ν := E.locNoise l
  let γ := E.globNoise l
  let V := E.coherentU l
  { toFun := fun X => V.val * γ.applyMatrix (tensorPauliChannel ν.qX ν.qY ν.qZ X) * V.valᴴ
    map_add' := fun X Y => by
      have h1 : tensorPauliChannel ν.qX ν.qY ν.qZ (X + Y) =
          tensorPauliChannel ν.qX ν.qY ν.qZ X + tensorPauliChannel ν.qX ν.qY ν.qZ Y := by
        unfold tensorPauliChannel; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← add_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_add, Matrix.trace_add]; ring
      have h2 (A B : Matrix (Reg n) (Reg n) ℂ) : γ.applyMatrix (A + B) = γ.applyMatrix A + γ.applyMatrix B := by
        unfold GlobalPauliNoiseSpec.applyMatrix; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← add_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_add, Matrix.trace_add]; ring
      rw [h1, h2, Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c X => by
      have h1 : tensorPauliChannel ν.qX ν.qY ν.qZ (c • X) =
          c • tensorPauliChannel ν.qX ν.qY ν.qZ X := by
        unfold tensorPauliChannel; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [smul_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
      have h2 (A : Matrix (Reg n) (Reg n) ℂ) : γ.applyMatrix (c • A) = c • γ.applyMatrix A := by
        unfold GlobalPauliNoiseSpec.applyMatrix; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [smul_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
      simp only [RingHom.id_apply, h1, h2, Matrix.mul_smul, Matrix.smul_mul] }

theorem applyNoiseStep_m {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (l : Fin (L + 1)) (ρ : MState (Reg n)) :
    (E.applyNoiseStep l ρ).m = E.applyNoiseStepLin l ρ.m := by
  change (E.coherentU l).val * ((E.globNoise l).toCPTPMap ((E.locNoise l).toCPTPMap ρ)).m *
    (E.coherentU l).valᴴ = _
  rw [(E.globNoise l).toCPTPMap_apply_m, (E.locNoise l).toCPTPMap_apply_m]
  rfl

/-- Propagate `ρ₀` through the first `k` ansatz layers and `k + 1` extended noise steps. -/
noncomputable def stateAfter {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    (k : ℕ) → k ≤ L → MState (Reg n)
  | 0, _ => E.applyNoiseStep 0 ρ₀
  | k + 1, hk =>
      let prev := E.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)
      let U := evalAnsatzLayer (E.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)
      E.applyNoiseStep ⟨k + 1, Nat.succ_lt_succ hk⟩ (prev.uConj U)

/-- Final state after all `L` ansatz layers and `L + 1` extended noise steps. -/
noncomputable def finalState {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n)) : MState (Reg n) :=
  E.stateAfter θ ρ₀ L le_rfl

/-- State immediately before the final extended noise step `𝒩̃_L`. -/
noncomputable def preFinalState {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n)) : MState (Reg n) :=
  match L with
  | 0 => ρ₀
  | L' + 1 =>
      let prev := E.stateAfter θ ρ₀ L' (Nat.le_succ L')
      let U := evalAnsatzLayer (E.layers ⟨L', Nat.lt_succ_self L'⟩) (θ ⟨L', Nat.lt_succ_self L'⟩)
      prev.uConj U

theorem finalState_eq_noise_preFinalState {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    E.finalState θ ρ₀ = E.applyNoiseStep (Fin.last L) (E.preFinalState θ ρ₀) := by
  cases L with
  | zero => rfl
  | succ L' => rfl

/-- Noisy cost `C̃(θ) = Re Tr(O · E.finalState θ ρ₀)` for an extended noisy circuit. -/
noncomputable def noisyCost {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (O : Matrix (Reg n) (Reg n) ℂ)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n)) : ℝ :=
  (Matrix.trace (O * (E.finalState θ ρ₀).m)).re

/-- Update a single parameter at layer `l₀`, slot `m₀`. -/
def updateParam {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ)
    (l₀ : Fin L) (m₀ : Fin (E.layers l₀).length) (t : ℝ) :
    (l : Fin L) → Fin (E.layers l).length → ℝ :=
  Function.update θ l₀ (Function.update (θ l₀) m₀ t)

/-- Propagate an intermediate state `σ` (after unitary layer `k - 1`, before extended noise step `k`)
to the final state `E.finalState`. -/
noncomputable def finalFrom {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) :
    (k : ℕ) → (hk : k ≤ L) → MState (Reg n) → MState (Reg n)
  | k, _hk, σ =>
      if h : k < L then
        let σ' := E.applyNoiseStep ⟨k, Nat.lt_succ_of_lt h⟩ σ
        let U := evalAnsatzLayer (E.layers ⟨k, h⟩) (θ ⟨k, h⟩)
        E.finalFrom θ (k + 1) h (σ'.uConj U)
      else E.applyNoiseStep (Fin.last L) σ
termination_by k => L - k

/-- Underlying `ℂ`-linear matrix map of `finalFrom`. -/
noncomputable def finalFromLin {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) :
    (k : ℕ) → (hk : k ≤ L) →
      (Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ)
  | k, _hk =>
      if h : k < L then
        let U := evalAnsatzLayer (E.layers ⟨k, h⟩) (θ ⟨k, h⟩)
        let conjLin : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
          { toFun := fun X => U.val * X * U.valᴴ
            map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
        (E.finalFromLin θ (k + 1) h).comp (conjLin.comp (E.applyNoiseStepLin ⟨k, Nat.lt_succ_of_lt h⟩))
      else E.applyNoiseStepLin (Fin.last L)
termination_by k => L - k

theorem finalFrom_m {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)),
      (E.finalFrom θ k hk σ).m = E.finalFromLin θ k hk σ.m := by
  intro k hk σ
  generalize hm : L - k = m
  induction m generalizing k σ with
  | zero =>
    have hnot : ¬ k < L := by omega
    rw [finalFrom, finalFromLin]; simp only [hnot, ↓reduceDIte]
    exact E.applyNoiseStep_m (Fin.last L) σ
  | succ m ih =>
    have hlt : k < L := by omega
    rw [finalFrom, finalFromLin]; simp only [hlt, ↓reduceDIte, LinearMap.comp_apply]
    rw [ih (k + 1) hlt _ (by omega), ← E.applyNoiseStep_m]
    rfl

theorem finalFrom_stateAfter_uConj {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    ∀ (k : ℕ) (hk : k < L),
      E.finalFrom θ (k + 1) hk
        ((E.stateAfter θ ρ₀ k (le_of_lt hk)).uConj (evalAnsatzLayer (E.layers ⟨k, hk⟩) (θ ⟨k, hk⟩))) =
        E.finalState θ ρ₀ := by
  intro k hk
  generalize hm : L - (k + 1) = m
  induction m generalizing k with
  | zero =>
    cases L with
    | zero => omega
    | succ L' =>
      have hkL : k = L' := by omega
      subst hkL
      rw [finalFrom]; simp only [lt_self_iff_false, ↓reduceDIte]
      rfl
  | succ m ih =>
    have hlt : k + 1 < L := by omega
    rw [finalFrom]; simp only [hlt, ↓reduceDIte]
    exact ih (k + 1) hlt (by omega)

theorem stateAfter_updateParam_of_le {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (E.layers l₀).length) (t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L), k ≤ l₀.1 →
      E.stateAfter (E.updateParam θ l₀ m₀ t) ρ₀ k hk = E.stateAfter θ ρ₀ k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hkle
    have hne : (⟨k, hk⟩ : Fin L) ≠ l₀ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hθ : E.updateParam θ l₀ m₀ t ⟨k, hk⟩ = θ ⟨k, hk⟩ := Function.update_of_ne hne _ θ
    simp only [ExtendedNoisyCircuit.stateAfter, hθ, ih (Nat.le_of_succ_le hk) (by omega)]

theorem finalFrom_updateParam_of_gt {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ)
    (l₀ : Fin L) (m₀ : Fin (E.layers l₀).length) (t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)), l₀.1 < k →
      E.finalFrom (E.updateParam θ l₀ m₀ t) k hk σ = E.finalFrom θ k hk σ := by
  intro k hk σ hgt
  generalize hm : L - k = m
  induction m generalizing k σ with
  | zero =>
    have hnot : ¬ k < L := by omega
    rw [finalFrom, finalFrom]; simp [hnot]
  | succ m ih =>
    have hlt : k < L := by omega
    have hne : (⟨k, hlt⟩ : Fin L) ≠ l₀ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hθ : E.updateParam θ l₀ m₀ t ⟨k, hlt⟩ = θ ⟨k, hlt⟩ := Function.update_of_ne hne _ θ
    rw [finalFrom, finalFrom]; simp only [hlt, ↓reduceDIte, hθ]
    exact ih (k + 1) hlt _ (by omega) (by omega)

end ExtendedNoisyCircuit

/-- Each extended noise step `𝒩̃_l = 𝒱_l ∘ 𝒫_l ∘ 𝒩_l` contracts `relEnt₂` by at least
`1 - 4 pMin` (via data processing for `𝒫_l`, unitary invariance for `𝒱_l`, and Quantum Shearer
SDPI for `𝒩_l`). -/
theorem relEnt₂_extendedNoiseStep_le {n L : ℕ} (E : ExtendedNoisyCircuit n L)
    (l : Fin (L + 1)) {pMin : ℝ} (hmin : ∀ j a, pMin ≤ (E.locNoise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1) (ρ : MState (Reg n)) :
    relEnt₂ (E.applyNoiseStep l ρ) ≤ (1 - 4 * pMin) * relEnt₂ ρ := by
  unfold ExtendedNoisyCircuit.applyNoiseStep
  rw [relEnt₂_uConj]
  exact ((E.globNoise l).relEnt₂_le _).trans
    (localPauli_sdpi_of_minProb (E.locNoise l) hmin hmin0 hdep ρ)

/-- **Unconditional relative-entropy decay on `ExtendedNoisyCircuit n L` (`c015`, Remark 2)**:
With arbitrary per-layer global Pauli noise `𝒫_i` and arbitrary coherent unitaries `𝒱_i`,
`D(E.finalState θ ρ₀ ‖ I/2ⁿ) ≤ (1 - 4 pMin)^(L + 1) · n`. -/
theorem extendedNoisyCircuit_relEnt₂_decay_unconditional {n L : ℕ}
    (E : ExtendedNoisyCircuit n L)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    {pMin : ℝ} (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (E.locNoise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ L),
      relEnt₂ (E.stateAfter θ ρ₀ k hk) ≤ (1 - 4 * pMin) ^ (k + 1) * relEnt₂ ρ₀ := by
  intro k
  induction k with
  | zero =>
    intro _; simp only [ExtendedNoisyCircuit.stateAfter, zero_add, pow_one]
    exact relEnt₂_extendedNoiseStep_le E 0 (hmin 0) hmin0 hdep ρ₀
  | succ k ih =>
    intro hk
    have hs := relEnt₂_extendedNoiseStep_le E ⟨k + 1, Nat.succ_lt_succ hk⟩
      (hmin ⟨k + 1, Nat.succ_lt_succ hk⟩) hmin0 hdep
      ((E.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)).uConj
        (evalAnsatzLayer (E.layers ⟨k, hk⟩) (θ ⟨k, hk⟩)))
    rw [relEnt₂_uConj] at hs
    calc relEnt₂ (E.stateAfter θ ρ₀ (k + 1) hk)
        ≤ (1 - 4 * pMin) * relEnt₂ (E.stateAfter θ ρ₀ k (Nat.le_of_succ_le hk)) := hs
      _ ≤ (1 - 4 * pMin) * ((1 - 4 * pMin) ^ (k + 1) * relEnt₂ ρ₀) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by linarith)
      _ = (1 - 4 * pMin) ^ (k + 2) * relEnt₂ ρ₀ := by rw [pow_succ']; ring

/-- **Unconditional Remark 2 — Lemma 1 & Theorem 1 with arbitrary global Pauli noise and arbitrary
coherent unitaries (`c015`, Eqs. 113–117)**:
For EVERY `ExtendedNoisyCircuit n L` (arbitrary global Pauli channels `𝒫_0, …, 𝒫_L` and arbitrary
coherent unitaries `𝒱_0, …, 𝒱_L`), absorbing `V_L` into `O ↦ V_L† O V_L` (`‖V_L† O_tl V_L‖_op ≤ N_O ωMax`)
and applying all `L + 1` local Pauli SDPI contractions yields unconditional cost concentration AND
exact calculus gradient suppression:
1. `|C̃(θ) - c₀| ≤ √(2 ln 2) · N_O · ‖ω‖_∞ · √n · (1 - 4 pMin)^((L + 1) / 2)`,
2. `|∂_{l₀ m₀} C̃(θ)| ≤ √(8 ln 2) · N_O · ‖ω‖_∞ · ‖η_{l₀ m₀}‖₁ · √n · (1 - 4 pMin)^((L + 1) / 2)`. -/
theorem remark2_extendedNoisyCircuit_unconditional {n L : ℕ}
    (E : ExtendedNoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax pMin : ℝ} (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (E.locNoise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n)) :
    let O := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    |E.noisyCost O θ ρ₀ - c₀| ≤
      Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        (1 - 4 * pMin) ^ (((L + 1 : ℕ) : ℝ) / 2) ∧
    ∀ (l₀ : Fin L) (m₀ : Fin (E.layers l₀).length),
      |deriv (fun t : ℝ => E.noisyCost O (E.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
        Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * ((E.layers l₀).get m₀).etaL1 *
          Real.sqrt (n : ℝ) * (1 - 4 * pMin) ^ (((L + 1 : ℕ) : ℝ) / 2) := by
  intro O
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hopO : ‖pauliObservable S ω‖ ≤ (S.card : ℝ) * ωMax := by
    unfold pauliObservable
    calc ‖∑ w ∈ S, (ω w : ℂ) • pauliWord w‖
        ≤ ∑ w ∈ S, ‖(ω w : ℂ) • pauliWord w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ S, ωMax := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          calc |ω w| * ‖pauliWord w‖
              ≤ |ω w| * 1 := mul_le_mul_of_nonneg_left (opNorm_pauliWord_le_one w) (abs_nonneg _)
            _ = |ω w| := mul_one _
            _ ≤ ωMax := hω w hw
      _ = (S.card : ℝ) * ωMax := by rw [Finset.sum_const, nsmul_eq_mul]
  have hstate_dev (τ : MState (Reg n))
      (hrel : relEnt₂ τ ≤ (1 - 4 * pMin) ^ (L + 1) * (n : ℝ)) :
      |(Matrix.trace (O * τ.m)).re - c₀| ≤
        Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
          (1 - 4 * pMin) ^ (((L + 1 : ℕ) : ℝ) / 2) := by
    have hsub := congrArg Complex.re (observable_centered_trace c₀ S hS ω τ.tr')
    simp only [Complex.sub_re, Complex.ofReal_re] at hsub
    rw [hsub]
    have hunif : ((1 / 2 : ℂ) ^ n) • (1 : Matrix (Reg n) (Reg n) ℂ) =
        (MState.uniform (d := Reg n)).m := by
      ext x y
      simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      split_ifs
      · have hcard : Fintype.card (Reg n) = 2 ^ n := by simp [Reg]
        change (1 / 2 : ℂ) ^ n = ((ProbDistribution.uniform (α := Reg n) x : ℝ) : ℂ)
        simp [ProbDistribution.uniform, hcard]
      · rfl
    rw [hunif]
    have htn : (τ.m - MState.uniform.m).traceNorm ≤
        Real.sqrt (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ (((L + 1 : ℕ) : ℝ) / 2) := by
      have hsq : (τ.m - MState.uniform.m).traceNorm ^ 2 ≤
          (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ (L + 1) := by
        calc _ ≤ (2 * Real.log 2) * relEnt₂ τ := suppLemma2_quantum_pinsker_uniform τ
          _ ≤ (2 * Real.log 2) * ((1 - 4 * pMin) ^ (L + 1) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hrel (by linarith)
          _ = (2 * Real.log 2 * (n : ℝ)) * (1 - 4 * pMin) ^ (L + 1) := by ring
      have hs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Matrix.traceNorm_nonneg _), Real.sqrt_mul (by positivity),
        sqrt_pow_eq_rpow_half (by linarith) (L + 1)] at hs
      exact hs
    have hh := suppLemma1_trace_opNorm_holder (pauliObservable S ω) (τ.m - MState.uniform.m)
    have hmul := hh.trans (mul_le_mul htn hopO (norm_nonneg _) (by positivity))
    refine hmul.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by linarith) (n : ℝ)]; ring
  constructor
  · exact hstate_dev (E.finalState θ ρ₀)
      ((extendedNoisyCircuit_relEnt₂_decay_unconditional E θ ρ₀ hmin hmin0 hdep L le_rfl).trans
        (mul_le_mul_of_nonneg_left (relEnt₂_le_n ρ₀) (pow_nonneg (by linarith) _)))
  · intro l₀ m₀
    set slot := (E.layers l₀).get m₀
    obtain ⟨U_before, U_after, hsplit⟩ := evalAnsatzLayer_split (E.layers l₀) (θ l₀) m₀
    set σ_prev := E.stateAfter θ ρ₀ l₀.1 (le_of_lt l₀.2)
    set ρ_pre := σ_prev.uConj U_before
    set ρ_mid := ρ_pre.uConj (expRotUnitary slot.generator_isHermitian (θ l₀ m₀))
    let conjAfterLin : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
      { toFun := fun X => U_after.val * X * U_after.valᴴ
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    let Ψ : Matrix (Reg n) (Reg n) ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
      (E.finalFromLin θ (l₀.1 + 1) l₀.2).comp conjAfterLin
    have hΨ_state (τ : MState (Reg n)) :
        Ψ τ.m = (E.finalFrom θ (l₀.1 + 1) l₀.2 (τ.uConj U_after)).m := by
      simp only [Ψ, LinearMap.comp_apply, conjAfterLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [E.finalFrom_m θ (l₀.1 + 1) l₀.2 (τ.uConj U_after)]
      rfl
    have hfun : (fun t : ℝ => E.noisyCost O (E.updateParam θ l₀ m₀ t) ρ₀) =
        fun t : ℝ => (Matrix.trace (O * Ψ (expRot slot.generator t * ρ_pre.m *
          (expRot slot.generator t)ᴴ))).re := by
      funext t
      unfold ExtendedNoisyCircuit.noisyCost
      rw [← E.finalFrom_stateAfter_uConj (E.updateParam θ l₀ m₀ t) ρ₀ l₀.1 l₀.2,
        E.stateAfter_updateParam_of_le θ ρ₀ l₀ m₀ t l₀.1 (le_of_lt l₀.2) le_rfl,
        E.finalFrom_updateParam_of_gt θ l₀ m₀ t (l₀.1 + 1) l₀.2 _ (Nat.lt_succ_self l₀.1)]
      have hθl : E.updateParam θ l₀ m₀ t l₀ = Function.update (θ l₀) m₀ t :=
        Function.update_self l₀ _ θ
      have hlayer :
          (σ_prev.uConj (evalAnsatzLayer (E.layers l₀) (E.updateParam θ l₀ m₀ t l₀))) =
            (ρ_pre.uConj (expRotUnitary slot.generator_isHermitian t)).uConj U_after := by
        rw [hθl, hsplit t]
        apply MState.ext_m
        change (U_after.val * expRot slot.generator t * U_before.val) * σ_prev.m *
            (U_after.val * expRot slot.generator t * U_before.val)ᴴ =
          U_after.val * (expRot slot.generator t * (U_before.val * σ_prev.m * U_before.valᴴ) *
            (expRot slot.generator t)ᴴ) * U_after.valᴴ
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hlayer, ← hΨ_state (ρ_pre.uConj (expRotUnitary slot.generator_isHermitian t))]
      rfl
    rw [hfun]
    have hd := hasDerivAt_noisyCost_pauli_branches Ψ O ρ_pre.m slot.support slot.eta (θ l₀ m₀)
    dsimp only [RotationSlot.generator]
    rw [hd.deriv]
    have hfinalFrom_rel : ∀ (k : ℕ) (hk : k ≤ L) (σ : MState (Reg n)),
        relEnt₂ (E.finalFrom θ k hk σ) ≤ (1 - 4 * pMin) ^ (L - k + 1) * relEnt₂ σ := by
      intro k hk σ
      generalize hm : L - k = m
      induction m generalizing k σ with
      | zero =>
        have hnot : ¬ k < L := by omega
        rw [ExtendedNoisyCircuit.finalFrom]; simp only [hnot, ↓reduceDIte, zero_add, pow_one]
        exact relEnt₂_extendedNoiseStep_le E (Fin.last L) (hmin (Fin.last L)) hmin0 hdep σ
      | succ m ih =>
        have hlt : k < L := by omega
        rw [ExtendedNoisyCircuit.finalFrom]; simp only [hlt, ↓reduceDIte]
        have hih := ih (k + 1) hlt
          ((E.applyNoiseStep ⟨k, Nat.lt_succ_of_lt hlt⟩ σ).uConj
            (evalAnsatzLayer (E.layers ⟨k, hlt⟩) (θ ⟨k, hlt⟩))) (by omega)
        rw [relEnt₂_uConj] at hih
        have hst := relEnt₂_extendedNoiseStep_le E ⟨k, Nat.lt_succ_of_lt hlt⟩
          (hmin ⟨k, Nat.lt_succ_of_lt hlt⟩) hmin0 hdep σ
        calc relEnt₂ _
            ≤ (1 - 4 * pMin) ^ (m + 1) * relEnt₂ (E.applyNoiseStep ⟨k, Nat.lt_succ_of_lt hlt⟩ σ) := hih
          _ ≤ (1 - 4 * pMin) ^ (m + 1) * ((1 - 4 * pMin) * relEnt₂ σ) :=
              mul_le_mul_of_nonneg_left hst (pow_nonneg (by linarith) _)
          _ = (1 - 4 * pMin) ^ (m + 2) * relEnt₂ σ := by rw [pow_succ]; ring
    set G : ℝ := Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
      (1 - 4 * pMin) ^ (((L + 1 : ℕ) : ℝ) / 2)
    have hbr (ν : Fin n → Fin 4) (s : ℝ) :
        |(Matrix.trace (O * Ψ (pauliQuarterRot (pauliWord ν) s *
          (expRot slot.generator (θ l₀ m₀) * ρ_pre.m * (expRot slot.generator (θ l₀ m₀))ᴴ) *
          (pauliQuarterRot (pauliWord ν) s)ᴴ))).re - c₀| ≤ G := by
      have hstate_eq :
          Ψ (pauliQuarterRot (pauliWord ν) s *
            (expRot slot.generator (θ l₀ m₀) * ρ_pre.m * (expRot slot.generator (θ l₀ m₀))ᴴ) *
            (pauliQuarterRot (pauliWord ν) s)ᴴ) =
          (E.finalFrom θ (l₀.1 + 1) l₀.2
            ((ρ_mid.uConj (pauliQuarterRotUnitary ν s)).uConj U_after)).m :=
        hΨ_state (ρ_mid.uConj (pauliQuarterRotUnitary ν s))
      rw [hstate_eq]
      refine hstate_dev _ ?_
      have h1 := hfinalFrom_rel (l₀.1 + 1) l₀.2
        ((ρ_mid.uConj (pauliQuarterRotUnitary ν s)).uConj U_after)
      simp only [relEnt₂_uConj, ρ_mid, ρ_pre] at h1
      have h2 := extendedNoisyCircuit_relEnt₂_decay_unconditional E θ ρ₀ hmin hmin0 hdep
        l₀.1 (le_of_lt l₀.2)
      calc relEnt₂ _
          ≤ (1 - 4 * pMin) ^ (L - (l₀.1 + 1) + 1) * relEnt₂ σ_prev := h1
        _ ≤ (1 - 4 * pMin) ^ (L - (l₀.1 + 1) + 1) * ((1 - 4 * pMin) ^ (l₀.1 + 1) * relEnt₂ ρ₀) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
        _ = (1 - 4 * pMin) ^ (L + 1) * relEnt₂ ρ₀ := by
            rw [← mul_assoc, ← pow_add]
            congr 2; have := l₀.2; omega
        _ ≤ (1 - 4 * pMin) ^ (L + 1) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (relEnt₂_le_n ρ₀) (pow_nonneg (by linarith) _)
    calc |∑ ν ∈ slot.support, slot.eta ν * _|
        ≤ ∑ ν ∈ slot.support, |slot.eta ν * _| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ν ∈ slot.support, |slot.eta ν| * |_| :=
          Finset.sum_congr rfl fun ν _ => abs_mul _ _
      _ ≤ ∑ ν ∈ slot.support, |slot.eta ν| * (2 * G) := by
          refine Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hP := hbr ν 1; have hM := hbr ν (-1)
          dsimp only [RotationSlot.generator] at hP hM
          have hsp : ∀ a b : ℝ, a - b = (a - c₀) - (b - c₀) := fun a b => by ring
          rw [hsp]
          exact (abs_sub _ _).trans (by linarith [hP, hM])
      _ = slot.etaL1 * (2 * G) := by rw [← Finset.sum_mul]; rfl
      _ = Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * slot.etaL1 * Real.sqrt (n : ℝ) *
            (1 - 4 * pMin) ^ (((L + 1 : ℕ) : ℝ) / 2) := by
          have hsqrt8 : Real.sqrt (8 * Real.log 2) = 2 * Real.sqrt (2 * Real.log 2) := by
            calc Real.sqrt (8 * Real.log 2)
                = Real.sqrt (4 * (2 * Real.log 2)) := by ring_nf
              _ = Real.sqrt 4 * Real.sqrt (2 * Real.log 2) := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt (2 * Real.log 2) := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          dsimp [G]; rw [hsqrt8]; ring

/-- **Unconditional Remark 2 — Corollary 1 exponential gradient suppression (`c015`, `c013`)**:
Under arbitrary global Pauli noise and coherent unitaries, linear depth `L ≥ γ n` still yields
exponential gradient suppression `O(2^(-α n))` with strictly positive rate `α > 0`. -/
theorem remark2_extendedNoisyCircuit_corollary1_unconditional {n L : ℕ}
    (E : ExtendedNoisyCircuit n L)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax pMin γ C₀ β : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax) (hω0 : 0 ≤ ωMax)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (E.locNoise l).p j a)
    (hmin_pos : 0 < pMin) (hdep : 4 * pMin < 1)
    (θ : (l : Fin L) → Fin (E.layers l).length → ℝ) (ρ₀ : MState (Reg n))
    (l₀ : Fin L) (m₀ : Fin (E.layers l₀).length)
    (hL : γ * (n : ℝ) ≤ (L : ℝ))
    (hpref : Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax *
        ((E.layers l₀).get m₀).etaL1 * Real.sqrt (n : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (n : ℝ)))
    (hβ : β < (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin))) :
    let α := (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin)) - β
    0 < α ∧
    |deriv (fun t : ℝ =>
        E.noisyCost ((c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω)
          (E.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
      C₀ * (2 : ℝ) ^ (-α * (n : ℝ)) := by
  intro α
  set qHat : ℝ := 1 - 4 * pMin
  have hqHat0 : 0 < qHat := by dsimp [qHat]; linarith
  have hqHat1 : qHat < 1 := by dsimp [qHat]; linarith
  have hα : 0 < α := by dsimp [α, qHat]; linarith
  refine ⟨hα, ?_⟩
  have hth := (remark2_extendedNoisyCircuit_unconditional E c₀ S hS ω hω hmin hmin_pos.le hdep.le
    θ ρ₀).2 l₀ m₀
  have hqHatL : qHat ^ (((L + 1 : ℕ) : ℝ) / 2) ≤ qHat ^ ((1 / 2) * γ * (n : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hqHat0 hqHat1.le ?_
    push_cast; linarith
  have hqHat_eq :
      qHat ^ ((1 / 2) * γ * (n : ℝ)) =
        (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)) := by
    have hbase : qHat = (2 : ℝ) ^ Real.logb 2 qHat :=
      (Real.rpow_logb (by norm_num) (by norm_num) hqHat0).symm
    conv_lhs => rw [hbase]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hP0 : 0 ≤ Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax *
      ((E.layers l₀).get m₀).etaL1 * Real.sqrt (n : ℝ) := by
    have heta0 : 0 ≤ ((E.layers l₀).get m₀).etaL1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hstep :
      Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * ((E.layers l₀).get m₀).etaL1 *
        Real.sqrt (n : ℝ) * qHat ^ (((L + 1 : ℕ) : ℝ) / 2) ≤
      (C₀ * (2 : ℝ) ^ (β * (n : ℝ))) * qHat ^ ((1 / 2) * γ * (n : ℝ)) :=
    mul_le_mul hpref hqHatL (Real.rpow_nonneg hqHat0.le _) (le_trans hP0 hpref)
  refine hth.trans (hstep.trans (le_of_eq ?_))
  rw [hqHat_eq, mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2; dsimp [α, qHat]; ring

/-! ## Section 6: Concrete gate-level circuit compilations and 1-D SWAP compiler depths (`c017`–`c020`) -/

/-! ### 6.1 Concrete `n`-qubit gate primitives (`CNOT`, single/two-qubit Paulis, conjugation identities) -/

/-- Single-qubit Pauli word acting as `a : Fin 4` on qubit `j` and `I` elsewhere. -/
def singlePauliWord {n : ℕ} (j : Fin n) (a : Fin 4) : Fin n → Fin 4 :=
  Function.update 0 j a

/-- Two-qubit Pauli word acting as `a` on qubit `j`, `b` on qubit `k`, and `I` elsewhere. -/
def twoPauliWord {n : ℕ} (j k : Fin n) (a b : Fin 4) : Fin n → Fin 4 :=
  Function.update (Function.update 0 j a) k b

/-- Computational-basis CNOT bit-flip map `|x⟩ ↦ |x with x_targ := x_targ ⊕ x_ctrl⟩`. -/
def cnotFlip {n : ℕ} (ctrl targ : Fin n) (x : Reg n) : Reg n :=
  Function.update x targ (xor (x targ) (x ctrl))

theorem cnotFlip_involutive {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ) (x : Reg n) :
    cnotFlip ctrl targ (cnotFlip ctrl targ x) = x := by
  funext j
  unfold cnotFlip
  by_cases hj : j = targ
  · subst hj
    simp only [Function.update_self, Function.update_of_ne hne]
    cases x j <;> cases x ctrl <;> rfl
  · simp [Function.update_of_ne hj]

/-- Concrete `n`-qubit `CNOT` matrix on `Reg n` with control `ctrl` and target `targ`. -/
def cnotMat {n : ℕ} (ctrl targ : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  fun x y => if y = cnotFlip ctrl targ x then 1 else 0

theorem cnotMat_isHermitian {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ) :
    (cnotMat ctrl targ).IsHermitian := by
  change (cnotMat ctrl targ)ᴴ = cnotMat ctrl targ
  ext x y
  simp only [Matrix.conjTranspose_apply, cnotMat]
  by_cases h : y = cnotFlip ctrl targ x
  · subst h
    rw [cnotFlip_involutive hne x]
    simp
  · have h' : x ≠ cnotFlip ctrl targ y := fun hx => by
      subst hx; exact h (cnotFlip_involutive hne y).symm
    simp [h, h']

theorem cnotMat_mul_self {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ) :
    cnotMat ctrl targ * cnotMat ctrl targ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, cnotMat, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (cnotFlip ctrl targ x)]
  · rw [cnotFlip_involutive hne x]; simp [eq_comm]
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Bundled `n`-qubit `CNOT` unitary gate `CNOT_{ctrl, targ} ∈ U(2ⁿ)`. -/
def cnotUnitary {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨cnotMat ctrl targ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (cnotMat_isHermitian hne).eq]
    exact cnotMat_mul_self hne⟩

/-- Entrywise formula for any `Z`-only Pauli word (`∀ j, w j = 0 ∨ w j = 3`): diagonal with signs
`∏_{j : w j = 3} (-1)^{x j}`. -/
theorem pauliWord_of_diagZ {n : ℕ} {w : Fin n → Fin 4}
    (hw : ∀ j : Fin n, w j = 0 ∨ w j = 3) (x y : Reg n) :
    pauliWord w x y =
      if x = y then ∏ j : Fin n, if w j = 3 ∧ x j = true then (-1 : ℂ) else 1 else 0 := by
  unfold pauliWord
  have hsite (j : Fin n) (a b : Bool) :
      pauliBool (w j) a b =
        if a = b then (if w j = 3 ∧ a = true then (-1 : ℂ) else 1) else 0 := by
    rcases hw j with h0 | h3
    · rw [h0]; cases a <;> cases b <;> simp [pauliBool]
    · rw [h3]; cases a <;> cases b <;> simp [pauliBool, PauliZ]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => by simp [hsite j (x j) (x j)]
  · simp only [hxy, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hsite j₀ (x j₀) (y j₀), hj₀])

/-- Generalized `CNOT` conjugation on `Z`-strings: if `w` is a `Z`-string with `w targ = 3` and
`w ctrl = 0`, then `CNOT_{ctrl, targ} P_w CNOT_{ctrl, targ} = P_{update w ctrl 3}`. -/
theorem cnotMat_conj_zString {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ)
    {w : Fin n → Fin 4} (hw : ∀ j, w j = 0 ∨ w j = 3) (ht : w targ = 3) (hc : w ctrl = 0) :
    cnotMat ctrl targ * pauliWord w * cnotMat ctrl targ =
      pauliWord (Function.update w ctrl 3) := by
  have hw' : ∀ j, Function.update w ctrl 3 j = 0 ∨ Function.update w ctrl 3 j = 3 := fun j => by
    by_cases h : j = ctrl
    · subst h; right; simp
    · rw [Function.update_of_ne h]; exact hw j
  ext x y
  have hL : (cnotMat ctrl targ * pauliWord w * cnotMat ctrl targ) x y =
      pauliWord w (cnotFlip ctrl targ x) (cnotFlip ctrl targ y) := by
    simp only [Matrix.mul_apply, cnotMat]
    rw [Finset.sum_eq_single (cnotFlip ctrl targ y)]
    · rw [cnotFlip_involutive hne y]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (cnotFlip ctrl targ x)]
      · simp only [↓reduceIte, one_mul]
      · intro z _ hz; simp only [hz, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz
      have hz' : y ≠ cnotFlip ctrl targ z := fun hy => hz (by rw [hy, cnotFlip_involutive hne z])
      simp only [hz', ↓reduceIte, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, pauliWord_of_diagZ hw, pauliWord_of_diagZ hw']
  have hiff : cnotFlip ctrl targ x = cnotFlip ctrl targ y ↔ x = y :=
    ⟨fun h => by rw [← cnotFlip_involutive hne x, h, cnotFlip_involutive hne y], fun h => h ▸ rfl⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert ctrl (insert targ ((Finset.univ.erase ctrl).erase targ)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      tauto
    have hct_mem : ctrl ∉ insert targ ((Finset.univ.erase ctrl).erase targ) := by
      simp [hne]
    have ht_mem : targ ∉ (Finset.univ.erase ctrl).erase targ := by simp
    rw [hsplit, Finset.prod_insert hct_mem, Finset.prod_insert ht_mem,
      Finset.prod_insert hct_mem, Finset.prod_insert ht_mem]
    have hrest :
        ∏ j ∈ (Finset.univ.erase ctrl).erase targ,
          (if w j = 3 ∧ cnotFlip ctrl targ x j = true then (-1 : ℂ) else 1) =
        ∏ j ∈ (Finset.univ.erase ctrl).erase targ,
          (if Function.update w ctrl 3 j = 3 ∧ x j = true then (-1 : ℂ) else 1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_t : j ≠ targ := (Finset.mem_erase.mp hj).1
      have hj_c : j ≠ ctrl := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [cnotFlip, Function.update_of_ne hj_t, Function.update_of_ne hj_c]
    rw [hrest]
    have hfc : cnotFlip ctrl targ x ctrl = x ctrl := Function.update_of_ne hne _ x
    have hft : cnotFlip ctrl targ x targ = xor (x targ) (x ctrl) := Function.update_self targ _ x
    have hu_t : Function.update w ctrl 3 targ = 3 := by rw [Function.update_of_ne hne.symm]; exact ht
    have hu_c : Function.update w ctrl 3 ctrl = 3 := Function.update_self ctrl 3 w
    rw [hc, ht, hfc, hft, hu_c, hu_t]
    cases x ctrl <;> cases x targ <;> simp
  · have hne' : cnotFlip ctrl targ x ≠ cnotFlip ctrl targ y := mt hiff.mp hxy
    simp [hxy, hne']

/-- Exact conjugation of `exp(-i θ P)` by any unitary `U`:
`U * exp(-i θ P) * Uᴴ = exp(-i θ (U P Uᴴ))` for any Pauli-like involution `P` (`P² = 1`). -/
theorem unitary_conj_expRot_of_sq_one {n : ℕ} (U : Matrix.unitaryGroup (Reg n) ℂ)
    {P : Matrix (Reg n) (Reg n) ℂ} (hP2 : P * P = 1) (θ : ℝ) :
    U.val * expRot P θ * U.valᴴ = expRot (U.val * P * U.valᴴ) θ := by
  have hUP2 : (U.val * P * U.valᴴ) * (U.val * P * U.valᴴ) = 1 := by
    calc (U.val * P * U.valᴴ) * (U.val * P * U.valᴴ)
        = U.val * P * (U.valᴴ * U.val) * P * U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * (P * P) * U.valᴴ := by
            rw [show U.valᴴ * U.val = 1 from U.2.1, Matrix.mul_one, Matrix.mul_assoc U.val P P]
      _ = U.val * U.valᴴ := by rw [hP2, Matrix.mul_one]
      _ = 1 := U.2.2
  rw [expRot_of_sq_one hP2 θ, expRot_of_sq_one hUP2 θ]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, show U.val * U.valᴴ = 1 from U.2.2]

/-- Scaling identity `expRot ((a : ℂ) • H) θ = expRot H (a * θ)` for real `a`. -/
theorem expRot_real_smul {n : ℕ} (H : Matrix (Reg n) (Reg n) ℂ) (a θ : ℝ) :
    expRot ((a : ℂ) • H) θ = expRot H (a * θ) := by
  unfold expRot
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- Exact CNOT–`R_Z`–CNOT compilation of a 2-qubit `ZZ` interaction:
`CNOT_{c,t} · exp(-i (γ/2) Z_t) · CNOT_{c,t} = exp(-i (γ/2) Z_c Z_t)`. -/
theorem cnot_rz_cnot_eq_zzRot {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ) (γ : ℝ) :
    cnotMat ctrl targ * expRot ((1 / 2 : ℂ) • pauliWord (singlePauliWord targ 3)) γ *
      cnotMat ctrl targ =
    expRot ((1 / 2 : ℂ) • pauliWord (twoPauliWord ctrl targ 3 3)) γ := by
  have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h1, expRot_real_smul, expRot_real_smul]
  have hU := unitary_conj_expRot_of_sq_one (cnotUnitary ctrl targ hne)
    (by
      have hu := word_unitary (singlePauliWord targ 3)
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
      exact hu)
    (1 / 2 * γ)
  have hch : (cnotUnitary ctrl targ hne).valᴴ = cnotMat ctrl targ := (cnotMat_isHermitian hne).eq
  change cnotMat ctrl targ * expRot (pauliWord (singlePauliWord targ 3)) (1 / 2 * γ) *
    (cnotUnitary ctrl targ hne).valᴴ = _ at hU
  rw [hch] at hU
  rw [hU]
  congr 1
  have hconj := cnotMat_conj_zString hne
    (w := singlePauliWord targ 3)
    (fun j => by
      unfold singlePauliWord
      by_cases h : j = targ
      · subst h; right; simp
      · left; simp [Function.update_of_ne h])
    (by simp [singlePauliWord])
    (by simp [singlePauliWord, Function.update_of_ne hne])
  change cnotMat ctrl targ * pauliWord (singlePauliWord targ 3) * cnotMat ctrl targ = _
  rw [hconj]
  congr 1
  funext j
  unfold twoPauliWord singlePauliWord
  by_cases hjc : j = ctrl
  · subst hjc; simp [Function.update_of_ne hne]
  · by_cases hjt : j = targ
    · subst hjt; simp [Function.update_of_ne hne.symm]
    · simp [Function.update_of_ne hjc, Function.update_of_ne hjt]

/-- `CNOT_{c,t}` commutes with any `Z`-only Pauli word `w` that has `w targ = 0`. -/
theorem cnotMat_comm_zString_of_targ_zero {n : ℕ} {ctrl targ : Fin n} (hne : ctrl ≠ targ)
    {w : Fin n → Fin 4} (hw : ∀ j, w j = 0 ∨ w j = 3) (ht : w targ = 0) :
    Commute (cnotMat ctrl targ) (pauliWord w) := by
  change cnotMat ctrl targ * pauliWord w = pauliWord w * cnotMat ctrl targ
  have hconj : cnotMat ctrl targ * pauliWord w * cnotMat ctrl targ = pauliWord w := by
    ext x y
    have hL : (cnotMat ctrl targ * pauliWord w * cnotMat ctrl targ) x y =
        pauliWord w (cnotFlip ctrl targ x) (cnotFlip ctrl targ y) := by
      simp only [Matrix.mul_apply, cnotMat]
      rw [Finset.sum_eq_single (cnotFlip ctrl targ y)]
      · rw [cnotFlip_involutive hne y]
        simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (cnotFlip ctrl targ x)]
        · simp only [↓reduceIte, one_mul]
        · intro z _ hz; simp only [hz, ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hz
        have hz' : y ≠ cnotFlip ctrl targ z := fun hy => hz (by rw [hy, cnotFlip_involutive hne z])
        simp [hz']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, pauliWord_of_diagZ hw, pauliWord_of_diagZ hw]
    have hiff : cnotFlip ctrl targ x = cnotFlip ctrl targ y ↔ x = y :=
      ⟨fun h => by rw [← cnotFlip_involutive hne x, h, cnotFlip_involutive hne y], fun h => h ▸ rfl⟩
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = targ
      · subst hj; simp [ht]
      · simp [cnotFlip, Function.update_of_ne hj]
    · simp [hxy, mt hiff.mp hxy]
  calc cnotMat ctrl targ * pauliWord w
      = (cnotMat ctrl targ * pauliWord w) * (cnotMat ctrl targ * cnotMat ctrl targ) := by
          rw [cnotMat_mul_self hne, Matrix.mul_one]
    _ = (cnotMat ctrl targ * pauliWord w * cnotMat ctrl targ) * cnotMat ctrl targ := by
          simp only [Matrix.mul_assoc]
    _ = pauliWord w * cnotMat ctrl targ := by rw [hconj]

/-- Two `CNOT` gates on disjoint qubit pairs commute. -/
theorem cnotMat_comm_of_disjoint {n : ℕ} {c₁ t₁ c₂ t₂ : Fin n}
    (_h12 : c₁ ≠ c₂) (h13 : c₁ ≠ t₂) (h21 : t₁ ≠ c₂) (h22 : t₁ ≠ t₂) :
    Commute (cnotMat c₁ t₁) (cnotMat c₂ t₂) := by
  have hflip (x : Reg n) :
      cnotFlip c₁ t₁ (cnotFlip c₂ t₂ x) = cnotFlip c₂ t₂ (cnotFlip c₁ t₁ x) := by
    funext j
    unfold cnotFlip
    by_cases hj1 : j = t₁
    · subst hj1
      simp only [Function.update_self, Function.update_of_ne h22, Function.update_of_ne h13]
    · by_cases hj2 : j = t₂
      · subst hj2
        simp only [Function.update_self, Function.update_of_ne h22.symm, Function.update_of_ne h21.symm]
      · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
  change cnotMat c₁ t₁ * cnotMat c₂ t₂ = cnotMat c₂ t₂ * cnotMat c₁ t₁
  ext x y
  simp only [Matrix.mul_apply, cnotMat]
  rw [Finset.sum_eq_single (cnotFlip c₁ t₁ x), Finset.sum_eq_single (cnotFlip c₂ t₂ x)]
  · simp [hflip x]
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Two `Z`-only Pauli words commute, hence any linear combinations of `Z`-only Pauli words commute. -/
theorem commute_pauliWord_of_diagZ {n : ℕ} {w₁ w₂ : Fin n → Fin 4}
    (hw₁ : ∀ j, w₁ j = 0 ∨ w₁ j = 3) (hw₂ : ∀ j, w₂ j = 0 ∨ w₂ j = 3) :
    Commute (pauliWord w₁) (pauliWord w₂) := by
  change pauliWord w₁ * pauliWord w₂ = pauliWord w₂ * pauliWord w₁
  ext x y
  simp only [Matrix.mul_apply, pauliWord_of_diagZ hw₁, pauliWord_of_diagZ hw₂]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy; simp [mul_comm]
    · simp [hxy]
  · intro z _ hz; simp [Ne.symm hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hz; simp [Ne.symm hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### 6.2 QAOA concrete circuit, Corollary 2, and exact 6-layer Ring-of-Disagrees (`c017`, Fig. 6a) -/

/-- Concrete `p`-round QAOA noisy circuit alternating `kP` native problem layers and `kM` native
mixer layers per round (`L = p * (kP + kM)`, Eqs. 5, 19–20, 118–120). -/
def qaoaCircuit {n : ℕ} (p kP kM : ℕ)
    (P_layers : Fin kP → AnsatzLayer n) (M_layers : Fin kM → AnsatzLayer n)
    (noise : Fin (p * (kP + kM) + 1) → LocalPauliNoiseSpec n) :
    NoisyCircuit n (p * (kP + kM)) where
  layers l :=
    let pos := l.1 % (kP + kM)
    if h : pos < kP then P_layers ⟨pos, h⟩
    else M_layers ⟨pos - kP, by
      have hpos : 0 < kP + kM := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2)
      have hlt : pos < kP + kM := Nat.mod_lt l.1 hpos
      omega⟩
  noise := noise

/-- Parameter schedule assigning `γ r` to every problem slot and `β r` to every mixer slot in
QAOA round `r : Fin p`. -/
def qaoaSchedule {n p kP kM : ℕ}
    (P_layers : Fin kP → AnsatzLayer n) (M_layers : Fin kM → AnsatzLayer n)
    (noise : Fin (p * (kP + kM) + 1) → LocalPauliNoiseSpec n)
    (γ β : Fin p → ℝ) :
    (l : Fin (p * (kP + kM))) → Fin ((qaoaCircuit p kP kM P_layers M_layers noise).layers l).length → ℝ :=
  fun l _ =>
    let r : Fin p := ⟨l.1 / (kP + kM),
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2))).mpr l.2⟩
    if l.1 % (kP + kM) < kP then γ r else β r

/-- **Unconditional Corollary 2 on concrete `p`-round QAOA circuit (`c017`, corrected Eqs. 19–20 / 119–120)**:
For ANY `p`-round QAOA `NoisyCircuit n (p * (kP + kM))` with problem observable
`H_P = c₀ I + pauliObservable S ω`, EVERY round `r : Fin p`, and EVERY `(γ, β)`:
- `|∂_{β_r} C̃(γ, β)| ≤ gM · ηM · √(8 ln 2) · N_P · ‖ω‖_∞ · √n · q · (1 - 4 pMin)^(p (kP + kM) / 2)`
  where `gM = ∑ j : Fin kM, (M_layers j).length` and `ηM` bounds each mixer slot's `ℓ₁` generator norm;
- `|∂_{γ_r} C̃(γ, β)| ≤ gP · ηP · √(8 ln 2) · N_P · ‖ω‖_∞ · √n · q · (1 - 4 pMin)^(p (kP + kM) / 2)`
  where `gP = ∑ j : Fin kP, (P_layers j).length` and `ηP` bounds each problem slot's `ℓ₁` generator norm. -/
theorem corollary2_qaoa_circuit_unconditional {n p kP kM : ℕ}
    (P_layers : Fin kP → AnsatzLayer n) (M_layers : Fin kM → AnsatzLayer n)
    (noise : Fin (p * (kP + kM) + 1) → LocalPauliNoiseSpec n)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin ηP ηM : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax) (hω0 : 0 ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(noise (Fin.last _)).qX j| ≤ q)
    (hYL : ∀ j, |(noise (Fin.last _)).qY j| ≤ q)
    (hZL : ∀ j, |(noise (Fin.last _)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (p * (kP + kM) + 1), ∀ j a, pMin ≤ (noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (hηP : ∀ (j : Fin kP) (m : Fin (P_layers j).length), ((P_layers j).get m).etaL1 ≤ ηP)
    (hηM : ∀ (j : Fin kM) (m : Fin (M_layers j).length), ((M_layers j).get m).etaL1 ≤ ηM)
    (γ β : Fin p → ℝ) (ρ₀ : MState (Reg n)) (r₀ : Fin p) :
    let C := qaoaCircuit p kP kM P_layers M_layers noise
    let HP := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    let gP : ℕ := ∑ j : Fin kP, (P_layers j).length
    let gM : ℕ := ∑ j : Fin kM, (M_layers j).length
    |deriv (fun t : ℝ => C.noisyCost HP
        (qaoaSchedule P_layers M_layers noise γ (Function.update β r₀ t)) ρ₀) (β r₀)| ≤
      (gM : ℝ) * ηM * Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        q * (1 - 4 * pMin) ^ (((p * (kP + kM) : ℕ) : ℝ) / 2) ∧
    |deriv (fun t : ℝ => C.noisyCost HP
        (qaoaSchedule P_layers M_layers noise (Function.update γ r₀ t) β) ρ₀) (γ r₀)| ≤
      (gP : ℝ) * ηP * Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        q * (1 - 4 * pMin) ^ (((p * (kP + kM) : ℕ) : ℝ) / 2) := by
  intro C HP gP gM
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hG0 : 0 ≤ Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
      q * (1 - 4 * pMin) ^ (((p * (kP + kM) : ℕ) : ℝ) / 2) := by
    have hqH : 0 ≤ (1 - 4 * pMin) ^ (((p * (kP + kM) : ℕ) : ℝ) / 2) :=
      Real.rpow_nonneg (by linarith) _
    positivity
  constructor
  · let slope : (l : Fin (p * (kP + kM))) → Fin (C.layers l).length → ℝ :=
      fun l _ => if l.1 / (kP + kM) = r₀.1 ∧ ¬ l.1 % (kP + kM) < kP then 1 else 0
    let offset : (l : Fin (p * (kP + kM))) → Fin (C.layers l).length → ℝ :=
      fun l m =>
        if l.1 / (kP + kM) = r₀.1 ∧ ¬ l.1 % (kP + kM) < kP then 0
        else qaoaSchedule P_layers M_layers noise γ β l m
    have hsched :
        (fun t : ℝ => C.noisyCost HP
          (qaoaSchedule P_layers M_layers noise γ (Function.update β r₀ t)) ρ₀) =
        fun t : ℝ => C.noisyCost HP (fun l m => slope l m * t + offset l m) ρ₀ := by
      funext t; congr 1; funext l m
      have hpos : 0 < kP + kM := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2)
      dsimp only [qaoaSchedule, slope, offset]
      by_cases hlt : l.1 % (kP + kM) < kP
      · simp [hlt]
      · simp only [hlt, not_false_eq_true, and_true, ↓reduceIte]
        by_cases hr : l.1 / (kP + kM) = r₀.1
        · simp [hr]
        · have hrne : (⟨l.1 / (kP + kM), (Nat.div_lt_iff_lt_mul hpos).mpr l.2⟩ : Fin p) ≠ r₀ :=
            fun h => hr (congrArg Fin.val h)
          simp [hr, Function.update_of_ne hrne]
    rw [hsched]
    have hrem := remark1_noisyCircuit_affine_tied_deriv_bound C c₀ S hS ω hω hq0 hq1 hXL hYL hZL
      hmin hmin0 hdep ρ₀ slope offset (β r₀)
    have hsum_le :
        (∑ l : Fin (p * (kP + kM)), ∑ m : Fin (C.layers l).length,
          |slope l m| * ((C.layers l).get m).etaL1) ≤ (gM : ℝ) * ηM := by
      have hlayer (l : Fin (p * (kP + kM))) :
          (∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) ≤
            if l.1 / (kP + kM) = r₀.1 ∧ ¬ l.1 % (kP + kM) < kP then
              ((C.layers l).length : ℝ) * ηM
            else 0 := by
        by_cases hc : l.1 / (kP + kM) = r₀.1 ∧ ¬ l.1 % (kP + kM) < kP
        · have hs1 : ∀ m : Fin (C.layers l).length, |slope l m| = 1 := fun m => by
            simp only [slope]; split_ifs; exact abs_one
          have hite : (if l.1 / (kP + kM) = r₀.1 ∧ ¬ l.1 % (kP + kM) < kP then
              ((C.layers l).length : ℝ) * ηM else 0) = ((C.layers l).length : ℝ) * ηM := by
            split_ifs; rfl
          simp only [hs1, one_mul]
          rw [hite]
          calc ∑ m : Fin (C.layers l).length, ((C.layers l).get m).etaL1
              ≤ ∑ _m : Fin (C.layers l).length, ηM := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hpos : 0 < kP + kM := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2)
                have hlt : l.1 % (kP + kM) < kP + kM := Nat.mod_lt l.1 hpos
                have hnotlt : ¬ l.1 % (kP + kM) < kP := hc.2
                have hlay : C.layers l = M_layers ⟨l.1 % (kP + kM) - kP, by omega⟩ := by
                  simp [C, qaoaCircuit, hnotlt]
                have hget : ((C.layers l).get m).etaL1 =
                    ((M_layers ⟨l.1 % (kP + kM) - kP, by omega⟩).get (m.cast (by rw [hlay]))).etaL1 := by
                  congr 1; exact List.get_of_eq hlay m
                rw [hget]; exact hηM _ _
            _ = ((C.layers l).length : ℝ) * ηM := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        · have hs0 : ∀ m : Fin (C.layers l).length, |slope l m| = 0 := fun m => by
            simp only [slope, hc, ↓reduceIte, abs_zero]
          simp only [hs0, zero_mul, Finset.sum_const_zero, hc, ↓reduceIte]; exact le_rfl
      calc ∑ l : Fin (p * (kP + kM)), ∑ m : Fin (C.layers l).length,
              |slope l m| * ((C.layers l).get m).etaL1
          ≤ ∑ l : Fin (p * (kP + kM)),
              if l.1 / (kP + kM) = r₀.1 ∧ ¬ l.1 % (kP + kM) < kP then
                ((C.layers l).length : ℝ) * ηM
              else 0 := Finset.sum_le_sum fun l _ => hlayer l
        _ = (gM : ℝ) * ηM := by
            rw [← Finset.sum_filter]
            by_cases hkM : kM = 0
            · subst hkM
              have h0 : ∀ l : Fin (p * (kP + 0)),
                  ¬ (l.1 / (kP + 0) = r₀.1 ∧ ¬ l.1 % (kP + 0) < kP) := fun l hc => by
                have hpos : 0 < kP := by
                  have h1 : 0 < kP + 0 := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2)
                  omega
                exact hc.2 (by simpa using Nat.mod_lt l.1 hpos)
              have hemp : (Finset.univ.filter fun l : Fin (p * (kP + 0)) =>
                  l.1 / (kP + 0) = r₀.1 ∧ ¬ l.1 % (kP + 0) < kP) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun l _ => h0 l
              rw [hemp, Finset.sum_empty]
              simp [gM]
            · have hkpos : 0 < kP + kM := by omega
              dsimp only [gM]; rw [Nat.cast_sum, Finset.sum_mul]
              refine Finset.sum_bij (fun l hl =>
                  (⟨l.1 % (kP + kM) - kP, by
                    have hlt := Nat.mod_lt l.1 hkpos
                    have hnot := (Finset.mem_filter.mp hl).2.2
                    omega⟩ : Fin kM))
                (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro l₁ hl₁ l₂ hl₂ heq
                have hd1 := (Finset.mem_filter.mp hl₁).2.1
                have hd2 := (Finset.mem_filter.mp hl₂).2.1
                have hn1 := (Finset.mem_filter.mp hl₁).2.2
                have hn2 := (Finset.mem_filter.mp hl₂).2.2
                have hm : l₁.1 % (kP + kM) = l₂.1 % (kP + kM) := by
                  have hval := congrArg Fin.val heq; dsimp only at hval; omega
                apply Fin.ext
                have h1 := Nat.div_add_mod l₁.1 (kP + kM)
                have h2 := Nat.div_add_mod l₂.1 (kP + kM)
                rw [hd1, hm] at h1; rw [hd2] at h2; omega
              · intro j _
                have hidx : r₀.1 * (kP + kM) + (kP + j.1) < p * (kP + kM) := by
                  have hr : r₀.1 + 1 ≤ p := r₀.2
                  calc r₀.1 * (kP + kM) + (kP + j.1)
                      < r₀.1 * (kP + kM) + (kP + kM) := by omega
                    _ = (r₀.1 + 1) * (kP + kM) := by ring
                    _ ≤ p * (kP + kM) := Nat.mul_le_mul_right _ hr
                refine ⟨⟨r₀.1 * (kP + kM) + (kP + j.1), hidx⟩, ?_, ?_⟩
                · rw [Finset.mem_filter]
                  have hmod : (r₀.1 * (kP + kM) + (kP + j.1)) % (kP + kM) = kP + j.1 := by
                    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  have hdiv : (r₀.1 * (kP + kM) + (kP + j.1)) / (kP + kM) = r₀.1 := by
                    rw [mul_comm r₀.1 (kP + kM), Nat.mul_add_div hkpos,
                      Nat.div_eq_of_lt (by omega), add_zero]
                  refine ⟨Finset.mem_univ _, hdiv, ?_⟩
                  dsimp only; rw [hmod]; omega
                · apply Fin.ext; dsimp only
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
              · intro l hl
                have hn := (Finset.mem_filter.mp hl).2.2
                have hlt := Nat.mod_lt l.1 hkpos
                have hlay : C.layers l = M_layers ⟨l.1 % (kP + kM) - kP, by omega⟩ := by
                  simp [C, qaoaCircuit, hn]
                rw [hlay]
    exact hrem.trans ((mul_le_mul_of_nonneg_right hsum_le hG0).trans (le_of_eq (by ring)))
  · let slope : (l : Fin (p * (kP + kM))) → Fin (C.layers l).length → ℝ :=
      fun l _ => if l.1 / (kP + kM) = r₀.1 ∧ l.1 % (kP + kM) < kP then 1 else 0
    let offset : (l : Fin (p * (kP + kM))) → Fin (C.layers l).length → ℝ :=
      fun l m =>
        if l.1 / (kP + kM) = r₀.1 ∧ l.1 % (kP + kM) < kP then 0
        else qaoaSchedule P_layers M_layers noise γ β l m
    have hsched :
        (fun t : ℝ => C.noisyCost HP
          (qaoaSchedule P_layers M_layers noise (Function.update γ r₀ t) β) ρ₀) =
        fun t : ℝ => C.noisyCost HP (fun l m => slope l m * t + offset l m) ρ₀ := by
      funext t; congr 1; funext l m
      have hpos : 0 < kP + kM := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2)
      dsimp only [qaoaSchedule, slope, offset]
      by_cases hlt : l.1 % (kP + kM) < kP
      · simp only [hlt, and_true, ↓reduceIte]
        by_cases hr : l.1 / (kP + kM) = r₀.1
        · simp [hr]
        · have hrne : (⟨l.1 / (kP + kM), (Nat.div_lt_iff_lt_mul hpos).mpr l.2⟩ : Fin p) ≠ r₀ :=
            fun h => hr (congrArg Fin.val h)
          simp [hr, Function.update_of_ne hrne]
      · simp [hlt]
    rw [hsched]
    have hrem := remark1_noisyCircuit_affine_tied_deriv_bound C c₀ S hS ω hω hq0 hq1 hXL hYL hZL
      hmin hmin0 hdep ρ₀ slope offset (γ r₀)
    have hsum_le :
        (∑ l : Fin (p * (kP + kM)), ∑ m : Fin (C.layers l).length,
          |slope l m| * ((C.layers l).get m).etaL1) ≤ (gP : ℝ) * ηP := by
      have hlayer (l : Fin (p * (kP + kM))) :
          (∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) ≤
            if l.1 / (kP + kM) = r₀.1 ∧ l.1 % (kP + kM) < kP then
              ((C.layers l).length : ℝ) * ηP
            else 0 := by
        by_cases hc : l.1 / (kP + kM) = r₀.1 ∧ l.1 % (kP + kM) < kP
        · have hs1 : ∀ m : Fin (C.layers l).length, |slope l m| = 1 := fun m => by
            simp only [slope]; split_ifs; exact abs_one
          have hite : (if l.1 / (kP + kM) = r₀.1 ∧ l.1 % (kP + kM) < kP then
              ((C.layers l).length : ℝ) * ηP else 0) = ((C.layers l).length : ℝ) * ηP := by
            split_ifs; rfl
          simp only [hs1, one_mul]
          rw [hite]
          calc ∑ m : Fin (C.layers l).length, ((C.layers l).get m).etaL1
              ≤ ∑ _m : Fin (C.layers l).length, ηP := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hlay : C.layers l = P_layers ⟨l.1 % (kP + kM), hc.2⟩ := by
                  simp [C, qaoaCircuit, hc.2]
                have hget : ((C.layers l).get m).etaL1 =
                    ((P_layers ⟨l.1 % (kP + kM), hc.2⟩).get (m.cast (by rw [hlay]))).etaL1 := by
                  congr 1; exact List.get_of_eq hlay m
                rw [hget]; exact hηP _ _
            _ = ((C.layers l).length : ℝ) * ηP := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        · have hs0 : ∀ m : Fin (C.layers l).length, |slope l m| = 0 := fun m => by
            simp only [slope, hc, ↓reduceIte, abs_zero]
          simp only [hs0, zero_mul, Finset.sum_const_zero, hc, ↓reduceIte]; exact le_rfl
      calc ∑ l : Fin (p * (kP + kM)), ∑ m : Fin (C.layers l).length,
              |slope l m| * ((C.layers l).get m).etaL1
          ≤ ∑ l : Fin (p * (kP + kM)),
              if l.1 / (kP + kM) = r₀.1 ∧ l.1 % (kP + kM) < kP then
                ((C.layers l).length : ℝ) * ηP
              else 0 := Finset.sum_le_sum fun l _ => hlayer l
        _ = (gP : ℝ) * ηP := by
            rw [← Finset.sum_filter]
            by_cases hkP : kP = 0
            · subst hkP; simp [gP]
            · have hkpos : 0 < kP + kM := by omega
              dsimp only [gP]; rw [Nat.cast_sum, Finset.sum_mul]
              refine Finset.sum_bij (fun l hl => (⟨l.1 % (kP + kM), (Finset.mem_filter.mp hl).2.2⟩ : Fin kP))
                (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro l₁ hl₁ l₂ hl₂ heq
                have hd1 := (Finset.mem_filter.mp hl₁).2.1
                have hd2 := (Finset.mem_filter.mp hl₂).2.1
                have hm : l₁.1 % (kP + kM) = l₂.1 % (kP + kM) := congrArg Fin.val heq
                apply Fin.ext
                have h1 := Nat.div_add_mod l₁.1 (kP + kM)
                have h2 := Nat.div_add_mod l₂.1 (kP + kM)
                rw [hd1, hm] at h1; rw [hd2] at h2; omega
              · intro j _
                have hidx : r₀.1 * (kP + kM) + j.1 < p * (kP + kM) := by
                  have hr : r₀.1 + 1 ≤ p := r₀.2
                  calc r₀.1 * (kP + kM) + j.1
                      < r₀.1 * (kP + kM) + (kP + kM) := by omega
                    _ = (r₀.1 + 1) * (kP + kM) := by ring
                    _ ≤ p * (kP + kM) := Nat.mul_le_mul_right _ hr
                refine ⟨⟨r₀.1 * (kP + kM) + j.1, hidx⟩, ?_, ?_⟩
                · rw [Finset.mem_filter]
                  have hmod : (r₀.1 * (kP + kM) + j.1) % (kP + kM) = j.1 := by
                    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  have hdiv : (r₀.1 * (kP + kM) + j.1) / (kP + kM) = r₀.1 := by
                    rw [mul_comm r₀.1 (kP + kM), Nat.mul_add_div hkpos,
                      Nat.div_eq_of_lt (by omega), add_zero]
                  refine ⟨Finset.mem_univ _, hdiv, ?_⟩
                  dsimp only; rw [hmod]; exact j.2
                · apply Fin.ext; dsimp only
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              · intro l hl
                have hlt := (Finset.mem_filter.mp hl).2.2
                have hlay : C.layers l = P_layers ⟨l.1 % (kP + kM), hlt⟩ := by
                  simp [C, qaoaCircuit, hlt]
                rw [hlay]
    exact hrem.trans ((mul_le_mul_of_nonneg_right hsum_le hG0).trans (le_of_eq (by ring)))

/-- Ring-of-disagrees MaxCut problem Hamiltonian `H_P = (1/2) ∑_{j : Fin (2m)} Z_j Z_{(j+1) mod 2m}`
(Fig. 6a, `c017`). -/
noncomputable def ringOfDisagreesH (m : ℕ) (hm : 1 ≤ m) :
    Matrix (Reg (2 * m)) (Reg (2 * m)) ℂ :=
  ∑ j : Fin (2 * m),
    (1 / 2 : ℂ) • pauliWord (twoPauliWord j ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ 3 3)

/-- Parallel CNOT layer on a disjoint list of `(ctrl, targ)` qubit pairs. -/
noncomputable def parallelCnotUnitary {n : ℕ} :
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) → Matrix.unitaryGroup (Reg n) ℂ
  | [] => 1
  | p :: rest => parallelCnotUnitary rest * cnotUnitary p.1.1 p.1.2 p.2

/-- Parallel `R_Z` rotation layer implementing `∏_p exp(-i (γ/2) Z_{p.2})` on a list of pairs. -/
noncomputable def parallelRzSlots {n : ℕ} (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) : AnsatzLayer n :=
  pairs.map fun p =>
    { support := {singlePauliWord p.1.2 3}
      eta := fun _ => 1 / 2
      fixedUnitary := 1 }

/-- A 3-layer native hardware block (`CNOT` → parallel `R_Z(γ)` → `CNOT`) implementing a matching
of pairwise-disjoint `ZZ` rotations `∏_p exp(-i (γ/2) Z_{p.1} Z_{p.2})`. -/
noncomputable def matchingThreeLayers {n : ℕ}
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 }) : Fin 3 → AnsatzLayer n
  | ⟨0, _⟩ => [{ support := ∅, eta := fun _ => 0, fixedUnitary := parallelCnotUnitary pairs }]
  | ⟨1, _⟩ => parallelRzSlots pairs
  | ⟨2, _⟩ => [{ support := ∅, eta := fun _ => 0, fixedUnitary := parallelCnotUnitary pairs }]

/-- Helper: conjugation of a pairwise-disjoint matching's parallel `R_Z` layer by its parallel
`CNOT` layer equals the exact product of `exp(-i (γ/2) Z_{c} Z_{t})` rotations. -/
private theorem matching_threeLayer_prod_eq {n : ℕ}
    (pairs : List { p : Fin n × Fin n // p.1 ≠ p.2 })
    (hdisj : pairs.Pairwise fun a b =>
      a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2)
    (γ : ℝ) :
    (parallelCnotUnitary pairs).val *
      (evalAnsatzLayer (parallelRzSlots pairs) (fun _ => γ)).val *
      (parallelCnotUnitary pairs).val =
    pairs.foldr
      (fun p acc => acc * expRot ((1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) γ) 1 := by
  induction pairs with
  | nil =>
    change (1 : Matrix (Reg n) (Reg n) ℂ) * (1 : Matrix (Reg n) (Reg n) ℂ) * 1 = 1
    simp
  | cons p rest ih =>
    have hdisj_p := (List.pairwise_cons.mp hdisj).1
    have hdisj_rest := (List.pairwise_cons.mp hdisj).2
    have hih := ih hdisj_rest
    set Cp : Matrix (Reg n) (Reg n) ℂ := cnotMat p.1.1 p.1.2
    set Crest : Matrix (Reg n) (Reg n) ℂ := (parallelCnotUnitary rest).val
    set Rrest : Matrix (Reg n) (Reg n) ℂ := (evalAnsatzLayer (parallelRzSlots rest) (fun _ => γ)).val
    set Rp : Matrix (Reg n) (Reg n) ℂ := expRot ((1 / 2 : ℂ) • pauliWord (singlePauliWord p.1.2 3)) γ
    have hCp_comm_Crest : Commute Cp Crest := by
      change Commute Cp (parallelCnotUnitary rest).val
      clear ih hih hdisj hdisj_rest Crest Rrest
      induction rest with
      | nil => exact Commute.one_right Cp
      | cons q rest' ih' =>
        have hq := hdisj_p q List.mem_cons_self
        have hCp_q : Commute Cp (cnotMat q.1.1 q.1.2) :=
          cnotMat_comm_of_disjoint hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
        have hCp_r := ih' (fun b hb => hdisj_p b (List.mem_cons_of_mem q hb))
        change Commute Cp ((parallelCnotUnitary rest').val * cnotMat q.1.1 q.1.2)
        exact hCp_r.mul_right hCp_q
    have hCp_comm_Rrest : Commute Cp Rrest := by
      change Commute Cp (evalAnsatzLayer (parallelRzSlots rest) (fun _ => γ)).val
      clear ih hih hdisj hdisj_rest hCp_comm_Crest Crest Rrest
      induction rest with
      | nil => exact Commute.one_right Cp
      | cons q rest' ih' =>
        have hq := hdisj_p q List.mem_cons_self
        have hCp_r := ih' (fun b hb => hdisj_p b (List.mem_cons_of_mem q hb))
        have hCp_Rq : Commute Cp (expRot ((1 / 2 : ℂ) • pauliWord (singlePauliWord q.1.2 3)) γ) := by
          have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
          rw [h1, expRot_real_smul]
          have hP2 : pauliWord (singlePauliWord q.1.2 3) * pauliWord (singlePauliWord q.1.2 3) = 1 := by
            have hu := word_unitary (singlePauliWord q.1.2 3)
            rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
            exact hu
          rw [expRot_of_sq_one hP2]
          have hcZ : Commute Cp (pauliWord (singlePauliWord q.1.2 3)) :=
            cnotMat_comm_zString_of_targ_zero p.2
              (fun j => by
                unfold singlePauliWord
                by_cases h : j = q.1.2
                · subst h; right; simp
                · left; simp [Function.update_of_ne h])
              (by simp [singlePauliWord, Function.update_of_ne hq.2.2.2])
          exact (Commute.smul_right (Commute.one_right Cp) _).sub_right (hcZ.smul_right _)
        have hstep :
            (evalAnsatzLayer (parallelRzSlots (q :: rest')) (fun _ => γ)).val =
              (evalAnsatzLayer (parallelRzSlots rest') (fun _ => γ)).val *
                expRot ((1 / 2 : ℂ) • pauliWord (singlePauliWord q.1.2 3)) γ := by
          change (evalAnsatzLayer (parallelRzSlots rest') (fun _ => γ)).val *
              (expRot (pauliObservable {singlePauliWord q.1.2 3} (fun _ => 1 / 2)) γ * 1) = _
          simp only [Matrix.mul_one, pauliObservable, Finset.sum_singleton]
          norm_num
        rw [hstep]
        exact hCp_r.mul_right hCp_Rq
    have hCrest_comm_Rp : Commute Crest Rp := by
      change Commute (parallelCnotUnitary rest).val Rp
      clear ih hih hdisj hdisj_rest hCp_comm_Crest hCp_comm_Rrest Crest Rrest
      induction rest with
      | nil => exact Commute.one_left Rp
      | cons q rest' ih' =>
        have hq := hdisj_p q List.mem_cons_self
        have hrest_comm := ih' (fun b hb => hdisj_p b (List.mem_cons_of_mem q hb))
        have hq_comm : Commute (cnotMat q.1.1 q.1.2) Rp := by
          have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
          dsimp only [Rp]; rw [h1, expRot_real_smul]
          have hP2 : pauliWord (singlePauliWord p.1.2 3) * pauliWord (singlePauliWord p.1.2 3) = 1 := by
            have hu := word_unitary (singlePauliWord p.1.2 3)
            rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
            exact hu
          rw [expRot_of_sq_one hP2]
          have hcZ : Commute (cnotMat q.1.1 q.1.2) (pauliWord (singlePauliWord p.1.2 3)) :=
            cnotMat_comm_zString_of_targ_zero q.2
              (fun j => by
                unfold singlePauliWord
                by_cases h : j = p.1.2
                · subst h; right; simp
                · left; simp [Function.update_of_ne h])
              (by simp [singlePauliWord, Function.update_of_ne hq.2.2.2.symm])
          exact (Commute.smul_right (Commute.one_right _) _).sub_right (hcZ.smul_right _)
        change Commute ((parallelCnotUnitary rest').val * cnotMat q.1.1 q.1.2) Rp
        exact hrest_comm.mul_left hq_comm
    have heval_cons :
        (evalAnsatzLayer (parallelRzSlots (p :: rest)) (fun _ => γ)).val = Rrest * Rp := by
      change (evalAnsatzLayer (parallelRzSlots rest) (fun _ => γ)).val *
          (expRot (pauliObservable {singlePauliWord p.1.2 3} (fun _ => 1 / 2)) γ * 1) = Rrest * Rp
      simp only [Matrix.mul_one, pauliObservable, Finset.sum_singleton]
      norm_num; rfl
    have hC_cons : (parallelCnotUnitary (p :: rest)).val = Crest * Cp := rfl
    rw [hC_cons, heval_cons, List.foldr_cons, ← hih, ← cnot_rz_cnot_eq_zzRot p.2 γ]
    calc (Crest * Cp) * (Rrest * Rp) * (Crest * Cp)
        = Crest * (Cp * Rrest) * (Rp * Crest) * Cp := by simp only [Matrix.mul_assoc]
      _ = Crest * (Rrest * Cp) * (Crest * Rp) * Cp := by
          rw [hCp_comm_Rrest.eq, hCrest_comm_Rp.symm.eq]
      _ = Crest * Rrest * (Cp * Crest) * (Rp * Cp) := by simp only [Matrix.mul_assoc]
      _ = Crest * Rrest * (Crest * Cp) * (Rp * Cp) := by rw [hCp_comm_Crest.eq]
      _ = (Crest * Rrest * Crest) * (Cp * Rp * Cp) := by simp only [Matrix.mul_assoc]

/-- Even-edge matching `{(2i, 2i + 1) : i < m}` on the `2m`-qubit ring. -/
def ringEvenPairs (m : ℕ) : List { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 } :=
  (List.finRange m).map fun i =>
    ⟨(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩), fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega⟩

/-- Odd-edge matching `{(2i + 1, (2i + 2) mod 2m) : i < m}` on the `2m`-qubit ring. -/
def ringOddPairs (m : ℕ) (hm : 1 ≤ m) : List { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 } :=
  (List.finRange m).map fun i =>
    ⟨(⟨2 * i.1 + 1, by omega⟩, ⟨(2 * i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩), fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have hle : 2 * i.1 + 2 ≤ 2 * m := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [heq, Nat.mod_self] at hv; omega⟩

/-- Exact 6-layer native hardware compilation (`k_P = 6`) of the Ring-of-Disagrees QAOA problem
unitary `exp(-i γ H_P)` (Fig. 6a, `c017`): 3 layers for even edges + 3 layers for odd edges. -/
noncomputable def ringOfDisagreesLayers (m : ℕ) (hm : 1 ≤ m) : Fin 6 → AnsatzLayer (2 * m)
  | ⟨0, _⟩ => matchingThreeLayers (ringEvenPairs m) 0
  | ⟨1, _⟩ => matchingThreeLayers (ringEvenPairs m) 1
  | ⟨2, _⟩ => matchingThreeLayers (ringEvenPairs m) 2
  | ⟨3, _⟩ => matchingThreeLayers (ringOddPairs m hm) 0
  | ⟨4, _⟩ => matchingThreeLayers (ringOddPairs m hm) 1
  | ⟨5, _⟩ => matchingThreeLayers (ringOddPairs m hm) 2

/-- **Fig. 6(a) exact 6-layer Ring-of-Disagrees compilation theorem (`c017`)**:
For EVERY even qubit count `n = 2m` (`m ≥ 1`) and EVERY angle `γ : ℝ`, evaluating the 6 native
hardware layers `ringOfDisagreesLayers m hm` (`k_P = 6`) reproduces the exact problem unitary
`exp(-i γ H_P)` with `H_P = (1/2) ∑_j Z_j Z_{(j+1) mod 2m}`! -/
theorem ringOfDisagrees_sixLayer_unitary_eq (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) :
    (evalAnsatzLayer (ringOfDisagreesLayers m hm 5) (fun _ => γ)).val *
      (evalAnsatzLayer (ringOfDisagreesLayers m hm 4) (fun _ => γ)).val *
      (evalAnsatzLayer (ringOfDisagreesLayers m hm 3) (fun _ => γ)).val *
      (evalAnsatzLayer (ringOfDisagreesLayers m hm 2) (fun _ => γ)).val *
      (evalAnsatzLayer (ringOfDisagreesLayers m hm 1) (fun _ => γ)).val *
      (evalAnsatzLayer (ringOfDisagreesLayers m hm 0) (fun _ => γ)).val =
    expRot (ringOfDisagreesH m hm) γ := by
  have heven_disj : (ringEvenPairs m).Pairwise fun a b =>
      a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2 := by
    unfold ringEvenPairs
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp_of_mem fun {i j} _ _ hij => ?_
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    refine ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  have hodd_disj : (ringOddPairs m hm).Pairwise fun a b =>
      a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2 := by
    unfold ringOddPairs
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp_of_mem fun {i j} _ _ hij => ?_
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hmod (k : Fin m) : (2 * k.1 + 2) % (2 * m) = if k.1 + 1 = m then 0 else 2 * k.1 + 2 := by
      split_ifs with hk
      · have : 2 * k.1 + 2 = 2 * m := by omega
        rw [this, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    refine ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; rw [hmod j] at this; split_ifs at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; rw [hmod i] at this; split_ifs at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; rw [hmod i, hmod j] at this; split_ifs at this <;> omega⟩
  have hfixed_eval (pairs : List { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 }) :
      (evalAnsatzLayer (matchingThreeLayers pairs 0) (fun _ => γ)).val = (parallelCnotUnitary pairs).val ∧
      (evalAnsatzLayer (matchingThreeLayers pairs 2) (fun _ => γ)).val = (parallelCnotUnitary pairs).val := by
    constructor <;>
    · change ((1 : Matrix.unitaryGroup (Reg (2 * m)) ℂ) *
        (expRotUnitary _ γ * parallelCnotUnitary pairs)).val = _
      have h0 : expRot (pauliObservable (∅ : Finset (Fin (2 * m) → Fin 4)) (fun _ => 0)) γ = 1 := by
        simp [pauliObservable, expRot, NormedSpace.exp_zero]
      change (1 : Matrix (Reg (2 * m)) (Reg (2 * m)) ℂ) *
        (expRot (pauliObservable ∅ (fun _ => 0)) γ * (parallelCnotUnitary pairs).val) = _
      rw [h0, Matrix.one_mul, Matrix.one_mul]
  have heven := matching_threeLayer_prod_eq (ringEvenPairs m) heven_disj γ
  have hodd := matching_threeLayer_prod_eq (ringOddPairs m hm) hodd_disj γ
  have hfold_exp (pairs : List { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 }) :
      pairs.foldr
        (fun p acc => acc * expRot ((1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) γ) 1 =
      expRot (pairs.foldr
        (fun p acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) 0) γ := by
    have hdiag_two (a b : Fin (2 * m)) (j : Fin (2 * m)) :
        twoPauliWord a b 3 3 j = 0 ∨ twoPauliWord a b 3 3 j = 3 := by
      unfold twoPauliWord
      by_cases h1 : j = b
      · subst h1; right; simp
      · rw [Function.update_of_ne h1]
        by_cases h2 : j = a
        · subst h2; right; simp
        · left; simp [Function.update_of_ne h2]
    have hcomm_sum (L : List { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 })
        (p : { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 }) :
        Commute (L.foldr (fun q acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord q.1.1 q.1.2 3 3)) 0)
          ((1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) := by
      induction L with
      | nil => exact Commute.zero_left _
      | cons q rest' ih' =>
        simp only [List.foldr_cons]
        exact ih'.add_left (((commute_pauliWord_of_diagZ (hdiag_two q.1.1 q.1.2)
          (hdiag_two p.1.1 p.1.2)).smul_left _).smul_right _)
    induction pairs with
    | nil => simp [expRot, NormedSpace.exp_zero]
    | cons p rest' ih' =>
      simp only [List.foldr_cons]
      rw [ih']
      unfold expRot
      have hc := hcomm_sum rest' p
      have hc' : Commute
          (γ • (-Complex.I) • rest'.foldr (fun q acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord q.1.1 q.1.2 3 3)) 0)
          (γ • (-Complex.I) • ((1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3))) :=
        ((hc.smul_left _).smul_right _).smul_left _ |>.smul_right _
      rw [← Matrix.exp_add_of_commute _ _ hc', ← smul_add, ← smul_add]
  have hLHS :
      (evalAnsatzLayer (ringOfDisagreesLayers m hm 5) (fun _ => γ)).val *
        (evalAnsatzLayer (ringOfDisagreesLayers m hm 4) (fun _ => γ)).val *
        (evalAnsatzLayer (ringOfDisagreesLayers m hm 3) (fun _ => γ)).val *
        (evalAnsatzLayer (ringOfDisagreesLayers m hm 2) (fun _ => γ)).val *
        (evalAnsatzLayer (ringOfDisagreesLayers m hm 1) (fun _ => γ)).val *
        (evalAnsatzLayer (ringOfDisagreesLayers m hm 0) (fun _ => γ)).val =
      expRot ((ringOddPairs m hm).foldr
        (fun p acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) 0) γ *
      expRot ((ringEvenPairs m).foldr
        (fun p acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) 0) γ := by
    have hE := hfixed_eval (ringEvenPairs m)
    have hO := hfixed_eval (ringOddPairs m hm)
    change (evalAnsatzLayer (matchingThreeLayers (ringOddPairs m hm) 2) (fun _ => γ)).val *
      (evalAnsatzLayer (matchingThreeLayers (ringOddPairs m hm) 1) (fun _ => γ)).val *
      (evalAnsatzLayer (matchingThreeLayers (ringOddPairs m hm) 0) (fun _ => γ)).val *
      (evalAnsatzLayer (matchingThreeLayers (ringEvenPairs m) 2) (fun _ => γ)).val *
      (evalAnsatzLayer (matchingThreeLayers (ringEvenPairs m) 1) (fun _ => γ)).val *
      (evalAnsatzLayer (matchingThreeLayers (ringEvenPairs m) 0) (fun _ => γ)).val = _
    rw [hO.2, hO.1, hE.2, hE.1]
    have hassoc : ∀ A B C D E F : Matrix (Reg (2 * m)) (Reg (2 * m)) ℂ,
        A * B * C * D * E * F = (A * B * C) * (D * E * F) := fun _ _ _ _ _ _ => by
      simp only [Matrix.mul_assoc]
    dsimp only [matchingThreeLayers]
    rw [hassoc, hodd, heven, hfold_exp, hfold_exp]
  rw [hLHS]
  have hcomm_eo :
      Commute
        (γ • (-Complex.I) • (ringOddPairs m hm).foldr
          (fun p acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) 0)
        (γ • (-Complex.I) • (ringEvenPairs m).foldr
          (fun p acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) 0) := by
    have hdiag_two (a b : Fin (2 * m)) (j : Fin (2 * m)) :
        twoPauliWord a b 3 3 j = 0 ∨ twoPauliWord a b 3 3 j = 3 := by
      unfold twoPauliWord
      by_cases h1 : j = b
      · subst h1; right; simp
      · rw [Function.update_of_ne h1]
        by_cases h2 : j = a
        · subst h2; right; simp
        · left; simp [Function.update_of_ne h2]
    have hgen (L₁ L₂ : List { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 }) :
        Commute (L₁.foldr (fun q acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord q.1.1 q.1.2 3 3)) 0)
          (L₂.foldr (fun q acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord q.1.1 q.1.2 3 3)) 0) := by
      induction L₁ with
      | nil => exact Commute.zero_left _
      | cons p r1 ih1 =>
        simp only [List.foldr_cons]
        refine ih1.add_left ?_
        clear ih1
        induction L₂ with
        | nil => exact Commute.zero_right _
        | cons q r2 ih2 =>
          simp only [List.foldr_cons]
          exact ih2.add_right (((commute_pauliWord_of_diagZ (hdiag_two p.1.1 p.1.2)
            (hdiag_two q.1.1 q.1.2)).smul_left _).smul_right _)
    exact (((hgen _ _).smul_left _).smul_right _).smul_left _ |>.smul_right _
  unfold expRot
  rw [← Matrix.exp_add_of_commute _ _ hcomm_eo, ← smul_add, ← smul_add]
  congr 3
  have hfold_sum (l : List { p : Fin (2 * m) × Fin (2 * m) // p.1 ≠ p.2 }) :
      l.foldr (fun p acc => acc + (1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)) 0 =
        (l.map fun p => (1 / 2 : ℂ) • pauliWord (twoPauliWord p.1.1 p.1.2 3 3)).sum := by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih, add_comm]
  rw [hfold_sum, hfold_sum]
  unfold ringOddPairs ringEvenPairs ringOfDisagreesH
  rw [List.map_map, List.map_map]
  have hfin_sum (f : Fin m → Matrix (Reg (2 * m)) (Reg (2 * m)) ℂ) :
      ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
    rw [← Fin.sum_univ_def]
  rw [hfin_sum, hfin_sum, ← Finset.sum_add_distrib]
  have hsplit_2m :
      ∑ j : Fin (2 * m),
        (1 / 2 : ℂ) • pauliWord (twoPauliWord j ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ 3 3) =
      ∑ i : Fin m,
        ((1 / 2 : ℂ) • pauliWord (twoPauliWord ⟨2 * i.1 + 1, by omega⟩
            ⟨(2 * i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ 3 3) +
         (1 / 2 : ℂ) • pauliWord (twoPauliWord ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ 3 3)) := by
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := Sum.elim (fun i => ⟨2 * i.1, by omega⟩) (fun i => ⟨2 * i.1 + 1, by omega⟩)
        invFun := fun j => if h : j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩
                           else Sum.inr ⟨j.1 / 2, by omega⟩
        left_inv := fun s => by
          rcases s with i | i
          · simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
            simp only [Sum.elim_inr, hmod, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun j => by
          by_cases h : j.1 % 2 = 0
          · simp only [h, ↓reduceDIte, Sum.elim_inl]; apply Fin.ext; dsimp only; omega
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; apply Fin.ext; dsimp only; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type, add_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· + ·) rfl ?_
    have hfin : (⟨(2 * i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hfin]
  rw [hsplit_2m]
  rfl

/-! ### 6.3 1-D Linear-Nearest-Neighbor SWAP-Network compiler depth bounds (`c018`) -/

/-- A depth-`D` 1-D linear-nearest-neighbor (LNN) 2-qubit gate schedule on `n` physical qubits.
Each layer `t : Fin D` applies a disjoint set of adjacent 2-qubit gates on physical pairs
`(p, p + 1)` (`p ∈ active t`), optionally swapping the logical qubits on that pair (`isSwap t p`). -/
structure LNN1DSchedule (n D : ℕ) where
  active : Fin D → Finset (Fin n)
  in_bounds : ∀ t p, p ∈ active t → p.1 + 1 < n
  disjoint_pairs : ∀ t p₁, p₁ ∈ active t → ∀ p₂, p₂ ∈ active t →
    p₁ ≠ p₂ → p₁.1 + 1 ≠ p₂.1 ∧ p₂.1 + 1 ≠ p₁.1
  isSwap : Fin D → Fin n → Bool

namespace LNN1DSchedule

/-- Physical-to-physical permutation performed by the SWAPs in layer `t`. -/
def layerSwapMap {n D : ℕ} (S : LNN1DSchedule n D) (t : Fin D) (pos : Fin n) : Fin n :=
  if h1 : pos ∈ S.active t ∧ S.isSwap t pos = true then
    ⟨pos.1 + 1, S.in_bounds t pos h1.1⟩
  else if h2 : ∃ hpos : 0 < pos.1,
      (⟨pos.1 - 1, by omega⟩ : Fin n) ∈ S.active t ∧
      S.isSwap t ⟨pos.1 - 1, by omega⟩ = true then
    ⟨pos.1 - 1, by omega⟩
  else pos

theorem layerSwapMap_involutive {n D : ℕ} (S : LNN1DSchedule n D) (t : Fin D) (pos : Fin n) :
    S.layerSwapMap t (S.layerSwapMap t pos) = pos := by
  by_cases h1 : pos ∈ S.active t ∧ S.isSwap t pos = true
  · have hs1 : S.layerSwapMap t pos = ⟨pos.1 + 1, S.in_bounds t pos h1.1⟩ := by
      unfold layerSwapMap; split_ifs; rfl
    rw [hs1]
    set q : Fin n := ⟨pos.1 + 1, S.in_bounds t pos h1.1⟩
    have hq_not1 : ¬ (q ∈ S.active t ∧ S.isSwap t q = true) := by
      intro hq
      have hne : pos ≠ q := fun h => by have := congrArg Fin.val h; dsimp only [q] at this; omega
      exact (S.disjoint_pairs t pos h1.1 q hq.1 hne).1 rfl
    have hq_2 : ∃ hq0 : 0 < q.1, (⟨q.1 - 1, by omega⟩ : Fin n) ∈ S.active t ∧
        S.isSwap t ⟨q.1 - 1, by omega⟩ = true := by
      refine ⟨by dsimp [q]; omega, ?_⟩
      have heq : (⟨q.1 - 1, by omega⟩ : Fin n) = pos := Fin.ext (Nat.add_sub_cancel pos.1 1)
      simpa [heq] using h1
    unfold layerSwapMap; split_ifs
    exact Fin.ext (Nat.add_sub_cancel pos.1 1)
  · by_cases h2 : ∃ hpos : 0 < pos.1,
        (⟨pos.1 - 1, by omega⟩ : Fin n) ∈ S.active t ∧
        S.isSwap t ⟨pos.1 - 1, by omega⟩ = true
    · have hs1 : S.layerSwapMap t pos = ⟨pos.1 - 1, by omega⟩ := by
        unfold layerSwapMap; split_ifs; rfl
      rw [hs1]
      rcases h2 with ⟨hpos, hmem, hsw⟩
      set p : Fin n := ⟨pos.1 - 1, by omega⟩
      have hp1 : p ∈ S.active t ∧ S.isSwap t p = true := ⟨hmem, hsw⟩
      unfold layerSwapMap; split_ifs
      exact Fin.ext (by dsimp [p]; omega)
    · have hs1 : S.layerSwapMap t pos = pos := by
        unfold layerSwapMap; split_ifs; rfl
      rw [hs1, hs1]

/-- Layer-`t` SWAP permutation `Equiv.Perm (Fin n)`. -/
def layerPerm {n D : ℕ} (S : LNN1DSchedule n D) (t : Fin D) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (S.layerSwapMap t) (S.layerSwapMap_involutive t)

/-- Logical-to-physical position map `posAt k u` of logical qubit `u` right before layer `k`
(`0 ≤ k ≤ D`). -/
def posAt {n D : ℕ} (S : LNN1DSchedule n D) : (k : ℕ) → k ≤ D → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl (Fin n)
  | k + 1, hk => (S.posAt k (Nat.le_of_succ_le hk)).trans (S.layerPerm ⟨k, hk⟩)

/-- Logical qubits `{u, v}` interact in `S` if they occupy some active adjacent physical pair
`(p, p + 1)` in some layer `t : Fin D`. -/
def realizesPair {n D : ℕ} (S : LNN1DSchedule n D) (u v : Fin n) : Prop :=
  ∃ (t : Fin D) (p : Fin n) (hp : p ∈ S.active t),
    let pos := S.posAt t.1 (le_of_lt t.2)
    let q : Fin n := ⟨p.1 + 1, S.in_bounds t p hp⟩
    (pos u = p ∧ pos v = q) ∨ (pos u = q ∧ pos v = p)

/-- **Extensive-degree lower bound (`c018`, Sherrington–Kirkpatrick / high-degree MaxCut)**:
In any depth-`D` 1-D LNN schedule (in fact any disjoint 2-qubit schedule), each logical qubit `u`
interacts with at most one partner per layer, so realizing `deg` distinct incident edges requires
depth `D ≥ deg` (hence `D ≥ n - 1 = Ω(n)` for complete / SK graphs). -/
theorem lnn1d_depth_ge_vertex_degree {n D : ℕ} (S : LNN1DSchedule n D)
    (u : Fin n) (N : Finset (Fin n)) (hN : ∀ v ∈ N, u ≠ v ∧ S.realizesPair u v) :
    N.card ≤ D := by
  classical
  by_cases hD : D = 0
  · subst hD
    have hemp : N = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => Fin.elim0 (hN v hv).2.choose
    simp [hemp]
  · let witness : Fin n → Fin D := fun v =>
      if hv : v ∈ N then (hN v hv).2.choose else ⟨0, Nat.pos_of_ne_zero hD⟩
    have hinj : Set.InjOn witness (N : Set (Fin n)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ N := hv₁
      have hv₂' : v₂ ∈ N := hv₂
      set t₁ := (hN v₁ hv₁').2.choose
      set t₂ := (hN v₂ hv₂').2.choose
      have ht_eq : t₁ = t₂ := by simpa [witness, hv₁', hv₂', t₁, t₂] using heq
      have hs1 : ∃ (p : Fin n) (hp : p ∈ S.active t₁),
          let pos := S.posAt t₁.1 (le_of_lt t₁.2)
          let q : Fin n := ⟨p.1 + 1, S.in_bounds t₁ p hp⟩
          (pos u = p ∧ pos v₁ = q) ∨ (pos u = q ∧ pos v₁ = p) :=
        (hN v₁ hv₁').2.choose_spec
      have hs2 : ∃ (p : Fin n) (hp : p ∈ S.active t₂),
          let pos := S.posAt t₂.1 (le_of_lt t₂.2)
          let q : Fin n := ⟨p.1 + 1, S.in_bounds t₂ p hp⟩
          (pos u = p ∧ pos v₂ = q) ∨ (pos u = q ∧ pos v₂ = p) :=
        (hN v₂ hv₂').2.choose_spec
      rw [← ht_eq] at hs2
      obtain ⟨p₁, hp₁, h1⟩ := hs1
      obtain ⟨p₂, hp₂, h2⟩ := hs2
      set pos := S.posAt t₁.1 (le_of_lt t₁.2)
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have hd := S.disjoint_pairs t₁ p₁ hp₁ p₂ hp₂ hne
        rcases h1 with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> rcases h2 with ⟨hu2, _⟩ | ⟨hu2, _⟩
        · exact hne (hu1.symm.trans hu2)
        · have := congrArg Fin.val (hu1.symm.trans hu2); dsimp only at this; exact hd.2 this.symm
        · have := congrArg Fin.val (hu1.symm.trans hu2); dsimp only at this; exact hd.1 this
        · have := congrArg Fin.val (hu1.symm.trans hu2); dsimp only at this
          exact hne (Fin.ext (by omega))
      subst hp_eq
      rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · exact pos.injective (hv1.trans hv2.symm)
      · have := congrArg Fin.val (hu1.symm.trans hu2); dsimp only at this; omega
      · have := congrArg Fin.val (hu1.symm.trans hu2); dsimp only at this; omega
      · exact pos.injective (hv1.trans hv2.symm)
    calc N.card = (N.image witness).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = D := Fintype.card_fin D

/-- **Dense 2-body / MaxCut lower bound (`c018`)**:
Each layer of `S : LNN1DSchedule n D` executes at most `⌊n / 2⌋` disjoint 2-qubit gates, so
realizing `|E|` distinct unordered pairs requires `2 * |E| ≤ D * n` (and for dense graphs
`|E| ≥ c₀ n²`, depth `D ≥ 2 c₀ n = Ω(n)`). -/
theorem lnn1d_depth_ge_edge_count_div_half {n D : ℕ} (S : LNN1DSchedule n D)
    (E : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ∃ u v : Fin n, e = s(u, v) ∧ u ≠ v ∧ S.realizesPair u v) :
    2 * E.card ≤ D * n := by
  classical
  have hlayer_card (t : Fin D) : 2 * (S.active t).card ≤ n := by
    let leftSet : Finset (Fin n) := S.active t
    let rightSet : Finset (Fin n) := (S.active t).attach.image fun p => ⟨p.1.1 + 1, S.in_bounds t p.1 p.2⟩
    have hdisj : Disjoint leftSet rightSet := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨⟨p, hp⟩, _, rfl⟩
      by_cases hxp : ⟨p.1 + 1, S.in_bounds t p hp⟩ = p
      · have := congrArg Fin.val hxp; dsimp only at this; omega
      · exact (S.disjoint_pairs t p hp ⟨p.1 + 1, S.in_bounds t p hp⟩ hx1 (Ne.symm hxp)).1 rfl
    have hrcard : rightSet.card = (S.active t).card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab; apply Subtype.ext; apply Fin.ext
        have := congrArg Fin.val hab; dsimp only at this; omega
    have hunion := Finset.card_union_of_disjoint hdisj
    have hlcard : leftSet.card = (S.active t).card := rfl
    have hle : (leftSet ∪ rightSet).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (leftSet ∪ rightSet)
    omega
  let allSlots : Finset ((_ : Fin D) × Fin n) := Finset.univ.sigma fun t => S.active t
  have hslots_card : 2 * allSlots.card ≤ D * n := by
    dsimp only [allSlots]
    rw [Finset.card_sigma, Finset.mul_sum]
    calc ∑ t : Fin D, 2 * (S.active t).card
        ≤ ∑ _t : Fin D, n := Finset.sum_le_sum fun t _ => hlayer_card t
      _ = D * n := by simp
  let toEdge : ((_ : Fin D) × Fin n) → Option (Sym2 (Fin n)) := fun tp =>
    if hp : tp.2 ∈ S.active tp.1 then
      let pos := (S.posAt tp.1.1 (le_of_lt tp.1.2)).symm
      some s(pos tp.2, pos ⟨tp.2.1 + 1, S.in_bounds tp.1 tp.2 hp⟩)
    else none
  have hsub : E.image some ⊆ allSlots.image toEdge := by
    intro oe hoe
    rcases Finset.mem_image.mp hoe with ⟨e, he, rfl⟩
    obtain ⟨u, v, rfl, _, t, p, hp, hpair⟩ := hE e he
    rw [Finset.mem_image]
    refine ⟨⟨t, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ t, hp⟩, ?_⟩
    simp only [toEdge, hp, ↓reduceDIte]
    congr 1
    rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hv, ← hu, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rw [← hu, ← hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sym2.eq_swap]
  have hcardE : E.card ≤ allSlots.card := by
    calc E.card = (E.image some).card :=
          (Finset.card_image_of_injective E (Option.some_injective (Sym2 (Fin n)))).symm
      _ ≤ (allSlots.image toEdge).card := Finset.card_le_card hsub
      _ ≤ allSlots.card := Finset.card_image_le
  omega

/-- **Explicit `O(n)` odd-even brickwall 1-D SWAP network (`c018`)**:
In exact depth `D = n`, even layers `t` swap `(2k, 2k+1)` and odd layers `t` swap `(2k+1, 2k+2)`. -/
def oddEvenBrickwallSchedule (n : ℕ) : LNN1DSchedule n n where
  active t := Finset.univ.filter fun p : Fin n => p.1 % 2 = t.1 % 2 ∧ p.1 + 1 < n
  in_bounds _ _ hp := (Finset.mem_filter.mp hp).2.2
  disjoint_pairs t p₁ hp₁ p₂ hp₂ hne := by
    have h1 := (Finset.mem_filter.mp hp₁).2.1
    have h2 := (Finset.mem_filter.mp hp₂).2.1
    omega
  isSwap _ _ := true

/-- **Exact `O(n)` 1-D SWAP-network completeness theorem (`c018`, Kivlichan et al. [15] / O'Gorman et al. [63])**:
In the `n`-layer odd-even brickwall SWAP network `oddEvenBrickwallSchedule n`, EVERY pair of
distinct logical qubits `u ≠ v : Fin n` becomes physically adjacent on an active gate in some
layer `t : Fin n`! -/
theorem oddEvenBrickwallSchedule_realizes_all_pairs (n : ℕ) (u v : Fin n) (huv : u ≠ v) :
    (oddEvenBrickwallSchedule n).realizesPair u v := by
  let S := oddEvenBrickwallSchedule n
  let traj (t : ℕ) (x : Fin n) : ℕ :=
    if x.1 % 2 = 0 then
      if t ≤ n - 1 - x.1 then x.1 + t else 2 * n - 1 - x.1 - t
    else
      if t ≤ x.1 then x.1 - t else t - x.1 - 1
  have htraj_eq : ∀ (t : ℕ) (ht : t ≤ n) (x : Fin n),
      (S.posAt t ht x).1 = traj t x := by
    intro t
    induction t with
    | zero =>
      intro _ x; dsimp [S, LNN1DSchedule.posAt, traj]
      by_cases h : x.1 % 2 = 0 <;> simp [h]
    | succ t ih =>
      intro ht x
      have hprev := ih (Nat.le_of_succ_le ht) x
      set p : Fin n := S.posAt t (Nat.le_of_succ_le ht) x
      have hp_val : p.1 = traj t x := hprev
      have hstep_eq : S.posAt (t + 1) ht x = S.layerSwapMap ⟨t, ht⟩ p := rfl
      rw [hstep_eq]
      by_cases h1 : p ∈ S.active ⟨t, ht⟩ ∧ S.isSwap ⟨t, ht⟩ p = true
      · have hval : (S.layerSwapMap ⟨t, ht⟩ p).1 = p.1 + 1 := by
          unfold LNN1DSchedule.layerSwapMap; split_ifs; rfl
        rw [hval]
        have hmod : p.1 % 2 = t % 2 := (Finset.mem_filter.mp h1.1).2.1
        have hlt : p.1 + 1 < n := (Finset.mem_filter.mp h1.1).2.2
        dsimp only [traj] at hp_val ⊢
        by_cases hx : x.1 % 2 = 0 <;> simp only [hx, ↓reduceIte] at hp_val ⊢
        · split_ifs at hp_val ⊢ <;> omega
        · split_ifs at hp_val ⊢ <;> omega
      · by_cases h2 : ∃ hp0 : 0 < p.1,
            (⟨p.1 - 1, by omega⟩ : Fin n) ∈ S.active ⟨t, ht⟩ ∧
            S.isSwap ⟨t, ht⟩ ⟨p.1 - 1, by omega⟩ = true
        · have hval : (S.layerSwapMap ⟨t, ht⟩ p).1 = p.1 - 1 := by
            unfold LNN1DSchedule.layerSwapMap; split_ifs; rfl
          rw [hval]
          rcases h2 with ⟨hp0, hmem, _⟩
          have hmod : (p.1 - 1) % 2 = t % 2 := (Finset.mem_filter.mp hmem).2.1
          dsimp only [traj] at hp_val ⊢
          by_cases hx : x.1 % 2 = 0 <;> simp only [hx, ↓reduceIte] at hp_val ⊢
          · split_ifs at hp_val ⊢ <;> omega
          · split_ifs at hp_val ⊢ <;> omega
        · have hval : (S.layerSwapMap ⟨t, ht⟩ p).1 = p.1 := by
            unfold LNN1DSchedule.layerSwapMap; split_ifs; rfl
          rw [hval]
          have hnot1 : ¬ (p.1 % 2 = t % 2 ∧ p.1 + 1 < n) := fun hc =>
            h1 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
          have hnot2 : ¬ (0 < p.1 ∧ (p.1 - 1) % 2 = t % 2) := fun hc =>
            h2 ⟨hc.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2, by dsimp only; omega⟩, rfl⟩
          dsimp only [traj] at hp_val ⊢
          by_cases hx : x.1 % 2 = 0 <;> simp only [hx, ↓reduceIte] at hp_val ⊢
          · split_ifs at hp_val ⊢ <;> omega
          · split_ifs at hp_val ⊢ <;> omega
  -- Without loss of generality assume u.1 < v.1
  suffices hordered : ∀ a b : Fin n, a.1 < b.1 → S.realizesPair a b by
    rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
    · exact hordered u v hlt
    · obtain ⟨t, p, hp, hpair⟩ := hordered v u hgt
      refine ⟨t, p, hp, ?_⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
  intro a b hab
  have h0 : (S.posAt 0 (Nat.zero_le n) a).1 < (S.posAt 0 (Nat.zero_le n) b).1 := hab
  have hn : (S.posAt n le_rfl b).1 < (S.posAt n le_rfl a).1 := by
    rw [htraj_eq n le_rfl a, htraj_eq n le_rfl b]
    dsimp only [traj]
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0 <;>
      simp only [ha, hb, ↓reduceIte] <;> split_ifs <;> omega
  -- Find the first step t where a and b cross order
  have hex : ∃ t : ℕ, ∃ ht : t < n,
      (S.posAt t (le_of_lt ht) a).1 < (S.posAt t (le_of_lt ht) b).1 ∧
      (S.posAt (t + 1) ht b).1 < (S.posAt (t + 1) ht a).1 := by
    by_contra hall; push Not at hall
    have hmon : ∀ (k : ℕ) (hk : k ≤ n), (S.posAt k hk a).1 < (S.posAt k hk b).1 := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        have hlt := ih (Nat.le_of_succ_le hk)
        have hge := hall k hk hlt
        have hne : S.posAt (k + 1) hk a ≠ S.posAt (k + 1) hk b :=
          fun h => (ne_of_lt hab) (congrArg Fin.val ((S.posAt (k + 1) hk).injective h))
        have hne' : (S.posAt (k + 1) hk a).1 ≠ (S.posAt (k + 1) hk b).1 :=
          fun h => hne (Fin.ext h)
        omega
    exact not_lt_of_gt (hmon n le_rfl) hn
  obtain ⟨t, ht, hbefore, hafter⟩ := hex
  set pa := S.posAt t (le_of_lt ht) a
  set pb := S.posAt t (le_of_lt ht) b
  -- Since layerSwapMap moves each index by at most ±1, pa < pb and layerSwapMap pb < layerSwapMap pa
  -- forces pb = pa + 1 and pa ∈ active ⟨t, ht⟩!
  have hstep_bound (p : Fin n) :
      ((S.layerSwapMap ⟨t, ht⟩ p).1 = p.1 + 1 ∧ p ∈ S.active ⟨t, ht⟩) ∨
      ((S.layerSwapMap ⟨t, ht⟩ p).1 + 1 = p.1 ∧ 0 < p.1 ∧
        (⟨p.1 - 1, by omega⟩ : Fin n) ∈ S.active ⟨t, ht⟩) ∨
      (S.layerSwapMap ⟨t, ht⟩ p).1 = p.1 := by
    unfold LNN1DSchedule.layerSwapMap
    split_ifs with h1 h2
    · left; exact ⟨rfl, h1.1⟩
    · right; left; rcases h2 with ⟨hp0, hm, _⟩; exact ⟨by dsimp only; omega, hp0, hm⟩
    · right; right; rfl
  have ha_b := hstep_bound pa
  have hb_b := hstep_bound pb
  have hafter' : (S.layerSwapMap ⟨t, ht⟩ pb).1 < (S.layerSwapMap ⟨t, ht⟩ pa).1 := hafter
  have hpa_mem : pa ∈ S.active ⟨t, ht⟩ ∧ pb.1 = pa.1 + 1 := by
    rcases ha_b with ⟨ha1, hamem⟩ | ⟨ha2, _, _⟩ | ha3 <;>
    rcases hb_b with ⟨hb1, _⟩ | ⟨hb2, _, hbmem⟩ | hb3
    · omega
    · exact ⟨hamem, by omega⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  refine ⟨⟨t, ht⟩, pa, hpa_mem.1, Or.inl ⟨rfl, Fin.ext hpa_mem.2⟩⟩

end LNN1DSchedule

/-- A depth-`D` schedule of pairwise-disjoint `k`-qubit gates (`k ≥ 2`) on `n` qubits
(modeling dense `k`-SAT / `k`-body clauses, `c018`). -/
structure KBodySchedule (n k D : ℕ) where
  gates : Fin D → Finset (Finset (Fin n))
  card_eq : ∀ t g, g ∈ gates t → g.card = k
  pairwise_disjoint : ∀ t, (gates t : Set (Finset (Fin n))).PairwiseDisjoint id

/-- **Dense `k`-SAT / `k`-body compiler depth lower bound (`c018`, `Ω(n^{k - 1})`)**:
In any depth-`D` `k`-body circuit schedule, each layer contains at most `⌊n / k⌋` disjoint `k`-qubit
gates, so realizing `M` distinct `k`-body clauses requires `k * M ≤ D * n`. In particular, for dense
`k`-SAT (`M ≥ c₀ n^k`, `n ≥ 1`), `D ≥ c₀ k n^{k - 1} = Ω(n^{k - 1})`. -/
theorem kBodySchedule_depth_ge_clauses {n k D : ℕ} (S : KBodySchedule n k D)
    (clauses : Finset (Finset (Fin n)))
    (hreal : ∀ c ∈ clauses, ∃ t : Fin D, c ∈ S.gates t) :
    k * clauses.card ≤ D * n := by
  have hlayer (t : Fin D) : k * (S.gates t).card ≤ n := by
    have hbi := Finset.card_biUnion (s := S.gates t) (t := id)
      (fun g₁ hg₁ g₂ hg₂ hne => S.pairwise_disjoint t hg₁ hg₂ hne)
    have hsum : ∑ g ∈ S.gates t, g.card = k * (S.gates t).card := by
      calc ∑ g ∈ S.gates t, g.card
          = ∑ _g ∈ S.gates t, k := Finset.sum_congr rfl fun g hg => S.card_eq t g hg
        _ = k * (S.gates t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : ((S.gates t).biUnion id).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ ((S.gates t).biUnion id)
    rw [hbi] at hle
    simp only [id_eq] at hle
    omega
  have hsub : clauses ⊆ Finset.univ.biUnion S.gates := fun c hc => by
    obtain ⟨t, ht⟩ := hreal c hc
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩
  have hcard : clauses.card ≤ ∑ t : Fin D, (S.gates t).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc k * clauses.card
      ≤ k * ∑ t : Fin D, (S.gates t).card := Nat.mul_le_mul_left k hcard
    _ = ∑ t : Fin D, k * (S.gates t).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _t : Fin D, n := Finset.sum_le_sum fun t _ => hlayer t
    _ = D * n := by simp

/-- **QAOA 1-D compiled depth triggers unconditional exponential gradient suppression (`c018`)**:
Whenever a single QAOA problem unitary has compiled depth `kP ≥ γ n` (e.g. from extensive vertex
degree `lnn1d_depth_ge_vertex_degree`, dense MaxCut `lnn1d_depth_ge_edge_count_div_half`, or dense
`k`-SAT `kBodySchedule_depth_ge_clauses` for `k ≥ 2`), even for a constant number of rounds `p ≥ 1`,
both `|∂_{β_r} C̃|` and `|∂_{γ_r} C̃|` vanish exponentially in `n` (`O(2^(-α n))`). -/
theorem qaoa_compiled_linear_depth_exponential_suppression {n p kP kM : ℕ} (hp : 1 ≤ p)
    (P_layers : Fin kP → AnsatzLayer n) (M_layers : Fin kM → AnsatzLayer n)
    (noise : Fin (p * (kP + kM) + 1) → LocalPauliNoiseSpec n)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin ηP ηM γ C₀ β_exp : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax) (hω0 : 0 ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(noise (Fin.last _)).qX j| ≤ q)
    (hYL : ∀ j, |(noise (Fin.last _)).qY j| ≤ q)
    (hZL : ∀ j, |(noise (Fin.last _)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (p * (kP + kM) + 1), ∀ j a, pMin ≤ (noise l).p j a)
    (hmin_pos : 0 < pMin) (hdep : 4 * pMin < 1)
    (hηP : ∀ (j : Fin kP) (m : Fin (P_layers j).length), ((P_layers j).get m).etaL1 ≤ ηP)
    (hηM : ∀ (j : Fin kM) (m : Fin (M_layers j).length), ((M_layers j).get m).etaL1 ≤ ηM)
    (hηP0 : 0 ≤ ηP) (hηM0 : 0 ≤ ηM)
    (hkP_lin : γ * (n : ℝ) ≤ (kP : ℝ)) (_hγ0 : 0 ≤ γ)
    (hprefM : ((∑ j : Fin kM, (M_layers j).length : ℕ) : ℝ) * ηM *
        Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) ≤
        C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ)))
    (hprefP : ((∑ j : Fin kP, (P_layers j).length : ℕ) : ℝ) * ηP *
        Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) ≤
        C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ)))
    (hβ : β_exp < (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin)))
    (γ_ang β_ang : Fin p → ℝ) (ρ₀ : MState (Reg n)) (r₀ : Fin p) :
    let α := (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin)) - β_exp
    let C := qaoaCircuit p kP kM P_layers M_layers noise
    let HP := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    0 < α ∧
    |deriv (fun t : ℝ => C.noisyCost HP
        (qaoaSchedule P_layers M_layers noise γ_ang (Function.update β_ang r₀ t)) ρ₀) (β_ang r₀)| ≤
      (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) ∧
    |deriv (fun t : ℝ => C.noisyCost HP
        (qaoaSchedule P_layers M_layers noise (Function.update γ_ang r₀ t) β_ang) ρ₀) (γ_ang r₀)| ≤
      (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
  intro α C HP
  set qHat : ℝ := 1 - 4 * pMin
  have hqHat0 : 0 < qHat := by dsimp [qHat]; linarith
  have hqHat1 : qHat < 1 := by dsimp [qHat]; linarith
  have hα : 0 < α := by dsimp [α, qHat]; linarith
  have hL_ge : γ * (n : ℝ) ≤ ((p * (kP + kM) : ℕ) : ℝ) := by
    have hkP_le : kP ≤ p * (kP + kM) := by
      calc kP ≤ kP + kM := Nat.le_add_right kP kM
        _ = 1 * (kP + kM) := (one_mul _).symm
        _ ≤ p * (kP + kM) := Nat.mul_le_mul_right _ hp
    exact hkP_lin.trans (Nat.cast_le.mpr hkP_le)
  have hqHatL : qHat ^ (((p * (kP + kM) : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)) := by
    have h1 : qHat ^ (((p * (kP + kM) : ℕ) : ℝ) / 2) ≤ qHat ^ ((1 / 2) * γ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hqHat0 hqHat1.le (by linarith)
    refine h1.trans (le_of_eq ?_)
    have hbase : qHat = (2 : ℝ) ^ Real.logb 2 qHat :=
      (Real.rpow_logb (by norm_num) (by norm_num) hqHat0).symm
    conv_lhs => rw [hbase]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hcor2 := corollary2_qaoa_circuit_unconditional P_layers M_layers noise c₀ S hS ω hω hω0
    hq0 hq1 hXL hYL hZL hmin hmin_pos.le hdep.le hηP hηM γ_ang β_ang ρ₀ r₀
  have hcomb :
      (C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ))) *
        (q * (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ))) =
      (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
    have h2 : (2 : ℝ) ^ (β_exp * (n : ℝ)) *
        (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)) =
        (2 : ℝ) ^ (-α * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [α, qHat]; ring
    calc _ = (C₀ * q) * ((2 : ℝ) ^ (β_exp * (n : ℝ)) *
            (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ))) := by ring
      _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by rw [h2]
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  refine ⟨hα, ?_, ?_⟩
  · have hP0 : 0 ≤ ((∑ j : Fin kM, (M_layers j).length : ℕ) : ℝ) * ηM *
        Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) := by positivity
    calc _ ≤ (((∑ j : Fin kM, (M_layers j).length : ℕ) : ℝ) * ηM *
            Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ)) *
            (q * qHat ^ (((p * (kP + kM) : ℕ) : ℝ) / 2)) := by
              have h1 := hcor2.1; exact h1.trans (le_of_eq (by dsimp [qHat]; ring))
      _ ≤ (C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ))) *
            (q * (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ))) :=
          mul_le_mul hprefM (mul_le_mul_of_nonneg_left hqHatL hq0)
            (mul_nonneg hq0 (Real.rpow_nonneg hqHat0.le _)) (le_trans hP0 hprefM)
      _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := hcomb
  · have hP0 : 0 ≤ ((∑ j : Fin kP, (P_layers j).length : ℕ) : ℝ) * ηP *
        Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) := by positivity
    calc _ ≤ (((∑ j : Fin kP, (P_layers j).length : ℕ) : ℝ) * ηP *
            Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ)) *
            (q * qHat ^ (((p * (kP + kM) : ℕ) : ℝ) / 2)) := by
              have h2 := hcor2.2; exact h2.trans (le_of_eq (by dsimp [qHat]; ring))
      _ ≤ (C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ))) *
            (q * (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ))) :=
          mul_le_mul hprefP (mul_le_mul_of_nonneg_left hqHatL hq0)
            (mul_nonneg hq0 (Real.rpow_nonneg hqHat0.le _)) (le_trans hP0 hprefP)
      _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := hcomb

/-! ### 6.4 UCC ansatz, Corollary 3, Fig. 6(c) 4-qubit unitary equivalence, and 1-D depth families (`c019`) -/

/-- A single-Pauli Trotterized UCC slot specification: amplitude index `amp : Fin E`, Pauli string
`word`, sign `coeff ∈ {-1, 0, 1}` (from Jordan–Wigner / Bravyi–Kitaev mapping `μ^k_{lm}`), and
fixed native compilation unitary `fixedU`. -/
structure UCCSlotSpec (n E : ℕ) where
  amp : Fin E
  word : Fin n → Fin 4
  coeff : ℝ
  abs_coeff_le_one : |coeff| ≤ 1
  fixedU : Matrix.unitaryGroup (Reg n) ℂ

/-- Convert a `UCCSlotSpec` to a `RotationSlot n` with single Pauli generator `P_word` (`ηL1 = 1`). -/
def UCCSlotSpec.toRotationSlot {n E : ℕ} (s : UCCSlotSpec n E) : RotationSlot n where
  support := {s.word}
  eta := fun _ => 1
  fixedUnitary := s.fixedU

/-- Concrete first-order Trotterized UCC `NoisyCircuit n L` (Eqs. 6, 21, 121–124). -/
def uccCircuit {n L E : ℕ} (spec : Fin L → List (UCCSlotSpec n E))
    (noise : Fin (L + 1) → LocalPauliNoiseSpec n) : NoisyCircuit n L where
  layers l := (spec l).map UCCSlotSpec.toRotationSlot
  noise := noise

/-- Parameter schedule evaluating a UCC circuit at coupled-cluster amplitude vector `θ : Fin E → ℝ`. -/
def uccSchedule {n L E : ℕ} (spec : Fin L → List (UCCSlotSpec n E))
    (noise : Fin (L + 1) → LocalPauliNoiseSpec n) (θ : Fin E → ℝ) :
    (l : Fin L) → Fin ((uccCircuit spec noise).layers l).length → ℝ :=
  fun l m =>
    let s := (spec l).get (m.cast (by simp [uccCircuit]))
    s.coeff * θ s.amp

/-- Tied-parameter count `N̂_e = ∑_{slots assigned to e} |μ_slot|` for amplitude `e : Fin E`. -/
noncomputable def uccTiedCount {n L E : ℕ} (spec : Fin L → List (UCCSlotSpec n E)) (e : Fin E) : ℝ :=
  ∑ l : Fin L, ∑ m : Fin (spec l).length,
    if ((spec l).get m).amp = e then |((spec l).get m).coeff| else 0

/-- **Unconditional Corollary 3 on concrete Trotterized UCC circuit (`c019`, Eqs. 21, 121–124)**:
For ANY molecular Hamiltonian `H = c₀ I + pauliObservable S ω`, EVERY coupled-cluster amplitude
`e : Fin E`, and EVERY amplitude vector `θ`, the exact calculus derivative satisfies:
`|∂_{θ_e} C̃(θ)| ≤ √(8 ln 2) · N̂_e · N_H · ‖ω‖_∞ · √n · q · (1 - 4 pMin)^(L / 2)`. -/
theorem corollary3_ucc_circuit_unconditional {n L E : ℕ}
    (spec : Fin L → List (UCCSlotSpec n E))
    (noise : Fin (L + 1) → LocalPauliNoiseSpec n)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (noise l).p j a)
    (hmin0 : 0 ≤ pMin) (hdep : 4 * pMin ≤ 1)
    (θ : Fin E → ℝ) (ρ₀ : MState (Reg n)) (e : Fin E) :
    let C := uccCircuit spec noise
    let H := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    |deriv (fun t : ℝ => C.noisyCost H (uccSchedule spec noise (Function.update θ e t)) ρ₀) (θ e)| ≤
      Real.sqrt (8 * Real.log 2) * uccTiedCount spec e * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
        q * (1 - 4 * pMin) ^ ((L : ℝ) / 2) := by
  intro C H
  let slope : (l : Fin L) → Fin (C.layers l).length → ℝ := fun l m =>
    let s := (spec l).get (m.cast (by simp [C, uccCircuit]))
    if s.amp = e then s.coeff else 0
  let offset : (l : Fin L) → Fin (C.layers l).length → ℝ := fun l m =>
    let s := (spec l).get (m.cast (by simp [C, uccCircuit]))
    if s.amp = e then 0 else s.coeff * θ s.amp
  have hsched :
      (fun t : ℝ => C.noisyCost H (uccSchedule spec noise (Function.update θ e t)) ρ₀) =
      fun t : ℝ => C.noisyCost H (fun l m => slope l m * t + offset l m) ρ₀ := by
    funext t; congr 1; funext l m
    dsimp only [uccSchedule, slope, offset]
    set s := (spec l).get (m.cast (by simp [uccCircuit]))
    by_cases he : s.amp = e
    · simp [he]
    · simp [he]
  rw [hsched]
  have hrem := remark1_noisyCircuit_affine_tied_deriv_bound C c₀ S hS ω hω hq0 hq1 hXL hYL hZL
    hmin hmin0 hdep ρ₀ slope offset (θ e)
  have hsum_eq :
      (∑ l : Fin L, ∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) =
        uccTiedCount spec e := by
    unfold uccTiedCount
    refine Finset.sum_congr rfl fun l _ => ?_
    let eCast : Fin (C.layers l).length ≃ Fin (spec l).length :=
      finCongr (by simp [C, uccCircuit])
    refine Fintype.sum_equiv eCast _ _ fun m => ?_
    have heta : ((C.layers l).get m).etaL1 = 1 := by
      have hget : (C.layers l).get m = ((spec l).get (eCast m)).toRotationSlot := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [C, uccCircuit, eCast]; rfl
      rw [hget]; simp [RotationSlot.etaL1, UCCSlotSpec.toRotationSlot]
    rw [heta, mul_one]
    dsimp only [slope, eCast]
    change |if ((spec l).get (m.cast (by simp [C, uccCircuit]))).amp = e then
        ((spec l).get (m.cast (by simp [C, uccCircuit]))).coeff else 0| =
      if ((spec l).get (m.cast (by simp [C, uccCircuit]))).amp = e then
        |((spec l).get (m.cast (by simp [C, uccCircuit]))).coeff| else 0
    split_ifs <;> simp
  rw [hsum_eq] at hrem
  exact hrem.trans (le_of_eq (by ring))

/-- **Fig. 6(c) concrete 4-qubit UCC gate-level circuit unitary equivalence (`c019`)**:
The representative 4-qubit UCC circuit composed of:
1. single-qubit basis-change layer `R_X(-π/2)` on qubit `0` and Hadamard `H` on qubit `3`,
2. CNOT ladder `CNOT_{0,1} · CNOT_{1,2} · CNOT_{2,3}`,
3. central `R_Z(2θ) = exp(-i θ Z_3)` rotation on qubit `3`,
4. inverse CNOT ladder `CNOT_{2,3} · CNOT_{1,2} · CNOT_{0,1}`,
5. inverse basis-change layer `R_X(+π/2)` on qubit `0` and `H` on qubit `3`,
equals the exact 4-qubit Pauli exponential `exp(-i θ Y₀ Z₁ Z₂ X₃)` on `Reg 4`! -/
theorem fig6c_ucc_fourQubit_circuit_unitary_eq (θ : ℝ) :
    let h01 : (0 : Fin 4) ≠ 1 := by decide
    let h12 : (1 : Fin 4) ≠ 2 := by decide
    let h23 : (2 : Fin 4) ≠ 3 := by decide
    let U_basis : Matrix.unitaryGroup (Reg 4) ℂ :=
      expRotUnitary (word_adjoint (singlePauliWord (0 : Fin 4) 1)) (-Real.pi / 4) *
      expRotUnitary (isHermitian_pauliObservable {singlePauliWord (3 : Fin 4) 1, singlePauliWord (3 : Fin 4) 3}
        (fun _ => 1 / Real.sqrt 2)) (Real.pi / 2)
    let U_ladder : Matrix.unitaryGroup (Reg 4) ℂ :=
      cnotUnitary (0 : Fin 4) 1 h01 * cnotUnitary (1 : Fin 4) 2 h12 * cnotUnitary (2 : Fin 4) 3 h23
    (U_basis * U_ladder).val *
      expRot (pauliWord (singlePauliWord (3 : Fin 4) 3)) θ *
      (U_basis * U_ladder).valᴴ =
    expRot (pauliWord ![2, 3, 3, 1]) θ := by
  intro h01 h12 h23 U_basis U_ladder
  have hP2 (w : Fin 4 → Fin 4) : pauliWord w * pauliWord w = 1 := by
    have hu := word_unitary w
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
    exact hu
  rw [unitary_conj_expRot_of_sq_one (U_basis * U_ladder) (hP2 _)]
  congr 1
  -- Step 1: CNOT ladder maps Z₃ ↦ Z₀ Z₁ Z₂ Z₃
  have hladder :
      U_ladder.val * pauliWord (singlePauliWord (3 : Fin 4) 3) * U_ladder.valᴴ =
        pauliWord ![3, 3, 3, 3] := by
    have hch (a b : Fin 4) (h : a ≠ b) : (cnotUnitary a b h).valᴴ = cnotMat a b :=
      (cnotMat_isHermitian h).eq
    change (cnotMat 0 1 * cnotMat 1 2 * cnotMat 2 3) *
        pauliWord (singlePauliWord 3 3) *
        (cnotUnitary 0 1 h01 * cnotUnitary 1 2 h12 * cnotUnitary 2 3 h23).valᴴ = _
    have hUh : (cnotUnitary 0 1 h01 * cnotUnitary 1 2 h12 * cnotUnitary 2 3 h23).valᴴ =
        cnotMat 2 3 * cnotMat 1 2 * cnotMat 0 1 := by
      simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, hch, Matrix.mul_assoc]
    rw [hUh]
    have hs1 : cnotMat 2 3 * pauliWord (singlePauliWord (3 : Fin 4) 3) * cnotMat 2 3 =
        pauliWord ![0, 0, 3, 3] := by
      have h := cnotMat_conj_zString h23 (w := singlePauliWord 3 3)
        (fun j => by fin_cases j <;> simp [singlePauliWord])
        (by simp [singlePauliWord]) (by simp [singlePauliWord])
      rw [h]; congr 1; ext j; fin_cases j <;> simp [singlePauliWord]
    have hs2 : cnotMat 1 2 * pauliWord ![0, 0, 3, 3] * cnotMat 1 2 =
        pauliWord ![0, 3, 3, 3] := by
      have h := cnotMat_conj_zString h12 (w := ![0, 0, 3, 3])
        (fun j => by fin_cases j <;> decide) (by decide) (by decide)
      rw [h]; congr 1; ext j; fin_cases j <;> simp
    have hs3 : cnotMat 0 1 * pauliWord ![0, 3, 3, 3] * cnotMat 0 1 =
        pauliWord ![3, 3, 3, 3] := by
      have h := cnotMat_conj_zString h01 (w := ![0, 3, 3, 3])
        (fun j => by fin_cases j <;> decide) (by decide) (by decide)
      rw [h]; congr 1; ext j; fin_cases j <;> simp
    calc (cnotMat 0 1 * cnotMat 1 2 * cnotMat 2 3) * pauliWord (singlePauliWord 3 3) *
            (cnotMat 2 3 * cnotMat 1 2 * cnotMat 0 1)
        = cnotMat 0 1 * (cnotMat 1 2 *
            (cnotMat 2 3 * pauliWord (singlePauliWord 3 3) * cnotMat 2 3) * cnotMat 1 2) *
            cnotMat 0 1 := by simp only [Matrix.mul_assoc]
      _ = pauliWord ![3, 3, 3, 3] := by rw [hs1, hs2, hs3]
  -- Step 2: Basis change U_basis maps Z₀ Z₁ Z₂ Z₃ ↦ Y₀ Z₁ Z₂ X₃
  have hstep1 :
      (U_basis * U_ladder).val * pauliWord (singlePauliWord (3 : Fin 4) 3) *
        (U_basis * U_ladder).valᴴ =
      U_basis.val * pauliWord ![3, 3, 3, 3] * U_basis.valᴴ := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_ladder.val, ← Matrix.mul_assoc (U_ladder.val * _), hladder]
  rw [hstep1]
  -- Evaluate Hadamard H₃ = -i exp(-i (π/2) (X₃ + Z₃)/√2) and Rx₀(-π/2) = exp(+i (π/4) X₀)
  set H3 : Matrix (Reg 4) (Reg 4) ℂ :=
    pauliObservable {singlePauliWord (3 : Fin 4) 1, singlePauliWord (3 : Fin 4) 3}
      (fun _ => 1 / Real.sqrt 2)
  have hH3_eq : H3 = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (pauliWord (singlePauliWord (3 : Fin 4) 1) + pauliWord (singlePauliWord (3 : Fin 4) 3)) := by
    have hne : singlePauliWord (3 : Fin 4) 1 ≠ singlePauliWord (3 : Fin 4) 3 := fun h => by
      have := congrFun h 3; simp [singlePauliWord] at this
    simp only [H3, pauliObservable, Finset.sum_pair hne, smul_add]
  have hXZ3 : pauliWord (singlePauliWord (3 : Fin 4) 1) * pauliWord (singlePauliWord (3 : Fin 4) 3) +
      pauliWord (singlePauliWord (3 : Fin 4) 3) * pauliWord (singlePauliWord (3 : Fin 4) 1) = 0 := by
    have hmul_site (a b : Fin 4) :
        pauliWord (singlePauliWord (3 : Fin 4) a) * pauliWord (singlePauliWord (3 : Fin 4) b) =
          fun x y => (∏ j : Fin 3, if x ⟨j.1, by omega⟩ = y ⟨j.1, by omega⟩ then (1 : ℂ) else 0) *
            (pauliBool a * pauliBool b) (x 3) (y 3) := by
      ext x y
      simp only [Matrix.mul_apply, pauliWord]
      simp_rw [← Finset.prod_mul_distrib]
      have hps := (Fintype.prod_sum (fun (j : Fin 4) (c : Bool) =>
        pauliBool (singlePauliWord (3 : Fin 4) a j) (x j) c *
          pauliBool (singlePauliWord (3 : Fin 4) b j) c (y j))).symm
      rw [hps, Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hj3 : j.castSucc ≠ (3 : Fin 4) := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp only [singlePauliWord, Function.update_of_ne hj3, Pi.zero_apply]
        have hxj : x j.castSucc = x ⟨j.1, by omega⟩ := rfl
        have hyj : y j.castSucc = y ⟨j.1, by omega⟩ := rfl
        rw [hxj, hyj]
        cases x ⟨j.1, by omega⟩ <;> cases y ⟨j.1, by omega⟩ <;> simp [pauliBool]
      · simp [Fin.last, singlePauliWord]
    rw [hmul_site 1 3, hmul_site 3 1]
    ext x y
    change (∏ j : Fin 3, if x ⟨j.1, by omega⟩ = y ⟨j.1, by omega⟩ then (1 : ℂ) else 0) *
        (pauliBool 1 * pauliBool 3) (x 3) (y 3) +
      (∏ j : Fin 3, if x ⟨j.1, by omega⟩ = y ⟨j.1, by omega⟩ then (1 : ℂ) else 0) *
        (pauliBool 3 * pauliBool 1) (x 3) (y 3) = 0
    have hac : (pauliBool 1 * pauliBool 3 + pauliBool 3 * pauliBool 1) (x 3) (y 3) = 0 := by
      cases x 3 <;> cases y 3 <;> simp [Matrix.mul_apply, pauliBool, PauliX, PauliZ, permMatrix]
    have hadd : (pauliBool 1 * pauliBool 3) (x 3) (y 3) + (pauliBool 3 * pauliBool 1) (x 3) (y 3) = 0 := hac
    rw [← mul_add, hadd, mul_zero]
  have hH3_sq : H3 * H3 = 1 := by
    rw [hH3_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    have hsq2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hsq2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP2, hP2]
    have hre : (1 : Matrix (Reg 4) (Reg 4) ℂ) +
        pauliWord (singlePauliWord 3 1) * pauliWord (singlePauliWord 3 3) +
        (pauliWord (singlePauliWord 3 3) * pauliWord (singlePauliWord 3 1) + 1) =
        (2 : ℂ) • (1 : Matrix (Reg 4) (Reg 4) ℂ) := by
      calc _ = ((1 : Matrix (Reg 4) (Reg 4) ℂ) + 1) +
            (pauliWord (singlePauliWord 3 1) * pauliWord (singlePauliWord 3 3) +
             pauliWord (singlePauliWord 3 3) * pauliWord (singlePauliWord 3 1)) := by abel
        _ = (1 : Matrix (Reg 4) (Reg 4) ℂ) + 1 := by rw [hXZ3, add_zero]
        _ = (2 : ℂ) • 1 := by rw [two_smul]
    rw [hre, smul_smul]; norm_num
  -- Evaluate both unitaries via expRot_of_sq_one
  have hU3 : expRot H3 (Real.pi / 2) = (-Complex.I) • H3 := by
    rw [expRot_of_sq_one hH3_sq (Real.pi / 2), Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hU0 : expRot (pauliWord (singlePauliWord (0 : Fin 4) 1)) (-Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Reg 4) (Reg 4) ℂ) +
        (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • pauliWord (singlePauliWord (0 : Fin 4) 1) := by
    rw [expRot_of_sq_one (hP2 _) (-Real.pi / 4)]
    have hc : Real.cos (-Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_four]
    have hs : Real.sin (-Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_four]
    rw [hc, hs]; push_cast; rw [mul_neg, neg_smul, sub_neg_eq_add]
  -- Helper: tensor-site multiplication of two Pauli words
  have hpw_mul (u w : Fin 4 → Fin 4) (x y : Reg 4) :
      (pauliWord u * pauliWord w) x y =
        ∏ j : Fin 4, (pauliBool (u j) * pauliBool (w j)) (x j) (y j) := by
    simp only [Matrix.mul_apply, pauliWord]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun j b => pauliBool (u j) (x j) b * pauliBool (w j) b (y j))).symm
  -- Step 2a: H₃ (Z₀ Z₁ Z₂ Z₃) H₃ = Z₀ Z₁ Z₂ X₃
  have hconj3 : expRot H3 (Real.pi / 2) * pauliWord ![3, 3, 3, 3] * (expRot H3 (Real.pi / 2))ᴴ =
      pauliWord ![3, 3, 3, 1] := by
    rw [hU3, Matrix.conjTranspose_smul,
      (isHermitian_pauliObservable _ _).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    have hI2 : Complex.I * (-Complex.I) = 1 := by simp
    rw [hI2, one_smul]
    change H3 * pauliWord ![3, 3, 3, 3] * H3 = _
    rw [hH3_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.ofReal_mul]
    have hsq2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hsq2]
    ext x y
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have h3 (a b : Fin 4) :
        (pauliWord (singlePauliWord (3 : Fin 4) a) * pauliWord ![3, 3, 3, 3] *
          pauliWord (singlePauliWord (3 : Fin 4) b)) x y =
        (∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
          (pauliBool a * pauliBool 3 * pauliBool b) (x 3) (y 3) := by
      have hL :
          (pauliWord (singlePauliWord (3 : Fin 4) a) * pauliWord ![3, 3, 3, 3] *
            pauliWord (singlePauliWord (3 : Fin 4) b)) x y =
          ∏ j : Fin 4,
            (pauliBool (singlePauliWord (3 : Fin 4) a j) * pauliBool (![3, 3, 3, 3] j) *
              pauliBool (singlePauliWord (3 : Fin 4) b j)) (x j) (y j) := by
        rw [Matrix.mul_apply]
        simp_rw [hpw_mul]
        unfold pauliWord
        simp_rw [← Finset.prod_mul_distrib]
        rw [(Fintype.prod_sum (fun j c =>
          (pauliBool (singlePauliWord (3 : Fin 4) a j) * pauliBool (![3, 3, 3, 3] j)) (x j) c *
            pauliBool (singlePauliWord (3 : Fin 4) b j) c (y j))).symm]
        rfl
      rw [hL, Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hj : j.castSucc ≠ (3 : Fin 4) := fun h => by have := congrArg Fin.val h; simp at this; omega
        have h0 : pauliBool (0 : Fin 4) = 1 := by ext u v; cases u <;> cases v <;> simp [pauliBool]
        have hz : (![3, 3, 3, 3] : Fin 4 → Fin 4) j.castSucc = 3 := by fin_cases j <;> decide
        simp only [singlePauliWord, Function.update_of_ne hj, Pi.zero_apply, h0, hz,
          Matrix.one_mul, Matrix.mul_one]
        rfl
      · simp [Fin.last, singlePauliWord]
    rw [h3 1 1, h3 1 3, h3 3 1, h3 3 3]
    have hrhs : pauliWord ![3, 3, 3, 1] x y =
        (∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
          pauliBool 1 (x 3) (y 3) := by
      unfold pauliWord; rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => by fin_cases j <;> rfl) rfl
    rw [hrhs]
    have h2x2 :
        ((1 / 2 : ℝ) : ℂ) *
          ((pauliBool 1 * pauliBool 3 * pauliBool 1) (x 3) (y 3) +
           (pauliBool 1 * pauliBool 3 * pauliBool 3) (x 3) (y 3) +
           (pauliBool 3 * pauliBool 3 * pauliBool 1) (x 3) (y 3) +
           (pauliBool 3 * pauliBool 3 * pauliBool 3) (x 3) (y 3)) =
        pauliBool 1 (x 3) (y 3) := by
      cases x 3 <;> cases y 3 <;>
        simp [Matrix.mul_apply, pauliBool, PauliX, PauliZ, permMatrix] <;> ring
    calc ((1 / 2 : ℝ) : ℂ) *
          ((∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
            (pauliBool 1 * pauliBool 3 * pauliBool 1) (x 3) (y 3) +
           (∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
            (pauliBool 3 * pauliBool 3 * pauliBool 1) (x 3) (y 3) +
          ((∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
            (pauliBool 1 * pauliBool 3 * pauliBool 3) (x 3) (y 3) +
           (∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
            (pauliBool 3 * pauliBool 3 * pauliBool 3) (x 3) (y 3)))
        = (∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
          (((1 / 2 : ℝ) : ℂ) *
            ((pauliBool 1 * pauliBool 3 * pauliBool 1) (x 3) (y 3) +
             (pauliBool 1 * pauliBool 3 * pauliBool 3) (x 3) (y 3) +
             (pauliBool 3 * pauliBool 3 * pauliBool 1) (x 3) (y 3) +
             (pauliBool 3 * pauliBool 3 * pauliBool 3) (x 3) (y 3))) := by ring
      _ = (∏ j : Fin 3, pauliBool 3 (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
            pauliBool 1 (x 3) (y 3) := by rw [h2x2]
  -- Step 2b: Rx₀(-π/2) (Z₀ Z₁ Z₂ X₃) Rx₀(+π/2) = Y₀ Z₁ Z₂ X₃
  have hconj0 :
      expRot (pauliWord (singlePauliWord (0 : Fin 4) 1)) (-Real.pi / 4) *
        pauliWord ![3, 3, 3, 1] *
        (expRot (pauliWord (singlePauliWord (0 : Fin 4) 1)) (-Real.pi / 4))ᴴ =
      pauliWord ![2, 3, 3, 1] := by
    rw [hU0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, word_adjoint]
    simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
    ext x y
    have h0 (a b : Fin 4) :
        (pauliWord (singlePauliWord (0 : Fin 4) a) * pauliWord ![3, 3, 3, 1] *
          pauliWord (singlePauliWord (0 : Fin 4) b)) x y =
        (pauliBool a * pauliBool 3 * pauliBool b) (x 0) (y 0) *
          (∏ j : Fin 3, pauliBool (![3, 3, 1] j) (x j.succ) (y j.succ)) := by
      have hL :
          (pauliWord (singlePauliWord (0 : Fin 4) a) * pauliWord ![3, 3, 3, 1] *
            pauliWord (singlePauliWord (0 : Fin 4) b)) x y =
          ∏ j : Fin 4,
            (pauliBool (singlePauliWord (0 : Fin 4) a j) * pauliBool (![3, 3, 3, 1] j) *
              pauliBool (singlePauliWord (0 : Fin 4) b j)) (x j) (y j) := by
        rw [Matrix.mul_apply]
        simp_rw [hpw_mul]
        unfold pauliWord
        simp_rw [← Finset.prod_mul_distrib]
        rw [(Fintype.prod_sum (fun j c =>
          (pauliBool (singlePauliWord (0 : Fin 4) a j) * pauliBool (![3, 3, 3, 1] j)) (x j) c *
            pauliBool (singlePauliWord (0 : Fin 4) b j) c (y j))).symm]
        rfl
      rw [hL, Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp [singlePauliWord]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hj : j.succ ≠ 0 := Fin.succ_ne_zero j
        have h0mat : pauliBool (0 : Fin 4) = 1 := by ext u v; cases u <;> cases v <;> simp [pauliBool]
        have hidx : (![3, 3, 3, 1] : Fin 4 → Fin 4) j.succ = ![3, 3, 1] j := by fin_cases j <;> decide
        simp only [singlePauliWord, Function.update_of_ne hj, Pi.zero_apply, h0mat, hidx,
          Matrix.one_mul, Matrix.mul_one]
    have h1_eq : (1 : Matrix (Reg 4) (Reg 4) ℂ) = pauliWord (singlePauliWord (0 : Fin 4) 0) := by
      rw [← pauliWord_zero]; congr 1; ext j; fin_cases j <;> simp [singlePauliWord]
    rw [h1_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h0 0 0, h0 0 1, h0 1 0, h0 1 1]
    have hrhs : pauliWord ![2, 3, 3, 1] x y =
        pauliBool 2 (x 0) (y 0) * (∏ j : Fin 3, pauliBool (![3, 3, 1] j) (x j.succ) (y j.succ)) := by
      unfold pauliWord; rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => by fin_cases j <;> rfl)
    rw [hrhs]
    have hs2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul]
      have h : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h]; norm_num
    have h2x2 :
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((pauliBool 0 * pauliBool 3 * pauliBool 0) (x 0) (y 0) +
           (-Complex.I) * (pauliBool 0 * pauliBool 3 * pauliBool 1) (x 0) (y 0) +
           Complex.I * (pauliBool 1 * pauliBool 3 * pauliBool 0) (x 0) (y 0) +
           (pauliBool 1 * pauliBool 3 * pauliBool 1) (x 0) (y 0)) =
        pauliBool 2 (x 0) (y 0) := by
      rw [hs2]
      cases x 0 <;> cases y 0 <;>
        simp [Matrix.mul_apply, pauliBool, pauliYBool, PauliX, PauliZ, permMatrix] <;>
        ring_nf
    have hI_neg : Complex.I * (-Complex.I) = 1 := by simp
    calc _ = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((pauliBool 0 * pauliBool 3 * pauliBool 0) (x 0) (y 0) +
             (-Complex.I) * (pauliBool 0 * pauliBool 3 * pauliBool 1) (x 0) (y 0) +
             Complex.I * (pauliBool 1 * pauliBool 3 * pauliBool 0) (x 0) (y 0) +
             (Complex.I * (-Complex.I)) * (pauliBool 1 * pauliBool 3 * pauliBool 1) (x 0) (y 0))) *
            (∏ j : Fin 3, pauliBool (![3, 3, 1] j) (x j.succ) (y j.succ)) := by ring
      _ = pauliBool 2 (x 0) (y 0) *
            (∏ j : Fin 3, pauliBool (![3, 3, 1] j) (x j.succ) (y j.succ)) := by
          rw [hI_neg, one_mul, h2x2]
  change (expRot (pauliWord (singlePauliWord (0 : Fin 4) 1)) (-Real.pi / 4) * expRot H3 (Real.pi / 2)) *
      pauliWord ![3, 3, 3, 3] *
      (expRot (pauliWord (singlePauliWord (0 : Fin 4) 1)) (-Real.pi / 4) * expRot H3 (Real.pi / 2))ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc (expRot (pauliWord (singlePauliWord 0 1)) (-Real.pi / 4) * expRot H3 (Real.pi / 2)) *
          pauliWord ![3, 3, 3, 3] *
          ((expRot H3 (Real.pi / 2))ᴴ * (expRot (pauliWord (singlePauliWord 0 1)) (-Real.pi / 4))ᴴ)
      = expRot (pauliWord (singlePauliWord 0 1)) (-Real.pi / 4) *
          (expRot H3 (Real.pi / 2) * pauliWord ![3, 3, 3, 3] * (expRot H3 (Real.pi / 2))ᴴ) *
          (expRot (pauliWord (singlePauliWord 0 1)) (-Real.pi / 4))ᴴ := by simp only [Matrix.mul_assoc]
    _ = pauliWord ![2, 3, 3, 1] := by rw [hconj3, hconj0]

/-- **UCC 1-D compiled depth families trigger unconditional exponential gradient suppression (`c019`)**:
For all three 1-D SWAP-network UCC depth families stated in Corollary 3 (`n ≥ 1`, `M_e ≥ 1`):
- Standard UCCSD: `L ≥ c₀ n² M_e`,
- Generalized UCC: `L ≥ c₀ n³`,
- Sparse UCC: `L ≥ c₀ n`,
each satisfies `L ≥ c₀ n` and yields `|∂_{θ_e} C̃(θ)| ≤ (C₀ q) · 2^(-α n)` with `α > 0`. -/
theorem ucc_compiled_depth_families_exponential_suppression {n L E : ℕ} (hn : 1 ≤ n)
    (spec : Fin L → List (UCCSlotSpec n E))
    (noise : Fin (L + 1) → LocalPauliNoiseSpec n)
    (c₀_obs : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin c_depth C₀ β_exp : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax) (hω0 : 0 ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (noise l).p j a)
    (hmin_pos : 0 < pMin) (hdep : 4 * pMin < 1)
    (hc_pos : 0 < c_depth)
    (hdepth : (∃ Me : ℕ, 1 ≤ Me ∧ c_depth * (n : ℝ) ^ 2 * (Me : ℝ) ≤ (L : ℝ)) ∨
              (c_depth * (n : ℝ) ^ 3 ≤ (L : ℝ)) ∨
              (c_depth * (n : ℝ) ≤ (L : ℝ)))
    (θ : Fin E → ℝ) (ρ₀ : MState (Reg n)) (e : Fin E)
    (hpref : Real.sqrt (8 * Real.log 2) * uccTiedCount spec e * (S.card : ℝ) * ωMax *
        Real.sqrt (n : ℝ) ≤ C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ)))
    (hβ : β_exp < (1 / 2) * c_depth * (-Real.logb 2 (1 - 4 * pMin))) :
    let α := (1 / 2) * c_depth * (-Real.logb 2 (1 - 4 * pMin)) - β_exp
    let C := uccCircuit spec noise
    let H := (c₀_obs : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    0 < α ∧
    |deriv (fun t : ℝ => C.noisyCost H (uccSchedule spec noise (Function.update θ e t)) ρ₀) (θ e)| ≤
      (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
  intro α C H
  set qHat : ℝ := 1 - 4 * pMin
  have hqHat0 : 0 < qHat := by dsimp [qHat]; linarith
  have hqHat1 : qHat < 1 := by dsimp [qHat]; linarith
  have hα : 0 < α := by dsimp [α, qHat]; linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_lin : c_depth * (n : ℝ) ≤ (L : ℝ) := by
    rcases hdepth with ⟨Me, hMe, h1⟩ | h2 | h3
    · have hMe1 : (1 : ℝ) ≤ (Me : ℝ) := by exact_mod_cast hMe
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 * (Me : ℝ) := by nlinarith
      nlinarith
    · have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hcb : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      nlinarith
    · exact h3
  have hqHatL : qHat ^ ((L : ℝ) / 2) ≤
      (2 : ℝ) ^ (-((1 / 2) * c_depth * (-Real.logb 2 qHat)) * (n : ℝ)) := by
    have h1 : qHat ^ ((L : ℝ) / 2) ≤ qHat ^ ((1 / 2) * c_depth * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hqHat0 hqHat1.le (by linarith)
    refine h1.trans (le_of_eq ?_)
    have hbase : qHat = (2 : ℝ) ^ Real.logb 2 qHat :=
      (Real.rpow_logb (by norm_num) (by norm_num) hqHat0).symm
    conv_lhs => rw [hbase]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hcor3 := corollary3_ucc_circuit_unconditional spec noise c₀_obs S hS ω hω hq0 hq1
    hXL hYL hZL hmin hmin_pos.le hdep.le θ ρ₀ e
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hN0 : 0 ≤ uccTiedCount spec e :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hP0 : 0 ≤ Real.sqrt (8 * Real.log 2) * uccTiedCount spec e * (S.card : ℝ) * ωMax *
      Real.sqrt (n : ℝ) := by positivity
  refine ⟨hα, ?_⟩
  calc _ ≤ (Real.sqrt (8 * Real.log 2) * uccTiedCount spec e * (S.card : ℝ) * ωMax *
          Real.sqrt (n : ℝ)) * (q * qHat ^ ((L : ℝ) / 2)) :=
            hcor3.trans (le_of_eq (by dsimp [qHat]; ring))
    _ ≤ (C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ))) *
          (q * (2 : ℝ) ^ (-((1 / 2) * c_depth * (-Real.logb 2 qHat)) * (n : ℝ))) :=
        mul_le_mul hpref (mul_le_mul_of_nonneg_left hqHatL hq0)
          (mul_nonneg hq0 (Real.rpow_nonneg hqHat0.le _)) (le_trans hP0 hpref)
    _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
        have h2 : (2 : ℝ) ^ (β_exp * (n : ℝ)) *
            (2 : ℝ) ^ (-((1 / 2) * c_depth * (-Real.logb 2 qHat)) * (n : ℝ)) =
            (2 : ℝ) ^ (-α * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [α, qHat]; ring
        calc _ = (C₀ * q) * ((2 : ℝ) ^ (β_exp * (n : ℝ)) *
                (2 : ℝ) ^ (-((1 / 2) * c_depth * (-Real.logb 2 qHat)) * (n : ℝ))) := by ring
          _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by rw [h2]

/-! ### 6.5 Hardware-Efficient Ansatz (Fig. 6b) and HVA (Remark 3) (`c020`) -/

/-- Brickwall 1-D nearest-neighbor CNOT entangling unitary for layer `l` on `n` qubits
(even layers entangle `(2k, 2k+1)`, odd layers entangle `(2k+1, 2k+2)`). -/
noncomputable def brickwallCnotLayer (n l : ℕ) : Matrix.unitaryGroup (Reg n) ℂ :=
  parallelCnotUnitary ((List.finRange n).filterMap fun j =>
    if h : j.1 % 2 = l % 2 ∧ j.1 + 1 < n then
      some ⟨(j, ⟨j.1 + 1, h.2⟩), fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
    else none)

/-- **Fig. 6(b) concrete `n`-qubit `R_Y` / CNOT Hardware-Efficient Ansatz (`c020`)**:
Each layer `l : Fin L` applies `n` single-qubit `R_Y(θ_{lj}) = exp(-i (θ_{lj}/2) Y_j)` slots
followed by the brickwall CNOT entangler `brickwallCnotLayer n l` (absorbed into the final slot's
`fixedUnitary` or the first slot's `fixedUnitary`), fitting directly into the ordered slot
framework `NoisyCircuit n L`. -/
noncomputable def heaRyCnotCircuit (n L : ℕ)
    (noise : Fin (L + 1) → LocalPauliNoiseSpec n) : NoisyCircuit n L where
  layers l :=
    (List.finRange n).map fun j =>
      { support := {singlePauliWord j 2}
        eta := fun _ => 1 / 2
        fixedUnitary := if j.1 = 0 then brickwallCnotLayer n l.1 else 1 }
  noise := noise

/-- **Fig. 6(b) Hardware-Efficient Ansatz unconditional gradient bound & exponential suppression (`c020`)**:
Every slot in `heaRyCnotCircuit n L noise` has generator norm `‖η‖₁ = 1/2`, satisfies the
unconditional Theorem 1 bound, and exhibits exponential gradient suppression `O(2^(-α n))` at
linear depth `L ≥ γ n`. -/
theorem heaRyCnotCircuit_unconditional_exponential_suppression {n L : ℕ}
    (noise : Fin (L + 1) → LocalPauliNoiseSpec n)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin γ C₀ β_exp : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax) (hω0 : 0 ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(noise (Fin.last L)).qX j| ≤ q)
    (hYL : ∀ j, |(noise (Fin.last L)).qY j| ≤ q)
    (hZL : ∀ j, |(noise (Fin.last L)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (L + 1), ∀ j a, pMin ≤ (noise l).p j a)
    (hmin_pos : 0 < pMin) (hdep : 4 * pMin < 1)
    (θ : (l : Fin L) → Fin ((heaRyCnotCircuit n L noise).layers l).length → ℝ)
    (ρ₀ : MState (Reg n)) (l₀ : Fin L) (m₀ : Fin ((heaRyCnotCircuit n L noise).layers l₀).length)
    (hL : γ * (n : ℝ) ≤ (L : ℝ))
    (hpref : Real.sqrt (2 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) ≤
        C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ)))
    (hβ : β_exp < (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin))) :
    let α := (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin)) - β_exp
    let C := heaRyCnotCircuit n L noise
    let O := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    ((C.layers l₀).get m₀).etaL1 = 1 / 2 ∧
    0 < α ∧
    |deriv (fun t : ℝ => C.noisyCost O (C.updateParam θ l₀ m₀ t) ρ₀) (θ l₀ m₀)| ≤
      (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
  intro α C O
  have heta : ((C.layers l₀).get m₀).etaL1 = 1 / 2 := by
    rw [List.get_eq_getElem]
    simp [C, heaRyCnotCircuit, RotationSlot.etaL1]
  have hsqrt8 : Real.sqrt (8 * Real.log 2) = 2 * Real.sqrt (2 * Real.log 2) := by
    calc Real.sqrt (8 * Real.log 2)
        = Real.sqrt (4 * (2 * Real.log 2)) := by ring_nf
      _ = Real.sqrt 4 * Real.sqrt (2 * Real.log 2) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (2 * Real.log 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpref' : Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax *
      ((C.layers l₀).get m₀).etaL1 * Real.sqrt (n : ℝ) ≤ C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ)) := by
    rw [heta, hsqrt8]; linarith
  have hcor := corollary1_noisyCircuit_exponential_suppression_unconditional C c₀ S hS ω hω hω0
    hq0 hq1 hXL hYL hZL hmin hmin_pos hdep θ ρ₀ l₀ m₀ hL hpref' hβ
  exact ⟨heta, hcor.1, hcor.2⟩

/-- **Concrete `p`-round Hamiltonian Variational Ansatz (HVA, Remark 3, `c020`)**:
Alternates `G` non-commuting Hamiltonian groups `H_1, …, H_G` (`G ≥ 2`), each compiled into `kG`
native hardware layers per round, giving total circuit depth `L = p * (G * kG)`. -/
def hvaCircuit {n : ℕ} (p G kG : ℕ)
    (groupLayers : Fin G → Fin kG → AnsatzLayer n)
    (noise : Fin (p * (G * kG) + 1) → LocalPauliNoiseSpec n) :
    NoisyCircuit n (p * (G * kG)) where
  layers l :=
    have hpos : 0 < G * kG := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2)
    have hkG_pos : 0 < kG := Nat.pos_of_mul_pos_left hpos
    let rem := l.1 % (G * kG)
    have hrem : rem < G * kG := Nat.mod_lt l.1 hpos
    groupLayers ⟨rem / kG, (Nat.div_lt_iff_lt_mul hkG_pos).mpr hrem⟩
      ⟨rem % kG, Nat.mod_lt rem hkG_pos⟩
  noise := noise

/-- Parameter schedule for `hvaCircuit` assigning angle `φ r g` to every slot in round `r : Fin p`
and Hamiltonian group `g : Fin G`. -/
def hvaSchedule {n p G kG : ℕ}
    (groupLayers : Fin G → Fin kG → AnsatzLayer n)
    (noise : Fin (p * (G * kG) + 1) → LocalPauliNoiseSpec n)
    (φ : Fin p → Fin G → ℝ) :
    (l : Fin (p * (G * kG))) → Fin ((hvaCircuit p G kG groupLayers noise).layers l).length → ℝ :=
  fun l _ =>
    have hpos : 0 < G * kG := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le l.1) l.2)
    have hkG_pos : 0 < kG := Nat.pos_of_mul_pos_left hpos
    let r : Fin p := ⟨l.1 / (G * kG), (Nat.div_lt_iff_lt_mul hpos).mpr l.2⟩
    let rem := l.1 % (G * kG)
    let g : Fin G := ⟨rem / kG, (Nat.div_lt_iff_lt_mul hkG_pos).mpr (Nat.mod_lt l.1 hpos)⟩
    φ r g

/-- **Unconditional Remark 3 on concrete `p`-round HVA (`c020`)**:
For ANY `p`-round `G`-group HVA circuit (`G * kG ≥ 1`), differentiating with respect to parameter
`φ r₀ g₀` satisfies the tied-parameter gradient bound at depth `L = p * (G * kG)`, and whenever the
number of HVA rounds scales linearly `p ≥ γ n`, the gradient vanishes exponentially (`O(2^(-α n))`). -/
theorem remark3_hva_circuit_unconditional {n p G kG : ℕ} (hGk : 1 ≤ G * kG)
    (groupLayers : Fin G → Fin kG → AnsatzLayer n)
    (noise : Fin (p * (G * kG) + 1) → LocalPauliNoiseSpec n)
    (c₀ : ℝ) (S : Finset (Fin n → Fin 4)) (hS : ∀ w ∈ S, w ≠ 0)
    (ω : (Fin n → Fin 4) → ℝ) {ωMax q pMin ηMax γ C₀ β_exp : ℝ}
    (hω : ∀ w ∈ S, |ω w| ≤ ωMax) (hω0 : 0 ≤ ωMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXL : ∀ j, |(noise (Fin.last _)).qX j| ≤ q)
    (hYL : ∀ j, |(noise (Fin.last _)).qY j| ≤ q)
    (hZL : ∀ j, |(noise (Fin.last _)).qZ j| ≤ q)
    (hmin : ∀ l : Fin (p * (G * kG) + 1), ∀ j a, pMin ≤ (noise l).p j a)
    (hmin_pos : 0 < pMin) (hdep : 4 * pMin < 1)
    (hη : ∀ (g : Fin G) (j : Fin kG) (m : Fin (groupLayers g j).length),
      ((groupLayers g j).get m).etaL1 ≤ ηMax) (hη0 : 0 ≤ ηMax)
    (hp_lin : γ * (n : ℝ) ≤ (p : ℝ)) (_hγ0 : 0 ≤ γ)
    (φ : Fin p → Fin G → ℝ) (ρ₀ : MState (Reg n)) (r₀ : Fin p) (g₀ : Fin G)
    (hpref : ((∑ j : Fin kG, (groupLayers g₀ j).length : ℕ) : ℝ) * ηMax *
        Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) ≤
        C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ)))
    (hβ : β_exp < (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin))) :
    let α := (1 / 2) * γ * (-Real.logb 2 (1 - 4 * pMin)) - β_exp
    let C := hvaCircuit p G kG groupLayers noise
    let H := (c₀ : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) + pauliObservable S ω
    0 < α ∧
    |deriv (fun t : ℝ => C.noisyCost H
        (hvaSchedule groupLayers noise (Function.update φ r₀ (Function.update (φ r₀) g₀ t))) ρ₀)
        (φ r₀ g₀)| ≤
      (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
  intro α C H
  have hpos : 0 < G * kG := hGk
  have hkG_pos : 0 < kG := Nat.pos_of_mul_pos_left hpos
  let slope : (l : Fin (p * (G * kG))) → Fin (C.layers l).length → ℝ := fun l _ =>
    if l.1 / (G * kG) = r₀.1 ∧ (l.1 % (G * kG)) / kG = g₀.1 then 1 else 0
  let offset : (l : Fin (p * (G * kG))) → Fin (C.layers l).length → ℝ := fun l m =>
    if l.1 / (G * kG) = r₀.1 ∧ (l.1 % (G * kG)) / kG = g₀.1 then 0
    else hvaSchedule groupLayers noise φ l m
  have hsched :
      (fun t : ℝ => C.noisyCost H
        (hvaSchedule groupLayers noise (Function.update φ r₀ (Function.update (φ r₀) g₀ t))) ρ₀) =
      fun t : ℝ => C.noisyCost H (fun l m => slope l m * t + offset l m) ρ₀ := by
    funext t; congr 1; funext l m
    dsimp only [hvaSchedule, slope, offset]
    by_cases hr : l.1 / (G * kG) = r₀.1
    · by_cases hg : (l.1 % (G * kG)) / kG = g₀.1
      · simp [hr, hg]
      · have hgne : (⟨(l.1 % (G * kG)) / kG,
            (Nat.div_lt_iff_lt_mul hkG_pos).mpr (Nat.mod_lt l.1 hpos)⟩ : Fin G) ≠ g₀ :=
          fun h => hg (congrArg Fin.val h)
        simp [hr, hg, Function.update_of_ne hgne]
    · have hrne : (⟨l.1 / (G * kG), (Nat.div_lt_iff_lt_mul hpos).mpr l.2⟩ : Fin p) ≠ r₀ :=
        fun h => hr (congrArg Fin.val h)
      simp [hr, Function.update_of_ne hrne]
  rw [hsched]
  have hrem := remark1_noisyCircuit_affine_tied_deriv_bound C c₀ S hS ω hω hq0 hq1 hXL hYL hZL
    hmin hmin_pos.le hdep.le ρ₀ slope offset (φ r₀ g₀)
  have hsum_le :
      (∑ l : Fin (p * (G * kG)), ∑ m : Fin (C.layers l).length,
        |slope l m| * ((C.layers l).get m).etaL1) ≤
      ((∑ j : Fin kG, (groupLayers g₀ j).length : ℕ) : ℝ) * ηMax := by
    have hlayer (l : Fin (p * (G * kG))) :
        (∑ m : Fin (C.layers l).length, |slope l m| * ((C.layers l).get m).etaL1) ≤
          if l.1 / (G * kG) = r₀.1 ∧ (l.1 % (G * kG)) / kG = g₀.1 then
            ((C.layers l).length : ℝ) * ηMax
          else 0 := by
      by_cases hc : l.1 / (G * kG) = r₀.1 ∧ (l.1 % (G * kG)) / kG = g₀.1
      · have hs1 : ∀ m : Fin (C.layers l).length, |slope l m| = 1 := fun m => by
          simp only [slope]; split_ifs; exact abs_one
        have hite : (if l.1 / (G * kG) = r₀.1 ∧ (l.1 % (G * kG)) / kG = g₀.1 then
            ((C.layers l).length : ℝ) * ηMax else 0) = ((C.layers l).length : ℝ) * ηMax := by
          split_ifs; rfl
        simp only [hs1, one_mul]
        rw [hite]
        calc ∑ m : Fin (C.layers l).length, ((C.layers l).get m).etaL1
            ≤ ∑ _m : Fin (C.layers l).length, ηMax := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hlay : C.layers l = groupLayers g₀ ⟨(l.1 % (G * kG)) % kG, Nat.mod_lt _ hkG_pos⟩ := by
                simp only [C, hvaCircuit]
                have hg : (⟨(l.1 % (G * kG)) / kG,
                    (Nat.div_lt_iff_lt_mul hkG_pos).mpr (Nat.mod_lt l.1 hpos)⟩ : Fin G) = g₀ :=
                  Fin.ext hc.2
                rw [hg]
              have hget : ((C.layers l).get m).etaL1 =
                  ((groupLayers g₀ ⟨(l.1 % (G * kG)) % kG, Nat.mod_lt _ hkG_pos⟩).get
                    (m.cast (by rw [hlay]))).etaL1 := by
                congr 1; exact List.get_of_eq hlay m
              rw [hget]; exact hη _ _ _
          _ = ((C.layers l).length : ℝ) * ηMax := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · have hs0 : ∀ m : Fin (C.layers l).length, |slope l m| = 0 := fun m => by
          simp only [slope, hc, ↓reduceIte, abs_zero]
        simp only [hs0, zero_mul, Finset.sum_const_zero, hc, ↓reduceIte]; exact le_rfl
    calc ∑ l : Fin (p * (G * kG)), ∑ m : Fin (C.layers l).length,
            |slope l m| * ((C.layers l).get m).etaL1
        ≤ ∑ l : Fin (p * (G * kG)),
            if l.1 / (G * kG) = r₀.1 ∧ (l.1 % (G * kG)) / kG = g₀.1 then
              ((C.layers l).length : ℝ) * ηMax
            else 0 := Finset.sum_le_sum fun l _ => hlayer l
      _ = ((∑ j : Fin kG, (groupLayers g₀ j).length : ℕ) : ℝ) * ηMax := by
          rw [← Finset.sum_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_bij
            (fun l _ => (⟨(l.1 % (G * kG)) % kG, Nat.mod_lt _ hkG_pos⟩ : Fin kG))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro l₁ hl₁ l₂ hl₂ heq
            have hr1 := (Finset.mem_filter.mp hl₁).2.1
            have hr2 := (Finset.mem_filter.mp hl₂).2.1
            have hg1 := (Finset.mem_filter.mp hl₁).2.2
            have hg2 := (Finset.mem_filter.mp hl₂).2.2
            have hm : (l₁.1 % (G * kG)) % kG = (l₂.1 % (G * kG)) % kG := congrArg Fin.val heq
            have hrem1 := Nat.div_add_mod (l₁.1 % (G * kG)) kG
            have hrem2 := Nat.div_add_mod (l₂.1 % (G * kG)) kG
            rw [hg1, hm] at hrem1; rw [hg2] at hrem2
            have hrem_eq : l₁.1 % (G * kG) = l₂.1 % (G * kG) := by omega
            have hd1 := Nat.div_add_mod l₁.1 (G * kG)
            have hd2 := Nat.div_add_mod l₂.1 (G * kG)
            rw [hr1, hrem_eq] at hd1; rw [hr2] at hd2
            exact Fin.ext (by omega)
          · intro j _
            have hrem_lt : g₀.1 * kG + j.1 < G * kG := by
              have hg : g₀.1 + 1 ≤ G := g₀.2
              calc g₀.1 * kG + j.1 < g₀.1 * kG + kG := by omega
                _ = (g₀.1 + 1) * kG := by ring
                _ ≤ G * kG := Nat.mul_le_mul_right kG hg
            have hidx : r₀.1 * (G * kG) + (g₀.1 * kG + j.1) < p * (G * kG) := by
              have hr : r₀.1 + 1 ≤ p := r₀.2
              calc r₀.1 * (G * kG) + (g₀.1 * kG + j.1)
                  < r₀.1 * (G * kG) + G * kG := by omega
                _ = (r₀.1 + 1) * (G * kG) := by ring
                _ ≤ p * (G * kG) := Nat.mul_le_mul_right _ hr
            refine ⟨⟨r₀.1 * (G * kG) + (g₀.1 * kG + j.1), hidx⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              have hmod : (r₀.1 * (G * kG) + (g₀.1 * kG + j.1)) % (G * kG) = g₀.1 * kG + j.1 := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
              have hdiv : (r₀.1 * (G * kG) + (g₀.1 * kG + j.1)) / (G * kG) = r₀.1 := by
                rw [mul_comm r₀.1 (G * kG), Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, add_zero]
              have hgdiv : (g₀.1 * kG + j.1) / kG = g₀.1 := by
                rw [mul_comm g₀.1 kG, Nat.mul_add_div hkG_pos, Nat.div_eq_of_lt j.2, add_zero]
              exact ⟨Finset.mem_univ _, hdiv, by dsimp only; rw [hmod, hgdiv]⟩
            · apply Fin.ext; dsimp only
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt,
                Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
          · intro l hl
            have hg : (⟨(l.1 % (G * kG)) / kG,
                (Nat.div_lt_iff_lt_mul hkG_pos).mpr (Nat.mod_lt l.1 hpos)⟩ : Fin G) = g₀ :=
              Fin.ext (Finset.mem_filter.mp hl).2.2
            have hlay : C.layers l = groupLayers g₀ ⟨(l.1 % (G * kG)) % kG, Nat.mod_lt _ hkG_pos⟩ := by
              simp only [C, hvaCircuit]; rw [hg]
            rw [hlay]
  set qHat : ℝ := 1 - 4 * pMin
  have hqHat0 : 0 < qHat := by dsimp [qHat]; linarith
  have hqHat1 : qHat < 1 := by dsimp [qHat]; linarith
  have hα : 0 < α := by dsimp [α, qHat]; linarith
  have hL_ge : γ * (n : ℝ) ≤ ((p * (G * kG) : ℕ) : ℝ) := by
    have hp_le : p ≤ p * (G * kG) := Nat.le_mul_of_pos_right p hGk
    exact hp_lin.trans (Nat.cast_le.mpr hp_le)
  have hqHatL : qHat ^ (((p * (G * kG) : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)) := by
    have h1 : qHat ^ (((p * (G * kG) : ℕ) : ℝ) / 2) ≤ qHat ^ ((1 / 2) * γ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hqHat0 hqHat1.le (by linarith)
    refine h1.trans (le_of_eq ?_)
    have hbase : qHat = (2 : ℝ) ^ Real.logb 2 qHat :=
      (Real.rpow_logb (by norm_num) (by norm_num) hqHat0).symm
    conv_lhs => rw [hbase]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hG0 : 0 ≤ Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
      q * qHat ^ (((p * (G * kG) : ℕ) : ℝ) / 2) := by
    have := Real.rpow_nonneg hqHat0.le (((p * (G * kG) : ℕ) : ℝ) / 2); positivity
  have hP0 : 0 ≤ ((∑ j : Fin kG, (groupLayers g₀ j).length : ℕ) : ℝ) * ηMax *
      Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) := by positivity
  refine ⟨hα, ?_⟩
  calc _ ≤ (((∑ j : Fin kG, (groupLayers g₀ j).length : ℕ) : ℝ) * ηMax) *
          (Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ) *
            q * qHat ^ (((p * (G * kG) : ℕ) : ℝ) / 2)) :=
          hrem.trans (mul_le_mul_of_nonneg_right hsum_le hG0)
    _ = (((∑ j : Fin kG, (groupLayers g₀ j).length : ℕ) : ℝ) * ηMax *
          Real.sqrt (8 * Real.log 2) * (S.card : ℝ) * ωMax * Real.sqrt (n : ℝ)) *
          (q * qHat ^ (((p * (G * kG) : ℕ) : ℝ) / 2)) := by ring
    _ ≤ (C₀ * (2 : ℝ) ^ (β_exp * (n : ℝ))) *
          (q * (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ))) :=
        mul_le_mul hpref (mul_le_mul_of_nonneg_left hqHatL hq0)
          (mul_nonneg hq0 (Real.rpow_nonneg hqHat0.le _)) (le_trans hP0 hpref)
    _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by
        have h2 : (2 : ℝ) ^ (β_exp * (n : ℝ)) *
            (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ)) =
            (2 : ℝ) ^ (-α * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [α, qHat]; ring
        calc _ = (C₀ * q) * ((2 : ℝ) ^ (β_exp * (n : ℝ)) *
                (2 : ℝ) ^ (-((1 / 2) * γ * (-Real.logb 2 qHat)) * (n : ℝ))) := by ring
          _ = (C₀ * q) * (2 : ℝ) ^ (-α * (n : ℝ)) := by rw [h2]

/-! ## Section 7: Strictly disjoint source errata witnesses (`erratum_*`) -/

/-- **Source Erratum 1 (Methods §IV.B, PDF p. 10, between Eqs. 25–26)**:
The paper writes: *"Since `x(i) + y(i) + z(i) ≥ 1`, the inequality `|λ̃_i| ≤ q² |λ_i|` always holds
for all `i`."* This is **FALSE** for every weight-1 Pauli string whenever `0 < q < 1`: for `n = 1`
and `X` (`pauliWeight w = 1 ≥ 1`), `|q_X| = q > q²`. -/
theorem erratum_methods_p10_pauli_contraction_q_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let w : Fin 1 → Fin 4 := fun _ => 1
    1 ≤ pauliWeight w ∧
    q ^ 2 < |pauliChannelEigenvalue (fun _ => q) (fun _ => q) (fun _ => q) w| := by
  intro w
  have hwt : pauliWeight w = 1 := by simp [pauliWeight, w]
  have heig : pauliChannelEigenvalue (fun _ => q) (fun _ => q) (fun _ => q) w = q := by
    simp [pauliChannelEigenvalue, pauliSiteRate, w]
  rw [hwt, heig, abs_of_pos hq0]
  exact ⟨le_rfl, by nlinarith⟩

/-- Helper: exact 2-qubit Pauli circuit counterexample witnessing BOTH Erratum 2 (Remark 1, Eq. 16)
and Erratum 3 (Methods §IV.B, Eq. 33) — `n = 2, L = 1, ρ₀ = |00⟩⟨00|, O = X₀, H = Y₀ + Y₀ Z₁`,
depolarizing `𝒟_{1-q}^{⊗ 2}` with `q = 19/20`, where `∂_θ C̃(0) = 14079/4000 = 3.51975 > 4 √(ln 2)`. -/
private theorem twoQubit_etaInf_counterexample_deriv :
    let q : ℝ := 19 / 20
    let ν : LocalPauliNoiseSpec 2 := LocalPauliNoiseSpec.depolarizing 2 (1 - q) (by norm_num) (by norm_num)
    let slot : RotationSlot 2 :=
      { support := {singlePauliWord (0 : Fin 2) 2, twoPauliWord (0 : Fin 2) 1 2 3}
        eta := fun _ => 1
        fixedUnitary := 1 }
    let C : NoisyCircuit 2 1 := { layers := fun _ => [slot], noise := fun _ => ν }
    let O : Matrix (Reg 2) (Reg 2) ℂ := pauliObservable {singlePauliWord (0 : Fin 2) 1} (fun _ => 1)
    let ρ₀ : MState (Reg 2) := MState.pure (Ket.basis (fun _ : Fin 2 => false))
    deriv (fun t : ℝ => C.noisyCost O (fun _ _ => t) ρ₀) 0 = 14079 / 4000 := by
  intro q ν slot C O ρ₀
  have hO : O = pauliWord (singlePauliWord (0 : Fin 2) 1) := by
    simp [O, pauliObservable]
  have hH_ne : singlePauliWord (0 : Fin 2) 2 ≠ twoPauliWord (0 : Fin 2) 1 2 3 := fun h => by
    have := congrFun h 1; simp [singlePauliWord, twoPauliWord] at this
  have hH : slot.generator =
      pauliWord (singlePauliWord (0 : Fin 2) 2) + pauliWord (twoPauliWord (0 : Fin 2) 1 2 3) := by
    simp [RotationSlot.generator, slot, pauliObservable, Finset.sum_pair hH_ne]
  let Nlin : Matrix (Reg 2) (Reg 2) ℂ →ₗ[ℂ] Matrix (Reg 2) (Reg 2) ℂ :=
    { toFun := fun X => tensorPauliChannel ν.qX ν.qY ν.qZ X
      map_add' := fun X Y => by
        unfold tensorPauliChannel; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← add_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_add, Matrix.trace_add]; ring
      map_smul' := fun c X => by
        unfold tensorPauliChannel; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [RingHom.id_apply, smul_smul]; congr 1; unfold pauliCoefficient
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring }
  set ρ₁ : MState (Reg 2) := ν.toCPTPMap ρ₀
  have hfun : (fun t : ℝ => C.noisyCost O (fun _ _ => t) ρ₀) =
      fun t : ℝ => (Matrix.trace (O * Nlin (expRot slot.generator t * ρ₁.m *
        (expRot slot.generator t)ᴴ))).re := by
    funext t
    have hU : (evalAnsatzLayer (C.layers ⟨0, by omega⟩) (fun _ => t)).val = expRot slot.generator t := by
      change (1 : Matrix (Reg 2) (Reg 2) ℂ) * (expRot slot.generator t * 1) = _
      simp
    have hst1 : C.finalState (fun _ _ => t) ρ₀ =
        ν.toCPTPMap (ρ₁.uConj (evalAnsatzLayer (C.layers ⟨0, by omega⟩) (fun _ => t))) := by
      dsimp only [NoisyCircuit.finalState, NoisyCircuit.stateAfter]
    rw [NoisyCircuit.noisyCost, hst1, ν.toCPTPMap_apply_m]
    change (Matrix.trace (O * Nlin ((evalAnsatzLayer (C.layers ⟨0, by omega⟩) (fun _ => t)).val *
      ρ₁.m * (evalAnsatzLayer (C.layers ⟨0, by omega⟩) (fun _ => t)).valᴴ))).re = _
    rw [hU]
  rw [hfun]
  have hd := hasDerivAt_re_trace_mul O
    (hasDerivAt_linearMap_matrix Nlin (hasDerivAt_expRot_conj slot.generator_isHermitian ρ₁.m 0))
  rw [hd.deriv]
  have hexp0 : expRot slot.generator 0 = 1 := by simp [expRot, NormedSpace.exp_zero]
  rw [hexp0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  -- Move outer self-adjoint noise Nlin onto O = X₀ (giving q • X₀)
  change (Matrix.trace (O * tensorPauliChannel ν.qX ν.qY ν.qZ
    ((-Complex.I) • (slot.generator * ρ₁.m - ρ₁.m * slot.generator)))).re = _
  rw [tensorPauliChannel_selfAdjoint, hO, suppLemma4_tensorPauliChannel_pauliWord]
  have hqX0 : pauliChannelEigenvalue ν.qX ν.qY ν.qZ (singlePauliWord (0 : Fin 2) 1) = q := by
    unfold pauliChannelEigenvalue pauliSiteRate
    rw [Fin.prod_univ_two]
    simp [singlePauliWord, ν, LocalPauliNoiseSpec.depolarizing_qX, q]
  rw [hqX0]
  -- Expand ρ₀ = |00⟩⟨00| = (1/4)(I + Z₀ + Z₁ + Z₀ Z₁) and hence ρ₁ = (1/4)(I + q Z₀ + q Z₁ + q² Z₀ Z₁)
  have hρ0_m : ρ₀.m = ((1 / 4 : ℂ) • (pauliWord (0 : Fin 2 → Fin 4) +
      pauliWord (singlePauliWord (0 : Fin 2) 3) +
      pauliWord (singlePauliWord (1 : Fin 2) 3) +
      pauliWord (twoPauliWord (0 : Fin 2) 1 3 3))) := by
    ext x y
    have hb : ρ₀.m x y = if x = (fun _ => false) ∧ y = (fun _ => false) then 1 else 0 := by
      change (Ket.basis (fun _ : Fin 2 => false)).vec x *
        star ((Ket.basis (fun _ : Fin 2 => false)).vec y) = _
      simp only [Ket.basis]
      by_cases hx : x = (fun _ => false) <;> by_cases hy : y = (fun _ => false) <;>
        simp [hx, hy, eq_comm]
    rw [hb]
    have h00 : x = (fun _ : Fin 2 => false) ↔ x 0 = false ∧ x 1 = false := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> assumption
    have h00y : y = (fun _ : Fin 2 => false) ↔ y 0 = false ∧ y 1 = false := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> assumption
    simp only [h00, h00y, Matrix.smul_apply, Matrix.add_apply, pauliWord, Fin.prod_univ_two,
      singlePauliWord, twoPauliWord, smul_eq_mul]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
      simp [pauliBool, PauliZ]
    norm_num
  have hρ1_m : ρ₁.m = (1 / 4 : ℂ) • (pauliWord (0 : Fin 2 → Fin 4) +
      (q : ℂ) • pauliWord (singlePauliWord (0 : Fin 2) 3) +
      (q : ℂ) • pauliWord (singlePauliWord (1 : Fin 2) 3) +
      ((q * q : ℝ) : ℂ) • pauliWord (twoPauliWord (0 : Fin 2) 1 3 3)) := by
    change (ν.toCPTPMap ρ₀).m = _
    rw [ν.toCPTPMap_apply_m, hρ0_m]
    have hN_add (A B : Matrix (Reg 2) (Reg 2) ℂ) :
        tensorPauliChannel ν.qX ν.qY ν.qZ (A + B) =
          tensorPauliChannel ν.qX ν.qY ν.qZ A + tensorPauliChannel ν.qX ν.qY ν.qZ B :=
      Nlin.map_add A B
    have hN_smul (c : ℂ) (A : Matrix (Reg 2) (Reg 2) ℂ) :
        tensorPauliChannel ν.qX ν.qY ν.qZ (c • A) = c • tensorPauliChannel ν.qX ν.qY ν.qZ A :=
      Nlin.map_smul c A
    rw [hN_smul, hN_add, hN_add, hN_add, suppLemma4_tensorPauliChannel_pauliWord,
      suppLemma4_tensorPauliChannel_pauliWord, suppLemma4_tensorPauliChannel_pauliWord,
      suppLemma4_tensorPauliChannel_pauliWord]
    have he0 : pauliChannelEigenvalue ν.qX ν.qY ν.qZ (0 : Fin 2 → Fin 4) = 1 := by
      simp [pauliChannelEigenvalue, pauliSiteRate]
    have he1 : pauliChannelEigenvalue ν.qX ν.qY ν.qZ (singlePauliWord (0 : Fin 2) 3) = q := by
      unfold pauliChannelEigenvalue pauliSiteRate; rw [Fin.prod_univ_two]
      simp [singlePauliWord, ν, LocalPauliNoiseSpec.depolarizing_qZ, q]
    have he2 : pauliChannelEigenvalue ν.qX ν.qY ν.qZ (singlePauliWord (1 : Fin 2) 3) = q := by
      unfold pauliChannelEigenvalue pauliSiteRate; rw [Fin.prod_univ_two]
      simp [singlePauliWord, ν, LocalPauliNoiseSpec.depolarizing_qZ, q]
    have he3 : pauliChannelEigenvalue ν.qX ν.qY ν.qZ (twoPauliWord (0 : Fin 2) 1 3 3) = q * q := by
      unfold pauliChannelEigenvalue pauliSiteRate; rw [Fin.prod_univ_two]
      simp [twoPauliWord, ν, LocalPauliNoiseSpec.depolarizing_qZ, q]
    rw [he0, he1, he2, he3, Complex.ofReal_one, one_smul]
  -- Compute Tr(X₀ · (-i [H, ρ₁])) cleanly via trace cyclicity: Tr(X₀ [H, ρ₁]) = Tr([X₀, H] ρ₁)
  have hcyc :
      Matrix.trace (pauliWord (singlePauliWord (0 : Fin 2) 1) *
        (slot.generator * ρ₁.m - ρ₁.m * slot.generator)) =
      Matrix.trace ((pauliWord (singlePauliWord (0 : Fin 2) 1) * slot.generator -
        slot.generator * pauliWord (singlePauliWord (0 : Fin 2) 1)) * ρ₁.m) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
      ← Matrix.mul_assoc (pauliWord (singlePauliWord (0 : Fin 2) 1)) ρ₁.m slot.generator,
      Matrix.trace_mul_cycle (pauliWord (singlePauliWord (0 : Fin 2) 1)) ρ₁.m slot.generator,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hcyc]
  -- Exact commutator [X₀, Y₀ + Y₀ Z₁] = 2 i (Z₀ + Z₀ Z₁)
  have hcomm_XH :
      pauliWord (singlePauliWord (0 : Fin 2) 1) * slot.generator -
        slot.generator * pauliWord (singlePauliWord (0 : Fin 2) 1) =
      (2 * Complex.I) • (pauliWord (singlePauliWord (0 : Fin 2) 3) +
        pauliWord (twoPauliWord (0 : Fin 2) 1 3 3)) := by
    rw [hH]
    ext x y
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hpw2 (u w : Fin 2 → Fin 4) :
        (pauliWord u * pauliWord w) x y =
          (pauliBool (u 0) * pauliBool (w 0)) (x 0) (y 0) *
            (pauliBool (u 1) * pauliBool (w 1)) (x 1) (y 1) := by
      simp only [Matrix.mul_apply, pauliWord, Fin.prod_univ_two]
      have hps := (Fintype.prod_sum (fun (j : Fin 2) (b : Bool) =>
        pauliBool (u j) (x j) b * pauliBool (w j) b (y j))).symm
      simpa [Fin.prod_univ_two, Matrix.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hps
    rw [hpw2, hpw2, hpw2, hpw2]
    simp only [pauliWord, Fin.prod_univ_two, singlePauliWord, twoPauliWord]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
      simp [Matrix.mul_apply, pauliBool, pauliYBool, PauliX, PauliZ, permMatrix] <;> ring
  rw [hcomm_XH, hρ1_m, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  have htr_eval :
      Matrix.trace ((pauliWord (singlePauliWord (0 : Fin 2) 3) +
          pauliWord (twoPauliWord (0 : Fin 2) 1 3 3)) *
        (pauliWord (0 : Fin 2 → Fin 4) +
          (q : ℂ) • pauliWord (singlePauliWord (0 : Fin 2) 3) +
          (q : ℂ) • pauliWord (singlePauliWord (1 : Fin 2) 3) +
          ((q * q : ℝ) : ℂ) • pauliWord (twoPauliWord (0 : Fin 2) 1 3 3))) =
      4 * ((q : ℂ) + ((q * q : ℝ) : ℂ)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      trace_pauliWord_mul, smul_eq_mul]
    have hne1 : singlePauliWord (0 : Fin 2) 3 ≠ 0 := fun h => by
      have := congrFun h 0; simp [singlePauliWord] at this
    have hne2 : singlePauliWord (0 : Fin 2) 3 ≠ singlePauliWord (1 : Fin 2) 3 := fun h => by
      have := congrFun h 0; simp [singlePauliWord] at this
    have hne3 : singlePauliWord (0 : Fin 2) 3 ≠ twoPauliWord (0 : Fin 2) 1 3 3 := fun h => by
      have := congrFun h 1; simp [singlePauliWord, twoPauliWord] at this
    have hne4 : twoPauliWord (0 : Fin 2) 1 3 3 ≠ 0 := fun h => by
      have := congrFun h 0; simp [twoPauliWord] at this
    have hne5 : twoPauliWord (0 : Fin 2) 1 3 3 ≠ singlePauliWord (1 : Fin 2) 3 := fun h => by
      have := congrFun h 0; simp [singlePauliWord, twoPauliWord] at this
    simp only [hne1, hne2, hne3, hne4, hne5, Ne.symm hne3, ↓reduceIte, mul_zero, add_zero, zero_add]
    norm_num
  rw [htr_eval]
  simp only [smul_eq_mul]
  have hcalc : (q : ℂ) * ((-Complex.I) * (2 * Complex.I * ((1 / 4 : ℂ) * (4 * ((q : ℂ) + ((q * q : ℝ) : ℂ)))))) =
      (((2 * q ^ 2 * (1 + q) : ℝ) : ℂ)) := by
    have hI2 : (-Complex.I) * (2 * Complex.I) = 2 := by
      calc (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    push_cast; linear_combination ((q : ℂ) * ((q : ℂ) + (q : ℂ) * (q : ℂ))) * hI2
  rw [hcalc, Complex.ofReal_re]
  norm_num [q]

/-- **Source Erratum 2 (Main Text Remark 1, Eq. 16, PDF p. 4)**:
Eq. (16) states `|∂_θ C̃| ≤ g √(8 ln 2) N_O ‖ω‖_∞ ‖η‖_∞ √n q^{cL + 1}`, omitting the generator
support-size factor (using `‖η‖_∞` instead of `‖η‖₁`). On the concrete 2-qubit `L = 1` circuit with
`g = 1, N_O = 1, ‖ω‖_∞ = 1, ‖η‖_∞ = 1, q = 19/20`, the exact partial derivative is
`14079 / 4000 = 3.51975`, which strictly exceeds Eq. (16)'s RHS `4 √(ln 2) · (19/20)^{c + 1}`. -/
theorem erratum_eq16_remark1_missing_generator_support_factor :
    let q : ℝ := 19 / 20
    let ν : LocalPauliNoiseSpec 2 := LocalPauliNoiseSpec.depolarizing 2 (1 - q) (by norm_num) (by norm_num)
    let slot : RotationSlot 2 :=
      { support := {singlePauliWord (0 : Fin 2) 2, twoPauliWord (0 : Fin 2) 1 2 3}
        eta := fun _ => 1
        fixedUnitary := 1 }
    let C : NoisyCircuit 2 1 := { layers := fun _ => [slot], noise := fun _ => ν }
    let O : Matrix (Reg 2) (Reg 2) ℂ := pauliObservable {singlePauliWord (0 : Fin 2) 1} (fun _ => 1)
    let ρ₀ : MState (Reg 2) := MState.pure (Ket.basis (fun _ : Fin 2 => false))
    (1 : ℝ) * Real.sqrt (8 * Real.log 2) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * Real.sqrt (2 : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (1 : ℝ) + 1) <
      |deriv (fun t : ℝ => C.noisyCost O (fun _ _ => t) ρ₀) 0| := by
  intro q ν slot C O ρ₀
  have hd : deriv (fun t : ℝ => C.noisyCost O (fun _ _ => t) ρ₀) 0 = 14079 / 4000 :=
    twoQubit_etaInf_counterexample_deriv
  rw [hd, abs_of_pos (by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hpow_le : q ^ ((1 / (2 * Real.log 2)) * (1 : ℝ) + 1) ≤ 1 :=
    Real.rpow_le_one (by norm_num [q]) (by norm_num [q]) (by positivity)
  have hsqrt_eq : Real.sqrt (8 * Real.log 2) * Real.sqrt (2 : ℝ) = Real.sqrt (16 * Real.log 2) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hsq_lt : Real.sqrt (16 * Real.log 2) < 14079 / 4000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [hlog2_lt]
  calc (1 : ℝ) * Real.sqrt (8 * Real.log 2) * 1 * 1 * 1 * Real.sqrt 2 *
          q ^ ((1 / (2 * Real.log 2)) * 1 + 1)
      = Real.sqrt (16 * Real.log 2) * q ^ ((1 / (2 * Real.log 2)) * 1 + 1) := by
          rw [← hsqrt_eq]; ring
    _ ≤ Real.sqrt (16 * Real.log 2) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (16 * Real.log 2) := mul_one _
    _ < 14079 / 4000 := hsq_lt

/-- **Source Erratum 3 (Methods §IV.B, Eq. 33, PDF p. 11)**:
Methods Eq. (33) replaces `‖η_{lm}‖₁` by `‖η_{lm}‖_∞`, giving the invalid bound
`√(8 ln 2) N_O ‖ω‖_∞ ‖η_{lm}‖_∞ √n q^{cL + 1}`. Violated by the same concrete 2-qubit `L = 1`
circuit (`14079/4000 > √(16 ln 2) · (19/20)^{c + 1}`). -/
theorem erratum_eq33_methods_eta_inf_bound :
    let q : ℝ := 19 / 20
    let ν : LocalPauliNoiseSpec 2 := LocalPauliNoiseSpec.depolarizing 2 (1 - q) (by norm_num) (by norm_num)
    let slot : RotationSlot 2 :=
      { support := {singlePauliWord (0 : Fin 2) 2, twoPauliWord (0 : Fin 2) 1 2 3}
        eta := fun _ => 1
        fixedUnitary := 1 }
    let C : NoisyCircuit 2 1 := { layers := fun _ => [slot], noise := fun _ => ν }
    let O : Matrix (Reg 2) (Reg 2) ℂ := pauliObservable {singlePauliWord (0 : Fin 2) 1} (fun _ => 1)
    let ρ₀ : MState (Reg 2) := MState.pure (Ket.basis (fun _ : Fin 2 => false))
    Real.sqrt (8 * Real.log 2) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * Real.sqrt (2 : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (1 : ℝ) + 1) <
      |deriv (fun t : ℝ => C.noisyCost O (fun _ _ => t) ρ₀) 0| := by
  simpa only [one_mul] using erratum_eq16_remark1_missing_generator_support_factor

/-- **Source Erratum 4 (Main Text Cor. 2 Eqs. 19–20 & Supp Note 6 Eqs. 119–120)**:
Eq. (19) bounds `|∂_{β_l} C̃|` using problem parameters `(g_{l,P}, ‖η_P‖₁)` instead of mixer
parameters `(g_{l,M}, ‖η_M‖₁)`. On the concrete 1-qubit `p = 1` QAOA circuit with `H_P = Z`
(`g_{1,P} = 1, N_P = 1, ‖ω‖_∞ = 1, ‖η_P‖₁ = 1`), `H_M = 10 X` (`‖η_M‖₁ = 10`), `ρ₀ = (I + Y)/2`,
and depolarizing noise `q = 9/10` (`k_P = k_M = 1, L = 2`), the exact derivative is
`∂_β C̃(0, 0) = 20 q³ = 729 / 50 = 14.58`, which strictly exceeds Eq. (19)'s RHS
`√(8 ln 2) · 1 · 1 · 1 · 1 · √1 · (9/10)^{2c + 1} < 3`. -/
theorem erratum_eq19_eq20_qaoa_beta_gamma_swapped :
    let q : ℝ := 9 / 10
    let ν : LocalPauliNoiseSpec 1 := LocalPauliNoiseSpec.depolarizing 1 (1 - q) (by norm_num) (by norm_num)
    let P_slot : RotationSlot 1 :=
      { support := {singlePauliWord (0 : Fin 1) 3}, eta := fun _ => 1, fixedUnitary := 1 }
    let M_slot : RotationSlot 1 :=
      { support := {singlePauliWord (0 : Fin 1) 1}, eta := fun _ => 10, fixedUnitary := 1 }
    let C : NoisyCircuit 1 (1 * (1 + 1)) :=
      qaoaCircuit 1 1 1 (fun _ => [P_slot]) (fun _ => [M_slot]) (fun _ => ν)
    let HP : Matrix (Reg 1) (Reg 1) ℂ := pauliObservable {singlePauliWord (0 : Fin 1) 3} (fun _ => 1)
    let yPlus : Ket (Reg 1) :=
      ⟨WithLp.toLp 2 (fun b : Reg 1 => if b 0 then Complex.I / Real.sqrt 2 else 1 / Real.sqrt 2), by
        have huniv : (Finset.univ : Finset (Reg 1)) = {fun _ => false, fun _ => true} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          cases hx : x 0
          · left; funext j; fin_cases j; exact hx
          · right; funext j; fin_cases j; exact hx
        have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
          have := congrFun h 0; simp at this
        rw [huniv, Finset.sum_pair hne]
        simp only [Bool.false_eq_true, ↓reduceIte, norm_div, norm_one, Complex.norm_I,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num⟩
    let ρ₀ : MState (Reg 1) := MState.pure yPlus
    Real.sqrt (8 * Real.log 2) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * Real.sqrt (1 : ℝ) *
        q ^ ((1 / (2 * Real.log 2)) * (2 : ℝ) + 1) <
      |deriv (fun t : ℝ => C.noisyCost HP
        (qaoaSchedule (p := 1) (kP := 1) (kM := 1)
          (fun _ => [P_slot]) (fun _ => [M_slot]) (fun _ => ν) (fun _ => 0) (fun _ => t)) ρ₀) 0| := by
  intro q ν P_slot M_slot C HP yPlus ρ₀
  have hHP : HP = pauliWord (singlePauliWord (0 : Fin 1) 3) := by simp [HP, pauliObservable]
  have hρ0_m : ρ₀.m = (1 / 2 : ℂ) • (pauliWord (0 : Fin 1 → Fin 4) +
      pauliWord (singlePauliWord (0 : Fin 1) 2)) := by
    ext x y
    have hxy : ρ₀.m x y =
        (if x 0 then Complex.I / Real.sqrt 2 else 1 / Real.sqrt 2) *
          star (if y 0 then Complex.I / Real.sqrt 2 else 1 / Real.sqrt 2) := rfl
    rw [hxy]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [Matrix.smul_apply, Matrix.add_apply, pauliWord, Fin.prod_univ_one, singlePauliWord,
      smul_eq_mul]
    cases hx : x 0 <;> cases hy : y 0 <;>
      (simp [pauliBool, pauliYBool];
       field_simp [show ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 by exact Complex.ofReal_ne_zero.mpr (by positivity)];
       simp [hsq2, Complex.I_sq])
  let Nlin : Matrix (Reg 1) (Reg 1) ℂ →ₗ[ℂ] Matrix (Reg 1) (Reg 1) ℂ :=
    { toFun := fun X => tensorPauliChannel ν.qX ν.qY ν.qZ X
      map_add' := fun X Y => by
        unfold tensorPauliChannel; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← add_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_add, Matrix.trace_add]; ring
      map_smul' := fun c X => by
        unfold tensorPauliChannel; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [RingHom.id_apply, smul_smul]; congr 1; unfold pauliCoefficient
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring }
  have hq_site (a : Fin 4) (ha : a ≠ 0) :
      pauliChannelEigenvalue ν.qX ν.qY ν.qZ (singlePauliWord (0 : Fin 1) a) = q := by
    unfold pauliChannelEigenvalue pauliSiteRate; rw [Fin.prod_univ_one]
    fin_cases a
    · exact absurd rfl ha
    · simp [singlePauliWord, ν, LocalPauliNoiseSpec.depolarizing_qX, q]
    · simp [singlePauliWord, ν, LocalPauliNoiseSpec.depolarizing_qY, q]
    · simp [singlePauliWord, ν, LocalPauliNoiseSpec.depolarizing_qZ, q]
  have hρ2_m :
      (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m =
        (1 / 2 : ℂ) • (pauliWord (0 : Fin 1 → Fin 4) +
          ((q * q : ℝ) : ℂ) • pauliWord (singlePauliWord (0 : Fin 1) 2)) := by
    rw [ν.toCPTPMap_apply_m, ν.toCPTPMap_apply_m, hρ0_m]
    have hadd (A B : Matrix (Reg 1) (Reg 1) ℂ) :
        tensorPauliChannel ν.qX ν.qY ν.qZ (A + B) =
          tensorPauliChannel ν.qX ν.qY ν.qZ A + tensorPauliChannel ν.qX ν.qY ν.qZ B := Nlin.map_add A B
    have hsm (c : ℂ) (A : Matrix (Reg 1) (Reg 1) ℂ) :
        tensorPauliChannel ν.qX ν.qY ν.qZ (c • A) = c • tensorPauliChannel ν.qX ν.qY ν.qZ A := Nlin.map_smul c A
    have he0 : pauliChannelEigenvalue ν.qX ν.qY ν.qZ (0 : Fin 1 → Fin 4) = 1 := by
      simp [pauliChannelEigenvalue, pauliSiteRate]
    rw [hsm, hadd, suppLemma4_tensorPauliChannel_pauliWord, suppLemma4_tensorPauliChannel_pauliWord,
      he0, hq_site 2 (by decide), Complex.ofReal_one, one_smul]
    rw [hsm, hadd, hsm, suppLemma4_tensorPauliChannel_pauliWord,
      suppLemma4_tensorPauliChannel_pauliWord, he0, hq_site 2 (by decide),
      Complex.ofReal_one, one_smul, smul_smul, ← Complex.ofReal_mul]
  have hfun :
      (fun t : ℝ => C.noisyCost HP
        (qaoaSchedule (p := 1) (kP := 1) (kM := 1)
          (fun _ => [P_slot]) (fun _ => [M_slot]) (fun _ => ν) (fun _ => 0) (fun _ => t)) ρ₀) =
      fun t : ℝ => (Matrix.trace (HP * Nlin (expRot M_slot.generator t *
        (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m * (expRot M_slot.generator t)ᴴ))).re := by
    funext t
    let sched := qaoaSchedule (p := 1) (kP := 1) (kM := 1)
      (fun _ => [P_slot]) (fun _ => [M_slot]) (fun _ => ν) (fun _ => 0) (fun _ => t)
    have hU0 : evalAnsatzLayer (C.layers ⟨0, by omega⟩) (sched ⟨0, by omega⟩) = 1 := by
      apply Subtype.ext
      change (1 : Matrix (Reg 1) (Reg 1) ℂ) * (expRot P_slot.generator 0 * 1) = 1
      simp [expRot, NormedSpace.exp_zero]
    have hU1 : (evalAnsatzLayer (C.layers ⟨1, by omega⟩) (sched ⟨1, by omega⟩)).val =
        expRot M_slot.generator t := by
      change (1 : Matrix (Reg 1) (Reg 1) ℂ) * (expRot M_slot.generator t * 1) = _
      simp
    have hu1_id : (ν.toCPTPMap ρ₀).uConj 1 = ν.toCPTPMap ρ₀ := by
      apply MState.ext_m; change (1 : Matrix (Reg 1) (Reg 1) ℂ) * (ν.toCPTPMap ρ₀).m * 1ᴴ = _
      simp
    have hst1 : C.stateAfter sched ρ₀ 1 (by omega) = ν.toCPTPMap (ν.toCPTPMap ρ₀) := by
      change ν.toCPTPMap ((ν.toCPTPMap ρ₀).uConj (evalAnsatzLayer (C.layers ⟨0, by omega⟩) (sched ⟨0, by omega⟩))) = _
      rw [hU0, hu1_id]
    have hst2 : C.finalState sched ρ₀ =
        ν.toCPTPMap ((C.stateAfter sched ρ₀ 1 (by omega)).uConj
          (evalAnsatzLayer (C.layers ⟨1, by omega⟩) (sched ⟨1, by omega⟩))) := rfl
    change (Matrix.trace (HP * (C.finalState sched ρ₀).m)).re = _
    rw [hst2, hst1, ν.toCPTPMap_apply_m]
    change (Matrix.trace (HP * Nlin ((evalAnsatzLayer (C.layers ⟨1, by omega⟩) (sched ⟨1, by omega⟩)).val *
      (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m *
      (evalAnsatzLayer (C.layers ⟨1, by omega⟩) (sched ⟨1, by omega⟩)).valᴴ))).re = _
    rw [hU1]
  rw [hfun]
  have hd := hasDerivAt_re_trace_mul HP
    (hasDerivAt_linearMap_matrix Nlin
      (hasDerivAt_expRot_conj M_slot.generator_isHermitian (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m 0))
  rw [hd.deriv]
  have hexp0 : expRot M_slot.generator 0 = 1 := by simp [expRot, NormedSpace.exp_zero]
  rw [hexp0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have hval :
      (Matrix.trace (HP * Nlin
        ((-Complex.I) • (M_slot.generator * (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m -
          (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m * M_slot.generator)))).re = 729 / 50 := by
    change (Matrix.trace (HP * tensorPauliChannel ν.qX ν.qY ν.qZ
      ((-Complex.I) • (M_slot.generator * (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m -
        (ν.toCPTPMap (ν.toCPTPMap ρ₀)).m * M_slot.generator)))).re = _
    rw [tensorPauliChannel_selfAdjoint, hHP, suppLemma4_tensorPauliChannel_pauliWord,
      hq_site 3 (by decide), hρ2_m]
    have hMgen : M_slot.generator = (10 : ℂ) • pauliWord (singlePauliWord (0 : Fin 1) 1) := by
      simp [RotationSlot.generator, M_slot, pauliObservable]
    rw [hMgen]
    have hcomm_XY :
        pauliWord (singlePauliWord (0 : Fin 1) 1) * pauliWord (singlePauliWord (0 : Fin 1) 2) -
          pauliWord (singlePauliWord (0 : Fin 1) 2) * pauliWord (singlePauliWord (0 : Fin 1) 1) =
        (2 * Complex.I) • pauliWord (singlePauliWord (0 : Fin 1) 3) := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, pauliWord, Fin.prod_univ_one,
        singlePauliWord, smul_eq_mul]
      have huniv : (Finset.univ : Finset (Reg 1)) = {fun _ => false, fun _ => true} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hz : z 0
        · left; funext j; fin_cases j; exact hz
        · right; funext j; fin_cases j; exact hz
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
        have := congrFun h 0; simp at this
      rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne]
      cases x 0 <;> cases y 0 <;>
        simp [pauliBool, pauliYBool, PauliX, PauliZ, permMatrix] <;> ring
    have hdiff :
        (10 : ℂ) • pauliWord (singlePauliWord (0 : Fin 1) 1) *
            ((1 / 2 : ℂ) • (pauliWord (0 : Fin 1 → Fin 4) +
              ((q * q : ℝ) : ℂ) • pauliWord (singlePauliWord (0 : Fin 1) 2))) -
          ((1 / 2 : ℂ) • (pauliWord (0 : Fin 1 → Fin 4) +
              ((q * q : ℝ) : ℂ) • pauliWord (singlePauliWord (0 : Fin 1) 2))) *
            ((10 : ℂ) • pauliWord (singlePauliWord (0 : Fin 1) 1)) =
        (10 * (1 / 2 : ℂ) * ((q * q : ℝ) : ℂ) * (2 * Complex.I)) •
          pauliWord (singlePauliWord (0 : Fin 1) 3) := by
      rw [pauliWord_zero]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul]
      calc _ = (10 * (1 / 2 : ℂ) * ((q * q : ℝ) : ℂ)) •
              (pauliWord (singlePauliWord (0 : Fin 1) 1) * pauliWord (singlePauliWord (0 : Fin 1) 2) -
               pauliWord (singlePauliWord (0 : Fin 1) 2) * pauliWord (singlePauliWord (0 : Fin 1) 1)) := by
                rw [show (1 / 2 * (10 : ℂ)) = 10 * (1 / 2 : ℂ) by ring,
                  show (1 / 2 * ((q * q : ℝ) : ℂ) * (10 : ℂ)) =
                    10 * (1 / 2 : ℂ) * ((q * q : ℝ) : ℂ) by ring,
                  show (10 * ((1 / 2 : ℂ) * ((q * q : ℝ) : ℂ))) =
                    10 * (1 / 2 : ℂ) * ((q * q : ℝ) : ℂ) by ring,
                  smul_sub]; abel
        _ = (10 * (1 / 2 : ℂ) * ((q * q : ℝ) : ℂ) * (2 * Complex.I)) •
              pauliWord (singlePauliWord (0 : Fin 1) 3) := by rw [hcomm_XY, smul_smul]
    rw [hdiff, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, trace_pauliWord_mul]
    simp only [↓reduceIte, pow_one, smul_eq_mul]
    have hI2 : (-Complex.I) * (2 * Complex.I) = 2 := by
      calc (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    have hcalc : (q : ℂ) * ((-Complex.I) * (10 * (1 / 2 : ℂ) * ((q * q : ℝ) : ℂ) * (2 * Complex.I) * 2)) =
        (((20 * q ^ 3 : ℝ) : ℂ)) := by
      push_cast; linear_combination (10 * (q : ℂ) ^ 3) * hI2
    rw [hcalc, Complex.ofReal_re]
    norm_num [q]
  -- Wait: remove the stray `change` line above (already handled below)!
  rw [hval, abs_of_pos (by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hpow_le : q ^ ((1 / (2 * Real.log 2)) * (2 : ℝ) + 1) ≤ 1 :=
    Real.rpow_le_one (by norm_num [q]) (by norm_num [q]) (by positivity)
  have hsqrt_lt : Real.sqrt (8 * Real.log 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  calc Real.sqrt (8 * Real.log 2) * 1 * 1 * 1 * 1 * Real.sqrt 1 *
          q ^ ((1 / (2 * Real.log 2)) * 2 + 1)
      = Real.sqrt (8 * Real.log 2) * q ^ ((1 / (2 * Real.log 2)) * 2 + 1) := by
          rw [Real.sqrt_one]; ring
    _ ≤ Real.sqrt (8 * Real.log 2) * 1 := mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
    _ < 729 / 50 := by linarith

/-- **Source Erratum 5 (Supplementary Note 8, Eq. 142, PDF p. 26)**:
Eq. (142) bounds `‖𝒩(𝒩_M(O_tl))‖_∞` by `N_O q min_i(q_M^{w(i)}) ‖ω‖_∞` (using `min` instead of
`max`, i.e. `q_M^{max w}` instead of `q_M^{min w}`). On `n = 2` with `O_tl = X₀ + X₀ X₁`
(`N_O = 2, ‖ω‖_∞ = 1`, weights `1` and `2`) and `q = q_M = 1/2`, Eq. (142)'s RHS is
`2 · (1/2) · min((1/2)¹, (1/2)²) · 1 = 1/4`, whereas `‖𝒩(𝒩_M(O_tl))‖_op ≥ 5/16 > 1/4`
(witnessed on `|++⟩`). -/
theorem erratum_eq142_readout_min_vs_max_weight :
    let q : ℝ := 1 / 2
    let qM : ℝ := 1 / 2
    let w1 : Fin 2 → Fin 4 := singlePauliWord (0 : Fin 2) 1
    let w2 : Fin 2 → Fin 4 := twoPauliWord (0 : Fin 2) 1 1 1
    let O_tl : Matrix (Reg 2) (Reg 2) ℂ := pauliObservable {w1, w2} (fun _ => 1)
    (2 : ℝ) * q * min (qM ^ pauliWeight w1) (qM ^ pauliWeight w2) * (1 : ℝ) <
      ‖tensorPauliChannel (fun _ => q) (fun _ => q) (fun _ => q)
        (tensorPauliChannel (fun _ => qM) (fun _ => qM) (fun _ => qM) O_tl)‖ := by
  intro q qM w1 w2 O_tl
  have hne : w1 ≠ w2 := fun h => by have := congrFun h 1; simp [w1, w2, singlePauliWord, twoPauliWord] at this
  have hwt1 : pauliWeight w1 = 1 := by
    have hf : (Finset.univ.filter fun j : Fin 2 => w1 j ≠ 0) = {0} := by
      ext j; fin_cases j <;> simp [w1, singlePauliWord]
    simp [pauliWeight, hf]
  have hwt2 : pauliWeight w2 = 2 := by
    have hf : (Finset.univ.filter fun j : Fin 2 => w2 j ≠ 0) = Finset.univ := by
      ext j; fin_cases j <;> simp [w2, twoPauliWord]
    simp [pauliWeight, hf]
  have hO : O_tl = pauliWord w1 + pauliWord w2 := by
    simp [O_tl, pauliObservable, Finset.sum_pair hne]
  have hN_add (r : ℝ) (A B : Matrix (Reg 2) (Reg 2) ℂ) :
      tensorPauliChannel (fun _ => r) (fun _ => r) (fun _ => r) (A + B) =
        tensorPauliChannel (fun _ => r) (fun _ => r) (fun _ => r) A +
        tensorPauliChannel (fun _ => r) (fun _ => r) (fun _ => r) B := by
    unfold tensorPauliChannel; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← add_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_add, Matrix.trace_add]; ring
  have hN_smul (r : ℝ) (c : ℂ) (A : Matrix (Reg 2) (Reg 2) ℂ) :
      tensorPauliChannel (fun _ => r) (fun _ => r) (fun _ => r) (c • A) =
        c • tensorPauliChannel (fun _ => r) (fun _ => r) (fun _ => r) A := by
    unfold tensorPauliChannel; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_smul]; congr 1; unfold pauliCoefficient; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  have heig1 (r : ℝ) : pauliChannelEigenvalue (fun _ => r) (fun _ => r) (fun _ => r) w1 = r := by
    unfold pauliChannelEigenvalue pauliSiteRate; rw [Fin.prod_univ_two]; simp [w1, singlePauliWord]
  have heig2 (r : ℝ) : pauliChannelEigenvalue (fun _ => r) (fun _ => r) (fun _ => r) w2 = r * r := by
    unfold pauliChannelEigenvalue pauliSiteRate; rw [Fin.prod_univ_two]; simp [w2, twoPauliWord]
  set M : Matrix (Reg 2) (Reg 2) ℂ :=
    tensorPauliChannel (fun _ => q) (fun _ => q) (fun _ => q)
      (tensorPauliChannel (fun _ => qM) (fun _ => qM) (fun _ => qM) O_tl)
  have hM : M = (1 / 4 : ℂ) • pauliWord w1 + (1 / 16 : ℂ) • pauliWord w2 := by
    dsimp only [M]
    rw [hO, hN_add, suppLemma4_tensorPauliChannel_pauliWord, suppLemma4_tensorPauliChannel_pauliWord,
      heig1, heig2, hN_add, hN_smul, hN_smul, suppLemma4_tensorPauliChannel_pauliWord,
      suppLemma4_tensorPauliChannel_pauliWord, heig1, heig2, smul_smul, smul_smul]
    norm_num [q, qM]
  -- Evaluate M on the unit vector |++⟩ = (1/2, 1/2, 1/2, 1/2)
  let v : EuclideanSpace ℂ (Reg 2) := WithLp.toLp 2 (fun _ : Reg 2 => (1 / 2 : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcard : Fintype.card (Reg 2) = 4 := by simp [Reg]
      simp [v, hcard]; norm_num
    nlinarith [norm_nonneg v]
  have hMv : Matrix.toEuclideanLin M v = (5 / 16 : ℂ) • v := by
    ext x
    change (M *ᵥ v.ofLp) x = (5 / 16 : ℂ) * (1 / 2 : ℂ)
    rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hpw_ones (u : Fin 2 → Fin 4) (hu : ∀ j, u j = 0 ∨ u j = 1) :
        ∑ y : Reg 2, pauliWord u x y * (1 / 2 : ℂ) = 1 / 2 := by
      rw [← Finset.sum_mul]
      have hsum1 : ∑ y : Reg 2, pauliWord u x y = 1 := by
        unfold pauliWord
        rw [← Fintype.prod_sum (fun j b => pauliBool (u j) (x j) b)]
        refine Finset.prod_eq_one fun j _ => ?_
        rcases hu j with hj | hj <;> rw [hj] <;> cases x j <;>
          simp [pauliBool, PauliX, permMatrix]
      rw [hsum1, one_mul]
    have h1 := hpw_ones w1 (fun j => by fin_cases j <;> simp [w1, singlePauliWord])
    have h2 := hpw_ones w2 (fun j => by fin_cases j <;> simp [w2, twoPauliWord])
    change (1 / 4 : ℂ) * (∑ y : Reg 2, pauliWord w1 x y * (1 / 2 : ℂ)) +
        (1 / 16 : ℂ) * (∑ y : Reg 2, pauliWord w2 x y * (1 / 2 : ℂ)) = _
    rw [h1, h2]; ring
  have hop_ge : (5 / 16 : ℝ) ≤ ‖M‖ := by
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap v
    have hnormM : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ = ‖M‖ := by
      rw [Matrix.l2_opNorm_def]; rfl
    rw [hnormM, hv_norm, mul_one] at hle
    have hnorm_Mv : ‖Matrix.toEuclideanLin M v‖ = 5 / 16 := by
      rw [hMv, norm_smul, hv_norm, mul_one]; norm_num
    simpa [hnorm_Mv] using hle
  rw [hwt1, hwt2]
  have hrhs : (2 : ℝ) * q * min (qM ^ 1) (qM ^ 2) * 1 = 1 / 4 := by norm_num [q, qM]
  rw [hrhs]
  linarith [hop_ge]

end QatlibQuantumMachineLearning.Papers.NoisePlateau20
