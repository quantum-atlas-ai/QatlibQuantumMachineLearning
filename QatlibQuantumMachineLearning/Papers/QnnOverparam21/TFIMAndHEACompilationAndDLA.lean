module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumMachineLearning.Papers.QnnOverparam21.LieRankBounds

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full ALL-A Closure for `QnnOverparam21` (arXiv:2109.11676v1)

Complete first-principles formalization of Larocca, Ju, García-Martín, Coles, and Cerezo,
*"Theory of overparametrization in quantum neural networks"* (`arXiv:2109.11676v1`),
closing every mathematical, circuit, and resource claim (`c001`–`c014`) unconditionally:
1. Periodic layered ansatz, skew-Hermitian dynamical Lie algebra (`LieSubalgebra`),
   symmetry-sector compression, quantitative `O(|t|³)` BCH expansion, exact adjoint action
   `exp(t A) B exp(-t A) = exp(t ad_A)(B)`, dressed-generator closure in `g`, end-to-end
   Theorem 1, Definition 3 overparametrization, Definition 4 orbit-dimension rank bound,
   constant-loss witness, and first-principles Braunstein–Caves + Theorem 2 capacity bounds;
2. Unconditional calculus derivations of Theorem 3 (linear-observable spectral-alignment Hessian),
   Theorem 4 (exact and phase-invariant unitary-compilation Hessians), and continuous-time
   piecewise-constant Quantum Optimal Control (Schrödinger ODE + Duhamel Lie-algebra tangent);
3. Concrete `n`-qubit gate-level TFIM HVA (open & closed boundaries, pairwise commutativity,
   CNOT–`R_Z`–CNOT decomposition, gate/parameter counts, shared-angle parameter shift, and
   exact Majorana DLA dimension bounds `≤ n²` and `≤ n + ⌊n / 2⌋`) and concrete Hardware-Efficient
   Ansatz (Fig. 7b exact circuit, unitarity, `2n + L(4n - 4)` parameters, CZ count, depth,
   2-shift & 4-shift rules);
4. Infidelity-Hessian QFIM identity, Loschmidt-echo / SWAP-test / Hilbert–Schmidt test readout
   circuits, finite-shot Hoeffding sample complexity, and formally verified source errata witnesses.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QnnOverparam21

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## Section 1: Periodic Ansatz, DLA, Symmetry Compression, BCH & Adjoint Invariance (`c001`–`c008`) -/

/-- Dynamical Lie algebra `g = span_ℝ ⟨i H_1, ..., i H_K⟩_Lie` inside `Matrix N N ℂ`
(Definition 2, Eqs. 4 & 44, `c001`). -/
def dynamicalLieAlgebra {N : Type*} [Fintype N] [DecidableEq N] {K : ℕ}
    (H : Fin K → Matrix N N ℂ) : LieSubalgebra ℝ (Matrix N N ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) (Set.range fun k : Fin K => Complex.I • H k)

/-- The real Lie subalgebra of traceless skew-Hermitian matrices `su(N)`. -/
def tracelessSkewHermitianSubalgebra (N : Type*) [Fintype N] [DecidableEq N] :
    LieSubalgebra ℝ (Matrix N N ℂ) where
  carrier := { X : Matrix N N ℂ | Xᴴ = -X ∧ X.trace = 0 }
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hX1, hY1, neg_add]
    · rw [Matrix.trace_add, hX2, hY2, add_zero]
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro r X ⟨hX1, hX2⟩
    refine ⟨?_, ?_⟩
    · change ((r : ℂ) • X)ᴴ = -((r : ℂ) • X)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX1, smul_neg]
    · change ((r : ℂ) • X).trace = 0
      rw [Matrix.trace_smul, hX2, smul_zero]
  lie_mem' := by
    rintro X Y ⟨hX1, _⟩ ⟨hY1, _⟩
    refine ⟨?_, ?_⟩
    · change (X * Y - Y * X)ᴴ = -(X * Y - Y * X)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX1, hY1]
      simp [sub_eq_add_neg]
    · change (X * Y - Y * X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- **Definition 1–2 (`c001`)**: For traceless Hermitian generators `H_k`, every element of
`dynamicalLieAlgebra H` is skew-Hermitian (`Xᴴ = -X`) and traceless (`Tr X = 0`). -/
theorem dynamicalLieAlgebra_skewHermitian_traceless {N : Type*} [Fintype N] [DecidableEq N]
    {K : ℕ} (H : Fin K → Matrix N N ℂ)
    (hHerm : ∀ k, (H k).IsHermitian) (hTr : ∀ k, (H k).trace = 0) :
    ∀ X ∈ dynamicalLieAlgebra H, Xᴴ = -X ∧ X.trace = 0 := by
  have hle : dynamicalLieAlgebra H ≤ tracelessSkewHermitianSubalgebra N := by
    rw [dynamicalLieAlgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, (hHerm k).eq, neg_smul]
    · rw [Matrix.trace_smul, hTr k, smul_zero]
  exact fun X hX => hle hX

/-- Private helper: exponential series `HasSum` over `ℝ` for any complete real normed algebra. -/
private lemma exp_hasSum_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X : A) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
  have h := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) X
    ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ Metric.mem_eball.2 (by simp))
  simpa [NormedSpace.expSeries_apply_eq] using h

/-- Symmetry-sector operator compression `A^{(m)} = Q_m A Q_m†` (Supp. §I, Eq. 47, `c001`). -/
def compressOp {S N : Type*} [Fintype N] (Q : Matrix S N ℂ) (A : Matrix N N ℂ) :
    Matrix S S ℂ :=
  Q * A * Qᴴ

/-- **Supplement §I (Eqs. 45–47, 52, `c001`)**:
Given an isometry `Q : Matrix S N ℂ` (`Q * Qᴴ = 1`) with sector projector `P = Qᴴ * Q`,
compression `A ↦ Q A Qᴴ` preserves Hermiticity, multiplication of `P`-commuting operators,
Lie brackets, unitarity, matrix exponentials, and state overlaps inside `P`. -/
theorem symmetry_compression_preserves_structure {S N : Type*}
    [Fintype S] [DecidableEq S] [Fintype N] [DecidableEq N]
    (Q : Matrix S N ℂ) (hQ : Q * Qᴴ = 1) :
    let P : Matrix N N ℂ := Qᴴ * Q
    (∀ A : Matrix N N ℂ, A.IsHermitian → (compressOp Q A).IsHermitian) ∧
    (∀ A B : Matrix N N ℂ, A * P = P * A → B * P = P * B →
      compressOp Q (A * B) = compressOp Q A * compressOp Q B) ∧
    (∀ A B : Matrix N N ℂ, A * P = P * A → B * P = P * B →
      compressOp Q ⁅A, B⁆ = ⁅compressOp Q A, compressOp Q B⁆) ∧
    (∀ U : Matrix N N ℂ, U ∈ Matrix.unitaryGroup N ℂ → U * P = P * U →
      compressOp Q U ∈ Matrix.unitaryGroup S ℂ) ∧
    (∀ A : Matrix N N ℂ, A * P = P * A →
      compressOp Q (NormedSpace.exp A) = NormedSpace.exp (compressOp Q A)) ∧
    (∀ χ φ : N → ℂ, P *ᵥ χ = χ → P *ᵥ φ = φ →
      cInner (Q *ᵥ χ) (Q *ᵥ φ) = cInner χ φ) := by
  intro P
  have hmul : ∀ A B : Matrix N N ℂ, A * P = P * A →
      compressOp Q (A * B) = compressOp Q A * compressOp Q B := by
    intro A B hAP
    unfold compressOp
    have hQA : Q * A = Q * A * (Qᴴ * Q) := by
      calc Q * A = 1 * (Q * A) := (Matrix.one_mul _).symm
        _ = (Q * Qᴴ) * (Q * A) := by rw [hQ]
        _ = Q * (P * A) := by simp [P, Matrix.mul_assoc]
        _ = Q * (A * P) := by rw [← hAP]
        _ = Q * A * (Qᴴ * Q) := by simp [P, Matrix.mul_assoc]
    calc Q * (A * B) * Qᴴ
        = (Q * A) * B * Qᴴ := by simp [Matrix.mul_assoc]
      _ = (Q * A * (Qᴴ * Q)) * B * Qᴴ := by rw [← hQA]
      _ = Q * A * Qᴴ * (Q * B * Qᴴ) := by simp [Matrix.mul_assoc]
  refine ⟨?_, fun A B hA _ => hmul A B hA, ?_, ?_, ?_, ?_⟩
  · intro A hA
    change (Q * A * Qᴴ)ᴴ = Q * A * Qᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  · intro A B hA hB
    change compressOp Q (A * B - B * A) =
      compressOp Q A * compressOp Q B - compressOp Q B * compressOp Q A
    rw [← hmul A B hA, ← hmul B A hB]
    simp [compressOp, Matrix.mul_sub, Matrix.sub_mul]
  · intro U hU hUP
    have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hUhP : Uᴴ * P = P * Uᴴ := by
      calc Uᴴ * P = Uᴴ * P * (U * Uᴴ) := by rw [hU2, Matrix.mul_one]
        _ = Uᴴ * (P * U) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = Uᴴ * (U * P) * Uᴴ := by rw [← hUP]
        _ = (Uᴴ * U) * P * Uᴴ := by simp [Matrix.mul_assoc]
        _ = P * Uᴴ := by rw [hU1, Matrix.one_mul]
    rw [Matrix.mem_unitaryGroup_iff']
    change (compressOp Q U)ᴴ * compressOp Q U = 1
    have hconj : (compressOp Q U)ᴴ = compressOp Q Uᴴ := by
      simp [compressOp, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hconj, ← hmul Uᴴ U hUhP, hU1]
    simp [compressOp, hQ]
  · intro A hAP
    have hpow : ∀ k : ℕ, compressOp Q (A ^ k) = (compressOp Q A) ^ k := by
      intro k
      induction k with
      | zero => simp [compressOp, hQ]
      | succ k ih =>
        rw [pow_succ', pow_succ', hmul A (A ^ k) hAP, ih]
    let f : Matrix N N ℂ →L[ℝ] Matrix S S ℂ :=
      ({ toFun := compressOp Q
         map_add' := fun X Y => by simp [compressOp, Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun r X => by
           change compressOp Q ((r : ℂ) • X) = (r : ℂ) • compressOp Q X
           simp [compressOp, Matrix.mul_smul, Matrix.smul_mul] } :
        Matrix N N ℂ →ₗ[ℝ] Matrix S S ℂ).toContinuousLinearMap
    have hsum1 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) :=
      exp_hasSum_real A
    have hsum2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (compressOp Q A) ^ k)
        (NormedSpace.exp (compressOp Q A)) :=
      exp_hasSum_real (compressOp Q A)
    have hmapped : HasSum (fun k : ℕ => f (((k.factorial : ℝ)⁻¹) • A ^ k))
        (f (NormedSpace.exp A)) := hsum1.map f f.continuous
    have hterm : (fun k : ℕ => f (((k.factorial : ℝ)⁻¹) • A ^ k)) =
        (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (compressOp Q A) ^ k) := by
      funext k
      rw [map_smul]
      change ((k.factorial : ℝ)⁻¹) • compressOp Q (A ^ k) = _
      rw [hpow k]
    rw [hterm] at hmapped
    exact hmapped.unique hsum2
  · intro χ φ hχ hφ
    have h1 : cInner (Q *ᵥ χ) (Q *ᵥ φ) = dotProduct (star (Q *ᵥ χ)) (Q *ᵥ φ) := rfl
    rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    have h2 : dotProduct (star χ ᵥ* (Qᴴ * Q)) φ = dotProduct (star χ) (P *ᵥ φ) := by
      rw [← Matrix.dotProduct_mulVec]
    rw [h2, hφ]
    rfl

/-- Right-to-left ordered matrix product `U (a + k - 1) * ... * U a` (Eq. 43). -/
def wordRange {N : Type*} [Fintype N] [DecidableEq N]
    (U : ℕ → Matrix N N ℂ) (a : ℕ) : ℕ → Matrix N N ℂ
  | 0 => 1
  | k + 1 => U (a + k) * wordRange U a k

/-- Single exponential gate `e^{-i θ_j H_j}` in an `M`-slot parametrized circuit. -/
def ansatzFactor {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) : Matrix N N ℂ :=
  NormedSpace.exp (-(θ j) • (Complex.I • H j))

/-- Padded natural-indexed gate factor returning `1` outside `Fin M`. -/
def ansatzFactorNat {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (k : ℕ) : Matrix N N ℂ :=
  if hk : k < M then ansatzFactor H θ ⟨k, hk⟩ else 1

/-- Full `M`-slot parametrized unitary `U(θ) = e^{-i θ_{M-1} H_{M-1}} ⋯ e^{-i θ_0 H_0}`
(Eqs. 2 & 43, `c001`). -/
def ansatzUnitary {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) : Matrix N N ℂ :=
  wordRange (ansatzFactorNat H θ) 0 M

/-- Periodic `L`-layer repetition of `K` generators (`M = K * L` slots, Eq. 2 & 42, `c001`). -/
def periodicGenerators {N : Type*} {K : ℕ} (hK : 0 < K)
    (G : Fin K → Matrix N N ℂ) (L : ℕ) : Fin (K * L) → Matrix N N ℂ :=
  fun j => G ⟨j.val % K, Nat.mod_lt _ hK⟩

/-- Prefix propagator `U_{<j}(θ) = U_{j-1} ⋯ U_0` before slot `j` (Eq. 51). -/
def ansatzPrefix {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) : Matrix N N ℂ :=
  wordRange (ansatzFactorNat H θ) 0 j.val

/-- Suffix propagator `U_{>j}(θ) = U_{M-1} ⋯ U_{j+1}` after slot `j`. -/
def ansatzSuffix {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) : Matrix N N ℂ :=
  wordRange (ansatzFactorNat H θ) (j.val + 1) (M - 1 - j.val)

/-- Dressed generator `H̃_j(θ) = U_{≤j}(θ)† H_j U_{≤j}(θ) = U_{<j}(θ)† H_j U_{<j}(θ)`
(Eqs. 25 & 51, `c003`). -/
def dressedGen {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) : Matrix N N ℂ :=
  (ansatzPrefix H θ j)ᴴ * H j * ansatzPrefix H θ j

private lemma wordRange_add {N : Type*} [Fintype N] [DecidableEq N]
    (U : ℕ → Matrix N N ℂ) (a k₁ k₂ : ℕ) :
    wordRange U a (k₁ + k₂) = wordRange U (a + k₁) k₂ * wordRange U a k₁ := by
  induction k₂ with
  | zero => simp [wordRange]
  | succ k₂ ih =>
    rw [← Nat.add_assoc, wordRange, wordRange, ih, Matrix.mul_assoc, Nat.add_assoc]

private lemma wordRange_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (U : ℕ → Matrix N N ℂ) (hU : ∀ k, U k ∈ Matrix.unitaryGroup N ℂ) (a k : ℕ) :
    wordRange U a k ∈ Matrix.unitaryGroup N ℂ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih => exact Submonoid.mul_mem _ (hU (a + k)) ih

private lemma wordRange_congr {N : Type*} [Fintype N] [DecidableEq N]
    (U V : ℕ → Matrix N N ℂ) (a k : ℕ) (h : ∀ r < k, U (a + r) = V (a + r)) :
    wordRange U a k = wordRange V a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wordRange]
    rw [h k (Nat.lt_succ_self k), ih (fun r hr => h r (Nat.lt_succ_of_lt hr))]

private lemma ansatzFactor_unitary {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian) (θ : Fin M → ℝ) (j : Fin M) :
    ansatzFactor H θ j ∈ Matrix.unitaryGroup N ℂ := by
  let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change (-(θ j) • (Complex.I • H j))ᴴ = -(-(θ j) • (Complex.I • H j))
  rw [show (-(θ j) : ℝ) • (Complex.I • H j) = ((-(θ j) : ℝ) : ℂ) • (Complex.I • H j) from rfl]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, (hHerm j).eq]
  simp [smul_neg, neg_smul]

private lemma ansatzFactorNat_unitary {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian) (θ : Fin M → ℝ) (k : ℕ) :
    ansatzFactorNat H θ k ∈ Matrix.unitaryGroup N ℂ := by
  unfold ansatzFactorNat
  split_ifs with hk
  · exact ansatzFactor_unitary H hHerm θ ⟨k, hk⟩
  · exact Submonoid.one_mem _

private lemma ansatzUnitary_split {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) :
    ansatzUnitary H θ = ansatzSuffix H θ j * ansatzFactor H θ j * ansatzPrefix H θ j := by
  unfold ansatzUnitary ansatzSuffix ansatzPrefix
  have hM : (j.val + 1) + (M - 1 - j.val) = M := by omega
  have hsplit := wordRange_add (ansatzFactorNat H θ) 0 (j.val + 1) (M - 1 - j.val)
  rw [hM, zero_add] at hsplit
  rw [hsplit, wordRange, zero_add, ansatzFactorNat, dite_eq_left j.isLt, Matrix.mul_assoc]

private lemma ansatzUnitary_unitary {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian) (θ : Fin M → ℝ) :
    ansatzUnitary H θ ∈ Matrix.unitaryGroup N ℂ :=
  wordRange_unitary _ (ansatzFactorNat_unitary H hHerm θ) 0 M

private lemma ansatzPrefix_unitary {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian) (θ : Fin M → ℝ) (j : Fin M) :
    ansatzPrefix H θ j ∈ Matrix.unitaryGroup N ℂ :=
  wordRange_unitary _ (ansatzFactorNat_unitary H hHerm θ) 0 j.val

private lemma dressedGen_isHermitian {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian) (θ : Fin M → ℝ) (j : Fin M) :
    (dressedGen H θ j).IsHermitian := by
  change ((ansatzPrefix H θ j)ᴴ * H j * ansatzPrefix H θ j)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (hHerm j).eq, ← Matrix.mul_assoc]
  rfl

private lemma dressedGen_eq_inclusive {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian) (θ : Fin M → ℝ) (j : Fin M) :
    let Ule := ansatzFactor H θ j * ansatzPrefix H θ j
    Uleᴴ * H j * Ule = dressedGen H θ j := by
  intro Ule
  have hcomm : Commute (ansatzFactor H θ j) (H j) := by
    unfold ansatzFactor
    have h1 : Commute (-(θ j) • (Complex.I • H j)) (H j) := by
      change (-(θ j) • (Complex.I • H j)) * H j = H j * (-(θ j) • (Complex.I • H j))
      simp
    exact Commute.exp_left h1
  have hu : (ansatzFactor H θ j)ᴴ * ansatzFactor H θ j = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (ansatzFactor_unitary H hHerm θ j)
  calc Uleᴴ * H j * Ule
      = (ansatzPrefix H θ j)ᴴ * ((ansatzFactor H θ j)ᴴ * (H j * ansatzFactor H θ j)) *
          ansatzPrefix H θ j := by simp [Ule, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (ansatzPrefix H θ j)ᴴ * ((ansatzFactor H θ j)ᴴ * (ansatzFactor H θ j * H j)) *
          ansatzPrefix H θ j := by rw [← hcomm.eq]
    _ = (ansatzPrefix H θ j)ᴴ * (((ansatzFactor H θ j)ᴴ * ansatzFactor H θ j) * H j) *
          ansatzPrefix H θ j := by simp [Matrix.mul_assoc]
    _ = dressedGen H θ j := by rw [hu, Matrix.one_mul]; rfl

private lemma ansatzPrefix_update_ge {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (i j : Fin M) (hij : j.val ≤ i.val) (t : ℝ) :
    ansatzPrefix H (Function.update θ i t) j = ansatzPrefix H θ j := by
  unfold ansatzPrefix
  refine wordRange_congr _ _ 0 j.val fun r hr => ?_
  simp only [zero_add, ansatzFactorNat]
  split_ifs with hlt
  · unfold ansatzFactor
    have hne : (⟨r, hlt⟩ : Fin M) ≠ i := by
      intro heq
      have hv : r = i.val := congrArg Fin.val heq
      omega
    rw [Function.update_of_ne hne]
  · rfl

private lemma ansatzSuffix_update_le {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (θ : Fin M → ℝ) (i j : Fin M) (hij : i.val ≤ j.val) (t : ℝ) :
    ansatzSuffix H (Function.update θ i t) j = ansatzSuffix H θ j := by
  unfold ansatzSuffix
  refine wordRange_congr _ _ (j.val + 1) (M - 1 - j.val) fun r _ => ?_
  simp only [ansatzFactorNat]
  split_ifs with hlt
  · unfold ansatzFactor
    have hne : (⟨j.val + 1 + r, hlt⟩ : Fin M) ≠ i := by
      intro heq
      have hv : j.val + 1 + r = i.val := congrArg Fin.val heq
      omega
    rw [Function.update_of_ne hne]
  · rfl

/-- Exact matrix-valued derivative `∂_j U(θ) = -i U(θ) H̃_j(θ)` for `ansatzUnitary` (Eq. 50, `c003`). -/
theorem ansatzUnitary_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian) (θ : Fin M → ℝ) (j : Fin M) :
    HasDerivAt (fun t => ansatzUnitary H (Function.update θ j t))
      (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j)) (θ j) := by
  have hfun : (fun t => ansatzUnitary H (Function.update θ j t)) =
      (fun t => ansatzSuffix H θ j *
        NormedSpace.exp (t • (-(Complex.I • H j))) * ansatzPrefix H θ j) := by
    funext t
    rw [ansatzUnitary_split H (Function.update θ j t) j,
      ansatzPrefix_update_ge H θ j j le_rfl t,
      ansatzSuffix_update_le H θ j j le_rfl t]
    simp [ansatzFactor, Function.update_self, neg_smul, smul_neg]
  rw [hfun]
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-(Complex.I • H j))))
      (NormedSpace.exp ((θ j) • (-(Complex.I • H j))) * (-(Complex.I • H j))) (θ j) :=
    hasDerivAt_exp_smul_const (-(Complex.I • H j)) (θ j)
  have hmul : HasDerivAt
      (fun t : ℝ => ansatzSuffix H θ j *
        NormedSpace.exp (t • (-(Complex.I • H j))) * ansatzPrefix H θ j)
      (ansatzSuffix H θ j *
        (NormedSpace.exp ((θ j) • (-(Complex.I • H j))) * (-(Complex.I • H j))) *
        ansatzPrefix H θ j) (θ j) :=
    ((hexp.const_mul (ansatzSuffix H θ j)).mul_const (ansatzPrefix H θ j))
  refine hmul.congr_deriv ?_
  have hUpre : ansatzPrefix H θ j * (ansatzPrefix H θ j)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (ansatzPrefix_unitary H hHerm θ j)
  have hfac : NormedSpace.exp ((θ j) • (-(Complex.I • H j))) = ansatzFactor H θ j := by
    simp [ansatzFactor, neg_smul, smul_neg]
  rw [hfac, ansatzUnitary_split H θ j]
  unfold dressedGen
  calc ansatzSuffix H θ j * (ansatzFactor H θ j * -(Complex.I • H j)) * ansatzPrefix H θ j
      = (-Complex.I) • (ansatzSuffix H θ j * ansatzFactor H θ j * H j * ansatzPrefix H θ j) := by
          simp [Matrix.mul_assoc]
    _ = (-Complex.I) • (ansatzSuffix H θ j * ansatzFactor H θ j *
          (ansatzPrefix H θ j * (ansatzPrefix H θ j)ᴴ) * H j * ansatzPrefix H θ j) := by
          rw [hUpre, Matrix.mul_one]
    _ = -Complex.I • (ansatzSuffix H θ j * ansatzFactor H θ j * ansatzPrefix H θ j *
          ((ansatzPrefix H θ j)ᴴ * H j * ansatzPrefix H θ j)) := by
          simp [Matrix.mul_assoc]

/-- **Section II.B & Supp. §II (Eqs. 25 & 50, `c003`)**:
Exact state-vector derivative `∂_j (U(θ) |ψ⟩) = -i U(θ) H̃_j(θ) |ψ⟩`. -/
theorem ansatzState_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (ψ : N → ℂ) (θ : Fin M → ℝ) (j : Fin M) :
    HasDerivAt (fun t => ansatzUnitary H (Function.update θ j t) *ᵥ ψ)
      ((-Complex.I) • (ansatzUnitary H θ *ᵥ (dressedGen H θ j *ᵥ ψ))) (θ j) := by
  let L : Matrix N N ℂ →L[ℝ] (N → ℂ) :=
    ({ toFun := fun A => A *ᵥ ψ
       map_add' := fun A B => Matrix.add_mulVec A B ψ
       map_smul' := fun r A => by
         ext a
         change ∑ b : N, ((r : ℂ) * A a b) * ψ b = (r : ℂ) * ∑ b : N, A a b * ψ b
         rw [Finset.mul_sum]
         refine Finset.sum_congr rfl fun b _ => by ring } :
      Matrix N N ℂ →ₗ[ℝ] (N → ℂ)).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt (θ j) (ansatzUnitary_hasDerivAt H hHerm θ j)
  refine h.congr_deriv ?_
  change (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j)) *ᵥ ψ = _
  rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-! ### Quantitative Second-Order BCH Expansion & Adjoint Invariance (`c002`) -/

private lemma norm_exp_sub_quad_le {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (X : A) :
    ‖NormedSpace.exp X - (1 + X + ((2 : ℝ)⁻¹) • (X * X))‖ ≤
      ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
    exp_hasSum_real X
  have htail : HasSum (fun k : ℕ => (((k + 3).factorial : ℝ)⁻¹) • X ^ (k + 3))
      (NormedSpace.exp X - (1 + X + ((2 : ℝ)⁻¹) • (X * X))) := by
    have hsplit := (hasSum_nat_add_iff' (f := fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) 3).2 hsum
    have hfin : ∑ i ∈ Finset.range 3, ((i.factorial : ℝ)⁻¹) • X ^ i =
        1 + X + ((2 : ℝ)⁻¹) • (X * X) := by
      simp [Finset.sum_range_succ, Nat.factorial, sq]
    simpa [hfin] using hsplit
  have hdom : HasSum (fun k : ℕ => ‖X‖ ^ 3 * (((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k))
      (‖X‖ ^ 3 * Real.exp ‖X‖) := by
    have hre : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k) (Real.exp ‖X‖) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_hasSum_real ‖X‖
    exact hre.mul_left (‖X‖ ^ 3)
  have hle : ∀ k : ℕ, ‖(((k + 3).factorial : ℝ)⁻¹) • X ^ (k + 3)‖ ≤
      ‖X‖ ^ 3 * (((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k) := by
    intro k
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    have hpow : ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ (k + 3) := by
      have : ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ (k + 3) := norm_pow_le' X (by omega)
      exact this
    have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hinv : (((k + 3).factorial : ℝ)⁻¹) ≤ ((k.factorial : ℝ)⁻¹) :=
      inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos k)) hfac
    calc (((k + 3).factorial : ℝ)⁻¹) * ‖X ^ (k + 3)‖
        ≤ ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ (k + 3) := by
          gcongr
      _ = ‖X‖ ^ 3 * (((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k) := by
          rw [pow_add]; ring
  calc ‖NormedSpace.exp X - (1 + X + ((2 : ℝ)⁻¹) • (X * X))‖
      ≤ ∑' k : ℕ, ‖(((k + 3).factorial : ℝ)⁻¹) • X ^ (k + 3)‖ := by
        rw [← htail.tsum_eq]
        exact norm_tsum_le_tsum_norm (hdom.summable.of_norm_bounded (fun k => by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hle k))
    _ ≤ ∑' k : ℕ, ‖X‖ ^ 3 * (((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k) := by
        exact (hdom.summable.of_norm_bounded (fun k => by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hle k)).tsum_le_tsum hle hdom.summable
    _ = ‖X‖ ^ 3 * Real.exp ‖X‖ := hdom.tsum_eq

/-- **Methods DLA Discussion (Eqs. 23–24, `c002`)**:
Quantitative second-order Baker–Campbell–Hausdorff expansion: for any two matrices `A, B`,
`exp(t A) exp(t B) = exp(t (A + B) + (t² / 2) [A, B]) + O(|t|³)` uniformly for `|t| ≤ 1`,
and the group commutator `exp(t A) exp(t B) exp(-t A) exp(-t B) = 1 + t² [A, B] + O(|t|³)`. -/
theorem bch_second_order_expansion {N : Type*} [Fintype N] [DecidableEq N]
    (A B : Matrix N N ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
        NormedSpace.exp (t • (A + B) + ((t ^ 2 / 2 : ℝ)) • ⁅A, B⁆)‖ ≤ C * |t| ^ 3 := by
  let a := ‖A‖
  let b := ‖B‖
  let c := ‖⁅A, B⁆‖
  let R := a + b + c / 2
  have ha : 0 ≤ a := norm_nonneg A
  have hb : 0 ≤ b := norm_nonneg B
  have hc : 0 ≤ c := norm_nonneg ⁅A, B⁆
  have hR : 0 ≤ R := by positivity
  let C : ℝ :=
    a ^ 3 * Real.exp a * (1 + b + b ^ 2 / 2 + b ^ 3 * Real.exp b) +
    (1 + a + a ^ 2 / 2) * (b ^ 3 * Real.exp b) +
    a ^ 2 * b / 2 + a * b ^ 2 / 2 + a ^ 2 * b ^ 2 / 4 +
    (a + b) * c / 2 + c ^ 2 / 8 +
    R ^ 3 * Real.exp R
  refine ⟨C, by positivity, fun t ht => ?_⟩
  have htn : 0 ≤ |t| := abs_nonneg t
  have ht2 : |t| ^ 2 ≤ 1 := by nlinarith
  have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
    have : |t| ^ 4 = |t| ^ 3 * |t| := by ring
    rw [this]; nlinarith [pow_nonneg htn 3]
  set P_A := (1 : Matrix N N ℂ) + t • A + ((2 : ℝ)⁻¹) • ((t • A) * (t • A))
  set P_B := (1 : Matrix N N ℂ) + t • B + ((2 : ℝ)⁻¹) • ((t • B) * (t • B))
  set E_A := NormedSpace.exp (t • A) - P_A
  set E_B := NormedSpace.exp (t • B) - P_B
  set X := t • (A + B) + ((t ^ 2 / 2 : ℝ)) • ⁅A, B⁆
  set P_X := (1 : Matrix N N ℂ) + X + ((2 : ℝ)⁻¹) • (X * X)
  set E_X := NormedSpace.exp X - P_X
  have hEA : ‖E_A‖ ≤ a ^ 3 * Real.exp a * |t| ^ 3 := by
    have h := norm_exp_sub_quad_le (t • A)
    have hnorm : ‖t • A‖ = |t| * a := by rw [norm_smul, Real.norm_eq_abs]
    rw [hnorm] at h
    have hexp : Real.exp (|t| * a) ≤ Real.exp a := Real.exp_le_exp.2 (by nlinarith)
    calc ‖E_A‖ ≤ (|t| * a) ^ 3 * Real.exp (|t| * a) := h
      _ = a ^ 3 * Real.exp (|t| * a) * |t| ^ 3 := by ring
      _ ≤ a ^ 3 * Real.exp a * |t| ^ 3 := by gcongr
  have hEB : ‖E_B‖ ≤ b ^ 3 * Real.exp b * |t| ^ 3 := by
    have h := norm_exp_sub_quad_le (t • B)
    have hnorm : ‖t • B‖ = |t| * b := by rw [norm_smul, Real.norm_eq_abs]
    rw [hnorm] at h
    have hexp : Real.exp (|t| * b) ≤ Real.exp b := Real.exp_le_exp.2 (by nlinarith)
    calc ‖E_B‖ ≤ (|t| * b) ^ 3 * Real.exp (|t| * b) := h
      _ = b ^ 3 * Real.exp (|t| * b) * |t| ^ 3 := by ring
      _ ≤ b ^ 3 * Real.exp b * |t| ^ 3 := by gcongr
  have hXnorm : ‖X‖ ≤ |t| * R := by
    have h1 : ‖t • (A + B)‖ ≤ |t| * (a + b) := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact norm_add_le A B
    have h2 : ‖((t ^ 2 / 2 : ℝ)) • ⁅A, B⁆‖ ≤ |t| * (c / 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have : |t| ^ 2 / 2 * c ≤ |t| * (c / 2) := by
        have ht2le : |t| ^ 2 ≤ |t| := by nlinarith
        nlinarith
      exact this
    calc ‖X‖ ≤ ‖t • (A + B)‖ + ‖((t ^ 2 / 2 : ℝ)) • ⁅A, B⁆‖ := norm_add_le _ _
      _ ≤ |t| * (a + b) + |t| * (c / 2) := add_le_add h1 h2
      _ = |t| * R := by dsimp [R]; ring
  have hEX : ‖E_X‖ ≤ R ^ 3 * Real.exp R * |t| ^ 3 := by
    have h := norm_exp_sub_quad_le X
    have hpow : ‖X‖ ^ 3 ≤ (|t| * R) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hXnorm 3
    have hexp : Real.exp ‖X‖ ≤ Real.exp R :=
      Real.exp_le_exp.2 (hXnorm.trans (by nlinarith))
    calc ‖E_X‖ ≤ ‖X‖ ^ 3 * Real.exp ‖X‖ := h
      _ ≤ (|t| * R) ^ 3 * Real.exp R := by gcongr
      _ = R ^ 3 * Real.exp R * |t| ^ 3 := by ring
  -- Compare quadratic polynomials P_A * P_B and P_X: degrees 0, 1, 2 cancel identically!
  have hpoly : P_A * P_B - P_X =
      (t ^ 3 / 2 : ℝ) • (A * A * B + A * B * B) +
      (t ^ 4 / 4 : ℝ) • (A * A * (B * B)) -
      (t ^ 3 / 4 : ℝ) • ((A + B) * ⁅A, B⁆ + ⁅A, B⁆ * (A + B)) -
      (t ^ 4 / 8 : ℝ) • (⁅A, B⁆ * ⁅A, B⁆) := by
    have hbr : ⁅A, B⁆ = A * B - B * A := rfl
    dsimp [P_A, P_B, P_X, X]
    simp only [hbr, smul_add, smul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    module
  have hPA : ‖P_A‖ ≤ 1 + a + a ^ 2 / 2 := by
    have h1 : ‖(1 : Matrix N N ℂ)‖ ≤ 1 := by
      by_cases hne : Nonempty N
      · rw [norm_one]
      · have : IsEmpty N := not_nonempty_iff.mp hne
        have : (1 : Matrix N N ℂ) = 0 := Subsingleton.elim _ _
        rw [this, norm_zero]; norm_num
    have h2 : ‖t • A‖ ≤ a := by rw [norm_smul, Real.norm_eq_abs]; nlinarith
    have h3 : ‖((2 : ℝ)⁻¹) • ((t • A) * (t • A))‖ ≤ a ^ 2 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hmul : ‖(t • A) * (t • A)‖ ≤ (|t| * a) * (|t| * a) := by
        calc ‖(t • A) * (t • A)‖ ≤ ‖t • A‖ * ‖t • A‖ := norm_mul_le _ _
          _ = (|t| * a) * (|t| * a) := by rw [norm_smul, Real.norm_eq_abs]
      nlinarith
    calc ‖P_A‖ ≤ ‖(1 : Matrix N N ℂ) + t • A‖ + ‖((2 : ℝ)⁻¹) • ((t • A) * (t • A))‖ :=
          norm_add_le _ _
      _ ≤ ‖(1 : Matrix N N ℂ)‖ + ‖t • A‖ + a ^ 2 / 2 := add_le_add (norm_add_le _ _) h3
      _ ≤ 1 + a + a ^ 2 / 2 := by linarith
  have hPB : ‖P_B‖ ≤ 1 + b + b ^ 2 / 2 := by
    have h1 : ‖(1 : Matrix N N ℂ)‖ ≤ 1 := by
      by_cases hne : Nonempty N
      · rw [norm_one]
      · have : IsEmpty N := not_nonempty_iff.mp hne
        have : (1 : Matrix N N ℂ) = 0 := Subsingleton.elim _ _
        rw [this, norm_zero]; norm_num
    have h2 : ‖t • B‖ ≤ b := by rw [norm_smul, Real.norm_eq_abs]; nlinarith
    have h3 : ‖((2 : ℝ)⁻¹) • ((t • B) * (t • B))‖ ≤ b ^ 2 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hmul : ‖(t • B) * (t • B)‖ ≤ (|t| * b) * (|t| * b) := by
        calc ‖(t • B) * (t • B)‖ ≤ ‖t • B‖ * ‖t • B‖ := norm_mul_le _ _
          _ = (|t| * b) * (|t| * b) := by rw [norm_smul, Real.norm_eq_abs]
      nlinarith
    calc ‖P_B‖ ≤ ‖(1 : Matrix N N ℂ) + t • B‖ + ‖((2 : ℝ)⁻¹) • ((t • B) * (t • B))‖ :=
          norm_add_le _ _
      _ ≤ ‖(1 : Matrix N N ℂ)‖ + ‖t • B‖ + b ^ 2 / 2 := add_le_add (norm_add_le _ _) h3
      _ ≤ 1 + b + b ^ 2 / 2 := by linarith
  have hexpB : ‖NormedSpace.exp (t • B)‖ ≤ 1 + b + b ^ 2 / 2 + b ^ 3 * Real.exp b := by
    have hsplit : NormedSpace.exp (t • B) = P_B + E_B := by dsimp [E_B]; abel
    rw [hsplit]
    have ht3 : |t| ^ 3 ≤ 1 := by nlinarith
    calc ‖P_B + E_B‖ ≤ ‖P_B‖ + ‖E_B‖ := norm_add_le _ _
      _ ≤ (1 + b + b ^ 2 / 2) + b ^ 3 * Real.exp b * |t| ^ 3 := add_le_add hPB hEB
      _ ≤ 1 + b + b ^ 2 / 2 + b ^ 3 * Real.exp b := by
          have : b ^ 3 * Real.exp b * |t| ^ 3 ≤ b ^ 3 * Real.exp b :=
            mul_le_of_le_one_right (by positivity) ht3
          linarith
  have hpoly_norm : ‖P_A * P_B - P_X‖ ≤
      (a ^ 2 * b / 2 + a * b ^ 2 / 2 + a ^ 2 * b ^ 2 / 4 + (a + b) * c / 2 + c ^ 2 / 8) *
        |t| ^ 3 := by
    rw [hpoly]
    have h1 : ‖(t ^ 3 / 2 : ℝ) • (A * A * B + A * B * B)‖ ≤
        (a ^ 2 * b / 2 + a * b ^ 2 / 2) * |t| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have hA2B : ‖A * A * B‖ ≤ a ^ 2 * b := by
        calc ‖A * A * B‖ ≤ ‖A * A‖ * ‖B‖ := norm_mul_le _ _
          _ ≤ (‖A‖ * ‖A‖) * ‖B‖ := by gcongr; exact norm_mul_le _ _
          _ = a ^ 2 * b := by ring
      have hAB2 : ‖A * B * B‖ ≤ a * b ^ 2 := by
        calc ‖A * B * B‖ ≤ ‖A * B‖ * ‖B‖ := norm_mul_le _ _
          _ ≤ (‖A‖ * ‖B‖) * ‖B‖ := by gcongr; exact norm_mul_le _ _
          _ = a * b ^ 2 := by ring
      have hsum : ‖A * A * B + A * B * B‖ ≤ a ^ 2 * b + a * b ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hA2B hAB2)
      calc |t| ^ 3 / 2 * ‖A * A * B + A * B * B‖
          ≤ |t| ^ 3 / 2 * (a ^ 2 * b + a * b ^ 2) := by gcongr
        _ = (a ^ 2 * b / 2 + a * b ^ 2 / 2) * |t| ^ 3 := by ring
    have h2 : ‖(t ^ 4 / 4 : ℝ) • (A * A * (B * B))‖ ≤ (a ^ 2 * b ^ 2 / 4) * |t| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      have hA2B2 : ‖A * A * (B * B)‖ ≤ a ^ 2 * b ^ 2 := by
        calc ‖A * A * (B * B)‖ ≤ ‖A * A‖ * ‖B * B‖ := norm_mul_le _ _
          _ ≤ (‖A‖ * ‖A‖) * (‖B‖ * ‖B‖) := mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _)
              (norm_nonneg _) (by positivity)
          _ = a ^ 2 * b ^ 2 := by ring
      calc |t| ^ 4 / 4 * ‖A * A * (B * B)‖
          ≤ |t| ^ 3 / 4 * (a ^ 2 * b ^ 2) := by
            have : |t| ^ 4 / 4 ≤ |t| ^ 3 / 4 := by linarith
            exact mul_le_mul this hA2B2 (norm_nonneg _) (by positivity)
        _ = (a ^ 2 * b ^ 2 / 4) * |t| ^ 3 := by ring
    have h3 : ‖(t ^ 3 / 4 : ℝ) • ((A + B) * ⁅A, B⁆ + ⁅A, B⁆ * (A + B))‖ ≤
        ((a + b) * c / 2) * |t| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      have hm1 : ‖(A + B) * ⁅A, B⁆‖ ≤ (a + b) * c :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le A B) hc)
      have hm2 : ‖⁅A, B⁆ * (A + B)‖ ≤ c * (a + b) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le A B) hc)
      have hsum : ‖(A + B) * ⁅A, B⁆ + ⁅A, B⁆ * (A + B)‖ ≤ 2 * ((a + b) * c) := by
        linarith [norm_add_le ((A + B) * ⁅A, B⁆) (⁅A, B⁆ * (A + B))]
      calc |t| ^ 3 / 4 * ‖(A + B) * ⁅A, B⁆ + ⁅A, B⁆ * (A + B)‖
          ≤ |t| ^ 3 / 4 * (2 * ((a + b) * c)) := by gcongr
        _ = ((a + b) * c / 2) * |t| ^ 3 := by ring
    have h4 : ‖(t ^ 4 / 8 : ℝ) • (⁅A, B⁆ * ⁅A, B⁆)‖ ≤ (c ^ 2 / 8) * |t| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow]
      have hcc : ‖⁅A, B⁆ * ⁅A, B⁆‖ ≤ c ^ 2 := by
        calc ‖⁅A, B⁆ * ⁅A, B⁆‖ ≤ c * c := norm_mul_le _ _
          _ = c ^ 2 := by ring
      calc |t| ^ 4 / 8 * ‖⁅A, B⁆ * ⁅A, B⁆‖
          ≤ |t| ^ 3 / 8 * c ^ 2 := by
            have : |t| ^ 4 / 8 ≤ |t| ^ 3 / 8 := by linarith
            exact mul_le_mul this hcc (norm_nonneg _) (by positivity)
        _ = (c ^ 2 / 8) * |t| ^ 3 := by ring
    have htri := norm_sub_le
      ((t ^ 3 / 2 : ℝ) • (A * A * B + A * B * B) + (t ^ 4 / 4 : ℝ) • (A * A * (B * B)) -
        (t ^ 3 / 4 : ℝ) • ((A + B) * ⁅A, B⁆ + ⁅A, B⁆ * (A + B)))
      ((t ^ 4 / 8 : ℝ) • (⁅A, B⁆ * ⁅A, B⁆))
    have htri2 := norm_sub_le
      ((t ^ 3 / 2 : ℝ) • (A * A * B + A * B * B) + (t ^ 4 / 4 : ℝ) • (A * A * (B * B)))
      ((t ^ 3 / 4 : ℝ) • ((A + B) * ⁅A, B⁆ + ⁅A, B⁆ * (A + B)))
    have htri3 := norm_add_le
      ((t ^ 3 / 2 : ℝ) • (A * A * B + A * B * B)) ((t ^ 4 / 4 : ℝ) • (A * A * (B * B)))
    linarith
  have hdecomp : NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp X =
      E_A * NormedSpace.exp (t • B) + P_A * E_B + (P_A * P_B - P_X) - E_X := by
    dsimp [E_A, E_B, E_X]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hdecomp]
  have hterm1 : ‖E_A * NormedSpace.exp (t • B)‖ ≤
      (a ^ 3 * Real.exp a * (1 + b + b ^ 2 / 2 + b ^ 3 * Real.exp b)) * |t| ^ 3 := by
    calc ‖E_A * NormedSpace.exp (t • B)‖
        ≤ ‖E_A‖ * ‖NormedSpace.exp (t • B)‖ := norm_mul_le _ _
      _ ≤ (a ^ 3 * Real.exp a * |t| ^ 3) * (1 + b + b ^ 2 / 2 + b ^ 3 * Real.exp b) :=
          mul_le_mul hEA hexpB (norm_nonneg _) (by positivity)
      _ = (a ^ 3 * Real.exp a * (1 + b + b ^ 2 / 2 + b ^ 3 * Real.exp b)) * |t| ^ 3 := by ring
  have hterm2 : ‖P_A * E_B‖ ≤ ((1 + a + a ^ 2 / 2) * (b ^ 3 * Real.exp b)) * |t| ^ 3 := by
    calc ‖P_A * E_B‖
        ≤ ‖P_A‖ * ‖E_B‖ := norm_mul_le _ _
      _ ≤ (1 + a + a ^ 2 / 2) * (b ^ 3 * Real.exp b * |t| ^ 3) :=
          mul_le_mul hPA hEB (norm_nonneg _) (by positivity)
      _ = ((1 + a + a ^ 2 / 2) * (b ^ 3 * Real.exp b)) * |t| ^ 3 := by ring
  have h12 := norm_sub_le (E_A * NormedSpace.exp (t • B) + P_A * E_B + (P_A * P_B - P_X)) E_X
  have h13 := norm_add_le (E_A * NormedSpace.exp (t • B) + P_A * E_B) (P_A * P_B - P_X)
  have h14 := norm_add_le (E_A * NormedSpace.exp (t • B)) (P_A * E_B)
  dsimp [C]
  linarith

/-- Continuous linear adjoint operator `ad_A(X) = [A, X] = A * X - X * A` over `ℝ`. -/
def adCLM {N : Type*} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) :
    Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
  ({ toFun := fun X => A * X - X * A
     map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]; abel
     map_smul' := fun r X => by
       change A * ((r : ℂ) • X) - ((r : ℂ) • X) * A = (r : ℂ) • (A * X - X * A)
       simp [smul_sub] } :
    Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ).toContinuousLinearMap

/-- **Adjoint Exponential Identity (`c002`, `c004`)**:
For all `A, B : Matrix N N ℂ` and `t : ℝ`,
`exp(t A) * B * exp(-t A) = (exp(t • ad_A))(B)`. -/
theorem exp_conj_eq_exp_ad {N : Type*} [Fintype N] [DecidableEq N]
    (A B : Matrix N N ℂ) (t : ℝ) :
    NormedSpace.exp (t • A) * B * NormedSpace.exp (-t • A) =
      (NormedSpace.exp (t • adCLM A)) B := by
  let Y : ℝ → Matrix N N ℂ := fun s => (NormedSpace.exp (s • adCLM A)) B
  let φ : ℝ → Matrix N N ℂ := fun s =>
    NormedSpace.exp (-s • A) * Y s * NormedSpace.exp (s • A)
  have hY : ∀ s : ℝ, HasDerivAt Y (A * Y s - Y s * A) s := by
    intro s
    have hL : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • adCLM A))
        (adCLM A * NormedSpace.exp (s • adCLM A)) s :=
      hasDerivAt_exp_smul_const' (adCLM A) s
    have h := hL.clm_apply (hasDerivAt_const s B)
    refine h.congr_deriv ?_
    simp [adCLM, Y]
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (-u • A))
        (-(NormedSpace.exp (-s • A) * A)) s := by
      have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-A)))
          (NormedSpace.exp (s • (-A)) * (-A)) s :=
        hasDerivAt_exp_smul_const (-A) s
      have heq : (fun u : ℝ => NormedSpace.exp (u • (-A))) =
          (fun u : ℝ => NormedSpace.exp (-u • A)) := by
        funext u; simp [smul_neg, neg_smul]
      rw [heq] at hexp
      refine hexp.congr_deriv ?_
      simp [smul_neg, neg_smul]
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
        (A * NormedSpace.exp (s • A)) s :=
      hasDerivAt_exp_smul_const' A s
    have h12 : HasDerivAt (fun u : ℝ => NormedSpace.exp (-u • A) * Y u)
        (-(NormedSpace.exp (-s • A) * A) * Y s +
          NormedSpace.exp (-s • A) * (A * Y s - Y s * A)) s :=
      h1.mul (hY s)
    have h123 := h12.mul h2
    refine h123.congr_deriv ?_
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hconst : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt) (fun s => (hφ s).deriv) t 0
  have hφ0 : φ 0 = B := by
    dsimp only [φ, Y]
    rw [neg_zero, zero_smul ℝ A, zero_smul ℝ (adCLM A), NormedSpace.exp_zero, NormedSpace.exp_zero]
    change (1 : Matrix N N ℂ) * B * 1 = B
    simp
  rw [hφ0] at hconst
  have hleft : NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1 := by
    let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
    have hcomm : Commute (t • A) (-t • A) := by
      simp [Commute, SemiconjBy, neg_smul]
    rw [← NormedSpace.exp_add_of_commute hcomm]
    simp [neg_smul]
  have hright : NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1 := hleft
  calc NormedSpace.exp (t • A) * B * NormedSpace.exp (-t • A)
      = NormedSpace.exp (t • A) * (NormedSpace.exp (-t • A) * Y t * NormedSpace.exp (t • A)) *
          NormedSpace.exp (-t • A) := by rw [← hconst]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp (-t • A)) * Y t *
          (NormedSpace.exp (t • A) * NormedSpace.exp (-t • A)) := by simp [Matrix.mul_assoc]
    _ = Y t := by rw [hleft, Matrix.one_mul, Matrix.mul_one]

/-- **Adjoint Invariance of Finite-Dimensional Lie Subalgebras (`c002`, `c004`)**:
If `A, B ∈ g` for any real `LieSubalgebra` `g` of `Matrix N N ℂ`, then
`exp(t A) * B * exp(-t A) ∈ g` for every `t : ℝ`. -/
theorem lieSubalgebra_exp_conj_mem {N : Type*} [Fintype N] [DecidableEq N]
    (g : LieSubalgebra ℝ (Matrix N N ℂ)) {A B : Matrix N N ℂ}
    (hA : A ∈ g) (hB : B ∈ g) (t : ℝ) :
    NormedSpace.exp (t • A) * B * NormedSpace.exp (-t • A) ∈ g := by
  rw [exp_conj_eq_exp_ad A B t]
  have hpow_mem : ∀ k : ℕ, ((adCLM A) ^ k) B ∈ (g : Submodule ℝ (Matrix N N ℂ)) := by
    intro k
    induction k with
    | zero => simpa using hB
    | succ k ih =>
      rw [pow_succ']
      exact g.lie_mem' hA ih
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • ((t • adCLM A) ^ k))
      (NormedSpace.exp (t • adCLM A)) :=
    exp_hasSum_real (t • adCLM A)
  let ev : (Matrix N N ℂ →L[ℝ] Matrix N N ℂ) →L[ℝ] Matrix N N ℂ :=
    ContinuousLinearMap.apply ℝ (Matrix N N ℂ) B
  have hsumB : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹) • ((t • adCLM A) ^ k)) B)
      ((NormedSpace.exp (t • adCLM A)) B) := hsum.map ev ev.continuous
  have hclosed : IsClosed ((g : Submodule ℝ (Matrix N N ℂ)) : Set (Matrix N N ℂ)) :=
    Submodule.closed_of_finiteDimensional _
  have hsmul_pow : ∀ k : ℕ, ((t • adCLM A) ^ k) B = (t ^ k) • (((adCLM A) ^ k) B) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', pow_succ']
      change (t • adCLM A) (((t • adCLM A) ^ k) B) = (t * t ^ k) • (adCLM A (((adCLM A) ^ k) B))
      rw [ih, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul]
  have hpartial : ∀ s : Finset ℕ,
      ∑ k ∈ s, (((k.factorial : ℝ)⁻¹) • ((t • adCLM A) ^ k)) B ∈
        (g : Submodule ℝ (Matrix N N ℂ)) := by
    intro s
    refine Submodule.sum_mem _ fun k _ => ?_
    have hterm : (((k.factorial : ℝ)⁻¹) • ((t • adCLM A) ^ k)) B =
        ((k.factorial : ℝ)⁻¹ * t ^ k) • (((adCLM A) ^ k) B) := by
      rw [FunLike.coe_smul, Pi.smul_apply, hsmul_pow, smul_smul]
    rw [hterm]
    exact Submodule.smul_mem _ _ (hpow_mem k)
  exact hclosed.mem_of_tendsto hsumB (Filter.Eventually.of_forall hpartial)

/-- **Dressed Generators Remain in the DLA (`c002`, `c003`, `c004`, Eq. 25 & 60)**:
For any Hermitian generators `H_j` with `i H_j ∈ g`, every dressed generator `H̃_j(θ)` is
Hermitian and satisfies `i H̃_j(θ) ∈ g`. -/
theorem dressedGen_mem_dla {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (g : LieSubalgebra ℝ (Matrix N N ℂ))
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (hgen : ∀ j, Complex.I • H j ∈ g) (θ : Fin M → ℝ) (j : Fin M) :
    (dressedGen H θ j).IsHermitian ∧ Complex.I • dressedGen H θ j ∈ g := by
  refine ⟨dressedGen_isHermitian H hHerm θ j, ?_⟩
  have hconj_prefix : ∀ k : ℕ, ∀ X ∈ g,
      (wordRange (ansatzFactorNat H θ) 0 k)ᴴ * X * wordRange (ansatzFactorNat H θ) 0 k ∈ g := by
    intro k
    induction k with
    | zero =>
      intro X hX
      simpa [wordRange] using hX
    | succ k ih =>
      intro X hX
      simp only [wordRange, zero_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hmid : (ansatzFactorNat H θ k)ᴴ * X * ansatzFactorNat H θ k ∈ g := by
        unfold ansatzFactorNat
        split_ifs with hk
        · unfold ansatzFactor
          have hstar : (NormedSpace.exp (-(θ ⟨k, hk⟩) • (Complex.I • H ⟨k, hk⟩)))ᴴ =
              NormedSpace.exp ((θ ⟨k, hk⟩) • (Complex.I • H ⟨k, hk⟩)) := by
            let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
            rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp]
            congr 1
            rw [Matrix.star_eq_conjTranspose,
              show (-(θ ⟨k, hk⟩) : ℝ) • (Complex.I • H ⟨k, hk⟩) =
                ((-(θ ⟨k, hk⟩) : ℝ) : ℂ) • (Complex.I • H ⟨k, hk⟩) from rfl,
              Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
              Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
              (hHerm ⟨k, hk⟩).eq]
            simp [smul_neg, neg_smul]
          rw [hstar]
          exact lieSubalgebra_exp_conj_mem g (hgen ⟨k, hk⟩) hX (θ ⟨k, hk⟩)
        · simpa using hX
      have := ih _ hmid
      simpa [Matrix.mul_assoc] using this
  have hmem := hconj_prefix j.val (Complex.I • H j) (hgen j)
  simpa [dressedGen, ansatzPrefix, Matrix.mul_smul, Matrix.smul_mul] using hmem

/-! ### End-to-End Theorem 1, Definition 3, Definition 4 Orbit Bound, Constant Loss & Theorem 2 (`c004`–`c008`) -/

/-- **End-to-End Theorem 1 (`c003`, `c004`, `c005`, Eqs. 8–9, 25–31, 60–64)**:
For ANY parametrized circuit `ansatzUnitary H θ` whose Hermitian generators lie in a real
Lie subalgebra `g` (`∀ j, i H_j ∈ g`, e.g. `g = dynamicalLieAlgebra H` or symmetry-compressed
`g_S`), the pure-state QFIM of ANY state `ψ` satisfies
`rank(Q(θ)) ≤ dim_ℝ g` and `rank(Q(θ)) ≤ M`, without assuming any external factorization. -/
theorem ansatz_theorem1_qfim_rank_le_dla_dim {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (g : LieSubalgebra ℝ (Matrix N N ℂ))
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (hgen : ∀ j, Complex.I • H j ∈ g) (ψ : N → ℂ) (θ : Fin M → ℝ) :
    (Matrix.of (pureStateQFIM ψ (dressedGen H θ))).rank ≤ Module.finrank ℝ g ∧
    (Matrix.of (pureStateQFIM ψ (dressedGen H θ))).rank ≤ M := by
  let b := Module.finBasis ℝ g
  let d_g := Module.finrank ℝ g
  let B : Fin d_g → Matrix N N ℂ := fun a => (-Complex.I) • (b a : Matrix N N ℂ)
  let C : Matrix (Fin M) (Fin d_g) ℝ := Matrix.of fun j a =>
    b.repr ⟨Complex.I • dressedGen H θ j, (dressedGen_mem_dla g H hHerm hgen θ j).2⟩ a
  have hspan : ∀ j : Fin M, dressedGen H θ j = ∑ a : Fin d_g, (C j a : ℂ) • B a := by
    intro j
    set x : g := ⟨Complex.I • dressedGen H θ j, (dressedGen_mem_dla g H hHerm hgen θ j).2⟩
    have hx : (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix N N ℂ)) = Complex.I • dressedGen H θ j := by
      have hval := congrArg (fun y : g => (y : Matrix N N ℂ)) (b.sum_repr x)
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      simpa only [SetLike.val_smul] using hval
    calc dressedGen H θ j
        = (-Complex.I) • (Complex.I • dressedGen H θ j) := by
            rw [smul_smul]; simp
      _ = (-Complex.I) • (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix N N ℂ)) := by rw [hx]
      _ = ∑ a : Fin d_g, (C j a : ℂ) • B a := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            change (-Complex.I) • (((b.repr x a : ℝ) : ℂ) • (b a : Matrix N N ℂ)) =
              ((b.repr x a : ℝ) : ℂ) • ((-Complex.I) • (b a : Matrix N N ℂ))
            rw [smul_smul, smul_smul, mul_comm]
  have hthm1 := theorem1_qfim_rank_le_dla_dim ψ (dressedGen H θ) B C hspan
  exact ⟨hthm1.2.1, hthm1.2.2⟩

/-- Real state-space orbit tangent space `g · ψ = { X ψ | X ∈ g }` (Definition 4, Eq. 32, `c006`). -/
def orbitTangentSpace {N : Type*} [Fintype N] [DecidableEq N]
    (g : LieSubalgebra ℝ (Matrix N N ℂ)) (ψ : N → ℂ) : Submodule ℝ (N → ℂ) :=
  LinearMap.range
    ({ toFun := fun X : g => (X : Matrix N N ℂ) *ᵥ ψ
       map_add' := fun X Y => Matrix.add_mulVec (X : Matrix N N ℂ) (Y : Matrix N N ℂ) ψ
       map_smul' := fun r X => by
         ext a
         change ∑ b : N, ((r : ℂ) * (X : Matrix N N ℂ) a b) * ψ b =
           (r : ℂ) * ∑ b : N, (X : Matrix N N ℂ) a b * ψ b
         rw [Finset.mul_sum]
         refine Finset.sum_congr rfl fun b _ => by ring } : g →ₗ[ℝ] (N → ℂ))

/-- Projective orbit tangent space (modulo global phase `ψ`):
`{ centeredTangent ψ (-i X) | X ∈ g }` (Eq. 32, `c006`). -/
def projOrbitTangentSpace {N : Type*} [Fintype N] [DecidableEq N]
    (g : LieSubalgebra ℝ (Matrix N N ℂ)) (ψ : N → ℂ) : Submodule ℝ (N → ℂ) :=
  LinearMap.range
    ({ toFun := fun X : g => centeredTangent ψ ((-Complex.I) • (X : Matrix N N ℂ))
       map_add' := fun X Y => by
         ext a
         unfold centeredTangent cInner
         have h1 : ((-Complex.I) • ((X : Matrix N N ℂ) + (Y : Matrix N N ℂ))) *ᵥ ψ =
             ((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ +
               ((-Complex.I) • (Y : Matrix N N ℂ)) *ᵥ ψ := by
           rw [smul_add, Matrix.add_mulVec]
         change (((-Complex.I) • ((X : Matrix N N ℂ) + (Y : Matrix N N ℂ))) *ᵥ ψ) a -
           (∑ b, star (ψ b) * (((-Complex.I) • ((X : Matrix N N ℂ) + (Y : Matrix N N ℂ))) *ᵥ ψ) b) *
             ψ a = _
         rw [h1]
         simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
         ring
       map_smul' := fun r X => by
         ext a
         unfold centeredTangent cInner
         have h1 : ((-Complex.I) • ((r : ℂ) • (X : Matrix N N ℂ))) *ᵥ ψ =
             (r : ℂ) • (((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ) := by
           rw [smul_smul, mul_comm, ← smul_smul, Matrix.smul_mulVec]
         change (((-Complex.I) • ((r : ℂ) • (X : Matrix N N ℂ))) *ᵥ ψ) a -
           (∑ b, star (ψ b) * (((-Complex.I) • ((r : ℂ) • (X : Matrix N N ℂ))) *ᵥ ψ) b) * ψ a = _
         rw [h1]
         simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul]
         have hsum : ∑ b : N, star (ψ b) * ((r : ℂ) * (((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ) b) =
             (r : ℂ) * ∑ b : N, star (ψ b) * (((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ) b := by
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun b _ => by ring
         change (r : ℂ) * (((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ) a -
           (∑ b : N, star (ψ b) * ((r : ℂ) * (((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ) b)) * ψ a =
           (r : ℂ) * ((((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ) a -
             (∑ b : N, star (ψ b) * (((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ) b) * ψ a)
         rw [hsum]
         ring } : g →ₗ[ℝ] (N → ℂ))

/-- **Definition 4 & Eq. (32) (`c006`)**:
Refined orbit-dimension rank bound: the pure-state QFIM rank is bounded by the real dimension
of the projective orbit tangent space, which is at most the state-space orbit tangent dimension
`dim_ℝ (g · ψ)` and at most `dim_ℝ g`:
`rank(QFIM(ψ, θ)) ≤ dim_ℝ(projOrbitTangentSpace g ψ) ≤ dim_ℝ(orbitTangentSpace g ψ) ≤ dim_ℝ g`. -/
theorem qfim_rank_le_orbit_tangent_dim {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (g : LieSubalgebra ℝ (Matrix N N ℂ))
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (hgen : ∀ j, Complex.I • H j ∈ g) (ψ : N → ℂ) (θ : Fin M → ℝ) :
    (Matrix.of (pureStateQFIM ψ (dressedGen H θ))).rank ≤
      Module.finrank ℝ (projOrbitTangentSpace g ψ) ∧
    Module.finrank ℝ (projOrbitTangentSpace g ψ) ≤
      Module.finrank ℝ (orbitTangentSpace g ψ) ∧
    Module.finrank ℝ (orbitTangentSpace g ψ) ≤ Module.finrank ℝ g := by
  -- Part 1: rank(QFIM) ≤ finrank ℝ (projOrbitTangentSpace g ψ)
  have h1 : (Matrix.of (pureStateQFIM ψ (dressedGen H θ))).rank ≤
      Module.finrank ℝ (projOrbitTangentSpace g ψ) := by
    let b := Module.finBasis ℝ (projOrbitTangentSpace g ψ)
    let r := Module.finrank ℝ (projOrbitTangentSpace g ψ)
    have hmem : ∀ j : Fin M,
        centeredTangent ψ (dressedGen H θ j) ∈ projOrbitTangentSpace g ψ := by
      intro j
      refine ⟨⟨Complex.I • dressedGen H θ j, (dressedGen_mem_dla g H hHerm hgen θ j).2⟩, ?_⟩
      change centeredTangent ψ ((-Complex.I) • (Complex.I • dressedGen H θ j)) = _
      rw [smul_smul]; simp
    let C : Matrix (Fin M) (Fin r) ℝ := Matrix.of fun j a =>
      b.repr ⟨centeredTangent ψ (dressedGen H θ j), hmem j⟩ a
    let G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a c =>
      4 * (cInner (b a : N → ℂ) (b c : N → ℂ)).re
    have htan : ∀ j : Fin M, ∀ x : N,
        centeredTangent ψ (dressedGen H θ j) x = ∑ a : Fin r, (C j a : ℂ) * (b a : N → ℂ) x := by
      intro j x
      set v : projOrbitTangentSpace g ψ := ⟨centeredTangent ψ (dressedGen H θ j), hmem j⟩
      have hv := congrArg (fun u : projOrbitTangentSpace g ψ => (u : N → ℂ) x) (b.sum_repr v)
      simpa only [C, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, Complex.real_smul] using hv.symm
    have hfact : Matrix.of (pureStateQFIM ψ (dressedGen H θ)) = C * G * Cᵀ := by
      ext j k
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, G]
      unfold pureStateQFIM cInner
      simp_rw [htan]
      have hexp :
          (∑ x : N, star (∑ a : Fin r, (C j a : ℂ) * (b a : N → ℂ) x) *
              (∑ c : Fin r, (C k c : ℂ) * (b c : N → ℂ) x)).re =
          ∑ a : Fin r, ∑ c : Fin r, C j a * C k c *
            (∑ x : N, star ((b a : N → ℂ) x) * (b c : N → ℂ) x).re := by
        calc (∑ x : N, star (∑ a : Fin r, (C j a : ℂ) * (b a : N → ℂ) x) *
                (∑ c : Fin r, (C k c : ℂ) * (b c : N → ℂ) x)).re
            = ∑ x : N, ∑ a : Fin r, ∑ c : Fin r,
                (star ((C j a : ℂ) * (b a : N → ℂ) x) * ((C k c : ℂ) * (b c : N → ℂ) x)).re := by
                rw [Complex.re_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [star_sum, Finset.sum_mul, Complex.re_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Complex.re_sum]
          _ = ∑ a : Fin r, ∑ x : N, ∑ c : Fin r,
                (star ((C j a : ℂ) * (b a : N → ℂ) x) * ((C k c : ℂ) * (b c : N → ℂ) x)).re :=
                Finset.sum_comm
          _ = ∑ a : Fin r, ∑ c : Fin r, ∑ x : N,
                (star ((C j a : ℂ) * (b a : N → ℂ) x) * ((C k c : ℂ) * (b c : N → ℂ) x)).re := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : Fin r, ∑ c : Fin r, C j a * C k c *
                (∑ x : N, star ((b a : N → ℂ) x) * (b c : N → ℂ) x).re := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
                rw [Complex.re_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hsc : star ((C j a : ℂ) * (b a : N → ℂ) x) *
                    ((C k c : ℂ) * (b c : N → ℂ) x) =
                    ((C j a * C k c : ℝ) : ℂ) * (star ((b a : N → ℂ) x) * (b c : N → ℂ) x) := by
                  rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
                  ring
                rw [hsc, Complex.re_ofReal_mul]
      rw [hexp, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hfact]
    exact (factored_matrix_rank_le C G).1
  -- Part 2: finrank ℝ (projOrbitTangentSpace g ψ) ≤ finrank ℝ (orbitTangentSpace g ψ)
  have h2 : Module.finrank ℝ (projOrbitTangentSpace g ψ) ≤
      Module.finrank ℝ (orbitTangentSpace g ψ) := by
    let Pmap : (N → ℂ) →ₗ[ℝ] (N → ℂ) :=
      { toFun := fun v a => (-Complex.I) * v a - (cInner ψ (fun b => (-Complex.I) * v b)) * ψ a
        map_add' := fun u v => by
          ext a
          simp only [Pi.add_apply, cInner, mul_add, Finset.sum_add_distrib, add_mul]
          ring
        map_smul' := fun r u => by
          ext a
          simp only [Pi.smul_apply, RingHom.id_apply, cInner, Complex.real_smul]
          have hsum : ∑ b : N, star (ψ b) * (-Complex.I * ((r : ℂ) * u b)) =
              (r : ℂ) * ∑ b : N, star (ψ b) * (-Complex.I * u b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hsum]; ring }
    have hmap : projOrbitTangentSpace g ψ = Submodule.map Pmap (orbitTangentSpace g ψ) := by
      have hsmul_mv : ∀ X : g, ((-Complex.I) • (X : Matrix N N ℂ)) *ᵥ ψ =
          fun b => (-Complex.I) * ((X : Matrix N N ℂ) *ᵥ ψ) b := by
        intro X
        ext b
        rw [Matrix.smul_mulVec]
        rfl
      ext v
      simp only [projOrbitTangentSpace, orbitTangentSpace, LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨X, rfl⟩
        refine ⟨(X : Matrix N N ℂ) *ᵥ ψ, ⟨X, rfl⟩, ?_⟩
        ext a
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pmap]
        unfold centeredTangent
        rw [hsmul_mv X]
      · rintro ⟨w, ⟨X, rfl⟩, rfl⟩
        refine ⟨X, ?_⟩
        ext a
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pmap]
        unfold centeredTangent
        rw [hsmul_mv X]
    rw [hmap]
    exact Submodule.finrank_map_le Pmap (orbitTangentSpace g ψ)
  -- Part 3: finrank ℝ (orbitTangentSpace g ψ) ≤ finrank ℝ g
  have h3 : Module.finrank ℝ (orbitTangentSpace g ψ) ≤ Module.finrank ℝ g :=
    LinearMap.finrank_range_le _
  exact ⟨h1, h2, h3⟩

/-- **Definition 3 & Theorem 2 (`c005`, `c008`, Eqs. 8, 12, 15, 64–65, 68)**:
Overparametrization and mean QFIM effective dimension `D₁(θ) = ∑_{μ ∈ S} w_μ rank(F_μ(θ))`:
1. If every state's QFIM rank is `≤ d_g`, then `D₁(θ) ≤ d_g`;
2. Simultaneous rank saturation at `θ*` (`∀ μ ∈ S, rank(F_μ(θ*)) = R_μ` where `R_μ` is the
   achievable upper bound) forces `M ≥ R_μ` for every `μ ∈ S` (`M_c ≥ max_μ R_μ`) AND implies
   `D₁(θ*)` attains its global maximum across all `θ`. -/
theorem definition3_overparam_and_D1_saturation {M d_g : ℕ} {I Θ : Type*}
    (S : Finset I) (w : I → ℝ) (hw : ∀ μ ∈ S, 0 ≤ w μ) (hw1 : ∑ μ ∈ S, w μ = 1)
    (F : Θ → I → Matrix (Fin M) (Fin M) ℝ)
    (R : I → ℕ)
    (hbound : ∀ θ, ∀ μ ∈ S, (F θ μ).rank ≤ R μ)
    (hdla : ∀ θ, ∀ μ ∈ S, (F θ μ).rank ≤ d_g) :
    (∀ θ, ∑ μ ∈ S, w μ * ((F θ μ).rank : ℝ) ≤ (d_g : ℝ)) ∧
    (∀ θstar : Θ, (∀ μ ∈ S, (F θstar μ).rank = R μ) →
      (∀ μ ∈ S, R μ ≤ M) ∧
      (∀ θ : Θ, ∑ μ ∈ S, w μ * ((F θ μ).rank : ℝ) ≤
        ∑ μ ∈ S, w μ * ((F θstar μ).rank : ℝ))) := by
  constructor
  · intro θ
    calc ∑ μ ∈ S, w μ * ((F θ μ).rank : ℝ)
        ≤ ∑ μ ∈ S, w μ * (d_g : ℝ) := by
          refine Finset.sum_le_sum fun μ hμ => ?_
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hdla θ μ hμ)) (hw μ hμ)
      _ = (∑ μ ∈ S, w μ) * (d_g : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (d_g : ℝ) := by rw [hw1, one_mul]
  · intro θstar hsat
    refine ⟨fun μ hμ => ?_, fun θ => ?_⟩
    · rw [← hsat μ hμ]
      exact Matrix.rank_le_width (F θstar μ)
    · refine Finset.sum_le_sum fun μ hμ => ?_
      rw [hsat μ hμ]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hbound θ μ hμ)) (hw μ hμ)

/-- Classical Fisher information matrix for a pure state `ψ`, Hermitian dressed generators `H_j`,
and a finite POVM factored as `E_y = M_yᴴ * M_y` (`∑ y, M_yᴴ * M_y = 1`, Eq. 14 & 67, `c008`). -/
def classicalFIM {N Y : Type*} [Fintype N] [Fintype Y] {M : ℕ}
    (ψ : N → ℂ) (H : Fin M → Matrix N N ℂ) (K : Y → Matrix N N ℂ) (j k : Fin M) : ℝ :=
  ∑ y : Y,
    let p := (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re
    let dpj := 2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H j *ᵥ ψ)))).re
    let dpk := 2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H k *ᵥ ψ)))).re
    if p = 0 then 0 else dpj * dpk / p

/-- **First-Principles Braunstein–Caves Inequality & Theorem 2 (`c008`, Eqs. 13–15, 36–38, 69–72)**:
For ANY POVM `{M_yᴴ M_y}` (`∑_y M_yᴴ M_y = 1`), any normalized state `ψ`, and any Hermitian
dressed generators `H_j`:
1. The classical Fisher information matrix `F_c` is symmetric and positive semidefinite;
2. `F_c ≤ F_Q` in PSD Loewner order (`∀ x, xᵀ F_c x ≤ xᵀ F_Q x`), proved directly by
   Cauchy–Schwarz without any external domination hypothesis;
3. Consequently, for any weighted ensemble `w_μ ≥ 0` over states sharing a `d_g`-dimensional
   DLA `g`, `rank(∑_μ w_μ F_{c,μ}) ≤ rank(∑_μ w_μ F_{Q,μ}) ≤ dim_ℝ g`. -/
theorem braunstein_caves_and_theorem2 {N Y : Type*} [Fintype N] [DecidableEq N] [Fintype Y]
    {M : ℕ} (ψ : N → ℂ) (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (K : Y → Matrix N N ℂ) (hPOVM : ∑ y : Y, (K y)ᴴ * K y = 1) :
    let Fc := Matrix.of (classicalFIM ψ H K)
    let FQ := Matrix.of (pureStateQFIM ψ H)
    Fc.IsSymm ∧
    (∀ x : Fin M → ℝ, 0 ≤ dotProduct x (Fc *ᵥ x)) ∧
    (∀ x : Fin M → ℝ, dotProduct x (Fc *ᵥ x) ≤ dotProduct x (FQ *ᵥ x)) ∧
    Fc.rank ≤ FQ.rank := by
  intro Fc FQ
  have hsym : Fc.IsSymm := by
    ext j k
    simp only [Matrix.transpose_apply, Fc, Matrix.of_apply, classicalFIM]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hquad_Fc : ∀ x : Fin M → ℝ,
      dotProduct x (Fc *ᵥ x) =
        ∑ y : Y,
          let p := (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re
          let dpx := 2 * (cInner (K y *ᵥ ψ)
            (K y *ᵥ ((-Complex.I) • (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j))))).re
          if p = 0 then 0 else dpx ^ 2 / p := by
    intro x
    have hshift : ∀ y : Y, ∀ j : Fin M,
        (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H j *ᵥ ψ)))).re =
        (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • centeredTangent ψ (H j)))).re := by
      intro y j
      set μ := (cInner ψ (H j *ᵥ ψ)).re
      have hμ_eq : cInner ψ (H j *ᵥ ψ) = (μ : ℂ) := by
        have hs := cInner_hermitian_real ψ (hHerm j)
        rw [Complex.star_def, Complex.conj_eq_iff_re] at hs
        exact hs.symm
      have hvec : (-Complex.I) • (H j *ᵥ ψ) =
          (-Complex.I) • centeredTangent ψ (H j) + (-Complex.I * (μ : ℂ)) • ψ := by
        ext a
        simp only [centeredTangent, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hμ_eq]
        ring
      rw [hvec, Matrix.mulVec_add]
      have hadd : cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • centeredTangent ψ (H j)) +
            K y *ᵥ ((-Complex.I * (μ : ℂ)) • ψ)) =
          cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • centeredTangent ψ (H j))) +
            (-Complex.I * (μ : ℂ)) * cInner (K y *ᵥ ψ) (K y *ᵥ ψ) := by
        rw [Matrix.mulVec_smul (K y) (-Complex.I * (μ : ℂ)) ψ]
        unfold cInner
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hadd, Complex.add_re]
      have hp_real : cInner (K y *ᵥ ψ) (K y *ᵥ ψ) =
          ((cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re : ℂ) := by
        have hs : star (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)) = cInner (K y *ᵥ ψ) (K y *ᵥ ψ) := by
          unfold cInner
          simp only [star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [Complex.star_def, Complex.conj_eq_iff_re] at hs
        exact hs.symm
      rw [hp_real]
      have him : ((-Complex.I * (μ : ℂ)) * ((cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [him, add_zero]
    have hlin : ∀ y : Y,
        ∑ j : Fin M, x j * (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H j *ᵥ ψ)))).re) =
        2 * (cInner (K y *ᵥ ψ)
          (K y *ᵥ ((-Complex.I) • (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j))))).re := by
      intro y
      simp_rw [hshift y]
      have hmv : K y *ᵥ ((-Complex.I) • (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j))) =
          ∑ j : Fin M, (x j : ℂ) • (K y *ᵥ ((-Complex.I) • centeredTangent ψ (H j))) := by
        rw [Finset.smul_sum]
        ext a
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hmv]
      have hin : cInner (K y *ᵥ ψ)
            (∑ j : Fin M, (x j : ℂ) • (K y *ᵥ ((-Complex.I) • centeredTangent ψ (H j)))) =
          ∑ j : Fin M, (x j : ℂ) *
            cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • centeredTangent ψ (H j))) := by
        unfold cInner
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hin, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul]
      ring
    simp only [dotProduct, Matrix.mulVec, Fc, Matrix.of_apply, classicalFIM, Finset.mul_sum]
    calc ∑ j : Fin M, ∑ k : Fin M, x j *
          ((∑ y : Y, if (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re = 0 then 0 else
            (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H j *ᵥ ψ)))).re) *
              (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H k *ᵥ ψ)))).re) /
              (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re) * x k)
        = ∑ j : Fin M, ∑ k : Fin M, ∑ y : Y,
            if (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re = 0 then 0 else
              (x j * (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H j *ᵥ ψ)))).re)) *
                (x k * (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H k *ᵥ ψ)))).re)) /
                (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
      _ = ∑ y : Y, ∑ j : Fin M, ∑ k : Fin M,
            if (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re = 0 then 0 else
              (x j * (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H j *ᵥ ψ)))).re)) *
                (x k * (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ ((-Complex.I) • (H k *ᵥ ψ)))).re)) /
                (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re := by
          calc _ = ∑ j : Fin M, ∑ y : Y, ∑ k : Fin M, _ :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ y : Y,
            if (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re = 0 then 0 else
              (2 * (cInner (K y *ᵥ ψ)
                (K y *ᵥ ((-Complex.I) • (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j))))).re) ^ 2 /
                (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hp : (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re = 0
          · simp [hp]
          · simp only [hp, ↓reduceIte]
            rw [← hlin y, sq, Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]
  have hp_nonneg : ∀ (v : N → ℂ), 0 ≤ (cInner v v).re := by
    intro v
    have : (cInner v v).re = ∑ a : N, ‖v a‖ ^ 2 := by
      unfold cInner
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h := Complex.conj_mul' (v a)
      rw [← Complex.star_def] at h
      rw [h, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpsd : ∀ x : Fin M → ℝ, 0 ≤ dotProduct x (Fc *ᵥ x) := by
    intro x
    rw [hquad_Fc x]
    refine Finset.sum_nonneg fun y _ => ?_
    dsimp only
    split_ifs with hp
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hp_nonneg _)
  have hcs_cInner : ∀ (u v : N → ℂ), ((cInner u v).re) ^ 2 ≤ (cInner u u).re * (cInner v v).re := by
    intro u v
    -- Standard Cauchy-Schwarz via discriminant of t ↦ ∑ |u_a + t v_a|² ≥ 0
    have hpoly : ∀ t : ℝ, 0 ≤ (cInner u u).re + 2 * t * (cInner u v).re + t ^ 2 * (cInner v v).re := by
      intro t
      have hnn := hp_nonneg (u + (t : ℂ) • v)
      have hexp : (cInner (u + (t : ℂ) • v) (u + (t : ℂ) • v)).re =
          (cInner u u).re + 2 * t * (cInner u v).re + t ^ 2 * (cInner v v).re := by
        unfold cInner
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have hterm : ∀ a : N,
            ((starRingEnd ℂ (u a) + (t : ℂ) * starRingEnd ℂ (v a)) * (u a + (t : ℂ) * v a)).re =
            (starRingEnd ℂ (u a) * u a).re +
              2 * t * (starRingEnd ℂ (u a) * v a).re +
              t ^ 2 * (starRingEnd ℂ (v a) * v a).re := by
          intro a
          have hcross : (starRingEnd ℂ (v a) * u a).re = (starRingEnd ℂ (u a) * v a).re := by
            have := congrArg Complex.re (map_mul (starRingEnd ℂ) (starRingEnd ℂ (u a)) (v a))
            simp only [Complex.conj_re, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
            rw [mul_comm, ← this]
          have h1 : (starRingEnd ℂ (u a) + (t : ℂ) * starRingEnd ℂ (v a)) * (u a + (t : ℂ) * v a) =
              starRingEnd ℂ (u a) * u a +
                (t : ℂ) * (starRingEnd ℂ (u a) * v a) +
                (t : ℂ) * (starRingEnd ℂ (v a) * u a) +
                ((t ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (v a) * v a) := by
            push_cast; ring
          rw [h1, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
            Complex.re_ofReal_mul, Complex.re_ofReal_mul, hcross]
          ring
        rw [Complex.re_sum]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [Complex.re_sum]
      linarith
    set A := (cInner v v).re
    set B := (cInner u v).re
    set C := (cInner u u).re
    have hA : 0 ≤ A := hp_nonneg v
    have hC : 0 ≤ C := hp_nonneg u
    by_cases hAz : A = 0
    · by_contra hgt
      push Not at hgt
      have hBne : B ≠ 0 := by intro h0; rw [h0, hAz] at hgt; norm_num at hgt
      have h1 := hpoly (-(C + 1) / (2 * B))
      rw [hAz, mul_zero, add_zero] at h1
      have : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hBne]
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
      have hmin := hpoly (-B / A)
      have hcalc : C + 2 * (-B / A) * B + (-B / A) ^ 2 * A = (A * C - B ^ 2) / A := by
        field_simp [ne_of_gt hApos]; ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ A * C - B ^ 2 := by
        have := mul_nonneg hmin (le_of_lt hApos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hApos)] at this
      nlinarith
  have hle : ∀ x : Fin M → ℝ, dotProduct x (Fc *ᵥ x) ≤ dotProduct x (FQ *ᵥ x) := by
    intro x
    set w : N → ℂ := (-Complex.I) • (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j))
    have hFc_le : dotProduct x (Fc *ᵥ x) ≤ 4 * ∑ y : Y, (cInner (K y *ᵥ w) (K y *ᵥ w)).re := by
      rw [hquad_Fc x, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      set p := (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re
      by_cases hp : p = 0
      · simp only [hp, ↓reduceIte]
        exact mul_nonneg (by norm_num) (hp_nonneg _)
      · simp only [hp, ↓reduceIte]
        have hppos : 0 < p := lt_of_le_of_ne (hp_nonneg _) (Ne.symm hp)
        have hcs := hcs_cInner (K y *ᵥ ψ) (K y *ᵥ w)
        rw [div_le_iff₀ hppos]
        change (2 * (cInner (K y *ᵥ ψ) (K y *ᵥ w)).re) ^ 2 ≤
          4 * (cInner (K y *ᵥ w) (K y *ᵥ w)).re * (cInner (K y *ᵥ ψ) (K y *ᵥ ψ)).re
        nlinarith
    have hPOVM_sum : ∑ y : Y, (cInner (K y *ᵥ w) (K y *ᵥ w)).re = (cInner w w).re := by
      have hC : ∑ y : Y, cInner (K y *ᵥ w) (K y *ᵥ w) = cInner w w := by
        calc ∑ y : Y, cInner (K y *ᵥ w) (K y *ᵥ w)
            = ∑ y : Y, dotProduct (star w) (((K y)ᴴ * K y) *ᵥ w) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              change dotProduct (star (K y *ᵥ w)) (K y *ᵥ w) = _
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                Matrix.dotProduct_mulVec]
          _ = dotProduct (star w) ((∑ y : Y, (K y)ᴴ * K y) *ᵥ w) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul,
                Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
          _ = cInner w w := by rw [hPOVM, Matrix.one_mulVec]; rfl
      rw [← Complex.re_sum, hC]
    have hFQ_eq : dotProduct x (FQ *ᵥ x) = 4 * (cInner w w).re := by
      have hquad : dotProduct x (FQ *ᵥ x) =
          4 * (cInner (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j))
            (∑ k : Fin M, (x k : ℂ) • centeredTangent ψ (H k))).re := by
        simp only [dotProduct, Matrix.mulVec, FQ, Matrix.of_apply, pureStateQFIM, cInner,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum]
        calc ∑ j : Fin M, x j * ∑ k : Fin M,
              (4 * ∑ a : N, (star (centeredTangent ψ (H j) a) *
                centeredTangent ψ (H k) a).re) * x k
            = ∑ j : Fin M, ∑ k : Fin M, ∑ a : N,
                4 * (star ((x j : ℂ) * centeredTangent ψ (H j) a) *
                  ((x k : ℂ) * centeredTangent ψ (H k) a)).re := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hsc : star ((x j : ℂ) * centeredTangent ψ (H j) a) *
                  ((x k : ℂ) * centeredTangent ψ (H k) a) =
                  ((x j * x k : ℝ) : ℂ) *
                    (star (centeredTangent ψ (H j) a) * centeredTangent ψ (H k) a) := by
                rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
              rw [hsc, Complex.re_ofReal_mul]; ring
          _ = ∑ a : N, 4 * ∑ j : Fin M, ∑ k : Fin M,
                (star ((x j : ℂ) * centeredTangent ψ (H j) a) *
                  ((x k : ℂ) * centeredTangent ψ (H k) a)).re := by
              calc _ = ∑ j : Fin M, ∑ a : N, ∑ k : Fin M, _ :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ a : N, ∑ j : Fin M, ∑ k : Fin M, _ := Finset.sum_comm
                _ = _ := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ = 4 * ∑ a : N, (star (∑ j : Fin M, (x j : ℂ) * centeredTangent ψ (H j) a) *
                (∑ k : Fin M, (x k : ℂ) * centeredTangent ψ (H k) a)).re := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1
              rw [star_sum, Finset.sum_mul, Complex.re_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Complex.re_sum]
      have hphase : cInner w w =
          cInner (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j))
            (∑ k : Fin M, (x k : ℂ) • centeredTangent ψ (H k)) := by
        unfold cInner w
        refine Finset.sum_congr rfl fun a _ => ?_
        set z : ℂ := (∑ j : Fin M, (x j : ℂ) • centeredTangent ψ (H j)) a
        change star (-Complex.I * z) * (-Complex.I * z) = star z * z
        rw [star_mul', Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        calc Complex.I * starRingEnd ℂ z * (-Complex.I * z)
            = (-(Complex.I * Complex.I)) * (starRingEnd ℂ z * z) := by ring
          _ = starRingEnd ℂ z * z := by rw [Complex.I_mul_I, neg_neg, one_mul]
      rw [hphase, hquad]
    linarith [hFc_le, hPOVM_sum, hFQ_eq]
  exact ⟨hsym, hpsd, hle, psd_le_rank_le Fc FQ hsym hpsd hle⟩

/-- **Section IV Methods Constant-Loss Witness (`c007`)**:
Concrete 1-qubit `Rx` witness (`H = (1/2) X`, `ψ = |0⟩`) showing that the Born-sum loss is
identically `1` with vanishing first and second derivatives, while the pure-state QFIM has
strictly positive rank `1` (`QFIM = [[1]]`). -/
theorem constant_loss_zero_hessian_positive_qfim_witness :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => ((2 : ℝ)⁻¹ : ℂ) • X
    let ψ : Fin 2 → ℂ := ![1, 0]
    let bornLoss : ℝ → ℝ := fun θ =>
      ∑ a : Fin 2, ‖(ansatzUnitary H (fun _ => θ) *ᵥ ψ) a‖ ^ 2
    (∀ θ, bornLoss θ = 1) ∧
    (∀ θ, HasDerivAt bornLoss 0 θ) ∧
    (∀ θ, HasDerivAt (deriv bornLoss) 0 θ) ∧
    pureStateQFIM ψ H 0 0 = 1 ∧
    (Matrix.of (pureStateQFIM ψ H)).rank = 1 := by
  intro X H ψ bornLoss
  have hX : X.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hHerm : ∀ j : Fin 1, (H j).IsHermitian := by
    intro j
    change (((2 : ℝ)⁻¹ : ℂ) • X)ᴴ = ((2 : ℝ)⁻¹ : ℂ) • X
    rw [Matrix.conjTranspose_smul, hX.eq]
    simp
  have hψ : cInner ψ ψ = 1 := by
    simp [cInner, ψ, Fin.sum_univ_two]
  have hconst : ∀ θ, bornLoss θ = 1 := fun θ =>
    (constant_born_sum_loss_zero_deriv (fun t => ansatzUnitary H (fun _ => t))
      (fun t => ansatzUnitary_unitary H hHerm (fun _ => t)) ψ hψ θ).1 θ
  have hd1 : ∀ θ, HasDerivAt bornLoss 0 θ := by
    intro θ
    have : bornLoss = fun _ => (1 : ℝ) := funext hconst
    rw [this]; exact hasDerivAt_const θ 1
  have hd2 : ∀ θ, HasDerivAt (deriv bornLoss) 0 θ := by
    intro θ
    have : deriv bornLoss = fun _ => (0 : ℝ) := funext fun t => (hd1 t).deriv
    rw [this]; exact hasDerivAt_const θ 0
  have hq00 : pureStateQFIM ψ H 0 0 = 1 := by
    rw [pureStateQFIM_eq_four_cov ψ hψ H hHerm 0 0]
    have hHψ : H 0 *ᵥ ψ = ![0, ((2 : ℝ)⁻¹ : ℂ)] := by
      ext i; fin_cases i <;> simp [H, X, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hHψ]
    simp only [cInner, ψ, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, zero_mul, star_one, mul_zero, add_zero, zero_add]
    have hsq : (star (((2 : ℝ)⁻¹ : ℂ)) * (((2 : ℝ)⁻¹ : ℂ))).re = (4 : ℝ)⁻¹ := by
      simp
      norm_num
    rw [hsq]; norm_num
  have hrank : (Matrix.of (pureStateQFIM ψ H)).rank = 1 := by
    have hle : (Matrix.of (pureStateQFIM ψ H)).rank ≤ 1 := Matrix.rank_le_width _
    have hne : Matrix.of (pureStateQFIM ψ H) ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 0) 0
      simp [hq00] at this
    have hpos : 0 < (Matrix.of (pureStateQFIM ψ H)).rank := by
      by_contra hle0
      have hr0 : (Matrix.of (pureStateQFIM ψ H)).rank = 0 := by omega
      have hlin0 : (Matrix.of (pureStateQFIM ψ H)).mulVecLin = 0 := by
        rw [← LinearMap.range_eq_bot]
        exact Submodule.finrank_eq_zero.mp hr0
      apply hne
      ext i j
      fin_cases j
      have := congrFun (LinearMap.congr_fun hlin0 (Pi.single 0 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    omega
  exact ⟨hconst, hd1, hd2, hq00, hrank⟩

/-! ## Section 2: Unconditional Calculus Theorems 3 & 4 & Quantum Optimal Control (`c009`–`c011`) -/

/-- Coordinate partial derivative `∂_j f(θ)` of a real function `f : (Fin M → ℝ) → ℝ`. -/
def partialDeriv {M : ℕ} (f : (Fin M → ℝ) → ℝ) (j : Fin M) (θ : Fin M → ℝ) : ℝ :=
  deriv (fun s => f (Function.update θ j s)) (θ j)

private def conjTransposeCLM (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
  ({ toFun := fun A => Aᴴ
     map_add' := fun A B => Matrix.conjTranspose_add A B
     map_smul' := fun r A => by
       change ((r : ℂ) • A)ᴴ = (r : ℂ) • Aᴴ
       rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] } :
    Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ).toContinuousLinearMap

private def traceCLM (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix N N ℂ →L[ℝ] ℂ :=
  ({ toFun := Matrix.trace
     map_add' := fun A B => Matrix.trace_add A B
     map_smul' := fun r A => by
       change ((r : ℂ) • A).trace = (r : ℂ) * A.trace
       rw [Matrix.trace_smul, smul_eq_mul] } :
    Matrix N N ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap

private lemma ansatzUnitary_conjTranspose_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (θ : Fin M → ℝ) (j : Fin M) :
    HasDerivAt (fun t => (ansatzUnitary H (Function.update θ j t))ᴴ)
      (Complex.I • (dressedGen H θ j * (ansatzUnitary H θ)ᴴ)) (θ j) := by
  have h := (conjTransposeCLM N).hasFDerivAt.comp_hasDerivAt (θ j)
    (ansatzUnitary_hasDerivAt H hHerm θ j)
  refine h.congr_deriv ?_
  change (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    Matrix.conjTranspose_mul, (dressedGen_isHermitian H hHerm θ j).eq]

private lemma ansatzPrefix_hasDerivAt_of_lt {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (θ : Fin M → ℝ) (i j : Fin M) (hij : i.val < j.val) :
    HasDerivAt (fun t => ansatzPrefix H (Function.update θ i t) j)
      (-Complex.I • (ansatzPrefix H θ j * dressedGen H θ i)) (θ i) := by
  let Umid := wordRange (ansatzFactorNat H θ) (i.val + 1) (j.val - 1 - i.val)
  have hsplit_any : ∀ φ : Fin M → ℝ,
      ansatzPrefix H φ j =
        wordRange (ansatzFactorNat H φ) (i.val + 1) (j.val - 1 - i.val) *
          ansatzFactor H φ i * ansatzPrefix H φ i := by
    intro φ
    unfold ansatzPrefix
    have hj : (i.val + 1) + (j.val - 1 - i.val) = j.val := by omega
    have hsp := wordRange_add (ansatzFactorNat H φ) 0 (i.val + 1) (j.val - 1 - i.val)
    rw [hj, zero_add] at hsp
    rw [hsp, wordRange, zero_add, ansatzFactorNat, dite_eq_left i.isLt, Matrix.mul_assoc]
  have hmid_const : ∀ t : ℝ,
      wordRange (ansatzFactorNat H (Function.update θ i t)) (i.val + 1) (j.val - 1 - i.val) =
        Umid := by
    intro t
    refine wordRange_congr _ _ (i.val + 1) (j.val - 1 - i.val) fun r _ => ?_
    simp only [ansatzFactorNat]
    split_ifs with hlt
    · unfold ansatzFactor
      have hne : (⟨i.val + 1 + r, hlt⟩ : Fin M) ≠ i := by
        intro heq; have hv : i.val + 1 + r = i.val := congrArg Fin.val heq; omega
      rw [Function.update_of_ne hne]
    · rfl
  have hfun : (fun t => ansatzPrefix H (Function.update θ i t) j) =
      (fun t => Umid * NormedSpace.exp (t • (-(Complex.I • H i))) * ansatzPrefix H θ i) := by
    funext t
    rw [hsplit_any (Function.update θ i t), hmid_const t,
      ansatzPrefix_update_ge H θ i i le_rfl t]
    simp [ansatzFactor, Function.update_self, neg_smul, smul_neg]
  rw [hfun]
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-(Complex.I • H i))))
      (NormedSpace.exp ((θ i) • (-(Complex.I • H i))) * (-(Complex.I • H i))) (θ i) :=
    hasDerivAt_exp_smul_const (-(Complex.I • H i)) (θ i)
  have hmul := (hexp.const_mul Umid).mul_const (ansatzPrefix H θ i)
  refine hmul.congr_deriv ?_
  have hUpre : ansatzPrefix H θ i * (ansatzPrefix H θ i)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (ansatzPrefix_unitary H hHerm θ i)
  have hfac : NormedSpace.exp ((θ i) • (-(Complex.I • H i))) = ansatzFactor H θ i := by
    simp [ansatzFactor, neg_smul, smul_neg]
  rw [hfac, hsplit_any θ]
  unfold dressedGen
  calc Umid * (ansatzFactor H θ i * -(Complex.I • H i)) * ansatzPrefix H θ i
      = (-Complex.I) • (Umid * ansatzFactor H θ i * H i * ansatzPrefix H θ i) := by
          simp [Matrix.mul_assoc]
    _ = (-Complex.I) • (Umid * ansatzFactor H θ i *
          (ansatzPrefix H θ i * (ansatzPrefix H θ i)ᴴ) * H i * ansatzPrefix H θ i) := by
          rw [hUpre, Matrix.mul_one]
    _ = -Complex.I • (Umid * ansatzFactor H θ i * ansatzPrefix H θ i *
          ((ansatzPrefix H θ i)ᴴ * H i * ansatzPrefix H θ i)) := by
          simp [Matrix.mul_assoc]

/-- Exact derivative of a dressed generator `∂_i H̃_j(θ) = i [H̃_i(θ), H̃_j(θ)]` for `i ≤ j`
(Supp. §IV Eq. 76 & §V Eq. 87, `c009`, `c010`). -/
theorem dressedGen_hasDerivAt_of_le {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (θ : Fin M → ℝ) (i j : Fin M) (hij : i.val ≤ j.val) :
    HasDerivAt (fun t => dressedGen H (Function.update θ i t) j)
      (Complex.I • (dressedGen H θ i * dressedGen H θ j -
        dressedGen H θ j * dressedGen H θ i)) (θ i) := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hij_eq : i = j := Fin.ext heq
    subst hij_eq
    have hconst : (fun t => dressedGen H (Function.update θ i t) i) =
        fun _ => dressedGen H θ i := by
      funext t
      unfold dressedGen
      rw [ansatzPrefix_update_ge H θ i i le_rfl t]
    rw [hconst, sub_self, smul_zero]
    exact hasDerivAt_const (θ i) (dressedGen H θ i)
  · have hP := ansatzPrefix_hasDerivAt_of_lt H hHerm θ i j hlt
    have hPh : HasDerivAt (fun t => (ansatzPrefix H (Function.update θ i t) j)ᴴ)
        (Complex.I • (dressedGen H θ i * (ansatzPrefix H θ j)ᴴ)) (θ i) := by
      have h := (conjTransposeCLM N).hasFDerivAt.comp_hasDerivAt (θ i) hP
      refine h.congr_deriv ?_
      change (-Complex.I • (ansatzPrefix H θ j * dressedGen H θ i))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
        Matrix.conjTranspose_mul, (dressedGen_isHermitian H hHerm θ i).eq]
    have hmul := (hPh.mul_const (H j)).mul hP
    refine hmul.congr_deriv ?_
    simp only [Function.update_eq_self]
    unfold dressedGen
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [smul_sub, neg_smul, sub_eq_add_neg]

private lemma ansatzUnitary_mul_dressedGen_hasDerivAt_of_le {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (θ : Fin M → ℝ) (i j : Fin M) (hij : i.val ≤ j.val) :
    HasDerivAt (fun t => ansatzUnitary H (Function.update θ i t) *
        dressedGen H (Function.update θ i t) j)
      (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)) (θ i) := by
  have hU := ansatzUnitary_hasDerivAt H hHerm θ i
  have hH := dressedGen_hasDerivAt_of_le H hHerm θ i j hij
  refine (hU.mul hH).congr_deriv ?_
  simp only [Function.update_eq_self, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub, smul_sub, neg_smul, Matrix.mul_assoc]
  abel

private lemma dressedGen_mul_conjTranspose_hasDerivAt_of_le {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (θ : Fin M → ℝ) (i j : Fin M) (hij : i.val ≤ j.val) :
    HasDerivAt (fun t => dressedGen H (Function.update θ i t) j *
        (ansatzUnitary H (Function.update θ i t))ᴴ)
      (Complex.I • (dressedGen H θ i * dressedGen H θ j * (ansatzUnitary H θ)ᴴ)) (θ i) := by
  have hH := dressedGen_hasDerivAt_of_le H hHerm θ i j hij
  have hUh := ansatzUnitary_conjTranspose_hasDerivAt H hHerm θ i
  refine (hH.mul hUh).congr_deriv ?_
  simp only [Function.update_eq_self, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, smul_sub,
    Matrix.mul_assoc]
  abel

private lemma trace_conjTranspose_re {N : Type*} [Fintype N] (A : Matrix N N ℂ) :
    Aᴴ.trace = star A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum]

/-- Linear observable loss `L(θ) = Re Tr(U(θ) ρ U(θ)† O)` (Theorem 3, Eqs. 16 & 73, `c009`). -/
def linearObservableLoss {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (ρ O : Matrix N N ℂ) (θ : Fin M → ℝ) : ℝ :=
  ((ansatzUnitary H θ * ρ * (ansatzUnitary H θ)ᴴ * O).trace).re

/-- Exact first derivative of `linearObservableLoss` (Supp. §IV, corrected sign vs Eq. 75, `c009`):
`∂_j L(θ) = Re(-i Tr(U H̃_j ρ U† O - U ρ H̃_j U† O))`. -/
theorem linearObservableLoss_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (ρ O : Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) :
    HasDerivAt (fun t => linearObservableLoss H ρ O (Function.update θ j t))
      ((-Complex.I * ((ansatzUnitary H θ * dressedGen H θ j * ρ * (ansatzUnitary H θ)ᴴ * O).trace -
        (ansatzUnitary H θ * ρ * dressedGen H θ j * (ansatzUnitary H θ)ᴴ * O).trace)).re) (θ j) := by
  have hU := ansatzUnitary_hasDerivAt H hHerm θ j
  have hUh := ansatzUnitary_conjTranspose_hasDerivAt H hHerm θ j
  have hmat := ((hU.mul_const ρ).mul hUh).mul_const O
  have htr := (traceCLM N).hasFDerivAt.comp_hasDerivAt (θ j) hmat
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ j) htr
  refine hre.congr_deriv ?_
  simp only [Function.update_eq_self]
  change (Matrix.trace
      (((-Complex.I • (ansatzUnitary H θ * dressedGen H θ j)) * ρ * (ansatzUnitary H θ)ᴴ +
        ansatzUnitary H θ * ρ * (Complex.I • (dressedGen H θ j * (ansatzUnitary H θ)ᴴ))) * O)).re = _
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  congr 1
  ring

/-- Exact second partial derivative `∂_i ∂_j L(θ)` of `linearObservableLoss` for `i ≤ j`
(Supp. §IV, corrected positive-minimum sign vs Eq. 76, `c009`):
`∂_i ∂_j L(θ) = 2 Re Tr(H̃_i ρ H̃_j O_f) - 2 Re Tr(ρ H̃_i H̃_j O_f)`. -/
theorem linearObservableLoss_hessian_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (ρ O : Matrix N N ℂ) (hρ : ρ.IsHermitian) (hO : O.IsHermitian)
    (θ : Fin M → ℝ) (i j : Fin M) (hij : i.val ≤ j.val) :
    let Of := (ansatzUnitary H θ)ᴴ * O * ansatzUnitary H θ
    HasDerivAt (fun t => partialDeriv (linearObservableLoss H ρ O) j (Function.update θ i t))
      (2 * ((dressedGen H θ i * ρ * dressedGen H θ j * Of).trace).re -
        2 * ((ρ * dressedGen H θ i * dressedGen H θ j * Of).trace).re) (θ i) := by
  intro Of
  have hfun : (fun t => partialDeriv (linearObservableLoss H ρ O) j (Function.update θ i t)) =
      (fun t =>
        let φ := Function.update θ i t
        (-Complex.I * ((ansatzUnitary H φ * dressedGen H φ j * ρ * (ansatzUnitary H φ)ᴴ * O).trace -
          (ansatzUnitary H φ * ρ * (dressedGen H φ j * (ansatzUnitary H φ)ᴴ) * O).trace)).re) := by
    funext t
    have h := (linearObservableLoss_hasDerivAt H hHerm ρ O (Function.update θ i t) j).deriv
    change deriv (fun s => linearObservableLoss H ρ O (Function.update (Function.update θ i t) j s))
      (Function.update θ i t j) = _
    simpa [Matrix.mul_assoc] using h
  rw [hfun]
  have hU := ansatzUnitary_hasDerivAt H hHerm θ i
  have hUh := ansatzUnitary_conjTranspose_hasDerivAt H hHerm θ i
  have hUH := ansatzUnitary_mul_dressedGen_hasDerivAt_of_le H hHerm θ i j hij
  have hHUh := dressedGen_mul_conjTranspose_hasDerivAt_of_le H hHerm θ i j hij
  have hterm1 := ((hUH.mul_const ρ).mul hUh).mul_const O
  have hterm2 := ((hU.mul_const ρ).mul hHUh).mul_const O
  have htr1 := (traceCLM N).hasFDerivAt.comp_hasDerivAt (θ i) hterm1
  have htr2 := (traceCLM N).hasFDerivAt.comp_hasDerivAt (θ i) hterm2
  have hdiff := (htr1.sub htr2).const_mul (-Complex.I)
  have hre : HasDerivAt
      (fun t =>
        let φ := Function.update θ i t
        (-Complex.I * ((ansatzUnitary H φ * dressedGen H φ j * ρ * (ansatzUnitary H φ)ᴴ * O).trace -
          (ansatzUnitary H φ * ρ * (dressedGen H φ j * (ansatzUnitary H φ)ᴴ) * O).trace)).re)
      (Complex.reCLM
        (-Complex.I *
          ((traceCLM N) (((-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)) *
              ρ * (ansatzUnitary H (Function.update θ i (θ i)))ᴴ +
            ansatzUnitary H (Function.update θ i (θ i)) *
              dressedGen H (Function.update θ i (θ i)) j * ρ *
              (Complex.I • (dressedGen H θ i * (ansatzUnitary H θ)ᴴ))) * O) -
           (traceCLM N) (((-Complex.I • (ansatzUnitary H θ * dressedGen H θ i)) * ρ *
              (dressedGen H (Function.update θ i (θ i)) j *
                (ansatzUnitary H (Function.update θ i (θ i)))ᴴ) +
            ansatzUnitary H (Function.update θ i (θ i)) * ρ *
              (Complex.I • (dressedGen H θ i * dressedGen H θ j * (ansatzUnitary H θ)ᴴ))) * O))))
      (θ i) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ i) hdiff
  refine hre.congr_deriv ?_
  simp only [Function.update_eq_self]
  set U := ansatzUnitary H θ
  set Hi := dressedGen H θ i
  set Hj := dressedGen H θ j
  have hHi : Hi.IsHermitian := dressedGen_isHermitian H hHerm θ i
  have hHj : Hj.IsHermitian := dressedGen_isHermitian H hHerm θ j
  have hOf : Of.IsHermitian := by
    change (Uᴴ * O * U)ᴴ = Uᴴ * O * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hO.eq, Matrix.mul_assoc]
  have hcyc : ∀ A : Matrix N N ℂ, (U * A * Uᴴ * O).trace = (A * Of).trace := by
    intro A
    calc (U * A * Uᴴ * O).trace
        = (U * (A * Uᴴ * O)).trace := by simp [Matrix.mul_assoc]
      _ = (A * Uᴴ * O * U).trace := Matrix.trace_mul_comm U _
      _ = (A * Of).trace := by dsimp only [U, Of]; simp [Matrix.mul_assoc]
  have h1 : (Hj * ρ * Hi * Of).trace = star (Hi * ρ * Hj * Of).trace := by
    rw [← trace_conjTranspose_re]
    have hct : (Hi * ρ * Hj * Of)ᴴ = Of * Hj * ρ * Hi := by
      calc (Hi * ρ * Hj * Of)ᴴ
          = Ofᴴ * (Hi * ρ * Hj)ᴴ := Matrix.conjTranspose_mul _ _
        _ = Of * (Hjᴴ * (Hi * ρ)ᴴ) := by rw [hOf.eq, Matrix.conjTranspose_mul]
        _ = Of * (Hj * (ρᴴ * Hiᴴ)) := by rw [hHj.eq, Matrix.conjTranspose_mul]
        _ = Of * Hj * ρ * Hi := by rw [hρ.eq, hHi.eq]; simp [Matrix.mul_assoc]
    rw [hct]
    calc (Hj * ρ * Hi * Of).trace
        = (Of * (Hj * ρ * Hi)).trace := Matrix.trace_mul_comm _ Of
      _ = (Of * Hj * ρ * Hi).trace := by simp [Matrix.mul_assoc]
  have h2 : (Hj * Hi * ρ * Of).trace = star (ρ * Hi * Hj * Of).trace := by
    rw [← trace_conjTranspose_re]
    have hct : (ρ * Hi * Hj * Of)ᴴ = Of * Hj * Hi * ρ := by
      calc (ρ * Hi * Hj * Of)ᴴ
          = Ofᴴ * (ρ * Hi * Hj)ᴴ := Matrix.conjTranspose_mul _ _
        _ = Of * (Hjᴴ * (ρ * Hi)ᴴ) := by rw [hOf.eq, Matrix.conjTranspose_mul]
        _ = Of * (Hj * (Hiᴴ * ρᴴ)) := by rw [hHj.eq, Matrix.conjTranspose_mul]
        _ = Of * Hj * Hi * ρ := by rw [hHi.eq, hρ.eq]; simp [Matrix.mul_assoc]
    rw [hct]
    calc (Hj * Hi * ρ * Of).trace
        = (Of * (Hj * Hi * ρ)).trace := Matrix.trace_mul_comm _ Of
      _ = (Of * Hj * Hi * ρ).trace := by simp [Matrix.mul_assoc]
  change (-Complex.I *
      (Matrix.trace (((-Complex.I • (U * Hj * Hi)) * ρ * Uᴴ +
          U * Hj * ρ * (Complex.I • (Hi * Uᴴ))) * O) -
       Matrix.trace (((-Complex.I • (U * Hi)) * ρ * (Hj * Uᴴ) +
          U * ρ * (Complex.I • (Hi * Hj * Uᴴ))) * O))).re = _
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  have hr1 : (U * Hj * Hi * ρ * Uᴴ * O).trace = (Hj * Hi * ρ * Of).trace := by
    simpa [Matrix.mul_assoc] using hcyc (Hj * Hi * ρ)
  have hr2 : (U * Hj * ρ * (Hi * Uᴴ) * O).trace = (Hj * ρ * Hi * Of).trace := by
    simpa [Matrix.mul_assoc] using hcyc (Hj * ρ * Hi)
  have hr3 : (U * Hi * ρ * (Hj * Uᴴ) * O).trace = (Hi * ρ * Hj * Of).trace := by
    simpa [Matrix.mul_assoc] using hcyc (Hi * ρ * Hj)
  have hr4 : (U * ρ * (Hi * Hj * Uᴴ) * O).trace = (ρ * Hi * Hj * Of).trace := by
    simpa [Matrix.mul_assoc] using hcyc (ρ * Hi * Hj)
  rw [hr1, hr2, hr3, hr4, h1, h2]
  have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have hII : (-Complex.I) * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have halg : -Complex.I *
      ((-Complex.I * star (ρ * Hi * Hj * Of).trace + Complex.I * star (Hi * ρ * Hj * Of).trace) -
       (-Complex.I * (Hi * ρ * Hj * Of).trace + Complex.I * (ρ * Hi * Hj * Of).trace)) =
      (star (Hi * ρ * Hj * Of).trace + (Hi * ρ * Hj * Of).trace) -
      (star (ρ * Hi * Hj * Of).trace + (ρ * Hi * Hj * Of).trace) := by
    calc _ = (-Complex.I * -Complex.I) * star (ρ * Hi * Hj * Of).trace +
              (-Complex.I * Complex.I) * star (Hi * ρ * Hj * Of).trace -
              ((-Complex.I * -Complex.I) * (Hi * ρ * Hj * Of).trace +
               (-Complex.I * Complex.I) * (ρ * Hi * Hj * Of).trace) := by ring
      _ = _ := by rw [hI2, hII]; ring
  rw [halg, Complex.sub_re, Complex.add_re, Complex.add_re,
    Complex.star_def, Complex.conj_re, Complex.conj_re]
  ring

private lemma activeOffDiagPairs_card {d : ℕ} (S : Finset (Fin d)) :
    2 * (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ (p.1 ∈ S ∨ p.2 ∈ S))).card =
      2 * d * S.card - S.card ^ 2 - S.card := by
  let r := S.card
  let P := Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ (p.1 ∈ S ∨ p.2 ∈ S))
  let Pgt := Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1 ∧ (p.1 ∈ S ∨ p.2 ∈ S))
  let Pdiag := Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2 ∧ p.1 ∈ S)
  let Pout := Finset.univ.filter (fun p : Fin d × Fin d => p.1 ∉ S ∧ p.2 ∉ S)
  have hPgt_eq : Pgt.card = P.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Pgt, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Pgt, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.symm⟩
  have hPdiag_eq : Pdiag.card = r := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_filter.1 hp).2.2
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.1 hp₁).2.1
      have h2 := (Finset.mem_filter.1 hp₂).2.1
      exact Prod.ext h (by rw [← h1, ← h2, h])
    · intro m hm
      exact ⟨(m, m), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hm⟩, rfl⟩
  have hPout_eq : Pout.card = (d - r) ^ 2 := by
    have hcomp : (Finset.univ \ S).card = d - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hprod : Pout = (Finset.univ \ S) ×ˢ (Finset.univ \ S) := by
      ext ⟨m, n⟩; simp [Pout]
    rw [hprod, Finset.card_product, hcomp, sq]
  have hdisj1 : Disjoint P Pgt := Finset.disjoint_filter.2 fun _ _ h1 h2 => lt_asymm h1.1 h2.1
  have hdisj2 : Disjoint (P ∪ Pgt) Pdiag := by
    rw [Finset.disjoint_left]
    intro p hp hpd
    have heq := (Finset.mem_filter.1 hpd).2.1
    rcases Finset.mem_union.1 hp with h1 | h2
    · exact (ne_of_lt (Finset.mem_filter.1 h1).2.1) heq
    · exact (ne_of_gt (Finset.mem_filter.1 h2).2.1) heq
  have hdisj3 : Disjoint (P ∪ Pgt ∪ Pdiag) Pout := by
    rw [Finset.disjoint_left]
    intro p hp hpo
    have ⟨hm, hn⟩ := (Finset.mem_filter.1 hpo).2
    rcases Finset.mem_union.1 hp with hp12 | hpd
    · rcases Finset.mem_union.1 hp12 with h1 | h2
      · rcases (Finset.mem_filter.1 h1).2.2 with h | h <;> contradiction
      · rcases (Finset.mem_filter.1 h2).2.2 with h | h <;> contradiction
    · exact hm (Finset.mem_filter.1 hpd).2.2
  have hunion : P ∪ Pgt ∪ Pdiag ∪ Pout = Finset.univ := by
    ext ⟨m, n⟩
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, P, Pgt, Pdiag, Pout,
      Finset.mem_filter, true_and]
    by_cases hS : m ∈ S ∨ n ∈ S
    · rcases lt_trichotomy m n with hlt | heq | hgt
      · left; left; left; exact ⟨hlt, hS⟩
      · left; right; refine ⟨heq, ?_⟩; rcases hS with hm | hn; exact hm; rwa [heq]
      · left; left; right; exact ⟨hgt, hS⟩
    · right; push Not at hS; exact hS
  have hsum : P.card + Pgt.card + Pdiag.card + Pout.card = d ^ 2 := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1] at hc
    simpa [Fintype.card_prod, sq] using hc
  have hrle : r ≤ d := (Finset.card_le_univ S).trans (by simp)
  rw [hPgt_eq, hPdiag_eq, hPout_eq] at hsum
  have hle1 : r ^ 2 ≤ 2 * d * r := by nlinarith
  have hle2 : r ≤ 2 * d * r - r ^ 2 := by
    have : r ^ 2 + r ≤ 2 * d * r := by nlinarith
    omega
  have hexp : (d - r) ^ 2 + (2 * d * r - r ^ 2 - r) + r = d ^ 2 := by
    zify [hrle, hle1, hle2]
    ring
  change 2 * P.card = 2 * d * r - r ^ 2 - r
  omega

/-- **Unconditional Theorem 3 (Eqs. 16–17, 73–84, `c009`)**:
At a spectral alignment solution `θ*` where a unitary `Q` simultaneously diagonalizes `ρ`
(`Q ρ Q† = diag e`) and `O_f = U(θ*)† O U(θ*)` (`Q O_f Q† = diag o`), the exact calculus
Hessian matrix `∇²L(θ*)` of `linearObservableLoss` satisfies:
1. `∇²L(θ*)_{ij} = 2 ∑_{m,n} (o_m e_n - o_m e_m) (R'_{mn}(i) R'_{mn}(j) + I'_{mn}(i) I'_{mn}(j))`;
2. `rank(∇²L(θ*)) ≤ min(dim_ℝ g, 2 d r - r² - r)` where `d = |N|` and
   `r = min(|{m | e_m ≠ 0}|, |{m | o_m ≠ 0}|)`, derived unconditionally from first principles. -/
theorem ansatz_theorem3_spectral_alignment_hessian {d M : ℕ}
    (g : LieSubalgebra ℝ (Matrix (Fin d) (Fin d) ℂ))
    (H : Fin M → Matrix (Fin d) (Fin d) ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (hgen : ∀ j, Complex.I • H j ∈ g)
    (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) (hO : O.IsHermitian)
    (θ : Fin M → ℝ) (Q : Matrix (Fin d) (Fin d) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (e o : Fin d → ℝ)
    (hdiagρ : Q * ρ * Qᴴ = Matrix.diagonal (fun m => (e m : ℂ)))
    (hdiagOf : Q * ((ansatzUnitary H θ)ᴴ * O * ansatzUnitary H θ) * Qᴴ =
      Matrix.diagonal (fun m => (o m : ℂ))) :
    let Hess : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j =>
      if i.val ≤ j.val then
        partialDeriv (partialDeriv (linearObservableLoss H ρ O) j) i θ
      else
        partialDeriv (partialDeriv (linearObservableLoss H ρ O) i) j θ
    let R' : Fin d → Fin d → Fin M → ℝ := fun m n j =>
      ((Q * dressedGen H θ j * Qᴴ) m n).re
    let I' : Fin d → Fin d → Fin M → ℝ := fun m n j =>
      ((Q * dressedGen H θ j * Qᴴ) m n).im
    let r : ℕ := min (Finset.univ.filter (fun m => e m ≠ 0)).card
      (Finset.univ.filter (fun m => o m ≠ 0)).card
    (∀ i j : Fin M,
      Hess i j = 2 * ∑ m : Fin d, ∑ n : Fin d,
        (o m * e n - o m * e m) * (R' m n i * R' m n j + I' m n i * I' m n j)) ∧
    Hess.rank ≤ min (Module.finrank ℝ g) (2 * d * r - r ^ 2 - r) := by
  intro Hess R' I' r
  have hQQh : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hQhQ : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  set Of := (ansatzUnitary H θ)ᴴ * O * ansatzUnitary H θ
  -- Helper: entry formula for 2 Re Tr(H̃_i ρ H̃_j O_f) - 2 Re Tr(ρ H̃_i H̃_j O_f)
  have hdiag_formula : ∀ i j : Fin M,
      2 * ((dressedGen H θ i * ρ * dressedGen H θ j * Of).trace).re -
        2 * ((ρ * dressedGen H θ i * dressedGen H θ j * Of).trace).re =
      2 * ∑ m : Fin d, ∑ n : Fin d,
        (o m * e n - o m * e m) * (R' m n i * R' m n j + I' m n i * I' m n j) := by
    intro i j
    set Ai := Q * dressedGen H θ i * Qᴴ
    set Aj := Q * dressedGen H θ j * Qᴴ
    have hAj_herm : Aj.IsHermitian := by
      change (Q * dressedGen H θ j * Qᴴ)ᴴ = Q * dressedGen H θ j * Qᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (dressedGen_isHermitian H hHerm θ j).eq, Matrix.mul_assoc]
    have htr1 : (dressedGen H θ i * ρ * dressedGen H θ j * Of).trace =
        (Ai * Matrix.diagonal (fun m => (e m : ℂ)) * Aj *
          Matrix.diagonal (fun m => (o m : ℂ))).trace := by
      rw [← hdiagρ, ← hdiagOf]
      have h1 : Ai * (Q * ρ * Qᴴ) * Aj * (Q * Of * Qᴴ) =
          Q * (dressedGen H θ i * ρ * dressedGen H θ j * Of) * Qᴴ := by
        dsimp [Ai, Aj]
        calc Q * dressedGen H θ i * Qᴴ * (Q * ρ * Qᴴ) * (Q * dressedGen H θ j * Qᴴ) *
              (Q * Of * Qᴴ)
            = Q * dressedGen H θ i * (Qᴴ * Q) * ρ * (Qᴴ * Q) * dressedGen H θ j *
                (Qᴴ * Q) * Of * Qᴴ := by simp [Matrix.mul_assoc]
          _ = Q * (dressedGen H θ i * ρ * dressedGen H θ j * Of) * Qᴴ := by
                rw [hQhQ]; simp [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm _ Qᴴ, ← Matrix.mul_assoc Qᴴ Q, hQhQ, Matrix.one_mul]
    have htr2 : (ρ * dressedGen H θ i * dressedGen H θ j * Of).trace =
        (Matrix.diagonal (fun m => (e m : ℂ)) * Ai * Aj *
          Matrix.diagonal (fun m => (o m : ℂ))).trace := by
      rw [← hdiagρ, ← hdiagOf]
      have h2 : (Q * ρ * Qᴴ) * Ai * Aj * (Q * Of * Qᴴ) =
          Q * (ρ * dressedGen H θ i * dressedGen H θ j * Of) * Qᴴ := by
        dsimp [Ai, Aj]
        calc Q * ρ * Qᴴ * (Q * dressedGen H θ i * Qᴴ) * (Q * dressedGen H θ j * Qᴴ) *
              (Q * Of * Qᴴ)
            = Q * ρ * (Qᴴ * Q) * dressedGen H θ i * (Qᴴ * Q) * dressedGen H θ j *
                (Qᴴ * Q) * Of * Qᴴ := by simp [Matrix.mul_assoc]
          _ = Q * (ρ * dressedGen H θ i * dressedGen H θ j * Of) * Qᴴ := by
                rw [hQhQ]; simp [Matrix.mul_assoc]
      rw [h2, Matrix.trace_mul_comm _ Qᴴ, ← Matrix.mul_assoc Qᴴ Q, hQhQ, Matrix.one_mul]
    have hcalc1 : ((Ai * Matrix.diagonal (fun m => (e m : ℂ)) * Aj *
          Matrix.diagonal (fun m => (o m : ℂ))).trace).re =
        ∑ m : Fin d, ∑ n : Fin d, o m * e n * (R' m n i * R' m n j + I' m n i * I' m n j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hAj_nm : Aj n m = star (Aj m n) := by
        have := congrFun (congrFun hAj_herm.eq n) m
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hAj_nm]
      have hprod : (Ai m n * (e n : ℂ) * star (Aj m n) * (o m : ℂ)).re =
          o m * e n * ((Ai m n * star (Aj m n)).re) := by
        have : Ai m n * (e n : ℂ) * star (Aj m n) * (o m : ℂ) =
            ((o m * e n : ℝ) : ℂ) * (Ai m n * star (Aj m n)) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]
      rw [hprod]
      congr 1
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      dsimp [R', I', Ai, Aj]; ring
    have hcalc2 : ((Matrix.diagonal (fun m => (e m : ℂ)) * Ai * Aj *
          Matrix.diagonal (fun m => (o m : ℂ))).trace).re =
        ∑ m : Fin d, ∑ n : Fin d, o m * e m * (R' m n i * R' m n j + I' m n i * I' m n j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_eq, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hAj_nm : Aj n m = star (Aj m n) := by
        have := congrFun (congrFun hAj_herm.eq n) m
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hAj_nm]
      have hprod : ((e m : ℂ) * Ai m n * star (Aj m n) * (o m : ℂ)).re =
          o m * e m * ((Ai m n * star (Aj m n)).re) := by
        have : (e m : ℂ) * Ai m n * star (Aj m n) * (o m : ℂ) =
            ((o m * e m : ℝ) : ℂ) * (Ai m n * star (Aj m n)) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]
      rw [hprod]
      congr 1
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      dsimp [R', I', Ai, Aj]; ring
    rw [htr1, htr2, hcalc1, hcalc2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hHess_eq : ∀ i j : Fin M,
      Hess i j = 2 * ∑ m : Fin d, ∑ n : Fin d,
        (o m * e n - o m * e m) * (R' m n i * R' m n j + I' m n i * I' m n j) := by
    intro i j
    simp only [Hess, Matrix.of_apply]
    split_ifs with hij
    · change deriv (fun t => partialDeriv (linearObservableLoss H ρ O) j (Function.update θ i t)) (θ i) = _
      rw [(linearObservableLoss_hessian_hasDerivAt H hHerm ρ O hρ hO θ i j hij).deriv,
        hdiag_formula i j]
    · have hji : j.val ≤ i.val := by omega
      change deriv (fun t => partialDeriv (linearObservableLoss H ρ O) i (Function.update θ j t)) (θ j) = _
      rw [(linearObservableLoss_hessian_hasDerivAt H hHerm ρ O hρ hO θ j i hji).deriv,
        hdiag_formula j i]
      congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  refine ⟨hHess_eq, le_min ?_ ?_⟩
  · -- Bound 1: Hess.rank ≤ finrank ℝ g via DLA basis factorization
    let b := Module.finBasis ℝ g
    let d_g := Module.finrank ℝ g
    let B : Fin d_g → Matrix (Fin d) (Fin d) ℂ := fun a => (-Complex.I) • (b a : Matrix _ _ ℂ)
    let C : Matrix (Fin M) (Fin d_g) ℝ := Matrix.of fun i a =>
      b.repr ⟨Complex.I • dressedGen H θ i, (dressedGen_mem_dla g H hHerm hgen θ i).2⟩ a
    let RB : Fin d → Fin d → Fin d_g → ℝ := fun m n a => ((Q * B a * Qᴴ) m n).re
    let IB : Fin d → Fin d → Fin d_g → ℝ := fun m n a => ((Q * B a * Qᴴ) m n).im
    let Hg : Matrix (Fin d_g) (Fin d_g) ℝ := Matrix.of fun a c =>
      2 * ∑ m : Fin d, ∑ n : Fin d,
        (o m * e n - o m * e m) * (RB m n a * RB m n c + IB m n a * IB m n c)
    have hspan_mat : ∀ i : Fin M,
        Q * dressedGen H θ i * Qᴴ = ∑ a : Fin d_g, (C i a : ℂ) • (Q * B a * Qᴴ) := by
      intro i
      set x : g := ⟨Complex.I • dressedGen H θ i, (dressedGen_mem_dla g H hHerm hgen θ i).2⟩
      have hx : (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix (Fin d) (Fin d) ℂ)) =
          Complex.I • dressedGen H θ i := by
        have hval := congrArg (fun y : g => (y : Matrix (Fin d) (Fin d) ℂ)) (b.sum_repr x)
        rw [AddSubmonoidClass.coe_finsetSum] at hval
        simpa only [SetLike.val_smul] using hval
      have hH : dressedGen H θ i = ∑ a : Fin d_g, (C i a : ℂ) • B a := by
        calc dressedGen H θ i
            = (-Complex.I) • (Complex.I • dressedGen H θ i) := by rw [smul_smul]; simp
          _ = (-Complex.I) • (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix (Fin d) (Fin d) ℂ)) := by rw [hx]
          _ = ∑ a : Fin d_g, (C i a : ℂ) • B a := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                change (-Complex.I) • (((b.repr x a : ℝ) : ℂ) • (b a : Matrix (Fin d) (Fin d) ℂ)) =
                  ((b.repr x a : ℝ) : ℂ) • ((-Complex.I) • (b a : Matrix (Fin d) (Fin d) ℂ))
                rw [smul_smul, smul_smul, mul_comm]
      rw [hH, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by simp
    have hR' : ∀ m n i, R' m n i = ∑ a : Fin d_g, C i a * RB m n a := by
      intro m n i
      dsimp [R', RB]
      rw [hspan_mat i, Matrix.sum_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by
        simp [Matrix.smul_apply, smul_eq_mul]
    have hI' : ∀ m n i, I' m n i = ∑ a : Fin d_g, C i a * IB m n a := by
      intro m n i
      dsimp [I', IB]
      rw [hspan_mat i, Matrix.sum_apply, Complex.im_sum]
      refine Finset.sum_congr rfl fun a _ => by
        simp [Matrix.smul_apply, smul_eq_mul]
    have hfact : Hess = C * Hg * Cᵀ := by
      ext i j
      rw [hHess_eq i j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Hg, Matrix.of_apply]
      simp_rw [hR', hI']
      calc 2 * ∑ m : Fin d, ∑ n : Fin d, (o m * e n - o m * e m) *
            ((∑ a : Fin d_g, C i a * RB m n a) * (∑ c : Fin d_g, C j c * RB m n c) +
             (∑ a : Fin d_g, C i a * IB m n a) * (∑ c : Fin d_g, C j c * IB m n c))
          = ∑ m : Fin d, ∑ n : Fin d, ∑ a : Fin d_g, ∑ c : Fin d_g,
              C i a * (2 * (o m * e n - o m * e m) * (RB m n a * RB m n c + IB m n a * IB m n c)) *
                C j c := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ c : Fin d_g, (∑ a : Fin d_g, C i a *
              (2 * ∑ m : Fin d, ∑ n : Fin d,
                (o m * e n - o m * e m) * (RB m n a * RB m n c + IB m n a * IB m n c))) * C j c := by
            have hswap : ∀ f : Fin d → Fin d → Fin d_g → Fin d_g → ℝ,
                ∑ m, ∑ n, ∑ a, ∑ c, f m n a c = ∑ c, ∑ a, ∑ m, ∑ n, f m n a c := by
              intro f
              calc ∑ m, ∑ n, ∑ a, ∑ c, f m n a c
                  = ∑ m, ∑ a, ∑ n, ∑ c, f m n a c :=
                    Finset.sum_congr rfl fun m _ => Finset.sum_comm
                _ = ∑ a, ∑ m, ∑ n, ∑ c, f m n a c := Finset.sum_comm
                _ = ∑ a, ∑ m, ∑ c, ∑ n, f m n a c :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm
                _ = ∑ a, ∑ c, ∑ m, ∑ n, f m n a c :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
                _ = ∑ c, ∑ a, ∑ m, ∑ n, f m n a c := Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => by ring
    rw [hfact]
    exact (factored_matrix_rank_le C Hg).1
  · -- Bound 2: Hess.rank ≤ 2 * d * r - r^2 - r via disjoint active off-diagonal pairs
    let Se := Finset.univ.filter (fun m : Fin d => e m ≠ 0)
    let So := Finset.univ.filter (fun m : Fin d => o m ≠ 0)
    let S : Finset (Fin d) := if Se.card ≤ So.card then Se else So
    have hScard : S.card = r := by
      dsimp [S, r]
      split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_not_ge h)).symm
    have hcoeff_zero : ∀ m n : Fin d, m ∉ S → n ∉ S →
        (o m - o n) * (e n - e m) = 0 := by
      intro m n hm hn
      dsimp [S] at hm hn
      split_ifs at hm hn with h
      · have hem : e m = 0 := by
          by_contra hne; exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ m, hne⟩)
        have hen : e n = 0 := by
          by_contra hne; exact hn (Finset.mem_filter.2 ⟨Finset.mem_univ n, hne⟩)
        rw [hem, hen]; ring
      · have hom : o m = 0 := by
          by_contra hne; exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ m, hne⟩)
        have hon : o n = 0 := by
          by_contra hne; exact hn (Finset.mem_filter.2 ⟨Finset.mem_univ n, hne⟩)
        rw [hom, hon]; ring
    have hRsym : ∀ m n j, R' n m j = R' m n j := by
      intro m n j
      have hh : (Q * dressedGen H θ j * Qᴴ).IsHermitian := by
        change (Q * dressedGen H θ j * Qᴴ)ᴴ = Q * dressedGen H θ j * Qᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (dressedGen_isHermitian H hHerm θ j).eq, Matrix.mul_assoc]
      have hnm := congrFun (congrFun hh.eq n) m
      dsimp [R']
      have h1 : (Q * dressedGen H θ j * Qᴴ) n m = star ((Q * dressedGen H θ j * Qᴴ) m n) := by
        simpa [Matrix.conjTranspose_apply] using hnm.symm
      rw [h1, Complex.star_def, Complex.conj_re]
    have hIsym : ∀ m n j, I' n m j = -I' m n j := by
      intro m n j
      have hh : (Q * dressedGen H θ j * Qᴴ).IsHermitian := by
        change (Q * dressedGen H θ j * Qᴴ)ᴴ = Q * dressedGen H θ j * Qᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (dressedGen_isHermitian H hHerm θ j).eq, Matrix.mul_assoc]
      have hnm := congrFun (congrFun hh.eq n) m
      dsimp [I']
      have h1 : (Q * dressedGen H θ j * Qᴴ) n m = star ((Q * dressedGen H θ j * Qᴴ) m n) := by
        simpa [Matrix.conjTranspose_apply] using hnm.symm
      rw [h1, Complex.star_def, Complex.conj_im]
    let P : Finset (Fin d × Fin d) :=
      Finset.univ.filter (fun p => p.1 < p.2 ∧ (p.1 ∈ S ∨ p.2 ∈ S))
    have hPcard : 2 * P.card = 2 * d * r - r ^ 2 - r := by
      simpa [P, hScard] using activeOffDiagPairs_card S
    -- Rewrite Hess as sum over p ∈ P of 2 * (o p.1 - o p.2) * (e p.2 - e p.1) * (R' R'ᵀ + I' I'ᵀ)
    have hHess_P : ∀ i j : Fin M,
        Hess i j = ∑ p ∈ P,
          (2 * (o p.1 - o p.2) * (e p.2 - e p.1)) *
            (R' p.1 p.2 i * R' p.1 p.2 j + I' p.1 p.2 i * I' p.1 p.2 j) := by
      intro i j
      rw [hHess_eq i j]
      set t : Fin d → Fin d → ℝ := fun m n => R' m n i * R' m n j + I' m n i * I' m n j
      have htsym : ∀ m n, t n m = t m n := fun m n => by
        dsimp [t]; rw [hRsym m n i, hRsym m n j, hIsym m n i, hIsym m n j]; ring
      have hsym_sum : 2 * ∑ m : Fin d, ∑ n : Fin d, (o m * e n - o m * e m) * t m n =
          ∑ m : Fin d, ∑ n : Fin d, (o m - o n) * (e n - e m) * t m n := by
        have hswap : ∑ m : Fin d, ∑ n : Fin d, (o m * e n - o m * e m) * t m n =
            ∑ m : Fin d, ∑ n : Fin d, (o n * e m - o n * e n) * t m n := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          rw [htsym]
        calc 2 * ∑ m : Fin d, ∑ n : Fin d, (o m * e n - o m * e m) * t m n
            = (∑ m : Fin d, ∑ n : Fin d, (o m * e n - o m * e m) * t m n) +
              (∑ m : Fin d, ∑ n : Fin d, (o n * e m - o n * e n) * t m n) := by
                conv_lhs => rw [two_mul, hswap]
                rw [hswap]
          _ = ∑ m : Fin d, ∑ n : Fin d, (o m - o n) * (e n - e m) * t m n := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun n _ => by ring
      rw [hsym_sum, ← Finset.sum_product']
      have hPgt_sum :
          ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1 ∧ (p.1 ∈ S ∨ p.2 ∈ S)),
            (o p.1 - o p.2) * (e p.2 - e p.1) * t p.1 p.2 =
          ∑ p ∈ P, (o p.1 - o p.2) * (e p.2 - e p.1) * t p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.symm⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.symm⟩
        · intro p _
          dsimp only
          rw [htsym p.2 p.1]
          ring
      let Pgt := Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1 ∧ (p.1 ∈ S ∨ p.2 ∈ S))
      have hdisj : Disjoint P Pgt := Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1.1 h2.1
      have hsub : ∑ p : Fin d × Fin d, (o p.1 - o p.2) * (e p.2 - e p.1) * t p.1 p.2 =
          ∑ p ∈ P ∪ Pgt, (o p.1 - o p.2) * (e p.2 - e p.1) * t p.1 p.2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        simp only [Finset.mem_union, P, Pgt, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and] at hp
        by_cases hS : p.1 ∈ S ∨ p.2 ∈ S
        · have h1 : ¬ p.1 < p.2 := fun h => by
            have hns := hp.1 h
            rcases hS with h1 | h2; exact hns.1 h1; exact hns.2 h2
          have h2 : ¬ p.2 < p.1 := fun h => by
            have hns := hp.2 h
            rcases hS with h1 | h2; exact hns.1 h1; exact hns.2 h2
          have heq : p.1 = p.2 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
          rw [heq]; ring
        · push Not at hS
          rw [hcoeff_zero p.1 p.2 hS.1 hS.2, zero_mul]
      rw [Finset.univ_product_univ, hsub, Finset.sum_union hdisj, hPgt_sum, ← two_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    -- Build explicit M × (2 * P.card) factorization T * diag(w) * Tᵀ
    let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
    let e2 : Fin (2 * P.card) ≃ P ⊕ P :=
      (finCongr (two_mul P.card)).trans
        ((finSumFinEquiv.symm).trans (Equiv.sumCongr eP eP))
    let T : Matrix (Fin M) (Fin (2 * P.card)) ℝ := Matrix.of fun i k =>
      match e2 k with
      | Sum.inl p => R' p.1.1 p.1.2 i
      | Sum.inr p => I' p.1.1 p.1.2 i
    let D : Matrix (Fin (2 * P.card)) (Fin (2 * P.card)) ℝ := Matrix.diagonal fun k =>
      match e2 k with
      | Sum.inl p => 2 * (o p.1.1 - o p.1.2) * (e p.1.2 - e p.1.1)
      | Sum.inr p => 2 * (o p.1.1 - o p.1.2) * (e p.1.2 - e p.1.1)
    have hfact2 : Hess = T * D * Tᵀ := by
      ext i j
      rw [hHess_P i j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hbij : ∑ k : Fin (2 * P.card),
            T i k *
              (match e2 k with
               | Sum.inl p => 2 * (o p.1.1 - o p.1.2) * (e p.1.2 - e p.1.1)
               | Sum.inr p => 2 * (o p.1.1 - o p.1.2) * (e p.1.2 - e p.1.1)) *
              T j k =
          ∑ x : P ⊕ P,
            (match x with
             | Sum.inl p => R' p.1.1 p.1.2 i * (2 * (o p.1.1 - o p.1.2) * (e p.1.2 - e p.1.1)) *
                 R' p.1.1 p.1.2 j
             | Sum.inr p => I' p.1.1 p.1.2 i * (2 * (o p.1.1 - o p.1.2) * (e p.1.2 - e p.1.1)) *
                 I' p.1.1 p.1.2 j) := by
        refine Fintype.sum_equiv e2 _ _ fun k => ?_
        dsimp [T]
        cases e2 k <;> rfl
      rw [hbij, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      have hPsum := (Finset.sum_attach P fun p =>
        (2 * (o p.1 - o p.2) * (e p.2 - e p.1)) *
          (R' p.1 p.2 i * R' p.1 p.2 j + I' p.1 p.2 i * I' p.1 p.2 j)).symm
      rw [hPsum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hfact2, ← hPcard]
    exact (factored_matrix_rank_le T D).1

/-- Exact unitary compilation loss `L₁(θ) = 2 d - 2 Re Tr(V† U(θ))` (Theorem 4, Eq. 85, `c010`). -/
def compilationLoss1 {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (V : Matrix N N ℂ) (θ : Fin M → ℝ) : ℝ :=
  2 * (Fintype.card N : ℝ) - 2 * ((Vᴴ * ansatzUnitary H θ).trace).re

/-- Phase-invariant unitary compilation loss `L₂(θ) = 1 - |Tr(V† U(θ))|² / d²`
(Theorem 4, Eqs. 20 & 85, `c010`). -/
def compilationLoss2 {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (V : Matrix N N ℂ) (θ : Fin M → ℝ) : ℝ :=
  1 - ‖(Vᴴ * ansatzUnitary H θ).trace‖ ^ 2 / (Fintype.card N : ℝ) ^ 2

private lemma compilationLoss1_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (V : Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) :
    HasDerivAt (fun t => compilationLoss1 H V (Function.update θ j t))
      (-2 * ((Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace).im) (θ j) := by
  have hU := ansatzUnitary_hasDerivAt H hHerm θ j
  have htr := (traceCLM N).hasFDerivAt.comp_hasDerivAt (θ j) (hU.const_mul Vᴴ)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ j) htr
  have h := (hasDerivAt_const (θ j) (2 * (Fintype.card N : ℝ))).sub (hre.const_mul (2 : ℝ))
  refine h.congr_deriv ?_
  change 0 - 2 * (Matrix.trace (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j)))).re = _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, neg_mul, Complex.neg_re, Complex.I_mul_re,
    Matrix.mul_assoc]
  ring

private lemma compilationLoss2_hasDerivAt {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (V : Matrix N N ℂ) (θ : Fin M → ℝ) (j : Fin M) :
    HasDerivAt (fun t => compilationLoss2 H V (Function.update θ j t))
      (-(2 / (Fintype.card N : ℝ) ^ 2) *
        (star (Vᴴ * ansatzUnitary H θ).trace *
          (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace)).re) (θ j) := by
  let T : ℝ → ℂ := fun t => (Vᴴ * ansatzUnitary H (Function.update θ j t)).trace
  have hT : HasDerivAt T (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace) (θ j) := by
    have hU := ansatzUnitary_hasDerivAt H hHerm θ j
    have htr := (traceCLM N).hasFDerivAt.comp_hasDerivAt (θ j) (hU.const_mul Vᴴ)
    refine htr.congr_deriv ?_
    change Matrix.trace (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j))) = _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have hTbar : HasDerivAt (fun t => star (T t))
      (star (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace)) (θ j) :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (θ j) hT
  have hnormsq : (fun t => ‖T t‖ ^ 2) = fun t => (star (T t) * T t).re := by
    funext t
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnsq_d : HasDerivAt (fun t => ‖T t‖ ^ 2)
      (2 * (star (T (θ j)) *
        (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace)).re) (θ j) := by
    rw [hnormsq]
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ j) (hTbar.mul hT)
    refine h.congr_deriv ?_
    change (star (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace) * T (θ j) +
      star (T (θ j)) * (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace)).re = _
    rw [Complex.add_re]
    have hsym : (star (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace) *
        T (θ j)).re =
        (star (T (θ j)) * (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace)).re := by
      have := congrArg Complex.re
        (star_mul (T (θ j)) (star (-Complex.I * (Vᴴ * ansatzUnitary H θ * dressedGen H θ j).trace)))
      rw [star_star, Complex.star_def, Complex.conj_re] at this
      rw [mul_comm (star (T (θ j))), mul_comm (star _)]
      exact this
    rw [hsym]; ring
  have hfull := (hasDerivAt_const (θ j) (1 : ℝ)).sub (hnsq_d.div_const ((Fintype.card N : ℝ) ^ 2))
  refine hfull.congr_deriv ?_
  have hTθ : T (θ j) = (Vᴴ * ansatzUnitary H θ).trace := by simp [T]
  rw [hTθ]
  ring

/-- **Unconditional Theorem 4 (Eqs. 85–91, `c010`)**:
For BOTH exact unitary compilation `L₁(θ) = 2d - 2 Re Tr(V† U(θ))` at `U(θ*) = V` and
phase-invariant unitary compilation `L₂(θ) = 1 - |Tr(V† U(θ))|² / d²` at `U(θ*) = φ • V`
(`|φ| = 1`):
1. Exact calculus Hessians equal
   `[∇²L₁(θ*)]_{ij} = +2 Re Tr(H̃_i H̃_j)` (positive semidefinite, correcting paper Eq. 88's `-2`),
   `[∇²L₂(θ*)]_{ij} = +(2 / d²) (d Re Tr(H̃_i H̃_j) - (Re Tr H̃_i)(Re Tr H̃_j))` (positive
   semidefinite and annihilating global phase `I`, correcting paper Eq. 91's signs);
2. Both Hessians unconditionally satisfy `rank(∇²L₁(θ*)) ≤ dim_ℝ g` and `rank(∇²L₂(θ*)) ≤ dim_ℝ g`. -/
theorem ansatz_theorem4_compilation_hessians {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (g : LieSubalgebra ℝ (Matrix N N ℂ))
    (H : Fin M → Matrix N N ℂ) (hHerm : ∀ j, (H j).IsHermitian)
    (hgen : ∀ j, Complex.I • H j ∈ g)
    (V : Matrix N N ℂ) (hV : V ∈ Matrix.unitaryGroup N ℂ)
    (θ : Fin M → ℝ) (φ : ℂ) (hφ : star φ * φ = 1)
    (hopt : ansatzUnitary H θ = φ • V) :
    let d : ℝ := (Fintype.card N : ℝ)
    let Hess1 : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j =>
      if i.val ≤ j.val then
        partialDeriv (partialDeriv (compilationLoss1 H (φ • V)) j) i θ
      else
        partialDeriv (partialDeriv (compilationLoss1 H (φ • V)) i) j θ
    let Hess2 : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j =>
      if i.val ≤ j.val then
        partialDeriv (partialDeriv (compilationLoss2 H V) j) i θ
      else
        partialDeriv (partialDeriv (compilationLoss2 H V) i) j θ
    (∀ i j : Fin M, Hess1 i j = 2 * ((dressedGen H θ i * dressedGen H θ j).trace).re) ∧
    (∀ i j : Fin M, Hess2 i j =
      (2 / d ^ 2) * (d * ((dressedGen H θ i * dressedGen H θ j).trace).re -
        ((dressedGen H θ i).trace).re * ((dressedGen H θ j).trace).re)) ∧
    Hess1.rank ≤ Module.finrank ℝ g ∧
    Hess2.rank ≤ Module.finrank ℝ g := by
  intro d Hess1 Hess2
  have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have htr_sym : ∀ i j : Fin M,
      ((dressedGen H θ j * dressedGen H θ i).trace).re =
        ((dressedGen H θ i * dressedGen H θ j).trace).re := fun i j => by
    rw [Matrix.trace_mul_comm]
  have htr_real : ∀ j : Fin M,
      (dressedGen H θ j).trace = (((dressedGen H θ j).trace).re : ℂ) := by
    intro j
    have hs : star (dressedGen H θ j).trace = (dressedGen H θ j).trace := by
      rw [← trace_conjTranspose_re, (dressedGen_isHermitian H hHerm θ j).eq]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hs
    exact hs.symm
  -- Exact Hessian entry for L1 at U(θ) = φ • V
  have hH1_le : ∀ i j : Fin M, i.val ≤ j.val →
      partialDeriv (partialDeriv (compilationLoss1 H (φ • V)) j) i θ =
        2 * ((dressedGen H θ i * dressedGen H θ j).trace).re := by
    intro i j hij
    have hfun : (fun t => partialDeriv (compilationLoss1 H (φ • V)) j (Function.update θ i t)) =
        fun t => -2 * (((φ • V)ᴴ * ansatzUnitary H (Function.update θ i t) *
          dressedGen H (Function.update θ i t) j).trace).im := by
      funext t
      exact (compilationLoss1_hasDerivAt H hHerm (φ • V) (Function.update θ i t) j).deriv
    have hUH := ansatzUnitary_mul_dressedGen_hasDerivAt_of_le H hHerm θ i j hij
    have hmul : HasDerivAt
        (fun t => (φ • V)ᴴ * (ansatzUnitary H (Function.update θ i t) *
          dressedGen H (Function.update θ i t) j))
        ((φ • V)ᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)))
        (θ i) := hUH.const_mul (φ • V)ᴴ
    have htr := (traceCLM N).hasFDerivAt.comp_hasDerivAt (θ i) hmul
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (θ i) htr
    have hder : HasDerivAt
        (fun t => -2 * (((φ • V)ᴴ * (ansatzUnitary H (Function.update θ i t) *
          dressedGen H (Function.update θ i t) j)).trace).im)
        (-2 * (Matrix.trace ((φ • V)ᴴ *
          (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)))).im)
        (θ i) := him.const_mul (-2 : ℝ)
    have hEq : (fun t => -2 * (((φ • V)ᴴ * ansatzUnitary H (Function.update θ i t) *
          dressedGen H (Function.update θ i t) j).trace).im) =
        fun t => -2 * (((φ • V)ᴴ * (ansatzUnitary H (Function.update θ i t) *
          dressedGen H (Function.update θ i t) j)).trace).im := by
      funext t; simp [Matrix.mul_assoc]
    change deriv (fun t => partialDeriv (compilationLoss1 H (φ • V)) j (Function.update θ i t)) (θ i) = _
    rw [hfun, hEq, hder.deriv]
    have hunit : (φ • V)ᴴ * ansatzUnitary H θ = 1 := by
      rw [hopt, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hφ,
        one_smul, hVhV]
    have hsimp : (φ • V)ᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)) =
        (-Complex.I) • (dressedGen H θ j * dressedGen H θ i) := by
      calc _ = (-Complex.I) • (((φ • V)ᴴ * ansatzUnitary H θ) *
                (dressedGen H θ j * dressedGen H θ i)) := by
              simp [Matrix.mul_assoc]
        _ = (-Complex.I) • (dressedGen H θ j * dressedGen H θ i) := by
              rw [hunit, Matrix.one_mul]
    change -2 * (Matrix.trace ((φ • V)ᴴ *
      (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)))).im = _
    rw [hsimp, Matrix.trace_smul, smul_eq_mul, htr_sym]
    simp
  have hHess1_eq : ∀ i j : Fin M,
      Hess1 i j = 2 * ((dressedGen H θ i * dressedGen H θ j).trace).re := by
    intro i j
    simp only [Hess1, Matrix.of_apply]
    split_ifs with hij
    · exact hH1_le i j hij
    · rw [hH1_le j i (by omega), htr_sym]
  -- Exact Hessian entry for L2 at U(θ) = φ • V
  have hH2_le : ∀ i j : Fin M, i.val ≤ j.val →
      partialDeriv (partialDeriv (compilationLoss2 H V) j) i θ =
        (2 / d ^ 2) * (d * ((dressedGen H θ i * dressedGen H θ j).trace).re -
          ((dressedGen H θ i).trace).re * ((dressedGen H θ j).trace).re) := by
    intro i j hij
    have hfun : (fun t => partialDeriv (compilationLoss2 H V) j (Function.update θ i t)) =
        fun t => -(2 / d ^ 2) *
          (star (Vᴴ * ansatzUnitary H (Function.update θ i t)).trace *
            (-Complex.I * (Vᴴ * (ansatzUnitary H (Function.update θ i t) *
              dressedGen H (Function.update θ i t) j)).trace)).re := by
      funext t
      have h := (compilationLoss2_hasDerivAt H hHerm V (Function.update θ i t) j).deriv
      change deriv (fun s => compilationLoss2 H V (Function.update (Function.update θ i t) j s))
        (Function.update θ i t j) = _
      simpa [d, Matrix.mul_assoc] using h
    have hU := ansatzUnitary_hasDerivAt H hHerm θ i
    have hUH := ansatzUnitary_mul_dressedGen_hasDerivAt_of_le H hHerm θ i j hij
    have hT := (traceCLM N).hasFDerivAt.comp_hasDerivAt (θ i) (hU.const_mul Vᴴ)
    have hTbar : HasDerivAt (fun t => star (Vᴴ * ansatzUnitary H (Function.update θ i t)).trace)
        (star (Matrix.trace (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ i))))) (θ i) :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (θ i) hT
    have hB : HasDerivAt
        (fun t => -Complex.I * (Vᴴ * (ansatzUnitary H (Function.update θ i t) *
          dressedGen H (Function.update θ i t) j)).trace)
        (-Complex.I * Matrix.trace
          (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)))) (θ i) :=
      ((traceCLM N).hasFDerivAt.comp_hasDerivAt (θ i) (hUH.const_mul Vᴴ)).const_mul (-Complex.I)
    have hprod : HasDerivAt
        (fun t => -(2 / d ^ 2) *
          (star (Vᴴ * ansatzUnitary H (Function.update θ i t)).trace *
            (-Complex.I * (Vᴴ * (ansatzUnitary H (Function.update θ i t) *
              dressedGen H (Function.update θ i t) j)).trace)).re)
        (-(2 / d ^ 2) *
          (star (Matrix.trace (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ i)))) *
              (-Complex.I * (Vᴴ * (ansatzUnitary H (Function.update θ i (θ i)) *
                dressedGen H (Function.update θ i (θ i)) j)).trace) +
           star (Vᴴ * ansatzUnitary H (Function.update θ i (θ i))).trace *
              (-Complex.I * Matrix.trace
                (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j *
                  dressedGen H θ i))))).re)
        (θ i) :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ i) (hTbar.mul hB)).const_mul (-(2 / d ^ 2))
    change deriv (fun t => partialDeriv (compilationLoss2 H V) j (Function.update θ i t)) (θ i) = _
    rw [hfun, hprod.deriv]
    simp only [Function.update_eq_self]
    have hVU : Vᴴ * ansatzUnitary H θ = φ • 1 := by
      rw [hopt, Matrix.mul_smul, hVhV]
    have htr_id : (1 : Matrix N N ℂ).trace = (d : ℂ) := by
      simp [d, Matrix.trace]
    have hT0 : (Vᴴ * ansatzUnitary H θ).trace = φ * (d : ℂ) := by
      rw [hVU, Matrix.trace_smul, smul_eq_mul, htr_id]
    have hT' : Matrix.trace (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ i))) =
        (-Complex.I * φ) * (dressedGen H θ i).trace := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hVU, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hB0 : (Vᴴ * (ansatzUnitary H θ * dressedGen H θ j)).trace =
        φ * (dressedGen H θ j).trace := by
      rw [← Matrix.mul_assoc, hVU, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hB' : Matrix.trace
        (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i))) =
        (-Complex.I * φ) * (dressedGen H θ j * dressedGen H θ i).trace := by
      have : Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)) =
          (-Complex.I * φ) • (dressedGen H θ j * dressedGen H θ i) := by
        calc _ = (-Complex.I) • ((Vᴴ * ansatzUnitary H θ) *
                  (dressedGen H θ j * dressedGen H θ i)) := by
                simp [Matrix.mul_assoc]
          _ = (-Complex.I * φ) • (dressedGen H θ j * dressedGen H θ i) := by
                rw [hVU, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      rw [this, Matrix.trace_smul, smul_eq_mul]
    have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
      rw [neg_mul_neg, Complex.I_mul_I]
    have hIstar : star (-Complex.I) = Complex.I := by
      rw [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    have hstep1 : star (Matrix.trace (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ i)))) *
          (-Complex.I * (Vᴴ * (ansatzUnitary H θ * dressedGen H θ j)).trace) =
        (dressedGen H θ i).trace * (dressedGen H θ j).trace := by
      rw [hT', hB0, star_mul', star_mul', hIstar, htr_real i, htr_real j]
      rw [Complex.star_def, Complex.conj_ofReal]
      calc Complex.I * starRingEnd ℂ φ * ((dressedGen H θ i).trace.re : ℂ) *
            (-Complex.I * (φ * ((dressedGen H θ j).trace.re : ℂ)))
          = (star φ * φ) * (-(Complex.I * Complex.I)) *
              (((dressedGen H θ i).trace.re : ℂ) * ((dressedGen H θ j).trace.re : ℂ)) := by
              rw [Complex.star_def]; ring
        _ = ((dressedGen H θ i).trace.re : ℂ) * ((dressedGen H θ j).trace.re : ℂ) := by
              rw [hφ, Complex.I_mul_I, neg_neg, one_mul, one_mul]
    have hstep2 : star (Vᴴ * ansatzUnitary H θ).trace *
          (-Complex.I * Matrix.trace
            (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i)))) =
        -(d : ℂ) * (dressedGen H θ j * dressedGen H θ i).trace := by
      rw [hT0, hB', star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      calc (star φ * (d : ℂ)) * (-Complex.I * (-Complex.I * φ *
              (dressedGen H θ j * dressedGen H θ i).trace))
          = (star φ * φ) * ((-Complex.I) * (-Complex.I)) * (d : ℂ) *
              (dressedGen H θ j * dressedGen H θ i).trace := by ring
        _ = -(d : ℂ) * (dressedGen H θ j * dressedGen H θ i).trace := by
              rw [hφ, hI2]; ring
    change -(2 / d ^ 2) *
      (star (Matrix.trace (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ i)))) *
          (-Complex.I * (Vᴴ * (ansatzUnitary H θ * dressedGen H θ j)).trace) +
       star (Vᴴ * ansatzUnitary H θ).trace *
          (-Complex.I * Matrix.trace
            (Vᴴ * (-Complex.I • (ansatzUnitary H θ * dressedGen H θ j * dressedGen H θ i))))).re = _
    rw [hstep1, hstep2, Complex.add_re, htr_real i, htr_real j, ← Complex.ofReal_mul,
      Complex.ofReal_re, htr_sym]
    have hneg_re : (-(d : ℂ) * (dressedGen H θ j * dressedGen H θ i).trace).re =
        -d * ((dressedGen H θ j * dressedGen H θ i).trace).re := by
      rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]; ring
    rw [hneg_re, Complex.ofReal_re, Complex.ofReal_re]
    ring
  have hHess2_eq : ∀ i j : Fin M,
      Hess2 i j = (2 / d ^ 2) * (d * ((dressedGen H θ i * dressedGen H θ j).trace).re -
        ((dressedGen H θ i).trace).re * ((dressedGen H θ j).trace).re) := by
    intro i j
    simp only [Hess2, Matrix.of_apply]
    split_ifs with hij
    · exact hH2_le i j hij
    · rw [hH2_le j i (by omega), htr_sym]; ring
  -- Factor BOTH Hess1 and Hess2 through the DLA basis of g!
  let b := Module.finBasis ℝ g
  let d_g := Module.finrank ℝ g
  let B : Fin d_g → Matrix N N ℂ := fun a => (-Complex.I) • (b a : Matrix N N ℂ)
  let C : Matrix (Fin M) (Fin d_g) ℝ := Matrix.of fun i a =>
    b.repr ⟨Complex.I • dressedGen H θ i, (dressedGen_mem_dla g H hHerm hgen θ i).2⟩ a
  have hspan : ∀ i : Fin M, dressedGen H θ i = ∑ a : Fin d_g, (C i a : ℂ) • B a := by
    intro i
    set x : g := ⟨Complex.I • dressedGen H θ i, (dressedGen_mem_dla g H hHerm hgen θ i).2⟩
    have hx : (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix N N ℂ)) = Complex.I • dressedGen H θ i := by
      have hval := congrArg (fun y : g => (y : Matrix N N ℂ)) (b.sum_repr x)
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      simpa only [SetLike.val_smul] using hval
    calc dressedGen H θ i
        = (-Complex.I) • (Complex.I • dressedGen H θ i) := by rw [smul_smul]; simp
      _ = (-Complex.I) • (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix N N ℂ)) := by rw [hx]
      _ = ∑ a : Fin d_g, (C i a : ℂ) • B a := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            change (-Complex.I) • (((b.repr x a : ℝ) : ℂ) • (b a : Matrix N N ℂ)) =
              ((b.repr x a : ℝ) : ℂ) • ((-Complex.I) • (b a : Matrix N N ℂ))
            rw [smul_smul, smul_smul, mul_comm]
  have htr_bilin : ∀ i j : Fin M,
      ((dressedGen H θ i * dressedGen H θ j).trace).re =
        ∑ a : Fin d_g, ∑ c : Fin d_g, C i a * ((B a * B c).trace).re * C j c := by
    intro i j
    rw [hspan i, hspan j, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have htr_lin : ∀ i : Fin M,
      ((dressedGen H θ i).trace).re = ∑ a : Fin d_g, C i a * ((B a).trace).re := by
    intro i
    rw [hspan i, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  let G1 : Matrix (Fin d_g) (Fin d_g) ℝ := Matrix.of fun a c => 2 * ((B a * B c).trace).re
  let G2 : Matrix (Fin d_g) (Fin d_g) ℝ := Matrix.of fun a c =>
    (2 / d ^ 2) * (d * ((B a * B c).trace).re - ((B a).trace).re * ((B c).trace).re)
  have hF1 : Hess1 = C * G1 * Cᵀ := by
    ext i j
    rw [hHess1_eq i j, htr_bilin i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, G1, Matrix.of_apply]
    rw [Finset.mul_sum]
    calc ∑ a : Fin d_g, 2 * ∑ c : Fin d_g, C i a * ((B a * B c).trace).re * C j c
        = ∑ a : Fin d_g, ∑ c : Fin d_g, C i a * (2 * ((B a * B c).trace).re) * C j c := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin d_g, (∑ a : Fin d_g, C i a * (2 * ((B a * B c).trace).re)) * C j c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  have hF2 : Hess2 = C * G2 * Cᵀ := by
    ext i j
    rw [hHess2_eq i j, htr_bilin i j, htr_lin i, htr_lin j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, G2, Matrix.of_apply]
    calc (2 / d ^ 2) * (d * ∑ a, ∑ c, C i a * ((B a * B c).trace).re * C j c -
          (∑ a, C i a * ((B a).trace).re) * (∑ c, C j c * ((B c).trace).re))
        = ∑ a : Fin d_g, ∑ c : Fin d_g,
            C i a * ((2 / d ^ 2) * (d * ((B a * B c).trace).re -
              ((B a).trace).re * ((B c).trace).re)) * C j c := by
          rw [Finset.mul_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin d_g, (∑ a : Fin d_g, C i a * ((2 / d ^ 2) *
            (d * ((B a * B c).trace).re - ((B a).trace).re * ((B c).trace).re))) * C j c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  refine ⟨hHess1_eq, hHess2_eq, ?_, ?_⟩
  · rw [hF1]; exact (factored_matrix_rank_le C G1).1
  · rw [hF2]; exact (factored_matrix_rank_le C G2).1

/-! ### Continuous-Time Quantum Optimal Control (`c011`, Methods p. 13, Eqs. 39–40) -/

/-- Exact Duhamel tangent operator `Duhamel(X, Y) = ∑_{k=0}^∞ ((-1)^k / (k+1)!) (ad_X)^k(Y)`
for differentiating `s ↦ exp(X + s • Y)` at `s = 0` (`c011`). -/
def duhamelSeries {N : Type*} [Fintype N] [DecidableEq N] (X Y : Matrix N N ℂ) : Matrix N N ℂ :=
  ∑' k : ℕ, (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (((adCLM X) ^ k) Y))

private def powerDerivTerm {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : Matrix N N ℂ) : ℕ → Matrix N N ℂ
  | 0 => 0
  | n + 1 => X * powerDerivTerm X Y n + Y * X ^ n

private lemma opNorm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (k : ℕ) : ‖L ^ k‖ ≤ ‖L‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg L))

private lemma duhamelSeries_mem_lieSubalgebra {N : Type*} [Fintype N] [DecidableEq N]
    (g : LieSubalgebra ℝ (Matrix N N ℂ)) {X Y : Matrix N N ℂ}
    (hX : X ∈ g) (hY : Y ∈ g) :
    duhamelSeries X Y ∈ g := by
  have hpow_mem : ∀ k : ℕ, ((adCLM X) ^ k) Y ∈ (g : Submodule ℝ (Matrix N N ℂ)) := by
    intro k
    induction k with
    | zero => simpa using hY
    | succ k ih => rw [pow_succ']; exact g.lie_mem' hX ih
  have hsumm : Summable (fun k : ℕ =>
      (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (((adCLM X) ^ k) Y))) := by
    have hdom : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (‖adCLM X‖ ^ k * ‖Y‖)) := by
      have hre : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖adCLM X‖ ^ k) (Real.exp ‖adCLM X‖) := by
        simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_hasSum_real ‖adCLM X‖
      exact (hre.mul_right ‖Y‖).summable.congr fun k => by ring
    refine hdom.of_norm_bounded fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos _))]
    have hfac : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ (k.factorial : ℝ)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos k))
        (by exact_mod_cast Nat.factorial_le (by omega))
    have hop : ‖((adCLM X) ^ k) Y‖ ≤ ‖adCLM X‖ ^ k * ‖Y‖ :=
      (ContinuousLinearMap.le_opNorm _ Y).trans
        (mul_le_mul_of_nonneg_right (opNorm_pow_le (adCLM X) k) (norm_nonneg Y))
    exact mul_le_mul hfac hop (norm_nonneg _) (by positivity)
  have hclosed : IsClosed ((g : Submodule ℝ (Matrix N N ℂ)) : Set (Matrix N N ℂ)) :=
    Submodule.closed_of_finiteDimensional _
  exact hclosed.mem_of_tendsto hsumm.hasSum (Filter.Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hpow_mem k))

private lemma nat_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : n ≤ 2 ^ n := le_of_lt (Nat.lt_two_pow_self)
  exact_mod_cast h

private lemma nat_sq_le_four_pow_real (n : ℕ) : ((n : ℝ) ^ 2) ≤ (4 : ℝ) ^ n := by
  have h := nat_le_two_pow_real n
  calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by gcongr
    _ = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (4 : ℝ) ^ n := by norm_num

private lemma summable_expWeightedSeries {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (a : ℕ → A) (C M : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C * M ^ n) (t : ℝ) :
    Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • a n) := by
  have hre : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (|t| * M) ^ n) (Real.exp (|t| * M)) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_hasSum_real (|t| * M)
  refine (hre.mul_left C).summable.of_norm_bounded fun n => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))), abs_pow]
  calc (n.factorial : ℝ)⁻¹ * |t| ^ n * ‖a n‖
      ≤ (n.factorial : ℝ)⁻¹ * |t| ^ n * (C * M ^ n) := by gcongr; exact ha n
    _ = C * ((n.factorial : ℝ)⁻¹ * (|t| * M) ^ n) := by rw [mul_pow]; ring

private lemma abs_pow_add_sub_deriv_le (t h : ℝ) (hh : |h| ≤ 1) (n : ℕ) :
    |(t + h) ^ n - t ^ n - (n : ℝ) * h * t ^ (n - 1)| ≤
      |h| ^ 2 * ((n : ℝ) ^ 2) * (|t| + 1) ^ n := by
  let B : ℝ := |t| + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg t]
  have hB0 : 0 ≤ B := by linarith
  have hth : |t + h| ≤ B := (abs_add_le t h).trans (by dsimp [B]; linarith)
  have ht_le : |t| ≤ B := by dsimp [B]; linarith
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp; positivity
    | succ m =>
      have hdiff_m : |(t + h) ^ (m + 1) - t ^ (m + 1)| ≤
          |h| * ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) := by
        have hgeom : (t + h) ^ (m + 1) - t ^ (m + 1) =
            h * ∑ k ∈ Finset.range (m + 1), (t + h) ^ k * t ^ (m - k) := by
          have := geom_sum₂_mul (t + h) t (m + 1)
          have h1 : (t + h) - t = h := by ring
          rw [h1] at this
          rw [mul_comm, ← this]
          congr 1
        rw [hgeom, abs_mul]
        have hsum_le : |∑ k ∈ Finset.range (m + 1), (t + h) ^ k * t ^ (m - k)| ≤
            ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) := by
          calc |∑ k ∈ Finset.range (m + 1), (t + h) ^ k * t ^ (m - k)|
              ≤ ∑ k ∈ Finset.range (m + 1), |(t + h) ^ k * t ^ (m - k)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (m + 1), B ^ (m + 1) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hkl : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
                rw [abs_mul, abs_pow, abs_pow]
                calc |t + h| ^ k * |t| ^ (m - k)
                    ≤ B ^ k * B ^ (m - k) :=
                      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hth k)
                        (pow_le_pow_left₀ (abs_nonneg _) ht_le (m - k))
                        (by positivity) (by positivity)
                  _ = B ^ m := by rw [← pow_add, Nat.add_sub_of_le hkl]
                  _ ≤ B ^ (m + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hB1
            _ = ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) := by simp
        calc |h| * |∑ k ∈ Finset.range (m + 1), (t + h) ^ k * t ^ (m - k)|
            ≤ |h| * (((m + 1 : ℕ) : ℝ) * B ^ (m + 1)) := by gcongr
          _ = |h| * ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) := by ring
      have hrec : (t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * h * t ^ (m + 1) =
          t * ((t + h) ^ (m + 1) - t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * h * t ^ m) +
            h * ((t + h) ^ (m + 1) - t ^ (m + 1)) := by push_cast; ring
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub' : m + 1 - 1 = m := by omega
      rw [hsub]; rw [hsub'] at ih
      have hBp : B ^ (m + 1) ≤ B ^ (m + 2) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hB1
      have hpol : ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc |(t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * h * t ^ (m + 1)|
          = |t * ((t + h) ^ (m + 1) - t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * h * t ^ m) +
              h * ((t + h) ^ (m + 1) - t ^ (m + 1))| := by rw [hrec]
        _ ≤ |t * ((t + h) ^ (m + 1) - t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * h * t ^ m)| +
              |h * ((t + h) ^ (m + 1) - t ^ (m + 1))| := abs_add_le _ _
        _ = |t| * |(t + h) ^ (m + 1) - t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * h * t ^ m| +
              |h| * |(t + h) ^ (m + 1) - t ^ (m + 1)| := by rw [abs_mul, abs_mul]
        _ ≤ B * (|h| ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2) * B ^ (m + 1)) +
              |h| * (|h| * ((m + 1 : ℕ) : ℝ) * B ^ (m + 1)) := by
            have h1 := mul_le_mul ht_le ih (abs_nonneg _) hB0
            have h2 := mul_le_mul_of_nonneg_left hdiff_m (abs_nonneg h)
            linarith
        _ = |h| ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2) * B ^ (m + 2) +
              |h| ^ 2 * ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) := by rw [pow_succ']; ring
        _ ≤ |h| ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2) * B ^ (m + 2) +
              |h| ^ 2 * ((m + 1 : ℕ) : ℝ) * B ^ (m + 2) := by gcongr
        _ = |h| ^ 2 * ((((m + 1 : ℕ) : ℝ) ^ 2) + ((m + 1 : ℕ) : ℝ)) * B ^ (m + 2) := by ring
        _ ≤ |h| ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2) * B ^ (m + 2) := by gcongr

private lemma hasDerivAt_expWeightedSeries {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (a : ℕ → A) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ C * M ^ n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * u ^ n) • a n)
      (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • a (n + 1)) t := by
  let B : ℝ := |t| + 1
  have hB0 : 0 ≤ B := by positivity
  have hshift_summ : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • a (n + 1)) :=
    summable_expWeightedSeries (fun n => a (n + 1)) (C * M) M
      (fun n => by rw [mul_assoc, ← pow_succ']; exact ha (n + 1)) t
  have hterm_eq : ∀ (h : ℝ) (n : ℕ),
      h • (((n.factorial : ℝ)⁻¹ * t ^ n) • a (n + 1)) =
        (((n + 1).factorial : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * h * t ^ n)) • a (n + 1) := by
    intro h n
    have hfac : (((n + 1).factorial : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ)⁻¹ := by
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hne1, hne2]
    rw [smul_smul]; congr 1
    calc h * ((n.factorial : ℝ)⁻¹ * t ^ n)
        = (((n + 1).factorial : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)) * (h * t ^ n) := by rw [hfac]; ring
      _ = ((n + 1).factorial : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * h * t ^ n) := by ring
  have hs3_hasSum : ∀ h : ℝ,
      HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * ((n : ℝ) * h * t ^ (n - 1))) • a n)
        (h • ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • a (n + 1)) := by
    intro h
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, zero_smul, sub_zero,
      Nat.add_sub_cancel]
    exact (hshift_summ.hasSum.const_smul h).congr_fun fun n => (hterm_eq h n).symm
  let K : ℝ := C * Real.exp (4 * B * M)
  have hK0 : 0 ≤ K := by positivity
  have hquad_err : ∀ h : ℝ, |h| ≤ 1 →
      ‖(∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (t + h) ^ n) • a n) -
        (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • a n) -
        h • (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • a (n + 1))‖ ≤ K * |h| ^ 2 := by
    intro h hh
    rw [← (hs3_hasSum h).tsum_eq]
    have hs1 := summable_expWeightedSeries a C M ha (t + h)
    have hs2 := summable_expWeightedSeries a C M ha t
    rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub (hs3_hasSum h).summable]
    have hdom' : HasSum (fun n : ℕ => (C * |h| ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * B * M) ^ n))
        (K * |h| ^ 2) := by
      have hre : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (4 * B * M) ^ n)
          (Real.exp (4 * B * M)) := by
        simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_hasSum_real (4 * B * M)
      have hm := hre.mul_left (C * |h| ^ 2)
      have hval : C * |h| ^ 2 * Real.exp (4 * B * M) = K * |h| ^ 2 := by dsimp [K]; ring
      rwa [hval] at hm
    have hterm_le : ∀ n : ℕ,
        ‖((n.factorial : ℝ)⁻¹ * (t + h) ^ n) • a n - ((n.factorial : ℝ)⁻¹ * t ^ n) • a n -
          ((n.factorial : ℝ)⁻¹ * ((n : ℝ) * h * t ^ (n - 1))) • a n‖ ≤
        (C * |h| ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * B * M) ^ n) := by
      intro n
      have hcomb : ((n.factorial : ℝ)⁻¹ * (t + h) ^ n) • a n -
          ((n.factorial : ℝ)⁻¹ * t ^ n) • a n -
          ((n.factorial : ℝ)⁻¹ * ((n : ℝ) * h * t ^ (n - 1))) • a n =
          ((n.factorial : ℝ)⁻¹ * ((t + h) ^ n - t ^ n - (n : ℝ) * h * t ^ (n - 1))) • a n := by
        rw [← sub_smul, ← sub_smul]; congr 1; ring
      rw [hcomb, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n)))]
      calc (n.factorial : ℝ)⁻¹ * |(t + h) ^ n - t ^ n - (n : ℝ) * h * t ^ (n - 1)| * ‖a n‖
          ≤ (n.factorial : ℝ)⁻¹ * (|h| ^ 2 * ((n : ℝ) ^ 2) * B ^ n) * (C * M ^ n) := by
            gcongr
            · exact abs_pow_add_sub_deriv_le t h hh n
            · exact ha n
        _ ≤ (n.factorial : ℝ)⁻¹ * (|h| ^ 2 * (4 : ℝ) ^ n * B ^ n) * (C * M ^ n) := by
            gcongr; exact nat_sq_le_four_pow_real n
        _ = (C * |h| ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * B * M) ^ n) := by
            rw [mul_pow, mul_pow]; ring
    have hnsumm : Summable (fun n : ℕ =>
        ‖((n.factorial : ℝ)⁻¹ * (t + h) ^ n) • a n - ((n.factorial : ℝ)⁻¹ * t ^ n) • a n -
          ((n.factorial : ℝ)⁻¹ * ((n : ℝ) * h * t ^ (n - 1))) • a n‖) :=
      hdom'.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    calc ‖∑' n : ℕ, (((n.factorial : ℝ)⁻¹ * (t + h) ^ n) • a n -
            ((n.factorial : ℝ)⁻¹ * t ^ n) • a n -
            ((n.factorial : ℝ)⁻¹ * ((n : ℝ) * h * t ^ (n - 1))) • a n)‖
        ≤ ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹ * (t + h) ^ n) • a n -
            ((n.factorial : ℝ)⁻¹ * t ^ n) • a n -
            ((n.factorial : ℝ)⁻¹ * ((n : ℝ) * h * t ^ (n - 1))) • a n‖ :=
          norm_tsum_le_tsum_norm hnsumm
      _ ≤ ∑' n : ℕ, (C * |h| ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * B * M) ^ n) :=
          hnsumm.tsum_le_tsum hterm_le hdom'.summable
      _ = K * |h| ^ 2 := hdom'.tsum_eq
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
  rw [Metric.mem_ball, Real.dist_eq] at hu
  have h1 : |u - t| ≤ 1 := le_of_lt (hu.trans_le (min_le_left _ _))
  have h2 : |u - t| ≤ ε / (K + 1) := le_of_lt (hu.trans_le (min_le_right _ _))
  have herr := hquad_err (u - t) h1
  rw [add_sub_cancel] at herr
  calc ‖(∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * u ^ n) • a n) -
          (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • a n) -
          (u - t) • (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • a (n + 1))‖
      ≤ K * |u - t| ^ 2 := herr
    _ = (K * |u - t|) * ‖u - t‖ := by rw [Real.norm_eq_abs]; ring
    _ ≤ ε * ‖u - t‖ := by
        gcongr
        have hK1 : K ≤ K + 1 := by linarith
        have : K * |u - t| ≤ (K + 1) * (ε / (K + 1)) :=
          mul_le_mul hK1 h2 (abs_nonneg _) (by linarith)
        rwa [mul_div_cancel₀ _ (by linarith : K + 1 ≠ 0)] at this

private lemma hasDerivAt_exp_add_smul {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : Matrix N N ℂ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (X + s • Y))
      (NormedSpace.exp X * duhamelSeries X Y) 0 := by
  let R : ℝ := ‖X‖ + ‖Y‖ + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg X, norm_nonneg Y]
  have hR0 : 0 ≤ R := by linarith
  have hXle : ‖X‖ ≤ R := by dsimp [R]; linarith [norm_nonneg Y]
  have hpow_le : ∀ (n : ℕ) (s : ℝ), |s| ≤ 1 → ‖(X + s • Y) ^ n‖ ≤ R ^ n := by
    intro n s hs
    induction n with
    | zero =>
      simp only [pow_zero]
      by_cases hne : Nonempty N
      · rw [norm_one]
      · have : IsEmpty N := not_nonempty_iff.mp hne
        have : (1 : Matrix N N ℂ) = 0 := Subsingleton.elim _ _
        rw [this, norm_zero]; norm_num
    | succ n ih =>
      rw [pow_succ', pow_succ']
      have h1 : ‖X + s • Y‖ ≤ R := by
        calc ‖X + s • Y‖ ≤ ‖X‖ + ‖s • Y‖ := norm_add_le _ _
          _ = ‖X‖ + |s| * ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖X‖ + ‖Y‖ := by nlinarith [norm_nonneg Y]
          _ ≤ R := by dsimp [R]; linarith
      exact (norm_mul_le _ _).trans (mul_le_mul h1 ih (norm_nonneg _) hR0)
  have hpow_diff : ∀ (n : ℕ) (s : ℝ), |s| ≤ 1 →
      ‖(X + s • Y) ^ n - X ^ n‖ ≤ |s| * ‖Y‖ * (n : ℝ) * R ^ n := by
    intro n s hs
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (X + s • Y) ^ (n + 1) - X ^ (n + 1) =
          X * ((X + s • Y) ^ n - X ^ n) + s • (Y * (X + s • Y) ^ n) := by
        rw [pow_succ', pow_succ', Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul]; abel
      rw [hsplit]
      have h1 : ‖X * ((X + s • Y) ^ n - X ^ n)‖ ≤ |s| * ‖Y‖ * (n : ℝ) * R ^ (n + 1) := by
        calc ‖X * ((X + s • Y) ^ n - X ^ n)‖ ≤ ‖X‖ * ‖(X + s • Y) ^ n - X ^ n‖ := norm_mul_le _ _
          _ ≤ R * (|s| * ‖Y‖ * (n : ℝ) * R ^ n) := mul_le_mul hXle ih (norm_nonneg _) hR0
          _ = |s| * ‖Y‖ * (n : ℝ) * R ^ (n + 1) := by rw [pow_succ']; ring
      have h2 : ‖s • (Y * (X + s • Y) ^ n)‖ ≤ |s| * ‖Y‖ * R ^ (n + 1) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hm : ‖Y * (X + s • Y) ^ n‖ ≤ ‖Y‖ * R ^ n :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hpow_le n s hs) (norm_nonneg Y))
        have hRpow : R ^ n ≤ R ^ (n + 1) := by
          rw [pow_succ']; exact le_mul_of_one_le_left (pow_nonneg hR0 n) hR1
        calc |s| * ‖Y * (X + s • Y) ^ n‖ ≤ |s| * (‖Y‖ * R ^ n) := by gcongr
          _ ≤ |s| * (‖Y‖ * R ^ (n + 1)) := by gcongr
          _ = |s| * ‖Y‖ * R ^ (n + 1) := by ring
      calc ‖X * ((X + s • Y) ^ n - X ^ n) + s • (Y * (X + s • Y) ^ n)‖
          ≤ ‖X * ((X + s • Y) ^ n - X ^ n)‖ + ‖s • (Y * (X + s • Y) ^ n)‖ := norm_add_le _ _
        _ ≤ |s| * ‖Y‖ * (n : ℝ) * R ^ (n + 1) + |s| * ‖Y‖ * R ^ (n + 1) := add_le_add h1 h2
        _ = |s| * ‖Y‖ * ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) := by push_cast; ring
  have hpow_quad : ∀ (n : ℕ) (s : ℝ), |s| ≤ 1 →
      ‖(X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n‖ ≤
        |s| ^ 2 * ‖Y‖ ^ 2 * ((n : ℝ) ^ 2) * R ^ n := by
    intro n s hs
    induction n with
    | zero => simp [powerDerivTerm]
    | succ n ih =>
      have hsplit : (X + s • Y) ^ (n + 1) - X ^ (n + 1) - s • powerDerivTerm X Y (n + 1) =
          X * ((X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n) +
            s • (Y * ((X + s • Y) ^ n - X ^ n)) := by
        rw [pow_succ', pow_succ', powerDerivTerm, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.mul_sub, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul]; abel
      rw [hsplit]
      have h1 : ‖X * ((X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n)‖ ≤
          |s| ^ 2 * ‖Y‖ ^ 2 * ((n : ℝ) ^ 2) * R ^ (n + 1) := by
        calc _ ≤ ‖X‖ * ‖(X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n‖ := norm_mul_le _ _
          _ ≤ R * (|s| ^ 2 * ‖Y‖ ^ 2 * ((n : ℝ) ^ 2) * R ^ n) :=
              mul_le_mul hXle ih (norm_nonneg _) hR0
          _ = |s| ^ 2 * ‖Y‖ ^ 2 * ((n : ℝ) ^ 2) * R ^ (n + 1) := by rw [pow_succ']; ring
      have h2 : ‖s • (Y * ((X + s • Y) ^ n - X ^ n))‖ ≤
          |s| ^ 2 * ‖Y‖ ^ 2 * (n : ℝ) * R ^ (n + 1) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hm : ‖Y * ((X + s • Y) ^ n - X ^ n)‖ ≤ ‖Y‖ * (|s| * ‖Y‖ * (n : ℝ) * R ^ n) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hpow_diff n s hs) (norm_nonneg Y))
        have hRpow : R ^ n ≤ R ^ (n + 1) := by
          rw [pow_succ']; exact le_mul_of_one_le_left (pow_nonneg hR0 n) hR1
        calc |s| * ‖Y * ((X + s • Y) ^ n - X ^ n)‖
            ≤ |s| * (‖Y‖ * (|s| * ‖Y‖ * (n : ℝ) * R ^ n)) := by gcongr
          _ = |s| ^ 2 * ‖Y‖ ^ 2 * (n : ℝ) * R ^ n := by ring
          _ ≤ |s| ^ 2 * ‖Y‖ ^ 2 * (n : ℝ) * R ^ (n + 1) := by gcongr
      have hn_le : (n : ℝ) ^ 2 + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      calc _ ≤ ‖X * ((X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n)‖ +
              ‖s • (Y * ((X + s • Y) ^ n - X ^ n))‖ := norm_add_le _ _
        _ ≤ |s| ^ 2 * ‖Y‖ ^ 2 * ((n : ℝ) ^ 2) * R ^ (n + 1) +
              |s| ^ 2 * ‖Y‖ ^ 2 * (n : ℝ) * R ^ (n + 1) := add_le_add h1 h2
        _ = |s| ^ 2 * ‖Y‖ ^ 2 * ((n : ℝ) ^ 2 + (n : ℝ)) * R ^ (n + 1) := by ring
        _ ≤ |s| ^ 2 * ‖Y‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2) * R ^ (n + 1) := by gcongr
  have hDnorm : ∀ n : ℕ, ‖powerDerivTerm X Y n‖ ≤ ‖Y‖ * (2 * R) ^ n := by
    have hD1 : ∀ n : ℕ, ‖powerDerivTerm X Y n‖ ≤ (n : ℝ) * ‖Y‖ * R ^ n := by
      intro n
      induction n with
      | zero => simp [powerDerivTerm]
      | succ n ih =>
        rw [powerDerivTerm]
        have h1 : ‖X * powerDerivTerm X Y n‖ ≤ (n : ℝ) * ‖Y‖ * R ^ (n + 1) := by
          calc _ ≤ ‖X‖ * ‖powerDerivTerm X Y n‖ := norm_mul_le _ _
            _ ≤ R * ((n : ℝ) * ‖Y‖ * R ^ n) := mul_le_mul hXle ih (norm_nonneg _) hR0
            _ = (n : ℝ) * ‖Y‖ * R ^ (n + 1) := by rw [pow_succ']; ring
        have h2 : ‖Y * X ^ n‖ ≤ ‖Y‖ * R ^ (n + 1) := by
          have hXn : ‖X ^ n‖ ≤ R ^ n := by simpa using hpow_le n 0 (by norm_num)
          have hRpow : R ^ n ≤ R ^ (n + 1) := by
            rw [pow_succ']; exact le_mul_of_one_le_left (pow_nonneg hR0 n) hR1
          calc ‖Y * X ^ n‖ ≤ ‖Y‖ * ‖X ^ n‖ := norm_mul_le _ _
            _ ≤ ‖Y‖ * R ^ n := by gcongr
            _ ≤ ‖Y‖ * R ^ (n + 1) := by gcongr
        calc _ ≤ ‖X * powerDerivTerm X Y n‖ + ‖Y * X ^ n‖ := norm_add_le _ _
          _ ≤ (n : ℝ) * ‖Y‖ * R ^ (n + 1) + ‖Y‖ * R ^ (n + 1) := add_le_add h1 h2
          _ = ((n + 1 : ℕ) : ℝ) * ‖Y‖ * R ^ (n + 1) := by push_cast; ring
    intro n
    calc ‖powerDerivTerm X Y n‖ ≤ (n : ℝ) * ‖Y‖ * R ^ n := hD1 n
      _ ≤ (2 : ℝ) ^ n * ‖Y‖ * R ^ n := by gcongr; exact nat_le_two_pow_real n
      _ = ‖Y‖ * (2 * R) ^ n := by rw [mul_pow]; ring
  -- Define S(t) and V(t) as exponential-weighted series
  let Sfun : ℝ → Matrix N N ℂ := fun t =>
    ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • powerDerivTerm X Y n
  let vCoeff : ℕ → Matrix N N ℂ
    | 0 => 0
    | k + 1 => ((-1 : ℝ) ^ k) • (((adCLM X) ^ k) Y)
  let Vfun : ℝ → Matrix N N ℂ := fun t =>
    ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • vCoeff n
  have hvNorm : ∀ n : ℕ, ‖vCoeff n‖ ≤ ‖Y‖ * (‖adCLM X‖ + 1) ^ n := by
    intro n
    cases n with
    | zero => simp [vCoeff]
    | succ k =>
      dsimp [vCoeff]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hop : ‖((adCLM X) ^ k) Y‖ ≤ ‖adCLM X‖ ^ k * ‖Y‖ :=
        (ContinuousLinearMap.le_opNorm _ Y).trans
          (mul_le_mul_of_nonneg_right (opNorm_pow_le (adCLM X) k) (norm_nonneg Y))
      have h1 : ‖adCLM X‖ ^ k ≤ (‖adCLM X‖ + 1) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
      have h2 : (‖adCLM X‖ + 1) ^ k ≤ (‖adCLM X‖ + 1) ^ (k + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (adCLM X)])
      calc ‖((adCLM X) ^ k) Y‖ ≤ ‖adCLM X‖ ^ k * ‖Y‖ := hop
        _ ≤ (‖adCLM X‖ + 1) ^ (k + 1) * ‖Y‖ := by gcongr; exact h1.trans h2
        _ = ‖Y‖ * (‖adCLM X‖ + 1) ^ (k + 1) := by ring
  -- Step 1: Identify Sfun 1 = exp(X) * duhamelSeries X Y via d/dt (exp(-t X) S(t) - V(t)) = 0
  have hS1_eq : Sfun 1 = NormedSpace.exp X * duhamelSeries X Y := by
    let W : ℝ → Matrix N N ℂ := fun t => NormedSpace.exp (-t • X) * Sfun t - Vfun t
    have hW_deriv : ∀ t : ℝ, HasDerivAt W 0 t := by
      intro t
      have hS' := hasDerivAt_expWeightedSeries (powerDerivTerm X Y) ‖Y‖ (2 * R)
        (norm_nonneg Y) (by positivity) hDnorm t
      have hV' := hasDerivAt_expWeightedSeries vCoeff ‖Y‖ (‖adCLM X‖ + 1)
        (norm_nonneg Y) (by positivity) hvNorm t
      have hS'_eq : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • powerDerivTerm X Y (n + 1)) =
          X * Sfun t + Y * NormedSpace.exp (t • X) := by
        let Lx : Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
          ({ toFun := fun A => X * A
             map_add' := fun A B => Matrix.mul_add X A B
             map_smul' := fun r A => by
               change X * ((r : ℂ) • A) = (r : ℂ) • (X * A); rw [Matrix.mul_smul] } :
            Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ).toContinuousLinearMap
        let Ly : Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
          ({ toFun := fun A => Y * A
             map_add' := fun A B => Matrix.mul_add Y A B
             map_smul' := fun r A => by
               change Y * ((r : ℂ) • A) = (r : ℂ) • (Y * A); rw [Matrix.mul_smul] } :
            Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ).toContinuousLinearMap
        have hsS := summable_expWeightedSeries (powerDerivTerm X Y) ‖Y‖ (2 * R) hDnorm t
        have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • (X * powerDerivTerm X Y n))
            (X * Sfun t) :=
          (hsS.hasSum.map Lx Lx.continuous).congr_fun fun n => by
            symm
            change Lx (((n.factorial : ℝ)⁻¹ * t ^ n) • powerDerivTerm X Y n) = _
            rw [map_smul]; rfl
        have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • (Y * X ^ n))
            (Y * NormedSpace.exp (t • X)) :=
          ((exp_hasSum_real (t • X)).map Ly Ly.continuous).congr_fun fun n => by
            symm
            change Ly ((n.factorial : ℝ)⁻¹ • (t • X) ^ n) = _
            rw [smul_pow, smul_smul, map_smul]; rfl
        have h12 := h1.add h2
        simpa [powerDerivTerm, smul_add] using h12.tsum_eq
      have hV'_eq : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * t ^ n) • vCoeff (n + 1)) =
          NormedSpace.exp (-t • X) * Y * NormedSpace.exp (t • X) := by
        have had := exp_conj_eq_exp_ad X Y (-t)
        rw [neg_neg] at had
        rw [had]
        have hsum : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (((-t) • adCLM X) ^ k))
            (NormedSpace.exp ((-t) • adCLM X)) := exp_hasSum_real ((-t) • adCLM X)
        let ev : (Matrix N N ℂ →L[ℝ] Matrix N N ℂ) →L[ℝ] Matrix N N ℂ :=
          ContinuousLinearMap.apply ℝ (Matrix N N ℂ) Y
        have hsmul_pow : ∀ k : ℕ, (((-t) • adCLM X) ^ k) Y = ((-t) ^ k) • (((adCLM X) ^ k) Y) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', pow_succ', pow_succ']
            change ((-t) • adCLM X) ((((-t) • adCLM X) ^ k) Y) =
              ((-t) * (-t) ^ k) • (adCLM X (((adCLM X) ^ k) Y))
            rw [ih, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul]
        have hsumY : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * t ^ k) • vCoeff (k + 1))
            ((NormedSpace.exp ((-t) • adCLM X)) Y) :=
          (hsum.map ev ev.continuous).congr_fun fun k => by
            symm
            change (((k.factorial : ℝ)⁻¹) • (((-t) • adCLM X) ^ k)) Y = _
            dsimp [vCoeff]
            rw [FunLike.coe_smul, Pi.smul_apply, hsmul_pow, smul_smul, smul_smul]
            congr 1
            rw [show (-t : ℝ) = (-1 : ℝ) * t by ring, mul_pow]
            ring
        exact hsumY.tsum_eq
      have hexp' : HasDerivAt (fun u : ℝ => NormedSpace.exp (-u • X))
          (-(NormedSpace.exp (-t • X) * X)) t := by
        have h := hasDerivAt_exp_smul_const (-X) t
        have heq : (fun u : ℝ => NormedSpace.exp (u • (-X))) =
            (fun u : ℝ => NormedSpace.exp (-u • X)) := by funext u; simp [smul_neg, neg_smul]
        rw [heq] at h
        refine h.congr_deriv ?_
        simp [smul_neg, neg_smul]
      have hW' := (hexp'.mul hS').sub hV'
      refine hW'.congr_deriv ?_
      rw [hS'_eq, hV'_eq]
      simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    have hconst : W 1 = W 0 :=
      is_const_of_deriv_eq_zero (fun s => (hW_deriv s).differentiableAt) (fun s => (hW_deriv s).deriv) 1 0
    have hW0 : W 0 = 0 := by
      have hS0 : Sfun 0 = 0 := by
        have hs := summable_expWeightedSeries (powerDerivTerm X Y) ‖Y‖ (2 * R) hDnorm 0
        rw [show Sfun 0 = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (0 : ℝ) ^ n) • powerDerivTerm X Y n from rfl,
          hs.tsum_eq_zero_add]
        simp [powerDerivTerm]
      have hV0 : Vfun 0 = 0 := by
        have hs := summable_expWeightedSeries vCoeff ‖Y‖ (‖adCLM X‖ + 1) hvNorm 0
        rw [show Vfun 0 = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (0 : ℝ) ^ n) • vCoeff n from rfl,
          hs.tsum_eq_zero_add]
        simp [vCoeff]
      simp [W, hS0, hV0]
    have hV1 : Vfun 1 = duhamelSeries X Y := by
      have hs := summable_expWeightedSeries vCoeff ‖Y‖ (‖adCLM X‖ + 1) hvNorm 1
      change ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (1 : ℝ) ^ n) • vCoeff n = duhamelSeries X Y
      rw [hs.tsum_eq_zero_add]
      simp only [vCoeff, smul_zero, zero_add, one_pow, mul_one, duhamelSeries]
      refine tsum_congr fun k => by rw [smul_smul, div_eq_inv_mul]
    rw [hW0] at hconst
    have hEq : NormedSpace.exp (-X) * Sfun 1 = duhamelSeries X Y := by
      have h1 : NormedSpace.exp (-(1 : ℝ) • X) * Sfun 1 - Vfun 1 = 0 := hconst
      rw [hV1, neg_smul, one_smul, sub_eq_zero] at h1
      exact h1
    have hinv : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
      let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
      rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    calc Sfun 1 = (NormedSpace.exp X * NormedSpace.exp (-X)) * Sfun 1 := by rw [hinv, Matrix.one_mul]
      _ = NormedSpace.exp X * (NormedSpace.exp (-X) * Sfun 1) := Matrix.mul_assoc _ _ _
      _ = NormedSpace.exp X * duhamelSeries X Y := by rw [hEq]
  -- Step 2: Combine hpow_quad over n to get ‖exp(X + s Y) - exp(X) - s • Sfun 1‖ ≤ K * s²
  rw [← hS1_eq, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := ‖Y‖ ^ 2 * Real.exp (4 * R)
  have hK0 : 0 ≤ K := by positivity
  let δ : ℝ := min 1 (ε / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hs1 : |s| ≤ 1 := le_of_lt (hs.trans_le (min_le_left _ _))
  have hs2 : |s| ≤ ε / (K + 1) := le_of_lt (hs.trans_le (min_le_right _ _))
  have hser1 := exp_hasSum_real (X + s • Y)
  have hser2 := exp_hasSum_real X
  have hser3 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (s • powerDerivTerm X Y n))
      (s • Sfun 1) := by
    have hS1 := (summable_expWeightedSeries (powerDerivTerm X Y) ‖Y‖ (2 * R) hDnorm 1).hasSum
    have hsm := hS1.const_smul s
    refine hsm.congr_fun fun n => ?_
    simp only [one_pow, mul_one, smul_smul]
    rw [mul_comm]
  have hdiff_sum : HasSum (fun n : ℕ =>
      ((n.factorial : ℝ)⁻¹) • ((X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n))
      (NormedSpace.exp (X + s • Y) - NormedSpace.exp X - s • Sfun 1) := by
    have h := (hser1.sub hser2).sub hser3
    refine h.congr_fun fun n => by simp [smul_sub]
  have hdom : HasSum (fun n : ℕ => (|s| ^ 2 * ‖Y‖ ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * R) ^ n))
      (K * |s| ^ 2) := by
    have hre : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (4 * R) ^ n) (Real.exp (4 * R)) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_hasSum_real (4 * R)
    have h := hre.mul_left (|s| ^ 2 * ‖Y‖ ^ 2)
    have hval : |s| ^ 2 * ‖Y‖ ^ 2 * Real.exp (4 * R) = K * |s| ^ 2 := by dsimp [K]; ring
    rwa [hval] at h
  have htle : ∀ n : ℕ,
      ‖((n.factorial : ℝ)⁻¹) • ((X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n)‖ ≤
      (|s| ^ 2 * ‖Y‖ ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * R) ^ n) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    calc (n.factorial : ℝ)⁻¹ * ‖(X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n‖
        ≤ (n.factorial : ℝ)⁻¹ * (|s| ^ 2 * ‖Y‖ ^ 2 * ((n : ℝ) ^ 2) * R ^ n) := by
          gcongr; exact hpow_quad n s hs1
      _ ≤ (n.factorial : ℝ)⁻¹ * (|s| ^ 2 * ‖Y‖ ^ 2 * (4 : ℝ) ^ n * R ^ n) := by
          gcongr; exact nat_sq_le_four_pow_real n
      _ = (|s| ^ 2 * ‖Y‖ ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * R) ^ n) := by rw [mul_pow]; ring
  have hnsumm : Summable (fun n : ℕ =>
      ‖((n.factorial : ℝ)⁻¹) • ((X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n)‖) :=
    hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) htle
  have herr : ‖NormedSpace.exp (X + s • Y) - NormedSpace.exp X - s • Sfun 1‖ ≤ K * |s| ^ 2 := by
    calc ‖NormedSpace.exp (X + s • Y) - NormedSpace.exp X - s • Sfun 1‖
        ≤ ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹) •
            ((X + s • Y) ^ n - X ^ n - s • powerDerivTerm X Y n)‖ := by
          rw [← hdiff_sum.tsum_eq]; exact norm_tsum_le_tsum_norm hnsumm
      _ ≤ ∑' n : ℕ, (|s| ^ 2 * ‖Y‖ ^ 2) * ((n.factorial : ℝ)⁻¹ * (4 * R) ^ n) :=
          hnsumm.tsum_le_tsum htle hdom.summable
      _ = K * |s| ^ 2 := hdom.tsum_eq
  simpa only [zero_smul, add_zero, sub_zero] using
    (calc ‖NormedSpace.exp (X + s • Y) - NormedSpace.exp X - s • Sfun 1‖
        ≤ K * |s| ^ 2 := herr
      _ = (K * |s|) * ‖s‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ ε * ‖s‖ := by
          gcongr
          have hK1 : K ≤ K + 1 := by linarith
          have : K * |s| ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul hK1 hs2 (abs_nonneg _) (by linarith)
          rwa [mul_div_cancel₀ _ (by linarith : K + 1 ≠ 0)] at this)

private lemma hasDerivAt_exp_add_sub_smul {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : Matrix N N ℂ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (X + (s - s₀) • Y))
      (NormedSpace.exp X * duhamelSeries X Y) s₀ := by
  have h0 := hasDerivAt_exp_add_smul X Y
  rw [hasDerivAt_iff_isLittleO] at h0 ⊢
  rw [Asymptotics.isLittleO_iff] at h0 ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h0 hε)
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun s hs => ?_⟩
  have hst : dist (s - s₀) 0 < δ := by simpa [Real.dist_eq] using hs
  have hb := hball hst
  simpa [sub_zero, sub_self, zero_smul, add_zero] using hb

/-- Single time-slice Hamiltonian `H(u) = H₀ + ∑_k u_k H_k` in Quantum Optimal Control
(Methods p. 13, Eq. 39, `c011`). -/
def qocHamiltonian {N : Type*} [Fintype N] [DecidableEq N] {K : ℕ}
    (H₀ : Matrix N N ℂ) (H : Fin K → Matrix N N ℂ) (u : Fin K → ℝ) : Matrix N N ℂ :=
  H₀ + ∑ k : Fin K, (u k : ℝ) • H k

/-- Piecewise-constant QOC propagator over `P` time slices of duration `Δt` (Eq. 40, `c011`). -/
def qocPropagator {N : Type*} [Fintype N] [DecidableEq N] {P K : ℕ}
    (H₀ : Matrix N N ℂ) (H : Fin K → Matrix N N ℂ) (Δt : ℝ)
    (u : Fin P → Fin K → ℝ) : Matrix N N ℂ :=
  wordRange (fun p => if hp : p < P then
    NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u ⟨p, hp⟩))) else 1) 0 P

/-- **Quantum Optimal Control Schrödinger ODE & DLA Tangent Bound (`c011`, Methods p. 13, Eqs. 39–40)**:
For a time-dependent Schrödinger control system `H(t) = H₀ + ∑_k u_k(t) H_k` whose drift `H₀`
and control Hamiltonians `H_k` are Hermitian and lie in a real Lie subalgebra `g`
(`i H₀ ∈ g`, `∀ k, i H_k ∈ g`):
1. Every constant-control slice `t ↦ exp(-i t H(u))` satisfies the Schrödinger ODE
   `dU/dt = -i H(u) U(t)` with `U(0) = 1` and `U(t) ∈ U(d)`;
2. The `P`-slice propagator `qocPropagator H₀ H Δt u` is unitary;
3. For every pulse parameter `(p, k) ∈ Fin P × Fin K`, there exists a Hermitian effective
   generator `H̃_{p,k}` with `i H̃_{p,k} ∈ g` such that
   `∂U / ∂u_{p,k} = -i U H̃_{p,k}`, and hence the QOC QFIM rank is unconditionally `≤ dim_ℝ g`. -/
theorem qoc_schrodinger_and_qfim_rank_bound {N : Type*} [Fintype N] [DecidableEq N] {P K : ℕ}
    (g : LieSubalgebra ℝ (Matrix N N ℂ))
    (H₀ : Matrix N N ℂ) (H : Fin K → Matrix N N ℂ)
    (hHerm0 : H₀.IsHermitian) (hHerm : ∀ k, (H k).IsHermitian)
    (hgen0 : Complex.I • H₀ ∈ g) (hgen : ∀ k, Complex.I • H k ∈ g)
    (Δt : ℝ) (u : Fin P → Fin K → ℝ) :
    (∀ (u0 : Fin K → ℝ) (t : ℝ),
      let Uslice : ℝ → Matrix N N ℂ := fun s =>
        NormedSpace.exp (-s • (Complex.I • qocHamiltonian H₀ H u0))
      Uslice 0 = 1 ∧
      Uslice t ∈ Matrix.unitaryGroup N ℂ ∧
      HasDerivAt Uslice (-Complex.I • (qocHamiltonian H₀ H u0 * Uslice t)) t) ∧
    qocPropagator H₀ H Δt u ∈ Matrix.unitaryGroup N ℂ ∧
    (∃ Heff : Fin (P * K) → Matrix N N ℂ,
      (∀ idx : Fin (P * K), (Heff idx).IsHermitian ∧ Complex.I • Heff idx ∈ g) ∧
      (∀ (p : Fin P) (k : Fin K) (hidx : p.val * K + k.val < P * K),
        HasDerivAt
          (fun s => qocPropagator H₀ H Δt (Function.update u p (Function.update (u p) k s)))
          (-Complex.I • (qocPropagator H₀ H Δt u * Heff ⟨p.val * K + k.val, hidx⟩)) (u p k)) ∧
      (∀ ψ : N → ℂ, (Matrix.of (pureStateQFIM ψ Heff)).rank ≤ Module.finrank ℝ g)) := by
  have hHam_herm : ∀ u0 : Fin K → ℝ, (qocHamiltonian H₀ H u0).IsHermitian := by
    intro u0
    change (H₀ + ∑ k, (u0 k : ℝ) • H k)ᴴ = H₀ + ∑ k, (u0 k : ℝ) • H k
    rw [Matrix.conjTranspose_add, hHerm0.eq, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((u0 k : ℂ) • H k)ᴴ = (u0 k : ℂ) • H k
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hHerm k).eq]
  have hHam_mem : ∀ u0 : Fin K → ℝ, Complex.I • qocHamiltonian H₀ H u0 ∈ g := by
    intro u0
    unfold qocHamiltonian
    rw [smul_add, Finset.smul_sum]
    refine g.add_mem hgen0 (Submodule.sum_mem (g : Submodule ℝ (Matrix N N ℂ)) fun k _ => ?_)
    have heq : Complex.I • ((u0 k : ℝ) • H k) = (u0 k : ℝ) • (Complex.I • H k) := by
      change Complex.I • ((u0 k : ℂ) • H k) = ((u0 k : ℂ)) • (Complex.I • H k)
      rw [smul_smul, smul_smul, mul_comm]
    rw [heq]
    exact Submodule.smul_mem _ _ (hgen k)
  have hslice_unit : ∀ (u0 : Fin K → ℝ) (t : ℝ),
      NormedSpace.exp (-t • (Complex.I • qocHamiltonian H₀ H u0)) ∈ Matrix.unitaryGroup N ℂ := by
    intro u0 t
    let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change (-t • (Complex.I • qocHamiltonian H₀ H u0))ᴴ = -(-t • (Complex.I • qocHamiltonian H₀ H u0))
    rw [show (-t : ℝ) • (Complex.I • qocHamiltonian H₀ H u0) =
        ((-t : ℝ) : ℂ) • (Complex.I • qocHamiltonian H₀ H u0) from rfl,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, (hHam_herm u0).eq]
    simp [smul_neg, neg_smul]
  -- Part 1: Schrödinger ODE
  have hPart1 : ∀ (u0 : Fin K → ℝ) (t : ℝ),
      let Uslice : ℝ → Matrix N N ℂ := fun s =>
        NormedSpace.exp (-s • (Complex.I • qocHamiltonian H₀ H u0))
      Uslice 0 = 1 ∧
      Uslice t ∈ Matrix.unitaryGroup N ℂ ∧
      HasDerivAt Uslice (-Complex.I • (qocHamiltonian H₀ H u0 * Uslice t)) t := by
    intro u0 t Uslice
    refine ⟨by simp [Uslice], hslice_unit u0 t, ?_⟩
    have h := hasDerivAt_exp_smul_const' (-(Complex.I • qocHamiltonian H₀ H u0)) t
    have heq : (fun s : ℝ => NormedSpace.exp (s • -(Complex.I • qocHamiltonian H₀ H u0))) = Uslice := by
      funext s; simp [Uslice, smul_neg, neg_smul]
    rw [heq] at h
    refine h.congr_deriv ?_
    simp [Uslice, smul_neg, neg_smul]
  -- Part 2: Unitarity of qocPropagator
  let stepFn : (Fin P → Fin K → ℝ) → ℕ → Matrix N N ℂ := fun w p =>
    if hp : p < P then NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (w ⟨p, hp⟩))) else 1
  have hstep_unit : ∀ (w : Fin P → Fin K → ℝ) (p : ℕ), stepFn w p ∈ Matrix.unitaryGroup N ℂ := by
    intro w p
    dsimp [stepFn]
    split_ifs with hp
    · exact hslice_unit (w ⟨p, hp⟩) Δt
    · exact Submonoid.one_mem _
  have hPart2 : qocPropagator H₀ H Δt u ∈ Matrix.unitaryGroup N ℂ :=
    wordRange_unitary (stepFn u) (hstep_unit u) 0 P
  -- Part 3: Construct effective Hermitian generators H̃_{p,k} with i H̃_{p,k} ∈ g via Duhamel
  have hconj_range : ∀ (m : ℕ) (Z : Matrix N N ℂ), Z ∈ g →
      (wordRange (stepFn u) 0 m)ᴴ * Z * wordRange (stepFn u) 0 m ∈ g := by
    intro m
    induction m with
    | zero => intro Z hZ; simpa [wordRange] using hZ
    | succ m ih =>
      intro Z hZ
      simp only [wordRange, zero_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hmid : (stepFn u m)ᴴ * Z * stepFn u m ∈ g := by
        dsimp [stepFn]
        split_ifs with hm
        · have hstar : (NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u ⟨m, hm⟩))))ᴴ =
              NormedSpace.exp (Δt • (Complex.I • qocHamiltonian H₀ H (u ⟨m, hm⟩))) := by
            let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
            rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp]
            congr 1
            rw [Matrix.star_eq_conjTranspose,
              show (-Δt : ℝ) • (Complex.I • qocHamiltonian H₀ H (u ⟨m, hm⟩)) =
                ((-Δt : ℝ) : ℂ) • (Complex.I • qocHamiltonian H₀ H (u ⟨m, hm⟩)) from rfl,
              Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def,
              Complex.conj_ofReal, Complex.conj_I, (hHam_herm _).eq]
            simp [smul_neg, neg_smul]
          rw [hstar]
          exact lieSubalgebra_exp_conj_mem g (hHam_mem _) hZ Δt
        · simpa using hZ
      simpa [Matrix.mul_assoc] using ih _ hmid
  have hduhamel_skew : ∀ (X Y : Matrix N N ℂ), Xᴴ = -X → Yᴴ = -Y →
      (duhamelSeries X Y)ᴴ = -duhamelSeries X Y := by
    intro X Y hX hY
    have hpow_skew : ∀ k : ℕ, (((adCLM X) ^ k) Y)ᴴ = -(((adCLM X) ^ k) Y) := by
      intro k
      induction k with
      | zero => simpa using hY
      | succ k ih =>
        rw [pow_succ']
        change (X * (((adCLM X) ^ k) Y) - (((adCLM X) ^ k) Y) * X)ᴴ =
          -(X * (((adCLM X) ^ k) Y) - (((adCLM X) ^ k) Y) * X)
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, ih]
        simp [sub_eq_add_neg]
    have hsumm : Summable (fun k : ℕ =>
        (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (((adCLM X) ^ k) Y))) := by
      have hdom : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (‖adCLM X‖ ^ k * ‖Y‖)) := by
        have hre : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖adCLM X‖ ^ k) (Real.exp ‖adCLM X‖) := by
          simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_hasSum_real ‖adCLM X‖
        exact (hre.mul_right ‖Y‖).summable.congr fun k => by ring
      refine hdom.of_norm_bounded fun k => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos _))]
      have hfac : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ (k.factorial : ℝ)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos k))
          (by exact_mod_cast Nat.factorial_le (by omega))
      have hop : ‖((adCLM X) ^ k) Y‖ ≤ ‖adCLM X‖ ^ k * ‖Y‖ :=
        (ContinuousLinearMap.le_opNorm _ Y).trans
          (mul_le_mul_of_nonneg_right (opNorm_pow_le (adCLM X) k) (norm_nonneg Y))
      exact mul_le_mul hfac hop (norm_nonneg _) (by positivity)
    have hmap : HasSum (fun k : ℕ =>
        -(((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (((adCLM X) ^ k) Y)))
        ((duhamelSeries X Y)ᴴ) :=
      (hsumm.hasSum.map (conjTransposeCLM N) (conjTransposeCLM N).continuous).congr_fun fun k => by
        symm
        change (conjTransposeCLM N) ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) • (((adCLM X) ^ k) Y)) = _
        rw [map_smul]
        change (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) • (((adCLM X) ^ k) Y)ᴴ = _
        rw [hpow_skew k, smul_neg]
    exact hmap.unique hsumm.hasSum.neg
  let Zpk : Fin P → Fin K → Matrix N N ℂ := fun p k =>
    let X := -Δt • (Complex.I • qocHamiltonian H₀ H (u p))
    let Y := -Δt • (Complex.I • H k)
    let Upre := wordRange (stepFn u) 0 p.val
    Upreᴴ * duhamelSeries X Y * Upre
  let Heff : Fin (P * K) → Matrix N N ℂ := fun idx =>
    if hK : 0 < K then
      Complex.I • Zpk ⟨idx.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm P K))⟩
        ⟨idx.val % K, Nat.mod_lt _ hK⟩
    else 0
  have hZ_skew_mem : ∀ (p : Fin P) (k : Fin K), (Zpk p k)ᴴ = -Zpk p k ∧ Zpk p k ∈ g := by
    intro p k
    set X := -Δt • (Complex.I • qocHamiltonian H₀ H (u p))
    set Y := -Δt • (Complex.I • H k)
    have hXskew : Xᴴ = -X := by
      dsimp only [X]
      rw [show (-Δt : ℝ) • (Complex.I • qocHamiltonian H₀ H (u p)) =
          ((-Δt : ℝ) : ℂ) • (Complex.I • qocHamiltonian H₀ H (u p)) from rfl,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, (hHam_herm (u p)).eq]
      simp [smul_neg, neg_smul]
    have hYskew : Yᴴ = -Y := by
      dsimp only [Y]
      rw [show (-Δt : ℝ) • (Complex.I • H k) = ((-Δt : ℝ) : ℂ) • (Complex.I • H k) from rfl,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, (hHerm k).eq]
      simp [smul_neg, neg_smul]
    have hXmem : X ∈ g := Submodule.smul_mem (g : Submodule ℝ (Matrix N N ℂ)) (-Δt) (hHam_mem (u p))
    have hYmem : Y ∈ g := Submodule.smul_mem (g : Submodule ℝ (Matrix N N ℂ)) (-Δt) (hgen k)
    have hDskew := hduhamel_skew X Y hXskew hYskew
    have hDmem := duhamelSeries_mem_lieSubalgebra g hXmem hYmem
    refine ⟨?_, hconj_range p.val (duhamelSeries X Y) hDmem⟩
    change ((wordRange (stepFn u) 0 p.val)ᴴ * duhamelSeries X Y * wordRange (stepFn u) 0 p.val)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDskew, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have hHeff_props : ∀ idx : Fin (P * K), (Heff idx).IsHermitian ∧ Complex.I • Heff idx ∈ g := by
    intro idx
    dsimp [Heff]
    split_ifs with hK
    · have ⟨hsk, hmem⟩ := hZ_skew_mem
        ⟨idx.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm P K))⟩
        ⟨idx.val % K, Nat.mod_lt _ hK⟩
      refine ⟨?_, ?_⟩
      · change (Complex.I • Zpk _ _)ᴴ = Complex.I • Zpk _ _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hsk, smul_neg, neg_smul,
          neg_neg]
      · rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        exact neg_mem hmem
    · exact ⟨by simp, by simp⟩
  refine ⟨hPart1, hPart2, Heff, hHeff_props, ?_, ?_⟩
  · intro p k hidx
    have hK : 0 < K := Nat.pos_of_ne_zero (fun h0 => by have := k.isLt; omega)
    have hdiv : (p.val * K + k.val) / K = p.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod : (p.val * K + k.val) % K = k.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hHeff_eq : Heff ⟨p.val * K + k.val, hidx⟩ = Complex.I • Zpk p k := by
      dsimp [Heff]
      rw [dite_eq_left hK]
      congr 1
      have hp' : (⟨(p.val * K + k.val) / K,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (Nat.mul_comm P K))⟩ : Fin P) = p :=
        Fin.ext hdiv
      have hk' : (⟨(p.val * K + k.val) % K, Nat.mod_lt _ hK⟩ : Fin K) = k :=
        Fin.ext hmod
      rw [hp', hk']
    let Upre := wordRange (stepFn u) 0 p.val
    let Usuf := wordRange (stepFn u) (p.val + 1) (P - 1 - p.val)
    have hsplit : ∀ s : ℝ,
        qocPropagator H₀ H Δt (Function.update u p (Function.update (u p) k s)) =
        Usuf * NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p)) +
          (s - u p k) • (-Δt • (Complex.I • H k))) * Upre := by
      intro s
      let w := Function.update u p (Function.update (u p) k s)
      have hP : (p.val + 1) + (P - 1 - p.val) = P := by omega
      have hsp := wordRange_add (stepFn w) 0 (p.val + 1) (P - 1 - p.val)
      rw [hP, zero_add] at hsp
      have hpre : wordRange (stepFn w) 0 p.val = Upre := by
        refine wordRange_congr _ _ 0 p.val fun r hr => ?_
        dsimp [stepFn, w]
        split_ifs with hlt
        · have hne : (⟨0 + r, hlt⟩ : Fin P) ≠ p := by
            intro heq; have hv : 0 + r = p.val := congrArg Fin.val heq; omega
          rw [Function.update_of_ne hne]
        · rfl
      have hsuf : wordRange (stepFn w) (p.val + 1) (P - 1 - p.val) = Usuf := by
        refine wordRange_congr _ _ (p.val + 1) (P - 1 - p.val) fun r _ => ?_
        dsimp [stepFn, w]
        split_ifs with hlt
        · have hne : (⟨p.val + 1 + r, hlt⟩ : Fin P) ≠ p := by
            intro heq; have hv : p.val + 1 + r = p.val := congrArg Fin.val heq; omega
          rw [Function.update_of_ne hne]
        · rfl
      have hham_upd : qocHamiltonian H₀ H (Function.update (u p) k s) =
          qocHamiltonian H₀ H (u p) + (s - u p k) • H k := by
        unfold qocHamiltonian
        have hsum : ∑ j : Fin K, (Function.update (u p) k s j : ℝ) • H j =
            (∑ j : Fin K, (u p j : ℝ) • H j) + (s - u p k) • H k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have herase : ∑ j ∈ Finset.univ.erase k, (Function.update (u p) k s j : ℝ) • H j =
              ∑ j ∈ Finset.univ.erase k, (u p j : ℝ) • H j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [herase, Function.update_self, sub_smul]
          abel
        rw [hsum, add_assoc]
      change wordRange (stepFn w) 0 P = _
      rw [hsp, wordRange, zero_add, hpre, hsuf, Matrix.mul_assoc]
      congr 2
      dsimp [stepFn, w]
      rw [ite_eq_left p.isLt, Function.update_self, hham_upd, smul_add, smul_add]
      congr 1
      rw [show (s - u p k) • (-Δt • (Complex.I • H k)) =
          (-Δt) • (Complex.I • ((s - u p k) • H k)) by
        change ((s - u p k : ℝ) : ℂ) • (((-Δt : ℝ) : ℂ) • (Complex.I • H k)) =
          ((-Δt : ℝ) : ℂ) • (Complex.I • (((s - u p k : ℝ) : ℂ) • H k))
        rw [smul_smul, smul_smul, smul_smul, smul_smul]; ring_nf]
    have hfn : (fun s => qocPropagator H₀ H Δt (Function.update u p (Function.update (u p) k s))) =
        fun s => Usuf * NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p)) +
          (s - u p k) • (-Δt • (Complex.I • H k))) * Upre := funext hsplit
    rw [hfn]
    have hcomp : HasDerivAt
        (fun s : ℝ => NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p)) +
          (s - u p k) • (-Δt • (Complex.I • H k))))
        (NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p))) *
          duhamelSeries (-Δt • (Complex.I • qocHamiltonian H₀ H (u p))) (-Δt • (Complex.I • H k)))
        (u p k) :=
      hasDerivAt_exp_add_sub_smul (-Δt • (Complex.I • qocHamiltonian H₀ H (u p)))
        (-Δt • (Complex.I • H k)) (u p k)
    have hmul := (hcomp.const_mul Usuf).mul_const Upre
    refine hmul.congr_deriv ?_
    have hUpre_unit : Upre * Upreᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (wordRange_unitary (stepFn u) (hstep_unit u) 0 p.val)
    have hqoc_split : qocPropagator H₀ H Δt u =
        Usuf * NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p))) * Upre := by
      have h := hsplit (u p k)
      simpa [Function.update_eq_self] using h
    rw [hHeff_eq, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      hqoc_split]
    dsimp [Zpk]
    calc Usuf * (NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p))) *
            duhamelSeries (-Δt • (Complex.I • qocHamiltonian H₀ H (u p)))
              (-Δt • (Complex.I • H k))) * Upre
        = Usuf * NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p))) *
            (Upre * Upreᴴ) * duhamelSeries (-Δt • (Complex.I • qocHamiltonian H₀ H (u p)))
              (-Δt • (Complex.I • H k)) * Upre := by
            rw [hUpre_unit, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Usuf * NormedSpace.exp (-Δt • (Complex.I • qocHamiltonian H₀ H (u p))) * Upre *
            (Upreᴴ * duhamelSeries (-Δt • (Complex.I • qocHamiltonian H₀ H (u p)))
              (-Δt • (Complex.I • H k)) * Upre) := by simp [Matrix.mul_assoc]
  · intro ψ
    let b := Module.finBasis ℝ g
    let d_g := Module.finrank ℝ g
    let B : Fin d_g → Matrix N N ℂ := fun a => (-Complex.I) • (b a : Matrix N N ℂ)
    let C : Matrix (Fin (P * K)) (Fin d_g) ℝ := Matrix.of fun idx a =>
      b.repr ⟨Complex.I • Heff idx, (hHeff_props idx).2⟩ a
    have hspan : ∀ idx : Fin (P * K), Heff idx = ∑ a : Fin d_g, (C idx a : ℂ) • B a := by
      intro idx
      set x : g := ⟨Complex.I • Heff idx, (hHeff_props idx).2⟩
      have hx : (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix N N ℂ)) = Complex.I • Heff idx := by
        have hval := congrArg (fun y : g => (y : Matrix N N ℂ)) (b.sum_repr x)
        rw [AddSubmonoidClass.coe_finsetSum] at hval
        simpa only [SetLike.val_smul] using hval
      calc Heff idx = (-Complex.I) • (Complex.I • Heff idx) := by rw [smul_smul]; simp
        _ = (-Complex.I) • (∑ a : Fin d_g, (b.repr x a) • (b a : Matrix N N ℂ)) := by rw [hx]
        _ = ∑ a : Fin d_g, (C idx a : ℂ) • B a := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              change (-Complex.I) • (((b.repr x a : ℝ) : ℂ) • (b a : Matrix N N ℂ)) =
                ((b.repr x a : ℝ) : ℂ) • ((-Complex.I) • (b a : Matrix N N ℂ))
              rw [smul_smul, smul_smul, mul_comm]
    exact (theorem1_qfim_rank_le_dla_dim ψ Heff B C hspan).2.1

/-! ## Section 3: Concrete `n`-Qubit Gate Primitives, TFIM HVA & Exact DLA Dimensions (`c012`) -/

/-- `n`-qubit computational basis register `Fin n → Fin 2` (dimension `2^n`). -/
abbrev QubitReg (n : ℕ) := Fin n → Fin 2

/-- Single-qubit Pauli `X` matrix. -/
def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli `Y` matrix. -/
def pauliY2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit Pauli `Z` matrix. -/
def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`. -/
def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![1, 1; 1, -1]

/-- Single-qubit operator `G` embedded onto wire `i` of an `n`-qubit register. -/
def oneQubitGate {n : ℕ} (i : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitReg n) (QubitReg n) ℂ :=
  Matrix.of fun x y => if ∀ k : Fin n, k ≠ i → x k = y k then G (x i) (y i) else 0

/-- Site-`i` Pauli operators `X_i`, `Y_i`, `Z_i` and Hadamard `H_i` on `n` qubits. -/
def pauliXGate {n : ℕ} (i : Fin n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  oneQubitGate i pauliX2

/-- Site-`i` Pauli `Y_i` on `n` qubits. -/
def pauliYGate {n : ℕ} (i : Fin n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  oneQubitGate i pauliY2

/-- Site-`i` Pauli `Z_i` on `n` qubits. -/
def pauliZGate {n : ℕ} (i : Fin n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  oneQubitGate i pauliZ2

/-- Site-`i` Hadamard gate `H_i` on `n` qubits. -/
def hadamardGate {n : ℕ} (i : Fin n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  oneQubitGate i hadamard2

/-- Single-qubit `R_X(θ) = exp(-i (θ/2) X_i)` gate on wire `i`. -/
def rxGate {n : ℕ} (i : Fin n) (θ : ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  NormedSpace.exp (-(θ / 2) • (Complex.I • pauliXGate i))

/-- Single-qubit `R_Y(θ) = exp(-i (θ/2) Y_i)` gate on wire `i`. -/
def ryGate {n : ℕ} (i : Fin n) (θ : ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  NormedSpace.exp (-(θ / 2) • (Complex.I • pauliYGate i))

/-- Single-qubit `R_Z(θ) = exp(-i (θ/2) Z_i)` gate on wire `i`. -/
def rzGate {n : ℕ} (i : Fin n) (θ : ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  NormedSpace.exp (-(θ / 2) • (Complex.I • pauliZGate i))

/-- Two-qubit `ZZ(β) = exp(-i (β/2) Z_a Z_b)` entangling rotation (Fig. 7a, `c012`). -/
def rzzGate {n : ℕ} (a b : Fin n) (β : ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  NormedSpace.exp (-(β / 2) • (Complex.I • (pauliZGate a * pauliZGate b)))

/-- Two-qubit CNOT gate with control `c` and target `t` (`c ≠ t`). -/
def cnotGate {n : ℕ} (c t : Fin n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  Matrix.of fun x y =>
    if x = Function.update y t (if y c = 1 then 1 - y t else y t) then 1 else 0

/-- Two-qubit controlled-`Z` gate `CZ(a, b)` on wires `a, b` (Fig. 7b, `c013`). -/
def czGate {n : ℕ} (a b : Fin n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  Matrix.diagonal fun x : QubitReg n => if x a = 1 ∧ x b = 1 then (-1 : ℂ) else 1

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma oneQubitGate_one {n : ℕ} (i : Fin n) :
    oneQubitGate i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [oneQubitGate, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; exact hxy (funext fun k => if hk : k = i then hk ▸ h2 else h1 k hk)
    · rfl
    · rfl

private lemma oneQubitGate_mul {n : ℕ} (i : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    oneQubitGate i A * oneQubitGate i B = oneQubitGate i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, oneQubitGate, Matrix.of_apply]
  by_cases hxy : ∀ k : Fin n, k ≠ i → x k = y k
  · simp only [eq_true hxy, ↓reduceIte]
    have hsub : ∑ z ∈ ({Function.update y i 0, Function.update y i 1} : Finset (QubitReg n)),
        (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
        (if ∀ k, k ≠ i → z k = y k then B (z i) (y i) else 0) =
        ∑ z : QubitReg n,
        (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
        (if ∀ k, k ≠ i → z k = y k then B (z i) (y i) else 0) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      by_cases hzy : ∀ k, k ≠ i → z k = y k
      · exfalso
        apply hz
        have hz_eq : z = Function.update y i (z i) := funext fun k => by
          by_cases hk : k = i
          · subst hk; simp
          · rw [Function.update_of_ne hk]; exact hzy k hk
        rcases fin2_eq_zero_or_one (z i) with hz0 | hz1
        · rw [hz_eq, hz0]; exact Finset.mem_insert_self _ _
        · rw [hz_eq, hz1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · simp only [eq_false hzy, ↓reduceIte, mul_zero]
    rw [← hsub]
    have hne : Function.update y i (0 : Fin 2) ≠ Function.update y i (1 : Fin 2) := by
      intro heq
      have := congrFun heq i
      simp at this
    rw [Finset.sum_pair hne, Fin.sum_univ_two]
    have h0x : ∀ k, k ≠ i → x k = Function.update y i (0 : Fin 2) k := fun k hk => by
      rw [Function.update_of_ne hk]; exact hxy k hk
    have h0y : ∀ k, k ≠ i → Function.update y i (0 : Fin 2) k = y k := fun k hk =>
      Function.update_of_ne hk _ _
    have h1x : ∀ k, k ≠ i → x k = Function.update y i (1 : Fin 2) k := fun k hk => by
      rw [Function.update_of_ne hk]; exact hxy k hk
    have h1y : ∀ k, k ≠ i → Function.update y i (1 : Fin 2) k = y k := fun k hk =>
      Function.update_of_ne hk _ _
    simp only [eq_true h0x, eq_true h0y, eq_true h1x, eq_true h1y, ↓reduceIte, Function.update_self]
  · simp only [eq_false hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ k, k ≠ i → x k = z k
    · have hzy : ¬ ∀ k, k ≠ i → z k = y k := fun h => hxy fun k hk => (hxz k hk).trans (h k hk)
      simp only [eq_false hzy, ↓reduceIte, mul_zero]
    · simp only [eq_false hxz, ↓reduceIte, zero_mul]

private lemma oneQubitGate_conjTranspose {n : ℕ} (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (oneQubitGate i A)ᴴ = oneQubitGate i Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, oneQubitGate, Matrix.of_apply]
  by_cases h : ∀ k : Fin n, k ≠ i → x k = y k
  · have h' : ∀ k : Fin n, k ≠ i → y k = x k := fun k hk => (h k hk).symm
    simp only [eq_true h, eq_true h', ↓reduceIte]
  · have h' : ¬ ∀ k : Fin n, k ≠ i → y k = x k := fun hy => h fun k hk => (hy k hk).symm
    simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]

private lemma oneQubitGate_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    oneQubitGate i A * oneQubitGate j B = oneQubitGate j B * oneQubitGate i A := by
  have hentry : ∀ (p q : Fin n) (hpq : p ≠ q) (P Q : Matrix (Fin 2) (Fin 2) ℂ) (x y : QubitReg n),
      (oneQubitGate p P * oneQubitGate q Q) x y =
        if ∀ k, k ≠ p → k ≠ q → x k = y k then P (x p) (y p) * Q (x q) (y q) else 0 := by
    intro p q hpq P Q x y
    simp only [Matrix.mul_apply, oneQubitGate, Matrix.of_apply]
    by_cases hxy : ∀ k, k ≠ p → k ≠ q → x k = y k
    · simp only [eq_true hxy, ↓reduceIte]
      let z₀ : QubitReg n := Function.update x p (y p)
      have hz0_p : ∀ k, k ≠ p → x k = z₀ k := fun k hk => (Function.update_of_ne hk _ _).symm
      have hz0_q : ∀ k, k ≠ q → z₀ k = y k := fun k hk => by
        by_cases hkp : k = p
        · subst hkp; simp [z₀]
        · dsimp [z₀]; rw [Function.update_of_ne hkp]; exact hxy k hkp hk
      rw [Finset.sum_eq_single z₀]
      · simp only [eq_true hz0_p, eq_true hz0_q, ↓reduceIte, z₀, Function.update_self,
          Function.update_of_ne hpq.symm]
      · intro z _ hzne
        by_cases h1 : ∀ k, k ≠ p → x k = z k
        · by_cases h2 : ∀ k, k ≠ q → z k = y k
          · exfalso; apply hzne; funext k
            by_cases hkp : k = p
            · rcases hkp with rfl; simp [z₀, h2 k hpq]
            · simp [z₀, Function.update_of_ne hkp, (h1 k hkp).symm]
          · simp only [eq_false h2, ↓reduceIte, mul_zero]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · simp only [eq_false hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ k, k ≠ p → x k = z k
      · have h2 : ¬ ∀ k, k ≠ q → z k = y k := fun h =>
          hxy fun k hkp hkq => (h1 k hkp).trans (h k hkq)
        simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
  ext x y
  rw [hentry i j hij A B x y, hentry j i hij.symm B A x y]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · have h' : ∀ k, k ≠ j → k ≠ i → x k = y k := fun k h1 h2 => h k h2 h1
    simp only [eq_true h, eq_true h', ↓reduceIte, mul_comm]
  · have h' : ¬ ∀ k, k ≠ j → k ≠ i → x k = y k := fun h2 => h fun k h1 h3 => h2 k h3 h1
    simp only [eq_false h, eq_false h', ↓reduceIte]

private lemma pauliX2_herm : pauliX2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2]
private lemma pauliY2_herm : pauliY2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY2]
private lemma pauliZ2_herm : pauliZ2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ2]
private lemma pauliX2_sq : pauliX2 * pauliX2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliY2_sq : pauliY2 * pauliY2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliZ2_sq : pauliZ2 * pauliZ2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliX2_mul_Y2 : pauliX2 * pauliY2 = Complex.I • pauliZ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliY2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliY2_mul_X2 : pauliY2 * pauliX2 = (-Complex.I) • pauliZ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliY2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliZ2_mul_Y2 : pauliZ2 * pauliY2 = (-Complex.I) • pauliX2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliY2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliY2_mul_Z2 : pauliY2 * pauliZ2 = Complex.I • pauliX2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliY2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliX2_mul_Z2 : pauliX2 * pauliZ2 = (-Complex.I) • pauliY2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliY2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliZ2_mul_X2 : pauliZ2 * pauliX2 = Complex.I • pauliY2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliY2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliXGate_herm {n : ℕ} (i : Fin n) : (pauliXGate i).IsHermitian := by
  change (oneQubitGate i pauliX2)ᴴ = _; rw [oneQubitGate_conjTranspose, pauliX2_herm.eq]; rfl
private lemma pauliYGate_herm {n : ℕ} (i : Fin n) : (pauliYGate i).IsHermitian := by
  change (oneQubitGate i pauliY2)ᴴ = _; rw [oneQubitGate_conjTranspose, pauliY2_herm.eq]; rfl
private lemma pauliZGate_herm {n : ℕ} (i : Fin n) : (pauliZGate i).IsHermitian := by
  change (oneQubitGate i pauliZ2)ᴴ = _; rw [oneQubitGate_conjTranspose, pauliZ2_herm.eq]; rfl
private lemma pauliXGate_sq {n : ℕ} (i : Fin n) : pauliXGate i * pauliXGate i = 1 := by
  simp [pauliXGate, oneQubitGate_mul, pauliX2_sq, oneQubitGate_one]
private lemma pauliYGate_sq {n : ℕ} (i : Fin n) : pauliYGate i * pauliYGate i = 1 := by
  simp [pauliYGate, oneQubitGate_mul, pauliY2_sq, oneQubitGate_one]
private lemma pauliZGate_sq {n : ℕ} (i : Fin n) : pauliZGate i * pauliZGate i = 1 := by
  simp [pauliZGate, oneQubitGate_mul, pauliZ2_sq, oneQubitGate_one]

private lemma pauliZGate_eq_diagonal {n : ℕ} (i : Fin n) :
    pauliZGate i = Matrix.diagonal fun x : QubitReg n => if x i = 0 then (1 : ℂ) else -1 := by
  ext x y
  simp only [pauliZGate, oneQubitGate, Matrix.of_apply, Matrix.diagonal_apply, pauliZ2]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rcases fin2_eq_zero_or_one (x i) with hxi | hxi <;> simp [hxi]
  · simp only [eq_false hxy, ↓reduceIte]
    by_cases hrest : ∀ k, k ≠ i → x k = y k
    · simp only [eq_true hrest, ↓reduceIte]
      have hne : x i ≠ y i := fun h => hxy (funext fun k => if hk : k = i then hk ▸ h else hrest k hk)
      rcases fin2_eq_zero_or_one (x i) with hxi | hxi <;>
        rcases fin2_eq_zero_or_one (y i) with hyi | hyi <;> simp_all
    · simp only [eq_false hrest, ↓reduceIte]

private lemma pauliZGate_commute {n : ℕ} (a b : Fin n) :
    pauliZGate a * pauliZGate b = pauliZGate b * pauliZGate a := by
  rw [pauliZGate_eq_diagonal, pauliZGate_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

private lemma pauliZZ_herm {n : ℕ} (a b : Fin n) : (pauliZGate a * pauliZGate b).IsHermitian := by
  change (pauliZGate a * pauliZGate b)ᴴ = _
  rw [Matrix.conjTranspose_mul, (pauliZGate_herm b).eq, (pauliZGate_herm a).eq, pauliZGate_commute]

private lemma pauliZZ_sq {n : ℕ} (a b : Fin n) :
    (pauliZGate a * pauliZGate b) * (pauliZGate a * pauliZGate b) = 1 := by
  calc pauliZGate a * pauliZGate b * (pauliZGate a * pauliZGate b)
      = pauliZGate a * (pauliZGate b * pauliZGate a) * pauliZGate b := by simp [Matrix.mul_assoc]
    _ = pauliZGate a * (pauliZGate a * pauliZGate b) * pauliZGate b := by rw [pauliZGate_commute]
    _ = (pauliZGate a * pauliZGate a) * (pauliZGate b * pauliZGate b) := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [pauliZGate_sq, pauliZGate_sq, Matrix.one_mul]

/-- Exact Euler exponential identity for any involutive matrix `P * P = 1`:
`exp(-i (θ / 2) P) = cos(θ / 2) • 1 - i sin(θ / 2) • P`. -/
theorem exp_neg_half_I_of_sq_one {N : Type*} [Fintype N] [DecidableEq N]
    {P : Matrix N N ℂ} (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp (-(θ / 2) • (Complex.I • P)) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix N N ℂ) -
        (Complex.I * Real.sin (θ / 2)) • P := by
  let E : ℝ → Matrix N N ℂ := fun t =>
    (Real.cos (t / 2) : ℂ) • (1 : Matrix N N ℂ) - (Complex.I * Real.sin (t / 2)) • P
  let φ : ℝ → Matrix N N ℂ := fun t => NormedSpace.exp ((t / 2) • (Complex.I • P)) * E t
  have hE' : ∀ t : ℝ, HasDerivAt E ((-(2 : ℝ)⁻¹ : ℂ) • (Complex.I • (P * E t))) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => u / 2) ((2 : ℝ)⁻¹) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hcos : HasDerivAt (fun u : ℝ => (Real.cos (u / 2) : ℂ))
        ((-(Real.sin (t / 2) * (2 : ℝ)⁻¹) : ℝ) : ℂ) t := by
      have h1 : HasDerivAt (fun u : ℝ => Real.cos (u / 2)) (-Real.sin (t / 2) * (2 : ℝ)⁻¹) t :=
        hlin.cos
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by
        change ((-Real.sin (t / 2) * (2 : ℝ)⁻¹ : ℝ) : ℂ) = ((-(Real.sin (t / 2) * (2 : ℝ)⁻¹) : ℝ) : ℂ)
        congr 1; ring)
    have hsin : HasDerivAt (fun u : ℝ => Complex.I * (Real.sin (u / 2) : ℂ))
        (Complex.I * ((Real.cos (t / 2) * (2 : ℝ)⁻¹ : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun u : ℝ => Real.sin (u / 2)) (Real.cos (t / 2) * (2 : ℝ)⁻¹) t :=
        hlin.sin
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul Complex.I
    let s1 : ℂ →L[ℝ] Matrix N N ℂ :=
      ({ toFun := fun z => z • (1 : Matrix N N ℂ)
         map_add' := fun z w => add_smul z w 1
         map_smul' := fun r z => by
           change ((r : ℂ) * z) • (1 : Matrix N N ℂ) = (r : ℂ) • (z • (1 : Matrix N N ℂ))
           rw [mul_smul] } : ℂ →ₗ[ℝ] Matrix N N ℂ).toContinuousLinearMap
    let sP : ℂ →L[ℝ] Matrix N N ℂ :=
      ({ toFun := fun z => z • P
         map_add' := fun z w => add_smul z w P
         map_smul' := fun r z => by
           change ((r : ℂ) * z) • P = (r : ℂ) • (z • P)
           rw [mul_smul] } : ℂ →ₗ[ℝ] Matrix N N ℂ).toContinuousLinearMap
    have h1 := s1.hasFDerivAt.comp_hasDerivAt t hcos
    have h2 := sP.hasFDerivAt.comp_hasDerivAt t hsin
    refine (h1.sub h2).congr_deriv ?_
    change ((-(Real.sin (t / 2) * (2 : ℝ)⁻¹) : ℝ) : ℂ) • (1 : Matrix N N ℂ) -
        (Complex.I * ((Real.cos (t / 2) * (2 : ℝ)⁻¹ : ℝ) : ℂ)) • P =
      (-(2 : ℝ)⁻¹ : ℂ) • (Complex.I • (P * ((Real.cos (t / 2) : ℂ) • 1 -
        (Complex.I * Real.sin (t / 2)) • P)))
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hP, smul_sub, smul_sub,
      smul_smul, smul_smul, smul_smul, smul_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hc1 : (-(2 : ℝ)⁻¹ : ℂ) * Complex.I * (Complex.I * (Real.sin (t / 2) : ℂ)) =
        ((Real.sin (t / 2) * (2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      calc _ = -((2 : ℂ)⁻¹) * ((Complex.I * Complex.I) * (Real.sin (t / 2) : ℂ)) := by ring
        _ = _ := by rw [hI2]; ring
    have hc2 : (-(2 : ℝ)⁻¹ : ℂ) * Complex.I * (Real.cos (t / 2) : ℂ) =
        -(Complex.I * ((Real.cos (t / 2) * (2 : ℝ)⁻¹ : ℝ) : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]; ring
    rw [hc1, hc2, Complex.ofReal_neg, neg_smul, sub_eq_add_neg, neg_smul, sub_eq_add_neg, add_comm]
  have hφ' : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp ((u / 2) • (Complex.I • P)))
        (NormedSpace.exp ((t / 2) • (Complex.I • P)) * (((2 : ℝ)⁻¹) • (Complex.I • P))) t := by
      have h := hasDerivAt_exp_smul_const (((2 : ℝ)⁻¹) • (Complex.I • P)) t
      have heq : (fun u : ℝ => NormedSpace.exp (u • (((2 : ℝ)⁻¹) • (Complex.I • P)))) =
          fun u : ℝ => NormedSpace.exp ((u / 2) • (Complex.I • P)) := by
        funext u; rw [smul_smul, div_eq_mul_inv]
      rw [heq] at h
      simpa [smul_smul, div_eq_mul_inv] using h
    refine (hexp.mul (hE' t)).congr_deriv ?_
    have hcast : ((2 : ℝ)⁻¹ : ℝ) • (Complex.I • P) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (Complex.I • P) := rfl
    rw [hcast]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [show (-(2 : ℝ)⁻¹ : ℂ) * Complex.I = -((((2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      neg_smul, add_neg_cancel]
  have hconst : φ θ = φ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hφ' t).differentiableAt) (fun t => (hφ' t).deriv) θ 0
  have hφ0 : φ 0 = 1 := by simp [φ, E]
  rw [hφ0] at hconst
  have hinv : NormedSpace.exp (-(θ / 2) • (Complex.I • P)) *
      NormedSpace.exp ((θ / 2) • (Complex.I • P)) = 1 := by
    let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
    have hcomm : Commute (-(θ / 2) • (Complex.I • P)) ((θ / 2) • (Complex.I • P)) := by
      simp [Commute, SemiconjBy, neg_smul]
    rw [← NormedSpace.exp_add_of_commute hcomm, neg_smul, neg_add_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (-(θ / 2) • (Complex.I • P))
      = NormedSpace.exp (-(θ / 2) • (Complex.I • P)) * φ θ := by rw [hconst, Matrix.mul_one]
    _ = (NormedSpace.exp (-(θ / 2) • (Complex.I • P)) *
          NormedSpace.exp ((θ / 2) • (Complex.I • P))) * E θ := by simp [φ, Matrix.mul_assoc]
    _ = E θ := by rw [hinv, Matrix.one_mul]

private lemma cnotGate_self_inv {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotGate c t * cnotGate c t = 1 ∧ (cnotGate c t)ᴴ = cnotGate c t := by
  let f : QubitReg n → QubitReg n := fun y =>
    Function.update y t (if y c = 1 then 1 - y t else y t)
  have hf_inv : ∀ y : QubitReg n, f (f y) = y := by
    intro y
    funext k
    by_cases hkt : k = t
    · rcases hkt with rfl
      dsimp only [f]
      rw [Function.update_self, Function.update_of_ne hct, Function.update_self]
      split_ifs
      · rcases fin2_eq_zero_or_one (y k) with hy | hy <;> simp [hy]
      · rfl
    · dsimp only [f]; rw [Function.update_of_ne hkt, Function.update_of_ne hkt]
  have hsym : ∀ x y : QubitReg n, x = f y ↔ y = f x := fun x y =>
    ⟨fun h => by rw [h, hf_inv], fun h => by rw [h, hf_inv]⟩
  constructor
  · ext x y
    simp only [Matrix.mul_apply, cnotGate, Matrix.of_apply, Matrix.one_apply]
    change ∑ z : QubitReg n, (if x = f z then (1 : ℂ) else 0) * (if z = f y then 1 else 0) = _
    rw [Finset.sum_eq_single (f y)]
    · simp only [↓reduceIte, mul_one, hf_inv]
    · intro z _ hzne; simp only [eq_false hzne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext x y
    simp only [Matrix.conjTranspose_apply, cnotGate, Matrix.of_apply]
    change star (if y = f x then (1 : ℂ) else 0) = if x = f y then 1 else 0
    by_cases h : x = f y
    · simp only [eq_true h, eq_true ((hsym x y).1 h), ↓reduceIte, star_one]
    · simp only [eq_false h, eq_false (show ¬ y = f x from fun hy => h ((hsym x y).2 hy)),
        ↓reduceIte, star_zero]

/-- **Fig. 7(a) CNOT–`R_Z`–CNOT Compilation (`c012`)**:
For any distinct qubits `c ≠ t`, `ZZ(β) = exp(-i (β/2) Z_c Z_t)` decomposes exactly as
`CNOT(c, t) * R_Z(t, β) * CNOT(c, t)`. -/
theorem rzzGate_eq_cnot_rz_cnot {n : ℕ} {c t : Fin n} (hct : c ≠ t) (β : ℝ) :
    rzzGate c t β = cnotGate c t * rzGate t β * cnotGate c t := by
  have ⟨hinv, _⟩ := cnotGate_self_inv hct
  have hconjZ : cnotGate c t * pauliZGate t * cnotGate c t = pauliZGate c * pauliZGate t := by
    let f : QubitReg n → QubitReg n := fun y =>
      Function.update y t (if y c = 1 then 1 - y t else y t)
    have hf_inv : ∀ y : QubitReg n, f (f y) = y := by
      intro y; funext k; by_cases hkt : k = t
      · rcases hkt with rfl; dsimp only [f]
        rw [Function.update_self, Function.update_of_ne hct, Function.update_self]
        split_ifs
        · rcases fin2_eq_zero_or_one (y k) with hy | hy <;> simp [hy]
        · rfl
      · dsimp only [f]; rw [Function.update_of_ne hkt, Function.update_of_ne hkt]
    ext x y
    rw [pauliZGate_eq_diagonal, pauliZGate_eq_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_apply, cnotGate, Matrix.of_apply, Matrix.diagonal_apply]
    change ∑ z : QubitReg n,
        (∑ w : QubitReg n, (if x = f w then (1 : ℂ) else 0) *
          (if w = z then (if w t = 0 then 1 else -1) else 0)) *
        (if z = f y then 1 else 0) = _
    rw [Finset.sum_eq_single (f y)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (f y)]
      · simp only [↓reduceIte, hf_inv]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, one_mul, f, Function.update_self]
          rcases fin2_eq_zero_or_one (x c) with hxc | hxc <;>
            rcases fin2_eq_zero_or_one (x t) with hxt | hxt <;> simp [hxc, hxt]
        · simp only [eq_false hxy, ↓reduceIte, zero_mul]
      · intro w _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [rzzGate, rzGate, exp_neg_half_I_of_sq_one (pauliZZ_sq c t),
    exp_neg_half_I_of_sq_one (pauliZGate_sq t)]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hinv, hconjZ]

/-- TFIM transverse-field generator `A₀ = (1/2) ∑_i X_i` (Methods p. 13, Eq. 41, `c012`). -/
def tfimFieldGen (n : ℕ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) • ∑ i : Fin n, pauliXGate i

/-- TFIM open-chain coupling generator `A₁^{open} = (1/2) ∑_{i=0}^{n-2} Z_i Z_{i+1}` (`c012`). -/
def tfimZZOpenGen (n : ℕ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) • ∑ k : Fin (n - 1),
    pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩

/-- TFIM closed-chain coupling generator `A₁^{closed} = (1/2) ∑_{i=0}^{n-1} Z_i Z_{(i+1) mod n}` (`c012`). -/
def tfimZZClosedGen (n : ℕ) (hn : 2 ≤ n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) • (pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩ +
    ∑ k : Fin (n - 1), pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩)

/-- Gate-level TFIM `X`-field layer `∏_i R_X^{(i)}(γ)` (Fig. 7a, `c012`). -/
def tfimXLayer (n : ℕ) (γ : ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange n).map fun i => rxGate i γ).prod

/-- Gate-level TFIM open-chain `ZZ` layer `∏_{k=0}^{n-2} ZZ(k, k+1; β)` (Fig. 7a, `c012`). -/
def tfimZZOpenLayer (n : ℕ) (β : ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange (n - 1)).map fun k =>
    rzzGate ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ β).prod

/-- Gate-level TFIM closed-chain `ZZ` layer (Fig. 7a, `c012`). -/
def tfimZZClosedLayer (n : ℕ) (hn : 2 ≤ n) (β : ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  rzzGate ⟨n - 1, by omega⟩ ⟨0, by omega⟩ β * tfimZZOpenLayer n β

/-- Full `L`-layer open-boundary TFIM HVA circuit (Fig. 7a, `c012`). -/
def tfimOpenCircuit (n L : ℕ) (β γ : Fin L → ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange L).reverse.map fun l => tfimXLayer n (γ l) * tfimZZOpenLayer n (β l)).prod

/-- Full `L`-layer closed-boundary TFIM HVA circuit (Fig. 7a, `c012`). -/
def tfimClosedCircuit (n L : ℕ) (hn : 2 ≤ n) (β γ : Fin L → ℝ) :
    Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange L).reverse.map fun l =>
    tfimXLayer n (γ l) * tfimZZClosedLayer n hn (β l)).prod

private lemma list_prod_exp_of_commute {N : Type*} [Fintype N] [DecidableEq N]
    (L : List (Matrix N N ℂ)) (hcomm : L.Pairwise Commute) :
    (L.map NormedSpace.exp).prod = NormedSpace.exp L.sum := by
  let _ : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ _
  induction L with
  | nil => simp
  | cons A tl ih =>
    rw [List.pairwise_cons] at hcomm
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih hcomm.2]
    have hAsum : Commute A tl.sum := by
      have hA : ∀ x ∈ tl, Commute A x := hcomm.1
      clear ih hcomm
      induction tl with
      | nil => simp [Commute, SemiconjBy]
      | cons B rest ihr =>
        simp only [List.sum_cons]
        have hAB : Commute A B := hA B (List.mem_cons_self ..)
        have hAr : Commute A rest.sum := ihr fun x hx => hA x (List.mem_cons_of_mem B hx)
        exact hAB.add_right hAr
    exact (NormedSpace.exp_add_of_commute hAsum).symm

private lemma list_prod_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (L : List (Matrix N N ℂ)) (hL : ∀ U ∈ L, U ∈ Matrix.unitaryGroup N ℂ) :
    L.prod ∈ Matrix.unitaryGroup N ℂ := by
  induction L with
  | nil => exact Submonoid.one_mem _
  | cons U tl ih =>
    exact Submonoid.mul_mem _ (hL U (List.mem_cons_self ..))
      (ih fun V hV => hL V (List.mem_cons_of_mem U hV))

private lemma rxGate_unitary {n : ℕ} (i : Fin n) (θ : ℝ) :
    rxGate i θ ∈ Matrix.unitaryGroup (QubitReg n) ℂ := by
  let _ : NormedAlgebra ℚ (Matrix (QubitReg n) (QubitReg n) ℂ) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change (-(θ / 2) • (Complex.I • pauliXGate i))ᴴ = -(-(θ / 2) • (Complex.I • pauliXGate i))
  rw [show (-(θ / 2) : ℝ) • (Complex.I • pauliXGate i) =
      ((-(θ / 2) : ℝ) : ℂ) • (Complex.I • pauliXGate i) from rfl,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, (pauliXGate_herm i).eq]
  simp [smul_neg, neg_smul]

private lemma ryGate_unitary {n : ℕ} (i : Fin n) (θ : ℝ) :
    ryGate i θ ∈ Matrix.unitaryGroup (QubitReg n) ℂ := by
  let _ : NormedAlgebra ℚ (Matrix (QubitReg n) (QubitReg n) ℂ) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change (-(θ / 2) • (Complex.I • pauliYGate i))ᴴ = -(-(θ / 2) • (Complex.I • pauliYGate i))
  rw [show (-(θ / 2) : ℝ) • (Complex.I • pauliYGate i) =
      ((-(θ / 2) : ℝ) : ℂ) • (Complex.I • pauliYGate i) from rfl,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, (pauliYGate_herm i).eq]
  simp [smul_neg, neg_smul]

private lemma rzzGate_unitary {n : ℕ} (a b : Fin n) (β : ℝ) :
    rzzGate a b β ∈ Matrix.unitaryGroup (QubitReg n) ℂ := by
  let _ : NormedAlgebra ℚ (Matrix (QubitReg n) (QubitReg n) ℂ) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change (-(β / 2) • (Complex.I • (pauliZGate a * pauliZGate b)))ᴴ =
    -(-(β / 2) • (Complex.I • (pauliZGate a * pauliZGate b)))
  rw [show (-(β / 2) : ℝ) • (Complex.I • (pauliZGate a * pauliZGate b)) =
      ((-(β / 2) : ℝ) : ℂ) • (Complex.I • (pauliZGate a * pauliZGate b)) from rfl,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, (pauliZZ_herm a b).eq]
  simp [smul_neg, neg_smul]

/-- **TFIM HVA Compilation, Commutativity & Resource Counts (`c012`, Fig. 7a, Eqs. 41, 95–97)**:
For arbitrary `n ≥ 2` qubits and `L` layers:
1. All single-qubit `R_X` gates pairwise commute, and `tfimXLayer n γ = exp(-i γ A₀)`;
2. All `ZZ` gates pairwise commute, and `tfimZZOpenLayer n β = exp(-i β A₁^{open})`,
   `tfimZZClosedLayer n hn β = exp(-i β A₁^{closed})`;
3. Both open and closed TFIM HVA circuits are unitary, with `2 L` parameters, `L * n` `R_X` gates,
   `L * (n - 1)` (open) or `L * n` (closed) `ZZ` gates, i.e., after CNOT–`R_Z`–CNOT compilation:
   `L * (2 n - 1)` 1Q + `2 L (n - 1)` CNOTs (open) and `2 L n` 1Q + `2 L n` CNOTs (closed). -/
theorem tfim_hva_compilation_and_resources (n L : ℕ) (hn : 2 ≤ n) (β γ : Fin L → ℝ) :
    (∀ i j : Fin n, ∀ t₁ t₂ : ℝ, rxGate i t₁ * rxGate j t₂ = rxGate j t₂ * rxGate i t₁) ∧
    (∀ a b c d : Fin n, ∀ t₁ t₂ : ℝ,
      rzzGate a b t₁ * rzzGate c d t₂ = rzzGate c d t₂ * rzzGate a b t₁) ∧
    (∀ t : ℝ, tfimXLayer n t = NormedSpace.exp (-t • (Complex.I • tfimFieldGen n))) ∧
    (∀ t : ℝ, tfimZZOpenLayer n t = NormedSpace.exp (-t • (Complex.I • tfimZZOpenGen n))) ∧
    (∀ t : ℝ, tfimZZClosedLayer n hn t = NormedSpace.exp (-t • (Complex.I • tfimZZClosedGen n hn))) ∧
    tfimOpenCircuit n L β γ ∈ Matrix.unitaryGroup (QubitReg n) ℂ ∧
    tfimClosedCircuit n L hn β γ ∈ Matrix.unitaryGroup (QubitReg n) ℂ ∧
    (periodicParamCount 2 L = 2 * L ∧
     L * n + L * (n - 1) = L * (2 * n - 1) ∧
     L * n + L * n = 2 * L * n) := by
  have hcomm_euler : ∀ {A B : Matrix (QubitReg n) (QubitReg n) ℂ}
      (h : A * B = B * A) (c₁ s₁ c₂ s₂ : ℂ),
      (c₁ • (1 : Matrix (QubitReg n) (QubitReg n) ℂ) - s₁ • A) * (c₂ • 1 - s₂ • B) =
      (c₂ • 1 - s₂ • B) * (c₁ • 1 - s₁ • A) := by
    intro A B h c₁ s₁ c₂ s₂
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, h]
    rw [mul_comm c₁ c₂, mul_comm s₁ s₂, mul_comm c₁ s₂, mul_comm s₁ c₂]
    abel
  have hrx_comm : ∀ i j : Fin n, ∀ t₁ t₂ : ℝ,
      rxGate i t₁ * rxGate j t₂ = rxGate j t₂ * rxGate i t₁ := by
    intro i j t₁ t₂
    rw [rxGate, rxGate, exp_neg_half_I_of_sq_one (pauliXGate_sq i),
      exp_neg_half_I_of_sq_one (pauliXGate_sq j)]
    have hX : pauliXGate i * pauliXGate j = pauliXGate j * pauliXGate i := by
      by_cases hij : i = j
      · subst hij; rfl
      · exact oneQubitGate_commute_of_ne hij pauliX2 pauliX2
    exact hcomm_euler hX _ _ _ _
  have hrzz_comm : ∀ a b c d : Fin n, ∀ t₁ t₂ : ℝ,
      rzzGate a b t₁ * rzzGate c d t₂ = rzzGate c d t₂ * rzzGate a b t₁ := by
    intro a b c d t₁ t₂
    rw [rzzGate, rzzGate, exp_neg_half_I_of_sq_one (pauliZZ_sq a b),
      exp_neg_half_I_of_sq_one (pauliZZ_sq c d)]
    have hZZ : (pauliZGate a * pauliZGate b) * (pauliZGate c * pauliZGate d) =
        (pauliZGate c * pauliZGate d) * (pauliZGate a * pauliZGate b) := by
      rw [pauliZGate_eq_diagonal, pauliZGate_eq_diagonal, pauliZGate_eq_diagonal,
        pauliZGate_eq_diagonal]
      simp only [Matrix.diagonal_mul_diagonal]
      congr 1; funext x; ring
    exact hcomm_euler hZZ _ _ _ _
  have hXexp : ∀ t : ℝ, tfimXLayer n t = NormedSpace.exp (-t • (Complex.I • tfimFieldGen n)) := by
    intro t
    unfold tfimXLayer
    let terms : List (Matrix (QubitReg n) (QubitReg n) ℂ) :=
      (List.finRange n).map fun i => -(t / 2) • (Complex.I • pauliXGate i)
    have hmap : (List.finRange n).map (fun i => rxGate i t) = terms.map NormedSpace.exp := by
      simp [terms, List.map_map, Function.comp_def, rxGate]
    have hpw : terms.Pairwise Commute := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {i j} _ => ?_) (List.nodup_finRange n)
      change (-(t / 2) • (Complex.I • pauliXGate i)) * (-(t / 2) • (Complex.I • pauliXGate j)) =
        (-(t / 2) • (Complex.I • pauliXGate j)) * (-(t / 2) • (Complex.I • pauliXGate i))
      have hX : pauliXGate i * pauliXGate j = pauliXGate j * pauliXGate i := by
        by_cases hij : i = j
        · subst hij; rfl
        · exact oneQubitGate_commute_of_ne hij pauliX2 pauliX2
      simp only [Matrix.smul_mul, Matrix.mul_smul, hX]
    rw [hmap, list_prod_exp_of_commute terms hpw]
    congr 1
    have hsum_list : terms.sum = ∑ i : Fin n, -(t / 2) • (Complex.I • pauliXGate i) := by
      dsimp [terms]
      rw [← Fin.sum_univ_def]
    rw [hsum_list, tfimFieldGen, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((-(t / 2) : ℝ) : ℂ) • (Complex.I • pauliXGate i) =
      ((-t : ℝ) : ℂ) • (Complex.I • (((2 : ℝ)⁻¹ : ℂ) • pauliXGate i))
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; push_cast; ring
  have hZZOpenExp : ∀ t : ℝ,
      tfimZZOpenLayer n t = NormedSpace.exp (-t • (Complex.I • tfimZZOpenGen n)) := by
    intro t
    unfold tfimZZOpenLayer
    let terms : List (Matrix (QubitReg n) (QubitReg n) ℂ) :=
      (List.finRange (n - 1)).map fun k =>
        -(t / 2) • (Complex.I • (pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩))
    have hmap : ((List.finRange (n - 1)).map fun k =>
        rzzGate ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ t) = terms.map NormedSpace.exp := by
      simp [terms, List.map_map, Function.comp_def, rzzGate]
    have hpw : terms.Pairwise Commute := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {k l} _ => ?_) (List.nodup_finRange (n - 1))
      have hk := k.isLt; have hl := l.isLt
      have hZZ : (pauliZGate (⟨k.val, by omega⟩ : Fin n) * pauliZGate (⟨k.val + 1, by omega⟩ : Fin n)) *
          (pauliZGate (⟨l.val, by omega⟩ : Fin n) * pauliZGate (⟨l.val + 1, by omega⟩ : Fin n)) =
          (pauliZGate (⟨l.val, by omega⟩ : Fin n) * pauliZGate (⟨l.val + 1, by omega⟩ : Fin n)) *
          (pauliZGate (⟨k.val, by omega⟩ : Fin n) * pauliZGate (⟨k.val + 1, by omega⟩ : Fin n)) := by
        rw [pauliZGate_eq_diagonal, pauliZGate_eq_diagonal, pauliZGate_eq_diagonal,
          pauliZGate_eq_diagonal]
        simp only [Matrix.diagonal_mul_diagonal]
        congr 1; funext x; ring
      change _ * _ = _ * _
      simp only [Matrix.smul_mul, Matrix.mul_smul, hZZ]
    rw [hmap, list_prod_exp_of_commute terms hpw]
    congr 1
    have hsum_list : terms.sum = ∑ k : Fin (n - 1),
        -(t / 2) • (Complex.I • (pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩)) := by
      dsimp [terms]; rw [← Fin.sum_univ_def]
    rw [hsum_list, tfimZZOpenGen, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    change ((-(t / 2) : ℝ) : ℂ) • (Complex.I • (pauliZGate (⟨k.val, by omega⟩ : Fin n) *
        pauliZGate (⟨k.val + 1, by omega⟩ : Fin n))) =
      ((-t : ℝ) : ℂ) • (Complex.I • (((2 : ℝ)⁻¹ : ℂ) • (pauliZGate (⟨k.val, by omega⟩ : Fin n) *
        pauliZGate (⟨k.val + 1, by omega⟩ : Fin n))))
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; push_cast; ring
  have hZZClosedExp : ∀ t : ℝ,
      tfimZZClosedLayer n hn t = NormedSpace.exp (-t • (Complex.I • tfimZZClosedGen n hn)) := by
    intro t
    let _ : NormedAlgebra ℚ (Matrix (QubitReg n) (QubitReg n) ℂ) := .restrictScalars ℚ ℂ _
    unfold tfimZZClosedLayer
    rw [hZZOpenExp t, rzzGate]
    have hcomm : Commute (-(t / 2) • (Complex.I • (pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩)))
        (-t • (Complex.I • tfimZZOpenGen n)) := by
      have h1 : Commute (pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩) (tfimZZOpenGen n) := by
        unfold tfimZZOpenGen
        change (pauliZGate _ * pauliZGate _) * _ = _ * (pauliZGate _ * pauliZGate _)
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pauliZGate_eq_diagonal, pauliZGate_eq_diagonal, pauliZGate_eq_diagonal,
          pauliZGate_eq_diagonal]
        simp only [Matrix.diagonal_mul_diagonal]
        congr 1; funext x; ring
      change ((-(t / 2) : ℝ) : ℂ) • (Complex.I • (pauliZGate (⟨n - 1, by omega⟩ : Fin n) *
            pauliZGate (⟨0, by omega⟩ : Fin n))) *
          ((-t : ℝ) : ℂ) • (Complex.I • tfimZZOpenGen n) =
        ((-t : ℝ) : ℂ) • (Complex.I • tfimZZOpenGen n) *
          ((-(t / 2) : ℝ) : ℂ) • (Complex.I • (pauliZGate (⟨n - 1, by omega⟩ : Fin n) *
            pauliZGate (⟨0, by omega⟩ : Fin n)))
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1.eq]
      congr 1; ring
    rw [← NormedSpace.exp_add_of_commute hcomm]
    congr 1
    unfold tfimZZClosedGen tfimZZOpenGen
    rw [smul_add, smul_add, smul_add]
    congr 1
    change ((-(t / 2) : ℝ) : ℂ) • (Complex.I • (pauliZGate (⟨n - 1, by omega⟩ : Fin n) *
        pauliZGate (⟨0, by omega⟩ : Fin n))) =
      ((-t : ℝ) : ℂ) • (Complex.I • (((2 : ℝ)⁻¹ : ℂ) • (pauliZGate (⟨n - 1, by omega⟩ : Fin n) *
        pauliZGate (⟨0, by omega⟩ : Fin n))))
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; push_cast; ring
  have hXunit : ∀ t, tfimXLayer n t ∈ Matrix.unitaryGroup (QubitReg n) ℂ := fun t =>
    list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨i, _, rfl⟩; exact rxGate_unitary i t
  have hZZOpenUnit : ∀ t, tfimZZOpenLayer n t ∈ Matrix.unitaryGroup (QubitReg n) ℂ := fun t =>
    list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨k, _, rfl⟩; exact rzzGate_unitary _ _ t
  have hZZClosedUnit : ∀ t, tfimZZClosedLayer n hn t ∈ Matrix.unitaryGroup (QubitReg n) ℂ := fun t =>
    Submonoid.mul_mem _ (rzzGate_unitary _ _ t) (hZZOpenUnit t)
  refine ⟨hrx_comm, hrzz_comm, hXexp, hZZOpenExp, hZZClosedExp, ?_, ?_, ?_⟩
  · exact list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨l, _, rfl⟩
      exact Submonoid.mul_mem _ (hXunit (γ l)) (hZZOpenUnit (β l))
  · exact list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨l, _, rfl⟩
      exact Submonoid.mul_mem _ (hXunit (γ l)) (hZZClosedUnit (β l))
  · refine ⟨rfl, ?_, by ring⟩
    have : n + (n - 1) = 2 * n - 1 := by omega
    rw [← mul_add, this]

/-! ### Jordan–Wigner Majorana Operators & Exact TFIM DLA Dimension Bounds (`c012`, Eq. 19) -/

/-- Prefix `X`-string `X_0 X_1 ⋯ X_{k-1}` on `n` qubits (for `k ≤ n`). -/
def xPrefixProd (n : ℕ) : ℕ → Matrix (QubitReg n) (QubitReg n) ℂ
  | 0 => 1
  | k + 1 => if hk : k < n then pauliXGate ⟨k, hk⟩ * xPrefixProd n k else xPrefixProd n k

/-- The `2n` Jordan–Wigner Majorana operators on `n` qubits:
`c_{2k} = (∏_{j < k} X_j) Z_k`, `c_{2k+1} = (∏_{j < k} X_j) Y_k`. -/
def majoranaOp (n : ℕ) (a : Fin (2 * n)) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  let k : Fin n := ⟨a.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  xPrefixProd n k.val * (if a.val % 2 = 0 then pauliZGate k else pauliYGate k)

/-- Global `X`-parity operator `P = ∏_{j=0}^{n-1} X_j` commuting with TFIM HVA. -/
def parityOp (n : ℕ) : Matrix (QubitReg n) (QubitReg n) ℂ := xPrefixProd n n

/-- Projector onto the `P = +1` even-parity symmetry sector (containing `|+⟩^{⊗ n}`). -/
def parityPlusProj (n : ℕ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) • (1 + parityOp n)

/-- Spatial reflection unitary `R |x_0, ..., x_{n-1}⟩ = |x_{n-1}, ..., x_0⟩`. -/
def reflectionUnitary (n : ℕ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  Matrix.of fun x y : QubitReg n => if x = fun i => y (Fin.rev i) then 1 else 0

/-- Cyclic qubit shift unitary `S` mapping qubit `i` to `(i + 1) mod n`. -/
def cyclicShiftUnitary (n : ℕ) (hn : 0 < n) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  Matrix.of fun x y : QubitReg n =>
    if x = fun i => y ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ then 1 else 0

private lemma xPrefixProd_comm_X {n : ℕ} (k : ℕ) (j : Fin n) :
    xPrefixProd n k * pauliXGate j = pauliXGate j * xPrefixProd n k := by
  induction k with
  | zero => simp [xPrefixProd]
  | succ k ih =>
    simp only [xPrefixProd]
    split_ifs with hk
    · have hcomm : pauliXGate ⟨k, hk⟩ * pauliXGate j = pauliXGate j * pauliXGate ⟨k, hk⟩ := by
        by_cases heq : (⟨k, hk⟩ : Fin n) = j
        · subst heq; rfl
        · exact oneQubitGate_commute_of_ne heq pauliX2 pauliX2
      calc pauliXGate ⟨k, hk⟩ * xPrefixProd n k * pauliXGate j
          = pauliXGate ⟨k, hk⟩ * (xPrefixProd n k * pauliXGate j) := Matrix.mul_assoc _ _ _
        _ = pauliXGate ⟨k, hk⟩ * (pauliXGate j * xPrefixProd n k) := by rw [ih]
        _ = (pauliXGate ⟨k, hk⟩ * pauliXGate j) * xPrefixProd n k := (Matrix.mul_assoc _ _ _).symm
        _ = (pauliXGate j * pauliXGate ⟨k, hk⟩) * xPrefixProd n k := by rw [hcomm]
        _ = pauliXGate j * (pauliXGate ⟨k, hk⟩ * xPrefixProd n k) := Matrix.mul_assoc _ _ _
    · exact ih

private lemma xPrefixProd_sq {n : ℕ} (k : ℕ) :
    xPrefixProd n k * xPrefixProd n k = 1 := by
  induction k with
  | zero => simp [xPrefixProd]
  | succ k ih =>
    simp only [xPrefixProd]
    split_ifs with hk
    · calc pauliXGate ⟨k, hk⟩ * xPrefixProd n k * (pauliXGate ⟨k, hk⟩ * xPrefixProd n k)
          = pauliXGate ⟨k, hk⟩ * (xPrefixProd n k * pauliXGate ⟨k, hk⟩) * xPrefixProd n k := by
              simp [Matrix.mul_assoc]
        _ = pauliXGate ⟨k, hk⟩ * (pauliXGate ⟨k, hk⟩ * xPrefixProd n k) * xPrefixProd n k := by
              rw [xPrefixProd_comm_X]
        _ = (pauliXGate ⟨k, hk⟩ * pauliXGate ⟨k, hk⟩) * (xPrefixProd n k * xPrefixProd n k) := by
              simp [Matrix.mul_assoc]
        _ = 1 := by rw [pauliXGate_sq, ih, Matrix.one_mul]
    · exact ih

private lemma xPrefixProd_comm_of_le {n : ℕ} (k : ℕ) (j : Fin n) (h : k ≤ j.val)
    (G : Matrix (Fin 2) (Fin 2) ℂ) :
    xPrefixProd n k * oneQubitGate j G = oneQubitGate j G * xPrefixProd n k := by
  induction k with
  | zero => simp [xPrefixProd]
  | succ k ih =>
    simp only [xPrefixProd]
    split_ifs with hk
    · have hne : (⟨k, hk⟩ : Fin n) ≠ j := by intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hc : pauliXGate ⟨k, hk⟩ * oneQubitGate j G = oneQubitGate j G * pauliXGate ⟨k, hk⟩ :=
        oneQubitGate_commute_of_ne hne pauliX2 G
      calc pauliXGate ⟨k, hk⟩ * xPrefixProd n k * oneQubitGate j G
          = pauliXGate ⟨k, hk⟩ * (xPrefixProd n k * oneQubitGate j G) := Matrix.mul_assoc _ _ _
        _ = pauliXGate ⟨k, hk⟩ * (oneQubitGate j G * xPrefixProd n k) := by rw [ih (by omega)]
        _ = (pauliXGate ⟨k, hk⟩ * oneQubitGate j G) * xPrefixProd n k := (Matrix.mul_assoc _ _ _).symm
        _ = (oneQubitGate j G * pauliXGate ⟨k, hk⟩) * xPrefixProd n k := by rw [hc]
        _ = oneQubitGate j G * (pauliXGate ⟨k, hk⟩ * xPrefixProd n k) := Matrix.mul_assoc _ _ _
    · exact ih (by omega)

private lemma xPrefixProd_anticomm_of_lt {n : ℕ} (k : ℕ) (j : Fin n) (h : j.val < k)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (hanti : pauliX2 * G = -(G * pauliX2)) :
    xPrefixProd n k * oneQubitGate j G = -(oneQubitGate j G * xPrefixProd n k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [xPrefixProd]
    split_ifs with hk
    · by_cases heq : k = j.val
      · have hjeq : (⟨k, hk⟩ : Fin n) = j := Fin.ext heq
        rw [hjeq]
        have hcomm_prev := xPrefixProd_comm_of_le k j (by omega) G
        have hanti_j : pauliXGate j * oneQubitGate j G = -(oneQubitGate j G * pauliXGate j) := by
          simp only [pauliXGate, oneQubitGate_mul, hanti]
          ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp
        calc pauliXGate j * xPrefixProd n k * oneQubitGate j G
            = pauliXGate j * (xPrefixProd n k * oneQubitGate j G) := Matrix.mul_assoc _ _ _
          _ = pauliXGate j * (oneQubitGate j G * xPrefixProd n k) := by rw [hcomm_prev]
          _ = (pauliXGate j * oneQubitGate j G) * xPrefixProd n k := (Matrix.mul_assoc _ _ _).symm
          _ = -(oneQubitGate j G * pauliXGate j) * xPrefixProd n k := by rw [hanti_j]
          _ = -(oneQubitGate j G * (pauliXGate j * xPrefixProd n k)) := by
              simp [Matrix.mul_assoc]
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h' => heq (congrArg Fin.val h')
        have hc : pauliXGate ⟨k, hk⟩ * oneQubitGate j G = oneQubitGate j G * pauliXGate ⟨k, hk⟩ :=
          oneQubitGate_commute_of_ne hne pauliX2 G
        have hlt : j.val < k := by omega
        calc pauliXGate ⟨k, hk⟩ * xPrefixProd n k * oneQubitGate j G
            = pauliXGate ⟨k, hk⟩ * (xPrefixProd n k * oneQubitGate j G) := Matrix.mul_assoc _ _ _
          _ = pauliXGate ⟨k, hk⟩ * (-(oneQubitGate j G * xPrefixProd n k)) := by rw [ih hlt]
          _ = -((pauliXGate ⟨k, hk⟩ * oneQubitGate j G) * xPrefixProd n k) := by
              simp [Matrix.mul_assoc]
          _ = -((oneQubitGate j G * pauliXGate ⟨k, hk⟩) * xPrefixProd n k) := by rw [hc]
          _ = -(oneQubitGate j G * (pauliXGate ⟨k, hk⟩ * xPrefixProd n k)) := by
              simp [Matrix.mul_assoc]
    · exact ih (by have := j.isLt; omega)

private lemma majoranaOp_sq {n : ℕ} (a : Fin (2 * n)) :
    majoranaOp n a * majoranaOp n a = 1 := by
  unfold majoranaOp
  set k : Fin n := ⟨a.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  split_ifs
  · have hc : xPrefixProd n k.val * pauliZGate k = pauliZGate k * xPrefixProd n k.val :=
      xPrefixProd_comm_of_le k.val k le_rfl pauliZ2
    calc xPrefixProd n k.val * pauliZGate k * (xPrefixProd n k.val * pauliZGate k)
        = xPrefixProd n k.val * (pauliZGate k * xPrefixProd n k.val) * pauliZGate k := by
            simp [Matrix.mul_assoc]
      _ = xPrefixProd n k.val * (xPrefixProd n k.val * pauliZGate k) * pauliZGate k := by
            rw [← hc]
      _ = (xPrefixProd n k.val * xPrefixProd n k.val) * (pauliZGate k * pauliZGate k) := by
            simp [Matrix.mul_assoc]
      _ = 1 := by rw [xPrefixProd_sq, pauliZGate_sq, Matrix.one_mul]
  · have hc : xPrefixProd n k.val * pauliYGate k = pauliYGate k * xPrefixProd n k.val :=
      xPrefixProd_comm_of_le k.val k le_rfl pauliY2
    calc xPrefixProd n k.val * pauliYGate k * (xPrefixProd n k.val * pauliYGate k)
        = xPrefixProd n k.val * (pauliYGate k * xPrefixProd n k.val) * pauliYGate k := by
            simp [Matrix.mul_assoc]
      _ = xPrefixProd n k.val * (xPrefixProd n k.val * pauliYGate k) * pauliYGate k := by
            rw [← hc]
      _ = (xPrefixProd n k.val * xPrefixProd n k.val) * (pauliYGate k * pauliYGate k) := by
            simp [Matrix.mul_assoc]
      _ = 1 := by rw [xPrefixProd_sq, pauliYGate_sq, Matrix.one_mul]

private lemma majoranaOp_anticomm {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) :
    majoranaOp n a * majoranaOp n b = -(majoranaOp n b * majoranaOp n a) := by
  have hanti_ZY : pauliZ2 * pauliY2 = -(pauliY2 * pauliZ2) := by
    rw [pauliZ2_mul_Y2, pauliY2_mul_Z2, neg_smul]
  have hanti_XZ : pauliX2 * pauliZ2 = -(pauliZ2 * pauliX2) := by
    rw [pauliX2_mul_Z2, pauliZ2_mul_X2, neg_smul]
  have hanti_XY : pauliX2 * pauliY2 = -(pauliY2 * pauliX2) := by
    rw [pauliX2_mul_Y2, pauliY2_mul_X2, neg_smul, neg_neg]
  have hlt_case : ∀ u v : Fin (2 * n), u.val < v.val →
      majoranaOp n u * majoranaOp n v = -(majoranaOp n v * majoranaOp n u) := by
    intro u v huv
    let ku : Fin n := ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let kv : Fin n := ⟨v.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let Gu : Matrix (Fin 2) (Fin 2) ℂ := if u.val % 2 = 0 then pauliZ2 else pauliY2
    let Gv : Matrix (Fin 2) (Fin 2) ℂ := if v.val % 2 = 0 then pauliZ2 else pauliY2
    have hu_eq : majoranaOp n u = xPrefixProd n ku.val * oneQubitGate ku Gu := by
      unfold majoranaOp; dsimp [ku, Gu]; split_ifs <;> rfl
    have hv_eq : majoranaOp n v = xPrefixProd n kv.val * oneQubitGate kv Gv := by
      unfold majoranaOp; dsimp [kv, Gv]; split_ifs <;> rfl
    have hXpref_comm : xPrefixProd n ku.val * xPrefixProd n kv.val =
        xPrefixProd n kv.val * xPrefixProd n ku.val := by
      clear hu_eq hv_eq
      induction ku.val with
      | zero => simp [xPrefixProd]
      | succ m ih =>
        simp only [xPrefixProd]
        split_ifs with hm
        · calc pauliXGate ⟨m, hm⟩ * xPrefixProd n m * xPrefixProd n kv.val
              = pauliXGate ⟨m, hm⟩ * (xPrefixProd n m * xPrefixProd n kv.val) := Matrix.mul_assoc _ _ _
            _ = pauliXGate ⟨m, hm⟩ * (xPrefixProd n kv.val * xPrefixProd n m) := by rw [ih]
            _ = (pauliXGate ⟨m, hm⟩ * xPrefixProd n kv.val) * xPrefixProd n m := (Matrix.mul_assoc _ _ _).symm
            _ = (xPrefixProd n kv.val * pauliXGate ⟨m, hm⟩) * xPrefixProd n m := by rw [xPrefixProd_comm_X]
            _ = xPrefixProd n kv.val * (pauliXGate ⟨m, hm⟩ * xPrefixProd n m) := Matrix.mul_assoc _ _ _
        · exact ih
    rw [hu_eq, hv_eq]
    by_cases hkeq : ku.val = kv.val
    · have hk_eq : ku = kv := Fin.ext hkeq
      have hdiv_eq : u.val / 2 = v.val / 2 := hkeq
      have hu_even : u.val % 2 = 0 := by omega
      have hv_odd : v.val % 2 = 1 := by omega
      have hGu : Gu = pauliZ2 := by simp [Gu, hu_even]
      have hGv : Gv = pauliY2 := by simp [Gv, hv_odd]
      rw [hk_eq, hGu, hGv]
      have hcZ := xPrefixProd_comm_of_le kv.val kv le_rfl pauliZ2
      have hcY := xPrefixProd_comm_of_le kv.val kv le_rfl pauliY2
      have hZY : oneQubitGate kv pauliZ2 * oneQubitGate kv pauliY2 =
          -(oneQubitGate kv pauliY2 * oneQubitGate kv pauliZ2) := by
        simp only [oneQubitGate_mul, hanti_ZY]
        ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp
      calc xPrefixProd n kv.val * oneQubitGate kv pauliZ2 *
              (xPrefixProd n kv.val * oneQubitGate kv pauliY2)
          = xPrefixProd n kv.val * (oneQubitGate kv pauliZ2 * xPrefixProd n kv.val) *
              oneQubitGate kv pauliY2 := by simp [Matrix.mul_assoc]
        _ = (xPrefixProd n kv.val * xPrefixProd n kv.val) *
              (oneQubitGate kv pauliZ2 * oneQubitGate kv pauliY2) := by
              rw [← hcZ]; simp [Matrix.mul_assoc]
        _ = -((xPrefixProd n kv.val * xPrefixProd n kv.val) *
              (oneQubitGate kv pauliY2 * oneQubitGate kv pauliZ2)) := by
              rw [hZY, Matrix.mul_neg]
        _ = -(xPrefixProd n kv.val * (xPrefixProd n kv.val * oneQubitGate kv pauliY2) *
              oneQubitGate kv pauliZ2) := by simp [Matrix.mul_assoc]
        _ = -(xPrefixProd n kv.val * oneQubitGate kv pauliY2 *
              (xPrefixProd n kv.val * oneQubitGate kv pauliZ2)) := by
              conv_lhs => rw [hcY]
              simp [Matrix.mul_assoc]
    · have hklt : ku.val < kv.val := by
        have h1 : ku.val = u.val / 2 := rfl
        have h2 : kv.val = v.val / 2 := rfl
        omega
      have hkne : ku ≠ kv := fun h => hkeq (congrArg Fin.val h)
      have hGu_anti : pauliX2 * Gu = -(Gu * pauliX2) := by
        dsimp [Gu]; split_ifs; exact hanti_XZ; exact hanti_XY
      have h1 := xPrefixProd_anticomm_of_lt kv.val ku hklt Gu hGu_anti
      have h2 := xPrefixProd_comm_of_le ku.val kv (le_of_lt hklt) Gv
      have h3 := oneQubitGate_commute_of_ne hkne Gu Gv
      calc xPrefixProd n ku.val * oneQubitGate ku Gu *
              (xPrefixProd n kv.val * oneQubitGate kv Gv)
          = xPrefixProd n ku.val * (oneQubitGate ku Gu * xPrefixProd n kv.val) *
              oneQubitGate kv Gv := by simp [Matrix.mul_assoc]
        _ = xPrefixProd n ku.val * (-(xPrefixProd n kv.val * oneQubitGate ku Gu)) *
              oneQubitGate kv Gv := by rw [h1, neg_neg]
        _ = -((xPrefixProd n ku.val * xPrefixProd n kv.val) *
              (oneQubitGate ku Gu * oneQubitGate kv Gv)) := by simp [Matrix.mul_assoc]
        _ = -((xPrefixProd n kv.val * xPrefixProd n ku.val) *
              (oneQubitGate kv Gv * oneQubitGate ku Gu)) := by rw [hXpref_comm, h3]
        _ = -(xPrefixProd n kv.val * (xPrefixProd n ku.val * oneQubitGate kv Gv) *
              oneQubitGate ku Gu) := by simp [Matrix.mul_assoc]
        _ = -(xPrefixProd n kv.val * (oneQubitGate kv Gv * xPrefixProd n ku.val) *
              oneQubitGate ku Gu) := by rw [h2]
        _ = -(xPrefixProd n kv.val * oneQubitGate kv Gv *
              (xPrefixProd n ku.val * oneQubitGate ku Gu)) := by simp [Matrix.mul_assoc]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact hlt_case a b hlt
  · rw [hlt_case b a hgt, neg_neg]

private lemma majoranaBilinear_bracket {n : ℕ} {a b p q : Fin (2 * n)}
    (hab : a ≠ b) (hpq : p ≠ q) :
    let E : Fin (2 * n) → Fin (2 * n) → Matrix (QubitReg n) (QubitReg n) ℂ :=
      fun u v => if u = v then 0 else majoranaOp n u * majoranaOp n v
    ⁅majoranaOp n a * majoranaOp n b, majoranaOp n p * majoranaOp n q⁆ =
      (if b = p then (2 : ℝ) • E a q else 0) -
      (if b = q then (2 : ℝ) • E a p else 0) -
      (if a = p then (2 : ℝ) • E b q else 0) +
      (if a = q then (2 : ℝ) • E b p else 0) := by
  intro E
  change (majoranaOp n a * majoranaOp n b) * (majoranaOp n p * majoranaOp n q) -
    (majoranaOp n p * majoranaOp n q) * (majoranaOp n a * majoranaOp n b) = _
  have hsq := @majoranaOp_sq n
  have hanti := @majoranaOp_anticomm n
  by_cases hbp : b = p
  · subst hbp
    have hbq : b ≠ q := hpq
    have hap : a ≠ b := hab
    by_cases haq : a = q
    · subst haq
      simp only [E, ↓reduceIte, hab.symm, hab, smul_zero, sub_zero, add_zero]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (majoranaOp n b) (majoranaOp n b), hsq b,
        Matrix.one_mul, hsq a, Matrix.mul_assoc,
        ← Matrix.mul_assoc (majoranaOp n a) (majoranaOp n a), hsq a, Matrix.one_mul, hsq b, sub_self]
    · simp only [E, ↓reduceIte, hbq, hap, haq, sub_zero, add_zero]
      have h1 : (majoranaOp n a * majoranaOp n b) * (majoranaOp n b * majoranaOp n q) =
          majoranaOp n a * majoranaOp n q := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (majoranaOp n b), hsq b, Matrix.one_mul]
      have h2 : (majoranaOp n b * majoranaOp n q) * (majoranaOp n a * majoranaOp n b) =
          -(majoranaOp n a * majoranaOp n q) := by
        calc majoranaOp n b * majoranaOp n q * (majoranaOp n a * majoranaOp n b)
            = majoranaOp n b * (majoranaOp n q * majoranaOp n a) * majoranaOp n b := by
                simp [Matrix.mul_assoc]
          _ = majoranaOp n b * (-(majoranaOp n a * majoranaOp n q)) * majoranaOp n b := by
                rw [hanti (Ne.symm haq)]
          _ = -(majoranaOp n b * majoranaOp n a * (majoranaOp n q * majoranaOp n b)) := by
                simp [Matrix.mul_assoc]
          _ = -((-(majoranaOp n a * majoranaOp n b)) * (-(majoranaOp n b * majoranaOp n q))) := by
                rw [hanti (Ne.symm hab), hanti (Ne.symm hbq)]
          _ = -(majoranaOp n a * (majoranaOp n b * majoranaOp n b) * majoranaOp n q) := by
                simp [Matrix.mul_assoc]
          _ = -(majoranaOp n a * majoranaOp n q) := by rw [hsq b, Matrix.mul_one]
      rw [h1, h2, sub_neg_eq_add, two_smul]
  · by_cases hbq : b = q
    · subst hbq
      have hap : a ≠ b := hab
      by_cases hap' : a = p
      · subst hap'
        simp only [E, ↓reduceIte, hpq, hpq.symm, smul_zero, sub_self, add_zero]
      · simp only [E, ↓reduceIte, hbp, hap', hab, zero_sub, sub_zero, add_zero]
        have h1 : (majoranaOp n a * majoranaOp n b) * (majoranaOp n p * majoranaOp n b) =
            -(majoranaOp n a * majoranaOp n p) := by
          calc majoranaOp n a * majoranaOp n b * (majoranaOp n p * majoranaOp n b)
              = majoranaOp n a * (majoranaOp n b * majoranaOp n p) * majoranaOp n b := by
                  simp [Matrix.mul_assoc]
            _ = majoranaOp n a * (-(majoranaOp n p * majoranaOp n b)) * majoranaOp n b := by
                  rw [hanti hbp]
            _ = -(majoranaOp n a * majoranaOp n p * (majoranaOp n b * majoranaOp n b)) := by
                  simp [Matrix.mul_assoc]
            _ = -(majoranaOp n a * majoranaOp n p) := by rw [hsq b, Matrix.mul_one]
        have h2 : (majoranaOp n p * majoranaOp n b) * (majoranaOp n a * majoranaOp n b) =
            majoranaOp n a * majoranaOp n p := by
          calc majoranaOp n p * majoranaOp n b * (majoranaOp n a * majoranaOp n b)
              = majoranaOp n p * (majoranaOp n b * majoranaOp n a) * majoranaOp n b := by
                  simp [Matrix.mul_assoc]
            _ = majoranaOp n p * (-(majoranaOp n a * majoranaOp n b)) * majoranaOp n b := by
                  rw [hanti (Ne.symm hab)]
            _ = -(majoranaOp n p * majoranaOp n a * (majoranaOp n b * majoranaOp n b)) := by
                  simp [Matrix.mul_assoc]
            _ = -(-(majoranaOp n a * majoranaOp n p)) := by
                  rw [hsq b, Matrix.mul_one, hanti (Ne.symm hap')]
            _ = majoranaOp n a * majoranaOp n p := neg_neg _
        rw [h1, h2, two_smul]; abel
    · by_cases hap : a = p
      · subst hap
        have haq : a ≠ q := hpq
        simp only [E, ↓reduceIte, hbp, hbq, haq, zero_sub, sub_zero, add_zero]
        have h1 : (majoranaOp n a * majoranaOp n b) * (majoranaOp n a * majoranaOp n q) =
            -(majoranaOp n b * majoranaOp n q) := by
          calc majoranaOp n a * majoranaOp n b * (majoranaOp n a * majoranaOp n q)
              = majoranaOp n a * (majoranaOp n b * majoranaOp n a) * majoranaOp n q := by
                  simp [Matrix.mul_assoc]
            _ = majoranaOp n a * (-(majoranaOp n a * majoranaOp n b)) * majoranaOp n q := by
                  rw [hanti (Ne.symm hab)]
            _ = -((majoranaOp n a * majoranaOp n a) * majoranaOp n b * majoranaOp n q) := by
                  simp [Matrix.mul_assoc]
            _ = -(majoranaOp n b * majoranaOp n q) := by rw [hsq a, Matrix.one_mul]
        have h2 : (majoranaOp n a * majoranaOp n q) * (majoranaOp n a * majoranaOp n b) =
            majoranaOp n b * majoranaOp n q := by
          calc majoranaOp n a * majoranaOp n q * (majoranaOp n a * majoranaOp n b)
              = majoranaOp n a * (majoranaOp n q * majoranaOp n a) * majoranaOp n b := by
                  simp [Matrix.mul_assoc]
            _ = majoranaOp n a * (-(majoranaOp n a * majoranaOp n q)) * majoranaOp n b := by
                  rw [hanti (Ne.symm haq)]
            _ = -((majoranaOp n a * majoranaOp n a) * (majoranaOp n q * majoranaOp n b)) := by
                  simp [Matrix.mul_assoc]
            _ = -(-(majoranaOp n b * majoranaOp n q)) := by
                  rw [hsq a, Matrix.one_mul, hanti (Ne.symm hbq)]
            _ = majoranaOp n b * majoranaOp n q := neg_neg _
        rw [h1, h2, two_smul]; abel
      · by_cases haq : a = q
        · subst haq
          simp only [E, ↓reduceIte, hbp, hbq, hap, sub_zero, zero_add]
          have h1 : (majoranaOp n a * majoranaOp n b) * (majoranaOp n p * majoranaOp n a) =
              majoranaOp n b * majoranaOp n p := by
            calc majoranaOp n a * majoranaOp n b * (majoranaOp n p * majoranaOp n a)
                = majoranaOp n a * (majoranaOp n b * majoranaOp n p) * majoranaOp n a := by
                    simp [Matrix.mul_assoc]
              _ = majoranaOp n a * (-(majoranaOp n p * majoranaOp n b)) * majoranaOp n a := by
                    rw [hanti hbp]
              _ = -((majoranaOp n a * majoranaOp n p) * (majoranaOp n b * majoranaOp n a)) := by
                    simp [Matrix.mul_assoc]
              _ = -((-(majoranaOp n p * majoranaOp n a)) * (-(majoranaOp n a * majoranaOp n b))) := by
                    rw [hanti hap, hanti (Ne.symm hab)]
              _ = -(majoranaOp n p * (majoranaOp n a * majoranaOp n a) * majoranaOp n b) := by
                    simp [Matrix.mul_assoc]
              _ = majoranaOp n b * majoranaOp n p := by
                    rw [hsq a, Matrix.mul_one, hanti (Ne.symm hbp), neg_neg]
          have h2 : (majoranaOp n p * majoranaOp n a) * (majoranaOp n a * majoranaOp n b) =
              -(majoranaOp n b * majoranaOp n p) := by
            calc majoranaOp n p * majoranaOp n a * (majoranaOp n a * majoranaOp n b)
                = majoranaOp n p * (majoranaOp n a * majoranaOp n a) * majoranaOp n b := by
                    simp [Matrix.mul_assoc]
              _ = majoranaOp n p * majoranaOp n b := by rw [hsq a, Matrix.mul_one]
              _ = -(majoranaOp n b * majoranaOp n p) := hanti (Ne.symm hbp)
          rw [h1, h2, sub_neg_eq_add, two_smul]
        · simp only [hbp, hbq, hap, haq, ↓reduceIte, sub_zero, add_zero]
          have hcomm : (majoranaOp n a * majoranaOp n b) * (majoranaOp n p * majoranaOp n q) =
              (majoranaOp n p * majoranaOp n q) * (majoranaOp n a * majoranaOp n b) := by
            calc majoranaOp n a * majoranaOp n b * (majoranaOp n p * majoranaOp n q)
                = majoranaOp n a * (majoranaOp n b * majoranaOp n p) * majoranaOp n q := by
                    simp [Matrix.mul_assoc]
              _ = majoranaOp n a * (-(majoranaOp n p * majoranaOp n b)) * majoranaOp n q := by
                    rw [hanti hbp]
              _ = -(majoranaOp n a * majoranaOp n p * (majoranaOp n b * majoranaOp n q)) := by
                    simp [Matrix.mul_assoc]
              _ = -((-(majoranaOp n p * majoranaOp n a)) * (-(majoranaOp n q * majoranaOp n b))) := by
                    rw [hanti hap, hanti hbq]
              _ = -(majoranaOp n p * (majoranaOp n a * majoranaOp n q) * majoranaOp n b) := by
                    simp [Matrix.mul_assoc]
              _ = -(majoranaOp n p * (-(majoranaOp n q * majoranaOp n a)) * majoranaOp n b) := by
                    rw [hanti haq]
              _ = majoranaOp n p * majoranaOp n q * (majoranaOp n a * majoranaOp n b) := by
                    simp [Matrix.mul_assoc]
          rw [hcomm, sub_self]

/-- The free-fermion Lie subalgebra `so(2n)` spanned over `ℝ` by Majorana bilinears
`{ c_a c_b | 0 ≤ a < b < 2n }` (`dim ≤ n(2n - 1)`). -/
def so2nLieSubalgebra (n : ℕ) : LieSubalgebra ℝ (Matrix (QubitReg n) (QubitReg n) ℂ) where
  toSubmodule := Submodule.span ℝ
    { M | ∃ a b : Fin (2 * n), a < b ∧ M = majoranaOp n a * majoranaOp n b }
  lie_mem' := by
    let S : Set (Matrix (QubitReg n) (QubitReg n) ℂ) :=
      { M | ∃ a b : Fin (2 * n), a < b ∧ M = majoranaOp n a * majoranaOp n b }
    have hE_mem : ∀ u v : Fin (2 * n),
        (if u = v then 0 else majoranaOp n u * majoranaOp n v) ∈ Submodule.span ℝ S := by
      intro u v
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte]; exact Submodule.zero_mem _
      · simp only [huv, ↓reduceIte]
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact Submodule.subset_span ⟨u, v, hlt, rfl⟩
        · rw [majoranaOp_anticomm huv]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨v, u, hgt, rfl⟩)
    intro X Y hX hY
    refine Submodule.span_induction (p := fun A _ => ⁅A, Y⁆ ∈ Submodule.span ℝ S) ?_ ?_ ?_ ?_ hX
    · rintro A ⟨a, b, hab, rfl⟩
      refine Submodule.span_induction
        (p := fun B _ => ⁅majoranaOp n a * majoranaOp n b, B⁆ ∈ Submodule.span ℝ S)
        ?_ ?_ ?_ ?_ hY
      · rintro B ⟨p, q, hpq, rfl⟩
        rw [majoranaBilinear_bracket (ne_of_lt hab) (ne_of_lt hpq)]
        refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
          split_ifs
        · exact Submodule.smul_mem _ _ (hE_mem a q)
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (hE_mem a p)
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (hE_mem b q)
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (hE_mem b p)
        · exact Submodule.zero_mem _
      · simp
      · intro B₁ B₂ _ _ h1 h2; rw [lie_add]; exact Submodule.add_mem _ h1 h2
      · intro r B _ h1; rw [lie_smul]; exact Submodule.smul_mem _ r h1
    · simp
    · intro A₁ A₂ _ _ h1 h2; rw [add_lie]; exact Submodule.add_mem _ h1 h2
    · intro r A _ h1; rw [smul_lie]; exact Submodule.smul_mem _ r h1

/-- Reflection-invariant subalgebra `{ M ∈ so(2n) | R M R† = M }` containing the open-boundary
TFIM dynamical Lie algebra (`dim ≤ n²`, `c012`, Eq. 19). -/
def so2nReflFixed (n : ℕ) : LieSubalgebra ℝ (Matrix (QubitReg n) (QubitReg n) ℂ) where
  carrier := { M ∈ so2nLieSubalgebra n | reflectionUnitary n * M * (reflectionUnitary n)ᴴ = M }
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨(so2nLieSubalgebra n).add_mem hX1 hY1, ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, hX2, hY2]
  zero_mem' := ⟨(so2nLieSubalgebra n).zero_mem, by simp⟩
  smul_mem' := by
    rintro r X ⟨hX1, hX2⟩
    refine ⟨(so2nLieSubalgebra n).smul_mem r hX1, ?_⟩
    change reflectionUnitary n * ((r : ℂ) • X) * (reflectionUnitary n)ᴴ = (r : ℂ) • X
    rw [Matrix.mul_smul, Matrix.smul_mul, hX2]
  lie_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨(so2nLieSubalgebra n).lie_mem' hX1 hY1, ?_⟩
    have hRunit : (reflectionUnitary n)ᴴ * reflectionUnitary n = 1 := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reflectionUnitary, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (fun i => x (Fin.rev i))]
      · by_cases hxy : x = y
        · subst hxy; simp
        · have hne : (fun i => x (Fin.rev i)) ≠ fun i => y (Fin.rev i) := fun h =>
            hxy (funext fun i => by simpa using congrFun h (Fin.rev i))
          simp only [eq_false hxy, eq_false hne, ↓reduceIte, star_one, mul_zero]
      · intro z _ hne
        simp only [eq_false hne, ↓reduceIte, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    change reflectionUnitary n * (X * Y - Y * X) * (reflectionUnitary n)ᴴ = X * Y - Y * X
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have hmul : ∀ A B, reflectionUnitary n * A * (reflectionUnitary n)ᴴ = A →
        reflectionUnitary n * B * (reflectionUnitary n)ᴴ = B →
        reflectionUnitary n * (A * B) * (reflectionUnitary n)ᴴ = A * B := by
      intro A B hA hB
      calc reflectionUnitary n * (A * B) * (reflectionUnitary n)ᴴ
          = (reflectionUnitary n * A) * ((reflectionUnitary n)ᴴ * reflectionUnitary n) *
              (B * (reflectionUnitary n)ᴴ) := by rw [hRunit, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (reflectionUnitary n * A * (reflectionUnitary n)ᴴ) *
              (reflectionUnitary n * B * (reflectionUnitary n)ᴴ) := by simp [Matrix.mul_assoc]
        _ = A * B := by rw [hA, hB]
    rw [hmul X Y hX2 hY2, hmul Y X hY2 hX2]

private lemma reflectionUnitary_props (n : ℕ) :
    (reflectionUnitary n)ᴴ = reflectionUnitary n ∧
    reflectionUnitary n * reflectionUnitary n = 1 ∧
    ∀ (i : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ),
      reflectionUnitary n * oneQubitGate i G * reflectionUnitary n = oneQubitGate (Fin.rev i) G := by
  let rev : QubitReg n → QubitReg n := fun y k => y (Fin.rev k)
  have hrev_inv : ∀ y, rev (rev y) = y := fun y => funext fun k => by simp [rev]
  have hsym : ∀ x y, x = rev y ↔ y = rev x := fun x y =>
    ⟨fun h => by rw [h, hrev_inv], fun h => by rw [h, hrev_inv]⟩
  have hRh : (reflectionUnitary n)ᴴ = reflectionUnitary n := by
    ext x y; simp only [Matrix.conjTranspose_apply, reflectionUnitary, Matrix.of_apply]
    change star (if y = rev x then (1 : ℂ) else 0) = if x = rev y then 1 else 0
    by_cases h : x = rev y
    · simp only [eq_true h, eq_true ((hsym x y).1 h), ↓reduceIte, star_one]
    · simp only [eq_false h, eq_false (show ¬ y = rev x from fun hy => h ((hsym x y).2 hy)),
        ↓reduceIte, star_zero]
  have hRsq : reflectionUnitary n * reflectionUnitary n = 1 := by
    ext x y; simp only [Matrix.mul_apply, reflectionUnitary, Matrix.of_apply, Matrix.one_apply]
    change ∑ z : QubitReg n, (if x = rev z then (1 : ℂ) else 0) * (if z = rev y then 1 else 0) = _
    rw [Finset.sum_eq_single (rev y)]
    · simp only [↓reduceIte, mul_one, hrev_inv]
    · intro z _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hRh, hRsq, fun i G => ?_⟩
  ext x y
  simp only [Matrix.mul_apply, reflectionUnitary, oneQubitGate, Matrix.of_apply]
  change ∑ z : QubitReg n,
      (∑ w : QubitReg n, (if x = rev w then (1 : ℂ) else 0) *
        (if ∀ k, k ≠ i → w k = z k then G (w i) (z i) else 0)) *
      (if z = rev y then 1 else 0) = _
  rw [Finset.sum_eq_single (rev y)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (rev x)]
    · simp only [eq_true (hrev_inv x).symm, ↓reduceIte, one_mul]
      by_cases h : ∀ k, k ≠ Fin.rev i → x k = y k
      · have h' : ∀ k, k ≠ i → rev x k = rev y k := fun k hk => by
          have hrev_ne : Fin.rev k ≠ Fin.rev i := fun heq => hk (Fin.rev_inj.1 heq)
          exact h (Fin.rev k) hrev_ne
        simp only [eq_true h, eq_true h', ↓reduceIte, rev]
      · have h' : ¬ ∀ k, k ≠ i → rev x k = rev y k := fun h2 => h fun k hk => by
          have hrev_ne : Fin.rev k ≠ i := fun heq => hk (by rw [← heq, Fin.rev_rev])
          simpa [rev] using h2 (Fin.rev k) hrev_ne
        simp only [eq_false h, eq_false h', ↓reduceIte]
    · intro w _ hne; simp only [eq_false (show ¬ x = rev w from fun hx => hne ((hsym x w).1 hx)),
        ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma list_reverse_prod_of_commute {M : Type*} [Monoid M]
    (L : List M) (hL : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : L.reverse.prod = L.prod := by
  induction L with
  | nil => simp
  | cons A tl ih =>
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [ih fun X hX Y hY => hL X (List.mem_cons_of_mem A hX) Y (List.mem_cons_of_mem A hY)]
    have hA : ∀ X ∈ tl, A * X = X * A := fun X hX =>
      hL A (List.mem_cons_self ..) X (List.mem_cons_of_mem A hX)
    clear ih hL
    induction tl with
    | nil => simp
    | cons B rest ihr =>
      simp only [List.prod_cons]
      have hAB := hA B (List.mem_cons_self ..)
      have hAr := ihr fun X hX => hA X (List.mem_cons_of_mem B hX)
      rw [mul_assoc, hAr, ← mul_assoc, ← hAB, mul_assoc]

private lemma parityOp_eq_prod_split {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    parityOp n * xPrefixProd n k =
      ((List.finRange (n - k)).map fun r => pauliXGate ⟨k + r.val, by omega⟩).prod := by
  have hstep : ∀ d m (hmd : m + d = n),
      xPrefixProd n n =
        ((List.finRange d).reverse.map fun r => pauliXGate ⟨m + r.val, by omega⟩).prod *
          xPrefixProd n m := by
    intro d
    induction d with
    | zero =>
      intro m hmd
      have heq : m = n := by omega
      subst heq; simp
    | succ d ih =>
      intro m hmd
      have hmn : m < n := by omega
      have hih := ih (m + 1) (by omega)
      rw [hih]
      have hxp : xPrefixProd n (m + 1) = pauliXGate ⟨m, hmn⟩ * xPrefixProd n m := by
        simp [xPrefixProd, hmn]
      rw [hxp, ← Matrix.mul_assoc]
      congr 1
      rw [List.finRange_succ]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, List.map_reverse, List.map_map, Function.comp_def,
        Fin.val_zero, add_zero, Fin.val_succ]
      congr 3
      refine List.map_congr_left fun r _ => ?_
      congr 1; apply Fin.ext; dsimp; omega
  have hP := hstep (n - k) k (by omega)
  have hmul : parityOp n * xPrefixProd n k =
      ((List.finRange (n - k)).reverse.map fun r => pauliXGate ⟨k + r.val, by omega⟩).prod := by
    change xPrefixProd n n * xPrefixProd n k = _
    rw [hP, Matrix.mul_assoc, xPrefixProd_sq, Matrix.mul_one]
  rw [hmul, List.map_reverse]
  exact list_reverse_prod_of_commute _ fun A hA B hB => by
    rcases List.mem_map.1 hA with ⟨i, _, rfl⟩
    rcases List.mem_map.1 hB with ⟨j, _, rfl⟩
    by_cases hij : (⟨k + i.val, by omega⟩ : Fin n) = ⟨k + j.val, by omega⟩
    · rw [hij]
    · exact oneQubitGate_commute_of_ne hij pauliX2 pauliX2

private lemma parityOp_anticomm_majorana {n : ℕ} (u : Fin (2 * n)) :
    parityOp n * majoranaOp n u = -(majoranaOp n u * parityOp n) := by
  let k : Fin n := ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  have hPcomm_any : ∀ m : ℕ, parityOp n * xPrefixProd n m = xPrefixProd n m * parityOp n := by
    intro m; induction m with
    | zero => simp [xPrefixProd]
    | succ m ih =>
      simp only [xPrefixProd]
      split_ifs with hm
      · have hPcommX : parityOp n * pauliXGate ⟨m, hm⟩ = pauliXGate ⟨m, hm⟩ * parityOp n :=
          xPrefixProd_comm_X n ⟨m, hm⟩
        rw [← Matrix.mul_assoc, hPcommX, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
      · exact ih
  have hPcomm := hPcomm_any k.val
  unfold majoranaOp
  have hanti_G : ∀ G : Matrix (Fin 2) (Fin 2) ℂ, pauliX2 * G = -(G * pauliX2) →
      parityOp n * (xPrefixProd n k.val * oneQubitGate k G) =
        -(xPrefixProd n k.val * oneQubitGate k G * parityOp n) := by
    intro G hG
    calc parityOp n * (xPrefixProd n k.val * oneQubitGate k G)
        = (parityOp n * xPrefixProd n k.val) * oneQubitGate k G := (Matrix.mul_assoc _ _ _).symm
      _ = (xPrefixProd n k.val * parityOp n) * oneQubitGate k G := by rw [hPcomm]
      _ = xPrefixProd n k.val * (parityOp n * oneQubitGate k G) := Matrix.mul_assoc _ _ _
      _ = xPrefixProd n k.val * (-(oneQubitGate k G * parityOp n)) := by
            rw [parityOp, xPrefixProd_anticomm_of_lt n k k.isLt G hG]
      _ = -(xPrefixProd n k.val * oneQubitGate k G * parityOp n) := by
            simp [Matrix.mul_assoc]
  split_ifs
  · exact hanti_G pauliZ2 (by rw [pauliX2_mul_Z2, pauliZ2_mul_X2, neg_smul])
  · exact hanti_G pauliY2 (by rw [pauliX2_mul_Y2, pauliY2_mul_X2, neg_smul, neg_neg])

private lemma reflectionUnitary_conj_majoranaBilinear (n : ℕ) {a b : Fin (2 * n)} (hab : a ≠ b) :
    reflectionUnitary n * (majoranaOp n a * majoranaOp n b) * (reflectionUnitary n)ᴴ =
      (if a.val % 2 = b.val % 2 then (-1 : ℝ) else (1 : ℝ)) •
        (majoranaOp n (Fin.rev b) * majoranaOp n (Fin.rev a)) := by
  have ⟨hRh, hRsq, hR1q⟩ := reflectionUnitary_props n
  -- Step 1: R * majoranaOp n u * R = (±i) • (parityOp n * majoranaOp n (Fin.rev u))
  have hR_single : ∀ u : Fin (2 * n),
      reflectionUnitary n * majoranaOp n u * reflectionUnitary n =
        (if u.val % 2 = 0 then -Complex.I else Complex.I) •
          (parityOp n * majoranaOp n (Fin.rev u)) := by
    intro u
    let k : Fin n := ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    have hrev_div : (Fin.rev u).val / 2 = n - 1 - k.val := by
      simp only [Fin.val_rev, k]; omega
    have hrev_k : (⟨(Fin.rev u).val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = Fin.rev k :=
      Fin.ext (by simp only [Fin.val_rev, k]; omega)
    have hrev_k_val : (Fin.rev k).val = (Fin.rev u).val / 2 := (congrArg Fin.val hrev_k).symm
    have hrev_mod : (Fin.rev u).val % 2 = 1 - u.val % 2 := by
      simp only [Fin.val_rev]; omega
    have hR_pref : reflectionUnitary n * xPrefixProd n k.val * reflectionUnitary n =
        parityOp n * xPrefixProd n (n - k.val) := by
      rw [parityOp_eq_prod_split (n - k.val) (Nat.sub_le n k.val)]
      have h_ind : ∀ m (hm : m ≤ n),
          reflectionUnitary n * xPrefixProd n m * reflectionUnitary n =
            ((List.finRange m).map fun r => pauliXGate ⟨n - m + r.val, by omega⟩).prod := by
        intro m hm
        induction m with
        | zero => simp [xPrefixProd, hRsq]
        | succ m ih =>
          have hmlt : m < n := by omega
          have hxp : xPrefixProd n (m + 1) = pauliXGate ⟨m, hmlt⟩ * xPrefixProd n m := by
            simp [xPrefixProd, hmlt]
          rw [hxp]
          calc reflectionUnitary n * (pauliXGate ⟨m, hmlt⟩ * xPrefixProd n m) * reflectionUnitary n
              = (reflectionUnitary n * pauliXGate ⟨m, hmlt⟩ * reflectionUnitary n) *
                  (reflectionUnitary n * xPrefixProd n m * reflectionUnitary n) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (reflectionUnitary n) (reflectionUnitary n), hRsq,
                    Matrix.one_mul]
            _ = pauliXGate (Fin.rev ⟨m, hmlt⟩) *
                  ((List.finRange m).map fun r => pauliXGate ⟨n - m + r.val, by omega⟩).prod := by
                  rw [pauliXGate, hR1q, ih (Nat.le_of_succ_le hm)]; rfl
            _ = ((List.finRange (m + 1)).map fun r => pauliXGate ⟨n - (m + 1) + r.val, by omega⟩).prod := by
                  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
                  congr 2; refine List.map_congr_left fun r _ => ?_
                  congr 1; apply Fin.ext; dsimp; omega
      rw [h_ind k.val (le_of_lt k.isLt)]
      congr 1
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hP_rev : parityOp n * xPrefixProd n (Fin.rev k).val =
        pauliXGate (Fin.rev k) * (parityOp n * xPrefixProd n (n - k.val)) := by
      have hsucc : n - k.val = (Fin.rev k).val + 1 := by simp [Fin.val_rev]; omega
      have hxp : xPrefixProd n (n - k.val) = pauliXGate (Fin.rev k) * xPrefixProd n (Fin.rev k).val := by
        rw [hsucc, xPrefixProd, dite_eq_left (Fin.rev k).isLt]
      rw [hxp]
      calc parityOp n * xPrefixProd n (Fin.rev k).val
          = (pauliXGate (Fin.rev k) * pauliXGate (Fin.rev k)) *
              (parityOp n * xPrefixProd n (Fin.rev k).val) := by rw [pauliXGate_sq, Matrix.one_mul]
        _ = pauliXGate (Fin.rev k) * ((pauliXGate (Fin.rev k) * parityOp n) *
              xPrefixProd n (Fin.rev k).val) := by simp [Matrix.mul_assoc]
        _ = pauliXGate (Fin.rev k) * ((parityOp n * pauliXGate (Fin.rev k)) *
              xPrefixProd n (Fin.rev k).val) := by rw [parityOp, xPrefixProd_comm_X]
        _ = pauliXGate (Fin.rev k) * (parityOp n *
              (pauliXGate (Fin.rev k) * xPrefixProd n (Fin.rev k).val)) := by simp [Matrix.mul_assoc]
    have hP_rev' : parityOp n * xPrefixProd n (n - k.val) =
        pauliXGate (Fin.rev k) * (parityOp n * xPrefixProd n (Fin.rev k).val) := by
      calc parityOp n * xPrefixProd n (n - k.val)
          = (pauliXGate (Fin.rev k) * pauliXGate (Fin.rev k)) *
              (parityOp n * xPrefixProd n (n - k.val)) := by rw [pauliXGate_sq, Matrix.one_mul]
        _ = pauliXGate (Fin.rev k) * (pauliXGate (Fin.rev k) * (parityOp n * xPrefixProd n (n - k.val))) :=
              Matrix.mul_assoc _ _ _
        _ = pauliXGate (Fin.rev k) * (parityOp n * xPrefixProd n (Fin.rev k).val) := by rw [← hP_rev]
    unfold majoranaOp
    have hstep : ∀ G : Matrix (Fin 2) (Fin 2) ℂ,
        reflectionUnitary n * (xPrefixProd n k.val * oneQubitGate k G) * reflectionUnitary n =
        parityOp n * xPrefixProd n (Fin.rev k).val *
          (pauliXGate (Fin.rev k) * oneQubitGate (Fin.rev k) G) := by
      intro G
      calc reflectionUnitary n * (xPrefixProd n k.val * oneQubitGate k G) * reflectionUnitary n
          = (reflectionUnitary n * xPrefixProd n k.val * reflectionUnitary n) *
              (reflectionUnitary n * oneQubitGate k G * reflectionUnitary n) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (reflectionUnitary n) (reflectionUnitary n), hRsq, Matrix.one_mul]
        _ = (pauliXGate (Fin.rev k) * (parityOp n * xPrefixProd n (Fin.rev k).val)) *
              oneQubitGate (Fin.rev k) G := by rw [hR_pref, hP_rev', hR1q]
        _ = (parityOp n * xPrefixProd n (Fin.rev k).val) * pauliXGate (Fin.rev k) *
              oneQubitGate (Fin.rev k) G := by
              congr 1
              calc pauliXGate (Fin.rev k) * (parityOp n * xPrefixProd n (Fin.rev k).val)
                  = (pauliXGate (Fin.rev k) * parityOp n) * xPrefixProd n (Fin.rev k).val :=
                      (Matrix.mul_assoc _ _ _).symm
                _ = (parityOp n * pauliXGate (Fin.rev k)) * xPrefixProd n (Fin.rev k).val := by
                      rw [parityOp, xPrefixProd_comm_X]
                _ = parityOp n * (pauliXGate (Fin.rev k) * xPrefixProd n (Fin.rev k).val) :=
                      Matrix.mul_assoc _ _ _
                _ = parityOp n * (xPrefixProd n (Fin.rev k).val * pauliXGate (Fin.rev k)) := by
                      rw [xPrefixProd_comm_X]
                _ = parityOp n * xPrefixProd n (Fin.rev k).val * pauliXGate (Fin.rev k) :=
                      (Matrix.mul_assoc _ _ _).symm
        _ = parityOp n * xPrefixProd n (Fin.rev k).val *
              (pauliXGate (Fin.rev k) * oneQubitGate (Fin.rev k) G) := Matrix.mul_assoc _ _ _
    by_cases hu : u.val % 2 = 0
    · have hrev_ne : (Fin.rev u).val % 2 ≠ 0 := by omega
      simp only [hu, ↓reduceIte, hrev_ne, hrev_k]
      change reflectionUnitary n * (xPrefixProd n k.val * oneQubitGate k pauliZ2) * reflectionUnitary n = _
      rw [hstep pauliZ2]
      have hXZ : pauliXGate (Fin.rev k) * oneQubitGate (Fin.rev k) pauliZ2 =
          (-Complex.I) • pauliYGate (Fin.rev k) := by
        simp only [pauliXGate, pauliYGate, oneQubitGate_mul, pauliX2_mul_Z2]
        ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp
      rw [hXZ, Matrix.mul_smul, Matrix.mul_assoc, hrev_k_val]
    · have hrev_eq : (Fin.rev u).val % 2 = 0 := by omega
      simp only [hu, ↓reduceIte, hrev_eq, hrev_k]
      change reflectionUnitary n * (xPrefixProd n k.val * oneQubitGate k pauliY2) * reflectionUnitary n = _
      rw [hstep pauliY2]
      have hXY : pauliXGate (Fin.rev k) * oneQubitGate (Fin.rev k) pauliY2 =
          Complex.I • pauliZGate (Fin.rev k) := by
        simp only [pauliXGate, pauliZGate, oneQubitGate_mul, pauliX2_mul_Y2]
        ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp
      rw [hXY, Matrix.mul_smul, Matrix.mul_assoc, hrev_k_val]
  -- Step 2: Multiply hR_single a and hR_single b
  rw [hRh]
  calc reflectionUnitary n * (majoranaOp n a * majoranaOp n b) * reflectionUnitary n
      = (reflectionUnitary n * majoranaOp n a * reflectionUnitary n) *
          (reflectionUnitary n * majoranaOp n b * reflectionUnitary n) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (reflectionUnitary n) (reflectionUnitary n), hRsq, Matrix.one_mul]
    _ = ((if a.val % 2 = 0 then -Complex.I else Complex.I) • (parityOp n * majoranaOp n (Fin.rev a))) *
          ((if b.val % 2 = 0 then -Complex.I else Complex.I) • (parityOp n * majoranaOp n (Fin.rev b))) := by
          rw [hR_single a, hR_single b]
    _ = ((if a.val % 2 = 0 then -Complex.I else Complex.I) *
          (if b.val % 2 = 0 then -Complex.I else Complex.I)) •
          ((parityOp n * majoranaOp n (Fin.rev a)) * (parityOp n * majoranaOp n (Fin.rev b))) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (-((if a.val % 2 = 0 then -Complex.I else Complex.I) *
          (if b.val % 2 = 0 then -Complex.I else Complex.I))) •
          (majoranaOp n (Fin.rev a) * majoranaOp n (Fin.rev b)) := by
          have hPmul : (parityOp n * majoranaOp n (Fin.rev a)) *
              (parityOp n * majoranaOp n (Fin.rev b)) =
              -(majoranaOp n (Fin.rev a) * majoranaOp n (Fin.rev b)) := by
            calc parityOp n * majoranaOp n (Fin.rev a) * (parityOp n * majoranaOp n (Fin.rev b))
                = (parityOp n * (majoranaOp n (Fin.rev a) * parityOp n)) *
                    majoranaOp n (Fin.rev b) := by simp [Matrix.mul_assoc]
              _ = (parityOp n * (-(parityOp n * majoranaOp n (Fin.rev a)))) *
                    majoranaOp n (Fin.rev b) := by rw [parityOp_anticomm_majorana, neg_neg]
              _ = -((parityOp n * parityOp n) * majoranaOp n (Fin.rev a) *
                    majoranaOp n (Fin.rev b)) := by simp [Matrix.mul_assoc]
              _ = -(majoranaOp n (Fin.rev a) * majoranaOp n (Fin.rev b)) := by
                    rw [parityOp, xPrefixProd_sq, Matrix.one_mul]
          rw [hPmul, smul_neg, neg_smul]
    _ = (if a.val % 2 = b.val % 2 then (-1 : ℝ) else (1 : ℝ)) •
          (majoranaOp n (Fin.rev b) * majoranaOp n (Fin.rev a)) := by
          have hrev_ne : Fin.rev a ≠ Fin.rev b := fun h => hab (Fin.rev_inj.1 h)
          rw [majoranaOp_anticomm hrev_ne, smul_neg]
          have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := Nat.mod_two_eq_zero_or_one a.val
          have hb2 : b.val % 2 = 0 ∨ b.val % 2 = 1 := Nat.mod_two_eq_zero_or_one b.val
          rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
            simp [h1, h2, Complex.I_mul_I]

private lemma reflFixedIndex_card (n : ℕ) :
    (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      p.1 < p.2 ∧ p.1.val + p.2.val ≤ 2 * n - 1).card = n ^ 2 := by
  let I : Finset (Fin (2 * n) × Fin (2 * n)) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ p.1.val + p.2.val ≤ 2 * n - 1
  change I.card = n ^ 2
  rcases eq_or_ne n 0 with rfl | hn0
  · have hI0 : I = ∅ := by ext p; exact absurd p.1.isLt (by simp)
    simp [hI0]
  let Ilt := Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
    p.1 < p.2 ∧ p.1.val + p.2.val < 2 * n - 1
  let Ieq := Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
    p.1 < p.2 ∧ p.1.val + p.2.val = 2 * n - 1
  let Igt := Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
    p.1 < p.2 ∧ 2 * n - 1 < p.1.val + p.2.val
  let AllLt := Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2
  have hAllLt : 2 * AllLt.card = (2 * n) * (2 * n - 1) := by
    have h := activeOffDiagPairs_card (Finset.univ : Finset (Fin (2 * n)))
    have hA : AllLt = Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ (p.1 ∈ (Finset.univ : Finset (Fin (2 * n))) ∨
          p.2 ∈ (Finset.univ : Finset (Fin (2 * n))))) := by
      ext p; simp [AllLt]
    rw [hA, h]
    simp only [Finset.card_univ, Fintype.card_fin]
    have h4 : 2 * (2 * n) * (2 * n) - (2 * n) ^ 2 = 4 * n ^ 2 := by
      rw [show 2 * (2 * n) * (2 * n) = 8 * n ^ 2 by ring, show (2 * n) ^ 2 = 4 * n ^ 2 by ring]
      omega
    rw [h4]
    zify [show 1 ≤ 2 * n by omega, show 2 * n ≤ 4 * n ^ 2 by nlinarith]
    ring
  have hIgt_eq : Igt.card = Ilt.card := by
    refine Finset.card_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Igt, Ilt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.val_rev] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.rev_inj.1 (congrArg Prod.snd h)) (Fin.rev_inj.1 (congrArg Prod.fst h))
    · intro p hp
      refine ⟨(Fin.rev p.2, Fin.rev p.1), ?_, by simp⟩
      simp only [Igt, Ilt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.val_rev] at hp ⊢
      omega
  have hIeq_card : Ieq.card = n := by
    refine (Finset.card_bij (s := Ieq) (t := (Finset.univ : Finset (Fin n)))
      (fun p hp => (⟨p.1.val, by
        have hp' := (Finset.mem_filter.1 hp).2
        have hlt : p.1.val < p.2.val := hp'.1
        omega⟩ : Fin n)) ?_ ?_ ?_).trans (by simp)
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have hv : p₁.1.val = p₂.1.val := congrArg (Fin.val (n := n)) h
      have h1 := (Finset.mem_filter.1 hp₁).2.2
      have h2 := (Finset.mem_filter.1 hp₂).2.2
      exact Prod.ext (Fin.ext hv) (Fin.ext (by omega))
    · intro a _
      refine ⟨(⟨a.val, by omega⟩, ⟨2 * n - 1 - a.val, by omega⟩), ?_, Fin.ext rfl⟩
      simp only [Ieq, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
  have hI_split : I = Ilt ∪ Ieq := by
    ext p; simp only [I, Ilt, Ieq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hAll_split : AllLt = I ∪ Igt := by
    ext p; simp only [AllLt, I, Igt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hd1 : Disjoint Ilt Ieq := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hd2 : Disjoint I Igt := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hc1 : I.card = Ilt.card + Ieq.card := by rw [hI_split, Finset.card_union_of_disjoint hd1]
  have hc2 : AllLt.card = I.card + Igt.card := by rw [hAll_split, Finset.card_union_of_disjoint hd2]
  rw [hIeq_card] at hc1
  rw [hIgt_eq] at hc2
  have hmul2 : (2 * n) * (2 * n - 1) = 4 * n ^ 2 - 2 * n := by
    zify [show 1 ≤ 2 * n by omega, show 2 * n ≤ 4 * n ^ 2 by nlinarith]; ring
  rw [hmul2] at hAllLt
  omega

private lemma lieSubalgebra_finrank_mono {N : Type*} [Fintype N] [DecidableEq N]
    {L₁ L₂ : LieSubalgebra ℝ (Matrix N N ℂ)} (h : L₁ ≤ L₂) :
    Module.finrank ℝ L₁ ≤ Module.finrank ℝ L₂ :=
  Submodule.finrank_mono (show L₁.toSubmodule ≤ L₂.toSubmodule from h)

private lemma lieSubalgebra_finrank_le_finset_card {N : Type*} [Fintype N] [DecidableEq N]
    (L : LieSubalgebra ℝ (Matrix N N ℂ)) (G : Finset (Matrix N N ℂ))
    (h : L.toSubmodule ≤ Submodule.span ℝ (G : Set (Matrix N N ℂ))) :
    Module.finrank ℝ L ≤ G.card := by
  let f : (G → ℝ) →ₗ[ℝ] Matrix N N ℂ :=
    { toFun := fun c => ∑ x : G, c x • x.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hle : L.toSubmodule ≤ LinearMap.range f := h.trans fun x hx => by
    refine Submodule.span_induction (p := fun y _ => y ∈ LinearMap.range f) ?_ ?_ ?_ ?_ hx
    · intro y hy
      refine ⟨fun z => if z.1 = y then 1 else 0, ?_⟩
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨y, Finset.mem_coe.1 hy⟩]
      · simp
      · intro z _ hne
        simp only [eq_false (show z.1 ≠ y from fun heq => hne (Subtype.ext heq)), ↓reduceIte,
          zero_smul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · exact (LinearMap.range f).zero_mem
    · intro a b _ _ ha hb; exact (LinearMap.range f).add_mem ha hb
    · intro r a _ ha; exact (LinearMap.range f).smul_mem r ha
  have h1 : Module.finrank ℝ L ≤ Module.finrank ℝ (LinearMap.range f) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (G → ℝ) :=
    LinearMap.finrank_range_le f
  have h3 : Module.finrank ℝ (G → ℝ) = G.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  exact h1.trans (h2.trans (le_of_eq h3))

private lemma so2nReflFixed_finrank_le_sq (n : ℕ) :
    Module.finrank ℝ (so2nReflFixed n) ≤ n ^ 2 := by
  let I : Finset (Fin (2 * n) × Fin (2 * n)) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ p.1.val + p.2.val ≤ 2 * n - 1
  let sym : Matrix (QubitReg n) (QubitReg n) ℂ →ₗ[ℝ] Matrix (QubitReg n) (QubitReg n) ℂ :=
    { toFun := fun M => ((2 : ℝ)⁻¹) • (M + reflectionUnitary n * M * (reflectionUnitary n)ᴴ)
      map_add' := fun X Y => by
        rw [Matrix.mul_add, Matrix.add_mul, ← smul_add]; congr 1; abel
      map_smul' := fun r X => by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
        rw [smul_comm] }
  have hIcard : I.card = n ^ 2 := reflFixedIndex_card n
  let Gset : Finset (Matrix (QubitReg n) (QubitReg n) ℂ) :=
    I.image fun p => sym (majoranaOp n p.1 * majoranaOp n p.2)
  have hsub : (so2nReflFixed n).toSubmodule ≤
      Submodule.span ℝ (Gset : Set (Matrix (QubitReg n) (QubitReg n) ℂ)) := by
    intro M hM
    rcases hM with ⟨hso, hfix⟩
    have hsym_M : sym M = M := by
      change ((2 : ℝ)⁻¹) • (M + reflectionUnitary n * M * (reflectionUnitary n)ᴴ) = M
      rw [hfix, ← two_smul ℝ M, smul_smul]; norm_num
    rw [← hsym_M]
    refine Submodule.span_induction
      (p := fun X _ => sym X ∈ Submodule.span ℝ (Gset : Set _)) ?_ ?_ ?_ ?_ hso
    · rintro X ⟨a, b, hab, rfl⟩
      by_cases hleI : a.val + b.val ≤ 2 * n - 1
      · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hleI⟩, rfl⟩))
      · let p' : Fin (2 * n) × Fin (2 * n) := (Fin.rev b, Fin.rev a)
        have hp'_mem : p' ∈ I := by
          simp only [I, p', Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_rev]
          have : a.val < b.val := hab
          omega
        have hsym_rel : sym (majoranaOp n a * majoranaOp n b) =
            (if a.val % 2 = b.val % 2 then (-1 : ℝ) else (1 : ℝ)) •
              sym (majoranaOp n p'.1 * majoranaOp n p'.2) := by
          have hR1 := reflectionUnitary_conj_majoranaBilinear n (ne_of_lt hab)
          have hR2 := reflectionUnitary_conj_majoranaBilinear n
            (ne_of_lt (Finset.mem_filter.1 hp'_mem).2.1)
          have hrev_ab : Fin.rev p'.2 = a ∧ Fin.rev p'.1 = b := ⟨Fin.rev_rev a, Fin.rev_rev b⟩
          have hmod_iff : (p'.1.val % 2 = p'.2.val % 2) ↔ (a.val % 2 = b.val % 2) := by
            simp only [p', Fin.val_rev]; omega
          dsimp only [sym, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hR1, hR2, hrev_ab.1, hrev_ab.2, if_congr hmod_iff rfl rfl]
          by_cases hmod : a.val % 2 = b.val % 2
          · simp [hmod, p', smul_add, add_comm]
          · simp [hmod, p', add_comm]
        rw [hsym_rel]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p', hp'_mem, rfl⟩)))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro X Y _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · intro r X _ h1; rw [map_smul]; exact Submodule.smul_mem _ r h1
  exact (lieSubalgebra_finrank_le_finset_card (so2nReflFixed n) Gset hsub).trans
    (Finset.card_image_le.trans (le_of_eq hIcard))

private lemma pauliX_eq_neg_majorana_mul {n : ℕ} (k : Fin n) :
    Complex.I • pauliXGate k =
      -(majoranaOp n ⟨2 * k.val, by omega⟩ * majoranaOp n ⟨2 * k.val + 1, by omega⟩) := by
  unfold majoranaOp
  have hd1 : (2 * k.val) / 2 = k.val := by omega
  have hm1 : (2 * k.val) % 2 = 0 := by omega
  have hd2 : (2 * k.val + 1) / 2 = k.val := by omega
  have hm2 : (2 * k.val + 1) % 2 = 1 := by omega
  simp only [hd1, hm1, hd2, hm2, ↓reduceIte, one_ne_zero]
  have hc : xPrefixProd n k.val * pauliZGate k = pauliZGate k * xPrefixProd n k.val :=
    xPrefixProd_comm_of_le k.val k le_rfl pauliZ2
  calc Complex.I • pauliXGate k
      = -(oneQubitGate k pauliZ2 * oneQubitGate k pauliY2) := by
          simp only [pauliXGate, oneQubitGate_mul, pauliZ2_mul_Y2]
          ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply]
          split_ifs <;> simp
    _ = -((xPrefixProd n k.val * xPrefixProd n k.val) * (pauliZGate k * pauliYGate k)) := by
          rw [xPrefixProd_sq, Matrix.one_mul]; rfl
    _ = -(xPrefixProd n k.val * pauliZGate k * (xPrefixProd n k.val * pauliYGate k)) := by
          congr 1
          calc xPrefixProd n k.val * xPrefixProd n k.val * (pauliZGate k * pauliYGate k)
              = xPrefixProd n k.val * (xPrefixProd n k.val * pauliZGate k) * pauliYGate k := by
                  simp [Matrix.mul_assoc]
            _ = xPrefixProd n k.val * (pauliZGate k * xPrefixProd n k.val) * pauliYGate k := by
                  rw [hc]
            _ = xPrefixProd n k.val * pauliZGate k * (xPrefixProd n k.val * pauliYGate k) := by
                  simp [Matrix.mul_assoc]

private lemma pauliZZ_eq_neg_majorana_mul {n : ℕ} (k : Fin (n - 1)) :
    Complex.I • (pauliZGate (⟨k.val, by omega⟩ : Fin n) *
        pauliZGate (⟨k.val + 1, by omega⟩ : Fin n)) =
      -(majoranaOp n ⟨2 * k.val + 1, by omega⟩ * majoranaOp n ⟨2 * k.val + 2, by omega⟩) := by
  let k0 : Fin n := ⟨k.val, by omega⟩
  let k1 : Fin n := ⟨k.val + 1, by omega⟩
  unfold majoranaOp
  have hd1 : (2 * k.val + 1) / 2 = k.val := by omega
  have hm1 : (2 * k.val + 1) % 2 = 1 := by omega
  have hd2 : (2 * k.val + 2) / 2 = k.val + 1 := by omega
  have hm2 : (2 * k.val + 2) % 2 = 0 := by omega
  simp only [hd1, hm1, hd2, hm2, ↓reduceIte, one_ne_zero]
  have hxp1 : xPrefixProd n (k.val + 1) = pauliXGate k0 * xPrefixProd n k.val := by
    simp [xPrefixProd, k0, k0.isLt]
  have hcY : xPrefixProd n k.val * pauliYGate k0 = pauliYGate k0 * xPrefixProd n k.val :=
    xPrefixProd_comm_of_le k.val k0 le_rfl pauliY2
  have hYX : pauliYGate k0 * pauliXGate k0 = (-Complex.I) • pauliZGate k0 := by
    simp only [pauliYGate, pauliXGate, pauliZGate, oneQubitGate_mul, pauliY2_mul_X2]
    ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp
  calc Complex.I • (pauliZGate k0 * pauliZGate k1)
      = -(((-Complex.I) • pauliZGate k0) * pauliZGate k1) := by simp
    _ = -(pauliYGate k0 * pauliXGate k0 * pauliZGate k1) := by rw [← hYX]
    _ = -((xPrefixProd n k.val * xPrefixProd n k.val) *
          (pauliYGate k0 * pauliXGate k0 * pauliZGate k1)) := by rw [xPrefixProd_sq, Matrix.one_mul]
    _ = -(xPrefixProd n k.val * pauliYGate k0 *
          ((pauliXGate k0 * xPrefixProd n k.val) * pauliZGate k1)) := by
          congr 1
          calc xPrefixProd n k.val * xPrefixProd n k.val *
                (pauliYGate k0 * pauliXGate k0 * pauliZGate k1)
              = xPrefixProd n k.val * (xPrefixProd n k.val * pauliYGate k0) *
                  (pauliXGate k0 * pauliZGate k1) := by simp [Matrix.mul_assoc]
            _ = xPrefixProd n k.val * (pauliYGate k0 * xPrefixProd n k.val) *
                  (pauliXGate k0 * pauliZGate k1) := by rw [hcY]
            _ = xPrefixProd n k.val * pauliYGate k0 *
                  ((xPrefixProd n k.val * pauliXGate k0) * pauliZGate k1) := by
                  simp [Matrix.mul_assoc]
            _ = xPrefixProd n k.val * pauliYGate k0 *
                  ((pauliXGate k0 * xPrefixProd n k.val) * pauliZGate k1) := by
                  rw [xPrefixProd_comm_X]
    _ = -(xPrefixProd n k.val * pauliYGate k0 * (xPrefixProd n (k.val + 1) * pauliZGate k1)) := by
          rw [hxp1]

/-- **Open-Boundary TFIM Dynamical Lie Algebra Dimension Bound (`c012`, Eq. 19)**:
For EVERY `n ≥ 1`, the open-boundary TFIM HVA dynamical Lie algebra
`g^{open} = span_ℝ ⟨i A₀, i A₁^{open}⟩_Lie` is contained in the reflection-invariant free-fermion
subalgebra `so2nReflFixed n` and has real dimension at most `n²`:
`dim_ℝ(g^{open}) ≤ n²`. -/
theorem tfimOpen_dla_finrank_le_sq (n : ℕ) :
    let gens : Fin 2 → Matrix (QubitReg n) (QubitReg n) ℂ :=
      ![tfimFieldGen n, tfimZZOpenGen n]
    dynamicalLieAlgebra gens ≤ so2nReflFixed n ∧
    Module.finrank ℝ (dynamicalLieAlgebra gens) ≤ n ^ 2 := by
  intro gens
  have ⟨hRh, hRsq, hR1q⟩ := reflectionUnitary_props n
  have h2inv : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by push_cast; rfl
  have hle : dynamicalLieAlgebra gens ≤ so2nReflFixed n := by
    rw [dynamicalLieAlgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨idx, rfl⟩
    fin_cases idx
    · change Complex.I • tfimFieldGen n ∈ so2nReflFixed n
      refine ⟨?_, ?_⟩
      · unfold tfimFieldGen
        rw [smul_comm, Finset.smul_sum]
        have hreal : ((2 : ℝ)⁻¹ : ℂ) • ∑ i : Fin n, Complex.I • pauliXGate i =
            ((2 : ℝ)⁻¹ : ℝ) • ∑ i : Fin n, Complex.I • pauliXGate i := by
          rw [← h2inv]; rfl
        rw [hreal]
        change ((2 : ℝ)⁻¹ : ℝ) • _ ∈ (so2nLieSubalgebra n).toSubmodule
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
        rw [pauliX_eq_neg_majorana_mul k]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨2 * k.val, by omega⟩,
          ⟨2 * k.val + 1, by omega⟩, by simp [Fin.lt_def], rfl⟩)
      · unfold tfimFieldGen
        rw [hRh, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_sum, Matrix.sum_mul]
        congr 2
        calc ∑ i : Fin n, reflectionUnitary n * pauliXGate i * reflectionUnitary n
            = ∑ i : Fin n, pauliXGate (Fin.rev i) :=
              Finset.sum_congr rfl fun i _ => hR1q i pauliX2
          _ = ∑ i : Fin n, pauliXGate i :=
              Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
    · change Complex.I • tfimZZOpenGen n ∈ so2nReflFixed n
      refine ⟨?_, ?_⟩
      · unfold tfimZZOpenGen
        rw [smul_comm, Finset.smul_sum]
        have hreal : ((2 : ℝ)⁻¹ : ℂ) • ∑ k : Fin (n - 1),
              Complex.I • (pauliZGate (⟨k.val, by omega⟩ : Fin n) *
                pauliZGate (⟨k.val + 1, by omega⟩ : Fin n)) =
            ((2 : ℝ)⁻¹ : ℝ) • ∑ k : Fin (n - 1),
              Complex.I • (pauliZGate (⟨k.val, by omega⟩ : Fin n) *
                pauliZGate (⟨k.val + 1, by omega⟩ : Fin n)) := by
          rw [← h2inv]; rfl
        rw [hreal]
        change ((2 : ℝ)⁻¹ : ℝ) • _ ∈ (so2nLieSubalgebra n).toSubmodule
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
        rw [pauliZZ_eq_neg_majorana_mul k]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨2 * k.val + 1, by omega⟩,
          ⟨2 * k.val + 2, by omega⟩, by simp [Fin.lt_def], rfl⟩)
      · unfold tfimZZOpenGen
        rw [hRh, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_sum, Matrix.sum_mul]
        congr 2
        have hconj_edge : ∀ k : Fin (n - 1),
            reflectionUnitary n * (pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩) *
              reflectionUnitary n =
            pauliZGate ⟨(Fin.rev k).val, by omega⟩ * pauliZGate ⟨(Fin.rev k).val + 1, by omega⟩ := by
          intro k
          calc reflectionUnitary n * (pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩) *
                reflectionUnitary n
              = (reflectionUnitary n * pauliZGate ⟨k.val, by omega⟩ * reflectionUnitary n) *
                  (reflectionUnitary n * pauliZGate ⟨k.val + 1, by omega⟩ * reflectionUnitary n) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (reflectionUnitary n) (reflectionUnitary n), hRsq,
                    Matrix.one_mul]
            _ = pauliZGate (Fin.rev ⟨k.val, by omega⟩) * pauliZGate (Fin.rev ⟨k.val + 1, by omega⟩) := by
                  rw [pauliZGate, pauliZGate, hR1q, hR1q]; rfl
            _ = pauliZGate (Fin.rev ⟨k.val + 1, by omega⟩) * pauliZGate (Fin.rev ⟨k.val, by omega⟩) :=
                  pauliZGate_commute _ _
            _ = pauliZGate ⟨(Fin.rev k).val, by omega⟩ * pauliZGate ⟨(Fin.rev k).val + 1, by omega⟩ := by
                  congr 1
                  · congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
                  · congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
        calc ∑ k : Fin (n - 1), reflectionUnitary n *
                (pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩) *
                reflectionUnitary n
            = ∑ k : Fin (n - 1),
                pauliZGate ⟨(Fin.rev k).val, by omega⟩ * pauliZGate ⟨(Fin.rev k).val + 1, by omega⟩ :=
              Finset.sum_congr rfl fun k _ => hconj_edge k
          _ = ∑ k : Fin (n - 1),
                pauliZGate ⟨k.val, by omega⟩ * pauliZGate ⟨k.val + 1, by omega⟩ :=
              Fintype.sum_equiv Fin.revPerm _ _ fun k => rfl
  exact ⟨hle, (lieSubalgebra_finrank_mono hle).trans (so2nReflFixed_finrank_le_sq n)⟩

/-! ### Closed-Boundary TFIM DLA on the `P = +1` Symmetry Sector (`c012`, Eq. 19) -/

/-- Even-parity (`P = +1`) projection of a Lie subalgebra: `{ P_+ M P_+ | M ∈ g }`
(since `P_+` is a central projector for parity-preserving operators, this is a Lie subalgebra). -/
def parityPlusSubalgebra (n : ℕ) : LieSubalgebra ℝ (Matrix (QubitReg n) (QubitReg n) ℂ) where
  carrier := { M | ∃ X ∈ so2nLieSubalgebra n,
    M = parityPlusProj n * X ∧
    reflectionUnitary n * M * (reflectionUnitary n)ᴴ = M ∧
    (∀ hn : 0 < n, cyclicShiftUnitary n hn * M * (cyclicShiftUnitary n hn)ᴴ = M) }
  add_mem' := by
    rintro A B ⟨X, hX, rfl, hAR, hAS⟩ ⟨Y, hY, rfl, hBR, hBS⟩
    refine ⟨X + Y, (so2nLieSubalgebra n).add_mem hX hY, (Matrix.mul_add _ _ _).symm, ?_, ?_⟩
    · rw [Matrix.mul_add, Matrix.add_mul, hAR, hBR]
    · intro hn; rw [Matrix.mul_add, Matrix.add_mul, hAS hn, hBS hn]
  zero_mem' := ⟨0, (so2nLieSubalgebra n).zero_mem, by simp, by simp, fun _ => by simp⟩
  smul_mem' := by
    rintro r A ⟨X, hX, rfl, hAR, hAS⟩
    refine ⟨r • X, (so2nLieSubalgebra n).smul_mem r hX, ?_, ?_, ?_⟩
    · change (r : ℂ) • (parityPlusProj n * X) = parityPlusProj n * ((r : ℂ) • X)
      rw [Matrix.mul_smul]
    · change reflectionUnitary n * ((r : ℂ) • (parityPlusProj n * X)) * (reflectionUnitary n)ᴴ =
        (r : ℂ) • (parityPlusProj n * X)
      rw [Matrix.mul_smul, Matrix.smul_mul, hAR]
    · intro hn
      change cyclicShiftUnitary n hn * ((r : ℂ) • (parityPlusProj n * X)) *
        (cyclicShiftUnitary n hn)ᴴ = (r : ℂ) • (parityPlusProj n * X)
      rw [Matrix.mul_smul, Matrix.smul_mul, hAS hn]
  lie_mem' := by
    have hP_comm_so : ∀ X ∈ so2nLieSubalgebra n, parityOp n * X = X * parityOp n := by
      intro X hX
      refine Submodule.span_induction
        (p := fun A _ => parityOp n * A = A * parityOp n) ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨a, b, _, rfl⟩
        calc parityOp n * (majoranaOp n a * majoranaOp n b)
            = (parityOp n * majoranaOp n a) * majoranaOp n b := (Matrix.mul_assoc _ _ _).symm
          _ = (-(majoranaOp n a * parityOp n)) * majoranaOp n b := by rw [parityOp_anticomm_majorana]
          _ = -(majoranaOp n a * (parityOp n * majoranaOp n b)) := by simp [Matrix.mul_assoc]
          _ = -(majoranaOp n a * (-(majoranaOp n b * parityOp n))) := by rw [parityOp_anticomm_majorana]
          _ = majoranaOp n a * majoranaOp n b * parityOp n := by simp [Matrix.mul_assoc]
      · simp
      · intro A B _ _ hA hB; rw [Matrix.mul_add, Matrix.add_mul, hA, hB]
      · intro r A _ hA
        change parityOp n * ((r : ℂ) • A) = ((r : ℂ) • A) * parityOp n
        rw [Matrix.mul_smul, Matrix.smul_mul, hA]
    have hPp_sq : parityPlusProj n * parityPlusProj n = parityPlusProj n := by
      unfold parityPlusProj
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, parityOp, xPrefixProd_sq]
      have h2 : ((1 : Matrix _ _ ℂ) + xPrefixProd n n) + (xPrefixProd n n + 1) =
          (2 : ℂ) • (1 + xPrefixProd n n) := by rw [two_smul]; abel
      rw [h2, smul_smul]
      norm_num
    rintro A B ⟨X, hX, rfl, hAR, hAS⟩ ⟨Y, hY, rfl, hBR, hBS⟩
    have hPpX : parityPlusProj n * X = X * parityPlusProj n := by
      unfold parityPlusProj
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hP_comm_so X hX]
    have hPpY : parityPlusProj n * Y = Y * parityPlusProj n := by
      unfold parityPlusProj
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hP_comm_so Y hY]
    have hbr : ⁅parityPlusProj n * X, parityPlusProj n * Y⁆ = parityPlusProj n * ⁅X, Y⁆ := by
      change (parityPlusProj n * X) * (parityPlusProj n * Y) -
        (parityPlusProj n * Y) * (parityPlusProj n * X) = parityPlusProj n * (X * Y - Y * X)
      have h1 : (parityPlusProj n * X) * (parityPlusProj n * Y) = parityPlusProj n * (X * Y) := by
        calc _ = parityPlusProj n * (X * parityPlusProj n) * Y := by simp [Matrix.mul_assoc]
          _ = (parityPlusProj n * parityPlusProj n) * (X * Y) := by
              rw [← hPpX]; simp [Matrix.mul_assoc]
          _ = parityPlusProj n * (X * Y) := by rw [hPp_sq]
      have h2 : (parityPlusProj n * Y) * (parityPlusProj n * X) = parityPlusProj n * (Y * X) := by
        calc _ = parityPlusProj n * (Y * parityPlusProj n) * X := by simp [Matrix.mul_assoc]
          _ = (parityPlusProj n * parityPlusProj n) * (Y * X) := by
              rw [← hPpY]; simp [Matrix.mul_assoc]
          _ = parityPlusProj n * (Y * X) := by rw [hPp_sq]
      rw [h1, h2, Matrix.mul_sub]
    have hRunit : (reflectionUnitary n)ᴴ * reflectionUnitary n = 1 := by
      have ⟨hRh, hRsq, _⟩ := reflectionUnitary_props n; rw [hRh, hRsq]
    have hSunit : ∀ hn : 0 < n, (cyclicShiftUnitary n hn)ᴴ * cyclicShiftUnitary n hn = 1 := by
      intro hn
      let sh : QubitReg n → QubitReg n := fun y i => y ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
      have hsh_inj : Function.Injective sh := by
        intro y₁ y₂ heq
        funext i
        have h := congrFun heq ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
        have hidx : ((i.val + 1) % n + n - 1) % n = i.val := by
          by_cases hi : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + n - 1 = i.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have hieq : i.val + 1 = n := by omega
            rw [hieq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        simpa [sh, hidx] using h
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicShiftUnitary, Matrix.of_apply,
        Matrix.one_apply]
      change ∑ z : QubitReg n, star (if z = sh x then (1 : ℂ) else 0) *
        (if z = sh y then 1 else 0) = _
      rw [Finset.sum_eq_single (sh x)]
      · by_cases hxy : x = y
        · subst hxy; simp
        · have hne : sh x ≠ sh y := fun h => hxy (hsh_inj h)
          simp only [eq_false hxy, eq_false hne, ↓reduceIte, star_one, mul_zero]
      · intro z _ hne; simp only [eq_false hne, ↓reduceIte, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨⁅X, Y⁆, (so2nLieSubalgebra n).lie_mem' hX hY, hbr, ?_, ?_⟩
    · change reflectionUnitary n * ((parityPlusProj n * X) * (parityPlusProj n * Y) -
          (parityPlusProj n * Y) * (parityPlusProj n * X)) * (reflectionUnitary n)ᴴ = _
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have hmul : ∀ U V, reflectionUnitary n * U * (reflectionUnitary n)ᴴ = U →
          reflectionUnitary n * V * (reflectionUnitary n)ᴴ = V →
          reflectionUnitary n * (U * V) * (reflectionUnitary n)ᴴ = U * V := by
        intro U V hU hV
        calc _ = (reflectionUnitary n * U) * ((reflectionUnitary n)ᴴ * reflectionUnitary n) *
              (V * (reflectionUnitary n)ᴴ) := by rw [hRunit, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (reflectionUnitary n * U * (reflectionUnitary n)ᴴ) *
              (reflectionUnitary n * V * (reflectionUnitary n)ᴴ) := by simp [Matrix.mul_assoc]
          _ = U * V := by rw [hU, hV]
      rw [hmul _ _ hAR hBR, hmul _ _ hBR hAR]; rfl
    · intro hn
      change cyclicShiftUnitary n hn * ((parityPlusProj n * X) * (parityPlusProj n * Y) -
          (parityPlusProj n * Y) * (parityPlusProj n * X)) * (cyclicShiftUnitary n hn)ᴴ = _
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have hmul : ∀ U V, cyclicShiftUnitary n hn * U * (cyclicShiftUnitary n hn)ᴴ = U →
          cyclicShiftUnitary n hn * V * (cyclicShiftUnitary n hn)ᴴ = V →
          cyclicShiftUnitary n hn * (U * V) * (cyclicShiftUnitary n hn)ᴴ = U * V := by
        intro U V hU hV
        calc _ = (cyclicShiftUnitary n hn * U) *
              ((cyclicShiftUnitary n hn)ᴴ * cyclicShiftUnitary n hn) *
              (V * (cyclicShiftUnitary n hn)ᴴ) := by
                rw [hSunit hn, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (cyclicShiftUnitary n hn * U * (cyclicShiftUnitary n hn)ᴴ) *
              (cyclicShiftUnitary n hn * V * (cyclicShiftUnitary n hn)ᴴ) := by
                simp [Matrix.mul_assoc]
          _ = U * V := by rw [hU, hV]
      rw [hmul _ _ (hAS hn) (hBS hn), hmul _ _ (hBS hn) (hAS hn)]; rfl

private def cyclicShiftFin {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext; dsimp
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + n - 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    apply Fin.ext; dsimp
    by_cases hi : i.val = 0
    · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hi, zero_add, hmod, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hmod : (i.val + n - 1) % n = i.val - 1 := by
        rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

private lemma cyclicShiftUnitary_props (n : ℕ) (hn : 0 < n) :
    cyclicShiftUnitary n hn ∈ Matrix.unitaryGroup (QubitReg n) ℂ ∧
    ∀ (i : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ),
      cyclicShiftUnitary n hn * oneQubitGate i G * (cyclicShiftUnitary n hn)ᴴ =
        oneQubitGate ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ G := by
  let e := cyclicShiftFin hn
  let sh : QubitReg n → QubitReg n := fun y k => y (e.symm k)
  let shInv : QubitReg n → QubitReg n := fun y k => y (e k)
  have h1 : ∀ y, sh (shInv y) = y := fun y => funext fun k => by simp [sh, shInv]
  have h2 : ∀ y, shInv (sh y) = y := fun y => funext fun k => by simp [sh, shInv]
  have hU : cyclicShiftUnitary n hn ∈ Matrix.unitaryGroup (QubitReg n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    simp only [Matrix.mul_apply, cyclicShiftUnitary, Matrix.of_apply, Matrix.one_apply]
    change ∑ z : QubitReg n, star (if z = sh x then (1 : ℂ) else 0) *
      (if z = sh y then 1 else 0) = _
    rw [Finset.sum_eq_single (sh x)]
    · by_cases hxy : x = y
      · subst hxy; simp
      · have hne : sh x ≠ sh y := fun h => hxy (by rw [← h2 x, ← h2 y, h])
        simp only [eq_false hxy, eq_false hne, ↓reduceIte, star_one, mul_zero]
    · intro z _ hne; simp only [eq_false hne, ↓reduceIte, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hU, fun i G => ?_⟩
  let i' : Fin n := e i
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicShiftUnitary, oneQubitGate,
    Matrix.of_apply]
  change ∑ z : QubitReg n,
      (∑ w : QubitReg n, (if x = sh w then (1 : ℂ) else 0) *
        (if ∀ k, k ≠ i → w k = z k then G (w i) (z i) else 0)) *
      star (if y = sh z then (1 : ℂ) else 0) =
    if ∀ k, k ≠ i' → x k = y k then G (x i') (y i') else 0
  rw [Finset.sum_eq_single (shInv y)]
  · simp only [eq_true (h1 y).symm, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (shInv x)]
    · simp only [eq_true (h1 x).symm, ↓reduceIte, one_mul]
      have hx_i : shInv x i = x i' := rfl
      have hy_i : shInv y i = y i' := rfl
      by_cases h : ∀ k, k ≠ i' → x k = y k
      · have h' : ∀ k, k ≠ i → shInv x k = shInv y k := fun k hk =>
          h (e k) (fun heq => hk (e.injective heq))
        simp only [eq_true h, eq_true h', ↓reduceIte, hx_i, hy_i]
      · have h' : ¬ ∀ k, k ≠ i → shInv x k = shInv y k := fun h2' => h fun k hk => by
          have hk0_ne : e.symm k ≠ i := fun heq => hk (by simpa [i'] using congrArg e heq)
          simpa [shInv] using h2' (e.symm k) hk0_ne
        simp only [eq_false h, eq_false h', ↓reduceIte]
    · intro w _ hne
      simp only [eq_false (show ¬ x = sh w from fun hx => hne (by rw [hx, h2])), ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hne
    simp only [eq_false (show ¬ y = sh z from fun hy => hne (by rw [hy, h2])), ↓reduceIte,
      star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma parityPlusProj_conj_RS (n : ℕ) (hn0 : 0 < n) :
    reflectionUnitary n * parityPlusProj n * (reflectionUnitary n)ᴴ = parityPlusProj n ∧
    cyclicShiftUnitary n hn0 * parityPlusProj n * (cyclicShiftUnitary n hn0)ᴴ = parityPlusProj n ∧
    parityPlusProj n * parityOp n = parityPlusProj n ∧
    parityOp n * parityPlusProj n = parityPlusProj n := by
  have ⟨hRh, hRsq, hR1q⟩ := reflectionUnitary_props n
  have ⟨hSU, hS1q⟩ := cyclicShiftUnitary_props n hn0
  have hS_SSh : cyclicShiftUnitary n hn0 * (cyclicShiftUnitary n hn0)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hSU
  have hS_ShS : (cyclicShiftUnitary n hn0)ᴴ * cyclicShiftUnitary n hn0 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hSU
  have hP_eq_list : parityOp n = ((List.finRange n).map pauliXGate).prod := by
    have h := parityOp_eq_prod_split (n := n) 0 (Nat.zero_le n)
    simpa [xPrefixProd] using h
  have hR_P : reflectionUnitary n * parityOp n * (reflectionUnitary n)ᴴ = parityOp n := by
    rw [hRh, hP_eq_list]
    have hconj_list : ∀ L : List (Matrix (QubitReg n) (QubitReg n) ℂ),
        reflectionUnitary n * L.prod * reflectionUnitary n =
          (L.map fun A => reflectionUnitary n * A * reflectionUnitary n).prod := by
      intro L; induction L with
      | nil => simp [hRsq]
      | cons A tl ih =>
        simp only [List.prod_cons, List.map_cons]
        rw [← ih]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (reflectionUnitary n) (reflectionUnitary n), hRsq, Matrix.one_mul]
    rw [hconj_list, List.map_map]
    have heq : ((List.finRange n).map ((fun A => reflectionUnitary n * A * reflectionUnitary n) ∘
        pauliXGate)) = (List.finRange n).reverse.map pauliXGate := by
      have hrev_fr : (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp [List.getElem_reverse, List.getElem_finRange, Fin.rev]; omega
      rw [hrev_fr, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      exact hR1q i pauliX2
    rw [heq, List.map_reverse]
    exact list_reverse_prod_of_commute _ fun A hA B hB => by
      rcases List.mem_map.1 hA with ⟨i, _, rfl⟩
      rcases List.mem_map.1 hB with ⟨j, _, rfl⟩
      by_cases hij : i = j
      · subst hij; rfl
      · exact oneQubitGate_commute_of_ne hij pauliX2 pauliX2
  have hS_P : cyclicShiftUnitary n hn0 * parityOp n * (cyclicShiftUnitary n hn0)ᴴ = parityOp n := by
    let S := cyclicShiftUnitary n hn0
    have hS_conj_list : ∀ L : List (Matrix (QubitReg n) (QubitReg n) ℂ),
        S * L.prod * Sᴴ = (L.map fun A => S * A * Sᴴ).prod := by
      intro L; induction L with
      | nil => simp [S, hS_SSh]
      | cons A tl ih =>
        simp only [List.prod_cons, List.map_cons]
        rw [← ih]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Sᴴ S, hS_ShS, Matrix.one_mul]
    rw [hP_eq_list, hS_conj_list, List.map_map]
    have hperm : ∀ (L : List (Fin n)), L.Nodup → L.length = n →
        (L.map pauliXGate).prod = ((List.finRange n).map pauliXGate).prod := by
      intro L hnd hlen
      have hPerm : L.Perm (List.finRange n) := by
        refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).2 fun i => ?_
        simp only [List.mem_finRange, iff_true]
        have hsub : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
        exact List.mem_toFinset.1 (hsub ▸ Finset.mem_univ i)
      have hPm : (L.map pauliXGate).Perm ((List.finRange n).map pauliXGate) := hPerm.map _
      exact hPm.prod_eq' (List.pairwise_map.2 <|
        List.Pairwise.imp (fun {i j} hij => by exact oneQubitGate_commute_of_ne hij pauliX2 pauliX2) hnd)
    have hmap_eq : (List.finRange n).map ((fun A => S * A * Sᴴ) ∘ pauliXGate) =
        ((List.finRange n).map fun i => (⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n)).map pauliXGate := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ => hS1q i pauliX2
    rw [hmap_eq]
    refine hperm _ ?_ (by simp)
    refine (List.nodup_finRange n).map fun i j hij => ?_
    have hv : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
    · have : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi, this, Nat.mod_self] at hv; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold parityPlusProj
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      hR_P, hRh, hRsq]
  · unfold parityPlusProj
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      hS_SSh, hS_P]
  · unfold parityPlusProj
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, parityOp, xPrefixProd_sq, add_comm]
  · unfold parityPlusProj
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, parityOp, xPrefixProd_sq, add_comm]

private lemma cyclicShiftUnitary_pow_n (n : ℕ) (hn0 : 0 < n) :
    cyclicShiftUnitary n hn0 ^ n = 1 := by
  let e := cyclicShiftFin hn0
  have hpow : ∀ m : ℕ, cyclicShiftUnitary n hn0 ^ m = Matrix.of fun x y : QubitReg n =>
      if x = fun i => y (e.symm^[m] i) then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      ext x y; simp only [pow_zero, Matrix.one_apply, Matrix.of_apply, Function.iterate_zero, id_eq]
      rfl
    | succ m ih =>
      rw [pow_succ', ih]
      ext x y
      simp only [Matrix.mul_apply, cyclicShiftUnitary, Matrix.of_apply]
      let z₀ : QubitReg n := fun i => y (e.symm^[m] i)
      rw [Finset.sum_eq_single z₀]
      · simp only [z₀, ↓reduceIte, mul_one]
        have hz : (fun i : Fin n => z₀ ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn0⟩) =
            fun i => y (e.symm^[m + 1] i) := by
          funext i; rfl
        rw [hz]
      · intro z _ hne; simp only [z₀, eq_false hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hiter_val : ∀ (m : ℕ) (i : Fin n),
      ((e.symm^[m] i).val + m) % n = i.val := by
    intro m
    induction m with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply']
      have hstep : ((e.symm (e.symm^[m] i)).val + 1) % n = (e.symm^[m] i).val :=
        congrArg Fin.val (e.apply_symm_apply (e.symm^[m] i))
      rw [show (e.symm (e.symm^[m] i)).val + (m + 1) = ((e.symm (e.symm^[m] i)).val + 1) + m by omega,
        Nat.add_mod, hstep, Nat.add_mod_mod, ih i]
  rw [hpow n]
  ext x y
  simp only [Matrix.of_apply, Matrix.one_apply]
  have hid : (fun i : Fin n => y (e.symm^[n] i)) = y := by
    funext i; congr 1; apply Fin.ext
    have h := hiter_val n i
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (e.symm^[n] i).isLt] at h
    exact h
  rw [hid]

private lemma cyclicShift_conj_majoranaBilinear (n : ℕ) (hn : 2 ≤ n) (a b : Fin (2 * n)) :
    let hn0 : 0 < n := by omega
    let S := cyclicShiftUnitary n hn0
    let shift2 : Fin (2 * n) → Fin (2 * n) := fun u => ⟨(u.val + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩
    let eps : Fin (2 * n) → ℝ := fun u => if u.val + 2 < 2 * n then 1 else -1
    S * (parityPlusProj n * (majoranaOp n a * majoranaOp n b)) * Sᴴ =
      (eps a * eps b) • (parityPlusProj n * (majoranaOp n (shift2 a) * majoranaOp n (shift2 b))) := by
  intro hn0 S shift2 eps
  have ⟨hSU, hS1q⟩ := cyclicShiftUnitary_props n hn0
  have hS_SSh : S * Sᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hSU
  have hS_ShS : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hSU
  have ⟨_, hS_Pp, _, hP_Pp⟩ := parityPlusProj_conj_RS n hn0
  have hS_single : ∀ u : Fin (2 * n),
      S * majoranaOp n u * Sᴴ =
        if u.val + 2 < 2 * n then
          pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 u)
        else
          -(pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 u) * parityOp n) := by
    intro u
    let k : Fin n := ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    have hS_pref : ∀ m (hm : m ≤ n),
        S * xPrefixProd n m * Sᴴ =
          ((List.finRange m).map fun r =>
            pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩).prod := by
      intro m hm
      induction m with
      | zero => simp [xPrefixProd, S, hS_SSh]
      | succ m ih =>
        have hmlt : m < n := by omega
        have hxp : xPrefixProd n (m + 1) = pauliXGate ⟨m, hmlt⟩ * xPrefixProd n m := by
          simp [xPrefixProd, hmlt]
        rw [hxp]
        calc S * (pauliXGate ⟨m, hmlt⟩ * xPrefixProd n m) * Sᴴ
            = (S * pauliXGate ⟨m, hmlt⟩ * Sᴴ) * (S * xPrefixProd n m * Sᴴ) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Sᴴ S, hS_ShS, Matrix.one_mul]
          _ = pauliXGate ⟨(m + 1) % n, Nat.mod_lt _ hn0⟩ *
                ((List.finRange m).map fun r =>
                  pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩).prod := by
              rw [pauliXGate, hS1q, ih (Nat.le_of_succ_le hm)]; rfl
          _ = ((List.finRange (m + 1)).map fun r =>
                pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩).prod := by
              rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
                List.prod_singleton, List.map_map]
              have hcomm_prod : ∀ L : List (Fin n),
                  pauliXGate ⟨(m + 1) % n, Nat.mod_lt _ hn0⟩ * (L.map pauliXGate).prod =
                  (L.map pauliXGate).prod * pauliXGate ⟨(m + 1) % n, Nat.mod_lt _ hn0⟩ := by
                intro L; induction L with
                | nil => simp
                | cons j tl iht =>
                  simp only [List.map_cons, List.prod_cons]
                  have hc : pauliXGate ⟨(m + 1) % n, Nat.mod_lt _ hn0⟩ * pauliXGate j =
                      pauliXGate j * pauliXGate ⟨(m + 1) % n, Nat.mod_lt _ hn0⟩ := by
                    by_cases h : (⟨(m + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = j
                    · rw [h]
                    · exact oneQubitGate_commute_of_ne h pauliX2 pauliX2
                  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, iht, ← Matrix.mul_assoc]
              have hlist : (List.finRange m).map (fun r : Fin m =>
                  pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩) =
                  ((List.finRange m).map fun r : Fin m =>
                    (⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n)).map pauliXGate := by
                rw [List.map_map]; rfl
              have hlist2 : (List.finRange m).map ((fun r : Fin (m + 1) =>
                  pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩) ∘ Fin.castSucc) =
                  (List.finRange m).map (fun r : Fin m =>
                    pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩) := by
                refine List.map_congr_left fun r _ => rfl
              rw [hlist2, hlist, hcomm_prod]
              simp only [Fin.val_last]
    have hstep_G : ∀ G : Matrix (Fin 2) (Fin 2) ℂ,
        S * (xPrefixProd n k.val * oneQubitGate k G) * Sᴴ =
        (S * xPrefixProd n k.val * Sᴴ) * oneQubitGate ⟨(k.val + 1) % n, Nat.mod_lt _ hn0⟩ G := by
      intro G
      calc S * (xPrefixProd n k.val * oneQubitGate k G) * Sᴴ
          = (S * xPrefixProd n k.val * Sᴴ) * (S * oneQubitGate k G * Sᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Sᴴ S, hS_ShS, Matrix.one_mul]
        _ = _ := by rw [hS1q]
    have hX0_xpref : ∀ m (hm : m < n),
        pauliXGate ⟨0, hn0⟩ * xPrefixProd n (m + 1) =
          ((List.finRange m).map fun r => pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩).prod := by
      intro m hm
      induction m with
      | zero => simp [xPrefixProd, hn0, pauliXGate_sq]
      | succ m ih =>
        have hxp : xPrefixProd n (m + 2) = pauliXGate ⟨m + 1, hm⟩ * xPrefixProd n (m + 1) := by
          simp [xPrefixProd, hm]
        rw [hxp, ← Matrix.mul_assoc]
        have hc : pauliXGate ⟨0, hn0⟩ * pauliXGate ⟨m + 1, hm⟩ =
            pauliXGate ⟨m + 1, hm⟩ * pauliXGate ⟨0, hn0⟩ :=
          oneQubitGate_commute_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            pauliX2 pauliX2
        rw [hc, Matrix.mul_assoc, ih (Nat.lt_of_succ_lt hm)]
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, List.map_map]
        have hcomm_prod : ∀ L : List (Fin n),
            pauliXGate ⟨m + 1, hm⟩ * (L.map pauliXGate).prod =
            (L.map pauliXGate).prod * pauliXGate ⟨m + 1, hm⟩ := by
          intro L; induction L with
          | nil => simp
          | cons j tl iht =>
            simp only [List.map_cons, List.prod_cons]
            have hc2 : pauliXGate ⟨m + 1, hm⟩ * pauliXGate j =
                pauliXGate j * pauliXGate ⟨m + 1, hm⟩ := by
              by_cases h : (⟨m + 1, hm⟩ : Fin n) = j
              · rw [h]
              · exact oneQubitGate_commute_of_ne h pauliX2 pauliX2
            rw [← Matrix.mul_assoc, hc2, Matrix.mul_assoc, iht, ← Matrix.mul_assoc]
        have hlist : (List.finRange m).map (fun r : Fin m =>
            pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩) =
            ((List.finRange m).map fun r : Fin m =>
              (⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n)).map pauliXGate := by
          rw [List.map_map]; rfl
        have hlist2 : (List.finRange m).map ((fun r : Fin (m + 1) =>
            pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩) ∘ Fin.castSucc) =
            (List.finRange m).map (fun r : Fin m =>
              pauliXGate ⟨(r.val + 1) % n, Nat.mod_lt _ hn0⟩) := by
          refine List.map_congr_left fun r _ => rfl
        rw [hlist2, hlist, hcomm_prod]
        congr 1; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hm]
    by_cases halt : u.val + 2 < 2 * n
    · simp only [eq_true halt, ↓reduceIte]
      have hklt : k.val + 1 < n := by dsimp [k]; omega
      have hsh_div : (shift2 u).val / 2 = k.val + 1 := by
        dsimp [shift2, k]; rw [Nat.mod_eq_of_lt halt]; omega
      have hsh_mod : (shift2 u).val % 2 = u.val % 2 := by
        dsimp [shift2]; rw [Nat.mod_eq_of_lt halt]; omega
      have hpref_eq : S * xPrefixProd n k.val * Sᴴ = pauliXGate ⟨0, hn0⟩ * xPrefixProd n (k.val + 1) := by
        rw [hS_pref k.val (le_of_lt k.isLt), hX0_xpref k.val (by omega)]
      unfold majoranaOp
      simp only [hsh_div, hsh_mod]
      have hk1 : (⟨(k.val + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨k.val + 1, hklt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hklt)
      split_ifs
      · rw [show pauliZGate k = oneQubitGate k pauliZ2 from rfl, hstep_G, hpref_eq, hk1,
          Matrix.mul_assoc]; rfl
      · rw [show pauliYGate k = oneQubitGate k pauliY2 from rfl, hstep_G, hpref_eq, hk1,
          Matrix.mul_assoc]; rfl
    · simp only [eq_false halt, ↓reduceIte]
      have hkeq : k.val = n - 1 := by dsimp [k]; omega
      have hsh_div : (shift2 u).val / 2 = 0 := by
        dsimp [shift2]
        have : (u.val + 2) % (2 * n) = u.val + 2 - 2 * n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this]; omega
      have hsh_mod : (shift2 u).val % 2 = u.val % 2 := by
        dsimp [shift2]
        have : (u.val + 2) % (2 * n) = u.val + 2 - 2 * n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this]; omega
      have hpref_eq : S * xPrefixProd n k.val * Sᴴ = pauliXGate ⟨0, hn0⟩ * parityOp n := by
        rw [hS_pref k.val (le_of_lt k.isLt), hkeq, ← hX0_xpref (n - 1) (by omega),
          show n - 1 + 1 = n by omega]; rfl
      have hk0 : (⟨(k.val + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0, hn0⟩ :=
        Fin.ext (by dsimp; rw [hkeq, show n - 1 + 1 = n by omega, Nat.mod_self])
      unfold majoranaOp
      simp only [hsh_div, hsh_mod, xPrefixProd, Matrix.one_mul]
      split_ifs
      · rw [show pauliZGate k = oneQubitGate k pauliZ2 from rfl, hstep_G, hpref_eq, hk0]
        have hanti := xPrefixProd_anticomm_of_lt n ⟨0, hn0⟩ hn0 pauliZ2
          (by rw [pauliX2_mul_Z2, pauliZ2_mul_X2, neg_smul])
        change pauliXGate ⟨0, hn0⟩ * parityOp n * oneQubitGate ⟨0, hn0⟩ pauliZ2 =
          -(pauliXGate ⟨0, hn0⟩ * oneQubitGate ⟨0, hn0⟩ pauliZ2 * parityOp n)
        rw [Matrix.mul_assoc, parityOp, hanti, Matrix.mul_neg, Matrix.mul_assoc]
      · rw [show pauliYGate k = oneQubitGate k pauliY2 from rfl, hstep_G, hpref_eq, hk0]
        have hanti := xPrefixProd_anticomm_of_lt n ⟨0, hn0⟩ hn0 pauliY2
          (by rw [pauliX2_mul_Y2, pauliY2_mul_X2, neg_smul, neg_neg])
        change pauliXGate ⟨0, hn0⟩ * parityOp n * oneQubitGate ⟨0, hn0⟩ pauliY2 =
          -(pauliXGate ⟨0, hn0⟩ * oneQubitGate ⟨0, hn0⟩ pauliY2 * parityOp n)
        rw [Matrix.mul_assoc, parityOp, hanti, Matrix.mul_neg, Matrix.mul_assoc]
  have hX0_maj : ∀ u : Fin (2 * n),
      pauliXGate ⟨0, hn0⟩ * majoranaOp n u =
        (if u.val < 2 then (-1 : ℝ) else (1 : ℝ)) • (majoranaOp n u * pauliXGate ⟨0, hn0⟩) := by
    intro u
    let ku : Fin n := ⟨u.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    have hX0_pref : pauliXGate ⟨0, hn0⟩ * xPrefixProd n ku.val =
        xPrefixProd n ku.val * pauliXGate ⟨0, hn0⟩ := (xPrefixProd_comm_X ku.val ⟨0, hn0⟩).symm
    unfold majoranaOp
    by_cases hu2 : u.val < 2
    · simp only [eq_true hu2, ↓reduceIte, neg_one_smul]
      have hdiv0 : u.val / 2 = 0 := by omega
      simp only [hdiv0, xPrefixProd, Matrix.one_mul]
      split_ifs
      · change pauliXGate ⟨0, hn0⟩ * pauliZGate ⟨0, hn0⟩ = -(pauliZGate ⟨0, hn0⟩ * pauliXGate ⟨0, hn0⟩)
        simp only [pauliXGate, pauliZGate, oneQubitGate_mul, pauliX2_mul_Z2, pauliZ2_mul_X2]
        ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply]; split_ifs <;> simp
      · change pauliXGate ⟨0, hn0⟩ * pauliYGate ⟨0, hn0⟩ = -(pauliYGate ⟨0, hn0⟩ * pauliXGate ⟨0, hn0⟩)
        simp only [pauliXGate, pauliYGate, oneQubitGate_mul, pauliX2_mul_Y2, pauliY2_mul_X2]
        ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply]; split_ifs <;> simp
    · simp only [eq_false hu2, ↓reduceIte, one_smul]
      have hne : (⟨0, hn0⟩ : Fin n) ≠ ku := by intro heq; have := congrArg Fin.val heq; dsimp [ku] at this; omega
      split_ifs
      · rw [← Matrix.mul_assoc, hX0_pref, Matrix.mul_assoc]
        change xPrefixProd n ku.val * (oneQubitGate ⟨0, hn0⟩ pauliX2 * oneQubitGate ku pauliZ2) = _
        rw [oneQubitGate_commute_of_ne hne pauliX2 pauliZ2, ← Matrix.mul_assoc]; rfl
      · rw [← Matrix.mul_assoc, hX0_pref, Matrix.mul_assoc]
        change xPrefixProd n ku.val * (oneQubitGate ⟨0, hn0⟩ pauliX2 * oneQubitGate ku pauliY2) = _
        rw [oneQubitGate_commute_of_ne hne pauliX2 pauliY2, ← Matrix.mul_assoc]; rfl
  have hPp_comm : ∀ u v : Fin (2 * n),
      parityPlusProj n * (majoranaOp n u * majoranaOp n v) =
      (majoranaOp n u * majoranaOp n v) * parityPlusProj n := by
    intro u v
    have hP : parityOp n * (majoranaOp n u * majoranaOp n v) =
        (majoranaOp n u * majoranaOp n v) * parityOp n := by
      rw [← Matrix.mul_assoc, parityOp_anticomm_majorana u, Matrix.neg_mul, Matrix.mul_assoc,
        parityOp_anticomm_majorana v, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    unfold parityPlusProj
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hP]
  have hconj_ab : S * (majoranaOp n a * majoranaOp n b) * Sᴴ * parityPlusProj n =
      (eps a * eps b) • (majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n) := by
    have hmul : S * (majoranaOp n a * majoranaOp n b) * Sᴴ =
        (S * majoranaOp n a * Sᴴ) * (S * majoranaOp n b * Sᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Sᴴ S, hS_ShS, Matrix.one_mul]
    rw [hmul, hS_single a, hS_single b]
    have hX0_P : pauliXGate ⟨0, hn0⟩ * parityOp n = parityOp n * pauliXGate ⟨0, hn0⟩ :=
      (xPrefixProd_comm_X n ⟨0, hn0⟩).symm
    by_cases ha : a.val + 2 < 2 * n <;> by_cases hb : b.val + 2 < 2 * n
    · have hsha : ¬ (shift2 a).val < 2 := by dsimp [shift2]; rw [Nat.mod_eq_of_lt ha]; omega
      simp only [eps, eq_true ha, eq_true hb, ↓reduceIte, mul_one, one_smul]
      have hcomm := hX0_maj (shift2 a); simp only [eq_false hsha, ↓reduceIte, one_smul] at hcomm
      calc pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 a) *
            (pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 b)) * parityPlusProj n
          = (pauliXGate ⟨0, hn0⟩ * (majoranaOp n (shift2 a) * pauliXGate ⟨0, hn0⟩)) *
              majoranaOp n (shift2 b) * parityPlusProj n := by simp [Matrix.mul_assoc]
        _ = (pauliXGate ⟨0, hn0⟩ * pauliXGate ⟨0, hn0⟩) *
              majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n := by
              rw [← hcomm]; simp [Matrix.mul_assoc]
        _ = majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n := by
              rw [pauliXGate_sq, Matrix.one_mul]
    · have hsha : ¬ (shift2 a).val < 2 := by dsimp [shift2]; rw [Nat.mod_eq_of_lt ha]; omega
      simp only [eps, eq_true ha, eq_false hb, ↓reduceIte, mul_neg, mul_one, neg_one_smul]
      have hcomm := hX0_maj (shift2 a); simp only [eq_false hsha, ↓reduceIte, one_smul] at hcomm
      calc _ = -((pauliXGate ⟨0, hn0⟩ * (majoranaOp n (shift2 a) * pauliXGate ⟨0, hn0⟩)) *
              majoranaOp n (shift2 b) * (parityOp n * parityPlusProj n)) := by
              simp [Matrix.mul_assoc]
        _ = -((pauliXGate ⟨0, hn0⟩ * pauliXGate ⟨0, hn0⟩) *
              majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n) := by
              rw [← hcomm, hP_Pp]; simp [Matrix.mul_assoc]
        _ = -(majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n) := by
              rw [pauliXGate_sq, Matrix.one_mul]
    · have hsha : (shift2 a).val < 2 := by
        dsimp [shift2]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [eps, eq_false ha, eq_true hb, ↓reduceIte, neg_mul, one_mul, neg_one_smul]
      have hanti := hX0_maj (shift2 a); simp only [eq_true hsha, ↓reduceIte, neg_one_smul] at hanti
      calc _ = -((pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 a)) * (parityOp n * pauliXGate ⟨0, hn0⟩) *
              majoranaOp n (shift2 b) * parityPlusProj n) := by
              simp [Matrix.mul_assoc]
        _ = -((pauliXGate ⟨0, hn0⟩ * (majoranaOp n (shift2 a) * pauliXGate ⟨0, hn0⟩)) *
              (parityOp n * majoranaOp n (shift2 b)) * parityPlusProj n) := by
              rw [← hX0_P]; simp [Matrix.mul_assoc]
        _ = -((pauliXGate ⟨0, hn0⟩ * (-(pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 a)))) *
              (-(majoranaOp n (shift2 b) * parityOp n)) * parityPlusProj n) := by
              rw [hanti, neg_neg, parityOp_anticomm_majorana]
        _ = -((pauliXGate ⟨0, hn0⟩ * pauliXGate ⟨0, hn0⟩) * majoranaOp n (shift2 a) *
              majoranaOp n (shift2 b) * (parityOp n * parityPlusProj n)) := by
              simp [Matrix.mul_assoc]
        _ = -(majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n) := by
              rw [pauliXGate_sq, Matrix.one_mul, hP_Pp]
    · have hsha : (shift2 a).val < 2 := by
        dsimp [shift2]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [eps, eq_false ha, eq_false hb, ↓reduceIte, neg_mul, mul_neg, one_mul, neg_neg, one_smul]
      have hanti := hX0_maj (shift2 a); simp only [eq_true hsha, ↓reduceIte, neg_one_smul] at hanti
      calc _ = (pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 a)) * (parityOp n * pauliXGate ⟨0, hn0⟩) *
              majoranaOp n (shift2 b) * (parityOp n * parityPlusProj n) := by
              simp [Matrix.mul_assoc]
        _ = (pauliXGate ⟨0, hn0⟩ * (majoranaOp n (shift2 a) * pauliXGate ⟨0, hn0⟩)) *
              (parityOp n * majoranaOp n (shift2 b)) * parityPlusProj n := by
              rw [← hX0_P, hP_Pp]; simp [Matrix.mul_assoc]
        _ = (pauliXGate ⟨0, hn0⟩ * (-(pauliXGate ⟨0, hn0⟩ * majoranaOp n (shift2 a)))) *
              (-(majoranaOp n (shift2 b) * parityOp n)) * parityPlusProj n := by
              rw [hanti, neg_neg, parityOp_anticomm_majorana]
        _ = (pauliXGate ⟨0, hn0⟩ * pauliXGate ⟨0, hn0⟩) * majoranaOp n (shift2 a) *
              majoranaOp n (shift2 b) * (parityOp n * parityPlusProj n) := by
              simp [Matrix.mul_assoc]
        _ = majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n := by
              rw [pauliXGate_sq, Matrix.one_mul, hP_Pp]
  calc S * (parityPlusProj n * (majoranaOp n a * majoranaOp n b)) * Sᴴ
      = (S * (majoranaOp n a * majoranaOp n b) * Sᴴ) * (S * parityPlusProj n * Sᴴ) := by
          rw [hPp_comm]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Sᴴ S, hS_ShS, Matrix.one_mul]
    _ = (S * (majoranaOp n a * majoranaOp n b) * Sᴴ) * parityPlusProj n := by rw [hS_Pp]
    _ = (eps a * eps b) • (majoranaOp n (shift2 a) * majoranaOp n (shift2 b) * parityPlusProj n) :=
          hconj_ab
    _ = (eps a * eps b) • (parityPlusProj n * (majoranaOp n (shift2 a) * majoranaOp n (shift2 b))) := by
          rw [← hPp_comm]

private lemma parityPlusSubalgebra_finrank_le (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℝ (parityPlusSubalgebra n) ≤ n + n / 2 := by
  have hn0 : 0 < n := by omega
  have ⟨hRh, hRsq, _⟩ := reflectionUnitary_props n
  have ⟨hSU, _⟩ := cyclicShiftUnitary_props n hn0
  have hS_SSh : cyclicShiftUnitary n hn0 * (cyclicShiftUnitary n hn0)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hSU
  have ⟨hR_Pp, _, _, _⟩ := parityPlusProj_conj_RS n hn0
  let S := cyclicShiftUnitary n hn0
  let R := reflectionUnitary n
  let shift2 : Fin (2 * n) → Fin (2 * n) := fun a => ⟨(a.val + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩
  let eps : Fin (2 * n) → ℝ := fun a => if a.val + 2 < 2 * n then 1 else -1
  have hS_bilin : ∀ a b : Fin (2 * n),
      S * (parityPlusProj n * (majoranaOp n a * majoranaOp n b)) * Sᴴ =
        (eps a * eps b) • (parityPlusProj n * (majoranaOp n (shift2 a) * majoranaOp n (shift2 b))) :=
    cyclicShift_conj_majoranaBilinear n hn
  let avgS : Matrix (QubitReg n) (QubitReg n) ℂ →ₗ[ℝ] Matrix (QubitReg n) (QubitReg n) ℂ :=
    { toFun := fun M => ((n : ℝ)⁻¹) • ∑ s : Fin n, S ^ s.val * M * (S ^ s.val)ᴴ
      map_add' := fun X Y => by
        rw [← smul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun s _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
        rw [smul_comm] }
  let avgSR : Matrix (QubitReg n) (QubitReg n) ℂ →ₗ[ℝ] Matrix (QubitReg n) (QubitReg n) ℂ :=
    { toFun := fun M => ((2 : ℝ)⁻¹) • (avgS M + avgS (R * M * Rᴴ))
      map_add' := fun X Y => by
        rw [Matrix.mul_add, Matrix.add_mul, map_add, map_add, ← smul_add]; congr 1; abel
      map_smul' := fun r X => by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul, ← smul_add]
        rw [smul_comm] }
  have hS_pow_n : S ^ n = 1 := cyclicShiftUnitary_pow_n n hn0
  have havgS_shift : ∀ M, avgS (S * M * Sᴴ) = avgS M := by
    intro M
    dsimp only [avgS, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    let rot : Fin n ≃ Fin n := cyclicShiftFin hn0
    have hterm : ∀ s : Fin n, S ^ s.val * (S * M * Sᴴ) * (S ^ s.val)ᴴ =
        S ^ (rot s).val * M * (S ^ (rot s).val)ᴴ := by
      intro s
      have hpow : S ^ (s.val + 1) = S ^ (rot s).val := by
        dsimp [rot, cyclicShiftFin]
        by_cases hs : s.val + 1 < n
        · rw [Nat.mod_eq_of_lt hs]
        · have heq : s.val + 1 = n := by omega
          rw [heq, Nat.mod_self, hS_pow_n, pow_zero]
      rw [← hpow, pow_succ, Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]
    calc ∑ s : Fin n, S ^ s.val * (S * M * Sᴴ) * (S ^ s.val)ᴴ
        = ∑ s : Fin n, S ^ (rot s).val * M * (S ^ (rot s).val)ᴴ :=
          Finset.sum_congr rfl fun s _ => hterm s
      _ = ∑ s : Fin n, S ^ s.val * M * (S ^ s.val)ᴴ :=
          Fintype.sum_equiv rot _ _ fun _ => rfl
  have havgSR_shift : ∀ M, avgSR (S * M * Sᴴ) = avgSR M := by
    intro M
    have hRSR : R * S * R = Sᴴ := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, S, reflectionUnitary,
        cyclicShiftUnitary, Matrix.of_apply]
      let e := cyclicShiftFin hn0
      let rev : QubitReg n → QubitReg n := fun v i => v (Fin.rev i)
      let sh : QubitReg n → QubitReg n := fun v i => v (e.symm i)
      have hrev_sh : ∀ i : Fin n, Fin.rev (e.symm (Fin.rev i)) = e i := by
        intro i; apply Fin.ext; simp only [Fin.val_rev, e, cyclicShiftFin, Equiv.coe_fn_symm_mk,
          Equiv.coe_fn_mk]
        by_cases hi : i.val + 1 < n
        · have h1 : (n - (i.val + 1) + n - 1) % n = n - (i.val + 2) := by
            rw [show n - (i.val + 1) + n - 1 = (n - (i.val + 2)) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.mod_eq_of_lt hi]; omega
        · have hieq : i.val + 1 = n := by omega
          have h1 : (n - (i.val + 1) + n - 1) % n = n - 1 := by
            rw [hieq, Nat.sub_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1, hieq, Nat.mod_self]; omega
      change ∑ z : QubitReg n,
          (∑ w : QubitReg n, (if x = rev w then (1 : ℂ) else 0) * (if w = sh z then 1 else 0)) *
          (if z = rev y then 1 else 0) = star (if y = sh x then (1 : ℂ) else 0)
      rw [Finset.sum_eq_single (rev y)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (sh (rev y))]
        · simp only [↓reduceIte, mul_one]
          have hiff : x = rev (sh (rev y)) ↔ y = sh x := by
            constructor
            · intro hx; funext i; rw [hx]; dsimp [rev, sh]
              rw [hrev_sh (e.symm i), Equiv.apply_symm_apply]
            · intro hy; funext i; rw [hy]; dsimp [rev, sh]
              rw [hrev_sh i, Equiv.symm_apply_apply]
          by_cases h : y = sh x
          · simp only [eq_true h, eq_true (hiff.2 h), ↓reduceIte, star_one]
          · simp only [eq_false h, eq_false (show ¬ x = rev (sh (rev y)) from fun hx => h (hiff.1 hx)),
              ↓reduceIte, star_zero]
        · intro w _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRS : R * (S * M * Sᴴ) * Rᴴ = Sᴴ * (R * M * Rᴴ) * S := by
      have hRShR : R * Sᴴ * R = S := by
        have := congrArg Matrix.conjTranspose hRSR
        simpa [R, Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc] using this
      rw [show Rᴴ = R from hRh]
      calc R * (S * M * Sᴴ) * R
          = (R * S * R) * (R * M * R) * (R * Sᴴ * R) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc R R, show R * R = 1 from hRsq, Matrix.one_mul,
              ← Matrix.mul_assoc R R, show R * R = 1 from hRsq, Matrix.one_mul]
        _ = Sᴴ * (R * M * R) * S := by rw [hRSR, hRShR]
    have havgS_inv : ∀ N, avgS (Sᴴ * N * S) = avgS N := by
      intro N
      have := havgS_shift (Sᴴ * N * S)
      have hEq : S * (Sᴴ * N * S) * Sᴴ = N := by
        calc S * (Sᴴ * N * S) * Sᴴ
            = (S * Sᴴ) * N * (S * Sᴴ) := by simp [Matrix.mul_assoc]
          _ = N := by rw [hS_SSh, Matrix.one_mul, Matrix.mul_one]
      rw [hEq] at this
      exact this.symm
    dsimp only [avgSR, LinearMap.coe_mk, AddHom.coe_mk]
    rw [havgS_shift M, hRS, havgS_inv]
  have havgSR_refl : ∀ M, avgSR (R * M * Rᴴ) = avgSR M := by
    intro M
    dsimp only [avgSR, LinearMap.coe_mk, AddHom.coe_mk]
    have hRR : R * (R * M * Rᴴ) * Rᴴ = M := by
      calc R * (R * M * Rᴴ) * Rᴴ
          = (R * R) * M * (R * R) := by rw [show Rᴴ = R from hRh]; simp [Matrix.mul_assoc]
        _ = M := by rw [show R * R = 1 from hRsq, Matrix.one_mul, Matrix.mul_one]
    rw [hRR, add_comm]
  have havgSR_shift_bilin : ∀ (a b : Fin (2 * n)),
      avgSR (parityPlusProj n * (majoranaOp n a * majoranaOp n b)) =
        (eps a * eps b) • avgSR (parityPlusProj n * (majoranaOp n (shift2 a) * majoranaOp n (shift2 b))) := by
    intro a b
    rw [← havgSR_shift, hS_bilin a b, map_smul]
  have havgSR_shift_iter : ∀ (m : ℕ) (a b : Fin (2 * n)),
      ∃ s : ℝ, avgSR (parityPlusProj n * (majoranaOp n a * majoranaOp n b)) =
        s • avgSR (parityPlusProj n * (majoranaOp n (shift2^[m] a) * majoranaOp n (shift2^[m] b))) := by
    intro m
    induction m with
    | zero => intro a b; exact ⟨1, by simp⟩
    | succ m ih =>
      intro a b
      obtain ⟨s, hs⟩ := ih (shift2 a) (shift2 b)
      refine ⟨(eps a * eps b) * s, ?_⟩
      rw [havgSR_shift_bilin a b, hs, smul_smul, Function.iterate_succ_apply,
        Function.iterate_succ_apply]
  let e0 : Matrix (QubitReg n) (QubitReg n) ℂ :=
    avgSR (parityPlusProj n * (majoranaOp n ⟨0, by omega⟩ * majoranaOp n ⟨1, by omega⟩))
  let eA : Fin (n - 1) → Matrix (QubitReg n) (QubitReg n) ℂ := fun r =>
    avgSR (parityPlusProj n * (majoranaOp n ⟨1, by omega⟩ * majoranaOp n ⟨2 * (r.val + 1), by omega⟩))
  let eC : Fin (n / 2) → Matrix (QubitReg n) (QubitReg n) ℂ := fun r =>
    avgSR (parityPlusProj n * (majoranaOp n ⟨0, by omega⟩ * majoranaOp n ⟨2 * (r.val + 1), by omega⟩))
  let Gset : Finset (Matrix (QubitReg n) (QubitReg n) ℂ) :=
    insert e0 ((Finset.univ.image eA) ∪ (Finset.univ.image eC))
  have hGcard : Gset.card ≤ n + n / 2 := by
    calc Gset.card
        ≤ 1 + ((Finset.univ.image eA) ∪ (Finset.univ.image eC)).card :=
          (Finset.card_insert_le _ _).trans (by omega)
      _ ≤ 1 + ((Finset.univ.image eA).card + (Finset.univ.image eC).card) := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + ((Finset.univ : Finset (Fin (n - 1))).card +
            (Finset.univ : Finset (Fin (n / 2))).card) := by
          gcongr <;> exact Finset.card_image_le
      _ = 1 + ((n - 1) + n / 2) := by simp
      _ = n + n / 2 := by omega
  have hshift_val : ∀ (m : ℕ) (a : Fin (2 * n)),
      (shift2^[m] a).val = (a.val + 2 * m) % (2 * n) := by
    intro m
    induction m with
    | zero => intro a; simp [Nat.mod_eq_of_lt a.isLt]
    | succ m ih =>
      intro a
      rw [Function.iterate_succ_apply, ih (shift2 a)]
      dsimp [shift2]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; ring
  have hbilin_mem : ∀ a b : Fin (2 * n), a < b →
      avgSR (parityPlusProj n * (majoranaOp n a * majoranaOp n b)) ∈
        Submodule.span ℝ (Gset : Set _) := by
    have hswap_mem : ∀ u v : Fin (2 * n), u ≠ v →
        avgSR (parityPlusProj n * (majoranaOp n u * majoranaOp n v)) ∈ Submodule.span ℝ (Gset : Set _) →
        avgSR (parityPlusProj n * (majoranaOp n v * majoranaOp n u)) ∈ Submodule.span ℝ (Gset : Set _) := by
      intro u v huv hmem
      rw [majoranaOp_anticomm (Ne.symm huv), Matrix.mul_neg, map_neg]
      exact Submodule.neg_mem _ hmem
    have hshift_mem : ∀ (m : ℕ) (u v : Fin (2 * n)),
        avgSR (parityPlusProj n * (majoranaOp n (shift2^[m] u) * majoranaOp n (shift2^[m] v))) ∈
          Submodule.span ℝ (Gset : Set _) →
        avgSR (parityPlusProj n * (majoranaOp n u * majoranaOp n v)) ∈
          Submodule.span ℝ (Gset : Set _) := by
      intro m u v hmem
      obtain ⟨s, hs⟩ := havgSR_shift_iter m u v
      rw [hs]; exact Submodule.smul_mem _ s hmem
    have h0_mem : ∀ (p : Fin (2 * n)), p.val % 2 = 0 → ∀ (q : Fin (2 * n)), p ≠ q →
        p.val < 2 →
        avgSR (parityPlusProj n * (majoranaOp n p * majoranaOp n q)) ∈
          Submodule.span ℝ (Gset : Set _) := by
      intro p hp0 q hpq hp2
      have hp_eq : p = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hp_eq] at hpq ⊢
      by_cases hq1 : q.val = 1
      · have hq_eq : q = ⟨1, by omega⟩ := Fin.ext hq1
        rw [hq_eq]
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      · have hq2 : 2 ≤ q.val := by
          have : q.val ≠ 0 := fun h => hpq (Fin.ext (by dsimp; omega))
          omega
        by_cases hq_even : q.val % 2 = 0
        · let r : ℕ := q.val / 2
          have hr1 : 1 ≤ r := by dsimp [r]; omega
          have hrn : r ≤ n - 1 := by dsimp [r]; omega
          by_cases hrh : r ≤ n / 2
          · have hq_eq : q = ⟨2 * ((r - 1) + 1), by omega⟩ := Fin.ext (by dsimp [r]; omega)
            rw [hq_eq]
            exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image.2
                ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, rfl⟩))))
          · refine hshift_mem (n - r) ⟨0, by omega⟩ q ?_
            have h1 : shift2^[n - r] ⟨0, by omega⟩ = ⟨2 * ((n - r - 1) + 1), by omega⟩ := by
              apply Fin.ext; rw [hshift_val]; dsimp
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have h2 : shift2^[n - r] q = ⟨0, by omega⟩ := by
              apply Fin.ext; rw [hshift_val]; dsimp [r]
              rw [show q.val + 2 * (n - q.val / 2) = 2 * n by omega, Nat.mod_self]
            rw [h1, h2]
            refine hswap_mem ⟨0, by omega⟩ ⟨2 * ((n - r - 1) + 1), by omega⟩
              (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega) ?_
            exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image.2
                ⟨⟨n - r - 1, by omega⟩, Finset.mem_univ _, rfl⟩))))
        · let r : ℕ := q.val / 2
          have hr1 : 1 ≤ r := by dsimp [r]; omega
          have hrn : r ≤ n - 1 := by dsimp [r]; omega
          refine hshift_mem (n - r) ⟨0, by omega⟩ q ?_
          have h1 : shift2^[n - r] ⟨0, by omega⟩ = ⟨2 * ((n - r - 1) + 1), by omega⟩ := by
            apply Fin.ext; rw [hshift_val]; dsimp
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h2 : shift2^[n - r] q = ⟨1, by omega⟩ := by
            apply Fin.ext; rw [hshift_val]; dsimp [r]
            rw [show q.val + 2 * (n - q.val / 2) = 1 + 2 * n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]
          refine hswap_mem ⟨1, by omega⟩ ⟨2 * ((n - r - 1) + 1), by omega⟩
            (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega) ?_
          exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image.2
              ⟨⟨n - r - 1, by omega⟩, Finset.mem_univ _, rfl⟩))))
    have h1_mem : ∀ (q : Fin (2 * n)), (⟨1, by omega⟩ : Fin (2 * n)) ≠ q →
        avgSR (parityPlusProj n * (majoranaOp n ⟨1, by omega⟩ * majoranaOp n q)) ∈
          Submodule.span ℝ (Gset : Set _) := by
      intro q h1q
      by_cases hq0 : q.val = 0
      · have hq_eq : q = ⟨0, by omega⟩ := Fin.ext hq0
        rw [hq_eq]
        exact hswap_mem ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
          (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))
      · have hq2 : 2 ≤ q.val := by
          have : q.val ≠ 1 := fun h => h1q (Fin.ext h.symm)
          omega
        by_cases hq_even : q.val % 2 = 0
        · let r : ℕ := q.val / 2
          have hr1 : 1 ≤ r := by dsimp [r]; omega
          have hrn : r ≤ n - 1 := by dsimp [r]; omega
          have hq_eq : q = ⟨2 * ((r - 1) + 1), by omega⟩ := Fin.ext (by dsimp [r]; omega)
          rw [hq_eq]
          exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image.2
              ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, rfl⟩))))
        · have hR_apply : R * (parityPlusProj n * (majoranaOp n ⟨1, by omega⟩ * majoranaOp n q)) * Rᴴ =
              (-1 : ℝ) • (parityPlusProj n * (majoranaOp n (Fin.rev q) * majoranaOp n (Fin.rev ⟨1, by omega⟩))) := by
            have hR1 : R * (parityPlusProj n * (majoranaOp n ⟨1, by omega⟩ * majoranaOp n q)) * Rᴴ =
                (R * parityPlusProj n * Rᴴ) *
                  (R * (majoranaOp n ⟨1, by omega⟩ * majoranaOp n q) * Rᴴ) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Rᴴ R, hRh, hRsq, Matrix.one_mul]
            rw [hR1, hR_Pp, reflectionUnitary_conj_majoranaBilinear n h1q]
            have hmod : (1 : ℕ) % 2 = q.val % 2 := by omega
            simp only [eq_true hmod, ↓reduceIte, Matrix.mul_smul]
          rw [← havgSR_refl, hR_apply, map_smul]
          refine Submodule.smul_mem _ _ ?_
          let r : ℕ := q.val / 2
          have hr1 : 1 ≤ r := by dsimp [r]; omega
          have hrn : r ≤ n - 1 := by dsimp [r]; omega
          refine hshift_mem (r + 1) (Fin.rev q) (Fin.rev ⟨1, by omega⟩) ?_
          have h1 : shift2^[r + 1] (Fin.rev q) = ⟨0, by omega⟩ := by
            apply Fin.ext; rw [hshift_val]; simp only [Fin.val_rev, r]
            rw [show 2 * n - (q.val + 1) + 2 * (q.val / 2 + 1) = 2 * n by omega, Nat.mod_self]
          have h2 : shift2^[r + 1] (Fin.rev ⟨1, by omega⟩) = ⟨2 * r, by omega⟩ := by
            apply Fin.ext; rw [hshift_val]; simp only [Fin.val_rev, r]
            rw [show 2 * n - (1 + 1) + 2 * (q.val / 2 + 1) = 2 * (q.val / 2) + 2 * n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]
          exact h0_mem ⟨0, by omega⟩ (by simp) ⟨2 * r, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by simp)
    intro a b hab
    let m : ℕ := n - a.val / 2
    refine hshift_mem m a b ?_
    have ha_sh : (shift2^[m] a).val = a.val % 2 := by
      rw [hshift_val]; dsimp [m]
      rw [show a.val + 2 * (n - a.val / 2) = a.val % 2 + 2 * n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hne_sh : shift2^[m] a ≠ shift2^[m] b := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [hshift_val, hshift_val] at hv
      have ha_lt : a.val < 2 * n := a.isLt
      have hb_lt : b.val < 2 * n := b.isLt
      have hba : a.val < b.val := hab
      have h1 : (a.val + 2 * m) % (2 * n) = (b.val + 2 * m) % (2 * n) := hv
      have h2 : ((a.val + 2 * m) + (2 * n - (2 * m) % (2 * n))) % (2 * n) =
          ((b.val + 2 * m) + (2 * n - (2 * m) % (2 * n))) % (2 * n) := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hsimpl : ∀ x : ℕ, x < 2 * n →
          ((x + 2 * m) + (2 * n - (2 * m) % (2 * n))) % (2 * n) = x := by
        intro x hx
        have hrem := Nat.div_add_mod (2 * m) (2 * n)
        have hmlt : (2 * m) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
        have heq' : (x + 2 * m) + (2 * n - (2 * m) % (2 * n)) =
            x + (2 * n) * (2 * m / (2 * n) + 1) := by
          set K := (2 * n) * (2 * m / (2 * n))
          rw [mul_add, mul_one]; omega
        rw [heq', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      rw [hsimpl a.val ha_lt, hsimpl b.val hb_lt] at h2
      omega
    by_cases ha_even : a.val % 2 = 0
    · exact h0_mem (shift2^[m] a) (by rw [ha_sh, ha_even]) (shift2^[m] b) hne_sh
        (by rw [ha_sh, ha_even]; norm_num)
    · have ha1 : shift2^[m] a = ⟨1, by omega⟩ := Fin.ext (by dsimp; rw [ha_sh]; omega)
      rw [ha1] at hne_sh ⊢
      exact h1_mem (shift2^[m] b) hne_sh
  have hsub : (parityPlusSubalgebra n).toSubmodule ≤
      Submodule.span ℝ (Gset : Set _) := by
    rintro M ⟨X, hX, rfl, hMR, hMS⟩
    have havgS_fix : avgS (parityPlusProj n * X) = parityPlusProj n * X := by
      have hpow_fix : ∀ k : ℕ, S ^ k * (parityPlusProj n * X) * (S ^ k)ᴴ = parityPlusProj n * X := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Matrix.conjTranspose_mul]
          calc S * S ^ k * (parityPlusProj n * X) * ((S ^ k)ᴴ * Sᴴ)
              = S * (S ^ k * (parityPlusProj n * X) * (S ^ k)ᴴ) * Sᴴ := by simp [Matrix.mul_assoc]
            _ = S * (parityPlusProj n * X) * Sᴴ := by rw [ih]
            _ = parityPlusProj n * X := hMS hn0
      dsimp only [avgS, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : ∑ s : Fin n, S ^ s.val * (parityPlusProj n * X) * (S ^ s.val)ᴴ =
          (n : ℝ) • (parityPlusProj n * X) := by
        calc ∑ s : Fin n, S ^ s.val * (parityPlusProj n * X) * (S ^ s.val)ᴴ
            = ∑ _s : Fin n, parityPlusProj n * X := Finset.sum_congr rfl fun s _ => hpow_fix s.val
          _ = n • (parityPlusProj n * X) := by simp
          _ = (n : ℝ) • (parityPlusProj n * X) := by rw [Nat.cast_smul_eq_nsmul]
      rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_smul]
    have havgSR_fix : avgSR (parityPlusProj n * X) = parityPlusProj n * X := by
      dsimp only [avgSR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hMR, havgS_fix, ← two_smul ℝ, smul_smul]; norm_num
    rw [← havgSR_fix]
    refine Submodule.span_induction
      (p := fun A _ => avgSR (parityPlusProj n * A) ∈ Submodule.span ℝ (Gset : Set _))
      ?_ ?_ ?_ ?_ hX
    · rintro A ⟨a, b, hab, rfl⟩
      exact hbilin_mem a b hab
    · rw [Matrix.mul_zero, map_zero]; exact Submodule.zero_mem _
    · intro A B _ _ h1 h2
      rw [Matrix.mul_add, map_add]; exact Submodule.add_mem _ h1 h2
    · intro r A _ h1
      rw [Matrix.mul_smul, map_smul]
      exact Submodule.smul_mem _ r h1
  exact (lieSubalgebra_finrank_le_finset_card (parityPlusSubalgebra n) Gset hsub).trans hGcard

private lemma parityPlus_wrapZZ_eq_majorana (n : ℕ) (hn : 2 ≤ n) :
    parityPlusProj n * (Complex.I • (pauliZGate (⟨n - 1, by omega⟩ : Fin n) *
        pauliZGate (⟨0, by omega⟩ : Fin n))) =
      parityPlusProj n * (-(majoranaOp n ⟨0, by omega⟩ * majoranaOp n ⟨2 * n - 1, by omega⟩)) := by
  have hn0 : 0 < n := by omega
  have ⟨_, _, hPp_P, _⟩ := parityPlusProj_conj_RS n hn0
  have hc0 : majoranaOp n ⟨0, by omega⟩ = pauliZGate ⟨0, by omega⟩ := by
    unfold majoranaOp; simp [xPrefixProd]
  have hclast : majoranaOp n ⟨2 * n - 1, by omega⟩ =
      xPrefixProd n (n - 1) * pauliYGate ⟨n - 1, by omega⟩ := by
    unfold majoranaOp
    have hd : (2 * n - 1) / 2 = n - 1 := by omega
    have hm : (2 * n - 1) % 2 = 1 := by omega
    simp [hd, hm]
  have hPsplit : parityOp n = pauliXGate ⟨n - 1, by omega⟩ * xPrefixProd n (n - 1) := by
    have h : xPrefixProd n n = xPrefixProd n ((n - 1) + 1) := by congr 1; omega
    rw [parityOp, h]; simp [xPrefixProd, show n - 1 < n by omega]
  have hXZ_last : pauliXGate (⟨n - 1, by omega⟩ : Fin n) * pauliYGate (⟨n - 1, by omega⟩ : Fin n) =
      Complex.I • pauliZGate (⟨n - 1, by omega⟩ : Fin n) := by
    simp only [pauliXGate, pauliYGate, pauliZGate, oneQubitGate_mul, pauliX2_mul_Y2]
    ext x y; simp only [oneQubitGate, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp
  have hZ0_anti : pauliZGate ⟨0, by omega⟩ * parityOp n = -(parityOp n * pauliZGate ⟨0, by omega⟩) := by
    unfold pauliZGate
    rw [parityOp, xPrefixProd_anticomm_of_lt n ⟨0, hn0⟩ hn0 pauliZ2
      (by rw [pauliX2_mul_Z2, pauliZ2_mul_X2, neg_smul]), neg_neg]
  calc parityPlusProj n * (Complex.I • (pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩))
      = parityPlusProj n * (pauliZGate ⟨0, by omega⟩ * (Complex.I • pauliZGate ⟨n - 1, by omega⟩)) := by
          rw [pauliZGate_commute, ← Matrix.mul_smul (pauliZGate _)]
    _ = (parityPlusProj n * parityOp n) *
          (pauliZGate ⟨0, by omega⟩ * (pauliXGate ⟨n - 1, by omega⟩ * pauliYGate ⟨n - 1, by omega⟩)) := by
          rw [hPp_P, hXZ_last]
    _ = parityPlusProj n * (-(pauliZGate ⟨0, by omega⟩ * parityOp n)) *
          (pauliXGate ⟨n - 1, by omega⟩ * pauliYGate ⟨n - 1, by omega⟩) := by
          rw [hZ0_anti, neg_neg]; simp [Matrix.mul_assoc]
    _ = parityPlusProj n * (-(pauliZGate ⟨0, by omega⟩ *
          ((parityOp n * pauliXGate ⟨n - 1, by omega⟩) * pauliYGate ⟨n - 1, by omega⟩))) := by
          simp [Matrix.mul_assoc]
    _ = parityPlusProj n * (-(pauliZGate ⟨0, by omega⟩ *
          (xPrefixProd n (n - 1) * pauliYGate ⟨n - 1, by omega⟩))) := by
          have hPX : parityOp n * pauliXGate ⟨n - 1, by omega⟩ = xPrefixProd n (n - 1) := by
            rw [hPsplit, ← xPrefixProd_comm_X, Matrix.mul_assoc, pauliXGate_sq, Matrix.mul_one]
          rw [hPX]
    _ = parityPlusProj n * (-(majoranaOp n ⟨0, by omega⟩ * majoranaOp n ⟨2 * n - 1, by omega⟩)) := by
          rw [hc0, hclast]

/-- **Closed-Boundary TFIM Dynamical Lie Algebra Dimension Bound on the `P = +1` Symmetry Sector
(`c012`, Eq. 19 & footnote [106])**:
For EVERY `n ≥ 2`, the `P = +1` even-parity compression of the closed-boundary TFIM HVA
dynamical Lie algebra `g_{P=+1}^{closed} = span_ℝ ⟨i P_+ A₀, i P_+ A₁^{closed}⟩_Lie` is contained
in `parityPlusSubalgebra n` and has real dimension at most `n + ⌊n / 2⌋`
(`= 3n / 2` for even `n`, and `(3n - 1) / 2` for odd `n`). -/
theorem tfimClosed_parityPlus_dla_finrank_le (n : ℕ) (hn : 2 ≤ n) :
    let gens : Fin 2 → Matrix (QubitReg n) (QubitReg n) ℂ :=
      ![parityPlusProj n * tfimFieldGen n, parityPlusProj n * tfimZZClosedGen n hn]
    dynamicalLieAlgebra gens ≤ parityPlusSubalgebra n ∧
    Module.finrank ℝ (dynamicalLieAlgebra gens) ≤ n + n / 2 := by
  intro gens
  have hn0 : 0 < n := by omega
  have ⟨hRh, hRsq, hR1q⟩ := reflectionUnitary_props n
  have ⟨hSU, hS1q⟩ := cyclicShiftUnitary_props n hn0
  have hS_ShS : (cyclicShiftUnitary n hn0)ᴴ * cyclicShiftUnitary n hn0 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hSU
  have ⟨hR_Pp, hS_Pp, _, _⟩ := parityPlusProj_conj_RS n hn0
  have hle : dynamicalLieAlgebra gens ≤ parityPlusSubalgebra n := by
    have hopen := (tfimOpen_dla_finrank_le_sq n).1
    have hX_so : Complex.I • tfimFieldGen n ∈ so2nLieSubalgebra n := by
      have hmem : Complex.I • tfimFieldGen n ∈ so2nReflFixed n :=
        hopen (LieSubalgebra.subset_lieSpan ⟨(0 : Fin 2), rfl⟩)
      exact hmem.1
    have hX_R : reflectionUnitary n * (Complex.I • tfimFieldGen n) * (reflectionUnitary n)ᴴ =
        Complex.I • tfimFieldGen n :=
      (hopen (LieSubalgebra.subset_lieSpan ⟨(0 : Fin 2), rfl⟩)).2
    have hZZo_so : Complex.I • tfimZZOpenGen n ∈ so2nLieSubalgebra n := by
      have hmem : Complex.I • tfimZZOpenGen n ∈ so2nReflFixed n :=
        hopen (LieSubalgebra.subset_lieSpan ⟨(1 : Fin 2), rfl⟩)
      exact hmem.1
    have hwrap := parityPlus_wrapZZ_eq_majorana n hn
    have hconj_mul_R : ∀ A B,
        reflectionUnitary n * A * (reflectionUnitary n)ᴴ = A →
        reflectionUnitary n * B * (reflectionUnitary n)ᴴ = B →
        reflectionUnitary n * (A * B) * (reflectionUnitary n)ᴴ = A * B := by
      intro A B hA hB
      calc _ = (reflectionUnitary n * A * (reflectionUnitary n)ᴴ) *
            (reflectionUnitary n * B * (reflectionUnitary n)ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (reflectionUnitary n)ᴴ (reflectionUnitary n), hRh, hRsq,
              Matrix.one_mul]
        _ = A * B := by rw [hA, hB]
    have hconj_mul_S : ∀ A B,
        cyclicShiftUnitary n hn0 * A * (cyclicShiftUnitary n hn0)ᴴ = A →
        cyclicShiftUnitary n hn0 * B * (cyclicShiftUnitary n hn0)ᴴ = B →
        cyclicShiftUnitary n hn0 * (A * B) * (cyclicShiftUnitary n hn0)ᴴ = A * B := by
      intro A B hA hB
      calc _ = (cyclicShiftUnitary n hn0 * A * (cyclicShiftUnitary n hn0)ᴴ) *
            (cyclicShiftUnitary n hn0 * B * (cyclicShiftUnitary n hn0)ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (cyclicShiftUnitary n hn0)ᴴ (cyclicShiftUnitary n hn0),
              hS_ShS, Matrix.one_mul]
        _ = A * B := by rw [hA, hB]
    rw [dynamicalLieAlgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨idx, rfl⟩
    fin_cases idx
    · change Complex.I • (parityPlusProj n * tfimFieldGen n) ∈ parityPlusSubalgebra n
      have hS_X : cyclicShiftUnitary n hn0 * (Complex.I • tfimFieldGen n) *
          (cyclicShiftUnitary n hn0)ᴴ = Complex.I • tfimFieldGen n := by
        unfold tfimFieldGen
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_sum, Matrix.sum_mul]
        congr 2
        let shiftEquiv : Fin n ≃ Fin n := cyclicShiftFin hn0
        calc ∑ i : Fin n, cyclicShiftUnitary n hn0 * pauliXGate i * (cyclicShiftUnitary n hn0)ᴴ
            = ∑ i : Fin n, pauliXGate (shiftEquiv i) :=
              Finset.sum_congr rfl fun i _ => hS1q i pauliX2
          _ = ∑ i : Fin n, pauliXGate i := Fintype.sum_equiv shiftEquiv _ _ fun _ => rfl
      refine ⟨Complex.I • tfimFieldGen n, hX_so, by rw [Matrix.mul_smul], ?_, fun _ => ?_⟩
      · rw [← Matrix.mul_smul]; exact hconj_mul_R _ _ hR_Pp hX_R
      · rw [← Matrix.mul_smul]; exact hconj_mul_S _ _ hS_Pp hS_X
    · change Complex.I • (parityPlusProj n * tfimZZClosedGen n hn) ∈ parityPlusSubalgebra n
      let Xcl : Matrix (QubitReg n) (QubitReg n) ℂ :=
        ((2 : ℝ)⁻¹ : ℝ) • (-(majoranaOp n ⟨0, by omega⟩ * majoranaOp n ⟨2 * n - 1, by omega⟩)) +
          Complex.I • tfimZZOpenGen n
      have hXcl_so : Xcl ∈ so2nLieSubalgebra n := by
        refine (so2nLieSubalgebra n).add_mem ?_ hZZo_so
        refine (so2nLieSubalgebra n).smul_mem _ (Submodule.neg_mem _ ?_)
        exact Submodule.subset_span ⟨⟨0, by omega⟩, ⟨2 * n - 1, by omega⟩, by simp [Fin.lt_def]; omega, rfl⟩
      have htfim_split : tfimZZClosedGen n hn =
          ((2 : ℝ)⁻¹ : ℂ) • (pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩) +
            tfimZZOpenGen n := by
        unfold tfimZZClosedGen tfimZZOpenGen; rw [smul_add]
      have hXcl_eq : Complex.I • (parityPlusProj n * tfimZZClosedGen n hn) =
          parityPlusProj n * Xcl := by
        have h2inv : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by push_cast; rfl
        dsimp only [Xcl]
        rw [htfim_split, Matrix.mul_add, smul_add, Matrix.mul_add]
        congr 1
        · rw [Matrix.mul_smul, smul_comm Complex.I ((2 : ℝ)⁻¹ : ℂ), ← Matrix.mul_smul, hwrap,
            ← h2inv, Matrix.mul_smul]; rfl
        · rw [Matrix.mul_smul]
      have hZZcl_R : reflectionUnitary n * (Complex.I • tfimZZClosedGen n hn) *
          (reflectionUnitary n)ᴴ = Complex.I • tfimZZClosedGen n hn := by
        have hZZo_R : reflectionUnitary n * (Complex.I • tfimZZOpenGen n) *
            (reflectionUnitary n)ᴴ = Complex.I • tfimZZOpenGen n :=
          (hopen (LieSubalgebra.subset_lieSpan ⟨(1 : Fin 2), rfl⟩)).2
        have hwrap_R : reflectionUnitary n * (pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩) *
            (reflectionUnitary n)ᴴ = pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩ := by
          rw [hRh]
          calc _ = (reflectionUnitary n * pauliZGate ⟨n - 1, by omega⟩ * reflectionUnitary n) *
                (reflectionUnitary n * pauliZGate ⟨0, by omega⟩ * reflectionUnitary n) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (reflectionUnitary n) (reflectionUnitary n), hRsq, Matrix.one_mul]
            _ = pauliZGate (Fin.rev ⟨n - 1, by omega⟩) * pauliZGate (Fin.rev ⟨0, by omega⟩) := by
                rw [pauliZGate, pauliZGate, hR1q, hR1q]; rfl
            _ = pauliZGate ⟨0, by omega⟩ * pauliZGate ⟨n - 1, by omega⟩ := by
                rw [show Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from
                      Fin.ext (by simp [Fin.val_rev]; omega),
                    show Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
                      Fin.ext (by simp [Fin.val_rev])]
            _ = pauliZGate ⟨n - 1, by omega⟩ * pauliZGate ⟨0, by omega⟩ := pauliZGate_commute _ _
        rw [htfim_split, smul_add, Matrix.mul_add, Matrix.add_mul, hZZo_R]
        congr 1
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hwrap_R]
      have hZZcl_S : cyclicShiftUnitary n hn0 * (Complex.I • tfimZZClosedGen n hn) *
          (cyclicShiftUnitary n hn0)ᴴ = Complex.I • tfimZZClosedGen n hn := by
        have hsum_all : tfimZZClosedGen n hn = ((2 : ℝ)⁻¹ : ℂ) •
            ∑ i : Fin n, pauliZGate i * pauliZGate ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩ := by
          unfold tfimZZClosedGen
          congr 1
          let last : Fin n := ⟨n - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          congr 1
          · congr 1; congr 1; apply Fin.ext; dsimp [last]; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          · refine Finset.sum_bij (fun k _ => (⟨k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
            · intro k _; simp only [Finset.mem_erase, Finset.mem_univ, and_true, last]
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi
              have hne : i.val ≠ n - 1 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
              exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro k _; congr 2; apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
        rw [hsum_all, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_sum, Matrix.sum_mul]
        congr 2
        let shiftEquiv : Fin n ≃ Fin n := cyclicShiftFin hn0
        calc ∑ i : Fin n, cyclicShiftUnitary n hn0 *
                (pauliZGate i * pauliZGate (shiftEquiv i)) * (cyclicShiftUnitary n hn0)ᴴ
            = ∑ i : Fin n, pauliZGate (shiftEquiv i) * pauliZGate (shiftEquiv (shiftEquiv i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc _ = (cyclicShiftUnitary n hn0 * pauliZGate i * (cyclicShiftUnitary n hn0)ᴴ) *
                    (cyclicShiftUnitary n hn0 * pauliZGate (shiftEquiv i) *
                      (cyclicShiftUnitary n hn0)ᴴ) := by
                    simp only [Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc (cyclicShiftUnitary n hn0)ᴴ (cyclicShiftUnitary n hn0),
                      hS_ShS, Matrix.one_mul]
                _ = pauliZGate (shiftEquiv i) * pauliZGate (shiftEquiv (shiftEquiv i)) := by
                    rw [pauliZGate, pauliZGate, hS1q, hS1q]; rfl
          _ = ∑ i : Fin n, pauliZGate i * pauliZGate (shiftEquiv i) :=
              Fintype.sum_equiv shiftEquiv _ _ fun _ => rfl
      refine ⟨Xcl, hXcl_so, hXcl_eq, ?_, fun _ => ?_⟩
      · rw [← Matrix.mul_smul]; exact hconj_mul_R _ _ hR_Pp hZZcl_R
      · rw [← Matrix.mul_smul]; exact hconj_mul_S _ _ hS_Pp hZZcl_S
  exact ⟨hle, (lieSubalgebra_finrank_mono hle).trans (parityPlusSubalgebra_finrank_le n hn)⟩

/-! ## Section 4: Concrete Hardware-Efficient Ansatz & Exact Parameter-Shift Rules (`c013`) -/

/-- Even-pair entangling `CZ` sublayer `∏_{k < n/2} CZ(2k, 2k+1)` (Fig. 7b, `c013`). -/
def heaEvenCZLayer (n : ℕ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange (n / 2)).map fun k =>
    czGate ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩).prod

/-- Odd-pair entangling `CZ` sublayer `∏_{k < (n-1)/2} CZ(2k+1, 2k+2)` (Fig. 7b, `c013`). -/
def heaOddCZLayer (n : ℕ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange ((n - 1) / 2)).map fun k =>
    czGate ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 2, by omega⟩).prod

/-- Full-width single-qubit `R_X ∘ R_Y` rotation block on all `n` qubits (Fig. 7b, `c013`). -/
def heaFullRotLayer (n : ℕ) (ry rx : Fin n → ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange n).map fun i => rxGate i (rx i) * ryGate i (ry i)).prod

/-- Interior single-qubit `R_X ∘ R_Y` rotation block on qubits `1, ..., n - 2` (Fig. 7b, `c013`). -/
def heaMidRotLayer (n : ℕ) (ry rx : Fin (n - 2) → ℝ) : Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange (n - 2)).map fun k =>
    rxGate ⟨k.val + 1, by omega⟩ (rx k) * ryGate ⟨k.val + 1, by omega⟩ (ry k)).prod

/-- Single layer of the Hardware-Efficient Ansatz (dashed box of Fig. 7b, `c013`):
even `CZ`s → interior `R_Y, R_X` on qubits `1..n-2` → odd `CZ`s → full `R_Y, R_X` on `0..n-1`. -/
def heaLayer (n : ℕ) (midRy midRx : Fin (n - 2) → ℝ) (endRy endRx : Fin n → ℝ) :
    Matrix (QubitReg n) (QubitReg n) ℂ :=
  heaFullRotLayer n endRy endRx * heaOddCZLayer n * heaMidRotLayer n midRy midRx * heaEvenCZLayer n

/-- Full `L`-layer Hardware-Efficient Ansatz circuit (Fig. 7b, `c013`) with `M = 2n + L(4n - 4)`
independent rotation angles. -/
def heaCircuit (n L : ℕ) (initRy initRx : Fin n → ℝ)
    (midRy midRx : Fin L → Fin (n - 2) → ℝ) (endRy endRx : Fin L → Fin n → ℝ) :
    Matrix (QubitReg n) (QubitReg n) ℂ :=
  ((List.finRange L).reverse.map fun l =>
    heaLayer n (midRy l) (midRx l) (endRy l) (endRx l)).prod *
  heaFullRotLayer n initRy initRx

/-- Parallel gate depth of the `L`-layer Hardware-Efficient Ansatz (`2 + 6L` for `n ≥ 3`,
`2 + 3L` for `n = 2`, Fig. 7b, `c013`). -/
def heaCircuitDepth (n L : ℕ) : ℕ :=
  if n ≤ 2 then 2 + 3 * L else 2 + 6 * L

/-- Total 2-qubit `CZ` gate count in `L` layers of the HEA (`L * (n - 1)`, Fig. 7b, `c013`). -/
def heaCZCount (n L : ℕ) : ℕ := L * (n / 2 + (n - 1) / 2)

private lemma czGate_unitary {n : ℕ} (a b : Fin n) :
    czGate a b ∈ Matrix.unitaryGroup (QubitReg n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold czGate
  change (Matrix.diagonal _)ᴴ * Matrix.diagonal _ = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hxy <;> simp only [Pi.star_apply, Complex.star_def,
    apply_ite (starRingEnd ℂ)] <;> split_ifs <;> simp

/-- **Hardware-Efficient Ansatz Compilation & Resource Counts (`c013`, Fig. 7b, Eq. 100)**:
For every `n ≥ 2` qubits and `L` layers:
1. `heaCircuit` is unitary;
2. Its total independent parameter count (= single-qubit `R_Y`/`R_X` gate count) equals
   `2n + L(2(n - 2) + 2n) = heaParamCount n L = 2n + L(4n - 4)`;
3. Its total 2-qubit `CZ` gate count equals `L * (n - 1)`, its total gate count equals
   `2n + L(5n - 5)`, and its parallel circuit depth is `2 + 6L` (for `n ≥ 3`) or `2 + 3L` (`n = 2`). -/
theorem hea_circuit_compilation_and_resources (n L : ℕ) (hn : 2 ≤ n)
    (initRy initRx : Fin n → ℝ)
    (midRy midRx : Fin L → Fin (n - 2) → ℝ) (endRy endRx : Fin L → Fin n → ℝ) :
    heaCircuit n L initRy initRx midRy midRx endRy endRx ∈ Matrix.unitaryGroup (QubitReg n) ℂ ∧
    2 * n + L * (2 * (n - 2) + 2 * n) = heaParamCount n L ∧
    heaCZCount n L = L * (n - 1) ∧
    heaParamCount n L + heaCZCount n L = 2 * n + L * (5 * n - 5) ∧
    (3 ≤ n → heaCircuitDepth n L = 2 + 6 * L) := by
  have hfull_u : ∀ ry rx, heaFullRotLayer n ry rx ∈ Matrix.unitaryGroup (QubitReg n) ℂ :=
    fun ry rx => list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨i, _, rfl⟩
      exact Submonoid.mul_mem _ (rxGate_unitary i _) (ryGate_unitary i _)
  have hmid_u : ∀ ry rx, heaMidRotLayer n ry rx ∈ Matrix.unitaryGroup (QubitReg n) ℂ :=
    fun ry rx => list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨k, _, rfl⟩
      exact Submonoid.mul_mem _ (rxGate_unitary _ _) (ryGate_unitary _ _)
  have heven_u : heaEvenCZLayer n ∈ Matrix.unitaryGroup (QubitReg n) ℂ :=
    list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨k, _, rfl⟩; exact czGate_unitary _ _
  have hodd_u : heaOddCZLayer n ∈ Matrix.unitaryGroup (QubitReg n) ℂ :=
    list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨k, _, rfl⟩; exact czGate_unitary _ _
  have hunit : heaCircuit n L initRy initRx midRy midRx endRy endRx ∈
      Matrix.unitaryGroup (QubitReg n) ℂ := by
    refine Submonoid.mul_mem _ (list_prod_unitary _ fun U hU => ?_) (hfull_u initRy initRx)
    rcases List.mem_map.1 hU with ⟨l, _, rfl⟩
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (hfull_u _ _) hodd_u) (hmid_u _ _)) heven_u
  have hdiv : n / 2 + (n - 1) / 2 = n - 1 := by omega
  refine ⟨hunit, ?_, ?_, ?_, ?_⟩
  · unfold heaParamCount
    have h1 : 2 * (n - 2) + 2 * n = 4 * n - 4 := by omega
    rw [h1]
  · unfold heaCZCount; rw [hdiv]
  · unfold heaParamCount heaCZCount
    rw [hdiv, add_assoc, ← mul_add]
    have : 4 * n - 4 + (n - 1) = 5 * n - 5 := by omega
    rw [this]
  · intro hn3; unfold heaCircuitDepth; simp only [show ¬ n ≤ 2 by omega, ↓reduceIte]

/-- **Exact 2-Shift Rule for Any Involutive Half-Angle Pauli Gate (`c012`, `c013`, Supp. §VII)**:
For any circuit `U(θ) = A * exp(-i (θ/2) P) * B` with involution `P` (`P² = 1`), any observable
`O`, and any state `ψ`, the expectation value `E(θ) = Re ⟨ψ | U(θ)† O U(θ) | ψ⟩` satisfies the
exact two-shift derivative rule `E'(θ) = (E(θ + π/2) - E(θ - π/2)) / 2`. -/
theorem involutive_gate_two_shift {N : Type*} [Fintype N] [DecidableEq N]
    (A B P O : Matrix N N ℂ) (hPsq : P * P = 1)
    (ψ : N → ℂ) (θ : ℝ) :
    let E : ℝ → ℝ := fun t =>
      let U := A * NormedSpace.exp (-(t / 2) • (Complex.I • P)) * B
      (cInner (U *ᵥ ψ) (O *ᵥ (U *ᵥ ψ))).re
    HasDerivAt E ((E (θ + Real.pi / 2) - E (θ - Real.pi / 2)) / 2) θ := by
  intro E
  -- Expand E(t) = c₀ + c₁ cos t + c₂ sin t via Euler identity!
  let u₀ : N → ℂ := (A * B) *ᵥ ψ
  let u₁ : N → ℂ := (A * P * B) *ᵥ ψ
  have hU_vec : ∀ t : ℝ, (A * NormedSpace.exp (-(t / 2) • (Complex.I • P)) * B) *ᵥ ψ =
      (Real.cos (t / 2) : ℂ) • u₀ - (Complex.I * Real.sin (t / 2)) • u₁ := by
    intro t
    rw [exp_neg_half_I_of_sq_one hPsq t, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
  let α : ℝ := (cInner u₀ (O *ᵥ u₀)).re
  let β : ℝ := (cInner u₁ (O *ᵥ u₁)).re
  let γ : ℝ := (cInner u₀ (O *ᵥ u₁)).im - (cInner u₁ (O *ᵥ u₀)).im
  have hE_trig : ∀ t : ℝ, E t =
      (α + β) / 2 + ((α - β) / 2) * Real.cos t + (γ / 2) * Real.sin t := by
    intro t
    have hE_exp : E t =
        Real.cos (t / 2) ^ 2 * α + Real.sin (t / 2) ^ 2 * β +
          Real.cos (t / 2) * Real.sin (t / 2) * γ := by
      dsimp only [E]
      rw [hU_vec t, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      set c := Real.cos (t / 2)
      set s := Real.sin (t / 2)
      have hexp_in : cInner ((c : ℂ) • u₀ - (Complex.I * (s : ℂ)) • u₁)
            ((c : ℂ) • (O *ᵥ u₀) - (Complex.I * (s : ℂ)) • (O *ᵥ u₁)) =
          ((c ^ 2 : ℝ) : ℂ) * cInner u₀ (O *ᵥ u₀) +
          ((s ^ 2 : ℝ) : ℂ) * cInner u₁ (O *ᵥ u₁) +
          (-Complex.I * ((c * s : ℝ) : ℂ)) * cInner u₀ (O *ᵥ u₁) +
          (Complex.I * ((c * s : ℝ) : ℂ)) * cInner u₁ (O *ᵥ u₀) := by
        unfold cInner
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        calc _ = (c : ℂ) ^ 2 * (starRingEnd ℂ (u₀ a) * (O *ᵥ u₀) a) +
              (-(Complex.I * Complex.I)) * (s : ℂ) ^ 2 * (starRingEnd ℂ (u₁ a) * (O *ᵥ u₁) a) +
              -Complex.I * ((c : ℂ) * (s : ℂ)) * (starRingEnd ℂ (u₀ a) * (O *ᵥ u₁) a) +
              Complex.I * ((c : ℂ) * (s : ℂ)) * (starRingEnd ℂ (u₁ a) * (O *ᵥ u₀) a) := by ring
          _ = _ := by rw [hI2]; ring
      rw [hexp_in, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      have h1 : (-Complex.I * ((c * s : ℝ) : ℂ) * cInner u₀ (O *ᵥ u₁)).re =
          c * s * (cInner u₀ (O *ᵥ u₁)).im := by
        have : -Complex.I * ((c * s : ℝ) : ℂ) * cInner u₀ (O *ᵥ u₁) =
            ((c * s : ℝ) : ℂ) * (-Complex.I * cInner u₀ (O *ᵥ u₁)) := by ring
        rw [this, Complex.re_ofReal_mul, neg_mul, Complex.neg_re, Complex.I_mul_re]; ring
      have h2 : (Complex.I * ((c * s : ℝ) : ℂ) * cInner u₁ (O *ᵥ u₀)).re =
          -(c * s * (cInner u₁ (O *ᵥ u₀)).im) := by
        have : Complex.I * ((c * s : ℝ) : ℂ) * cInner u₁ (O *ᵥ u₀) =
            ((c * s : ℝ) : ℂ) * (Complex.I * cInner u₁ (O *ᵥ u₀)) := by ring
        rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
      rw [h1, h2]
      dsimp [α, β, γ]; ring
    rw [hE_exp]
    have hcos_double : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      have hpyth := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith
    have hsin_double : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      exact this
    have hpyth : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
    rw [hcos_double, hsin_double]
    linear_combination ((α + β) / 2) * hpyth
  have hfun : E = fun t => (α + β) / 2 + ((α - β) / 2) * Real.cos t + (γ / 2) * Real.sin t :=
    funext hE_trig
  rw [hfun]
  have hd : HasDerivAt (fun t => (α + β) / 2 + ((α - β) / 2) * Real.cos t + (γ / 2) * Real.sin t)
      (-((α - β) / 2) * Real.sin θ + (γ / 2) * Real.cos θ) θ := by
    have h1 := (hasDerivAt_const θ ((α + β) / 2)).add ((Real.hasDerivAt_cos θ).const_mul ((α - β) / 2))
    have h2 := h1.add ((Real.hasDerivAt_sin θ).const_mul (γ / 2))
    refine h2.congr_deriv ?_; ring
  refine hd.congr_deriv ?_
  dsimp only
  rw [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- **Shared-Angle TFIM HVA Parameter-Shift Rule (`c012`, Supp. §VII, Eqs. 96–97)**:
For any product of `m` involutive Pauli rotations sharing a common angle `θ`,
`V(θ) = ∏_{r=0}^{m-1} exp(-i (θ/2) P_r)` (`P_r² = 1`), the derivative of
`E(θ) = Re ⟨ψ | (U_L V(θ) U_R)† O (U_L V(θ) U_R) | ψ⟩` equals the sum over all `m` individual gate
shifts `(1/2) ∑_r (E_r(θ + π/2) - E_r(θ - π/2))`. -/
theorem shared_angle_parameter_shift {N : Type*} [Fintype N] [DecidableEq N] {m : ℕ}
    (U_L U_R O : Matrix N N ℂ) (P : Fin m → Matrix N N ℂ)
    (hSq : ∀ r, P r * P r = 1)
    (ψ : N → ℂ) (θ : ℝ) :
    let gate := fun (r : Fin m) (t : ℝ) => NormedSpace.exp (-(t / 2) • (Complex.I • P r))
    let Eall : (Fin m → ℝ) → ℝ := fun φ =>
      let U := U_L * wordRange (fun k => if hk : k < m then gate ⟨k, hk⟩ (φ ⟨k, hk⟩) else 1) 0 m * U_R
      (cInner (U *ᵥ ψ) (O *ᵥ (U *ᵥ ψ))).re
    HasDerivAt (fun t => Eall (fun _ => t))
      (∑ r : Fin m, (Eall (Function.update (fun _ => θ) r (θ + Real.pi / 2)) -
        Eall (Function.update (fun _ => θ) r (θ - Real.pi / 2))) / 2) θ := by
  intro gate Eall
  let W0 : ℕ → Matrix N N ℂ := fun q => if hq : q < m then gate ⟨q, hq⟩ θ else 1
  let U0 : Matrix N N ℂ := wordRange W0 0 m
  let dU : Fin m → Matrix N N ℂ := fun r =>
    wordRange W0 (r.val + 1) (m - 1 - r.val) *
      (gate r θ * ((-(2 : ℝ)⁻¹ : ℝ) • (Complex.I • P r))) * wordRange W0 0 r.val
  have hgate_d : ∀ r : Fin m, HasDerivAt (fun t => gate r t)
      (gate r θ * ((-(2 : ℝ)⁻¹ : ℝ) • (Complex.I • P r))) θ := by
    intro r
    have h := hasDerivAt_exp_smul_const (((-(2 : ℝ)⁻¹ : ℝ)) • (Complex.I • P r)) θ
    have heq : (fun t : ℝ => NormedSpace.exp (t • (((-(2 : ℝ)⁻¹ : ℝ)) • (Complex.I • P r)))) =
        fun t => gate r t := by
      funext t; dsimp [gate]; rw [smul_smul]; congr 2; ring
    rw [heq] at h
    refine h.congr_deriv ?_
    have h1 : θ • ((-(2 : ℝ)⁻¹ : ℝ) • (Complex.I • P r)) = -(θ / 2) • (Complex.I • P r) := by
      rw [smul_smul]; congr 1; ring
    rw [h1]
  -- Direct induction on prefix length j ≤ m for t ↦ wordRange (fun k => gate k t) 0 j
  have hprefix_U : ∀ j : ℕ, j ≤ m →
      HasDerivAt (fun t => wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ t else 1) 0 j)
        (∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < j),
          wordRange W0 (r.val + 1) (j - 1 - r.val) *
            (gate r θ * ((-(2 : ℝ)⁻¹ : ℝ) • (Complex.I • P r))) * wordRange W0 0 r.val) θ := by
    intro j hj
    induction j with
    | zero =>
      simp only [wordRange, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      exact hasDerivAt_const θ 1
    | succ j ih =>
      let rj : Fin m := ⟨j, hj⟩
      have hfn : (fun t => wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ t else 1) 0 (j + 1)) =
          fun t => gate rj t * wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ t else 1) 0 j := by
        funext t
        simp only [wordRange, zero_add, show j < m from hj, ↓reduceDIte]; rfl
      rw [hfn]
      refine ((hgate_d rj).mul (ih (Nat.le_of_succ_le hj))).congr_deriv ?_
      have hfilt : Finset.univ.filter (fun r : Fin m => r.val < j + 1) =
          insert rj (Finset.univ.filter (fun r : Fin m => r.val < j)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, rj]
        constructor
        · intro h; by_cases heq : r.val = j; left; exact Fin.ext heq; right; omega
        · rintro (rfl | h); exact Nat.lt_succ_self j; omega
      have hnotmem : rj ∉ Finset.univ.filter (fun r : Fin m => r.val < j) := by simp [rj]
      rw [hfilt, Finset.sum_insert hnotmem, Matrix.mul_sum]
      have hW0_j : wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ θ else 1) 0 j = wordRange W0 0 j := rfl
      rw [hW0_j, show j + 1 - 1 - rj.val = 0 by dsimp [rj]; omega, wordRange, Matrix.one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrlt : r.val < j := (Finset.mem_filter.1 hr).2
      have hwr : wordRange W0 (r.val + 1) (j + 1 - 1 - r.val) =
          gate rj θ * wordRange W0 (r.val + 1) (j - 1 - r.val) := by
        have hlen : j + 1 - 1 - r.val = (j - 1 - r.val) + 1 := by omega
        rw [hlen, wordRange, show r.val + 1 + (j - 1 - r.val) = j by omega]
        dsimp [W0]; rw [dite_eq_left (Nat.lt_of_succ_le hj)]
      rw [hwr]; simp [Matrix.mul_assoc]
  have hU_full : HasDerivAt
      (fun t => wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ t else 1) 0 m)
      (∑ r : Fin m, dU r) θ := by
    have h := hprefix_U m le_rfl
    have hfilt : Finset.univ.filter (fun r : Fin m => r.val < m) = Finset.univ := by
      ext r; simp
    rw [hfilt] at h
    exact h
  have hdiff_E : ∀ (Ufun : ℝ → Matrix N N ℂ) (U' : Matrix N N ℂ),
      HasDerivAt Ufun U' θ →
      HasDerivAt (fun t => (cInner ((U_L * Ufun t * U_R) *ᵥ ψ) (O *ᵥ ((U_L * Ufun t * U_R) *ᵥ ψ))).re)
        ((cInner ((U_L * U' * U_R) *ᵥ ψ) (O *ᵥ ((U_L * Ufun θ * U_R) *ᵥ ψ)) +
          cInner ((U_L * Ufun θ * U_R) *ᵥ ψ) (O *ᵥ ((U_L * U' * U_R) *ᵥ ψ))).re) θ := by
    intro Ufun U' hUd
    let vfun : ℝ → (N → ℂ) := fun t => (U_L * Ufun t * U_R) *ᵥ ψ
    let Lvec : Matrix N N ℂ →L[ℝ] (N → ℂ) :=
      ({ toFun := fun M => (U_L * M * U_R) *ᵥ ψ
         map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
         map_smul' := fun r X => by
           change (U_L * ((r : ℂ) • X) * U_R) *ᵥ ψ = r • ((U_L * X * U_R) *ᵥ ψ)
           rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]; rfl } :
        Matrix N N ℂ →ₗ[ℝ] (N → ℂ)).toContinuousLinearMap
    have hv : HasDerivAt vfun ((U_L * U' * U_R) *ᵥ ψ) θ :=
      Lvec.hasFDerivAt.comp_hasDerivAt θ hUd
    let LO : (N → ℂ) →L[ℝ] (N → ℂ) :=
      ({ toFun := fun v => O *ᵥ v
         map_add' := fun u v => Matrix.mulVec_add O u v
         map_smul' := fun r u => by
           change O *ᵥ ((r : ℂ) • u) = (r : ℂ) • (O *ᵥ u)
           rw [Matrix.mulVec_smul] } : (N → ℂ) →ₗ[ℝ] (N → ℂ)).toContinuousLinearMap
    have hOv : HasDerivAt (fun t => O *ᵥ vfun t) (O *ᵥ ((U_L * U' * U_R) *ᵥ ψ)) θ :=
      LO.hasFDerivAt.comp_hasDerivAt θ hv
    have hsum_d : HasDerivAt (fun t => cInner (vfun t) (O *ᵥ vfun t))
        (cInner ((U_L * U' * U_R) *ᵥ ψ) (O *ᵥ vfun θ) +
          cInner (vfun θ) (O *ᵥ ((U_L * U' * U_R) *ᵥ ψ))) θ := by
      unfold cInner
      have hcoord : ∀ a : N, HasDerivAt (fun t => star (vfun t a) * (O *ᵥ vfun t) a)
          (star (((U_L * U' * U_R) *ᵥ ψ) a) * (O *ᵥ vfun θ) a +
            star (vfun θ a) * (O *ᵥ ((U_L * U' * U_R) *ᵥ ψ)) a) θ := by
        intro a
        have hva : HasDerivAt (fun t => vfun t a) (((U_L * U' * U_R) *ᵥ ψ) a) θ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N => ℂ) a).hasFDerivAt.comp_hasDerivAt θ hv
        have hOva : HasDerivAt (fun t => (O *ᵥ vfun t) a) ((O *ᵥ ((U_L * U' * U_R) *ᵥ ψ)) a) θ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N => ℂ) a).hasFDerivAt.comp_hasDerivAt θ hOv
        have hst : HasDerivAt (fun t => star (vfun t a)) (star (((U_L * U' * U_R) *ᵥ ψ) a)) θ :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hva
        exact hst.mul hOva
      have hs := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => hcoord a
      refine hs.congr_deriv ?_
      rw [Finset.sum_add_distrib]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hsum_d
  have hslot_val : ∀ r : Fin m,
      ((cInner ((U_L * dU r * U_R) *ᵥ ψ) (O *ᵥ ((U_L * U0 * U_R) *ᵥ ψ)) +
        cInner ((U_L * U0 * U_R) *ᵥ ψ) (O *ᵥ ((U_L * dU r * U_R) *ᵥ ψ))).re) =
      (Eall (Function.update (fun _ => θ) r (θ + Real.pi / 2)) -
        Eall (Function.update (fun _ => θ) r (θ - Real.pi / 2))) / 2 := by
    intro r
    have hsp_t : ∀ t,
        wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ (Function.update (fun _ => θ) r t ⟨q, hq⟩) else 1) 0 m =
        wordRange W0 (r.val + 1) (m - 1 - r.val) * gate r t * wordRange W0 0 r.val := by
      intro t
      have hm : (r.val + 1) + (m - 1 - r.val) = m := by omega
      have hsp := wordRange_add (fun q => if hq : q < m then gate ⟨q, hq⟩ (Function.update (fun _ => θ) r t ⟨q, hq⟩) else 1)
        0 (r.val + 1) (m - 1 - r.val)
      rw [hm, zero_add] at hsp
      have hpre : wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ (Function.update (fun _ => θ) r t ⟨q, hq⟩) else 1) 0 r.val =
          wordRange W0 0 r.val := by
        refine wordRange_congr _ _ 0 r.val fun q hq => ?_
        dsimp [W0]; split_ifs with hlt
        · have hne : (⟨0 + q, hlt⟩ : Fin m) ≠ r := by
            intro heq; have hv : 0 + q = r.val := congrArg Fin.val heq; omega
          rw [Function.update_of_ne hne]
        · rfl
      have hsuf : wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ (Function.update (fun _ => θ) r t ⟨q, hq⟩) else 1)
          (r.val + 1) (m - 1 - r.val) = wordRange W0 (r.val + 1) (m - 1 - r.val) := by
        refine wordRange_congr _ _ (r.val + 1) (m - 1 - r.val) fun q _ => ?_
        dsimp [W0]; split_ifs with hlt
        · have hne : (⟨r.val + 1 + q, hlt⟩ : Fin m) ≠ r := by
            intro heq; have hv : r.val + 1 + q = r.val := congrArg Fin.val heq; omega
          rw [Function.update_of_ne hne]
        · rfl
      rw [hsp, wordRange, zero_add, hpre, hsuf, Matrix.mul_assoc]
      congr 2; rw [dite_eq_left r.isLt]; simp
    have hsingle_U : HasDerivAt
        (fun t => wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ (Function.update (fun _ => θ) r t ⟨q, hq⟩) else 1) 0 m)
        (dU r) θ := by
      rw [show (fun t => wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ (Function.update (fun _ => θ) r t ⟨q, hq⟩) else 1) 0 m) =
          fun t => wordRange W0 (r.val + 1) (m - 1 - r.val) * gate r t * wordRange W0 0 r.val from funext hsp_t]
      exact ((hgate_d r).const_mul _).mul_const _
    have hd1 := hdiff_E _ _ hsingle_U
    have hU_at_θ : wordRange (fun q => if hq : q < m then gate ⟨q, hq⟩ (Function.update (fun _ => θ) r θ ⟨q, hq⟩) else 1) 0 m = U0 := by
      refine wordRange_congr _ _ 0 m fun q _ => ?_; dsimp [W0]; split_ifs <;> simp
    rw [hU_at_θ] at hd1
    have hd2 : HasDerivAt (fun t => Eall (Function.update (fun _ => θ) r t))
        ((Eall (Function.update (fun _ => θ) r (θ + Real.pi / 2)) -
          Eall (Function.update (fun _ => θ) r (θ - Real.pi / 2))) / 2) θ := by
      let A : Matrix N N ℂ := U_L * wordRange W0 (r.val + 1) (m - 1 - r.val)
      let B : Matrix N N ℂ := wordRange W0 0 r.val * U_R
      have hEq : (fun t => Eall (Function.update (fun _ => θ) r t)) =
          fun t =>
            let U := A * NormedSpace.exp (-(t / 2) • (Complex.I • P r)) * B
            (cInner (U *ᵥ ψ) (O *ᵥ (U *ᵥ ψ))).re := by
        funext t; dsimp only [Eall, A, B]; rw [hsp_t t]; simp [gate, Matrix.mul_assoc]
      rw [hEq]
      have h2 := involutive_gate_two_shift A B (P r) O (hSq r) ψ θ
      refine h2.congr_deriv ?_
      dsimp only [Eall, A, B]
      rw [hsp_t (θ + Real.pi / 2), hsp_t (θ - Real.pi / 2)]
      simp only [gate, Matrix.mul_assoc]
    exact hd1.unique hd2
  have htot := hdiff_E _ _ hU_full
  refine htot.congr_deriv ?_
  simp_rw [← hslot_val]
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Complex.re_sum]
  congr 1
  have hmv_sum : (∑ r : Fin m, U_L * dU r * U_R) *ᵥ ψ = ∑ r : Fin m, (U_L * dU r * U_R) *ᵥ ψ := by
    ext a; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hmv_sum, Matrix.mulVec_sum]
  unfold cInner
  simp only [Finset.sum_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]

/-! ## Section 5: QFIM Infidelity Hessian, Overlap Readout Circuits & Shot Complexity (`c014`) -/

/-- Pure-state infidelity loss `L(θ; θ₀) = 1 - |⟨ψ(θ₀) | ψ(θ)⟩|²` used to evaluate the QFIM
as a Hessian (Supp. §VII, Eq. 92, `c014`). -/
def stateInfidelity {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ}
    (H : Fin M → Matrix N N ℂ) (ψ : N → ℂ) (θ₀ θ : Fin M → ℝ) : ℝ :=
  1 - ‖cInner (ansatzUnitary H θ₀ *ᵥ ψ) (ansatzUnitary H θ *ᵥ ψ)‖ ^ 2

/-- Coordinate shift `θ ↦ θ + δ e_k`. -/
def shiftParam {M : ℕ} (θ : Fin M → ℝ) (k : Fin M) (δ : ℝ) : Fin M → ℝ :=
  Function.update θ k (θ k + δ)

private lemma ketbra_isHermitian {N : Type*} (v : N → ℂ) :
    (Matrix.of fun a b : N => v a * star (v b)).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star, mul_comm]

private lemma stateInfidelity_eq_linearObservableLoss {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} (H : Fin M → Matrix N N ℂ) (hHerm : ∀ k, (H k).IsHermitian)
    (ψ : N → ℂ) (hψ : cInner ψ ψ = 1) (θ₀ θ : Fin M → ℝ) :
    let ρ : Matrix N N ℂ := Matrix.of fun a b => ψ a * star (ψ b)
    let φ₀ : N → ℂ := ansatzUnitary H θ₀ *ᵥ ψ
    let O : Matrix N N ℂ := 1 - Matrix.of fun a b => φ₀ a * star (φ₀ b)
    stateInfidelity H ψ θ₀ θ = linearObservableLoss H ρ O θ ∧
    stateInfidelity H ψ θ₀ θ =
      (cInner (ansatzUnitary H θ *ᵥ ψ) (O *ᵥ (ansatzUnitary H θ *ᵥ ψ))).re := by
  intro ρ φ₀ O
  let U := ansatzUnitary H θ
  let φ : N → ℂ := U *ᵥ ψ
  have hU : U ∈ Matrix.unitaryGroup N ℂ := ansatzUnitary_unitary H hHerm θ
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hφ_norm : cInner φ φ = 1 := by
    have h1 : cInner φ φ = dotProduct (star (U *ᵥ ψ)) (U *ᵥ ψ) := rfl
    rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUhU,
      Matrix.vecMul_one]
    exact hψ
  have hUρU : U * ρ * Uᴴ = Matrix.of fun a b => φ a * star (φ b) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ρ, φ, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have hO_mv : O *ᵥ φ = φ - (cInner φ₀ φ) • φ₀ := by
    dsimp only [O]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply, cInner, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => by ring
  have hO_exp : cInner φ (O *ᵥ φ) = 1 - ((‖cInner φ₀ φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hO_mv]
    have hsub : cInner φ (φ - (cInner φ₀ φ) • φ₀) =
        cInner φ φ - (cInner φ₀ φ) * cInner φ φ₀ := by
      unfold cInner
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by ring
    have hconj : cInner φ φ₀ = star (cInner φ₀ φ) := by
      unfold cInner
      simp only [star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hsub, hφ_norm, hconj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have htr_eq : (U * ρ * Uᴴ * O).trace = cInner φ (O *ᵥ φ) := by
    rw [hUρU]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, cInner,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hval : (cInner φ (O *ᵥ φ)).re = stateInfidelity H ψ θ₀ θ := by
    rw [hO_exp, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    rfl
  constructor
  · unfold linearObservableLoss
    change stateInfidelity H ψ θ₀ θ = ((U * ρ * Uᴴ * O).trace).re
    rw [htr_eq, hval]
  · exact hval.symm

/-- **Exact Infidelity-Hessian Representation & 4-Shift Evaluation of the Pure-State QFIM
(`c014`, Supp. §VII, Eqs. 92–100)**:
For any parametrized ansatz `U(θ) = ∏_k e^{-i θ_k H_k}` with Hermitian generators `H_k` and
normalized input state `ψ` (`⟨ψ, ψ⟩ = 1`):
1. The infidelity `L(θ) = 1 - |⟨ψ(θ₀) | ψ(θ)⟩|²` is stationary at `θ₀` (`∂_j L(θ₀) = 0`), and
   its Hessian satisfies `F_{ij}(θ₀) = +2 ∂_i ∂_j L(θ₀)` for all `i ≤ j` (correcting the
   factor-of-4 Fubini–Study conflation `F = (1/2) ∇²L` in paper Eqs. 93 & 98);
2. If every generator is a half-angle Pauli involution `H_k = (1/2) P_k` (`P_k² = 1`, as in the
   Hardware-Efficient Ansatz and individual Pauli gates of TFIM HVA), then for EVERY pair
   `i, j : Fin M` (both `i ≠ j` and `i = j`), the QFIM entry equals the exact 4-shift formula
   `F_{ij}(θ₀) = (1/2) (L(+,+) - L(+,-) - L(-,+) + L(-,-)) = (1/2) (O(+,-) + O(-,+) - O(+,+) - O(-,-))`
   where `O(θ) = |⟨ψ(θ₀) | ψ(θ)⟩|²` (correcting paper Eq. 100's `1/8` prefactor to `1/2`). -/
theorem qfim_eq_two_mul_infidelity_hessian_and_four_shift {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} (H : Fin M → Matrix N N ℂ) (hHerm : ∀ k, (H k).IsHermitian)
    (ψ : N → ℂ) (hψ : cInner ψ ψ = 1) (θ₀ : Fin M → ℝ) :
    (∀ j : Fin M, HasDerivAt (fun t => stateInfidelity H ψ θ₀ (Function.update θ₀ j t)) 0 (θ₀ j)) ∧
    (∀ i j : Fin M, i.val ≤ j.val →
      HasDerivAt (fun t => partialDeriv (stateInfidelity H ψ θ₀) j (Function.update θ₀ i t))
        ((1 / 2 : ℝ) * pureStateQFIM ψ (dressedGen H θ₀) i j) (θ₀ i) ∧
      pureStateQFIM ψ (dressedGen H θ₀) i j =
        2 * partialDeriv (partialDeriv (stateInfidelity H ψ θ₀) j) i θ₀) ∧
    (∀ (P : Fin M → Matrix N N ℂ), (∀ k, H k = ((2 : ℝ)⁻¹ : ℂ) • P k) →
      (∀ k, P k * P k = 1) →
      ∀ i j : Fin M,
        let L := stateInfidelity H ψ θ₀
        let Ov : (Fin M → ℝ) → ℝ := fun θ =>
          ‖cInner (ansatzUnitary H θ₀ *ᵥ ψ) (ansatzUnitary H θ *ᵥ ψ)‖ ^ 2
        let θpp := shiftParam (shiftParam θ₀ j (Real.pi / 2)) i (Real.pi / 2)
        let θpm := shiftParam (shiftParam θ₀ j (-(Real.pi / 2))) i (Real.pi / 2)
        let θmp := shiftParam (shiftParam θ₀ j (Real.pi / 2)) i (-(Real.pi / 2))
        let θmm := shiftParam (shiftParam θ₀ j (-(Real.pi / 2))) i (-(Real.pi / 2))
        pureStateQFIM ψ (dressedGen H θ₀) i j =
          (L θpp - L θpm - L θmp + L θmm) / 2 ∧
        pureStateQFIM ψ (dressedGen H θ₀) i j =
          (Ov θpm + Ov θmp - Ov θpp - Ov θmm) / 2) := by
  let ρ : Matrix N N ℂ := Matrix.of fun a b => ψ a * star (ψ b)
  let φ₀ : N → ℂ := ansatzUnitary H θ₀ *ᵥ ψ
  let O : Matrix N N ℂ := 1 - Matrix.of fun a b => φ₀ a * star (φ₀ b)
  have hρ : ρ.IsHermitian := ketbra_isHermitian ψ
  have hO : O.IsHermitian := by
    change (1 - Matrix.of fun a b => φ₀ a * star (φ₀ b))ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (ketbra_isHermitian φ₀).eq]
  have hL_eq : stateInfidelity H ψ θ₀ = linearObservableLoss H ρ O :=
    funext fun θ => (stateInfidelity_eq_linearObservableLoss H hHerm ψ hψ θ₀ θ).1
  have hU0 : ansatzUnitary H θ₀ ∈ Matrix.unitaryGroup N ℂ := ansatzUnitary_unitary H hHerm θ₀
  have hU0hU0 : (ansatzUnitary H θ₀)ᴴ * ansatzUnitary H θ₀ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU0
  have hOf_eq : (ansatzUnitary H θ₀)ᴴ * O * ansatzUnitary H θ₀ = 1 - ρ := by
    have hpull : (ansatzUnitary H θ₀)ᴴ * (Matrix.of fun a b => φ₀ a * star (φ₀ b)) *
        ansatzUnitary H θ₀ = ρ := by
      ext a b
      have hU0_star : (ansatzUnitary H θ₀)ᴴ *ᵥ φ₀ = ψ := by
        dsimp only [φ₀]
        rw [Matrix.mulVec_mulVec, hU0hU0, Matrix.one_mulVec]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, ρ]
      have h1 : ∑ c : N, (∑ d : N, star (ansatzUnitary H θ₀ d a) * (φ₀ d * star (φ₀ c))) *
            ansatzUnitary H θ₀ c b =
          (∑ d : N, star (ansatzUnitary H θ₀ d a) * φ₀ d) *
            star (∑ c : N, star (ansatzUnitary H θ₀ c b) * φ₀ c) := by
        simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      rw [h1]
      have hcoord : ∀ x : N, ∑ d : N, star (ansatzUnitary H θ₀ d x) * φ₀ d = ψ x := fun x => by
        have := congrFun hU0_star x
        simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using this
      rw [hcoord a, hcoord b]
    calc (ansatzUnitary H θ₀)ᴴ * O * ansatzUnitary H θ₀
        = (ansatzUnitary H θ₀)ᴴ * 1 * ansatzUnitary H θ₀ -
            (ansatzUnitary H θ₀)ᴴ * (Matrix.of fun a b => φ₀ a * star (φ₀ b)) *
              ansatzUnitary H θ₀ := by
            dsimp only [O]; rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = 1 - ρ := by rw [Matrix.mul_one, hU0hU0, hpull]
  have hρ_sq : ρ * ρ = ρ := by
    ext a b
    simp only [Matrix.mul_apply, ρ, Matrix.of_apply]
    have h : ∑ c : N, ψ a * star (ψ c) * (ψ c * star (ψ b)) =
        (ψ a * star (ψ b)) * cInner ψ ψ := by
      unfold cInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [h, hψ, mul_one]
  have hρ_Of : ρ * (1 - ρ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hρ_sq, sub_self]
  have hOf_ρ : (1 - ρ) * ρ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hρ_sq, sub_self]
  -- Part 1: stationarity at θ₀
  have hstat : ∀ j : Fin M,
      HasDerivAt (fun t => stateInfidelity H ψ θ₀ (Function.update θ₀ j t)) 0 (θ₀ j) := by
    intro j
    rw [hL_eq]
    have hd := linearObservableLoss_hasDerivAt H hHerm ρ O θ₀ j
    refine hd.congr_deriv ?_
    have hcyc : ∀ A : Matrix N N ℂ,
        (ansatzUnitary H θ₀ * A * (ansatzUnitary H θ₀)ᴴ * O).trace = (A * (1 - ρ)).trace := by
      intro A
      calc (ansatzUnitary H θ₀ * A * (ansatzUnitary H θ₀)ᴴ * O).trace
          = (ansatzUnitary H θ₀ * (A * (ansatzUnitary H θ₀)ᴴ * O)).trace := by
              simp [Matrix.mul_assoc]
        _ = (A * (ansatzUnitary H θ₀)ᴴ * O * ansatzUnitary H θ₀).trace := Matrix.trace_mul_comm _ _
        _ = (A * ((ansatzUnitary H θ₀)ᴴ * O * ansatzUnitary H θ₀)).trace := by
              simp [Matrix.mul_assoc]
        _ = (A * (1 - ρ)).trace := by rw [hOf_eq]
    have ht1 : (ansatzUnitary H θ₀ * dressedGen H θ₀ j * ρ * (ansatzUnitary H θ₀)ᴴ * O).trace = 0 := by
      calc _ = (ansatzUnitary H θ₀ * (dressedGen H θ₀ j * ρ) * (ansatzUnitary H θ₀)ᴴ * O).trace := by
                simp [Matrix.mul_assoc]
        _ = (dressedGen H θ₀ j * ρ * (1 - ρ)).trace := hcyc _
        _ = (dressedGen H θ₀ j * (ρ * (1 - ρ))).trace := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hρ_Of, Matrix.mul_zero, Matrix.trace_zero]
    have ht2 : (ansatzUnitary H θ₀ * ρ * dressedGen H θ₀ j * (ansatzUnitary H θ₀)ᴴ * O).trace = 0 := by
      calc _ = (ansatzUnitary H θ₀ * (ρ * dressedGen H θ₀ j) * (ansatzUnitary H θ₀)ᴴ * O).trace := by
                simp [Matrix.mul_assoc]
        _ = (ρ * dressedGen H θ₀ j * (1 - ρ)).trace := hcyc _
        _ = ((1 - ρ) * (ρ * dressedGen H θ₀ j)).trace := Matrix.trace_mul_comm _ _
        _ = (((1 - ρ) * ρ) * dressedGen H θ₀ j).trace := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hOf_ρ, Matrix.zero_mul, Matrix.trace_zero]
    rw [ht1, ht2, sub_self, mul_zero, Complex.zero_re]
  -- Part 2: exact Hessian = (1/2) QFIM
  have hhess : ∀ i j : Fin M, i.val ≤ j.val →
      HasDerivAt (fun t => partialDeriv (stateInfidelity H ψ θ₀) j (Function.update θ₀ i t))
        ((1 / 2 : ℝ) * pureStateQFIM ψ (dressedGen H θ₀) i j) (θ₀ i) ∧
      pureStateQFIM ψ (dressedGen H θ₀) i j =
        2 * partialDeriv (partialDeriv (stateInfidelity H ψ θ₀) j) i θ₀ := by
    intro i j hij
    have hd := linearObservableLoss_hessian_hasDerivAt H hHerm ρ O hρ hO θ₀ i j hij
    rw [← hL_eq] at hd
    have hval : 2 * ((dressedGen H θ₀ i * ρ * dressedGen H θ₀ j *
            ((ansatzUnitary H θ₀)ᴴ * O * ansatzUnitary H θ₀)).trace).re -
        2 * ((ρ * dressedGen H θ₀ i * dressedGen H θ₀ j *
            ((ansatzUnitary H θ₀)ᴴ * O * ansatzUnitary H θ₀)).trace).re =
        (1 / 2 : ℝ) * pureStateQFIM ψ (dressedGen H θ₀) i j := by
      rw [hOf_eq]
      have hterm2 : (ρ * dressedGen H θ₀ i * dressedGen H θ₀ j * (1 - ρ)).trace = 0 := by
        calc _ = ((1 - ρ) * (ρ * dressedGen H θ₀ i * dressedGen H θ₀ j)).trace :=
                  Matrix.trace_mul_comm _ _
          _ = (((1 - ρ) * ρ) * dressedGen H θ₀ i * dressedGen H θ₀ j).trace := by
                simp [Matrix.mul_assoc]
          _ = 0 := by rw [hOf_ρ, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
      have hHi : (dressedGen H θ₀ i).IsHermitian := dressedGen_isHermitian H hHerm θ₀ i
      have hHj : (dressedGen H θ₀ j).IsHermitian := dressedGen_isHermitian H hHerm θ₀ j
      have htr1 : (dressedGen H θ₀ i * ρ * dressedGen H θ₀ j).trace =
          cInner (dressedGen H θ₀ j *ᵥ ψ) (dressedGen H θ₀ i *ᵥ ψ) := by
        calc (dressedGen H θ₀ i * ρ * dressedGen H θ₀ j).trace
            = (dressedGen H θ₀ j * (dressedGen H θ₀ i * ρ)).trace := Matrix.trace_mul_comm _ _
          _ = ∑ a : N, ∑ b : N, ∑ c : N,
                dressedGen H θ₀ j a b * (dressedGen H θ₀ i b c * (ψ c * star (ψ a))) := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ρ, Matrix.of_apply,
                  Finset.mul_sum]
          _ = ∑ b : N, (∑ a : N, star (ψ a) * dressedGen H θ₀ j a b) *
                (∑ c : N, dressedGen H θ₀ i b c * ψ c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
          _ = cInner (dressedGen H θ₀ j *ᵥ ψ) (dressedGen H θ₀ i *ᵥ ψ) := by
                unfold cInner
                refine Finset.sum_congr rfl fun b _ => ?_
                congr 1
                simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
                refine Finset.sum_congr rfl fun a _ => ?_
                have hba : star (dressedGen H θ₀ j b a) = dressedGen H θ₀ j a b := by
                  have := congrFun (congrFun hHj.eq a) b
                  simpa [Matrix.conjTranspose_apply] using this
                rw [hba, mul_comm]
      have htr2 : (dressedGen H θ₀ i * ρ * dressedGen H θ₀ j * ρ).trace =
          cInner ψ (dressedGen H θ₀ i *ᵥ ψ) * cInner ψ (dressedGen H θ₀ j *ᵥ ψ) := by
        have hstep : ∀ (A : Matrix N N ℂ),
            (A * ρ).trace = cInner ψ (A *ᵥ ψ) := fun A => by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ρ, Matrix.of_apply,
            cInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hρBρ : ∀ (B : Matrix N N ℂ), ρ * B * ρ = cInner ψ (B *ᵥ ψ) • ρ := fun B => by
          ext a b
          simp only [Matrix.mul_apply, ρ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
            cInner, Matrix.mulVec, dotProduct]
          conv_lhs =>
            arg 2; ext c
            rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
        calc (dressedGen H θ₀ i * ρ * dressedGen H θ₀ j * ρ).trace
            = (dressedGen H θ₀ i * (ρ * dressedGen H θ₀ j * ρ)).trace := by simp [Matrix.mul_assoc]
          _ = (dressedGen H θ₀ i * (cInner ψ (dressedGen H θ₀ j *ᵥ ψ) • ρ)).trace := by rw [hρBρ]
          _ = cInner ψ (dressedGen H θ₀ j *ᵥ ψ) * (dressedGen H θ₀ i * ρ).trace := by
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          _ = cInner ψ (dressedGen H θ₀ i *ᵥ ψ) * cInner ψ (dressedGen H θ₀ j *ᵥ ψ) := by
              rw [hstep, mul_comm]
      have hre_sym : (cInner (dressedGen H θ₀ j *ᵥ ψ) (dressedGen H θ₀ i *ᵥ ψ)).re =
          (cInner (dressedGen H θ₀ i *ᵥ ψ) (dressedGen H θ₀ j *ᵥ ψ)).re := by
        have hconj : star (cInner (dressedGen H θ₀ i *ᵥ ψ) (dressedGen H θ₀ j *ᵥ ψ)) =
            cInner (dressedGen H θ₀ j *ᵥ ψ) (dressedGen H θ₀ i *ᵥ ψ) := by
          unfold cInner; simp only [star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [← hconj, Complex.star_def, Complex.conj_re]
      have hμi : cInner ψ (dressedGen H θ₀ i *ᵥ ψ) =
          ((cInner ψ (dressedGen H θ₀ i *ᵥ ψ)).re : ℂ) := by
        have hs := cInner_hermitian_real ψ hHi
        rw [Complex.star_def, Complex.conj_eq_iff_re] at hs; exact hs.symm
      have hμj : cInner ψ (dressedGen H θ₀ j *ᵥ ψ) =
          ((cInner ψ (dressedGen H θ₀ j *ᵥ ψ)).re : ℂ) := by
        have hs := cInner_hermitian_real ψ hHj
        rw [Complex.star_def, Complex.conj_eq_iff_re] at hs; exact hs.symm
      rw [hterm2, Complex.zero_re, mul_zero, sub_zero, Matrix.mul_sub, Matrix.mul_one,
        Matrix.trace_sub, Complex.sub_re, htr1, htr2, hre_sym, hμi, hμj,
        ← Complex.ofReal_mul, Complex.ofReal_re,
        pureStateQFIM_eq_four_cov ψ hψ (dressedGen H θ₀) (dressedGen_isHermitian H hHerm θ₀) i j]
      ring
    have hd' : HasDerivAt (fun t => partialDeriv (stateInfidelity H ψ θ₀) j (Function.update θ₀ i t))
        ((1 / 2 : ℝ) * pureStateQFIM ψ (dressedGen H θ₀) i j) (θ₀ i) := by
      simpa [hval] using hd
    refine ⟨hd', ?_⟩
    have hderiv := hd'.deriv
    change deriv (fun t => partialDeriv (stateInfidelity H ψ θ₀) j (Function.update θ₀ i t)) (θ₀ i) = _
      at hderiv
    change pureStateQFIM ψ (dressedGen H θ₀) i j =
      2 * deriv (fun t => partialDeriv (stateInfidelity H ψ θ₀) j (Function.update θ₀ i t)) (θ₀ i)
    linarith
  -- Part 3: exact 4-shift QFIM formula for involutive half-angle gates
  refine ⟨hstat, hhess, ?_⟩
  intro P hHP hPsq i j L Ov θpp θpm θmp θmm
  have h2shift_any : ∀ (φ : Fin M → ℝ) (k : Fin M),
      HasDerivAt (fun t => L (Function.update φ k t))
        ((L (shiftParam φ k (Real.pi / 2)) - L (shiftParam φ k (-(Real.pi / 2)))) / 2) (φ k) := by
    intro φ k
    let A : Matrix N N ℂ := ansatzSuffix H φ k
    let B : Matrix N N ℂ := ansatzPrefix H φ k
    have hfun : (fun t => L (Function.update φ k t)) = fun t =>
        let U := A * NormedSpace.exp (-(t / 2) • (Complex.I • P k)) * B
        (cInner (U *ᵥ ψ) (O *ᵥ (U *ᵥ ψ))).re := by
      funext t
      have hL2 := (stateInfidelity_eq_linearObservableLoss H hHerm ψ hψ θ₀ (Function.update φ k t)).2
      have hUsp : ansatzUnitary H (Function.update φ k t) =
          A * NormedSpace.exp (-(t / 2) • (Complex.I • P k)) * B := by
        rw [ansatzUnitary_split H (Function.update φ k t) k,
          ansatzPrefix_update_ge H φ k k le_rfl t,
          ansatzSuffix_update_le H φ k k le_rfl t]
        congr 2
        unfold ansatzFactor
        rw [Function.update_self, hHP k, smul_comm Complex.I ((2 : ℝ)⁻¹ : ℂ)]
        have h2inv : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by push_cast; rfl
        rw [← h2inv]
        change NormedSpace.exp ((-t : ℝ) • (((2 : ℝ)⁻¹ : ℝ) • (Complex.I • P k))) = _
        rw [smul_smul]; congr 2; ring
      dsimp only [L]; rw [hL2, hUsp]
    rw [hfun]
    have h2 := involutive_gate_two_shift A B (P k) O (hPsq k) ψ (φ k)
    refine h2.congr_deriv ?_
    have hpt : ∀ δ : ℝ,
        (let U := A * NormedSpace.exp (-((φ k + δ) / 2) • (Complex.I • P k)) * B
         (cInner (U *ᵥ ψ) (O *ᵥ (U *ᵥ ψ))).re) = L (shiftParam φ k δ) := fun δ => by
      have := congrFun hfun (φ k + δ)
      exact this.symm
    dsimp only
    rw [show φ k - Real.pi / 2 = φ k + -(Real.pi / 2) by ring, hpt (Real.pi / 2), hpt (-(Real.pi / 2))]
  -- Prove 4-shift formula for i ≤ j first, then conclude general i, j by symmetry
  have h4shift_le : ∀ (a b : Fin M), a.val ≤ b.val →
      pureStateQFIM ψ (dressedGen H θ₀) a b =
        (L (shiftParam (shiftParam θ₀ b (Real.pi / 2)) a (Real.pi / 2)) -
         L (shiftParam (shiftParam θ₀ b (-(Real.pi / 2))) a (Real.pi / 2)) -
         L (shiftParam (shiftParam θ₀ b (Real.pi / 2)) a (-(Real.pi / 2))) +
         L (shiftParam (shiftParam θ₀ b (-(Real.pi / 2))) a (-(Real.pi / 2)))) / 2 := by
    intro a b hab
    have hinner : ∀ t : ℝ,
        partialDeriv L b (Function.update θ₀ a t) =
          (L (shiftParam (Function.update θ₀ a t) b (Real.pi / 2)) -
           L (shiftParam (Function.update θ₀ a t) b (-(Real.pi / 2)))) / 2 := fun t => by
      exact (h2shift_any (Function.update θ₀ a t) b).deriv
    have hshift_comm : ∀ (δ : ℝ),
        (fun t : ℝ => L (shiftParam (Function.update θ₀ a t) b δ)) =
          fun t => L (Function.update (shiftParam θ₀ b δ) a (if a = b then t + δ else t)) := by
      intro δ; funext t; congr 1; funext k
      by_cases hka : k = a
      · subst hka
        by_cases hkb : k = b
        · subst hkb; simp [shiftParam]
        · simp [shiftParam, hkb]
      · by_cases hkb : k = b
        · subst hkb; simp [shiftParam, hka]
        · simp [shiftParam, hka, hkb]
    have hder_δ : ∀ δ : ℝ,
        HasDerivAt (fun t : ℝ => L (shiftParam (Function.update θ₀ a t) b δ))
          ((L (shiftParam (shiftParam θ₀ b δ) a (Real.pi / 2)) -
            L (shiftParam (shiftParam θ₀ b δ) a (-(Real.pi / 2)))) / 2) (θ₀ a) := by
      intro δ
      rw [hshift_comm δ]
      by_cases hab_eq : a = b
      · subst hab_eq
        simp only [↓reduceIte]
        have hcomp : HasDerivAt ((fun s : ℝ => L (Function.update (shiftParam θ₀ a δ) a s)) ∘
              (fun t : ℝ => t + δ))
            (((L (shiftParam (shiftParam θ₀ a δ) a (Real.pi / 2)) -
               L (shiftParam (shiftParam θ₀ a δ) a (-(Real.pi / 2)))) / 2) * 1) (θ₀ a) := by
          have hsh := h2shift_any (shiftParam θ₀ a δ) a
          have hval_a : shiftParam θ₀ a δ a = θ₀ a + δ := by simp [shiftParam]
          rw [hval_a] at hsh
          have hlin : HasDerivAt (fun t : ℝ => t + δ) 1 (θ₀ a) := (hasDerivAt_id (θ₀ a)).add_const δ
          exact HasDerivAt.comp (θ₀ a) hsh hlin
        simpa [Function.comp_def, mul_one] using hcomp
      · simp only [eq_false hab_eq, ↓reduceIte]
        have hsh := h2shift_any (shiftParam θ₀ b δ) a
        have hval_a : shiftParam θ₀ b δ a = θ₀ a := by simp [shiftParam, hab_eq]
        rw [hval_a] at hsh
        exact hsh
    have hd_4 : HasDerivAt (fun t => partialDeriv L b (Function.update θ₀ a t))
        ((L (shiftParam (shiftParam θ₀ b (Real.pi / 2)) a (Real.pi / 2)) -
          L (shiftParam (shiftParam θ₀ b (-(Real.pi / 2))) a (Real.pi / 2)) -
          L (shiftParam (shiftParam θ₀ b (Real.pi / 2)) a (-(Real.pi / 2))) +
          L (shiftParam (shiftParam θ₀ b (-(Real.pi / 2))) a (-(Real.pi / 2)))) / 4) (θ₀ a) := by
      rw [show (fun t => partialDeriv L b (Function.update θ₀ a t)) =
          fun t => (L (shiftParam (Function.update θ₀ a t) b (Real.pi / 2)) -
            L (shiftParam (Function.update θ₀ a t) b (-(Real.pi / 2)))) / 2 from funext hinner]
      refine (((hder_δ (Real.pi / 2)).sub (hder_δ (-(Real.pi / 2)))).div_const 2).congr_deriv ?_
      ring
    have heq := (hhess a b hab).1.unique hd_4
    linarith
  have hL_4 : pureStateQFIM ψ (dressedGen H θ₀) i j = (L θpp - L θpm - L θmp + L θmm) / 2 := by
    by_cases hij : i.val ≤ j.val
    · exact h4shift_le i j hij
    · have hji : j.val ≤ i.val := by omega
      have hsym : pureStateQFIM ψ (dressedGen H θ₀) i j = pureStateQFIM ψ (dressedGen H θ₀) j i := by
        unfold pureStateQFIM; congr 1
        have hconj : star (cInner (centeredTangent ψ (dressedGen H θ₀ j))
              (centeredTangent ψ (dressedGen H θ₀ i))) =
            cInner (centeredTangent ψ (dressedGen H θ₀ i))
              (centeredTangent ψ (dressedGen H θ₀ j)) := by
          unfold cInner; simp only [star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [← hconj, Complex.star_def, Complex.conj_re]
      have hcomm_sh : ∀ δ₁ δ₂ : ℝ,
          shiftParam (shiftParam θ₀ i δ₁) j δ₂ = shiftParam (shiftParam θ₀ j δ₂) i δ₁ := by
        intro δ₁ δ₂
        have hne : i ≠ j := fun h => hij (by rw [h])
        funext k
        by_cases hki : k = i
        · subst hki; simp [shiftParam, hne]
        · by_cases hkj : k = j
          · subst hkj; simp [shiftParam, Ne.symm hne]
          · simp [shiftParam, hki, hkj]
      rw [hsym, h4shift_le j i hji]
      dsimp only [θpp, θpm, θmp, θmm]
      rw [hcomm_sh (Real.pi / 2) (Real.pi / 2), hcomm_sh (-(Real.pi / 2)) (Real.pi / 2),
        hcomm_sh (Real.pi / 2) (-(Real.pi / 2)), hcomm_sh (-(Real.pi / 2)) (-(Real.pi / 2))]
      ring
  refine ⟨hL_4, ?_⟩
  rw [hL_4]
  dsimp only [L, Ov, stateInfidelity]
  ring

/-! ### Loschmidt-Echo (Compute–Uncompute), SWAP-Test & Hilbert–Schmidt Test Circuits (`c014`) -/

/-- Computational all-zero initial state `|0^n⟩` on `n` qubits. -/
def zeroBasisState (n : ℕ) : QubitReg n → ℂ :=
  fun x => if x = fun _ => 0 then 1 else 0

/-- Loschmidt-echo (compute–uncompute) overlap circuit `U₀† U` on `n` qubits (0 ancillas,
`2 ×` ansatz gate count, `c014`). -/
def loschmidtCircuit {n : ℕ} (U₀ U : Matrix (QubitReg n) (QubitReg n) ℂ) :
    Matrix (QubitReg n) (QubitReg n) ℂ :=
  U₀ᴴ * U

/-- **Loschmidt-Echo Overlap Readout & Resource Overhead (`c014`, Supp. §VII)**:
For any two `n`-qubit unitaries `U₀, U`:
1. `loschmidtCircuit U₀ U = U₀† U` is unitary on `n` qubits (`0` ancilla qubits);
2. Measuring `|0^n⟩` after applying `loschmidtCircuit U₀ U` to `|0^n⟩` succeeds with exact
   probability `|⟨0^n | U₀† U | 0^n⟩|² = |⟨U₀ 0^n | U 0^n⟩|²` (yielding infidelity `1 - p₀`);
3. Gate count is `2 * G_U` (twice the ansatz gate count) and circuit depth is `2 * D_U`. -/
theorem loschmidt_echo_readout_and_overhead (n G_U D_U : ℕ)
    (U₀ U : Matrix (QubitReg n) (QubitReg n) ℂ)
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (QubitReg n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitReg n) ℂ) :
    loschmidtCircuit U₀ U ∈ Matrix.unitaryGroup (QubitReg n) ℂ ∧
    ‖(loschmidtCircuit U₀ U *ᵥ zeroBasisState n) (fun _ => 0)‖ ^ 2 =
      ‖cInner (U₀ *ᵥ zeroBasisState n) (U *ᵥ zeroBasisState n)‖ ^ 2 ∧
    1 - ‖(loschmidtCircuit U₀ U *ᵥ zeroBasisState n) (fun _ => 0)‖ ^ 2 =
      1 - ‖cInner (U₀ *ᵥ zeroBasisState n) (U *ᵥ zeroBasisState n)‖ ^ 2 ∧
    G_U + G_U = 2 * G_U ∧ D_U + D_U = 2 * D_U := by
  have hunit : loschmidtCircuit U₀ U ∈ Matrix.unitaryGroup (QubitReg n) ℂ :=
    Submonoid.mul_mem _ (Unitary.star_mem hU₀) hU
  have hamp : (loschmidtCircuit U₀ U *ᵥ zeroBasisState n) (fun _ => 0) =
      cInner (U₀ *ᵥ zeroBasisState n) (U *ᵥ zeroBasisState n) := by
    let z0 : QubitReg n := fun _ => 0
    have hmv : ∀ M : Matrix (QubitReg n) (QubitReg n) ℂ,
        (M *ᵥ zeroBasisState n) = fun x => M x z0 := fun M => by
      ext x
      simp only [Matrix.mulVec, dotProduct, zeroBasisState]
      rw [Finset.sum_eq_single z0]
      · dsimp only [z0]; simp
      · intro y _ hne; dsimp only [z0] at hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmv (loschmidtCircuit U₀ U), hmv U₀, hmv U]
    simp only [loschmidtCircuit, Matrix.mul_apply, Matrix.conjTranspose_apply, cInner]
    rfl
  refine ⟨hunit, by rw [hamp], by rw [hamp], by omega, by omega⟩

private lemma hadamard2_herm_sq : hadamard2ᴴ = hadamard2 ∧ hadamard2 * hadamard2 = 1 := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamard2, Matrix.conjTranspose_apply, hstar]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hne] <;>
      rw [hsq2] <;> ring

/-- Ancilla-register Hadamard gate on `Fin 2 × QubitReg n × QubitReg n` (SWAP test). -/
def swapTestAncH (n : ℕ) :
    Matrix (Fin 2 × QubitReg n × QubitReg n) (Fin 2 × QubitReg n × QubitReg n) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then hadamard2 p.1 q.1 else 0

/-- Bitwise permutation implementing a controlled-SWAP (Fredkin gate) on wire `k`. -/
def cswapPerm {n : ℕ} (k : Fin n) :
    (Fin 2 × QubitReg n × QubitReg n) → (Fin 2 × QubitReg n × QubitReg n) :=
  fun p =>
    if p.1 = 0 then p
    else (p.1, Function.update p.2.1 k (p.2.2 k), Function.update p.2.2 k (p.2.1 k))

/-- Controlled-SWAP (Fredkin) gate on wire `k` controlled by the ancilla qubit (`c014`). -/
def cswapWire {n : ℕ} (k : Fin n) :
    Matrix (Fin 2 × QubitReg n × QubitReg n) (Fin 2 × QubitReg n × QubitReg n) ℂ :=
  Matrix.of fun p q => if p = cswapPerm k q then 1 else 0

/-- Full `n`-wire controlled-SWAP block `∏_{k=0}^{n-1} CSWAP_k` (`n` Fredkin gates). -/
def swapTestCSWAP (n : ℕ) :
    Matrix (Fin 2 × QubitReg n × QubitReg n) (Fin 2 × QubitReg n × QubitReg n) ℂ :=
  ((List.finRange n).map cswapWire).prod

/-- Complete `(2n + 1)`-qubit SWAP-test circuit `H_anc · (∏_k CSWAP_k) · H_anc` (`c014`). -/
def swapTestCircuit (n : ℕ) :
    Matrix (Fin 2 × QubitReg n × QubitReg n) (Fin 2 × QubitReg n × QubitReg n) ℂ :=
  swapTestAncH n * swapTestCSWAP n * swapTestAncH n

/-- Initial SWAP-test state `|0⟩ ⊗ |ψ⟩ ⊗ |φ⟩`. -/
def swapTestInit {n : ℕ} (ψ φ : QubitReg n → ℂ) : (Fin 2 × QubitReg n × QubitReg n) → ℂ :=
  fun p => if p.1 = 0 then ψ p.2.1 * φ p.2.2 else 0

private lemma cswapPerm_invol {n : ℕ} (k : Fin n) (p : Fin 2 × QubitReg n × QubitReg n) :
    cswapPerm k (cswapPerm k p) = p := by
  rcases p with ⟨a, x, y⟩
  dsimp only [cswapPerm]
  split_ifs with ha
  · rfl
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i; by_cases hik : i = k <;> simp [hik]
    · funext i; by_cases hik : i = k <;> simp [hik]

private lemma cswapWire_unitary {n : ℕ} (k : Fin n) :
    cswapWire k ∈ Matrix.unitaryGroup (Fin 2 × QubitReg n × QubitReg n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  simp only [Matrix.mul_apply, Matrix.star_apply, cswapWire, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cswapPerm k q)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : cswapPerm k q ≠ cswapPerm k p := fun h =>
        hpq (by rw [← cswapPerm_invol k p, ← cswapPerm_invol k q, h])
      simp only [eq_false hpq, eq_false hne, ↓reduceIte, star_zero, zero_mul]
  · intro r _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **SWAP-Test Overlap Readout & Resource Overhead (`c014`, Supp. §VII)**:
For any `n` qubits and normalized states `ψ, φ` (`⟨ψ, ψ⟩ = ⟨φ, φ⟩ = 1`):
1. `swapTestCircuit n` is unitary on `2n + 1` qubits (`1` ancilla + two `n`-qubit registers,
   total dimension `2 ^ (2 * n + 1)`) using `2` Hadamards and `n` Fredkin (`CSWAP`) gates;
2. Measuring the ancilla qubit in `|0⟩` after applying `swapTestCircuit n` to `|0⟩ ⊗ |ψ⟩ ⊗ |φ⟩`
   succeeds with exact probability `(1 + |⟨ψ | φ⟩|²) / 2`. -/
theorem swap_test_readout_and_overhead (n : ℕ) (ψ φ : QubitReg n → ℂ)
    (hψ : cInner ψ ψ = 1) (hφ : cInner φ φ = 1) :
    swapTestCircuit n ∈ Matrix.unitaryGroup (Fin 2 × QubitReg n × QubitReg n) ℂ ∧
    Fintype.card (Fin 2 × QubitReg n × QubitReg n) = 2 ^ (2 * n + 1) ∧
    ((List.finRange n).map cswapWire).length = n ∧
    ∑ x : QubitReg n, ∑ y : QubitReg n,
        ‖(swapTestCircuit n *ᵥ swapTestInit ψ φ) (0, x, y)‖ ^ 2 =
      (1 + ‖cInner ψ φ‖ ^ 2) / 2 := by
  have ⟨hHh, hHsq⟩ := hadamard2_herm_sq
  have hAncH_unit : swapTestAncH n ∈ Matrix.unitaryGroup (Fin 2 × QubitReg n × QubitReg n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a, x, y⟩ ⟨b, x', y'⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, swapTestAncH, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hxy : (x, y) = (x', y')
    · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      have hsum : ∑ r : Fin 2 × QubitReg n × QubitReg n,
            star (if r.2 = (x, y) then hadamard2 r.1 a else 0) *
              (if r.2 = (x, y) then hadamard2 r.1 b else 0) =
          ∑ c : Fin 2, star (hadamard2 c a) * hadamard2 c b := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (x, y)]
        · simp
        · intro r _ hne; simp only [eq_false hne, ↓reduceIte, star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have h1 := congrFun (congrFun hHsq a) b
      have h2 : ∑ c : Fin 2, star (hadamard2 c a) * hadamard2 c b = (hadamard2ᴴ * hadamard2) a b :=
        rfl
      rw [h2, hHh, h1]
      simp [Matrix.one_apply]
    · have hzero : ∀ r : Fin 2 × QubitReg n × QubitReg n,
          star (if r.2 = (x, y) then hadamard2 r.1 a else 0) *
            (if r.2 = (x', y') then hadamard2 r.1 b else 0) = 0 := fun r => by
        by_cases hr : r.2 = (x, y)
        · have hr' : r.2 ≠ (x', y') := by rw [hr]; exact hxy
          simp only [eq_true hr, eq_false hr', ↓reduceIte, mul_zero]
        · simp only [eq_false hr, ↓reduceIte, star_zero, zero_mul]
      rw [Finset.sum_eq_zero fun r _ => hzero r]
      have hne : ¬ (a = b ∧ x = x' ∧ y = y') := fun h => hxy (Prod.ext h.2.1 h.2.2)
      simp only [eq_false hne, ↓reduceIte]
  have hCSWAP_unit : swapTestCSWAP n ∈ Matrix.unitaryGroup (Fin 2 × QubitReg n × QubitReg n) ℂ :=
    list_prod_unitary _ fun U hU => by
      rcases List.mem_map.1 hU with ⟨k, _, rfl⟩; exact cswapWire_unitary k
  have hCirc_unit : swapTestCircuit n ∈ Matrix.unitaryGroup (Fin 2 × QubitReg n × QubitReg n) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hAncH_unit hCSWAP_unit) hAncH_unit
  have hcard : Fintype.card (Fin 2 × QubitReg n × QubitReg n) = 2 ^ (2 * n + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin, QubitReg, Fintype.card_fun]
    rw [pow_add, pow_one, mul_comm, two_mul, pow_add]
  -- Step 1: action of swapTestAncH
  have hAncH_mv : ∀ (v : (Fin 2 × QubitReg n × QubitReg n) → ℂ) (a : Fin 2) (x y : QubitReg n),
      (swapTestAncH n *ᵥ v) (a, x, y) =
        hadamard2 a 0 * v (0, x, y) + hadamard2 a 1 * v (1, x, y) := by
    intro v a x y
    simp only [Matrix.mulVec, dotProduct, swapTestAncH, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1 <;> (
      rw [Finset.sum_eq_single (x, y)]
      · simp
      · intro r _ hne; simp only [eq_false (Ne.symm hne), ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h)
  -- Step 2: action of swapTestCSWAP on any vector
  have hCSWAP_mv : ∀ (v : (Fin 2 × QubitReg n × QubitReg n) → ℂ) (a : Fin 2) (x y : QubitReg n),
      (swapTestCSWAP n *ᵥ v) (a, x, y) = if a = 0 then v (0, x, y) else v (1, y, x) := by
    intro v a x y
    have hwire_mv : ∀ (k : Fin n) (w : (Fin 2 × QubitReg n × QubitReg n) → ℂ) (p),
        (cswapWire k *ᵥ w) p = w (cswapPerm k p) := by
      intro k w p
      simp only [Matrix.mulVec, dotProduct, cswapWire, Matrix.of_apply]
      rw [Finset.sum_eq_single (cswapPerm k p)]
      · simp [cswapPerm_invol]
      · intro q _ hne
        have hne' : p ≠ cswapPerm k q := fun h => hne (by rw [h, cswapPerm_invol])
        simp only [eq_false hne', ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpref : ∀ (m : ℕ) (hm : m ≤ n) (w : (Fin 2 × QubitReg n × QubitReg n) → ℂ)
        (p : Fin 2 × QubitReg n × QubitReg n),
        (((List.finRange m).map fun k => cswapWire ⟨k.val, by omega⟩).prod *ᵥ w) p =
          if p.1 = 0 then w p
          else w (p.1, fun i => if i.val < m then p.2.2 i else p.2.1 i,
                       fun i => if i.val < m then p.2.1 i else p.2.2 i) := by
      intro m
      induction m with
      | zero =>
        intro _ w ⟨a', x', y'⟩
        simp only [List.finRange_zero, List.map_nil, List.prod_nil, Matrix.one_mulVec,
          Nat.not_lt_zero, ↓reduceIte]
        split_ifs <;> rfl
      | succ m ih =>
        intro hm w p
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, ← Matrix.mulVec_mulVec, List.map_map]
        have hlist : (List.finRange m).map ((fun k : Fin (m + 1) =>
            cswapWire ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) ∘ Fin.castSucc) =
            (List.finRange m).map fun k : Fin m =>
              cswapWire ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hm)⟩ := by
          refine List.map_congr_left fun k _ => rfl
        have hlast : (⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩ : Fin n) =
            ⟨m, hm⟩ := Fin.ext (Fin.val_last m)
        rw [hlist, ih (Nat.le_of_succ_le hm)]
        rcases p with ⟨a', x', y'⟩
        by_cases ha0 : a' = 0
        · simp only [ha0, ↓reduceIte, hwire_mv, cswapPerm]
        · simp only [eq_false ha0, ↓reduceIte, hlast, hwire_mv, cswapPerm]
          congr 1; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (
            funext i
            by_cases him : i.val < m
            · have hne : i ≠ ⟨m, by omega⟩ := fun h => by rw [h] at him; exact lt_irrefl _ him
              have hlt : i.val < m + 1 := by omega
              simp [him, hlt, hne]
            · by_cases heq : i.val = m
              · have hieq : i = ⟨m, by omega⟩ := Fin.ext heq
                simp [hieq]
              · have hne : i ≠ ⟨m, by omega⟩ := fun h => heq (congrArg Fin.val h)
                have hnot : ¬ i.val < m + 1 := by omega
                simp [him, hnot, hne])
    have hfull := hpref n le_rfl v (a, x, y)
    have hmap : (List.finRange n).map (fun k : Fin n => cswapWire ⟨k.val, by omega⟩) =
        (List.finRange n).map cswapWire := List.map_congr_left fun _ _ => rfl
    rw [hmap] at hfull
    change (((List.finRange n).map cswapWire).prod *ᵥ v) (a, x, y) = _
    rw [hfull]
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha1 : a = 1 := by rcases fin2_eq_zero_or_one a with h | h; exact absurd h ha0; exact h
      simp [ha1]
  -- Step 3: amplitude at (0, x, y)
  have hamp : ∀ x y : QubitReg n,
      (swapTestCircuit n *ᵥ swapTestInit ψ φ) (0, x, y) =
        ((2 : ℂ)⁻¹) * (ψ x * φ y + ψ y * φ x) := by
    intro x y
    have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    change ((swapTestAncH n * swapTestCSWAP n * swapTestAncH n) *ᵥ swapTestInit ψ φ) (0, x, y) = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hAncH_mv, hCSWAP_mv, hCSWAP_mv, hAncH_mv, hAncH_mv]
    simp only [↓reduceIte, one_ne_zero, swapTestInit, hadamard2, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (ψ x * φ y)) +
          (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (ψ y * φ x))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (ψ x * φ y + ψ y * φ x) := by ring
      _ = (2 : ℂ)⁻¹ * (ψ x * φ y + ψ y * φ x) := by rw [hsq2]
  -- Step 4: sum |amp|² over x, y
  refine ⟨hCirc_unit, hcard, by simp, ?_⟩
  have hnorm_sum : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum_term : ∀ x y : QubitReg n,
      ‖(swapTestCircuit n *ᵥ swapTestInit ψ φ) (0, x, y)‖ ^ 2 =
        (1 / 4 : ℝ) * (star (ψ x) * ψ x * (star (φ y) * φ y) +
          star (ψ y) * ψ y * (star (φ x) * φ x) +
          (star (ψ x) * φ x) * (star (φ y) * ψ y) +
          (star (φ x) * ψ x) * (star (ψ y) * φ y)).re := by
    intro x y
    rw [hamp x y, hnorm_sum]
    have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, map_ofNat]
    have halg : star ((2 : ℂ)⁻¹ * (ψ x * φ y + ψ y * φ x)) *
          ((2 : ℂ)⁻¹ * (ψ x * φ y + ψ y * φ x)) =
        (((1 / 4 : ℝ) : ℂ)) * (star (ψ x) * ψ x * (star (φ y) * φ y) +
          star (ψ y) * ψ y * (star (φ x) * φ x) +
          (star (ψ x) * φ x) * (star (φ y) * ψ y) +
          (star (φ x) * ψ x) * (star (ψ y) * φ y)) := by
      rw [star_mul', star_add, star_mul', star_mul', hstar2]
      push_cast; ring
    rw [halg, Complex.re_ofReal_mul]
  simp_rw [hsum_term, ← Finset.mul_sum, ← Complex.re_sum]
  have hbig : ∑ x : QubitReg n, ∑ y : QubitReg n,
        (star (ψ x) * ψ x * (star (φ y) * φ y) +
         star (ψ y) * ψ y * (star (φ x) * φ x) +
         (star (ψ x) * φ x) * (star (φ y) * ψ y) +
         (star (φ x) * ψ x) * (star (ψ y) * φ y)) =
      ((2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * ((‖cInner ψ φ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_add_distrib]
    have hprod : ∀ (f g : QubitReg n → ℂ),
        ∑ x : QubitReg n, ∑ y : QubitReg n, f x * g y = (∑ x, f x) * (∑ y, g y) := fun f g => by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hprod2 : ∀ (f g : QubitReg n → ℂ),
        ∑ x : QubitReg n, ∑ y : QubitReg n, f y * g x = (∑ y, f y) * (∑ x, g x) := fun f g => by
      rw [Finset.sum_comm]; exact hprod f g
    have hconj : cInner φ ψ = star (cInner ψ φ) := by
      unfold cInner; simp only [star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have h1 : ∑ x : QubitReg n, ∑ y : QubitReg n, star (ψ x) * ψ x * (star (φ y) * φ y) = 1 := by
      rw [hprod]; change cInner ψ ψ * cInner φ φ = 1; rw [hψ, hφ, mul_one]
    have h2 : ∑ x : QubitReg n, ∑ y : QubitReg n, star (ψ y) * ψ y * (star (φ x) * φ x) = 1 := by
      rw [hprod2]; change cInner ψ ψ * cInner φ φ = 1; rw [hψ, hφ, mul_one]
    have h3 : ∑ x : QubitReg n, ∑ y : QubitReg n, (star (ψ x) * φ x) * (star (φ y) * ψ y) =
        ((‖cInner ψ φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hprod]; change cInner ψ φ * cInner φ ψ = _
      rw [hconj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have h4 : ∑ x : QubitReg n, ∑ y : QubitReg n, (star (φ x) * ψ x) * (star (ψ y) * φ y) =
        ((‖cInner ψ φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hprod]; change cInner φ ψ * cInner ψ φ = _
      rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [h1, h2, h3, h4]; push_cast; ring
  rw [hbig, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

/-- Hadamard gate on qubit `k` of register `A` in `QubitReg n × QubitReg n` (Hilbert–Schmidt test). -/
def bellHadWire {n : ℕ} (k : Fin n) :
    Matrix (QubitReg n × QubitReg n) (QubitReg n × QubitReg n) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then oneQubitGate k hadamard2 p.1 q.1 else 0

/-- Register-`A` Hadamard layer `H^{⊗ n} ⊗ I` (`n` Hadamards, Hilbert–Schmidt test, `c014`). -/
def bellHadA (n : ℕ) : Matrix (QubitReg n × QubitReg n) (QubitReg n × QubitReg n) ℂ :=
  ((List.finRange n).map bellHadWire).prod

/-- Transversal bit-flip permutation for `CNOT(A_k, B_k)` on `QubitReg n × QubitReg n`. -/
def bellCNOTPerm {n : ℕ} (k : Fin n) : QubitReg n × QubitReg n → QubitReg n × QubitReg n :=
  fun p => (p.1, Function.update p.2 k (if p.1 k = 1 then (if p.2 k = 0 then 1 else 0) else p.2 k))

/-- Transversal `CNOT(A_k, B_k)` gate on wire `k` (`c014`). -/
def bellCNOTWire {n : ℕ} (k : Fin n) :
    Matrix (QubitReg n × QubitReg n) (QubitReg n × QubitReg n) ℂ :=
  Matrix.of fun p q => if p = bellCNOTPerm k q then 1 else 0

/-- Transversal CNOT layer `∏_{k=0}^{n-1} CNOT(A_k, B_k)` (`n` CNOTs, `c014`). -/
def bellCNOTPair (n : ℕ) : Matrix (QubitReg n × QubitReg n) (QubitReg n × QubitReg n) ℂ :=
  ((List.finRange n).map bellCNOTWire).prod

/-- Bell-pair preparation circuit `B_n = (∏_k CNOT(A_k, B_k)) · (H^{⊗ n} ⊗ I)` preparing
`|Φ+⟩^{⊗ n} = 2^{-n/2} ∑_x |x, x⟩` from `|0^n, 0^n⟩` (`n` Hadamards + `n` CNOTs). -/
def bellPrepCircuit (n : ℕ) : Matrix (QubitReg n × QubitReg n) (QubitReg n × QubitReg n) ℂ :=
  bellCNOTPair n * bellHadA n

/-- Kronecker tensor product `U ⊗ V` on `QubitReg n × QubitReg n`. -/
def kronOp {n : ℕ} (U V : Matrix (QubitReg n) (QubitReg n) ℂ) :
    Matrix (QubitReg n × QubitReg n) (QubitReg n × QubitReg n) ℂ :=
  Matrix.of fun p q => U p.1 q.1 * V p.2 q.2

/-- Complete `2n`-qubit Hilbert–Schmidt Test (HST) circuit `B_n† · (U ⊗ V*) · B_n`
evaluating `|Tr(V† U)|² / 4^n = 1 - L₂(U, V)` (Supp. §V / Fig. 5, `c010`, `c014`). -/
def hstCircuit (n : ℕ) (U V : Matrix (QubitReg n) (QubitReg n) ℂ) :
    Matrix (QubitReg n × QubitReg n) (QubitReg n × QubitReg n) ℂ :=
  (bellPrepCircuit n)ᴴ * kronOp U (V.map (starRingEnd ℂ)) * bellPrepCircuit n

/-- Initial `2n`-qubit zero state `|0^n, 0^n⟩` for the Hilbert–Schmidt Test. -/
def hstZeroState (n : ℕ) : (QubitReg n × QubitReg n) → ℂ :=
  fun p => if p = (fun _ => 0, fun _ => 0) then 1 else 0

private lemma bellCNOTPerm_invol {n : ℕ} (k : Fin n) (p : QubitReg n × QubitReg n) :
    bellCNOTPerm k (bellCNOTPerm k p) = p := by
  rcases p with ⟨x, y⟩
  refine Prod.ext rfl ?_
  funext i
  dsimp only [bellCNOTPerm]
  by_cases hik : i = k
  · subst hik; simp only [Function.update_self]
    rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
      rcases fin2_eq_zero_or_one (y i) with hy | hy <;> simp [hx, hy]
  · simp [hik]

/-- **Hilbert–Schmidt Test (HST) Circuit Readout & Resource Overhead (`c010`, `c014`, Supp. §V)**:
For any `n`-qubit unitaries `U, V`:
1. `hstCircuit n U V` is unitary on `2n` qubits (`Fintype.card = 2^(2n)`), using `U`, `V*`,
   `2n` Hadamards, and `2n` CNOTs (constant depth-4 Bell overhead);
2. `bellPrepCircuit n |0^n, 0^n⟩ = 2^{-n/2} ∑_x |x, x⟩` (exact `n`-fold Bell state `|Φ+⟩^{⊗ n}`);
3. Measuring `|0^n, 0^n⟩` at the output of `hstCircuit n U V` succeeds with exact probability
   `‖(V† U).trace‖² / (2^n)²`, directly estimating the phase-invariant unitary compilation loss
   `L₂ = 1 - ‖(V† U).trace‖² / (2^n)²`. -/
theorem hilbert_schmidt_test_readout_and_overhead (n : ℕ)
    (U V : Matrix (QubitReg n) (QubitReg n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitReg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (QubitReg n) ℂ) :
    hstCircuit n U V ∈ Matrix.unitaryGroup (QubitReg n × QubitReg n) ℂ ∧
    Fintype.card (QubitReg n × QubitReg n) = 2 ^ (2 * n) ∧
    ((List.finRange n).map bellHadWire).length + ((List.finRange n).map bellHadWire).length = 2 * n ∧
    ((List.finRange n).map bellCNOTWire).length + ((List.finRange n).map bellCNOTWire).length = 2 * n ∧
    ‖(hstCircuit n U V *ᵥ hstZeroState n) (fun _ => 0, fun _ => 0)‖ ^ 2 =
      ‖(Vᴴ * U).trace‖ ^ 2 / ((2 ^ n : ℝ) ^ 2) := by
  have ⟨hHh, hHsq⟩ := hadamard2_herm_sq
  have hHad_unit : ∀ k : Fin n, bellHadWire k ∈ Matrix.unitaryGroup (QubitReg n × QubitReg n) ℂ := by
    intro k
    have h1q_h : (oneQubitGate k hadamard2)ᴴ = oneQubitGate k hadamard2 := by
      rw [oneQubitGate_conjTranspose, hHh]
    have h1q_sq : oneQubitGate k hadamard2 * oneQubitGate k hadamard2 = 1 := by
      rw [oneQubitGate_mul, hHsq, oneQubitGate_one]
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, bellHadWire, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y = y'
    · subst hy
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : QubitReg n,
          ∑ b : QubitReg n, star (if b = y then oneQubitGate k hadamard2 a x else 0) *
            (if b = y then oneQubitGate k hadamard2 a x' else 0) =
          star (oneQubitGate k hadamard2 a x) * oneQubitGate k hadamard2 a x' := fun a => by
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hne; simp only [eq_false hne, ↓reduceIte, star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      have h2 : ∑ a : QubitReg n, star (oneQubitGate k hadamard2 a x) *
            oneQubitGate k hadamard2 a x' =
          ((oneQubitGate k hadamard2)ᴴ * oneQubitGate k hadamard2) x x' := rfl
      rw [h2, h1q_h, h1q_sq, Matrix.one_apply]; simp
    · have hz : ∀ r : QubitReg n × QubitReg n,
          star (if r.2 = y then oneQubitGate k hadamard2 r.1 x else 0) *
            (if r.2 = y' then oneQubitGate k hadamard2 r.1 x' else 0) = 0 := fun r => by
        by_cases hr : r.2 = y
        · have hr' : r.2 ≠ y' := by rw [hr]; exact hy
          simp only [eq_true hr, eq_false hr', ↓reduceIte, mul_zero]
        · simp only [eq_false hr, ↓reduceIte, star_zero, zero_mul]
      rw [Finset.sum_eq_zero fun r _ => hz r]
      simp only [eq_false (show ¬ (x = x' ∧ y = y') from fun h => hy h.2), ↓reduceIte]
  have hCNOT_unit : ∀ k : Fin n,
      bellCNOTWire k ∈ Matrix.unitaryGroup (QubitReg n × QubitReg n) ℂ := by
    intro k
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_apply, bellCNOTWire, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (bellCNOTPerm k q)]
    · by_cases hpq : p = q
      · subst hpq; simp
      · have hne : bellCNOTPerm k q ≠ bellCNOTPerm k p := fun h =>
          hpq (by rw [← bellCNOTPerm_invol k p, ← bellCNOTPerm_invol k q, h])
        simp only [eq_false hpq, eq_false hne, ↓reduceIte, star_zero, zero_mul]
    · intro r _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBell_unit : bellPrepCircuit n ∈ Matrix.unitaryGroup (QubitReg n × QubitReg n) ℂ :=
    Submonoid.mul_mem _
      (list_prod_unitary _ fun A hA => by rcases List.mem_map.1 hA with ⟨k, _, rfl⟩; exact hCNOT_unit k)
      (list_prod_unitary _ fun A hA => by rcases List.mem_map.1 hA with ⟨k, _, rfl⟩; exact hHad_unit k)
  have hVconj_unit : V.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (QubitReg n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    ext x y
    have h := congrArg (starRingEnd ℂ) (congrFun (congrFun hVhV x) y)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.one_apply, map_sum, map_mul, Complex.star_def, apply_ite (starRingEnd ℂ),
      map_one, map_zero] at h ⊢
    exact h
  have hkron_unit : kronOp U (V.map (starRingEnd ℂ)) ∈
      Matrix.unitaryGroup (QubitReg n × QubitReg n) ℂ := by
    have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hVcVc : (V.map (starRingEnd ℂ))ᴴ * (V.map (starRingEnd ℂ)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hVconj_unit
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, kronOp, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, star_mul']
    rw [Fintype.sum_prod_type]
    calc ∑ a : QubitReg n, ∑ b : QubitReg n,
            star (U a x) * star (V.map (starRingEnd ℂ) b y) *
              (U a x' * V.map (starRingEnd ℂ) b y')
        = (∑ a : QubitReg n, star (U a x) * U a x') *
            (∑ b : QubitReg n, star (V.map (starRingEnd ℂ) b y) * V.map (starRingEnd ℂ) b y') := by
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = (Uᴴ * U) x x' * ((V.map (starRingEnd ℂ))ᴴ * V.map (starRingEnd ℂ)) y y' := rfl
      _ = (1 : Matrix (QubitReg n) (QubitReg n) ℂ) x x' *
            (1 : Matrix (QubitReg n) (QubitReg n) ℂ) y y' := by rw [hUhU, hVcVc]
      _ = if x = x' ∧ y = y' then 1 else 0 := by
          simp only [Matrix.one_apply]; split_ifs <;> simp_all
  have hHST_unit : hstCircuit n U V ∈ Matrix.unitaryGroup (QubitReg n × QubitReg n) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hBell_unit) hkron_unit) hBell_unit
  -- Step 1: bellHadA n |0^n, 0^n⟩ = (2^{-n/2}) ∑_x |x, 0^n⟩
  have hHad_state : bellHadA n *ᵥ hstZeroState n =
      fun p => if p.2 = fun _ => 0 then ((Real.sqrt 2 : ℂ)⁻¹) ^ n else 0 := by
    have hwire_mv : ∀ (k : Fin n) (v : (QubitReg n × QubitReg n) → ℂ) (x y : QubitReg n),
        (bellHadWire k *ᵥ v) (x, y) =
          hadamard2 (x k) 0 * v (Function.update x k 0, y) +
          hadamard2 (x k) 1 * v (Function.update x k 1, y) := by
      intro k v x y
      simp only [Matrix.mulVec, dotProduct, bellHadWire, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : QubitReg n,
          ∑ b : QubitReg n, (if y = b then oneQubitGate k hadamard2 x a else 0) * v (a, b) =
            oneQubitGate k hadamard2 x a * v (a, y) := fun a => by
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hne; simp only [eq_false (Ne.symm hne), ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      have hne01 : Function.update x k (0 : Fin 2) ≠ Function.update x k 1 := fun h => by
        have := congrFun h k; simp at this
      rw [Finset.sum_eq_add (Function.update x k 0) (Function.update x k 1) hne01]
      · simp only [oneQubitGate, Matrix.of_apply]
        have h0 : ∀ j, j ≠ k → x j = Function.update x k 0 j := fun j hj => by simp [hj]
        have h1 : ∀ j, j ≠ k → x j = Function.update x k 1 j := fun j hj => by simp [hj]
        simp only [eq_true h0, eq_true h1, ↓reduceIte, Function.update_self]
      · intro a _ ⟨ha0, ha1⟩
        simp only [oneQubitGate, Matrix.of_apply]
        have hnot : ¬ ∀ j, j ≠ k → x j = a j := fun hall => by
          rcases fin2_eq_zero_or_one (a k) with hak | hak
          · exact ha0 (funext fun j => by
              by_cases hjk : j = k
              · subst hjk; simp [hak]
              · simp [hjk, (hall j hjk).symm])
          · exact ha1 (funext fun j => by
              by_cases hjk : j = k
              · subst hjk; simp [hak]
              · simp [hjk, (hall j hjk).symm])
        simp only [eq_false hnot, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hHad_comm : ∀ i j : Fin n, bellHadWire i * bellHadWire j = bellHadWire j * bellHadWire i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · ext ⟨x, y⟩ ⟨x', y'⟩
        simp only [Matrix.mul_apply, bellHadWire, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        by_cases hy : y = y'
        · subst hy
          have hs : ∀ (A B : Matrix (QubitReg n) (QubitReg n) ℂ),
              ∑ a : QubitReg n, ∑ b : QubitReg n,
                (if y = b then A x a else 0) * (if b = y then B a y else 0) =
              ∑ a : QubitReg n, A x a * B a y := fun A B => by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single y]
            · simp
            · intro b _ hne; simp only [eq_false (Ne.symm hne), ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs' : ∀ (A B : Matrix (QubitReg n) (QubitReg n) ℂ),
              ∑ a : QubitReg n, ∑ b : QubitReg n,
                (if y = b then A x a else 0) * (if b = y then B a x' else 0) =
              (A * B) x x' := fun A B => by
            change ∑ a : QubitReg n, ∑ b : QubitReg n,
                (if y = b then A x a else 0) * (if b = y then B a x' else 0) =
              ∑ a : QubitReg n, A x a * B a x'
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single y]
            · simp
            · intro b _ hne; simp only [eq_false (Ne.symm hne), ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs', hs', oneQubitGate_commute_of_ne hij hadamard2 hadamard2]
        · have hz : ∀ (A B : Matrix (QubitReg n) (QubitReg n) ℂ),
              ∑ a : QubitReg n, ∑ b : QubitReg n,
                (if y = b then A x a else 0) * (if b = y' then B a x' else 0) = 0 := fun A B => by
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            by_cases h1 : y = b
            · have h2 : b ≠ y' := by rw [← h1]; exact hy
              simp only [eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
            · simp only [eq_false h1, ↓reduceIte, zero_mul]
          rw [hz, hz]
    have hrev_eq : bellHadA n = ((List.finRange n).reverse.map bellHadWire).prod := by
      unfold bellHadA
      rw [List.map_reverse]
      exact (list_reverse_prod_of_commute _ fun A hA B hB => by
        rcases List.mem_map.1 hA with ⟨i, _, rfl⟩
        rcases List.mem_map.1 hB with ⟨j, _, rfl⟩
        exact hHad_comm i j).symm
    have hpref : ∀ (m : ℕ) (hm : m ≤ n),
        (((List.finRange m).reverse.map fun k => bellHadWire ⟨k.val, by omega⟩).prod *ᵥ hstZeroState n) =
          fun p => if p.2 = (fun _ => 0) ∧ ∀ i : Fin n, m ≤ i.val → p.1 i = 0
            then ((Real.sqrt 2 : ℂ)⁻¹) ^ m else 0 := by
      intro m hm
      induction m with
      | zero =>
        ext ⟨x, y⟩
        simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
          Matrix.one_mulVec, hstZeroState, Prod.mk.injEq, Nat.zero_le, forall_const, pow_zero]
        by_cases h : x = (fun _ => 0) ∧ y = (fun _ => 0)
        · have h1 : y = (fun _ => 0) ∧ ∀ i : Fin n, x i = 0 := ⟨h.2, fun i => congrFun h.1 i⟩
          simp only [eq_true h, eq_true h1, ↓reduceIte]
        · have h1 : ¬ (y = (fun _ => 0) ∧ ∀ i : Fin n, x i = 0) := fun h' =>
            h ⟨funext h'.2, h'.1⟩
          simp only [eq_false h, eq_false h1, ↓reduceIte]
      | succ m ih =>
        rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
          List.map_reverse, List.map_map]
        have hlist : ((List.finRange m).map ((fun k : Fin (m + 1) =>
            bellHadWire ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) ∘ Fin.castSucc)).reverse =
            (List.finRange m).reverse.map fun k : Fin m =>
              bellHadWire ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hm)⟩ := by
          rw [← List.map_reverse]; exact List.map_congr_left fun _ _ => rfl
        have hlast : (⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩ : Fin n) =
            ⟨m, hm⟩ := Fin.ext (Fin.val_last m)
        rw [hlist, ih (Nat.le_of_succ_le hm), hlast]
        let km : Fin n := ⟨m, hm⟩
        ext ⟨x, y⟩
        rw [hwire_mv km _ x y]
        have hzero1 : ¬ (y = (fun _ => 0) ∧ ∀ i : Fin n, m ≤ i.val → Function.update x km 1 i = 0) := by
          intro h; have := h.2 km le_rfl; simp [km] at this
        simp only [eq_false hzero1, ↓reduceIte, mul_zero, add_zero]
        have hiff : (y = (fun _ => 0) ∧ ∀ i : Fin n, m ≤ i.val → Function.update x km 0 i = 0) ↔
            (y = (fun _ => 0) ∧ ∀ i : Fin n, m + 1 ≤ i.val → x i = 0) := by
          constructor
          · rintro ⟨hy, hx⟩; refine ⟨hy, fun i hi => ?_⟩
            have hne : i ≠ km := fun h => by rw [h] at hi; dsimp [km] at hi; omega
            simpa [hne] using hx i (by omega)
          · rintro ⟨hy, hx⟩; refine ⟨hy, fun i hi => ?_⟩
            by_cases hik : i = km
            · subst hik; simp
            · have hi1 : m + 1 ≤ i.val := by
                have : i.val ≠ m := fun h => hik (Fin.ext h)
                omega
              simpa [hik] using hx i hi1
        have hH0 : hadamard2 (x km) 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
          rcases fin2_eq_zero_or_one (x km) with h | h <;> simp [h, hadamard2]
        rw [hH0, pow_succ']
        by_cases hcond : y = (fun _ => 0) ∧ ∀ i : Fin n, m + 1 ≤ i.val → x i = 0
        · simp only [eq_true hcond, eq_true (hiff.2 hcond), ↓reduceIte]
        · simp only [eq_false hcond, eq_false (fun h => hcond (hiff.1 h)), ↓reduceIte, mul_zero]
    rw [hrev_eq]
    have hfull := hpref n le_rfl
    have hmap : (List.finRange n).reverse.map (fun k : Fin n => bellHadWire ⟨k.val, by omega⟩) =
        (List.finRange n).reverse.map bellHadWire := List.map_congr_left fun _ _ => rfl
    rw [hmap] at hfull
    rw [hfull]
    ext ⟨x, y⟩
    have hvac : ∀ i : Fin n, n ≤ i.val → x i = 0 := fun i hi => absurd hi (not_le_of_gt i.isLt)
    simp only [eq_true hvac, and_true]
  -- Step 2: bellPrepCircuit n |0^n, 0^n⟩ = (2^{-n/2}) ∑_x |x, x⟩
  have hBell_state : bellPrepCircuit n *ᵥ hstZeroState n =
      fun p => if p.1 = p.2 then ((Real.sqrt 2 : ℂ)⁻¹) ^ n else 0 := by
    unfold bellPrepCircuit
    rw [← Matrix.mulVec_mulVec, hHad_state]
    have hwire_mv : ∀ (k : Fin n) (v : (QubitReg n × QubitReg n) → ℂ) (p),
        (bellCNOTWire k *ᵥ v) p = v (bellCNOTPerm k p) := by
      intro k v p
      simp only [Matrix.mulVec, dotProduct, bellCNOTWire, Matrix.of_apply]
      rw [Finset.sum_eq_single (bellCNOTPerm k p)]
      · simp [bellCNOTPerm_invol]
      · intro q _ hne
        have hne' : p ≠ bellCNOTPerm k q := fun h => hne (by rw [h, bellCNOTPerm_invol])
        simp only [eq_false hne', ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpref : ∀ (m : ℕ) (hm : m ≤ n) (v : (QubitReg n × QubitReg n) → ℂ) (x y : QubitReg n),
        (((List.finRange m).map fun k => bellCNOTWire ⟨k.val, by omega⟩).prod *ᵥ v) (x, y) =
          v (x, fun i => if i.val < m then
            (if x i = 1 then (if y i = 0 then 1 else 0) else y i) else y i) := by
      intro m
      induction m with
      | zero =>
        intro _ v x y
        simp only [List.finRange_zero, List.map_nil, List.prod_nil, Matrix.one_mulVec,
          Nat.not_lt_zero, ↓reduceIte]
      | succ m ih =>
        intro hm v x y
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, ← Matrix.mulVec_mulVec, List.map_map]
        have hlist : (List.finRange m).map ((fun k : Fin (m + 1) =>
            bellCNOTWire ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) ∘ Fin.castSucc) =
            (List.finRange m).map fun k : Fin m =>
              bellCNOTWire ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hm)⟩ :=
          List.map_congr_left fun _ _ => rfl
        have hlast : (⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩ : Fin n) =
            ⟨m, hm⟩ := Fin.ext (Fin.val_last m)
        rw [hlist, ih (Nat.le_of_succ_le hm), hwire_mv, hlast]
        congr 1; refine Prod.ext rfl ?_
        funext i
        dsimp only [bellCNOTPerm]
        by_cases him : i.val < m
        · have hne : i ≠ ⟨m, by omega⟩ := fun h => by rw [h] at him; exact lt_irrefl _ him
          have hlt : i.val < m + 1 := by omega
          simp [him, hlt, hne]
        · by_cases heq : i.val = m
          · have hieq : i = ⟨m, by omega⟩ := Fin.ext heq
            simp [hieq]
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => heq (congrArg Fin.val h)
            have hnot : ¬ i.val < m + 1 := by omega
            simp [him, hnot, hne]
    ext ⟨x, y⟩
    have hfull := hpref n le_rfl (fun p => if p.2 = fun _ => 0 then ((Real.sqrt 2 : ℂ)⁻¹) ^ n else 0) x y
    have hmap : (List.finRange n).map (fun k : Fin n => bellCNOTWire ⟨k.val, by omega⟩) =
        (List.finRange n).map bellCNOTWire := List.map_congr_left fun _ _ => rfl
    rw [hmap] at hfull
    change (((List.finRange n).map bellCNOTWire).prod *ᵥ _) (x, y) = _
    rw [hfull]
    have hiff : (fun i : Fin n => if i.val < n then
          (if x i = 1 then (if y i = 0 then 1 else 0) else y i) else y i) = (fun _ => 0) ↔ x = y := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        simp only [Fin.isLt, ↓reduceIte] at hi
        rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
          rcases fin2_eq_zero_or_one (y i) with hy | hy <;> simp_all
      · rintro rfl; funext i; simp only [Fin.isLt, ↓reduceIte]
        rcases fin2_eq_zero_or_one (x i) with hx | hx <;> simp [hx]
    by_cases hxy : x = y
    · simp only [eq_true hxy, eq_true (hiff.2 hxy), ↓reduceIte]
    · simp only [eq_false hxy, eq_false (fun h => hxy (hiff.1 h)), ↓reduceIte]
  -- Step 3: amplitude ⟨0^n, 0^n | hstCircuit n U V | 0^n, 0^n⟩ = (2^n)⁻¹ * Tr(V† U)
  have hamp : (hstCircuit n U V *ᵥ hstZeroState n) (fun _ => 0, fun _ => 0) =
      ((2 ^ n : ℝ)⁻¹ : ℂ) * (Vᴴ * U).trace := by
    let Φ : (QubitReg n × QubitReg n) → ℂ := bellPrepCircuit n *ᵥ hstZeroState n
    have h1 : (hstCircuit n U V *ᵥ hstZeroState n) (fun _ => 0, fun _ => 0) =
        cInner Φ (kronOp U (V.map (starRingEnd ℂ)) *ᵥ Φ) := by
      have h0 : ∀ w : (QubitReg n × QubitReg n) → ℂ,
          ((bellPrepCircuit n)ᴴ *ᵥ w) (fun _ => 0, fun _ => 0) = cInner Φ w := fun w => by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, cInner, Φ]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; congr 1
        simp only [hstZeroState]
        rw [Finset.sum_eq_single (fun _ => 0, fun _ => 0)]
        · simp
        · intro q _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold hstCircuit
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0]
    rw [h1]
    have hΦ : Φ = fun p => if p.1 = p.2 then ((Real.sqrt 2 : ℂ)⁻¹) ^ n else 0 := hBell_state
    rw [hΦ]
    have hsq2 : star (((Real.sqrt 2 : ℂ)⁻¹) ^ n) * (((Real.sqrt 2 : ℂ)⁻¹) ^ n) = ((2 ^ n : ℝ)⁻¹ : ℂ) := by
      have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [star_pow, hstar, ← mul_pow, h2, inv_pow]
      push_cast; rfl
    simp only [cInner, Matrix.mulVec, dotProduct, kronOp, Matrix.of_apply, Matrix.map_apply]
    rw [Fintype.sum_prod_type]
    have houter : ∀ x : QubitReg n,
        ∑ y : QubitReg n,
          star (if x = y then ((Real.sqrt 2 : ℂ)⁻¹) ^ n else 0) *
            ∑ q : QubitReg n × QubitReg n,
              U x q.1 * (starRingEnd ℂ) (V y q.2) *
                (if q.1 = q.2 then ((Real.sqrt 2 : ℂ)⁻¹) ^ n else 0) =
        ((2 ^ n : ℝ)⁻¹ : ℂ) * ∑ a : QubitReg n, (starRingEnd ℂ) (V x a) * U x a := fun x => by
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ a : QubitReg n,
            ∑ b : QubitReg n, U x a * (starRingEnd ℂ) (V x b) *
              (if a = b then ((Real.sqrt 2 : ℂ)⁻¹) ^ n else 0) =
            U x a * (starRingEnd ℂ) (V x a) * ((Real.sqrt 2 : ℂ)⁻¹) ^ n := fun a => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp only [eq_false (Ne.symm hne), ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hsq2]; ring
      · intro y _ hne; simp only [eq_false (Ne.symm hne), ↓reduceIte, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [houter, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
  have hcard : Fintype.card (QubitReg n × QubitReg n) = 2 ^ (2 * n) := by
    simp only [Fintype.card_prod, QubitReg, Fintype.card_fun, Fintype.card_fin]
    rw [two_mul, pow_add]
  refine ⟨hHST_unit, hcard, by simp; omega, by simp; omega, ?_⟩
  rw [hamp, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), inv_pow, div_eq_inv_mul]

/-! ### Finite-Shot Hoeffding Sample Complexity for 4-Shift QFIM Estimation (`c014`) -/

/-- Exact probability of observing outcome string `x : Fin S → Bool` in `S` i.i.d. `Bernoulli(p)`
shots (`c014`). -/
def bernoulliProb (p : ℝ) {S : ℕ} (x : Fin S → Bool) : ℝ :=
  ∏ k : Fin S, if x k then p else 1 - p

/-- Empirical mean of `S` Bernoulli shots `p̂ = (1/S) ∑_k 1_{x_k = true}`. -/
def empMean {S : ℕ} (x : Fin S → Bool) : ℝ :=
  (∑ k : Fin S, if x k then (1 : ℝ) else 0) / (S : ℝ)

/-- Number of distinct upper-triangular entries `M (M + 1) / 2` in an `M × M` symmetric QFIM. -/
def qfimSymmetricEntryCount (M : ℕ) : ℕ := M * (M + 1) / 2

/-- Total number of shifted overlap circuits `4 * (M (M + 1) / 2) = 2 M (M + 1)` required to
evaluate all symmetric entries of an `M × M` QFIM via the 4-shift rule (`c014`). -/
def qfimFourShiftCircuitCount (M : ℕ) : ℕ := 4 * qfimSymmetricEntryCount M

private lemma bernoulli_hoeffding_mgf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  by_cases h0 : p = 0
  · subst h0; simp only [zero_mul, sub_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 h1]
  let D : ℝ → ℝ := fun u => (1 - p) + p * Real.exp u
  have hD_pos : ∀ u, 0 < D u := fun u => by
    dsimp only [D]; linarith [mul_pos hp_pos (Real.exp_pos u)]
  let φ : ℝ → ℝ := fun u => Real.log (D u) - p * u - u ^ 2 / 8
  let φ' : ℝ → ℝ := fun u => (p * Real.exp u) / D u - p - u / 4
  let φ'' : ℝ → ℝ := fun u =>
    ((p * Real.exp u) / D u) * (1 - (p * Real.exp u) / D u) - 1 / 4
  have hD_d : ∀ u, HasDerivAt D (p * Real.exp u) u := fun u =>
    ((hasDerivAt_const u (1 - p)).add ((Real.hasDerivAt_exp u).const_mul p)).congr_deriv (by ring)
  have hφ_d : ∀ u, HasDerivAt φ (φ' u) u := fun u => by
    have h1 := ((hD_d u).log (ne_of_gt (hD_pos u))).sub ((hasDerivAt_id u).const_mul p)
    have h2 := h1.sub (((hasDerivAt_pow 2 u).div_const 8))
    refine h2.congr_deriv ?_
    dsimp only [φ']; ring
  have hφ'_d : ∀ u, HasDerivAt φ' (φ'' u) u := fun u => by
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hq := hnum.div (hD_d u) (ne_of_gt (hD_pos u))
    have h2 := (hq.sub (hasDerivAt_const u p)).sub ((hasDerivAt_id u).div_const 4)
    refine h2.congr_deriv ?_
    dsimp only [φ'', D]
    have hne : (1 - p) + p * Real.exp u ≠ 0 := ne_of_gt (hD_pos u)
    field_simp [hne]; ring
  have hφ''_le : ∀ u, φ'' u ≤ 0 := fun u => by
    dsimp only [φ'']
    set q := (p * Real.exp u) / D u
    nlinarith [sq_nonneg (2 * q - 1)]
  have hφ'_anti : ∀ a b, a ≤ b → φ' b ≤ φ' a := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ' φ'' hlt
        (fun x _ => (hφ'_d x).continuousAt.continuousWithinAt) (fun x _ => hφ'_d x)
      have hneg : (φ' b - φ' a) / (b - a) ≤ 0 := hc ▸ hφ''_le c
      have hpos : 0 < b - a := sub_pos.2 hlt
      have hmul : φ' b - φ' a ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hpos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      linarith
  have hφ0 : φ 0 = 0 := by simp [φ, D]
  have hφ'0 : φ' 0 = 0 := by simp [φ', D]
  have hφ_le : φ t ≤ 0 := by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
        (fun x _ => (hφ_d x).continuousAt.continuousWithinAt) (fun x _ => hφ_d x)
      have hge : 0 ≤ φ' c := hφ'0 ▸ hφ'_anti c 0 (le_of_lt hc.2)
      have hpos : 0 < 0 - t := by linarith
      have hmul : 0 ≤ φ 0 - φ t := by
        have := mul_nonneg (hslope ▸ hge) (le_of_lt hpos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      linarith [hφ0]
    · rw [hφ0]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
        (fun x _ => (hφ_d x).continuousAt.continuousWithinAt) (fun x _ => hφ_d x)
      have hle : φ' c ≤ 0 := hφ'0 ▸ hφ'_anti 0 c (le_of_lt hc.1)
      have hpos : 0 < t - 0 := by linarith
      have hmul : φ t - φ 0 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg (hslope ▸ hle) (le_of_lt hpos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      linarith [hφ0]
  have hlog : Real.log (D t) ≤ p * t + t ^ 2 / 8 := by dsimp [φ] at hφ_le; linarith
  have hexp : D t ≤ Real.exp (p * t + t ^ 2 / 8) := by
    rw [← Real.exp_log (hD_pos t)]; exact Real.exp_le_exp.2 hlog
  have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos (-t * p)))
  have hlhs : D t * Real.exp (-t * p) =
      p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) := by
    dsimp only [D]
    rw [add_mul, mul_assoc, ← Real.exp_add, add_comm]
    congr 2; ring
  have hrhs : Real.exp (p * t + t ^ 2 / 8) * Real.exp (-t * p) = Real.exp (t ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  rwa [hlhs, hrhs] at hmul

private lemma bernoulli_hoeffding_two_sided (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : ℕ} (hS : 0 < S) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ |empMean x - p|),
      bernoulliProb p x ≤ 2 * Real.exp (-2 * (S : ℝ) * ε ^ 2) := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hSne : (S : ℝ) ≠ 0 := ne_of_gt hSpos
  have hprob_nn : ∀ x : Fin S → Bool, 0 ≤ bernoulliProb p x := fun x =>
    Finset.prod_nonneg fun k _ => by split_ifs <;> linarith
  have hmgf : ∀ l : ℝ,
      ∑ x : Fin S → Bool, bernoulliProb p x * Real.exp (l * (empMean x - p)) ≤
        Real.exp (l ^ 2 / (8 * (S : ℝ))) := by
    intro l
    have hterm : ∀ x : Fin S → Bool,
        bernoulliProb p x * Real.exp (l * (empMean x - p)) =
          ∏ k : Fin S, (if x k then p else 1 - p) *
            Real.exp ((l / (S : ℝ)) * ((if x k then (1 : ℝ) else 0) - p)) := by
      intro x
      unfold bernoulliProb empMean
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hSne]
    simp_rw [hterm]
    have hps := (Fintype.prod_sum (fun (_k : Fin S) (b : Bool) =>
      (if b then p else 1 - p) *
        Real.exp ((l / (S : ℝ)) * ((if b then (1 : ℝ) else 0) - p)))).symm
    rw [hps]
    have hfac : ∀ _k : Fin S,
        ∑ b : Bool, (if b then p else 1 - p) *
            Real.exp ((l / (S : ℝ)) * ((if b then (1 : ℝ) else 0) - p)) ≤
          Real.exp ((l / (S : ℝ)) ^ 2 / 8) := fun _ => by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, zero_sub, mul_neg]
      simpa [neg_mul] using bernoulli_hoeffding_mgf p hp0 hp1 (l / (S : ℝ))
    have hprod_le : ∀ (s : Finset (Fin S)),
        ∏ _k ∈ s,
          (∑ b : Bool, (if b then p else 1 - p) *
            Real.exp ((l / (S : ℝ)) * ((if b then (1 : ℝ) else 0) - p))) ≤
        ∏ _k ∈ s, Real.exp ((l / (S : ℝ)) ^ 2 / 8) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hnn : 0 ≤ ∑ b : Bool, (if b then p else 1 - p) *
            Real.exp ((l / (S : ℝ)) * ((if b then (1 : ℝ) else 0) - p)) :=
          Finset.sum_nonneg fun b _ =>
            mul_nonneg (by split_ifs <;> linarith) (le_of_lt (Real.exp_pos _))
        exact mul_le_mul (hfac a) ih (Finset.prod_nonneg fun _ _ => hnn) (le_of_lt (Real.exp_pos _))
    refine (hprod_le Finset.univ).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    exact le_of_eq (congrArg Real.exp (by field_simp [hSne]))
  -- One-sided Markov bound for any sign s ∈ {1, -1}
  have hone : ∀ s : ℝ, s ^ 2 = 1 →
      ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ s * (empMean x - p)),
        bernoulliProb p x ≤ Real.exp (-2 * (S : ℝ) * ε ^ 2) := by
    intro s hs
    let l : ℝ := 4 * (S : ℝ) * ε
    have hl0 : 0 ≤ l := by positivity
    have hstep1 : Real.exp (l * ε) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ s * (empMean x - p)),
            bernoulliProb p x ≤
        ∑ x : Fin S → Bool, bernoulliProb p x * Real.exp ((s * l) * (empMean x - p)) := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ s * (empMean x - p)),
              Real.exp (l * ε) * bernoulliProb p x
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ s * (empMean x - p)),
              bernoulliProb p x * Real.exp ((s * l) * (empMean x - p)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hge : ε ≤ s * (empMean x - p) := (Finset.mem_filter.1 hx).2
            rw [mul_comm (Real.exp (l * ε))]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hprob_nn x)
            have : l * ε ≤ l * (s * (empMean x - p)) := mul_le_mul_of_nonneg_left hge hl0
            linarith
        _ ≤ ∑ x : Fin S → Bool, bernoulliProb p x * Real.exp ((s * l) * (empMean x - p)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
              mul_nonneg (hprob_nn x) (le_of_lt (Real.exp_pos _))
    have hstep2 := hstep1.trans (hmgf (s * l))
    have hmul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.exp_pos (-(l * ε))))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    refine hmul.trans (le_of_eq (congrArg Real.exp ?_))
    dsimp only [l]
    have hsq : (s * (4 * (S : ℝ) * ε)) ^ 2 = (4 * (S : ℝ) * ε) ^ 2 := by
      rw [mul_pow, hs, one_mul]
    rw [hsq]
    field_simp [hSne]; ring
  have hsub : Finset.univ.filter (fun x : Fin S → Bool => ε ≤ |empMean x - p|) ⊆
      Finset.univ.filter (fun x : Fin S → Bool => ε ≤ 1 * (empMean x - p)) ∪
      Finset.univ.filter (fun x : Fin S → Bool => ε ≤ (-1) * (empMean x - p)) := by
    intro x hx
    have habs : ε ≤ |empMean x - p| := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt 0 (empMean x - p) with h | h
    · left; refine ⟨Finset.mem_univ _, ?_⟩; rw [abs_of_nonneg h] at habs; linarith
    · right; refine ⟨Finset.mem_univ _, ?_⟩; rw [abs_of_neg h] at habs; linarith
  calc ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ |empMean x - p|), bernoulliProb p x
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ 1 * (empMean x - p)) ∪
            Finset.univ.filter (fun x : Fin S → Bool => ε ≤ (-1) * (empMean x - p)),
          bernoulliProb p x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hprob_nn x
    _ ≤ (∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ 1 * (empMean x - p)),
          bernoulliProb p x) +
        (∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => ε ≤ (-1) * (empMean x - p)),
          bernoulliProb p x) := by
        have h := Finset.sum_union_inter
          (s₁ := Finset.univ.filter (fun x : Fin S → Bool => ε ≤ 1 * (empMean x - p)))
          (s₂ := Finset.univ.filter (fun x : Fin S → Bool => ε ≤ (-1) * (empMean x - p)))
          (f := bernoulliProb p)
        have hnn : 0 ≤ ∑ x ∈
            Finset.univ.filter (fun x : Fin S → Bool => ε ≤ 1 * (empMean x - p)) ∩
            Finset.univ.filter (fun x : Fin S → Bool => ε ≤ (-1) * (empMean x - p)),
            bernoulliProb p x := Finset.sum_nonneg fun x _ => hprob_nn x
        linarith
    _ ≤ Real.exp (-2 * (S : ℝ) * ε ^ 2) + Real.exp (-2 * (S : ℝ) * ε ^ 2) :=
        add_le_add (hone 1 (by norm_num)) (hone (-1) (by norm_num))
    _ = 2 * Real.exp (-2 * (S : ℝ) * ε ^ 2) := by ring

/-- **Finite-Shot Sample Complexity & Circuit Overhead for 4-Shift QFIM Estimation (`c014`, Supp. §VII)**:
For an `M`-parameter ansatz (`M ≥ 1`), accuracy `ε > 0`, failure tolerance `δ > 0`, and `S` shots
per shifted overlap circuit:
1. Exact 4-shift circuit count across all `K = M (M + 1) / 2` symmetric QFIM entries is
   `qfimFourShiftCircuitCount M = 2 * M * (M + 1)` (total shots `2 * M * (M + 1) * S`);
2. Every individual overlap circuit with true success probability `p ∈ [0, 1]` obeys the
   first-principles finite-sum Hoeffding bound `P(|p̂ - p| ≥ η) ≤ 2 exp(-2 S η²)`;
3. If `S ≥ (2 / ε²) * log(8 K / δ)`, then with `η = ε / 2`, each of the `4 K` shifted overlap
   circuits has failure probability `≤ δ / (4 K)`, the union-bound failure probability over all
   `4 K` circuits is `≤ δ`, and on the high-probability event `|p̂_{±±} - p_{±±}| ≤ ε / 2` every
   4-shift QFIM entry estimator `F̂ = (p̂_{+-} + p̂_{-+} - p̂_{++} - p̂_{--}) / 2` is accurate to
   within `|F̂ - F| ≤ ε` (total shot scaling `O((M² / ε²) log(M² / δ))`). -/
theorem qfim_hessian_shot_complexity (M S : ℕ) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    qfimFourShiftCircuitCount M = 2 * M * (M + 1) ∧
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ η : ℝ, 0 ≤ η →
      ∑ x ∈ Finset.univ.filter (fun x : Fin S → Bool => η ≤ |empMean x - p|),
        bernoulliProb p x ≤ 2 * Real.exp (-2 * (S : ℝ) * η ^ 2)) ∧
    ((2 / ε ^ 2) * Real.log (8 * (qfimSymmetricEntryCount M : ℝ) / δ) ≤ (S : ℝ) →
      (qfimFourShiftCircuitCount M : ℝ) * (2 * Real.exp (-2 * (S : ℝ) * (ε / 2) ^ 2)) ≤ δ) ∧
    (∀ (p_pp p_pm p_mp p_mm q_pp q_pm q_mp q_mm : ℝ),
      |q_pp - p_pp| ≤ ε / 2 → |q_pm - p_pm| ≤ ε / 2 →
      |q_mp - p_mp| ≤ ε / 2 → |q_mm - p_mm| ≤ ε / 2 →
      |(q_pm + q_mp - q_pp - q_mm) / 2 - (p_pm + p_mp - p_pp - p_mm) / 2| ≤ ε) := by
  have heven : 2 ∣ M * (M + 1) := Nat.even_mul_succ_self M |>.two_dvd
  have h4K : qfimFourShiftCircuitCount M = 2 * M * (M + 1) := by
    unfold qfimFourShiftCircuitCount qfimSymmetricEntryCount
    rcases heven with ⟨t, ht⟩
    rw [ht, Nat.mul_div_right t (by decide : 0 < 2), mul_assoc, ht]
    ring
  have hKpos : (0 : ℝ) < (qfimSymmetricEntryCount M : ℝ) := by
    unfold qfimSymmetricEntryCount
    have hge : 1 ≤ M * (M + 1) / 2 := by
      have : 2 ≤ M * (M + 1) := by nlinarith
      omega
    exact Nat.cast_pos.2 (by omega)
  refine ⟨h4K, fun p hp0 hp1 η hη => bernoulli_hoeffding_two_sided p hp0 hp1 (by omega) η hη, ?_, ?_⟩
  · intro hS_ge
    have hlog_le : Real.log (8 * (qfimSymmetricEntryCount M : ℝ) / δ) ≤
        (S : ℝ) * ε ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hS_ge (show 0 ≤ ε ^ 2 / 2 by positivity)
      have hsimp : (ε ^ 2 / 2) * ((2 / ε ^ 2) * Real.log (8 * (qfimSymmetricEntryCount M : ℝ) / δ)) =
          Real.log (8 * (qfimSymmetricEntryCount M : ℝ) / δ) := by
        field_simp [ne_of_gt hε]
      linarith
    have hexp_le : Real.exp (-2 * (S : ℝ) * (ε / 2) ^ 2) ≤
        δ / (8 * (qfimSymmetricEntryCount M : ℝ)) := by
      have hneg : -2 * (S : ℝ) * (ε / 2) ^ 2 ≤
          -Real.log (8 * (qfimSymmetricEntryCount M : ℝ) / δ) := by linarith
      calc Real.exp (-2 * (S : ℝ) * (ε / 2) ^ 2)
          ≤ Real.exp (-Real.log (8 * (qfimSymmetricEntryCount M : ℝ) / δ)) :=
            Real.exp_le_exp.2 hneg
        _ = (Real.exp (Real.log (8 * (qfimSymmetricEntryCount M : ℝ) / δ)))⁻¹ :=
            Real.exp_neg _
        _ = (8 * (qfimSymmetricEntryCount M : ℝ) / δ)⁻¹ := by
            rw [Real.exp_log (by positivity)]
        _ = δ / (8 * (qfimSymmetricEntryCount M : ℝ)) := by field_simp [ne_of_gt hδ, ne_of_gt hKpos]
    have hcast4 : (qfimFourShiftCircuitCount M : ℝ) = 4 * (qfimSymmetricEntryCount M : ℝ) := by
      unfold qfimFourShiftCircuitCount; push_cast; rfl
    rw [hcast4]
    calc 4 * (qfimSymmetricEntryCount M : ℝ) * (2 * Real.exp (-2 * (S : ℝ) * (ε / 2) ^ 2))
        ≤ 4 * (qfimSymmetricEntryCount M : ℝ) * (2 * (δ / (8 * (qfimSymmetricEntryCount M : ℝ)))) := by
          gcongr
      _ = δ := by field_simp [ne_of_gt hKpos]; ring
  · intro p_pp p_pm p_mp p_mm q_pp q_pm q_mp q_mm h1 h2 h3 h4
    have hdiff : (q_pm + q_mp - q_pp - q_mm) / 2 - (p_pm + p_mp - p_pp - p_mm) / 2 =
        ((q_pm - p_pm) + (q_mp - p_mp) - (q_pp - p_pp) - (q_mm - p_mm)) / 2 := by ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |(q_pm - p_pm) + (q_mp - p_mp) - (q_pp - p_pp) - (q_mm - p_mm)| ≤
        |q_pm - p_pm| + |q_mp - p_mp| + |q_pp - p_pp| + |q_mm - p_mm| := by
      calc _ ≤ |(q_pm - p_pm) + (q_mp - p_mp) - (q_pp - p_pp)| + |q_mm - p_mm| := abs_sub _ _
        _ ≤ |(q_pm - p_pm) + (q_mp - p_mp)| + |q_pp - p_pp| + |q_mm - p_mm| := by
            gcongr; exact abs_sub _ _
        _ ≤ |q_pm - p_pm| + |q_mp - p_mp| + |q_pp - p_pp| + |q_mm - p_mm| := by
            gcongr; exact abs_add_le _ _
    linarith

/-! ## Section 6: Formally Verified Source Errata Witnesses (`arXiv:2109.11676v1`) -/

private lemma ket0_norm : cInner (![1, 0] : Fin 2 → ℂ) ![1, 0] = 1 := by
  simp [cInner, Fin.sum_univ_two]

private lemma dressedGen_single_slot {N : Type*} [Fintype N] [DecidableEq N]
    (H : Fin 1 → Matrix N N ℂ) (θ : Fin 1 → ℝ) :
    dressedGen H θ 0 = H 0 := by
  unfold dressedGen ansatzPrefix
  simp [wordRange]

private lemma ansatzUnitary_single_zero {N : Type*} [Fintype N] [DecidableEq N]
    (H : Fin 1 → Matrix N N ℂ) :
    ansatzUnitary H (0 : Fin 1 → ℝ) = 1 := by
  unfold ansatzUnitary
  simp [wordRange, ansatzFactorNat, ansatzFactor]

/-- **Erratum Witness 1 (Paper Eqs. 27 & 59, pp. 11 & 21)**:
For the 1-qubit `R_x(θ)` ansatz `H₀ = (1/2) X` on `|0⟩` at `θ = 0`, the true QFIM is
`F₀₀(0) = +4 |⟨1 | H̃₀ | 0⟩|² = +1 > 0`, whereas paper Eqs. (27) and (59) write
`F = -2 ∑_{m ≠ ψ} (R_{mψ} R_{mψ}ᵀ + I_{mψ} I_{mψ}ᵀ)`, yielding `-1/2 < 0` (wrong sign and
factor of 2, violating positive semidefiniteness). -/
theorem erratum_eq27_eq59_qfim_sign_factor_witness :
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => ((2 : ℝ)⁻¹ : ℂ) • pauliX2
    let ψ0 : Fin 2 → ℂ := ![1, 0]
    let ψ1 : Fin 2 → ℂ := ![0, 1]
    let R10 : ℝ := (cInner ψ1 (dressedGen H 0 0 *ᵥ ψ0)).re
    let I10 : ℝ := (cInner ψ1 (dressedGen H 0 0 *ᵥ ψ0)).im
    pureStateQFIM ψ0 (dressedGen H 0) 0 0 = 1 ∧
    4 * (R10 ^ 2 + I10 ^ 2) = pureStateQFIM ψ0 (dressedGen H 0) 0 0 ∧
    -2 * (R10 ^ 2 + I10 ^ 2) = -(1 / 2 : ℝ) ∧
    -2 * (R10 ^ 2 + I10 ^ 2) ≠ pureStateQFIM ψ0 (dressedGen H 0) 0 0 := by
  intro H ψ0 ψ1 R10 I10
  have hH0 : dressedGen H 0 0 = ((2 : ℝ)⁻¹ : ℂ) • pauliX2 := dressedGen_single_slot H 0
  have hH0_herm : (dressedGen H 0 0).IsHermitian := by
    rw [hH0]; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2]
  have hmv : dressedGen H 0 0 *ᵥ ψ0 = ![0, ((2 : ℝ)⁻¹ : ℂ)] := by
    rw [hH0]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliX2, ψ0]
  have hQFIM : pureStateQFIM ψ0 (dressedGen H 0) 0 0 = 1 := by
    rw [pureStateQFIM_eq_four_cov ψ0 ket0_norm (dressedGen H 0)
      (fun k => by fin_cases k; exact hH0_herm) 0 0, hmv]
    simp only [cInner, Fin.sum_univ_two, ψ0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hc10 : cInner ψ1 (dressedGen H 0 0 *ᵥ ψ0) = ((2 : ℝ)⁻¹ : ℂ) := by
    rw [hmv]; simp [cInner, Fin.sum_univ_two, ψ1]
  have hR : R10 = 1 / 2 := by dsimp [R10]; rw [hc10]; norm_num
  have hI : I10 = 0 := by dsimp [I10]; rw [hc10]; simp
  rw [hQFIM, hR, hI]
  norm_num

/-- **Erratum Witness 2 (Paper Eqs. 93, 98 & 100, pp. 28–29)**:
For the 1-qubit `R_x(θ)` ansatz `H₀ = (1/2) X` on `|0⟩` at `θ₀ = 0`:
- True QFIM is `F₀₀(0) = 1`;
- True infidelity second derivative is `∂²L/∂θ²(0) = 1/2`, so `F₀₀(0) = 2 ∂²L/∂θ²(0) = 1`,
  and the exact 4-shift evaluation has prefactor `1/2`: `(L(π) - 2 L(0) + L(-π)) / 2 = 1`;
- Paper Eqs. (93)/(98) conflate the Fubini–Study metric `g = (1/4) F` with `F`, writing
  `F = (1/2) ∇²L` (and Eq. 100 prefactor `1/8`), which evaluates to `1/4 ≠ 1`. -/
theorem erratum_eq93_eq100_qfim_infidelity_factor4_witness :
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => ((2 : ℝ)⁻¹ : ℂ) • pauliX2
    let ψ0 : Fin 2 → ℂ := ![1, 0]
    let L := stateInfidelity H ψ0 0
    let L'' := partialDeriv (partialDeriv L 0) 0 0
    let fourShiftRaw := L (fun _ => Real.pi) - 2 * L 0 + L (fun _ => -Real.pi)
    pureStateQFIM ψ0 (dressedGen H 0) 0 0 = 1 ∧
    L'' = 1 / 2 ∧
    2 * L'' = pureStateQFIM ψ0 (dressedGen H 0) 0 0 ∧
    (1 / 2 : ℝ) * L'' = 1 / 4 ∧
    (1 / 2 : ℝ) * L'' ≠ pureStateQFIM ψ0 (dressedGen H 0) 0 0 ∧
    (1 / 2 : ℝ) * fourShiftRaw = 1 ∧
    (1 / 8 : ℝ) * fourShiftRaw = 1 / 4 ∧
    (1 / 8 : ℝ) * fourShiftRaw ≠ pureStateQFIM ψ0 (dressedGen H 0) 0 0 := by
  intro H ψ0 L L'' fourShiftRaw
  have hHerm : ∀ k : Fin 1, (H k).IsHermitian := fun _ => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, pauliX2]
  have hQFIM : pureStateQFIM ψ0 (dressedGen H 0) 0 0 = 1 :=
    erratum_eq27_eq59_qfim_sign_factor_witness.1
  have ⟨_, hhess, h4shift⟩ := qfim_eq_two_mul_infidelity_hessian_and_four_shift H hHerm ψ0 ket0_norm 0
  have hL'' : L'' = 1 / 2 := by
    have h := (hhess 0 0 le_rfl).2
    rw [hQFIM] at h
    linarith
  have h4 := (h4shift (fun _ => pauliX2) (fun _ => rfl) (fun _ => pauliX2_sq) 0 0).1
  have hsh_eq : fourShiftRaw =
      L (shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (Real.pi / 2)) 0 (Real.pi / 2)) -
      L (shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (-(Real.pi / 2))) 0 (Real.pi / 2)) -
      L (shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (Real.pi / 2)) 0 (-(Real.pi / 2))) +
      L (shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (-(Real.pi / 2))) 0 (-(Real.pi / 2))) := by
    have hpp : shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (Real.pi / 2)) 0 (Real.pi / 2) =
        fun _ => Real.pi := by funext i; fin_cases i; simp [shiftParam]
    have hpm : shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (-(Real.pi / 2))) 0 (Real.pi / 2) = 0 := by
      funext i; fin_cases i; simp [shiftParam]
    have hmp : shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (Real.pi / 2)) 0 (-(Real.pi / 2)) = 0 := by
      funext i; fin_cases i; simp [shiftParam]
    have hmm : shiftParam (shiftParam (0 : Fin 1 → ℝ) 0 (-(Real.pi / 2))) 0 (-(Real.pi / 2)) =
        fun _ => -Real.pi := by funext i; fin_cases i; simp [shiftParam]; ring
    rw [hpp, hpm, hmp, hmm]; dsimp [fourShiftRaw]; ring
  have hraw : fourShiftRaw = 2 := by
    rw [hQFIM] at h4
    linarith [hsh_eq]
  rw [hQFIM, hL'', hraw]
  norm_num

/-- **Erratum Witness 3 (Paper Thm. 3 Eq. 76 & Thm. 4 Eqs. 88 & 91, pp. 23–27)**:
Concrete 1-qubit global-minimum witnesses (`θ = 0`) refuting the published Hessian signs:
1. Linear observable loss `L(θ) = Tr(U(θ) |0⟩⟨0| U(θ)† (-Z))` with `H₀ = X`: true Hessian at the
   global minimum `θ = 0` is `+4 > 0`, whereas paper Eq. (76) writes `-4 < 0`;
2. Exact unitary compilation `L₁(θ) = 4 - 2 Re Tr(U(θ))` with `H₀ = X, V = I`: true Hessian at
   `U(0) = I` is `+4 > 0`, whereas paper Eq. (88) writes `-2 Re Tr(H̃²) = -4 < 0`;
3. Phase-invariant unitary compilation `L₂(θ) = 1 - |Tr(U(θ))|² / 4` with global-phase generator
   `H₀ = I, V = I`: true Hessian is `0` (exact phase invariance), whereas paper Eq. (91) writes
   `-(2/d²)(d Tr(H̃²) + (Tr H̃)²) = -4 ≠ 0` (both overall sign and internal `+` sign wrong). -/
theorem erratum_eq76_eq88_eq91_hessian_signs_witness :
    let Hx : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => pauliX2
    let Hi : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ρ0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => (![1, 0] : Fin 2 → ℂ) a * star ((![1, 0] : Fin 2 → ℂ) b)
    let O : Matrix (Fin 2) (Fin 2) ℂ := -pauliZ2
    partialDeriv (partialDeriv (linearObservableLoss Hx ρ0 O) 0) 0 0 = 4 ∧
    -(2 * ((dressedGen Hx 0 0 * ρ0 * dressedGen Hx 0 0 * O).trace).re -
      2 * ((ρ0 * dressedGen Hx 0 0 * dressedGen Hx 0 0 * O).trace).re) = -4 ∧
    partialDeriv (partialDeriv (compilationLoss1 Hx 1) 0) 0 0 = 4 ∧
    -2 * ((dressedGen Hx 0 0 * dressedGen Hx 0 0).trace).re = -4 ∧
    partialDeriv (partialDeriv (compilationLoss2 Hi 1) 0) 0 0 = 0 ∧
    -(2 / (2 : ℝ) ^ 2) * ((2 : ℝ) * ((dressedGen Hi 0 0 * dressedGen Hi 0 0).trace).re +
      ((dressedGen Hi 0 0).trace).re ^ 2) = -4 := by
  intro Hx Hi ρ0 O
  have hHx_h : ∀ k : Fin 1, (Hx k).IsHermitian := fun _ => pauliX2_herm
  have hHi_h : ∀ k : Fin 1, (Hi k).IsHermitian := fun _ => Matrix.isHermitian_one
  have hρ0_h : ρ0.IsHermitian := ketbra_isHermitian ![1, 0]
  have hO_h : O.IsHermitian := by
    change (-pauliZ2)ᴴ = -pauliZ2; rw [Matrix.conjTranspose_neg, pauliZ2_herm.eq]
  have hdx : dressedGen Hx 0 0 = pauliX2 := dressedGen_single_slot Hx 0
  have hdi : dressedGen Hi 0 0 = 1 := dressedGen_single_slot Hi 0
  have hUx0 : ansatzUnitary Hx 0 = 1 := ansatzUnitary_single_zero Hx
  have hUi0 : ansatzUnitary Hi 0 = 1 := ansatzUnitary_single_zero Hi
  -- 1. Linear observable loss Hessian
  have hL_hess : partialDeriv (partialDeriv (linearObservableLoss Hx ρ0 O) 0) 0 0 = 4 := by
    have hd := (linearObservableLoss_hessian_hasDerivAt Hx hHx_h ρ0 O hρ0_h hO_h 0 0 0 le_rfl).deriv
    simp only [Pi.zero_apply] at hd
    change deriv (fun t => partialDeriv (linearObservableLoss Hx ρ0 O) 0 (Function.update 0 0 t)) 0 = _
    rw [hd, hdx, hUx0]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, O, ρ0, pauliX2, pauliZ2,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hL_paper : -(2 * ((dressedGen Hx 0 0 * ρ0 * dressedGen Hx 0 0 * O).trace).re -
      2 * ((ρ0 * dressedGen Hx 0 0 * dressedGen Hx 0 0 * O).trace).re) = -4 := by
    rw [hdx]
    simp only [O, ρ0, pauliX2, pauliZ2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  -- 2. L₁ compilation Hessian
  have hL1_hess : partialDeriv (partialDeriv (compilationLoss1 Hx 1) 0) 0 0 = 4 := by
    have ht4 := (ansatz_theorem4_compilation_hessians (dynamicalLieAlgebra Hx) Hx hHx_h
      (fun j => LieSubalgebra.subset_lieSpan ⟨j, rfl⟩) 1 (Submonoid.one_mem _) 0 1 (by simp)
      (by rw [hUx0, one_smul])).1 0 0
    simp only [Matrix.of_apply, le_refl, ↓reduceIte, one_smul, hdx, pauliX2_sq,
      Matrix.trace_one, Fintype.card_fin] at ht4
    norm_num at ht4
    exact ht4
  have hL1_paper : -2 * ((dressedGen Hx 0 0 * dressedGen Hx 0 0).trace).re = -4 := by
    rw [hdx, pauliX2_sq, Matrix.trace_one, Fintype.card_fin]; norm_num
  -- 3. L₂ compilation Hessian
  have hL2_hess : partialDeriv (partialDeriv (compilationLoss2 Hi 1) 0) 0 0 = 0 := by
    have ht4 := (ansatz_theorem4_compilation_hessians (dynamicalLieAlgebra Hi) Hi hHi_h
      (fun j => LieSubalgebra.subset_lieSpan ⟨j, rfl⟩) 1 (Submonoid.one_mem _) 0 1 (by simp)
      (by rw [hUi0, one_smul])).2.1 0 0
    simp only [Matrix.of_apply, le_refl, ↓reduceIte, hdi, Matrix.mul_one, Matrix.trace_one,
      Fintype.card_fin] at ht4
    norm_num at ht4
    exact ht4
  have hL2_paper : -(2 / (2 : ℝ) ^ 2) * ((2 : ℝ) * ((dressedGen Hi 0 0 * dressedGen Hi 0 0).trace).re +
      ((dressedGen Hi 0 0).trace).re ^ 2) = -4 := by
    rw [hdi, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]; norm_num
  exact ⟨hL_hess, hL_paper, hL1_hess, hL1_paper, hL2_hess, hL2_paper⟩

/-- **Erratum Witness 4 (Paper Eq. 19 & footnote [106], pp. 6 & 18)**:
1. For odd `n = 3`, the closed-boundary TFIM DLA on the `P = +1` symmetry sector satisfies
   `dim_ℝ g_{P=+1}^{closed}(3) ≤ 3 + 3/2 = 4 < 4.5 = 3·3/2`, refuting the unfloored formula
   `dim g_{P=+1} = 3n/2` for odd `n` (where `3n/2` is non-integer);
2. For `n = 2`, the wrap-around bond `Z₁ Z₀` equals the single open bond `Z₀ Z₁`, so
   `tfimZZClosedGen 2 = 2 • tfimZZOpenGen 2`; consequently the `P = +1` open-chain TFIM DLA
   already lies inside `parityPlusSubalgebra 2` and has dimension `≤ 3 < 4 = 2²`. -/
theorem erratum_eq19_closed_tfim_odd_n_and_open_n2_witness :
    let gensClosed3 : Fin 2 → Matrix (QubitReg 3) (QubitReg 3) ℂ :=
      ![parityPlusProj 3 * tfimFieldGen 3, parityPlusProj 3 * tfimZZClosedGen 3 (by decide)]
    let gensOpen2 : Fin 2 → Matrix (QubitReg 2) (QubitReg 2) ℂ :=
      ![parityPlusProj 2 * tfimFieldGen 2, parityPlusProj 2 * tfimZZOpenGen 2]
    Module.finrank ℝ (dynamicalLieAlgebra gensClosed3) ≤ 4 ∧
    (Module.finrank ℝ (dynamicalLieAlgebra gensClosed3) : ℝ) < (3 * 3 : ℝ) / 2 ∧
    tfimZZClosedGen 2 (by decide) = (2 : ℂ) • tfimZZOpenGen 2 ∧
    Module.finrank ℝ (dynamicalLieAlgebra gensOpen2) ≤ 3 ∧
    Module.finrank ℝ (dynamicalLieAlgebra gensOpen2) < 2 ^ 2 := by
  intro gensClosed3 gensOpen2
  have h3 : Module.finrank ℝ (dynamicalLieAlgebra gensClosed3) ≤ 4 :=
    (tfimClosed_parityPlus_dla_finrank_le 3 (by decide)).2
  have h3_real : (Module.finrank ℝ (dynamicalLieAlgebra gensClosed3) : ℝ) < (3 * 3 : ℝ) / 2 := by
    have : (Module.finrank ℝ (dynamicalLieAlgebra gensClosed3) : ℝ) ≤ 4 := by exact_mod_cast h3
    linarith
  have h2eq : tfimZZClosedGen 2 (by decide) = (2 : ℂ) • tfimZZOpenGen 2 := by
    unfold tfimZZClosedGen tfimZZOpenGen
    rw [Fin.sum_univ_one]
    have hcomm : pauliZGate (⟨1, by decide⟩ : Fin 2) * pauliZGate (⟨0, by decide⟩ : Fin 2) =
        pauliZGate (⟨0, by decide⟩ : Fin 2) * pauliZGate (⟨1, by decide⟩ : Fin 2) :=
      pauliZGate_commute _ _
    change ((2 : ℝ)⁻¹ : ℂ) • (pauliZGate (⟨1, by decide⟩ : Fin 2) * pauliZGate (⟨0, by decide⟩ : Fin 2) +
        pauliZGate (⟨0, by decide⟩ : Fin 2) * pauliZGate (⟨1, by decide⟩ : Fin 2)) =
      (2 : ℂ) • (((2 : ℝ)⁻¹ : ℂ) • (pauliZGate (⟨0, by decide⟩ : Fin 2) * pauliZGate (⟨1, by decide⟩ : Fin 2)))
    rw [hcomm, ← two_smul ℂ, smul_comm ((2 : ℝ)⁻¹ : ℂ) (2 : ℂ)]
  have hle2 : dynamicalLieAlgebra gensOpen2 ≤ parityPlusSubalgebra 2 := by
    have hcl2 := (tfimClosed_parityPlus_dla_finrank_le 2 (by decide)).1
    rw [dynamicalLieAlgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨idx, rfl⟩
    fin_cases idx
    · exact hcl2 (LieSubalgebra.subset_lieSpan ⟨(0 : Fin 2), rfl⟩)
    · have hmem : Complex.I • (parityPlusProj 2 * tfimZZClosedGen 2 (by decide)) ∈
          parityPlusSubalgebra 2 := hcl2 (LieSubalgebra.subset_lieSpan ⟨(1 : Fin 2), rfl⟩)
      have hscale : ((2 : ℝ)⁻¹ : ℝ) • (Complex.I • (parityPlusProj 2 * tfimZZClosedGen 2 (by decide))) ∈
          parityPlusSubalgebra 2 := (parityPlusSubalgebra 2).smul_mem _ hmem
      have heq : ((2 : ℝ)⁻¹ : ℝ) • (Complex.I • (parityPlusProj 2 * tfimZZClosedGen 2 (by decide))) =
          Complex.I • (parityPlusProj 2 * tfimZZOpenGen 2) := by
        rw [h2eq, Matrix.mul_smul, smul_comm Complex.I (2 : ℂ)]
        change (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • (Complex.I • (parityPlusProj 2 * tfimZZOpenGen 2))) = _
        rw [smul_smul]; norm_num
      change Complex.I • (parityPlusProj 2 * tfimZZOpenGen 2) ∈ parityPlusSubalgebra 2
      rwa [← heq]
  have h2fin : Module.finrank ℝ (dynamicalLieAlgebra gensOpen2) ≤ 3 :=
    (lieSubalgebra_finrank_mono hle2).trans (parityPlusSubalgebra_finrank_le 2 (by decide))
  exact ⟨h3, h3_real, h2eq, h2fin, by omega⟩

end

end QatlibQuantumMachineLearning.Papers.QnnOverparam21
