module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabularyDefs
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.BornDistribution
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-
Overlap-kernel circuit identities and Eq. (7) observable/projector erratum audit for
Slabbert, Lourens, and Petruccione (arXiv:2309.15592v1),
"Pulsar Classification: Comparing Quantum Convolutional Neural Networks and Quantum Support Vector Machines".
-/

namespace QatlibQuantumMachineLearning.Papers.PulsarQCNN23

open scoped Matrix BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

/-- Paper Eq. (5) (p. 5, `c001`): `R_Y†(x') R_Y(x) |0⟩ = exp(-i ((x - x') / 2) σ_Y) |0⟩`,
where `R_Y(t) = HamiltonianEvolution pauliYBool (t / 2)` and `|0⟩ = Ket false`. -/
def Eq5RYCompositionStatement : Prop :=
  ∀ (_i : Fin 8) (x x' : ℝ),
    ApplyGate (HamiltonianEvolution pauliYBool (x' / 2))ᴴ
        (ApplyGate (HamiltonianEvolution pauliYBool (x / 2)) (Ket false)) =
      ApplyGate (HamiltonianEvolution pauliYBool ((x - x') / 2)) (Ket false)

/-- Eq. (5) (p. 5, `c001`): single-qubit `R_Y` conjugate rotation composition on `|0⟩`. -/
theorem ry_conjugate_product_ket0 : Eq5RYCompositionStatement := by
  intro _i x x'
  have hY : pauliYBool.IsHermitian := by
    show pauliYBoolᴴ = pauliYBool
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliYBool, Matrix.conjTranspose_apply]
  have hconj : (HamiltonianEvolution pauliYBool (x' / 2))ᴴ =
      HamiltonianEvolution pauliYBool (-(x' / 2)) := by
    unfold HamiltonianEvolution
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hY.eq]
    congr 2
    simp [RCLike.star_def, Complex.ofReal_neg]
  rw [← applyGate_mul, hconj, ← hamiltonianEvolution_add,
    show -(x' / 2) + x / 2 = (x - x') / 2 by ring]

namespace OverlapCircuit

/-- Single-qubit Pauli Y matrix `σ_Y` in the computational basis (`false` = `|0⟩`, `true` = `|1⟩`). -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool =>
    if a then (if b then (0 : ℂ) else Complex.I) else (if b then -Complex.I else 0)

/-- Single-qubit rotation `R_Y(x) = exp(-i (x/2) σ_Y)` via `HamiltonianEvolution`. -/
noncomputable def ryY (x : ℝ) : Matrix Bool Bool ℂ :=
  HamiltonianEvolution pauliY (x / 2)

/-- Eight-qubit angle embedding `S(x⃗) = ⊗_i R_Y(x_i)` on `Reg 8`. -/
noncomputable def angleEmbed (x : Fin 8 → ℝ) : Matrix (Reg 8) (Reg 8) ℂ :=
  Matrix.of fun a b : Reg 8 => ∏ i : Fin 8, ryY (x i) (a i) (b i)

/-- Pure-state density matrix `|ψ⟩⟨ψ|`. -/
noncomputable def densityMatrix (ψ : QState (Reg 8)) : Matrix (Reg 8) (Reg 8) ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Initial 8-qubit all-zero projector `P_0 = |00…0⟩⟨00…0|`. -/
noncomputable def zeroProjector : Matrix (Reg 8) (Reg 8) ℂ :=
  densityMatrix (Ket (ZeroStr 8))

/-- State `|ψ(x⃗, x⃗′)⟩ = S†(x⃗′) S(x⃗) |00…0⟩` of Eq. (6). -/
noncomputable def finalState (x x' : Fin 8 → ℝ) : QState (Reg 8) :=
  ApplyGate ((angleEmbed x')ᴴ * angleEmbed x) (Ket (ZeroStr 8))

/-- Source claim `c002` (Eqs. (6), (8), Fig. 2, pp. 5–6): sequential circuit evaluation,
all-zero Born probability, `MeasureProb`, projector expectation, and trace overlap forms. -/
def OverlapCircuitStatement : Prop :=
  ∀ x x' : Fin 8 → ℝ,
    finalState x x' =
        ApplyGate (angleEmbed x')ᴴ (ApplyGate (angleEmbed x) (Ket (ZeroStr 8))) ∧
      ‖Inner (Ket (ZeroStr 8))
          (ApplyGate ((angleEmbed x')ᴴ * angleEmbed x) (Ket (ZeroStr 8)))‖ ^ 2 =
        BornProb (finalState x x') (ZeroStr 8) ∧
      BornProb (finalState x x') (ZeroStr 8) =
        MeasureProb (finalState x x') {ZeroStr 8} ∧
      BornProb (finalState x x') (ZeroStr 8) =
        (Inner (finalState x x') (ApplyGate zeroProjector (finalState x x'))).re ∧
      BornProb (finalState x x') (ZeroStr 8) =
        (Matrix.trace (densityMatrix (finalState x x') * zeroProjector)).re ∧
      (Matrix.trace (densityMatrix (finalState x x') * zeroProjector)).re =
        (Matrix.trace (zeroProjector * densityMatrix (finalState x x'))).re

/-- Literal scalar value of printed Eq. (7) (p. 5):
`⟨00…0| S(x⃗′) S†(x⃗) Ô S†(x⃗′) S(x⃗) |00…0⟩`. -/
noncomputable def eq7 (x x' : Fin 8 → ℝ) (O : Matrix (Reg 8) (Reg 8) ℂ) : ℂ :=
  Inner (Ket (ZeroStr 8))
    (ApplyGate (angleEmbed x' * (angleEmbed x)ᴴ * O * (angleEmbed x')ᴴ * angleEmbed x)
      (Ket (ZeroStr 8)))

/-- Literal scalar value of Eq. (8) (p. 5): `|⟨00…0| S†(x⃗′) S(x⃗) |00…0⟩|²`. -/
noncomputable def eq8 (x x' : Fin 8 → ℝ) : ℝ :=
  ‖Inner (Ket (ZeroStr 8))
    (ApplyGate ((angleEmbed x')ᴴ * angleEmbed x) (Ket (ZeroStr 8)))‖ ^ 2

/-- Rank-one initial-state projector `P_0 = |00…0⟩⟨00…0|` used to repair Eq. (7). -/
def P_0mat : Matrix (Reg 8) (Reg 8) ℂ :=
  Matrix.of fun a b : Reg 8 => if a = ZeroStr 8 ∧ b = ZeroStr 8 then (1 : ℂ) else 0

/-- Literal general-observable reading of Eq. (7) = Eq. (8) (`c003`). -/
def Eq7GeneralObservableStatement : Prop :=
  ∀ (x x' : Fin 8 → ℝ) (O : Matrix (Reg 8) (Reg 8) ℂ), O.IsHermitian →
    eq7 x x' O = (eq8 x x' : ℂ)

/-- Repaired Eq. (7) specialized to `Ô = P_0mat = |00…0⟩⟨00…0|` (`c003`, restricted). -/
def Candidate : Prop :=
  ∀ x x' : Fin 8 → ℝ, eq7 x x' P_0mat = (eq8 x x' : ℂ)

private lemma inner_ket_left (z : Reg 8) (φ : QState (Reg 8)) :
    Inner (Ket z) φ = φ z := by
  rw [inner_apply, Finset.sum_eq_single z]
  · simp
  · intro k _ hk
    simp [Ket, hk]
  · simp

private lemma starRingEnd_mul_self_re (c : ℂ) :
    ((starRingEnd ℂ) c * c).re = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma applyGate_zeroProjector_apply (ψ : QState (Reg 8)) (k : Reg 8) :
    ApplyGate zeroProjector ψ k = Ket (ZeroStr 8) k * ψ (ZeroStr 8) := by
  simp only [ApplyGate, zeroProjector, densityMatrix, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single (ZeroStr 8)]
  · simp
  · intro b _ hb
    simp [Ket, hb]
  · simp

private lemma inner_zeroProjector (ψ : QState (Reg 8)) :
    Inner ψ (ApplyGate zeroProjector ψ) = (starRingEnd ℂ) (ψ (ZeroStr 8)) * ψ (ZeroStr 8) := by
  rw [inner_apply]
  simp only [applyGate_zeroProjector_apply]
  rw [Finset.sum_eq_single (ZeroStr 8)]
  · simp
  · intro k _ hk
    simp [Ket, hk]
  · simp

private lemma trace_densityMatrix_zeroProjector (ψ : QState (Reg 8)) :
    Matrix.trace (densityMatrix ψ * zeroProjector) =
      (starRingEnd ℂ) (ψ (ZeroStr 8)) * ψ (ZeroStr 8) := by
  have hentry : ∀ i : Reg 8, (densityMatrix ψ * zeroProjector) i i =
      (ψ i * star (ψ (ZeroStr 8))) * star (Ket (ZeroStr 8) i) := by
    intro i
    rw [Matrix.mul_apply]
    simp only [densityMatrix, zeroProjector, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single (ZeroStr 8)]
    · simp
    · intro b _ hb
      simp [Ket, hb]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, hentry]
  rw [Finset.sum_eq_single (ZeroStr 8)]
  · simp only [ket_self, star_one, mul_one, starRingEnd_apply]
    ring
  · intro i _ hi
    simp [Ket, hi]
  · simp


private def uMat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool => if a then (if b then -Complex.I else Complex.I) else 1

private noncomputable def vMat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool =>
    if a then (if b then Complex.I / 2 else 1 / 2) else (if b then -Complex.I / 2 else 1 / 2)

private lemma uMat_mul_vMat : uMat * vMat = 1 := by
  ext a b
  cases a <;> cases b <;> simp [uMat, vMat, Matrix.mul_apply]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

private lemma vMat_mul_uMat : vMat * uMat = 1 := by
  ext a b
  cases a <;> cases b <;> simp [uMat, vMat, Matrix.mul_apply]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

private def conjHom (U V : Matrix Bool Bool ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    Matrix Bool Bool ℂ →+* Matrix Bool Bool ℂ where
  toFun M := U * M * V
  map_one' := by rw [mul_one, hUV]
  map_mul' M N := by
    simp only [mul_assoc]
    rw [← mul_assoc V U, hVU, one_mul]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

open scoped Matrix.Norms.Operator in
private lemma exp_conj_mat (U V D : Matrix Bool Bool ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    NormedSpace.exp (U * D * V) = U * NormedSpace.exp D * V := by
  have hf : Continuous ⇑(conjHom U V hUV hVU) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (NormedSpace.map_exp (conjHom U V hUV hVU) hf D).symm

private lemma ryY_eq (x : ℝ) :
    ryY x = Matrix.of (fun a b : Bool =>
      if a then (if b then (Real.cos (x / 2) : ℂ) else (Real.sin (x / 2) : ℂ))
      else (if b then -(Real.sin (x / 2) : ℂ) else (Real.cos (x / 2) : ℂ))) := by
  let d : Bool → ℂ := fun b => (-Complex.I * ((x / 2 : ℝ) : ℂ)) * (if b then -1 else 1)
  have hAD : (-Complex.I * ((x / 2 : ℝ) : ℂ)) • pauliY = uMat * Matrix.diagonal d * vMat := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, uMat, vMat, Matrix.diagonal_apply, pauliY, d] <;> ring_nf
  have hd0 : d false = ((-(x / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp [d]
    push_cast
    ring
  have hd1 : d true = ((x / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [d]
    push_cast
    ring
  have hEf : Complex.exp (d false) =
      (Real.cos (x / 2) : ℂ) + (-(Real.sin (x / 2) : ℂ)) * Complex.I := by
    rw [hd0, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hEt : Complex.exp (d true) =
      (Real.cos (x / 2) : ℂ) + (Real.sin (x / 2) : ℂ) * Complex.I := by
    rw [hd1, Complex.exp_ofReal_mul_I]
  have hdiag : Matrix.diagonal (NormedSpace.exp d) =
      Matrix.diagonal (fun b => Complex.exp (d b)) := by
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  unfold ryY HamiltonianEvolution
  rw [hAD, exp_conj_mat uMat vMat (Matrix.diagonal d) uMat_mul_vMat vMat_mul_uMat,
    Matrix.exp_diagonal, hdiag]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, uMat, vMat, Matrix.diagonal_apply, hEf, hEt] <;>
    ring_nf <;> simp [Complex.I_sq]

private lemma ryY_real (t : ℝ) (a b : Bool) : star (ryY t a b) = ryY t a b := by
  rw [ryY_eq]
  simp only [Matrix.of_apply]
  rw [← starRingEnd_apply]
  split_ifs <;> simp only [map_neg, Complex.conj_ofReal]

private lemma inner_zeroKet (ψ : QState (Reg 8)) : Inner (Ket (ZeroStr 8)) ψ = ψ (ZeroStr 8) := by
  rw [inner_apply]
  simp [Ket]

private lemma applyGate_ket_entry (N : Matrix (Reg 8) (Reg 8) ℂ) :
    Inner (Ket (ZeroStr 8)) (ApplyGate N (Ket (ZeroStr 8))) = N (ZeroStr 8) (ZeroStr 8) := by
  rw [inner_zeroKet]
  exact applyGate_eq_mulVec_ket N (ZeroStr 8) (ZeroStr 8)

private lemma B_entry_eq (x x' : Fin 8 → ℝ) :
    ((angleEmbed x')ᴴ * angleEmbed x) (ZeroStr 8) (ZeroStr 8) =
      ∑ b : Reg 8, ∏ i : Fin 8, (ryY (x' i) (b i) false * ryY (x i) (b i) false) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.conjTranspose_apply]
  simp only [angleEmbed, Matrix.of_apply, ZeroStr, star_prod, ryY_real, ← Finset.prod_mul_distrib]

private lemma A_entry_eq (x x' : Fin 8 → ℝ) :
    (angleEmbed x' * (angleEmbed x)ᴴ) (ZeroStr 8) (ZeroStr 8) =
      ∑ b : Reg 8, ∏ i : Fin 8, (ryY (x' i) false (b i) * ryY (x i) false (b i)) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.conjTranspose_apply]
  simp only [angleEmbed, Matrix.of_apply, ZeroStr, star_prod, ryY_real, ← Finset.prod_mul_distrib]

private lemma A_entry_eq_B_entry (x x' : Fin 8 → ℝ) :
    (angleEmbed x' * (angleEmbed x)ᴴ) (ZeroStr 8) (ZeroStr 8) =
      ((angleEmbed x')ᴴ * angleEmbed x) (ZeroStr 8) (ZeroStr 8) := by
  rw [A_entry_eq, B_entry_eq]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  cases b i <;> simp [ryY_eq]

private lemma B_entry_star (x x' : Fin 8 → ℝ) :
    star (((angleEmbed x')ᴴ * angleEmbed x) (ZeroStr 8) (ZeroStr 8)) =
      ((angleEmbed x')ᴴ * angleEmbed x) (ZeroStr 8) (ZeroStr 8) := by
  rw [B_entry_eq]
  simp only [star_sum, star_prod, star_mul, ryY_real]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  ring

private lemma eq7_P0_eq (x x' : Fin 8 → ℝ) :
    eq7 x x' P_0mat =
      ((angleEmbed x' * (angleEmbed x)ᴴ) (ZeroStr 8) (ZeroStr 8)) *
        (((angleEmbed x')ᴴ * angleEmbed x) (ZeroStr 8) (ZeroStr 8)) := by
  unfold eq7
  rw [applyGate_ket_entry]
  have hM : angleEmbed x' * (angleEmbed x)ᴴ * P_0mat * (angleEmbed x')ᴴ * angleEmbed x =
      (angleEmbed x' * (angleEmbed x)ᴴ) * P_0mat * ((angleEmbed x')ᴴ * angleEmbed x) := by
    simp only [mul_assoc]
  rw [hM]
  generalize (angleEmbed x' * (angleEmbed x)ᴴ) = L
  generalize ((angleEmbed x')ᴴ * angleEmbed x) = R
  simp [Matrix.mul_apply, P_0mat, ite_and]

private lemma eq8_eq (x x' : Fin 8 → ℝ) :
    eq8 x x' = ‖(((angleEmbed x')ᴴ * angleEmbed x) (ZeroStr 8) (ZeroStr 8))‖ ^ 2 := by
  unfold eq8
  rw [applyGate_ket_entry]

private lemma candidate_proof : Candidate := by
  intro x x'
  rw [eq7_P0_eq, eq8_eq, A_entry_eq_B_entry x x']
  set B00 := (((angleEmbed x')ᴴ * angleEmbed x) (ZeroStr 8) (ZeroStr 8)) with hB
  have hstar : star B00 = B00 := B_entry_star x x'
  have hconj : (starRingEnd ℂ) B00 = B00 := by
    simpa [RCLike.star_def] using hstar
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj]


end OverlapCircuit

/-- Eqs. (6), (8) and Fig. 2 (pp. 5–6, `c002`): the 8-qubit QSVM overlap circuit
`S†(x') S(x) |00…0⟩` followed by computational-basis measurement implements the overlap kernel
without a SWAP test, agreeing identically with `BornProb`, `MeasureProb`, projector expectation,
and both density-matrix trace orders. -/
theorem qsvm_overlap_circuit_born_identities : OverlapCircuit.OverlapCircuitStatement := by
  intro x x'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact applyGate_mul (OverlapCircuit.angleEmbed x')ᴴ (OverlapCircuit.angleEmbed x) (Ket (ZeroStr 8))
  · change ‖Inner (Ket (ZeroStr 8)) (OverlapCircuit.finalState x x')‖ ^ 2 =
      BornProb (OverlapCircuit.finalState x x') (ZeroStr 8)
    rw [OverlapCircuit.inner_ket_left]
    rfl
  · simp [MeasureProb]
  · rw [OverlapCircuit.inner_zeroProjector, OverlapCircuit.starRingEnd_mul_self_re]
    rfl
  · rw [OverlapCircuit.trace_densityMatrix_zeroProjector, OverlapCircuit.starRingEnd_mul_self_re]
    rfl
  · exact congrArg Complex.re (Matrix.trace_mul_comm _ _)

/-- Refutation of Eq. (7) = Eq. (8) over arbitrary Hermitian observables `Ô` (`c003` / `e001`):
taking `x = 0`, `x' = 0`, and `Ô = 0` yields `0 ≠ 1`. -/
theorem eq7_general_observable_counterexample : ¬ OverlapCircuit.Eq7GeneralObservableStatement := by
  intro h
  have hry : OverlapCircuit.ryY (0 : ℝ) = 1 := by
    simp [OverlapCircuit.ryY]
  have hS : OverlapCircuit.angleEmbed (0 : Fin 8 → ℝ) = 1 := by
    ext a b
    simp only [OverlapCircuit.angleEmbed, Matrix.of_apply, Pi.zero_apply, hry, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin 8, a i ≠ b i := not_forall.mp (mt funext hab)
      have hprod : (∏ j : Fin 8, if a j = b j then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hprod]
      simp [hab]
  have h0 := h (0 : Fin 8 → ℝ) (0 : Fin 8 → ℝ) (0 : Matrix (Reg 8) (Reg 8) ℂ)
    Matrix.isHermitian_zero
  have hleft : OverlapCircuit.eq7 0 0 0 = 0 := by
    simp [OverlapCircuit.eq7, ApplyGate, Qatlib.Foundations.PureStateMath.Inner, dotProduct]
  have hright : OverlapCircuit.eq8 0 0 = 1 := by
    simp [OverlapCircuit.eq8, hS, inner_ket_ket]
  rw [hleft, hright] at h0
  norm_num at h0

/-- Repaired Eq. (7) (`c003`, restricted): specializing `Ô = P_0 = |00…0⟩⟨00…0|` recovers Eq. (8)
for all real 8-feature vectors `x, x'`. -/
theorem eq7_repaired_zero_projector : OverlapCircuit.Candidate :=
  OverlapCircuit.candidate_proof

namespace Eq7Audit

open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Ket ZeroStr Inner ApplyGate)

/-- Basis index type of the eight-qubit register: `Fin 8 → Bool`, with cardinality `2 ^ 8 = 256`. -/
abbrev Basis := Fin 8 → Bool

/-- Real eight-feature vector space. -/
abbrev Features := Fin 8 → ℝ

/-- Single-qubit `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]` in the basis `(false, true) = (|0⟩, |1⟩)`. -/
noncomputable def ry (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | false, false => ((Real.cos (θ / 2) : ℝ) : ℂ)
    | false, true => -((Real.sin (θ / 2) : ℝ) : ℂ)
    | true, false => ((Real.sin (θ / 2) : ℝ) : ℂ)
    | true, true => ((Real.cos (θ / 2) : ℝ) : ℂ)

/-- Eight-qubit angle embedding `S(x) = ⊗_{i=1}^8 R_Y(x_i)` as a Kronecker product matrix on `Basis`. -/
noncomputable def S (x : Features) : Matrix Basis Basis ℂ :=
  Matrix.of fun r c => ∏ i : Fin 8, ry (x i) (r i) (c i)

/-- Eight-qubit all-zero initial ket `|00…0⟩`. -/
noncomputable def ket0 : Basis → ℂ := Ket (ZeroStr 8)

/-- Initial-state rank-one outer-product matrix `P₀ = |00…0⟩⟨00…0| = ρ` (p5-12). -/
noncomputable def P0 : Matrix Basis Basis ℂ := vecMulVec ket0 (star ket0)

/-- Unitary factor `S†(x′) S(x)` of Eq. (6) and Eq. (8), applying `S(x)` then `S(x′)†`. -/
noncomputable def circuitUnitary (x x' : Features) : Matrix Basis Basis ℂ := (S x')ᴴ * S x

/-- Overlap amplitude `⟨00…0|S†(x′)S(x)|00…0⟩` inside the modulus square of Eq. (8). -/
noncomputable def overlap (x x' : Features) : ℂ := Inner ket0 (ApplyGate (circuitUnitary x x') ket0)

/-- Literal complex value of Eq. (7), keeping the printed factor order `⟨0|S(x′)S†(x)ÔS†(x′)S(x)|0⟩`. -/
noncomputable def lhs7 (x x' : Features) (O : Matrix Basis Basis ℂ) : ℂ :=
  Inner ket0 (ApplyGate (S x' * (S x)ᴴ * O * (S x')ᴴ * S x) ket0)

/-- Literal value of Eq. (8), `|⟨00…0|S†(x′)S(x)|00…0⟩|²`, embedded in `ℂ`. -/
noncomputable def rhs8 (x x' : Features) : ℂ := ((‖overlap x x'‖ ^ 2 : ℝ) : ℂ)

/-- Row-matrix form of `⟨00…0|`, with row index type `Fin 1` and column index type `Basis`. -/
noncomputable def bra0 : Matrix (Fin 1) Basis ℂ := Matrix.of fun _ j => star (ket0 j)

/-- Literal prefix `⟨00…0|S(x′)S†(x)Ô` called "the projector used" on p5-14, typed as `1 × 256`. -/
noncomputable def braPrefix (x x' : Features) (O : Matrix Basis Basis ℂ) : Matrix (Fin 1) Basis ℂ :=
  bra0 * (S x' * (S x)ᴴ * O)

/-- Property that a finite matrix has equal row- and column-index cardinalities. -/
def HasSquareCardinality {r c : Type*} [Fintype r] [Fintype c] (_ : Matrix r c ℂ) : Prop :=
  Fintype.card r = Fintype.card c

/-- Square projector predicate on the eight-qubit state space: idempotent and self-adjoint. -/
def IsProjector (P : Matrix Basis Basis ℂ) : Prop := P * P = P ∧ Pᴴ = P

/-- All-zero feature vector `x = 0`. -/
noncomputable def zeroFeatures : Features := fun _ => 0

/-- All-`π` feature vector `x′ = (π,…,π)`. -/
noncomputable def piFeatures : Features := fun _ => Real.pi

/-- Erratum-verification obligations for `e001`; not an author positive theorem. -/
def Eq7ErratumStatement : Prop :=
  (∀ (x x' : Features) (O : Matrix Basis Basis ℂ),
      ¬ HasSquareCardinality (braPrefix x x' O)) ∧
    Fintype.card (Fin 1) ≠ Fintype.card Basis ∧
    Fintype.card (Fin 1) = 1 ∧
    Fintype.card Basis = 2 ^ 8 ∧
    IsProjector P0 ∧
    (∀ i : Fin 8, zeroFeatures i ∈ Set.Icc (0 : ℝ) Real.pi) ∧
    (∀ i : Fin 8, piFeatures i ∈ Set.Icc (0 : ℝ) Real.pi) ∧
    lhs7 zeroFeatures piFeatures 1 = 1 ∧
    rhs8 zeroFeatures piFeatures = 0 ∧
    lhs7 zeroFeatures piFeatures 1 - rhs8 zeroFeatures piFeatures ≠ 0 ∧
    (∀ a b : Features, S a * S b = S b * S a) ∧
    (∀ a b : Features, S b * (S a)ᴴ = (S a)ᴴ * S b) ∧
    (∀ x x' : Features, ((S x')ᴴ * S x)ᴴ = (S x)ᴴ * S x') ∧
    (∀ ψ : Basis → ℂ, Inner ψ (ApplyGate P0 ψ) = ((‖Inner ket0 ψ‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ x x' : Features, lhs7 x x' P0 = rhs8 x x') ∧
    ¬ (∀ (O : Matrix Basis Basis ℂ) (x x' : Features), lhs7 x x' O = rhs8 x x')


open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Ket ZeroStr Inner ApplyGate inner_apply inner_ket_ket ket_ne
  ket_self applyGate_eq_mulVec_ket applyGate_one)

private lemma inner_ket0 (v : Basis → ℂ) : Inner ket0 v = v (ZeroStr 8) := by
  rw [inner_apply, Finset.sum_eq_single (ZeroStr 8)]
  · simp [ket0]
  · intro k _ hk
    simp [show ket0 k = 0 from ket_ne hk]
  · simp

private lemma inner_applyGate_ket0 (M : Matrix Basis Basis ℂ) :
    Inner ket0 (ApplyGate M ket0) = M (ZeroStr 8) (ZeroStr 8) := by
  rw [inner_ket0]
  exact applyGate_eq_mulVec_ket M (ZeroStr 8) (ZeroStr 8)

private lemma ry_zero : ry 0 = 1 := by
  ext r c
  rcases r <;> rcases c <;> simp [ry]

private lemma ry_conjTranspose (θ : ℝ) : (ry θ)ᴴ = ry (-θ) := by
  ext r c
  rcases r <;> rcases c
  · simp only [Matrix.conjTranspose_apply, ry, Matrix.of_apply, Complex.star_def, neg_div,
      Real.cos_neg, Complex.conj_ofReal]
  · simp only [Matrix.conjTranspose_apply, ry, Matrix.of_apply, Complex.star_def, neg_div,
      Real.sin_neg, Complex.conj_ofReal, Complex.ofReal_neg, neg_neg]
  · simp only [Matrix.conjTranspose_apply, ry, Matrix.of_apply, Complex.star_def, map_neg,
      Complex.conj_ofReal, neg_div, Real.sin_neg, Complex.ofReal_neg]
  · simp only [Matrix.conjTranspose_apply, ry, Matrix.of_apply, Complex.star_def, neg_div,
      Real.cos_neg, Complex.conj_ofReal]

private lemma ry_mul (α β : ℝ) : ry α * ry β = ry (α + β) := by
  ext r c
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  rcases r <;> rcases c
  · simp only [ry, Matrix.of_apply]
    rw [add_div, Real.cos_add]
    push_cast
    ring
  · simp only [ry, Matrix.of_apply]
    rw [add_div, Real.sin_add]
    push_cast
    ring
  · simp only [ry, Matrix.of_apply]
    rw [add_div, Real.sin_add]
    push_cast
    ring
  · simp only [ry, Matrix.of_apply]
    rw [add_div, Real.cos_add]
    push_cast
    ring

private lemma S_zero : S (0 : Features) = 1 := by
  ext r c
  simp only [S, Matrix.of_apply, Pi.zero_apply, ry_zero, Matrix.one_apply]
  by_cases h : r = c
  · simp [h]
  · simp only [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, r j ≠ c j := not_forall.mp (fun hall => h (funext hall))
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma S_zeroFeatures : S zeroFeatures = 1 := S_zero

private lemma S_mul (a b : Features) : S a * S b = S (a + b) := by
  ext p q
  calc (S a * S b) p q
      = ∑ k : Basis, ∏ i : Fin 8, (ry (a i) (p i) (k i) * ry (b i) (k i) (q i)) := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro _k _
        simp only [S, Matrix.of_apply]
        exact Finset.prod_mul_distrib.symm
    _ = ∏ i : Fin 8, ∑ k : Bool, (ry (a i) (p i) k * ry (b i) k (q i)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ i : Fin 8, (ry (a i) * ry (b i)) (p i) (q i) := by
        apply Finset.prod_congr rfl
        intro _i _
        rw [Matrix.mul_apply]
    _ = (S (a + b)) p q := by
        simp only [S, Matrix.of_apply]
        apply Finset.prod_congr rfl
        intro i _
        rw [ry_mul, Pi.add_apply]

private lemma S_conjTranspose (a : Features) : (S a)ᴴ = S (-a) := by
  ext r c
  simp only [Matrix.conjTranspose_apply, S, Matrix.of_apply, Pi.neg_apply]
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h : ((ry (a i))ᴴ) (r i) (c i) = ry (-(a i)) (r i) (c i) := by
    rw [ry_conjTranspose]
  rw [Matrix.conjTranspose_apply] at h
  exact h

private lemma S_mul_conjTranspose (a : Features) : S a * (S a)ᴴ = 1 := by
  rw [S_conjTranspose, S_mul, add_neg_cancel]
  exact S_zero

private lemma S_zero_diag (a : Features) :
    S a (ZeroStr 8) (ZeroStr 8) = ((∏ i : Fin 8, Real.cos (a i / 2) : ℝ) : ℂ) := by
  simp only [S, Matrix.of_apply, ZeroStr, ry, Complex.ofReal_prod]

private lemma P0_projector : IsProjector P0 := by
  have hdot : star ket0 ⬝ᵥ ket0 = 1 := by
    show Inner ket0 ket0 = 1
    rw [ket0, inner_ket_ket, ite_eq_left rfl]
  refine ⟨?_, ?_⟩
  · rw [P0, Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul]
  · simp [P0]

private lemma overlap_zero_pi : overlap zeroFeatures piFeatures = 0 := by
  simp only [overlap, circuitUnitary, S_zeroFeatures, mul_one]
  rw [inner_applyGate_ket0, Matrix.conjTranspose_apply, S_zero_diag]
  simp [piFeatures, Real.cos_pi_div_two]

private lemma rhs8_zero_pi : rhs8 zeroFeatures piFeatures = 0 := by
  simp [rhs8, overlap_zero_pi]

private lemma lhs7_zero_pi_one : lhs7 zeroFeatures piFeatures 1 = 1 := by
  simp only [lhs7, S_zeroFeatures, Matrix.conjTranspose_one, mul_one,
    S_mul_conjTranspose, applyGate_one]
  rw [ket0, inner_ket_ket, ite_eq_left rfl]

private lemma mul_P0_apply (A : Matrix Basis Basis ℂ) (i l : Basis) :
    (A * P0) i l = A i (ZeroStr 8) * star (ket0 l) := by
  simp only [Matrix.mul_apply, P0, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single (ZeroStr 8)]
  · simp [ket0]
  · intro k _ hk
    simp [show ket0 k = 0 from ket_ne hk]
  · simp

private lemma P0_sandwich (A B : Matrix Basis Basis ℂ) :
    (A * P0 * B) (ZeroStr 8) (ZeroStr 8)
      = A (ZeroStr 8) (ZeroStr 8) * B (ZeroStr 8) (ZeroStr 8) := by
  rw [Matrix.mul_apply]
  simp_rw [mul_P0_apply]
  rw [Finset.sum_eq_single (ZeroStr 8)]
  · simp [ket0]
  · intro k _ hk
    simp [show ket0 k = 0 from ket_ne hk]
  · simp

private lemma overlap_eq_cos_prod (x x' : Features) :
    overlap x x' = ((∏ i : Fin 8, Real.cos ((-x' + x) i / 2) : ℝ) : ℂ) := by
  simp only [overlap, circuitUnitary]
  rw [inner_applyGate_ket0]
  have hU : (S x')ᴴ * S x = S (-x' + x) := by
    rw [S_conjTranspose, S_mul]
  rw [hU, S_zero_diag]

private lemma lhs7_P0_eq_rhs8 (x x' : Features) : lhs7 x x' P0 = rhs8 x x' := by
  have hM : S x' * (S x)ᴴ * P0 * (S x')ᴴ * S x = S (x' + -x) * P0 * S (-x' + x) := by
    have h1 : S x' * (S x)ᴴ = S (x' + -x) := by rw [S_conjTranspose, S_mul]
    have h2 : (S x')ᴴ * S x = S (-x' + x) := by rw [S_conjTranspose, S_mul]
    calc S x' * (S x)ᴴ * P0 * (S x')ᴴ * S x
        = S x' * (S x)ᴴ * P0 * ((S x')ᴴ * S x) := by
          simp only [mul_assoc]
      _ = S (x' + -x) * P0 * S (-x' + x) := by rw [h1, h2]
  have hprod : (∏ i : Fin 8, Real.cos ((x' + -x) i / 2))
      = ∏ i : Fin 8, Real.cos ((-x' + x) i / 2) := by
    apply Finset.prod_congr rfl
    intro i _
    have hi : (x' + -x) i / 2 = -((-x' + x) i / 2) := by
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    rw [hi, Real.cos_neg]
  simp only [lhs7]
  rw [inner_applyGate_ket0, hM, P0_sandwich, S_zero_diag, S_zero_diag, hprod]
  simp only [rhs8]
  rw [overlap_eq_cos_prod x x', Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_mul]
  congr 1
  ring

private lemma inner_ket0_star (ψ : Basis → ℂ) : Inner ψ ket0 = star (Inner ket0 ψ) := by
  simp only [inner_apply, starRingEnd_apply, star_sum, star_mul, star_star]

private lemma applyGate_P0 (ψ : Basis → ℂ) :
    ApplyGate P0 ψ = fun i => ket0 i * Inner ket0 ψ := by
  funext i
  simp only [ApplyGate, P0, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Qatlib.Foundations.PureStateMath.Inner, Pi.star_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _j _ => by ring

private lemma inner_applyGate_P0 (ψ : Basis → ℂ) :
    Inner ψ (ApplyGate P0 ψ) = ((‖Inner ket0 ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [applyGate_P0 ψ]
  have hL (c : ℂ) : Inner ψ (fun i => ket0 i * c) = Inner ψ ket0 * c := by
    simp only [inner_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro _i _
    ring
  rw [hL, inner_ket0_star ψ, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

end Eq7Audit

/-- Comprehensive audit of Eq. (7) and its prose (`c003` / `e001`): confirms the `1 × 256` row-vector
vs `256 × 256` projector type error, refutes the omitted-observable (`Ô = I`) identity on valid
normalized features `x = 0, x' = (π, …, π) ∈ [0, π]^8` (`1 ≠ 0`), establishes the true adjoint
`(S†(x') S(x))† = S†(x) S(x')`, and verifies recovery at `Ô = P_0`. -/
theorem eq7_bra_operator_and_identity_erratum : Eq7Audit.Eq7ErratumStatement := by
  unfold Eq7Audit.Eq7ErratumStatement
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _x _x' _O h
    have hcard : Fintype.card (Fin 1) = Fintype.card (Fin 8 → Bool) := h
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    norm_num at hcard
  · show Fintype.card (Fin 1) ≠ Fintype.card (Fin 8 → Bool)
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  · exact Fintype.card_fin 1
  · show Fintype.card (Fin 8 → Bool) = 2 ^ 8
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · exact Eq7Audit.P0_projector
  · intro _i
    simp only [Set.mem_Icc, Eq7Audit.zeroFeatures]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  · intro _i
    simp only [Set.mem_Icc, Eq7Audit.piFeatures]
    exact ⟨Real.pi_pos.le, le_rfl⟩
  · exact Eq7Audit.lhs7_zero_pi_one
  · exact Eq7Audit.rhs8_zero_pi
  · rw [Eq7Audit.lhs7_zero_pi_one, Eq7Audit.rhs8_zero_pi]
    simp
  · intro a b
    rw [Eq7Audit.S_mul, Eq7Audit.S_mul, add_comm a b]
  · intro a b
    rw [Eq7Audit.S_conjTranspose, Eq7Audit.S_mul,
      Eq7Audit.S_mul, add_comm b (-a)]
  · intro _x _x'
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact Eq7Audit.inner_applyGate_P0
  · exact Eq7Audit.lhs7_P0_eq_rhs8
  · intro hall
    have h := hall 1 Eq7Audit.zeroFeatures Eq7Audit.piFeatures
    rw [Eq7Audit.lhs7_zero_pi_one, Eq7Audit.rhs8_zero_pi] at h
    exact one_ne_zero h


end QatlibQuantumMachineLearning.Papers.PulsarQCNN23
