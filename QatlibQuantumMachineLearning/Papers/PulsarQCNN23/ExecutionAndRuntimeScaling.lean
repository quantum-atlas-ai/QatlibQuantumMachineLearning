module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Tactic.Ring
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-
QSVM and QCNN circuit-execution counts and runtime scaling models (Eqs. (9)–(11), (14)–(15),
Fig. 3, Fig. 7, Table II) for Slabbert, Lourens, and Petruccione (arXiv:2309.15592v1).
-/

namespace QatlibQuantumMachineLearning.Papers.PulsarQCNN23

open scoped BigOperators

namespace QSVMScaling

/-- Eight-feature HTRU-2 input vector used by the 8-qubit QSVM angle embedding. -/
abbrev FeatureVector : Type := Fin 8 → ℝ

/-- One execution of the QSVM overlap kernel circuit on two feature vectors. -/
abbrev KernelCircuit : Type := FeatureVector → FeatureVector → ℝ

/-- Full ordered-pair QSVM training Gram-matrix schedule without symmetry halving or batching (p. 6). -/
def computeTrainGram (qeval : KernelCircuit) (xs : List FeatureVector) : List (List ℝ) :=
  xs.map fun x => xs.map fun x' => qeval x x'

/-- Total circuit executions `n_CE` for QSVM training Gram-matrix evaluation (Eq. (10)). -/
def trainingCircuitExecutions (qeval : KernelCircuit) (xs : List FeatureVector) : ℕ :=
  (computeTrainGram qeval xs).flatten.length

/-- Ordered train-test QSVM prediction schedule (Eq. (11), p. 6). -/
def predictionKernelSchedule {n_train n_test : ℕ}
    (xTrain : Fin n_train → Fin 8 → ℝ) (xTest : Fin n_test → Fin 8 → ℝ) :
    List ((Fin 8 → ℝ) × (Fin 8 → ℝ)) :=
  (List.finRange n_test).flatMap fun j =>
    (List.finRange n_train).map fun i => (xTrain i, xTest j)

/-- Total circuit executions `n_CE` in QSVM prediction (Eq. (11)). -/
def predictionCircuitExecutions {n_train n_test : ℕ}
    (xTrain : Fin n_train → Fin 8 → ℝ) (xTest : Fin n_test → Fin 8 → ℝ) : ℕ :=
  (predictionKernelSchedule xTrain xTest).length

/-- Closed-form QSVM prediction count `n_train * n_test` (Eq. (11)). -/
def predNCE (n_test n_train : ℕ) : ℕ := n_train * n_test

/-- Estimated QSVM prediction runtime under Eq. (9) and Eq. (11). -/
noncomputable def predictionTime (n_test : ℕ) (dtCE : ℝ) (n_train : ℕ) : ℝ :=
  (predNCE n_test n_train : ℝ) * dtCE

end QSVMScaling

/-- Eq. (10) (p. 6, `c004`): computing the full ordered-pair QSVM training Gram matrix performs
exactly `n_train ^ 2` quantum circuit executions. -/
theorem qsvm_train_circuit_executions :
    ∀ (xs : List QSVMScaling.FeatureVector) (qeval : QSVMScaling.KernelCircuit),
      QSVMScaling.trainingCircuitExecutions qeval xs = xs.length ^ 2 := by
  intro xs qeval
  unfold QSVMScaling.trainingCircuitExecutions QSVMScaling.computeTrainGram
  rw [List.length_flatten, List.map_map]
  have hcomp : (List.length ∘ fun x => xs.map fun x' => qeval x x') =
      fun _ => xs.length := by
    funext x
    simp
  rw [hcomp, List.map_const', List.sum_replicate_nat, pow_two]

/-- Eqs. (9)–(10) (pp. 5–6, 11–12, `c005`): QSVM training execution cardinality `n_train ^ 2`,
extrapolated training time `(n_train : ℝ) ^ 2 * dtCE`, and `Θ(n_train ^ 2)` scaling for `dtCE > 0`. -/
theorem qsvm_train_time_quadratic_scaling :
    (∀ nTrain : ℕ, Fintype.card (Fin nTrain × Fin nTrain) = nTrain ^ 2) ∧
      (∀ (nTrain : ℕ) (dtCE : ℝ),
        ((Fintype.card (Fin nTrain × Fin nTrain) : ℕ) : ℝ) * dtCE = (nTrain : ℝ) ^ 2 * dtCE) ∧
      (∀ dtCE : ℝ, 0 < dtCE →
        Asymptotics.IsTheta Filter.atTop
          (fun nTrain : ℕ => (nTrain : ℝ) ^ 2 * dtCE)
          (fun nTrain : ℕ => (nTrain : ℝ) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nTrain
    rw [Fintype.card_prod, Fintype.card_fin, pow_two]
  · intro nTrain dtCE
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two]
  · intro dtCE hdt
    have h := (Asymptotics.isTheta_const_mul_left
      (f := fun nTrain : ℕ => (nTrain : ℝ) ^ 2)
      (g := fun nTrain : ℕ => (nTrain : ℝ) ^ 2)
      (l := Filter.atTop) (ne_of_gt hdt)).2
      (Asymptotics.isTheta_refl (fun nTrain : ℕ => (nTrain : ℝ) ^ 2) Filter.atTop)
    simpa only [mul_comm dtCE] using h

/-- Eq. (11) (p. 6, `c006`): QSVM prediction over `n_test` test samples referencing `n_train`
training samples performs `n_train * n_test` quantum circuit executions. -/
theorem qsvm_pred_circuit_executions :
    ∀ (n_train n_test : ℕ) (xTrain : Fin n_train → Fin 8 → ℝ) (xTest : Fin n_test → Fin 8 → ℝ),
      QSVMScaling.predictionCircuitExecutions xTrain xTest = n_train * n_test := by
  intro n_train n_test xTrain xTest
  simp [QSVMScaling.predictionCircuitExecutions, QSVMScaling.predictionKernelSchedule,
    List.length_flatMap, Nat.mul_comm]

/-- Eqs. (9), (11) (pp. 6, 11–12, `c007`): QSVM prediction circuit execution count, linear runtime
product, and `Θ(n_train)` scaling for fixed `n_test > 0` and `dtCE > 0`. -/
theorem qsvm_pred_time_linear_scaling :
    (∀ (n_test n_train : ℕ) (xTrain : Fin n_train → Fin 8 → ℝ)
        (xTest : Fin n_test → Fin 8 → ℝ),
        QSVMScaling.predictionCircuitExecutions xTrain xTest = QSVMScaling.predNCE n_test n_train) ∧
      (∀ (n_test n_train : ℕ), QSVMScaling.predNCE n_test n_train = n_train * n_test) ∧
      (∀ (n_test : ℕ) (dtCE : ℝ) (n_train : ℕ),
        QSVMScaling.predictionTime n_test dtCE n_train = (n_train : ℝ) * ((n_test : ℝ) * dtCE)) ∧
      (∀ (n_test : ℕ), 0 < n_test → ∀ (dtCE : ℝ), 0 < dtCE →
        Asymptotics.IsTheta Filter.atTop
            (fun n : ℕ => (QSVMScaling.predNCE n_test n : ℝ)) (fun n : ℕ => (n : ℝ)) ∧
          Asymptotics.IsTheta Filter.atTop
            (QSVMScaling.predictionTime n_test dtCE) (fun n : ℕ => (n : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n_test n_train xTrain xTest
    simp [QSVMScaling.predictionCircuitExecutions, QSVMScaling.predictionKernelSchedule,
      QSVMScaling.predNCE, List.length_flatMap, Nat.mul_comm]
  · intro n_test n_train; rfl
  · intro n_test dtCE n_train
    simp [QSVMScaling.predictionTime, QSVMScaling.predNCE, Nat.cast_mul, mul_assoc]
  · intro n_test hn_test dtCE hdtCE
    have hnt : (n_test : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_test)
    have hdt : (n_test : ℝ) * dtCE ≠ 0 := mul_ne_zero hnt (ne_of_gt hdtCE)
    constructor
    · have h := (Asymptotics.isTheta_const_mul_left (l := Filter.atTop)
          (f := fun n : ℕ => (n : ℝ)) (g := fun n : ℕ => (n : ℝ)) hnt).mpr
          Asymptotics.isTheta_rfl
      simpa [QSVMScaling.predNCE, Nat.cast_mul, mul_comm] using h
    · have hfun : QSVMScaling.predictionTime n_test dtCE =
          fun n : ℕ => ((n_test : ℝ) * dtCE) * (n : ℝ) := by
        funext n
        unfold QSVMScaling.predictionTime QSVMScaling.predNCE
        rw [Nat.cast_mul]
        ring
      rw [hfun]
      exact (Asymptotics.isTheta_const_mul_left (l := Filter.atTop)
        (f := fun n : ℕ => (n : ℝ)) (g := fun n : ℕ => (n : ℝ)) hdt).mpr
        Asymptotics.isTheta_rfl

namespace QCNNScaling

/-- Full-epoch QCNN training executions (Case 1, Eq. (14)): `nEpochs` epochs × `nTrain` samples. -/
def fullEpochExecutions (nEpochs nTrain : ℕ) : ℕ :=
  ∑ _e ∈ Finset.range nEpochs, nTrain

/-- Estimated full-epoch QCNN training runtime (Eq. (9) + Eq. (14)). -/
noncomputable def estimatedFullEpochTime (nEpochs : ℕ) (dtCE : ℝ) (nTrain : ℕ) : ℝ :=
  (fullEpochExecutions nEpochs nTrain : ℝ) * dtCE

/-- Batched QCNN training executions (Case 2, pp. 5–7): sum of batch lengths over `nEpochs` epochs. -/
def batchedCircuitExecutions (nEpochs nTrain : ℕ) (batches : ℕ → List (Fin nTrain)) : ℕ :=
  ∑ e ∈ Finset.range nEpochs, (batches e).length

/-- QCNN prediction execution count (Eq. (15), p. 7): independent of `_nTrain`. -/
def qcnnPredCE (_nTrain nTest : ℕ) : ℕ := nTest

/-- Estimated QCNN prediction runtime (Eq. (9) + Eq. (15)). -/
def qcnnPredTime (nTrain nTest : ℕ) (dtCE : ℝ) : ℝ :=
  (qcnnPredCE nTrain nTest : ℝ) * dtCE

end QCNNScaling

/-- Case 1 Eqs. (9), (14) (pp. 6–7, 11–12, `c008`): full-epoch QCNN training execution count
`nEpochs * nTrain`, runtime product, exact additivity in `nTrain`, and `Θ(nTrain)` scaling. -/
theorem qcnn_full_epoch_train_linear_scaling :
    (∀ nEpochs nTrain : ℕ, QCNNScaling.fullEpochExecutions nEpochs nTrain = nEpochs * nTrain) ∧
    (∀ (nEpochs nTrain : ℕ) (dtCE : ℝ),
      QCNNScaling.estimatedFullEpochTime nEpochs dtCE nTrain =
        (nEpochs : ℝ) * (nTrain : ℝ) * dtCE) ∧
    (∀ (nEpochs : ℕ) (dtCE : ℝ) (m n : ℕ),
      QCNNScaling.estimatedFullEpochTime nEpochs dtCE (m + n) =
        QCNNScaling.estimatedFullEpochTime nEpochs dtCE m +
          QCNNScaling.estimatedFullEpochTime nEpochs dtCE n) ∧
    (∀ (nEpochs : ℕ) (dtCE : ℝ), 0 < nEpochs → dtCE ≠ 0 →
      (fun nTrain : ℕ => QCNNScaling.estimatedFullEpochTime nEpochs dtCE nTrain) =Θ[Filter.atTop]
        (fun nTrain : ℕ => (nTrain : ℝ))) := by
  have h1 : ∀ nEpochs nTrain : ℕ, QCNNScaling.fullEpochExecutions nEpochs nTrain = nEpochs * nTrain := by
    intro nEpochs nTrain
    simp [QCNNScaling.fullEpochExecutions]
  have h2 : ∀ (nEpochs nTrain : ℕ) (dtCE : ℝ),
      QCNNScaling.estimatedFullEpochTime nEpochs dtCE nTrain =
        (nEpochs : ℝ) * (nTrain : ℝ) * dtCE := by
    intro nEpochs nTrain dtCE
    simp only [QCNNScaling.estimatedFullEpochTime, h1, Nat.cast_mul]
  refine ⟨h1, h2, ?_, ?_⟩
  · intro nEpochs dtCE m n
    simp only [h2, Nat.cast_add]
    ring
  · intro nEpochs dtCE hn hdt
    have hc : (nEpochs : ℝ) * dtCE ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) hdt
    have hfun : (fun nTrain : ℕ => QCNNScaling.estimatedFullEpochTime nEpochs dtCE nTrain) =
        (fun nTrain : ℕ => ((nEpochs : ℝ) * dtCE) * (nTrain : ℝ)) := by
      funext nTrain
      rw [h2 nEpochs nTrain dtCE]
      ring
    rw [hfun]
    exact (Asymptotics.isTheta_const_mul_left hc).mpr (Asymptotics.isTheta_refl _ _)

/-- Case 2 Eqs. (9), (14) and Table II (pp. 5–8, 10, `c009`): for fixed per-epoch batch size `B`
(specifically `B = 10` in the paper), batched QCNN training performs `nEpochs * B` executions
(`10 * nEpochs` for `B = 10`), its estimated runtime `(nEpochs : ℝ) * (B : ℝ) * dtCE` is
independent of total dataset size `nTrain`, and whenever `0 < nEpochs` and `B < nTrain` it uses
strictly fewer executions than full-epoch Case 1 (specifically a 20× reduction at `nTrain = 200, B = 10`). -/
theorem qcnn_batched_train_circuit_executions :
    (∀ (nEpochs nTrain B : ℕ) (batches : ℕ → List (Fin nTrain)),
      (∀ e ∈ Finset.range nEpochs, (batches e).length = B) →
      QCNNScaling.batchedCircuitExecutions nEpochs nTrain batches = nEpochs * B) ∧
    (∀ (nEpochs nTrain : ℕ) (batches : ℕ → List (Fin nTrain)),
      (∀ e ∈ Finset.range nEpochs, (batches e).length = 10) →
      QCNNScaling.batchedCircuitExecutions nEpochs nTrain batches = nEpochs * 10) ∧
    (∀ (nEpochs nTrain B : ℕ) (batches : ℕ → List (Fin nTrain)),
      (∀ e ∈ Finset.range nEpochs, (batches e).length = B) →
      0 < nEpochs → B < nTrain →
      QCNNScaling.batchedCircuitExecutions nEpochs nTrain batches <
        QCNNScaling.fullEpochExecutions nEpochs nTrain) ∧
    (∀ (nEpochs nTrain B : ℕ) (dtCE : ℝ) (batches : ℕ → List (Fin nTrain)),
      (∀ e ∈ Finset.range nEpochs, (batches e).length = B) →
      0 < nEpochs → 0 < B → dtCE ≠ 0 →
      QCNNScaling.estimatedFullEpochTime nEpochs dtCE nTrain /
        ((QCNNScaling.batchedCircuitExecutions nEpochs nTrain batches : ℝ) * dtCE) =
        (nTrain : ℝ) / (B : ℝ)) := by
  have hgen : ∀ (nEpochs nTrain B : ℕ) (batches : ℕ → List (Fin nTrain)),
      (∀ e ∈ Finset.range nEpochs, (batches e).length = B) →
      QCNNScaling.batchedCircuitExecutions nEpochs nTrain batches = nEpochs * B := by
    intro nEpochs nTrain B batches hB
    unfold QCNNScaling.batchedCircuitExecutions
    rw [Finset.sum_congr rfl hB, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨hgen, fun nEpochs nTrain batches h10 => hgen nEpochs nTrain 10 batches h10, ?_, ?_⟩
  · intro nEpochs nTrain B batches hB hne hlt
    rw [hgen nEpochs nTrain B batches hB]
    simp only [QCNNScaling.fullEpochExecutions, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_left hlt hne
  · intro nEpochs nTrain B dtCE batches hB hne hBpos hdt
    rw [hgen nEpochs nTrain B batches hB]
    simp only [QCNNScaling.estimatedFullEpochTime, QCNNScaling.fullEpochExecutions,
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.cast_mul]
    have hneR : (nEpochs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hne)
    have hBR : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos)
    field_simp [hneR, hBR, hdt]

/-- Boundary finding for Eq. (14) in Case 2 (`e002`): reading Eq. (14)'s `n_Train` literally as
total dataset size `n_train` rather than per-epoch batch size `10` contradicts the batched execution
sum whenever `nEpochs > 0` and `nTrain ≠ 10` (specifically `1500 ≠ 30000` at the paper's benchmark
`nEpochs = 150, nTrain = 200`). -/
theorem eq14_batched_literal_notation_mismatch :
    (∀ (nEpochs nTrain : ℕ) (batches : ℕ → List (Fin nTrain)),
      (∀ e ∈ Finset.range nEpochs, (batches e).length = 10) →
      0 < nEpochs → nTrain ≠ 10 →
      QCNNScaling.batchedCircuitExecutions nEpochs nTrain batches ≠ nEpochs * nTrain) ∧
    (∃ batches : ℕ → List (Fin 200),
      (∀ e ∈ Finset.range 150, (batches e).length = 10) ∧
      QCNNScaling.batchedCircuitExecutions 150 200 batches = 1500 ∧
      150 * 200 = 30000 ∧
      QCNNScaling.batchedCircuitExecutions 150 200 batches ≠ 150 * 200) := by
  constructor
  · intro nEpochs nTrain batches h10 hne hnt hEq
    have hb : QCNNScaling.batchedCircuitExecutions nEpochs nTrain batches = nEpochs * 10 := by
      unfold QCNNScaling.batchedCircuitExecutions
      rw [Finset.sum_congr rfl h10, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hb] at hEq
    exact hnt (Nat.mul_left_cancel hne hEq).symm
  · refine ⟨fun _ => List.replicate 10 ⟨0, by decide⟩, fun _ _ => by simp, ?_, by norm_num, ?_⟩
    · simp [QCNNScaling.batchedCircuitExecutions]
    · simp [QCNNScaling.batchedCircuitExecutions]

namespace QCNNInference

open Qatlib.Foundations.PureStateMath

/-- One gate operation of the 8-qubit QCNN forward circuit on 0-based wires `Fin 8`. -/
inductive GateOp where
  | ry (wire : Fin 8) (angle : ℝ)
  | cnot (control target : Fin 8)

/-- Variational angles of the three convolution layers (`C1`: 8 unitaries, `C2`: 4, `C3`: 1).
Each convolution unitary uses `(θ₁, θ₂)` as in Eq. (12). -/
structure QCNNParams where
  c1 : Fin 8 → ℝ × ℝ
  c2 : Fin 4 → ℝ × ℝ
  c3 : Fin 1 → ℝ × ℝ

/-- Single-qubit matrix action of `U` on wire `w` of an 8-qubit pure state. -/
noncomputable def applyOne (U : Matrix Bool Bool ℂ) (w : Fin 8)
    (ψ : QState (Reg 8)) : QState (Reg 8) :=
  fun r : Reg 8 => ∑ b : Bool, U (r w) b * ψ (Function.update r w b)

/-- Two-qubit matrix action of `U` on wires `(c, t)` of an 8-qubit pure state. -/
noncomputable def applyTwo (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) (c t : Fin 8)
    (ψ : QState (Reg 8)) : QState (Reg 8) :=
  fun r : Reg 8 =>
    ∑ p : Bool × Bool, U (r c, r t) p * ψ (Function.update (Function.update r c p.1) t p.2)

/-- Standard `RY(θ) = exp(-i θ σ_Y / 2)` rotation matrix (paper p5-5, Eq. (12)). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => (-(Real.sin (θ / 2)) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- Apply one circuit gate to the current state; `cnot` uses Qatlib's `CNOT` matrix. -/
noncomputable def runGate (g : GateOp) (ψ : QState (Reg 8)) : QState (Reg 8) :=
  match g with
  | GateOp.ry w θ => applyOne (ryMatrix θ) w ψ
  | GateOp.cnot c t => applyTwo CNOT c t ψ

/-- Gates of one two-qubit convolution unitary from Eq. (12): `RY` on both wires, then `CNOT`.
The two `RY` gates act on distinct wires so their application order commutes. -/
def convGates (pair : Fin 8 × Fin 8) (ang : ℝ × ℝ) : List GateOp :=
  [GateOp.ry pair.1 ang.1, GateOp.ry pair.2 ang.2, GateOp.cnot pair.1 pair.2]

/-- Convolution layer gates over fixed `(control, target)` wire pairs. -/
noncomputable def convLayerGates {m : ℕ} (pairs : Fin m → Fin 8 × Fin 8)
    (angs : Fin m → ℝ × ℝ) : List GateOp :=
  (List.finRange m).flatMap fun k => convGates (pairs k) (angs k)

/-- Pooling layer gates: one `CNOT` per `(control, target)` pair (p6-12). -/
def poolLayerGates {m : ℕ} (pairs : Fin m → Fin 8 × Fin 8) : List GateOp :=
  (List.finRange m).map fun k => GateOp.cnot (pairs k).1 (pairs k).2

/-- `C1` `(control, target)` wire pairs from Fig. 3 (0-based for 1-based `(1,6)...(8,5)`, stride 5). -/
def c1Pairs : Fin 8 → Fin 8 × Fin 8 :=
  ![(0, 5), (1, 6), (2, 7), (3, 0), (4, 1), (5, 2), (6, 3), (7, 4)]

/-- `P1` CNOT `(control, target)` pairs from Fig. 3 (1-based `(8,1),(7,2),(6,3),(5,4)`). -/
def p1Pairs : Fin 4 → Fin 8 × Fin 8 :=
  ![(7, 0), (6, 1), (5, 2), (4, 3)]

/-- `C2` `(control, target)` wire pairs from Fig. 3 (1-based `(1,2),(2,3),(3,4),(4,1)`). -/
def c2Pairs : Fin 4 → Fin 8 × Fin 8 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0)]

/-- `P2` CNOT `(control, target)` pairs from Fig. 3 (1-based `(4,1),(3,2)`). -/
def p2Pairs : Fin 2 → Fin 8 × Fin 8 :=
  ![(3, 0), (2, 1)]

/-- `C3` `(control, target)` wire pair from Fig. 3 (1-based `(1,2)`). -/
def c3Pairs : Fin 1 → Fin 8 × Fin 8 :=
  ![(0, 1)]

/-- `P3` CNOT `(control, target)` pair from Fig. 3 (1-based `(2,1)`). -/
def p3Pairs : Fin 1 → Fin 8 × Fin 8 :=
  ![(1, 0)]

/-- Full QCNN forward gate sequence: AngleEmbedding, `C1`, `P1`, `C2`, `P2`, `C3`, `P3`.
After `P1`, `P2`, `P3` the surviving target wires are `{0,1,2,3}`, `{0,1}`, `{0}` (0-based),
i.e. 1-based `{1,2,3,4}`, `{1,2}`, `{1}`; measurement is on wire `0` (1-based wire `1`). -/
noncomputable def qcnnGateList (p : QCNNParams) (x : Fin 8 → ℝ) : List GateOp :=
  List.ofFn (fun i : Fin 8 => GateOp.ry i (x i)) ++
    convLayerGates c1Pairs p.c1 ++
    poolLayerGates p1Pairs ++
    convLayerGates c2Pairs p.c2 ++
    poolLayerGates p2Pairs ++
    convLayerGates c3Pairs p.c3 ++
    poolLayerGates p3Pairs

/-- One forward execution of the fixed QCNN circuit on candidate features `x`, starting from `|0...0⟩`.
Returns the pre-measurement pure state so no unstated `y_pred` threshold/probability formula is assumed. -/
noncomputable def runQCNN (p : QCNNParams) (x : Fin 8 → ℝ) : QState (Reg 8) :=
  (qcnnGateList p x).foldl (fun (ψ : QState (Reg 8)) (g : GateOp) => runGate g ψ)
    (Ket (ZeroStr 8))

/-- Execution trace of an inference run: one recorded output per circuit execution and its total count. -/
structure InferenceTrace (γ : Type*) where
  outputs : List γ
  count : ℕ

/-- Primitive for one circuit execution: evaluates `runCircuit x` once and adds one execution to the count. -/
noncomputable def execOnce {α γ : Type*} (runCircuit : α → γ) (x : α)
    (t : InferenceTrace γ) : InferenceTrace γ :=
  { outputs := t.outputs ++ [runCircuit x], count := t.count + 1 }

/-- QCNN prediction inference schedule: runs `runCircuit` once per test candidate via `execOnce`,
with no training-set argument or training-set reference (p11-11), no shots factor, and no threshold reruns. -/
noncomputable def runPrediction {α γ : Type*} (runCircuit : α → γ)
    (testCandidates : List α) : InferenceTrace γ :=
  testCandidates.foldl (fun (t : InferenceTrace γ) (x : α) => execOnce runCircuit x t)
    ({ outputs := [], count := 0 } : InferenceTrace γ)

/-- Total number of QCNN forward circuit executions `n_CE` for a prediction run on `testCandidates`
with fixed trained parameters `p`. -/
noncomputable def nCE (p : QCNNParams) (testCandidates : List (Fin 8 → ℝ)) : ℕ :=
  InferenceTrace.count (runPrediction (runQCNN p) testCandidates)

/-- Eq. (15) (`n_CE = n_Test`, p7-4, p7-5) for the author's QCNN inference stage, together with
prediction making no reference to the training set (p11-11): for every natural test set size
`n_Test ≥ 0` and every assignment of candidates indexed by `Fin n_Test` (each counted once),
the total circuit execution count of running the fixed QCNN circuit once per candidate equals `n_Test`. -/
def QCNNPredExecStatement : Prop :=
  ∀ (p : QCNNParams) (n_Test : ℕ) (inputOf : Fin n_Test → Fin 8 → ℝ),
    nCE p (List.ofFn inputOf) = n_Test


private theorem execOnce_foldl_count {α γ : Type*} (runCircuit : α → γ) (l : List α)
    (t : InferenceTrace γ) :
    (l.foldl (fun t x => execOnce runCircuit x t) t).count = t.count + l.length := by
  induction l generalizing t with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih (execOnce runCircuit x t)]
      simp [execOnce, List.length_cons, Nat.add_comm, Nat.add_left_comm]

end QCNNInference

/-- Eq. (15) and Fig. 3 (pp. 7, 11, `c010`): the explicit 8-qubit QCNN forward inference circuit
runs once per test candidate without referencing the training set, giving `n_CE = n_Test`. -/
theorem qcnn_pred_circuit_executions : QCNNInference.QCNNPredExecStatement := by
  intro p n_Test inputOf
  unfold QCNNInference.nCE QCNNInference.runPrediction
  rw [QCNNInference.execOnce_foldl_count]
  simp

/-- Eqs. (9), (15) (pp. 7, 11–12, `c011`): for fixed test set size `nTest` and fixed per-execution
runtime `dtCE`, QCNN prediction circuit count and estimated runtime are independent of `nTrain`
and scale as `O(1)`. -/
theorem qcnn_pred_time_constant_scaling :
    ∀ (nTest : ℕ) (dtCE : ℝ),
      (∀ nTrain : ℕ, QCNNScaling.qcnnPredCE nTrain nTest = nTest) ∧
      (∀ n₁ n₂ : ℕ,
        QCNNScaling.qcnnPredCE n₁ nTest = QCNNScaling.qcnnPredCE n₂ nTest ∧
          QCNNScaling.qcnnPredTime n₁ nTest dtCE = QCNNScaling.qcnnPredTime n₂ nTest dtCE) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun nTrain : ℕ => (QCNNScaling.qcnnPredCE nTrain nTest : ℝ)) (fun _ => (1 : ℝ)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun nTrain : ℕ => QCNNScaling.qcnnPredTime nTrain nTest dtCE) (fun _ => (1 : ℝ)) := by
  intro nTest dtCE
  refine ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound (nTest : ℝ)
    apply Filter.Eventually.of_forall
    intro nTrain
    simp [QCNNScaling.qcnnPredCE]
  · apply Asymptotics.IsBigO.of_bound |(nTest : ℝ) * dtCE|
    apply Filter.Eventually.of_forall
    intro nTrain
    simp [QCNNScaling.qcnnPredTime, QCNNScaling.qcnnPredCE, Real.norm_eq_abs]

end QatlibQuantumMachineLearning.Papers.PulsarQCNN23
