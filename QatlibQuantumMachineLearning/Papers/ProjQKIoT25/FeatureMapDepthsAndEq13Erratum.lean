module

public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Basic
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabularyDefs
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
public import Qatlib.Concepts.Information.States.UnbiasedBases.ThreeBasis.EulerDecomposition
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-
Two-qubit circuit depth bounds O(1), O(n), O(n²) (§5.1, p. 8) and Eq. (13) missing-i erratum (p. 5)
for D'Amore et al. (Array 29 (2026) 100695, arXiv:2505.14593v2).
-/

namespace QatlibQuantumMachineLearning.Papers.ProjQKIoT25

section Section_C001

/-!
# Two-qubit-gate depth of the RotX feature map (SourceD01N86, c001)

Target for the assertion in Sec. 5.1, p. 8, left column, second paragraph:
"With a simple analysis, it can be seen that D is O(1) with the feature maps RotX and 3D".

`D` is the circuit depth counted in two-qubit gates only, and the RotX feature map is the
circuit of Eq. (12), p. 4:

`|x_i⟩ = ⊗_{j=1}^{n} e^{-i x_ij X_j / 2} |0^n⟩`.

The circuit is modeled literally as the local gate list that applies the single-qubit X rotation
`e^{-i x_j X / 2}` to each wire `j` of an `n`-wire Boolean register. `D` is the two-qubit-gate
layer depth of such a list: the longest chain of two-qubit gates in which consecutive gates share
a wire. The paper does not fix a scheduling convention for `D`; this is the parallel-layer
reading, and the same bound holds for the sequential two-qubit gate count.
-/


namespace C001

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

noncomputable section

/-- Single-qubit X rotation `e^{-i θ X / 2}` of Eq. (12). -/
def rotX (θ : ℝ) : Matrix Bool Bool ℂ :=
  NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • PauliX)

/-- The RotX gate on wire `j` for the datum `x`: the single-qubit rotation `e^{-i x_j X_j / 2}`
of Eq. (12), placed on wire `j`. -/
def rotXGate (n : ℕ) (x : Fin n → ℝ) (j : Fin n) : ReflectionGate n :=
  Sum.inl (j, rotX (x j))

/-- The RotX feature-map circuit of Eq. (12): one X rotation per wire, in wire order, acting on
the all-zero register state `|0^n⟩`. -/
def rotXCircuit (n : ℕ) (x : Fin n → ℝ) : List (ReflectionGate n) :=
  (List.finRange n).map (rotXGate n x)

/-- A local gate is a two-qubit gate when it touches exactly two wires. -/
def IsTwoQubitGate {n : ℕ} (g : ReflectionGate n) : Prop :=
  (reflectionGateWires g).card = 2

instance {n : ℕ} (g : ReflectionGate n) : Decidable (IsTwoQubitGate g) :=
  inferInstanceAs (Decidable ((reflectionGateWires g).card = 2))

/-- Longest remaining chain of two-qubit gates ending on wire `w`, for the gates of `gs` that are
still to be executed and the current chain length `a v` of each wire `v`. A two-qubit gate sits
one level above the longest remaining chain among the wires it touches; every other gate leaves
all chains unchanged. -/
def twoQubitTrailFrom {n : ℕ} :
    List (ReflectionGate n) → (Fin n → ℕ) → Fin n → ℕ
  | [], a => a
  | g :: gs, a => fun w =>
      if IsTwoQubitGate g ∧ w ∈ reflectionGateWires g then
        1 + (reflectionGateWires g).sup (twoQubitTrailFrom gs a)
      else twoQubitTrailFrom gs a w

/-- Longest chain of two-qubit gates ending on each wire, measured from the empty circuit. -/
def twoQubitTrail {n : ℕ} (gs : List (ReflectionGate n)) : Fin n → ℕ :=
  twoQubitTrailFrom gs (fun _ => 0)

/-- The two-qubit-gate depth `D` of a local gate list: the longest chain of two-qubit gates in
which consecutive gates share a wire, i.e. the number of parallel two-qubit gate layers. -/
def twoQubitDepth {n : ℕ} (gs : List (ReflectionGate n)) : ℕ :=
  Finset.univ.sup (twoQubitTrail gs)

/-- Author's assertion (Sec. 5.1, p. 8): the two-qubit-gate depth `D` of the RotX feature map of
Eq. (12) is `O(1)`, that is, bounded by a constant independent of the number of qubits `n`, for
every input datum `x`. -/
def Candidate : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (x : Fin n → ℝ), twoQubitDepth (rotXCircuit n x) ≤ c

end

end C001

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open C001

/-- If no gate of `gs` is a two-qubit gate, then the two-qubit trail of `gs` starting from the
wire levels `a` returns `a` unchanged: every gate falls through to the recursive call. -/
private theorem twoQubitTrailFrom_of_not_two_qubit {n : ℕ} (gs : List (ReflectionGate n))
    (h : ∀ g ∈ gs, ¬ IsTwoQubitGate g) :
    ∀ (a : Fin n → ℕ) (w : Fin n), twoQubitTrailFrom gs a w = a w := by
  induction gs with
  | nil => intro a w; rfl
  | cons g gs ih =>
      intro a w
      have hg : ¬ IsTwoQubitGate g := h g List.mem_cons_self
      have hne : ¬ (IsTwoQubitGate g ∧ w ∈ reflectionGateWires g) := fun hc => hg hc.1
      simp only [twoQubitTrailFrom]
      rw [ite_eq_right hne]
      exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) a w

/-- §5.1, p. 8 (`c001`): the RotX feature map (Eq. (12)) has O(1) two-qubit gate depth. -/
theorem rotx_two_qubit_depth_const : C001.Candidate := by
  refine ⟨0, fun n x => ?_⟩
  have hall : ∀ g ∈ rotXCircuit n x, ¬ IsTwoQubitGate g := by
    intro g hg
    have hmap : g ∈ (List.finRange n).map (rotXGate n x) := hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hmap
    intro hcard
    change ({j} : Finset (Fin n)).card = 2 at hcard
    have h1 : ({j} : Finset (Fin n)).card = 1 := Finset.card_singleton j
    omega
  show Finset.univ.sup (twoQubitTrail (rotXCircuit n x)) ≤ 0
  refine Finset.sup_le fun w _ => ?_
  have h0 : twoQubitTrail (rotXCircuit n x) w = 0 :=
    twoQubitTrailFrom_of_not_two_qubit (rotXCircuit n x) hall (fun _ => 0) w
  exact le_of_eq h0

/- 评审记录：冻结目标 c001 的 RotX 特征映射（式 12）中每个门都是作用于单根连线的
单比特 X 旋转，`reflectionGateWires` 基数为 1，故 `IsTwoQubitGate` 对所有门为假。
`twoQubitTrailFrom` 在每一步都走 else 分支并原样返回初始水平，于是每根连线上的
两比特门链长恒为 0，`twoQubitDepth = Finset.univ.sup 0 = 0`。取 `c = 0` 即得
`pilot_verified`，与原文 "D is O(1)" 一致（此处给出更强的精确值 D = 0）。 -/

end Section_C001

section Section_C002

/-!
# 3D feature map two-qubit depth for SourceD01N86 (claim c002)

Source: *Assessing Projected Quantum Kernels for the Classification of IoT Data*,
Sec. 3.2 (Fig. 5 and p5-7) and Sec. 5.1 (p8-5, p8-6).

The paper defines the depth `D` of a feature map in terms of two-qubit gates only
("we consider the circuit depth in terms of two-qubit gates only", p8-6) and states
that `D` is `O(1)` for the `3D` encoding, where `3D` is the circuit of Fig. 5 without
the circular CNOT gates (those belong to `3D-CNOT`).
-/


namespace C002

open Qatlib.Foundations.PureStateMath (boolEquivFin2)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2 (axisRot)

/-- Standard single-qubit rotation `RX θ = exp(-i θ X / 2)` in the `Bool` computational
basis (`false` is `|0⟩`, `true` is `|1⟩`), using the half-angle `axisRot` convention. -/
noncomputable def rxBool (θ : ℝ) : Matrix Bool Bool ℂ :=
  relabelGate boolEquivFin2.symm (axisRot 1 0 0 θ)

/-- Standard single-qubit rotation `RY θ = exp(-i θ Y / 2)` in the `Bool` computational
basis, equal to `relabelGate boolEquivFin2.symm (Euler.ryMat θ)`. -/
noncomputable def ryBool (θ : ℝ) : Matrix Bool Bool ℂ :=
  relabelGate boolEquivFin2.symm (axisRot 0 1 0 θ)

/-- Standard single-qubit rotation `RZ θ = exp(-i θ Z / 2)` in the `Bool` computational
basis, equal to `relabelGate boolEquivFin2.symm (Euler.rzMat θ)`. -/
noncomputable def rzBool (θ : ℝ) : Matrix Bool Bool ℂ :=
  relabelGate boolEquivFin2.symm (axisRot 0 0 1 θ)

/-- The `3D` feature map circuit on `n` qubits, without any CNOT gates: on each wire `k`
the three single-qubit rotations `RX (x k)`, `RY (x k)`, `RZ (x k)` in that order.
The list is in execution order (the head acts first, as in `reflectionProgramMatrix`).
At `n = 6`, wire `k` corresponds to `q_k` in Fig. 5 and `x k` to `x_{k+1}`. -/
noncomputable def threeDCircuit (n : ℕ) (x : Fin n → ℝ) : List (ReflectionGate n) :=
  (List.finRange n).flatMap fun k =>
    [Sum.inl (k, rxBool (x k)), Sum.inl (k, ryBool (x k)), Sum.inl (k, rzBool (x k))]

/-- One step of the two-qubit-layer schedule along wires: single-qubit gates leave the
per-wire two-qubit layer counters unchanged, while a CNOT on `(c, t)` is placed in layer
`max (avail c) (avail t) + 1` and updates the counters of wires `c` and `t`. -/
def twoQubitAvailStep {n : ℕ} (avail : Fin n → ℕ) (g : ReflectionGate n) : Fin n → ℕ :=
  match g with
  | Sum.inl _ => avail
  | Sum.inr (c, t) =>
      let l := max (avail c) (avail t) + 1
      Function.update (Function.update avail c l) t l

/-- Circuit depth in terms of two-qubit gates only (p8-6): the number of parallel layers
occupied by the two-qubit gates (`Sum.inr`, i.e. CNOTs) after ignoring single-qubit gates.
Equivalently, the height of the precedence poset on two-qubit gates ordered along shared
wires; it is `0` exactly when the circuit has no two-qubit gates. -/
def twoQubitDepth {n : ℕ} (gs : List (ReflectionGate n)) : ℕ :=
  Finset.sup Finset.univ (gs.foldl twoQubitAvailStep (fun _ : Fin n => (0 : ℕ)))

/-- Paper claim (p8-6): for the `3D` feature map (without CNOTs), the two-qubit-gate depth
`D` is a function of the qubit/feature count `n` and satisfies `D = O(1)` as `n → ∞`,
uniformly in the feature values (parameterized per dimension by `x`). -/
def Candidate : Prop :=
  ∀ x : (n : ℕ) → Fin n → ℝ,
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ((twoQubitDepth (threeDCircuit n (x n)) : ℕ) : ℝ))
      (fun _ : ℕ => (1 : ℝ))

end C002

namespace C002

private lemma foldl_threeD_single {n : ℕ} (l : List (Fin n)) (x : Fin n → ℝ) (avail : Fin n → ℕ) :
    (l.flatMap fun k =>
      [Sum.inl (k, rxBool (x k)), Sum.inl (k, ryBool (x k)), Sum.inl (k, rzBool (x k))]).foldl
      twoQubitAvailStep avail = avail := by
  induction l generalizing avail with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ih avail

private lemma twoQubitDepth_threeDCircuit {n : ℕ} (x : Fin n → ℝ) :
    twoQubitDepth (threeDCircuit n x) = 0 := by
  unfold twoQubitDepth threeDCircuit
  rw [foldl_threeD_single]
  simp

end C002

/-- §5.1, p. 8 (`c002`): the 3D feature map without CNOTs (Fig. 5) has O(1) two-qubit gate depth. -/
theorem three_d_two_qubit_depth_const : C002.Candidate := by
  intro x
  have h : (fun n : ℕ =>
      ((C002.twoQubitDepth (C002.threeDCircuit n (x n)) : ℕ) : ℝ)) =
      fun _ => (0 : ℝ) := by
    funext n
    rw [C002.twoQubitDepth_threeDCircuit]
    simp
  rw [h]
  exact Asymptotics.isBigO_zero _ _

end Section_C002

section Section_C003

open Qatlib.Foundations.PureStateMath (PauliX PauliZ)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliYBool)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates (ReflectionGate)

namespace C003

/-- Single-qubit X rotation `exp (-i θ X / 2)` on a Boolean qubit, matching Eq. (12). -/
noncomputable def rotX (θ : ℝ) : Matrix Bool Bool ℂ :=
  Complex.ofReal (Real.cos (θ / 2)) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * Complex.ofReal (Real.sin (θ / 2))) • PauliX

/-- Single-qubit Y rotation `exp (-i θ Y / 2)`. -/
noncomputable def rotY (θ : ℝ) : Matrix Bool Bool ℂ :=
  Complex.ofReal (Real.cos (θ / 2)) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * Complex.ofReal (Real.sin (θ / 2))) • pauliYBool

/-- Single-qubit Z rotation `exp (-i θ Z / 2)`. -/
noncomputable def rotZ (θ : ℝ) : Matrix Bool Bool ℂ :=
  Complex.ofReal (Real.cos (θ / 2)) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * Complex.ofReal (Real.sin (θ / 2))) • PauliZ

/-- The 3D rotation part of 3D-CNOT: X, Y, Z rotations in this order on every qubit
(Sec. 3.2, Fig. 5). Single-qubit gates on distinct wires commute, so listing layer by
layer gives the same circuit action as listing per wire. -/
noncomputable def threeDRotations (n : ℕ) (θ : Fin n → ℝ) : List (ReflectionGate n) :=
  (List.finRange n).map (fun j => Sum.inl (j, rotX (θ j))) ++
    (List.finRange n).map (fun j => Sum.inl (j, rotY (θ j))) ++
    (List.finRange n).map (fun j => Sum.inl (j, rotZ (θ j)))

/-- The circular CNOT layer `q_j → q_{(j+1) mod n}` in figure order, for `j = 0, ..., n-1`
(Fig. 5: `q_0→q_1, ..., q_5→q_0`; Fig. 6(b): `q_0→q_1, q_1→q_2, q_2→q_0`). -/
def cnotRing (n : ℕ) : List (ReflectionGate n) :=
  (List.finRange n).map fun j =>
    Sum.inr (j, ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩)

/-- The 3D-CNOT gate list: the 3D single-qubit rotations followed by the circular CNOTs. -/
noncomputable def threeDCNOTGates (n : ℕ) (θ : Fin n → ℝ) : List (ReflectionGate n) :=
  threeDRotations n θ ++ cnotRing n

/-- One scheduling step for the two-qubit-only depth: single-qubit gates leave the wire
trail heights unchanged; a CNOT on `(c, t)` sits one layer above `max (level c) (level t)`
and updates both wires. This is the longest two-qubit gate chain sharing wires in the
filtered circuit DAG (single-qubit gates contribute zero to `D`, Sec. 5.1). -/
def twoQubitStep {n : ℕ} (level : Fin n → ℕ) : ReflectionGate n → Fin n → ℕ
  | Sum.inl _ => level
  | Sum.inr (c, t) =>
      Function.update (Function.update level c (max (level c) (level t) + 1)) t
        (max (level c) (level t) + 1)

/-- Wire trail heights after executing `gs` from left to right from a zero baseline. -/
def twoQubitLevels {n : ℕ} (gs : List (ReflectionGate n)) : Fin n → ℕ :=
  gs.foldl twoQubitStep (fun _ : Fin n => (0 : ℕ))

/-- Two-qubit-gate-only circuit depth `D` of a gate list. -/
def twoQubitDepth {n : ℕ} (gs : List (ReflectionGate n)) : ℕ :=
  Finset.univ.sup (twoQubitLevels gs)

/-- Two-qubit depth `D(n)` of 3D-CNOT on `n` qubits. `twoQubitStep` ignores all `Sum.inl`
gates, so this value is independent of the rotation angle vector `θ`. -/
noncomputable def threeDCNOTDepth (n : ℕ) : ℕ :=
  twoQubitDepth (threeDCNOTGates n (fun _ => 0))

/-- Author's claim (Sec. 5.1, p.8, anchor p8-6): for the 3D-CNOT feature map,
the two-qubit-gate-only circuit depth `D` satisfies `D = O(n)` as the number of
features/qubits `n` grows. -/
def Candidate : Prop :=
  Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (threeDCNOTDepth n : ℝ))
    (fun n : ℕ => (n : ℝ))

end C003

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates (ReflectionGate)

namespace C003
namespace DepthProof

private def nxt {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩

private def ringCNOT {n : ℕ} (j : Fin n) : ReflectionGate n :=
  Sum.inr (j, nxt j)

private def ringLevels (n k : ℕ) : Fin n → ℕ :=
  ((List.finRange n).take k).foldl (fun acc j => twoQubitStep acc (ringCNOT j)) (fun _ => 0)

private lemma ringLevels_succ {n k : ℕ} (hk : k < n) :
    ringLevels n (k + 1) =
      twoQubitStep (ringLevels n k) (ringCNOT ⟨k, hk⟩) := by
  have hlen : k < (List.finRange n).length := by simpa using hk
  have hget : (List.finRange n)[k] = (⟨k, hk⟩ : Fin n) := by
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl
  unfold ringLevels
  rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, List.foldl_cons,
    List.foldl_nil, hget]

private lemma foldl_twoQubitStep_map_inl {n : ℕ} (l : List (Fin n))
    (f : Fin n → Matrix Bool Bool ℂ) (acc : Fin n → ℕ) :
    (l.map (fun j => (Sum.inl (j, f j) : ReflectionGate n))).foldl twoQubitStep acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, List.foldl_cons]
      exact ih acc

private lemma foldl_threeDRotations {n : ℕ} (θ : Fin n → ℝ) (acc : Fin n → ℕ) :
    (threeDRotations n θ).foldl twoQubitStep acc = acc := by
  simp only [threeDRotations, List.foldl_append, foldl_twoQubitStep_map_inl]

private lemma twoQubitLevels_threeDCNOTGates (n : ℕ) (θ : Fin n → ℝ) :
    twoQubitLevels (threeDCNOTGates n θ) = twoQubitLevels (cnotRing n) := by
  simp only [twoQubitLevels, threeDCNOTGates, List.foldl_append, foldl_threeDRotations]

private lemma twoQubitLevels_cnotRing_eq_ringLevels (n : ℕ) :
    twoQubitLevels (cnotRing n) = ringLevels n n := by
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  simp only [twoQubitLevels, cnotRing, ringLevels, htake, List.foldl_map, ringCNOT, nxt]

private lemma twoQubitStep_le_bound {n : ℕ} (l : Fin n → ℕ) (j i : Fin n) (b : ℕ)
    (hj : l j ≤ b) (ht : l (nxt j) ≤ b) (hi : l i ≤ b) :
    twoQubitStep l (ringCNOT j) i ≤ b + 1 := by
  unfold ringCNOT
  simp only [twoQubitStep, Function.update_apply]
  split_ifs <;> omega

private lemma ringLevels_le {n k : ℕ} (hk : k ≤ n) : ∀ i : Fin n, ringLevels n k i ≤ k := by
  revert hk
  induction k with
  | zero => intro _ i; exact Nat.zero_le 0
  | succ k ih =>
      intro hk i
      have hk' : k < n := by omega
      have hle := ih (Nat.le_of_lt hk')
      rw [ringLevels_succ hk']
      apply twoQubitStep_le_bound <;> exact hle _

private lemma twoQubitStep_at_src {n : ℕ} (l : Fin n → ℕ) (j : Fin n) :
    twoQubitStep l (ringCNOT j) j = max (l j) (l (nxt j)) + 1 := by
  simp only [ringCNOT, twoQubitStep, Function.update_apply]
  by_cases h : j = nxt j
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    simp

private lemma twoQubitStep_at_nxt {n : ℕ} (l : Fin n → ℕ) (j i : Fin n) (hit : i = nxt j) :
    twoQubitStep l (ringCNOT j) i = max (l j) (l (nxt j)) + 1 := by
  subst hit
  simp [twoQubitStep, ringCNOT]

private lemma ringLevels_diag {n k : ℕ} (hk : k < n) : ringLevels n k ⟨k, hk⟩ = k := by
  revert hk
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hle : ringLevels n k (nxt ⟨k, hk'⟩) ≤ k := ringLevels_le (Nat.le_of_lt hk') _
      have hit : (⟨k + 1, hk⟩ : Fin n) = nxt (⟨k, hk'⟩ : Fin n) := by
        apply Fin.ext
        exact (Nat.mod_eq_of_lt hk).symm
      rw [ringLevels_succ hk', twoQubitStep_at_nxt _ _ _ hit, ih hk']
      omega

private lemma threeDCNOTDepth_eq {n : ℕ} (hn : 0 < n) : threeDCNOTDepth n = n := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  unfold threeDCNOTDepth twoQubitDepth
  rw [twoQubitLevels_threeDCNOTGates, twoQubitLevels_cnotRing_eq_ringLevels]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact ringLevels_le le_rfl i
  · rw [ringLevels_succ (Nat.lt_succ_self m)]
    refine le_trans ?_ (Finset.le_sup (s := Finset.univ)
      (Finset.mem_univ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))))
    rw [twoQubitStep_at_src, ringLevels_diag (Nat.lt_succ_self m)]
    omega

end DepthProof
end C003

open C003.DepthProof

/-- §5.1, p. 8 (`c003`): the 3D-CNOT feature map with circular CNOT ring (Fig. 5) has O(n) two-qubit gate depth. -/
theorem three_d_cnot_two_qubit_depth_linear : C003.Candidate := by
  unfold C003.Candidate
  refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  rw [threeDCNOTDepth_eq (by omega)]
  simp

end Section_C003

section Section_C004

namespace C004

/-- Gate-level instructions of the Trotterized encoding circuit in Fig. 6(e) (p. 6)
and Eq. (13) (p. 5). `prep q` is the single-qubit state-preparation unitary preparing
the initial product state `⊗_j |ψ_j⟩` from `|0⟩` (drawn as `State Preparation` boxes). -/
inductive Gate where
  | prep (q : ℕ)
  | cnot (control target : ℕ)
  | rz (q : ℕ) (angle : ℝ)
  | rx (q : ℕ) (angle : ℝ)
  | h (q : ℕ)

/-- One greedy ASAP scheduling step for two-qubit depth.
Only `cnot` gates advance the per-qubit availability clock by one layer; all
single-qubit gates (including state preparation and basis changes) consume zero
two-qubit layers. The second component records the running makespan. -/
def schedStep (s : (ℕ → ℕ) × ℕ) (g : Gate) : (ℕ → ℕ) × ℕ :=
  match g with
  | .cnot a b =>
      let d := max (s.1 a) (s.1 b) + 1
      (fun q => if q = a ∨ q = b then d else s.1 q, max s.2 d)
  | _ => s

/-- Circuit depth `D` in terms of two-qubit gates only (Sec. 5.1, p. 8, anchor `p8-6`):
parallel layer depth of the two-qubit gates in circuit order, ignoring single-qubit gates. -/
def twoQubitDepth (gates : List Gate) : ℕ :=
  (gates.foldl schedStep (fun _ => 0, 0)).2

/-- One Pauli-rotation pair block on qubits `(c, t)` as drawn in Fig. 6(e):
`ZZ` (`CNOT–R_Z–CNOT`), `YY` (`R_X(π/2)` basis change, `CNOT–R_Z–CNOT`, `R_X(-π/2)`),
and `XX` (`H` basis change, `CNOT–R_Z–CNOT`, `H`). Each block contains 6 `CNOT` gates. -/
noncomputable def pairBlock (rzAngle : ℝ) (c t : ℕ) : List Gate :=
  [Gate.cnot c t, Gate.rz t rzAngle, Gate.cnot c t] ++
  [Gate.rx c (Real.pi / 2), Gate.rx t (Real.pi / 2),
    Gate.cnot c t, Gate.rz t rzAngle, Gate.cnot c t,
    Gate.rx c (-(Real.pi / 2)), Gate.rx t (-(Real.pi / 2))] ++
  [Gate.h c, Gate.h t, Gate.cnot c t, Gate.rz t rzAngle, Gate.cnot c t, Gate.h c, Gate.h t]

/-- Fixed number of Trotter steps `T = 20` used in the experiments (Sec. 3.2, p. 5, `p5-4`
and Fig. 6 caption `p6-1`). -/
def numSteps : ℕ := 20

/-- Evolution time `t = n / 3` (Sec. 3.2, p. 5, `p5-4`). -/
noncomputable def evolutionTime (n : ℕ) : ℝ := (n : ℝ) / 3

/-- Per-pair parameter `phi_j = (t / T) * x_j` binding Eq. (13)'s `x_{ij}` to Fig. 6(e)'s `phi_j`. -/
noncomputable def phi (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  (evolutionTime n / (numSteps : ℝ)) * x j

/-- One Trotter step for `n` qubits, following Fig. 6(e)'s circular pair sequence:
for `n = 3` the pairs are `(0, 1)`, `(1, 2)`, `(2, 0)` with parameters `phi_0`, `phi_1`, `phi_2`.
Fig. 6(e) labels each `R_Z` angle by `2.0 * phi_j`, so the `rz` angle is `2 * phi n x j`. -/
noncomputable def trotterStep (n : ℕ) (x : ℕ → ℝ) : List Gate :=
  (List.range n).flatMap (fun j => pairBlock (2 * phi n x j) j ((j + 1) % n))

/-- Trotterized feature map circuit on `n` qubits: single-qubit state preparation of
`⊗_j |ψ_j⟩` once at the start, followed by `T = 20` Trotter steps (Eq. (13) and Fig. 6(e)). -/
noncomputable def trotterCircuit (n : ℕ) (x : ℕ → ℝ) : List Gate :=
  (List.range n).map Gate.prep ++ (List.range numSteps).flatMap (fun _ => trotterStep n x)

/-- Source `c004` (Sec. 5.1, p. 8, `p8-6`): for the Trotterized feature map, the circuit
depth `D` counting two-qubit gates only satisfies `D = O(n)`, with `T = 20` and `t = n/3`
fixed as specified on p. 5. The bound is uniform over input vectors `x`. -/
def Candidate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : ℕ → ℝ,
    (twoQubitDepth (trotterCircuit n x) : ℝ) ≤ C * (n : ℝ)

end C004

namespace C004

private lemma pilot_schedStep_spec (s : (ℕ → ℕ) × ℕ) (g : Gate)
    (hs : ∀ q, s.1 q ≤ s.2) :
    (∀ q, (schedStep s g).1 q ≤ (schedStep s g).2) ∧ (schedStep s g).2 ≤ s.2 + 1 := by
  cases g with
  | cnot a b =>
      have hmax : max (s.1 a) (s.1 b) ≤ s.2 := max_le (hs a) (hs b)
      constructor
      · intro q
        by_cases h : q = a ∨ q = b
        · show (if q = a ∨ q = b then max (s.1 a) (s.1 b) + 1 else s.1 q) ≤
            max s.2 (max (s.1 a) (s.1 b) + 1)
          rw [ite_eq_left h]
          exact le_max_right _ _
        · show (if q = a ∨ q = b then max (s.1 a) (s.1 b) + 1 else s.1 q) ≤
            max s.2 (max (s.1 a) (s.1 b) + 1)
          rw [ite_eq_right h]
          exact le_trans (hs q) (le_max_left _ _)
      · show max s.2 (max (s.1 a) (s.1 b) + 1) ≤ s.2 + 1
        exact max_le (Nat.le_succ s.2) (by omega)
  | prep _ => exact ⟨hs, Nat.le_succ s.2⟩
  | rz _ _ => exact ⟨hs, Nat.le_succ s.2⟩
  | rx _ _ => exact ⟨hs, Nat.le_succ s.2⟩
  | h _ => exact ⟨hs, Nat.le_succ s.2⟩

private lemma pilot_foldl_snd_le (gates : List Gate) :
    ∀ (s : (ℕ → ℕ) × ℕ), (∀ q, s.1 q ≤ s.2) →
      (gates.foldl schedStep s).2 ≤ s.2 + gates.length := by
  induction gates with
  | nil => intro _ _; simp
  | cons g gs ih =>
      intro s hs
      obtain ⟨hinv, hstep⟩ := pilot_schedStep_spec s g hs
      have hrec := ih (schedStep s g) hinv
      rw [List.foldl_cons, List.length_cons]
      omega

private lemma pilot_twoQubitDepth_le_length (gates : List Gate) :
    twoQubitDepth gates ≤ gates.length := by
  have h := pilot_foldl_snd_le gates (fun _ => 0, 0) (fun _ => Nat.zero_le 0)
  simpa [twoQubitDepth] using h

private lemma pilot_length_flatMap_le (l : List ℕ) (f : ℕ → List Gate) (k : ℕ) :
    (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
      intro hf
      have h1 := hf a (by simp)
      have h2 := ih (fun b hb => hf b (by simp [hb]))
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private lemma pilot_pairBlock_length (angle : ℝ) (c t : ℕ) :
    (pairBlock angle c t).length = 17 := by
  simp [pairBlock]

private lemma pilot_trotterStep_length_le (n : ℕ) (x : ℕ → ℝ) :
    (trotterStep n x).length ≤ n * 17 := by
  have h := pilot_length_flatMap_le (List.range n)
    (fun j => pairBlock (2 * phi n x j) j ((j + 1) % n)) 17
    (by intro a _; rw [pilot_pairBlock_length])
  simpa only [trotterStep, List.length_range] using h

private lemma pilot_trotterCircuit_length_le (n : ℕ) (x : ℕ → ℝ) :
    (trotterCircuit n x).length ≤ 341 * n := by
  have h1 := pilot_length_flatMap_le (List.range numSteps) (fun _ => trotterStep n x) (n * 17)
    (by intro _ _; exact pilot_trotterStep_length_le n x)
  have hnum : (List.range numSteps).length = 20 := by simp [numSteps]
  rw [hnum] at h1
  simp only [trotterCircuit, List.length_append, List.length_map, List.length_range]
  omega

end C004

open C004 in
/-- §5.1, p. 8 (`c004`): the Trotterized feature map (Eq. (13), Fig. 6(e), T = 20) has O(n) two-qubit gate depth. -/
theorem trotterized_two_qubit_depth_linear : C004.Candidate := by
  refine ⟨341, by norm_num, 0, fun n _ x => ?_⟩
  have h1 := pilot_twoQubitDepth_le_length (trotterCircuit n x)
  have h2 := pilot_trotterCircuit_length_le n x
  have hnat : twoQubitDepth (trotterCircuit n x) ≤ 341 * n := Nat.le_trans h1 h2
  exact_mod_cast hnat

end Section_C004

section Section_C005

namespace C005

/-- Gate occurrences of the ZZ feature map relevant to wire-based scheduling.
`phase q` is a one-qubit phase rotation `P` on qubit `q`; its angle value does not
change the set of wires it touches or whether it is a two-qubit gate. -/
inductive ZZGate (n : ℕ) where
  | hadamard (q : Fin n)
  | phase (q : Fin n)
  | cnot (control target : Fin n)

/-- All unordered qubit pairs `i < j` in lexicographic order (`entanglement = "full"`). -/
def fullPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j => if i < j then some (i, j) else none

/-- One repetition of ZZFeatureMap as drawn in Fig. 6(c): Hadamards on every qubit,
then `P` on every qubit, then for each pair `(i, j)` two CNOTs from `i` to `j`
around a phase gate on the target qubit `j`. -/
def zzLayer (n : ℕ) : List (ZZGate n) :=
  (List.finRange n).map ZZGate.hadamard ++
    (List.finRange n).map ZZGate.phase ++
      (fullPairs n).flatMap fun p =>
        [.cnot p.1 p.2, .phase p.2, .cnot p.1 p.2]

/-- The feature map instruction word with the paper's default `reps = 2`. -/
def zzFeatureMapWord (n : ℕ) : List (ZZGate n) :=
  zzLayer n ++ zzLayer n

variable {n : ℕ}

/-- Longest remaining chain of two-qubit gates linked by shared wires when the
remaining suffix `p` is executed above baseline trail `a`. One-qubit gates add
no two-qubit depth and are skipped in the chain. -/
def twoQTrailFrom : List (ZZGate n) → (Fin n → ℕ) → Fin n → ℕ
  | [], a => a
  | .hadamard _ :: p, a => twoQTrailFrom p a
  | .phase _ :: p, a => twoQTrailFrom p a
  | .cnot c t :: p, a =>
      let b := twoQTrailFrom p a
      fun w =>
        if w ∈ ({c, t} : Finset (Fin n)) then
          1 + Finset.sup {c, t} b
        else
          b w

/-- Circuit depth in terms of two-qubit gates only: the longest chain of
two-qubit gates in which consecutive gates share a qubit. -/
def zzTwoQDepth (n : ℕ) : ℕ :=
  Finset.sup Finset.univ (twoQTrailFrom (zzFeatureMapWord n) (fun _ => 0))

/-- Sec. 5.1, p. 8 (`p8-6`): for the ZZFeatureMap with default `reps = 2` and
`entanglement = "full"` (`p5-6`, Fig. 6(c) `p6-1`), the two-qubit-gate depth `D`
satisfies `D = O(n^2)` as the qubit/feature count `n` tends to infinity. -/
def Candidate : Prop :=
  Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (zzTwoQDepth n : ℝ))
    (fun n : ℕ => (n : ℝ) ^ 2)

end C005

namespace C005Proof

open C005

private lemma length_flatMap_le_of_forall {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx := h x
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private lemma fullPairs_length_le (n : ℕ) : (fullPairs n).length ≤ n * n := by
  unfold fullPairs
  have h := length_flatMap_le_of_forall (List.finRange n)
    (fun i => (List.finRange n).filterMap fun j => if i < j then some (i, j) else none) n
    (fun i => by
      have hlen := List.length_filterMap_le
        (fun j => if i < j then some (i, j) else none) (List.finRange n)
      simpa using hlen)
  simpa using h

private lemma zzFeatureMapWord_length_le (n : ℕ) : (zzFeatureMapWord n).length ≤ 10 * (n * n) := by
  have hp := fullPairs_length_le n
  have hblock :
      ((fullPairs n).flatMap fun p =>
        ([ZZGate.cnot p.1 p.2, ZZGate.phase p.2, ZZGate.cnot p.1 p.2] : List (ZZGate n))).length ≤
          (fullPairs n).length * 3 :=
    length_flatMap_le_of_forall (fullPairs n)
      (fun p => [ZZGate.cnot p.1 p.2, ZZGate.phase p.2, ZZGate.cnot p.1 p.2]) 3
      (fun p => by simp)
  have hlayer : (zzLayer n).length ≤ n + n + (fullPairs n).length * 3 := by
    unfold zzLayer
    simp only [List.length_append, List.length_map, List.length_finRange]
    omega
  have hword : (zzFeatureMapWord n).length = (zzLayer n).length + (zzLayer n).length := by
    unfold zzFeatureMapWord
    simp only [List.length_append]
  have hn := Nat.le_mul_self n
  omega

variable {n : ℕ}

private lemma twoQTrailFrom_le (p : List (ZZGate n)) (a : Fin n → ℕ) (B : ℕ)
    (ha : ∀ v, a v ≤ B) : ∀ w, twoQTrailFrom p a w ≤ B + p.length := by
  induction p with
  | nil =>
      intro w
      simpa [twoQTrailFrom] using ha w
  | cons g p ih =>
      cases g with
      | hadamard q =>
          intro w
          simp only [twoQTrailFrom, List.length_cons]
          have h := ih w
          omega
      | phase q =>
          intro w
          simp only [twoQTrailFrom, List.length_cons]
          have h := ih w
          omega
      | cnot c t =>
          intro w
          have hb : ∀ v, twoQTrailFrom p a v ≤ B + p.length := ih
          have hsup : Finset.sup {c, t} (twoQTrailFrom p a) ≤ B + p.length := by
            apply Finset.sup_le
            intro v _
            exact hb v
          simp only [twoQTrailFrom, List.length_cons]
          by_cases hw : w ∈ ({c, t} : Finset (Fin n))
          · rw [ite_eq_left hw]
            omega
          · rw [ite_eq_right hw]
            have hw' := hb w
            omega

private lemma zzTwoQDepth_le (n : ℕ) : zzTwoQDepth n ≤ 10 * (n * n) := by
  have htrail := twoQTrailFrom_le (zzFeatureMapWord n) (fun _ => 0) 0 (fun v => Nat.le_refl 0)
  have hword := zzFeatureMapWord_length_le n
  unfold zzTwoQDepth
  apply Finset.sup_le
  intro w _
  have hw := htrail w
  omega

end C005Proof

/-- §5.1, p. 8 (`c005`): the ZZFeatureMap (reps = 2, full entanglement, Fig. 6(c)) has O(n²) two-qubit gate depth. -/
theorem zz_feature_map_two_qubit_depth_quadratic : C005.Candidate := by
  unfold C005.Candidate
  apply Asymptotics.IsBigO.of_bound 10
  apply Filter.Eventually.of_forall
  intro n
  have hdepth : C005.zzTwoQDepth n ≤ 10 * (n * n) :=
    C005Proof.zzTwoQDepth_le n
  have hreal : ((C005.zzTwoQDepth n : ℕ) : ℝ) ≤ ((10 * (n * n) : ℕ) : ℝ) := by
    exact_mod_cast hdepth
  have hcast : ((10 * (n * n) : ℕ) : ℝ) = 10 * (n : ℝ) ^ 2 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, pow_two]
  rw [hcast] at hreal
  have hnorm1 : ‖((C005.zzTwoQDepth n : ℕ) : ℝ)‖ =
      ((C005.zzTwoQDepth n : ℕ) : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) _)
  have hnorm2 : ‖(n : ℝ) ^ 2‖ = (n : ℝ) ^ 2 :=
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 2)
  rw [hnorm1, hnorm2]
  exact hreal

end Section_C005

section Section_C006

/-!
# c006: IQP feature-map two-qubit circuit depth `D` is `O(n²)`

Source: D'Amore et al., *Assessing projected quantum kernels for the classification of IoT data*,
Array 29 (2026) 100695, Sec. 5.1 (p. 8, left column) and Fig. 6(d) (p. 6).

* Sec. 5.1: `D` is "the circuit depth in terms of two-qubit gates only"; for IQP the authors claim
  `D` is `O(n²)`. This is an asymptotic upper bound, not a tightness (`Θ(n²)`) assertion.
* Fig. 6(d): on three depicted qubits the circuit has two repetitions (`reps = 2`) of
  `U_2(0, π)` (= Hadamard) on every qubit, `U_1(2 φ_j)` on every qubit `j`, and then for each
  all-pairs coupling `(i, j)` in lexicographic order `(0,1), (0,2), (1,2)` a block
  `CNOT(control j, target i)` – `R_Z(2 φ_i φ_j)` on `i` – `CNOT(control j, target i)`.
* Single-qubit gates (`U_2`, `U_1`, `R_Z`) have depth 0 in `D`; parallel depth is the earliest-layer
  wire schedule over the CNOT occurrences in circuit order.
-/

namespace C006

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

noncomputable section

/-- Exact single-qubit `R_Z(θ) = exp(-i θ Z / 2) = diag(e^{-iθ/2}, e^{iθ/2})` in the Boolean basis. -/
def rzMat (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b =>
    if b then Complex.exp ((θ : ℂ) * Complex.I / 2)
    else Complex.exp (-((θ : ℂ) * Complex.I / 2))

variable {n : ℕ}

/-- All unordered qubit pairs `(i, j)` with `i < j` in lexicographic order, matching Fig. 6(d). -/
def iqpPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if i < j then some (i, j) else none

/-- One coupling block of Fig. 6(d): CNOT(control `j`, target `i`), `R_Z(2 φ_i φ_j)` on `i`,
CNOT(control `j`, target `i`). -/
def iqpPairBlock (phi : Fin n → ℝ) (i j : Fin n) : List (ReflectionGate n) :=
  [Sum.inr (j, i), Sum.inl (i, rzMat (2 * phi i * phi j)), Sum.inr (j, i)]

/-- One repetition of the IQP encoding in Fig. 6(d): `U_2(0, π)` layer, `U_1(2 φ_j)` layer,
then all full-entanglement pair blocks. `U_2(0, π)` is `Hadamard`; `U_1(λ)` is `diag(1, e^{iλ})`
which is `Rz λ` in `PureStateMath`. -/
def iqpRepGates (n : ℕ) (phi : Fin n → ℝ) : List (ReflectionGate n) :=
  (List.finRange n).map (fun j => (Sum.inl (j, Hadamard) : ReflectionGate n)) ++
  (List.finRange n).map (fun j => (Sum.inl (j, Rz (2 * phi j)) : ReflectionGate n)) ++
  (iqpPairs n).flatMap (fun p => iqpPairBlock phi p.1 p.2)

/-- The IQP feature map gate list on `n` qubits with the two repetitions drawn in Fig. 6(d)
and stated in `claim.json` (`reps = 2`), in left-to-right execution order for
`reflectionCompile` / `reflectionProgramMatrix`. -/
def iqpGates (n : ℕ) (phi : Fin n → ℝ) : List (ReflectionGate n) :=
  iqpRepGates n phi ++ iqpRepGates n phi

/-- Per-wire earliest-layer schedule for `D`: single-qubit gates leave wire levels unchanged
and add no layers; each CNOT on `(c, t)` is placed at layer `1 + max (a c) (a t)`. -/
def twoQDepthSchedule (gs : List (ReflectionGate n)) (a : Fin n → ℕ) : Fin n → ℕ :=
  match gs with
  | [] => a
  | Sum.inl _ :: rest => twoQDepthSchedule rest a
  | Sum.inr (c, t) :: rest =>
      let l := 1 + max (a c) (a t)
      twoQDepthSchedule rest (fun w => if w = c ∨ w = t then l else a w)

/-- Two-qubit-only parallel circuit depth `D` of a local gate list. -/
def twoQDepth (gs : List (ReflectionGate n)) : ℕ :=
  Finset.univ.sup (twoQDepthSchedule gs (fun _ => 0))

/-- Two-qubit-only depth `D(n)` of the IQP feature map; independent of the data vector since
`twoQDepthSchedule` ignores the matrices of `Sum.inl` gates. -/
def iqpTwoQubitDepth (n : ℕ) : ℕ :=
  twoQDepth (iqpGates n (fun _ => 0))

/-- Paper claim `c006` (Sec. 5.1, p. 8): for the IQP feature map, `D` is `O(n²)`. -/
def Candidate : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (iqpTwoQubitDepth n : ℝ))
    (fun n : ℕ => (n : ℝ) ^ 2)

end

end C006

namespace C006

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-- Number of two-qubit (`Sum.inr`) gates in a local gate list. -/
private def cnotCount {n : ℕ} : List (ReflectionGate n) → ℕ
  | [] => 0
  | Sum.inl _ :: rest => cnotCount rest
  | Sum.inr _ :: rest => 1 + cnotCount rest

/-- Each CNOT raises the current wire level bound by at most one, so every wire's final level
is bounded by the initial bound plus the number of CNOTs. -/
private lemma twoQDepthSchedule_le {n : ℕ} (gs : List (ReflectionGate n)) :
    ∀ (a : Fin n → ℕ) (K : ℕ), (∀ w, a w ≤ K) →
      ∀ w, twoQDepthSchedule gs a w ≤ K + cnotCount gs := by
  induction gs with
  | nil =>
      intro a K ha w
      have hgoal : twoQDepthSchedule ([] : List (ReflectionGate n)) a w = a w := rfl
      have hc : cnotCount ([] : List (ReflectionGate n)) = 0 := rfl
      rw [hgoal, hc, Nat.add_zero]
      exact ha w
  | cons g rest ih =>
      cases g with
      | inl _ =>
          intro a K ha w
          exact ih a K ha w
      | inr p =>
          obtain ⟨c, t⟩ := p
          intro a K ha w
          have hb : ∀ w', (if w' = c ∨ w' = t then 1 + max (a c) (a t) else a w') ≤ K + 1 := by
            intro w'
            by_cases hw : w' = c ∨ w' = t
            · rw [ite_eq_left hw]
              have hc := ha c
              have ht := ha t
              omega
            · rw [ite_eq_right hw]
              have hw' := ha w'
              omega
          have hrest :=
            ih (fun w' => if w' = c ∨ w' = t then 1 + max (a c) (a t) else a w') (K + 1) hb w
          have hgoal : twoQDepthSchedule (Sum.inr (c, t) :: rest) a w =
              twoQDepthSchedule rest
                (fun w' => if w' = c ∨ w' = t then 1 + max (a c) (a t) else a w') w := rfl
          have hc : cnotCount (Sum.inr (c, t) :: rest) = 1 + cnotCount rest := rfl
          rw [hgoal, hc]
          omega

/-- Two-qubit-only depth is bounded by the total number of two-qubit gates. -/
private lemma twoQDepth_le_cnotCount {n : ℕ} (gs : List (ReflectionGate n)) :
    twoQDepth gs ≤ cnotCount gs := by
  have h := twoQDepthSchedule_le gs (fun _ => 0) 0 (fun _ => Nat.le_refl 0)
  unfold twoQDepth
  apply Finset.sup_le
  intro b _
  have hb := h b
  simpa only [Nat.zero_add] using hb

private lemma cnotCount_append {n : ℕ} (l1 l2 : List (ReflectionGate n)) :
    cnotCount (l1 ++ l2) = cnotCount l1 + cnotCount l2 := by
  induction l1 with
  | nil =>
      have h1 : cnotCount (([] : List (ReflectionGate n)) ++ l2) = cnotCount l2 := rfl
      have h2 : cnotCount ([] : List (ReflectionGate n)) = 0 := rfl
      rw [h1, h2, Nat.zero_add]
  | cons g l1 ih =>
      cases g with
      | inl _ =>
          exact ih
      | inr p =>
          obtain ⟨c, t⟩ := p
          have h1 : cnotCount ((Sum.inr (c, t) :: l1) ++ l2) = 1 + cnotCount (l1 ++ l2) := rfl
          have h2 : cnotCount (Sum.inr (c, t) :: l1) = 1 + cnotCount l1 := rfl
          rw [h1, h2]
          omega

private lemma cnotCount_map_left {n : ℕ} {α : Type*} (l : List α) (h : α → Fin n × Matrix Bool Bool ℂ) :
    cnotCount (l.map (fun j => (Sum.inl (h j) : ReflectionGate n))) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have h1 : ((a :: l).map (fun j => (Sum.inl (h j) : ReflectionGate n))) =
          Sum.inl (h a) :: l.map (fun j => (Sum.inl (h j) : ReflectionGate n)) := rfl
      rw [h1]
      have h2 : cnotCount (Sum.inl (h a) :: l.map (fun j => (Sum.inl (h j) : ReflectionGate n))) =
          cnotCount (l.map (fun j => (Sum.inl (h j) : ReflectionGate n))) := rfl
      rw [h2]
      exact ih

private lemma cnotCount_iqpPairBlock {n : ℕ} (phi : Fin n → ℝ) (i j : Fin n) :
    cnotCount (iqpPairBlock phi i j) = 2 := rfl

private lemma cnotCount_flatMap_pairBlock {n : ℕ} (phi : Fin n → ℝ) (l : List (Fin n × Fin n)) :
    cnotCount (l.flatMap (fun p => iqpPairBlock phi p.1 p.2)) = 2 * l.length := by
  induction l with
  | nil => simp [cnotCount]
  | cons p l ih =>
      obtain ⟨i, j⟩ := p
      simp only [List.flatMap_cons, cnotCount_append, ih, cnotCount_iqpPairBlock, List.length_cons]
      omega

private lemma cnotCount_iqpRepGates (n : ℕ) (phi : Fin n → ℝ) :
    cnotCount (iqpRepGates n phi) = 2 * (iqpPairs n).length := by
  have h1 : cnotCount ((List.finRange n).map (fun j => (Sum.inl (j, Hadamard) : ReflectionGate n))) = 0 :=
    cnotCount_map_left (n := n) (List.finRange n) (fun j => (j, Hadamard))
  have h2 : cnotCount ((List.finRange n).map (fun j => (Sum.inl (j, Rz (2 * phi j)) : ReflectionGate n))) = 0 :=
    cnotCount_map_left (n := n) (List.finRange n) (fun j => (j, Rz (2 * phi j)))
  unfold iqpRepGates
  simp only [cnotCount_append, h1, h2, cnotCount_flatMap_pairBlock]
  omega

private lemma flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have h1 : (f a).length ≤ B := h a (by simp)
      have h2 : (l.flatMap f).length ≤ l.length * B := ih (fun b hb => h b (by simp [hb]))
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hmul : (l.length + 1) * B = l.length * B + B := by ring
      rw [hmul]
      omega

private lemma iqpPairs_length_le (n : ℕ) : (iqpPairs n).length ≤ n * n := by
  have h := flatMap_length_le (List.finRange n)
    (fun i => (List.finRange n).filterMap fun j => if i < j then some (i, j) else none) n
    (fun i _ => by
      have h1 := List.length_filterMap_le (fun j => if i < j then some (i, j) else none) (List.finRange n)
      rw [List.length_finRange] at h1
      exact h1)
  rw [List.length_finRange] at h
  exact h

private lemma iqpTwoQubitDepth_le (n : ℕ) : iqpTwoQubitDepth n ≤ 4 * (n * n) := by
  have hdepth : iqpTwoQubitDepth n ≤ cnotCount (iqpGates n (fun _ => 0)) :=
    twoQDepth_le_cnotCount (iqpGates n (fun _ => 0))
  have hL := iqpPairs_length_le n
  have hcnt : cnotCount (iqpGates n (fun _ => 0)) = 4 * (iqpPairs n).length := by
    unfold iqpGates
    simp only [cnotCount_append, cnotCount_iqpRepGates]
    omega
  omega

end C006

/-- §5.1, p. 8 (`c006`): the IQP feature map (Fig. 6(d)) has O(n²) two-qubit gate depth. -/
theorem iqp_two_qubit_depth_quadratic : C006.Candidate := by
  apply Asymptotics.IsBigO.of_bound 4
  apply Filter.Eventually.of_forall
  intro n
  have hnat := C006.iqpTwoQubitDepth_le n
  have hcast : (C006.iqpTwoQubitDepth n : ℝ) ≤ ((4 * (n * n) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  have h4 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  simp only [Nat.cast_mul, h4] at hcast
  rw [Real.norm_of_nonneg
      (Nat.cast_nonneg (C006.iqpTwoQubitDepth n) :
        (0 : ℝ) ≤ (C006.iqpTwoQubitDepth n : ℝ)),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)) 2), pow_two]
  exact hcast

end Section_C006

section Section_E001

/-!
# Erratum `e001`: the printed Eq. (13) of `SourceD01N86` omits the imaginary unit

F. D'Amore, L. Mariani, C. Mastroianni, F. Plastina, L. Salatino, J. Settino, A. Vinci,
*Assessing projected quantum kernels for the classification of IoT data*,
Array 29 (2026) 100695 (`arXiv:2505.14593v2`).

Eq. (13) on p.5 prints the Trotterized encoding as

`|x_i⟩ = (∏_{j=1}^{n} exp(-(t/T) x_{ij} (X_j X_{j+1} + Y_j Y_{j+1} + Z_j Z_{j+1})))^T
⊗_{j=1}^{n+1} |ψ_j⟩`,

with `T = 20` Trotter steps and evolution time `t = n/3`, and with **no** imaginary unit in the
exponent. Eq. (8) on p.3 instead defines the feature map through the unitary `U(x)` of a quantum
circuit, Eq. (12) on p.4 carries `-i`, and the circuit drawn in Fig. 6(e) on p.6 realises
`exp(-i φ_j (XX + YY + ZZ))` by `CNOT–R_Z(2 φ_j)–CNOT` blocks with `X`/`Y` basis changes.

This module states, at the minimal instance of the printed formula, that the literal exponential
factor is not a unitary matrix.
-/



open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)

namespace E001

noncomputable section

/-- Trotter steps `T = 20` of Eq. (13). -/
def trotterSteps : ℕ := 20

/-- Evolution time `t = n/3` of Eq. (13) at the minimal instance `n = 1`, i.e. one bond
`(X_1 X_2, Y_1 Y_2, Z_1 Z_2)` acting on the `n + 1 = 2` qubits of the printed tensor product. -/
def evolutionTime : ℝ := 1 / 3

/-- The single data entry `x_{11} = 1` of the minimal instance. -/
def dataEntry : ℝ := 1

/-- The coefficient `θ = (t/T) x_{11}` multiplying the bond operator in the printed exponent of
Eq. (13); at the minimal instance `θ = (1/3)/20 = 1/60`. -/
def trotterAngle : ℝ := evolutionTime / (trotterSteps : ℝ) * dataEntry

/-- The bond operator `H = X_1 X_2 + Y_1 Y_2 + Z_1 Z_2` of Eq. (13) at `n = 1`, built from the
tensor-product Pauli words of Qatlib, whose labels `1, 2, 3` are `X, Y, Z` on each register site. -/
def bondHamiltonian : Matrix (Reg 2) (Reg 2) ℂ :=
  pauliWord (fun _ => 1) + pauliWord (fun _ => 2) + pauliWord (fun _ => 3)

/-- The exponential factor of Eq. (13) exactly as printed, with the real coefficient `-θ` and no
imaginary unit: `exp(-(t/T) x_{11} (X_1 X_2 + Y_1 Y_2 + Z_1 Z_2))`. -/
def eq13Factor : Matrix (Reg 2) (Reg 2) ℂ :=
  NormedSpace.exp ((-(trotterAngle : ℂ)) • bondHamiltonian)

/-- Erratum obligation `e001`: the printed exponential factor of Eq. (13) is not a unitary
operator at the paper's own parameters for the minimal instance `n = 1`, `T = 20`, `t = n/3`,
`x_{11} = 1`. -/
def Candidate : Prop := eq13Factor ∉ Matrix.unitaryGroup (Reg 2) ℂ

end

end E001

open Qatlib.Foundations.PureStateMath (Reg ZeroStr)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Matrix
open scoped Matrix.Norms.L2Operator


namespace E001

noncomputable section

private theorem exp_mulVec_of_eigen {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (u : I → ℂ) (z : ℂ) (hu : A *ᵥ u = z • u) :
    NormedSpace.exp A *ᵥ u = Complex.exp z • u := by
  let L : Matrix I I ℂ →L[ℂ] I → ℂ :=
    ((Matrix.mulVecBilin ℂ ℂ).flip u).toContinuousLinearMap
  have hp (n : ℕ) : A ^ n *ᵥ u = z ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hu, smul_smul]
      rw [pow_succ, mul_comm]
  have hm := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL L
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const u
  have he : (fun n => L ((n.factorial : ℂ)⁻¹ • A ^ n)) =
      (fun n => (((n.factorial : ℂ)⁻¹ • z ^ n) • u)) := by
    funext n
    change ((n.factorial : ℂ)⁻¹ • A ^ n) *ᵥ u = _
    rw [Matrix.smul_mulVec, hp, smul_smul]
    rfl
  rw [he] at hm
  rw [← Complex.exp_eq_exp_ℂ] at hs
  exact hm.unique hs

private theorem zero_eigen : bondHamiltonian *ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2) =
    (1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, bondHamiltonian, Matrix.add_apply, pauliWord,
    Pi.smul_apply, smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket]
  rw [Fintype.sum_eq_single (ZeroStr 2)]
  · simp
    simp only [funext_iff]
    generalize hx0 : x 0 = b0
    generalize hx1 : x 1 = b1
    cases b0 <;> cases b1 <;>
      simp [pauliBool, Qatlib.Foundations.PureStateMath.PauliX, pauliYBool,
        Qatlib.Foundations.PureStateMath.PauliZ, Qatlib.Foundations.PureStateMath.permMatrix,
        ZeroStr, Matrix.of_apply, hx0, hx1]
  · intro y hne
    simp [hne]

/-- Confirmed erratum `e001` (p. 5, Eq. (13)): omitting the imaginary unit `i` makes the printed Trotter exponential factor non-unitary at `n = 1, T = 20, t = 1/3, x_{11} = 1`. -/
theorem eq13_printed_factor_not_unitary :
    E001.Candidate := by
  intro hU
  have hcol := exp_mulVec_of_eigen ((-(trotterAngle : ℂ)) • bondHamiltonian)
    (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2)) (-(trotterAngle : ℂ)) (by
      rw [Matrix.smul_mulVec, zero_eigen, smul_smul, mul_one])
  change Qatlib.Foundations.PureStateMath.ApplyGate eq13Factor
      (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2)) =
      Complex.exp (-(trotterAngle : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2) at hcol
  have hcol00 : eq13Factor (ZeroStr 2) (ZeroStr 2) =
      Complex.exp (-(trotterAngle : ℂ)) := by
    have h := congrFun hcol (ZeroStr 2)
    rw [Qatlib.Foundations.PureStateMath.applyGate_eq_mulVec_ket] at h
    simpa only [Qatlib.Foundations.PureStateMath.Ket, Pi.smul_apply, smul_eq_mul,
      ite_true, mul_one] using h
  have hcoloff : ∀ x : Reg 2, x ≠ ZeroStr 2 → eq13Factor x (ZeroStr 2) = 0 := by
    intro x hx
    have h := congrFun hcol x
    rw [Qatlib.Foundations.PureStateMath.applyGate_eq_mulVec_ket] at h
    simpa only [Qatlib.Foundations.PureStateMath.Ket, Pi.smul_apply, smul_eq_mul,
      hx, ite_false, mul_zero] using h
  have hstar := (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hdiag : ∑ x : Reg 2, star (eq13Factor x (ZeroStr 2)) *
      eq13Factor x (ZeroStr 2) = 1 := by
    have h := congrFun (congrFun hstar (ZeroStr 2)) (ZeroStr 2)
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, ite_true] using h
  rw [Finset.sum_eq_single (ZeroStr 2) (fun x _ hx => by rw [hcoloff x hx]; simp) (by simp)] at hdiag
  rw [hcol00, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self] at hdiag
  rw [Complex.normSq_eq_norm_sq] at hdiag
  have hnormval : ‖Complex.exp (-(trotterAngle : ℂ))‖ = Real.exp (-trotterAngle) := by
    rw [Complex.norm_exp]
    simp
  rw [hnormval] at hdiag
  have hnonneg : 0 ≤ Real.exp (-trotterAngle) := Real.exp_nonneg _
  have hreal : Real.exp (-trotterAngle) ^ 2 = 1 := by exact_mod_cast hdiag
  have heq := (pow_eq_one_iff_of_nonneg hnonneg two_ne_zero).mp hreal
  have hθ : 0 < trotterAngle := by
    norm_num [trotterAngle, evolutionTime, trotterSteps, dataEntry]
  have hlt : Real.exp (-trotterAngle) < Real.exp 0 :=
    Real.exp_strictMono (neg_lt_zero.mpr hθ)
  simp only [Real.exp_zero] at hlt
  linarith

end

end E001

end Section_E001

end QatlibQuantumMachineLearning.Papers.ProjQKIoT25
