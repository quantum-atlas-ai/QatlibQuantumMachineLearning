module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabularyDefs
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.SubsystemPauli
public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.TraceForm

@[expose] public section

/-
Projected quantum kernel Pauli observable counts (18 / 18 / 36, §4 pp. 6–7) and commuting measurement
group counts J = 1 (QK) vs J = 3 (PQK) (§5.1 p. 8) for D'Amore et al. (arXiv:2505.14593v2).
-/

namespace QatlibQuantumMachineLearning.Papers.ProjQKIoT25

section Section_C007

namespace C007

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
  (traceFeature pauliObs subsystemReducedState subsystemWordExtension)

noncomputable section

/-- The admissible qubit subsets `S(6)_1` for `m = 1`: six singleton subsets of the
six-qubit register. Lean site indices `0, ..., 5` correspond to the paper's labels
`1, ..., 6` (and circuit wires `q0, ..., q5`). -/
def singleQubitSubsets : Finset (Finset (Fin 6)) :=
  ({ {0}, {1}, {2}, {3}, {4}, {5} } : Finset (Finset (Fin 6)))

/-- The observable labels `{X, Y, Z}` in the library convention where Pauli labels
`0, 1, 2, 3` denote identity, `X`, `Y`, `Z`, respectively. -/
def pauliXYZLabels : Finset (Fin 4) := {1, 2, 3}

/-- A one-qubit subset from `S(6)_1`. -/
abbrev SubsetIndex := ↥singleQubitSubsets

/-- One of the three Pauli observables in `P`. -/
abbrev ObservableIndex := ↥pauliXYZLabels

/-- A classical feature coordinate is a pair `(M, O)` of an admissible subset and an
observable in `P`. -/
abbrev FeatureIndex := SubsetIndex × ObservableIndex

/-- The coordinate of the projected classical feature associated with measuring `O`
on subsystem `M`, written using the global Pauli word that extends `O` by identity on
all discarded qubits. -/
noncomputable def projectedFeature (ρ : MState (Reg 6)) (p : FeatureIndex) : ℝ :=
  traceFeature
    (pauliObs (subsystemWordExtension p.1.val (fun _ : Fin p.1.val.card => p.2.val)))
    ρ.M

/-- Claim c007 (Sec. 4, p. 6, first bullet and preceding explanation): for `n = 6`,
`m = 1`, `S(6)_1` consists exactly of the six singleton qubit subsets, `P` is `{X, Y, Z}`,
the projected classical feature vector has 18 components (six subsets times three
observables), and every component equals the Pauli expectation `Tr(O ρ(x)_M)` on the
reduced density matrix of subsystem `M`. -/
def Candidate : Prop :=
  (∀ s : Finset (Fin 6), s ∈ singleQubitSubsets ↔ s.card = 1) ∧
    singleQubitSubsets.card = 6 ∧
    (∀ O : Fin 4, O ∈ pauliXYZLabels ↔ O ≠ 0) ∧
    pauliXYZLabels.card = 3 ∧
    Fintype.card FeatureIndex = 18 ∧
    ∀ (ρ : MState (Reg 6)) (p : FeatureIndex),
      projectedFeature ρ p =
        traceFeature (pauliObs (fun _ : Fin p.1.val.card => p.2.val))
          (subsystemReducedState p.1.val ρ).M

end

end C007

open QatlibQuantumMachineLearning.Papers.TraceQKernel23
  (traceFeature pauliObs subsystemReducedState subsystemWordExtension)

/-- §4, p. 6 (`c007`): for n = 6, m = 1, measuring {X, Y, Z} on each qubit produces 18 single-qubit RDM expectation features. -/
theorem pqk_m1_single_qubit_18_observables : C007.Candidate := by
  have h6 : C007.singleQubitSubsets.card = 6 := by decide
  have h3 : C007.pauliXYZLabels.card = 3 := by decide
  refine ⟨?_, h6, ?_, h3, ?_, ?_⟩
  · intro s
    constructor
    · intro hs
      simp only [C007.singleQubitSubsets, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro hs
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
      fin_cases a <;> simp [C007.singleQubitSubsets]
  · intro O
    fin_cases O <;> simp [C007.pauliXYZLabels]
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, h6, h3]
  · intro ρ p
    rw [C007.projectedFeature]
    exact (QatlibQuantumMachineLearning.Papers.TraceQKernel23.subsystemTraceFeature_eq_global
      p.1.val ρ (fun _ : Fin p.1.val.card => p.2.val)).symm

end Section_C007

section Section_C008

namespace C008

open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
  (traceFeature pauliObs subsystemReducedState)

noncomputable section

/-- The six cyclic adjacent unordered pairs on six qubits in zero-based `Fin 6`
coordinates, corresponding to paper labels `{{1,2},{2,3},{3,4},{4,5},{5,6},{6,1}}`. -/
def pairSubsets : Finset (Finset (Fin 6)) :=
  { {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0} }

/-- The Pauli labels for `P = {X, Y, Z}` in `pauliBool` encoding (`1 = X`, `2 = Y`, `3 = Z`). -/
def pairPauliLabels : Finset (Fin 4) := {1, 2, 3}

/-- The `i`-th adjacent pair in the six-cycle (zero-based). -/
def pairAt (i : Fin 6) : Finset (Fin 6) :=
  if i.val = 0 then {0, 1}
  else if i.val = 1 then {1, 2}
  else if i.val = 2 then {2, 3}
  else if i.val = 3 then {3, 4}
  else if i.val = 4 then {4, 5}
  else {5, 0}

/-- The Pauli label in `{1, 2, 3}` selected by `j : Fin 3` (`X`, `Y`, `Z` order). -/
def obsLabel (j : Fin 3) : Fin 4 :=
  ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- The subsystem Pauli expectation `Tr(O ρ(x)_M)` on the reduced density matrix of
`M = s`, where `O` puts Pauli `p` on every qubit of `s`. For `s.card = 2` and
`p ∈ {1,2,3}` this is `O ∈ {X⊗X, Y⊗Y, Z⊗Z}` measured on the two-qubit RDM. -/
def pairRdmExpectation (s : Finset (Fin 6)) (p : Fin 4) (ρ : MState (Reg 6)) : ℝ :=
  traceFeature (pauliObs (fun _ : Fin s.card => p)) (subsystemReducedState s ρ).M

/-- The 18-component classical feature vector for the `m = 2` projection strategy. -/
def pqkPairFeature (ρ : MState (Reg 6)) (k : Fin 18) : ℝ :=
  let idx := (finProdFinEquiv (m := 6) (n := 3)).symm k
  pairRdmExpectation (pairAt idx.1) (obsLabel idx.2) ρ

/-- SourceD01N86 c008: for `m = 2` on `n = 6` qubits, `S(6)_2` consists of the six cyclic
adjacent qubit pairs (including `{6,1}`), `P = {X⊗X, Y⊗Y, Z⊗Z}` has three Pauli product
observables, and each data point is mapped to an 18-component real vector whose
components are the expectations `Tr(O ρ(x)_M)` on the subsystem reduced density matrices. -/
def Candidate : Prop :=
  (pairSubsets.image fun s => s.image fun i : Fin 6 => i.val + 1) =
      ({ {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 6}, {6, 1} } : Finset (Finset ℕ)) ∧
    pairSubsets.card = 6 ∧
    (∀ s ∈ pairSubsets, s.card = 2) ∧
    pairPauliLabels = ({1, 2, 3} : Finset (Fin 4)) ∧
    pairPauliLabels.card = 3 ∧
    pauliBool 1 = PauliX ∧ pauliBool 2 = pauliYBool ∧ pauliBool 3 = PauliZ ∧
    obsLabel 0 = 1 ∧ obsLabel 1 = 2 ∧ obsLabel 2 = 3 ∧
    (∃ e : Fin 18 ≃ { s // s ∈ pairSubsets } × { p // p ∈ pairPauliLabels },
      ∀ (ρ : MState (Reg 6)) (k : Fin 18),
        pqkPairFeature ρ k = pairRdmExpectation (e k).1.1 (e k).2.1 ρ)

end
end C008

namespace C008Proof

open C008

noncomputable section

private theorem pairAt_mem (i : Fin 6) : pairAt i ∈ pairSubsets := by
  fin_cases i <;> decide

private theorem obsLabel_mem (j : Fin 3) : obsLabel j ∈ pairPauliLabels := by
  fin_cases j <;> decide

/-- Equivalence between `Fin 6` indices and the six cyclic adjacent pairs. -/
private def ePair : Fin 6 ≃ { s // s ∈ pairSubsets } where
  toFun i := ⟨pairAt i, pairAt_mem i⟩
  invFun s :=
    if s.1 = {0, 1} then (0 : Fin 6)
    else if s.1 = {1, 2} then (1 : Fin 6)
    else if s.1 = {2, 3} then (2 : Fin 6)
    else if s.1 = {3, 4} then (3 : Fin 6)
    else if s.1 = {4, 5} then (4 : Fin 6)
    else (5 : Fin 6)
  left_inv := by
    intro i
    fin_cases i <;> decide
  right_inv := by
    intro s
    obtain ⟨t, ht⟩ := s
    simp only [pairSubsets, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Equivalence between `Fin 3` indices and the Pauli labels `1, 2, 3`. -/
private def ePauli : Fin 3 ≃ { p // p ∈ pairPauliLabels } where
  toFun j := ⟨obsLabel j, obsLabel_mem j⟩
  invFun p :=
    if p.1.val = 1 then (0 : Fin 3)
    else if p.1.val = 2 then (1 : Fin 3)
    else (2 : Fin 3)
  left_inv := by
    intro j
    fin_cases j <;> decide
  right_inv := by
    intro p
    obtain ⟨q, hq⟩ := p
    simp only [pairPauliLabels, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> rfl

/-- Equivalence from `Fin 18` coordinates to pair and Pauli label pairs, matching
`pqkPairFeature` componentwise. -/
private def pairFeatureEquiv :
    Fin 18 ≃ { s // s ∈ pairSubsets } × { p // p ∈ pairPauliLabels } :=
  (finProdFinEquiv (m := 6) (n := 3)).symm.trans
    { toFun := fun ij => (ePair ij.1, ePauli ij.2)
      invFun := fun sp => (ePair.symm sp.1, ePauli.symm sp.2)
      left_inv := fun ij =>
        Prod.ext (ePair.symm_apply_apply ij.1) (ePauli.symm_apply_apply ij.2)
      right_inv := fun sp =>
        Prod.ext (ePair.apply_symm_apply sp.1) (ePauli.apply_symm_apply sp.2) }

end

end C008Proof

/-- §4, pp. 6–7 (`c008`): for n = 6, m = 2, measuring {XX, YY, ZZ} on 6 adjacent qubit pairs produces 18 two-qubit RDM expectation features. -/
theorem pqk_m2_adjacent_pair_18_observables : C008.Candidate := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rfl
  · decide
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · exact ⟨C008Proof.pairFeatureEquiv, fun _ _ => rfl⟩

end Section_C008

section Section_C009

namespace C009

open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
  (traceFeature pauliObs subsystemReducedState subsystemWordExtension)

noncomputable section

/-- The admissible `m = 1` qubit subsets `S(6)_1 = {{1},{2},...,{6}}` in zero-based
`Fin 6` coordinates (wire `i` corresponds to paper label `i + 1`). -/
def singleQubitSubsets : Finset (Finset (Fin 6)) :=
  ({ {0}, {1}, {2}, {3}, {4}, {5} } : Finset (Finset (Fin 6)))

/-- The admissible `m = 2` cyclic adjacent pairs `S(6)_2 = {{1,2},{2,3},...,{6,1}}`
in zero-based `Fin 6` coordinates. -/
def pairSubsets : Finset (Finset (Fin 6)) :=
  { {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0} }

/-- Labels of the six local observables listed in Table 1 `P = {X,Y,Z,XX,YY,ZZ}`:
`Sum.inl j` is the single-qubit Pauli on axis `j` (`X, Y, Z` for `j = 0, 1, 2`) and
`Sum.inr j` is the two-qubit Pauli product on axis `j` (`XX, YY, ZZ`). The tags keep
single-qubit and two-qubit operators distinct even though both use axes X, Y, Z. -/
abbrev CombinedPauliLabel := Fin 3 ⊕ Fin 3

/-- Pauli label in `{1, 2, 3}` (`X`, `Y`, `Z`) for axis index `j : Fin 3`. -/
def pauliAxisLabel (j : Fin 3) : Fin 4 :=
  ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- The preceding `m = 1` observable set `P = {X, Y, Z}`. -/
def singleObservableLabels : Finset CombinedPauliLabel :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2}

/-- The preceding `m = 2` observable set `P = {X⊗X, Y⊗Y, Z⊗Z}`. -/
def pairObservableLabels : Finset CombinedPauliLabel :=
  {Sum.inr 0, Sum.inr 1, Sum.inr 2}

/-- The label set `P = {X,Y,Z,XX,YY,ZZ}` printed in Table 1. -/
def combinedObservableLabels : Finset CombinedPauliLabel :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2}

/-- Local Pauli labels on the `M.card` sites of `M`. For a singleton `M` (`m = 1`)
this puts the selected Pauli on the single qubit; for a pair `M` (`m = 2`, card 2)
it puts the same Pauli `P` on both qubits, i.e. `P ⊗ P ∈ {XX, YY, ZZ}`. -/
def localPauliAssignment (M : Finset (Fin 6)) (ℓ : CombinedPauliLabel) : Fin M.card → Fin 4 :=
  fun _ => pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) ℓ)

/-- Measurement terms `(M, O)` of the first strategy (`m = 1`):
`S(6)_1 × {X, Y, Z}` (18 terms). -/
def singleTerms : Finset (Finset (Fin 6) × CombinedPauliLabel) :=
  Finset.product singleQubitSubsets singleObservableLabels

/-- Measurement terms `(M, O)` of the second strategy (`m = 2`):
`S(6)_2 × {XX, YY, ZZ}` (18 terms). -/
def pairTerms : Finset (Finset (Fin 6) × CombinedPauliLabel) :=
  Finset.product pairSubsets pairObservableLabels

/-- Measurement terms of the third scenario: union of the two preceding term sets,
using `m = 1` and `m = 2` together (`m = {1,2}`). -/
def combinedTerms : Finset (Finset (Fin 6) × CombinedPauliLabel) :=
  singleTerms ∪ pairTerms

/-- Subtype of admissible `(M, O)` measurement terms in the combined scenario. -/
abbrev CombinedIndex := ↥combinedTerms

/-- Expectation `Tr(O ρ(x)_M)` on the reduced density matrix `ρ(x)_M` of subsystem `M`. -/
def combinedTermRdmExpectation (ρ : MState (Reg 6)) (M : Finset (Fin 6))
    (ℓ : CombinedPauliLabel) : ℝ :=
  traceFeature (pauliObs (localPauliAssignment M ℓ)) (subsystemReducedState M ρ).M

/-- Expectation on the full state `ρ(x)` of the global Pauli observable obtained by
tensoring the local observable with identity on every qubit outside `M`. -/
def combinedTermGlobalExpectation (ρ : MState (Reg 6)) (M : Finset (Fin 6))
    (ℓ : CombinedPauliLabel) : ℝ :=
  traceFeature (pauliObs (subsystemWordExtension M (localPauliAssignment M ℓ))) ρ.M

/-- Classical projected feature vector of `ρ` under the third scenario, indexed by
the combined measurement terms. -/
def combinedFeature (ρ : MState (Reg 6)) (t : CombinedIndex) : ℝ :=
  combinedTermGlobalExpectation ρ t.val.1 t.val.2

/-- Global six-qubit Pauli word (labels `0=I, 1=X, 2=Y, 3=Z`) representing a combined
measurement term `(M, O)` with identity on the unmeasured qubits. -/
def combinedGlobalWord (t : Finset (Fin 6) × CombinedPauliLabel) : Fin 6 → Fin 4 :=
  subsystemWordExtension t.1 (localPauliAssignment t.1 t.2)

/-- Claim c009 (Sec. 4: `p6-5` and bullets through `p7-2`, Table 1 `p7-13`): the third
projection scenario uses `m = 1` and `m = 2` together and takes the union of the
measurement observables of the preceding two strategies. Its Table 1 label set is
`P = {X,Y,Z,XX,YY,ZZ}` (six local labels: three single-qubit Paulis and three
two-qubit products `XX, YY, ZZ`), and each data point yields `18 + 18 = 36` measured
components (`36 obs`), with 18 terms on singleton subsets and 18 on cyclic adjacent
pairs. The two term families are disjoint and give 36 distinct six-qubit Pauli
observables; every feature coordinate equals `Tr(O ρ(x)_M)` on the RDM `ρ(x)_M`. -/
def Candidate : Prop :=
  (singleQubitSubsets.image (fun s => s.image fun i : Fin 6 => i.val + 1) =
      ({ {1}, {2}, {3}, {4}, {5}, {6} } : Finset (Finset ℕ))) ∧
    (pairSubsets.image (fun s => s.image fun i : Fin 6 => i.val + 1) =
      ({ {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 6}, {6, 1} } : Finset (Finset ℕ))) ∧
    pauliBool (pauliAxisLabel 0) = PauliX ∧
    pauliBool (pauliAxisLabel 1) = pauliYBool ∧
    pauliBool (pauliAxisLabel 2) = PauliZ ∧
    combinedObservableLabels = singleObservableLabels ∪ pairObservableLabels ∧
    combinedObservableLabels.card = 6 ∧
    (∀ t ∈ combinedTerms, t.1.card = 1 ∨ t.1.card = 2) ∧
    singleTerms.card = 18 ∧
    pairTerms.card = 18 ∧
    Disjoint singleTerms pairTerms ∧
    combinedTerms.card = 36 ∧
    Fintype.card CombinedIndex = 36 ∧
    (combinedTerms.image combinedGlobalWord).card = 36 ∧
    ∀ (ρ : MState (Reg 6)) (t : CombinedIndex),
      combinedFeature ρ t =
        combinedTermRdmExpectation ρ t.val.1 t.val.2

end

end C009

open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23
  (traceFeature pauliObs subsystemReducedState subsystemWordExtension
   subsystemTraceFeature_eq_global)
open C009

noncomputable section

/-- §4, p. 7 & Table 1 (`c009`): for n = 6, m = {1, 2}, the union of single-qubit and adjacent-pair Pauli observables produces 36 features. -/
theorem pqk_m12_union_36_observables : C009.Candidate := by
  have h1 : ∀ M ∈ singleQubitSubsets, M.card = 1 := by decide
  have h2 : ∀ M ∈ pairSubsets, M.card = 2 := by decide
  have hne1 : ∀ M ∈ singleQubitSubsets, M.Nonempty := by decide
  have hne2 : ∀ M ∈ pairSubsets, M.Nonempty := by decide
  have haxis1 : ∀ a ∈ singleObservableLabels, ∀ b ∈ singleObservableLabels,
      pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) a) =
        pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) b) → a = b := by decide
  have haxis2 : ∀ a ∈ pairObservableLabels, ∀ b ∈ pairObservableLabels,
      pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) a) =
        pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) b) → a = b := by decide
  have hne0 : ∀ j : Fin 3, pauliAxisLabel j ≠ 0 := by decide
  have h_at : ∀ (t : Finset (Fin 6) × CombinedPauliLabel) (i : Fin 6), i ∈ t.1 →
      combinedGlobalWord t i =
        pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) t.2) := by
    intro t i hi
    simp only [combinedGlobalWord, subsystemWordExtension, localPauliAssignment, dite_eq_left hi]
  have h_at0 : ∀ (t : Finset (Fin 6) × CombinedPauliLabel) (i : Fin 6), i ∉ t.1 →
      combinedGlobalWord t i = 0 := by
    intro t i hi
    simp only [combinedGlobalWord, subsystemWordExtension, dite_eq_right hi]
  have h_val_ne0 : ∀ (t : Finset (Fin 6) × CombinedPauliLabel) (i : Fin 6),
      combinedGlobalWord t i ≠ 0 ↔ i ∈ t.1 := by
    intro t i
    constructor
    · intro h
      by_contra hni
      exact h (h_at0 t i hni)
    · intro hi
      rw [h_at t i hi]
      exact hne0 _
  have h9 : singleTerms.card = 18 := by
    rw [singleTerms, Finset.product_eq_sprod, Finset.card_product]; decide
  have h10 : pairTerms.card = 18 := by
    rw [pairTerms, Finset.product_eq_sprod, Finset.card_product]; decide
  have hdisj : Disjoint singleTerms pairTerms := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [singleTerms, Finset.product_eq_sprod, Finset.mem_product] at ht1
    rw [pairTerms, Finset.product_eq_sprod, Finset.mem_product] at ht2
    have c1 := h1 t.1 ht1.1
    have c2 := h2 t.1 ht2.1
    rw [c1] at c2
    exact (by decide : (1 : ℕ) ≠ 2) c2
  have h12 : combinedTerms.card = 36 := by
    rw [combinedTerms, Finset.card_union_of_disjoint hdisj, h9, h10]
  have hinj : Set.InjOn combinedGlobalWord
      (↑combinedTerms : Set (Finset (Fin 6) × CombinedPauliLabel)) := by
    intro t ht u hu hword
    simp only [Finset.mem_coe] at ht hu
    rw [combinedTerms, Finset.mem_union] at ht
    have hu_union : u ∈ singleTerms ∪ pairTerms := by
      rw [← combinedTerms]
      exact hu
    rw [Finset.mem_union] at hu_union
    have hM : t.1 = u.1 := Finset.ext fun i => by
      rw [← h_val_ne0 t i, ← h_val_ne0 u i, congrFun hword i]
    have hℓ : t.2 = u.2 := by
      rcases ht with hs | hp
      · rw [singleTerms, Finset.product_eq_sprod, Finset.mem_product] at hs
        obtain ⟨i, hi⟩ := hne1 t.1 hs.1
        have hiu : i ∈ u.1 := by rw [← hM]; exact hi
        have hval : pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) t.2) =
            pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) u.2) := by
          rw [← h_at t i hi, hword, h_at u i hiu]
        rcases hu_union with hus | hup
        · rw [singleTerms, Finset.product_eq_sprod, Finset.mem_product] at hus
          exact haxis1 t.2 hs.2 u.2 hus.2 hval
        · rw [pairTerms, Finset.product_eq_sprod, Finset.mem_product] at hup
          have e1 := h1 t.1 hs.1
          have e2 := h2 u.1 hup.1
          rw [← hM] at e2
          rw [e1] at e2
          exact ((by decide : (1 : ℕ) ≠ 2) e2).elim
      · rw [pairTerms, Finset.product_eq_sprod, Finset.mem_product] at hp
        obtain ⟨i, hi⟩ := hne2 t.1 hp.1
        have hiu : i ∈ u.1 := by rw [← hM]; exact hi
        have hval : pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) t.2) =
            pauliAxisLabel (Sum.elim (fun j : Fin 3 => j) (fun j : Fin 3 => j) u.2) := by
          rw [← h_at t i hi, hword, h_at u i hiu]
        rcases hu_union with hus | hup
        · rw [singleTerms, Finset.product_eq_sprod, Finset.mem_product] at hus
          have e1 := h2 t.1 hp.1
          have e2 := h1 u.1 hus.1
          rw [← hM] at e2
          rw [e1] at e2
          exact ((by decide : (1 : ℕ) ≠ 2) e2.symm).elim
        · rw [pairTerms, Finset.product_eq_sprod, Finset.mem_product] at hup
          exact haxis2 t.2 hp.2 u.2 hup.2 hval
    exact Prod.ext hM hℓ
  refine ⟨by decide, by decide, rfl, rfl, rfl, by decide, by decide, ?_, h9, h10, hdisj, h12,
    (Fintype.card_coe combinedTerms).trans h12, ?_, ?_⟩
  · intro t ht
    rw [combinedTerms, Finset.mem_union] at ht
    rcases ht with hs | hp
    · rw [singleTerms, Finset.product_eq_sprod, Finset.mem_product] at hs
      exact Or.inl (h1 t.1 hs.1)
    · rw [pairTerms, Finset.product_eq_sprod, Finset.mem_product] at hp
      exact Or.inr (h2 t.1 hp.1)
  · rw [Finset.card_image_of_injOn hinj, h12]
  · intro ρ t
    exact (subsystemTraceFeature_eq_global t.val.1 ρ
      (localPauliAssignment t.val.1 t.val.2)).symm

end

end Section_C009

section Section_C011

/-!
# Measurement-group counts `J = 1` (QK) and `J = 3` (PQK)

Formalization target for claim `c011` in Sec. 5.1 (physical page 8, left column, second paragraph,
anchor `p8-6`) of *Assessing projected quantum kernels for the classification of IoT data*
(arXiv:2505.14593v2).

The authors define `J` as "the number of commuting-observable measurement groups" in the feature-map
cost factor `C_{Fmap} ≈ O(D · J · S)`. They state that QK measures qubits only in the computational
basis `Z` and therefore `J = 1`, whereas their PQK implementation measures observables on all three
axes `X`, `Y`, and `Z` and therefore `J = 3`, so that `J` can be treated as a constant and neglected
in an asymptotic analysis. The three PQK observable sets are those of Sec. 4 (claims `c007`–`c009`):
`P = {X, Y, Z}` on `S(6)_1`, `P = {XX, YY, ZZ}` on `S(6)_2`, and their union for `m = {1, 2}`.
-/


namespace C011

open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open QatlibQuantumMachineLearning.Papers.TraceQKernel23 (subsystemWordExtension)

noncomputable section

/-- A PQK measurement term `(M, a)` given by a qubit subset `M` of the six-qubit register and a
Pauli axis index `a : Fin 3` (`0` = `X`, `1` = `Y`, `2` = `Z`). -/
abbrev Term : Type := Finset (Fin 6) × Fin 3

/-- Pauli label in `Fin 4` for axis index `a : Fin 3`: `0 ↦ 1` (`X`), `1 ↦ 2` (`Y`), `2 ↦ 3` (`Z`),
using the library convention `0 = I, 1 = X, 2 = Y, 3 = Z` of `pauliBool`. -/
def axisPauliLabel (a : Fin 3) : Fin 4 :=
  ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩

/-- The admissible `m = 1` qubit subsets `S(6)_1` in zero-based `Fin 6` coordinates. -/
def singleQubitSubsets : Finset (Finset (Fin 6)) :=
  ({ {0}, {1}, {2}, {3}, {4}, {5} } : Finset (Finset (Fin 6)))

/-- The admissible `m = 2` cyclic adjacent pairs `S(6)_2` in zero-based `Fin 6` coordinates. -/
def pairSubsets : Finset (Finset (Fin 6)) :=
  { {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0} }

/-- Measurement terms of the first PQK strategy (`c007`): `S(6)_1` with `P = {X, Y, Z}`. -/
def m1Terms : Finset Term :=
  Finset.product singleQubitSubsets Finset.univ

/-- Measurement terms of the second PQK strategy (`c008`): `S(6)_2` with `P = {XX, YY, ZZ}`.
On a pair `M` of cardinality 2 the constant local assignment `fun _ => axisPauliLabel a` puts
Pauli `P_a` on both qubits of `M`. -/
def m2Terms : Finset Term :=
  Finset.product pairSubsets Finset.univ

/-- Measurement terms of the third PQK scenario (`c009`): union of the two preceding term sets,
using `m = 1` and `m = 2` together (`P = {X, Y, Z, XX, YY, ZZ}`). -/
def combinedTerms : Finset Term :=
  m1Terms ∪ m2Terms

/-- Global six-qubit Pauli word of a PQK term: Pauli `axisPauliLabel t.2` on each qubit of `t.1`
and identity `0` on every qubit outside `t.1`. -/
def termWord (t : Term) : Fin 6 → Fin 4 :=
  subsystemWordExtension t.1 (fun _ : Fin t.1.card => axisPauliLabel t.2)

/-- Six-qubit Pauli observable matrix associated with a PQK measurement term. -/
def obsMat (t : Term) : Matrix (Reg 6) (Reg 6) ℂ :=
  pauliWord (termWord t)

/-- Axis-`j` measurement group of a PQK term set: all terms measured on Pauli axis `j`
(`j = 0` is the `X`-type group, `j = 1` the `Y`-type group, `j = 2` the `Z`-type group). -/
def axisGroup (terms : Finset Term) (j : Fin 3) : Finset Term :=
  terms.filter (fun t => t.2 = j)

/-- Computational-basis (`Z`) Pauli words on six qubits: words using only identity (`0`) and
`Z` (`3`) on each qubit (the Pauli observables diagonal in the computational `Z` basis). -/
def qkWords : Finset (Fin 6 → Fin 4) :=
  Finset.univ.filter (fun w => ∀ i, w i = 0 ∨ w i = 3)

/-- Predicate for a family of `J` measurement groups partitioning `terms` into commuting
measurement groups: every group is contained in `terms`, the groups cover `terms`, distinct
groups are disjoint, no group is empty, and the observable matrices of any two terms in the
same group commute as matrices on the six-qubit register. Non-emptiness and pairwise disjointness
ensure that the number of non-empty groups is exactly `J` (`J` groups cannot be padded with
empty groups, and `groups` is injective). -/
def IsCommutingMeasurementPartition {α : Type} [DecidableEq α] (terms : Finset α)
    (obs : α → Matrix (Reg 6) (Reg 6) ℂ) {J : ℕ} (groups : Fin J → Finset α) : Prop :=
  (∀ j, groups j ⊆ terms) ∧
    (∀ t ∈ terms, ∃ j, t ∈ groups j) ∧
    (∀ i j, i ≠ j → Disjoint (groups i) (groups j)) ∧
    (∀ j, (groups j).Nonempty) ∧
    (∀ j, ∀ t ∈ groups j, ∀ t' ∈ groups j, obs t * obs t' = obs t' * obs t)

/-- **Claim `c011` (`p8-6`, `J` measurement-group counts and asymptotic constancy):**

- The three axis indices `0, 1, 2` correspond to Pauli matrices `X, Y, Z` via `pauliBool`.
- The admissible subset sets are `S(6)_1` (all six singletons) and `S(6)_2` (the six cyclic
  adjacent pairs `{1,2}, ..., {6,1}` in one-based labels), and the three PQK term sets give
  `18`, `18`, and `36` components with pairwise disjoint term families and `18`, `18`, `36`
  distinct global six-qubit Pauli words (matching `c007`–`c009` and Table 1's 18/18/36 counts).
- QK (`J = 1`): measured Pauli words contain only identity and `Z` (computational-basis `Z`
  measurement only), and all of them form a single non-empty pairwise-commuting measurement
  group (`groups : Fin 1 → ...`).
- PQK (`J = 3`): for each of the three `P` sets (`m1Terms`, `m2Terms`, `combinedTerms`), the
  X-type, Y-type, and Z-type axis classes form a partition into `3` non-empty, pairwise
  disjoint, pairwise commuting measurement groups (`groups : Fin 3 → ...`, so all three axes
  are measured and there are exactly three non-empty groups in this partition). Per
  `claim.json`, `J = 3` asserts this three-axis commuting-group partition, not minimality over
  arbitrary regroupings of commuting Paulis (see `doubts` in `result.json`).
- Asymptotic constancy of `J`: for `J = 1` and `J = 3`, `D · J · S` is `O(D · S)` along
  `Filter.atTop` on `(D, S) ∈ ℕ × ℕ` with a constant independent of `D` and `S` (indeed valid
  everywhere with constant `J`), so the `J` factor is absorbed as an asymptotic constant.
-/
def Candidate : Prop :=
  pauliBool (axisPauliLabel 0) = PauliX ∧
  pauliBool (axisPauliLabel 1) = pauliYBool ∧
  pauliBool (axisPauliLabel 2) = PauliZ ∧
  (∀ s : Finset (Fin 6), s ∈ singleQubitSubsets ↔ s.card = 1) ∧
  (pairSubsets.image (fun s => s.image fun i : Fin 6 => i.val + 1) =
    ({ {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 6}, {6, 1} } : Finset (Finset ℕ))) ∧
  (∀ t ∈ m1Terms, t.1.card = 1) ∧
  (∀ t ∈ m2Terms, t.1.card = 2) ∧
  m1Terms.card = 18 ∧
  m2Terms.card = 18 ∧
  Disjoint m1Terms m2Terms ∧
  (m1Terms ⊆ combinedTerms ∧ m2Terms ⊆ combinedTerms) ∧
  combinedTerms.card = 36 ∧
  (m1Terms.image termWord).card = 18 ∧
  (m2Terms.image termWord).card = 18 ∧
  (combinedTerms.image termWord).card = 36 ∧
  (∀ w ∈ qkWords, ∀ i, w i = 0 ∨ w i = 3) ∧
  IsCommutingMeasurementPartition qkWords (fun w : Fin 6 → Fin 4 => pauliWord w)
    (J := 1) (fun _ => qkWords) ∧
  IsCommutingMeasurementPartition m1Terms obsMat (J := 3) (axisGroup m1Terms) ∧
  IsCommutingMeasurementPartition m2Terms obsMat (J := 3) (axisGroup m2Terms) ∧
  IsCommutingMeasurementPartition combinedTerms obsMat (J := 3) (axisGroup combinedTerms) ∧
  (∀ J ∈ ({1, 3} : Finset ℕ),
    Asymptotics.IsBigO Filter.atTop
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (J : ℝ) * (p.2 : ℝ))
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)))

end

end C011

namespace C011

open Qatlib.Foundations.PureStateMath (PauliX PauliZ)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)

noncomputable section

private lemma pauliBool_comm_local (a b : Fin 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    pauliBool a * pauliBool b = pauliBool b * pauliBool a := by
  rcases h with rfl | rfl | rfl
  · simp [pauliBool]
  · simp [pauliBool]
  · rfl

private lemma pauliWord_comm_local {w v : Fin 6 → Fin 4}
    (h : ∀ i, w i = 0 ∨ v i = 0 ∨ w i = v i) :
    pauliWord w * pauliWord v = pauliWord v * pauliWord w := by
  ext x y
  simp only [Matrix.mul_apply, pauliWord]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin 6) (b : Bool) =>
      pauliBool (w i) (x i) b * pauliBool (v i) b (y i)),
    ← Fintype.prod_sum (fun (i : Fin 6) (b : Bool) =>
      pauliBool (v i) (x i) b * pauliBool (w i) b (y i))]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Matrix.mul_apply] using
    congrArg (fun M : Matrix Bool Bool ℂ => M (x i) (y i)) (pauliBool_comm_local _ _ (h i))

private lemma termWord_apply_eq (t : Term) (i : Fin 6) :
    termWord t i = if i ∈ t.1 then axisPauliLabel t.2 else 0 := rfl

private lemma axisPauliLabel_ne_zero' (a : Fin 3) : axisPauliLabel a ≠ 0 := by
  intro h
  have hv : a.val + 1 = 0 := congrArg Fin.val h
  omega

private lemma axisPauliLabel_inj' {a b : Fin 3} (h : axisPauliLabel a = axisPauliLabel b) : a = b := by
  have hv : a.val + 1 = b.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

private lemma termWord_inj_of_nonempty {t u : Term} (ht : t.1.Nonempty) (h : termWord t = termWord u) :
    t = u := by
  have hmem : ∀ i, i ∈ t.1 ↔ i ∈ u.1 := by
    intro i
    have hi : termWord t i = termWord u i := congrFun h i
    rw [termWord_apply_eq, termWord_apply_eq] at hi
    constructor
    · intro hti
      rw [ite_eq_left hti] at hi
      by_contra hui
      rw [ite_eq_right hui] at hi
      exact axisPauliLabel_ne_zero' t.2 hi
    · intro hui
      rw [ite_eq_left hui] at hi
      by_contra hti
      rw [ite_eq_right hti] at hi
      exact axisPauliLabel_ne_zero' u.2 hi.symm
  have h1 : t.1 = u.1 := Finset.ext hmem
  have h2 : t.2 = u.2 := by
    obtain ⟨i, hi⟩ := ht
    have hui : i ∈ u.1 := by rw [← h1]; exact hi
    have hi' := congrFun h i
    rw [termWord_apply_eq, termWord_apply_eq, ite_eq_left hi, ite_eq_left hui] at hi'
    exact axisPauliLabel_inj' hi'
  exact Prod.ext h1 h2

private lemma qkWords_nonempty' : qkWords.Nonempty :=
  ⟨fun _ : Fin 6 => (0 : Fin 4),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Or.inl rfl⟩⟩

private lemma axisGroup_partition (terms : Finset Term)
    (hne : ∀ j : Fin 3, (axisGroup terms j).Nonempty) :
    IsCommutingMeasurementPartition terms obsMat (J := 3) (axisGroup terms) := by
  refine ⟨fun _ => Finset.filter_subset _ _, ?_, ?_, hne, ?_⟩
  · intro t ht
    exact ⟨t.2, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro _ hti htj
    simp only [axisGroup, Finset.mem_filter] at hti htj
    exact hij (hti.2.symm.trans htj.2)
  · intro _ t ht t' ht'
    simp only [axisGroup, Finset.mem_filter] at ht ht'
    show pauliWord (termWord t) * pauliWord (termWord t') =
      pauliWord (termWord t') * pauliWord (termWord t)
    apply pauliWord_comm_local
    intro i
    by_cases hti : i ∈ t.1
    · by_cases ht'i : i ∈ t'.1
      · rw [termWord_apply_eq, termWord_apply_eq, ite_eq_left hti, ite_eq_left ht'i]
        exact Or.inr (Or.inr (congrArg axisPauliLabel (ht.2.trans ht'.2.symm)))
      · rw [termWord_apply_eq, termWord_apply_eq, ite_eq_left hti, ite_eq_right ht'i]
        exact Or.inr (Or.inl rfl)
    · rw [termWord_apply_eq, termWord_apply_eq, ite_eq_right hti]
      exact Or.inl rfl

private lemma hm1_mem (j : Fin 3) : (({0} : Finset (Fin 6)), j) ∈ m1Terms := by
  apply Finset.mem_product.mpr
  refine ⟨?_, Finset.mem_univ _⟩
  simp [singleQubitSubsets]

private lemma hm2_mem (j : Fin 3) : (({0, 1} : Finset (Fin 6)), j) ∈ m2Terms := by
  apply Finset.mem_product.mpr
  refine ⟨?_, Finset.mem_univ _⟩
  simp [pairSubsets]

private lemma hne_m1 : ∀ j : Fin 3, (axisGroup m1Terms j).Nonempty :=
  fun j => ⟨(({0} : Finset (Fin 6)), j), Finset.mem_filter.mpr ⟨hm1_mem j, rfl⟩⟩

private lemma hne_m2 : ∀ j : Fin 3, (axisGroup m2Terms j).Nonempty :=
  fun j => ⟨(({0, 1} : Finset (Fin 6)), j), Finset.mem_filter.mpr ⟨hm2_mem j, rfl⟩⟩

private lemma hne_comb : ∀ j : Fin 3, (axisGroup combinedTerms j).Nonempty := by
  intro j
  refine ⟨(({0} : Finset (Fin 6)), j), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
  apply Finset.mem_union_left
  exact hm1_mem j

private lemma candidate_proof : Candidate := by
  have hsm1 : ∀ s ∈ singleQubitSubsets, s.card = 1 := by
    intro s hs
    simp only [singleQubitSubsets, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsp2 : ∀ s ∈ pairSubsets, s.card = 2 := by
    intro s hs
    simp only [pairSubsets, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hm1_card : ∀ t ∈ m1Terms, t.1.card = 1 := by
    intro t ht
    apply hsm1 t.1
    have ht' : t ∈ singleQubitSubsets ×ˢ Finset.univ := ht
    exact (Finset.mem_product.mp ht').1
  have hm2_card : ∀ t ∈ m2Terms, t.1.card = 2 := by
    intro t ht
    apply hsp2 t.1
    have ht' : t ∈ pairSubsets ×ˢ Finset.univ := ht
    exact (Finset.mem_product.mp ht').1
  have hm1_num : m1Terms.card = 18 := by decide
  have hm2_num : m2Terms.card = 18 := by decide
  have hdisj : Disjoint m1Terms m2Terms := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht1 ht2
    have h1 := hm1_card t ht1
    have h2 := hm2_card t ht2
    omega
  have hcomb_num : combinedTerms.card = 36 := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hm1_num, hm2_num] at h
    exact h
  have hnonempty_m1 : ∀ t ∈ m1Terms, t.1.Nonempty := by
    intro t ht
    exact Finset.card_pos.mp (by have := hm1_card t ht; omega)
  have hnonempty_m2 : ∀ t ∈ m2Terms, t.1.Nonempty := by
    intro t ht
    exact Finset.card_pos.mp (by have := hm2_card t ht; omega)
  have hinj_m1 : Set.InjOn termWord (m1Terms : Set Term) := by
    intro t ht u _ htu
    exact termWord_inj_of_nonempty (hnonempty_m1 t ht) htu
  have hinj_m2 : Set.InjOn termWord (m2Terms : Set Term) := by
    intro t ht u _ htu
    exact termWord_inj_of_nonempty (hnonempty_m2 t ht) htu
  have hinj_comb : Set.InjOn termWord (combinedTerms : Set Term) := by
    intro t ht u _ htu
    apply termWord_inj_of_nonempty _ htu
    have ht' : t ∈ combinedTerms := ht
    rw [combinedTerms, Finset.mem_union] at ht'
    rcases ht' with h | h
    · exact hnonempty_m1 t h
    · exact hnonempty_m2 t h
  have hqk_words : ∀ w ∈ qkWords, ∀ i, w i = 0 ∨ w i = 3 := by
    intro w hw i
    simp only [qkWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw i
  have hqk_comm : IsCommutingMeasurementPartition qkWords
      (fun w : Fin 6 → Fin 4 => pauliWord w) (J := 1) (fun _ => qkWords) := by
    refine ⟨fun _ => Finset.Subset.refl _, ?_, ?_, fun _ => qkWords_nonempty', ?_⟩
    · intro t ht
      exact ⟨0, ht⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro _ t ht t' ht'
      show pauliWord t * pauliWord t' = pauliWord t' * pauliWord t
      apply pauliWord_comm_local
      intro i
      simp only [qkWords, Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
      rcases ht i with h0 | h3
      · exact Or.inl h0
      · rcases ht' i with h0' | h3'
        · exact Or.inr (Or.inl h0')
        · exact Or.inr (Or.inr (h3.trans h3'.symm))
  have hbig : ∀ J ∈ ({1, 3} : Finset ℕ),
      Asymptotics.IsBigO Filter.atTop
        (fun p : ℕ × ℕ => (p.1 : ℝ) * (J : ℝ) * (p.2 : ℝ))
        (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) := by
    intro J _
    refine Asymptotics.IsBigO.of_bound (J : ℝ) ?_
    apply Filter.Eventually.of_forall
    intro p
    have hD : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
    have hS : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
    have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hD hJ) hS),
      Real.norm_of_nonneg (mul_nonneg hD hS)]
    exact le_of_eq (by ring)
  refine ⟨by rfl, by rfl, by rfl, by decide, by decide,
    hm1_card, hm2_card, hm1_num, hm2_num, hdisj,
    ?_, hcomb_num,
    ?_, ?_, ?_, hqk_words, hqk_comm,
    axisGroup_partition m1Terms hne_m1,
    axisGroup_partition m2Terms hne_m2,
    axisGroup_partition combinedTerms hne_comb,
    hbig⟩
  · exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Finset.card_image_of_injOn hinj_m1, hm1_num]
  · rw [Finset.card_image_of_injOn hinj_m2, hm2_num]
  · rw [Finset.card_image_of_injOn hinj_comb, hcomb_num]

end

end C011

/-- §5.1, p. 8 (`c011`): QK requires J = 1 computational-basis measurement group while PQK requires J = 3 commuting Pauli basis groups (X, Y, Z) recovering all 18/36 observables, so J is O(1). -/
theorem qk_and_pqk_measurement_groups_const : C011.Candidate := by
  exact C011.candidate_proof

end Section_C011

end QatlibQuantumMachineLearning.Papers.ProjQKIoT25
