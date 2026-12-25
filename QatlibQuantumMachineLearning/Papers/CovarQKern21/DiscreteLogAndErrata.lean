module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureDefs
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-
Discrete-logarithm special case, Appendix B.1.a fiducial-state audit, Eq. (B13) domain defect,
and Algorithm 1 SPSA erratum for Glick et al. (arXiv:2105.03406v2).
-/

namespace QatlibQuantumMachineLearning.Papers.CovarQKern21

section DLogSection

namespace DLogSpecialCase

open scoped Matrix BigOperators
open Qatlib.Foundations.PureStateMath (QState Ket Inner)
open Qatlib.Foundations.PPTMatrix.OperatorCones (pureState)

/-- The paper's `Z_p^* = {1, 2, ..., p - 1}` as a finite set of positive integer labels below `p`
(printed on p.8, anchor p8-9). -/
def groupLabels (p : ℕ) : Finset ℕ := Finset.Icc 1 (p - 1)

/-- Computational basis state `|z⟩ ∈ ℂ^{2^n}` at integer label `z` (zero if `z ≥ 2^n`; all labels
used below satisfy `z < p ≤ 2^n`). -/
def labelKet (n z : ℕ) : QState (Fin (2 ^ n)) :=
  if hz : z < 2 ^ n then Ket (⟨z, hz⟩ : Fin (2 ^ n)) else 0

/-- Matrix on `n` qubits defined by Eq. (B13) `D_x |z⟩ = |x ∘ z mod p⟩` on every computational basis
state `|z⟩ ∈ ℂ^{2^n}` (anchor p8-14). The printed `∘` is modular multiplication as stated on p.9
("implemented by a circuit for modular multiplication"), so column `z` has a single `1` in row
`(x * z) % p`. Its literal action on all `2^n` basis labels is kept without altering the domain. -/
def modMulRep (n p x : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun i z => if i.val = (x * z.val) % p then 1 else 0

/-- Fiducial subset state of Eq. (B14), `|ψ⟩ = (1 / 2^{k/2}) ∑_{v ∈ {0,1}^k} |g^v⟩`
(anchor p9-2): uniform superposition over the integer values `v = 0, ..., 2^k - 1` of the `2^k`
binary strings of length `k`, with `g^v` evaluated in `ℤ_p^*` as `(g ^ v) % p`. The exponent `k/2`
is a real exponent, not natural-number floor division. -/
noncomputable def fiducialPsi (n p k g : ℕ) : QState (Fin (2 ^ n)) :=
  Complex.ofReal (1 / (2 : ℝ) ^ ((k : ℝ) / 2)) •
    ∑ v ∈ Finset.range (2 ^ k), labelKet n ((g ^ v) % p)

/-- The feature vector `|φ(x)⟩` printed in `p9-3` as `2^{-k/2} ∑_{v ∈ {0,1}^k} |x g^v⟩`,
where `x g^v` is multiplication in `ℤ_p^*`, i.e. integer label `(x * g ^ v) % p`. -/
noncomputable def phiVec16 (n p k g x : ℕ) : QState (Fin (2 ^ n)) :=
  Complex.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 2)) •
    ∑ v ∈ Finset.range (2 ^ k), labelKet n ((x * g ^ v) % p)

/-- Feature density matrix `Φ(x) = |φ(x)⟩⟨φ(x)|` used in [16] (anchor p9-3). -/
noncomputable def featureState16 (n p k g x : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  pureState (phiVec16 n p k g x)

/-- Overlap-squared quantum kernel `K(x, z) = |⟨φ(x)|φ(z)⟩|²` of the feature vectors (Eq. (1) and
p6-8 with `|φ(x)⟩ = U(x)|0^n⟩`; equals `tr[Φ(x)† Φ(z)]` for pure `Φ`). -/
noncomputable def kernel16 (n p k g x z : ℕ) : ℝ :=
  ‖Inner (phiVec16 n p k g x) (phiVec16 n p k g z)‖ ^ 2

/-- General left-covariant feature state `Φ^l(x) = D_x |ψ⟩⟨ψ| D_x^†` (p.1 definition and Eq. (B1)). -/
noncomputable def covFeatureState {α : Type*} {d : ℕ}
    (D : α → Matrix (Fin d) (Fin d) ℂ) (ψ : QState (Fin d)) (x : α) :
    Matrix (Fin d) (Fin d) ℂ :=
  D x * pureState ψ * (D x)ᴴ

/-- General canonical (left-invariant) covariant quantum kernel of Eq. (2) and Eq. (B3):
`K(x, z) = |⟨ψ| D_x^† D_z |ψ⟩|²`. -/
noncomputable def covKernel {α : Type*} {d : ℕ}
    (D : α → Matrix (Fin d) (Fin d) ℂ) (ψ : QState (Fin d)) (x z : α) : ℝ :=
  ‖Inner ψ (((D x)ᴴ * D z) *ᵥ ψ)‖ ^ 2

/-- Special-case identification asserted on p.2 (anchor p2-5) and Appendix B.1 (anchors p8-9,
p8-13, p8-14, p9-1, p9-2, p9-3): for prime `p`, `n = ⌈log₂ p⌉ = Nat.clog 2 p`, and a generator `g`
of `Z_p^* = {1,...,p-1}` under modular exponentiation, the modular-multiplication action (B13) and
the generator-power subset fiducial state (B14) yield [16]'s feature vector, feature density matrix
(B1) and canonical kernel (Eq. (2)/(B3)) for every `x, z ∈ Z_p^*`. No extra upper bound on `k` and no
extra unitarity premise on `D_x` beyond (B13) are imposed. -/
def DLogSpecialCaseStatement : Prop :=
  ∀ (p n k g : ℕ),
    p.Prime →
    n = Nat.clog 2 p →
    g ∈ groupLabels p →
    (∀ y ∈ groupLabels p, ∃ v : ℕ, g ^ v % p = y) →
    ∀ x ∈ groupLabels p, ∀ z ∈ groupLabels p,
      phiVec16 n p k g x = (modMulRep n p x) *ᵥ fiducialPsi n p k g ∧
      featureState16 n p k g x =
        covFeatureState (modMulRep n p) (fiducialPsi n p k g) x ∧
      kernel16 n p k g x z =
        covKernel (modMulRep n p) (fiducialPsi n p k g) x z

end DLogSpecialCase

namespace DLogSpecialCase

open scoped Matrix BigOperators
open Qatlib.Foundations.PureStateMath (QState Ket Inner)
open Qatlib.Foundations.PPTMatrix.OperatorCones (pureState)

private lemma modMulRep_mulVec_labelKet {p n x a : ℕ} (hp : 0 < p) (hn : p ≤ 2 ^ n) (ha : a < p) :
    (modMulRep n p x) *ᵥ labelKet n a = labelKet n ((x * a) % p) := by
  have ha' : a < 2 ^ n := ha.trans_le hn
  have hmod : (x * a) % p < 2 ^ n := (Nat.mod_lt _ hp).trans_le hn
  funext i
  have hL : ((modMulRep n p x) *ᵥ labelKet n a) i =
      (modMulRep n p x) i ⟨a, ha'⟩ := by
    simp [Matrix.mulVec, dotProduct, labelKet, ha', Qatlib.Foundations.PureStateMath.Ket]
  rw [hL]
  simp only [modMulRep, labelKet, hmod, ↓reduceDIte, Qatlib.Foundations.PureStateMath.Ket]
  by_cases hi : i.val = (x * a) % p
  · simp [hi, Fin.ext_iff]
  · simp [hi, Fin.ext_iff]

private lemma phiVec_eq_mulVec {p n k g x : ℕ} (hp : 0 < p) (hn : p ≤ 2 ^ n) :
    phiVec16 n p k g x = (modMulRep n p x) *ᵥ fiducialPsi n p k g := by
  have hc : Complex.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 2)) =
      Complex.ofReal (1 / (2 : ℝ) ^ ((k : ℝ) / 2)) := by
    congr 1
    rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [phiVec16, fiducialPsi, Matrix.mulVec_smul, Matrix.mulVec_sum, ← hc]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  symm
  exact (modMulRep_mulVec_labelKet hp hn (Nat.mod_lt _ hp)).trans (by
    congr 1
    simp only [Nat.mul_mod, Nat.mod_mod])

end DLogSpecialCase

/-- Page 2 and Appendix B.1 Eqs. (B13)–(B14) (`c009`): the discrete-logarithm feature vector,
feature state, and kernel of [16] arise as a special case of the covariant kernel construction. -/
theorem dlog_special_case_covariant_kernel : DLogSpecialCase.DLogSpecialCaseStatement := by
  intro p n k g hp hn _hg _hgen x _hx z _hz
  have hp0 : 0 < p := hp.pos
  have hpn : p ≤ 2 ^ n := by
    rw [hn]
    exact Nat.le_pow_clog (by norm_num : 1 < 2) p
  have hx := DLogSpecialCase.phiVec_eq_mulVec (k := k) (g := g) (x := x) hp0 hpn
  have hz := DLogSpecialCase.phiVec_eq_mulVec (k := k) (g := g) (x := z) hp0 hpn
  refine ⟨hx, ?_, ?_⟩
  · rw [DLogSpecialCase.featureState16, DLogSpecialCase.covFeatureState, hx,
      Qatlib.Foundations.PPTMatrix.OperatorCones.pureState,
      Qatlib.Foundations.PPTMatrix.OperatorCones.pureState,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  · rw [DLogSpecialCase.kernel16, DLogSpecialCase.covKernel, hx, hz]
    congr 2
    rw [Qatlib.Foundations.PureStateMath.inner_mulVec_left_rect, Matrix.mulVec_mulVec]

end DLogSection

section B1aActionSection

namespace B1aAction

open Qatlib.Foundations.PureStateMath (QState Ket ApplyGate)
open Qatlib.Concepts.ChannelTheory.Stinespring (IsUnitaryRep)

/-- Computational basis state with integer label `m` on `n` qubits, indexed by `Fin (2 ^ n)`.
For `m < 2 ^ n` this is `Ket ⟨m, _⟩`. In particular `labelKet n 0` is the all-zero basis
state `|0^n⟩` (the image of `ZeroStr n` under `bitVecEquiv n` is `0` by `bitVecEquiv_zeroStr`),
not `Ket 1`. -/
def labelKet (n m : ℕ) : QState (Fin (2 ^ n)) :=
  Ket (⟨m % (2 ^ n), Nat.mod_lt m (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))

/-- Integer label in `{0, ..., p - 1}` of a group element `x : (ZMod p)ˣ` of `ℤ_p^*`. -/
def unitLabel (p : ℕ) (x : (ZMod p)ˣ) : ℕ := ZMod.val (x : ZMod p)

/-- Eq. (B13): `D_x |z⟩ = |x ∘ z mod p⟩` on basis labels `z` in `{0, ..., p - 1}` (residues
`z : ZMod p` with canonical label `ZMod.val z`), with `∘` read as multiplication modulo `p`.
Quantifying over `ZMod p` keeps the prescribed permutation domain (multiplication by a unit
modulo `p` permutes `{0, ..., p - 1}`), avoiding the non-unitary collisions on `{p, ..., 2^n - 1}`. -/
def SatisfiesB13 (p n : ℕ) (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ (x : (ZMod p)ˣ) (z : ZMod p),
    ApplyGate (U x) (labelKet n (ZMod.val z)) =
      labelKet n (ZMod.val ((x : ZMod p) * z))

/-- Appendix B.1.a (p. 9, anchor `p9-5`), inline vector equality before (B15), together with
its stated setup from `p8-13`/`p8-14`: for prime `p`, `n = ⌈log₂ p⌉` (`Nat.clog 2 p`), and `D`
any unitary representation of `ℤ_p^*` on `n` qubits satisfying (B13), choosing the fiducial
computational basis state `|ψ⟩ = |0^n⟩` (integer label `z = 0`) gives `D_x |ψ⟩ = |x⟩` for all
`x ∈ ℤ_p^*`. The kernel matrix identity `K = δ` (B15) is intentionally not conjoined. -/
def B1aZeroFiducialActionStatement : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (n : ℕ), n = Nat.clog 2 p →
      ∀ (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        IsUnitaryRep U → SatisfiesB13 p n U →
          ∀ (x : (ZMod p)ˣ),
            ApplyGate (U x) (labelKet n 0) = labelKet n (unitLabel p x)

end B1aAction

open Qatlib.Foundations.PureStateMath (Ket ApplyGate applyGate_one ket_apply)
open Qatlib.Concepts.ChannelTheory.Stinespring (IsUnitaryRep IsUnitaryMatrix)

namespace B1aActionCE

/-- Embedding of `ZMod 3` into the four computational basis labels on `2 ^ 2 = 4` positions. -/
def emb3 : ZMod 3 ↪ Fin (2 ^ 2) where
  toFun z := ⟨ZMod.val z, lt_trans (ZMod.val_lt z) (by decide : 3 < 2 ^ 2)⟩
  inj' := by
    intro a b h
    rw [Fin.ext_iff] at h
    exact ZMod.val_injective 3 h

/-- The permutation representation induced by left multiplication of `(ZMod 3)ˣ` on `ZMod 3`,
extended to four positions by fixing the extra label `3`. -/
noncomputable def permRep : (ZMod 3)ˣ →* Equiv.Perm (Fin (2 ^ 2)) :=
  (Equiv.Perm.viaEmbeddingHom emb3).comp (MulAction.toPermHom (ZMod 3)ˣ (ZMod 3))

/-- Matrix permutation representation attached to `permRep`. -/
noncomputable def matRep : (ZMod 3)ˣ →* Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ where
  toFun g := ((permRep g)⁻¹).permMatrix ℂ
  map_one' := by simp
  map_mul' g h := by
    show ((permRep (g * h))⁻¹).permMatrix ℂ =
      ((permRep g)⁻¹).permMatrix ℂ * ((permRep h)⁻¹).permMatrix ℂ
    rw [map_mul permRep g h, mul_inv_rev, Matrix.permMatrix_mul]

private theorem permRep_apply_emb (x : (ZMod 3)ˣ) (z : ZMod 3) :
    permRep x (emb3 z) = emb3 ((x : ZMod 3) * z) := by
  unfold permRep
  rw [MonoidHom.comp_apply, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
  congr 1

private theorem matRep_eq_permMatrix (g : (ZMod 3)ˣ) :
    matRep g = ((permRep g)⁻¹).permMatrix ℂ := rfl

private theorem matRep_conjTranspose (g : (ZMod 3)ˣ) :
    (matRep g).conjTranspose = matRep g⁻¹ := by
  rw [matRep_eq_permMatrix g, matRep_eq_permMatrix g⁻¹, Matrix.conjTranspose_permMatrix,
    map_inv permRep g]

private theorem matRep_isUnitaryMatrix (g : (ZMod 3)ˣ) : IsUnitaryMatrix (matRep g) := by
  unfold IsUnitaryMatrix
  constructor
  · rw [matRep_conjTranspose, ← map_mul, inv_mul_cancel, map_one]
  · rw [matRep_conjTranspose, ← map_mul, mul_inv_cancel, map_one]

private theorem matRep_isUnitaryRep : IsUnitaryRep (⇑matRep) := by
  exact ⟨matRep_isUnitaryMatrix, map_one matRep, fun g h => map_mul matRep g h⟩

private theorem labelKet_val_eq_ket (w : ZMod 3) :
    B1aAction.labelKet 2 (ZMod.val w) = Ket (emb3 w) := by
  unfold B1aAction.labelKet
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt w) (by decide : 3 < 2 ^ 2))

private theorem matRep_satisfiesB13 : B1aAction.SatisfiesB13 3 2 (⇑matRep) := by
  intro x z
  rw [labelKet_val_eq_ket z, labelKet_val_eq_ket ((x : ZMod 3) * z)]
  simp only [ApplyGate]
  rw [matRep_eq_permMatrix x, Matrix.permMatrix_mulVec]
  funext i
  rw [Function.comp_apply, ket_apply, ket_apply, ← permRep_apply_emb x z, Equiv.Perm.inv_def]
  simp only [Equiv.symm_apply_eq]

end B1aActionCE

/-- Confirmed counterexample (`e003`) refuting Appendix B.1.a (`c010`): under Eq. (B13)
with `|ψ⟩ = |0^n⟩` (`z = 0 ∉ ℤ_p^*`), for `p = 3`, `n = 2`, `x = 2`, `D_2 |0^2⟩ = |0^2⟩ ≠ |2⟩`. -/
theorem b1a_zero_fiducial_action_counterexample : ¬ B1aAction.B1aZeroFiducialActionStatement := by
  intro h
  have hprime : Nat.Prime 3 := by decide
  have hle1 : ¬ Nat.clog 2 3 ≤ 1 := by
    intro hc
    have h3le : (3 : ℕ) ≤ 2 ^ 1 := (Nat.clog_le_iff_le_pow (by decide : (1 : ℕ) < 2)).mp hc
    norm_num at h3le
  have hle2 : Nat.clog 2 3 ≤ 2 :=
    (Nat.clog_le_iff_le_pow (by decide : (1 : ℕ) < 2)).mpr (by decide : (3 : ℕ) ≤ 2 ^ 2)
  have hn : (2 : ℕ) = Nat.clog 2 3 := by omega
  have key := h 3 hprime 2 hn (⇑B1aActionCE.matRep)
    B1aActionCE.matRep_isUnitaryRep
    B1aActionCE.matRep_satisfiesB13 1
  have hlabel : B1aAction.unitLabel 3 1 = 1 := by
    unfold B1aAction.unitLabel
    rw [Units.val_one]
    exact ZMod.val_one'' (by decide : (3 : ℕ) ≠ 1)
  have hmat : (⇑B1aActionCE.matRep) 1 = 1 :=
    map_one B1aActionCE.matRep
  rw [hmat, applyGate_one, hlabel] at key
  have h0 := congrFun key (⟨0, by decide⟩ : Fin (2 ^ 2))
  simp [B1aAction.labelKet, Qatlib.Foundations.PureStateMath.ket_apply] at h0

end B1aActionSection

section B1aRepairSection

namespace B1aActionRepair

open Qatlib.Foundations.PureStateMath (QState Ket ApplyGate)

/-- Computational basis state with integer label `m` on `n` qubits, indexed by `Fin (2 ^ n)`.
Identical to `labelKet` in `c010`: for `m < 2 ^ n` this is `Ket ⟨m, _⟩`, so `labelKet n 0` is
`|0^n⟩` and `labelKet n 1` is the integer-label-1 basis state `|1⟩` (not `|0^n⟩`). -/
def labelKet (n m : ℕ) : QState (Fin (2 ^ n)) :=
  Ket (⟨m % (2 ^ n), Nat.mod_lt m (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))

/-- Integer label in `{0, ..., p - 1}` of a group element `x : (ZMod p)ˣ` of `ℤ_p^*`. -/
def unitLabel (p : ℕ) (x : (ZMod p)ˣ) : ℕ := ZMod.val (x : ZMod p)

/-- Eq. (B13): `D_x |z⟩ = |x ∘ z mod p⟩` on basis labels `z` in `{0, ..., p - 1}` (residues
`z : ZMod p` with canonical label `ZMod.val z`), with `∘` read as multiplication modulo `p`.
Quantifying over `ZMod p` keeps the prescribed permutation domain. -/
def SatisfiesB13 (p n : ℕ) (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ (x : (ZMod p)ˣ) (z : ZMod p),
    ApplyGate (U x) (labelKet n (ZMod.val z)) =
      labelKet n (ZMod.val ((x : ZMod p) * z))

/-- Proposed repair `r010` of `c010` (a new candidate target proposed by this repository, not a
printed theorem of the paper and not replacing `CovariantKernelsC010.Candidate`): keep prime `p`,
`n = Nat.clog 2 p` (`⌈log₂ p⌉`), and `SatisfiesB13 p n U` on the residue labels, and change only
the fiducial computational basis state from integer label `0` (`|0^n⟩`) to the group-identity
integer label `1` (`|ψ⟩ = |1⟩`, `labelKet n 1`). The target is the intermediate vector identity
`D_x |ψ⟩ = |x⟩` for all `x ∈ ℤ_p^*`; `K = δ` (B15) is not conjoined, and `IsUnitaryRep` is omitted
as specified by `claim.json`. -/
def B1aIdentityFiducialActionStatement : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (n : ℕ), n = Nat.clog 2 p →
      ∀ (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        SatisfiesB13 p n U →
          ∀ (x : (ZMod p)ˣ),
            ApplyGate (U x) (labelKet n 1) = labelKet n (unitLabel p x)

end B1aActionRepair

/-- Repair of Appendix B.1.a (`c010` restricted coverage): replacing `|0^n⟩` with the
group-identity basis state `|1⟩` yields `D_x |1⟩ = |x⟩` for all prime `p` and `x ∈ ℤ_p^*`. -/
theorem b1a_identity_fiducial_action : B1aActionRepair.B1aIdentityFiducialActionStatement := by
  intro p hp n _hn U hU x
  have hval : ZMod.val (1 : ZMod p) = 1 := ZMod.val_one'' hp.ne_one
  simpa [B1aActionRepair.unitLabel, hval] using hU x (1 : ZMod p)

end B1aRepairSection

section B15KernelSection

namespace B15Kernel

open scoped Matrix
open Qatlib.Foundations.PureStateMath (QState Ket Inner ApplyGate)
open Qatlib.Concepts.ChannelTheory.Stinespring (IsUnitaryRep)

/-- Computational basis state with integer label `m` on `n` qubits, indexed by `Fin (2 ^ n)`
(same convention as c010: `labelKet n 0` is the all-zero state `|0^n⟩`). -/
def labelKet (n m : ℕ) : QState (Fin (2 ^ n)) :=
  Ket (⟨m % (2 ^ n), Nat.mod_lt m (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))

/-- Eq. (B13) `D_x |z⟩ = |x ∘ z mod p⟩` on residue labels `z : ZMod p` (integer labels `0, ..., p-1`),
with `∘` read as multiplication modulo `p` (p.9 modular multiplication remark, anchor `p9-1`). -/
def SatisfiesB13 (p n : ℕ) (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ (x : (ZMod p)ˣ) (z : ZMod p),
    ApplyGate (U x) (labelKet n (ZMod.val z)) =
      labelKet n (ZMod.val ((x : ZMod p) * z))

/-- Canonical left-invariant covariant quantum kernel of Eq. (2) and Eq. (B3):
`K(x, z) = |⟨ψ| D_x^† D_z |ψ⟩|²`, with `ᴴ` for `†` and complex modulus squared `‖·‖ ^ 2`. -/
noncomputable def covKernel {α : Type*} {d : ℕ}
    (D : α → Matrix (Fin d) (Fin d) ℂ) (ψ : QState (Fin d)) (x z : α) : ℝ :=
  ‖Inner ψ (((D x)ᴴ * D z) *ᵥ ψ)‖ ^ 2

/-- Computational-basis fiducial state degeneracy to the identity (Kronecker-delta) kernel
in the `Z_p^*` regular-representation example: (a) p.2 assertion for any computational basis
state (anchor `p2-5`), and (b) B.1.a choice `|ψ⟩ = |0^n⟩` giving Eq. (B15) and the identity
kernel matrix (anchors `p9-5`, `p9-6`, `p9-7`). Both quantifiers over `x, z` range over
`Z_p^* = (ZMod p)ˣ`, and `if x = z then 1 else 0` is `δ_{x, x̃}`. The intermediate vector
equality `D_x |ψ⟩ = |x⟩` is intentionally not included (separate claim c010). -/
def B15CompBasisKernelStatement : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (n : ℕ), n = Nat.clog 2 p →
      ∀ (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        IsUnitaryRep U → SatisfiesB13 p n U →
          (∀ (i : Fin (2 ^ n)) (x z : (ZMod p)ˣ),
              covKernel U (Ket i) x z = if x = z then (1 : ℝ) else 0) ∧
          (∀ (x z : (ZMod p)ˣ),
              covKernel U (labelKet n 0) x z = if x = z then (1 : ℝ) else 0)

end B15Kernel

namespace B15KernelCE

open scoped Matrix
open B15Kernel (labelKet covKernel SatisfiesB13)
open Qatlib.Foundations.PureStateMath (QState Ket Inner ApplyGate inner_ket_ket applyGate_one)
open Qatlib.Concepts.ChannelTheory.Stinespring (IsUnitaryRep IsUnitaryMatrix)

/-- Index in `Fin 4` carrying the residue class label modulo `4`. -/
def idx (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt m (by decide)⟩

/-- Permutation swapping labels `1` and `2` on `Fin 4`. -/
def perm12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- Permutation matrix of `perm12` over `ℂ`. -/
noncomputable def M : Matrix (Fin 4) (Fin 4) ℂ := perm12.permMatrix ℂ

/-- Unitary representation candidate for `p = 3`, `n = 2`: identity for `1`, `M` for the other unit. -/
noncomputable def U (x : (ZMod 3)ˣ) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  if x = 1 then 1 else M

private lemma M_mul_self : M * M = 1 := by
  change perm12.permMatrix ℂ * perm12.permMatrix ℂ = (1 : Matrix (Fin 4) (Fin 4) ℂ)
  rw [← Matrix.permMatrix_mul]
  have hσ2 : perm12 * perm12 = 1 := by
    apply Equiv.ext
    intro a
    fin_cases a <;> rfl
  rw [hσ2, Matrix.permMatrix_one]

private lemma M_conjTranspose : Mᴴ = M := by
  change (perm12.permMatrix ℂ).conjTranspose = perm12.permMatrix ℂ
  rw [Matrix.conjTranspose_permMatrix]
  have hinv : perm12⁻¹ = perm12 := by
    apply Equiv.ext
    intro a
    fin_cases a <;> rfl
  rw [hinv]

private lemma M_isUnitary : IsUnitaryMatrix M := by
  refine ⟨?_, ?_⟩
  · rw [M_conjTranspose]
    exact M_mul_self
  · rw [M_conjTranspose]
    exact M_mul_self

private lemma M_apply_ket (j : Fin 4) : ApplyGate M (Ket j) = Ket (perm12 j) := by
  have hiff : ∀ i j : Fin 4, perm12 i = j ↔ i = perm12 j := by decide
  funext i
  change ((perm12.permMatrix ℂ) *ᵥ Ket j) i = Ket (perm12 j) i
  rw [Matrix.permMatrix_mulVec, Function.comp_apply]
  rw [Qatlib.Foundations.PureStateMath.ket_apply, Qatlib.Foundations.PureStateMath.ket_apply]
  simp only [hiff i j]

private lemma U_isUnitaryRep : IsUnitaryRep U := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    by_cases hg : g = 1
    · have hUg : U g = 1 := by simp [U, hg]
      rw [hUg]
      exact ⟨by simp, by simp⟩
    · have hUg : U g = M := by simp [U, hg]
      rw [hUg]
      exact M_isUnitary
  · simp [U]
  · intro g h
    have hne : ∀ g h : (ZMod 3)ˣ, g ≠ 1 → h ≠ 1 → g * h = 1 := by decide
    by_cases hg : g = 1
    · subst hg
      simp [U]
    · by_cases hh : h = 1
      · subst hh
        simp [U]
      · have hgh : g * h = 1 := hne g h hg hh
        simp [U, hg, hh, hgh, M_mul_self]

private lemma U_satisfiesB13 : SatisfiesB13 3 2 U := by
  have hact : ∀ (x : (ZMod 3)ˣ) (j : Fin 4),
      ApplyGate (U x) (Ket j) = Ket (if x = 1 then j else perm12 j) := by
    intro x j
    by_cases hx : x = 1
    · simp [U, hx]
    · simp [U, hx, M_apply_ket]
  have hfin : ∀ (x : (ZMod 3)ˣ) (z : ZMod 3),
      (if x = 1 then idx (ZMod.val z) else perm12 (idx (ZMod.val z))) =
        idx (ZMod.val ((x : ZMod 3) * z)) := by decide
  intro x z
  have hL : labelKet 2 (ZMod.val z) = Ket (idx (ZMod.val z)) := rfl
  have hR : labelKet 2 (ZMod.val ((x : ZMod 3) * z)) =
      Ket (idx (ZMod.val ((x : ZMod 3) * z))) := rfl
  rw [hL, hR, hact x (idx (ZMod.val z))]
  exact congrArg Ket (hfin x z)

private lemma kernel_zero (V : (ZMod 3)ˣ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hV : IsUnitaryRep V) (hVB : SatisfiesB13 3 2 V)
    (x z : (ZMod 3)ˣ) :
    covKernel V (labelKet 2 0) x z = 1 := by
  have hfix : ∀ y : (ZMod 3)ˣ, (V y) *ᵥ labelKet 2 0 = labelKet 2 0 := by
    intro y
    have hfixA : ApplyGate (V y) (labelKet 2 0) = labelKet 2 0 := by
      simpa [ZMod.val_zero] using hVB y 0
    exact hfixA
  have hstar : ∀ y : (ZMod 3)ˣ, (V y)ᴴ *ᵥ labelKet 2 0 = labelKet 2 0 := by
    intro y
    have hunit : IsUnitaryMatrix (V y) := hV.1 y
    have huy : (V y)ᴴ * V y = 1 := hunit.1
    calc (V y)ᴴ *ᵥ labelKet 2 0
        = (V y)ᴴ *ᵥ (V y *ᵥ labelKet 2 0) := by rw [hfix y]
      _ = ((V y)ᴴ * V y) *ᵥ labelKet 2 0 := by rw [Matrix.mulVec_mulVec]
      _ = 1 *ᵥ labelKet 2 0 := by rw [huy]
      _ = labelKet 2 0 := Matrix.one_mulVec _
  have hprod : ((V x)ᴴ * V z) *ᵥ labelKet 2 0 = labelKet 2 0 := by
    rw [← Matrix.mulVec_mulVec, hfix z, hstar x]
  have hψ : labelKet 2 0 = Ket (0 : Fin (2 ^ 2)) := by
    unfold labelKet
    congr 1
  unfold covKernel
  rw [hprod, hψ, inner_ket_ket]
  simp

/-- A non-identity unit of `ZMod 3`. -/
def zUnit : (ZMod 3)ˣ := ⟨(2 : ZMod 3), (2 : ZMod 3), by decide, by decide⟩

end B15KernelCE

/-- Confirmed counterexample (`e004`) refuting Eq. (B15) / p. 2 (`c011`): for `p = 3`, `n = 2`,
and `|ψ⟩ = |0^2⟩`, `K(1, 2) = 1 ≠ 0 = δ_{1, 2}`. -/
theorem b15_zero_fiducial_kernel_counterexample : ¬ B15Kernel.B15CompBasisKernelStatement := by
  intro h
  have hconj := (h 3 (by decide) 2 (by decide) B15KernelCE.U
    B15KernelCE.U_isUnitaryRep B15KernelCE.U_satisfiesB13).2
  have hz1 : (1 : (ZMod 3)ˣ) ≠ B15KernelCE.zUnit := by decide
  have h1 := B15KernelCE.kernel_zero _ B15KernelCE.U_isUnitaryRep
    B15KernelCE.U_satisfiesB13 (1 : (ZMod 3)ˣ) B15KernelCE.zUnit
  have hc := hconj (1 : (ZMod 3)ˣ) B15KernelCE.zUnit
  rw [h1] at hc
  rw [ite_eq_right hz1] at hc
  exact one_ne_zero hc

end B15KernelSection

section B15RepairSection

namespace B15KernelRepair

open scoped Matrix
open Qatlib.Foundations.PureStateMath (QState Ket Inner ApplyGate)
open Qatlib.Concepts.ChannelTheory.Stinespring (IsUnitaryRep)

/-- Computational basis state with integer label `m` on `n` qubits, indexed by `Fin (2 ^ n)`
(verbatim from `c011`: `labelKet n 0` is the all-zero state `|0^n⟩`). -/
def labelKet (n m : ℕ) : QState (Fin (2 ^ n)) :=
  Ket (⟨m % (2 ^ n), Nat.mod_lt m (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))

/-- Eq. (B13) `D_x |z⟩ = |x ∘ z mod p⟩` on residue labels `z : ZMod p` (integer labels `0, ..., p-1`),
with `∘` read as multiplication modulo `p` (p.9 modular multiplication remark, anchor `p9-1`). -/
def SatisfiesB13 (p n : ℕ) (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ (x : (ZMod p)ˣ) (z : ZMod p),
    ApplyGate (U x) (labelKet n (ZMod.val z)) =
      labelKet n (ZMod.val ((x : ZMod p) * z))

/-- Canonical left-invariant covariant quantum kernel of Eq. (2) and Eq. (B3):
`K(x, z) = |⟨ψ| D_x^† D_z |ψ⟩|²`, with `ᴴ` for `†` and complex modulus squared `‖·‖ ^ 2`. -/
noncomputable def covKernel {α : Type*} {d : ℕ}
    (D : α → Matrix (Fin d) (Fin d) ℂ) (ψ : QState (Fin d)) (x z : α) : ℝ :=
  ‖Inner ψ (((D x)ᴴ * D z) *ᵥ ψ)‖ ^ 2

/-- Proposed repair `r011` of `c011` (a new candidate target proposed by this repository, not a
printed theorem of the paper and not replacing `SourceD01N73C011.Candidate`): keep every premise
of `c011` on `p`, `n`, and `U` unchanged, and change only the fiducial basis-state label from `0`
to a nonzero group element residue label `ZMod.val (u : ZMod p)` for `u : (ZMod p)ˣ`. The kernel
on `x, z ∈ ℤ_p^*` is then the Kronecker delta (`K = δ`, identity kernel matrix). -/
def B15UnitBasisKernelStatement : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (n : ℕ), n = Nat.clog 2 p →
      ∀ (U : (ZMod p)ˣ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        IsUnitaryRep U → SatisfiesB13 p n U →
          ∀ (u x z : (ZMod p)ˣ),
            covKernel U (labelKet n (ZMod.val (u : ZMod p))) x z =
              if x = z then (1 : ℝ) else 0

end B15KernelRepair

open scoped Matrix
open B15KernelRepair (labelKet covKernel)
open Qatlib.Foundations.PureStateMath (Ket Inner inner_ket_ket inner_mulVec_left_rect)

/-- Repair of Eq. (B15) (`c011` restricted coverage): for any nonzero group basis state
`|u⟩` with `u ∈ ℤ_p^*`, the covariant kernel reduces to `K(x, z) = δ_{x, z}`. -/
theorem b15_unit_basis_identity_kernel : B15KernelRepair.B15UnitBasisKernelStatement := by
  intro p hp n hn U _hU hB13 u x z
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2n : p ≤ 2 ^ n := by
    rw [hn]
    exact Nat.le_pow_clog (by decide : (1 : ℕ) < 2) p
  have hval_lt (w : (ZMod p)ˣ) : ZMod.val ((w : ZMod p) * (u : ZMod p)) < 2 ^ n :=
    lt_of_lt_of_le (ZMod.val_lt ((w : ZMod p) * (u : ZMod p))) hp2n
  have hket (w : (ZMod p)ˣ) :
      labelKet n (ZMod.val ((w : ZMod p) * (u : ZMod p))) =
        Ket (⟨ZMod.val ((w : ZMod p) * (u : ZMod p)), hval_lt w⟩ : Fin (2 ^ n)) := by
    unfold labelKet
    congr 1
    apply Fin.val_injective
    exact Nat.mod_eq_of_lt (hval_lt w)
  have hx' : U x *ᵥ labelKet n (ZMod.val (u : ZMod p)) =
      labelKet n (ZMod.val ((x : ZMod p) * (u : ZMod p))) :=
    hB13 x (u : ZMod p)
  have hz' : U z *ᵥ labelKet n (ZMod.val (u : ZMod p)) =
      labelKet n (ZMod.val ((z : ZMod p) * (u : ZMod p))) :=
    hB13 z (u : ZMod p)
  have hiff :
      (⟨ZMod.val ((x : ZMod p) * (u : ZMod p)), hval_lt x⟩ : Fin (2 ^ n)) =
        ⟨ZMod.val ((z : ZMod p) * (u : ZMod p)), hval_lt z⟩ ↔ x = z := by
    constructor
    · intro hfin
      have hval : ZMod.val ((x : ZMod p) * (u : ZMod p)) =
          ZMod.val ((z : ZMod p) * (u : ZMod p)) := congrArg Fin.val hfin
      have hmul : (x : ZMod p) * (u : ZMod p) = (z : ZMod p) * (u : ZMod p) :=
        ZMod.val_injective p hval
      exact Units.ext (u.isUnit.mul_right_cancel hmul)
    · intro hxz
      subst hxz
      rfl
  have hinner :
      Inner (labelKet n (ZMod.val (u : ZMod p)))
        (((U x)ᴴ * U z) *ᵥ labelKet n (ZMod.val (u : ZMod p))) =
        (if x = z then (1 : ℂ) else 0) := by
    rw [← Matrix.mulVec_mulVec, ← inner_mulVec_left_rect, hx', hz', hket x, hket z,
      inner_ket_ket]
    simp only [hiff]
  unfold covKernel
  rw [hinner]
  by_cases hxz : x = z
  · simp [hxz]
  · simp [hxz]

end B15RepairSection

section B13ErratumSection

namespace B13Erratum

/-- Literal reading of Eq. (B13) `D_x |z⟩ = |x ∘ z mod p⟩` on all `2^n` computational basis states
with non-negative integer labels `z ∈ {0, …, 2^n - 1}`, indexed by `j : Fin (2^n)` via `j.val`.
`∘` is read as modular multiplication `(x * z) % p` and the rule is linearly extended to the whole
space `ℂ^(2^n)`, giving `M_x = ∑ z : Fin (2^n), |(x * z.val) % p⟩⟨z|`: column `j` has its single
nonzero entry `1` in row `i` exactly when `i.val = (x * j.val) % p`. -/
noncomputable def b13Matrix (p n x : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = (x * (j : ℕ)) % p then 1 else 0

/-- Erratum obligation for Eq. (B13) as the claimed regular representation of `ℤ_p^*` on `n` qubits
(`D_x ∈ U(2^n)` required by Appendix B item 1, anchor `p6-13`; `n = ⌈log₂(p)⌉`, anchor `p8-9`;
representation wording, anchor `p8-13`; Eq. (B13), anchor `p8-14`; modular multiplication circuit
remark, anchor `p9-1`).
For every odd prime `p`, `n = ⌈log₂ p⌉`, and every group element label `x ∈ ℤ_p^* = {1, …, p - 1}`,
the literal matrix `M_x` is neither a unitary matrix in `U(2^n)` nor an injective linear map on
`ℂ^(2^n)`. -/
def EqB13LiteralDefectStatement : Prop :=
  ∀ (p n x : ℕ), Nat.Prime p → Odd p →
    n = ⌈Real.logb 2 (p : ℝ)⌉₊ →
    1 ≤ x → x < p →
    b13Matrix p n x ∉ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
      ¬ Function.Injective (Matrix.mulVec (b13Matrix p n x))

end B13Erratum

namespace B13Erratum

/-- Confirmed boundary defect (`e005`): for every odd prime `p`, `n = ⌈log₂ p⌉`, and `1 ≤ x < p`,
the literal Eq. (B13) matrix on `ℂ^{2^n}` collapses `|0⟩` and `|p⟩` onto `|0⟩`, so it is
neither unitary (`∉ U(2^n)`) nor injective. -/
private theorem eqB13_literal_not_unitary_or_injective : B13Erratum.EqB13LiteralDefectStatement := by
  intro p n x hp hodd hn _hx1 _hxp
  have hp2 : 2 ≤ p := hp.two_le
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog : Real.logb 2 (p : ℝ) ≤ (n : ℝ) := by
    rw [hn]
    exact Nat.le_ceil _
  have hle_rpow :=
    (Real.logb_le_iff_le_rpow (b := 2) (by norm_num : (1 : ℝ) < 2) hppos).mp hlog
  rw [Real.rpow_natCast] at hle_rpow
  have hple : p ≤ 2 ^ n := by exact_mod_cast hle_rpow
  have hpne : p ≠ 2 ^ n := by
    intro h
    subst h
    cases n with
    | zero => simp at hp2
    | succ k =>
        have h2 : (2 ^ (k + 1)) % 2 = 0 := by
          rw [pow_succ, Nat.mul_comm]
          exact Nat.mul_mod_right 2 (2 ^ k)
        omega
  have hplt : p < 2 ^ n := lt_of_le_of_ne hple hpne
  have hnotinj : ¬ Function.Injective (Matrix.mulVec (b13Matrix p n x)) := by
    intro hinj
    have hab : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ≠ ⟨p, hplt⟩ := by
      intro h
      have hval : (0 : ℕ) = p := congrArg Fin.val h
      omega
    have hcol : Matrix.mulVec (b13Matrix p n x) (Pi.single ⟨0, Nat.two_pow_pos n⟩ 1) =
        Matrix.mulVec (b13Matrix p n x) (Pi.single ⟨p, hplt⟩ 1) := by
      simp only [Matrix.mulVec_single_one]
      funext i
      simp only [Matrix.col_apply, b13Matrix, Matrix.of_apply]
      simp
    have huv : Pi.single (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) (1 : ℂ) =
        Pi.single (⟨p, hplt⟩ : Fin (2 ^ n)) 1 := hinj hcol
    have h1 := congrFun huv ⟨0, Nat.two_pow_pos n⟩
    simp [Pi.single_apply, Fin.ext_iff] at h1
    omega
  refine ⟨?_, hnotinj⟩
  intro hmem
  have hIsUnit : IsUnit (b13Matrix p n x) :=
    ⟨⟨b13Matrix p n x, star (b13Matrix p n x), hmem.2, hmem.1⟩, rfl⟩
  exact hnotinj (Matrix.mulVec_injective_of_isUnit hIsUnit)

end B13Erratum

/-- Confirmed boundary defect (`e005`): re-exported at paper namespace level. -/
theorem eqB13_literal_not_unitary_or_injective : B13Erratum.EqB13LiteralDefectStatement :=
  B13Erratum.eqB13_literal_not_unitary_or_injective

end B13ErratumSection

section SPSAErratumSection

namespace SPSAErratum

/-- Literal line 10 parameter update `λ_{i+1} = λ_i - (a_i/(2 c_i)) [F_+ - F_-]`,
where the bracketed objective difference is a scalar and the update moves along `1_q`. -/
noncomputable def litUpdate {q : ℕ} (lam : Fin q → ℝ) (a c Fp Fm : ℝ) : Fin q → ℝ :=
  lam - (a / (2 * c) * (Fp - Fm)) • (fun _ => (1 : ℝ))

/-- Standard SPSA parameter update with componentwise inverse perturbation
`λ_{i+1} = λ_i - (a_i/(2 c_i)) [F_+ - F_-] (Δ_1^{-1}, …, Δ_q^{-1})ᵀ` from Spall (1992) [49]. -/
noncomputable def spsaUpdate {q : ℕ} (lam : Fin q → ℝ) (a c Fp Fm : ℝ) (Δ : Fin q → ℝ) : Fin q → ℝ :=
  lam - (a / (2 * c) * (Fp - Fm)) • (fun k => (Δ k)⁻¹)

/-- Erratum obligation for Algorithm 1 line 10 (anchors `p11-6`, `p11-7`).
First conjunct: exact algebraic difference `Δλ_lit - Δλ_SPSA = -(a_i/(2 c_i))(F_+ - F_-) · (1_q - Δ)`
for Rademacher `Δ ∈ {-1, 1}^q` and `c_i ≠ 0`.
Second conjunct: whenever `a_i ≠ 0`, `c_i ≠ 0`, `F_+ ≠ F_-` and some `Δ_k = -1`, the literal
update output differs from the standard SPSA update output. -/
def Alg1SPSADiscrepancyStatement : Prop :=
  (∀ (q : ℕ) (lam : Fin q → ℝ) (a c Fp Fm : ℝ) (Δ : Fin q → ℝ),
      c ≠ 0 → (∀ k, Δ k = 1 ∨ Δ k = -1) →
      litUpdate lam a c Fp Fm - spsaUpdate lam a c Fp Fm Δ =
        (-(a / (2 * c)) * (Fp - Fm)) • (fun k => (1 : ℝ) - Δ k)) ∧
    (∀ (q : ℕ) (lam : Fin q → ℝ) (a c Fp Fm : ℝ) (Δ : Fin q → ℝ),
      a ≠ 0 → c ≠ 0 → Fp ≠ Fm → (∀ k, Δ k = 1 ∨ Δ k = -1) → (∃ k, Δ k = -1) →
      litUpdate lam a c Fp Fm ≠ spsaUpdate lam a c Fp Fm Δ)

end SPSAErratum

open SPSAErratum

/-- Confirmed erratum (`e006`) on Algorithm 1 line 10 (p. 11): omitting the coordinatewise
factor `Δ_k⁻¹` shifts every coordinate identically along `1_q`, differing from standard SPSA
by `-(a/(2c))(F_+ - F_-)(1_q - Δ)` (nonzero whenever `a, c ≠ 0`, `F_+ ≠ F_-`, and some `Δ_k = -1`). -/
theorem alg1_spsa_literal_update_differs : SPSAErratum.Alg1SPSADiscrepancyStatement := by
  constructor
  · intro q lam a c Fp Fm Δ _hc hΔ
    funext k
    have hinv : (Δ k)⁻¹ = Δ k := by
      rcases hΔ k with h | h <;> simp [h]
    simp only [litUpdate, spsaUpdate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hinv]
    ring
  · intro q lam a c Fp Fm Δ ha hc hF _hΔ hex hEq
    obtain ⟨k, hk⟩ := hex
    have hfun := congrFun hEq k
    have hinv : (Δ k)⁻¹ = -1 := by rw [hk]; simp
    simp only [litUpdate, spsaUpdate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hfun
    rw [hinv] at hfun
    have hs : a / (2 * c) * (Fp - Fm) ≠ 0 := by
      apply mul_ne_zero
      · exact div_ne_zero ha (mul_ne_zero two_ne_zero hc)
      · exact sub_ne_zero.mpr hF
    apply hs
    linarith

end SPSAErratumSection

end QatlibQuantumMachineLearning.Papers.CovarQKern21
