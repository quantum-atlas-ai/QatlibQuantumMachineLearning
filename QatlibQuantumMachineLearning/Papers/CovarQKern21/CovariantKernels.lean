module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureDefs
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import QatlibQuantumMachineLearning.Papers.NeuralQK25.NeuralQuantumKernel

@[expose] public section

/-
Formalization of the core covariant quantum kernel framework of Glick et al.,
"Covariant quantum kernels for data with group structure" (arXiv:2105.03406v2):
left- and right-invariant feature maps and kernels (Eqs. (2), (B1)–(B4)),
group invariance and single-variable reduction (pp. 2, 7), doubled-space identity Eq. (B8),
and subgroup-invariant coset collapse (Appendix C, Eqs. (C3)–(C4)).
-/

namespace QatlibQuantumMachineLearning.Papers.CovarQKern21

section LeftKernelSection

namespace LeftKernel

open scoped Matrix

/-- All-zero computational basis state `|0^n⟩` on `n` qubits, indexed by `Fin (2^n)`. -/
noncomputable def zeroKet (n : ℕ) : Fin (2 ^ n) → ℂ :=
  fun i => if i.val = 0 then 1 else 0

/-- Left-invariant feature state `Φ^l(x) = D_x |ψ⟩⟨ψ| D_x†` (Eq. (B1)). -/
noncomputable def leftFeatureState {G : Type*} (n : ℕ)
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ) (x : G) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  D x * QatlibQuantumMachineLearning.Papers.NeuralQK25.pureDensity ψ * (D x)ᴴ

/-- Left-invariant feature map circuit `U^l(x) = D_x V` (p.2 and Appendix B). -/
noncomputable def leftCircuit {G : Type*} (n : ℕ)
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x : G) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  D x * V

/-- Left-invariant covariant quantum kernel identities: trace overlap, Eq. (2) and Eq. (B3)
squared amplitudes, and QKE transition probability of `U^l(x) = D_x V`. -/
def LeftCovariantKernelStatement : Prop :=
  ∀ {G : Type*} [Group G] (n : ℕ)
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ),
    (∀ g, D g ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) →
    D 1 = 1 →
    (∀ g h, D (g * h) = D g * D h) →
    V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ →
    ψ = V *ᵥ zeroKet n →
    ∀ (X : Set G) (x z : G), x ∈ X → z ∈ X →
      Matrix.trace (leftFeatureState n D ψ x * leftFeatureState n D ψ z) =
          ((‖star ψ ⬝ᵥ (((D x)ᴴ * D z) *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) ∧
      ‖star ψ ⬝ᵥ (((D x)ᴴ * D z) *ᵥ ψ)‖ ^ 2 =
          ‖star (zeroKet n) ⬝ᵥ ((Vᴴ * (D x)ᴴ * D z * V) *ᵥ zeroKet n)‖ ^ 2 ∧
      ‖star ψ ⬝ᵥ (((D x)ᴴ * D z) *ᵥ ψ)‖ ^ 2 =
          ‖star (zeroKet n) ⬝ᵥ
            (((leftCircuit n D V x)ᴴ * leftCircuit n D V z) *ᵥ zeroKet n)‖ ^ 2

end LeftKernel

open scoped Matrix

namespace LeftKernel

open QatlibQuantumMachineLearning.Papers.NeuralQK25

private lemma trace_pureDensity_mul_normSq {d : ℕ} (u v : Fin d → ℂ) :
    Matrix.trace (pureDensity u * pureDensity v) =
      ((‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have htr : Matrix.trace (pureDensity u * pureDensity v) =
      stateInner u v * starRingEnd ℂ (stateInner u v) := by
    unfold pureDensity stateInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hinner : stateInner u v = star u ⬝ᵥ v := rfl
  rw [htr, hinner, Complex.mul_conj', Complex.ofReal_pow]

private lemma mul_pureDensity_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ : Fin d → ℂ) : A * pureDensity ψ * Aᴴ = pureDensity (A *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec_apply_eq_sum, map_sum, map_mul, ← starRingEnd_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma pureState_overlap_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) :
    star (A *ᵥ ψ) ⬝ᵥ (B *ᵥ ψ) = star ψ ⬝ᵥ ((Aᴴ * B) *ᵥ ψ) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

end LeftKernel

/-- Eqs. (2), (B1), (B3) and p. 2: left-invariant covariant feature state and kernel identities
for `Φ^l(x) = D_x |ψ⟩⟨ψ| D_x†` and `U^l(x) = D_x V`. -/
theorem left_covariant_kernel_identities : LeftKernel.LeftCovariantKernelStatement := by
  intro G _ n D V ψ _ _ _ _ hψ X x z _ _
  have h1 := LeftKernel.pureState_overlap_eq (D x) (D z) ψ
  have h2 : star ψ ⬝ᵥ (((D x)ᴴ * D z) *ᵥ ψ) =
      star (LeftKernel.zeroKet n) ⬝ᵥ
        ((Vᴴ * (D x)ᴴ * D z * V) *ᵥ LeftKernel.zeroKet n) := by
    conv_lhs => rw [hψ]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h3 : star ψ ⬝ᵥ (((D x)ᴴ * D z) *ᵥ ψ) =
      star (LeftKernel.zeroKet n) ⬝ᵥ
        (((LeftKernel.leftCircuit n D V x)ᴴ *
          LeftKernel.leftCircuit n D V z) *ᵥ LeftKernel.zeroKet n) := by
    rw [h2]
    simp only [LeftKernel.leftCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simp only [LeftKernel.leftFeatureState]
    rw [LeftKernel.mul_pureDensity_conjTranspose,
      LeftKernel.mul_pureDensity_conjTranspose,
      LeftKernel.trace_pureDensity_mul_normSq, h1]
  · rw [h2]
  · rw [h3]

end LeftKernelSection

section RightKernelSection

universe u

open scoped Matrix


namespace RightKernel

open Qatlib.Foundations.PureStateMath (Reg ZeroStr QState Inner)

/-- All-zero computational basis ket `|0^n⟩` on `n` qubits. -/
noncomputable def zeroState (n : ℕ) : QState (Reg n) :=
  fun j => if j = ZeroStr n then 1 else 0

/-- Pure-state density matrix `|ψ⟩⟨ψ|`. -/
noncomputable def densityOf {n : ℕ} (ψ : QState (Reg n)) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- Fiducial state `|ψ⟩ = V|0^n⟩` prepared from `|0^n⟩` by circuit `V`. -/
noncomputable def fiducialState {n : ℕ} (V : Matrix (Reg n) (Reg n) ℂ) : QState (Reg n) :=
  V *ᵥ zeroState n

/-- Right-invariant feature state `Φ^r(x) = D_x† |ψ⟩⟨ψ| D_x` (Eq. (B2)). -/
noncomputable def phiR {G : Type u} {n : ℕ} (D : G → Matrix (Reg n) (Reg n) ℂ)
    (ψ : QState (Reg n)) (x : G) : Matrix (Reg n) (Reg n) ℂ :=
  (D x)ᴴ * densityOf ψ * D x

/-- Right-invariant feature map circuit `U^r(x) = D_x† V` (Appendix B, p. 7). -/
noncomputable def circuitR {G : Type u} {n : ℕ} (D : G → Matrix (Reg n) (Reg n) ℂ)
    (V : Matrix (Reg n) (Reg n) ℂ) (x : G) : Matrix (Reg n) (Reg n) ℂ :=
  (D x)ᴴ * V

/-- Right-invariant kernel `K^r(x,z) = tr[Φ^r(x)Φ^r(z)]` (real Hilbert-Schmidt pairing). -/
noncomputable def kernelR {G : Type u} {n : ℕ} (D : G → Matrix (Reg n) (Reg n) ℂ)
    (ψ : QState (Reg n)) (x z : G) : ℝ :=
  (Matrix.trace (phiR D ψ x * phiR D ψ z)).re

/-- Covariant quantum kernels (arXiv:2105.03406v2), Appendix B right-invariant kernel (B2), (B4)
and feature map circuit `U^r(x) = D_x† V`, together with transition probability Eq. (1) for `U^r`.
For a unitary representation `D` of `G` on `n` qubits and a unitary preparation circuit `V`,
for all `x, z`:
`K^r(x,z) = |⟨ψ|D_x D_z†|ψ⟩|² = |⟨0^n|V† D_x D_z† V|0^n⟩|²`
and `K^r(x,z) = |⟨0^n|(U^r(x))† U^r(z)|0^n⟩|²`. -/
def RightCovariantKernelStatement : Prop :=
  ∀ (G : Type u) [Group G] (n : ℕ) (D : G → Matrix (Reg n) (Reg n) ℂ)
    (V : Matrix (Reg n) (Reg n) ℂ),
    (∀ g : G, D g ∈ Matrix.unitaryGroup (Reg n) ℂ) →
    (∀ g h : G, D (g * h) = D g * D h) →
    D 1 = 1 →
    (∀ g : G, D (g⁻¹) = (D g)ᴴ) →
    V ∈ Matrix.unitaryGroup (Reg n) ℂ →
    ∀ x z : G,
      kernelR D (fiducialState V) x z =
          ‖Inner (fiducialState V) ((D x * (D z)ᴴ) *ᵥ fiducialState V)‖ ^ 2 ∧
      kernelR D (fiducialState V) x z =
          ‖Inner (zeroState n) ((Vᴴ * D x * (D z)ᴴ * V) *ᵥ zeroState n)‖ ^ 2 ∧
      kernelR D (fiducialState V) x z =
          ‖Inner (zeroState n) (((circuitR D V x)ᴴ * circuitR D V z) *ᵥ zeroState n)‖ ^ 2

end RightKernel

open scoped Matrix

open Qatlib.Foundations.PureStateMath (Reg QState Inner inner_mulVec_left_rect)

section Helpers


namespace RightKernel

private theorem kernelTraceInnerSq {n : ℕ}
    (A B : Matrix (Reg n) (Reg n) ℂ) (ψ : QState (Reg n)) :
    (Matrix.trace ((Aᴴ * densityOf ψ * A) * (Bᴴ * densityOf ψ * B))).re =
      ‖Inner ψ ((A * Bᴴ) *ᵥ ψ)‖ ^ 2 := by
  have hphi (M : Matrix (Reg n) (Reg n) ℂ) :
      Mᴴ * densityOf ψ * M =
        Matrix.vecMulVec (Mᴴ *ᵥ ψ) (star (Mᴴ *ᵥ ψ)) := by
    have hd : densityOf ψ = Matrix.vecMulVec ψ (star ψ) := rfl
    rw [hd, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose]
  have hinner :
      Inner (Aᴴ *ᵥ ψ) (Bᴴ *ᵥ ψ) = Inner ψ ((A * Bᴴ) *ᵥ ψ) := by
    rw [inner_mulVec_left_rect, Matrix.conjTranspose_conjTranspose,
      Matrix.mulVec_mulVec]
  have hswap : (Aᴴ *ᵥ ψ) ⬝ᵥ star (Bᴴ *ᵥ ψ) =
      star (star (Aᴴ *ᵥ ψ) ⬝ᵥ (Bᴴ *ᵥ ψ)) := by
    simp [dotProduct]
  have hc : (star (Aᴴ *ᵥ ψ) ⬝ᵥ (Bᴴ *ᵥ ψ)) *
      star (star (Aᴴ *ᵥ ψ) ⬝ᵥ (Bᴴ *ᵥ ψ)) =
      ((‖Inner (Aᴴ *ᵥ ψ) (Bᴴ *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) := by
    have hre : (star (Aᴴ *ᵥ ψ) ⬝ᵥ (Bᴴ *ᵥ ψ)) =
        Inner (Aᴴ *ᵥ ψ) (Bᴴ *ᵥ ψ) := rfl
    rw [hre, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hphi A, hphi B, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, hswap, hc, Complex.ofReal_re, hinner]

private theorem circuitKernelEq {G : Type u} {n : ℕ}
    (D : G → Matrix (Reg n) (Reg n) ℂ) (V : Matrix (Reg n) (Reg n) ℂ)
    (x z : G) :
    (circuitR D V x)ᴴ * circuitR D V z = Vᴴ * D x * (D z)ᴴ * V := by
  simp only [circuitR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    mul_assoc]

end RightKernel

end Helpers

open RightKernel

/-- Eqs. (B2), (B4) and p. 7: right-invariant covariant feature state and kernel identities
for `Φ^r(x) = D_x† |ψ⟩⟨ψ| D_x` and `U^r(x) = D_x† V`. -/
theorem right_covariant_kernel_identities : RightKernel.RightCovariantKernelStatement.{u} := by
  intro G _ n D V _ _ _ _ _ x z
  have h1 : kernelR D (fiducialState V) x z =
      ‖Inner (fiducialState V) ((D x * (D z)ᴴ) *ᵥ fiducialState V)‖ ^ 2 :=
    kernelTraceInnerSq (D x) (D z) (fiducialState V)
  have h2 :
      Inner (fiducialState V) ((D x * (D z)ᴴ) *ᵥ fiducialState V) =
        Inner (zeroState n) ((Vᴴ * D x * (D z)ᴴ * V) *ᵥ zeroState n) := by
    unfold fiducialState
    rw [inner_mulVec_left_rect]
    simp only [Matrix.mulVec_mulVec, mul_assoc]
  refine ⟨h1, ?_, ?_⟩
  · simpa only [h2] using h1
  · simpa only [circuitKernelEq, h2] using h1

end RightKernelSection

section LeftInvarianceSection

universe u

/-!
# Left-invariant covariant quantum kernel properties (SourceD01N73, c003)

Source: Glick et al., "Covariant quantum kernels for data with group structure",
arXiv:2105.03406v2, p. 2 (`p2-4`), p. 7 Eq. (B3) and the paragraph after Eqs. (B3)-(B4)
(`p7-8`, `p7-11`, `p7-12`).

`leftKernel n D ψ x z` is `K^l(x, z) = |<ψ| D_x^† D_z |ψ>|^2` from Eq. (B3).
`fl n D ψ g` is `f^l(g) = K^l(g, 1)`, abbreviated `l(g)` by the authors on p. 7.
`Candidate` states the asserted left invariance (with the printed intermediate chain)
and the identity-element reduction `K^l(x, z) = K^l(z^{-1} x, 1) = f^l(z^{-1} x)`.
-/

namespace LeftInvariance

open Matrix
open scoped Matrix
open Qatlib.Foundations.PureStateMath


/-- Left-invariant covariant kernel `K^l(x, z) = |⟨ψ| D_x^† D_z |ψ⟩|^2` (Eq. (B3)). -/
noncomputable def leftKernel {G : Type u} (n : ℕ)
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : QState (Fin (2 ^ n))) (x z : G) : ℝ :=
  ‖Inner ψ (ApplyGate ((D x)ᴴ * D z) ψ)‖ ^ 2

/-- Single-variable function `f^l(g) = K^l(g, 1)` (also denoted `l(g)` on p. 7). -/
noncomputable def fl {G : Type u} [Group G] (n : ℕ)
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : QState (Fin (2 ^ n))) (g : G) : ℝ :=
  leftKernel n D ψ g 1

/-- Author's assertions on the left-invariant kernel: left invariance for any `g ∈ G`
(with the derivation chain of `p7-11`), reduction to the identity `1 ∈ G`, and recovery
from the single-variable function `f^l` (abbreviated `l`) via `g = z^{-1} x`. -/
def LeftInvarianceStatement : Prop :=
  ∀ {G : Type u} [Group G] (n : ℕ)
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : QState (Fin (2 ^ n))),
    Normalized ψ →
    (∀ g h : G, D (g * h) = D g * D h) →
    D 1 = 1 →
    (∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1) →
      (∀ g x z : G,
        leftKernel n D ψ (g * x) (g * z) =
            ‖Inner ψ (ApplyGate ((D x)ᴴ * (D g)ᴴ * D g * D z) ψ)‖ ^ 2 ∧
          ‖Inner ψ (ApplyGate ((D x)ᴴ * (D g)ᴴ * D g * D z) ψ)‖ ^ 2 =
            ‖Inner ψ (ApplyGate ((D x)ᴴ * D z) ψ)‖ ^ 2 ∧
          ‖Inner ψ (ApplyGate ((D x)ᴴ * D z) ψ)‖ ^ 2 = leftKernel n D ψ x z) ∧
      (∀ x z : G, leftKernel n D ψ x z = leftKernel n D ψ (z⁻¹ * x) 1) ∧
      (∀ x z : G, leftKernel n D ψ x z = fl n D ψ (z⁻¹ * x))

end LeftInvariance

open Matrix
open scoped Matrix
open Qatlib.Foundations.PureStateMath
open LeftInvariance

/-- Page 2 and p. 7 (after Eqs. (B3)–(B4)): left group invariance `K^l(gx, gz) = K^l(x, z)`
and single-variable reduction `K^l(x, z) = K^l(z⁻¹ x, 1) = f^l(z⁻¹ x)`. -/
theorem left_covariant_kernel_invariance_and_reduction : LeftInvariance.LeftInvarianceStatement.{u} := by
  intro G _ n D ψ _hψ hmul _h1 hunit
  have hchain : ∀ g x z : G,
      leftKernel n D ψ (g * x) (g * z) =
          ‖Inner ψ (ApplyGate ((D x)ᴴ * (D g)ᴴ * D g * D z) ψ)‖ ^ 2 ∧
        ‖Inner ψ (ApplyGate ((D x)ᴴ * (D g)ᴴ * D g * D z) ψ)‖ ^ 2 =
          ‖Inner ψ (ApplyGate ((D x)ᴴ * D z) ψ)‖ ^ 2 ∧
        ‖Inner ψ (ApplyGate ((D x)ᴴ * D z) ψ)‖ ^ 2 = leftKernel n D ψ x z := by
    intro g x z
    have hDg : (D g)ᴴ * D g = 1 := (hunit g).1
    have hmat0 : (D (g * x))ᴴ * D (g * z) = (D x)ᴴ * (D g)ᴴ * D g * D z := by
      rw [hmul g x, hmul g z, Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    have hmat1 : (D x)ᴴ * (D g)ᴴ * D g * D z = (D x)ᴴ * D z := by
      calc (D x)ᴴ * (D g)ᴴ * D g * D z
          = (D x)ᴴ * ((D g)ᴴ * D g) * D z := by simp only [mul_assoc]
        _ = (D x)ᴴ * 1 * D z := by rw [hDg]
        _ = (D x)ᴴ * D z := by rw [mul_one]
    have e1 : leftKernel n D ψ (g * x) (g * z) =
        ‖Inner ψ (ApplyGate ((D x)ᴴ * (D g)ᴴ * D g * D z) ψ)‖ ^ 2 := by
      simp only [leftKernel]
      rw [hmat0]
    have e2 : ‖Inner ψ (ApplyGate ((D x)ᴴ * (D g)ᴴ * D g * D z) ψ)‖ ^ 2 =
        ‖Inner ψ (ApplyGate ((D x)ᴴ * D z) ψ)‖ ^ 2 := by
      rw [hmat1]
    have e3 : ‖Inner ψ (ApplyGate ((D x)ᴴ * D z) ψ)‖ ^ 2 = leftKernel n D ψ x z := rfl
    exact ⟨e1, e2, e3⟩
  have hK : ∀ g x z : G, leftKernel n D ψ (g * x) (g * z) = leftKernel n D ψ x z := by
    intro g x z
    exact ((hchain g x z).1.trans (hchain g x z).2.1).trans (hchain g x z).2.2
  have hinv : ∀ x z : G, leftKernel n D ψ x z = leftKernel n D ψ (z⁻¹ * x) 1 := by
    intro x z
    have h := hK z⁻¹ x z
    rw [inv_mul_cancel] at h
    exact h.symm
  refine ⟨hchain, hinv, ?_⟩
  intro x z
  simpa only [fl] using hinv x z

end LeftInvarianceSection

section RightInvarianceSection

namespace RightInvariance

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath

/-- Squared modulus `|<psi|M|psi>|^2` of the matrix expectation value. -/
noncomputable def ampSq {n : ℕ} (ψ : Fin (2 ^ n) → ℂ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  Complex.normSq (dotProduct (star ψ) (Matrix.mulVec M ψ))

/-- Right-invariant covariant kernel `K^r(x,z) = |<psi|D_x D_z^dagger|psi>|^2` from Eq. (B4). -/
noncomputable def kernelR {G : Type} {n : ℕ}
    (D : G → Operator (2 ^ n)) (ψ : Fin (2 ^ n) → ℂ) (x z : G) : ℝ :=
  ampSq ψ (D x * (D z).conjTranspose)

/-- Single-variable function `f^r(g) := K^r(g, 1)`. -/
noncomputable def kernelR1 {G : Type} [Group G] {n : ℕ}
    (D : G → Operator (2 ^ n)) (ψ : Fin (2 ^ n) → ℂ) (g : G) : ℝ :=
  kernelR D ψ g 1

/-- Right-invariance, identity reduction, and single-variable recovery for `K^r` (p.7, p7-11). -/
def RightInvarianceStatement : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ) (D : G → Operator (2 ^ n)) (ψ : Fin (2 ^ n) → ℂ),
    IsUnitaryRep D →
      (∀ x z g : G,
          kernelR D ψ (x * g) (z * g)
              = ampSq ψ (D x * D g * (D g).conjTranspose * (D z).conjTranspose)
            ∧ ampSq ψ (D x * D g * (D g).conjTranspose * (D z).conjTranspose)
              = ampSq ψ (D x * (D z).conjTranspose)
            ∧ ampSq ψ (D x * (D z).conjTranspose) = kernelR D ψ x z)
        ∧ (∀ x z : G, kernelR D ψ x z = kernelR D ψ (x * z⁻¹) 1)
        ∧ (∀ x z : G, kernelR D ψ x z = kernelR1 D ψ (x * z⁻¹))

end RightInvariance

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath

/-- Page 7 (after Eqs. (B3)–(B4)): right group invariance `K^r(xg, zg) = K^r(x, z)`
and single-variable reduction `K^r(x, z) = K^r(x z⁻¹, 1) = f^r(x z⁻¹)`. -/
theorem right_covariant_kernel_invariance_and_reduction : RightInvariance.RightInvarianceStatement := by
  intro G instG n D ψ hD
  have hUnit : ∀ g : G, (D g).conjTranspose * D g = 1 ∧ D g * (D g).conjTranspose = 1 :=
    fun g => hD.1 g
  have hOne : D 1 = 1 := hD.2.1
  have hMul : ∀ g h : G, D (g * h) = D g * D h := hD.2.2
  have hInv : ∀ z : G, D z⁻¹ = (D z).conjTranspose := by
    intro z
    have h1 : D z * D z⁻¹ = 1 := by
      rw [← hMul z z⁻¹, mul_inv_cancel, hOne]
    have hleft : (D z).conjTranspose * D z = 1 := (hUnit z).1
    have hcon := congrArg (fun M => (D z).conjTranspose * M) h1
    simpa only [← Matrix.mul_assoc, hleft, one_mul, mul_one] using hcon
  refine ⟨?_, ?_, ?_⟩
  · intro x z g
    have hm1 : D (x * g) * (D (z * g)).conjTranspose
        = D x * D g * (D g).conjTranspose * (D z).conjTranspose := by
      rw [hMul x g, hMul z g, Matrix.conjTranspose_mul]
      exact (Matrix.mul_assoc _ _ _).symm
    have hm2 : D x * D g * (D g).conjTranspose * (D z).conjTranspose
        = D x * (D z).conjTranspose := by
      rw [Matrix.mul_assoc (D x) (D g) (D g).conjTranspose, (hUnit g).2, mul_one]
    have hL : RightInvariance.kernelR D ψ (x * g) (z * g)
        = RightInvariance.ampSq ψ
            (D x * D g * (D g).conjTranspose * (D z).conjTranspose) := by
      show RightInvariance.ampSq ψ (D (x * g) * (D (z * g)).conjTranspose)
          = RightInvariance.ampSq ψ
              (D x * D g * (D g).conjTranspose * (D z).conjTranspose)
      exact congrArg (RightInvariance.ampSq ψ) hm1
    exact ⟨hL, congrArg (RightInvariance.ampSq ψ) hm2, rfl⟩
  · intro x z
    show RightInvariance.ampSq ψ (D x * (D z).conjTranspose)
        = RightInvariance.ampSq ψ (D (x * z⁻¹) * (D 1).conjTranspose)
    apply congrArg (RightInvariance.ampSq ψ)
    rw [hOne, Matrix.conjTranspose_one, mul_one, hMul x z⁻¹, hInv z]
  · intro x z
    show RightInvariance.ampSq ψ (D x * (D z).conjTranspose)
        = RightInvariance.ampSq ψ (D (x * z⁻¹) * (D 1).conjTranspose)
    apply congrArg (RightInvariance.ampSq ψ)
    rw [hOne, Matrix.conjTranspose_one, mul_one, hMul x z⁻¹, hInv z]

end RightInvarianceSection

section DoubledSpaceSection

universe u

namespace DoubledSpace

open Matrix
open scoped Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open QatlibQuantumMachineLearning.Papers.NeuralQK25


/-- Equation (B8): left-invariant covariant kernel at the identity as a doubled-space matrix element. -/
def EqB8Statement : Prop :=
  ∀ {G : Type u} [Group G] (n : ℕ)
    (D : G →* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ),
    (∀ g : G, D g⁻¹ = (D g)ᴴ) →
    Normalized ψ →
    ∀ x : G,
      ((‖Inner ψ ((D x)ᴴ *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) =
        Inner
          (tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i)))
          (((D (x⁻¹)) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) *ᵥ
            tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i)))

end DoubledSpace

open Matrix
open scoped Matrix Kronecker
open Qatlib.Foundations.PureStateMath
open QatlibQuantumMachineLearning.Papers.NeuralQK25

/-- Eq. (B8) (pp. 7–8): doubled Hilbert-space representation
`|⟨ψ|D_x†|ψ⟩|² = ⟨ψ, ψ̄| D_{x⁻¹} ⊗ D̄_{x⁻¹} |ψ, ψ̄⟩`. -/
theorem left_kernel_doubled_space_eq :
    DoubledSpace.EqB8Statement.{u} := by
  intro G _ n D ψ hD _ x
  rw [← hD x]
  have hkey : ∀ (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ),
      ((‖Inner ψ (A *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) =
        Inner (tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i)))
          ((A ⊗ₖ A.map (starRingEnd ℂ)) *ᵥ
            tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i))) := by
    intro A ψ
    have hmv : ∀ p : Fin (2 ^ n) × Fin (2 ^ n),
        ((A ⊗ₖ A.map (starRingEnd ℂ)) *ᵥ tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i))) p =
          (A *ᵥ ψ) p.1 * (starRingEnd ℂ) ((A *ᵥ ψ) p.2) := by
      intro p
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.kroneckerMap_apply, Matrix.map_apply,
        tensorVec, map_sum, map_mul, Fintype.sum_prod_type, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have hnorm : ((‖Inner ψ (A *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) =
        Inner ψ (A *ᵥ ψ) * (starRingEnd ℂ) (Inner ψ (A *ᵥ ψ)) := by
      simpa only [Complex.ofReal_pow] using (Complex.mul_conj' (Inner ψ (A *ᵥ ψ))).symm
    rw [hnorm, inner_apply ψ (A *ᵥ ψ), inner_apply]
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    rw [Fintype.sum_mul_sum]
    simp_rw [hmv]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [tensorVec, map_mul, starRingEnd_self_apply]
    ring
  exact hkey (D x⁻¹) ψ

end DoubledSpaceSection

section CosetCollapseSection

universe u

/-!
# Subgroup-invariant fiducial state on left cosets (SourceD01N73, c012)

Source: Glick et al., "Covariant quantum kernels for data with group structure",
arXiv:2105.03406v2, p. 3 (`p3-7`), Eq. (B1) (`p7-3`), Appendix C Eq. (C1) (`p9-12`),
and `p10-3`–`p10-7` (Eq. (C3), unique representing state per coset, Eq. (C4),
and the two-state classifier reduction).
-/

namespace CosetCollapse

open scoped Matrix Pointwise
open Qatlib.Foundations.PureStateMath (QState)
open Qatlib.Foundations.PPTMatrix.OperatorCones (pureState)


/-- Left-invariant covariant feature state `Φ^l(x) = D_x |ψ⟩⟨ψ| D_x^†` (Eq. (B1)),
with `|ψ⟩⟨ψ|` given by `Qatlib.Foundations.PPTMatrix.OperatorCones.pureState ψ`. -/
noncomputable def leftFeature {G : Type u} {n : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : QState (Fin (2 ^ n))) (x : G) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  D x * pureState ψ * (D x)ᴴ

/-- Under strict vector invariance `D_s |ψ⟩ = |ψ⟩` for all `s ∈ S` (Eq. (C3), also `p3-7`),
every element `x` of the left cosets `C_± = c_± S` (Eq. (C1)) satisfies the Eq. (C4)
three-term chain and `D_x |ψ⟩ = D_{c_±} |ψ⟩`, and all feature density matrices in `C_±`
equal the single representative density matrix `D_{c_±} |ψ⟩⟨ψ| D_{c_±}^†` (`p10-5`–`p10-7`). -/
def CosetCollapseStatement : Prop :=
  ∀ {G : Type u} [Group G] (S : Subgroup G) (n : ℕ)
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : QState (Fin (2 ^ n)))
    (cp cm : G),
    (∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1) →
    D 1 = 1 →
    (∀ g h : G, D (g * h) = D g * D h) →
    (∀ s ∈ S, D s *ᵥ ψ = ψ) →
    (∀ s ∈ S,
      D (cp * s) *ᵥ ψ = D cp *ᵥ (D s *ᵥ ψ) ∧
        D cp *ᵥ (D s *ᵥ ψ) = D cp *ᵥ ψ) ∧
    (∀ s ∈ S,
      D (cm * s) *ᵥ ψ = D cm *ᵥ (D s *ᵥ ψ) ∧
        D cm *ᵥ (D s *ᵥ ψ) = D cm *ᵥ ψ) ∧
    (∀ x ∈ cp • (S : Set G), D x *ᵥ ψ = D cp *ᵥ ψ) ∧
    (∀ x ∈ cm • (S : Set G), D x *ᵥ ψ = D cm *ᵥ ψ) ∧
    (∀ x ∈ cp • (S : Set G), leftFeature D ψ x = leftFeature D ψ cp) ∧
    (∀ x ∈ cm • (S : Set G), leftFeature D ψ x = leftFeature D ψ cm)

end CosetCollapse

open scoped Matrix Pointwise

/-- Page 3 and Appendix C Eqs. (C1), (C3)–(C4): subgroup invariance `D_s |ψ⟩ = |ψ⟩`
collapses each left coset `c_± S` to a single feature vector and density matrix. -/
theorem coset_collapse_under_subgroup_invariance : CosetCollapse.CosetCollapseStatement.{u} := by
  intro G _ S n D ψ cp cm _hunit _h1 hmul hinv
  have hstep : ∀ (c s : G), s ∈ S →
      D (c * s) *ᵥ ψ = D c *ᵥ (D s *ᵥ ψ) ∧ D c *ᵥ (D s *ᵥ ψ) = D c *ᵥ ψ := by
    intro c s hs
    refine ⟨?_, ?_⟩
    · rw [hmul c s, ← Matrix.mulVec_mulVec]
    · rw [hinv s hs]
  have hmem : ∀ (c : G), ∀ x ∈ c • (S : Set G), D x *ᵥ ψ = D c *ᵥ ψ := by
    intro c x hx
    obtain ⟨s, hs, hcs⟩ := Set.mem_smul_set.mp hx
    have hcs' : D (c * s) *ᵥ ψ = D c *ᵥ ψ := (hstep c s hs).1.trans (hstep c s hs).2
    have hmul_eq : c * s = x := by simpa only [smul_eq_mul] using hcs
    rw [← hmul_eq]
    exact hcs'
  have hleft : ∀ {c x : G}, D x *ᵥ ψ = D c *ᵥ ψ →
      CosetCollapse.leftFeature D ψ x = CosetCollapse.leftFeature D ψ c := by
    intro c x hx
    have key : ∀ g : G, CosetCollapse.leftFeature D ψ g =
        Matrix.vecMulVec (D g *ᵥ ψ) (star (D g *ᵥ ψ)) := by
      intro g
      unfold CosetCollapse.leftFeature Qatlib.Foundations.PPTMatrix.OperatorCones.pureState
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rw [key x, key c, hx]
  exact ⟨fun s hs => hstep cp s hs,
    fun s hs => hstep cm s hs,
    fun x hx => hmem cp x hx,
    fun x hx => hmem cm x hx,
    fun x hx => hleft (hmem cp x hx),
    fun x hx => hleft (hmem cm x hx)⟩

end CosetCollapseSection

end QatlibQuantumMachineLearning.Papers.CovarQKern21
