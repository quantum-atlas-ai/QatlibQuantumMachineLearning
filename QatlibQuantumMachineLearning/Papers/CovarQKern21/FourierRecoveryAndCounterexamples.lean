module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import QatlibQuantumMachineLearning.Papers.NeuralQK25.NeuralQuantumKernel

@[expose] public section

/-
Non-Abelian Fourier analysis audit of Glick et al. (arXiv:2105.03406v2), Appendix B:
counterexample to Eq. (B10) for multiplicity m_J > 1 (c006 / e001),
exact kernel recovery via Eq. (B7) on doubled-space isotypic blocks (c007),
counterexample to the rank-one projector claim (c008 / e002),
and corrected Hermitian/trace-normalized rank-one projector characterization.
-/

namespace QatlibQuantumMachineLearning.Papers.CovarQKern21

section EqB10Section

/-!
# Covariant quantum kernel non-Abelian Fourier coefficient formula (B10)

Glick et al., "Covariant quantum kernels for data with group structure" (arXiv:2105.03406v2),
Appendix B: Eq. (B3) and `l(g) = K^l(g, 1)` (p. 7), Eq. (B6) and `f̂(J)` matrix size (p. 7),
and Eqs. (B9), (B10), (B11) with the isotypic projector description (p. 8).

For a finite group `G` (the literal setting of `∑_{g ∈ G}` and `|G|` in (B6), (B7), (B11)),
`D` a unitary representation on `n` qubits, and an irreducible unitary representation `piJ`
of dimension `dJ` with character `χ_J(g) = trace (piJ g)`:

* `Π_J` is defined by (B11) on the doubled space of `D ⊗ D̄`.
* `l(g) = K^l(g, 1)` is given by (B3) and `p7-12`.
* Both sides of the target equality act on the space of `D ⊗ D̄` specified for `Π_J` on `p8-5`
  (and used for `D_x ⊗ D̄_x = ∑_J Π_J D_x^J Π_J` on `p8-7`). The `J`-block operator of `R_g = D_g ⊗ D̄_g`
  on that space is `Π_J R_g Π_J`, which on `range Π_J` is `I_{m_J} ⊗ D^J_g` (`D^J_g` itself on the single
  irreducible copy when `m_J = 1`). Both sides are sandwiched by `Π_J`, so equality on the full
  doubled space is equivalent to equality of the operators on `range Π_J`.
  No multiplicity-one (`m_J = 1`) hypothesis or label-set restriction is imposed.
-/

open scoped BigOperators

namespace EqB10

/-- Left-invariant kernel entry `K^l(x, z) = |⟨ψ| D_x^† D_z |ψ⟩|^2` from Eq. (B3). -/
noncomputable def leftKernelB3 {G : Type} {n : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ) (x z : G) : ℝ :=
  Complex.normSq (dotProduct (fun i => star (ψ i))
    (Matrix.mulVec ((D x).conjTranspose * D z) ψ))

/-- Isotypic character projector `Π_J = (d_J / |G|) ∑_{g ∈ G} \overline{χ}_J(g) (D_g ⊗ \overline{D}_g)`
from Eq. (B11), acting on the doubled space of `D ⊗ \overline{D}`. -/
noncomputable def piProjectorB11 {G : Type} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  ((dJ : ℂ) / (Fintype.card G : ℂ)) •
    ∑ g : G, star (Matrix.trace (piJ g)) • Matrix.kronecker (D g) ((D g).map star)

/-- Product vector `|ψ, ψ̄⟩` on the doubled Hilbert space, with components `ψ i * \overline{ψ j}`. -/
def pairConjVec {N : ℕ} (ψ : Fin N → ℂ) : Fin N × Fin N → ℂ :=
  fun p => ψ p.1 * star (ψ p.2)

/-- Unmodified Eq. (B10) statement on the doubled Hilbert space of `D ⊗ D̄` (`p8-3`–`p8-6`),
with `l(g) = K^l(g, 1)` and `Π_J` from (B11), without multiplicity-one hypotheses. -/
def EqB10Statement : Prop :=
  ∀ {G : Type} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ)
    (ψ : Fin (2 ^ n) → ℂ),
    D 1 = 1 →
    (∀ g h : G, D (g * h) = D g * D h) →
    (∀ g : G, (D g).conjTranspose * D g = 1 ∧ D g * (D g).conjTranspose = 1) →
    (0 < dJ) →
    piJ 1 = 1 →
    (∀ g h : G, piJ (g * h) = piJ g * piJ h) →
    (∀ g : G, (piJ g).conjTranspose * piJ g = 1 ∧ piJ g * (piJ g).conjTranspose = 1) →
    (∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • (1 : Matrix (Fin dJ) (Fin dJ) ℂ)) →
    (∑ i : Fin (2 ^ n), star (ψ i) * ψ i) = 1 →
    (∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) •
        (piProjectorB11 D piJ *
          Matrix.kronecker (D g) ((D g).map star) * piProjectorB11 D piJ)) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) •
        (piProjectorB11 D piJ *
          Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
          piProjectorB11 D piJ)

end EqB10

open scoped BigOperators

namespace EqB10CE

open EqB10

/-- Cyclic group of order two, underlying type of the counterexample group. -/
abbrev G0 : Type := Multiplicative (ZMod 2)

/-- The non-identity element of `G0`. -/
abbrev g1 : G0 := Multiplicative.ofAdd (1 : ZMod 2)

/-- Pauli-Z matrix `diag(1, -1)` on the two-dimensional space. -/
noncomputable def sz : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else (-1 : ℂ))

/-- Representation of `G0` decomposing as trivial plus sign, on `C^2`. -/
noncomputable def D0 : G0 → Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ :=
  fun g => if g = 1 then 1 else sz

/-- Trivial one-dimensional representation `piJ` with `dJ = 1`. -/
noncomputable def piJ0 : G0 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1

/-- Normalized state `(3/5, 4/5)` with rational coordinates. -/
noncomputable def psi0 : Fin (2 ^ 1) → ℂ :=
  fun i => if i = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)

private theorem hG_cases : ∀ g : G0, g = 1 ∨ g = g1 := by decide

private theorem hg1_ne : g1 ≠ (1 : G0) := by decide

private theorem hg1_mul : g1 * g1 = (1 : G0) := by decide

private theorem hcardG : Fintype.card G0 = 2 := by decide

private theorem hsz_mul : sz * sz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, sz, Matrix.diagonal]

private theorem hsz_conj : (sz).conjTranspose = sz := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.conjTranspose_apply, sz, Matrix.diagonal]
    split_ifs <;> simp
  · simp [Matrix.conjTranspose_apply, sz, Matrix.diagonal, h, Ne.symm h]

private theorem hD0_off : ∀ (g : G0) (i j : Fin (2 ^ 1)), i ≠ j → D0 g i j = 0 := by
  intro g i j hij
  simp only [D0]
  split_ifs with hg
  · exact Matrix.one_apply_ne hij
  · simp [sz, Matrix.diagonal, hij]

private theorem hD0_1 : D0 1 = 1 := by simp [D0]

private theorem hD0_mul : ∀ g h : G0, D0 (g * h) = D0 g * D0 h := by
  intro g h
  rcases hG_cases g with rfl | rfl <;> rcases hG_cases h with rfl | rfl
  · simp [D0]
  · simp [D0]
  · simp [D0]
  · rw [hg1_mul]
    simpa [D0, hg1_ne] using hsz_mul.symm

private theorem hD0_unit : ∀ g : G0, (D0 g).conjTranspose * D0 g = 1 ∧
    D0 g * (D0 g).conjTranspose = 1 := by
  intro g
  rcases hG_cases g with rfl | rfl
  · simp [D0]
  · change sz.conjTranspose * sz = 1 ∧ sz * sz.conjTranspose = 1
    rw [hsz_conj]
    exact ⟨hsz_mul, hsz_mul⟩

private theorem hpiJ_1 : piJ0 1 = 1 := rfl

private theorem hpiJ_mul : ∀ g h : G0, piJ0 (g * h) = piJ0 g * piJ0 h := by
  intro g h
  simp [piJ0]

private theorem hpiJ_unit : ∀ g : G0, (piJ0 g).conjTranspose * piJ0 g = 1 ∧
    piJ0 g * (piJ0 g).conjTranspose = 1 := by
  intro g
  simp [piJ0]

private theorem hpiJ_schur : ∀ M : Matrix (Fin 1) (Fin 1) ℂ,
    (∀ g : G0, M * piJ0 g = piJ0 g * M) → ∃ c : ℂ, M = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro M _hcomm
  refine ⟨M 0 0, ?_⟩
  ext i j
  rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  simp

private theorem hpsi_norm : (∑ i : Fin (2 ^ 1), star (psi0 i) * psi0 i) = 1 := by
  show (∑ i : Fin 2, star (psi0 i) * psi0 i) = 1
  rw [Fin.sum_univ_two]
  norm_num [psi0]

private theorem hsumG (f : G0 → ℂ) : ∑ g : G0, f g = f 1 + f g1 := by
  rw [show (Finset.univ : Finset G0) = {1, g1} from by decide]
  exact Finset.sum_pair hg1_ne.symm

private theorem hPi_off : ∀ a b : Fin (2 ^ 1) × Fin (2 ^ 1), a ≠ b →
    piProjectorB11 D0 piJ0 a b = 0 := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
  have hR : ∀ g : G0, (Matrix.kronecker (D0 g) ((D0 g).map star)) (a1, a2) (b1, b2) = 0 := by
    intro g
    change D0 g a1 b1 * star (D0 g a2 b2) = 0
    have hab' : a1 ≠ b1 ∨ a2 ≠ b2 := by
      by_contra hcon
      rw [not_or] at hcon
      exact hab (Prod.ext (not_not.mp hcon.1) (not_not.mp hcon.2))
    rcases hab' with h1 | h2
    · rw [hD0_off g a1 b1 h1, zero_mul]
    · rw [hD0_off g a2 b2 h2, star_zero, mul_zero]
  simp only [piProjectorB11, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hR, mul_zero,
    Finset.sum_const_zero]

private theorem hPi_pp : piProjectorB11 D0 piJ0 (0, 0) (0, 0) = 1 := by
  simp only [piProjectorB11, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hsumG]
  norm_num [piJ0, D0, sz, hcardG, hg1_ne, Matrix.diagonal]

private theorem hPi_qq : piProjectorB11 D0 piJ0 (1, 1) (1, 1) = 1 := by
  simp only [piProjectorB11, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hsumG]
  norm_num [piJ0, D0, sz, hcardG, hg1_ne, Matrix.diagonal]

private theorem hSand : ∀ A : Matrix (Fin (2 ^ 1) × Fin (2 ^ 1)) (Fin (2 ^ 1) × Fin (2 ^ 1)) ℂ,
    (piProjectorB11 D0 piJ0 * A * piProjectorB11 D0 piJ0) (0, 0) (1, 1) = A (0, 0) (1, 1) := by
  intro A
  rw [Matrix.mul_apply, Finset.sum_eq_single (1, 1)]
  · rw [hPi_qq, mul_one, Matrix.mul_apply, Finset.sum_eq_single (0, 0)]
    · rw [hPi_pp, one_mul]
    · intro b _hb hb
      rw [hPi_off (0, 0) b (Ne.symm hb), zero_mul]
    · intro h
      simp at h
  · intro b _hb hb
    rw [hPi_off b (1, 1) hb, mul_zero]
  · intro h
    simp at h

private theorem hR_zero : ∀ g : G0,
    (piProjectorB11 D0 piJ0 *
      Matrix.kronecker (D0 g) ((D0 g).map star) * piProjectorB11 D0 piJ0) (0, 0) (1, 1) = 0 := by
  intro g
  rw [hSand]
  change D0 g 0 1 * star (D0 g 0 1) = 0
  have h01 : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
  simp [hD0_off g 0 1 h01]

end EqB10CE

open EqB10CE EqB10

/-- Confirmed counterexample (`e001`) refuting Eq. (B10) (`c006`) without multiplicity-one
hypotheses: for `G = C_2`, `n = 1`, `D = triv ⊕ sign`, `J = triv` (`m_J = 2` in `D ⊗ D̄`),
and `ψ = (3/5, 4/5)`, the off-diagonal `(0,0),(1,1)` entry is `0` on the left vs `288/625` on the right. -/
theorem eqB10_fourier_coeff_counterexample : ¬ EqB10.EqB10Statement := by
  intro h
  have hEq := h (G := G0) (n := 1) (dJ := 1) D0 piJ0 psi0 hD0_1 hD0_mul hD0_unit
    (by norm_num : (0 : ℕ) < 1) hpiJ_1 hpiJ_mul hpiJ_unit hpiJ_schur hpsi_norm
  have hEntry := congrArg
    (fun M : Matrix (Fin (2 ^ 1) × Fin (2 ^ 1)) (Fin (2 ^ 1) × Fin (2 ^ 1)) ℂ => M (0, 0) (1, 1)) hEq
  have hL : (∑ g : G0, (leftKernelB3 D0 psi0 g 1 : ℂ) •
      (piProjectorB11 D0 piJ0 *
        Matrix.kronecker (D0 g) ((D0 g).map star) * piProjectorB11 D0 piJ0)) (0, 0) (1, 1) = 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hR_zero, mul_zero,
      Finset.sum_const_zero]
  rw [hL] at hEntry
  simp only [Matrix.smul_apply, smul_eq_mul, hSand] at hEntry
  have h10 : (1 : Fin (2 ^ 1)) ≠ 0 := by decide
  norm_num [Matrix.vecMulVec, pairConjVec, psi0, hcardG, h10] at hEntry

end EqB10Section

section FourierRecoverySection

universe u v

/-!
# Kernel recovery by non-Abelian Fourier inversion with Eq. (B10) (SourceD01N73, c007)

Glick et al., "Covariant quantum kernels for data with group structure" (arXiv:2105.03406v2),
Appendix B: Eq. (B7) (`p7-17`), `l(g)` notation (`p7-12`, `p7-18`), Eqs. (B8), (B10), (B11)
(`p7-19`, `p8-4`, `p8-6`), and the recovery sentence with `since we have that` (`p8-7`).

* `piProjectorB11` is the isotypic character projector from Eq. (B11) acting on the doubled space
  of `R_g = D_g ⊗ \overline{D}_g` (index type `Fin (2 ^ n) × Fin (2 ^ n)`).
* `lHatB10` is the right-hand side of Eq. (B10), `(|G| / d_J) Π_J |ψ, ψ̄⟩⟨ψ, ψ̄| Π_J`.
* The first conjunct is `D_x ⊗ \overline{D}_x = ∑_J Π_J D_x^J Π_J` from `p8-7` with
  `Π_J D_x^J Π_J` read on the doubled space as the `J`-block operator `Π_J R_x Π_J`
  (on `range Π_J` this block is `π_J(x) ⊗ I_{m_J}`).
* The second conjunct is the main recovery assertion `l(x) = K^l(x, 1) = (1/|G|) ∑_J d_J tr[l̂(J) D^J_{x^{-1}}]`
  with `l(x) = |⟨ψ| D_x^† |ψ⟩|^2`, `l̂(J)` inserted from (B10), and `D^J_{x^{-1}}` with `tr` acting
  on the same doubled-space block `Π_J R_{x^{-1}} Π_J`.
* `∑_J Π_J = 1` records that `∑_J` ranges over a complete set of isotypic labels of `D ⊗ \overline{D}`
  (labels of `𝒥_{D \overline{D}}`, with `Π_J = 0` labels contributing nothing), not merely `𝒥_D`.
  No multiplicity-one (`m_J = 1`) restriction is imposed.
-/

open scoped BigOperators Matrix Kronecker

namespace FourierRecovery

open Qatlib.Foundations.PureStateMath
open QatlibQuantumMachineLearning.Papers.NeuralQK25


/-- Isotypic projector `Π_J = (d_J / |G|) ∑_{g ∈ G} \overline{χ}_J(g) (D_g ⊗ \overline{D}_g)` from Eq. (B11),
with `χ_J(g) = Matrix.trace (piJ g)` for the irreducible representation `piJ` labeled by `J`. -/
noncomputable def piProjectorB11 {G : Type*} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  ((dJ : ℂ) / (Fintype.card G : ℂ)) •
    (∑ g : G, (starRingEnd ℂ) (Matrix.trace (piJ g)) •
      (D g ⊗ₖ (D g).map (starRingEnd ℂ)))

/-- Right-hand side of Eq. (B10): `l̂(J) = (|G| / d_J) Π_J |ψ, ψ̄⟩⟨ψ, ψ̄| Π_J`
on the doubled Hilbert space of `D ⊗ \overline{D}`. -/
noncomputable def lHatB10 {G : Type*} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  ((Fintype.card G : ℂ) / (dJ : ℂ)) •
    (piProjectorB11 D piJ *
        Matrix.vecMulVec (tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i)))
          (fun a => (starRingEnd ℂ) (tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i)) a)) *
      piProjectorB11 D piJ)

/-- Kernel recovery by inserting (B10) into (B7), together with the `since we have that`
identity (`p8-7`), stated for a finite group `G`, a unitary representation `D` on `n` qubits,
irreducible unitary labels `piJ J` of positive dimension `dJ J` forming a complete isotypic
decomposition of `D ⊗ \overline{D}`, and a normalized fiducial state `ψ`. -/
def FourierRecoveryStatement : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] {ι : Type v} [Fintype ι] {n : ℕ}
    (D : G →* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (dJ : ι → ℕ)
    (piJ : ∀ J : ι, G →* Matrix (Fin (dJ J)) (Fin (dJ J)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ),
    (∀ g : G, D g⁻¹ = (D g)ᴴ) →
    Normalized ψ →
    (∀ J : ι, 0 < dJ J) →
    (∀ (J : ι) (g : G), (piJ J) (g⁻¹) = ((piJ J) g)ᴴ) →
    (∀ (J : ι) (M : Matrix (Fin (dJ J)) (Fin (dJ J)) ℂ),
      (∀ g : G, M * ((piJ J) g) = ((piJ J) g) * M) →
        ∃ c : ℂ, M = c • (1 : Matrix (Fin (dJ J)) (Fin (dJ J)) ℂ)) →
    (∑ J : ι, piProjectorB11 D (piJ J)) = 1 →
    (∀ x : G,
      (D x ⊗ₖ (D x).map (starRingEnd ℂ)) =
        ∑ J : ι, piProjectorB11 D (piJ J) * (D x ⊗ₖ (D x).map (starRingEnd ℂ)) *
          piProjectorB11 D (piJ J)) ∧
    (∀ x : G,
      ((‖Inner ψ ((D x)ᴴ *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) =
        (1 / (Fintype.card G : ℂ)) *
          (∑ J : ι, (dJ J : ℂ) *
            Matrix.trace
              (lHatB10 D (piJ J) ψ *
                (piProjectorB11 D (piJ J) * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) *
                  piProjectorB11 D (piJ J)))))

end FourierRecovery

open scoped BigOperators Matrix Kronecker

namespace FourierRecoveryAux

open Qatlib.Foundations.PureStateMath
open QatlibQuantumMachineLearning.Papers.NeuralQK25
open FourierRecovery

private theorem sum4_swap {G I J K : Type*} [Fintype G] [Fintype I] [Fintype J] [Fintype K]
    (F : G → I → J → K → ℂ) :
    (∑ g : G, ∑ i : I, ∑ j : J, ∑ k : K, F g i j k) =
      ∑ i : I, ∑ j : J, ∑ k : K, ∑ g : G, F g i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private theorem mul_sum4 {ι : Type*} [Fintype ι] (F G : ι → ι → ℂ) :
    (∑ a : ι, ∑ b : ι, F a b) * (∑ c : ι, ∑ d : ι, G c d) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, F a b * G c d := by
  calc (∑ a : ι, ∑ b : ι, F a b) * (∑ c : ι, ∑ d : ι, G c d)
      = ∑ a : ι, ((∑ b : ι, F a b) * (∑ c : ι, ∑ d : ι, G c d)) := by rw [Finset.sum_mul]
    _ = ∑ a : ι, ∑ b : ι, (F a b * (∑ c : ι, ∑ d : ι, G c d)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ a : ι, ∑ b : ι, ∑ c : ι, F a b * (∑ d : ι, G c d) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [Finset.mul_sum]
    _ = ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, F a b * G c d := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun c _ => ?_)))
        rw [Finset.mul_sum]

noncomputable def schurAvg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (σ : G →* Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, σ g * A * σ (g⁻¹)

private theorem schurAvg_mul_comm {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (σ : G →* Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (h : G) :
    schurAvg σ A * σ h = σ h * schurAvg σ A := by
  have hL : schurAvg σ A * σ h = ∑ g : G, σ g * A * σ (g⁻¹ * h) := by
    rw [schurAvg, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.mul_assoc (σ g * A) (σ (g⁻¹)) (σ h), ← map_mul σ (g⁻¹) h]
  have hR : σ h * schurAvg σ A = ∑ g : G, σ (h * g) * A * σ (g⁻¹) := by
    rw [schurAvg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [map_mul σ h g]
    simp only [← Matrix.mul_assoc]
  rw [hL, hR]
  have hbij : Function.Bijective (fun u : G => h * u) := Group.mulLeft_bijective h
  have hre := hbij.sum_comp (fun g : G => σ g * A * σ (g⁻¹ * h))
  rw [← hre]
  apply Finset.sum_congr rfl
  intro u _
  have hinv : (h * u)⁻¹ * h = u⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [hinv]

private theorem trace_schurAvg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (σ : G →* Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (schurAvg σ A) = (Fintype.card G : ℂ) * Matrix.trace A := by
  have hterm : ∀ g : G, Matrix.trace (σ g * A * σ (g⁻¹)) = Matrix.trace A := by
    intro g
    rw [Matrix.trace_mul_cycle (σ g) A (σ (g⁻¹)), ← map_mul σ (g⁻¹) g, inv_mul_cancel,
      map_one σ, one_mul]
  rw [schurAvg, Matrix.trace_sum,
    Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem schur_orth {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (σ : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d)
    (hSchur : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, M * σ g = σ g * M) → ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (i j l k : Fin d) :
    ∑ g : G, (σ g) i j * (σ (g⁻¹)) l k =
      ((Fintype.card G : ℂ) / (d : ℂ)) *
        (if j = l then (1 : ℂ) else 0) * (if i = k then (1 : ℂ) else 0) := by
  have hcommU : ∀ g : G, schurAvg σ (Matrix.single j l (1 : ℂ)) * σ g =
      σ g * schurAvg σ (Matrix.single j l (1 : ℂ)) := fun g => schurAvg_mul_comm σ _ g
  obtain ⟨c', hc'⟩ := hSchur _ hcommU
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have htr2 := congrArg Matrix.trace hc'
  rw [trace_schurAvg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr2
  have hc_eq : c' = ((Fintype.card G : ℂ) * Matrix.trace (Matrix.single j l (1 : ℂ))) / (d : ℂ) :=
    (eq_div_iff hd0).2 htr2.symm
  have hLval : (schurAvg σ (Matrix.single j l (1 : ℂ))) i k =
      ∑ g : G, (σ g) i j * (σ (g⁻¹)) l k := by
    rw [schurAvg, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro g _
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hRval : (c' • (1 : Matrix (Fin d) (Fin d) ℂ)) i k =
      c' * (if i = k then (1 : ℂ) else 0) := by
    simp [Matrix.one_apply, smul_eq_mul]
  have htraceA : Matrix.trace (Matrix.single j l (1 : ℂ)) = if j = l then (1 : ℂ) else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
    by_cases hjl : j = l
    · subst hjl
      simp
    · rw [ite_eq_right hjl]
      apply Finset.sum_eq_zero
      intro t _
      apply ite_eq_right
      intro h
      exact hjl (h.1.trans h.2.symm)
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i k) hc'
  rw [hLval, hRval] at hentry
  rw [hentry, hc_eq, htraceA]
  ring

private theorem kronecker_mul_aux {G : Type*} [Group G] {N : ℕ}
    (D : G →* Matrix (Fin N) (Fin N) ℂ) (g h : G) :
    (D g ⊗ₖ (D g).map (starRingEnd ℂ)) * (D h ⊗ₖ (D h).map (starRingEnd ℂ)) =
      D (g * h) ⊗ₖ (D (g * h)).map (starRingEnd ℂ) := by
  rw [map_mul D g h, Matrix.map_mul, Matrix.mul_kronecker_mul]

private theorem isotypic_conv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (σ : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d)
    (hσu : ∀ g : G, σ (g⁻¹) = (σ g)ᴴ)
    (hSchur : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, M * σ g = σ g * M) → ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (k : G) :
    ∑ h : G, star (Matrix.trace (σ (k * h⁻¹))) * star (Matrix.trace (σ h)) =
      ((Fintype.card G : ℂ) / (d : ℂ)) * star (Matrix.trace (σ k)) := by
  have hβ : ∀ x : G, star (Matrix.trace (σ x)) = Matrix.trace (σ (x⁻¹)) := by
    intro x
    rw [← Matrix.trace_conjTranspose, ← hσu x]
  have hginv : ∀ h : G, (k * h⁻¹)⁻¹ = h * k⁻¹ := by
    intro h
    rw [mul_inv_rev, inv_inv]
  have hdelta : ∀ a m : Fin d,
      (∑ b : Fin d, (if m = b then (1 : ℂ) else 0) * (if a = b then (1 : ℂ) else 0)) =
        if a = m then (1 : ℂ) else 0 := by
    intro a m
    by_cases ham : a = m
    · subst ham
      simp
    · have hzero : ∀ b : Fin d,
          (if m = b then (1 : ℂ) else 0) * (if a = b then (1 : ℂ) else 0) = 0 := by
        intro b
        by_cases hb1 : m = b
        · by_cases hb2 : a = b
          · exact absurd (hb2.trans hb1.symm) ham
          · simp [hb1, hb2]
        · simp [hb1]
      rw [Finset.sum_congr rfl (fun b _ => hzero b), Finset.sum_const_zero, ite_eq_right ham]
  have hmsum : ∀ a : Fin d,
      (∑ m : Fin d, (σ (k⁻¹)) m a * (if a = m then (1 : ℂ) else 0)) = (σ (k⁻¹)) a a := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · intro h
      simp at h
  have htr_last : (∑ a : Fin d, (σ (k⁻¹)) a a) = Matrix.trace (σ (k⁻¹)) := by
    simp only [Matrix.trace, Matrix.diag_apply]
  rw [hβ k]
  calc (∑ h : G, star (Matrix.trace (σ (k * h⁻¹))) * star (Matrix.trace (σ h)))
      = ∑ h : G, Matrix.trace (σ (h * k⁻¹)) * Matrix.trace (σ (h⁻¹)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [hβ (k * h⁻¹), hβ h, hginv h]
    _ = ∑ a : Fin d, ∑ m : Fin d, ∑ b : Fin d, ∑ h : G,
          (σ h) a m * (σ (k⁻¹)) m a * (σ (h⁻¹)) b b := by
        have hexp : ∀ h : G, Matrix.trace (σ (h * k⁻¹)) * Matrix.trace (σ (h⁻¹)) =
            ∑ a : Fin d, ∑ m : Fin d, ∑ b : Fin d,
              (σ h) a m * (σ (k⁻¹)) m a * (σ (h⁻¹)) b b := by
          intro h
          have ht1 : Matrix.trace (σ (h * k⁻¹)) =
              ∑ a : Fin d, ∑ m : Fin d, (σ h) a m * (σ (k⁻¹)) m a := by
            rw [map_mul σ h (k⁻¹)]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          have ht2 : Matrix.trace (σ (h⁻¹)) = ∑ b : Fin d, (σ (h⁻¹)) b b := rfl
          rw [ht1, ht2]
          calc (∑ a : Fin d, ∑ m : Fin d, (σ h) a m * (σ (k⁻¹)) m a) *
                (∑ b : Fin d, (σ (h⁻¹)) b b)
              = ∑ a : Fin d, ((∑ m : Fin d, (σ h) a m * (σ (k⁻¹)) m a) *
                  (∑ b : Fin d, (σ (h⁻¹)) b b)) := by rw [Finset.sum_mul]
            _ = ∑ a : Fin d, ∑ m : Fin d, ((σ h) a m * (σ (k⁻¹)) m a) *
                  (∑ b : Fin d, (σ (h⁻¹)) b b) := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [Finset.sum_mul]
            _ = ∑ a : Fin d, ∑ m : Fin d, ∑ b : Fin d,
                  (σ h) a m * (σ (k⁻¹)) m a * (σ (h⁻¹)) b b := by
                  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m _ => ?_))
                  rw [Finset.mul_sum]
        calc (∑ h : G, Matrix.trace (σ (h * k⁻¹)) * Matrix.trace (σ (h⁻¹)))
            = ∑ h : G, ∑ a : Fin d, ∑ m : Fin d, ∑ b : Fin d,
                (σ h) a m * (σ (k⁻¹)) m a * (σ (h⁻¹)) b b :=
              Finset.sum_congr rfl (fun h _ => hexp h)
          _ = _ := sum4_swap (fun h a m b => (σ h) a m * (σ (k⁻¹)) m a * (σ (h⁻¹)) b b)
    _ = ∑ a : Fin d, ∑ m : Fin d, ∑ b : Fin d,
          (σ (k⁻¹)) m a * (((Fintype.card G : ℂ) / (d : ℂ)) *
            (if m = b then (1 : ℂ) else 0) * (if a = b then (1 : ℂ) else 0)) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m _ =>
          Finset.sum_congr rfl (fun b _ => ?_)))
        have hreorder : ∀ h : G, (σ h) a m * (σ (k⁻¹)) m a * (σ (h⁻¹)) b b =
            (σ (k⁻¹)) m a * ((σ h) a m * (σ (h⁻¹)) b b) := by
          intro h
          ring
        rw [Finset.sum_congr rfl (fun h _ => hreorder h), ← Finset.mul_sum,
          schur_orth σ hd hSchur a m b b]
    _ = ∑ a : Fin d, ∑ m : Fin d,
          (σ (k⁻¹)) m a * ((Fintype.card G : ℂ) / (d : ℂ)) * (if a = m then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m _ => ?_))
        have hterm_b : ∀ b : Fin d,
            (σ (k⁻¹)) m a * (((Fintype.card G : ℂ) / (d : ℂ)) *
              (if m = b then (1 : ℂ) else 0) * (if a = b then (1 : ℂ) else 0)) =
            ((σ (k⁻¹)) m a * ((Fintype.card G : ℂ) / (d : ℂ))) *
              ((if m = b then (1 : ℂ) else 0) * (if a = b then (1 : ℂ) else 0)) := by
          intro b
          ring
        rw [Finset.sum_congr rfl (fun b _ => hterm_b b), ← Finset.mul_sum, hdelta a m]
    _ = ∑ a : Fin d, ((Fintype.card G : ℂ) / (d : ℂ)) * (σ (k⁻¹)) a a := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hre : ∀ m : Fin d,
            (σ (k⁻¹)) m a * ((Fintype.card G : ℂ) / (d : ℂ)) * (if a = m then (1 : ℂ) else 0) =
            ((Fintype.card G : ℂ) / (d : ℂ)) *
              ((σ (k⁻¹)) m a * (if a = m then (1 : ℂ) else 0)) := by
          intro m
          ring
        rw [Finset.sum_congr rfl (fun m _ => hre m), ← Finset.mul_sum, hmsum a]
    _ = ((Fintype.card G : ℂ) / (d : ℂ)) * Matrix.trace (σ (k⁻¹)) := by
        rw [← Finset.mul_sum, htr_last]

private theorem linear_comb_mul_self {W G : Type*} [Fintype W] [DecidableEq W] [Group G] [Fintype G]
    (R : G → Matrix W W ℂ) (β : G → ℂ) (c : ℂ)
    (hRmul : ∀ g h : G, R g * R h = R (g * h))
    (hcoef : ∀ k : G, (c * c) * (∑ h : G, β (k * h⁻¹) * β h) = c * β k) :
    (c • ∑ g : G, β g • R g) * (c • ∑ g : G, β g • R g) =
      c • ∑ g : G, β g • R g := by
  have hSS : (∑ g : G, β g • R g) * (∑ g : G, β g • R g) =
      ∑ g : G, ∑ h : G, (β g * β h) • R (g * h) := by
    calc (∑ g : G, β g • R g) * (∑ g : G, β g • R g) =
          ∑ g : G, ∑ h : G, (β g • R g) * (β h • R h) := Fintype.sum_mul_sum _ _
      _ = ∑ g : G, ∑ h : G, (β g * β h) • R (g * h) := by
          refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun h _ => ?_))
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRmul]
  have hreindex : (∑ g : G, ∑ h : G, (β g * β h) • R (g * h)) =
      ∑ k : G, (∑ h : G, β (k * h⁻¹) * β h) • R k := by
    calc (∑ g : G, ∑ h : G, (β g * β h) • R (g * h))
        = ∑ h : G, ∑ g : G, (β g * β h) • R (g * h) := Finset.sum_comm
      _ = ∑ h : G, ∑ k : G, (β (k * h⁻¹) * β h) • R k := by
          apply Finset.sum_congr rfl
          intro h _
          have hbij : Function.Bijective (fun k : G => k * h⁻¹) := Group.mulRight_bijective h⁻¹
          rw [← hbij.sum_comp (fun g : G => (β g * β h) • R (g * h))]
          apply Finset.sum_congr rfl
          intro k _
          have hk : (k * h⁻¹) * h = k := by simp [mul_assoc]
          rw [hk]
      _ = ∑ k : G, ∑ h : G, (β (k * h⁻¹) * β h) • R k := Finset.sum_comm
      _ = ∑ k : G, (∑ h : G, β (k * h⁻¹) * β h) • R k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.sum_smul]
  calc (c • ∑ g : G, β g • R g) * (c • ∑ g : G, β g • R g)
      = (c * c) • ((∑ g : G, β g • R g) * (∑ g : G, β g • R g)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (c * c) • ∑ k : G, (∑ h : G, β (k * h⁻¹) * β h) • R k := by
        rw [hSS, hreindex]
    _ = c • ∑ g : G, β g • R g := by
        simp only [Finset.smul_sum, smul_smul]
        apply Finset.sum_congr rfl
        intro k _
        rw [hcoef k]

private theorem piProjectorB11_mul_self {G : Type*} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G →* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (pi : G →* Matrix (Fin dJ) (Fin dJ) ℂ)
    (hd : 0 < dJ)
    (hpu : ∀ g : G, pi (g⁻¹) = (pi g)ᴴ)
    (hSchur : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * pi g = pi g * M) → ∃ c : ℂ, M = c • (1 : Matrix (Fin dJ) (Fin dJ) ℂ)) :
    piProjectorB11 D pi * piProjectorB11 D pi = piProjectorB11 D pi := by
  have hd0 : (dJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hG0 : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr (⟨1⟩ : Nonempty G)))
  have hRmul : ∀ g h : G,
      (D g ⊗ₖ (D g).map (starRingEnd ℂ)) * (D h ⊗ₖ (D h).map (starRingEnd ℂ)) =
        D (g * h) ⊗ₖ (D (g * h)).map (starRingEnd ℂ) := fun g h => kronecker_mul_aux D g h
  have hcoef : ∀ k : G,
      (((dJ : ℂ) / (Fintype.card G : ℂ)) * ((dJ : ℂ) / (Fintype.card G : ℂ))) *
          (∑ h : G, star (Matrix.trace (pi (k * h⁻¹))) * star (Matrix.trace (pi h))) =
        ((dJ : ℂ) / (Fintype.card G : ℂ)) * star (Matrix.trace (pi k)) := by
    intro k
    rw [isotypic_conv pi hd hpu hSchur k]
    field_simp [hd0, hG0]
  simp only [piProjectorB11, starRingEnd_apply]
  exact linear_comb_mul_self (fun g : G => D g ⊗ₖ (D g).map (starRingEnd ℂ))
    (fun g : G => star (Matrix.trace (pi g))) ((dJ : ℂ) / (Fintype.card G : ℂ)) hRmul hcoef

private theorem piProjectorB11_comm_R {G : Type*} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G →* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (pi : G →* Matrix (Fin dJ) (Fin dJ) ℂ) (x : G) :
    piProjectorB11 D pi * (D x ⊗ₖ (D x).map (starRingEnd ℂ)) =
      (D x ⊗ₖ (D x).map (starRingEnd ℂ)) * piProjectorB11 D pi := by
  have hβ_class : ∀ a : G,
      star (Matrix.trace (pi (x⁻¹ * (a * x)))) = star (Matrix.trace (pi a)) := by
    intro a
    apply congrArg star
    rw [map_mul pi x⁻¹ (a * x), map_mul pi a x,
      Matrix.trace_mul_comm (pi x⁻¹) (pi a * pi x), Matrix.mul_assoc (pi a) (pi x) (pi x⁻¹),
      ← map_mul pi x x⁻¹, mul_inv_cancel, map_one pi, Matrix.mul_one]
  have hxa : ∀ a : G, x * (x⁻¹ * (a * x)) = a * x := by
    intro a
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have he_bij : Function.Bijective (fun a : G => x⁻¹ * (a * x)) :=
    (Group.mulLeft_bijective x⁻¹).comp (Group.mulRight_bijective x)
  have hsum0 := he_bij.sum_comp
    (fun b : G => star (Matrix.trace (pi b)) • (D (x * b) ⊗ₖ (D (x * b)).map (starRingEnd ℂ)))
  simp only [hβ_class, hxa] at hsum0
  simp only [piProjectorB11, starRingEnd_apply, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
    Finset.mul_sum, kronecker_mul_aux]
  rw [hsum0]

private theorem trace_block_idem {W : Type*} [Fintype W] [DecidableEq W]
    (P ρ R : Matrix W W ℂ) (hP2 : P * P = P) (hcomm : P * R = R * P) :
    Matrix.trace ((P * ρ * P) * (P * R * P)) = Matrix.trace (ρ * R * P) := by
  calc Matrix.trace ((P * ρ * P) * (P * R * P))
      = Matrix.trace (((P * ρ) * (P * P)) * (R * P)) :=
        congrArg Matrix.trace (by noncomm_ring)
    _ = Matrix.trace ((P * ρ) * (P * R) * P) := by
        rw [hP2]
        exact congrArg Matrix.trace (by noncomm_ring)
    _ = Matrix.trace ((P * ρ) * (R * P) * P) := by rw [hcomm]
    _ = Matrix.trace ((P * ρ * R) * (P * P)) :=
        congrArg Matrix.trace (by noncomm_ring)
    _ = Matrix.trace (P * ρ * R * P) := by rw [hP2]
    _ = Matrix.trace (P * (P * ρ * R)) := Matrix.trace_mul_comm (P * ρ * R) P
    _ = Matrix.trace ((P * P) * (ρ * R)) :=
        congrArg Matrix.trace (by noncomm_ring)
    _ = Matrix.trace (P * (ρ * R)) := by rw [hP2]
    _ = Matrix.trace (ρ * R * P) := Matrix.trace_mul_comm P (ρ * R)

noncomputable def rhoAux {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  Matrix.vecMulVec (tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i)))
    (fun a => (starRingEnd ℂ) (tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i)) a))

noncomputable def tTerm {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) (p q r s : Fin (2 ^ n)) : ℂ :=
  (ψ p * star (ψ q)) * (star (ψ r) * ψ s) * (M r p * star (M s q))

noncomputable def zTerm {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) (a b : Fin (2 ^ n)) : ℂ :=
  star (ψ a) * M a b * ψ b

noncomputable def zsTerm {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) (c d : Fin (2 ^ n)) : ℂ :=
  ψ c * star (M c d) * star (ψ d)

noncomputable def zprod {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) (a b c d : Fin (2 ^ n)) : ℂ :=
  zTerm M ψ a b * zsTerm M ψ c d

private theorem trace_rho_eq {n : ℕ} (ψ : Fin (2 ^ n) → ℂ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix.trace (rhoAux ψ * (M ⊗ₖ M.map (starRingEnd ℂ))) =
      ((‖Inner ψ (M *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) := by
  have ht : Matrix.trace (rhoAux ψ * (M ⊗ₖ M.map (starRingEnd ℂ))) =
      ∑ p : Fin (2 ^ n), ∑ q : Fin (2 ^ n), ∑ r : Fin (2 ^ n), ∑ s : Fin (2 ^ n),
        tTerm M ψ p q r s := by
    have htrace : Matrix.trace (rhoAux ψ * (M ⊗ₖ M.map (starRingEnd ℂ))) =
        ∑ a : Fin (2 ^ n) × Fin (2 ^ n), ∑ b : Fin (2 ^ n) × Fin (2 ^ n),
          rhoAux ψ a b * (M ⊗ₖ M.map (starRingEnd ℂ)) b a := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [htrace]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
      Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))))
    simp only [rhoAux, Matrix.vecMulVec_apply, tensorVec, Matrix.kronecker_apply, Matrix.map_apply,
      starRingEnd_apply, tTerm, star_mul', star_star]
  have hz : Inner ψ (M *ᵥ ψ) = ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), zTerm M ψ a b := by
    rw [Qatlib.Foundations.PureStateMath.inner_apply]
    simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, zTerm, starRingEnd_apply, mul_assoc]
  have hzs : star (Inner ψ (M *ᵥ ψ)) =
      ∑ c : Fin (2 ^ n), ∑ d : Fin (2 ^ n), zsTerm M ψ c d := by
    rw [hz]
    simp only [star_sum]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
    simp only [zTerm, zsTerm, star_mul', star_star]
  have hz_mul : Inner ψ (M *ᵥ ψ) * star (Inner ψ (M *ᵥ ψ)) =
      ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), ∑ c : Fin (2 ^ n), ∑ d : Fin (2 ^ n),
        zprod M ψ a b c d := by
    rw [hzs, hz]
    simpa only [zprod] using (mul_sum4 (fun a b => zTerm M ψ a b) (fun c d => zsTerm M ψ c d))
  have hZprod : ∀ r p s q : Fin (2 ^ n), zprod M ψ r p s q = tTerm M ψ p q r s := by
    intro r p s q
    simp only [zprod, zTerm, zsTerm, tTerm]
    ring
  have hperm : (∑ p : Fin (2 ^ n), ∑ q : Fin (2 ^ n), ∑ r : Fin (2 ^ n), ∑ s : Fin (2 ^ n),
        tTerm M ψ p q r s) =
      ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n), ∑ c : Fin (2 ^ n), ∑ d : Fin (2 ^ n),
        zprod M ψ a b c d := by
    calc (∑ p : Fin (2 ^ n), ∑ q : Fin (2 ^ n), ∑ r : Fin (2 ^ n), ∑ s : Fin (2 ^ n),
          tTerm M ψ p q r s)
        = ∑ p : Fin (2 ^ n), ∑ r : Fin (2 ^ n), ∑ q : Fin (2 ^ n), ∑ s : Fin (2 ^ n),
            tTerm M ψ p q r s :=
          Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
      _ = ∑ r : Fin (2 ^ n), ∑ p : Fin (2 ^ n), ∑ q : Fin (2 ^ n), ∑ s : Fin (2 ^ n),
            tTerm M ψ p q r s := Finset.sum_comm
      _ = ∑ r : Fin (2 ^ n), ∑ p : Fin (2 ^ n), ∑ s : Fin (2 ^ n), ∑ q : Fin (2 ^ n),
            tTerm M ψ p q r s :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun p _ => Finset.sum_comm))
      _ = ∑ r : Fin (2 ^ n), ∑ p : Fin (2 ^ n), ∑ s : Fin (2 ^ n), ∑ q : Fin (2 ^ n),
            zprod M ψ r p s q :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun p _ =>
            Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun q _ => (hZprod r p s q).symm))))
      _ = _ := rfl
  calc Matrix.trace (rhoAux ψ * (M ⊗ₖ M.map (starRingEnd ℂ)))
      = Inner ψ (M *ᵥ ψ) * star (Inner ψ (M *ᵥ ψ)) := ht.trans (hperm.trans hz_mul.symm)
    _ = ((‖Inner ψ (M *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq]
        exact Complex.mul_conj _

end FourierRecoveryAux

open FourierRecoveryAux
open FourierRecovery

/-- Appendix B, Eq. (B7) and p. 8 (`c007`): inserting Eq. (B10) into Eq. (B7) recovers
`l(x) = |⟨ψ|D_x†|ψ⟩|²` on the doubled-space isotypic blocks for arbitrary multiplicities `m_J ≥ 1`. -/
theorem fourier_inversion_kernel_recovery.{uC, vC} : FourierRecovery.FourierRecoveryStatement.{uC, vC} := by
  intro G _ _ ι _ n D dJ piJ ψ hDunit _hψ hdJ hpiJunit hSchur hsum
  have hG0 : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr (⟨1⟩ : Nonempty G)))
  have hP2_all : ∀ J : ι, piProjectorB11 D (piJ J) * piProjectorB11 D (piJ J) =
      piProjectorB11 D (piJ J) := by
    intro J
    exact piProjectorB11_mul_self D (piJ J) (hdJ J) (hpiJunit J) (hSchur J)
  have hcomm_all : ∀ (J : ι) (x : G),
      piProjectorB11 D (piJ J) * (D x ⊗ₖ (D x).map (starRingEnd ℂ)) =
        (D x ⊗ₖ (D x).map (starRingEnd ℂ)) * piProjectorB11 D (piJ J) := by
    intro J x
    exact piProjectorB11_comm_R D (piJ J) x
  constructor
  · intro x
    have hterm1 : ∀ J : ι,
        piProjectorB11 D (piJ J) * (D x ⊗ₖ (D x).map (starRingEnd ℂ)) *
            piProjectorB11 D (piJ J) =
          (D x ⊗ₖ (D x).map (starRingEnd ℂ)) * piProjectorB11 D (piJ J) := by
      intro J
      rw [hcomm_all J x, Matrix.mul_assoc, hP2_all J]
    symm
    rw [Finset.sum_congr rfl (fun J _ => hterm1 J), ← Finset.mul_sum, hsum, Matrix.mul_one]
  · intro x
    have hterm2 : ∀ J : ι,
        (dJ J : ℂ) * Matrix.trace (lHatB10 D (piJ J) ψ *
          (piProjectorB11 D (piJ J) * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) *
            piProjectorB11 D (piJ J))) =
          (Fintype.card G : ℂ) * Matrix.trace (rhoAux ψ *
            (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) * piProjectorB11 D (piJ J)) := by
      intro J
      have hlhat : lHatB10 D (piJ J) ψ =
          ((Fintype.card G : ℂ) / (dJ J : ℂ)) •
            (piProjectorB11 D (piJ J) * rhoAux ψ * piProjectorB11 D (piJ J)) := by
        simp only [lHatB10, rhoAux]
      have hcommJ : piProjectorB11 D (piJ J) * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) =
          (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) * piProjectorB11 D (piJ J) :=
        hcomm_all J x⁻¹
      have hd_ne : (dJ J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdJ J))
      calc (dJ J : ℂ) * Matrix.trace (lHatB10 D (piJ J) ψ *
            (piProjectorB11 D (piJ J) * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) *
              piProjectorB11 D (piJ J)))
          = (dJ J : ℂ) * (((Fintype.card G : ℂ) / (dJ J : ℂ)) *
              Matrix.trace ((piProjectorB11 D (piJ J) * rhoAux ψ * piProjectorB11 D (piJ J)) *
                (piProjectorB11 D (piJ J) * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) *
                  piProjectorB11 D (piJ J)))) := by
            rw [hlhat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ = (dJ J : ℂ) * (((Fintype.card G : ℂ) / (dJ J : ℂ)) *
              Matrix.trace (rhoAux ψ * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) *
                piProjectorB11 D (piJ J))) := by
            rw [trace_block_idem _ _ _ (hP2_all J) hcommJ]
        _ = (Fintype.card G : ℂ) * Matrix.trace (rhoAux ψ *
              (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) * piProjectorB11 D (piJ J)) := by
            field_simp [hd_ne]
    have hsum2 : (∑ J : ι, (dJ J : ℂ) * Matrix.trace (lHatB10 D (piJ J) ψ *
            (piProjectorB11 D (piJ J) * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) *
              piProjectorB11 D (piJ J)))) =
          (Fintype.card G : ℂ) * (∑ J : ι, Matrix.trace (rhoAux ψ *
            (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) * piProjectorB11 D (piJ J))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun J _ => hterm2 J)
    have hinner : (∑ J : ι, Matrix.trace (rhoAux ψ *
            (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ)) * piProjectorB11 D (piJ J))) =
          Matrix.trace (rhoAux ψ * (D (x⁻¹) ⊗ₖ (D (x⁻¹)).map (starRingEnd ℂ))) := by
      rw [← Matrix.trace_sum, ← Finset.mul_sum, hsum, Matrix.mul_one]
    symm
    rw [hsum2, hinner, hDunit x, trace_rho_eq ψ ((D x)ᴴ)]
    field_simp [hG0]


section EqB10StructuralRepair

open scoped BigOperators Matrix Kronecker
open QatlibQuantumMachineLearning.Papers.NeuralQK25 (tensorVec)
open FourierRecovery (piProjectorB11 lHatB10)
open FourierRecoveryAux (piProjectorB11_mul_self)

/-- Hermitian property of the Eq. (B11) isotypic projector `Π_J` for unitary `D` and `pi`. -/
theorem piProjectorB11_conjTranspose {G : Type*} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G →* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (pi : G →* Matrix (Fin dJ) (Fin dJ) ℂ)
    (hD : ∀ g : G, D g⁻¹ = (D g)ᴴ)
    (hpu : ∀ g : G, pi g⁻¹ = (pi g)ᴴ) :
    (piProjectorB11 D pi)ᴴ = piProjectorB11 D pi := by
  have hstar_coef : star ((dJ : ℂ) / (Fintype.card G : ℂ)) = (dJ : ℂ) / (Fintype.card G : ℂ) := by
    simp [star_div₀]
  have hconj_R : ∀ g : G,
      (D g ⊗ₖ (D g).map (starRingEnd ℂ))ᴴ = D g⁻¹ ⊗ₖ (D g⁻¹).map (starRingEnd ℂ) := by
    intro g
    rw [Matrix.conjTranspose_kronecker, ← hD g]
    congr 1
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply, star_star]
    rw [hD g, Matrix.conjTranspose_apply, star_star]
  have hconj_chi : ∀ g : G,
      star ((starRingEnd ℂ) (Matrix.trace (pi g))) =
        (starRingEnd ℂ) (Matrix.trace (pi g⁻¹)) := by
    intro g
    simp [hpu g, Matrix.trace_conjTranspose]
  simp only [piProjectorB11, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hstar_coef]
  congr 1
  have hinv_sum :
      (∑ g : G, star ((starRingEnd ℂ) (Matrix.trace (pi g))) •
          (D g ⊗ₖ (D g).map (starRingEnd ℂ))ᴴ) =
        ∑ g : G, (starRingEnd ℂ) (Matrix.trace (pi g⁻¹)) •
          (D g⁻¹ ⊗ₖ (D g⁻¹).map (starRingEnd ℂ)) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hconj_chi g, hconj_R g]
  rw [hinv_sum]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)

/-- Corrected structural characterization of the Eq. (B10) operator `M_J = lHatB10 D pi ψ`
(supplemental repair of `c008`): `Π_J` is a Hermitian idempotent projector, `M_J` is a scalar
multiple `(|G|/d_J) |v⟩⟨v|` of the outer product of `v = Π_J |ψ, ψ̄⟩` satisfying `M_Jᴴ = M_J` and
`M_J * M_J = (trace M_J) • M_J`, and whenever `v ≠ 0`, `trace M_J ≠ 0` and the trace-normalized
operator `P_J = (trace M_J)⁻¹ • M_J = (v† v)⁻¹ • |v⟩⟨v|` is a rank-one orthogonal projector
(`P_Jᴴ = P_J ∧ P_J * P_J = P_J ∧ trace P_J = 1`). -/
theorem b10_operator_hermitian_and_normalized_projector
    {G : Type*} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G →* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (pi : G →* Matrix (Fin dJ) (Fin dJ) ℂ)
    (ψ : Fin (2 ^ n) → ℂ)
    (hD : ∀ g : G, D g⁻¹ = (D g)ᴴ)
    (hd : 0 < dJ)
    (hpu : ∀ g : G, pi g⁻¹ = (pi g)ᴴ)
    (hSchur : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * pi g = pi g * M) → ∃ c : ℂ, M = c • (1 : Matrix (Fin dJ) (Fin dJ) ℂ)) :
    let P := piProjectorB11 D pi
    let u : Fin (2 ^ n) × Fin (2 ^ n) → ℂ := tensorVec ψ (fun i => (starRingEnd ℂ) (ψ i))
    let v : Fin (2 ^ n) × Fin (2 ^ n) → ℂ := P *ᵥ u
    let M := lHatB10 D pi ψ
    let PJ := (Matrix.trace M)⁻¹ • M
    (Pᴴ = P ∧ P * P = P) ∧
    (M = ((Fintype.card G : ℂ) / (dJ : ℂ)) • Matrix.vecMulVec v (star v)) ∧
    (Mᴴ = M ∧ M * M = Matrix.trace M • M) ∧
    (v ≠ 0 →
      Matrix.trace M ≠ 0 ∧
      PJᴴ = PJ ∧ PJ * PJ = PJ ∧ Matrix.trace PJ = 1 ∧
      PJ = (star v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v (star v)) := by
  intro P u v M PJ
  have hPh : Pᴴ = P := piProjectorB11_conjTranspose D pi hD hpu
  have hP2 : P * P = P := piProjectorB11_mul_self D pi hd hpu hSchur
  have hM_outer : M = ((Fintype.card G : ℂ) / (dJ : ℂ)) • Matrix.vecMulVec v (star v) := by
    have hstar_u : (fun a => (starRingEnd ℂ) (u a)) = star u := rfl
    change ((Fintype.card G : ℂ) / (dJ : ℂ)) •
        (P * Matrix.vecMulVec u (fun a => (starRingEnd ℂ) (u a)) * P) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) • Matrix.vecMulVec (P *ᵥ u) (star (P *ᵥ u))
    rw [hstar_u, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, hPh]
  have hM_herm : Mᴴ = M := by
    rw [hM_outer, Matrix.conjTranspose_smul]
    have hc : star ((Fintype.card G : ℂ) / (dJ : ℂ)) = (Fintype.card G : ℂ) / (dJ : ℂ) := by
      simp [star_div₀]
    rw [hc]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  have htr_outer : Matrix.trace (Matrix.vecMulVec v (star v)) = star v ⬝ᵥ v := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
  have htr_M : Matrix.trace M = ((Fintype.card G : ℂ) / (dJ : ℂ)) * (star v ⬝ᵥ v) := by
    rw [hM_outer, Matrix.trace_smul, smul_eq_mul, htr_outer]
  have hM_sq : M * M = Matrix.trace M • M := by
    rw [htr_M, hM_outer, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨⟨hPh, hP2⟩, hM_outer, ⟨hM_herm, hM_sq⟩, ?_⟩
  intro hv
  have hnorm_pos : 0 < ∑ a, Complex.normSq (v a) := by
    have hex : ∃ a, v a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    exact Finset.sum_pos' (fun a _ => Complex.normSq_nonneg (v a))
      ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
  have hdot_eq : star v ⬝ᵥ v = ((∑ a, Complex.normSq (v a) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp [Complex.normSq_apply]; ring
  have hdot_ne : star v ⬝ᵥ v ≠ 0 := by
    rw [hdot_eq]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
  have hG0 : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr (⟨1⟩ : Nonempty G)))
  have hd0 : (dJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hcoef_ne : ((Fintype.card G : ℂ) / (dJ : ℂ)) ≠ 0 := div_ne_zero hG0 hd0
  have htr_ne : Matrix.trace M ≠ 0 := by
    rw [htr_M]
    exact mul_ne_zero hcoef_ne hdot_ne
  have htr_star : star (Matrix.trace M) = Matrix.trace M := by
    rw [htr_M, hdot_eq]
    simp [star_div₀]
  have hPJ_herm : PJᴴ = PJ := by
    change ((Matrix.trace M)⁻¹ • M)ᴴ = (Matrix.trace M)⁻¹ • M
    rw [Matrix.conjTranspose_smul, star_inv₀, htr_star, hM_herm]
  have hPJ_sq : PJ * PJ = PJ := by
    change ((Matrix.trace M)⁻¹ • M) * ((Matrix.trace M)⁻¹ • M) = (Matrix.trace M)⁻¹ • M
    rw [Matrix.smul_mul, Matrix.mul_smul, hM_sq, smul_smul, smul_smul]
    congr 1
    field_simp [htr_ne]
  have hPJ_tr : Matrix.trace PJ = 1 := by
    change Matrix.trace ((Matrix.trace M)⁻¹ • M) = 1
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]
  have hPJ_outer : PJ = (star v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v (star v) := by
    change (Matrix.trace M)⁻¹ • M = (star v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v (star v)
    rw [htr_M, hM_outer, smul_smul]
    congr 1
    field_simp [hcoef_ne, hdot_ne]
  exact ⟨htr_ne, hPJ_herm, hPJ_sq, hPJ_tr, hPJ_outer⟩

end EqB10StructuralRepair


end FourierRecoverySection

section RankOneFourierSection

universe u


namespace RankOneFourier

/-- The left-invariant kernel on one variable, `l(g) = K^l(g, 1) = |<psi| D_g^dagger |psi>|^2`
(Eqs. (B3) and (B8), p. 7). -/
noncomputable def lVal {G : Type u} [Group G] {n : ℕ}
    (D : G →* Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ) (g : G) : ℝ :=
  Complex.normSq
    (dotProduct (fun i => star (ψ i))
      (Matrix.mulVec (Matrix.conjTranspose (D g : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ψ))

/-- Matrix `D^J_g` of the irreducible unitary representation labelled by `J` at `g`. -/
noncomputable def irrMat {G : Type u} [Monoid G] {dJ : ℕ}
    (DJ : G →* Matrix.unitaryGroup (Fin dJ) ℂ) (g : G) : Matrix (Fin dJ) (Fin dJ) ℂ :=
  (DJ g : Matrix (Fin dJ) (Fin dJ) ℂ)

/-- Non-Abelian Fourier coefficient `lHat(J) = ∑_{g ∈ G} l(g) D^J_g` from Eq. (B6), p. 7,
defined directly as a sum over the group, independently of Eq. (B10). -/
noncomputable def lFourier {G : Type u} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G →* Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ)
    (DJ : G →* Matrix.unitaryGroup (Fin dJ) ℂ) : Matrix (Fin dJ) (Fin dJ) ℂ :=
  ∑ g : G, (lVal D ψ g : ℂ) • irrMat DJ g

/-- A rank-one orthogonal projector: Hermitian, idempotent, and trace one. -/
def IsRankOneProj {dJ : ℕ} (M : Matrix (Fin dJ) (Fin dJ) ℂ) : Prop :=
  Matrix.conjTranspose M = M ∧ M * M = M ∧ Matrix.trace M = 1

/-- Linear representation on coordinate vectors associated to a unitary matrix representation,
used only to state irreducibility with Mathlib's `Representation.IsIrreducible`. -/
noncomputable def unitaryRep {G : Type u} [Group G] {dJ : ℕ}
    (DJ : G →* Matrix.unitaryGroup (Fin dJ) ℂ) : Representation ℂ G (Fin dJ → ℂ) where
  toFun g := Matrix.mulVecLin (irrMat DJ g)
  map_one' := by
    apply LinearMap.ext
    intro v
    simp [irrMat]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    simp [irrMat]

/-- Prose claim after Eq. (B11), last sentence of `p8-7`: the Fourier coefficients `lHat(J)`
of `l(g) = K^l(g, 1)` are rank-one projectors induced by the fiducial state restricted to the
subspace of the irreducible representation `J`. -/
def RankOneFourierStatement : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (n : ℕ)
    (D : G →* Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ),
    (∑ i : Fin (2 ^ n), star (ψ i) * ψ i) = 1 →
    ∀ (dJ : ℕ) (DJ : G →* Matrix.unitaryGroup (Fin dJ) ℂ),
      Representation.IsIrreducible (unitaryRep DJ) →
      IsRankOneProj (lFourier D ψ DJ)

end RankOneFourier


namespace RankOneFourierCE

open Matrix
open RankOneFourier

/-- The 8-element quaternion group Q8 with constructors e, -e, i, -i, j, -j, k, -k. -/
inductive Q8 : Type
  | e | ne | i | ni | j | nj | k | nk
  deriving DecidableEq

instance : Fintype Q8 where
  elems := {.e, .ne, .i, .ni, .j, .nj, .k, .nk}
  complete := by intro x; cases x <;> simp

def Qmul : Q8 → Q8 → Q8
  | .e, .e => .e
  | .e, .ne => .ne
  | .e, .i => .i
  | .e, .ni => .ni
  | .e, .j => .j
  | .e, .nj => .nj
  | .e, .k => .k
  | .e, .nk => .nk
  | .ne, .e => .ne
  | .ne, .ne => .e
  | .ne, .i => .ni
  | .ne, .ni => .i
  | .ne, .j => .nj
  | .ne, .nj => .j
  | .ne, .k => .nk
  | .ne, .nk => .k
  | .i, .e => .i
  | .i, .ne => .ni
  | .i, .i => .ne
  | .i, .ni => .e
  | .i, .j => .k
  | .i, .nj => .nk
  | .i, .k => .nj
  | .i, .nk => .j
  | .ni, .e => .ni
  | .ni, .ne => .i
  | .ni, .i => .e
  | .ni, .ni => .ne
  | .ni, .j => .nk
  | .ni, .nj => .k
  | .ni, .k => .j
  | .ni, .nk => .nj
  | .j, .e => .j
  | .j, .ne => .nj
  | .j, .i => .nk
  | .j, .ni => .k
  | .j, .j => .ne
  | .j, .nj => .e
  | .j, .k => .i
  | .j, .nk => .ni
  | .nj, .e => .nj
  | .nj, .ne => .j
  | .nj, .i => .k
  | .nj, .ni => .nk
  | .nj, .j => .e
  | .nj, .nj => .ne
  | .nj, .k => .ni
  | .nj, .nk => .i
  | .k, .e => .k
  | .k, .ne => .nk
  | .k, .i => .j
  | .k, .ni => .nj
  | .k, .j => .ni
  | .k, .nj => .i
  | .k, .k => .ne
  | .k, .nk => .e
  | .nk, .e => .nk
  | .nk, .ne => .k
  | .nk, .i => .nj
  | .nk, .ni => .j
  | .nk, .j => .i
  | .nk, .nj => .ni
  | .nk, .k => .e
  | .nk, .nk => .ne

def Qinv : Q8 → Q8
  | .e => .e
  | .ne => .ne
  | .i => .ni
  | .ni => .i
  | .j => .nj
  | .nj => .j
  | .k => .nk
  | .nk => .k

instance : Group Q8 where
  mul := Qmul
  mul_assoc := by decide
  one := .e
  one_mul := by decide
  mul_one := by decide
  inv := Qinv
  inv_mul_cancel := by decide

/-- Matrices of the 2-dimensional quaternion (Pauli) representation on Q8. -/
noncomputable def fMat : Q8 → Matrix (Fin 2) (Fin 2) ℂ
  | .e => !![1, 0; 0, 1]
  | .ne => !![-1, 0; 0, -1]
  | .i => !![0, Complex.I; Complex.I, 0]
  | .ni => !![0, -Complex.I; -Complex.I, 0]
  | .j => !![0, 1; -1, 0]
  | .nj => !![0, -1; 1, 0]
  | .k => !![-Complex.I, 0; 0, Complex.I]
  | .nk => !![Complex.I, 0; 0, -Complex.I]

private lemma fMat_star (x : Q8) : star (fMat x) = fMat (Qinv x) := by
  cases x <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [fMat, Qinv]

private lemma fMat_unitary (x : Q8) : fMat x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Unitary.mem_iff, fMat_star]
  cases x <;> constructor <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [fMat, Qinv, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def DJ0 : Q8 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun x := ⟨fMat x, fMat_unitary x⟩
  map_one' := by
    apply Subtype.ext
    change fMat Q8.e = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [fMat]
  map_mul' x y := by
    apply Subtype.ext
    change fMat (Qmul x y) = fMat x * fMat y
    cases x <;> cases y <;>
      simp only [Qmul, fMat] <;>
      ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

def udown : ULift.{u, 0} Q8 →* Q8 where
  toFun := ULift.down
  map_one' := rfl
  map_mul' := fun _ _ => rfl

/-- Irreducible 2-dimensional unitary representation `DJ` on `ULift Q8` in any universe `u`. -/
private noncomputable def DJ : ULift.{u, 0} Q8 →* Matrix.unitaryGroup (Fin 2) ℂ := DJ0.comp udown

def gA : ULift.{u, 0} Q8 := ULift.up Q8.i
def gB : ULift.{u, 0} Q8 := ULift.up Q8.j

private lemma hA0 (v : Fin 2 → ℂ) :
    (unitaryRep DJ gA v) 0 = Complex.I * v 1 := by
  change ((!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hA1 (v : Fin 2 → ℂ) :
    (unitaryRep DJ gA v) 1 = Complex.I * v 0 := by
  change ((!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hB0 (v : Fin 2 → ℂ) :
    (unitaryRep DJ gB v) 0 = v 1 := by
  change ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hB1 (v : Fin 2 → ℂ) :
    (unitaryRep DJ gB v) 1 = -v 0 := by
  change ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Irreducibility of `unitaryRep DJ`: any nonzero invariant submodule contains a basis. -/
private lemma DJ_irreducible : Representation.IsIrreducible (unitaryRep DJ) := by
  have hnt : Nontrivial (Subrepresentation (unitaryRep DJ)) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h' : (⊥ : Submodule ℂ (Fin 2 → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
    have hmem : (fun _ : Fin 2 => (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) := by
      rw [h']
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have hc := congrFun hmem 0
    simp at hc
  refine { toNontrivial := hnt, eq_bot_or_eq_top := ?_ }
  intro S
  by_cases hS : S.toSubmodule = ⊥
  · left
    apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = (⊥ : Submodule ℂ (Fin 2 → ℂ))
    exact hS
  · right
    apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = (⊤ : Submodule ℂ (Fin 2 → ℂ))
    apply top_unique
    intro z _
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S.toSubmodule).mp hS
    have hvA : unitaryRep DJ gA v ∈ S.toSubmodule := S.apply_mem_toSubmodule gA hv
    have hvB : unitaryRep DJ gB v ∈ S.toSubmodule := S.apply_mem_toSubmodule gB hv
    have hx_or_y : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_cases h0 : v 0 = 0
      · by_cases h1 : v 1 = 0
        · exfalso
          apply hv0
          funext i
          fin_cases i
          · exact h0
          · exact h1
        · exact Or.inr h1
      · exact Or.inl h0
    have hu_mem := S.toSubmodule.add_mem hvA (S.toSubmodule.smul_mem Complex.I hvB)
    have hw_mem := S.toSubmodule.sub_mem hvA (S.toSubmodule.smul_mem Complex.I hvB)
    set u := unitaryRep DJ gA v + Complex.I • unitaryRep DJ gB v with hu_def
    set w := unitaryRep DJ gA v - Complex.I • unitaryRep DJ gB v with hw_def
    have hu0 : u 0 = 2 * Complex.I * v 1 := by
      simp only [hu_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA0, hB0]
      ring
    have hu1 : u 1 = 0 := by
      simp only [hu_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA1, hB1]
      ring
    have hw0 : w 0 = 0 := by
      simp only [hw_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hA0, hB0]
      ring
    have hw1 : w 1 = 2 * Complex.I * v 0 := by
      simp only [hw_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hA1, hB1]
      ring
    have finish_from_basis (eA eB : Fin 2 → ℂ)
        (heA : eA ∈ S.toSubmodule) (heB : eB ∈ S.toSubmodule)
        (heA0 : eA 0 = 1) (heA1 : eA 1 = 0) (heB0 : eB 0 = 0) (heB1 : eB 1 = 1) : z ∈ S.toSubmodule := by
      have hmem := S.toSubmodule.add_mem (S.toSubmodule.smul_mem (z 0) heA) (S.toSubmodule.smul_mem (z 1) heB)
      have heq : z 0 • eA + z 1 • eB = z := by
        funext i
        fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, heA0, heA1, heB0, heB1]
      rw [heq] at hmem
      exact hmem
    rcases hx_or_y with hx | hy
    · have hc : (2 * Complex.I * v 0) ≠ 0 := by simp [hx]
      have heB := S.toSubmodule.smul_mem (2 * Complex.I * v 0)⁻¹ hw_mem
      have heB0 : ((2 * Complex.I * v 0)⁻¹ • w) 0 = 0 := by
        rw [Pi.smul_apply, smul_eq_mul, hw0, mul_zero]
      have heB1 : ((2 * Complex.I * v 0)⁻¹ • w) 1 = 1 := by
        rw [Pi.smul_apply, smul_eq_mul, hw1]
        exact inv_mul_cancel₀ hc
      have hnext := S.apply_mem_toSubmodule gA heB
      set vA0 := unitaryRep DJ gA ((2 * Complex.I * v 0)⁻¹ • w) with hvA0_def
      have hvA00 : vA0 0 = Complex.I := by
        rw [hvA0_def, hA0, heB1, mul_one]
      have hvA01 : vA0 1 = 0 := by
        rw [hvA0_def, hA1, heB0, mul_zero]
      have heA := S.toSubmodule.smul_mem Complex.I⁻¹ hnext
      apply finish_from_basis (Complex.I⁻¹ • vA0) ((2 * Complex.I * v 0)⁻¹ • w) heA heB
      · rw [Pi.smul_apply, smul_eq_mul, hvA00]
        exact inv_mul_cancel₀ Complex.I_ne_zero
      · rw [Pi.smul_apply, smul_eq_mul, hvA01, mul_zero]
      · exact heB0
      · exact heB1
    · have hc : (2 * Complex.I * v 1) ≠ 0 := by simp [hy]
      have heA := S.toSubmodule.smul_mem (2 * Complex.I * v 1)⁻¹ hu_mem
      have heA0 : ((2 * Complex.I * v 1)⁻¹ • u) 0 = 1 := by
        rw [Pi.smul_apply, smul_eq_mul, hu0]
        exact inv_mul_cancel₀ hc
      have heA1 : ((2 * Complex.I * v 1)⁻¹ • u) 1 = 0 := by
        rw [Pi.smul_apply, smul_eq_mul, hu1, mul_zero]
      have hnext := S.apply_mem_toSubmodule gB heA
      set vB1 := unitaryRep DJ gB ((2 * Complex.I * v 1)⁻¹ • u) with hvB1_def
      have hvB10 : vB1 0 = 0 := by
        rw [hvB1_def, hB0, heA1]
      have hvB11 : vB1 1 = -1 := by
        rw [hvB1_def, hB1, heA0]
      have heB := S.toSubmodule.smul_mem (-1 : ℂ) hnext
      apply finish_from_basis ((2 * Complex.I * v 1)⁻¹ • u) ((-1 : ℂ) • vB1) heA heB heA0 heA1
      · rw [Pi.smul_apply, smul_eq_mul, hvB10, mul_zero]
      · rw [Pi.smul_apply, smul_eq_mul, hvB11]
        ring

/-- Bijection `e8` identifying `ULift Q8` with `Fin 8` (with the identity at index `0`). -/
noncomputable def e8 : ULift.{u, 0} Q8 ≃ Fin 8 where
  toFun g := match g.down with
    | .e => 0 | .ne => 1 | .i => 2 | .ni => 3 | .j => 4 | .nj => 5 | .k => 6 | .nk => 7
  invFun i := ULift.up (![Q8.e, Q8.ne, Q8.i, Q8.ni, Q8.j, Q8.nj, Q8.k, Q8.nk] i)
  left_inv := by rintro ⟨q⟩; cases q <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Left translation transported to `Fin 8`, giving a homomorphism into permutation matrices. -/
noncomputable def piHom : ULift.{u, 0} Q8 →* Equiv.Perm (Fin 8) where
  toFun g :=
    { toFun := fun x => e8 (g * e8.symm x)
      invFun := fun x => e8 (g⁻¹ * e8.symm x)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  map_one' := by
    apply Equiv.ext
    intro x
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    simp [mul_assoc]

noncomputable def DmatHom : ULift.{u, 0} Q8 →* Matrix (Fin 8) (Fin 8) ℂ :=
  (Matrix.permMatrixHom (R := ℂ)).comp piHom

private lemma DmatHom_eq (g : ULift.{u, 0} Q8) :
    DmatHom g = ((piHom g)⁻¹).permMatrix ℂ := rfl

private lemma permMatrixHom_unitary (σ : Equiv.Perm (Fin 8)) :
    (Matrix.permMatrixHom (R := ℂ)) σ ∈ unitary (Matrix (Fin 8) (Fin 8) ℂ) := by
  have heq : (Matrix.permMatrixHom (R := ℂ)) σ = (σ⁻¹).permMatrix ℂ := rfl
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, heq, conjTranspose_permMatrix, inv_inv,
      ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  · rw [heq, Matrix.star_eq_conjTranspose, conjTranspose_permMatrix, inv_inv,
      ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private noncomputable def permUnitaryHom : Equiv.Perm (Fin 8) →* Matrix.unitaryGroup (Fin 8) ℂ where
  toFun σ := ⟨(Matrix.permMatrixHom (R := ℂ)) σ, permMatrixHom_unitary σ⟩
  map_one' := by
    apply Subtype.ext
    exact map_one _
  map_mul' σ τ := by
    apply Subtype.ext
    exact map_mul _ _ _

/-- The left regular permutation representation on dimension `2^3 = 8`. -/
private noncomputable def DU : ULift.{u, 0} Q8 →* Matrix.unitaryGroup (Fin 8) ℂ :=
  permUnitaryHom.comp piHom

/-- Fiducial state supported on the identity element, `ψ = e_{e8 1}`. -/
noncomputable def ψ8 : Fin 8 → ℂ :=
  fun i => if i = (0 : Fin 8) then (1:ℂ) else 0

private lemma hstarψ (i : Fin 8) : star (ψ8 i) = if i = (0 : Fin 8) then (1:ℂ) else 0 := by
  by_cases h : i = (0 : Fin 8) <;> simp [ψ8, h]

private lemma hψnorm : (∑ i : Fin 8, star (ψ8 i) * ψ8 i) = 1 := by
  simp [ψ8]

/-- For the regular permutation state, `l(g) = |<ψ|D_g^†|ψ>|^2` is the delta function at `1`. -/
private lemma lVal_eq (g : ULift.{u, 0} Q8) : lVal.{u} (n := 3) DU ψ8 g = if g = 1 then (1:ℝ) else 0 := by
  show Complex.normSq
    (dotProduct (fun i : Fin 8 => star (ψ8 i))
      (Matrix.mulVec (Matrix.conjTranspose (DmatHom g)) ψ8)) = _
  have hM : Matrix.conjTranspose (DmatHom g) = (piHom g).permMatrix ℂ := by
    rw [DmatHom_eq, conjTranspose_permMatrix, inv_inv]
  rw [hM, permMatrix_mulVec]
  simp only [dotProduct, hstarψ, Function.comp_apply]
  have hsum : (∑ i : Fin 8, (if i = (0:Fin 8) then (1:ℂ) else 0) * ψ8 (piHom g i)) =
      ψ8 (piHom g (0 : Fin 8)) := by
    simp
  rw [hsum]
  have hpi : (piHom g) (0 : Fin 8) = e8 g := by
    change e8 (g * e8.symm 0) = e8 g
    have hsym : e8.symm (0 : Fin 8) = (1 : ULift.{u, 0} Q8) := e8.symm_apply_apply 1
    rw [hsym, mul_one]
  rw [hpi]
  have he1 : e8 (1 : ULift.{u, 0} Q8) = (0 : Fin 8) := rfl
  have hψ : ψ8 (e8 g) = if e8 g = (0 : Fin 8) then (1:ℂ) else 0 := rfl
  rw [hψ]
  by_cases hg : g = 1
  · subst hg
    simp [he1]
  · have hne : e8 g ≠ (0 : Fin 8) := by
      intro h
      apply hg
      apply e8.injective
      rw [he1]
      exact h
    simp [hg, hne]

/-- The unnormalized Fourier coefficient of `l(g) = δ_{g,1}` is `D^J_1 = I_{dJ}`. -/
private lemma lFourier_eq : lFourier.{u} (n := 3) DU ψ8 DJ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  show (∑ g : ULift.{u, 0} Q8, ((lVal.{u} (n := 3) DU ψ8 g : ℝ) : ℂ) • irrMat DJ g) = 1
  rw [Finset.sum_eq_single (1 : ULift.{u, 0} Q8)]
  · simp [lVal_eq, irrMat]
  · intro b _ hb
    simp [lVal_eq b, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

end RankOneFourierCE

open RankOneFourierCE

/-- Confirmed counterexample (`e002`) refuting the p. 8 prose claim (`c008`) that
the Fourier coefficients `l̂(J)` are rank-one projectors: for `G = Q_8`, `n = 3`,
the left regular permutation representation `D`, `ψ = |0^3⟩`, and the 2D Pauli irrep `DJ`,
`l̂(J) = I_2` has trace `2 ≠ 1`. -/
theorem fourier_coeff_not_rank_one_projector : ¬ RankOneFourier.RankOneFourierStatement.{u} := by
  intro hCand
  have hproj := hCand (ULift.{u, 0} Q8) 3 DU ψ8 hψnorm 2 DJ DJ_irreducible
  rw [lFourier_eq] at hproj
  have htr := hproj.2.2
  norm_num at htr

end RankOneFourierSection

end QatlibQuantumMachineLearning.Papers.CovarQKern21
