module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-
Multiplicity-one repair of Eq. (B10) from Glick et al. (arXiv:2105.03406v2), Appendix B:
proves that Eq. (B10) holds identically whenever the irreducible representation `piJ`
occurs with multiplicity one in `D ⊗ D̄` (`Matrix.trace (piProjectorB11 D piJ) = dJ`).
-/

namespace QatlibQuantumMachineLearning.Papers.CovarQKern21

/-!
# Multiplicity-one repair of Eq. (B10) on the doubled space (`r006`)

Proposed repair target (not an original theorem of the paper): keep all original premises of
`c006` (`Candidate`) for Eq. (B10) with `l(g) = leftKernelB3 D ψ g 1` and `Π_J = piProjectorB11 D piJ`,
and add the single multiplicity-one condition `Matrix.trace (piProjectorB11 D piJ) = (dJ : ℂ)`
(rank of `Π_J` on `D ⊗ D̄` equals `d_J`, i.e. multiplicity `m_J = 1` of `piJ` in `D ⊗ D̄`).
-/

open scoped BigOperators

namespace MultiplicityOne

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

/-- Multiplicity-one repair of Eq. (B10): all original `c006` premises plus
`Matrix.trace (piProjectorB11 D piJ) = (dJ : ℂ)` (multiplicity one in `D ⊗ D̄`). -/
def EqB10MultiplicityOneStatement : Prop :=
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
    Matrix.trace (piProjectorB11 D piJ) = (dJ : ℂ) →
    (∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) •
        (piProjectorB11 D piJ *
          Matrix.kronecker (D g) ((D g).map star) * piProjectorB11 D piJ)) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) •
        (piProjectorB11 D piJ *
          Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
          piProjectorB11 D piJ)

end MultiplicityOne

open scoped BigOperators Matrix Kronecker

namespace MultiplicityOne.Aux

private lemma sum_swap {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) : (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b := by
  exact Finset.sum_comm

private lemma sum4_reorder {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d)
      = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, f a b c d := by
        apply Finset.sum_congr rfl
        intro a _
        exact sum_swap (fun b c => ∑ d, f a b c d)
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, f a b c d :=
        sum_swap (fun a c => ∑ b, ∑ d, f a b c d)
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
        apply Finset.sum_congr rfl
        intro c _
        calc (∑ a : α, ∑ b : β, ∑ d : δ, f a b c d)
            = ∑ a : α, ∑ d : δ, ∑ b : β, f a b c d := by
              apply Finset.sum_congr rfl
              intro a _
              exact sum_swap (fun b d => f a b c d)
          _ = ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d :=
              sum_swap (fun a d => ∑ b, f a b c d)

private lemma smul_mul_mat {ι κ μ : Type*} [Fintype κ] (a b : ℂ)
    (M : Matrix ι κ ℂ) (N : Matrix κ μ ℂ) :
    (a • M) * (b • N) = (a * b) • (M * N) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma trace_mul_pi {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B).trace = ∑ m : Fin d, ∑ n : Fin d, A m n * B n m := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private lemma dot_star_ct_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    dotProduct (fun i => star (v i)) (Matrix.mulVec Mᴴ v) =
      star (dotProduct (fun i => star (v i)) (Matrix.mulVec M v)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum,
    star_mul, star_star]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma unitary_rep_inv_conj {G : Type} [Group G] {m : ℕ}
    (ρ : G → Matrix (Fin m) (Fin m) ℂ)
    (h1 : ρ 1 = 1) (hmul : ∀ g h : G, ρ (g * h) = ρ g * ρ h)
    (hunit : ∀ g : G, (ρ g)ᴴ * ρ g = 1 ∧ ρ g * (ρ g)ᴴ = 1)
    (g : G) : ρ (g⁻¹) = (ρ g)ᴴ := by
  have hleft : ρ (g⁻¹) * ρ g = 1 := by
    rw [← hmul, inv_mul_cancel, h1]
  have hright : ρ g * (ρ g)ᴴ = 1 := (hunit g).2
  calc ρ (g⁻¹) = ρ (g⁻¹) * 1 := (mul_one _).symm
    _ = ρ (g⁻¹) * (ρ g * (ρ g)ᴴ) := by rw [hright]
    _ = (ρ (g⁻¹) * ρ g) * (ρ g)ᴴ := by rw [← mul_assoc]
    _ = (ρ g)ᴴ := by rw [hleft, one_mul]

private lemma map_star_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  simp [Matrix.map_mul]

private lemma map_star_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ).map star = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply]

section RepU

variable {G : Type} [Group G] {N : ℕ} (D : G → Matrix (Fin N) (Fin N) ℂ)

noncomputable def Urep (g : G) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.kronecker (D g) ((D g).map star)

private lemma Urep_one (hD1 : D 1 = 1) : Urep D 1 = 1 := by
  unfold Urep Matrix.kronecker
  rw [hD1, map_star_one]
  exact Matrix.one_kronecker_one

private lemma Urep_mul (hDmul : ∀ g h : G, D (g * h) = D g * D h) (g h : G) :
    Urep D (g * h) = Urep D g * Urep D h := by
  unfold Urep Matrix.kronecker
  rw [hDmul, map_star_mul]
  exact Matrix.mul_kronecker_mul (D g) (D h) ((D g).map star) ((D h).map star)

private lemma Urep_inv_mul (hD1 : D 1 = 1) (hDmul : ∀ g h : G, D (g * h) = D g * D h) (g : G) :
    Urep D (g⁻¹) * Urep D g = 1 := by
  rw [← Urep_mul D hDmul, inv_mul_cancel, Urep_one D hD1]

private lemma Urep_mul_inv (hD1 : D 1 = 1) (hDmul : ∀ g h : G, D (g * h) = D g * D h) (g : G) :
    Urep D g * Urep D (g⁻¹) = 1 := by
  rw [← Urep_mul D hDmul, mul_inv_cancel, Urep_one D hD1]

private lemma Urep_conjTranspose (hD1 : D 1 = 1) (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hDunit : ∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1) (g : G) :
    (Urep D g)ᴴ = Urep D (g⁻¹) := by
  have hDinv : D (g⁻¹) = (D g)ᴴ := unitary_rep_inv_conj D hD1 hDmul hDunit g
  have hmap : ((D g).map star)ᴴ = ((D (g⁻¹)).map star) := by
    rw [hDinv]
    ext i j
    simp
  unfold Urep Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, hmap, hDinv]

omit [Group G] in
private lemma Urep_mulVec_pairConjVec (ψ : Fin N → ℂ) (g : G) :
    Matrix.mulVec (Urep D g) (pairConjVec ψ) =
      pairConjVec (Matrix.mulVec (D g) ψ) := by
  ext p
  obtain ⟨i, j⟩ := p
  show (∑ q : Fin N × Fin N, Urep D g (i, j) q * pairConjVec ψ q) =
    Matrix.mulVec (D g) ψ i * star (Matrix.mulVec (D g) ψ j)
  rw [Fintype.sum_prod_type]
  simp only [Urep, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.map_apply, pairConjVec]
  have hrhs : Matrix.mulVec (D g) ψ i * star (Matrix.mulVec (D g) ψ j) =
      ∑ k : Fin N, ∑ l : Fin N, star (D g j l) * star (ψ l) * (D g i k * ψ k) := by
    show (∑ x, D g i x * ψ x) * star (∑ y, D g j y * ψ y) = _
    rw [star_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [star_mul]
    ring
  rw [hrhs]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end RepU

section KFacts

variable {G : Type} [Group G] {n : ℕ} (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  (ψ : Fin (2 ^ n) → ℂ)

noncomputable def ampA (g : G) : ℂ :=
  dotProduct (fun i => star (ψ i)) (Matrix.mulVec (D g) ψ)

private lemma leftK_eq_normSq_amp (hD1 : D 1 = 1) (g : G) :
    leftKernelB3 D ψ g 1 = Complex.normSq (ampA D ψ g) := by
  unfold leftKernelB3 ampA
  rw [hD1, mul_one, dot_star_ct_mulVec, Complex.star_def, Complex.normSq_conj]

private lemma leftK_cast_eq_amp_mul_star (hD1 : D 1 = 1) (g : G) :
    (leftKernelB3 D ψ g 1 : ℂ) = ampA D ψ g * star (ampA D ψ g) := by
  rw [leftK_eq_normSq_amp D ψ hD1 g, Complex.star_def]
  exact (Complex.mul_conj _).symm

private lemma leftK_inv (hD1 : D 1 = 1) (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hDunit : ∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1) (g : G) :
    leftKernelB3 D ψ g⁻¹ 1 = leftKernelB3 D ψ g 1 := by
  rw [leftK_eq_normSq_amp D ψ hD1 g⁻¹, leftK_eq_normSq_amp D ψ hD1 g]
  have hDinv : D (g⁻¹) = (D g)ᴴ := unitary_rep_inv_conj D hD1 hDmul hDunit g
  unfold ampA
  rw [hDinv, dot_star_ct_mulVec, Complex.star_def, Complex.normSq_conj]

private lemma leftK_eq_pair_inner (hD1 : D 1 = 1) (g : G) :
    (leftKernelB3 D ψ g 1 : ℂ) =
      dotProduct (fun p => star (pairConjVec ψ p))
        (Matrix.mulVec (Urep D g) (pairConjVec ψ)) := by
  rw [leftK_cast_eq_amp_mul_star D ψ hD1 g, Urep_mulVec_pairConjVec D ψ g]
  unfold ampA
  generalize Matrix.mulVec (D g) ψ = v
  symm
  calc dotProduct (fun p => star (pairConjVec ψ p)) (pairConjVec v) =
      ∑ i, ∑ j, (star (ψ i) * v i) * (ψ j * star (v j)) := by
        unfold dotProduct pairConjVec
        rw [Fintype.sum_prod_type]
        dsimp only
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [star_mul, star_star]
        ring
    _ = (∑ i, star (ψ i) * v i) * (∑ j, ψ j * star (v j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = dotProduct (fun i => star (ψ i)) v * star (dotProduct (fun i => star (ψ i)) v) := by
        unfold dotProduct
        congr 1
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [star_mul, star_star]
        ring

end KFacts

private lemma mul_single_mul_entry {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (j l i k : Fin d) :
    (A * Matrix.single j l (1 : ℂ) * B) i k = A i j * B l k := by
  rw [Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.mulVec_single_one, Matrix.single_one_vecMul]
  rfl

private lemma trace_single_one {d : ℕ} (j l : Fin d) :
    (Matrix.single j l (1 : ℂ)).trace = if j = l then (1 : ℂ) else 0 := by
  by_cases h : j = l <;> simp [Matrix.trace, h]

private lemma pi_avg_eq {G : Type} [Group G] [Fintype G] {d : ℕ} (hd : 0 < d)
    (pi : G → Matrix (Fin d) (Fin d) ℂ)
    (h1 : pi 1 = 1) (hmul : ∀ g h : G, pi (g * h) = pi g * pi h)
    (hcomm : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, M * pi g = pi g * M) → ∃ c : ℂ, M = c • 1)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ g : G, pi g * X * pi (g⁻¹) =
      (((Fintype.card G : ℂ) / (d : ℂ)) * Matrix.trace X) • 1 := by
  have _hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hinv_mul : ∀ g : G, pi (g⁻¹) * pi g = 1 := by
    intro g
    rw [← hmul, inv_mul_cancel, h1]
  set T : Matrix (Fin d) (Fin d) ℂ := ∑ g : G, pi g * X * pi (g⁻¹) with hT
  have hTcomm : ∀ h : G, T * pi h = pi h * T := by
    intro h
    have h1s : pi h * T = ∑ g : G, pi (h * g) * X * pi (g⁻¹) := by
      rw [hT, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp only [hmul, mul_assoc]
    have h2s : T * pi h = ∑ g : G, pi g * X * pi (g⁻¹ * h) := by
      rw [hT, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      simp only [hmul, mul_assoc]
    have hswap : ∑ g : G, pi (h * g) * X * pi (g⁻¹) =
        ∑ k : G, pi k * X * pi (k⁻¹ * h) := by
      have hs := Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g : G => pi (h * g) * X * pi (g⁻¹))
      simpa [Equiv.coe_mulLeft, mul_inv_rev] using hs.symm
    exact h2s.trans (hswap.symm.trans h1s.symm)
  obtain ⟨c, hc⟩ := hcomm T hTcomm
  have htrT : Matrix.trace T = (Fintype.card G : ℂ) * Matrix.trace X := by
    rw [hT, Matrix.trace_sum]
    have hterm : ∀ g : G, Matrix.trace (pi g * X * pi (g⁻¹)) = Matrix.trace X := by
      intro g
      rw [Matrix.trace_mul_comm (pi g * X) (pi (g⁻¹)), ← mul_assoc, hinv_mul, one_mul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htrc := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => Matrix.trace M) hc
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, htrT] at htrc
  have hc2 : c = ((Fintype.card G : ℂ) * Matrix.trace X) / (d : ℂ) :=
    (eq_div_iff _hd_ne).mpr htrc.symm
  rw [hc, hc2]
  congr 1
  ring

private lemma pi_sol {G : Type} [Group G] [Fintype G] {d : ℕ} (hd : 0 < d)
    (pi : G → Matrix (Fin d) (Fin d) ℂ)
    (h1 : pi 1 = 1) (hmul : ∀ g h : G, pi (g * h) = pi g * pi h)
    (hunit : ∀ g : G, (pi g)ᴴ * pi g = 1 ∧ pi g * (pi g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, M * pi g = pi g * M) → ∃ c : ℂ, M = c • 1)
    (i j k l : Fin d) :
    ∑ g : G, (pi g) i j * star ((pi g) k l) =
      ((Fintype.card G : ℂ) / (d : ℂ)) * (if i = k then (if j = l then 1 else 0) else 0) := by
  have hA := pi_avg_eq hd pi h1 hmul hcomm (Matrix.single j l (1 : ℂ))
  have hinv := unitary_rep_inv_conj pi h1 hmul hunit
  have hcon := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i k) hA
  simp only [Matrix.sum_apply, mul_single_mul_entry, Matrix.smul_apply, Matrix.one_apply,
    trace_single_one, smul_eq_mul, hinv, Matrix.conjTranspose_apply] at hcon
  rw [hcon]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

private lemma pi_char_norm_sum {G : Type} [Group G] [Fintype G] {d : ℕ} (hd : 0 < d)
    (pi : G → Matrix (Fin d) (Fin d) ℂ)
    (hpi1 : pi 1 = 1) (hmul : ∀ g h : G, pi (g * h) = pi g * pi h)
    (hunit : ∀ g : G, (pi g)ᴴ * pi g = 1 ∧ pi g * (pi g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, M * pi g = pi g * M) → ∃ c : ℂ, M = c • 1) :
    ∑ h : G, star (Matrix.trace (pi h)) * Matrix.trace (pi h) = (Fintype.card G : ℂ) := by
  have _hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have htr : ∀ h : G, Matrix.trace (pi h) = ∑ n : Fin d, (pi h) n n := by
    intro h
    simp [Matrix.trace]
  have hstar : ∀ h : G, star (Matrix.trace (pi h)) = ∑ m : Fin d, star ((pi h) m m) := by
    intro h
    rw [htr h, star_sum]
  have hA : (∑ h : G, star (Matrix.trace (pi h)) * Matrix.trace (pi h)) =
      ∑ h : G, ∑ m : Fin d, ∑ n : Fin d, star ((pi h) m m) * (pi h) n n := by
    apply Finset.sum_congr rfl
    intro h _
    rw [hstar h, htr h, Fintype.sum_mul_sum]
  rw [hA]
  calc (∑ h : G, ∑ m : Fin d, ∑ n : Fin d, star ((pi h) m m) * (pi h) n n) =
      ∑ m : Fin d, ∑ h : G, ∑ n : Fin d, star ((pi h) m m) * (pi h) n n :=
        sum_swap (fun h m => ∑ n : Fin d, star ((pi h) m m) * (pi h) n n)
    _ = ∑ m : Fin d, ∑ n : Fin d, ∑ h : G, star ((pi h) m m) * (pi h) n n := by
        apply Finset.sum_congr rfl
        intro m _
        exact sum_swap (fun h n => star ((pi h) m m) * (pi h) n n)
    _ = _ := by
        have hsol : ∀ m n : Fin d, (∑ h : G, star ((pi h) m m) * (pi h) n n) =
            ((Fintype.card G : ℂ) / (d : ℂ)) * (if n = m then (if n = m then 1 else 0) else 0) := by
          intro m n
          have h := pi_sol hd pi hpi1 hmul hunit hcomm n n m m
          simpa only [mul_comm] using h
        simp only [hsol]
        have hsum : ∀ m : Fin d, (∑ n : Fin d,
            ((Fintype.card G : ℂ) / (d : ℂ)) * (if n = m then (if n = m then 1 else 0) else 0)) =
            (Fintype.card G : ℂ) / (d : ℂ) := by
          intro m
          rw [Finset.sum_eq_single m]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hm
            exact (hm (Finset.mem_univ m)).elim
        simp only [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [mul_comm, div_mul_cancel₀ _ _hd_ne]

noncomputable def piCharProj {G : Type} [Group G] [Fintype G] {d : ℕ}
    (pi : G → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) / (Fintype.card G : ℂ)) •
    ∑ h : G, star (Matrix.trace (pi h)) • pi h

private lemma piCharProj_eq_one {G : Type} [Group G] [Fintype G] {d : ℕ} (hd : 0 < d)
    (pi : G → Matrix (Fin d) (Fin d) ℂ)
    (h1 : pi 1 = 1) (hmul : ∀ g h : G, pi (g * h) = pi g * pi h)
    (hunit : ∀ g : G, (pi g)ᴴ * pi g = 1 ∧ pi g * (pi g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, M * pi g = pi g * M) → ∃ c : ℂ, M = c • 1) :
    piCharProj pi = 1 := by
  have _hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have _hGcard_ne : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcomm_self : ∀ g : G, piCharProj pi * pi g = pi g * piCharProj pi := by
    intro g
    have hleft : piCharProj pi * pi g =
        ((d : ℂ) / (Fintype.card G : ℂ)) •
          ∑ k : G, star (Matrix.trace (pi (k * g⁻¹))) • pi k := by
      unfold piCharProj
      rw [Matrix.smul_mul, Matrix.sum_mul]
      simp only [Matrix.smul_mul, ← hmul]
      apply congrArg (fun M : Matrix (Fin d) (Fin d) ℂ =>
        (((d : ℂ) / (Fintype.card G : ℂ)) • M))
      apply Fintype.sum_equiv (Equiv.mulRight g)
      intro x
      simp
    have hright : pi g * piCharProj pi =
        ((d : ℂ) / (Fintype.card G : ℂ)) •
          ∑ k : G, star (Matrix.trace (pi (g⁻¹ * k))) • pi k := by
      unfold piCharProj
      rw [Matrix.mul_smul, Matrix.mul_sum]
      simp only [Matrix.mul_smul, ← hmul]
      apply congrArg (fun M : Matrix (Fin d) (Fin d) ℂ =>
        (((d : ℂ) / (Fintype.card G : ℂ)) • M))
      apply Fintype.sum_equiv (Equiv.mulLeft g)
      intro x
      simp
    rw [hleft, hright]
    apply congrArg (fun M : Matrix (Fin d) (Fin d) ℂ =>
      (((d : ℂ) / (Fintype.card G : ℂ)) • M))
    apply Finset.sum_congr rfl
    intro k _
    have htr : Matrix.trace (pi (k * g⁻¹)) = Matrix.trace (pi (g⁻¹ * k)) := by
      rw [hmul, hmul, Matrix.trace_mul_comm]
    rw [htr]
  obtain ⟨c, hc⟩ := hcomm (piCharProj pi) hcomm_self
  have htr : Matrix.trace (piCharProj pi) = (d : ℂ) := by
    unfold piCharProj
    simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    rw [pi_char_norm_sum hd pi h1 hmul hunit hcomm, div_mul_cancel₀ _ _hGcard_ne]
  rw [hc] at htr
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hc1 : c = 1 := mul_right_cancel₀ _hd_ne (by rw [one_mul]; exact htr)
  rw [hc, hc1, one_smul]

private lemma sum_single_sandwich {ι : Type*} [DecidableEq ι] {d : ℕ}
    (p : ι) (M : Matrix (Fin d) (Fin d) ℂ) :
    (∑ m : Fin d, Matrix.single p m (1 : ℂ) * M * Matrix.single m p (1 : ℂ)) =
      Matrix.trace M • Matrix.single p p (1 : ℂ) := by
  have h1 : ∀ m : Fin d, Matrix.single p m (1 : ℂ) * M * Matrix.single m p (1 : ℂ)
      = (M m m) • Matrix.single p p (1 : ℂ) := by
    intro m
    rw [Matrix.single_mul_mul_single, Matrix.smul_single]
    simp
  simp only [h1]
  rw [← Finset.sum_smul]
  congr 1

private lemma sum_diag_sandwich {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    (∑ p : ι, A * Matrix.single p p (1 : ℂ) * B) = A * B := by
  calc (∑ p : ι, A * Matrix.single p p (1 : ℂ) * B)
      = A * (∑ p : ι, Matrix.single p p (1 : ℂ)) * B := by
        simp only [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    _ = A * B := by
        rw [Matrix.sum_single_one, mul_one]

private lemma inner_m_general {ι : Type*} [DecidableEq ι] [Fintype ι] {d : ℕ}
    (A B : Matrix ι ι ℂ) (p : ι) (M : Matrix (Fin d) (Fin d) ℂ) :
    (∑ m : Fin d, A * (Matrix.single p m (1 : ℂ) * M * (Matrix.single p m (1 : ℂ))ᴴ) * B) =
      Matrix.trace M • (A * Matrix.single p p (1 : ℂ) * B) := by
  calc (∑ m : Fin d, A * (Matrix.single p m (1 : ℂ) * M * (Matrix.single p m (1 : ℂ))ᴴ) * B)
      = ∑ m : Fin d, A * (Matrix.single p m (1 : ℂ) * M * Matrix.single m p (1 : ℂ)) * B := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Matrix.conjTranspose_single, star_one]
    _ = A * (∑ m : Fin d, Matrix.single p m (1 : ℂ) * M * Matrix.single m p (1 : ℂ)) * B := by
        simp only [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    _ = A * (Matrix.trace M • Matrix.single p p (1 : ℂ)) * B := by
        rw [sum_single_sandwich]
    _ = Matrix.trace M • (A * Matrix.single p p (1 : ℂ) * B) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma eq_zero_of_trace_ct_mul_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ ℂ) (h : Matrix.trace (Aᴴ * A) = 0) : A = 0 := by
  have hterm : ∀ k : κ, (Aᴴ * A) k k = ∑ i : ι, ((Complex.normSq (A i k) : ℝ) : ℂ) := by
    intro k
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_apply, mul_comm (star (A i k)) (A i k), Complex.star_def]
    exact Complex.mul_conj _
  have htrace_eq : Matrix.trace (Aᴴ * A) = ∑ k : κ, ∑ i : ι, ((Complex.normSq (A i k) : ℝ) : ℂ) := by
    have h1 : Matrix.trace (Aᴴ * A) = ∑ k : κ, (Aᴴ * A) k k := by
      simp only [Matrix.trace, Matrix.diag_apply]
    rw [h1]
    exact Finset.sum_congr rfl (fun k _ => hterm k)
  rw [htrace_eq] at h
  have hre : (∑ k : κ, ∑ i : ι, Complex.normSq (A i k) : ℝ) = 0 := by
    have hre0 := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre0
    exact hre0
  have hnn1 : ∀ k ∈ Finset.univ, 0 ≤ ∑ i : ι, Complex.normSq (A i k) := by
    intro k _
    exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (A i k))
  apply Matrix.ext
  intro r c
  have hsumc : (∑ i : ι, Complex.normSq (A i c)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hre c (Finset.mem_univ c)
  have hnn2 : ∀ i ∈ Finset.univ, 0 ≤ Complex.normSq (A i c) := by
    intro i _
    exact Complex.normSq_nonneg (A i c)
  have hnorm : Complex.normSq (A r c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hsumc r (Finset.mem_univ r)
  have hAz : A r c = 0 := Complex.normSq_eq_zero.mp hnorm
  exact hAz

private lemma proj_eq_of_rank_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {P : Matrix ι ι ℂ} {T : Matrix ι (Fin d) ℂ} {α : ℂ}
    (hPherm : Pᴴ = P) (hPidem : P * P = P)
    (hα : Tᴴ * T = α • 1) (hα0 : α ≠ 0) (hαstar : star α = α)
    (hPT : P * T = T) (htrP : Matrix.trace P = (d : ℂ)) :
    T * Tᴴ = α • P := by
  have hTP : Tᴴ * P = Tᴴ := by
    have h1 : (P * T)ᴴ = Tᴴ := congrArg (fun M : Matrix ι (Fin d) ℂ => Mᴴ) hPT
    rw [Matrix.conjTranspose_mul, hPherm] at h1
    exact h1
  let Q : Matrix ι ι ℂ := (α⁻¹ : ℂ) • (T * Tᴴ)
  have hQdef : Q = (α⁻¹ : ℂ) • (T * Tᴴ) := rfl
  have hPA : P * (T * Tᴴ) = T * Tᴴ := by
    rw [← Matrix.mul_assoc, hPT]
  have hAP : (T * Tᴴ) * P = T * Tᴴ := by
    rw [Matrix.mul_assoc, hTP]
  have hA_herm : (T * Tᴴ)ᴴ = T * Tᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hA2 : (T * Tᴴ) * (T * Tᴴ) = α • (T * Tᴴ) := by
    have e1 : (T * Tᴴ) * (T * Tᴴ) = (T * (Tᴴ * T)) * Tᴴ := by simp only [Matrix.mul_assoc]
    rw [e1, hα, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hQ_herm : Qᴴ = Q := by
    rw [hQdef, Matrix.conjTranspose_smul, star_inv₀, hαstar, hA_herm]
  have hP_Q : P * Q = Q := by
    rw [hQdef, Matrix.mul_smul, hPA]
  have hQ_P : Q * P = Q := by
    rw [hQdef, Matrix.smul_mul, hAP]
  have hQ_idem : Q * Q = Q := by
    have hsc : ((α⁻¹ : ℂ) * α⁻¹) * α = α⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hα0, mul_one]
    rw [hQdef, smul_mul_mat, hA2, smul_smul, hsc]
  have htrQ : Matrix.trace Q = (d : ℂ) := by
    rw [hQdef, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm T Tᴴ, hα,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hα0, one_mul]
  have hD_herm : (P - Q)ᴴ = P - Q := by
    rw [Matrix.conjTranspose_sub, hPherm, hQ_herm]
  have hD_idem : (P - Q) * (P - Q) = P - Q := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [hPidem, hP_Q, hQ_P, hQ_idem, sub_self Q, sub_zero]
  have htrQ0 : Matrix.trace ((P - Q)ᴴ * (P - Q)) = 0 := by
    rw [hD_herm, hD_idem, Matrix.trace_sub, htrP, htrQ, sub_self]
  have hPQzero : P - Q = 0 := eq_zero_of_trace_ct_mul_eq_zero (P - Q) htrQ0
  have hQeqP : Q = P := (sub_eq_zero.mp hPQzero).symm
  rw [hQdef] at hQeqP
  have hfin : α • ((α⁻¹ : ℂ) • (T * Tᴴ)) = α • P :=
    congrArg (fun M : Matrix ι ι ℂ => α • M) hQeqP
  rw [smul_smul, mul_inv_cancel₀ hα0, one_smul] at hfin
  exact hfin

noncomputable def Tmat {G : Type} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ)
    (p : Fin (2 ^ n) × Fin (2 ^ n)) (m : Fin dJ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin dJ) ℂ :=
  ∑ h : G, Urep D h * Matrix.single p m (1 : ℂ) * piJ (h⁻¹)

noncomputable def Bmat {G : Type} [Fintype G] {n dJ : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ)
    (n' m' : Fin dJ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  ∑ s : G, star ((piJ s) n' m') • Urep D s

section Iso

variable {G : Type} [Group G] [Fintype G] {n dJ : ℕ}
  {D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  {piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ}

local notation "cP" => ((dJ : ℂ) / (Fintype.card G : ℂ))

omit [Fintype G] in
private lemma piJ_trace_inv (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1) (g : G) :
    Matrix.trace (piJ (g⁻¹)) = star (Matrix.trace (piJ g)) := by
  rw [unitary_rep_inv_conj piJ hpi1 hpimul hpiunit g, Matrix.trace_conjTranspose]

omit [Fintype G] in
private lemma piJ_inv_ct (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1) (g : G) :
    (piJ (g⁻¹))ᴴ = piJ g := by
  rw [← unitary_rep_inv_conj piJ hpi1 hpimul hpiunit (g⁻¹), inv_inv]

private lemma P_sum : piProjectorB11 D piJ =
    ∑ h : G, (cP * star (Matrix.trace (piJ h))) • Urep D h := by
  unfold piProjectorB11
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [smul_smul, Urep]

private lemma P_formB (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1) :
    piProjectorB11 D piJ =
      ∑ g : G, (cP * Matrix.trace (piJ g)) • Urep D (g⁻¹) := by
  rw [P_sum]
  calc (∑ h : G, (cP * star (Matrix.trace (piJ h))) • Urep D h) =
      ∑ h : G, (cP * Matrix.trace (piJ (h⁻¹))) • Urep D h := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← piJ_trace_inv hpi1 hpimul hpiunit h]
    _ = ∑ g : G, (cP * Matrix.trace (piJ g)) • Urep D (g⁻¹) := by
        apply Fintype.sum_equiv (Equiv.inv G)
        intro x
        simp

private lemma P_comm_U (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h) (g : G) :
    piProjectorB11 D piJ * Urep D g = Urep D g * piProjectorB11 D piJ := by
  have hL : piProjectorB11 D piJ * Urep D g =
      ∑ k : G, (cP * star (Matrix.trace (piJ (k * g⁻¹)))) • Urep D k := by
    calc piProjectorB11 D piJ * Urep D g =
        ∑ h : G, (cP * star (Matrix.trace (piJ h))) • Urep D (h * g) := by
          rw [P_sum, Matrix.sum_mul]
          apply Finset.sum_congr rfl
          intro h _
          rw [Matrix.smul_mul, Urep_mul D hDmul]
      _ = ∑ k : G, (cP * star (Matrix.trace (piJ (k * g⁻¹)))) • Urep D k := by
          apply Fintype.sum_equiv (Equiv.mulRight g)
          intro x
          simp
  have hR : Urep D g * piProjectorB11 D piJ =
      ∑ k : G, (cP * star (Matrix.trace (piJ (g⁻¹ * k)))) • Urep D k := by
    calc Urep D g * piProjectorB11 D piJ =
        ∑ h : G, (cP * star (Matrix.trace (piJ h))) • Urep D (g * h) := by
          rw [P_sum, Matrix.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          rw [Matrix.mul_smul, Urep_mul D hDmul]
      _ = ∑ k : G, (cP * star (Matrix.trace (piJ (g⁻¹ * k)))) • Urep D k := by
          apply Fintype.sum_equiv (Equiv.mulLeft g)
          intro x
          simp
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro k _
  have htr : Matrix.trace (piJ (k * g⁻¹)) = Matrix.trace (piJ (g⁻¹ * k)) := by
    rw [hpimul, hpimul, Matrix.trace_mul_comm]
  rw [htr]

private lemma P_herm (hD1 : D 1 = 1) (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hDunit : ∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1)
    (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1) :
    (piProjectorB11 D piJ)ᴴ = piProjectorB11 D piJ := by
  have hcP_star : star cP = cP := by
    simp
  rw [P_sum, Matrix.conjTranspose_sum]
  calc (∑ h : G, ((cP * star (Matrix.trace (piJ h))) • Urep D h)ᴴ) =
      ∑ h : G, (cP * Matrix.trace (piJ h)) • Urep D (h⁻¹) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [Matrix.conjTranspose_smul, Urep_conjTranspose D hD1 hDmul hDunit,
          star_mul, star_star, hcP_star, mul_comm (Matrix.trace (piJ h)) cP]
    _ = ∑ k : G, (cP * star (Matrix.trace (piJ k))) • Urep D k := by
        apply Fintype.sum_equiv (Equiv.inv G)
        intro x
        change ((cP * Matrix.trace (piJ x)) • Urep D x⁻¹) =
          ((cP * star (Matrix.trace (piJ x⁻¹))) • Urep D x⁻¹)
        rw [piJ_trace_inv hpi1 hpimul hpiunit x, star_star]

private lemma pi_conv_entry (hdJ : 0 < dJ) (hpi1 : piJ 1 = 1)
    (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (k : G) (n m : Fin dJ) :
    (∑ h : G, Matrix.trace (piJ h) * star ((piJ (h * k)) n m)) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) * star ((piJ k) n m) := by
  have htr : ∀ h : G, Matrix.trace (piJ h) = ∑ p : Fin dJ, (piJ h) p p := by
    intro h
    simp [Matrix.trace]
  have hstar : ∀ h : G, star ((piJ (h * k)) n m) =
      ∑ r : Fin dJ, star ((piJ h) n r) * star ((piJ k) r m) := by
    intro h
    have e : (piJ (h * k)) n m = ∑ r : Fin dJ, (piJ h) n r * (piJ k) r m := by
      rw [hpimul h k, Matrix.mul_apply]
    rw [e, star_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [star_mul]
    ring
  have hterm : ∀ h : G, Matrix.trace (piJ h) * star ((piJ (h * k)) n m) =
      ∑ p : Fin dJ, ∑ r : Fin dJ, ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m) := by
    intro h
    rw [htr h, hstar h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hinner_h : ∀ p r : Fin dJ, (∑ h : G, ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m)) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) * (if p = n then (if p = r then 1 else 0) else 0) * star ((piJ k) r m) := by
    intro p r
    rw [← Finset.sum_mul, pi_sol hdJ piJ hpi1 hpimul hpiunit hcomm p p n r]
  have hr_sum : ∀ p : Fin dJ, (∑ r : Fin dJ,
      (((Fintype.card G : ℂ) / (dJ : ℂ)) *
        (if p = n then (if p = r then 1 else 0) else 0)) * star ((piJ k) r m)) =
      if p = n then ((Fintype.card G : ℂ) / (dJ : ℂ)) * star ((piJ k) n m) else 0 := by
    intro p
    by_cases hpn : p = n
    · subst hpn
      simp
    · simp [hpn]
  have hsum1 : (∑ h : G, Matrix.trace (piJ h) * star ((piJ (h * k)) n m)) =
      ∑ p : Fin dJ, ∑ r : Fin dJ, ∑ h : G,
        ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m) := by
    calc (∑ h : G, Matrix.trace (piJ h) * star ((piJ (h * k)) n m)) =
        ∑ h : G, ∑ p : Fin dJ, ∑ r : Fin dJ,
          ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m) := by
          apply Finset.sum_congr rfl
          intro h _
          exact hterm h
      _ = ∑ p : Fin dJ, ∑ h : G, ∑ r : Fin dJ,
          ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m) :=
          sum_swap (fun h p => ∑ r : Fin dJ,
            ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m))
      _ = ∑ p : Fin dJ, ∑ r : Fin dJ, ∑ h : G,
          ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m) := by
          apply Finset.sum_congr rfl
          intro p _
          exact sum_swap (fun h r =>
            ((piJ h) p p * star ((piJ h) n r)) * star ((piJ k) r m))
  rw [hsum1]
  simp only [hinner_h]
  simp only [hr_sum]
  simp

private lemma char_conv_trace (hdJ : 0 < dJ) (hpi1 : piJ 1 = 1)
    (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1) (k : G) :
    (∑ g : G, Matrix.trace (piJ g) * star (Matrix.trace (piJ (g * k)))) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) * star (Matrix.trace (piJ k)) := by
  have htrk : Matrix.trace (piJ k) = ∑ n : Fin dJ, (piJ k) n n := by
    simp only [Matrix.trace, Matrix.diag_apply]
  calc (∑ g : G, Matrix.trace (piJ g) * star (Matrix.trace (piJ (g * k)))) =
      ∑ h : G, ∑ n : Fin dJ, Matrix.trace (piJ h) * star ((piJ (h * k)) n n) := by
        apply Finset.sum_congr rfl
        intro h _
        have htrM : Matrix.trace (piJ (h * k)) = ∑ n : Fin dJ, (piJ (h * k)) n n := by
          simp only [Matrix.trace, Matrix.diag_apply]
        rw [htrM, star_sum, Finset.mul_sum]
    _ = ∑ n : Fin dJ, ∑ h : G, Matrix.trace (piJ h) * star ((piJ (h * k)) n n) :=
        sum_swap (fun h n => Matrix.trace (piJ h) * star ((piJ (h * k)) n n))
    _ = ∑ n : Fin dJ, ((Fintype.card G : ℂ) / (dJ : ℂ)) * star ((piJ k) n n) := by
        apply Finset.sum_congr rfl
        intro n _
        exact pi_conv_entry hdJ hpi1 hpimul hpiunit hcomm k n n
    _ = ((Fintype.card G : ℂ) / (dJ : ℂ)) * star (Matrix.trace (piJ k)) := by
        rw [← Finset.mul_sum, ← star_sum, ← htrk]

private lemma P_idem (hdJ : 0 < dJ) (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1) :
    piProjectorB11 D piJ * piProjectorB11 D piJ = piProjectorB11 D piJ := by
  have _hd_ne : (dJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdJ)
  have _hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrein : ∀ g : G, (∑ h : G,
      ((cP * Matrix.trace (piJ g)) * (cP * star (Matrix.trace (piJ h)))) • Urep D (g⁻¹ * h)) =
      ∑ k : G, ((cP * Matrix.trace (piJ g)) *
        (cP * star (Matrix.trace (piJ (g * k))))) • Urep D k := by
    intro g
    apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
    intro x
    simp
  calc piProjectorB11 D piJ * piProjectorB11 D piJ =
      (∑ g : G, (cP * Matrix.trace (piJ g)) • Urep D (g⁻¹)) * piProjectorB11 D piJ :=
        congrArg (fun M : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ =>
          M * piProjectorB11 D piJ) (P_formB hpi1 hpimul hpiunit)
    _ = (∑ g : G, (cP * Matrix.trace (piJ g)) • Urep D (g⁻¹)) *
        (∑ h : G, (cP * star (Matrix.trace (piJ h))) • Urep D h) :=
        congrArg (fun M : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ =>
          (∑ g : G, (cP * Matrix.trace (piJ g)) • Urep D (g⁻¹)) * M) P_sum
    _ = ∑ g : G, ∑ h : G,
        ((cP * Matrix.trace (piJ g)) * (cP * star (Matrix.trace (piJ h)))) • Urep D (g⁻¹ * h) := by
        rw [Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro g _
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [smul_mul_mat, Urep_mul D hDmul]
    _ = ∑ g : G, ∑ k : G,
        ((cP * Matrix.trace (piJ g)) * (cP * star (Matrix.trace (piJ (g * k))))) • Urep D k := by
        apply Finset.sum_congr rfl
        intro g _
        exact hrein g
    _ = ∑ k : G, ∑ g : G,
        ((cP * Matrix.trace (piJ g)) * (cP * star (Matrix.trace (piJ (g * k))))) • Urep D k :=
        sum_swap (fun g k : G =>
          ((cP * Matrix.trace (piJ g)) * (cP * star (Matrix.trace (piJ (g * k))))) • Urep D k)
    _ = piProjectorB11 D piJ := by
        rw [P_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_smul]
        congr 1
        have hfactor : ∀ g : G, ((cP * Matrix.trace (piJ g)) *
            (cP * star (Matrix.trace (piJ (g * k))))) =
            (cP * cP) * (Matrix.trace (piJ g) * star (Matrix.trace (piJ (g * k)))) := by
          intro g
          ring
        have hsum : (∑ g : G, ((cP * Matrix.trace (piJ g)) *
            (cP * star (Matrix.trace (piJ (g * k)))))) =
            (cP * cP) * ∑ g : G, (Matrix.trace (piJ g) *
              star (Matrix.trace (piJ (g * k)))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun g _ => hfactor g)
        rw [hsum, char_conv_trace hdJ hpi1 hpimul hpiunit hcomm k]
        field_simp

private lemma P_mul_intertwiner (hdJ : 0 < dJ) (hpi1 : piJ 1 = 1)
    (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (T : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin dJ) ℂ)
    (hT : ∀ h : G, Urep D h * T = T * piJ h) :
    piProjectorB11 D piJ * T = T := by
  have hS : (∑ h : G, star (Matrix.trace (piJ h)) • Urep D h) * T =
      T * (∑ h : G, star (Matrix.trace (piJ h)) • piJ h) := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [Matrix.smul_mul, Matrix.mul_smul, hT h]
  have hPTc : piProjectorB11 D piJ * T = T * piCharProj piJ := by
    have hPi : piProjectorB11 D piJ =
        ((dJ : ℂ) / (Fintype.card G : ℂ)) • ∑ h : G, star (Matrix.trace (piJ h)) • Urep D h := rfl
    rw [hPi]
    unfold piCharProj
    rw [Matrix.smul_mul, Matrix.mul_smul, hS]
  rw [hPTc, piCharProj_eq_one hdJ piJ hpi1 hpimul hpiunit hcomm, Matrix.mul_one]

private lemma pi_sum_single (hdJ : 0 < dJ) (hpi1 : piJ 1 = 1)
    (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (n m : Fin dJ) :
    (∑ s : G, star ((piJ s) n m) • piJ s) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) • Matrix.single n m (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [show (∑ s : G, star ((piJ s) n m) * (piJ s) a b) =
      ∑ s : G, (piJ s) a b * star ((piJ s) n m) from
    Finset.sum_congr rfl (fun s _ => mul_comm _ _)]
  rw [pi_sol hdJ piJ hpi1 hpimul hpiunit hcomm a b n m]
  by_cases h1 : a = n
  · subst h1
    by_cases h2 : b = m
    · subst h2
      simp
    · have h2' : m ≠ b := Ne.symm h2
      simp [h2, h2']
  · have h1' : n ≠ a := Ne.symm h1
    simp [h1, h1']

private lemma Bmat_mul_T (hdJ : 0 < dJ) (hpi1 : piJ 1 = 1)
    (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (T : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin dJ) ℂ)
    (hT : ∀ g : G, Urep D g * T = T * piJ g)
    (n m : Fin dJ) :
    Bmat D piJ n m * T =
      T * (((Fintype.card G : ℂ) / (dJ : ℂ)) • Matrix.single n m (1 : ℂ)) := by
  calc Bmat D piJ n m * T = T * (∑ s : G, star ((piJ s) n m) • piJ s) := by
        unfold Bmat
        rw [Matrix.sum_mul, Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [Matrix.smul_mul, Matrix.mul_smul, hT s]
    _ = T * (((Fintype.card G : ℂ) / (dJ : ℂ)) • Matrix.single n m (1 : ℂ)) := by
        rw [pi_sum_single hdJ hpi1 hpimul hpiunit hcomm n m]

private lemma P_mul_Bmat (hdJ : 0 < dJ) (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (n m : Fin dJ) :
    piProjectorB11 D piJ * Bmat D piJ n m = Bmat D piJ n m := by
  have hrein : ∀ h : G,
      (∑ s : G, ((cP * Matrix.trace (piJ h)) * star ((piJ s) n m)) • Urep D (h⁻¹ * s)) =
        ∑ k : G, ((cP * Matrix.trace (piJ h)) * star ((piJ (h * k)) n m)) • Urep D k := by
    intro h
    apply Fintype.sum_equiv (Equiv.mulLeft h⁻¹)
    intro x
    simp
  calc piProjectorB11 D piJ * Bmat D piJ n m =
      (∑ g : G, (cP * Matrix.trace (piJ g)) • Urep D (g⁻¹)) * Bmat D piJ n m :=
        congrArg (fun M => M * Bmat D piJ n m) (P_formB hpi1 hpimul hpiunit)
    _ = (∑ g : G, (cP * Matrix.trace (piJ g)) • Urep D (g⁻¹)) *
        (∑ s : G, star ((piJ s) n m) • Urep D s) := by
        rfl
    _ = ∑ h : G, ∑ s : G,
        ((cP * Matrix.trace (piJ h)) * star ((piJ s) n m)) • Urep D (h⁻¹ * s) := by
        rw [Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro h _
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [smul_mul_mat, ← Urep_mul D hDmul]
    _ = ∑ h : G, ∑ k : G,
        ((cP * Matrix.trace (piJ h)) * star ((piJ (h * k)) n m)) • Urep D k := by
        apply Finset.sum_congr rfl
        intro h _
        exact hrein h
    _ = ∑ k : G, ∑ h : G,
        ((cP * Matrix.trace (piJ h)) * star ((piJ (h * k)) n m)) • Urep D k :=
        sum_swap (fun h k : G =>
          ((cP * Matrix.trace (piJ h)) * star ((piJ (h * k)) n m)) • Urep D k)
    _ = Bmat D piJ n m := by
        unfold Bmat
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_smul]
        congr 1
        have hfactor : ∀ h : G, ((cP * Matrix.trace (piJ h)) *
            star ((piJ (h * k)) n m)) =
            cP * (Matrix.trace (piJ h) * star ((piJ (h * k)) n m)) := by
          intro h
          ring
        have hsum : (∑ h : G, ((cP * Matrix.trace (piJ h)) *
            star ((piJ (h * k)) n m))) =
            cP * ∑ h : G, (Matrix.trace (piJ h) *
              star ((piJ (h * k)) n m)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun h _ => hfactor h)
        rw [hsum, pi_conv_entry hdJ hpi1 hpimul hpiunit hcomm k n m]
        have hcPcD : cP * ((Fintype.card G : ℂ) / (dJ : ℂ)) = 1 := by
          have _hd_ne : (dJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdJ)
          have _hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp
        rw [← mul_assoc, hcPcD, one_mul]

private lemma Bmat_mul_P (hdJ : 0 < dJ) (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (n m : Fin dJ) :
    Bmat D piJ n m * piProjectorB11 D piJ = Bmat D piJ n m := by
  have hcommB : Bmat D piJ n m * piProjectorB11 D piJ =
      piProjectorB11 D piJ * Bmat D piJ n m := by
    unfold Bmat
    rw [Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.smul_mul, Matrix.mul_smul, ← P_comm_U hDmul hpimul s]
  exact hcommB.trans (P_mul_Bmat hdJ hDmul hpi1 hpimul hpiunit hcomm n m)

private lemma Tmat_inter (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (p : Fin (2 ^ n) × Fin (2 ^ n)) (m : Fin dJ) (g : G) :
    Urep D g * Tmat D piJ p m = Tmat D piJ p m * piJ g := by
  have hL : Urep D g * Tmat D piJ p m =
      ∑ k : G, Urep D k * Matrix.single p m (1 : ℂ) * piJ (k⁻¹ * g) := by
    unfold Tmat
    rw [Matrix.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro x
    have he : (Equiv.mulLeft g) x = g * x := rfl
    have hpi_arg : (g * x)⁻¹ * g = x⁻¹ := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [he, Urep_mul D hDmul g x, hpi_arg]
    simp only [Matrix.mul_assoc]
  have hR : Tmat D piJ p m * piJ g =
      ∑ k : G, Urep D k * Matrix.single p m (1 : ℂ) * piJ (k⁻¹ * g) := by
    unfold Tmat
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [hpimul (x⁻¹) g]
    simp only [Matrix.mul_assoc]
  exact hL.trans hR.symm

private lemma sum_Tmat_mul_ct (hdJ : 0 < dJ) (hD1 : D 1 = 1)
    (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hDunit : ∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1)
    (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1) :
    (∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ m : Fin dJ,
      Tmat D piJ p m * (Tmat D piJ p m)ᴴ) =
      (((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) / (dJ : ℂ)) • piProjectorB11 D piJ := by
  have _hd_ne : (dJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdJ)
  have _hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm5 : ∀ (h k : G) (E : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin dJ) ℂ),
      (Urep D h * E * piJ (h⁻¹)) * (Urep D k * E * piJ (k⁻¹))ᴴ =
        Urep D h * (E * piJ (h⁻¹ * k) * Eᴴ) * Urep D (k⁻¹) := by
    intro h k E
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      piJ_inv_ct hpi1 hpimul hpiunit k, Urep_conjTranspose D hD1 hDmul hDunit k,
      hpimul h⁻¹ k]
    simp only [Matrix.mul_assoc]
  have hTexp : ∀ (p : Fin (2 ^ n) × Fin (2 ^ n)) (m : Fin dJ),
      Tmat D piJ p m * (Tmat D piJ p m)ᴴ =
        ∑ h : G, ∑ k : G,
          (Urep D h * Matrix.single p m (1 : ℂ) * piJ (h⁻¹)) *
            (Urep D k * Matrix.single p m (1 : ℂ) * piJ (k⁻¹))ᴴ := by
    intro p m
    unfold Tmat
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    rw [Matrix.mul_sum]
  have hinner_k : ∀ h : G, (∑ k : G, (Matrix.trace (piJ (h⁻¹ * k))) • Urep D (h * k⁻¹)) =
      ∑ u : G, (Matrix.trace (piJ (u⁻¹))) • Urep D u := by
    intro h
    apply Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft h))
    intro k
    have hinvarg : (h * k⁻¹)⁻¹ = k * h⁻¹ := by rw [mul_inv_rev, inv_inv]
    have htr_eq : Matrix.trace (piJ (h⁻¹ * k)) = Matrix.trace (piJ ((h * k⁻¹)⁻¹)) := by
      rw [hinvarg, hpimul h⁻¹ k, hpimul k h⁻¹, Matrix.trace_mul_comm]
    show (Matrix.trace (piJ (h⁻¹ * k))) • Urep D (h * k⁻¹) =
      (Matrix.trace (piJ ((h * k⁻¹)⁻¹))) • Urep D (h * k⁻¹)
    rw [htr_eq]
  have hCeq : (∑ u : G, (Matrix.trace (piJ (u⁻¹))) • Urep D u) =
      ∑ u : G, star (Matrix.trace (piJ u)) • Urep D u := by
    apply Finset.sum_congr rfl
    intro u _
    rw [piJ_trace_inv hpi1 hpimul hpiunit u]
  have hPeq : piProjectorB11 D piJ =
      ((dJ : ℂ) / (Fintype.card G : ℂ)) • (∑ u : G, star (Matrix.trace (piJ u)) • Urep D u) := rfl
  calc (∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ m : Fin dJ,
        Tmat D piJ p m * (Tmat D piJ p m)ᴴ)
      = ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ m : Fin dJ, ∑ h : G, ∑ k : G,
          (Urep D h * Matrix.single p m (1 : ℂ) * piJ (h⁻¹)) *
            (Urep D k * Matrix.single p m (1 : ℂ) * piJ (k⁻¹))ᴴ := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro m _
        exact hTexp p m
    _ = ∑ h : G, ∑ k : G, ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ m : Fin dJ,
          (Urep D h * Matrix.single p m (1 : ℂ) * piJ (h⁻¹)) *
            (Urep D k * Matrix.single p m (1 : ℂ) * piJ (k⁻¹))ᴴ :=
        sum4_reorder (fun p m h k =>
          (Urep D h * Matrix.single p m (1 : ℂ) * piJ (h⁻¹)) *
            (Urep D k * Matrix.single p m (1 : ℂ) * piJ (k⁻¹))ᴴ)
    _ = ∑ h : G, ∑ k : G, (Matrix.trace (piJ (h⁻¹ * k))) • Urep D (h * k⁻¹) := by
        apply Finset.sum_congr rfl
        intro h _
        apply Finset.sum_congr rfl
        intro k _
        calc (∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ m : Fin dJ,
              (Urep D h * Matrix.single p m (1 : ℂ) * piJ (h⁻¹)) *
                (Urep D k * Matrix.single p m (1 : ℂ) * piJ (k⁻¹))ᴴ)
            = ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ m : Fin dJ,
              Urep D h * (Matrix.single p m (1 : ℂ) * piJ (h⁻¹ * k) *
                (Matrix.single p m (1 : ℂ))ᴴ) * Urep D (k⁻¹) := by
              apply Finset.sum_congr rfl
              intro p _
              apply Finset.sum_congr rfl
              intro m _
              exact hterm5 h k (Matrix.single p m (1 : ℂ))
          _ = ∑ p : Fin (2 ^ n) × Fin (2 ^ n),
              (Matrix.trace (piJ (h⁻¹ * k))) •
                (Urep D h * Matrix.single p p (1 : ℂ) * Urep D (k⁻¹)) := by
              apply Finset.sum_congr rfl
              intro p _
              exact inner_m_general (Urep D h) (Urep D (k⁻¹)) p (piJ (h⁻¹ * k))
          _ = Matrix.trace (piJ (h⁻¹ * k)) • Urep D (h * k⁻¹) := by
              rw [← Finset.smul_sum, sum_diag_sandwich, ← Urep_mul D hDmul]
    _ = ∑ h : G, ∑ u : G, (Matrix.trace (piJ (u⁻¹))) • Urep D u := by
        apply Finset.sum_congr rfl
        intro h _
        exact hinner_k h
    _ = (Fintype.card G : ℂ) • (∑ u : G, (Matrix.trace (piJ (u⁻¹))) • Urep D u) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    _ = (((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) / (dJ : ℂ)) • piProjectorB11 D piJ := by
        rw [hCeq, hPeq, smul_smul]
        have hsc : (Fintype.card G : ℂ) =
            (((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) / (dJ : ℂ)) *
              ((dJ : ℂ) / (Fintype.card G : ℂ)) := by
          field_simp
        rw [← hsc]

private lemma exists_T_data (hdJ : 0 < dJ) (hD1 : D 1 = 1)
    (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hDunit : ∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1)
    (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (htrace : Matrix.trace (piProjectorB11 D piJ) = (dJ : ℂ)) :
    ∃ (T : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin dJ) ℂ) (α : ℂ),
      (∀ g : G, Urep D g * T = T * piJ g) ∧ piProjectorB11 D piJ * T = T ∧
        Tᴴ * T = α • 1 ∧ α ≠ 0 ∧ T * Tᴴ = α • piProjectorB11 D piJ := by
  have _hd_ne : (dJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdJ)
  have _hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPne : piProjectorB11 D piJ ≠ 0 := by
    intro hP0
    rw [hP0, Matrix.trace_zero] at htrace
    exact _hd_ne htrace.symm
  have hex : ∃ (p : Fin (2 ^ n) × Fin (2 ^ n)) (m : Fin dJ), Tmat D piJ p m ≠ 0 := by
    by_contra hno
    have hall : ∀ (p : Fin (2 ^ n) × Fin (2 ^ n)) (m : Fin dJ), Tmat D piJ p m = 0 := by
      intro p m
      by_contra hne
      exact hno ⟨p, m, hne⟩
    have hS0 : (∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ m : Fin dJ,
        Tmat D piJ p m * (Tmat D piJ p m)ᴴ) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      apply Finset.sum_eq_zero
      intro m _
      rw [hall p m]
      simp
    rw [sum_Tmat_mul_ct hdJ hD1 hDmul hDunit hpi1 hpimul hpiunit] at hS0
    have hscalar : (((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) / (dJ : ℂ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero _hG_ne _hG_ne) _hd_ne
    have hP0 : piProjectorB11 D piJ = 0 := by
      ext a b
      have hab := congrArg (fun M : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ =>
        M a b) hS0
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab
      exact (mul_eq_zero.mp hab).resolve_left hscalar
    exact hPne hP0
  obtain ⟨p₀, m₀, hTm_ne⟩ := hex
  let T : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin dJ) ℂ := Tmat D piJ p₀ m₀
  have hTne : T ≠ 0 := hTm_ne
  have hT : ∀ g : G, Urep D g * T = T * piJ g := fun g => Tmat_inter hDmul hpimul p₀ m₀ g
  have hPT : piProjectorB11 D piJ * T = T :=
    P_mul_intertwiner hdJ hpi1 hpimul hpiunit hcomm T hT
  have hMcomm : ∀ g : G, (Tᴴ * T) * piJ g = piJ g * (Tᴴ * T) := by
    intro g
    have hctU : Tᴴ * Urep D g = piJ g * Tᴴ := by
      have h1 : (Urep D (g⁻¹) * T)ᴴ = (T * piJ (g⁻¹))ᴴ :=
        congrArg (fun M => Mᴴ) (hT g⁻¹)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h1
      rw [Urep_conjTranspose D hD1 hDmul hDunit (g⁻¹), inv_inv] at h1
      rw [piJ_inv_ct hpi1 hpimul hpiunit g] at h1
      exact h1
    calc (Tᴴ * T) * piJ g = Tᴴ * (T * piJ g) := Matrix.mul_assoc _ _ _
      _ = Tᴴ * (Urep D g * T) := by rw [← hT g]
      _ = (Tᴴ * Urep D g) * T := (Matrix.mul_assoc _ _ _).symm
      _ = (piJ g * Tᴴ) * T := by rw [hctU]
      _ = piJ g * (Tᴴ * T) := Matrix.mul_assoc _ _ _
  obtain ⟨α, hα⟩ := hcomm (Tᴴ * T) hMcomm
  have hα0 : α ≠ 0 := by
    intro hαz
    have hT0 : Tᴴ * T = 0 := by rw [hα, hαz, zero_smul]
    have htr0 : Matrix.trace (Tᴴ * T) = 0 := by rw [hT0, Matrix.trace_zero]
    exact hTne (eq_zero_of_trace_ct_mul_eq_zero T htr0)
  have hαs : star α • (1 : Matrix (Fin dJ) (Fin dJ) ℂ) = α • 1 := by
    have h1 : (Tᴴ * T)ᴴ = Tᴴ * T := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hα, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at h1
    exact h1
  have hαstar : star α = α := by
    have hαeq := congrArg (fun M : Matrix (Fin dJ) (Fin dJ) ℂ => M ⟨0, hdJ⟩ ⟨0, hdJ⟩) hαs
    simp at hαeq
    exact hαeq
  have hPherm : (piProjectorB11 D piJ)ᴴ = piProjectorB11 D piJ :=
    P_herm hD1 hDmul hDunit hpi1 hpimul hpiunit
  have hPidem : piProjectorB11 D piJ * piProjectorB11 D piJ = piProjectorB11 D piJ :=
    P_idem hdJ hDmul hpi1 hpimul hpiunit hcomm
  have hTT : T * Tᴴ = α • piProjectorB11 D piJ :=
    proj_eq_of_rank_eq hPherm hPidem hα hα0 hαstar hPT htrace
  exact ⟨T, α, hT, hPT, hα, hα0, hTT⟩

end Iso

private lemma main_lemma {G : Type} [Group G] [Fintype G] {n dJ : ℕ}
    (D : G → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (piJ : G → Matrix (Fin dJ) (Fin dJ) ℂ)
    (ψ : Fin (2 ^ n) → ℂ)
    (hD1 : D 1 = 1) (hDmul : ∀ g h : G, D (g * h) = D g * D h)
    (hDunit : ∀ g : G, (D g)ᴴ * D g = 1 ∧ D g * (D g)ᴴ = 1)
    (hdJ : 0 < dJ)
    (hpi1 : piJ 1 = 1) (hpimul : ∀ g h : G, piJ (g * h) = piJ g * piJ h)
    (hpiunit : ∀ g : G, (piJ g)ᴴ * piJ g = 1 ∧ piJ g * (piJ g)ᴴ = 1)
    (hcomm : ∀ M : Matrix (Fin dJ) (Fin dJ) ℂ,
      (∀ g : G, M * piJ g = piJ g * M) → ∃ c : ℂ, M = c • 1)
    (htrace : Matrix.trace (piProjectorB11 D piJ) = (dJ : ℂ)) :
    (∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) •
        (piProjectorB11 D piJ *
          Matrix.kronecker (D g) ((D g).map star) * piProjectorB11 D piJ)) =
      ((Fintype.card G : ℂ) / (dJ : ℂ)) •
        (piProjectorB11 D piJ *
          Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
          piProjectorB11 D piJ) := by
  have _hd_ne : (dJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdJ)
  obtain ⟨T, α, hT, hPT, hα, hα0, hTT⟩ :=
    exists_T_data hdJ hD1 hDmul hDunit hpi1 hpimul hpiunit hcomm htrace
  have hPherm : (piProjectorB11 D piJ)ᴴ = piProjectorB11 D piJ :=
    P_herm hD1 hDmul hDunit hpi1 hpimul hpiunit
  have hPidem : piProjectorB11 D piJ * piProjectorB11 D piJ = piProjectorB11 D piJ :=
    P_idem hdJ hDmul hpi1 hpimul hpiunit hcomm
  have hTP : Tᴴ * piProjectorB11 D piJ = Tᴴ := by
    have h1 : (piProjectorB11 D piJ * T)ᴴ = Tᴴ :=
      congrArg (fun M => Mᴴ) hPT
    rw [Matrix.conjTranspose_mul, hPherm] at h1
    exact h1
  let w : Fin dJ → ℂ := Matrix.mulVec Tᴴ (pairConjVec ψ)
  have hwdef : w = Matrix.mulVec Tᴴ (pairConjVec ψ) := rfl
  let Bm : Matrix (Fin dJ) (Fin dJ) ℂ := ∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) • piJ g
  have hBmdef : Bm = ∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) • piJ g := rfl
  let L : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
    ∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) •
      (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ)
  have hLdef : L = ∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) •
      (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ) := rfl
  let R : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
    ((Fintype.card G : ℂ) / (dJ : ℂ)) •
      (piProjectorB11 D piJ *
        Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
        piProjectorB11 D piJ)
  have hRdef : R = ((Fintype.card G : ℂ) / (dJ : ℂ)) •
      (piProjectorB11 D piJ *
        Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
        piProjectorB11 D piJ) := rfl
  have hBmat_inner : ∀ n m : Fin dJ,
      dotProduct (fun p => star (pairConjVec ψ p))
        (Matrix.mulVec (Bmat D piJ n m) (pairConjVec ψ)) =
        ∑ s : G, star ((piJ s) n m) * (leftKernelB3 D ψ s 1 : ℂ) := by
    intro n m
    have hvec : Matrix.mulVec (Bmat D piJ n m) (pairConjVec ψ) =
        ∑ s : G, star ((piJ s) n m) • Matrix.mulVec (Urep D s) (pairConjVec ψ) := by
      unfold Bmat
      rw [Matrix.sum_mulVec]
      apply Finset.sum_congr rfl
      intro s _
      rw [Matrix.smul_mulVec]
    rw [hvec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [dotProduct_smul, smul_eq_mul, ← leftK_eq_pair_inner D ψ hD1 s]
  have hBL_entry : ∀ m n : Fin dJ, Bm m n =
      ∑ g : G, (leftKernelB3 D ψ g 1 : ℂ) * (piJ g) m n := by
    intro m n
    rw [hBmdef, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.smul_apply, smul_eq_mul]
  have hBL_sum : ∀ m n : Fin dJ, Bm m n =
      ∑ s : G, star ((piJ s) n m) * (leftKernelB3 D ψ s 1 : ℂ) := by
    intro m n
    rw [hBL_entry m n]
    apply Fintype.sum_equiv (Equiv.inv G)
    intro x
    have h1 : (piJ (x⁻¹)) n m = (piJ x)ᴴ n m :=
      congrArg (fun M : Matrix (Fin dJ) (Fin dJ) ℂ => M n m)
        (unitary_rep_inv_conj piJ hpi1 hpimul hpiunit x)
    have h2 : (piJ (x⁻¹)) n m = star ((piJ x) m n) := by
      exact h1.trans (Matrix.conjTranspose_apply (piJ x) m n)
    show (leftKernelB3 D ψ x 1 : ℂ) * (piJ x) m n =
      star ((piJ (x⁻¹)) n m) * (leftKernelB3 D ψ (x⁻¹) 1 : ℂ)
    rw [h2, star_star, leftK_inv D ψ hD1 hDmul hDunit x,
      mul_comm ((piJ x) m n) (leftKernelB3 D ψ x 1 : ℂ)]
  have hBL_dot : ∀ a b : Fin dJ, Bm a b =
      dotProduct (fun p => star (pairConjVec ψ p))
        (Matrix.mulVec (Bmat D piJ b a) (pairConjVec ψ)) := by
    intro a b
    exact (hBL_sum a b).trans (hBmat_inner b a).symm
  have hPmul : (α⁻¹ : ℂ) • Matrix.mulVec T w = Matrix.mulVec (piProjectorB11 D piJ) (pairConjVec ψ) := by
    rw [hwdef, Matrix.mulVec_mulVec, hTT, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hα0, one_smul]
  have hW : α • Bm = ((Fintype.card G : ℂ) / (dJ : ℂ)) •
      Matrix.vecMulVec w (fun b => star (w b)) := by
    have hdot : ∀ b : Fin dJ, dotProduct (fun p => star (pairConjVec ψ p)) (fun y => T y b) =
        star (w b) := by
      intro b
      rw [hwdef]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
    ext a b
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hBP_vec : Matrix.mulVec (Bmat D piJ b a) (pairConjVec ψ) =
        (α⁻¹ : ℂ) • Matrix.mulVec (Bmat D piJ b a) (Matrix.mulVec T w) := by
      have h2 : Matrix.mulVec (Bmat D piJ b a)
          (Matrix.mulVec (piProjectorB11 D piJ) (pairConjVec ψ)) =
          Matrix.mulVec (Bmat D piJ b a) (pairConjVec ψ) := by
        rw [Matrix.mulVec_mulVec, Bmat_mul_P hdJ hDmul hpi1 hpimul hpiunit hcomm b a]
      rw [← hPmul] at h2
      rw [Matrix.mulVec_smul] at h2
      exact h2.symm
    have hBT_vec : Matrix.mulVec (Bmat D piJ b a) (Matrix.mulVec T w) =
        (((Fintype.card G : ℂ) / (dJ : ℂ)) * w a) • (fun y => T y b) := by
      rw [Matrix.mulVec_mulVec, Bmat_mul_T hdJ hpi1 hpimul hpiunit hcomm T hT b a,
        ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.single_mulVec_eq, one_mul, smul_smul,
        Matrix.mulVec_smul]
      simp only [Matrix.mulVec_single_one, Matrix.col_apply']
    have hvec : Matrix.mulVec (Bmat D piJ b a) (pairConjVec ψ) =
        ((α⁻¹ : ℂ) * (((Fintype.card G : ℂ) / (dJ : ℂ)) * w a)) • (fun y => T y b) := by
      rw [hBP_vec, hBT_vec, smul_smul]
    have hstep1 : Bm a b =
        ((α⁻¹ : ℂ) * (((Fintype.card G : ℂ) / (dJ : ℂ)) * w a)) * star (w b) := by
      have hs := hBL_dot a b
      rw [hvec, dotProduct_smul, hdot b, smul_eq_mul] at hs
      exact hs
    rw [hstep1]
    have hcancel : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
    calc α * ((α⁻¹ * (((Fintype.card G : ℂ) / (dJ : ℂ)) * w a)) * star (w b)) =
        (α * α⁻¹) * (((Fintype.card G : ℂ) / (dJ : ℂ)) * (w a * star (w b))) := by ring
      _ = ((Fintype.card G : ℂ) / (dJ : ℂ)) * (w a * star (w b)) := by
          rw [hcancel, one_mul]
  have hPUP : ∀ g : G, piProjectorB11 D piJ *
      (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ) =
      piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ := by
    intro g
    have e : piProjectorB11 D piJ * (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ) =
        (piProjectorB11 D piJ * piProjectorB11 D piJ) * Urep D g * piProjectorB11 D piJ := by
      simp only [Matrix.mul_assoc]
    rw [e, hPidem]
  have hPPP : ∀ g : G, (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ) *
      piProjectorB11 D piJ = piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ := by
    intro g
    have e : (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ) * piProjectorB11 D piJ =
        (piProjectorB11 D piJ * Urep D g) * (piProjectorB11 D piJ * piProjectorB11 D piJ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hPidem]
  have hPL : piProjectorB11 D piJ * L = L := by
    rw [hLdef, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.mul_smul, hPUP g]
  have hLP : L * piProjectorB11 D piJ = L := by
    rw [hLdef, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.smul_mul, hPPP g]
  have hPLP : piProjectorB11 D piJ * L * piProjectorB11 D piJ = L := by
    rw [hPL, hLP]
  have hPUPM : piProjectorB11 D piJ *
      (piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
        piProjectorB11 D piJ) =
      piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
        piProjectorB11 D piJ := by
    have e : piProjectorB11 D piJ *
        (piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
          piProjectorB11 D piJ) =
        (piProjectorB11 D piJ * piProjectorB11 D piJ) *
          Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
          piProjectorB11 D piJ := by
      simp only [Matrix.mul_assoc]
    rw [e, hPidem]
  have hPPPM : (piProjectorB11 D piJ *
      Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
        piProjectorB11 D piJ) * piProjectorB11 D piJ =
      piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
        piProjectorB11 D piJ := by
    have e : (piProjectorB11 D piJ *
        Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
          piProjectorB11 D piJ) * piProjectorB11 D piJ =
        (piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a))) *
          (piProjectorB11 D piJ * piProjectorB11 D piJ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hPidem]
  have hPR : piProjectorB11 D piJ * R = R := by
    rw [hRdef, Matrix.mul_smul, hPUPM]
  have hRP : R * piProjectorB11 D piJ = R := by
    rw [hRdef, Matrix.smul_mul, hPPPM]
  have hPRP : piProjectorB11 D piJ * R * piProjectorB11 D piJ = R := by
    rw [hPR, hRP]
  have hLterm : ∀ g : G, (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ) * T =
      T * piJ g := by
    intro g
    have e1 : (piProjectorB11 D piJ * Urep D g * piProjectorB11 D piJ) * T =
        piProjectorB11 D piJ * (Urep D g * (piProjectorB11 D piJ * T)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, hPT, hT g, ← Matrix.mul_assoc, hPT]
  have hLT : L * T = T * Bm := by
    rw [hLdef, hBmdef, Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.smul_mul, Matrix.mul_smul, hLterm g]
  have hTLT : Tᴴ * L * T = α • Bm := by
    have e : Tᴴ * L * T = Tᴴ * (L * T) := Matrix.mul_assoc _ _ _
    rw [e, hLT, ← Matrix.mul_assoc, hα, Matrix.smul_mul, Matrix.one_mul]
  have hW2 : (Tᴴ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a))) * T =
      Matrix.vecMulVec w (fun b => star (w b)) := by
    have hvecW : (fun a => star (pairConjVec ψ a)) ᵥ* T = fun b => star (w b) := by
      ext b
      show (∑ a, star (pairConjVec ψ a) * T a b) = star (w b)
      rw [hwdef]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
    rw [Matrix.mul_vecMulVec, ← hwdef, Matrix.vecMulVec_mul, hvecW]
  have hPMT : (piProjectorB11 D piJ *
      Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
        piProjectorB11 D piJ) * T =
      piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) * T := by
    have e1 : (piProjectorB11 D piJ *
        Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) *
          piProjectorB11 D piJ) * T =
        (piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a))) *
          (piProjectorB11 D piJ * T) := by
      simp only [Matrix.mul_assoc]
    rw [e1, hPT]
  have hRT : R * T = ((Fintype.card G : ℂ) / (dJ : ℂ)) •
      (piProjectorB11 D piJ * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) * T) := by
    rw [hRdef, Matrix.smul_mul, hPMT]
  have hTRT : Tᴴ * R * T = ((Fintype.card G : ℂ) / (dJ : ℂ)) •
      Matrix.vecMulVec w (fun b => star (w b)) := by
    have e : Tᴴ * R * T = Tᴴ * (R * T) := Matrix.mul_assoc _ _ _
    have e2 : Tᴴ * (piProjectorB11 D piJ *
        Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) * T) =
        (Tᴴ * piProjectorB11 D piJ) * Matrix.vecMulVec (pairConjVec ψ) (fun a => star (pairConjVec ψ a)) * T := by
      simp only [Matrix.mul_assoc]
    rw [e, hRT, Matrix.mul_smul, e2, hTP, hW2]
  have hTlTr : Tᴴ * L * T = Tᴴ * R * T := hTLT.trans (hW.trans hTRT.symm)
  have hLconj : T * (Tᴴ * L * T) * Tᴴ = (α * α) • L := by
    have hass : T * (Tᴴ * L * T) * Tᴴ = (T * Tᴴ) * L * (T * Tᴴ) := by simp only [Matrix.mul_assoc]
    rw [hass, hTT, Matrix.smul_mul, smul_mul_mat, hPLP]
  have hRconj : T * (Tᴴ * R * T) * Tᴴ = (α * α) • R := by
    have hass : T * (Tᴴ * R * T) * Tᴴ = (T * Tᴴ) * R * (T * Tᴴ) := by simp only [Matrix.mul_assoc]
    rw [hass, hTT, Matrix.smul_mul, smul_mul_mat, hPRP]
  have hLR : L = R := by
    have hconj : T * (Tᴴ * L * T) * Tᴴ = T * (Tᴴ * R * T) * Tᴴ :=
      congrArg (fun M : Matrix (Fin dJ) (Fin dJ) ℂ =>
        T * M * Tᴴ) hTlTr
    rw [hLconj, hRconj] at hconj
    ext a b
    have hab : ((α * α) • L) a b = ((α * α) • R) a b :=
      congrArg (fun M : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ => M a b) hconj
    simp only [Matrix.smul_apply, smul_eq_mul] at hab
    exact mul_left_cancel₀ (mul_ne_zero hα0 hα0) hab
  exact hLR

end MultiplicityOne.Aux

/-- Multiplicity-one repair of Eq. (B10) (`c006` restricted coverage): adding
`Matrix.trace (piProjectorB11 D piJ) = (dJ : ℂ)` (multiplicity `m_J = 1` in `D ⊗ D̄`)
recovers Eq. (B10) identically. -/
theorem eqB10_fourier_coeff_multiplicity_one : MultiplicityOne.EqB10MultiplicityOneStatement := by
  intro G _groupG _fintypeG n dJ D piJ ψ hD1 hDmul hDunit hdJ hpi1 hpimul hpiunit hcomm _hψ htrace
  exact MultiplicityOne.Aux.main_lemma D piJ ψ hD1 hDmul hDunit hdJ hpi1 hpimul hpiunit hcomm htrace

end QatlibQuantumMachineLearning.Papers.CovarQKern21
