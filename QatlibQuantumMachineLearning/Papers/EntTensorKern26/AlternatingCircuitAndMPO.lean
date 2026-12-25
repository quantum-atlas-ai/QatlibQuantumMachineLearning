module

public import QatlibQuantumMachineLearning.Papers.EntTensorKern26.EntangledTensorKernel
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Alternating-Layer Circuits, Choi/ETK Reduction, Mercer Decomposition, and MPO Contraction (`EntTensorKern26`)

Closes the remaining theoretical, circuit, asymptotic, and resource claims of
S. Shin, R. Sweke, and H. Jeong, *Quantum kernels through the lens of entangled tensor kernels*
(`arXiv:2503.20683v3`):

1. **Schur product, Hadamard trace identity, and finite-dimensional Mercer / RKHS decomposition**
   (Sections II.C.1, III.B, IV.B Eq. (52), and Appendix B):
   * Schur product theorem for PSD cores;
   * Hadamard trace identity `Tr(D₁ᴴ A D₂ B) = ⟨d₁ | A ⊙ Bᵀ | d₂⟩`;
   * Finite-dimensional Mercer spectral expansion `K_C(x, x') = ∑ α, λ α * conj(e α x) * e α x'`
     with `λ α ≥ 0`, square-root factorization `C = Bᴴ B`, RKHS evaluation bound, and
     complex change-of-basis / truncation reduction (Appendix B, corrected to use `Lᴴ`).
2. **Arbitrary `L`-layer alternating data-encoding circuits and mixed-state density-matrix kernels**
   (Section IV general model):
   * General `L`-layer alternating circuit `U(x) = W_L S_{L-1}(x) ⋯ W_1 S_0(x) W_0` with
     arbitrary local `d × d` data-dependent encoding gates `S_ℓ(x) = ⨂_k u_{ℓ,k}(x)` and
     data-independent operators `{W_ℓ}`;
   * Exact factorization `U(x) |ψ₀⟩ = B |S(x)⟩⟩`, PSD-core overlap and pure-state embedding kernel
     ETK representation, and mixed-state density-matrix kernel `Tr(ρ(x) ρ(x'))` ETK representation.
3. **Standard-form Pauli-Z circuits, Choi operators `O'` and `ρ`, isometry `P`, 3D real features,
   and truncated Pauli transfer matrix `C_T`** (Section IV.A–IV.B Eqs. (40)–(68), Appendices C–D):
   * Exact Choi/snake representation `⟨ψ₀ | U(x)† U(x') | ψ₀⟩ = Tr(ρ S(x)† O' S(x'))` for ALL
     layer counts `L + 1 ≥ 1` (both odd and even, correcting the paper's even-`L` Eqs. (48)–(49));
   * Vertical tensor product `C = Aᵀ ⊗_v A`, isometry `P` (`Pᴴ P = I₃`), normalized 3D real features
     `|T^(k)(x)⟩ = (1/√2)(1, cos φ_k(x), sin φ_k(x))ᵀ`, PSD real symmetric core `C_T`, and
     exact truncated rescaled Pauli transfer matrix identity `(C_T)_{ij} = 2^N Tr(P_i A P_j A)`;
   * Corrected Appendix C single-qubit basis rotation `Y = F Z Fᴴ` and `R_Y(θ) = F R_Z(θ) Fᴴ`.
4. **Single-layer quantum kernel exact Fourier/Mercer spectrum & concentration bounds**
   (Section VI.A Eqs. (74)–(87)):
   * Exact eigenvalue formula `C̃_ω = ∑_{b - a = ω} |ψ_a|² |ψ_b|²`;
   * Uniform pre-encoding state exponential decay (`C̃_0 = 1 / 2^n`);
   * `(s, ε)`-concentrated pre-encoding state spectral concentration (`(s², 1 - (1 - ε)²)`) and
     largest-eigenvalue lower bound `C̃_0 ≥ (1 - ε)² / s`.
5. **Explicit `N`-site Matrix Product Operator (MPO) contraction, `O(d² χ² N)` complexity,
   polynomial scaling, and Locally Purified MPO (LP-MPO)** (Section III.C Eqs. (33)–(34)):
   * Explicit sequential left-to-right transfer-matrix contraction algorithm `mpoContract`,
     exact equality `mpoContract W F x x' = etkValue (mpoToCore W) F x x'`, and bond-dimension-1
     product-kernel collapse;
   * Exact multiplication count `mpoMultiplications W ≤ 3 * d² * χ² * N` and polynomial scaling
     `≤ 3 * d² * C² * N^(2c + 1)` whenever `χ ≤ C * N^c`;
   * Locally purified MPO `C = X Xᴴ` realized as an MPO of bond dimension `≤ χ²` that is
     unconditionally PSD and yields valid positive-definite ETKs.
6. **Disjoint source errata witnesses** documenting five concrete defects audited in `arXiv:2503.20683v3`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.EntTensorKern26

open scoped BigOperators Matrix ComplexConjugate Kronecker ComplexOrder

/-! ### Part 1: Schur Product, Hadamard Trace Identity, and Mercer / RKHS Decomposition -/

/-- Schur product theorem: the Hadamard (entrywise) product of two PSD complex matrices is PSD. -/
theorem posSemidef_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊙ B).PosSemidef := by
  have h : A ⊙ B = (A ⊗ₖ B).submatrix (fun i => (i, i)) (fun i => (i, i)) := by
    ext i j
    simp [Matrix.hadamard_apply, Matrix.kroneckerMap_apply]
  rw [h]
  exact (hA.kronecker hB).submatrix _

/-- Generalized Hadamard trace identity (Section IV.B, Eq. (52)):
`Tr(D₁ᴴ A D₂ B) = ⟨d₁ | A ⊙ Bᵀ | d₂⟩` for diagonal matrices `D₁ = diag(d₁)` and `D₂ = diag(d₂)`. -/
theorem trace_diagonal_mul_eq_ipCore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (d₁ d₂ : ι → ℂ) :
    Matrix.trace ((Matrix.diagonal d₁)ᴴ * A * Matrix.diagonal d₂ * B) =
      ipCore (A ⊙ Bᵀ) d₁ d₂ := by
  unfold ipCore
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_apply, Matrix.hadamard_apply, Matrix.transpose_apply, Pi.star_apply,
    starRingEnd_apply]
  have h1 : ∀ i : ι,
      (∑ x : ι, (∑ x_1 : ι, (∑ x_2 : ι,
        (if i = x_2 then star (d₁ i) else 0) * A x_2 x_1) *
          (if x_1 = x then d₂ x_1 else 0)) * B x i) =
      ∑ j : ι, star (d₁ i) * (A i j * B j i) * d₂ j := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  exact Finset.sum_congr rfl fun i _ => h1 i

/-- Rotated feature eigenfunctions `e_α(x) = (Uᴴ φ(x))_α` from the spectral decomposition of a
positive semidefinite core `C = U diag(λ) Uᴴ`. -/
noncomputable def mercerEigenfunction {ι X : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (φ : X → ι → ℂ) (α : ι) (x : X) : ℂ :=
  ∑ i : ι, (starRingEnd ℂ) ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i α) * φ x i

/-- Nonnegativity of the Mercer eigenvalues of any positive semidefinite core. -/
theorem mercerEigenvalues_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (α : ι) :
    0 ≤ hC.isHermitian.eigenvalues α :=
  hC.eigenvalues_nonneg α

private lemma spectral_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    C i j = ∑ α : ι, (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i α *
      (hC.isHermitian.eigenvalues α : ℂ) *
      star ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) j α) := by
  have hspec := hC.isHermitian.spectral_theorem
  have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hspec
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, Function.comp_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc] using hij

/-- Finite-dimensional Mercer spectral decomposition (Section II.C.1 Eq. (8)–(9) & Appendix B Step 4):
any PSD-core inner product admits the expansion `∑ α, λ_α * conj(e_α(x)) * e_α(x')` with `λ_α ≥ 0`. -/
theorem ipCore_mercer_decomposition {ι X : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (φ : X → ι → ℂ) (x x' : X) :
    ipCore C (φ x) (φ x') =
      ∑ α : ι, (hC.isHermitian.eigenvalues α : ℂ) *
        (starRingEnd ℂ) (mercerEigenfunction hC φ α x) * mercerEigenfunction hC φ α x' := by
  unfold ipCore mercerEigenfunction
  let U : Matrix ι ι ℂ := (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hL :
      (∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (φ x i) * C i j * φ x' j) =
      ∑ i : ι, ∑ j : ι, ∑ α : ι,
        (hC.isHermitian.eigenvalues α : ℂ) *
          (U i α * (starRingEnd ℂ) (φ x i)) *
          ((starRingEnd ℂ) (U j α) * φ x' j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [spectral_entry hC i j]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [U, starRingEnd_apply]
    ring
  rw [hL]
  trans ∑ α : ι, ∑ i : ι, ∑ j : ι,
      (hC.isHermitian.eigenvalues α : ℂ) *
        (U i α * (starRingEnd ℂ) (φ x i)) *
        ((starRingEnd ℂ) (U j α) * φ x' j)
  · conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun α _ => ?_
    simp only [map_sum, map_mul, starRingEnd_apply, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- Explicit square-root factor `B = diag(√λ) Uᴴ` of a PSD core `C`, satisfying `C = Bᴴ B`
(Section III.B, Eqs. (26)–(27) & (31)–(32)). -/
noncomputable def coreSqrtFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun α => (Real.sqrt (hC.isHermitian.eigenvalues α) : ℂ)) *
    (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- `C = Bᴴ B` for the explicit square-root factor `B = coreSqrtFactor hC`. -/
theorem coreSqrtFactor_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    (coreSqrtFactor hC)ᴴ * coreSqrtFactor hC = C := by
  ext i j
  rw [spectral_entry hC i j]
  unfold coreSqrtFactor
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_apply, Matrix.diagonal_apply,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have h1 : ∀ α : ι,
      (∑ x : ι, (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i x *
        (if x = α then (Real.sqrt (hC.isHermitian.eigenvalues x) : ℂ) else 0)) *
      (∑ x : ι, (if α = x then (Real.sqrt (hC.isHermitian.eigenvalues α) : ℂ) else 0) *
        (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ x j) =
      (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i α *
        (hC.isHermitian.eigenvalues α : ℂ) *
        star ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) j α) := by
    intro α
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
    have hsq : ((Real.sqrt (hC.isHermitian.eigenvalues α) : ℂ) *
        (Real.sqrt (hC.isHermitian.eigenvalues α) : ℂ)) =
        (hC.isHermitian.eigenvalues α : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hC.eigenvalues_nonneg α)
    calc
      (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i α *
          ↑(Real.sqrt (hC.isHermitian.eigenvalues α)) *
          (↑(Real.sqrt (hC.isHermitian.eigenvalues α)) *
            star ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) j α))
        = (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i α *
            (↑(Real.sqrt (hC.isHermitian.eigenvalues α)) *
              ↑(Real.sqrt (hC.isHermitian.eigenvalues α))) *
            star ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) j α) := by ring
      _ = _ := by rw [hsq]
  simpa [Matrix.mul_assoc] using Finset.sum_congr rfl fun α _ => h1 α

/-- Entangled feature map representation `K_C(x, x') = ⟨F_C(x) | F_C(x')⟩` with
`|F_C(x)⟩ = B |F(x)⟩` (Section III.B, Eqs. (26)–(27) & (31)–(32)). -/
theorem etkValue_eq_inner_sqrtFeature {N : ℕ} {d : Fin N → ℕ} {X : Type*}
    {C : Matrix (TensorIdx d) (TensorIdx d) ℂ} (hC : C.PosSemidef)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (x x' : X) :
    etkValue C F x x' =
      ∑ α : TensorIdx d,
        (starRingEnd ℂ) ((coreSqrtFactor hC *ᵥ etkFeature F x) α) *
          (coreSqrtFactor hC *ᵥ etkFeature F x') α := by
  unfold etkValue ipCore
  conv_lhs => rw [← coreSqrtFactor_conjTranspose_mul_self hC]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- RKHS reproducing-kernel evaluation bound (Section II.C Eq. (4) & Section III.B Eq. (31)):
for any hypothesis `f_c(x) = ⟨c | F_C(x)⟩` in the ETK feature space,
`|f_c(x)|² ≤ ‖c‖² · K_C(x, x).re`. -/
theorem etk_rkhs_eval_bound {N : ℕ} {d : Fin N → ℕ} {X : Type*}
    {C : Matrix (TensorIdx d) (TensorIdx d) ℂ} (hC : C.PosSemidef)
    (F : ∀ k : Fin N, X → Fin (d k) → ℂ) (c : TensorIdx d → ℂ) (x : X) :
    Complex.normSq (∑ α : TensorIdx d,
      (starRingEnd ℂ) (c α) * (coreSqrtFactor hC *ᵥ etkFeature F x) α) ≤
      (∑ α : TensorIdx d, Complex.normSq (c α)) * (etkValue C F x x).re := by
  let v := coreSqrtFactor hC *ᵥ etkFeature F x
  have hre : (etkValue C F x x).re = ∑ α : TensorIdx d, Complex.normSq (v α) := by
    rw [etkValue_eq_inner_sqrtFeature hC F x x]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hmul : (starRingEnd ℂ) (v α) * v α = (Complex.normSq (v α) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj (v α)
    rw [hmul, Complex.ofReal_re]
  rw [hre]
  have htri : ‖∑ α : TensorIdx d, (starRingEnd ℂ) (c α) * v α‖ ≤
      ∑ α : TensorIdx d, ‖c α‖ * ‖v α‖ := by
    calc
      ‖∑ α : TensorIdx d, (starRingEnd ℂ) (c α) * v α‖
        ≤ ∑ α : TensorIdx d, ‖(starRingEnd ℂ) (c α) * v α‖ := norm_sum_le _ _
      _ = ∑ α : TensorIdx d, ‖c α‖ * ‖v α‖ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [norm_mul, Complex.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TensorIdx d))
    (fun α => ‖c α‖) (fun α => ‖v α‖)
  have hnormsq : ∀ z : ℂ, Complex.normSq z = ‖z‖ ^ 2 := fun z => (Complex.sq_norm z).symm
  rw [hnormsq]
  calc
    ‖∑ α : TensorIdx d, (starRingEnd ℂ) (c α) * v α‖ ^ 2
      ≤ (∑ α : TensorIdx d, ‖c α‖ * ‖v α‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ α : TensorIdx d, ‖c α‖ ^ 2) * (∑ α : TensorIdx d, ‖v α‖ ^ 2) := hcs
    _ = (∑ α : TensorIdx d, Complex.normSq (c α)) * (∑ α : TensorIdx d, Complex.normSq (v α)) := by
        simp_rw [hnormsq]

private lemma ipCore_conjTranspose_mul_mul {ι : Type*} [Fintype ι]
    (C M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    ipCore (Mᴴ * C * M) u v = ipCore C (M *ᵥ u) (M *ᵥ v) := by
  unfold ipCore
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
    arg 2; ext b
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Corrected Appendix B change-of-basis and truncation reduction (Eqs. (B12)–(B16)):
for any invertible `L` (`L_inv * L = 1`) and active index subset `S` outside which `L *ᵥ φ(x)`
vanishes, setting `C_hat = L_invᴴ C L_inv` preserves PSD-ness and reduces `ipCore C (φ x) (φ x')`
to the truncated PSD submatrix on `S`. -/
theorem mercer_changeOfBasis_truncate {ι X : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (L L_inv : Matrix ι ι ℂ) (hL : L_inv * L = 1)
    (φ : X → ι → ℂ) (S : Finset ι)
    (hvanish : ∀ x : X, ∀ i : ι, i ∉ S → (L *ᵥ φ x) i = 0) (x x' : X) :
    let C_tilde : Matrix {i // i ∈ S} {i // i ∈ S} ℂ :=
      (L_invᴴ * C * L_inv).submatrix Subtype.val Subtype.val
    C_tilde.PosSemidef ∧
      ipCore C (φ x) (φ x') =
        ipCore C_tilde (fun s => (L *ᵥ φ x) s.1) (fun s => (L *ᵥ φ x') s.1) := by
  refine ⟨(hC.conjTranspose_mul_mul_same L_inv).submatrix Subtype.val, ?_⟩
  have hcob : ipCore C (φ x) (φ x') = ipCore (L_invᴴ * C * L_inv) (L *ᵥ φ x) (L *ᵥ φ x') := by
    rw [ipCore_conjTranspose_mul_mul C L_inv (L *ᵥ φ x) (L *ᵥ φ x')]
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  rw [hcob]
  unfold ipCore
  simp only [Matrix.submatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact (Finset.sum_coe_sort S _).symm
    · intro j _ hj
      simp [hvanish x' j hj]
  · intro i _ hi
    simp [hvanish x i hi]

/-- Unitary rotation preserves discrete `L²`-orthonormality of basis functions
(Appendix B, Step 4). -/
theorem unitary_preserves_orthonormal {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (w : Ω → ℂ) (e : ι → Ω → ℂ)
    (he : ∀ i j : ι, (∑ ω : Ω, w ω * (starRingEnd ℂ) (e i ω) * e j ω) = if i = j then 1 else 0)
    (α β : ι) :
    let e_hat : ι → Ω → ℂ := fun a ω => ∑ i : ι, U a i * e i ω
    (∑ ω : Ω, w ω * (starRingEnd ℂ) (e_hat α ω) * e_hat β ω) = if α = β then 1 else 0 := by
  intro e_hat
  have h1 :
      (∑ ω : Ω, w ω * (starRingEnd ℂ) (e_hat α ω) * e_hat β ω) =
      ∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (U α i) * U β j *
        (∑ ω : Ω, w ω * (starRingEnd ℂ) (e i ω) * e j ω) := by
    simp only [e_hat, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun ω _ => by ring
  rw [h1]
  have h2 :
      (∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (U α i) * U β j * (if i = j then (1 : ℂ) else 0)) =
      (U * Uᴴ) β α := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he i j]]
  rw [h2, hU, Matrix.one_apply]
  by_cases hαβ : α = β <;> simp [hαβ, eq_comm]

/-! ### Part 2: General `L`-Layer Alternating Circuits & Mixed-State Density-Matrix Kernels -/

/-- Uniform `N`-site tensor-product index type `(Fin N → Fin d)`. -/
abbrev UniformIdx (N d : ℕ) := TensorIdx (fun _ : Fin N => d)

/-- Tensor product of `N` local `d × d` operators on `UniformIdx N d`. -/
def localLayerOp {N d : ℕ} (u : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (UniformIdx N d) (UniformIdx N d) ℂ :=
  fun a b => ∏ k : Fin N, u k (a k) (b k)

/-- Prefix of an `L`-layer alternating circuit up to layer `m ≤ L`:
`U_0(x) = W_0`, `U_{m+1}(x) = W_{m+1} · S_m(x) · U_m(x)`. -/
def altCircuitPrefix {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (x : X) : ∀ (m : ℕ), m ≤ L → Matrix (UniformIdx N d) (UniformIdx N d) ℂ
  | 0, _ => W 0
  | m + 1, hm =>
      W ⟨m + 1, Nat.lt_succ_of_le hm⟩ *
        localLayerOp (fun k => u ⟨m, hm⟩ k x) *
        altCircuitPrefix W u x m (Nat.le_of_succ_le hm)

/-- Full `L`-layer alternating data-encoding circuit
`U(x) = W_L · S_{L-1}(x) · W_{L-1} · ⋯ · S_0(x) · W_0`. -/
def altCircuit {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (x : X) : Matrix (UniformIdx N d) (UniformIdx N d) ℂ :=
  altCircuitPrefix W u x L le_rfl

/-- Local `d²`-dimensional vectorized gate feature map over all `L * N` `(layer, site)` pairs. -/
def localGateFeature {L N d : ℕ} {X : Type*}
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ) :
    ∀ _p : Fin (L * N), X → Fin (d * d) → ℂ :=
  fun p x q =>
    let lk := (finProdFinEquiv (m := L) (n := N)).symm p
    let ab := (finProdFinEquiv (m := d) (n := d)).symm q
    u lk.1 lk.2 x ab.1 ab.2

/-- Local `d⁴`-dimensional doubled gate feature map `u_{ℓ,k}(x) ⊗ u_{ℓ,k}(x)*`. -/
def doubledLocalGateFeature {L N d : ℕ} {X : Type*}
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ) :
    ∀ _p : Fin (L * N), X → Fin ((d * d) * (d * d)) → ℂ :=
  fun p x q =>
    let q12 := (finProdFinEquiv (m := d * d) (n := d * d)).symm q
    localGateFeature u p x q12.1 * (starRingEnd ℂ) (localGateFeature u p x q12.2)

/-- Equivalence between `m` layer-pairs of `N`-site states and `(m * N)` local `d²`-dimensional
vectorized gate indices. -/
def altLayerPairEquiv (m N d : ℕ) :
    (Fin m → UniformIdx N d × UniformIdx N d) ≃ UniformIdx (m * N) (d * d) :=
  { toFun := fun f p =>
      let lk := (finProdFinEquiv (m := m) (n := N)).symm p
      finProdFinEquiv ((f lk.1).1 lk.2, (f lk.1).2 lk.2)
    invFun := fun g ℓ =>
      (fun k => ((finProdFinEquiv (m := d) (n := d)).symm (g (finProdFinEquiv (ℓ, k)))).1,
       fun k => ((finProdFinEquiv (m := d) (n := d)).symm (g (finProdFinEquiv (ℓ, k)))).2)
    left_inv := fun f => by
      funext ℓ
      ext k
      · dsimp only
        rw [(finProdFinEquiv (m := m) (n := N)).symm_apply_apply (ℓ, k)]
        simp only [Equiv.symm_apply_apply]
      · dsimp only
        rw [(finProdFinEquiv (m := m) (n := N)).symm_apply_apply (ℓ, k)]
        simp only [Equiv.symm_apply_apply]
    right_inv := fun g => by
      funext p
      dsimp only
      have hp : finProdFinEquiv (m := m) (n := N)
          ((finProdFinEquiv (m := m) (n := N)).symm p) = p :=
        Equiv.apply_symm_apply _ p
      have hq : finProdFinEquiv (m := d) (n := d)
          ((finProdFinEquiv (m := d) (n := d)).symm (g p)) = g p :=
        Equiv.apply_symm_apply _ (g p)
      rw [Prod.mk.eta, hp]
      exact hq }

/-- Prefix data-independent process tensor for an `L`-layer alternating circuit. -/
def altProcessPrefix {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ) :
    ∀ (m : ℕ), m ≤ L →
      Matrix (UniformIdx N d × UniformIdx N d) (Fin m → UniformIdx N d × UniformIdx N d) ℂ
  | 0, _ => fun cc₀ _ => W 0 cc₀.1 cc₀.2
  | m + 1, hm => fun cc₀ f =>
      W ⟨m + 1, Nat.lt_succ_of_le hm⟩ cc₀.1 (f (Fin.last m)).1 *
        altProcessPrefix W m (Nat.le_of_succ_le hm) ((f (Fin.last m)).2, cc₀.2) (Fin.init f)

/-- Data-independent linear process matrix mapping `|S(x)⟩⟩` to the vectorized circuit `U(x)`. -/
def altProcessMatrix {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ) :
    Matrix (UniformIdx N d × UniformIdx N d) (UniformIdx (L * N) (d * d)) ℂ :=
  fun cc₀ idx => altProcessPrefix W L le_rfl cc₀ ((altLayerPairEquiv L N d).symm idx)

/-- Data-independent linear state map `B` satisfying `U(x) |ψ₀⟩ = B |S(x)⟩⟩`. -/
def altStateMatrix {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) :
    Matrix (UniformIdx N d) (UniformIdx (L * N) (d * d)) ℂ :=
  fun c idx => ∑ c₀ : UniformIdx N d, altProcessMatrix W (c, c₀) idx * ψ₀ c₀

/-- PSD core matrix `M = Bᴴ B` for the state overlap `⟨ψ₀ | U(x)† U(x') | ψ₀⟩`. -/
def altOverlapCore {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) :
    Matrix (UniformIdx (L * N) (d * d)) (UniformIdx (L * N) (d * d)) ℂ :=
  (altStateMatrix W ψ₀)ᴴ * altStateMatrix W ψ₀

/-- Equivalence splitting `UniformIdx M (K * K)` into a pair of `UniformIdx M K` indices
(nearest-neighbor vertical interlacing). -/
def splitDoubleIdx (M K : ℕ) :
    UniformIdx M (K * K) ≃ UniformIdx M K × UniformIdx M K :=
  { toFun := fun f =>
      (fun p => ((finProdFinEquiv (m := K) (n := K)).symm (f p)).1,
       fun p => ((finProdFinEquiv (m := K) (n := K)).symm (f p)).2)
    invFun := fun fg p => finProdFinEquiv (m := K) (n := K) (fg.1 p, fg.2 p)
    left_inv := fun f => by
      funext p
      simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    right_inv := fun fg => by
      ext p <;> simp only [Equiv.symm_apply_apply] }

/-- PSD core matrix `C = M ⊗ M̄` for the pure-state embedding quantum kernel
`|⟨ψ₀ | U(x)† U(x') | ψ₀⟩|²` of an arbitrary `L`-layer alternating circuit. -/
def altKernelCore {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) :
    Matrix (UniformIdx (L * N) ((d * d) * (d * d)))
      (UniformIdx (L * N) ((d * d) * (d * d))) ℂ :=
  (doubledCore (altOverlapCore W ψ₀)).submatrix
    (splitDoubleIdx (L * N) (d * d)) (splitDoubleIdx (L * N) (d * d))

/-- Linear density-matrix Choi map sending `|S(x) ⊗ S(x)*⟩⟩` to `|U(x) ρ₀ U(x)ᴴ⟩⟩`. -/
def altDensityMatrix {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ρ₀ : Matrix (UniformIdx N d) (UniformIdx N d) ℂ) :
    Matrix (UniformIdx N d × UniformIdx N d) (UniformIdx (L * N) ((d * d) * (d * d))) ℂ :=
  fun c idx =>
    let idx12 := splitDoubleIdx (L * N) (d * d) idx
    ∑ a₁ : UniformIdx N d, ∑ a₂ : UniformIdx N d,
      altProcessMatrix W (c.1, a₁) idx12.1 * ρ₀ a₁ a₂ *
        (starRingEnd ℂ) (altProcessMatrix W (c.2, a₂) idx12.2)

/-- PSD core matrix `Dᴴ D` for the mixed-state density-matrix quantum kernel `Tr(ρ(x) ρ(x'))`. -/
def altMixedCore {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ρ₀ : Matrix (UniformIdx N d) (UniformIdx N d) ℂ) :
    Matrix (UniformIdx (L * N) ((d * d) * (d * d)))
      (UniformIdx (L * N) ((d * d) * (d * d))) ℂ :=
  (altDensityMatrix W ρ₀)ᴴ * altDensityMatrix W ρ₀

private def finSnocEquiv (m : ℕ) (β : Type*) : (Fin (m + 1) → β) ≃ (Fin m → β) × β :=
  { toFun := fun f => (Fin.init f, f (Fin.last m))
    invFun := fun p => Fin.snoc (α := fun _ => β) p.1 p.2
    left_inv := fun f => Fin.snoc_init_self f
    right_inv := fun p => by
      refine Prod.ext ?_ ?_
      · funext i
        simp [Fin.init, Fin.snoc]
      · simp [Fin.snoc] }

private lemma altCircuitPrefix_eq_sum {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (x : X) :
    ∀ (m : ℕ) (hm : m ≤ L) (c c₀ : UniformIdx N d),
      altCircuitPrefix W u x m hm c c₀ =
        ∑ f : Fin m → UniformIdx N d × UniformIdx N d,
          altProcessPrefix W m hm (c, c₀) f *
            ∏ ℓ : Fin m, localLayerOp (fun k => u (Fin.castLE hm ℓ) k x) (f ℓ).1 (f ℓ).2
  | 0, _, c, c₀ => by
      simp [altCircuitPrefix, altProcessPrefix]
  | m + 1, hm, c, c₀ => by
      have hm' : m ≤ L := Nat.le_of_succ_le hm
      let eSplit := finSnocEquiv m (UniformIdx N d × UniformIdx N d)
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      have hterm : ∀ (g : Fin m → UniformIdx N d × UniformIdx N d)
          (ab : UniformIdx N d × UniformIdx N d),
          altProcessPrefix W (m + 1) hm (c, c₀) (eSplit.symm (g, ab)) *
            (∏ ℓ : Fin (m + 1),
              localLayerOp (fun k => u (Fin.castLE hm ℓ) k x)
                (eSplit.symm (g, ab) ℓ).1 (eSplit.symm (g, ab) ℓ).2) =
          (W ⟨m + 1, Nat.lt_succ_of_le hm⟩ c ab.1 *
            localLayerOp (fun k => u ⟨m, hm⟩ k x) ab.1 ab.2) *
          (altProcessPrefix W m hm' (ab.2, c₀) g *
            ∏ ℓ : Fin m, localLayerOp (fun k => u (Fin.castLE hm' ℓ) k x) (g ℓ).1 (g ℓ).2) := by
        intro g ab
        have hinit : Fin.init (Fin.snoc (α := fun _ => UniformIdx N d × UniformIdx N d) g ab) = g := by
          funext i; simp [Fin.init, Fin.snoc]
        have hlast : Fin.snoc (α := fun _ => UniformIdx N d × UniformIdx N d) g ab (Fin.last m) = ab := by
          simp [Fin.snoc]
        have hprod :
            (∏ ℓ : Fin (m + 1),
              localLayerOp (fun k => u (Fin.castLE hm ℓ) k x)
                (Fin.snoc (α := fun _ => UniformIdx N d × UniformIdx N d) g ab ℓ).1
                (Fin.snoc (α := fun _ => UniformIdx N d × UniformIdx N d) g ab ℓ).2) =
            (∏ ℓ : Fin m, localLayerOp (fun k => u (Fin.castLE hm' ℓ) k x) (g ℓ).1 (g ℓ).2) *
              localLayerOp (fun k => u ⟨m, hm⟩ k x) ab.1 ab.2 := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun ℓ _ => ?_
            simp [Fin.snoc_castSucc]
          · have hlm : Fin.castLE hm (Fin.last m) = ⟨m, hm⟩ := Fin.ext rfl
            rw [hlast, hlm]
        simp only [eSplit, finSnocEquiv, Equiv.coe_fn_symm_mk, altProcessPrefix, hinit, hlast, hprod]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hstep :
          (∑ ab : UniformIdx N d × UniformIdx N d,
            ∑ g : Fin m → UniformIdx N d × UniformIdx N d,
              (W ⟨m + 1, Nat.lt_succ_of_le hm⟩ c ab.1 *
                localLayerOp (fun k => u ⟨m, hm⟩ k x) ab.1 ab.2) *
              (altProcessPrefix W m hm' (ab.2, c₀) g *
                ∏ ℓ : Fin m, localLayerOp (fun k => u (Fin.castLE hm' ℓ) k x) (g ℓ).1 (g ℓ).2)) =
          ∑ a : UniformIdx N d, ∑ b : UniformIdx N d,
            W ⟨m + 1, Nat.lt_succ_of_le hm⟩ c a *
              localLayerOp (fun k => u ⟨m, hm⟩ k x) a b *
              altCircuitPrefix W u x m hm' b c₀ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, ← altCircuitPrefix_eq_sum W u x m hm' b c₀]
      rw [hstep]
      simp only [altCircuitPrefix, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]

private lemma etkFeature_localGate_eq {L N d : ℕ} {X : Type*}
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ) (x : X)
    (f : Fin L → UniformIdx N d × UniformIdx N d) :
    etkFeature (localGateFeature u) x (altLayerPairEquiv L N d f) =
      ∏ ℓ : Fin L, localLayerOp (fun k => u ℓ k x) (f ℓ).1 (f ℓ).2 := by
  unfold etkFeature localGateFeature localLayerOp
  rw [← Equiv.prod_comp (finProdFinEquiv (m := L) (n := N))]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ℓ _ => Finset.prod_congr rfl fun k _ => ?_
  have h1 : altLayerPairEquiv L N d f (finProdFinEquiv (m := L) (n := N) (ℓ, k)) =
      finProdFinEquiv (m := d) (n := d) ((f ℓ).1 k, (f ℓ).2 k) := by
    simp only [altLayerPairEquiv, Equiv.coe_fn_mk]
    rw [(finProdFinEquiv (m := L) (n := N)).symm_apply_apply (ℓ, k)]
  rw [h1, (finProdFinEquiv (m := L) (n := N)).symm_apply_apply (ℓ, k),
    (finProdFinEquiv (m := d) (n := d)).symm_apply_apply]

private lemma altCircuit_eq_process_mulVec {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (x : X) (c c₀ : UniformIdx N d) :
    altCircuit W u x c c₀ =
      (altProcessMatrix W *ᵥ etkFeature (localGateFeature u) x) (c, c₀) := by
  unfold altCircuit altProcessMatrix Matrix.mulVec dotProduct
  rw [altCircuitPrefix_eq_sum W u x L le_rfl c c₀]
  rw [← Equiv.sum_comp (altLayerPairEquiv L N d)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.symm_apply_apply, Fin.castLE_rfl, etkFeature_localGate_eq]
  rfl

/-- Exact linear factorization of an arbitrary `L`-layer alternating circuit:
`U(x) |ψ₀⟩ = B |S(x)⟩⟩`, where `B` depends only on `{W_ℓ}, |ψ₀⟩` and `|S(x)⟩⟩` is the
tensor product of local `d²`-dimensional vectorized encoding gates. -/
theorem altCircuit_mulVec_eq_stateMatrix {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) (x : X) :
    altCircuit W u x *ᵥ ψ₀ = altStateMatrix W ψ₀ *ᵥ etkFeature (localGateFeature u) x := by
  ext c
  simp only [Matrix.mulVec, dotProduct, altStateMatrix]
  calc
    ∑ c₀ : UniformIdx N d, altCircuit W u x c c₀ * ψ₀ c₀
      = ∑ c₀ : UniformIdx N d,
          (∑ idx : UniformIdx (L * N) (d * d),
            altProcessMatrix W (c, c₀) idx * etkFeature (localGateFeature u) x idx) * ψ₀ c₀ := by
          refine Finset.sum_congr rfl fun c₀ _ => ?_
          rw [altCircuit_eq_process_mulVec W u x c c₀]
          rfl
    _ = ∑ idx : UniformIdx (L * N) (d * d),
          (∑ c₀ : UniformIdx N d, altProcessMatrix W (c, c₀) idx * ψ₀ c₀) *
            etkFeature (localGateFeature u) x idx := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun c₀ _ => by ring

/-- The overlap core `M = Bᴴ B` of an arbitrary `L`-layer alternating circuit is PSD. -/
theorem altOverlapCore_posSemidef {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) :
    (altOverlapCore W ψ₀).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (altStateMatrix W ψ₀)

/-- State overlap of an arbitrary `L`-layer alternating circuit as a PSD-core ETK. -/
theorem altCircuit_overlap_eq_etkValue {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) (x x' : X) :
    dotProduct (star (altCircuit W u x *ᵥ ψ₀)) (altCircuit W u x' *ᵥ ψ₀) =
      etkValue (altOverlapCore W ψ₀) (localGateFeature u) x x' := by
  rw [altCircuit_mulVec_eq_stateMatrix W u ψ₀ x, altCircuit_mulVec_eq_stateMatrix W u ψ₀ x']
  unfold etkValue ipCore altOverlapCore
  simp only [Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Complex.star_def, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-- The doubled ETK core of an arbitrary `L`-layer alternating circuit is PSD. -/
theorem altKernelCore_posSemidef {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) :
    (altKernelCore W ψ₀).PosSemidef :=
  (doubledCore_posSemidef (altOverlapCore_posSemidef W ψ₀)).submatrix
    (splitDoubleIdx (L * N) (d * d))

private lemma etkFeature_doubledLocalGate_eq {L N d : ℕ} {X : Type*}
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ) (x : X)
    (idx : UniformIdx (L * N) ((d * d) * (d * d))) :
    etkFeature (doubledLocalGateFeature u) x idx =
      doubledFeature (etkFeature (localGateFeature u) x)
        (splitDoubleIdx (L * N) (d * d) idx) := by
  unfold etkFeature doubledLocalGateFeature doubledFeature splitDoubleIdx
  simp only [Equiv.coe_fn_mk, map_prod, Finset.prod_mul_distrib]

/-- Main general alternating-circuit ETK theorem (Section IV):
for an arbitrary `L`-layer alternating circuit `U(x) = W_L S_{L-1}(x) ⋯ W_1 S_0(x) W_0`
with arbitrary local `d × d` data-encoding gates, the embedding quantum kernel
`|⟨ψ₀ | U(x)† U(x') | ψ₀⟩|²` equals the PSD-core ETK with local `d⁴`-dimensional features. -/
theorem altCircuit_pureKernel_eq_etkValue {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (ψ₀ : UniformIdx N d → ℂ) (x x' : X) :
    (Complex.normSq (dotProduct (star (altCircuit W u x *ᵥ ψ₀)) (altCircuit W u x' *ᵥ ψ₀)) : ℂ) =
      etkValue (altKernelCore W ψ₀) (doubledLocalGateFeature u) x x' := by
  rw [← Complex.mul_conj, altCircuit_overlap_eq_etkValue W u ψ₀ x x']
  unfold etkValue
  rw [← ipCore_doubled]
  unfold ipCore altKernelCore
  rw [← Equiv.sum_comp (splitDoubleIdx (L * N) (d * d)).symm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (splitDoubleIdx (L * N) (d * d)).symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, etkFeature_doubledLocalGate_eq]

/-- The mixed-state density-matrix ETK core `Dᴴ D` is unconditionally PSD. -/
theorem altMixedCore_posSemidef {L N d : ℕ}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (ρ₀ : Matrix (UniformIdx N d) (UniformIdx N d) ℂ) :
    (altMixedCore W ρ₀).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (altDensityMatrix W ρ₀)

private lemma altDensityMatrix_mulVec_eq {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    (ρ₀ : Matrix (UniformIdx N d) (UniformIdx N d) ℂ) (x : X)
    (c₁ c₂ : UniformIdx N d) :
    (altDensityMatrix W ρ₀ *ᵥ etkFeature (doubledLocalGateFeature u) x) (c₁, c₂) =
      (altCircuit W u x * ρ₀ * (altCircuit W u x)ᴴ) c₁ c₂ := by
  simp only [Matrix.mulVec, dotProduct, altDensityMatrix]
  have h1 :
      (∑ idx : UniformIdx (L * N) ((d * d) * (d * d)),
        (∑ a₁ : UniformIdx N d, ∑ a₂ : UniformIdx N d,
          altProcessMatrix W (c₁, a₁) (splitDoubleIdx (L * N) (d * d) idx).1 * ρ₀ a₁ a₂ *
            (starRingEnd ℂ) (altProcessMatrix W (c₂, a₂) (splitDoubleIdx (L * N) (d * d) idx).2)) *
        etkFeature (doubledLocalGateFeature u) x idx) =
      ∑ a₁ : UniformIdx N d, ∑ a₂ : UniformIdx N d,
        (altCircuit W u x c₁ a₁ * ρ₀ a₁ a₂) *
          (starRingEnd ℂ) (altCircuit W u x c₂ a₂) := by
    rw [← Equiv.sum_comp (splitDoubleIdx (L * N) (d * d)).symm]
    simp only [Equiv.apply_symm_apply, etkFeature_doubledLocalGate_eq, doubledFeature]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext p₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
      arg 2; ext p₂
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [altCircuit_eq_process_mulVec W u x c₁ a₁, altCircuit_eq_process_mulVec W u x c₂ a₂]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
  rw [h1]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Mixed-state / density-matrix quantum kernel ETK representation (Section II.D Eq. (14) &
Section IV Choi vectorization): for any Hermitian initial state `ρ₀` and `L`-layer alternating
circuit `U(x)`, the Hilbert-Schmidt kernel `Tr(ρ(x) ρ(x'))` with `ρ(x) = U(x) ρ₀ U(x)†`
equals a PSD-core ETK with local `d⁴`-dimensional features. -/
theorem altCircuit_densityKernel_eq_etkValue {L N d : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (UniformIdx N d) (UniformIdx N d) ℂ)
    (u : Fin L → Fin N → X → Matrix (Fin d) (Fin d) ℂ)
    {ρ₀ : Matrix (UniformIdx N d) (UniformIdx N d) ℂ} (hρ₀ : ρ₀.IsHermitian) (x x' : X) :
    let ρ : X → Matrix (UniformIdx N d) (UniformIdx N d) ℂ :=
      fun z => altCircuit W u z * ρ₀ * (altCircuit W u z)ᴴ
    Matrix.trace (ρ x * ρ x') =
      etkValue (altMixedCore W ρ₀) (doubledLocalGateFeature u) x x' := by
  intro ρ
  have hρH : (ρ x).IsHermitian := by
    show (altCircuit W u x * ρ₀ * (altCircuit W u x)ᴴ)ᴴ =
      altCircuit W u x * ρ₀ * (altCircuit W u x)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ₀.eq,
      Matrix.mul_assoc]
  have htr : Matrix.trace (ρ x * ρ x') =
      ∑ c : UniformIdx N d × UniformIdx N d,
        (starRingEnd ℂ) (ρ x c.1 c.2) * ρ x' c.1 c.2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, starRingEnd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : ρ x j i = star (ρ x i j) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrArg (fun M : Matrix _ _ ℂ => M j i) hρH.eq).symm
    rw [hij]
  rw [htr]
  have hvec : ∀ z : X, ∀ c : UniformIdx N d × UniformIdx N d,
      ρ z c.1 c.2 = (altDensityMatrix W ρ₀ *ᵥ etkFeature (doubledLocalGateFeature u) z) c :=
    fun z c => (altDensityMatrix_mulVec_eq W u ρ₀ z c.1 c.2).symm
  simp_rw [hvec]
  unfold etkValue ipCore altMixedCore
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-! ### Part 3: Section IV.A–IV.B Standard Form, Choi Operators `O'` and `ρ`, Isometry `P`,
    3D Real Features `T^(k)`, Core `C_T`, Pauli Transfer Matrix (Eq. 68), and Appendix C -/

/-- `n`-qubit computational basis index `Fin n → Fin 2`. -/
abbrev QubitState (n : ℕ) := UniformIdx n 2

/-- `(L + 1)`-wire index space for an `(L + 1)`-layer standard-form circuit on `n` qubits. -/
abbrev WireIdx (L n : ℕ) := Fin (L + 1) → QubitState n

/-- Diagonal entries of the single-qubit Pauli-Z rotation `exp(-i θ Z / 2)`. -/
noncomputable def rzPhase (θ : ℝ) (b : Fin 2) : ℂ :=
  if b = 0 then Complex.exp (-Complex.I * (θ : ℂ) / 2)
  else Complex.exp (Complex.I * (θ : ℂ) / 2)

/-- Diagonal entries of the `j`-th encoding layer `S_j(x) = ⨂_k exp(-i φ_{j,k}(x) Z_k / 2)`. -/
noncomputable def layerDiag {L n : ℕ} {X : Type*}
    (φ : Fin (L + 1) → Fin n → X → ℝ) (j : Fin (L + 1)) (x : X) (b : QubitState n) : ℂ :=
  ∏ k : Fin n, rzPhase (φ j k x) (b k)

/-- All-layer product diagonal vector `|S(x)⟩` on `WireIdx L n`. -/
noncomputable def allLayerDiag {L n : ℕ} {X : Type*}
    (φ : Fin (L + 1) → Fin n → X → ℝ) (x : X) (a : WireIdx L n) : ℂ :=
  ∏ j : Fin (L + 1), layerDiag φ j x (a j)

/-- Prefix of an `(L + 1)`-layer standard-form circuit `∏_{j=0}^{m-1} S_j(x) W_j`. -/
noncomputable def standardFormPrefix {L n : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (φ : Fin (L + 1) → Fin n → X → ℝ) (x : X) :
    ∀ (m : ℕ), m ≤ L + 1 → Matrix (QubitState n) (QubitState n) ℂ
  | 0, _ => 1
  | m + 1, hm =>
      Matrix.diagonal (layerDiag φ ⟨m, hm⟩ x) * W ⟨m, hm⟩ *
        standardFormPrefix W φ x m (Nat.le_of_succ_le hm)

/-- Standard-form data-dependent quantum circuit `U(x) = ∏_{j=0}^{L} S_j(x) W_j`
(Section IV.A, Eq. (40), covering every positive layer count `L + 1 ≥ 1`). -/
noncomputable def standardFormCircuit {L n : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (φ : Fin (L + 1) → Fin n → X → ℝ) (x : X) :
    Matrix (QubitState n) (QubitState n) ℂ :=
  standardFormPrefix W φ x (L + 1) le_rfl

/-- Embedding quantum kernel `K_U(x, x') = |⟨ψ₀ | U(x)† U(x') | ψ₀⟩|²` of a standard-form circuit. -/
noncomputable def standardFormKernel {L n : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (φ : Fin (L + 1) → Fin n → X → ℝ) (ψ₀ : QubitState n → ℂ) (x x' : X) : ℂ :=
  (Complex.normSq (dotProduct (star (standardFormCircuit W φ x *ᵥ ψ₀))
    (standardFormCircuit W φ x' *ᵥ ψ₀)) : ℂ)

/-- Corrected Choi operator `O'` on `(L + 1)` wires (Section IV.B Eq. (48), fixing the
extraneous `⊗ I` in the paper's even-layer branch):
pairs wires `(2j, 2j+1)` via `(W_{2j+1}† ⊗ I) |Φ⟩⟨Φ| (W_{2j+1} ⊗ I)` and places `I` on wire `L`
iff `L + 1` is odd. -/
def choiO' {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ) :
    Matrix (WireIdx L n) (WireIdx L n) ℂ :=
  fun a b =>
    (∏ j : Fin ((L + 1) / 2),
      (W ⟨2 * j.1 + 1, by omega⟩)ᴴ (a ⟨2 * j.1, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩) *
        W ⟨2 * j.1 + 1, by omega⟩ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1, by omega⟩)) *
    (if (L + 1) % 2 = 1 then if a (Fin.last L) = b (Fin.last L) then 1 else 0 else 1)

/-- Corrected Choi state `ρ` on `(L + 1)` wires (Section IV.B Eq. (49), fixing the mismatched
`W_{2j}` vs `W_{2j+1}†` and trailing `⊗ |Φ⟩⟨Φ|` → `⊗ I` in the paper's even-layer branch):
places `W₀|ψ₀⟩⟨ψ₀|W₀†` on wire `0`, pairs wires `(2j+1, 2j+2)` via
`(I ⊗ W_{2j+2}) |Φ⟩⟨Φ| (I ⊗ W_{2j+2}†)`, and places `I` on wire `L` iff `L + 1` is even. -/
def choiRho {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) :
    Matrix (WireIdx L n) (WireIdx L n) ℂ :=
  fun a b =>
    ((W 0 *ᵥ ψ₀) (a 0) * star ((W 0 *ᵥ ψ₀) (b 0))) *
    (∏ j : Fin (L / 2),
      W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩) *
        (W ⟨2 * j.1 + 2, by omega⟩)ᴴ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1 + 2, by omega⟩)) *
    (if (L + 1) % 2 = 0 then if a (Fin.last L) = b (Fin.last L) then 1 else 0 else 1)

/-- Hadamard core `A := O' ⊙ ρᵀ` (Section IV.B, Eq. (54)). -/
def choiCoreA {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) :
    Matrix (WireIdx L n) (WireIdx L n) ℂ :=
  choiO' W ⊙ (choiRho W ψ₀)ᵀ

private lemma posSemidef_of_outer {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    Matrix.PosSemidef (fun a b : ι => v a * star (v b)) := by
  have h : (fun a b : ι => v a * star (v b)) = Matrix.vecMulVec v (star v) := rfl
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star v

private lemma posSemidef_const_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.PosSemidef (fun _ _ : ι => (1 : ℂ)) := by
  simpa using posSemidef_of_outer (fun _ : ι => (1 : ℂ))

private lemma posSemidef_finset_hadamard {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (M : κ → Matrix ι ι ℂ) (hM : ∀ k ∈ s, (M k).PosSemidef) :
    Matrix.PosSemidef (fun a b : ι => ∏ k ∈ s, M k a b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using posSemidef_const_one (ι := ι)
  | insert k s hk ih =>
      have hprod : (fun a b : ι => ∏ r ∈ insert k s, M r a b) =
          M k ⊙ (fun a b : ι => ∏ r ∈ s, M r a b) := by
        ext a b
        rw [Finset.prod_insert hk]
        rfl
      rw [hprod]
      exact posSemidef_hadamard (hM k (Finset.mem_insert_self k s))
        (ih (fun r hr => hM r (Finset.mem_insert_of_mem hr)))

/-- `O'` is positive semidefinite for every choice of data-independent operators `{W_j}`
(Appendix D). -/
theorem choiO'_posSemidef {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ) :
    (choiO' W).PosSemidef := by
  let M : Fin ((L + 1) / 2) → Matrix (WireIdx L n) (WireIdx L n) ℂ := fun j a b =>
    (W ⟨2 * j.1 + 1, by omega⟩)ᴴ (a ⟨2 * j.1, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩) *
      W ⟨2 * j.1 + 1, by omega⟩ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1, by omega⟩)
  have hM : ∀ j ∈ (Finset.univ : Finset (Fin ((L + 1) / 2))), (M j).PosSemidef := by
    intro j _
    let v : WireIdx L n → ℂ := fun a =>
      (W ⟨2 * j.1 + 1, by omega⟩)ᴴ (a ⟨2 * j.1, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩)
    have hEq : M j = fun a b => v a * star (v b) := by
      ext a b
      simp [M, v, Matrix.conjTranspose_apply]
    rw [hEq]
    exact posSemidef_of_outer v
  let T : Matrix (WireIdx L n) (WireIdx L n) ℂ := fun a b =>
    if (L + 1) % 2 = 1 then if a (Fin.last L) = b (Fin.last L) then 1 else 0 else 1
  have hT : T.PosSemidef := by
    by_cases hodd : (L + 1) % 2 = 1
    · have hEq : T = (1 : Matrix (QubitState n) (QubitState n) ℂ).submatrix
          (fun a : WireIdx L n => a (Fin.last L)) (fun a : WireIdx L n => a (Fin.last L)) := by
        ext a b
        simp [T, hodd, Matrix.one_apply]
      rw [hEq]
      exact Matrix.PosSemidef.one.submatrix _
    · have hEq : T = fun _ _ => (1 : ℂ) := by ext a b; simp [T, hodd]
      rw [hEq]
      exact posSemidef_const_one
  have hO' : choiO' W = Matrix.hadamard (fun a b => ∏ j : Fin ((L + 1) / 2), M j a b) T := rfl
  rw [hO']
  exact posSemidef_hadamard (posSemidef_finset_hadamard Finset.univ M hM) hT

private lemma posSemidef_hadamard_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    Matrix.PosSemidef (fun a b => A a b * B a b * C a b) :=
  posSemidef_hadamard (posSemidef_hadamard hA hB) hC

private lemma choiRho_posSemidef_aux {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (u : QubitState n → ℂ) :
    Matrix.PosSemidef (fun a b : WireIdx L n =>
      (u (a 0) * star (u (b 0))) *
      (∏ j : Fin (L / 2),
        W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩) *
          (W ⟨2 * j.1 + 2, by omega⟩)ᴴ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1 + 2, by omega⟩)) *
      (if (L + 1) % 2 = 0 then if a (Fin.last L) = b (Fin.last L) then 1 else 0 else 1)) := by
  have hM0 : Matrix.PosSemidef (fun a b : WireIdx L n => u (a 0) * star (u (b 0))) :=
    posSemidef_of_outer (fun a : WireIdx L n => u (a 0))
  have hM : ∀ j ∈ (Finset.univ : Finset (Fin (L / 2))),
      Matrix.PosSemidef (fun a b : WireIdx L n =>
        W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩) *
          (W ⟨2 * j.1 + 2, by omega⟩)ᴴ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1 + 2, by omega⟩)) := by
    intro j _
    let v : WireIdx L n → ℂ := fun a =>
      W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩)
    have hEq : (fun a b : WireIdx L n =>
        W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩) *
          (W ⟨2 * j.1 + 2, by omega⟩)ᴴ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1 + 2, by omega⟩)) =
        (fun a b => v a * star (v b)) := by
      ext a b
      simp [v, Matrix.conjTranspose_apply]
    rw [hEq]
    exact posSemidef_of_outer v
  have hT : Matrix.PosSemidef (fun a b : WireIdx L n =>
      if (L + 1) % 2 = 0 then if a (Fin.last L) = b (Fin.last L) then (1 : ℂ) else 0 else 1) := by
    by_cases heven : (L + 1) % 2 = 0
    · have hEq : (fun a b : WireIdx L n =>
          if (L + 1) % 2 = 0 then if a (Fin.last L) = b (Fin.last L) then (1 : ℂ) else 0 else 1) =
          (1 : Matrix (QubitState n) (QubitState n) ℂ).submatrix
            (fun a : WireIdx L n => a (Fin.last L)) (fun a : WireIdx L n => a (Fin.last L)) := by
        ext a b
        simp [heven, Matrix.one_apply]
      rw [hEq]
      exact Matrix.PosSemidef.one.submatrix _
    · have hEq : (fun a b : WireIdx L n =>
          if (L + 1) % 2 = 0 then if a (Fin.last L) = b (Fin.last L) then (1 : ℂ) else 0 else 1) =
          fun _ _ => (1 : ℂ) := by
        ext a b; simp [heven]
      rw [hEq]
      exact posSemidef_const_one
  exact posSemidef_hadamard_three hM0 (posSemidef_finset_hadamard Finset.univ _ hM) hT

/-- `ρ` is positive semidefinite for every choice of `{W_j}` and `|ψ₀⟩` (Appendix D). -/
theorem choiRho_posSemidef {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) :
    (choiRho W ψ₀).PosSemidef :=
  choiRho_posSemidef_aux W (W 0 *ᵥ ψ₀)

/-- `A = O' ⊙ ρᵀ` is positive semidefinite by the Schur product theorem (Appendix D). -/
theorem choiCoreA_posSemidef {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) :
    (choiCoreA W ψ₀).PosSemidef :=
  posSemidef_hadamard (choiO'_posSemidef W) (choiRho_posSemidef W ψ₀).transpose

private lemma prod_even_mul_odd (L : ℕ) (f : Fin L → ℂ) :
    (∏ j : Fin ((L + 1) / 2), f ⟨2 * j.1, by omega⟩) *
      (∏ j : Fin (L / 2), f ⟨2 * j.1 + 1, by omega⟩) =
    ∏ r : Fin L, f r := by
  have heven :
      (∏ j : Fin ((L + 1) / 2), f ⟨2 * j.1, by omega⟩) =
      ∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r => r.1 % 2 = 0), f r := by
    refine Finset.prod_bij (fun j _ => (⟨2 * j.1, by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ h
      ext
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.1 / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp only
      omega
    · intro j _; rfl
  have hodd :
      (∏ j : Fin (L / 2), f ⟨2 * j.1 + 1, by omega⟩) =
      ∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r => ¬ r.1 % 2 = 0), f r := by
    refine Finset.prod_bij (fun j _ => (⟨2 * j.1 + 1, by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ h
      ext
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.1 / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp only
      omega
    · intro j _; rfl
  rw [heven, hodd, Finset.prod_filter_mul_prod_filter_not]

private lemma choiCoreA_apply {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) (a b : WireIdx L n) :
    choiCoreA W ψ₀ a b =
      star ((W 0 *ᵥ ψ₀) (a 0)) * (W 0 *ᵥ ψ₀) (b 0) *
      (∏ r : Fin L,
        star (W r.succ (a r.succ) (a r.castSucc)) * W r.succ (b r.succ) (b r.castSucc)) *
      (if a (Fin.last L) = b (Fin.last L) then 1 else 0) := by
  unfold choiCoreA choiO' choiRho
  simp only [Matrix.conjTranspose_apply]
  let f : Fin L → ℂ := fun r =>
    star (W r.succ (a r.succ) (a r.castSucc)) * W r.succ (b r.succ) (b r.castSucc)
  have hprod :
      (∏ j : Fin ((L + 1) / 2),
        star (W ⟨2 * j.1 + 1, by omega⟩ (a ⟨2 * j.1 + 1, by omega⟩) (a ⟨2 * j.1, by omega⟩)) *
          W ⟨2 * j.1 + 1, by omega⟩ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1, by omega⟩)) *
      (∏ j : Fin (L / 2),
        W ⟨2 * j.1 + 2, by omega⟩ (b ⟨2 * j.1 + 2, by omega⟩) (b ⟨2 * j.1 + 1, by omega⟩) *
          star (W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩))) =
      ∏ r : Fin L, f r := by
    have h1 :
        (∏ j : Fin ((L + 1) / 2),
          star (W ⟨2 * j.1 + 1, by omega⟩ (a ⟨2 * j.1 + 1, by omega⟩) (a ⟨2 * j.1, by omega⟩)) *
            W ⟨2 * j.1 + 1, by omega⟩ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1, by omega⟩)) =
        ∏ j : Fin ((L + 1) / 2), f ⟨2 * j.1, by omega⟩ := by
      refine Finset.prod_congr rfl fun j _ => by rfl
    have h2 :
        (∏ j : Fin (L / 2),
          W ⟨2 * j.1 + 2, by omega⟩ (b ⟨2 * j.1 + 2, by omega⟩) (b ⟨2 * j.1 + 1, by omega⟩) *
            star (W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩))) =
        ∏ j : Fin (L / 2), f ⟨2 * j.1 + 1, by omega⟩ := by
      refine Finset.prod_congr rfl fun j _ => by
        dsimp [f]
        ring
    rw [h1, h2]
    exact prod_even_mul_odd L f
  have htail :
      (if (L + 1) % 2 = 1 then if a (Fin.last L) = b (Fin.last L) then (1 : ℂ) else 0 else 1) *
      (if (L + 1) % 2 = 0 then if b (Fin.last L) = a (Fin.last L) then (1 : ℂ) else 0 else 1) =
      if a (Fin.last L) = b (Fin.last L) then 1 else 0 := by
    have hmod : (L + 1) % 2 = 0 ∨ (L + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (L + 1)
    rcases hmod with h | h
    · simp only [h, Nat.zero_ne_one, ↓reduceIte, one_mul, eq_comm]
    · simp only [h, Nat.one_ne_zero, ↓reduceIte, mul_one]
  change
    ((∏ j : Fin ((L + 1) / 2),
        star (W ⟨2 * j.1 + 1, by omega⟩ (a ⟨2 * j.1 + 1, by omega⟩) (a ⟨2 * j.1, by omega⟩)) *
          W ⟨2 * j.1 + 1, by omega⟩ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1, by omega⟩)) *
      (if (L + 1) % 2 = 1 then if a (Fin.last L) = b (Fin.last L) then 1 else 0 else 1)) *
      ((W 0 *ᵥ ψ₀) (b 0) * star ((W 0 *ᵥ ψ₀) (a 0)) *
        (∏ j : Fin (L / 2),
          W ⟨2 * j.1 + 2, by omega⟩ (b ⟨2 * j.1 + 2, by omega⟩) (b ⟨2 * j.1 + 1, by omega⟩) *
            star (W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩))) *
        (if (L + 1) % 2 = 0 then if b (Fin.last L) = a (Fin.last L) then 1 else 0 else 1)) = _
  calc
    (∏ j : Fin ((L + 1) / 2),
        star (W ⟨2 * j.1 + 1, by omega⟩ (a ⟨2 * j.1 + 1, by omega⟩) (a ⟨2 * j.1, by omega⟩)) *
          W ⟨2 * j.1 + 1, by omega⟩ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1, by omega⟩)) *
      (if (L + 1) % 2 = 1 then if a (Fin.last L) = b (Fin.last L) then 1 else 0 else 1) *
      ((W 0 *ᵥ ψ₀) (b 0) * star ((W 0 *ᵥ ψ₀) (a 0)) *
        (∏ j : Fin (L / 2),
          W ⟨2 * j.1 + 2, by omega⟩ (b ⟨2 * j.1 + 2, by omega⟩) (b ⟨2 * j.1 + 1, by omega⟩) *
            star (W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩))) *
        (if (L + 1) % 2 = 0 then if b (Fin.last L) = a (Fin.last L) then 1 else 0 else 1))
      = star ((W 0 *ᵥ ψ₀) (a 0)) * (W 0 *ᵥ ψ₀) (b 0) *
        ((∏ j : Fin ((L + 1) / 2),
            star (W ⟨2 * j.1 + 1, by omega⟩ (a ⟨2 * j.1 + 1, by omega⟩) (a ⟨2 * j.1, by omega⟩)) *
              W ⟨2 * j.1 + 1, by omega⟩ (b ⟨2 * j.1 + 1, by omega⟩) (b ⟨2 * j.1, by omega⟩)) *
          (∏ j : Fin (L / 2),
            W ⟨2 * j.1 + 2, by omega⟩ (b ⟨2 * j.1 + 2, by omega⟩) (b ⟨2 * j.1 + 1, by omega⟩) *
              star (W ⟨2 * j.1 + 2, by omega⟩ (a ⟨2 * j.1 + 2, by omega⟩) (a ⟨2 * j.1 + 1, by omega⟩)))) *
        ((if (L + 1) % 2 = 1 then if a (Fin.last L) = b (Fin.last L) then 1 else 0 else 1) *
          (if (L + 1) % 2 = 0 then if b (Fin.last L) = a (Fin.last L) then 1 else 0 else 1)) := by ring
    _ = _ := by rw [hprod, htail]

private lemma standardFormPrefix_mulVec_eq_sum {L n : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (φ : Fin (L + 1) → Fin n → X → ℝ) (ψ₀ : QubitState n → ℂ) (x : X) :
    ∀ (m : ℕ) (hm : m ≤ L) (c : QubitState n),
      (standardFormPrefix W φ x (m + 1) (Nat.succ_le_succ hm) *ᵥ ψ₀) c =
        ∑ a : Fin (m + 1) → QubitState n,
          (if a (Fin.last m) = c then (1 : ℂ) else 0) *
            (W 0 *ᵥ ψ₀) (a 0) *
            (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm) r.succ)
              (a r.succ) (a r.castSucc)) *
            (∏ j : Fin (m + 1), layerDiag φ (Fin.castLE (Nat.succ_le_succ hm) j) x (a j))
  | 0, _, c => by
      simp only [standardFormPrefix, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      let e0 : (Fin 1 → QubitState n) ≃ QubitState n := Equiv.funUnique (Fin 1) (QubitState n)
      rw [← Equiv.sum_comp e0.symm]
      simp [e0, Fin.last, mul_comm]
  | m + 1, hm, c => by
      have hm' : m ≤ L := Nat.le_of_succ_le hm
      let eSplit := finSnocEquiv (m + 1) (QubitState n)
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      have hterm : ∀ (g : Fin (m + 1) → QubitState n) (d : QubitState n),
          (if eSplit.symm (g, d) (Fin.last (m + 1)) = c then (1 : ℂ) else 0) *
            (W 0 *ᵥ ψ₀) (eSplit.symm (g, d) 0) *
            (∏ r : Fin (m + 1),
              W (Fin.castLE (Nat.succ_le_succ hm) r.succ)
                (eSplit.symm (g, d) r.succ) (eSplit.symm (g, d) r.castSucc)) *
            (∏ j : Fin (m + 2),
              layerDiag φ (Fin.castLE (Nat.succ_le_succ hm) j) x (eSplit.symm (g, d) j)) =
          (if d = c then (1 : ℂ) else 0) *
            (layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x d *
              W ⟨m + 1, Nat.succ_le_succ hm⟩ d (g (Fin.last m))) *
            ((W 0 *ᵥ ψ₀) (g 0) *
              (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                (g r.succ) (g r.castSucc)) *
              (∏ j : Fin (m + 1),
                layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j))) := by
        intro g d
        have hlast : Fin.snoc (α := fun _ => QubitState n) g d (Fin.last (m + 1)) = d := by
          simp [Fin.snoc]
        have hzero : Fin.snoc (α := fun _ => QubitState n) g d 0 = g 0 := by
          have h0 : (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) := rfl
          rw [h0, Fin.snoc_castSucc]
        have hprodW :
            (∏ r : Fin (m + 1),
              W (Fin.castLE (Nat.succ_le_succ hm) r.succ)
                (Fin.snoc (α := fun _ => QubitState n) g d r.succ)
                (Fin.snoc (α := fun _ => QubitState n) g d r.castSucc)) =
            (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                (g r.succ) (g r.castSucc)) *
              W ⟨m + 1, Nat.succ_le_succ hm⟩ d (g (Fin.last m)) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun r _ => ?_
            have hs : r.castSucc.succ = r.succ.castSucc := rfl
            rw [hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
            rfl
          · have hls : (Fin.last m).succ = Fin.last (m + 1) := rfl
            rw [hls, hlast, Fin.snoc_castSucc]
            rfl
        have hprodS :
            (∏ j : Fin (m + 2),
              layerDiag φ (Fin.castLE (Nat.succ_le_succ hm) j) x
                (Fin.snoc (α := fun _ => QubitState n) g d j)) =
            (∏ j : Fin (m + 1),
              layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j)) *
              layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x d := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            rw [Fin.snoc_castSucc]
            rfl
          · rw [hlast]
            rfl
        simp only [eSplit, finSnocEquiv, Equiv.coe_fn_symm_mk, hlast, hzero, hprodW, hprodS]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcollapse :
          (∑ d : QubitState n, ∑ g : Fin (m + 1) → QubitState n,
            (if d = c then (1 : ℂ) else 0) *
              (layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x d *
                W ⟨m + 1, Nat.succ_le_succ hm⟩ d (g (Fin.last m))) *
              ((W 0 *ᵥ ψ₀) (g 0) *
                (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                  (g r.succ) (g r.castSucc)) *
                (∏ j : Fin (m + 1),
                  layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j)))) =
          layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x c *
            ∑ b : QubitState n, W ⟨m + 1, Nat.succ_le_succ hm⟩ c b *
              (standardFormPrefix W φ x (m + 1) (Nat.succ_le_succ hm') *ᵥ ψ₀) b := by
        have hdsum :
            (∑ d : QubitState n, ∑ g : Fin (m + 1) → QubitState n,
              (if d = c then (1 : ℂ) else 0) *
                (layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x d *
                  W ⟨m + 1, Nat.succ_le_succ hm⟩ d (g (Fin.last m))) *
                ((W 0 *ᵥ ψ₀) (g 0) *
                  (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                    (g r.succ) (g r.castSucc)) *
                  (∏ j : Fin (m + 1),
                    layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j)))) =
            ∑ g : Fin (m + 1) → QubitState n,
              layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x c *
                W ⟨m + 1, Nat.succ_le_succ hm⟩ c (g (Fin.last m)) *
                ((W 0 *ᵥ ψ₀) (g 0) *
                  (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                    (g r.succ) (g r.castSucc)) *
                  (∏ j : Fin (m + 1),
                    layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hite : ∀ d : QubitState n,
              (if d = c then (1 : ℂ) else 0) *
                (layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x d *
                  W ⟨m + 1, Nat.succ_le_succ hm⟩ d (g (Fin.last m))) *
                ((W 0 *ᵥ ψ₀) (g 0) *
                  (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                    (g r.succ) (g r.castSucc)) *
                  (∏ j : Fin (m + 1),
                    layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j))) =
              if d = c then
                layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x d *
                  W ⟨m + 1, Nat.succ_le_succ hm⟩ d (g (Fin.last m)) *
                  ((W 0 *ᵥ ψ₀) (g 0) *
                    (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                      (g r.succ) (g r.castSucc)) *
                    (∏ j : Fin (m + 1),
                      layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j)))
              else 0 := by intro d; split_ifs <;> ring
          simp_rw [hite]
          simp
        rw [hdsum]
        simp_rw [standardFormPrefix_mulVec_eq_sum W φ ψ₀ x m hm']
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hb : (∑ b : QubitState n,
            layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x c *
              (W ⟨m + 1, Nat.succ_le_succ hm⟩ c b *
                ((if g (Fin.last m) = b then (1 : ℂ) else 0) *
                  (W 0 *ᵥ ψ₀) (g 0) *
                  (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                    (g r.succ) (g r.castSucc)) *
                  (∏ j : Fin (m + 1),
                    layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j))))) =
            layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x c *
              W ⟨m + 1, Nat.succ_le_succ hm⟩ c (g (Fin.last m)) *
              ((W 0 *ᵥ ψ₀) (g 0) *
                (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                  (g r.succ) (g r.castSucc)) *
                (∏ j : Fin (m + 1),
                  layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j))) := by
          have hmove : ∀ b : QubitState n,
              layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x c *
                (W ⟨m + 1, Nat.succ_le_succ hm⟩ c b *
                  ((if g (Fin.last m) = b then (1 : ℂ) else 0) *
                    (W 0 *ᵥ ψ₀) (g 0) *
                    (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                      (g r.succ) (g r.castSucc)) *
                    (∏ j : Fin (m + 1),
                      layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j)))) =
              if g (Fin.last m) = b then
                layerDiag φ ⟨m + 1, Nat.succ_le_succ hm⟩ x c *
                  W ⟨m + 1, Nat.succ_le_succ hm⟩ c b *
                  ((W 0 *ᵥ ψ₀) (g 0) *
                    (∏ r : Fin m, W (Fin.castLE (Nat.succ_le_succ hm') r.succ)
                      (g r.succ) (g r.castSucc)) *
                    (∏ j : Fin (m + 1),
                      layerDiag φ (Fin.castLE (Nat.succ_le_succ hm') j) x (g j)))
              else 0 := by
            intro b; split_ifs <;> ring
          simp_rw [hmove]
          simp
        exact hb.symm
      rw [hcollapse]
      simp only [standardFormPrefix, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec]
      rfl

/-- Exact Choi / snake trace representation (Section IV.B, Eqs. (47) & (53)) for ALL positive
layer counts `L + 1 ≥ 1` (both odd and even):
`⟨ψ₀ | U(x)† U(x') | ψ₀⟩ = Tr(ρ S(x)† O' S(x')) = ⟨S(x) | O' ⊙ ρᵀ | S(x')⟩`. -/
theorem standardForm_overlap_eq_choi_trace {L n : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (φ : Fin (L + 1) → Fin n → X → ℝ) (ψ₀ : QubitState n → ℂ) (x x' : X) :
    dotProduct (star (standardFormCircuit W φ x *ᵥ ψ₀)) (standardFormCircuit W φ x' *ᵥ ψ₀) =
      Matrix.trace (choiRho W ψ₀ * (Matrix.diagonal (allLayerDiag φ x))ᴴ *
        choiO' W * Matrix.diagonal (allLayerDiag φ x')) ∧
    dotProduct (star (standardFormCircuit W φ x *ᵥ ψ₀)) (standardFormCircuit W φ x' *ᵥ ψ₀) =
      ipCore (choiCoreA W ψ₀) (allLayerDiag φ x) (allLayerDiag φ x') := by
  have hip :
      dotProduct (star (standardFormCircuit W φ x *ᵥ ψ₀)) (standardFormCircuit W φ x' *ᵥ ψ₀) =
        ipCore (choiCoreA W ψ₀) (allLayerDiag φ x) (allLayerDiag φ x') := by
    unfold standardFormCircuit dotProduct ipCore
    simp only [Pi.star_apply, standardFormPrefix_mulVec_eq_sum W φ ψ₀ _ L le_rfl,
      Fin.castLE_rfl, id_eq]
    have hexpand : ∀ c : QubitState n,
        star (∑ a : WireIdx L n,
          (if a (Fin.last L) = c then (1 : ℂ) else 0) * (W 0 *ᵥ ψ₀) (a 0) *
            (∏ r : Fin L, W r.succ (a r.succ) (a r.castSucc)) *
            (∏ j : Fin (L + 1), layerDiag φ j x (a j))) *
        (∑ b : WireIdx L n,
          (if b (Fin.last L) = c then (1 : ℂ) else 0) * (W 0 *ᵥ ψ₀) (b 0) *
            (∏ r : Fin L, W r.succ (b r.succ) (b r.castSucc)) *
            (∏ j : Fin (L + 1), layerDiag φ j x' (b j))) =
        ∑ a : WireIdx L n, ∑ b : WireIdx L n,
          (if a (Fin.last L) = c then (1 : ℂ) else 0) *
            star ((W 0 *ᵥ ψ₀) (a 0)) *
            (∏ r : Fin L, star (W r.succ (a r.succ) (a r.castSucc))) *
            (∏ j : Fin (L + 1), star (layerDiag φ j x (a j))) *
          ((if b (Fin.last L) = c then (1 : ℂ) else 0) *
            (W 0 *ᵥ ψ₀) (b 0) *
            (∏ r : Fin L, W r.succ (b r.succ) (b r.castSucc)) *
            (∏ j : Fin (L + 1), layerDiag φ j x' (b j))) := by
      intro c
      rw [Complex.star_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_prod, apply_ite (starRingEnd ℂ), map_one, map_zero, starRingEnd_apply]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hmove : ∀ c : QubitState n,
        (if a (Fin.last L) = c then (1 : ℂ) else 0) *
          star ((W 0 *ᵥ ψ₀) (a 0)) *
          (∏ r : Fin L, star (W r.succ (a r.succ) (a r.castSucc))) *
          (∏ j : Fin (L + 1), star (layerDiag φ j x (a j))) *
        ((if b (Fin.last L) = c then (1 : ℂ) else 0) *
          (W 0 *ᵥ ψ₀) (b 0) *
          (∏ r : Fin L, W r.succ (b r.succ) (b r.castSucc)) *
          (∏ j : Fin (L + 1), layerDiag φ j x' (b j))) =
        if a (Fin.last L) = c then
          (if b (Fin.last L) = c then (1 : ℂ) else 0) *
            (star ((W 0 *ᵥ ψ₀) (a 0)) * (W 0 *ᵥ ψ₀) (b 0) *
              (∏ r : Fin L, star (W r.succ (a r.succ) (a r.castSucc)) *
                W r.succ (b r.succ) (b r.castSucc)) *
              (star (allLayerDiag φ x a) * allLayerDiag φ x' b))
        else 0 := by
      intro c
      unfold allLayerDiag
      rw [Complex.star_def, map_prod]
      simp only [starRingEnd_apply, Finset.prod_mul_distrib]
      split_ifs <;> ring
    simp_rw [hmove]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, choiCoreA_apply, starRingEnd_apply]
    by_cases hab : a (Fin.last L) = b (Fin.last L)
    · simp [hab]; ring
    · have hba : b (Fin.last L) ≠ a (Fin.last L) := Ne.symm hab
      simp [hab, hba]
  refine ⟨?_, hip⟩
  rw [hip]
  unfold choiCoreA
  rw [← trace_diagonal_mul_eq_ipCore (choiO' W) (choiRho W ψ₀)
    (allLayerDiag φ x) (allLayerDiag φ x')]
  have hcyc :
      Matrix.trace (choiRho W ψ₀ * (Matrix.diagonal (allLayerDiag φ x))ᴴ *
        choiO' W * Matrix.diagonal (allLayerDiag φ x')) =
      Matrix.trace ((Matrix.diagonal (allLayerDiag φ x))ᴴ *
        choiO' W * Matrix.diagonal (allLayerDiag φ x') * choiRho W ψ₀) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  exact hcyc.symm

/-- Equivalence between `(L + 1)`-layer `n`-qubit wire indices and `(L + 1) * n` site indices. -/
def wireSiteEquiv (L n : ℕ) : WireIdx L n ≃ UniformIdx ((L + 1) * n) 2 :=
  { toFun := fun a p =>
      let jk := (finProdFinEquiv (m := L + 1) (n := n)).symm p
      a jk.1 jk.2
    invFun := fun f j k => f (finProdFinEquiv (m := L + 1) (n := n) (j, k))
    left_inv := fun a => by
      funext j k
      dsimp only
      rw [(finProdFinEquiv (m := L + 1) (n := n)).symm_apply_apply (j, k)]
    right_inv := fun f => by
      funext p
      dsimp only
      have hp : finProdFinEquiv (m := L + 1) (n := n)
          ((finProdFinEquiv (m := L + 1) (n := n)).symm p) = p :=
        Equiv.apply_symm_apply _ p
      rw [Prod.mk.eta, hp] }

/-- Site-reindexed Hadamard core `A` on `UniformIdx ((L + 1) * n) 2`. -/
def siteCoreA {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) :
    Matrix (UniformIdx ((L + 1) * n) 2) (UniformIdx ((L + 1) * n) 2) ℂ :=
  (choiCoreA W ψ₀).submatrix (wireSiteEquiv L n).symm (wireSiteEquiv L n).symm

/-- Vertical nearest-neighbor tensor product `C = Aᵀ ⊗_v A` (Section IV.B, Eqs. (55)–(57)). -/
def verticalCoreC {N : ℕ} (A : Matrix (UniformIdx N 2) (UniformIdx N 2) ℂ) :
    Matrix (UniformIdx N 4) (UniformIdx N 4) ℂ :=
  (Aᵀ ⊗ₖ A).submatrix (splitDoubleIdx N 2) (splitDoubleIdx N 2)

/-- The `4 × 3` Pauli-vectorization isometry `P` (Section IV.B, Eq. (59)). -/
noncomputable def isometryP : Matrix (Fin 4) (Fin 3) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 0, 0; 0, 1, Complex.I; 0, 1, -Complex.I; 1, 0, 0]

/-- `N`-fold tensor product `P^{⊗N}` mapping `UniformIdx N 3` to `UniformIdx N 4`. -/
noncomputable def isometryPN (N : ℕ) :
    Matrix (UniformIdx N 4) (UniformIdx N 3) ℂ :=
  fun i j => ∏ k : Fin N, isometryP (i k) (j k)

/-- Normalized 3D real local trigonometric feature `|T^(k)(x)⟩ = (1/√2)(1, cos θ, sin θ)ᵀ`
(Section IV.B, Eq. (67)). -/
noncomputable def trigLocalVec (θ : ℝ) : Fin 3 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ![1, (Real.cos θ : ℂ), (Real.sin θ : ℂ)]

/-- Site-indexed 3D trigonometric local feature maps for a standard-form circuit. -/
noncomputable def standardFormTrigFeature {L n : ℕ} {X : Type*}
    (φ : Fin (L + 1) → Fin n → X → ℝ) :
    ∀ _p : Fin ((L + 1) * n), X → Fin 3 → ℂ :=
  fun p x =>
    let jk := (finProdFinEquiv (m := L + 1) (n := n)).symm p
    trigLocalVec (φ jk.1 jk.2 x)

/-- Real symmetric PSD core tensor `C_T := 4^N (P†)^{⊗N} C P^{⊗N}` (Section IV.B, Eq. (66)). -/
noncomputable def coreCT {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) :
    Matrix (UniformIdx ((L + 1) * n) 3) (UniformIdx ((L + 1) * n) 3) ℂ :=
  ((4 : ℂ) ^ ((L + 1) * n)) •
    ((isometryPN ((L + 1) * n))ᴴ * verticalCoreC (siteCoreA W ψ₀) * isometryPN ((L + 1) * n))

/-- Single-qubit Pauli matrices `P_0 = I`, `P_1 = X`, `P_2 = Y`. -/
def pauli012 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]

/-- Pauli string `P_i = ⨂_k P_{i_k}` indexed by `i ∈ {0, 1, 2}^N` (Section IV.B, Eq. (68)). -/
def pauliString {N : ℕ} (r : UniformIdx N 3) :
    Matrix (UniformIdx N 2) (UniformIdx N 2) ℂ :=
  fun b a => ∏ k : Fin N, pauli012 (r k) (b k) (a k)

private lemma sqrt_two_mul_self_complex : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [sq, sqrt_two_mul_self_complex]

private lemma inv_sqrt_two_pow_two : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, inv_sqrt_two_sq]

/-- `P` is an isometry: `Pᴴ P = I₃` (Section IV.B, Eq. (59)). -/
theorem isometryP_conjTranspose_mul_self : isometryPᴴ * isometryP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [isometryP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [inv_sqrt_two_sq]

/-- Each local 3D trigonometric feature vector `|T^(k)(x)⟩` has unit norm
(Section IV.B, Eqs. (62) & (67)). -/
theorem trigLocalVec_normSq (θ : ℝ) :
    ∑ i : Fin 3, Complex.normSq (trigLocalVec θ i) = 1 := by
  have hval :
      ∑ i : Fin 3, Complex.normSq (trigLocalVec θ i) =
        Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
        Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹ * (Real.cos θ : ℂ)) +
        Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sin θ : ℂ)) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hval]
  simp only [map_mul, Complex.normSq_ofReal, Complex.normSq_one, Complex.normSq_inv]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  rw [hsq]
  linarith

private lemma two_mul_isometryP_mulVec_trig (θ : ℝ) (q : Fin 4) :
    (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) q =
      (starRingEnd ℂ) (rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm q).1) *
        rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm q).2 := by
  have hinv2 : (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = 1 := by
    rw [← sq, inv_sqrt_two_pow_two]
    norm_num
  have hstar_neg : (starRingEnd ℂ) (Complex.exp (-Complex.I * (θ : ℂ) / 2)) =
      Complex.exp (Complex.I * (θ : ℂ) / 2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  have hstar_pos : (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ) / 2)) =
      Complex.exp (-Complex.I * (θ : ℂ) / 2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  have heuler_pos : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have heuler_neg : (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    have h := Complex.exp_mul_I (-(θ : ℂ))
    rw [show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring, h]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hq0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by decide
  have hq1 : (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := by decide
  have hq2 : (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := by decide
  have hq3 : (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases q
  · change (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 0 =
      (starRingEnd ℂ) (rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 0).1) *
        rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 0).2
    rw [hq0]
    have hL : (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 0 = 1 := by
      have hm : (isometryP *ᵥ trigLocalVec θ) 0 =
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
        simp [isometryP, trigLocalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm, hinv2]
    rw [hL]
    simp only [rzPhase, ↓reduceIte, hstar_neg, ← Complex.exp_add]
    have hexp : Complex.I * (θ : ℂ) / 2 + -Complex.I * (θ : ℂ) / 2 = 0 := by ring
    rw [hexp, Complex.exp_zero]
  · change (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 1 =
      (starRingEnd ℂ) (rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 1).1) *
        rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 1).2
    rw [hq1]
    have hL : (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 1 =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      have hm : (isometryP *ᵥ trigLocalVec θ) 1 =
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
        simp [isometryP, trigLocalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      rw [hm, ← mul_assoc, hinv2, one_mul]
    rw [hL, heuler_pos]
    simp only [rzPhase, ↓reduceIte, h10, hstar_neg, ← Complex.exp_add]
    congr 1; ring
  · change (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 2 =
      (starRingEnd ℂ) (rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 2).1) *
        rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 2).2
    rw [hq2]
    have hL : (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 2 =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      have hm : (isometryP *ᵥ trigLocalVec θ) 2 =
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) := by
        simp [isometryP, trigLocalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      rw [hm, ← mul_assoc, hinv2, one_mul]
    rw [hL, heuler_neg]
    simp only [rzPhase, ↓reduceIte, h10, hstar_pos, ← Complex.exp_add]
    congr 1; ring
  · change (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 3 =
      (starRingEnd ℂ) (rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 3).1) *
        rzPhase θ ((finProdFinEquiv (m := 2) (n := 2)).symm 3).2
    rw [hq3]
    have hL : (2 : ℂ) * (isometryP *ᵥ trigLocalVec θ) 3 = 1 := by
      have hm : (isometryP *ᵥ trigLocalVec θ) 3 =
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
        simp [isometryP, trigLocalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm, hinv2]
    rw [hL]
    simp only [rzPhase, ↓reduceIte, h10, hstar_pos, ← Complex.exp_add]
    have hexp : -Complex.I * (θ : ℂ) / 2 + Complex.I * (θ : ℂ) / 2 = 0 := by ring
    rw [hexp, Complex.exp_zero]

/-- `C_T` is positive semidefinite (Appendix D). -/
theorem coreCT_posSemidef {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) :
    (coreCT W ψ₀).PosSemidef := by
  have hA : (siteCoreA W ψ₀).PosSemidef :=
    (choiCoreA_posSemidef W ψ₀).submatrix (wireSiteEquiv L n).symm
  have hC : (verticalCoreC (siteCoreA W ψ₀)).PosSemidef := by
    unfold verticalCoreC
    exact (hA.transpose.kronecker hA).submatrix (splitDoubleIdx ((L + 1) * n) 2)
  have hP : ((isometryPN ((L + 1) * n))ᴴ * verticalCoreC (siteCoreA W ψ₀) *
      isometryPN ((L + 1) * n)).PosSemidef :=
    hC.conjTranspose_mul_mul_same (isometryPN ((L + 1) * n))
  have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ ((L + 1) * n) := by positivity
  have hsmul : coreCT W ψ₀ = ((4 : ℝ) ^ ((L + 1) * n)) •
      ((isometryPN ((L + 1) * n))ᴴ * verticalCoreC (siteCoreA W ψ₀) * isometryPN ((L + 1) * n)) := by
    ext i j
    simp [coreCT, Complex.real_smul]
  rw [hsmul]
  exact hP.smul hnn

private lemma ipCore_vertical_trig_general {N : ℕ} {X : Type*}
    (A : Matrix (UniformIdx N 2) (UniformIdx N 2) ℂ) (hA : A.IsHermitian)
    (θ : Fin N → X → ℝ) (x x' : X) :
    let s : X → UniformIdx N 2 → ℂ := fun z f => ∏ p : Fin N, rzPhase (θ p z) (f p)
    let T : ∀ _p : Fin N, X → Fin 3 → ℂ := fun p z => trigLocalVec (θ p z)
    ipCore A (s x) (s x') * (starRingEnd ℂ) (ipCore A (s x) (s x')) =
      etkValue (((4 : ℂ) ^ N) • ((isometryPN N)ᴴ * verticalCoreC A * isometryPN N)) T x x' := by
  intro s T
  let E : X → UniformIdx N 4 → ℂ := fun z i =>
    (starRingEnd ℂ) (s z (splitDoubleIdx N 2 i).1) * s z (splitDoubleIdx N 2 i).2
  have hC_step :
      ipCore A (s x) (s x') * (starRingEnd ℂ) (ipCore A (s x) (s x')) =
      ipCore (verticalCoreC A) (E x) (E x') := by
    have hconj :
        (starRingEnd ℂ) (ipCore A (s x) (s x')) =
        ipCore Aᵀ (fun a => (starRingEnd ℂ) (s x a)) (fun b => (starRingEnd ℂ) (s x' b)) := by
      unfold ipCore
      simp only [map_sum, map_mul, starRingEnd_apply, star_star, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : star (A i j) = A j i := by
        simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix _ _ ℂ => M j i) hA.eq
      rw [hji]
    rw [mul_comm, hconj]
    unfold ipCore verticalCoreC E
    rw [← Equiv.sum_comp (splitDoubleIdx N 2).symm]
    trans ∑ p : UniformIdx N 2 × UniformIdx N 2, ∑ q : UniformIdx N 2 × UniformIdx N 2,
        (starRingEnd ℂ) ((starRingEnd ℂ) (s x p.1) * s x p.2) *
          (Aᵀ p.1 q.1 * A p.2 q.2) *
          ((starRingEnd ℂ) (s x' q.1) * s x' q.2)
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by
        simp only [map_mul, starRingEnd_apply, star_star]
        ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp (splitDoubleIdx N 2).symm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
  rw [hC_step]
  have hE_eq : ∀ z : X, E z = ((2 : ℂ) ^ N) • (isometryPN N *ᵥ etkFeature T z) := by
    intro z
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, isometryPN, etkFeature]
    have hprod_sum :
        (∑ r : UniformIdx N 3, (∏ k : Fin N, isometryP (i k) (r k)) *
          (∏ k : Fin N, T k z (r k))) =
        ∏ k : Fin N, (isometryP *ᵥ T k z) (i k) := by
      have h1 : ∀ r : UniformIdx N 3,
          (∏ k : Fin N, isometryP (i k) (r k)) * (∏ k : Fin N, T k z (r k)) =
          ∏ k : Fin N, isometryP (i k) (r k) * T k z (r k) :=
        fun r => (Finset.prod_mul_distrib).symm
      simp_rw [h1]
      exact (Fintype.prod_sum (fun k c => isometryP (i k) c * T k z c)).symm
    rw [hprod_sum]
    have hpow : (2 : ℂ) ^ N = ∏ _k : Fin N, (2 : ℂ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    unfold E s
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact (two_mul_isometryP_mulVec_trig (θ p z) (i p)).symm
  rw [hE_eq x, hE_eq x']
  unfold etkValue
  have h4 : (4 : ℂ) ^ N = (starRingEnd ℂ) ((2 : ℂ) ^ N) * (2 : ℂ) ^ N := by
    rw [map_pow, map_ofNat, ← mul_pow]
    norm_num
  have hsmul_ip : ∀ (M : Matrix (UniformIdx N 4) (UniformIdx N 4) ℂ) (u v : UniformIdx N 4 → ℂ),
      ipCore M (((2 : ℂ) ^ N) • u) (((2 : ℂ) ^ N) • v) =
        (4 : ℂ) ^ N * ipCore M u v := by
    intro M u v
    unfold ipCore
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, h4]
    ring
  rw [hsmul_ip]
  have hsmul_core :
      ipCore (((4 : ℂ) ^ N) • ((isometryPN N)ᴴ * verticalCoreC A * isometryPN N))
        (etkFeature T x) (etkFeature T x') =
      (4 : ℂ) ^ N * ipCore ((isometryPN N)ᴴ * verticalCoreC A * isometryPN N)
        (etkFeature T x) (etkFeature T x') := by
    unfold ipCore
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s_idx _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsmul_core]
  congr 1
  unfold ipCore
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
  trans ∑ r : UniformIdx N 3, ∑ i : UniformIdx N 4, ∑ j : UniformIdx N 4, ∑ s_idx : UniformIdx N 3,
      star (isometryPN N i r) * star (etkFeature T x r) * verticalCoreC A i j *
        (isometryPN N j s_idx * etkFeature T x' s_idx)
  · trans ∑ i : UniformIdx N 4, ∑ r : UniformIdx N 3, ∑ j : UniformIdx N 4, ∑ s_idx : UniformIdx N 3,
        star (isometryPN N i r) * star (etkFeature T x r) * verticalCoreC A i j *
          (isometryPN N j s_idx * etkFeature T x' s_idx)
    · refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      exact Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s_idx _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by ring

/-- Main Section IV.B theorem (Eqs. (63)–(67)): every `(L + 1)`-layer standard-form embedding
quantum kernel equals the 3D real-trigonometric ETK `⟨T(x) | C_T | T(x')⟩` with PSD core `C_T`. -/
theorem standardFormKernel_eq_etkValue_coreCT {L n : ℕ} {X : Type*}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (φ : Fin (L + 1) → Fin n → X → ℝ) (ψ₀ : QubitState n → ℂ) (x x' : X) :
    standardFormKernel W φ ψ₀ x x' =
      etkValue (coreCT W ψ₀) (standardFormTrigFeature φ) x x' := by
  let θ : Fin ((L + 1) * n) → X → ℝ := fun p z =>
    let jk := (finProdFinEquiv (m := L + 1) (n := n)).symm p
    φ jk.1 jk.2 z
  have hs_eq : ∀ (z : X) (f : UniformIdx ((L + 1) * n) 2),
      allLayerDiag φ z ((wireSiteEquiv L n).symm f) = ∏ p : Fin ((L + 1) * n), rzPhase (θ p z) (f p) := by
    intro z f
    unfold allLayerDiag layerDiag θ
    rw [← Equiv.prod_comp (finProdFinEquiv (m := L + 1) (n := n))]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
    simp only [wireSiteEquiv, Equiv.coe_fn_symm_mk]
    rw [(finProdFinEquiv (m := L + 1) (n := n)).symm_apply_apply (j, k)]
  have hker : standardFormKernel W φ ψ₀ x x' =
      ipCore (siteCoreA W ψ₀) (fun f => ∏ p, rzPhase (θ p x) (f p))
        (fun f => ∏ p, rzPhase (θ p x') (f p)) *
      (starRingEnd ℂ) (ipCore (siteCoreA W ψ₀) (fun f => ∏ p, rzPhase (θ p x) (f p))
        (fun f => ∏ p, rzPhase (θ p x') (f p))) := by
    unfold standardFormKernel
    rw [← Complex.mul_conj, (standardForm_overlap_eq_choi_trace W φ ψ₀ x x').2]
    have hreidx :
        ipCore (choiCoreA W ψ₀) (allLayerDiag φ x) (allLayerDiag φ x') =
        ipCore (siteCoreA W ψ₀) (fun f => ∏ p, rzPhase (θ p x) (f p))
          (fun f => ∏ p, rzPhase (θ p x') (f p)) := by
      unfold ipCore siteCoreA
      rw [← Equiv.sum_comp (wireSiteEquiv L n).symm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp (wireSiteEquiv L n).symm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.submatrix_apply, hs_eq]
    rw [hreidx]
  rw [hker]
  have hA_herm : (siteCoreA W ψ₀).IsHermitian :=
    ((choiCoreA_posSemidef W ψ₀).submatrix (wireSiteEquiv L n).symm).isHermitian
  exact ipCore_vertical_trig_general (siteCoreA W ψ₀) hA_herm θ x x'

private lemma isometryP_eq_pauli012 (q : Fin 4) (r : Fin 3) :
    isometryP q r = (Real.sqrt 2 : ℂ)⁻¹ *
      pauli012 r ((finProdFinEquiv (m := 2) (n := 2)).symm q).2
        ((finProdFinEquiv (m := 2) (n := 2)).symm q).1 := by
  have hq0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by decide
  have hq1 : (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := by decide
  have hq2 : (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := by decide
  have hq3 : (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by decide
  fin_cases q <;> fin_cases r <;> simp [hq0, hq1, hq2, hq3, isometryP, pauli012]

private lemma pauli012_isHermitian (r : Fin 3) : (pauli012 r).IsHermitian := by
  ext a b
  fin_cases r <;> fin_cases a <;> fin_cases b <;>
    simp [pauli012, Matrix.conjTranspose_apply]

private lemma pauliString_isHermitian {N : ℕ} (r : UniformIdx N 3) :
    (pauliString r).IsHermitian := by
  ext b a
  simp only [Matrix.conjTranspose_apply, pauliString, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (b k) (a k)) (pauli012_isHermitian (r k)).eq

private lemma coreCT_pauliTransfer_general (N : ℕ)
    (A : Matrix (UniformIdx N 2) (UniformIdx N 2) ℂ) (r s : UniformIdx N 3) :
    (((4 : ℂ) ^ N) • ((isometryPN N)ᴴ * verticalCoreC A * isometryPN N)) r s =
      (2 : ℂ) ^ N * Matrix.trace (pauliString r * A * pauliString s * A) := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hP : ∀ (i : UniformIdx N 4) (t : UniformIdx N 3),
      isometryPN N i t =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ N *
          pauliString t (splitDoubleIdx N 2 i).2 (splitDoubleIdx N 2 i).1 := by
    intro i t
    unfold isometryPN pauliString splitDoubleIdx
    simp_rw [isometryP_eq_pauli012]
    rw [Finset.prod_mul_distrib]
    simp
  have hscale : (4 : ℂ) ^ N * (star (((Real.sqrt 2 : ℂ)⁻¹) ^ N) * ((Real.sqrt 2 : ℂ)⁻¹) ^ N) =
      (2 : ℂ) ^ N := by
    have hconj : star (((Real.sqrt 2 : ℂ)⁻¹) ^ N) = ((Real.sqrt 2 : ℂ)⁻¹) ^ N := by
      rw [Complex.star_def, map_pow, map_inv₀, Complex.conj_ofReal]
    rw [hconj, ← mul_pow, ← mul_pow, ← sq, inv_sqrt_two_pow_two]
    have h42 : (4 : ℂ) * (2 : ℂ)⁻¹ = 2 := by norm_num
    rw [h42]
  have hsum :
      (∑ j : UniformIdx N 4, (∑ i : UniformIdx N 4,
        star (isometryPN N i r) * verticalCoreC A i j) * isometryPN N j s) =
      (star (((Real.sqrt 2 : ℂ)⁻¹) ^ N) * ((Real.sqrt 2 : ℂ)⁻¹) ^ N) *
        Matrix.trace (pauliString r * A * pauliString s * A) := by
    simp_rw [hP, Finset.sum_mul]
    rw [← Equiv.sum_comp (splitDoubleIdx N 2).symm]
    trans ∑ cd : UniformIdx N 2 × UniformIdx N 2, ∑ ab : UniformIdx N 2 × UniformIdx N 2,
        (starRingEnd ℂ) (((Real.sqrt 2 : ℂ)⁻¹) ^ N) * (starRingEnd ℂ) (pauliString r ab.2 ab.1) *
          (A cd.1 ab.1 * A ab.2 cd.2) * (((Real.sqrt 2 : ℂ)⁻¹) ^ N * pauliString s cd.2 cd.1)
    · refine Finset.sum_congr rfl fun cd _ => ?_
      rw [← Equiv.sum_comp (splitDoubleIdx N 2).symm]
      refine Finset.sum_congr rfl fun ab _ => ?_
      simp only [verticalCoreC, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Matrix.kroneckerMap_apply, Matrix.transpose_apply, Complex.star_def, map_mul]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hpull :
          (∑ c : UniformIdx N 2, ∑ d : UniformIdx N 2, ∑ a : UniformIdx N 2, ∑ b : UniformIdx N 2,
            (starRingEnd ℂ) (((Real.sqrt 2 : ℂ)⁻¹) ^ N) * (starRingEnd ℂ) (pauliString r b a) *
              (A c a * A b d) * (((Real.sqrt 2 : ℂ)⁻¹) ^ N * pauliString s d c)) =
          ((starRingEnd ℂ) (((Real.sqrt 2 : ℂ)⁻¹) ^ N) * ((Real.sqrt 2 : ℂ)⁻¹) ^ N) *
            ∑ a : UniformIdx N 2, ∑ c : UniformIdx N 2, ∑ d : UniformIdx N 2, ∑ b : UniformIdx N 2,
              pauliString r a b * A b d * pauliString s d c * A c a := by
        rw [Finset.mul_sum]
        conv_rhs =>
          arg 2; ext a; rw [Finset.mul_sum]
          arg 2; ext c; rw [Finset.mul_sum]
          arg 2; ext d; rw [Finset.mul_sum]
        trans ∑ a : UniformIdx N 2, ∑ c : UniformIdx N 2, ∑ d : UniformIdx N 2, ∑ b : UniformIdx N 2,
            (starRingEnd ℂ) (((Real.sqrt 2 : ℂ)⁻¹) ^ N) * (starRingEnd ℂ) (pauliString r b a) *
              (A c a * A b d) * (((Real.sqrt 2 : ℂ)⁻¹) ^ N * pauliString s d c)
        · conv_lhs =>
            arg 2; ext c
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
          have hPr : (starRingEnd ℂ) (pauliString r b a) = pauliString r a b := by
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using
              congrArg (fun M : Matrix _ _ ℂ => M a b) (pauliString_isHermitian r).eq
          rw [hPr]
          ring
      rw [hpull]
      congr 1
      have htr : Matrix.trace (pauliString r * A * pauliString s * A) =
          ∑ a : UniformIdx N 2, ∑ c : UniformIdx N 2, ∑ d : UniformIdx N 2, ∑ b : UniformIdx N 2,
            pauliString r a b * A b d * pauliString s d c * A c a := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      exact htr.symm
  rw [hsum, ← mul_assoc, hscale]

/-- Exact truncated rescaled Pauli transfer matrix identity (Section IV.B, Eq. (68)):
`(C_T)_{r, s} = 2^N · Tr(P_r A P_s A)`. -/
theorem coreCT_eq_pauliTransfer {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) (r s : UniformIdx ((L + 1) * n) 3) :
    coreCT W ψ₀ r s =
      (2 : ℂ) ^ ((L + 1) * n) *
        Matrix.trace (pauliString r * siteCoreA W ψ₀ * pauliString s * siteCoreA W ψ₀) :=
  coreCT_pauliTransfer_general ((L + 1) * n) (siteCoreA W ψ₀) r s

private lemma pauliTransfer_symm (N : ℕ)
    (A : Matrix (UniformIdx N 2) (UniformIdx N 2) ℂ) (r s : UniformIdx N 3) :
    Matrix.trace (pauliString r * A * pauliString s * A) =
      Matrix.trace (pauliString s * A * pauliString r * A) := by
  rw [Matrix.mul_assoc (pauliString r * A),
    Matrix.trace_mul_comm (pauliString r * A)]
  simp only [Matrix.mul_assoc]

/-- `C_T` is symmetric and real-valued (Section IV.B, p. 12). -/
theorem coreCT_real_symmetric {L n : ℕ}
    (W : Fin (L + 1) → Matrix (QubitState n) (QubitState n) ℂ)
    (ψ₀ : QubitState n → ℂ) (r s : UniformIdx ((L + 1) * n) 3) :
    coreCT W ψ₀ r s = coreCT W ψ₀ s r ∧ (coreCT W ψ₀ r s).im = 0 := by
  have hsym : coreCT W ψ₀ r s = coreCT W ψ₀ s r := by
    rw [coreCT_eq_pauliTransfer, coreCT_eq_pauliTransfer, pauliTransfer_symm]
  refine ⟨hsym, ?_⟩
  have hherm : star (coreCT W ψ₀ r s) = coreCT W ψ₀ s r := by
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix _ _ ℂ => M s r) (coreCT_posSemidef W ψ₀).isHermitian.eq
  have hconj : (starRingEnd ℂ) (coreCT W ψ₀ r s) = coreCT W ψ₀ r s :=
    hherm.trans hsym.symm
  exact Complex.conj_eq_iff_im.mp hconj

/-- Single-qubit Pauli-X, Pauli-Y, Pauli-Z, and Appendix C basis-rotation gate `F`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
noncomputable def gateF : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; Complex.I, -Complex.I]

/-- Single-qubit `Z`- and `Y`-rotation gates `R_Z(θ) = exp(-i θ Z / 2)` and
`R_Y(θ) = exp(-i θ Y / 2)`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * (θ : ℂ) / 2), 0; 0, Complex.exp (Complex.I * (θ : ℂ) / 2)]

noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Corrected Appendix C item 3 basis-rotation identities:
`F` is unitary, `Y = F Z Fᴴ`, and `R_Y(θ) = F R_Z(θ) Fᴴ` (reducing `R_Z R_Y R_Z` Euler gates to
alternating `R_Z` rotations and fixed unitaries). -/
theorem appendixC_rotY_from_rotZ (θ : ℝ) :
    gateFᴴ * gateF = 1 ∧
      pauliY = gateF * pauliZ * gateFᴴ ∧
      rotY θ = gateF * rotZ θ * gateFᴴ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gateF, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [inv_sqrt_two_sq] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gateF, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two] <;>
      ring_nf <;> simp only [inv_pow, inv_sqrt_two_sq] <;> ring
  · have hpos : Complex.exp (Complex.I * (θ : ℂ) / 2) =
        Complex.cos ((θ : ℂ) / 2) + Complex.I * Complex.sin ((θ : ℂ) / 2) := by
      have h1 : Complex.I * (θ : ℂ) / 2 = ((θ : ℂ) / 2) * Complex.I := by ring
      rw [h1, Complex.exp_mul_I]
      ring
    have hneg : Complex.exp (-Complex.I * (θ : ℂ) / 2) =
        Complex.cos ((θ : ℂ) / 2) - Complex.I * Complex.sin ((θ : ℂ) / 2) := by
      have h1 : -Complex.I * (θ : ℂ) / 2 = (-((θ : ℂ) / 2)) * Complex.I := by ring
      rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have hrotZ : rotZ θ = !![Complex.cos ((θ : ℂ) / 2) - Complex.I * Complex.sin ((θ : ℂ) / 2), 0;
        0, Complex.cos ((θ : ℂ) / 2) + Complex.I * Complex.sin ((θ : ℂ) / 2)] := by
      unfold rotZ
      rw [hpos, hneg]
    rw [hrotZ]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [gateF, rotY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring_nf; simp only [inv_pow, inv_sqrt_two_sq]; ring
    · simp [gateF, rotY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring_nf; simp only [inv_pow, inv_sqrt_two_sq, Complex.I_sq]; ring
    · simp [gateF, rotY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring_nf; simp only [inv_pow, inv_sqrt_two_sq, Complex.I_sq]; ring
    · simp [gateF, rotY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring_nf; simp only [inv_pow, inv_sqrt_two_sq, Complex.I_sq]; ring

/-! ### Part 4: Section VI.A Single-Layer Exact Fourier/Mercer Spectrum & Concentration Bounds -/

/-- Frequency value associated to a trit `t ∈ {0, 1, 2}`: `0 ↦ 0, 1 ↦ 1, 2 ↦ -1`
(Section VI.A, Eq. (85)). -/
def freqVal : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Frequency difference `a - b ∈ {-1, 0, 1}` encoded as a trit in `Fin 3` matching
`e^{-i ω·(x - x')}` (Section VI.A, Eq. (85)). -/
def bitPairFreq (a b : Fin 2) : Fin 3 :=
  if a = b then 0 else if a = 0 then 2 else 1

/-- Site-wise frequency trit vector `ω(a, b)` for bitstrings `a, b ∈ {0, 1}^n`. -/
def bitstringFreq {n : ℕ} (a b : QubitState n) : UniformIdx n 3 :=
  fun k => bitPairFreq (a k) (b k)

/-- Flip `1 ↔ 2` in a frequency trit vector (`ω ↦ -ω`). -/
def flipFreq {n : ℕ} (ω : UniformIdx n 3) : UniformIdx n 3 :=
  fun k => if ω k = 0 then 0 else if ω k = 1 then 2 else 1

/-- Exact Mercer/Fourier eigenvalue `C̃_{ω,ω} = ∑_{b - a = ω} |ψ_a|² |ψ_b|²` of the single-layer
quantum kernel `U(x) = S(x) W` with `|ψ⟩ = W |0⟩` (Section VI.A, Eq. (86)). -/
def singleLayerEig {n : ℕ} (ψ : QubitState n → ℂ) (ω : UniformIdx n 3) : ℝ :=
  ∑ a : QubitState n, ∑ b : QubitState n,
    if bitstringFreq a b = ω then Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0

/-- Exact Fourier/Mercer expansion of the single-layer quantum kernel `U(x) = S(x) W` with
`φ_k(x) = x_k` and `|ψ⟩ = W |ψ₀⟩` (Section VI.A, Eqs. (84)–(86)). -/
theorem singleLayer_mercer_expansion {n : ℕ}
    (W : Matrix (QubitState n) (QubitState n) ℂ) (ψ₀ : QubitState n → ℂ)
    (x x' : Fin n → ℝ) :
    let ψ := W *ᵥ ψ₀
    standardFormKernel (L := 0) (fun _ => W) (fun _ k z => z k) ψ₀ x x' =
      ∑ ω : UniformIdx n 3,
        (singleLayerEig ψ ω : ℂ) *
          Complex.exp (-Complex.I * ∑ k : Fin n, ((freqVal (ω k) : ℝ) : ℂ) * (x k - x' k)) := by
  intro ψ
  have hov :
      dotProduct (star (standardFormCircuit (L := 0) (fun _ => W) (fun _ k z => z k) x *ᵥ ψ₀))
        (standardFormCircuit (L := 0) (fun _ => W) (fun _ k z => z k) x' *ᵥ ψ₀) =
      ∑ a : QubitState n,
        (Complex.normSq (ψ a) : ℂ) *
          ∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k)) * rzPhase (x' k) (a k) := by
    have hcirc : ∀ z : Fin n → ℝ,
        standardFormCircuit (L := 0) (fun _ => W) (fun _ k y => y k) z *ᵥ ψ₀ =
          fun a => (∏ k : Fin n, rzPhase (z k) (a k)) * ψ a := by
      intro z
      ext a
      simp only [standardFormCircuit, standardFormPrefix, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      rfl
    rw [hcirc x, hcirc x']
    unfold dotProduct
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.star_apply, Complex.star_def, map_mul, map_prod]
    have hnorm : (starRingEnd ℂ) (ψ a) * ψ a = (Complex.normSq (ψ a) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj (ψ a)
    calc
      (∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k))) * (starRingEnd ℂ) (ψ a) *
          ((∏ k : Fin n, rzPhase (x' k) (a k)) * ψ a)
        = ((starRingEnd ℂ) (ψ a) * ψ a) *
            ((∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k))) *
              (∏ k : Fin n, rzPhase (x' k) (a k))) := by ring
      _ = (Complex.normSq (ψ a) : ℂ) *
            ∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k)) * rzPhase (x' k) (a k) := by
            rw [hnorm, ← Finset.prod_mul_distrib]
  have hbit : ∀ (a b : Fin 2) (u v : ℝ),
      ((starRingEnd ℂ) (rzPhase u a) * rzPhase v a) *
        ((starRingEnd ℂ) ((starRingEnd ℂ) (rzPhase u b)) * (starRingEnd ℂ) (rzPhase v b)) =
      Complex.exp (-Complex.I * ((freqVal (bitPairFreq a b) : ℝ) : ℂ) * (u - v)) := by
    intro a b u v
    have hstar_exp : ∀ z : ℂ, (starRingEnd ℂ) (Complex.exp z) = Complex.exp ((starRingEnd ℂ) z) :=
      fun z => (Complex.exp_conj z).symm
    fin_cases a <;> fin_cases b <;>
      simp [rzPhase, bitPairFreq, freqVal, hstar_exp, ← Complex.exp_add] <;>
      (try rw [← Complex.exp_zero]) <;>
      congr 1 <;>
      simp [map_ofNat] <;>
      ring
  unfold standardFormKernel
  rw [← Complex.mul_conj, hov, map_sum, Finset.sum_mul]
  have hpair :
      (∑ a : QubitState n,
        (Complex.normSq (ψ a) : ℂ) *
          (∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k)) * rzPhase (x' k) (a k)) *
        ∑ b : QubitState n,
          (starRingEnd ℂ) ((Complex.normSq (ψ b) : ℂ) *
            ∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (b k)) * rzPhase (x' k) (b k))) =
      ∑ a : QubitState n, ∑ b : QubitState n,
        ((Complex.normSq (ψ a) * Complex.normSq (ψ b) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ∑ k : Fin n,
            ((freqVal (bitstringFreq a b k) : ℝ) : ℂ) * (x k - x' k)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, Complex.conj_ofReal, map_prod, Complex.ofReal_mul]
    rw [Finset.mul_sum, Complex.exp_sum]
    have hprod :
        (∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k)) * rzPhase (x' k) (a k)) *
        (∏ k : Fin n, (starRingEnd ℂ) ((starRingEnd ℂ) (rzPhase (x k) (b k))) *
          (starRingEnd ℂ) (rzPhase (x' k) (b k))) =
        ∏ k : Fin n, Complex.exp (-Complex.I * (((freqVal (bitstringFreq a b k) : ℝ) : ℂ) * (x k - x' k))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hbit (a k) (b k) (x k) (x' k)]
      congr 1; unfold bitstringFreq; ring
    calc
      ↑(Complex.normSq (ψ a)) *
          (∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k)) * rzPhase (x' k) (a k)) *
          (↑(Complex.normSq (ψ b)) *
            ∏ k : Fin n, (starRingEnd ℂ) ((starRingEnd ℂ) (rzPhase (x k) (b k))) *
              (starRingEnd ℂ) (rzPhase (x' k) (b k)))
        = ↑(Complex.normSq (ψ a)) * ↑(Complex.normSq (ψ b)) *
            ((∏ k : Fin n, (starRingEnd ℂ) (rzPhase (x k) (a k)) * rzPhase (x' k) (a k)) *
              (∏ k : Fin n, (starRingEnd ℂ) ((starRingEnd ℂ) (rzPhase (x k) (b k))) *
                (starRingEnd ℂ) (rzPhase (x' k) (b k)))) := by
            ring
      _ = _ := by rw [hprod]
  rw [hpair]
  have hgroup :
      (∑ ω : UniformIdx n 3,
        (singleLayerEig ψ ω : ℂ) *
          Complex.exp (-Complex.I * ∑ k : Fin n, ((freqVal (ω k) : ℝ) : ℂ) * (x k - x' k))) =
      ∑ a : QubitState n, ∑ b : QubitState n,
        ((Complex.normSq (ψ a) * Complex.normSq (ψ b) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ∑ k : Fin n,
            ((freqVal (bitstringFreq a b k) : ℝ) : ℂ) * (x k - x' k)) := by
    simp only [singleLayerEig, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hite : ∀ ω : UniformIdx n 3,
        ((if bitstringFreq a b = ω then Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ∑ k : Fin n, ((freqVal (ω k) : ℝ) : ℂ) * (x k - x' k)) =
        if bitstringFreq a b = ω then
          ((Complex.normSq (ψ a) * Complex.normSq (ψ b) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ∑ k : Fin n, ((freqVal (ω k) : ℝ) : ℂ) * (x k - x' k))
        else 0 := by
      intro ω; split_ifs <;> simp
    simp_rw [hite]
    simp
  exact hgroup.symm

/-- Basic spectral properties of `singleLayerEig`: nonnegativity, `ω ↔ -ω` symmetry, and
total spectral weight `(∑ |ψ_a|²)²`. -/
theorem singleLayerEig_properties {n : ℕ} (ψ : QubitState n → ℂ) (ω : UniformIdx n 3) :
    0 ≤ singleLayerEig ψ ω ∧
      singleLayerEig ψ (flipFreq ω) = singleLayerEig ψ ω ∧
      (∑ ω' : UniformIdx n 3, singleLayerEig ψ ω') = (∑ a : QubitState n, Complex.normSq (ψ a)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs
    · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · exact le_rfl
  · unfold singleLayerEig
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hflip : bitstringFreq a b = flipFreq ω ↔ bitstringFreq b a = ω := by
      constructor <;> intro h <;> funext k <;>
        have hk := congrFun h k <;>
        simp only [bitstringFreq, flipFreq] at hk ⊢ <;>
        generalize ha : a k = ak at hk ⊢ <;>
        generalize hb : b k = bk at hk ⊢ <;>
        generalize hw : ω k = wk at hk ⊢ <;>
        fin_cases ak <;> fin_cases bk <;> fin_cases wk <;> simp_all [bitPairFreq]
    by_cases h : bitstringFreq b a = ω
    · have h' : bitstringFreq a b = flipFreq ω := hflip.mpr h
      simp [h, h', mul_comm]
    · have h' : bitstringFreq a b ≠ flipFreq ω := fun hc => h (hflip.mp hc)
      simp [h, h']
  · unfold singleLayerEig
    rw [Finset.sum_comm]
    trans ∑ a : QubitState n, ∑ b : QubitState n,
        ∑ ω' : UniformIdx n 3,
          if bitstringFreq a b = ω' then Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

/-- Section VI.A Case A (Uniform pre-encoding state `|ψ_a|² = 1 / 2^n`):
the zero-frequency (largest) eigenvalue decays exponentially as `1 / 2^n`. -/
theorem singleLayerEig_uniform_zero {n : ℕ} (ψ : QubitState n → ℂ)
    (hunif : ∀ a : QubitState n, Complex.normSq (ψ a) = 1 / (2 : ℝ) ^ n) :
    singleLayerEig ψ (fun _ => 0) = 1 / (2 : ℝ) ^ n := by
  unfold singleLayerEig
  have hfreq0 : ∀ a b : QubitState n, bitstringFreq a b = (fun _ => 0) ↔ a = b := by
    intro a b
    constructor
    · intro h; funext k
      have hk := congrFun h k
      simp only [bitstringFreq, bitPairFreq] at hk
      by_contra hne
      have : (if a k = b k then (0 : Fin 3) else if a k = 0 then 2 else 1) ≠ 0 := by
        split_ifs <;> simp_all
      exact this hk
    · intro h; subst h; funext k; simp [bitstringFreq, bitPairFreq]
  have h1 :
      (∑ a : QubitState n, ∑ b : QubitState n,
        if bitstringFreq a b = (fun _ => 0) then Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0) =
      ∑ a : QubitState n, (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [hfreq0 a, hunif]
    simp
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hpos]

/-- Section VI.A Case B (`(s, ε)`-concentrated pre-encoding state):
if `∑_{a ∈ S} |ψ_a|² ≥ 1 - ε` with `|S| = s`, then:
(1) at most `s²` eigenvalues capture at least `(1 - ε)²` of total spectral weight
    (i.e. `(s², 1 - (1 - ε)²)`, p. 17), and
(2) for `0 < s` and `0 ≤ 1 - ε`, the zero-frequency eigenvalue satisfies `C̃_{0,0} ≥ (1 - ε)² / s`. -/
theorem singleLayerEig_concentrated {n : ℕ} (ψ : QubitState n → ℂ)
    (S : Finset (QubitState n)) (ε : ℝ)
    (hconc : 1 - ε ≤ ∑ a ∈ S, Complex.normSq (ψ a)) :
    (∃ Ω : Finset (UniformIdx n 3),
      Ω.card ≤ S.card ^ 2 ∧
      (0 ≤ 1 - ε → (1 - ε) ^ 2 ≤ ∑ ω ∈ Ω, singleLayerEig ψ ω)) ∧
    (0 < S.card → 0 ≤ 1 - ε →
      (1 - ε) ^ 2 / (S.card : ℝ) ≤ singleLayerEig ψ (fun _ => 0)) := by
  refine ⟨?_, ?_⟩
  · let Ω : Finset (UniformIdx n 3) :=
      (S ×ˢ S).image (fun ab => bitstringFreq ab.1 ab.2)
    refine ⟨Ω, ?_, ?_⟩
    · calc
        Ω.card ≤ (S ×ˢ S).card := Finset.card_image_le
        _ = S.card * S.card := Finset.card_product S S
        _ = S.card ^ 2 := (sq S.card).symm
    · intro h1ε
      have hsq : (1 - ε) ^ 2 ≤ (∑ a ∈ S, Complex.normSq (ψ a)) ^ 2 :=
        pow_le_pow_left₀ h1ε hconc 2
      have hge : (∑ a ∈ S, Complex.normSq (ψ a)) ^ 2 ≤ ∑ ω ∈ Ω, singleLayerEig ψ ω := by
        have hsum_all :
            (∑ ω ∈ Ω, singleLayerEig ψ ω) =
            ∑ a : QubitState n, ∑ b : QubitState n,
              if bitstringFreq a b ∈ Ω then Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0 := by
          unfold singleLayerEig
          rw [Finset.sum_comm]
          trans ∑ a : QubitState n, ∑ b : QubitState n, ∑ ω ∈ Ω,
              if bitstringFreq a b = ω then Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp [Finset.sum_ite_eq]
        rw [hsum_all, sq, Finset.sum_mul]
        calc
          ∑ a ∈ S, Complex.normSq (ψ a) * ∑ b ∈ S, Complex.normSq (ψ b)
            = ∑ a ∈ S, ∑ b ∈ S, Complex.normSq (ψ a) * Complex.normSq (ψ b) := by
                refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
          _ ≤ ∑ a ∈ S, ∑ b : QubitState n,
                if bitstringFreq a b ∈ Ω then Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0 := by
                refine Finset.sum_le_sum fun a ha => ?_
                calc
                  ∑ b ∈ S, Complex.normSq (ψ a) * Complex.normSq (ψ b)
                    = ∑ b ∈ S, if bitstringFreq a b ∈ Ω then
                        Complex.normSq (ψ a) * Complex.normSq (ψ b) else 0 := by
                      refine Finset.sum_congr rfl fun b hb => ?_
                      have hmem : bitstringFreq a b ∈ Ω :=
                        Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
                      simp [hmem]
                  _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun b => by
                      split_ifs
                      · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
                      · exact le_rfl
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun a =>
                Finset.sum_nonneg fun b _ => by
                  split_ifs
                  · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
                  · exact le_rfl
      exact le_trans hsq hge
  · intro hs h1ε
    have hdiag : singleLayerEig ψ (fun _ => 0) =
        ∑ a : QubitState n, (Complex.normSq (ψ a)) ^ 2 := by
      unfold singleLayerEig
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfreq0 : ∀ b : QubitState n, bitstringFreq a b = (fun _ => 0) ↔ a = b := by
        intro b; constructor
        · intro h; funext k; have hk := congrFun h k
          simp only [bitstringFreq, bitPairFreq] at hk
          by_contra hne
          have : (if a k = b k then (0 : Fin 3) else if a k = 0 then 2 else 1) ≠ 0 := by
            split_ifs <;> simp_all
          exact this hk
        · intro h; subst h; funext k; simp [bitstringFreq, bitPairFreq]
      simp_rw [hfreq0]
      simp [sq]
    rw [hdiag]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun a => Complex.normSq (ψ a))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub : ∑ a ∈ S, (Complex.normSq (ψ a)) ^ 2 ≤
        ∑ a : QubitState n, (Complex.normSq (ψ a)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun a => sq_nonneg _
    have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hs
    rw [div_le_iff₀ hs_pos]
    calc
      (1 - ε) ^ 2 ≤ (∑ a ∈ S, Complex.normSq (ψ a)) ^ 2 := pow_le_pow_left₀ h1ε hconc 2
      _ ≤ (S.card : ℝ) * ∑ a ∈ S, (Complex.normSq (ψ a)) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * ∑ a : QubitState n, (Complex.normSq (ψ a)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (le_of_lt hs_pos)
      _ = (∑ a : QubitState n, (Complex.normSq (ψ a)) ^ 2) * (S.card : ℝ) := mul_comm _ _

/-! ### Part 5: Explicit `N`-Site MPO Contraction, `O(d² χ² N)` Complexity, and Locally Purified MPO -/

/-- An `N`-site Matrix Product Operator (MPO) with uniform physical dimension `d`
and open boundary conditions `bondDim 0 = 1`, `bondDim (Fin.last N) = 1` (Section III.C, Eq. (33)). -/
structure MPO (N d : ℕ) where
  bondDim : Fin (N + 1) → ℕ
  leftBoundary : bondDim 0 = 1
  rightBoundary : bondDim (Fin.last N) = 1
  site : ∀ k : Fin N, Fin (bondDim k.castSucc) → Fin (bondDim k.succ) → Matrix (Fin d) (Fin d) ℂ

/-- Prefix left-to-right bond vector for a fixed multi-index pair `(i, j)` up to site `m ≤ N`. -/
def mpoPrefixBondVec {N d : ℕ} (W : MPO N d) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (Fin m → Fin d) → (Fin m → Fin d) →
      Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) → ℂ
  | 0, _, _, _, _ => 1
  | m + 1, hm, i, j, β =>
      ∑ α : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
        mpoPrefixBondVec W m (Nat.le_of_succ_le hm) (Fin.init i) (Fin.init j) α *
          W.site ⟨m, hm⟩ α β (i (Fin.last m)) (j (Fin.last m))

/-- Dense `d^N × d^N` core matrix represented by an `N`-site MPO `W`. -/
def mpoToCore {N d : ℕ} (W : MPO N d) :
    Matrix (UniformIdx N d) (UniformIdx N d) ℂ :=
  fun i j => mpoPrefixBondVec W N le_rfl i j ⟨0, by rw [← Fin.last, W.rightBoundary]; omega⟩

/-- Local `d × d` outer-product overlap matrix `M_k(a, b) = conj(F_k(x)_a) * F_k(x')_b`. -/
def localOverlapMatrix {N d : ℕ} {X : Type*}
    (F : ∀ _k : Fin N, X → Fin d → ℂ) (k : Fin N) (x x' : X) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => (starRingEnd ℂ) (F k x a) * F k x' b

/-- Site transfer matrix `E_k(α, β) = ∑_{a,b} W[k]_{α,β,a,b} * M_k(a, b)`. -/
def mpoSiteTransfer {N d : ℕ} (W : MPO N d) (k : Fin N)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (W.bondDim k.castSucc)) (Fin (W.bondDim k.succ)) ℂ :=
  fun α β => ∑ a : Fin d, ∑ b : Fin d, W.site k α β a b * M a b

/-- Sequential left-to-right bond vector update `v_0 = (1)`, `v_{m+1} = v_m · E_m`. -/
def mpoContractPrefix {N d : ℕ} {X : Type*} (W : MPO N d)
    (F : ∀ _k : Fin N, X → Fin d → ℂ) (x x' : X) :
    ∀ (m : ℕ) (hm : m ≤ N), Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) → ℂ
  | 0, _, _ => 1
  | m + 1, hm, β =>
      ∑ α : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
        mpoContractPrefix W F x x' m (Nat.le_of_succ_le hm) α *
          mpoSiteTransfer W ⟨m, hm⟩ (localOverlapMatrix F ⟨m, hm⟩ x x') α β

/-- Explicit sequential left-to-right transfer-matrix MPO contraction algorithm (Section III.C, Eq. (33)). -/
def mpoContract {N d : ℕ} {X : Type*} (W : MPO N d)
    (F : ∀ _k : Fin N, X → Fin d → ℂ) (x x' : X) : ℂ :=
  mpoContractPrefix W F x x' N le_rfl ⟨0, by rw [← Fin.last, W.rightBoundary]; omega⟩

private lemma mpoContractPrefix_eq_sum {N d : ℕ} {X : Type*} (W : MPO N d)
    (F : ∀ _k : Fin N, X → Fin d → ℂ) (x x' : X) :
    ∀ (m : ℕ) (hm : m ≤ N) (β : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      mpoContractPrefix W F x x' m hm β =
        ∑ i : Fin m → Fin d, ∑ j : Fin m → Fin d,
          (∏ k : Fin m, (starRingEnd ℂ) (F (Fin.castLE hm k) x (i k)) *
            F (Fin.castLE hm k) x' (j k)) *
            mpoPrefixBondVec W m hm i j β
  | 0, _, β => by
      simp [mpoContractPrefix, mpoPrefixBondVec]
  | m + 1, hm, β => by
      have hm' : m ≤ N := Nat.le_of_succ_le hm
      let eSplit := finSnocEquiv m (Fin d)
      rw [← Equiv.sum_comp eSplit.symm]
      simp_rw [← Equiv.sum_comp eSplit.symm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ (i₀ j₀ : Fin m → Fin d) (a b : Fin d),
          (∏ k : Fin (m + 1),
            (starRingEnd ℂ) (F (Fin.castLE hm k) x (eSplit.symm (i₀, a) k)) *
              F (Fin.castLE hm k) x' (eSplit.symm (j₀, b) k)) *
          mpoPrefixBondVec W (m + 1) hm (eSplit.symm (i₀, a)) (eSplit.symm (j₀, b)) β =
          ∑ α : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩),
            ((∏ k : Fin m,
                (starRingEnd ℂ) (F (Fin.castLE hm' k) x (i₀ k)) *
                  F (Fin.castLE hm' k) x' (j₀ k)) *
              mpoPrefixBondVec W m hm' i₀ j₀ α) *
            (W.site ⟨m, hm⟩ α β a b * localOverlapMatrix F ⟨m, hm⟩ x x' a b) := by
        intro i₀ j₀ a b
        have hinitI : Fin.init (Fin.snoc (α := fun _ => Fin d) i₀ a) = i₀ := by
          funext k; simp [Fin.init, Fin.snoc]
        have hinitJ : Fin.init (Fin.snoc (α := fun _ => Fin d) j₀ b) = j₀ := by
          funext k; simp [Fin.init, Fin.snoc]
        have hlastI : Fin.snoc (α := fun _ => Fin d) i₀ a (Fin.last m) = a := by simp [Fin.snoc]
        have hlastJ : Fin.snoc (α := fun _ => Fin d) j₀ b (Fin.last m) = b := by simp [Fin.snoc]
        have hprod :
            (∏ k : Fin (m + 1),
              (starRingEnd ℂ) (F (Fin.castLE hm k) x (Fin.snoc (α := fun _ => Fin d) i₀ a k)) *
                F (Fin.castLE hm k) x' (Fin.snoc (α := fun _ => Fin d) j₀ b k)) =
            (∏ k : Fin m,
              (starRingEnd ℂ) (F (Fin.castLE hm' k) x (i₀ k)) *
                F (Fin.castLE hm' k) x' (j₀ k)) *
              localOverlapMatrix F ⟨m, hm⟩ x x' a b := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun k _ => ?_
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            rfl
          · rw [hlastI, hlastJ]
            rfl
        simp only [eSplit, finSnocEquiv, Equiv.coe_fn_symm_mk, mpoPrefixBondVec, hinitI, hinitJ,
          hlastI, hlastJ, hprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      simp_rw [hterm]
      unfold mpoContractPrefix mpoSiteTransfer
      simp_rw [mpoContractPrefix_eq_sum W F x x' m hm']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      symm
      calc
        ∑ i₀ : Fin m → Fin d, ∑ a : Fin d, ∑ j₀ : Fin m → Fin d, ∑ b : Fin d,
            ∑ α : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩),
              ((∏ k : Fin m,
                  (starRingEnd ℂ) (F (Fin.castLE hm' k) x (i₀ k)) *
                    F (Fin.castLE hm' k) x' (j₀ k)) *
                mpoPrefixBondVec W m hm' i₀ j₀ α) *
              (W.site ⟨m, hm⟩ α β a b * localOverlapMatrix F ⟨m, hm⟩ x x' a b)
          = ∑ α : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩),
              ∑ i₀ : Fin m → Fin d, ∑ j₀ : Fin m → Fin d, ∑ a : Fin d, ∑ b : Fin d,
                ((∏ k : Fin m,
                    (starRingEnd ℂ) (F (Fin.castLE hm' k) x (i₀ k)) *
                      F (Fin.castLE hm' k) x' (j₀ k)) *
                  mpoPrefixBondVec W m hm' i₀ j₀ α) *
                (W.site ⟨m, hm⟩ α β a b * localOverlapMatrix F ⟨m, hm⟩ x x' a b) := by
            conv_lhs =>
              arg 2; ext i₀
              rw [Finset.sum_comm]
              arg 2; ext j₀
              arg 2; ext a
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext i₀
              arg 2; ext j₀
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext i₀
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = _ := rfl

/-- Exact correctness of the sequential MPO contraction algorithm (Section III.C, Eq. (33)):
`mpoContract W F x x' = etkValue (mpoToCore W) F x x'`. -/
theorem mpoContract_eq_etkValue {N d : ℕ} {X : Type*} (W : MPO N d)
    (F : ∀ _k : Fin N, X → Fin d → ℂ) (x x' : X) :
    mpoContract W F x x' = etkValue (mpoToCore W) F x x' := by
  unfold mpoContract mpoToCore etkValue ipCore etkFeature
  rw [mpoContractPrefix_eq_sum W F x x' N le_rfl]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.castLE_rfl, id_eq, map_prod, Finset.prod_mul_distrib]
  ring

/-- Bond-dimension-1 MPOs represent product cores and recover product kernels
(Section III.C, p. 8). -/
theorem mpoContract_bondDim_one_eq_prod {N d : ℕ} {X : Type*} (W : MPO N d)
    (hχ1 : ∀ r : Fin (N + 1), W.bondDim r = 1)
    (F : ∀ _k : Fin N, X → Fin d → ℂ) (x x' : X) :
    etkValue (mpoToCore W) F x x' =
      ∏ k : Fin N,
        ipCore (W.site k ⟨0, by rw [hχ1]; omega⟩ ⟨0, by rw [hχ1]; omega⟩) (F k x) (F k x') := by
  rw [← mpoContract_eq_etkValue W F x x']
  have hprefix : ∀ (m : ℕ) (hm : m ≤ N) (β : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      mpoContractPrefix W F x x' m hm β =
        ∏ k : Fin m,
          ipCore (W.site (Fin.castLE hm k) ⟨0, by rw [hχ1]; omega⟩ ⟨0, by rw [hχ1]; omega⟩)
            (F (Fin.castLE hm k) x) (F (Fin.castLE hm k) x') := by
    intro m
    induction m with
    | zero => intro hm β; simp [mpoContractPrefix]
    | succ m ih =>
        intro hm β
        have hm' : m ≤ N := Nat.le_of_succ_le hm
        unfold mpoContractPrefix
        have hcard : W.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩ = 1 := hχ1 _
        have hcard' : W.bondDim ⟨m + 1, Nat.lt_succ_of_le hm⟩ = 1 := hχ1 _
        have hβ : β = ⟨0, by omega⟩ := Fin.ext (by have := β.2; omega)
        have hsum :
            (∑ α : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩),
              mpoContractPrefix W F x x' m hm' α *
                mpoSiteTransfer W ⟨m, hm⟩ (localOverlapMatrix F ⟨m, hm⟩ x x') α β) =
            mpoContractPrefix W F x x' m hm' ⟨0, by rw [hχ1]; omega⟩ *
              mpoSiteTransfer W ⟨m, hm⟩ (localOverlapMatrix F ⟨m, hm⟩ x x') ⟨0, by rw [hχ1]; omega⟩ β := by
          let e1 : Fin (W.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩) ≃ Fin 1 := finCongr hcard
          rw [← Equiv.sum_comp e1.symm]
          have h0 : e1.symm 0 = ⟨0, by rw [hχ1]; omega⟩ := Fin.ext rfl
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h0]
        rw [hsum, ih hm', Fin.prod_univ_castSucc]
        congr 1
        rw [hβ]
        have hlast : Fin.castLE hm (Fin.last m) = ⟨m, hm⟩ := Fin.ext rfl
        rw [hlast]
        unfold mpoSiteTransfer localOverlapMatrix ipCore
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  unfold mpoContract
  simpa using hprefix N le_rfl ⟨0, by rw [← Fin.last, W.rightBoundary]; omega⟩

/-- Exact scalar multiplications performed at one MPO site by `mpoContract`:
`d²` (forming `M_k`) + `χ_L * χ_R * d²` (forming `E_k`) + `χ_L * χ_R` (updating `v_k · E_k`). -/
def mpoSiteMultiplications (d χL χR : ℕ) : ℕ :=
  d ^ 2 + χL * χR * d ^ 2 + χL * χR

/-- Exact total scalar multiplications performed by `mpoContract` across all `N` sites. -/
def mpoMultiplications {N d : ℕ} (W : MPO N d) : ℕ :=
  ∑ k : Fin N, mpoSiteMultiplications d (W.bondDim k.castSucc) (W.bondDim k.succ)

/-- Unconditional site-sum multiplication bound for an `N`-site MPO with bond dimensions `≤ χ`. -/
theorem mpoMultiplications_le_exact {N d χ : ℕ} (W : MPO N d)
    (hχ : ∀ r : Fin (N + 1), W.bondDim r ≤ χ) :
    mpoMultiplications W ≤ N * (d ^ 2 + χ ^ 2 * d ^ 2 + χ ^ 2) := by
  unfold mpoMultiplications mpoSiteMultiplications
  calc
    ∑ k : Fin N, (d ^ 2 + W.bondDim k.castSucc * W.bondDim k.succ * d ^ 2 +
        W.bondDim k.castSucc * W.bondDim k.succ)
      ≤ ∑ _k : Fin N, (d ^ 2 + χ ^ 2 * d ^ 2 + χ ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : W.bondDim k.castSucc * W.bondDim k.succ ≤ χ ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (hχ _) (hχ _)
        have h2 : W.bondDim k.castSucc * W.bondDim k.succ * d ^ 2 ≤ χ ^ 2 * d ^ 2 :=
          Nat.mul_le_mul_right _ h1
        omega
    _ = N * (d ^ 2 + χ ^ 2 * d ^ 2 + χ ^ 2) := by simp

/-- Exact `O(d² χ² N)` MPO contraction multiplication bound (Section III.C, Eq. (33)):
for any `N`-site MPO with uniform local dimension `d ≥ 1` and bond dimensions `≤ χ`,
sequential transfer-matrix contraction uses at most `3 * d² * χ² * N` multiplications. -/
theorem mpoMultiplications_le {N d χ : ℕ} (W : MPO N d)
    (hd : 1 ≤ d) (hχ : ∀ r : Fin (N + 1), W.bondDim r ≤ χ) :
    mpoMultiplications W ≤ 3 * d ^ 2 * χ ^ 2 * N := by
  have h1χ : 1 ≤ χ := by
    have := hχ 0
    rw [W.leftBoundary] at this
    exact this
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hχ2 : 1 ≤ χ ^ 2 := by nlinarith
  have hbase := mpoMultiplications_le_exact W hχ
  have hsite : d ^ 2 + χ ^ 2 * d ^ 2 + χ ^ 2 ≤ 3 * d ^ 2 * χ ^ 2 := by nlinarith
  calc
    mpoMultiplications W ≤ N * (d ^ 2 + χ ^ 2 * d ^ 2 + χ ^ 2) := hbase
    _ ≤ N * (3 * d ^ 2 * χ ^ 2) := Nat.mul_le_mul_left N hsite
    _ = 3 * d ^ 2 * χ ^ 2 * N := by ring

/-- Polynomial efficiency of MPO contraction (Section III.C, p. 8):
whenever `χ ≤ C * N^c` (polynomial bond dimension), `mpoMultiplications W ≤ 3 * d² * C² * N^(2c + 1)`. -/
theorem mpoMultiplications_poly_le {N d χ C c : ℕ} (W : MPO N d)
    (hd : 1 ≤ d) (hχ : ∀ r : Fin (N + 1), W.bondDim r ≤ χ) (hpoly : χ ≤ C * N ^ c) :
    mpoMultiplications W ≤ 3 * d ^ 2 * C ^ 2 * N ^ (2 * c + 1) := by
  have hχ2 : χ ^ 2 ≤ C ^ 2 * N ^ (2 * c) := by
    calc
      χ ^ 2 ≤ (C * N ^ c) ^ 2 := Nat.pow_le_pow_left hpoly 2
      _ = C ^ 2 * (N ^ c) ^ 2 := by ring
      _ = C ^ 2 * N ^ (2 * c) := by rw [← pow_mul, Nat.mul_comm c 2]
  calc
    mpoMultiplications W ≤ 3 * d ^ 2 * χ ^ 2 * N := mpoMultiplications_le W hd hχ
    _ ≤ 3 * d ^ 2 * (C ^ 2 * N ^ (2 * c)) * N := by
        exact Nat.mul_le_mul_right N (Nat.mul_le_mul_left (3 * d ^ 2) hχ2)
    _ = 3 * d ^ 2 * C ^ 2 * N ^ (2 * c + 1) := by
        rw [pow_succ]; ring

/-- A Locally Purified MPO (LP-MPO / LPDO, Section III.C Eq. (34)) specifying an operator
`X : (Fin p)^N → (Fin d)^N` with open boundary conditions and purification dimension `p`,
generating the core `C = X * Xᴴ`. -/
structure LocallyPurifiedMPO (N d p : ℕ) where
  bondDim : Fin (N + 1) → ℕ
  leftBoundary : bondDim 0 = 1
  rightBoundary : bondDim (Fin.last N) = 1
  site : ∀ k : Fin N, Fin (bondDim k.castSucc) → Fin (bondDim k.succ) → Fin d → Fin p → ℂ

/-- Prefix bond vector for the purification operator `X` of an LP-MPO. -/
def lpPrefixBondVec {N d p : ℕ} (A : LocallyPurifiedMPO N d p) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (Fin m → Fin d) → (Fin m → Fin p) →
      Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) → ℂ
  | 0, _, _, _, _ => 1
  | m + 1, hm, i, s, α' =>
      ∑ α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
        lpPrefixBondVec A m (Nat.le_of_succ_le hm) (Fin.init i) (Fin.init s) α *
          A.site ⟨m, hm⟩ α α' (i (Fin.last m)) (s (Fin.last m))

/-- The purification operator `X : Matrix (UniformIdx N d) (UniformIdx N p) ℂ` represented by `A`. -/
def lpMPOOperator {N d p : ℕ} (A : LocallyPurifiedMPO N d p) :
    Matrix (UniformIdx N d) (UniformIdx N p) ℂ :=
  fun i s => lpPrefixBondVec A N le_rfl i s ⟨0, by rw [← Fin.last, A.rightBoundary]; omega⟩

/-- The doubled MPO realizing `C = X * Xᴴ` with bond dimensions `A.bondDim r ^ 2`
(Section III.C, Eq. (34)). -/
def lpMPOToMPO {N d p : ℕ} (A : LocallyPurifiedMPO N d p) : MPO N d where
  bondDim := fun r => A.bondDim r * A.bondDim r
  leftBoundary := by simp [A.leftBoundary]
  rightBoundary := by simp [A.rightBoundary]
  site := fun k αβ α'β' a b =>
    let ab := (finProdFinEquiv (m := A.bondDim k.castSucc) (n := A.bondDim k.castSucc)).symm αβ
    let ab' := (finProdFinEquiv (m := A.bondDim k.succ) (n := A.bondDim k.succ)).symm α'β'
    ∑ s : Fin p, A.site k ab.1 ab'.1 a s * (starRingEnd ℂ) (A.site k ab.2 ab'.2 b s)

private lemma lpMPOToMPO_prefix_eq {N d p : ℕ} (A : LocallyPurifiedMPO N d p) :
    ∀ (m : ℕ) (hm : m ≤ N) (i j : Fin m → Fin d)
      (α' β' : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      mpoPrefixBondVec (lpMPOToMPO A) m hm i j (finProdFinEquiv (α', β')) =
        ∑ s : Fin m → Fin p,
          lpPrefixBondVec A m hm i s α' * (starRingEnd ℂ) (lpPrefixBondVec A m hm j s β')
  | 0, _, _, _, _, _ => by
      simp [mpoPrefixBondVec, lpPrefixBondVec]
  | m + 1, hm, i, j, α', β' => by
      have hm' : m ≤ N := Nat.le_of_succ_le hm
      let eSplit := finSnocEquiv m (Fin p)
      change ∑ α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩ * A.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩),
          mpoPrefixBondVec (lpMPOToMPO A) m hm' (Fin.init i) (Fin.init j) α *
            (lpMPOToMPO A).site ⟨m, hm⟩ α (finProdFinEquiv (α', β'))
              (i (Fin.last m)) (j (Fin.last m)) = _
      rw [← Equiv.sum_comp (finProdFinEquiv (m := A.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩)
        (n := A.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩))]
      rw [Fintype.sum_prod_type]
      simp_rw [lpMPOToMPO_prefix_eq A m hm' (Fin.init i) (Fin.init j)]
      simp only [lpMPOToMPO, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      have hsnoc : ∀ (s₀ : Fin m → Fin p) (sLast : Fin p),
          lpPrefixBondVec A (m + 1) hm i (eSplit.symm (s₀, sLast)) α' *
            (starRingEnd ℂ) (lpPrefixBondVec A (m + 1) hm j (eSplit.symm (s₀, sLast)) β') =
          (∑ α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩),
              lpPrefixBondVec A m hm' (Fin.init i) s₀ α *
                A.site ⟨m, hm⟩ α α' (i (Fin.last m)) sLast) *
          (starRingEnd ℂ) (∑ β : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm'⟩),
              lpPrefixBondVec A m hm' (Fin.init j) s₀ β *
                A.site ⟨m, hm⟩ β β' (j (Fin.last m)) sLast) := by
        intro s₀ sLast
        have hi : Fin.init (Fin.snoc (α := fun _ => Fin p) s₀ sLast) = s₀ := by
          funext k; simp [Fin.init, Fin.snoc]
        have hl : Fin.snoc (α := fun _ => Fin p) s₀ sLast (Fin.last m) = sLast := by
          simp [Fin.snoc]
        simp only [eSplit, finSnocEquiv, Equiv.coe_fn_symm_mk, lpPrefixBondVec, hi, hl]
      simp_rw [hsnoc]
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext α
        arg 2; ext β
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext α
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₀ _ => ?_
      conv_lhs =>
        arg 2; ext α
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sLast _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring

/-- Exact identity `mpoToCore (lpMPOToMPO A) = X * Xᴴ` (Section III.C, Eq. (34)). -/
theorem mpoToCore_lpMPOToMPO {N d p : ℕ} (A : LocallyPurifiedMPO N d p) :
    mpoToCore (lpMPOToMPO A) = lpMPOOperator A * (lpMPOOperator A)ᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  unfold mpoToCore lpMPOOperator
  have h0 :
      (⟨0, by rw [← Fin.last, (lpMPOToMPO A).rightBoundary]; omega⟩ :
        Fin ((lpMPOToMPO A).bondDim ⟨N, Nat.lt_succ_self N⟩)) =
      finProdFinEquiv
        (⟨0, by rw [← Fin.last, A.rightBoundary]; omega⟩,
         ⟨0, by rw [← Fin.last, A.rightBoundary]; omega⟩) :=
    Fin.ext (by
      show (0 : ℕ) = _
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.zero_add, Nat.mul_zero])
  rw [h0, lpMPOToMPO_prefix_eq A N le_rfl i j]
  refine Finset.sum_congr rfl fun s _ => ?_
  rfl

/-- A locally purified MPO unconditionally defines a positive semidefinite core matrix
(Section III.C, Eq. (34)). -/
theorem mpoToCore_lpMPOToMPO_posSemidef {N d p : ℕ} (A : LocallyPurifiedMPO N d p) :
    (mpoToCore (lpMPOToMPO A)).PosSemidef := by
  rw [mpoToCore_lpMPOToMPO]
  exact Matrix.posSemidef_self_mul_conjTranspose (lpMPOOperator A)

/-- Every finite Gram matrix of an LP-MPO entangled tensor kernel is positive semidefinite,
and `mpoContract (lpMPOToMPO A)` evaluates it exactly. -/
theorem lpMPO_etk_valid {N d p m : ℕ} {X : Type*} (A : LocallyPurifiedMPO N d p)
    (F : ∀ _k : Fin N, X → Fin d → ℂ) (xs : Fin m → X) :
    Matrix.PosSemidef (fun a b : Fin m =>
      mpoContract (lpMPOToMPO A) F (xs a) (xs b)) := by
  simpa only [mpoContract_eq_etkValue] using
    etkValue_gram_posSemidef (mpoToCore_lpMPOToMPO_posSemidef A) F xs

/-- Bond dimension and multiplication resource bounds for a locally purified MPO:
if `A` has bond dimensions `≤ χ`, then `lpMPOToMPO A` has bond dimensions `≤ χ²` and
contracts in at most `3 * d² * χ⁴ * N` multiplications (for `1 ≤ d`). -/
theorem lpMPO_bondDim_and_mults_le {N d p χ : ℕ} (A : LocallyPurifiedMPO N d p)
    (hd : 1 ≤ d) (hχ : ∀ r : Fin (N + 1), A.bondDim r ≤ χ) :
    (∀ r : Fin (N + 1), (lpMPOToMPO A).bondDim r ≤ χ ^ 2) ∧
      mpoMultiplications (lpMPOToMPO A) ≤ 3 * d ^ 2 * χ ^ 4 * N := by
  have hχ2 : ∀ r : Fin (N + 1), (lpMPOToMPO A).bondDim r ≤ χ ^ 2 := fun r => by
    show A.bondDim r * A.bondDim r ≤ χ ^ 2
    rw [sq]; exact Nat.mul_le_mul (hχ r) (hχ r)
  refine ⟨hχ2, ?_⟩
  have h := mpoMultiplications_le (lpMPOToMPO A) hd hχ2
  calc
    mpoMultiplications (lpMPOToMPO A) ≤ 3 * d ^ 2 * (χ ^ 2) ^ 2 * N := h
    _ = 3 * d ^ 2 * χ ^ 4 * N := by ring

/-! ### Part 6: Disjoint Source Errata Witnesses (`arXiv:2503.20683v3`) -/

/-- Erratum witness 1 (Section IV.B, Eqs. (48)–(49), p. 10):
(a) For even `L = 2`, the paper's even-`L` expressions for `O'` (`(L/2)` pairs `⊗ I`) and `ρ`
    (`1 + 2(L/2 - 1) + 2`) both have `L + 1 = 3 ≠ 2 = L` `n`-qubit wires, incompatible with
    `S(x) = ⨂_{j=1}^L S_j(x)` on `L = 2` wires.
(b) In Eq. (49) for even `L ≥ 4`, the mismatched factor `(I ⊗ W_{2j}) |Φ⟩⟨Φ| (I ⊗ W_{2j+1}†)`
    fails to be Hermitian when `W_{2j} = I` and `W_{2j+1} = X` on 1 qubit. -/
theorem erratum_eq48_49_evenL_mismatch :
    (2 * (2 / 2) + 1 ≠ 2) ∧
    (1 + 2 * (2 / 2 - 1) + 2 ≠ 2) ∧
    ¬ Matrix.IsHermitian
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (Matrix.of fun p q : Fin 2 × Fin 2 => if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXᴴ)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro hH
  have h := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (0, 0) (0, 1)) hH.eq
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, pauliX, Fintype.sum_prod_type] at h

/-- Erratum witness 2 (Appendix C, item 3, p. 23):
for `F = (1/√2) [[1, 1], [i, -i]]`, `Fᴴ Z F = X ≠ Y` (the true identity is `Y = F Z Fᴴ`,
proved in `appendixC_rotY_from_rotZ`). -/
theorem erratum_appendixC_Fdag_Z_F_eq_X_ne_Y :
    gateFᴴ * pauliZ * gateF = pauliX ∧ gateFᴴ * pauliZ * gateF ≠ pauliY := by
  have hX : gateFᴴ * pauliZ * gateF = pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gateF, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two] <;>
      ring_nf <;> simp [inv_sqrt_two_sq] <;> norm_num
  refine ⟨hX, ?_⟩
  rw [hX]
  intro hXY
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hXY
  simp [pauliX, pauliY] at h01
  have him := congrArg Complex.im h01
  norm_num at him

/-- Erratum witness 3 (Appendix A.3, Eqs. (A20)–(A23), pp. 21–22):
with `N = 1`, `γ₀ = 0`, `γ₁ = 1`, setting `C_{h,h} = γ_|α_h|` for `h ∈ {0, 1, 2}` evaluates at
`x = x' = 0` to `2 ≠ 1 = γ₀ + γ₁ cos(0)` (missing factor `1/2` for `j ≥ 1`). -/
theorem erratum_appendixA_shiftInvariant_factor_two :
    (∑ h : Fin 3,
      (if (h.1 : ℤ) - 1 = 0 then (0 : ℝ) else (1 : ℝ)) *
        Real.cos ((((h.1 : ℤ) - 1 : ℤ) : ℝ) * 0)) ≠
      (0 : ℝ) + 1 * Real.cos (1 * 0) := by
  norm_num [Fin.sum_univ_three]

/-- Erratum witness 4 (Appendix B, Eqs. (B13)–(B14), p. 23):
for complex invertible `L = diag(i, 1)`, `C = I`, and `v = (1, 0)`, using `(Lᵀ)⁻¹ C L⁻¹` instead
of `(Lᴴ)⁻¹ C L⁻¹` gives `-1 ≠ 1 = ⟨v | C | v⟩`. -/
theorem erratum_appendixB_complex_transpose_ne_conjTranspose :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, 1]
    let Linv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-Complex.I, 1]
    let v : Fin 2 → ℂ := ![1, 0]
    Linv * L = 1 ∧
      ipCore (Linvᵀ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Linv) (L *ᵥ v) (L *ᵥ v) ≠
        ipCore (1 : Matrix (Fin 2) (Fin 2) ℂ) v v := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  · intro h
    simp [ipCore, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    have hre := congrArg Complex.re h
    norm_num at hre

/-- Erratum witness 5 (Appendix D, Eq. (D1), p. 24):
for `N = 1`, `C = I₄`, and `v = e₀ ∈ ℂ³`, `(1/4) ⟨v | C_T | v⟩ = 1 ≠ 2 = 2¹ ⟨ṽ | Π₃ P_Uᴴ C P_U Π₃ | ṽ⟩`
(stray factor `2^N` in Eq. (D1)). -/
theorem erratum_appendixD_extra_pow_two :
    let v : Fin 3 → ℂ := ![1, 0, 0]
    let CT1 : Matrix (Fin 3) (Fin 3) ℂ :=
      (4 : ℂ) • (isometryPᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * isometryP)
    let PU : Matrix (Fin 4) (Fin 4) ℂ :=
      ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 0, 0, 1; 0, 1, Complex.I, 0; 0, 1, -Complex.I, 0; 1, 0, 0, -1]
    let proj3 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, 1, 0]
    let vtilde : Fin 4 → ℂ := ![1, 0, 0, 0]
    (4 : ℂ)⁻¹ * ipCore CT1 v v ≠
      (2 : ℂ) * ipCore (proj3 * PUᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * PU * proj3) vtilde vtilde := by
  dsimp only
  let PU : Matrix (Fin 4) (Fin 4) ℂ :=
    ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 0, 0, 1; 0, 1, Complex.I, 0; 0, 1, -Complex.I, 0; 1, 0, 0, -1]
  let proj3 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, 1, 0]
  have hL : (4 : ℂ)⁻¹ * ipCore ((4 : ℂ) • (isometryPᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * isometryP))
      ![1, 0, 0] ![1, 0, 0] = 1 := by
    rw [Matrix.mul_one, isometryP_conjTranspose_mul_self]
    simp [ipCore, Matrix.one_apply, Fin.sum_univ_three]
  have hprojH : proj3ᴴ = proj3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj3, Matrix.conjTranspose_apply]
  have hvec : (PU * proj3) *ᵥ ![1, 0, 0, 0] = ![(Real.sqrt 2 : ℂ)⁻¹, 0, 0, (Real.sqrt 2 : ℂ)⁻¹] := by
    ext i
    have hpv : proj3 *ᵥ ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
      ext j; fin_cases j <;> simp [proj3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [← Matrix.mulVec_mulVec, hpv]
    fin_cases i <;> simp [PU, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hR : (2 : ℂ) * ipCore (proj3 * PUᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * PU * proj3)
      ![1, 0, 0, 0] ![1, 0, 0, 0] = 2 := by
    have hM : proj3 * PUᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * PU * proj3 =
        (PU * proj3)ᴴ * 1 * (PU * proj3) := by
      rw [Matrix.conjTranspose_mul, hprojH, Matrix.mul_one, Matrix.mul_assoc]
    rw [hM, ipCore_conjTranspose_mul_mul, hvec]
    simp [ipCore, Matrix.one_apply, Fin.sum_univ_four]
    ring_nf
    simp only [inv_pow, inv_sqrt_two_sq]
    norm_num
  intro h
  rw [hL, hR] at h
  norm_num at h

end QatlibQuantumMachineLearning.Papers.EntTensorKern26
