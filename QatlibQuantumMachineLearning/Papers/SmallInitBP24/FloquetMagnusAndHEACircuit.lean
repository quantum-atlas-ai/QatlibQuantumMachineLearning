module

public import QatlibQuantumMachineLearning.Papers.SmallInitBP24.SmallAngleGradient
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.HermitianEvolutionStability
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Unconditional Floquet–Magnus / Trotter Analysis and Concrete HEA Circuit for `SmallInitBP24`

Upgrades `SmallInitBP24` (Chae-Yeun Park, Minhyeok Kang, Joonsuk Huh,
*Hardware-efficient ansatz without barren plateaus in any depth*, `arXiv:2403.04844v1`) to
completely unconditional first-principles formalization across all claims `c001`–`c004`:

1. **Concrete Matrix Operator Norm (`c003`)**:
   Instantiates `SmallInitBP24.MatrixOpNorm` via Mathlib's Euclidean `L2` operator norm on
   `Matrix I I ℂ`, proving unitary invariance, `‖1‖ = 1`, `‖U‖ = 1` for unitaries, the spectral
   density-matrix trace bound `‖Tr(ρ X)‖ ≤ ‖X‖`, and `‖exp(-i t H) - 1‖ ≤ |t| ‖H‖`, yielding an
   unconditional concrete Lemma A.3 (`≤ 8 ε ‖A‖ ‖O‖`).
2. **Concrete Multi-Qubit HEA Circuit, Graph Connectivity & CZ-Pair Cancellation (`c001`)**:
   Constructs the `N`-qubit Pauli algebra (`X_k`, `Y_k`, `Z_k`), qubit-support locality
   (`SupportedOn`), disjoint-support commutativity, two-qubit `CZ` gates on any finite simple graph
   `G : SimpleGraph (Fin N)` (including concrete 1D chain and 2D grid lattices), the exact
   conjugation identity `CZ_E X_k CZ_E = X_k ∏_{l ∈ N(k)} Z_l` (Eq. A.23), causal-cone support
   bounds `|supp(Λ_k)| = 1 + deg_G(k) ≤ 1 + Δ`, and full even- and odd-depth HEA circuit reduction
   to `2p` commuting local-generator layers (Fig. 1, Sec. II, Appendix A.2).
3. **Exact Calculus Circuit Gradient & Unconditional Lemma A.1 (`c002`)**:
   Derives the exact calculus derivative of the cost function `C(θ)` (using the corrected
   non-overlapping layer split `U = U_A U_B`), proves the exact derivatives of `A(t₁, t₂)` (Eqs.
   A.8–A.9), and discharges Lemma A.1 unconditionally.
4. **Unconditional First- and Second-Order Magnus / Trotter Bounds (Lemma A.2) & End-to-End
   Theorem A.1 / Theorem 1 (`c003`, `c004`)**:
   Proves unconditional ordered-product first-order Trotter (`O(k J² N T²)`) and second-order
   Magnus (`O(k² J³ N T³)` via Strang conjugation) error bounds from first principles, then
   combines them with Lemmas A.1 and A.3 to prove Theorem A.1 and Theorem 1 unconditionally for
   all `N ≥ 1` and all depths `p ≥ 1` (both Pauli-string and local-Hamiltonian observables, plus
   concrete `Y₁` and global `Y₁ Z₂ ⋯ Z_N` benchmarks with `|∂C| ≥ 1/4`).
5. **Disjoint Source Erratum Witness**:
   Formalizes a concrete 1-qubit, 1-layer counterexample witnessing that Eq. (A.4) of
   `arXiv:2403.04844v1` double-counts layer `n` in both `U_A` and `U_B`, making the literal
   identity in Eq. (A.4) false at `θ = π/4`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QatlibQuantumMachineLearning.Papers.SmallInitBP24

open Matrix Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath (Reg ZeroStr HamiltonianEvolution
  hamiltonianEvolution_unitary hamiltonianEvolution_add)
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_unitary_le_one l2_norm_sandwich_le
  l2_norm_one_le)
open Qatlib.Concepts.TrotterFormula.LieStrang (hermitian_evolution_noncommuting_stability_fintype)

/-! ## Section 1: Concrete Matrix Operator Norm & Unconditional Lemma A.3 (`c003`) -/

section ConcreteOpNorm

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Concrete instantiation of `MatrixOpNorm` on `Matrix I I ℂ` via Mathlib's `L2` operator norm
`‖·‖` (`Matrix.Norms.L2Operator`). -/
noncomputable def concreteMatrixOpNorm (I : Type*) [Fintype I] [DecidableEq I] :
    MatrixOpNorm I where
  opNorm := fun X => ‖X‖
  nonneg := norm_nonneg
  add_le := norm_add_le
  neg_eq := norm_neg
  mul_le := norm_mul_le
  conjTranspose_eq := Matrix.l2_opNorm_conjTranspose
  smul_I_eq := fun X => by simp [norm_smul]

/-- The `L2` operator norm of the identity matrix on any nonempty finite index type is `1`. -/
theorem concreteOpNorm_one [Nonempty I] :
    (concreteMatrixOpNorm I).opNorm 1 = 1 := by
  change ‖(1 : Matrix I I ℂ)‖ = 1
  exact CStarRing.norm_one

/-- Every unitary matrix on a nonempty finite index type has `L2` operator norm equal to `1`. -/
theorem concreteOpNorm_unitary [Nonempty I] {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    (concreteMatrixOpNorm I).opNorm U = 1 := by
  change ‖U‖ = 1
  exact CStarRing.norm_of_mem_unitary hU

/-- Exact two-sided unitary invariance of the `L2` operator norm: `‖U * X * V‖ = ‖X‖`. -/
theorem concreteOpNorm_unitary_mul_inv {U V : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (X : Matrix I I ℂ) :
    ‖U * X * V‖ = ‖X‖ := by
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hV1 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  apply le_antisymm
  · exact l2_norm_sandwich_le U X V (l2_norm_unitary_le_one hU) (l2_norm_unitary_le_one hV)
  · have hEq : X = Uᴴ * (U * X * V) * Vᴴ := by
      calc X = 1 * X * 1 := by simp
        _ = (Uᴴ * U) * X * (V * Vᴴ) := by rw [hU1, hV1]
        _ = Uᴴ * (U * X * V) * Vᴴ := by simp [Matrix.mul_assoc]
    conv_lhs => rw [hEq]
    exact l2_norm_sandwich_le Uᴴ (U * X * V) Vᴴ
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact l2_norm_unitary_le_one hU)
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact l2_norm_unitary_le_one hV)

/-- Every diagonal entry of a matrix is bounded in modulus by its `L2` operator norm. -/
theorem norm_diag_le_l2_opNorm (A : Matrix I I ℂ) (i : I) :
    ‖A i i‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ I := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have h := Matrix.l2_opNorm_mulVec A e
  have hcoord := PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ e)) i
  have ha : ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ e)).ofLp i = A i i := by
    simp [e]
  rw [he, mul_one] at h
  simpa only [ha] using hcoord.trans h

/-- Spectral density-matrix trace bound: for any positive semidefinite matrix `ρ` with
`ρ.trace = 1`, `‖(ρ * X).trace‖ ≤ ‖X‖`. -/
theorem concreteOpNorm_trace_density_le {ρ : Matrix I I ℂ}
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (X : Matrix I I ℂ) :
    ‖(ρ * X).trace‖ ≤ (concreteMatrixOpNorm I).opNorm X := by
  change ‖(ρ * X).trace‖ ≤ ‖X‖
  have hH : ρ.IsHermitian := hρ_psd.isHermitian
  let U : Matrix I I ℂ := hH.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup I ℂ := hH.eigenvectorUnitary.prop
  have hspec : ρ = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := hH.spectral_theorem
  have htr_eq : (ρ * X).trace =
      ∑ i : I, (hH.eigenvalues i : ℂ) * (Uᴴ * X * U) i i := by
    conv_lhs => rw [hspec]
    calc (U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * X).trace
        = (U * (diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * X))).trace := by
            simp [Matrix.mul_assoc]
      _ = (diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * X) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * X * U)).trace := by
            simp [Matrix.mul_assoc]
      _ = ∑ i : I, (hH.eigenvalues i : ℂ) * (Uᴴ * X * U) i i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have heig_nonneg : ∀ i : I, 0 ≤ hH.eigenvalues i := hρ_psd.eigenvalues_nonneg
  have hsum_eig : ∑ i : I, hH.eigenvalues i = 1 := by
    have htr_eig : ρ.trace = ∑ i : I, (hH.eigenvalues i : ℂ) := by
      simpa using hH.trace_eq_sum_eigenvalues
    have h1 : ((∑ i : I, hH.eigenvalues i : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← htr_eig, hρ_tr]
    exact_mod_cast h1
  have hU_star : Uᴴ ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUXU : ‖Uᴴ * X * U‖ = ‖X‖ :=
    concreteOpNorm_unitary_mul_inv hU_star hU_mem X
  rw [htr_eq]
  calc ‖∑ i : I, (hH.eigenvalues i : ℂ) * (Uᴴ * X * U) i i‖
      ≤ ∑ i : I, ‖(hH.eigenvalues i : ℂ) * (Uᴴ * X * U) i i‖ := norm_sum_le _ _
    _ = ∑ i : I, hH.eigenvalues i * ‖(Uᴴ * X * U) i i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nonneg i)]
    _ ≤ ∑ i : I, hH.eigenvalues i * ‖X‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hd := (norm_diag_le_l2_opNorm (Uᴴ * X * U) i).trans_eq hUXU
          exact mul_le_mul_of_nonneg_left hd (heig_nonneg i)
    _ = (∑ i : I, hH.eigenvalues i) * ‖X‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖X‖ := by rw [hsum_eig, one_mul]

/-- Unitary conjugation of a density matrix preserves positive semidefiniteness and trace `1`. -/
theorem density_conj_unitary {ρ U : Matrix I I ℂ}
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    (U * ρ * Uᴴ).PosSemidef ∧ (U * ρ * Uᴴ).trace = 1 := by
  refine ⟨hρ_psd.mul_mul_conjTranspose_same U, ?_⟩
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc (U * ρ * Uᴴ).trace
      = (U * (ρ * Uᴴ)).trace := by simp [Matrix.mul_assoc]
    _ = (ρ * Uᴴ * U).trace := Matrix.trace_mul_comm _ _
    _ = (ρ * (Uᴴ * U)).trace := by simp [Matrix.mul_assoc]
    _ = ρ.trace := by rw [hU', Matrix.mul_one]
    _ = 1 := hρ_tr

/-- For any Hermitian matrix `H`, `‖exp(-i t H) - 1‖ ≤ |t| * ‖H‖`. -/
theorem concreteOpNorm_exp_sub_one_le {H : Matrix I I ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ‖HamiltonianEvolution H t - 1‖ ≤ |t| * ‖H‖ := by
  have h0 : (0 : Matrix I I ℂ).IsHermitian := by simp [Matrix.IsHermitian]
  have h := hermitian_evolution_noncommuting_stability_fintype H 0 t hH h0
  simpa [HamiltonianEvolution, smul_zero, NormedSpace.exp_zero, sub_zero] using h

/-- Concrete `L2` commutator norm bound `‖comm X Y‖ ≤ 2 ‖X‖ ‖Y‖`. -/
theorem norm_comm_le (X Y : Matrix I I ℂ) : ‖comm X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ :=
  (concreteMatrixOpNorm I).comm_le X Y

/-- **Unconditional Concrete Lemma A.3 (Eqs. A.18–A.20)**:
Instantiates `lemmaA3_unitary_approx_commutator_error` with `concreteMatrixOpNorm` for any density
matrix `ρ` (`ρ.PosSemidef`, `ρ.trace = 1`) and any unitaries `U₁, U₂, U₁', U₂'` within `L2`
operator norm `ε`. -/
theorem concrete_lemmaA3_unitary_approx_commutator_error [Nonempty I]
    (ρ A O U₁ U₂ U₁' U₂' : Matrix I I ℂ) {ε : ℝ}
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup I ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup I ℂ)
    (hU₁' : U₁' ∈ Matrix.unitaryGroup I ℂ) (hU₂' : U₂' ∈ Matrix.unitaryGroup I ℂ)
    (hε₁ : ‖U₁ - U₁'‖ ≤ ε) (hε₂ : ‖U₂ - U₂'‖ ≤ ε) :
    ‖Complex.I * (U₁ * ρ * U₁ᴴ * comm A (U₂ᴴ * O * U₂)).trace -
      Complex.I * (U₁' * ρ * U₁'ᴴ * comm A (U₂'ᴴ * O * U₂')).trace‖ ≤
      8 * ε * ‖A‖ * ‖O‖ :=
  lemmaA3_unitary_approx_commutator_error (concreteMatrixOpNorm I) ρ A O U₁ U₂ U₁' U₂'
    (concreteOpNorm_trace_density_le hρ_psd hρ_tr)
    (concreteOpNorm_unitary hU₁) (concreteOpNorm_unitary hU₂)
    (concreteOpNorm_unitary hU₁') (concreteOpNorm_unitary hU₂')
    hε₁ hε₂

end ConcreteOpNorm

/-! ## Section 2: Concrete N-Qubit Pauli Algebra, Operator Support, Graph HEA & CZ Cancellation (`c001`) -/

section ConcreteHEA

/-- Flip bit `k` in an `N`-qubit computational basis bitstring. -/
def flipBit {N : ℕ} (k : Fin N) (x : Reg N) : Reg N :=
  Function.update x k (!x k)

@[simp] theorem flipBit_self {N : ℕ} (k : Fin N) (x : Reg N) :
    flipBit k x k = !x k := by simp [flipBit]

theorem flipBit_ne {N : ℕ} {k j : Fin N} (h : j ≠ k) (x : Reg N) :
    flipBit k x j = x j := by simp [flipBit, h]

@[simp] theorem flipBit_flipBit {N : ℕ} (k : Fin N) (x : Reg N) :
    flipBit k (flipBit k x) = x := by
  funext j
  by_cases h : j = k
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem flipBit_comm {N : ℕ} (j k : Fin N) (x : Reg N) :
    flipBit j (flipBit k x) = flipBit k (flipBit j x) := by
  funext i
  by_cases hj : i = j
  · subst hj
    by_cases hk : i = k
    · subst hk; simp [flipBit]
    · simp [flipBit, hk]
  · by_cases hk : i = k
    · subst hk; simp [flipBit, hj]
    · simp [flipBit, hj, hk]

theorem eq_flipBit_iff {N : ℕ} (k : Fin N) (x y : Reg N) :
    x = flipBit k y ↔ y = flipBit k x := by
  constructor <;> intro h <;> simp [h]

/-- Eigenvalue `(-1)^b ∈ {+1, -1} ⊂ ℂ` of `Z` on computational basis bit `b`. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

@[simp] theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

@[simp] theorem star_bitSign (b : Bool) : star (bitSign b) = bitSign b := by
  cases b <;> simp [bitSign]

@[simp] theorem norm_bitSign (b : Bool) : ‖bitSign b‖ = 1 := by
  cases b <;> simp [bitSign]

/-- Single-qubit Pauli `Z_k` on the `N`-qubit register `Reg N`. -/
def pauliZ {N : ℕ} (k : Fin N) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (fun x => bitSign (x k))

/-- Single-qubit Pauli `X_k` on the `N`-qubit register `Reg N`. -/
def pauliX {N : ℕ} (k : Fin N) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.of (fun x y => if x = flipBit k y then 1 else 0)

/-- Single-qubit Pauli `Y_k` on the `N`-qubit register `Reg N`. -/
def pauliY {N : ℕ} (k : Fin N) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.of (fun x y => if x = flipBit k y then Complex.I * bitSign (y k) else 0)

/-- Product `∏_{l ∈ S} Z_l` of Pauli-`Z` operators over a qubit subset `S ⊆ Fin N`. -/
def pauliZProd {N : ℕ} (S : Finset (Fin N)) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (fun x => ∏ l ∈ S, bitSign (x l))

theorem pauliZ_isHermitian {N : ℕ} (k : Fin N) : (pauliZ k).IsHermitian := by
  ext x y
  simp only [pauliZ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

theorem pauliZ_mul_self {N : ℕ} (k : Fin N) : pauliZ k * pauliZ k = 1 := by
  unfold pauliZ
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem pauliZ_mem_unitaryGroup {N : ℕ} (k : Fin N) :
    pauliZ k ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliZ_isHermitian k).eq]
  exact pauliZ_mul_self k

theorem pauliZ_opNorm {N : ℕ} (k : Fin N) : ‖pauliZ k‖ = 1 :=
  concreteOpNorm_unitary (pauliZ_mem_unitaryGroup k)

theorem pauliZProd_isHermitian {N : ℕ} (S : Finset (Fin N)) :
    (pauliZProd S).IsHermitian := by
  ext x y
  simp only [pauliZProd, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte, star_prod]
    exact Finset.prod_congr rfl fun l _ => star_bitSign _
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

theorem pauliZProd_mul_self {N : ℕ} (S : Finset (Fin N)) :
    pauliZProd S * pauliZProd S = 1 := by
  unfold pauliZProd
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply, ← Finset.prod_mul_distrib, bitSign_mul_self,
    Finset.prod_const_one]

theorem pauliZProd_mem_unitaryGroup {N : ℕ} (S : Finset (Fin N)) :
    pauliZProd S ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliZProd_isHermitian S).eq]
  exact pauliZProd_mul_self S

theorem pauliZProd_opNorm {N : ℕ} (S : Finset (Fin N)) : ‖pauliZProd S‖ = 1 :=
  concreteOpNorm_unitary (pauliZProd_mem_unitaryGroup S)

theorem pauliX_isHermitian {N : ℕ} (k : Fin N) : (pauliX k).IsHermitian := by
  ext x y
  simp only [pauliX, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x = flipBit k y
  · have h' : y = flipBit k x := (eq_flipBit_iff k x y).mp h
    rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn), ite_eq_left_iff.mpr (fun hn => absurd h hn),
      star_one]
  · have h' : y ≠ flipBit k x := mt (eq_flipBit_iff k x y).mpr h
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp h'), ite_eq_right_iff.mpr (fun hp => absurd hp h),
      star_zero]

theorem pauliX_mul_self {N : ℕ} (k : Fin N) : pauliX k * pauliX k = 1 := by
  ext x y
  simp only [pauliX, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipBit k x)]
  · simp [eq_flipBit_iff, eq_comm]
  · intro z _ hz
    have : x ≠ flipBit k z := fun h => hz ((eq_flipBit_iff k x z).mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pauliX_mem_unitaryGroup {N : ℕ} (k : Fin N) :
    pauliX k ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliX_isHermitian k).eq]
  exact pauliX_mul_self k

theorem pauliX_opNorm {N : ℕ} (k : Fin N) : ‖pauliX k‖ = 1 :=
  concreteOpNorm_unitary (pauliX_mem_unitaryGroup k)

theorem pauliX_comm_pauliX {N : ℕ} (j k : Fin N) :
    pauliX j * pauliX k = pauliX k * pauliX j := by
  ext x y
  simp only [pauliX, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipBit j x)]
  · rw [Finset.sum_eq_single (flipBit k x)]
    · simp only [flipBit_flipBit, ↓reduceIte, one_mul]
      refine if_congr ?_ rfl rfl
      rw [eq_flipBit_iff k, eq_flipBit_iff j, flipBit_comm]
    · intro z _ hz
      have : x ≠ flipBit k z := fun h => hz ((eq_flipBit_iff k x z).mp h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have : x ≠ flipBit j z := fun h => hz ((eq_flipBit_iff j x z).mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pauliY_isHermitian {N : ℕ} (k : Fin N) : (pauliY k).IsHermitian := by
  ext x y
  simp only [pauliY, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x = flipBit k y
  · have h' : y = flipBit k x := (eq_flipBit_iff k x y).mp h
    rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    rw [star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, star_bitSign]
    subst h
    simp [bitSign_not]
  · have h' : y ≠ flipBit k x := mt (eq_flipBit_iff k x y).mpr h
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp h'), ite_eq_right_iff.mpr (fun hp => absurd hp h),
      star_zero]

theorem pauliY_mul_self {N : ℕ} (k : Fin N) : pauliY k * pauliY k = 1 := by
  ext x y
  simp only [pauliY, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipBit k x)]
  · by_cases h : x = y
    · subst h
      simp [bitSign_not, mul_assoc, mul_left_comm]
    · have hne : flipBit k x ≠ flipBit k y := fun heq => h (by
        have := congrArg (flipBit k) heq; simpa using this)
      simp [h, hne]
  · intro z _ hz
    have : x ≠ flipBit k z := fun h => hz ((eq_flipBit_iff k x z).mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pauliY_mem_unitaryGroup {N : ℕ} (k : Fin N) :
    pauliY k ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliY_isHermitian k).eq]
  exact pauliY_mul_self k

theorem pauliY_opNorm {N : ℕ} (k : Fin N) : ‖pauliY k‖ = 1 :=
  concreteOpNorm_unitary (pauliY_mem_unitaryGroup k)

theorem pauliX_comm_pauliY_same {N : ℕ} (k : Fin N) :
    comm (pauliX k) (pauliY k) = (2 * Complex.I) • pauliZ k := by
  ext x y
  simp only [comm, pauliX, pauliY, pauliZ, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (flipBit k x), Finset.sum_eq_single (flipBit k x)]
  · by_cases h : x = y
    · subst h
      simp [bitSign_not]
      ring
    · have hne : flipBit k x ≠ flipBit k y := fun heq => h (by
        have := congrArg (flipBit k) heq; simpa using this)
      simp [h, hne]
  · intro z _ hz
    have : x ≠ flipBit k z := fun h => hz ((eq_flipBit_iff k x z).mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have : x ≠ flipBit k z := fun h => hz ((eq_flipBit_iff k x z).mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pauliZ_comm_pauliZ {N : ℕ} (j k : Fin N) :
    pauliZ j * pauliZ k = pauliZ k * pauliZ j := by
  simp only [pauliZ, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

theorem pauliX_mul_pauliZ_of_ne {N : ℕ} {j k : Fin N} (h : j ≠ k) :
    pauliX j * pauliZ k = pauliZ k * pauliX j := by
  ext x y
  simp only [pauliX, pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hxy : x = flipBit j y
  · subst hxy
    simp [flipBit_ne h.symm]
  · simp [hxy]

theorem pauliY_mul_pauliZ_of_ne {N : ℕ} {j k : Fin N} (h : j ≠ k) :
    pauliY j * pauliZ k = pauliZ k * pauliY j := by
  ext x y
  simp only [pauliY, pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hxy : x = flipBit j y
  · subst hxy
    simp [flipBit_ne h.symm, mul_comm]
  · simp [hxy]

theorem pauliX_mul_pauliZProd_of_not_mem {N : ℕ} {k : Fin N} {S : Finset (Fin N)}
    (hk : k ∉ S) :
    pauliX k * pauliZProd S = pauliZProd S * pauliX k := by
  ext x y
  simp only [pauliX, pauliZProd, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hxy : x = flipBit k y
  · subst hxy
    simp only [↓reduceIte, one_mul, mul_one]
    exact Finset.prod_congr rfl fun l hl => by
      have hne : l ≠ k := fun h => hk (h ▸ hl)
      rw [flipBit_ne hne]
  · simp [hxy]

theorem pauliY_mul_pauliZProd_of_not_mem {N : ℕ} {k : Fin N} {S : Finset (Fin N)}
    (hk : k ∉ S) :
    pauliY k * pauliZProd S = pauliZProd S * pauliY k := by
  ext x y
  simp only [pauliY, pauliZProd, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hxy : x = flipBit k y
  · subst hxy
    simp only [↓reduceIte]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by
      have hne : l ≠ k := fun h => hk (h ▸ hl)
      rw [flipBit_ne hne]
  · simp [hxy]

/-! ### Operator Support & Disjoint-Support Commutativity -/

/-- `SupportedOn S A` states that the `N`-qubit operator `A` acts as the identity on all qubits
outside `S` (i.e., `A = A_S ⊗ I_{Sᶜ}`): matrix entries vanish whenever `x` and `y` disagree outside
`S`, and when they agree outside `S` the entry depends only on the bits inside `S`. -/
def SupportedOn {N : ℕ} (S : Finset (Fin N)) (A : Matrix (Reg N) (Reg N) ℂ) : Prop :=
  (∀ x y : Reg N, (∃ q, q ∉ S ∧ x q ≠ y q) → A x y = 0) ∧
  (∀ x y x' y' : Reg N, (∀ q ∈ S, x q = x' q ∧ y q = y' q) →
    (∀ q, q ∉ S → x q = y q ∧ x' q = y' q) → A x y = A x' y')

theorem supportedOn_mono {N : ℕ} {S T : Finset (Fin N)} {A : Matrix (Reg N) (Reg N) ℂ}
    (hST : S ⊆ T) (hA : SupportedOn S A) : SupportedOn T A := by
  refine ⟨fun x y ⟨q, hqT, hne⟩ => hA.1 x y ⟨q, fun hqS => hqT (hST hqS), hne⟩, ?_⟩
  intro x y x' y' hin hout
  by_cases heq : ∀ q, q ∉ S → x q = y q
  · refine hA.2 x y x' y' (fun q hqS => hin q (hST hqS)) (fun q hqS => ?_)
    by_cases hqT : q ∈ T
    · exact ⟨heq q hqS, by rw [← (hin q hqT).1, ← (hin q hqT).2]; exact heq q hqS⟩
    · exact hout q hqT
  · push Not at heq
    obtain ⟨q, hqS, hne⟩ := heq
    have hqT : q ∈ T := by
      by_contra hqT
      exact hne (hout q hqT).1
    have hne' : x' q ≠ y' q := by
      rw [← (hin q hqT).1, ← (hin q hqT).2]; exact hne
    rw [hA.1 x y ⟨q, hqS, hne⟩, hA.1 x' y' ⟨q, hqS, hne'⟩]

theorem supportedOn_smul {N : ℕ} {S : Finset (Fin N)} {A : Matrix (Reg N) (Reg N) ℂ}
    (c : ℂ) (hA : SupportedOn S A) : SupportedOn S (c • A) := by
  refine ⟨fun x y h => by simp [hA.1 x y h], fun x y x' y' hin hout => ?_⟩
  simp [hA.2 x y x' y' hin hout]

theorem supportedOn_pauliX {N : ℕ} (k : Fin N) : SupportedOn {k} (pauliX k) := by
  refine ⟨fun x y ⟨q, hq, hne⟩ => ?_, fun x y x' y' hin hout => ?_⟩
  · have hqk : q ≠ k := by simpa using hq
    simp only [pauliX, Matrix.of_apply, ite_eq_right_iff]
    intro hxy
    exact absurd (by rw [hxy, flipBit_ne hqk]) hne
  · simp only [pauliX, Matrix.of_apply]
    have hiff : x = flipBit k y ↔ x' = flipBit k y' := by
      constructor <;> intro h <;> funext q
      · by_cases hqk : q = k
        · subst hqk
          have hk := hin q (Finset.mem_singleton_self q)
          rw [← hk.1, h, flipBit_self, hk.2, flipBit_self]
        · have hq : q ∉ ({k} : Finset (Fin N)) := by simpa using hqk
          rw [(hout q hq).2, flipBit_ne hqk]
      · by_cases hqk : q = k
        · subst hqk
          have hk := hin q (Finset.mem_singleton_self q)
          rw [hk.1, h, flipBit_self, ← hk.2, flipBit_self]
        · have hq : q ∉ ({k} : Finset (Fin N)) := by simpa using hqk
          rw [(hout q hq).1, flipBit_ne hqk]
    simp [hiff]

theorem supportedOn_pauliZ {N : ℕ} (k : Fin N) : SupportedOn {k} (pauliZ k) := by
  refine ⟨fun x y ⟨q, _, hne⟩ => ?_, fun x y x' y' hin hout => ?_⟩
  · simp only [pauliZ, Matrix.diagonal_apply, ite_eq_right_iff]
    intro hxy; exact absurd (congrFun hxy q) hne
  · simp only [pauliZ, Matrix.diagonal_apply]
    have hiff : x = y ↔ x' = y' := by
      constructor <;> intro h <;> funext q
      · by_cases hqk : q = k
        · subst hqk
          have hk := hin q (Finset.mem_singleton_self q)
          rw [← hk.1, h, hk.2]
        · exact (hout q (by simpa using hqk)).2
      · by_cases hqk : q = k
        · subst hqk
          have hk := hin q (Finset.mem_singleton_self q)
          rw [hk.1, h, ← hk.2]
        · exact (hout q (by simpa using hqk)).1
    by_cases hxy : x = y
    · have hxy' : x' = y' := hiff.mp hxy
      simp [hxy, hxy', (hin k (Finset.mem_singleton_self k)).2]
    · have hxy' : x' ≠ y' := mt hiff.mpr hxy
      simp [hxy, hxy']

theorem supportedOn_pauliY {N : ℕ} (k : Fin N) : SupportedOn {k} (pauliY k) := by
  refine ⟨fun x y ⟨q, hq, hne⟩ => ?_, fun x y x' y' hin hout => ?_⟩
  · have hqk : q ≠ k := by simpa using hq
    simp only [pauliY, Matrix.of_apply, ite_eq_right_iff]
    intro hxy
    exact absurd (by rw [hxy, flipBit_ne hqk]) hne
  · simp only [pauliY, Matrix.of_apply]
    have hiff : x = flipBit k y ↔ x' = flipBit k y' := by
      constructor <;> intro h <;> funext q
      · by_cases hqk : q = k
        · subst hqk
          have hk := hin q (Finset.mem_singleton_self q)
          rw [← hk.1, h, flipBit_self, hk.2, flipBit_self]
        · rw [(hout q (by simpa using hqk)).2, flipBit_ne hqk]
      · by_cases hqk : q = k
        · subst hqk
          have hk := hin q (Finset.mem_singleton_self q)
          rw [hk.1, h, flipBit_self, ← hk.2, flipBit_self]
        · rw [(hout q (by simpa using hqk)).1, flipBit_ne hqk]
    by_cases hxy : x = flipBit k y
    · have hxy' : x' = flipBit k y' := hiff.mp hxy
      simp [hxy, hxy', (hin k (Finset.mem_singleton_self k)).2]
    · have hxy' : x' ≠ flipBit k y' := mt hiff.mpr hxy
      simp [hxy, hxy']

theorem supportedOn_pauliZProd {N : ℕ} (S : Finset (Fin N)) :
    SupportedOn S (pauliZProd S) := by
  refine ⟨fun x y ⟨q, _, hne⟩ => ?_, fun x y x' y' hin hout => ?_⟩
  · simp only [pauliZProd, Matrix.diagonal_apply, ite_eq_right_iff]
    intro hxy; exact absurd (congrFun hxy q) hne
  · simp only [pauliZProd, Matrix.diagonal_apply]
    have hiff : x = y ↔ x' = y' := by
      constructor <;> intro h <;> funext q
      · by_cases hq : q ∈ S
        · rw [← (hin q hq).1, h, (hin q hq).2]
        · exact (hout q hq).2
      · by_cases hq : q ∈ S
        · rw [(hin q hq).1, h, ← (hin q hq).2]
        · exact (hout q hq).1
    by_cases hxy : x = y
    · have hxy' : x' = y' := hiff.mp hxy
      simp only [hxy, hxy', ↓reduceIte]
      exact Finset.prod_congr rfl fun l hl => by rw [(hin l hl).2]
    · have hxy' : x' ≠ y' := mt hiff.mpr hxy
      simp [hxy, hxy']

/-- Product of operators supported on `S` and `T` is supported on `S ∪ T`. -/
theorem supportedOn_mul {N : ℕ} {S T : Finset (Fin N)}
    {A B : Matrix (Reg N) (Reg N) ℂ}
    (hA : SupportedOn S A) (hB : SupportedOn T B) :
    SupportedOn (S ∪ T) (A * B) := by
  refine ⟨fun x z ⟨q, hqST, hne⟩ => ?_, fun x z x' z' hin hout => ?_⟩
  · have hqS : q ∉ S := fun h => hqST (Finset.mem_union_left T h)
    have hqT : q ∉ T := fun h => hqST (Finset.mem_union_right S h)
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : x q = y q
    · have hyz : y q ≠ z q := by rw [← hxy]; exact hne
      rw [hB.1 y z ⟨q, hqT, hyz⟩, mul_zero]
    · rw [hA.1 x y ⟨q, hqS, hxy⟩, zero_mul]
  · simp only [Matrix.mul_apply]
    let eFun : Reg N → Reg N :=
      fun y q => if q ∈ S ∪ T then y q else if y q = x q then x' q else !x' q
    let eInv : Reg N → Reg N :=
      fun y q => if q ∈ S ∪ T then y q else if y q = x' q then x q else !x q
    let e : Reg N ≃ Reg N :=
      { toFun := eFun
        invFun := eInv
        left_inv := fun y => by
          funext q
          dsimp [eFun, eInv]
          by_cases hq : q ∈ S ∪ T
          · simp [hq]
          · simp only [hq, ↓reduceIte]
            cases hy : y q <;> cases hx : x q <;> cases hx' : x' q <;> simp
        right_inv := fun y => by
          funext q
          dsimp [eFun, eInv]
          by_cases hq : q ∈ S ∪ T
          · simp [hq]
          · simp only [hq, ↓reduceIte]
            cases hy : y q <;> cases hx : x q <;> cases hx' : x' q <;> simp }
    have he_in : ∀ y q, q ∈ S ∪ T → e y q = y q := fun y q hq => by
      change eFun y q = y q; simp only [eFun, hq, ↓reduceIte]
    have he_out : ∀ y q, q ∉ S ∪ T → e y q = if y q = x q then x' q else !x' q := fun y q hq => by
      change eFun y q = _; simp only [eFun, hq, ↓reduceIte]
    refine Fintype.sum_equiv e _ _ fun y => ?_
    by_cases hmatch : ∀ q, q ∉ S ∪ T → y q = x q
    · have hmatch' : ∀ q, q ∉ S ∪ T → e y q = x' q := fun q hq => by
        rw [he_out y q hq, ite_eq_left_iff.mpr (fun hn => absurd (hmatch q hq) hn)]
      have hA_eq : A x y = A x' (e y) := by
        by_cases hAS : ∀ q, q ∉ S → x q = y q
        · refine hA.2 x y x' (e y)
            (fun q hqS => ⟨(hin q (Finset.mem_union_left T hqS)).1,
              (he_in y q (Finset.mem_union_left T hqS)).symm⟩)
            (fun q hqS => ⟨hAS q hqS, ?_⟩)
          by_cases hqST : q ∈ S ∪ T
          · rw [he_in y q hqST, ← (hin q hqST).1, hAS q hqS]
          · exact (hmatch' q hqST).symm
        · push Not at hAS
          obtain ⟨q, hqS, hne⟩ := hAS
          have hqST : q ∈ S ∪ T := by
            by_contra hqST; exact hne (hmatch q hqST).symm
          have hne' : x' q ≠ e y q := by
            rw [he_in y q hqST, ← (hin q hqST).1]; exact hne
          rw [hA.1 x y ⟨q, hqS, hne⟩, hA.1 x' (e y) ⟨q, hqS, hne'⟩]
      have hB_eq : B y z = B (e y) z' := by
        by_cases hBT : ∀ q, q ∉ T → y q = z q
        · refine hB.2 y z (e y) z'
            (fun q hqT => ⟨(he_in y q (Finset.mem_union_right S hqT)).symm,
              (hin q (Finset.mem_union_right S hqT)).2⟩)
            (fun q hqT => ⟨hBT q hqT, ?_⟩)
          by_cases hqST : q ∈ S ∪ T
          · rw [he_in y q hqST, hBT q hqT, (hin q hqST).2]
          · rw [hmatch' q hqST, (hout q hqST).2]
        · push Not at hBT
          obtain ⟨q, hqT, hne⟩ := hBT
          have hqST : q ∈ S ∪ T := by
            by_contra hqST
            exact hne (by rw [hmatch q hqST, (hout q hqST).1])
          have hne' : e y q ≠ z' q := by
            rw [he_in y q hqST, ← (hin q hqST).2]; exact hne
          rw [hB.1 y z ⟨q, hqT, hne⟩, hB.1 (e y) z' ⟨q, hqT, hne'⟩]
      rw [hA_eq, hB_eq]
    · push Not at hmatch
      obtain ⟨q, hqST, hne⟩ := hmatch
      have hqS : q ∉ S := fun h => hqST (Finset.mem_union_left T h)
      have hne' : x' q ≠ e y q := by
        rw [he_out y q hqST, ite_eq_right_iff.mpr (fun hp => absurd hp hne)]
        exact (Bool.not_ne_self _).symm
      rw [hA.1 x y ⟨q, hqS, hne.symm⟩, hA.1 x' (e y) ⟨q, hqS, hne'⟩, zero_mul, zero_mul]

/-- **Disjoint-Support Commutativity**: operators supported on disjoint qubit subsets `S` and `T`
commute (`A * B = B * A`, hence `comm A B = 0`). -/
theorem mul_comm_of_disjoint_support {N : ℕ} {S T : Finset (Fin N)}
    {A B : Matrix (Reg N) (Reg N) ℂ}
    (hA : SupportedOn S A) (hB : SupportedOn T B) (hdisj : Disjoint S T) :
    A * B = B * A := by
  ext x z
  by_cases hout : ∃ q, q ∉ S ∪ T ∧ x q ≠ z q
  · rw [(supportedOn_mul hA hB).1 x z hout]
    have hout' : ∃ q, q ∉ T ∪ S ∧ x q ≠ z q := by simpa [Finset.union_comm] using hout
    rw [(supportedOn_mul hB hA).1 x z hout']
  · push Not at hout
    let y₁ : Reg N := fun q => if q ∈ S then z q else x q
    let y₂ : Reg N := fun q => if q ∈ T then z q else x q
    simp only [Matrix.mul_apply]
    have hLHS : ∑ y : Reg N, A x y * B y z = A x y₁ * B y₁ z := by
      refine Finset.sum_eq_single y₁ (fun y _ hy => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hdiff : ∃ q, y q ≠ y₁ q := by
        by_contra h; push Not at h; exact hy (funext h)
      obtain ⟨q, hq⟩ := hdiff
      by_cases hqS : q ∈ S
      · have hqT : q ∉ T := Finset.disjoint_left.mp hdisj hqS
        have hyz : y q ≠ z q := by simpa [y₁, hqS] using hq
        rw [hB.1 y z ⟨q, hqT, hyz⟩, mul_zero]
      · have hxy : x q ≠ y q := by simpa [y₁, hqS, ne_comm] using hq
        rw [hA.1 x y ⟨q, hqS, hxy⟩, zero_mul]
    have hRHS : ∑ y : Reg N, B x y * A y z = B x y₂ * A y₂ z := by
      refine Finset.sum_eq_single y₂ (fun y _ hy => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hdiff : ∃ q, y q ≠ y₂ q := by
        by_contra h; push Not at h; exact hy (funext h)
      obtain ⟨q, hq⟩ := hdiff
      by_cases hqT : q ∈ T
      · have hqS : q ∉ S := Finset.disjoint_right.mp hdisj hqT
        have hyz : y q ≠ z q := by simpa [y₂, hqT] using hq
        rw [hA.1 y z ⟨q, hqS, hyz⟩, mul_zero]
      · have hxy : x q ≠ y q := by simpa [y₂, hqT, ne_comm] using hq
        rw [hB.1 x y ⟨q, hqT, hxy⟩, zero_mul]
    rw [hLHS, hRHS]
    have hAeq : A x y₁ = A y₂ z := by
      refine hA.2 x y₁ y₂ z (fun q hqS => ?_) (fun q hqS => ?_)
      · have hqT : q ∉ T := Finset.disjoint_left.mp hdisj hqS
        simp [y₁, y₂, hqS, hqT]
      · constructor
        · simp [y₁, hqS]
        · by_cases hqT : q ∈ T
          · simp [y₂, hqT]
          · simp only [y₂, hqT, ↓reduceIte]
            exact hout q (by simp [hqS, hqT])
    have hBeq : B y₁ z = B x y₂ := by
      refine hB.2 y₁ z x y₂ (fun q hqT => ?_) (fun q hqT => ?_)
      · have hqS : q ∉ S := Finset.disjoint_right.mp hdisj hqT
        simp [y₁, y₂, hqS, hqT]
      · constructor
        · by_cases hqS : q ∈ S
          · simp [y₁, hqS]
          · simp only [y₁, hqS, ↓reduceIte]
            exact hout q (by simp [hqS, hqT])
        · simp [y₂, hqT]
    rw [hAeq, hBeq, mul_comm]

theorem comm_eq_zero_of_disjoint_support {N : ℕ} {S T : Finset (Fin N)}
    {A B : Matrix (Reg N) (Reg N) ℂ}
    (hA : SupportedOn S A) (hB : SupportedOn T B) (hdisj : Disjoint S T) :
    comm A B = 0 := by
  unfold comm
  rw [mul_comm_of_disjoint_support hA hB hdisj, sub_self]

/-! ### Concrete CZ Gates, Graph Entangling Layer, Conjugation Identity & Lattice Graphs -/

/-- Two-qubit `CZ_{j, j'} = diag(1, 1, 1, -1)` gate on `Reg N`. -/
def czGate {N : ℕ} (j j' : Fin N) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (fun x => if x j && x j' then (-1 : ℂ) else 1)

/-- Edge-indexed `CZ` gate for an unordered edge `e : Sym2 (Fin N)`. -/
def czEdge {N : ℕ} (e : Sym2 (Fin N)) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (fun x => if ∀ v ∈ e, x v = true then (-1 : ℂ) else 1)

theorem czEdge_mk {N : ℕ} (j j' : Fin N) : czEdge s(j, j') = czGate j j' := by
  ext x y
  simp only [czEdge, czGate, Matrix.diagonal_apply, Sym2.mem_iff, Bool.and_eq_true]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

/-- Phase factor of the graph entangling layer `∏_{⟨j, j'⟩ ∈ E} CZ_{j, j'}` on basis state `x`. -/
def czPhase {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Reg N) : ℂ :=
  ∏ e ∈ G.edgeFinset, if ∀ v ∈ e, x v = true then (-1 : ℂ) else 1

/-- Entangling `CZ` layer `∏_{⟨j, j'⟩ ∈ E} CZ_{j, j'}` on any finite simple graph `G`. -/
def czLayer {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (czPhase G)

theorem czLayer_eq_list_prod {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    czLayer G = (G.edgeFinset.toList.map czEdge).prod := by
  have hgen : ∀ (l : List (Sym2 (Fin N))),
      (l.map czEdge).prod =
        Matrix.diagonal (fun x => (l.map fun e => if ∀ v ∈ e, x v = true then (-1 : ℂ) else 1).prod) := by
    intro l
    induction l with
    | nil =>
      ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | cons e es ih =>
      simp only [List.map_cons, List.prod_cons, ih, czEdge, Matrix.diagonal_mul_diagonal]
  rw [hgen]
  unfold czLayer czPhase
  congr 1; funext x
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]

theorem czPhase_mul_self {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Reg N) :
    czPhase G x * czPhase G x = 1 := by
  unfold czPhase
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun e _ => ?_
  split_ifs <;> norm_num

theorem star_czPhase {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Reg N) :
    star (czPhase G x) = czPhase G x := by
  unfold czPhase
  rw [star_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem czLayer_isHermitian {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (czLayer G).IsHermitian := by
  ext x y
  simp only [czLayer, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp only [↓reduceIte]; exact star_czPhase G x
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

theorem czLayer_mul_self {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    czLayer G * czLayer G = 1 := by
  unfold czLayer
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  simp [Matrix.diagonal_apply, Matrix.one_apply, czPhase_mul_self]

theorem czLayer_mem_unitaryGroup {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    czLayer G ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (czLayer_isHermitian G).eq]
  exact czLayer_mul_self G

theorem czLayer_comm_diagonal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : Reg N → ℂ) :
    czLayer G * Matrix.diagonal d = Matrix.diagonal d * czLayer G := by
  simp only [czLayer, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

/-- Conjugated generator `Λ_k = X_k ∏_{l ∈ N_G(k)} Z_l` (Eq. A.23 & Fig. 1). -/
def conjugatedX {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : Fin N) :
    Matrix (Reg N) (Reg N) ℂ :=
  pauliX k * pauliZProd (G.neighborFinset k)

private theorem czPhase_flipBit_mul {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) (y : Reg N) :
    czPhase G (flipBit k y) * czPhase G y = ∏ l ∈ G.neighborFinset k, bitSign (y l) := by
  unfold czPhase
  rw [← Finset.prod_mul_distrib]
  let incEdges := G.edgeFinset.filter (fun e => k ∈ e)
  have hsplit :
      ∏ e ∈ G.edgeFinset,
        ((if ∀ v ∈ e, flipBit k y v = true then (-1 : ℂ) else 1) *
         (if ∀ v ∈ e, y v = true then (-1 : ℂ) else 1)) =
      ∏ e ∈ incEdges,
        ((if ∀ v ∈ e, flipBit k y v = true then (-1 : ℂ) else 1) *
         (if ∀ v ∈ e, y v = true then (-1 : ℂ) else 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not G.edgeFinset (fun e => k ∈ e)]
    have hrest :
        ∏ e ∈ G.edgeFinset.filter (fun e => k ∉ e),
          ((if ∀ v ∈ e, flipBit k y v = true then (-1 : ℂ) else 1) *
           (if ∀ v ∈ e, y v = true then (-1 : ℂ) else 1)) = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      have hk : k ∉ e := (Finset.mem_filter.mp he).2
      have hiff : (∀ v ∈ e, flipBit k y v = true) ↔ (∀ v ∈ e, y v = true) := by
        refine forall₂_congr fun v hv => ?_
        have hvk : v ≠ k := fun h => hk (h ▸ hv)
        rw [flipBit_ne hvk]
      simp only [hiff]
      split_ifs <;> norm_num
    rw [hrest, mul_one]
  rw [hsplit]
  symm
  refine Finset.prod_bij (fun l _ => s(k, l)) ?_ ?_ ?_ ?_
  · intro l hl
    have hadj : G.Adj k l := (SimpleGraph.mem_neighborFinset G k l).mp hl
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left k l⟩
  · intro l₁ _ l₂ _ heq
    have := Sym2.eq_iff.mp heq
    rcases this with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he
    obtain ⟨heG, hke⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      rcases Sym2.mem_iff.mp hke with rfl | rfl
      · exact ⟨v, (SimpleGraph.mem_neighborFinset G k v).mpr hadj, rfl⟩
      · exact ⟨u, (SimpleGraph.mem_neighborFinset G k u).mpr hadj.symm, Sym2.eq_swap⟩
  · intro l hl
    have hadj : G.Adj k l := (SimpleGraph.mem_neighborFinset G k l).mp hl
    have hlk : l ≠ k := hadj.ne.symm
    have h1 : (∀ v ∈ s(k, l), flipBit k y v = true) ↔ ((!y k) = true ∧ y l = true) := by
      simp only [Sym2.mem_iff]
      constructor
      · intro h
        exact ⟨by simpa [flipBit_self] using h k (Or.inl rfl),
               by simpa [flipBit_ne hlk] using h l (Or.inr rfl)⟩
      · rintro ⟨hk1, hl1⟩ v (rfl | rfl)
        · simpa [flipBit_self] using hk1
        · simpa [flipBit_ne hlk] using hl1
    have h2 : (∀ v ∈ s(k, l), y v = true) ↔ (y k = true ∧ y l = true) := by
      simp only [Sym2.mem_iff]
      constructor
      · intro h; exact ⟨h k (Or.inl rfl), h l (Or.inr rfl)⟩
      · rintro ⟨hk1, hl1⟩ v (rfl | rfl) <;> assumption
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    cases y k <;> cases y l <;> simp [bitSign]

/-- **Exact Multi-Qubit CZ Conjugation Identity (Eq. A.23 & Fig. 1)**:
On any finite simple graph `G : SimpleGraph (Fin N)`,
`(∏_{⟨j, j'⟩ ∈ E} CZ_{j, j'}) * X_k * (∏_{⟨j, j'⟩ ∈ E} CZ_{j, j'}) = X_k * ∏_{l ∈ N_G(k)} Z_l`. -/
theorem czLayer_conj_pauliX {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : Fin N) :
    czLayer G * pauliX k * czLayer G = conjugatedX G k := by
  ext x y
  simp only [czLayer, conjugatedX, pauliX, pauliZProd, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply]
  by_cases hxy : x = flipBit k y
  · subst hxy
    simp only [↓reduceIte, mul_one, one_mul]
    exact czPhase_flipBit_mul G k y
  · simp [hxy]

/-- **Exact Multi-Qubit CZ Conjugation of `Y_k` (Eq. C.1)**:
`(∏_{⟨j, j'⟩ ∈ E} CZ_{j, j'}) * Y_k * (∏_{⟨j, j'⟩ ∈ E} CZ_{j, j'}) = Y_k * ∏_{l ∈ N_G(k)} Z_l`. -/
theorem czLayer_conj_pauliY {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : Fin N) :
    czLayer G * pauliY k * czLayer G = pauliY k * pauliZProd (G.neighborFinset k) := by
  ext x y
  simp only [czLayer, pauliY, pauliZProd, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hxy : x = flipBit k y
  · subst hxy
    simp only [↓reduceIte]
    calc czPhase G (flipBit k y) * (Complex.I * bitSign (y k)) * czPhase G y
        = (Complex.I * bitSign (y k)) * (czPhase G (flipBit k y) * czPhase G y) := by ring
      _ = Complex.I * bitSign (y k) * ∏ l ∈ G.neighborFinset k, bitSign (y l) := by
            rw [czPhase_flipBit_mul G k y]
  · simp [hxy]

theorem conjugatedX_isHermitian {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) : (conjugatedX G k).IsHermitian := by
  rw [← czLayer_conj_pauliX]
  change (czLayer G * pauliX k * czLayer G)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (czLayer_isHermitian G).eq,
    (pauliX_isHermitian k).eq, Matrix.mul_assoc]

theorem conjugatedX_mul_self {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : Fin N) :
    conjugatedX G k * conjugatedX G k = 1 := by
  rw [← czLayer_conj_pauliX]
  calc (czLayer G * pauliX k * czLayer G) * (czLayer G * pauliX k * czLayer G)
      = czLayer G * pauliX k * (czLayer G * czLayer G) * pauliX k * czLayer G := by
          simp [Matrix.mul_assoc]
    _ = czLayer G * (pauliX k * pauliX k) * czLayer G := by
          rw [czLayer_mul_self]; simp [Matrix.mul_assoc]
    _ = czLayer G * czLayer G := by rw [pauliX_mul_self]; simp
    _ = 1 := czLayer_mul_self G

theorem conjugatedX_mem_unitaryGroup {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) : conjugatedX G k ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (conjugatedX_isHermitian G k).eq]
  exact conjugatedX_mul_self G k

theorem conjugatedX_opNorm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : Fin N) :
    ‖conjugatedX G k‖ = 1 :=
  concreteOpNorm_unitary (conjugatedX_mem_unitaryGroup G k)

/-- All conjugated generators `Λ_j = CZ_E X_j CZ_E` mutually commute across all qubits `j, k`. -/
theorem conjugatedX_comm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (j k : Fin N) :
    conjugatedX G j * conjugatedX G k = conjugatedX G k * conjugatedX G j := by
  rw [← czLayer_conj_pauliX, ← czLayer_conj_pauliX]
  calc (czLayer G * pauliX j * czLayer G) * (czLayer G * pauliX k * czLayer G)
      = czLayer G * (pauliX j * (czLayer G * czLayer G) * pauliX k) * czLayer G := by
          simp [Matrix.mul_assoc]
    _ = czLayer G * (pauliX j * pauliX k) * czLayer G := by
          rw [czLayer_mul_self]; simp [Matrix.mul_assoc]
    _ = czLayer G * (pauliX k * pauliX j) * czLayer G := by rw [pauliX_comm_pauliX]
    _ = czLayer G * (pauliX k * (czLayer G * czLayer G) * pauliX j) * czLayer G := by
          rw [czLayer_mul_self]; simp [Matrix.mul_assoc]
    _ = (czLayer G * pauliX k * czLayer G) * (czLayer G * pauliX j * czLayer G) := by
          simp [Matrix.mul_assoc]

/-- **Causal-Cone Support Locality of `Λ_k`**: `Λ_k = X_k ∏_{l ∈ N_G(k)} Z_l` is supported on the
closed neighborhood `{k} ∪ N_G(k)`, whose cardinality is `1 + deg_G(k)`. -/
theorem supportedOn_conjugatedX {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) :
    SupportedOn (insert k (G.neighborFinset k)) (conjugatedX G k) := by
  have hEq : ({k} : Finset (Fin N)) ∪ G.neighborFinset k = insert k (G.neighborFinset k) := by
    ext v; simp
  rw [← hEq]
  exact supportedOn_mul (supportedOn_pauliX k) (supportedOn_pauliZProd (G.neighborFinset k))

theorem card_closedNeighbor_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) :
    (insert k (G.neighborFinset k)).card = 1 + G.degree k := by
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self k), G.card_neighborFinset_eq_degree,
    add_comm]

/-- Concrete 1D nearest-neighbor chain interaction graph on `N` qubits (`|i - j| = 1`, Fig. 1). -/
def chainGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance chainGraphDecidableRel (N : ℕ) : DecidableRel (chainGraph N).Adj :=
  fun i j => by unfold chainGraph; infer_instance

/-- Every vertex in the 1D chain graph has degree at most `2` (so `|supp(Λ_k)| ≤ 3`, matching
Fig. 1's `RXZ`, `RZXZ`, `RZX` gates). -/
theorem chainGraph_degree_le_two (N : ℕ) (k : Fin N) :
    (chainGraph N).degree k ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (chainGraph N).neighborFinset k ⊆
      (Finset.univ.filter fun j : Fin N => j.val = k.val + 1) ∪
      (Finset.univ.filter fun j : Fin N => j.val + 1 = k.val) := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have hc1 : (Finset.univ.filter fun j : Fin N => j.val = k.val + 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (ha.trans hb.symm)
  have hc2 : (Finset.univ.filter fun j : Fin N => j.val + 1 = k.val).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Concrete 2D square lattice graph on `Lx * Ly` qubits (Appendix D). -/
def gridGraph (Lx Ly : ℕ) : SimpleGraph (Fin (Lx * Ly)) where
  Adj i j :=
    (i.val / Ly = j.val / Ly ∧ (i.val % Ly + 1 = j.val % Ly ∨ j.val % Ly + 1 = i.val % Ly)) ∨
    (i.val % Ly = j.val % Ly ∧ (i.val / Ly + 1 = j.val / Ly ∨ j.val / Ly + 1 = i.val / Ly))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · exact Or.inl ⟨hr.symm, hc.symm⟩
    · exact Or.inr ⟨hc.symm, hr.symm⟩⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

instance gridGraphDecidableRel (Lx Ly : ℕ) : DecidableRel (gridGraph Lx Ly).Adj :=
  fun i j => by unfold gridGraph; infer_instance

/-- Every vertex in the 2D `Lx × Ly` square lattice has degree at most `4` (so `|supp(Λ_k)| ≤ 5`). -/
theorem gridGraph_degree_le_four (Lx Ly : ℕ) (k : Fin (Lx * Ly)) :
    (gridGraph Lx Ly).degree k ≤ 4 := by
  by_cases hLy : Ly = 0
  · subst hLy; exact absurd k.isLt (by simp)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S1 := Finset.univ.filter fun j : Fin (Lx * Ly) =>
    j.val / Ly = k.val / Ly ∧ j.val % Ly = k.val % Ly + 1
  let S2 := Finset.univ.filter fun j : Fin (Lx * Ly) =>
    j.val / Ly = k.val / Ly ∧ j.val % Ly + 1 = k.val % Ly
  let S3 := Finset.univ.filter fun j : Fin (Lx * Ly) =>
    j.val % Ly = k.val % Ly ∧ j.val / Ly = k.val / Ly + 1
  let S4 := Finset.univ.filter fun j : Fin (Lx * Ly) =>
    j.val % Ly = k.val % Ly ∧ j.val / Ly + 1 = k.val / Ly
  have hsub : (gridGraph Lx Ly).neighborFinset k ⊆ (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · exact Or.inl (Or.inl ⟨hr.symm, hc.symm⟩)
    · exact Or.inl (Or.inr ⟨hr.symm, hc⟩)
    · exact Or.inr (Or.inl ⟨hc.symm, hr.symm⟩)
    · exact Or.inr (Or.inr ⟨hc.symm, hr⟩)
  have huniq : ∀ (a b : Fin (Lx * Ly)), a.val / Ly = b.val / Ly → a.val % Ly = b.val % Ly → a = b := by
    intro a b hd hm
    apply Fin.ext
    rw [← Nat.div_add_mod a.val Ly, ← Nat.div_add_mod b.val Ly, hd, hm]
  have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact huniq a b (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm)
  have hc2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact huniq a b (ha.1.trans hb.1.symm) (by omega)
  have hc3 : S3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact huniq a b (ha.2.trans hb.2.symm) (ha.1.trans hb.1.symm)
  have hc4 : S4.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact huniq a b (by omega) (ha.1.trans hb.1.symm)
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_union_le (S1 ∪ S2) (S3 ∪ S4)
  have hle3 := Finset.card_union_le S1 S2
  have hle4 := Finset.card_union_le S3 S4
  omega

/-! ### Left-Ordered Products, Parameterized Layers, and Concrete HEA Circuit Reduction -/

/-- Left-ordered product `f (m-1) * ⋯ * f 1 * f 0` corresponding to `∏←_{i=1}^m f_i` (Eq. A.2). -/
def finProdLeft {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) : Matrix I I ℂ :=
  (List.ofFn f).reverse.prod

theorem finProdLeft_zero {I : Type*} [Fintype I] [DecidableEq I]
    (f : Fin 0 → Matrix I I ℂ) : finProdLeft f = 1 := by
  simp [finProdLeft]

theorem finProdLeft_succ {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin (m + 1) → Matrix I I ℂ) :
    finProdLeft f = finProdLeft (fun i : Fin m => f i.succ) * f 0 := by
  simp [finProdLeft, List.ofFn_succ, List.reverse_cons, List.prod_append]

theorem finProdLeft_succ_last {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin (m + 1) → Matrix I I ℂ) :
    finProdLeft f = f (Fin.last m) * finProdLeft (fun i : Fin m => f i.castSucc) := by
  unfold finProdLeft
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.prod_append, List.prod_singleton]

theorem finProdLeft_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (hf : ∀ i, f i ∈ Matrix.unitaryGroup I ℂ) :
    finProdLeft f ∈ Matrix.unitaryGroup I ℂ := by
  induction m with
  | zero => rw [finProdLeft_zero]; exact (Matrix.unitaryGroup I ℂ).one_mem
  | succ m ih =>
    rw [finProdLeft_succ]
    exact (Matrix.unitaryGroup I ℂ).mul_mem (ih (fun i => f i.succ) (fun i => hf i.succ)) (hf 0)

/-- Product of layers strictly above `n` (`i > n`): `U_A` in the corrected non-overlapping split. -/
def finProdAbove {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) : Matrix I I ℂ :=
  ((List.ofFn f).drop (n.val + 1)).reverse.prod

/-- Product of layers strictly below `n` (`i < n`). -/
def finProdBelow {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) : Matrix I I ℂ :=
  ((List.ofFn f).take n.val).reverse.prod

/-- Product of layers up to and including `n` (`i ≤ n`): `U_B` in the corrected split. -/
def finProdUpTo {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) : Matrix I I ℂ :=
  ((List.ofFn f).take (n.val + 1)).reverse.prod

/-- Exact non-overlapping three-way split `∏← f = (∏_{i > n} f_i) * f_n * (∏_{i < n} f_i)`. -/
theorem finProdLeft_split {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) :
    finProdLeft f = finProdAbove f n * f n * finProdBelow f n := by
  unfold finProdLeft finProdAbove finProdBelow
  set L := List.ofFn f
  have hlen : n.val < L.length := by simp [L]
  have hget : L[n.val]'hlen = f n := by simp [L]
  have hdecomp : L = L.take n.val ++ [f n] ++ L.drop (n.val + 1) := by
    rw [← hget, List.append_assoc, List.singleton_append, List.getElem_cons_drop,
      List.take_append_drop]
  conv_lhs => rw [hdecomp]
  simp [List.reverse_append, List.prod_append, Matrix.mul_assoc]

theorem finProdUpTo_eq {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) :
    finProdUpTo f n = f n * finProdBelow f n := by
  unfold finProdUpTo finProdBelow
  set L := List.ofFn f
  have hlen : n.val < L.length := by simp [L]
  have hget : L[n.val]'hlen = f n := by simp [L]
  rw [List.take_succ_eq_append_getElem hlen, hget, List.reverse_append, List.reverse_singleton,
    List.prod_append, List.prod_singleton]

theorem finProdLeft_eq_above_mul_upTo {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) :
    finProdLeft f = finProdAbove f n * finProdUpTo f n := by
  rw [finProdLeft_split, finProdUpTo_eq, Matrix.mul_assoc]

theorem finProdAbove_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) (hf : ∀ i, f i ∈ Matrix.unitaryGroup I ℂ) :
    finProdAbove f n ∈ Matrix.unitaryGroup I ℂ := by
  have hlist : ∀ l : List (Matrix I I ℂ), (∀ x ∈ l, x ∈ Matrix.unitaryGroup I ℂ) →
      l.prod ∈ Matrix.unitaryGroup I ℂ := by
    intro l hl
    induction l with
    | nil => exact (Matrix.unitaryGroup I ℂ).one_mem
    | cons a as ih =>
      rw [List.prod_cons]
      exact (Matrix.unitaryGroup I ℂ).mul_mem (hl a List.mem_cons_self)
        (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
  apply hlist
  intro x hx
  have hx1 : x ∈ List.ofFn f := List.mem_of_mem_drop (List.mem_reverse.mp hx)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx1
  exact hf i

theorem finProdBelow_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) (hf : ∀ i, f i ∈ Matrix.unitaryGroup I ℂ) :
    finProdBelow f n ∈ Matrix.unitaryGroup I ℂ := by
  have hlist : ∀ l : List (Matrix I I ℂ), (∀ x ∈ l, x ∈ Matrix.unitaryGroup I ℂ) →
      l.prod ∈ Matrix.unitaryGroup I ℂ := by
    intro l hl
    induction l with
    | nil => exact (Matrix.unitaryGroup I ℂ).one_mem
    | cons a as ih =>
      rw [List.prod_cons]
      exact (Matrix.unitaryGroup I ℂ).mul_mem (hl a List.mem_cons_self)
        (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
  apply hlist
  intro x hx
  have hx1 : x ∈ List.ofFn f := List.mem_of_mem_take (List.mem_reverse.mp hx)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx1
  exact hf i

theorem finProdUpTo_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (f : Fin m → Matrix I I ℂ) (n : Fin m) (hf : ∀ i, f i ∈ Matrix.unitaryGroup I ℂ) :
    finProdUpTo f n ∈ Matrix.unitaryGroup I ℂ := by
  rw [finProdUpTo_eq]
  exact (Matrix.unitaryGroup I ℂ).mul_mem (hf n) (finProdBelow_mem_unitaryGroup f n hf)

/-- Product of mutually commuting Hamiltonian evolutions equals the evolution of their sum
(Eq. A.12). -/
theorem finProdLeft_hamiltonianEvolution_eq_sum {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (G : Fin m → Matrix I I ℂ) (θ : Fin m → ℝ)
    (hcomm : ∀ j k, G j * G k = G k * G j) :
    finProdLeft (fun j : Fin m => HamiltonianEvolution (G j) (θ j)) =
      HamiltonianEvolution (∑ j : Fin m, (θ j : ℂ) • G j) 1 := by
  induction m with
  | zero =>
    simp [finProdLeft_zero, HamiltonianEvolution]
  | succ m ih =>
    rw [finProdLeft_succ, ih (fun j => G j.succ) (fun j => θ j.succ)
      (fun j k => hcomm j.succ k.succ), Fin.sum_univ_succ]
    unfold HamiltonianEvolution
    have hc : Commute
        ((-Complex.I * ((1 : ℝ) : ℂ)) • ∑ j : Fin m, (θ j.succ : ℂ) • G j.succ)
        ((-Complex.I * (θ 0 : ℂ)) • G 0) := by
      unfold Commute SemiconjBy
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum,
        smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcomm j.succ 0]
      congr 1; ring
    rw [← Matrix.exp_add_of_commute _ _ hc]
    congr 1
    simp only [Complex.ofReal_one, mul_one, smul_add, smul_smul]
    rw [add_comm]

/-- Single-qubit `R_X(θ) = exp(-i X_k θ / 2)` gate on `Reg N`. -/
noncomputable def rxGate {N : ℕ} (k : Fin N) (θ : ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  HamiltonianEvolution ((1 / 2 : ℂ) • pauliX k) θ

/-- Single-qubit `R_Z(θ) = exp(-i Z_k θ / 2)` gate on `Reg N`. -/
noncomputable def rzGate {N : ℕ} (k : Fin N) (θ : ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  HamiltonianEvolution ((1 / 2 : ℂ) • pauliZ k) θ

/-- Conjugated local rotation `R_Λ(θ) = exp(-i Λ_k θ / 2)` gate on `Reg N` (Fig. 1, Eq. A.22). -/
noncomputable def rLambdaGate {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) (θ : ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  HamiltonianEvolution ((1 / 2 : ℂ) • conjugatedX G k) θ

/-- Single-qubit `R_X` layer `∏_{j=1}^N exp(-i X_j θ_j / 2)`. -/
noncomputable def rxLayer {N : ℕ} (θ : Fin N → ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  finProdLeft (fun j : Fin N => rxGate j (θ j))

/-- Single-qubit `R_Z` layer `∏_{j=1}^N exp(-i Z_j θ_j / 2)`. -/
noncomputable def rzLayer {N : ℕ} (θ : Fin N → ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  finProdLeft (fun j : Fin N => rzGate j (θ j))

/-- Conjugated local rotation layer `∏_{j=1}^N exp(-i Λ_j θ_j / 2)`. -/
noncomputable def rLambdaLayer {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin N → ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  finProdLeft (fun j : Fin N => rLambdaGate G j (θ j))

theorem half_pauliX_isHermitian {N : ℕ} (k : Fin N) :
    ((1 / 2 : ℂ) • pauliX k).IsHermitian := by
  change ((1 / 2 : ℂ) • pauliX k)ᴴ = _
  rw [Matrix.conjTranspose_smul, (pauliX_isHermitian k).eq]
  simp

theorem half_pauliZ_isHermitian {N : ℕ} (k : Fin N) :
    ((1 / 2 : ℂ) • pauliZ k).IsHermitian := by
  change ((1 / 2 : ℂ) • pauliZ k)ᴴ = _
  rw [Matrix.conjTranspose_smul, (pauliZ_isHermitian k).eq]
  simp

theorem half_conjugatedX_isHermitian {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) : ((1 / 2 : ℂ) • conjugatedX G k).IsHermitian := by
  change ((1 / 2 : ℂ) • conjugatedX G k)ᴴ = _
  rw [Matrix.conjTranspose_smul, (conjugatedX_isHermitian G k).eq]
  simp

theorem rxLayer_mem_unitaryGroup {N : ℕ} (θ : Fin N → ℝ) :
    rxLayer θ ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  finProdLeft_mem_unitaryGroup _ fun j =>
    hamiltonianEvolution_unitary (half_pauliX_isHermitian j) (θ j)

theorem rzLayer_mem_unitaryGroup {N : ℕ} (θ : Fin N → ℝ) :
    rzLayer θ ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  finProdLeft_mem_unitaryGroup _ fun j =>
    hamiltonianEvolution_unitary (half_pauliZ_isHermitian j) (θ j)

theorem rLambdaLayer_mem_unitaryGroup {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin N → ℝ) :
    rLambdaLayer G θ ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  finProdLeft_mem_unitaryGroup _ fun j =>
    hamiltonianEvolution_unitary (half_conjugatedX_isHermitian G j) (θ j)

theorem rzGate_eq_diagonal {N : ℕ} (k : Fin N) (θ : ℝ) :
    rzGate k θ = Matrix.diagonal (fun x =>
      Complex.exp ((-Complex.I * (θ : ℂ)) * ((1 / 2 : ℂ) * bitSign (x k)))) := by
  unfold rzGate HamiltonianEvolution pauliZ
  rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; funext x
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  simp [smul_eq_mul]

theorem rzLayer_eq_diagonal {N : ℕ} (θ : Fin N → ℝ) :
    ∃ d : Reg N → ℂ, rzLayer θ = Matrix.diagonal d := by
  have hgen : ∀ (l : List (Fin N)),
      ∃ d : Reg N → ℂ, (l.map fun j => rzGate j (θ j)).prod = Matrix.diagonal d := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => 1, by ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply]⟩
    | cons j js ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨fun x => Complex.exp ((-Complex.I * (θ j : ℂ)) * ((1 / 2 : ℂ) * bitSign (x j))) * d x, ?_⟩
      rw [List.map_cons, List.prod_cons, hd, rzGate_eq_diagonal, Matrix.diagonal_mul_diagonal]
  unfold rzLayer finProdLeft
  have hmap : (List.ofFn fun j => rzGate j (θ j)).reverse =
      ((List.finRange N).reverse.map fun j => rzGate j (θ j)) := by
    rw [List.ofFn_eq_map, List.map_reverse]
  rw [hmap]
  exact hgen _

theorem czLayer_comm_rzLayer {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin N → ℝ) :
    czLayer G * rzLayer θ = rzLayer θ * czLayer G := by
  obtain ⟨d, hd⟩ := rzLayer_eq_diagonal θ
  rw [hd]
  exact czLayer_comm_diagonal G d

/-- **Equation (A.22) (Gate-level)**: `CZ_E * R_X(θ_k) * CZ_E = R_Λ(θ_k)`. -/
theorem czLayer_conj_rxGate {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (k : Fin N) (θ : ℝ) :
    czLayer G * rxGate k θ * czLayer G = rLambdaGate G k θ := by
  let u : (Matrix (Reg N) (Reg N) ℂ)ˣ :=
    ⟨czLayer G, czLayer G, czLayer_mul_self G, czLayer_mul_self G⟩
  unfold rxGate rLambdaGate HamiltonianEvolution
  change (u : Matrix (Reg N) (Reg N) ℂ) * NormedSpace.exp _ * (↑u⁻¹ : Matrix (Reg N) (Reg N) ℂ) = _
  rw [← Matrix.exp_units_conj]
  congr 1
  change czLayer G * ((-Complex.I * (θ : ℂ)) • ((1 / 2 : ℂ) • pauliX k)) * czLayer G = _
  simp only [Matrix.mul_smul, Matrix.smul_mul, czLayer_conj_pauliX]

/-- **Equation (A.22) (Layer-level)**: `CZ_E * R_X(θ) * CZ_E = R_Λ(θ)` and
`CZ_E * R_X(θ) = R_Λ(θ) * CZ_E`. -/
theorem czLayer_conj_rxLayer {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin N → ℝ) :
    czLayer G * rxLayer θ * czLayer G = rLambdaLayer G θ := by
  have hgen : ∀ (l : List (Fin N)),
      czLayer G * (l.map fun j => rxGate j (θ j)).prod * czLayer G =
        (l.map fun j => rLambdaGate G j (θ j)).prod := by
    intro l
    induction l with
    | nil => simp [czLayer_mul_self]
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      calc czLayer G * (rxGate j (θ j) * (js.map fun j => rxGate j (θ j)).prod) * czLayer G
          = (czLayer G * rxGate j (θ j) * czLayer G) *
              (czLayer G * (js.map fun j => rxGate j (θ j)).prod * czLayer G) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (czLayer G) (czLayer G), czLayer_mul_self, Matrix.one_mul]
        _ = rLambdaGate G j (θ j) * (js.map fun j => rLambdaGate G j (θ j)).prod := by
              rw [czLayer_conj_rxGate, ih]
  unfold rxLayer rLambdaLayer finProdLeft
  have h1 : (List.ofFn fun j => rxGate j (θ j)).reverse =
      ((List.finRange N).reverse.map fun j => rxGate j (θ j)) := by
    rw [List.ofFn_eq_map, List.map_reverse]
  have h2 : (List.ofFn fun j => rLambdaGate G j (θ j)).reverse =
      ((List.finRange N).reverse.map fun j => rLambdaGate G j (θ j)) := by
    rw [List.ofFn_eq_map, List.map_reverse]
  rw [h1, h2]
  exact hgen _

theorem czLayer_mul_rxLayer {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin N → ℝ) :
    czLayer G * rxLayer θ = rLambdaLayer G θ * czLayer G := by
  rw [← czLayer_conj_rxLayer G θ, Matrix.mul_assoc, czLayer_mul_self, Matrix.mul_one]

/-- One concrete HEA block `V(θ_{i,:}) = CZ_E * R_Z(θZ) * R_X(θX)` (Eq. 2 & Eq. A.21). -/
noncomputable def heaBlock {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θX θZ : Fin N → ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  czLayer G * rzLayer θZ * rxLayer θX

/-- Concrete `N`-qubit, depth-`p` Hardware-Efficient Ansatz `U(θ) = ∏←_{i=1}^p V(θ_{i,:})`
(Eq. 1 & Eq. A.21). -/
noncomputable def heaCircuit {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (θX θZ : Fin p → Fin N → ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  finProdLeft (fun i : Fin p => heaBlock G (θX i) (θZ i))

theorem heaBlock_mem_unitaryGroup {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θX θZ : Fin N → ℝ) :
    heaBlock G θX θZ ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem
    ((Matrix.unitaryGroup _ _).mul_mem (czLayer_mem_unitaryGroup G) (rzLayer_mem_unitaryGroup θZ))
    (rxLayer_mem_unitaryGroup θX)

theorem heaCircuit_mem_unitaryGroup {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (θX θZ : Fin p → Fin N → ℝ) :
    heaCircuit G p θX θZ ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  finProdLeft_mem_unitaryGroup _ fun i => heaBlock_mem_unitaryGroup G (θX i) (θZ i)

/-- **Concrete Multi-Qubit CZ-Pair Cancellation (Fig. 1 & Sec. II)**:
Pairing two consecutive HEA blocks cancels both `CZ_E` layers and replaces the upper `R_X` layer
by `R_Λ` via `cz_pair_cancellation_identity`. -/
theorem heaBlock_pair_cancel {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θX₁ θZ₁ θX₂ θZ₂ : Fin N → ℝ) :
    heaBlock G θX₂ θZ₂ * heaBlock G θX₁ θZ₁ =
      rzLayer θZ₂ * rLambdaLayer G θX₂ * rzLayer θZ₁ * rxLayer θX₁ := by
  unfold heaBlock
  rw [cz_pair_cancellation_identity (czLayer G) (rzLayer θZ₁) (rzLayer θZ₂)
      (rxLayer θX₁) (rxLayer θX₂) (czLayer_comm_rzLayer G θZ₂)]
  rw [czLayer_conj_rxLayer G θX₂]
  simp [Matrix.mul_assoc]

/-- General parameterized commuting-layer circuit (Eq. A.1):
`U(θ) = ∏←_{i : Fin D} (∏←_{j : Fin M} exp(-i θ_{i,j} G_{i,j}))`. -/
noncomputable def parameterizedCircuit {I : Type*} [Fintype I] [DecidableEq I] {D M : ℕ}
    (gen : Fin D → Fin M → Matrix I I ℂ) (θ : Fin D → Fin M → ℝ) : Matrix I I ℂ :=
  finProdLeft (fun i : Fin D => finProdLeft (fun j : Fin M => HamiltonianEvolution (gen i j) (θ i j)))

/-- Reduced `2 * p`-layer generator family for the depth-`p` HEA on graph `G` (Appendix A.2):
layer `2*i` is `(1/2)•Λ_j` if `(p - 1 - i)` is even else `(1/2)•X_j`; layer `2*i + 1` is `(1/2)•Z_j`. -/
noncomputable def heaReducedGen {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p : ℕ)
    (l : Fin (2 * p)) (j : Fin N) : Matrix (Reg N) (Reg N) ℂ :=
  if l.val % 2 = 0 then
    if (p - 1 - l.val / 2) % 2 = 0 then (1 / 2 : ℂ) • conjugatedX G j
    else (1 / 2 : ℂ) • pauliX j
  else
    (1 / 2 : ℂ) • pauliZ j

/-- Reduced `2 * p`-layer parameter array for the depth-`p` HEA (Appendix A.2). -/
def heaReducedTheta {N : ℕ} (p : ℕ) (θX θZ : Fin p → Fin N → ℝ)
    (l : Fin (2 * p)) (j : Fin N) : ℝ :=
  if l.val % 2 = 0 then θX ⟨l.val / 2, by omega⟩ j
  else θZ ⟨l.val / 2, by omega⟩ j

/-- Support of each reduced HEA generator: `{j}` for `X_j` and `Z_j`, and `{j} ∪ N_G(j)` for `Λ_j`. -/
def heaReducedSupport {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p : ℕ)
    (l : Fin (2 * p)) (j : Fin N) : Finset (Fin N) :=
  if l.val % 2 = 0 then
    if (p - 1 - l.val / 2) % 2 = 0 then insert j (G.neighborFinset j) else {j}
  else {j}

theorem heaReducedGen_isHermitian {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (l : Fin (2 * p)) (j : Fin N) :
    (heaReducedGen G p l j).IsHermitian := by
  unfold heaReducedGen
  split_ifs
  · exact half_conjugatedX_isHermitian G j
  · exact half_pauliX_isHermitian j
  · exact half_pauliZ_isHermitian j

theorem heaReducedGen_comm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (l : Fin (2 * p)) (j k : Fin N) :
    heaReducedGen G p l j * heaReducedGen G p l k =
      heaReducedGen G p l k * heaReducedGen G p l j := by
  unfold heaReducedGen
  split_ifs
  · simp only [Matrix.smul_mul, Matrix.mul_smul, conjugatedX_comm]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, pauliX_comm_pauliX]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, pauliZ_comm_pauliZ]

theorem heaReducedGen_opNorm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (l : Fin (2 * p)) (j : Fin N) :
    ‖heaReducedGen G p l j‖ = 1 / 2 := by
  unfold heaReducedGen
  split_ifs
  · rw [norm_smul, conjugatedX_opNorm, mul_one]; norm_num
  · rw [norm_smul, pauliX_opNorm, mul_one]; norm_num
  · rw [norm_smul, pauliZ_opNorm, mul_one]; norm_num

theorem heaReducedGen_supportedOn {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (l : Fin (2 * p)) (j : Fin N) :
    SupportedOn (heaReducedSupport G p l j) (heaReducedGen G p l j) := by
  unfold heaReducedSupport heaReducedGen
  split_ifs
  · exact supportedOn_smul _ (supportedOn_conjugatedX G j)
  · exact supportedOn_smul _ (supportedOn_pauliX j)
  · exact supportedOn_smul _ (supportedOn_pauliZ j)

theorem heaReducedSupport_card_le {N Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (p : ℕ) (l : Fin (2 * p)) (j : Fin N) :
    (heaReducedSupport G p l j).card ≤ 1 + Δ := by
  unfold heaReducedSupport
  split_ifs
  · rw [card_closedNeighbor_eq]; have := hΔ j; omega
  · simp
  · simp

/-- Per-site overlap bound for reduced HEA generators: every qubit `a` lies in the support of at
most `1 + Δ` generators in any single layer `l`. -/
theorem heaReducedSupport_site_card_le {N Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (p : ℕ) (l : Fin (2 * p)) (a : Fin N) :
    (Finset.univ.filter fun j : Fin N => a ∈ heaReducedSupport G p l j).card ≤ 1 + Δ := by
  unfold heaReducedSupport
  split_ifs
  · have hEq : (Finset.univ.filter fun j : Fin N => a ∈ insert j (G.neighborFinset j)) =
        insert a (G.neighborFinset a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
             fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
    rw [hEq, card_closedNeighbor_eq]; have := hΔ a; omega
  · have hEq : (Finset.univ.filter fun j : Fin N => a ∈ ({j} : Finset (Fin N))) = {a} := by
      ext j; simp [eq_comm]
    rw [hEq]; simp
  · have hEq : (Finset.univ.filter fun j : Fin N => a ∈ ({j} : Finset (Fin N))) = {a} := by
      ext j; simp [eq_comm]
    rw [hEq]; simp

/-- **Unified Even- and Odd-Depth HEA Circuit Reduction Theorem (Fig. 1 & Appendix A.2)**:
For EVERY depth `p : ℕ` (both even and odd) and ANY finite simple graph `G`, moving `CZ_E` layers
through diagonal `R_Z` layers and cancelling adjacent pairs reduces `heaCircuit G p θX θZ` to an
exact `2 * p`-layer commuting-generator circuit `parameterizedCircuit (heaReducedGen G p)` times
either `1` (even `p`) or a single initial `czLayer G` (odd `p`). -/
theorem heaCircuit_eq_reduced_mul_initCZ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (θX θZ : Fin p → Fin N → ℝ) :
    heaCircuit G p θX θZ =
      parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX θZ) *
        (if p % 2 = 0 then (1 : Matrix (Reg N) (Reg N) ℂ) else czLayer G) := by
  induction p with
  | zero =>
    simp [heaCircuit, parameterizedCircuit, finProdLeft_zero]
  | succ p ih =>
    let θX' : Fin p → Fin N → ℝ := fun i => θX i.succ
    let θZ' : Fin p → Fin N → ℝ := fun i => θZ i.succ
    have hsplit : heaCircuit G (p + 1) θX θZ =
        heaCircuit G p θX' θZ' * heaBlock G (θX 0) (θZ 0) :=
      finProdLeft_succ _
    have hparam_succ :
        parameterizedCircuit (heaReducedGen G (p + 1)) (heaReducedTheta (p + 1) θX θZ) =
          parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX' θZ') *
            (rzLayer (θZ 0) *
              (if p % 2 = 0 then rLambdaLayer G (θX 0) else rxLayer (θX 0))) := by
      unfold parameterizedCircuit
      let f : Fin (2 * (p + 1)) → Matrix (Reg N) (Reg N) ℂ := fun l =>
        finProdLeft fun j => HamiltonianEvolution (heaReducedGen G (p + 1) l j)
          (heaReducedTheta (p + 1) θX θZ l j)
      have hcast : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
      have h2step : finProdLeft f =
          finProdLeft (fun l : Fin (2 * p) => f ⟨l.val + 2, by omega⟩) *
            (f ⟨1, by omega⟩ * f ⟨0, by omega⟩) := by
        have hstep1 : finProdLeft f =
            finProdLeft (fun l : Fin (2 * p + 1) => f ⟨l.val + 1, by omega⟩) * f ⟨0, by omega⟩ := by
          unfold finProdLeft
          have hL : List.ofFn f =
              f ⟨0, by omega⟩ :: List.ofFn (fun l : Fin (2 * p + 1) => f ⟨l.val + 1, by omega⟩) := by
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            cases i with
            | zero => simp only [List.getElem_ofFn, List.getElem_cons_zero]
            | succ i => simp only [List.getElem_ofFn, List.getElem_cons_succ]
          rw [hL, List.reverse_cons, List.prod_append, List.prod_singleton]
        have hstep2 : finProdLeft (fun l : Fin (2 * p + 1) => f ⟨l.val + 1, by omega⟩) =
            finProdLeft (fun l : Fin (2 * p) => f ⟨l.val + 2, by omega⟩) * f ⟨1, by omega⟩ := by
          rw [finProdLeft_succ]
          rfl
        rw [hstep1, hstep2, Matrix.mul_assoc]
      rw [h2step]
      have htail : (fun l : Fin (2 * p) => f ⟨l.val + 2, by omega⟩) =
          (fun l : Fin (2 * p) => finProdLeft fun j =>
            HamiltonianEvolution (heaReducedGen G p l j) (heaReducedTheta p θX' θZ' l j)) := by
        funext l
        dsimp [f]
        congr 1; funext j
        have hmod : (l.val + 2) % 2 = l.val % 2 := by omega
        have hdiv : (l.val + 2) / 2 = l.val / 2 + 1 := by omega
        have hsub : p + 1 - 1 - (l.val / 2 + 1) = p - 1 - l.val / 2 := by omega
        simp only [heaReducedGen, heaReducedTheta, hmod, hdiv, hsub, θX', θZ']
        split_ifs <;> rfl
      have hf1 : f ⟨1, by omega⟩ = rzLayer (θZ 0) := by
        dsimp [f, rzLayer, rzGate]
        congr 1; funext j
        have h1mod : 1 % (2 * (p + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
        simp [heaReducedGen, heaReducedTheta, h1mod]
      have hf0 : f ⟨0, by omega⟩ =
          if p % 2 = 0 then rLambdaLayer G (θX 0) else rxLayer (θX 0) := by
        dsimp [f, rLambdaLayer, rLambdaGate, rxLayer, rxGate]
        split_ifs with hp
        · congr 1; funext j
          simp [heaReducedGen, heaReducedTheta, hp]
        · congr 1; funext j
          simp [heaReducedGen, heaReducedTheta, hp]
      rw [htail, hf1, hf0]
    rw [hsplit, ih θX' θZ', hparam_succ]
    unfold heaBlock
    by_cases hp : p % 2 = 0
    · have hp1 : (p + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ↓reduceIte, Matrix.mul_one]
      calc parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX' θZ') *
            (czLayer G * rzLayer (θZ 0) * rxLayer (θX 0))
          = parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX' θZ') *
              (rzLayer (θZ 0) * (czLayer G * rxLayer (θX 0))) := by
              rw [czLayer_comm_rzLayer G (θZ 0), Matrix.mul_assoc]
        _ = parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX' θZ') *
              (rzLayer (θZ 0) * rLambdaLayer G (θX 0)) * czLayer G := by
              rw [czLayer_mul_rxLayer G (θX 0)]; simp [Matrix.mul_assoc]
    · have hp1 : (p + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ↓reduceIte, Matrix.mul_one]
      calc parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX' θZ') * czLayer G *
            (czLayer G * rzLayer (θZ 0) * rxLayer (θX 0))
          = parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX' θZ') *
              ((czLayer G * czLayer G) * (rzLayer (θZ 0) * rxLayer (θX 0))) := by
              simp [Matrix.mul_assoc]
        _ = parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX' θZ') *
              (rzLayer (θZ 0) * rxLayer (θX 0)) := by
              rw [czLayer_mul_self, Matrix.one_mul]

/-- Explicit even-depth specialization: for `p = 2 * m`, ALL `CZ` gates vanish completely. -/
theorem heaCircuit_even_eq_reduced {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (m : ℕ) (θX θZ : Fin (2 * m) → Fin N → ℝ) :
    heaCircuit G (2 * m) θX θZ =
      parameterizedCircuit (heaReducedGen G (2 * m)) (heaReducedTheta (2 * m) θX θZ) := by
  simpa using heaCircuit_eq_reduced_mul_initCZ G (2 * m) θX θZ

/-- Explicit odd-depth specialization: for `p = 2 * m + 1`, only a single initial `czLayer G`
remains on the right (acting directly on `|ψ₀⟩`). -/
theorem heaCircuit_odd_eq_reduced_mul_cz {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (m : ℕ) (θX θZ : Fin (2 * m + 1) → Fin N → ℝ) :
    heaCircuit G (2 * m + 1) θX θZ =
      parameterizedCircuit (heaReducedGen G (2 * m + 1)) (heaReducedTheta (2 * m + 1) θX θZ) *
        czLayer G := by
  simpa using heaCircuit_eq_reduced_mul_initCZ G (2 * m + 1) θX θZ

end ConcreteHEA

/-! ## Section 3: Exact Calculus Circuit Gradient & Unconditional Lemma A.1 (`c002`) -/

section CalculusGradientAndLemmaA1

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Continuous `ℝ`-linear map sending a matrix `X` to its real-part trace `(X.trace).re`. -/
noncomputable def traceReCLM (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap I ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap

/-- Continuous `ℝ`-linear map sending a matrix `X` to its conjugate transpose `Xᴴ`. -/
noncomputable def conjTransposeCLM (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
  ({ toFun := Matrix.conjTranspose
     map_add' := fun A B => Matrix.conjTranspose_add A B
     map_smul' := fun r A => by
       ext i j
       simp [Matrix.conjTranspose_apply, Complex.real_smul] } :
      Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ).toContinuousLinearMap

theorem hamiltonianEvolution_eq_real_smul_exp (H : Matrix I I ℂ) (t : ℝ) :
    HamiltonianEvolution H t = NormedSpace.exp (t • ((-Complex.I) • H)) := by
  unfold HamiltonianEvolution
  congr 1
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]
  ring

theorem hamiltonianEvolution_hasDerivAt_right (H : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (HamiltonianEvolution H) (HamiltonianEvolution H t * ((-Complex.I) • H)) t := by
  have h : (HamiltonianEvolution H) = fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H)) :=
    funext (hamiltonianEvolution_eq_real_smul_exp H)
  rw [h]
  exact hasDerivAt_exp_smul_const ((-Complex.I) • H) t

theorem hamiltonianEvolution_hasDerivAt_left (H : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (HamiltonianEvolution H) (((-Complex.I) • H) * HamiltonianEvolution H t) t := by
  have h : (HamiltonianEvolution H) = fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H)) :=
    funext (hamiltonianEvolution_eq_real_smul_exp H)
  rw [h]
  exact hasDerivAt_exp_smul_const' ((-Complex.I) • H) t

theorem hamiltonianEvolution_conjTranspose {H : Matrix I I ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (HamiltonianEvolution H t)ᴴ = HamiltonianEvolution H (-t) := by
  unfold HamiltonianEvolution
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp [RCLike.star_def]

theorem hamiltonianEvolution_comm_gen (H : Matrix I I ℂ) (t : ℝ) :
    H * HamiltonianEvolution H t = HamiltonianEvolution H t * H := by
  unfold HamiltonianEvolution
  exact ((Commute.refl H).smul_right (-Complex.I * (t : ℂ))).exp_right.eq

theorem hamiltonianEvolution_mul_conjTranspose {H : Matrix I I ℂ} (hH : H.IsHermitian) (t : ℝ) :
    HamiltonianEvolution H t * (HamiltonianEvolution H t)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (hamiltonianEvolution_unitary hH t)

theorem hamiltonianEvolution_conjTranspose_mul {H : Matrix I I ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (HamiltonianEvolution H t)ᴴ * HamiltonianEvolution H t = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (hamiltonianEvolution_unitary hH t)

/-- For Hermitian matrices `ρ, A, O`, the quantity `i Tr(ρ [A, O])` is purely real. -/
theorem commutator_trace_im_eq_zero {ρ A O : Matrix I I ℂ}
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) (hO : O.IsHermitian) :
    (Complex.I * (ρ * comm A O).trace).im = 0 := by
  have hconj : star (Complex.I * (ρ * comm A O).trace) = Complex.I * (ρ * comm A O).trace := by
    rw [star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def,
      ← Matrix.trace_conjTranspose]
    have hct : (ρ * comm A O)ᴴ = -(comm A O * ρ) := by
      unfold comm
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hρ.eq, hA.eq, hO.eq, ← neg_sub, Matrix.neg_mul]
    rw [hct, Matrix.trace_neg, Matrix.trace_mul_comm]
    ring
  have hre : (star (Complex.I * (ρ * comm A O).trace)).im =
      (Complex.I * (ρ * comm A O).trace).im := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at hre
  linarith

theorem abs_re_commutator_trace_eq_norm {ρ A O : Matrix I I ℂ}
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) (hO : O.IsHermitian) :
    |(Complex.I * (ρ * comm A O).trace).re| = ‖(ρ * comm A O).trace‖ := by
  set z : ℂ := Complex.I * (ρ * comm A O).trace
  have him : z.im = 0 := commutator_trace_im_eq_zero hρ hA hO
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  calc |z.re| = ‖(z.re : ℂ)‖ := (Complex.norm_real z.re).symm
    _ = ‖z‖ := by rw [← hz]
    _ = ‖(ρ * comm A O).trace‖ := by simp [z]

/-- Real-valued expectation cost `C(U) = Re(Tr(U ρ₀ Uᴴ O))` (Eq. A.3). -/
def circuitCost (U ρ₀ O : Matrix I I ℂ) : ℝ :=
  ((U * ρ₀ * Uᴴ * O).trace).re

/-- Parameter update replacing coordinate `(n, m)` by `s`. -/
def updateParam {D M : ℕ} (θ : Fin D → Fin M → ℝ) (n : Fin D) (m : Fin M) (s : ℝ) :
    Fin D → Fin M → ℝ :=
  fun i j => if i = n ∧ j = m then s else θ i j

/-- Single commuting layer unitary `U_i(θ) = ∏←_j exp(-i θ_{i,j} G_{i,j})`. -/
noncomputable def layerUnitary {D M : ℕ} (gen : Fin D → Fin M → Matrix I I ℂ)
    (θ : Fin D → Fin M → ℝ) (i : Fin D) : Matrix I I ℂ :=
  finProdLeft (fun j : Fin M => HamiltonianEvolution (gen i j) (θ i j))

/-- Corrected upper split `U_A = ∏←_{i > n} U_i` (strictly above layer `n`, no double-counting). -/
noncomputable def splitUA {D M : ℕ} (gen : Fin D → Fin M → Matrix I I ℂ)
    (θ : Fin D → Fin M → ℝ) (n : Fin D) : Matrix I I ℂ :=
  finProdAbove (layerUnitary gen θ) n

/-- Corrected lower split `U_B = ∏←_{i ≤ n} U_i` (up to and including layer `n`). -/
noncomputable def splitUB {D M : ℕ} (gen : Fin D → Fin M → Matrix I I ℂ)
    (θ : Fin D → Fin M → ℝ) (n : Fin D) : Matrix I I ℂ :=
  finProdUpTo (layerUnitary gen θ) n

theorem layerUnitary_mem_unitaryGroup {D M : ℕ} (gen : Fin D → Fin M → Matrix I I ℂ)
    (θ : Fin D → Fin M → ℝ) (hH : ∀ i j, (gen i j).IsHermitian) (i : Fin D) :
    layerUnitary gen θ i ∈ Matrix.unitaryGroup I ℂ :=
  finProdLeft_mem_unitaryGroup _ fun j => hamiltonianEvolution_unitary (hH i j) (θ i j)

theorem splitUA_mem_unitaryGroup {D M : ℕ} (gen : Fin D → Fin M → Matrix I I ℂ)
    (θ : Fin D → Fin M → ℝ) (hH : ∀ i j, (gen i j).IsHermitian) (n : Fin D) :
    splitUA gen θ n ∈ Matrix.unitaryGroup I ℂ :=
  finProdAbove_mem_unitaryGroup _ n (layerUnitary_mem_unitaryGroup gen θ hH)

theorem splitUB_mem_unitaryGroup {D M : ℕ} (gen : Fin D → Fin M → Matrix I I ℂ)
    (θ : Fin D → Fin M → ℝ) (hH : ∀ i j, (gen i j).IsHermitian) (n : Fin D) :
    splitUB gen θ n ∈ Matrix.unitaryGroup I ℂ :=
  finProdUpTo_mem_unitaryGroup _ n (layerUnitary_mem_unitaryGroup gen θ hH)

/-- Differentiating `circuitCost (U s) ρ₀ O` along a smooth unitary path with `U' = U_A (-i G) U_B`. -/
theorem circuitCost_hasDerivAt_of_split {U : ℝ → Matrix I I ℂ} {t : ℝ}
    {U_A U_B G ρ₀ O : Matrix I I ℂ}
    (hG : G.IsHermitian)
    (hUt : U t = U_A * U_B)
    (hdU : HasDerivAt U (U_A * ((-Complex.I) • G) * U_B) t) :
    HasDerivAt (fun s => circuitCost (U s) ρ₀ O)
      ((Complex.I * (U_B * ρ₀ * U_Bᴴ * comm G (U_Aᴴ * O * U_A)).trace).re) t := by
  have hdU_star : HasDerivAt (fun s => (U s)ᴴ) (U_Bᴴ * (Complex.I • G) * U_Aᴴ) t := by
    have h1 := (conjTransposeCLM I).hasFDerivAt.comp_hasDerivAt t hdU
    have hct : (conjTransposeCLM I) (U_A * ((-Complex.I) • G) * U_B) =
        U_Bᴴ * (Complex.I • G) * U_Aᴴ := by
      change (U_A * ((-Complex.I) • G) * U_B)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hG.eq]
      simp [RCLike.star_def, Matrix.mul_assoc]
    exact h1.congr_deriv hct
  have hprod : HasDerivAt (fun s => U s * ρ₀ * (U s)ᴴ * O)
      (((U_A * ((-Complex.I) • G) * U_B) * ρ₀ * (U t)ᴴ +
        U t * ρ₀ * (U_Bᴴ * (Complex.I • G) * U_Aᴴ)) * O) t :=
    (((hdU.mul_const ρ₀).mul hdU_star).mul_const O)
  have htr := (traceReCLM I).hasFDerivAt.comp_hasDerivAt t hprod
  have halg :
      ((((U_A * ((-Complex.I) • G) * U_B) * ρ₀ * (U t)ᴴ +
          U t * ρ₀ * (U_Bᴴ * (Complex.I • G) * U_Aᴴ)) * O).trace) =
      Complex.I * (U_B * ρ₀ * U_Bᴴ * comm G (U_Aᴴ * O * U_A)).trace := by
    rw [hUt, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.trace_add]
    have ht1 : ((U_A * ((-Complex.I) • G) * U_B) * ρ₀ * (U_Bᴴ * U_Aᴴ) * O).trace =
        -Complex.I * (U_B * ρ₀ * U_Bᴴ * ((U_Aᴴ * O * U_A) * G)).trace := by
      have h1 : (U_A * ((-Complex.I) • G) * U_B) * ρ₀ * (U_Bᴴ * U_Aᴴ) * O =
          (-Complex.I) • (U_A * (G * (U_B * ρ₀ * U_Bᴴ * U_Aᴴ * O))) := by
        simp [Matrix.mul_assoc]
      rw [h1, Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc (U_A * (G * (U_B * ρ₀ * U_Bᴴ * U_Aᴴ * O))).trace
          = (G * (U_B * ρ₀ * U_Bᴴ * U_Aᴴ * O) * U_A).trace := Matrix.trace_mul_comm _ _
        _ = (G * (U_B * ρ₀ * U_Bᴴ * (U_Aᴴ * O * U_A))).trace := by simp [Matrix.mul_assoc]
        _ = (U_B * ρ₀ * U_Bᴴ * (U_Aᴴ * O * U_A) * G).trace := Matrix.trace_mul_comm _ _
        _ = (U_B * ρ₀ * U_Bᴴ * ((U_Aᴴ * O * U_A) * G)).trace := by simp [Matrix.mul_assoc]
    have ht2 : (U_A * U_B * ρ₀ * (U_Bᴴ * (Complex.I • G) * U_Aᴴ) * O).trace =
        Complex.I * (U_B * ρ₀ * U_Bᴴ * (G * (U_Aᴴ * O * U_A))).trace := by
      have h2 : U_A * U_B * ρ₀ * (U_Bᴴ * (Complex.I • G) * U_Aᴴ) * O =
          Complex.I • (U_A * (U_B * ρ₀ * U_Bᴴ * G * U_Aᴴ * O)) := by
        simp [Matrix.mul_assoc]
      rw [h2, Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc (U_A * (U_B * ρ₀ * U_Bᴴ * G * U_Aᴴ * O)).trace
          = (U_B * ρ₀ * U_Bᴴ * G * U_Aᴴ * O * U_A).trace := Matrix.trace_mul_comm _ _
        _ = (U_B * ρ₀ * U_Bᴴ * (G * (U_Aᴴ * O * U_A))).trace := by simp [Matrix.mul_assoc]
    rw [ht1, ht2]
    unfold comm
    rw [Matrix.mul_sub, Matrix.trace_sub]
    ring
  exact htr.congr_deriv (by
    change ((((U_A * ((-Complex.I) • G) * U_B) * ρ₀ * (U t)ᴴ +
      U t * ρ₀ * (U_Bᴴ * (Complex.I • G) * U_Aᴴ)) * O).trace).re = _
    rw [halg])

/-- **Exact Calculus Derivative of Parameterized Commuting-Layer Circuit (Corrected Eq. A.4)**:
With the non-overlapping layer split `U_A = ∏_{i > n} U_i` and `U_B = ∏_{i ≤ n} U_i`,
`∂C/∂θ_{n,m} = Re(i Tr(U_B ρ₀ U_Bᴴ [G_{n,m}, U_Aᴴ O U_A]))`. -/
theorem parameterizedCircuit_cost_hasDerivAt {D M : ℕ}
    (gen : Fin D → Fin M → Matrix I I ℂ) (θ : Fin D → Fin M → ℝ)
    (ρ₀ O : Matrix I I ℂ) (n : Fin D) (m : Fin M)
    (hH : ∀ i j, (gen i j).IsHermitian)
    (hcomm : ∀ i j k, gen i j * gen i k = gen i k * gen i j) :
    HasDerivAt (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O)
      ((Complex.I * (splitUB gen θ n * ρ₀ * (splitUB gen θ n)ᴴ *
        comm (gen n m) ((splitUA gen θ n)ᴴ * O * splitUA gen θ n)).trace).re) (θ n m) := by
  let U : ℝ → Matrix I I ℂ := fun s => parameterizedCircuit gen (updateParam θ n m s)
  have hupdate_self : updateParam θ n m (θ n m) = θ := by
    funext i j; simp [updateParam]
    intro hi hj; subst hi; subst hj; rfl
  have hUt : U (θ n m) = splitUA gen θ n * splitUB gen θ n := by
    dsimp [U]; rw [hupdate_self]
    exact finProdLeft_eq_above_mul_upTo (layerUnitary gen θ) n
  have hlayer_deriv : HasDerivAt (fun s => layerUnitary gen (updateParam θ n m s) n)
      (((-Complex.I) • gen n m) * layerUnitary gen θ n) (θ n m) := by
    let rest : Matrix I I ℂ :=
      HamiltonianEvolution (∑ j ∈ Finset.univ.erase m, (θ n j : ℂ) • gen n j) 1
    have hfact : ∀ s : ℝ, layerUnitary gen (updateParam θ n m s) n =
        HamiltonianEvolution (gen n m) s * rest := by
      intro s
      unfold layerUnitary
      rw [finProdLeft_hamiltonianEvolution_eq_sum _ _ (hcomm n)]
      have hsum : (∑ j : Fin M, (updateParam θ n m s n j : ℂ) • gen n j) =
          (s : ℂ) • gen n m + ∑ j ∈ Finset.univ.erase m, (θ n j : ℂ) • gen n j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        congr 1
        · simp [updateParam]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≠ m := Finset.ne_of_mem_erase hj
          simp [updateParam, hjm]
      rw [hsum]
      unfold rest HamiltonianEvolution
      have hc : Commute ((-Complex.I * (s : ℂ)) • gen n m)
          ((-Complex.I * ((1 : ℝ) : ℂ)) • ∑ j ∈ Finset.univ.erase m, (θ n j : ℂ) • gen n j) := by
        unfold Commute SemiconjBy
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
          smul_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcomm n m j]
        congr 1; ring
      rw [← Matrix.exp_add_of_commute _ _ hc]
      congr 1
      simp only [Complex.ofReal_one, mul_one, smul_add, smul_smul]
    have hfun : (fun s => layerUnitary gen (updateParam θ n m s) n) =
        fun s => HamiltonianEvolution (gen n m) s * rest := funext hfact
    rw [hfun]
    have hd := (hamiltonianEvolution_hasDerivAt_left (gen n m) (θ n m)).mul_const rest
    have h0 : HamiltonianEvolution (gen n m) (θ n m) * rest = layerUnitary gen θ n := by
      rw [← hfact (θ n m), hupdate_self]
    simpa [Matrix.mul_assoc, h0] using hd
  have hU_eq : ∀ s : ℝ, U s = splitUA gen θ n *
      layerUnitary gen (updateParam θ n m s) n * finProdBelow (layerUnitary gen θ) n := by
    intro s
    change finProdLeft (layerUnitary gen (updateParam θ n m s)) = _
    rw [finProdLeft_split _ n]
    have habove : finProdAbove (layerUnitary gen (updateParam θ n m s)) n = splitUA gen θ n := by
      unfold finProdAbove splitUA
      congr 2
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_drop, List.getElem_ofFn]
      unfold layerUnitary
      congr 1; funext j
      have hne : (⟨n.val + 1 + k, by simp at hk1; omega⟩ : Fin D) ≠ n := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp [updateParam, hne]
    have hbelow : finProdBelow (layerUnitary gen (updateParam θ n m s)) n =
        finProdBelow (layerUnitary gen θ) n := by
      unfold finProdBelow
      congr 2
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_ofFn]
      unfold layerUnitary
      congr 1; funext j
      have hne : (⟨k, by simp at hk1; omega⟩ : Fin D) ≠ n := by
        intro heq; have := congrArg Fin.val heq; simp at hk1; dsimp at this; omega
      simp [updateParam, hne]
    rw [habove, hbelow]
  have hdU : HasDerivAt U (splitUA gen θ n * ((-Complex.I) • gen n m) * splitUB gen θ n) (θ n m) := by
    have hfun : U = fun s => splitUA gen θ n *
        layerUnitary gen (updateParam θ n m s) n * finProdBelow (layerUnitary gen θ) n :=
      funext hU_eq
    rw [hfun]
    have hd := (hlayer_deriv.const_mul (splitUA gen θ n)).mul_const (finProdBelow (layerUnitary gen θ) n)
    have hB : layerUnitary gen θ n * finProdBelow (layerUnitary gen θ) n = splitUB gen θ n :=
      (finProdUpTo_eq (layerUnitary gen θ) n).symm
    simpa [Matrix.mul_assoc, hB] using hd
  exact circuitCost_hasDerivAt_of_split (hH n m) hUt hdU

/-- Exact `deriv` form of the parameterized circuit gradient (Corrected Eq. A.4). -/
theorem parameterizedCircuit_cost_deriv_eq {D M : ℕ}
    (gen : Fin D → Fin M → Matrix I I ℂ) (θ : Fin D → Fin M → ℝ)
    (ρ₀ O : Matrix I I ℂ) (n : Fin D) (m : Fin M)
    (hH : ∀ i j, (gen i j).IsHermitian)
    (hcomm : ∀ i j k, gen i j * gen i k = gen i k * gen i j) :
    deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O) (θ n m) =
      (Complex.I * (splitUB gen θ n * ρ₀ * (splitUB gen θ n)ᴴ *
        comm (gen n m) ((splitUA gen θ n)ᴴ * O * splitUA gen θ n)).trace).re :=
  (parameterizedCircuit_cost_hasDerivAt gen θ ρ₀ O n m hH hcomm).deriv

/-- At `θ = 0`, the exact circuit gradient equals `Re(i Tr(ρ₀ [G_{n,m}, O]))`, with magnitude
`‖Tr(ρ₀ [G_{n,m}, O])‖`. -/
theorem parameterizedCircuit_cost_deriv_at_zero {D M : ℕ}
    (gen : Fin D → Fin M → Matrix I I ℂ)
    (ρ₀ O : Matrix I I ℂ) (n : Fin D) (m : Fin M)
    (hH : ∀ i j, (gen i j).IsHermitian)
    (hcomm : ∀ i j k, gen i j * gen i k = gen i k * gen i j) :
    deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam (fun _ _ => 0) n m s)) ρ₀ O) 0 =
      (Complex.I * (ρ₀ * comm (gen n m) O).trace).re := by
  have h := parameterizedCircuit_cost_deriv_eq gen (fun _ _ => 0) ρ₀ O n m hH hcomm
  have hlayer0 : ∀ i : Fin D, layerUnitary gen (fun _ _ => 0) i = 1 := by
    intro i
    unfold layerUnitary
    rw [finProdLeft_hamiltonianEvolution_eq_sum _ _ (hcomm i)]
    simp [HamiltonianEvolution]
  have hlist_one : ∀ l : List (Matrix I I ℂ), (∀ x ∈ l, x = 1) → l.prod = 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.prod_cons, hl a List.mem_cons_self, Matrix.one_mul]
      exact ih fun x hx => hl x (List.mem_cons_of_mem a hx)
  have hUA : splitUA gen (fun _ _ => 0) n = 1 := by
    unfold splitUA finProdAbove
    apply hlist_one
    intro x hx
    have hx1 := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx1
    exact hlayer0 i
  have hUB : splitUB gen (fun _ _ => 0) n = 1 := by
    unfold splitUB finProdUpTo
    apply hlist_one
    intro x hx
    have hx1 := List.mem_of_mem_take (List.mem_reverse.mp hx)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx1
    exact hlayer0 i
  simpa [hUA, hUB] using h

/-! ### Unconditional Concrete Lemma A.1 (Eqs. A.5–A.10) -/

/-- Concrete two-time effective gradient function `A(t₁, t₂)` (Eq. A.6). -/
noncomputable def twoTimeGrad (ρ₀ G O H_A H_B : Matrix I I ℂ) (t₁ t₂ : ℝ) : ℝ :=
  (Complex.I * (HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ *
    comm G ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)).trace).re

/-- Exact `t₁`-derivative of `A(t₁, tB)` (Eq. A.9). -/
theorem twoTimeGrad_hasDerivAt_left (ρ₀ G O H_A H_B : Matrix I I ℂ)
    (hHA : H_A.IsHermitian) (t₁ tB : ℝ) :
    HasDerivAt (fun s => twoTimeGrad ρ₀ G O H_A H_B s tB)
      ((-((HamiltonianEvolution H_B tB * ρ₀ * (HamiltonianEvolution H_B tB)ᴴ *
        comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁))).trace)).re)
      t₁ := by
  let ρtB := HamiltonianEvolution H_B tB * ρ₀ * (HamiltonianEvolution H_B tB)ᴴ
  have hd_star : HasDerivAt (fun s => (HamiltonianEvolution H_A s)ᴴ)
      ((Complex.I • H_A) * (HamiltonianEvolution H_A t₁)ᴴ) t₁ := by
    have h1 := (conjTransposeCLM I).hasFDerivAt.comp_hasDerivAt t₁
      (hamiltonianEvolution_hasDerivAt_right H_A t₁)
    have hct : (conjTransposeCLM I) (HamiltonianEvolution H_A t₁ * ((-Complex.I) • H_A)) =
        (Complex.I • H_A) * (HamiltonianEvolution H_A t₁)ᴴ := by
      change (HamiltonianEvolution H_A t₁ * ((-Complex.I) • H_A))ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hHA.eq]
      simp [RCLike.star_def]
    exact h1.congr_deriv hct
  have hd_O : HasDerivAt
      (fun s => (HamiltonianEvolution H_A s)ᴴ * O * HamiltonianEvolution H_A s)
      (Complex.I • comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)) t₁ := by
    have h1 := (hd_star.mul_const O).mul (hamiltonianEvolution_hasDerivAt_right H_A t₁)
    refine h1.congr_deriv ?_
    unfold comm
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
    simp only [neg_smul]
    abel
  let L : Matrix I I ℂ →L[ℝ] ℝ :=
    (traceReCLM I).comp
      ({ toFun := fun X => Complex.I • (ρtB * comm G X)
         map_add' := fun X Y => by
           unfold comm
           rw [Matrix.mul_add G X Y, Matrix.add_mul X Y G]
           have h : G * X + G * Y - (X * G + Y * G) = (G * X - X * G) + (G * Y - Y * G) := by abel
           rw [h, Matrix.mul_add, smul_add]
         map_smul' := fun r X => by
           unfold comm
           change Complex.I • (ρtB * (G * (r • X) - (r • X) * G)) =
             r • (Complex.I • (ρtB * (G * X - X * G)))
           rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, smul_comm] } :
        Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ).toContinuousLinearMap
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t₁ hd_O
  have hval : L (Complex.I • comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)) =
      (-((ρtB * comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁))).trace)).re := by
    change ((Complex.I • (ρtB * comm G (Complex.I • comm H_A _))).trace).re = _
    have hcomm_smul : comm G (Complex.I • comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)) =
        Complex.I • comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)) := by
      unfold comm
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [hcomm_smul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.trace_neg]
  have hfun : (L ∘ fun s => (HamiltonianEvolution H_A s)ᴴ * O * HamiltonianEvolution H_A s) =
      fun s => twoTimeGrad ρ₀ G O H_A H_B s tB := by
    funext s
    change ((Complex.I • (ρtB * comm G ((HamiltonianEvolution H_A s)ᴴ * O * HamiltonianEvolution H_A s))).trace).re = _
    rw [Matrix.trace_smul, smul_eq_mul]
    rfl
  rw [hfun] at hcomp
  exact hcomp.congr_deriv hval

/-- Exact `t₂`-derivative of `A(0, t₂)` (Eq. A.8). -/
theorem twoTimeGrad_hasDerivAt_right (ρ₀ G O H_A H_B : Matrix I I ℂ)
    (hHB : H_B.IsHermitian) (t₂ : ℝ) :
    HasDerivAt (fun s => twoTimeGrad ρ₀ G O H_A H_B 0 s)
      (((HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ *
        comm (comm G O) H_B).trace).re) t₂ := by
  have hd_star : HasDerivAt (fun s => (HamiltonianEvolution H_B s)ᴴ)
      ((HamiltonianEvolution H_B t₂)ᴴ * (Complex.I • H_B)) t₂ := by
    have h1 := (conjTransposeCLM I).hasFDerivAt.comp_hasDerivAt t₂
      (hamiltonianEvolution_hasDerivAt_left H_B t₂)
    have hct : (conjTransposeCLM I) (((-Complex.I) • H_B) * HamiltonianEvolution H_B t₂) =
        (HamiltonianEvolution H_B t₂)ᴴ * (Complex.I • H_B) := by
      change (((-Complex.I) • H_B) * HamiltonianEvolution H_B t₂)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hHB.eq]
      simp [RCLike.star_def]
    exact h1.congr_deriv hct
  have hd_ρ : HasDerivAt
      (fun s => HamiltonianEvolution H_B s * ρ₀ * (HamiltonianEvolution H_B s)ᴴ)
      ((-Complex.I) • comm H_B (HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ)) t₂ := by
    have h1 := ((hamiltonianEvolution_hasDerivAt_left H_B t₂).mul_const ρ₀).mul hd_star
    refine h1.congr_deriv ?_
    unfold comm
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
    simp only [neg_smul, sub_neg_eq_add]
  let L : Matrix I I ℂ →L[ℝ] ℝ :=
    (traceReCLM I).comp
      ({ toFun := fun X => Complex.I • (X * comm G O)
         map_add' := fun X Y => by rw [Matrix.add_mul, smul_add]
         map_smul' := fun r X => by
           change Complex.I • ((r • X) * comm G O) = r • (Complex.I • (X * comm G O))
           rw [Matrix.smul_mul, smul_comm] } :
        Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ).toContinuousLinearMap
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t₂ hd_ρ
  have hval : L ((-Complex.I) • comm H_B (HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ)) =
      ((HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ * comm (comm G O) H_B).trace).re := by
    change ((Complex.I • (((-Complex.I) • comm H_B _) * comm G O)).trace).re = _
    rw [Matrix.smul_mul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    congr 1
    set ρt := HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ
    set C := comm G O
    change ((H_B * ρt - ρt * H_B) * C).trace = (ρt * (C * H_B - H_B * C)).trace
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    · calc (H_B * ρt * C).trace
          = (H_B * (ρt * C)).trace := by simp [Matrix.mul_assoc]
        _ = (ρt * C * H_B).trace := Matrix.trace_mul_comm _ _
        _ = (ρt * (C * H_B)).trace := by simp [Matrix.mul_assoc]
    · simp [Matrix.mul_assoc]
  have hfun : (L ∘ fun s => HamiltonianEvolution H_B s * ρ₀ * (HamiltonianEvolution H_B s)ᴴ) =
      fun s => twoTimeGrad ρ₀ G O H_A H_B 0 s := by
    funext s
    change ((Complex.I • ((HamiltonianEvolution H_B s * ρ₀ * (HamiltonianEvolution H_B s)ᴴ) * comm G O)).trace).re = _
    rw [Matrix.trace_smul, smul_eq_mul]
    simp [twoTimeGrad, HamiltonianEvolution]
  rw [hfun] at hcomp
  exact hcomp.congr_deriv hval

/-- **Unconditional Concrete Lemma A.1 (Eqs. A.5–A.10)**:
Discharges all calculus and derivative-bound hypotheses of `lemmaA1_gradient_perturbation_bound`
from first principles for any density matrix `ρ₀`, Hermitian `G, O, H_A, H_B`, and `tA, tB ≥ 0`. -/
theorem concrete_lemmaA1_gradient_perturbation_bound
    (ρ₀ G O H_A H_B : Matrix I I ℂ) {tA tB : ℝ}
    (hρ_psd : ρ₀.PosSemidef) (hρ_tr : ρ₀.trace = 1)
    (hG : G.IsHermitian) (hO : O.IsHermitian)
    (hHA : H_A.IsHermitian) (hHB : H_B.IsHermitian)
    (htA : 0 ≤ tA) (htB : 0 ≤ tB) :
    let K := max ‖H_B‖ ‖comm H_A O‖
    let Q := max ‖comm G O‖ ‖G‖
    |twoTimeGrad ρ₀ G O H_A H_B tA tB - twoTimeGrad ρ₀ G O H_A H_B 0 0| ≤
      2 * K * Q * (tA + tB) ∧
    (2 * K * Q * (tA + tB) ≤ ‖(ρ₀ * comm G O).trace‖ / 2 →
      ‖(ρ₀ * comm G O).trace‖ / 2 ≤ |twoTimeGrad ρ₀ G O H_A H_B tA tB|) := by
  dsimp only
  set K := max ‖H_B‖ ‖comm H_A O‖
  set Q := max ‖comm G O‖ ‖G‖
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (le_max_left _ _)
  have hQ : 0 ≤ Q := le_trans (norm_nonneg _) (le_max_left _ _)
  let d1 : ℝ → ℝ → ℝ := fun t₁ t₂ =>
    (-((HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ *
      comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁))).trace)).re
  let d2 : ℝ → ℝ → ℝ := fun _ t₂ =>
    ((HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ *
      comm (comm G O) H_B).trace).re
  have hmain := lemmaA1_gradient_perturbation_bound (twoTimeGrad ρ₀ G O H_A H_B) d1 d2
    htA htB hK hQ
    (fun t₁ _ => (twoTimeGrad_hasDerivAt_left ρ₀ G O H_A H_B hHA t₁ tB).continuousAt.continuousWithinAt)
    (fun t₁ _ => twoTimeGrad_hasDerivAt_left ρ₀ G O H_A H_B hHA t₁ tB)
    (fun t₁ _ => by
      dsimp [d1]
      have hρtB := density_conj_unitary hρ_psd hρ_tr (hamiltonianEvolution_unitary hHB tB)
      have hre_le : |(-((HamiltonianEvolution H_B tB * ρ₀ * (HamiltonianEvolution H_B tB)ᴴ *
          comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁))).trace)).re| ≤
          ‖(HamiltonianEvolution H_B tB * ρ₀ * (HamiltonianEvolution H_B tB)ᴴ *
            comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁))).trace‖ := by
        rw [Complex.neg_re, abs_neg]
        exact Complex.abs_re_le_norm _
      have htr_le := concreteOpNorm_trace_density_le hρtB.1 hρtB.2
        (comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)))
      have hcomm1 : ‖comm G (comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁))‖ ≤
          2 * ‖G‖ * ‖comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)‖ :=
        (concreteMatrixOpNorm I).comm_le G _
      have hcomm_conj :
          comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁) =
          (HamiltonianEvolution H_A t₁)ᴴ * comm H_A O * HamiltonianEvolution H_A t₁ := by
        have hcL : H_A * (HamiltonianEvolution H_A t₁)ᴴ = (HamiltonianEvolution H_A t₁)ᴴ * H_A := by
          rw [hamiltonianEvolution_conjTranspose hHA]
          exact hamiltonianEvolution_comm_gen H_A (-t₁)
        have hcR : H_A * HamiltonianEvolution H_A t₁ = HamiltonianEvolution H_A t₁ * H_A :=
          hamiltonianEvolution_comm_gen H_A t₁
        unfold comm
        rw [Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc H_A (HamiltonianEvolution H_A t₁)ᴴ, hcL]
        simp only [Matrix.mul_assoc, ← hcR]
      have hU_mem := hamiltonianEvolution_unitary hHA t₁
      have hU_star : (HamiltonianEvolution H_A t₁)ᴴ ∈ Matrix.unitaryGroup I ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp hU_mem
      have hcomm_norm :
          ‖comm H_A ((HamiltonianEvolution H_A t₁)ᴴ * O * HamiltonianEvolution H_A t₁)‖ = ‖comm H_A O‖ := by
        rw [hcomm_conj]
        exact concreteOpNorm_unitary_mul_inv hU_star hU_mem (comm H_A O)
      have hGQ : ‖G‖ ≤ Q := le_max_right _ _
      have hHK : ‖comm H_A O‖ ≤ K := le_max_right _ _
      have hstep : 2 * ‖G‖ * ‖comm H_A O‖ ≤ 2 * K * Q := by
        have h1 : ‖G‖ * ‖comm H_A O‖ ≤ Q * K :=
          mul_le_mul hGQ hHK (norm_nonneg _) hQ
        nlinarith
      exact hre_le.trans (htr_le.trans (by rw [hcomm_norm] at hcomm1; exact hcomm1.trans hstep)))
    (fun t₂ _ => (twoTimeGrad_hasDerivAt_right ρ₀ G O H_A H_B hHB t₂).continuousAt.continuousWithinAt)
    (fun t₂ _ => twoTimeGrad_hasDerivAt_right ρ₀ G O H_A H_B hHB t₂)
    (fun t₂ _ => by
      dsimp [d2]
      have hρt2 := density_conj_unitary hρ_psd hρ_tr (hamiltonianEvolution_unitary hHB t₂)
      have hre_le : |((HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ *
          comm (comm G O) H_B).trace).re| ≤
          ‖(HamiltonianEvolution H_B t₂ * ρ₀ * (HamiltonianEvolution H_B t₂)ᴴ *
            comm (comm G O) H_B).trace‖ := Complex.abs_re_le_norm _
      have htr_le := concreteOpNorm_trace_density_le hρt2.1 hρt2.2 (comm (comm G O) H_B)
      have hcomm1 : ‖comm (comm G O) H_B‖ ≤ 2 * ‖comm G O‖ * ‖H_B‖ :=
        (concreteMatrixOpNorm I).comm_le _ _
      have hHK : ‖H_B‖ ≤ K := le_max_left _ _
      have hGQ : ‖comm G O‖ ≤ Q := le_max_left _ _
      have hstep : 2 * ‖comm G O‖ * ‖H_B‖ ≤ 2 * K * Q := by
        have h1 : ‖comm G O‖ * ‖H_B‖ ≤ Q * K :=
          mul_le_mul hGQ hHK (norm_nonneg _) hQ
        nlinarith
      exact hre_le.trans (htr_le.trans (hcomm1.trans hstep)))
  have hA00 : |twoTimeGrad ρ₀ G O H_A H_B 0 0| = ‖(ρ₀ * comm G O).trace‖ := by
    have h0 : twoTimeGrad ρ₀ G O H_A H_B 0 0 = (Complex.I * (ρ₀ * comm G O).trace).re := by
      simp [twoTimeGrad, HamiltonianEvolution]
    rw [h0]
    exact abs_re_commutator_trace_eq_norm hρ_psd.isHermitian hG hO
  rw [hA00] at hmain
  exact hmain

end CalculusGradientAndLemmaA1

/-! ## Section 4: Unconditional First- & Second-Order Magnus / Trotter Bounds (Lemma A.2, `c003`/`c004`) -/

section UnconditionalMagnusTrotter

variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def fmExp (X : Matrix I I ℂ) (s : ℝ) : Matrix I I ℂ :=
  NormedSpace.exp (s • X)

private theorem fmExp_line (H : Matrix I I ℂ) (t s : ℝ) :
    fmExp ((-Complex.I * (t : ℂ)) • H) s = HamiltonianEvolution H (s * t) := by
  unfold fmExp HamiltonianEvolution
  congr 1; ext i j
  simp [Matrix.smul_apply, Complex.real_smul]; ring

private theorem fmExp_inverse (X : Matrix I I ℂ) (s : ℝ) :
    fmExp X (-s) * fmExp X s = 1 := by
  unfold fmExp
  rw [neg_smul, ← Matrix.exp_add_of_commute _ _ ((Commute.refl (s • X)).neg_left),
    neg_add_cancel, NormedSpace.exp_zero]

private theorem fmExp_back_deriv (X : Matrix I I ℂ) (s : ℝ) :
    HasDerivAt (fun u => fmExp X (1 - u)) (-(fmExp X (1 - s) * X)) s := by
  have hi : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
    simpa using! (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  convert! (hasDerivAt_exp_smul_const X (1 - s)).scomp s hi using 1
  simp [fmExp]

private theorem fmExp_neg_deriv (X : Matrix I I ℂ) (s : ℝ) :
    HasDerivAt (fun u => fmExp X (-u)) (-(X * fmExp X (-s))) s := by
  convert! (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (-s)).scomp s (hasDerivAt_id s).neg using 1
  simp [fmExp]

private theorem fmConjugate_deriv (X Y : Matrix I I ℂ) (s : ℝ) :
    HasDerivAt (fun u => fmExp X u * Y * fmExp X (-u))
      (fmExp X s * comm X Y * fmExp X (-s)) s := by
  convert! ((hasDerivAt_exp_smul_const X s).mul_const Y).mul (fmExp_neg_deriv X s) using 1
  unfold comm fmExp
  noncomm_ring

/-- First- and second-order Taylor remainder bounds for unitary exponential conjugation on any
finite index type `I`. -/
private theorem fintype_conjugate_commutator_bounds (X Y : Matrix I I ℂ)
    (hX : ∀ s : ℝ, ‖fmExp X s‖ ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fmExp X s * Y * fmExp X (-s) - Y‖ ≤ s * ‖comm X Y‖ ∧
      ‖fmExp X s * Y * fmExp X (-s) - Y - s • comm X Y‖ ≤
        s ^ 2 / 2 * ‖comm X (comm X Y)‖ := by
  have hlin (Z : Matrix I I ℂ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖fmExp X s * Z * fmExp X (-s) - Z‖ ≤ s * ‖comm X Z‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u (_ : u ∈ Icc (0 : ℝ) 1) => (fmConjugate_deriv X Z u).hasDerivWithinAt)
      (fun u (_ : u ∈ Ico (0 : ℝ) 1) => l2_norm_sandwich_le _ _ _ (hX u) (hX (-u))) s hs
    simpa [fmExp, mul_comm] using! h
  have hder (s : ℝ) : HasDerivAt
      (fun u => fmExp X u * Y * fmExp X (-u) - Y - u • comm X Y)
      (fmExp X s * comm X Y * fmExp X (-s) - comm X Y) s := by
    simpa only [id_eq, one_smul] using!
      ((fmConjugate_deriv X Y s).sub_const Y).sub ((hasDerivAt_id s).smul_const (comm X Y))
  intro s hs
  refine ⟨hlin Y s hs, ?_⟩
  have hbound : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖fmExp X u * Y * fmExp X (-u) - Y - u • comm X Y‖ ≤
        u ^ 2 / 2 * ‖comm X (comm X Y)‖ := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun u => fmExp X u * Y * fmExp X (-u) - Y - u • comm X Y)
      (f' := fun u => fmExp X u * comm X Y * fmExp X (-u) - comm X Y)
      (B := fun u => u ^ 2 / 2 * ‖comm X (comm X Y)‖)
      (B' := fun u => u * ‖comm X (comm X Y)‖)
      (fun u _ => (hder u).continuousAt.continuousWithinAt)
      (fun u _ => (hder u).hasDerivWithinAt) (by simp [fmExp]) ?_
      (fun u hu => hlin (comm X Y) u ⟨hu.1, hu.2.le⟩)
    intro u
    convert! ((hasDerivAt_id u).pow 2).mul_const (‖comm X (comm X Y)‖ / 2) using 1
    · ext x; dsimp; ring
    · dsimp; ring
  exact hbound s hs

private theorem comm_scaled (A B : Matrix I I ℂ) (a b : ℂ) :
    comm (a • A) (b • B) = (a * b) • comm A B := by
  unfold comm
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  rw [mul_comm b a]

/-- **Unconditional Two-Term Lie–Trotter Bound (Arbitrary `Fintype I`)**:
For Hermitian `A, B`, `‖exp(-i B) exp(-i A) - exp(-i (A + B))‖ ≤ (1 / 2) * ‖[B, A]‖`. -/
theorem fintype_lie_two_term (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖HamiltonianEvolution B 1 * HamiltonianEvolution A 1 - HamiltonianEvolution (A + B) 1‖ ≤
      (1 / 2 : ℝ) * ‖comm B A‖ := by
  let c : ℂ := -Complex.I * ((1 : ℝ) : ℂ)
  let X : Matrix I I ℂ := c • A
  let Y : Matrix I I ℂ := c • B
  have hn (H : Matrix I I ℂ) (hH : H.IsHermitian) (s : ℝ) : ‖fmExp (c • H) s‖ ≤ 1 := by
    rw [fmExp_line]
    exact l2_norm_unitary_le_one (hamiltonianEvolution_unitary hH _)
  have hz : X + Y = c • (A + B) := (smul_add _ _ _).symm
  have hZ : ∀ s : ℝ, ‖fmExp (X + Y) s‖ ≤ 1 := fun s => by rw [hz]; exact hn _ (hA.add hB) s
  let f : ℝ → Matrix I I ℂ := fun s => fmExp (X + Y) (1 - s) * fmExp Y s * fmExp X s
  let d : ℝ → Matrix I I ℂ := fun s =>
    fmExp (X + Y) (1 - s) * (fmExp Y s * X - X * fmExp Y s) * fmExp X s
  have hd (s : ℝ) : HasDerivAt f (d s) s := by
    convert! ((fmExp_back_deriv (X + Y) s).mul (hasDerivAt_exp_smul_const' Y s)).mul
      (hasDerivAt_exp_smul_const' X s) using 1
    dsimp [f, d, fmExp]
    noncomm_ring
  have hdn (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖d s‖ ≤ s * ‖comm Y X‖ := by
    have hc : fmExp Y s * X - X * fmExp Y s =
        (fmExp Y s * X * fmExp Y (-s) - X) * fmExp Y s := by
      rw [sub_mul, Matrix.mul_assoc (fmExp Y s * X), fmExp_inverse, Matrix.mul_one]
    dsimp [d]
    calc ‖fmExp (X + Y) (1 - s) * (fmExp Y s * X - X * fmExp Y s) * fmExp X s‖
        ≤ ‖fmExp Y s * X - X * fmExp Y s‖ := l2_norm_sandwich_le _ _ _ (hZ _) (hn A hA _)
      _ ≤ ‖fmExp Y s * X * fmExp Y (-s) - X‖ := by
            rw [hc]
            exact (norm_mul_le _ _).trans
              ((mul_le_mul_of_nonneg_left (hn B hB s) (norm_nonneg _)).trans_eq (mul_one _))
      _ ≤ s * ‖comm Y X‖ := (fintype_conjugate_commutator_bounds Y X (hn B hB) s ⟨hs.1, hs.2.le⟩).1
  have hbound : ‖f 1 - f 0‖ ≤ (1 : ℝ) ^ 2 * ‖comm Y X‖ / 2 := by
    have hall : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s - f 0‖ ≤ s ^ 2 * ‖comm Y X‖ / 2 := by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s => f s - f 0) (f' := d)
        (B := fun s => s ^ 2 * ‖comm Y X‖ / 2) (B' := fun s => s * ‖comm Y X‖)
        (fun s _ => ((hd s).sub_const _).continuousAt.continuousWithinAt)
        (fun s _ => ((hd s).sub_const _).hasDerivWithinAt) (by simp) ?_ hdn
      intro s
      convert! ((hasDerivAt_id s).pow 2).mul_const (‖comm Y X‖ / 2) using 1
      · ext u; dsimp; ring
      · dsimp; ring
    exact hall 1 ⟨zero_le_one, le_rfl⟩
  have hnorm_comm : ‖comm Y X‖ = ‖comm B A‖ := by
    rw [comm_scaled, norm_smul, norm_mul]
    simp [c]
  have hf1 : f 1 = HamiltonianEvolution B 1 * HamiltonianEvolution A 1 := by
    dsimp [f, Y, X]
    rw [sub_self, show fmExp (c • A + c • B) 0 = 1 by simp [fmExp], Matrix.one_mul,
      fmExp_line, fmExp_line, one_mul]
  have hf0 : f 0 = HamiltonianEvolution (A + B) 1 := by
    dsimp [f]
    rw [sub_zero, hz, fmExp_line, one_mul,
      show fmExp Y 0 = 1 by simp [fmExp], show fmExp X 0 = 1 by simp [fmExp],
      Matrix.mul_one, Matrix.mul_one]
  rw [hf1, hf0, hnorm_comm] at hbound
  linarith

/-- **Unconditional Symmetric Strang Bound (Arbitrary `Fintype I`)**:
`‖exp(-i A/2) exp(-i B) exp(-i A/2) - exp(-i(A + B))‖ ≤ (1/12)‖[B,[B,A]]‖ + (1/24)‖[A,[A,B]]‖`. -/
theorem fintype_strang_nested_commutator (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖HamiltonianEvolution A (1 / 2) * HamiltonianEvolution B 1 * HamiltonianEvolution A (1 / 2) -
        HamiltonianEvolution (A + B) 1‖ ≤
      (1 / 12 : ℝ) * ‖comm B (comm B A)‖ + (1 / 24 : ℝ) * ‖comm A (comm A B)‖ := by
  let c : ℂ := -Complex.I * ((1 : ℝ) : ℂ)
  let a : ℂ := -Complex.I * (((1 / 2 : ℝ) : ℂ))
  let T : Matrix I I ℂ := a • A
  let Y : Matrix I I ℂ := c • B
  have hT : ∀ s : ℝ, ‖fmExp T s‖ ≤ 1 := fun s => by
    change ‖fmExp ((-Complex.I * ((1 / 2 : ℝ) : ℂ)) • A) s‖ ≤ 1
    rw [fmExp_line]; exact l2_norm_unitary_le_one (hamiltonianEvolution_unitary hA _)
  have hY : ∀ s : ℝ, ‖fmExp Y s‖ ≤ 1 := fun s => by
    change ‖fmExp ((-Complex.I * ((1 : ℝ) : ℂ)) • B) s‖ ≤ 1
    rw [fmExp_line]; exact l2_norm_unitary_le_one (hamiltonianEvolution_unitary hB _)
  have ha2 : a + a = c := by dsimp [a, c]; push_cast; ring
  have hz : T + T + Y = c • (A + B) := by simp only [T, Y, ← add_smul, ha2, smul_add]
  have hZ : ∀ s : ℝ, ‖fmExp (T + T + Y) s‖ ≤ 1 := fun s => by
    rw [hz]
    change ‖fmExp ((-Complex.I * ((1 : ℝ) : ℂ)) • (A + B)) s‖ ≤ 1
    rw [fmExp_line]
    exact l2_norm_unitary_le_one (hamiltonianEvolution_unitary (hA.add hB) _)
  let C : ℝ := ‖comm (-T) (comm (-T) Y)‖ + ‖comm Y (comm Y T)‖
  let R : ℝ → Matrix I I ℂ := fun s =>
    Y - fmExp T (-s) * Y * fmExp T s + fmExp Y s * T * fmExp Y (-s) - T
  let f : ℝ → Matrix I I ℂ := fun s =>
    fmExp (T + T + Y) (1 - s) * (fmExp T s * fmExp Y s * fmExp T s)
  let d : ℝ → Matrix I I ℂ := fun s =>
    fmExp (T + T + Y) (1 - s) * (fmExp T s * R s * fmExp Y s * fmExp T s)
  have he (s : ℝ) : fmExp (-T) s = fmExp T (-s) := by simp [fmExp, smul_neg, neg_smul]
  have hback (s : ℝ) : fmExp T s * fmExp T (-s) = 1 := by
    simpa only [neg_neg] using fmExp_inverse T (-s)
  have hcommT (s : ℝ) : T * fmExp T s = fmExp T s * T :=
    ((Commute.refl T).smul_right s).exp_right.eq
  have hcancel (s : ℝ) (V : Matrix I I ℂ) : fmExp T s * (fmExp T (-s) * V) = V := by
    rw [← Matrix.mul_assoc, hback, Matrix.one_mul]
  have hmove (s : ℝ) (V : Matrix I I ℂ) : fmExp T s * (T * V) = T * (fmExp T s * V) := by
    rw [← Matrix.mul_assoc, ← hcommT, Matrix.mul_assoc]
  have hd (s : ℝ) : HasDerivAt f (d s) s := by
    convert! (fmExp_back_deriv (T + T + Y) s).mul
      (((hasDerivAt_exp_smul_const' T s).mul (hasDerivAt_exp_smul_const' Y s)).mul
        (hasDerivAt_exp_smul_const' T s)) using 1
    dsimp [d, R]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc, fmExp_inverse, Matrix.mul_one, hcancel, hmove]
    dsimp [fmExp]
    noncomm_ring
  have hR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖R s‖ ≤ s ^ 2 / 2 * C := by
    have hneg : ∀ u : ℝ, ‖fmExp (-T) u‖ ≤ 1 := fun u => by rw [he]; exact hT _
    have h1 := (fintype_conjugate_commutator_bounds (-T) Y hneg s hs).2
    have h2 := (fintype_conjugate_commutator_bounds Y T hY s hs).2
    have hc : comm (-T) Y = comm Y T := by unfold comm; noncomm_ring
    have hr : R s =
        -(fmExp (-T) s * Y * fmExp (-T) (-s) - Y - s • comm (-T) Y) +
          (fmExp Y s * T * fmExp Y (-s) - T - s • comm Y T) := by
      rw [he, he, neg_neg, hc]
      dsimp [R]; abel
    rw [hr]
    calc ‖-(fmExp (-T) s * Y * fmExp (-T) (-s) - Y - s • comm (-T) Y) +
            (fmExp Y s * T * fmExp Y (-s) - T - s • comm Y T)‖
        ≤ ‖fmExp (-T) s * Y * fmExp (-T) (-s) - Y - s • comm (-T) Y‖ +
            ‖fmExp Y s * T * fmExp Y (-s) - T - s • comm Y T‖ := by
              simpa only [norm_neg] using norm_add_le
                (-(fmExp (-T) s * Y * fmExp (-T) (-s) - Y - s • comm (-T) Y))
                (fmExp Y s * T * fmExp Y (-s) - T - s • comm Y T)
      _ ≤ s ^ 2 / 2 * C := (add_le_add h1 h2).trans_eq (by dsimp [C]; ring)
  have hdn (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖d s‖ ≤ s ^ 2 * C / 2 := by
    dsimp [d]
    calc ‖fmExp (T + T + Y) (1 - s) * (fmExp T s * R s * fmExp Y s * fmExp T s)‖
        ≤ ‖fmExp T s * R s * fmExp Y s * fmExp T s‖ :=
          (norm_mul_le _ _).trans
            ((mul_le_mul_of_nonneg_right (hZ _) (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ ‖fmExp T s * R s * fmExp Y s‖ :=
          (norm_mul_le _ _).trans
            ((mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)).trans_eq (mul_one _))
      _ ≤ ‖R s‖ := l2_norm_sandwich_le _ _ _ (hT _) (hY _)
      _ ≤ s ^ 2 * C / 2 := (hR s ⟨hs.1, hs.2.le⟩).trans_eq (by ring)
  have hbound : ‖f 1 - f 0‖ ≤ (1 : ℝ) ^ 3 * C / 6 := by
    have hall : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s - f 0‖ ≤ s ^ 3 * C / 6 := by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s => f s - f 0) (f' := d)
        (B := fun s => s ^ 3 * C / 6) (B' := fun s => s ^ 2 * C / 2)
        (fun s _ => ((hd s).sub_const _).continuousAt.continuousWithinAt)
        (fun s _ => ((hd s).sub_const _).hasDerivWithinAt) (by simp) ?_ hdn
      intro s
      convert! ((hasDerivAt_id s).pow 3).mul_const (C / 6) using 1
      · ext u; dsimp; ring
      · dsimp; ring
    exact hall 1 ⟨zero_le_one, le_rfl⟩
  have hcn : ‖c‖ = 1 := by simp [c]
  have han : ‖a‖ = 1 / 2 := by simp [a]
  have hn1 : ‖comm (-T) (comm (-T) Y)‖ = (1 / 4 : ℝ) * ‖comm A (comm A B)‖ := by
    rw [show -T = (-a) • A from (neg_smul a A).symm]
    change ‖comm ((-a) • A) (comm ((-a) • A) (c • B))‖ = _
    rw [comm_scaled, comm_scaled, norm_smul, norm_mul, norm_mul, norm_neg, han, hcn]
    ring
  have hn2 : ‖comm Y (comm Y T)‖ = (1 / 2 : ℝ) * ‖comm B (comm B A)‖ := by
    change ‖comm (c • B) (comm (c • B) (a • A))‖ = _
    rw [comm_scaled, comm_scaled, norm_smul]
    simp only [c, a, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hf1 : f 1 = HamiltonianEvolution A (1 / 2) * HamiltonianEvolution B 1 *
      HamiltonianEvolution A (1 / 2) := by
    dsimp [f]
    rw [sub_self, show fmExp (T + T + Y) 0 = 1 by simp [fmExp], Matrix.one_mul]
    have hT1 : fmExp T 1 = HamiltonianEvolution A (1 / 2) := by
      change fmExp ((-Complex.I * ((1 / 2 : ℝ) : ℂ)) • A) 1 = _
      rw [fmExp_line, one_mul]
    have hY1 : fmExp Y 1 = HamiltonianEvolution B 1 := by
      change fmExp ((-Complex.I * ((1 : ℝ) : ℂ)) • B) 1 = _
      rw [fmExp_line, one_mul]
    rw [hT1, hY1]
  have hf0 : f 0 = HamiltonianEvolution (A + B) 1 := by
    dsimp [f]
    rw [sub_zero, hz, show fmExp T 0 = 1 by simp [fmExp], show fmExp Y 0 = 1 by simp [fmExp],
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    change fmExp ((-Complex.I * ((1 : ℝ) : ℂ)) • (A + B)) 1 = _
    rw [fmExp_line, one_mul]
  rw [hf1, hf0] at hbound
  have hC : C = (1 / 4 : ℝ) * ‖comm A (comm A B)‖ + (1 / 2 : ℝ) * ‖comm B (comm B A)‖ := by
    dsimp [C]; rw [hn1, hn2]
  rw [hC] at hbound
  linarith

/-- For Hermitian `A, B`, the second-order Magnus/BCH commutator correction `(i/2)[A, B]` is
Hermitian. -/
theorem half_I_comm_isHermitian {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((Complex.I / 2 : ℂ) • comm A B).IsHermitian := by
  change ((Complex.I / 2 : ℂ) • comm A B)ᴴ = _
  unfold comm
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq]
  have hstar : star (Complex.I / 2 : ℂ) = -(Complex.I / 2 : ℂ) := by
    simp [RCLike.star_def, neg_div]
  rw [hstar, neg_smul, ← smul_neg, neg_sub]

/-- **Unconditional Second-Order Magnus / BCH (`r = 1`) Two-Term Error Bound**:
For any Hermitian `A, B`, letting `M₂ = A + B + (i/2)[A, B]` (which is Hermitian):
`‖exp(-i B) exp(-i A) - exp(-i M₂)‖ ≤ (1/12)‖[B,[B,A]]‖ + (1/6)‖[A,[A,B]]‖`.
Proved unconditionally via unitary Strang conjugation `e^{-iB} e^{-iA} = e^{-iA/2} e^{-iB'} e^{-iA/2}`
with `B' = e^{iA/2} B e^{-iA/2}`. -/
theorem fintype_magnus2_two_term (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B + (Complex.I / 2 : ℂ) • comm A B).IsHermitian ∧
    ‖HamiltonianEvolution B 1 * HamiltonianEvolution A 1 -
        HamiltonianEvolution (A + B + (Complex.I / 2 : ℂ) • comm A B) 1‖ ≤
      (1 / 12 : ℝ) * ‖comm B (comm B A)‖ + (1 / 6 : ℝ) * ‖comm A (comm A B)‖ := by
  have hM2 : (A + B + (Complex.I / 2 : ℂ) • comm A B).IsHermitian :=
    (hA.add hB).add (half_I_comm_isHermitian hA hB)
  refine ⟨hM2, ?_⟩
  let W : Matrix I I ℂ := HamiltonianEvolution A (-(1 / 2 : ℝ))
  have hW_mem : W ∈ Matrix.unitaryGroup I ℂ := hamiltonianEvolution_unitary hA _
  have hW_star : Wᴴ = HamiltonianEvolution A (1 / 2) := by
    dsimp [W]; rw [hamiltonianEvolution_conjTranspose hA, neg_neg]
  have hW_star_mem : Wᴴ ∈ Matrix.unitaryGroup I ℂ := by
    rw [hW_star]; exact hamiltonianEvolution_unitary hA _
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hW'W : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_mem
  let B' : Matrix I I ℂ := W * B * Wᴴ
  have hB' : B'.IsHermitian := by
    change (W * B * Wᴴ)ᴴ = W * B * Wᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, Matrix.mul_assoc]
  -- Exact identity: exp(-i A/2) exp(-i B') exp(-i A/2) = exp(-i B) exp(-i A)
  have hexp_B' : HamiltonianEvolution B' 1 = W * HamiltonianEvolution B 1 * Wᴴ := by
    let u : (Matrix I I ℂ)ˣ := ⟨W, Wᴴ, hWW, hW'W⟩
    unfold HamiltonianEvolution
    change NormedSpace.exp ((-Complex.I * ((1 : ℝ) : ℂ)) • ((u : Matrix I I ℂ) * B * (↑u⁻¹ : Matrix I I ℂ))) =
      (u : Matrix I I ℂ) * NormedSpace.exp _ * (↑u⁻¹ : Matrix I I ℂ)
    rw [← Matrix.exp_units_conj]
    congr 1
    simp [Matrix.mul_assoc]
  have hstrang_eq :
      HamiltonianEvolution A (1 / 2) * HamiltonianEvolution B' 1 * HamiltonianEvolution A (1 / 2) =
      HamiltonianEvolution B 1 * HamiltonianEvolution A 1 := by
    rw [hexp_B', ← hW_star]
    calc Wᴴ * (W * HamiltonianEvolution B 1 * Wᴴ) * Wᴴ
        = (Wᴴ * W) * HamiltonianEvolution B 1 * (Wᴴ * Wᴴ) := by simp [Matrix.mul_assoc]
      _ = HamiltonianEvolution B 1 * (HamiltonianEvolution A (1 / 2) * HamiltonianEvolution A (1 / 2)) := by
            rw [hW'W, Matrix.one_mul, hW_star]
      _ = HamiltonianEvolution B 1 * HamiltonianEvolution A 1 := by
            rw [← hamiltonianEvolution_add]; norm_num
  -- Unitary invariance of nested commutators since W commutes with A
  have hWA : W * A = A * W := (hamiltonianEvolution_comm_gen A _).symm
  have hW'A : Wᴴ * A = A * Wᴴ := by rw [hW_star]; exact (hamiltonianEvolution_comm_gen A _).symm
  have hcomm_conj : ∀ X Y : Matrix I I ℂ, comm (W * X * Wᴴ) (W * Y * Wᴴ) = W * comm X Y * Wᴴ := by
    intro X Y
    unfold comm
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW'W, Matrix.one_mul]
    rw [← Matrix.mul_assoc Wᴴ W, hW'W, Matrix.one_mul]
  have hWAW : W * A * Wᴴ = A := by rw [hWA, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hBB'A : ‖comm B' (comm B' A)‖ = ‖comm B (comm B A)‖ := by
    have h1 : comm B' (comm B' A) = W * comm B (comm B A) * Wᴴ := by
      dsimp [B']
      conv_lhs => rw [← hWAW]
      rw [hcomm_conj, hcomm_conj]
    rw [h1]
    exact concreteOpNorm_unitary_mul_inv hW_mem hW_star_mem _
  have hAAB' : ‖comm A (comm A B')‖ = ‖comm A (comm A B)‖ := by
    have h1 : comm A (comm A B') = W * comm A (comm A B) * Wᴴ := by
      dsimp [B']
      conv_lhs => rw [← hWAW]
      rw [hcomm_conj, hcomm_conj]
    rw [h1]
    exact concreteOpNorm_unitary_mul_inv hW_mem hW_star_mem _
  -- Step 1: Strang error between exp(-i B) exp(-i A) and exp(-i (A + B'))
  have hstep1 := fintype_strang_nested_commutator A B' hA hB'
  rw [hstrang_eq, hBB'A, hAAB'] at hstep1
  -- Step 2: Second-order conjugation remainder ‖B' - B - (i/2)[A, B]‖ ≤ (1/8) ‖[A, [A, B]]‖
  let X : Matrix I I ℂ := (Complex.I / 2 : ℂ) • A
  have hX_eq : X = (-Complex.I * (((-(1 / 2 : ℝ)) : ℝ) : ℂ)) • A := by
    dsimp [X]; congr 1; push_cast; ring
  have hX_norm : ∀ s : ℝ, ‖fmExp X s‖ ≤ 1 := fun s => by
    rw [hX_eq, fmExp_line]
    exact l2_norm_unitary_le_one (hamiltonianEvolution_unitary hA _)
  have hconj2 := (fintype_conjugate_commutator_bounds X B hX_norm 1 ⟨zero_le_one, le_rfl⟩).2
  have hfm1 : fmExp X 1 = W := by
    rw [hX_eq, fmExp_line, one_mul]
  have hfm_neg1 : fmExp X (-1) = Wᴴ := by
    rw [hX_eq, fmExp_line, hW_star]
    congr 1; ring
  have hcomm_XB : comm X B = (Complex.I / 2 : ℂ) • comm A B := by
    dsimp [X]; unfold comm; simp [smul_sub]
  have hcomm_XXB : ‖comm X (comm X B)‖ = (1 / 4 : ℝ) * ‖comm A (comm A B)‖ := by
    rw [hcomm_XB]
    change ‖comm ((Complex.I / 2 : ℂ) • A) ((Complex.I / 2 : ℂ) • comm A B)‖ = _
    rw [comm_scaled, norm_smul, norm_mul]
    norm_num
  rw [hfm1, hfm_neg1, one_smul, hcomm_XXB, hcomm_XB] at hconj2
  -- Step 3: Evolution stability between exp(-i (A + B')) and exp(-i M₂)
  have hstep2 := hermitian_evolution_noncommuting_stability_fintype
    (A + B') (A + B + (Complex.I / 2 : ℂ) • comm A B) 1 (hA.add hB') hM2
  have hdiff_eq : (A + B') - (A + B + (Complex.I / 2 : ℂ) • comm A B) =
      W * B * Wᴴ - B - (Complex.I / 2 : ℂ) • comm A B := by
    dsimp [B']; abel
  rw [hdiff_eq, abs_one, one_mul] at hstep2
  -- Combine Steps 1, 2, 3 via triangle inequality
  have htri :
      ‖HamiltonianEvolution B 1 * HamiltonianEvolution A 1 -
          HamiltonianEvolution (A + B + (Complex.I / 2 : ℂ) • comm A B) 1‖ ≤
      ‖HamiltonianEvolution B 1 * HamiltonianEvolution A 1 - HamiltonianEvolution (A + B') 1‖ +
        ‖HamiltonianEvolution (A + B') 1 -
          HamiltonianEvolution (A + B + (Complex.I / 2 : ℂ) • comm A B) 1‖ := by
    have h := norm_add_le
      (HamiltonianEvolution B 1 * HamiltonianEvolution A 1 - HamiltonianEvolution (A + B') 1)
      (HamiltonianEvolution (A + B') 1 -
        HamiltonianEvolution (A + B + (Complex.I / 2 : ℂ) • comm A B) 1)
    simpa [sub_add_sub_cancel] using h
  linarith

/-! ### Ordered-Product First-Order & Second-Order Magnus Bounds for Arbitrary Layer Lists -/

/-- Left-ordered product `exp(-i A_{L-1}) ⋯ exp(-i A_0)` of a list of Hermitian generators. -/
noncomputable def orderedExpProd : List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 1
  | A :: As => orderedExpProd As * HamiltonianEvolution A 1

/-- Pairwise commutator norm sum `∑_{a < b} ‖[A_b, A_a]‖` for a generator list. -/
noncomputable def listPairCommNormSum : List (Matrix I I ℂ) → ℝ
  | [] => 0
  | A :: As => (As.map fun B => ‖comm B A‖).sum + listPairCommNormSum As

/-- Second-order Magnus pairwise commutator sum `∑_{a < b} [A_a, A_b]`. -/
def listPairComm : List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 0
  | A :: As => (As.map fun B => comm A B).sum + listPairComm As

/-- Second-order Magnus (`r = 1`) effective generator `M₂(As) = ∑ A_a + (i/2) ∑_{a < b} [A_a, A_b]`. -/
noncomputable def magnus2ListGen (As : List (Matrix I I ℂ)) : Matrix I I ℂ :=
  As.sum + (Complex.I / 2 : ℂ) • listPairComm As

theorem orderedExpProd_eq_reverse_prod (As : List (Matrix I I ℂ)) :
    orderedExpProd As = (As.map fun A => HamiltonianEvolution A 1).reverse.prod := by
  induction As with
  | nil => simp [orderedExpProd]
  | cons A As ih =>
    simp [orderedExpProd, ih, List.reverse_cons, List.prod_append]

omit [Fintype I] [DecidableEq I] in
theorem list_sum_isHermitian (As : List (Matrix I I ℂ)) (hH : ∀ A ∈ As, A.IsHermitian) :
    As.sum.IsHermitian := by
  induction As with
  | nil => simp [Matrix.IsHermitian]
  | cons A As ih =>
    rw [List.sum_cons]
    exact (hH A List.mem_cons_self).add (ih fun B hB => hH B (List.mem_cons_of_mem A hB))

theorem magnus2ListGen_isHermitian (As : List (Matrix I I ℂ)) (hH : ∀ A ∈ As, A.IsHermitian) :
    (magnus2ListGen As).IsHermitian := by
  unfold magnus2ListGen
  refine (list_sum_isHermitian As hH).add ?_
  induction As with
  | nil => simp [listPairComm, Matrix.IsHermitian]
  | cons A As ih =>
    simp only [listPairComm, smul_add]
    refine Matrix.IsHermitian.add ?_ (ih fun B hB => hH B (List.mem_cons_of_mem A hB))
    have hA : A.IsHermitian := hH A List.mem_cons_self
    have htail : ∀ B ∈ As, B.IsHermitian := fun B hB => hH B (List.mem_cons_of_mem A hB)
    clear ih hH
    induction As with
    | nil => simp [Matrix.IsHermitian]
    | cons B Bs ih2 =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      exact (half_I_comm_isHermitian hA (htail B List.mem_cons_self)).add
        (ih2 fun C hC => htail C (List.mem_cons_of_mem B hC))

theorem norm_comm_list_sum_le (As : List (Matrix I I ℂ)) (A : Matrix I I ℂ) :
    ‖comm As.sum A‖ ≤ (As.map fun B => ‖comm B A‖).sum := by
  induction As with
  | nil => simp [comm]
  | cons B Bs ih =>
    simp only [List.sum_cons, List.map_cons]
    have hsplit : comm (B + Bs.sum) A = comm B A + comm Bs.sum A := by
      unfold comm; simp [Matrix.add_mul, Matrix.mul_add]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Unconditional First-Order Trotter / Magnus-1 (`r = 0`) Product Error Bound**:
For ANY finite list `As` of Hermitian generators (with ZERO smallness assumption):
`‖∏← exp(-i A_a) - exp(-i ∑ A_a)‖ ≤ (1 / 2) * ∑_{a < b} ‖[A_b, A_a]‖`. -/
theorem orderedExpProd_magnus1_error (As : List (Matrix I I ℂ))
    (hH : ∀ A ∈ As, A.IsHermitian) :
    ‖orderedExpProd As - HamiltonianEvolution As.sum 1‖ ≤
      (1 / 2 : ℝ) * listPairCommNormSum As := by
  induction As with
  | nil =>
    simp [orderedExpProd, listPairCommNormSum, HamiltonianEvolution]
  | cons A As ih =>
    have hA : A.IsHermitian := hH A List.mem_cons_self
    have hAs : ∀ B ∈ As, B.IsHermitian := fun B hB => hH B (List.mem_cons_of_mem A hB)
    have hS : As.sum.IsHermitian := list_sum_isHermitian As hAs
    have hsplit : orderedExpProd (A :: As) - HamiltonianEvolution (A :: As).sum 1 =
        (orderedExpProd As - HamiltonianEvolution As.sum 1) * HamiltonianEvolution A 1 +
          (HamiltonianEvolution As.sum 1 * HamiltonianEvolution A 1 -
            HamiltonianEvolution (A + As.sum) 1) := by
      simp only [orderedExpProd, List.sum_cons]
      noncomm_ring
    rw [hsplit]
    have ht1 : ‖(orderedExpProd As - HamiltonianEvolution As.sum 1) * HamiltonianEvolution A 1‖ ≤
        ‖orderedExpProd As - HamiltonianEvolution As.sum 1‖ :=
      (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left (l2_norm_unitary_le_one (hamiltonianEvolution_unitary hA 1))
          (norm_nonneg _)).trans_eq (mul_one _))
    have ht2 := fintype_lie_two_term A As.sum hA hS
    have hcomm_sum := norm_comm_list_sum_le As A
    have hih := ih hAs
    simp only [listPairCommNormSum]
    calc ‖(orderedExpProd As - HamiltonianEvolution As.sum 1) * HamiltonianEvolution A 1 +
            (HamiltonianEvolution As.sum 1 * HamiltonianEvolution A 1 -
              HamiltonianEvolution (A + As.sum) 1)‖
        ≤ ‖(orderedExpProd As - HamiltonianEvolution As.sum 1) * HamiltonianEvolution A 1‖ +
            ‖HamiltonianEvolution As.sum 1 * HamiltonianEvolution A 1 -
              HamiltonianEvolution (A + As.sum) 1‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * listPairCommNormSum As + (1 / 2 : ℝ) * ‖comm As.sum A‖ :=
            add_le_add (ht1.trans hih) ht2
      _ ≤ (1 / 2 : ℝ) * listPairCommNormSum As +
            (1 / 2 : ℝ) * (As.map fun B => ‖comm B A‖).sum := by gcongr
      _ = (1 / 2 : ℝ) * ((As.map fun B => ‖comm B A‖).sum + listPairCommNormSum As) := by ring

/-- Scaled first-order Magnus/Trotter bound: for a list of scaled Hermitian layers `τ_a • H_a`
with uniform pairwise commutator bound `‖[H_b, H_a]‖ ≤ Ccomm`,
`‖∏← exp(-i τ_a H_a) - exp(-i ∑ τ_a H_a)‖ ≤ (1 / 4) * Ccomm * (∑ |τ_a|)²`. -/
theorem orderedExpProd_magnus1_scaled_error {α : Type*} (l : List α)
    (τ : α → ℝ) (H : α → Matrix I I ℂ) {Ccomm : ℝ}
    (hH : ∀ a ∈ l, (H a).IsHermitian)
    (hC : 0 ≤ Ccomm)
    (hcomm : ∀ a ∈ l, ∀ b ∈ l, ‖comm (H b) (H a)‖ ≤ Ccomm) :
    ‖orderedExpProd (l.map fun a => (τ a : ℂ) • H a) -
        HamiltonianEvolution (l.map fun a => (τ a : ℂ) • H a).sum 1‖ ≤
      (1 / 4 : ℝ) * Ccomm * (l.map fun a => |τ a|).sum ^ 2 := by
  have hscaledH : ∀ A ∈ l.map (fun a => (τ a : ℂ) • H a), A.IsHermitian := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA
    change ((τ a : ℂ) • H a)ᴴ = _
    rw [Matrix.conjTranspose_smul, (hH a ha).eq]
    simp [RCLike.star_def]
  have hbase := orderedExpProd_magnus1_error (l.map fun a => (τ a : ℂ) • H a) hscaledH
  have hpair_le : listPairCommNormSum (l.map fun a => (τ a : ℂ) • H a) ≤
      Ccomm * ((l.map fun a => |τ a|).sum ^ 2 / 2) := by
    clear hbase hscaledH hH
    induction l with
    | nil => simp [listPairCommNormSum]
    | cons a as ih =>
      have htail := ih (fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      simp only [List.map_cons, listPairCommNormSum, List.sum_cons]
      have hhead : ((as.map fun b => (τ b : ℂ) • H b).map fun B => ‖comm B ((τ a : ℂ) • H a)‖).sum ≤
          Ccomm * (|τ a| * (as.map fun b => |τ b|).sum) := by
        rw [List.map_map]
        have hstep : ∀ (bs : List α), (∀ b ∈ bs, ‖comm (H b) (H a)‖ ≤ Ccomm) →
            (bs.map fun b => ‖comm ((τ b : ℂ) • H b) ((τ a : ℂ) • H a)‖).sum ≤
              Ccomm * (|τ a| * (bs.map fun b => |τ b|).sum) := by
          intro bs hbs
          induction bs with
          | nil => simp
          | cons b bs ihb =>
            simp only [List.map_cons, List.sum_cons]
            have hb : ‖comm ((τ b : ℂ) • H b) ((τ a : ℂ) • H a)‖ ≤ Ccomm * (|τ a| * |τ b|) := by
              rw [comm_scaled, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
              have h1 := hbs b List.mem_cons_self
              have hprod : 0 ≤ |τ b| * |τ a| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              calc |τ b| * |τ a| * ‖comm (H b) (H a)‖
                  ≤ |τ b| * |τ a| * Ccomm := mul_le_mul_of_nonneg_left h1 hprod
                _ = Ccomm * (|τ a| * |τ b|) := by ring
            have hrest := ihb fun c hc => hbs c (List.mem_cons_of_mem b hc)
            linarith
        exact hstep as fun b hb => hcomm a List.mem_cons_self b (List.mem_cons_of_mem a hb)
      have hsq : |τ a| * (as.map fun b => |τ b|).sum + (as.map fun b => |τ b|).sum ^ 2 / 2 ≤
          (|τ a| + (as.map fun b => |τ b|).sum) ^ 2 / 2 := by
        nlinarith [sq_nonneg |τ a|]
      have hmul := mul_le_mul_of_nonneg_left hsq hC
      linarith
  linarith

/-- **Unconditional Second-Order Magnus (`r = 1`) Ordered-Product Cubic Error Bound**:
For a list of Hermitian generators `A_a` with total norm sum `S = ∑ ‖A_a‖`,
`‖∏← exp(-i A_a) - exp(-i (∑ A_a + (i/2) ∑_{a<b} [A_a, A_b]))‖` is bounded by an explicit cubic
expression in `S` (and `O(S³)` whenever `S ≤ 1`), directly providing an unconditional first-principles
`r = 1` Magnus approximation without external hypotheses. -/
theorem orderedExpProd_magnus2_norm_error (As : List (Matrix I I ℂ))
    (hH : ∀ A ∈ As, A.IsHermitian) :
    let S := (As.map fun A => ‖A‖).sum
    ‖orderedExpProd As - HamiltonianEvolution (magnus2ListGen As) 1‖ ≤
      S ^ 3 * (2 + 2 * S + S ^ 2) := by
  intro S
  have hnorm_sum : ∀ l : List (Matrix I I ℂ), ‖l.sum‖ ≤ (l.map fun A => ‖A‖).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
  have hpair_norm : ∀ l : List (Matrix I I ℂ),
      ‖listPairComm l‖ ≤ (l.map fun A => ‖A‖).sum ^ 2 := by
    intro l
    induction l with
    | nil => simp [listPairComm]
    | cons a as ih =>
      simp only [listPairComm, List.map_cons, List.sum_cons]
      have h1 : ‖(as.map fun B => comm a B).sum‖ ≤ 2 * ‖a‖ * (as.map fun B => ‖B‖).sum := by
        clear ih
        induction as with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons]
          have hc : ‖comm a b‖ ≤ 2 * ‖a‖ * ‖b‖ := (concreteMatrixOpNorm I).comm_le a b
          have := (norm_add_le _ _).trans (add_le_add hc ihb)
          linarith
      have h0 : 0 ≤ (as.map fun B => ‖B‖).sum := List.sum_nonneg fun x hx => by
        obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg B
      have h2 := (norm_add_le _ _).trans (add_le_add h1 ih)
      nlinarith [sq_nonneg ‖a‖]
  dsimp only [S]
  induction As with
  | nil =>
    simp [orderedExpProd, magnus2ListGen, listPairComm, HamiltonianEvolution]
  | cons A As ih =>
    have hA : A.IsHermitian := hH A List.mem_cons_self
    have hAs : ∀ B ∈ As, B.IsHermitian := fun B hB => hH B (List.mem_cons_of_mem A hB)
    have hM_As : (magnus2ListGen As).IsHermitian := magnus2ListGen_isHermitian As hAs
    let M : Matrix I I ℂ := magnus2ListGen As
    let Ctail : Matrix I I ℂ := listPairComm As
    let s : ℝ := (As.map fun B => ‖B‖).sum
    let a : ℝ := ‖A‖
    have hs0 : 0 ≤ s := List.sum_nonneg fun x hx => by
      obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg B
    have ha0 : 0 ≤ a := norm_nonneg A
    have hM_norm : ‖M‖ ≤ s + s ^ 2 / 2 := by
      dsimp [M, magnus2ListGen]
      have h1 := norm_add_le As.sum ((Complex.I / 2 : ℂ) • listPairComm As)
      have h2 := hnorm_sum As
      have h3 : ‖(Complex.I / 2 : ℂ) • listPairComm As‖ ≤ s ^ 2 / 2 := by
        rw [norm_smul]
        have hI2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
          rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
        rw [hI2]
        have := hpair_norm As
        linarith
      linarith
    have hM_full_eq :
        (A + M + (Complex.I / 2 : ℂ) • comm A M) - magnus2ListGen (A :: As) =
          (Complex.I / 2 : ℂ) • comm A ((Complex.I / 2 : ℂ) • Ctail) := by
      dsimp [M, Ctail, magnus2ListGen, listPairComm]
      have hcomm_sum : ∀ l : List (Matrix I I ℂ), comm A l.sum = (l.map fun B => comm A B).sum := by
        intro l
        induction l with
        | nil => unfold comm; simp
        | cons B Bs ihb =>
          simp only [List.sum_cons, List.map_cons]
          have : comm A (B + Bs.sum) = comm A B + comm A Bs.sum := by
            unfold comm; simp [Matrix.mul_add, Matrix.add_mul]; abel
          rw [this, ihb]
      have hcomm_add : comm A (As.sum + (Complex.I / 2 : ℂ) • listPairComm As) =
          comm A As.sum + comm A ((Complex.I / 2 : ℂ) • listPairComm As) := by
        unfold comm; simp [Matrix.mul_add, Matrix.add_mul]; abel
      rw [hcomm_add, hcomm_sum As, smul_add, smul_add]
      abel
    have hBCH := fintype_magnus2_two_term A M hA hM_As
    have hstab := hermitian_evolution_noncommuting_stability_fintype
      (A + M + (Complex.I / 2 : ℂ) • comm A M) (magnus2ListGen (A :: As)) 1
      hBCH.1 (magnus2ListGen_isHermitian (A :: As) hH)
    rw [hM_full_eq, abs_one, one_mul] at hstab
    have hsplit : orderedExpProd (A :: As) - HamiltonianEvolution (magnus2ListGen (A :: As)) 1 =
        (orderedExpProd As - HamiltonianEvolution M 1) * HamiltonianEvolution A 1 +
          ((HamiltonianEvolution M 1 * HamiltonianEvolution A 1 -
              HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1) +
            (HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1 -
              HamiltonianEvolution (magnus2ListGen (A :: As)) 1)) := by
      simp only [orderedExpProd, M]; noncomm_ring
    have hpart1 : ‖(orderedExpProd As - HamiltonianEvolution M 1) * HamiltonianEvolution A 1‖ ≤
        s ^ 3 * (2 + 2 * s + s ^ 2) :=
      ((norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left (l2_norm_unitary_le_one (hamiltonianEvolution_unitary hA 1))
          (norm_nonneg _)).trans_eq (mul_one _))).trans (ih hAs)
    have hcomm_MMA : ‖comm M (comm M A)‖ ≤ 4 * (s + s ^ 2 / 2) ^ 2 * a := by
      have h1 := norm_comm_le M (comm M A)
      have h2 := norm_comm_le M A
      have hM0 : 0 ≤ ‖M‖ := norm_nonneg M
      have hMsq : ‖M‖ ^ 2 ≤ (s + s ^ 2 / 2) ^ 2 := by nlinarith
      nlinarith
    have hcomm_AAM : ‖comm A (comm A M)‖ ≤ 4 * a ^ 2 * (s + s ^ 2 / 2) := by
      have h1 := norm_comm_le A (comm A M)
      have h2 := norm_comm_le A M
      nlinarith
    have hpart2 :
        ‖HamiltonianEvolution M 1 * HamiltonianEvolution A 1 -
            HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1‖ ≤
          (1 / 3 : ℝ) * (s + s ^ 2 / 2) ^ 2 * a + (2 / 3 : ℝ) * a ^ 2 * (s + s ^ 2 / 2) := by
      linarith [hBCH.2, hcomm_MMA, hcomm_AAM]
    have hpart3 :
        ‖HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1 -
            HamiltonianEvolution (magnus2ListGen (A :: As)) 1‖ ≤
          (1 / 2 : ℝ) * a * s ^ 2 := by
      have hI2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
        rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
      have h1 : ‖(Complex.I / 2 : ℂ) • comm A ((Complex.I / 2 : ℂ) • Ctail)‖ ≤
          (1 / 2 : ℝ) * a * s ^ 2 := by
        rw [norm_smul, hI2]
        have h2 := norm_comm_le A ((Complex.I / 2 : ℂ) • Ctail)
        rw [norm_smul, hI2] at h2
        have h3 := hpair_norm As
        dsimp [Ctail, a, s] at h2 ⊢
        nlinarith
      exact hstab.trans h1
    rw [hsplit]
    have htri :=
      (norm_add_le
        ((orderedExpProd As - HamiltonianEvolution M 1) * HamiltonianEvolution A 1)
        ((HamiltonianEvolution M 1 * HamiltonianEvolution A 1 -
            HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1) +
          (HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1 -
            HamiltonianEvolution (magnus2ListGen (A :: As)) 1))).trans
      (add_le_add le_rfl (norm_add_le
        (HamiltonianEvolution M 1 * HamiltonianEvolution A 1 -
          HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1)
        (HamiltonianEvolution (A + M + (Complex.I / 2 : ℂ) • comm A M) 1 -
          HamiltonianEvolution (magnus2ListGen (A :: As)) 1)))
    have hpoly :
        s ^ 3 * (2 + 2 * s + s ^ 2) +
          ((1 / 3 : ℝ) * (s + s ^ 2 / 2) ^ 2 * a + (2 / 3 : ℝ) * a ^ 2 * (s + s ^ 2 / 2)) +
          (1 / 2 : ℝ) * a * s ^ 2 ≤
        (a + s) ^ 3 * (2 + 2 * (a + s) + (a + s) ^ 2) := by
      have hdiff :
          (a + s) ^ 3 * (2 + 2 * (a + s) + (a + s) ^ 2) -
          (s ^ 3 * (2 + 2 * s + s ^ 2) +
            ((1 / 3 : ℝ) * (s + s ^ 2 / 2) ^ 2 * a + (2 / 3 : ℝ) * a ^ 2 * (s + s ^ 2 / 2)) +
            (1 / 2 : ℝ) * a * s ^ 2) =
          2 * a ^ 3 + 2 * a ^ 4 + a ^ 5 +
          (16 / 3 : ℝ) * a ^ 2 * s + 8 * a ^ 3 * s + 5 * a ^ 4 * s +
          (31 / 6 : ℝ) * a * s ^ 2 + (35 / 3 : ℝ) * a ^ 2 * s ^ 2 + 10 * a ^ 3 * s ^ 2 +
          (23 / 3 : ℝ) * a * s ^ 3 + 10 * a ^ 2 * s ^ 3 +
          (59 / 12 : ℝ) * a * s ^ 4 := by ring
      have hnn : 0 ≤
          2 * a ^ 3 + 2 * a ^ 4 + a ^ 5 +
          (16 / 3 : ℝ) * a ^ 2 * s + 8 * a ^ 3 * s + 5 * a ^ 4 * s +
          (31 / 6 : ℝ) * a * s ^ 2 + (35 / 3 : ℝ) * a ^ 2 * s ^ 2 + 10 * a ^ 3 * s ^ 2 +
          (23 / 3 : ℝ) * a * s ^ 3 + 10 * a ^ 2 * s ^ 3 +
          (59 / 12 : ℝ) * a * s ^ 4 := by positivity
      linarith
    simp only [List.map_cons, List.sum_cons]
    change ‖_‖ ≤ (a + s) ^ 3 * (2 + 2 * (a + s) + (a + s) ^ 2)
    linarith

/-! ### Concrete Local-Hamiltonian Norm & Commutator Bounds on `Reg N` (Eqs. A.13–A.14) -/

/-- Sum of norms of all terms in a local family with nonempty supports and local strength `≤ J`
is at most `N * J`. -/
theorem localFamily_sum_norm_le {N M : ℕ}
    (S : Fin M → Finset (Fin N)) (G : Fin M → Matrix (Reg N) (Reg N) ℂ) {J : ℝ}
    (hne : ∀ j, (S j).Nonempty)
    (hJ : ∀ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), ‖G j‖ ≤ J) :
    ∑ j : Fin M, ‖G j‖ ≤ (N : ℝ) * J := by
  have hstep1 : ∑ j : Fin M, ‖G j‖ ≤ ∑ j : Fin M, ∑ a ∈ S j, ‖G j‖ := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (1 : ℝ) ≤ ((S j).card : ℝ) := by
      exact_mod_cast (hne j).card_pos
    nlinarith [norm_nonneg (G j)]
  have hswap : (∑ j : Fin M, ∑ a ∈ S j, ‖G j‖) =
      ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), ‖G j‖ := by
    calc ∑ j : Fin M, ∑ a ∈ S j, ‖G j‖
        = ∑ j : Fin M, ∑ a : Fin N, if a ∈ S j then ‖G j‖ else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ a : Fin N, ∑ j : Fin M, if a ∈ S j then ‖G j‖ else 0 := Finset.sum_comm
      _ = ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), ‖G j‖ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_filter]
  calc ∑ j : Fin M, ‖G j‖
      ≤ ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), ‖G j‖ := hstep1.trans_eq hswap
    _ ≤ ∑ _a : Fin N, J := Finset.sum_le_sum fun a _ => hJ a
    _ = (N : ℝ) * J := by simp [nsmul_eq_mul]

/-- Operator norm bound `‖∑ c_j G_j‖ ≤ N * J` for a local Hamiltonian with `|c_j| ≤ 1`. -/
theorem localHam_norm_le {N M : ℕ}
    (S : Fin M → Finset (Fin N)) (G : Fin M → Matrix (Reg N) (Reg N) ℂ) (c : Fin M → ℝ) {J : ℝ}
    (hc : ∀ j, |c j| ≤ 1)
    (hne : ∀ j, (S j).Nonempty)
    (hJ : ∀ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), ‖G j‖ ≤ J) :
    ‖∑ j : Fin M, (c j : ℂ) • G j‖ ≤ (N : ℝ) * J := by
  calc ‖∑ j : Fin M, (c j : ℂ) • G j‖
      ≤ ∑ j : Fin M, ‖(c j : ℂ) • G j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin M, ‖G j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hc j)
    _ ≤ (N : ℝ) * J := localFamily_sum_norm_le S G hne hJ

/-- Commutator of a local Hamiltonian with a single `k_A`-local operator `A` has norm `≤ 2 k_A J ‖A‖`. -/
theorem localHam_comm_localOp_norm_le {N M kA : ℕ}
    (S : Fin M → Finset (Fin N)) (G : Fin M → Matrix (Reg N) (Reg N) ℂ) (c : Fin M → ℝ)
    (SA : Finset (Fin N)) (A : Matrix (Reg N) (Reg N) ℂ) {J : ℝ}
    (hsuppG : ∀ j, SupportedOn (S j) (G j))
    (hsuppA : SupportedOn SA A)
    (hkA : SA.card ≤ kA)
    (hc : ∀ j, |c j| ≤ 1)
    (hJ0 : 0 ≤ J)
    (hJ : ∀ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), ‖G j‖ ≤ J) :
    ‖comm (∑ j : Fin M, (c j : ℂ) • G j) A‖ ≤ 2 * (kA : ℝ) * J * ‖A‖ := by
  have hcomm_sum : comm (∑ j : Fin M, (c j : ℂ) • G j) A =
      ∑ j : Fin M, (c j : ℂ) • comm (G j) A := by
    unfold comm
    simp only [Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub]
  rw [hcomm_sum]
  calc ‖∑ j : Fin M, (c j : ℂ) • comm (G j) A‖
      ≤ ∑ j : Fin M, ‖(c j : ℂ) • comm (G j) A‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin M, ∑ a ∈ SA, if a ∈ S j then 2 * ‖G j‖ * ‖A‖ else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hdisj : Disjoint (S j) SA
          · rw [comm_eq_zero_of_disjoint_support (hsuppG j) hsuppA hdisj, smul_zero, norm_zero]
            exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
          · rw [Finset.not_disjoint_iff] at hdisj
            obtain ⟨a₀, ha₀S, ha₀A⟩ := hdisj
            have h1 : ‖(c j : ℂ) • comm (G j) A‖ ≤ 2 * ‖G j‖ * ‖A‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              calc |c j| * ‖comm (G j) A‖
                  ≤ 1 * ‖comm (G j) A‖ := mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)
                _ = ‖comm (G j) A‖ := one_mul _
                _ ≤ 2 * ‖G j‖ * ‖A‖ := (concreteMatrixOpNorm (Reg N)).comm_le (G j) A
            have h2 : (if a₀ ∈ S j then 2 * ‖G j‖ * ‖A‖ else 0) ≤
                ∑ a ∈ SA, if a ∈ S j then 2 * ‖G j‖ * ‖A‖ else 0 :=
              Finset.single_le_sum
                (f := fun a => if a ∈ S j then 2 * ‖G j‖ * ‖A‖ else 0)
                (fun a _ => by split_ifs <;> positivity) ha₀A
            rw [ite_eq_left_iff.mpr (fun hn => absurd ha₀S hn)] at h2
            exact h1.trans h2
    _ = ∑ a ∈ SA, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), 2 * ‖G j‖ * ‖A‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ a ∈ SA, (2 * ‖A‖) * ∑ j ∈ Finset.univ.filter (fun j => a ∈ S j), ‖G j‖ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ _a ∈ SA, (2 * ‖A‖) * J := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact mul_le_mul_of_nonneg_left (hJ a) (by positivity)
    _ = (SA.card : ℝ) * ((2 * ‖A‖) * J) := by simp [nsmul_eq_mul]
    _ ≤ (kA : ℝ) * ((2 * ‖A‖) * J) := by
          have hkR : (SA.card : ℝ) ≤ (kA : ℝ) := by exact_mod_cast hkA
          exact mul_le_mul_of_nonneg_right hkR (by positivity)
    _ = 2 * (kA : ℝ) * J * ‖A‖ := by ring

/-- **Linear-in-`N` Commutator Norm Bound for Two Local Hamiltonians**:
For two local Hamiltonians `H₁` (support size `≤ k₁`, local strength `≤ J₁`) and `H₂` (local
strength `≤ J₂`), `‖[H₁, H₂]‖ ≤ 2 * k₁ * J₁ * J₂ * N` (scaling linearly in `N`, not `N²`!). -/
theorem localHam_comm_localHam_norm_le {N M₁ M₂ k₁ : ℕ}
    (S₁ : Fin M₁ → Finset (Fin N)) (G₁ : Fin M₁ → Matrix (Reg N) (Reg N) ℂ) (c₁ : Fin M₁ → ℝ)
    (S₂ : Fin M₂ → Finset (Fin N)) (G₂ : Fin M₂ → Matrix (Reg N) (Reg N) ℂ) (c₂ : Fin M₂ → ℝ)
    {J₁ J₂ : ℝ}
    (hsupp₁ : ∀ j, SupportedOn (S₁ j) (G₁ j))
    (hsupp₂ : ∀ j, SupportedOn (S₂ j) (G₂ j))
    (hk₁ : ∀ j, (S₁ j).card ≤ k₁)
    (hne₁ : ∀ j, (S₁ j).Nonempty)
    (hc₁ : ∀ j, |c₁ j| ≤ 1) (hc₂ : ∀ j, |c₂ j| ≤ 1)
    (hJ₂0 : 0 ≤ J₂)
    (hJ₁ : ∀ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S₁ j), ‖G₁ j‖ ≤ J₁)
    (hJ₂ : ∀ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S₂ j), ‖G₂ j‖ ≤ J₂) :
    ‖comm (∑ j : Fin M₁, (c₁ j : ℂ) • G₁ j) (∑ j : Fin M₂, (c₂ j : ℂ) • G₂ j)‖ ≤
      2 * (k₁ : ℝ) * J₁ * J₂ * (N : ℝ) := by
  have hcomm_sum : comm (∑ j : Fin M₁, (c₁ j : ℂ) • G₁ j) (∑ l : Fin M₂, (c₂ l : ℂ) • G₂ l) =
      ∑ j : Fin M₁, (c₁ j : ℂ) • (-comm (∑ l : Fin M₂, (c₂ l : ℂ) • G₂ l) (G₁ j)) := by
    unfold comm
    simp only [Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, neg_sub]
    congr 1
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm]
  rw [hcomm_sum]
  calc ‖∑ j : Fin M₁, (c₁ j : ℂ) • (-comm (∑ l : Fin M₂, (c₂ l : ℂ) • G₂ l) (G₁ j))‖
      ≤ ∑ j : Fin M₁, ‖(c₁ j : ℂ) • (-comm (∑ l : Fin M₂, (c₂ l : ℂ) • G₂ l) (G₁ j))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin M₁, (2 * (k₁ : ℝ) * J₂) * ‖G₁ j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |c₁ j| * ‖comm (∑ l : Fin M₂, (c₂ l : ℂ) • G₂ l) (G₁ j)‖ ≤
              ‖comm (∑ l : Fin M₂, (c₂ l : ℂ) • G₂ l) (G₁ j)‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (hc₁ j)
          have h2 := localHam_comm_localOp_norm_le S₂ G₂ c₂ (S₁ j) (G₁ j) hsupp₂ (hsupp₁ j)
            (hk₁ j) hc₂ hJ₂0 hJ₂
          exact h1.trans (h2.trans_eq (by ring))
    _ = (2 * (k₁ : ℝ) * J₂) * ∑ j : Fin M₁, ‖G₁ j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (k₁ : ℝ) * J₂) * ((N : ℝ) * J₁) :=
          mul_le_mul_of_nonneg_left (localFamily_sum_norm_le S₁ G₁ hne₁ hJ₁) (by positivity)
    _ = 2 * (k₁ : ℝ) * J₁ * J₂ * (N : ℝ) := by ring

/-- **Unconditional Lemma A.2 (Local-Hamiltonian Effective Evolution Approximation)**:
Given any finite list of `k`-local Hermitian layers `H_i = ∑_j c_{i,j} G_{i,j}` with `|c_{i,j}| ≤ 1`,
local interaction strength `≤ J`, and nonnegative evolution times `τ_i ≥ 0` summing to `T = ∑ τ_i`:
there exists a concrete time-independent Hermitian effective Hamiltonian `H_eff` with
1. `‖H_eff‖ ≤ N * J`,
2. `‖comm H_eff O‖ ≤ 2 * N * J * ‖O‖` for ANY observable `O` (including global Pauli strings),
3. `‖comm H_eff O‖ ≤ 2 * k * J * J_O * N` for any local Hamiltonian `O` of local strength `≤ J_O`,
4. `‖orderedExpProd (layers) - HamiltonianEvolution H_eff T‖ ≤ (1 / 2) * k * J² * N * T²`
(unconditionally for ALL `N ≥ 1` and ALL `T ≥ 0`!). -/
theorem lemmaA2_local_circuit_unconditional {N M k : ℕ} {α : Type*} (l : List α)
    (S : α → Fin M → Finset (Fin N))
    (G : α → Fin M → Matrix (Reg N) (Reg N) ℂ)
    (c : α → Fin M → ℝ) (τ : α → ℝ) {J : ℝ}
    (hτ : ∀ a ∈ l, 0 ≤ τ a)
    (hH : ∀ a ∈ l, ∀ j, (G a j).IsHermitian)
    (hsupp : ∀ a ∈ l, ∀ j, SupportedOn (S a j) (G a j))
    (hk : ∀ a ∈ l, ∀ j, (S a j).card ≤ k)
    (hne : ∀ a ∈ l, ∀ j, (S a j).Nonempty)
    (hc : ∀ a ∈ l, ∀ j, |c a j| ≤ 1)
    (hJ0 : 0 ≤ J)
    (hJ : ∀ a ∈ l, ∀ q : Fin N, ∑ j ∈ Finset.univ.filter (fun j => q ∈ S a j), ‖G a j‖ ≤ J) :
    let layH : α → Matrix (Reg N) (Reg N) ℂ := fun a => ∑ j : Fin M, (c a j : ℂ) • G a j
    let T : ℝ := (l.map τ).sum
    ∃ H_eff : Matrix (Reg N) (Reg N) ℂ,
      H_eff.IsHermitian ∧
      ‖H_eff‖ ≤ (N : ℝ) * J ∧
      (∀ O : Matrix (Reg N) (Reg N) ℂ, ‖comm H_eff O‖ ≤ 2 * (N : ℝ) * J * ‖O‖) ∧
      (∀ (MO : ℕ) (SO : Fin MO → Finset (Fin N)) (GO : Fin MO → Matrix (Reg N) (Reg N) ℂ)
          (cO : Fin MO → ℝ) (JO : ℝ),
        (∀ j, SupportedOn (SO j) (GO j)) → (∀ j, |cO j| ≤ 1) → 0 ≤ JO →
        (∀ q : Fin N, ∑ j ∈ Finset.univ.filter (fun j => q ∈ SO j), ‖GO j‖ ≤ JO) →
        ‖comm H_eff (∑ j : Fin MO, (cO j : ℂ) • GO j)‖ ≤ 2 * (k : ℝ) * J * JO * (N : ℝ)) ∧
      ‖orderedExpProd (l.map fun a => (τ a : ℂ) • layH a) - HamiltonianEvolution H_eff T‖ ≤
        (1 / 2 : ℝ) * (k : ℝ) * J ^ 2 * (N : ℝ) * T ^ 2 := by
  dsimp only
  let layH : α → Matrix (Reg N) (Reg N) ℂ := fun a => ∑ j : Fin M, (c a j : ℂ) • G a j
  let T : ℝ := (l.map τ).sum
  have hT0 : 0 ≤ T := List.sum_nonneg fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hτ a ha
  have hlayH_herm : ∀ a ∈ l, (layH a).IsHermitian := fun a ha => by
    change (∑ j : Fin M, (c a j : ℂ) • G a j)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, (hH a ha j).eq]
    simp [RCLike.star_def]
  have hlayH_norm : ∀ a ∈ l, ‖layH a‖ ≤ (N : ℝ) * J := fun a ha =>
    localHam_norm_le (S a) (G a) (c a) (hc a ha) (hne a ha) (hJ a ha)
  have hlayH_comm : ∀ a ∈ l, ∀ b ∈ l, ‖comm (layH b) (layH a)‖ ≤ 2 * (k : ℝ) * J ^ 2 * (N : ℝ) := by
    intro a ha b hb
    have h := localHam_comm_localHam_norm_le (S b) (G b) (c b) (S a) (G a) (c a)
      (hsupp b hb) (hsupp a ha) (hk b hb) (hne b hb) (hc b hb) (hc a ha) hJ0 (hJ b hb) (hJ a ha)
    exact h.trans_eq (by ring)
  have htabs : (l.map fun a => |τ a|).sum = T := by
    dsimp [T]
    congr 1
    exact List.map_congr_left fun a ha => abs_of_nonneg (hτ a ha)
  rcases eq_or_lt_of_le hT0 with hTz | hTpos
  · -- Case T = 0: every τ a = 0, so H_eff = 0 works with error 0!
    refine ⟨0, by simp [Matrix.IsHermitian], by rw [norm_zero]; positivity,
      fun O => by simp [comm]; positivity,
      fun _ _ _ _ _ _ _ hJO _ => by simp [comm]; positivity, ?_⟩
    have hzero : ∀ a ∈ l, τ a = 0 := by
      have hsub : ∀ (m : List α), (∀ a ∈ m, 0 ≤ τ a) → (m.map τ).sum = 0 → ∀ a ∈ m, τ a = 0 := by
        intro m hm hsum
        induction m with
        | nil => intro a ha; exact absurd ha List.not_mem_nil
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons] at hsum
          have hx0 : 0 ≤ τ x := hm x List.mem_cons_self
          have hxs0 : 0 ≤ (xs.map τ).sum := List.sum_nonneg fun y hy => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy; exact hm b (List.mem_cons_of_mem x hb)
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hmem
          · linarith
          · exact ih (fun b hb => hm b (List.mem_cons_of_mem x hb)) (by linarith) a hmem
      exact hsub l hτ hTz.symm
    have hord1 : orderedExpProd (l.map fun a => (τ a : ℂ) • layH a) = 1 := by
      have hgen : ∀ (m : List α), (∀ a ∈ m, τ a = 0) →
          orderedExpProd (m.map fun a => (τ a : ℂ) • layH a) = 1 := by
        intro m hm
        induction m with
        | nil => simp [orderedExpProd]
        | cons x xs ih =>
          simp only [List.map_cons, orderedExpProd, hm x List.mem_cons_self, Complex.ofReal_zero,
            zero_smul, HamiltonianEvolution, smul_zero, NormedSpace.exp_zero, Matrix.mul_one]
          exact ih fun b hb => hm b (List.mem_cons_of_mem x hb)
      exact hgen l hzero
    rw [hord1, show (l.map τ).sum = 0 from hTz.symm]
    simp [HamiltonianEvolution]
  · -- Case T > 0: H_eff = (1 / T) ∑ τ_a layH a (convex combination of local layer Hamiltonians!)
    let H_eff : Matrix (Reg N) (Reg N) ℂ :=
      (((1 / T : ℝ) : ℂ)) • (l.map fun a => (τ a : ℂ) • layH a).sum
    have hHeff_herm : H_eff.IsHermitian := by
      change ((((1 / T : ℝ) : ℂ)) • (l.map fun a => (τ a : ℂ) • layH a).sum)ᴴ = _
      rw [Matrix.conjTranspose_smul]
      have hsumH : (l.map fun a => (τ a : ℂ) • layH a).sum.IsHermitian := by
        apply list_sum_isHermitian
        intro A hA
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA
        change ((τ a : ℂ) • layH a)ᴴ = _
        rw [Matrix.conjTranspose_smul, (hlayH_herm a ha).eq]
        simp [RCLike.star_def]
      rw [hsumH.eq, Complex.star_def, Complex.conj_ofReal]
    have hHeff_norm : ‖H_eff‖ ≤ (N : ℝ) * J := by
      dsimp [H_eff]
      rw [norm_smul]
      simp only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hTpos)]
      have hsum_le : ‖(l.map fun a => (τ a : ℂ) • layH a).sum‖ ≤ T * ((N : ℝ) * J) := by
        have hgen : ∀ (m : List α), (∀ a ∈ m, 0 ≤ τ a) → (∀ a ∈ m, ‖layH a‖ ≤ (N : ℝ) * J) →
            ‖(m.map fun a => (τ a : ℂ) • layH a).sum‖ ≤ (m.map τ).sum * ((N : ℝ) * J) := by
          intro m hm1 hm2
          induction m with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 : ‖(τ x : ℂ) • layH x‖ ≤ τ x * ((N : ℝ) * J) := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hm1 x List.mem_cons_self)]
              exact mul_le_mul_of_nonneg_left (hm2 x List.mem_cons_self) (hm1 x List.mem_cons_self)
            have h2 := ih (fun b hb => hm1 b (List.mem_cons_of_mem x hb))
              (fun b hb => hm2 b (List.mem_cons_of_mem x hb))
            have htri := norm_add_le ((τ x : ℂ) • layH x)
              ((xs.map fun a => (τ a : ℂ) • layH a).sum)
            linarith
        exact hgen l hτ hlayH_norm
      have h1 := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hT0)
      have hcancel : (1 / T) * (T * ((N : ℝ) * J)) = (N : ℝ) * J := by
        field_simp [ne_of_gt hTpos]
      exact h1.trans_eq hcancel
    have hHeff_comm_O : ∀ O : Matrix (Reg N) (Reg N) ℂ, ‖comm H_eff O‖ ≤ 2 * (N : ℝ) * J * ‖O‖ := by
      intro O
      have h1 := norm_comm_le H_eff O
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHeff_norm (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg O)
      linarith
    have hHeff_comm_loc : ∀ (MO : ℕ) (SO : Fin MO → Finset (Fin N))
        (GO : Fin MO → Matrix (Reg N) (Reg N) ℂ) (cO : Fin MO → ℝ) (JO : ℝ),
        (∀ j, SupportedOn (SO j) (GO j)) → (∀ j, |cO j| ≤ 1) → 0 ≤ JO →
        (∀ q : Fin N, ∑ j ∈ Finset.univ.filter (fun j => q ∈ SO j), ‖GO j‖ ≤ JO) →
        ‖comm H_eff (∑ j : Fin MO, (cO j : ℂ) • GO j)‖ ≤ 2 * (k : ℝ) * J * JO * (N : ℝ) := by
      intro MO SO GO cO JO hsuppO hcO hJO0 hJO
      let O := ∑ j : Fin MO, (cO j : ℂ) • GO j
      have hcomm_smul : comm H_eff O =
          (((1 / T : ℝ) : ℂ)) • comm (l.map fun a => (τ a : ℂ) • layH a).sum O := by
        dsimp [H_eff]; unfold comm; simp [smul_sub]
      rw [hcomm_smul, norm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hTpos)]
      have hsum_comm : ‖comm (l.map fun a => (τ a : ℂ) • layH a).sum O‖ ≤
          T * (2 * (k : ℝ) * J * JO * (N : ℝ)) := by
        have hgen : ∀ (m : List α), (∀ a ∈ m, 0 ≤ τ a) →
            (∀ a ∈ m, ‖comm (layH a) O‖ ≤ 2 * (k : ℝ) * J * JO * (N : ℝ)) →
            ‖comm (m.map fun a => (τ a : ℂ) • layH a).sum O‖ ≤
              (m.map τ).sum * (2 * (k : ℝ) * J * JO * (N : ℝ)) := by
          intro m hm1 hm2
          induction m with
          | nil => simp [comm]
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            have hadd : comm ((τ x : ℂ) • layH x + (xs.map fun a => (τ a : ℂ) • layH a).sum) O =
                (τ x : ℂ) • comm (layH x) O +
                  comm (xs.map fun a => (τ a : ℂ) • layH a).sum O := by
              unfold comm; simp [Matrix.add_mul, Matrix.mul_add, smul_sub]; abel
            rw [hadd]
            have h1 : ‖(τ x : ℂ) • comm (layH x) O‖ ≤
                τ x * (2 * (k : ℝ) * J * JO * (N : ℝ)) := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hm1 x List.mem_cons_self)]
              exact mul_le_mul_of_nonneg_left (hm2 x List.mem_cons_self) (hm1 x List.mem_cons_self)
            have h2 := ih (fun b hb => hm1 b (List.mem_cons_of_mem x hb))
              (fun b hb => hm2 b (List.mem_cons_of_mem x hb))
            have htri := norm_add_le ((τ x : ℂ) • comm (layH x) O)
              (comm (xs.map fun a => (τ a : ℂ) • layH a).sum O)
            linarith
        exact hgen l hτ fun a ha =>
          localHam_comm_localHam_norm_le (S a) (G a) (c a) SO GO cO
            (hsupp a ha) hsuppO (hk a ha) (hne a ha) (hc a ha) hcO hJO0 (hJ a ha) hJO
      have h1 := mul_le_mul_of_nonneg_left hsum_comm (one_div_nonneg.mpr hT0)
      have hcancel : (1 / T) * (T * (2 * (k : ℝ) * J * JO * (N : ℝ))) =
          2 * (k : ℝ) * J * JO * (N : ℝ) := by field_simp [ne_of_gt hTpos]
      exact h1.trans_eq hcancel
    have hevol_eq : HamiltonianEvolution H_eff T =
        HamiltonianEvolution (l.map fun a => (τ a : ℂ) • layH a).sum 1 := by
      unfold HamiltonianEvolution H_eff
      congr 1
      rw [smul_smul]
      congr 1
      have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hTpos)
      push_cast
      field_simp [hTne]
    refine ⟨H_eff, hHeff_herm, hHeff_norm, hHeff_comm_O, hHeff_comm_loc, ?_⟩
    rw [hevol_eq]
    have hmain := orderedExpProd_magnus1_scaled_error l τ layH hlayH_herm (by positivity) hlayH_comm
    rw [htabs] at hmain
    linarith

end UnconditionalMagnusTrotter

/-! ## Section 5: End-to-End Unconditional Theorem A.1, Theorem 1 & Fig. 2 Benchmarks (`c004`) -/

section EndToEndNoBarrenPlateaus

private theorem splitUA_eq_orderedExpProd {I : Type*} [Fintype I] [DecidableEq I] {D M : ℕ}
    (gen : Fin D → Fin M → Matrix I I ℂ) (θ : Fin D → Fin M → ℝ) (n : Fin D)
    (hcomm : ∀ i j k, gen i j * gen i k = gen i k * gen i j)
    (layH : Fin D → Matrix I I ℂ)
    (hlay : ∀ i : Fin D, ∑ j : Fin M, (θ i j : ℂ) • gen i j = layH i) :
    splitUA gen θ n = orderedExpProd (((List.finRange D).drop (n.val + 1)).map layH) := by
  rw [orderedExpProd_eq_reverse_prod]
  unfold splitUA finProdAbove
  congr 2
  rw [List.ofFn_eq_map, ← List.map_drop, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  dsimp [Function.comp_def, layerUnitary]
  rw [finProdLeft_hamiltonianEvolution_eq_sum _ _ (hcomm i), hlay i]

private theorem splitUB_eq_orderedExpProd {I : Type*} [Fintype I] [DecidableEq I] {D M : ℕ}
    (gen : Fin D → Fin M → Matrix I I ℂ) (θ : Fin D → Fin M → ℝ) (n : Fin D)
    (hcomm : ∀ i j k, gen i j * gen i k = gen i k * gen i j)
    (layH : Fin D → Matrix I I ℂ)
    (hlay : ∀ i : Fin D, ∑ j : Fin M, (θ i j : ℂ) • gen i j = layH i) :
    splitUB gen θ n = orderedExpProd (((List.finRange D).take (n.val + 1)).map layH) := by
  rw [orderedExpProd_eq_reverse_prod]
  unfold splitUB finProdUpTo
  congr 2
  rw [List.ofFn_eq_map, ← List.map_take, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  dsimp [Function.comp_def, layerUnitary]
  rw [finProdLeft_hamiltonianEvolution_eq_sum _ _ (hcomm i), hlay i]

private theorem split_time_sum_eq {D : ℕ} (τ : Fin D → ℝ) (n : Fin D) :
    (((List.finRange D).drop (n.val + 1)).map τ).sum +
      (((List.finRange D).take (n.val + 1)).map τ).sum = ∑ i : Fin D, τ i := by
  rw [add_comm, ← List.sum_append, ← List.map_append, List.take_append_drop, ← List.ofFn_eq_map,
    List.sum_ofFn]

/-- **Unconditional Theorem A.1 (Pauli-String & Bounded-Norm Global Observables, Eq. A.16)**:
For ANY qubit count `N ≥ 1`, ANY layer depth `D ≥ 1`, ANY commuting `k`-local Hermitian generator
layers of local strength `≤ J`, ANY density matrix `ρ₀`, and ANY Hermitian observable `O` with
`‖O‖ ≤ C_O` (covering both local and global Pauli strings with `C_O = 1`):
with an EXPLICIT constant `γ > 0` independent of `D` and `N`, whenever `0 ≤ θ_{i,j} ≤ τ_i` and
`∑_{i=1}^D τ_i ≤ γ / N`, the exact calculus cost gradient satisfies `|∂_{n,m} C| ≥ g / 4`. -/
theorem theoremA1_unconditional_bounded_obs {N M D k : ℕ} (hN : 0 < N)
    (S : Fin D → Fin M → Finset (Fin N))
    (gen : Fin D → Fin M → Matrix (Reg N) (Reg N) ℂ)
    (ρ₀ O : Matrix (Reg N) (Reg N) ℂ) (n : Fin D) (m : Fin M)
    {J gMax CO : ℝ}
    (hρ_psd : ρ₀.PosSemidef) (hρ_tr : ρ₀.trace = 1)
    (hO : O.IsHermitian) (hCO_pos : 0 < CO) (hO_norm : ‖O‖ ≤ CO)
    (hH : ∀ i j, (gen i j).IsHermitian)
    (hcomm : ∀ i j l, gen i j * gen i l = gen i l * gen i j)
    (hsupp : ∀ i j, SupportedOn (S i j) (gen i j))
    (hk_le : ∀ i j, (S i j).card ≤ k)
    (hne : ∀ i j, (S i j).Nonempty)
    (hJpos : 0 < J)
    (hJ : ∀ i a, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S i j), ‖gen i j‖ ≤ J)
    (hgMax_pos : 0 < gMax) (hgMax : ‖gen n m‖ ≤ gMax)
    (hg_pos : 0 < ‖(ρ₀ * comm (gen n m) O).trace‖) :
    let g := ‖(ρ₀ * comm (gen n m) O).trace‖
    let C_KQ := J * gMax * (max 1 (2 * CO)) ^ 2
    let γ := min 1 (min (g / (4 * C_KQ)) (g / (16 * (max 1 (k : ℝ)) * J ^ 2 * gMax * CO)))
    0 < γ ∧
    ∀ (θ : Fin D → Fin M → ℝ) (τ : Fin D → ℝ),
      (∀ i j, 0 ≤ θ i j) → (∀ i j, θ i j ≤ τ i) → (∀ i, 0 ≤ τ i) →
      (∑ i : Fin D, τ i) ≤ γ / (N : ℝ) →
      g / 4 ≤ |deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O)
        (θ n m)| := by
  dsimp only
  set g := ‖(ρ₀ * comm (gen n m) O).trace‖
  set M_O := max (1 : ℝ) (2 * CO)
  set C_KQ := J * gMax * M_O ^ 2
  set kR := max (1 : ℝ) (k : ℝ)
  set γ := min 1 (min (g / (4 * C_KQ)) (g / (16 * kR * J ^ 2 * gMax * CO)))
  have hMO1 : 1 ≤ M_O := le_max_left _ _
  have hMO_pos : 0 < M_O := lt_of_lt_of_le zero_lt_one hMO1
  have hCKQ_pos : 0 < C_KQ := by positivity
  have hkR_pos : 0 < kR := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hγ_pos : 0 < γ := by
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · positivity
    · positivity
  refine ⟨hγ_pos, fun θ τ hθ0 hθτ hτ0 hsum_le => ?_⟩
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Normalize layer angles by τ i
  let c : Fin D → Fin M → ℝ := fun i j => if τ i = 0 then 0 else θ i j / τ i
  have hc_le : ∀ i j, |c i j| ≤ 1 := by
    intro i j
    dsimp [c]
    split_ifs with h0
    · simp
    · have hτpos : 0 < τ i := lt_of_le_of_ne (hτ0 i) (Ne.symm h0)
      rw [abs_of_nonneg (div_nonneg (hθ0 i j) (le_of_lt hτpos))]
      exact (div_le_one hτpos).mpr (hθτ i j)
  let layH : Fin D → Matrix (Reg N) (Reg N) ℂ := fun i => ∑ j : Fin M, (c i j : ℂ) • gen i j
  have hlay_eq : ∀ i : Fin D, ∑ j : Fin M, (θ i j : ℂ) • gen i j = (τ i : ℂ) • layH i := by
    intro i
    dsimp [layH]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    dsimp [c]
    split_ifs with h0
    · have hθz : θ i j = 0 := le_antisymm (h0 ▸ hθτ i j) (hθ0 i j)
      simp [h0, hθz]
    · have hτne : (τ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      field_simp [hτne]
  let lA := (List.finRange D).drop (n.val + 1)
  let lB := (List.finRange D).take (n.val + 1)
  let tA := (lA.map τ).sum
  let tB := (lB.map τ).sum
  have htA0 : 0 ≤ tA := List.sum_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hτ0 i
  have htB0 : 0 ≤ tB := List.sum_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hτ0 i
  have htAB_eq : tA + tB = ∑ i : Fin D, τ i := split_time_sum_eq τ n
  have htAB_le : tA + tB ≤ γ / (N : ℝ) := htAB_eq.symm ▸ hsum_le
  -- Apply unconditional Lemma A.2 to lA and lB
  obtain ⟨H_A, hHA_herm, hHA_norm, hHA_commO, _, hA_approx⟩ :=
    lemmaA2_local_circuit_unconditional lA S gen c τ
      (fun i _ => hτ0 i) (fun i _ j => hH i j) (fun i _ j => hsupp i j)
      (fun i _ j => hk_le i j) (fun i _ j => hne i j) (fun i _ j => hc_le i j)
      (le_of_lt hJpos) (fun i _ a => hJ i a)
  obtain ⟨H_B, hHB_herm, hHB_norm, _, _, hB_approx⟩ :=
    lemmaA2_local_circuit_unconditional lB S gen c τ
      (fun i _ => hτ0 i) (fun i _ j => hH i j) (fun i _ j => hsupp i j)
      (fun i _ j => hk_le i j) (fun i _ j => hne i j) (fun i _ j => hc_le i j)
      (le_of_lt hJpos) (fun i _ a => hJ i a)
  have hUA_eq : splitUA gen θ n = orderedExpProd (lA.map fun i => (τ i : ℂ) • layH i) :=
    splitUA_eq_orderedExpProd gen θ n hcomm (fun i => (τ i : ℂ) • layH i) hlay_eq
  have hUB_eq : splitUB gen θ n = orderedExpProd (lB.map fun i => (τ i : ℂ) • layH i) :=
    splitUB_eq_orderedExpProd gen θ n hcomm (fun i => (τ i : ℂ) • layH i) hlay_eq
  -- Unify approximation tolerance ε
  let ε : ℝ := (1 / 2 : ℝ) * kR * J ^ 2 * (N : ℝ) * (γ / (N : ℝ)) ^ 2
  have hεA : ‖splitUA gen θ n - HamiltonianEvolution H_A tA‖ ≤ ε := by
    rw [hUA_eq]
    have h1 : (k : ℝ) ≤ kR := le_max_right _ _
    have htA_le : tA ≤ γ / (N : ℝ) := by linarith
    have htAsq : tA ^ 2 ≤ (γ / (N : ℝ)) ^ 2 := by nlinarith
    calc ‖orderedExpProd (lA.map fun i => (τ i : ℂ) • layH i) - HamiltonianEvolution H_A tA‖
        ≤ (1 / 2 : ℝ) * (k : ℝ) * J ^ 2 * (N : ℝ) * tA ^ 2 := hA_approx
      _ ≤ (1 / 2 : ℝ) * kR * J ^ 2 * (N : ℝ) * (γ / (N : ℝ)) ^ 2 := by gcongr
  have hεB : ‖splitUB gen θ n - HamiltonianEvolution H_B tB‖ ≤ ε := by
    rw [hUB_eq]
    have h1 : (k : ℝ) ≤ kR := le_max_right _ _
    have htB_le : tB ≤ γ / (N : ℝ) := by linarith
    have htBsq : tB ^ 2 ≤ (γ / (N : ℝ)) ^ 2 := by nlinarith
    calc ‖orderedExpProd (lB.map fun i => (τ i : ℂ) • layH i) - HamiltonianEvolution H_B tB‖
        ≤ (1 / 2 : ℝ) * (k : ℝ) * J ^ 2 * (N : ℝ) * tB ^ 2 := hB_approx
      _ ≤ (1 / 2 : ℝ) * kR * J ^ 2 * (N : ℝ) * (γ / (N : ℝ)) ^ 2 := by gcongr
  -- Apply unconditional Concrete Lemma A.1
  have hA1 := concrete_lemmaA1_gradient_perturbation_bound ρ₀ (gen n m) O H_A H_B
    hρ_psd hρ_tr (hH n m) hO hHA_herm hHB_herm htA0 htB0
  have hK_le : max ‖H_B‖ ‖comm H_A O‖ ≤ (N : ℝ) * J * M_O := by
    refine max_le ?_ ?_
    · calc ‖H_B‖ ≤ (N : ℝ) * J := hHB_norm
        _ ≤ (N : ℝ) * J * M_O := le_mul_of_one_le_right (by positivity) hMO1
    · calc ‖comm H_A O‖ ≤ 2 * (N : ℝ) * J * ‖O‖ := hHA_commO O
        _ ≤ 2 * (N : ℝ) * J * CO := by gcongr
        _ = (N : ℝ) * J * (2 * CO) := by ring
        _ ≤ (N : ℝ) * J * M_O := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hQ_le : max ‖comm (gen n m) O‖ ‖gen n m‖ ≤ gMax * M_O := by
    refine max_le ?_ ?_
    · calc ‖comm (gen n m) O‖ ≤ 2 * ‖gen n m‖ * ‖O‖ := norm_comm_le (gen n m) O
        _ ≤ 2 * gMax * CO := by gcongr
        _ = gMax * (2 * CO) := by ring
        _ ≤ gMax * M_O := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hgMax_pos)
    · calc ‖gen n m‖ ≤ gMax := hgMax
        _ ≤ gMax * M_O := le_mul_of_one_le_right (le_of_lt hgMax_pos) hMO1
  have hKQ_small : 2 * max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ * (tA + tB) ≤
      g / 2 := by
    have hγ1 : γ ≤ g / (4 * C_KQ) := (min_le_right _ _).trans (min_le_left _ _)
    have hprod : max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ ≤ (N : ℝ) * C_KQ := by
      calc max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖
          ≤ ((N : ℝ) * J * M_O) * (gMax * M_O) :=
            mul_le_mul hK_le hQ_le (le_trans (norm_nonneg _) (le_max_right _ _)) (by positivity)
        _ = (N : ℝ) * C_KQ := by dsimp [C_KQ]; ring
    calc 2 * max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ * (tA + tB)
        ≤ 2 * ((N : ℝ) * C_KQ) * (γ / (N : ℝ)) := by
          have h2 : 2 * max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ ≤
              2 * ((N : ℝ) * C_KQ) := by linarith
          exact mul_le_mul h2 htAB_le (add_nonneg htA0 htB0) (by positivity)
      _ = 2 * C_KQ * γ := by field_simp [ne_of_gt hNR_pos]
      _ ≤ 2 * C_KQ * (g / (4 * C_KQ)) := mul_le_mul_of_nonneg_left hγ1 (by positivity)
      _ = g / 2 := by field_simp [ne_of_gt hCKQ_pos]; ring
  have hEff_ge : g / 2 ≤ |twoTimeGrad ρ₀ (gen n m) O H_A H_B tA tB| := hA1.2 hKQ_small
  -- Apply unconditional Concrete Lemma A.3
  have hA3_cplx := concrete_lemmaA3_unitary_approx_commutator_error ρ₀ (gen n m) O
    (splitUB gen θ n) (splitUA gen θ n)
    (HamiltonianEvolution H_B tB) (HamiltonianEvolution H_A tA)
    hρ_psd hρ_tr
    (splitUB_mem_unitaryGroup gen θ hH n) (splitUA_mem_unitaryGroup gen θ hH n)
    (hamiltonianEvolution_unitary hHB_herm tB) (hamiltonianEvolution_unitary hHA_herm tA)
    hεB hεA
  have hA3_real :
      |deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O) (θ n m) -
        twoTimeGrad ρ₀ (gen n m) O H_A H_B tA tB| ≤ 8 * ε * ‖gen n m‖ * ‖O‖ := by
    rw [parameterizedCircuit_cost_deriv_eq gen θ ρ₀ O n m hH hcomm]
    unfold twoTimeGrad
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hA3_cplx
  have hε_small : 8 * ε * ‖gen n m‖ * ‖O‖ ≤ g / 4 := by
    have hγ_le1 : γ ≤ 1 := min_le_left _ _
    have hγ2 : γ ≤ g / (16 * kR * J ^ 2 * gMax * CO) := (min_le_right _ _).trans (min_le_right _ _)
    have hγsq : γ ^ 2 ≤ γ := by nlinarith
    have hε_simp : ε = (1 / 2 : ℝ) * kR * J ^ 2 * γ ^ 2 / (N : ℝ) := by
      dsimp [ε]; field_simp [ne_of_gt hNR_pos]
    have hε_le : ε ≤ (1 / 2 : ℝ) * kR * J ^ 2 * γ := by
      rw [hε_simp]
      calc (1 / 2 : ℝ) * kR * J ^ 2 * γ ^ 2 / (N : ℝ)
          ≤ (1 / 2 : ℝ) * kR * J ^ 2 * γ ^ 2 / 1 := by
            exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hNR_ge1
        _ = (1 / 2 : ℝ) * kR * J ^ 2 * γ ^ 2 := div_one _
        _ ≤ (1 / 2 : ℝ) * kR * J ^ 2 * γ := by gcongr
    calc 8 * ε * ‖gen n m‖ * ‖O‖
        ≤ 8 * ((1 / 2 : ℝ) * kR * J ^ 2 * γ) * gMax * CO := by gcongr
      _ = (4 * kR * J ^ 2 * gMax * CO) * γ := by ring
      _ ≤ (4 * kR * J ^ 2 * gMax * CO) * (g / (16 * kR * J ^ 2 * gMax * CO)) :=
          mul_le_mul_of_nonneg_left hγ2 (by positivity)
      _ = g / 4 := by
          have hden : 16 * kR * J ^ 2 * gMax * CO ≠ 0 := by positivity
          field_simp [hden]; ring
  have hrev := abs_sub_abs_le_abs_sub
    (twoTimeGrad ρ₀ (gen n m) O H_A H_B tA tB)
    (deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O) (θ n m))
  rw [abs_sub_comm] at hrev
  linarith

/-- **Unconditional Theorem A.1 (Local-Hamiltonian Observables `O = ∑ c_α O_α`, Eq. A.16)**:
For ANY qubit count `N ≥ 1`, ANY layer depth `D ≥ 1`, ANY commuting `k`-local Hermitian generator
layers of local strength `≤ J`, ANY density matrix `ρ₀`, and ANY local Hamiltonian observable
`O = ∑ α, c_α O_α` with local strength `≤ J_O` (so `‖O‖ ≤ N * J_O`, covering e.g. the Heisenberg
and cluster Hamiltonians `H₁, H₂` of Eqs. 9–10!):
the `N` factors in `ε = O(γ² / N)` and `‖O‖ = O(N)` cancel identically, yielding an EXPLICIT
constant `γ > 0` independent of BOTH `D` and `N` such that `|∂_{n,m} C| ≥ g / 4` for ALL `N ≥ 1`
and ALL `D ≥ 1` whenever `∑_{i=1}^D τ_i ≤ γ / N`. -/
theorem theoremA1_unconditional_localHam_obs {N M D k MO : ℕ} (hN : 0 < N)
    (S : Fin D → Fin M → Finset (Fin N))
    (gen : Fin D → Fin M → Matrix (Reg N) (Reg N) ℂ)
    (ρ₀ : Matrix (Reg N) (Reg N) ℂ)
    (SO : Fin MO → Finset (Fin N)) (GO : Fin MO → Matrix (Reg N) (Reg N) ℂ) (cO : Fin MO → ℝ)
    (n : Fin D) (m : Fin M)
    {J JO gMax : ℝ}
    (hρ_psd : ρ₀.PosSemidef) (hρ_tr : ρ₀.trace = 1)
    (hGO_herm : ∀ α, (GO α).IsHermitian)
    (hSO : ∀ α, SupportedOn (SO α) (GO α))
    (hSO_ne : ∀ α, (SO α).Nonempty)
    (hcO : ∀ α, |cO α| ≤ 1)
    (hJO_pos : 0 < JO)
    (hJO : ∀ a : Fin N, ∑ α ∈ Finset.univ.filter (fun α => a ∈ SO α), ‖GO α‖ ≤ JO)
    (hH : ∀ i j, (gen i j).IsHermitian)
    (hcomm : ∀ i j l, gen i j * gen i l = gen i l * gen i j)
    (hsupp : ∀ i j, SupportedOn (S i j) (gen i j))
    (hk_le : ∀ i j, (S i j).card ≤ k)
    (hne : ∀ i j, (S i j).Nonempty)
    (hJpos : 0 < J)
    (hJ : ∀ i a, ∑ j ∈ Finset.univ.filter (fun j => a ∈ S i j), ‖gen i j‖ ≤ J)
    (hgMax_pos : 0 < gMax) (hgMax : ‖gen n m‖ ≤ gMax)
    (hg_pos : 0 < ‖(ρ₀ * comm (gen n m) (∑ α : Fin MO, (cO α : ℂ) • GO α)).trace‖) :
    let O := ∑ α : Fin MO, (cO α : ℂ) • GO α
    let g := ‖(ρ₀ * comm (gen n m) O).trace‖
    let kR := max (1 : ℝ) (k : ℝ)
    let C_KQ := J * gMax * (max 1 (2 * kR * JO)) ^ 2
    let γ := min 1 (min (g / (4 * C_KQ)) (g / (16 * kR * J ^ 2 * gMax * JO)))
    0 < γ ∧
    ∀ (θ : Fin D → Fin M → ℝ) (τ : Fin D → ℝ),
      (∀ i j, 0 ≤ θ i j) → (∀ i j, θ i j ≤ τ i) → (∀ i, 0 ≤ τ i) →
      (∑ i : Fin D, τ i) ≤ γ / (N : ℝ) →
      g / 4 ≤ |deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O)
        (θ n m)| := by
  dsimp only
  set O := ∑ α : Fin MO, (cO α : ℂ) • GO α
  set g := ‖(ρ₀ * comm (gen n m) O).trace‖
  set kR := max (1 : ℝ) (k : ℝ)
  set M_O := max (1 : ℝ) (2 * kR * JO)
  set C_KQ := J * gMax * M_O ^ 2
  set γ := min 1 (min (g / (4 * C_KQ)) (g / (16 * kR * J ^ 2 * gMax * JO)))
  have hO_herm : O.IsHermitian := by
    change (∑ α : Fin MO, (cO α : ℂ) • GO α)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.conjTranspose_smul, (hGO_herm α).eq]; simp [RCLike.star_def]
  have hO_norm : ‖O‖ ≤ (N : ℝ) * JO := localHam_norm_le SO GO cO hcO hSO_ne hJO
  have hMO1 : 1 ≤ M_O := le_max_left _ _
  have hMO_pos : 0 < M_O := lt_of_lt_of_le zero_lt_one hMO1
  have hCKQ_pos : 0 < C_KQ := by positivity
  have hkR_pos : 0 < kR := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hγ_pos : 0 < γ := by
    refine lt_min zero_lt_one (lt_min ?_ ?_) <;> positivity
  refine ⟨hγ_pos, fun θ τ hθ0 hθτ hτ0 hsum_le => ?_⟩
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : Fin D → Fin M → ℝ := fun i j => if τ i = 0 then 0 else θ i j / τ i
  have hc_le : ∀ i j, |c i j| ≤ 1 := by
    intro i j; dsimp [c]; split_ifs with h0
    · simp
    · have hτpos : 0 < τ i := lt_of_le_of_ne (hτ0 i) (Ne.symm h0)
      rw [abs_of_nonneg (div_nonneg (hθ0 i j) (le_of_lt hτpos))]
      exact (div_le_one hτpos).mpr (hθτ i j)
  let layH : Fin D → Matrix (Reg N) (Reg N) ℂ := fun i => ∑ j : Fin M, (c i j : ℂ) • gen i j
  have hlay_eq : ∀ i : Fin D, ∑ j : Fin M, (θ i j : ℂ) • gen i j = (τ i : ℂ) • layH i := by
    intro i; dsimp [layH]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]; congr 1; dsimp [c]; split_ifs with h0
    · have hθz : θ i j = 0 := le_antisymm (h0 ▸ hθτ i j) (hθ0 i j); simp [h0, hθz]
    · have hτne : (τ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0; field_simp [hτne]
  let lA := (List.finRange D).drop (n.val + 1)
  let lB := (List.finRange D).take (n.val + 1)
  let tA := (lA.map τ).sum
  let tB := (lB.map τ).sum
  have htA0 : 0 ≤ tA := List.sum_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hτ0 i
  have htB0 : 0 ≤ tB := List.sum_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hτ0 i
  have htAB_eq : tA + tB = ∑ i : Fin D, τ i := split_time_sum_eq τ n
  have htAB_le : tA + tB ≤ γ / (N : ℝ) := htAB_eq.symm ▸ hsum_le
  obtain ⟨H_A, hHA_herm, _, _, hHA_commLoc, hA_approx⟩ :=
    lemmaA2_local_circuit_unconditional lA S gen c τ
      (fun i _ => hτ0 i) (fun i _ j => hH i j) (fun i _ j => hsupp i j)
      (fun i _ j => hk_le i j) (fun i _ j => hne i j) (fun i _ j => hc_le i j)
      (le_of_lt hJpos) (fun i _ a => hJ i a)
  obtain ⟨H_B, hHB_herm, hHB_norm, _, _, hB_approx⟩ :=
    lemmaA2_local_circuit_unconditional lB S gen c τ
      (fun i _ => hτ0 i) (fun i _ j => hH i j) (fun i _ j => hsupp i j)
      (fun i _ j => hk_le i j) (fun i _ j => hne i j) (fun i _ j => hc_le i j)
      (le_of_lt hJpos) (fun i _ a => hJ i a)
  have hUA_eq : splitUA gen θ n = orderedExpProd (lA.map fun i => (τ i : ℂ) • layH i) :=
    splitUA_eq_orderedExpProd gen θ n hcomm (fun i => (τ i : ℂ) • layH i) hlay_eq
  have hUB_eq : splitUB gen θ n = orderedExpProd (lB.map fun i => (τ i : ℂ) • layH i) :=
    splitUB_eq_orderedExpProd gen θ n hcomm (fun i => (τ i : ℂ) • layH i) hlay_eq
  let ε : ℝ := (1 / 2 : ℝ) * kR * J ^ 2 * (N : ℝ) * (γ / (N : ℝ)) ^ 2
  have hk_le_kR : (k : ℝ) ≤ kR := le_max_right _ _
  have hεA : ‖splitUA gen θ n - HamiltonianEvolution H_A tA‖ ≤ ε := by
    rw [hUA_eq]
    have htAsq : tA ^ 2 ≤ (γ / (N : ℝ)) ^ 2 := by nlinarith
    calc ‖orderedExpProd (lA.map fun i => (τ i : ℂ) • layH i) - HamiltonianEvolution H_A tA‖
        ≤ (1 / 2 : ℝ) * (k : ℝ) * J ^ 2 * (N : ℝ) * tA ^ 2 := hA_approx
      _ ≤ (1 / 2 : ℝ) * kR * J ^ 2 * (N : ℝ) * (γ / (N : ℝ)) ^ 2 := by gcongr
  have hεB : ‖splitUB gen θ n - HamiltonianEvolution H_B tB‖ ≤ ε := by
    rw [hUB_eq]
    have htBsq : tB ^ 2 ≤ (γ / (N : ℝ)) ^ 2 := by nlinarith
    calc ‖orderedExpProd (lB.map fun i => (τ i : ℂ) • layH i) - HamiltonianEvolution H_B tB‖
        ≤ (1 / 2 : ℝ) * (k : ℝ) * J ^ 2 * (N : ℝ) * tB ^ 2 := hB_approx
      _ ≤ (1 / 2 : ℝ) * kR * J ^ 2 * (N : ℝ) * (γ / (N : ℝ)) ^ 2 := by gcongr
  have hA1 := concrete_lemmaA1_gradient_perturbation_bound ρ₀ (gen n m) O H_A H_B
    hρ_psd hρ_tr (hH n m) hO_herm hHA_herm hHB_herm htA0 htB0
  have hK_le : max ‖H_B‖ ‖comm H_A O‖ ≤ (N : ℝ) * J * M_O := by
    refine max_le ?_ ?_
    · exact hHB_norm.trans (le_mul_of_one_le_right (by positivity) hMO1)
    · have h1 := hHA_commLoc MO SO GO cO JO hSO hcO (le_of_lt hJO_pos) hJO
      calc ‖comm H_A O‖ ≤ 2 * (k : ℝ) * J * JO * (N : ℝ) := h1
        _ ≤ 2 * kR * J * JO * (N : ℝ) := by gcongr
        _ = (N : ℝ) * J * (2 * kR * JO) := by ring
        _ ≤ (N : ℝ) * J * M_O := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hQ_le : max ‖comm (gen n m) O‖ ‖gen n m‖ ≤ gMax * M_O := by
    refine max_le ?_ ?_
    · have h1 : ‖comm (gen n m) O‖ = ‖comm O (gen n m)‖ := by
        have : comm (gen n m) O = -comm O (gen n m) := by unfold comm; abel
        rw [this, norm_neg]
      rw [h1]
      have h2 := localHam_comm_localOp_norm_le SO GO cO (S n m) (gen n m) hSO (hsupp n m)
        (hk_le n m) hcO (le_of_lt hJO_pos) hJO
      calc ‖comm O (gen n m)‖ ≤ 2 * (k : ℝ) * JO * ‖gen n m‖ := h2
        _ ≤ 2 * kR * JO * gMax := by gcongr
        _ = gMax * (2 * kR * JO) := by ring
        _ ≤ gMax * M_O := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hgMax_pos)
    · exact hgMax.trans (le_mul_of_one_le_right (le_of_lt hgMax_pos) hMO1)
  have hKQ_small : 2 * max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ * (tA + tB) ≤
      g / 2 := by
    have hγ1 : γ ≤ g / (4 * C_KQ) := (min_le_right _ _).trans (min_le_left _ _)
    have hprod : max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ ≤ (N : ℝ) * C_KQ := by
      calc max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖
          ≤ ((N : ℝ) * J * M_O) * (gMax * M_O) :=
            mul_le_mul hK_le hQ_le (le_trans (norm_nonneg _) (le_max_right _ _)) (by positivity)
        _ = (N : ℝ) * C_KQ := by dsimp [C_KQ]; ring
    calc 2 * max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ * (tA + tB)
        ≤ 2 * ((N : ℝ) * C_KQ) * (γ / (N : ℝ)) := by
          have h2 : 2 * max ‖H_B‖ ‖comm H_A O‖ * max ‖comm (gen n m) O‖ ‖gen n m‖ ≤
              2 * ((N : ℝ) * C_KQ) := by linarith
          exact mul_le_mul h2 htAB_le (add_nonneg htA0 htB0) (by positivity)
      _ = 2 * C_KQ * γ := by field_simp [ne_of_gt hNR_pos]
      _ ≤ 2 * C_KQ * (g / (4 * C_KQ)) := mul_le_mul_of_nonneg_left hγ1 (by positivity)
      _ = g / 2 := by field_simp [ne_of_gt hCKQ_pos]; ring
  have hEff_ge : g / 2 ≤ |twoTimeGrad ρ₀ (gen n m) O H_A H_B tA tB| := hA1.2 hKQ_small
  have hA3_cplx := concrete_lemmaA3_unitary_approx_commutator_error ρ₀ (gen n m) O
    (splitUB gen θ n) (splitUA gen θ n)
    (HamiltonianEvolution H_B tB) (HamiltonianEvolution H_A tA)
    hρ_psd hρ_tr
    (splitUB_mem_unitaryGroup gen θ hH n) (splitUA_mem_unitaryGroup gen θ hH n)
    (hamiltonianEvolution_unitary hHB_herm tB) (hamiltonianEvolution_unitary hHA_herm tA)
    hεB hεA
  have hA3_real :
      |deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O) (θ n m) -
        twoTimeGrad ρ₀ (gen n m) O H_A H_B tA tB| ≤ 8 * ε * ‖gen n m‖ * ‖O‖ := by
    rw [parameterizedCircuit_cost_deriv_eq gen θ ρ₀ O n m hH hcomm]
    unfold twoTimeGrad
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hA3_cplx
  have hε_small : 8 * ε * ‖gen n m‖ * ‖O‖ ≤ g / 4 := by
    have hγ_le1 : γ ≤ 1 := min_le_left _ _
    have hγ2 : γ ≤ g / (16 * kR * J ^ 2 * gMax * JO) := (min_le_right _ _).trans (min_le_right _ _)
    have hγsq : γ ^ 2 ≤ γ := by nlinarith
    have h8 : 8 * ε * gMax * ((N : ℝ) * JO) = 4 * kR * J ^ 2 * gMax * JO * γ ^ 2 := by
      dsimp [ε]; field_simp [ne_of_gt hNR_pos]; ring
    calc 8 * ε * ‖gen n m‖ * ‖O‖
        ≤ 8 * ε * gMax * ((N : ℝ) * JO) := by gcongr
      _ = 4 * kR * J ^ 2 * gMax * JO * γ ^ 2 := h8
      _ ≤ 4 * kR * J ^ 2 * gMax * JO * γ := by gcongr
      _ ≤ 4 * kR * J ^ 2 * gMax * JO * (g / (16 * kR * J ^ 2 * gMax * JO)) :=
          mul_le_mul_of_nonneg_left hγ2 (by positivity)
      _ = g / 4 := by
          have hden : 16 * kR * J ^ 2 * gMax * JO ≠ 0 := by positivity
          field_simp [hden]; ring
  have hrev := abs_sub_abs_le_abs_sub
    (twoTimeGrad ρ₀ (gen n m) O H_A H_B tA tB)
    (deriv (fun s => circuitCost (parameterizedCircuit gen (updateParam θ n m s)) ρ₀ O) (θ n m))
  rw [abs_sub_comm] at hrev
  linarith

/-! ### Concrete HEA Cost Function & Unconditional Theorem 1 / Theorem A.2 (All Depths `p ≥ 1`) -/

/-- Concrete cost function `C_HEA(θ) = Re(Tr(U_HEA(θ) ρ₀ U_HEA(θ)ᴴ O))` for the `N`-qubit,
depth-`p` Hardware-Efficient Ansatz on graph `G` (Eqs. 1–2, A.3, A.21). -/
noncomputable def heaCost {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (θX θZ : Fin p → Fin N → ℝ) (ρ₀ O : Matrix (Reg N) (Reg N) ℂ) : ℝ :=
  circuitCost (heaCircuit G p θX θZ) ρ₀ O

/-- Effective initial density matrix `ρ'` absorbing the single trailing `CZ` layer for odd `p`
(Appendix A.2, Eq. A.24). -/
def heaInitDensity {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (ρ₀ : Matrix (Reg N) (Reg N) ℂ) : Matrix (Reg N) (Reg N) ℂ :=
  if p % 2 = 0 then ρ₀ else czLayer G * ρ₀ * czLayer G

theorem heaInitDensity_isDensity {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) {ρ₀ : Matrix (Reg N) (Reg N) ℂ}
    (hρ_psd : ρ₀.PosSemidef) (hρ_tr : ρ₀.trace = 1) :
    (heaInitDensity G p ρ₀).PosSemidef ∧ (heaInitDensity G p ρ₀).trace = 1 := by
  unfold heaInitDensity
  split_ifs
  · exact ⟨hρ_psd, hρ_tr⟩
  · have h := density_conj_unitary hρ_psd hρ_tr (czLayer_mem_unitaryGroup G)
    simpa [(czLayer_isHermitian G).eq] using h

/-- Exact equivalence between concrete HEA cost and reduced `2 * p`-layer parameterized circuit
cost for EVERY depth `p : ℕ` (both even and odd!). -/
theorem heaCost_eq_reduced {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : ℕ) (θX θZ : Fin p → Fin N → ℝ) (ρ₀ O : Matrix (Reg N) (Reg N) ℂ) :
    heaCost G p θX θZ ρ₀ O =
      circuitCost (parameterizedCircuit (heaReducedGen G p) (heaReducedTheta p θX θZ))
        (heaInitDensity G p ρ₀) O := by
  unfold heaCost circuitCost heaInitDensity
  rw [heaCircuit_eq_reduced_mul_initCZ G p θX θZ]
  split_ifs
  · simp
  · rw [Matrix.conjTranspose_mul, (czLayer_isHermitian G).eq]
    simp [Matrix.mul_assoc]

theorem heaReducedTheta_updateX {N p : ℕ} (θX θZ : Fin p → Fin N → ℝ)
    (n : Fin p) (m : Fin N) (s : ℝ) :
    heaReducedTheta p (updateParam θX n m s) θZ =
      updateParam (heaReducedTheta p θX θZ) ⟨2 * n.val, by omega⟩ m s := by
  funext l j
  unfold heaReducedTheta updateParam
  by_cases hl : l.val % 2 = 0
  · simp only [hl, ↓reduceIte]
    have hiff : (⟨l.val / 2, by omega⟩ : Fin p) = n ∧ j = m ↔
        l = ⟨2 * n.val, by omega⟩ ∧ j = m := by
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨Fin.ext ?_, h2⟩
        have := congrArg Fin.val h1; dsimp at this ⊢; omega
      · rintro ⟨h1, h2⟩; refine ⟨Fin.ext ?_, h2⟩
        have := congrArg Fin.val h1; dsimp at this ⊢; omega
    exact if_congr hiff rfl rfl
  · simp only [hl, ↓reduceIte]
    have hne : l ≠ ⟨2 * n.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]

theorem heaReducedTheta_updateZ {N p : ℕ} (θX θZ : Fin p → Fin N → ℝ)
    (n : Fin p) (m : Fin N) (s : ℝ) :
    heaReducedTheta p θX (updateParam θZ n m s) =
      updateParam (heaReducedTheta p θX θZ) ⟨2 * n.val + 1, by omega⟩ m s := by
  funext l j
  unfold heaReducedTheta updateParam
  by_cases hl : l.val % 2 = 0
  · simp only [hl, ↓reduceIte]
    have hne : l ≠ ⟨2 * n.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  · simp only [hl, ↓reduceIte]
    have hiff : (⟨l.val / 2, by omega⟩ : Fin p) = n ∧ j = m ↔
        l = ⟨2 * n.val + 1, by omega⟩ ∧ j = m := by
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨Fin.ext ?_, h2⟩
        have := congrArg Fin.val h1; dsimp at this ⊢; omega
      · rintro ⟨h1, h2⟩; refine ⟨Fin.ext ?_, h2⟩
        have := congrArg Fin.val h1; dsimp at this ⊢; omega
    exact if_congr hiff rfl rfl

/-- Exact initial gradient identity at `θ = 0` for the concrete HEA `R_X` parameter `(n, m)`
(Eq. A.24, working for BOTH even and odd depth `p`). -/
theorem heaCost_deriv_X_at_zero {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ₀ O : Matrix (Reg N) (Reg N) ℂ) (n : Fin p) (m : Fin N) :
    deriv (fun s => heaCost G p (updateParam (fun _ _ => 0) n m s) (fun _ _ => 0) ρ₀ O) 0 =
      (Complex.I * (heaInitDensity G p ρ₀ *
        comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ m) O).trace).re := by
  have hfun : (fun s => heaCost G p (updateParam (fun _ _ => 0) n m s) (fun _ _ => 0) ρ₀ O) =
      fun s => circuitCost (parameterizedCircuit (heaReducedGen G p)
        (updateParam (fun _ _ => 0) ⟨2 * n.val, by omega⟩ m s)) (heaInitDensity G p ρ₀) O := by
    funext s
    rw [heaCost_eq_reduced, heaReducedTheta_updateX]
    have h0 : heaReducedTheta (N := N) p (fun _ _ => 0) (fun _ _ => 0) = fun _ _ => 0 := by
      funext l j; unfold heaReducedTheta; split_ifs <;> rfl
    rw [h0]
  rw [hfun]
  exact parameterizedCircuit_cost_deriv_at_zero (heaReducedGen G p) (heaInitDensity G p ρ₀) O
    ⟨2 * n.val, by omega⟩ m (heaReducedGen_isHermitian G p) (heaReducedGen_comm G p)

/-- **Unconditional Theorem 1 & Theorem A.2 (Concrete HEA, Any Depth `p ≥ 1`, Bounded/Pauli
Observable, Arbitrary Bounded-Degree Graph `G`)**:
For ANY finite simple graph `G : SimpleGraph (Fin N)` (`N ≥ 1`) with maximum degree `≤ Δ`,
ANY density matrix `ρ₀`, ANY Hermitian observable `O` with `‖O‖ ≤ C_O` (including ANY local or
global Pauli string with `C_O = 1`), and ANY `g > 0`:
there exists an EXPLICIT constant `γ > 0` depending ONLY on `(g, Δ, C_O)` — completely
independent of BOTH circuit depth `p` and qubit count `N` — such that for EVERY depth `p ≥ 1`
(even AND odd), EVERY target gate `(n, m)` with `g ≤ |∂_{n,m} C_HEA|_{θ=0}|`, and EVERY
small-angle parameter configuration `0 ≤ θX_{i,j}, θZ_{i,j} ≤ γ / (p * N)`:
1. `∑_{l=1}^{2p} θ_max^(l) ≤ 2 * γ / N` (depth-independent total angle sum);
2. `g / 4 ≤ |∂_{n,m} C_HEA(θ)|` (constant `Ω(1)` gradient at arbitrary depth `p`, NO barren plateau!). -/
theorem theorem1_hea_unconditional_any_depth_pauli {Δ : ℕ} {g CO : ℝ}
    (hg : 0 < g) (hCO : 0 < CO) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {N p : ℕ} (_hN : 0 < N) (_hp : 0 < p)
        (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (_hΔ : ∀ v, G.degree v ≤ Δ)
        (ρ₀ O : Matrix (Reg N) (Reg N) ℂ)
        (_hρ_psd : ρ₀.PosSemidef) (_hρ_tr : ρ₀.trace = 1)
        (_hO : O.IsHermitian) (_hO_norm : ‖O‖ ≤ CO)
        (n : Fin p) (m : Fin N)
        (_hinit : g ≤ |deriv (fun s => heaCost G p (updateParam (fun _ _ => 0) n m s)
          (fun _ _ => 0) ρ₀ O) 0|)
        (θX θZ : Fin p → Fin N → ℝ),
        (∀ i j, 0 ≤ θX i j) → (∀ i j, θX i j ≤ γ / ((p : ℝ) * (N : ℝ))) →
        (∀ i j, 0 ≤ θZ i j) → (∀ i j, θZ i j ≤ γ / ((p : ℝ) * (N : ℝ))) →
        g / 4 ≤ |deriv (fun s => heaCost G p (updateParam θX n m s) θZ ρ₀ O) (θX n m)| := by
  let k : ℕ := 1 + Δ
  let J : ℝ := ((1 + Δ : ℕ) : ℝ) / 2
  let gMax : ℝ := 1 / 2
  let C_KQ := J * gMax * (max 1 (2 * CO)) ^ 2
  let γA1 := min 1 (min (g / (4 * C_KQ)) (g / (16 * (max 1 (k : ℝ)) * J ^ 2 * gMax * CO)))
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hgMax_pos : 0 < gMax := by dsimp [gMax]; norm_num
  have hCKQ_pos : 0 < C_KQ := by
    have h1 : (0 : ℝ) < max 1 (2 * CO) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hkR_pos : (0 : ℝ) < max 1 (k : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hγA1_pos : 0 < γA1 := by
    refine lt_min zero_lt_one (lt_min ?_ ?_) <;> positivity
  refine ⟨γA1 / 2, by linarith, ?_⟩
  intro N p hN hp G _ hΔ ρ₀ O hρ_psd hρ_tr hO hO_norm n m hinit θX θZ hX0 hXle hZ0 hZle
  have hρ' := heaInitDensity_isDensity G p hρ_psd hρ_tr
  have hinit_norm : g ≤ ‖(heaInitDensity G p ρ₀ *
      comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ m) O).trace‖ := by
    rw [heaCost_deriv_X_at_zero] at hinit
    rwa [abs_re_commutator_trace_eq_norm hρ'.1.isHermitian
      (heaReducedGen_isHermitian G p _ _) hO] at hinit
  have hg'_pos : 0 < ‖(heaInitDensity G p ρ₀ *
      comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ m) O).trace‖ := lt_of_lt_of_le hg hinit_norm
  have hJ_bound : ∀ (l : Fin (2 * p)) (a : Fin N),
      ∑ j ∈ Finset.univ.filter (fun j => a ∈ heaReducedSupport G p l j),
        ‖heaReducedGen G p l j‖ ≤ J := by
    intro l a
    have hnorm : ∀ j, ‖heaReducedGen G p l j‖ = 1 / 2 := heaReducedGen_opNorm G p l
    simp_rw [hnorm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun j => a ∈ heaReducedSupport G p l j).card : ℝ) ≤
        ((1 + Δ : ℕ) : ℝ) := by
      exact_mod_cast heaReducedSupport_site_card_le G hΔ p l a
    dsimp [J]; linarith
  have hne : ∀ (l : Fin (2 * p)) (j : Fin N), (heaReducedSupport G p l j).Nonempty := by
    intro l j; unfold heaReducedSupport; split_ifs
    · exact ⟨j, Finset.mem_insert_self j _⟩
    · exact ⟨j, Finset.mem_singleton_self j⟩
    · exact ⟨j, Finset.mem_singleton_self j⟩
  have hA1 := theoremA1_unconditional_bounded_obs hN (heaReducedSupport G p) (heaReducedGen G p)
    (heaInitDensity G p ρ₀) O ⟨2 * n.val, by omega⟩ m hρ'.1 hρ'.2 hO hCO hO_norm
    (heaReducedGen_isHermitian G p) (heaReducedGen_comm G p)
    (heaReducedGen_supportedOn G p) (heaReducedSupport_card_le G hΔ p) hne
    hJpos hJ_bound hgMax_pos (le_of_eq (heaReducedGen_opNorm G p _ _)) hg'_pos
  set g' := ‖(heaInitDensity G p ρ₀ *
      comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ m) O).trace‖
  -- Compare γA1 with γ' (since g ≤ g', γA1 ≤ γ'!)
  have hγ_le : γA1 ≤ min 1 (min (g' / (4 * C_KQ))
      (g' / (16 * (max 1 (k : ℝ)) * J ^ 2 * gMax * CO))) := by
    refine le_min (min_le_left _ _) (le_min ?_ ?_)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_right hinit_norm (by positivity))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (div_le_div_of_nonneg_right hinit_norm (by positivity))
  -- Sum of 2p per-layer angle bounds is ≤ (2p) * (γA1 / 2) / (p * N) = γA1 / N
  let τ : Fin (2 * p) → ℝ := fun _ => (γA1 / 2) / ((p : ℝ) * (N : ℝ))
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_sum : (∑ l : Fin (2 * p), τ l) ≤
      min 1 (min (g' / (4 * C_KQ)) (g' / (16 * (max 1 (k : ℝ)) * J ^ 2 * gMax * CO))) / (N : ℝ) := by
    have heq : (∑ l : Fin (2 * p), τ l) = γA1 / (N : ℝ) := by
      dsimp [τ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      field_simp [ne_of_gt hpR, ne_of_gt hNR]
    rw [heq]
    exact div_le_div_of_nonneg_right hγ_le (le_of_lt hNR)
  have hres := hA1.2 (heaReducedTheta p θX θZ) τ
    (fun l j => by unfold heaReducedTheta; split_ifs; exact hX0 _ _; exact hZ0 _ _)
    (fun l j => by unfold heaReducedTheta; split_ifs; exact hXle _ _; exact hZle _ _)
    (fun _ => by dsimp [τ]; positivity)
    hτ_sum
  have hfun : (fun s => heaCost G p (updateParam θX n m s) θZ ρ₀ O) =
      fun s => circuitCost (parameterizedCircuit (heaReducedGen G p)
        (updateParam (heaReducedTheta p θX θZ) ⟨2 * n.val, by omega⟩ m s))
        (heaInitDensity G p ρ₀) O := by
    funext s; rw [heaCost_eq_reduced, heaReducedTheta_updateX]
  have hpt : heaReducedTheta p θX θZ ⟨2 * n.val, by omega⟩ m = θX n m := by
    unfold heaReducedTheta
    have hmod : (2 * n.val) % 2 = 0 := by omega
    have hdiv : (2 * n.val) / 2 = n.val := by omega
    simp [hmod, hdiv]
  rw [hfun, ← hpt]
  exact (div_le_div_of_nonneg_right hinit_norm (by norm_num)).trans hres

/-- **Unconditional Theorem 1 & Theorem A.2 (Concrete HEA, Any Depth `p ≥ 1`, Local-Hamiltonian
Observable `O = ∑ c_α O_α`, Arbitrary Bounded-Degree Graph `G`)**:
Establishes the depth-independent and `N`-independent constant gradient lower bound
`g / 4 ≤ |∂_{n,m} C_HEA(θ)|` for local Hamiltonians (e.g., Heisenberg & cluster models `H₁, H₂`). -/
theorem theorem1_hea_unconditional_any_depth_localHam {Δ : ℕ} {g JO : ℝ}
    (hg : 0 < g) (hJO : 0 < JO) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {N p MO : ℕ} (_hN : 0 < N) (_hp : 0 < p)
        (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (_hΔ : ∀ v, G.degree v ≤ Δ)
        (ρ₀ : Matrix (Reg N) (Reg N) ℂ)
        (_hρ_psd : ρ₀.PosSemidef) (_hρ_tr : ρ₀.trace = 1)
        (SO : Fin MO → Finset (Fin N)) (GO : Fin MO → Matrix (Reg N) (Reg N) ℂ) (cO : Fin MO → ℝ)
        (_hGO_herm : ∀ α, (GO α).IsHermitian)
        (_hSO : ∀ α, SupportedOn (SO α) (GO α))
        (_hSO_ne : ∀ α, (SO α).Nonempty)
        (_hcO : ∀ α, |cO α| ≤ 1)
        (_hJO_bnd : ∀ a : Fin N, ∑ α ∈ Finset.univ.filter (fun α => a ∈ SO α), ‖GO α‖ ≤ JO)
        (n : Fin p) (m : Fin N)
        (_hinit : g ≤ |deriv (fun s => heaCost G p (updateParam (fun _ _ => 0) n m s)
          (fun _ _ => 0) ρ₀ (∑ α : Fin MO, (cO α : ℂ) • GO α)) 0|)
        (θX θZ : Fin p → Fin N → ℝ),
        (∀ i j, 0 ≤ θX i j) → (∀ i j, θX i j ≤ γ / ((p : ℝ) * (N : ℝ))) →
        (∀ i j, 0 ≤ θZ i j) → (∀ i j, θZ i j ≤ γ / ((p : ℝ) * (N : ℝ))) →
        g / 4 ≤ |deriv (fun s => heaCost G p (updateParam θX n m s) θZ ρ₀
          (∑ α : Fin MO, (cO α : ℂ) • GO α)) (θX n m)| := by
  let k : ℕ := 1 + Δ
  let kR : ℝ := max 1 (k : ℝ)
  let J : ℝ := ((1 + Δ : ℕ) : ℝ) / 2
  let gMax : ℝ := 1 / 2
  let C_KQ := J * gMax * (max 1 (2 * kR * JO)) ^ 2
  let γA1 := min 1 (min (g / (4 * C_KQ)) (g / (16 * kR * J ^ 2 * gMax * JO)))
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hgMax_pos : 0 < gMax := by dsimp [gMax]; norm_num
  have hkR_pos : 0 < kR := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCKQ_pos : 0 < C_KQ := by
    have h1 : (0 : ℝ) < max 1 (2 * kR * JO) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hγA1_pos : 0 < γA1 := by refine lt_min zero_lt_one (lt_min ?_ ?_) <;> positivity
  refine ⟨γA1 / 2, by linarith, ?_⟩
  intro N p MO hN hp G _ hΔ ρ₀ hρ_psd hρ_tr SO GO cO hGO_herm hSO hSO_ne hcO hJO_bnd
    n m hinit θX θZ hX0 hXle hZ0 hZle
  let O := ∑ α : Fin MO, (cO α : ℂ) • GO α
  have hO_herm : O.IsHermitian := by
    change (∑ α : Fin MO, (cO α : ℂ) • GO α)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.conjTranspose_smul, (hGO_herm α).eq]; simp [RCLike.star_def]
  have hρ' := heaInitDensity_isDensity G p hρ_psd hρ_tr
  have hinit_norm : g ≤ ‖(heaInitDensity G p ρ₀ *
      comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ m) O).trace‖ := by
    rw [heaCost_deriv_X_at_zero] at hinit
    rwa [abs_re_commutator_trace_eq_norm hρ'.1.isHermitian
      (heaReducedGen_isHermitian G p _ _) hO_herm] at hinit
  have hg'_pos : 0 < ‖(heaInitDensity G p ρ₀ *
      comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ m) O).trace‖ := lt_of_lt_of_le hg hinit_norm
  have hJ_bound : ∀ (l : Fin (2 * p)) (a : Fin N),
      ∑ j ∈ Finset.univ.filter (fun j => a ∈ heaReducedSupport G p l j),
        ‖heaReducedGen G p l j‖ ≤ J := by
    intro l a
    have hnorm : ∀ j, ‖heaReducedGen G p l j‖ = 1 / 2 := heaReducedGen_opNorm G p l
    simp_rw [hnorm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun j => a ∈ heaReducedSupport G p l j).card : ℝ) ≤
        ((1 + Δ : ℕ) : ℝ) := by exact_mod_cast heaReducedSupport_site_card_le G hΔ p l a
    dsimp [J]; linarith
  have hne : ∀ (l : Fin (2 * p)) (j : Fin N), (heaReducedSupport G p l j).Nonempty := by
    intro l j; unfold heaReducedSupport; split_ifs
    · exact ⟨j, Finset.mem_insert_self j _⟩
    · exact ⟨j, Finset.mem_singleton_self j⟩
    · exact ⟨j, Finset.mem_singleton_self j⟩
  have hA1 := theoremA1_unconditional_localHam_obs hN (heaReducedSupport G p) (heaReducedGen G p)
    (heaInitDensity G p ρ₀) SO GO cO ⟨2 * n.val, by omega⟩ m hρ'.1 hρ'.2 hGO_herm hSO hSO_ne
    hcO hJO hJO_bnd (heaReducedGen_isHermitian G p) (heaReducedGen_comm G p)
    (heaReducedGen_supportedOn G p) (heaReducedSupport_card_le G hΔ p) hne
    hJpos hJ_bound hgMax_pos (le_of_eq (heaReducedGen_opNorm G p _ _)) hg'_pos
  set g' := ‖(heaInitDensity G p ρ₀ *
      comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ m) O).trace‖
  have hγ_le : γA1 ≤ min 1 (min (g' / (4 * C_KQ)) (g' / (16 * kR * J ^ 2 * gMax * JO))) := by
    refine le_min (min_le_left _ _) (le_min ?_ ?_)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_right hinit_norm (by positivity))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (div_le_div_of_nonneg_right hinit_norm (by positivity))
  let τ : Fin (2 * p) → ℝ := fun _ => (γA1 / 2) / ((p : ℝ) * (N : ℝ))
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_sum : (∑ l : Fin (2 * p), τ l) ≤
      min 1 (min (g' / (4 * C_KQ)) (g' / (16 * kR * J ^ 2 * gMax * JO))) / (N : ℝ) := by
    have heq : (∑ l : Fin (2 * p), τ l) = γA1 / (N : ℝ) := by
      dsimp [τ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      field_simp [ne_of_gt hpR, ne_of_gt hNR]
    rw [heq]
    exact div_le_div_of_nonneg_right hγ_le (le_of_lt hNR)
  have hres := hA1.2 (heaReducedTheta p θX θZ) τ
    (fun l j => by unfold heaReducedTheta; split_ifs; exact hX0 _ _; exact hZ0 _ _)
    (fun l j => by unfold heaReducedTheta; split_ifs; exact hXle _ _; exact hZle _ _)
    (fun _ => by dsimp [τ]; positivity)
    hτ_sum
  have hfun : (fun s => heaCost G p (updateParam θX n m s) θZ ρ₀ O) =
      fun s => circuitCost (parameterizedCircuit (heaReducedGen G p)
        (updateParam (heaReducedTheta p θX θZ) ⟨2 * n.val, by omega⟩ m s))
        (heaInitDensity G p ρ₀) O := by
    funext s; rw [heaCost_eq_reduced, heaReducedTheta_updateX]
  have hpt : heaReducedTheta p θX θZ ⟨2 * n.val, by omega⟩ m = θX n m := by
    unfold heaReducedTheta
    have hmod : (2 * n.val) % 2 = 0 := by omega
    have hdiv : (2 * n.val) / 2 = n.val := by omega
    simp [hmod, hdiv]
  rw [hfun, ← hpt]
  exact (div_le_div_of_nonneg_right hinit_norm (by norm_num)).trans hres

/-! ### Concrete Fig. 2 Benchmarks: `O = Y₁` and Global `O = Y₁ Z₂ ⋯ Z_N` on 1D Chain & 2D Grid -/

/-- Pure initial state density matrix `|0^N⟩⟨0^N|` on `Reg N`. -/
def zeroStateDensity (N : ℕ) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal (fun x => if x = ZeroStr N then 1 else 0)

theorem zeroStateDensity_posSemidef (N : ℕ) : (zeroStateDensity N).PosSemidef := by
  unfold zeroStateDensity
  refine Matrix.PosSemidef.diagonal fun x => ?_
  split_ifs <;> simp

theorem zeroStateDensity_trace (N : ℕ) : (zeroStateDensity N).trace = 1 := by
  unfold zeroStateDensity
  rw [Matrix.trace_diagonal]
  rw [Finset.sum_eq_single (ZeroStr N)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem heaInitDensity_zeroState {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p : ℕ) :
    heaInitDensity G p (zeroStateDensity N) = zeroStateDensity N := by
  unfold heaInitDensity zeroStateDensity
  split_ifs
  · rfl
  · rw [czLayer_comm_diagonal, Matrix.mul_assoc, czLayer_mul_self, Matrix.mul_one]

/-- Exact initial gradient `∂_{n, q} C_HEA|_{θ=0} = -1` for local `O = Y_q` and `|ψ₀⟩ = |0^N⟩`
on ANY graph `G` and ANY depth `p ≥ 1` (Section II, Fig. 2(a)). -/
theorem hea_zeroState_Y_initial_gradient {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin p) (q : Fin N) :
    deriv (fun s => heaCost G p (updateParam (fun _ _ => 0) n q s) (fun _ _ => 0)
      (zeroStateDensity N) (pauliY q)) 0 = -1 := by
  rw [heaCost_deriv_X_at_zero, heaInitDensity_zeroState]
  have hgen_comm : comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ q) (pauliY q) =
      Complex.I • (pauliZ q *
        (if (p - 1 - n.val) % 2 = 0 then pauliZProd (G.neighborFinset q) else 1)) := by
    unfold heaReducedGen
    have hmod : (2 * n.val) % 2 = 0 := by omega
    have hdiv : (2 * n.val) / 2 = n.val := by omega
    simp only [hmod, hdiv, ↓reduceIte]
    split_ifs
    · unfold conjugatedX comm
      have hcommZ : pauliZProd (G.neighborFinset q) * pauliY q =
          pauliY q * pauliZProd (G.neighborFinset q) :=
        (pauliY_mul_pauliZProd_of_not_mem (G.notMem_neighborFinset_self q)).symm
      have h1 : (1 / 2 : ℂ) • (pauliX q * pauliZProd (G.neighborFinset q)) * pauliY q -
          pauliY q * ((1 / 2 : ℂ) • (pauliX q * pauliZProd (G.neighborFinset q))) =
          (1 / 2 : ℂ) • (comm (pauliX q) (pauliY q) * pauliZProd (G.neighborFinset q)) := by
        unfold comm
        simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.sub_mul, Matrix.mul_assoc,
          hcommZ]
      rw [h1, pauliX_comm_pauliY_same, Matrix.smul_mul, smul_smul]
      congr 1; ring
    · have h1 : comm ((1 / 2 : ℂ) • pauliX q) (pauliY q) =
          (1 / 2 : ℂ) • comm (pauliX q) (pauliY q) := by
        unfold comm; simp [smul_sub]
      rw [h1, pauliX_comm_pauliY_same, smul_smul, Matrix.mul_one]
      congr 1; ring
  rw [hgen_comm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  have htr : (zeroStateDensity N * (pauliZ q *
      (if (p - 1 - n.val) % 2 = 0 then pauliZProd (G.neighborFinset q) else 1))).trace = 1 := by
    have hdiag : pauliZ q *
        (if (p - 1 - n.val) % 2 = 0 then pauliZProd (G.neighborFinset q) else 1) =
        Matrix.diagonal (fun x => bitSign (x q) *
          if (p - 1 - n.val) % 2 = 0 then ∏ l ∈ G.neighborFinset q, bitSign (x l) else 1) := by
      split_ifs
      · simp [pauliZ, pauliZProd, Matrix.diagonal_mul_diagonal]
      · simp [pauliZ]
    rw [hdiag, zeroStateDensity, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [Finset.sum_eq_single (ZeroStr N)]
    · simp [ZeroStr, bitSign]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr]; norm_num

/-- Global Pauli string observable `O_global = Y_q ∏_{j ≠ q} Z_j` (Fig. 2(b)). -/
def globalPauliYProdZ {N : ℕ} (q : Fin N) : Matrix (Reg N) (Reg N) ℂ :=
  pauliY q * pauliZProd (Finset.univ.erase q)

theorem globalPauliYProdZ_isHermitian {N : ℕ} (q : Fin N) :
    (globalPauliYProdZ q).IsHermitian := by
  unfold globalPauliYProdZ
  change (pauliY q * pauliZProd (Finset.univ.erase q))ᴴ = _
  rw [Matrix.conjTranspose_mul, (pauliZProd_isHermitian _).eq, (pauliY_isHermitian q).eq]
  exact (pauliY_mul_pauliZProd_of_not_mem (Finset.notMem_erase q Finset.univ)).symm

theorem globalPauliYProdZ_opNorm {N : ℕ} (q : Fin N) :
    ‖globalPauliYProdZ q‖ = 1 := by
  have hu : globalPauliYProdZ q ∈ Matrix.unitaryGroup (Reg N) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem (pauliY_mem_unitaryGroup q)
      (pauliZProd_mem_unitaryGroup _)
  exact concreteOpNorm_unitary hu

/-- Exact initial gradient `∂_{n, q} C_HEA|_{θ=0} = -1` for the GLOBAL observable
`O = Y_q ∏_{j ≠ q} Z_j` and `|ψ₀⟩ = |0^N⟩` on ANY graph `G` and ANY depth `p ≥ 1` (Fig. 2(b)). -/
theorem hea_zeroState_globalPauli_initial_gradient {N p : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : Fin p) (q : Fin N) :
    deriv (fun s => heaCost G p (updateParam (fun _ _ => 0) n q s) (fun _ _ => 0)
      (zeroStateDensity N) (globalPauliYProdZ q)) 0 = -1 := by
  rw [heaCost_deriv_X_at_zero, heaInitDensity_zeroState]
  set Zrest := pauliZProd (Finset.univ.erase q)
  have hXZ : pauliX q * Zrest = Zrest * pauliX q :=
    pauliX_mul_pauliZProd_of_not_mem (Finset.notMem_erase q Finset.univ)
  have hYZ : pauliY q * Zrest = Zrest * pauliY q :=
    pauliY_mul_pauliZProd_of_not_mem (Finset.notMem_erase q Finset.univ)
  have hZZ : pauliZProd (G.neighborFinset q) * Zrest = Zrest * pauliZProd (G.neighborFinset q) := by
    simp only [Zrest, pauliZProd, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; ring
  have hgen_comm : comm (heaReducedGen G p ⟨2 * n.val, by omega⟩ q) (globalPauliYProdZ q) =
      Complex.I • (pauliZ q *
        (if (p - 1 - n.val) % 2 = 0 then pauliZProd (G.neighborFinset q) else 1) * Zrest) := by
    unfold heaReducedGen globalPauliYProdZ
    have hmod : (2 * n.val) % 2 = 0 := by omega
    have hdiv : (2 * n.val) / 2 = n.val := by omega
    simp only [hmod, hdiv, ↓reduceIte]
    split_ifs
    · unfold conjugatedX comm
      have hcommZ : pauliZProd (G.neighborFinset q) * pauliY q =
          pauliY q * pauliZProd (G.neighborFinset q) :=
        (pauliY_mul_pauliZProd_of_not_mem (G.notMem_neighborFinset_self q)).symm
      have h1 : (1 / 2 : ℂ) • (pauliX q * pauliZProd (G.neighborFinset q)) * (pauliY q * Zrest) -
          (pauliY q * Zrest) * ((1 / 2 : ℂ) • (pauliX q * pauliZProd (G.neighborFinset q))) =
          (1 / 2 : ℂ) • (comm (pauliX q) (pauliY q) * pauliZProd (G.neighborFinset q) * Zrest) := by
        unfold comm
        simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        have hL : pauliX q * (pauliZProd (G.neighborFinset q) * (pauliY q * Zrest)) =
            pauliX q * (pauliY q * (pauliZProd (G.neighborFinset q) * Zrest)) := by
          rw [← Matrix.mul_assoc (pauliZProd _), hcommZ, Matrix.mul_assoc]
        have hR : pauliY q * (Zrest * (pauliX q * pauliZProd (G.neighborFinset q))) =
            pauliY q * (pauliX q * (pauliZProd (G.neighborFinset q) * Zrest)) := by
          rw [← Matrix.mul_assoc Zrest, ← hXZ, Matrix.mul_assoc (pauliX q), hZZ]
        rw [hL, hR]
      rw [h1, pauliX_comm_pauliY_same, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      congr 1; ring
    · have h1 : comm ((1 / 2 : ℂ) • pauliX q) (pauliY q * Zrest) =
          (1 / 2 : ℂ) • (comm (pauliX q) (pauliY q) * Zrest) := by
        unfold comm
        simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [← hXZ]
      rw [h1, pauliX_comm_pauliY_same, Matrix.smul_mul, smul_smul, Matrix.mul_one]
      congr 1; ring
  rw [hgen_comm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  have htr : (zeroStateDensity N * (pauliZ q *
      (if (p - 1 - n.val) % 2 = 0 then pauliZProd (G.neighborFinset q) else 1) * Zrest)).trace = 1 := by
    have hdiag : pauliZ q *
        (if (p - 1 - n.val) % 2 = 0 then pauliZProd (G.neighborFinset q) else 1) * Zrest =
        Matrix.diagonal (fun x => bitSign (x q) *
          (if (p - 1 - n.val) % 2 = 0 then ∏ l ∈ G.neighborFinset q, bitSign (x l) else 1) *
          ∏ l ∈ Finset.univ.erase q, bitSign (x l)) := by
      split_ifs
      · simp [pauliZ, pauliZProd, Zrest, Matrix.diagonal_mul_diagonal]
      · simp [pauliZ, pauliZProd, Zrest, Matrix.diagonal_mul_diagonal]
    rw [hdiag, zeroStateDensity, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [Finset.sum_eq_single (ZeroStr N)]
    · simp [ZeroStr, bitSign]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr]; norm_num

/-- **Concrete Fig. 2(a) & 2(b) Any-Depth Benchmark Theorem (1D Chain, Local `Y₁` & Global
`Y₁ Z₂ ⋯ Z_N`)**:
There exists a single universal constant `γ > 0` such that for EVERY qubit count `N ≥ 1`, EVERY
depth `p ≥ 1` (even or odd), EVERY block `n : Fin p`, and ALL small-angle parameters
`0 ≤ θX_{i,j}, θZ_{i,j} ≤ γ / (p * N)` on the 1D chain HEA initialized at `|0^N⟩`:
BOTH the local observable `O = Y₁` AND the global Pauli-string observable `O = Y₁ Z₂ ⋯ Z_N` have
exact gradient magnitude `≥ 1 / 4` (uniformly `Ω(1)`, zero barren plateaus at any depth `p`). -/
theorem hea_chain_benchmark_Y1_and_global_no_bp :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {N p : ℕ} (hN : 0 < N) (_hp : 0 < p) (n : Fin p)
        (θX θZ : Fin p → Fin N → ℝ),
        (∀ i j, 0 ≤ θX i j) → (∀ i j, θX i j ≤ γ / ((p : ℝ) * (N : ℝ))) →
        (∀ i j, 0 ≤ θZ i j) → (∀ i j, θZ i j ≤ γ / ((p : ℝ) * (N : ℝ))) →
        (1 / 4 : ℝ) ≤ |deriv (fun s => heaCost (chainGraph N) p (updateParam θX n ⟨0, hN⟩ s) θZ
            (zeroStateDensity N) (pauliY ⟨0, hN⟩)) (θX n ⟨0, hN⟩)| ∧
        (1 / 4 : ℝ) ≤ |deriv (fun s => heaCost (chainGraph N) p (updateParam θX n ⟨0, hN⟩ s) θZ
            (zeroStateDensity N) (globalPauliYProdZ ⟨0, hN⟩)) (θX n ⟨0, hN⟩)| := by
  obtain ⟨γ, hγ, hmain⟩ := theorem1_hea_unconditional_any_depth_pauli (Δ := 2) (g := 1) (CO := 1)
    zero_lt_one zero_lt_one
  refine ⟨γ, hγ, fun {N p} hN hp n θX θZ hX0 hXle hZ0 hZle => ⟨?_, ?_⟩⟩
  · exact hmain hN hp (chainGraph N) (chainGraph_degree_le_two N)
      (zeroStateDensity N) (pauliY ⟨0, hN⟩) (zeroStateDensity_posSemidef N)
      (zeroStateDensity_trace N) (pauliY_isHermitian _) (le_of_eq (pauliY_opNorm _))
      n ⟨0, hN⟩ (by rw [hea_zeroState_Y_initial_gradient]; norm_num)
      θX θZ hX0 hXle hZ0 hZle
  · exact hmain hN hp (chainGraph N) (chainGraph_degree_le_two N)
      (zeroStateDensity N) (globalPauliYProdZ ⟨0, hN⟩) (zeroStateDensity_posSemidef N)
      (zeroStateDensity_trace N) (globalPauliYProdZ_isHermitian _)
      (le_of_eq (globalPauliYProdZ_opNorm _))
      n ⟨0, hN⟩ (by rw [hea_zeroState_globalPauli_initial_gradient]; norm_num)
      θX θZ hX0 hXle hZ0 hZle

end EndToEndNoBarrenPlateaus

/-! ## Section 6: Disjoint Source Erratum Witness — Eq. (A.4) Double-Counting Layer `n` -/

section SourceErratumWitness

/-- Closed-form single-qubit Pauli-`X` evolution `exp(-i θ X₀) = cos(θ) I - i sin(θ) X₀` on `Reg 1`,
proved from first principles via ODE uniqueness (`HasDerivAt`). -/
private theorem exp_pauliX_closed_form (θ : ℝ) :
    HamiltonianEvolution (pauliX (0 : Fin 1)) θ =
      (Real.cos θ : ℂ) • (1 : Matrix (Reg 1) (Reg 1) ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • pauliX (0 : Fin 1) := by
  let X : Matrix (Reg 1) (Reg 1) ℂ := pauliX (0 : Fin 1)
  let E : ℝ → Matrix (Reg 1) (Reg 1) ℂ :=
    fun t => (Real.cos t : ℂ) • 1 - (Complex.I * (Real.sin t : ℂ)) • X
  have hE_deriv (t : ℝ) : HasDerivAt E (((-Complex.I) • X) * E t) t := by
    have hcos : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)).congr_deriv
        (by simp)
    have hsin : HasDerivAt (fun s : ℝ => Complex.I * (Real.sin s : ℂ))
        (Complex.I * (Real.cos t : ℂ)) t :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (Real.hasDerivAt_sin t)).const_mul Complex.I).congr_deriv (by simp)
    have h1 := (hcos.smul_const (1 : Matrix (Reg 1) (Reg 1) ℂ)).sub (hsin.smul_const X)
    refine h1.congr_deriv ?_
    dsimp [E]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, pauliX_mul_self (0 : Fin 1), smul_smul]
    have hsmul1 : (Real.cos t) • ((-Complex.I) • X) = (-(Complex.I * (Real.cos t : ℂ))) • X := by
      ext x y; simp [Complex.real_smul]; ring
    have hc1 : (Complex.I * (Real.sin t : ℂ)) * (-Complex.I) = (Real.sin t : ℂ) := by
      have : Complex.I * (-Complex.I) = 1 := by simp
      calc (Complex.I * (Real.sin t : ℂ)) * (-Complex.I)
          = (Complex.I * (-Complex.I)) * (Real.sin t : ℂ) := by ring
        _ = (Real.sin t : ℂ) := by rw [this, one_mul]
    rw [hsmul1, hc1, neg_smul, neg_smul]
    abel
  let g : ℝ → Matrix (Reg 1) (Reg 1) ℂ := fun t => HamiltonianEvolution X (-t) * E t
  have hg_deriv (t : ℝ) : HasDerivAt g 0 t := by
    have hback : HasDerivAt (fun s => HamiltonianEvolution X (-s))
        (HamiltonianEvolution X (-t) * (Complex.I • X)) t := by
      have h := (hamiltonianEvolution_hasDerivAt_right X (-t)).scomp t (hasDerivAt_id t).neg
      refine h.congr_deriv ?_
      simp
    have hprod := hback.mul (hE_deriv t)
    refine hprod.congr_deriv ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [neg_smul, add_neg_cancel]
  have hg_const : g θ = g 0 := by
    have hd : ∀ t : ℝ, deriv g t = 0 := fun t => (hg_deriv t).deriv
    exact is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt) hd θ 0
  have hg0 : g 0 = 1 := by simp [g, E, HamiltonianEvolution]
  rw [hg0] at hg_const
  calc HamiltonianEvolution X θ
      = HamiltonianEvolution X θ * 1 := (Matrix.mul_one _).symm
    _ = HamiltonianEvolution X θ * (HamiltonianEvolution X (-θ) * E θ) := by rw [← hg_const]
    _ = (HamiltonianEvolution X θ * HamiltonianEvolution X (-θ)) * E θ := (Matrix.mul_assoc _ _ _).symm
    _ = E θ := by rw [← hamiltonianEvolution_add, add_neg_cancel]; simp [HamiltonianEvolution]

/-- **Disjoint Source Erratum Witness (`arXiv:2403.04844v1`, Appendix A, Eq. A.4, p. 8)**:
In Eq. (A.4), the paper defines BOTH `U_A = ∏←_{i=n}^D U_i` AND `U_B = ∏←_{i=1}^n U_i`, including
layer `i = n` in both factors (and correspondingly double-counts `θ_max^(n)` in `t_A + t_B` in
Lemma A.2). On the concrete 1-qubit, 1-layer circuit (`N = 1, D = 1, n = 0, G = X₀, O = Y₀,
ρ₀ = |0⟩⟨0|`), the literal Eq. (A.4) formula `Re(i Tr(U_B ρ₀ U_Bᴴ [G, U_Aᴴ O U_A]))` with
`U_A = U_B = exp(-i θ X₀)` is **MATHEMATICALLY FALSE** at `θ = π / 4`:
1. The exact cost function is `C(θ) = -sin(2 θ)`, whose exact derivative at `θ = π / 4` is `0`;
2. The paper's literal Eq. (A.4) RHS with `U_A = U_B = exp(-i (π/4) X₀)` evaluates to `+2 ≠ 0`;
3. The corrected non-overlapping split (`U_A = 1`, `U_B = exp(-i (π/4) X₀)`) evaluates to `0`,
   matching the true exact derivative. -/
theorem erratum_eqA4_double_counts_layer_n :
    let G : Matrix (Reg 1) (Reg 1) ℂ := pauliX (0 : Fin 1)
    let O : Matrix (Reg 1) (Reg 1) ℂ := pauliY (0 : Fin 1)
    let ρ₀ : Matrix (Reg 1) (Reg 1) ℂ := zeroStateDensity 1
    let θ₀ : ℝ := Real.pi / 4
    let U_layer : Matrix (Reg 1) (Reg 1) ℂ := HamiltonianEvolution G θ₀
    -- 1. Exact derivative of C(θ) = Re(Tr(e^{-iθX} ρ₀ e^{iθX} Y)) at θ₀ = π/4 is 0
    deriv (fun θ => circuitCost (HamiltonianEvolution G θ) ρ₀ O) θ₀ = 0 ∧
    -- 2. Paper Eq. (A.4) literal formula (with U_A = U_B = U_layer) evaluates to 2 ≠ 0
    (Complex.I * (U_layer * ρ₀ * U_layerᴴ * comm G (U_layerᴴ * O * U_layer)).trace).re = 2 ∧
    -- 3. Corrected non-overlapping split (U_A = 1, U_B = U_layer) matches the exact derivative 0
    (Complex.I * (U_layer * ρ₀ * U_layerᴴ * comm G ((1 : Matrix (Reg 1) (Reg 1) ℂ)ᴴ * O * 1)).trace).re = 0 := by
  dsimp only
  set G : Matrix (Reg 1) (Reg 1) ℂ := pauliX (0 : Fin 1)
  set O : Matrix (Reg 1) (Reg 1) ℂ := pauliY (0 : Fin 1)
  set Z : Matrix (Reg 1) (Reg 1) ℂ := pauliZ (0 : Fin 1)
  set ρ₀ : Matrix (Reg 1) (Reg 1) ℂ := zeroStateDensity 1
  set θ₀ : ℝ := Real.pi / 4
  have hXY : G * O = Complex.I • Z := by
    ext x y
    simp only [G, O, Z, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (flipBit (0 : Fin 1) x)]
    · by_cases h : x = y
      · subst h; simp
      · have hne : flipBit (0 : Fin 1) x ≠ flipBit (0 : Fin 1) y := fun heq => h (by
          have := congrArg (flipBit (0 : Fin 1)) heq; simpa using this)
        simp [h, hne]
    · intro z _ hz
      have : x ≠ flipBit (0 : Fin 1) z := fun h => hz ((eq_flipBit_iff (0 : Fin 1) x z).mp h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hYX : O * G = (-Complex.I) • Z := by
    have hc := pauliX_comm_pauliY_same (0 : Fin 1)
    unfold comm at hc
    change G * O - O * G = (2 * Complex.I) • Z at hc
    rw [hXY] at hc
    have h2 : O * G = Complex.I • Z - (2 * Complex.I) • Z := by
      rw [← hc]; abel
    rw [h2, ← sub_smul]; congr 1; ring
  have hZX : Z * G = Complex.I • O := by
    ext x y
    simp only [Z, G, O, pauliZ, pauliX, pauliY, Matrix.diagonal_mul, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases h : x = flipBit (0 : Fin 1) y
    · subst h; simp [bitSign_not, ← mul_assoc, Complex.I_mul_I]
    · simp [h]
  have hXZ : G * Z = (-Complex.I) • O := by
    ext x y
    simp only [Z, G, O, pauliZ, pauliX, pauliY, Matrix.mul_diagonal, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases h : x = flipBit (0 : Fin 1) y
    · subst h; simp [← mul_assoc, Complex.I_mul_I]
    · simp [h]
  have hXOX : G * O * G = -O := by
    rw [hXY, Matrix.smul_mul, hZX, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hXZX : G * Z * G = -Z := by
    rw [hXZ, Matrix.smul_mul, hYX, smul_smul]
    simp
  have hconjY : ∀ t : ℝ, (HamiltonianEvolution G t)ᴴ * O * HamiltonianEvolution G t =
      (Real.cos (2 * t) : ℂ) • O - (Real.sin (2 * t) : ℂ) • Z := by
    intro t
    rw [hamiltonianEvolution_conjTranspose (pauliX_isHermitian _), exp_pauliX_closed_form (-t),
      exp_pauliX_closed_form t, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add]
    change (((Real.cos t : ℂ) • 1 + (Complex.I * (Real.sin t : ℂ)) • G) * O) *
        ((Real.cos t : ℂ) • 1 - (Complex.I * (Real.sin t : ℂ)) • G) = _
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, hXY, hYX, hZX]
    have hcos2 : (Real.cos (2 * t) : ℂ) =
        (Real.cos t : ℂ) * (Real.cos t : ℂ) - (Real.sin t : ℂ) * (Real.sin t : ℂ) := by
      rw [Real.cos_two_mul']; push_cast; ring
    have hsin2 : (Real.sin (2 * t) : ℂ) = 2 * (Real.sin t : ℂ) * (Real.cos t : ℂ) := by
      rw [Real.sin_two_mul]; push_cast; ring
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hc1 : (Real.cos t : ℂ) * (Complex.I * (Real.sin t : ℂ) * Complex.I) =
        -((Real.sin t : ℂ) * (Real.cos t : ℂ)) := by
      calc (Real.cos t : ℂ) * (Complex.I * (Real.sin t : ℂ) * Complex.I)
          = (Complex.I * Complex.I) * ((Real.sin t : ℂ) * (Real.cos t : ℂ)) := by ring
        _ = -((Real.sin t : ℂ) * (Real.cos t : ℂ)) := by rw [hI2]; ring
    have hc2 : (Complex.I * (Real.sin t : ℂ)) * ((Real.cos t : ℂ) * (-Complex.I)) =
        (Real.sin t : ℂ) * (Real.cos t : ℂ) := by
      calc (Complex.I * (Real.sin t : ℂ)) * ((Real.cos t : ℂ) * (-Complex.I))
          = -(Complex.I * Complex.I) * ((Real.sin t : ℂ) * (Real.cos t : ℂ)) := by ring
        _ = (Real.sin t : ℂ) * (Real.cos t : ℂ) := by rw [hI2]; ring
    have hc3 : (Complex.I * (Real.sin t : ℂ)) * (Complex.I * (Real.sin t : ℂ) * Complex.I * Complex.I) =
        (Real.sin t : ℂ) * (Real.sin t : ℂ) := by
      calc (Complex.I * (Real.sin t : ℂ)) * (Complex.I * (Real.sin t : ℂ) * Complex.I * Complex.I)
          = (Complex.I * Complex.I) * (Complex.I * Complex.I) * ((Real.sin t : ℂ) * (Real.sin t : ℂ)) := by ring
        _ = (Real.sin t : ℂ) * (Real.sin t : ℂ) := by rw [hI2]; ring
    rw [hc1, hc2, hc3, hcos2, hsin2]
    simp only [neg_smul, sub_smul]
    have hZ2 : (2 * (Real.sin t : ℂ) * (Real.cos t : ℂ)) • Z =
        ((Real.sin t : ℂ) * (Real.cos t : ℂ)) • Z + ((Real.sin t : ℂ) * (Real.cos t : ℂ)) • Z := by
      rw [← add_smul]; congr 1; ring
    rw [hZ2]
    abel
  have htrY : (ρ₀ * O).trace = 0 := by
    simp only [ρ₀, O, zeroStateDensity, pauliY, Matrix.diagonal_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : x ≠ flipBit (0 : Fin 1) x := by
      intro h; have := congrFun h 0; simp at this
    simp [hne]
  have htrZ : (ρ₀ * Z).trace = 1 := by
    simp only [ρ₀, Z, zeroStateDensity, pauliZ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [Finset.sum_eq_single (ZeroStr 1)]
    · simp [ZeroStr, bitSign]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcost_eq : ∀ t : ℝ, circuitCost (HamiltonianEvolution G t) ρ₀ O = -Real.sin (2 * t) := by
    intro t
    unfold circuitCost
    have hcyc : (HamiltonianEvolution G t * ρ₀ * (HamiltonianEvolution G t)ᴴ * O).trace =
        (ρ₀ * ((HamiltonianEvolution G t)ᴴ * O * HamiltonianEvolution G t)).trace := by
      calc (HamiltonianEvolution G t * ρ₀ * (HamiltonianEvolution G t)ᴴ * O).trace
          = (HamiltonianEvolution G t * (ρ₀ * (HamiltonianEvolution G t)ᴴ * O)).trace := by
              simp [Matrix.mul_assoc]
        _ = (ρ₀ * (HamiltonianEvolution G t)ᴴ * O * HamiltonianEvolution G t).trace :=
              Matrix.trace_mul_comm _ _
        _ = (ρ₀ * ((HamiltonianEvolution G t)ᴴ * O * HamiltonianEvolution G t)).trace := by
              simp [Matrix.mul_assoc]
    rw [hcyc, hconjY t, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, htrY, htrZ]
    simp only [smul_eq_mul, mul_zero, zero_sub, mul_one, Complex.neg_re, Complex.ofReal_re]
  have hderiv_val : deriv (fun θ => circuitCost (HamiltonianEvolution G θ) ρ₀ O) θ₀ = 0 := by
    have hfun : (fun θ => circuitCost (HamiltonianEvolution G θ) ρ₀ O) =
        fun θ => -Real.sin (2 * θ) := funext hcost_eq
    rw [hfun]
    have hd : HasDerivAt (fun θ : ℝ => -Real.sin (2 * θ)) (-2 * Real.cos (2 * θ₀)) θ₀ := by
      have h2 : HasDerivAt (fun θ : ℝ => 2 * θ) 2 θ₀ := by
        simpa using (hasDerivAt_id θ₀).const_mul (2 : ℝ)
      have hs := (Real.hasDerivAt_sin (2 * θ₀)).comp θ₀ h2
      have hn := hs.neg
      refine hn.congr_deriv ?_; ring
    rw [hd.deriv]
    have h2θ : 2 * θ₀ = Real.pi / 2 := by dsimp [θ₀]; ring
    rw [h2θ, Real.cos_pi_div_two, mul_zero]
  -- Evaluate Eq. (A.4) double-counted formula and corrected formula via commutativity [G, U_layer] = 0
  have hGU : G * HamiltonianEvolution G θ₀ = HamiltonianEvolution G θ₀ * G :=
    hamiltonianEvolution_comm_gen G θ₀
  have hGUs : G * (HamiltonianEvolution G θ₀)ᴴ = (HamiltonianEvolution G θ₀)ᴴ * G := by
    rw [hamiltonianEvolution_conjTranspose (pauliX_isHermitian _)]
    exact hamiltonianEvolution_comm_gen G (-θ₀)
  have hcomm_eval : ∀ t : ℝ,
      (Complex.I * (ρ₀ * comm G ((HamiltonianEvolution G t)ᴴ * O * HamiltonianEvolution G t)).trace).re =
        -2 * Real.cos (2 * t) := by
    intro t
    rw [hconjY t]
    have hc1 : comm G ((Real.cos (2 * t) : ℂ) • O - (Real.sin (2 * t) : ℂ) • Z) =
        (Real.cos (2 * t) : ℂ) • comm G O - (Real.sin (2 * t) : ℂ) • comm G Z := by
      unfold comm
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have hcommGO : comm G O = (2 * Complex.I) • Z := pauliX_comm_pauliY_same (0 : Fin 1)
    have hcommGZ : comm G Z = (-2 * Complex.I) • O := by
      unfold comm; rw [hXZ, hZX, ← sub_smul]; congr 1; ring
    rw [hc1, hcommGO, hcommGZ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, htrZ, htrY]
    simp only [smul_eq_mul, mul_zero, sub_zero, mul_one]
    have hmul : Complex.I * ((Real.cos (2 * t) : ℂ) * (2 * Complex.I)) =
        ((-2 * Real.cos (2 * t) : ℝ) : ℂ) := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * ((Real.cos (2 * t) : ℂ) * (2 * Complex.I))
          = (Complex.I * Complex.I) * (2 * (Real.cos (2 * t) : ℂ)) := by ring
        _ = -(2 * (Real.cos (2 * t) : ℂ)) := by rw [this]; ring
        _ = ((-2 * Real.cos (2 * t) : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
    rw [hmul, Complex.ofReal_re]
  have hcyc_comm : ∀ W : Matrix (Reg 1) (Reg 1) ℂ,
      (HamiltonianEvolution G θ₀ * ρ₀ * (HamiltonianEvolution G θ₀)ᴴ * comm G W).trace =
      (ρ₀ * comm G ((HamiltonianEvolution G θ₀)ᴴ * W * HamiltonianEvolution G θ₀)).trace := by
    intro W
    have hmove : (HamiltonianEvolution G θ₀)ᴴ * comm G W * HamiltonianEvolution G θ₀ =
        comm G ((HamiltonianEvolution G θ₀)ᴴ * W * HamiltonianEvolution G θ₀) := by
      unfold comm
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (HamiltonianEvolution G θ₀)ᴴ G, ← hGUs, Matrix.mul_assoc G, hGU]
    calc (HamiltonianEvolution G θ₀ * ρ₀ * (HamiltonianEvolution G θ₀)ᴴ * comm G W).trace
        = (HamiltonianEvolution G θ₀ * (ρ₀ * (HamiltonianEvolution G θ₀)ᴴ * comm G W)).trace := by
            simp [Matrix.mul_assoc]
      _ = (ρ₀ * (HamiltonianEvolution G θ₀)ᴴ * comm G W * HamiltonianEvolution G θ₀).trace :=
            Matrix.trace_mul_comm _ _
      _ = (ρ₀ * ((HamiltonianEvolution G θ₀)ᴴ * comm G W * HamiltonianEvolution G θ₀)).trace := by
            simp [Matrix.mul_assoc]
      _ = (ρ₀ * comm G ((HamiltonianEvolution G θ₀)ᴴ * W * HamiltonianEvolution G θ₀)).trace := by
            rw [hmove]
  refine ⟨hderiv_val, ?_, ?_⟩
  · -- Eq. (A.4) literal formula (double-counted U_A = U_B = U_layer) gives -2 * cos(4 * π/4) = +2!
    rw [hcyc_comm]
    have h2 : (HamiltonianEvolution G θ₀)ᴴ * ((HamiltonianEvolution G θ₀)ᴴ * O * HamiltonianEvolution G θ₀) *
        HamiltonianEvolution G θ₀ =
        (HamiltonianEvolution G (2 * θ₀))ᴴ * O * HamiltonianEvolution G (2 * θ₀) := by
      rw [hamiltonianEvolution_conjTranspose (pauliX_isHermitian _),
        hamiltonianEvolution_conjTranspose (pauliX_isHermitian _)]
      have hadd1 : HamiltonianEvolution G (-θ₀) * HamiltonianEvolution G (-θ₀) =
          HamiltonianEvolution G (-(2 * θ₀)) := by
        rw [← hamiltonianEvolution_add]; congr 1; ring
      have hadd2 : HamiltonianEvolution G θ₀ * HamiltonianEvolution G θ₀ =
          HamiltonianEvolution G (2 * θ₀) := by
        rw [← hamiltonianEvolution_add]; congr 1; ring
      calc HamiltonianEvolution G (-θ₀) * (HamiltonianEvolution G (-θ₀) * O * HamiltonianEvolution G θ₀) *
            HamiltonianEvolution G θ₀
          = (HamiltonianEvolution G (-θ₀) * HamiltonianEvolution G (-θ₀)) * O *
              (HamiltonianEvolution G θ₀ * HamiltonianEvolution G θ₀) := by simp [Matrix.mul_assoc]
        _ = HamiltonianEvolution G (-(2 * θ₀)) * O * HamiltonianEvolution G (2 * θ₀) := by
              rw [hadd1, hadd2]
    rw [h2, hcomm_eval (2 * θ₀)]
    have h4θ : 2 * (2 * θ₀) = Real.pi := by dsimp [θ₀]; ring
    rw [h4θ, Real.cos_pi]; norm_num
  · -- Corrected split (U_A = 1, U_B = U_layer) gives -2 * cos(2 * π/4) = 0!
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hcyc_comm, hcomm_eval θ₀]
    have h2θ : 2 * θ₀ = Real.pi / 2 := by dsimp [θ₀]; ring
    rw [h2θ, Real.cos_pi_div_two, mul_zero]

end SourceErratumWitness

end QatlibQuantumMachineLearning.Papers.SmallInitBP24
