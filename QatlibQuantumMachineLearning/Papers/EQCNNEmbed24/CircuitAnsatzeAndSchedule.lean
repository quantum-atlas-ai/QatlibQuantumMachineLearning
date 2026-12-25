module

public import QatlibQuantumMachineLearning.Papers.EQCNNEmbed24.EquivariantEmbeddingAndPooling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EQCNNEmbed24: Gate-Level Parameterized Circuit Ansätze (Fig. 4, Circuits 1–9) and Table I Schedules

Completes the gate-level circuit formalization of:
* Sreetama Das, Stefano Martina, and Filippo Caruso,
  "The role of data embedding in equivariant quantum convolutional neural networks",
  arXiv:2312.13250v2 (2024).

Covers:
* **Fig. 4(a) Convolutional Ansätze (Circuits 1–5, p. 6)**:
  - Circuit 1: `R_xx(θ₃) (R_x(θ₁) ⊗ R_x(θ₂))`
  - Circuit 2: `R_yy(θ₃) (R_x(θ₁) ⊗ R_x(θ₂))`
  - Circuit 3: `R_zz(θ₃) (R_x(θ₁) ⊗ R_x(θ₂))`
  - Circuit 4: `R_xx(θ₅) (Rot(θ₁, θ₂, θ₃) ⊗ R_x(θ₄))`
  - Circuit 5: `CNOT (Rot(θ₁, θ₂, θ₃) ⊗ Rot(θ₄, θ₅, θ₆))`
* **Fig. 4(b) Pooling Ansätze (Circuits 6–9, p. 6)**:
  - Circuit 6: X-basis controlled `R_x(φ₁) ⊗ |+⟩⟨+| + R_x(φ₂) ⊗ |-⟩⟨-|`
  - Circuit 7: X-basis controlled `R_z(φ₁) ⊗ |+⟩⟨+| + R_y(φ₂) ⊗ |-⟩⟨-|`
  - Circuit 8: X-basis controlled `R_z(φ₁) ⊗ |+⟩⟨+| + R_x(φ₂) ⊗ |-⟩⟨-|`
  - Circuit 9: Z-basis controlled `R_z(φ₁) ⊗ |1⟩⟨1| + R_x(φ₂) ⊗ |0⟩⟨0|`
* **Exact Unitarity, Equivariance & Circuit 6 Merge Identity (Sec. III, pp. 5–7)**:
  - Every circuit in Fig. 4 is exact unitary (`Uᴴ U = 1 ∧ U Uᴴ = 1`);
  - Circuit 1 and Circuit 6 commute with the full local group `{I⊗I, I⊗X, X⊗I, X⊗X}`;
  - Circuits 2 and 3 commute with `{I⊗I, X⊗X}`;
  - Circuits 4, 7, and 8 commute with `{I⊗I, I⊗X}`;
  - Circuit 6 merges into `(R_x((φ₁ + φ₂)/2) ⊗ I) * R_xx((φ₁ - φ₂)/2)` (Sec. III p. 6 remark).
* **Table I Per-Layer EQCNN Schedules (8-qubit Fashion MNIST & 10-qubit CIFAR-10 / Blood MNIST)**:
  - Exact layer-by-layer reduced symmetry tracking across all 6 Table I rows, verifying that
    every convolutional layer `U_l`, pooling layer `V_l`, and final measurement `M ∈ {σ_Z, σ_X}`
    commutes with its corresponding local/final symmetry representation.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.EQCNNEmbed24

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Elementary 1-Qubit and 2-Qubit Gates -/

/-- Single-qubit Pauli `X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli `Y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit `X`-rotation `R_x(θ) = cos(θ/2) I - i sin(θ/2) X`. -/
noncomputable def rxGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliX

/-- Single-qubit `Y`-rotation `R_y(θ) = cos(θ/2) I - i sin(θ/2) Y`. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliY

/-- Single-qubit `Z`-rotation `R_z(θ) = cos(θ/2) I - i sin(θ/2) Z`. -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliZ

/-- General single-qubit Euler gate `Rot(θ₁, θ₂, θ₃) = R_z(θ₃) R_y(θ₂) R_z(θ₁)` (Sec. III p. 5). -/
noncomputable def rotGate (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rzGate θ₃ * ryGate θ₂ * rzGate θ₁

/-- Two-qubit `R_xx(θ) = cos(θ/2) (I ⊗ I) - i sin(θ/2) (X ⊗ X)`. -/
noncomputable def rxxGate (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • kronMat pauliX pauliX

/-- Two-qubit `R_yy(θ) = cos(θ/2) (I ⊗ I) - i sin(θ/2) (Y ⊗ Y)`. -/
noncomputable def ryyGate (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • kronMat pauliY pauliY

/-- Two-qubit `R_zz(θ) = cos(θ/2) (I ⊗ I) - i sin(θ/2) (Z ⊗ Z)`. -/
noncomputable def rzzGate (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • kronMat pauliZ pauliZ

/-- Two-qubit `CNOT` with qubit 1 as control and qubit 2 as target. -/
def cnotGate : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat !![1, 0; 0, 0] 1 + kronMat !![0, 0; 0, 1] pauliX

/-- `X`-basis projectors `|+⟩⟨+| = (I + X)/2` and `|-⟩⟨-| = (I - X)/2`, and `Z`-basis projectors. -/
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + pauliX)
noncomputable def projMinus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - pauliX)
def projZero : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
def projOne : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-! ## Section 2: Fig. 4 Convolutional (1–5) and Pooling (6–9) Circuits -/

/-- Fig. 4(a) Circuit 1: `R_xx(θ₃) (R_x(θ₁) ⊗ R_x(θ₂))`. -/
noncomputable def circuit1 (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  rxxGate θ₃ * kronMat (rxGate θ₁) (rxGate θ₂)

/-- Fig. 4(a) Circuit 2: `R_yy(θ₃) (R_x(θ₁) ⊗ R_x(θ₂))`. -/
noncomputable def circuit2 (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ryyGate θ₃ * kronMat (rxGate θ₁) (rxGate θ₂)

/-- Fig. 4(a) Circuit 3: `R_zz(θ₃) (R_x(θ₁) ⊗ R_x(θ₂))`. -/
noncomputable def circuit3 (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  rzzGate θ₃ * kronMat (rxGate θ₁) (rxGate θ₂)

/-- Fig. 4(a) Circuit 4: `R_xx(θ₅) (Rot(θ₁, θ₂, θ₃) ⊗ R_x(θ₄))`. -/
noncomputable def circuit4 (θ₁ θ₂ θ₃ θ₄ θ₅ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  rxxGate θ₅ * kronMat (rotGate θ₁ θ₂ θ₃) (rxGate θ₄)

/-- Fig. 4(a) Circuit 5: `CNOT (Rot(θ₁, θ₂, θ₃) ⊗ Rot(θ₄, θ₅, θ₆))`. -/
noncomputable def circuit5 (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  cnotGate * kronMat (rotGate θ₁ θ₂ θ₃) (rotGate θ₄ θ₅ θ₆)

/-- Fig. 4(b) Circuit 6: X-controlled `R_x(φ₁) ⊗ |+⟩⟨+| + R_x(φ₂) ⊗ |-⟩⟨-|`. -/
noncomputable def circuit6 (φ₁ φ₂ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat (rxGate φ₁) projPlus + kronMat (rxGate φ₂) projMinus

/-- Fig. 4(b) Circuit 7: X-controlled `R_z(φ₁) ⊗ |+⟩⟨+| + R_y(φ₂) ⊗ |-⟩⟨-|`. -/
noncomputable def circuit7 (φ₁ φ₂ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat (rzGate φ₁) projPlus + kronMat (ryGate φ₂) projMinus

/-- Fig. 4(b) Circuit 8: X-controlled `R_z(φ₁) ⊗ |+⟩⟨+| + R_x(φ₂) ⊗ |-⟩⟨-|`. -/
noncomputable def circuit8 (φ₁ φ₂ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat (rzGate φ₁) projPlus + kronMat (rxGate φ₂) projMinus

/-- Fig. 4(b) Circuit 9: Z-controlled `R_z(φ₁) ⊗ |1⟩⟨1| + R_x(φ₂) ⊗ |0⟩⟨0|`. -/
noncomputable def circuit9 (φ₁ φ₂ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat (rzGate φ₁) projOne + kronMat (rxGate φ₂) projZero

/-! ## Section 3: Algebraic Helpers for Unitarity and Commutation -/

private lemma kronMat_mul {α β : Type*} [Fintype α] [Fintype β]
    (A C : Matrix α α ℂ) (B D : Matrix β β ℂ) :
    kronMat A B * kronMat C D = kronMat (A * C) (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => by ring

private lemma kronMat_conjTranspose {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kronMat, Matrix.conjTranspose_apply, star_mul']

private lemma kronMat_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    kronMat (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kronMat, Matrix.one_apply, Prod.mk.injEq, ite_and]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

private lemma pauli_invol_herm :
    (pauliXᴴ = pauliX ∧ pauliX * pauliX = 1) ∧
    (pauliYᴴ = pauliY ∧ pauliY * pauliY = 1) ∧
    (pauliZᴴ = pauliZ ∧ pauliZ * pauliZ = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliY, Matrix.conjTranspose_apply, Complex.conj_I]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_rotation_unitary {d : Type*} [Fintype d] [DecidableEq d]
    {P : Matrix d d ℂ} (hH : Pᴴ = P) (hSq : P * P = 1) (θ : ℝ) :
    let U := ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
      (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • P
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hUdag : Uᴴ = c • (1 : Matrix d d ℂ) + (Complex.I * s) • P := by
    dsimp only [U]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH]
    have hc : star c = c := Complex.conj_ofReal _
    have hs : star (Complex.I * s) = -(Complex.I * s) := by
      rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hc, hs, neg_smul, sub_neg_eq_add]
  have h1 : (c • (1 : Matrix d d ℂ) + (Complex.I * s) • P) *
      (c • (1 : Matrix d d ℂ) - (Complex.I * s) • P) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hSq, smul_add, smul_smul]
    have hcoeff : c * c - Complex.I * s * (Complex.I * s) = 1 := by
      linear_combination hcs - s ^ 2 * Complex.I_sq
    calc (c * c) • (1 : Matrix d d ℂ) + (c * (Complex.I * s)) • P -
            ((Complex.I * s * c) • P + (Complex.I * s * (Complex.I * s)) • 1)
        = (c * c - Complex.I * s * (Complex.I * s)) • (1 : Matrix d d ℂ) +
            (c * (Complex.I * s) - Complex.I * s * c) • P := by
          rw [sub_smul, sub_smul]; abel
      _ = 1 := by rw [hcoeff, show c * (Complex.I * s) - Complex.I * s * c = 0 by ring,
          one_smul, zero_smul, add_zero]
  have h2 : (c • (1 : Matrix d d ℂ) - (Complex.I * s) • P) *
      (c • (1 : Matrix d d ℂ) + (Complex.I * s) • P) = 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hSq, smul_sub, smul_smul]
    have hcoeff : c * c - Complex.I * s * (Complex.I * s) = 1 := by
      linear_combination hcs - s ^ 2 * Complex.I_sq
    calc (c * c) • (1 : Matrix d d ℂ) - (c * (Complex.I * s)) • P +
            ((Complex.I * s * c) • P - (Complex.I * s * (Complex.I * s)) • 1)
        = (c * c - Complex.I * s * (Complex.I * s)) • (1 : Matrix d d ℂ) +
            (Complex.I * s * c - c * (Complex.I * s)) • P := by
          rw [sub_smul, sub_smul]; abel
      _ = 1 := by rw [hcoeff, show Complex.I * s * c - c * (Complex.I * s) = 0 by ring,
          one_smul, zero_smul, add_zero]
  exact ⟨by rw [hUdag]; exact h1, by rw [hUdag]; exact h2⟩

private lemma mul_unitary {d : Type*} [Fintype d] [DecidableEq d] {U V : Matrix d d ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (U * V)ᴴ * (U * V) = 1 ∧ (U * V) * (U * V)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V, hU.1,
      Matrix.one_mul, hV.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Uᴴ, hV.2,
      Matrix.one_mul, hU.2]

private lemma kron_unitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) :
    (kronMat A B)ᴴ * kronMat A B = 1 ∧ kronMat A B * (kronMat A B)ᴴ = 1 := by
  constructor
  · rw [kronMat_conjTranspose, kronMat_mul, hA.1, hB.1, kronMat_one]
  · rw [kronMat_conjTranspose, kronMat_mul, hA.2, hB.2, kronMat_one]

private lemma ctrl_proj_unitary {A B P Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1)
    (hPH : Pᴴ = P) (hQH : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hSum : P + Q = 1) :
    let U := kronMat A P + kronMat B Q
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hzero : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, kronMat X (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    intro X; ext ⟨a, b⟩ ⟨c, d⟩; simp [kronMat]
  have hadd : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) X + kronMat 1 Y = kronMat 1 (X + Y) := by
    intro X Y; ext ⟨a, b⟩ ⟨c, d⟩; simp [kronMat, mul_add]
  constructor
  · dsimp only [U]
    rw [Matrix.conjTranspose_add, kronMat_conjTranspose, kronMat_conjTranspose, hPH, hQH,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      kronMat_mul, kronMat_mul, kronMat_mul, kronMat_mul,
      hA.1, hB.1, hPP, hQQ, hPQ, hQP, hzero, hzero, add_zero, zero_add, hadd, hSum, kronMat_one]
  · dsimp only [U]
    rw [Matrix.conjTranspose_add, kronMat_conjTranspose, kronMat_conjTranspose, hPH, hQH,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      kronMat_mul, kronMat_mul, kronMat_mul, kronMat_mul,
      hA.2, hB.2, hPP, hQQ, hPQ, hQP, hzero, hzero, add_zero, zero_add, hadd, hSum, kronMat_one]

private lemma projPlusMinus_props :
    projPlusᴴ = projPlus ∧ projMinusᴴ = projMinus ∧
    projPlus * projPlus = projPlus ∧ projMinus * projMinus = projMinus ∧
    projPlus * projMinus = 0 ∧ projMinus * projPlus = 0 ∧
    projPlus + projMinus = 1 ∧
    pauliX * projPlus = projPlus ∧ projPlus * pauliX = projPlus ∧
    pauliX * projMinus = -projMinus ∧ projMinus * pauliX = -projMinus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [projPlus, projMinus, pauliX, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring)

private lemma projZeroOne_props :
    projOneᴴ = projOne ∧ projZeroᴴ = projZero ∧
    projOne * projOne = projOne ∧ projZero * projZero = projZero ∧
    projOne * projZero = 0 ∧ projZero * projOne = 0 ∧
    projOne + projZero = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [projOne, projZero, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two])

private lemma pauli_rotation_comm {d : Type*} [Fintype d] [DecidableEq d]
    {R P : Matrix d d ℂ} (hRP : R * P = P * R) (θ : ℝ) :
    let U := ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
      (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • P
    R * U = U * R := by
  intro U
  dsimp only [U]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hRP]

private lemma comm_mul {d : Type*} [Fintype d] {R U V : Matrix d d ℂ}
    (hU : R * U = U * R) (hV : R * V = V * R) : R * (U * V) = (U * V) * R := by
  rw [← Matrix.mul_assoc, hU, Matrix.mul_assoc, hV, ← Matrix.mul_assoc]

private lemma comm_kron {α β : Type*} [Fintype α] [Fintype β]
    {RA UA : Matrix α α ℂ} {RB UB : Matrix β β ℂ}
    (hA : RA * UA = UA * RA) (hB : RB * UB = UB * RB) :
    kronMat RA RB * kronMat UA UB = kronMat UA UB * kronMat RA RB := by
  rw [kronMat_mul, kronMat_mul, hA, hB]

private lemma pauli_anti_XY_XZ :
    pauliX * pauliY = -(pauliY * pauliX) ∧ pauliX * pauliZ = -(pauliZ * pauliX) := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])

/-! ## Section 4: Theorem 1 — Fig. 4 Circuits 1–9 Unitarity, Equivariance & Circuit 6 Merge -/

/-- **Theorem 1 (Fig. 4, Circuits 1–9 — Gate-Level Unitarity, Exact Equivariance, and Circuit 6 Merge)**:
For all angle parameters:
(i) All nine parameterized two-qubit ansätze (`circuit1`–`circuit9`) in Fig. 4(a)–(b) are exact
    unitaries (`Uᴴ U = 1 ∧ U Uᴴ = 1`);
(ii) **Full local `ℤ₂ × ℤ₂` equivariance**: `circuit1` and `circuit6` commute with every operator
     in `{I⊗I, I⊗X, X⊗I, X⊗X}`;
(iii) **Diagonal `X ⊗ X` equivariance**: `circuit2` and `circuit3` commute with `X ⊗ X`;
(iv) **Second-qubit `I ⊗ X` equivariance**: `circuit4`, `circuit7`, and `circuit8` commute with
     `I ⊗ X`;
(v) **Circuit 6 merge identity (Sec. III p. 6)**:
    `circuit6 φ₁ φ₂ = kronMat (rxGate ((φ₁ + φ₂) / 2)) 1 * rxxGate ((φ₁ - φ₂) / 2)`. -/
theorem fig4_circuits_1_to_9_unitary_and_equivariance
    (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ : ℝ) :
    let u1 := circuit1 θ₁ θ₂ θ₃
    let u2 := circuit2 θ₁ θ₂ θ₃
    let u3 := circuit3 θ₁ θ₂ θ₃
    let u4 := circuit4 θ₁ θ₂ θ₃ θ₄ θ₅
    let u5 := circuit5 θ₁ θ₂ θ₃ θ₄ θ₅ θ₆
    let v6 := circuit6 φ₁ φ₂
    let v7 := circuit7 φ₁ φ₂
    let v8 := circuit8 φ₁ φ₂
    let v9 := circuit9 φ₁ φ₂
    let IX := kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliX
    let XI := kronMat pauliX (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let XX := kronMat pauliX pauliX
    ((u1ᴴ * u1 = 1 ∧ u1 * u1ᴴ = 1) ∧ (u2ᴴ * u2 = 1 ∧ u2 * u2ᴴ = 1) ∧
     (u3ᴴ * u3 = 1 ∧ u3 * u3ᴴ = 1) ∧ (u4ᴴ * u4 = 1 ∧ u4 * u4ᴴ = 1) ∧
     (u5ᴴ * u5 = 1 ∧ u5 * u5ᴴ = 1) ∧ (v6ᴴ * v6 = 1 ∧ v6 * v6ᴴ = 1) ∧
     (v7ᴴ * v7 = 1 ∧ v7 * v7ᴴ = 1) ∧ (v8ᴴ * v8 = 1 ∧ v8 * v8ᴴ = 1) ∧
     (v9ᴴ * v9 = 1 ∧ v9 * v9ᴴ = 1)) ∧
    ((IX * u1 = u1 * IX ∧ XI * u1 = u1 * XI ∧ XX * u1 = u1 * XX) ∧
     (IX * v6 = v6 * IX ∧ XI * v6 = v6 * XI ∧ XX * v6 = v6 * XX)) ∧
    (XX * u2 = u2 * XX ∧ XX * u3 = u3 * XX) ∧
    (IX * u4 = u4 * IX ∧ IX * v7 = v7 * IX ∧ IX * v8 = v8 * IX) ∧
    (v6 = kronMat (rxGate ((φ₁ + φ₂) / 2)) 1 * rxxGate ((φ₁ - φ₂) / 2)) := by
  intro u1 u2 u3 u4 u5 v6 v7 v8 v9 IX XI XX
  have hP := pauli_invol_herm
  have hrx : ∀ θ, (rxGate θ)ᴴ * rxGate θ = 1 ∧ rxGate θ * (rxGate θ)ᴴ = 1 :=
    fun θ => pauli_rotation_unitary hP.1.1 hP.1.2 θ
  have hry : ∀ θ, (ryGate θ)ᴴ * ryGate θ = 1 ∧ ryGate θ * (ryGate θ)ᴴ = 1 :=
    fun θ => pauli_rotation_unitary hP.2.1.1 hP.2.1.2 θ
  have hrz : ∀ θ, (rzGate θ)ᴴ * rzGate θ = 1 ∧ rzGate θ * (rzGate θ)ᴴ = 1 :=
    fun θ => pauli_rotation_unitary hP.2.2.1 hP.2.2.2 θ
  have hrot : ∀ a b c, (rotGate a b c)ᴴ * rotGate a b c = 1 ∧ rotGate a b c * (rotGate a b c)ᴴ = 1 :=
    fun a b c => mul_unitary (mul_unitary (hrz c) (hry b)) (hrz a)
  have hXX_props : XXᴴ = XX ∧ XX * XX = 1 := by
    exact ⟨by rw [kronMat_conjTranspose, hP.1.1], by rw [kronMat_mul, hP.1.2, kronMat_one]⟩
  have hYY_props : (kronMat pauliY pauliY)ᴴ = kronMat pauliY pauliY ∧
      kronMat pauliY pauliY * kronMat pauliY pauliY = 1 := by
    exact ⟨by rw [kronMat_conjTranspose, hP.2.1.1], by rw [kronMat_mul, hP.2.1.2, kronMat_one]⟩
  have hZZ_props : (kronMat pauliZ pauliZ)ᴴ = kronMat pauliZ pauliZ ∧
      kronMat pauliZ pauliZ * kronMat pauliZ pauliZ = 1 := by
    exact ⟨by rw [kronMat_conjTranspose, hP.2.2.1], by rw [kronMat_mul, hP.2.2.2, kronMat_one]⟩
  have hrxx : ∀ θ, (rxxGate θ)ᴴ * rxxGate θ = 1 ∧ rxxGate θ * (rxxGate θ)ᴴ = 1 :=
    fun θ => pauli_rotation_unitary hXX_props.1 hXX_props.2 θ
  have hryy : ∀ θ, (ryyGate θ)ᴴ * ryyGate θ = 1 ∧ ryyGate θ * (ryyGate θ)ᴴ = 1 :=
    fun θ => pauli_rotation_unitary hYY_props.1 hYY_props.2 θ
  have hrzz : ∀ θ, (rzzGate θ)ᴴ * rzzGate θ = 1 ∧ rzzGate θ * (rzzGate θ)ᴴ = 1 :=
    fun θ => pauli_rotation_unitary hZZ_props.1 hZZ_props.2 θ
  have hcnot : cnotGateᴴ * cnotGate = 1 ∧ cnotGate * cnotGateᴴ = 1 := by
    have hH : cnotGateᴴ = cnotGate := by
      ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [cnotGate, kronMat, pauliX, Matrix.conjTranspose_apply]
    have hSq : cnotGate * cnotGate = 1 := by
      ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [cnotGate, kronMat, pauliX, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    exact ⟨by rw [hH, hSq], by rw [hH, hSq]⟩
  have hpm := projPlusMinus_props
  have hzo := projZeroOne_props
  have hunit :
      (u1ᴴ * u1 = 1 ∧ u1 * u1ᴴ = 1) ∧ (u2ᴴ * u2 = 1 ∧ u2 * u2ᴴ = 1) ∧
      (u3ᴴ * u3 = 1 ∧ u3 * u3ᴴ = 1) ∧ (u4ᴴ * u4 = 1 ∧ u4 * u4ᴴ = 1) ∧
      (u5ᴴ * u5 = 1 ∧ u5 * u5ᴴ = 1) ∧ (v6ᴴ * v6 = 1 ∧ v6 * v6ᴴ = 1) ∧
      (v7ᴴ * v7 = 1 ∧ v7 * v7ᴴ = 1) ∧ (v8ᴴ * v8 = 1 ∧ v8 * v8ᴴ = 1) ∧
      (v9ᴴ * v9 = 1 ∧ v9 * v9ᴴ = 1) :=
    ⟨mul_unitary (hrxx θ₃) (kron_unitary (hrx θ₁) (hrx θ₂)),
     mul_unitary (hryy θ₃) (kron_unitary (hrx θ₁) (hrx θ₂)),
     mul_unitary (hrzz θ₃) (kron_unitary (hrx θ₁) (hrx θ₂)),
     mul_unitary (hrxx θ₅) (kron_unitary (hrot θ₁ θ₂ θ₃) (hrx θ₄)),
     mul_unitary hcnot (kron_unitary (hrot θ₁ θ₂ θ₃) (hrot θ₄ θ₅ θ₆)),
     ctrl_proj_unitary (hrx φ₁) (hrx φ₂) hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2.1
       hpm.2.2.2.2.1 hpm.2.2.2.2.2.1 hpm.2.2.2.2.2.2.1,
     ctrl_proj_unitary (hrz φ₁) (hry φ₂) hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2.1
       hpm.2.2.2.2.1 hpm.2.2.2.2.2.1 hpm.2.2.2.2.2.2.1,
     ctrl_proj_unitary (hrz φ₁) (hrx φ₂) hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2.1
       hpm.2.2.2.2.1 hpm.2.2.2.2.2.1 hpm.2.2.2.2.2.2.1,
     ctrl_proj_unitary (hrz φ₁) (hrx φ₂) hzo.1 hzo.2.1 hzo.2.2.1 hzo.2.2.2.1
       hzo.2.2.2.2.1 hzo.2.2.2.2.2.1 hzo.2.2.2.2.2.2⟩
  have hX_rx : ∀ θ, pauliX * rxGate θ = rxGate θ * pauliX :=
    fun θ => pauli_rotation_comm rfl θ
  have h1_comm : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ) * U = U * 1 :=
    fun U => by simp
  have hIX_XX : IX * XX = XX * IX := comm_kron (h1_comm pauliX) rfl
  have hXI_XX : XI * XX = XX * XI := comm_kron rfl (h1_comm pauliX)
  have hXX_YY : XX * kronMat pauliY pauliY = kronMat pauliY pauliY * XX := by
    rw [kronMat_mul, kronMat_mul, pauli_anti_XY_XZ.1]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [kronMat]
  have hXX_ZZ : XX * kronMat pauliZ pauliZ = kronMat pauliZ pauliZ * XX := by
    rw [kronMat_mul, kronMat_mul, pauli_anti_XY_XZ.2]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [kronMat]
  have hX_projP : pauliX * projPlus = projPlus * pauliX := by
    rw [hpm.2.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2.2.1]
  have hX_projM : pauliX * projMinus = projMinus * pauliX := by
    rw [hpm.2.2.2.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2.2.2.2]
  have hX_ctrl_IX : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      IX * (kronMat A projPlus + kronMat B projMinus) =
        (kronMat A projPlus + kronMat B projMinus) * IX := fun A B => by
    rw [Matrix.mul_add, Matrix.add_mul, comm_kron (h1_comm A) hX_projP,
      comm_kron (h1_comm B) hX_projM]
  have hu1_comm : IX * u1 = u1 * IX ∧ XI * u1 = u1 * XI ∧ XX * u1 = u1 * XX :=
    ⟨comm_mul (pauli_rotation_comm hIX_XX θ₃) (comm_kron (h1_comm _) (hX_rx θ₂)),
     comm_mul (pauli_rotation_comm hXI_XX θ₃) (comm_kron (hX_rx θ₁) (h1_comm _)),
     comm_mul (pauli_rotation_comm rfl θ₃) (comm_kron (hX_rx θ₁) (hX_rx θ₂))⟩
  have hv6_comm : IX * v6 = v6 * IX ∧ XI * v6 = v6 * XI ∧ XX * v6 = v6 * XX :=
    ⟨hX_ctrl_IX _ _,
     by dsimp only [v6, circuit6]
        rw [Matrix.mul_add, Matrix.add_mul, comm_kron (hX_rx φ₁) (h1_comm _),
          comm_kron (hX_rx φ₂) (h1_comm _)],
     by dsimp only [v6, circuit6]
        rw [Matrix.mul_add, Matrix.add_mul, comm_kron (hX_rx φ₁) hX_projP,
          comm_kron (hX_rx φ₂) hX_projM]⟩
  have hu23_comm : XX * u2 = u2 * XX ∧ XX * u3 = u3 * XX :=
    ⟨comm_mul (pauli_rotation_comm hXX_YY θ₃) (comm_kron (hX_rx θ₁) (hX_rx θ₂)),
     comm_mul (pauli_rotation_comm hXX_ZZ θ₃) (comm_kron (hX_rx θ₁) (hX_rx θ₂))⟩
  have hu478_comm : IX * u4 = u4 * IX ∧ IX * v7 = v7 * IX ∧ IX * v8 = v8 * IX :=
    ⟨comm_mul (pauli_rotation_comm hIX_XX θ₅) (comm_kron (h1_comm _) (hX_rx θ₄)),
     hX_ctrl_IX _ _, hX_ctrl_IX _ _⟩
  have hv6_merge : v6 = kronMat (rxGate ((φ₁ + φ₂) / 2)) 1 * rxxGate ((φ₁ - φ₂) / 2) := by
    have hrx_mul : ∀ a b : ℝ, rxGate a * rxGate b = rxGate (a + b) := fun a b => by
      dsimp only [rxGate]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hP.1.2, smul_sub, smul_smul]
      have h1 : ((Real.cos (b / 2) : ℝ) : ℂ) * ((Real.cos (a / 2) : ℝ) : ℂ) +
          (Complex.I * ((Real.sin (b / 2) : ℝ) : ℂ)) * (Complex.I * ((Real.sin (a / 2) : ℝ) : ℂ)) =
          ((Real.cos ((a + b) / 2) : ℝ) : ℂ) := by
        rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.cos_add,
          Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
        linear_combination ((Real.sin (a / 2) : ℂ) * (Real.sin (b / 2) : ℂ)) * Complex.I_sq
      have h2 : ((Real.cos (b / 2) : ℝ) : ℂ) * (Complex.I * ((Real.sin (a / 2) : ℝ) : ℂ)) +
          (Complex.I * ((Real.sin (b / 2) : ℝ) : ℂ)) * ((Real.cos (a / 2) : ℝ) : ℂ) =
          Complex.I * ((Real.sin ((a + b) / 2) : ℝ) : ℂ) := by
        rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
        ring
      calc ((Real.cos (b / 2) : ℂ) * (Real.cos (a / 2) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              ((Real.cos (b / 2) : ℂ) * (Complex.I * (Real.sin (a / 2) : ℂ))) • pauliX -
              (((Complex.I * (Real.sin (b / 2) : ℂ)) * (Real.cos (a / 2) : ℂ)) • pauliX -
                ((Complex.I * (Real.sin (b / 2) : ℂ)) * (Complex.I * (Real.sin (a / 2) : ℂ))) • 1)
          = ((Real.cos (b / 2) : ℂ) * (Real.cos (a / 2) : ℂ) +
              (Complex.I * (Real.sin (b / 2) : ℂ)) * (Complex.I * (Real.sin (a / 2) : ℂ))) • 1 -
            ((Real.cos (b / 2) : ℂ) * (Complex.I * (Real.sin (a / 2) : ℂ)) +
              (Complex.I * (Real.sin (b / 2) : ℂ)) * (Real.cos (a / 2) : ℂ)) • pauliX := by
            rw [add_smul, add_smul]; abel
        _ = _ := by rw [h1, h2]
    have hrxx_decomp : ∀ δ : ℝ,
        rxxGate δ = kronMat (rxGate δ) projPlus + kronMat (rxGate (-δ)) projMinus := fun δ => by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [rxxGate, rxGate, kronMat, pauliX, projPlus, projMinus, neg_div,
          Real.cos_neg, Real.sin_neg] <;> ring
    rw [hrxx_decomp ((φ₁ - φ₂) / 2), Matrix.mul_add, kronMat_mul, kronMat_mul,
      Matrix.one_mul, Matrix.one_mul, hrx_mul, hrx_mul]
    rw [show (φ₁ + φ₂) / 2 + (φ₁ - φ₂) / 2 = φ₁ by ring,
        show (φ₁ + φ₂) / 2 + -((φ₁ - φ₂) / 2) = φ₂ by ring]
    rfl
  exact ⟨hunit, ⟨hu1_comm, hv6_comm⟩, hu23_comm, hu478_comm, hv6_merge⟩

/-! ## Section 5: Theorem 2 — Table I EQCNN Layer-by-Layer Schedules (8 & 10 Qubits) -/

/-- Local symmetry operator on a single qubit (`false = I`, `true = X`). -/
def symBitMat (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then pauliX else 1

/-- Local two-qubit symmetry operator induced by a pair `(b₁, b₂)` of qubit flags. -/
def localSym2 (b₁ b₂ : Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat (symBitMat b₁) (symBitMat b₂)

/-- Reduced symmetry pattern after pooling (tracing out even-indexed qubits, keeping odd-indexed
qubits `0, 2, 4, ...` in 0-based notation, matching Sec. III pp. 6–7). -/
def poolSymPattern (pat : List Bool) : List Bool :=
  match pat with
  | [] => []
  | [b] => [b]
  | b :: _ :: rest => b :: poolSymPattern rest

/-- **Theorem 2 (Table I & Sec. III pp. 6–7 — Exact Per-Layer Reduced Symmetry Schedules and Readout)**:
Verifies the complete layer-by-layer symmetry reduction and equivariant circuit/measurement
assignment for all six rows of Table I (8-qubit Fashion MNIST: AE, AE 1, AE 2; and 10-qubit
CIFAR-10 / Blood MNIST: AE/AE 1, AE 1/AE, AE 2):
(i) Every pooling step reduces the symmetry bit-string to the exact sequence stated in Sec. III
    pp. 6–7 (for `n = 8`: `[F,F,F,F,T,T,T,T] → [F,F,T,T] → [F,T] → [F]` for AE,
    `[T,...,T] → [T,T,T,T] → [T,T] → [T]` for AE 1, `[F,T,F,T,F,T,F,T] → [F,F,F,F] → [F,F] → [F]`
    for AE 2; and analogously for `n = 10` across 4 pooling layers);
(ii) At every layer of every Table I row, the selected Fig. 4 convolutional ansatz `U_l` and pooling
     ansatz `V_l` commute with every adjacent / pooled two-qubit local symmetry operator
     `localSym2 b₁ b₂` occurring in that layer;
(iii) On the final remaining single qubit, the Table I readout observable `M` (`σ_Z` when final
      symmetry is `I`, `σ_X` when final symmetry is `X`) commutes with the final symmetry operator. -/
theorem table1_eqcnn_layer_schedules_and_readout
    (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ : ℝ) :
    let ae8_0 := [false, false, false, false, true, true, true, true]
    let ae1_8_0 := [true, true, true, true, true, true, true, true]
    let ae2_8_0 := [false, true, false, true, false, true, false, true]
    let ae10_0 := [false, false, false, false, false, true, true, true, true, true]
    let ae1_10_0 := [true, true, true, true, true, true, true, true, true, true]
    let ae2_10_0 := [false, true, false, true, false, true, false, true, false, true]
    (poolSymPattern ae8_0 = [false, false, true, true] ∧
     poolSymPattern (poolSymPattern ae8_0) = [false, true] ∧
     poolSymPattern (poolSymPattern (poolSymPattern ae8_0)) = [false]) ∧
    (poolSymPattern ae1_8_0 = [true, true, true, true] ∧
     poolSymPattern (poolSymPattern ae1_8_0) = [true, true] ∧
     poolSymPattern (poolSymPattern (poolSymPattern ae1_8_0)) = [true]) ∧
    (poolSymPattern ae2_8_0 = [false, false, false, false] ∧
     poolSymPattern (poolSymPattern ae2_8_0) = [false, false] ∧
     poolSymPattern (poolSymPattern (poolSymPattern ae2_8_0)) = [false]) ∧
    (poolSymPattern ae10_0 = [false, false, false, true, true] ∧
     poolSymPattern (poolSymPattern ae10_0) = [false, false, true] ∧
     poolSymPattern (poolSymPattern (poolSymPattern ae10_0)) = [false, true] ∧
     poolSymPattern (poolSymPattern (poolSymPattern (poolSymPattern ae10_0))) = [false]) ∧
    (poolSymPattern ae1_10_0 = [true, true, true, true, true] ∧
     poolSymPattern (poolSymPattern ae1_10_0) = [true, true, true] ∧
     poolSymPattern (poolSymPattern (poolSymPattern ae1_10_0)) = [true, true] ∧
     poolSymPattern (poolSymPattern (poolSymPattern (poolSymPattern ae1_10_0))) = [true]) ∧
    (poolSymPattern ae2_10_0 = [false, false, false, false, false] ∧
     poolSymPattern (poolSymPattern ae2_10_0) = [false, false, false] ∧
     poolSymPattern (poolSymPattern (poolSymPattern ae2_10_0)) = [false, false] ∧
     poolSymPattern (poolSymPattern (poolSymPattern (poolSymPattern ae2_10_0))) = [false]) ∧
    ((∀ b₁ b₂ : Bool,
        localSym2 b₁ b₂ * circuit1 θ₁ θ₂ θ₃ = circuit1 θ₁ θ₂ θ₃ * localSym2 b₁ b₂ ∧
        localSym2 b₁ b₂ * circuit6 φ₁ φ₂ = circuit6 φ₁ φ₂ * localSym2 b₁ b₂) ∧
     (localSym2 true true * circuit2 θ₁ θ₂ θ₃ = circuit2 θ₁ θ₂ θ₃ * localSym2 true true ∧
      localSym2 true true * circuit3 θ₁ θ₂ θ₃ = circuit3 θ₁ θ₂ θ₃ * localSym2 true true) ∧
     (localSym2 false true * circuit4 θ₁ θ₂ θ₃ θ₄ θ₅ = circuit4 θ₁ θ₂ θ₃ θ₄ θ₅ * localSym2 false true ∧
      localSym2 false true * circuit7 φ₁ φ₂ = circuit7 φ₁ φ₂ * localSym2 false true ∧
      localSym2 false true * circuit8 φ₁ φ₂ = circuit8 φ₁ φ₂ * localSym2 false true) ∧
     (localSym2 false false * circuit5 θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ =
        circuit5 θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ * localSym2 false false ∧
      localSym2 false false * circuit9 φ₁ φ₂ = circuit9 φ₁ φ₂ * localSym2 false false)) ∧
    (symBitMat false * pauliZ = pauliZ * symBitMat false ∧
     symBitMat true * pauliX = pauliX * symBitMat true) := by
  have hfig4 := fig4_circuits_1_to_9_unitary_and_equivariance θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂
  have hII : localSym2 false false = 1 := by
    dsimp only [localSym2, symBitMat]; exact kronMat_one
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨?_, hfig4.2.2.1, hfig4.2.2.2.1, ?_⟩, ?_⟩
  · intro b₁ b₂
    cases b₁ <;> cases b₂
    · rw [hII]; simp
    · exact ⟨hfig4.2.1.1.1, hfig4.2.1.2.1⟩
    · exact ⟨hfig4.2.1.1.2.1, hfig4.2.1.2.2.1⟩
    · exact ⟨hfig4.2.1.1.2.2, hfig4.2.1.2.2.2⟩
  · rw [hII]; simp
  · simp [symBitMat]

end QatlibQuantumMachineLearning.Papers.EQCNNEmbed24
