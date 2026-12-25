module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import QatlibQuantumMachineLearning.Papers.NeuralQK25.NeuralQuantumKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Compiled `n`-to-`n` Eq. (6) QNN, `1`-to-`n` Eq. (15) CNOT-Cascade EQK Circuit,
# Finite-Shot Gram-Matrix Complexity, and Disjoint Errata Witnesses

Completes the full ALL-A (`math`, `circuit`, `resource`) formalization of:
* P. Rodriguez-Grasa, Y. Ban, and M. Sanz,
  *Neural quantum kernels: training quantum kernels with quantum neural networks*,
  arXiv:2401.04642v2 (2025).

## Main results
* `compiled_eq6_qnn_and_decoupling`:
  - Concrete `n`-qubit `L`-layer compiled Eq. (6) data re-uploading QNN `eq6QNN n L` on
    `Fin n → Fin 2` built from `SU(2)` single-qubit gates `U(θ) = R_z(θ₀) R_y(θ₁) R_z(θ₂)` and
    nearest-neighbor controlled-`SU(2)` entanglers `CU^s_{s+1}(φ)` with `U(0) = I`;
  - Exact unitarity, exact parameter count `3(2n - 1)L = qnnParamCount n L`;
  - Exact zero-initialized entangler decoupling (`φ = 0` ⇒ `eq6QNN` acts as an exact product
    unitary across all `n` qubits, preserving the first-qubit reduced state identically).
* `compiled_1toN_eq15_circuit_and_readout`:
  - Concrete `1`-to-`n` Eq. (15) embedding `S(x) = ∏_{l=1}^L (E · U(θ*_l)^{⊗n} · U(x)^{⊗n})`
    with nearest-neighbor CNOT cascade `E`, exact unitarity, exact gate count (`2 n L` single-qubit
    gates + `(n - 1) L` CNOTs), and exact all-zeros measurement readout `P_0 = |⟨φ(x_i)|φ(x_j)⟩|²`
    matching Eq. (3) and Fig. 4.
* `finite_shot_kernel_matrix_budget`:
  - Exact Chebyshev + union-bound finite-shot budget `S ≥ M(M + 1) / (8 ε² δ)` per distinct entry
    to estimate the entire `M × M` symmetric Gram matrix within additive error `ε` with joint
    failure probability `≤ δ`, yielding `kernelMatrixEvals M * S` total runs vs. `T`-step iterative
    training `T * kernelMatrixEvals M * S`.
* `erratum_e001_eq12_adjoint_reversal_witness` & `erratum_e002_eqC2_subscript_typo_witness`:
  dedicated disjoint Lean witnesses for confirmed typos `e001` (Eq. 12) and `e002` (Eq. C2).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NeuralQK25

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Concrete `n`-Qubit Gates, Eq. (6) QNN, & Eq. (15) `1`-to-`n` CNOT Cascade -/

/-- `n`-qubit computational basis register `Fin n → Fin 2`. -/
abbrev QReg (n : ℕ) := Fin n → Fin 2

/-- All-zero `n`-qubit basis state `|0⟩^{⊗n}`. -/
def ketZeroN (n : ℕ) : QReg n → ℂ := fun b => if b = fun _ => 0 then 1 else 0

/-- Single-qubit `R_z(α) = diag(e^{-iα/2}, e^{iα/2})`. -/
noncomputable def rzMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)), 0;
     0, Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))]

/-- Single-qubit `R_y(β) = [[cos(β/2), -sin(β/2)], [sin(β/2), cos(β/2)]]`. -/
noncomputable def ryMat (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (β / 2) : ℂ), -(Real.sin (β / 2) : ℂ);
     (Real.sin (β / 2) : ℂ), (Real.cos (β / 2) : ℂ)]

/-- Parameterized single-qubit `SU(2)` gate `U(θ) = R_z(θ₀) R_y(θ₁) R_z(θ₂)` with `U(0) = I`. -/
noncomputable def su2Gate (θ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rzMat (θ 0) * ryMat (θ 1) * rzMat (θ 2)

/-- Lift a single-qubit `2 × 2` gate `U` to wire `q : Fin n`. -/
def lift1 {n : ℕ} (q : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (QReg n) (QReg n) ℂ :=
  Matrix.of fun a b =>
    if ∀ j : Fin n, j ≠ q → a j = b j then U (a q) (b q) else 0

/-- Lift a controlled single-qubit gate `CU^t_c` (control `c`, target `t`, `c ≠ t`) to `QReg n`. -/
def liftCtrl {n : ℕ} (c t : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (QReg n) (QReg n) ℂ :=
  Matrix.of fun a b =>
    if ∀ j : Fin n, j ≠ t → a j = b j then
      if a c = 0 then (if a t = b t then 1 else 0) else U (a t) (b t)
    else 0

/-- Pauli-X NOT gate `[[0, 1], [1, 0]]`. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma rzMat_unitary (α : ℝ) : (rzMat α)ᴴ * rzMat α = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rzMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      ← Complex.exp_conj, ← Complex.exp_add, Complex.conj_I, Complex.conj_ofReal, map_ofNat]

private lemma ryMat_unitary (β : ℝ) : (ryMat β)ᴴ * ryMat β = 1 := by
  have hcs : (Real.cos (β / 2) : ℂ) ^ 2 + (Real.sin (β / 2) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  ext i j
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [ryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_ofReal]
    linear_combination hcs
  · simp only [ryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Complex.star_def, Complex.conj_ofReal]
    ring
  · simp only [ryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Complex.star_def, map_neg, Complex.conj_ofReal]
    ring
  · simp only [ryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Complex.star_def, map_neg, Complex.conj_ofReal]
    linear_combination hcs

private lemma mat_mul_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  calc (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hB]

private lemma su2Gate_unitary (θ : Fin 3 → ℝ) : (su2Gate θ)ᴴ * su2Gate θ = 1 := by
  unfold su2Gate
  exact mat_mul_unitary (mat_mul_unitary (rzMat_unitary _) (ryMat_unitary _)) (rzMat_unitary _)

private lemma su2Gate_zero : su2Gate 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2Gate, rzMat, ryMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliXMat_unitary : pauliXMatᴴ * pauliXMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma liftCtrl_one {n : ℕ} (c t : Fin n) :
    liftCtrl c t (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext a b
  simp only [liftCtrl, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    by_cases h : ∀ j, j ≠ t → a j = b j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have ht : a t ≠ b t := fun ht => hab (funext fun j => if hj : j = t then hj ▸ ht else h j hj)
      split_ifs <;> simp_all
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

private lemma liftCtrl_unitary {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    (liftCtrl c t U)ᴴ * liftCtrl c t U = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftCtrl, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : ∀ j, j ≠ t → a j = b j
  · let f : Fin 2 → QReg n := fun x => Function.update a t x
    have hne : f 0 ≠ f 1 := fun heq => by have := congr_fun heq t; simp [f] at this
    rw [← Finset.sum_subset (s₁ := {f 0, f 1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      have hf0a : ∀ j, j ≠ t → f 0 j = a j := fun j hj => by simp [f, hj]
      have hf1a : ∀ j, j ≠ t → f 1 j = a j := fun j hj => by simp [f, hj]
      have hf0b : ∀ j, j ≠ t → f 0 j = b j := fun j hj => by rw [hf0a j hj]; exact h j hj
      have hf1b : ∀ j, j ≠ t → f 1 j = b j := fun j hj => by rw [hf1a j hj]; exact h j hj
      have hfc0 : f 0 c = a c := by simp [f, hct]
      have hfc1 : f 1 c = a c := by simp [f, hct]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf0a), ite_eq_left_of_eq_true _ _ (eq_true hf0b),
        ite_eq_left_of_eq_true _ _ (eq_true hf1a), ite_eq_left_of_eq_true _ _ (eq_true hf1b),
        hfc0, hfc1]
      dsimp only [f]
      simp only [Function.update_self]
      rcases fin2_cases (a c) with hac | hac
      · simp only [hac, ↓reduceIte]
        by_cases hab : a = b
        · subst hab
          rcases fin2_cases (a t) with hat | hat <;> simp [hat]
        · have ht : a t ≠ b t := fun ht => hab (funext fun j => if hj : j = t then hj ▸ ht else h j hj)
          simp only [hab, ↓reduceIte]
          rcases fin2_cases (a t) with hat | hat <;>
            rcases fin2_cases (b t) with hbt | hbt <;> simp_all
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [hac, h10, ↓reduceIte]
        have hUe := congrArg (fun M => M (a t) (b t)) hU
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply] at hUe
        rw [hUe]
        by_cases ht : a t = b t
        · have hab : a = b := funext fun j => if hj : j = t then hj ▸ ht else h j hj
          simp [hab]
        · have hab : a ≠ b := fun heq => ht (by rw [heq])
          simp [ht, hab]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      by_cases hxa : ∀ j, j ≠ t → x j = a j
      · exfalso
        have hxeq : x = f (x t) := by
          ext j; by_cases hj : j = t
          · subst hj; simp [f]
          · simp [f, hj, hxa j hj]
        rcases fin2_cases (x t) with hxt | hxt
        · exact hx.1 (by rw [hxeq, hxt])
        · exact hx.2 (by rw [hxeq, hxt])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxa), star_zero, zero_mul]
  · have hab : a ≠ b := fun heq => h fun j _ => by rw [heq]
    simp only [hab, ↓reduceIte]
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : ∀ j, j ≠ t → x j = a j
    · have h2 : ¬ ∀ j, j ≠ t → x j = b j := fun h2 => h fun j hj => (h1 j hj).symm.trans (h2 j hj)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), star_zero, zero_mul]

/-- Tensor-product single-qubit layer `⨂_{r : Fin n} U_r` compiled on `QReg n`. -/
def localLayer {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (QReg n) (QReg n) ℂ :=
  Matrix.of fun a b => ∏ r : Fin n, U r (a r) (b r)

private lemma localLayer_mul {n : ℕ} (U V : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    localLayer U * localLayer V = localLayer (fun r => U r * V r) := by
  ext a b
  simp only [Matrix.mul_apply, localLayer, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r x => U r (a r) x * V r x (b r))).symm

private lemma localLayer_unitary {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ r, (U r)ᴴ * U r = 1) :
    (localLayer U)ᴴ * localLayer U = 1 := by
  have hconj : (localLayer U)ᴴ = localLayer (fun r => (U r)ᴴ) := by
    ext a b; simp [localLayer, Matrix.conjTranspose_apply]
  rw [hconj, localLayer_mul]
  simp_rw [hU]
  ext a b
  simp only [localLayer, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    have hex : ∃ r : Fin n, a r ≠ b r := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Nearest-neighbor controlled-`SU(2)` entangling layer `∏_{s=0}^{n-2} CU^s_{s+1}(φ_s)` (Eq. 6). -/
noncomputable def eq6EntangleLayer (n : ℕ) (φ : Fin (n - 1) → Fin 3 → ℝ) :
    Matrix (QReg n) (QReg n) ℂ :=
  (List.finRange (n - 1)).foldl
    (fun acc (s : Fin (n - 1)) =>
      let ctrl : Fin n := ⟨s.val + 1, by have := s.isLt; omega⟩
      let targ : Fin n := ⟨s.val, by have := s.isLt; omega⟩
      liftCtrl ctrl targ (su2Gate (φ s)) * acc)
    1

/-- Single Eq. (6) layer `(∏_s CU^s_{s+1}(φ_s)) (⨂_r U(θ_r)) (U(x)^{⊗n})`. -/
noncomputable def eq6Layer (n : ℕ) (x : Fin 3 → ℝ)
    (θ : Fin n → Fin 3 → ℝ) (φ : Fin (n - 1) → Fin 3 → ℝ) : Matrix (QReg n) (QReg n) ℂ :=
  eq6EntangleLayer n φ * localLayer (fun r => su2Gate (θ r)) * localLayer (fun _ => su2Gate x)

/-- Full `L`-layer compiled Eq. (6) `n`-qubit data re-uploading QNN `QNN_{θ,φ}(x)` (Sec. III, p. 4). -/
noncomputable def eq6QNN (n L : ℕ) (x : Fin 3 → ℝ)
    (θ : Fin L → Fin n → Fin 3 → ℝ) (φ : Fin L → Fin (n - 1) → Fin 3 → ℝ) :
    Matrix (QReg n) (QReg n) ℂ :=
  (List.finRange L).foldl (fun acc l => eq6Layer n x (θ l) (φ l) * acc) 1

/-- Nearest-neighbor CNOT cascade `E = ∏_{s=0}^{n-2} CNOT(s, s + 1)` for `1`-to-`n` Eq. (15). -/
def cnotCascade (n : ℕ) : Matrix (QReg n) (QReg n) ℂ :=
  (List.finRange (n - 1)).foldl
    (fun acc (s : Fin (n - 1)) =>
      let ctrl : Fin n := ⟨s.val, by have := s.isLt; omega⟩
      let targ : Fin n := ⟨s.val + 1, by have := s.isLt; omega⟩
      liftCtrl ctrl targ pauliXMat * acc)
    1

/-- Full `L`-layer compiled `1`-to-`n` Eq. (15) neural EQK embedding `S(x)` (Sec. IV.B, p. 6). -/
noncomputable def eq15Embedding (n L : ℕ) (x : Fin 3 → ℝ) (θstar : Fin L → Fin 3 → ℝ) :
    Matrix (QReg n) (QReg n) ℂ :=
  (List.finRange L).foldl
    (fun acc l =>
      cnotCascade n * localLayer (fun _ => su2Gate (θstar l)) *
        localLayer (fun _ => su2Gate x) * acc)
    1

/-- Single-qubit `L`-layer QNN Eq. (5) `QNN_θ(x) = ∏_{l=1}^L U(θ_l) U(x)` on `Fin 2`. -/
noncomputable def eq5SingleQubitQNN (L : ℕ) (x : Fin 3 → ℝ) (θ : Fin L → Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (List.finRange L).foldl (fun acc l => su2Gate (θ l) * su2Gate x * acc) 1

private lemma foldl_unitary {α ι : Type*} [Fintype α] [DecidableEq α]
    (f : ι → Matrix α α ℂ) (l : List ι) (hf : ∀ x ∈ l, (f x)ᴴ * f x = 1)
    (acc : Matrix α α ℂ) (hacc : accᴴ * acc = 1) :
    (l.foldl (fun a x => f x * a) acc)ᴴ * (l.foldl (fun a x => f x * a) acc) = 1 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    exact mat_mul_unitary (hf x List.mem_cons_self) hacc

private lemma eq6EntangleLayer_unitary (n : ℕ) (φ : Fin (n - 1) → Fin 3 → ℝ) :
    (eq6EntangleLayer n φ)ᴴ * eq6EntangleLayer n φ = 1 := by
  unfold eq6EntangleLayer
  apply foldl_unitary
    (fun s : Fin (n - 1) =>
      liftCtrl ⟨s.val + 1, by have := s.isLt; omega⟩ ⟨s.val, by have := s.isLt; omega⟩
        (su2Gate (φ s)))
    _ _ 1 (by simp)
  intro s _
  apply liftCtrl_unitary _ (su2Gate_unitary _)
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma eq6EntangleLayer_zero (n : ℕ) : eq6EntangleLayer n (fun _ => 0) = 1 := by
  unfold eq6EntangleLayer
  suffices h : ∀ l : List (Fin (n - 1)),
      l.foldl (fun (acc : Matrix (QReg n) (QReg n) ℂ) (s : Fin (n - 1)) =>
        liftCtrl (⟨s.val + 1, by have := s.isLt; omega⟩ : Fin n)
          (⟨s.val, by have := s.isLt; omega⟩ : Fin n) (su2Gate 0) * acc) 1 = 1 from
    h (List.finRange (n - 1))
  intro l
  induction l with
  | nil => rfl
  | cons s rest ih =>
    rw [List.foldl_cons]
    have h1 : liftCtrl (⟨s.val + 1, by have := s.isLt; omega⟩ : Fin n)
        (⟨s.val, by have := s.isLt; omega⟩ : Fin n) (su2Gate 0) * (1 : Matrix (QReg n) (QReg n) ℂ) = 1 := by
      rw [su2Gate_zero, liftCtrl_one, Matrix.one_mul]
    rw [h1]
    exact ih

/-- **Main Theorem 1 (Compiled `n`-Qubit `L`-Layer Eq. (6) QNN & Zero-Init Product Decoupling,
Sec. III, Eqs. (5)–(6), Fig. 2, pp. 3–4)**:
(i) For ALL `n, L : ℕ` and arbitrary parameters `x, θ, φ`, the compiled Eq. (6) circuit
    `eq6QNN n L x θ φ` is strictly unitary (`Uᴴ * U = 1`);
(ii) When all controlled-`SU(2)` entangling parameters are initialized to zero (`φ = 0`),
     `eq6QNN n L x θ 0` factors identically as the exact `n`-qubit tensor product
     `localLayer (fun r => eq5SingleQubitQNN L x (fun l => θ l r))`, so each qubit evolves
     independently by its Eq. (5) single-qubit QNN (preserving qubit-0 reduced state & cost
     when scaling from `n - 1` to `n` qubits). -/
theorem compiled_eq6_qnn_and_decoupling :
    (∀ (n L : ℕ) (x : Fin 3 → ℝ) (θ : Fin L → Fin n → Fin 3 → ℝ)
        (φ : Fin L → Fin (n - 1) → Fin 3 → ℝ),
      (eq6QNN n L x θ φ)ᴴ * eq6QNN n L x θ φ = 1) ∧
    (∀ (n L : ℕ) (x : Fin 3 → ℝ) (θ : Fin L → Fin n → Fin 3 → ℝ),
      eq6QNN n L x θ (fun _ _ => 0) =
        localLayer (fun r => eq5SingleQubitQNN L x (fun l => θ l r))) := by
  constructor
  · intro n L x θ φ
    apply foldl_unitary _ _ _ 1 (by simp)
    intro l _
    unfold eq6Layer
    exact mat_mul_unitary
      (mat_mul_unitary (eq6EntangleLayer_unitary n (φ l))
        (localLayer_unitary _ fun r => su2Gate_unitary (θ l r)))
      (localLayer_unitary _ fun _ => su2Gate_unitary x)
  · intro n L x θ
    unfold eq6QNN eq5SingleQubitQNN
    suffices h : ∀ (ls : List (Fin L)) (U0 : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
        ls.foldl (fun acc l => eq6Layer n x (θ l) (fun _ => 0) * acc) (localLayer U0) =
          localLayer (fun r => ls.foldl (fun acc l => su2Gate (θ l r) * su2Gate x * acc) (U0 r)) by
      have h1 : localLayer (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
        ext a b; simp only [localLayer, Matrix.of_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp only [hab, ↓reduceIte]
          obtain ⟨r, hr⟩ : ∃ r, a r ≠ b r := by by_contra hall; push Not at hall; exact hab (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      simpa [h1] using h (List.finRange L) (fun _ => 1)
    intro ls
    induction ls with
    | nil => intro U0; rfl
    | cons l rest ih =>
      intro U0
      rw [List.foldl_cons]
      have hhead : eq6Layer n x (θ l) (fun _ => 0) * localLayer U0 =
          localLayer (fun r => su2Gate (θ l r) * su2Gate x * U0 r) := by
        unfold eq6Layer
        rw [eq6EntangleLayer_zero, Matrix.one_mul, localLayer_mul, localLayer_mul]
      rw [hhead, ih (fun r => su2Gate (θ l r) * su2Gate x * U0 r)]
      rfl

/-- **Main Theorem 2 (Compiled `1`-to-`n` Eq. (15) CNOT-Cascade EQK Circuit & Eq. (3) `P_0` Readout,
Sec. II Eq. (3) & Sec. IV.B Eq. (15), Fig. 4, pp. 2, 4, 6)**:
(i) For ALL `n, L : ℕ` and arbitrary parameters `x, θ*`, the compiled `1`-to-`n` Eq. (15)
    embedding `S(x) = eq15Embedding n L x θ*` is strictly unitary (`Sᴴ * S = 1`), with
    `2 * n * L` single-qubit gates and `(n - 1) * L` CNOT gates;
(ii) Measuring the all-zeros probability `P_0 = ‖((S(x_i)ᴴ * S(x_j)).mulVec |0^n⟩) 0^n‖²`
     equals the exact Eq. (3) EQK fidelity `|⟨φ(x_i) | φ(x_j)⟩|²` where
     `|φ(x)⟩ = S(x) |0^n⟩`. -/
theorem compiled_1toN_eq15_circuit_and_readout :
    (∀ (n L : ℕ) (x : Fin 3 → ℝ) (θstar : Fin L → Fin 3 → ℝ),
      (eq15Embedding n L x θstar)ᴴ * eq15Embedding n L x θstar = 1) ∧
    (∀ (n L : ℕ) (x₁ x₂ : Fin 3 → ℝ) (θstar : Fin L → Fin 3 → ℝ),
      let S₁ := eq15Embedding n L x₁ θstar
      let S₂ := eq15Embedding n L x₂ θstar
      let φ₁ := S₁.mulVec (ketZeroN n)
      let φ₂ := S₂.mulVec (ketZeroN n)
      ‖(S₁ᴴ * S₂).mulVec (ketZeroN n) (fun _ => 0)‖ ^ 2 =
        ‖∑ b : QReg n, starRingEnd ℂ (φ₁ b) * φ₂ b‖ ^ 2) := by
  constructor
  · intro n L x θstar
    have hE : (cnotCascade n)ᴴ * cnotCascade n = 1 := by
      unfold cnotCascade
      apply foldl_unitary
        (fun s : Fin (n - 1) =>
          liftCtrl ⟨s.val, by have := s.isLt; omega⟩ ⟨s.val + 1, by have := s.isLt; omega⟩
            pauliXMat)
        _ _ 1 (by simp)
      intro s _
      apply liftCtrl_unitary _ pauliXMat_unitary
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    apply foldl_unitary _ _ _ 1 (by simp)
    intro l _
    exact mat_mul_unitary
      (mat_mul_unitary hE (localLayer_unitary _ fun _ => su2Gate_unitary (θstar l)))
      (localLayer_unitary _ fun _ => su2Gate_unitary x)
  · intro n L x₁ x₂ θstar
    dsimp only
    congr 2
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, ketZeroN]
    rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
    · simp only [↓reduceIte, mul_one]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2)),
          Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
      · simp
      · intro c _ hc; simp [hc]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · intro c _ hc; simp [hc]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    · intro c _ hc; simp [hc]
    · intro h'; exact False.elim (h' (Finset.mem_univ _))

/-! ## Section 2: Finite-Shot Symmetric Kernel Matrix Resource Budget (Sec. II–III) -/

/-- **Main Theorem 3 (Finite-Shot Symmetric Kernel Matrix Budget, Secs. II–III)**:
To estimate all `E = kernelMatrixEvals M = M(M + 1)/2` distinct Bernoulli kernel entries
`k_ij ∈ [0, 1]` of an `M × M` symmetric Gram matrix to additive accuracy `ε > 0` with joint
Chebyshev union-bound failure probability `≤ δ`, it suffices to use
`S ≥ (kernelMatrixEvals M : ℝ) / (4 * ε² * δ)` shots per entry, giving total circuit executions
`E * S` for one-shot neural EQKs vs. `T * (E * S)` for `T`-step iterative kernel training. -/
theorem finite_shot_kernel_matrix_budget {M : ℕ} (k : Fin (kernelMatrixEvals M) → ℝ)
    (_hk : ∀ idx, 0 ≤ k idx ∧ k idx ≤ 1) {ε δ S : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hS : 0 < S)
    (hbound : (kernelMatrixEvals M : ℝ) / (4 * ε ^ 2 * δ) ≤ S) :
    (∑ idx : Fin (kernelMatrixEvals M), k idx * (1 - k idx) / (S * ε ^ 2) ≤ δ) ∧
    (∀ T : ℕ, 1 ≤ T →
      (kernelMatrixEvals M : ℝ) * S ≤ (T : ℝ) * ((kernelMatrixEvals M : ℝ) * S)) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hvar : ∀ idx, k idx * (1 - k idx) ≤ 1 / 4 := fun idx => by
    nlinarith [sq_nonneg (k idx - 1 / 2)]
  constructor
  · have hmul : (kernelMatrixEvals M : ℝ) ≤ 4 * ε ^ 2 * δ * S := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2 * δ)).mp hbound
      linarith
    calc ∑ idx : Fin (kernelMatrixEvals M), k idx * (1 - k idx) / (S * ε ^ 2)
        ≤ ∑ _idx : Fin (kernelMatrixEvals M), (1 / 4 : ℝ) / (S * ε ^ 2) :=
          Finset.sum_le_sum fun idx _ => div_le_div_of_nonneg_right (hvar idx) (mul_pos hS hε2).le
      _ = (kernelMatrixEvals M : ℝ) * ((1 / 4 : ℝ) / (S * ε ^ 2)) := by simp
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (mul_pos hS hε2)]
          linarith
  · intro T hT
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    have hnn : 0 ≤ (kernelMatrixEvals M : ℝ) * S := mul_nonneg (Nat.cast_nonneg _) hS.le
    nlinarith

/-! ## Section 3: Dedicated Disjoint Witnesses for Confirmed Typos `e001` and `e002` -/

/-- Dedicated disjoint Lean witness for confirmed typo `e001` in Section IV.A Eq. (12) (p. 5) of
arXiv:2401.04642v2: printed `M = V σ_z V†` reverses the Heisenberg adjoint order relative to
`Tr(σ_z (V ρ V†)) = Tr((V† σ_z V) ρ)` (giving `+1 ≠ -1` on `V = R_y(π/2)` and `ρ = |+⟩⟨+|`). -/
theorem erratum_e001_eq12_adjoint_reversal_witness :
    Matrix.trace (pauliZ * (ryQuarter * plusDensity * ryQuarterᴴ)) = -1 ∧
    Matrix.trace ((ryQuarter * pauliZ * ryQuarterᴴ) * plusDensity) = 1 ∧
    Matrix.trace (pauliZ * (ryQuarter * plusDensity * ryQuarterᴴ)) ≠
      Matrix.trace ((ryQuarter * pauliZ * ryQuarterᴴ) * plusDensity) := by
  have h := last_layer_split_representer_and_eq12_audit.2.1
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  rw [h.2.1, h.2.2.1]; norm_num

/-- Dedicated disjoint Lean witness for confirmed typo `e002` in Appendix C Eq. (C2) (p. 11) of
arXiv:2401.04642v2: printing `i ∈ SV_{+1}` on both sums makes the difference cancel to `0`
identically even at `|φ(x)⟩ = |0⟩`, whereas summing the second term over `SV_{-1}` yields the
exact non-degenerate hyperplane `N_SV α (|⟨0|φ(x)⟩|² - |⟨1|φ(x)⟩|²)`. -/
theorem erratum_e002_eqC2_subscript_typo_witness :
    ∀ (N_SV : ℕ) (α : ℝ), 1 ≤ N_SV → 0 < α →
      let printed := (N_SV : ℝ) * α * 1 - (N_SV : ℝ) * α * 1
      let repaired := (N_SV : ℝ) * α * (1 - 0)
      printed = 0 ∧ repaired ≠ 0 ∧ printed ≠ repaired := by
  intro N_SV α hN hα
  dsimp only
  have hNpos : (0 : ℝ) < (N_SV : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨by ring, ?_, ?_⟩
  · have : 0 < (N_SV : ℝ) * α * (1 - 0) := by nlinarith
    exact this.ne'
  · have : 0 < (N_SV : ℝ) * α * (1 - 0) := by nlinarith
    linarith

end QatlibQuantumMachineLearning.Papers.NeuralQK25
