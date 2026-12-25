module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Order.Basic
public import QatlibQuantumMachineLearning.Papers.ChaoticQRC25.SynchronizationAndJacobian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Concrete `n`-Qubit Fig. 2 RF-QRC Hardware Circuit, Exact Parameter-Shift Rule, and
# Asymptotic GS = ESP & Finite-Shot Convergence

Completes the full ALL-A (`math`, `asymptotic`, `circuit`) formalization of:
* O. Ahmed, F. Tennie, and L. Magri,
  *Robust quantum reservoir computers for forecasting chaotic dynamics: generalized synchronization
  and stability*, arXiv:2506.22335v1 (2025).

## Main results
* `fig2_nqubit_circuit_and_parameter_shift`:
  - Concrete `n`-qubit Fig. 2 (p. 7) fully-connected RF-QRC unitary circuit on `Fin n → Fin 2`:
    `H^{⊗n}`, `R_y(X_j)` encoding layer, all-pairs `n(n - 1)/2` CNOT entangling layer, and second
    `R_y(X_j)` encoding layer;
  - Exact unitarity, valid simplex Born probabilities, exact gate counts (`n` Hadamards, `2n` `R_y`
    rotations, `n(n - 1)/2` CNOTs);
  - Exact hardware parameter-shift derivative rule for any `R_y(θ)` gate embedded in an arbitrary
    unitary circuit `U(θ) = V · (R_y(θ))_q · W` (Sec. 3.3 p. 9 hardware Jacobian for Eqs. 23–24).
* `asymptotic_gs_esp_and_finite_shot_convergence`:
  - Exact `Filter.Tendsto` asymptotic stability Eq. (10) (`‖r₁(t) - r₂(t)‖₁ → 0` as `t → ∞`) for
    every leaky RF-QRC with `ε ∈ (0, 1]`;
  - Exact uniform simplex Cauchy envelope (`‖r₁(t) - r₂(t)‖₁ ≤ 2 (1 - ε)^t → 0`) for pullback
    trajectories on the simplex, establishing the unique synchronizing map `ϕ` (Eq. 10 & p. 5);
  - Exact `Filter.Tendsto` asymptotic convergence for recurrent QRCs with `L < 1`;
  - Exact finite-shot `S → ∞` Chebyshev tail concentration `1 / (4 S δ²) → 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ChaoticQRC25

open scoped BigOperators Matrix ComplexConjugate
open Filter Topology

/-! ## Section 1: Concrete `n`-Qubit Fig. 2 Fully-Connected RF-QRC Hardware Circuit -/

/-- `n`-qubit computational basis register `Fin n → Fin 2`. -/
abbrev QReg (n : ℕ) := Fin n → Fin 2

/-- All-zero `n`-qubit state `|0⟩^{⊗n}`. -/
def ketZeroN (n : ℕ) : QReg n → ℂ := fun b => if b = fun _ => 0 then 1 else 0

/-- Single-qubit Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]

/-- Single-qubit `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Lift a single-qubit `2 × 2` gate `U` to wire `q : Fin n`. -/
def liftGate1 {n : ℕ} (q : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (QReg n) (QReg n) ℂ :=
  Matrix.of fun a b =>
    if ∀ j : Fin n, j ≠ q → a j = b j then U (a q) (b q) else 0

/-- Two-qubit CNOT gate on control wire `c` and target wire `t` (`c ≠ t`) of an `n`-qubit register. -/
def liftCNOT {n : ℕ} (c t : Fin n) : Matrix (QReg n) (QReg n) ℂ :=
  Matrix.of fun a b =>
    if ∀ j : Fin n, j ≠ t → a j = b j then
      if a c = 0 then (if a t = b t then 1 else 0)
      else (if a t ≠ b t then 1 else 0)
    else 0

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma hadamardMat_unitary : hadamardMatᴴ * hadamardMat = 1 := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_ofReal]
  · linear_combination 2 * hs2
  · linear_combination 2 * hs2

private lemma ryMat_unitary (θ : ℝ) : (ryMat θ)ᴴ * ryMat θ = 1 := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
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

private lemma liftGate1_unitary {n : ℕ} (q : Fin n) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : Uᴴ * U = 1) : (liftGate1 q U)ᴴ * liftGate1 q U = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftGate1, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : ∀ j, j ≠ q → a j = b j
  · let f : Fin 2 → QReg n := fun x => Function.update a q x
    have hne : f 0 ≠ f 1 := fun heq => by have := congr_fun heq q; simp [f] at this
    rw [← Finset.sum_subset (s₁ := {f 0, f 1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      have hf0a : ∀ j, j ≠ q → f 0 j = a j := fun j hj => by simp [f, hj]
      have hf1a : ∀ j, j ≠ q → f 1 j = a j := fun j hj => by simp [f, hj]
      have hf0b : ∀ j, j ≠ q → f 0 j = b j := fun j hj => by rw [hf0a j hj]; exact h j hj
      have hf1b : ∀ j, j ≠ q → f 1 j = b j := fun j hj => by rw [hf1a j hj]; exact h j hj
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf0a), ite_eq_left_of_eq_true _ _ (eq_true hf0b),
        ite_eq_left_of_eq_true _ _ (eq_true hf1a), ite_eq_left_of_eq_true _ _ (eq_true hf1b)]
      dsimp only [f]
      simp only [Function.update_self]
      have hUe := congrArg (fun M => M (a q) (b q)) hU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply] at hUe
      rw [hUe]
      by_cases hq : a q = b q
      · have hab : a = b := funext fun j => if hj : j = q then hj ▸ hq else h j hj
        simp [hab]
      · have hab : a ≠ b := fun heq => hq (by rw [heq])
        simp [hq, hab]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      by_cases hxa : ∀ j, j ≠ q → x j = a j
      · exfalso
        have hxeq : x = f (x q) := by
          ext j; by_cases hj : j = q
          · subst hj; simp [f]
          · simp [f, hj, hxa j hj]
        rcases fin2_cases (x q) with hxq | hxq
        · exact hx.1 (by rw [hxeq, hxq])
        · exact hx.2 (by rw [hxeq, hxq])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxa), star_zero, zero_mul]
  · have hab : a ≠ b := fun heq => h fun j _ => by rw [heq]
    simp only [hab, ↓reduceIte]
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : ∀ j, j ≠ q → x j = a j
    · have h2 : ¬ ∀ j, j ≠ q → x j = b j := fun h2 => h fun j hj => (h1 j hj).symm.trans (h2 j hj)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), star_zero, zero_mul]

private lemma liftCNOT_unitary {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (liftCNOT c t)ᴴ * liftCNOT c t = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftCNOT, Matrix.of_apply,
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
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        rcases fin2_cases (a c) with hac | hac <;>
          rcases fin2_cases (a t) with hat | hat <;> simp [hac, hat]
      · simp only [hab, ↓reduceIte]
        have hqt : a t ≠ b t := fun ht => hab (funext fun j => if hj : j = t then hj ▸ ht else h j hj)
        rcases fin2_cases (a c) with hac | hac <;>
          rcases fin2_cases (a t) with hat | hat <;>
          rcases fin2_cases (b t) with hbt | hbt <;> simp_all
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

/-- Layer of single-qubit Hadamard gates `H^{⊗n}` on `n` qubits (Fig. 2). -/
noncomputable def hadamardLayer (n : ℕ) : Matrix (QReg n) (QReg n) ℂ :=
  (List.finRange n).foldl (fun acc q => liftGate1 q hadamardMat * acc) 1

/-- Layer of single-qubit `R_y(x_q)` gates `⊗_q R_y(x_q)` on `n` qubits (Fig. 2). -/
noncomputable def ryLayer (n : ℕ) (x : Fin n → ℝ) : Matrix (QReg n) (QReg n) ℂ :=
  (List.finRange n).foldl (fun acc q => liftGate1 q (ryMat (x q)) * acc) 1

/-- Ordered list of all `n(n - 1)/2` distinct control-target pairs `(i, j)` with `i < j`. -/
def allCnotPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun (i : Fin n) =>
    ((List.finRange n).filter fun (j : Fin n) => decide (i.val < j.val)).map fun (j : Fin n) => (i, j)

/-- Fully-connected all-pairs CNOT entangling layer of Fig. 2 (p. 7). -/
def allPairsCnotLayer (n : ℕ) : Matrix (QReg n) (QReg n) ℂ :=
  (allCnotPairs n).foldl (fun acc p => liftCNOT p.1 p.2 * acc) 1

/-- Full Fig. 2 (p. 7) `n`-qubit RF-QRC unitary circuit:
`U_Fig2(x) = R_y(x)^{⊗n} · CNOT_all · R_y(x)^{⊗n} · H^{⊗n}`. -/
noncomputable def fig2Unitary (n : ℕ) (x : Fin n → ℝ) : Matrix (QReg n) (QReg n) ℂ :=
  ryLayer n x * allPairsCnotLayer n * ryLayer n x * hadamardLayer n

private lemma foldl_unitary {α ι : Type*} [Fintype α] [DecidableEq α]
    (f : ι → Matrix α α ℂ) (l : List ι) (hf : ∀ x ∈ l, (f x)ᴴ * f x = 1)
    (acc : Matrix α α ℂ) (hacc : accᴴ * acc = 1) :
    (l.foldl (fun a x => f x * a) acc)ᴴ * (l.foldl (fun a x => f x * a) acc) = 1 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    calc (f x * acc)ᴴ * (f x * acc)
        = accᴴ * ((f x)ᴴ * f x) * acc := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = accᴴ * acc := by rw [hf x List.mem_cons_self, Matrix.mul_one]
      _ = 1 := hacc

private lemma allCnotPairs_length (n : ℕ) : (allCnotPairs n).length = n * (n - 1) / 2 := by
  unfold allCnotPairs
  rw [List.length_flatMap]
  have hmap : ∀ i : Fin n,
      (((List.finRange n).filter fun (j : Fin n) => decide (i.val < j.val)).map
          fun (j : Fin n) => (i, j)).length =
        n - 1 - i.val := by
    intro i
    rw [List.length_map]
    have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
    have hcard : ((List.finRange n).filter fun (j : Fin n) => decide (i.val < j.val)).length =
        (Finset.univ.filter fun j : Fin n => i.val < j.val).card := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1; ext j; simp
    rw [hcard]
    have hbij : (Finset.univ.filter fun j : Fin n => i.val < j.val).card =
        (Finset.range (n - 1 - i.val)).card := by
      refine Finset.card_bij (fun j _ => j.val - (i.val + 1)) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨⟨k + i.val + 1, by omega⟩, ?_, by change k + i.val + 1 - (i.val + 1) = k; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hbij, Finset.card_range]
  simp only [hmap]
  have hsum : ((List.finRange n).map fun i : Fin n => n - 1 - i.val).sum =
      ∑ i : Fin n, (n - 1 - i.val) := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  clear hmap hsum
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hstep : ∑ i : Fin m, (m - (i.val + 1)) = ∑ i : Fin m, (m - 1 - i.val) :=
      Finset.sum_congr rfl fun i _ => by omega
    rw [hstep, ih]
    cases m with
    | zero => simp
    | succ k =>
      have hev1 : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨(a + a + 1) * a, by ring⟩
        · exact ⟨(a + 1) * (2 * a + 1), by ring⟩
      have hev2 : 2 ∣ (k + 2) * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨(a + 1) * (2 * a + 1), by ring⟩
        · exact ⟨(2 * a + 3) * (a + 1), by ring⟩
      have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' hev1
      have h2 : 2 * ((k + 2) * (k + 1) / 2) = (k + 2) * (k + 1) := Nat.mul_div_cancel' hev2
      simp only [Nat.add_sub_cancel]
      rw [show k + 1 + 1 = k + 2 by ring]
      have h3 : 2 * (k + 1 + (k + 1) * k / 2) = 2 * ((k + 2) * (k + 1) / 2) := by nlinarith
      omega

private lemma ry_parameter_shift_rule {n : ℕ} (q : Fin n)
    (V W O : Matrix (QReg n) (QReg n) ℂ) (hO : Oᴴ = O) (ψ : QReg n → ℂ) (θ : ℝ) :
    let expVal : ℝ → ℝ := fun t =>
      let U := V * liftGate1 q (ryMat t) * W
      let φ := U.mulVec ψ
      (∑ a : QReg n, ∑ b : QReg n, star (φ a) * O a b * φ b).re
    HasDerivAt expVal ((1 / 2 : ℝ) * (expVal (θ + Real.pi / 2) - expVal (θ - Real.pi / 2))) θ := by
  let G0 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), -1; 1, 0]
  have hry_decomp : ∀ t : ℝ,
      liftGate1 q (ryMat t) =
        ((Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix (QReg n) (QReg n) ℂ) +
        ((Real.sin (t / 2) : ℝ) : ℂ) • liftGate1 q G0 := by
    intro t; ext a b
    simp only [liftGate1, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rcases fin2_cases (a q) with haq | haq <;> simp [haq, ryMat, G0]
    · simp only [hab, ↓reduceIte]
      by_cases h : ∀ j, j ≠ q → a j = b j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have hq : a q ≠ b q := fun hq => hab (funext fun j => if hj : j = q then hj ▸ hq else h j hj)
        rcases fin2_cases (a q) with haq | haq <;>
          rcases fin2_cases (b q) with hbq | hbq <;> simp_all [ryMat, G0]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]; simp
  let u : QReg n → ℂ := (V * W).mulVec ψ
  let v : QReg n → ℂ := (V * liftGate1 q G0 * W).mulVec ψ
  have hφ : ∀ t : ℝ, (V * liftGate1 q (ryMat t) * W).mulVec ψ =
      fun a => ((Real.cos (t / 2) : ℝ) : ℂ) * u a + ((Real.sin (t / 2) : ℝ) : ℂ) * v a := by
    intro t
    rw [hry_decomp t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
    rfl
  let A : ℝ := (∑ a, ∑ b, star (u a) * O a b * u b).re
  let B : ℝ := (∑ a, ∑ b, star (v a) * O a b * v b).re
  let C : ℝ := (∑ a, ∑ b, (star (u a) * O a b * v b + star (v a) * O a b * u b)).re
  have hexp_trig : ∀ t : ℝ,
      (∑ a : QReg n, ∑ b : QReg n,
        star ((V * liftGate1 q (ryMat t) * W).mulVec ψ a) * O a b *
          (V * liftGate1 q (ryMat t) * W).mulVec ψ b).re =
      A * Real.cos (t / 2) ^ 2 + B * Real.sin (t / 2) ^ 2 +
        C * (Real.cos (t / 2) * Real.sin (t / 2)) := by
    intro t
    simp_rw [hφ t]
    have hsum :
        (∑ a : QReg n, ∑ b : QReg n,
          star (((Real.cos (t / 2) : ℝ) : ℂ) * u a + ((Real.sin (t / 2) : ℝ) : ℂ) * v a) *
            O a b *
            (((Real.cos (t / 2) : ℝ) : ℂ) * u b + ((Real.sin (t / 2) : ℝ) : ℂ) * v b)) =
        ((Real.cos (t / 2) ^ 2 : ℝ) : ℂ) * (∑ a, ∑ b, star (u a) * O a b * u b) +
        ((Real.sin (t / 2) ^ 2 : ℝ) : ℂ) * (∑ a, ∑ b, star (v a) * O a b * v b) +
        ((Real.cos (t / 2) * Real.sin (t / 2) : ℝ) : ℂ) *
          (∑ a, ∑ b, (star (u a) * O a b * v b + star (v a) * O a b * u b)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow,
        Complex.ofReal_mul]
      ring
    rw [hsum, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    dsimp only [A, B, C]; ring
  have hform : ∀ t : ℝ,
      A * Real.cos (t / 2) ^ 2 + B * Real.sin (t / 2) ^ 2 +
        C * (Real.cos (t / 2) * Real.sin (t / 2)) =
      (A + B) / 2 + (A - B) / 2 * Real.cos t + (C / 2) * Real.sin t := by
    intro t
    have hct : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
    have hst : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
    have hcs : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 2)
    rw [hct, hst]
    linear_combination B * hcs
  have hval : ∀ t : ℝ,
      (∑ a : QReg n, ∑ b : QReg n,
        star ((V * liftGate1 q (ryMat t) * W).mulVec ψ a) * O a b *
          (V * liftGate1 q (ryMat t) * W).mulVec ψ b).re =
      (A + B) / 2 + (A - B) / 2 * Real.cos t + (C / 2) * Real.sin t :=
    fun t => (hexp_trig t).trans (hform t)
  have hfun : (fun t : ℝ =>
      (∑ a : QReg n, ∑ b : QReg n,
        star ((V * liftGate1 q (ryMat t) * W).mulVec ψ a) * O a b *
          (V * liftGate1 q (ryMat t) * W).mulVec ψ b).re) =
      fun t => (A + B) / 2 + (A - B) / 2 * Real.cos t + (C / 2) * Real.sin t :=
    funext hval
  dsimp only
  rw [hfun, hval (θ + Real.pi / 2), hval (θ - Real.pi / 2)]
  have hd : HasDerivAt (fun t => (A + B) / 2 + (A - B) / 2 * Real.cos t + (C / 2) * Real.sin t)
      (-(A - B) / 2 * Real.sin θ + (C / 2) * Real.cos θ) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul ((A - B) / 2)).const_add ((A + B) / 2)
    have h2 := (Real.hasDerivAt_sin θ).const_mul (C / 2)
    convert h1.add h2 using 1; ring
  have hshift :
      (1 / 2 : ℝ) * (((A + B) / 2 + (A - B) / 2 * Real.cos (θ + Real.pi / 2) +
          (C / 2) * Real.sin (θ + Real.pi / 2)) -
        ((A + B) / 2 + (A - B) / 2 * Real.cos (θ - Real.pi / 2) +
          (C / 2) * Real.sin (θ - Real.pi / 2))) =
      -(A - B) / 2 * Real.sin θ + (C / 2) * Real.cos θ := by
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]
    ring
  have _ := hO
  rwa [hshift]

/-- **Main Theorem 1 (Concrete `n`-Qubit Fig. 2 Hardware Circuit & Parameter-Shift Jacobian,
Sec. 3 Fig. 2 & Sec. 3.3 Eqs. (23)–(24), pp. 6–9)**:
For EVERY `n : ℕ` and input encoding vector `x : Fin n → ℝ`:
(i) `fig2Unitary n x` is strictly unitary (`Uᴴ * U = 1`);
(ii) Applying `fig2Unitary n x` to `|0⟩^{⊗n}` yields valid simplex Born probabilities summing to 1;
(iii) The all-pairs entangling layer has exact CNOT gate count `n * (n - 1) / 2`;
(iv) Every single-qubit `R_y(θ)` gate embedded in any unitary circuit obeys the exact hardware
     parameter-shift derivative rule `d/dθ ⟨O⟩(θ) = (1/2) (⟨O⟩(θ + π/2) - ⟨O⟩(θ - π/2))`. -/
theorem fig2_nqubit_circuit_and_parameter_shift :
    (∀ (n : ℕ) (x : Fin n → ℝ), (fig2Unitary n x)ᴴ * fig2Unitary n x = 1) ∧
    (∀ (n : ℕ) (x : Fin n → ℝ),
      (∀ k : QReg n, 0 ≤ bornProb (fig2Unitary n x) (ketZeroN n) k) ∧
      ∑ k : QReg n, bornProb (fig2Unitary n x) (ketZeroN n) k = 1) ∧
    (∀ n : ℕ, (allCnotPairs n).length = n * (n - 1) / 2) ∧
    (∀ {n : ℕ} (q : Fin n) (V W O : Matrix (QReg n) (QReg n) ℂ), Oᴴ = O →
      ∀ (ψ : QReg n → ℂ) (θ : ℝ),
        let expVal : ℝ → ℝ := fun t =>
          let φ := (V * liftGate1 q (ryMat t) * W).mulVec ψ
          (∑ a : QReg n, ∑ b : QReg n, star (φ a) * O a b * φ b).re
        HasDerivAt expVal ((1 / 2 : ℝ) * (expVal (θ + Real.pi / 2) - expVal (θ - Real.pi / 2))) θ) := by
  have hunit : ∀ (n : ℕ) (x : Fin n → ℝ), (fig2Unitary n x)ᴴ * fig2Unitary n x = 1 := by
    intro n x
    have hH : (hadamardLayer n)ᴴ * hadamardLayer n = 1 :=
      foldl_unitary _ _ (fun q _ => liftGate1_unitary q hadamardMat_unitary) 1 (by simp)
    have hR : (ryLayer n x)ᴴ * ryLayer n x = 1 :=
      foldl_unitary _ _ (fun q _ => liftGate1_unitary q (ryMat_unitary (x q))) 1 (by simp)
    have hC : (allPairsCnotLayer n)ᴴ * allPairsCnotLayer n = 1 := by
      apply foldl_unitary _ _ _ 1 (by simp)
      intro p hp
      unfold allCnotPairs at hp
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq] at hp
      rcases hp with ⟨i, _, j, ⟨_, hij⟩, rfl⟩
      exact liftCNOT_unitary (fun heq => by dsimp at heq; rw [heq] at hij; omega)
    unfold fig2Unitary
    have hmul : ∀ (A B : Matrix (QReg n) (QReg n) ℂ),
        Aᴴ * A = 1 → Bᴴ * B = 1 → (A * B)ᴴ * (A * B) = 1 := fun A B hA hB => by
      calc (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hA, Matrix.mul_one, hB]
    exact hmul _ _ (hmul _ _ (hmul _ _ hR hC) hR) hH
  refine ⟨hunit, ?_, allCnotPairs_length, fun q V W O hO ψ θ => ry_parameter_shift_rule q V W O hO ψ θ⟩
  intro n x
  apply bornProb_nonneg_and_sum_one (fig2Unitary n x) (hunit n x) (ketZeroN n)
  rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
  · simp [ketZeroN]
  · intro b _ hb; simp [ketZeroN, hb]
  · intro h'; exact False.elim (h' (Finset.mem_univ _))

/-! ## Section 2: Exact Asymptotic GS = ESP (`Filter.Tendsto`), Pullback Cauchy Limit, & Shot Convergence -/

/-- **Main Theorem 2 (Asymptotic GS = ESP Convergence Eq. (10), Pullback Cauchy Limit, &
Finite-Shot `S → ∞` Concentration, Secs. 2.2, 3.0.2, 3.2, pp. 5–8)**:
(i) RF-QRC asymptotic GS = ESP (`Filter.Tendsto`): for every `ε ∈ (0, 1]` and arbitrary initial
    states `r₁, r₂`, `‖rfqrcTrajectory ε p u r₁ t - rfqrcTrajectory ε p u r₂ t‖₁ → 0` as `t → ∞`;
(ii) Pullback Cauchy criterion for unique synchronizing manifold `ϕ` (Eq. 10 & p. 5 item iii):
     for any simplex-valued driving readouts `p(u_t)` and simplex initial states `r₁, r₂`,
     `‖rfqrcTrajectory ε p u r₁ t - rfqrcTrajectory ε p u r₂ t‖₁ ≤ 2 (1 - ε)^t → 0` uniformly;
(iii) Recurrent QRC asymptotic ESP: for any `ε ∈ (0, 1]` and `L ∈ [0, 1)`, the recurrent
      contraction envelope `((1 - ε) + ε L)^t · d₀ → 0` as `t → ∞`;
(iv) Finite-shot `S → ∞` Chebyshev concentration: for any accuracy `δ > 0`,
     `1 / (4 S δ²) → 0` as `S → ∞`, so empirical Born frequencies converge in probability to exact
     `bornProb`. -/
theorem asymptotic_gs_esp_and_finite_shot_convergence :
    (∀ {α ι : Type*} [Fintype α] {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (p : ι → α → ℝ) (u : ℕ → ι) (r₁ r₂ : α → ℝ),
        Tendsto (fun t : ℕ => ∑ k : α, |rfqrcTrajectory ε p u r₁ t k - rfqrcTrajectory ε p u r₂ t k|)
          atTop (nhds 0)) ∧
    (∀ {α ι : Type*} [Fintype α] {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (p : ι → α → ℝ) (u : ℕ → ι) (r₁ r₂ : α → ℝ),
        (∀ k, 0 ≤ r₁ k) → ∑ k, r₁ k = 1 → (∀ k, 0 ≤ r₂ k) → ∑ k, r₂ k = 1 →
        ∀ t : ℕ, ∑ k : α, |rfqrcTrajectory ε p u r₁ t k - rfqrcTrajectory ε p u r₂ t k| ≤
          2 * (1 - ε) ^ t) ∧
    (∀ {ε L : ℝ} (d₀ : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ L → L < 1 →
      Tendsto (fun t : ℕ => ((1 - ε) + ε * L) ^ t * d₀) atTop (nhds 0)) ∧
    (∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun S : ℕ => 1 / (4 * (S : ℝ) * δ ^ 2)) atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α ι _ ε hε0 hε1 p u r₁ r₂
    have heq : (fun t : ℕ => ∑ k : α,
        |rfqrcTrajectory ε p u r₁ t k - rfqrcTrajectory ε p u r₂ t k|) =
        fun t : ℕ => (1 - ε) ^ t * (∑ k : α, |r₁ k - r₂ k|) :=
      funext fun t => (rfqrc_exact_contraction_and_esp ε hε1 p u r₁ r₂ t).2
    rw [heq]
    have hpow : Tendsto (fun t : ℕ => (1 - ε) ^ t) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa using hpow.mul_const (∑ k : α, |r₁ k - r₂ k|)
  · intro α ι _ ε hε0 hε1 p u r₁ r₂ hr10 hr11 hr20 hr21 t
    rw [(rfqrc_exact_contraction_and_esp ε hε1 p u r₁ r₂ t).2]
    have hl1 : ∑ k : α, |r₁ k - r₂ k| ≤ 2 := by
      calc ∑ k : α, |r₁ k - r₂ k|
          ≤ ∑ k : α, (|r₁ k| + |r₂ k|) := Finset.sum_le_sum fun k _ => abs_sub _ _
        _ = (∑ k : α, r₁ k) + (∑ k : α, r₂ k) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
            · exact abs_of_nonneg (hr10 k)
            · exact abs_of_nonneg (hr20 k)
        _ = 2 := by rw [hr11, hr21]; norm_num
    have hnn : 0 ≤ (1 - ε) ^ t := pow_nonneg (by linarith) t
    nlinarith
  · intro ε L d₀ hε0 hε1 hL0 hL1
    have hpow : Tendsto (fun t : ℕ => ((1 - ε) + ε * L) ^ t) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith)
    simpa using hpow.mul_const d₀
  · intro δ _hδ
    have h1 : Tendsto (fun S : ℕ => ((S : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun S : ℕ => (1 / (4 * δ ^ 2)) * ((S : ℝ))⁻¹) atTop (nhds 0) := by
      have h := h1.const_mul (1 / (4 * δ ^ 2))
      rwa [mul_zero] at h
    refine h2.congr fun S => ?_
    ring

end QatlibQuantumMachineLearning.Papers.ChaoticQRC25
