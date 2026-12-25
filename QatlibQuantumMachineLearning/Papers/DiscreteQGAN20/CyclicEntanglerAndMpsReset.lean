/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.DiscreteQGAN20.ParamShiftAndEstimator
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Cyclic Entangler Layout (Eqs. (3), (6)) & MPS Mid-Circuit Qubit-Reset Equivalence (Figs. 4–5)

Companion module to `QatlibQuantumMachineLearning.Papers.DiscreteQGAN20.ParamShiftAndEstimator`,
closing the `circuit` boundary of:
* Haozhen Situ, Zhimin He, Yuyi Wang, Lvzhou Li, and Shenggen Zheng,
  "Quantum generative adversarial network for generating discrete distribution",
  Information Sciences 538, 193–208 (2020) / arXiv:1807.01235v6 (2020).

## Main Results
1. **Explicit `N`-Qubit Register & Gate Embeddings (`embedSingleQubitRot`, `embedCP`)**:
   On the full `2^N`-dimensional register `QubitReg N := Fin N → Bool`:
   - `embedSingleQubitRot G q θ` embeds any single-qubit Hermitian involutory rotation `R_G(θ)`
     (`R_x, R_y, R_z` of Eq. (4)) on wire `q : Fin N`, proved unitary and obeying the exact
     analytic parameter-shift derivative Eq. (20) inside any `N`-qubit circuit.
   - `embedCP c t θ` embeds the two-qubit controlled-phase gate `CP(θ)` (Eq. (7)) on control `c`
     and target `t`, proved unitary and obeying the exact analytic parameter-shift derivative
     Eq. (19) inside any `N`-qubit circuit.
2. **Explicit `N`-Qubit Rotation Layer (Eq. (3)) & Cyclic Ring Entangler (Eq. (6))**:
   For every `N ≥ 2`, defines the exact Eq. (3) single-qubit rotation layer
   `∏_{i=1}^N Rz_i(θ_{l,3}^i) Rx_i(θ_{l,2}^i) Rz_i(θ_{l,1}^i)`, the exact Eq. (6) cyclic ring
   entangler `∏_{i=1}^N Rx_{(i mod N)+1}(θ_{l,5}^i) CP_{i,(i mod N)+1}(θ_{l,4}^i)`, the full layer
   `generalLayer`, and the `L`-layer `N`-qubit generator `generalGeneratorCircuit`. Proves
   unitarity of every layer and full circuit, distinctness of every cyclic control/target pair
   (`cycNext i ≠ i`), and direct analytic parameter-shift differentiability for any embedded
   rotation or controlled-phase gate in the assembled `N`-qubit circuit.
3. **Exact MPS Mid-Circuit Measurement & Classical-`X` Qubit-Reset Equivalence (Figs. 4–5, Sec. 2.2)**:
   For any number of output nodes `N`, any finite virtual-qubit Hilbert basis `β` (e.g., `Fin V → Bool`),
   and any sequence of `N` node unitaries `U : Fin N → Matrix (Bool × β) (Bool × β) ℂ`:
   - Formalizes the unrolled `(N + V)`-qubit MPS circuit (Fig. 4) with deferred joint measurement
     of all `N` output qubits (`mpsUnrolledProb`);
   - Formalizes the recycled `(V + 1)`-qubit MPS circuit (Fig. 5) with sequential mid-circuit
     computational-basis measurement of the top qubit followed by classically-controlled `X` reset
     back to `|0⟩` (`mpsRecycledProb`);
   - Proves exact step-wise reset invariance (`fig5_midCircuitReset_eq_ket0_tensor`) and exact
     `N`-bit output distribution equality `mpsRecycledProb U φ₀ x = mpsUnrolledProb U φ₀ x` for
     every `x : Fin N → Bool`, together with total probability normalization
     `∑ x, mpsRecycledProb U φ₀ x = 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.DiscreteQGAN20

open scoped BigOperators Matrix

/-! ## Section 1: Explicit `N`-Qubit Register, Single-Qubit Rotations & Embedded `CP(θ)` -/

/-- `N`-qubit computational-basis index type `Fin N → Bool` (`2^N` basis states). -/
abbrev QubitReg (N : ℕ) := Fin N → Bool

/-- Bool-indexed single-qubit Pauli matrices matching `pauliX`, `pauliY`, `pauliZ` of Eq. (4). -/
def pauliXBool : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then 0 else 1

def pauliYBool : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

def pauliZBool : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    if a = b then (if a then -1 else 1) else 0

/-- Embed a single-qubit matrix `A` on wire `q : Fin N` of an `N`-qubit register. -/
def embedSingleQubit {N : ℕ} (q : Fin N) (A : Matrix Bool Bool ℂ) :
    Matrix (QubitReg N) (QubitReg N) ℂ :=
  Matrix.of fun x y =>
    if ∀ k : Fin N, k ≠ q → x k = y k then A (x q) (y q) else 0

/-- Embedded `N`-qubit Pauli rotation `R_G^{(q)}(θ)` via `involRotGate`. -/
noncomputable def embedSingleQubitRot {N : ℕ} (G : Matrix Bool Bool ℂ) (q : Fin N) (θ : ℝ) :
    Matrix (QubitReg N) (QubitReg N) ℂ :=
  involRotGate (embedSingleQubit q G) θ

/-- Embedded `N`-qubit `R_x^{(q)}(θ)` rotation gate (Eq. (4), p. 5). -/
noncomputable def embedRx {N : ℕ} (q : Fin N) (θ : ℝ) : Matrix (QubitReg N) (QubitReg N) ℂ :=
  embedSingleQubitRot pauliXBool q θ

/-- Embedded `N`-qubit `R_z^{(q)}(θ)` rotation gate (Eq. (4), p. 5). -/
noncomputable def embedRz {N : ℕ} (q : Fin N) (θ : ℝ) : Matrix (QubitReg N) (QubitReg N) ℂ :=
  embedSingleQubitRot pauliZBool q θ

/-- Orthogonal `|11⟩⟨11|` projector on wires `(c, t)` of an `N`-qubit register. -/
def embedProj11 {N : ℕ} (c t : Fin N) : Matrix (QubitReg N) (QubitReg N) ℂ :=
  Matrix.of fun x y => if x = y ∧ x c = true ∧ x t = true then 1 else 0

/-- Embedded two-qubit controlled-phase gate `CP_{c,t}(θ)` on an `N`-qubit register (Eq. (7), p. 5). -/
noncomputable def embedCP {N : ℕ} (c t : Fin N) (θ : ℝ) : Matrix (QubitReg N) (QubitReg N) ℂ :=
  projPhaseGate (embedProj11 c t) θ

private lemma pauliXBool_herm : pauliXBoolᴴ = pauliXBool := by
  ext a b; cases a <;> cases b <;> simp [pauliXBool, Matrix.conjTranspose_apply]

private lemma pauliXBool_sq : pauliXBool * pauliXBool = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliXBool, Matrix.mul_apply]

private lemma pauliYBool_herm : pauliYBoolᴴ = pauliYBool := by
  ext a b; cases a <;> cases b <;> simp [pauliYBool, Matrix.conjTranspose_apply]

private lemma pauliYBool_sq : pauliYBool * pauliYBool = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliYBool, Matrix.mul_apply]

private lemma pauliZBool_herm : pauliZBoolᴴ = pauliZBool := by
  ext a b; cases a <;> cases b <;> simp [pauliZBool, Matrix.conjTranspose_apply]

private lemma pauliZBool_sq : pauliZBool * pauliZBool = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliZBool, Matrix.mul_apply]

private lemma embedSingleQubit_conjTranspose {N : ℕ} (q : Fin N) (A : Matrix Bool Bool ℂ) :
    (embedSingleQubit q A)ᴴ = embedSingleQubit q Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedSingleQubit, Matrix.of_apply]
  have hiff : (∀ k : Fin N, k ≠ q → y k = x k) ↔ (∀ k : Fin N, k ≠ q → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  simp only [hiff]
  split_ifs <;> simp

private lemma embedSingleQubit_mul {N : ℕ} (q : Fin N) (A B : Matrix Bool Bool ℂ) :
    embedSingleQubit q A * embedSingleQubit q B = embedSingleQubit q (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, embedSingleQubit, Matrix.of_apply]
  by_cases hxy : ∀ k : Fin N, k ≠ q → x k = y k
  · simp only [eq_true hxy, ite_true]
    have hne : Function.update x q false ≠ Function.update x q true := by
      intro h; have := congrArg (fun f => f q) h; simp at this
    have hterm : ∀ z : QubitReg N,
        (if ∀ k : Fin N, k ≠ q → x k = z k then A (x q) (z q) else 0) *
        (if ∀ k : Fin N, k ≠ q → z k = y k then B (z q) (y q) else 0) =
        (if z = Function.update x q true then A (x q) true * B true (y q) else 0) +
        (if z = Function.update x q false then A (x q) false * B false (y q) else 0) := by
      intro z
      by_cases hxz : ∀ k : Fin N, k ≠ q → x k = z k
      · have hzy : ∀ k : Fin N, k ≠ q → z k = y k := fun k hk => (hxz k hk).symm.trans (hxy k hk)
        have hupd : z = Function.update x q (z q) := by
          ext k
          by_cases hk : k = q
          · rw [hk]; simp
          · simp [Function.update, hk, hxz k hk]
        cases hzq : z q
        · have hzF : z = Function.update x q false := by rwa [hzq] at hupd
          have hzT : z ≠ Function.update x q true := by rw [hzF]; exact hne
          simp only [eq_true hxz, eq_true hzy, eq_false hzT, eq_true hzF, ite_true, ite_false,
            zero_add]
        · have hzT : z = Function.update x q true := by rwa [hzq] at hupd
          have hzF : z ≠ Function.update x q false := by rw [hzT]; exact hne.symm
          simp only [eq_true hxz, eq_true hzy, eq_true hzT, eq_false hzF, ite_true, ite_false,
            add_zero]
      · have hzT : z ≠ Function.update x q true := by
          intro heq; apply hxz; intro k hk
          have := congrArg (fun f => f k) heq; simp [Function.update, hk] at this; exact this.symm
        have hzF : z ≠ Function.update x q false := by
          intro heq; apply hxz; intro k hk
          have := congrArg (fun f => f k) heq; simp [Function.update, hk] at this; exact this.symm
        simp only [eq_false hxz, eq_false hzT, eq_false hzF, ite_false, zero_mul, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  · simp only [eq_false hxy, ite_false]
    apply Finset.sum_eq_zero; intro z _
    by_cases hxz : ∀ k : Fin N, k ≠ q → x k = z k
    · have hzy : ¬ ∀ k : Fin N, k ≠ q → z k = y k := fun h =>
        hxy (fun k hk => (hxz k hk).trans (h k hk))
      simp only [eq_false hzy, ite_false, mul_zero]
    · simp only [eq_false hxz, ite_false, zero_mul]

private lemma embedSingleQubit_one {N : ℕ} (q : Fin N) :
    embedSingleQubit q (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  simp only [embedSingleQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hrest : ∀ k : Fin N, k ≠ q → x k = y k
    · have hq : x q ≠ y q := by
        intro hq; apply hxy; ext k
        by_cases hk : k = q
        · rw [hk]; exact hq
        · exact hrest k hk
      simp [hxy, hq]
    · simp [hxy, hrest]

/-- Embedded single-qubit Hermitian involution properties on `QubitReg N`. -/
theorem embedSingleQubit_herm_invol {N : ℕ} (q : Fin N) (G : Matrix Bool Bool ℂ)
    (hGh : Gᴴ = G) (hG2 : G * G = 1) :
    (embedSingleQubit q G)ᴴ = embedSingleQubit q G ∧
    embedSingleQubit q G * embedSingleQubit q G = 1 := by
  refine ⟨?_, ?_⟩
  · rw [embedSingleQubit_conjTranspose, hGh]
  · rw [embedSingleQubit_mul, hG2, embedSingleQubit_one]

/-- Embedded `|11⟩⟨11|` projector on `(c, t)` is Hermitian and idempotent on `QubitReg N`. -/
theorem embedProj11_isProj {N : ℕ} (c t : Fin N) :
    (embedProj11 c t)ᴴ = embedProj11 c t ∧
    embedProj11 c t * embedProj11 c t = embedProj11 c t := by
  constructor
  · ext x y
    simp only [Matrix.conjTranspose_apply, embedProj11, Matrix.of_apply]
    by_cases h : x = y ∧ x c = true ∧ x t = true
    · rcases h with ⟨rfl, hc, ht⟩; simp [hc, ht]
    · have h' : ¬ (y = x ∧ y c = true ∧ y t = true) := by
        rintro ⟨rfl, hc, ht⟩; exact h ⟨rfl, hc, ht⟩
      simp [h, h']
  · ext x y
    simp only [Matrix.mul_apply, embedProj11, Matrix.of_apply]
    have hterm : ∀ z : QubitReg N,
        (if x = z ∧ x c = true ∧ x t = true then (1 : ℂ) else 0) *
        (if z = y ∧ z c = true ∧ z t = true then 1 else 0) =
        if z = x then (if x = y ∧ x c = true ∧ x t = true then 1 else 0) else 0 := by
      intro z
      by_cases hzx : z = x
      · subst hzx
        by_cases h : z = y ∧ z c = true ∧ z t = true
        · rcases h with ⟨rfl, hc, ht⟩; simp [hc, ht]
        · simp [h]
      · have hxz : ¬ (x = z ∧ x c = true ∧ x t = true) := fun h => hzx h.1.symm
        simp [hzx, hxz]
    simp_rw [hterm]
    simp

/-- Helper: product of unitary matrices is unitary (`Uᴴ U = 1 ∧ U Uᴴ = 1`). -/
private lemma unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) :
    (A * B)ᴴ * (A * B) = 1 ∧ (A * B) * (A * B)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA.1,
      Matrix.one_mul, hB.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ Aᴴ, hB.2,
      Matrix.one_mul, hA.2]

/-- Exact unitarity and diagonal action of embedded `CP_{c,t}(θ)` on `QubitReg N`. -/
theorem embedCP_unitary_and_apply {N : ℕ} (c t : Fin N) (θ : ℝ) :
    ((embedCP c t θ)ᴴ * embedCP c t θ = 1 ∧ embedCP c t θ * (embedCP c t θ)ᴴ = 1) ∧
    (∀ x y : QubitReg N,
      embedCP c t θ x y =
        if x = y then (if x c = true ∧ x t = true then Complex.exp ((θ : ℂ) * Complex.I) else 1)
        else 0) := by
  have hP := embedProj11_isProj c t
  have hU := (eq16_to_eq19_cp_projector_parameter_shift
    (embedProj11 c t) 1 1 0 0 hP.1 hP.2 (fun _ => false) θ 0).2.2.1
  refine ⟨hU, ?_⟩
  intro x y
  simp only [embedCP, projPhaseGate, embedProj11, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    by_cases hct : x c = true ∧ x t = true <;> simp [hct]
  · simp [hxy]

/-- Exact unitarity of embedded `R_x^{(q)}(θ)` and `R_z^{(q)}(θ)` on `QubitReg N`. -/
theorem embedRx_embedRz_unitary {N : ℕ} (q : Fin N) (θ : ℝ) :
    ((embedRx q θ)ᴴ * embedRx q θ = 1 ∧ embedRx q θ * (embedRx q θ)ᴴ = 1) ∧
    ((embedRz q θ)ᴴ * embedRz q θ = 1 ∧ embedRz q θ * (embedRz q θ)ᴴ = 1) := by
  have hx := embedSingleQubit_herm_invol q pauliXBool pauliXBool_herm pauliXBool_sq
  have hz := embedSingleQubit_herm_invol q pauliZBool pauliZBool_herm pauliZBool_sq
  exact ⟨(eq20_rotation_parameter_shift (embedSingleQubit q pauliXBool) 1 1 0
      hx.1 hx.2 (fun _ => false) θ 0).2.2.2.1,
    (eq20_rotation_parameter_shift (embedSingleQubit q pauliZBool) 1 1 0
      hz.1 hz.2 (fun _ => false) θ 0).2.2.2.1⟩

/-! ## Section 2: General `N`-Qubit Layer (Eqs. (3) & (6)) and `L`-Layer Generator -/

/-- Cyclic ring successor `(i mod N) + 1` in 0-indexed `Fin N`: `(i + 1) mod N` (Eq. (6), p. 5). -/
def cycNext {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩

/-- Every cyclic edge `(i, cycNext i)` connects two distinct qubits when `N ≥ 2`. -/
theorem cycNext_ne {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : cycNext hN i ≠ i := by
  intro h
  have hval : (i.1 + 1) % N = i.1 := congrArg Fin.val h
  by_cases hlt : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hmod : (i.1 + 1) % N = 0 := by rw [show i.1 + 1 = N by omega, Nat.mod_self]
    rw [hmod] at hval; omega

/-- Single-qubit rotation block `Rz_i(θ_3) Rx_i(θ_2) Rz_i(θ_1)` on wire `i` (Eq. (3), p. 5). -/
noncomputable def singleQubitBlock {N : ℕ} (i : Fin N) (θ1 θ2 θ3 : ℝ) :
    Matrix (QubitReg N) (QubitReg N) ℂ :=
  embedRz i θ3 * embedRx i θ2 * embedRz i θ1

/-- Full Eq. (3) single-qubit rotation layer `∏_{i=0}^{N-1} Rz_i(θ3 i) Rx_i(θ2 i) Rz_i(θ1 i)`. -/
noncomputable def singleQubitLayer {N : ℕ} (θ1 θ2 θ3 : Fin N → ℝ) :
    Matrix (QubitReg N) (QubitReg N) ℂ :=
  (List.finRange N).foldl (fun acc i => singleQubitBlock i (θ1 i) (θ2 i) (θ3 i) * acc) 1

/-- Single cyclic entangling block `Rx_{(i+1) mod N}(θ_5) CP_{i, (i+1) mod N}(θ_4)` (Eq. (6), p. 5). -/
noncomputable def cyclicEntanglerBlock {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (θ4 θ5 : ℝ) :
    Matrix (QubitReg N) (QubitReg N) ℂ :=
  embedRx (cycNext hN i) θ5 * embedCP i (cycNext hN i) θ4

/-- Full Eq. (6) cyclic ring entangling layer
`∏_{i=0}^{N-1} Rx_{(i+1) mod N}(θ5 i) CP_{i, (i+1) mod N}(θ4 i)` on `N ≥ 2` qubits. -/
noncomputable def cyclicEntanglerLayer {N : ℕ} (hN : 2 ≤ N) (θ4 θ5 : Fin N → ℝ) :
    Matrix (QubitReg N) (QubitReg N) ℂ :=
  (List.finRange N).foldl (fun acc i => cyclicEntanglerBlock hN i (θ4 i) (θ5 i) * acc) 1

/-- One complete general-generator layer (Fig. 3, Eqs. (3) & (6)): `5 N` parameters per layer. -/
noncomputable def generalLayer {N : ℕ} (hN : 2 ≤ N) (θ1 θ2 θ3 θ4 θ5 : Fin N → ℝ) :
    Matrix (QubitReg N) (QubitReg N) ℂ :=
  cyclicEntanglerLayer hN θ4 θ5 * singleQubitLayer θ1 θ2 θ3

/-- Complete `L`-layer `N`-qubit general quantum generator circuit (`5 N L` parameters). -/
noncomputable def generalGeneratorCircuit {N L : ℕ} (hN : 2 ≤ N)
    (θ1 θ2 θ3 θ4 θ5 : Fin L → Fin N → ℝ) : Matrix (QubitReg N) (QubitReg N) ℂ :=
  (List.finRange L).foldl
    (fun acc l => generalLayer hN (θ1 l) (θ2 l) (θ3 l) (θ4 l) (θ5 l) * acc) 1

private lemma foldl_mul_unitary {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ xs, (f a)ᴴ * f a = 1 ∧ f a * (f a)ᴴ = 1)
    (acc : Matrix ι ι ℂ) (hacc : accᴴ * acc = 1 ∧ acc * accᴴ = 1) :
    (xs.foldl (fun m a => f a * m) acc)ᴴ * (xs.foldl (fun m a => f a * m) acc) = 1 ∧
    (xs.foldl (fun m a => f a * m) acc) * (xs.foldl (fun m a => f a * m) acc)ᴴ = 1 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) (f a * acc)
      (unitary_mul (hf a List.mem_cons_self) hacc)

/-- **Theorem (Eqs. (3) & (6) `N`-Qubit Cyclic Ring Generator Unitarity & Parameter-Shift)**:
For every `N ≥ 2` and `L : ℕ`:
1. The Eq. (3) single-qubit rotation layer, Eq. (6) cyclic ring entangler, complete layer
   `generalLayer`, and `L`-layer generator `generalGeneratorCircuit` are all exact `2^N × 2^N`
   unitaries on `QubitReg N`;
2. Every cyclic entangling edge `(i, cycNext hN i)` acts on distinct qubits (`cycNext hN i ≠ i`);
3. Any `CP_{i, cycNext hN i}(θ)` or `R_x^{(q)}(θ)` / `R_z^{(q)}(θ)` gate embedded at any
   position between surrounding `N`-qubit subcircuits `U_L, U_R` satisfies the exact analytic
   parameter-shift derivative Eqs. (19)–(20) on `QubitReg N`. -/
theorem eq3_eq6_cyclic_generator_unitary_and_param_shift {N L : ℕ} (hN : 2 ≤ N)
    (θ1 θ2 θ3 θ4 θ5 : Fin L → Fin N → ℝ) :
    (∀ l : Fin L,
      let R := singleQubitLayer (θ1 l) (θ2 l) (θ3 l)
      let E := cyclicEntanglerLayer hN (θ4 l) (θ5 l)
      (Rᴴ * R = 1 ∧ R * Rᴴ = 1) ∧ (Eᴴ * E = 1 ∧ E * Eᴴ = 1)) ∧
    ((generalGeneratorCircuit hN θ1 θ2 θ3 θ4 θ5)ᴴ * generalGeneratorCircuit hN θ1 θ2 θ3 θ4 θ5 = 1 ∧
      generalGeneratorCircuit hN θ1 θ2 θ3 θ4 θ5 * (generalGeneratorCircuit hN θ1 θ2 θ3 θ4 θ5)ᴴ = 1) ∧
    (∀ i : Fin N, cycNext hN i ≠ i) ∧
    (∀ (U_L U_R ρ₀ : Matrix (QubitReg N) (QubitReg N) ℂ) (x : QubitReg N) (i : Fin N) (θ : ℝ),
      HasDerivAt (fun t => circuitProb U_L U_R ρ₀ (embedCP i (cycNext hN i)) t x)
        ((1 / 2 : ℝ) *
          (circuitProb U_L U_R ρ₀ (embedCP i (cycNext hN i)) (θ + Real.pi / 2) x -
           circuitProb U_L U_R ρ₀ (embedCP i (cycNext hN i)) (θ - Real.pi / 2) x)) θ ∧
      HasDerivAt (fun t => circuitProb U_L U_R ρ₀ (embedRx i) t x)
        ((1 / 2 : ℝ) *
          (circuitProb U_L U_R ρ₀ (embedRx i) (θ + Real.pi / 2) x -
           circuitProb U_L U_R ρ₀ (embedRx i) (θ - Real.pi / 2) x)) θ ∧
      HasDerivAt (fun t => circuitProb U_L U_R ρ₀ (embedRz i) t x)
        ((1 / 2 : ℝ) *
          (circuitProb U_L U_R ρ₀ (embedRz i) (θ + Real.pi / 2) x -
           circuitProb U_L U_R ρ₀ (embedRz i) (θ - Real.pi / 2) x)) θ) := by
  have hone : (1 : Matrix (QubitReg N) (QubitReg N) ℂ)ᴴ * 1 = 1 ∧
      (1 : Matrix (QubitReg N) (QubitReg N) ℂ) * 1ᴴ = 1 := by simp
  have hlayer : ∀ l : Fin L,
      let R := singleQubitLayer (θ1 l) (θ2 l) (θ3 l)
      let E := cyclicEntanglerLayer hN (θ4 l) (θ5 l)
      (Rᴴ * R = 1 ∧ R * Rᴴ = 1) ∧ (Eᴴ * E = 1 ∧ E * Eᴴ = 1) := by
    intro l
    constructor
    · exact foldl_mul_unitary (List.finRange N)
        (fun i => singleQubitBlock i (θ1 l i) (θ2 l i) (θ3 l i))
        (fun i _ => unitary_mul (unitary_mul (embedRx_embedRz_unitary i (θ3 l i)).2
          (embedRx_embedRz_unitary i (θ2 l i)).1) (embedRx_embedRz_unitary i (θ1 l i)).2)
        1 hone
    · exact foldl_mul_unitary (List.finRange N)
        (fun i => cyclicEntanglerBlock hN i (θ4 l i) (θ5 l i))
        (fun i _ => unitary_mul (embedRx_embedRz_unitary (cycNext hN i) (θ5 l i)).1
          (embedCP_unitary_and_apply i (cycNext hN i) (θ4 l i)).1)
        1 hone
  refine ⟨hlayer, ?_, cycNext_ne hN, ?_⟩
  · exact foldl_mul_unitary (List.finRange L)
      (fun l => generalLayer hN (θ1 l) (θ2 l) (θ3 l) (θ4 l) (θ5 l))
      (fun l _ => unitary_mul (hlayer l).2 (hlayer l).1) 1 hone
  · intro U_L U_R ρ₀ x i θ
    have hP := embedProj11_isProj i (cycNext hN i)
    have hX := embedSingleQubit_herm_invol i pauliXBool pauliXBool_herm pauliXBool_sq
    have hZ := embedSingleQubit_herm_invol i pauliZBool pauliZBool_herm pauliZBool_sq
    refine ⟨?_, ?_, ?_⟩
    · exact (eq16_to_eq19_cp_projector_parameter_shift
        (embedProj11 i (cycNext hN i)) U_L U_R ρ₀ 0 hP.1 hP.2 x θ 0).2.2.2.2.2
    · exact (eq20_rotation_parameter_shift
        (embedSingleQubit i pauliXBool) U_L U_R ρ₀ hX.1 hX.2 x θ 0).2.2.2.2.2
    · exact (eq20_rotation_parameter_shift
        (embedSingleQubit i pauliZBool) U_L U_R ρ₀ hZ.1 hZ.2 x θ 0).2.2.2.2.2

/-! ## Section 3: MPS Mid-Circuit Measurement & Classical-`X` Qubit-Reset Equivalence (Figs. 4–5) -/

/-- Classically-controlled `X^b ⊗ I_β` reset operator acting on a `(Bool × β)` state vector:
if measured outcome `b = false`, acts as identity; if `b = true`, flips the top qubit via `X`. -/
def classicalXReset {β : Type*} (b : Bool) (ψ : Bool × β → ℂ) : Bool × β → ℂ :=
  fun p => ψ (xor p.1 b, p.2)

/-- Post-measurement projective collapse `(|b⟩⟨b| ⊗ I_β) |ψ⟩` on the top qubit. -/
def topProject {β : Type*} (b : Bool) (ψ : Bool × β → ℂ) : Bool × β → ℂ :=
  fun p => if p.1 = b then ψ p else 0

/-- Embed `|0⟩ ⊗ |φ⟩` (top qubit freshly initialized/reset to `|0⟩`, virtual register `|φ⟩`). -/
def ket0Tensor {β : Type*} (φ : β → ℂ) : Bool × β → ℂ :=
  fun p => if p.1 = false then φ p.2 else 0

/-- Single-step mid-circuit measurement of `b` followed by classical-`X` reset (Fig. 5, p. 6):
for EVERY `(V + 1)`-qubit state `ψ` and classical outcome `b ∈ {0, 1}`, applying `(|b⟩⟨b| ⊗ I_V)`
then `X^b ⊗ I_V` deterministically resets the top qubit to `|0⟩` and leaves the exact
unnormalized virtual-register branch `v ↦ ψ (b, v)`. -/
theorem fig5_midCircuitReset_eq_ket0_tensor {β : Type*} (b : Bool) (ψ : Bool × β → ℂ) :
    classicalXReset b (topProject b ψ) = ket0Tensor (fun v => ψ (b, v)) := by
  funext ⟨q, v⟩
  cases b <;> cases q <;> simp [classicalXReset, topProject, ket0Tensor]

/-- One MPS node contraction step with unitary `U` on `(Bool × β)`: inputs `|0⟩ ⊗ |φ⟩`, applies `U`,
and extracts the unnormalized virtual-register state conditioned on top-qubit outcome `b`. -/
def mpsBranchStep {β : Type*} [Fintype β]
    (U : Matrix (Bool × β) (Bool × β) ℂ) (b : Bool) (φ : β → ℂ) : β → ℂ :=
  fun v => (U.mulVec (ket0Tensor φ)) (b, v)

/-- Unnormalized virtual-register branch of the **recycled `(V + 1)`-qubit MPS circuit (Fig. 5)**:
after `N` sequential steps of `U_k`, mid-circuit measurement `x_k`, and classical-`X` reset back
to `|0⟩`, starting from `|φ₀⟩` on the virtual register `β`. -/
def mpsRecycledBranch {β : Type*} [Fintype β] :
    ∀ {N : ℕ}, (Fin N → Matrix (Bool × β) (Bool × β) ℂ) → (β → ℂ) → (Fin N → Bool) → (β → ℂ)
  | 0, _, φ₀, _ => φ₀
  | _ + 1, U, φ₀, x =>
    let ψ_step := U 0 *ᵥ ket0Tensor φ₀
    let ψ_reset := classicalXReset (x 0) (topProject (x 0) ψ_step)
    mpsRecycledBranch (fun k => U k.succ) (fun v => ψ_reset (false, v)) (fun k => x k.succ)

/-- Output probability distribution of the **recycled `(V + 1)`-qubit MPS circuit (Fig. 5)**:
`P_recycled(x) = ∑_{v : β} ‖mpsRecycledBranch U φ₀ x v‖²`. -/
noncomputable def mpsRecycledProb {β : Type*} [Fintype β] {N : ℕ}
    (U : Fin N → Matrix (Bool × β) (Bool × β) ℂ) (φ₀ : β → ℂ) (x : Fin N → Bool) : ℝ :=
  ∑ v : β, ‖mpsRecycledBranch U φ₀ x v‖ ^ 2

/-- Action of node unitary `U` on qubit `k : Fin N` and virtual register `β` inside the
**unrolled `(N + V)`-qubit Hilbert space `(Fin N → Bool) × β` (Fig. 4)**. -/
def embedMPSNode {N : ℕ} {β : Type*} [Fintype β]
    (k : Fin N) (U : Matrix (Bool × β) (Bool × β) ℂ)
    (Ψ : (Fin N → Bool) × β → ℂ) : (Fin N → Bool) × β → ℂ :=
  fun ⟨x, v⟩ => ∑ b : Bool, ∑ w : β, U (x k, v) (b, w) * Ψ (Function.update x k b, w)

/-- Full `(N + V)`-qubit state vector of the **unrolled MPS circuit (Fig. 4)**:
initializes all `N` output qubits to `|0⟩^{⊗ N}` and virtual register to `|φ₀⟩`, then applies
node unitaries `U_0, …, U_{N-1}` sequentially on `(qubit k, virtual register)`. -/
def mpsUnrolledState {β : Type*} [Fintype β] {N : ℕ}
    (U : Fin N → Matrix (Bool × β) (Bool × β) ℂ) (φ₀ : β → ℂ) :
    (Fin N → Bool) × β → ℂ :=
  (List.finRange N).foldl (fun Ψ k => embedMPSNode k (U k) Ψ)
    (fun p => if p.1 = fun _ => false then φ₀ p.2 else 0)

/-- Output probability distribution of the **unrolled `(N + V)`-qubit MPS circuit (Fig. 4)**
measured jointly at the end: `P_unrolled(x) = ∑_{v : β} ‖mpsUnrolledState U φ₀ (x, v)‖²`. -/
noncomputable def mpsUnrolledProb {β : Type*} [Fintype β] {N : ℕ}
    (U : Fin N → Matrix (Bool × β) (Bool × β) ℂ) (φ₀ : β → ℂ) (x : Fin N → Bool) : ℝ :=
  ∑ v : β, ‖mpsUnrolledState U φ₀ (x, v)‖ ^ 2

private lemma mpsRecycledBranch_succ {β : Type*} [Fintype β] {N : ℕ}
    (U : Fin (N + 1) → Matrix (Bool × β) (Bool × β) ℂ) (φ₀ : β → ℂ) (x : Fin (N + 1) → Bool) :
    mpsRecycledBranch U φ₀ x =
      mpsRecycledBranch (fun k => U k.succ) (mpsBranchStep (U 0) (x 0) φ₀) (fun k => x k.succ) := by
  dsimp only [mpsRecycledBranch]
  rw [fig5_midCircuitReset_eq_ket0_tensor]
  rfl

private lemma mpsBranchStep_eq_sum {β : Type*} [Fintype β]
    (U : Matrix (Bool × β) (Bool × β) ℂ) (b : Bool) (φ : β → ℂ) (v : β) :
    mpsBranchStep U b φ v = ∑ w : β, U (b, v) (false, w) * φ w := by
  simp [mpsBranchStep, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ket0Tensor]

/-- Prefix invariant: after applying nodes `0, …, m - 1` of the unrolled `(N + V)`-qubit circuit,
any basis state `(x, v)` has amplitude `0` unless all unvisited qubits `j ≥ m` are still `false`,
in which case its amplitude equals the recycled branch over the first `m` nodes. -/
private lemma mpsUnrolled_prefix_eq {β : Type*} [Fintype β] {N : ℕ}
    (U : Fin N → Matrix (Bool × β) (Bool × β) ℂ) (φ₀ : β → ℂ) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : Fin N → Bool) (v : β),
      ((List.finRange m).foldl
        (fun Ψ (j : Fin m) => embedMPSNode ⟨j.1, by omega⟩ (U ⟨j.1, by omega⟩) Ψ)
        (fun p => if p.1 = fun _ => false then φ₀ p.2 else 0)) (x, v) =
      if ∀ j : Fin N, m ≤ j.1 → x j = false then
        mpsRecycledBranch (fun j : Fin m => U ⟨j.1, by omega⟩) φ₀ (fun j : Fin m => x ⟨j.1, by omega⟩) v
      else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ x v
    simp only [List.finRange_zero, List.foldl_nil, mpsRecycledBranch]
    have hiff : (x = fun _ => false) ↔ (∀ j : Fin N, 0 ≤ j.1 → x j = false) := by
      constructor
      · intro hx j _; simp [hx]
      · intro h; ext j; exact h j (Nat.zero_le _)
    by_cases hx : x = fun _ => false
    · simp [hx]
    · have hne : ¬ ∀ j : Fin N, 0 ≤ j.1 → x j = false := mt hiff.mpr hx
      simp only [eq_false hx, eq_false hne, ite_false]
  | succ m ih =>
    intro hm x v
    have hm' : m ≤ N := by omega
    have hrange : List.finRange (m + 1) =
        (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.length_finRange] at hi1
        rw [List.getElem_finRange]
        by_cases hilt : i < m
        · rw [List.getElem_append_left (by simp [hilt]), List.getElem_map, List.getElem_finRange]
          rfl
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]
          simp [Fin.last]
    rw [hrange, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
    dsimp only [embedMPSNode, Fin.last]
    have hcast_fold :
        (List.finRange m).foldl
          (fun Ψ (j : Fin m) =>
            embedMPSNode ⟨(Fin.castSucc j).1, Nat.lt_of_lt_of_le j.isLt hm'⟩
              (U ⟨(Fin.castSucc j).1, Nat.lt_of_lt_of_le j.isLt hm'⟩) Ψ)
          (fun p => if p.1 = fun _ => false then φ₀ p.2 else 0) =
        (List.finRange m).foldl
          (fun Ψ (j : Fin m) => embedMPSNode ⟨j.1, Nat.lt_of_lt_of_le j.isLt hm'⟩
            (U ⟨j.1, Nat.lt_of_lt_of_le j.isLt hm'⟩) Ψ)
          (fun p => if p.1 = fun _ => false then φ₀ p.2 else 0) := rfl
    rw [hcast_fold]
    have hrewrite :
        ∑ b : Bool, ∑ w : β, U ⟨m, by omega⟩ (x ⟨m, by omega⟩, v) (b, w) *
          ((List.finRange m).foldl
            (fun Ψ (j : Fin m) => embedMPSNode ⟨j.1, by omega⟩ (U ⟨j.1, by omega⟩) Ψ)
            (fun p => if p.1 = fun _ => false then φ₀ p.2 else 0))
            (Function.update x ⟨m, by omega⟩ b, w) =
        ∑ b : Bool, ∑ w : β, U ⟨m, by omega⟩ (x ⟨m, by omega⟩, v) (b, w) *
          (if ∀ j : Fin N, m ≤ j.1 → Function.update x ⟨m, by omega⟩ b j = false then
            mpsRecycledBranch (fun j : Fin m => U ⟨j.1, by omega⟩) φ₀
              (fun j : Fin m => Function.update x ⟨m, by omega⟩ b ⟨j.1, by omega⟩) w
          else 0) := by
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro w _
      rw [ih hm' (Function.update x ⟨m, by omega⟩ b) w]
    rw [hrewrite]
    rw [Fintype.sum_bool]
    have htrue_false : ¬ ∀ j : Fin N, m ≤ j.1 → Function.update x ⟨m, by omega⟩ true j = false := by
      intro h
      have hm_eq := h ⟨m, by omega⟩ le_rfl
      simp at hm_eq
    have htrue_zero :
        ∑ w : β, U ⟨m, by omega⟩ (x ⟨m, by omega⟩, v) (true, w) *
          (if ∀ j : Fin N, m ≤ j.1 → Function.update x ⟨m, by omega⟩ true j = false then
            mpsRecycledBranch (fun j : Fin m => U ⟨j.1, by omega⟩) φ₀
              (fun j : Fin m => Function.update x ⟨m, by omega⟩ true ⟨j.1, by omega⟩) w
          else 0) = 0 := by
      apply Finset.sum_eq_zero; intro w _
      simp only [eq_false htrue_false, ite_false, mul_zero]
    rw [htrue_zero, zero_add]
    have hcond_iff :
        (∀ j : Fin N, m ≤ j.1 → Function.update x ⟨m, by omega⟩ false j = false) ↔
        (∀ j : Fin N, m + 1 ≤ j.1 → x j = false) := by
      constructor
      · intro h j hj
        have hne : j ≠ ⟨m, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        have := h j (by omega)
        simpa [Function.update, hne] using this
      · intro h j hj
        by_cases heq : j = ⟨m, by omega⟩
        · rw [heq]; simp
        · have hne : j.1 ≠ m := fun h' => heq (Fin.ext h')
          simp [Function.update, heq, h j (by omega)]
    by_cases htail : ∀ j : Fin N, m + 1 ≤ j.1 → x j = false
    · simp only [eq_true htail, ite_true]
      have hcond : ∀ j : Fin N, m ≤ j.1 → Function.update x ⟨m, by omega⟩ false j = false :=
        hcond_iff.mpr htail
      have hupd_lt : (fun j : Fin m => Function.update x ⟨m, by omega⟩ false ⟨j.1, by omega⟩) =
          (fun j : Fin m => x ⟨j.1, by omega⟩) := by
        funext j
        have hne : (⟨j.1, by omega⟩ : Fin N) ≠ ⟨m, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [Function.update, hne]
      have hbody : ∀ w : β,
          U ⟨m, by omega⟩ (x ⟨m, by omega⟩, v) (false, w) *
            (if ∀ j : Fin N, m ≤ j.1 → Function.update x ⟨m, by omega⟩ false j = false then
              mpsRecycledBranch (fun j : Fin m => U ⟨j.1, by omega⟩) φ₀
                (fun j : Fin m => Function.update x ⟨m, by omega⟩ false ⟨j.1, by omega⟩) w
            else 0) =
          U ⟨m, by omega⟩ (x ⟨m, by omega⟩, v) (false, w) *
            mpsRecycledBranch (fun j : Fin m => U ⟨j.1, by omega⟩) φ₀
              (fun j : Fin m => x ⟨j.1, by omega⟩) w := by
        intro w
        simp only [eq_true hcond, ite_true, hupd_lt]
      simp_rw [hbody]
      have hlast : ∀ (k : ℕ) (V : Fin (k + 1) → Matrix (Bool × β) (Bool × β) ℂ)
          (ψ₀ : β → ℂ) (y : Fin (k + 1) → Bool) (u : β),
          ∑ w : β, V (Fin.last k) (y (Fin.last k), u) (false, w) *
            mpsRecycledBranch (fun j : Fin k => V j.castSucc) ψ₀ (fun j : Fin k => y j.castSucc) w =
          mpsRecycledBranch V ψ₀ y u := by
        intro k
        induction k with
        | zero =>
          intro V ψ₀ y u
          rw [mpsRecycledBranch_succ]
          simp only [mpsRecycledBranch, mpsBranchStep_eq_sum]
          rfl
        | succ k ihk =>
          intro V ψ₀ y u
          rw [mpsRecycledBranch_succ (N := k + 1) V ψ₀ y]
          have hstep :
              mpsRecycledBranch (fun j : Fin (k + 1) => V j.castSucc) ψ₀
                (fun j : Fin (k + 1) => y j.castSucc) =
              mpsRecycledBranch (fun j : Fin k => V j.succ.castSucc)
                (mpsBranchStep (V 0) (y 0) ψ₀) (fun j : Fin k => y j.succ.castSucc) := by
            rw [mpsRecycledBranch_succ]
            rfl
          rw [hstep]
          exact ihk (fun j => V j.succ) (mpsBranchStep (V 0) (y 0) ψ₀) (fun j => y j.succ) u
      exact hlast m (fun j : Fin (m + 1) => U ⟨j.1, by omega⟩) φ₀
        (fun j : Fin (m + 1) => x ⟨j.1, by omega⟩) v
    · simp only [eq_false htail, ite_false]
      apply Finset.sum_eq_zero; intro w _
      simp only [eq_false (mt hcond_iff.mp htail), ite_false, mul_zero]

/-- Single-step norm conservation for a unitary node `U` acting on `|0⟩ ⊗ |φ⟩`. -/
private lemma mpsBranchStep_norm_sum {β : Type*} [Fintype β] [DecidableEq β]
    (U : Matrix (Bool × β) (Bool × β) ℂ) (hU : Uᴴ * U = 1) (φ : β → ℂ) :
    ∑ b : Bool, ∑ v : β, ‖mpsBranchStep U b φ v‖ ^ 2 = ∑ w : β, ‖φ w‖ ^ 2 := by
  have hnormC : ∀ (ψ : Bool × β → ℂ),
      ((∑ p : Bool × β, ‖(U *ᵥ ψ) p‖ ^ 2 : ℝ) : ℂ) = ((∑ p : Bool × β, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [hsq]
    change dotProduct (star (U *ᵥ ψ)) (U *ᵥ ψ) = dotProduct (star ψ) ψ
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hreal := Complex.ofReal_injective (hnormC (ket0Tensor φ))
  have hlhs : ∑ p : Bool × β, ‖(U *ᵥ ket0Tensor φ) p‖ ^ 2 =
      ∑ b : Bool, ∑ v : β, ‖mpsBranchStep U b φ v‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  have hrhs : ∑ p : Bool × β, ‖ket0Tensor φ p‖ ^ 2 = ∑ w : β, ‖φ w‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [ket0Tensor]
  rw [← hlhs, ← hrhs]
  exact hreal

/-- **Theorem (Figs. 4–5 Exact MPS Mid-Circuit Measurement & Classical-`X` Qubit-Reset Equivalence)**:
For EVERY number of output nodes `N`, finite virtual-qubit basis `β`, normalized initial virtual
state `φ₀` (`∑_w ‖φ₀ w‖² = 1`), and sequence of `N` unitary node circuits
`U : Fin N → Matrix (Bool × β) (Bool × β) ℂ`:
1. The recycled `(V + 1)`-qubit MPS circuit with mid-circuit measurement and classical-`X` reset
   (Fig. 5) produces the **exact same** `N`-bit output probability distribution as the unrolled
   `(N + V)`-qubit MPS circuit with deferred joint measurement (Fig. 4):
   `∀ x : Fin N → Bool, mpsRecycledProb U φ₀ x = mpsUnrolledProb U φ₀ x`;
2. Both distributions are properly normalized (`∑ x : Fin N → Bool, mpsRecycledProb U φ₀ x = 1`),
   proving qubit recycling reduces physical qubit count from `N + V` to `V + 1` with zero change
   in sampled distribution. -/
theorem fig4_fig5_mps_reset_equivalence {β : Type*} [Fintype β] [DecidableEq β] {N : ℕ}
    (U : Fin N → Matrix (Bool × β) (Bool × β) ℂ)
    (hU : ∀ k : Fin N, (U k)ᴴ * U k = 1)
    (φ₀ : β → ℂ) (hφ₀ : ∑ w : β, ‖φ₀ w‖ ^ 2 = 1) :
    (∀ x : Fin N → Bool, mpsRecycledProb U φ₀ x = mpsUnrolledProb U φ₀ x) ∧
    (∑ x : Fin N → Bool, mpsRecycledProb U φ₀ x = 1) := by
  have hbranch_eq : ∀ x : Fin N → Bool, ∀ v : β,
      mpsUnrolledState U φ₀ (x, v) = mpsRecycledBranch U φ₀ x v := by
    intro x v
    have h := mpsUnrolled_prefix_eq U φ₀ N le_rfl x v
    have hvac : ∀ j : Fin N, N ≤ j.1 → x j = false := fun j hj => absurd hj (by omega)
    simp only [eq_true hvac, ite_true] at h
    exact h
  have hprob_eq : ∀ x : Fin N → Bool, mpsRecycledProb U φ₀ x = mpsUnrolledProb U φ₀ x := by
    intro x
    unfold mpsRecycledProb mpsUnrolledProb
    apply Finset.sum_congr rfl; intro v _
    rw [hbranch_eq x v]
  have hnorm : ∀ (k : ℕ) (V : Fin k → Matrix (Bool × β) (Bool × β) ℂ),
      (∀ j, (V j)ᴴ * V j = 1) → ∀ (ψ : β → ℂ),
      ∑ x : Fin k → Bool, mpsRecycledProb V ψ x = ∑ w : β, ‖ψ w‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro V _ ψ
      simp [mpsRecycledProb, mpsRecycledBranch]
    | succ k ih =>
      intro V hV ψ
      let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
        { toFun := fun x => (x 0, fun j => x j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by
            ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨b, y⟩ => by
            ext <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hstep : ∀ b : Bool, ∀ y : Fin k → Bool,
          mpsRecycledProb V ψ (e.symm (b, y)) =
            mpsRecycledProb (fun j => V j.succ) (mpsBranchStep (V 0) b ψ) y := by
        intro b y
        unfold mpsRecycledProb
        apply Finset.sum_congr rfl; intro v _
        rw [mpsRecycledBranch_succ]
        have h0 : e.symm (b, y) 0 = b := by simp [e]
        have hs : (fun j : Fin k => e.symm (b, y) j.succ) = y := by ext j; simp [e]
        rw [h0, hs]
      simp_rw [hstep, ih (fun j => V j.succ) (fun j => hV j.succ)]
      exact mpsBranchStep_norm_sum (V 0) (hV 0) ψ
  exact ⟨hprob_eq, by rw [hnorm N U hU φ₀, hφ₀]⟩

end QatlibQuantumMachineLearning.Papers.DiscreteQGAN20
