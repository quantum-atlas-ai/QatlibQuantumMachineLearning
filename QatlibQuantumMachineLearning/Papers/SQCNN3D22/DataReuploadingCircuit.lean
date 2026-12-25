module

public import QatlibQuantumMachineLearning.Papers.SQCNN3D22.Scalable3DQCNN
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# 3D Scalable QCNN (`SQCNN3D22`): Full `q`-Qubit Multi-Layer 3D Data-Reuploading PQC &
# Multi-Filter Resource Accounting (Eq. (1), §§II.B & III.B, Figs. 1–2)

Formalizes the complete multi-layer quantum-circuit semantics and PQC gate/qubit resource accounting
of Sections II.B & III.B, Eq. (1), and Figs. 1–2 of:
* Hankyul Baek, Won Joon Yun, and Joongheon Kim,
  "3D Scalable Quantum Convolutional Neural Networks for Point Cloud Data Processing in
  Classification Applications", arXiv:2210.09728v1 (2022).

Covers:
1. **Full `q`-Qubit Multi-Layer 3D Data-Reuploading Circuit `∏_{l < L} U(θ_l) U(x_l) |0⟩^{⊗ q}` (Eq. 1)**:
   - Explicit `q`-qubit angle-encoding layer `encodeLayer x = ⨂_{i < q} R_y(x_i)`;
   - Explicit `q`-qubit embedded controlled-`U` gate `embedCU c t U` on any distinct wire pair `(c, t)`
     and full `q`-qubit variational entangling layer `variationalLayer` (single-qubit rotations
     composed with cyclic nearest-neighbor controlled-`U` ring for `q ≥ 2`);
   - Exact `2^q × 2^q` unitarity of `reuploadCircuit q L x θ` for ALL `q ≥ 1` and `L ≥ 0`, exact
     normalization `‖|ψ⟩‖² = 1` of the output state on `|0⟩^{⊗ q}`, and exact local Pauli-`Z`
     expectation range `⟨O_k⟩ ∈ [-1, 1]` on EVERY qubit `k : Fin q`.
2. **Exact Multi-Filter PQC Resource Accounting (Eq. 1, §§II.B, III.B, Figs. 1–2)**:
   - For kernel size `κ`, qubit width `q ≥ 1`, and `M` parallel filters at `L = reuploadSteps κ q`:
     - Exact per-filter encoding rotation count `q * L` (`κ^3 ≤ q * L < κ^3 + q`), entangling
       controlled-`U` count `(if 2 ≤ q then q else 0) * L`, and variational rotation count `q * L`;
     - Exact multi-filter total encoding gates `M * q * L` while maintaining constant qubit width
       `q` independent of `M` (formalizing the core §III.B scalability guarantee).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SQCNN3D22

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: `q`-Qubit Angle-Encoding, Embedded `CU`, & Reuploading Circuit (Eq. 1) -/

/-- Single-qubit `R_y(θ)` rotation gate. -/
noncomputable def sqRy (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- `q`-qubit tensor-product layer `⨂_{i < q} U_i` on `Fin q → Fin 2`. -/
def sqTensorLayer {q : ℕ} (U : Fin q → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i : Fin q, U i (x i) (y i)

/-- `q`-qubit angle-encoding layer `U(x_{q·l : q·(l+1)}) = ⨂_{i < q} R_y(x_i)` (Eq. 1). -/
noncomputable def encodeLayer {q : ℕ} (x : Fin q → ℝ) :
    Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  sqTensorLayer fun i => sqRy (x i)

/-- Embed `controlledU U` onto distinct control/target wires `(c, t)` of a `q`-qubit register. -/
def embedCU {q : ℕ} (c t : Fin q) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  Matrix.of fun x y =>
    if (∀ i : Fin q, i ≠ c → i ≠ t → x i = y i) then
      controlledU U (x c, x t) (y c, y t)
    else 0

/-- Nearest-neighbor cyclic `controlledU` entangling ring on `q ≥ 2` qubits (identity for `q ≤ 1`). -/
def entangleRing (q : ℕ) (U : Fin q → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  if hq : 2 ≤ q then
    (List.finRange q).foldr
      (fun i acc =>
        let nxt : Fin q := ⟨(i.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
        embedCU i nxt (U i) * acc)
      1
  else 1

/-- Single variational layer `U(θ_l) = entangleRing * (⨂_i R_y(θ_{l,i}))` on `q` qubits (Eq. 1). -/
noncomputable def variationalLayer (q : ℕ) (θ : Fin q → ℝ) (U : Fin q → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  entangleRing q U * encodeLayer θ

/-- Full `L`-layer 3D data-reuploading circuit `∏_{l < L} (U(θ_l) * U(x_l))` on `q` qubits (Eq. 1). -/
noncomputable def reuploadCircuit (q : ℕ) :
    (L : ℕ) → (Fin L → Fin q → ℝ) → (Fin L → Fin q → ℝ) →
    (Fin L → Fin q → Matrix (Fin 2) (Fin 2) ℂ) →
    Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ
  | 0, _, _, _ => 1
  | L + 1, x, θ, U =>
      variationalLayer q (θ ⟨L, Nat.lt_succ_self L⟩) (U ⟨L, Nat.lt_succ_self L⟩) *
        encodeLayer (x ⟨L, Nat.lt_succ_self L⟩) *
        reuploadCircuit q L (fun l => x l.castSucc) (fun l => θ l.castSucc) (fun l => U l.castSucc)

/-- Local Pauli-`Z` expectation value `⟨ψ | Z_k | ψ⟩` on wire `k : Fin q`. -/
noncomputable def localPauliZExp {q : ℕ} (ψ : (Fin q → Fin 2) → ℂ) (k : Fin q) : ℝ :=
  (∑ b : Fin q → Fin 2, if b k = 0 then ‖ψ b‖ ^ 2 else 0) -
  (∑ b : Fin q → Fin 2, if b k = 1 then ‖ψ b‖ ^ 2 else 0)

/-- Exact PQC gate/resource summary for `M` parallel `q`-qubit filters with kernel size `κ`. -/
structure SQCNNFilterResources where
  qubitsPerFilter : ℕ
  reuploadLayers : ℕ
  encodeGatesPerFilter : ℕ
  varRotGatesPerFilter : ℕ
  cuGatesPerFilter : ℕ
  totalEncodeGates : ℕ

/-- Resource constructor for `M` parallel `q`-qubit filters and kernel size `κ` (Eq. 1 & Fig. 2). -/
def sqcnnResources (κ q M : ℕ) : SQCNNFilterResources :=
  let L := reuploadSteps κ q
  { qubitsPerFilter := q
    reuploadLayers := L
    encodeGatesPerFilter := q * L
    varRotGatesPerFilter := q * L
    cuGatesPerFilter := (if 2 ≤ q then q else 0) * L
    totalEncodeGates := M * (q * L) }

private lemma sqRy_unitary (θ : ℝ) : (sqRy θ)ᴴ * sqRy θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqRy, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  · ring
  · ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one]

private lemma sqTensorLayer_unitary {q : ℕ} (U : Fin q → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1) :
    (sqTensorLayer U)ᴴ * sqTensorLayer U = 1 := by
  ext x y
  simp only [sqTensorLayer, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.of_apply, Matrix.one_apply, map_prod]
  have hterm : ∀ z : Fin q → Fin 2,
      (∏ i : Fin q, starRingEnd ℂ (U i (z i) (x i))) * (∏ i : Fin q, U i (z i) (y i)) =
        ∏ i : Fin q, (starRingEnd ℂ (U i (z i) (x i)) * U i (z i) (y i)) := fun z =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b => starRingEnd ℂ (U i b (x i)) * U i b (y i))]
  have hsingle : ∀ i : Fin q,
      (∑ b : Fin 2, starRingEnd ℂ (U i b (x i)) * U i b (y i)) = if x i = y i then 1 else 0 := by
    intro i
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply] using
      congrFun (congrFun (hU i) (x i)) (y i)
  simp_rw [hsingle]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin q, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma embedCU_unitary {q : ℕ} (c t : Fin q) (hct : c ≠ t)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    (embedCU c t U)ᴴ * embedCU c t U = 1 := by
  have hCU : (controlledU U)ᴴ * controlledU U = 1 :=
    reuploading_cu_unitarity_and_observable_range.2.2.1 U hU
  have hCU_entry : ∀ a b : Fin 2 × Fin 2,
      (∑ p : Fin 2 × Fin 2, starRingEnd ℂ (controlledU U p a) * controlledU U p b) =
        if a = b then 1 else 0 := by
    intro a b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply] using
      congrFun (congrFun hCU a) b
  ext x y
  simp only [embedCU, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hout : ∀ i : Fin q, i ≠ c → i ≠ t → x i = y i
  · let lift : Fin 2 × Fin 2 → (Fin q → Fin 2) := fun p =>
      Function.update (Function.update x c p.1) t p.2
    have hlift_c : ∀ p : Fin 2 × Fin 2, lift p c = p.1 := fun p => by
      simp [lift, Function.update_of_ne hct]
    have hlift_t : ∀ p : Fin 2 × Fin 2, lift p t = p.2 := fun p => by
      simp [lift]
    have hlift_out : ∀ p : Fin 2 × Fin 2, ∀ i : Fin q, i ≠ c → i ≠ t → lift p i = x i :=
      fun p i hic hit => by simp [lift, Function.update_of_ne hit, Function.update_of_ne hic]
    have hsum : (∑ z : Fin q → Fin 2,
        starRingEnd ℂ (if ∀ i, i ≠ c → i ≠ t → z i = x i then controlledU U (z c, z t) (x c, x t) else 0) *
        (if ∀ i, i ≠ c → i ≠ t → z i = y i then controlledU U (z c, z t) (y c, y t) else 0)) =
        ∑ p : Fin 2 × Fin 2, starRingEnd ℂ (controlledU U p (x c, x t)) * controlledU U p (y c, y t) := by
      have hsplit : (∑ z : Fin q → Fin 2,
          starRingEnd ℂ (if ∀ i, i ≠ c → i ≠ t → z i = x i then controlledU U (z c, z t) (x c, x t) else 0) *
          (if ∀ i, i ≠ c → i ≠ t → z i = y i then controlledU U (z c, z t) (y c, y t) else 0)) =
          ∑ z ∈ Finset.univ.filter (fun z : Fin q → Fin 2 => ∀ i, i ≠ c → i ≠ t → z i = x i),
            starRingEnd ℂ (controlledU U (z c, z t) (x c, x t)) *
              controlledU U (z c, z t) (y c, y t) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzx : ∀ i, i ≠ c → i ≠ t → z i = x i
        · have hzy : ∀ i, i ≠ c → i ≠ t → z i = y i := fun i hic hit => (hzx i hic hit).trans (hout i hic hit)
          simp only [eq_true hzx, eq_true hzy, ite_true]
        · simp only [eq_false hzx, ite_false, map_zero, zero_mul]
      rw [hsplit]
      symm
      refine Finset.sum_nbij' lift (fun z => (z c, z t)) ?_ ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_out p⟩
      · intro z _; exact Finset.mem_univ _
      · intro p _; ext <;> simp [hlift_c, hlift_t]
      · intro z hz
        have hzx := (Finset.mem_filter.mp hz).2
        funext i
        by_cases hit : i = t
        · subst hit; simp [lift]
        · by_cases hic : i = c
          · subst hic; simp [lift, hct]
          · simp [lift, hit, hic, (hzx i hic hit).symm]
      · intro p _; rw [hlift_c, hlift_t]
    rw [hsum, hCU_entry (x c, x t) (y c, y t)]
    have hiff : (x c, x t) = (y c, y t) ↔ x = y := by
      constructor
      · intro h
        have hc : x c = y c := congrArg Prod.fst h
        have ht : x t = y t := congrArg Prod.snd h
        funext i
        by_cases hic : i = c
        · subst hic; exact hc
        · by_cases hit : i = t
          · subst hit; exact ht
          · exact hout i hic hit
      · intro h; subst h; rfl
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
    · simp only [hxy, eq_false (mt hiff.mp hxy), ↓reduceIte]
  · have hxy : x ≠ y := fun h => hout (fun i _ _ => congrFun h i)
    simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : ∀ i, i ≠ c → i ≠ t → z i = x i
    · have hzy : ¬(∀ i, i ≠ c → i ≠ t → z i = y i) := fun h =>
        hout (fun i hic hit => (hzx i hic hit).symm.trans (h i hic hit))
      simp only [hzy, ↓reduceIte, mul_zero]
    · simp only [hzx, ↓reduceIte, map_zero, zero_mul]

/-- **Theorem 1 (Full `q`-Qubit Multi-Layer 3D Data-Reuploading PQC Semantics & Multi-Filter
Resource Accounting, Eq. (1), §§II.B & III.B, Figs. 1–2)**:
For EVERY qubit width `q ≥ 1`, layer count `L : ℕ`, data slices `x`, angles `θ`, and `2 × 2`
unitary targets `U`:
(i) The full `L`-layer reuploading circuit `C = reuploadCircuit q L x θ U` is strictly unitary
    (`Cᴴ * C = 1`);
(ii) Applying `C` to `|0⟩^{⊗ q}` produces a normalized quantum state (`∑ b, ‖ψ b‖^2 = 1`) whose
     local Pauli-`Z` expectation value on EVERY wire `k : Fin q` satisfies
     `-1 ≤ localPauliZExp ψ k ∧ localPauliZExp ψ k ≤ 1`;
(iii) **Exact Multi-Filter Resource Accounting (Fig. 1 & Fig. 2)**: for every kernel size `κ`,
      qubit width `q ≥ 1`, and filter count `M`, letting `R = sqcnnResources κ q M`:
      - `R.qubitsPerFilter = q` (independent of `M`);
      - `κ ^ 3 ≤ R.encodeGatesPerFilter ∧ R.encodeGatesPerFilter < κ ^ 3 + q`;
      - `R.totalEncodeGates = M * R.encodeGatesPerFilter`;
      - For Fig. 1 / Fig. 2 (`q = 4`), `R.reuploadLayers = 2, 7, 16`, `R.encodeGatesPerFilter = 8, 28, 64`,
        and `R.cuGatesPerFilter = 8, 28, 64` at `κ = 2, 3, 4` respectively. -/
theorem eq1_reuploading_circuit_and_multifilter_resources :
    (∀ (q L : ℕ) (x θ : Fin L → Fin q → ℝ)
      (U : Fin L → Fin q → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l i, (U l i)ᴴ * U l i = 1) →
      let C := reuploadCircuit q L x θ U
      let ket0 : (Fin q → Fin 2) → ℂ := fun b => if b = (fun _ => 0) then 1 else 0
      let ψ := C *ᵥ ket0
      Cᴴ * C = 1 ∧
      (∑ b : Fin q → Fin 2, ‖ψ b‖ ^ 2) = 1 ∧
      ∀ k : Fin q, (-1 : ℝ) ≤ localPauliZExp ψ k ∧ localPauliZExp ψ k ≤ 1) ∧
    (∀ κ q M : ℕ, 1 ≤ q →
      let R := sqcnnResources κ q M
      R.qubitsPerFilter = q ∧
      κ ^ 3 ≤ R.encodeGatesPerFilter ∧ R.encodeGatesPerFilter < κ ^ 3 + q ∧
      R.totalEncodeGates = M * R.encodeGatesPerFilter) ∧
    ((sqcnnResources 2 4 1).encodeGatesPerFilter = 8 ∧
     (sqcnnResources 3 4 1).encodeGatesPerFilter = 28 ∧
     (sqcnnResources 4 4 1).encodeGatesPerFilter = 64 ∧
     (sqcnnResources 2 4 1).cuGatesPerFilter = 8 ∧
     (sqcnnResources 3 4 1).cuGatesPerFilter = 28 ∧
     (sqcnnResources 4 4 1).cuGatesPerFilter = 64) := by
  have hmul_unit : ∀ {α : Type} [Fintype α] [DecidableEq α] (X Y : Matrix α α ℂ),
      Xᴴ * X = 1 → Yᴴ * Y = 1 → (X * Y)ᴴ * (X * Y) = 1 := by
    intro α _ _ X Y hX hY
    rw [Matrix.conjTranspose_mul]
    calc Yᴴ * Xᴴ * (X * Y) = Yᴴ * (Xᴴ * X) * Y := by simp only [Matrix.mul_assoc]
      _ = Yᴴ * Y := by rw [hX, Matrix.mul_one]
      _ = 1 := hY
  have hring_unit : ∀ (q : ℕ) (U : Fin q → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, (U i)ᴴ * U i = 1) → (entangleRing q U)ᴴ * entangleRing q U = 1 := by
    intro q U hU
    unfold entangleRing
    split_ifs with hq
    · have hfold : ∀ (ls : List (Fin q)),
          (ls.foldr (fun i acc =>
            embedCU i ⟨(i.1 + 1) % q, Nat.mod_lt _ (by omega)⟩ (U i) * acc) 1)ᴴ *
          (ls.foldr (fun i acc =>
            embedCU i ⟨(i.1 + 1) % q, Nat.mod_lt _ (by omega)⟩ (U i) * acc) 1) = 1 := by
        intro ls
        induction ls with
        | nil => simp
        | cons i is ih =>
          simp only [List.foldr_cons]
          have hne : i ≠ ⟨(i.1 + 1) % q, Nat.mod_lt _ (by omega)⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            by_cases hlt : i.1 + 1 < q
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have heq : i.1 + 1 = q := by omega
              rw [heq, Nat.mod_self] at hv; omega
          exact hmul_unit _ _ (embedCU_unitary i _ hne (U i) (hU i)) ih
      exact hfold _
    · simp
  have hcirc_unit : ∀ (q L : ℕ) (x θ : Fin L → Fin q → ℝ)
      (U : Fin L → Fin q → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l i, (U l i)ᴴ * U l i = 1) →
      (reuploadCircuit q L x θ U)ᴴ * reuploadCircuit q L x θ U = 1 := by
    intro q L
    induction L with
    | zero => intro _ _ _ _; simp [reuploadCircuit]
    | succ L ih =>
      intro x θ U hU
      simp only [reuploadCircuit]
      have hvar : (variationalLayer q (θ ⟨L, Nat.lt_succ_self L⟩) (U ⟨L, Nat.lt_succ_self L⟩))ᴴ *
          variationalLayer q (θ ⟨L, Nat.lt_succ_self L⟩) (U ⟨L, Nat.lt_succ_self L⟩) = 1 :=
        hmul_unit _ _ (hring_unit q _ fun i => hU _ i) (sqTensorLayer_unitary _ fun i => sqRy_unitary _)
      have henc : (encodeLayer (x ⟨L, Nat.lt_succ_self L⟩))ᴴ * encodeLayer (x ⟨L, Nat.lt_succ_self L⟩) = 1 :=
        sqTensorLayer_unitary _ fun i => sqRy_unitary _
      have hprev := ih (fun l => x l.castSucc) (fun l => θ l.castSucc) (fun l => U l.castSucc)
        (fun l i => hU l.castSucc i)
      exact hmul_unit _ _ (hmul_unit _ _ hvar henc) hprev
  refine ⟨?_, ?_, ?_⟩
  · intro q L x θ U hU
    dsimp only
    have hC := hcirc_unit q L x θ U hU
    set C := reuploadCircuit q L x θ U
    set ket0 : (Fin q → Fin 2) → ℂ := fun b => if b = (fun _ => 0) then 1 else 0
    have hnorm : (∑ b : Fin q → Fin 2, ‖(C *ᵥ ket0) b‖ ^ 2) = 1 := by
      have hcol : ∀ b : Fin q → Fin 2, (C *ᵥ ket0) b = C b (fun _ => 0) := by
        intro b
        simp only [Matrix.mulVec, dotProduct, ket0]
        rw [Finset.sum_eq_single (fun _ : Fin q => (0 : Fin 2))]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hcol]
      have hu := congrFun (congrFun hC (fun _ => 0)) (fun _ => 0)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Matrix.one_apply, ↓reduceIte] at hu
      have hre := congrArg Complex.re hu
      rw [Complex.re_sum, Complex.one_re] at hre
      have hterm : ∀ b : Fin q → Fin 2,
          (starRingEnd ℂ (C b fun _ => 0) * C b fun _ => 0).re = ‖C b fun _ => 0‖ ^ 2 := fun b => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simpa [hterm] using hre
    refine ⟨hC, hnorm, ?_⟩
    intro k
    unfold localPauliZExp
    have hsplit :
        (∑ b : Fin q → Fin 2, if b k = 0 then ‖(C *ᵥ ket0) b‖ ^ 2 else 0) +
        (∑ b : Fin q → Fin 2, if b k = 1 then ‖(C *ᵥ ket0) b‖ ^ 2 else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hnorm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h01 : b k = 0 ∨ b k = 1 := by
        have hlt := (b k).2
        rcases (by omega : (b k).1 = 0 ∨ (b k).1 = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    have h0 : 0 ≤ ∑ b : Fin q → Fin 2, if b k = 0 then ‖(C *ᵥ ket0) b‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
    have h1 : 0 ≤ ∑ b : Fin q → Fin 2, if b k = 1 then ‖(C *ᵥ ket0) b‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
    constructor <;> linarith
  · intro κ q M hq
    dsimp only [sqcnnResources]
    have hb := reuploading_cu_unitarity_and_observable_range.1 κ q hq
    exact ⟨rfl, hb.1, hb.2, rfl⟩
  · unfold sqcnnResources reuploadSteps
    decide

end QatlibQuantumMachineLearning.Papers.SQCNN3D22
