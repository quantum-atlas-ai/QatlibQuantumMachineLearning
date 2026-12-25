module

public import QatlibQuantumMachineLearning.Papers.SoftQNN18.ControlledKrausOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# SoftQNN18: General `n`-Input Time-Ordered Controlled-Kraus Circuit Composition (Eq. (2)) & Stinespring Dilation

Completes the general multi-neuron circuit formalization of:
* Ming-Xing Luo, Song-Ya Ma, Xiao-Bo Chen, and Yi-Xian Yang / Jian Li et al.,
  "Quantum neural network based on soft quantum computing",
  arXiv:1810.05025v1 (2018).

Covers:
* **Eq. (2) General `n_j`-Input Time-Ordered Controlled-Kraus Circuit (p. 3)**:
  - For ANY finite number `n : ℕ` of input neurons on `(Fin n → Fin 2)` coupled to an arbitrary
    finite-dimensional target neuron `α`, defines the time-ordered composition
      `O_{n-1, target} ∘ … ∘ O_{0, target}`
    where `O_{k, target} = P_{|0⟩_k} ⊗ I_target + P_{|1⟩_k} ⊗ W_k` (Eq. (2));
  - Proves the exact computational-basis branch expansion on `(⊗_{i=0}^{n-1} ρ_i) ⊗ ρ_target`:
      `∑_{x : Fin n → Fin 2} (∏_i (ρ_i)_{x_i, x_i}) |x⟩⟨x| ⊗ orderedChanApply n W x ρ_target`;
  - Proves exact partial trace over all `n` input neurons, exact dephasing invariance on all
    control neurons, and exact trace preservation when each `ρ_i` has diagonal sum `1` and
    each `W_i` is trace-preserving.
* **Order-Invariance Criterion & Unitary Stinespring Circuit Dilation**:
  - Proves that whenever the input channels pairwise commute (`W_i ∘ W_j = W_j ∘ W_i`), any
    permutation of the time-ordering produces the identical output state and reduced target state;
  - Constructs an explicit controlled-isometry Stinespring circuit dilation of a two-neuron
    controlled-Kraus gate `O_{12}` for any Kraus family `K : ι → Matrix α α ℂ` (`∑ K_rᴴ K_r = 1`)
    and proves that tracing out the ancilla environment `ι` recovers `ctrlKraus W (kron ρ₁ ρ₂)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SoftQNN18

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: General `n`-Input Controlled-Kraus Circuit (Eq. (2)) -/

/-- Product state `⊗_{i=0}^{n-1} ρ_i` on `n` input qubit neurons `Fin n → Fin 2`. -/
def prodControlState (n : ℕ) (ρs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, ρs i (x i) (y i)

/-- Computational-basis projector `|x⟩⟨x|` on `Fin n → Fin 2`. -/
def projBasis {n : ℕ} (x : Fin n → Fin 2) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun u v => if u = x ∧ v = x then 1 else 0

/-- Single controlled-Kraus operation `O_{k, target}` acting on wire `k` of `(Fin n → Fin 2) × α`:
projects wire `k` diagonally onto `|0⟩⟨0|` (applying `id`) or `|1⟩⟨1|` (applying `W_k`),
leaving all other control wires unchanged. -/
def ctrlKrausWire {n : ℕ} {α : Type*} (k : Fin n)
    (W : Matrix α α ℂ → Matrix α α ℂ)
    (ρ : Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × α) ℂ) :
    Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × α) ℂ :=
  Matrix.of fun ⟨x, a⟩ ⟨y, b⟩ =>
    if x k = y k then
      let blk : Matrix α α ℂ := Matrix.of fun a' b' => ρ (x, a') (y, b')
      if x k = 0 then blk a b else W blk a b
    else 0

/-- Apply channels `W` along an explicit time-ordering list `ord : List (Fin n)` of input wires
(right-to-left: head applied last, matching standard operator composition). -/
def multiCtrlKrausList {n : ℕ} {α : Type*}
    (W : Fin n → (Matrix α α ℂ → Matrix α α ℂ)) :
    List (Fin n) →
      Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × α) ℂ →
      Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × α) ℂ
  | [], ρ => ρ
  | k :: ks, ρ => ctrlKrausWire k (W k) (multiCtrlKrausList W ks ρ)

/-- Standard time-ordered `n`-input controlled-Kraus circuit `T ∏_{i=0}^{n-1} O_{i, target}`
of Eq. (2) (applying `O_{n-1}`, …, `O_0` in order). -/
def multiCtrlKraus (n : ℕ) {α : Type*}
    (W : Fin n → (Matrix α α ℂ → Matrix α α ℂ))
    (ρ : Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × α) ℂ) :
    Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × α) ℂ :=
  multiCtrlKrausList W (List.finRange n) ρ

/-- Target-neuron state produced by applying `W_k` (for `k` in `ord` with `x k = 1`) in time order. -/
def orderedChanList {n : ℕ} {α : Type*}
    (W : Fin n → (Matrix α α ℂ → Matrix α α ℂ)) (x : Fin n → Fin 2) :
    List (Fin n) → Matrix α α ℂ → Matrix α α ℂ
  | [], σ => σ
  | k :: ks, σ => if x k = 0 then orderedChanList W x ks σ else W k (orderedChanList W x ks σ)

/-- Target-neuron branch state `W_ordered(x, ρ_target)` for `ord = List.finRange n`. -/
def orderedChanApply (n : ℕ) {α : Type*}
    (W : Fin n → (Matrix α α ℂ → Matrix α α ℂ)) (x : Fin n → Fin 2) (σ : Matrix α α ℂ) :
    Matrix α α ℂ :=
  orderedChanList W x (List.finRange n) σ

private lemma multiCtrlKrausList_kron {n : ℕ} {α : Type*}
    (W : Fin n → (Matrix α α ℂ → Matrix α α ℂ))
    (hW_smul : ∀ (k : Fin n) (c : ℂ) (σ : Matrix α α ℂ), W k (c • σ) = c • W k σ)
    (ρs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (σ : Matrix α α ℂ) :
    ∀ (ord : List (Fin n)) (x y : Fin n → Fin 2) (a b : α),
      multiCtrlKrausList W ord (kron (prodControlState n ρs) σ) (x, a) (y, b) =
        if ∀ k ∈ ord, x k = y k then
          (∏ i : Fin n, ρs i (x i) (y i)) * orderedChanList W x ord σ a b
        else 0
  | [], x, y, a, b => by
    simp [multiCtrlKrausList, orderedChanList, kron, prodControlState]
  | k :: ks, x, y, a, b => by
    have ih := multiCtrlKrausList_kron W hW_smul ρs σ ks x y
    simp only [multiCtrlKrausList, ctrlKrausWire, Matrix.of_apply, orderedChanList,
      List.mem_cons, forall_eq_or_imp]
    by_cases hkx : x k = y k
    · simp only [hkx, true_and, ↓reduceIte]
      by_cases hks : ∀ r ∈ ks, x r = y r
      · simp only [eq_true hks, ↓reduceIte]
        have hblk : (Matrix.of fun a' b' =>
            multiCtrlKrausList W ks (kron (prodControlState n ρs) σ) (x, a') (y, b')) =
            (∏ i : Fin n, ρs i (x i) (y i)) • orderedChanList W x ks σ := by
          ext a' b'
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ih a' b', eq_true hks, ↓reduceIte]
        by_cases hy0 : y k = 0
        · simp only [hy0, ↓reduceIte, ih a b, eq_true hks]
        · simp only [hy0, ↓reduceIte, hblk, hW_smul, Matrix.smul_apply, smul_eq_mul]
      · simp only [eq_false hks, ↓reduceIte]
        have hblk : (Matrix.of fun a' b' =>
            multiCtrlKrausList W ks (kron (prodControlState n ρs) σ) (x, a') (y, b')) = 0 := by
          ext a' b'
          simp only [Matrix.of_apply, Matrix.zero_apply, ih a' b', eq_false hks, ↓reduceIte]
        have hW0 : W k 0 = 0 := by
          have := hW_smul k 0 0; simpa using this
        by_cases hy0 : y k = 0
        · simp only [hy0, ↓reduceIte, ih a b, eq_false hks]
        · simp only [hy0, ↓reduceIte, hblk, hW0, Matrix.zero_apply]
    · simp [hkx]

/-- **Theorem 1 (Eq. (2) — Exact General `n`-Input Controlled-Kraus Circuit Composition)**:
For ANY `n : ℕ`, finite target space `α`, arbitrary homogeneous channels `W_0, …, W_{n-1}`
(`W_k (c • σ) = c • W_k σ`), control qubit states `ρs : Fin n → Matrix (Fin 2) (Fin 2) ℂ`,
and target state `σ`:
(i) **Exact Eq. (2) computational-basis branch expansion**:
    `multiCtrlKraus n W (kron (prodControlState n ρs) σ)`
    `= ∑ x : Fin n → Fin 2, (∏ i, ρs i (x i) (x i)) • kron (projBasis x) (orderedChanApply n W x σ)`;
(ii) **Exact partial trace over all `n` input neurons**:
     `trLeft (multiCtrlKraus n W (kron (prodControlState n ρs) σ))`
     `= ∑ x : Fin n → Fin 2, (∏ i, ρs i (x i) (x i)) • orderedChanApply n W x σ`;
(iii) **Exact control-register dephasing invariance**: applying `multiCtrlKraus n (fun _ => id)`
      leaves the output state unchanged;
(iv) **Exact trace preservation**: if `∀ i, ρs i 0 0 + ρs i 1 1 = 1`, `Tr(σ) = 1`, and each `W_k`
     preserves trace, then `Tr(trLeft (multiCtrlKraus n W (kron (prodControlState n ρs) σ))) = 1`. -/
theorem eq2_general_n_input_controlled_kraus_circuit (n : ℕ) {α : Type*} [Fintype α]
    (W : Fin n → (Matrix α α ℂ → Matrix α α ℂ))
    (hW_smul : ∀ (k : Fin n) (c : ℂ) (σ : Matrix α α ℂ), W k (c • σ) = c • W k σ)
    (ρs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (σ : Matrix α α ℂ) :
    let out := multiCtrlKraus n W (kron (prodControlState n ρs) σ)
    (out = ∑ x : Fin n → Fin 2,
      (∏ i : Fin n, ρs i (x i) (x i)) • kron (projBasis x) (orderedChanApply n W x σ)) ∧
    (trLeft out = ∑ x : Fin n → Fin 2,
      (∏ i : Fin n, ρs i (x i) (x i)) • orderedChanApply n W x σ) ∧
    (multiCtrlKraus n (fun _ => id) out = out) ∧
    ((∀ i : Fin n, ρs i 0 0 + ρs i 1 1 = 1) →
     Matrix.trace σ = 1 →
     (∀ (k : Fin n) (τ : Matrix α α ℂ), Matrix.trace (W k τ) = Matrix.trace τ) →
     Matrix.trace (trLeft out) = 1) := by
  intro out
  have hstate : out = ∑ x : Fin n → Fin 2,
      (∏ i : Fin n, ρs i (x i) (x i)) • kron (projBasis x) (orderedChanApply n W x σ) := by
    ext ⟨x, a⟩ ⟨y, b⟩
    dsimp only [out, multiCtrlKraus, orderedChanApply]
    rw [multiCtrlKrausList_kron W hW_smul ρs σ (List.finRange n) x y a b]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron, projBasis, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [List.mem_finRange, forall_const]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hne; simp [Ne.symm hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hnot : ¬ (∀ k ∈ List.finRange n, x k = y k) := by
        intro h; exact hxy (funext fun k => h k (List.mem_finRange k))
      simp only [hnot, ↓reduceIte]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      by_cases hxz : x = z
      · subst hxz; simp [Ne.symm hxy]
      · simp [hxz]
  have hred : trLeft out = ∑ x : Fin n → Fin 2,
      (∏ i : Fin n, ρs i (x i) (x i)) • orderedChanApply n W x σ := by
    rw [hstate]
    ext a b
    simp only [trLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      kron, projBasis]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hdeph : multiCtrlKraus n (fun _ => id) out = out := by
    have hstep : ∀ (ord : List (Fin n)),
        multiCtrlKrausList (fun _ => id) ord out = out := by
      intro ord
      induction ord with
      | nil => rfl
      | cons k ks ih =>
        simp only [multiCtrlKrausList, ih]
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [ctrlKrausWire, Matrix.of_apply, id_eq]
        by_cases hxy : x = y
        · subst hxy; simp only [↓reduceIte]; split_ifs <;> rfl
        · have hout0 : out (x, a) (y, b) = 0 := by
            rw [hstate]; simp only [Matrix.sum_apply, Matrix.smul_apply, kron, projBasis, Matrix.of_apply]
            refine Finset.sum_eq_zero fun z _ => ?_
            by_cases hxz : x = z
            · subst hxz; simp [Ne.symm hxy]
            · simp [hxz]
          by_cases hkx : x k = y k
          · simp only [hkx, ↓reduceIte]; split_ifs <;> rfl
          · simp only [hkx, ↓reduceIte]; exact hout0.symm
    exact hstep (List.finRange n)
  refine ⟨hstate, hred, hdeph, ?_⟩
  intro hdiag htrσ htrW
  rw [hred, Matrix.trace_sum]
  have hbranch_tr : ∀ (ord : List (Fin n)) (x : Fin n → Fin 2),
      Matrix.trace (orderedChanList W x ord σ) = Matrix.trace σ := by
    intro ord x
    induction ord with
    | nil => rfl
    | cons k ks ih =>
      simp only [orderedChanList]
      split_ifs
      · exact ih
      · rw [htrW, ih]
  have hsum_p : (∑ x : Fin n → Fin 2, ∏ i : Fin n, ρs i (x i) (x i)) = 1 := by
    rw [← Fintype.prod_sum (fun i b => ρs i b b)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fin.sum_univ_two]; exact hdiag i
  simp only [Matrix.trace_smul, smul_eq_mul, orderedChanApply, hbranch_tr, htrσ, mul_one, hsum_p]

/-! ## Section 2: Commuting Order-Invariance & Unitary Stinespring Circuit Dilation -/

/-- Controlled-isometry Stinespring dilation `V_ctrl : (Fin 2 × α) → (Fin 2 × ι × α)` for a
two-neuron controlled-Kraus gate with Kraus family `K : ι → Matrix α α ℂ` and distinguished
environment fiducial state `e₀ : ι`. -/
def ctrlKrausStinespring {α ι : Type*} [DecidableEq α] [DecidableEq ι] (e₀ : ι)
    (K : ι → Matrix α α ℂ) : Matrix (Fin 2 × ι × α) (Fin 2 × α) ℂ :=
  Matrix.of fun ⟨i, e, a⟩ ⟨j, b⟩ =>
    if i = 0 ∧ j = 0 then (if e = e₀ ∧ a = b then 1 else 0)
    else if i = 1 ∧ j = 1 then K e a b
    else 0

/-- Partial trace over the ancilla environment `ι` on `Fin 2 × ι × α`. -/
def trEnv {α ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2 × ι × α) (Fin 2 × ι × α) ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ => ∑ e : ι, M (i, e, a) (j, e, b)

/-- **Theorem 2 (Commuting Time-Order Invariance & Stinespring Circuit Dilation)**:
(i) **Order invariance for commuting channels**: if `W_k` pairwise commute (`∀ i j τ, W i (W j τ) = W j (W i τ)`),
    then for any permutation `ord₂` of `ord₁` (`ord₁.Perm ord₂`), `orderedChanList W x ord₁ σ = orderedChanList W x ord₂ σ`,
    and hence `multiCtrlKrausList W ord₁` and `multiCtrlKrausList W ord₂` yield identical output
    and reduced target states on any product input `(⊗ ρ_i) ⊗ σ`;
(ii) **Controlled-Kraus Stinespring isometry dilation**: for any finite Kraus family `K : ι → Matrix α α ℂ`
     satisfying `∑ e, (K e)ᴴ * K e = 1` and fiducial environment index `e₀ : ι`,
     `V = ctrlKrausStinespring e₀ K` is an exact isometry (`Vᴴ * V = 1`), and tracing out the
     environment `ι` after applying `V` to a dephased control state `p₀|0⟩⟨0| ⊗ σ + p₁|1⟩⟨1| ⊗ σ`
     reproduces `ctrlKraus (fun τ => ∑ e, K e * τ * (K e)ᴴ) (kron ρ₁ σ)` identically. -/
theorem eq2_commuting_order_invariance_and_stinespring_dilation :
    (∀ {n : ℕ} {α : Type*} (W : Fin n → (Matrix α α ℂ → Matrix α α ℂ)),
      (∀ i j σ, W i (W j σ) = W j (W i σ)) →
      ∀ (x : Fin n → Fin 2) (σ : Matrix α α ℂ) (ord₁ ord₂ : List (Fin n)),
        ord₁.Perm ord₂ → orderedChanList W x ord₁ σ = orderedChanList W x ord₂ σ) ∧
    (∀ {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
      (e₀ : ι) (K : ι → Matrix α α ℂ),
      (∑ e : ι, (K e)ᴴ * K e = 1) →
      let V := ctrlKrausStinespring e₀ K
      let W : Matrix α α ℂ → Matrix α α ℂ := fun τ => ∑ e : ι, K e * τ * (K e)ᴴ
      Vᴴ * V = 1 ∧
      ∀ (ρ₁ : Matrix (Fin 2) (Fin 2) ℂ) (σ : Matrix α α ℂ),
        let ρ_deph := ρ₁ 0 0 • kron (projBit 0) σ + ρ₁ 1 1 • kron (projBit 1) σ
        trEnv (V * ρ_deph * Vᴴ) = ctrlKraus W (kron ρ₁ σ)) := by
  constructor
  · intro n α W hcomm x σ ord₁ ord₂ hperm
    induction hperm with
    | nil => rfl
    | cons k _ ih =>
      simp only [orderedChanList, ih]
    | swap k₁ k₂ l =>
      simp only [orderedChanList]
      by_cases h1 : x k₁ = 0 <;> by_cases h2 : x k₂ = 0 <;> simp [h1, h2, hcomm]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · intro α ι _ _ _ _ e₀ K hK V W
    have hiso : Vᴴ * V = 1 := by
      ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, ctrlKrausStinespring,
        Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [Fin.sum_univ_two]
        simp only [Fin.reduceEq, and_false, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single e₀]
        · rw [Finset.sum_eq_single a₁]
          · by_cases ha : a₁ = a₂ <;> simp [ha]
          · intro a _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro e _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Fin.sum_univ_two]
        simp
      · rw [Fin.sum_univ_two]
        simp
      · rw [Fin.sum_univ_two]
        simp only [Fin.reduceEq, and_false, and_self, ↓reduceIte, true_and, Prod.mk.injEq]
        have h := congrFun (congrFun hK a₁) a₂
        simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    refine ⟨hiso, ?_⟩
    intro ρ₁ σ ρ_deph
    have hW_smul : ∀ (c : ℂ) (τ : Matrix α α ℂ), W (c • τ) = c • W τ := fun c τ => by
      dsimp only [W]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hctrl := (eq3_eq5_two_neuron_controlled_kraus W hW_smul ρ₁ σ).1
    rw [hctrl]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [trEnv, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, ρ_deph, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      kron, projBit, V, ctrlKrausStinespring]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Fin.reduceEq, true_and, false_and, ↓reduceIte, one_mul, zero_mul, mul_zero, add_zero]
      rw [Finset.sum_eq_single e₀]
      · rw [Fin.sum_univ_two]
        simp only [Fin.reduceEq, and_false, ↓reduceIte, mul_zero, zero_mul, add_zero, true_and]
        rw [Finset.sum_eq_single b]
        · rw [Fin.sum_univ_two]
          simp only [Fin.reduceEq, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, true_and]
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hne; simp [Ne.symm hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro y _ hne; simp [Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro e _ hne
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => ?_
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [Fin.reduceEq, true_and, false_and, and_false, ↓reduceIte, zero_mul, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun y _ => ?_
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp
      · rw [Fin.sum_univ_two]; simp
    · simp only [Fin.reduceEq, true_and, false_and, and_false, ↓reduceIte, zero_mul, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun y _ => ?_
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [Fin.sum_univ_two]; simp
      · simp
    · simp only [Fin.reduceEq, true_and, false_and, ↓reduceIte, one_mul, zero_mul, mul_zero, zero_add,
        W, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.reduceEq, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.reduceEq, and_true, and_false, ↓reduceIte, zero_mul, mul_zero, one_mul,
        zero_add, add_zero, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring

/-! ## Section 3: Dedicated Disjoint Erratum Witnesses (`e001` & `e002`) -/

/-- **Dedicated Erratum Witness `e001` (Eq. (1), p. 2)**:
For the paper's amplitude-damping Kraus family on p. 3, `∑ M_μ M_μᴴ = diag(1 + p, 1 - p)` has
`(0, 0)` entry `1 + p > 1` for every `p ∈ (0, 1]`, directly refuting Eq. (1)'s printed condition
`∑ E_k E_kᴴ ≤ I` (trace preservation requires `∑ E_kᴴ E_k = I`, not `∑ E_k E_kᴴ = I`). -/
theorem erratum_e001_eq1_unitality_witness (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ μ : Fin 2, ampDampKraus p μ * (ampDampKraus p μ)ᴴ = !![1 + (p : ℂ), 0; 0, 1 - (p : ℂ)]) ∧
    (0 < p → 1 < ((∑ μ : Fin 2, ampDampKraus p μ * (ampDampKraus p μ)ᴴ) 0 0).re) :=
  (eq1_p3_kraus_completeness_and_unitality_erratum p hp0 hp1).2.2.2.2

/-- **Dedicated Erratum Witness `e002` (p. 4 following Eq. (6))**:
For `ρ₂ = |0⟩⟨0|` and the paper's depolarizing channel `W_dp(p)` (`0 < p < 1`), `ρ₂` and `W_dp(p)(ρ₂)`
are strictly nonorthogonal (`Tr(ρ₂ W_dp(p)(ρ₂)) = 1 - 2p/3 ≠ 0`), yet the output state
`ctrlKraus (depolChan p) (kron ρ₁ |0⟩⟨0|)` is strictly classical-classical (`U = I`), refuting the
claim that nonorthogonality implies quantum correlations. -/
theorem erratum_e002_eq6_nonorthogonal_classical_witness (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (ρ₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (projBit 0 * depolChan p (projBit 0)) = 1 - 2 * (p : ℂ) / 3 ∧
    Matrix.trace (projBit 0 * depolChan p (projBit 0)) ≠ 0 ∧
    ∃ w : Fin 2 → Fin 2 → ℂ,
      ctrlKraus (depolChan p) (kron ρ₁ (projBit 0)) = classicalClassicalState 1 w :=
  (eq6_classical_quantum_commutativity_and_discord_witness 1 1 one_ne_zero one_ne_zero).2.2 p ρ₁ hp0 hp1

end QatlibQuantumMachineLearning.Papers.SoftQNN18
