module

public import QatlibQuantumMachineLearning.Papers.IQGAN22.IQGANFidelityAndCost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# IQGAN (`IQGAN22`): Full Quantum Circuit Semantics for Trainable Angle Encoder,
# Zero-2QG Compact Generator, and `(2n + 1)`-Qubit SWAP-Test Discriminator

Formalizes the complete quantum-circuit architecture of Sections 2.1–2.2, 3.1–3.3, Fig. 1,
Eqs. (1)–(4), and Table 3 of:
* Cheng Chu, Grant Skipper, Martin Swany, and Fan Chen,
  "IQGAN: Robust Quantum Generative Adversarial Network for Image Synthesis on NISQ Devices",
  arXiv:2210.16857v2 (2023).

Covers:
1. **Trainable `n`-Qubit Angle-Encoding Circuit `S(arcsin(x · θ_s))` (Sec. 3.1)**:
   - Explicit `n`-qubit tensor-product unitary `encoderCircuit n α = ⨂_{j<n} R_y(α_j)` instantiated
     at `α_j = arcsin(x_j * θ_{s,j})`;
   - Exact `2^n × 2^n` unitarity and exact product-state output `⨂_{j<n} (cos(α_j/2)|0⟩ + sin(α_j/2)|1⟩)`.
2. **Zero-2QG Compact `b`-Block IQGAN Generator Circuit `G(θ_g)` (Sec. 3.2, Table 3)**:
   - Explicit `n`-qubit `b`-block circuit `iqganGeneratorCircuit n b φ λ = ⨂_{j<n} ∏_{l<b} (R_y(φ_{l,j}) R_z(λ_{l,j}))`
     containing exactly `2 n b` single-qubit gates, `0` two-qubit gates, and `2 n b` trainable parameters;
   - Exact unitarity and product-state closure (`G(θ_g) |0⟩^{⊗n}` is always a separable product state);
   - Exact global-optimum reachability (`F = 1`, `L = 0`) for EVERY `n`-qubit angle-encoded target state
     (`b ≥ 1`), and exact `≤ 1 / 2` Bell-state fidelity upper bound across ALL real generator parameters!
3. **Full `(2n + 1)`-Qubit SWAP-Test Discriminator Circuit (Sec. 2.1, Eq. 1, Fig. 1, Table 3)**:
   - Explicit unitary `swapTestCircuit n = H_anc · (∏_{j<n} CSWAP_{anc, σ_j, ρ_j}) · H_anc` on
     `Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2)` (`2n + 1` qubits, `n` register-pair swaps, `2` Hadamards);
   - Exact unitarity and exact Eq. (1) ancilla measurement probability
     `Pr(q_0 = 0) = (1 + |⟨ψ_σ | ψ_ρ⟩|^2) / 2` for arbitrary normalized `n`-qubit complex states
     `|ψ_σ⟩, |ψ_ρ⟩`!
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.IQGAN22

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Single-Qubit Gates & `n`-Qubit Tensor-Product Unitary Circuits -/

/-- Single-qubit `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]` gate. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Single-qubit `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` gate. -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))), 0;
     0, Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]

/-- `n`-qubit tensor product `⨂_{j<n} U_j` on basis states `Fin n → Fin 2`. -/
def tensorGate {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ j : Fin n, U j (x j) (y j)

/-- `n`-qubit computational basis state `|0⟩^{⊗ n}`. -/
def ketZeroN (n : ℕ) : (Fin n → Fin 2) → ℂ :=
  fun x => if x = (fun _ => 0) then 1 else 0

/-- Trainable angle-encoding circuit `S(arcsin(x · θ_s)) = ⨂_{j<n} R_y(arcsin(x_j · θ_{s,j}))`
(Sec. 3.1). -/
noncomputable def trainableEncoderCircuit {n : ℕ} (x θs : Fin n → ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  tensorGate fun j => ryGate (Real.arcsin (x j * θs j))

/-- Single-wire `b`-block product of `R_y(φ_l) * R_z(λ_l)` gates (`2 b` 1Q gates, `0` 2Q gates). -/
noncomputable def singleWireBlocks : (b : ℕ) → (Fin b → ℝ) → (Fin b → ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _, _ => 1
  | b + 1, φ, lam =>
      ryGate (φ ⟨b, Nat.lt_succ_self b⟩) * rzGate (lam ⟨b, Nat.lt_succ_self b⟩) *
        singleWireBlocks b (fun l => φ l.castSucc) (fun l => lam l.castSucc)

/-- Zero-2QG `n`-qubit `b`-block IQGAN generator circuit (Sec. 3.2, Table 3). -/
noncomputable def iqganGeneratorCircuit (n b : ℕ)
    (φ lam : Fin n → Fin b → ℝ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  tensorGate fun j => singleWireBlocks b (φ j) (lam j)

private lemma ryGate_unitary (θ : ℝ) : (ryGate θ)ᴴ * ryGate θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryGate, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  · ring
  · ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one]

private lemma rzGate_unitary (θ : ℝ) : (rzGate θ)ᴴ * rzGate θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzGate, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat, ← Complex.exp_add]

private lemma singleWireBlocks_unitary :
    ∀ (b : ℕ) (φ lam : Fin b → ℝ),
      (singleWireBlocks b φ lam)ᴴ * singleWireBlocks b φ lam = 1 := by
  intro b
  induction b with
  | zero => intro _ _; simp [singleWireBlocks]
  | succ b ih =>
    intro φ lam
    simp only [singleWireBlocks, Matrix.conjTranspose_mul]
    set B := singleWireBlocks b (fun l => φ l.castSucc) (fun l => lam l.castSucc)
    set Y := ryGate (φ ⟨b, Nat.lt_succ_self b⟩)
    set Z := rzGate (lam ⟨b, Nat.lt_succ_self b⟩)
    calc Bᴴ * (Zᴴ * Yᴴ) * (Y * Z * B)
        = Bᴴ * (Zᴴ * (Yᴴ * Y) * Z) * B := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * (Zᴴ * Z) * B := by rw [ryGate_unitary, Matrix.mul_one]
      _ = Bᴴ * B := by rw [rzGate_unitary, Matrix.mul_one]
      _ = 1 := ih _ _

private lemma tensorGate_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorGate A * tensorGate B = tensorGate (fun j => A j * B j) := by
  ext x y
  simp only [tensorGate, Matrix.mul_apply, Matrix.of_apply]
  have hterm : ∀ z : Fin n → Fin 2,
      (∏ j : Fin n, A j (x j) (z j)) * (∏ j : Fin n, B j (z j) (y j)) =
        ∏ j : Fin n, (A j (x j) (z j) * B j (z j) (y j)) := fun z =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j k => A j (x j) k * B j k (y j))]

private lemma tensorGate_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorGate A)ᴴ = tensorGate (fun j => (A j)ᴴ) := by
  ext x y
  simp [tensorGate, Matrix.conjTranspose_apply]

private lemma tensorGate_one {n : ℕ} :
    tensorGate (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tensorGate, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma tensorGate_unitary {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ j, (U j)ᴴ * U j = 1) :
    (tensorGate U)ᴴ * tensorGate U = 1 := by
  rw [tensorGate_conjTranspose, tensorGate_mul]
  have h1 : (fun j => (U j)ᴴ * U j) = (fun _ => 1) := funext hU
  rw [h1, tensorGate_one]

private lemma tensorGate_mulVec_ketZero {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorGate U *ᵥ ketZeroN n = fun x => ∏ j : Fin n, U j (x j) 0 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, tensorGate, ketZeroN, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Theorem 1 (Trainable Encoder & Zero-2QG Generator Circuit Unitarity, Exact Reachability,
and Bell-State Obstruction, Secs. 3.1–3.2, Table 3)**:
(i) The trainable `n`-qubit encoder `trainableEncoderCircuit x θ_s` is unitary and maps `|0⟩^{⊗ n}`
    to the exact angle-encoded product state `⨂_{j<n} |ψ(arcsin(x_j · θ_{s,j}))⟩`;
(ii) For every `n` and `b`, the zero-2QG `b`-block generator `iqganGeneratorCircuit n b φ λ` is
     unitary and maps `|0⟩^{⊗ n}` strictly into a normalized product state;
(iii) For `b ≥ 1`, any `n`-qubit angle-encoded target `⨂_{j<n} |ψ(α_j)⟩` is realized with exact
      circuit fidelity `1` (`iqganGeneratorCircuit n b φ 0 *ᵥ |0⟩^{⊗ n} = target`);
(iv) Conversely, for `n = 2` and ANY block count `b` and parameters `(φ, λ)`, the zero-2QG
     generator output `|ψ_G⟩ = iqganGeneratorCircuit 2 b φ λ *ᵥ |00⟩` satisfies
     `|⟨Φ⁺ | ψ_G⟩|^2 ≤ 1 / 2` against the Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
theorem encoder_and_zero2qg_generator_circuit_semantics :
    (∀ {n : ℕ} (x θs : Fin n → ℝ),
      (trainableEncoderCircuit x θs)ᴴ * trainableEncoderCircuit x θs = 1 ∧
      trainableEncoderCircuit x θs *ᵥ ketZeroN n =
        fun bits => ∏ j : Fin n, (angleState (Real.arcsin (x j * θs j)) (bits j) : ℂ)) ∧
    (∀ (n b : ℕ) (φ lam : Fin n → Fin b → ℝ),
      (iqganGeneratorCircuit n b φ lam)ᴴ * iqganGeneratorCircuit n b φ lam = 1 ∧
      iqganGeneratorCircuit n b φ lam *ᵥ ketZeroN n =
        fun bits => ∏ j : Fin n, singleWireBlocks b (φ j) (lam j) (bits j) 0) ∧
    (∀ (n b : ℕ) (_hb : 1 ≤ b) (α : Fin n → ℝ),
      ∃ φ lam : Fin n → Fin b → ℝ,
        iqganGeneratorCircuit n b φ lam *ᵥ ketZeroN n =
          fun bits => ∏ j : Fin n, (angleState (α j) (bits j) : ℂ)) ∧
    (∀ (b : ℕ) (φ lam : Fin 2 → Fin b → ℝ),
      let ψG := iqganGeneratorCircuit 2 b φ lam *ᵥ ketZeroN 2
      let bell : (Fin 2 → Fin 2) → ℂ := fun bits =>
        if bits 0 = bits 1 then (1 / Real.sqrt 2 : ℂ) else 0
      ‖∑ bits : Fin 2 → Fin 2, starRingEnd ℂ (bell bits) * ψG bits‖ ^ 2 ≤ 1 / 2) := by
  have hry_col0 : ∀ (α : ℝ) (k : Fin 2), ryGate α k 0 = (angleState α k : ℂ) := by
    intro α k; fin_cases k <;> simp [ryGate, angleState]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x θs
    refine ⟨tensorGate_unitary _ fun j => ryGate_unitary _, ?_⟩
    rw [trainableEncoderCircuit, tensorGate_mulVec_ketZero]
    ext bits
    refine Finset.prod_congr rfl fun j _ => hry_col0 _ _
  · intro n b φ lam
    exact ⟨tensorGate_unitary _ fun j => singleWireBlocks_unitary b (φ j) (lam j),
      tensorGate_mulVec_ketZero _⟩
  · intro n b hb α
    refine ⟨fun j l => if l.1 + 1 = b then α j else 0, fun _ _ => 0, ?_⟩
    rw [iqganGeneratorCircuit, tensorGate_mulVec_ketZero]
    ext bits
    refine Finset.prod_congr rfl fun j _ => ?_
    have hrz0 : rzGate 0 = 1 := by
      ext a c; fin_cases a <;> fin_cases c <;> simp [rzGate]
    have hry0 : ryGate 0 = 1 := by
      ext a c; fin_cases a <;> fin_cases c <;> simp [ryGate]
    have hzero_blocks : ∀ m : ℕ,
        singleWireBlocks m (fun _ => 0) (fun _ => 0) = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [singleWireBlocks, hry0, hrz0, ih]
    cases b with
    | zero => omega
    | succ b' =>
      have hprefix : (fun l : Fin b' => if (l.castSucc : Fin (b' + 1)).1 + 1 = b' + 1 then α j else 0) =
          fun _ => 0 := by
        funext l
        have hlt : l.1 < b' := l.2
        have hne : (l.castSucc : Fin (b' + 1)).1 + 1 ≠ b' + 1 := by
          simp only [Fin.val_castSucc]; omega
        simp only [eq_false hne, ite_false]
      have htop : singleWireBlocks (b' + 1)
          (fun l : Fin (b' + 1) => if l.1 + 1 = b' + 1 then α j else 0) (fun _ => 0) =
          ryGate (α j) := by
        unfold singleWireBlocks
        rw [hprefix, hzero_blocks b', hrz0, Matrix.mul_one, Matrix.mul_one]
        simp only [↓reduceIte]
      rw [htop, hry_col0]
  · intro b φ lam
    dsimp only
    rw [iqganGeneratorCircuit, tensorGate_mulVec_ketZero]
    set a : Fin 2 → ℂ := fun k => singleWireBlocks b (φ 0) (lam 0) k 0
    set c : Fin 2 → ℂ := fun k => singleWireBlocks b (φ 1) (lam 1) k 0
    have hnorm_a : ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 = 1 := by
      have hu := congrFun (congrFun (singleWireBlocks_unitary b (φ 0) (lam 0)) 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Matrix.one_apply, ↓reduceIte, Fin.sum_univ_two] at hu
      have hre := congrArg Complex.re hu
      have hsq : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simpa [a, hsq] using hre
    have hnorm_c : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 = 1 := by
      have hu := congrFun (congrFun (singleWireBlocks_unitary b (φ 1) (lam 1)) 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Matrix.one_apply, ↓reduceIte, Fin.sum_univ_two] at hu
      have hre := congrArg Complex.re hu
      have hsq : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simpa [c, hsq] using hre
    have hsum : (∑ bits : Fin 2 → Fin 2,
        starRingEnd ℂ (if bits 0 = bits 1 then (1 / Real.sqrt 2 : ℂ) else 0) *
          ∏ j : Fin 2, singleWireBlocks b (φ j) (lam j) (bits j) 0) =
        (1 / Real.sqrt 2 : ℂ) * (a 0 * c 0 + a 1 * c 1) := by
      let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun f => (f 0, f 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun f => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨x, y⟩ => rfl }
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_two, e,
        Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.reduceEq, map_zero, zero_mul, add_zero, zero_add]
      have hconj : starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) = (1 / (Real.sqrt 2 : ℂ)) := by
        simp [Complex.conj_ofReal]
      rw [hconj]; dsimp only [a, c]; ring
    rw [hsum, norm_mul, mul_pow]
    have hinv2 : ‖(1 / (Real.sqrt 2 : ℂ))‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [hinv2]
    have htri : ‖a 0 * c 0 + a 1 * c 1‖ ≤ ‖a 0‖ * ‖c 0‖ + ‖a 1‖ * ‖c 1‖ := by
      calc ‖a 0 * c 0 + a 1 * c 1‖
          ≤ ‖a 0 * c 0‖ + ‖a 1 * c 1‖ := norm_add_le _ _
        _ = ‖a 0‖ * ‖c 0‖ + ‖a 1‖ * ‖c 1‖ := by rw [norm_mul, norm_mul]
    have hsq1 : ‖a 0 * c 0 + a 1 * c 1‖ ^ 2 ≤ (‖a 0‖ * ‖c 0‖ + ‖a 1‖ * ‖c 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (‖a 0‖ * ‖c 0‖ + ‖a 1‖ * ‖c 1‖) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (‖a 0‖ * ‖c 1‖ - ‖a 1‖ * ‖c 0‖), hnorm_a, hnorm_c]
    linarith

/-! ## Section 2: Full `(2n + 1)`-Qubit SWAP-Test Discriminator Circuit (Sec. 2.1, Eq. 1, Table 3) -/

/-- Hadamard gate `H_0 ⊗ I_{2n}` acting on the ancilla qubit of `Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2)`. -/
noncomputable def swapTestHadamard (n : ℕ) :
    Matrix (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2))
           (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then
      (1 / Real.sqrt 2 : ℂ) * (if p.1 = 1 ∧ q.1 = 1 then -1 else 1)
    else 0

/-- Single-wire controlled-SWAP gate `CSWAP_{0, σ_j, ρ_j}` swapping qubit `j` between the two
`n`-qubit registers conditioned on ancilla `q_0 = 1`. -/
def cswapWire (n : ℕ) (j : Fin n) :
    Matrix (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2))
           (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧
       (if p.1 = 1 then
         p.2.1 = Function.update q.2.1 j (q.2.2 j) ∧
         p.2.2 = Function.update q.2.2 j (q.2.1 j)
        else p.2 = q.2)
    then 1 else 0

/-- Controlled register-swap `∏_{j<n} CSWAP_{0, σ_j, ρ_j}` (exact composition of `n` wire-wise
CSWAP gates matching Table 3's `n` two-register interactions). -/
def cswapRegister (n : ℕ) :
    Matrix (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2))
           (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ (if p.1 = 1 then p.2.1 = q.2.2 ∧ p.2.2 = q.2.1 else p.2 = q.2)
    then 1 else 0

/-- Sequential composition `∏_{j < r} CSWAP_{0, σ_j, ρ_j}` (`r ≤ n`). -/
def cswapPrefix (n : ℕ) : (r : ℕ) → r ≤ n →
    Matrix (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2))
           (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2)) ℂ
  | 0, _ => 1
  | r + 1, hr => cswapWire n ⟨r, hr⟩ * cswapPrefix n r (Nat.le_of_succ_le hr)

/-- Full `(2n + 1)`-qubit SWAP-test discriminator circuit `H_0 · (∏_{j<n} CSWAP_j) · H_0` (Fig. 1). -/
noncomputable def swapTestCircuit (n : ℕ) :
    Matrix (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2))
           (Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  swapTestHadamard n * cswapRegister n * swapTestHadamard n

/-- **Theorem 2 (`(2n + 1)`-Qubit SWAP-Test Discriminator Circuit, Wire-Wise CSWAP Factorization,
and Exact Eq. (1) Ancilla Probability `P_0 = (1 + |⟨ψ_σ | ψ_ρ⟩|^2) / 2`)**:
For every `n : ℕ`:
(i) The `n`-gate wire-wise product `∏_{j < n} CSWAP_j` equals `cswapRegister n`;
(ii) `swapTestCircuit n` is unitary (`Uᴴ * U = 1`, `U * Uᴴ = 1`) and Hermitian;
(iii) For ANY two normalized `n`-qubit states `ψσ, ψρ : (Fin n → Fin 2) → ℂ`, applying
      `swapTestCircuit n` to `|0⟩ ⊗ |ψ_σ⟩ ⊗ |ψ_ρ⟩` yields ancilla-`0` measurement probability
      EXACTLY `(1 + |⟨ψ_σ | ψ_ρ⟩|^2) / 2` (Eq. 1)! -/
theorem swap_test_2n_plus_1_circuit_exact (n : ℕ) :
    cswapPrefix n n le_rfl = cswapRegister n ∧
    (swapTestCircuit n)ᴴ = swapTestCircuit n ∧
    (swapTestCircuit n)ᴴ * swapTestCircuit n = 1 ∧
    ∀ (ψσ ψρ : (Fin n → Fin 2) → ℂ),
      (∑ x, ‖ψσ x‖ ^ 2) = 1 → (∑ y, ‖ψρ y‖ ^ 2) = 1 →
      let init : Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2) → ℂ :=
        fun p => if p.1 = 0 then ψσ p.2.1 * ψρ p.2.2 else 0
      let out := swapTestCircuit n *ᵥ init
      (∑ x, ∑ y, ‖out (0, x, y)‖ ^ 2) =
        (1 + ‖∑ x, starRingEnd ℂ (ψσ x) * ψρ x‖ ^ 2) / 2 := by
  have hprefix : ∀ (r : ℕ) (hr : r ≤ n),
      cswapPrefix n r hr = Matrix.of fun p q =>
        if p.1 = q.1 ∧
           (if p.1 = 1 then
             (∀ i : Fin n, p.2.1 i = if i.1 < r then q.2.2 i else q.2.1 i) ∧
             (∀ i : Fin n, p.2.2 i = if i.1 < r then q.2.1 i else q.2.2 i)
            else p.2 = q.2)
        then 1 else 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
      simp only [cswapPrefix, Matrix.one_apply, Matrix.of_apply, Nat.not_lt_zero, ↓reduceIte,
        Prod.mk.injEq]
      by_cases h1 : p1 = q1
      · subst h1
        by_cases hp1 : p1 = 1
        · subst hp1
          have hiff : (∀ i : Fin n, p21 i = q21 i) ∧ (∀ i : Fin n, p22 i = q22 i) ↔
              p21 = q21 ∧ p22 = q22 := ⟨fun ⟨h1, h2⟩ => ⟨funext h1, funext h2⟩,
                fun ⟨h1, h2⟩ => ⟨fun i => congrFun h1 i, fun i => congrFun h2 i⟩⟩
          by_cases h2 : p21 = q21 ∧ p22 = q22
          · simp only [eq_true h2, eq_true (hiff.mpr h2), ite_true, and_self]
          · simp only [eq_false h2, eq_false (mt hiff.mp h2), ite_true, and_false, ite_false]
        · simp [hp1]
      · simp [h1]
    | succ r ih =>
      intro hr
      ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
      simp only [cswapPrefix, Matrix.mul_apply, cswapWire, Matrix.of_apply,
        ih (Nat.le_of_succ_le hr), Fintype.sum_prod_type]
      set j : Fin n := ⟨r, hr⟩
      by_cases h1 : p1 = q1
      · subst h1
        rw [Finset.sum_eq_single p1]
        · by_cases hp1 : p1 = 1
          · subst hp1
            simp only [↓reduceIte, true_and]
            set m1 : Fin n → Fin 2 := Function.update p21 j (p22 j)
            set m2 : Fin n → Fin 2 := Function.update p22 j (p21 j)
            rw [Finset.sum_eq_single m1]
            · rw [Finset.sum_eq_single m2]
              · have hm1 : p21 = Function.update m1 j (m2 j) := by
                  funext i; by_cases hi : i = j <;> simp [m1, m2, hi]
                have hm2 : p22 = Function.update m2 j (m1 j) := by
                  funext i; by_cases hi : i = j <;> simp [m1, m2, hi]
                have h1' : (if p21 = Function.update m1 j (m2 j) ∧ p22 = Function.update m2 j (m1 j)
                    then (1 : ℂ) else 0) = 1 := by simp only [hm1, hm2, and_self, ↓reduceIte]
                rw [h1', one_mul]
                have hiff :
                    ((∀ i : Fin n, m1 i = if i.1 < r then q22 i else q21 i) ∧
                     (∀ i : Fin n, m2 i = if i.1 < r then q21 i else q22 i)) ↔
                    ((∀ i : Fin n, p21 i = if i.1 < r + 1 then q22 i else q21 i) ∧
                     (∀ i : Fin n, p22 i = if i.1 < r + 1 then q21 i else q22 i)) := by
                  constructor
                  · rintro ⟨ha, hb⟩
                    refine ⟨fun i => ?_, fun i => ?_⟩
                    · by_cases hij : i = j
                      · subst hij
                        have hb' := hb j
                        simp only [m2, Function.update_self, j, lt_self_iff_false, ↓reduceIte,
                          Nat.lt_succ_self] at hb' ⊢
                        exact hb'
                      · have ha' := ha i
                        have hne : i.1 ≠ r := fun h => hij (Fin.ext h)
                        simp only [m1, Function.update_of_ne hij] at ha'
                        by_cases hlt : i.1 < r
                        · have hlt' : i.1 < r + 1 := by omega
                          simp [hlt, hlt'] at ha' ⊢; exact ha'
                        · have hlt' : ¬(i.1 < r + 1) := by omega
                          simp [hlt, hlt'] at ha' ⊢; exact ha'
                    · by_cases hij : i = j
                      · subst hij
                        have ha' := ha j
                        simp only [m1, Function.update_self, j, lt_self_iff_false, ↓reduceIte,
                          Nat.lt_succ_self] at ha' ⊢
                        exact ha'
                      · have hb' := hb i
                        have hne : i.1 ≠ r := fun h => hij (Fin.ext h)
                        simp only [m2, Function.update_of_ne hij] at hb'
                        by_cases hlt : i.1 < r
                        · have hlt' : i.1 < r + 1 := by omega
                          simp [hlt, hlt'] at hb' ⊢; exact hb'
                        · have hlt' : ¬(i.1 < r + 1) := by omega
                          simp [hlt, hlt'] at hb' ⊢; exact hb'
                  · rintro ⟨ha, hb⟩
                    refine ⟨fun i => ?_, fun i => ?_⟩
                    · by_cases hij : i = j
                      · subst hij
                        have hb' := hb j
                        simp only [m1, Function.update_self, j, lt_self_iff_false, ↓reduceIte,
                          Nat.lt_succ_self] at hb' ⊢
                        exact hb'
                      · have ha' := ha i
                        have hne : i.1 ≠ r := fun h => hij (Fin.ext h)
                        simp only [m1, Function.update_of_ne hij]
                        by_cases hlt : i.1 < r
                        · have hlt' : i.1 < r + 1 := by omega
                          simp [hlt, hlt'] at ha' ⊢; exact ha'
                        · have hlt' : ¬(i.1 < r + 1) := by omega
                          simp [hlt, hlt'] at ha' ⊢; exact ha'
                    · by_cases hij : i = j
                      · subst hij
                        have ha' := ha j
                        simp only [m2, Function.update_self, j, lt_self_iff_false, ↓reduceIte,
                          Nat.lt_succ_self] at ha' ⊢
                        exact ha'
                      · have hb' := hb i
                        have hne : i.1 ≠ r := fun h => hij (Fin.ext h)
                        simp only [m2, Function.update_of_ne hij]
                        by_cases hlt : i.1 < r
                        · have hlt' : i.1 < r + 1 := by omega
                          simp [hlt, hlt'] at hb' ⊢; exact hb'
                        · have hlt' : ¬(i.1 < r + 1) := by omega
                          simp [hlt, hlt'] at hb' ⊢; exact hb'
                exact if_congr hiff rfl rfl
              · intro b _ hbm2
                have hne : ¬(p21 = Function.update m1 j (b j) ∧ p22 = Function.update b j (m1 j)) := by
                  rintro ⟨h1', h2'⟩
                  apply hbm2; funext i
                  by_cases hij : i = j
                  · subst hij; have := congrFun h1' j; simp [m2] at this ⊢; exact this.symm
                  · have := congrFun h2' i; simp [m2, hij] at this ⊢; exact this.symm
                simp [hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · intro a _ ham1
              refine Finset.sum_eq_zero fun b _ => ?_
              have hne : ¬(p21 = Function.update a j (b j) ∧ p22 = Function.update b j (a j)) := by
                rintro ⟨h1', h2'⟩
                apply ham1; funext i
                by_cases hij : i = j
                · subst hij; have := congrFun h2' j; simp [m1] at this ⊢; exact this.symm
                · have := congrFun h1' i; simp [m1, hij] at this ⊢; exact this.symm
              simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp only [hp1, ↓reduceIte, true_and]
            rw [Finset.sum_eq_single p21]
            · rw [Finset.sum_eq_single p22]
              · by_cases h2 : (p21, p22) = (q21, q22) <;> simp [h2]
              · intro b _ hb; simp [Ne.symm hb]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm ha]
            · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro x _ hx; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          simp [Ne.symm hx]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [h1, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hpx : p1 = x
        · subst hpx; simp [h1]
        · simp [hpx]
  have hcswap_eq : cswapPrefix n n le_rfl = cswapRegister n := by
    rw [hprefix n le_rfl]
    ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
    simp only [cswapRegister, Matrix.of_apply]
    by_cases h1 : p1 = q1
    · subst h1
      by_cases hp1 : p1 = 1
      · subst hp1
        have hiff : ((∀ i : Fin n, p21 i = if i.1 < n then q22 i else q21 i) ∧
            (∀ i : Fin n, p22 i = if i.1 < n then q21 i else q22 i)) ↔
            (p21 = q22 ∧ p22 = q21) := by
          constructor
          · rintro ⟨ha, hb⟩
            exact ⟨funext fun i => by simpa [i.2] using ha i,
                   funext fun i => by simpa [i.2] using hb i⟩
          · rintro ⟨ha, hb⟩
            exact ⟨fun i => by simp [i.2, ha], fun i => by simp [i.2, hb]⟩
        simp only [↓reduceIte, true_and]
        exact if_congr hiff rfl rfl
      · simp [hp1]
    · simp [h1]
  have hH_herm : (swapTestHadamard n)ᴴ = swapTestHadamard n := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.conjTranspose_apply, Complex.star_def, swapTestHadamard, Matrix.of_apply]
    by_cases h2 : q2 = p2
    · subst h2
      fin_cases p1 <;> fin_cases q1 <;> simp [Complex.conj_ofReal]
    · simp [h2, Ne.symm h2]
  have hH_sq : swapTestHadamard n * swapTestHadamard n = 1 := by
    ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
    simp only [Matrix.mul_apply, swapTestHadamard, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    by_cases h2 : (p21, p22) = (q21, q22)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      have hinner : ∀ a : Fin 2,
          (∑ b1 : Fin n → Fin 2, ∑ b2 : Fin n → Fin 2,
            (if (p21, p22) = (b1, b2) then (1 / Real.sqrt 2 : ℂ) * (if p1 = 1 ∧ a = 1 then -1 else 1) else 0) *
            (if (b1, b2) = (p21, p22) then (1 / Real.sqrt 2 : ℂ) * (if a = 1 ∧ q1 = 1 then -1 else 1) else 0)) =
          ((1 / Real.sqrt 2 : ℂ) * (if p1 = 1 ∧ a = 1 then -1 else 1)) *
          ((1 / Real.sqrt 2 : ℂ) * (if a = 1 ∧ q1 = 1 then -1 else 1)) := by
        intro a
        rw [Finset.sum_eq_single p21]
        · rw [Finset.sum_eq_single p22]
          · simp
          · intro b2 _ hb2; simp [Ne.symm hb2]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro b1 _ hb1; refine Finset.sum_eq_zero fun b2 _ => ?_
          simp [Ne.symm hb1]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hinner]
      rw [Fin.sum_univ_two]
      fin_cases p1 <;> fin_cases q1 <;> simp [Prod.mk.injEq, hinv2] <;> norm_num
    · simp only [Prod.mk.injEq]
      have h2' : ¬(p21 = q21 ∧ p22 = q22) := fun ⟨a, b⟩ => h2 (Prod.ext a b)
      simp only [eq_false h2', and_false, ite_false]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 _ => ?_
      by_cases hp : p21 = b1 ∧ p22 = b2
      · rcases hp with ⟨rfl, rfl⟩
        simp only [eq_false h2', ite_false, mul_zero]
      · simp only [eq_false hp, ite_false, zero_mul]
  have hCS_herm : (cswapRegister n)ᴴ = cswapRegister n := by
    ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
    simp only [Matrix.conjTranspose_apply, cswapRegister, Matrix.of_apply]
    by_cases h1 : q1 = p1
    · subst h1
      by_cases hp1 : q1 = 1
      · subst hp1
        by_cases h : q21 = p22 ∧ q22 = p21
        · rcases h with ⟨h1', h2'⟩; subst h1'; subst h2'; simp
        · have h' : ¬(p21 = q22 ∧ p22 = q21) := fun ⟨a, b⟩ => h ⟨b.symm, a.symm⟩
          simp [h, h']
      · by_cases h : (q21, q22) = (p21, p22)
        · rw [h]; simp [hp1]
        · simp [hp1, h, Ne.symm h]
    · simp [h1, Ne.symm h1]
  have hCS_sq : cswapRegister n * cswapRegister n = 1 := by
    ext ⟨p1, p21, p22⟩ ⟨q1, q21, q22⟩
    simp only [Matrix.mul_apply, cswapRegister, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    by_cases h1 : p1 = q1
    · subst h1
      rw [Finset.sum_eq_single p1]
      · by_cases hp1 : p1 = 1
        · subst hp1
          rw [Finset.sum_eq_single p22]
          · rw [Finset.sum_eq_single p21]
            · by_cases h2 : p21 = q21 ∧ p22 = q22
              · rcases h2 with ⟨a, b⟩; subst a; subst b; simp
              · have h' : ¬(p22 = q22 ∧ p21 = q21) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
                simp [Prod.mk.injEq, h2, h']
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm ha]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [Finset.sum_eq_single p21]
          · rw [Finset.sum_eq_single p22]
            · by_cases h2 : (p21, p22) = (q21, q22) <;> simp [hp1, Prod.mk.injEq, h2]
            · intro b _ hb; simp [hp1, Ne.symm hb]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [hp1, Ne.symm ha]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro x _ hx; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [Prod.mk.injEq, h1, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hpx : p1 = x
      · subst hpx; simp [h1]
      · simp [hpx]
  have hST_herm : (swapTestCircuit n)ᴴ = swapTestCircuit n := by
    unfold swapTestCircuit
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH_herm, hCS_herm, Matrix.mul_assoc]
  have hST_unit : (swapTestCircuit n)ᴴ * swapTestCircuit n = 1 := by
    rw [hST_herm]
    unfold swapTestCircuit
    calc swapTestHadamard n * cswapRegister n * swapTestHadamard n *
          (swapTestHadamard n * cswapRegister n * swapTestHadamard n)
        = swapTestHadamard n * cswapRegister n * (swapTestHadamard n * swapTestHadamard n) *
            cswapRegister n * swapTestHadamard n := by simp only [Matrix.mul_assoc]
      _ = swapTestHadamard n * (cswapRegister n * cswapRegister n) * swapTestHadamard n := by
            rw [hH_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = swapTestHadamard n * swapTestHadamard n := by rw [hCS_sq, Matrix.mul_one]
      _ = 1 := hH_sq
  refine ⟨hcswap_eq, hST_herm, hST_unit, ?_⟩
  intro ψσ ψρ hσ hρ
  dsimp only
  set init : Fin 2 × (Fin n → Fin 2) × (Fin n → Fin 2) → ℂ :=
    fun p => if p.1 = 0 then ψσ p.2.1 * ψρ p.2.2 else 0
  have hstep1 : swapTestHadamard n *ᵥ init =
      fun p => (1 / Real.sqrt 2 : ℂ) * (ψσ p.2.1 * ψρ p.2.2) := by
    ext ⟨a, x, y⟩
    simp only [Matrix.mulVec, dotProduct, swapTestHadamard, init, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm ha']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b _ => ?_
      simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hstep2 : cswapRegister n *ᵥ (swapTestHadamard n *ᵥ init) =
      fun p => (1 / Real.sqrt 2 : ℂ) *
        (if p.1 = 1 then ψσ p.2.2 * ψρ p.2.1 else ψσ p.2.1 * ψρ p.2.2) := by
    rw [hstep1]
    ext ⟨a, x, y⟩
    simp only [Matrix.mulVec, dotProduct, cswapRegister, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · by_cases ha : a = 1
      · subst ha
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm ha']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp [ha]
          · intro b _ hb; simp [ha, Ne.symm hb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha, Ne.symm ha']
        · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hstep3 : ∀ x y : Fin n → Fin 2,
      (swapTestCircuit n *ᵥ init) (0, x, y) =
        (1 / 2 : ℂ) * (ψσ x * ψρ y + ψσ y * ψρ x) := by
    intro x y
    unfold swapTestCircuit
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep2]
    simp only [Matrix.mulVec, dotProduct, swapTestHadamard, Matrix.of_apply, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 2,
        (∑ x' : Fin n → Fin 2, ∑ y' : Fin n → Fin 2,
          (if (x, y) = (x', y') then (1 / Real.sqrt 2 : ℂ) * (if (0 : Fin 2) = 1 ∧ a = 1 then -1 else 1) else 0) *
          ((1 / Real.sqrt 2 : ℂ) * (if a = 1 then ψσ y' * ψρ x' else ψσ x' * ψρ y'))) =
        ((1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ)) *
          (if a = 1 then ψσ y * ψρ x else ψσ x * ψρ y) := by
      intro a
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp [mul_assoc]
        · intro y' _ hy'; simp [Ne.symm hy']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => ?_; simp [Ne.symm hx']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hinner]
    rw [Fin.sum_univ_two]
    have hinv2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
      rw [one_div, ← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [Fin.reduceEq, ↓reduceIte, hinv2]
    ring
  simp_rw [hstep3]
  have hterm : ∀ x y : Fin n → Fin 2,
      ‖(1 / 2 : ℂ) * (ψσ x * ψρ y + ψσ y * ψρ x)‖ ^ 2 =
        (1 / 4 : ℝ) * (‖ψσ x‖ ^ 2 * ‖ψρ y‖ ^ 2 + ‖ψσ y‖ ^ 2 * ‖ψρ x‖ ^ 2 +
          2 * (starRingEnd ℂ (ψσ x * ψρ y) * (ψσ y * ψρ x)).re) := by
    intro x y
    rw [norm_mul, mul_pow]
    have h14 : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [h14]
    congr 1
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, map_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re]
    have h1 : (starRingEnd ℂ (ψσ x * ψρ y) * (ψσ x * ψρ y)).re = ‖ψσ x‖ ^ 2 * ‖ψρ y‖ ^ 2 := by
      rw [← hsq, norm_mul, mul_pow]
    have h2 : (starRingEnd ℂ (ψσ y * ψρ x) * (ψσ y * ψρ x)).re = ‖ψσ y‖ ^ 2 * ‖ψρ x‖ ^ 2 := by
      rw [← hsq, norm_mul, mul_pow]
    have hcross : (starRingEnd ℂ (ψσ y * ψρ x) * (ψσ x * ψρ y)).re =
        (starRingEnd ℂ (ψσ x * ψρ y) * (ψσ y * ψρ x)).re := by
      have hc : starRingEnd ℂ (starRingEnd ℂ (ψσ x * ψρ y) * (ψσ y * ψρ x)) =
          starRingEnd ℂ (ψσ y * ψρ x) * (ψσ x * ψρ y) := by
        simp [map_mul, mul_comm]
      rw [← hc, Complex.conj_re]
    rw [h1, h2, hcross]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : (∑ x, ∑ y, ‖ψσ x‖ ^ 2 * ‖ψρ y‖ ^ 2) = 1 := by
    simp_rw [← Finset.mul_sum, hρ, mul_one, hσ]
  have hs2 : (∑ x, ∑ y, ‖ψσ y‖ ^ 2 * ‖ψρ x‖ ^ 2) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hρ, mul_one, hσ]
  have hs3 : (∑ x, ∑ y, 2 * (starRingEnd ℂ (ψσ x * ψρ y) * (ψσ y * ψρ x)).re) =
      2 * ‖∑ x, starRingEnd ℂ (ψσ x) * ψρ x‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have hsq : ‖∑ x, starRingEnd ℂ (ψσ x) * ψρ x‖ ^ 2 =
        ((∑ x, starRingEnd ℂ (ψσ x) * ψρ x) *
          starRingEnd ℂ (∑ y, starRingEnd ℂ (ψσ y) * ψρ y)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hs1, hs2, hs3]
  ring

end QatlibQuantumMachineLearning.Papers.IQGAN22
