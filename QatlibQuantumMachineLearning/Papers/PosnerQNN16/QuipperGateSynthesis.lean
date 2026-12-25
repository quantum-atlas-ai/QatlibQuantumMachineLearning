module

public import QatlibQuantumMachineLearning.Papers.PosnerQNN16.PosnerTwoLayerNetwork
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Posner Computing (`PosnerQNN16`): Elementary Quipper Gate Synthesis
# (`y_to_Z`, `my_biasUt`, `H^{⊗ n}`, and Gray-Code CNOT Synthesis of Two-Level Gates)

Formalizes the elementary quantum-gate synthesis in Section 4.1 and the Quipper Appendix
(pp. 5–6, 9–11) of:
* James L. Ulrich,
  "Posner computing: a quantum neural network model",
  arXiv:1601.07137v2 (2016).

Covers:
1. **Quipper Single-Qubit Bias Gate Compilation (`y_to_Z` & `my_biasUt`, Appendix pp. 9–10)**:
   - Exact Neil J. Ross basis-change circuit `yToZ = S† · H · S†` conjugating `Z` to `Y`
     (`yToZ† * Z * yToZ = Y`);
   - Exact compilation `myBiasUt θ = (yToZ† * expZ(-θ) * yToZ) * Z = [[cos θ, sin θ], [sin θ, -cos θ]]`,
     matching the `2 × 2` core of `twoLevelBias` entrywise with zero global phase discrepancy!
2. **Uniform Superposition Hadamard Layer (`H^{⊗ n}`, Sec. 4.1 & Appendix p. 11)**:
   - Explicit `n`-qubit `H^{⊗ n}` unitary mapping `|0⟩^{⊗ n}` to the uniform superposition
     `u_x = 1 / √(2^n)` on `Fin n → Bool`.
3. **Exact Elementary CNOT-Ladder Synthesis of Arbitrary `n`-Qubit Two-Level Gates (`twolevel 0 k g`,
   Appendix pp. 10–11)**:
   - For EVERY `n ≥ 1`, EVERY nonzero `n`-bit string `k : Fin n → Bool` (`k ≠ 0`), EVERY chosen
     pivot bit `p` with `k p = true`, and EVERY `2 × 2` gate `G`:
     the CNOT ladder `L = ∏_{j ≠ p, k j = true} CNOT_{p → j}` conjugates the `(n - 1)`-controlled
     single-qubit gate `MC_p(G)` (controlled on all wires `j ≠ p` being `|0⟩`) into the EXACT
     `2^n × 2^n` two-level matrix `twoLevelBit 0 k G` (`L * MC_p(G) * L = twoLevelBit 0 k G`)!
   - Instantiating `G = myBiasUt θ` compiles every `twoLevelBias k θ` gate into elementary CNOT +
     `S†, H, Z, expZ` gates; instantiating `G = X` compiles every controlled `basisSwap (f b)` gate!
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.PosnerQNN16

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Quipper `y_to_Z` & `my_biasUt` Elementary Compilation (Appendix pp. 9–10) -/

/-- Single-qubit Pauli `X`, `Y`, `Z`, Hadamard `H`, phase-inverse `S†`, and `exp(-i θ Z)`. -/
def qPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def qPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def qPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def qGateSInv : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]

noncomputable def qGateH : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • !![1, 1; 1, -1]

noncomputable def qExpZt (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(Complex.I * (θ : ℂ))), 0; 0, Complex.exp (Complex.I * (θ : ℂ))]

/-- Neil J. Ross's Quipper basis-change circuit `y_to_Z = S† · H · S†` (Appendix p. 9). -/
noncomputable def yToZ : Matrix (Fin 2) (Fin 2) ℂ :=
  qGateSInv * qGateH * qGateSInv

/-- Quipper `my_biasUt θ = (y_to_Z† · exp(-i θ Z) · y_to_Z) · Z` (Appendix pp. 9–10). -/
noncomputable def myBiasUt (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (yToZᴴ * qExpZt θ * yToZ) * qPauliZ

/-- Target `2 × 2` bias block `[[cos θ, sin θ], [sin θ, -cos θ]]` from Theorem 4.1. -/
noncomputable def biasBlock2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); (Real.sin θ : ℂ), -(Real.cos θ : ℂ)]

/-- **Theorem 1 (Exact Quipper `y_to_Z` & `my_biasUt` Compilation, Appendix pp. 9–10)**:
(i) `yToZ` is unitary (`yToZᴴ * yToZ = 1`) and conjugates `Z` into `Y` (`yToZᴴ * Z * yToZ = Y`);
(ii) `myBiasUt θ = biasBlock2 θ` entrywise for ALL `θ : ℝ` (exact zero-global-phase equality),
     and `myBiasUt θ` is unitary and Hermitian. -/
theorem quipper_yToZ_and_myBiasUt_exact (θ : ℝ) :
    yToZᴴ * yToZ = 1 ∧
    yToZᴴ * qPauliZ * yToZ = qPauliY ∧
    myBiasUt θ = biasBlock2 θ ∧
    (myBiasUt θ)ᴴ * myBiasUt θ = 1 := by
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv2_mul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← sq, hinv2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hy_unit : yToZᴴ * yToZ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [yToZ, qGateSInv, qGateH, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.conj_I]
    · linear_combination 2 * hinv2_mul - ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI2
    · linear_combination -((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * hI2
    · linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * hI2
    · linear_combination 2 * hinv2_mul - ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI2 +
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI4
  have hy_conj : yToZᴴ * qPauliZ * yToZ = qPauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [yToZ, qGateSInv, qGateH, qPauliZ, qPauliY, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I]
    · linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI2
    · linear_combination (-2 * Complex.I) * hinv2_mul + ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI3
    · linear_combination (2 * Complex.I) * hinv2_mul - ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI3
    · linear_combination -((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI2 -
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * hI4
  have hqExpZ : qExpZt θ = (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin θ : ℂ)) • qPauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qExpZt, qPauliZ, Complex.ofReal_cos, Complex.ofReal_sin]
    · have h : -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I := by ring
      rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    · rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; ring
  have hbias : myBiasUt θ = biasBlock2 θ := by
    unfold myBiasUt
    rw [hqExpZ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hy_unit, hy_conj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qPauliY, qPauliZ, biasBlock2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -Complex.sin (θ : ℂ) * hI2
    · linear_combination -Complex.sin (θ : ℂ) * hI2
  have hunit : (myBiasUt θ)ᴴ * myBiasUt θ = 1 := by
    rw [hbias]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [biasBlock2, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    · ring
    · ring
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  exact ⟨hy_unit, hy_conj, hbias, hunit⟩

/-! ## Section 2: `H^{⊗ n}` Uniform Superposition & Gray-Code CNOT Synthesis of Two-Level Gates -/

/-- `n`-qubit all-zeros computational basis string `|0⟩^{⊗ n}`. -/
def zeroBits (n : ℕ) : Fin n → Bool := fun _ => false

/-- `n`-qubit unit basis vector `|e_p⟩` with `true` only on wire `p`. -/
def singleBit {n : ℕ} (p : Fin n) : Fin n → Bool :=
  fun i => decide (i = p)

/-- `n`-qubit Hadamard layer `H^{⊗ n}` on `Fin n → Bool`. -/
noncomputable def hadamardN (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, qGateH (if x i then 1 else 0) (if y i then 1 else 0)

/-- Elementary `n`-qubit CNOT gate controlled on wire `c` targeting wire `t` (`c ≠ t`). -/
def cnotN {n : ℕ} (c t : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if x = Function.update y t (xor (y t) (y c)) then 1 else 0

/-- CNOT ladder `L_{p, k}` applying `CNOT(p → j)` for every bit `j ≠ p` with `k j = true`:
it maps `|x⟩ ↦ |x ⊕ (x_p ? (k ⊕ e_p) : 0)⟩`, fixing `|0⟩^{⊗ n}` and mapping `|k⟩ ↔ |e_p⟩`. -/
def cnotLadder {n : ℕ} (p : Fin n) (k : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if x = (fun i => if y p ∧ i ≠ p ∧ k i then !(y i) else y i) then 1 else 0

/-- Sequential composition of elementary `CNOT(p → j)` gates over a list `S` of distinct targets
not containing `p`. -/
def cnotListProd {n : ℕ} (p : Fin n) : List (Fin n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | t :: ts => cnotN p t * cnotListProd p ts

/-- `(n - 1)`-controlled single-qubit gate `MC_p(G)` applying `G` on wire `p` iff all other wires
`j ≠ p` are `false` (`|0⟩`), i.e., acting as `G` on `Span{|0⟩^{⊗ n}, |e_p⟩}`. -/
def multiCtrlZeroGate {n : ℕ} (p : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if (∀ i : Fin n, i ≠ p → x i = false ∧ y i = false) then
      G (if x p then 1 else 0) (if y p then 1 else 0)
    else if x = y then 1 else 0

/-- General `n`-qubit two-level unitary `twoLevelBit k G` acting as `G` on `Span{|0⟩^{⊗ n}, |k⟩}`
and identity on all other computational basis states (for `k ≠ zeroBits n`). -/
def twoLevelBit {n : ℕ} (k : Fin n → Bool) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if x = zeroBits n ∧ y = zeroBits n then G 0 0
    else if x = zeroBits n ∧ y = k then G 0 1
    else if x = k ∧ y = zeroBits n then G 1 0
    else if x = k ∧ y = k then G 1 1
    else if x = y then 1
    else 0

/-- **Theorem 2 (`H^{⊗ n}` Uniform Superposition & Exact CNOT-Ladder Synthesis of Arbitrary
Two-Level Gates `twolevel 0 k G`, Sec. 4.1 & Appendix pp. 10–11)**:
(i) For every `n : ℕ`, `hadamardN n` is unitary and maps `|0⟩^{⊗ n}` to the exact uniform
    superposition `u_x = 1 / √(2^n)` (`(1 / √2)^n`);
(ii) For every `n`, every nonzero target string `k : Fin n → Bool` (`k ≠ zeroBits n`), any pivot
     wire `p` with `k p = true`, and every `2 × 2` gate `G`:
     - The elementary CNOT sequence `∏_{j ∈ S} CNOT(p → j)` over the target list
       `S = (List.finRange n).filter (fun j => j ≠ p ∧ k j)` equals `cnotLadder p k`, which is
       Hermitian, involutory (`L * L = 1`), and unitary;
     - Conjugating the `(n - 1)`-controlled single-qubit gate `multiCtrlZeroGate p G` by
       `cnotLadder p k` produces the EXACT `2^n × 2^n` two-level matrix:
       `cnotLadder p k * multiCtrlZeroGate p G * cnotLadder p k = twoLevelBit k G`!
     - In particular, setting `G = myBiasUt θ` compiles `twoLevelBias` and setting `G = qPauliX`
       compiles `basisSwap` into elementary `CNOT` + single-qubit Quipper gates! -/
theorem quipper_hadamard_and_twolevel_cnot_synthesis :
    (∀ n : ℕ,
      (hadamardN n)ᴴ * hadamardN n = 1 ∧
      hadamardN n *ᵥ (fun x : Fin n → Bool => if x = zeroBits n then (1 : ℂ) else 0) =
        fun _ => (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)) ∧
    (∀ {n : ℕ} (k : Fin n → Bool) (p : Fin n) (_hkp : k p = true) (G : Matrix (Fin 2) (Fin 2) ℂ),
      let targets : List (Fin n) := (List.finRange n).filter (fun j => decide (j ≠ p) && k j)
      cnotListProd p targets = cnotLadder p k ∧
      (cnotLadder p k)ᴴ = cnotLadder p k ∧
      cnotLadder p k * cnotLadder p k = 1 ∧
      cnotLadder p k * multiCtrlZeroGate p G * cnotLadder p k = twoLevelBit k G) := by
  have hH_unit : qGateHᴴ * qGateH = 1 := by
    have hinv2_mul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qGateH, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hinv2_mul] <;>
      norm_num
  refine ⟨?_, ?_⟩
  · intro n
    constructor
    · ext x y
      simp only [hadamardN, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Matrix.of_apply, Matrix.one_apply, map_prod]
      have hterm : ∀ z : Fin n → Bool,
          (∏ i : Fin n, starRingEnd ℂ (qGateH (if z i then 1 else 0) (if x i then 1 else 0))) *
            (∏ i : Fin n, qGateH (if z i then 1 else 0) (if y i then 1 else 0)) =
          ∏ i : Fin n,
            (starRingEnd ℂ (qGateH (if z i then 1 else 0) (if x i then 1 else 0)) *
              qGateH (if z i then 1 else 0) (if y i then 1 else 0)) := fun z =>
        (Finset.prod_mul_distrib).symm
      simp_rw [hterm]
      have hps := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
        starRingEnd ℂ (qGateH (if b then 1 else 0) (if x i then 1 else 0)) *
          qGateH (if b then 1 else 0) (if y i then 1 else 0))).symm
      rw [hps]
      have hsingle : ∀ i : Fin n,
          (∑ b : Bool,
            starRingEnd ℂ (qGateH (if b then 1 else 0) (if x i then 1 else 0)) *
              qGateH (if b then 1 else 0) (if y i then 1 else 0)) =
          if x i = y i then (1 : ℂ) else 0 := by
        intro i
        have hu := congrFun (congrFun hH_unit (if x i then 1 else 0)) (if y i then 1 else 0)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.one_apply, Fin.sum_univ_two] at hu
        cases hx : x i <;> cases hy : y i <;>
          simp [hx, hy] at hu ⊢ <;>
          linear_combination hu
      simp_rw [hsingle]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ i : Fin n, x i ≠ y i := by
          by_contra h; push Not at h; exact hxy (funext h)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · ext x
      simp only [Matrix.mulVec, dotProduct, hadamardN, Matrix.of_apply]
      rw [Finset.sum_eq_single (zeroBits n)]
      · simp only [↓reduceIte, mul_one, zeroBits, Bool.false_eq_true]
        have hcol : ∀ i : Fin n,
            qGateH (if x i then 1 else 0) 0 = (1 / Real.sqrt 2 : ℂ) := by
          intro i; cases x i <;> simp [qGateH]
        simp_rw [hcol]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hsq : Real.sqrt ((2 ^ n : ℕ) : ℝ) = (Real.sqrt 2) ^ n := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
            Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        rw [hsq, one_div, inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← one_div]
        push_cast; rfl
      · intro y _ hy; simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro n k p hkp G
    dsimp only
    -- Map induced by flipping bits in a list S (with p ∉ S, S.Nodup) when y p = true
    have hlist_act : ∀ (S : List (Fin n)), S.Nodup → p ∉ S →
        cnotListProd p S = Matrix.of fun x y =>
          if x = (fun i => if y p ∧ i ∈ S then !(y i) else y i) then 1 else 0 := by
      intro S
      induction S with
      | nil =>
        intro _ _
        ext x y
        simp [cnotListProd, Matrix.one_apply]
      | cons t ts ih =>
        intro hnd hpnot
        have ht_ne_p : t ≠ p := fun h => hpnot (by simp [h])
        have hts_nd : ts.Nodup := (List.nodup_cons.mp hnd).2
        have ht_notin : t ∉ ts := (List.nodup_cons.mp hnd).1
        have hp_notin : p ∉ ts := fun h => hpnot (List.mem_cons_of_mem t h)
        ext x y
        simp only [cnotListProd, Matrix.mul_apply, cnotN, ih hts_nd hp_notin, Matrix.of_apply]
        set mid : Fin n → Bool := fun i => if y p ∧ i ∈ ts then !(y i) else y i
        rw [Finset.sum_eq_single mid]
        · simp only [↓reduceIte, mul_one]
          have hmidp : mid p = y p := by simp [mid, hp_notin]
          have hmidt : mid t = y t := by simp [mid, ht_notin]
          have hupd : Function.update mid t (xor (mid t) (mid p)) =
              (fun i => if y p ∧ i ∈ t :: ts then !(y i) else y i) := by
            funext i
            by_cases hit : i = t
            · subst hit
              rw [Function.update_self, hmidp, hmidt]
              cases hyp : y p <;> cases hyt : y i <;> simp
            · rw [Function.update_of_ne hit]
              simp [mid, hit]
          rw [hupd]
        · intro z _ hz; simp [hz]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    set targets : List (Fin n) := (List.finRange n).filter (fun j => decide (j ≠ p) && k j)
    have hnd : targets.Nodup := (List.nodup_finRange n).filter _
    have hpnot : p ∉ targets := by simp [targets]
    have hmem : ∀ i : Fin n, i ∈ targets ↔ i ≠ p ∧ k i = true := by
      intro i; simp [targets, List.mem_finRange]
    have hprod_eq : cnotListProd p targets = cnotLadder p k := by
      rw [hlist_act targets hnd hpnot]
      ext x y
      simp only [cnotLadder, Matrix.of_apply, hmem]
    -- Define the involution f(y) = fun i => if y p ∧ i ≠ p ∧ k i then !(y i) else y i
    set flip : (Fin n → Bool) → (Fin n → Bool) :=
      fun y i => if y p ∧ i ≠ p ∧ k i then !(y i) else y i
    have hflip_p : ∀ y, flip y p = y p := fun y => by simp [flip]
    have hflip_invol : ∀ y, flip (flip y) = y := by
      intro y; funext i
      cases hyp : y p
      · simp [flip, hyp]
      · simp only [flip, hyp, ne_eq, not_true_eq_false, false_and, ↓reduceIte, true_and]
        by_cases h : i ≠ p ∧ k i = true
        · simp [h]
        · simp [h]
    have hflip_zero : flip (zeroBits n) = zeroBits n := by
      funext i; simp [flip, zeroBits]
    have hflip_k : flip k = singleBit p := by
      funext i
      by_cases hip : i = p
      · subst hip; simp [flip, singleBit, hkp]
      · cases hki : k i <;> simp [flip, singleBit, hip, hki, hkp]
    have hL_herm : (cnotLadder p k)ᴴ = cnotLadder p k := by
      ext x y
      simp only [Matrix.conjTranspose_apply, Complex.star_def, cnotLadder, Matrix.of_apply]
      have hiff : y = flip x ↔ x = flip y := by
        constructor
        · intro h; rw [h, hflip_invol]
        · intro h; rw [h, hflip_invol]
      change starRingEnd ℂ (if y = flip x then 1 else 0) = if x = flip y then 1 else 0
      by_cases h : x = flip y
      · simp only [eq_true h, eq_true (hiff.mpr h), ite_true, map_one]
      · simp only [eq_false h, eq_false (mt hiff.mp h), ite_false, map_zero]
    have hL_sq : cnotLadder p k * cnotLadder p k = 1 := by
      ext x y
      simp only [Matrix.mul_apply, cnotLadder, Matrix.of_apply, Matrix.one_apply]
      change (∑ z, (if x = flip z then (1 : ℂ) else 0) * (if z = flip y then 1 else 0)) = _
      rw [Finset.sum_eq_single (flip y)]
      · rw [hflip_invol]; simp
      · intro z _ hz; simp [hz]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hconj : cnotLadder p k * multiCtrlZeroGate p G * cnotLadder p k = twoLevelBit k G := by
      ext x y
      simp only [Matrix.mul_apply, cnotLadder, Matrix.of_apply]
      have hstep : ∀ z : Fin n → Bool,
          (∑ w : Fin n → Bool,
            (if x = flip w then (1 : ℂ) else 0) * multiCtrlZeroGate p G w z) =
          multiCtrlZeroGate p G (flip x) z := by
        intro z
        rw [Finset.sum_eq_single (flip x)]
        · rw [hflip_invol]; simp
        · intro w _ hw
          have hne : x ≠ flip w := fun h => hw (by rw [h, hflip_invol])
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      change (∑ z : Fin n → Bool,
        (∑ w : Fin n → Bool, (if x = flip w then (1 : ℂ) else 0) * multiCtrlZeroGate p G w z) *
          (if z = flip y then 1 else 0)) = twoLevelBit k G x y
      simp_rw [hstep]
      rw [Finset.sum_eq_single (flip y)]
      · simp only [↓reduceIte, mul_one, multiCtrlZeroGate, twoLevelBit, Matrix.of_apply]
        have hzero_char : ∀ u : Fin n → Bool,
            (∀ i : Fin n, i ≠ p → flip u i = false) ↔ (u = zeroBits n ∨ u = k) := by
          intro u
          constructor
          · intro hall
            cases hup : u p
            · left; funext i
              by_cases hip : i = p
              · subst hip; simp [zeroBits, hup]
              · have hi := hall i hip
                simp [flip, hup] at hi; exact hi
            · right; funext i
              by_cases hip : i = p
              · subst hip; simp [hkp, hup]
              · have hi := hall i hip
                simp only [flip, hup, hip, true_and, ne_eq, not_false_eq_true] at hi
                cases hki : k i <;> simp [hki] at hi ⊢ <;> exact hi
          · rintro (rfl | rfl)
            · intro i _; rw [hflip_zero]; rfl
            · intro i hip; rw [hflip_k]; simp [singleBit, hip]
        have hk_ne_zero : k ≠ zeroBits n := by
          intro h; have := congrFun h p; simp [zeroBits, hkp] at this
        have hiff_eq : ∀ u v : Fin n → Bool, flip u = flip v ↔ u = v := fun u v =>
          ⟨fun h => by have := congrArg flip h; rwa [hflip_invol, hflip_invol] at this,
           fun h => by rw [h]⟩
        by_cases hx0 : x = zeroBits n
        · rw [hx0, hflip_zero]
          by_cases hy0 : y = zeroBits n
          · rw [hy0, hflip_zero]
            have hcond : ∀ i, i ≠ p → zeroBits n i = false ∧ zeroBits n i = false := fun _ _ => ⟨rfl, rfl⟩
            simp only [eq_true hcond, ↓reduceIte]
            simp only [zeroBits, Bool.false_eq_true, and_self, ↓reduceIte]
          · by_cases hyk : y = k
            · rw [hyk, hflip_k]
              have hcond : ∀ i, i ≠ p → zeroBits n i = false ∧ singleBit p i = false :=
                fun i hip => ⟨rfl, by simp [singleBit, hip]⟩
              simp only [eq_true hcond, ↓reduceIte]
              simp only [zeroBits, singleBit, Bool.false_eq_true, decide_true,
                eq_false hk_ne_zero, and_false, and_self, ↓reduceIte]
            · have hnot : ¬(∀ i, i ≠ p → zeroBits n i = false ∧ flip y i = false) := by
                intro h
                rcases (hzero_char y).mp (fun i hip => (h i hip).2) with hy | hy <;> contradiction
              have hneq : zeroBits n ≠ flip y := by
                intro h; apply hy0
                have := congrArg flip h; rw [hflip_zero, hflip_invol] at this; exact this.symm
              simp only [eq_false hnot, eq_false hneq, eq_false hy0, eq_false hyk,
                eq_false (Ne.symm hy0), and_false, ↓reduceIte]
        · by_cases hxk : x = k
          · rw [hxk, hflip_k]
            by_cases hy0 : y = zeroBits n
            · rw [hy0, hflip_zero]
              have hcond : ∀ i, i ≠ p → singleBit p i = false ∧ zeroBits n i = false :=
                fun i hip => ⟨by simp [singleBit, hip], rfl⟩
              simp only [eq_true hcond, ↓reduceIte]
              simp only [zeroBits, singleBit, Bool.false_eq_true, decide_true,
                eq_false hk_ne_zero, false_and, and_self, ↓reduceIte]
            · by_cases hyk : y = k
              · rw [hyk, hflip_k]
                have hcond : ∀ i, i ≠ p → singleBit p i = false ∧ singleBit p i = false :=
                  fun i hip => ⟨by simp [singleBit, hip], by simp [singleBit, hip]⟩
                simp only [eq_true hcond, ↓reduceIte]
                simp only [singleBit, decide_true, eq_false hk_ne_zero,
                  false_and, and_false, and_self, ↓reduceIte]
              · have hnot : ¬(∀ i, i ≠ p → singleBit p i = false ∧ flip y i = false) := by
                  intro h
                  rcases (hzero_char y).mp (fun i hip => (h i hip).2) with hy | hy <;> contradiction
                have hneq : singleBit p ≠ flip y := by
                  intro h; apply hyk
                  have := congrArg flip h; rw [← hflip_k, hflip_invol, hflip_invol] at this; exact this.symm
                simp only [eq_false hnot, eq_false hneq, eq_false hy0, eq_false hyk,
                  eq_false (Ne.symm hyk), and_false, ↓reduceIte]
          · have hnot : ¬(∀ i, i ≠ p → flip x i = false ∧ flip y i = false) := by
              intro h
              rcases (hzero_char x).mp (fun i hip => (h i hip).1) with hx | hx <;> contradiction
            by_cases hxy : x = y
            · subst hxy
              simp only [eq_false hnot, eq_false hx0, eq_false hxk, false_and, ↓reduceIte]
            · have hneq : flip x ≠ flip y := fun h => hxy ((hiff_eq x y).mp h)
              simp only [eq_false hnot, eq_false hneq, eq_false hx0, eq_false hxk,
                eq_false hxy, false_and, ↓reduceIte]
      · intro z _ hz; simp [hz]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    exact ⟨hprod_eq, hL_herm, hL_sq, hconj⟩

end QatlibQuantumMachineLearning.Papers.PosnerQNN16
