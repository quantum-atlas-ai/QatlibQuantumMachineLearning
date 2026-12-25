/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.EQGAN21.SwapTestAndModeCollapse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Hardware-Compiled Destructive Swap Test (Fig. 9), CZ Phase-Error Mitigation & Rank-4 Entangling Gate `G(θ)` (Eq. (10), Fig. 10)

Companion module to `QatlibQuantumMachineLearning.Papers.EQGAN21.SwapTestAndModeCollapse`,
closing the `circuit` boundary of:
* Murphy Yuezhen Niu, Alexander Zlokapa, Michael Broughton, Sergio Boixo, Masoud Mohseni,
  Vadim Smelyanskyi, and Hartmut Neven,
  "Entangling Quantum Generative Adversarial Networks", arXiv:2105.00080v2 (2021) / PRL 128, 220505 (2022).

## Main Results
1. **Native Sycamore `CZ`-Compiled `CNOT` & Single-Qubit `R_z` Phase-Error Mitigation (Supplement p. 8)**:
   - Proves `cnotMat = (I ⊗ H) * czMat * (I ⊗ H)` (exact decomposition of `CNOT` into the native
     `CZ` gate and target Hadamards) and unitarity of `H`, `CZ`, `CNOT`.
   - Proves exact single-qubit `Z`-rotation phase-error cancellation: for any unknown `CZ` phase
     errors `φ₁, φ₂ ∈ ℝ`, appending `R_z(-φ₁) ⊗ R_z(-φ₂)` immediately after
     `(R_z(φ₁) ⊗ R_z(φ₂)) * CZ` recovers the ideal `CZ` gate identically.
2. **Exact Ancilla-Free Destructive Swap Test for Arbitrary `n`-Qubit States (Fig. 9, Supplement p. 8)**:
   - Formalizes the `2n`-qubit Bell-basis destructive swap-test circuit (`destructiveSwapAmp`):
     applies pairwise `CNOT` (control on register 2, target on register 1, matching Fig. 9) followed
     by `H` on register 2, then measures all `2n` qubits in the computational basis `(a, b)` and
     computes the classical parity bit `parityBit a b = (∑_j (a_j ∧ b_j)) mod 2`.
   - Proves for EVERY `n : ℕ` (including `n = 3` of Fig. 9) and EVERY normalized `n`-qubit pure
     states `|ψ⟩, |ζ⟩` (`‖ψ‖² = ‖ζ‖² = 1`):
     - `∑_{a, b} (-1)^{a · b} |amp(a, b)|² = |⟨ψ | ζ⟩|² = pureFidelity ψ ζ`;
     - `Pr(parity = 0) = (1 + |⟨ψ | ζ⟩|²) / 2` and `Pr(parity = 1) = (1 - |⟨ψ | ζ⟩|²) / 2`,
       matching Eq. (7) at optimal discriminator angle `θ_d = π / 2` using **zero quantum ancillas**.
3. **Exact `CZ`-Compiled Decomposition of the Rank-4 Entangling Gate `G(θ)` (Eq. (10), Fig. 10, pp. 8–9)**:
   - Defines `entanglingGateG θ = diag(1, e^{-iθ}, e^{-iθ}, 1)` (Eq. (10)) and the literal Fig. 10
     two-`CZ` circuit `fig10Circuit θ` using `R_z(π/2) R_x(π/2) R_z(π/2)` (= `-i H`), `CZ`, `R_x(θ)`,
     `CZ`, and `R_z(π/2) R_x(π/2) R_z(π/2)`.
   - Proves `fig10HadBlock_eq_neg_I_hadamard`, exact unitarity & group law of `G(θ)`, and the
     exact circuit identity `fig10Circuit (-θ) = (-e^{i θ / 2}) • entanglingGateG θ` (and
     `fig10Circuit θ = (-e^{-i θ / 2}) • entanglingGateG (-θ)`), proving Fig. 10 implements `G(θ)`
     up to global phase using only two native `CZ` gates and single-qubit rotations.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.EQGAN21

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Single-Qubit Gates, `CZ`-Compiled `CNOT`, and `Z`-Phase Error Mitigation -/

/-- Single-qubit Hadamard gate `H = (1/√2) !![1, 1; 1, -1]` on `Fin 2`. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 1; 1, -1]

/-- Single-qubit `R_x(θ) = cos(θ/2) I - i sin(θ/2) X` on `Fin 2`. -/
noncomputable def rxMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Complex.I * (Real.sin (θ / 2) : ℂ));
     -(Complex.I * (Real.sin (θ / 2) : ℂ)), (Real.cos (θ / 2) : ℂ)]

/-- Single-qubit `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` on `Fin 2`. -/
noncomputable def rzMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))), 0;
     0, Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]

/-- Two-qubit Kronecker product on `Fin 4` (`00=0, 01=1, 10=2, 11=3`). -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => A ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
    B ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

/-- Native Sycamore `CZ = diag(1, 1, 1, -1)` gate on `Fin 4`. -/
def czMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- Standard `CNOT` (control = qubit 0, target = qubit 1) on `Fin 4`. -/
def cnotMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

private lemma sqrt2_sq_complex : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma inv_sqrt2_sq_complex :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, h]
  norm_num

/-- Hadamard is Hermitian and unitary (`Hᴴ = H`, `H * H = 1`). -/
theorem hadamardMat_herm_unitary :
    hadamardMatᴴ = hadamardMat ∧ hadamardMat * hadamardMat = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [sqrt2_sq_complex]

/-- `R_z(θ)` group law and unitarity. -/
theorem rzMat_mul_and_unitary (θ φ : ℝ) :
    rzMat θ * rzMat φ = rzMat (θ + φ) ∧
    (rzMat θ)ᴴ * rzMat θ = 1 ∧ rzMat θ * (rzMat θ)ᴴ = 1 := by
  have hmul : ∀ a b : ℝ, rzMat a * rzMat b = rzMat (a + b) := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rzMat, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← Complex.exp_add]; congr 1; ring
    · rw [← Complex.exp_add]; congr 1; ring
  have hdag : ∀ a : ℝ, (rzMat a)ᴴ = rzMat (-a) := by
    intro a
    have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    have hs1 : star (Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((-a) / 2 : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal, hconj2]; ring
    have hs2 : star (Complex.exp (-(Complex.I * ((a / 2 : ℝ) : ℂ)))) =
        Complex.exp (-(Complex.I * (((-a) / 2 : ℝ) : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal, hconj2]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rzMat, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.mk_zero, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, hs1, hs2]
  have h0 : rzMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rzMat]
  refine ⟨hmul θ φ, ?_, ?_⟩
  · rw [hdag θ, hmul (-θ) θ, neg_add_cancel, h0]
  · rw [hdag θ, hmul θ (-θ), add_neg_cancel, h0]

/-- Kronecker product multiplication `(A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD)` on `Fin 4`. -/
private lemma kron2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

/-- **Theorem (Supplement p. 8 `CZ`-Compiled `CNOT` & Single-Qubit `R_z` Error Mitigation)**:
1. `CNOT = (I ⊗ H) * CZ * (I ⊗ H)` holds identically on `Fin 4` (with `CZ` and `CNOT` unitary);
2. For any unknown `CZ` phase-error angles `φ₁, φ₂ ∈ ℝ`, appending `R_z(-φ₁) ⊗ R_z(-φ₂)` after
   the noisy gate `(R_z(φ₁) ⊗ R_z(φ₂)) * CZ` cancels the phase error identically and recovers `CZ`. -/
theorem supplement_p8_cnot_cz_decomp_and_phase_mitigation (φ₁ φ₂ : ℝ) :
    cnotMat = kron2 1 hadamardMat * czMat * kron2 1 hadamardMat ∧
    (czMatᴴ * czMat = 1 ∧ cnotMatᴴ * cnotMat = 1) ∧
    kron2 (rzMat (-φ₁)) (rzMat (-φ₂)) * (kron2 (rzMat φ₁) (rzMat φ₂) * czMat) = czMat := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cnotMat, czMat, kron2, hadamardMat, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_four] <;>
      ring_nf <;> simp [sqrt2_sq_complex]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [czMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cnotMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
  · rw [← Matrix.mul_assoc, kron2_mul, (rzMat_mul_and_unitary (-φ₁) φ₁).1,
      (rzMat_mul_and_unitary (-φ₂) φ₂).1]
    have h0 : rzMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rzMat]
    have h1 : kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kron2]
    simp [h0, h1]

/-! ## Section 2: Ancilla-Free Destructive Swap Test on Arbitrary `n`-Qubit States (Fig. 9) -/

/-- `n`-qubit computational basis bitstring `Fin n → Bool`. -/
abbrev BitStr (n : ℕ) := Fin n → Bool

/-- Bitwise XOR of two `n`-bit strings. -/
def bitXor {n : ℕ} (x y : BitStr n) : BitStr n :=
  fun j => xor (x j) (y j)

/-- Classical inner-product parity sign `(-1)^{a · b} ∈ {+1, -1}` (`1` if even overlap, `-1` if odd)
computed by the classical post-processing bit in Fig. 9 (Supplement p. 8). -/
def paritySign {n : ℕ} (a b : BitStr n) : ℝ :=
  ∏ j : Fin n, if a j && b j then (-1 : ℝ) else 1

/-- Boolean parity bit `a · b mod 2 ∈ Bool` (`false` = even / accept, `true` = odd / reject). -/
def parityBit {n : ℕ} (a b : BitStr n) : Bool :=
  (List.finRange n).foldl (fun acc j => xor acc (a j && b j)) false

/-- Post-circuit amplitude `⟨a, b | (I^{⊗ n} ⊗ H^{⊗ n}) · (∏_j CNOT_{bot_j → top_j}) |ψ⟩|ζ⟩`
of the ancilla-free destructive swap test (Fig. 9, Supplement p. 8) on two `n`-qubit states
`ψ, ζ : BitStr n → ℂ`. Applying `CNOT` with control `bot_j` and target `top_j` maps
`|x⟩|y⟩ ↦ |x ⊕ y⟩|y⟩`, and applying `H^{⊗ n}` to the second register maps
`|y⟩ ↦ 2^{-n/2} ∑_b (-1)^{b · y} |b⟩`, yielding exact amplitude
`2^{-n/2} ∑_y (-1)^{b · y} ψ(a ⊕ y) ζ(y)`. -/
noncomputable def destructiveSwapAmp {n : ℕ} (ψ ζ : BitStr n → ℂ) (a b : BitStr n) : ℂ :=
  ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) *
    ∑ y : BitStr n, (paritySign b y : ℂ) * ψ (bitXor a y) * ζ y

private lemma bitXor_invol {n : ℕ} (a y : BitStr n) : bitXor a (bitXor a y) = y := by
  funext j; unfold bitXor; cases a j <;> cases y j <;> rfl

private lemma bitXor_comm {n : ℕ} (x y : BitStr n) : bitXor x y = bitXor y x := by
  funext j; unfold bitXor; cases x j <;> cases y j <;> rfl

private lemma bitXor_assoc {n : ℕ} (x y z : BitStr n) :
    bitXor (bitXor x y) z = bitXor x (bitXor y z) := by
  funext j; unfold bitXor; cases x j <;> cases y j <;> cases z j <;> rfl

private lemma paritySign_comm {n : ℕ} (a b : BitStr n) : paritySign a b = paritySign b a := by
  unfold paritySign
  apply Finset.prod_congr rfl; intro j _
  cases a j <;> cases b j <;> rfl

private lemma paritySign_xor_right {n : ℕ} (a x y : BitStr n) :
    paritySign a (bitXor x y) = paritySign a x * paritySign a y := by
  unfold paritySign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _
  unfold bitXor
  cases a j <;> cases x j <;> cases y j <;> norm_num

private def boolSign (b : Bool) : ℝ := if b then -1 else 1

private lemma paritySign_eq_ite_parityBit {n : ℕ} (a b : BitStr n) :
    paritySign a b = if parityBit a b then -1 else 1 := by
  have hfold : ∀ (l : List (Fin n)) (init : Bool),
      boolSign (l.foldl (fun acc j => xor acc (a j && b j)) init) =
        boolSign init * (l.map (fun j => boolSign (a j && b j))).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons j rest ih =>
      intro init
      rw [List.foldl_cons, List.map_cons, List.prod_cons, ih (xor init (a j && b j)), ← mul_assoc]
      congr 1
      cases init <;> cases a j <;> cases b j <;> simp [boolSign]
  change paritySign a b = boolSign (parityBit a b)
  unfold parityBit paritySign
  rw [hfold (List.finRange n) false]
  simp only [boolSign, Bool.false_eq_true, ite_false, one_mul]
  have hnodup : ((List.finRange n : List (Fin n)) : Multiset (Fin n)).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_finRange n)
  have huniv : (Finset.univ : Finset (Fin n)) = ⟨(List.finRange n : Multiset (Fin n)), hnodup⟩ := by
    ext j; simp
  rw [huniv, Finset.prod_mk, Multiset.map_coe, Multiset.prod_coe]

/-- Walsh-Hadamard orthogonality on `BitStr n`:
`∑_{b : BitStr n} (-1)^{b · c} = if c = 0 then 2^n else 0`. -/
private lemma sum_paritySign_eq {n : ℕ} (c : BitStr n) :
    (∑ b : BitStr n, (paritySign b c : ℂ)) = if c = fun _ => false then ((2 : ℝ) ^ n : ℂ) else 0 := by
  have hfactor : (∑ b : BitStr n, (paritySign b c : ℂ)) =
      ∏ j : Fin n, ((1 : ℂ) + (if c j then (-1 : ℂ) else 1)) := by
    have hterm : ∀ b : BitStr n,
        (paritySign b c : ℂ) = ∏ j : Fin n, (if b j && c j then (-1 : ℂ) else 1) := by
      intro b
      unfold paritySign
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl; intro j _
      cases b j <;> cases c j <;> simp
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (j : Fin n) (bj : Bool) => if bj && c j then (-1 : ℂ) else 1)]
    apply Finset.prod_congr rfl; intro j _
    rw [Fintype.sum_bool]
    cases c j <;> simp [add_comm]
  rw [hfactor]
  by_cases hc : c = fun _ => false
  · simp only [hc, ite_true]
    have hprod : ∏ j : Fin n, ((1 : ℂ) + (if false = true then (-1 : ℂ) else 1)) =
        ∏ _j : Fin n, (2 : ℂ) := by
      apply Finset.prod_congr rfl; intro _ _; norm_num
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  · simp only [hc, ite_false]
    have hex : ∃ j : Fin n, c j = true := by
      by_contra hall
      apply hc; funext j
      cases hcj : c j
      · rfl
      · exact absurd ⟨j, hcj⟩ hall
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- **Theorem (Fig. 9 Ancilla-Free Destructive Swap Test Exactness for Arbitrary `n`-Qubit States)**:
For EVERY `n : ℕ` (including `n = 3` in Fig. 9) and EVERY pair of normalized `n`-qubit pure states
`|ψ⟩, |ζ⟩ : BitStr n → ℂ` (`ketNormSq ψ = 1`, `ketNormSq ζ = 1`):
1. **Total probability normalization**: `∑_{a, b} ‖destructiveSwapAmp ψ ζ a b‖² = 1`;
2. **Exact classical-parity expectation**:
   `∑_{a, b} paritySign a b * ‖destructiveSwapAmp ψ ζ a b‖² = pureFidelity ψ ζ = |⟨ψ | ζ⟩|²`;
3. **Exact even/odd classical-bit readout probabilities matching Eq. (7) at `θ_d = π / 2`**:
   - `Pr(parityBit = false) = (1 + |⟨ψ | ζ⟩|²) / 2`,
   - `Pr(parityBit = true)  = (1 - |⟨ψ | ζ⟩|²) / 2`. -/
theorem fig9_destructive_swap_test_exact {n : ℕ} (ψ ζ : BitStr n → ℂ)
    (hψ : ketNormSq ψ = 1) (hζ : ketNormSq ζ = 1) :
    (∑ a : BitStr n, ∑ b : BitStr n, ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 = 1) ∧
    (∑ a : BitStr n, ∑ b : BitStr n,
      paritySign a b * ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 = pureFidelity ψ ζ) ∧
    (∑ a : BitStr n, ∑ b : BitStr n,
      (if parityBit a b = false then ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 else 0) =
        (1 + pureFidelity ψ ζ) / 2) ∧
    (∑ a : BitStr n, ∑ b : BitStr n,
      (if parityBit a b = true then ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 else 0) =
        (1 - pureFidelity ψ ζ) / 2) := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_sq :
      (((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) =
        (((1 / ((2 : ℝ) ^ n) : ℝ) : ℂ)) := by
    have h : (1 / Real.sqrt ((2 : ℝ) ^ n)) * (1 / Real.sqrt ((2 : ℝ) ^ n)) = 1 / (2 : ℝ) ^ n := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt h2n_pos)]
    rw [← Complex.ofReal_mul, h]
  have hamp_sq : ∀ a b : BitStr n,
      ((‖destructiveSwapAmp ψ ζ a b‖ ^ 2 : ℝ) : ℂ) =
        (((1 / ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
          ∑ y : BitStr n, ∑ y' : BitStr n,
            (paritySign b (bitXor y y') : ℂ) *
              (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y') := by
    intro a b
    have hnormC : ((‖destructiveSwapAmp ψ ζ a b‖ ^ 2 : ℝ) : ℂ) =
        star (destructiveSwapAmp ψ ζ a b) * destructiveSwapAmp ψ ζ a b := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnormC]
    unfold destructiveSwapAmp
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      show (star (∑ y : BitStr n, (paritySign b y : ℂ) * ψ (bitXor a y) * ζ y) *
          ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
          (((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) *
            ∑ y' : BitStr n, (paritySign b y' : ℂ) * ψ (bitXor a y') * ζ y') =
        (((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
          (star (∑ y : BitStr n, (paritySign b y : ℂ) * ψ (bitXor a y) * ζ y) *
            ∑ y' : BitStr n, (paritySign b y' : ℂ) * ψ (bitXor a y') * ζ y') by ring,
      hinv_sq]
    congr 1
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y' _
    have hs_p : star ((paritySign b y : ℂ)) = (paritySign b y : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [star_mul, star_mul, hs_p, paritySign_xor_right, Complex.ofReal_mul]
    ring
  have hnorm_sum : ∀ v : BitStr n → ℂ, (∑ x : BitStr n, star (v x) * v x) = (ketNormSq v : ℂ) := by
    intro v
    unfold ketNormSq
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcancel : (((1 / ((2 : ℝ) ^ n) : ℝ) : ℂ)) * ((2 : ℝ) ^ n : ℂ) = 1 := by
    have hne : ((2 : ℝ) ^ n : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h2n_pos
    push_cast; field_simp [hne]
  -- (1) Total normalization
  have htotal : ∑ a : BitStr n, ∑ b : BitStr n, ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp_rw [Complex.ofReal_sum, hamp_sq, ← Finset.mul_sum]
    have hinner : ∀ a : BitStr n,
        (∑ b : BitStr n, ∑ y : BitStr n, ∑ y' : BitStr n,
          (paritySign b (bitXor y y') : ℂ) *
            (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y')) =
        ((2 : ℝ) ^ n : ℂ) * ∑ y : BitStr n,
          (star (ψ (bitXor a y)) * ψ (bitXor a y)) * (star (ζ y) * ζ y) := by
      intro a
      rw [Finset.sum_comm]
      have hswap : ∀ y : BitStr n,
          (∑ b : BitStr n, ∑ y' : BitStr n,
            (paritySign b (bitXor y y') : ℂ) *
              (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y')) =
          ∑ y' : BitStr n,
            (∑ b : BitStr n, (paritySign b (bitXor y y') : ℂ)) *
              (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y') := by
        intro y
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y' _
        rw [Finset.sum_mul]
      simp_rw [hswap, sum_paritySign_eq]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      have hzero_iff : ∀ y' : BitStr n, (bitXor y y' = fun _ => false) ↔ y' = y := by
        intro y'
        constructor
        · intro h; funext j
          have hj := congrArg (fun f => f j) h
          unfold bitXor at hj
          cases hy : y j <;> cases hy' : y' j <;> simp [hy, hy'] at hj ⊢
        · intro h; subst h; funext j; unfold bitXor; cases y' j <;> rfl
      have hterm : ∀ y' : BitStr n,
          (if bitXor y y' = fun _ => false then ((2 : ℝ) ^ n : ℂ) else 0) *
            (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y') =
          if y' = y then
            ((2 : ℝ) ^ n : ℂ) * ((star (ψ (bitXor a y)) * ψ (bitXor a y)) * (star (ζ y) * ζ y))
          else 0 := by
        intro y'
        by_cases hy : y' = y
        · subst hy; simp [(hzero_iff y').mpr rfl]; ring
        · simp [hy, mt (hzero_iff y').mp hy]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ y]
      simp
    simp_rw [hinner]
    rw [← Finset.mul_sum, ← mul_assoc, hcancel, one_mul]
    rw [Finset.sum_comm]
    have hshift : ∀ y : BitStr n,
        ∑ a : BitStr n, (star (ψ (bitXor a y)) * ψ (bitXor a y)) * (star (ζ y) * ζ y) =
          (ketNormSq ψ : ℂ) * (star (ζ y) * ζ y) := by
      intro y
      rw [← Finset.sum_mul]
      congr 1
      let e : BitStr n ≃ BitStr n :=
        { toFun := fun a => bitXor a y
          invFun := fun a => bitXor a y
          left_inv := fun a => by dsimp only; rw [bitXor_comm, bitXor_comm a y, bitXor_invol]
          right_inv := fun a => by dsimp only; rw [bitXor_comm, bitXor_comm a y, bitXor_invol] }
      change ∑ i : BitStr n, star (ψ (e i)) * ψ (e i) = (ketNormSq ψ : ℂ)
      rw [Equiv.sum_comp e (fun x => star (ψ x) * ψ x)]
      exact hnorm_sum ψ
    simp_rw [hshift, ← Finset.mul_sum, hnorm_sum ζ, hψ, hζ]
    norm_num
  -- (2) Exact classical-parity expectation = |⟨ψ|ζ⟩|²
  have hparity : ∑ a : BitStr n, ∑ b : BitStr n,
      paritySign a b * ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 = pureFidelity ψ ζ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, hamp_sq]
    have hinner : ∀ a : BitStr n,
        (∑ b : BitStr n, (paritySign a b : ℂ) * ((((1 / ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
          ∑ y : BitStr n, ∑ y' : BitStr n,
            (paritySign b (bitXor y y') : ℂ) *
              (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y'))) =
        (((1 / ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
          ∑ y : BitStr n, ∑ y' : BitStr n,
            (∑ b : BitStr n, (paritySign b (bitXor a (bitXor y y')) : ℂ)) *
              (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y') := by
      intro a
      have hre : ∀ b : BitStr n,
          (paritySign a b : ℂ) * ((((1 / ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
            ∑ y : BitStr n, ∑ y' : BitStr n,
              (paritySign b (bitXor y y') : ℂ) *
                (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y')) =
          (((1 / ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
            ∑ y : BitStr n, ∑ y' : BitStr n,
              (paritySign b (bitXor a (bitXor y y')) : ℂ) *
                (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y') := by
        intro b
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y' _
        rw [paritySign_xor_right b a (bitXor y y'), paritySign_comm b a, Complex.ofReal_mul]
        ring
      simp_rw [hre, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y' _
      rw [Finset.sum_mul]
    simp_rw [hinner, sum_paritySign_eq]
    rw [← Finset.mul_sum]
    have hswap1 :
        (∑ a : BitStr n, ∑ y : BitStr n, ∑ y' : BitStr n,
          (if bitXor a (bitXor y y') = fun _ => false then ((2 : ℝ) ^ n : ℂ) else 0) *
            (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y')) =
        ∑ y : BitStr n, ∑ y' : BitStr n, ∑ a : BitStr n,
          (if bitXor a (bitXor y y') = fun _ => false then ((2 : ℝ) ^ n : ℂ) else 0) *
            (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y') := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
    rw [hswap1]
    have ha_eval : ∀ y y' : BitStr n,
        (∑ a : BitStr n,
          (if bitXor a (bitXor y y') = fun _ => false then ((2 : ℝ) ^ n : ℂ) else 0) *
            (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y')) =
        ((2 : ℝ) ^ n : ℂ) * ((star (ψ y') * ζ y') * (star (ζ y) * ψ y)) := by
      intro y y'
      have ha_iff : ∀ a : BitStr n, (bitXor a (bitXor y y') = fun _ => false) ↔ a = bitXor y y' := by
        intro a
        constructor
        · intro h; funext j
          have hj := congrArg (fun f => f j) h
          unfold bitXor at hj ⊢
          cases ha : a j <;> cases hy : y j <;> cases hy' : y' j <;> simp [ha, hy, hy'] at hj ⊢
        · intro h; subst h; funext j; unfold bitXor; cases y j <;> cases y' j <;> rfl
      have hterm : ∀ a : BitStr n,
          (if bitXor a (bitXor y y') = fun _ => false then ((2 : ℝ) ^ n : ℂ) else 0) *
            (star (ψ (bitXor a y)) * star (ζ y) * ψ (bitXor a y') * ζ y') =
          if a = bitXor y y' then
            ((2 : ℝ) ^ n : ℂ) * ((star (ψ y') * ζ y') * (star (ζ y) * ψ y))
          else 0 := by
        intro a
        by_cases ha : a = bitXor y y'
        · subst ha
          have h1 : bitXor (bitXor y y') y = y' := by
            funext j; unfold bitXor; cases y j <;> cases y' j <;> rfl
          have h2 : bitXor (bitXor y y') y' = y := by
            funext j; unfold bitXor; cases y j <;> cases y' j <;> rfl
          simp [(ha_iff _).mpr rfl, h1, h2]; ring
        · simp [ha, mt (ha_iff a).mp ha]
      simp_rw [hterm]
      simp
    simp_rw [ha_eval, ← Finset.mul_sum]
    rw [← mul_assoc, hcancel, one_mul]
    have hfactor :
        (∑ y : BitStr n, ∑ y' : BitStr n, (star (ψ y') * ζ y') * (star (ζ y) * ψ y)) =
          innerProd ψ ζ * star (innerProd ψ ζ) := by
      have hstar_ip : (∑ y : BitStr n, star (ζ y) * ψ y) = star (innerProd ψ ζ) := by
        unfold innerProd; rw [star_sum]
        apply Finset.sum_congr rfl; intro y _; rw [star_mul, star_star, mul_comm]
      have hinner_ip : ∀ y : BitStr n,
          (∑ y' : BitStr n, (star (ψ y') * ζ y') * (star (ζ y) * ψ y)) =
            innerProd ψ ζ * (star (ζ y) * ψ y) := fun y => by
        rw [← Finset.sum_mul]; rfl
      simp_rw [hinner_ip, ← Finset.mul_sum, hstar_ip]
    rw [hfactor]
    unfold pureFidelity
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- (3) Even / odd classical parity probabilities
  have heven : ∑ a : BitStr n, ∑ b : BitStr n,
      (if parityBit a b = false then ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 else 0) =
        (1 + pureFidelity ψ ζ) / 2 := by
    have hcomb : ∀ a b : BitStr n,
        (if parityBit a b = false then ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 else 0) =
          (1 / 2 : ℝ) * (‖destructiveSwapAmp ψ ζ a b‖ ^ 2 +
            paritySign a b * ‖destructiveSwapAmp ψ ζ a b‖ ^ 2) := by
      intro a b
      rw [paritySign_eq_ite_parityBit]
      cases parityBit a b
      · simp; ring
      · simp
    simp_rw [hcomb, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [htotal, hparity]; ring
  have hodd : ∑ a : BitStr n, ∑ b : BitStr n,
      (if parityBit a b = true then ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 else 0) =
        (1 - pureFidelity ψ ζ) / 2 := by
    have hcomb : ∀ a b : BitStr n,
        (if parityBit a b = true then ‖destructiveSwapAmp ψ ζ a b‖ ^ 2 else 0) =
          (1 / 2 : ℝ) * (‖destructiveSwapAmp ψ ζ a b‖ ^ 2 -
            paritySign a b * ‖destructiveSwapAmp ψ ζ a b‖ ^ 2) := by
      intro a b
      rw [paritySign_eq_ite_parityBit]
      cases parityBit a b
      · simp
      · simp; ring
    simp_rw [hcomb, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [htotal, hparity]; ring
  exact ⟨htotal, hparity, heven, hodd⟩

/-! ## Section 3: Rank-4 Entangling Gate `G(θ)` (Eq. (10)) & Fig. 10 Two-`CZ` Compilation -/

/-- Rank-4 two-qubit entangling gate `G(θ) = diag(1, e^{-iθ}, e^{-iθ}, 1)` (Eq. (10), p. 8). -/
noncomputable def entanglingGateG (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, Complex.exp (-(Complex.I * (θ : ℂ))), 0, 0;
     0, 0, Complex.exp (-(Complex.I * (θ : ℂ))), 0;
     0, 0, 0, 1]

/-- Single-qubit gate sequence `R_z(π/2) · R_x(π/2) · R_z(π/2)` appearing on both sides of Fig. 10. -/
noncomputable def fig10HadBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  rzMat (Real.pi / 2) * rxMat (Real.pi / 2) * rzMat (Real.pi / 2)

/-- Literal Fig. 10 two-`CZ` circuit (Supplement p. 9):
`(I ⊗ (R_z(π/2) R_x(π/2) R_z(π/2))) · CZ · (I ⊗ R_x(θ)) · CZ · (I ⊗ (R_z(π/2) R_x(π/2) R_z(π/2)))`. -/
noncomputable def fig10Circuit (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  kron2 1 fig10HadBlock * czMat * kron2 1 (rxMat θ) * czMat * kron2 1 fig10HadBlock

/-- `R_z(π/2) R_x(π/2) R_z(π/2) = -i · H` identically on `Fin 2`. -/
theorem fig10HadBlock_eq_neg_I_hadamard :
    fig10HadBlock = (-Complex.I) • hadamardMat := by
  have hsqrt : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
  have hpi4_pos : Complex.exp (Complex.I * (((Real.pi / 2) / 2 : ℝ) : ℂ)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have heq : Complex.I * (((Real.pi / 2) / 2 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt]; ring
  have hpi4_neg : Complex.exp (-(Complex.I * (((Real.pi / 2) / 2 : ℝ) : ℂ))) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have heq : -(Complex.I * (((Real.pi / 2) / 2 : ℝ) : ℂ)) =
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt]
    push_cast; ring
  have hcos : Real.cos ((Real.pi / 2) / 2) = 1 / Real.sqrt 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, hsqrt]
  have hsin : Real.sin ((Real.pi / 2) / 2) = 1 / Real.sqrt 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, hsqrt]
  have hsq : (((Real.sqrt 2 : ℂ)⁻¹) ^ 2) = (1 / 2 : ℂ) := by
    rw [inv_pow, sqrt2_sq_complex]; norm_num
  have hcube : (((Real.sqrt 2 : ℂ)⁻¹) ^ 3) = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [pow_succ, hsq]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fig10HadBlock, rzMat, rxMat, hadamardMat, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, hpi4_pos, hpi4_neg, hcos, hsin, one_div, Complex.ofReal_inv,
      mul_zero, zero_mul, add_zero, zero_add] <;>
    ring_nf <;>
    simp only [Complex.I_sq, hI3, hcube] <;>
    ring

/-- Conjugation `H · R_x(α) · H = R_z(α)` on `Fin 2`. -/
private lemma hadamard_rx_hadamard (α : ℝ) :
    hadamardMat * rxMat α * hadamardMat = rzMat α := by
  have hexp_pos : (Real.cos (α / 2) : ℂ) + Complex.I * (Real.sin (α / 2) : ℂ) =
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) := by
    symm
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_neg : (Real.cos (α / 2) : ℂ) - Complex.I * (Real.sin (α / 2) : ℂ) =
      Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) := by
    symm
    have h1 : -(Complex.I * ((α / 2 : ℝ) : ℂ)) = ((-(α / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hsq : (((Real.sqrt 2 : ℂ)⁻¹) ^ 2) = (1 / 2 : ℂ) := by
    rw [inv_pow, sqrt2_sq_complex]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamardMat, rxMat, rzMat, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, one_div, Complex.ofReal_inv] <;>
    ring_nf <;> simp only [hsq] <;> ring_nf
  · rw [show α * (1 / 2) = α / 2 by ring, ← hexp_neg]
  · rw [show α * (1 / 2) = α / 2 by ring, ← hexp_pos]

/-- Block conjugation `(I ⊗ H) · CZ · (I ⊗ R_x(α)) · CZ · (I ⊗ H) = diag(R_z(α), R_z(-α))`. -/
private lemma cz_rx_cz_hadamard (α : ℝ) :
    kron2 1 hadamardMat * czMat * kron2 1 (rxMat α) * czMat * kron2 1 hadamardMat =
      Matrix.of fun i j =>
        if i.1 / 2 = j.1 / 2 then
          if i.1 / 2 = 0 then rzMat α ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
          else rzMat (-α) ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
        else 0 := by
  have hmid_gen : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
      czMat * kron2 1 A * czMat =
        Matrix.of fun i j =>
          if i.1 / 2 = j.1 / 2 then
            if i.1 / 2 = 0 then A ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
            else (if i.1 % 2 = j.1 % 2 then A ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
              else -(A ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩))
          else 0 := by
    intro A
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [czMat, kron2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
        Matrix.vecHead, Matrix.vecTail]
  have hmid : czMat * kron2 1 (rxMat α) * czMat =
      Matrix.of fun i j =>
        if i.1 / 2 = j.1 / 2 then
          if i.1 / 2 = 0 then rxMat α ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
          else rxMat (-α) ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
        else 0 := by
    rw [hmid_gen (rxMat α)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rxMat, neg_div, Real.cos_neg, Real.sin_neg]
  have hblk_conj : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      kron2 1 hadamardMat *
        (Matrix.of fun i j : Fin 4 =>
          if i.1 / 2 = j.1 / 2 then
            if i.1 / 2 = 0 then A ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
            else B ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
          else 0) *
        kron2 1 hadamardMat =
      Matrix.of fun i j : Fin 4 =>
        if i.1 / 2 = j.1 / 2 then
          if i.1 / 2 = 0 then (hadamardMat * A * hadamardMat) ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
          else (hadamardMat * B * hadamardMat) ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
        else 0 := by
    intro A B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kron2, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_four,
        Fin.sum_univ_two]
  have hassoc : kron2 1 hadamardMat * czMat * kron2 1 (rxMat α) * czMat * kron2 1 hadamardMat =
      kron2 1 hadamardMat * (czMat * kron2 1 (rxMat α) * czMat) * kron2 1 hadamardMat := by
    simp [Matrix.mul_assoc]
  rw [hassoc, hmid, hblk_conj (rxMat α) (rxMat (-α)),
    hadamard_rx_hadamard α, hadamard_rx_hadamard (-α)]

/-- **Theorem (Eq. (10) & Fig. 10 Rank-4 Entangling Gate `G(θ)` Unitarity & Two-`CZ` Compilation)**:
For every `θ, φ ∈ ℝ`:
1. `entanglingGateG θ` is unitary and forms a one-parameter group `G(θ) G(φ) = G(θ + φ)`, `G(0) = 1`;
2. The Fig. 10 two-`CZ` circuit `fig10Circuit` realizes `entanglingGateG` identically up to global
   phase:
   - `fig10Circuit (-θ) = (-Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) • entanglingGateG θ`,
   - `fig10Circuit θ = (-Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) • entanglingGateG (-θ)`. -/
theorem eq10_fig10_entanglingGateG_cz_compilation (θ φ : ℝ) :
    (entanglingGateG θ * entanglingGateG φ = entanglingGateG (θ + φ) ∧
      entanglingGateG 0 = 1 ∧
      (entanglingGateG θ)ᴴ * entanglingGateG θ = 1 ∧
      entanglingGateG θ * (entanglingGateG θ)ᴴ = 1) ∧
    (fig10Circuit (-θ) =
      (-Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) • entanglingGateG θ) ∧
    (fig10Circuit θ =
      (-Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) • entanglingGateG (-θ)) := by
  have hmul : ∀ a b : ℝ, entanglingGateG a * entanglingGateG b = entanglingGateG (a + b) := by
    intro a b
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [entanglingGateG, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [← Complex.exp_add]; congr 1; ring
    · rw [← Complex.exp_add]; congr 1; ring
  have h0 : entanglingGateG 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [entanglingGateG]
  have hdag : (entanglingGateG θ)ᴴ = entanglingGateG (-θ) := by
    have hs : star (Complex.exp (-(Complex.I * (θ : ℂ)))) =
        Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [entanglingGateG, Matrix.conjTranspose_apply, hs]
  have hU1 : (entanglingGateG θ)ᴴ * entanglingGateG θ = 1 := by
    rw [hdag, hmul (-θ) θ, neg_add_cancel, h0]
  have hU2 : entanglingGateG θ * (entanglingGateG θ)ᴴ = 1 := by
    rw [hdag, hmul θ (-θ), add_neg_cancel, h0]
  have hfig : ∀ α : ℝ,
      fig10Circuit α = (-Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ)))) • entanglingGateG (-α) := by
    intro α
    have hsmul_kron : kron2 1 fig10HadBlock = (-Complex.I) • kron2 1 hadamardMat := by
      rw [fig10HadBlock_eq_neg_I_hadamard]
      ext i j; simp [kron2, Matrix.smul_apply, smul_eq_mul]; ring
    unfold fig10Circuit
    rw [hsmul_kron, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by
        rw [neg_mul_neg, Complex.I_mul_I],
      cz_rx_cz_hadamard α]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rzMat, entanglingGateG]
    · rw [← Complex.exp_add]; congr 1; ring
    · rw [← Complex.exp_add]; congr 1; ring
    · congr 1; ring
  have hfig_neg : fig10Circuit (-θ) =
      (-Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) • entanglingGateG θ := by
    have h := hfig (-θ)
    rw [neg_neg] at h
    convert h using 2
    congr 1; push_cast; ring
  exact ⟨⟨hmul θ φ, h0, hU1, hU2⟩, hfig_neg, hfig θ⟩

end QatlibQuantumMachineLearning.Papers.EQGAN21
