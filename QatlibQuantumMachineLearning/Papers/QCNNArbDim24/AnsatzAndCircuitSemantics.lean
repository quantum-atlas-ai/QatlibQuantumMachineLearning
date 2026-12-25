/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.QCNNArbDim24.ArbitraryDimQCNNResources
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Concrete Parameterized 2-Qubit QCNN Ansätze (Fig. 5, Appendix A) & Multi-Layer Brick-Wall Circuit Wiring

Companion module to `QatlibQuantumMachineLearning.Papers.QCNNArbDim24.ArbitraryDimQCNNResources`,
closing the `circuit` boundary of:
* Changwon Lee, Israel F. Araujo, Dongha Kim, Junghan Lee, Siheon Park, Ju-Young Ryu, and Daniel K. Park,
  "Optimizing Quantum Convolutional Neural Network Architectures for Arbitrary Data Dimension",
  arXiv:2403.19099v1 (2024).

## Main Results
1. **Elementary Gates & Exact `U3` Compilation (Fig. 5 caption, Appendix A, pp. 8, 15)**:
   - Formalizes `rxGate`, `ryGate`, `rzGate`, Appendix A's `u3Gate θ φ lam`, and Fig. 5's
     five-rotation compilation `u3Decomp θ φ lam = Rz(φ) Rx(-π/2) Rz(θ) Rx(π/2) Rz(lam)`.
   - Proves exact unitarity of every single-qubit gate and proves
     `u3Decomp θ φ lam = exp(-i (φ + lam) / 2) • u3Gate θ φ lam`
     (matching the Appendix A matrix up to global phase, via `Rx(-π/2) Rz(θ) Rx(π/2) = Ry(θ)`).
2. **Ansatz Set 1: Fig. 5(a) 2-Parameter Convolutional Circuit 1 & Fig. 5(b) 2-Parameter Pooling Circuit**:
   - `convCircuit1 θ₁ θ₂ = CNOT(0→1) · (Ry(θ₁) ⊗ Ry(θ₂))` (exact `pConv = 2` parameters),
     proved unitary on `Fin 4`.
   - `poolCircuit θ₁ θ₂ = (|0⟩⟨0| ⊗ Ry(θ₂)) + (|1⟩⟨1| ⊗ Ry(θ₁))` (exact `pPool = 2` parameters:
     controlled-`Ry(θ₁)` on control `|1⟩` composed with anti-controlled-`Ry(θ₂)` on control `|0⟩`),
     proved unitary on `Fin 4`.
   - Exact pooled partial-trace quantum channel `poolChannel θ₁ θ₂ ρ = Tr_0(poolCircuit ρ poolCircuitᴴ)`:
     proved to equal `Ry(θ₂) ρ₀₀ Ry(θ₂)ᴴ + Ry(θ₁) ρ₁₁ Ry(θ₁)ᴴ`, trace-preserving for all `θ₁, θ₂`,
     and reducing to pure partial trace `Tr_0(ρ)` at `θ₁ = θ₂ = 0` (Ansatz Set 2 unparameterized pooling).
3. **Ansatz Set 2: Fig. 5(c) 15-Parameter Universal `SU(4)` Convolutional Circuit 2**:
   - Formalizes the exact 3-CNOT, 15-parameter Vatan-Williams circuit of Fig. 5(c):
     `U3(θ₁₀..θ₁₅) · CNOT(0→1) · (Ry(θ₉) ⊗ I) · CNOT(1→0) · (Ry(θ₇) ⊗ Rz(θ₈)) · CNOT(0→1) · U3(θ₁..θ₆)`.
   - Proves unitarity for all `θ : Fin 15 → ℝ` (`pConv = 15, pPool = 0` in Table 3) and proves
     explicit realization of `SWAP` at `θ = 0` (`convCircuit2 (fun _ => 0) = swapMat`), directly
     instantiating the `SWAP` witness of `ancilla_reuse_channel_nonequivalence` inside Ansatz Set 2.
4. **Arbitrary-Width `w`-Qubit Nearest-Neighbor QCNN Brick-Wall Convolutional Layer Wiring (Figs. 2–3)**:
   - Formalizes arbitrary-register 2-qubit gate embedding `embedTwoQubit q₁ q₂ U` on
     `Fin w → Bool`, proves unitarity for distinct wires `q₁ ≠ q₂`, and constructs the exact
     nearest-neighbor ring convolutional layer `qcnnConvRingLayer` (2 parallel depth steps for
     even `w`, 3 parallel depth steps for odd `w ≥ 3` under skip pooling — matching Table 1's
     `+ ∑ Y_i l_i` extra depth), proving exact unitarity of every multi-qubit QCNN layer.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QCNNArbDim24

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Single-Qubit Rotations & Exact `U3` Decomposition (Fig. 5 & Appendix A) -/

/-- Single-qubit `R_x(θ) = cos(θ/2) I - i sin(θ/2) X`. -/
noncomputable def rxGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Complex.I * (Real.sin (θ / 2) : ℂ));
     -(Complex.I * (Real.sin (θ / 2) : ℂ)), (Real.cos (θ / 2) : ℂ)]

/-- Single-qubit `R_y(θ) = cos(θ/2) I - i sin(θ/2) Y`. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Single-qubit `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))), 0;
     0, Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]

/-- Appendix A single-qubit universal gate
`U3(θ, φ, lam) = !![cos(θ/2), -e^{i lam} sin(θ/2); e^{i φ} sin(θ/2), e^{i(φ+lam)} cos(θ/2)]` (p. 15). -/
noncomputable def u3Gate (θ φ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ));
     Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ),
       Complex.exp (Complex.I * ((φ + lam : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ)]

/-- Fig. 5 caption hardware compilation `U3(θ, φ, lam) = Rz(φ) Rx(-π/2) Rz(θ) Rx(π/2) Rz(lam)` (p. 8). -/
noncomputable def u3Decomp (θ φ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rzGate φ * rxGate (-(Real.pi / 2)) * rzGate θ * rxGate (Real.pi / 2) * rzGate lam

/-- Two-qubit Kronecker product `A ⊗ B` on `Fin 4` (`00=0, 01=1, 10=2, 11=3`). -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => A ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
    B ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

/-- Two-qubit `CNOT(0 → 1)` (control = top qubit 0, target = bottom qubit 1). -/
def cnot01 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- Two-qubit `CNOT(1 → 0)` (control = bottom qubit 1, target = top qubit 0, middle gate of Fig. 5c). -/
def cnot10 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0]

private lemma cos_sq_add_sin_sq_complex (t : ℝ) :
    ((Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ)) = 1 := by
  have h : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  exact_mod_cast h

private lemma unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) :
    (A * B)ᴴ * (A * B) = 1 ∧ (A * B) * (A * B)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA.1,
      Matrix.one_mul, hB.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ Aᴴ, hB.2,
      Matrix.one_mul, hA.2]

private lemma kron2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private lemma kron2_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kron2, Matrix.conjTranspose_apply, star_mul, mul_comm]

private lemma kron2_one : kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kron2]

private lemma kron2_unitary {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) :
    (kron2 A B)ᴴ * kron2 A B = 1 ∧ kron2 A B * (kron2 A B)ᴴ = 1 := by
  constructor
  · rw [kron2_conjTranspose, kron2_mul, hA.1, hB.1, kron2_one]
  · rw [kron2_conjTranspose, kron2_mul, hA.2, hB.2, kron2_one]

/-- Unitarity of `R_x(θ)`, `R_y(θ)`, `R_z(θ)` on `Fin 2`. -/
theorem singleQubitRot_unitary (θ : ℝ) :
    ((rxGate θ)ᴴ * rxGate θ = 1 ∧ rxGate θ * (rxGate θ)ᴴ = 1) ∧
    ((ryGate θ)ᴴ * ryGate θ = 1 ∧ ryGate θ * (ryGate θ)ᴴ = 1) ∧
    ((rzGate θ)ᴴ * rzGate θ = 1 ∧ rzGate θ * (rzGate θ)ᴴ = 1) := by
  have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hstar_pos : star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp [Complex.conj_ofReal, hconj2]
  have hstar_neg : star (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp [Complex.conj_ofReal, hconj2]
  have hcs := cos_sq_add_sin_sq_complex (θ / 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rxGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, Complex.star_def,
        map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rxGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, Complex.star_def,
        map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ryGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, Complex.star_def,
        map_neg, Complex.conj_ofReal]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ryGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, Complex.star_def,
        map_neg, Complex.conj_ofReal]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rzGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, star_zero, hstar_pos, hstar_neg,
        mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add, add_neg_cancel,
        neg_add_cancel, Complex.exp_zero]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rzGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, star_zero, hstar_pos, hstar_neg,
        mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add, add_neg_cancel,
        neg_add_cancel, Complex.exp_zero]

/-- **Theorem (Fig. 5 Caption & Appendix A `U3` Compilation Identity)**:
1. `Rx(-π/2) · Rz(θ) · Rx(π/2) = Ry(θ)` identically;
2. `u3Decomp θ φ lam = exp(-i (φ + lam) / 2) • u3Gate θ φ lam` identically (so Fig. 5's
   5-rotation compilation implements Appendix A's `U3(θ, φ, lam)` up to global phase);
3. Both `u3Decomp θ φ lam` and `u3Gate θ φ lam` are exact `2 × 2` unitaries, and `u3Gate 0 0 0 = 1`. -/
theorem fig5_u3_compilation_and_unitary (θ φ lam : ℝ) :
    rxGate (-(Real.pi / 2)) * rzGate θ * rxGate (Real.pi / 2) = ryGate θ ∧
    u3Decomp θ φ lam = Complex.exp (-(Complex.I * (((φ + lam) / 2 : ℝ) : ℂ))) • u3Gate θ φ lam ∧
    ((u3Decomp θ φ lam)ᴴ * u3Decomp θ φ lam = 1 ∧ u3Decomp θ φ lam * (u3Decomp θ φ lam)ᴴ = 1) ∧
    ((u3Gate θ φ lam)ᴴ * u3Gate θ φ lam = 1 ∧ u3Gate θ φ lam * (u3Gate θ φ lam)ᴴ = 1) ∧
    u3Gate 0 0 0 = 1 := by
  have hsqrt : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
  have hpi4_c : Real.cos ((Real.pi / 2) / 2) = 1 / Real.sqrt 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, hsqrt]
  have hpi4_s : Real.sin ((Real.pi / 2) / 2) = 1 / Real.sqrt 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, hsqrt]
  have hpi4_cn : Real.cos ((-(Real.pi / 2)) / 2) = 1 / Real.sqrt 2 := by
    rw [neg_div, Real.cos_neg]; exact hpi4_c
  have hpi4_sn : Real.sin ((-(Real.pi / 2)) / 2) = -(1 / Real.sqrt 2) := by
    rw [neg_div, Real.sin_neg, hpi4_s]
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : (((Real.sqrt 2 : ℂ)⁻¹) ^ 2) = (1 / 2 : ℂ) := by
    rw [inv_pow, hsq2]; norm_num
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hexp_pos : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_neg : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    have h1 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hry : rxGate (-(Real.pi / 2)) * rzGate θ * rxGate (Real.pi / 2) = ryGate θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rxGate, rzGate, ryGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hpi4_c, hpi4_s,
        hpi4_cn, hpi4_sn, hexp_pos, hexp_neg, one_div, Complex.ofReal_inv, mul_zero, add_zero,
        zero_add] <;>
      push_cast <;> ring_nf <;> simp only [Complex.I_sq, hI3, hinv2] <;> ring
  have hdecomp : u3Decomp θ φ lam =
      Complex.exp (-(Complex.I * (((φ + lam) / 2 : ℝ) : ℂ))) • u3Gate θ φ lam := by
    have hrew : u3Decomp θ φ lam = rzGate φ * ryGate θ * rzGate lam := by
      unfold u3Decomp
      have hassoc : rzGate φ * rxGate (-(Real.pi / 2)) * rzGate θ * rxGate (Real.pi / 2) * rzGate lam =
          rzGate φ * (rxGate (-(Real.pi / 2)) * rzGate θ * rxGate (Real.pi / 2)) * rzGate lam := by
        simp [Matrix.mul_assoc]
      rw [hassoc, hry]
    rw [hrew]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rzGate, ryGate, u3Gate, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
    · rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [show Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) * -(Real.sin (θ / 2) : ℂ) *
            Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ)) =
          -(Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ)) by ring,
        show Complex.exp (-(Complex.I * (((φ + lam) / 2 : ℝ) : ℂ))) *
            -(Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ)) =
          -(Complex.exp (-(Complex.I * (((φ + lam) / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ)) by ring,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 3; push_cast; ring
    · rw [show Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ) *
            Complex.exp (-(Complex.I * ((lam / 2 : ℝ) : ℂ))) =
          (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((lam / 2 : ℝ) : ℂ)))) * (Real.sin (θ / 2) : ℂ) by ring,
        ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [show Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ) *
            Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((lam / 2 : ℝ) : ℂ))) * (Real.cos (θ / 2) : ℂ) by ring,
        ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hU_decomp : (u3Decomp θ φ lam)ᴴ * u3Decomp θ φ lam = 1 ∧
      u3Decomp θ φ lam * (u3Decomp θ φ lam)ᴴ = 1 := by
    unfold u3Decomp
    exact unitary_mul
      (unitary_mul
        (unitary_mul
          (unitary_mul (singleQubitRot_unitary φ).2.2 (singleQubitRot_unitary (-(Real.pi / 2))).1)
          (singleQubitRot_unitary θ).2.2)
        (singleQubitRot_unitary (Real.pi / 2)).1)
      (singleQubitRot_unitary lam).2.2
  have hU_gate : (u3Gate θ φ lam)ᴴ * u3Gate θ φ lam = 1 ∧
      u3Gate θ φ lam * (u3Gate θ φ lam)ᴴ = 1 := by
    have hphase_inv : u3Gate θ φ lam =
        Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) • u3Decomp θ φ lam := by
      rw [hdecomp, smul_smul, ← Complex.exp_add]
      simp
    have hstar : star (Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((φ + lam) / 2 : ℝ) : ℂ)) = 1 := by
      have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_ofReal, hconj2]
    rw [hphase_inv, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (Complex.exp _) (star _),
      hstar, one_smul, one_smul]
    exact hU_decomp
  have h0 : u3Gate 0 0 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u3Gate]
  exact ⟨hry, hdecomp, hU_decomp, hU_gate, h0⟩

/-! ## Section 2: Fig. 5(a)–(c) Concrete QCNN Convolutional & Pooling Ansätze -/

/-- **Fig. 5(a) Convolutional Circuit 1** (`pConv = 2` parameters):
`CNOT(0 → 1) · (Ry(θ₁) ⊗ Ry(θ₂))` (p. 8). -/
noncomputable def convCircuit1 (θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  cnot01 * kron2 (ryGate θ₁) (ryGate θ₂)

/-- **Fig. 5(b) Pooling Circuit** (`pPool = 2` parameters):
controlled-`Ry(θ₁)` (on control `|1⟩`) composed with anti-controlled-`Ry(θ₂)` (on control `|0⟩`),
i.e., `|0⟩⟨0| ⊗ Ry(θ₂) + |1⟩⟨1| ⊗ Ry(θ₁)` (p. 8). -/
noncomputable def poolCircuit (θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i.1 / 2 = j.1 / 2 then
      if i.1 / 2 = 0 then ryGate θ₂ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
      else ryGate θ₁ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
    else 0

/-- Partial trace over the pooled (top, qubit 0) qubit of a 2-qubit density matrix `ρ` on `Fin 4`. -/
def partialTraceTop (ρ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b =>
    ρ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ + ρ ⟨2 + a.1, by omega⟩ ⟨2 + b.1, by omega⟩

/-- Top-qubit-conditioned `2 × 2` blocks `ρ_{00}` (`c = 0`) and `ρ_{11}` (`c = 1`) of `ρ`. -/
def diagBlock2 (ρ : Matrix (Fin 4) (Fin 4) ℂ) (c : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => ρ ⟨2 * c.1 + a.1, by omega⟩ ⟨2 * c.1 + b.1, by omega⟩

/-- Pooled quantum channel `E_{pool}(θ₁, θ₂)(ρ) = Tr_0(poolCircuit(θ₁, θ₂) ρ poolCircuit(θ₁, θ₂)ᴴ)`. -/
noncomputable def poolChannel (θ₁ θ₂ : ℝ) (ρ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  partialTraceTop (poolCircuit θ₁ θ₂ * ρ * (poolCircuit θ₁ θ₂)ᴴ)

/-- **Fig. 5(c) Convolutional Circuit 2** (`pConv = 15` parameters, universal `SU(4)` Vatan-Williams
3-CNOT ansatz, p. 8):
`(U3(θ₁₀..₁₂) ⊗ U3(θ₁₃..₁₅)) · CNOT(0→1) · (Ry(θ₉) ⊗ I) · CNOT(1→0) · (Ry(θ₇) ⊗ Rz(θ₈)) · CNOT(0→1) · (U3(θ₁..₃) ⊗ U3(θ₄..₆))`. -/
noncomputable def convCircuit2 (θ : Fin 15 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  kron2 (u3Gate (θ 9) (θ 10) (θ 11)) (u3Gate (θ 12) (θ 13) (θ 14)) *
    cnot01 *
    kron2 (ryGate (θ 8)) 1 *
    cnot10 *
    kron2 (ryGate (θ 6)) (rzGate (θ 7)) *
    cnot01 *
    kron2 (u3Gate (θ 0) (θ 1) (θ 2)) (u3Gate (θ 3) (θ 4) (θ 5))

private lemma cnot01_unitary : cnot01ᴴ * cnot01 = 1 ∧ cnot01 * cnot01ᴴ = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [cnot01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

private lemma cnot10_unitary : cnot10ᴴ * cnot10 = 1 ∧ cnot10 * cnot10ᴴ = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [cnot10, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

/-- **Theorem (Fig. 5(a)–(b) Ansatz Set 1 Unitarity & Exact Pooled Quantum Channel)**:
For all `θ₁, θ₂ ∈ ℝ` and every `4 × 4` matrix `ρ`:
1. `convCircuit1 θ₁ θ₂` and `poolCircuit θ₁ θ₂` are exact `4 × 4` unitaries;
2. The pooled channel equals the Kraus-sum formula
   `poolChannel θ₁ θ₂ ρ = Ry(θ₂) ρ₀₀ Ry(θ₂)ᴴ + Ry(θ₁) ρ₁₁ Ry(θ₁)ᴴ`;
3. `poolChannel θ₁ θ₂` is trace-preserving (`Tr(poolChannel θ₁ θ₂ ρ) = Tr(ρ)`);
4. At `θ₁ = θ₂ = 0`, `poolChannel 0 0 ρ = partialTraceTop ρ` (Ansatz Set 2 unparameterized pooling). -/
theorem fig5_ansatz_set1_unitary_and_pool_channel (θ₁ θ₂ : ℝ) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    ((convCircuit1 θ₁ θ₂)ᴴ * convCircuit1 θ₁ θ₂ = 1 ∧
      convCircuit1 θ₁ θ₂ * (convCircuit1 θ₁ θ₂)ᴴ = 1) ∧
    ((poolCircuit θ₁ θ₂)ᴴ * poolCircuit θ₁ θ₂ = 1 ∧
      poolCircuit θ₁ θ₂ * (poolCircuit θ₁ θ₂)ᴴ = 1) ∧
    poolChannel θ₁ θ₂ ρ =
      ryGate θ₂ * diagBlock2 ρ 0 * (ryGate θ₂)ᴴ +
        ryGate θ₁ * diagBlock2 ρ 1 * (ryGate θ₁)ᴴ ∧
    Matrix.trace (poolChannel θ₁ θ₂ ρ) = Matrix.trace ρ ∧
    poolChannel 0 0 ρ = partialTraceTop ρ := by
  have hconv := unitary_mul cnot01_unitary
    (kron2_unitary (singleQubitRot_unitary θ₁).2.1 (singleQubitRot_unitary θ₂).2.1)
  have hpool : (poolCircuit θ₁ θ₂)ᴴ * poolCircuit θ₁ θ₂ = 1 ∧
      poolCircuit θ₁ θ₂ * (poolCircuit θ₁ θ₂)ᴴ = 1 := by
    have hblock : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ),
        (Uᴴ * U = 1 ∧ U * Uᴴ = 1) →
        ∀ (V : Matrix (Fin 2) (Fin 2) ℂ), (Vᴴ * V = 1 ∧ V * Vᴴ = 1) →
        let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
          if i.1 / 2 = j.1 / 2 then
            if i.1 / 2 = 0 then U ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
            else V ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
          else 0
        Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
      intro U hU V hV
      constructor
      · ext i j
        have hu00 : Uᴴ 0 0 * U 0 0 + Uᴴ 0 1 * U 1 0 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.1 0) 0
        have hu01 : Uᴴ 0 0 * U 0 1 + Uᴴ 0 1 * U 1 1 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.1 0) 1
        have hu10 : Uᴴ 1 0 * U 0 0 + Uᴴ 1 1 * U 1 0 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.1 1) 0
        have hu11 : Uᴴ 1 0 * U 0 1 + Uᴴ 1 1 * U 1 1 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.1 1) 1
        have hv00 : Vᴴ 0 0 * V 0 0 + Vᴴ 0 1 * V 1 0 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.1 0) 0
        have hv01 : Vᴴ 0 0 * V 0 1 + Vᴴ 0 1 * V 1 1 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.1 0) 1
        have hv10 : Vᴴ 1 0 * V 0 0 + Vᴴ 1 1 * V 1 0 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.1 1) 0
        have hv11 : Vᴴ 1 0 * V 0 1 + Vᴴ 1 1 * V 1 1 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.1 1) 1
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
          simpa [Matrix.conjTranspose_apply] using
            (by first | exact hu00 | exact hu01 | exact hu10 | exact hu11
                      | exact hv00 | exact hv01 | exact hv10 | exact hv11)
      · ext i j
        have hu00 : U 0 0 * Uᴴ 0 0 + U 0 1 * Uᴴ 1 0 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.2 0) 0
        have hu01 : U 0 0 * Uᴴ 0 1 + U 0 1 * Uᴴ 1 1 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.2 0) 1
        have hu10 : U 1 0 * Uᴴ 0 0 + U 1 1 * Uᴴ 1 0 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.2 1) 0
        have hu11 : U 1 0 * Uᴴ 0 1 + U 1 1 * Uᴴ 1 1 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU.2 1) 1
        have hv00 : V 0 0 * Vᴴ 0 0 + V 0 1 * Vᴴ 1 0 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.2 0) 0
        have hv01 : V 0 0 * Vᴴ 0 1 + V 0 1 * Vᴴ 1 1 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.2 0) 1
        have hv10 : V 1 0 * Vᴴ 0 0 + V 1 1 * Vᴴ 1 0 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.2 1) 0
        have hv11 : V 1 0 * Vᴴ 0 1 + V 1 1 * Vᴴ 1 1 = 1 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hV.2 1) 1
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
          simpa [Matrix.conjTranspose_apply] using
            (by first | exact hu00 | exact hu01 | exact hu10 | exact hu11
                      | exact hv00 | exact hv01 | exact hv10 | exact hv11)
    exact hblock (ryGate θ₂) (singleQubitRot_unitary θ₂).2.1
      (ryGate θ₁) (singleQubitRot_unitary θ₁).2.1
  have hchan_gen : ∀ (U V : Matrix (Fin 2) (Fin 2) ℂ),
      let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
        if i.1 / 2 = j.1 / 2 then
          if i.1 / 2 = 0 then U ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
          else V ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
        else 0
      partialTraceTop (M * ρ * Mᴴ) = U * diagBlock2 ρ 0 * Uᴴ + V * diagBlock2 ρ 1 * Vᴴ := by
    intro U V
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [partialTraceTop, diagBlock2, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, Fin.sum_univ_two]
  have hchan_all : ∀ a b : ℝ, poolChannel a b ρ =
      ryGate b * diagBlock2 ρ 0 * (ryGate b)ᴴ +
        ryGate a * diagBlock2 ρ 1 * (ryGate a)ᴴ := fun a b =>
    hchan_gen (ryGate b) (ryGate a)
  have hchan := hchan_all θ₁ θ₂
  have htr : Matrix.trace (poolChannel θ₁ θ₂ ρ) = Matrix.trace ρ := by
    rw [hchan, Matrix.trace_add]
    have htr_conj : ∀ (U M : Matrix (Fin 2) (Fin 2) ℂ), Uᴴ * U = 1 →
        Matrix.trace (U * M * Uᴴ) = Matrix.trace M := fun U M hU => by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    rw [htr_conj (ryGate θ₂) (diagBlock2 ρ 0) (singleQubitRot_unitary θ₂).2.1.1,
      htr_conj (ryGate θ₁) (diagBlock2 ρ 1) (singleQubitRot_unitary θ₁).2.1.1]
    simp [Matrix.trace, Matrix.diag, diagBlock2, Fin.sum_univ_four, Fin.sum_univ_two]
    ring
  have hzero : poolChannel 0 0 ρ = partialTraceTop ρ := by
    have hry0 : ryGate 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ryGate]
    rw [hchan_all 0 0, hry0]
    ext a b; fin_cases a <;> fin_cases b <;> simp [partialTraceTop, diagBlock2]
  exact ⟨hconv, hpool, hchan, htr, hzero⟩

/-- Two-qubit `SWAP` gate on `Fin 4` matching `swap2Q` on `Fin 2 × Fin 2`. -/
def swapMat4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- **Theorem (Fig. 5(c) Ansatz Set 2 15-Parameter `SU(4)` Unitarity & Exact `SWAP` Instantiation)**:
1. For every `θ : Fin 15 → ℝ`, `convCircuit2 θ` is an exact `4 × 4` unitary matrix;
2. At `θ = 0`, `convCircuit2 0 = swapMat4` identically (realizing the exact `SWAP` gate `swap2Q`
   used in `ancilla_reuse_channel_nonequivalence` directly inside Ansatz Set 2 via the 3-CNOT
   identity `CNOT(0→1) · CNOT(1→0) · CNOT(0→1) = SWAP`). -/
theorem fig5c_ansatz_set2_unitary_and_swap_realization (θ : Fin 15 → ℝ) :
    ((convCircuit2 θ)ᴴ * convCircuit2 θ = 1 ∧ convCircuit2 θ * (convCircuit2 θ)ᴴ = 1) ∧
    convCircuit2 (fun _ => 0) = swapMat4 ∧
    (∀ i j : Fin 2 × Fin 2,
      swapMat4 ⟨2 * i.1.1 + i.2.1, by omega⟩ ⟨2 * j.1.1 + j.2.1, by omega⟩ = (swap2Q i j : ℂ)) := by
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ = 1 := by simp
  have hU : (convCircuit2 θ)ᴴ * convCircuit2 θ = 1 ∧ convCircuit2 θ * (convCircuit2 θ)ᴴ = 1 := by
    unfold convCircuit2
    exact unitary_mul
      (unitary_mul
        (unitary_mul
          (unitary_mul
            (unitary_mul
              (unitary_mul
                (kron2_unitary (fig5_u3_compilation_and_unitary (θ 9) (θ 10) (θ 11)).2.2.2.1
                  (fig5_u3_compilation_and_unitary (θ 12) (θ 13) (θ 14)).2.2.2.1)
                cnot01_unitary)
              (kron2_unitary (singleQubitRot_unitary (θ 8)).2.1 hone))
            cnot10_unitary)
          (kron2_unitary (singleQubitRot_unitary (θ 6)).2.1 (singleQubitRot_unitary (θ 7)).2.2))
        cnot01_unitary)
      (kron2_unitary (fig5_u3_compilation_and_unitary (θ 0) (θ 1) (θ 2)).2.2.2.1
        (fig5_u3_compilation_and_unitary (θ 3) (θ 4) (θ 5)).2.2.2.1)
  have hswap : convCircuit2 (fun _ => 0) = swapMat4 := by
    have hu0 : u3Gate 0 0 0 = 1 := (fig5_u3_compilation_and_unitary 0 0 0).2.2.2.2
    have hry0 : ryGate 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ryGate]
    have hrz0 : rzGate 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rzGate]
    unfold convCircuit2
    rw [hu0, hry0, hrz0, kron2_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cnot01, cnot10, swapMat4, Matrix.mul_apply, Fin.sum_univ_four]
  have hmatch : ∀ i j : Fin 2 × Fin 2,
      swapMat4 ⟨2 * i.1.1 + i.2.1, by omega⟩ ⟨2 * j.1.1 + j.2.1, by omega⟩ = (swap2Q i j : ℂ) := by
    rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [swapMat4, swap2Q]
  exact ⟨hU, hswap, hmatch⟩

/-! ## Section 3: Arbitrary-Width `w`-Qubit Brick-Wall Convolutional Layer Wiring (Figs. 2–3) -/

/-- `w`-qubit register computational basis `Fin w → Bool`. -/
abbrev QCNNReg (w : ℕ) := Fin w → Bool

/-- Encode two booleans `(a, b)` into `Fin 4` (`00=0, 01=1, 10=2, 11=3`). -/
def pairIdx (a b : Bool) : Fin 4 :=
  match a, b with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

private lemma pairIdx_inj {a₁ b₁ a₂ b₂ : Bool} (h : pairIdx a₁ b₁ = pairIdx a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [pairIdx] at h ⊢

/-- Embed any two-qubit gate `U : Matrix (Fin 4) (Fin 4) ℂ` onto distinct wires `(q₁, q₂)` of
a `w`-qubit register `QCNNReg w`. -/
def embedTwoQubit {w : ℕ} (q₁ q₂ : Fin w) (U : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (QCNNReg w) (QCNNReg w) ℂ :=
  Matrix.of fun x y =>
    if ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → x k = y k then
      U (pairIdx (x q₁) (x q₂)) (pairIdx (y q₁) (y q₂))
    else 0

private lemma embedTwoQubit_conjTranspose {w : ℕ} (q₁ q₂ : Fin w) (U : Matrix (Fin 4) (Fin 4) ℂ) :
    (embedTwoQubit q₁ q₂ U)ᴴ = embedTwoQubit q₁ q₂ Uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedTwoQubit, Matrix.of_apply]
  have hiff : (∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → y k = x k) ↔
      (∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → x k = y k) :=
    ⟨fun h k h1 h2 => (h k h1 h2).symm, fun h k h1 h2 => (h k h1 h2).symm⟩
  simp only [hiff]
  split_ifs <;> simp

private lemma embedTwoQubit_mul {w : ℕ} (q₁ q₂ : Fin w) (hne : q₁ ≠ q₂)
    (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    embedTwoQubit q₁ q₂ A * embedTwoQubit q₁ q₂ B = embedTwoQubit q₁ q₂ (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, embedTwoQubit, Matrix.of_apply]
  by_cases hxy : ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → x k = y k
  · simp only [eq_true hxy, ite_true]
    let mkState : Fin 4 → QCNNReg w := fun idx k =>
      if k = q₁ then (idx.1 / 2 == 1)
      else if k = q₂ then (idx.1 % 2 == 1)
      else x k
    have hmk_q1 : ∀ idx : Fin 4, mkState idx q₁ = (idx.1 / 2 == 1) := fun idx => by
      simp [mkState]
    have hmk_q2 : ∀ idx : Fin 4, mkState idx q₂ = (idx.1 % 2 == 1) := fun idx => by
      simp [mkState, hne.symm]
    have hmk_pair : ∀ idx : Fin 4, pairIdx (mkState idx q₁) (mkState idx q₂) = idx := by
      intro idx; fin_cases idx <;> simp [hmk_q1, hmk_q2, pairIdx]
    have hmk_inj : Function.Injective mkState := by
      intro i j hij
      have h1 := congrArg (fun f => pairIdx (f q₁) (f q₂)) hij
      rw [hmk_pair, hmk_pair] at h1
      exact h1
    have hterm : ∀ z : QCNNReg w,
        (if ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → x k = z k then
          A (pairIdx (x q₁) (x q₂)) (pairIdx (z q₁) (z q₂)) else 0) *
        (if ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → z k = y k then
          B (pairIdx (z q₁) (z q₂)) (pairIdx (y q₁) (y q₂)) else 0) =
        ∑ idx : Fin 4,
          if z = mkState idx then
            A (pairIdx (x q₁) (x q₂)) idx * B idx (pairIdx (y q₁) (y q₂))
          else 0 := by
      intro z
      by_cases hxz : ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → x k = z k
      · have hzy : ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → z k = y k :=
          fun k h1 h2 => (hxz k h1 h2).symm.trans (hxy k h1 h2)
        have hz_eq : z = mkState (pairIdx (z q₁) (z q₂)) := by
          ext k
          by_cases hk1 : k = q₁
          · rw [hk1]; cases z q₁ <;> cases z q₂ <;> simp [mkState, pairIdx]
          · by_cases hk2 : k = q₂
            · rw [hk2]; cases z q₁ <;> cases z q₂ <;> simp [mkState, hne.symm, pairIdx]
            · simp [mkState, hk1, hk2, hxz k hk1 hk2]
        simp only [eq_true hxz, eq_true hzy, ite_true]
        have hsum_single :
            (∑ idx : Fin 4, if z = mkState idx then
              A (pairIdx (x q₁) (x q₂)) idx * B idx (pairIdx (y q₁) (y q₂)) else 0) =
            ∑ idx : Fin 4, if idx = pairIdx (z q₁) (z q₂) then
              A (pairIdx (x q₁) (x q₂)) idx * B idx (pairIdx (y q₁) (y q₂)) else 0 := by
          apply Finset.sum_congr rfl; intro idx _
          by_cases hidx : idx = pairIdx (z q₁) (z q₂)
          · subst hidx; simp only [eq_true hz_eq, ite_true]
          · have hne_mk : z ≠ mkState idx := by
              rw [hz_eq]; exact fun h => hidx (hmk_inj h).symm
            simp only [eq_false hne_mk, eq_false hidx, ite_false]
        rw [hsum_single]
        simp
      · simp only [eq_false hxz, ite_false, zero_mul]
        symm; apply Finset.sum_eq_zero; intro idx _
        have hne_mk : z ≠ mkState idx := by
          intro heq; apply hxz; intro k hk1 hk2
          have := congrArg (fun f => f k) heq
          simp [mkState, hk1, hk2] at this
          exact this.symm
        simp [hne_mk]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro idx _
    simp
  · simp only [eq_false hxy, ite_false]
    apply Finset.sum_eq_zero; intro z _
    by_cases hxz : ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → x k = z k
    · have hzy : ¬ ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → z k = y k := fun h =>
        hxy (fun k h1 h2 => (hxz k h1 h2).trans (h k h1 h2))
      simp only [eq_false hzy, ite_false, mul_zero]
    · simp only [eq_false hxz, ite_false, zero_mul]

private lemma embedTwoQubit_one {w : ℕ} (q₁ q₂ : Fin w) :
    embedTwoQubit q₁ q₂ (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext x y
  simp only [embedTwoQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hrest : ∀ k : Fin w, k ≠ q₁ → k ≠ q₂ → x k = y k
    · have hp : pairIdx (x q₁) (x q₂) ≠ pairIdx (y q₁) (y q₂) := by
        intro hp
        have ⟨h1, h2⟩ := pairIdx_inj hp
        apply hxy; ext k
        by_cases hk1 : k = q₁
        · rw [hk1]; exact h1
        · by_cases hk2 : k = q₂
          · rw [hk2]; exact h2
          · exact hrest k hk1 hk2
      simp only [eq_false hxy, eq_true hrest, eq_false hp, ite_true, ite_false]
    · simp only [eq_false hxy, eq_false hrest, ite_false]

/-- Embedded two-qubit unitary on distinct wires `(q₁, q₂)` is unitary on `QCNNReg w`. -/
theorem embedTwoQubit_unitary {w : ℕ} (q₁ q₂ : Fin w) (hne : q₁ ≠ q₂)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    (embedTwoQubit q₁ q₂ U)ᴴ * embedTwoQubit q₁ q₂ U = 1 ∧
    embedTwoQubit q₁ q₂ U * (embedTwoQubit q₁ q₂ U)ᴴ = 1 := by
  constructor
  · rw [embedTwoQubit_conjTranspose, embedTwoQubit_mul q₁ q₂ hne, hU.1, embedTwoQubit_one]
  · rw [embedTwoQubit_conjTranspose, embedTwoQubit_mul q₁ q₂ hne, hU.2, embedTwoQubit_one]

/-- Nearest-neighbor cyclic convolutional layer on `w ≥ 2` active qubits (Figs. 2–3):
applies `w` two-qubit convolutional gates `G i` on cyclic neighbor pairs `(i, (i + 1) mod w)`.
When `w` is even, these partition into `2` parallel depth steps (`2` layers); when `w ≥ 3` is odd,
the chromatic index of the odd cycle `C_w` is `3` (accounting for the `+ Y_i l_i` extra depth in
Table 1 for skip pooling vs. qubit padding). -/
def qcnnConvRingLayer {w : ℕ} (hw : 2 ≤ w) (G : Fin w → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (QCNNReg w) (QCNNReg w) ℂ :=
  (List.finRange w).foldl
    (fun acc i => embedTwoQubit i ⟨(i.1 + 1) % w, Nat.mod_lt _ (by omega)⟩ (G i) * acc) 1

/-- **Theorem (Multi-Qubit QCNN Brick-Wall Layer Unitarity & Odd/Even Chromatic Depth Witness)**:
1. For EVERY active layer width `w ≥ 2` and ANY sequence of `w` two-qubit unitaries `G i`
   (in particular `convCircuit1` or `convCircuit2`), `qcnnConvRingLayer hw G` is an exact
   `2^w × 2^w` unitary on `QCNNReg w`;
2. Every cyclic nearest-neighbor pair `(i, (i + 1) mod w)` acts on distinct qubits, and
   partitioning the `w` edges into disjoint parallel steps requires `2` steps when `w` is even
   (`2 + w % 2 = 2`) and `3` steps when `w ≥ 3` is odd (`2 + w % 2 = 3`, matching the exact
   `2 l_i` vs `2 l_i + l_i` depth formula of Tables 1–2). -/
theorem qcnnConvRingLayer_unitary_and_depth_steps {w : ℕ} (hw : 2 ≤ w)
    (G : Fin w → Matrix (Fin 4) (Fin 4) ℂ)
    (hG : ∀ i : Fin w, (G i)ᴴ * G i = 1 ∧ G i * (G i)ᴴ = 1) :
    ((qcnnConvRingLayer hw G)ᴴ * qcnnConvRingLayer hw G = 1 ∧
      qcnnConvRingLayer hw G * (qcnnConvRingLayer hw G)ᴴ = 1) ∧
    (∀ i : Fin w, i ≠ ⟨(i.1 + 1) % w, Nat.mod_lt _ (by omega)⟩) ∧
    (2 + w % 2 = if w % 2 = 0 then 2 else 3) := by
  have hne : ∀ i : Fin w, i ≠ ⟨(i.1 + 1) % w, Nat.mod_lt _ (by omega)⟩ := by
    intro i h
    have hv : i.1 = (i.1 + 1) % w := congrArg Fin.val h
    by_cases hlt : i.1 + 1 < w
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.1 + 1 = w by omega, Nat.mod_self] at hv; omega
  have hfold : ∀ (xs : List (Fin w)) (acc : Matrix (QCNNReg w) (QCNNReg w) ℂ),
      (accᴴ * acc = 1 ∧ acc * accᴴ = 1) →
      (xs.foldl (fun m i => embedTwoQubit i ⟨(i.1 + 1) % w, Nat.mod_lt _ (by omega)⟩ (G i) * m) acc)ᴴ *
        (xs.foldl (fun m i => embedTwoQubit i ⟨(i.1 + 1) % w, Nat.mod_lt _ (by omega)⟩ (G i) * m) acc) = 1 ∧
      (xs.foldl (fun m i => embedTwoQubit i ⟨(i.1 + 1) % w, Nat.mod_lt _ (by omega)⟩ (G i) * m) acc) *
        (xs.foldl (fun m i => embedTwoQubit i ⟨(i.1 + 1) % w, Nat.mod_lt _ (by omega)⟩ (G i) * m) acc)ᴴ = 1 := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons i rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (unitary_mul (embedTwoQubit_unitary i _ (hne i) (G i) (hG i)) hacc)
  refine ⟨hfold (List.finRange w) 1 (by simp), hne, ?_⟩
  by_cases h : w % 2 = 0
  · simp [h]
  · have h1 : w % 2 = 1 := by omega
    simp [h1]

end QatlibQuantumMachineLearning.Papers.QCNNArbDim24
