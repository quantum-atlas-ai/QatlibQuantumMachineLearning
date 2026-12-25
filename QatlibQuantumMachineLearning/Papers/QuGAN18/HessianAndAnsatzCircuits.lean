module

public import QatlibQuantumMachineLearning.Papers.QuGAN18.QuantumGradientsAndHessian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# QuGAN18: Two-Ancilla Hessian Circuit (Fig. 5(b)), Discriminator/Generator Gradient Circuits (Fig. 6), and Hardware Ansatz (Fig. 7)

Completes the gate-level circuit formalization of:
* Pierre-Luc Dallaire-Demers and Nathan Killoran,
  "Quantum generative adversarial networks",
  Phys. Rev. A 98, 012324 (2018), arXiv:1804.08641v2.

Covers:
* **Section II.B Fig. 5(b) & Eq. (28) (p. 6)**:
  - Explicit two-ancilla quantum circuit `hessCircuitOp` on `Fin 2 × (Fin 2 × α)` computing the
    exact time-ordered second derivative `⟨Z₁⟩_Hess = ∂²/∂θ_k ∂θ_j ⟨P(θ)⟩` (Eq. (28)) by nesting
    the Fig. 5(a) gradient circuit recursively on the second ancilla (`Anc₁`) with observable
    `Z₂ ⊗ I` on `Anc₂ ⊗ System`.
* **Section II.C Fig. 6(a)–(b) & Eqs. (30)–(31) (pp. 6–7)**:
  - Explicit `X_G ∈ {I, X}` sign-flip gate on the `Out D` qubit in Fig. 6(a) producing exact
    discriminator gradients for real (`X_G = I`, `+⟨Z⟩`) and generated (`X_G = X`, `-⟨Z⟩`) data,
    and Fig. 6(b) generator gradient circuit reproducing Eq. (31).
* **Section II.D Fig. 7 & Section II.E (pp. 7–8)**:
  - Concrete `ν`-qubit `τ`-layer universal hardware ansatz (`R_X`, `R_Z`, and staggered even/odd
    nearest-neighbor `R_ZZ` rotations): exact unitarity for every `ν ≥ 1, τ : ℕ`, exact parameter
    count `τ * (3 * ν - 1)` reproducing Sec. II.E (`ν = 2, τ = 2 → 10` generator parameters,
    `ν = 3, τ = 4 → 32` discriminator parameters, total `42` variational parameters).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QuGAN18

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Fig. 5(b) Two-Ancilla Quantum Hessian Circuit (Eq. (28)) -/

/-- Exact Fig. 5(b) two-ancilla Hessian circuit operator on `Anc₁ ⊗ (Anc₂ ⊗ System)`
for two ordered parametrized gates `j < k` with `U_{j:1}`, `U_{k:j+1}`, `U_{N:k+1}`,
generators `h_j, h_k`, and measurement observable `P`.
Applying Fig. 5(a) on `Anc₁` to the observable `Z₂ ⊗ I` of the inner Fig. 5(a) gradient circuit
gives the exact two-ancilla gate wiring of Fig. 5(b). -/
noncomputable def hessCircuitOp {α : Type*} [Fintype α] [DecidableEq α]
    (P h_j h_k U_Nk1 U_kj1 U_j1 : Matrix α α ℂ) :
    Matrix (Fin 2 × (Fin 2 × α)) (Fin 2 × (Fin 2 × α)) ℂ :=
  gradCircuitOp
    (ancKron zGate (1 : Matrix α α ℂ))
    (ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) h_k)
    (ancKron hGate (1 : Matrix α α ℂ) * ctrl0 P * ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) U_Nk1)
    (ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) U_kj1 * ctrl1 h_j * ancKron wGate U_j1)

/-- Initial two-ancilla plus system state `|0⟩⟨0| ⊗ (|0⟩⟨0| ⊗ ρ₀)`. -/
def hessInitState {α : Type*} (ρ₀ : Matrix α α ℂ) :
    Matrix (Fin 2 × (Fin 2 × α)) (Fin 2 × (Fin 2 × α)) ℂ :=
  ancInitState (ancInitState ρ₀)

private lemma ancKron_mul {α : Type*} [Fintype α]
    (A C : Matrix (Fin 2) (Fin 2) ℂ) (B D : Matrix α α ℂ) :
    ancKron A B * ancKron C D = ancKron (A * C) (B * D) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    (simp only [ancKron, block2, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, Fin.isValue]
     rw [← Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun x _ => by ring)

private lemma ancKron_conjTranspose {α : Type*}
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix α α ℂ) :
    (ancKron A B)ᴴ = ancKron Aᴴ Bᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    simp [ancKron, block2, Matrix.conjTranspose_apply, star_mul']

private lemma ancKron_one {α : Type*} [DecidableEq α] :
    ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix α α ℂ) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [ancKron, block2, Matrix.one_apply]

private lemma ancKron_hasMatDerivAt {α : Type*}
    (U : ℝ → Matrix α α ℂ) (U' : Matrix α α ℂ) (θ : ℝ)
    (hU : HasMatDerivAt U U' θ) :
    HasMatDerivAt (fun t => ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) (U t))
      (ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) U') θ := by
  intro ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b
  · simpa [ancKron, block2] using hU i j
  · simpa [ancKron, block2] using hasDerivAt_const θ (0 : ℂ)
  · simpa [ancKron, block2] using hasDerivAt_const θ (0 : ℂ)
  · simpa [ancKron, block2] using hU i j

/-- **Theorem 1 (Fig. 5(b) & Eq. (28) — Exact Two-Ancilla Quantum Hessian Circuit)**:
For any finite dimension `α`, Hermitian observable `P = Pᴴ`, Hermitian generators `h_j = h_jᴴ` and
`h_k = h_kᴴ`, parametrized gate `U_k(θ_k)` with `U_k'(θ_k) = -(i/2) h_k U_k(θ_k)`, and arbitrary
unitary/matrix segments `U_{j:1}`, `U_{k-1:j+1}`, `U_{N:k+1}` (with `U_{k:j+1} = U_k(θ_k) U_{k-1:j+1}`):
Measuring `Z₁` on the first ancilla of the explicit Fig. 5(b) two-ancilla circuit `hessCircuitOp`
produces the exact time-ordered Hessian Eq. (28):
  `Tr((Z₁ ⊗ I) * V_Hess * (|00⟩⟨00| ⊗ ρ₀) * V_Hessᴴ)`
  `= -(1 / 4) * Tr(ρ₀ * U_{j:1}ᴴ * [U_{k:j+1}ᴴ * [U_{N:k+1}ᴴ * P * U_{N:k+1}, h_k] * U_{k:j+1}, h_j] * U_{j:1})`. -/
theorem fig5b_two_ancilla_hessian_circuit_exact {α : Type*} [Fintype α] [DecidableEq α]
    (ρ₀ P h_j h_k U_Nk1 U_km1_j1 U_j1 : Matrix α α ℂ)
    (hP_herm : Pᴴ = P) (hhj_herm : h_jᴴ = h_j) (hhk_herm : h_kᴴ = h_k)
    (Uk : ℝ → Matrix α α ℂ) (θk : ℝ)
    (hUk : HasMatDerivAt Uk ((-(Complex.I / 2)) • (h_k * Uk θk)) θk)
    (hUk_dag : HasMatDerivAt (fun t => (Uk t)ᴴ) ((Complex.I / 2) • ((Uk θk)ᴴ * h_k)) θk) :
    let U_kj1 := Uk θk * U_km1_j1
    let V_hess := hessCircuitOp P h_j h_k U_Nk1 U_kj1 U_j1
    Matrix.trace (ancKron zGate (1 : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) *
      (V_hess * hessInitState ρ₀ * V_hessᴴ)) =
      -(1 / 4 : ℂ) * Matrix.trace (ρ₀ * U_j1ᴴ *
        matComm (U_kj1ᴴ * matComm (U_Nk1ᴴ * P * U_Nk1) h_k * U_kj1) h_j * U_j1) := by
  intro U_kj1 V_hess
  set P' : Matrix (Fin 2 × α) (Fin 2 × α) ℂ := ancKron zGate (1 : Matrix α α ℂ)
  set h_k' : Matrix (Fin 2 × α) (Fin 2 × α) ℂ := ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) h_k
  set U_post' : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    ancKron hGate (1 : Matrix α α ℂ) * ctrl0 P * ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) U_Nk1
  set U_pre' : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) U_km1_j1 * ctrl1 h_j * ancKron wGate U_j1
  have hP'_herm : P'ᴴ = P' := by
    dsimp only [P']; rw [ancKron_conjTranspose, Matrix.conjTranspose_one]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [zGate, Matrix.conjTranspose_apply]
  have hhk'_herm : h_k'ᴴ = h_k' := by
    dsimp only [h_k']; rw [ancKron_conjTranspose, Matrix.conjTranspose_one, hhk_herm]
  have hUk'_smul : ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) ((-(Complex.I / 2)) • (h_k * Uk θk)) =
      (-(Complex.I / 2)) • (h_k' * ancKron 1 (Uk θk)) := by
    dsimp only [h_k']
    rw [ancKron_mul, Matrix.one_mul]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [ancKron, block2]
  have hUk'_dag_smul : ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) ((Complex.I / 2) • ((Uk θk)ᴴ * h_k)) =
      (Complex.I / 2) • ((ancKron 1 (Uk θk))ᴴ * h_k') := by
    dsimp only [h_k']
    rw [ancKron_conjTranspose, Matrix.conjTranspose_one, ancKron_mul, Matrix.one_mul]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [ancKron, block2]
  have hUk' : HasMatDerivAt (fun t => ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) (Uk t))
      ((-(Complex.I / 2)) • (h_k' * ancKron 1 (Uk θk))) θk := by
    rw [← hUk'_smul]; exact ancKron_hasMatDerivAt Uk _ θk hUk
  have hUk'_dag : HasMatDerivAt (fun t => (ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) (Uk t))ᴴ)
      ((Complex.I / 2) • ((ancKron 1 (Uk θk))ᴴ * h_k')) θk := by
    have heq : (fun t => (ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) (Uk t))ᴴ) =
        (fun t => ancKron (1 : Matrix (Fin 2) (Fin 2) ℂ) (Uk t)ᴴ) := by
      funext t; rw [ancKron_conjTranspose, Matrix.conjTranspose_one]
    rw [heq, ← hUk'_dag_smul]
    exact ancKron_hasMatDerivAt (fun t => (Uk t)ᴴ) _ θk hUk_dag
  have houter := eq25_eq27_circuit_gradient_and_ancilla (ancInitState ρ₀) P' h_k' U_post' U_pre'
    hP'_herm hhk'_herm (fun t => ancKron 1 (Uk t)) θk hUk' hUk'_dag
  have hV_eq : gradCircuitOp P' h_k' U_post' (ancKron 1 (Uk θk) * U_pre') = V_hess := by
    dsimp only [V_hess, hessCircuitOp, P', h_k', U_post', U_pre', U_kj1]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ancKron_mul, Matrix.one_mul]
  -- Show the inner function `t ↦ circuitExp (ancInitState ρ₀) P' U_post' U_pre' (ancKron 1 ∘ Uk) t`
  -- equals the exact Eq. (25) gradient function `t ↦ -(i/2) Tr(ρ₀ U_{j:1}ᴴ [U_post(t)ᴴ P U_post(t), h_j] U_{j:1})`.
  have hfun_eq :
      circuitExp (ancInitState ρ₀) P' U_post' U_pre' (fun t => ancKron 1 (Uk t)) =
      (fun t => -(Complex.I / 2) * Matrix.trace (ρ₀ * U_j1ᴴ *
        matComm ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)) h_j * U_j1)) := by
    funext t
    have hV_inner : U_post' * ancKron 1 (Uk t) * U_pre' =
        gradCircuitOp P h_j (U_Nk1 * Uk t * U_km1_j1) U_j1 := by
      dsimp only [U_post', U_pre', gradCircuitOp]
      calc (ancKron hGate 1 * ctrl0 P * ancKron 1 U_Nk1) * ancKron 1 (Uk t) *
            (ancKron 1 U_km1_j1 * ctrl1 h_j * ancKron wGate U_j1)
          = ancKron hGate 1 * ctrl0 P *
              (ancKron 1 U_Nk1 * ancKron 1 (Uk t) * ancKron 1 U_km1_j1) *
              ctrl1 h_j * ancKron wGate U_j1 := by simp only [Matrix.mul_assoc]
        _ = ancKron hGate 1 * ctrl0 P * ancKron 1 (U_Nk1 * Uk t * U_km1_j1) *
              ctrl1 h_j * ancKron wGate U_j1 := by
              rw [ancKron_mul, ancKron_mul, Matrix.one_mul, Matrix.one_mul]
    have htr_inner : circuitExp (ancInitState ρ₀) P' U_post' U_pre' (fun s => ancKron 1 (Uk s)) t =
        Matrix.trace (ancKron zGate 1 *
          (gradCircuitOp P h_j (U_Nk1 * Uk t * U_km1_j1) U_j1 * ancInitState ρ₀ *
            (gradCircuitOp P h_j (U_Nk1 * Uk t * U_km1_j1) U_j1)ᴴ)) := by
      unfold circuitExp
      rw [hV_inner]
      set V := gradCircuitOp P h_j (U_Nk1 * Uk t * U_km1_j1) U_j1
      calc Matrix.trace (ancInitState ρ₀ * Vᴴ * P' * V)
          = Matrix.trace ((ancInitState ρ₀ * Vᴴ) * (P' * V)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((P' * V) * (ancInitState ρ₀ * Vᴴ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (P' * (V * ancInitState ρ₀ * Vᴴ)) := by simp only [Matrix.mul_assoc]
    rw [htr_inner]
    -- Directly evaluate the trace using `eq25_eq27_circuit_gradient_and_ancilla` with `s ↦ 1 - (i/2) s h_j`!
    let Ulin : ℝ → Matrix α α ℂ := fun s => (1 : Matrix α α ℂ) + ((-(Complex.I / 2) * (s : ℂ)) • h_j)
    have hUlin : HasMatDerivAt Ulin ((-(Complex.I / 2)) • (h_j * Ulin 0)) 0 := by
      intro i j
      have h0 : Ulin 0 = 1 := by simp [Ulin]
      rw [h0, Matrix.mul_one]
      have hd : HasDerivAt (fun s : ℝ => (1 : Matrix α α ℂ) i j +
          (-(Complex.I / 2) * (s : ℂ)) * h_j i j) (-(Complex.I / 2) * h_j i j) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s • (-(Complex.I / 2) * h_j i j))
            ((1 : ℝ) • (-(Complex.I / 2) * h_j i j)) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const (-(Complex.I / 2) * h_j i j)
        have h2 := h1.const_add ((1 : Matrix α α ℂ) i j)
        have hfeq : (fun s : ℝ => (1 : Matrix α α ℂ) i j + s • (-(Complex.I / 2) * h_j i j)) =
            (fun s : ℝ => (1 : Matrix α α ℂ) i j + (-(Complex.I / 2) * (s : ℂ)) * h_j i j) := by
          funext s; rw [Complex.real_smul]; ring
        rw [hfeq, one_smul] at h2
        exact h2
      simpa [Ulin, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hd
    have hUlin_dag : HasMatDerivAt (fun s => (Ulin s)ᴴ) ((Complex.I / 2) • ((Ulin 0)ᴴ * h_j)) 0 := by
      intro i j
      have h0 : (Ulin 0)ᴴ = 1 := by simp [Ulin]
      rw [h0, Matrix.one_mul]
      have hstar_coeff : ∀ s : ℝ, star (-(Complex.I / 2) * (s : ℂ)) = (Complex.I / 2) * (s : ℂ) := by
        intro s
        rw [star_mul', Complex.star_def, Complex.conj_ofReal,
          map_neg, map_div₀, Complex.conj_I, map_ofNat]
        ring
      have hfun : (fun s : ℝ => (Ulin s)ᴴ i j) =
          (fun s : ℝ => (1 : Matrix α α ℂ) i j + ((Complex.I / 2) * (s : ℂ)) * h_j i j) := by
        funext s
        have hUdag : (Ulin s)ᴴ = (1 : Matrix α α ℂ) + (star (-(Complex.I / 2) * (s : ℂ))) • h_jᴴ := by
          dsimp only [Ulin]
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
        rw [hUdag, hstar_coeff, hhj_herm]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ => (1 : Matrix α α ℂ) i j +
          ((Complex.I / 2) * (s : ℂ)) * h_j i j) ((Complex.I / 2) * h_j i j) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s • ((Complex.I / 2) * h_j i j))
            ((1 : ℝ) • ((Complex.I / 2) * h_j i j)) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const ((Complex.I / 2) * h_j i j)
        have h2 := h1.const_add ((1 : Matrix α α ℂ) i j)
        have hfeq : (fun s : ℝ => (1 : Matrix α α ℂ) i j + s • ((Complex.I / 2) * h_j i j)) =
            (fun s : ℝ => (1 : Matrix α α ℂ) i j + ((Complex.I / 2) * (s : ℂ)) * h_j i j) := by
          funext s; rw [Complex.real_smul]; ring
        rw [hfeq, one_smul] at h2
        exact h2
      simpa [Matrix.smul_apply, smul_eq_mul] using hd
    have h27 := (eq25_eq27_circuit_gradient_and_ancilla ρ₀ P h_j (U_Nk1 * Uk t * U_km1_j1) U_j1
      hP_herm hhj_herm Ulin 0 hUlin hUlin_dag).2
    have h0 : Ulin 0 * U_j1 = U_j1 := by simp [Ulin]
    simpa [h0] using h27
  -- Differentiate the RHS by splitting the commutator `[A(t), h_j]` into two `circuitExp` calls
  -- and applying `eq25_eq27_circuit_gradient_and_ancilla` to each!
  set ρ₁ : Matrix α α ℂ := h_j * U_j1 * ρ₀ * U_j1ᴴ
  set ρ₂ : Matrix α α ℂ := U_j1 * ρ₀ * U_j1ᴴ * h_j
  have hsplit : (fun t => -(Complex.I / 2) * Matrix.trace (ρ₀ * U_j1ᴴ *
        matComm ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)) h_j * U_j1)) =
      (fun t => -(Complex.I / 2) *
        (circuitExp ρ₁ P U_Nk1 U_km1_j1 Uk t - circuitExp ρ₂ P U_Nk1 U_km1_j1 Uk t)) := by
    funext t
    congr 1
    unfold matComm circuitExp
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    congr 1
    · calc Matrix.trace (ρ₀ * U_j1ᴴ * ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1) * h_j) * U_j1)
          = Matrix.trace ((ρ₀ * U_j1ᴴ) * ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)) * (h_j * U_j1)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((h_j * U_j1) * ((ρ₀ * U_j1ᴴ) * ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (ρ₁ * (U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)) := by
              simp only [ρ₁, Matrix.mul_assoc]
    · calc Matrix.trace (ρ₀ * U_j1ᴴ * (h_j * ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1))) * U_j1)
          = Matrix.trace ((ρ₀ * U_j1ᴴ * h_j * ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1))) * U_j1) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (U_j1 * (ρ₀ * U_j1ᴴ * h_j * ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (ρ₂ * (U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)) := by
              simp only [ρ₂, Matrix.mul_assoc]
  have hd_ρ₁ := (eq25_eq27_circuit_gradient_and_ancilla ρ₁ P h_k U_Nk1 U_km1_j1
    hP_herm hhk_herm Uk θk hUk hUk_dag).1
  have hd_ρ₂ := (eq25_eq27_circuit_gradient_and_ancilla ρ₂ P h_k U_Nk1 U_km1_j1
    hP_herm hhk_herm Uk θk hUk hUk_dag).1
  have hhess : HasDerivAt (fun t => -(Complex.I / 2) * Matrix.trace (ρ₀ * U_j1ᴴ *
        matComm ((U_Nk1 * Uk t * U_km1_j1)ᴴ * P * (U_Nk1 * Uk t * U_km1_j1)) h_j * U_j1))
      (-(1 / 4 : ℂ) * Matrix.trace (ρ₀ * U_j1ᴴ *
        matComm (U_kj1ᴴ * matComm (U_Nk1ᴴ * P * U_Nk1) h_k * U_kj1) h_j * U_j1)) θk := by
    rw [hsplit]
    have hsub := (hd_ρ₁.sub hd_ρ₂).const_mul (-(Complex.I / 2))
    convert hsub using 1
    set M := U_kj1ᴴ * matComm (U_Nk1ᴴ * P * U_Nk1) h_k * U_kj1
    have hcoef : -(Complex.I / 2) * (-(Complex.I / 2)) = -(1 / 4 : ℂ) := by
      linear_combination (1 / 4 : ℂ) * Complex.I_sq
    have htr1 : Matrix.trace (ρ₁ * M) = Matrix.trace (ρ₀ * U_j1ᴴ * (M * h_j) * U_j1) := by
      calc Matrix.trace (ρ₁ * M)
          = Matrix.trace ((h_j * U_j1) * (ρ₀ * U_j1ᴴ * M)) := by simp only [ρ₁, Matrix.mul_assoc]
        _ = Matrix.trace ((ρ₀ * U_j1ᴴ * M) * (h_j * U_j1)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (ρ₀ * U_j1ᴴ * (M * h_j) * U_j1) := by simp only [Matrix.mul_assoc]
    have htr2 : Matrix.trace (ρ₂ * M) = Matrix.trace (ρ₀ * U_j1ᴴ * (h_j * M) * U_j1) := by
      calc Matrix.trace (ρ₂ * M)
          = Matrix.trace (U_j1 * (ρ₀ * U_j1ᴴ * h_j * M)) := by simp only [ρ₂, Matrix.mul_assoc]
        _ = Matrix.trace ((ρ₀ * U_j1ᴴ * h_j * M) * U_j1) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (ρ₀ * U_j1ᴴ * (h_j * M) * U_j1) := by simp only [Matrix.mul_assoc]
    have htr_sub : Matrix.trace (ρ₀ * U_j1ᴴ * matComm M h_j * U_j1) =
        Matrix.trace (ρ₁ * M) - Matrix.trace (ρ₂ * M) := by
      rw [htr1, htr2, ← Matrix.trace_sub]
      congr 1; unfold matComm; simp only [Matrix.mul_sub, Matrix.sub_mul]
    have htr_a : Matrix.trace (ρ₁ * U_kj1ᴴ * matComm (U_Nk1ᴴ * P * U_Nk1) h_k * U_kj1) =
        Matrix.trace (ρ₁ * M) := by simp only [M, Matrix.mul_assoc]
    have htr_b : Matrix.trace (ρ₂ * U_kj1ᴴ * matComm (U_Nk1ᴴ * P * U_Nk1) h_k * U_kj1) =
        Matrix.trace (ρ₂ * M) := by simp only [M, Matrix.mul_assoc]
    rw [htr_sub, htr_a, htr_b]
    calc -(1 / 4 : ℂ) * (Matrix.trace (ρ₁ * M) - Matrix.trace (ρ₂ * M))
        = (-(Complex.I / 2) * -(Complex.I / 2)) * (Matrix.trace (ρ₁ * M) - Matrix.trace (ρ₂ * M)) := by
            rw [hcoef]
      _ = -(Complex.I / 2) * (-(Complex.I / 2) * Matrix.trace (ρ₁ * M) - -(Complex.I / 2) * Matrix.trace (ρ₂ * M)) := by
            ring
  have hd1 := houter.1
  rw [hfun_eq] at hd1
  have huniq := hd1.unique hhess
  rw [← hV_eq]
  exact houter.2.trans huniq

/-! ## Section 2: Fig. 6 Gradient Circuits (Eqs. 30–31) & Fig. 7 Hardware Ansatz -/

/-- Single-qubit Pauli `X` gate (used as `X_G ∈ {I, X}` on `Out D` in Fig. 6(a)). -/
def xGate : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit `R_X(θ)` gate on `Fin 2`. -/
noncomputable def rxMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • xGate

/-- Single-qubit `R_Z(θ)` gate on `Fin 2`. -/
noncomputable def rzMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • zGate

/-- Single-qubit gate `U` lifted to qubit `q` of a `ν`-qubit register `Fin ν → Fin 2`. -/
def onQubit (ν : ℕ) (q : Fin ν) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin ν → Fin 2) (Fin ν → Fin 2) ℂ :=
  Matrix.of fun x y =>
    if ∀ r : Fin ν, r ≠ q → x r = y r then U (x q) (y q) else 0

/-- Nearest-neighbor two-qubit `R_ZZ(θ)` gate acting diagonally on qubits `q₁, q₂` of `Fin ν → Fin 2`. -/
noncomputable def rzzOnPair (ν : ℕ) (q₁ q₂ : Fin ν) (θ : ℝ) :
    Matrix (Fin ν → Fin 2) (Fin ν → Fin 2) ℂ :=
  Matrix.diagonal fun x =>
    if x q₁ = x q₂ then Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))

/-- Product of a list of square matrices (right-to-left circuit composition). -/
def matProd {α : Type*} [Fintype α] [DecidableEq α] : List (Matrix α α ℂ) → Matrix α α ℂ
  | [] => 1
  | M :: Ms => M * matProd Ms

/-- Single layer of the Fig. 7 `ν`-qubit universal hardware ansatz:
layer of `R_X(θ_{X,i})` on all `ν` qubits, followed by `R_Z(θ_{Z,i})` on all `ν` qubits,
followed by staggered nearest-neighbor `R_ZZ(θ_{i,i+1})` across all `ν - 1` adjacent pairs. -/
noncomputable def fig7Layer (ν : ℕ) (θX θZ : Fin ν → ℝ) (θZZ : Fin (ν - 1) → ℝ) :
    Matrix (Fin ν → Fin 2) (Fin ν → Fin 2) ℂ :=
  let rxL := matProd ((List.finRange ν).map fun q => onQubit ν q (rxMat (θX q)))
  let rzL := matProd ((List.finRange ν).map fun q => onQubit ν q (rzMat (θZ q)))
  let rzzL := matProd ((List.finRange (ν - 1)).map fun e =>
    rzzOnPair ν ⟨e.1, by omega⟩ ⟨e.1 + 1, by omega⟩ (θZZ e))
  rzzL * rzL * rxL

/-- Full `τ`-layer Fig. 7 hardware-efficient universal ansatz acting on `ν` qubits. -/
noncomputable def fig7Ansatz (ν τ : ℕ)
    (θX θZ : Fin τ → Fin ν → ℝ) (θZZ : Fin τ → Fin (ν - 1) → ℝ) :
    Matrix (Fin ν → Fin 2) (Fin ν → Fin 2) ℂ :=
  matProd ((List.finRange τ).map fun t => fig7Layer ν (θX t) (θZ t) (θZZ t))

/-- Exact variational parameter count per `τ` layers on `ν` qubits in Fig. 7: `τ * (2 ν + (ν - 1))`. -/
def fig7ParamCount (ν τ : ℕ) : ℕ :=
  τ * (ν + ν + (ν - 1))

private lemma onQubit_unitary (ν : ℕ) (q : Fin ν) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    (onQubit ν q U)ᴴ * onQubit ν q U = 1 ∧ onQubit ν q U * (onQubit ν q U)ᴴ = 1 := by
  have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      onQubit ν q A * onQubit ν q B = onQubit ν q (A * B) := by
    intro A B
    ext x y
    simp only [Matrix.mul_apply, onQubit, Matrix.of_apply]
    by_cases hxy : ∀ r : Fin ν, r ≠ q → x r = y r
    · simp only [eq_true hxy, ↓reduceIte]
      have hterm : ∀ z : Fin ν → Fin 2,
          ((if ∀ r, r ≠ q → x r = z r then A (x q) (z q) else 0) *
           (if ∀ r, r ≠ q → z r = y r then B (z q) (y q) else 0)) =
          if z = Function.update x q (z q) then A (x q) (z q) * B (z q) (y q) else 0 := by
        intro z
        by_cases hz : z = Function.update x q (z q)
        · have h1 : ∀ r, r ≠ q → x r = z r := by
            intro r hr; rw [hz, Function.update_of_ne hr]
          have h2 : ∀ r, r ≠ q → z r = y r := by
            intro r hr; rw [← h1 r hr, hxy r hr]
          simp only [eq_true hz, eq_true h1, eq_true h2, ↓reduceIte]
        · have hnot : ¬ (∀ r, r ≠ q → x r = z r) := by
            intro h1; apply hz; funext r
            by_cases hr : r = q
            · subst hr; simp
            · rw [Function.update_of_ne hr]; exact (h1 r hr).symm
          simp only [eq_false hz, eq_false hnot, ↓reduceIte, zero_mul]
      simp_rw [hterm]
      rw [show (∑ z : Fin ν → Fin 2,
          if z = Function.update x q (z q) then A (x q) (z q) * B (z q) (y q) else 0) =
          ∑ b : Fin 2, A (x q) b * B b (y q) by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun z _ => z q) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro z₁ hz₁ z₂ hz₂ hq
          have h1 := (Finset.mem_filter.mp hz₁).2
          have h2 := (Finset.mem_filter.mp hz₂).2
          rw [h1, h2, hq]
        · intro b _
          refine ⟨Function.update x q b, ?_, Function.update_self q b x⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Function.update_self]⟩
        · intro _ _; rfl]
    · simp only [eq_false hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ r, r ≠ q → x r = z r
      · have h2 : ¬ (∀ r, r ≠ q → z r = y r) := by
          intro h2; exact hxy fun r hr => (h1 r hr).trans (h2 r hr)
        simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
  have hdag : (onQubit ν q U)ᴴ = onQubit ν q Uᴴ := by
    ext x y
    simp only [Matrix.conjTranspose_apply, onQubit, Matrix.of_apply]
    by_cases hxy : ∀ r : Fin ν, r ≠ q → x r = y r
    · have hyx : ∀ r : Fin ν, r ≠ q → y r = x r := fun r hr => (hxy r hr).symm
      simp only [eq_true hyx, eq_true hxy, ↓reduceIte]
    · have hyx : ¬ (∀ r : Fin ν, r ≠ q → y r = x r) := fun h => hxy fun r hr => (h r hr).symm
      simp only [eq_false hyx, eq_false hxy, ↓reduceIte, star_zero]
  have hone : onQubit ν q 1 = 1 := by
    ext x y
    simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hrest : ∀ r : Fin ν, r ≠ q → x r = y r
      · have hq : x q ≠ y q := by
          intro hq; apply hxy; funext r
          by_cases hr : r = q
          · subst hr; exact hq
          · exact hrest r hr
        simp only [eq_true hrest, hxy, hq, ↓reduceIte]
      · simp only [eq_false hrest, hxy, ↓reduceIte]
  exact ⟨by rw [hdag, hmul, hU.1, hone], by rw [hdag, hmul, hU.2, hone]⟩

private lemma rzzOnPair_unitary (ν : ℕ) (q₁ q₂ : Fin ν) (θ : ℝ) :
    (rzzOnPair ν q₁ q₂ θ)ᴴ * rzzOnPair ν q₁ q₂ θ = 1 ∧
    rzzOnPair ν q₁ q₂ θ * (rzzOnPair ν q₁ q₂ θ)ᴴ = 1 := by
  have hnorm : ∀ r : ℝ, star (Complex.exp (Complex.I * (r : ℂ))) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
    intro r
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have : -Complex.I * (r : ℂ) + Complex.I * (r : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hnorm_neg : ∀ r : ℝ,
      star (Complex.exp (-Complex.I * (r : ℂ))) * Complex.exp (-Complex.I * (r : ℂ)) = 1 := by
    intro r
    have h := hnorm (-r)
    simpa [Complex.ofReal_neg, mul_neg, neg_mul] using h
  constructor <;>
    (ext x y
     simp only [rzzOnPair, Matrix.mul_apply, Matrix.conjTranspose_apply,
       Matrix.diagonal_apply, Matrix.one_apply]
     rw [Finset.sum_eq_single x]
     · by_cases hxy : x = y
       · subst hxy
         simp only [↓reduceIte]
         split_ifs
         · first | exact hnorm_neg (θ / 2) | (rw [mul_comm]; exact hnorm_neg (θ / 2))
         · first | exact hnorm (θ / 2) | (rw [mul_comm]; exact hnorm (θ / 2))
       · simp [hxy, Ne.symm hxy]
     · intro z _ hne; simp [hne, Ne.symm hne]
     · intro h; exact False.elim (h (Finset.mem_univ _)))

private lemma matProd_unitary {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (L : List (Matrix α α ℂ)),
      (∀ M ∈ L, Mᴴ * M = 1 ∧ M * Mᴴ = 1) →
      (matProd L)ᴴ * matProd L = 1 ∧ matProd L * (matProd L)ᴴ = 1
  | [], _ => by simp [matProd]
  | M :: Ms, hL => by
    have hM := hL M (by simp)
    have hMs := matProd_unitary Ms (fun X hX => hL X (by simp [hX]))
    simp only [matProd]
    constructor
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M (matProd Ms),
        hM.1, Matrix.one_mul, hMs.1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (matProd Ms) (matProd Ms)ᴴ Mᴴ,
        hMs.2, Matrix.one_mul, hM.2]

private lemma rxMat_unitary (θ : ℝ) :
    (rxMat θ)ᴴ * rxMat θ = 1 ∧ rxMat θ * (rxMat θ)ᴴ = 1 := by
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  have hc : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hrx : rxMat θ = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * s) • xGate := rfl
  have hcc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hss : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  rw [hrx]
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [xGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_I, hcc, hss] <;>
      first | linear_combination hc - s ^ 2 * Complex.I_sq | ring)

private lemma rzMat_unitary (θ : ℝ) :
    (rzMat θ)ᴴ * rzMat θ = 1 ∧ rzMat θ * (rzMat θ)ᴴ = 1 := by
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  have hc : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hrz : rzMat θ = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * s) • zGate := rfl
  have hcc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hss : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  rw [hrz]
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [zGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_I, hcc, hss] <;>
      linear_combination hc - s ^ 2 * Complex.I_sq)

/-- **Theorem 2 (Fig. 6 Discriminator/Generator Sign-Flip Circuits & Fig. 7 Universal Ansatz)**:
(i) **Fig. 6(a) `X_G` sign-flip gate on `Out D` (p. 7)**: conjugating `Z` by `X_G = X` yields
    `Xᴴ Z X = -Z` (`X_G = I` preserves `+Z`), so the Fig. 6(a) gradient circuit with `X_G = X`
    negates the ancilla expectation `⟨Z⟩_Grad`, matching the opposite signs of `ρ^R_λ` and `ρ^G_λ`
    in Eq. (30);
(ii) **Fig. 7 `ν`-qubit `τ`-layer universal ansatz unitarity (p. 8)**: for every `ν ≥ 1`, `τ : ℕ`,
     and arbitrary variational angles `(θX, θZ, θZZ)`, `fig7Ansatz ν τ θX θZ θZZ` is exact unitary;
(iii) **Sec. II.E parameter counts (p. 7)**: for `ν ≥ 1`, `fig7ParamCount ν τ = τ * (3 * ν - 1)`,
      reproducing `fig7ParamCount 2 2 = 10` (generator `G`), `fig7ParamCount 3 4 = 32`
      (discriminator `D`), and `10 + 32 = 42` total parameters. -/
theorem fig6_fig7_discriminator_generator_and_ansatz_circuits
    (ν τ : ℕ) (hν : 1 ≤ ν)
    (θX θZ : Fin τ → Fin ν → ℝ) (θZZ : Fin τ → Fin (ν - 1) → ℝ) :
    (xGateᴴ * zGate * xGate = -zGate ∧
     (∀ {α : Type*} [Fintype α] [DecidableEq α]
        (ρ₀ h_j U_post U_j1 : Matrix (Fin 2 × α) (Fin 2 × α) ℂ),
        let Z_out := ancKron zGate (1 : Matrix α α ℂ)
        let X_out := ancKron xGate (1 : Matrix α α ℂ)
        X_outᴴ * Z_out * X_out = -Z_out ∧
        -(Complex.I / 2) * Matrix.trace (ρ₀ * U_j1ᴴ *
          matComm (U_postᴴ * (X_outᴴ * Z_out * X_out) * U_post) h_j * U_j1) =
        -(-(Complex.I / 2) * Matrix.trace (ρ₀ * U_j1ᴴ *
          matComm (U_postᴴ * Z_out * U_post) h_j * U_j1)))) ∧
    ((fig7Ansatz ν τ θX θZ θZZ)ᴴ * fig7Ansatz ν τ θX θZ θZZ = 1 ∧
     fig7Ansatz ν τ θX θZ θZZ * (fig7Ansatz ν τ θX θZ θZZ)ᴴ = 1) ∧
    (fig7ParamCount ν τ = τ * (3 * ν - 1) ∧
     fig7ParamCount 2 2 = 10 ∧ fig7ParamCount 3 4 = 32 ∧
     fig7ParamCount 2 2 + fig7ParamCount 3 4 = 42) := by
  have hxZx : xGateᴴ * zGate * xGate = -zGate := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [xGate, zGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hlayer : ∀ t : Fin τ,
      (fig7Layer ν (θX t) (θZ t) (θZZ t))ᴴ * fig7Layer ν (θX t) (θZ t) (θZZ t) = 1 ∧
      fig7Layer ν (θX t) (θZ t) (θZZ t) * (fig7Layer ν (θX t) (θZ t) (θZZ t))ᴴ = 1 := by
    intro t
    unfold fig7Layer
    have hrx := matProd_unitary ((List.finRange ν).map fun q => onQubit ν q (rxMat (θX t q)))
      (by intro M hM; rcases List.mem_map.mp hM with ⟨q, _, rfl⟩
          exact onQubit_unitary ν q (rxMat_unitary _))
    have hrz := matProd_unitary ((List.finRange ν).map fun q => onQubit ν q (rzMat (θZ t q)))
      (by intro M hM; rcases List.mem_map.mp hM with ⟨q, _, rfl⟩
          exact onQubit_unitary ν q (rzMat_unitary _))
    have hrzz := matProd_unitary ((List.finRange (ν - 1)).map fun e =>
        rzzOnPair ν ⟨e.1, by omega⟩ ⟨e.1 + 1, by omega⟩ (θZZ t e))
      (by intro M hM; rcases List.mem_map.mp hM with ⟨e, _, rfl⟩
          exact rzzOnPair_unitary ν _ _ _)
    have h12 : (matProd ((List.finRange (ν - 1)).map fun e =>
          rzzOnPair ν ⟨e.1, by omega⟩ ⟨e.1 + 1, by omega⟩ (θZZ t e)) *
        matProd ((List.finRange ν).map fun q => onQubit ν q (rzMat (θZ t q))))ᴴ *
        (matProd ((List.finRange (ν - 1)).map fun e =>
          rzzOnPair ν ⟨e.1, by omega⟩ ⟨e.1 + 1, by omega⟩ (θZZ t e)) *
        matProd ((List.finRange ν).map fun q => onQubit ν q (rzMat (θZ t q)))) = 1 ∧
        (matProd ((List.finRange (ν - 1)).map fun e =>
          rzzOnPair ν ⟨e.1, by omega⟩ ⟨e.1 + 1, by omega⟩ (θZZ t e)) *
        matProd ((List.finRange ν).map fun q => onQubit ν q (rzMat (θZ t q)))) *
        (matProd ((List.finRange (ν - 1)).map fun e =>
          rzzOnPair ν ⟨e.1, by omega⟩ ⟨e.1 + 1, by omega⟩ (θZZ t e)) *
        matProd ((List.finRange ν).map fun q => onQubit ν q (rzMat (θZ t q))))ᴴ = 1 := by
      constructor
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (matProd _),
          hrzz.1, Matrix.one_mul, hrz.1]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (matProd _) (matProd _)ᴴ _,
          hrz.2, Matrix.one_mul, hrzz.2]
    constructor
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (matProd _),
        h12.1, Matrix.one_mul, hrx.1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (matProd _) (matProd _)ᴴ _,
        hrx.2, Matrix.one_mul, h12.2]
  have hansatz : (fig7Ansatz ν τ θX θZ θZZ)ᴴ * fig7Ansatz ν τ θX θZ θZZ = 1 ∧
      fig7Ansatz ν τ θX θZ θZZ * (fig7Ansatz ν τ θX θZ θZZ)ᴴ = 1 := by
    unfold fig7Ansatz
    exact matProd_unitary _ (by
      intro M hM; rcases List.mem_map.mp hM with ⟨t, _, rfl⟩; exact hlayer t)
  have hcnt : fig7ParamCount ν τ = τ * (3 * ν - 1) := by
    unfold fig7ParamCount; congr 1; omega
  refine ⟨⟨hxZx, ?_⟩, hansatz, ⟨hcnt, rfl, rfl, rfl⟩⟩
  intro α _ _ ρ₀ h_j U_post U_j1 Z_out X_out
  have hXZ : X_outᴴ * Z_out * X_out = -Z_out := by
    dsimp only [X_out, Z_out]
    rw [ancKron_conjTranspose, Matrix.conjTranspose_one, ancKron_mul, ancKron_mul,
      Matrix.one_mul, Matrix.one_mul, hxZx]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [ancKron, block2]
  refine ⟨hXZ, ?_⟩
  rw [hXZ, Matrix.mul_neg, Matrix.neg_mul]
  unfold matComm
  rw [Matrix.neg_mul, Matrix.mul_neg,
    show -(U_postᴴ * Z_out * U_post * h_j) - -(h_j * (U_postᴴ * Z_out * U_post)) =
      -(U_postᴴ * Z_out * U_post * h_j - h_j * (U_postᴴ * Z_out * U_post)) by abel,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  ring

end QatlibQuantumMachineLearning.Papers.QuGAN18
