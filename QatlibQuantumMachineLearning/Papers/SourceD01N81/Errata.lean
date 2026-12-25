module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-!
# Confirmed Errata for Umeano and Kyriienko (2024)

arXiv:2404.07174v2, pp. 3 and 7: Eq. (3) missing −i, Eq. (5) reversed V† P_l V, and Appendix 4^N Pauli-word count on N+1 qubits.
-/

section E001

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace QatlibQuantumMachineLearning.Papers.SourceD01N81.E001

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Quadratic energy `Re ⟨ψ, H ψ⟩` (equals the Rayleigh quotient on unit vectors). -/
noncomputable def energy (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- Normalized ground-state vector: unit norm `⟨ψ, ψ⟩ = 1` and minimum energy among unit vectors. -/
def IsGroundState (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1 ∧
    ∀ φ : ι → ℂ, star φ ⬝ᵥ φ = 1 → energy H ψ ≤ energy H φ

/-- Nondegenerate ground-state gap of at least `Δ`: `ψ` is a normalized ground state and every
unit vector orthogonal to `ψ` has energy at least `energy H ψ + Δ`. -/
def HasGroundGap (H : Matrix ι ι ℂ) (Δ : ℝ) : Prop :=
  ∃ ψ : ι → ℂ, IsGroundState H ψ ∧
    ∀ φ : ι → ℂ, star φ ⬝ᵥ φ = 1 → star ψ ⬝ᵥ φ = 0 →
      energy H ψ + Δ ≤ energy H φ

/-- Eq. (2): linear interpolation `H(t; x) = (1 - t/T) H₀ + (t/T) H₁(x)`. -/
noncomputable def annealingSchedule (H0 : Matrix ι ι ℂ) (H1 : ℝ → Matrix ι ι ℂ)
    (x T t : ℝ) : Matrix ι ι ℂ :=
  (1 - t / T : ℝ) • H0 + (t / T : ℝ) • H1 x

/-- Eq. (3) as printed: time-ordered exponential `𝒯 {exp [∫_0^T H(t) dt]}` with NO `-i` factor.
`orderedEvolution A 0 T` is the Dyson series solving `U' = -A U`, `U(0) = 1`; with `A = -H`
this is `U' = H U`, `U(0) = 1`, the time-ordered exponential of `+H` itself. -/
noncomputable def timeOrderedExpNoI (H : ℝ → Matrix ι ι ℂ) (T : ℝ) : Matrix ι ι ℂ :=
  Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedEvolution (fun t => -H t) 0 T

/-- Adiabaticity conditions on `[0, T]`: positive duration, differentiability in time, a uniform
nondegenerate ground-state gap `Δ > 0` on `[0, T]`, and the dimensionless adiabatic timescale bound
`‖dH/dt‖ ≤ Δ^2` (with `L2Operator` matrix norm; for the linear schedule this is `T ≥ ‖H₁(x)-H₀‖/Δ^2`,
matching `T ∝ 1/Δ_min^2`). A constant schedule with nondegenerate ground state has `deriv H t = 0`,
so it satisfies this for every `T > 0`. -/
def AdiabaticityCondition (H : ℝ → Matrix ι ι ℂ) (T : ℝ) : Prop :=
  0 < T ∧
  Differentiable ℝ H ∧
  ∃ Δ : ℝ, 0 < Δ ∧
    (∀ t ∈ Set.Icc 0 T, HasGroundGap (H t) Δ) ∧
    (∀ t ∈ Set.Icc 0 T, ‖deriv H t‖ ≤ Δ ^ 2)

/-- Literal assertion of p. 3 Eq. (2), Eq. (3) and the following ground-state preparation sentence:
for Hermitian `H₀` and `H₁(x)`, `x ∈ ℝ`, `T > 0`, the propagator printed in Eq. (3) (time-ordered
exponential of `∫ H(t; x) dt` without `-i`) is a unitary quantum propagator and prepares a ground
state of `H₁(x)` from a ground state `ψ₀` of `H₀` as `|ψ_G(x)⟩ = U_T(x)|ψ₀⟩` when adiabaticity
conditions hold. This intentionally preserves the printed formula without `-i`, so the constant
Hermitian counterexample is expected to refute it. -/
def Candidate : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (H0 : Matrix κ κ ℂ) (H1 : ℝ → Matrix κ κ ℂ) (x T : ℝ) (ψ0 : κ → ℂ),
    0 < T →
    H0.IsHermitian →
    (H1 x).IsHermitian →
    IsGroundState H0 ψ0 →
    AdiabaticityCondition (annealingSchedule H0 H1 x T) T →
    (timeOrderedExpNoI (annealingSchedule H0 H1 x T) T ∈ Matrix.unitaryGroup κ ℂ) ∧
      IsGroundState (H1 x)
        ((timeOrderedExpNoI (annealingSchedule H0 H1 x T) T) *ᵥ ψ0)

end QatlibQuantumMachineLearning.Papers.SourceD01N81.E001

end

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.SourceD01N81.E001

private lemma norm_vec_fin_one : star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ (fun _ : Fin 1 => (1 : ℂ)) = 1 := by
  simp [dotProduct]

private lemma energy_one_of_unit {φ : Fin 1 → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    energy (1 : Matrix (Fin 1) (Fin 1) ℂ) φ = 1 := by
  unfold energy
  rw [Matrix.one_mulVec, hφ, Complex.one_re]

private lemma isGroundState_one_of_unit {ψ : Fin 1 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsGroundState (1 : Matrix (Fin 1) (Fin 1) ℂ) ψ := by
  refine ⟨hψ, ?_⟩
  intro φ hφ
  apply le_of_eq
  rw [energy_one_of_unit hψ, energy_one_of_unit hφ]

private lemma hasGroundGap_one_fin_one :
    HasGroundGap (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  refine ⟨fun _ => (1 : ℂ), isGroundState_one_of_unit norm_vec_fin_one, ?_⟩
  intro φ hφ horth
  simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, star_one, one_mul] at horth
  simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply] at hφ
  rw [horth] at hφ
  simp at hφ

private lemma schedule_const :
    annealingSchedule (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 1 =
      (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  funext t
  simp only [annealingSchedule]
  rw [← add_smul]
  have h : (1 : ℝ) - t / 1 + t / 1 = 1 := by ring
  rw [h, one_smul]

private lemma adiabaticity_const :
    AdiabaticityCondition (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 := by
  refine ⟨by norm_num, differentiable_const _, 1, by norm_num, ?_, ?_⟩
  · intro t _ht
    exact hasGroundGap_one_fin_one
  · intro t _ht
    rw [deriv_const]
    norm_num

private lemma timeOrderedExpNoI_const_one :
    timeOrderedExpNoI (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 =
      Matrix.diagonal (fun _ : Fin 1 => ((Real.exp 1 : ℝ) : ℂ)) := by
  have hA : Continuous (fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) := continuous_const
  have hinit :
      (fun u : ℝ => NormedSpace.exp (u • (1 : Matrix (Fin 1) (Fin 1) ℂ))) 0 =
        Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedEvolution
          (fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 := by
    simp [NormedSpace.exp_zero]
  have hf : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => NormedSpace.exp (u • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
      (-((fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) t *
        (fun u : ℝ => NormedSpace.exp (u • (1 : Matrix (Fin 1) (Fin 1) ℂ))) t)) t := by
    intro t
    have hd := hasDerivAt_exp_smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ) t
    convert! hd using 1
    simp
  have hg : ∀ t : ℝ, HasDerivAt
      (Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedEvolution
        (fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) 0)
      (-((fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) t *
        Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedEvolution
          (fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 t)) t :=
    fun t => Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedEvolution_hasDerivAt
      _ continuous_const 0 t
  have heq := Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.ordered_matrix_ode_unique
    (fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) hA
    (fun u : ℝ => NormedSpace.exp (u • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
    (Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedEvolution
      (fun _ : ℝ => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) 0)
    0 hinit hf hg
  have h1 : timeOrderedExpNoI (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 =
      NormedSpace.exp ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    (congrFun heq 1).symm
  rw [h1, one_smul]
  have hone : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 => (1 : ℂ)) :=
    Matrix.diagonal_one.symm
  rw [hone, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Pi.coe_exp, Real.exp_eq_exp_ℝ, NormedSpace.ofReal_exp_ℝ_ℝ]

end QatlibQuantumMachineLearning.Papers.SourceD01N81.E001

/-- Confirmed erratum e001 (§II, p. 3, Eq. (3)): omitting −i in T exp(∫ H dt) produces a non-unitary operator for Hermitian H (e.g. H = I gives e^T ≠ unitary). -/
public theorem QatlibQuantumMachineLearning.Papers.SourceD01N81.eq3_missing_minus_i_nonunitary_refutation : ¬ QatlibQuantumMachineLearning.Papers.SourceD01N81.E001.Candidate := by
  intro hCand
  open QatlibQuantumMachineLearning.Papers.SourceD01N81.E001 in
  have hadi : AdiabaticityCondition
      (annealingSchedule (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 1) 1 := by
    rw [schedule_const]
    exact adiabaticity_const
  open QatlibQuantumMachineLearning.Papers.SourceD01N81.E001 in
  have hres := hCand (Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 1 (fun _ : Fin 1 => (1 : ℂ))
    (by norm_num) Matrix.isHermitian_one Matrix.isHermitian_one
    (isGroundState_one_of_unit norm_vec_fin_one) hadi
  have hmem := hres.1
  rw [QatlibQuantumMachineLearning.Papers.SourceD01N81.E001.schedule_const,
    QatlibQuantumMachineLearning.Papers.SourceD01N81.E001.timeOrderedExpNoI_const_one] at hmem
  have hprod := (Matrix.mem_unitaryGroup_iff').mp hmem
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at hprod
  have happ := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hprod
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply] at happ
  have hstar : star (((Real.exp 1 : ℝ) : ℂ)) = ((Real.exp 1 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hstar] at happ
  have hr_eq : Real.exp 1 * Real.exp 1 = 1 := by exact_mod_cast happ
  have hr : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  nlinarith

end E001

section E002

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace SourceD01N81.ErratumE002

/-- Literal printed expansion asserted in Sec. II 'Feature map spectrum' (arXiv:2404.07174v2, p. 3):
Eq. (5) `exp{-i t_m x H_G} = V (∑_l exp(-i t_m λ_l x) P_l) V†`, the diagonalization of `H_G` by `V`
with distinct eigenvalues `lam l` and projectors `P l` summing to one, and Eq. (b) with the printed
transition matrix (c) `w_l^{(m)} = W_{m+1} V† P_l V W_m`. Here `Wm` is `W_m` and `WmNext` is `W_{m+1}`.
The conjugation order in (c) is intentionally kept verbatim (`V†` then `V`), not repaired. -/
noncomputable def Candidate : Prop :=
  ∀ (d L : ℕ) (HG V : Matrix (Fin d) (Fin d) ℂ) (P : Fin L → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin L → ℝ) (Wm WmNext : Matrix (Fin d) (Fin d) ℂ) (t x : ℝ),
    V * V.conjTranspose = 1 →
    V.conjTranspose * V = 1 →
    Function.Injective lam →
    (∀ l, P l * P l = P l) →
    (∑ l, P l) = 1 →
    HG = V * (∑ l, (lam l : ℂ) • P l) * V.conjTranspose →
    NormedSpace.exp ((-Complex.I * (t : ℂ) * (x : ℂ)) • HG) =
      V * (∑ l, Complex.exp (-Complex.I * (t : ℂ) * (lam l : ℂ) * (x : ℂ)) • P l) * V.conjTranspose →
    WmNext * NormedSpace.exp ((-Complex.I * (t : ℂ) * (x : ℂ)) • HG) * Wm =
      ∑ l, Complex.exp (-Complex.I * (t : ℂ) * (lam l : ℂ) * (x : ℂ)) •
        (WmNext * V.conjTranspose * P l * V * Wm)

end SourceD01N81.ErratumE002

end

open scoped Matrix.Norms.L2Operator

namespace SourceD01N81.ErratumE002.Wit

/-- Cyclic permutation matrix on `Fin 3`: unitary and real orthogonal. -/
noncomputable def V : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- Standard coordinate rank-one projectors `E_ll`, idempotent and summing to one. -/
noncomputable def P (l : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun j => if j = l then 1 else 0)

/-- Distinct real eigenvalues `0, 1, 2`. -/
noncomputable def lam : Fin 3 → ℝ := ![0, 1, 2]

/-- Hermitian matrix `diag (1, 2, 0) = V diag (0, 1, 2) V†`. -/
noncomputable def HG : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 2, 0]

theorem V_unitary_left : V * V.conjTranspose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem V_unitary_right : V.conjTranspose * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem lam_inj : Function.Injective lam := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [lam]

theorem P_idem (l : Fin 3) : P l * P l = P l := by
  ext i j
  by_cases h : i = j <;> by_cases hl : j = l <;>
    simp [P, h, hl]

theorem sum_P : (∑ l, P l) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.sum_apply]

theorem sum_smul_P (c : Fin 3 → ℂ) : (∑ l, c l • P l) = Matrix.diagonal c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.sum_apply]

/-- Conjugation by `V` moves coordinate projector `E_ll` to `E_(σ l)(σ l)` with `σ = (0 ↦ 2, 1 ↦ 0, 2 ↦ 1)`. -/
theorem V_mul_diagonal_conj (v : Fin 3 → ℂ) :
    V * Matrix.diagonal v * V.conjTranspose = Matrix.diagonal ![v 1, v 2, v 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul_diagonal]

theorem HG_eq : HG = V * (∑ l, (lam l : ℂ) • P l) * V.conjTranspose := by
  have hS : (∑ l, (lam l : ℂ) • P l) = Matrix.diagonal ![0, 1, 2] := by
    rw [sum_smul_P]
    apply congrArg Matrix.diagonal
    funext l
    fin_cases l <;> simp [lam]
  rw [hS, V_mul_diagonal_conj]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp

/-- Value of `exp (-iπ)` appearing in diagonal entry `1` and in eigenvalue `lam 1 = 1`. -/
theorem E0 : Complex.exp ((-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * (1 : ℂ)) = -1 := by
  have harg : (-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * (1 : ℂ) =
      -(((Real.pi : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_neg_pi_mul_I]

/-- Value of `exp (-2πi)` appearing in diagonal entry `2` of `HG`. -/
theorem E1 : Complex.exp ((-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * (2 : ℂ)) = 1 := by
  have harg : (-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * (2 : ℂ) =
      -((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- Value of `exp (0)` appearing in diagonal entry `0` of `HG`. -/
theorem E2 : Complex.exp ((-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * (0 : ℂ)) = 1 := by
  rw [mul_zero, Complex.exp_zero]

theorem C_lam0 : Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
    (1 : ℂ) := by
  norm_num

theorem C_lam1 : Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
    (-1 : ℂ) := by
  have harg : -Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
      -(((Real.pi : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_neg_pi_mul_I]

theorem C_lam2 : Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * ((2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
    (1 : ℂ) := by
  have harg : -Complex.I * ((Real.pi : ℝ) : ℂ) * ((2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
      -((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- The three scalar weights `exp (-i t lam l x)` at `t = π`, `x = 1` are `(1, -1, 1)`. -/
theorem C_eq : (fun l => Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * (lam l : ℂ) * ((1 : ℝ) : ℂ))) =
    (![1, -1, 1] : Fin 3 → ℂ) := by
  funext l
  fin_cases l
  · exact C_lam0
  · exact C_lam1
  · exact C_lam2

/-- Left side of the exponent hypothesis: `exp (-iπ HG) = diag (-1, 1, 1)`. -/
theorem exp_LHS : NormedSpace.exp ((-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) • HG) =
    Matrix.diagonal ![-1, 1, 1] := by
  have hsm : (-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) • HG =
      Matrix.diagonal (fun j =>
        (-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * (![1, 2, 0] j)) := by
    change _ • Matrix.diagonal (![1, 2, 0] : Fin 3 → ℂ) = _
    rw [← Matrix.diagonal_smul]
    apply congrArg Matrix.diagonal
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsm, Matrix.exp_diagonal, Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ]
  apply congrArg Matrix.diagonal
  funext j
  fin_cases j
  · exact E0
  · exact E1
  · exact E2

/-- Right side of the exponent hypothesis also equals `diag (-1, 1, 1)`, so the hypothesis genuinely holds. -/
theorem exp_RHS : V * (∑ l, Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * (lam l : ℂ) * ((1 : ℝ) : ℂ)) • P l) *
      V.conjTranspose = Matrix.diagonal ![-1, 1, 1] := by
  rw [sum_smul_P, C_eq, V_mul_diagonal_conj]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp

theorem hexp7 : NormedSpace.exp ((-Complex.I * ((Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) • HG) =
    V * (∑ l, Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * (lam l : ℂ) * ((1 : ℝ) : ℂ)) • P l) *
      V.conjTranspose :=
  exp_LHS.trans exp_RHS.symm

/-- The adjoint conjugation order in the printed right-hand side produces `diag (1, 1, -1)` instead. -/
theorem V_conj_mul_diagonal (v : Fin 3 → ℂ) :
    V.conjTranspose * Matrix.diagonal v * V = Matrix.diagonal ![v 2, v 0, v 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]

theorem sum_conj_smul_P (c : Fin 3 → ℂ) :
    (∑ l, c l • (V.conjTranspose * P l * V)) = V.conjTranspose * Matrix.diagonal c * V := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, P, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply]

theorem conj_sum_RHS : (∑ l, Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * (lam l : ℂ) * ((1 : ℝ) : ℂ)) •
      (V.conjTranspose * P l * V)) = Matrix.diagonal ![1, 1, -1] := by
  rw [sum_conj_smul_P]
  have hS : (fun l => Complex.exp (-Complex.I * ((Real.pi : ℝ) : ℂ) * (lam l : ℂ) * ((1 : ℝ) : ℂ))) =
      (![1, -1, 1] : Fin 3 → ℂ) := C_eq
  rw [hS, V_conj_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp

end SourceD01N81.ErratumE002.Wit

open SourceD01N81.ErratumE002.Wit

/-- Confirmed erratum e002 (§II, p. 3, after Eq. (5)): printing w_l^{(m)} = W_{m+1} V† P_l V W_m reverses the conjugation order relative to Eq. (5)'s V (∑ e^{-i t_m λ_l x} P_l) V†. -/
public theorem QatlibQuantumMachineLearning.Papers.SourceD01N81.eq5_reversed_conjugation_order_refutation : ¬ SourceD01N81.ErratumE002.Candidate := by
  intro h
  have hcon := h 3 3 HG V P lam 1 1 (Real.pi : ℝ) (1 : ℝ)
    V_unitary_left V_unitary_right lam_inj P_idem sum_P HG_eq hexp7
  simp only [one_mul, mul_one] at hcon
  rw [exp_LHS, conj_sum_RHS] at hcon
  have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) hcon
  norm_num [Matrix.diagonal_apply] at hentry

end E002

section E003

@[expose] public section

namespace SourceD01N81.E003

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliBasis
open scoped BigOperators

/-- Amplitude vector of `|ψ⟩ ⊗ |b⟩` on `Reg (N + 1) = Fin (N + 1) → Bool`: the system
occupies the first `N` positions and the ancillary qubit is at the last position. -/
noncomputable def appendAncilla {N : ℕ} (ψ : QState (Reg N)) (b : Bool) :
    QState (Reg (N + 1)) :=
  fun s => if s (Fin.last N) = b then ψ (fun i => s i.castSucc) else 0

/-- The extended Hermitian generator `G(x) = |ψ_G^(e)⟩⟨ψ_∅^(e)| + |ψ_∅^(e)⟩⟨ψ_G^(e)|`
with `|ψ_∅^(e)⟩ = |ψ_∅⟩ ⊗ |0⟩` and `|ψ_G^(e)⟩ = |ψ_G(x)⟩ ⊗ |1⟩`. -/
noncomputable def extendedGenerator {N : ℕ} (ψ0 ψG : QState (Reg N)) :
    Matrix (Reg (N + 1)) (Reg (N + 1)) ℂ :=
  Matrix.vecMulVec (appendAncilla ψG true) (star (appendAncilla ψ0 false)) +
    Matrix.vecMulVec (appendAncilla ψ0 false) (star (appendAncilla ψG true))

/-- Literal Pauli-word count and sum upper bound asserted at anchor `p7-11`:
for every `N` and all normalized `N`-qubit pure states `ψ_∅` and `ψ_G(x)`, the extended
generator `G(x)` equals a sum of `4^N` Pauli words with complex coefficients. -/
def Candidate : Prop :=
  ∀ (N : ℕ) (ψ0 ψG : QState (Reg N)),
    Normalized ψ0 → Normalized ψG →
      ∃ (P : Fin (4 ^ N) → Fin (N + 1) → Fin 4) (φ : Fin (4 ^ N) → ℂ),
        extendedGenerator ψ0 ψG = ∑ k, φ k • pauliWord (P k)

end SourceD01N81.E003

end

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.GateVocabulary.GateVocab
open scoped BigOperators

/-- Confirmed erratum e003 (Appendix, p. 7): the extended (N+1)-qubit generator G(x) = |ψ_G⟩⟨ψ_∅|⊗|1⟩⟨0| + h.c. cannot in general be decomposed into 4^N Pauli words (ancilla X and Y require up to 2·4^N words). -/
public theorem QatlibQuantumMachineLearning.Papers.SourceD01N81.appendix_pauli_word_count_refutation : ¬ SourceD01N81.E003.Candidate := by
  have sum_reg1 (F : (Fin 1 → Bool) → ℝ) :
      (∑ s : Fin 1 → Bool, F s) = F (fun _ => true) + F (fun _ => false) := by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ => b
        invFun := fun t => t 0
        left_inv := fun _ => rfl
        right_inv := fun t => by
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          rfl }
    have h1 : (∑ s : Fin 1 → Bool, F s) = ∑ b : Bool, F (e b) := (Equiv.sum_comp e F).symm
    have h2 : (∑ b : Bool, F (e b)) = F (e true) + F (e false) := Fintype.sum_bool _
    exact h1.trans h2
  have sum_reg2 (F : (Fin 2 → Bool) → ℂ) :
      (∑ s : Fin 2 → Bool, F s) =
        ∑ b0 : Bool, ∑ b1 : Bool, F (fun i => if i = 0 then b0 else b1) := by
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun s => (s 0, s 1)
        left_inv := by intro p; cases p; rfl
        right_inv := by
          intro s
          funext i
          fin_cases i <;> rfl }
    have h1 : (∑ s : Fin 2 → Bool, F s) = ∑ p : Bool × Bool, F (e p) := (Equiv.sum_comp e F).symm
    have h2 : (∑ p : Bool × Bool, F (e p)) =
        ∑ b0 : Bool, ∑ b1 : Bool, F (fun i => if i = 0 then b0 else b1) :=
      Fintype.sum_prod_type (fun p => F (e p))
    exact h1.trans h2
  have htr1 (a b : Fin 4) :
      Matrix.trace (pauliBool a * pauliBool b) = if a = b then (2 : ℂ) else 0 := by
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
        pauliBool, pauliYBool, PauliX, PauliZ, permMatrix, Matrix.one_apply,
        Matrix.diagonal_apply, Complex.ext_iff, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
  have htrWord (u v : Fin 2 → Fin 4) :
      Matrix.trace (pauliWord u * pauliWord v) = if u = v then (4 : ℂ) else 0 := by
    have hinner (x : Reg 2) :
        (∑ y : Reg 2, pauliWord u x y * pauliWord v y x) =
          ∏ j : Fin 2, (∑ b : Bool, pauliBool (u j) (x j) b * pauliBool (v j) b (x j)) := by
      have e1 : (∑ y : Reg 2, pauliWord u x y * pauliWord v y x) =
          ∑ y : Reg 2, ∏ j : Fin 2,
            (pauliBool (u j) (x j) (y j) * pauliBool (v j) (y j) (x j)) :=
        Finset.sum_congr rfl (fun y _ => (Finset.prod_mul_distrib (s := Finset.univ)).symm)
      exact e1.trans (Fintype.prod_sum (fun j b =>
        pauliBool (u j) (x j) b * pauliBool (v j) b (x j))).symm
    have houter :
        (∑ x : Reg 2, ∏ j : Fin 2, (∑ b : Bool,
          pauliBool (u j) (x j) b * pauliBool (v j) b (x j))) =
        ∏ j : Fin 2, (∑ a : Bool, ∑ b : Bool,
          pauliBool (u j) a b * pauliBool (v j) b a) :=
      (Fintype.prod_sum (fun j a =>
        ∑ b : Bool, pauliBool (u j) a b * pauliBool (v j) b a)).symm
    calc Matrix.trace (pauliWord u * pauliWord v)
        = ∑ x : Reg 2, ∑ y : Reg 2, pauliWord u x y * pauliWord v y x := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = ∑ x : Reg 2, ∏ j : Fin 2, (∑ b : Bool,
            pauliBool (u j) (x j) b * pauliBool (v j) b (x j)) := by
          exact Finset.sum_congr rfl (fun x _ => hinner x)
      _ = ∏ j : Fin 2, (∑ a : Bool, ∑ b : Bool,
            pauliBool (u j) a b * pauliBool (v j) b a) := houter
      _ = ∏ j : Fin 2, (if u j = v j then (2 : ℂ) else 0) := by
          apply Finset.prod_congr rfl
          intro j _
          have htr := htr1 (u j) (v j)
          rw [← htr]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = if u = v then (4 : ℂ) else 0 := by
          by_cases huv : u = v
          · subst huv
            norm_num
          · have hex : ∃ j, u j ≠ v j := by
              by_contra h
              apply huv
              funext j
              by_contra hj
              exact h ⟨j, hj⟩
            obtain ⟨j0, hj0⟩ := hex
            rw [ite_eq_right huv]
            refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
            rw [ite_eq_right hj0]
  let ψ0 : QState (Reg 1) := fun t => if t 0 = false then 1 else 0
  let ψG : QState (Reg 1) := fun t =>
    if t 0 = false then (1 + Complex.I) / 2 else (1 - Complex.I) / 2
  have hn0 : Normalized ψ0 := by
    show (∑ t : Fin 1 → Bool, ‖ψ0 t‖ ^ 2) = 1
    rw [sum_reg1]
    norm_num [ψ0]
  have hnG : Normalized ψG := by
    show (∑ t : Fin 1 → Bool, ‖ψG t‖ ^ 2) = 1
    rw [sum_reg1]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [ψG]
  have tr_expand (w : Fin 2 → Fin 4) :
      Matrix.trace (pauliWord w * SourceD01N81.E003.extendedGenerator ψ0 ψG) =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          pauliWord w (fun i => if i = 0 then b0 else b1) (fun i => if i = 0 then b2 else b3) *
            SourceD01N81.E003.extendedGenerator ψ0 ψG
              (fun i => if i = 0 then b2 else b3) (fun i => if i = 0 then b0 else b1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_reg2]
  let w01 : Fin 2 → Fin 4 := fun i => if i = 0 then 0 else 1
  let w02 : Fin 2 → Fin 4 := fun i => if i = 0 then 0 else 2
  let w11 : Fin 2 → Fin 4 := fun i => if i = 0 then 1 else 1
  let w12 : Fin 2 → Fin 4 := fun i => if i = 0 then 1 else 2
  let w21 : Fin 2 → Fin 4 := fun i => if i = 0 then 2 else 1
  let w22 : Fin 2 → Fin 4 := fun i => if i = 0 then 2 else 2
  let w31 : Fin 2 → Fin 4 := fun i => if i = 0 then 3 else 1
  let w32 : Fin 2 → Fin 4 := fun i => if i = 0 then 3 else 2
  have htr01 : Matrix.trace (pauliWord w01 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = 1 := by
    rw [tr_expand]
    norm_num [w01, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have htr02 : Matrix.trace (pauliWord w02 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = 1 := by
    rw [tr_expand]
    norm_num [w02, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have htr11 : Matrix.trace (pauliWord w11 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = 1 := by
    rw [tr_expand]
    norm_num [w11, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have htr12 : Matrix.trace (pauliWord w12 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = -1 := by
    rw [tr_expand]
    norm_num [w12, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have htr21 : Matrix.trace (pauliWord w21 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = -1 := by
    rw [tr_expand]
    norm_num [w21, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have htr22 : Matrix.trace (pauliWord w22 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = -1 := by
    rw [tr_expand]
    norm_num [w22, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have htr31 : Matrix.trace (pauliWord w31 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = 1 := by
    rw [tr_expand]
    norm_num [w31, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have htr32 : Matrix.trace (pauliWord w32 * SourceD01N81.E003.extendedGenerator ψ0 ψG) = 1 := by
    rw [tr_expand]
    norm_num [w32, pauliWord, Fin.prod_univ_two, pauliBool, pauliYBool, PauliX, PauliZ,
      permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
      SourceD01N81.E003.extendedGenerator, SourceD01N81.E003.appendAncilla,
      Matrix.vecMulVec_apply, Matrix.vecMulVec, Matrix.add_apply, Matrix.mul_apply,
      Pi.star_def, Pi.star_apply, Complex.star_def, ψ0, ψG, Fin.last, Fin.castSucc_zero,
      Fin.castSucc, Fintype.sum_bool, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  intro hC
  obtain ⟨P, φ, hM⟩ := hC 1 ψ0 ψG hn0 hnG
  have hmem (u : Fin 2 → Fin 4)
      (hu : Matrix.trace (pauliWord u * SourceD01N81.E003.extendedGenerator ψ0 ψG) ≠ 0) :
      u ∈ Finset.image P Finset.univ := by
    by_contra hnot
    apply hu
    rw [hM, Finset.mul_sum, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hk : u ≠ P k := by
      intro hku
      apply hnot
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hku.symm⟩
    rw [Matrix.mul_smul, Matrix.trace_smul, htrWord u (P k), ite_eq_right hk, smul_zero]
  have hm01 : w01 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr01]
    norm_num
  have hm02 : w02 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr02]
    norm_num
  have hm11 : w11 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr11]
    norm_num
  have hm12 : w12 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr12]
    norm_num
  have hm21 : w21 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr21]
    norm_num
  have hm22 : w22 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr22]
    norm_num
  have hm31 : w31 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr31]
    norm_num
  have hm32 : w32 ∈ Finset.image P Finset.univ := by
    apply hmem
    rw [htr32]
    norm_num
  have hWS : ({w01, w02, w11, w12, w21, w22, w31, w32} : Finset (Fin 2 → Fin 4)) ⊆
      Finset.image P Finset.univ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hWcard : ({w01, w02, w11, w12, w21, w22, w31, w32} : Finset (Fin 2 → Fin 4)).card = 8 := by
    decide
  have hScard : (Finset.image P Finset.univ).card ≤ 4 := by
    calc (Finset.image P Finset.univ).card ≤ (Finset.univ : Finset (Fin (4 ^ 1))).card :=
          Finset.card_image_le
      _ = 4 := by simp
  have hWS_card := Finset.card_le_card hWS
  rw [hWcard] at hWS_card
  omega

end E003
