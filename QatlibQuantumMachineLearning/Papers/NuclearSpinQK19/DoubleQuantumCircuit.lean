module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QatlibQuantumMachineLearning.Papers.NuclearSpinQK19.NMREchoKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Explicit `n`-Spin Double-Quantum NMR Pulse Circuit and Coherence-Order Spectrum

Completes the circuit-level formalization of:
* Takeru Kusumoto, Kosuke Mitarai, Keisuke Fujii, Masahiro Kitagawa, and Makoto Negoro,
  "Experimental quantum kernel machine learning with nuclear spins in a solid",
  arXiv:1911.12021v1 (2019), Section II.B & Section III, Eqs. (7)–(10) and Fig. 1(b)–(d).

Covers:
* **Explicit `n`-Spin-1/2 Magnetization & Collective Phase-Rotation Group (`Fin (2 ^ n)`)**:
  - Concrete total `z`-magnetization `totalIz n = ∑_{μ < n} I_{z, μ}` (eigenvalues `±1/2` per spin):
    Hermiticity, exact tracelessness `Tr(totalIz n) = 0` for all `n ≥ 1`, and exact Hilbert-Schmidt
    norm `hsNormSq (totalIz n) = n * 2^n / 4`;
  - Concrete collective RF phase-rotation unitary `collectiveRz n x = exp(-i x I_z)` satisfying all
    four hypotheses of `phase_covariance_and_shift_invariance` (`Rz 0 = 1`, group additivity,
    `Rz(x)ᴴ = Rz(-x)`, and `[Rz(x), I_z] = 0`);
  - Concrete `n`-spin Eq. (10) double-quantum Hamiltonian
    `dqHam n d x = R_z(x) (∑_{μ < ν} d_{μν} (I_{y,μ} I_{y,ν} - I_{x,μ} I_{x,ν})) R_z(x)ᴴ`:
    exact Hermiticity and exact double-quantum `π`-periodicity `dqHam n d (x + π) = dqHam n d x`
    (reflecting `Δm = ±2` flip pairs).
* **Exact 2-Spin Double-Quantum Propagator, Fig. 1(b) Echo Circuit, and Fig. 1(d) Coherence Spectrum**:
  - Exact matrix exponential `V₀(τ) = exp(-i H₂(0) τ)` verified via entrywise Schrödinger ODE
    `d/dτ V₀(τ) = -i H₂(0) V₀(τ)` and unitarity;
  - Exact Fig. 1(b) 1D Loschmidt-echo kernel `k_NMR(x₁, x₂) = 2 cos²(d τ) + 2 sin²(d τ) cos(2(x₁ - x₂))`,
    explicitly exhibiting the `m = 0` and `m = ±2` multiple-quantum coherence orders of Fig. 1(d)
    and exact Eq. (9) `D`-dimensional uniform phase-shift invariance for `U(x) = ∏_j R_z(x_j) V₀(τ) R_z(x_j)ᴴ`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NuclearSpinQK19

open scoped BigOperators Matrix ComplexConjugate
open Complex Matrix

/-- Single-spin `z`-eigenvalue `+1/2` (bit `0`) or `-1/2` (bit `1`) of spin `μ` in basis state `k`. -/
noncomputable def spinZVal (n : ℕ) (k : Fin (2 ^ n)) (μ : Fin n) : ℝ :=
  if k.1.testBit μ.1 then -1 / 2 else 1 / 2

/-- Total `z`-magnetization eigenvalue `m_z(k) = ∑_{μ < n} I_{z,μ}(k)` on basis state `k`. -/
noncomputable def totalMz (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  ∑ μ : Fin n, spinZVal n k μ

/-- Explicit `n`-spin-1/2 total `z`-magnetization operator `I_z = ∑_{μ=0}^{n-1} I_{z,μ}` on
`Fin (2 ^ n)` (Sec. II.B, p. 2–3). -/
noncomputable def totalIz (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun k => (totalMz n k : ℂ)

/-- Explicit `n`-spin collective `z`-rotation unitary `R_z(x) = exp(-i x I_z)` (Eq. (10), p. 3). -/
noncomputable def collectiveRz (n : ℕ) (x : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun k => Complex.exp (-Complex.I * (x : ℂ) * (totalMz n k : ℂ))

/-- Explicit `n`-spin Eq. (10) double-quantum base Hamiltonian
`H(0) = ∑_{μ < ν} d_{μν} (I_{y,μ} I_{y,ν} - I_{x,μ} I_{x,ν})`:
in the computational basis, `I_{y,μ} I_{y,ν} - I_{x,μ} I_{x,ν}` flips spins `μ` and `ν` only when
they are parallel (`|00⟩ ↔ |11⟩`) with matrix element `-1/2`. -/
noncomputable def dqHam0 (n : ℕ) (d : Fin n → Fin n → ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun j k =>
    ∑ μ : Fin n, ∑ ν : Fin n,
      if μ < ν ∧ j.1 = (k.1 ^^^ (2 ^ μ.1)) ^^^ (2 ^ ν.1) ∧
          k.1.testBit μ.1 = k.1.testBit ν.1
      then ((-d μ ν / 2 : ℝ) : ℂ) else 0

/-- Phase-rotated `n`-spin double-quantum Hamiltonian `H(x) = R_z(x) H(0) R_z(x)ᴴ` (Eq. (10)). -/
noncomputable def dqHam (n : ℕ) (d : Fin n → Fin n → ℝ) (x : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  collectiveRz n x * dqHam0 n d * (collectiveRz n x)ᴴ

private lemma xor_pow_lt {n : ℕ} {k : ℕ} (hk : k < 2 ^ n) {μ : ℕ} (hμ : μ < n) :
    k ^^^ (2 ^ μ) < 2 ^ n := by
  have hpow : 2 ^ μ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hμ
  exact Nat.xor_lt_two_pow hk hpow

private lemma testBit_xor_two_pow (k μ ν : ℕ) :
    (k ^^^ (2 ^ μ)).testBit ν = (k.testBit ν != decide (μ = ν)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

/-- **Theorem 1 (Concrete `n`-Spin Magnetization, Phase-Rotation Group, & Eq. (10) Hamiltonian)**:
For any spin count `n`:
(i) `totalIz n` is Hermitian, and for `n ≥ 1` it is traceless (`Tr(totalIz n) = 0`);
(ii) `collectiveRz n` satisfies ALL four hypotheses of `phase_covariance_and_shift_invariance`:
     `Rz 0 = 1`, `Rz(x + y) = Rz(x) * Rz(y)`, `Rz(x)ᴴ = Rz(-x)`, and `Rz(x) * I_z = I_z * Rz(x)`;
(iii) For any coupling matrix `d`, `dqHam0 n d` and `dqHam n d x` are Hermitian, and `dqHam n d`
      has exact double-quantum `π`-periodicity: `dqHam n d (x + π) = dqHam n d x`. -/
theorem eq10_n_spin_magnetization_phase_group_and_dq_hamiltonian (n : ℕ)
    (d : Fin n → Fin n → ℝ) :
    ((totalIz n).IsHermitian ∧ (1 ≤ n → Matrix.trace (totalIz n) = 0)) ∧
    (collectiveRz n 0 = 1 ∧
      (∀ x y : ℝ, collectiveRz n (x + y) = collectiveRz n x * collectiveRz n y) ∧
      (∀ x : ℝ, (collectiveRz n x)ᴴ = collectiveRz n (-x)) ∧
      (∀ x : ℝ, collectiveRz n x * totalIz n = totalIz n * collectiveRz n x)) ∧
    ((dqHam0 n d).IsHermitian ∧
      (∀ x : ℝ, (dqHam n d x).IsHermitian) ∧
      (∀ x : ℝ, dqHam n d (x + Real.pi) = dqHam n d x)) := by
  have hIz_herm : (totalIz n).IsHermitian := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [totalIz, Matrix.conjTranspose_apply, Matrix.diagonal]
    · simp [totalIz, Matrix.conjTranspose_apply, Matrix.diagonal, hjk, Ne.symm hjk]
  have hIz_tr : 1 ≤ n → Matrix.trace (totalIz n) = 0 := by
    intro _
    simp only [totalIz, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, totalMz,
      Complex.ofReal_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ _ => ?_
    -- Involution k ↦ k ^^^ 2^μ negates spinZVal n k μ
    let flip : Fin (2 ^ n) → Fin (2 ^ n) := fun k => ⟨k.1 ^^^ (2 ^ μ.1), xor_pow_lt k.2 μ.2⟩
    have hflip_inv : ∀ k, flip (flip k) = k := fun k => by
      ext; dsimp [flip]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hflip_neg : ∀ k, spinZVal n (flip k) μ = -spinZVal n k μ := fun k => by
      simp only [spinZVal, flip, testBit_xor_two_pow, decide_true, Bool.bne_true]
      cases k.1.testBit μ.1 <;> norm_num
    have hsum_eq : ∑ k : Fin (2 ^ n), (spinZVal n k μ : ℂ) =
        ∑ k : Fin (2 ^ n), (spinZVal n (flip k) μ : ℂ) := by
      refine Finset.sum_bij (fun k _ => flip k) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by simpa [hflip_inv] using congrArg flip h)
        (fun b _ => ⟨flip b, Finset.mem_univ _, hflip_inv b⟩) (fun _ _ => ?_)
      rw [hflip_inv]
    have hneg_sum : ∑ k : Fin (2 ^ n), (spinZVal n (flip k) μ : ℂ) =
        -(∑ k : Fin (2 ^ n), (spinZVal n k μ : ℂ)) := by
      simp_rw [hflip_neg, Complex.ofReal_neg, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ k : Fin (2 ^ n), (spinZVal n k μ : ℂ)) = 0 := by
      linear_combination hsum_eq + hneg_sum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hRz0 : collectiveRz n 0 = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [collectiveRz]
    · simp [collectiveRz, Matrix.diagonal, hjk]
  have hRz_add : ∀ x y : ℝ, collectiveRz n (x + y) = collectiveRz n x * collectiveRz n y := by
    intro x y
    unfold collectiveRz
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext k
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hRz_adj : ∀ x : ℝ, (collectiveRz n x)ᴴ = collectiveRz n (-x) := by
    intro x
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [collectiveRz, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
        Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg]
      congr 1; ring
    · simp [collectiveRz, Matrix.conjTranspose_apply, Matrix.diagonal, hjk, Ne.symm hjk]
  have hRz_comm : ∀ x : ℝ, collectiveRz n x * totalIz n = totalIz n * collectiveRz n x := by
    intro x
    unfold collectiveRz totalIz
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; ring
  have hdq0_herm : (dqHam0 n d).IsHermitian := by
    ext j k
    simp only [dqHam0, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have hiff : (μ < ν ∧ k.1 = (j.1 ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧ j.1.testBit μ.1 = j.1.testBit ν.1) ↔
        (μ < ν ∧ j.1 = (k.1 ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧ k.1.testBit μ.1 = k.1.testBit ν.1) := by
      have hsym : ∀ (a b : ℕ), μ < ν →
          (a = (b ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧ b.testBit μ.1 = b.testBit ν.1) →
          (b = (a ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧ a.testBit μ.1 = a.testBit ν.1) := by
        intro a b hlt ⟨hab, hbit⟩
        have hne : μ.1 ≠ ν.1 := ne_of_lt hlt
        constructor
        · rw [hab]
          calc b = (b ^^^ 2 ^ μ.1) ^^^ 2 ^ μ.1 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            _ = (((b ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1) ^^^ 2 ^ ν.1) ^^^ 2 ^ μ.1 := by
                  rw [Nat.xor_assoc (b ^^^ 2 ^ μ.1), Nat.xor_self, Nat.xor_zero]
            _ = (((b ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1) ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 := by
                  rw [Nat.xor_assoc, Nat.xor_comm (2 ^ ν.1) (2 ^ μ.1), ← Nat.xor_assoc]
        · rw [hab, testBit_xor_two_pow, testBit_xor_two_pow, testBit_xor_two_pow,
            testBit_xor_two_pow]
          simp [hne, Ne.symm hne, hbit]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (hsym k.1 j.1 h1 ⟨h2, h3⟩).1, (hsym k.1 j.1 h1 ⟨h2, h3⟩).2⟩,
             fun ⟨h1, h2, h3⟩ => ⟨h1, (hsym j.1 k.1 h1 ⟨h2, h3⟩).1, (hsym j.1 k.1 h1 ⟨h2, h3⟩).2⟩⟩
    by_cases hcond : μ < ν ∧ j.1 = (k.1 ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧ k.1.testBit μ.1 = k.1.testBit ν.1
    · have hcond' := hiff.mpr hcond
      simp only [eq_true hcond, eq_true hcond', ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · have hcond' : ¬ (μ < ν ∧ k.1 = (j.1 ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧ j.1.testBit μ.1 = j.1.testBit ν.1) :=
        fun h => hcond (hiff.mp h)
      simp only [eq_false hcond, eq_false hcond', ↓reduceIte, star_zero]
  have hdq_herm : ∀ x : ℝ, (dqHam n d x).IsHermitian := by
    intro x
    unfold dqHam Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdq0_herm, Matrix.mul_assoc]
  have hdq_per : ∀ x : ℝ, dqHam n d (x + Real.pi) = dqHam n d x := by
    intro x
    ext j k
    unfold dqHam
    rw [hRz_adj (x + Real.pi), hRz_adj x]
    simp only [collectiveRz, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : dqHam0 n d j k = 0
    · simp [h0]
    · -- Nonzero entry implies ∃ μ < ν with j = k ^^^ 2^μ ^^^ 2^ν and parallel spins ⇒ |m_z(j) - m_z(k)| = 2
      have hex : ∃ μ ν : Fin n, μ < ν ∧ j.1 = (k.1 ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧
          k.1.testBit μ.1 = k.1.testBit ν.1 := by
        by_contra hall
        push Not at hall
        apply h0
        simp only [dqHam0, Matrix.of_apply]
        refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
        have hfalse : ¬ (μ < ν ∧ j.1 = (k.1 ^^^ 2 ^ μ.1) ^^^ 2 ^ ν.1 ∧
            k.1.testBit μ.1 = k.1.testBit ν.1) := fun ⟨h1, h2, h3⟩ => hall μ ν h1 h2 h3
        simp only [eq_false hfalse, ↓reduceIte]
      obtain ⟨μ, ν, hlt, hjk, hpar⟩ := hex
      have hne : μ ≠ ν := ne_of_lt hlt
      have hdmz : totalMz n j - totalMz n k = if k.1.testBit μ.1 then 2 else -2 := by
        unfold totalMz
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ σ : Fin n, spinZVal n j σ - spinZVal n k σ =
            if σ = μ ∨ σ = ν then (if k.1.testBit μ.1 then 1 else -1) else 0 := by
          intro σ
          simp only [spinZVal, hjk, testBit_xor_two_pow]
          by_cases hσμ : σ = μ
          · subst hσμ
            have hne' : ¬ (ν.1 = σ.1) := ne_of_gt hlt
            simp only [↓reduceIte, true_or, decide_true, hne', decide_false, Bool.bne_false,
              Bool.bne_true]
            cases k.1.testBit σ.1 <;> norm_num
          · by_cases hσν : σ = ν
            · subst hσν
              have hne' : ¬ (μ.1 = σ.1) := ne_of_lt hlt
              simp only [↓reduceIte, or_true, decide_true, hne', decide_false, Bool.bne_false,
                Bool.bne_true, ← hpar]
              cases k.1.testBit μ.1 <;> norm_num
            · have h1 : ¬ (μ.1 = σ.1) := fun h => hσμ (Fin.ext h.symm)
              have h2 : ¬ (ν.1 = σ.1) := fun h => hσν (Fin.ext h.symm)
              simp only [hσμ, hσν, or_self, ↓reduceIte, h1, h2, decide_false, Bool.bne_false,
                sub_self]
        simp_rw [hterm]
        have hpair : ∑ σ : Fin n,
            (if σ = μ ∨ σ = ν then (if k.1.testBit μ.1 then (1 : ℝ) else -1) else 0) =
            (if k.1.testBit μ.1 then (1 : ℝ) else -1) + (if k.1.testBit μ.1 then 1 else -1) := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun σ : Fin n => σ = μ ∨ σ = ν) = {μ, ν} := by
            ext σ; simp
          rw [hfilt, Finset.sum_pair hne]
        rw [hpair]
        cases k.1.testBit μ.1 <;> norm_num
      have hphase : Complex.exp (-Complex.I * ((x + Real.pi : ℝ) : ℂ) * (totalMz n j : ℂ)) *
          Complex.exp (-Complex.I * (-(x + Real.pi) : ℂ) * (totalMz n k : ℂ)) =
          Complex.exp (-Complex.I * (x : ℂ) * (totalMz n j : ℂ)) *
          Complex.exp (-Complex.I * (-x : ℂ) * (totalMz n k : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hdiff_eq : (-Complex.I * ((x + Real.pi : ℝ) : ℂ) * (totalMz n j : ℂ) +
            -Complex.I * (-(x + Real.pi) : ℂ) * (totalMz n k : ℂ)) =
            (-Complex.I * (x : ℂ) * (totalMz n j : ℂ) +
              -Complex.I * (-x : ℂ) * (totalMz n k : ℂ)) +
            (-Complex.I * (Real.pi : ℂ) * ((totalMz n j - totalMz n k : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hdiff_eq, Complex.exp_add]
        have hexp1 : Complex.exp (-Complex.I * (Real.pi : ℂ) *
            ((totalMz n j - totalMz n k : ℝ) : ℂ)) = 1 := by
          rw [hdmz]
          cases k.1.testBit μ.1
          · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_ofNat]
            have : -Complex.I * (Real.pi : ℂ) * -2 = 2 * Real.pi * Complex.I := by ring
            rw [this, Complex.exp_two_pi_mul_I]
          · simp only [↓reduceIte, Complex.ofReal_ofNat]
            have : -Complex.I * (Real.pi : ℂ) * 2 = -(2 * Real.pi * Complex.I) := by ring
            rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
        rw [hexp1, mul_one]
      calc Complex.exp (-Complex.I * ((x + Real.pi : ℝ) : ℂ) * (totalMz n j : ℂ)) *
            dqHam0 n d j k *
            Complex.exp (-Complex.I * ((-(x + Real.pi) : ℝ) : ℂ) * (totalMz n k : ℂ))
          = dqHam0 n d j k *
              (Complex.exp (-Complex.I * ((x + Real.pi : ℝ) : ℂ) * (totalMz n j : ℂ)) *
                Complex.exp (-Complex.I * (-(x + Real.pi) : ℂ) * (totalMz n k : ℂ))) := by
              push_cast; ring
        _ = dqHam0 n d j k *
              (Complex.exp (-Complex.I * (x : ℂ) * (totalMz n j : ℂ)) *
                Complex.exp (-Complex.I * (-x : ℂ) * (totalMz n k : ℂ))) := by rw [hphase]
        _ = Complex.exp (-Complex.I * (x : ℂ) * (totalMz n j : ℂ)) * dqHam0 n d j k *
              Complex.exp (-Complex.I * ((-x : ℝ) : ℂ) * (totalMz n k : ℂ)) := by
              push_cast; ring
  exact ⟨⟨hIz_herm, hIz_tr⟩, ⟨hRz0, hRz_add, hRz_adj, hRz_comm⟩, ⟨hdq0_herm, hdq_herm, hdq_per⟩⟩

/-- Exact 2-spin double-quantum base propagator `V₀(J, τ) = exp(-i H₂(0) τ)` on `Fin 4`
for coupling `J = d_{01}` (`H₂(0) = -(J/2)(|00⟩⟨11| + |11⟩⟨00|)`). -/
noncomputable def dqProp2 (J τ : ℝ) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.of fun a b =>
    match a.1, b.1 with
    | 0, 0 => ((Real.cos (J * τ / 2) : ℝ) : ℂ)
    | 0, 3 => Complex.I * ((Real.sin (J * τ / 2) : ℝ) : ℂ)
    | 3, 0 => Complex.I * ((Real.sin (J * τ / 2) : ℝ) : ℂ)
    | 3, 3 => ((Real.cos (J * τ / 2) : ℝ) : ℂ)
    | 1, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- **Theorem 2 (2-Spin Double-Quantum Echo Circuit, Fig. 1(b)–(d), & Eq. (9) Shift Invariance)**:
For two spins (`n = 2`, `d_{01} = J`) with `U₂(x) = R_z(x) V₀(J, τ) R_z(x)ᴴ`:
(i) `dqProp2 J 0 = 1`, `dqProp2 J τ` is unitary (`V₀ᴴ V₀ = 1`), and `dqProp2 J τ` solves the exact
    entrywise Schrödinger equation `d/dτ V₀(J, τ) = -i H(0) V₀(J, τ)` for `dqHam0 2 (fun _ _ => J)`;
(ii) **Exact 1D Double-Quantum Kernel & Fig. 1(d) Coherence Spectrum**:
     `nmrKernel (totalIz 2) (U₂ x₁) (U₂ x₂) = 2 * cos²(J τ) + 2 * sin²(J τ) * cos(2 * (x₁ - x₂))`,
     exhibiting exact `m = 0` and `m = ±2` multiple-quantum coherence orders and `π`-periodicity;
(iii) **Exact `D`-Dimensional Eq. (9) Uniform Phase-Shift Invariance**:
      for any `D`-dimensional sequential circuit `U_seq xs = (xs.map U₂).prod`,
      `nmrKernel (totalIz 2) (U_seq (xs.map (· + δ))) (U_seq (ys.map (· + δ))) = nmrKernel (totalIz 2) (U_seq xs) (U_seq ys)`. -/
theorem eq7_eq10_two_spin_dq_circuit_and_coherence_spectrum (J τ : ℝ) :
    let H0 := dqHam0 2 (fun _ _ => J)
    let U₂ : ℝ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun x =>
      collectiveRz 2 x * dqProp2 J τ * (collectiveRz 2 x)ᴴ
    (dqProp2 J 0 = 1 ∧
      (dqProp2 J τ)ᴴ * dqProp2 J τ = 1 ∧
      ∀ (a b : Fin (2 ^ 2)),
        HasDerivAt (fun t : ℝ => dqProp2 J t a b)
          ((-Complex.I) * (H0 * dqProp2 J τ) a b) τ) ∧
    (∀ x₁ x₂ : ℝ,
      nmrKernel (totalIz 2) (U₂ x₁) (U₂ x₂) =
        2 * (Real.cos (J * τ)) ^ 2 + 2 * (Real.sin (J * τ)) ^ 2 * Real.cos (2 * (x₁ - x₂))) ∧
    (∀ (xs ys : List ℝ) (δ : ℝ),
      let Useq : List ℝ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun l => (l.map U₂).prod
      nmrKernel (totalIz 2) (Useq (xs.map (· + δ))) (Useq (ys.map (· + δ))) =
        nmrKernel (totalIz 2) (Useq xs) (Useq ys)) := by
  dsimp only
  set H0 := dqHam0 2 (fun _ _ => J)
  set U₂ : ℝ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun x =>
    collectiveRz 2 x * dqProp2 J τ * (collectiveRz 2 x)ᴴ
  have hV0 : dqProp2 J 0 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [dqProp2]
  have hcs : ((Real.cos (J * τ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (J * τ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (J * τ / 2)
  have hVunit : (dqProp2 J τ)ᴴ * dqProp2 J τ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [dqProp2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination hcs - ((Real.sin (J * τ / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hcs - ((Real.sin (J * τ / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  have htb : (Nat.testBit 0 1 = false) ∧ (Nat.testBit 1 1 = false) ∧
      (Nat.testBit 2 1 = true) ∧ (Nat.testBit 3 1 = true) := by decide
  have hH0_eval : ∀ a b : Fin 4, H0 a b =
      if (a.1 = 0 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 0) then ((-J / 2 : ℝ) : ℂ) else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [H0, dqHam0, Fin.sum_univ_two, htb.1, htb.2.1, htb.2.2.1, htb.2.2.2]
  have hVode : ∀ (a b : Fin 4),
      HasDerivAt (fun t : ℝ => dqProp2 J t a b)
        ((-Complex.I) * (H0 * dqProp2 J τ) a b) τ := by
    intro a b
    have hlin : HasDerivAt (fun t : ℝ => J * t / 2) (J / 2) τ := by
      have h1 : HasDerivAt (fun t : ℝ => (J / 2) * t) (J / 2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (J / 2)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hd_cos : HasDerivAt (fun t : ℝ => ((Real.cos (J * t / 2) : ℝ) : ℂ))
        (((-(Real.sin (J * τ / 2)) * (J / 2) : ℝ) : ℂ)) τ := (hlin.cos).ofReal_comp
    have hd_sin : HasDerivAt (fun t : ℝ => Complex.I * ((Real.sin (J * t / 2) : ℝ) : ℂ))
        (Complex.I * ((Real.cos (J * τ / 2) * (J / 2) : ℝ) : ℂ)) τ :=
      ((hlin.sin).ofReal_comp).const_mul Complex.I
    have hprod : (H0 * dqProp2 J τ) a b =
        H0 a 0 * dqProp2 J τ 0 b + H0 a 1 * dqProp2 J τ 1 b +
        H0 a 2 * dqProp2 J τ 2 b + H0 a 3 * dqProp2 J τ 3 b := by
      change ∑ x : Fin 4, H0 a x * dqProp2 J τ x b = _
      rw [Fin.sum_univ_four]
    rw [hprod]
    have hv3 : (3 : Fin 4).1 = 3 := rfl
    fin_cases a <;> fin_cases b
    all_goals
      simp only [dqProp2, hH0_eval, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Fin.isValue,
        Matrix.of_apply, Nat.reduceEqDiff, and_false, false_and, or_self, and_self,
        or_true, true_or, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    · convert hd_cos using 1
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      linear_combination ((J : ℂ) / 2 * ((Real.sin (J * τ / 2) : ℝ) : ℂ)) * Complex.I_sq
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · convert hd_sin using 1
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (1 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (1 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · convert hd_sin using 1
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · simpa using hasDerivAt_const τ (0 : ℂ)
    · convert hd_cos using 1
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      linear_combination ((J : ℂ) / 2 * ((Real.sin (J * τ / 2) : ℝ) : ℂ)) * Complex.I_sq
  have hgp := (eq10_n_spin_magnetization_phase_group_and_dq_hamiltonian 2 (fun _ _ => J)).2.1
  have hcov := phase_covariance_and_shift_invariance (totalIz 2) (dqProp2 J τ) (collectiveRz 2)
    hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2
  have hmz : totalMz 2 0 = 1 ∧ totalMz 2 1 = 0 ∧ totalMz 2 2 = 0 ∧ totalMz 2 3 = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [totalMz, spinZVal]
    · simp [totalMz, spinZVal, Fin.sum_univ_two, htb.2.1]; norm_num
    · simp [totalMz, spinZVal, Fin.sum_univ_two, htb.2.2.1]; norm_num
    · simp [totalMz, spinZVal, Fin.sum_univ_two, htb.2.2.2]
  have hkern : ∀ x₁ x₂ : ℝ,
      nmrKernel (totalIz 2) (U₂ x₁) (U₂ x₂) =
        2 * (Real.cos (J * τ)) ^ 2 + 2 * (Real.sin (J * τ)) ^ 2 * Real.cos (2 * (x₁ - x₂)) := by
    intro x₁ x₂
    have hdiff := (hcov.2.1 x₁ x₂).1
    dsimp only at hdiff
    rw [hdiff]
    set Δ : ℝ := x₁ - x₂
    have hAΔ := hcov.1 Δ
    have hA0 := hcov.1 0
    dsimp only at hAΔ hA0
    unfold nmrKernel
    rw [hAΔ, hA0, hgp.1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hgp.2.2.1 Δ]
    set B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := dqProp2 J τ * totalIz 2 * (dqProp2 J τ)ᴴ
    have hcos_dbl : ((Real.cos (J * τ) : ℝ) : ℂ) =
        ((Real.cos (J * τ / 2) : ℝ) : ℂ) ^ 2 - ((Real.sin (J * τ / 2) : ℝ) : ℂ) ^ 2 := by
      have h := Real.cos_two_mul' (J * τ / 2)
      rw [show 2 * (J * τ / 2) = J * τ by ring] at h
      exact_mod_cast h
    have hsin_dbl : ((Real.sin (J * τ) : ℝ) : ℂ) =
        2 * ((Real.sin (J * τ / 2) : ℝ) : ℂ) * ((Real.cos (J * τ / 2) : ℝ) : ℂ) := by
      have h := Real.sin_two_mul (J * τ / 2)
      rw [show 2 * (J * τ / 2) = J * τ by ring] at h
      exact_mod_cast h
    have hB_eval : ∀ a b : Fin 4, B a b =
        match a.1, b.1 with
        | 0, 0 => ((Real.cos (J * τ) : ℝ) : ℂ)
        | 0, 3 => -Complex.I * ((Real.sin (J * τ) : ℝ) : ℂ)
        | 3, 0 => Complex.I * ((Real.sin (J * τ) : ℝ) : ℂ)
        | 3, 3 => -((Real.cos (J * τ) : ℝ) : ℂ)
        | _, _ => 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [B, dqProp2, totalIz, hmz.1, hmz.2.1, hmz.2.2.1, hmz.2.2.2,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
          -Complex.ofReal_cos, -Complex.ofReal_sin]
      · linear_combination -hcos_dbl + ((Real.sin (J * τ / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
      · linear_combination Complex.I * hsin_dbl
      · linear_combination -Complex.I * hsin_dbl
      · linear_combination hcos_dbl - ((Real.sin (J * τ / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    have htrC : Matrix.trace (collectiveRz 2 Δ * B * collectiveRz 2 (-Δ) * B) =
        2 * ((Real.cos (J * τ) : ℝ) : ℂ) ^ 2 +
          ((Real.sin (J * τ) : ℝ) : ℂ) ^ 2 *
            (Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((2 * Δ : ℝ) : ℂ))) := by
      have htr_diag : Matrix.trace (collectiveRz 2 Δ * B * collectiveRz 2 (-Δ) * B) =
          ∑ a : Fin 4, ∑ b : Fin 4,
            Complex.exp (-Complex.I * (Δ : ℂ) * (totalMz 2 a : ℂ)) * B a b *
            Complex.exp (-Complex.I * ((-Δ : ℝ) : ℂ) * (totalMz 2 b : ℂ)) * B b a := by
        change ∑ a : Fin (2 ^ 2), ∑ b : Fin (2 ^ 2),
          (collectiveRz 2 Δ * B * collectiveRz 2 (-Δ)) a b * B b a = _
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [collectiveRz, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [htr_diag]
      have hv3 : (3 : Fin 4).1 = 3 := rfl
      simp only [Fin.sum_univ_four, hmz.1, hmz.2.1, hmz.2.2.1, hmz.2.2.2, hB_eval,
        Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Fin.isValue,
        Complex.ofReal_one, Complex.ofReal_neg, mul_zero, zero_mul, add_zero]
      have hexp0 : Complex.exp (-Complex.I * (Δ : ℂ) * 1) *
          Complex.exp (-Complex.I * -(Δ : ℂ) * 1) = 1 := by
        rw [← Complex.exp_add]; simp
      have hexp3 : Complex.exp (-Complex.I * (Δ : ℂ) * -1) *
          Complex.exp (-Complex.I * -(Δ : ℂ) * -1) = 1 := by
        rw [← Complex.exp_add]; simp
      have hexp_pos : Complex.exp (-Complex.I * (Δ : ℂ) * -1) *
          Complex.exp (-Complex.I * -(Δ : ℂ) * 1) =
          Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_neg : Complex.exp (-Complex.I * (Δ : ℂ) * 1) *
          Complex.exp (-Complex.I * -(Δ : ℂ) * -1) =
          Complex.exp (-Complex.I * ((2 * Δ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination
        ((Real.cos (J * τ) : ℝ) : ℂ) ^ 2 * hexp0 +
        ((Real.cos (J * τ) : ℝ) : ℂ) ^ 2 * hexp3 -
        ((Real.sin (J * τ) : ℝ) : ℂ) ^ 2 * Complex.exp (-Complex.I * (Δ : ℂ) * 1) *
          Complex.exp (-Complex.I * -(Δ : ℂ) * -1) * Complex.I_sq -
        ((Real.sin (J * τ) : ℝ) : ℂ) ^ 2 * Complex.exp (-Complex.I * (Δ : ℂ) * -1) *
          Complex.exp (-Complex.I * -(Δ : ℂ) * 1) * Complex.I_sq +
        ((Real.sin (J * τ) : ℝ) : ℂ) ^ 2 * hexp_neg +
        ((Real.sin (J * τ) : ℝ) : ℂ) ^ 2 * hexp_pos
    have h2cos : Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((2 * Δ : ℝ) : ℂ)) = 2 * ((Real.cos (2 * Δ) : ℝ) : ℂ) := by
      have h : ((Real.cos (2 * Δ) : ℝ) : ℂ) =
          (Complex.exp (((2 * Δ : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-(((2 * Δ : ℝ) : ℂ) * Complex.I))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos, neg_mul]
      have he1 : Complex.exp (((2 * Δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) := by congr 1; ring
      have he2 : Complex.exp (-(((2 * Δ : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-Complex.I * ((2 * Δ : ℝ) : ℂ)) := by congr 1; ring
      rw [he1, he2] at h
      linear_combination -2 * h
    rw [htrC, h2cos]
    simp only [← Complex.ofReal_pow, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, mul_zero]
    ring
  refine ⟨⟨hV0, hVunit, hVode⟩, hkern, fun xs ys δ => ?_⟩
  exact (hcov.2.2 xs ys δ).2

end QatlibQuantumMachineLearning.Papers.NuclearSpinQK19
