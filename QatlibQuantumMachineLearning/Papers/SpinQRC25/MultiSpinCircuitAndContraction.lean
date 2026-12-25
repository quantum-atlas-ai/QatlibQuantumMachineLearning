module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import QatlibQuantumMachineLearning.Papers.SpinQRC25.SpinReservoirDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Multi-Spin Eq. (E9) Independent Lindblad Contraction, NMR RF-Pulse Unitaries (Eq. E1),
# and Exact `N`-Spin Ising Free-Evolution Circuit & Eq. (B3) Heisenberg Spectrum

Completes the full ALL-A (`math`, `circuit`) formalization of:
* Y. Hou, J. Hua, Z. Wu, W. Xia, Y. Chen, X. Li, Z. Li, X. Peng, and J. Du,
  *High-Accuracy Temporal Prediction via Experimental Quantum Reservoir Computing in Correlated Spins*,
  arXiv:2508.12383v2 (2025).

## Main results
* `multi_spin_eqE9_lindblad_and_contraction`:
  - Explicit `N`-spin Eq. (E9) independent Lindblad generator `R[ρ] = ∑_k R^{(k)}[ρ]` on
    `SpinReg N := Fin N → Bool` (`2^N × 2^N` matrices), proving exact trace preservation
    `Tr(R[ρ]) = 0` and exact product thermal equilibrium fixed point `R[⨂_k ρ_eq(p_k)] = 0`;
  - Exact `N`-spin finite-time relaxation channel `Φ_τ = ⨂_k Φ_τ^{(k)}` (exact solution of Eq. E9)
    diagonalized in the non-unital `ρ_eq`-shifted operator eigenbasis `{E_s : s : Fin N → Fin 4}`,
    proving exact spectral contraction on ALL nontrivial modes `s ≠ 0` (`Tr(E_s) = 0`) with
    geometric factor `exp(-n τ / T_max) < 1` for arbitrary `N ≥ 1` and arbitrary polarizations
    `p_k ∈ [-1, 1]`.
* `nmr_rf_pulse_and_ising_eqB3_circuit`:
  - Explicit `N`-spin NMR global RF `x`-rotation pulse `∏_{k ∈ S_in} R_x^{(k)}(θ)` (Eq. E1,
    p. 12): exact unitarity and one-parameter group law `U(θ₁) U(θ₂) = U(θ₁ + θ₂)`;
  - Explicit `N`-spin Ising free-evolution propagator `U_Ising(t) = exp(-i H t)` (Eq. E3, p. 13):
    exact unitarity, 1-parameter group law, and entrywise Schrödinger ODE `d/dt U(t) = -i H U(t)`;
  - Exact `N`-spin Eq. (B3) Heisenberg-picture matrix identity (p. 10):
    `U_Ising(t)ᴴ * (σ_+^{(0)} ⊗ I_{N-1}) * U_Ising(t)` equals
    `∑_{q' : Fin N → Bool} exp(-i (2π ν₀ + π ∑_{n=1}^{N-1} (-1)^{q'_n} J_{0,n}) t) |1, q'⟩⟨0, q'|`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.SpinQRC25

open scoped BigOperators Matrix ComplexConjugate

/-- `N`-spin computational basis register `Fin N → Bool` (`false` = `|0⟩`, `true` = `|1⟩`). -/
abbrev SpinReg (N : ℕ) := Fin N → Bool

/-- Convert `Bool` (`false = |0⟩`, `true = |1⟩`) to `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

/-- Tensor product of `N` single-spin `2 × 2` matrices on `SpinReg N`. -/
def spinTensor {N : ℕ} (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (SpinReg N) (SpinReg N) ℂ :=
  Matrix.of fun a b => ∏ k : Fin N, M k (boolToFin2 (a k)) (boolToFin2 (b k))

/-- Apply a single-spin superoperator `Φ : Mat2 → Mat2` to spin `k : Fin N` of an `N`-spin matrix. -/
def liftSuper {N : ℕ} (k : Fin N)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (SpinReg N) (SpinReg N) ℂ) : Matrix (SpinReg N) (SpinReg N) ℂ :=
  Matrix.of fun a b =>
    let slice : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j =>
        ρ (Function.update a k (i == 1)) (Function.update b k (j == 1))
    Φ slice (boolToFin2 (a k)) (boolToFin2 (b k))

/-- Multi-spin Eq. (E9) independent Lindblad relaxation generator `R[ρ] = ∑_k R^{(k)}[ρ]` (p. 13). -/
noncomputable def multiSpinLindblad {N : ℕ} (T1 Tphi p : Fin N → ℝ)
    (ρ : Matrix (SpinReg N) (SpinReg N) ℂ) : Matrix (SpinReg N) (SpinReg N) ℂ :=
  ∑ k : Fin N, liftSuper k (lindbladRelax (T1 k) (Tphi k) (p k)) ρ

private lemma liftSuper_trace_zero {N : ℕ} (k : Fin N)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hΦ : ∀ σ, Matrix.trace (Φ σ) = 0) (ρ : Matrix (SpinReg N) (SpinReg N) ℂ) :
    Matrix.trace (liftSuper k Φ ρ) = 0 := by
  simp only [Matrix.trace, Matrix.diag, liftSuper, Matrix.of_apply]
  let flipk : SpinReg N → SpinReg N := fun a => Function.update a k (!(a k))
  have hslice_eq : ∀ a : SpinReg N,
      (Matrix.of fun i j : Fin 2 =>
        ρ (Function.update (flipk a) k (i == 1)) (Function.update (flipk a) k (j == 1))) =
      Matrix.of fun i j : Fin 2 =>
        ρ (Function.update a k (i == 1)) (Function.update a k (j == 1)) := by
    intro a; ext i j; simp [flipk]
  have hpair : (2 : ℂ) * ∑ a : SpinReg N,
      Φ (Matrix.of fun i j => ρ (Function.update a k (i == 1)) (Function.update a k (j == 1)))
        (boolToFin2 (a k)) (boolToFin2 (a k)) = 0 := by
    have hbij : ∑ a : SpinReg N,
        Φ (Matrix.of fun i j => ρ (Function.update a k (i == 1)) (Function.update a k (j == 1)))
          (boolToFin2 (a k)) (boolToFin2 (a k)) =
        ∑ a : SpinReg N,
        Φ (Matrix.of fun i j => ρ (Function.update a k (i == 1)) (Function.update a k (j == 1)))
          (boolToFin2 (!(a k))) (boolToFin2 (!(a k))) := by
      refine Fintype.sum_equiv
        ⟨flipk, flipk, fun a => by ext j; by_cases h : j = k <;> simp [flipk, h],
         fun a => by ext j; by_cases h : j = k <;> simp [flipk, h]⟩ _ _ ?_
      intro a
      simp only [Equiv.coe_fn_mk, hslice_eq a, flipk, Function.update_self, Bool.not_not]
    have hsum2 :
        (∑ a : SpinReg N,
          Φ (Matrix.of fun i j => ρ (Function.update a k (i == 1)) (Function.update a k (j == 1)))
            (boolToFin2 (a k)) (boolToFin2 (a k))) +
        (∑ a : SpinReg N,
          Φ (Matrix.of fun i j => ρ (Function.update a k (i == 1)) (Function.update a k (j == 1)))
            (boolToFin2 (!(a k))) (boolToFin2 (!(a k)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro a _
      have htr := hΦ (Matrix.of fun i j =>
        ρ (Function.update a k (i == 1)) (Function.update a k (j == 1)))
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
      cases ha : a k
      · simpa [boolToFin2] using htr
      · rw [add_comm]; simpa [boolToFin2] using htr
    rw [← hbij] at hsum2
    linear_combination hsum2
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hpair).resolve_left h2

private lemma liftSuper_spinTensor {N : ℕ} (k : Fin N)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hlin : ∀ (c : ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ), Φ (c • σ) = c • Φ σ)
    (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    liftSuper k Φ (spinTensor M) =
      spinTensor (Function.update M k (Φ (M k))) := by
  ext a b
  simp only [liftSuper, spinTensor, Matrix.of_apply]
  let c : ℂ := ∏ j ∈ Finset.univ.erase k, M j (boolToFin2 (a j)) (boolToFin2 (b j))
  have hslice : (Matrix.of fun i j : Fin 2 =>
      ∏ r : Fin N, M r (boolToFin2 (Function.update a k (i == 1) r))
        (boolToFin2 (Function.update b k (j == 1) r))) = c • M k := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk : M k (boolToFin2 (Function.update a k (i == 1) k))
        (boolToFin2 (Function.update b k (j == 1) k)) = M k i j := by
      simp only [Function.update_self]
      fin_cases i <;> fin_cases j <;> simp [boolToFin2]
    have hrest : (∏ r ∈ Finset.univ.erase k,
        M r (boolToFin2 (Function.update a k (i == 1) r))
          (boolToFin2 (Function.update b k (j == 1) r))) = c := by
      apply Finset.prod_congr rfl; intro r hr
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      simp [hrk]
    rw [hk, hrest, mul_comm]
  rw [hslice, hlin, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest2 : (∏ r ∈ Finset.univ.erase k,
      Function.update M k (Φ (M k)) r (boolToFin2 (a r)) (boolToFin2 (b r))) = c := by
    apply Finset.prod_congr rfl; intro r hr
    have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
    simp [hrk]
  simp only [Function.update_self, hrest2, mul_comm]

/-! ## Section 2: Exact `N`-Spin Finite-Time Relaxation Channel & Non-Unital Eigenbasis Contraction -/

/-- Exact single-spin finite-time relaxation channel `Φ_τ` solving Eq. (E5) at time `τ`:
`Φ_τ(ρ) = (Tr ρ) ρ_eq(p) + (1/2) e^{-τ/T1} (ρ₀₀ - ρ₁₁ - p Tr ρ) σ_z + e^{-τ/T2} (ρ₀₁ |0⟩⟨1| + ρ₁₀ |1⟩⟨0|)`. -/
noncomputable def singleSpinChan (T1 Tphi p τ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let tr := ρ 0 0 + ρ 1 1
  let e1 : ℂ := ((Real.exp (-τ / T1) : ℝ) : ℂ)
  let e2 : ℂ := ((Real.exp (-τ * invT2 T1 Tphi) : ℝ) : ℂ)
  let pz : ℂ := (p : ℂ) * tr + ((ρ 0 0 - ρ 1 1) - (p : ℂ) * tr) * e1
  !![(tr + pz) / 2, ρ 0 1 * e2;
     ρ 1 0 * e2, (tr - pz) / 2]

/-- Single-spin `ρ_eq`-shifted eigenbasis `{E_0 = ρ_eq(p), E_1 = σ_x, E_2 = σ_y, E_3 = σ_z}`. -/
noncomputable def relaxBasis (p : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => rhoEq p
  | 1 => !![(0 : ℂ), 1; 1, 0]
  | 2 => !![(0 : ℂ), -Complex.I; Complex.I, 0]
  | 3 => sigmaZ

/-- Eigenvalue of `singleSpinChan T1 Tphi p τ` on basis element `relaxBasis p s`. -/
noncomputable def relaxEig (T1 Tphi τ : ℝ) (s : Fin 4) : ℝ :=
  match s with
  | 0 => 1
  | 1 => Real.exp (-τ * invT2 T1 Tphi)
  | 2 => Real.exp (-τ * invT2 T1 Tphi)
  | 3 => Real.exp (-τ / T1)

private lemma singleSpinChan_eigen {T1 Tphi p τ : ℝ} (s : Fin 4) :
    singleSpinChan T1 Tphi p τ (relaxBasis p s) =
      ((relaxEig T1 Tphi τ s : ℝ) : ℂ) • relaxBasis p s := by
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [singleSpinChan, relaxBasis, relaxEig, rhoEq, sigmaZ] <;> ring

private lemma singleSpinChan_linear (T1 Tphi p τ : ℝ) (c : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSpinChan T1 Tphi p τ (c • ρ) = c • singleSpinChan T1 Tphi p τ ρ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [singleSpinChan] <;> ring

/-- Exact `N`-spin tensor-product relaxation channel `Φ_τ = ⨂_{k : Fin N} Φ_τ^{(k)}` applied via
sequential commuting lifts `liftSuper k (singleSpinChan (T1 k) (Tphi k) (p k) τ)`. -/
noncomputable def multiSpinChan {N : ℕ} (T1 Tphi p : Fin N → ℝ) (τ : ℝ)
    (ρ : Matrix (SpinReg N) (SpinReg N) ℂ) : Matrix (SpinReg N) (SpinReg N) ℂ :=
  (List.finRange N).foldl
    (fun acc k => liftSuper k (singleSpinChan (T1 k) (Tphi k) (p k) τ) acc) ρ

/-- `N`-spin `ρ_eq`-shifted eigenbasis `E_s = ⨂_k relaxBasis (p k) (s k)`. -/
noncomputable def multiRelaxBasis {N : ℕ} (p : Fin N → ℝ) (s : Fin N → Fin 4) :
    Matrix (SpinReg N) (SpinReg N) ℂ :=
  spinTensor (fun k => relaxBasis (p k) (s k))

/-- Eigenvalue `λ_s = ∏_k relaxEig (T1 k) (Tphi k) τ (s k)` of `multiSpinChan` on `E_s`. -/
noncomputable def multiRelaxEig {N : ℕ} (T1 Tphi : Fin N → ℝ) (τ : ℝ) (s : Fin N → Fin 4) : ℝ :=
  ∏ k : Fin N, relaxEig (T1 k) (Tphi k) τ (s k)

private lemma multiSpinChan_eigen {N : ℕ} (T1 Tphi p : Fin N → ℝ) (τ : ℝ) (s : Fin N → Fin 4) :
    multiSpinChan T1 Tphi p τ (multiRelaxBasis p s) =
      ((multiRelaxEig T1 Tphi τ s : ℝ) : ℂ) • multiRelaxBasis p s := by
  unfold multiSpinChan multiRelaxBasis multiRelaxEig
  suffices h : ∀ (l : List (Fin N)), l.Nodup →
      l.foldl (fun acc k => liftSuper k (singleSpinChan (T1 k) (Tphi k) (p k) τ) acc)
        (spinTensor fun k => relaxBasis (p k) (s k)) =
      spinTensor fun k =>
        if k ∈ l then ((relaxEig (T1 k) (Tphi k) τ (s k) : ℝ) : ℂ) • relaxBasis (p k) (s k)
        else relaxBasis (p k) (s k) by
    rw [h (List.finRange N) (List.nodup_finRange N)]
    ext a b
    simp only [spinTensor, Matrix.of_apply, List.mem_finRange, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul, Finset.prod_mul_distrib, Complex.ofReal_prod]
  intro l hnd
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs k ih =>
    have hnd_xs : xs.Nodup := (List.nodup_append.mp hnd).1
    have hk_not : k ∉ xs := by
      intro hmem
      have := (List.nodup_append.mp hnd).2.2 k hmem k List.mem_cons_self
      exact this rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hnd_xs]
    rw [liftSuper_spinTensor k _ (singleSpinChan_linear (T1 k) (Tphi k) (p k) τ)]
    apply congrArg spinTensor
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, hk_not, ↓reduceIte, List.mem_append, List.mem_singleton,
        or_true]
      exact singleSpinChan_eigen (s j)
    · simp only [Function.update_of_ne hjk, List.mem_append, List.mem_singleton, hjk, or_false]

private lemma multiRelaxBasis_trace {N : ℕ} (p : Fin N → ℝ) (s : Fin N → Fin 4) :
    Matrix.trace (multiRelaxBasis p s) = if s = 0 then 1 else 0 := by
  unfold multiRelaxBasis spinTensor
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  have hprod : (∏ k : Fin N, ∑ b : Bool, relaxBasis (p k) (s k) (boolToFin2 b) (boolToFin2 b)) =
      ∑ a : SpinReg N, ∏ k : Fin N, relaxBasis (p k) (s k) (boolToFin2 (a k)) (boolToFin2 (a k)) :=
    Fintype.prod_sum (fun k b => relaxBasis (p k) (s k) (boolToFin2 b) (boolToFin2 b))
  rw [← hprod]
  have h1 : ∀ k : Fin N,
      (∑ b : Bool, relaxBasis (p k) (s k) (boolToFin2 b) (boolToFin2 b)) =
        if s k = 0 then 1 else 0 := by
    intro k
    rw [Fintype.sum_bool]
    generalize hsk : s k = x
    fin_cases x <;> simp [relaxBasis, rhoEq, sigmaZ, boolToFin2]
    ring
  simp_rw [h1]
  by_cases hs : s = 0
  · subst hs; simp
  · simp only [hs, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by by_contra h; push Not at h; exact hs (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- **Main Theorem 1 (Multi-Spin Eq. (E9) Independent Lindblad Dynamics & Non-Unital Eigenbasis
Fading-Memory Contraction, Eq. (E9) & Appendix I, pp. 13, 18)**:
For EVERY `N ≥ 1`, positive relaxation times `T1 k, Tphi k > 0`, polarizations `p k ∈ [-1, 1]`,
and step duration `τ > 0`:
(i) Exact `N`-spin Eq. (E9) trace preservation: `Matrix.trace (multiSpinLindblad T1 Tphi p ρ) = 0`;
(ii) Exact `N`-spin product thermal equilibrium fixed point:
     `multiSpinLindblad T1 Tphi p (spinTensor (fun k => rhoEq (p k))) = 0`;
(iii) Exact `N`-spin spectral decomposition of `multiSpinChan T1 Tphi p τ` on the `ρ_eq`-shifted
      basis `multiRelaxBasis p s` with `Tr(E_s) = 1` iff `s = 0` and `0` otherwise;
(iv) Strict multi-spin fading-memory contraction on ALL nontrivial modes `s ≠ 0`: letting
     `T_max > 0` upper-bound every `T1 k` and `(invT2 (T1 k) (Tphi k))⁻¹`, every mode `s ≠ 0`
     obeys `0 < multiRelaxEig T1 Tphi τ s ≤ Real.exp (-τ / T_max) < 1`, so after `n` steps
     `(multiRelaxEig T1 Tphi τ s) ^ n ≤ Real.exp (-(n : ℝ) * τ / T_max)` decays geometrically to `0`! -/
theorem multi_spin_eqE9_lindblad_and_contraction {N : ℕ}
    (T1 Tphi p : Fin N → ℝ) (hT1 : ∀ k, 0 < T1 k) (hTphi : ∀ k, 0 < Tphi k)
    (hp_lo : ∀ k, -1 ≤ p k) (hp_hi : ∀ k, p k ≤ 1) :
    (∀ ρ : Matrix (SpinReg N) (SpinReg N) ℂ,
      Matrix.trace (multiSpinLindblad T1 Tphi p ρ) = 0) ∧
    (multiSpinLindblad T1 Tphi p (spinTensor fun k => rhoEq (p k)) = 0) ∧
    (∀ (τ : ℝ) (s : Fin N → Fin 4),
      multiSpinChan T1 Tphi p τ (multiRelaxBasis p s) =
        ((multiRelaxEig T1 Tphi τ s : ℝ) : ℂ) • multiRelaxBasis p s ∧
      Matrix.trace (multiRelaxBasis p s) = if s = 0 then 1 else 0) ∧
    (∀ {τ Tmax : ℝ}, 0 < τ → 0 < Tmax →
      (∀ k, T1 k ≤ Tmax ∧ (invT2 (T1 k) (Tphi k))⁻¹ ≤ Tmax) →
      ∀ (s : Fin N → Fin 4), s ≠ 0 →
        0 < multiRelaxEig T1 Tphi τ s ∧
        multiRelaxEig T1 Tphi τ s ≤ Real.exp (-τ / Tmax) ∧
        Real.exp (-τ / Tmax) < 1 ∧
        ∀ n : ℕ, (multiRelaxEig T1 Tphi τ s) ^ n ≤ Real.exp (-(n : ℝ) * τ / Tmax)) := by
  refine ⟨?_, ?_, fun τ s => ⟨multiSpinChan_eigen T1 Tphi p τ s, multiRelaxBasis_trace p s⟩, ?_⟩
  · intro ρ
    unfold multiSpinLindblad
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero; intro k _
    exact liftSuper_trace_zero k _
      (lindblad_relaxation_equilibrium_and_eqE8 (hT1 k) (hTphi k) (hp_lo k) (hp_hi k)).1 ρ
  · unfold multiSpinLindblad
    apply Finset.sum_eq_zero; intro k _
    have hlin : ∀ (c : ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ),
        lindbladRelax (T1 k) (Tphi k) (p k) (c • σ) =
          c • lindbladRelax (T1 k) (Tphi k) (p k) σ := by
      intro c σ
      have ht : ∀ L : Matrix (Fin 2) (Fin 2) ℂ,
          lindbladTerm L (c • σ) = c • lindbladTerm L σ := fun L => by
        unfold lindbladTerm
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
        congr 1; congr 1
        · congr 1; ring
        · congr 1; ring
        · congr 1; ring
      unfold lindbladRelax
      dsimp only
      rw [ht, ht, ht, smul_add, smul_add]
    rw [liftSuper_spinTensor k _ hlin]
    have hfix := (lindblad_relaxation_equilibrium_and_eqE8 (hT1 k) (hTphi k) (hp_lo k) (hp_hi k)).2.1
    rw [hfix]
    ext a b
    simp only [spinTensor, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  · intro τ Tmax hτ hTmax hdom s hs
    have hpos_eig : ∀ k, 0 < relaxEig (T1 k) (Tphi k) τ (s k) := fun k => by
      generalize s k = x
      fin_cases x <;> simp [relaxEig, Real.exp_pos]
    have hle1_eig : ∀ k, relaxEig (T1 k) (Tphi k) τ (s k) ≤ 1 := fun k => by
      have hi2 : 0 < invT2 (T1 k) (Tphi k) := by
        unfold invT2
        have h1 : 0 < (2 * T1 k)⁻¹ := inv_pos.mpr (by linarith [hT1 k])
        have h2 : 0 < (Tphi k)⁻¹ := inv_pos.mpr (hTphi k)
        linarith
      generalize s k = x
      fin_cases x <;> simp only [relaxEig]
      · exact le_rfl
      · exact Real.exp_le_one_iff.mpr (by nlinarith)
      · exact Real.exp_le_one_iff.mpr (by nlinarith)
      · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (hT1 k).le)
    have hle_exp : ∀ k, s k ≠ 0 →
        relaxEig (T1 k) (Tphi k) τ (s k) ≤ Real.exp (-τ / Tmax) := by
      intro k hsk
      have hi2 : 0 < invT2 (T1 k) (Tphi k) := by
        unfold invT2
        have h1 : 0 < (2 * T1 k)⁻¹ := inv_pos.mpr (by linarith [hT1 k])
        have h2 : 0 < (Tphi k)⁻¹ := inv_pos.mpr (hTphi k)
        linarith
      generalize hval : s k = x at hsk ⊢
      fin_cases x
      · exact False.elim (hsk rfl)
      · simp only [relaxEig]
        apply Real.exp_le_exp.mpr
        have hinv : Tmax⁻¹ ≤ invT2 (T1 k) (Tphi k) := by
          have := inv_anti₀ (inv_pos.mpr hi2) (hdom k).2
          simpa using this
        rw [show -τ / Tmax = -τ * Tmax⁻¹ by ring]
        nlinarith
      · simp only [relaxEig]
        apply Real.exp_le_exp.mpr
        have hinv : Tmax⁻¹ ≤ invT2 (T1 k) (Tphi k) := by
          have := inv_anti₀ (inv_pos.mpr hi2) (hdom k).2
          simpa using this
        rw [show -τ / Tmax = -τ * Tmax⁻¹ by ring]
        nlinarith
      · simp only [relaxEig]
        apply Real.exp_le_exp.mpr
        have hinv : Tmax⁻¹ ≤ (T1 k)⁻¹ := inv_anti₀ (hT1 k) (hdom k).1
        rw [show -τ / Tmax = -τ * Tmax⁻¹ by ring, show -τ / T1 k = -τ * (T1 k)⁻¹ by ring]
        nlinarith
    have hpos : 0 < multiRelaxEig T1 Tphi τ s :=
      Finset.prod_pos fun k _ => hpos_eig k
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, s k₀ ≠ 0 := by by_contra h; push Not at h; exact hs (funext h)
    have hle : multiRelaxEig T1 Tphi τ s ≤ Real.exp (-τ / Tmax) := by
      unfold multiRelaxEig
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hrest : (∏ k ∈ Finset.univ.erase k₀, relaxEig (T1 k) (Tphi k) τ (s k)) ≤ 1 := by
        have hgen : ∀ S : Finset (Fin N),
            0 ≤ (∏ k ∈ S, relaxEig (T1 k) (Tphi k) τ (s k)) ∧
            (∏ k ∈ S, relaxEig (T1 k) (Tphi k) τ (s k)) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ihS =>
            rw [Finset.prod_insert ha]
            exact ⟨mul_nonneg (hpos_eig a).le ihS.1,
              (mul_le_mul_of_nonneg_left ihS.2 (hpos_eig a).le).trans (by simpa using hle1_eig a)⟩
        exact (hgen (Finset.univ.erase k₀)).2
      calc relaxEig (T1 k₀) (Tphi k₀) τ (s k₀) *
            ∏ k ∈ Finset.univ.erase k₀, relaxEig (T1 k) (Tphi k) τ (s k)
          ≤ relaxEig (T1 k₀) (Tphi k₀) τ (s k₀) * 1 :=
            mul_le_mul_of_nonneg_left hrest (hpos_eig k₀).le
        _ = relaxEig (T1 k₀) (Tphi k₀) τ (s k₀) := mul_one _
        _ ≤ Real.exp (-τ / Tmax) := hle_exp k₀ hk₀
    have hlt1 : Real.exp (-τ / Tmax) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hTmax)
    refine ⟨hpos, hle, hlt1, fun n => ?_⟩
    calc (multiRelaxEig T1 Tphi τ s) ^ n
        ≤ (Real.exp (-τ / Tmax)) ^ n := pow_le_pow_left₀ hpos.le hle n
      _ = Real.exp ((n : ℝ) * (-τ / Tmax)) := (Real.exp_nat_mul (-τ / Tmax) n).symm
      _ = Real.exp (-(n : ℝ) * τ / Tmax) := by congr 1; ring

/-! ## Section 3: Explicit `N`-Spin NMR RF-Pulse Unitaries & Ising Free-Evolution Circuit (Eqs. E1, E3, B3) -/

/-- Single-spin `R_x(θ) = exp(-i (θ/2) σ_x) = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rxSpin (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.I * (Real.sin (θ / 2) : ℂ);
     -Complex.I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Global NMR RF `x`-rotation pulse `∏_{k ∈ S_in} R_x^{(k)}(θ)` (Eq. E1, p. 12). -/
noncomputable def rfPulseX {N : ℕ} (S_in : Fin N → Bool) (θ : ℝ) :
    Matrix (SpinReg N) (SpinReg N) ℂ :=
  spinTensor fun k => if S_in k then rxSpin θ else 1

/-- `N`-spin Ising internal Hamiltonian `H = diag(isingEnergy ν J q)` (Eq. E3, p. 13). -/
noncomputable def isingHam {N : ℕ} (ν : Fin N → ℝ) (J : Fin N → Fin N → ℝ) :
    Matrix (SpinReg N) (SpinReg N) ℂ :=
  Matrix.diagonal fun q => ((isingEnergy ν J q : ℝ) : ℂ)

/-- `N`-spin Ising free-evolution unitary `U_Ising(t) = exp(-i H t)` (Eq. B3, p. 10). -/
noncomputable def isingEvolution {N : ℕ} (ν : Fin N → ℝ) (J : Fin N → Fin N → ℝ) (t : ℝ) :
    Matrix (SpinReg N) (SpinReg N) ℂ :=
  Matrix.diagonal fun q => Complex.exp (-(Complex.I * ((t * isingEnergy ν J q : ℝ) : ℂ)))

/-- Spin-0 raising operator `σ_+^{(0)} ⊗ I_{N-1} = |1⟩⟨0|_0 ⊗ I_{N-1}` on `SpinReg (N + 1)`
(proportional to `σ_y^{(0)} + i σ_x^{(0)}` in Eq. B3, p. 10). -/
def spin0Raising (N : ℕ) : Matrix (SpinReg (N + 1)) (SpinReg (N + 1)) ℂ :=
  spinTensor (Fin.cases sigmaPlus (fun _ => 1))

private lemma rxSpin_unitary (θ : ℝ) : (rxSpin θ)ᴴ * rxSpin θ = 1 := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  ext i j
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [rxSpin, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · simp only [rxSpin, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  · simp only [rxSpin, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  · simp only [rxSpin, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

private lemma rxSpin_mul (θ₁ θ₂ : ℝ) : rxSpin θ₁ * rxSpin θ₂ = rxSpin (θ₁ + θ₂) := by
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) -
        (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.cos_add]
    push_cast; ring
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.sin (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
        (Real.cos (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.sin_add]
    push_cast; ring
  ext i j
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [rxSpin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hc]
    linear_combination (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq
  · simp only [rxSpin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hs]
    ring
  · simp only [rxSpin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hs]
    ring
  · simp only [rxSpin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hc]
    linear_combination (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq

private lemma spinTensor_mul {N : ℕ} (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    spinTensor A * spinTensor B = spinTensor (fun k => A k * B k) := by
  ext a b
  simp only [Matrix.mul_apply, spinTensor, Matrix.of_apply, ← Finset.prod_mul_distrib]
  have hprod : (∏ k : Fin N, ∑ x : Bool,
        A k (boolToFin2 (a k)) (boolToFin2 x) * B k (boolToFin2 x) (boolToFin2 (b k))) =
      ∑ c : SpinReg N, ∏ k : Fin N,
        A k (boolToFin2 (a k)) (boolToFin2 (c k)) * B k (boolToFin2 (c k)) (boolToFin2 (b k)) :=
    Fintype.prod_sum (fun k x =>
      A k (boolToFin2 (a k)) (boolToFin2 x) * B k (boolToFin2 x) (boolToFin2 (b k)))
  rw [← hprod]
  apply Finset.prod_congr rfl; intro k _
  rw [Fintype.sum_bool, Fin.sum_univ_two]
  simp [boolToFin2, add_comm]

/-- **Main Theorem 2 (Explicit `N`-Spin NMR RF-Pulse Unitaries, Ising Free-Evolution ODE, & Exact
Eq. (B3) Heisenberg-Picture Matrix Evolution, Appendix B & E, pp. 10, 12–13)**:
(i) The global RF `x`-rotation pulse `rfPulseX S_in θ` (Eq. E1) is strictly unitary and forms a
    one-parameter group `rfPulseX S_in θ₁ * rfPulseX S_in θ₂ = rfPulseX S_in (θ₁ + θ₂)`;
(ii) The Ising free-evolution matrix `isingEvolution ν J t` is strictly unitary, satisfies
     `U(0) = 1`, `U(t₁) * U(t₂) = U(t₁ + t₂)`, and solves the entrywise Schrödinger ODE
     `d/dt U(t) = -i · isingHam ν J * U(t)` certifying `U(t) = exp(-i H t)`;
(iii) **Exact `N`-spin Eq. (B3) Heisenberg-picture matrix identity**: for any `N : ℕ`,
      `U_Ising(t)ᴴ * spin0Raising N * U_Ising(t)` has exact entry at `(a, b) : SpinReg (N + 1)`
      equal to `exp(-i t · (2π ν 0 + π ∑_{n : Fin N} (-1)^{a (n.succ)} J 0 n.succ))` when
      `a 0 = true`, `b 0 = false`, and `∀ n, a n.succ = b n.succ`, and `0` otherwise — directly
      realizing all `2^N` spectator-indexed coherence frequencies of Eq. (B3) at circuit level! -/
theorem nmr_rf_pulse_and_ising_eqB3_circuit :
    (∀ {N : ℕ} (S_in : Fin N → Bool) (θ₁ θ₂ : ℝ),
      (rfPulseX S_in θ₁)ᴴ * rfPulseX S_in θ₁ = 1 ∧
      rfPulseX S_in θ₁ * rfPulseX S_in θ₂ = rfPulseX S_in (θ₁ + θ₂)) ∧
    (∀ {N : ℕ} (ν : Fin N → ℝ) (J : Fin N → Fin N → ℝ) (t₁ t₂ : ℝ),
      (isingEvolution ν J t₁)ᴴ * isingEvolution ν J t₁ = 1 ∧
      isingEvolution ν J 0 = 1 ∧
      isingEvolution ν J t₁ * isingEvolution ν J t₂ = isingEvolution ν J (t₁ + t₂) ∧
      ∀ a b : SpinReg N,
        HasDerivAt (fun t => isingEvolution ν J t a b)
          ((-Complex.I • (isingHam ν J * isingEvolution ν J t₁)) a b) t₁) ∧
    (∀ {N : ℕ} (ν : Fin (N + 1) → ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ) (t : ℝ)
        (a b : SpinReg (N + 1)),
      ((isingEvolution ν J t)ᴴ * spin0Raising N * isingEvolution ν J t) a b =
        if a 0 = true ∧ b 0 = false ∧ ∀ n : Fin N, a n.succ = b n.succ then
          Complex.exp (-(Complex.I *
            (((t * (2 * Real.pi * ν 0 +
              Real.pi * ∑ n : Fin N, spinSign (a n.succ) * J 0 n.succ) : ℝ) : ℂ))))
        else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N S_in θ₁ θ₂
    constructor
    · have hconj : (rfPulseX S_in θ₁)ᴴ =
          spinTensor fun k => (if S_in k then rxSpin θ₁ else 1)ᴴ := by
        ext a b; simp [rfPulseX, spinTensor, Matrix.conjTranspose_apply]
      rw [hconj, rfPulseX, spinTensor_mul]
      have h1 : (fun k : Fin N =>
          (if S_in k then rxSpin θ₁ else (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
          (if S_in k then rxSpin θ₁ else 1)) = fun _ => 1 := by
        funext k; split_ifs
        · exact rxSpin_unitary θ₁
        · simp
      rw [h1]
      ext a b; simp only [spinTensor, Matrix.of_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by by_contra h; push Not at h; exact hab (funext h)
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by
          cases ha : a k <;> cases hb : b k <;> simp_all [boolToFin2])
    · unfold rfPulseX
      rw [spinTensor_mul]
      congr 1; funext k; split_ifs
      · exact rxSpin_mul θ₁ θ₂
      · simp
  · intro N ν J t₁ t₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a b
      simp only [isingEvolution, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
            Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
          rw [← Complex.exp_add]; simp
        · simp [hab]
      · intro c _ hca; simp [hca]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    · ext a b; simp [isingEvolution, Matrix.diagonal_apply, Matrix.one_apply]
    · ext a b
      simp only [isingEvolution, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, ← Complex.exp_add]
          congr 1; push_cast; ring
        · simp [hab]
      · intro c _ hca; simp [hca.symm]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    · intro a b
      by_cases hab : a = b
      · subst hab
        have hfn : (fun t : ℝ => isingEvolution ν J t a a) =
            fun t : ℝ => Complex.exp (-(Complex.I * ((isingEnergy ν J a : ℝ) : ℂ)) * (t : ℂ)) := by
          funext t; simp only [isingEvolution, Matrix.diagonal_apply_eq]; congr 1; push_cast; ring
        rw [hfn]
        have hcoe : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t₁ := by
          have h := (Complex.ofRealCLM.hasFDerivAt (x := t₁)).hasDerivAt
          rwa [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
        have hd1 : HasDerivAt (fun t : ℝ =>
            (-(Complex.I * ((isingEnergy ν J a : ℝ) : ℂ))) * (t : ℂ))
            (-(Complex.I * ((isingEnergy ν J a : ℝ) : ℂ))) t₁ := by
          simpa using hcoe.const_mul (-(Complex.I * ((isingEnergy ν J a : ℝ) : ℂ)))
        have hd2 := hd1.cexp
        have hrhs : ((-Complex.I • (isingHam ν J * isingEvolution ν J t₁)) a a) =
            Complex.exp (-(Complex.I * ((isingEnergy ν J a : ℝ) : ℂ)) * (t₁ : ℂ)) *
              -(Complex.I * ((isingEnergy ν J a : ℝ) : ℂ)) := by
          simp only [Matrix.smul_apply, smul_eq_mul, isingHam, isingEvolution, Matrix.mul_apply,
            Matrix.diagonal_apply]
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]
            have harg : -(Complex.I * ((t₁ * isingEnergy ν J a : ℝ) : ℂ)) =
                -(Complex.I * ((isingEnergy ν J a : ℝ) : ℂ)) * (t₁ : ℂ) := by push_cast; ring
            rw [harg]; ring
          · intro c _ hca; simp [hca.symm]
          · intro h'; exact False.elim (h' (Finset.mem_univ _))
        rwa [hrhs]
      · have hfn : (fun t : ℝ => isingEvolution ν J t a b) = fun _ => 0 := by
          funext t; simp [isingEvolution, Matrix.diagonal_apply_ne _ hab]
        have hrhs : (-Complex.I • (isingHam ν J * isingEvolution ν J t₁)) a b = 0 := by
          simp only [Matrix.smul_apply, smul_eq_mul, isingHam, isingEvolution, Matrix.mul_apply,
            Matrix.diagonal_apply]
          rw [Finset.sum_eq_single a]
          · simp [hab]
          · intro c _ hca; simp [hca.symm]
          · intro h'; exact False.elim (h' (Finset.mem_univ _))
        rw [hfn, hrhs]
        exact hasDerivAt_const t₁ (0 : ℂ)
  · intro N ν J t a b
    have hdiag_conj : ((isingEvolution ν J t)ᴴ * spin0Raising N * isingEvolution ν J t) a b =
        Complex.exp (Complex.I * ((t * (isingEnergy ν J a - isingEnergy ν J b) : ℝ) : ℂ)) *
          spin0Raising N a b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingEvolution, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
            Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
          rw [mul_assoc, mul_comm (spin0Raising N a b), ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        · intro c _ hca; simp [hca]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · intro c _ hcb; simp [hcb]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    rw [hdiag_conj]
    have hraise : spin0Raising N a b =
        if a 0 = true ∧ b 0 = false ∧ ∀ n : Fin N, a n.succ = b n.succ then 1 else 0 := by
      unfold spin0Raising spinTensor
      simp only [Matrix.of_apply, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
      by_cases hcond : a 0 = true ∧ b 0 = false ∧ ∀ n : Fin N, a n.succ = b n.succ
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hcond.1, hcond.2.1]
        have hrest : (∏ n : Fin N, (1 : Matrix (Fin 2) (Fin 2) ℂ)
            (boolToFin2 (a n.succ)) (boolToFin2 (b n.succ))) = 1 :=
          Finset.prod_eq_one fun n _ => by rw [hcond.2.2 n]; simp
        rw [hrest, mul_one]; simp [sigmaPlus, boolToFin2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        by_cases h0 : a 0 = true ∧ b 0 = false
        · have hrest0 : ¬ ∀ n : Fin N, a n.succ = b n.succ := fun h => hcond ⟨h0.1, h0.2, h⟩
          push Not at hrest0
          rcases hrest0 with ⟨n, hn⟩
          have hp0 : (∏ k : Fin N, (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (boolToFin2 (a k.succ)) (boolToFin2 (b k.succ))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ n) (by
              cases ha : a n.succ <;> cases hb : b n.succ <;> simp_all [boolToFin2])
          rw [hp0, mul_zero]
        · cases ha0 : a 0 <;> cases hb0 : b 0 <;> simp_all [sigmaPlus, boolToFin2]
    rw [hraise]
    split_ifs with hcond
    · rw [mul_one]
      let q' : Fin N → Bool := fun n => a n.succ
      have ha_eq : a = consSpin true q' := by
        ext i; refine Fin.cases ?_ (fun n => ?_) i
        · simp [consSpin, hcond.1]
        · simp [consSpin, q']
      have hb_eq : b = consSpin false q' := by
        ext i; refine Fin.cases ?_ (fun n => ?_) i
        · simp [consSpin, hcond.2.1]
        · simp [consSpin, q', hcond.2.2 n]
      have hdiff := (time_multiplexed_duality_and_ising_eqB3.2.1 ν J q' 0).1
      rw [ha_eq, hb_eq, hdiff]
      congr 1; simp only [consSpin, Fin.cases_succ]; push_cast; ring
    · simp

end QatlibQuantumMachineLearning.Papers.SpinQRC25
