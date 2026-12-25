module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import QatlibQuantumMachineLearning.Papers.UnifiedQRC24.ReservoirUniversality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Quantum Echo State Networks, CPTP Kraus Representations, Continuous-Time
# Spike-Train Liquid State Machines, and Source Errata Audit (`UnifiedQRC24`)

Companion formalization closing the remaining mathematical and quantum-circuit results of:
* Francesco Monzani and Enrico Prati,
  "Universality conditions of unified classical and quantum reservoir computing",
  arXiv:2401.15067v3 (2024).

Covers:
1. **Complete positivity & exact Kraus representation of Eq. (11) quantum channels
   (`math.c003`, `circuit.c003`)**:
   - Explicit Kraus operators `K_{a,j} = U · (√λ_a |φ_a⟩⟨j| ⊗ I_R)` (and reverse-order
     `L_{a,j} = (√λ_a |φ_a⟩⟨j| ⊗ I_R) · U`) on arbitrary finite-dimensional bipartite Hilbert
     spaces `α × β` and arbitrary `(1 + n_R)`-qubit registers `Fin 2 × (Fin n_R → Fin 2)`.
   - Proof of `∑ K_m† K_m = I`, trace preservation, complete positivity `(I_d ⊗ T)(X) ≥ 0` for
     every ancilla dimension `d : ℕ` and PSD `X`, and exact equivalence with
     `U (ρ_in(s) ⊗ Tr₁(ρ)) U†` and `ρ_in(s) ⊗ Tr₁(U ρ U†)`.
2. **Infinite-horizon contraction Echo State Property & Fading Memory (`math.c003`,
   full Lemmas 3.2–3.3)**:
   - Existence and uniqueness of bi-infinite solutions `x : ℤ → S` under strict contraction
     `r ∈ [0, 1)` on any complete metric space, causality and time-invariance of the induced
     filter, and fading-memory continuity on compact input histories.
3. **Concrete 2-qubit XXZ/Ising Hamiltonian `U_H^τ = exp(-i τ H)`, ESP, point separation,
   and end-to-end Stone-Weierstrass universality (`math.c003`, `circuit.c003`, `circuit.c004`)**:
   - Concrete entangling 2-qubit Hamiltonian `H(J) = (1/2)(X⊗X + Y⊗Y) + J(Z⊗Z)` and exact
     closed-form matrix exponential `U_H^τ = NormedSpace.exp (-i τ H)`.
   - Strict contraction `|cos τ| < 1` on the reduced reservoir state, quantitative `|cos τ|^{T-1}`
     full-state ESP bound, unique bi-infinite density-matrix echo state `ρ^*_{J,τ}(u)`,
     fading-memory continuity, explicit point separation of `UnitHistory = ℕ → [0, 1]` via the
     single-qubit `Z₂` expectation as `τ ∈ (0, π/2)` varies, spatial-multiplexing algebra closure
     on `2M`-qubit parallel tensor-product registers with single Hermitian observable readouts,
     and end-to-end Stone-Weierstrass uniform universality in `C(UnitHistory, ℝ)`.
4. **Continuous-time spike-train metric space & Liquid State Machine universality
   (`math.c002`, Def. 2.23, Lemma 2.24, Theorem 3.7)**:
   - Exact continuous-time `Δ`-separated spike-train space `SpikeTrain Δ` with `d_ω^c`,
     compactness via homeomorphism with a closed compact subset of `UnitHistory`,
     causal/time-invariant/bounded exponential-decay LSM filters, fading memory, point separation,
     and Theorem 3.7 universality for both polynomial and universal-approximator analog readouts.
5. **Disjoint source errata witness theorems**:
   - Sec. 4.1 (pp. 9–10): CPTP channels (including the 2-qubit Eq. (11) reset channel `S_0`)
     can strictly expand the Hilbert-Schmidt / squared Frobenius norm (`2 > 3/2`), refuting the
     paper's nonexpansivity claim under `‖T‖ = Tr(A† A)` (which holds only for trace norm).
   - Sec. 4.2–4.3 (p. 10): Pure-`Z` Eq. (11) readouts without a constant/identity bias term
     vanish identically at the constant input `u ≡ 1/2` for every unitary `U` and register size,
     violating the constant-functional hypothesis of Theorem 2.15.
   - Sec. 2.3 & Sec. 3.2 (pp. 6, 8): Literal LSM filter `∫ b_i(s) e^{s-t} δ_u ds` is not
     time-invariant for non-constant `b_i`, while constant `b_i` fails point separation; and
     the literal `I^Δ` inequality `u_t + u_s < 2` without `t ≠ s` admits only `u ≡ 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.UnifiedQRC24

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Complete Positivity & Exact Kraus Representation of Eq. (11) Channels -/

/-- Partial trace over the first subsystem `α` of a bipartite matrix on `α × β`. -/
def partialTraceFirst {α β : Type*} [Fintype α]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : α, ρ (a, b₁) (a, b₂)

/-- Kraus-form quantum map `ρ ↦ ∑_m K_m ρ K_m†`. -/
def krausChannel {ι n : Type*} [Fintype ι] [Fintype n]
    (K : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ m : ι, K m * ρ * (K m)ᴴ

/-- Ancilla-extended map `(I_δ ⊗ T)(X)` acting blockwise on `Matrix (δ × n) (δ × n) ℂ`. -/
def tensorIdMap {δ n : Type*} (T : Matrix n n ℂ → Matrix n n ℂ)
    (X : Matrix (δ × n) (δ × n) ℂ) : Matrix (δ × n) (δ × n) ℂ :=
  Matrix.of fun p q => T (Matrix.of fun i j => X (p.1, i) (q.1, j)) p.2 q.2

/-- Complete positivity of a linear superoperator `T`: `(I_d ⊗ T)(X)` is positive semidefinite
for every ancilla dimension `d : ℕ` and every PSD bipartite matrix `X`. -/
def IsCompletelyPositive {n : Type*} [Fintype n]
    (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (d : ℕ) (X : Matrix (Fin d × n) (Fin d × n) ℂ),
    X.PosSemidef → (tensorIdMap T X).PosSemidef

/-- Density matrix predicate: positive semidefinite with unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- Ensemble density matrix `∑_a λ_a |φ_a⟩⟨φ_a|` on `α`. -/
def ensembleState {α γ : Type*} [Fintype γ]
    (lam : γ → ℝ) (φ : γ → α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun x y => ∑ a : γ, (lam a : ℂ) * φ a x * star (φ a y)

/-- Explicit Kraus operator `K^{reset}_{a, j} = √λ_a · (|φ_a⟩⟨j| ⊗ I_β)` for resetting
subsystem `α` into the ensemble `∑_a λ_a |φ_a⟩⟨φ_a|` while preserving `β`. -/
noncomputable def resetKraus {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (lam : γ → ℝ) (φ : γ → α → ℂ) (m : γ × α) : Matrix (α × β) (α × β) ℂ :=
  (Real.sqrt (lam m.1) : ℂ) •
    kronMat (Matrix.of fun x y => if y = m.2 then φ m.1 x else 0) (1 : Matrix β β ℂ)

/-- Single-qubit Eq. (11) input density matrix `ρ_in(s) = (I + (1 - 2s) Z) / 2 = diag(1 - s, s)`. -/
def eq11InputState (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 - (s : ℂ)), 0; 0, (s : ℂ)]

/-- Eq. (11) reset-then-unitary channel `T_s(ρ) = U (ρ_in(s) ⊗ Tr₁(ρ)) U†` on `Fin 2 × β`. -/
def eq11ResetUnitaryChannel {β : Type*} [Fintype β]
    (U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (s : ℝ)
    (ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  U * kronMat (eq11InputState s) (partialTraceFirst ρ) * Uᴴ

/-- Literal Eq. (11) unitary-then-reset channel `S_s(U ρ U†) = ρ_in(s) ⊗ Tr₁(U ρ U†)`. -/
def eq11LiteralChannel {β : Type*} [Fintype β]
    (U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (s : ℝ)
    (ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  kronMat (eq11InputState s) (partialTraceFirst (U * ρ * Uᴴ))

/-- Explicit Kraus operators `K_{a, j}(s) = U · (√λ_a(s) |a⟩⟨j| ⊗ I_β)` for
`eq11ResetUnitaryChannel U s`. -/
noncomputable def eq11Kraus {β : Type*} [DecidableEq β] [Fintype β]
    (U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (s : ℝ)
    (m : Fin 2 × Fin 2) : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  U * resetKraus (fun a : Fin 2 => if a = 0 then 1 - s else s)
    (fun a x => if x = a then 1 else 0) m

/-- Explicit Kraus operators `L_{a, j}(s) = (√λ_a(s) |a⟩⟨j| ⊗ I_β) · U` for
`eq11LiteralChannel U s`. -/
noncomputable def eq11LiteralKraus {β : Type*} [DecidableEq β] [Fintype β]
    (U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (s : ℝ)
    (m : Fin 2 × Fin 2) : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  resetKraus (fun a : Fin 2 => if a = 0 then 1 - s else s)
    (fun a x => if x = a then 1 else 0) m * U

private lemma posSemidef_sum {ι n : Type*} {s : Finset ι} {f : ι → Matrix n n ℂ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma kronMat_conjTranspose {α β : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext p q
  simp [kronMat, Matrix.conjTranspose_apply]

private lemma tensorIdMap_krausChannel {δ ι n : Type*}
    [Fintype δ] [DecidableEq δ] [Fintype ι] [Fintype n]
    (K : ι → Matrix n n ℂ) (X : Matrix (δ × n) (δ × n) ℂ) :
    tensorIdMap (krausChannel K) X =
      ∑ m : ι, kronMat (1 : Matrix δ δ ℂ) (K m) * X *
        (kronMat (1 : Matrix δ δ ℂ) (K m))ᴴ := by
  ext p q
  rcases p with ⟨d₁, i⟩
  rcases q with ⟨d₂, j⟩
  simp only [tensorIdMap, krausChannel, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    kronMat, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hL :
      ∀ (e₂ : δ) (r : n),
        (∑ e₁ : δ, ∑ k : n,
          (if d₁ = e₁ then (1 : ℂ) else 0) * K m i k * X (e₁, k) (e₂, r)) =
        ∑ k : n, K m i k * X (d₁, k) (e₂, r) := by
    intro e₂ r
    rw [Finset.sum_eq_single d₁]
    · simp
    · intro e₁ _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ d₁) h
  simp_rw [hL]
  rw [Finset.sum_eq_single d₂]
  · simp [Matrix.conjTranspose_apply]
  · intro e₂ _ hne
    simp [Matrix.conjTranspose_apply, hne.symm]
  · intro h; exact absurd (Finset.mem_univ d₂) h

private lemma krausChannel_isCompletelyPositive_any {δ ι n : Type*}
    [Fintype δ] [DecidableEq δ] [Fintype ι] [Fintype n]
    (K : ι → Matrix n n ℂ) (X : Matrix (δ × n) (δ × n) ℂ) (hX : X.PosSemidef) :
    (tensorIdMap (krausChannel K) X).PosSemidef := by
  rw [tensorIdMap_krausChannel]
  refine posSemidef_sum fun m _ => ?_
  exact hX.mul_mul_conjTranspose_same (kronMat (1 : Matrix δ δ ℂ) (K m))

private lemma krausChannel_isCompletelyPositive {ι n : Type*}
    [Fintype ι] [Fintype n] (K : ι → Matrix n n ℂ) :
    IsCompletelyPositive (krausChannel K) := by
  intro d X hX
  exact krausChannel_isCompletelyPositive_any K X hX

private lemma krausChannel_posSemidef {ι n : Type*} [Fintype ι] [Fintype n]
    (K : ι → Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (krausChannel K ρ).PosSemidef := by
  refine posSemidef_sum fun m _ => ?_
  exact hρ.mul_mul_conjTranspose_same (K m)

private lemma krausChannel_trace {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (hTP : ∑ m : ι, (K m)ᴴ * K m = 1) (ρ : Matrix n n ℂ) :
    Matrix.trace (krausChannel K ρ) = Matrix.trace ρ := by
  calc
    Matrix.trace (krausChannel K ρ)
        = ∑ m : ι, Matrix.trace (K m * ρ * (K m)ᴴ) := by
            simp [krausChannel]
    _ = ∑ m : ι, Matrix.trace ((K m)ᴴ * K m * ρ) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Matrix.trace ((∑ m : ι, (K m)ᴴ * K m) * ρ) := by
            simp [Finset.sum_mul]
    _ = Matrix.trace ρ := by
            rw [hTP, one_mul]

private lemma resetKraus_action {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    (lam : γ → ℝ) (hlam : ∀ a, 0 ≤ lam a) (φ : γ → α → ℂ)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    krausChannel (resetKraus (β := β) lam φ) ρ =
      kronMat (ensembleState lam φ) (partialTraceFirst ρ) := by
  ext p q
  rcases p with ⟨x, b⟩
  rcases q with ⟨x', b'⟩
  simp only [krausChannel, resetKraus, kronMat, ensembleState, partialTraceFirst,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have hterm :
      ∀ (a : γ) (j : α),
        (∑ y' : α, ∑ c' : β,
          (∑ y : α, ∑ c : β,
            ((Real.sqrt (lam a) : ℂ) * ((if y = j then φ a x else 0) * (if b = c then 1 else 0))) *
              ρ (y, c) (y', c')) *
            (star (Real.sqrt (lam a) : ℂ) *
              star ((if y' = j then φ a x' else 0) * (if b' = c' then 1 else 0)))) =
        (lam a : ℂ) * φ a x * star (φ a x') * ρ (j, b) (j, b') := by
    intro a j
    have hinner :
        ∀ (y' : α) (c' : β),
          (∑ y : α, ∑ c : β,
            ((Real.sqrt (lam a) : ℂ) * ((if y = j then φ a x else 0) * (if b = c then 1 else 0))) *
              ρ (y, c) (y', c')) =
          (Real.sqrt (lam a) : ℂ) * φ a x * ρ (j, b) (y', c') := by
      intro y' c'
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb
          simp [hcb.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro y _ hyj
        simp [hyj]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single b']
      · have hsq : (Real.sqrt (lam a) : ℂ) * star (Real.sqrt (lam a) : ℂ) = (lam a : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
          exact_mod_cast Real.mul_self_sqrt (hlam a)
        simp only [↓reduceIte, mul_one]
        calc
          (Real.sqrt (lam a) : ℂ) * φ a x * ρ (j, b) (j, b') *
              (star (Real.sqrt (lam a) : ℂ) * star (φ a x'))
              = ((Real.sqrt (lam a) : ℂ) * star (Real.sqrt (lam a) : ℂ)) *
                  φ a x * star (φ a x') * ρ (j, b) (j, b') := by ring
          _ = (lam a : ℂ) * φ a x * star (φ a x') * ρ (j, b) (j, b') := by rw [hsq]
      · intro c' _ hc'
        simp [hc'.symm]
      · intro h; exact absurd (Finset.mem_univ b') h
    · intro y' _ hy'
      simp [hy']
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hterm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma resetKraus_tp {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    (lam : γ → ℝ) (hlam : ∀ a, 0 ≤ lam a) (hsum : ∑ a : γ, lam a = 1)
    (φ : γ → α → ℂ) (hφ : ∀ a, ∑ x : α, star (φ a x) * φ a x = 1) :
    ∑ m : γ × α, (resetKraus (β := β) lam φ m)ᴴ * resetKraus (β := β) lam φ m = 1 := by
  ext p q
  rcases p with ⟨y, c⟩
  rcases q with ⟨y', c'⟩
  simp only [resetKraus, kronMat, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  have hterm :
      ∀ (a : γ) (j : α),
        (∑ x : α, ∑ b : β,
          (star (Real.sqrt (lam a) : ℂ) *
            star ((if y = j then φ a x else 0) * (if b = c then 1 else 0))) *
          ((Real.sqrt (lam a) : ℂ) *
            ((if y' = j then φ a x else 0) * (if b = c' then 1 else 0)))) =
        if y = j ∧ y' = j ∧ c = c' then (lam a : ℂ) else 0 := by
    intro a j
    by_cases hy : y = j
    · by_cases hy' : y' = j
      · by_cases hc : c = c'
        · subst hc
          have hsq : star (Real.sqrt (lam a) : ℂ) * (Real.sqrt (lam a) : ℂ) = (lam a : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
            exact_mod_cast Real.mul_self_sqrt (hlam a)
          have hinner :
              ∀ x : α,
                (∑ b : β,
                  (star (Real.sqrt (lam a) : ℂ) *
                    star ((if y = j then φ a x else 0) * (if b = c then 1 else 0))) *
                  ((Real.sqrt (lam a) : ℂ) *
                    ((if y' = j then φ a x else 0) * (if b = c then 1 else 0)))) =
                (lam a : ℂ) * (star (φ a x) * φ a x) := by
            intro x
            rw [Finset.sum_eq_single c]
            · simp only [hy, hy', ↓reduceIte, mul_one]
              calc
                star (Real.sqrt (lam a) : ℂ) * star (φ a x) * ((Real.sqrt (lam a) : ℂ) * φ a x)
                    = (star (Real.sqrt (lam a) : ℂ) * (Real.sqrt (lam a) : ℂ)) *
                        (star (φ a x) * φ a x) := by ring
                _ = (lam a : ℂ) * (star (φ a x) * φ a x) := by rw [hsq]
            · intro b _ hbc
              simp [hbc]
            · intro h; exact absurd (Finset.mem_univ c) h
          simp_rw [hinner]
          rw [← Finset.mul_sum, hφ a, mul_one]
          simp [hy, hy']
        · simp only [hy, hy', hc, and_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hbc : b = c
          · subst hbc
            simp [hc]
          · simp [hbc]
      · simp only [hy, hy', false_and, and_false, ↓reduceIte]
        simp
    · simp only [hy, false_and, ↓reduceIte]
      simp
  simp_rw [hterm]
  by_cases hpq : (y, c) = (y', c')
  · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
    simp only [ite_true]
    trans ∑ a : γ, (lam a : ℂ)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hjy
        simp [hjy.symm]
      · intro h; exact absurd (Finset.mem_univ y) h
    · exact_mod_cast hsum
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpq)]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨rfl, hy', rfl⟩
    exact absurd (by rw [hy']) hpq

private lemma eq11InputState_eq_ensemble (s : ℝ) :
    eq11InputState s =
      ensembleState (fun a : Fin 2 => if a = 0 then 1 - s else s)
        (fun a x => if x = a then 1 else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eq11InputState, ensembleState]

private lemma eq11_cptp_kraus_general {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    (U : Matrix (α × β) (α × β) ℂ) (hU : Uᴴ * U = 1)
    (lam : γ → ℝ) (hlam : ∀ a, 0 ≤ lam a) (hsum : ∑ a : γ, lam a = 1)
    (φ : γ → α → ℂ) (hφ : ∀ a, ∑ x : α, star (φ a x) * φ a x = 1) :
    let K : γ × α → Matrix (α × β) (α × β) ℂ := fun m => U * resetKraus lam φ m
    let T : Matrix (α × β) (α × β) ℂ → Matrix (α × β) (α × β) ℂ :=
      fun ρ => U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ
    (∀ ρ, krausChannel K ρ = T ρ) ∧
    (∑ m : γ × α, (K m)ᴴ * K m = 1) ∧
    (∀ ρ, Matrix.trace (T ρ) = Matrix.trace ρ) ∧
    IsCompletelyPositive T ∧
    (∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (T ρ)) := by
  dsimp only
  have heq : ∀ ρ, krausChannel (fun m => U * resetKraus (β := β) lam φ m) ρ =
      U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ := by
    intro ρ
    calc
      krausChannel (fun m => U * resetKraus (β := β) lam φ m) ρ
          = ∑ m : γ × α, U * (resetKraus (β := β) lam φ m * ρ *
              (resetKraus (β := β) lam φ m)ᴴ) * Uᴴ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
      _ = U * (krausChannel (resetKraus (β := β) lam φ) ρ) * Uᴴ := by
              simp only [krausChannel, Finset.mul_sum, Finset.sum_mul]
      _ = U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ := by
              rw [resetKraus_action lam hlam φ ρ]
  have htp : ∑ m : γ × α,
      (U * resetKraus (β := β) lam φ m)ᴴ * (U * resetKraus (β := β) lam φ m) = 1 := by
    calc
      ∑ m : γ × α, (U * resetKraus (β := β) lam φ m)ᴴ * (U * resetKraus (β := β) lam φ m)
          = ∑ m : γ × α, (resetKraus (β := β) lam φ m)ᴴ * (Uᴴ * U) *
              resetKraus (β := β) lam φ m := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
      _ = ∑ m : γ × α, (resetKraus (β := β) lam φ m)ᴴ * resetKraus (β := β) lam φ m := by
              simp [hU]
      _ = 1 := resetKraus_tp lam hlam hsum φ hφ
  have htr : ∀ ρ, Matrix.trace (U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ) =
      Matrix.trace ρ := fun ρ => by
    rw [← heq ρ]
    exact krausChannel_trace _ htp ρ
  have hcp : IsCompletelyPositive
      (fun ρ => U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ) := by
    have hfun : (fun ρ => U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ) =
        krausChannel (fun m => U * resetKraus (β := β) lam φ m) := by
      funext ρ; exact (heq ρ).symm
    rw [hfun]
    exact krausChannel_isCompletelyPositive _
  refine ⟨heq, htp, htr, hcp, fun ρ hρ => ⟨?_, (htr ρ).trans hρ.2⟩⟩
  rw [← heq ρ]
  exact krausChannel_posSemidef _ hρ.1

/-- **Theorem 1 (`math.c003`, `circuit.c003`) — Complete Positivity & Exact Kraus
Representation of Eq. (11) Quantum Channels**:
(i) For ANY finite-dimensional bipartite space `α × β`, any unitary `U : Matrix (α × β) (α × β) ℂ`
    (`Uᴴ * U = 1`), and any normalized ensemble `ρ_in = ∑_a λ_a |φ_a⟩⟨φ_a|` (`λ_a ≥ 0`, `∑ λ_a = 1`,
    `‖φ_a‖₂ = 1`), the reset-plus-unitary channel `T(ρ) = U (ρ_in ⊗ Tr₁(ρ)) U†` equals
    `krausChannel (fun m => U * resetKraus lam φ m)`, satisfies `∑ K_m† K_m = 1`, is trace
    preserving, is completely positive (`(I_d ⊗ T)(X) ≥ 0` for EVERY ancilla dimension `d : ℕ`
    and PSD `X`), and maps density matrices to density matrices (Remark 4.2);
(ii) Exact specialization to the Eq. (11) reset-then-unitary channel
     `eq11ResetUnitaryChannel U s ρ = U (ρ_in(s) ⊗ Tr₁(ρ)) U†` on ANY `(1 + n_R)`-qubit /
     bipartite space `Fin 2 × β` for `s ∈ [0, 1]` and unitary `U`, via `eq11Kraus U s`;
(iii) Exact specialization to the literal Eq. (11) ordering
      `eq11LiteralChannel U s ρ = ρ_in(s) ⊗ Tr₁(U ρ U†)` via `eq11LiteralKraus U s`. -/
theorem eq11_cptp_kraus_representation :
    (∀ {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
      (U : Matrix (α × β) (α × β) ℂ) (_hU : Uᴴ * U = 1)
      (lam : γ → ℝ) (_hlam : ∀ a, 0 ≤ lam a) (_hsum : ∑ a : γ, lam a = 1)
      (φ : γ → α → ℂ) (_hφ : ∀ a, ∑ x : α, star (φ a x) * φ a x = 1),
      let K : γ × α → Matrix (α × β) (α × β) ℂ := fun m => U * resetKraus lam φ m
      let T : Matrix (α × β) (α × β) ℂ → Matrix (α × β) (α × β) ℂ :=
        fun ρ => U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ
      (∀ ρ, krausChannel K ρ = T ρ) ∧
      (∑ m : γ × α, (K m)ᴴ * K m = 1) ∧
      (∀ ρ, Matrix.trace (T ρ) = Matrix.trace ρ) ∧
      IsCompletelyPositive T ∧
      (∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (T ρ))) ∧
    (∀ {β : Type*} [Fintype β] [DecidableEq β]
      (U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (_hU : Uᴴ * U = 1)
      (s : ℝ) (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1),
      (∀ ρ, krausChannel (eq11Kraus U s) ρ = eq11ResetUnitaryChannel U s ρ) ∧
      (∑ m : Fin 2 × Fin 2, (eq11Kraus U s m)ᴴ * eq11Kraus U s m = 1) ∧
      (∀ ρ, Matrix.trace (eq11ResetUnitaryChannel U s ρ) = Matrix.trace ρ) ∧
      IsCompletelyPositive (eq11ResetUnitaryChannel U s) ∧
      (∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (eq11ResetUnitaryChannel U s ρ))) ∧
    (∀ {β : Type*} [Fintype β] [DecidableEq β]
      (U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (_hU : Uᴴ * U = 1)
      (s : ℝ) (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1),
      (∀ ρ, krausChannel (eq11LiteralKraus U s) ρ = eq11LiteralChannel U s ρ) ∧
      (∑ m : Fin 2 × Fin 2, (eq11LiteralKraus U s m)ᴴ * eq11LiteralKraus U s m = 1) ∧
      (∀ ρ, Matrix.trace (eq11LiteralChannel U s ρ) = Matrix.trace ρ) ∧
      IsCompletelyPositive (eq11LiteralChannel U s) ∧
      (∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (eq11LiteralChannel U s ρ))) := by
  refine ⟨fun U hU lam hlam hsum φ hφ => eq11_cptp_kraus_general U hU lam hlam hsum φ hφ, ?_, ?_⟩
  · intro β _ _ U hU s hs0 hs1
    let lam : Fin 2 → ℝ := fun a => if a = 0 then 1 - s else s
    let φ : Fin 2 → Fin 2 → ℂ := fun a x => if x = a then 1 else 0
    have hlam : ∀ a, 0 ≤ lam a := fun a => by fin_cases a <;> simp [lam] <;> linarith
    have hsum : ∑ a : Fin 2, lam a = 1 := by simp [lam, Fin.sum_univ_two]
    have hφ : ∀ a : Fin 2, ∑ x : Fin 2, star (φ a x) * φ a x = 1 := fun a => by
      fin_cases a <;> simp [φ]
    have hspec := eq11_cptp_kraus_general U hU lam hlam hsum φ hφ
    have hch : (fun ρ => U * kronMat (ensembleState lam φ) (partialTraceFirst ρ) * Uᴴ) =
        eq11ResetUnitaryChannel U s := by
      funext ρ
      simp only [eq11ResetUnitaryChannel, eq11InputState_eq_ensemble, lam, φ]
    have hK : (fun m => U * resetKraus (β := β) lam φ m) = eq11Kraus U s := rfl
    refine ⟨fun ρ => ?_, ?_, fun ρ => ?_, ?_, fun ρ hρ => ?_⟩
    · rw [← hK, ← congrFun hch ρ]; exact hspec.1 ρ
    · rw [← hK]; exact hspec.2.1
    · rw [← congrFun hch ρ]; exact hspec.2.2.1 ρ
    · rw [← hch]; exact hspec.2.2.2.1
    · rw [← congrFun hch ρ]; exact hspec.2.2.2.2 ρ hρ
  · intro β _ _ U hU s hs0 hs1
    let lam : Fin 2 → ℝ := fun a => if a = 0 then 1 - s else s
    let φ : Fin 2 → Fin 2 → ℂ := fun a x => if x = a then 1 else 0
    have hlam : ∀ a, 0 ≤ lam a := fun a => by fin_cases a <;> simp [lam] <;> linarith
    have hsum : ∑ a : Fin 2, lam a = 1 := by simp [lam, Fin.sum_univ_two]
    have hφ : ∀ a : Fin 2, ∑ x : Fin 2, star (φ a x) * φ a x = 1 := fun a => by
      fin_cases a <;> simp [φ]
    have heq : ∀ ρ, krausChannel (eq11LiteralKraus U s) ρ = eq11LiteralChannel U s ρ := by
      intro ρ
      calc
        krausChannel (eq11LiteralKraus U s) ρ
            = krausChannel (resetKraus (β := β) lam φ) (U * ρ * Uᴴ) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                simp only [eq11LiteralKraus, lam, φ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = kronMat (ensembleState lam φ) (partialTraceFirst (U * ρ * Uᴴ)) :=
                resetKraus_action lam hlam φ (U * ρ * Uᴴ)
        _ = eq11LiteralChannel U s ρ := by
                simp only [eq11LiteralChannel, eq11InputState_eq_ensemble, lam, φ]
    have htp : ∑ m : Fin 2 × Fin 2, (eq11LiteralKraus U s m)ᴴ * eq11LiteralKraus U s m = 1 := by
      calc
        ∑ m : Fin 2 × Fin 2, (eq11LiteralKraus U s m)ᴴ * eq11LiteralKraus U s m
            = Uᴴ * (∑ m : Fin 2 × Fin 2,
                (resetKraus (β := β) lam φ m)ᴴ * resetKraus (β := β) lam φ m) * U := by
                simp only [eq11LiteralKraus, lam, φ, Matrix.conjTranspose_mul,
                  Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
        _ = Uᴴ * 1 * U := by rw [resetKraus_tp lam hlam hsum φ hφ]
        _ = 1 := by simpa using hU
    have htr : ∀ ρ, Matrix.trace (eq11LiteralChannel U s ρ) = Matrix.trace ρ := fun ρ => by
      rw [← heq ρ]
      exact krausChannel_trace _ htp ρ
    have hcp : IsCompletelyPositive (eq11LiteralChannel U s) := by
      have hfun : eq11LiteralChannel U s = krausChannel (eq11LiteralKraus U s) := by
        funext ρ; exact (heq ρ).symm
      rw [hfun]
      exact krausChannel_isCompletelyPositive _
    refine ⟨heq, htp, htr, hcp, fun ρ hρ => ⟨?_, (htr ρ).trans hρ.2⟩⟩
    rw [← heq ρ]
    exact krausChannel_posSemidef _ hρ.1

/-! ## Section 2: Infinite-Horizon Contraction ESP & Fading Memory (Full Lemmas 3.2–3.3) -/

private def windowAt {U : Type*} (u : ℤ → U) (t : ℤ) (n : ℕ) : Fin n → U :=
  fun k => u (t - (n : ℤ) + 1 + (k : ℤ))

private lemma runReservoir_windowAt_succ {S U : Type*}
    (F : S → U → S) (x₀ : S) (u : ℤ → U) (t : ℤ) (n : ℕ) :
    runReservoir (n + 1) F x₀ (windowAt u t (n + 1)) =
      F (runReservoir n F x₀ (windowAt u (t - 1) n)) (u t) := by
  simp only [runReservoir]
  have h1 : (fun k : Fin n => windowAt u t (n + 1) k.castSucc) = windowAt u (t - 1) n := by
    funext k
    simp only [windowAt, Fin.val_castSucc]
    congr 1
    omega
  have h2 : windowAt u t (n + 1) (Fin.last n) = u t := by
    simp only [windowAt, Fin.val_last]
    congr 1
    omega
  rw [h1, h2]

private lemma runReservoir_windowAt_shift {S U : Type*}
    (F : S → U → S) (x₀ : S) (u : ℤ → U) (t : ℤ) (n : ℕ) :
    runReservoir (n + 1) F x₀ (windowAt u t (n + 1)) =
      runReservoir n F (F x₀ (u (t - (n : ℤ)))) (windowAt u t n) := by
  induction n generalizing t with
  | zero =>
    simp only [runReservoir, windowAt, Fin.val_last, Nat.cast_zero, sub_zero]
    congr 1
    norm_num
  | succ n ih =>
    rw [runReservoir_windowAt_succ, ih (t - 1)]
    have hshift : t - 1 - (n : ℤ) = t - ((n + 1 : ℕ) : ℤ) := by omega
    rw [hshift, ← runReservoir_windowAt_succ F (F x₀ (u (t - ((n + 1 : ℕ) : ℤ)))) u t n]

private lemma orbit_eq_runReservoir_windowAt {S U : Type*}
    (F : S → U → S) (u : ℤ → U) (y : ℤ → S)
    (hy : ∀ t : ℤ, y (t + 1) = F (y t) (u (t + 1))) (t : ℤ) (n : ℕ) :
    y t = runReservoir n F (y (t - (n : ℤ))) (windowAt u t n) := by
  induction n generalizing t with
  | zero => simp [runReservoir]
  | succ n ih =>
    rw [runReservoir_windowAt_succ]
    have ht : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht, hy (t - 1)]
    have hidx : t - 1 - (n : ℤ) = t - ((n + 1 : ℕ) : ℤ) := by omega
    rw [← hidx, ← ih (t - 1), ← ht]

private lemma runReservoir_windowAt_shiftOrbit {S U : Type*}
    (F : S → U → S) (x₀ : S) (u : ℤ → U) (τ t : ℤ) (n : ℕ) :
    runReservoir n F x₀ (windowAt (shiftOrbit τ u) t n) =
      runReservoir n F x₀ (windowAt u (t - τ) n) := by
  congr 1
  funext k
  simp only [windowAt, shiftOrbit]
  congr 1
  omega

/-- **Theorem 2 (`math.c003`) — Full Infinite-Horizon Echo State Property & Fading Memory
(Lemmas 3.2 & 3.3)**:
For any complete metric space `S`, contraction factor `r ∈ [0, 1)`, and uniformly `r`-contractive
reservoir map `F : S → U → S`:
(i) **Infinite-horizon existence & uniqueness (Definition 3.1 ESP)**: for every bi-infinite input
    orbit `u : ℤ → U` such that `dist (F x₀ (u t)) x₀ ≤ B` for some `x₀, B`, there exists a
    UNIQUE bounded bi-infinite solution `x : ℤ → S` of `x (t + 1) = F (x t) (u (t + 1))`;
(ii) **Induced causal time-invariant filter (Lemma 3.2)**: on any bounded nonempty complete
     state space `S`, the unique solution defines a causal, time-invariant filter
     `E : (ℤ → U) → (ℤ → S)` solving `E u (t + 1) = F (E u t) (u (t + 1))`;
(iii) **Fading-memory continuity (Lemma 3.3)**: when `U = K` is a bounded metric space and `F`
      is also `L`-Lipschitz in input, the induced past-history map `h : (ℕ → K) → S`
      (`h v = E (fun t => if t ≤ 0 then v (-t).toNat else v 0) 0`) is continuous in the product
      topology (and therefore continuous with respect to every fading metric `d_ω` by Lemma 2.19). -/
private lemma infinite_horizon_esp_exists {S U : Type*} [MetricSpace S] [CompleteSpace S]
    (F : S → U → S) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hF : ∀ x y u, dist (F x u) (F y u) ≤ r * dist x y)
    (u : ℤ → U) (x₀ : S) (B : ℝ) (hB : 0 ≤ B)
    (hBx : ∀ t : ℤ, dist (F x₀ (u t)) x₀ ≤ B) :
    ∃ x : ℤ → S,
      (∃ C : ℝ, ∀ t : ℤ, dist (x t) x₀ ≤ C) ∧
      (∀ t : ℤ, x (t + 1) = F (x t) (u (t + 1))) ∧
      (∀ y : ℤ → S, (∃ C : ℝ, ∀ t : ℤ, dist (y t) x₀ ≤ C) →
        (∀ t : ℤ, y (t + 1) = F (y t) (u (t + 1))) → y = x) := by
  have hstep : ∀ (t : ℤ) (n : ℕ),
      dist (runReservoir n F x₀ (windowAt u t n))
        (runReservoir (n + 1) F x₀ (windowAt u t (n + 1))) ≤ B * r ^ n := by
    intro t n
    rw [dist_comm, runReservoir_windowAt_shift]
    calc
      dist (runReservoir n F (F x₀ (u (t - (n : ℤ)))) (windowAt u t n))
          (runReservoir n F x₀ (windowAt u t n))
          ≤ r ^ n * dist (F x₀ (u (t - (n : ℤ)))) x₀ :=
            lemma3_3_contraction_vs_nonexpansive_cptp.{_, _, 0, 0}.1 F r hr0 hF n _ _ _
      _ ≤ r ^ n * B := mul_le_mul_of_nonneg_left (hBx _) (pow_nonneg hr0 n)
      _ = B * r ^ n := mul_comm _ _
  have hcauchy : ∀ t : ℤ,
      CauchySeq (fun n : ℕ => runReservoir n F x₀ (windowAt u t n)) := by
    intro t
    exact cauchySeq_of_le_geometric r B hr1 (hstep t)
  have hlim_ex : ∀ t : ℤ,
      ∃ z : S, Filter.Tendsto (fun n : ℕ => runReservoir n F x₀ (windowAt u t n))
        Filter.atTop (nhds z) := fun t => cauchySeq_tendsto_of_complete (hcauchy t)
  choose x hx using hlim_ex
  have hdist_approx : ∀ (t : ℤ) (n : ℕ),
      dist (runReservoir n F x₀ (windowAt u t n)) x₀ ≤ B / (1 - r) := by
    intro t n
    have hgeom : dist (runReservoir 0 F x₀ (windowAt u t 0))
        (runReservoir n F x₀ (windowAt u t n)) ≤ B * (1 - r ^ n) / (1 - r) :=
      dist_le_range_sum_dist (fun k => runReservoir k F x₀ (windowAt u t k)) n |>.trans <| by
        have hsum_le : ∑ k ∈ Finset.range n,
            dist (runReservoir k F x₀ (windowAt u t k))
              (runReservoir (k + 1) F x₀ (windowAt u t (k + 1))) ≤
            ∑ k ∈ Finset.range n, B * r ^ k :=
          Finset.sum_le_sum fun k _ => hstep t k
        rw [← Finset.mul_sum, geom_sum_eq hr1.ne] at hsum_le
        have hneg : B * ((r ^ n - 1) / (r - 1)) = B * (1 - r ^ n) / (1 - r) := by
          have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
          have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
          field_simp [hne, hne']
          ring
        simpa [hneg] using hsum_le
    have hle : B * (1 - r ^ n) / (1 - r) ≤ B / (1 - r) := by
      have hpos : 0 < 1 - r := sub_pos.mpr hr1
      have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
      have : B * (1 - r ^ n) ≤ B := by nlinarith
      exact div_le_div_of_nonneg_right this hpos.le
    rw [dist_comm] at hgeom
    simpa [runReservoir] using hgeom.trans hle
  have hxbdd : ∀ t : ℤ, dist (x t) x₀ ≤ B / (1 - r) := by
    intro t
    have htend : Filter.Tendsto (fun n : ℕ => dist (runReservoir n F x₀ (windowAt u t n)) x₀)
        Filter.atTop (nhds (dist (x t) x₀)) := (hx t).dist tendsto_const_nhds
    exact le_of_tendsto htend (Filter.Eventually.of_forall (hdist_approx t))
  have hsol : ∀ t : ℤ, x (t + 1) = F (x t) (u (t + 1)) := by
    intro t
    have hFcont : Continuous (fun z : S => F z (u (t + 1))) := by
      rw [Metric.continuous_iff]
      intro z ε hε
      refine ⟨ε / (r + 1), by positivity, fun w hw => ?_⟩
      calc
        dist (F w (u (t + 1))) (F z (u (t + 1))) ≤ r * dist w z := hF w z _
        _ ≤ (r + 1) * dist w z := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (r + 1) * (ε / (r + 1)) := mul_lt_mul_of_pos_left hw (by positivity)
        _ = ε := by field_simp [show r + 1 ≠ 0 by linarith]
    have h1 : Filter.Tendsto (fun n : ℕ => runReservoir (n + 1) F x₀ (windowAt u (t + 1) (n + 1)))
        Filter.atTop (nhds (x (t + 1))) :=
      (hx (t + 1)).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n : ℕ => F (runReservoir n F x₀ (windowAt u t n)) (u (t + 1)))
        Filter.atTop (nhds (F (x t) (u (t + 1)))) :=
      (hFcont.tendsto (x t)).comp (hx t)
    have heq_seq : (fun n : ℕ => runReservoir (n + 1) F x₀ (windowAt u (t + 1) (n + 1))) =
        (fun n : ℕ => F (runReservoir n F x₀ (windowAt u t n)) (u (t + 1))) := by
      funext n
      rw [runReservoir_windowAt_succ, add_sub_cancel_right]
    rw [heq_seq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨x, ⟨B / (1 - r), hxbdd⟩, hsol, ?_⟩
  intro y ⟨Cy, hCy⟩ hy
  funext t
  have hzero : dist (y t) (x t) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    have hbound : ∀ n : ℕ, dist (y t) (x t) ≤ r ^ n * (Cy + B / (1 - r)) := by
      intro n
      rw [orbit_eq_runReservoir_windowAt F u y hy t n,
        orbit_eq_runReservoir_windowAt F u x hsol t n]
      calc
        dist (runReservoir n F (y (t - (n : ℤ))) (windowAt u t n))
            (runReservoir n F (x (t - (n : ℤ))) (windowAt u t n))
            ≤ r ^ n * dist (y (t - (n : ℤ))) (x (t - (n : ℤ))) :=
              lemma3_3_contraction_vs_nonexpansive_cptp.{_, _, 0, 0}.1 F r hr0 hF n _ _ _
        _ ≤ r ^ n * (dist (y (t - (n : ℤ))) x₀ + dist x₀ (x (t - (n : ℤ)))) :=
            mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (pow_nonneg hr0 n)
        _ ≤ r ^ n * (Cy + B / (1 - r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 n)
            rw [dist_comm x₀]
            linarith [hCy (t - (n : ℤ)), hxbdd (t - (n : ℤ))]
    have htend : Filter.Tendsto (fun n : ℕ => r ^ n * (Cy + B / (1 - r)))
        Filter.atTop (nhds (0 * (Cy + B / (1 - r)))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul tendsto_const_nhds
    rw [zero_mul] at htend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  exact dist_eq_zero.mp hzero

theorem lemma3_2_lemma3_3_infinite_horizon_esp_and_fading_memory :
    (∀ {S U : Type*} [MetricSpace S] [CompleteSpace S]
      (F : S → U → S) (r : ℝ), 0 ≤ r → r < 1 →
      (∀ x y u, dist (F x u) (F y u) ≤ r * dist x y) →
      ∀ (u : ℤ → U) (x₀ : S) (B : ℝ), 0 ≤ B → (∀ t : ℤ, dist (F x₀ (u t)) x₀ ≤ B) →
        ∃ x : ℤ → S,
          (∃ C : ℝ, ∀ t : ℤ, dist (x t) x₀ ≤ C) ∧
          (∀ t : ℤ, x (t + 1) = F (x t) (u (t + 1))) ∧
          (∀ y : ℤ → S, (∃ C : ℝ, ∀ t : ℤ, dist (y t) x₀ ≤ C) →
            (∀ t : ℤ, y (t + 1) = F (y t) (u (t + 1))) → y = x)) ∧
    (∀ {S U : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]
      (F : S → U → S) (r M : ℝ), 0 ≤ r → r < 1 → 0 ≤ M →
      (∀ x y : S, dist x y ≤ M) →
      (∀ x y u, dist (F x u) (F y u) ≤ r * dist x y) →
        ∃ E : (ℤ → U) → (ℤ → S),
          IsCausalFilter E ∧
          IsTimeInvariantFilter E ∧
          (∀ u t, E u (t + 1) = F (E u t) (u (t + 1))) ∧
          (∀ u (y : ℤ → S), (∀ t, y (t + 1) = F (y t) (u (t + 1))) → y = E u) ∧
          (∀ [MetricSpace U] (D L : ℝ), 0 ≤ D → 0 ≤ L →
            (∀ a b : U, dist a b ≤ D) →
            (∀ x a b, dist (F x a) (F x b) ≤ L * dist a b) →
            Continuous fun (v : ℕ → U) =>
              E (fun t => if t ≤ 0 then v (-t).toNat else v 0) 0)) := by
  refine ⟨fun F r hr0 hr1 hF u x₀ B hB hBx =>
    infinite_horizon_esp_exists F r hr0 hr1 hF u x₀ B hB hBx, ?_⟩
  intro S U _ _ hne F r M hr0 hr1 hM hdiam hF
  obtain ⟨x₀⟩ := hne
  have hex_u : ∀ u : ℤ → U, ∃ x : ℤ → S,
      (∀ t : ℤ, x (t + 1) = F (x t) (u (t + 1))) ∧
      (∀ y : ℤ → S, (∀ t : ℤ, y (t + 1) = F (y t) (u (t + 1))) → y = x) := by
    intro u
    rcases infinite_horizon_esp_exists F r hr0 hr1 hF u x₀ M hM (fun t => hdiam _ _) with
      ⟨x, _, hsol, huniq⟩
    exact ⟨x, hsol, fun y hy => huniq y ⟨M, fun t => hdiam _ _⟩ hy⟩
  choose E hEsol hEuniq using hex_u
  have hEcausal : IsCausalFilter E := by
    intro u v τ huv
    have hzero : dist (E u τ) (E v τ) = 0 := by
      refine le_antisymm ?_ dist_nonneg
      have hbound : ∀ n : ℕ, dist (E u τ) (E v τ) ≤ r ^ n * M := by
        intro n
        rw [orbit_eq_runReservoir_windowAt F u (E u) (hEsol u) τ n,
          orbit_eq_runReservoir_windowAt F v (E v) (hEsol v) τ n]
        have hwin : windowAt u τ n = windowAt v τ n := by
          funext k
          exact huv _ (by omega)
        rw [hwin]
        exact (lemma3_3_contraction_vs_nonexpansive_cptp.{_, _, 0, 0}.1 F r hr0 hF n _ _ _).trans
          (mul_le_mul_of_nonneg_left (hdiam _ _) (pow_nonneg hr0 n))
      have htend : Filter.Tendsto (fun n : ℕ => r ^ n * M) Filter.atTop (nhds (0 * M)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul tendsto_const_nhds
      rw [zero_mul] at htend
      exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
    exact dist_eq_zero.mp hzero
  have hEti : IsTimeInvariantFilter E := by
    intro u τ t
    have hshift_sol : ∀ s : ℤ, E u ((s + 1) - τ) = F (E u (s - τ)) (shiftOrbit τ u (s + 1)) := by
      intro s
      have hs : (s + 1) - τ = (s - τ) + 1 := by omega
      rw [hs, hEsol u (s - τ)]
      simp only [shiftOrbit, hs]
    have heq := hEuniq (shiftOrbit τ u) (fun s => E u (s - τ)) hshift_sol
    exact (congrFun heq t).symm
  refine ⟨E, hEcausal, hEti, hEsol, hEuniq, ?_⟩
  intro _ D L hD hL hUdiam hFlip
  let extH : (ℕ → U) → (ℤ → U) := fun v t => if t ≤ 0 then v (-t).toNat else v 0
  rw [continuous_iff_continuousAt]
  intro v₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hN_ex : ∃ N : ℕ, r ^ N * M < ε / 3 := by
    have htend : Filter.Tendsto (fun n : ℕ => r ^ n * M) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul
        (tendsto_const_nhds (x := M))
    rcases (Metric.tendsto_atTop.mp htend) (ε / 3) (by positivity) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 N) hM)] at h
    exact h
  rcases hN_ex with ⟨N, hN⟩
  let δ : ℝ := ε / (3 * (L + 1) * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hopen : IsOpen {v : ℕ → U | ∀ k ∈ Finset.range N, dist (v k) (v₀ k) < δ} := by
    have heq : {v : ℕ → U | ∀ k ∈ Finset.range N, dist (v k) (v₀ k) < δ} =
        ⋂ k ∈ Finset.range N, (fun v : ℕ → U => v k) ⁻¹' Metric.ball (v₀ k) δ := by
      ext v
      simp [Metric.mem_ball]
    rw [heq]
    exact isOpen_biInter_finset fun k _ => Metric.isOpen_ball.preimage (continuous_apply k)
  have hmem : v₀ ∈ {v : ℕ → U | ∀ k ∈ Finset.range N, dist (v k) (v₀ k) < δ} := by
    intro k _
    simpa using hδ
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  intro v hv
  have h1 : dist (E (extH v) 0) (runReservoir N F x₀ (windowAt (extH v) 0 N)) ≤ r ^ N * M := by
    rw [orbit_eq_runReservoir_windowAt F (extH v) (E (extH v)) (hEsol (extH v)) 0 N]
    exact (lemma3_3_contraction_vs_nonexpansive_cptp.{_, _, 0, 0}.1 F r hr0 hF N _ _ _).trans
      (mul_le_mul_of_nonneg_left (hdiam _ _) (pow_nonneg hr0 N))
  have h2 : dist (runReservoir N F x₀ (windowAt (extH v₀) 0 N)) (E (extH v₀) 0) ≤ r ^ N * M := by
    rw [dist_comm, orbit_eq_runReservoir_windowAt F (extH v₀) (E (extH v₀)) (hEsol (extH v₀)) 0 N]
    exact (lemma3_3_contraction_vs_nonexpansive_cptp.{_, _, 0, 0}.1 F r hr0 hF N _ _ _).trans
      (mul_le_mul_of_nonneg_left (hdiam _ _) (pow_nonneg hr0 N))
  have h3 : dist (runReservoir N F x₀ (windowAt (extH v) 0 N))
      (runReservoir N F x₀ (windowAt (extH v₀) 0 N)) < ε / 3 := by
    have hstep3 := lemma3_3_contraction_vs_nonexpansive_cptp.{0, 0, _, _}.2.1 F r L hr0 hL hF hFlip N x₀
      (windowAt (extH v) 0 N) (windowAt (extH v₀) 0 N)
    have hsum_le : ∑ k : Fin N, r ^ (N - 1 - k.1) *
        dist (windowAt (extH v) 0 N k) (windowAt (extH v₀) 0 N k) ≤ (N : ℝ) * δ := by
      have hterm : ∀ k : Fin N, r ^ (N - 1 - k.1) *
          dist (windowAt (extH v) 0 N k) (windowAt (extH v₀) 0 N k) ≤ δ := by
        intro k
        have hle1 : r ^ (N - 1 - k.1) ≤ 1 := pow_le_one₀ hr0 hr1.le
        have hnonpos : (0 : ℤ) - (N : ℤ) + 1 + (k : ℤ) ≤ 0 := by omega
        have hidx : (-((0 : ℤ) - (N : ℤ) + 1 + (k : ℤ))).toNat < N := by omega
        have hdistk : dist (windowAt (extH v) 0 N k) (windowAt (extH v₀) 0 N k) < δ := by
          simp only [windowAt, extH, hnonpos, ↓reduceIte]
          exact hv _ (Finset.mem_range.mpr hidx)
        calc
          r ^ (N - 1 - k.1) * dist (windowAt (extH v) 0 N k) (windowAt (extH v₀) 0 N k)
              ≤ 1 * δ := mul_le_mul hle1 hdistk.le dist_nonneg zero_le_one
          _ = δ := one_mul δ
      calc
        ∑ k : Fin N, r ^ (N - 1 - k.1) *
            dist (windowAt (extH v) 0 N k) (windowAt (extH v₀) 0 N k)
            ≤ ∑ _k : Fin N, δ := Finset.sum_le_sum fun k _ => hterm k
        _ = (N : ℝ) * δ := by simp
    have hLmul : L * ((N : ℝ) * δ) < ε / 3 := by
      have hpos : 0 < 3 * (L + 1) * ((N : ℝ) + 1) := by positivity
      have hprod : L * (N : ℝ) < (L + 1) * ((N : ℝ) + 1) := by nlinarith
      calc
        L * ((N : ℝ) * δ) = (L * (N : ℝ)) * (ε / (3 * (L + 1) * ((N : ℝ) + 1))) := by
          simp only [δ]; ring
        _ < ((L + 1) * ((N : ℝ) + 1)) * (ε / (3 * (L + 1) * ((N : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right hprod (by positivity)
        _ = ε / 3 := by
          have h1' : L + 1 ≠ 0 := by linarith
          have h2' : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1', h2']
    exact lt_of_le_of_lt (hstep3.trans (mul_le_mul_of_nonneg_left hsum_le hL)) hLmul
  have htri1 := dist_triangle (E (extH v) 0) (runReservoir N F x₀ (windowAt (extH v) 0 N))
    (E (extH v₀) 0)
  have htri2 := dist_triangle (runReservoir N F x₀ (windowAt (extH v) 0 N))
    (runReservoir N F x₀ (windowAt (extH v₀) 0 N)) (E (extH v₀) 0)
  change dist (E (extH v) 0) (E (extH v₀) 0) < ε
  linarith

/-! ## Section 3: Concrete 2-Qubit XXZ/Ising Hamiltonian `U_H^τ = exp(-i τ H)`,
    Exact ESP, Point Separation, and End-to-End Stone-Weierstrass Universality -/

/-- Index type for a 2-qubit Hilbert space `ℂ² ⊗ ℂ²` (input qubit × reservoir qubit). -/
abbrev Q2 : Type := Fin 2 × Fin 2

/-- Single-qubit Pauli `I`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]

/-- Single-qubit Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Concrete interacting 2-qubit XXZ/Ising Hamiltonian
`H(J) = (1/2)(X ⊗ X + Y ⊗ Y) + J (Z ⊗ Z)` on `Fin 2 × Fin 2`. -/
noncomputable def xxzHamiltonian (J : ℝ) : Matrix Q2 Q2 ℂ :=
  (1 / 2 : ℂ) • (kronMat pauliX pauliX + kronMat pauliY pauliY) +
    (J : ℂ) • kronMat pauliZ pauliZ

/-- Exact unitary time-evolution `U_H^τ = exp(-i τ H(J))` defined via `NormedSpace.exp`. -/
noncomputable def xxzUnitary (J τ : ℝ) : Matrix Q2 Q2 ℂ :=
  NormedSpace.exp (-(Complex.I * (τ : ℂ)) • xxzHamiltonian J)

/-- Closed-form matrix of `exp(-i τ H(J))` on `Fin 2 × Fin 2`. -/
noncomputable def xxzUnitaryClosedForm (J τ : ℝ) : Matrix Q2 Q2 ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (0, 0), (0, 0) => Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ)))
    | (1, 1), (1, 1) => Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ)))
    | (0, 1), (0, 1) => Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * (Real.cos τ : ℂ)
    | (1, 0), (1, 0) => Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * (Real.cos τ : ℂ)
    | (0, 1), (1, 0) => -Complex.I * Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * (Real.sin τ : ℂ)
    | (1, 0), (0, 1) => -Complex.I * Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * (Real.sin τ : ℂ)
    | _, _ => 0

/-- Real Frobenius norm `‖M‖_F = √(∑_{i,j} ‖M_{ij}‖²)`. -/
noncomputable def frobNorm {α : Type*} [Fintype α] (M : Matrix α α ℂ) : ℝ :=
  Real.sqrt (∑ i : α, ∑ j : α, ‖M i j‖ ^ 2)

/-- One step of the concrete 2-qubit XXZ Eq. (11) quantum reservoir channel
`ρ ↦ U_H^τ (ρ_in(s) ⊗ Tr₁(ρ)) (U_H^τ)†`. -/
noncomputable def xxzReservoirStep (J τ : ℝ) (ρ : Matrix Q2 Q2 ℂ) (s : ℝ) : Matrix Q2 Q2 ℂ :=
  eq11ResetUnitaryChannel (xxzUnitary J τ) s ρ

/-- Steady-state `|0⟩`-population of qubit 2 for `τ ∈ (0, π/2)` and input history `u : UnitHistory`:
`p_τ(u) = sin²(τ) ∑_{k=0}^∞ (cos² τ)^k (1 - u_k)`. -/
noncomputable def xxzSteadyProb (τ : ℝ) (u : UnitHistory) : ℝ :=
  (Real.sin τ) ^ 2 * ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k * (1 - (u k : ℝ))

/-- Unique infinite-horizon 2-qubit echo state `ρ^*_{J, τ}(u)` for `u : UnitHistory`. -/
noncomputable def xxzEchoState (J τ : ℝ) (u : UnitHistory) : Matrix Q2 Q2 ℂ :=
  let p := xxzSteadyProb τ (fun k => u (k + 1))
  xxzUnitary J τ *
    kronMat (eq11InputState (u 0 : ℝ)) (Matrix.diagonal ![(p : ℂ), (1 - p : ℂ)]) *
    (xxzUnitary J τ)ᴴ

/-- Tensor product `⨂_{m : Fin M} ρ_m` of `M` parallel 2-qubit matrices on `Fin M → Q2`. -/
def tensorProdQ2 {M : ℕ} (ρ : Fin M → Matrix Q2 Q2 ℂ) :
    Matrix (Fin M → Q2) (Fin M → Q2) ℂ :=
  Matrix.of fun a b => ∏ m : Fin M, ρ m (a m) (b m)

/-- A continuous functional `f : C(UnitHistory, ℝ)` is realized by a finite spatially multiplexed
register of `M` concrete 2-qubit XXZ Eq. (11) quantum reservoirs with a single Hermitian linear
readout observable `O` on `Fin M → Q2`. -/
def IsSpatiallyMultiplexedXXZFunctional (f : C(UnitHistory, ℝ)) : Prop :=
  ∃ (M : ℕ) (J τ : Fin M → ℝ),
    (∀ m : Fin M, 0 < τ m ∧ τ m < Real.pi / 2) ∧
    ∃ O : Matrix (Fin M → Q2) (Fin M → Q2) ℂ,
      O.IsHermitian ∧
      ∀ u : UnitHistory,
        f u = (Matrix.trace (O * tensorProdQ2 (fun m => xxzEchoState (J m) (τ m) u))).re

private noncomputable def xxzDiagBasis : Matrix Q2 Q2 ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (0, 0), (0, 0) => 1
    | (1, 1), (1, 1) => 1
    | (0, 1), (0, 1) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | (0, 1), (1, 0) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | (1, 0), (0, 1) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | (1, 0), (1, 0) => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | _, _ => 0

private def xxzEigenvals (J : ℝ) : Q2 → ℂ
  | (0, 0) => (J : ℂ)
  | (0, 1) => -(J : ℂ) + 1
  | (1, 0) => -(J : ℂ) - 1
  | (1, 1) => (J : ℂ)

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  linear_combination hsq.symm

private lemma xxzDiagBasis_mul_self : xxzDiagBasis * xxzDiagBasis = 1 := by
  ext p q
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  have hhalf := inv_sqrt_two_mul_self
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [xxzDiagBasis, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    linear_combination 2 * hhalf

private lemma xxzHamiltonian_diag (J : ℝ) :
    xxzHamiltonian J = xxzDiagBasis * Matrix.diagonal (xxzEigenvals J) * xxzDiagBasis := by
  ext p q
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  have hhalf := inv_sqrt_two_mul_self
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [xxzHamiltonian, xxzDiagBasis, xxzEigenvals, kronMat, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
  · linear_combination 2 * (J : ℂ) * hhalf
  · linear_combination -2 * hhalf
  · linear_combination -2 * hhalf
  · linear_combination 2 * (J : ℂ) * hhalf

private lemma xxzHamiltonian_isHermitian (J : ℝ) : (xxzHamiltonian J).IsHermitian := by
  ext p q
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [xxzHamiltonian, kronMat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

private lemma xxzUnitary_eq_closedForm (J τ : ℝ) :
    xxzUnitary J τ = xxzUnitaryClosedForm J τ := by
  let uV : (Matrix Q2 Q2 ℂ)ˣ := ⟨xxzDiagBasis, xxzDiagBasis, xxzDiagBasis_mul_self,
    xxzDiagBasis_mul_self⟩
  have hdiag : -(Complex.I * (τ : ℂ)) • xxzHamiltonian J =
      (uV : Matrix Q2 Q2 ℂ) *
        Matrix.diagonal (fun q => -(Complex.I * (τ : ℂ)) * xxzEigenvals J q) *
        (↑(uV⁻¹) : Matrix Q2 Q2 ℂ) := by
    have hval : (uV : Matrix Q2 Q2 ℂ) = xxzDiagBasis := rfl
    have hinv : (↑(uV⁻¹) : Matrix Q2 Q2 ℂ) = xxzDiagBasis := rfl
    rw [hval, hinv, xxzHamiltonian_diag J]
    ext p q
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : b = a
    · simp [h]; ring
    · simp [h]
  have hexp_pi :
      NormedSpace.exp (fun q : Q2 => -(Complex.I * (τ : ℂ)) * xxzEigenvals J q) =
        fun q : Q2 => Complex.exp (-(Complex.I * (τ : ℂ)) * xxzEigenvals J q) := by
    funext q
    have hmap := NormedSpace.map_exp (Pi.evalRingHom (fun _ : Q2 => ℂ) q) (continuous_apply q)
      (fun q : Q2 => -(Complex.I * (τ : ℂ)) * xxzEigenvals J q)
    rw [Complex.exp_eq_exp_ℂ]
    exact hmap
  have hexp : xxzUnitary J τ =
      xxzDiagBasis * Matrix.diagonal (fun q =>
        Complex.exp (-(Complex.I * (τ : ℂ)) * xxzEigenvals J q)) * xxzDiagBasis := by
    unfold xxzUnitary
    rw [hdiag, Matrix.exp_units_conj, Matrix.exp_diagonal, hexp_pi]
    rfl
  rw [hexp]
  have hexp_neg : Complex.exp (-(Complex.I * (τ : ℂ))) =
      (Real.cos τ : ℂ) - Complex.I * (Real.sin τ : ℂ) := by
    rw [show -(Complex.I * (τ : ℂ)) = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hexp_pos : Complex.exp (Complex.I * (τ : ℂ)) =
      (Real.cos τ : ℂ) + Complex.I * (Real.sin τ : ℂ) := by
    rw [show Complex.I * (τ : ℂ) = (τ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hcos : (Complex.exp (-(Complex.I * (τ : ℂ))) + Complex.exp (Complex.I * (τ : ℂ))) *
      (1 / 2 : ℂ) = (Real.cos τ : ℂ) := by
    rw [hexp_neg, hexp_pos]; ring
  have hsin : (Complex.exp (-(Complex.I * (τ : ℂ))) - Complex.exp (Complex.I * (τ : ℂ))) *
      (1 / 2 : ℂ) = -Complex.I * (Real.sin τ : ℂ) := by
    rw [hexp_neg, hexp_pos]; ring
  have hexp_p : Complex.exp (-(Complex.I * (τ : ℂ)) * (-(J : ℂ) + 1)) =
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (τ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_m : Complex.exp (-(Complex.I * (τ : ℂ)) * (-(J : ℂ) - 1)) =
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * Complex.exp (Complex.I * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_00 : Complex.exp (-(Complex.I * (τ : ℂ)) * (J : ℂ)) =
      Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) := by
    congr 1; push_cast; ring
  have hhalf := inv_sqrt_two_mul_self
  have hdiag_mul : ∀ p q : Q2,
      (xxzDiagBasis * Matrix.diagonal (fun a =>
        Complex.exp (-(Complex.I * (τ : ℂ)) * xxzEigenvals J a)) * xxzDiagBasis) p q =
      ∑ a : Q2, xxzDiagBasis p a *
        Complex.exp (-(Complex.I * (τ : ℂ)) * xxzEigenvals J a) * xxzDiagBasis a q := by
    intro p q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    have hinner : ∀ b : Q2,
        (∑ a : Q2, xxzDiagBasis p a * (if a = b then
          Complex.exp (-(Complex.I * (τ : ℂ)) * xxzEigenvals J a) else 0)) =
        xxzDiagBasis p b * Complex.exp (-(Complex.I * (τ : ℂ)) * xxzEigenvals J b) := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp only [ite_true]
      · intro a _ hab; simp [hab]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp_rw [hinner]
  ext p q
  rw [hdiag_mul]
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      xxzDiagBasis, xxzEigenvals, xxzUnitaryClosedForm, Matrix.of_apply,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
      hexp_00, hexp_p, hexp_m]
  · linear_combination
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
        (Complex.exp (-(Complex.I * (τ : ℂ))) + Complex.exp (Complex.I * (τ : ℂ))) * hhalf +
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * hcos
  · linear_combination
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
        (Complex.exp (-(Complex.I * (τ : ℂ))) - Complex.exp (Complex.I * (τ : ℂ))) * hhalf +
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * hsin
  · linear_combination
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
        (Complex.exp (-(Complex.I * (τ : ℂ))) - Complex.exp (Complex.I * (τ : ℂ))) * hhalf +
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * hsin
  · linear_combination
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
        (Complex.exp (-(Complex.I * (τ : ℂ))) + Complex.exp (Complex.I * (τ : ℂ))) * hhalf +
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) * hcos

private lemma xxzUnitary_unitary (J τ : ℝ) :
    (xxzUnitary J τ)ᴴ * xxzUnitary J τ = 1 ∧ xxzUnitary J τ * (xxzUnitary J τ)ᴴ = 1 := by
  have hskew : (-(Complex.I * (τ : ℂ)) • xxzHamiltonian J)ᴴ =
      -(-(Complex.I * (τ : ℂ)) • xxzHamiltonian J) := by
    rw [Matrix.conjTranspose_smul, (xxzHamiltonian_isHermitian J).eq]
    simp
  have h1 : (xxzUnitary J τ)ᴴ = NormedSpace.exp (-(-(Complex.I * (τ : ℂ)) • xxzHamiltonian J)) := by
    unfold xxzUnitary
    rw [← Matrix.exp_conjTranspose, hskew]
  have hcomm : Commute (-(-(Complex.I * (τ : ℂ)) • xxzHamiltonian J))
      (-(Complex.I * (τ : ℂ)) • xxzHamiltonian J) := Commute.neg_left (Commute.refl _)
  constructor
  · rw [h1]; unfold xxzUnitary
    rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]
  · rw [h1]; unfold xxzUnitary
    rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, add_neg_cancel, NormedSpace.exp_zero]

private lemma frobSq_re_eq_sum_norm_sq {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    (frobSq M).re = ∑ i : α, ∑ j : α, ‖M i j‖ ^ 2 := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hmul : star (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  rw [hmul, Complex.ofReal_re]

private lemma frobNorm_nonneg {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    0 ≤ frobNorm M := Real.sqrt_nonneg _

private lemma frobNorm_sq {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    frobNorm M ^ 2 = ∑ i : α, ∑ j : α, ‖M i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma frobNorm_eq_zero {α : Type*} [Fintype α] {M : Matrix α α ℂ}
    (h : frobNorm M = 0) : M = 0 := by
  have hsq : ∑ i : α, ∑ j : α, ‖M i j‖ ^ 2 = 0 := by
    rw [← frobNorm_sq, h, sq, mul_zero]
  ext i j
  have hi : ∑ j' : α, ‖M i j'‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsq i (Finset.mem_univ i)
  have hij : ‖M i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)

private lemma frobNorm_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (A : Matrix α α ℂ) :
    frobNorm (U * A * Uᴴ) = frobNorm A := by
  have hsq : frobSq (U * A * Uᴴ) = frobSq A := by
    simp only [frobSq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      Matrix.trace (U * (Aᴴ * Uᴴ) * (U * A * Uᴴ))
          = Matrix.trace (U * Aᴴ * (Uᴴ * U) * A * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (U * (Aᴴ * A) * Uᴴ) := by rw [hU₁]; simp only [Matrix.mul_assoc, mul_one]
      _ = Matrix.trace ((Uᴴ * U) * (Aᴴ * A)) := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Aᴴ * A) := by rw [hU₁, one_mul]
  have _ := hU₂
  simp only [frobNorm, ← frobSq_re_eq_sum_norm_sq, hsq]

private lemma frobNorm_kron_eq11Input_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (Δ : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNorm (kronMat (eq11InputState s) Δ) ≤ frobNorm Δ := by
  have hsum :
      ∑ p : Q2, ∑ q : Q2, ‖kronMat (eq11InputState s) Δ p q‖ ^ 2 =
        ((1 - s) ^ 2 + s ^ 2) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Δ i j‖ ^ 2 := by
    have hnorm0 : ‖(1 - (s : ℂ))‖ ^ 2 = (1 - s) ^ 2 := by
      have : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm1 : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, kronMat, eq11InputState,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, mul_pow, norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, zero_add,
      hnorm0, hnorm1]
    ring
  have hle1 : (1 - s) ^ 2 + s ^ 2 ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖Δ i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply Real.sqrt_le_sqrt
  rw [hsum]
  nlinarith

private lemma xxzReducedStep_entries (J τ s : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    let σ' := partialTraceFirst
      (xxzUnitary J τ * kronMat (eq11InputState s) σ * (xxzUnitary J τ)ᴴ)
    σ' 0 0 = (1 - (s : ℂ)) * σ 0 0 +
        ((Real.sin τ : ℂ) ^ 2) * (1 - (s : ℂ)) * σ 1 1 +
        ((Real.cos τ : ℂ) ^ 2) * (s : ℂ) * σ 0 0 ∧
    σ' 1 1 = ((Real.cos τ : ℂ) ^ 2) * (1 - (s : ℂ)) * σ 1 1 +
        ((Real.sin τ : ℂ) ^ 2) * (s : ℂ) * σ 0 0 +
        (s : ℂ) * σ 1 1 ∧
    σ' 0 1 = (Real.cos τ : ℂ) *
        (Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) * (1 - (s : ℂ)) +
          Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) * (s : ℂ)) * σ 0 1 ∧
    σ' 1 0 = (Real.cos τ : ℂ) *
        (Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) * (1 - (s : ℂ)) +
          Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) * (s : ℂ)) * σ 1 0 := by
  dsimp only
  rw [xxzUnitary_eq_closedForm]
  have hstar_p : (starRingEnd ℂ) (Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hstar_m : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hprod_pm : Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hprod_mp : Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, hprod_pm]
  have hprod_mm : Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hprod_pp : Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [partialTraceFirst, xxzUnitaryClosedForm, kronMat, eq11InputState,
      Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, map_neg, map_zero, Complex.conj_I, Complex.conj_ofReal,
      hstar_p, hstar_m, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination
      (1 - (s : ℂ)) * σ 0 0 * hprod_mp +
      ((Real.sin τ : ℂ) ^ 2 * (1 - (s : ℂ)) * σ 1 1 +
        (Real.cos τ : ℂ) ^ 2 * (s : ℂ) * σ 0 0) * hprod_pm -
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) *
        (1 - (s : ℂ)) * (Real.sin τ : ℂ) ^ 2 * σ 1 1 * Complex.I_sq
  · simp only [partialTraceFirst, xxzUnitaryClosedForm, kronMat, eq11InputState,
      Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, map_neg, map_zero, Complex.conj_I, Complex.conj_ofReal,
      hstar_p, hstar_m, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination
      ((Real.cos τ : ℂ) ^ 2 * (1 - (s : ℂ)) * σ 1 1 +
        (Real.sin τ : ℂ) ^ 2 * (s : ℂ) * σ 0 0) * hprod_pm +
      (s : ℂ) * σ 1 1 * hprod_mp -
      Complex.exp (Complex.I * ((J * τ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((J * τ : ℝ) : ℂ))) *
        (s : ℂ) * (Real.sin τ : ℂ) ^ 2 * σ 0 0 * Complex.I_sq
  · simp only [partialTraceFirst, xxzUnitaryClosedForm, kronMat, eq11InputState,
      Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, map_neg, map_zero, Complex.conj_I, Complex.conj_ofReal,
      hstar_p, hstar_m, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination
      (Real.cos τ : ℂ) * (1 - (s : ℂ)) * σ 0 1 * hprod_mm +
      (Real.cos τ : ℂ) * (s : ℂ) * σ 0 1 * hprod_pp
  · simp only [partialTraceFirst, xxzUnitaryClosedForm, kronMat, eq11InputState,
      Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, map_neg, map_zero, Complex.conj_I, Complex.conj_ofReal,
      hstar_p, hstar_m, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination
      (Real.cos τ : ℂ) * (1 - (s : ℂ)) * σ 1 0 * hprod_pp +
      (Real.cos τ : ℂ) * (s : ℂ) * σ 1 0 * hprod_mm

private lemma xxzReducedStep_diag_of_trace_one (J τ s : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (htr : Matrix.trace σ = 1) :
    let σ' := partialTraceFirst
      (xxzUnitary J τ * kronMat (eq11InputState s) σ * (xxzUnitary J τ)ᴴ)
    σ' 0 0 = ((Real.cos τ : ℂ) ^ 2) * σ 0 0 + ((Real.sin τ : ℂ) ^ 2) * (1 - (s : ℂ)) ∧
    σ' 1 1 = ((Real.cos τ : ℂ) ^ 2) * σ 1 1 + ((Real.sin τ : ℂ) ^ 2) * (s : ℂ) := by
  have h1 := (xxzReducedStep_entries J τ s σ).1
  have h2 := (xxzReducedStep_entries J τ s σ).2.1
  have hcs : (Real.cos τ : ℂ) ^ 2 + (Real.sin τ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq τ
  have htr' : σ 0 0 + σ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  constructor
  · rw [h1]
    linear_combination (1 - (s : ℂ)) * ((Real.sin τ : ℂ) ^ 2 * htr' - σ 0 0 * hcs)
  · rw [h2]
    linear_combination (s : ℂ) * ((Real.sin τ : ℂ) ^ 2 * htr' - σ 1 1 * hcs)

private lemma xxzReducedStep_contraction (J τ s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ρ₁ ρ₂ : Matrix Q2 Q2 ℂ) (htr₁ : Matrix.trace ρ₁ = 1) (htr₂ : Matrix.trace ρ₂ = 1) :
    frobNorm (partialTraceFirst (xxzReservoirStep J τ ρ₁ s) -
      partialTraceFirst (xxzReservoirStep J τ ρ₂ s)) ≤
      |Real.cos τ| * frobNorm (partialTraceFirst ρ₁ - partialTraceFirst ρ₂) := by
  have htr_pt : ∀ ρ : Matrix Q2 Q2 ℂ, Matrix.trace (partialTraceFirst ρ) = Matrix.trace ρ := by
    intro ρ
    simp [partialTraceFirst, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hσ₁ := xxzReducedStep_diag_of_trace_one J τ s (partialTraceFirst ρ₁)
    ((htr_pt ρ₁).trans htr₁)
  have hσ₂ := xxzReducedStep_diag_of_trace_one J τ s (partialTraceFirst ρ₂)
    ((htr_pt ρ₂).trans htr₂)
  have he₁ := xxzReducedStep_entries J τ s (partialTraceFirst ρ₁)
  have he₂ := xxzReducedStep_entries J τ s (partialTraceFirst ρ₂)
  dsimp only at hσ₁ hσ₂ he₁ he₂
  set Δ' := partialTraceFirst (xxzReservoirStep J τ ρ₁ s) -
    partialTraceFirst (xxzReservoirStep J τ ρ₂ s)
  set Δ := partialTraceFirst ρ₁ - partialTraceFirst ρ₂
  have h00 : Δ' 0 0 = ((Real.cos τ : ℂ) ^ 2) * Δ 0 0 := by
    simp only [Δ', Δ, xxzReservoirStep, eq11ResetUnitaryChannel, Matrix.sub_apply]
    rw [hσ₁.1, hσ₂.1]; ring
  have h11 : Δ' 1 1 = ((Real.cos τ : ℂ) ^ 2) * Δ 1 1 := by
    simp only [Δ', Δ, xxzReservoirStep, eq11ResetUnitaryChannel, Matrix.sub_apply]
    rw [hσ₁.2, hσ₂.2]; ring
  have h01 : Δ' 0 1 = (Real.cos τ : ℂ) *
      (Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) * (1 - (s : ℂ)) +
        Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) * (s : ℂ)) * Δ 0 1 := by
    simp only [Δ', Δ, xxzReservoirStep, eq11ResetUnitaryChannel, Matrix.sub_apply]
    rw [he₁.2.2.1, he₂.2.2.1]; ring
  have h10 : Δ' 1 0 = (Real.cos τ : ℂ) *
      (Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) * (1 - (s : ℂ)) +
        Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) * (s : ℂ)) * Δ 1 0 := by
    simp only [Δ', Δ, xxzReservoirStep, eq11ResetUnitaryChannel, Matrix.sub_apply]
    rw [he₁.2.2.2, he₂.2.2.2]; ring
  have hcos_le : |Real.cos τ| ≤ 1 := Real.abs_cos_le_one τ
  have hphase_le : ∀ θ : ℝ,
      ‖Complex.exp (Complex.I * (θ : ℂ)) * (1 - (s : ℂ)) +
        Complex.exp (-(Complex.I * (θ : ℂ))) * (s : ℂ)‖ ≤ 1 := by
    intro θ
    have h1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    have h2 : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ)
    have h1s : ‖(1 - (s : ℂ))‖ = 1 - s := by
      have : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hs' : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc
      ‖Complex.exp (Complex.I * (θ : ℂ)) * (1 - (s : ℂ)) +
          Complex.exp (-(Complex.I * (θ : ℂ))) * (s : ℂ)‖
          ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) * (1 - (s : ℂ))‖ +
            ‖Complex.exp (-(Complex.I * (θ : ℂ))) * (s : ℂ)‖ := norm_add_le _ _
      _ = 1 * (1 - s) + 1 * s := by rw [norm_mul, norm_mul, h1, h2, h1s, hs']
      _ = 1 := by ring
  have hentry : ∀ i j : Fin 2, ‖Δ' i j‖ ≤ |Real.cos τ| * ‖Δ i j‖ := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · change ‖Δ' 0 0‖ ≤ |Real.cos τ| * ‖Δ 0 0‖
      rw [h00, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hsq : |Real.cos τ| ^ 2 ≤ |Real.cos τ| := by nlinarith [abs_nonneg (Real.cos τ)]
      exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    · change ‖Δ' 0 1‖ ≤ |Real.cos τ| * ‖Δ 0 1‖
      rw [h01, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hp := hphase_le (-(2 * J * τ))
      have hp' : ‖Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) * (1 - (s : ℂ)) +
          Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) * (s : ℂ)‖ ≤ 1 := by
        simpa [show Complex.I * ((-(2 * J * τ) : ℝ) : ℂ) = -(Complex.I * ((2 * J * τ : ℝ) : ℂ))
          by push_cast; ring] using hp
      calc
        |Real.cos τ| * ‖Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) * (1 - (s : ℂ)) +
            Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) * (s : ℂ)‖ * ‖Δ 0 1‖
            ≤ |Real.cos τ| * 1 * ‖Δ 0 1‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (abs_nonneg _))
                (norm_nonneg _)
        _ = |Real.cos τ| * ‖Δ 0 1‖ := by ring
    · change ‖Δ' 1 0‖ ≤ |Real.cos τ| * ‖Δ 1 0‖
      rw [h10, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hp := hphase_le (2 * J * τ)
      calc
        |Real.cos τ| * ‖Complex.exp (Complex.I * ((2 * J * τ : ℝ) : ℂ)) * (1 - (s : ℂ)) +
            Complex.exp (-(Complex.I * ((2 * J * τ : ℝ) : ℂ))) * (s : ℂ)‖ * ‖Δ 1 0‖
            ≤ |Real.cos τ| * 1 * ‖Δ 1 0‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
                (norm_nonneg _)
        _ = |Real.cos τ| * ‖Δ 1 0‖ := by ring
    · change ‖Δ' 1 1‖ ≤ |Real.cos τ| * ‖Δ 1 1‖
      rw [h11, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hsq : |Real.cos τ| ^ 2 ≤ |Real.cos τ| := by nlinarith [abs_nonneg (Real.cos τ)]
      exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  have hsum_le :
      ∑ i : Fin 2, ∑ j : Fin 2, ‖Δ' i j‖ ^ 2 ≤
        |Real.cos τ| ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖Δ i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      ‖Δ' i j‖ ^ 2 ≤ (|Real.cos τ| * ‖Δ i j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = |Real.cos τ| ^ 2 * ‖Δ i j‖ ^ 2 := mul_pow _ _ _
  calc
    frobNorm Δ' ≤ Real.sqrt (|Real.cos τ| ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖Δ i j‖ ^ 2) :=
      Real.sqrt_le_sqrt hsum_le
    _ = |Real.cos τ| * frobNorm Δ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
      rfl

private lemma xxzReservoirStep_full_esp_bound (J τ : ℝ) :
    ∀ (T : ℕ), 1 ≤ T → ∀ (ρ₁ ρ₂ : Matrix Q2 Q2 ℂ),
      Matrix.trace ρ₁ = 1 → Matrix.trace ρ₂ = 1 →
      ∀ (u : Fin T → Set.Icc (0 : ℝ) 1),
        frobNorm (runReservoir T (xxzReservoirStep J τ) ρ₁ (fun k => (u k : ℝ)) -
          runReservoir T (xxzReservoirStep J τ) ρ₂ (fun k => (u k : ℝ))) ≤
        |Real.cos τ| ^ (T - 1) * frobNorm (partialTraceFirst ρ₁ - partialTraceFirst ρ₂) := by
  have htr_step : ∀ (ρ : Matrix Q2 Q2 ℂ) (s : ℝ), 0 ≤ s → s ≤ 1 →
      Matrix.trace (xxzReservoirStep J τ ρ s) = Matrix.trace ρ := fun ρ s hs0 hs1 =>
    (eq11_cptp_kraus_representation.{0, 0, 0, 0, 0}.2.1 (xxzUnitary J τ)
      (xxzUnitary_unitary J τ).1 s hs0 hs1).2.2.1 ρ
  have htr_run : ∀ (T : ℕ) (ρ : Matrix Q2 Q2 ℂ) (u : Fin T → Set.Icc (0 : ℝ) 1),
      Matrix.trace (runReservoir T (xxzReservoirStep J τ) ρ (fun k => (u k : ℝ))) =
        Matrix.trace ρ := by
    intro T
    induction T with
    | zero => intro ρ _; rfl
    | succ T ih =>
      intro ρ u
      simp only [runReservoir]
      rw [htr_step _ _ (u (Fin.last T)).2.1 (u (Fin.last T)).2.2]
      exact ih ρ (fun k => u k.castSucc)
  have hred_run : ∀ (T : ℕ) (ρ₁ ρ₂ : Matrix Q2 Q2 ℂ),
      Matrix.trace ρ₁ = 1 → Matrix.trace ρ₂ = 1 →
      ∀ (u : Fin T → Set.Icc (0 : ℝ) 1),
        frobNorm (partialTraceFirst (runReservoir T (xxzReservoirStep J τ) ρ₁ (fun k => (u k : ℝ))) -
          partialTraceFirst (runReservoir T (xxzReservoirStep J τ) ρ₂ (fun k => (u k : ℝ)))) ≤
        |Real.cos τ| ^ T * frobNorm (partialTraceFirst ρ₁ - partialTraceFirst ρ₂) := by
    intro T
    induction T with
    | zero =>
      intro ρ₁ ρ₂ _ _ _
      simp [runReservoir]
    | succ T ih =>
      intro ρ₁ ρ₂ h1 h2 u
      simp only [runReservoir]
      let u' : Fin T → Set.Icc (0 : ℝ) 1 := fun k => u k.castSucc
      have ht1 := (htr_run T ρ₁ u').trans h1
      have ht2 := (htr_run T ρ₂ u').trans h2
      have hlast := xxzReducedStep_contraction J τ (u (Fin.last T) : ℝ)
        (u (Fin.last T)).2.1 (u (Fin.last T)).2.2
        (runReservoir T (xxzReservoirStep J τ) ρ₁ (fun k => (u' k : ℝ)))
        (runReservoir T (xxzReservoirStep J τ) ρ₂ (fun k => (u' k : ℝ))) ht1 ht2
      calc
        frobNorm _ ≤ |Real.cos τ| * frobNorm (partialTraceFirst
            (runReservoir T (xxzReservoirStep J τ) ρ₁ (fun k => (u' k : ℝ))) -
            partialTraceFirst
            (runReservoir T (xxzReservoirStep J τ) ρ₂ (fun k => (u' k : ℝ)))) := hlast
        _ ≤ |Real.cos τ| * (|Real.cos τ| ^ T * frobNorm (partialTraceFirst ρ₁ - partialTraceFirst ρ₂)) :=
            mul_le_mul_of_nonneg_left (ih ρ₁ ρ₂ h1 h2 u') (abs_nonneg _)
        _ = |Real.cos τ| ^ (T + 1) * frobNorm (partialTraceFirst ρ₁ - partialTraceFirst ρ₂) := by
            ring
  intro T hT ρ₁ ρ₂ h1 h2 u
  cases T with
  | zero => omega
  | succ T =>
    simp only [Nat.add_sub_cancel, runReservoir]
    let u' : Fin T → Set.Icc (0 : ℝ) 1 := fun k => u k.castSucc
    let r₁ := runReservoir T (xxzReservoirStep J τ) ρ₁ (fun k => (u' k : ℝ))
    let r₂ := runReservoir T (xxzReservoirStep J τ) ρ₂ (fun k => (u' k : ℝ))
    let s := (u (Fin.last T) : ℝ)
    have hdiff : xxzReservoirStep J τ r₁ s - xxzReservoirStep J τ r₂ s =
        xxzUnitary J τ * kronMat (eq11InputState s) (partialTraceFirst r₁ - partialTraceFirst r₂) *
          (xxzUnitary J τ)ᴴ := by
      have hlin : kronMat (eq11InputState s) (partialTraceFirst r₁) -
          kronMat (eq11InputState s) (partialTraceFirst r₂) =
          kronMat (eq11InputState s) (partialTraceFirst r₁ - partialTraceFirst r₂) := by
        ext p q
        simp [kronMat, mul_sub]
      simp only [xxzReservoirStep, eq11ResetUnitaryChannel]
      rw [← sub_mul, ← mul_sub, hlin]
    rw [hdiff, frobNorm_unitary_conj _ (xxzUnitary_unitary J τ).1 (xxzUnitary_unitary J τ).2]
    exact (frobNorm_kron_eq11Input_le s (u (Fin.last T)).2.1 (u (Fin.last T)).2.2 _).trans
      (hred_run T ρ₁ ρ₂ h1 h2 u')

private lemma cos_sq_lt_one_of_Ioo {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2) :
    (Real.cos τ) ^ 2 < 1 := by
  have hsin : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcs := Real.cos_sq_add_sin_sq τ
  nlinarith [sq_pos_of_pos hsin]

private lemma abs_cos_lt_one_of_Ioo {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2) :
    |Real.cos τ| < 1 := by
  have hcos_pos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsq := cos_sq_lt_one_of_Ioo h0 h1
  rw [abs_of_pos hcos_pos]
  nlinarith

private lemma xxzSteadyProb_summable {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (u : UnitHistory) :
    Summable fun k : ℕ => ((Real.cos τ) ^ 2) ^ k * (1 - (u k : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_geometric_of_lt_one (sq_nonneg _) (cos_sq_lt_one_of_Ioo h0 h1))
  · exact mul_nonneg (pow_nonneg (sq_nonneg _) k) (by linarith [(u k).2.2])
  · have hle : 1 - (u k : ℝ) ≤ 1 := by linarith [(u k).2.1]
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (sq_nonneg _) k)).trans (by rw [mul_one])

private lemma xxzSteadyProb_mem_Icc {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (u : UnitHistory) :
    0 ≤ xxzSteadyProb τ u ∧ xxzSteadyProb τ u ≤ 1 := by
  have hcs := Real.cos_sq_add_sin_sq τ
  have hlt := cos_sq_lt_one_of_Ioo h0 h1
  have hgeom : ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k = (1 - (Real.cos τ) ^ 2)⁻¹ :=
    tsum_geometric_of_lt_one (sq_nonneg _) hlt
  have hsin_eq : 1 - (Real.cos τ) ^ 2 = (Real.sin τ) ^ 2 := by linarith
  have hsin_pos : 0 < (Real.sin τ) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
  constructor
  · apply mul_nonneg hsin_pos.le
    exact tsum_nonneg fun k => mul_nonneg (pow_nonneg (sq_nonneg _) k) (by linarith [(u k).2.2])
  · have htsum_le : ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k * (1 - (u k : ℝ)) ≤
        ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k := by
      refine Summable.tsum_le_tsum (fun k => ?_) (xxzSteadyProb_summable h0 h1 u)
        (summable_geometric_of_lt_one (sq_nonneg _) hlt)
      have hle : 1 - (u k : ℝ) ≤ 1 := by linarith [(u k).2.1]
      simpa using mul_le_mul_of_nonneg_left hle (pow_nonneg (sq_nonneg _) k)
    calc
      xxzSteadyProb τ u ≤ (Real.sin τ) ^ 2 * ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k :=
        mul_le_mul_of_nonneg_left htsum_le hsin_pos.le
      _ = (Real.sin τ) ^ 2 * ((Real.sin τ) ^ 2)⁻¹ := by rw [hgeom, hsin_eq]
      _ = 1 := mul_inv_cancel₀ hsin_pos.ne'

private lemma xxzSteadyProb_shift {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (u : UnitHistory) :
    xxzSteadyProb τ u =
      (Real.cos τ) ^ 2 * xxzSteadyProb τ (fun k => u (k + 1)) +
        (Real.sin τ) ^ 2 * (1 - (u 0 : ℝ)) := by
  unfold xxzSteadyProb
  rw [(xxzSteadyProb_summable h0 h1 u).tsum_eq_zero_add]
  have hshift :
      ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ (k + 1) * (1 - (u (k + 1) : ℝ)) =
        (Real.cos τ) ^ 2 * ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k * (1 - (u (k + 1) : ℝ)) := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    rw [pow_succ']
    ring
  rw [hshift, pow_zero, one_mul]
  ring

private lemma xxzSteadyProb_continuous {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2) :
    Continuous (xxzSteadyProb τ) := by
  apply continuous_const.mul
  refine continuous_tsum (fun k => ?_)
    (summable_geometric_of_lt_one (sq_nonneg _) (cos_sq_lt_one_of_Ioo h0 h1)) (fun k u => ?_)
  · exact continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp (continuous_apply k)))
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) k)
      (by linarith [(u k).2.2]))]
    have hle : 1 - (u k : ℝ) ≤ 1 := by linarith [(u k).2.1]
    simpa using mul_le_mul_of_nonneg_left hle (pow_nonneg (sq_nonneg _) k)

private lemma xxzEchoState_isDensityMatrix (J : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (u : UnitHistory) :
    IsDensityMatrix (xxzEchoState J τ u) := by
  let p := xxzSteadyProb τ (fun k => u (k + 1))
  have hp := xxzSteadyProb_mem_Icc h0 h1 (fun k => u (k + 1))
  let D : Matrix Q2 Q2 ℂ :=
    kronMat (eq11InputState (u 0 : ℝ)) (Matrix.diagonal ![(p : ℂ), (1 - p : ℂ)])
  have hD_diag : D = Matrix.diagonal (fun q : Q2 =>
      match q with
      | (0, 0) => ((1 - (u 0 : ℝ)) * p : ℝ)
      | (0, 1) => ((1 - (u 0 : ℝ)) * (1 - p) : ℝ)
      | (1, 0) => ((u 0 : ℝ) * p : ℝ)
      | (1, 1) => ((u 0 : ℝ) * (1 - p) : ℝ)) := by
    ext a b
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [D, kronMat, eq11InputState, Matrix.diagonal]
  have hD_psd : D.PosSemidef := by
    rw [hD_diag]
    refine Matrix.PosSemidef.diagonal fun q => ?_
    rcases q with ⟨q₁, q₂⟩
    fin_cases q₁ <;> fin_cases q₂ <;>
      exact Complex.zero_le_real.mpr (mul_nonneg (by linarith [(u 0).2.1, (u 0).2.2])
        (by linarith [hp.1, hp.2]))
  have hD_tr : Matrix.trace D = 1 := by
    rw [hD_diag]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    push_cast
    ring
  refine ⟨hD_psd.mul_mul_conjTranspose_same (xxzUnitary J τ), ?_⟩
  calc
    Matrix.trace (xxzEchoState J τ u)
        = Matrix.trace ((xxzUnitary J τ)ᴴ * xxzUnitary J τ * D) := by
            unfold xxzEchoState
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Matrix.trace D := by rw [(xxzUnitary_unitary J τ).1, one_mul]
    _ = 1 := hD_tr

private lemma xxzEchoState_partialTrace (J : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (u : UnitHistory) :
    partialTraceFirst (xxzEchoState J τ u) =
      Matrix.diagonal ![(xxzSteadyProb τ u : ℂ), (1 - xxzSteadyProb τ u : ℂ)] := by
  let p := xxzSteadyProb τ (fun k => u (k + 1))
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(p : ℂ), (1 - p : ℂ)]
  have htrσ : Matrix.trace σ = 1 := by
    simp [σ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hd := xxzReducedStep_diag_of_trace_one J τ (u 0 : ℝ) σ htrσ
  have he := xxzReducedStep_entries J τ (u 0 : ℝ) σ
  have hsh := xxzSteadyProb_shift h0 h1 u
  have hcs : (Real.cos τ) ^ 2 + (Real.sin τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
  ext i j
  fin_cases i <;> fin_cases j
  · change (partialTraceFirst (xxzUnitary J τ * kronMat (eq11InputState (u 0 : ℝ)) σ *
      (xxzUnitary J τ)ᴴ)) 0 0 = (xxzSteadyProb τ u : ℂ)
    rw [hd.1, hsh]
    simp only [σ, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    push_cast
    ring
  · change (partialTraceFirst (xxzUnitary J τ * kronMat (eq11InputState (u 0 : ℝ)) σ *
      (xxzUnitary J τ)ᴴ)) 0 1 = 0
    rw [he.2.2.1]
    simp [σ]
  · change (partialTraceFirst (xxzUnitary J τ * kronMat (eq11InputState (u 0 : ℝ)) σ *
      (xxzUnitary J τ)ᴴ)) 1 0 = 0
    rw [he.2.2.2]
    simp [σ]
  · change (partialTraceFirst (xxzUnitary J τ * kronMat (eq11InputState (u 0 : ℝ)) σ *
      (xxzUnitary J τ)ᴴ)) 1 1 = (1 - xxzSteadyProb τ u : ℂ)
    rw [hd.2, hsh]
    simp only [σ, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    have hcs' : Complex.cos (τ : ℂ) ^ 2 + Complex.sin (τ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    push_cast
    linear_combination hcs'

private lemma xxzEchoState_solves_orbit (J : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (v : ℤ → Set.Icc (0 : ℝ) 1) (t : ℤ) :
    let hist : ℤ → UnitHistory := fun s k => v (s - (k : ℤ))
    xxzReservoirStep J τ (xxzEchoState J τ (hist t)) (v (t + 1) : ℝ) =
      xxzEchoState J τ (hist (t + 1)) := by
  dsimp only
  unfold xxzReservoirStep eq11ResetUnitaryChannel
  rw [xxzEchoState_partialTrace J h0 h1]
  unfold xxzEchoState
  dsimp only
  have htail : (fun k : ℕ => v (t + 1 - ((k + 1 : ℕ) : ℤ))) = fun k : ℕ => v (t - (k : ℤ)) := by
    funext k; congr 1; omega
  have hhead : v (t + 1 - ((0 : ℕ) : ℤ)) = v (t + 1) := by congr 1; omega
  rw [htail, hhead]

private lemma posSemidef_two_frob_le_one {σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hpsd : σ.PosSemidef) (htr : Matrix.trace σ = 1) :
    frobNorm σ ≤ 1 := by
  have hdiag : ∀ i : Fin 2, 0 ≤ σ i i := fun i => by
    have h := hpsd.2 (Finsupp.single i 1)
    simpa using h
  have h0re : 0 ≤ (σ 0 0).re ∧ (σ 0 0).im = 0 := by
    have := Complex.le_def.mp (hdiag 0)
    exact ⟨this.1, this.2.symm⟩
  have h1re : 0 ≤ (σ 1 1).re ∧ (σ 1 1).im = 0 := by
    have := Complex.le_def.mp (hdiag 1)
    exact ⟨this.1, this.2.symm⟩
  have htr_re : (σ 0 0).re + (σ 1 1).re = 1 := by
    have := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
  have h10 : σ 1 0 = star (σ 0 1) := by
    have := congrFun (congrFun hpsd.1.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hoff_sq : ‖σ 0 1‖ ^ 2 ≤ (σ 0 0).re * (σ 1 1).re := by
    by_cases h00 : (σ 0 0).re = 0
    · have hσ00 : σ 0 0 = 0 := Complex.ext h00 h0re.2
      have hσ01 : σ 0 1 = 0 := by
        by_contra hne
        have hpos : 0 < ‖σ 0 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        let t : ℝ := ((σ 1 1).re + 1) / ‖σ 0 1‖ ^ 2
        let x : Fin 2 →₀ ℂ := Finsupp.single 0 (-(t : ℂ) * σ 0 1) + Finsupp.single 1 1
        have hq := (Complex.le_def.mp (hpsd.2 x)).1
        simp only [Complex.zero_re] at hq
        have hfin : (x.sum fun i xi => x.sum fun j xj => star xi * σ i j * xj) =
            ∑ i : Fin 2, ∑ j : Fin 2, star (x i) * σ i j * x j := by
          simp [Finsupp.sum_fintype]
        rw [hfin] at hq
        have hval : (∑ i : Fin 2, ∑ j : Fin 2, star (x i) * σ i j * x j) =
            σ 1 1 - (2 : ℂ) * (t : ℂ) * (star (σ 0 1) * σ 0 1) := by
          simp only [Fin.sum_univ_two, x, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
            Fin.zero_ne_one, one_ne_zero, add_zero, zero_add, hσ00, h10, mul_zero, zero_mul,
            Complex.star_def, map_one, map_mul, map_neg, Complex.conj_ofReal, one_mul, mul_one]
          ring
        rw [hval] at hq
        have hns : star (σ 0 1) * σ 0 1 = ((‖σ 0 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
        have hc1 : σ 1 1 = ((σ 1 1).re : ℂ) := Complex.ext (Complex.ofReal_re _).symm h1re.2
        rw [hns, hc1] at hq
        have hre : (((σ 1 1).re : ℂ) - (2 : ℂ) * (t : ℂ) * ((‖σ 0 1‖ ^ 2 : ℝ) : ℂ)).re =
            (σ 1 1).re - 2 * t * ‖σ 0 1‖ ^ 2 := by
          norm_cast
        rw [hre] at hq
        have hcancel : t * ‖σ 0 1‖ ^ 2 = (σ 1 1).re + 1 := div_mul_cancel₀ _ hpos.ne'
        linarith
      simp [hσ01, h00]
    · have h0pos : 0 < (σ 0 0).re := lt_of_le_of_ne h0re.1 (Ne.symm h00)
      let x : Fin 2 →₀ ℂ := Finsupp.single 0 (σ 0 1) + Finsupp.single 1 (-σ 0 0)
      have hq := (Complex.le_def.mp (hpsd.2 x)).1
      simp only [Complex.zero_re] at hq
      have hfin : (x.sum fun i xi => x.sum fun j xj => star xi * σ i j * xj) =
          ∑ i : Fin 2, ∑ j : Fin 2, star (x i) * σ i j * x j := by
        simp [Finsupp.sum_fintype]
      rw [hfin] at hq
      have hval : (∑ i : Fin 2, ∑ j : Fin 2, star (x i) * σ i j * x j) =
          σ 0 0 * (σ 0 0 * σ 1 1 - σ 0 1 * star (σ 0 1)) := by
        have hstar00 : star (σ 0 0) = σ 0 0 := Complex.ext (by simp) (by simp [h0re.2])
        simp only [Fin.sum_univ_two, x, Finsupp.add_apply, Finsupp.single_apply,
          Fin.zero_ne_one, one_ne_zero, ↓reduceIte, add_zero, zero_add, star_neg, hstar00, h10]
        ring
      rw [hval] at hq
      have hre : (σ 0 0 * (σ 0 0 * σ 1 1 - σ 0 1 * star (σ 0 1))).re =
          (σ 0 0).re * ((σ 0 0).re * (σ 1 1).re - ‖σ 0 1‖ ^ 2) := by
        have hns : σ 0 1 * star (σ 0 1) = ((‖σ 0 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
        have hc0 : σ 0 0 = ((σ 0 0).re : ℂ) := Complex.ext (Complex.ofReal_re _).symm h0re.2
        have hc1 : σ 1 1 = ((σ 1 1).re : ℂ) := Complex.ext (Complex.ofReal_re _).symm h1re.2
        rw [hns, hc0, hc1]
        norm_cast
      rw [hre] at hq
      nlinarith
  have hsum_le : ∑ i : Fin 2, ∑ j : Fin 2, ‖σ i j‖ ^ 2 ≤ 1 := by
    have h0eq : σ 0 0 = ((σ 0 0).re : ℂ) :=
      Complex.ext (Complex.ofReal_re (σ 0 0).re).symm (h0re.2.trans (Complex.ofReal_im _).symm)
    have h1eq : σ 1 1 = ((σ 1 1).re : ℂ) :=
      Complex.ext (Complex.ofReal_re (σ 1 1).re).symm (h1re.2.trans (Complex.ofReal_im _).symm)
    have hn0 : ‖σ 0 0‖ = (σ 0 0).re := by
      conv_lhs => rw [h0eq]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0re.1]
    have hn1 : ‖σ 1 1‖ = (σ 1 1).re := by
      conv_lhs => rw [h1eq]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1re.1]
    have hn10 : ‖σ 1 0‖ = ‖σ 0 1‖ := by rw [h10, norm_star]
    simp only [Fin.sum_univ_two, hn0, hn1, hn10]
    nlinarith
  calc
    frobNorm σ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum_le
    _ = 1 := Real.sqrt_one

private lemma partialTraceFirst_posSemidef {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceFirst ρ).PosSemidef := by
  have heq : partialTraceFirst ρ =
      ∑ a : α, (Matrix.of fun b (p : α × β) => if p = (a, b) then (1 : ℂ) else 0) * ρ *
        (Matrix.of fun b (p : α × β) => if p = (a, b) then (1 : ℂ) else 0)ᴴ := by
    ext b₁ b₂
    simp only [partialTraceFirst, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hL : ∀ (x : α) (y : β),
        (∑ x' : α, ∑ y' : β, (if (x', y') = (a, b₁) then (1 : ℂ) else 0) * ρ (x', y') (x, y)) =
        ρ (a, b₁) (x, y) := by
      intro x y
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · intro x' _ hx'; simp [hx']
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hL]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b₂]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ b₂) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [heq]
  exact posSemidef_sum fun a _ => hρ.mul_mul_conjTranspose_same _

private lemma frobNorm_sub_le {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNorm (A - B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, add_sq, frobNorm_sq, frobNorm_sq]
    have hcs : ∑ i : α, ∑ j : α, ‖A i j‖ * ‖B i j‖ ≤ frobNorm A * frobNorm B := by
      have hsq_cs : (∑ i : α, ∑ j : α, ‖A i j‖ * ‖B i j‖) ^ 2 ≤
          (∑ i : α, ∑ j : α, ‖A i j‖ ^ 2) * (∑ i : α, ∑ j : α, ‖B i j‖ ^ 2) := by
        simpa [Fintype.sum_prod_type] using
          (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × α))
            (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖))
      calc
        ∑ i : α, ∑ j : α, ‖A i j‖ * ‖B i j‖
            = Real.sqrt ((∑ i : α, ∑ j : α, ‖A i j‖ * ‖B i j‖) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
        _ ≤ Real.sqrt ((∑ i : α, ∑ j : α, ‖A i j‖ ^ 2) * (∑ i : α, ∑ j : α, ‖B i j‖ ^ 2)) :=
              Real.sqrt_le_sqrt hsq_cs
        _ = frobNorm A * frobNorm B :=
              Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hpt : ∑ i : α, ∑ j : α, ‖(A - B) i j‖ ^ 2 ≤
        (∑ i : α, ∑ j : α, ‖A i j‖ ^ 2) +
        2 * (∑ i : α, ∑ j : α, ‖A i j‖ * ‖B i j‖) +
        (∑ i : α, ∑ j : α, ‖B i j‖ ^ 2) := by
      have h1 : ∀ i j : α, ‖(A - B) i j‖ ^ 2 ≤ ‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2 := by
        intro i j
        have htri : ‖A i j - B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_sub_le _ _
        calc
          ‖(A - B) i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = ‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2 := by ring
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 i j
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsum
    linarith
  nlinarith [frobNorm_nonneg (A - B), frobNorm_nonneg A, frobNorm_nonneg B]

private lemma xxzEchoState_Z2_expectation (J : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (u : UnitHistory) :
    (Matrix.trace (kronMat pauliI pauliZ * xxzEchoState J τ u)).re =
      (Real.sin τ) ^ 2 * ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k * (1 - 2 * (u k : ℝ)) := by
  have htr : Matrix.trace (kronMat pauliI pauliZ * xxzEchoState J τ u) =
      Matrix.trace (pauliZ * partialTraceFirst (xxzEchoState J τ u)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronMat, pauliI, partialTraceFirst,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [htr, xxzEchoState_partialTrace J h0 h1 u]
  have hdiag_tr : (Matrix.trace (pauliZ *
      Matrix.diagonal ![(xxzSteadyProb τ u : ℂ), (1 - xxzSteadyProb τ u : ℂ)])).re =
      2 * xxzSteadyProb τ u - 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZ, Matrix.diagonal, Fin.sum_univ_two]
    ring
  rw [hdiag_tr]
  have hlt := cos_sq_lt_one_of_Ioo h0 h1
  have hgeom_sum : Summable fun k : ℕ => ((Real.cos τ) ^ 2) ^ k :=
    summable_geometric_of_lt_one (sq_nonneg _) hlt
  have hgeom : ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k = (1 - (Real.cos τ) ^ 2)⁻¹ :=
    tsum_geometric_of_lt_one (sq_nonneg _) hlt
  have hsin_eq : 1 - (Real.cos τ) ^ 2 = (Real.sin τ) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq τ]
  have hsin_pos : 0 < (Real.sin τ) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
  have h1_eq : (Real.sin τ) ^ 2 * ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k = 1 := by
    rw [hgeom, hsin_eq, mul_inv_cancel₀ hsin_pos.ne']
  have h2u_sum : Summable fun k : ℕ => 2 * (((Real.cos τ) ^ 2) ^ k * (1 - (u k : ℝ))) :=
    (xxzSteadyProb_summable h0 h1 u).mul_left 2
  have hdiff : ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k * (1 - 2 * (u k : ℝ)) =
      2 * (∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k * (1 - (u k : ℝ))) -
        ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k := by
    rw [← tsum_mul_left, ← h2u_sum.tsum_sub hgeom_sum]
    congr 1
    funext k
    ring
  rw [hdiff, mul_sub]
  unfold xxzSteadyProb
  linarith [h1_eq]

private lemma xxzEchoState_entry_continuous (J : ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < Real.pi / 2)
    (p q : Q2) :
    Continuous fun u : UnitHistory => xxzEchoState J τ u p q := by
  have hp_cont : Continuous fun u : UnitHistory => xxzSteadyProb τ (fun k => u (k + 1)) :=
    (xxzSteadyProb_continuous h0 h1).comp (continuous_pi fun k => continuous_apply (k + 1))
  have hu0_cont : Continuous fun u : UnitHistory => (u 0 : ℝ) :=
    continuous_subtype_val.comp (continuous_apply 0)
  have hD_cont : ∀ a b : Q2, Continuous fun u : UnitHistory =>
      kronMat (eq11InputState (u 0 : ℝ))
        (Matrix.diagonal ![(xxzSteadyProb τ (fun k => u (k + 1)) : ℂ),
          (1 - xxzSteadyProb τ (fun k => u (k + 1)) : ℂ)]) a b := by
    intro a b
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [kronMat, eq11InputState, Matrix.diagonal]
    all_goals fun_prop
  simp only [xxzEchoState, Matrix.mul_apply]
  refine continuous_finsetSum _ fun b _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun a _ => ?_
  exact continuous_const.mul (hD_cont a b)

private lemma xxz_point_separation (J : ℝ) {u v : UnitHistory} (huv : u ≠ v) :
    ∃ τ : ℝ, 0 < τ ∧ τ < Real.pi / 2 ∧
      (Matrix.trace (kronMat pauliI pauliZ * xxzEchoState J τ u)).re ≠
        (Matrix.trace (kronMat pauliI pauliZ * xxzEchoState J τ v)).re := by
  have hex : ∃ k : ℕ, (u k : ℝ) ≠ (v k : ℝ) := by
    by_contra hall
    push Not at hall
    apply huv
    funext k
    exact Subtype.ext (hall k)
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀ : (u k₀ : ℝ) ≠ (v k₀ : ℝ) := Nat.find_spec hex
  have hmin : ∀ k < k₀, (u k : ℝ) = (v k : ℝ) := fun k hk =>
    not_not.mp (Nat.find_min hex hk)
  let δ : ℝ := |(u k₀ : ℝ) - (v k₀ : ℝ)|
  have hδpos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hk₀)
  let lam : ℝ := δ / (2 + δ)
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  let τ : ℝ := Real.arccos (Real.sqrt lam)
  have hsqrt0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hsqrt1 : Real.sqrt lam < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using hlam1
  have hτ0 : 0 < τ := by
    rw [Real.arccos_pos]
    exact hsqrt1
  have hτ1 : τ < Real.pi / 2 := by
    rw [Real.arccos_lt_pi_div_two]
    exact hsqrt0
  have hcos_sq : (Real.cos τ) ^ 2 = lam := by
    rw [Real.cos_arccos (by linarith) hsqrt1.le, Real.sq_sqrt hlam0.le]
  refine ⟨τ, hτ0, hτ1, ?_⟩
  rw [xxzEchoState_Z2_expectation J hτ0 hτ1 u, xxzEchoState_Z2_expectation J hτ0 hτ1 v]
  intro heq
  have hsin_pos : 0 < (Real.sin τ) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hτ0 (by linarith))
  have htsum_eq :
      ∑' k : ℕ, lam ^ k * (1 - 2 * (u k : ℝ)) = ∑' k : ℕ, lam ^ k * (1 - 2 * (v k : ℝ)) := by
    have := mul_left_cancel₀ hsin_pos.ne' heq
    simpa [hcos_sq] using this
  have hsum_d : ∀ w : UnitHistory, Summable fun k : ℕ => lam ^ k * (1 - 2 * (w k : ℝ)) := by
    intro w
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hlam0.le hlam1) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0.le k)]
    have habs : |1 - 2 * (w k : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(w k).2.1, (w k).2.2]
    simpa using mul_le_mul_of_nonneg_left habs (pow_nonneg hlam0.le k)
  have hsub0 : ∑' k : ℕ, lam ^ k * ((v k : ℝ) - (u k : ℝ)) = 0 := by
    have hdiff := (hsum_d u).tsum_sub (hsum_d v)
    rw [htsum_eq, sub_self] at hdiff
    have hfact : (fun k : ℕ => lam ^ k * (1 - 2 * (u k : ℝ)) - lam ^ k * (1 - 2 * (v k : ℝ))) =
        fun k : ℕ => 2 * (lam ^ k * ((v k : ℝ) - (u k : ℝ))) := by
      funext k; ring
    rw [hfact, tsum_mul_left] at hdiff
    linarith
  have hsum_vu : Summable fun k : ℕ => lam ^ k * ((v k : ℝ) - (u k : ℝ)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hlam0.le hlam1) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0.le k)]
    have habs : |(v k : ℝ) - (u k : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(u k).2.1, (u k).2.2, (v k).2.1, (v k).2.2]
    simpa using mul_le_mul_of_nonneg_left habs (pow_nonneg hlam0.le k)
  have hsplit := hsum_vu.sum_add_tsum_nat_add (k₀ + 1)
  rw [hsub0] at hsplit
  have hhead : ∑ k ∈ Finset.range (k₀ + 1), lam ^ k * ((v k : ℝ) - (u k : ℝ)) =
      lam ^ k₀ * ((v k₀ : ℝ) - (u k₀ : ℝ)) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro k hk
    rw [hmin k (Finset.mem_range.mp hk), sub_self, mul_zero]
  rw [hhead] at hsplit
  have htail_sum : Summable fun m : ℕ => lam ^ (m + (k₀ + 1)) * ((v (m + (k₀ + 1)) : ℝ) - (u (m + (k₀ + 1)) : ℝ)) :=
    hsum_vu.comp_injective (add_left_injective (k₀ + 1))
  have htail_abs :
      |∑' m : ℕ, lam ^ (m + (k₀ + 1)) * ((v (m + (k₀ + 1)) : ℝ) - (u (m + (k₀ + 1)) : ℝ))| ≤
        lam ^ (k₀ + 1) * (1 - lam)⁻¹ := by
    have hnorm := norm_tsum_le_tsum_norm htail_sum.norm
    rw [Real.norm_eq_abs] at hnorm
    have hbound : ∑' m : ℕ, ‖lam ^ (m + (k₀ + 1)) * ((v (m + (k₀ + 1)) : ℝ) - (u (m + (k₀ + 1)) : ℝ))‖ ≤
        ∑' m : ℕ, lam ^ (k₀ + 1) * lam ^ m := by
      refine Summable.tsum_le_tsum (fun m => ?_) htail_sum.norm
        ((summable_geometric_of_lt_one hlam0.le hlam1).mul_left _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0.le _), pow_add, mul_comm (lam ^ m)]
      have habs : |(v (m + (k₀ + 1)) : ℝ) - (u (m + (k₀ + 1)) : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;>
          linarith [(u (m + (k₀ + 1))).2.1, (u (m + (k₀ + 1))).2.2,
            (v (m + (k₀ + 1))).2.1, (v (m + (k₀ + 1))).2.2]
      calc
        lam ^ (k₀ + 1) * lam ^ m * |(v (m + (k₀ + 1)) : ℝ) - (u (m + (k₀ + 1)) : ℝ)|
            ≤ lam ^ (k₀ + 1) * lam ^ m * 1 :=
              mul_le_mul_of_nonneg_left habs (mul_nonneg (pow_nonneg hlam0.le _) (pow_nonneg hlam0.le _))
        _ = lam ^ (k₀ + 1) * lam ^ m := mul_one _
    calc
      |∑' m : ℕ, lam ^ (m + (k₀ + 1)) * ((v (m + (k₀ + 1)) : ℝ) - (u (m + (k₀ + 1)) : ℝ))|
          ≤ ∑' m : ℕ, lam ^ (k₀ + 1) * lam ^ m := hnorm.trans hbound
      _ = lam ^ (k₀ + 1) * (1 - lam)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hlam0.le hlam1]
  have hlead_eq : |lam ^ k₀ * ((v k₀ : ℝ) - (u k₀ : ℝ))| = lam ^ k₀ * δ := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0.le k₀), abs_sub_comm]
  have hle_tail : lam ^ k₀ * δ ≤ lam ^ (k₀ + 1) * (1 - lam)⁻¹ := by
    have heq_neg : lam ^ k₀ * ((v k₀ : ℝ) - (u k₀ : ℝ)) =
        -(∑' m : ℕ, lam ^ (m + (k₀ + 1)) * ((v (m + (k₀ + 1)) : ℝ) - (u (m + (k₀ + 1)) : ℝ))) := by
      linarith
    rw [← hlead_eq, heq_neg, abs_neg]
    exact htail_abs
  have hpow_pos : 0 < lam ^ k₀ := pow_pos hlam0 k₀
  have hδ_le : δ ≤ lam * (1 - lam)⁻¹ := by
    have h1 : lam ^ k₀ * δ ≤ lam ^ k₀ * (lam * (1 - lam)⁻¹) := by
      simpa [pow_succ, mul_assoc] using hle_tail
    exact le_of_mul_le_mul_left h1 hpow_pos
  have hratio : lam * (1 - lam)⁻¹ = δ / 2 := by
    have h1 : 2 + δ ≠ 0 := by linarith
    have h2 : 1 - lam = 2 / (2 + δ) := by
      simp only [lam]
      field_simp [h1]
      ring
    rw [h2]
    simp only [lam]
    field_simp [h1]
  linarith

private lemma tensorProdQ2_trace {M : ℕ} (ρ : Fin M → Matrix Q2 Q2 ℂ) :
    Matrix.trace (tensorProdQ2 ρ) = ∏ m : Fin M, Matrix.trace (ρ m) := by
  simp only [Matrix.trace, Matrix.diag, tensorProdQ2, Matrix.of_apply]
  exact (Fintype.prod_sum fun m q => ρ m q q).symm

private lemma tensorProdQ2_isHermitian {M : ℕ} (ρ : Fin M → Matrix Q2 Q2 ℂ)
    (hH : ∀ m, (ρ m).IsHermitian) :
    (tensorProdQ2 ρ).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, tensorProdQ2, Matrix.of_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  have := congrFun (congrFun (hH m).eq (a m)) (b m)
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this

private lemma trace_mul_im_eq_zero_of_isHermitian {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have hstar : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    calc
      star (Matrix.trace (A * B))
          = Matrix.trace ((A * B)ᴴ) := (Matrix.trace_conjTranspose (A * B)).symm
      _ = Matrix.trace (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = Matrix.trace (B * A) := by rw [hA.eq, hB.eq]
      _ = Matrix.trace (A * B) := Matrix.trace_mul_comm B A
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private def splitReg (M₁ M₂ : ℕ) : (Fin (M₁ + M₂) → Q2) ≃ (Fin M₁ → Q2) × (Fin M₂ → Q2) where
  toFun a := (fun i => a (Fin.castAdd M₂ i), fun j => a (Fin.natAdd M₁ j))
  invFun p := Fin.addCases p.1 p.2
  left_inv a := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv p :=
    Prod.ext (funext fun i => by simp [Fin.addCases_left])
      (funext fun j => by simp [Fin.addCases_right])

private lemma tensorProdQ2_append {M₁ M₂ : ℕ}
    (ρ₁ : Fin M₁ → Matrix Q2 Q2 ℂ) (ρ₂ : Fin M₂ → Matrix Q2 Q2 ℂ) :
    tensorProdQ2 (Fin.append ρ₁ ρ₂) =
      (kronMat (tensorProdQ2 ρ₁) (tensorProdQ2 ρ₂)).submatrix (splitReg M₁ M₂) (splitReg M₁ M₂) := by
  ext a b
  simp only [tensorProdQ2, Matrix.submatrix_apply, kronMat, Matrix.of_apply, splitReg,
    Equiv.coe_fn_mk]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [Fin.append_right]

private lemma trace_submatrix_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    Matrix.trace (A.submatrix e e * B.submatrix e e) = Matrix.trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
  have h1 : ∀ a : α, ∑ c : α, A (e a) (e c) * B (e c) (e a) =
      ∑ y : β, A (e a) y * B y (e a) := fun a =>
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp_rw [h1]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma kronMat_isHermitian {α β : Type*}
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kronMat A B).IsHermitian := by
  rw [Matrix.IsHermitian, kronMat_conjTranspose, hA.eq, hB.eq]

/-- **Theorem 3 (`math.c003`, `circuit.c003`, `circuit.c004`) — Concrete 2-Qubit XXZ/Ising
Hamiltonian `U_H^τ = exp(-i τ H)`, Exact ESP, Point Separation, and End-to-End Stone-Weierstrass
Universality**:
(i) **Exact Hamiltonian dynamics**: For all `J, τ : ℝ`, `xxzHamiltonian J` is Hermitian and
    `xxzUnitary J τ = NormedSpace.exp (-(Complex.I * τ) • xxzHamiltonian J)` is unitary and
    equals the explicit entangling matrix `xxzUnitaryClosedForm J τ`;
(ii) **CPTP & quantitative contraction / ESP**: For all `J : ℝ`, `τ ∈ (0, π/2)`, `s ∈ [0, 1]`,
     `xxzReservoirStep J τ · s` is CPTP (exact Kraus form, trace preserving, completely positive),
     strictly contracts the reduced reservoir state by `|cos τ| < 1`, and satisfies the full
     2-qubit `T`-step ESP bound `‖runReservoir T ... ρ₁ u - runReservoir T ... ρ₂ u‖_F ≤
     |cos τ|^(T - 1) ‖Tr₁(ρ₁) - Tr₁(ρ₂)‖_F` for all `T ≥ 1` and trace-1 `ρ₁, ρ₂`;
(iii) **Unique bi-infinite echo state & exact `Z₂` readout**: For all `J : ℝ`, `τ ∈ (0, π/2)`,
      `xxzEchoState J τ u` is a valid density matrix, solves the Eq. (11) recursion on every
      bi-infinite orbit `v : ℤ → [0, 1]`, is the UNIQUE bi-infinite density-matrix solution
      (Definition 3.1 ESP), has exact `Z₂` readout
      `Re(Tr((I ⊗ Z) ρ^*)) = sin²(τ) ∑_{k=0}^∞ (cos² τ)^k (1 - 2 u_k)`, and depends continuously
      on `u ∈ UnitHistory` (fading memory);
(iv) **Explicit point separation**: For every `J : ℝ` and any distinct `u ≠ v` in `UnitHistory`,
     there exists `τ ∈ (0, π/2)` separating `u` and `v` via the single-qubit `Z₂` expectation;
(v) **End-to-end Stone-Weierstrass universality**: The family of spatially multiplexed concrete
    2-qubit XXZ Eq. (11) linear Hermitian observable functionals
    `{f : C(UnitHistory, ℝ) | IsSpatiallyMultiplexedXXZFunctional f}` contains all constants,
    is closed under linear combinations and products, separates points of `UnitHistory`, and is
    uniformly dense in `C(UnitHistory, ℝ)`. -/
theorem concrete_xxz_qrc_dynamics_esp_separation_and_universality :
    (∀ J τ : ℝ, (xxzHamiltonian J).IsHermitian ∧
      (xxzUnitary J τ)ᴴ * xxzUnitary J τ = 1 ∧
      xxzUnitary J τ * (xxzUnitary J τ)ᴴ = 1 ∧
      xxzUnitary J τ = xxzUnitaryClosedForm J τ) ∧
    (∀ (J τ : ℝ), 0 < τ → τ < Real.pi / 2 →
      |Real.cos τ| < 1 ∧
      (∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
        IsCompletelyPositive (fun ρ => xxzReservoirStep J τ ρ s) ∧
        (∀ ρ, Matrix.trace (xxzReservoirStep J τ ρ s) = Matrix.trace ρ) ∧
        (∀ ρ₁ ρ₂ : Matrix Q2 Q2 ℂ, Matrix.trace ρ₁ = 1 → Matrix.trace ρ₂ = 1 →
          frobNorm (partialTraceFirst (xxzReservoirStep J τ ρ₁ s) -
            partialTraceFirst (xxzReservoirStep J τ ρ₂ s)) ≤
            |Real.cos τ| * frobNorm (partialTraceFirst ρ₁ - partialTraceFirst ρ₂))) ∧
      (∀ (T : ℕ), 1 ≤ T → ∀ (ρ₁ ρ₂ : Matrix Q2 Q2 ℂ),
        Matrix.trace ρ₁ = 1 → Matrix.trace ρ₂ = 1 →
        ∀ (u : Fin T → Set.Icc (0 : ℝ) 1),
          frobNorm (runReservoir T (xxzReservoirStep J τ) ρ₁ (fun k => (u k : ℝ)) -
            runReservoir T (xxzReservoirStep J τ) ρ₂ (fun k => (u k : ℝ))) ≤
          |Real.cos τ| ^ (T - 1) * frobNorm (partialTraceFirst ρ₁ - partialTraceFirst ρ₂))) ∧
    (∀ (J τ : ℝ), 0 < τ → τ < Real.pi / 2 →
      (∀ u : UnitHistory, IsDensityMatrix (xxzEchoState J τ u)) ∧
      (∀ (v : ℤ → Set.Icc (0 : ℝ) 1),
        let hist : ℤ → UnitHistory := fun s k => v (s - (k : ℤ))
        (∀ t : ℤ, xxzReservoirStep J τ (xxzEchoState J τ (hist t)) (v (t + 1) : ℝ) =
          xxzEchoState J τ (hist (t + 1))) ∧
        (∀ ρ : ℤ → Matrix Q2 Q2 ℂ, (∀ t, IsDensityMatrix (ρ t)) →
          (∀ t, ρ (t + 1) = xxzReservoirStep J τ (ρ t) (v (t + 1) : ℝ)) →
          ∀ t, ρ t = xxzEchoState J τ (hist t))) ∧
      (∀ u : UnitHistory,
        (Matrix.trace (kronMat pauliI pauliZ * xxzEchoState J τ u)).re =
          (Real.sin τ) ^ 2 * ∑' k : ℕ, ((Real.cos τ) ^ 2) ^ k * (1 - 2 * (u k : ℝ))) ∧
      (∀ p q : Q2, Continuous fun u : UnitHistory => xxzEchoState J τ u p q)) ∧
    (∀ (J : ℝ) (u v : UnitHistory), u ≠ v →
      ∃ τ : ℝ, 0 < τ ∧ τ < Real.pi / 2 ∧
        (Matrix.trace (kronMat pauliI pauliZ * xxzEchoState J τ u)).re ≠
          (Matrix.trace (kronMat pauliI pauliZ * xxzEchoState J τ v)).re) ∧
    (let H_QRC : Set C(UnitHistory, ℝ) := {f | IsSpatiallyMultiplexedXXZFunctional f}
     (∀ c : ℝ, ContinuousMap.const UnitHistory c ∈ H_QRC) ∧
     (∀ f ∈ H_QRC, ∀ g ∈ H_QRC, ∀ c : ℝ, f + c • g ∈ H_QRC) ∧
     (∀ f ∈ H_QRC, ∀ g ∈ H_QRC, f * g ∈ H_QRC) ∧
     (∀ u v : UnitHistory, u ≠ v → ∃ f ∈ H_QRC, f u ≠ f v) ∧
     (∀ (F : C(UnitHistory, ℝ)) (ε : ℝ), 0 < ε →
       ∃ f ∈ H_QRC, ∀ u : UnitHistory, |f u - F u| < ε)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro J τ
    exact ⟨xxzHamiltonian_isHermitian J, (xxzUnitary_unitary J τ).1,
      (xxzUnitary_unitary J τ).2, xxzUnitary_eq_closedForm J τ⟩
  · intro J τ h0 h1
    refine ⟨abs_cos_lt_one_of_Ioo h0 h1, ?_, xxzReservoirStep_full_esp_bound J τ⟩
    intro s hs0 hs1
    have hcptp := eq11_cptp_kraus_representation.{0, 0, 0, 0, 0}.2.1 (xxzUnitary J τ)
      (xxzUnitary_unitary J τ).1 s hs0 hs1
    exact ⟨hcptp.2.2.2.1, hcptp.2.2.1, xxzReducedStep_contraction J τ s hs0 hs1⟩
  · intro J τ h0 h1
    refine ⟨xxzEchoState_isDensityMatrix J h0 h1, ?_,
      xxzEchoState_Z2_expectation J h0 h1, xxzEchoState_entry_continuous J h0 h1⟩
    intro v
    dsimp only
    refine ⟨xxzEchoState_solves_orbit J h0 h1 v, ?_⟩
    intro ρ hρdm hρsol t
    let hist : ℤ → UnitHistory := fun s k => v (s - (k : ℤ))
    have hsol_star : ∀ s : ℤ,
        xxzEchoState J τ (hist (s + 1)) =
          xxzReservoirStep J τ (xxzEchoState J τ (hist s)) (v (s + 1) : ℝ) := fun s =>
      (xxzEchoState_solves_orbit J h0 h1 v s).symm
    have hfrob0 : frobNorm (ρ t - xxzEchoState J τ (hist t)) = 0 := by
      refine le_antisymm ?_ (frobNorm_nonneg _)
      have hbound : ∀ n : ℕ, frobNorm (ρ t - xxzEchoState J τ (hist t)) ≤ 2 * |Real.cos τ| ^ n := by
        intro n
        have h1' := orbit_eq_runReservoir_windowAt (xxzReservoirStep J τ) (fun s => (v s : ℝ))
          ρ hρsol t (n + 1)
        have h2' := orbit_eq_runReservoir_windowAt (xxzReservoirStep J τ) (fun s => (v s : ℝ))
          (fun s => xxzEchoState J τ (hist s)) hsol_star t (n + 1)
        rw [h1', h2']
        have hwin : windowAt (fun s => (v s : ℝ)) t (n + 1) =
            fun k => ((windowAt v t (n + 1) k : Set.Icc (0 : ℝ) 1) : ℝ) := rfl
        rw [hwin]
        have hesp := xxzReservoirStep_full_esp_bound J τ (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
          (ρ (t - ((n + 1 : ℕ) : ℤ))) (xxzEchoState J τ (hist (t - ((n + 1 : ℕ) : ℤ))))
          (hρdm _).2 (xxzEchoState_isDensityMatrix J h0 h1 _).2 (windowAt v t (n + 1))
        simp only [Nat.add_sub_cancel] at hesp
        have htr_pt : ∀ A : Matrix Q2 Q2 ℂ, Matrix.trace (partialTraceFirst A) = Matrix.trace A := by
          intro A
          simp [partialTraceFirst, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
          ring
        have hle1 : frobNorm (partialTraceFirst (ρ (t - ((n + 1 : ℕ) : ℤ)))) ≤ 1 :=
          posSemidef_two_frob_le_one (partialTraceFirst_posSemidef (hρdm _).1)
            ((htr_pt _).trans (hρdm _).2)
        have hle2 : frobNorm (partialTraceFirst (xxzEchoState J τ (hist (t - ((n + 1 : ℕ) : ℤ))))) ≤ 1 :=
          posSemidef_two_frob_le_one
            (partialTraceFirst_posSemidef (xxzEchoState_isDensityMatrix J h0 h1 _).1)
            ((htr_pt _).trans (xxzEchoState_isDensityMatrix J h0 h1 _).2)
        have hdiff2 : frobNorm (partialTraceFirst (ρ (t - ((n + 1 : ℕ) : ℤ))) -
            partialTraceFirst (xxzEchoState J τ (hist (t - ((n + 1 : ℕ) : ℤ))))) ≤ 2 := by
          linarith [frobNorm_sub_le (partialTraceFirst (ρ (t - ((n + 1 : ℕ) : ℤ))))
            (partialTraceFirst (xxzEchoState J τ (hist (t - ((n + 1 : ℕ) : ℤ)))))]
        calc
          frobNorm _ ≤ |Real.cos τ| ^ n *
              frobNorm (partialTraceFirst (ρ (t - ((n + 1 : ℕ) : ℤ))) -
                partialTraceFirst (xxzEchoState J τ (hist (t - ((n + 1 : ℕ) : ℤ))))) := hesp
          _ ≤ |Real.cos τ| ^ n * 2 := mul_le_mul_of_nonneg_left hdiff2 (pow_nonneg (abs_nonneg _) n)
          _ = 2 * |Real.cos τ| ^ n := mul_comm _ _
      have htend : Filter.Tendsto (fun n : ℕ => 2 * |Real.cos τ| ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (abs_cos_lt_one_of_Ioo h0 h1))
      exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
    exact sub_eq_zero.mp (frobNorm_eq_zero hfrob0)
  · intro J u v huv
    exact xxz_point_separation J huv
  · dsimp only
    have hconst : ∀ c : ℝ,
        IsSpatiallyMultiplexedXXZFunctional (ContinuousMap.const UnitHistory c) := by
      intro c
      refine ⟨1, fun _ => 0, fun _ => Real.pi / 4, fun _ => ⟨by positivity, by linarith [Real.pi_pos]⟩,
        (c : ℂ) • (1 : Matrix (Fin 1 → Q2) (Fin 1 → Q2) ℂ), ?_, fun u => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp
      · have htr1 : Matrix.trace (tensorProdQ2 (fun _ : Fin 1 =>
            xxzEchoState 0 (Real.pi / 4) u)) = 1 := by
          rw [tensorProdQ2_trace]
          have hdm := xxzEchoState_isDensityMatrix 0 (τ := Real.pi / 4)
            (by positivity) (by linarith [Real.pi_pos]) u
          simp [hdm.2]
        simp [Matrix.trace_smul, htr1]
    have hlin : ∀ f, IsSpatiallyMultiplexedXXZFunctional f →
        ∀ g, IsSpatiallyMultiplexedXXZFunctional g →
        ∀ c : ℝ, IsSpatiallyMultiplexedXXZFunctional (f + c • g) := by
      rintro f ⟨M₁, J₁, τ₁, hτ₁, O₁, hO₁, hf⟩ g ⟨M₂, J₂, τ₂, hτ₂, O₂, hO₂, hg⟩ c
      let J := Fin.append J₁ J₂
      let τ := Fin.append τ₁ τ₂
      have hτ : ∀ m : Fin (M₁ + M₂), 0 < τ m ∧ τ m < Real.pi / 2 := fun m =>
        Fin.addCases (fun i => by simpa [τ, Fin.append_left] using hτ₁ i)
          (fun j => by simpa [τ, Fin.append_right] using hτ₂ j) m
      let O : Matrix (Fin (M₁ + M₂) → Q2) (Fin (M₁ + M₂) → Q2) ℂ :=
        (kronMat O₁ (1 : Matrix (Fin M₂ → Q2) (Fin M₂ → Q2) ℂ) +
          (c : ℂ) • kronMat (1 : Matrix (Fin M₁ → Q2) (Fin M₁ → Q2) ℂ) O₂).submatrix
            (splitReg M₁ M₂) (splitReg M₁ M₂)
      have hO : O.IsHermitian := by
        apply Matrix.IsHermitian.submatrix
        apply Matrix.IsHermitian.add
        · exact kronMat_isHermitian hO₁ Matrix.isHermitian_one
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
            (kronMat_isHermitian Matrix.isHermitian_one hO₂).eq]
          simp
      refine ⟨M₁ + M₂, J, τ, hτ, O, hO, fun u => ?_⟩
      have happ : (fun m : Fin (M₁ + M₂) => xxzEchoState (J m) (τ m) u) =
          Fin.append (fun i => xxzEchoState (J₁ i) (τ₁ i) u)
            (fun j => xxzEchoState (J₂ j) (τ₂ j) u) := by
        funext m
        refine Fin.addCases (fun i => ?_) (fun j => ?_) m
        · simp [J, τ, Fin.append_left]
        · simp [J, τ, Fin.append_right]
      let ρ₁ := tensorProdQ2 (fun i => xxzEchoState (J₁ i) (τ₁ i) u)
      let ρ₂ := tensorProdQ2 (fun j => xxzEchoState (J₂ j) (τ₂ j) u)
      have htr₁ : Matrix.trace ρ₁ = 1 := by
        rw [tensorProdQ2_trace]
        exact Finset.prod_eq_one fun i _ =>
          (xxzEchoState_isDensityMatrix (J₁ i) (hτ₁ i).1 (hτ₁ i).2 u).2
      have htr₂ : Matrix.trace ρ₂ = 1 := by
        rw [tensorProdQ2_trace]
        exact Finset.prod_eq_one fun j _ =>
          (xxzEchoState_isDensityMatrix (J₂ j) (hτ₂ j).1 (hτ₂ j).2 u).2
      have htr_calc :
          Matrix.trace (O * tensorProdQ2 (fun m => xxzEchoState (J m) (τ m) u)) =
            Matrix.trace (O₁ * ρ₁) + (c : ℂ) * Matrix.trace (O₂ * ρ₂) := by
        rw [happ, tensorProdQ2_append]
        dsimp only [O, ρ₁, ρ₂]
        rw [trace_submatrix_mul (splitReg M₁ M₂), add_mul, Matrix.trace_add, smul_mul_assoc,
          Matrix.trace_smul, smul_eq_mul,
          sec4_spatial_multiplexing_algebra_and_readout.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2 O₁ ρ₁ 1 ρ₂,
          sec4_spatial_multiplexing_algebra_and_readout.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2 1 ρ₁ O₂ ρ₂]
        simp [htr₁, htr₂]
        rfl
      rw [htr_calc, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      simp [hf u, hg u, ρ₁, ρ₂]
    have hmul : ∀ f, IsSpatiallyMultiplexedXXZFunctional f →
        ∀ g, IsSpatiallyMultiplexedXXZFunctional g →
        IsSpatiallyMultiplexedXXZFunctional (f * g) := by
      rintro f ⟨M₁, J₁, τ₁, hτ₁, O₁, hO₁, hf⟩ g ⟨M₂, J₂, τ₂, hτ₂, O₂, hO₂, hg⟩
      let J := Fin.append J₁ J₂
      let τ := Fin.append τ₁ τ₂
      have hτ : ∀ m : Fin (M₁ + M₂), 0 < τ m ∧ τ m < Real.pi / 2 := fun m =>
        Fin.addCases (fun i => by simpa [τ, Fin.append_left] using hτ₁ i)
          (fun j => by simpa [τ, Fin.append_right] using hτ₂ j) m
      let O : Matrix (Fin (M₁ + M₂) → Q2) (Fin (M₁ + M₂) → Q2) ℂ :=
        (kronMat O₁ O₂).submatrix (splitReg M₁ M₂) (splitReg M₁ M₂)
      have hO : O.IsHermitian := (kronMat_isHermitian hO₁ hO₂).submatrix _
      refine ⟨M₁ + M₂, J, τ, hτ, O, hO, fun u => ?_⟩
      have happ : (fun m : Fin (M₁ + M₂) => xxzEchoState (J m) (τ m) u) =
          Fin.append (fun i => xxzEchoState (J₁ i) (τ₁ i) u)
            (fun j => xxzEchoState (J₂ j) (τ₂ j) u) := by
        funext m
        refine Fin.addCases (fun i => ?_) (fun j => ?_) m
        · simp [J, τ, Fin.append_left]
        · simp [J, τ, Fin.append_right]
      let ρ₁ := tensorProdQ2 (fun i => xxzEchoState (J₁ i) (τ₁ i) u)
      let ρ₂ := tensorProdQ2 (fun j => xxzEchoState (J₂ j) (τ₂ j) u)
      have hH₁ : ρ₁.IsHermitian := tensorProdQ2_isHermitian _ fun i =>
        (xxzEchoState_isDensityMatrix (J₁ i) (hτ₁ i).1 (hτ₁ i).2 u).1.1
      have hH₂ : ρ₂.IsHermitian := tensorProdQ2_isHermitian _ fun j =>
        (xxzEchoState_isDensityMatrix (J₂ j) (hτ₂ j).1 (hτ₂ j).2 u).1.1
      have htr_calc :
          Matrix.trace (O * tensorProdQ2 (fun m => xxzEchoState (J m) (τ m) u)) =
            Matrix.trace (O₁ * ρ₁) * Matrix.trace (O₂ * ρ₂) := by
        rw [happ, tensorProdQ2_append]
        dsimp only [O, ρ₁, ρ₂]
        rw [trace_submatrix_mul (splitReg M₁ M₂),
          sec4_spatial_multiplexing_algebra_and_readout.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2 O₁ ρ₁ O₂ ρ₂]
      rw [htr_calc, Complex.mul_re,
        trace_mul_im_eq_zero_of_isHermitian hO₁ hH₁,
        trace_mul_im_eq_zero_of_isHermitian hO₂ hH₂, mul_zero, sub_zero]
      simp [hf u, hg u, ρ₁, ρ₂]
    have hsep : ∀ u v : UnitHistory, u ≠ v →
        ∃ f : C(UnitHistory, ℝ), IsSpatiallyMultiplexedXXZFunctional f ∧ f u ≠ f v := by
      intro u v huv
      rcases xxz_point_separation 1 huv with ⟨τ, hτ0, hτ1, hne⟩
      let O₁ : Matrix (Fin 1 → Q2) (Fin 1 → Q2) ℂ :=
        (kronMat pauliI pauliZ).submatrix (fun a : Fin 1 → Q2 => a 0) (fun a : Fin 1 → Q2 => a 0)
      have hIZ : (kronMat pauliI pauliZ).IsHermitian := by
        apply kronMat_isHermitian
        · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.conjTranspose_apply]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]
      have hO₁ : O₁.IsHermitian := hIZ.submatrix _
      have hcont : Continuous fun w : UnitHistory =>
          (Matrix.trace (kronMat pauliI pauliZ * xxzEchoState 1 τ w)).re := by
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
          continuous_const.mul (xxzEchoState_entry_continuous 1 hτ0 hτ1 q p)
      let f : C(UnitHistory, ℝ) := ⟨_, hcont⟩
      have hf_eq : ∀ w : UnitHistory,
          f w = (Matrix.trace (O₁ * tensorProdQ2 (fun _ : Fin 1 => xxzEchoState 1 τ w))).re := by
        intro w
        let e : (Fin 1 → Q2) ≃ Q2 := Equiv.funUnique (Fin 1) Q2
        have htp : tensorProdQ2 (fun _ : Fin 1 => xxzEchoState 1 τ w) =
            (xxzEchoState 1 τ w).submatrix e e := by
          ext a b
          simp [tensorProdQ2, e]
        have hOeq : O₁ = (kronMat pauliI pauliZ).submatrix e e := rfl
        rw [htp, hOeq, trace_submatrix_mul e]
        rfl
      exact ⟨f, ⟨1, fun _ => 1, fun _ => τ, fun _ => ⟨hτ0, hτ1⟩, O₁, hO₁, hf_eq⟩, hne⟩
    refine ⟨hconst, hlin, hmul, hsep, ?_⟩
    intro F ε hε
    exact lemma2_14_thm2_15_lemma2_19_compact_history_universality.{0, 0, 0}.2.2.1
      {f | IsSpatiallyMultiplexedXXZFunctional f} hconst hlin hmul hsep F ε hε

/-! ## Section 4: Continuous-Time Spike-Train Metric Space (Def. 2.23, Lemma 2.24)
    and Liquid State Machine Universality (Theorem 3.7, `math.c002`) -/

/-- Continuous-time restricted spike train `u ∈ I_-^Δ`: a subset `u ⊆ (-∞, 0]` of spike times
with pairwise refractory separation at least `Δ` (Sec. 2.3, p. 6). -/
@[ext]
structure SpikeTrain (Δ : ℝ) where
  spikes : Set ℝ
  nonpos : ∀ s ∈ spikes, s ≤ 0
  sep : ∀ s₁ ∈ spikes, ∀ s₂ ∈ spikes, s₁ ≠ s₂ → Δ ≤ |s₁ - s₂|

/-- Two-sided continuous-time spike train `u ∈ I^Δ` on `ℝ` with refractory period `Δ`. -/
@[ext]
structure FullSpikeTrain (Δ : ℝ) where
  spikes : Set ℝ
  sep : ∀ s₁ ∈ spikes, ∀ s₂ ∈ spikes, s₁ ≠ s₂ → Δ ≤ |s₁ - s₂|

/-- Time-delayed continuous-time spike train `(u_τ)_t = u_{t - τ}` (spikes shifted by `+τ`). -/
def shiftSpikeTrain {Δ : ℝ} (τ : ℝ) (u : FullSpikeTrain Δ) : FullSpikeTrain Δ where
  spikes := (fun s => s + τ) '' u.spikes
  sep := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    have hne' : s₁ ≠ s₂ := fun h => hne (by rw [h])
    have hsub : (s₁ + τ) - (s₂ + τ) = s₁ - s₂ := by ring
    rw [hsub]
    exact u.sep s₁ hs₁ s₂ hs₂ hne'

/-- Continuous tent bump function `T^s(t) = max(0, 1 - |t - s| / r)` (Sec. 2.3, p. 7). -/
noncomputable def tentKernel (r s t : ℝ) : ℝ :=
  max 0 (1 - |t - s| / r)

/-- Effective bump half-width `r(Δ) = min (Δ / 2) 1`, satisfying `0 < r ≤ Δ / 2` and `r ≤ 1`
so `(T^s)_s = 1`, `(T^s)_t = 0` for `|t - s| ≥ 1`, and distinct spikes have disjoint supports. -/
noncomputable def spikeBumpRadius (Δ : ℝ) : ℝ :=
  min (Δ / 2) 1

/-- Smoothed continuous approximation `f^u(t) = ∑_{s ∈ u} T^s(t)` (Sec. 2.3, p. 7). -/
noncomputable def spikeSmoothed (Δ : ℝ) (u : SpikeTrain Δ) (t : ℝ) : ℝ :=
  ∑' s : ℝ, u.spikes.indicator (fun s => tentKernel (spikeBumpRadius Δ) s t) s

/-- Fading-memory continuous-time spike-train metric
`d_ω^c(u, v) = ∫_{-∞}^0 |f^u(t) - f^v(t)| e^t dt` (Definition 2.23 with `ω(t) = e^t`). -/
noncomputable def spikeDist (Δ : ℝ) (u v : SpikeTrain Δ) : ℝ :=
  ∫ t in Set.Iic (0 : ℝ), |spikeSmoothed Δ u t - spikeSmoothed Δ v t| * Real.exp t

/-- Corrected causal, time-invariant exponential-decay LSM filter (Sec. 3.2):
`(lsmFilter b u) t = ∑_{s ∈ u, s ≤ t} b(s - t) e^{s - t}`. -/
noncomputable def lsmFilter {Δ : ℝ} (b : ℝ → ℝ) (u : FullSpikeTrain Δ) (t : ℝ) : ℝ :=
  ∑' s : ℝ, (u.spikes ∩ Set.Iic t).indicator (fun s => b (s - t) * Real.exp (s - t)) s

/-- Past-dependent LSM functional `H_b(u) = ∑_{s ∈ u} b(s) e^s` on `SpikeTrain Δ`. -/
noncomputable def lsmFunctional {Δ : ℝ} (b : ℝ → ℝ) (u : SpikeTrain Δ) : ℝ :=
  ∑' s : ℝ, u.spikes.indicator (fun s => b s * Real.exp s) s

private lemma spikeBumpRadius_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < spikeBumpRadius Δ := by
  unfold spikeBumpRadius
  exact lt_min (by linarith) zero_lt_one

private lemma spikeBumpRadius_le_half {Δ : ℝ} : spikeBumpRadius Δ ≤ Δ / 2 :=
  min_le_left _ _

private lemma spikeBumpRadius_le_one {Δ : ℝ} : spikeBumpRadius Δ ≤ 1 :=
  min_le_right _ _

private lemma tentKernel_nonneg (r s t : ℝ) : 0 ≤ tentKernel r s t :=
  le_max_left _ _

private lemma tentKernel_le_one {r : ℝ} (hr : 0 < r) (s t : ℝ) : tentKernel r s t ≤ 1 := by
  unfold tentKernel
  refine max_le zero_le_one ?_
  have : 0 ≤ |t - s| / r := div_nonneg (abs_nonneg _) hr.le
  linarith

private lemma tentKernel_self (r s : ℝ) : tentKernel r s s = 1 := by
  simp [tentKernel]

private lemma tentKernel_eq_zero_of_le {r s t : ℝ} (hr : 0 < r) (h : r ≤ |t - s|) :
    tentKernel r s t = 0 := by
  unfold tentKernel
  refine max_eq_left ?_
  have h1 : 1 ≤ |t - s| / r := (one_le_div hr).mpr h
  linarith

private lemma tentKernel_lipschitz {r : ℝ} (hr : 0 < r) (s₁ s₂ t : ℝ) :
    |tentKernel r s₁ t - tentKernel r s₂ t| ≤ (1 / r) * |s₁ - s₂| := by
  unfold tentKernel
  have hmax : |max 0 (1 - |t - s₁| / r) - max 0 (1 - |t - s₂| / r)| ≤
      |(1 - |t - s₁| / r) - (1 - |t - s₂| / r)| := by
    rw [max_comm 0 (1 - |t - s₁| / r), max_comm 0 (1 - |t - s₂| / r)]
    exact abs_max_sub_max_le_abs _ _ _
  have hsub : (1 - |t - s₁| / r) - (1 - |t - s₂| / r) = (|t - s₂| - |t - s₁|) / r := by
    field_simp [hr.ne']; ring
  have habs_tri : abs (|t - s₂| - |t - s₁|) ≤ |s₁ - s₂| := by
    have h1 : (t - s₂) - (t - s₁) = s₁ - s₂ := by ring
    simpa [h1] using abs_abs_sub_abs_le_abs_sub (t - s₂) (t - s₁)
  calc
    |max 0 (1 - |t - s₁| / r) - max 0 (1 - |t - s₂| / r)|
        ≤ |(|t - s₂| - |t - s₁|) / r| := by rwa [← hsub]
    _ = abs (|t - s₂| - |t - s₁|) / r := by rw [abs_div, abs_of_pos hr]
    _ ≤ |s₁ - s₂| / r := div_le_div_of_nonneg_right habs_tri hr.le
    _ = (1 / r) * |s₁ - s₂| := by ring

private lemma spike_inter_Ici_finite {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) (a : ℝ) :
    (u.spikes ∩ Set.Ici a).Finite := by
  let f : ℝ → ℕ := fun s => Nat.floor (-s / Δ)
  have hinj : Set.InjOn f (u.spikes ∩ Set.Ici a) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    by_contra hne
    have hsep := u.sep s₁ hs₁.1 s₂ hs₂.1 hne
    have hn₁ : 0 ≤ -s₁ / Δ := div_nonneg (neg_nonneg.mpr (u.nonpos s₁ hs₁.1)) hΔ.le
    have hn₂ : 0 ≤ -s₂ / Δ := div_nonneg (neg_nonneg.mpr (u.nonpos s₂ hs₂.1)) hΔ.le
    have h1a : (f s₁ : ℝ) ≤ -s₁ / Δ := Nat.floor_le hn₁
    have h1b : -s₁ / Δ < (f s₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2a : (f s₂ : ℝ) ≤ -s₂ / Δ := Nat.floor_le hn₂
    have h2b : -s₂ / Δ < (f s₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt1 : |(-s₁ / Δ) - (-s₂ / Δ)| < 1 := by
      rw [hfeq] at h1a h1b
      rw [abs_lt]
      constructor <;> linarith
    have hdiv : |(-s₁ / Δ) - (-s₂ / Δ)| = |s₁ - s₂| / Δ := by
      have heq : (-s₁ / Δ) - (-s₂ / Δ) = -(s₁ - s₂) / Δ := by ring
      rw [heq, abs_div, abs_neg, abs_of_pos hΔ]
    rw [hdiv, div_lt_one hΔ] at hlt1
    linarith
  have hsub : f '' (u.spikes ∩ Set.Ici a) ⊆ ↑(Finset.range (Nat.floor (max 0 (-a) / Δ) + 1)) := by
    rintro _ ⟨s, ⟨hs, hsa⟩, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    have hle : -s / Δ ≤ max 0 (-a) / Δ :=
      div_le_div_of_nonneg_right (le_trans (neg_le_neg hsa) (le_max_right 0 (-a))) hΔ.le
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj

private lemma spike_inter_Icc_finite {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) (a b : ℝ) :
    (u.spikes ∩ Set.Icc a b).Finite :=
  (spike_inter_Ici_finite hΔ u a).subset fun _ hs => ⟨hs.1, hs.2.1⟩

private lemma spikeSmoothed_eq_single {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) {s t : ℝ}
    (hs : s ∈ u.spikes) (hclose : |t - s| < spikeBumpRadius Δ) :
    spikeSmoothed Δ u t = tentKernel (spikeBumpRadius Δ) s t := by
  unfold spikeSmoothed
  rw [tsum_eq_single s]
  · simp [Set.indicator_of_mem hs]
  · intro s' hs'ne
    by_cases hs' : s' ∈ u.spikes
    · rw [Set.indicator_of_mem hs']
      have hsep := u.sep s hs s' hs' (Ne.symm hs'ne)
      have htri : |s - s'| ≤ |t - s| + |t - s'| := by
        have : s - s' = -(t - s) + (t - s') := by ring
        calc
          |s - s'| = |-(t - s) + (t - s')| := by rw [this]
          _ ≤ |-(t - s)| + |t - s'| := abs_add_le _ _
          _ = |t - s| + |t - s'| := by rw [abs_neg]
      have hle : spikeBumpRadius Δ ≤ |t - s'| := by
        have hhalf : spikeBumpRadius Δ ≤ Δ / 2 := spikeBumpRadius_le_half
        linarith
      exact tentKernel_eq_zero_of_le (spikeBumpRadius_pos hΔ) hle
    · rw [Set.indicator_of_notMem hs']

private lemma spikeSmoothed_eq_zero_of_far {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) {t : ℝ}
    (hfar : ∀ s ∈ u.spikes, spikeBumpRadius Δ ≤ |t - s|) :
    spikeSmoothed Δ u t = 0 := by
  unfold spikeSmoothed
  have hz : (fun s : ℝ => u.spikes.indicator (fun s => tentKernel (spikeBumpRadius Δ) s t) s) =
      fun _ => 0 := by
    funext s
    by_cases hs : s ∈ u.spikes
    · rw [Set.indicator_of_mem hs]
      exact tentKernel_eq_zero_of_le (spikeBumpRadius_pos hΔ) (hfar s hs)
    · rw [Set.indicator_of_notMem hs]
  rw [hz, tsum_zero]

private lemma spikeSmoothed_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) (t : ℝ) :
    0 ≤ spikeSmoothed Δ u t := by
  by_cases h : ∃ s ∈ u.spikes, |t - s| < spikeBumpRadius Δ
  · rcases h with ⟨s, hs, hlt⟩
    rw [spikeSmoothed_eq_single hΔ u hs hlt]
    exact tentKernel_nonneg _ _ _
  · push Not at h
    rw [spikeSmoothed_eq_zero_of_far hΔ u h]

private lemma spikeSmoothed_le_one {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) (t : ℝ) :
    spikeSmoothed Δ u t ≤ 1 := by
  by_cases h : ∃ s ∈ u.spikes, |t - s| < spikeBumpRadius Δ
  · rcases h with ⟨s, hs, hlt⟩
    rw [spikeSmoothed_eq_single hΔ u hs hlt]
    exact tentKernel_le_one (spikeBumpRadius_pos hΔ) _ _
  · push Not at h
    rw [spikeSmoothed_eq_zero_of_far hΔ u h]
    exact zero_le_one

private lemma spikeSmoothed_eq_one_iff {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) (t : ℝ) :
    spikeSmoothed Δ u t = 1 ↔ t ∈ u.spikes := by
  constructor
  · intro h1
    by_cases h : ∃ s ∈ u.spikes, |t - s| < spikeBumpRadius Δ
    · rcases h with ⟨s, hs, hlt⟩
      rw [spikeSmoothed_eq_single hΔ u hs hlt] at h1
      have hpos := spikeBumpRadius_pos hΔ
      have hdiv0 : |t - s| / spikeBumpRadius Δ = 0 := by
        unfold tentKernel at h1
        have hlt1 : 1 - |t - s| / spikeBumpRadius Δ > 0 := by
          have : |t - s| / spikeBumpRadius Δ < 1 := (div_lt_one hpos).mpr hlt
          linarith
        rw [max_eq_right hlt1.le] at h1
        linarith
      have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hpos.ne'))
      rwa [hts]
    · push Not at h
      rw [spikeSmoothed_eq_zero_of_far hΔ u h] at h1
      norm_num at h1
  · intro ht
    rw [spikeSmoothed_eq_single hΔ u ht (by simpa using spikeBumpRadius_pos hΔ), tentKernel_self]

private lemma spikeSmoothed_continuous {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) :
    Continuous (spikeSmoothed Δ u) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let r := spikeBumpRadius Δ
  have hr : 0 < r := spikeBumpRadius_pos hΔ
  let S : Finset ℝ := (spike_inter_Icc_finite hΔ u (t₀ - 1 - r) (t₀ + 1 + r)).toFinset
  have heq : ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1),
      spikeSmoothed Δ u t = ∑ s ∈ S, tentKernel r s t := by
    intro t ht
    have hsupp : ∀ s : ℝ, s ∉ S →
        u.spikes.indicator (fun s => tentKernel r s t) s = 0 := by
      intro s hsS
      by_cases hsu : s ∈ u.spikes
      · rw [Set.indicator_of_mem hsu]
        have hnot : s ∉ u.spikes ∩ Set.Icc (t₀ - 1 - r) (t₀ + 1 + r) := by
          simpa [S] using hsS
        have hnotIcc : ¬(t₀ - 1 - r ≤ s ∧ s ≤ t₀ + 1 + r) := fun h => hnot ⟨hsu, h⟩
        have hfar : r ≤ |t - s| := by
          by_cases h1 : s < t₀ - 1 - r
          · rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
          · have h2 : t₀ + 1 + r < s := by
              push Not at h1
              by_contra hle
              push Not at hle
              exact hnotIcc ⟨h1, hle⟩
            rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
        exact tentKernel_eq_zero_of_le hr hfar
      · rw [Set.indicator_of_notMem hsu]
    unfold spikeSmoothed
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_congr rfl fun s hsS => ?_
    have hsu : s ∈ u.spikes := (Set.Finite.mem_toFinset _ |>.mp hsS).1
    rw [Set.indicator_of_mem hsu]
  have hcont_fin : Continuous (fun t : ℝ => ∑ s ∈ S, tentKernel r s t) := by
    refine continuous_finsetSum S fun s _ => ?_
    unfold tentKernel
    fun_prop
  have hnhds : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ nhds t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  exact (hcont_fin.continuousAt).congr (Filter.eventuallyEq_of_mem hnhds fun t ht => (heq t ht).symm)

private lemma spikeDist_integrand_integrable {Δ : ℝ} (hΔ : 0 < Δ) (u v : SpikeTrain Δ) :
    MeasureTheory.IntegrableOn
      (fun t => |spikeSmoothed Δ u t - spikeSmoothed Δ v t| * Real.exp t) (Set.Iic 0) := by
  have hcont : Continuous fun t => |spikeSmoothed Δ u t - spikeSmoothed Δ v t| * Real.exp t :=
    ((spikeSmoothed_continuous hΔ u).sub (spikeSmoothed_continuous hΔ v)).abs.mul Real.continuous_exp
  refine (integrableOn_exp_Iic 0).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have h01 : |spikeSmoothed Δ u t - spikeSmoothed Δ v t| ≤ 1 := by
    rw [abs_le]
    constructor <;>
      linarith [spikeSmoothed_nonneg hΔ u t, spikeSmoothed_le_one hΔ u t,
        spikeSmoothed_nonneg hΔ v t, spikeSmoothed_le_one hΔ v t]
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos t)]
  simpa using mul_le_mul_of_nonneg_right h01 (Real.exp_pos t).le

private lemma spikeDist_eq_zero {Δ : ℝ} (hΔ : 0 < Δ) {u v : SpikeTrain Δ}
    (h0 : spikeDist Δ u v = 0) : u = v := by
  have hcont : Continuous fun t => |spikeSmoothed Δ u t - spikeSmoothed Δ v t| * Real.exp t :=
    ((spikeSmoothed_continuous hΔ u).sub (spikeSmoothed_continuous hΔ v)).abs.mul Real.continuous_exp
  have hpt : ∀ t ≤ 0, spikeSmoothed Δ u t = spikeSmoothed Δ v t := by
    intro t₀ ht₀
    by_contra hne
    let g : ℝ → ℝ := fun t => |spikeSmoothed Δ u t - spikeSmoothed Δ v t| * Real.exp t
    have hgpos : 0 < g t₀ := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (Real.exp_pos t₀)
    rcases (Metric.continuousAt_iff.mp hcont.continuousAt) (g t₀ / 2) (by positivity) with
      ⟨δ, hδpos, hδ⟩
    have hsub : Set.Icc (t₀ - δ / 2) t₀ ⊆ Set.Iic 0 := fun t ht => le_trans ht.2 ht₀
    have hge : ∀ t ∈ Set.Icc (t₀ - δ / 2) t₀, g t₀ / 2 ≤ g t := by
      intro t ht
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.1]
      have hgt := hδ hdist
      rw [Real.dist_eq, abs_lt] at hgt
      linarith
    have hint_pos : 0 < ∫ t in Set.Icc (t₀ - δ / 2) t₀, g t := by
      have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ => g t₀ / 2) (Set.Icc (t₀ - δ / 2) t₀) :=
        MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have hle_int : (∫ _ in Set.Icc (t₀ - δ / 2) t₀, g t₀ / 2) ≤
          ∫ t in Set.Icc (t₀ - δ / 2) t₀, g t := by
        refine MeasureTheory.setIntegral_mono_on hconst_int
          ((spikeDist_integrand_integrable hΔ u v).mono_set hsub) measurableSet_Icc hge
      have hval : (∫ _ in Set.Icc (t₀ - δ / 2) t₀, g t₀ / 2) = (δ / 2) * (g t₀ / 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      rw [hval] at hle_int
      have hmulpos : 0 < (δ / 2) * (g t₀ / 2) := by positivity
      linarith
    have hmono : (∫ t in Set.Icc (t₀ - δ / 2) t₀, g t) ≤ spikeDist Δ u v := by
      refine MeasureTheory.setIntegral_mono_set (spikeDist_integrand_integrable hΔ u v)
        (Filter.Eventually.of_forall fun t => mul_nonneg (abs_nonneg _) (Real.exp_pos t).le)
        (Filter.Eventually.of_forall hsub)
    linarith
  ext s
  by_cases hs : s ≤ 0
  · rw [← spikeSmoothed_eq_one_iff hΔ u s, ← spikeSmoothed_eq_one_iff hΔ v s, hpt s hs]
  · constructor
    · intro h; exact absurd (u.nonpos s h) hs
    · intro h; exact absurd (v.nonpos s h) hs

/-- Metric space structure on `SpikeTrain Δ` induced by `spikeDist Δ` (Definition 2.23). -/
@[instance_reducible]
noncomputable def spikeMetricSpace {Δ : ℝ} (hΔ : 0 < Δ) : MetricSpace (SpikeTrain Δ) where
  dist := spikeDist Δ
  dist_self u := by simp [spikeDist]
  dist_comm u v := by
    simp only [spikeDist]
    congr 1
    funext t
    rw [abs_sub_comm]
  dist_triangle u v w := by
    simp only [spikeDist]
    have h1 := spikeDist_integrand_integrable hΔ u v
    have h2 := spikeDist_integrand_integrable hΔ v w
    have h3 := spikeDist_integrand_integrable hΔ u w
    calc
      ∫ t in Set.Iic (0 : ℝ), |spikeSmoothed Δ u t - spikeSmoothed Δ w t| * Real.exp t
          ≤ ∫ t in Set.Iic (0 : ℝ),
              (|spikeSmoothed Δ u t - spikeSmoothed Δ v t| * Real.exp t +
                |spikeSmoothed Δ v t - spikeSmoothed Δ w t| * Real.exp t) := by
            refine MeasureTheory.setIntegral_mono_on h3 (h1.add h2) measurableSet_Iic fun t _ => ?_
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (Real.exp_pos t).le
      _ = (∫ t in Set.Iic (0 : ℝ), |spikeSmoothed Δ u t - spikeSmoothed Δ v t| * Real.exp t) +
            (∫ t in Set.Iic (0 : ℝ), |spikeSmoothed Δ v t - spikeSmoothed Δ w t| * Real.exp t) :=
            MeasureTheory.integral_add h1 h2
  eq_of_dist_eq_zero h := by exact spikeDist_eq_zero hΔ h

private abbrev SpikeSeq (Δ : ℝ) : Type :=
  {y : UnitHistory // ∀ k : ℕ, (y (k + 1) : ℝ) ≤ Real.exp (-Δ) * (y k : ℝ)}

private lemma spikeSeq_compactSpace (Δ : ℝ) : CompactSpace (SpikeSeq Δ) := by
  have hclosed : IsClosed {y : UnitHistory |
      ∀ k : ℕ, (y (k + 1) : ℝ) ≤ Real.exp (-Δ) * (y k : ℝ)} := by
    have heq : {y : UnitHistory | ∀ k : ℕ, (y (k + 1) : ℝ) ≤ Real.exp (-Δ) * (y k : ℝ)} =
        ⋂ k : ℕ, {y : UnitHistory | (y (k + 1) : ℝ) ≤ Real.exp (-Δ) * (y k : ℝ)} := by
      ext y; simp
    rw [heq]
    refine isClosed_iInter fun k => isClosed_le ?_ ?_
    · exact continuous_subtype_val.comp (continuous_apply (k + 1))
    · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply k))
  have hcomp : IsCompact {y : UnitHistory |
      ∀ k : ℕ, (y (k + 1) : ℝ) ≤ Real.exp (-Δ) * (y k : ℝ)} :=
    hclosed.isCompact
  exact isCompact_iff_compactSpace.mp hcomp

private lemma spikeSeq_le_exp {Δ : ℝ} (y : SpikeSeq Δ) (k : ℕ) :
    (y.1 k : ℝ) ≤ Real.exp (-(k : ℝ) * Δ) := by
  induction k with
  | zero =>
    simpa using (y.1 0).2.2
  | succ k ih =>
    calc
      (y.1 (k + 1) : ℝ) ≤ Real.exp (-Δ) * (y.1 k : ℝ) := y.2 k
      _ ≤ Real.exp (-Δ) * Real.exp (-(k : ℝ) * Δ) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (-((k + 1 : ℕ) : ℝ) * Δ) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma spikeSeq_le_of_lt {Δ : ℝ} (hΔ : 0 < Δ) (y : SpikeSeq Δ) {j k : ℕ} (hjk : j < k) :
    (y.1 k : ℝ) ≤ Real.exp (-Δ) * (y.1 j : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = j + 1 + m := ⟨k - j - 1, by omega⟩
  induction m with
  | zero => simpa using y.2 j
  | succ m ih =>
    have hexp_le : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      (y.1 (j + 1 + (m + 1)) : ℝ) ≤ Real.exp (-Δ) * (y.1 (j + 1 + m) : ℝ) := y.2 (j + 1 + m)
      _ ≤ 1 * (y.1 (j + 1 + m) : ℝ) := mul_le_mul_of_nonneg_right hexp_le (y.1 _).2.1
      _ = (y.1 (j + 1 + m) : ℝ) := one_mul _
      _ ≤ Real.exp (-Δ) * (y.1 j : ℝ) := ih (by omega)

private noncomputable def toSpikeTrain {Δ : ℝ} (hΔ : 0 < Δ) (y : SpikeSeq Δ) : SpikeTrain Δ where
  spikes := {s : ℝ | ∃ k : ℕ, 0 < (y.1 k : ℝ) ∧ s = Real.log (y.1 k : ℝ)}
  nonpos := by
    rintro s ⟨k, hkpos, rfl⟩
    exact Real.log_nonpos hkpos.le (y.1 k).2.2
  sep := by
    rintro s₁ ⟨k₁, hk₁, rfl⟩ s₂ ⟨k₂, hk₂, rfl⟩ hne
    have hk_ne : k₁ ≠ k₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hle := spikeSeq_le_of_lt hΔ y hlt
      have hlog : Real.log (y.1 k₂ : ℝ) ≤ -Δ + Real.log (y.1 k₁ : ℝ) := by
        calc
          Real.log (y.1 k₂ : ℝ) ≤ Real.log (Real.exp (-Δ) * (y.1 k₁ : ℝ)) :=
            Real.log_le_log hk₂ hle
          _ = -Δ + Real.log (y.1 k₁ : ℝ) := by
            rw [Real.log_mul (Real.exp_pos _).ne' hk₁.ne', Real.log_exp]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle := spikeSeq_le_of_lt hΔ y hgt
      have hlog : Real.log (y.1 k₁ : ℝ) ≤ -Δ + Real.log (y.1 k₂ : ℝ) := by
        calc
          Real.log (y.1 k₁ : ℝ) ≤ Real.log (Real.exp (-Δ) * (y.1 k₂ : ℝ)) :=
            Real.log_le_log hk₁ hle
          _ = -Δ + Real.log (y.1 k₂ : ℝ) := by
            rw [Real.log_mul (Real.exp_pos _).ne' hk₂.ne', Real.log_exp]
      rw [abs_of_nonpos (by linarith)]
      linarith

private noncomputable def remSet {Δ : ℝ} (u : SpikeTrain Δ) : ℕ → Set ℝ
  | 0 => Real.exp '' u.spikes
  | k + 1 => remSet u k \ {sSup (remSet u k)}

private noncomputable def valSeq {Δ : ℝ} (u : SpikeTrain Δ) (k : ℕ) : ℝ :=
  open Classical in
  if (remSet u k).Nonempty then sSup (remSet u k) else 0

private lemma remSet_subset {Δ : ℝ} (u : SpikeTrain Δ) (k : ℕ) :
    remSet u k ⊆ Real.exp '' u.spikes := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact Set.sdiff_subset.trans ih

private lemma exists_max_of_subset_expSet {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ)
    {S : Set ℝ} (hS : S ⊆ Real.exp '' u.spikes) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≤ m := by
  rcases hne with ⟨a, ha⟩
  rcases hS ha with ⟨s₀, _, rfl⟩
  have hfin_u : (u.spikes ∩ Set.Ici s₀).Finite := spike_inter_Ici_finite hΔ u s₀
  have hsub : S ∩ Set.Ici (Real.exp s₀) ⊆ Real.exp '' (u.spikes ∩ Set.Ici s₀) := by
    rintro x ⟨hxS, hxa⟩
    rcases hS hxS with ⟨s, hsu, rfl⟩
    exact ⟨s, ⟨hsu, Real.exp_le_exp.mp hxa⟩, rfl⟩
  have hfin : (S ∩ Set.Ici (Real.exp s₀)).Finite := (hfin_u.image Real.exp).subset hsub
  have hne' : hfin.toFinset.Nonempty := ⟨Real.exp s₀, hfin.mem_toFinset.mpr ⟨ha, le_rfl⟩⟩
  let m := hfin.toFinset.max' hne'
  have hm_mem : m ∈ S ∩ Set.Ici (Real.exp s₀) := hfin.mem_toFinset.mp (Finset.max'_mem _ hne')
  refine ⟨m, hm_mem.1, fun x hx => ?_⟩
  by_cases hxa : Real.exp s₀ ≤ x
  · exact Finset.le_max' _ x (hfin.mem_toFinset.mpr ⟨hx, hxa⟩)
  · exact le_trans (le_of_not_ge hxa) hm_mem.2

private lemma sSup_mem_of_subset_expSet {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ)
    {S : Set ℝ} (hS : S ⊆ Real.exp '' u.spikes) (hne : S.Nonempty) :
    sSup S ∈ S ∧ ∀ x ∈ S, x ≤ sSup S := by
  rcases exists_max_of_subset_expSet hΔ u hS hne with ⟨m, hmS, hmmax⟩
  have heq : sSup S = m := IsGreatest.csSup_eq ⟨hmS, hmmax⟩
  rw [heq]
  exact ⟨hmS, hmmax⟩

private noncomputable def fromSpikeTrain {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) : SpikeSeq Δ where
  val k := ⟨valSeq u k, by
    classical
    unfold valSeq
    by_cases hne : (remSet u k).Nonempty
    · rw [ite_eq_left_iff.mpr fun h => absurd hne h]
      have hmem := (sSup_mem_of_subset_expSet hΔ u (remSet_subset u k) hne).1
      rcases remSet_subset u k hmem with ⟨s, hsu, heq⟩
      rw [← heq]
      exact ⟨(Real.exp_pos s).le, Real.exp_le_one_iff.mpr (u.nonpos s hsu)⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      exact ⟨le_rfl, zero_le_one⟩⟩
  property k := by
    classical
    dsimp only
    unfold valSeq
    by_cases h1 : (remSet u (k + 1)).Nonempty
    · have h0 : (remSet u k).Nonempty := by
        rcases h1 with ⟨x, hx⟩; exact ⟨x, hx.1⟩
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h,
        ite_eq_left_iff.mpr fun h => absurd h0 h]
      have hm0 := sSup_mem_of_subset_expSet hΔ u (remSet_subset u k) h0
      have hm1 := sSup_mem_of_subset_expSet hΔ u (remSet_subset u (k + 1)) h1
      have hmem1 : sSup (remSet u (k + 1)) ∈ remSet u k ∧
          sSup (remSet u (k + 1)) ≠ sSup (remSet u k) := by
        simpa [remSet] using hm1.1
      have hlt : sSup (remSet u (k + 1)) < sSup (remSet u k) :=
        lt_of_le_of_ne (hm0.2 _ hmem1.1) hmem1.2
      rcases remSet_subset u k hm0.1 with ⟨s₀, hs₀, heq₀⟩
      rcases remSet_subset u k hmem1.1 with ⟨s₁, hs₁, heq₁⟩
      rw [← heq₀, ← heq₁] at hlt ⊢
      have hs_lt : s₁ < s₀ := Real.exp_lt_exp.mp hlt
      have hsep := u.sep s₀ hs₀ s₁ hs₁ (ne_of_gt hs_lt)
      rw [abs_of_pos (sub_pos.mpr hs_lt)] at hsep
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      by_cases h0 : (remSet u k).Nonempty
      · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
        have hm0 := (sSup_mem_of_subset_expSet hΔ u (remSet_subset u k) h0).1
        rcases remSet_subset u k hm0 with ⟨s₀, _, heq₀⟩
        rw [← heq₀]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      · rw [ite_eq_right_iff.mpr fun h => absurd h h0, mul_zero]

private lemma toSpikeTrain_fromSpikeTrain {Δ : ℝ} (hΔ : 0 < Δ) (u : SpikeTrain Δ) :
    toSpikeTrain hΔ (fromSpikeTrain hΔ u) = u := by
  classical
  ext s
  constructor
  · rintro ⟨k, hkpos, rfl⟩
    dsimp only [fromSpikeTrain, valSeq] at hkpos ⊢
    by_cases hne : (remSet u k).Nonempty
    · rw [ite_eq_left_iff.mpr fun h => absurd hne h]
      have hmem := (sSup_mem_of_subset_expSet hΔ u (remSet_subset u k) hne).1
      rcases remSet_subset u k hmem with ⟨s₀, hs₀, heq⟩
      rw [← heq, Real.log_exp]
      exact hs₀
    · rw [ite_eq_right_iff.mpr fun h => absurd h hne] at hkpos
      linarith
  · intro hs
    have hnot_all : ¬∀ k : ℕ, Real.exp s ∈ remSet u k := by
      intro hall
      have hbound : ∀ k : ℕ, Real.exp s ≤ Real.exp (-(k : ℝ) * Δ) := by
        intro k
        have hne : (remSet u k).Nonempty := ⟨Real.exp s, hall k⟩
        have hle1 : Real.exp s ≤ valSeq u k := by
          unfold valSeq
          rw [ite_eq_left_iff.mpr fun h => absurd hne h]
          exact (sSup_mem_of_subset_expSet hΔ u (remSet_subset u k) hne).2 _ (hall k)
        exact hle1.trans (spikeSeq_le_exp (fromSpikeTrain hΔ u) k)
      obtain ⟨k, hk⟩ := exists_nat_gt (-s / Δ)
      have hlt : -(k : ℝ) * Δ < s := by
        have := (div_lt_iff₀ hΔ).mp hk
        linarith
      have hexp_lt : Real.exp (-(k : ℝ) * Δ) < Real.exp s := Real.exp_lt_exp.mpr hlt
      linarith [hbound k]
    push Not at hnot_all
    classical
    let k₀ := Nat.find hnot_all
    have hk₀_out : Real.exp s ∉ remSet u k₀ := Nat.find_spec hnot_all
    cases hk₀_eq : k₀ with
    | zero =>
      rw [hk₀_eq] at hk₀_out
      exact absurd ⟨s, hs, rfl⟩ hk₀_out
    | succ k =>
      have hk_in : Real.exp s ∈ remSet u k :=
        not_not.mp (Nat.find_min hnot_all (by omega))
      rw [hk₀_eq] at hk₀_out
      have heq : Real.exp s = sSup (remSet u k) := by
        by_contra hne
        exact hk₀_out ⟨hk_in, hne⟩
      have hne_k : (remSet u k).Nonempty := ⟨Real.exp s, hk_in⟩
      refine ⟨k, ?_, ?_⟩
      · show 0 < valSeq u k
        unfold valSeq
        rw [ite_eq_left_iff.mpr fun h => absurd hne_k h, ← heq]
        exact Real.exp_pos s
      · show s = Real.log (valSeq u k)
        unfold valSeq
        rw [ite_eq_left_iff.mpr fun h => absurd hne_k h, ← heq, Real.log_exp]

private lemma remSet_toSpikeTrain {Δ : ℝ} (hΔ : 0 < Δ) (y : SpikeSeq Δ) (k : ℕ) :
    remSet (toSpikeTrain hΔ y) k = {r : ℝ | ∃ j ≥ k, 0 < (y.1 j : ℝ) ∧ r = (y.1 j : ℝ)} := by
  induction k with
  | zero =>
    ext r
    simp only [remSet, toSpikeTrain, Set.mem_image, Set.mem_ofPred_eq, Nat.zero_le, true_and]
    constructor
    · rintro ⟨s, ⟨j, hjpos, rfl⟩, rfl⟩
      exact ⟨j, hjpos, Real.exp_log hjpos⟩
    · rintro ⟨j, hjpos, rfl⟩
      exact ⟨Real.log (y.1 j : ℝ), ⟨j, hjpos, rfl⟩, Real.exp_log hjpos⟩
  | succ k ih =>
    simp only [remSet, ih]
    by_cases hk : 0 < (y.1 k : ℝ)
    · have hmax : IsGreatest {r : ℝ | ∃ j ≥ k, 0 < (y.1 j : ℝ) ∧ r = (y.1 j : ℝ)} (y.1 k : ℝ) := by
        refine ⟨⟨k, le_rfl, hk, rfl⟩, ?_⟩
        rintro _ ⟨j, hjk, _, rfl⟩
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact le_rfl
        · have hle := spikeSeq_le_of_lt hΔ y hlt
          have hexp_le : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact hle.trans (by nlinarith [(y.1 k).2.1])
      rw [hmax.csSup_eq]
      ext r
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨j, hjk, hjpos, rfl⟩, hne⟩
        have hlt : k < j := lt_of_le_of_ne hjk (fun h => hne (by rw [h]))
        exact ⟨j, hlt, hjpos, rfl⟩
      · rintro ⟨j, hjk, hjpos, rfl⟩
        refine ⟨⟨j, Nat.le_of_succ_le hjk, hjpos, rfl⟩, ?_⟩
        have hle := spikeSeq_le_of_lt hΔ y hjk
        have hexp_lt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        exact ne_of_lt (lt_of_le_of_lt hle (by nlinarith))
    · have hk0 : (y.1 k : ℝ) = 0 := le_antisymm (le_of_not_gt hk) (y.1 k).2.1
      have hall0 : ∀ j ≥ k, (y.1 j : ℝ) = 0 := by
        intro j hjk
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact hk0
        · have hle := spikeSeq_le_of_lt hΔ y hlt
          rw [hk0, mul_zero] at hle
          exact le_antisymm hle (y.1 j).2.1
      ext r
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨j, hjk, hjpos, _⟩, _⟩
        linarith [hall0 j hjk]
      · rintro ⟨j, hjk, hjpos, _⟩
        linarith [hall0 j (Nat.le_of_succ_le hjk)]

private lemma fromSpikeTrain_toSpikeTrain {Δ : ℝ} (hΔ : 0 < Δ) (y : SpikeSeq Δ) :
    fromSpikeTrain hΔ (toSpikeTrain hΔ y) = y := by
  classical
  ext k
  change valSeq (toSpikeTrain hΔ y) k = (y.1 k : ℝ)
  unfold valSeq
  rw [remSet_toSpikeTrain hΔ y k]
  by_cases hk : 0 < (y.1 k : ℝ)
  · have hmax : IsGreatest {r : ℝ | ∃ j ≥ k, 0 < (y.1 j : ℝ) ∧ r = (y.1 j : ℝ)} (y.1 k : ℝ) := by
      refine ⟨⟨k, le_rfl, hk, rfl⟩, ?_⟩
      rintro _ ⟨j, hjk, _, rfl⟩
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · have hle := spikeSeq_le_of_lt hΔ y hlt
        have hexp_le : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact hle.trans (by nlinarith [(y.1 k).2.1])
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨(y.1 k : ℝ), hmax.1⟩ h), hmax.csSup_eq]
  · have hk0 : (y.1 k : ℝ) = 0 := le_antisymm (le_of_not_gt hk) (y.1 k).2.1
    have hempty : ¬({r : ℝ | ∃ j ≥ k, 0 < (y.1 j : ℝ) ∧ r = (y.1 j : ℝ)}).Nonempty := by
      rintro ⟨_, j, hjk, hjpos, _⟩
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · linarith
      · have hle := spikeSeq_le_of_lt hΔ y hlt
        rw [hk0, mul_zero] at hle
        linarith
    rw [ite_eq_right_iff.mpr (fun h => absurd h hempty), hk0]

private noncomputable def bumpAt (r a t : ℝ) : ℝ :=
  if 0 < a then tentKernel r (Real.log a) t else 0

private lemma bumpAt_integral_le {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) :
    ∫ t in Set.Iic (0 : ℝ), bumpAt r a t * Real.exp t ≤ Real.exp r * a := by
  by_cases ha : 0 < a
  · have hcont : Continuous fun t => bumpAt r a t * Real.exp t := by
      have : (fun t => bumpAt r a t * Real.exp t) =
          fun t => tentKernel r (Real.log a) t * Real.exp t := by
        funext t; simp [bumpAt, ha]
      rw [this]
      unfold tentKernel
      fun_prop
    have hint1 : MeasureTheory.IntegrableOn (fun t => bumpAt r a t * Real.exp t) (Set.Iic 0) := by
      refine (integrableOn_exp_Iic 0).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      simp only [bumpAt, ha, ↓reduceIte, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (tentKernel_nonneg r (Real.log a) t), abs_of_pos (Real.exp_pos t)]
      simpa using mul_le_mul_of_nonneg_right (tentKernel_le_one hr (Real.log a) t) (Real.exp_pos t).le
    let b := min (0 : ℝ) (Real.log a + r)
    have hsub : Set.Iic b ⊆ Set.Iic (0 : ℝ) := Set.Iic_subset_Iic.mpr (min_le_left _ _)
    have hzero : ∀ t ∈ Set.Iic (0 : ℝ), t ∉ Set.Iic b → bumpAt r a t * Real.exp t = 0 := by
      intro t ht hnb
      have hgt : Real.log a + r < t := by
        simp only [b, Set.mem_Iic, le_min_iff, not_and_or, not_le] at hnb
        rcases hnb with h | h
        · exact absurd ht (not_le.mpr h)
        · exact h
      have hfar : r ≤ |t - Real.log a| := by
        rw [abs_of_pos (by linarith)]; linarith
      simp [bumpAt, ha, tentKernel_eq_zero_of_le hr hfar]
    have hsplit : (∫ t in Set.Iic (0 : ℝ), bumpAt r a t * Real.exp t) =
        ∫ t in Set.Iic b, bumpAt r a t * Real.exp t := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iic,
        ← MeasureTheory.integral_indicator measurableSet_Iic]
      congr 1
      funext t
      by_cases ht : t ∈ Set.Iic (0 : ℝ)
      · by_cases htb : t ∈ Set.Iic b
        · simp [ht, htb]
        · simp [ht, htb, hzero t ht htb]
      · have htb : t ∉ Set.Iic b := fun h => ht (hsub h)
        simp [ht, htb]
    rw [hsplit]
    calc
      ∫ t in Set.Iic b, bumpAt r a t * Real.exp t
          ≤ ∫ t in Set.Iic b, Real.exp t := by
            refine MeasureTheory.setIntegral_mono_on (hint1.mono_set hsub)
              (integrableOn_exp_Iic b) measurableSet_Iic fun t _ => ?_
            simp only [bumpAt, ha, ↓reduceIte]
            simpa using mul_le_mul_of_nonneg_right (tentKernel_le_one hr (Real.log a) t)
              (Real.exp_pos t).le
      _ = Real.exp b := integral_exp_Iic b
      _ ≤ Real.exp (Real.log a + r) := Real.exp_le_exp.mpr (min_le_right _ _)
      _ = Real.exp r * a := by rw [Real.exp_add, Real.exp_log ha, mul_comm]
  · have ha' : a = 0 := le_antisymm (le_of_not_gt ha) ha0
    simp [bumpAt, ha']

private lemma bumpAt_diff_integral_lipschitz {r a b : ℝ} (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ t in Set.Iic (0 : ℝ), |bumpAt r a t - bumpAt r b t| * Real.exp t ≤
      Real.exp r * max 3 (2 / r) * |a - b| := by
  have hordered : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      ∫ t in Set.Iic (0 : ℝ), |bumpAt r x t - bumpAt r y t| * Real.exp t ≤
        Real.exp r * max 3 (2 / r) * (y - x) := by
    intro x y hx0 hxy hy1
    have hint_single : ∀ c : ℝ, 0 ≤ c →
        MeasureTheory.IntegrableOn (fun t => bumpAt r c t * Real.exp t) (Set.Iic 0) := by
      intro c _
      by_cases hc : 0 < c
      · have hcont : Continuous fun t => bumpAt r c t * Real.exp t := by
          have : (fun t => bumpAt r c t * Real.exp t) =
              fun t => tentKernel r (Real.log c) t * Real.exp t := by
            funext t; simp [bumpAt, hc]
          rw [this]; unfold tentKernel; fun_prop
        refine (integrableOn_exp_Iic 0).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        simp only [bumpAt, hc, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (tentKernel_nonneg r (Real.log c) t), abs_of_pos (Real.exp_pos t)]
        simpa using mul_le_mul_of_nonneg_right (tentKernel_le_one hr (Real.log c) t) (Real.exp_pos t).le
      · have : (fun t => bumpAt r c t * Real.exp t) = fun _ => 0 := by
          funext t; simp [bumpAt, hc]
        rw [this]
        exact MeasureTheory.integrableOn_zero
    have hint_diff :
        MeasureTheory.IntegrableOn (fun t => |bumpAt r x t - bumpAt r y t| * Real.exp t)
          (Set.Iic 0) := by
      have hcont : Continuous fun t => |bumpAt r x t - bumpAt r y t| * Real.exp t := by
        have hc : ∀ c : ℝ, Continuous fun t => bumpAt r c t := fun c => by
          by_cases h : 0 < c
          · simp only [bumpAt, h, ↓reduceIte]; unfold tentKernel; fun_prop
          · simp only [bumpAt, h, ↓reduceIte]; exact continuous_const
        exact ((hc x).sub (hc y)).abs.mul Real.continuous_exp
      refine (integrableOn_exp_Iic 0).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      have h01 : |bumpAt r x t - bumpAt r y t| ≤ 1 := by
        have hbnd : ∀ c : ℝ, 0 ≤ bumpAt r c t ∧ bumpAt r c t ≤ 1 := fun c => by
          by_cases h : 0 < c
          · simp only [bumpAt, h, ↓reduceIte]; exact ⟨tentKernel_nonneg _ _ _, tentKernel_le_one hr _ _⟩
          · simp only [bumpAt, h, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
        rw [abs_le]
        constructor <;> linarith [(hbnd x).1, (hbnd x).2, (hbnd y).1, (hbnd y).2]
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos t)]
      simpa using mul_le_mul_of_nonneg_right h01 (Real.exp_pos t).le
    by_cases hhalf : x ≤ y / 2
    · have htri : ∫ t in Set.Iic (0 : ℝ), |bumpAt r x t - bumpAt r y t| * Real.exp t ≤
          (∫ t in Set.Iic (0 : ℝ), bumpAt r x t * Real.exp t) +
          (∫ t in Set.Iic (0 : ℝ), bumpAt r y t * Real.exp t) := by
        rw [← MeasureTheory.integral_add (hint_single x hx0) (hint_single y (hx0.trans hxy))]
        refine MeasureTheory.setIntegral_mono_on hint_diff
          ((hint_single x hx0).add (hint_single y (hx0.trans hxy))) measurableSet_Iic fun t _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos t).le
        have hnn : ∀ c : ℝ, 0 ≤ bumpAt r c t := fun c => by
          by_cases h : 0 < c
          · simp only [bumpAt, h, ↓reduceIte]; exact tentKernel_nonneg _ _ _
          · simp only [bumpAt, h, ↓reduceIte]; exact le_rfl
        rw [abs_le]
        constructor <;> linarith [hnn x, hnn y]
      have hsum_le : x + y ≤ 3 * (y - x) := by linarith
      calc
        ∫ t in Set.Iic (0 : ℝ), |bumpAt r x t - bumpAt r y t| * Real.exp t
            ≤ Real.exp r * x + Real.exp r * y :=
              htri.trans (add_le_add (bumpAt_integral_le hr hx0 (hxy.trans hy1))
                (bumpAt_integral_le hr (hx0.trans hxy) hy1))
        _ = Real.exp r * (x + y) := by ring
        _ ≤ Real.exp r * (3 * (y - x)) := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos r).le
        _ ≤ Real.exp r * (max 3 (2 / r) * (y - x)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos r).le
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ = Real.exp r * max 3 (2 / r) * (y - x) := by ring
    · push Not at hhalf
      have hxpos : 0 < x := by linarith
      have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
      let c := min (0 : ℝ) (Real.log y + r)
      have hsub : Set.Iic c ⊆ Set.Iic (0 : ℝ) := Set.Iic_subset_Iic.mpr (min_le_left _ _)
      have hzero : ∀ t ∈ Set.Iic (0 : ℝ), t ∉ Set.Iic c →
          |bumpAt r x t - bumpAt r y t| * Real.exp t = 0 := by
        intro t ht hnc
        have hgt : Real.log y + r < t := by
          simp only [c, Set.mem_Iic, le_min_iff, not_and_or, not_le] at hnc
          rcases hnc with h | h
          · exact absurd ht (not_le.mpr h)
          · exact h
        have hlogy : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy
        have hfarx : r ≤ |t - Real.log x| := by rw [abs_of_pos (by linarith)]; linarith
        have hfary : r ≤ |t - Real.log y| := by rw [abs_of_pos (by linarith)]; linarith
        simp [bumpAt, hxpos, hypos, tentKernel_eq_zero_of_le hr hfarx,
          tentKernel_eq_zero_of_le hr hfary]
      have hsplit : (∫ t in Set.Iic (0 : ℝ), |bumpAt r x t - bumpAt r y t| * Real.exp t) =
          ∫ t in Set.Iic c, |bumpAt r x t - bumpAt r y t| * Real.exp t := by
        rw [← MeasureTheory.integral_indicator measurableSet_Iic,
          ← MeasureTheory.integral_indicator measurableSet_Iic]
        congr 1; funext t
        by_cases ht : t ∈ Set.Iic (0 : ℝ)
        · by_cases htc : t ∈ Set.Iic c
          · simp [ht, htc]
          · simp [ht, htc, hzero t ht htc]
        · have htc : t ∉ Set.Iic c := fun h => ht (hsub h)
          simp [ht, htc]
      have hlip_pt : ∀ t : ℝ, |bumpAt r x t - bumpAt r y t| ≤ (1 / r) * Real.log (y / x) := by
        intro t
        simp only [bumpAt, hxpos, hypos, ↓reduceIte]
        have h1 := tentKernel_lipschitz hr (Real.log x) (Real.log y) t
        have hlog : |Real.log x - Real.log y| = Real.log (y / x) := by
          rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hxpos hxy)), neg_sub,
            ← Real.log_div hypos.ne' hxpos.ne']
        rwa [hlog] at h1
      have hlog_le : y * Real.log (y / x) ≤ 2 * (y - x) := by
        have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
        have h2 : y * (y / x - 1) = (y / x) * (y - x) := by field_simp [hxpos.ne']
        have h3 : y / x ≤ 2 := (div_le_iff₀ hxpos).mpr (by linarith)
        calc
          y * Real.log (y / x) ≤ y * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hypos.le
          _ = (y / x) * (y - x) := h2
          _ ≤ 2 * (y - x) := mul_le_mul_of_nonneg_right h3 (by linarith)
      rw [hsplit]
      calc
        ∫ t in Set.Iic c, |bumpAt r x t - bumpAt r y t| * Real.exp t
            ≤ ∫ t in Set.Iic c, ((1 / r) * Real.log (y / x)) * Real.exp t := by
              refine MeasureTheory.setIntegral_mono_on (hint_diff.mono_set hsub)
                ((integrableOn_exp_Iic c).const_mul _) measurableSet_Iic fun t _ =>
                  mul_le_mul_of_nonneg_right (hlip_pt t) (Real.exp_pos t).le
        _ = ((1 / r) * Real.log (y / x)) * Real.exp c := by
              rw [MeasureTheory.integral_const_mul, integral_exp_Iic c]
        _ ≤ ((1 / r) * Real.log (y / x)) * Real.exp (Real.log y + r) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_right _ _)) ?_
              exact mul_nonneg (by positivity)
                (Real.log_nonneg ((one_le_div hxpos).mpr hxy))
        _ = (Real.exp r / r) * (y * Real.log (y / x)) := by
              rw [Real.exp_add, Real.exp_log hypos]; ring
        _ ≤ (Real.exp r / r) * (2 * (y - x)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = Real.exp r * (2 / r) * (y - x) := by ring
        _ ≤ Real.exp r * max 3 (2 / r) * (y - x) := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos r).le
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hordered a b ha0 hab hb1
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa [abs_sub_comm] using hordered b a hb0 hba ha1

private lemma spikeSmoothed_toSpikeTrain_tail {Δ : ℝ} (hΔ : 0 < Δ) (y : SpikeSeq Δ)
    (N : ℕ) {t : ℝ} (ht : -(N : ℝ) * Δ + spikeBumpRadius Δ < t) :
    spikeSmoothed Δ (toSpikeTrain hΔ y) t =
      ∑ k ∈ Finset.range N, bumpAt (spikeBumpRadius Δ) (y.1 k : ℝ) t := by
  let r := spikeBumpRadius Δ
  have hr : 0 < r := spikeBumpRadius_pos hΔ
  have hzero_ge : ∀ k : ℕ, N ≤ k → bumpAt r (y.1 k : ℝ) t = 0 := by
    intro k hk
    by_cases hpos : 0 < (y.1 k : ℝ)
    · simp only [bumpAt, hpos, ↓reduceIte]
      have hlog : Real.log (y.1 k : ℝ) ≤ -(k : ℝ) * Δ := by
        calc
          Real.log (y.1 k : ℝ) ≤ Real.log (Real.exp (-(k : ℝ) * Δ)) :=
            Real.log_le_log hpos (spikeSeq_le_exp y k)
          _ = -(k : ℝ) * Δ := Real.log_exp _
      have hk_le : -(k : ℝ) * Δ ≤ -(N : ℝ) * Δ := by
        have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        nlinarith
      have hfar : r ≤ |t - Real.log (y.1 k : ℝ)| := by
        rw [abs_of_pos (by linarith)]; linarith
      exact tentKernel_eq_zero_of_le hr hfar
    · simp [bumpAt, hpos]
  by_cases hclose : ∃ s ∈ (toSpikeTrain hΔ y).spikes, |t - s| < r
  · rcases hclose with ⟨s, ⟨k, hkpos, rfl⟩, hlt⟩
    rw [spikeSmoothed_eq_single hΔ (toSpikeTrain hΔ y) ⟨k, hkpos, rfl⟩ hlt]
    have hkN : k < N := by
      by_contra hge
      push Not at hge
      have hz := hzero_ge k hge
      simp only [bumpAt, hkpos, ↓reduceIte] at hz
      have hpos_val : 0 < tentKernel r (Real.log (y.1 k : ℝ)) t := by
        unfold tentKernel
        have h1 : |t - Real.log (y.1 k : ℝ)| / r < 1 := (div_lt_one hr).mpr hlt
        exact lt_max_of_lt_right (by linarith)
      linarith
    rw [Finset.sum_eq_single k]
    · simp [bumpAt, hkpos]
    · intro j _ hjk
      by_cases hjpos : 0 < (y.1 j : ℝ)
      · simp only [bumpAt, hjpos, ↓reduceIte]
        have hne_s : Real.log (y.1 j : ℝ) ≠ Real.log (y.1 k : ℝ) := by
          intro heq
          have hyeq : (y.1 j : ℝ) = (y.1 k : ℝ) := by
            rw [← Real.exp_log hjpos, ← Real.exp_log hkpos, heq]
          rcases lt_or_gt_of_ne hjk with h1 | h2
          · have := spikeSeq_le_of_lt hΔ y h1
            have hexp_lt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            nlinarith
          · have := spikeSeq_le_of_lt hΔ y h2
            have hexp_lt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            nlinarith
        have hsep := (toSpikeTrain hΔ y).sep _ ⟨j, hjpos, rfl⟩ _ ⟨k, hkpos, rfl⟩ hne_s
        have htri : |Real.log (y.1 j : ℝ) - Real.log (y.1 k : ℝ)| ≤
            |t - Real.log (y.1 j : ℝ)| + |t - Real.log (y.1 k : ℝ)| := by
          have : Real.log (y.1 j : ℝ) - Real.log (y.1 k : ℝ) =
              -(t - Real.log (y.1 j : ℝ)) + (t - Real.log (y.1 k : ℝ)) := by ring
          calc
            |Real.log (y.1 j : ℝ) - Real.log (y.1 k : ℝ)|
                = |-(t - Real.log (y.1 j : ℝ)) + (t - Real.log (y.1 k : ℝ))| := by rw [this]
            _ ≤ |-(t - Real.log (y.1 j : ℝ))| + |t - Real.log (y.1 k : ℝ)| := abs_add_le _ _
            _ = |t - Real.log (y.1 j : ℝ)| + |t - Real.log (y.1 k : ℝ)| := by rw [abs_neg]
        have hfar : r ≤ |t - Real.log (y.1 j : ℝ)| := by
          have hhalf : r ≤ Δ / 2 := spikeBumpRadius_le_half
          linarith
        exact tentKernel_eq_zero_of_le hr hfar
      · simp [bumpAt, hjpos]
    · intro hkmem; exact absurd (Finset.mem_range.mpr hkN) hkmem
  · push Not at hclose
    rw [spikeSmoothed_eq_zero_of_far hΔ (toSpikeTrain hΔ y) hclose]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkpos : 0 < (y.1 k : ℝ)
    · simp only [bumpAt, hkpos, ↓reduceIte]
      exact tentKernel_eq_zero_of_le hr (hclose _ ⟨k, hkpos, rfl⟩)
    · simp [bumpAt, hkpos]

private lemma toSpikeTrain_continuous {Δ : ℝ} (hΔ : 0 < Δ) :
    letI : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
    Continuous (toSpikeTrain hΔ) := by
  let : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
  let r := spikeBumpRadius Δ
  have hr : 0 < r := spikeBumpRadius_pos hΔ
  let Cr : ℝ := Real.exp r * max 3 (2 / r)
  have hCr_pos : 0 < Cr := by
    have h1 : 0 < Real.exp r := Real.exp_pos r
    have h2 : (0 : ℝ) < max 3 (2 / r) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact mul_pos h1 h2
  have hdist_le : ∀ (N : ℕ) (y z : SpikeSeq Δ),
      spikeDist Δ (toSpikeTrain hΔ y) (toSpikeTrain hΔ z) ≤
        Cr * (∑ k ∈ Finset.range N, |(y.1 k : ℝ) - (z.1 k : ℝ)|) +
          Real.exp (r - (N : ℝ) * Δ) := by
    intro N y z
    let tailSet : Set ℝ := Set.Iic (-(N : ℝ) * Δ + r)
    have hterm_int : ∀ k ∈ Finset.range N,
        MeasureTheory.IntegrableOn
          (fun t => |bumpAt r (y.1 k : ℝ) t - bumpAt r (z.1 k : ℝ) t| * Real.exp t)
          (Set.Iic 0) := by
      intro k _
      have hc : ∀ c : ℝ, Continuous fun t => bumpAt r c t := fun c => by
        by_cases h : 0 < c
        · simp only [bumpAt, h, ↓reduceIte]; unfold tentKernel; fun_prop
        · simp only [bumpAt, h, ↓reduceIte]; exact continuous_const
      refine (integrableOn_exp_Iic 0).mono'
        (((hc _).sub (hc _)).abs.mul Real.continuous_exp).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      have hbnd : ∀ c : ℝ, 0 ≤ bumpAt r c t ∧ bumpAt r c t ≤ 1 := fun c => by
        by_cases h : 0 < c
        · simp only [bumpAt, h, ↓reduceIte]; exact ⟨tentKernel_nonneg _ _ _, tentKernel_le_one hr _ _⟩
        · simp only [bumpAt, h, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
      have h01 : |bumpAt r (y.1 k : ℝ) t - bumpAt r (z.1 k : ℝ) t| ≤ 1 := by
        rw [abs_le]
        constructor <;>
          linarith [(hbnd (y.1 k : ℝ)).1, (hbnd (y.1 k : ℝ)).2,
            (hbnd (z.1 k : ℝ)).1, (hbnd (z.1 k : ℝ)).2]
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos t)]
      simpa using mul_le_mul_of_nonneg_right h01 (Real.exp_pos t).le
    have htail_int :
        MeasureTheory.IntegrableOn (tailSet.indicator Real.exp) (Set.Iic 0) :=
      (integrableOn_exp_Iic 0).indicator measurableSet_Iic
    have hpt : ∀ t ∈ Set.Iic (0 : ℝ),
        |spikeSmoothed Δ (toSpikeTrain hΔ y) t - spikeSmoothed Δ (toSpikeTrain hΔ z) t| * Real.exp t ≤
          (∑ k ∈ Finset.range N, |bumpAt r (y.1 k : ℝ) t - bumpAt r (z.1 k : ℝ) t| * Real.exp t) +
            tailSet.indicator Real.exp t := by
      intro t _
      by_cases ht : t ≤ -(N : ℝ) * Δ + r
      · have hmem : t ∈ tailSet := ht
        rw [Set.indicator_of_mem hmem]
        have h01 : |spikeSmoothed Δ (toSpikeTrain hΔ y) t -
            spikeSmoothed Δ (toSpikeTrain hΔ z) t| ≤ 1 := by
          rw [abs_le]
          constructor <;>
            linarith [spikeSmoothed_nonneg hΔ (toSpikeTrain hΔ y) t,
              spikeSmoothed_le_one hΔ (toSpikeTrain hΔ y) t,
              spikeSmoothed_nonneg hΔ (toSpikeTrain hΔ z) t,
              spikeSmoothed_le_one hΔ (toSpikeTrain hΔ z) t]
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N,
            |bumpAt r (y.1 k : ℝ) t - bumpAt r (z.1 k : ℝ) t| * Real.exp t :=
          Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos t).le
        have h1 : |spikeSmoothed Δ (toSpikeTrain hΔ y) t -
            spikeSmoothed Δ (toSpikeTrain hΔ z) t| * Real.exp t ≤ Real.exp t := by
          simpa using mul_le_mul_of_nonneg_right h01 (Real.exp_pos t).le
        linarith
      · push Not at ht
        have hnmem : t ∉ tailSet := by
          simp only [tailSet, Set.mem_Iic, not_le]
          exact ht
        rw [Set.indicator_of_notMem hnmem, add_zero,
          spikeSmoothed_toSpikeTrain_tail hΔ y N ht,
          spikeSmoothed_toSpikeTrain_tail hΔ z N ht,
          ← Finset.sum_sub_distrib, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos t).le
    have hmono := MeasureTheory.setIntegral_mono_on
      (spikeDist_integrand_integrable hΔ (toSpikeTrain hΔ y) (toSpikeTrain hΔ z))
      ((MeasureTheory.integrable_finsetSum _ hterm_int).add htail_int) measurableSet_Iic hpt
    simp only [Pi.add_apply] at hmono
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum _ hterm_int) htail_int,
      MeasureTheory.integral_finsetSum _ hterm_int] at hmono
    have hsum_bd :
        (∑ k ∈ Finset.range N, ∫ t in Set.Iic (0 : ℝ),
          |bumpAt r (y.1 k : ℝ) t - bumpAt r (z.1 k : ℝ) t| * Real.exp t) ≤
        Cr * ∑ k ∈ Finset.range N, |(y.1 k : ℝ) - (z.1 k : ℝ)| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ =>
        bumpAt_diff_integral_lipschitz hr (y.1 k).2.1 (y.1 k).2.2 (z.1 k).2.1 (z.1 k).2.2
    have htail_bd : (∫ t in Set.Iic (0 : ℝ), tailSet.indicator Real.exp t) ≤
        Real.exp (r - (N : ℝ) * Δ) := by
      have hle_ind : ∀ t : ℝ, tailSet.indicator Real.exp t ≤
          (Set.Iic (-(N : ℝ) * Δ + r)).indicator Real.exp t := fun _ => le_rfl
      rw [MeasureTheory.integral_indicator measurableSet_Iic,
        MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
      have hsub : tailSet ∩ Set.Iic (0 : ℝ) ⊆ tailSet := Set.inter_subset_left
      calc
        ∫ t in tailSet ∩ Set.Iic (0 : ℝ), Real.exp t
            ≤ ∫ t in tailSet, Real.exp t :=
              MeasureTheory.setIntegral_mono_set (integrableOn_exp_Iic _)
                (Filter.Eventually.of_forall fun t => (Real.exp_pos t).le)
                (Filter.Eventually.of_forall hsub)
        _ = Real.exp (-(N : ℝ) * Δ + r) := integral_exp_Iic _
        _ = Real.exp (r - (N : ℝ) * Δ) := by congr 1; ring
    exact hmono.trans (add_le_add hsum_bd htail_bd)
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((r - Real.log (ε / 2)) / Δ)
  have htail_lt : Real.exp (r - (N : ℝ) * Δ) < ε / 2 := by
    have h1 : r - Real.log (ε / 2) < (N : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hN
    calc
      Real.exp (r - (N : ℝ) * Δ) < Real.exp (Real.log (ε / 2)) :=
        Real.exp_lt_exp.mpr (by linarith)
      _ = ε / 2 := Real.exp_log (by positivity)
  let δ : ℝ := ε / (2 * Cr * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hopen : IsOpen {y : SpikeSeq Δ | ∀ k ∈ Finset.range N, |(y.1 k : ℝ) - (y₀.1 k : ℝ)| < δ} := by
    have heq : {y : SpikeSeq Δ | ∀ k ∈ Finset.range N, |(y.1 k : ℝ) - (y₀.1 k : ℝ)| < δ} =
        ⋂ k ∈ Finset.range N,
          (fun y : SpikeSeq Δ => (y.1 k : ℝ)) ⁻¹' Metric.ball (y₀.1 k : ℝ) δ := by
      ext y; simp [Metric.mem_ball, Real.dist_eq]
    rw [heq]
    exact isOpen_biInter_finset fun k _ =>
      Metric.isOpen_ball.preimage
        (continuous_subtype_val.comp ((continuous_apply k).comp continuous_subtype_val))
  have hmem : y₀ ∈ {y : SpikeSeq Δ | ∀ k ∈ Finset.range N, |(y.1 k : ℝ) - (y₀.1 k : ℝ)| < δ} := by
    intro k _
    simpa using hδ
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  intro y hy
  show spikeDist Δ (toSpikeTrain hΔ y) (toSpikeTrain hΔ y₀) < ε
  have hsum_le : ∑ k ∈ Finset.range N, |(y.1 k : ℝ) - (y₀.1 k : ℝ)| ≤ (N : ℝ) * δ := by
    calc
      ∑ k ∈ Finset.range N, |(y.1 k : ℝ) - (y₀.1 k : ℝ)|
          ≤ ∑ _k ∈ Finset.range N, δ := Finset.sum_le_sum fun k hk => (hy k hk).le
      _ = (N : ℝ) * δ := by simp
  have hCr_lt : Cr * ((N : ℝ) * δ) < ε / 2 := by
    have hNlt : (N : ℝ) < (N : ℝ) + 1 := by linarith
    calc
      Cr * ((N : ℝ) * δ) = (N : ℝ) * (Cr * (ε / (2 * Cr * ((N : ℝ) + 1)))) := by
        simp only [δ]; ring
      _ < ((N : ℝ) + 1) * (Cr * (ε / (2 * Cr * ((N : ℝ) + 1)))) :=
        mul_lt_mul_of_pos_right hNlt (by positivity)
      _ = ε / 2 := by
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hCr_pos.ne', hN1]
  have h1 := hdist_le N y y₀
  have h2 := mul_le_mul_of_nonneg_left hsum_le hCr_pos.le
  linarith

private noncomputable def spikeHomeo {Δ : ℝ} (hΔ : 0 < Δ) :
    letI : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
    SpikeSeq Δ ≃ₜ SpikeTrain Δ := by
  letI : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
  haveI : CompactSpace (SpikeSeq Δ) := spikeSeq_compactSpace Δ
  let e : SpikeSeq Δ ≃ SpikeTrain Δ :=
    { toFun := toSpikeTrain hΔ
      invFun := fromSpikeTrain hΔ
      left_inv := fromSpikeTrain_toSpikeTrain hΔ
      right_inv := toSpikeTrain_fromSpikeTrain hΔ }
  exact (toSpikeTrain_continuous hΔ).homeoOfEquivCompactToT2 (f := e)

/-- **Theorem 4 (`math.c002`, Definition 2.23 & Lemma 2.24) — Compactness of the
Continuous-Time Spike-Train Metric Space `(I_-^Δ, d_ω^c)`**:
For every refractory period `Δ > 0`:
(i) The continuous bump `T^s(t) = tentKernel (spikeBumpRadius Δ) s t` satisfies `0 ≤ T^s ≤ 1`,
    `(T^s)_s = 1`, and `(T^s)_t = 0` whenever `|t - s| ≥ 1`;
(ii) Equipped with the fading-memory integral metric `spikeDist Δ` (Definition 2.23 with
     `ω(t) = e^t`), `SpikeTrain Δ` is a **compact metric space** (Lemma 2.24). -/
theorem lemma2_24_spike_train_compact_metric_space {Δ : ℝ} (hΔ : 0 < Δ) :
    letI : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
    (∀ s t : ℝ, 0 ≤ tentKernel (spikeBumpRadius Δ) s t ∧
      tentKernel (spikeBumpRadius Δ) s t ≤ 1 ∧
      tentKernel (spikeBumpRadius Δ) s s = 1 ∧
      (1 ≤ |t - s| → tentKernel (spikeBumpRadius Δ) s t = 0)) ∧
    CompactSpace (SpikeTrain Δ) ∧
    (∀ u v : SpikeTrain Δ, dist u v = spikeDist Δ u v) := by
  let : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
  have : CompactSpace (SpikeSeq Δ) := spikeSeq_compactSpace Δ
  refine ⟨fun s t => ⟨tentKernel_nonneg _ _ _, tentKernel_le_one (spikeBumpRadius_pos hΔ) _ _,
    tentKernel_self _ _, fun h => tentKernel_eq_zero_of_le (spikeBumpRadius_pos hΔ)
      (le_trans spikeBumpRadius_le_one h)⟩, ?_, fun _ _ => rfl⟩
  exact (spikeHomeo hΔ).compactSpace

private lemma lsmFunctional_toSpikeTrain_eq {Δ : ℝ} (hΔ : 0 < Δ) (b : ℝ → ℝ) (y : SpikeSeq Δ) :
    lsmFunctional b (toSpikeTrain hΔ y) =
      ∑' k : ℕ, if 0 < (y.1 k : ℝ) then b (Real.log (y.1 k : ℝ)) * (y.1 k : ℝ) else 0 := by
  let f : ℝ → ℝ := (toSpikeTrain hΔ y).spikes.indicator (fun s => b s * Real.exp s)
  let g : ℕ → ℝ := fun k => if 0 < (y.1 k : ℝ) then b (Real.log (y.1 k : ℝ)) * (y.1 k : ℝ) else 0
  change ∑' s : ℝ, f s = ∑' k : ℕ, g k
  have hmem_pos : ∀ k : ℕ, g k ≠ 0 → 0 < (y.1 k : ℝ) := fun k hk => by
    by_contra h
    exact hk (by simp only [g, h, ↓reduceIte])
  have hi_inj : Function.Injective (fun x : Function.support g => Real.log (y.1 x.1 : ℝ)) := by
    intro x₁ x₂ heq
    dsimp only at heq
    apply Subtype.ext
    by_contra hne
    have h1 := hmem_pos x₁.1 x₁.2
    have h2 := hmem_pos x₂.1 x₂.2
    have hyeq : (y.1 x₁.1 : ℝ) = (y.1 x₂.1 : ℝ) := by
      rw [← Real.exp_log h1, ← Real.exp_log h2, heq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := spikeSeq_le_of_lt hΔ y hlt
      have hexp_lt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith
    · have := spikeSeq_le_of_lt hΔ y hgt
      have hexp_lt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith
  have hrange : Function.support f ⊆
      Set.range (fun x : Function.support g => Real.log (y.1 x.1 : ℝ)) := by
    intro s hs
    have hsu : s ∈ (toSpikeTrain hΔ y).spikes := by
      by_contra h
      exact hs (Set.indicator_of_notMem h _)
    rcases hsu with ⟨k, hkpos, rfl⟩
    have hgk : g k ≠ 0 := by
      have hf : b (Real.log (y.1 k : ℝ)) * Real.exp (Real.log (y.1 k : ℝ)) ≠ 0 := by
        have hmem : Real.log (y.1 k : ℝ) ∈ (toSpikeTrain hΔ y).spikes := ⟨k, hkpos, rfl⟩
        have hfeq : f (Real.log (y.1 k : ℝ)) =
            b (Real.log (y.1 k : ℝ)) * Real.exp (Real.log (y.1 k : ℝ)) :=
          Set.indicator_of_mem hmem _
        exact hfeq ▸ hs
      rw [Real.exp_log hkpos] at hf
      simpa only [g, hkpos, ↓reduceIte] using hf
    exact ⟨⟨k, hgk⟩, rfl⟩
  have hfg : ∀ x : Function.support g, f (Real.log (y.1 x.1 : ℝ)) = g x.1 := by
    intro x
    have hxpos := hmem_pos x.1 x.2
    have hmem : Real.log (y.1 x.1 : ℝ) ∈ (toSpikeTrain hΔ y).spikes := ⟨x.1, hxpos, rfl⟩
    simp only [f, g, Set.indicator_of_mem hmem, hxpos, ↓reduceIte, Real.exp_log hxpos]
  exact tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support g => Real.log (y.1 x.1 : ℝ))
    hi_inj hrange hfg

private lemma lsmFunctional_continuous {Δ : ℝ} (hΔ : 0 < Δ)
    {b : ℝ → ℝ} (hbcont : Continuous b) {M : ℝ} (hMb : ∀ s, |b s| ≤ M) :
    letI : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
    Continuous (lsmFunctional (Δ := Δ) b) := by
  let : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hMb 0)
  have hcomp_cont : Continuous (fun y : SpikeSeq Δ => lsmFunctional b (toSpikeTrain hΔ y)) := by
    have heq : (fun y : SpikeSeq Δ => lsmFunctional b (toSpikeTrain hΔ y)) =
        fun y => ∑' k : ℕ,
          if 0 < (y.1 k : ℝ) then b (Real.log (y.1 k : ℝ)) * (y.1 k : ℝ) else 0 := by
      funext y; exact lsmFunctional_toSpikeTrain_eq hΔ b y
    rw [heq]
    let h_term : ℝ → ℝ := fun a => if 0 < a then b (Real.log a) * a else 0
    have hh_cont : ContinuousOn h_term (Set.Icc 0 1) := by
      intro a ha
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨ε / (M + 1), by positivity, fun x _ hx => ?_⟩
        rw [Real.dist_eq, sub_zero] at hx
        rw [Real.dist_eq]
        simp only [h_term, lt_self_iff_false, ↓reduceIte, sub_zero]
        by_cases hxpos : 0 < x
        · simp only [hxpos, ↓reduceIte, abs_mul, abs_of_pos hxpos]
          calc
            |b (Real.log x)| * x ≤ M * x := mul_le_mul_of_nonneg_right (hMb _) hxpos.le
            _ ≤ (M + 1) * |x| := by rw [abs_of_pos hxpos]; nlinarith
            _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
            _ = ε := by field_simp [show M + 1 ≠ 0 by linarith]
        · simpa [hxpos] using hε
      · have hapos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
        have hcontAt : ContinuousAt (fun x => b (Real.log x) * x) a :=
          ((hbcont.continuousAt.comp (Real.continuousAt_log hapos.ne')).mul continuousAt_id)
        rcases (Metric.continuousAt_iff.mp hcontAt) ε hε with ⟨δ₁, hδ₁, hcont₁⟩
        refine ⟨min δ₁ (a / 2), lt_min hδ₁ (by positivity), fun x _ hx => ?_⟩
        have hxpos : 0 < x := by
          have : |x - a| < a / 2 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hx) (min_le_right _ _)
          linarith [(abs_lt.mp this).1]
        have hlt1 : dist x a < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
        simpa [h_term, hapos, hxpos] using hcont₁ hlt1
    have hgeom : Summable fun k : ℕ => M * (Real.exp (-Δ)) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left M
    refine continuous_tsum (fun k => ?_) hgeom (fun k y => ?_)
    · have hproj : Continuous fun y : SpikeSeq Δ => (y.1 k : ℝ) :=
        continuous_subtype_val.comp ((continuous_apply k).comp continuous_subtype_val)
      exact hh_cont.comp_continuous hproj fun y => (y.1 k).2
    · rw [Real.norm_eq_abs]
      by_cases hk : 0 < (y.1 k : ℝ)
      · simp only [hk, ↓reduceIte, abs_mul, abs_of_pos hk]
        have hle := spikeSeq_le_exp y k
        have hpow : Real.exp (-(k : ℝ) * Δ) = (Real.exp (-Δ)) ^ k := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow] at hle
        exact mul_le_mul (hMb _) hle hk.le hM0
      · simp only [hk, ↓reduceIte, abs_zero]
        exact mul_nonneg hM0 (pow_nonneg (Real.exp_pos _).le k)
  have heq_f : lsmFunctional (Δ := Δ) b =
      (fun y : SpikeSeq Δ => lsmFunctional b (toSpikeTrain hΔ y)) ∘ (spikeHomeo hΔ).symm := by
    funext u
    show lsmFunctional b u = lsmFunctional b (toSpikeTrain hΔ (fromSpikeTrain hΔ u))
    rw [toSpikeTrain_fromSpikeTrain hΔ u]
  rw [heq_f]
  exact hcomp_cont.comp (spikeHomeo hΔ).symm.continuous

private lemma lsmFunctional_separates_points {Δ : ℝ} (hΔ : 0 < Δ) {u v : SpikeTrain Δ}
    (huv : u ≠ v) :
    ∃ (b : ℝ → ℝ), Continuous b ∧ (∀ s, |b s| ≤ 1) ∧
      lsmFunctional b u ≠ lsmFunctional b v := by
  have hsingle : ∀ (a c : SpikeTrain Δ) (s₀ : ℝ), s₀ ∈ a.spikes → s₀ ∉ c.spikes →
      ∃ (b : ℝ → ℝ), Continuous b ∧ (∀ s, |b s| ≤ 1) ∧
        lsmFunctional b a ≠ lsmFunctional b c := by
    intro a c s₀ hs₀a hs₀c
    let S : Finset ℝ := (spike_inter_Icc_finite hΔ c (s₀ - Δ) (s₀ + Δ)).toFinset
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∀ s ∈ c.spikes, δ ≤ |s - s₀| := by
      by_cases hS : S.Nonempty
      · let dmin : ℝ := S.inf' hS (fun s => |s - s₀|)
        have hdmin_pos : 0 < dmin := by
          rw [Finset.lt_inf'_iff]
          intro s hsS
          have hsc : s ∈ c.spikes := (Set.Finite.mem_toFinset _ |>.mp hsS).1
          exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hs₀c (h ▸ hsc)))
        refine ⟨min (Δ / 2) (dmin / 2), lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith), fun s hsc => ?_⟩
        by_cases hnear : s ∈ Set.Icc (s₀ - Δ) (s₀ + Δ)
        · have hsS : s ∈ S := Set.Finite.mem_toFinset _ |>.mpr ⟨hsc, hnear⟩
          have hle : dmin ≤ |s - s₀| := Finset.inf'_le _ hsS
          exact le_trans (min_le_right _ _) (by linarith)
        · have hfar : Δ ≤ |s - s₀| := by
            simp only [Set.mem_Icc, not_and_or, not_le] at hnear
            rcases hnear with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          exact le_trans (min_le_left _ _) (by linarith)
      · refine ⟨Δ / 2, by linarith, by linarith, fun s hsc => ?_⟩
        have hnot : s ∉ Set.Icc (s₀ - Δ) (s₀ + Δ) := fun hnear =>
          hS ⟨s, Set.Finite.mem_toFinset _ |>.mpr ⟨hsc, hnear⟩⟩
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
    rcases hδ_ex with ⟨δ, hδpos, hδlt, hδc⟩
    let b : ℝ → ℝ := fun s => tentKernel δ s₀ s
    have hbcont : Continuous b := by unfold b tentKernel; fun_prop
    have hbbdd : ∀ s, |b s| ≤ 1 := fun s => by
      rw [abs_of_nonneg (tentKernel_nonneg δ s₀ s)]
      exact tentKernel_le_one hδpos s₀ s
    have ha_val : lsmFunctional b a = Real.exp s₀ := by
      unfold lsmFunctional
      rw [tsum_eq_single s₀]
      · rw [Set.indicator_of_mem hs₀a]; simp [b, tentKernel_self]
      · intro s hsne
        by_cases hsa : s ∈ a.spikes
        · rw [Set.indicator_of_mem hsa]
          have hsep := a.sep s hsa s₀ hs₀a hsne
          rw [show b s = 0 from tentKernel_eq_zero_of_le hδpos (le_trans hδlt.le hsep), zero_mul]
        · rw [Set.indicator_of_notMem hsa]
    have hc_val : lsmFunctional b c = 0 := by
      unfold lsmFunctional
      have hz : (fun s : ℝ => c.spikes.indicator (fun s => b s * Real.exp s) s) = fun _ => 0 := by
        funext s
        by_cases hsc : s ∈ c.spikes
        · rw [Set.indicator_of_mem hsc]
          rw [show b s = 0 from tentKernel_eq_zero_of_le hδpos (hδc s hsc), zero_mul]
        · rw [Set.indicator_of_notMem hsc]
      rw [hz, tsum_zero]
    refine ⟨b, hbcont, hbbdd, ?_⟩
    rw [ha_val, hc_val]
    exact (Real.exp_pos s₀).ne'
  have hne_set : u.spikes ≠ v.spikes := fun h => huv (SpikeTrain.ext h)
  have hex : (∃ s ∈ u.spikes, s ∉ v.spikes) ∨ (∃ s ∈ v.spikes, s ∉ u.spikes) := by
    by_contra h
    push Not at h
    exact hne_set (Set.Subset.antisymm h.1 h.2)
  rcases hex with ⟨s₀, h1, h2⟩ | ⟨s₀, h1, h2⟩
  · exact hsingle u v s₀ h1 h2
  · rcases hsingle v u s₀ h1 h2 with ⟨b, hc, hb, hne⟩
    exact ⟨b, hc, hb, hne.symm⟩

private lemma mvPolynomial_eval_continuous {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    Continuous fun x : Fin N → ℝ => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa using (continuous_const : Continuous fun _ : Fin N → ℝ => c)
  | add p q ihp ihq =>
    simp only [map_add]
    exact ihp.add ihq
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ih.mul (continuous_apply i)

private lemma lsmFilter_bounded {Δ : ℝ} (hΔ : 0 < Δ)
    {b : ℝ → ℝ} {M : ℝ} (hM : ∀ s, |b s| ≤ M) (u : FullSpikeTrain Δ) (t : ℝ) :
    |lsmFilter b u t| ≤ M * (1 - Real.exp (-Δ))⁻¹ := by
  let ut : SpikeTrain Δ :=
    { spikes := (fun s => s - t) '' (u.spikes ∩ Set.Iic t)
      nonpos := by
        rintro _ ⟨s, ⟨_, hst⟩, rfl⟩
        have hle : s ≤ t := hst
        linarith
      sep := by
        rintro _ ⟨s₁, ⟨hs₁, _⟩, rfl⟩ _ ⟨s₂, ⟨hs₂, _⟩, rfl⟩ hne
        have hne' : s₁ ≠ s₂ := fun h => hne (by rw [h])
        have : (s₁ - t) - (s₂ - t) = s₁ - s₂ := by ring
        rw [this]
        exact u.sep s₁ hs₁ s₂ hs₂ hne' }
  have hshift : lsmFilter b u t = lsmFunctional b ut := by
    unfold lsmFilter lsmFunctional
    rw [← (Equiv.addRight t).tsum_eq]
    congr 1
    funext s
    have hmem : s + t ∈ u.spikes ∩ Set.Iic t ↔ s ∈ ut.spikes := by
      simp only [ut, Set.mem_image, Set.mem_inter_iff, Set.mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨s + t, ⟨h1, h2⟩, by ring⟩
      · rintro ⟨s', ⟨h1, h2⟩, rfl⟩; exact ⟨by simpa using h1, by linarith⟩
    simp only [Equiv.coe_addRight]
    by_cases hs : s ∈ ut.spikes
    · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs]
      simp
    · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
  rw [hshift]
  let y := fromSpikeTrain hΔ ut
  have hy_eq : lsmFunctional b ut = lsmFunctional b (toSpikeTrain hΔ y) := by
    rw [toSpikeTrain_fromSpikeTrain hΔ ut]
  rw [hy_eq, lsmFunctional_toSpikeTrain_eq hΔ b y]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hgeom : Summable fun k : ℕ => M * (Real.exp (-Δ)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left M
  have hterm_le : ∀ k : ℕ,
      ‖if 0 < (y.1 k : ℝ) then b (Real.log (y.1 k : ℝ)) * (y.1 k : ℝ) else 0‖ ≤
        M * (Real.exp (-Δ)) ^ k := by
    intro k
    rw [Real.norm_eq_abs]
    by_cases hk : 0 < (y.1 k : ℝ)
    · simp only [hk, ↓reduceIte, abs_mul, abs_of_pos hk]
      have hle := spikeSeq_le_exp y k
      have hpow : Real.exp (-(k : ℝ) * Δ) = (Real.exp (-Δ)) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow] at hle
      exact mul_le_mul (hM _) hle hk.le hM0
    · simp only [hk, ↓reduceIte, abs_zero]
      exact mul_nonneg hM0 (pow_nonneg (Real.exp_pos _).le k)
  have hsum : Summable fun k : ℕ =>
      ‖if 0 < (y.1 k : ℝ) then b (Real.log (y.1 k : ℝ)) * (y.1 k : ℝ) else 0‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom
  calc
    |∑' k : ℕ, if 0 < (y.1 k : ℝ) then b (Real.log (y.1 k : ℝ)) * (y.1 k : ℝ) else 0|
        ≤ ∑' k : ℕ, ‖if 0 < (y.1 k : ℝ) then b (Real.log (y.1 k : ℝ)) * (y.1 k : ℝ) else 0‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, M * (Real.exp (-Δ)) ^ k := Summable.tsum_le_tsum hterm_le hsum hgeom
    _ = M * (1 - Real.exp (-Δ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith))]

/-- **Theorem 5 (`math.c002`, Section 3.2 Theorem 3.7) — Universality of Continuous-Time
Spike-Train Liquid State Machines**:
For every refractory period `Δ > 0`, equipping `SpikeTrain Δ` with `spikeMetricSpace hΔ`:
(i) **BCTI exponential-decay LSM filters**: For every bounded continuous kernel `b : ℝ → ℝ`
    (`∀ s, |b s| ≤ M`), the corrected convolution filter `lsmFilter b` is causal,
    time-invariant (`lsmFilter b (shiftSpikeTrain τ u) t = lsmFilter b u (t - τ)`), and
    uniformly bounded by `M * (1 - exp (-Δ))⁻¹`;
(ii) **Fading memory & point separation**: Every `lsmFunctional b` (for bounded continuous `b`)
     is continuous with respect to `spikeDist Δ` (Definition 2.25), and this family separates
     all distinct spike trains `u ≠ v` in `SpikeTrain Δ`;
(iii) **Theorem 3.7 (Polynomial-readout LSM universality)**: For every fading-memory functional
      `F : C(SpikeTrain Δ, ℝ)` and every `ε > 0`, there exist `N : ℕ`, bounded continuous
      kernels `b : Fin N → ℝ → ℝ`, and a multivariate polynomial `p : MvPolynomial (Fin N) ℝ`
      such that `∀ u : SpikeTrain Δ, |MvPolynomial.eval (fun i => lsmFunctional (b i) u) p - F u| < ε`;
(iv) **Theorem 3.7 (Universal analog-readout LSM universality)**: For any family
     `𝒜 : ∀ N : ℕ, Set ((Fin N → ℝ) → ℝ)` of analog readout functions that uniformly
     approximates continuous real functions on compact subsets of `Fin N → ℝ` (Sec. 3.2, [67]),
     for every `F : C(SpikeTrain Δ, ℝ)` and every `ε > 0`, there exist `N : ℕ`, bounded
     continuous kernels `b : Fin N → ℝ → ℝ`, and an analog readout `h ∈ 𝒜 N` such that
     `∀ u : SpikeTrain Δ, |h (fun i => lsmFunctional (b i) u) - F u| < ε`. -/
theorem thm3_7_spike_train_lsm_universality {Δ : ℝ} (hΔ : 0 < Δ) :
    letI : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
    (∀ (b : ℝ → ℝ) (M : ℝ), (∀ s, |b s| ≤ M) →
      (∀ (u v : FullSpikeTrain Δ) (t : ℝ),
        (∀ s ≤ t, s ∈ u.spikes ↔ s ∈ v.spikes) → lsmFilter b u t = lsmFilter b v t) ∧
      (∀ (u : FullSpikeTrain Δ) (τ t : ℝ),
        lsmFilter b (shiftSpikeTrain τ u) t = lsmFilter b u (t - τ)) ∧
      (∀ (u : FullSpikeTrain Δ) (t : ℝ),
        |lsmFilter b u t| ≤ M * (1 - Real.exp (-Δ))⁻¹)) ∧
    (∀ (b : ℝ → ℝ), Continuous b → (∃ M, ∀ s, |b s| ≤ M) →
      Continuous (lsmFunctional (Δ := Δ) b)) ∧
    (∀ u v : SpikeTrain Δ, u ≠ v →
      ∃ b : ℝ → ℝ, Continuous b ∧ (∀ s, |b s| ≤ 1) ∧
        lsmFunctional b u ≠ lsmFunctional b v) ∧
    (∀ (F : C(SpikeTrain Δ, ℝ)) (ε : ℝ), 0 < ε →
      ∃ (N : ℕ) (b : Fin N → ℝ → ℝ) (p : MvPolynomial (Fin N) ℝ),
        (∀ i : Fin N, Continuous (b i) ∧ ∃ M, ∀ s, |b i s| ≤ M) ∧
        ∀ u : SpikeTrain Δ, |MvPolynomial.eval (fun i => lsmFunctional (b i) u) p - F u| < ε) ∧
    (∀ (𝒜 : ∀ N : ℕ, Set ((Fin N → ℝ) → ℝ)),
      (∀ (N : ℕ) (K : Set (Fin N → ℝ)), IsCompact K →
        ∀ (g : (Fin N → ℝ) → ℝ), Continuous g → ∀ δ > 0,
          ∃ h ∈ 𝒜 N, ∀ x ∈ K, |h x - g x| < δ) →
      ∀ (F : C(SpikeTrain Δ, ℝ)) (ε : ℝ), 0 < ε →
        ∃ (N : ℕ) (b : Fin N → ℝ → ℝ) (h : (Fin N → ℝ) → ℝ),
          (∀ i : Fin N, Continuous (b i) ∧ ∃ M, ∀ s, |b i s| ≤ M) ∧
          h ∈ 𝒜 N ∧
          ∀ u : SpikeTrain Δ, |h (fun i => lsmFunctional (b i) u) - F u| < ε) := by
  let : MetricSpace (SpikeTrain Δ) := spikeMetricSpace hΔ
  have : CompactSpace (SpikeTrain Δ) := (lemma2_24_spike_train_compact_metric_space hΔ).2.1
  have hpoly : ∀ (F : C(SpikeTrain Δ, ℝ)) (ε : ℝ), 0 < ε →
      ∃ (N : ℕ) (b : Fin N → ℝ → ℝ) (p : MvPolynomial (Fin N) ℝ),
        (∀ i : Fin N, Continuous (b i) ∧ ∃ M, ∀ s, |b i s| ≤ M) ∧
        ∀ u : SpikeTrain Δ, |MvPolynomial.eval (fun i => lsmFunctional (b i) u) p - F u| < ε := by
    let H_LSM : Set C(SpikeTrain Δ, ℝ) :=
      {f | ∃ (N : ℕ) (b : Fin N → ℝ → ℝ) (p : MvPolynomial (Fin N) ℝ),
        (∀ i : Fin N, Continuous (b i) ∧ ∃ M, ∀ s, |b i s| ≤ M) ∧
        ∀ u : SpikeTrain Δ, f u = MvPolynomial.eval (fun i => lsmFunctional (b i) u) p}
    have hconst : ∀ c : ℝ, ContinuousMap.const (SpikeTrain Δ) c ∈ H_LSM := fun c =>
      ⟨0, Fin.elim0, MvPolynomial.C c, fun i => Fin.elim0 i, fun _ => by simp⟩
    have hlin : ∀ f ∈ H_LSM, ∀ g ∈ H_LSM, ∀ c : ℝ, f + c • g ∈ H_LSM := by
      rintro f ⟨N₁, b₁, p₁, hb₁, hf⟩ g ⟨N₂, b₂, p₂, hb₂, hg⟩ c
      let b : Fin (N₁ + N₂) → ℝ → ℝ := Fin.append b₁ b₂
      let p : MvPolynomial (Fin (N₁ + N₂)) ℝ :=
        MvPolynomial.rename (Fin.castAdd N₂) p₁ +
          MvPolynomial.C c * MvPolynomial.rename (Fin.natAdd N₁) p₂
      refine ⟨N₁ + N₂, b, p, ?_, fun u => ?_⟩
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa [b, Fin.append_left] using hb₁ i₁
        · simpa [b, Fin.append_right] using hb₂ i₂
      · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, p,
          map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename, hf u, hg u]
        have h1 : (fun i => lsmFunctional (b i) u) ∘ Fin.castAdd N₂ =
            fun i => lsmFunctional (b₁ i) u := by
          funext i; simp [b, Fin.append_left]
        have h2 : (fun i => lsmFunctional (b i) u) ∘ Fin.natAdd N₁ =
            fun i => lsmFunctional (b₂ i) u := by
          funext i; simp [b, Fin.append_right]
        rw [h1, h2]
    have hmul : ∀ f ∈ H_LSM, ∀ g ∈ H_LSM, f * g ∈ H_LSM := by
      rintro f ⟨N₁, b₁, p₁, hb₁, hf⟩ g ⟨N₂, b₂, p₂, hb₂, hg⟩
      let b : Fin (N₁ + N₂) → ℝ → ℝ := Fin.append b₁ b₂
      let p : MvPolynomial (Fin (N₁ + N₂)) ℝ :=
        MvPolynomial.rename (Fin.castAdd N₂) p₁ * MvPolynomial.rename (Fin.natAdd N₁) p₂
      refine ⟨N₁ + N₂, b, p, ?_, fun u => ?_⟩
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa [b, Fin.append_left] using hb₁ i₁
        · simpa [b, Fin.append_right] using hb₂ i₂
      · simp only [ContinuousMap.mul_apply, p, map_mul, MvPolynomial.eval_rename, hf u, hg u]
        have h1 : (fun i => lsmFunctional (b i) u) ∘ Fin.castAdd N₂ =
            fun i => lsmFunctional (b₁ i) u := by
          funext i; simp [b, Fin.append_left]
        have h2 : (fun i => lsmFunctional (b i) u) ∘ Fin.natAdd N₁ =
            fun i => lsmFunctional (b₂ i) u := by
          funext i; simp [b, Fin.append_right]
        rw [h1, h2]
    have hsep : ∀ u v : SpikeTrain Δ, u ≠ v → ∃ f ∈ H_LSM, f u ≠ f v := by
      intro u v huv
      rcases lsmFunctional_separates_points hΔ huv with ⟨b, hbcont, hbbdd, hne⟩
      let f : C(SpikeTrain Δ, ℝ) := ⟨lsmFunctional b, lsmFunctional_continuous hΔ hbcont hbbdd⟩
      refine ⟨f, ⟨1, fun _ => b, MvPolynomial.X 0, fun _ => ⟨hbcont, ⟨1, hbbdd⟩⟩, fun w => by simp [f]⟩,
        hne⟩
    intro F ε hε
    rcases lemma2_14_thm2_15_lemma2_19_compact_history_universality.{0, 0, 0}.2.2.1
      H_LSM hconst hlin hmul hsep F ε hε with ⟨f, ⟨N, b, p, hb, hf⟩, hnear⟩
    refine ⟨N, b, p, hb, fun u => ?_⟩
    rw [← hf u]
    exact hnear u
  refine ⟨?_, fun b hbc ⟨M, hMb⟩ => lsmFunctional_continuous hΔ hbc hMb,
    fun u v huv => lsmFunctional_separates_points hΔ huv, hpoly, ?_⟩
  · intro b M hMb
    refine ⟨?_, ?_, lsmFilter_bounded hΔ hMb⟩
    · intro u v t huv
      unfold lsmFilter
      congr 1; funext s
      by_cases hst : s ≤ t
      · by_cases hsu : s ∈ u.spikes
        · have h1 : s ∈ u.spikes ∩ Set.Iic t := ⟨hsu, hst⟩
          have h2 : s ∈ v.spikes ∩ Set.Iic t := ⟨(huv s hst).mp hsu, hst⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · rw [Set.indicator_of_notMem (fun h => hsu h.1),
            Set.indicator_of_notMem (fun h => hsu ((huv s hst).mpr h.1))]
      · rw [Set.indicator_of_notMem (fun h => hst h.2),
          Set.indicator_of_notMem (fun h => hst h.2)]
    · intro u τ t
      unfold lsmFilter
      rw [← (Equiv.addRight τ).tsum_eq]
      congr 1; funext s
      simp only [Equiv.coe_addRight]
      have hiff : s + τ ∈ (shiftSpikeTrain τ u).spikes ∩ Set.Iic t ↔
          s ∈ u.spikes ∩ Set.Iic (t - τ) := by
        simp only [shiftSpikeTrain, Set.mem_inter_iff, Set.mem_image, Set.mem_Iic]
        constructor
        · rintro ⟨⟨s', hs', heq⟩, hle⟩
          exact ⟨by simpa [add_right_cancel heq] using hs', by linarith⟩
        · rintro ⟨hs, hle⟩
          exact ⟨⟨s, hs, rfl⟩, by linarith⟩
      by_cases hs : s ∈ u.spikes ∩ Set.Iic (t - τ)
      · rw [Set.indicator_of_mem (hiff.mpr hs), Set.indicator_of_mem hs]
        have hsub : (s + τ) - t = s - (t - τ) := by ring
        rw [hsub]
      · rw [Set.indicator_of_notMem (mt hiff.mp hs), Set.indicator_of_notMem hs]
  · intro 𝒜 h𝒜 F ε hε
    rcases hpoly F (ε / 2) (by positivity) with ⟨N, b, p, hb, hp_near⟩
    have hx_cont : Continuous fun u : SpikeTrain Δ => fun i : Fin N => lsmFunctional (b i) u :=
      continuous_pi fun i => by
        rcases hb i with ⟨hc, M, hM⟩
        exact lsmFunctional_continuous hΔ hc hM
    have hK_comp : IsCompact (Set.range fun u : SpikeTrain Δ =>
        fun i : Fin N => lsmFunctional (b i) u) := isCompact_range hx_cont
    rcases h𝒜 N _ hK_comp (fun x => MvPolynomial.eval x p)
      (mvPolynomial_eval_continuous p) (ε / 2) (by positivity) with ⟨h, hh𝒜, hh_near⟩
    refine ⟨N, b, h, hb, hh𝒜, fun u => ?_⟩
    have h1 := hh_near _ ⟨u, rfl⟩
    have h2 := hp_near u
    have htri : |h (fun i => lsmFunctional (b i) u) - F u| ≤
        |h (fun i => lsmFunctional (b i) u) - MvPolynomial.eval (fun i => lsmFunctional (b i) u) p| +
        |MvPolynomial.eval (fun i => lsmFunctional (b i) u) p - F u| := abs_sub_le _ _ _
    linarith

/-! ## Section 5: Disjoint Source Errata Witness Theorems (`arXiv:2401.15067v3`) -/

/-- **Erratum Witness 1 (Section 4.1, pp. 9–10 — CPTP maps can strictly expand the
Hilbert-Schmidt / Frobenius norm)**:
Section 4.1 equips `B(H)` with `‖T‖ = Tr(A† A)` (missing square root, and even after taking the
square root it is the Hilbert-Schmidt / Schatten-2 norm rather than the Schatten-1 trace norm)
and claims every CPTP map is nonexpansive (`r ≤ 1`, citing Theorem 9.2 of [69], which holds for
the trace norm). On 2 qubits (`Fin 2 × Fin 2`), the exact Eq. (11) CPTP reset channel
`eq11ResetUnitaryChannel 1 0` (which is completely positive and trace-preserving by Theorem 1)
strictly EXPANDS both `frobSq` (`2 > 3/2`) and `frobNorm` (`√2 > √(3/2)`) on the two valid
density matrices `ρ₁ = (I/2) ⊗ |0⟩⟨0|` and `ρ₂ = |0⟩⟨0| ⊗ |1⟩⟨1|`. -/
theorem erratum_sec4_cptp_expands_frobenius_norm :
    let T := eq11ResetUnitaryChannel (β := Fin 2) (1 : Matrix Q2 Q2 ℂ) 0
    let ρ₁ : Matrix Q2 Q2 ℂ := kronMat !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] !![1, 0; 0, 0]
    let ρ₂ : Matrix Q2 Q2 ℂ := kronMat !![1, 0; 0, 0] !![0, 0; 0, 1]
    IsCompletelyPositive T ∧
    (∀ ρ, Matrix.trace (T ρ) = Matrix.trace ρ) ∧
    IsDensityMatrix ρ₁ ∧
    IsDensityMatrix ρ₂ ∧
    (frobSq (ρ₁ - ρ₂)).re = 3 / 2 ∧
    (frobSq (T ρ₁ - T ρ₂)).re = 2 ∧
    frobNorm (ρ₁ - ρ₂) < frobNorm (T ρ₁ - T ρ₂) := by
  dsimp only
  have hcptp := eq11_cptp_kraus_representation.{0, 0, 0, 0, 0}.2.1 (β := Fin 2) (1 : Matrix Q2 Q2 ℂ)
    (by simp) 0 le_rfl zero_le_one
  let ρ₁ : Matrix Q2 Q2 ℂ := kronMat !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] !![1, 0; 0, 0]
  let ρ₂ : Matrix Q2 Q2 ℂ := kronMat !![1, 0; 0, 0] !![0, 0; 0, 1]
  have hρ₁_diag : ρ₁ = Matrix.diagonal (fun p : Q2 =>
      match p with | (0, 0) => (1 / 2 : ℂ) | (1, 0) => (1 / 2 : ℂ) | _ => 0) := by
    ext p q; rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      simp [ρ₁, kronMat, Matrix.diagonal]
  have hρ₂_diag : ρ₂ = Matrix.diagonal (fun p : Q2 =>
      match p with | (0, 1) => (1 : ℂ) | _ => 0) := by
    ext p q; rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      simp [ρ₂, kronMat, Matrix.diagonal]
  have hdm₁ : IsDensityMatrix ρ₁ := by
    refine ⟨?_, ?_⟩
    · rw [hρ₁_diag]
      refine Matrix.PosSemidef.diagonal fun p => ?_
      rcases p with ⟨p₁, p₂⟩
      fin_cases p₁ <;> fin_cases p₂ <;> rw [Complex.le_def] <;> norm_num
    · rw [hρ₁_diag]
      simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
  have hdm₂ : IsDensityMatrix ρ₂ := by
    refine ⟨?_, ?_⟩
    · rw [hρ₂_diag]
      refine Matrix.PosSemidef.diagonal fun p => ?_
      rcases p with ⟨p₁, p₂⟩
      fin_cases p₁ <;> fin_cases p₂ <;> rw [Complex.le_def] <;> norm_num
    · rw [hρ₂_diag]
      simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hf1 : (frobSq (ρ₁ - ρ₂)).re = 3 / 2 := by
    rw [frobSq_re_eq_sum_norm_sq, hρ₁_diag, hρ₂_diag]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, Prod.mk.injEq, Fin.zero_ne_one, one_ne_zero, and_false,
      false_and, not_false_eq_true, sub_zero, zero_sub, sub_self, norm_zero, norm_neg, norm_one]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    norm_num
  have hf2 : (frobSq (eq11ResetUnitaryChannel (1 : Matrix Q2 Q2 ℂ) 0 ρ₁ -
      eq11ResetUnitaryChannel (1 : Matrix Q2 Q2 ℂ) 0 ρ₂)).re = 2 := by
    have hT : ∀ ρ : Matrix Q2 Q2 ℂ,
        eq11ResetUnitaryChannel (1 : Matrix Q2 Q2 ℂ) 0 ρ =
          kronMat (eq11InputState 0) (partialTraceFirst ρ) := by
      intro ρ; simp [eq11ResetUnitaryChannel]
    rw [frobSq_re_eq_sum_norm_sq, hT ρ₁, hT ρ₂]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply, kronMat,
      eq11InputState, partialTraceFirst, Matrix.of_apply, ρ₁, ρ₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hcptp.2.2.2.1, hcptp.2.2.1, hdm₁, hdm₂, hf1, hf2, ?_⟩
  change frobNorm (ρ₁ - ρ₂) <
    frobNorm (eq11ResetUnitaryChannel (1 : Matrix Q2 Q2 ℂ) 0 ρ₁ -
      eq11ResetUnitaryChannel (1 : Matrix Q2 Q2 ℂ) 0 ρ₂)
  simp only [frobNorm, ← frobSq_re_eq_sum_norm_sq, hf1, hf2]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Erratum Witness 2 (Sections 4.2–4.3 Eq. (11), p. 10 — Pure-`Z` Eq. (11) readouts vanish
identically at the constant input `u ≡ 1/2`)**:
For EVERY finite reservoir register `β` (`Nonempty β`) and EVERY unitary `U` on `Fin 2 × β`:
(i) The maximally mixed state `ρ_mix = (1 / (2 * card β)) • 1` is a valid density matrix;
(ii) `ρ_mix` is an EXACT fixed point of BOTH Eq. (11) channel orderings at input `s = 1/2`;
(iii) Every traceless observable `O` (in particular every single-qubit Pauli `Z_i`, including
      `Z ⊗ I` and `I ⊗ Z` on `Q2`) satisfies `Tr(O · ρ_mix) = 0`.
Hence the literal Eq. (11) readout `y = ∑ w_i z^i` without an identity/constant bias term
evaluates to `0` at `u ≡ 1/2` (as do all spatially multiplexed sums and products thereof) and
fails the constant-functional hypothesis of Theorem 2.15. -/
theorem erratum_sec4_eq11_pure_Z_readout_vanishes_at_half :
    (∀ {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
      (U : Matrix (Fin 2 × β) (Fin 2 × β) ℂ), U * Uᴴ = 1 →
      let ρ_mix : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
        (((2 * Fintype.card β : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ)
      IsDensityMatrix ρ_mix ∧
      eq11ResetUnitaryChannel U (1 / 2) ρ_mix = ρ_mix ∧
      eq11LiteralChannel U (1 / 2) ρ_mix = ρ_mix ∧
      (∀ O : Matrix (Fin 2 × β) (Fin 2 × β) ℂ, Matrix.trace O = 0 →
        Matrix.trace (O * ρ_mix) = 0)) ∧
    Matrix.trace (kronMat pauliZ pauliI) = 0 ∧
    Matrix.trace (kronMat pauliI pauliZ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro β _ _ hne U hU
    dsimp only
    let d : ℕ := 2 * Fintype.card β
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have : 0 < Fintype.card β := Fintype.card_pos
      positivity
    have hdne : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    let ρ_mix : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
      (((2 * Fintype.card β : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ)
    have hdm : IsDensityMatrix ρ_mix := by
      refine ⟨?_, ?_⟩
      · have hsmul : ρ_mix =
            Matrix.diagonal (fun _ : Fin 2 × β => (((2 * Fintype.card β : ℕ) : ℝ)⁻¹ : ℂ)) := by
          ext p q; by_cases h : p = q <;> simp [ρ_mix, h, Matrix.diagonal]
        rw [hsmul]
        refine Matrix.PosSemidef.diagonal fun _ => ?_
        rw [Complex.le_def]
        refine ⟨?_, by simp⟩
        rw [← Complex.ofReal_inv]
        simp only [Complex.ofReal_re]
        positivity
      · rw [Matrix.trace_smul, Matrix.trace_one]
        have hcard : (Fintype.card (Fin 2 × β) : ℂ) = (((2 * Fintype.card β : ℕ) : ℝ) : ℂ) := by
          simp [Fintype.card_prod]
        rw [smul_eq_mul, hcard]
        push_cast
        have hne'' : (2 : ℂ) * (Fintype.card β : ℂ) ≠ 0 := by
          simp [Fintype.card_ne_zero]
        field_simp [hne'']
    have hpt : partialTraceFirst ρ_mix = (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ) := by
      ext b₁ b₂
      simp only [partialTraceFirst, ρ_mix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, Prod.mk.injEq, true_and]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [↓reduceIte, mul_one]
        push_cast
        have hcb : ((Fintype.card β : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.cast_pos.mpr (Fintype.card_pos (α := β))).ne'
        field_simp [hcb]
        ring
      · simp [hb]
    have hhalf_in : eq11InputState (1 / 2) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> (simp [eq11InputState]; try norm_num)
    have hkron_mix : kronMat (eq11InputState (1 / 2)) (partialTraceFirst ρ_mix) = ρ_mix := by
      rw [hhalf_in, hpt]
      ext p q
      rcases p with ⟨a₁, b₁⟩
      rcases q with ⟨a₂, b₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
      · subst ha; subst hb
        simp only [kronMat, ρ_mix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one]
        push_cast
        have hcb : ((Fintype.card β : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.cast_pos.mpr (Fintype.card_pos (α := β))).ne'
        field_simp [hcb]
      · simp [kronMat, ρ_mix, ha, hb, Matrix.one_apply]
      · simp [kronMat, ρ_mix, ha, hb, Matrix.one_apply]
      · simp [kronMat, ρ_mix, ha, hb, Matrix.one_apply]
    have hfix1 : eq11ResetUnitaryChannel U (1 / 2) ρ_mix = ρ_mix := by
      unfold eq11ResetUnitaryChannel
      rw [hkron_mix]
      simp only [ρ_mix, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]
    have hfix2 : eq11LiteralChannel U (1 / 2) ρ_mix = ρ_mix := by
      unfold eq11LiteralChannel
      have hconj : U * ρ_mix * Uᴴ = ρ_mix := by
        simp only [ρ_mix, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]
      rw [hconj, hkron_mix]
    refine ⟨hdm, hfix1, hfix2, fun O hO => ?_⟩
    simp [Matrix.trace_smul, hO]
  · simp [Matrix.trace, Matrix.diag, kronMat, pauliZ, pauliI, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [Matrix.trace, Matrix.diag, kronMat, pauliZ, pauliI, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- **Erratum Witness 3 (Sections 2.3 & 3.2, pp. 6, 8 — Literal LSM filter violates
time-invariance; constant kernels fail point separation; literal `I^Δ` condition admits only 0)**:
(i) The literal Sec. 3.2 filter `(B_lit b u)_t = ∑_{s ∈ u, s ≤ t} b(s) e^{s - t}` (with absolute
    time `b(s)` instead of lag `b(s - t)`) is NOT time-invariant for the bounded continuous kernel
    `b(s) = (1 + s^2)⁻¹`: on the single-spike train `u = {0}`, `(B_lit b u_1)_1 = 1/2 ≠ 1 = (B_lit b u)_0`;
(ii) If `b` is restricted to constants `b(s) = c` so that `B_lit` becomes time-invariant, the
     resulting family fails point separation on `SpikeTrain 1`: `{log(e^{-1} + e^{-3})}` and
     `{-1, -3}` are distinct `1`-separated spike trains with identical `lsmFunctional (fun _ => c)`;
(iii) The literal p. 6 set condition `∀ t s, |t - s| ≤ Δ → u t + u s < 2` (omitting `t ≠ s`)
      forces `u t = 0` for every `t : ℝ` whenever `Δ ≥ 0`. -/
theorem erratum_sec3_literal_lsm_filter_not_time_invariant :
    (let literalLSMFilter : (ℝ → ℝ) → FullSpikeTrain 1 → ℝ → ℝ :=
       fun b u t => ∑' s : ℝ, (u.spikes ∩ Set.Iic t).indicator (fun s => b s * Real.exp (s - t)) s
     let b : ℝ → ℝ := fun s => (1 + s ^ 2)⁻¹
     let u₀ : FullSpikeTrain 1 :=
       { spikes := {0}
         sep := by rintro s₁ rfl s₂ rfl hne; exact absurd rfl hne }
     Continuous b ∧
     (∀ s, |b s| ≤ 1) ∧
     literalLSMFilter b (shiftSpikeTrain 1 u₀) 1 = 1 / 2 ∧
     literalLSMFilter b u₀ (1 - 1) = 1 ∧
     literalLSMFilter b (shiftSpikeTrain 1 u₀) 1 ≠ literalLSMFilter b u₀ (1 - 1)) ∧
    (∃ u₁ u₂ : SpikeTrain 1, u₁ ≠ u₂ ∧
      ∀ c : ℝ, lsmFunctional (fun _ => c) u₁ = lsmFunctional (fun _ => c) u₂) ∧
    (∀ (Δ : ℝ), 0 ≤ Δ → ∀ (u : ℝ → ℕ),
      (∀ t s : ℝ, |t - s| ≤ Δ → u t + u s < 2) → ∀ t : ℝ, u t = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let b : ℝ → ℝ := fun s => (1 + s ^ 2)⁻¹
    let u₀ : FullSpikeTrain 1 :=
      { spikes := {0}
        sep := by rintro s₁ rfl s₂ rfl hne; exact absurd rfl hne }
    have hbcont : Continuous b := by
      unfold b
      refine Continuous.inv₀ (by fun_prop) fun s => by positivity
    have hbbdd : ∀ s, |b s| ≤ 1 := fun s => by
      have hge1 : 1 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ hge1
    have h1 : (∑' s : ℝ, ((shiftSpikeTrain 1 u₀).spikes ∩ Set.Iic 1).indicator
        (fun s => b s * Real.exp (s - 1)) s) = 1 / 2 := by
      have hsp : (shiftSpikeTrain 1 u₀).spikes = {1} := by
        ext s; simp [shiftSpikeTrain, u₀]
      rw [hsp, tsum_eq_single (1 : ℝ)]
      · have hmem1 : (1 : ℝ) ∈ ({1} : Set ℝ) ∩ Set.Iic 1 := ⟨rfl, le_rfl⟩
        rw [Set.indicator_of_mem hmem1]; simp [b]; norm_num
      · intro s hs
        rw [Set.indicator_of_notMem (fun h => hs h.1)]
    have h2 : (∑' s : ℝ, (u₀.spikes ∩ Set.Iic (1 - 1)).indicator
        (fun s => b s * Real.exp (s - (1 - 1))) s) = 1 := by
      rw [tsum_eq_single (0 : ℝ)]
      · have hmem0 : (0 : ℝ) ∈ u₀.spikes ∩ Set.Iic (1 - 1) := ⟨rfl, by norm_num⟩
        rw [Set.indicator_of_mem hmem0]; simp [b]
      · intro s hs
        rw [Set.indicator_of_notMem (fun h => hs h.1)]
    refine ⟨hbcont, hbbdd, h1, h2, ?_⟩
    rw [h1, h2]
    norm_num
  · let s0 : ℝ := Real.log (Real.exp (-1) + Real.exp (-3))
    have hs0_pos : 0 < Real.exp (-1) + Real.exp (-3) := by positivity
    have hs0_le1 : Real.exp (-1) + Real.exp (-3) ≤ 1 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact he)
      have h3 : Real.exp (-3) ≤ 1 / 2 := by
        calc
          Real.exp (-3) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ 1 / 2 := h1
      linarith
    let u₁ : SpikeTrain 1 :=
      { spikes := {s0}
        nonpos := by rintro _ rfl; exact Real.log_nonpos hs0_pos.le hs0_le1
        sep := by rintro _ rfl _ rfl hne; exact absurd rfl hne }
    let u₂ : SpikeTrain 1 :=
      { spikes := {-1, -3}
        nonpos := by rintro s (rfl | rfl) <;> norm_num
        sep := by
          rintro s₁ (rfl | rfl) s₂ (rfl | rfl) hne
          · exact absurd rfl hne
          · norm_num
          · norm_num
          · exact absurd rfl hne }
    refine ⟨u₁, u₂, ?_, fun c => ?_⟩
    · intro heq
      have hmem : (-1 : ℝ) ∈ u₁.spikes := by
        rw [heq]; simp [u₂]
      have hs0_eq : s0 = -1 := by simpa [u₁] using hmem.symm
      have hexp_eq : Real.exp s0 = Real.exp (-1) := by rw [hs0_eq]
      rw [Real.exp_log hs0_pos] at hexp_eq
      linarith [Real.exp_pos (-3 : ℝ)]
    · have hv1 : lsmFunctional (fun _ => c) u₁ = c * (Real.exp (-1) + Real.exp (-3)) := by
        unfold lsmFunctional
        rw [tsum_eq_single s0]
        · rw [Set.indicator_of_mem (show s0 ∈ u₁.spikes from rfl)]
          rw [Real.exp_log hs0_pos]
        · intro s hs
          have hnot : s ∉ u₁.spikes := by simpa [u₁] using hs
          rw [Set.indicator_of_notMem hnot]
      have hv2 : lsmFunctional (fun _ => c) u₂ = c * (Real.exp (-1) + Real.exp (-3)) := by
        unfold lsmFunctional
        have hsupp : ∀ s : ℝ, s ∉ ({-1, -3} : Finset ℝ) →
            u₂.spikes.indicator (fun s => c * Real.exp s) s = 0 := by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          rw [Set.indicator_of_notMem (by simp [u₂, hs.1, hs.2])]
        rw [tsum_eq_sum hsupp]
        have hne13 : (-1 : ℝ) ≠ -3 := by norm_num
        rw [Finset.sum_pair hne13, Set.indicator_of_mem (by simp [u₂]),
          Set.indicator_of_mem (by simp [u₂])]
        ring
      rw [hv1, hv2]
  · intro Δ hΔ u hcond t
    have h := hcond t t (by simpa using hΔ)
    omega

end QatlibQuantumMachineLearning.Papers.UnifiedQRC24

