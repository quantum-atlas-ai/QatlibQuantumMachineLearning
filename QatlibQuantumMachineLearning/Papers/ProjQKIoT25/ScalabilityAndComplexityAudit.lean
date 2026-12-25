module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-
Quantum and classical scalability bounds, execution counts, and asymptotic complexity errata/repairs
(§5.1, p. 8; §6, p. 9) for D'Amore et al. (Array 29 (2026) 100695, arXiv:2505.14593v2).
-/

namespace QatlibQuantumMachineLearning.Papers.ProjQKIoT25

section Section_C010

/-!
# Feature-map computing-time cost model (`C_Fmap ≈ O(D · J · S)`)

Formalization target for Sec. 5.1 (physical page 8, left column, second paragraph, anchor `p8-6`)
of *Assessing projected quantum kernels for the classification of IoT data*.

The authors model the quantum-component feature-map evaluation cost `C_Fmap` as a function of
the circuit depth `D` counted in two-qubit gates only (the hardware bottleneck), the number `J`
of commuting-observable measurement groups, and the number `S` of measurement shots, stating
`C_{Fmap} ≈ O(D · J · S)` without an explicit constant or lower bound. In the same paragraph they
specify `J = 1` for QK and `J = 3` for PQK and state that `J` can be treated as a constant in the
asymptotic analysis.
-/



namespace C010

/-- Computing-time cost model `C_Fmap` per record for evaluating the feature map:
`J` commuting-observable measurement groups, each measured with `S` shots, and each shot executing
a circuit of two-qubit gate depth `D` with execution time `t_layer * D + t_overhead`.
`t_layer ≥ 0` is the time per unit of two-qubit depth and `t_overhead ≥ 0` is the constant time
overhead per shot (single-qubit gates and readout; `t_overhead = 0` gives pure two-qubit-depth time). -/
def featureMapCost (t_layer t_overhead : ℝ) (D J S : ℕ) : ℝ :=
  (J : ℝ) * (S : ℝ) * (t_layer * (D : ℝ) + t_overhead)

/-- **Claim `c010` (`p8-6`, literal `C_{Fmap} ≈ O(D · J · S)`):**
In the feature-map cost model, for every non-negative time per two-qubit depth unit `t_layer` and
every non-negative per-shot overhead `t_overhead`, and for every fixed measurement-group count `J`
(treated as a constant in the asymptotic analysis, e.g. `J = 1` for QK or `J = 3` for PQK),
`C_Fmap` is bounded above by `O(D · J · S)` along `Filter.atTop` on `(D, S) ∈ ℕ × ℕ` with a constant
independent of `D` and `S`. This asserts only a Big-O upper bound (no lower bound, no fixed constant,
and no exact equality). -/
def Candidate : Prop :=
  ∀ (t_layer t_overhead : ℝ) (J : ℕ), 0 ≤ t_layer → 0 ≤ t_overhead →
    Asymptotics.IsBigO Filter.atTop
      (fun p : ℕ × ℕ => featureMapCost t_layer t_overhead p.1 J p.2)
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (J : ℝ) * (p.2 : ℝ))

end C010

open C010 in
/-- §5.1, p. 8 (`c010`): feature-map cost `C_Fmap = O(D · J · S)`. -/
theorem fmap_cost_product_bound : C010.Candidate := by
  intro t_layer t_overhead J h_tl h_to
  refine Asymptotics.IsBigO.of_bound (t_layer + t_overhead) ?_
  refine Filter.eventually_atTop_prod_self'.2 ⟨1, ?_⟩
  intro k hk l _hl
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hJ' : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hf0 : 0 ≤ featureMapCost t_layer t_overhead k J l := by
    unfold featureMapCost
    exact mul_nonneg (mul_nonneg hJ' hl0) (add_nonneg (mul_nonneg h_tl hk0) h_to)
  have hg0 : 0 ≤ (k : ℝ) * (J : ℝ) * (l : ℝ) :=
    mul_nonneg (mul_nonneg hk0 hJ') hl0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0, abs_of_nonneg hg0]
  unfold featureMapCost
  have hJS : (J : ℝ) * (l : ℝ) ≤ (k : ℝ) * (J : ℝ) * (l : ℝ) := by
    calc
      (J : ℝ) * (l : ℝ) = 1 * ((J : ℝ) * (l : ℝ)) := (one_mul _).symm
      _ ≤ (k : ℝ) * ((J : ℝ) * (l : ℝ)) :=
          mul_le_mul_of_nonneg_right hk' (mul_nonneg hJ' hl0)
      _ = (k : ℝ) * (J : ℝ) * (l : ℝ) := by ring
  have h1 : (J : ℝ) * (l : ℝ) * (t_layer * (k : ℝ) + t_overhead)
      = t_layer * ((k : ℝ) * (J : ℝ) * (l : ℝ)) + t_overhead * ((J : ℝ) * (l : ℝ)) := by
    ring
  have h2 : t_overhead * ((J : ℝ) * (l : ℝ))
      ≤ t_overhead * ((k : ℝ) * (J : ℝ) * (l : ℝ)) :=
    mul_le_mul_of_nonneg_left hJS h_to
  rw [h1]
  linarith

end Section_C010

section Section_C012

/-!
# Feature-map execution counts in QK and PQK (`N^2` vs `N`)

Formalization target for the last sentence of Sec. 5.1, second paragraph on physical page 8
(left column, anchor `p8-6`) of *Assessing projected quantum kernels for the classification of
IoT data* (`2505.14593v2` / Array 29 (2026) 100695):

> Finally, it must be considered that each feature map must be executed `N^2` times in QK
> (because the overlap must be computed for each couple of records), and `N` times in PQK
> (because each record needs to be projected into the classical space through the measurement
> operations).

The target keeps the literal exact counts `N^2` and `N` of the original text (no `O(·)` bound,
no `choose N 2`, and no extra antecedent assumptions on `N` or on the dataset).
-/


namespace C012

/-- Schedule of record-index couples for overlap-based QK evaluation on an `N`-record dataset:
all `N * N = N^2` ordered index pairs `(i, j)` of the square Gram matrix `K_ij = k(x_i, x_j)`
(Eq. (6)), i.e. overlap computed for each index couple without symmetry reduction. -/
def qkOverlapSchedule (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)

/-- Overlap-based QK Gram evaluation with quantum feature map `φ : X → S` (Eq. (8) or Eq. (10)
encoding records `X` into quantum states `S`) and state overlap `ov` (Eq. (9)/(10)/(11)).
Each scheduled record couple `(data i, data j)` is processed by one quantum overlap circuit
evaluation of the feature map on that couple, producing `ov (φ (data i)) (φ (data j))` and
logged as one feature-map execution `(data i, data j)` in the quantum execution trace (second
component). The first component is the `N × N` Gram matrix (list of rows) of overlap values.
The `J` measurement groups and `S` shots inside one feature-map evaluation are costed
separately in `C_Fmap` (`c010`), not as extra trace entries. -/
def qkGramRun {X S : Type} (φ : X → S) (ov : S → S → ℝ) {N : ℕ} (data : Fin N → X) :
    List (List ℝ) × List (X × X) :=
  ((List.finRange N).map fun i => (List.finRange N).map fun j => ov (φ (data i)) (φ (data j)),
   (qkOverlapSchedule N).map fun p => (data p.1, data p.2))

/-- Classical Gram matrix computation on already projected feature vectors `vs`:
`kCl` is evaluated purely classically on pairs of vectors and performs no quantum feature-map
execution (Sec. 5.1, `p8-7`: for PQK the Gram matrix is computed in the classical component). -/
def classicalGram {V : Type} (kCl : V → V → ℝ) (vs : List V) : List (List ℝ) :=
  vs.map fun v => vs.map fun w => kCl v w

/-- Projection-based PQK evaluation with quantum feature map `φ : X → S` and measurement
projection `mproj : S → V` of an encoded quantum state into a classical expectation vector
(Sec. 4: components `Tr(O ρ(x)_M)`, Eq. (14)). Each record `data i` undergoes one feature-map
measurement projection `mproj (φ (data i))`, logging one feature-map execution `data i` in the
quantum execution trace (second component). The PQK Gram matrix `classicalGram kCl vecs` is
then built classically from the `N` projected vectors with zero further quantum executions. -/
def pqkProjectionRun {X S V : Type} (φ : X → S) (mproj : S → V) (kCl : V → V → ℝ) {N : ℕ}
    (data : Fin N → X) : List (List ℝ) × List X :=
  let vecs := (List.finRange N).map fun i => mproj (φ (data i))
  (classicalGram kCl vecs, (List.finRange N).map fun i => data i)

/-- **Claim `c012` (`p8-6`, literal execution counts):**
On any dataset of `N` records (`data : Fin N → X`), for every quantum feature map `φ : X → S`,
state overlap `ov`, measurement projection `mproj`, and classical kernel `kCl` on projected
vectors, the feature map is executed `N^2` times in QK (overlap computed for each of the `N^2`
record couples of the square Gram matrix schedule) and `N` times in PQK (each record projected
once into classical space via measurements, with the Gram matrix computed classically
afterwards). Both numbers are exact equalities with the original literal expressions `N ^ 2`
and `N`, with no side conditions on `N`, `data`, or the maps. -/
def Candidate : Prop :=
  ∀ (X S V : Type) (φ : X → S) (ov : S → S → ℝ) (mproj : S → V) (kCl : V → V → ℝ)
    (N : ℕ) (data : Fin N → X),
    (qkGramRun φ ov data).2.length = N ^ 2 ∧
      (pqkProjectionRun φ mproj kCl data).2.length = N

end C012

/-!
# Proof of `C012.Candidate` (feature-map execution counts in QK and PQK)

The QK execution trace is the image of the square overlap schedule
`C012.qkOverlapSchedule N`, whose length is `N * N = N ^ 2`; the PQK execution trace is
the image of `List.finRange N`, whose length is `N`. Both counts are the literal numbers stated in
the last sentence of Sec. 5.1 on physical page 8 (`p8-6`).
-/


/-- A `flatMap` whose blocks all have length `n` has length `l.length * n`. -/
private theorem flatMap_length {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, h a, List.length_cons, ih, Nat.add_mul,
      Nat.one_mul]
    rw [Nat.add_comm n (as.length * n)]

/-- §5.1, p. 8 (`c012`, restricted): explicit uncached ordered-pair QK schedule uses `N²` executions and per-record PQK projection uses `N` executions. -/
theorem qk_pqk_uncached_execution_counts : C012.Candidate := by
  intro X S V φ ov mproj kCl N data
  have hs := flatMap_length (List.finRange N)
    (fun i => (List.finRange N).map fun j => (i, j)) N (fun _ => by simp)
  refine ⟨?_, ?_⟩
  · show (((List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)).map
      fun p => (data p.1, data p.2)).length = N ^ 2
    rw [List.length_map, hs, List.length_finRange, pow_two]
  · show ((List.finRange N).map fun i => data i).length = N
    simp

end Section_C012

section Section_C013

noncomputable section

open Filter
open scoped BigOperators

namespace C013

/-- Squared Euclidean distance `||x - y||^2` on `R^n`, written explicitly as a coordinate sum. -/
def sqEuclideanDist {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (x k - y k) ^ 2

/-- RBF (Gaussian) kernel of Eq. (7): `k_RBF(x, x') = exp(-γ ||x - x'||^2)`. -/
def rbfKernel (γ : ℝ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  Real.exp (-γ * sqEuclideanDist x y)

/-- Gram matrix of Eq. (6) on `N` records: `K i j = k (x i) (x j)`. -/
def gramMatrix {N n : ℕ} (k : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (xs : Fin N → Fin n → ℝ) : Fin N → Fin N → ℝ :=
  fun i j => k (xs i) (xs j)

/-- Cost trace of one coordinate's squared difference: value `(a - b)^2` and 3 elementary
arithmetic operations (subtract, square, accumulate into the running sum). -/
def coordSqDiffTrace (a b : ℝ) : ℝ × ℕ := ((a - b) ^ 2, 3)

/-- Squared Euclidean distance evaluated over all `n` coordinates, returning its value together
with the total number of charged coordinate operations. -/
def sqDistTrace {n : ℕ} (x y : Fin n → ℝ) : ℝ × ℕ :=
  (∑ k : Fin n, (coordSqDiffTrace (x k) (y k)).1,
    ∑ k : Fin n, (coordSqDiffTrace (x k) (y k)).2)

/-- One classical RBF kernel evaluation: squared-distance trace, one scalar multiplication by
`-γ`, and one unit-cost exponential evaluation. The value and cost share one definition. -/
def rbfKernelTrace (γ : ℝ) {n : ℕ} (x y : Fin n → ℝ) : ℝ × ℕ :=
  (Real.exp (-γ * (sqDistTrace x y).1), (sqDistTrace x y).2 + 1 + 1)

/-- Full classical Gram-matrix computation for classical SVM: returns the Gram matrix `K` of
Eq. (6)-(7) on all `N^2` ordered pairs together with the sum of per-entry operation counts of
`rbfKernelTrace` (whose value component is definitionally the same entry `K i j`). -/
def gramComputeTrace (γ : ℝ) {N n : ℕ} (xs : Fin N → Fin n → ℝ) :
    (Fin N → Fin N → ℝ) × ℕ :=
  (gramMatrix (rbfKernel γ) xs,
    ∑ p : Fin N × Fin N, (rbfKernelTrace γ (xs p.1) (xs p.2)).2)

/-- **SourceD01N86 `c013` (Sec. 5.1, p. 8):** in the classical component of classical SVM, computing
the Gram matrix (Eq. (6) with the RBF kernel of Eq. (7)) costs `O(N^2 · n)` as `N` and `n` tend to
infinity, uniformly in the hyperparameter `γ` and in all datasets `X` of `N` records with `n`
features. -/
def Candidate : Prop :=
  ∀ (γ : ℝ) (X : ∀ p : ℕ × ℕ, Fin p.1 → Fin p.2 → ℝ),
    Asymptotics.IsBigO (atTop : Filter (ℕ × ℕ))
      (fun p : ℕ × ℕ => ((gramComputeTrace γ (X p)).2 : ℝ))
      (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 2 * (p.2 : ℝ))

end C013

end

open Filter
open C013

/-- §5.1, p. 8 (`c013`): classical Gram-matrix construction for PQK and classical SVM costs `O(N² · n)`. -/
theorem classical_gram_cost_pqk_and_svm : C013.Candidate := by
  intro γ X
  apply Asymptotics.IsBigO.of_bound 5
  rw [Filter.eventually_atTop]
  refine ⟨(0, 1), ?_⟩
  rintro ⟨N, n⟩ hp
  have hn : 1 ≤ n := hp.2
  have hcost : ((gramComputeTrace γ (X (N, n))).2 : ℝ) =
      (N : ℝ) ^ 2 * (3 * (n : ℝ) + 2) := by
    simp only [gramComputeTrace, rbfKernelTrace, sqDistTrace, coordSqDiffTrace,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hcost]
  have hNn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hn
  have hL : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (3 * (n : ℝ) + 2) := by
    apply mul_nonneg hNn
    linarith
  have hR : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (n : ℝ) := by
    apply mul_nonneg hNn
    linarith
  rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg hR]
  have heq : (5 : ℝ) * ((N : ℝ) ^ 2 * (n : ℝ)) = (N : ℝ) ^ 2 * (5 * (n : ℝ)) := by ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ hNn
  linarith

end Section_C013

section Section_C014

noncomputable section

open Filter
open scoped BigOperators

namespace C014

/-- The three PQK projection strategies of Sec. 4: `m = 1`, `m = 2`, and the
combined `m = {1,2}` scenario. -/
inductive ProjectionStrategy where
  | single : ProjectionStrategy
  | pair : ProjectionStrategy
  | combined : ProjectionStrategy

/-- Projected classical feature dimension for `n` qubits/features. The first two
strategies use `n` qubit subsets and three Pauli observables, hence `3n`; the
combined strategy uses both families, hence `6n`. At `n = 6` these are `18`, `18`,
and `36`. -/
def projectionDim (n : ℕ) : ProjectionStrategy → ℕ
  | ProjectionStrategy.single => 3 * n
  | ProjectionStrategy.pair => 3 * n
  | ProjectionStrategy.combined => 6 * n

/-- Squared Euclidean distance on the projected classical feature space. -/
def sqEuclideanDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (x k - y k) ^ 2

/-- The PQK kernel of Eq. (14), written on the projected feature vectors. -/
def pqkKernel (γ : ℝ) {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.exp (-γ * sqEuclideanDist x y)

/-- Cost trace of one coordinate's squared difference: value `(a - b)^2` and three
elementary arithmetic operations (subtract, square, accumulate into the running sum). -/
def coordSqDiffTrace (a b : ℝ) : ℝ × ℕ := ((a - b) ^ 2, 3)

/-- Squared Euclidean distance evaluated over all `d` coordinates, returning its value
together with the total number of charged coordinate operations. -/
def sqDistTrace {d : ℕ} (x y : Fin d → ℝ) : ℝ × ℕ :=
  (∑ k : Fin d, (coordSqDiffTrace (x k) (y k)).1,
    ∑ k : Fin d, (coordSqDiffTrace (x k) (y k)).2)

/-- One classical PQK kernel evaluation: squared-distance trace, one scalar
multiplication by `-γ`, and one unit-cost exponential evaluation. -/
def pqkKernelTrace (γ : ℝ) {d : ℕ} (x y : Fin d → ℝ) : ℝ × ℕ :=
  (Real.exp (-γ * (sqDistTrace x y).1), (sqDistTrace x y).2 + 1 + 1)

/-- Classical Gram-matrix computation for PQK: returns the `N × N` Gram matrix on
all `N^2` ordered pairs together with the sum of per-entry operation counts of
`pqkKernelTrace`. -/
def pqkGramComputeTrace (γ : ℝ) {N d : ℕ} (X : Fin N → Fin d → ℝ) :
    (Fin N → Fin N → ℝ) × ℕ :=
  ((fun i j => (pqkKernelTrace γ (X i) (X j)).1),
    ∑ p : Fin N × Fin N, (pqkKernelTrace γ (X p.1) (X p.2)).2)

/-- **SourceD01N86 `c014` (Sec. 5.1, p. 8):** the classical component of PQK computes
its Gram matrix at cost `O(N^2 · n)`. Here `n` is the number of features/qubits and the
projected feature dimension is a constant multiple of `n`: for the three projection
strategies of Sec. 4 the dimensions at `n = 6` are `18`, `18`, and `36`, and for every
`n` they are `3n`, `3n`, and `6n`. The cost is the sum over all `N^2` ordered pairs of
the `3d + 2` elementary operations used by one PQK kernel evaluation on projected
vectors of dimension `d`. The big-O bound is uniform in `γ` and in the dataset family. -/
def Candidate : Prop :=
  projectionDim 6 ProjectionStrategy.single = 18 ∧
    projectionDim 6 ProjectionStrategy.pair = 18 ∧
    projectionDim 6 ProjectionStrategy.combined = 36 ∧
    (∀ (n : ℕ) (s : ProjectionStrategy),
        ∃ c : ℕ, (c = 3 ∨ c = 6) ∧ projectionDim n s = c * n) ∧
    ∀ (γ : ℝ) (s : ProjectionStrategy)
      (X : (p : ℕ × ℕ) → Fin p.1 → Fin (projectionDim p.2 s) → ℝ),
      Asymptotics.IsBigO (atTop : Filter (ℕ × ℕ))
        (fun p : ℕ × ℕ => ((pqkGramComputeTrace γ (X p)).2 : ℝ))
        (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 2 * (p.2 : ℝ))

end C014

end

noncomputable section

open Filter
open scoped BigOperators

/-- §5.1, p. 8 (`c014`): SMO QP training with a precomputed Gram matrix costs `O(N²)`. -/
theorem classical_smo_qp_cost : C014.Candidate := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [C014.projectionDim]
  · simp [C014.projectionDim]
  · simp [C014.projectionDim]
  · intro n s
    cases s with
    | single =>
        exact ⟨3, Or.inl rfl, by simp [C014.projectionDim]⟩
    | pair =>
        exact ⟨3, Or.inl rfl, by simp [C014.projectionDim]⟩
    | combined =>
        exact ⟨6, Or.inr rfl, by simp [C014.projectionDim]⟩
  · intro γ s X
    apply Asymptotics.IsBigO.of_bound (20 : ℝ)
    rw [Filter.eventually_atTop_prod_self]
    refine ⟨1, ?_⟩
    intro N n hN hn
    have hd : C014.projectionDim n s ≤ 6 * n := by
      cases s <;> simp [C014.projectionDim] <;> omega
    have hcost :
        (C014.pqkGramComputeTrace γ (X (N, n))).2 =
          N * N * (C014.projectionDim n s * 3 + 2) := by
      simp [C014.pqkGramComputeTrace,
        C014.pqkKernelTrace, C014.sqDistTrace,
        C014.coordSqDiffTrace, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    have hbound :
        (C014.pqkGramComputeTrace γ (X (N, n))).2 ≤
          N * N * (20 * n) := by
      rw [hcost]
      apply Nat.mul_le_mul_left
      omega
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    calc
      ((C014.pqkGramComputeTrace γ (X (N, n))).2 : ℝ) ≤
          ((N * N * (20 * n) : ℕ) : ℝ) := by exact_mod_cast hbound
      _ = 20 * (((N : ℝ) ^ 2) * (n : ℝ)) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, pow_two,
          mul_assoc, mul_comm, mul_left_comm]

end

end Section_C014

section Section_C015

/-!
# Assessing Projected Quantum Kernels: Classical Training Time

Source: D'Amore et al., *Assessing Projected Quantum Kernels for the
Classification of IoT Data*, Array 29 (2026) 100695, §5.1, p. 8, `p8-7`.

For each of classical SVM and PQK, the classical training time is the sum of
the time for the Gram matrix and the time for solving the quadratic program
from a precomputed Gram matrix. The target keeps the paper's two asymptotic
cost assumptions explicit and states the resulting bound for each algorithm
separately. The limit is in the number `N` of records for a fixed positive
number `n` of features. The subsequent simplification using `n ≪ N` is not
part of this target.
-/



namespace C015

open Filter

/-- **Classical SVM and PQK training complexity (§5.1, p. 8, `p8-7`)**:
if Gram computation for SVM and PQK costs `O(N² n)` and the corresponding
quadratic-program solve from a precomputed Gram matrix costs `O(N²)`, then
the sum of both classical phases costs `O(N² n)` for each algorithm. -/
def Candidate : Prop :=
  ∀ (svmGramTime pqkGramTime : ℕ → ℕ → ℝ)
      (svmQpTime pqkQpTime : ℕ → ℝ),
      (∀ n, (fun N => svmGramTime N n) =O[atTop] fun N => (N : ℝ) ^ 2 * n) →
      (∀ n, (fun N => pqkGramTime N n) =O[atTop] fun N => (N : ℝ) ^ 2 * n) →
      (svmQpTime =O[atTop] fun N => (N : ℝ) ^ 2) →
      (pqkQpTime =O[atTop] fun N => (N : ℝ) ^ 2) →
      ∀ n, 0 < n →
        (((fun N => svmGramTime N n + svmQpTime N) =O[atTop]
            fun N => (N : ℝ) ^ 2 * n) ∧
        ((fun N => pqkGramTime N n + pqkQpTime N) =O[atTop]
            fun N => (N : ℝ) ^ 2 * n))

end C015

open Filter

/-- §5.1, p. 8 (`c015`): combined classical Gram + QP cost for SVM and PQK is `O(N² · n)`. -/
theorem svm_and_pqk_classical_total_cost :
    C015.Candidate := by
  intro svmGramTime pqkGramTime svmQpTime pqkQpTime hsvmGram hpqkGram hsvmQp hpqkQp n hn
  constructor
  · have hsvmQp' : svmQpTime =O[atTop] fun N => (N : ℝ) ^ 2 * n := by
      refine (hsvmQp.const_mul_right (Nat.cast_ne_zero.mpr hn.ne')).congr_right ?_
      intro N
      ring
    exact (hsvmGram n).add hsvmQp'
  · have hpqkQp' : pqkQpTime =O[atTop] fun N => (N : ℝ) ^ 2 * n := by
      refine (hpqkQp.const_mul_right (Nat.cast_ne_zero.mpr hn.ne')).congr_right ?_
      intro N
      ring
    exact (hpqkGram n).add hpqkQp'

end Section_C015

section Section_C016

namespace C016

/-!
# Classical `O(N²)` training time of the standard quantum kernel (QK)

Fixed source: D'Amore et al., *Assessing Projected Quantum Kernels for the Classification
of IoT Data*, fixed edition `2505.14593v2` (Array 29 (2026) 100695), Section 5.1, page 8,
anchor `p8-7` (claim `c016`).

The source paragraph derives the classical component cost of QK from two stated inputs:
* for QK, the Gram matrix is provided by the quantum component, so no Gram matrix is
  constructed inside the classical component (classical Gram construction cost `0`);
* using algorithms like Sequential Minimal Optimization (SMO) [38] with a pre-computed
  Gram matrix, the practical training time of the SVM is `O(N²)` when solving the QP of
  Eq. (2) for the Lagrange multipliers.

`Candidate` formalises the resulting classical-component bound for QK alone: given the
source's `O(N²)` premise on the precomputed-Gram QP training time `qp`, QK's classical
component time is `O(N²)` along `N → ∞` for every feature dimension `n`, with no `N² · n`
Gram-construction factor. It does not assert bounds on the quantum component, on SVM or
PQK classical Gram construction, or on SMO's worst-case convergence rate.
-/

/-- Classical Gram-matrix construction cost for QK: `0`, because the Gram matrix has
already been computed by the quantum component (§5.1, p.8, `p8-7`). -/
def qkGramClassicalCost (_N _n : ℕ) : ℝ := 0

/-- Total classical training time of QK on `N` records with `n` features: the classical
Gram construction cost (`0` for QK) plus the precomputed-Gram QP/SMO training time `qp N`
(§5.1, p.8, `p8-7`). -/
def qkClassicalTime (qp : ℕ → ℝ) (N n : ℕ) : ℝ :=
  qkGramClassicalCost N n + qp N

/-- **QK classical time complexity `O(N²)` (`c016`, §5.1 p.8, `p8-7`).**
"Instead, for QK, the classic time complexity is O(N²), since the Gram matrix has been
computed in the quantum component." The premise `hqp` is the source's stated practical
training time bound for SMO with a pre-computed Gram matrix ("Using algorithms like
Sequential Minimal Optimization (SMO) [38] with a pre-computed Gram matrix, the practical
training time of the SVM is O(N²)"). -/
def Candidate : Prop :=
  ∀ (qp : ℕ → ℝ),
    Asymptotics.IsBigO Filter.atTop qp (fun N : ℕ => (N : ℝ) ^ 2) →
    ∀ n : ℕ,
      Asymptotics.IsBigO Filter.atTop (fun N : ℕ => qkClassicalTime qp N n)
        (fun N : ℕ => (N : ℝ) ^ 2)

end C016

/-- §5.1, p. 8 (`c016`): classical QP cost for QK with quantum-supplied Gram matrix is `O(N²)`. -/
theorem qk_classical_total_cost : C016.Candidate := by
  intro qp hqp n
  have h : (fun N : ℕ => C016.qkClassicalTime qp N n) = qp := by
    funext N
    exact zero_add (qp N)
  rw [h]
  exact hqp

end Section_C016

section Section_C017

/-
# Assessing Projected Quantum Kernels: Simplification Using `n ≪ N`

Source: D'Amore et al., *Assessing Projected Quantum Kernels for the
Classification of IoT Data*, fixed edition `2505.14593v2`, §5.1, p. 8,
anchors `p8-5` and `p8-7`.

The paper evaluates cost in the number `N` of records and the number `n` of
features. It derives classical-component bounds `O(N² · n)` for SVM and PQK,
and `O(N²)` for QK, then infers `O(N²)` for all three from `n ≪ N`.

A joint asymptotic index `k` makes that informal relation precise. The
hypothesis below is `n k = o(N k)` along the same filter as all three cost
bounds. In particular, it does not assume that `n` is fixed or `O(1)`.
-/



namespace C017

/-- **Classical-component simplification (§5.1, p. 8, `p8-7`).**
For any joint feature-count and record-count regimes `n` and `N`, the paper's
`n ≪ N` is represented by `n =o[atTop] N`. Given the source's total
classical-time bounds for SVM, PQK, and QK, the conclusion asserts an
`O(N²)` classical-time bound for each of the three algorithms. The three
functions denote only classical components; quantum execution costs are
outside this target. -/
def Candidate : Prop :=
  ∀ (n N : ℕ → ℕ) (svmTime pqkTime qkTime : ℕ → ℝ),
    Asymptotics.IsLittleO Filter.atTop
        (fun k => (n k : ℝ)) (fun k => (N k : ℝ)) →
    Asymptotics.IsBigO Filter.atTop svmTime
        (fun k => (N k : ℝ) ^ 2 * (n k : ℝ)) →
    Asymptotics.IsBigO Filter.atTop pqkTime
        (fun k => (N k : ℝ) ^ 2 * (n k : ℝ)) →
    Asymptotics.IsBigO Filter.atTop qkTime
        (fun k => (N k : ℝ) ^ 2) →
    (Asymptotics.IsBigO Filter.atTop svmTime (fun k => (N k : ℝ) ^ 2) ∧
      Asymptotics.IsBigO Filter.atTop pqkTime (fun k => (N k : ℝ) ^ 2) ∧
      Asymptotics.IsBigO Filter.atTop qkTime (fun k => (N k : ℝ) ^ 2))

end C017


/-- Confirmed erratum `e002` (`c017`, §5.1 p. 8): `n = o(N)` (`n(k) = k, N(k) = k²`) does not imply `O(N² · n) = O(N²)`. -/
theorem classical_simplification_little_o_counterexample : ¬
    C017.Candidate := by
  intro h
  have hreal : (fun x : ℝ => x ^ 1) =o[Filter.atTop] (fun x : ℝ => x ^ 2) :=
    Asymptotics.isLittleO_pow_pow_atTop_of_lt (by decide)
  have hnN : (fun k : ℕ => (k : ℝ)) =o[Filter.atTop]
      (fun k : ℕ => ((k * k : ℕ) : ℝ)) := by
    have hcomp := hreal.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one, pow_two, Nat.cast_mul] using hcomp
  obtain ⟨hsvm, -, -⟩ :=
    h (fun k => k) (fun k => k * k)
      (fun k => ((k * k : ℕ) : ℝ) ^ 2 * (k : ℝ))
      (fun k => ((k * k : ℕ) : ℝ) ^ 2 * (k : ℝ))
      (fun k => ((k * k : ℕ) : ℝ) ^ 2)
      hnN (Asymptotics.isBigO_refl _ _) (Asymptotics.isBigO_refl _ _)
      (Asymptotics.isBigO_refl _ _)
  obtain ⟨c, hc⟩ := hsvm.bound
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hc
  let m : ℕ := max a (Nat.ceil c + 1)
  have hm_c : Nat.ceil c + 1 ≤ m := le_max_right _ _
  have hbound := ha m (le_max_left _ _)
  have hbound' : (((m * m : ℕ) : ℝ) ^ 2 * (m : ℝ)) ≤
      (((m * m : ℕ) : ℝ) ^ 2 * c) := by
    simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg, Nat.cast_nonneg,
      mul_nonneg, pow_nonneg, mul_comm c] using hbound
  have hm_sq : (0 : ℝ) < ((m * m : ℕ) : ℝ) ^ 2 := by positivity
  have hm_le : (m : ℝ) ≤ c := le_of_mul_le_mul_left hbound' hm_sq
  have hm_cast : ((Nat.ceil c + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm_c
  rw [Nat.cast_add, Nat.cast_one] at hm_cast
  linarith [Nat.le_ceil c]


end Section_C017

section Section_E002

namespace E002

def Candidate : Prop :=
  ∀ n : ℕ → ℕ,
    Asymptotics.IsLittleO Filter.atTop (fun N : ℕ => (n N : ℝ)) (fun N : ℕ => (N : ℝ)) →
      ∀ T : ℕ → ℝ,
        Asymptotics.IsBigO Filter.atTop T (fun N : ℕ => (N : ℝ) ^ 2 * (n N : ℝ)) →
        Asymptotics.IsBigO Filter.atTop T (fun N : ℕ => (N : ℝ) ^ 2)

end E002

/-- Confirmed erratum `e002` (`c017`, §5.1 p. 8): `n(N) = ⌊√N⌋ = o(N)` yields `N² · ⌊√N⌋ ≠ O(N²)`. -/
theorem classical_simplification_sqrt_counterexample : ¬ E002.Candidate := by
  intro h
  have hn : Asymptotics.IsLittleO Filter.atTop
      (fun N : ℕ => (Nat.sqrt N : ℝ)) (fun N : ℕ => (N : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcsq : 0 < c ^ 2 := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt ((c ^ 2)⁻¹)
    rw [Filter.eventually_atTop]
    refine ⟨max M 1, fun N hN => ?_⟩
    have hMle : M ≤ N := le_trans (le_max_left M 1) hN
    have h1le : (1 : ℕ) ≤ N := le_trans (le_max_right M 1) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h0 : (0 : ℕ) < N := lt_of_lt_of_le Nat.zero_lt_one h1le
      exact_mod_cast h0
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
    have hMc : (c ^ 2)⁻¹ < (N : ℝ) :=
      lt_of_lt_of_le hM (show (M : ℝ) ≤ (N : ℝ) from by exact_mod_cast hMle)
    have hmul := mul_lt_mul_of_pos_right hMc hcsq
    rw [inv_mul_cancel₀ (ne_of_gt hcsq), mul_comm] at hmul
    have hbound : (1 : ℝ) ≤ c ^ 2 * (N : ℝ) := le_of_lt hmul
    have hsqrt : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast Nat.sqrt_le' N
    have hs0 : (0 : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_nonneg _
    have hprod : (c ^ 2 * (N : ℝ) - 1) * (N : ℝ) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr hbound) hN0
    have hsq2 : (Nat.sqrt N : ℝ) ^ 2 ≤ (c * (N : ℝ)) ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg hs0, Real.norm_of_nonneg hN0]
    exact (sq_le_sq₀ hs0 (mul_nonneg (le_of_lt hc) hN0)).mp hsq2
  have hbig : Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => (N : ℝ) ^ 2 * (Nat.sqrt N : ℝ))
      (fun N : ℕ => (N : ℝ) ^ 2 * (Nat.sqrt N : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Filter.Eventually.of_forall (fun _ => le_of_eq (one_mul _).symm)
  have hcon := h (fun N : ℕ => Nat.sqrt N) hn
    (fun N : ℕ => (N : ℝ) ^ 2 * (Nat.sqrt N : ℝ)) hbig
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hcon
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hc
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (N₀ : ℝ) 1) |c|)
  simp only [max_lt_iff] at hk
  rcases hk with ⟨⟨hNk, hk1⟩, hck⟩
  have h1k' : (1 : ℕ) < k := by exact_mod_cast hk1
  have h1k : (1 : ℕ) ≤ k := le_of_lt h1k'
  have hkN₀ : N₀ ≤ k := by
    have hcast : (N₀ : ℝ) ≤ (k : ℝ) := le_of_lt hNk
    exact_mod_cast hcast
  have hkk : k ≤ k * k := by
    have hm := Nat.mul_le_mul (Nat.le_refl k) h1k
    rwa [Nat.mul_one] at hm
  have hN₀k : N₀ ≤ k * k := le_trans hkN₀ hkk
  have hbound := hN₀ (k * k) hN₀k
  have hxpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnorm1 : ‖((k : ℝ) * (k : ℝ)) ^ 2 * (k : ℝ)‖ =
      ((k : ℝ) * (k : ℝ)) ^ 2 * (k : ℝ) := Real.norm_of_nonneg (by positivity)
  have hnorm2 : ‖((k : ℝ) * (k : ℝ)) ^ 2‖ =
      ((k : ℝ) * (k : ℝ)) ^ 2 := Real.norm_of_nonneg (by positivity)
  rw [Nat.sqrt_eq, Nat.cast_mul, hnorm1, hnorm2] at hbound
  have hP : 0 < ((k : ℝ) * (k : ℝ)) ^ 2 := by positivity
  have hkc : (k : ℝ) ≤ c := by nlinarith
  have hcle : c ≤ |c| := le_abs_self c
  linarith

end Section_E002

section Section_C018

/-!
# Assessing Projected Quantum Kernels: Linear Quantum-Component Time of PQK in `N`

Source: D'Amore et al., *Assessing Projected Quantum Kernels for the Classification of IoT Data*,
fixed edition `2505.14593v2` (Array 29 (2026) 100695), §5.1, p. 8, anchor `p8-10` (claim `c018`),
with the inputs stated in anchor `p8-6` of the same section.

> In conclusion, for PQK, since the computing time of the quantum part scales linearly with `N`,
> the overall computing time is asymptotically dominated by the classical part. [...] Therefore,
> the PQK approach has the benefit of reducing the quantum computing time to `O(N)`.

The inputs stated by the source in `p8-6` are the per-execution cost `C_Fmap ≈ O(D · J · S)` and
the execution count: each feature map is executed `N` times in PQK, once per record, because each
record needs to be projected into the classical space through the measurement operations. The
source treats `J` as a constant (`J = 3` in its PQK implementation), `D` as a function of the
feature count `n` (fixed at `n = 6` qubits for this data set), and `S` as the shot count that is
discussed separately in §5.2.

The quantum-component time on `N` records is the sum over the `N` records of the per-record
feature-map cost, using the cost model frozen for claim `c010`. `Candidate` asserts the resulting
`O(N)` bound along `N → ∞` for every fixed `D`, `J` and `S`. It is an upper bound only (no lower
bound and no explicit constant), matching the source's `O(N)`.
-/


open scoped BigOperators

namespace C018

/-- Computing time of one quantum feature-map execution (the cost model of claim `c010` for
`C_Fmap ≈ O(D · J · S)`): `J` commuting-observable measurement groups, each measured with `S` shots,
each shot executing a circuit of two-qubit depth `D` in time `t_layer * D + t_overhead`, where
`t_layer` is the time per unit of two-qubit depth and `t_overhead` the constant per-shot overhead. -/
def featureMapCost (t_layer t_overhead : ℝ) (D J S : ℕ) : ℝ :=
  (J : ℝ) * (S : ℝ) * (t_layer * (D : ℝ) + t_overhead)

/-- Computing time of the quantum component of PQK on a data set of `N` records: one feature-map
execution per record, since every record is projected into the classical space through the
measurement operations (claim `c012`), and each execution costs `featureMapCost` with the fixed
two-qubit depth `D`, measurement-group count `J` and shot count `S` of the chosen feature map and
projection strategy. The Gram matrix is computed afterwards in the classical component and adds
no quantum-component time. -/
def pqkQuantumTime (t_layer t_overhead : ℝ) (D J S : ℕ) (N : ℕ) : ℝ :=
  ∑ _i : Fin N, featureMapCost t_layer t_overhead D J S

/-- **PQK quantum-component time `O(N)` (claim `c018`, §5.1 p. 8, `p8-10`):**
"for PQK, the computing time of the quantum part scales linearly with `N`" and "reducing the
quantum computing time to `O(N)`". For every fixed two-qubit depth `D`, measurement-group count `J`
(`J = 3` in the authors' PQK implementation) and shot count `S`, and for every non-negative time
rate `t_layer` and per-shot overhead `t_overhead`, the quantum-component computing time of PQK on
`N` records is `O(N)` along `Filter.atTop` on `N`, with a constant independent of `N`. -/
def Candidate : Prop :=
  ∀ (t_layer t_overhead : ℝ) (D J S : ℕ), 0 ≤ t_layer → 0 ≤ t_overhead →
    Asymptotics.IsBigO Filter.atTop
      (pqkQuantumTime t_layer t_overhead D J S) (fun N : ℕ => (N : ℝ))

end C018

open scoped BigOperators
open C018

/-- §5.1, p. 8 (`c018`): PQK quantum computing time scales as `O(N)` for fixed `D, J, S`. -/
theorem pqk_quantum_time_linear_fixed_params :
    C018.Candidate := by
  intro t_layer t_overhead D J S h_layer h_overhead
  have h_time :
      pqkQuantumTime t_layer t_overhead D J S = fun N : ℕ =>
        featureMapCost t_layer t_overhead D J S * (N : ℝ) := by
    funext N
    simp only [pqkQuantumTime, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_comm]
  rw [h_time]
  exact Asymptotics.isBigO_const_mul_self _ _ _

end Section_C018

section Section_C019

/-!
# Assessing Projected Quantum Kernels: PQK Overall Time Dominated by the Classical Part

Source: D'Amore et al., *Assessing Projected Quantum Kernels for the Classification of IoT Data*,
fixed edition `2505.14593v2` (Array 29 (2026) 100695), §5.1, p. 8, anchor `p8-10` (claim `c019`),
with the inputs stated in anchors `p8-5`, `p8-6` and `p8-7` of the same section.

> In conclusion, for PQK, since the computing time of the quantum part scales linearly with `N`,
> the overall computing time is asymptotically dominated by the classical part.

The paper partitions the computing time of PQK into two components (`p8-5`): the quantum
component, which executes the feature map once per record (`p8-6`, claim `c012`) at per-execution
cost `C_Fmap ≈ O(D · J · S)` with fixed depth `D`, measurement-group count `J` and shot count `S`
(claim `c018`: `O(N)`), and the classical component, which computes the Gram matrix and solves the
quadratic program from Eq. (2) (`p8-7`, claim `c015`: `O(N² · n)` for a fixed positive number `n`
of features). The overall computing time on `N` records is the sum `T_q(N) + T_c(N)`.

"Asymptotically dominated by the classical part" is formalized by the Landau relation
`T_q =o[atTop] T_c`: for every `c > 0`, eventually `‖T_q(N)‖ ≤ c * ‖T_c(N)‖`, so the quantum
component is asymptotically negligible compared with the classical one and the overall time
`T_q + T_c` has the order of the classical part. `Candidate` takes the paper's two cost bounds as
hypotheses, in the form frozen for `c018` and `c015`, and asserts the domination along `N → ∞`
for every fixed `n > 0`. The paper states only these upper bounds; no lower bound on the classical
time is added to the hypotheses.
-/



open Filter

namespace C019

/-- **PQK overall computing time dominated by the classical part (claim `c019`, §5.1 p. 8, `p8-10`):**
"for PQK, since the computing time of the quantum part scales linearly with `N`, the overall
computing time is asymptotically dominated by the classical part". For every fixed positive number
`n` of features, every quantum-component time `T_q : ℕ → ℝ` that is `O(N)` along `N → ∞` (claim
`c018`) and every classical-component time `T_c : ℕ → ℝ` that is `O(N² * n)` along `N → ∞` (claim
`c015`), the quantum component is little-o of the classical component along `N → ∞`, so the overall
time `T_q + T_c` is asymptotically dominated by `T_c`. -/
def Candidate : Prop :=
  ∀ (pqkQuantumTime pqkClassicalTime : ℕ → ℝ) (n : ℕ), 0 < n →
    (pqkQuantumTime =O[atTop] fun N : ℕ => (N : ℝ)) →
    (pqkClassicalTime =O[atTop] fun N : ℕ => (N : ℝ) ^ 2 * n) →
    pqkQuantumTime =o[atTop] pqkClassicalTime

end C019

/-!
# Refutation of PQK total-time domination from upper bounds alone

The witnesses are `pqkQuantumTime N = N` and `pqkClassicalTime N = 0` for `n = 1`.
Both functions satisfy the frozen Big-O hypotheses, but the quantum time does not
become small relative to the identically zero classical time.
-/


open Filter Asymptotics

/-- Confirmed erratum `e003` (`c019`, §5.1 p. 8): upper bounds `T_q = O(N)` and `T_c = O(N² n)` alone do not imply `T_q = o(T_c)`. -/
theorem pqk_classical_dominance_upper_bounds_counterexample :
    ¬ C019.Candidate := by
  intro h
  have hq : (fun N : ℕ => (N : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ) :=
    isBigO_refl _ atTop
  have hc : (fun _ : ℕ => (0 : ℝ)) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ 2 * (1 : ℕ) := by
    refine IsBigO.of_bound (0 : ℝ) ?_
    filter_upwards with N
    simp
  have ho := h (fun N : ℕ => (N : ℝ)) (fun _ : ℕ => (0 : ℝ)) 1 one_pos hq hc
  have hle := ho.eventuallyLE
  obtain ⟨M, hM⟩ := eventually_atTop.1 hle
  have hN := hM (M + 1) (Nat.le_succ M)
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by
    positivity
  have hnonneg : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hnonneg, norm_zero] at hN
  linarith

end Section_C019

section Section_C020

/-!
Assessing Projected Quantum Kernels for the Classification of IoT Data (`2505.14593v2`),
Section 5.1, Claim `c020`: both the quantum and classical QK cost envelopes are `O(N²)`.

The asymptotic variable is the number `N` of records. The feature-map depth `D`, the number `J`
of commuting-observable measurement groups, and the shot count `S` are fixed for each instance
of the claim. The definitions below are cost envelopes, not exact wall-clock timings.
-/



namespace C020

open Filter

/-- The feature-map cost envelope `C_Fmap ≈ O(D · J · S)` from p. 8, block p8-6. -/
def featureMapCost (D J S : ℕ) : ℝ :=
  (D : ℝ) * (J : ℝ) * (S : ℝ)

/-- QK quantum cost: one feature-map evaluation for each of the `N²` record pairs, with the
fixed per-evaluation cost envelope `D · J · S`. -/
def qkQuantumCost (D J S : ℕ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ 2 * featureMapCost D J S

/-- QK classical training cost envelope with an already computed Gram matrix, namely the paper's
practical `O(N²)` SMO bound. -/
def qkClassicalCost (N : ℕ) : ℝ :=
  (N : ℝ) ^ 2

/-- For every fixed feature map and fixed `D`, `J`, `S`, both QK cost sections are `O(N²)` as
`N → ∞`. -/
def Candidate : Prop :=
  ∀ D J S : ℕ,
    (qkQuantumCost D J S) =O[atTop] (fun N : ℕ => (N : ℝ) ^ 2) ∧
      qkClassicalCost =O[atTop] fun N : ℕ => (N : ℝ) ^ 2

end C020

open Filter

/-- §5.1, p. 8 (`c020`): both quantum and classical sections of QK scale as `O(N²)` for fixed `D, J, S`. -/
theorem qk_quantum_and_classical_quadratic_fixed_params :
    C020.Candidate := by
  intro D J S
  refine ⟨?_, ?_⟩
  · have hF : 0 ≤ C020.featureMapCost D J S := by
      unfold C020.featureMapCost
      positivity
    refine Asymptotics.IsBigO.of_bound
      (C020.featureMapCost D J S) ?_
    filter_upwards with N
    have hN : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    simp only [C020.qkQuantumCost, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hF, abs_of_nonneg hN]
    exact (mul_comm ((N : ℝ) ^ 2)
      (C020.featureMapCost D J S)).le
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with N
    have hN : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    simp only [C020.qkClassicalCost, Real.norm_eq_abs,
      abs_of_nonneg hN, one_mul]
    exact le_refl ((N : ℝ) ^ 2)

end Section_C020

section Section_C021

/-!
# Projected and Standard Quantum Kernel Scalability (`SourceD01N86`, `c021`)

Resource statements from D'Amore et al., *Assessing Projected Quantum Kernels for the
Classification of IoT Data*, Section 5.1, p. 8, and Section 6, p. 9.

The record count is `N`. The sequences `n`, `D`, and `S` give the feature count,
two-qubit circuit depth, and shots per feature-map execution as `N` varies. The source's
depth bound `D = O(n²)` covers all six encodings it lists. QK uses one measurement group,
while PQK uses three. No fixed-parameter hypothesis is imposed on `n`, `D`, or `S`.
-/



namespace C021

open Filter

/-- PQK quantum time: one feature-map execution per record, with three measurement groups. -/
def pqkQuantumTime (D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => (N : ℝ) * (D N : ℝ) * 3 * (S N : ℝ)

/-- QK quantum time: one feature-map execution per ordered record pair, with one group. -/
def qkQuantumTime (D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => (N : ℝ) ^ 2 * (D N : ℝ) * (S N : ℝ)

/-- PQK classical time for the projected Gram matrix and the QP solve. -/
def pqkClassicalTime (n : ℕ → ℕ) : ℕ → ℝ :=
  fun N => (N : ℝ) ^ 2 * (n N : ℝ)

/-- QK classical time when the Gram matrix is supplied by the quantum component. -/
def qkClassicalTime : ℕ → ℝ :=
  fun N => (N : ℝ) ^ 2

/-- Sum of the quantum and classical components for PQK. -/
def pqkOverallTime (n D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => pqkQuantumTime D S N + pqkClassicalTime n N

/-- Sum of the quantum and classical components for QK. -/
def qkOverallTime (D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => qkQuantumTime D S N + qkClassicalTime N

/-- **Claim `c021` (Section 5.1, p. 8; Section 6, p. 9)**.
The source asserts that PQK quantum time is `O(N)`, QK quantum time is `O(N²)`, the PQK
quantum part is dominated by its classical part, and PQK has an overall-complexity advantage
over QK. The last conjunct records only a one-way big-O comparison: the source gives no
lower bound or little-o statement establishing a strict asymptotic separation of total time.
The parameters may vary with `N`; in particular, fixed `n` and fixed `S` are not assumed. -/
def Candidate : Prop :=
  ∀ (n D S : ℕ → ℕ),
    (fun N => (D N : ℝ)) =O[Filter.atTop] (fun N => ((n N : ℝ) ^ 2)) →
    (pqkQuantumTime D S =O[Filter.atTop] (fun N : ℕ => (N : ℝ))) ∧
    (qkQuantumTime D S =O[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ 2)) ∧
    (pqkQuantumTime D S =O[Filter.atTop] pqkClassicalTime n) ∧
    (pqkOverallTime n D S =O[Filter.atTop]
      (fun N : ℕ => (N : ℝ) ^ 2 * (n N : ℝ))) ∧
    (qkOverallTime D S =O[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ 2)) ∧
    (pqkOverallTime n D S =O[Filter.atTop] qkOverallTime D S)

end C021

/-- Confirmed erratum `e004` (`c021`, §5.1 p. 8 & §6 p. 9): without bounded `D · S` and `n`, PQK's `O(N)` quantum bound and overall complexity comparison fail. -/
theorem pqk_overall_advantage_unbounded_params_counterexample :
    ¬ C021.Candidate := by
  intro h
  have hc := h (fun _ => 1) (fun _ => 1) (fun N => N) (by
    simpa only [Nat.cast_one, one_pow] using
      Asymptotics.isBigO_refl (fun _ : ℕ => (1 : ℝ)) Filter.atTop)
  obtain ⟨hpqk, -⟩ := hc
  have h1 : (fun N : ℕ => (N : ℝ)) =o[Filter.atTop]
      fun N : ℕ => (N : ℝ) ^ 2 := by
    simpa only [pow_one] using
      (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (p := 1) (q := 2)
        (by norm_num)).natCast_atTop
  have h2 := h1.const_mul_right (c := 3) (by norm_num)
  have h3 : (fun N : ℕ => (N : ℝ)) =o[Filter.atTop]
      C021.pqkQuantumTime
        (fun _ => 1) (fun N => N) := by
    apply h2.congr_right
    intro N
    simp only [C021.pqkQuantumTime]
    ring
  have hf : ∃ᶠ N : ℕ in Filter.atTop, (N : ℝ) ≠ 0 := by
    apply Filter.eventually_gt_atTop 0 |>.frequently.mono
    intro N hN
    exact_mod_cast ne_of_gt hN
  exact Asymptotics.IsLittleO.not_isBigO h3 hf hpqk

end Section_C021

section Section_R021

/-!
# Repaired projected and standard quantum kernel scalability (`SourceD01N86`, `r021`)

This is the proposed repair `r021` of `c021`, based on Section 5.1, p.8 of D'Amore et al.,
*Assessing Projected Quantum Kernels for the Classification of IoT Data*.

The record count is `N`. The sequences `n`, `D`, and `S` give the feature count,
two-qubit circuit depth, and shots per feature-map execution as `N` varies. The six encodings
in the source motivate the common depth bound `D = O(n²)`. QK uses one measurement group,
while PQK uses three.

The repair additionally assumes `D · S = O(1)` and `n = O(1)`. These are reviewer-proposed
sufficient conditions, not premises stated by the authors. The last conjunct is only a one-way
big-O comparison of total time; no strict asymptotic separation is asserted.
-/



namespace R021

open Filter

/-- PQK quantum time: one feature-map execution per record, with three measurement groups. -/
def pqkQuantumTime (D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => (N : ℝ) * (D N : ℝ) * 3 * (S N : ℝ)

/-- QK quantum time: one feature-map execution per ordered record pair, with one group. -/
def qkQuantumTime (D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => (N : ℝ) ^ 2 * (D N : ℝ) * (S N : ℝ)

/-- PQK classical time for the projected Gram matrix and the QP solve. -/
def pqkClassicalTime (n : ℕ → ℕ) : ℕ → ℝ :=
  fun N => (N : ℝ) ^ 2 * (n N : ℝ)

/-- QK classical time when the Gram matrix is supplied by the quantum component. -/
def qkClassicalTime : ℕ → ℝ :=
  fun N => (N : ℝ) ^ 2

/-- Sum of the quantum and classical components for PQK. -/
def pqkOverallTime (n D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => pqkQuantumTime D S N + pqkClassicalTime n N

/-- Sum of the quantum and classical components for QK. -/
def qkOverallTime (D S : ℕ → ℕ) : ℕ → ℝ :=
  fun N => qkQuantumTime D S N + qkClassicalTime N

/-- **Proposed repair `r021` of `c021` (Section 5.1, p.8)**.
The three hypotheses are the original common depth bound and the two reviewer-proposed bounds
on per-execution cost and feature count. The six conclusions preserve the original PQK/QK
quantum-time bounds, classical domination, total-time bounds, and one-way total-time comparison. -/
def Candidate : Prop :=
  ∀ (n D S : ℕ → ℕ),
    (fun N => (D N : ℝ)) =O[Filter.atTop] (fun N => ((n N : ℝ) ^ 2)) →
    (fun N => (D N : ℝ) * (S N : ℝ)) =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) →
    (fun N => (n N : ℝ)) =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) →
    (pqkQuantumTime D S =O[Filter.atTop] (fun N : ℕ => (N : ℝ))) ∧
    (qkQuantumTime D S =O[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ 2)) ∧
    (pqkQuantumTime D S =O[Filter.atTop] pqkClassicalTime n) ∧
    (pqkOverallTime n D S =O[Filter.atTop]
      (fun N : ℕ => (N : ℝ) ^ 2 * (n N : ℝ))) ∧
    (qkOverallTime D S =O[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ 2)) ∧
    (pqkOverallTime n D S =O[Filter.atTop] qkOverallTime D S)

end R021

open Filter Asymptotics

/-- Repaired scalability theorem (`c021`, restricted): adding `D · S = O(1)` and `n = O(1)` yields PQK quantum `O(N)`, QK quantum `O(N²)`, classical dominance, and `pqkOverallTime = O(qkOverallTime)`. -/
theorem pqk_overall_scalability_fixed_params_repair :
    R021.Candidate := by
  intro n D S hD hDS hn
  have hDSn :
      (fun (N : ℕ) => (D N : ℝ) * (S N : ℝ)) =O[Filter.atTop]
        (fun (N : ℕ) => (n N : ℝ)) := by
    obtain ⟨cD, hD⟩ := hD.bound
    obtain ⟨cDS, hDS⟩ := hDS.bound
    refine IsBigO.of_bound (max 1 (max cD cDS)) ?_
    simp only [norm, abs_mul, abs_one, mul_one] at hD hDS ⊢
    filter_upwards [hD, hDS] with N hDN hDSN
    have hD0 : (0 : ℝ) ≤ ((D N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ ((n N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ ((n N : ℕ) : ℝ) ^ 2 := sq_nonneg _
    have hS0 : (0 : ℝ) ≤ ((S N : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [abs_of_nonneg hD0, abs_of_nonneg hn0, abs_of_nonneg hn2,
      abs_of_nonneg hS0] at hDN hDSN ⊢
    rcases Nat.eq_zero_or_pos (n N) with hzero | hpos
    · rw [hzero] at hDN ⊢
      simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero] at hDN
      have hDzero : (D N : ℝ) = 0 := le_antisymm hDN (Nat.cast_nonneg _)
      simp [hDzero]
    · have hn1 : (1 : ℝ) ≤ ((n N : ℕ) : ℝ) := by exact_mod_cast hpos
      have hcDS0 : 0 ≤ cDS :=
        le_trans (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hDSN
      have hcDS : cDS ≤ max 1 (max cD cDS) :=
        le_trans (le_max_right cD cDS) (le_max_right 1 (max cD cDS))
      calc
        (D N : ℝ) * (S N : ℝ) ≤ cDS := hDSN
        _ = cDS * 1 := (mul_one _).symm
        _ ≤ cDS * ((n N : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hn1 hcDS0
        _ ≤ max 1 (max cD cDS) * ((n N : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hcDS (Nat.cast_nonneg _)

  have hNn :
      (fun (N : ℕ) => (N : ℝ) * (n N : ℝ)) =O[Filter.atTop]
        (fun (N : ℕ) => (N : ℝ) ^ 2 * (n N : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    have hge : ∀ᶠ N in (Filter.atTop : Filter ℕ), 1 ≤ N :=
      Filter.eventually_atTop.2 ⟨1, fun N hN => hN⟩
    filter_upwards [hge] with N hN
    have hN1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hN
    have hNpow : ((N : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) ^ 2 := by
      calc
        ((N : ℕ) : ℝ) = ((N : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((N : ℕ) : ℝ) * ((N : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hN1 (Nat.cast_nonneg N)
        _ = ((N : ℕ) : ℝ) ^ 2 := (sq _).symm
    have hN0 : (0 : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_nonneg N
    have hn0 : (0 : ℝ) ≤ ((n N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hNsq : (0 : ℝ) ≤ ((N : ℕ) : ℝ) ^ 2 := sq_nonneg _
    simp only [norm, abs_mul, one_mul]
    rw [abs_of_nonneg hN0, abs_of_nonneg hn0, abs_of_nonneg hNsq]
    exact mul_le_mul_of_nonneg_right hNpow (Nat.cast_nonneg _)

  have hPQKq :
      R021.pqkQuantumTime D S
        =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ)) := by
    unfold R021.pqkQuantumTime
    convert (isBigO_refl (fun (N : ℕ) => (N : ℝ)) Filter.atTop).mul
      (hDS.const_mul_left (3 : ℝ)) using 1 <;> ext N <;> ring

  have hQKq :
      R021.qkQuantumTime D S
        =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2) := by
    unfold R021.qkQuantumTime
    convert (isBigO_refl (fun (N : ℕ) => (N : ℝ) ^ 2) Filter.atTop).mul hDS using 1 <;>
      ext N <;> ring

  have hPQKqn :
      R021.pqkQuantumTime D S
        =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) * (n N : ℝ)) := by
    unfold R021.pqkQuantumTime
    convert (isBigO_refl (fun (N : ℕ) => (N : ℝ)) Filter.atTop).mul
      (hDSn.const_mul_left (3 : ℝ)) using 1
    ext N
    ring

  have hPQKq3 := hPQKqn.trans hNn

  have hPQKclassicalN2 :
      R021.pqkClassicalTime n
        =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2) := by
    unfold R021.pqkClassicalTime
    convert (isBigO_refl (fun (N : ℕ) => (N : ℝ) ^ 2) Filter.atTop).mul hn using 1
    ext N
    ring

  have hPQKoverallN2n :
      R021.pqkOverallTime n D S
        =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2 * (n N : ℝ)) := by
    change (fun (N : ℕ) =>
      R021.pqkQuantumTime D S N +
        ((N : ℝ) ^ 2 * (n N : ℝ)))
      =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2 * (n N : ℝ))
    exact hPQKq3.add (isBigO_refl (fun (N : ℕ) => (N : ℝ) ^ 2 * (n N : ℝ)) Filter.atTop)

  have hPQKoverallN2 :
      R021.pqkOverallTime n D S
        =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2) := by
    change (fun (N : ℕ) =>
      R021.pqkQuantumTime D S N +
        ((N : ℝ) ^ 2 * (n N : ℝ)))
      =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2)
    exact (hPQKq3.trans hPQKclassicalN2).add hPQKclassicalN2

  have hQKoverallN2 :
      R021.qkOverallTime D S
        =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2) := by
    change (fun (N : ℕ) =>
      R021.qkQuantumTime D S N +
        ((N : ℝ) ^ 2))
      =O[Filter.atTop] (fun (N : ℕ) => (N : ℝ) ^ 2)
    exact hQKq.add (isBigO_refl (fun (N : ℕ) => (N : ℝ) ^ 2) Filter.atTop)

  have hdom :
      (fun (N : ℕ) => (N : ℝ) ^ 2) =O[Filter.atTop]
        R021.qkOverallTime D S := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [] with (N : ℕ)
    have hqk0 : 0 ≤
        R021.qkQuantumTime D S N := by
      unfold R021.qkQuantumTime
      positivity
    have hclassical0 : 0 ≤
        R021.qkClassicalTime N := by
      unfold R021.qkClassicalTime
      positivity
    have hN2 : 0 ≤ ((N : ℕ) : ℝ) ^ 2 := sq_nonneg _
    have hsum := add_nonneg hqk0 hclassical0
    simp only [R021.qkOverallTime, norm,
      one_mul, abs_of_nonneg hN2, abs_of_nonneg hsum]
    unfold R021.qkClassicalTime
    linarith [hqk0]

  exact ⟨hPQKq, hQKq, hPQKq3, hPQKoverallN2n, hQKoverallN2,
    hPQKoverallN2.trans hdom⟩

end Section_R021


section Section_AuditRepairs

open Filter Asymptotics

/-- Confirmed counterexample `e005` (`c012`, §5.1 p. 8): for any normalized pure-state quantum
kernel `K(x, x') = |⟨φ(x) | φ(x')⟩|²` (Eqs. (8)–(9)), symmetry `K(x, x') = K(x', x)` and unit
diagonal `K(x, x) = 1` allow reconstructing the entire `N × N` Gram matrix from only the
`N * (N - 1) / 2` strictly upper-triangular overlap evaluations, which is strictly smaller than
`N ^ 2` for every `N ≥ 1` (and specifically `1 < 4` at `N = 2`), refuting universal necessity of
`N ^ 2` quantum overlap executions across all QK implementations. -/
theorem qk_symmetry_unit_diagonal_counterexample :
    (∀ (N : ℕ), 1 ≤ N →
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1.val < p.2.val)).card =
        N * (N - 1) / 2 ∧
      N * (N - 1) / 2 < N ^ 2) ∧
    ((Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1.val < p.2.val)).card = 1 ∧
      1 < (2 : ℕ) ^ 2) ∧
    (∀ (α : Type*) [Fintype α] (φ : ℕ → α → ℂ),
      (∀ i, ∑ a : α, star (φ i a) * φ i a = 1) →
      (∀ i, ‖∑ a : α, star (φ i a) * φ i a‖ ^ 2 = 1) ∧
      (∀ i j, ‖∑ a : α, star (φ i a) * φ j a‖ ^ 2 =
        ‖∑ a : α, star (φ j a) * φ i a‖ ^ 2)) := by
  have hcard : ∀ N : ℕ,
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1.val < p.2.val)).card =
        N * (N - 1) / 2 := by
    intro N
    have hsum :
        (Finset.univ.filter (fun p : Fin N × Fin N => p.1.val < p.2.val)).card =
          ∑ j : Fin N, j.val := by
      have hbi :
          (Finset.univ.filter (fun p : Fin N × Fin N => p.1.val < p.2.val)).card =
            ∑ j : Fin N, (Finset.univ.filter (fun i : Fin N => i.val < j.val)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          exact hp
        · intro p₁ _ p₂ _ h
          cases p₁; cases p₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.2 h.1
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hq, rfl⟩
      rw [hbi]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : (Finset.univ.filter (fun i : Fin N => i.val < j.val)).card =
          (Finset.range j.val).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          have hk' : k < j.val := Finset.mem_range.mp hk
          exact ⟨⟨k, hk'.trans j.isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk', rfl⟩
      rw [hlt, Finset.card_range]
    rw [hsum, Fin.sum_univ_eq_sum_range (fun k => k) N, Finset.sum_range_id]
  refine ⟨?_, ⟨by decide, by norm_num⟩, ?_⟩
  · intro N hN
    refine ⟨hcard N, ?_⟩
    have h1 : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h2 : 0 < N * N := Nat.mul_pos hN hN
    have hlt : N * (N - 1) < 2 * N ^ 2 := by
      rw [pow_two]
      omega
    omega
  · intro α _ φ hnorm
    refine ⟨fun i => by rw [hnorm i]; simp, fun i j => ?_⟩
    have hconj : (∑ a : α, star (φ j a) * φ i a) =
        star (∑ a : α, star (φ i a) * φ j a) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [hconj, norm_star]

/-- Repaired classical-component simplification (`c017`, restricted): replacing the insufficient
`n = o(N)` condition with bounded feature count `n = O(1)` yields `O(N²)` classical time for all
three algorithms (SVM, PQK, QK). -/
theorem classical_simplification_bounded_n_repair :
    ∀ (n N : ℕ → ℕ) (svmTime pqkTime qkTime : ℕ → ℝ),
      (fun k => (n k : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) →
      svmTime =O[atTop] (fun k => (N k : ℝ) ^ 2 * (n k : ℝ)) →
      pqkTime =O[atTop] (fun k => (N k : ℝ) ^ 2 * (n k : ℝ)) →
      qkTime =O[atTop] (fun k => (N k : ℝ) ^ 2) →
      (svmTime =O[atTop] (fun k => (N k : ℝ) ^ 2) ∧
        pqkTime =O[atTop] (fun k => (N k : ℝ) ^ 2) ∧
        qkTime =O[atTop] (fun k => (N k : ℝ) ^ 2)) := by
  intro n N svmTime pqkTime qkTime hn hsvm hpqk hqk
  have hmul : (fun k => (N k : ℝ) ^ 2 * (n k : ℝ)) =O[atTop] (fun k => (N k : ℝ) ^ 2) := by
    have h := (isBigO_refl (fun k => (N k : ℝ) ^ 2) atTop).mul hn
    simpa only [mul_one] using h
  exact ⟨hsvm.trans hmul, hpqk.trans hmul, hqk⟩

/-- Repaired PQK classical-dominance theorem (`c019`, restricted): when `pqkQuantumTime = O(N)`
and `pqkClassicalTime` satisfies an explicit quadratic lower bound `N² = O(pqkClassicalTime)` (as
for Gram matrix construction and SMO QP solving), the quantum part is `o(pqkClassicalTime)` and the
total runtime `pqkQuantumTime + pqkClassicalTime` is `Θ(pqkClassicalTime)`. -/
theorem pqk_classical_dominance_quadratic_lower_bound_repair :
    ∀ (pqkQuantumTime pqkClassicalTime : ℕ → ℝ),
      (pqkQuantumTime =O[atTop] fun N : ℕ => (N : ℝ)) →
      ((fun N : ℕ => (N : ℝ) ^ 2) =O[atTop] pqkClassicalTime) →
      (pqkQuantumTime =o[atTop] pqkClassicalTime) ∧
        ((fun N => pqkQuantumTime N + pqkClassicalTime N) =Θ[atTop] pqkClassicalTime) := by
  intro Tq Tc hq hclow
  have hN_o_N2 : (fun N : ℕ => (N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ 2) := by
    have hr : (fun x : ℝ => x ^ 1) =o[atTop] (fun x : ℝ => x ^ 2) :=
      isLittleO_pow_pow_atTop_of_lt (by decide)
    have hcomp := hr.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one] using hcomp
  have ho : Tq =o[atTop] Tc := (hq.trans_isLittleO hN_o_N2).trans_isBigO hclow
  refine ⟨ho, ?_⟩
  have hupper : (fun N => Tq N + Tc N) =O[atTop] Tc := ho.isBigO.add (isBigO_refl Tc atTop)
  have hlower : Tc =O[atTop] (fun N => Tq N + Tc N) := by
    have hhalf := (isLittleO_iff.mp ho) (show (0 : ℝ) < 1 / 2 by norm_num)
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hhalf] with N hN
    have htri : ‖Tc N‖ - ‖Tq N‖ ≤ ‖Tq N + Tc N‖ := by
      have h := norm_sub_norm_le (Tc N) (-Tq N)
      rw [sub_neg_eq_add, norm_neg, add_comm] at h
      exact h
    linarith
  exact ⟨hupper, hlower⟩

end Section_AuditRepairs


end QatlibQuantumMachineLearning.Papers.ProjQKIoT25
