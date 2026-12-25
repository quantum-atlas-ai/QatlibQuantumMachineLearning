module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-
Consensus dynamics audit for Chen, Ma, and Xu (arXiv:2409.05770v1),
"Consensus-based Distributed Quantum Kernel Learning for Speech Recognition".

Formalizes:
1. Refutation of the unconditional parameter-consensus claim after Eq. (11) (p. 3) via:
   - a periodic bipartite 2-node swap matrix without self-loops (missing aperiodicity);
   - an exact-averaging 2-node matrix `W = (1/2) J` with strictly positive self-loops,
     spectral contraction `‖W - (1/2) J‖ = 0 < 1`, strictly positive constant step size
     `η = 1`, and heterogeneous smooth linear local losses (missing diminishing step sizes).
2. Exact network-average update law for Eq. (11) under column-stochastic mixing.
3. Full measure-theoretic mean-square stochastic consensus theorem `E‖θ_i^k - θ_j^k‖² → 0`
   under symmetric doubly stochastic mixing with `‖W - (1/N) J‖ < 1`, diminishing step size
   `η_k = c / (k + 1)^α` (`1/2 < α ≤ 1`), conditionally unbiased mini-batch gradients, and
   uniformly bounded conditional second moments.
-/

namespace QatlibQuantumMachineLearning.Papers.ConsDistQK24

open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology

noncomputable section

/-- Neighborhood `N_i = {j ∈ V | (i, j) ∈ E} ∪ {i}` (§II.B, p. 2). -/
def neighborhood {N : ℕ} (E : Finset (Fin N × Fin N)) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ.filter fun j => (i, j) ∈ E) ∪ {i}

/-- Connectivity of `G(V, E)` via the underlying undirected graph (§II.B, p. 2). -/
def ConnectedNetwork (N : ℕ) (E : Finset (Fin N × Fin N)) : Prop :=
  ∀ i j : Fin N, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) i j

/-- Mixing step `λ_i = ∑_{j ∈ N_i} w_ij θ_j` on the left of Eq. (11) (p. 3). -/
def mixParam {N n : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (E : Finset (Fin N × Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  Finset.sum (neighborhood E i) (fun j => W i j • x j)

/-- Right-hand side of Eq. (10): `(1 / q_i) ∑_{p=1}^{q_i} ∇_θ L_p(s_i^p, x)` (p. 3). -/
def literalStochGrad (n d : ℕ) (q_i : ℕ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (pts : ℕ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / (q_i : ℝ)) • ∑ p ∈ Finset.Icc 1 q_i, gradient (L p (pts p)) x

/-- One simultaneous update of Eq. (11), `θ_i^k = λ_i^k - η_i ∇̃_θ L_i(D_i, λ_i^k)` (p. 3). -/
def nextParameters (N n d : ℕ) (W : Matrix (Fin N) (Fin N) ℝ)
    (E : Finset (Fin N × Fin N)) (eta : Fin N → ℝ) (q : Fin N → ℕ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (batch : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
    (theta : Fin N → EuclideanSpace ℝ (Fin n)) : Fin N → EuclideanSpace ℝ (Fin n) :=
  fun i => mixParam W E theta i - eta i •
    literalStochGrad n d (q i) L (batch i) (mixParam W E theta i)

/-- Unconditional asymptotic parameter consensus statement asserted in §II.B after Eq. (11) (p. 3). -/
def UnconditionalConsensusStatement : Prop :=
  ∀ (N n d : ℕ) (E : Finset (Fin N × Fin N)) (W : Matrix (Fin N) (Fin N) ℝ)
    (eta : Fin N → ℝ) (q : Fin N → ℕ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (s : ℕ → Fin N → ℕ → EuclideanSpace ℝ (Fin d)),
    ConnectedNetwork N E →
    W ∈ doublyStochastic ℝ (Fin N) →
    (∀ i j : Fin N, (i, j) ∈ E → 0 < W i j) →
    (∀ i j : Fin N, (i, j) ∉ E → W i j = 0) →
    (∀ i : Fin N, 0 < q i) →
    (∀ (k : ℕ) (i : Fin N) (p : ℕ), p ∈ Finset.Icc 1 (q i) → s k i p ∈ D i) →
    ∀ theta : ℕ → Fin N → EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ, theta (k + 1) = nextParameters N n d W E eta q L (fun i p => s k i p) (theta k)) →
      ∀ i j : Fin N,
        Filter.Tendsto (fun k : ℕ => ‖theta k i - theta k j‖) Filter.atTop (nhds 0)

/-- Local average loss over a finite local dataset `D_i` (repaired synchronous CDQKL model). -/
def localLoss {d n : ℕ} (ell : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((1 : ℝ) / (D.card : ℝ)) * Finset.sum D (fun s => ell s x)

/-- Mini-batch stochastic gradient averaged over a random subset `S ⊆ D_i` of size `q`. -/
def stochGrad {d n : ℕ} (ell : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))) (lam : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((q : ℝ)⁻¹) • Finset.sum S (fun s => gradient (ell s) lam)

/-- Diminishing step-size schedule `η_k = c / (k + 1)^α`. -/
def stepSize (c α : ℝ) (k : ℕ) : ℝ :=
  c / Real.rpow ((k : ℝ) + 1) α

/-- Repaired stochastic mean-square consensus statement under symmetric contractive doubly
stochastic mixing, diminishing step sizes `c / (k + 1)^α` (`1/2 < α ≤ 1`), unbiased mini-batch
gradients, and uniformly bounded conditional second moments. -/
def RepairedMeanSquareConsensusStatement : Prop :=
  ∀ (N n d : ℕ) (E : Finset (Fin N × Fin N)) (W : Matrix (Fin N) (Fin N) ℝ)
    (ell : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Fin N → Finset (EuclideanSpace ℝ (Fin d))) (q : Fin N → ℕ)
    (c α : ℝ) (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (θ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n))
    (S : ℕ → Fin N → Ω → Finset (EuclideanSpace ℝ (Fin d))),
    0 < N →
    (∀ i j : Fin N, (i, j) ∈ E ↔ (j, i) ∈ E) →
    (∀ i j : Fin N, Relation.ReflTransGen (fun a b : Fin N => (a, b) ∈ E) i j) →
    (∀ i j : Fin N, 0 ≤ W i j) →
    (∀ i j : Fin N, W i j = W j i) →
    (∀ i : Fin N, Finset.sum Finset.univ (fun j : Fin N => W i j) = 1) →
    (∀ j : Fin N, Finset.sum Finset.univ (fun i : Fin N => W i j) = 1) →
    (∀ i j : Fin N, (i, j) ∈ E → 0 < W i j) →
    (∀ i j : Fin N, (i, j) ∉ E → W i j = 0) →
    (∀ i : Fin N, 0 < W i i) →
    ‖Matrix.of (fun (i j : Fin N) => W i j - (1 : ℝ) / (N : ℝ))‖ < 1 →
    (∀ i : Fin N, (D i).Nonempty) →
    (∀ i : Fin N, 1 ≤ q i ∧ q i ≤ (D i).card) →
    (∀ i : Fin N, ∀ (s : EuclideanSpace ℝ (Fin d)), s ∈ D i →
      Differentiable ℝ (fun x => ell s x)) →
    0 < c →
    (1 / 2 : ℝ) < α ∧ α ≤ 1 →
    (∀ (k : ℕ) (i : Fin N), StronglyMeasurable[F k] (θ k i)) →
    (∀ (k : ℕ) (i : Fin N), StronglyMeasurable[F k]
      (fun ω => mixParam W E (fun j => θ k j ω) i)) →
    (∀ (k : ℕ) (i : Fin N) (ω : Ω),
      θ (k + 1) i ω = mixParam W E (fun j => θ k j ω) i -
        stepSize c α k • stochGrad ell (q i) (S k i ω) (mixParam W E (fun j => θ k j ω) i)) →
    (∀ (k : ℕ) (i : Fin N) (ω : Ω), S k i ω ⊆ D i ∧ (S k i ω).card = q i) →
    (∀ (k : ℕ) (i : Fin N) (A : Finset (EuclideanSpace ℝ (Fin d))),
      MeasurableSet[F (k + 1)] {ω : Ω | S k i ω = A}) →
    (∀ (k : ℕ) (i : Fin N) (A : Finset (EuclideanSpace ℝ (Fin d))),
      Filter.EventuallyEq (MeasureTheory.ae μ)
        (MeasureTheory.condExp (F k) μ
          (Set.indicator {ω : Ω | S k i ω = A} (fun _ => (1 : ℝ))))
        (fun _ : Ω => if A ⊆ D i ∧ A.card = q i then
          (1 : ℝ) / (((D i).powersetCard (q i)).card : ℝ) else 0)) →
    (∀ (k : ℕ) (I : Finset (Fin N)) (A : Fin N → Finset (EuclideanSpace ℝ (Fin d))),
      Filter.EventuallyEq (MeasureTheory.ae μ)
        (MeasureTheory.condExp (F k) μ
          (Set.indicator {ω : Ω | ∀ i : Fin N, i ∈ I → S k i ω = A i} (fun _ => (1 : ℝ))))
        (fun ω : Ω => Finset.prod I (fun i =>
          MeasureTheory.condExp (F k) μ
            (Set.indicator {ω' : Ω | S k i ω' = A i} (fun _ => (1 : ℝ))) ω))) →
    (∀ (k : ℕ) (i : Fin N),
      Filter.EventuallyEq (MeasureTheory.ae μ)
        (MeasureTheory.condExp (F k) μ
          (fun ω => stochGrad ell (q i) (S k i ω) (mixParam W E (fun j => θ k j ω) i)))
        (fun ω => gradient (localLoss ell (D i)) (mixParam W E (fun j => θ k j ω) i))) →
    (∃ G : ℝ, 0 ≤ G ∧
      (∀ (k : ℕ) (i : Fin N), MeasureTheory.Integrable
        (fun ω => stochGrad ell (q i) (S k i ω) (mixParam W E (fun j => θ k j ω) i)) μ) ∧
      (∀ (k : ℕ) (i : Fin N), MeasureTheory.Integrable
        (fun ω => ‖stochGrad ell (q i) (S k i ω) (mixParam W E (fun j => θ k j ω) i)‖ ^ 2) μ) ∧
      (∀ (k : ℕ) (i : Fin N), Filter.Eventually
        (fun ω : Ω => MeasureTheory.condExp (F k) μ
          (fun ω' : Ω => ‖stochGrad ell (q i) (S k i ω') (mixParam W E (fun j => θ k j ω') i)‖ ^ 2) ω ≤ G ^ 2)
        (MeasureTheory.ae μ))) →
    (∀ (i : Fin N), MeasureTheory.Integrable (fun ω => ‖θ 0 i ω‖ ^ 2) μ) →
    ∀ i j : Fin N, Filter.Tendsto
      (fun k : ℕ => MeasureTheory.integral μ (fun ω => ‖θ k i ω - θ k j ω‖ ^ 2))
      Filter.atTop (nhds (0 : ℝ))

namespace PeriodicCE

private def eSet : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
private def wMat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1
private def eta0 : Fin 2 → ℝ := fun _ => 0
private def q1 : Fin 2 → ℕ := fun _ => 1
private def L0 : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ => 0
private def D0 : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ => Set.univ
private def s0 : ℕ → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ => 0
private def vVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
private def uVec : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i => if i = 0 then vVec else 0
private def wVec : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i => if i = 0 then 0 else vVec
private def traj (k : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin 1) := if k % 2 = 0 then uVec else wVec

private lemma conn_eSet : ConnectedNetwork 2 eSet := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
      | exact Relation.ReflTransGen.refl
      | exact Relation.ReflTransGen.single (by decide)

private lemma wMat_ds : wMat ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [wMat]
    split <;> norm_num
  · intro i
    fin_cases i <;> norm_num [wMat, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [wMat, Fin.sum_univ_two]

private lemma wMat_pos_edge : ∀ i j : Fin 2, (i, j) ∈ eSet → 0 < wMat i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [wMat, eSet]

private lemma wMat_zero_outside : ∀ i j : Fin 2, (i, j) ∉ eSet → wMat i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [wMat, eSet]

private lemma mix_eq (theta : Fin 2 → EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    mixParam wMat eSet theta i = ∑ j : Fin 2, wMat i j • theta j := by
  unfold mixParam
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  have hnot : (i, j) ∉ eSet := by
    intro hmem
    apply hj
    simp only [neighborhood, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl hmem
  rw [wMat_zero_outside i j hnot, zero_smul]

private lemma next_uVec (batch : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1)) :
    nextParameters 2 1 1 wMat eSet eta0 q1 L0 batch uVec = wVec := by
  funext i
  simp only [nextParameters, eta0, zero_smul, sub_zero, mix_eq]
  fin_cases i <;> simp [wMat, uVec, wVec]

private lemma next_wVec (batch : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1)) :
    nextParameters 2 1 1 wMat eSet eta0 q1 L0 batch wVec = uVec := by
  funext i
  simp only [nextParameters, eta0, zero_smul, sub_zero, mix_eq]
  fin_cases i <;> simp [wMat, uVec, wVec]

private lemma traj_rec : ∀ k : ℕ, traj (k + 1) =
    nextParameters 2 1 1 wMat eSet eta0 q1 L0 (fun i p => s0 k i p) (traj k) := by
  intro k
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    simp only [traj, hk, hk1, ↓reduceIte]
    exact (next_uVec _).symm
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp only [traj, hk, hk1, ↓reduceIte]
    exact (next_wVec _).symm

private lemma norm_const (k : ℕ) : ‖traj k 0 - traj k 1‖ = ‖vVec‖ := by
  by_cases hk : k % 2 = 0
  · simp [traj, hk, uVec]
  · simp [traj, hk, wVec]

end PeriodicCE

/-- Refutation of the unconditional consensus claim after Eq. (11) (p. 3, `c001` / `e001`) via
a periodic 2-node bipartite swap matrix `W = [[0, 1], [1, 0]]` without self-loops. -/
theorem cdqkl_unconditional_consensus_counterexample_periodic :
    ¬ UnconditionalConsensusStatement := by
  intro hC
  have h := hC 2 1 1 PeriodicCE.eSet PeriodicCE.wMat PeriodicCE.eta0 PeriodicCE.q1
    PeriodicCE.L0 PeriodicCE.D0 PeriodicCE.s0 PeriodicCE.conn_eSet PeriodicCE.wMat_ds
    PeriodicCE.wMat_pos_edge PeriodicCE.wMat_zero_outside
    (fun _ => by simp [PeriodicCE.q1]) (fun _ _ _ _ => by simp [PeriodicCE.D0])
    PeriodicCE.traj PeriodicCE.traj_rec 0 1
  have hconst : (fun k : ℕ => ‖PeriodicCE.traj k 0 - PeriodicCE.traj k 1‖) =
      (fun _ : ℕ => ‖PeriodicCE.vVec‖) := funext PeriodicCE.norm_const
  rw [hconst] at h
  have hz : ‖PeriodicCE.vVec‖ = 0 := tendsto_const_nhds_iff.mp h
  have hne : PeriodicCE.vVec ≠ 0 := by simp [PeriodicCE.vVec]
  exact hne (norm_eq_zero.mp hz)

namespace ConstantStepCE

private def eFull : Finset (Fin 2 × Fin 2) := Finset.univ
private def wAvg : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 / 2 : ℝ)
private def eta1 : Fin 2 → ℝ := fun _ => (1 : ℝ)
private def q1 : Fin 2 → ℕ := fun _ => 1
private def Llin : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ s x => inner ℝ s x
private def e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
private def Dhet : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  fun i => if i = 0 then {e0} else {-e0}
private def shet : ℕ → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun _ i _ => if i = 0 then e0 else -e0
private def fixedPt : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i => if i = 0 then -e0 else e0
private def traj (_ : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin 1) := fixedPt

private lemma gradient_inner_right (s x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y => inner ℝ s y) x = s := by
  have h : HasGradientAt (fun y => inner ℝ s y) s x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ s).hasFDerivAt
  exact h.gradient

private lemma conn_eFull : ConnectedNetwork 2 eFull := by
  intro i j
  exact Relation.ReflTransGen.single (Or.inl (Finset.mem_univ _))

private lemma wAvg_ds : wAvg ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => by norm_num [wAvg], fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> norm_num [wAvg, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [wAvg, Fin.sum_univ_two]

private lemma wAvg_pos_edge : ∀ i j : Fin 2, (i, j) ∈ eFull → 0 < wAvg i j := by
  intro _ _ _; norm_num [wAvg]

private lemma wAvg_zero_outside : ∀ i j : Fin 2, (i, j) ∉ eFull → wAvg i j = 0 := by
  intro i j h; exact (h (Finset.mem_univ _)).elim

private lemma neighborhood_eFull (i : Fin 2) : neighborhood eFull i = Finset.univ := by
  ext j
  simp [neighborhood, eFull]

private lemma mix_fixedPt (i : Fin 2) : mixParam wAvg eFull fixedPt i = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [mixParam, neighborhood_eFull, Fin.sum_univ_two]
  simp only [wAvg, fixedPt, ↓reduceIte, h10, smul_neg, neg_add_cancel]

private lemma traj_rec : ∀ k : ℕ, traj (k + 1) =
    nextParameters 2 1 1 wAvg eFull eta1 q1 Llin (fun i p => shet k i p) (traj k) := by
  intro k
  funext i
  simp only [traj, nextParameters, mix_fixedPt, eta1, one_smul, zero_sub,
    literalStochGrad, q1, Nat.cast_one, div_one, Finset.Icc_self, Finset.sum_singleton]
  change fixedPt i = -gradient (fun y => inner ℝ (shet k i 1) y) 0
  rw [gradient_inner_right]
  fin_cases i <;> simp [fixedPt, shet]

end ConstantStepCE

/-- Non-degenerate counterexample to unconditional consensus after Eq. (11) (p. 3, `c001` / `e001`)
even under ideal complete-averaging mixing `W = (1/2) J` (strictly positive self-loops,
`‖W - (1/2) J‖ = 0 < 1`) and strictly positive constant step size `η_i = 1`: heterogeneous smooth
linear local losses `L(s, θ) = ⟨s, θ⟩` produce a non-consensus fixed point with persistent
disagreement `‖θ_0^k - θ_1^k‖ = 2 ≠ 0` for all `k`. -/
theorem cdqkl_constant_step_heterogeneous_grad_counterexample :
    ¬ UnconditionalConsensusStatement := by
  intro hC
  have h := hC 2 1 1 ConstantStepCE.eFull ConstantStepCE.wAvg ConstantStepCE.eta1
    ConstantStepCE.q1 ConstantStepCE.Llin ConstantStepCE.Dhet ConstantStepCE.shet
    ConstantStepCE.conn_eFull ConstantStepCE.wAvg_ds ConstantStepCE.wAvg_pos_edge
    ConstantStepCE.wAvg_zero_outside
    (fun _ => by simp [ConstantStepCE.q1])
    (fun _ i _ _ => by fin_cases i <;> simp [ConstantStepCE.Dhet, ConstantStepCE.shet])
    ConstantStepCE.traj ConstantStepCE.traj_rec 0 1
  have hz : ‖ConstantStepCE.fixedPt 0 - ConstantStepCE.fixedPt 1‖ = 0 :=
    tendsto_const_nhds_iff.mp h
  have hdiff : ConstantStepCE.fixedPt 0 - ConstantStepCE.fixedPt 1 = (-2 : ℝ) • ConstantStepCE.e0 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ConstantStepCE.fixedPt, ↓reduceIte, h10]
    rw [show (-2 : ℝ) • ConstantStepCE.e0 = -ConstantStepCE.e0 - ConstantStepCE.e0 by module]
  rw [hdiff, norm_smul] at hz
  have he0 : ‖ConstantStepCE.e0‖ = 1 := by simp [ConstantStepCE.e0]
  rw [he0] at hz
  norm_num at hz

namespace MeanSquareAux

private noncomputable def avgVec {N n : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((N : ℝ)⁻¹) • ∑ l : Fin N, x l

private noncomputable def mixVec {N n : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin N, W i j • x j

private lemma sum_smul_fixed {N n : ℕ} (a : Fin N → ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin N, a i) • b = ∑ i : Fin N, a i • b := by
  let φ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun c => c • b
      map_add' := fun c d => add_smul c d b
      map_smul' := fun c d => by simp [mul_smul] }
  exact map_sum φ.toAddMonoidHom a Finset.univ

private lemma sum_sub_avg {N n : ℕ} (hN : (N : ℝ) ≠ 0) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin N, (x j - avgVec x) = 0 := by
  classical
  unfold avgVec
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN, one_smul, sub_self]

private lemma mixVec_avg {N n : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (hcol : ∀ j, ∑ i, W i j = 1)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    avgVec (fun i => mixVec W x i) = avgVec x := by
  classical
  simp only [avgVec, mixVec]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sum_smul_fixed, hcol j, one_smul]

private lemma mixVec_sum_sub_avg {N n : ℕ} (hN : (N : ℝ) ≠ 0) (W : Matrix (Fin N) (Fin N) ℝ)
    (hcol : ∀ j, ∑ i, W i j = 1) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin N, (mixVec W x i - avgVec x) = 0 := by
  have h := sum_sub_avg hN (fun i => mixVec W x i)
  rw [mixVec_avg W hcol x] at h
  exact h

private lemma mixVec_sub_avg_eq {N n : ℕ} (hN : (N : ℝ) ≠ 0) (M W : Matrix (Fin N) (Fin N) ℝ)
    (hMdef : ∀ i j, M i j = W i j - (1 : ℝ) / (N : ℝ))
    (hrow : ∀ i, ∑ j, W i j = 1) (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    mixVec W x i - avgVec x = ∑ j : Fin N, M i j • (x j - avgVec x) := by
  classical
  simp only [hMdef]
  have hs : ∑ j : Fin N, (x j - avgVec x) = 0 := sum_sub_avg hN x
  have hstep1 : (∑ j : Fin N, W i j • (x j - avgVec x)) = mixVec W x i - avgVec x := by
    simp only [mixVec]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← sum_smul_fixed, hrow i, one_smul]
  symm
  calc
    ∑ j : Fin N, (W i j - (1 : ℝ) / (N : ℝ)) • (x j - avgVec x)
        = ∑ j : Fin N, (W i j • (x j - avgVec x) - ((1 : ℝ) / (N : ℝ)) • (x j - avgVec x)) := by
          apply Finset.sum_congr rfl
          intro j _
          exact sub_smul _ _ _
    _ = (∑ j : Fin N, W i j • (x j - avgVec x)) - ∑ j : Fin N, ((1 : ℝ) / (N : ℝ)) • (x j - avgVec x) := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ j : Fin N, W i j • (x j - avgVec x)) - ((1 : ℝ) / (N : ℝ)) • (∑ j : Fin N, (x j - avgVec x)) := by
      rw [← Finset.smul_sum]
    _ = ∑ j : Fin N, W i j • (x j - avgVec x) := by rw [hs, smul_zero, sub_zero]
    _ = mixVec W x i - avgVec x := hstep1

private lemma var_le {N n : ℕ} (hN : (N : ℝ) ≠ 0) (g : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin N, ‖g i - avgVec g‖ ^ 2 ≤ ∑ i : Fin N, ‖g i‖ ^ 2 := by
  classical
  have hsum : ∑ i : Fin N, g i = (N : ℝ) • avgVec g := by
    simp only [avgVec]
    rw [smul_smul, mul_inv_cancel₀ hN, one_smul]
  calc
    ∑ i : Fin N, ‖g i - avgVec g‖ ^ 2
        = ∑ i : Fin N, (‖g i‖ ^ 2 - 2 * inner ℝ (g i) (avgVec g) + ‖avgVec g‖ ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          exact norm_sub_sq_real _ _
    _ = (∑ i : Fin N, ‖g i‖ ^ 2) - 2 * (∑ i : Fin N, inner ℝ (g i) (avgVec g))
          + (N : ℝ) * ‖avgVec g‖ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ i : Fin N, ‖g i‖ ^ 2) - 2 * ((N : ℝ) * ‖avgVec g‖ ^ 2) + (N : ℝ) * ‖avgVec g‖ ^ 2 := by
      rw [← sum_inner (𝕜 := ℝ) Finset.univ g (avgVec g), hsum, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    _ ≤ ∑ i : Fin N, ‖g i‖ ^ 2 := by
      have hpos : 0 ≤ (N : ℝ) * ‖avgVec g‖ ^ 2 := by positivity
      linarith

private lemma avgVec_sub_smul {N n : ℕ} (A B : Fin N → EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    avgVec (fun l => A l - c • B l) = avgVec A - c • avgVec B := by
  classical
  simp only [avgVec, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_smul, mul_comm]

private lemma cross_h_eq {N n : ℕ} (u g : Fin N → EuclideanSpace ℝ (Fin n)) (hu : ∑ i : Fin N, u i = 0) :
    ∑ i : Fin N, inner ℝ (u i) (g i - avgVec g) = ∑ i : Fin N, inner ℝ (u i) (g i) := by
  simp_rw [inner_sub_right]
  rw [Finset.sum_sub_distrib, ← sum_inner (𝕜 := ℝ) Finset.univ u (avgVec g), hu, inner_zero_left, sub_zero]

private lemma norm_sub_smul_sq {n : ℕ} (u h : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ‖u - c • h‖ ^ 2 = ‖u‖ ^ 2 - (2 * c) * inner ℝ u h + c ^ 2 * ‖h‖ ^ 2 := by
  have hsq : ‖c • h‖ ^ 2 = c ^ 2 * ‖h‖ ^ 2 := by
    calc ‖c • h‖ ^ 2 = inner ℝ (c • h) (c • h) := (real_inner_self_eq_norm_sq _).symm
      _ = c * (c * inner ℝ h h) := by rw [real_inner_smul_left, real_inner_smul_right]
      _ = c ^ 2 * ‖h‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
  rw [norm_sub_sq_real, real_inner_smul_right, hsq]
  ring

private lemma norm_sub_sq_le_aux {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg (x - y)) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma mat_contract {N n : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∑ i, ‖∑ j, M i j • d j‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, ‖d j‖ ^ 2 := by
  have key : ∀ m : Fin n,
      (∑ i, (∑ j, M i j * (d j).ofLp m) ^ 2) ≤ ‖M‖ ^ 2 * ∑ j, ((d j).ofLp m) ^ 2 := by
    intro m
    let z : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm (fun j => (d j).ofLp m)
    have h := Matrix.l2_opNorm_mulVec M z
    have hz : ∀ i, (M.mulVec z.ofLp) i = ∑ j, M i j * (d j).ofLp m := by
      intro i
      show (∑ j, M i j * z.ofLp j) = _
      apply Finset.sum_congr rfl
      intro j _
      rfl
    have hsq : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (M.mulVec z.ofLp)‖ ^ 2 ≤ (‖M‖ * ‖z‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    have hL : (∑ i, (((EuclideanSpace.equiv (Fin N) ℝ).symm (M.mulVec z.ofLp)).ofLp i) ^ 2) =
        ∑ i, (∑ j, M i j * (d j).ofLp m) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun t : ℝ => t ^ 2) (hz i)
    rw [hL] at hsq
    have hz2 : ‖z‖ ^ 2 = ∑ j, ((d j).ofLp m) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [mul_pow, hz2] at hsq
    exact hsq
  calc
    ∑ i, ‖∑ j, M i j • d j‖ ^ 2 = ∑ m : Fin n, ∑ i, (∑ j, M i j * (d j).ofLp m) ^ 2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp
    _ ≤ ∑ m : Fin n, ‖M‖ ^ 2 * ∑ j, ((d j).ofLp m) ^ 2 := Finset.sum_le_sum (fun m _ => key m)
    _ = ‖M‖ ^ 2 * ∑ j, ‖d j‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact (EuclideanSpace.real_norm_sq_eq (d j)).symm

private lemma mixParam_eq_univ {N n : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (E : Finset (Fin N × Fin N))
    (hW0 : ∀ i j : Fin N, (i, j) ∉ E → W i j = 0)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    mixParam W E x i = ∑ j : Fin N, W i j • x j := by
  classical
  unfold mixParam
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hE : (i, j) ∉ E := by
    intro hmem
    apply hj
    unfold neighborhood
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    left
    exact hmem
  rw [hW0 i j hE, zero_smul]

private lemma mixParam_eq_mixVec {N n : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (E : Finset (Fin N × Fin N))
    (hW0 : ∀ i j : Fin N, (i, j) ∉ E → W i j = 0)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    mixParam W E x i = mixVec W x i :=
  mixParam_eq_univ W E hW0 x i

private lemma sm_finsetSum {α ι : Type*} {m : MeasurableSpace α} {n : ℕ} (s : Finset ι)
    (f : ι → α → EuclideanSpace ℝ (Fin n))
    (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (stronglyMeasurable_const :
      StronglyMeasurable[m] (fun _ : α => (0 : EuclideanSpace ℝ (Fin n))))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma sm_avgVec {α : Type*} {m : MeasurableSpace α} {N n : ℕ}
    (x : Fin N → α → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i, StronglyMeasurable[m] (x i)) :
    StronglyMeasurable[m] (fun a => avgVec (fun i => x i a)) := by
  have hsum : StronglyMeasurable[m] (fun a => ∑ i : Fin N, x i a) :=
    sm_finsetSum Finset.univ x (fun i _ => hx i)
  have hs := hsum.fun_const_smul ((N : ℝ)⁻¹)
  exact hs

private lemma memLp_avgVec {α : Type*} {m0 : MeasurableSpace α} {μ : Measure[m0] α} {N n : ℕ}
    (x : Fin N → α → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, MemLp (x i) 2 μ) :
    MemLp (fun a => avgVec (fun i => x i a)) 2 μ := by
  have hsum : MemLp (fun a => ∑ i : Fin N, x i a) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hx i)
  have hs := hsum.const_smul ((N : ℝ)⁻¹)
  exact hs

private lemma memLp_mixVec {α : Type*} {m0 : MeasurableSpace α} {μ : Measure[m0] α} {N n : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → α → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i, MemLp (x i) 2 μ) (i0 : Fin N) :
    MemLp (fun a => mixVec W (fun i => x i a) i0) 2 μ := by
  have h := memLp_finsetSum (μ := μ) (p := 2) Finset.univ
    (f := fun j : Fin N => (W i0 j) • x j) (fun j _ => (hx j).const_smul (W i0 j))
  exact h

private lemma integrable_inner_of_sq {α : Type*} {m0 : MeasurableSpace α} {μ : Measure[m0] α} {n : ℕ}
    (u g : α → EuclideanSpace ℝ (Fin n))
    (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ)
    (hu2 : Integrable (fun ω => ‖u ω‖ ^ 2) μ) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω => inner ℝ (u ω) (g ω)) μ := by
  have hdom : Integrable (fun ω => (1 / 2 : ℝ) * (‖u ω‖ ^ 2 + ‖g ω‖ ^ 2)) μ :=
    (hu2.add hg2).const_mul (1 / 2 : ℝ)
  apply hdom.mono' (hu.inner hg)
  filter_upwards with ω
  have hcs := norm_inner_le_norm (𝕜 := ℝ) (u ω) (g ω)
  nlinarith [sq_nonneg (‖u ω‖ - ‖g ω‖)]

private lemma cross_g_eq_inner_ce {n : ℕ} {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure[m0] α}
    [IsProbabilityMeasure μ]
    (hm : m ≤ m0) (u g : α → EuclideanSpace ℝ (Fin n))
    (hu : StronglyMeasurable[m] u) (hu2 : Integrable (fun ω => ‖u ω‖ ^ 2) μ)
    (hg : Integrable g μ) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ) :
    ∫ ω, inner ℝ (u ω) (g ω) ∂μ =
      ∫ ω, inner ℝ (u ω) (MeasureTheory.condExp m μ g ω) ∂μ := by
  have hdom : Integrable (fun ω => (1 / 2 : ℝ) * (‖u ω‖ ^ 2 + ‖g ω‖ ^ 2)) μ :=
    (hu2.add hg2).const_mul (1 / 2 : ℝ)
  have hfg : Integrable (fun ω => (innerSL ℝ (u ω)) (g ω)) μ := by
    apply hdom.mono' ((hu.mono hm).aestronglyMeasurable.inner hg.aestronglyMeasurable)
    filter_upwards with ω
    show ‖inner ℝ (u ω) (g ω)‖ ≤ _
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (u ω) (g ω)
    nlinarith [sq_nonneg (‖u ω‖ - ‖g ω‖)]
  have hce := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu hfg hg
  calc
    ∫ ω, inner ℝ (u ω) (g ω) ∂μ =
        ∫ ω, (MeasureTheory.condExp m μ (fun ω => (innerSL ℝ (u ω)) (g ω))) ω ∂μ :=
      (integral_condExp hm).symm
    _ = ∫ ω, (innerSL ℝ (u ω)) (MeasureTheory.condExp m μ g ω) ∂μ := integral_congr_ae hce
    _ = ∫ ω, inner ℝ (u ω) (MeasureTheory.condExp m μ g ω) ∂μ := rfl

private lemma g_mean_norm_le {n : ℕ} {α : Type*} {m0 : MeasurableSpace α} {μ : Measure[m0] α}
    (_m : MeasurableSpace α) (g mfun : α → EuclideanSpace ℝ (Fin n)) (G : ℝ) (hG0 : 0 ≤ G)
    (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmean : MeasureTheory.condExp _m μ g =ᵐ[μ] mfun)
    (hG : ∀ᵐ ω ∂μ, MeasureTheory.condExp _m μ (fun ω' => ‖g ω'‖ ^ 2) ω ≤ G ^ 2) :
    ∀ᵐ ω ∂μ, ‖mfun ω‖ ≤ G := by
  have hJ := Integrable.norm_condExp_rpow_le (m := _m) (μ := μ) (f := g) (p := (2 : ℝ)) (by norm_num)
    (by simpa [Real.rpow_two] using hg2)
  simp only [Real.rpow_two] at hJ
  filter_upwards [hmean, hJ, hG] with ω h1 h2 h3
  have hsq : ‖mfun ω‖ ^ 2 ≤ G ^ 2 := by
    rw [← h1]
    exact h2.trans h3
  nlinarith [norm_nonneg (mfun ω)]

private lemma g_sq_integral_le {n : ℕ} {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure[m0] α}
    [IsProbabilityMeasure μ]
    (hm : m ≤ m0) (g : α → EuclideanSpace ℝ (Fin n)) (G : ℝ)
    (_hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hG : ∀ᵐ ω ∂μ, MeasureTheory.condExp m μ (fun ω' => ‖g ω'‖ ^ 2) ω ≤ G ^ 2) :
    ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤ G ^ 2 := by
  calc
    ∫ ω, ‖g ω‖ ^ 2 ∂μ =
        ∫ ω, MeasureTheory.condExp m μ (fun ω' => ‖g ω'‖ ^ 2) ω ∂μ :=
      (integral_condExp hm).symm
    _ ≤ ∫ _ : α, G ^ 2 ∂μ := integral_mono_ae integrable_condExp (integrable_const _) hG
    _ = G ^ 2 := by rw [integral_const, probReal_univ, one_smul]

private lemma single_inner_lower {n : ℕ} {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure[m0] α}
    [IsProbabilityMeasure μ]
    (hm : m ≤ m0) (u g mfun : α → EuclideanSpace ℝ (Fin n)) (G : ℝ)
    (hu : StronglyMeasurable[m] u) (hu2 : Integrable (fun ω => ‖u ω‖ ^ 2) μ)
    (hg : Integrable g μ) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmean : MeasureTheory.condExp m μ g =ᵐ[μ] mfun)
    (hmb : ∀ᵐ ω ∂μ, ‖mfun ω‖ ≤ G) :
    -((1 / 2 : ℝ) * (∫ ω, ‖u ω‖ ^ 2 ∂μ) + G ^ 2 / 2) ≤ ∫ ω, inner ℝ (u ω) (g ω) ∂μ := by
  have hdom : Integrable (fun ω => (1 / 2 : ℝ) * (‖u ω‖ ^ 2 + G ^ 2)) μ :=
    (hu2.add (integrable_const (G ^ 2))).const_mul (1 / 2 : ℝ)
  have hmeas0 : AEStronglyMeasurable (fun ω => inner ℝ (u ω) (MeasureTheory.condExp m μ g ω)) μ :=
    (hu.mono hm).aestronglyMeasurable.inner (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  have heq : (fun ω => inner ℝ (u ω) (MeasureTheory.condExp m μ g ω)) =ᵐ[μ]
      (fun ω => inner ℝ (u ω) (mfun ω)) := by
    filter_upwards [hmean] with ω hω
    rw [hω]
  have hmeas : AEStronglyMeasurable (fun ω => inner ℝ (u ω) (mfun ω)) μ := hmeas0.congr heq
  have hint : Integrable (fun ω => inner ℝ (u ω) (mfun ω)) μ := by
    apply hdom.mono' hmeas
    filter_upwards [hmb] with ω hω
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (u ω) (mfun ω)
    nlinarith [sq_nonneg (‖u ω‖ - ‖mfun ω‖), norm_nonneg (u ω), norm_nonneg (mfun ω)]
  have hlb : ∀ᵐ ω ∂μ, -inner ℝ (u ω) (mfun ω) ≤ (1 / 2 : ℝ) * (‖u ω‖ ^ 2 + G ^ 2) := by
    filter_upwards [hmb] with ω hω
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (u ω) (mfun ω)
    have habs2 : -inner ℝ (u ω) (mfun ω) ≤ ‖inner ℝ (u ω) (mfun ω)‖ := by
      rw [Real.norm_eq_abs, ← abs_neg]
      exact le_abs_self _
    nlinarith [sq_nonneg (‖u ω‖ - ‖mfun ω‖), norm_nonneg (u ω), norm_nonneg (mfun ω)]
  have hint2 : Integrable (fun ω => -inner ℝ (u ω) (mfun ω)) μ := by
    simpa using hint.neg
  have hmono := integral_mono_ae hint2 hdom hlb
  have hconst : (∫ _ : α, (G ^ 2) ∂μ) = G ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [integral_neg] at hmono
  have hrhs : ∫ ω, (1 / 2 : ℝ) * (‖u ω‖ ^ 2 + G ^ 2) ∂μ =
      (1 / 2 : ℝ) * ((∫ ω, ‖u ω‖ ^ 2 ∂μ) + G ^ 2) := by
    rw [integral_const_mul, integral_add hu2 (integrable_const (G ^ 2)), hconst]
  rw [hrhs] at hmono
  have heq_cross : ∫ ω, inner ℝ (u ω) (mfun ω) ∂μ = ∫ ω, inner ℝ (u ω) (g ω) ∂μ := by
    rw [cross_g_eq_inner_ce hm u g hu hu2 hg hg2]
    apply integral_congr_ae
    filter_upwards [hmean] with ω hω
    rw [hω]
  rw [heq_cross] at hmono
  linarith

private lemma sum_inner_lower_bound {N n : ℕ} {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure[m0] α}
    [IsProbabilityMeasure μ]
    (hm : m ≤ m0) (u g mfun : Fin N → α → EuclideanSpace ℝ (Fin n)) (G : ℝ)
    (hu : ∀ i, StronglyMeasurable[m] (u i)) (hu2 : ∀ i, Integrable (fun ω => ‖u i ω‖ ^ 2) μ)
    (hg : ∀ i, Integrable (g i) μ) (hg2 : ∀ i, Integrable (fun ω => ‖g i ω‖ ^ 2) μ)
    (hmean : ∀ i, MeasureTheory.condExp m μ (g i) =ᵐ[μ] mfun i)
    (hmb : ∀ i, ∀ᵐ ω ∂μ, ‖mfun i ω‖ ≤ G) :
    -((1 / 2 : ℝ) * (∑ i : Fin N, ∫ ω, ‖u i ω‖ ^ 2 ∂μ) + (N : ℝ) * G ^ 2 / 2) ≤
      ∑ i : Fin N, ∫ ω, inner ℝ (u i ω) (g i ω) ∂μ := by
  have hi : ∀ i : Fin N,
      (-1 / 2 : ℝ) * (∫ ω, ‖u i ω‖ ^ 2 ∂μ) - G ^ 2 / 2 ≤ ∫ ω, inner ℝ (u i ω) (g i ω) ∂μ := by
    intro i
    have h := single_inner_lower hm (u i) (g i) (mfun i) G (hu i) (hu2 i) (hg i) (hg2 i) (hmean i) (hmb i)
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hi i)
  have hL : (∑ i : Fin N, ((-1 / 2 : ℝ) * (∫ ω, ‖u i ω‖ ^ 2 ∂μ) - G ^ 2 / 2)) =
      (-1 / 2 : ℝ) * (∑ i : Fin N, ∫ ω, ‖u i ω‖ ^ 2 ∂μ) - (N : ℝ) * (G ^ 2 / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hL] at hsum
  linarith

private lemma seq_tendsto_zero_of_le (V r B : ℕ → ℝ) (R : ℝ)
    (hV : ∀ k, 0 ≤ V k) (_hr0 : 0 ≤ R) (hr1 : R < 1)
    (hr : Tendsto r atTop (𝓝 R)) (hB : Tendsto B atTop (𝓝 0))
    (hrec : ∀ k, V (k + 1) ≤ r k * V k + B k) :
    Tendsto V atTop (𝓝 0) := by
  have hr'0 : 0 ≤ (R + 1) / 2 := by linarith
  have hr'1 : (R + 1) / 2 < 1 := by linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun k => lt_of_lt_of_le ha (hV k))
  · intro a ha
    have hra : R < (R + 1) / 2 := by linarith
    have hev_r : ∀ᶠ k in atTop, r k ≤ (R + 1) / 2 :=
      (hr.eventually (Iio_mem_nhds hra)).mono (fun _ h => le_of_lt h)
    have hBpos : 0 < (1 - (R + 1) / 2) * (a / 2) := by
      apply mul_pos
      · linarith
      · linarith
    have hev_b : ∀ᶠ k in atTop, B k ≤ (1 - (R + 1) / 2) * (a / 2) :=
      (hB.eventually (Iio_mem_nhds hBpos)).mono (fun _ h => le_of_lt h)
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 (hev_r.and hev_b)
    have hp : Tendsto (fun m : ℕ => ((R + 1) / 2) ^ m * V K0) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr'0 hr'1).mul_const (V K0)
      simpa using this
    have hev_p : ∀ᶠ m in atTop, ((R + 1) / 2) ^ m * V K0 < a / 2 :=
      hp.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < a / 2))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev_p
    have hbound : ∀ m : ℕ, V (K0 + m) ≤ ((R + 1) / 2) ^ m * V K0 + a / 2 := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.add_zero, pow_zero, one_mul]
        linarith
      | succ m ih =>
        have h1 := hK0 (K0 + m) (by omega)
        have h2 := hrec (K0 + m)
        have hstep : V (K0 + m + 1) ≤ ((R + 1) / 2) * V (K0 + m) + (1 - (R + 1) / 2) * (a / 2) := by
          have hrle : r (K0 + m) * V (K0 + m) ≤ ((R + 1) / 2) * V (K0 + m) :=
            mul_le_mul_of_nonneg_right h1.1 (hV (K0 + m))
          linarith
        calc
          V (K0 + (m + 1)) = V (K0 + m + 1) := by rw [← Nat.add_assoc]
          _ ≤ ((R + 1) / 2) * V (K0 + m) + (1 - (R + 1) / 2) * (a / 2) := hstep
          _ ≤ ((R + 1) / 2) * (((R + 1) / 2) ^ m * V K0 + a / 2) + (1 - (R + 1) / 2) * (a / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hr'0) le_rfl
          _ = ((R + 1) / 2) ^ (m + 1) * V K0 + a / 2 := by ring
    apply Filter.eventually_atTop.2
    refine ⟨K0 + M, fun n hn => ?_⟩
    have hnm : M ≤ n - K0 := by omega
    have h1 := hM (n - K0) hnm
    have h2 := hbound (n - K0)
    have heq : K0 + (n - K0) = n := by omega
    rw [heq] at h2
    linarith

private lemma disagree_step_eq {N n : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (E : Finset (Fin N × Fin N))
    (hW0 : ∀ i j : Fin N, (i, j) ∉ E → W i j = 0) (hcol : ∀ j, ∑ i, W i j = 1)
    (x θnext g : Fin N → EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hstep : ∀ i, θnext i = mixParam W E x i - c • g i) (i : Fin N) :
    θnext i - avgVec θnext =
      (mixVec W x i - avgVec x) - c • (g i - avgVec g) := by
  have hyfun : θnext = (fun l => mixVec W x l - c • g l) := by
    funext l
    have h1 := hstep l
    rw [mixParam_eq_mixVec W E hW0 x l] at h1
    exact h1
  have havg : avgVec θnext = avgVec x - c • avgVec g := by
    calc
      avgVec θnext = avgVec (fun l => mixVec W x l - c • g l) := by rw [hyfun]
      _ = avgVec (fun l => mixVec W x l) - c • avgVec g := avgVec_sub_smul _ _ _
      _ = avgVec x - c • avgVec g := by rw [mixVec_avg W hcol x]
  have hthi : θnext i = mixVec W x i - c • g i := congrFun hyfun i
  rw [havg, hthi]
  simp only [smul_sub]
  abel

private lemma sum_disagree_sq_eq {N n : ℕ} (u g : Fin N → EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hu : ∑ i : Fin N, u i = 0) :
    (∑ i : Fin N, ‖u i - c • (g i - avgVec g)‖ ^ 2) =
      (∑ i : Fin N, ‖u i‖ ^ 2) - (2 * c) * (∑ i : Fin N, inner ℝ (u i) (g i))
        + c ^ 2 * (∑ i : Fin N, ‖g i - avgVec g‖ ^ 2) := by
  calc
    (∑ i : Fin N, ‖u i - c • (g i - avgVec g)‖ ^ 2)
        = ∑ i : Fin N, (‖u i‖ ^ 2 - (2 * c) * inner ℝ (u i) (g i - avgVec g)
            + c ^ 2 * ‖g i - avgVec g‖ ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          exact norm_sub_smul_sq _ _ _
    _ = (∑ i : Fin N, ‖u i‖ ^ 2) - (2 * c) * (∑ i : Fin N, inner ℝ (u i) (g i - avgVec g))
          + c ^ 2 * (∑ i : Fin N, ‖g i - avgVec g‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : Fin N, ‖u i‖ ^ 2) - (2 * c) * (∑ i : Fin N, inner ℝ (u i) (g i))
          + c ^ 2 * (∑ i : Fin N, ‖g i - avgVec g‖ ^ 2) := by
      rw [cross_h_eq u g hu]

end MeanSquareAux

/-- Exact network-average update law for Eq. (11) (p. 3, `c001`): under any column-stochastic
consensus matrix `W` supported on `E`, mixing preserves the network average prior to the local
stochastic gradient step, yielding `θ̄^{k+1} = θ̄^k - (1/N) ∑_i η_i ∇̃_θ L_i(D_i, λ_i^k)`. -/
theorem cdqkl_network_average_update {N n d : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (E : Finset (Fin N × Fin N)) (eta : Fin N → ℝ) (q : Fin N → ℕ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (batch : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
    (theta : Fin N → EuclideanSpace ℝ (Fin n))
    (hcol : ∀ j : Fin N, ∑ i : Fin N, W i j = 1)
    (hW0 : ∀ i j : Fin N, (i, j) ∉ E → W i j = 0) :
    ((N : ℝ)⁻¹ • ∑ i : Fin N, nextParameters N n d W E eta q L batch theta i) =
      ((N : ℝ)⁻¹ • ∑ i : Fin N, theta i) -
        ((N : ℝ)⁻¹ • ∑ i : Fin N,
          eta i • literalStochGrad n d (q i) L (batch i) (mixParam W E theta i)) := by
  have hmix : ∀ i : Fin N, mixParam W E theta i = MeanSquareAux.mixVec W theta i :=
    fun i => MeanSquareAux.mixParam_eq_mixVec W E hW0 theta i
  calc
    (N : ℝ)⁻¹ • ∑ i : Fin N, nextParameters N n d W E eta q L batch theta i
        = (N : ℝ)⁻¹ • ((∑ i : Fin N, MeanSquareAux.mixVec W theta i) -
            ∑ i : Fin N, eta i • literalStochGrad n d (q i) L (batch i) (mixParam W E theta i)) := by
          simp only [nextParameters, Finset.sum_sub_distrib, hmix]
    _ = MeanSquareAux.avgVec (fun i => MeanSquareAux.mixVec W theta i) -
          (N : ℝ)⁻¹ • ∑ i : Fin N,
            eta i • literalStochGrad n d (q i) L (batch i) (mixParam W E theta i) := by
          rw [smul_sub]
          rfl
    _ = ((N : ℝ)⁻¹ • ∑ i : Fin N, theta i) -
          (N : ℝ)⁻¹ • ∑ i : Fin N,
            eta i • literalStochGrad n d (q i) L (batch i) (mixParam W E theta i) := by
          rw [MeanSquareAux.mixVec_avg W hcol theta]
          rfl

open MeanSquareAux in
/-- Repaired mean-square consensus theorem for Eq. (11) (`c001`, restricted): under symmetric
doubly stochastic mixing with spectral contraction `‖W - (1/N) J‖ < 1`, diminishing step size
`η_k = c / (k + 1)^α` (`1/2 < α ≤ 1`), conditionally unbiased mini-batch gradients, and uniformly
bounded conditional second moments, every pair of units satisfies `E‖θ_i^k - θ_j^k‖² → 0`. -/
theorem cdqkl_diminishing_step_mean_square_consensus : RepairedMeanSquareConsensusStatement := by
  classical
  intro N n d E W ell D q c α Ω mΩ μ _hP F θ S hN _ _ _ _ hrow hcol _ hW0 _ hMnorm _ _ _ hc hα hθm hym hstep _ _ _ _ hmean hGex hθ0sq
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun (i j : Fin N) => W i j - (1 : ℝ) / (N : ℝ))
  have hMdef : ∀ i j : Fin N, M i j = W i j - (1 : ℝ) / (N : ℝ) := fun _ _ => rfl
  have hMn : ‖M‖ < 1 := hMnorm
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg M
  have hMsq1 : ‖M‖ ^ 2 < 1 := by nlinarith [hM0, hMn]
  obtain ⟨G, hG0, hg_int, hg_sq_int, hG_cond⟩ := hGex
  let avg : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω => avgVec (fun l => θ k l ω)
  let ufun : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k i ω => mixVec W (fun l => θ k l ω) i - avg k ω
  let gfun : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k i ω => stochGrad ell (q i) (S k i ω) (mixParam W E (fun j => θ k j ω) i)
  let mfun : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k i ω => gradient (localLoss ell (D i)) (mixParam W E (fun j => θ k j ω) i)
  let V : ℕ → ℝ := fun k => ∫ ω, ∑ i : Fin N, ‖θ k i ω - avg k ω‖ ^ 2 ∂μ
  have hg1 : ∀ k i, Integrable (gfun k i) μ := fun k i => hg_int k i
  have hg2 : ∀ k i, Integrable (fun ω => ‖gfun k i ω‖ ^ 2) μ := fun k i => hg_sq_int k i
  have hg_lp : ∀ k i, MemLp (gfun k i) 2 μ := fun k i =>
    (memLp_two_iff_integrable_sq_norm (μ := μ) (f := gfun k i) (hg1 k i).aestronglyMeasurable).2 (hg2 k i)
  have hmean2 : ∀ k i, MeasureTheory.condExp (F k) μ (gfun k i) =ᵐ[μ] mfun k i := fun k i => hmean k i
  have hθLp : ∀ k i, MemLp (θ k i) 2 μ := by
    intro k
    induction k with
    | zero =>
      intro i
      exact (memLp_two_iff_integrable_sq_norm (μ := μ) (f := θ 0 i)
        ((hθm 0 i).mono (F.le 0)).aestronglyMeasurable).2 (hθ0sq i)
    | succ k ih =>
      intro i
      have hmv_lp : MemLp (fun ω => mixVec W (fun l => θ k l ω) i) 2 μ :=
        memLp_mixVec W (fun l a => θ k l a) ih i
      have hmix_mp_lp : MemLp (fun ω => mixParam W E (fun j => θ k j ω) i) 2 μ := by
        have heq : (fun ω => mixParam W E (fun j => θ k j ω) i) =
            (fun ω => mixVec W (fun l => θ k l ω) i) := by
          funext ω
          exact mixParam_eq_mixVec W E hW0 (fun l => θ k l ω) i
        rw [heq]
        exact hmv_lp
      have hstep_fun : θ (k + 1) i =
          (fun ω => mixParam W E (fun j => θ k j ω) i) - (stepSize c α k) • gfun k i := by
        funext ω
        exact hstep k i ω
      rw [hstep_fun]
      exact hmix_mp_lp.sub ((hg_lp k i).const_smul (stepSize c α k))
  have havg_sm : ∀ k, StronglyMeasurable[F k] (avg k) := fun k =>
    sm_avgVec (x := fun l a => θ k l a) (fun l => hθm k l)
  have havg_lp : ∀ k, MemLp (avg k) 2 μ := fun k =>
    memLp_avgVec (μ := μ) (x := fun l a => θ k l a) (fun l => hθLp k l)
  have hd_lp : ∀ k i, MemLp (fun ω => θ k i ω - avg k ω) 2 μ := fun k i =>
    (hθLp k i).sub (havg_lp k)
  have hd_sq_int : ∀ k i, Integrable (fun ω => ‖θ k i ω - avg k ω‖ ^ 2) μ := fun k i =>
    (memLp_two_iff_integrable_sq_norm (μ := μ) (f := fun ω => θ k i ω - avg k ω)
      (hd_lp k i).aestronglyMeasurable).1 (hd_lp k i)
  have hsum_sq_int : ∀ k, Integrable (fun ω => ∑ i : Fin N, ‖θ k i ω - avg k ω‖ ^ 2) μ := fun k =>
    integrable_finsetSum (f := fun i ω => ‖θ k i ω - avg k ω‖ ^ 2) Finset.univ (fun i _ => hd_sq_int k i)
  have hu_lp : ∀ k i, MemLp (ufun k i) 2 μ := by
    intro k i
    have hmv : MemLp (fun a => mixVec W (fun l => θ k l a) i) 2 μ :=
      memLp_mixVec W (fun l a => θ k l a) (hθLp k) i
    exact hmv.sub (havg_lp k)
  have hu_sm : ∀ k i, StronglyMeasurable[F k] (ufun k i) := by
    intro k i
    have hmv_sm : StronglyMeasurable[F k] (fun ω => mixVec W (fun l => θ k l ω) i) := by
      have heq : (fun ω => mixVec W (fun l => θ k l ω) i) =
          (fun ω => mixParam W E (fun j => θ k j ω) i) := by
        funext ω
        exact (mixParam_eq_mixVec W E hW0 (fun l => θ k l ω) i).symm
      rw [heq]
      exact hym k i
    have hsub : StronglyMeasurable[F k] (fun a => mixVec W (fun l => θ k l a) i - avg k a) :=
      Continuous.comp_stronglyMeasurable
        (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1 - p.2)
        continuous_sub (hmv_sm.prodMk (havg_sm k))
    exact hsub
  have hu_sq_int : ∀ k i, Integrable (fun ω => ‖ufun k i ω‖ ^ 2) μ := fun k i =>
    (memLp_two_iff_integrable_sq_norm (μ := μ) (f := ufun k i)
      (hu_lp k i).aestronglyMeasurable).1 (hu_lp k i)
  have hin_int : ∀ k i, Integrable (fun ω => inner ℝ (ufun k i ω) (gfun k i ω)) μ := fun k i =>
    integrable_inner_of_sq (ufun k i) (gfun k i)
      ((hu_sm k i).mono (F.le k)).aestronglyMeasurable (hg1 k i).aestronglyMeasurable
      (hu_sq_int k i) (hg2 k i)
  have havg_g_lp : ∀ k, MemLp (fun a => avgVec (fun l => gfun k l a)) 2 μ := fun k =>
    memLp_avgVec (μ := μ) (x := fun l a => gfun k l a) (fun l => hg_lp k l)
  have hh_lp : ∀ k i, MemLp (fun ω => gfun k i ω - avgVec (fun l => gfun k l ω)) 2 μ := fun k i =>
    (hg_lp k i).sub (havg_g_lp k)
  have hh_sq_int : ∀ k i, Integrable (fun ω => ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2) μ := fun k i =>
    (memLp_two_iff_integrable_sq_norm (μ := μ)
      (f := fun ω => gfun k i ω - avgVec (fun l => gfun k l ω)) (hh_lp k i).aestronglyMeasurable).1 (hh_lp k i)
  have hmb : ∀ k i, ∀ᵐ ω ∂μ, ‖mfun k i ω‖ ≤ G := fun k i =>
    g_mean_norm_le (F k) (gfun k i) (mfun k i) G hG0 (hg2 k i) (hmean2 k i) (hG_cond k i)
  have hu_sum : ∀ k ω, ∑ i : Fin N, ufun k i ω = 0 := fun k ω =>
    mixVec_sum_sub_avg hNr W hcol (fun l => θ k l ω)
  have hV0 : ∀ k, 0 ≤ V k := by
    intro k
    show (0 : ℝ) ≤ ∫ ω, ∑ i : Fin N, ‖θ k i ω - avg k ω‖ ^ 2 ∂μ
    exact integral_nonneg (fun ω => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hγ_pos : ∀ k, 0 < stepSize c α k := by
    intro k
    unfold stepSize
    apply div_pos hc
    exact Real.rpow_pos_of_pos (by positivity) α
  have hstep0 : Tendsto (fun k : ℕ => stepSize c α k) atTop (𝓝 (0 : ℝ)) := by
    unfold stepSize
    have hbase : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun k : ℕ => Real.rpow ((k : ℝ) + 1) α) atTop atTop :=
      (tendsto_rpow_atTop (by linarith [hα.1] : (0 : ℝ) < α)).comp hbase
    have hinv := hrpow.inv_tendsto_atTop
    have hmul := hinv.const_mul c
    simpa [div_eq_mul_inv] using hmul
  have hadd1 : Tendsto (fun k : ℕ => (1 : ℝ) + stepSize c α k) atTop (𝓝 (1 : ℝ)) := by
    have h1c : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
    have h := h1c.add hstep0
    simpa using h
  have hr : Tendsto (fun k => ‖M‖ ^ 2 * (1 + stepSize c α k)) atTop (𝓝 (‖M‖ ^ 2)) := by
    have h2 := hadd1.const_mul (‖M‖ ^ 2)
    simpa using h2
  have hBlim : Tendsto (fun k => (N : ℝ) * G ^ 2 * stepSize c α k * (1 + stepSize c α k)) atTop (𝓝 (0 : ℝ)) := by
    have hmul := (hstep0.const_mul ((N : ℝ) * G ^ 2)).mul hadd1
    simpa using hmul
  have hrec : ∀ k, V (k + 1) ≤
      (‖M‖ ^ 2 * (1 + stepSize c α k)) * V k + ((N : ℝ) * G ^ 2 * stepSize c α k * (1 + stepSize c α k)) := by
    intro k
    have hγ0 : 0 ≤ stepSize c α k := le_of_lt (hγ_pos k)
    have hpt_eq : ∀ ω : Ω, (∑ i : Fin N, ‖θ (k + 1) i ω - avg (k + 1) ω‖ ^ 2) =
        (∑ i : Fin N, ‖ufun k i ω‖ ^ 2)
          - (2 * stepSize c α k) * (∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω))
          + stepSize c α k ^ 2 * (∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2) := by
      intro ω
      have h1 : ∀ i : Fin N, θ (k + 1) i ω - avg (k + 1) ω =
          ufun k i ω - (stepSize c α k) • (gfun k i ω - avgVec (fun l => gfun k l ω)) := by
        intro i
        exact disagree_step_eq W E hW0 hcol (fun l => θ k l ω) (fun l => θ (k + 1) l ω)
          (fun l => gfun k l ω) (stepSize c α k) (fun j => hstep k j ω) i
      calc
        ∑ i : Fin N, ‖θ (k + 1) i ω - avg (k + 1) ω‖ ^ 2
            = ∑ i : Fin N, ‖ufun k i ω - (stepSize c α k) • (gfun k i ω - avgVec (fun l => gfun k l ω))‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              exact congrArg (fun v => ‖v‖ ^ 2) (h1 i)
        _ = _ := sum_disagree_sq_eq (fun i => ufun k i ω) (fun i => gfun k i ω) (stepSize c α k) (hu_sum k ω)
    have hIA_int : Integrable (fun ω => ∑ i : Fin N, ‖ufun k i ω‖ ^ 2) μ :=
      integrable_finsetSum (f := fun i ω => ‖ufun k i ω‖ ^ 2) Finset.univ (fun i _ => hu_sq_int k i)
    have hIX_int : Integrable (fun ω => ∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω)) μ :=
      integrable_finsetSum (f := fun i ω => inner ℝ (ufun k i ω) (gfun k i ω)) Finset.univ (fun i _ => hin_int k i)
    have hIH_int : Integrable (fun ω => ∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2) μ :=
      integrable_finsetSum (f := fun i ω => ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2) Finset.univ (fun i _ => hh_sq_int k i)
    have hV_eq : V (k + 1) =
        (∫ ω, ∑ i : Fin N, ‖ufun k i ω‖ ^ 2 ∂μ)
          - (2 * stepSize c α k) * (∫ ω, ∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω) ∂μ)
          + stepSize c α k ^ 2 * (∫ ω, ∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2 ∂μ) := by
      calc
        V (k + 1) = ∫ ω, ((∑ i : Fin N, ‖ufun k i ω‖ ^ 2)
            - (2 * stepSize c α k) * (∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω))
            + stepSize c α k ^ 2 * (∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2)) ∂μ := by
          exact integral_congr_ae (Filter.Eventually.of_forall hpt_eq)
        _ = (∫ ω, (∑ i : Fin N, ‖ufun k i ω‖ ^ 2)
              - (2 * stepSize c α k) * (∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω)) ∂μ)
            + ∫ ω, stepSize c α k ^ 2 * (∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2) ∂μ :=
          integral_add (hIA_int.sub (hIX_int.const_mul (2 * stepSize c α k)))
            (hIH_int.const_mul (stepSize c α k ^ 2))
        _ = (∫ ω, ∑ i : Fin N, ‖ufun k i ω‖ ^ 2 ∂μ)
              - ∫ ω, (2 * stepSize c α k) * (∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω)) ∂μ
            + ∫ ω, stepSize c α k ^ 2 * (∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2) ∂μ := by
          rw [integral_sub hIA_int (hIX_int.const_mul (2 * stepSize c α k))]
        _ = (∫ ω, ∑ i : Fin N, ‖ufun k i ω‖ ^ 2 ∂μ)
              - (2 * stepSize c α k) * (∫ ω, ∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω) ∂μ)
            + stepSize c α k ^ 2 * (∫ ω, ∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_const_mul]
    have hu_bound_pt : ∀ ω : Ω, (∑ i : Fin N, ‖ufun k i ω‖ ^ 2) ≤
        ‖M‖ ^ 2 * (∑ i : Fin N, ‖θ k i ω - avg k ω‖ ^ 2) := by
      intro ω
      have hu_i_eq : ∀ i : Fin N, ufun k i ω =
          ∑ j : Fin N, M i j • (θ k j ω - avgVec (fun l => θ k l ω)) := by
        intro i
        exact mixVec_sub_avg_eq hNr M W hMdef hrow (fun l => θ k l ω) i
      calc
        ∑ i : Fin N, ‖ufun k i ω‖ ^ 2
            = ∑ i : Fin N, ‖∑ j : Fin N, M i j • (θ k j ω - avgVec (fun l => θ k l ω))‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              exact congrArg (fun v => ‖v‖ ^ 2) (hu_i_eq i)
        _ ≤ ‖M‖ ^ 2 * ∑ j : Fin N, ‖θ k j ω - avgVec (fun l => θ k l ω)‖ ^ 2 :=
          mat_contract M (fun j => θ k j ω - avgVec (fun l => θ k l ω))
        _ = ‖M‖ ^ 2 * (∑ j : Fin N, ‖θ k j ω - avg k ω‖ ^ 2) := rfl
    have hA_bd : (∫ ω, ∑ i : Fin N, ‖ufun k i ω‖ ^ 2 ∂μ) ≤ ‖M‖ ^ 2 * V k := by
      calc
        (∫ ω, ∑ i : Fin N, ‖ufun k i ω‖ ^ 2 ∂μ) ≤
            ∫ ω, ‖M‖ ^ 2 * (∑ i : Fin N, ‖θ k i ω - avg k ω‖ ^ 2) ∂μ :=
          integral_mono_ae hIA_int ((hsum_sq_int k).const_mul (‖M‖ ^ 2))
            (Filter.Eventually.of_forall hu_bound_pt)
        _ = ‖M‖ ^ 2 * V k := by rw [integral_const_mul]
    have hC_low0 := sum_inner_lower_bound (μ := μ) (F.le k) (ufun k) (gfun k) (mfun k) G
      (hu_sm k) (hu_sq_int k) (hg1 k) (hg2 k) (hmean2 k) (hmb k)
    have hIA_eq : (∫ ω, ∑ i : Fin N, ‖ufun k i ω‖ ^ 2 ∂μ) =
        ∑ i : Fin N, ∫ ω, ‖ufun k i ω‖ ^ 2 ∂μ :=
      integral_finsetSum (f := fun i ω => ‖ufun k i ω‖ ^ 2) Finset.univ (fun i _ => hu_sq_int k i)
    have hIX_eq : (∫ ω, ∑ i : Fin N, inner ℝ (ufun k i ω) (gfun k i ω) ∂μ) =
        ∑ i : Fin N, ∫ ω, inner ℝ (ufun k i ω) (gfun k i ω) ∂μ :=
      integral_finsetSum (f := fun i ω => inner ℝ (ufun k i ω) (gfun k i ω)) Finset.univ (fun i _ => hin_int k i)
    rw [← hIA_eq, ← hIX_eq] at hC_low0
    have hC_mul := mul_le_mul_of_nonneg_left hC_low0
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ0)
    have hvar_pt : ∀ ω : Ω, (∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2) ≤
        ∑ i : Fin N, ‖gfun k i ω‖ ^ 2 := fun ω => var_le hNr (fun i => gfun k i ω)
    have hg_sum_sq_int : Integrable (fun ω => ∑ i : Fin N, ‖gfun k i ω‖ ^ 2) μ :=
      integrable_finsetSum (f := fun i ω => ‖gfun k i ω‖ ^ 2) Finset.univ (fun i _ => hg2 k i)
    have hH_bd : (∫ ω, ∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2 ∂μ) ≤ (N : ℝ) * G ^ 2 := by
      calc
        (∫ ω, ∑ i : Fin N, ‖gfun k i ω - avgVec (fun l => gfun k l ω)‖ ^ 2 ∂μ) ≤
            ∫ ω, ∑ i : Fin N, ‖gfun k i ω‖ ^ 2 ∂μ :=
          integral_mono_ae hIH_int hg_sum_sq_int (Filter.Eventually.of_forall hvar_pt)
        _ = ∑ i : Fin N, ∫ ω, ‖gfun k i ω‖ ^ 2 ∂μ :=
          integral_finsetSum (f := fun i ω => ‖gfun k i ω‖ ^ 2) Finset.univ (fun i _ => hg2 k i)
        _ ≤ ∑ _i : Fin N, G ^ 2 :=
          Finset.sum_le_sum (fun i _ => g_sq_integral_le (F.le k) (gfun k i) G (hg2 k i) (hG_cond k i))
        _ = (N : ℝ) * G ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hA_mul := mul_le_mul_of_nonneg_left hA_bd
      (show (0 : ℝ) ≤ 1 + stepSize c α k by linarith [hγ0])
    have hH_mul := mul_le_mul_of_nonneg_left hH_bd (sq_nonneg (stepSize c α k))
    rw [hV_eq]
    linarith
  have hVlim : Tendsto V atTop (𝓝 0) :=
    seq_tendsto_zero_of_le V
      (fun k => ‖M‖ ^ 2 * (1 + stepSize c α k))
      (fun k => (N : ℝ) * G ^ 2 * stepSize c α k * (1 + stepSize c α k))
      (‖M‖ ^ 2) hV0 (sq_nonneg _) hMsq1 hr hBlim hrec
  intro i j
  have hpair_le : ∀ k : ℕ, (∫ ω, ‖θ k i ω - θ k j ω‖ ^ 2 ∂μ) ≤ 4 * V k := by
    intro k
    have hpt : ∀ ω : Ω, ‖θ k i ω - θ k j ω‖ ^ 2 ≤
        4 * (∑ l : Fin N, ‖θ k l ω - avg k ω‖ ^ 2) := by
      intro ω
      have hi_le : ‖θ k i ω - avg k ω‖ ^ 2 ≤ ∑ l : Fin N, ‖θ k l ω - avg k ω‖ ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin N => ‖θ k l ω - avg k ω‖ ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ i)
      have hj_le : ‖θ k j ω - avg k ω‖ ^ 2 ≤ ∑ l : Fin N, ‖θ k l ω - avg k ω‖ ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin N => ‖θ k l ω - avg k ω‖ ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      calc
        ‖θ k i ω - θ k j ω‖ ^ 2 =
            ‖(θ k i ω - avg k ω) - (θ k j ω - avg k ω)‖ ^ 2 := by congr 1; abel
        _ ≤ 2 * ‖θ k i ω - avg k ω‖ ^ 2 + 2 * ‖θ k j ω - avg k ω‖ ^ 2 :=
          norm_sub_sq_le_aux _ _
        _ ≤ 4 * (∑ l : Fin N, ‖θ k l ω - avg k ω‖ ^ 2) := by linarith
    have hdiff_lp : MemLp (fun ω => θ k i ω - θ k j ω) 2 μ := (hθLp k i).sub (hθLp k j)
    have hdiff_sq_int : Integrable (fun ω => ‖θ k i ω - θ k j ω‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (μ := μ) (f := fun ω => θ k i ω - θ k j ω)
        hdiff_lp.aestronglyMeasurable).1 hdiff_lp
    calc
      (∫ ω, ‖θ k i ω - θ k j ω‖ ^ 2 ∂μ) ≤
          ∫ ω, 4 * (∑ l : Fin N, ‖θ k l ω - avg k ω‖ ^ 2) ∂μ :=
        integral_mono_ae hdiff_sq_int ((hsum_sq_int k).const_mul 4)
          (Filter.Eventually.of_forall hpt)
      _ = 4 * V k := integral_const_mul 4 (fun ω => ∑ l : Fin N, ‖θ k l ω - avg k ω‖ ^ 2)
  have h0 : ∀ k : ℕ, (0 : ℝ) ≤ ∫ ω, ‖θ k i ω - θ k j ω‖ ^ 2 ∂μ := fun k =>
    integral_nonneg (fun ω => sq_nonneg _)
  have h4 : Tendsto (fun k => 4 * V k) atTop (𝓝 0) := by
    simpa using hVlim.const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 h0 hpair_le


end

end QatlibQuantumMachineLearning.Papers.ConsDistQK24
