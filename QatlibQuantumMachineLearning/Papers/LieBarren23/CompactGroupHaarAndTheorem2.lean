module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import QatlibQuantumMachineLearning.Concepts.UnitaryDesign.TracelessNorm
public import QatlibQuantumMachineLearning.Papers.LieBarren23.DLAVariance
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarFirstMoment
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment

/-!
# Unconditional Compact-Group Haar Evaluation, Theorem 2 Spectral-Gap Mixing, and Errata Audit (`LieBarren23`)

Upgrades `QatlibQuantumMachineLearning.Papers.LieBarren23` (`arXiv:2309.09342v3`, Ragone et al.,
*A Lie Algebraic Theory of Barren Plateaus for Deep Parameterized Quantum Circuits*,
Nature Communications 15, 7172 (2024)) to full unconditional first-principles formalization:
1. **Bi-invariant Haar measure on compact unitary subgroups & Lemma 2 (`c002`, `c003`)**;
2. **Real symmetric Schur's lemma, split quadratic Casimir (Lemmas 3–4), Proposition 1, and
   unconditional Theorem 1 (`c001`, `c003`)**;
3. **Canonical DLA instantiations (`su(2^n)`, `su(2)^{⊕ n}`, block-diagonal, `so(2n)` / matchgates)
   & Corollary 2 (`c001`, `c003`)**;
4. **Theorem 2, Lemmas 5–8, unconditional Theorem 3, and concrete mixing architectures (`c005`)**;
5. **Formal asymptotic `Asymptotics.IsBigO` & `Filter.Tendsto` results (`c004`, `c005`)**;
6. **Strictly disjoint standalone source errata witnesses (`arXiv:2309.09342v3`)**.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.LieBarren23

open Matrix MeasureTheory TopologicalSpace Filter Asymptotics
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open scoped BigOperators Matrix Kronecker Topology ENNReal Matrix.Norms.L2Operator

noncomputable section

/-! ## Section 1: Compact-Group Bi-Invariant Haar Measure and Lemma 2 -/

section CompactHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The whole compact group `G` as a `PositiveCompacts G` normalization set. -/
def compactGroupUniv (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    PositiveCompacts G where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by
    rw [interior_univ]
    exact ⟨1, Set.mem_univ _⟩

/-- Normalized Haar probability measure on a compact topological group `G`. -/
def compactHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure (compactGroupUniv G)

instance compactHaar_isHaarMeasure : (compactHaar G).IsHaarMeasure := by
  unfold compactHaar
  infer_instance

instance compactHaar_isProbabilityMeasure : IsProbabilityMeasure (compactHaar G) where
  measure_univ := Measure.haarMeasure_self (K₀ := compactGroupUniv G)

instance compactHaar_isMulLeftInvariant : (compactHaar G).IsMulLeftInvariant := by
  unfold compactHaar
  infer_instance

/-- Every compact topological group is unimodular: its normalized left Haar measure is
also right-invariant. -/
instance compactHaar_isMulRightInvariant : (compactHaar G).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let μ := compactHaar G
    let μ' : Measure G := Measure.map (· * g) μ
    have hmeas : Measurable (fun x : G => x * g) := measurable_mul_const g
    have hprob : IsProbabilityMeasure μ' := by
      refine ⟨?_⟩
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    have hleft : μ'.IsMulLeftInvariant := by
      refine ⟨fun h => ?_⟩
      change Measure.map (h * ·) (Measure.map (· * g) μ) = Measure.map (· * g) μ
      have hml : Measurable (fun x : G => h * x) := measurable_const_mul h
      rw [Measure.map_map hml hmeas]
      have hcomp : ((fun x : G => h * x) ∘ (fun x : G => x * g)) =
          ((fun x : G => x * g) ∘ (fun x : G => h * x)) := by
        funext x; simp [mul_assoc]
      rw [hcomp, ← Measure.map_map hmeas hml,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := μ) h]
    have hsmul : μ' = Measure.haarScalarFactor μ' μ • μ :=
      Measure.isMulInvariant_eq_smul_of_compactSpace μ' μ
    have huniv := congrArg (fun ν : Measure G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
    have hc : Measure.haarScalarFactor μ' μ = 1 := by
      exact_mod_cast huniv.symm
    change μ' = μ
    rw [hsmul, hc, one_smul]

/-- Normalized Haar measure on a compact topological group is inversion-invariant (`g ↦ g⁻¹`). -/
instance compactHaar_isInvInvariant : (compactHaar G).IsInvInvariant where
  inv_eq_self := by
    let μ := compactHaar G
    let μ' : Measure G := Measure.map Inv.inv μ
    have hmeas : Measurable (Inv.inv : G → G) := continuous_inv.measurable
    have hprob : IsProbabilityMeasure μ' := by
      refine ⟨?_⟩
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    have hleft : μ'.IsMulLeftInvariant := by
      refine ⟨fun h => ?_⟩
      change Measure.map (h * ·) (Measure.map Inv.inv μ) = Measure.map Inv.inv μ
      have hml : Measurable (fun x : G => h * x) := measurable_const_mul h
      have hmr : Measurable (fun x : G => x * h⁻¹) := measurable_mul_const h⁻¹
      rw [Measure.map_map hml hmeas]
      have hcomp : ((fun x : G => h * x) ∘ Inv.inv) =
          (Inv.inv ∘ (fun x : G => x * h⁻¹)) := by
        funext x; simp [_root_.mul_inv_rev]
      rw [hcomp, ← Measure.map_map hmeas hmr,
        Measure.IsMulRightInvariant.map_mul_right_eq_self (μ := μ) h⁻¹]
    have hsmul : μ' = Measure.haarScalarFactor μ' μ • μ :=
      Measure.isMulInvariant_eq_smul_of_compactSpace μ' μ
    have huniv := congrArg (fun ν : Measure G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
    have hc : Measure.haarScalarFactor μ' μ = 1 := by
      exact_mod_cast huniv.symm
    rw [Measure.inv_def]
    change μ' = μ
    rw [hsmul, hc, one_smul]

/-- Every closed subgroup of the finite-dimensional unitary group `U(A)` is compact. -/
theorem closedSubgroup_unitary_compactSpace {A : Type*} [Fintype A] [DecidableEq A]
    (H : Subgroup (Matrix.unitaryGroup A ℂ)) (hH : IsClosed (H : Set (Matrix.unitaryGroup A ℂ))) :
    CompactSpace H := by
  have : CompactSpace (Matrix.unitaryGroup A ℂ) :=
    isCompact_iff_compactSpace.mp
      (QatlibQuantumMachineLearning.Papers.ScramblerGrad.complex_unitary_isCompact (N := A))
  exact isCompact_iff_compactSpace.mp hH.isCompact

end CompactHaar

/-! ### Unitary conjugation action, `t`-copy representations, and moment superoperators -/

section MomentOperators

variable {A N : Type*} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]

/-- Adjoint unitary conjugation action `Ad_U(X) = U X Uᴴ`. -/
def adConj (U X : Matrix N N ℂ) : Matrix N N ℂ :=
  U * X * Uᴴ

theorem adConj_one (X : Matrix N N ℂ) : adConj (1 : Matrix N N ℂ) X = X := by
  simp [adConj]

omit [DecidableEq N] in
theorem adConj_mul (U V X : Matrix N N ℂ) :
    adConj (U * V) X = adConj U (adConj V X) := by
  simp [adConj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq N] in
theorem adConj_add (U X Y : Matrix N N ℂ) :
    adConj U (X + Y) = adConj U X + adConj U Y := by
  simp [adConj, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq N] in
theorem adConj_smul (U : Matrix N N ℂ) (c : ℂ) (X : Matrix N N ℂ) :
    adConj U (c • X) = c • adConj U X := by
  simp [adConj]

omit [DecidableEq N] in
theorem adConj_conjTranspose (U X : Matrix N N ℂ) :
    (adConj U X)ᴴ = adConj U Xᴴ := by
  simp [adConj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq N] in
theorem adConj_isHermitian (U : Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (adConj U X).IsHermitian := by
  change (adConj U X)ᴴ = adConj U X
  rw [adConj_conjTranspose, hX.eq]

theorem trace_adConj {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) :
    (adConj U X).trace = X.trace := by
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  unfold adConj
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem hsInner_adConj_left (U X Y : Matrix N N ℂ) :
    hsInner (adConj U X) Y = hsInner X (adConj Uᴴ Y) := by
  unfold hsInner adConj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * (Xᴴ * Uᴴ) * Y).trace
      = (U * (Xᴴ * Uᴴ * Y)).trace := by simp [Matrix.mul_assoc]
    _ = ((Xᴴ * Uᴴ * Y) * U).trace := Matrix.trace_mul_comm _ _
    _ = (Xᴴ * (Uᴴ * Y * U)).trace := by simp [Matrix.mul_assoc]

theorem hsInner_adConj_both {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (X Y : Matrix N N ℂ) :
    hsInner (adConj U X) (adConj U Y) = hsInner X Y := by
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hsInner_adConj_left U]
  unfold adConj
  rw [Matrix.conjTranspose_conjTranspose]
  have hcancel : Uᴴ * (U * Y * Uᴴ) * U = Y := by
    calc Uᴴ * (U * Y * Uᴴ) * U
        = (Uᴴ * U) * Y * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = Y := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel]

/-- `t`-fold tensor power of a square matrix `U` acting on `Fin t → A`. -/
def tensorPowMat (U : Matrix A A ℂ) (t : ℕ) : Matrix (Fin t → A) (Fin t → A) ℂ :=
  Matrix.of fun f g => ∏ i : Fin t, U (f i) (g i)

omit [Fintype A] in
theorem tensorPowMat_one (t : ℕ) :
    tensorPowMat (1 : Matrix A A ℂ) t = (1 : Matrix (Fin t → A) (Fin t → A) ℂ) := by
  ext f g
  simp only [tensorPowMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg; simp
  · rw [ite_eq_right hfg]
    have hex : ∃ i : Fin t, f i ≠ g i := by
      by_contra hall
      push Not at hall
      exact hfg (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [DecidableEq A] in
theorem tensorPowMat_mul (U V : Matrix A A ℂ) (t : ℕ) :
    tensorPowMat (U * V) t = tensorPowMat U t * tensorPowMat V t := by
  ext f g
  simp only [tensorPowMat, Matrix.of_apply, Matrix.mul_apply]
  have hprod :
      (∏ i : Fin t, ∑ k : A, U (f i) k * V k (g i)) =
        ∑ h : Fin t → A, ∏ i : Fin t, U (f i) (h i) * V (h i) (g i) :=
    Fintype.prod_sum (fun i k => U (f i) k * V k (g i))
  rw [hprod]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_mul_distrib]

omit [Fintype A] [DecidableEq A] in
theorem tensorPowMat_conjTranspose (U : Matrix A A ℂ) (t : ℕ) :
    (tensorPowMat U t)ᴴ = tensorPowMat Uᴴ t := by
  ext f g
  simp [tensorPowMat, Matrix.conjTranspose_apply, star_prod]

theorem tensorPowMat_mem_unitaryGroup {U : Matrix A A ℂ}
    (hU : U ∈ Matrix.unitaryGroup A ℂ) (t : ℕ) :
    tensorPowMat U t ∈ Matrix.unitaryGroup (Fin t → A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    tensorPowMat_conjTranspose, ← tensorPowMat_mul]
  have h1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [h1, tensorPowMat_one]

/-- The `t`-copy unitary representation `g ↦ π(g)^{⊗ t}` on `Fin t → A`. -/
def tensorPowRep {G : Type*} [Group G]
    (π : G →* Matrix.unitaryGroup A ℂ) (t : ℕ) :
    G →* Matrix.unitaryGroup (Fin t → A) ℂ where
  toFun g := ⟨tensorPowMat (π g : Matrix A A ℂ) t, tensorPowMat_mem_unitaryGroup (π g).2 t⟩
  map_one' := by
    ext f g
    change tensorPowMat ((π 1 : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ) t f g =
      (1 : Matrix (Fin t → A) (Fin t → A) ℂ) f g
    rw [map_one]
    exact congrFun (congrFun (tensorPowMat_one (A := A) t) f) g
  map_mul' g₁ g₂ := by
    ext f h
    change tensorPowMat ((π (g₁ * g₂) : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ) t f h =
      (tensorPowMat (π g₁ : Matrix A A ℂ) t * tensorPowMat (π g₂ : Matrix A A ℂ) t) f h
    rw [map_mul]
    exact congrFun (congrFun (tensorPowMat_mul (π g₁ : Matrix A A ℂ) (π g₂ : Matrix A A ℂ) t) f) h

theorem continuous_rep_entry {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π) (a b : N) :
    Continuous (fun g : G => (π g : Matrix N N ℂ) a b) := by
  have hmat : Continuous (fun g : G => (π g : Matrix N N ℂ)) :=
    continuous_subtype_val.comp hπ
  exact (continuous_apply b).comp ((continuous_apply a).comp hmat)

theorem continuous_tensorPowRep {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π) (t : ℕ) :
    Continuous (tensorPowRep π t) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun f g => ?_
  change Continuous (fun x : G => ∏ i : Fin t, (π x : Matrix A A ℂ) (f i) (g i))
  exact continuous_finsetProd _ fun i _ => continuous_rep_entry π hπ (f i) (g i)

/-- The 2-copy Kronecker unitary representation `g ↦ π(g) ⊗_K π(g)` on `A × A`. -/
def twoCopyRep {G : Type*} [Group G]
    (π : G →* Matrix.unitaryGroup A ℂ) :
    G →* Matrix.unitaryGroup (A × A) ℂ where
  toFun g :=
    ⟨(π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ),
      Matrix.kronecker_mem_unitary (π g).2 (π g).2⟩
  map_one' := by
    ext i j
    change (((π 1 : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ) ⊗ₖ
      ((π 1 : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ)) i j =
      (1 : Matrix (A × A) (A × A) ℂ) i j
    rw [map_one]
    change ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix A A ℂ)) i j = _
    rw [Matrix.one_kronecker_one]
  map_mul' g₁ g₂ := by
    ext i j
    change (((π (g₁ * g₂) : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ) ⊗ₖ
      ((π (g₁ * g₂) : Matrix.unitaryGroup A ℂ) : Matrix A A ℂ)) i j =
      (((π g₁ : Matrix A A ℂ) ⊗ₖ (π g₁ : Matrix A A ℂ)) *
        ((π g₂ : Matrix A A ℂ) ⊗ₖ (π g₂ : Matrix A A ℂ))) i j
    rw [map_mul]
    change (((π g₁ : Matrix A A ℂ) * (π g₂ : Matrix A A ℂ)) ⊗ₖ
      ((π g₁ : Matrix A A ℂ) * (π g₂ : Matrix A A ℂ))) i j = _
    rw [Matrix.mul_kronecker_mul]

theorem continuous_twoCopyRep {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π) :
    Continuous (twoCopyRep π) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun p q => ?_
  change Continuous (fun x : G => (π x : Matrix A A ℂ) p.1 q.1 * (π x : Matrix A A ℂ) p.2 q.2)
  exact (continuous_rep_entry π hπ p.1 q.1).mul (continuous_rep_entry π hπ p.2 q.2)

theorem continuous_adConj_entry {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π) (X : Matrix N N ℂ) (i j : N) :
    Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X i j) := by
  have heq : (fun g : G => adConj (π g : Matrix N N ℂ) X i j) =
      fun g : G => ∑ k : N, (∑ l : N, (π g : Matrix N N ℂ) i l * X l k) *
        star ((π g : Matrix N N ℂ) j k) := by
    funext g
    simp [adConj, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.mul ?_ (continuous_star.comp (continuous_rep_entry π hπ j k))
  exact continuous_finsetSum _ fun l _ => (continuous_rep_entry π hπ i l).mul continuous_const

theorem integrable_adConj_entry {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix N N ℂ) (i j : N) :
    Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X i j) μ :=
  (continuous_adConj_entry π hπ X i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Entrywise conjugation moment superoperator `M_μ(X) = ∫ g, π(g) X π(g)ᴴ dμ(g)`. -/
def momentOp {G : Type*} [Group G] [MeasurableSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (μ : Measure G) (X : Matrix N N ℂ) : Matrix N N ℂ :=
  Matrix.of fun i j => ∫ g : G, adConj (π g : Matrix N N ℂ) X i j ∂μ

/-- Haar moment superoperator `M_G(X) = ∫ g, π(g) X π(g)ᴴ dμ_G(g)` on compact `G`. -/
def haarMomentOp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) : Matrix N N ℂ :=
  momentOp π (compactHaar G) X

/-- Real expectation of `vqaLoss ρ O (π g)` under a measure `μ` on `G`. -/
def measureLossMean {G : Type*} [Group G] [MeasurableSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (μ : Measure G) (ρ O : Matrix A A ℂ) : ℝ :=
  ∫ g : G, vqaLoss ρ O (π g : Matrix A A ℂ) ∂μ

/-- Real variance of `vqaLoss ρ O (π g)` under a measure `μ` on `G`. -/
def measureLossVar {G : Type*} [Group G] [MeasurableSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (μ : Measure G) (ρ O : Matrix A A ℂ) : ℝ :=
  ∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ) - measureLossMean π μ ρ O) ^ 2 ∂μ

theorem continuous_vqaLoss {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π) (ρ O : Matrix A A ℂ) :
    Continuous (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ)) := by
  have heq : (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ)) =
      fun g : G => (∑ i : A, ∑ k : A, adConj (π g : Matrix A A ℂ) ρ i k * O k i).re := by
    funext g
    simp [vqaLoss, adConj, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [heq]
  refine Complex.continuous_re.comp ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    (continuous_adConj_entry π hπ ρ i k).mul continuous_const

theorem integrable_vqaLoss {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (ρ O : Matrix A A ℂ) :
    Integrable (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ)) μ :=
  (continuous_vqaLoss π hπ ρ O).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem momentOp_add {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (X Y : Matrix N N ℂ) :
    momentOp π μ (X + Y) = momentOp π μ X + momentOp π μ Y := by
  ext i j
  simp only [momentOp, Matrix.of_apply, Matrix.add_apply, adConj_add]
  exact integral_add (integrable_adConj_entry π hπ μ X i j) (integrable_adConj_entry π hπ μ Y i j)

theorem momentOp_smul {G : Type*} [Group G] [MeasurableSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ)
    (μ : Measure G) (c : ℂ) (X : Matrix N N ℂ) :
    momentOp π μ (c • X) = c • momentOp π μ X := by
  ext i j
  simp only [momentOp, Matrix.of_apply, Matrix.smul_apply, adConj_smul, smul_eq_mul]
  exact integral_const_mul c _

theorem momentOp_conjTranspose {G : Type*} [Group G] [MeasurableSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ)
    (μ : Measure G) (X : Matrix N N ℂ) :
    (momentOp π μ X)ᴴ = momentOp π μ Xᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, momentOp, Matrix.of_apply]
  have h1 : star (∫ g : G, adConj (π g : Matrix N N ℂ) X j i ∂μ) =
      ∫ g : G, star (adConj (π g : Matrix N N ℂ) X j i) ∂μ := by
    simpa [Complex.star_def] using
      (Complex.conjCLE.integral_comp_comm
        (φ := fun g : G => adConj (π g : Matrix N N ℂ) X j i) (μ := μ)).symm
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have h2 := congrFun (congrFun (adConj_conjTranspose (π g : Matrix N N ℂ) X) i) j
  simpa [Matrix.conjTranspose_apply] using h2

theorem momentOp_isHermitian {G : Type*} [Group G] [MeasurableSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ)
    (μ : Measure G) {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (momentOp π μ X).IsHermitian := by
  change (momentOp π μ X)ᴴ = momentOp π μ X
  rw [momentOp_conjTranspose, hX.eq]

theorem trace_mul_momentOp {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (X Y : Matrix N N ℂ) :
    (momentOp π μ X * Y).trace = ∫ g : G, (adConj (π g : Matrix N N ℂ) X * Y).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, momentOp, Matrix.of_apply]
  have hint : ∀ i k : N, Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X i k * Y k i) μ :=
    fun i k => (integrable_adConj_entry π hπ μ X i k).mul_const (Y k i)
  calc ∑ i : N, ∑ k : N, (∫ g : G, adConj (π g : Matrix N N ℂ) X i k ∂μ) * Y k i
      = ∑ i : N, ∑ k : N, ∫ g : G, adConj (π g : Matrix N N ℂ) X i k * Y k i ∂μ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          exact (integral_mul_const (Y k i) _).symm
    _ = ∑ i : N, ∫ g : G, ∑ k : N, adConj (π g : Matrix N N ℂ) X i k * Y k i ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (integral_finsetSum _ fun k _ => hint i k).symm
    _ = ∫ g : G, ∑ i : N, ∑ k : N, adConj (π g : Matrix N N ℂ) X i k * Y k i ∂μ := by
          exact (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k).symm

theorem momentOp_mul_left {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (A X : Matrix N N ℂ) :
    A * momentOp π μ X = Matrix.of fun i j => ∫ g : G, (A * adConj (π g : Matrix N N ℂ) X) i j ∂μ := by
  ext i j
  simp only [Matrix.mul_apply, momentOp, Matrix.of_apply]
  have hint : ∀ k : N, Integrable (fun g : G => A i k * adConj (π g : Matrix N N ℂ) X k j) μ :=
    fun k => (integrable_adConj_entry π hπ μ X k j).const_mul (A i k)
  calc ∑ k : N, A i k * ∫ g : G, adConj (π g : Matrix N N ℂ) X k j ∂μ
      = ∑ k : N, ∫ g : G, A i k * adConj (π g : Matrix N N ℂ) X k j ∂μ := by
          refine Finset.sum_congr rfl fun k _ => (integral_const_mul (A i k) _).symm
    _ = ∫ g : G, ∑ k : N, A i k * adConj (π g : Matrix N N ℂ) X k j ∂μ :=
          (integral_finsetSum _ fun k _ => hint k).symm

theorem momentOp_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (X B : Matrix N N ℂ) :
    momentOp π μ X * B = Matrix.of fun i j => ∫ g : G, (adConj (π g : Matrix N N ℂ) X * B) i j ∂μ := by
  ext i j
  simp only [Matrix.mul_apply, momentOp, Matrix.of_apply]
  have hint : ∀ k : N, Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X i k * B k j) μ :=
    fun k => (integrable_adConj_entry π hπ μ X i k).mul_const (B k j)
  calc ∑ k : N, (∫ g : G, adConj (π g : Matrix N N ℂ) X i k ∂μ) * B k j
      = ∑ k : N, ∫ g : G, adConj (π g : Matrix N N ℂ) X i k * B k j ∂μ := by
          refine Finset.sum_congr rfl fun k _ => (integral_mul_const (B k j) _).symm
    _ = ∫ g : G, ∑ k : N, adConj (π g : Matrix N N ℂ) X i k * B k j ∂μ :=
          (integral_finsetSum _ fun k _ => hint k).symm

theorem adConj_momentOp {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (U X : Matrix N N ℂ) :
    adConj U (momentOp π μ X) =
      Matrix.of fun i j => ∫ g : G, adConj (U * (π g : Matrix N N ℂ)) X i j ∂μ := by
  unfold adConj
  rw [momentOp_mul_left π hπ μ U X]
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hint : ∀ k : N, Integrable
      (fun g : G => (U * adConj (π g : Matrix N N ℂ) X) i k * Uᴴ k j) μ := by
    intro k
    have hc : Continuous (fun g : G => (U * adConj (π g : Matrix N N ℂ) X) i k * Uᴴ k j) := by
      simp only [Matrix.mul_apply]
      exact (continuous_finsetSum _ fun l _ =>
        continuous_const.mul (continuous_adConj_entry π hπ X l k)).mul continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∑ k : N, (∫ g : G, (U * adConj (π g : Matrix N N ℂ) X) i k ∂μ) * Uᴴ k j
      = ∑ k : N, ∫ g : G, (U * adConj (π g : Matrix N N ℂ) X) i k * Uᴴ k j ∂μ := by
          refine Finset.sum_congr rfl fun k _ => (integral_mul_const (Uᴴ k j) _).symm
    _ = ∫ g : G, ∑ k : N, (U * adConj (π g : Matrix N N ℂ) X) i k * Uᴴ k j ∂μ :=
          (integral_finsetSum _ fun k _ => hint k).symm
    _ = ∫ g : G, ((U * (π g : Matrix N N ℂ)) * X * (U * (π g : Matrix N N ℂ))ᴴ) i j ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          have h := congrFun (congrFun (adConj_mul U (π g : Matrix N N ℂ) X).symm i) j
          simpa [adConj, Matrix.mul_apply] using h

theorem trace_momentOp {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ] (X : Matrix N N ℂ) :
    (momentOp π μ X).trace = X.trace := by
  have h := trace_mul_momentOp π hπ μ X 1
  simp only [Matrix.mul_one] at h
  rw [h]
  have htr : ∀ g : G, (adConj (π g : Matrix N N ℂ) X).trace = X.trace :=
    fun g => trace_adConj (π g).2 X
  simp_rw [htr, integral_const, probReal_univ, one_smul]

theorem measureLossMean_eq_trace_momentOp {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (ρ O : Matrix A A ℂ) :
    measureLossMean π μ ρ O = (momentOp π μ ρ * O).trace.re := by
  unfold measureLossMean
  rw [trace_mul_momentOp π hπ μ ρ O]
  have hint : Integrable (fun g : G => (adConj (π g : Matrix A A ℂ) ρ * O).trace) μ := by
    have hc : Continuous (fun g : G => (adConj (π g : Matrix A A ℂ) ρ * O).trace) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        (continuous_adConj_entry π hπ ρ i k).mul continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ g : G, (adConj (π g : Matrix A A ℂ) ρ * O).trace ∂μ).re =
      ∫ g : G, (adConj (π g : Matrix A A ℂ) ρ * O).trace.re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  rfl

theorem measureLossSecondMoment_eq_trace_twoCopy {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] {ρ O : Matrix A A ℂ}
    (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 ∂μ) =
      (momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re := by
  rw [trace_mul_momentOp (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) (O ⊗ₖ O)]
  have hpt : ∀ g : G,
      (adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace =
        ((vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2 : ℝ) : ℂ) := by
    intro g
    set U : Matrix A A ℂ := (π g : Matrix A A ℂ)
    have h1 : adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ) * (O ⊗ₖ O) =
        (adConj U ρ * O) ⊗ₖ (adConj U ρ * O) := by
      change (U ⊗ₖ U) * (ρ ⊗ₖ ρ) * (U ⊗ₖ U)ᴴ * (O ⊗ₖ O) = _
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      rfl
    rw [h1, Matrix.trace_kronecker]
    have htr_real : (adConj U ρ * O).trace = ((vqaLoss ρ O U : ℝ) : ℂ) := by
      have hherm : (adConj U ρ).IsHermitian := adConj_isHermitian U hρ
      have hst : star (adConj U ρ * O).trace = (adConj U ρ * O).trace :=
        trace_mul_hermitian_real hherm hO
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
      exact hst.symm
    rw [htr_real]
    push_cast
    ring
  simp_rw [hpt]
  have hint : Integrable (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2) μ :=
    ((continuous_vqaLoss π hπ ρ O).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hofReal :
      (∫ g : G, ((vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2 : ℝ) : ℂ) ∂μ) =
        ((∫ g : G, vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint
  rw [hofReal, Complex.ofReal_re]

theorem measureLossVar_eq_second_sub_sq_mean {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ] (ρ O : Matrix A A ℂ) :
    measureLossVar π μ ρ O =
      (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 ∂μ) -
        (measureLossMean π μ ρ O) ^ 2 := by
  set m := measureLossMean π μ ρ O
  have h1 : Integrable (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ)) μ :=
    integrable_vqaLoss π hπ μ ρ O
  have h2 : Integrable (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2) μ :=
    ((continuous_vqaLoss π hπ ρ O).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h12 : Integrable (fun g : G =>
      vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2 - 2 * m * vqaLoss ρ O (π g : Matrix A A ℂ)) μ :=
    h2.sub (h1.const_mul (2 * m))
  unfold measureLossVar
  change (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ) - m) ^ 2 ∂μ) = _
  have hexp : ∀ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ) - m) ^ 2 =
      (vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2 - 2 * m * vqaLoss ρ O (π g : Matrix A A ℂ)) + m ^ 2 := by
    intro g; ring
  simp_rw [hexp]
  rw [integral_add h12 (integrable_const (m ^ 2)),
    integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change (∫ g, vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2 ∂μ) - 2 * m * m + m ^ 2 =
    (∫ g, vqaLoss ρ O (π g : Matrix A A ℂ) ^ 2 ∂μ) - m ^ 2
  ring

/-- **Lemma 1 (Compact-group Haar / general probability measure version, Eq. 41, `c002`)**:
If either `ρ` or `O` commutes with `π(g)` for all `g ∈ G`, then `vqaLoss ρ O (π g) = Re Tr(ρ O)`
identically, `E_μ[ℓ] = Re Tr(ρ O)`, and `Var_μ[ℓ] = 0`. -/
theorem lemma1_haar_commuting_loss_flat {G : Type*} [Group G] [MeasurableSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ)
    (μ : Measure G) [IsProbabilityMeasure μ] (ρ O : Matrix A A ℂ)
    (hcomm : (∀ g : G, (π g : Matrix A A ℂ) * ρ = ρ * (π g : Matrix A A ℂ)) ∨
             (∀ g : G, O * (π g : Matrix A A ℂ) = (π g : Matrix A A ℂ) * O)) :
    (∀ g : G, vqaLoss ρ O (π g : Matrix A A ℂ) = (ρ * O).trace.re) ∧
    measureLossMean π μ ρ O = (ρ * O).trace.re ∧
    measureLossVar π μ ρ O = 0 := by
  have hconst : ∀ g : G, vqaLoss ρ O (π g : Matrix A A ℂ) = (ρ * O).trace.re := by
    intro g
    unfold vqaLoss
    have hu1 : (π g : Matrix A A ℂ) * (π g : Matrix A A ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (π g).2
    have hu2 : (π g : Matrix A A ℂ)ᴴ * (π g : Matrix A A ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (π g).2
    rcases hcomm with hρ | hO
    · calc ((π g : Matrix A A ℂ) * ρ * (π g : Matrix A A ℂ)ᴴ * O).trace.re
          = (ρ * ((π g : Matrix A A ℂ) * (π g : Matrix A A ℂ)ᴴ) * O).trace.re := by
              rw [hρ g]; simp [Matrix.mul_assoc]
        _ = (ρ * O).trace.re := by rw [hu1, Matrix.mul_one]
    · calc ((π g : Matrix A A ℂ) * ρ * (π g : Matrix A A ℂ)ᴴ * O).trace.re
          = (O * ((π g : Matrix A A ℂ) * ρ * (π g : Matrix A A ℂ)ᴴ)).trace.re := by
              rw [Matrix.trace_mul_comm]
        _ = ((O * (π g : Matrix A A ℂ)) * ρ * (π g : Matrix A A ℂ)ᴴ).trace.re := by
              simp [Matrix.mul_assoc]
        _ = ((π g : Matrix A A ℂ) * (O * ρ) * (π g : Matrix A A ℂ)ᴴ).trace.re := by
              rw [hO g]; simp [Matrix.mul_assoc]
        _ = (((π g : Matrix A A ℂ)ᴴ * (π g : Matrix A A ℂ)) * (O * ρ)).trace.re := by
              rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = (O * ρ).trace.re := by rw [hu2, Matrix.one_mul]
        _ = (ρ * O).trace.re := by rw [Matrix.trace_mul_comm]
  have hmean : measureLossMean π μ ρ O = (ρ * O).trace.re := by
    unfold measureLossMean
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  have hvar : measureLossVar π μ ρ O = 0 := by
    unfold measureLossVar
    rw [hmean]
    simp_rw [hconst, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    exact integral_zero G ℝ
  exact ⟨hconst, hmean, hvar⟩

/-- Commutant of a unitary representation `π : G →* U(N)` inside `Matrix N N ℂ`:
all matrices fixed by `Ad_{π(g)}` for every `g ∈ G`. -/
def repCommutant {G : Type*} [Group G] (π : G →* Matrix.unitaryGroup N ℂ) :
    Submodule ℂ (Matrix N N ℂ) where
  carrier := { X : Matrix N N ℂ | ∀ g : G, adConj (π g : Matrix N N ℂ) X = X }
  add_mem' ha hb g := by rw [adConj_add, ha g, hb g]
  zero_mem' g := by simp [adConj]
  smul_mem' c X hX g := by rw [adConj_smul, hX g]

/-- **Lemma 2 (Eqs. 47–51, `c003`)**:
For any continuous unitary representation `π : G →* U(N)` of a compact topological group `G`
(and in particular for every `t`-copy representation `tensorPowRep π t`), the Haar moment
superoperator `haarMomentOp π` is a Hilbert–Schmidt self-adjoint, `G`-equivariant orthogonal
projection onto the commutant `repCommutant π`. -/
theorem lemma2_haarMomentOp_orthogonal_projection {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π) :
    (∀ X Y : Matrix N N ℂ,
      hsInner (haarMomentOp π X) Y = hsInner X (haarMomentOp π Y)) ∧
    (∀ (h : G) (X : Matrix N N ℂ),
      adConj (π h : Matrix N N ℂ) (haarMomentOp π X) = haarMomentOp π X) ∧
    (∀ (h : G) (X : Matrix N N ℂ),
      haarMomentOp π (adConj (π h : Matrix N N ℂ) X) = haarMomentOp π X) ∧
    (∀ X : Matrix N N ℂ, X ∈ repCommutant π → haarMomentOp π X = X) ∧
    (∀ X : Matrix N N ℂ, haarMomentOp π (haarMomentOp π X) = haarMomentOp π X) ∧
    (∀ X Y : Matrix N N ℂ, Y ∈ repCommutant π →
      hsInner (X - haarMomentOp π X) Y = 0) := by
  have hleft : ∀ (h : G) (X : Matrix N N ℂ),
      adConj (π h : Matrix N N ℂ) (haarMomentOp π X) = haarMomentOp π X := by
    intro h X
    unfold haarMomentOp
    rw [adConj_momentOp π hπ (compactHaar G) (π h : Matrix N N ℂ) X]
    ext i j
    simp only [momentOp, Matrix.of_apply]
    have hmul : ∀ g : G, ((π h : Matrix N N ℂ) * (π g : Matrix N N ℂ)) =
        (π (h * g) : Matrix N N ℂ) := fun g => by rw [map_mul]; rfl
    simp_rw [hmul]
    exact integral_mul_left_eq_self (μ := compactHaar G)
      (fun g : G => adConj (π g : Matrix N N ℂ) X i j) h
  have hright : ∀ (h : G) (X : Matrix N N ℂ),
      haarMomentOp π (adConj (π h : Matrix N N ℂ) X) = haarMomentOp π X := by
    intro h X
    ext i j
    simp only [haarMomentOp, momentOp, Matrix.of_apply]
    have hmul : ∀ g : G, adConj (π g : Matrix N N ℂ) (adConj (π h : Matrix N N ℂ) X) i j =
        adConj (π (g * h) : Matrix N N ℂ) X i j := fun g => by
      rw [← adConj_mul]; congr 2; rw [map_mul]; rfl
    simp_rw [hmul]
    exact integral_mul_right_eq_self (μ := compactHaar G)
      (fun g : G => adConj (π g : Matrix N N ℂ) X i j) h
  have hfix : ∀ X : Matrix N N ℂ, X ∈ repCommutant π → haarMomentOp π X = X := by
    intro X hX
    ext i j
    simp only [haarMomentOp, momentOp, Matrix.of_apply]
    have hpt : ∀ g : G, adConj (π g : Matrix N N ℂ) X i j = X i j :=
      fun g => congrFun (congrFun (hX g) i) j
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have hidem : ∀ X : Matrix N N ℂ, haarMomentOp π (haarMomentOp π X) = haarMomentOp π X :=
    fun X => hfix (haarMomentOp π X) (fun h => hleft h X)
  have hsa : ∀ X Y : Matrix N N ℂ,
      hsInner (haarMomentOp π X) Y = hsInner X (haarMomentOp π Y) := by
    intro X Y
    unfold hsInner haarMomentOp
    rw [momentOp_conjTranspose, trace_mul_momentOp π hπ (compactHaar G) Xᴴ Y]
    have hinv_step : ∀ g : G,
        (adConj (π g : Matrix N N ℂ) Xᴴ * Y).trace =
          (Xᴴ * adConj (π g⁻¹ : Matrix N N ℂ) Y).trace := by
      intro g
      have hU : (π g : Matrix N N ℂ)ᴴ = (π g⁻¹ : Matrix N N ℂ) := by
        have hm := map_inv π g
        have hcoe : (π g⁻¹ : Matrix N N ℂ) = ((π g)⁻¹ : Matrix.unitaryGroup N ℂ) := by rw [hm]
        rw [hcoe]; rfl
      have h1 := hsInner_adConj_left (π g : Matrix N N ℂ) X Y
      unfold hsInner at h1
      rw [adConj_conjTranspose, hU] at h1
      exact h1
    simp_rw [hinv_step]
    rw [integral_inv_eq_self (fun g : G => (Xᴴ * adConj (π g : Matrix N N ℂ) Y).trace)
      (compactHaar G)]
    have hrhs : (Xᴴ * momentOp π (compactHaar G) Y).trace =
        ∫ g : G, (Xᴴ * adConj (π g : Matrix N N ℂ) Y).trace ∂(compactHaar G) := by
      rw [Matrix.trace_mul_comm, trace_mul_momentOp π hπ (compactHaar G) Y Xᴴ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => Matrix.trace_mul_comm _ _)
    exact hrhs.symm
  have horth : ∀ X Y : Matrix N N ℂ, Y ∈ repCommutant π →
      hsInner (X - haarMomentOp π X) Y = 0 := by
    intro X Y hY
    unfold hsInner
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
    change hsInner X Y - hsInner (haarMomentOp π X) Y = 0
    rw [hsa X Y, hfix Y hY, sub_self]
  exact ⟨hsa, hleft, hright, hfix, hidem, horth⟩

/-- Entrywise expansion of any `ℝ`-linear map `L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ` commutes with
`momentOp`. -/
theorem linearMap_real_momentOp {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ]
    (L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ) (X : Matrix N N ℂ) (a b : N) :
    L (momentOp π μ X) a b = ∫ g : G, L (adConj (π g : Matrix N N ℂ) X) a b ∂μ := by
  have hdecomp : ∀ M : Matrix N N ℂ,
      M = ∑ i : N, ∑ j : N,
        ((M i j).re • Matrix.single i j (1 : ℂ) +
         (M i j).im • Matrix.single i j Complex.I) := by
    intro M
    ext x y
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      Complex.real_smul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp [Complex.re_add_im]
      · intro j _ hjb
        simp [hjb]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hia]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hL_eval : ∀ M : Matrix N N ℂ,
      L M a b = ∑ i : N, ∑ j : N,
        (((M i j).re : ℂ) * L (Matrix.single i j 1) a b +
         ((M i j).im : ℂ) * L (Matrix.single i j Complex.I) a b) := by
    intro M
    conv_lhs => rw [hdecomp M]
    simp only [map_sum, map_add, map_smul, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
  rw [hL_eval (momentOp π μ X)]
  have hre_int (i j : N) :
      ((momentOp π μ X i j).re : ℂ) =
        ∫ g : G, ((adConj (π g : Matrix N N ℂ) X i j).re : ℂ) ∂μ := by
    have h1 : (momentOp π μ X i j).re = ∫ g : G, (adConj (π g : Matrix N N ℂ) X i j).re ∂μ :=
      (Complex.reCLM.integral_comp_comm (integrable_adConj_entry π hπ μ X i j)).symm
    have h2 : Integrable (fun g : G => (adConj (π g : Matrix N N ℂ) X i j).re) μ :=
      Complex.reCLM.integrable_comp (integrable_adConj_entry π hπ μ X i j)
    rw [h1]
    exact (Complex.ofRealCLM.integral_comp_comm h2).symm
  have him_int (i j : N) :
      ((momentOp π μ X i j).im : ℂ) =
        ∫ g : G, ((adConj (π g : Matrix N N ℂ) X i j).im : ℂ) ∂μ := by
    have h1 : (momentOp π μ X i j).im = ∫ g : G, (adConj (π g : Matrix N N ℂ) X i j).im ∂μ :=
      (Complex.imCLM.integral_comp_comm (integrable_adConj_entry π hπ μ X i j)).symm
    have h2 : Integrable (fun g : G => (adConj (π g : Matrix N N ℂ) X i j).im) μ :=
      Complex.imCLM.integrable_comp (integrable_adConj_entry π hπ μ X i j)
    rw [h1]
    exact (Complex.ofRealCLM.integral_comp_comm h2).symm
  have hint_re (i j : N) :
      Integrable (fun g : G => ((adConj (π g : Matrix N N ℂ) X i j).re : ℂ) *
        L (Matrix.single i j 1) a b) μ :=
    ((Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_adConj_entry π hπ X i j))).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_im (i j : N) :
      Integrable (fun g : G => ((adConj (π g : Matrix N N ℂ) X i j).im : ℂ) *
        L (Matrix.single i j Complex.I) a b) μ :=
    ((Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp (continuous_adConj_entry π hπ X i j))).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_both (i j : N) :
      Integrable (fun g : G =>
        ((adConj (π g : Matrix N N ℂ) X i j).re : ℂ) * L (Matrix.single i j 1) a b +
        ((adConj (π g : Matrix N N ℂ) X i j).im : ℂ) * L (Matrix.single i j Complex.I) a b) μ :=
    (hint_re i j).add (hint_im i j)
  calc ∑ i : N, ∑ j : N,
        (((momentOp π μ X i j).re : ℂ) * L (Matrix.single i j 1) a b +
         ((momentOp π μ X i j).im : ℂ) * L (Matrix.single i j Complex.I) a b)
      = ∑ i : N, ∑ j : N, ∫ g : G,
          (((adConj (π g : Matrix N N ℂ) X i j).re : ℂ) * L (Matrix.single i j 1) a b +
           ((adConj (π g : Matrix N N ℂ) X i j).im : ℂ) * L (Matrix.single i j Complex.I) a b) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hre_int i j, him_int i j, ← integral_mul_const, ← integral_mul_const,
          ← integral_add (hint_re i j) (hint_im i j)]
    _ = ∑ i : N, ∫ g : G, ∑ j : N,
          (((adConj (π g : Matrix N N ℂ) X i j).re : ℂ) * L (Matrix.single i j 1) a b +
           ((adConj (π g : Matrix N N ℂ) X i j).im : ℂ) * L (Matrix.single i j Complex.I) a b) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (integral_finsetSum _ fun j _ => hint_both i j).symm
    _ = ∫ g : G, ∑ i : N, ∑ j : N,
          (((adConj (π g : Matrix N N ℂ) X i j).re : ℂ) * L (Matrix.single i j 1) a b +
           ((adConj (π g : Matrix N N ℂ) X i j).im : ℂ) * L (Matrix.single i j Complex.I) a b) ∂μ := by
        exact (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_both i j).symm
    _ = ∫ g : G, L (adConj (π g : Matrix N N ℂ) X) a b ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => (hL_eval _).symm)

/-- **Centerless simple-ideal zero-mean corollary (Eq. 51, `c003`)**:
If an `Ad_G`-invariant real subspace `V ⊆ Matrix N N ℂ` has trivial `G`-invariants (`V ∩ comm(G) = {0}`)
and `X ∈ V`, then `haarMomentOp π X = 0`. -/
theorem lemma2_haarMomentOp_eq_zero_of_trivial_invariants {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (V : Submodule ℝ (Matrix N N ℂ))
    (hVinv : ∀ (g : G) (X : Matrix N N ℂ), X ∈ V → adConj (π g : Matrix N N ℂ) X ∈ V)
    (hVtriv : ∀ X ∈ V, X ∈ repCommutant π → X = 0)
    {X : Matrix N N ℂ} (hX : X ∈ V) :
    haarMomentOp π X = 0 := by
  have hmem : haarMomentOp π X ∈ V := by
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
    let P : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ :=
      LinearMap.id - V.subtype.comp (V.projectionOnto W hVW)
    have hPV : ∀ Y ∈ V, P Y = 0 := by
      intro Y hY
      change Y - ((V.projectionOnto W hVW Y : V) : Matrix N N ℂ) = 0
      have hpr := Submodule.projectionOnto_apply_left (p := V) (q := W) hVW ⟨Y, hY⟩
      rw [hpr, sub_self]
    have hP0 : P (haarMomentOp π X) = 0 := by
      ext a b
      rw [haarMomentOp, linearMap_real_momentOp π hπ (compactHaar G) P X a b]
      have hzero : ∀ g : G, P (adConj (π g : Matrix N N ℂ) X) a b = 0 := by
        intro g
        rw [hPV _ (hVinv g X hX)]
        rfl
      simp_rw [hzero]
      exact integral_zero G ℂ
    have hsub : haarMomentOp π X = (V.projectionOnto W hVW (haarMomentOp π X) : Matrix N N ℂ) :=
      sub_eq_zero.mp hP0
    rw [hsub]
    exact (V.projectionOnto W hVW (haarMomentOp π X)).2
  have hcomm : haarMomentOp π X ∈ repCommutant π :=
    fun h => (lemma2_haarMomentOp_orthogonal_projection π hπ).2.1 h X
  exact hVtriv (haarMomentOp π X) hmem hcomm

end MomentOperators

/-! ## Section 2: Real Symmetric Schur's Lemma, Split Casimir (Lemmas 3–4), Proposition 1, and Unconditional Theorem 1 -/

section SchurAndCasimir

/-- **Real Symmetric Schur's Lemma (`c003`)**:
On a finite-dimensional real inner product space `E` of dimension `d ≥ 1` equipped with an
`ℝ`-irreducible `G`-action `α`, every symmetric (`T.IsSymmetric`) `G`-equivariant linear map
`T : E →ₗ[ℝ] E` is a real scalar multiple of the identity `T = c • id`, and `c` equals the
normalized trace `(∑ r, ⟪e r, T (e r)⟫) / d` in any orthonormal basis `e`. -/
theorem real_symmetric_schur_lemma {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : 0 < d) (hdim : Module.finrank ℝ E = d)
    (α : G → E →ₗ[ℝ] E)
    (hirr : ∀ W : Submodule ℝ E, (∀ g : G, ∀ x ∈ W, α g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : E →ₗ[ℝ] E) (hTsym : T.IsSymmetric)
    (hTcomm : ∀ (g : G) (x : E), T (α g x) = α g (T x)) :
    ∃ c : ℝ, T = c • LinearMap.id ∧
      ∀ (e : OrthonormalBasis (Fin d) ℝ E),
        c = (∑ r : Fin d, inner ℝ (e r) (T (e r))) / (d : ℝ) := by
  let i0 : Fin d := ⟨0, hd⟩
  let c : ℝ := hTsym.eigenvalues hdim i0
  have hev : Module.End.HasEigenvector T c (hTsym.eigenvectorBasis hdim i0) :=
    hTsym.hasEigenvector_eigenvectorBasis hdim i0
  let W : Submodule ℝ E := LinearMap.ker (T - c • LinearMap.id)
  have hWinv : ∀ g : G, ∀ x ∈ W, α g x ∈ W := by
    intro g x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx ⊢
    rw [hTcomm g x, hx, map_smul]
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hmem : hTsym.eigenvectorBasis hdim i0 ∈ W := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact Module.End.mem_eigenspace_iff.mp hev.1
    rw [hbot, Submodule.mem_bot] at hmem
    exact hev.2 hmem
  have hWtop : W = ⊤ := (hirr W hWinv).resolve_left hWne
  have hTeq : T = c • LinearMap.id := by
    ext x
    have hmem : x ∈ W := hWtop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hmem
    simpa using hmem
  refine ⟨c, hTeq, fun e => ?_⟩
  have hsum : (∑ r : Fin d, inner ℝ (e r) (T (e r))) = (d : ℝ) * c := by
    rw [hTeq]
    have hterm : ∀ r : Fin d, inner ℝ (e r) ((c • (LinearMap.id : E →ₗ[ℝ] E)) (e r)) = c := by
      intro r
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 r]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [hsum, mul_div_cancel_left₀ c hd0]

/-- **Schur's Lemma for non-isomorphic real irreducibles (`c003`)**:
Any `G`-equivariant linear map `S : E₂ →ₗ[ℝ] E₁` between two `ℝ`-irreducible `G`-representations
that admit no `G`-equivariant linear equivalence is identically zero. -/
theorem real_noniso_irrep_schur_zero {G E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (α₁ : G → E₁ →ₗ[ℝ] E₁) (α₂ : G → E₂ →ₗ[ℝ] E₂)
    (hirr₁ : ∀ W : Submodule ℝ E₁, (∀ g : G, ∀ x ∈ W, α₁ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr₂ : ∀ W : Submodule ℝ E₂, (∀ g : G, ∀ x ∈ W, α₂ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnoniso : ¬ ∃ φ : E₂ ≃ₗ[ℝ] E₁, ∀ g x, φ (α₂ g x) = α₁ g (φ x))
    (S : E₂ →ₗ[ℝ] E₁) (hScomm : ∀ g x, S (α₂ g x) = α₁ g (S x)) :
    S = 0 := by
  by_contra hSnz
  have hker_inv : ∀ g : G, ∀ x ∈ LinearMap.ker S, α₂ g x ∈ LinearMap.ker S := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hScomm, hx, map_zero]
  have hker_ne_top : LinearMap.ker S ≠ ⊤ := by
    intro htop
    apply hSnz
    ext x
    have hx : x ∈ LinearMap.ker S := htop.symm ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hx
  have hker_bot : LinearMap.ker S = ⊥ := (hirr₂ _ hker_inv).resolve_right hker_ne_top
  have hrange_inv : ∀ g : G, ∀ y ∈ LinearMap.range S, α₁ g y ∈ LinearMap.range S := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨α₂ g x, hScomm g x⟩
  have hrange_ne_bot : LinearMap.range S ≠ ⊥ := by
    intro hbot
    apply hSnz
    ext x
    have hx : S x ∈ LinearMap.range S := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx
    simpa using hx
  have hrange_top : LinearMap.range S = ⊤ := (hirr₁ _ hrange_inv).resolve_left hrange_ne_bot
  have hbij : Function.Bijective S :=
    ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
  exact hnoniso ⟨LinearEquiv.ofBijective S hbij, hScomm⟩

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Split quadratic Casimir element `C = ∑_r B_r ⊗_K B_r` for a Hermitian orthonormal basis `B`
(Lemma 3, Eq. 55). -/
def splitCasimir {d : ℕ} (B : Fin d → Matrix A A ℂ) : Matrix (A × A) (A × A) ℂ :=
  ∑ r : Fin d, B r ⊗ₖ B r

/-- **Eq. (58) (`c001`, `c003`)**: `⟨C, C⟩_HS = dim(g)` for any HS-orthonormal basis `B`. -/
theorem lemma3_casimir_norm_sq {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0) :
    hsInner (splitCasimir B) (splitCasimir B) = (d : ℂ) := by
  unfold hsInner splitCasimir
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  have hterm : ∀ r : Fin d,
      ((B r ⊗ₖ B r)ᴴ * ∑ s : Fin d, B s ⊗ₖ B s).trace = 1 := by
    intro r
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hpair : ∀ s : Fin d, ((B r ⊗ₖ B r)ᴴ * (B s ⊗ₖ B s)).trace = if r = s then 1 else 0 := by
      intro s
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
      change hsInner (B r) (B s) * hsInner (B r) (B s) = _
      rw [hBorth r s]
      split_ifs <;> simp
    simp_rw [hpair]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Lemma 4 Casimir–purity identity (Eq. 59, `c001`, `c003`)**:
For any HS-orthonormal Hermitian basis `B` of `i g` and Hermitian `H`,
`⟨C, H ⊗_K H⟩_HS = P_g(H)`. -/
theorem lemma4_casimir_inner_tensor_sq {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBh : ∀ r, (B r).IsHermitian)
    (H : Matrix A A ℂ) (hH : H.IsHermitian) :
    hsInner (splitCasimir B) (H ⊗ₖ H) = (gPurity B H : ℂ) := by
  unfold hsInner splitCasimir gPurity
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  change hsInner (B r) H * hsInner (B r) H = ((hsInner (B r) H).re : ℂ) ^ 2
  have hre := hsInner_hermitian_eq_ofReal (hBh r) hH
  conv_lhs => rw [hre]
  rw [sq]

/-- Coordinate isomorphism between an HS-orthonormal Hermitian basis `B : Fin d → Matrix A A ℂ`
and `EuclideanSpace ℝ (Fin d)`. -/
def basisToMatrix {d : ℕ} (B : Fin d → Matrix A A ℂ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix A A ℂ :=
  ∑ r : Fin d, ((v r : ℝ) : ℂ) • B r

/-- Dual coordinate map sending `X` to its real HS-inner-product vector in `EuclideanSpace ℝ (Fin d)`. -/
def matrixToBasis {d : ℕ} (B : Fin d → Matrix A A ℂ) (X : Matrix A A ℂ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d => (hsInner (B r) X).re)

/-- Real subspace spanned by a finite family of Hermitian matrices `B : Fin d → Matrix A A ℂ`. -/
def hermSpan {d : ℕ} (B : Fin d → Matrix A A ℂ) : Submodule ℝ (Matrix A A ℂ) :=
  Submodule.span ℝ (Set.range B)

omit [Fintype A] [DecidableEq A] in
theorem basisToMatrix_mem_hermSpan {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    basisToMatrix B v ∈ hermSpan B := by
  unfold basisToMatrix hermSpan
  refine Submodule.sum_mem _ fun r _ => ?_
  change (v r) • B r ∈ Submodule.span ℝ (Set.range B)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

omit [Fintype A] [DecidableEq A] in
theorem basisToMatrix_isHermitian {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBh : ∀ r, (B r).IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    (basisToMatrix B v).IsHermitian := by
  change (basisToMatrix B v)ᴴ = basisToMatrix B v
  unfold basisToMatrix
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hBh r).eq]

theorem matrixToBasis_basisToMatrix {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    matrixToBasis B (basisToMatrix B v) = v := by
  ext r
  simp only [matrixToBasis, basisToMatrix, WithLp.ofLp_toLp]
  unfold hsInner
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hterm : ∀ s : Fin d, ((B r)ᴴ * (((v s : ℝ) : ℂ) • B s)).trace.re =
      if r = s then v s else 0 := by
    intro s
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    change (((v s : ℝ) : ℂ) * hsInner (B r) (B s)).re = _
    rw [hBorth r s]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

theorem basisToMatrix_matrixToBasis_eq_gProj {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (X : Matrix A A ℂ) :
    basisToMatrix B (matrixToBasis B X) = gProj B X :=
  rfl

private theorem euclideanSpace_single_apply {d : ℕ} (s r : Fin d) (a : ℝ) :
    (EuclideanSpace.single s a) r = if r = s then a else 0 := by
  simp [EuclideanSpace.single]

theorem gProj_eq_self_of_mem_hermSpan {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    {X : Matrix A A ℂ} (hX : X ∈ hermSpan B) :
    gProj B X = X := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨s, rfl⟩
    have h := congrArg (basisToMatrix B)
      (matrixToBasis_basisToMatrix B hBorth (EuclideanSpace.single s (1 : ℝ)))
    have h1 : basisToMatrix B (EuclideanSpace.single s (1 : ℝ)) = B s := by
      unfold basisToMatrix
      rw [Finset.sum_eq_single s]
      · rw [euclideanSpace_single_apply, ite_eq_left rfl]; simp
      · intro r _ hrs; rw [euclideanSpace_single_apply, ite_eq_right hrs]; simp
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [h1] at h
    exact h
  · simp [gProj, hsInner]
  · intro x y _ _ hx hy
    have hadd : gProj B (x + y) = gProj B x + gProj B y := by
      unfold gProj hsInner
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.ofReal_add, add_smul]
    rw [hadd, hx, hy]
  · intro c x _ hx
    have hsmul : gProj B (c • x) = c • gProj B x := by
      unfold gProj hsInner
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (((B r)ᴴ * ((c : ℂ) • x)).trace.re : ℂ) • B r =
        (c : ℂ) • (((B r)ᴴ * x).trace.re : ℂ) • B r
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.ofReal_mul, smul_smul]
    rw [hsmul, hx]

theorem isHermitian_of_mem_hermSpan {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBh : ∀ r, (B r).IsHermitian)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    {X : Matrix A A ℂ} (hX : X ∈ hermSpan B) :
    X.IsHermitian := by
  rw [← gProj_eq_self_of_mem_hermSpan B hBorth hX, ← basisToMatrix_matrixToBasis_eq_gProj B X]
  exact basisToMatrix_isHermitian B hBh (matrixToBasis B X)

theorem hsInner_re_basisToMatrix {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (v w : EuclideanSpace ℝ (Fin d)) :
    (hsInner (basisToMatrix B v) (basisToMatrix B w)).re = inner ℝ v w := by
  unfold hsInner basisToMatrix
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hterm : ∀ r : Fin d,
      (((((v r : ℝ) : ℂ) • B r)ᴴ * ∑ s : Fin d, ((w s : ℝ) : ℂ) • B s)).trace.re =
        v r * w r := by
    intro r
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_sum]
    have hinner : ∀ s : Fin d, ((B r)ᴴ * (((w s : ℝ) : ℂ) • B s)).trace.re =
        if r = s then w s else 0 := by
      intro s
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      change (((w s : ℝ) : ℂ) * hsInner (B r) (B s)).re = _
      rw [hBorth r s]
      split_ifs <;> simp
    simp_rw [hinner]
    simp
  simp_rw [hterm]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem hsInner_re_eq_inner_matrixToBasis {d : ℕ} (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    {X : Matrix A A ℂ} (hX : X ∈ hermSpan B) (Y : Matrix A A ℂ) :
    (hsInner X Y).re = inner ℝ (matrixToBasis B X) (matrixToBasis B Y) := by
  have hXg : X = basisToMatrix B (matrixToBasis B X) :=
    (gProj_eq_self_of_mem_hermSpan B hBorth hX).symm
  conv_lhs => rw [hXg]
  unfold hsInner basisToMatrix matrixToBasis
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
  change (hsInner (B r) X).re * (hsInner (B r) Y).re =
    (hsInner (B r) Y).re * (hsInner (B r) X).re
  ring

theorem gPurity_eq_norm_sq_matrixToBasis {d : ℕ} (B : Fin d → Matrix A A ℂ) (H : Matrix A A ℂ) :
    gPurity B H = ‖matrixToBasis B H‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold gPurity matrixToBasis
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Induced real orthogonal representation `α_B(g)` on `EuclideanSpace ℝ (Fin d)` of an
`Ad_G`-invariant Hermitian subspace `hermSpan B`. -/
def inducedCoordAction {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ) (g : G) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := matrixToBasis B (adConj (π g : Matrix A A ℂ) (basisToMatrix B v))
  map_add' v w := by
    have hadd : basisToMatrix B (v + w) = basisToMatrix B v + basisToMatrix B w := by
      unfold basisToMatrix
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [PiLp.add_apply, Complex.ofReal_add, add_smul]
    ext r
    simp only [matrixToBasis, WithLp.ofLp_toLp, PiLp.add_apply]
    rw [hadd, adConj_add]
    unfold hsInner
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' c v := by
    have hsm : basisToMatrix B (c • v) = (c : ℂ) • basisToMatrix B v := by
      unfold basisToMatrix
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      change (((c * v s : ℝ) : ℂ)) • B s = (c : ℂ) • (((v s : ℝ) : ℂ) • B s)
      rw [Complex.ofReal_mul, smul_smul]
    ext r
    simp only [matrixToBasis, WithLp.ofLp_toLp, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hsm, adConj_smul]
    unfold hsInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private theorem inducedCoordAction_basisToMatrix {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (g : G) (v : EuclideanSpace ℝ (Fin d)) :
    basisToMatrix B (inducedCoordAction π B g v) = adConj (π g : Matrix A A ℂ) (basisToMatrix B v) :=
  gProj_eq_self_of_mem_hermSpan B hBorth (hVinv g _ (basisToMatrix_mem_hermSpan B v))

private theorem inducedCoordAction_orth {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (g : G) (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (inducedCoordAction π B g v) (inducedCoordAction π B g w) = inner ℝ v w := by
  rw [← hsInner_re_basisToMatrix B hBorth,
    inducedCoordAction_basisToMatrix π B hBorth hVinv,
    inducedCoordAction_basisToMatrix π B hBorth hVinv,
    hsInner_adConj_both (π g).2, hsInner_re_basisToMatrix B hBorth]

private theorem inducedCoordAction_mul {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (g h : G) (v : EuclideanSpace ℝ (Fin d)) :
    inducedCoordAction π B (g * h) v = inducedCoordAction π B g (inducedCoordAction π B h v) := by
  rw [← matrixToBasis_basisToMatrix B hBorth (inducedCoordAction π B (g * h) v),
    ← matrixToBasis_basisToMatrix B hBorth (inducedCoordAction π B g (inducedCoordAction π B h v)),
    inducedCoordAction_basisToMatrix π B hBorth hVinv,
    inducedCoordAction_basisToMatrix π B hBorth hVinv,
    inducedCoordAction_basisToMatrix π B hBorth hVinv, map_mul]
  exact congrArg (matrixToBasis B) (adConj_mul (π g : Matrix A A ℂ) (π h : Matrix A A ℂ) _)

private theorem inducedCoordAction_one {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (v : EuclideanSpace ℝ (Fin d)) :
    inducedCoordAction π B 1 v = v := by
  rw [← matrixToBasis_basisToMatrix B hBorth (inducedCoordAction π B 1 v),
    inducedCoordAction_basisToMatrix π B hBorth hVinv, map_one]
  change matrixToBasis B (adConj (1 : Matrix A A ℂ) (basisToMatrix B v)) = v
  rw [adConj_one, matrixToBasis_basisToMatrix B hBorth]

private theorem inducedCoordAction_adj {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (g : G) (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (inducedCoordAction π B g v) w = inner ℝ v (inducedCoordAction π B g⁻¹ w) := by
  calc inner ℝ (inducedCoordAction π B g v) w
      = inner ℝ (inducedCoordAction π B g v) (inducedCoordAction π B (g * g⁻¹) w) := by
          rw [mul_inv_cancel, inducedCoordAction_one π B hBorth hVinv]
    _ = inner ℝ (inducedCoordAction π B g v) (inducedCoordAction π B g (inducedCoordAction π B g⁻¹ w)) := by
          rw [inducedCoordAction_mul π B hBorth hVinv]
    _ = inner ℝ v (inducedCoordAction π B g⁻¹ w) :=
          inducedCoordAction_orth π B hBorth hVinv g v (inducedCoordAction π B g⁻¹ w)

private theorem inducedCoordAction_irr {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (hirr : ∀ W : Submodule ℝ (Matrix A A ℂ), W ≤ hermSpan B →
      (∀ g : G, ∀ X ∈ W, adConj (π g : Matrix A A ℂ) X ∈ W) → W = ⊥ ∨ W = hermSpan B) :
    ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ g : G, ∀ v ∈ W, inducedCoordAction π B g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hWinv
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Matrix A A ℂ :=
    { toFun := basisToMatrix B
      map_add' := fun v w => by
        unfold basisToMatrix
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [PiLp.add_apply, Complex.ofReal_add, add_smul]
      map_smul' := fun c v => by
        unfold basisToMatrix
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (((c * v r : ℝ) : ℂ)) • B r = (c : ℂ) • (((v r : ℝ) : ℂ) • B r)
        rw [Complex.ofReal_mul, smul_smul] }
  have hWM_le : W.map φ ≤ hermSpan B := by
    rintro _ ⟨v, _, rfl⟩
    exact basisToMatrix_mem_hermSpan B v
  have hWM_inv : ∀ g : G, ∀ X ∈ W.map φ, adConj (π g : Matrix A A ℂ) X ∈ W.map φ := by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨inducedCoordAction π B g v, hWinv g v hv,
      inducedCoordAction_basisToMatrix π B hBorth hVinv g v⟩
  rcases hirr (W.map φ) hWM_le hWM_inv with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h0 : φ v = 0 := by
      have hmem : φ v ∈ W.map φ := ⟨v, hv, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    have h1 : matrixToBasis B (basisToMatrix B v) = matrixToBasis B 0 :=
      congrArg (matrixToBasis B) h0
    rw [matrixToBasis_basisToMatrix B hBorth] at h1
    ext r
    have hr := congrFun (congrArg WithLp.ofLp h1) r
    simpa [matrixToBasis, hsInner] using hr
  · right
    rw [Submodule.eq_top_iff']
    intro v
    have hmem : φ v ∈ W.map φ := by rw [htop]; exact basisToMatrix_mem_hermSpan B v
    rcases hmem with ⟨w, hw, hwv⟩
    have heq : w = v := by
      have h1 : matrixToBasis B (basisToMatrix B w) = matrixToBasis B (basisToMatrix B v) :=
        congrArg (matrixToBasis B) hwv
      rwa [matrixToBasis_basisToMatrix B hBorth, matrixToBasis_basisToMatrix B hBorth] at h1
    rwa [← heq]

private theorem continuous_inducedCoordAction_inner {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (B : Fin d → Matrix A A ℂ) (x v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun g : G => inner ℝ (inducedCoordAction π B g x) v) := by
  have heq : (fun g : G => inner ℝ (inducedCoordAction π B g x) v) =
      fun g : G => ∑ r : Fin d,
        (hsInner (B r) (adConj (π g : Matrix A A ℂ) (basisToMatrix B x))).re * v r := by
    funext g
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, inducedCoordAction, LinearMap.coe_mk, AddHom.coe_mk,
      matrixToBasis, WithLp.ofLp_toLp]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [heq]
  refine continuous_finsetSum _ fun r _ => Continuous.mul ?_ continuous_const
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    Complex.continuous_re.comp (continuous_const.mul (continuous_adConj_entry π hπ _ k i))

private theorem vqaLoss_eq_inner_inducedCoordAction {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBh : ∀ r, (B r).IsHermitian)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    {O : Matrix A A ℂ} (hO : O ∈ hermSpan B) (ρ : Matrix A A ℂ) (g : G) :
    vqaLoss ρ O (π g : Matrix A A ℂ) =
      inner ℝ (inducedCoordAction π B g⁻¹ (matrixToBasis B O)) (matrixToBasis B ρ) := by
  have hOh : O.IsHermitian := isHermitian_of_mem_hermSpan B hBh hBorth hO
  have hxO : basisToMatrix B (matrixToBasis B O) = O := gProj_eq_self_of_mem_hermSpan B hBorth hO
  unfold vqaLoss
  have hinv_eq : (π g⁻¹ : Matrix A A ℂ) = (π g : Matrix A A ℂ)ᴴ := by
    have hm := map_inv π g
    have hcoe : (π g⁻¹ : Matrix A A ℂ) = ((π g)⁻¹ : Matrix.unitaryGroup A ℂ) := by rw [hm]
    rw [hcoe]; rfl
  have hcyc : ((π g : Matrix A A ℂ) * ρ * (π g : Matrix A A ℂ)ᴴ * O).trace =
      hsInner (adConj (π g⁻¹ : Matrix A A ℂ) O) ρ := by
    unfold hsInner
    rw [(adConj_isHermitian _ hOh).eq]
    unfold adConj
    rw [hinv_eq, Matrix.conjTranspose_conjTranspose]
    calc ((π g : Matrix A A ℂ) * ρ * (π g : Matrix A A ℂ)ᴴ * O).trace
        = (((π g : Matrix A A ℂ) * ρ) * ((π g : Matrix A A ℂ)ᴴ * O)).trace := by simp [Matrix.mul_assoc]
      _ = (((π g : Matrix A A ℂ)ᴴ * O) * ((π g : Matrix A A ℂ) * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = ((π g : Matrix A A ℂ)ᴴ * O * (π g : Matrix A A ℂ) * ρ).trace := by simp [Matrix.mul_assoc]
  rw [hcyc, hsInner_re_eq_inner_matrixToBasis B hBorth (hVinv g⁻¹ O hO) ρ]
  have hcoord : matrixToBasis B (adConj (π g⁻¹ : Matrix A A ℂ) O) =
      inducedCoordAction π B g⁻¹ (matrixToBasis B O) := by
    change matrixToBasis B (adConj (π g⁻¹ : Matrix A A ℂ) O) =
      matrixToBasis B (adConj (π g⁻¹ : Matrix A A ℂ) (basisToMatrix B (matrixToBasis B O)))
    rw [hxO]
  rw [hcoord]

/-- **Unconditional Lemma 3 & Simple-Ideal Second Moment (Eqs. 10, 52–59, `c003`)**:
Let `G` be a compact topological group with continuous unitary representation `π : G →* U(A)`,
and let `V = hermSpan B` (`d ≥ 1`) be an `Ad_G`-invariant Hermitian subspace with HS-orthonormal
basis `B : Fin d → Matrix A A ℂ` that is `ℝ`-irreducible under `Ad_G`. Then for any `O ∈ V`
and any Hermitian `ρ`:
1. Exact second-moment identity:
   `∫ g, (vqaLoss ρ O (π g))² dμ_G = P_V(ρ) * P_V(O) / d`;
2. Exact Casimir operator identity (Eq. 56):
   `haarMomentOp (twoCopyRep π) (O ⊗_K O) = (P_V(O) / d) • splitCasimir B`. -/
theorem lemma3_haar_second_moment_casimir_projection {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    {d : ℕ} (hd : 0 < d) (B : Fin d → Matrix A A ℂ)
    (hBh : ∀ r, (B r).IsHermitian)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (hirr : ∀ W : Submodule ℝ (Matrix A A ℂ), W ≤ hermSpan B →
      (∀ g : G, ∀ X ∈ W, adConj (π g : Matrix A A ℂ) X ∈ W) → W = ⊥ ∨ W = hermSpan B)
    {O : Matrix A A ℂ} (hO : O ∈ hermSpan B) :
    (∀ ρ : Matrix A A ℂ, ρ.IsHermitian →
      (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 ∂(compactHaar G)) =
        gPurity B ρ * gPurity B O / (d : ℝ)) ∧
    haarMomentOp (twoCopyRep π) (O ⊗ₖ O) =
      (((gPurity B O / (d : ℝ)) : ℝ) : ℂ) • splitCasimir B := by
  let α := inducedCoordAction π B
  let xO : EuclideanSpace ℝ (Fin d) := matrixToBasis B O
  have hxO : basisToMatrix B xO = O := gProj_eq_self_of_mem_hermSpan B hBorth hO
  have hcont_inner : ∀ v, Continuous (fun g : G => inner ℝ (α g xO) v) :=
    continuous_inducedCoordAction_inner π hπ B xO
  have hcoord_cont : ∀ r : Fin d, Continuous (fun g : G => α g xO r) := by
    intro r
    have h := hcont_inner (EuclideanSpace.single r 1)
    have heq : (fun g : G => inner ℝ (α g xO) (EuclideanSpace.single r 1)) =
        fun g : G => α g xO r := by
      funext g; rw [EuclideanSpace.inner_single_right]; simp
    rwa [heq] at h
  let Tfun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v =>
    WithLp.toLp 2 (fun r : Fin d =>
      ∫ g : G, inner ℝ (α g xO) v * (α g xO r) ∂(compactHaar G))
  have hT_inner : ∀ v w : EuclideanSpace ℝ (Fin d),
      inner ℝ (Tfun v) w =
        ∫ g : G, inner ℝ (α g xO) v * inner ℝ (α g xO) w ∂(compactHaar G) := by
    intro v w
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Tfun]
    have hint : ∀ r : Fin d,
        Integrable (fun g : G => inner ℝ (α g xO) v * (α g xO r) * w r) (compactHaar G) := fun r =>
      (((hcont_inner v).mul (hcoord_cont r)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∑ r : Fin d, w r * ∫ g : G, inner ℝ (α g xO) v * (α g xO r) ∂(compactHaar G)
        = ∑ r : Fin d, (∫ g : G, inner ℝ (α g xO) v * (α g xO r) ∂(compactHaar G)) * w r :=
            Finset.sum_congr rfl fun r _ => mul_comm _ _
      _ = ∑ r : Fin d, ∫ g : G, inner ℝ (α g xO) v * (α g xO r) * w r ∂(compactHaar G) :=
            Finset.sum_congr rfl fun r _ => (integral_mul_const (w r) _).symm
      _ = ∫ g : G, ∑ r : Fin d, inner ℝ (α g xO) v * (α g xO r) * w r ∂(compactHaar G) :=
            (integral_finsetSum _ fun r _ => hint r).symm
      _ = ∫ g : G, inner ℝ (α g xO) v * inner ℝ (α g xO) w ∂(compactHaar G) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
            dsimp only
            conv_rhs => rhs; rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct, star_trivial, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := Tfun
      map_add' := fun v₁ v₂ => by
        apply ext_inner_right ℝ
        intro w
        rw [inner_add_left, hT_inner, hT_inner, hT_inner]
        have h1 : Integrable (fun g : G => inner ℝ (α g xO) v₁ * inner ℝ (α g xO) w) (compactHaar G) :=
          ((hcont_inner v₁).mul (hcont_inner w)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun g : G => inner ℝ (α g xO) v₂ * inner ℝ (α g xO) w) (compactHaar G) :=
          ((hcont_inner v₂).mul (hcont_inner w)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        rw [inner_add_right, add_mul]
      map_smul' := fun c v => by
        apply ext_inner_right ℝ
        intro w
        simp only [RingHom.id_apply, real_inner_smul_left]
        rw [hT_inner, hT_inner, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        rw [real_inner_smul_right]; ring }
  have hTsym : T.IsSymmetric := by
    intro v w
    change inner ℝ (Tfun v) w = inner ℝ v (Tfun w)
    rw [real_inner_comm (Tfun w) v, hT_inner v w, hT_inner w v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp only; exact mul_comm _ _)
  have hTcomm : ∀ (h : G) (v : EuclideanSpace ℝ (Fin d)), T (α h v) = α h (T v) := by
    intro h v
    apply ext_inner_right ℝ
    intro w
    change inner ℝ (Tfun (α h v)) w = inner ℝ (α h (Tfun v)) w
    rw [hT_inner, inducedCoordAction_adj π B hBorth hVinv h (Tfun v) w, hT_inner]
    have hshift := (integral_mul_left_eq_self (μ := compactHaar G)
      (fun g : G => inner ℝ (α g xO) (α h v) * inner ℝ (α g xO) w) h).symm
    rw [hshift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [inducedCoordAction_mul π B hBorth hVinv h g xO,
      inducedCoordAction_orth π B hBorth hVinv h (α g xO) v,
      inducedCoordAction_adj π B hBorth hVinv h (α g xO) w]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  obtain ⟨c, hTc, hc_trace⟩ :=
    real_symmetric_schur_lemma hd hfin α (inducedCoordAction_irr π B hBorth hVinv hirr) T hTsym hTcomm
  have hc_val : c = gPurity B O / (d : ℝ) := by
    rw [hc_trace (EuclideanSpace.basisFun (Fin d) ℝ)]
    have hsum : (∑ r : Fin d, inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ r)
        (T (EuclideanSpace.basisFun (Fin d) ℝ r))) = gPurity B O := by
      have hterm : ∀ r : Fin d,
          inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ r)
            (T (EuclideanSpace.basisFun (Fin d) ℝ r)) =
            ∫ g : G, (inner ℝ (α g xO) (EuclideanSpace.basisFun (Fin d) ℝ r)) ^ 2 ∂(compactHaar G) := by
        intro r
        rw [real_inner_comm]
        change inner ℝ (Tfun _) _ = _
        rw [hT_inner]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp only; ring)
      simp_rw [hterm]
      have hint_r (r : Fin d) :
          Integrable (fun g : G => (inner ℝ (α g xO) (EuclideanSpace.basisFun (Fin d) ℝ r)) ^ 2)
            (compactHaar G) :=
        ((hcont_inner _).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum _ fun r _ => hint_r r]
      have hnorm : ∀ g : G,
          (∑ r : Fin d, (inner ℝ (α g xO) (EuclideanSpace.basisFun (Fin d) ℝ r)) ^ 2) =
            ‖xO‖ ^ 2 := by
        intro g
        have h1 : (∑ r : Fin d, (inner ℝ (α g xO) (EuclideanSpace.basisFun (Fin d) ℝ r)) ^ 2) =
            ‖α g xO‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hi : inner ℝ (α g xO) (EuclideanSpace.basisFun (Fin d) ℝ r) = α g xO r := by
            rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp
          rw [hi, Real.norm_eq_abs, sq_abs]
        have h2 : ‖α g xO‖ ^ 2 = ‖xO‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            inducedCoordAction_orth π B hBorth hVinv]
        rw [h1, h2]
      simp_rw [hnorm, integral_const, probReal_univ, one_smul]
      exact (gPurity_eq_norm_sq_matrixToBasis B O).symm
    rw [hsum]
  have hquad : ∀ v w : EuclideanSpace ℝ (Fin d),
      (∫ g : G, inner ℝ (α g xO) v * inner ℝ (α g xO) w ∂(compactHaar G)) =
        (gPurity B O / (d : ℝ)) * inner ℝ v w := by
    intro v w
    rw [← hT_inner v w]
    change inner ℝ (T v) w = _
    rw [hTc, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, hc_val]
  refine ⟨?_, ?_⟩
  · intro ρ _
    have hloss_eq : ∀ g : G, vqaLoss ρ O (π g : Matrix A A ℂ) =
        inner ℝ (α g⁻¹ xO) (matrixToBasis B ρ) :=
      vqaLoss_eq_inner_inducedCoordAction π B hBh hBorth hVinv hO ρ
    simp_rw [hloss_eq]
    rw [integral_inv_eq_self (fun g : G => inner ℝ (α g xO) (matrixToBasis B ρ) ^ 2)
      (compactHaar G)]
    simp_rw [sq]
    rw [hquad (matrixToBasis B ρ) (matrixToBasis B ρ), real_inner_self_eq_norm_sq,
      ← gPurity_eq_norm_sq_matrixToBasis B ρ]
    ring
  · have hpt : ∀ g : G,
        adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (O ⊗ₖ O) =
          ∑ r : Fin d, ∑ s : Fin d,
            (((α g xO r * α g xO s : ℝ) : ℂ)) • (B r ⊗ₖ B s) := by
      intro g
      have h1 : adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (O ⊗ₖ O) =
          adConj (π g : Matrix A A ℂ) O ⊗ₖ adConj (π g : Matrix A A ℂ) O := by
        unfold adConj
        change ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ)) * (O ⊗ₖ O) *
          ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ))ᴴ = _
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have h2 : adConj (π g : Matrix A A ℂ) O =
          ∑ r : Fin d, ((α g xO r : ℝ) : ℂ) • B r := by
        have := inducedCoordAction_basisToMatrix π B hBorth hVinv g xO
        rw [hxO] at this
        exact this.symm
      rw [h1, h2]
      ext p q
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      push_cast
      ring
    ext p q
    simp only [haarMomentOp, momentOp, Matrix.of_apply, Matrix.smul_apply, splitCasimir,
      Matrix.sum_apply, smul_eq_mul]
    simp_rw [hpt]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hint_rs (r s : Fin d) :
        Integrable (fun g : G => ((α g xO r * α g xO s : ℝ) : ℂ) * (B r ⊗ₖ B s) p q)
          (compactHaar G) :=
      ((Complex.continuous_ofReal.comp ((hcoord_cont r).mul (hcoord_cont s))).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_rs r s]
    have hsum_r : ∀ r : Fin d,
        (∫ g : G, ∑ s : Fin d, ((α g xO r * α g xO s : ℝ) : ℂ) * (B r ⊗ₖ B s) p q ∂(compactHaar G)) =
          ((gPurity B O / (d : ℝ) : ℝ) : ℂ) * (B r ⊗ₖ B r) p q := by
      intro r
      rw [integral_finsetSum _ fun s _ => hint_rs r s]
      have hterm : ∀ s : Fin d,
          (∫ g : G, ((α g xO r * α g xO s : ℝ) : ℂ) * (B r ⊗ₖ B s) p q ∂(compactHaar G)) =
            if r = s then ((gPurity B O / (d : ℝ) : ℝ) : ℂ) * (B r ⊗ₖ B s) p q else 0 := by
        intro s
        rw [integral_mul_const]
        have hintR : Integrable (fun g : G => α g xO r * α g xO s) (compactHaar G) :=
          ((hcoord_cont r).mul (hcoord_cont s)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hofR : (∫ g : G, ((α g xO r * α g xO s : ℝ) : ℂ) ∂(compactHaar G)) =
            ((∫ g : G, α g xO r * α g xO s ∂(compactHaar G) : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hintR
        rw [hofR]
        have hq := hquad (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)
        have hlhs :
            (∫ g : G, inner ℝ (α g xO) (EuclideanSpace.single r 1) *
              inner ℝ (α g xO) (EuclideanSpace.single s 1) ∂(compactHaar G)) =
              ∫ g : G, α g xO r * α g xO s ∂(compactHaar G) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          dsimp only
          simp [EuclideanSpace.inner_single_right]
        rw [hlhs] at hq
        have hrhs : inner ℝ (EuclideanSpace.single r (1 : ℝ)) (EuclideanSpace.single s (1 : ℝ)) =
            if r = s then 1 else 0 := by
          rw [EuclideanSpace.inner_single_right, euclideanSpace_single_apply]
          by_cases hrs : r = s <;> simp [hrs, eq_comm]
        rw [hrhs] at hq
        rw [hq]
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    simp_rw [hsum_r]
    rw [Finset.mul_sum]

/-- **Lemma 3 (Full 1-dimensionality of `(V ⊗_K V)^G` under absolute irreducibility, Eq. 55, `c003`)**:
If every `G`-equivariant `ℝ`-endomorphism of `V = hermSpan B` is a real scalar multiple of the
identity, then every `G`-invariant tensor `W = ∑_{r,s} w_{rs} (B_r ⊗_K B_s)` is a real scalar
multiple of the split quadratic Casimir `splitCasimir B`. -/
theorem lemma3_casimir_spans_invariants {G : Type*} [Group G] {d : ℕ}
    (π : G →* Matrix.unitaryGroup A ℂ) (B : Fin d → Matrix A A ℂ)
    (hBorth : ∀ r s, hsInner (B r) (B s) = if r = s then 1 else 0)
    (hVinv : ∀ (g : G) (X : Matrix A A ℂ), X ∈ hermSpan B → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B)
    (hAbsIrr : ∀ L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ g v, L (inducedCoordAction π B g v) = inducedCoordAction π B g (L v)) →
      ∃ c : ℝ, L = c • LinearMap.id)
    (w : Fin d → Fin d → ℝ)
    (hWinv : ∀ g : G,
      adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ)
        (∑ r : Fin d, ∑ s : Fin d, ((w r s : ℝ) : ℂ) • (B r ⊗ₖ B s)) =
      ∑ r : Fin d, ∑ s : Fin d, ((w r s : ℝ) : ℂ) • (B r ⊗ₖ B s)) :
    ∃ c : ℝ,
      (∑ r : Fin d, ∑ s : Fin d, ((w r s : ℝ) : ℂ) • (B r ⊗ₖ B s)) =
        ((c : ℝ) : ℂ) • splitCasimir B := by
  let α := inducedCoordAction π B
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (fun r : Fin d => ∑ s : Fin d, w r s * v s)
      map_add' := fun v₁ v₂ => by
        ext r; simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext r; simp [PiLp.smul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring }
  set Wmat : Matrix (A × A) (A × A) ℂ :=
    ∑ r : Fin d, ∑ s : Fin d, ((w r s : ℝ) : ℂ) • (B r ⊗ₖ B s)
  have hbilin : ∀ u v : EuclideanSpace ℝ (Fin d),
      (hsInner (basisToMatrix B u ⊗ₖ basisToMatrix B v) Wmat).re = inner ℝ u (L v) := by
    intro u v
    unfold hsInner Wmat basisToMatrix
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, L, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, Complex.re_ofReal_mul]
    have hinner1 : ((∑ a : Fin d, ((u a : ℝ) : ℂ) • B a)ᴴ * B r).trace = ((u r : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
      have ht : ∀ a : Fin d, ((((u a : ℝ) : ℂ) • B a)ᴴ * B r).trace =
          if a = r then ((u a : ℝ) : ℂ) else 0 := by
        intro a
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
        change ((u a : ℝ) : ℂ) * hsInner (B a) (B r) = _
        rw [hBorth a r]
        split_ifs <;> simp
      simp_rw [ht]; simp
    have hinner2 : ((∑ b : Fin d, ((v b : ℝ) : ℂ) • B b)ᴴ * B s).trace = ((v s : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
      have ht : ∀ b : Fin d, ((((v b : ℝ) : ℂ) • B b)ᴴ * B s).trace =
          if b = s then ((v b : ℝ) : ℂ) else 0 := by
        intro b
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
        change ((v b : ℝ) : ℂ) * hsInner (B b) (B s) = _
        rw [hBorth b s]
        split_ifs <;> simp
      simp_rw [ht]; simp
    rw [hinner1, hinner2]
    have hmulR : (((u r : ℝ) : ℂ) * ((v s : ℝ) : ℂ)).re = u r * v s := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hmulR]; ring
  have hLcomm : ∀ g v, L (α g v) = α g (L v) := by
    intro g v
    apply ext_inner_left ℝ
    intro u
    have h1 : ∀ u' : EuclideanSpace ℝ (Fin d), inner ℝ (α g u') (L (α g v)) = inner ℝ u' (L v) := by
      intro u'
      rw [← hbilin (α g u') (α g v), ← hbilin u' v,
        inducedCoordAction_basisToMatrix π B hBorth hVinv,
        inducedCoordAction_basisToMatrix π B hBorth hVinv]
      have hk : adConj (π g : Matrix A A ℂ) (basisToMatrix B u') ⊗ₖ
          adConj (π g : Matrix A A ℂ) (basisToMatrix B v) =
          adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ)
            (basisToMatrix B u' ⊗ₖ basisToMatrix B v) := by
        unfold adConj
        change _ = ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ)) *
          (basisToMatrix B u' ⊗ₖ basisToMatrix B v) *
          ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ))ᴴ
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      rw [hk]
      conv_lhs => rw [← hWinv g]
      rw [hsInner_adConj_both (twoCopyRep π g).2]
    calc inner ℝ u (L (α g v))
        = inner ℝ (α g (α g⁻¹ u)) (L (α g v)) := by
            rw [← inducedCoordAction_mul π B hBorth hVinv, mul_inv_cancel,
              inducedCoordAction_one π B hBorth hVinv]
      _ = inner ℝ (α g⁻¹ u) (L v) := h1 (α g⁻¹ u)
      _ = inner ℝ (α g (α g⁻¹ u)) (α g (L v)) :=
            (inducedCoordAction_orth π B hBorth hVinv g _ _).symm
      _ = inner ℝ u (α g (L v)) := by
            rw [← inducedCoordAction_mul π B hBorth hVinv, mul_inv_cancel,
              inducedCoordAction_one π B hBorth hVinv]
  obtain ⟨c, hLc⟩ := hAbsIrr L hLcomm
  refine ⟨c, ?_⟩
  have hw_eq : ∀ r s : Fin d, w r s = if r = s then c else 0 := by
    intro r s
    have h1 : L (EuclideanSpace.single s (1 : ℝ)) = c • EuclideanSpace.single s (1 : ℝ) := by
      rw [hLc]; rfl
    have h2 := congrFun (congrArg WithLp.ofLp h1) r
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.smul_apply,
      smul_eq_mul] at h2
    have hsum : (∑ k : Fin d, w r k * (EuclideanSpace.single s (1 : ℝ)) k) = w r s := by
      rw [Finset.sum_eq_single s]
      · rw [euclideanSpace_single_apply, ite_eq_left rfl, mul_one]
      · intro k _ hks; rw [euclideanSpace_single_apply, ite_eq_right hks, mul_zero]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hsum, euclideanSpace_single_apply] at h2
    rw [h2]
    split_ifs <;> ring
  unfold splitCasimir
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [hw_eq r r, ite_eq_left rfl]
  · intro s _ hsr
    rw [hw_eq r s, ite_eq_right (Ne.symm hsr)]
    simp
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- **Cross-moment vanishing between non-isomorphic real irreducible ideals (`c003`)**:
If `V₁ = hermSpan B₁` and `V₂ = hermSpan B₂` are non-isomorphic `ℝ`-irreducible `Ad_G`-modules
and `O₁ ∈ V₁`, `O₂ ∈ V₂`, then for any `ρ`:
`∫ g, vqaLoss ρ O₁ (π g) * vqaLoss ρ O₂ (π g) dμ_G = 0`. -/
theorem schur_noniso_ideals_cross_moment_zero {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    {d₁ d₂ : ℕ} (B₁ : Fin d₁ → Matrix A A ℂ) (B₂ : Fin d₂ → Matrix A A ℂ)
    (hBh₁ : ∀ r, (B₁ r).IsHermitian) (hBh₂ : ∀ r, (B₂ r).IsHermitian)
    (hBorth₁ : ∀ r s, hsInner (B₁ r) (B₁ s) = if r = s then 1 else 0)
    (hBorth₂ : ∀ r s, hsInner (B₂ r) (B₂ s) = if r = s then 1 else 0)
    (hVinv₁ : ∀ g X, X ∈ hermSpan B₁ → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B₁)
    (hVinv₂ : ∀ g X, X ∈ hermSpan B₂ → adConj (π g : Matrix A A ℂ) X ∈ hermSpan B₂)
    (hirr₁ : ∀ W : Submodule ℝ (Matrix A A ℂ), W ≤ hermSpan B₁ →
      (∀ g X, X ∈ W → adConj (π g : Matrix A A ℂ) X ∈ W) → W = ⊥ ∨ W = hermSpan B₁)
    (hirr₂ : ∀ W : Submodule ℝ (Matrix A A ℂ), W ≤ hermSpan B₂ →
      (∀ g X, X ∈ W → adConj (π g : Matrix A A ℂ) X ∈ W) → W = ⊥ ∨ W = hermSpan B₂)
    (hnoniso : ¬ ∃ φ : EuclideanSpace ℝ (Fin d₂) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d₁),
      ∀ g v, φ (inducedCoordAction π B₂ g v) = inducedCoordAction π B₁ g (φ v))
    {O₁ O₂ : Matrix A A ℂ} (hO₁ : O₁ ∈ hermSpan B₁) (hO₂ : O₂ ∈ hermSpan B₂)
    (ρ : Matrix A A ℂ) :
    (∫ g : G, vqaLoss ρ O₁ (π g : Matrix A A ℂ) * vqaLoss ρ O₂ (π g : Matrix A A ℂ)
      ∂(compactHaar G)) = 0 := by
  let α₁ := inducedCoordAction π B₁
  let α₂ := inducedCoordAction π B₂
  let x₁ := matrixToBasis B₁ O₁
  let x₂ := matrixToBasis B₂ O₂
  have hcont₁ : ∀ v, Continuous (fun g : G => inner ℝ (α₁ g x₁) v) :=
    continuous_inducedCoordAction_inner π hπ B₁ x₁
  have hcont₂ : ∀ v, Continuous (fun g : G => inner ℝ (α₂ g x₂) v) :=
    continuous_inducedCoordAction_inner π hπ B₂ x₂
  have hcoord₁ : ∀ r : Fin d₁, Continuous (fun g : G => α₁ g x₁ r) := by
    intro r
    have h := hcont₁ (EuclideanSpace.single r 1)
    have heq : (fun g : G => inner ℝ (α₁ g x₁) (EuclideanSpace.single r 1)) =
        fun g : G => α₁ g x₁ r := by
      funext g; rw [EuclideanSpace.inner_single_right]; simp
    rwa [heq] at h
  let Sfun : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₁) := fun v =>
    WithLp.toLp 2 (fun r : Fin d₁ =>
      ∫ g : G, inner ℝ (α₂ g x₂) v * (α₁ g x₁ r) ∂(compactHaar G))
  have hS_inner : ∀ (v : EuclideanSpace ℝ (Fin d₂)) (w : EuclideanSpace ℝ (Fin d₁)),
      inner ℝ (Sfun v) w =
        ∫ g : G, inner ℝ (α₂ g x₂) v * inner ℝ (α₁ g x₁) w ∂(compactHaar G) := by
    intro v w
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Sfun]
    have hint : ∀ r : Fin d₁,
        Integrable (fun g : G => inner ℝ (α₂ g x₂) v * (α₁ g x₁ r) * w r) (compactHaar G) := fun r =>
      (((hcont₂ v).mul (hcoord₁ r)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∑ r : Fin d₁, w r * ∫ g : G, inner ℝ (α₂ g x₂) v * (α₁ g x₁ r) ∂(compactHaar G)
        = ∑ r : Fin d₁, (∫ g : G, inner ℝ (α₂ g x₂) v * (α₁ g x₁ r) ∂(compactHaar G)) * w r :=
            Finset.sum_congr rfl fun r _ => mul_comm _ _
      _ = ∑ r : Fin d₁, ∫ g : G, inner ℝ (α₂ g x₂) v * (α₁ g x₁ r) * w r ∂(compactHaar G) :=
            Finset.sum_congr rfl fun r _ => (integral_mul_const (w r) _).symm
      _ = ∫ g : G, ∑ r : Fin d₁, inner ℝ (α₂ g x₂) v * (α₁ g x₁ r) * w r ∂(compactHaar G) :=
            (integral_finsetSum _ fun r _ => hint r).symm
      _ = ∫ g : G, inner ℝ (α₂ g x₂) v * inner ℝ (α₁ g x₁) w ∂(compactHaar G) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
            dsimp only
            conv_rhs => rhs; rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct, star_trivial, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
  let S : EuclideanSpace ℝ (Fin d₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    { toFun := Sfun
      map_add' := fun v₁ v₂ => by
        apply ext_inner_right ℝ; intro w
        rw [inner_add_left, hS_inner, hS_inner, hS_inner]
        have h1 : Integrable (fun g : G => inner ℝ (α₂ g x₂) v₁ * inner ℝ (α₁ g x₁) w) (compactHaar G) :=
          ((hcont₂ v₁).mul (hcont₁ w)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun g : G => inner ℝ (α₂ g x₂) v₂ * inner ℝ (α₁ g x₁) w) (compactHaar G) :=
          ((hcont₂ v₂).mul (hcont₁ w)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => by
          dsimp only; rw [inner_add_right, add_mul])
      map_smul' := fun c v => by
        apply ext_inner_right ℝ; intro w
        simp only [RingHom.id_apply, real_inner_smul_left]
        rw [hS_inner, hS_inner, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => by
          dsimp only; rw [real_inner_smul_right]; ring) }
  have hScomm : ∀ h v, S (α₂ h v) = α₁ h (S v) := by
    intro h v
    apply ext_inner_right ℝ; intro w
    change inner ℝ (Sfun (α₂ h v)) w = inner ℝ (α₁ h (Sfun v)) w
    rw [hS_inner, inducedCoordAction_adj π B₁ hBorth₁ hVinv₁ h (Sfun v) w, hS_inner]
    have hshift := (integral_mul_left_eq_self (μ := compactHaar G)
      (fun g : G => inner ℝ (α₂ g x₂) (α₂ h v) * inner ℝ (α₁ g x₁) w) h).symm
    rw [hshift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [inducedCoordAction_mul π B₂ hBorth₂ hVinv₂ h g x₂,
      inducedCoordAction_mul π B₁ hBorth₁ hVinv₁ h g x₁,
      inducedCoordAction_orth π B₂ hBorth₂ hVinv₂ h (α₂ g x₂) v,
      inducedCoordAction_adj π B₁ hBorth₁ hVinv₁ h (α₁ g x₁) w]
  have hS0 : S = 0 :=
    real_noniso_irrep_schur_zero α₁ α₂
      (inducedCoordAction_irr π B₁ hBorth₁ hVinv₁ hirr₁)
      (inducedCoordAction_irr π B₂ hBorth₂ hVinv₂ hirr₂)
      hnoniso S hScomm
  have hloss₁ : ∀ g : G, vqaLoss ρ O₁ (π g : Matrix A A ℂ) = inner ℝ (α₁ g⁻¹ x₁) (matrixToBasis B₁ ρ) :=
    vqaLoss_eq_inner_inducedCoordAction π B₁ hBh₁ hBorth₁ hVinv₁ hO₁ ρ
  have hloss₂ : ∀ g : G, vqaLoss ρ O₂ (π g : Matrix A A ℂ) = inner ℝ (α₂ g⁻¹ x₂) (matrixToBasis B₂ ρ) :=
    vqaLoss_eq_inner_inducedCoordAction π B₂ hBh₂ hBorth₂ hVinv₂ hO₂ ρ
  simp_rw [hloss₁, hloss₂]
  rw [integral_inv_eq_self
    (fun g : G => inner ℝ (α₁ g x₁) (matrixToBasis B₁ ρ) * inner ℝ (α₂ g x₂) (matrixToBasis B₂ ρ))
    (compactHaar G)]
  have hswap :
      (∫ g : G, inner ℝ (α₁ g x₁) (matrixToBasis B₁ ρ) * inner ℝ (α₂ g x₂) (matrixToBasis B₂ ρ)
        ∂(compactHaar G)) =
        inner ℝ (S (matrixToBasis B₂ ρ)) (matrixToBasis B₁ ρ) := by
    change _ = inner ℝ (Sfun (matrixToBasis B₂ ρ)) (matrixToBasis B₁ ρ)
    rw [hS_inner]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => mul_comm _ _)
  rw [hswap, hS0, LinearMap.zero_apply, inner_zero_left]

/-! ### Unconditional Proposition 1 (Product Compact Group) & Unconditional Theorem 1 -/

/-- Ordered product of a finite tuple of matrices indexed by `Fin k`. -/
def finMatProd {k : ℕ} (M : Fin k → Matrix A A ℂ) : Matrix A A ℂ :=
  (List.ofFn M).prod

theorem finMatProd_mem_unitaryGroup {k : ℕ} (U : Fin k → Matrix.unitaryGroup A ℂ) :
    finMatProd (fun j => (U j : Matrix A A ℂ)) ∈ Matrix.unitaryGroup A ℂ := by
  unfold finMatProd
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons]
      exact Submonoid.mul_mem _ (U 0).2 (ih (fun j => U j.succ))

/-- Commuting product unitary representation `g ↦ ∏_j π_j(g_j)` of `∀ j : Fin k, G_j`. -/
def prodFactorRep {k : ℕ} {Gj : Fin k → Type*} [∀ j, Group (Gj j)]
    (πj : ∀ j, Gj j →* Matrix.unitaryGroup A ℂ)
    (hcomm : ∀ (i j : Fin k), i ≠ j → ∀ (a : Gj i) (b : Gj j),
      (πj i a : Matrix A A ℂ) * (πj j b : Matrix A A ℂ) =
        (πj j b : Matrix A A ℂ) * (πj i a : Matrix A A ℂ)) :
    (∀ j : Fin k, Gj j) →* Matrix.unitaryGroup A ℂ where
  toFun g := ⟨finMatProd (fun j => (πj j (g j) : Matrix A A ℂ)),
    finMatProd_mem_unitaryGroup (fun j => πj j (g j))⟩
  map_one' := by
    apply Subtype.ext
    change finMatProd (fun j => (πj j 1 : Matrix A A ℂ)) = 1
    unfold finMatProd
    simp [map_one]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    change finMatProd (fun j => (πj j (g₁ j * g₂ j) : Matrix A A ℂ)) =
      finMatProd (fun j => (πj j (g₁ j) : Matrix A A ℂ)) *
        finMatProd (fun j => (πj j (g₂ j) : Matrix A A ℂ))
    have haux : ∀ (m : ℕ) (U V : Fin m → Matrix A A ℂ),
        (∀ i j : Fin m, i < j → V i * U j = U j * V i) →
        finMatProd (fun j => U j * V j) = finMatProd U * finMatProd V := by
      intro m
      induction m with
      | zero => intros; simp [finMatProd]
      | succ m ih =>
          intro U V hUV
          unfold finMatProd
          rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
            List.prod_cons, List.prod_cons, List.prod_cons]
          have hsub : finMatProd (fun j : Fin m => U j.succ * V j.succ) =
              finMatProd (fun j : Fin m => U j.succ) * finMatProd (fun j : Fin m => V j.succ) :=
            ih (fun j => U j.succ) (fun j => V j.succ)
              (fun i j hij => hUV i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
          change (U 0 * V 0) * finMatProd (fun j : Fin m => U j.succ * V j.succ) =
            (U 0 * finMatProd (fun j : Fin m => U j.succ)) *
              (V 0 * finMatProd (fun j : Fin m => V j.succ))
          rw [hsub]
          have hV0_comm : ∀ (l : List (Matrix A A ℂ)),
              (∀ M ∈ l, V 0 * M = M * V 0) → V 0 * l.prod = l.prod * V 0 := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons M tl ihl =>
                intro hM
                rw [List.prod_cons, ← Matrix.mul_assoc, hM M List.mem_cons_self,
                  Matrix.mul_assoc, ihl (fun X hX => hM X (List.mem_cons_of_mem _ hX)),
                  ← Matrix.mul_assoc]
          have hcomm0 : V 0 * finMatProd (fun j : Fin m => U j.succ) =
              finMatProd (fun j : Fin m => U j.succ) * V 0 := by
            unfold finMatProd
            refine hV0_comm _ ?_
            intro M hM
            rw [List.mem_ofFn] at hM
            rcases hM with ⟨j, rfl⟩
            exact hUV 0 j.succ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j.val))
          calc (U 0 * V 0) * (finMatProd (fun j : Fin m => U j.succ) *
                finMatProd (fun j : Fin m => V j.succ))
              = U 0 * (V 0 * finMatProd (fun j : Fin m => U j.succ)) *
                  finMatProd (fun j : Fin m => V j.succ) := by simp [Matrix.mul_assoc]
            _ = U 0 * (finMatProd (fun j : Fin m => U j.succ) * V 0) *
                  finMatProd (fun j : Fin m => V j.succ) := by rw [hcomm0]
            _ = (U 0 * finMatProd (fun j : Fin m => U j.succ)) *
                  (V 0 * finMatProd (fun j : Fin m => V j.succ)) := by simp [Matrix.mul_assoc]
    have hmul : (fun j => (πj j (g₁ j * g₂ j) : Matrix A A ℂ)) =
        fun j => (πj j (g₁ j) : Matrix A A ℂ) * (πj j (g₂ j) : Matrix A A ℂ) := by
      funext j; rw [map_mul]; rfl
    rw [hmul]
    exact haux k (fun j => (πj j (g₁ j) : Matrix A A ℂ)) (fun j => (πj j (g₂ j) : Matrix A A ℂ))
      (fun i j hij => hcomm i j (ne_of_lt hij) (g₂ i) (g₁ j))

theorem continuous_prodFactorRep {k : ℕ} {Gj : Fin k → Type*}
    [∀ j, Group (Gj j)] [∀ j, TopologicalSpace (Gj j)]
    (πj : ∀ j, Gj j →* Matrix.unitaryGroup A ℂ) (hπj : ∀ j, Continuous (πj j))
    (hcomm : ∀ (i j : Fin k), i ≠ j → ∀ (a : Gj i) (b : Gj j),
      (πj i a : Matrix A A ℂ) * (πj j b : Matrix A A ℂ) =
        (πj j b : Matrix A A ℂ) * (πj i a : Matrix A A ℂ)) :
    Continuous (prodFactorRep πj hcomm) := by
  refine Continuous.subtype_mk ?_ _
  have haux : ∀ (m : ℕ) (F : Fin m → (∀ j : Fin k, Gj j) → Matrix A A ℂ),
      (∀ i, Continuous (F i)) → Continuous (fun g => finMatProd (fun i => F i g)) := by
    intro m
    induction m with
    | zero => intro _ _; simpa [finMatProd] using continuous_const
    | succ m ih =>
        intro F hF
        have heq : (fun g => finMatProd (fun i : Fin (m + 1) => F i g)) =
            fun g => F 0 g * finMatProd (fun i : Fin m => F i.succ g) := by
          funext g; unfold finMatProd; rw [List.ofFn_succ, List.prod_cons]
        rw [heq]
        exact (hF 0).mul (ih (fun i => F i.succ) (fun i => hF i.succ))
  exact haux k (fun j g => (πj j (g j) : Matrix A A ℂ))
    (fun j => continuous_subtype_val.comp ((hπj j).comp (continuous_apply j)))

private theorem integrable_pi_eval_of_continuous {k : ℕ} {Gj : Fin k → Type*}
    [∀ j, TopologicalSpace (Gj j)] [∀ j, CompactSpace (Gj j)]
    [∀ j, MeasurableSpace (Gj j)] [∀ j, BorelSpace (Gj j)]
    (μj : ∀ j, Measure (Gj j)) [∀ j, IsProbabilityMeasure (μj j)]
    (j : Fin k) (f : Gj j → ℝ) (hf : Continuous f) :
    Integrable (fun g : ∀ i, Gj i => f (g j)) (Measure.pi μj) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp (measurable_pi_apply j)).aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun g => hC (g j) (Set.mem_univ _)

private theorem integral_pi_eval {k : ℕ} {Gj : Fin k → Type*}
    [∀ j, MeasurableSpace (Gj j)]
    (μj : ∀ j, Measure (Gj j)) [∀ j, IsProbabilityMeasure (μj j)]
    (j : Fin k) (f : Gj j → ℝ) (hf : Measurable f) :
    (∫ g : ∀ i, Gj i, f (g j) ∂(Measure.pi μj)) = ∫ x : Gj j, f x ∂(μj j) := by
  have hmp : MeasurePreserving (Function.eval j) (Measure.pi μj) (μj j) :=
    measurePreserving_eval μj j
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem integral_pi_eval_mul {k : ℕ} {Gj : Fin k → Type*}
    [∀ j, MeasurableSpace (Gj j)]
    (μj : ∀ j, Measure (Gj j)) [∀ j, IsProbabilityMeasure (μj j)]
    {j l : Fin k} (hjl : j ≠ l)
    (fj : Gj j → ℝ) (fl : Gj l → ℝ)
    (hfj_m : Measurable fj) (hfl_m : Measurable fl) :
    (∫ g : ∀ i, Gj i, fj (g j) * fl (g l) ∂(Measure.pi μj)) =
      (∫ x : Gj j, fj x ∂(μj j)) * (∫ y : Gj l, fl y ∂(μj l)) := by
  let evalPair : (∀ i, Gj i) → Gj j × Gj l := fun g => (g j, g l)
  have hmp : MeasurePreserving evalPair (Measure.pi μj) ((μj j).prod (μj l)) := by
    have hmeas : Measurable evalPair := (measurable_pi_apply j).prodMk (measurable_pi_apply l)
    refine ⟨hmeas, ?_⟩
    symm
    refine Measure.prod_eq ?_
    intro s t hs ht
    rw [Measure.map_apply hmeas (hs.prod ht)]
    classical
    let S : ∀ i : Fin k, Set (Gj i) := fun i =>
      if hj : i = j then hj ▸ s else if hl : i = l then hl ▸ t else Set.univ
    have hpre : evalPair ⁻¹' (s ×ˢ t) = Set.univ.pi S := by
      ext g
      simp only [Set.mem_preimage, Set.mem_prod, evalPair, Set.mem_pi, Set.mem_univ,
        true_implies]
      constructor
      · rintro ⟨hg1, hg2⟩ i
        dsimp only [S]
        split_ifs with h1 h2
        · subst h1; exact hg1
        · subst h2; exact hg2
        · trivial
      · intro h
        have h1 := h j
        have h2 := h l
        dsimp only [S] at h1 h2
        simp only [↓reduceDIte] at h1
        simp only [hjl.symm, ↓reduceDIte] at h2
        exact ⟨h1, h2⟩
    rw [hpre, Measure.pi_pi]
    have hprod : (∏ i : Fin k, μj i (S i)) = μj j s * μj l t := by
      have hterm : ∀ i : Fin k, μj i (S i) =
          if i = j then μj j s else if i = l then μj l t else 1 := by
        intro i
        dsimp only [S]
        split_ifs with h1 h2
        · subst h1; rfl
        · subst h2; rfl
        · exact measure_univ
      simp_rw [hterm]
      rw [Finset.prod_eq_mul j l hjl]
      · simp [hjl.symm]
      · rintro i _ ⟨hij, hil⟩; simp [hij, hil]
      · intro h; exact absurd (Finset.mem_univ j) h
      · intro h; exact absurd (Finset.mem_univ l) h
    exact hprod
  have hcomp :
      (∫ g : ∀ i, Gj i, fj (g j) * fl (g l) ∂(Measure.pi μj)) =
        ∫ p : Gj j × Gj l, fj p.1 * fl p.2 ∂((μj j).prod (μj l)) := by
    have hmi := integral_map (μ := Measure.pi μj) hmp.measurable.aemeasurable
      (f := fun p : Gj j × Gj l => fj p.1 * fl p.2)
      ((hfj_m.comp measurable_fst).mul (hfl_m.comp measurable_snd)).aestronglyMeasurable
    rw [hmp.map_eq] at hmi
    exact hmi.symm
  rw [hcomp, integral_prod_mul]

/-- **Unconditional Proposition 1 (Product Compact Group Decomposition, Eqs. 22–23, 35–38, `c003`)**:
Let `G = ∏_{j=1}^k G_j` be a product of compact topological groups with product Haar probability
measure `μ_G = ⨂_j μ_{G_j}`, acting via commuting continuous unitary representations `π_j`.
If `O = ∑_j O_j` where each `O_j` commutes with `π_l(g_l)` for all `l ≠ j`, then:
1. Pointwise loss splitting: `ℓ_g(ρ, O) = ∑_j ℓ_{g_j}(ρ, O_j)` (Eq. 22 / Eq. 37);
2. Mean splitting: `E_{μ_G}[ℓ(ρ, O)] = ∑_j E_{μ_{G_j}}[ℓ_j(ρ, O_j)]` (Eq. 23a / Eq. 35a);
3. Variance splitting: `Var_{μ_G}[ℓ(ρ, O)] = ∑_j Var_{μ_{G_j}}[ℓ_j(ρ, O_j)]` (Eq. 23b / Eq. 35b). -/
theorem proposition1_product_group_haar_mean_and_var {k : ℕ} {Gj : Fin k → Type*}
    [∀ j, Group (Gj j)] [∀ j, TopologicalSpace (Gj j)] [∀ j, IsTopologicalGroup (Gj j)]
    [∀ j, CompactSpace (Gj j)] [∀ j, T2Space (Gj j)]
    [∀ j, MeasurableSpace (Gj j)] [∀ j, BorelSpace (Gj j)]
    (πj : ∀ j, Gj j →* Matrix.unitaryGroup A ℂ) (hπj : ∀ j, Continuous (πj j))
    (hcomm : ∀ (i j : Fin k), i ≠ j → ∀ (a : Gj i) (b : Gj j),
      (πj i a : Matrix A A ℂ) * (πj j b : Matrix A A ℂ) =
        (πj j b : Matrix A A ℂ) * (πj i a : Matrix A A ℂ))
    (ρ : Matrix A A ℂ) (Oj : Fin k → Matrix A A ℂ)
    (hOj_comm : ∀ (j l : Fin k), l ≠ j → ∀ (b : Gj l),
      (πj l b : Matrix A A ℂ) * Oj j = Oj j * (πj l b : Matrix A A ℂ)) :
    let π := prodFactorRep πj hcomm
    let μG : Measure (∀ j, Gj j) := Measure.pi (fun j => compactHaar (Gj j))
    let O : Matrix A A ℂ := ∑ j : Fin k, Oj j
    (∀ g : ∀ j, Gj j,
      vqaLoss ρ O (π g : Matrix A A ℂ) = ∑ j : Fin k, vqaLoss ρ (Oj j) (πj j (g j) : Matrix A A ℂ)) ∧
    measureLossMean π μG ρ O = ∑ j : Fin k, measureLossMean (πj j) (compactHaar (Gj j)) ρ (Oj j) ∧
    measureLossVar π μG ρ O = ∑ j : Fin k, measureLossVar (πj j) (compactHaar (Gj j)) ρ (Oj j) := by
  intro π μG O
  have hsingle : ∀ (j : Fin k) (g : ∀ i, Gj i),
      (π g : Matrix A A ℂ)ᴴ * Oj j * (π g : Matrix A A ℂ) =
        (πj j (g j) : Matrix A A ℂ)ᴴ * Oj j * (πj j (g j) : Matrix A A ℂ) := by
    intro j g
    have hfactor : ∀ (m : ℕ) (U : Fin m → Matrix.unitaryGroup A ℂ) (j₀ : Fin m) (M : Matrix A A ℂ),
        (∀ i : Fin m, i ≠ j₀ → (U i : Matrix A A ℂ) * M = M * (U i : Matrix A A ℂ)) →
        (∀ i l : Fin m, i ≠ l → (U i : Matrix A A ℂ) * (U l : Matrix A A ℂ) =
          (U l : Matrix A A ℂ) * (U i : Matrix A A ℂ)) →
        (finMatProd (fun i => (U i : Matrix A A ℂ)))ᴴ * M *
          finMatProd (fun i => (U i : Matrix A A ℂ)) =
          (U j₀ : Matrix A A ℂ)ᴴ * M * (U j₀ : Matrix A A ℂ) := by
      intro m
      induction m with
      | zero => intro _ j₀; exact Fin.elim0 j₀
      | succ m ih =>
          intro U j₀ M hM hUcomm
          have hsplit : finMatProd (fun i : Fin (m + 1) => (U i : Matrix A A ℂ)) =
              (U 0 : Matrix A A ℂ) * finMatProd (fun i : Fin m => (U i.succ : Matrix A A ℂ)) := by
            unfold finMatProd; rw [List.ofFn_succ, List.prod_cons]
          rw [hsplit, Matrix.conjTranspose_mul]
          set R : Matrix A A ℂ := finMatProd (fun i : Fin m => (U i.succ : Matrix A A ℂ))
          have hR_unit : R ∈ Matrix.unitaryGroup A ℂ :=
            finMatProd_mem_unitaryGroup (fun i => U i.succ)
          have hU0_inv : (U 0 : Matrix A A ℂ)ᴴ * (U 0 : Matrix A A ℂ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U 0).2
          have hR_inv : Rᴴ * R = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hR_unit
          cases j₀ using Fin.cases with
          | zero =>
            have hlist_comm : ∀ (X : Matrix A A ℂ) (l : List (Matrix A A ℂ)),
                (∀ Y ∈ l, Y * X = X * Y) → l.prod * X = X * l.prod := by
              intro X l
              induction l with
              | nil => intro _; simp
              | cons Y tl ihl =>
                  intro hY
                  rw [List.prod_cons, Matrix.mul_assoc,
                    ihl (fun Z hZ => hY Z (List.mem_cons_of_mem _ hZ)),
                    ← Matrix.mul_assoc, hY Y List.mem_cons_self, Matrix.mul_assoc]
            have hR_M : R * M = M * R := by
              refine hlist_comm M _ fun Y hY => ?_
              rw [List.mem_ofFn] at hY
              rcases hY with ⟨i, rfl⟩
              exact hM i.succ (Fin.succ_ne_zero i)
            have hR_U0 : R * (U 0 : Matrix A A ℂ) = (U 0 : Matrix A A ℂ) * R := by
              refine hlist_comm (U 0 : Matrix A A ℂ) _ fun Y hY => ?_
              rw [List.mem_ofFn] at hY
              rcases hY with ⟨i, rfl⟩
              exact hUcomm i.succ 0 (Fin.succ_ne_zero i)
            have hR_U0h : R * (U 0 : Matrix A A ℂ)ᴴ = (U 0 : Matrix A A ℂ)ᴴ * R := by
              have h0 : (U 0 : Matrix A A ℂ) * (U 0 : Matrix A A ℂ)ᴴ = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U 0).2
              calc R * (U 0 : Matrix A A ℂ)ᴴ
                  = (U 0 : Matrix A A ℂ)ᴴ * (U 0 : Matrix A A ℂ) * R * (U 0 : Matrix A A ℂ)ᴴ := by
                      rw [hU0_inv, Matrix.one_mul]
                _ = (U 0 : Matrix A A ℂ)ᴴ * (R * (U 0 : Matrix A A ℂ)) * (U 0 : Matrix A A ℂ)ᴴ := by
                      rw [Matrix.mul_assoc (U 0 : Matrix A A ℂ)ᴴ, ← hR_U0]
                _ = (U 0 : Matrix A A ℂ)ᴴ * R * ((U 0 : Matrix A A ℂ) * (U 0 : Matrix A A ℂ)ᴴ) := by
                      simp [Matrix.mul_assoc]
                _ = (U 0 : Matrix A A ℂ)ᴴ * R := by rw [h0, Matrix.mul_one]
            have hR_conj : ((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)) * R =
                R * ((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)) := by
              calc ((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)) * R
                  = (U 0 : Matrix A A ℂ)ᴴ * M * ((U 0 : Matrix A A ℂ) * R) := by simp [Matrix.mul_assoc]
                _ = (U 0 : Matrix A A ℂ)ᴴ * (M * R) * (U 0 : Matrix A A ℂ) := by
                      rw [← hR_U0]; simp [Matrix.mul_assoc]
                _ = ((U 0 : Matrix A A ℂ)ᴴ * R) * M * (U 0 : Matrix A A ℂ) := by
                      rw [← hR_M]; simp [Matrix.mul_assoc]
                _ = R * ((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)) := by
                      rw [← hR_U0h]; simp [Matrix.mul_assoc]
            calc Rᴴ * (U 0 : Matrix A A ℂ)ᴴ * M * ((U 0 : Matrix A A ℂ) * R)
                = Rᴴ * (((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)) * R) := by
                    simp [Matrix.mul_assoc]
              _ = Rᴴ * (R * ((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ))) := by
                    rw [hR_conj]
              _ = (Rᴴ * R) * ((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)) := by
                    simp [Matrix.mul_assoc]
              _ = (U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ) := by rw [hR_inv, Matrix.one_mul]
          | succ i₀ =>
            have hU0M : (U 0 : Matrix A A ℂ) * M = M * (U 0 : Matrix A A ℂ) :=
              hM 0 (Fin.succ_ne_zero i₀).symm
            have hU0hM : (U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ) = M := by
              calc (U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)
                  = (U 0 : Matrix A A ℂ)ᴴ * (M * (U 0 : Matrix A A ℂ)) := by simp [Matrix.mul_assoc]
                _ = (U 0 : Matrix A A ℂ)ᴴ * ((U 0 : Matrix A A ℂ) * M) := by rw [← hU0M]
                _ = ((U 0 : Matrix A A ℂ)ᴴ * (U 0 : Matrix A A ℂ)) * M := by simp [Matrix.mul_assoc]
                _ = M := by rw [hU0_inv, Matrix.one_mul]
            calc Rᴴ * (U 0 : Matrix A A ℂ)ᴴ * M * ((U 0 : Matrix A A ℂ) * R)
                = Rᴴ * ((U 0 : Matrix A A ℂ)ᴴ * M * (U 0 : Matrix A A ℂ)) * R := by
                    simp [Matrix.mul_assoc]
              _ = Rᴴ * M * R := by rw [hU0hM]
              _ = (U i₀.succ : Matrix A A ℂ)ᴴ * M * (U i₀.succ : Matrix A A ℂ) :=
                    ih (fun i => U i.succ) i₀ M
                      (fun i hi => hM i.succ (fun h => hi (Fin.succ_injective _ h)))
                      (fun i l hil => hUcomm i.succ l.succ (fun h => hil (Fin.succ_injective _ h)))
    exact hfactor k (fun i => πj i (g i)) j (Oj j)
      (fun i hij => hOj_comm j i hij (g i))
      (fun i l hil => hcomm i l hil (g i) (g l))
  have hsplit : ∀ g : ∀ j, Gj j,
      vqaLoss ρ O (π g : Matrix A A ℂ) =
        ∑ j : Fin k, vqaLoss ρ (Oj j) (πj j (g j) : Matrix A A ℂ) := by
    intro g
    unfold vqaLoss
    dsimp only [O]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcyc : ∀ U : Matrix A A ℂ, (U * ρ * Uᴴ * Oj j).trace = (ρ * (Uᴴ * Oj j * U)).trace := by
      intro U
      calc (U * ρ * Uᴴ * Oj j).trace
          = (U * (ρ * Uᴴ * Oj j)).trace := by simp [Matrix.mul_assoc]
        _ = ((ρ * Uᴴ * Oj j) * U).trace := Matrix.trace_mul_comm _ _
        _ = (ρ * (Uᴴ * Oj j * U)).trace := by simp [Matrix.mul_assoc]
    rw [hcyc, hcyc, hsingle j g]
  have hcont_j : ∀ j : Fin k, Continuous (fun x : Gj j => vqaLoss ρ (Oj j) (πj j x : Matrix A A ℂ)) :=
    fun j => continuous_vqaLoss (πj j) (hπj j) ρ (Oj j)
  have hint_coord : ∀ j : Fin k,
      Integrable (fun g : ∀ i, Gj i => vqaLoss ρ (Oj j) (πj j (g j) : Matrix A A ℂ)) μG :=
    fun j => integrable_pi_eval_of_continuous (fun i => compactHaar (Gj i)) j _ (hcont_j j)
  have hmean : measureLossMean π μG ρ O =
      ∑ j : Fin k, measureLossMean (πj j) (compactHaar (Gj j)) ρ (Oj j) := by
    unfold measureLossMean
    simp_rw [hsplit]
    rw [integral_finsetSum _ fun j _ => hint_coord j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_pi_eval (fun i => compactHaar (Gj i)) j
      (fun x => vqaLoss ρ (Oj j) (πj j x : Matrix A A ℂ)) (hcont_j j).measurable
  have hvar : measureLossVar π μG ρ O =
      ∑ j : Fin k, measureLossVar (πj j) (compactHaar (Gj j)) ρ (Oj j) := by
    let μj := fun i => compactHaar (Gj i)
    let mj : Fin k → ℝ := fun j => measureLossMean (πj j) (μj j) ρ (Oj j)
    let cj : ∀ j : Fin k, Gj j → ℝ := fun j x =>
      vqaLoss ρ (Oj j) (πj j x : Matrix A A ℂ) - mj j
    have hcj_cont : ∀ j, Continuous (cj j) := fun j => (hcont_j j).sub continuous_const
    have hcj_mean0 : ∀ j, (∫ x : Gj j, cj j x ∂(μj j)) = 0 := by
      intro j
      dsimp only [cj, mj, measureLossMean]
      rw [integral_sub (integrable_vqaLoss (πj j) (hπj j) (μj j) ρ (Oj j)) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    unfold measureLossVar
    rw [hmean]
    change (∫ g : ∀ i, Gj i, (vqaLoss ρ O (π g : Matrix A A ℂ) - ∑ j : Fin k, mj j) ^ 2 ∂μG) = _
    have hsub : ∀ g : ∀ i, Gj i,
        (vqaLoss ρ O (π g : Matrix A A ℂ) - ∑ j : Fin k, mj j) ^ 2 =
          ∑ j : Fin k, ∑ l : Fin k, cj j (g j) * cj l (g l) := by
      intro g
      rw [hsplit g, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    simp_rw [hsub]
    have hint_pair : ∀ j l : Fin k,
        Integrable (fun g : ∀ i, Gj i => cj j (g j) * cj l (g l)) μG := by
      intro j l
      obtain ⟨Cj, hCj⟩ := isCompact_univ.exists_bound_of_continuousOn (hcj_cont j).continuousOn
      obtain ⟨Cl, hCl⟩ := isCompact_univ.exists_bound_of_continuousOn (hcj_cont l).continuousOn
      have hmeas : Measurable (fun g : ∀ i, Gj i => cj j (g j) * cj l (g l)) :=
        ((hcj_cont j).measurable.comp (measurable_pi_apply j)).mul
          ((hcj_cont l).measurable.comp (measurable_pi_apply l))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (|Cj| * |Cl|)
        (Filter.Eventually.of_forall fun g => ?_)
      rw [norm_mul]
      have h1 : ‖cj j (g j)‖ ≤ |Cj| := (hCj (g j) (Set.mem_univ _)).trans (le_abs_self Cj)
      have h2 : ‖cj l (g l)‖ ≤ |Cl| := (hCl (g l) (Set.mem_univ _)).trans (le_abs_self Cl)
      exact mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint_pair j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => hint_pair j l, Finset.sum_eq_single j]
    · have hsq := integral_pi_eval μj j (fun x => cj j x * cj j x)
        ((hcj_cont j).mul (hcj_cont j)).measurable
      simpa [sq, cj, mj] using hsq
    · intro l _ hlj
      rw [integral_pi_eval_mul μj (Ne.symm hlj) (cj j) (cj l)
        (hcj_cont j).measurable (hcj_cont l).measurable,
        hcj_mean0 j, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact ⟨hsplit, hmean, hvar⟩

/-- **Unconditional Theorem 1 (Single Compact Group, Reductive DLA, Eqs. 8–10 & 39–40, `c003`)**:
Let `G` be a compact topological group with continuous unitary representation `π : G →* U(A)`.
Suppose `O = O_center + ∑ j : Fin m, O_j` where `O_center ∈ hermSpan B_center ⊆ comm(G)` lies in
the abelian center `i g_k` and each `O_j ∈ hermSpan (B_j j)` lies in a pairwise non-isomorphic,
nontrivial (`V_j ∩ comm(G) = {0}`), `ℝ`-irreducible `Ad_G`-invariant Hermitian subspace `i g_j` of
dimension `d_j ≥ 1`. Then unconditionally for every Hermitian `ρ`:
1. Exact center-only mean: `E_{μ_G}[ℓ_g(ρ, O)] = Re Tr(ρ_{g_k} O_{g_k})` (Eq. 8 / Eq. 39);
2. Exact additive simple-ideal variance: `Var_{μ_G}[ℓ_g(ρ, O)] = ∑_j P_{g_j}(ρ) P_{g_j}(O_j) / dim(g_j)`
   (Eq. 9 / Eq. 40). -/
theorem theorem1_unconditional_haar_reductive_dla {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    {dc m : ℕ} (Bc : Fin dc → Matrix A A ℂ)
    (hBch : ∀ r, (Bc r).IsHermitian)
    (hBcorth : ∀ r s, hsInner (Bc r) (Bc s) = if r = s then 1 else 0)
    (Ocenter : Matrix A A ℂ) (hOcenter_mem : Ocenter ∈ hermSpan Bc)
    (hOcenter_comm : ∀ g : G, Ocenter * (π g : Matrix A A ℂ) = (π g : Matrix A A ℂ) * Ocenter)
    (dj : Fin m → ℕ) (hdj : ∀ j, 0 < dj j)
    (Bj : ∀ j, Fin (dj j) → Matrix A A ℂ)
    (hBjh : ∀ j r, (Bj j r).IsHermitian)
    (hBjorth : ∀ j r s, hsInner (Bj j r) (Bj j s) = if r = s then 1 else 0)
    (hVjinv : ∀ j g X, X ∈ hermSpan (Bj j) → adConj (π g : Matrix A A ℂ) X ∈ hermSpan (Bj j))
    (hVjtriv : ∀ j X, X ∈ hermSpan (Bj j) → X ∈ repCommutant π → X = 0)
    (hVjirr : ∀ j (W : Submodule ℝ (Matrix A A ℂ)), W ≤ hermSpan (Bj j) →
      (∀ g X, X ∈ W → adConj (π g : Matrix A A ℂ) X ∈ W) → W = ⊥ ∨ W = hermSpan (Bj j))
    (hnoniso : ∀ j l : Fin m, j ≠ l →
      ¬ ∃ φ : EuclideanSpace ℝ (Fin (dj l)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (dj j)),
        ∀ g v, φ (inducedCoordAction π (Bj l) g v) = inducedCoordAction π (Bj j) g (φ v))
    (Oj : Fin m → Matrix A A ℂ) (hOj : ∀ j, Oj j ∈ hermSpan (Bj j))
    (ρ : Matrix A A ℂ) (hρ : ρ.IsHermitian) :
    let O : Matrix A A ℂ := Ocenter + ∑ j : Fin m, Oj j
    measureLossMean π (compactHaar G) ρ O = (gProj Bc ρ * gProj Bc Ocenter).trace.re ∧
    measureLossVar π (compactHaar G) ρ O =
      ∑ j : Fin m, gPurity (Bj j) ρ * gPurity (Bj j) (Oj j) / (dj j : ℝ) := by
  intro O
  have hOcenter_h : Ocenter.IsHermitian := isHermitian_of_mem_hermSpan Bc hBch hBcorth hOcenter_mem
  have hcenter_const : ∀ g : G,
      vqaLoss ρ Ocenter (π g : Matrix A A ℂ) = (gProj Bc ρ * gProj Bc Ocenter).trace.re := by
    intro g
    rw [(lemma1_haar_commuting_loss_flat π (compactHaar G) ρ Ocenter (Or.inr hOcenter_comm)).1 g]
    have hOc_proj : gProj Bc Ocenter = Ocenter :=
      gProj_eq_self_of_mem_hermSpan Bc hBcorth hOcenter_mem
    rw [hOc_proj]
    have h1 : (ρ * Ocenter).trace.re = (hsInner Ocenter ρ).re := by
      unfold hsInner; rw [hOcenter_h.eq, Matrix.trace_mul_comm]
    have h2 : (gProj Bc ρ * Ocenter).trace.re = (hsInner Ocenter (gProj Bc ρ)).re := by
      unfold hsInner; rw [hOcenter_h.eq, Matrix.trace_mul_comm]
    rw [h1, h2, hsInner_re_eq_inner_matrixToBasis Bc hBcorth hOcenter_mem ρ,
      hsInner_re_eq_inner_matrixToBasis Bc hBcorth hOcenter_mem (gProj Bc ρ)]
    congr 1
    rw [← basisToMatrix_matrixToBasis_eq_gProj Bc ρ, matrixToBasis_basisToMatrix Bc hBcorth]
  have hmean_j : ∀ j : Fin m, measureLossMean π (compactHaar G) ρ (Oj j) = 0 := by
    intro j
    rw [measureLossMean_eq_trace_momentOp π hπ (compactHaar G) ρ (Oj j)]
    have h1 : (haarMomentOp π ρ * Oj j).trace = hsInner (haarMomentOp π ρ) (Oj j) := by
      unfold hsInner haarMomentOp
      rw [(momentOp_isHermitian π (compactHaar G) hρ).eq]
    change (haarMomentOp π ρ * Oj j).trace.re = 0
    rw [h1, (lemma2_haarMomentOp_orthogonal_projection π hπ).1 ρ (Oj j),
      lemma2_haarMomentOp_eq_zero_of_trivial_invariants π hπ (hermSpan (Bj j))
        (hVjinv j) (hVjtriv j) (hOj j)]
    simp [hsInner]
  have hloss_split : ∀ g : G,
      vqaLoss ρ O (π g : Matrix A A ℂ) =
        (gProj Bc ρ * gProj Bc Ocenter).trace.re +
          ∑ j : Fin m, vqaLoss ρ (Oj j) (π g : Matrix A A ℂ) := by
    intro g
    unfold vqaLoss
    dsimp only [O]
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_sum, Matrix.trace_sum,
      Complex.re_sum]
    have hc := hcenter_const g
    unfold vqaLoss at hc
    rw [hc]
  have hE : measureLossMean π (compactHaar G) ρ O = (gProj Bc ρ * gProj Bc Ocenter).trace.re := by
    unfold measureLossMean
    simp_rw [hloss_split]
    rw [integral_add (integrable_const _)
      (integrable_finsetSum _ fun j _ => integrable_vqaLoss π hπ (compactHaar G) ρ (Oj j)),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun j _ => integrable_vqaLoss π hπ (compactHaar G) ρ (Oj j)]
    have hsum0 : (∑ j : Fin m, ∫ g : G, vqaLoss ρ (Oj j) (π g : Matrix A A ℂ) ∂(compactHaar G)) = 0 :=
      Finset.sum_eq_zero fun j _ => hmean_j j
    rw [hsum0, add_zero]
  refine ⟨hE, ?_⟩
  unfold measureLossVar
  rw [hE]
  have hsub : ∀ g : G,
      (vqaLoss ρ O (π g : Matrix A A ℂ) - (gProj Bc ρ * gProj Bc Ocenter).trace.re) ^ 2 =
        ∑ j : Fin m, ∑ l : Fin m,
          vqaLoss ρ (Oj j) (π g : Matrix A A ℂ) * vqaLoss ρ (Oj l) (π g : Matrix A A ℂ) := by
    intro g
    rw [hloss_split g, add_sub_cancel_left, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  simp_rw [hsub]
  have hint_pair : ∀ j l : Fin m,
      Integrable (fun g : G =>
        vqaLoss ρ (Oj j) (π g : Matrix A A ℂ) * vqaLoss ρ (Oj l) (π g : Matrix A A ℂ))
        (compactHaar G) := fun j l =>
    ((continuous_vqaLoss π hπ ρ (Oj j)).mul (continuous_vqaLoss π hπ ρ (Oj l))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint_pair j l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hint_pair j l, Finset.sum_eq_single j]
  · have h2 := (lemma3_haar_second_moment_casimir_projection π hπ (hdj j) (Bj j)
      (hBjh j) (hBjorth j) (hVjinv j) (hVjirr j) (hOj j)).1 ρ hρ
    simpa [sq] using h2
  · intro l _ hlj
    exact schur_noniso_ideals_cross_moment_zero π hπ (Bj j) (Bj l) (hBjh j) (hBjh l)
      (hBjorth j) (hBjorth l) (hVjinv j) (hVjinv l) (hVjirr j) (hVjirr l)
      (hnoniso j l (Ne.symm hlj)) (hOj j) (hOj l) ρ
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Unconditional Theorem 1 (Symmetric `ρ ∈ i g` Case, Eqs. 8–10 & 39–40, `c003`)**:
By inversion invariance of `compactHaar G` and cyclicity of trace (`vqaLoss ρ O U = vqaLoss O ρ Uᴴ`),
the exact same mean and variance formulas hold when `ρ ∈ i g` and `O` is an arbitrary Hermitian observable. -/
theorem theorem1_unconditional_haar_reductive_dla_rho_in_ig {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    {dc m : ℕ} (Bc : Fin dc → Matrix A A ℂ)
    (hBch : ∀ r, (Bc r).IsHermitian)
    (hBcorth : ∀ r s, hsInner (Bc r) (Bc s) = if r = s then 1 else 0)
    (ρcenter : Matrix A A ℂ) (hρcenter_mem : ρcenter ∈ hermSpan Bc)
    (hρcenter_comm : ∀ g : G, ρcenter * (π g : Matrix A A ℂ) = (π g : Matrix A A ℂ) * ρcenter)
    (dj : Fin m → ℕ) (hdj : ∀ j, 0 < dj j)
    (Bj : ∀ j, Fin (dj j) → Matrix A A ℂ)
    (hBjh : ∀ j r, (Bj j r).IsHermitian)
    (hBjorth : ∀ j r s, hsInner (Bj j r) (Bj j s) = if r = s then 1 else 0)
    (hVjinv : ∀ j g X, X ∈ hermSpan (Bj j) → adConj (π g : Matrix A A ℂ) X ∈ hermSpan (Bj j))
    (hVjtriv : ∀ j X, X ∈ hermSpan (Bj j) → X ∈ repCommutant π → X = 0)
    (hVjirr : ∀ j (W : Submodule ℝ (Matrix A A ℂ)), W ≤ hermSpan (Bj j) →
      (∀ g X, X ∈ W → adConj (π g : Matrix A A ℂ) X ∈ W) → W = ⊥ ∨ W = hermSpan (Bj j))
    (hnoniso : ∀ j l : Fin m, j ≠ l →
      ¬ ∃ φ : EuclideanSpace ℝ (Fin (dj l)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (dj j)),
        ∀ g v, φ (inducedCoordAction π (Bj l) g v) = inducedCoordAction π (Bj j) g (φ v))
    (ρj : Fin m → Matrix A A ℂ) (hρj : ∀ j, ρj j ∈ hermSpan (Bj j))
    (O : Matrix A A ℂ) (hO : O.IsHermitian) :
    let ρ : Matrix A A ℂ := ρcenter + ∑ j : Fin m, ρj j
    measureLossMean π (compactHaar G) ρ O = (gProj Bc ρcenter * gProj Bc O).trace.re ∧
    measureLossVar π (compactHaar G) ρ O =
      ∑ j : Fin m, gPurity (Bj j) (ρj j) * gPurity (Bj j) O / (dj j : ℝ) := by
  intro ρ
  have hswap : ∀ g : G, vqaLoss ρ O (π g : Matrix A A ℂ) = vqaLoss O ρ (π g⁻¹ : Matrix A A ℂ) := by
    intro g
    unfold vqaLoss
    have hinv_eq : (π g⁻¹ : Matrix A A ℂ) = (π g : Matrix A A ℂ)ᴴ := by
      have hm := map_inv π g
      have hcoe : (π g⁻¹ : Matrix A A ℂ) = ((π g)⁻¹ : Matrix.unitaryGroup A ℂ) := by rw [hm]
      rw [hcoe]; rfl
    rw [hinv_eq, Matrix.conjTranspose_conjTranspose]
    have htr : ((π g : Matrix A A ℂ) * ρ * (π g : Matrix A A ℂ)ᴴ * O).trace =
        ((π g : Matrix A A ℂ)ᴴ * O * (π g : Matrix A A ℂ) * ρ).trace := by
      calc ((π g : Matrix A A ℂ) * ρ * (π g : Matrix A A ℂ)ᴴ * O).trace
          = (((π g : Matrix A A ℂ) * ρ) * ((π g : Matrix A A ℂ)ᴴ * O)).trace := by simp [Matrix.mul_assoc]
        _ = (((π g : Matrix A A ℂ)ᴴ * O) * ((π g : Matrix A A ℂ) * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((π g : Matrix A A ℂ)ᴴ * O * (π g : Matrix A A ℂ) * ρ).trace := by simp [Matrix.mul_assoc]
    rw [htr]
  have hmean_eq : measureLossMean π (compactHaar G) ρ O = measureLossMean π (compactHaar G) O ρ := by
    unfold measureLossMean
    simp_rw [hswap]
    exact integral_inv_eq_self (fun g : G => vqaLoss O ρ (π g : Matrix A A ℂ)) (compactHaar G)
  have hvar_eq : measureLossVar π (compactHaar G) ρ O = measureLossVar π (compactHaar G) O ρ := by
    unfold measureLossVar
    rw [hmean_eq]
    simp_rw [hswap]
    exact integral_inv_eq_self
      (fun g : G => (vqaLoss O ρ (π g : Matrix A A ℂ) - measureLossMean π (compactHaar G) O ρ) ^ 2)
      (compactHaar G)
  have hmain := theorem1_unconditional_haar_reductive_dla π hπ Bc hBch hBcorth
    ρcenter hρcenter_mem hρcenter_comm dj hdj Bj hBjh hBjorth hVjinv hVjtriv hVjirr
    hnoniso ρj hρj O hO
  rw [hmean_eq, hvar_eq]
  refine ⟨?_, ?_⟩
  · rw [hmain.1, Matrix.trace_mul_comm]
  · rw [hmain.2]
    refine Finset.sum_congr rfl fun j _ => by ring

end SchurAndCasimir

/-! ## Section 3: Canonical Concrete DLA Instantiations and Corollary 2 (`c001`, `c003`) -/

section CanonicalDLAs

open QatlibQuantumMachineLearning.Papers.ScramblerGrad

/-! ### Case 1: Full unitary group `U(d)` / `g = su(2^n)` (`dim = 4^n - 1`, Eq. 14) -/

/-- `compactHaar (Matrix.unitaryGroup N ℂ)` agrees with `ScramblerGrad.normalizedUnitaryHaar`. -/
theorem compactHaar_unitaryGroup_eq_normalizedUnitaryHaar
    (N : Type*) [Fintype N] [DecidableEq N]
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] :
    have : CompactSpace (Matrix.unitaryGroup N ℂ) :=
      isCompact_iff_compactSpace.mp (complex_unitary_isCompact (N := N))
    compactHaar (Matrix.unitaryGroup N ℂ) = normalizedUnitaryHaar (N := N) := by
  have : CompactSpace (Matrix.unitaryGroup N ℂ) :=
    isCompact_iff_compactSpace.mp (complex_unitary_isCompact (N := N))
  have : (normalizedUnitaryHaar (N := N)).IsHaarMeasure := by
    unfold normalizedUnitaryHaar; infer_instance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- **Unconditional `U(d)` / `su(d)` Haar Mean and Variance (Section IV.B(i), Eq. 14, `c003`)**:
For any `d = |N| > 1` and any Hermitian matrices `ρ, O : Matrix N N ℂ`:
1. Exact Haar mean: `E_{U(d)}[ℓ_U(ρ, O)] = (Tr ρ · Tr O) / d` (vanishing when `O ∈ i su(d)`
   i.e. `Tr O = 0`);
2. Exact Haar variance:
   `Var_{U(d)}[ℓ_U(ρ, O)] = (Δ(ρ) · Δ(O)) / (d² - 1)`
   `= (1 / (d² - 1)) · (Tr(O²) - (Tr O)² / d) · (Tr(ρ²) - (Tr ρ)² / d)`. -/
theorem theorem1_unitary_haar_exact_mean_and_var
    {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (hDim : 1 < Fintype.card N)
    {ρ O : Matrix N N ℂ} (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
    measureLossMean (MonoidHom.id (Matrix.unitaryGroup N ℂ)) (normalizedUnitaryHaar (N := N)) ρ O =
      ρ.trace.re * O.trace.re / (Fintype.card N : ℝ) ∧
    measureLossVar (MonoidHom.id (Matrix.unitaryGroup N ℂ)) (normalizedUnitaryHaar (N := N)) ρ O =
      tracelessHSNormSq ρ * tracelessHSNormSq O / ((Fintype.card N : ℝ) ^ 2 - 1) := by
  have : CompactSpace (Matrix.unitaryGroup N ℂ) :=
    isCompact_iff_compactSpace.mp (complex_unitary_isCompact (N := N))
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have h1st := normalized_haar_matches_first_moment (N := N)
  have hmom : momentOp (MonoidHom.id (Matrix.unitaryGroup N ℂ)) (normalizedUnitaryHaar (N := N)) ρ =
      (ρ.trace / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) := by
    ext i j
    simp only [momentOp, Matrix.of_apply, MonoidHom.id_apply, Matrix.smul_apply, smul_eq_mul]
    exact (h1st ρ i j).2
  have hmean :
      measureLossMean (MonoidHom.id (Matrix.unitaryGroup N ℂ)) (normalizedUnitaryHaar (N := N)) ρ O =
        ρ.trace.re * O.trace.re / (Fintype.card N : ℝ) := by
    rw [measureLossMean_eq_trace_momentOp (MonoidHom.id _) continuous_id _ ρ O, hmom,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hρR : ρ.trace = (ρ.trace.re : ℂ) := isHermitian_trace_eq_ofReal hρ
    have hOR : O.trace = (O.trace.re : ℂ) := isHermitian_trace_eq_ofReal hO
    conv_lhs => rw [hρR, hOR]
    have hreal :
        (((ρ.trace.re : ℂ) / (Fintype.card N : ℂ)) * (O.trace.re : ℂ)) =
          (((ρ.trace.re * O.trace.re / (Fintype.card N : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.ofReal_re]
  refine ⟨hmean, ?_⟩
  -- Center loss around its mean: vqaLoss ρ O U - mean = vqaLoss ρ (tracelessPart O) U
  have hshift : ∀ u : Matrix.unitaryGroup N ℂ,
      vqaLoss ρ O (u : Matrix N N ℂ) - ρ.trace.re * O.trace.re / (Fintype.card N : ℝ) =
        vqaLoss ρ (tracelessPart O) (u : Matrix N N ℂ) := by
    intro u
    unfold vqaLoss tracelessPart
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re]
    have htrU : ((u : Matrix N N ℂ) * ρ * (u : Matrix N N ℂ)ᴴ).trace = ρ.trace :=
      trace_adConj u.2 ρ
    rw [htrU]
    have hρR : ρ.trace = (ρ.trace.re : ℂ) := isHermitian_trace_eq_ofReal hρ
    have hOR : O.trace = (O.trace.re : ℂ) := isHermitian_trace_eq_ofReal hO
    conv_rhs => rw [hρR, hOR]
    have hreal :
        (((O.trace.re : ℂ) / (Fintype.card N : ℂ)) * (ρ.trace.re : ℂ)) =
          (((ρ.trace.re * O.trace.re / (Fintype.card N : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.ofReal_re]
  unfold measureLossVar
  rw [hmean]
  simp_rw [MonoidHom.id_apply, hshift]
  -- Evaluate second moment via ScramblerGrad.haar_traceless_cross_moment
  have hcross := haar_traceless_cross_moment hDim ρ ρ (tracelessPart O) (tracelessPart O)
    (tracelessPart_trace O)
  have hO0_herm : (tracelessPart O).IsHermitian := tracelessPart_isHermitian hO
  have hreal_sq : ∀ u : Matrix.unitaryGroup N ℂ,
      (((u : Matrix N N ℂ) * ρ * (u : Matrix N N ℂ)ᴴ * tracelessPart O).trace *
        ((u : Matrix N N ℂ) * ρ * (u : Matrix N N ℂ)ᴴ * tracelessPart O).trace) =
        (((vqaLoss ρ (tracelessPart O) (u : Matrix N N ℂ) ^ 2) : ℝ) : ℂ) := by
    intro u
    have hherm : ((u : Matrix N N ℂ) * ρ * (u : Matrix N N ℂ)ᴴ).IsHermitian :=
      adConj_isHermitian (u : Matrix N N ℂ) hρ
    have hst := trace_mul_hermitian_real hherm hO0_herm
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
    have hre : ((u : Matrix N N ℂ) * ρ * (u : Matrix N N ℂ)ᴴ * tracelessPart O).trace =
        ((vqaLoss ρ (tracelessPart O) (u : Matrix N N ℂ) : ℝ) : ℂ) := hst.symm
    rw [hre]
    push_cast
    ring
  simp_rw [hreal_sq] at hcross
  have hint : Integrable (fun u : Matrix.unitaryGroup N ℂ =>
      vqaLoss ρ (tracelessPart O) (u : Matrix N N ℂ) ^ 2) (normalizedUnitaryHaar (N := N)) :=
    ((continuous_vqaLoss (MonoidHom.id _) continuous_id ρ (tracelessPart O)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hof : (∫ u : Matrix.unitaryGroup N ℂ,
      ((vqaLoss ρ (tracelessPart O) (u : Matrix N N ℂ) ^ 2 : ℝ) : ℂ) ∂(normalizedUnitaryHaar (N := N))) =
      ((∫ u : Matrix.unitaryGroup N ℂ,
        vqaLoss ρ (tracelessPart O) (u : Matrix N N ℂ) ^ 2 ∂(normalizedUnitaryHaar (N := N)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint
  rw [hof] at hcross
  have hre_cross := congrArg Complex.re hcross
  simp only [Complex.ofReal_re] at hre_cross
  rw [hre_cross]
  -- Identify RHS real part with tracelessHSNormSq ρ * tracelessHSNormSq O / (d^2 - 1)
  have hρ2 : (ρ * ρ).trace = ((ρ * ρ).trace.re : ℂ) := by
    have h := trace_mul_hermitian_real hρ hρ
    rw [Complex.star_def, Complex.conj_eq_iff_re] at h; exact h.symm
  have hρ1 : ρ.trace = (ρ.trace.re : ℂ) := isHermitian_trace_eq_ofReal hρ
  have hO02 : (tracelessPart O * tracelessPart O).trace = ((tracelessHSNormSq O : ℝ) : ℂ) := by
    have h := trace_mul_hermitian_real hO0_herm hO0_herm
    rw [Complex.star_def, Complex.conj_eq_iff_re] at h
    unfold tracelessHSNormSq hsNormSq
    rw [hO0_herm.eq]
    exact h.symm
  have hnum : (ρ * ρ).trace - ρ.trace * ρ.trace / (Fintype.card N : ℂ) =
      ((tracelessHSNormSq ρ : ℝ) : ℂ) := by
    rw [tracelessHSNormSq_eq_trace_sub hρ]
    conv_lhs => rw [hρ2, hρ1]
    push_cast
    ring
  rw [hnum, hO02]
  have hreal_rhs :
      (((tracelessHSNormSq ρ : ℝ) : ℂ) / ((Fintype.card N : ℂ) ^ 2 - 1)) *
        ((tracelessHSNormSq O : ℝ) : ℂ) =
      (((tracelessHSNormSq ρ * tracelessHSNormSq O / ((Fintype.card N : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hreal_rhs, Complex.ofReal_re]

/-- **Eq. (14) Specialization for `g = su(2^n)` (`dim = 4^n - 1`, `c003`)**:
For `n ≥ 1` qubits (`d = 2^n`), a density matrix `ρ` (`Tr ρ = 1`) and Hermitian observable `O`:
1. `E_{U(2^n)}[ℓ] = Re Tr(O) / 2^n` (vanishing when `Tr O = 0`, i.e., `O ∈ i su(2^n)`);
2. `Var_{U(2^n)}[ℓ] = (1 / (4^n - 1)) · (Re Tr(O²) - (Re Tr O)² / 2^n) · (Re Tr(ρ²) - 1 / 2^n)`. -/
theorem theorem1_su_2n_exact_mean_and_var {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)]
    {ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hρ : ρ.IsHermitian) (hρ_tr : ρ.trace = 1) (hO : O.IsHermitian) :
    measureLossMean (MonoidHom.id _) (normalizedUnitaryHaar (N := Fin (2 ^ n))) ρ O =
      O.trace.re / (2 : ℝ) ^ n ∧
    measureLossVar (MonoidHom.id _) (normalizedUnitaryHaar (N := Fin (2 ^ n))) ρ O =
      (1 / ((4 : ℝ) ^ n - 1)) *
        ((O * O).trace.re - O.trace.re ^ 2 / (2 : ℝ) ^ n) *
        ((ρ * ρ).trace.re - 1 / (2 : ℝ) ^ n) := by
  have hDim : 1 < Fintype.card (Fin (2 ^ n)) := by
    rw [Fintype.card_fin]
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have : Nonempty (Fin (2 ^ n)) := Fintype.card_pos_iff.mp (by omega)
  have hmain := theorem1_unitary_haar_exact_mean_and_var hDim hρ hO
  have hcard : (Fintype.card (Fin (2 ^ n)) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fin]; push_cast; rfl
  have hρtrR : ρ.trace.re = 1 := by rw [hρ_tr]; simp
  refine ⟨?_, ?_⟩
  · rw [hmain.1, hcard, hρtrR, one_mul]
  · rw [hmain.2, tracelessHSNormSq_eq_trace_sub hρ, tracelessHSNormSq_eq_trace_sub hO,
      hcard, hρtrR]
    have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    ring

/-! ### Case 2: Single-qubit tensor product `g = su(2)^{⊕ n}` (Eq. 15) & Block-diagonal reductive DLA (Eq. 13) -/

/-- Embedded `U(d_j)` action on block `j` of a direct sum `Σ j : Fin k, Fin (dj j)`. -/
def blockUnitaryMat {k : ℕ} {dj : Fin k → ℕ} (j : Fin k)
    (U : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) :
    Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ :=
  Matrix.of fun p q =>
    if h : p.1 = j ∧ q.1 = j then U (h.1 ▸ p.2) (h.2 ▸ q.2)
    else if p = q then 1 else 0

/-- Embed a block matrix `M` on block `j` (zero on all other blocks). -/
def embedBlock {k : ℕ} {dj : Fin k → ℕ} (j : Fin k)
    (M : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) :
    Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ :=
  Matrix.of fun p q =>
    if h : p.1 = j ∧ q.1 = j then M (h.1 ▸ p.2) (h.2 ▸ q.2) else 0

/-- Restrict a full matrix `ρ` to its `j`-th diagonal block. -/
def restrictBlock {k : ℕ} {dj : Fin k → ℕ} (j : Fin k)
    (ρ : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) :
    Matrix (Fin (dj j)) (Fin (dj j)) ℂ :=
  Matrix.of fun a b => ρ ⟨j, a⟩ ⟨j, b⟩

theorem blockUnitaryMat_mul {k : ℕ} {dj : Fin k → ℕ} (j : Fin k)
    (U V : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) :
    blockUnitaryMat j (U * V) = blockUnitaryMat j U * blockUnitaryMat j V := by
  ext ⟨l₁, a₁⟩ ⟨l₂, a₂⟩
  simp only [blockUnitaryMat, Matrix.of_apply, Matrix.mul_apply]
  by_cases h1 : l₁ = j <;> by_cases h2 : l₂ = j
  · subst l₁; subst l₂
    simp only [and_self, ↓reduceDIte]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun c _ => ?_; simp
    · intro l _ hl
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : (⟨j, a₁⟩ : Σ l, Fin (dj l)) ≠ ⟨l, c⟩ := fun he => hl (congrArg Sigma.fst he).symm
      simp [hl, hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · simp only [h1, h2, and_false, ↓reduceDIte]
    have hne12 : (⟨l₁, a₁⟩ : Σ l, Fin (dj l)) ≠ ⟨l₂, a₂⟩ := fun he => h2 (h1 ▸ (congrArg Sigma.fst he).symm)
    rw [ite_eq_right hne12]
    symm
    refine Finset.sum_eq_zero fun ⟨l, c⟩ _ => ?_
    by_cases hl : l = j
    · subst hl
      have hne : (⟨l, c⟩ : Σ l', Fin (dj l')) ≠ ⟨l₂, a₂⟩ := fun he => h2 (congrArg Sigma.fst he).symm
      simp [hne]
    · have hne : (⟨l₁, a₁⟩ : Σ l', Fin (dj l')) ≠ ⟨l, c⟩ := fun he => hl (h1 ▸ (congrArg Sigma.fst he).symm)
      simp [hl, hne]
  · simp only [h1, h2, false_and, ↓reduceDIte]
    have hne12 : (⟨l₁, a₁⟩ : Σ l, Fin (dj l)) ≠ ⟨l₂, a₂⟩ := fun he => h1 (h2 ▸ congrArg Sigma.fst he)
    rw [ite_eq_right hne12]
    symm
    refine Finset.sum_eq_zero fun ⟨l, c⟩ _ => ?_
    by_cases hl : l = j
    · subst hl
      have hne : (⟨l₁, a₁⟩ : Σ l', Fin (dj l')) ≠ ⟨l, c⟩ := fun he => h1 (congrArg Sigma.fst he)
      simp [hne]
    · have hne : (⟨l, c⟩ : Σ l', Fin (dj l')) ≠ ⟨l₂, a₂⟩ := fun he => hl (h2 ▸ congrArg Sigma.fst he)
      simp [hl, hne]
  · simp only [h1, h2, and_self, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨l₁, a₁⟩]
    · simp [h1]
    · intro ⟨l, c⟩ _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem blockUnitaryMat_one {k : ℕ} {dj : Fin k → ℕ} (j : Fin k) :
    blockUnitaryMat j (1 : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) = 1 := by
  ext ⟨l₁, a₁⟩ ⟨l₂, a₂⟩
  simp only [blockUnitaryMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : l₁ = j <;> by_cases h2 : l₂ = j
  · subst h1; subst h2; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem blockUnitaryMat_conjTranspose {k : ℕ} {dj : Fin k → ℕ} (j : Fin k)
    (U : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) :
    (blockUnitaryMat j U)ᴴ = blockUnitaryMat j Uᴴ := by
  ext ⟨l₁, a₁⟩ ⟨l₂, a₂⟩
  simp only [Matrix.conjTranspose_apply, blockUnitaryMat, Matrix.of_apply]
  by_cases h1 : l₁ = j <;> by_cases h2 : l₂ = j
  · subst h1; subst h2; simp
  · have hne1 : (⟨l₁, a₁⟩ : Σ l, Fin (dj l)) ≠ ⟨l₂, a₂⟩ := fun h => h2 (h1 ▸ (congrArg Sigma.fst h).symm)
    have hne2 : (⟨l₂, a₂⟩ : Σ l, Fin (dj l)) ≠ ⟨l₁, a₁⟩ := hne1.symm
    simp [h1, h2, hne1, hne2]
  · have hne1 : (⟨l₁, a₁⟩ : Σ l, Fin (dj l)) ≠ ⟨l₂, a₂⟩ := fun h => h1 (h2 ▸ congrArg Sigma.fst h)
    have hne2 : (⟨l₂, a₂⟩ : Σ l, Fin (dj l)) ≠ ⟨l₁, a₁⟩ := hne1.symm
    simp [h1, h2, hne1, hne2]
  · by_cases heq : (⟨l₁, a₁⟩ : Σ l, Fin (dj l)) = ⟨l₂, a₂⟩
    · simp [h1, h2, heq]
    · simp [h1, h2, heq, Ne.symm heq]

/-- Unitary representation of `U(d_j)` acting on block `j` of `⨁_l ℂ^{d_l}`. -/
def blockRep {k : ℕ} {dj : Fin k → ℕ} (j : Fin k) :
    Matrix.unitaryGroup (Fin (dj j)) ℂ →* Matrix.unitaryGroup (Σ l : Fin k, Fin (dj l)) ℂ where
  toFun u := ⟨blockUnitaryMat j (u : Matrix (Fin (dj j)) (Fin (dj j)) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockUnitaryMat_conjTranspose,
      ← blockUnitaryMat_mul]
    have h1 : (u : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) * (u : Matrix (Fin (dj j)) (Fin (dj j)) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
    rw [h1, blockUnitaryMat_one]⟩
  map_one' := Subtype.ext (blockUnitaryMat_one j)
  map_mul' u v := Subtype.ext (blockUnitaryMat_mul j (u : Matrix (Fin (dj j)) (Fin (dj j)) ℂ)
    (v : Matrix (Fin (dj j)) (Fin (dj j)) ℂ))

theorem continuous_blockRep {k : ℕ} {dj : Fin k → ℕ} (j : Fin k) :
    Continuous (blockRep (dj := dj) j) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun p q => ?_
  have heq : (fun u : Matrix.unitaryGroup (Fin (dj j)) ℂ =>
      (blockRep (dj := dj) j u : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) p q) =
      fun u : Matrix.unitaryGroup (Fin (dj j)) ℂ => if h : p.1 = j ∧ q.1 = j then
        (u : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) (h.1 ▸ p.2) (h.2 ▸ q.2)
        else if p = q then 1 else 0 := rfl
  change Continuous (fun u : Matrix.unitaryGroup (Fin (dj j)) ℂ =>
      (blockRep (dj := dj) j u : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) p q)
  rw [heq]
  split_ifs with h
  · exact continuous_rep_entry (MonoidHom.id _) continuous_id (h.1 ▸ p.2) (h.2 ▸ q.2)
  · exact continuous_const
  · exact continuous_const

private theorem blockUnitaryMat_apply_ne_fst {k : ℕ} {dj : Fin k → ℕ} (j : Fin k)
    (U : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) (p q : Σ l : Fin k, Fin (dj l)) (h : p.1 ≠ q.1) :
    blockUnitaryMat j U p q = 0 := by
  unfold blockUnitaryMat
  simp only [Matrix.of_apply]
  have h1 : ¬ (p.1 = j ∧ q.1 = j) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
  have h2 : p ≠ q := fun he => h (congrArg Sigma.fst he)
  simp [h1, h2]

theorem blockRep_commute {k : ℕ} {dj : Fin k → ℕ} {i j : Fin k} (hij : i ≠ j)
    (u : Matrix.unitaryGroup (Fin (dj i)) ℂ) (v : Matrix.unitaryGroup (Fin (dj j)) ℂ) :
    (blockRep (dj := dj) i u : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) *
      (blockRep (dj := dj) j v : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) =
    (blockRep (dj := dj) j v : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) *
      (blockRep (dj := dj) i u : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) := by
  set U : Matrix (Fin (dj i)) (Fin (dj i)) ℂ := (u : Matrix (Fin (dj i)) (Fin (dj i)) ℂ)
  set V : Matrix (Fin (dj j)) (Fin (dj j)) ℂ := (v : Matrix (Fin (dj j)) (Fin (dj j)) ℂ)
  ext ⟨l₁, a₁⟩ ⟨l₂, a₂⟩
  change (blockUnitaryMat i U * blockUnitaryMat j V) ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ =
    (blockUnitaryMat j V * blockUnitaryMat i U) ⟨l₁, a₁⟩ ⟨l₂, a₂⟩
  simp only [Matrix.mul_apply]
  have hzero : ∀ (i₀ j₀ : Fin k) (U₀ : Matrix (Fin (dj i₀)) (Fin (dj i₀)) ℂ)
      (V₀ : Matrix (Fin (dj j₀)) (Fin (dj j₀)) ℂ),
      l₁ ≠ l₂ →
      (∑ x : Σ l : Fin k, Fin (dj l), blockUnitaryMat i₀ U₀ ⟨l₁, a₁⟩ x * blockUnitaryMat j₀ V₀ x ⟨l₂, a₂⟩) = 0 := by
    intro i₀ j₀ U₀ V₀ hne
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : l₁ = x.1
    · rw [blockUnitaryMat_apply_ne_fst j₀ V₀ x ⟨l₂, a₂⟩ (h1 ▸ hne), mul_zero]
    · rw [blockUnitaryMat_apply_ne_fst i₀ U₀ ⟨l₁, a₁⟩ x h1, zero_mul]
  by_cases hl : l₁ = l₂
  · subst hl
    have hdiag : ∀ (i₀ j₀ : Fin k) (U₀ : Matrix (Fin (dj i₀)) (Fin (dj i₀)) ℂ)
        (V₀ : Matrix (Fin (dj j₀)) (Fin (dj j₀)) ℂ),
        (∑ x : Σ l : Fin k, Fin (dj l), blockUnitaryMat i₀ U₀ ⟨l₁, a₁⟩ x * blockUnitaryMat j₀ V₀ x ⟨l₁, a₂⟩) =
        ∑ c : Fin (dj l₁),
          blockUnitaryMat i₀ U₀ ⟨l₁, a₁⟩ ⟨l₁, c⟩ * blockUnitaryMat j₀ V₀ ⟨l₁, c⟩ ⟨l₁, a₂⟩ := by
      intro i₀ j₀ U₀ V₀
      rw [Fintype.sum_sigma, Finset.sum_eq_single l₁]
      · intro l _ hne
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [blockUnitaryMat_apply_ne_fst i₀ U₀ ⟨l₁, a₁⟩ ⟨l, c⟩ (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ l₁) h
    rw [hdiag, hdiag]
    by_cases hli : l₁ = i
    · subst hli
      have hlj : l₁ ≠ j := hij
      have hL : (∑ c : Fin (dj l₁), blockUnitaryMat l₁ U ⟨l₁, a₁⟩ ⟨l₁, c⟩ *
          blockUnitaryMat j V ⟨l₁, c⟩ ⟨l₁, a₂⟩) = U a₁ a₂ := by
        rw [Finset.sum_eq_single a₂]
        · simp [blockUnitaryMat, hlj]
        · intro c _ hc; simp [blockUnitaryMat, hlj, hc]
        · intro h; exact absurd (Finset.mem_univ a₂) h
      have hR : (∑ c : Fin (dj l₁), blockUnitaryMat j V ⟨l₁, a₁⟩ ⟨l₁, c⟩ *
          blockUnitaryMat l₁ U ⟨l₁, c⟩ ⟨l₁, a₂⟩) = U a₁ a₂ := by
        rw [Finset.sum_eq_single a₁]
        · simp [blockUnitaryMat, hlj]
        · intro c _ hc; simp [blockUnitaryMat, hlj, Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ a₁) h
      rw [hL, hR]
    · by_cases hlj : l₁ = j
      · subst hlj
        have hL : (∑ c : Fin (dj l₁), blockUnitaryMat i U ⟨l₁, a₁⟩ ⟨l₁, c⟩ *
            blockUnitaryMat l₁ V ⟨l₁, c⟩ ⟨l₁, a₂⟩) = V a₁ a₂ := by
          rw [Finset.sum_eq_single a₁]
          · simp [blockUnitaryMat, hli]
          · intro c _ hc; simp [blockUnitaryMat, hli, Ne.symm hc]
          · intro h; exact absurd (Finset.mem_univ a₁) h
        have hR : (∑ c : Fin (dj l₁), blockUnitaryMat l₁ V ⟨l₁, a₁⟩ ⟨l₁, c⟩ *
            blockUnitaryMat i U ⟨l₁, c⟩ ⟨l₁, a₂⟩) = V a₁ a₂ := by
          rw [Finset.sum_eq_single a₂]
          · simp [blockUnitaryMat, hli]
          · intro c _ hc; simp [blockUnitaryMat, hli, hc]
          · intro h; exact absurd (Finset.mem_univ a₂) h
        rw [hL, hR]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp [blockUnitaryMat, hli, hlj]
  · rw [hzero i j _ _ hl, hzero j i _ _ hl]

private theorem blockRep_commute_embedBlock {k : ℕ} {dj : Fin k → ℕ} {j l : Fin k} (hlj : l ≠ j)
    (u : Matrix.unitaryGroup (Fin (dj l)) ℂ) (M : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) :
    (blockRep (dj := dj) l u : Matrix (Σ i : Fin k, Fin (dj i)) (Σ i : Fin k, Fin (dj i)) ℂ) *
      embedBlock j M =
    embedBlock j M *
      (blockRep (dj := dj) l u : Matrix (Σ i : Fin k, Fin (dj i)) (Σ i : Fin k, Fin (dj i)) ℂ) := by
  set U : Matrix (Fin (dj l)) (Fin (dj l)) ℂ := (u : Matrix (Fin (dj l)) (Fin (dj l)) ℂ)
  ext ⟨l₁, a₁⟩ ⟨l₂, a₂⟩
  change (blockUnitaryMat l U * embedBlock j M) ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ =
    (embedBlock j M * blockUnitaryMat l U) ⟨l₁, a₁⟩ ⟨l₂, a₂⟩
  simp only [Matrix.mul_apply]
  have hL : (∑ x : Σ i : Fin k, Fin (dj i), blockUnitaryMat l U ⟨l₁, a₁⟩ x *
      embedBlock j M x ⟨l₂, a₂⟩) = embedBlock j M ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ := by
    by_cases h1 : l₁ = j
    · subst h1
      rw [Finset.sum_eq_single ⟨l₁, a₁⟩]
      · simp [blockUnitaryMat, hlj.symm]
      · intro x _ hx
        by_cases hx1 : x.1 = l₁
        · rcases x with ⟨lx, ax⟩
          dsimp only at hx1; subst hx1
          simp [blockUnitaryMat, hlj.symm, hx.symm]
        · rw [blockUnitaryMat_apply_ne_fst l _ ⟨l₁, a₁⟩ x (Ne.symm hx1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : embedBlock j M ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ = 0 := by simp [embedBlock, h1]
      rw [h0]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx1 : x.1 = j
      · rw [blockUnitaryMat_apply_ne_fst l _ ⟨l₁, a₁⟩ x (hx1.symm ▸ h1), zero_mul]
      · simp [embedBlock, hx1]
  have hR : (∑ x : Σ i : Fin k, Fin (dj i), embedBlock j M ⟨l₁, a₁⟩ x *
      blockUnitaryMat l U x ⟨l₂, a₂⟩) = embedBlock j M ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ := by
    by_cases h2 : l₂ = j
    · subst h2
      rw [Finset.sum_eq_single ⟨l₂, a₂⟩]
      · simp [blockUnitaryMat, hlj.symm]
      · intro x _ hx
        by_cases hx1 : x.1 = l₂
        · rcases x with ⟨lx, ax⟩
          dsimp only at hx1; subst hx1
          simp [blockUnitaryMat, hlj.symm, hx]
        · rw [blockUnitaryMat_apply_ne_fst l _ x ⟨l₂, a₂⟩ hx1, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : embedBlock j M ⟨l₁, a₁⟩ ⟨l₂, a₂⟩ = 0 := by simp [embedBlock, h2]
      rw [h0]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx1 : x.1 = j
      · rw [blockUnitaryMat_apply_ne_fst l _ x ⟨l₂, a₂⟩ (fun h => h2 (h.symm.trans hx1)), mul_zero]
      · simp [embedBlock, hx1]
  rw [hL, hR]

private theorem vqaLoss_blockRep_embedBlock {k : ℕ} {dj : Fin k → ℕ} (j : Fin k)
    (ρ : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ)
    (M : Matrix (Fin (dj j)) (Fin (dj j)) ℂ)
    (u : Matrix.unitaryGroup (Fin (dj j)) ℂ) :
    vqaLoss ρ (embedBlock j M)
      (blockRep (dj := dj) j u : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) =
      vqaLoss (restrictBlock j ρ) M (u : Matrix (Fin (dj j)) (Fin (dj j)) ℂ) := by
  set U : Matrix (Fin (dj j)) (Fin (dj j)) ℂ := (u : Matrix (Fin (dj j)) (Fin (dj j)) ℂ)
  unfold vqaLoss
  congr 1
  change (blockUnitaryMat j U * ρ * (blockUnitaryMat j U)ᴴ * embedBlock j M).trace =
    (U * restrictBlock j ρ * Uᴴ * M).trace
  rw [blockUnitaryMat_conjTranspose]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hM : embedBlock j M ⟨j, b⟩ ⟨j, a⟩ = M b a := by simp [embedBlock]
      rw [hM]
      congr 1
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have hUh : blockUnitaryMat j Uᴴ ⟨j, c⟩ ⟨j, b⟩ = Uᴴ c b := by
          simp [blockUnitaryMat]
        rw [hUh]
        congr 1
        rw [Fintype.sum_sigma, Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun e _ => ?_
          simp [blockUnitaryMat, restrictBlock]
        · intro l _ hl
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [blockUnitaryMat_apply_ne_fst j _ ⟨j, a⟩ ⟨l, e⟩ (Ne.symm hl), zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro l _ hl
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [blockUnitaryMat_apply_ne_fst j _ ⟨l, c⟩ ⟨j, b⟩ hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro l _ hl
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [embedBlock, hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro l _ hl
    refine Finset.sum_eq_zero fun a _ => ?_
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [embedBlock, hl]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Block-Diagonal Reductive DLA Theorem (Eq. 13, `c003`)**:
For the compact product group `G = ∏_{j=1}^k U(d_j)` (`d_j ≥ 2`) acting on `⨁_j ℂ^{d_j}`,
a Hermitian density/operator `ρ`, and a block-diagonal Hermitian observable `O = ∑_j embedBlock j (O_j)`:
1. Mean `= ∑_j (Tr ρ_j · Tr O_j) / d_j` (projection onto the abelian center spanned by block identities);
2. Variance `= ∑_j Δ(ρ_j) Δ(O_j) / (d_j² - 1)` (additive sum over the `k` simple ideals `su(d_j)`). -/
theorem theorem1_block_diagonal_reductive_dla {k : ℕ} {dj : Fin k → ℕ}
    (hdj : ∀ j, 1 < dj j)
    [∀ j, MeasurableSpace (Matrix.unitaryGroup (Fin (dj j)) ℂ)]
    [∀ j, BorelSpace (Matrix.unitaryGroup (Fin (dj j)) ℂ)]
    (ρ : Matrix (Σ l : Fin k, Fin (dj l)) (Σ l : Fin k, Fin (dj l)) ℂ) (hρ : ρ.IsHermitian)
    (Oj : ∀ j : Fin k, Matrix (Fin (dj j)) (Fin (dj j)) ℂ)
    (hOj : ∀ j, (Oj j).IsHermitian) :
    let _ : ∀ j, CompactSpace (Matrix.unitaryGroup (Fin (dj j)) ℂ) := fun j =>
      isCompact_iff_compactSpace.mp (complex_unitary_isCompact (N := Fin (dj j)))
    let π := prodFactorRep (fun j => blockRep (dj := dj) j) (fun _ _ h u v => blockRep_commute h u v)
    let μG := Measure.pi (fun j => compactHaar (Matrix.unitaryGroup (Fin (dj j)) ℂ))
    let O := ∑ j : Fin k, embedBlock j (Oj j)
    measureLossMean π μG ρ O =
      ∑ j : Fin k, (restrictBlock j ρ).trace.re * (Oj j).trace.re / (dj j : ℝ) ∧
    measureLossVar π μG ρ O =
      ∑ j : Fin k, tracelessHSNormSq (restrictBlock j ρ) * tracelessHSNormSq (Oj j) /
        ((dj j : ℝ) ^ 2 - 1) := by
  have : ∀ j, CompactSpace (Matrix.unitaryGroup (Fin (dj j)) ℂ) := fun j =>
    isCompact_iff_compactSpace.mp (complex_unitary_isCompact (N := Fin (dj j)))
  intro π μG O
  have hprop := proposition1_product_group_haar_mean_and_var
    (fun j => blockRep (dj := dj) j) (fun j => continuous_blockRep (dj := dj) j)
    (fun _ _ h u v => blockRep_commute h u v) ρ (fun j => embedBlock j (Oj j))
    (fun j l hlj u => blockRep_commute_embedBlock hlj u (Oj j))
  have hρj_herm : ∀ j : Fin k, (restrictBlock j ρ).IsHermitian := by
    intro j
    ext a b
    have h := congrFun (congrFun hρ.eq ⟨j, a⟩) ⟨j, b⟩
    simpa [restrictBlock, Matrix.conjTranspose_apply] using h
  have hblock_eval : ∀ j : Fin k,
      measureLossMean (blockRep (dj := dj) j) (compactHaar _) ρ (embedBlock j (Oj j)) =
        (restrictBlock j ρ).trace.re * (Oj j).trace.re / (dj j : ℝ) ∧
      measureLossVar (blockRep (dj := dj) j) (compactHaar _) ρ (embedBlock j (Oj j)) =
        tracelessHSNormSq (restrictBlock j ρ) * tracelessHSNormSq (Oj j) /
          ((dj j : ℝ) ^ 2 - 1) := by
    intro j
    have hhaar := compactHaar_unitaryGroup_eq_normalizedUnitaryHaar (Fin (dj j))
    have hdim : 1 < Fintype.card (Fin (dj j)) := by rw [Fintype.card_fin]; exact hdj j
    have hsu := theorem1_unitary_haar_exact_mean_and_var hdim (hρj_herm j) (hOj j)
    have hmean_eq :
        measureLossMean (blockRep (dj := dj) j) (compactHaar _) ρ (embedBlock j (Oj j)) =
          measureLossMean (MonoidHom.id _) (normalizedUnitaryHaar (N := Fin (dj j)))
            (restrictBlock j ρ) (Oj j) := by
      unfold measureLossMean
      rw [hhaar]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      exact vqaLoss_blockRep_embedBlock j ρ (Oj j) u
    have hvar_eq :
        measureLossVar (blockRep (dj := dj) j) (compactHaar _) ρ (embedBlock j (Oj j)) =
          measureLossVar (MonoidHom.id _) (normalizedUnitaryHaar (N := Fin (dj j)))
            (restrictBlock j ρ) (Oj j) := by
      unfold measureLossVar
      rw [hmean_eq, hhaar]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [vqaLoss_blockRep_embedBlock j ρ (Oj j) u]
      rfl
    rw [hmean_eq, hvar_eq, hsu.1, hsu.2, Fintype.card_fin]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hprop.2.1]
    exact Finset.sum_congr rfl fun j _ => (hblock_eval j).1
  · rw [hprop.2.2]
    exact Finset.sum_congr rfl fun j _ => (hblock_eval j).2

/-! ### Case 3: `g = so(2n)` / Matchgates (`dim = n(2n - 1)`, Section X, Eqs. 96–97) -/

/-- Strict upper-triangular index pairs `(i, j)` with `i < j` in `Fin m`. -/
abbrev UpperPair (m : ℕ) := { p : Fin m × Fin m // p.1 < p.2 }

/-- Exact cardinality `|UpperPair m| = m * (m - 1) / 2` (`dim so(m)`). -/
theorem card_upperPair (m : ℕ) : Fintype.card (UpperPair m) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp [UpperPair]
  | succ m ih =>
      let e : UpperPair (m + 1) ≃ UpperPair m ⊕ Fin m :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hj : j.val < m then
              Sum.inl ⟨⟨⟨i.val, Nat.lt_trans hij hj⟩, ⟨j.val, hj⟩⟩, hij⟩
            else
              Sum.inr ⟨i.val, by have h1 : i.val < j.val := hij; have h2 : j.val < m + 1 := j.isLt; omega⟩
          invFun := fun s => match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
            | Sum.inr i => ⟨⟨i.castSucc, Fin.last m⟩, by simp [Fin.lt_def]⟩
          left_inv := by
            rintro ⟨⟨i, j⟩, hij⟩
            dsimp only
            split_ifs with hj
            · ext <;> rfl
            · have hjm : j = Fin.last m := Fin.ext (by have h2 : j.val < m + 1 := j.isLt; simp [Fin.val_last]; omega)
              subst hjm; ext <;> rfl
          right_inv := by
            rintro (⟨⟨i, j⟩, hij⟩ | i)
            · simp [j.isLt]
            · simp }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih]
      cases m with
      | zero => simp
      | succ k =>
          have h1 : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * k + 2 * (k + 1) := by
            have : k + 1 + 1 - 1 = k + 1 := by omega
            rw [this]; ring
          rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Exact dimension `dim so(2n) = n * (2n - 1)` (Section X). -/
theorem card_upperPair_two_mul (n : ℕ) :
    Fintype.card (UpperPair (2 * n)) = n * (2 * n - 1) := by
  rw [card_upperPair]
  have h : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- Single-qubit Pauli matrices `σ_0 = I, σ_1 = X, σ_2 = Y, σ_3 = Z` on `Bool`. -/
def pauli1 : Fin 4 → Matrix Bool Bool ℂ
  | 0 => Matrix.of fun a b => if a = b then 1 else 0
  | 1 => Matrix.of fun a b => if a = b then 0 else 1
  | 2 => Matrix.of fun a b =>
      if a = false ∧ b = true then -Complex.I
      else if a = true ∧ b = false then Complex.I
      else 0
  | 3 => Matrix.of fun a b => if a = b then (if a = false then 1 else -1) else 0

theorem pauli1_isHermitian (k : Fin 4) : (pauli1 k).IsHermitian := by
  fin_cases k <;> ext a b <;> cases a <;> cases b <;>
    simp [pauli1, Matrix.conjTranspose_apply]

theorem hsInner_pauli1 (k l : Fin 4) :
    hsInner (pauli1 k) (pauli1 l) = if k = l then 2 else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [hsInner, pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply] <;> ring_nf

/-- `n`-qubit Pauli string operator `σ_{s_0} ⊗ ... ⊗ σ_{s_{n-1}}` on `Fin n → Bool`. -/
def pauliN {n : ℕ} (s : Fin n → Fin 4) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, pauli1 (s i) (x i) (y i)

theorem pauliN_isHermitian {n : ℕ} (s : Fin n → Fin 4) : (pauliN s).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliN, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1_isHermitian (s i)).eq (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

theorem hsInner_pauliN {n : ℕ} (s t : Fin n → Fin 4) :
    hsInner (pauliN s) (pauliN t) = if s = t then (2 : ℂ) ^ n else 0 := by
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pauliN, Matrix.of_apply, star_prod]
  have hinner :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (∏ i : Fin n, star (pauli1 (s i) (y i) (x i))) *
        (∏ i : Fin n, pauli1 (t i) (y i) (x i))) =
      ∏ i : Fin n, hsInner (pauli1 (s i)) (pauli1 (t i)) := by
    have hprod : ∀ x y : Fin n → Bool,
        (∏ i : Fin n, star (pauli1 (s i) (y i) (x i))) *
          (∏ i : Fin n, pauli1 (t i) (y i) (x i)) =
        ∏ i : Fin n, (star (pauli1 (s i) (y i) (x i)) * pauli1 (t i) (y i) (x i)) :=
      fun x y => (Finset.prod_mul_distrib).symm
    simp_rw [hprod]
    have hsum_y : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, ∏ i : Fin n, star (pauli1 (s i) (y i) (x i)) * pauli1 (t i) (y i) (x i)) =
        ∏ i : Fin n, ∑ b : Bool, star (pauli1 (s i) b (x i)) * pauli1 (t i) b (x i) :=
      fun x => (Fintype.prod_sum (fun i b => star (pauli1 (s i) b (x i)) * pauli1 (t i) b (x i))).symm
    simp_rw [hsum_y]
    have hps := Fintype.prod_sum (fun (i : Fin n) (a : Bool) =>
      ∑ b : Bool, star (pauli1 (s i) b a) * pauli1 (t i) b a)
    rw [← hps]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hinner]
  simp_rw [hsInner_pauli1]
  by_cases hst : s = t
  · subst hst
    simp
  · rw [ite_eq_right hst]
    have hex : ∃ i : Fin n, s i ≠ t i := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Pure all-zeros computational basis state `|0⟩⟨0|^{⊗ n}` on `Fin n → Bool`. -/
def zeroProjN (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.single (fun _ => false) (fun _ => false) (1 : ℂ)

theorem zeroProjN_isHermitian (n : ℕ) : (zeroProjN n).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, zeroProjN, Matrix.single_apply]
  by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false <;>
    simp [hx, hy, eq_comm]

theorem hsInner_pauliN_zeroProjN {n : ℕ} (s : Fin n → Fin 4) :
    hsInner (pauliN s) (zeroProjN n) = if ∀ i : Fin n, s i = 0 ∨ s i = 3 then 1 else 0 := by
  unfold hsInner zeroProjN
  rw [(pauliN_isHermitian s).eq, Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]
  simp only [pauliN, Matrix.of_apply]
  have h1 (k : Fin 4) : pauli1 k false false = if k = 0 ∨ k = 3 then 1 else 0 := by
    fin_cases k <;> simp [pauli1]
  simp_rw [h1]
  by_cases hall : ∀ i : Fin n, s i = 0 ∨ s i = 3
  · rw [ite_eq_left hall]
    exact Finset.prod_eq_one fun i _ => by simp [hall i]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.1, hi.2])

/-- **Single-Qubit Product DLA `g = su(2)^{⊕ n}` Local Observable `O = X_1` Exact Variance (Eq. 15, `c003`)**:
For `G = U(2)^n` (`n ≥ 1`) with product Haar measure acting by independent single-qubit unitaries
on `(ℂ²)^{⊗ n}`, initial state `ρ = |0⟩⟨0|^{⊗ n}`, and local observable `O = X_0` on the first qubit,
the exact Haar mean is `0` and the exact Haar variance is `1 / 3` (Eq. 15). -/
theorem theorem1_su2_tensor_n_local_X1 {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    let q0 : Fin n := ⟨0, by omega⟩
    let locUnitary (j : Fin n) (U : Matrix Bool Bool ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Matrix.of fun x y => if ∀ i, i ≠ j → x i = y i then U (x j) (y j) else 0
    let X1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      pauliN (fun i => if i = q0 then 1 else 0)
    (∀ u : Matrix.unitaryGroup Bool ℂ,
      vqaLoss (zeroProjN n) X1 (locUnitary q0 (u : Matrix Bool Bool ℂ)) =
        vqaLoss (Matrix.single false false (1 : ℂ)) (pauli1 1) (u : Matrix Bool Bool ℂ)) ∧
    measureLossMean (MonoidHom.id _) (normalizedUnitaryHaar (N := Bool))
      (Matrix.single false false (1 : ℂ)) (pauli1 1) = 0 ∧
    measureLossVar (MonoidHom.id _) (normalizedUnitaryHaar (N := Bool))
      (Matrix.single false false (1 : ℂ)) (pauli1 1) = 1 / 3 := by
  intro q0 locUnitary X1
  have hred : ∀ u : Matrix.unitaryGroup Bool ℂ,
      vqaLoss (zeroProjN n) X1 (locUnitary q0 (u : Matrix Bool Bool ℂ)) =
        vqaLoss (Matrix.single false false (1 : ℂ)) (pauli1 1) (u : Matrix Bool Bool ℂ) := by
    intro u
    unfold vqaLoss
    congr 1
    set U : Matrix Bool Bool ℂ := (u : Matrix Bool Bool ℂ)
    set z : Fin n → Bool := fun _ => false
    have hX1_eq : ∀ x y : Fin n → Bool, X1 x y =
        if ∀ i, i ≠ q0 → x i = y i then pauli1 1 (x q0) (y q0) else 0 := by
      intro x y
      simp only [X1, pauliN, Matrix.of_apply]
      by_cases hall : ∀ i, i ≠ q0 → x i = y i
      · rw [ite_eq_left hall, Finset.prod_eq_single q0]
        · simp
        · intro i _ hi
          simp only [hi, ↓reduceIte, pauli1, Matrix.of_apply, hall i hi, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ q0) h
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i, hi, hne⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hi, pauli1, hne]
    let eBool : Bool → (Fin n → Bool) := fun b i => if i = q0 then b else false
    have heBool_inj : Function.Injective eBool := by
      intro a b hab
      have h := congrFun hab q0
      simpa [eBool] using h
    have hloc_z : ∀ x : Fin n → Bool,
        locUnitary q0 U x z = if ∀ i, i ≠ q0 → x i = false then U (x q0) false else 0 := by
      intro x; simp [locUnitary, z]
    have hloch_z : ∀ y : Fin n → Bool,
        (locUnitary q0 U)ᴴ z y = if ∀ i, i ≠ q0 → y i = false then Uᴴ false (y q0) else 0 := by
      intro y
      simp only [Matrix.conjTranspose_apply, locUnitary, Matrix.of_apply, z]
      by_cases h : ∀ i, i ≠ q0 → y i = false
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, star_zero]
    have hLHS :
        (locUnitary q0 U * zeroProjN n * (locUnitary q0 U)ᴴ * X1).trace =
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            locUnitary q0 U x z * (locUnitary q0 U)ᴴ z y * X1 y x := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zeroProjN, Matrix.single_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single z]
        · simp [z]
        · intro k _ hk; simp [z, hk.symm]
        · intro h; exact absurd (Finset.mem_univ z) h
      · intro k _ hk
        have h0 : (∑ l : Fin n → Bool, locUnitary q0 U x l *
            if (fun _ => false) = l ∧ (fun _ => false) = k then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun l _ => by simp [show (fun _ : Fin n => false) ≠ k from hk.symm]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hLHS]
    have hsupp : ∀ x : Fin n → Bool, (∀ i, i ≠ q0 → x i = false) ↔ x = eBool (x q0) := by
      intro x
      constructor
      · intro h; funext i; by_cases hi : i = q0 <;> simp [eBool, hi, h]
      · intro h i hi; rw [h]; simp [eBool, hi]
    have hsum_e : ∀ f : (Fin n → Bool) → ℂ,
        (∀ x, ¬ (∀ i, i ≠ q0 → x i = false) → f x = 0) →
        (∑ x : Fin n → Bool, f x) = ∑ b : Bool, f (eBool b) := by
      intro f hf
      rw [← Finset.sum_image (f := f) (g := eBool) (fun a _ b _ h => heBool_inj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      apply hf x
      intro hall
      apply hx
      rw [Finset.mem_image]
      exact ⟨x q0, Finset.mem_univ _, ((hsupp x).mp hall).symm⟩
    rw [hsum_e _ (fun x hx => Finset.sum_eq_zero fun y _ => by rw [hloc_z x, ite_eq_right hx]; simp)]
    have hinner_e : ∀ a : Bool,
        (∑ y : Fin n → Bool, locUnitary q0 U (eBool a) z * (locUnitary q0 U)ᴴ z y * X1 y (eBool a)) =
          ∑ b : Bool, U a false * Uᴴ false b * pauli1 1 b a := by
      intro a
      rw [hsum_e _ (fun y hy => by rw [hloch_z y, ite_eq_right hy]; simp)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ha : ∀ i, i ≠ q0 → eBool a i = false := fun i hi => by simp [eBool, hi]
      have hb : ∀ i, i ≠ q0 → eBool b i = false := fun i hi => by simp [eBool, hi]
      have hab : ∀ i, i ≠ q0 → eBool b i = eBool a i := fun i hi => by simp [eBool, hi]
      rw [hloc_z, ite_eq_left ha, hloch_z, ite_eq_left hb, hX1_eq, ite_eq_left hab]
      simp [eBool]
    simp_rw [hinner_e]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fintype.sum_bool]
    simp
  have hρ0h : (Matrix.single false false (1 : ℂ) : Matrix Bool Bool ℂ).IsHermitian := by
    ext a b; cases a <;> cases b <;> simp [Matrix.conjTranspose_apply]
  have hX1h : (pauli1 1).IsHermitian := pauli1_isHermitian 1
  have hDim : 1 < Fintype.card Bool := by decide
  have hsu := theorem1_unitary_haar_exact_mean_and_var hDim hρ0h hX1h
  have htrX : (pauli1 1).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, pauli1]
  have htrρ : (Matrix.single false false (1 : ℂ) : Matrix Bool Bool ℂ).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
  have htrρ2 : ((Matrix.single false false (1 : ℂ) : Matrix Bool Bool ℂ) *
      Matrix.single false false (1 : ℂ)).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  have htrX2 : (pauli1 1 * pauli1 1).trace = 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauli1]
    norm_num
  refine ⟨hred, ?_, ?_⟩
  · rw [hsu.1, htrX]; simp
  · rw [hsu.2, tracelessHSNormSq_eq_trace_sub hρ0h, tracelessHSNormSq_eq_trace_sub hX1h,
      htrρ, htrρ2, htrX, htrX2, Fintype.card_bool]
    norm_num

/-- Real orthogonal group `O(m) = Matrix.unitaryGroup (Fin m) ℝ` is compact. -/
theorem real_orthogonal_isCompact (m : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
  have hBox : IsCompact {A : Matrix (Fin m) (Fin m) ℝ | ∀ i j, A i j ∈ Metric.closedBall (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply hBox.of_isClosed_subset isClosed_unitary
  intro A hA i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have hU : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  have hCol := congrFun (congrFun hU j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply_eq] at hCol
  have hsq : A i j ^ 2 ≤ ∑ k : Fin m, A k j * A k j := by
    rw [sq]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (A k j)) (Finset.mem_univ i)
  rw [hCol] at hsq
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

/-- Natural embedding `O(m) ↪ U(m)` sending a real orthogonal matrix to a complex unitary matrix. -/
def realOrthToUnitary (m : ℕ) :
    Matrix.unitaryGroup (Fin m) ℝ →* Matrix.unitaryGroup (Fin m) ℂ where
  toFun Q := ⟨(Q : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have h1 : (Q : Matrix (Fin m) (Fin m) ℝ) * (Q : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.one_apply]
    have he := congrFun (congrFun h1 a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply] at he
    have hcast : (∑ k : Fin m, ((Q : Matrix (Fin m) (Fin m) ℝ) a k : ℂ) *
        ((Q : Matrix (Fin m) (Fin m) ℝ) b k : ℂ)) =
        (((∑ k : Fin m, (Q : Matrix (Fin m) (Fin m) ℝ) a k *
          (Q : Matrix (Fin m) (Fin m) ℝ) b k : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, he]
    split_ifs <;> simp⟩
  map_one' := by
    apply Subtype.ext
    ext a b
    simp [Matrix.one_apply]
    split_ifs <;> simp
  map_mul' Q₁ Q₂ := by
    apply Subtype.ext
    ext a b
    change ((((Q₁ : Matrix (Fin m) (Fin m) ℝ) * (Q₂ : Matrix (Fin m) (Fin m) ℝ)) a b : ℝ) : ℂ) =
      (((Q₁ : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal) *
        ((Q₂ : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal)) a b
    simp [Matrix.mul_apply]

theorem continuous_realOrthToUnitary (m : ℕ) : Continuous (realOrthToUnitary m) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun a b => ?_
  change Continuous (fun Q : Matrix.unitaryGroup (Fin m) ℝ =>
    ((Q : Matrix (Fin m) (Fin m) ℝ) a b : ℂ))
  have hQ : Continuous (fun Q : Matrix.unitaryGroup (Fin m) ℝ => (Q : Matrix (Fin m) (Fin m) ℝ) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  exact Complex.continuous_ofReal.comp hQ

/-- Orthonormal Hermitian basis of `i so(m)` (pure-imaginary Hermitian `m × m` matrices):
`B_{(a,b)} = (i / √2) (E_{ab} - E_{ba})` for `a < b`. -/
def soBasisMat (m : ℕ) : Fin (Fintype.card (UpperPair m)) → Matrix (Fin m) (Fin m) ℂ :=
  fun k =>
    let p := (Fintype.equivFin (UpperPair m)).symm k
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (Complex.I • Matrix.single p.1.1 p.1.2 (1 : ℂ) -
       Complex.I • Matrix.single p.1.2 p.1.1 (1 : ℂ))

/-- **Unconditional `g = so(2n)` Orthogonal-Group Haar Variance (`dim = n(2n - 1)`, `c003`)**:
For every `m ≥ 3` (in particular `m = 2n` for `n ≥ 2`, where `dim so(2n) = n(2n - 1)`):
1. `soBasisMat m` is an HS-orthonormal Hermitian basis of `i so(m)` (all pure-imaginary Hermitian
   matrices), which is `Ad_{O(m)}`-invariant, has trivial `O(m)`-invariants, and is `ℝ`-irreducible
   under `Ad_{O(m)}`;
2. Consequently, by `theorem1_unconditional_haar_reductive_dla`, for every `O ∈ i so(2n)` and
   every Hermitian `ρ`:
   `E_{O(2n)}[ℓ(ρ, O)] = 0` and `Var_{O(2n)}[ℓ(ρ, O)] = P_{so(2n)}(ρ) · P_{so(2n)}(O) / (n (2n - 1))`. -/
private theorem theorem1_so_m_orthogonal_haar {m : ℕ} (hm : 2 ≤ m)
    [MeasurableSpace (Matrix.unitaryGroup (Fin m) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin m) ℝ)]
    {ρ O : Matrix (Fin m) (Fin m) ℂ}
    (hρ : ρ.IsHermitian) (hO : O ∈ hermSpan (soBasisMat m)) :
    have : CompactSpace (Matrix.unitaryGroup (Fin m) ℝ) :=
      isCompact_iff_compactSpace.mp (real_orthogonal_isCompact m)
    measureLossMean (realOrthToUnitary m) (compactHaar (Matrix.unitaryGroup (Fin m) ℝ)) ρ O = 0 ∧
    measureLossVar (realOrthToUnitary m) (compactHaar (Matrix.unitaryGroup (Fin m) ℝ)) ρ O =
      gPurity (soBasisMat m) ρ * gPurity (soBasisMat m) O / ((Fintype.card (UpperPair m) : ℕ) : ℝ) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin m) ℝ) :=
    isCompact_iff_compactSpace.mp (real_orthogonal_isCompact m)
  have hd_pos : 0 < Fintype.card (UpperPair m) := by
    rw [card_upperPair]
    have hmul : 2 ≤ m * (m - 1) := by
      have h1 : 1 ≤ m - 1 := by omega
      calc 2 = 2 * 1 := by norm_num
        _ ≤ m * (m - 1) := Nat.mul_le_mul hm h1
    omega
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hB_entry : ∀ (k : Fin (Fintype.card (UpperPair m))) (x y : Fin m),
      let p := (Fintype.equivFin (UpperPair m)).symm k
      soBasisMat m k x y =
        if x = p.1.1 ∧ y = p.1.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I
        else if x = p.1.2 ∧ y = p.1.1 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I
        else 0 := by
    intro k x y p
    simp only [soBasisMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
    have hpne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    by_cases h1 : x = p.1.1 ∧ y = p.1.2
    · rcases h1 with ⟨rfl, rfl⟩
      simp [p, hpne, hpne.symm]
    · by_cases h2 : x = p.1.2 ∧ y = p.1.1
      · rcases h2 with ⟨rfl, rfl⟩
        simp [p, hpne, hpne.symm]
      · have h1' : ¬ (p.1.1 = x ∧ p.1.2 = y) := fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩
        have h2' : ¬ (p.1.2 = x ∧ p.1.1 = y) := fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩
        simp [p, h1, h2, h1', h2']
  have hBh : ∀ k, (soBasisMat m k).IsHermitian := by
    intro k
    ext x y
    rw [Matrix.conjTranspose_apply, hB_entry k y x, hB_entry k x y]
    set p := (Fintype.equivFin (UpperPair m)).symm k
    have hpne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    by_cases h1 : x = p.1.1 ∧ y = p.1.2
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hpne, hpne.symm]
    · by_cases h2 : x = p.1.2 ∧ y = p.1.1
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hpne, hpne.symm]
      · have h3 : ¬ (y = p.1.1 ∧ x = p.1.2) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (y = p.1.2 ∧ x = p.1.1) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
  have hBorth : ∀ k l, hsInner (soBasisMat m k) (soBasisMat m l) = if k = l then 1 else 0 := by
    intro k l
    unfold hsInner
    rw [(hBh k).eq]
    set pk := (Fintype.equivFin (UpperPair m)).symm k
    set pl := (Fintype.equivFin (UpperPair m)).symm l
    have hke : soBasisMat m k = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Complex.I • Matrix.single pk.1.1 pk.1.2 (1 : ℂ) -
         Complex.I • Matrix.single pk.1.2 pk.1.1 (1 : ℂ)) := rfl
    have hle : soBasisMat m l = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Complex.I • Matrix.single pl.1.1 pl.1.2 (1 : ℂ) -
         Complex.I • Matrix.single pl.1.2 pl.1.1 (1 : ℂ)) := rfl
    rw [hke, hle, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Matrix.trace_single_mul, Matrix.single_apply]
    have hpkne : pk.1.1 ≠ pk.1.2 := ne_of_lt pk.2
    by_cases hkl : k = l
    · subst hkl
      have hpl : pl = pk := rfl
      rw [ite_eq_left rfl, hpl]
      simp only [hpkne, hpkne.symm, and_self, ↓reduceIte,
        mul_zero, mul_one, zero_sub, sub_zero]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hcalc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (-(Complex.I * Complex.I) - Complex.I * Complex.I)) =
          ((((Real.sqrt 2)⁻¹ ^ 2 * 2 : ℝ)) : ℂ) := by
        rw [hI2]; push_cast; ring
      rw [hcalc, inv_pow, hsq2]
      norm_num
    · rw [ite_eq_right hkl]
      have hpne : pk ≠ pl := fun h => hkl ((Fintype.equivFin (UpperPair m)).symm.injective h)
      have h1 : ¬ (pk.1.2 = pl.1.1 ∧ pk.1.1 = pl.1.2) := by
        rintro ⟨h1, h2⟩
        have hlt : pk.1.1 < pl.1.2 := lt_trans pk.2 (h1 ▸ pl.2)
        exact absurd (h2 ▸ hlt) (lt_irrefl _)
      have h2 : ¬ (pk.1.2 = pl.1.2 ∧ pk.1.1 = pl.1.1) := by
        rintro ⟨h1, h2⟩
        apply hpne; apply Subtype.ext; exact Prod.ext h2 h1
      have h3 : ¬ (pk.1.1 = pl.1.1 ∧ pk.1.2 = pl.1.2) := by
        rintro ⟨h1, h2⟩
        apply hpne; apply Subtype.ext; exact Prod.ext h1 h2
      have h4 : ¬ (pk.1.1 = pl.1.2 ∧ pk.1.2 = pl.1.1) := by
        rintro ⟨h1, h2⟩
        have hlt : pk.1.1 < pl.1.2 := lt_trans pk.2 (h2 ▸ pl.2)
        exact absurd (h1 ▸ hlt) (lt_irrefl _)
      have h1' : ¬ (pl.1.1 = pk.1.2 ∧ pl.1.2 = pk.1.1) := fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩
      have h2' : ¬ (pl.1.2 = pk.1.2 ∧ pl.1.1 = pk.1.1) := fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩
      have h3' : ¬ (pl.1.1 = pk.1.1 ∧ pl.1.2 = pk.1.2) := fun ⟨a, b⟩ => h3 ⟨a.symm, b.symm⟩
      have h4' : ¬ (pl.1.2 = pk.1.1 ∧ pl.1.1 = pk.1.2) := fun ⟨a, b⟩ => h4 ⟨a.symm, b.symm⟩
      simp [h1', h2', h3', h4']
  have hmem_iff : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      X ∈ hermSpan (soBasisMat m) ↔
        (∀ x y : Fin m, (X x y).re = 0 ∧ X y x = -X x y) := by
    intro X
    constructor
    · intro hX
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨k, rfl⟩ x y
        rw [hB_entry k x y, hB_entry k y x]
        set p := (Fintype.equivFin (UpperPair m)).symm k
        have hpne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
        by_cases h1 : x = p.1.1 ∧ y = p.1.2
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hpne, hpne.symm]
        · by_cases h2 : x = p.1.2 ∧ y = p.1.1
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hpne, hpne.symm]
          · have h3 : ¬ (y = p.1.1 ∧ x = p.1.2) := fun h => h2 ⟨h.2, h.1⟩
            have h4 : ¬ (y = p.1.2 ∧ x = p.1.1) := fun h => h1 ⟨h.2, h.1⟩
            simp [h1, h2, h3, h4]
      · intro x y; simp
      · intro A B _ _ hA hB x y
        exact ⟨by simp [(hA x y).1, (hB x y).1], by simp [(hA x y).2, (hB x y).2]; ring⟩
      · intro c A _ hA x y
        refine ⟨?_, ?_⟩
        · change ((c : ℂ) * A x y).re = 0
          rw [Complex.re_ofReal_mul, (hA x y).1, mul_zero]
        · change (c : ℂ) * A y x = -((c : ℂ) * A x y)
          rw [(hA x y).2]; ring
    · intro hX
      have hdecomp : X = ∑ k : Fin (Fintype.card (UpperPair m)),
          (Real.sqrt 2 * (X ((Fintype.equivFin (UpperPair m)).symm k).1.1
            ((Fintype.equivFin (UpperPair m)).symm k).1.2).im) • soBasisMat m k := by
        ext x y
        simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
        rw [← Equiv.sum_comp (Fintype.equivFin (UpperPair m))]
        simp_rw [Equiv.symm_apply_apply]
        have hdiag0 : ∀ a : Fin m, X a a = 0 := by
          intro a
          have h := (hX a a).2
          have h2 : (2 : ℂ) * X a a = 0 := by
            calc (2 : ℂ) * X a a = X a a + X a a := by ring
              _ = X a a + (-X a a) := by nth_rw 2 [h]
              _ = 0 := by ring
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
        have hterm_val : ∀ p : UpperPair m,
            ((Real.sqrt 2 * (X p.1.1 p.1.2).im : ℝ) : ℂ) * soBasisMat m (Fintype.equivFin (UpperPair m) p) x y =
              if x = p.1.1 ∧ y = p.1.2 then X x y
              else if x = p.1.2 ∧ y = p.1.1 then X x y
              else 0 := by
          intro p
          rw [hB_entry]
          simp only [Equiv.symm_apply_apply]
          have hreI : ∀ a b : Fin m, ((X a b).im : ℂ) * Complex.I = X a b := by
            intro a b
            have h := Complex.re_add_im (X a b)
            rw [(hX a b).1] at h
            simpa using h
          by_cases h1 : x = p.1.1 ∧ y = p.1.2
          · rw [ite_eq_left h1, ite_eq_left h1]
            rcases h1 with ⟨hx, hy⟩
            rw [hx, hy]
            push_cast
            calc (Real.sqrt 2 : ℂ) * ((X p.1.1 p.1.2).im : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
                = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) * (((X p.1.1 p.1.2).im : ℂ) * Complex.I) := by ring
              _ = X p.1.1 p.1.2 := by rw [mul_inv_cancel₀ hsqrt_ne, one_mul, hreI]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : x = p.1.2 ∧ y = p.1.1
            · rw [ite_eq_left h2, ite_eq_left h2]
              rcases h2 with ⟨hx, hy⟩
              rw [hx, hy]
              push_cast
              calc (Real.sqrt 2 : ℂ) * ((X p.1.1 p.1.2).im : ℂ) * (-((Real.sqrt 2 : ℂ)⁻¹) * Complex.I)
                  = -(((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) * (((X p.1.1 p.1.2).im : ℂ) * Complex.I)) := by ring
                _ = -X p.1.1 p.1.2 := by rw [mul_inv_cancel₀ hsqrt_ne, one_mul, hreI]
                _ = X p.1.2 p.1.1 := ((hX p.1.1 p.1.2).2).symm
            · rw [ite_eq_right h2, ite_eq_right h2, mul_zero]
        simp_rw [hterm_val]
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · let p0 : UpperPair m := ⟨(x, y), hlt⟩
          rw [Finset.sum_eq_single p0]
          · simp [p0]
          · intro p _ hp
            have h1 : ¬ (x = p.1.1 ∧ y = p.1.2) := fun ⟨a, b⟩ => hp (Subtype.ext (Prod.ext a.symm b.symm))
            have h2 : ¬ (x = p.1.2 ∧ y = p.1.1) := by
              rintro ⟨a, b⟩
              have hl : x < p.1.2 := lt_trans hlt (b ▸ p.2)
              exact absurd (a ▸ hl) (lt_irrefl _)
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ p0) h
        · rw [hdiag0 x]
          symm
          refine Finset.sum_eq_zero fun p _ => ?_
          have h1 : ¬ (x = p.1.1 ∧ x = p.1.2) := fun ⟨a, b⟩ => (ne_of_lt p.2) (a.symm.trans b)
          have h2 : ¬ (x = p.1.2 ∧ x = p.1.1) := fun ⟨a, b⟩ => (ne_of_lt p.2) (b.symm.trans a)
          simp [h1, h2]
        · let p0 : UpperPair m := ⟨(y, x), hgt⟩
          rw [Finset.sum_eq_single p0]
          · have h1 : ¬ (x = y ∧ y = x) := fun ⟨a, _⟩ => (ne_of_gt hgt) a
            simp [p0, h1]
          · intro p _ hp
            have h1 : ¬ (x = p.1.1 ∧ y = p.1.2) := by
              rintro ⟨a, b⟩
              have hl : y < p.1.2 := lt_trans hgt (a ▸ p.2)
              exact absurd (b ▸ hl) (lt_irrefl _)
            have h2 : ¬ (x = p.1.2 ∧ y = p.1.1) := fun ⟨a, b⟩ => hp (Subtype.ext (Prod.ext b.symm a.symm))
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ p0) h
      rw [hdecomp]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hVinv : ∀ (Q : Matrix.unitaryGroup (Fin m) ℝ) (X : Matrix (Fin m) (Fin m) ℂ),
      X ∈ hermSpan (soBasisMat m) → adConj (realOrthToUnitary m Q : Matrix (Fin m) (Fin m) ℂ) X ∈ hermSpan (soBasisMat m) := by
    intro Q X hX
    rw [hmem_iff] at hX ⊢
    intro x y
    change ((adConj ((Q : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal) X) x y).re = 0 ∧
      adConj ((Q : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal) X y x =
        -adConj ((Q : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal) X x y
    have hformula : ∀ a b : Fin m,
        adConj ((Q : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal) X a b =
          ∑ r : Fin m, ∑ s : Fin m,
            (((Q : Matrix (Fin m) (Fin m) ℝ) a r : ℂ) * ((Q : Matrix (Fin m) (Fin m) ℝ) b s : ℂ)) * X r s := by
      intro a b
      simp only [adConj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hformula x y, hformula y x]
    refine ⟨?_, ?_⟩
    · rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hreal : (((Q : Matrix (Fin m) (Fin m) ℝ) x r : ℂ) * ((Q : Matrix (Fin m) (Fin m) ℝ) y s : ℂ)) =
          (((Q : Matrix (Fin m) (Fin m) ℝ) x r * (Q : Matrix (Fin m) (Fin m) ℝ) y s : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.re_ofReal_mul, (hX r s).1, mul_zero]
    · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [(hX r s).2]; ring
  let signFlipO (a : Fin m) : Matrix.unitaryGroup (Fin m) ℝ :=
    ⟨Matrix.diagonal (fun i : Fin m => if i = a then (-1 : ℝ) else 1), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; by_cases hi : i = a <;> simp [hi]⟩
  have hsign_entry : ∀ (a : Fin m) (X : Matrix (Fin m) (Fin m) ℂ) (x y : Fin m),
      adConj (realOrthToUnitary m (signFlipO a) : Matrix (Fin m) (Fin m) ℂ) X x y =
        (if x = a then (-1 : ℂ) else 1) * X x y * (if y = a then (-1 : ℂ) else 1) := by
    intro a X x y
    have hdiag : (realOrthToUnitary m (signFlipO a) : Matrix (Fin m) (Fin m) ℂ) =
        Matrix.diagonal (fun i : Fin m => if i = a then (-1 : ℂ) else 1) := by
      ext i j
      simp only [realOrthToUnitary, MonoidHom.coe_mk, OneHom.coe_mk, signFlipO,
        Matrix.map_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i = a <;> simp [hi]
      · simp [hij]
    unfold adConj
    rw [hdiag, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hy : y = a <;> simp [hy]
  let permO (σ : Equiv.Perm (Fin m)) : Matrix.unitaryGroup (Fin m) ℝ :=
    ⟨σ.permMatrix ℝ, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
        ← Matrix.permMatrix_mul]
      simp⟩
  have hperm_entry : ∀ (σ : Equiv.Perm (Fin m)) (X : Matrix (Fin m) (Fin m) ℂ) (x y : Fin m),
      adConj (realOrthToUnitary m (permO σ) : Matrix (Fin m) (Fin m) ℂ) X x y = X (σ x) (σ y) := by
    intro σ X x y
    have hpm : (realOrthToUnitary m (permO σ) : Matrix (Fin m) (Fin m) ℂ) = σ.permMatrix ℂ := by
      ext i j
      simp only [realOrthToUnitary, MonoidHom.coe_mk, OneHom.coe_mk, permO, Matrix.map_apply,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some]
      split_ifs <;> simp
    unfold adConj
    rw [hpm, Matrix.conjTranspose_permMatrix]
    change ((σ.toPEquiv.toMatrix : Matrix (Fin m) (Fin m) ℂ) * X *
      ((σ⁻¹).toPEquiv.toMatrix : Matrix (Fin m) (Fin m) ℂ)) x y = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp [Matrix.submatrix_apply, Equiv.Perm.inv_def]
  have hVtriv : ∀ X ∈ hermSpan (soBasisMat m), X ∈ repCommutant (realOrthToUnitary m) → X = 0 := by
    intro X hX hcomm
    rw [hmem_iff] at hX
    ext x y
    by_cases hxy : x = y
    · subst hxy
      have h := (hX x x).2
      have h2 : (2 : ℂ) * X x x = 0 := by
        calc (2 : ℂ) * X x x = X x x + X x x := by ring
          _ = X x x + (-X x x) := by nth_rw 2 [h]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have hf := congrFun (congrFun (hcomm (signFlipO x)) x) y
      rw [hsign_entry x X x y] at hf
      simp only [↓reduceIte, Ne.symm hxy, mul_one, neg_one_mul] at hf
      have h2 : (2 : ℂ) * X x y = 0 := by
        calc (2 : ℂ) * X x y = X x y + X x y := by ring
          _ = -X x y + X x y := by nth_rw 1 [← hf]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hVirr : ∀ W : Submodule ℝ (Matrix (Fin m) (Fin m) ℂ), W ≤ hermSpan (soBasisMat m) →
      (∀ Q X, X ∈ W → adConj (realOrthToUnitary m Q : Matrix (Fin m) (Fin m) ℂ) X ∈ W) →
      W = ⊥ ∨ W = hermSpan (soBasisMat m) := by
    intro W hWle hWinv
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      apply le_antisymm hWle
      rw [hermSpan, Submodule.span_le]
      have hex : ∃ X ∈ W, X ≠ 0 := by
        by_contra hall; push Not at hall
        apply hbot; rw [Submodule.eq_bot_iff]; exact hall
      obtain ⟨X, hXW, hXne⟩ := hex
      have hX_prop := (hmem_iff X).mp (hWle hXW)
      have hex_ab : ∃ a b : Fin m, a ≠ b ∧ X a b ≠ 0 := by
        by_contra hall; push Not at hall
        apply hXne; ext a b
        by_cases hab : a = b
        · subst hab
          have h := (hX_prop a a).2
          have h2 : (2 : ℂ) * X a a = 0 := by
            calc (2 : ℂ) * X a a = X a a + X a a := by ring
              _ = X a a + (-X a a) := by nth_rw 2 [h]
              _ = 0 := by ring
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        · exact hall a b hab
      obtain ⟨a, b, hab, hXab⟩ := hex_ab
      let Y₁ := X - adConj (realOrthToUnitary m (signFlipO a) : Matrix (Fin m) (Fin m) ℂ) X
      have hY₁W : Y₁ ∈ W := W.sub_mem hXW (hWinv (signFlipO a) X hXW)
      let Y₂ := Y₁ - adConj (realOrthToUnitary m (signFlipO b) : Matrix (Fin m) (Fin m) ℂ) Y₁
      have hY₂W : Y₂ ∈ W := W.sub_mem hY₁W (hWinv (signFlipO b) Y₁ hY₁W)
      have hY₂_eq : Y₂ = (4 * (X a b).im) •
          (Complex.I • Matrix.single a b (1 : ℂ) - Complex.I • Matrix.single b a (1 : ℂ)) := by
        have hXab_reI : ((X a b).im : ℂ) * Complex.I = X a b := by
          have h := Complex.re_add_im (X a b); rw [(hX_prop a b).1] at h; simpa using h
        ext x y
        simp only [Y₂, Y₁, Matrix.sub_apply, hsign_entry, Matrix.smul_apply, Matrix.single_apply,
          Complex.real_smul, smul_eq_mul]
        by_cases h1 : x = a ∧ y = b
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [hab, hab.symm, ↓reduceIte, and_self, mul_one, one_mul, mul_zero,
            sub_zero, neg_one_mul, mul_neg]
          push_cast
          calc X x y - -X x y - -(X x y - -X x y)
              = 4 * X x y := by ring
            _ = 4 * (((X x y).im : ℂ) * Complex.I) := by rw [hXab_reI]
            _ = 4 * ((X x y).im : ℂ) * Complex.I := by ring
        · by_cases h2 : x = b ∧ y = a
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [hab, hab.symm, ↓reduceIte, and_self, mul_one, one_mul, mul_zero,
              zero_sub, neg_one_mul, mul_neg]
            push_cast
            calc X x y - -X x y - -(X x y - -X x y)
                = 4 * X x y := by ring
              _ = 4 * (-X y x) := by rw [(hX_prop y x).2]
              _ = -(4 * (((X y x).im : ℂ) * Complex.I)) := by rw [hXab_reI]; ring
              _ = -(4 * ((X y x).im : ℂ) * Complex.I) := by ring
          · have h1' : ¬ (a = x ∧ b = y) := fun ⟨p, q⟩ => h1 ⟨p.symm, q.symm⟩
            have h2' : ¬ (b = x ∧ a = y) := fun ⟨p, q⟩ => h2 ⟨p.symm, q.symm⟩
            simp only [h1', h2', ↓reduceIte, mul_zero, sub_self]
            by_cases hxa : x = a <;> by_cases hya : y = a <;>
              by_cases hxb : x = b <;> by_cases hyb : y = b <;>
              first
              | exact absurd (And.intro hxa hyb) h1
              | exact absurd (And.intro hxb hya) h2
              | exact absurd (hxa.symm.trans hxb) hab
              | exact absurd (hya.symm.trans hyb) hab
              | (simp only [hxa, hya, hxb, hyb, hab, hab.symm, ↓reduceIte, mul_one, one_mul, neg_one_mul, mul_neg]; ring)
      have him_ne : 4 * (X a b).im ≠ 0 := by
        intro h0
        apply hXab
        have him0 : (X a b).im = 0 := by linarith
        apply Complex.ext
        · exact (hX_prop a b).1
        · exact him0
      let Eab : Matrix (Fin m) (Fin m) ℂ :=
        Complex.I • Matrix.single a b (1 : ℂ) - Complex.I • Matrix.single b a (1 : ℂ)
      have hEabW : Eab ∈ W := by
        have hsm := W.smul_mem (4 * (X a b).im)⁻¹ hY₂W
        rw [hY₂_eq, smul_smul, inv_mul_cancel₀ him_ne, one_smul] at hsm
        exact hsm
      -- Now for EVERY basis element B_k (pair p = (c, d) with c < d), map (c, d) to (a, b) via a permutation!
      rintro _ ⟨k, rfl⟩
      set p := (Fintype.equivFin (UpperPair m)).symm k
      set c := p.1.1
      set d := p.1.2
      have hcd : c ≠ d := ne_of_lt p.2
      -- Construct a permutation σ sending c ↦ a and d ↦ b
      let σ₁ : Equiv.Perm (Fin m) := Equiv.swap c a
      let d' : Fin m := σ₁ d
      have hd'a : d' ≠ a := by
        intro h
        change σ₁ d = a at h
        have h1 : σ₁ d = σ₁ c := by rw [h]; simp [σ₁]
        exact hcd (σ₁.injective h1).symm
      let σ₂ : Equiv.Perm (Fin m) := Equiv.swap d' b
      let σ : Equiv.Perm (Fin m) := σ₁.trans σ₂
      have hσc : σ c = a := by
        change σ₂ (σ₁ c) = a
        have h1 : σ₁ c = a := Equiv.swap_apply_left c a
        rw [h1]
        exact Equiv.swap_apply_of_ne_of_ne hd'a.symm hab
      have hσd : σ d = b := by
        change σ₂ (σ₁ d) = b
        exact Equiv.swap_apply_left d' b
      have hpermE : adConj (realOrthToUnitary m (permO σ) : Matrix (Fin m) (Fin m) ℂ) Eab =
          Complex.I • Matrix.single c d (1 : ℂ) - Complex.I • Matrix.single d c (1 : ℂ) := by
        ext x y
        rw [hperm_entry σ Eab x y]
        simp only [Eab, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have hx1 : a = σ x ↔ c = x := by rw [← hσc]; exact σ.injective.eq_iff
        have hy1 : b = σ y ↔ d = y := by rw [← hσd]; exact σ.injective.eq_iff
        have hx2 : b = σ x ↔ d = x := by rw [← hσd]; exact σ.injective.eq_iff
        have hy2 : a = σ y ↔ c = y := by rw [← hσc]; exact σ.injective.eq_iff
        simp only [hx1, hy1, hx2, hy2]
      have hEcdW : Complex.I • Matrix.single c d (1 : ℂ) - Complex.I • Matrix.single d c (1 : ℂ) ∈ W := by
        rw [← hpermE]
        exact hWinv (permO σ) Eab hEabW
      have hBk : soBasisMat m k = (Real.sqrt 2)⁻¹ •
          (Complex.I • Matrix.single c d (1 : ℂ) - Complex.I • Matrix.single d c (1 : ℂ)) := rfl
      rw [hBk]
      exact W.smul_mem _ hEcdW
  -- Apply unconditional Theorem 1 with empty center (dc = 0) and 1 simple ideal (m_ideals = 1)!
  let Bc : Fin 0 → Matrix (Fin m) (Fin m) ℂ := Fin.elim0
  have hmain := theorem1_unconditional_haar_reductive_dla
    (realOrthToUnitary m) (continuous_realOrthToUnitary m)
    Bc (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
    0 (Submodule.zero_mem _) (fun _ => by simp)
    (fun _ : Fin 1 => Fintype.card (UpperPair m)) (fun _ => hd_pos)
    (fun _ : Fin 1 => soBasisMat m) (fun _ => hBh) (fun _ => hBorth)
    (fun _ => hVinv) (fun _ => hVtriv) (fun _ => hVirr)
    (fun j l hjl => absurd (Subsingleton.elim j l) hjl)
    (fun _ : Fin 1 => O) (fun _ => hO) ρ hρ
  have hOeq : (0 : Matrix (Fin m) (Fin m) ℂ) + ∑ _ : Fin 1, O = O := by simp
  rw [hOeq] at hmain
  refine ⟨?_, ?_⟩
  · simpa [gProj] using hmain.1
  · simpa using hmain.2

theorem theorem1_so_2n_orthogonal_haar {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup (Fin (2 * n)) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (2 * n)) ℝ)]
    {ρ O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hρ : ρ.IsHermitian) (hO : O ∈ hermSpan (soBasisMat (2 * n))) :
    have : CompactSpace (Matrix.unitaryGroup (Fin (2 * n)) ℝ) :=
      isCompact_iff_compactSpace.mp (real_orthogonal_isCompact (2 * n))
    measureLossMean (realOrthToUnitary (2 * n)) (compactHaar (Matrix.unitaryGroup (Fin (2 * n)) ℝ)) ρ O = 0 ∧
    measureLossVar (realOrthToUnitary (2 * n)) (compactHaar (Matrix.unitaryGroup (Fin (2 * n)) ℝ)) ρ O =
      gPurity (soBasisMat (2 * n)) ρ * gPurity (soBasisMat (2 * n)) O / ((n * (2 * n - 1) : ℕ) : ℝ) := by
  have hm : 2 ≤ 2 * n := by omega
  have h := theorem1_so_m_orthogonal_haar hm hρ hO
  refine ⟨h.1, ?_⟩
  rw [h.2]
  congr 1
  exact_mod_cast card_upperPair_two_mul n

/-- Index type for the `n(2n - 1)` Jordan–Wigner / Majorana basis elements of `i so(2n)`
(Section X, Eqs. 96–97 with the `n` Cartan elements `{Z_k}` explicitly included!). -/
abbrev JWIdx (n : ℕ) := Fin n ⊕ (UpperPair n × Fin 2 × Fin 2)

theorem card_jwIdx (n : ℕ) : Fintype.card (JWIdx n) = n * (2 * n - 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, card_upperPair]
  simp_rw [Fintype.card_fin]
  cases n with
  | zero => simp
  | succ k =>
      have hdiv : (k + 1) * k / 2 * (2 * 2) = 2 * ((k + 1) * k) := by
        have heven : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
        obtain ⟨m, hm⟩ := heven
        rw [hm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        ring
      rw [Nat.add_sub_cancel, hdiv]
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]
      ring

/-- Jordan–Wigner Pauli string for each index in `JWIdx n`:
`inl k ↦ Z_k`, `inr (⟨(i, j), i < j⟩, a, b) ↦ (X/Y)_i Z_{i+1}...Z_{j-1} (X/Y)_j`. -/
def jwWord (n : ℕ) : JWIdx n → (Fin n → Fin 4)
  | Sum.inl k => fun r => if r = k then 3 else 0
  | Sum.inr (⟨(i, j), _⟩, a, b) => fun r =>
      if r = i then (if a = 0 then 1 else 2)
      else if r = j then (if b = 0 then 1 else 2)
      else if i < r ∧ r < j then 3
      else 0

theorem jwWord_injective (n : ℕ) : Function.Injective (jwWord n) := by
  intro x y hxy
  cases x with
  | inl k₁ =>
      cases y with
      | inl k₂ =>
          have h := congrFun hxy k₁
          simp only [jwWord, ↓reduceIte] at h
          by_cases hk : k₁ = k₂
          · rw [hk]
          · simp [hk] at h
      | inr p =>
          rcases p with ⟨⟨⟨i, j⟩, hij⟩, a, b⟩
          have h := congrFun hxy i
          simp only [jwWord, ↓reduceIte] at h
          split_ifs at h <;> fin_cases a <;> simp at h
  | inr p =>
      rcases p with ⟨⟨⟨i₁, j₁⟩, hij₁⟩, a₁, b₁⟩
      cases y with
      | inl k₂ =>
          have h := congrFun hxy i₁
          simp only [jwWord, ↓reduceIte] at h
          split_ifs at h <;> fin_cases a₁ <;> simp at h
      | inr q =>
          rcases q with ⟨⟨⟨i₂, j₂⟩, hij₂⟩, a₂, b₂⟩
          have hnonZ : ∀ (i j : Fin n) (hij : i < j) (a b : Fin 2) (r : Fin n),
              (jwWord n (Sum.inr (⟨(i, j), hij⟩, a, b)) r = 1 ∨
               jwWord n (Sum.inr (⟨(i, j), hij⟩, a, b)) r = 2) ↔ r = i ∨ r = j := by
            intro i j hij a b r
            simp only [jwWord]
            by_cases hri : r = i
            · subst hri; simp; fin_cases a <;> simp
            · by_cases hrj : r = j
              · subst hrj; simp [hri]; fin_cases b <;> simp
              · simp [hri, hrj]; split_ifs <;> simp
          have hmem_i₁ : i₁ = i₂ ∨ i₁ = j₂ := by
            rw [← hnonZ i₂ j₂ hij₂ a₂ b₂ i₁, ← hxy, hnonZ i₁ j₁ hij₁ a₁ b₁ i₁]
            exact Or.inl rfl
          have hmem_j₁ : j₁ = i₂ ∨ j₁ = j₂ := by
            rw [← hnonZ i₂ j₂ hij₂ a₂ b₂ j₁, ← hxy, hnonZ i₁ j₁ hij₁ a₁ b₁ j₁]
            exact Or.inr rfl
          have hmem_i₂ : i₂ = i₁ ∨ i₂ = j₁ := by
            rw [← hnonZ i₁ j₁ hij₁ a₁ b₁ i₂, hxy, hnonZ i₂ j₂ hij₂ a₂ b₂ i₂]
            exact Or.inl rfl
          have hi : i₁ = i₂ := by
            rcases hmem_i₁ with h | h
            · exact h
            · rcases hmem_i₂ with h' | h'
              · exact h'.symm
              · have hlt : i₁ < i₁ :=
                  calc i₁ < j₁ := hij₁
                    _ = i₂ := h'.symm
                    _ < j₂ := hij₂
                    _ = i₁ := h.symm
                exact absurd hlt (lt_irrefl _)
          have hj : j₁ = j₂ := by
            rcases hmem_j₁ with h | h
            · subst hi; exact absurd (h ▸ hij₁) (lt_irrefl _)
            · exact h
          subst hi; subst hj
          have ha : a₁ = a₂ := by
            have h := congrFun hxy i₁
            simp only [jwWord, ↓reduceIte] at h
            fin_cases a₁ <;> fin_cases a₂ <;> simp at h ⊢
          have hb : b₁ = b₂ := by
            have h := congrFun hxy j₁
            have hne : j₁ ≠ i₁ := ne_of_gt hij₁
            simp only [jwWord, hne, ↓reduceIte] at h
            fin_cases b₁ <;> fin_cases b₂ <;> simp at h ⊢
          subst ha; subst hb
          rfl

/-- Normalized HS-orthonormal Hermitian basis of the `n`-qubit matchgate DLA `i so(2n)`
(`dim = n(2n - 1)`, Section X Eqs. 96–97). -/
def jwBasis (n : ℕ) :
    Fin (Fintype.card (JWIdx n)) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun k =>
    (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
      pauliN (jwWord n ((Fintype.equivFin (JWIdx n)).symm k))

/-- **Section X Matchgate `so(2n)` Basis, Highest-Weight Purity, and Setup 1 Exact Variance (`c001`, `c003`)**:
For any `n ≥ 2`:
1. The `n(2n - 1)` Jordan–Wigner operators `jwBasis n` form an HS-orthonormal Hermitian basis
   of `i so(2n)`;
2. The highest-weight state `|0⟩⟨0|^{⊗ n}` has exact `so(2n)`-purity `n / 2^n`;
3. Setup 1's global observable `O = X_0 Z_1 ⋯ Z_{n-2} Y_{n-1}` lies in `i so(2n)` with exact
   `so(2n)`-purity `2^n`, yielding exact non-BP Theorem 1 variance `1 / (2n - 1)`. -/
theorem matchgate_so2n_basis_purity_and_setup1 {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card (JWIdx n) = n * (2 * n - 1)) ∧
    (∀ k, (jwBasis n k).IsHermitian) ∧
    (∀ k l, hsInner (jwBasis n k) (jwBasis n l) = if k = l then 1 else 0) ∧
    gPurity (jwBasis n) (zeroProjN n) = (n : ℝ) / (2 : ℝ) ^ n ∧
    (let p : UpperPair n := ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), by simp [Fin.lt_def]; omega⟩
     let O_setup1 := pauliN (jwWord n (Sum.inr (p, 0, 1)))
     gPurity (jwBasis n) O_setup1 = (2 : ℝ) ^ n ∧
     gPurity (jwBasis n) (zeroProjN n) * gPurity (jwBasis n) O_setup1 /
       ((Fintype.card (JWIdx n) : ℝ)) = 1 / (2 * (n : ℝ) - 1)) := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr h2n_pos
  have hsqrt_sq : (Real.sqrt ((2 : ℝ) ^ n)) ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (le_of_lt h2n_pos)
  have hBh : ∀ k, (jwBasis n k).IsHermitian := by
    intro k
    unfold jwBasis
    change ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • _ )ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (pauliN_isHermitian _).eq]
  have hBorth : ∀ k l, hsInner (jwBasis n k) (jwBasis n l) = if k = l then 1 else 0 := by
    intro k l
    unfold hsInner jwBasis
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    change (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * hsInner (pauliN _) (pauliN _)) = _
    rw [hsInner_pauliN]
    have hiff : jwWord n ((Fintype.equivFin (JWIdx n)).symm k) =
        jwWord n ((Fintype.equivFin (JWIdx n)).symm l) ↔ k = l := by
      rw [(jwWord_injective n).eq_iff, Equiv.apply_eq_iff_eq]
    by_cases hkl : k = l
    · rw [ite_eq_left hkl, ite_eq_left (hiff.mpr hkl)]
      have hcalc : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ n) =
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ ^ 2 * (2 : ℝ) ^ n : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hcalc, inv_pow, hsqrt_sq, inv_mul_cancel₀ (ne_of_gt h2n_pos)]
      simp
    · rw [ite_eq_right hkl, ite_eq_right (fun h => hkl (hiff.mp h))]
      simp
  have hpur_zero : gPurity (jwBasis n) (zeroProjN n) = (n : ℝ) / (2 : ℝ) ^ n := by
    unfold gPurity
    rw [← Equiv.sum_comp (Fintype.equivFin (JWIdx n))]
    have hterm : ∀ idx : JWIdx n,
        (hsInner (jwBasis n (Fintype.equivFin (JWIdx n) idx)) (zeroProjN n)).re ^ 2 =
          match idx with | Sum.inl _ => ((2 : ℝ) ^ n)⁻¹ | Sum.inr _ => 0 := by
      intro idx
      unfold hsInner jwBasis
      rw [Equiv.symm_apply_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      change ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        hsInner (pauliN (jwWord n idx)) (zeroProjN n)).re ^ 2 = _
      rw [hsInner_pauliN_zeroProjN]
      cases idx with
      | inl k =>
          have hall : ∀ i : Fin n, jwWord n (Sum.inl k) i = 0 ∨ jwWord n (Sum.inl k) i = 3 := by
            intro i; dsimp only [jwWord]; split_ifs <;> simp
          rw [ite_eq_left hall, mul_one, Complex.ofReal_re, inv_pow, hsqrt_sq]
      | inr p =>
          rcases p with ⟨⟨⟨i, j⟩, hij⟩, a, b⟩
          have hnot : ¬ ∀ r : Fin n, jwWord n (Sum.inr (⟨(i, j), hij⟩, a, b)) r = 0 ∨
              jwWord n (Sum.inr (⟨(i, j), hij⟩, a, b)) r = 3 := by
            intro hall
            have hi := hall i
            simp only [jwWord, ↓reduceIte] at hi
            fin_cases a <;> simp at hi
          rw [ite_eq_right hnot, mul_zero, Complex.zero_re, zero_pow (by norm_num : 2 ≠ 0)]
    simp_rw [hterm]
    rw [Fintype.sum_sum_type]
    simp [div_eq_mul_inv]
  refine ⟨card_jwIdx n, hBh, hBorth, hpur_zero, ?_⟩
  intro p O_setup1
  set idx0 : JWIdx n := Sum.inr (p, 0, 1)
  have hpur_O : gPurity (jwBasis n) O_setup1 = (2 : ℝ) ^ n := by
    unfold gPurity
    rw [← Equiv.sum_comp (Fintype.equivFin (JWIdx n))]
    rw [Finset.sum_eq_single idx0]
    · unfold hsInner jwBasis O_setup1
      rw [Equiv.symm_apply_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      change ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        hsInner (pauliN (jwWord n idx0)) (pauliN (jwWord n idx0))).re ^ 2 = _
      rw [hsInner_pauliN, ite_eq_left rfl]
      have hreal : ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ n).re =
          (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (2 : ℝ) ^ n := by
        have h : (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
        rw [h, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hreal, mul_pow, inv_pow, hsqrt_sq]
      field_simp [ne_of_gt h2n_pos]
    · intro idx _ hne
      unfold hsInner jwBasis O_setup1
      rw [Equiv.symm_apply_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      change ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        hsInner (pauliN (jwWord n idx)) (pauliN (jwWord n idx0))).re ^ 2 = 0
      rw [hsInner_pauliN, ite_eq_right (fun h => hne (jwWord_injective n h)),
        mul_zero, Complex.zero_re, zero_pow (by norm_num : 2 ≠ 0)]
    · intro h; exact absurd (Finset.mem_univ idx0) h
  refine ⟨hpur_O, ?_⟩
  rw [hpur_zero, hpur_O, card_jwIdx n]
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n1 : ((n * (2 * n - 1) : ℕ) : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    have hle : 1 ≤ 2 * n := by omega
    rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul]
    norm_num
  rw [h2n1]
  have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [ne_of_gt h2n_pos, hn_pos, h2n1_ne]

/-! ### Case 4: Corollary 2 (Cartan Weight States, Eqs. 28–31) & Spin-`S` Example (Eq. 26) -/

/-- **Corollary 2 (Section IV.F, Eqs. 28–31, `c001`, `c003`)**:
If an HS-orthonormal Hermitian basis `B : Fin d → Matrix A A ℂ` of `i g` partitions into a diagonal
Cartan subalgebra basis `h : Finset (Fin d)` and zero-diagonal root operators (`∀ j ∉ h, ∀ v, B j v v = 0`),
and `ρ = diagonal (fun v => (r v : ℂ))` is a weight state, then:
1. `gProj B ρ = ∑ j ∈ h, (∑ v, r v * (B j v v).re) • B j` (Eq. 29 / Eq. 62);
2. `gPurity B ρ = ∑ j ∈ h, (∑ v, r v * (B j v v).re)²` (Eq. 30);
3. For any `O ∈ hermSpan B`: `P_g(ρ) P_g(O) / d = Re Tr(O²) · ‖λ_ρ‖² / d` (Eq. 31). -/
theorem corollary2_cartan_weight_state_variance {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}
    (B : Fin d → Matrix A A ℂ) (hBh : ∀ j, (B j).IsHermitian)
    (hBorth : ∀ j k, hsInner (B j) (B k) = if j = k then 1 else 0)
    (hCartan : Finset (Fin d))
    (hRootZeroDiag : ∀ j : Fin d, j ∉ hCartan → ∀ v : A, B j v v = 0)
    (r : A → ℝ) :
    let ρ : Matrix A A ℂ := Matrix.diagonal (fun v => (r v : ℂ))
    let wt : Fin d → ℝ := fun j => ∑ v : A, r v * (B j v v).re
    gProj B ρ = ∑ j ∈ hCartan, ((wt j : ℝ) : ℂ) • B j ∧
    gPurity B ρ = ∑ j ∈ hCartan, (wt j) ^ 2 ∧
    (∀ O : Matrix A A ℂ, O ∈ hermSpan B →
      gPurity B ρ * gPurity B O / (d : ℝ) =
        (O * O).trace.re * (∑ j ∈ hCartan, (wt j) ^ 2) / (d : ℝ)) := by
  intro ρ wt
  have hinner_j : ∀ j : Fin d, (hsInner (B j) ρ).re = wt j := by
    intro j
    unfold hsInner ρ wt
    rw [(hBh j).eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_comm, Complex.re_ofReal_mul]
  have hroot0 : ∀ j : Fin d, j ∉ hCartan → wt j = 0 := by
    intro j hj
    dsimp only [wt]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hRootZeroDiag j hj v, Complex.zero_re, mul_zero]
  have hproj : gProj B ρ = ∑ j ∈ hCartan, ((wt j : ℝ) : ℂ) • B j := by
    unfold gProj
    simp_rw [hinner_j]
    symm
    refine Finset.sum_subset (Finset.subset_univ hCartan) fun j _ hj => ?_
    rw [hroot0 j hj]
    simp
  have hpur : gPurity B ρ = ∑ j ∈ hCartan, (wt j) ^ 2 := by
    unfold gPurity
    simp_rw [hinner_j]
    symm
    refine Finset.sum_subset (Finset.subset_univ hCartan) fun j _ hj => ?_
    rw [hroot0 j hj, zero_pow (by norm_num : 2 ≠ 0)]
  refine ⟨hproj, hpur, fun O hO => ?_⟩
  have hOh : O.IsHermitian := isHermitian_of_mem_hermSpan B hBh hBorth hO
  have hPO : gPurity B O = (O * O).trace.re := by
    rw [(lemma4_gPurity_eq_trace_and_bessel B hBh hBorth O hOh).1,
      gProj_eq_self_of_mem_hermSpan B hBorth hO]
  rw [hpur, hPO]
  ring

/-- **Spin-`S` `su(2)` Weight-State Variance Formula (Section IV.F, Eq. 26, `c003`)**:
For spin `S > 0`, `c_z = S(S + 1)(2S + 1) / 3`, weight `m`, `P_g(ρ) = m² / c_z`, `dim(su(2)) = 3`:
1. `P_g(ρ) · Tr(O²) / 3 = m² · Tr(O²) / (S(S + 1)(2S + 1))`;
2. For `O = S_z / S` (`Tr(O²) = c_z / S²`), the variance equals `m² / (3 S²)`. -/
theorem spinS_variance_formula {S m trO2 : ℝ} (hS : 0 < S) :
    let cz : ℝ := S * (S + 1) * (2 * S + 1) / 3
    (m ^ 2 / cz) * trO2 / 3 = m ^ 2 * trO2 / (S * (S + 1) * (2 * S + 1)) ∧
    (m ^ 2 / cz) * (cz / S ^ 2) / 3 = m ^ 2 / (3 * S ^ 2) := by
  intro cz
  have hcz : cz ≠ 0 := by dsimp only [cz]; positivity
  have hS1 : S * (S + 1) * (2 * S + 1) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · dsimp only [cz]; field_simp [hS1]
  · field_simp [hcz, ne_of_gt hS]

end CanonicalDLAs

/-! ## Section 5: Formal Asymptotics (`Asymptotics.IsBigO` & `Filter.Tendsto`) for Corollary 1 (`c004`) -/

section FormalAsymptotics

/-- Formal definition of a barren plateau (Section II.A, Eq. 4, p. 2):
`V(n) ∈ O(1 / b^n)` for some `b > 1`. -/
def HasBarrenPlateau (V : ℕ → ℝ) : Prop :=
  ∃ b : ℝ, 1 < b ∧ (fun n : ℕ => V n) =O[atTop] (fun n : ℕ => (b ^ n)⁻¹)

/-- **Formal Asymptotic Corollary 1 (`Asymptotics.IsBigO` & `Filter.Tendsto`, Eq. 65, `c004`)**:
For any sequence of simple DLAs with `0 ≤ Pρ n ≤ 1`, `0 ≤ PO n ≤ 2^n`, `1 ≤ dimG n`, and `b > 2`:
1. If `dimG ∈ Ω(b^n)` (i.e. `(fun n => b ^ n) =O[atTop] dimG`), then
   `Var =O[atTop] ((b/2)^n)⁻¹`, `HasBarrenPlateau Var`, and `Var → 0`;
2. If `1 / Pρ ∈ Ω(b^n)` (i.e. `Pρ =O[atTop] (b^n)⁻¹`), then
   `Var =O[atTop] ((b/2)^n)⁻¹`, `HasBarrenPlateau Var`, and `Var → 0`;
3. If `1 / PO ∈ Ω(b^n)` (i.e. `PO =O[atTop] (b^n)⁻¹`), then
   `Var =O[atTop] (b^n)⁻¹`, `HasBarrenPlateau Var`, and `Var → 0`. -/
theorem corollary1_asymptotic_isBigO_and_tendsto {Pρ PO dimG : ℕ → ℝ} {b : ℝ}
    (hPρ0 : ∀ n, 0 ≤ Pρ n) (hPρ1 : ∀ n, Pρ n ≤ 1)
    (hPO0 : ∀ n, 0 ≤ PO n) (hPO_ub : ∀ n, PO n ≤ (2 : ℝ) ^ n)
    (hdim : ∀ n, 1 ≤ dimG n) (hb : 2 < b) :
    let V : ℕ → ℝ := fun n => Pρ n * PO n / dimG n
    ((fun n : ℕ => b ^ n) =O[atTop] dimG →
      V =O[atTop] (fun n : ℕ => ((b / 2) ^ n)⁻¹) ∧
      HasBarrenPlateau V ∧
      Tendsto V atTop (nhds 0)) ∧
    (Pρ =O[atTop] (fun n : ℕ => (b ^ n)⁻¹) →
      V =O[atTop] (fun n : ℕ => ((b / 2) ^ n)⁻¹) ∧
      HasBarrenPlateau V ∧
      Tendsto V atTop (nhds 0)) ∧
    (PO =O[atTop] (fun n : ℕ => (b ^ n)⁻¹) →
      V =O[atTop] (fun n : ℕ => (b ^ n)⁻¹) ∧
      HasBarrenPlateau V ∧
      Tendsto V atTop (nhds 0)) := by
  intro V
  have hb0 : 0 < b := by linarith
  have hb2_gt1 : 1 < b / 2 := by linarith
  have hb1 : 1 < b := by linarith
  have hV_nonneg : ∀ n, 0 ≤ V n := fun n =>
    div_nonneg (mul_nonneg (hPρ0 n) (hPO0 n)) (by linarith [hdim n])
  have htend_of_bigO : ∀ {c : ℝ}, 1 < c → V =O[atTop] (fun n : ℕ => (c ^ n)⁻¹) →
      Tendsto V atTop (nhds 0) := by
    intro c hc hO
    have hinv_lt1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    have hinv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr (by linarith)
    have ht0 : Tendsto (fun n : ℕ => (c ^ n)⁻¹) atTop (nhds 0) := by
      simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt1
    exact hO.trans_tendsto ht0
  refine ⟨?_, ?_, ?_⟩
  · -- Channel 1: Expressiveness dimG ∈ Ω(b^n)
    intro hΩ
    rw [Asymptotics.isBigO_iff] at hΩ
    obtain ⟨C, hC⟩ := hΩ
    have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hbigO : V =O[atTop] (fun n : ℕ => ((b / 2) ^ n)⁻¹) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨max C 1, hC.mono fun n hn => ?_⟩
      have hdim_pos : 0 < dimG n := by linarith [hdim n]
      have hbn_pos : 0 < b ^ n := pow_pos hb0 n
      have hbn_le : b ^ n ≤ max C 1 * dimG n := by
        rw [Real.norm_of_nonneg (le_of_lt hbn_pos), Real.norm_of_nonneg (le_of_lt hdim_pos)] at hn
        exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (le_of_lt hdim_pos))
      have hbd : (1 / max C 1) * b ^ n ≤ dimG n := by
        rw [one_div, inv_mul_le_iff₀ hCpos]
        exact hbn_le
      have hbound := (corollary1_three_bp_sources n (hPρ0 n) (hPρ1 n) (hPO0 n) (hPO_ub n)
        (hdim n) (one_div_pos.mpr hCpos) hb).1 hbd
      rw [one_div_one_div] at hbound
      rw [Real.norm_of_nonneg (hV_nonneg n), Real.norm_of_nonneg (by positivity)]
      exact hbound
    exact ⟨hbigO, ⟨b / 2, hb2_gt1, hbigO⟩, htend_of_bigO hb2_gt1 hbigO⟩
  · -- Channel 2: Initial-state generalized entanglement 1 / Pρ ∈ Ω(b^n)
    intro hO
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨C, hC⟩ := hO
    have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hbigO : V =O[atTop] (fun n : ℕ => ((b / 2) ^ n)⁻¹) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨max C 1, hC.mono fun n hn => ?_⟩
      have hPρ_le : Pρ n ≤ (1 / (1 / max C 1)) * (b ^ n)⁻¹ := by
        rw [one_div_one_div]
        rw [Real.norm_of_nonneg (hPρ0 n), Real.norm_of_nonneg (by positivity)] at hn
        exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
      have hbound := (corollary1_three_bp_sources n (hPρ0 n) (hPρ1 n) (hPO0 n) (hPO_ub n)
        (hdim n) (one_div_pos.mpr hCpos) hb).2.1 hPρ_le
      rw [one_div_one_div] at hbound
      rw [Real.norm_of_nonneg (hV_nonneg n), Real.norm_of_nonneg (by positivity)]
      exact hbound
    exact ⟨hbigO, ⟨b / 2, hb2_gt1, hbigO⟩, htend_of_bigO hb2_gt1 hbigO⟩
  · -- Channel 3: Observable generalized nonlocality 1 / PO ∈ Ω(b^n)
    intro hO
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨C, hC⟩ := hO
    have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hbigO : V =O[atTop] (fun n : ℕ => (b ^ n)⁻¹) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨max C 1, hC.mono fun n hn => ?_⟩
      have hPO_le : PO n ≤ (1 / (1 / max C 1)) * (b ^ n)⁻¹ := by
        rw [one_div_one_div]
        rw [Real.norm_of_nonneg (hPO0 n), Real.norm_of_nonneg (by positivity)] at hn
        exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
      have hbound := (corollary1_three_bp_sources n (hPρ0 n) (hPρ1 n) (hPO0 n) (hPO_ub n)
        (hdim n) (one_div_pos.mpr hCpos) hb).2.2 hPO_le
      rw [one_div_one_div] at hbound
      rw [Real.norm_of_nonneg (hV_nonneg n), Real.norm_of_nonneg (by positivity)]
      exact hbound
    exact ⟨hbigO, ⟨b, hb1, hbigO⟩, htend_of_bigO hb1 hbigO⟩

/-- **Concrete `su(2^n)` Barren Plateau Theorem (Section IV.B(i), Eq. 14, `c004`)**:
For any sequence of `n`-qubit density matrices `ρ_n` (`Tr(ρ_n²) ≤ 1`) and observables `O_n`
(`Tr(O_n²) ≤ 2^n`), the exact Haar-`U(2^n)` variance exhibits a barren plateau in `O(2^(-n))`
and converges to `0` as `n → ∞`. -/
theorem su_2n_has_barren_plateau
    (V : ℕ → ℝ)
    (hV_nonneg : ∀ n, 0 ≤ V n)
    (hV_eq : ∀ n ≥ 1, V n ≤ (1 / ((4 : ℝ) ^ n - 1)) * (2 : ℝ) ^ n * 1) :
    V =O[atTop] (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) ∧
    HasBarrenPlateau V ∧
    Tendsto V atTop (nhds 0) := by
  have hbigO : V =O[atTop] (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 / 3, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    rw [Real.norm_of_nonneg (hV_nonneg n), Real.norm_of_nonneg (by positivity)]
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
        _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h34 : (3 / 4 : ℝ) * (4 : ℝ) ^ n ≤ (4 : ℝ) ^ n - 1 := by linarith
    have hden_pos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc V n
        ≤ (1 / ((4 : ℝ) ^ n - 1)) * (2 : ℝ) ^ n * 1 := hV_eq n hn
      _ = (2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1) := by ring
      _ ≤ (2 : ℝ) ^ n / ((3 / 4 : ℝ) * (4 : ℝ) ^ n) :=
            div_le_div_of_nonneg_left (le_of_lt h2n_pos) (by positivity) h34
      _ = (4 / 3 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
            rw [h4]; field_simp [ne_of_gt h2n_pos]
  refine ⟨hbigO, ⟨2, by norm_num, hbigO⟩, ?_⟩
  have ht0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact hbigO.trans_tendsto ht0

/-- **Absence of Barren Plateau for Matchgate `so(2n)` Setup 1 (Section X, `c004`)**:
The exact Setup 1 variance `V(n) = 1 / (2n - 1)` does NOT exhibit a barren plateau:
for every `b > 1`, `1 / (2n - 1) ∉ O(b^(-n))`. -/
theorem so_2n_setup1_no_barren_plateau :
    ¬ HasBarrenPlateau (fun n : ℕ => 1 / (2 * (n : ℝ) - 1)) := by
  rintro ⟨b, hb, hO⟩
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hlittle := isLittleO_pow_exp_pos_mul_atTop 1 hlog
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) / Real.exp (Real.log b * (n : ℝ)))) atTop (nhds 0) := by
    have h1 := hlittle.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, pow_one] using h1
  have hpos : (0 : ℝ) < 1 / (2 * (max C 1) + 1) := by positivity
  have hev := (hlim.eventually (gt_mem_nhds hpos)).and (Filter.eventually_atTop.mpr ⟨max N₀ 1, fun _ h => h⟩)
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  have hn_ge1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn2
  have hn_geN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn2
  have hbound := hN₀ n hn_geN
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    linarith
  have hbn_eq : Real.exp (Real.log b * (n : ℝ)) = b ^ n := by
    rw [← Real.rpow_def_of_pos (by linarith : 0 < b), Real.rpow_natCast]
  rw [hbn_eq] at hn1
  have hbn_pos : 0 < b ^ n := pow_pos (by linarith) n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hstep1 : b ^ n ≤ max C 1 * (2 * (n : ℝ) - 1) := by
    have h1 : 1 / (2 * (n : ℝ) - 1) ≤ max C 1 * (b ^ n)⁻¹ :=
      hbound.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
    rw [one_div, inv_le_iff_one_le_mul₀ h2n1_pos] at h1
    have h2 : b ^ n * 1 ≤ b ^ n * (max C 1 * (b ^ n)⁻¹ * (2 * (n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hbn_pos)
    have h3 : b ^ n * (max C 1 * (b ^ n)⁻¹ * (2 * (n : ℝ) - 1)) = max C 1 * (2 * (n : ℝ) - 1) := by
      field_simp [ne_of_gt hbn_pos]
    linarith
  have hstep2 : (n : ℝ) * (2 * max C 1 + 1) < b ^ n := by
    rw [div_lt_div_iff₀ hbn_pos (by positivity)] at hn1
    linarith
  have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  nlinarith

end FormalAsymptotics

/-! ## Section 4: Theorem 2, Lemmas 5–8, Unconditional Theorem 3, and Concrete Mixing Architectures (`c005`) -/

section SpectralGapAndTheorem2

open scoped ComplexOrder

variable {A N : Type*} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]

/-! ### 4A. Hilbert–Schmidt and Schatten Operator Norms, Matrix Hölder, and Density-Matrix Bounds -/

/-- Linear equivalence identifying `Matrix N N ℂ` with `EuclideanSpace ℂ (N × N)` so that
its Euclidean inner product and norm are the exact Hilbert–Schmidt inner product and norm. -/
def matToHS : Matrix N N ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (N × N) where
  toFun X := WithLp.toLp 2 (fun p : N × N => X p.1 p.2)
  invFun v := Matrix.of fun i j => v.ofLp (i, j)
  left_inv X := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' X Y := by ext ⟨i, j⟩; rfl
  map_smul' c X := by ext ⟨i, j⟩; rfl

theorem inner_matToHS (X Y : Matrix N N ℂ) :
    inner ℂ (matToHS X) (matToHS Y) = hsInner X Y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold hsInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.inner_apply, matToHS, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, starRingEnd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq N] in
theorem norm_matToHS_sq (X : Matrix N N ℂ) :
    ‖matToHS X‖ ^ 2 = hsNormSq X := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hsNormSq_eq_sum_norm_sq]
  rfl

omit [DecidableEq N] in
theorem norm_matToHS_eq_sqrt (X : Matrix N N ℂ) :
    ‖matToHS X‖ = Real.sqrt (hsNormSq X) := by
  rw [← norm_matToHS_sq, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq N] in
theorem norm_matToHS_conjTranspose (X : Matrix N N ℂ) :
    ‖matToHS Xᴴ‖ = ‖matToHS X‖ := by
  have hsq : ‖matToHS Xᴴ‖ ^ 2 = ‖matToHS X‖ ^ 2 := by
    rw [norm_matToHS_sq, norm_matToHS_sq, hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.conjTranspose_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_matToHS_adConj {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (X : Matrix N N ℂ) :
    ‖matToHS (adConj U X)‖ = ‖matToHS X‖ := by
  have hsq : ‖matToHS (adConj U X)‖ ^ 2 = ‖matToHS X‖ ^ 2 := by
    rw [norm_matToHS_sq, norm_matToHS_sq]
    change (hsInner (adConj U X) (adConj U X)).re = (hsInner X X).re
    rw [hsInner_adConj_both hU]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [DecidableEq N] in
theorem norm_matToHS_kronecker {M : Type*} [Fintype M] (X : Matrix N N ℂ) (Y : Matrix M M ℂ) :
    ‖matToHS (X ⊗ₖ Y)‖ = ‖matToHS X‖ * ‖matToHS Y‖ := by
  have hsq : ‖matToHS (X ⊗ₖ Y)‖ ^ 2 = (‖matToHS X‖ * ‖matToHS Y‖) ^ 2 := by
    rw [mul_pow, norm_matToHS_sq, norm_matToHS_sq, norm_matToHS_sq,
      hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq]
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, norm_mul, mul_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

theorem l2_opNorm_unitary [Nonempty N] {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) :
    ‖U‖ = 1 := by
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul : ‖U‖ * ‖U‖ = ‖(1 : Matrix N N ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h1]
  have hone : ‖(1 : Matrix N N ℂ)‖ = 1 := by
    have hdiag : (1 : Matrix N N ℂ) = Matrix.diagonal (fun _ : N => (1 : ℂ)) :=
      Matrix.diagonal_one.symm
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    have hne : (Finset.univ : Finset N).Nonempty := Finset.univ_nonempty
    have hpi : ‖(fun _ : N => (1 : ℂ))‖ = 1 := by
      rw [pi_norm_const]
      norm_num
    exact hpi
  rw [hone] at hmul
  have hsq : ‖U‖ ^ 2 = 1 ^ 2 := by nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem l2_opNorm_adConj {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (X : Matrix N N ℂ) :
    ‖adConj U X‖ = ‖X‖ := by
  by_cases hne : Nonempty N
  · have hU1 : ‖U‖ = 1 := l2_opNorm_unitary hU
    have hUh1 : ‖Uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hU1]
    have hle1 : ‖adConj U X‖ ≤ ‖X‖ := by
      unfold adConj
      calc ‖U * X * Uᴴ‖ ≤ ‖U * X‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖U‖ * ‖X‖ * ‖Uᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ = ‖X‖ := by rw [hU1, hUh1]; ring
    have hback : adConj Uᴴ (adConj U X) = X := by
      have h1 : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
      unfold adConj
      rw [Matrix.conjTranspose_conjTranspose]
      calc Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp [Matrix.mul_assoc]
        _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    have hle2 : ‖X‖ ≤ ‖adConj U X‖ := by
      conv_lhs => rw [← hback]
      unfold adConj
      rw [Matrix.conjTranspose_conjTranspose]
      calc ‖Uᴴ * (U * X * Uᴴ) * U‖ ≤ ‖Uᴴ * (U * X * Uᴴ)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Uᴴ‖ * ‖U * X * Uᴴ‖ * ‖U‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ = ‖U * X * Uᴴ‖ := by rw [hU1, hUh1]; ring
    exact le_antisymm hle1 hle2
  · have hzero : adConj U X = X := by
      ext i; exact False.elim (hne ⟨i⟩)
    rw [hzero]

theorem l2_opNorm_le_norm_matToHS (X : Matrix N N ℂ) :
    ‖X‖ ≤ ‖matToHS X‖ := by
  have hsq : ‖X‖ ^ 2 ≤ ‖matToHS X‖ ^ 2 := by
    rw [norm_matToHS_sq]
    exact l2_opNorm_sq_le_hsNormSq X
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_matToHS_le_sqrt_card_mul_l2_opNorm (X : Matrix N N ℂ) :
    ‖matToHS X‖ ≤ Real.sqrt (Fintype.card N : ℝ) * ‖X‖ := by
  have hsq : ‖matToHS X‖ ^ 2 ≤ (Real.sqrt (Fintype.card N : ℝ) * ‖X‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_matToHS_sq, hsNormSq_eq_sum_norm_sq,
      Finset.sum_comm]
    have hcol : ∀ j : N, (∑ i : N, ‖X i j‖ ^ 2) ≤ ‖X‖ ^ 2 := by
      intro j
      let ej : EuclideanSpace ℂ N := EuclideanSpace.single j (1 : ℂ)
      have hej_norm : ‖ej‖ = 1 := by
        simp [ej]
      have hvec : Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) X ej =
          WithLp.toLp 2 (fun i : N => X i j) := by
        ext i
        simp only [Matrix.ofLp_toEuclideanCLM, ej, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]
        · intro k _ hkj
          have h0 : (EuclideanSpace.single j (1 : ℂ)).ofLp k = 0 := by
            simp [EuclideanSpace.single, hkj]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hle : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) X ej‖ ≤ ‖X‖ := by
        have := (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) X).le_opNorm ej
        rwa [Matrix.l2_opNorm_toEuclideanCLM, hej_norm, mul_one] at this
      have hnorm_sq : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) X ej‖ ^ 2 = ∑ i : N, ‖X i j‖ ^ 2 := by
        rw [hvec, EuclideanSpace.norm_sq_eq]
      rw [← hnorm_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    calc ∑ j : N, ∑ i : N, ‖X i j‖ ^ 2
        ≤ ∑ _j : N, ‖X‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = (Fintype.card N : ℝ) * ‖X‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Hilbert–Schmidt linear operator conjugate `matToHS ∘ Φ ∘ matToHS⁻¹` as a continuous linear
endomorphism of `EuclideanSpace ℂ (N × N)`. -/
def toHSCLM (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    EuclideanSpace ℂ (N × N) →L[ℂ] EuclideanSpace ℂ (N × N) :=
  ((matToHS (N := N)).toLinearMap.comp (Φ.comp (matToHS (N := N)).symm.toLinearMap)).toContinuousLinearMap

/-- Induced Hilbert–Schmidt (`2 → 2`) superoperator norm `‖Φ‖_{2 → 2} = sup_{X ≠ 0} ‖Φ(X)‖_2 / ‖X‖_2`. -/
def hsOpNorm (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) : ℝ :=
  ‖toHSCLM Φ‖

/-- Induced Schatten `∞ → ∞` superoperator norm `‖Φ‖_{∞ → ∞} = sup_{X ≠ 0} ‖Φ(X)‖_∞ / ‖X‖_∞`
(Eqs. 19 & 67 of `LieBarren23`). -/
def schattenInfOpNorm (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) : ℝ :=
  ‖Φ.toContinuousLinearMap‖

omit [DecidableEq N] in
theorem toHSCLM_apply (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (X : Matrix N N ℂ) :
    toHSCLM Φ (matToHS X) = matToHS (Φ X) := by
  simp [toHSCLM]

omit [DecidableEq N] in
theorem toHSCLM_comp (Φ Ψ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    toHSCLM (Φ.comp Ψ) = (toHSCLM Φ).comp (toHSCLM Ψ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = matToHS ((matToHS (N := N)).symm v) := ((matToHS (N := N)).apply_symm_apply v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp [toHSCLM]

omit [DecidableEq N] in
theorem toHSCLM_pow (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (L : ℕ) :
    toHSCLM (Φ ^ L) = (toHSCLM Φ) ^ L := by
  induction L with
  | zero =>
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = matToHS ((matToHS (N := N)).symm v) := ((matToHS (N := N)).apply_symm_apply v).symm
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp [toHSCLM]
  | succ k ih =>
      rw [pow_succ, pow_succ]
      change toHSCLM ((Φ ^ k).comp Φ) = (toHSCLM Φ) ^ k * toHSCLM Φ
      rw [toHSCLM_comp, ih]
      rfl

omit [DecidableEq N] in
theorem hsOpNorm_nonneg (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) : 0 ≤ hsOpNorm Φ :=
  norm_nonneg _

theorem schattenInfOpNorm_nonneg (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) : 0 ≤ schattenInfOpNorm Φ :=
  norm_nonneg _

omit [DecidableEq N] in
theorem norm_matToHS_apply_le (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (X : Matrix N N ℂ) :
    ‖matToHS (Φ X)‖ ≤ hsOpNorm Φ * ‖matToHS X‖ := by
  rw [← toHSCLM_apply]
  exact (toHSCLM Φ).le_opNorm (matToHS X)

omit [DecidableEq N] in
theorem hsOpNorm_le_iff (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) {C : ℝ} (hC : 0 ≤ C) :
    hsOpNorm Φ ≤ C ↔ ∀ X : Matrix N N ℂ, ‖matToHS (Φ X)‖ ≤ C * ‖matToHS X‖ := by
  constructor
  · intro h X
    exact (norm_matToHS_apply_le Φ X).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
    have hv := h ((matToHS (N := N)).symm v)
    simpa [toHSCLM] using hv

theorem l2_opNorm_apply_le (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (X : Matrix N N ℂ) :
    ‖Φ X‖ ≤ schattenInfOpNorm Φ * ‖X‖ :=
  Φ.toContinuousLinearMap.le_opNorm X

theorem schattenInfOpNorm_le_iff (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) {C : ℝ} (hC : 0 ≤ C) :
    schattenInfOpNorm Φ ≤ C ↔ ∀ X : Matrix N N ℂ, ‖Φ X‖ ≤ C * ‖X‖ := by
  constructor
  · intro h X
    exact (l2_opNorm_apply_le Φ X).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    exact ContinuousLinearMap.opNorm_le_bound _ hC h

omit [DecidableEq N] in
theorem hsOpNorm_comp_le (Φ Ψ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    hsOpNorm (Φ.comp Ψ) ≤ hsOpNorm Φ * hsOpNorm Ψ := by
  unfold hsOpNorm
  rw [toHSCLM_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem schattenInfOpNorm_comp_le (Φ Ψ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    schattenInfOpNorm (Φ.comp Ψ) ≤ schattenInfOpNorm Φ * schattenInfOpNorm Ψ := by
  refine (schattenInfOpNorm_le_iff _ (mul_nonneg (schattenInfOpNorm_nonneg _)
    (schattenInfOpNorm_nonneg _))).mpr fun X => ?_
  calc ‖Φ (Ψ X)‖ ≤ schattenInfOpNorm Φ * ‖Ψ X‖ := l2_opNorm_apply_le Φ (Ψ X)
    _ ≤ schattenInfOpNorm Φ * (schattenInfOpNorm Ψ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_apply_le Ψ X) (schattenInfOpNorm_nonneg Φ)
    _ = (schattenInfOpNorm Φ * schattenInfOpNorm Ψ) * ‖X‖ := by ring

omit [DecidableEq N] in
theorem hsOpNorm_pow_le (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    ∀ L : ℕ, 1 ≤ L → hsOpNorm (Φ ^ L) ≤ (hsOpNorm Φ) ^ L
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := hsOpNorm_pow_le Φ (k + 1) (by omega)
      rw [pow_succ, pow_succ]
      change hsOpNorm ((Φ ^ (k + 1)).comp Φ) ≤ (hsOpNorm Φ) ^ (k + 1) * hsOpNorm Φ
      exact (hsOpNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ih (hsOpNorm_nonneg _))

theorem schattenInfOpNorm_pow_le (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    ∀ L : ℕ, 1 ≤ L → schattenInfOpNorm (Φ ^ L) ≤ (schattenInfOpNorm Φ) ^ L
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := schattenInfOpNorm_pow_le Φ (k + 1) (by omega)
      rw [pow_succ, pow_succ]
      change schattenInfOpNorm ((Φ ^ (k + 1)).comp Φ) ≤
        (schattenInfOpNorm Φ) ^ (k + 1) * schattenInfOpNorm Φ
      exact (schattenInfOpNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (schattenInfOpNorm_nonneg _))

theorem schattenInfOpNorm_le_sqrt_card_mul_hsOpNorm (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    schattenInfOpNorm Φ ≤ Real.sqrt (Fintype.card N : ℝ) * hsOpNorm Φ := by
  refine (schattenInfOpNorm_le_iff Φ (mul_nonneg (Real.sqrt_nonneg _) (hsOpNorm_nonneg _))).mpr fun X => ?_
  calc ‖Φ X‖ ≤ ‖matToHS (Φ X)‖ := l2_opNorm_le_norm_matToHS (Φ X)
    _ ≤ hsOpNorm Φ * ‖matToHS X‖ := norm_matToHS_apply_le Φ X
    _ ≤ hsOpNorm Φ * (Real.sqrt (Fintype.card N : ℝ) * ‖X‖) :=
        mul_le_mul_of_nonneg_left (norm_matToHS_le_sqrt_card_mul_l2_opNorm X) (hsOpNorm_nonneg _)
    _ = Real.sqrt (Fintype.card N : ℝ) * hsOpNorm Φ * ‖X‖ := by ring

theorem hsOpNorm_le_sqrt_card_mul_schattenInfOpNorm (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    hsOpNorm Φ ≤ Real.sqrt (Fintype.card N : ℝ) * schattenInfOpNorm Φ := by
  refine (hsOpNorm_le_iff Φ (mul_nonneg (Real.sqrt_nonneg _) (schattenInfOpNorm_nonneg _))).mpr fun X => ?_
  calc ‖matToHS (Φ X)‖ ≤ Real.sqrt (Fintype.card N : ℝ) * ‖Φ X‖ :=
        norm_matToHS_le_sqrt_card_mul_l2_opNorm (Φ X)
    _ ≤ Real.sqrt (Fintype.card N : ℝ) * (schattenInfOpNorm Φ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_apply_le Φ X) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card N : ℝ) * (schattenInfOpNorm Φ * ‖matToHS X‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (l2_opNorm_le_norm_matToHS X) (schattenInfOpNorm_nonneg _))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card N : ℝ) * schattenInfOpNorm Φ * ‖matToHS X‖ := by ring

/-- Exact spectral characterization of HS-self-adjoint superoperators:
if `Φ` is HS-self-adjoint, then for every `L ≥ 1`,
`hsOpNorm (Φ ^ L) = (hsOpNorm Φ) ^ L`, and when `Nonempty N`, `hsOpNorm Φ` is achieved by
a real eigenvalue `ev : ℝ` with a unit eigenvector `X` (`‖matToHS X‖ = 1`, `Φ X = (ev : ℂ) • X`). -/
theorem hsOpNorm_pow_eq_of_isSymmetric (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (hSymm : ∀ X Y : Matrix N N ℂ, hsInner (Φ X) Y = hsInner X (Φ Y)) :
    (∀ L : ℕ, 1 ≤ L → hsOpNorm (Φ ^ L) = (hsOpNorm Φ) ^ L) ∧
    (Nonempty N →
      ∃ (X : Matrix N N ℂ) (ev : ℝ),
        ‖matToHS X‖ = 1 ∧ Φ X = (ev : ℂ) • X ∧ hsOpNorm Φ = |ev|) := by
  let T : EuclideanSpace ℂ (N × N) →ₗ[ℂ] EuclideanSpace ℂ (N × N) := (toHSCLM Φ : _ →ₗ[ℂ] _)
  have hTsymm : T.IsSymmetric := by
    intro u v
    have hu : u = matToHS ((matToHS (N := N)).symm u) := ((matToHS (N := N)).apply_symm_apply u).symm
    have hv : v = matToHS ((matToHS (N := N)).symm v) := ((matToHS (N := N)).apply_symm_apply v).symm
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    change inner ℂ (toHSCLM Φ (matToHS _)) (matToHS _) = inner ℂ (matToHS _) (toHSCLM Φ (matToHS _))
    rw [toHSCLM_apply, toHSCLM_apply, inner_matToHS, inner_matToHS]
    exact hSymm _ _
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (N × N)) = Fintype.card (N × N) :=
    finrank_euclideanSpace
  let e := hTsymm.eigenvectorBasis hfin
  let ev : Fin (Fintype.card (N × N)) → ℝ := hTsymm.eigenvalues hfin
  have hpow_repr : ∀ (L : ℕ) (v : EuclideanSpace ℂ (N × N)) (i : Fin (Fintype.card (N × N))),
      e.repr (((toHSCLM Φ) ^ L) v) i = ((ev i : ℂ) ^ L) * e.repr v i := by
    intro L
    induction L with
    | zero => intro v i; simp
    | succ k ih =>
        intro v i
        rw [pow_succ']
        change e.repr (T (((toHSCLM Φ) ^ k) v)) i = _
        rw [hTsymm.eigenvectorBasis_apply_self_apply hfin, ih, pow_succ']
        change (ev i : ℂ) * ((ev i : ℂ) ^ k * e.repr v i) = ((ev i : ℂ) * (ev i : ℂ) ^ k) * e.repr v i
        ring
  have hpow_eig : ∀ (L : ℕ) (i : Fin (Fintype.card (N × N))),
      ((toHSCLM Φ) ^ L) (e i) = ((ev i : ℂ) ^ L) • e i := by
    intro L
    induction L with
    | zero => intro i; simp
    | succ k ih =>
        intro i
        rw [pow_succ']
        change T (((toHSCLM Φ) ^ k) (e i)) = _
        rw [ih, map_smul, hTsymm.apply_eigenvectorBasis hfin i, smul_smul, pow_succ']
        change ((ev i : ℂ) ^ k * (ev i : ℂ)) • e i = ((ev i : ℂ) * (ev i : ℂ) ^ k) • e i
        congr 1; ring
  by_cases hne : Nonempty N
  · have : Nonempty (Fin (Fintype.card (N × N))) := by
      have hpos : 0 < Fintype.card (N × N) := Fintype.card_pos
      exact Fin.pos_iff_nonempty.mp hpos
    let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |ev i|)
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨i₀⟩ := ‹Nonempty (Fin (Fintype.card (N × N)))›
      exact le_trans (abs_nonneg (ev i₀)) (Finset.le_sup' (f := fun i => |ev i|) (Finset.mem_univ i₀))
    have hM_exists : ∃ i₀ : Fin (Fintype.card (N × N)), |ev i₀| = M := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |ev i|)
      exact ⟨i₀, hi₀.symm⟩
    have hpow_norm : ∀ L : ℕ, 1 ≤ L → hsOpNorm (Φ ^ L) = M ^ L := by
      intro L hL
      unfold hsOpNorm
      rw [toHSCLM_pow]
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hM_nonneg L) fun v => ?_
        have hsq : ‖((toHSCLM Φ) ^ L) v‖ ^ 2 ≤ (M ^ L * ‖v‖) ^ 2 := by
          rw [mul_pow, ← e.repr.norm_map (((toHSCLM Φ) ^ L) v), ← e.repr.norm_map v,
            EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hpow_repr L v i, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          have hle : |ev i| ≤ M := Finset.le_sup' (f := fun j => |ev j|) (Finset.mem_univ i)
          have hpow_le : (|ev i| ^ L) ^ 2 ≤ (M ^ L) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _)
              (pow_le_pow_left₀ (abs_nonneg _) hle L) 2
          exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hM_nonneg L) (norm_nonneg _))).mp hsq
      · obtain ⟨i₀, hi₀⟩ := hM_exists
        have hle := ((toHSCLM Φ) ^ L).le_opNorm (e i₀)
        rw [hpow_eig L i₀, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hi₀,
          e.orthonormal.1 i₀, mul_one, mul_one] at hle
        exact hle
    have h1 : hsOpNorm Φ = M := by
      have := hpow_norm 1 le_rfl
      simpa using this
    refine ⟨fun L hL => by rw [hpow_norm L hL, h1], fun _ => ?_⟩
    obtain ⟨i₀, hi₀⟩ := hM_exists
    let X₀ : Matrix N N ℂ := (matToHS (N := N)).symm (e i₀)
    refine ⟨X₀, ev i₀, ?_, ?_, ?_⟩
    · simp only [X₀, LinearEquiv.apply_symm_apply]
      exact e.orthonormal.1 i₀
    · apply (matToHS (N := N)).injective
      rw [← toHSCLM_apply]
      simp only [X₀, LinearEquiv.apply_symm_apply, map_smul]
      exact hTsymm.apply_eigenvectorBasis hfin i₀
    · rw [h1, hi₀]
  · refine ⟨fun L hL => ?_, fun h => False.elim (hne h)⟩
    have hzero : ∀ Ψ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ, hsOpNorm Ψ = 0 := by
      intro Ψ
      refine le_antisymm ?_ (hsOpNorm_nonneg _)
      rw [hsOpNorm_le_iff Ψ le_rfl]
      intro X
      have hX : Ψ X = 0 := by ext i; exact False.elim (hne ⟨i⟩)
      rw [hX, map_zero, norm_zero, zero_mul]
    rw [hzero (Φ ^ L), hzero Φ, zero_pow (by omega)]

/-- Hermitian Schatten 1-norm (trace norm) `‖O‖₁ = ∑_i |λ_i(O)|` via spectral decomposition. -/
def schattenOneNormHerm {O : Matrix N N ℂ} (hO : O.IsHermitian) : ℝ :=
  ∑ i : N, |hO.eigenvalues i|

theorem schattenOneNormHerm_nonneg {O : Matrix N N ℂ} (hO : O.IsHermitian) :
    0 ≤ schattenOneNormHerm hO :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Entry bound: for any matrix `B : Matrix N N ℂ` and index `i : N`, `‖B i i‖ ≤ ‖B‖`. -/
theorem norm_diag_le_l2_opNorm (B : Matrix N N ℂ) (i : N) :
    ‖B i i‖ ≤ ‖B‖ := by
  let ei : EuclideanSpace ℂ N := EuclideanSpace.single i (1 : ℂ)
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hinner : inner ℂ ei (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) B ei) = B i i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp only [Matrix.ofLp_toEuclideanCLM, ei, RCLike.inner_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro k _ hki
        have h0 : (EuclideanSpace.single i (1 : ℂ)).ofLp k = 0 := by
          simp [EuclideanSpace.single, hki]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hki
      simp [ei, hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  calc ‖B i i‖ = ‖inner ℂ ei (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) B ei)‖ := by rw [hinner]
    _ ≤ ‖ei‖ * ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) B ei‖ := norm_inner_le_norm _ _
    _ ≤ ‖ei‖ * (‖B‖ * ‖ei‖) := by
        gcongr
        have := (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) B).le_opNorm ei
        rwa [Matrix.l2_opNorm_toEuclideanCLM] at this
    _ = ‖B‖ := by rw [hei]; ring

/-- **Matrix Hölder Inequality (`∞`–`1` duality)**:
for any complex matrix `A` and Hermitian matrix `O`, `‖Tr(A O)‖ ≤ ‖A‖_∞ · ‖O‖₁`. -/
theorem norm_trace_mul_le_l2_opNorm_mul_schattenOneNormHerm (A : Matrix N N ℂ)
    {O : Matrix N N ℂ} (hO : O.IsHermitian) :
    ‖(A * O).trace‖ ≤ ‖A‖ * schattenOneNormHerm hO := by
  let U : Matrix N N ℂ := (hO.eigenvectorUnitary : Matrix N N ℂ)
  let D : Matrix N N ℂ := Matrix.diagonal (fun i : N => (hO.eigenvalues i : ℂ))
  have hspec : O = U * D * Uᴴ := by
    have h := hO.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have htr : (A * O).trace = (adConj Uᴴ A * D).trace := by
    rw [hspec]
    unfold adConj
    rw [Matrix.conjTranspose_conjTranspose]
    calc (A * (U * D * Uᴴ)).trace
        = ((A * U * D) * Uᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Uᴴ * (A * U * D)).trace := Matrix.trace_mul_comm _ _
      _ = (Uᴴ * A * U * D).trace := by simp [Matrix.mul_assoc]
  have htr_sum : (adConj Uᴴ A * D).trace =
      ∑ i : N, (adConj Uᴴ A) i i * (hO.eigenvalues i : ℂ) := by
    simp [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  have hUh_mem : Uᴴ ∈ Matrix.unitaryGroup N ℂ := by
    have h := hO.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff] at h ⊢
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hO.eigenvectorUnitary.2
  rw [htr, htr_sum]
  calc ‖∑ i : N, (adConj Uᴴ A) i i * (hO.eigenvalues i : ℂ)‖
      ≤ ∑ i : N, ‖(adConj Uᴴ A) i i * (hO.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : N, ‖(adConj Uᴴ A) i i‖ * |hO.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : N, ‖adConj Uᴴ A‖ * |hO.eigenvalues i| :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (norm_diag_le_l2_opNorm _ i) (abs_nonneg _)
    _ = ‖A‖ * schattenOneNormHerm hO := by
        rw [l2_opNorm_adConj hUh_mem, ← Finset.mul_sum]; rfl

/-- **Two-copy Matrix Hölder Inequality**:
for any two-copy matrix `A` and Hermitian `O`, `‖Tr(A (O ⊗ O))‖ ≤ ‖A‖_∞ · ‖O‖₁²`. -/
theorem norm_trace_mul_kronecker_le (A : Matrix (N × N) (N × N) ℂ)
    {O : Matrix N N ℂ} (hO : O.IsHermitian) :
    ‖(A * (O ⊗ₖ O)).trace‖ ≤ ‖A‖ * (schattenOneNormHerm hO) ^ 2 := by
  let U : Matrix N N ℂ := (hO.eigenvectorUnitary : Matrix N N ℂ)
  let D : Matrix N N ℂ := Matrix.diagonal (fun i : N => (hO.eigenvalues i : ℂ))
  have hspec : O = U * D * Uᴴ := by
    have h := hO.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  let UU : Matrix (N × N) (N × N) ℂ := U ⊗ₖ U
  let DD : Matrix (N × N) (N × N) ℂ :=
    Matrix.diagonal (fun p : N × N => ((hO.eigenvalues p.1 * hO.eigenvalues p.2 : ℝ) : ℂ))
  have hDD_eq : D ⊗ₖ D = DD := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [D, DD, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
    · subst h1; subst h2; simp
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hspec2 : O ⊗ₖ O = UU * DD * UUᴴ := by
    rw [hspec, ← hDD_eq]
    simp only [UU, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have htr : (A * (O ⊗ₖ O)).trace = (adConj UUᴴ A * DD).trace := by
    rw [hspec2]
    unfold adConj
    rw [Matrix.conjTranspose_conjTranspose]
    calc (A * (UU * DD * UUᴴ)).trace
        = ((A * UU * DD) * UUᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (UUᴴ * (A * UU * DD)).trace := Matrix.trace_mul_comm _ _
      _ = (UUᴴ * A * UU * DD).trace := by simp [Matrix.mul_assoc]
  have hUU_mem : UU ∈ Matrix.unitaryGroup (N × N) ℂ :=
    Matrix.kronecker_mem_unitary hO.eigenvectorUnitary.2 hO.eigenvectorUnitary.2
  have hUUh_mem : UUᴴ ∈ Matrix.unitaryGroup (N × N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUU_mem
  have htr_sum : (adConj UUᴴ A * DD).trace =
      ∑ p : N × N, (adConj UUᴴ A) p p * ((hO.eigenvalues p.1 * hO.eigenvalues p.2 : ℝ) : ℂ) := by
    simp [DD, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr, htr_sum]
  calc ‖∑ p : N × N, (adConj UUᴴ A) p p * ((hO.eigenvalues p.1 * hO.eigenvalues p.2 : ℝ) : ℂ)‖
      ≤ ∑ p : N × N, ‖(adConj UUᴴ A) p p * ((hO.eigenvalues p.1 * hO.eigenvalues p.2 : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ p : N × N, ‖(adConj UUᴴ A) p p‖ * |hO.eigenvalues p.1 * hO.eigenvalues p.2| := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ p : N × N, ‖adConj UUᴴ A‖ * (|hO.eigenvalues p.1| * |hO.eigenvalues p.2|) :=
        Finset.sum_le_sum fun p _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (norm_diag_le_l2_opNorm _ p) (by positivity)
    _ = ‖A‖ * (schattenOneNormHerm hO) ^ 2 := by
        rw [l2_opNorm_adConj hUUh_mem, ← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        unfold schattenOneNormHerm
        rw [pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

/-- **`t`-copy Matrix Hölder Inequality (used in Remark 1 Eq. 95)**:
for any `t`-copy matrix `A` and Hermitian `O`, `‖Tr(A O^{⊗ t})‖ ≤ ‖A‖_∞ · ‖O‖₁^t`. -/
theorem norm_trace_mul_tensorPowMat_le {t : ℕ} (A : Matrix (Fin t → N) (Fin t → N) ℂ)
    {O : Matrix N N ℂ} (hO : O.IsHermitian) :
    ‖(A * tensorPowMat O t).trace‖ ≤ ‖A‖ * (schattenOneNormHerm hO) ^ t := by
  let U : Matrix N N ℂ := (hO.eigenvectorUnitary : Matrix N N ℂ)
  let D : Matrix N N ℂ := Matrix.diagonal (fun i : N => (hO.eigenvalues i : ℂ))
  have hspec : O = U * D * Uᴴ := by
    have h := hO.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  let Ut : Matrix (Fin t → N) (Fin t → N) ℂ := tensorPowMat U t
  let Dt : Matrix (Fin t → N) (Fin t → N) ℂ :=
    Matrix.diagonal (fun f : Fin t → N => ((∏ r : Fin t, hO.eigenvalues (f r) : ℝ) : ℂ))
  have hDt_eq : tensorPowMat D t = Dt := by
    ext f g
    simp only [tensorPowMat, Matrix.of_apply, D, Dt, Matrix.diagonal_apply]
    by_cases hfg : f = g
    · subst hfg; simp
    · rw [ite_eq_right hfg]
      have hex : ∃ r : Fin t, f r ≠ g r := by
        by_contra hall; push Not at hall; exact hfg (funext hall)
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  have hspect : tensorPowMat O t = Ut * Dt * Utᴴ := by
    rw [hspec, ← hDt_eq]
    simp only [Ut, tensorPowMat_conjTranspose, ← tensorPowMat_mul]
  have htr : (A * tensorPowMat O t).trace = (adConj Utᴴ A * Dt).trace := by
    rw [hspect]
    unfold adConj
    rw [Matrix.conjTranspose_conjTranspose]
    calc (A * (Ut * Dt * Utᴴ)).trace
        = ((A * Ut * Dt) * Utᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Utᴴ * (A * Ut * Dt)).trace := Matrix.trace_mul_comm _ _
      _ = (Utᴴ * A * Ut * Dt).trace := by simp [Matrix.mul_assoc]
  have hUt_mem : Ut ∈ Matrix.unitaryGroup (Fin t → N) ℂ :=
    tensorPowMat_mem_unitaryGroup hO.eigenvectorUnitary.2 t
  have hUth_mem : Utᴴ ∈ Matrix.unitaryGroup (Fin t → N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUt_mem
  have htr_sum : (adConj Utᴴ A * Dt).trace =
      ∑ f : Fin t → N, (adConj Utᴴ A) f f * ((∏ r : Fin t, hO.eigenvalues (f r) : ℝ) : ℂ) := by
    simp [Dt, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr, htr_sum]
  calc ‖∑ f : Fin t → N, (adConj Utᴴ A) f f * ((∏ r : Fin t, hO.eigenvalues (f r) : ℝ) : ℂ)‖
      ≤ ∑ f : Fin t → N, ‖(adConj Utᴴ A) f f * ((∏ r : Fin t, hO.eigenvalues (f r) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ f : Fin t → N, ‖(adConj Utᴴ A) f f‖ * ∏ r : Fin t, |hO.eigenvalues (f r)| := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    _ ≤ ∑ f : Fin t → N, ‖adConj Utᴴ A‖ * ∏ r : Fin t, |hO.eigenvalues (f r)| :=
        Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_right (norm_diag_le_l2_opNorm _ f)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = ‖A‖ * (schattenOneNormHerm hO) ^ t := by
        rw [l2_opNorm_adConj hUth_mem, ← Finset.mul_sum]
        congr 1
        rw [← Fintype.prod_sum (fun (_ : Fin t) (i : N) => |hO.eigenvalues i|)]
        simp [schattenOneNormHerm]

/-- Hilbert–Schmidt Cauchy–Schwarz inequality for `Tr(A B)`. -/
theorem norm_trace_mul_le_hs (A B : Matrix N N ℂ) :
    ‖(A * B).trace‖ ≤ ‖matToHS A‖ * ‖matToHS B‖ := by
  have htr : (A * B).trace = inner ℂ (matToHS Aᴴ) (matToHS B) := by
    rw [inner_matToHS]
    unfold hsInner
    rw [Matrix.conjTranspose_conjTranspose]
  rw [htr]
  calc ‖inner ℂ (matToHS Aᴴ) (matToHS B)‖
      ≤ ‖matToHS Aᴴ‖ * ‖matToHS B‖ := norm_inner_le_norm _ _
    _ = ‖matToHS A‖ * ‖matToHS B‖ := by rw [norm_matToHS_conjTranspose]

omit [DecidableEq N] in
/-- Hilbert–Schmidt norm of `tensorPowMat X t` equals `‖matToHS X‖ ^ t`. -/
theorem norm_matToHS_tensorPowMat (X : Matrix N N ℂ) (t : ℕ) :
    ‖matToHS (tensorPowMat X t)‖ = ‖matToHS X‖ ^ t := by
  have hsq : ‖matToHS (tensorPowMat X t)‖ ^ 2 = (‖matToHS X‖ ^ t) ^ 2 := by
    rw [norm_matToHS_sq, hsNormSq_eq_sum_norm_sq, ← pow_mul, mul_comm t 2, pow_mul, norm_matToHS_sq,
      hsNormSq_eq_sum_norm_sq]
    simp only [tensorPowMat, Matrix.of_apply, norm_prod, ← Finset.prod_pow]
    let ePair : (Fin t → N) × (Fin t → N) ≃ (Fin t → N × N) :=
      { toFun := fun fg r => (fg.1 r, fg.2 r)
        invFun := fun p => (fun r => (p r).1, fun r => (p r).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : (∑ f : Fin t → N, ∑ g : Fin t → N, ∏ r : Fin t, ‖X (f r) (g r)‖ ^ 2) =
        ∑ p : Fin t → N × N, ∏ r : Fin t, ‖X (p r).1 (p r).2‖ ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ePair _ _ fun _ => rfl
    rw [h1, ← Fintype.prod_sum (fun (_ : Fin t) (p : N × N) => ‖X p.1 p.2‖ ^ 2)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) t)).mp hsq

/-- For any Hermitian matrix `O`, `‖O‖_2 ≤ ‖O‖₁` (equivalently `hsNormSq O ≤ ‖O‖₁²`). -/
theorem norm_matToHS_le_schattenOneNormHerm {O : Matrix N N ℂ} (hO : O.IsHermitian) :
    ‖matToHS O‖ ≤ schattenOneNormHerm hO := by
  let U : Matrix N N ℂ := (hO.eigenvectorUnitary : Matrix N N ℂ)
  let D : Matrix N N ℂ := Matrix.diagonal (fun i : N => (hO.eigenvalues i : ℂ))
  have hspec : O = adConj U D := by
    have h := hO.spectral_theorem
    simpa [U, D, adConj, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hsq : ‖matToHS O‖ ^ 2 ≤ (schattenOneNormHerm hO) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [norm_matToHS_adConj hO.eigenvectorUnitary.2, norm_matToHS_sq,
      hsNormSq_eq_sum_norm_sq]
    have hDsum : (∑ i : N, ∑ j : N, ‖D i j‖ ^ 2) = ∑ i : N, |hO.eigenvalues i| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [D]
      · intro j _ hji; simp [D, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hDsum]
    unfold schattenOneNormHerm
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (hO.eigenvalues j)) (Finset.mem_univ i))
      (abs_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (schattenOneNormHerm_nonneg hO)).mp hsq

/-- Density-matrix norm bounds: if `ρ` is positive semidefinite with `Tr ρ = 1`, then
`‖ρ‖₁ = 1`, `‖ρ‖_2 ≤ 1`, `‖ρ‖_∞ ≤ 1`, `‖ρ ⊗ ρ‖_2 ≤ 1`, `‖ρ ⊗ ρ‖_∞ ≤ 1`, and for all `t`,
`‖ρ^{⊗ t}‖_2 ≤ 1` and `‖ρ^{⊗ t}‖_∞ ≤ 1`. -/
theorem density_matrix_norm_bounds {ρ : Matrix N N ℂ}
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    schattenOneNormHerm hρ_psd.isHermitian = 1 ∧
    ‖matToHS ρ‖ ≤ 1 ∧
    ‖ρ‖ ≤ 1 ∧
    ‖matToHS (ρ ⊗ₖ ρ)‖ ≤ 1 ∧
    ‖ρ ⊗ₖ ρ‖ ≤ 1 ∧
    (∀ t : ℕ, ‖matToHS (tensorPowMat ρ t)‖ ≤ 1 ∧ ‖tensorPowMat ρ t‖ ≤ 1) := by
  have h1 : schattenOneNormHerm hρ_psd.isHermitian = 1 := by
    unfold schattenOneNormHerm
    have heq : (∑ i : N, |hρ_psd.isHermitian.eigenvalues i|) =
        ∑ i : N, hρ_psd.isHermitian.eigenvalues i :=
      Finset.sum_congr rfl fun i _ => abs_of_nonneg (hρ_psd.eigenvalues_nonneg i)
    rw [heq]
    have htr := congrArg Complex.re hρ_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ_tr, Complex.one_re, Complex.re_sum] at htr
    rw [htr]
    exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_re _).symm
  have h2 : ‖matToHS ρ‖ ≤ 1 := by
    rw [← h1]; exact norm_matToHS_le_schattenOneNormHerm hρ_psd.isHermitian
  have hinf : ‖ρ‖ ≤ 1 := (l2_opNorm_le_norm_matToHS ρ).trans h2
  have h2k : ‖matToHS (ρ ⊗ₖ ρ)‖ ≤ 1 := by
    rw [norm_matToHS_kronecker]
    calc ‖matToHS ρ‖ * ‖matToHS ρ‖ ≤ 1 * 1 :=
          mul_le_mul h2 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hinfk : ‖ρ ⊗ₖ ρ‖ ≤ 1 := (l2_opNorm_le_norm_matToHS (ρ ⊗ₖ ρ)).trans h2k
  refine ⟨h1, h2, hinf, h2k, hinfk, fun t => ?_⟩
  have h2t : ‖matToHS (tensorPowMat ρ t)‖ ≤ 1 := by
    rw [norm_matToHS_tensorPowMat]
    exact pow_le_one₀ (norm_nonneg _) h2
  exact ⟨h2t, (l2_opNorm_le_norm_matToHS _).trans h2t⟩

/-! ### 4B. Linear Moment Superoperators, Layered Convolution `E_L = E_1^{*L}`, and Lemmas 5–7 -/

section MomentSuperoperators

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Entry-coordinate continuous linear functional `X ↦ X i j` on `Matrix N N ℂ`. -/
private def matEntryCLM (i j : N) : Matrix N N ℂ →L[ℂ] ℂ :=
  ({ toFun := fun X => X i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix N N ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap

omit [IsTopologicalGroup G] [T2Space G] in
/-- Bochner integral identity: `momentOp π μ X = ∫ g, Ad_{π(g)}(X) dμ(g)`. -/
theorem momentOp_eq_bochner_integral
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix N N ℂ) :
    momentOp π μ X = ∫ g : G, adConj (π g : Matrix N N ℂ) X ∂μ := by
  have hcont : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X) :=
    continuous_matrix fun i j => continuous_adConj_entry π hπ X i j
  have hint : Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext i j
  change ∫ g : G, (matEntryCLM i j) (adConj (π g : Matrix N N ℂ) X) ∂μ =
    (matEntryCLM i j) (∫ g : G, adConj (π g : Matrix N N ℂ) X ∂μ)
  exact ContinuousLinearMap.integral_comp_comm (matEntryCLM i j) hint

/-- `momentOp π μ` packaged as a `ℂ`-linear superoperator `M_μ`. -/
def momentLM (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ where
  toFun := momentOp π μ
  map_add' X Y := by
    ext i j
    simp only [momentOp, Matrix.of_apply, Matrix.add_apply, adConj_add]
    exact integral_add (integrable_adConj_entry π hπ μ X i j)
      (integrable_adConj_entry π hπ μ Y i j)
  map_smul' c X := by
    ext i j
    simp only [momentOp, Matrix.of_apply, Matrix.smul_apply, adConj_smul, RingHom.id_apply,
      smul_eq_mul]
    exact integral_const_mul c (fun g : G => adConj (π g : Matrix N N ℂ) X i j)

/-- Haar moment superoperator `M_G = M_{μ_G}` as a `ℂ`-linear map. -/
def haarMomentLM (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π) :
    Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ :=
  momentLM π hπ (compactHaar G)

/-- Design error superoperator `A_μ = M_μ - M_G` (Eqs. 19 & 67). -/
def errorLM (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ :=
  momentLM π hπ μ - haarMomentLM π hπ

omit [IsTopologicalGroup G] [T2Space G] in
/-- **Lemma 5 (Section VII.A, p. 20, `c005`)**:
For any Borel probability measure `μ` on compact `G`:
1. `‖M_μ‖_{2 → 2} ≤ 1`;
2. `‖M_μ‖_{∞ → ∞} ≤ 1`;
3. Every eigenvalue `λ : ℂ` of `M_μ` satisfies `‖λ‖ ≤ 1`;
4. Every commutant element `X ∈ comm(G)` is a `+1`-eigenvector (`M_μ(X) = X`). -/
theorem lemma5_momentOp_contraction_and_eigenvalues
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ] :
    hsOpNorm (momentLM π hπ μ) ≤ 1 ∧
    schattenInfOpNorm (momentLM π hπ μ) ≤ 1 ∧
    (∀ (lam : ℂ) (X : Matrix N N ℂ), X ≠ 0 → momentLM π hπ μ X = lam • X → ‖lam‖ ≤ 1) ∧
    (∀ X ∈ repCommutant π, momentLM π hπ μ X = X) := by
  have hinf : schattenInfOpNorm (momentLM π hπ μ) ≤ 1 := by
    rw [schattenInfOpNorm_le_iff _ zero_le_one]
    intro X
    change ‖momentOp π μ X‖ ≤ 1 * ‖X‖
    rw [one_mul, momentOp_eq_bochner_integral π hπ μ X]
    calc ‖∫ g : G, adConj (π g : Matrix N N ℂ) X ∂μ‖
        ≤ ∫ g : G, ‖adConj (π g : Matrix N N ℂ) X‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ _g : G, ‖X‖ ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun g =>
            l2_opNorm_adConj (π g).2 X)
      _ = ‖X‖ := by simp [MeasureTheory.integral_const]
  have hhs : hsOpNorm (momentLM π hπ μ) ≤ 1 := by
    rw [hsOpNorm_le_iff _ zero_le_one]
    intro X
    change ‖matToHS (momentOp π μ X)‖ ≤ 1 * ‖matToHS X‖
    rw [one_mul, momentOp_eq_bochner_integral π hπ μ X]
    have hcont : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X) :=
      continuous_matrix fun i j => continuous_adConj_entry π hπ X i j
    have hint : Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm : matToHS (∫ g : G, adConj (π g : Matrix N N ℂ) X ∂μ) =
        ∫ g : G, matToHS (adConj (π g : Matrix N N ℂ) X) ∂μ :=
      (matToHS (N := N)).toLinearMap.toContinuousLinearMap.integral_comp_comm hint |>.symm
    rw [hcomm]
    calc ‖∫ g : G, matToHS (adConj (π g : Matrix N N ℂ) X) ∂μ‖
        ≤ ∫ g : G, ‖matToHS (adConj (π g : Matrix N N ℂ) X)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ _g : G, ‖matToHS X‖ ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun g =>
            norm_matToHS_adConj (π g).2 X)
      _ = ‖matToHS X‖ := by simp [MeasureTheory.integral_const]
  refine ⟨hhs, hinf, ?_, ?_⟩
  · intro lam X hXne heig
    have hle := l2_opNorm_apply_le (momentLM π hπ μ) X
    rw [heig, norm_smul] at hle
    have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hXne
    have h1 : ‖lam‖ * ‖X‖ ≤ 1 * ‖X‖ :=
      hle.trans (mul_le_mul_of_nonneg_right hinf (le_of_lt hXpos))
    exact le_of_mul_le_mul_right h1 hXpos
  · intro X hX
    ext i j
    change ∫ g : G, adConj (π g : Matrix N N ℂ) X i j ∂μ = X i j
    have hconst : (fun g : G => adConj (π g : Matrix N N ℂ) X i j) = fun _ => X i j := by
      funext g; rw [hX g]
    rw [hconst, MeasureTheory.integral_const]
    simp

/-- Haar absorption laws (Eq. 75): `M_G ∘ M_μ = M_G`, `M_μ ∘ M_G = M_G`, `M_G ∘ M_G = M_G`. -/
theorem haarMomentLM_absorption
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ] :
    (haarMomentLM π hπ).comp (momentLM π hπ μ) = haarMomentLM π hπ ∧
    (momentLM π hπ μ).comp (haarMomentLM π hπ) = haarMomentLM π hπ ∧
    (haarMomentLM π hπ).comp (haarMomentLM π hπ) = haarMomentLM π hπ := by
  have hproj := lemma2_haarMomentOp_orthogonal_projection π hπ
  have hMG_Mμ : (haarMomentLM π hπ).comp (momentLM π hπ μ) = haarMomentLM π hπ := by
    ext X i j
    change haarMomentOp π (momentOp π μ X) i j = haarMomentOp π X i j
    rw [momentOp_eq_bochner_integral π hπ μ X]
    have hcont : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X) :=
      continuous_matrix fun a b => continuous_adConj_entry π hπ X a b
    have hint : Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm :=
      ((matEntryCLM i j).comp (haarMomentLM π hπ).toContinuousLinearMap).integral_comp_comm hint
    change ((matEntryCLM i j).comp (haarMomentLM π hπ).toContinuousLinearMap)
        (∫ g : G, adConj (π g : Matrix N N ℂ) X ∂μ) = haarMomentOp π X i j
    rw [← hcomm]
    have hpt : (fun g : G => haarMomentOp π (adConj (π g : Matrix N N ℂ) X) i j) =
        fun _ => haarMomentOp π X i j := by
      funext g
      rw [hproj.2.2.1 g X]
    change ∫ g : G, haarMomentOp π (adConj (π g : Matrix N N ℂ) X) i j ∂μ = _
    rw [hpt, MeasureTheory.integral_const]
    simp
  have hMμ_MG : (momentLM π hπ μ).comp (haarMomentLM π hπ) = haarMomentLM π hπ := by
    ext X i j
    change momentOp π μ (haarMomentOp π X) i j = haarMomentOp π X i j
    have hcomm : haarMomentOp π X ∈ repCommutant π := fun g => hproj.2.1 g X
    exact congrFun (congrFun ((lemma5_momentOp_contraction_and_eigenvalues π hπ μ).2.2.2 _ hcomm) i) j
  have hMG_MG : (haarMomentLM π hπ).comp (haarMomentLM π hπ) = haarMomentLM π hπ := by
    ext X i j
    change haarMomentOp π (haarMomentOp π X) i j = haarMomentOp π X i j
    rw [hproj.2.2.2.2.1 X]
  exact ⟨hMG_Mμ, hMμ_MG, hMG_MG⟩

/-- If `μ` is inversion-invariant (`μ.IsInvInvariant`), then both `momentLM π hπ μ` and
`errorLM π hπ μ` are HS-self-adjoint. -/
theorem momentLM_and_errorLM_isSymmetric_of_isInvInvariant
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsInvInvariant] :
    (∀ X Y : Matrix N N ℂ, hsInner (momentLM π hπ μ X) Y = hsInner X (momentLM π hπ μ Y)) ∧
    (∀ X Y : Matrix N N ℂ, hsInner (errorLM π hπ μ X) Y = hsInner X (errorLM π hπ μ Y)) := by
  have hM : ∀ X Y : Matrix N N ℂ,
      hsInner (momentLM π hπ μ X) Y = hsInner X (momentLM π hπ μ Y) := by
    intro X Y
    have hcontX : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X) :=
      continuous_matrix fun i j => continuous_adConj_entry π hπ X i j
    have hcontY : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) Y) :=
      continuous_matrix fun i j => continuous_adConj_entry π hπ Y i j
    have hintX : Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X) μ :=
      hcontX.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintY : Integrable (fun g : G => adConj (π g : Matrix N N ℂ) Y) μ :=
      hcontY.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconj_symm : ∀ U V : Matrix N N ℂ, hsInner U V = star (hsInner V U) := by
      intro U V
      unfold hsInner
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hLHS : hsInner (momentOp π μ X) Y =
        ∫ g : G, hsInner (adConj (π g : Matrix N N ℂ) X) Y ∂μ := by
      rw [hconj_symm (momentOp π μ X) Y, momentOp_eq_bochner_integral π hπ μ X]
      let fY : Matrix N N ℂ →L[ℂ] ℂ :=
        ({ toFun := fun Z => hsInner Y Z
           map_add' := fun Z₁ Z₂ => by simp [hsInner, Matrix.mul_add, Matrix.trace_add]
           map_smul' := fun c Z => by simp [hsInner, Matrix.trace_smul] } :
          Matrix N N ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
      have hc := fY.integral_comp_comm hintX
      change star (fY (∫ g : G, adConj (π g : Matrix N N ℂ) X ∂μ)) = _
      rw [← hc]
      have hstar : star (∫ g : G, fY (adConj (π g : Matrix N N ℂ) X) ∂μ) =
          ∫ g : G, star (fY (adConj (π g : Matrix N N ℂ) X)) ∂μ := by
        simpa [Complex.star_def] using
          (Complex.conjCLE.integral_comp_comm (μ := μ)
            (φ := fun g : G => fY (adConj (π g : Matrix N N ℂ) X))).symm
      rw [hstar]
      exact integral_congr_ae (Filter.Eventually.of_forall fun g => (hconj_symm _ _).symm)
    have hRHS : hsInner X (momentOp π μ Y) =
        ∫ g : G, hsInner X (adConj (π g : Matrix N N ℂ) Y) ∂μ := by
      rw [momentOp_eq_bochner_integral π hπ μ Y]
      let fX : Matrix N N ℂ →L[ℂ] ℂ :=
        ({ toFun := fun Z => hsInner X Z
           map_add' := fun Z₁ Z₂ => by simp [hsInner, Matrix.mul_add, Matrix.trace_add]
           map_smul' := fun c Z => by simp [hsInner, Matrix.trace_smul] } :
          Matrix N N ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
      exact (fX.integral_comp_comm hintY).symm
    change hsInner (momentOp π μ X) Y = hsInner X (momentOp π μ Y)
    rw [hLHS, hRHS]
    have hinv : ∫ g : G, hsInner (adConj (π g : Matrix N N ℂ) X) Y ∂μ =
        ∫ g : G, hsInner X (adConj (π g⁻¹ : Matrix N N ℂ) Y) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [hsInner_adConj_left]
      have hpi : (π g⁻¹ : Matrix N N ℂ) = (π g : Matrix N N ℂ)ᴴ := by
        rw [map_inv]
        rfl
      rw [hpi]
    rw [hinv]
    exact MeasureTheory.integral_inv_eq_self (fun g : G => hsInner X (adConj (π g : Matrix N N ℂ) Y)) μ
  have hMG := (lemma2_haarMomentOp_orthogonal_projection π hπ).1
  refine ⟨hM, fun X Y => ?_⟩
  change hsInner (momentLM π hπ μ X - haarMomentLM π hπ X) Y =
    hsInner X (momentLM π hπ μ Y - haarMomentLM π hπ Y)
  have hsubL : hsInner (momentLM π hπ μ X - haarMomentLM π hπ X) Y =
      hsInner (momentLM π hπ μ X) Y - hsInner (haarMomentLM π hπ X) Y := by
    simp [hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hsubR : hsInner X (momentLM π hπ μ Y - haarMomentLM π hπ Y) =
      hsInner X (momentLM π hπ μ Y) - hsInner X (haarMomentLM π hπ Y) := by
    simp [hsInner, Matrix.mul_sub, Matrix.trace_sub]
  rw [hsubL, hsubR, hM X Y]
  change hsInner X (momentLM π hπ μ Y) - hsInner (haarMomentOp π X) Y =
    hsInner X (momentLM π hπ μ Y) - hsInner X (haarMomentOp π Y)
  rw [hMG X Y]

/-- **Lemma 6 (Rigorous Strict Spectral Gap on Compact Groups, p. 21, `c005`)**:
Let `μ₁` be an inversion-invariant Borel probability measure on compact `G` such that:
1. `1` lies in the topological support of `μ₁` (`∀ U, IsOpen U → 1 ∈ U → 0 < μ₁ U`),
2. The support of `μ₁` generates the commutant of `G` (every `X` fixed `μ₁`-a.e. under `Ad_{π(g)}`
   belongs to `repCommutant π`).
Then:
- Every eigenvalue `λ : ℂ` of `errorLM π hπ μ₁` satisfies `‖λ‖ < 1`,
- `hsOpNorm (errorLM π hπ μ₁) < 1`, and
- The spectral gap `Δ = 1 - hsOpNorm (errorLM π hπ μ₁)` is strictly positive (`0 < Δ ≤ 1`). -/
theorem lemma6_strict_spectral_gap
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ₁ : Measure G) [IsProbabilityMeasure μ₁] [μ₁.IsInvInvariant]
    (h1_supp : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → 0 < μ₁ U)
    (hgen : ∀ X : Matrix N N ℂ,
      (∀ᵐ g ∂μ₁, adConj (π g : Matrix N N ℂ) X = X) → X ∈ repCommutant π) :
    hsOpNorm (errorLM π hπ μ₁) < 1 ∧
    0 < 1 - hsOpNorm (errorLM π hπ μ₁) ∧
    (∀ (lam : ℂ) (X : Matrix N N ℂ), X ≠ 0 → errorLM π hπ μ₁ X = lam • X → ‖lam‖ < 1) := by
  have hSymm := (momentLM_and_errorLM_isSymmetric_of_isInvInvariant π hπ μ₁).2
  have habs := haarMomentLM_absorption π hπ μ₁
  have hlt1 : hsOpNorm (errorLM π hπ μ₁) < 1 := by
    by_cases hne : Nonempty N
    · obtain ⟨X, ev, hXnorm, hXeig, hnorm_eq⟩ :=
        (hsOpNorm_pow_eq_of_isSymmetric (errorLM π hπ μ₁) hSymm).2 hne
      rw [hnorm_eq]
      by_cases hev0 : ev = 0
      · rw [hev0, abs_zero]; exact zero_lt_one
      · -- Since `ev ≠ 0`, `M_G(X) = 0`, so `M_{μ₁}(X) = ev • X`!
        have hMG_X : haarMomentLM π hπ X = 0 := by
          have h1 : haarMomentLM π hπ (errorLM π hπ μ₁ X) = 0 := by
            change haarMomentLM π hπ (momentLM π hπ μ₁ X - haarMomentLM π hπ X) = 0
            rw [map_sub]
            have ha := LinearMap.congr_fun habs.1 X
            have hb := LinearMap.congr_fun habs.2.2 X
            simp only [LinearMap.comp_apply] at ha hb
            rw [ha, hb, sub_self]
          rw [hXeig, map_smul] at h1
          have hevC : (ev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hev0
          exact (smul_eq_zero.mp h1).resolve_left hevC
        have hM_X : momentLM π hπ μ₁ X = (ev : ℂ) • X := by
          have hsub : momentLM π hπ μ₁ X - haarMomentLM π hπ X = (ev : ℂ) • X := hXeig
          rw [hMG_X, sub_zero] at hsub
          exact hsub
        have hXne : X ≠ 0 := by
          intro h0; rw [h0, map_zero, norm_zero] at hXnorm; norm_num at hXnorm
        have hle1 : |ev| ≤ 1 := by
          have h := (lemma5_momentOp_contraction_and_eigenvalues π hπ μ₁).2.2.1 (ev : ℂ) X hXne hM_X
          simpa [Complex.norm_real] using h
        -- Compute the real inner product integral `∫ ‖Ad_g X ∓ X‖₂² dμ₁ = 2(1 ∓ ev)`
        have hinner_int :
            ∫ g : G, (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re ∂μ₁ = ev := by
          have hcont : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X) :=
            continuous_matrix fun i j => continuous_adConj_entry π hπ X i j
          have hint : Integrable (fun g : G => adConj (π g : Matrix N N ℂ) X) μ₁ :=
            hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          let fX : Matrix N N ℂ →L[ℂ] ℂ :=
            ({ toFun := fun Z => inner ℂ (matToHS X) (matToHS Z)
               map_add' := fun Z₁ Z₂ => by simp [inner_add_right]
               map_smul' := fun c Z => by simp [inner_smul_right] } :
              Matrix N N ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
          have h1 := fX.integral_comp_comm hint
          have h2 : ∫ g : G, inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X)) ∂μ₁ =
              inner ℂ (matToHS X) (matToHS (momentOp π μ₁ X)) := by
            rw [momentOp_eq_bochner_integral π hπ μ₁ X]
            exact h1
          have hre := Complex.reCLM.integral_comp_comm (fX.integrable_comp hint)
          change ∫ g : G, Complex.reCLM (fX (adConj (π g : Matrix N N ℂ) X)) ∂μ₁ = ev
          rw [hre]
          change (∫ g : G, inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X)) ∂μ₁).re = ev
          rw [h2]
          change (inner ℂ (matToHS X) (matToHS (momentLM π hπ μ₁ X))).re = ev
          rw [hM_X, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hXnorm]
          simp
        -- Exclude `ev = 1`
        have hne1 : ev ≠ 1 := by
          intro hev1
          have hnorm_sub : ∀ g : G,
              ‖matToHS (adConj (π g : Matrix N N ℂ) X - X)‖ ^ 2 =
                2 - 2 * (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re := by
            intro g
            have hre_symm : RCLike.re (inner ℂ (matToHS (adConj (π g : Matrix N N ℂ) X)) (matToHS X)) =
                (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re := by
              rw [← inner_conj_symm]
              exact Complex.conj_re _
            rw [map_sub, norm_sub_sq (𝕜 := ℂ), norm_matToHS_adConj (π g).2 X, hXnorm, hre_symm]
            ring
          have hcont_f : Continuous (fun g : G => ‖matToHS (adConj (π g : Matrix N N ℂ) X - X)‖ ^ 2) := by
            have hc : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X - X) :=
              (continuous_matrix fun i j => continuous_adConj_entry π hπ X i j).sub continuous_const
            exact (((matToHS (N := N)).toLinearMap.toContinuousLinearMap.continuous.comp hc).norm).pow 2
          have hint_f : Integrable (fun g : G => ‖matToHS (adConj (π g : Matrix N N ℂ) X - X)‖ ^ 2) μ₁ :=
            hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hcont_re : Continuous (fun g : G =>
              (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re) := by
            have hc : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X) :=
              continuous_matrix fun i j => continuous_adConj_entry π hπ X i j
            exact Complex.continuous_re.comp
              (Continuous.inner continuous_const
                ((matToHS (N := N)).toLinearMap.toContinuousLinearMap.continuous.comp hc))
          have hint_re : Integrable (fun g : G =>
              (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re) μ₁ :=
            hcont_re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hint0 : ∫ g : G, ‖matToHS (adConj (π g : Matrix N N ℂ) X - X)‖ ^ 2 ∂μ₁ = 0 := by
            simp_rw [hnorm_sub]
            rw [integral_sub (integrable_const (2 : ℝ)) (hint_re.const_mul 2),
              integral_const_mul, hinner_int, hev1]
            simp [MeasureTheory.integral_const]
          have hae0 : (fun g : G => ‖matToHS (adConj (π g : Matrix N N ℂ) X - X)‖ ^ 2) =ᵐ[μ₁] 0 :=
            (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_f).mp hint0
          have hae_eq : ∀ᵐ g ∂μ₁, adConj (π g : Matrix N N ℂ) X = X := by
            refine hae0.mono fun g hg => ?_
            have h0 : ‖matToHS (adConj (π g : Matrix N N ℂ) X - X)‖ = 0 := by
              have : ‖matToHS (adConj (π g : Matrix N N ℂ) X - X)‖ ^ 2 = 0 := hg
              exact sq_eq_zero_iff.mp this
            have hsub0 : adConj (π g : Matrix N N ℂ) X - X = 0 :=
              (matToHS (N := N)).injective (by simpa using norm_eq_zero.mp h0)
            exact sub_eq_zero.mp hsub0
          have hcomm : X ∈ repCommutant π := hgen X hae_eq
          have hfix : haarMomentLM π hπ X = X :=
            (lemma5_momentOp_contraction_and_eigenvalues π hπ (compactHaar G)).2.2.2 X hcomm
          rw [hMG_X] at hfix
          exact hXne hfix.symm
        -- Exclude `ev = -1` using `1 ∈ supp(μ₁)`
        have hne_neg1 : ev ≠ -1 := by
          intro hev_neg1
          have hnorm_add : ∀ g : G,
              ‖matToHS (adConj (π g : Matrix N N ℂ) X + X)‖ ^ 2 =
                2 + 2 * (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re := by
            intro g
            have hre_symm : RCLike.re (inner ℂ (matToHS (adConj (π g : Matrix N N ℂ) X)) (matToHS X)) =
                (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re := by
              rw [← inner_conj_symm]
              exact Complex.conj_re _
            rw [map_add, norm_add_sq (𝕜 := ℂ), norm_matToHS_adConj (π g).2 X, hXnorm, hre_symm]
            ring
          have hcont_f : Continuous (fun g : G => ‖matToHS (adConj (π g : Matrix N N ℂ) X + X)‖ ^ 2) := by
            have hc : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X + X) :=
              (continuous_matrix fun i j => continuous_adConj_entry π hπ X i j).add continuous_const
            exact (((matToHS (N := N)).toLinearMap.toContinuousLinearMap.continuous.comp hc).norm).pow 2
          have hint_f : Integrable (fun g : G => ‖matToHS (adConj (π g : Matrix N N ℂ) X + X)‖ ^ 2) μ₁ :=
            hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hcont_re : Continuous (fun g : G =>
              (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re) := by
            have hc : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X) :=
              continuous_matrix fun i j => continuous_adConj_entry π hπ X i j
            exact Complex.continuous_re.comp
              (Continuous.inner continuous_const
                ((matToHS (N := N)).toLinearMap.toContinuousLinearMap.continuous.comp hc))
          have hint_re : Integrable (fun g : G =>
              (inner ℂ (matToHS X) (matToHS (adConj (π g : Matrix N N ℂ) X))).re) μ₁ :=
            hcont_re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hint0 : ∫ g : G, ‖matToHS (adConj (π g : Matrix N N ℂ) X + X)‖ ^ 2 ∂μ₁ = 0 := by
            simp_rw [hnorm_add]
            rw [integral_add (integrable_const (2 : ℝ)) (hint_re.const_mul 2),
              integral_const_mul, hinner_int, hev_neg1]
            simp [MeasureTheory.integral_const]
          have hae0 : (fun g : G => ‖matToHS (adConj (π g : Matrix N N ℂ) X + X)‖ ^ 2) =ᵐ[μ₁] 0 :=
            (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_f).mp hint0
          let U : Set G := {g : G | 0 < ‖matToHS (adConj (π g : Matrix N N ℂ) X + X)‖ ^ 2}
          have hU_open : IsOpen U := isOpen_lt continuous_const hcont_f
          have h1U : (1 : G) ∈ U := by
            change 0 < ‖matToHS (adConj (π 1 : Matrix N N ℂ) X + X)‖ ^ 2
            have hpi1 : (π 1 : Matrix N N ℂ) = 1 := by rw [map_one]; rfl
            rw [hpi1, adConj_one]
            have h2X : X + X = (2 : ℂ) • X := by rw [two_smul]
            rw [h2X, map_smul, norm_smul, hXnorm]
            norm_num
          have hμU_pos : 0 < μ₁ U := h1_supp U hU_open h1U
          have hμU_zero : μ₁ U = 0 := by
            have hsub : U ⊆ {g : G | ‖matToHS (adConj (π g : Matrix N N ℂ) X + X)‖ ^ 2 ≠ 0} :=
              fun g hg => ne_of_gt hg
            exact measure_mono_null hsub hae0
          exact (ne_of_gt hμU_pos) hμU_zero
        have habs_ne1 : |ev| ≠ 1 := by
          intro h
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h1 | h2
          · exact hne1 h1
          · exact hne_neg1 h2
        exact lt_of_le_of_ne hle1 habs_ne1
    · have h0 : hsOpNorm (errorLM π hπ μ₁) = 0 := by
        refine le_antisymm ?_ (hsOpNorm_nonneg _)
        rw [hsOpNorm_le_iff _ le_rfl]
        intro X
        have : errorLM π hπ μ₁ X = 0 := by ext i; exact False.elim (hne ⟨i⟩)
        rw [this, map_zero, norm_zero, zero_mul]
      rw [h0]; exact zero_lt_one
  refine ⟨hlt1, by linarith, fun lam X hXne heig => ?_⟩
  have hle := norm_matToHS_apply_le (errorLM π hπ μ₁) X
  rw [heig, map_smul, norm_smul] at hle
  have hXpos : 0 < ‖matToHS X‖ := by
    rw [norm_pos_iff]
    intro h0; exact hXne ((matToHS (N := N)).injective (by simpa using h0))
  have hlt : ‖lam‖ * ‖matToHS X‖ < 1 * ‖matToHS X‖ :=
    lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hlt1 hXpos)
  exact lt_of_mul_lt_mul_right hlt (le_of_lt hXpos)

/-- Convolution of two probability measures on `G`: pushforward of `μ × ν` under `(g, h) ↦ g * h`. -/
def convolveMeasure (μ ν : Measure G) : Measure G :=
  Measure.map (fun p : G × G => p.1 * p.2) (μ.prod ν)

/-- `L`-layer PQC distribution `E_L = E_1^{*L}` defined recursively by convolution on `G`. -/
def layeredMeasure (μ₁ : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 1
  | L + 1 => convolveMeasure μ₁ (layeredMeasure μ₁ L)

omit [CompactSpace G] [T2Space G] in
theorem convolveMeasure_isProbabilityMeasure [SecondCountableTopology G]
    (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (convolveMeasure μ ν) := by
  refine ⟨?_⟩
  unfold convolveMeasure
  rw [Measure.map_apply continuous_mul.measurable MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

instance layeredMeasure_isProbabilityMeasure [SecondCountableTopology G]
    (μ₁ : Measure G) [IsProbabilityMeasure μ₁] :
    ∀ L : ℕ, IsProbabilityMeasure (layeredMeasure μ₁ L)
  | 0 => by unfold layeredMeasure; infer_instance
  | L + 1 =>
      have : IsProbabilityMeasure (layeredMeasure μ₁ L) :=
        layeredMeasure_isProbabilityMeasure μ₁ L
      convolveMeasure_isProbabilityMeasure μ₁ (layeredMeasure μ₁ L)

/-- Moment superoperator of a convolution equals the composition of moment superoperators:
`M_{μ * ν} = M_μ ∘ M_ν`. -/
theorem momentLM_convolveMeasure [SecondCountableTopology G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    have : IsProbabilityMeasure (convolveMeasure μ ν) := convolveMeasure_isProbabilityMeasure μ ν
    momentLM π hπ (convolveMeasure μ ν) = (momentLM π hπ μ).comp (momentLM π hπ ν) := by
  have : IsProbabilityMeasure (convolveMeasure μ ν) := convolveMeasure_isProbabilityMeasure μ ν
  ext X i j
  change ∫ g : G, adConj (π g : Matrix N N ℂ) X i j ∂(convolveMeasure μ ν) =
    ∫ g : G, adConj (π g : Matrix N N ℂ) (momentOp π ν X) i j ∂μ
  unfold convolveMeasure
  have hmeas_mul : Measurable (fun p : G × G => p.1 * p.2) := continuous_mul.measurable
  have hcont_f : Continuous (fun g : G => adConj (π g : Matrix N N ℂ) X i j) :=
    continuous_adConj_entry π hπ X i j
  rw [MeasureTheory.integral_map hmeas_mul.aemeasurable hcont_f.aestronglyMeasurable]
  have hcont_prod : Continuous (fun p : G × G => adConj (π (p.1 * p.2) : Matrix N N ℂ) X i j) :=
    hcont_f.comp continuous_mul
  have hint_prod : Integrable (fun p : G × G => adConj (π (p.1 * p.2) : Matrix N N ℂ) X i j) (μ.prod ν) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g₁ => ?_)
  dsimp only
  have hinner : (fun g₂ : G => adConj (π (g₁ * g₂) : Matrix N N ℂ) X i j) =
      fun g₂ : G => (matEntryCLM i j) (adConj (π g₁ : Matrix N N ℂ) (adConj (π g₂ : Matrix N N ℂ) X)) := by
    funext g₂
    have hmul : (π (g₁ * g₂) : Matrix N N ℂ) = (π g₁ : Matrix N N ℂ) * (π g₂ : Matrix N N ℂ) := by
      rw [map_mul]; rfl
    rw [hmul, adConj_mul]
    rfl
  rw [hinner]
  let L₁ : Matrix N N ℂ →L[ℂ] ℂ :=
    ({ toFun := fun Z => adConj (π g₁ : Matrix N N ℂ) Z i j
       map_add' := fun Z₁ Z₂ => by simp [adConj_add]
       map_smul' := fun c Z => by simp [adConj_smul] } :
      Matrix N N ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hcont_g₂ : Continuous (fun g₂ : G => adConj (π g₂ : Matrix N N ℂ) X) :=
    continuous_matrix fun a b => continuous_adConj_entry π hπ X a b
  have hint_g₂ : Integrable (fun g₂ : G => adConj (π g₂ : Matrix N N ℂ) X) ν :=
    hcont_g₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm := L₁.integral_comp_comm hint_g₂
  rw [← momentOp_eq_bochner_integral π hπ ν X] at hcomm
  exact hcomm

/-- Exact layered moment-operator power identity `M_{E_L} = (M_{E_1})^L` (Eq. 66). -/
theorem momentLM_layeredMeasure_eq_pow [SecondCountableTopology G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ₁ : Measure G) [IsProbabilityMeasure μ₁] :
    ∀ L : ℕ, momentLM π hπ (layeredMeasure μ₁ L) = (momentLM π hπ μ₁) ^ L
  | 0 => by
      ext X i j
      change ∫ g : G, adConj (π g : Matrix N N ℂ) X i j ∂(Measure.dirac 1) = X i j
      rw [MeasureTheory.integral_dirac]
      have h1 : (π 1 : Matrix N N ℂ) = 1 := by rw [map_one]; rfl
      rw [h1, adConj_one]
  | L + 1 => by
      have ih := momentLM_layeredMeasure_eq_pow π hπ μ₁ L
      have : IsProbabilityMeasure (convolveMeasure μ₁ (layeredMeasure μ₁ L)) :=
        convolveMeasure_isProbabilityMeasure μ₁ (layeredMeasure μ₁ L)
      change momentLM π hπ (convolveMeasure μ₁ (layeredMeasure μ₁ L)) = _
      rw [momentLM_convolveMeasure π hπ μ₁ (layeredMeasure μ₁ L), ih, pow_succ']
      rfl

/-- **Lemma 7 (Exact Power Identity, Submultiplicative Bounds, & Self-Adjoint Spectral Contraction,
Eqs. 72–76, `c005`)**:
For any Borel probability measure `μ₁` on a second-countable compact group `G` and any `L ≥ 1`:
1. Exact operator identity: `A_{E_L} = (A_{E_1})^L`;
2. Submultiplicative bounds in both norms:
   `‖A_{E_L}‖_{2 → 2} ≤ ‖A_{E_1}‖_{2 → 2}^L` and `‖A_{E_L}‖_{∞ → ∞} ≤ ‖A_{E_1}‖_{∞ → ∞}^L`;
3. When `μ₁` is inversion-invariant (`μ₁.IsInvInvariant`, ensuring HS-self-adjointness),
   the exact spectral-gap identity holds:
   `‖A_{E_L}‖_{2 → 2} = ‖A_{E_1}‖_{2 → 2}^L = (1 - Δ)^L`
   and `‖A_{E_L}‖_{∞ → ∞} ≤ √(|N|) · (1 - Δ)^L`, where `Δ = 1 - ‖A_{E_1}‖_{2 → 2}`. -/
theorem lemma7_errorOp_eq_pow_and_spectral_norm [SecondCountableTopology G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ₁ : Measure G) [IsProbabilityMeasure μ₁] {L : ℕ} (hL : 1 ≤ L) :
    errorLM π hπ (layeredMeasure μ₁ L) = (errorLM π hπ μ₁) ^ L ∧
    hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ (hsOpNorm (errorLM π hπ μ₁)) ^ L ∧
    schattenInfOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤
      (schattenInfOpNorm (errorLM π hπ μ₁)) ^ L ∧
    (μ₁.IsInvInvariant →
      let Δ : ℝ := 1 - hsOpNorm (errorLM π hπ μ₁)
      hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) = (1 - Δ) ^ L ∧
      schattenInfOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤
        Real.sqrt (Fintype.card N : ℝ) * (1 - Δ) ^ L) := by
  have habs := haarMomentLM_absorption π hπ μ₁
  have hpow : ∀ k : ℕ, 1 ≤ k → errorLM π hπ (layeredMeasure μ₁ k) = (errorLM π hπ μ₁) ^ k := by
    let M1 : Module.End ℂ (Matrix N N ℂ) := momentLM π hπ μ₁
    let P : Module.End ℂ (Matrix N N ℂ) := haarMomentLM π hπ
    have hPM1 : P * M1 = P := habs.1
    have hM1P : M1 * P = P := habs.2.1
    have hPP : P * P = P := habs.2.2
    have hPMk : ∀ j : ℕ, P * M1 ^ j = P := by
      intro j
      induction j with
      | zero => rw [pow_zero, mul_one]
      | succ t iht => rw [pow_succ', ← mul_assoc, hPM1, iht]
    have halg : ∀ k : ℕ, 1 ≤ k → (M1 - P) ^ k = M1 ^ k - P := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero => simp
          | succ r =>
              have ihr := ih (by omega)
              rw [pow_succ', ihr, sub_mul, mul_sub, mul_sub, hM1P, hPMk (r + 1), hPP, ← pow_succ']
              abel
    intro k hk
    unfold errorLM
    rw [momentLM_layeredMeasure_eq_pow π hπ μ₁ k]
    exact (halg k hk).symm
  have heq := hpow L hL
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq]; exact hsOpNorm_pow_le _ L hL
  · rw [heq]; exact schattenInfOpNorm_pow_le _ L hL
  · intro hinv Δ
    have : μ₁.IsInvInvariant := hinv
    have hSymm := (momentLM_and_errorLM_isSymmetric_of_isInvInvariant π hπ μ₁).2
    have hΔ : 1 - Δ = hsOpNorm (errorLM π hπ μ₁) := by dsimp only [Δ]; ring
    have hexact : hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) = (1 - Δ) ^ L := by
      rw [heq, hΔ]
      exact (hsOpNorm_pow_eq_of_isSymmetric (errorLM π hπ μ₁) hSymm).1 L hL
    refine ⟨hexact, ?_⟩
    rw [← hexact]
    exact schattenInfOpNorm_le_sqrt_card_mul_hsOpNorm _

/-! ### 4C. Theorem 2, Lemma 8, Unconditional Theorem 3, Remark 1, and Theorem 3 Asymptotics (`c005`) -/

/-- Elementary exponential-contraction helper: if `0 ≤ r < 1`, `0 < ε`, and
`L ≥ log(1/ε) / log(1/r)` (for `r > 0`) or `L ≥ 1` (for `r = 0`), then `r ^ L ≤ ε`. -/
private theorem pow_le_eps_of_log_depth {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε)
    {L : ℕ} (hL1 : 1 ≤ L)
    (hdepth : r = 0 ∨ Real.log (1 / ε) / Real.log (1 / r) ≤ (L : ℝ)) :
    r ^ L ≤ ε := by
  rcases hdepth with rfl | hlog
  · rw [zero_pow (by omega)]; exact le_of_lt hε
  · by_cases hrpos : 0 < r
    · have h1r : 1 < 1 / r := (one_lt_div hrpos).mpr hr1
      have hlogr : 0 < Real.log (1 / r) := Real.log_pos h1r
      have hmul : Real.log (1 / ε) ≤ (L : ℝ) * Real.log (1 / r) :=
        (div_le_iff₀ hlogr).mp hlog
      have hmul' : (L : ℝ) * Real.log r ≤ Real.log ε := by
        rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul
        linarith
      have hexp := Real.exp_le_exp.mpr hmul'
      rw [Real.exp_log hε, mul_comm, ← Real.rpow_def_of_pos hrpos, Real.rpow_natCast] at hexp
      exact hexp
    · have hr0' : r = 0 := le_antisymm (not_lt.mp hrpos) hr0
      rw [hr0', zero_pow (by omega)]; exact le_of_lt hε

/-- Spectral-gap helper: if `0 < Δ ≤ 1`, `0 ≤ C`, `0 < ε`, and
`L ≥ (1 / Δ) * (log(C) + log(1/ε))` (when `C > 0`), then `C * (1 - Δ) ^ L ≤ ε`. -/
private theorem mul_one_sub_gap_pow_le_eps {Δ C ε : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hC : 0 < C) (hε : 0 < ε) {L : ℕ}
    (hdepth : (1 / Δ) * (Real.log C + Real.log (1 / ε)) ≤ (L : ℝ)) :
    C * (1 - Δ) ^ L ≤ ε := by
  have h1m : 1 - Δ ≤ Real.exp (-Δ) := by
    have := Real.add_one_le_exp (-Δ)
    linarith
  have hnn : 0 ≤ 1 - Δ := by linarith
  have hpow : (1 - Δ) ^ L ≤ Real.exp (-(L : ℝ) * Δ) := by
    calc (1 - Δ) ^ L ≤ (Real.exp (-Δ)) ^ L := pow_le_pow_left₀ hnn h1m L
      _ = Real.exp ((L : ℝ) * (-Δ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(L : ℝ) * Δ) := by ring_nf
  have hlog : Real.log C + Real.log (1 / ε) ≤ (L : ℝ) * Δ := by
    have h1 := mul_le_mul_of_nonneg_right hdepth (le_of_lt hΔ0)
    have hsimp : (1 / Δ) * (Real.log C + Real.log (1 / ε)) * Δ = Real.log C + Real.log (1 / ε) := by
      field_simp [ne_of_gt hΔ0]
    linarith
  have hexp : C * Real.exp (-(L : ℝ) * Δ) ≤ ε := by
    rw [one_div, Real.log_inv] at hlog
    have harg : Real.log C - (L : ℝ) * Δ ≤ Real.log ε := by linarith
    have he := Real.exp_le_exp.mpr harg
    rw [Real.exp_sub, Real.exp_log hC, Real.exp_log hε, div_eq_mul_inv, ← Real.exp_neg] at he
    have hneg : -((L : ℝ) * Δ) = -(L : ℝ) * Δ := by ring
    rwa [hneg] at he
  exact (mul_le_mul_of_nonneg_left hpow (le_of_lt hC)).trans hexp

/-- **Theorem 2 (Exact & Spectral-Gap Depth Bounds for `ε`-Approximate `G`-`t`-Designs,
Eqs. 20 & 68, `c005`)**:
For any Borel probability measure `μ₁` on a second-countable compact group `G`, any unitary
representation `π : G →* U(N)`, and any `ε > 0`, `L ≥ 1`:
1. **Exact HS (`2 → 2`) Eq. 20/68**: if `r₂ := hsOpNorm (errorLM π hπ μ₁) < 1` and
   `L ≥ log(1/ε) / log(1/r₂)` (or `r₂ = 0`), then `hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε`;
2. **Spectral-Gap Depth Bound (both HS & induced Schatten `∞ → ∞`)**:
   with `Δ := 1 - hsOpNorm (errorLM π hπ μ₁) > 0`:
   - `L ≥ (1 / Δ) * log(1 / ε)` implies `hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε`;
   - for `Nonempty N`, `L ≥ (1 / Δ) * ((1/2) * log(|N|) + log(1 / ε))` implies
     `schattenInfOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε`!
   (On `n`-qubit `t`-copy space `|N| = 2^(n * t)`, `(1/2) log(|N|) = (n * t / 2) log 2`, giving exact
   `L = O((1 / Δ) (n + log(1 / ε)))`!)
3. **Direct Schatten `∞ → ∞` Eq. 68**: if `r_∞ := schattenInfOpNorm (errorLM π hπ μ₁) < 1` and
   `L ≥ log(1/ε) / log(1/r_∞)` (or `r_∞ = 0`), then
   `schattenInfOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε`. -/
theorem theorem2_exact_and_spectral_gap_depth_bound [SecondCountableTopology G]
    (π : G →* Matrix.unitaryGroup N ℂ) (hπ : Continuous π)
    (μ₁ : Measure G) [IsProbabilityMeasure μ₁] {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L) :
    let r₂ := hsOpNorm (errorLM π hπ μ₁)
    let rInf := schattenInfOpNorm (errorLM π hπ μ₁)
    let Δ := 1 - r₂
    (r₂ < 1 → (r₂ = 0 ∨ Real.log (1 / ε) / Real.log (1 / r₂) ≤ (L : ℝ)) →
      hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε) ∧
    (0 < Δ → (1 / Δ) * Real.log (1 / ε) ≤ (L : ℝ) →
      hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε) ∧
    (Nonempty N → 0 < Δ →
      (1 / Δ) * ((1 / 2 : ℝ) * Real.log (Fintype.card N : ℝ) + Real.log (1 / ε)) ≤ (L : ℝ) →
      schattenInfOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε) ∧
    (rInf < 1 → (rInf = 0 ∨ Real.log (1 / ε) / Real.log (1 / rInf) ≤ (L : ℝ)) →
      schattenInfOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) ≤ ε) := by
  intro r₂ rInf Δ
  have h7 := lemma7_errorOp_eq_pow_and_spectral_norm π hπ μ₁ hL
  have hr2_nn : 0 ≤ r₂ := hsOpNorm_nonneg _
  have hrInf_nn : 0 ≤ rInf := schattenInfOpNorm_nonneg _
  have hΔ_le1 : Δ ≤ 1 := by dsimp only [Δ]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr2_lt1 hdepth
    exact h7.2.1.trans (pow_le_eps_of_log_depth hr2_nn hr2_lt1 hε hL hdepth)
  · intro hΔ0 hdepth
    have h1 := mul_one_sub_gap_pow_le_eps hΔ0 hΔ_le1 zero_lt_one hε (by simpa using hdepth)
    have h1Δ : 1 - Δ = r₂ := by dsimp only [Δ]; ring
    rw [one_mul, h1Δ] at h1
    exact h7.2.1.trans h1
  · intro hne hΔ0 hdepth
    have hcard_pos : (0 : ℝ) < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card N : ℝ) := Real.sqrt_pos.mpr hcard_pos
    have hlog_sqrt : Real.log (Real.sqrt (Fintype.card N : ℝ)) =
        (1 / 2 : ℝ) * Real.log (Fintype.card N : ℝ) := by
      rw [Real.log_sqrt (le_of_lt hcard_pos)]; ring
    rw [← hlog_sqrt] at hdepth
    have h1 := mul_one_sub_gap_pow_le_eps hΔ0 hΔ_le1 hsqrt_pos hε hdepth
    have h1Δ : 1 - Δ = r₂ := by dsimp only [Δ]; ring
    rw [h1Δ] at h1
    calc schattenInfOpNorm (errorLM π hπ (layeredMeasure μ₁ L))
        ≤ Real.sqrt (Fintype.card N : ℝ) * hsOpNorm (errorLM π hπ (layeredMeasure μ₁ L)) :=
          schattenInfOpNorm_le_sqrt_card_mul_hsOpNorm _
      _ ≤ Real.sqrt (Fintype.card N : ℝ) * r₂ ^ L :=
          mul_le_mul_of_nonneg_left h7.2.1 (Real.sqrt_nonneg _)
      _ ≤ ε := h1
  · intro hrInf_lt1 hdepth
    exact h7.2.2.1.trans (pow_le_eps_of_log_depth hrInf_nn hrInf_lt1 hε hL hdepth)

/-- **Theorem 2 (`n`-Qubit `t`-Copy Specialization, `O((1/Δ)(n + log(1/ε)))`, `c005`)**:
On `n`-qubit `t`-copy space `Fin t → (Fin n → Bool)` (`|N| = 2^(n * t)`), a depth
`L ≥ (1 / Δ) * ((n * t : ℝ) * (Real.log 2 / 2) + Real.log (1 / ε))` guarantees an
`ε`-approximate `G`-`t`-design in BOTH `hsOpNorm` and `schattenInfOpNorm`. -/
theorem theorem2_n_qubit_t_design_depth [SecondCountableTopology G] {n t : ℕ}
    (π : G →* Matrix.unitaryGroup (Fin n → Bool) ℂ) (hπ : Continuous π)
    (μ₁ : Measure G) [IsProbabilityMeasure μ₁] {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L)
    (hΔ : 0 < 1 - hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ₁))
    (hdepth : (1 / (1 - hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ₁))) *
        ((n * t : ℝ) * (Real.log 2 / 2) + Real.log (1 / ε)) ≤ (L : ℝ)) :
    hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) (layeredMeasure μ₁ L)) ≤ ε ∧
    schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t)
      (layeredMeasure μ₁ L)) ≤ ε := by
  have hcard : (Fintype.card (Fin t → (Fin n → Bool)) : ℝ) = (2 : ℝ) ^ (n * t) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul]
    push_cast; rfl
  have hlog_card : (1 / 2 : ℝ) * Real.log (Fintype.card (Fin t → (Fin n → Bool)) : ℝ) =
      (n * t : ℝ) * (Real.log 2 / 2) := by
    rw [hcard, Real.log_pow]
    push_cast; ring
  have hthm := theorem2_exact_and_spectral_gap_depth_bound
    (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ₁ hε hL
  have hnonneg : 0 ≤ (n * t : ℝ) * (Real.log 2 / 2) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hdepth_hs :
      (1 / (1 - hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ₁))) *
        Real.log (1 / ε) ≤ (L : ℝ) := by
    refine le_trans ?_ hdepth
    gcongr
    linarith
  refine ⟨hthm.2.1 hΔ hdepth_hs, hthm.2.2.1 inferInstance hΔ ?_⟩
  rwa [hlog_card]

/-- Helper: Schatten `∞`-norm of `Y ⊗ₖ 1_B` equals `‖Y‖` when `Nonempty B`. -/
theorem l2_opNorm_kronecker_one {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (Y : Matrix A A ℂ) :
    ‖Y ⊗ₖ (1 : Matrix B B ℂ)‖ = ‖Y‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun v => ?_
    have hsq : ‖(Matrix.toEuclideanLin (Y ⊗ₖ (1 : Matrix B B ℂ))).toContinuousLinearMap v‖ ^ 2 ≤
        (‖Y‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      let vb : EuclideanSpace ℂ A := WithLp.toLp 2 (fun a : A => v.ofLp (a, b))
      have hact : ∀ a : A,
          ((Matrix.toEuclideanLin (Y ⊗ₖ (1 : Matrix B B ℂ))).toContinuousLinearMap v).ofLp (a, b) =
            (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ) Y vb).ofLp a := by
        intro a
        change ((Y ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ v.ofLp) (a, b) = (Y *ᵥ vb.ofLp) a
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, vb]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb'.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hLHS : (∑ a : A, ‖((Matrix.toEuclideanLin (Y ⊗ₖ (1 : Matrix B B ℂ))).toContinuousLinearMap v).ofLp (a, b)‖ ^ 2) =
          ‖Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ) Y vb‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ => by rw [hact a]
      have hRHS : ‖Y‖ ^ 2 * (∑ a : A, ‖v.ofLp (a, b)‖ ^ 2) = (‖Y‖ * ‖vb‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq]
      rw [hLHS, hRHS]
      have hle := (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ) Y).le_opNorm vb
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · obtain ⟨b₀⟩ := ‹Nonempty B›
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    let w' : EuclideanSpace ℂ (A × B) :=
      WithLp.toLp 2 (fun p : A × B => if p.2 = b₀ then w.ofLp p.1 else 0)
    have hw'_norm : ‖w'‖ = ‖w‖ := by
      have hsq : ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b₀]
        · simp [w']
        · intro b _ hb; simp [w', hb]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hact_norm : ‖(Matrix.toEuclideanLin (Y ⊗ₖ (1 : Matrix B B ℂ))).toContinuousLinearMap w'‖ =
        ‖(Matrix.toEuclideanLin Y).toContinuousLinearMap w‖ := by
      have hsq : ‖(Matrix.toEuclideanLin (Y ⊗ₖ (1 : Matrix B B ℂ))).toContinuousLinearMap w'‖ ^ 2 =
          ‖(Matrix.toEuclideanLin Y).toContinuousLinearMap w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b₀]
        · congr 2
          change ((Y ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ w'.ofLp) (a, b₀) = (Y *ᵥ w.ofLp) a
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
            Matrix.one_apply, w']
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single b₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ b₀) h
        · intro b _ hb
          have h0 : ((Matrix.toEuclideanLin (Y ⊗ₖ (1 : Matrix B B ℂ))).toContinuousLinearMap w').ofLp (a, b) = 0 := by
            change ((Y ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ w'.ofLp) (a, b) = 0
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
              Matrix.one_apply, w']
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
            by_cases hbb : b = b'
            · subst hbb; simp [hb]
            · simp [hbb]
          rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    change ‖(Matrix.toEuclideanLin Y).toContinuousLinearMap w‖ ≤ _
    rw [← hact_norm, ← hw'_norm]
    exact (Matrix.toEuclideanLin (Y ⊗ₖ (1 : Matrix B B ℂ))).toContinuousLinearMap.le_opNorm w'

/-- **Lemma 8 (1-Design vs 2-Design Monotonicity, Eqs. 93–94, `c005`)**:
For any Borel probability measure `μ` on compact `G` and nonempty finite space `A`:
1. `errorLM (twoCopyRep π) _ μ (X ⊗ₖ 1) = (errorLM π _ μ X) ⊗ₖ 1`;
2. `hsOpNorm (errorLM π _ μ) ≤ hsOpNorm (errorLM (twoCopyRep π) _ μ)`;
3. `schattenInfOpNorm (errorLM π _ μ) ≤ schattenInfOpNorm (errorLM (twoCopyRep π) _ μ)`. -/
theorem lemma8_one_le_two_design_monotonicity [Nonempty A]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ] :
    (∀ X : Matrix A A ℂ,
      errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (X ⊗ₖ (1 : Matrix A A ℂ)) =
        errorLM π hπ μ X ⊗ₖ (1 : Matrix A A ℂ)) ∧
    hsOpNorm (errorLM π hπ μ) ≤ hsOpNorm (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ) ∧
    schattenInfOpNorm (errorLM π hπ μ) ≤
      schattenInfOpNorm (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ) := by
  have hmom_kron : ∀ (ν : Measure G) [IsProbabilityMeasure ν] (X : Matrix A A ℂ),
      momentOp (twoCopyRep π) ν (X ⊗ₖ (1 : Matrix A A ℂ)) =
        momentOp π ν X ⊗ₖ (1 : Matrix A A ℂ) := by
    intro ν _ X
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change ∫ g : G, adConj ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ))
        (X ⊗ₖ (1 : Matrix A A ℂ)) (i₁, i₂) (j₁, j₂) ∂ν =
      (∫ g : G, adConj (π g : Matrix A A ℂ) X i₁ j₁ ∂ν) * (1 : Matrix A A ℂ) i₂ j₂
    have hpt : ∀ g : G,
        adConj ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ)) (X ⊗ₖ (1 : Matrix A A ℂ)) =
          adConj (π g : Matrix A A ℂ) X ⊗ₖ (1 : Matrix A A ℂ) := by
      intro g
      have hU : (π g : Matrix A A ℂ) * (π g : Matrix A A ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (π g).2
      unfold adConj
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hU]
    simp_rw [hpt, Matrix.kroneckerMap_apply]
    exact MeasureTheory.integral_mul_const _ _
  have herr_kron : ∀ X : Matrix A A ℂ,
      errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (X ⊗ₖ (1 : Matrix A A ℂ)) =
        errorLM π hπ μ X ⊗ₖ (1 : Matrix A A ℂ) := by
    intro X
    change momentOp (twoCopyRep π) μ (X ⊗ₖ 1) - haarMomentOp (twoCopyRep π) (X ⊗ₖ 1) =
      (momentOp π μ X - haarMomentOp π X) ⊗ₖ 1
    unfold haarMomentOp
    have hsub_kron : ∀ M₁ M₂ : Matrix A A ℂ,
        (M₁ - M₂) ⊗ₖ (1 : Matrix A A ℂ) = M₁ ⊗ₖ (1 : Matrix A A ℂ) - M₂ ⊗ₖ (1 : Matrix A A ℂ) := by
      intro M₁ M₂; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
    rw [hmom_kron μ X, hmom_kron (compactHaar G) X, hsub_kron]
  have h1_hs : ‖matToHS (1 : Matrix A A ℂ)‖ = Real.sqrt (Fintype.card A : ℝ) := by
    rw [norm_matToHS_eq_sqrt, hsNormSq_eq_sum_norm_sq]
    congr 1
    have hsum : (∑ i : A, ∑ j : A, ‖(1 : Matrix A A ℂ) i j‖ ^ 2) = (Fintype.card A : ℝ) := by
      have hrow : ∀ i : A, (∑ j : A, ‖(1 : Matrix A A ℂ) i j‖ ^ 2) = 1 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact hsum
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card A : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨herr_kron, ?_, ?_⟩
  · rw [hsOpNorm_le_iff _ (hsOpNorm_nonneg _)]
    intro X
    have hle := norm_matToHS_apply_le (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ)
      (X ⊗ₖ (1 : Matrix A A ℂ))
    rw [herr_kron X, norm_matToHS_kronecker, norm_matToHS_kronecker, h1_hs] at hle
    exact le_of_mul_le_mul_right (by linarith) hsqrt_pos
  · rw [schattenInfOpNorm_le_iff _ (schattenInfOpNorm_nonneg _)]
    intro X
    have hle := l2_opNorm_apply_le (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ)
      (X ⊗ₖ (1 : Matrix A A ℂ))
    rw [herr_kron X, l2_opNorm_kronecker_one, l2_opNorm_kronecker_one] at hle
    exact hle

/-- **General Lemma 8 (`s ≤ t` Design Monotonicity on `tensorPowRep`, Eqs. 93–94, `c005`)**:
For any `s ≤ t`, `‖A_μ^{(s)}‖ ≤ ‖A_μ^{(t)}‖` in BOTH `hsOpNorm` and `schattenInfOpNorm`. -/
theorem lemma8_general_design_monotonicity [Nonempty A]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ] {s t : ℕ} (hst : s ≤ t) :
    hsOpNorm (errorLM (tensorPowRep π s) (continuous_tensorPowRep π hπ s) μ) ≤
      hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) ∧
    schattenInfOpNorm (errorLM (tensorPowRep π s) (continuous_tensorPowRep π hπ s) μ) ≤
      schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) := by
  let k : ℕ := t - s
  have hsk : s + k = t := Nat.add_sub_of_le hst
  -- Reindex `Fin t ≃ Fin s ⊕ Fin k`, hence `(Fin t → A) ≃ (Fin s → A) × (Fin k → A)`
  let eFin : Fin t ≃ Fin s ⊕ Fin k := (finCongr hsk.symm).trans finSumFinEquiv.symm
  let eIdx : (Fin t → A) ≃ (Fin s → A) × (Fin k → A) :=
    (Equiv.arrowCongr eFin (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow (Fin s) (Fin k) A)
  -- Conjugation by the reindexing equivalence `eIdx` is an isometric algebra isomorphism!
  let reindexMat (M : Matrix ((Fin s → A) × (Fin k → A)) ((Fin s → A) × (Fin k → A)) ℂ) :
      Matrix (Fin t → A) (Fin t → A) ℂ :=
    Matrix.submatrix M eIdx eIdx
  have hreindex_hs : ∀ M, ‖matToHS (reindexMat M)‖ = ‖matToHS M‖ := by
    intro M
    have hsq : ‖matToHS (reindexMat M)‖ ^ 2 = ‖matToHS M‖ ^ 2 := by
      rw [norm_matToHS_sq, norm_matToHS_sq, hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq]
      refine Fintype.sum_equiv eIdx _ _ fun f => ?_
      exact Fintype.sum_equiv eIdx _ _ fun g => rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hreindex_inf : ∀ M, ‖reindexMat M‖ = ‖M‖ := by
    intro M
    let eVec : EuclideanSpace ℂ (Fin t → A) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin s → A) × (Fin k → A)) :=
      EuclideanSpace.equiv ((Fin s → A) × (Fin k → A)) ℂ |>.symm.toLinearEquiv |>.toLinearMap
        |> fun _ =>
        { toFun := fun v => WithLp.toLp 2 (fun p => v.ofLp (eIdx.symm p))
          invFun := fun w => WithLp.toLp 2 (fun f => w.ofLp (eIdx f))
          left_inv := fun v => by ext f; simp
          right_inv := fun w => by ext p; simp
          map_add' := fun _ _ => by ext p; rfl
          map_smul' := fun _ _ => by ext p; rfl
          norm_map' := fun v => by
            have hsq : ‖WithLp.toLp 2 (fun p => v.ofLp (eIdx.symm p))‖ ^ 2 = ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              exact Fintype.sum_equiv eIdx.symm _ _ fun p => rfl
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    have hconj : ∀ v : EuclideanSpace ℂ (Fin t → A),
        eVec (Matrix.toEuclideanCLM (n := Fin t → A) (𝕜 := ℂ) (reindexMat M) v) =
          Matrix.toEuclideanCLM (n := (Fin s → A) × (Fin k → A)) (𝕜 := ℂ) M (eVec v) := by
      intro v
      ext p
      change (reindexMat M *ᵥ v.ofLp) (eIdx.symm p) = (M *ᵥ (eVec v).ofLp) p
      simp only [Matrix.mulVec, dotProduct, reindexMat, Matrix.submatrix_apply, Equiv.apply_symm_apply]
      exact Fintype.sum_equiv eIdx _ _ fun f => by
        simp [eVec]
    apply le_antisymm
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v => ?_
      change ‖Matrix.toEuclideanCLM (n := Fin t → A) (𝕜 := ℂ) (reindexMat M) v‖ ≤ ‖M‖ * ‖v‖
      rw [← eVec.norm_map, hconj v, ← eVec.norm_map v]
      have := (Matrix.toEuclideanCLM (n := (Fin s → A) × (Fin k → A)) (𝕜 := ℂ) M).le_opNorm (eVec v)
      rwa [Matrix.l2_opNorm_toEuclideanCLM] at this
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (reindexMat M)) fun w => ?_
      change ‖Matrix.toEuclideanCLM (n := (Fin s → A) × (Fin k → A)) (𝕜 := ℂ) M w‖ ≤
        ‖reindexMat M‖ * ‖w‖
      have hw : w = eVec (eVec.symm w) := (eVec.apply_symm_apply w).symm
      conv_lhs => rw [hw, ← hconj (eVec.symm w), eVec.norm_map]
      rw [← eVec.symm.norm_map w]
      have := (Matrix.toEuclideanCLM (n := Fin t → A) (𝕜 := ℂ) (reindexMat M)).le_opNorm (eVec.symm w)
      rwa [Matrix.l2_opNorm_toEuclideanCLM] at this
  have htensor_split : ∀ U : Matrix A A ℂ,
      tensorPowMat U t = reindexMat (tensorPowMat U s ⊗ₖ tensorPowMat U k) := by
    intro U
    ext f g
    simp only [tensorPowMat, reindexMat, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply]
    have hprod := Fintype.prod_equiv eFin (fun i : Fin t => U (f i) (g i))
      (fun x : Fin s ⊕ Fin k => U (f (eFin.symm x)) (g (eFin.symm x)))
      (fun i => by simp)
    rw [hprod, Fintype.prod_sum_type]
    rfl
  have hreindex_mul : ∀ M₁ M₂, reindexMat (M₁ * M₂) = reindexMat M₁ * reindexMat M₂ := by
    intro M₁ M₂
    ext f g
    simp only [reindexMat, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Fintype.sum_equiv eIdx _ _ fun h => rfl).symm
  have hreindex_conjT : ∀ M, (reindexMat M)ᴴ = reindexMat Mᴴ := by
    intro M; ext f g; rfl
  have hmom_embed : ∀ (ν : Measure G) [IsProbabilityMeasure ν]
      (X : Matrix (Fin s → A) (Fin s → A) ℂ),
      momentOp (tensorPowRep π t) ν (reindexMat (X ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ))) =
        reindexMat (momentOp (tensorPowRep π s) ν X ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ)) := by
    intro ν _ X
    have hpt : ∀ g : G,
        adConj (tensorPowRep π t g : Matrix (Fin t → A) (Fin t → A) ℂ)
            (reindexMat (X ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ))) =
          reindexMat (adConj (tensorPowRep π s g : Matrix (Fin s → A) (Fin s → A) ℂ) X ⊗ₖ
            (1 : Matrix (Fin k → A) (Fin k → A) ℂ)) := by
      intro g
      have hU : tensorPowMat (π g : Matrix A A ℂ) k * (tensorPowMat (π g : Matrix A A ℂ) k)ᴴ = 1 := by
        simpa [tensorPowRep, Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (tensorPowRep π k g).2
      change adConj (tensorPowMat (π g : Matrix A A ℂ) t) (reindexMat (X ⊗ₖ 1)) = _
      rw [htensor_split (π g : Matrix A A ℂ)]
      unfold adConj
      rw [hreindex_conjT, ← hreindex_mul, ← hreindex_mul, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hU]
      rfl
    ext f g
    change ∫ x : G, adConj (tensorPowRep π t x : Matrix (Fin t → A) (Fin t → A) ℂ)
        (reindexMat (X ⊗ₖ 1)) f g ∂ν =
      (∫ x : G, adConj (tensorPowRep π s x : Matrix (Fin s → A) (Fin s → A) ℂ) X
        (eIdx f).1 (eIdx g).1 ∂ν) * (1 : Matrix (Fin k → A) (Fin k → A) ℂ) (eIdx f).2 (eIdx g).2
    simp_rw [hpt, reindexMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact MeasureTheory.integral_mul_const _ _
  have herr_embed : ∀ X : Matrix (Fin s → A) (Fin s → A) ℂ,
      errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ
          (reindexMat (X ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ))) =
        reindexMat (errorLM (tensorPowRep π s) (continuous_tensorPowRep π hπ s) μ X ⊗ₖ
          (1 : Matrix (Fin k → A) (Fin k → A) ℂ)) := by
    intro X
    change momentOp (tensorPowRep π t) μ (reindexMat (X ⊗ₖ 1)) -
        haarMomentOp (tensorPowRep π t) (reindexMat (X ⊗ₖ 1)) =
      reindexMat ((momentOp (tensorPowRep π s) μ X - haarMomentOp (tensorPowRep π s) X) ⊗ₖ 1)
    have hsub_kron : ∀ M₁ M₂ : Matrix (Fin s → A) (Fin s → A) ℂ,
        (M₁ - M₂) ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ) =
          M₁ ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ) -
            M₂ ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ) := by
      intro M₁ M₂; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
    unfold haarMomentOp
    rw [hmom_embed μ X, hmom_embed (compactHaar G) X, hsub_kron]
    rfl
  have h1_hs : ‖matToHS (1 : Matrix (Fin k → A) (Fin k → A) ℂ)‖ =
      Real.sqrt (Fintype.card (Fin k → A) : ℝ) := by
    rw [norm_matToHS_eq_sqrt, hsNormSq_eq_sum_norm_sq]
    congr 1
    have hrow : ∀ i : Fin k → A, (∑ j : Fin k → A, ‖(1 : Matrix (Fin k → A) (Fin k → A) ℂ) i j‖ ^ 2) = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card (Fin k → A) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨?_, ?_⟩
  · rw [hsOpNorm_le_iff _ (hsOpNorm_nonneg _)]
    intro X
    have hle := norm_matToHS_apply_le
      (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ)
      (reindexMat (X ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ)))
    rw [herr_embed X, hreindex_hs, hreindex_hs, norm_matToHS_kronecker, norm_matToHS_kronecker,
      h1_hs] at hle
    exact le_of_mul_le_mul_right (by linarith) hsqrt_pos
  · rw [schattenInfOpNorm_le_iff _ (schattenInfOpNorm_nonneg _)]
    intro X
    have hle := l2_opNorm_apply_le
      (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ)
      (reindexMat (X ⊗ₖ (1 : Matrix (Fin k → A) (Fin k → A) ℂ)))
    rw [herr_embed X, hreindex_inf, hreindex_inf, l2_opNorm_kronecker_one,
      l2_opNorm_kronecker_one] at hle
    exact hle

omit [IsTopologicalGroup G] [T2Space G] in
/-- Exact expectation & `t`-th moment bridge for any measure `μ`:
`E_μ[ℓ(ρ, O)^t] = Re Tr(M_μ^{(t)}(ρ^{⊗ t}) O^{⊗ t})` (and `t = 1, 2` on `A` and `A × A`). -/
theorem measure_loss_moments_eq_trace
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ]
    {ρ O : Matrix A A ℂ} (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    measureLossMean π μ ρ O = (momentOp π μ ρ * O).trace.re ∧
    (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 ∂μ) =
      (momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re ∧
    measureLossVar π μ ρ O =
      (momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re -
        (measureLossMean π μ ρ O) ^ 2 ∧
    (∀ t : ℕ, (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ t ∂μ) =
      (momentOp (tensorPowRep π t) μ (tensorPowMat ρ t) * tensorPowMat O t).trace.re) := by
  have hreal_tr : ∀ g : G,
      (adConj (π g : Matrix A A ℂ) ρ * O).trace = ((vqaLoss ρ O (π g : Matrix A A ℂ) : ℝ) : ℂ) := by
    intro g
    have h := trace_mul_hermitian_real (adConj_isHermitian (π g : Matrix A A ℂ) hρ) hO
    rw [Complex.star_def, Complex.conj_eq_iff_re] at h
    exact h.symm
  have h1 : measureLossMean π μ ρ O = (momentOp π μ ρ * O).trace.re := by
    rw [momentOp_eq_bochner_integral π hπ μ ρ]
    have hcont : Continuous (fun g : G => adConj (π g : Matrix A A ℂ) ρ) :=
      continuous_matrix fun i j => continuous_adConj_entry π hπ ρ i j
    have hint : Integrable (fun g : G => adConj (π g : Matrix A A ℂ) ρ) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let fO : Matrix A A ℂ →L[ℂ] ℂ :=
      ({ toFun := fun Z => (Z * O).trace
         map_add' := fun Z₁ Z₂ => by simp [Matrix.add_mul, Matrix.trace_add]
         map_smul' := fun c Z => by simp [Matrix.trace_smul] } :
        Matrix A A ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hcomm1 := fO.integral_comp_comm hint
    have hcomm2 := Complex.reCLM.integral_comp_comm (fO.integrable_comp hint)
    change ∫ g : G, Complex.reCLM (fO (adConj (π g : Matrix A A ℂ) ρ)) ∂μ =
      Complex.reCLM (fO (∫ g : G, adConj (π g : Matrix A A ℂ) ρ ∂μ))
    rw [hcomm2, hcomm1]
  have h2 : (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 ∂μ) =
      (momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re := by
    rw [momentOp_eq_bochner_integral (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ)]
    have hcont : Continuous (fun g : G => adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ)) :=
      continuous_matrix fun i j => continuous_adConj_entry (twoCopyRep π) (continuous_twoCopyRep π hπ) (ρ ⊗ₖ ρ) i j
    have hint : Integrable (fun g : G => adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ)) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let fO2 : Matrix (A × A) (A × A) ℂ →L[ℂ] ℂ :=
      ({ toFun := fun Z => (Z * (O ⊗ₖ O)).trace
         map_add' := fun Z₁ Z₂ => by simp [Matrix.add_mul, Matrix.trace_add]
         map_smul' := fun c Z => by simp [Matrix.trace_smul] } :
        Matrix (A × A) (A × A) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hcomm1 := fO2.integral_comp_comm hint
    have hcomm2 := Complex.reCLM.integral_comp_comm (fO2.integrable_comp hint)
    have hcomm : ∫ g : G, (adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re ∂μ =
        ((∫ g : G, adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ) ∂μ) * (O ⊗ₖ O)).trace.re := by
      change ∫ g : G, Complex.reCLM (fO2 (adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ))) ∂μ =
        Complex.reCLM (fO2 (∫ g : G, adConj (twoCopyRep π g : Matrix (A × A) (A × A) ℂ) (ρ ⊗ₖ ρ) ∂μ))
      rw [hcomm2, hcomm1]
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 =
      ((adConj ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ)) (ρ ⊗ₖ ρ)) * (O ⊗ₖ O)).trace.re
    have had : adConj ((π g : Matrix A A ℂ) ⊗ₖ (π g : Matrix A A ℂ)) (ρ ⊗ₖ ρ) =
        adConj (π g : Matrix A A ℂ) ρ ⊗ₖ adConj (π g : Matrix A A ℂ) ρ := by
      unfold adConj
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [had, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hreal_tr g,
      ← Complex.ofReal_mul, Complex.ofReal_re, pow_two]
  have hvar : measureLossVar π μ ρ O =
      (momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re - (measureLossMean π μ ρ O) ^ 2 := by
    unfold measureLossVar
    have hcont_l : Continuous (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ)) := by
      have hcont_M : Continuous (fun g : G => adConj (π g : Matrix A A ℂ) ρ) :=
        continuous_matrix fun i j => continuous_adConj_entry π hπ ρ i j
      let fO : Matrix A A ℂ →L[ℂ] ℂ :=
        ({ toFun := fun Z => (Z * O).trace
           map_add' := fun Z₁ Z₂ => by simp [Matrix.add_mul, Matrix.trace_add]
           map_smul' := fun c Z => by simp [Matrix.trace_smul] } :
          Matrix A A ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
      exact Complex.continuous_re.comp (fO.continuous.comp hcont_M)
    have hint1 : Integrable (fun g : G => vqaLoss ρ O (π g : Matrix A A ℂ)) μ :=
      hcont_l.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun g : G => (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2) μ :=
      (hcont_l.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set m := measureLossMean π μ ρ O
    have hint_mul : Integrable (fun g : G => (2 * m) * vqaLoss ρ O (π g : Matrix A A ℂ)) μ :=
      hint1.const_mul (2 * m)
    have hint_sub : Integrable (fun g : G =>
        (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 - (2 * m) * vqaLoss ρ O (π g : Matrix A A ℂ)) μ :=
      hint2.sub hint_mul
    have hexpand : (fun g : G => (vqaLoss ρ O (π g : Matrix A A ℂ) - m) ^ 2) =
        fun g : G => ((vqaLoss ρ O (π g : Matrix A A ℂ)) ^ 2 -
          (2 * m) * vqaLoss ρ O (π g : Matrix A A ℂ)) + m ^ 2 := by
      funext g; ring
    rw [hexpand, integral_add hint_sub (integrable_const (m ^ 2)),
      integral_sub hint2 hint_mul, integral_const_mul, h2]
    change (momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re - 2 * m * m +
        ∫ _g : G, m ^ 2 ∂μ = _
    simp [MeasureTheory.integral_const]
    ring
  refine ⟨h1, h2, hvar, fun t => ?_⟩
  rw [momentOp_eq_bochner_integral (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t)]
  have hcont : Continuous (fun g : G => adConj (tensorPowRep π t g : Matrix (Fin t → A) (Fin t → A) ℂ) (tensorPowMat ρ t)) :=
    continuous_matrix fun i j =>
      continuous_adConj_entry (tensorPowRep π t) (continuous_tensorPowRep π hπ t) (tensorPowMat ρ t) i j
  have hint : Integrable (fun g : G => adConj (tensorPowRep π t g : Matrix (Fin t → A) (Fin t → A) ℂ) (tensorPowMat ρ t)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let fOt : Matrix (Fin t → A) (Fin t → A) ℂ →L[ℂ] ℂ :=
    ({ toFun := fun Z => (Z * tensorPowMat O t).trace
       map_add' := fun Z₁ Z₂ => by simp [Matrix.add_mul, Matrix.trace_add]
       map_smul' := fun c Z => by simp [Matrix.trace_smul] } :
      Matrix (Fin t → A) (Fin t → A) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hcomm1 := fOt.integral_comp_comm hint
  have hcomm2 := Complex.reCLM.integral_comp_comm (fOt.integrable_comp hint)
  have hcomm : ∫ g : G, (adConj (tensorPowRep π t g : Matrix (Fin t → A) (Fin t → A) ℂ) (tensorPowMat ρ t) *
        tensorPowMat O t).trace.re ∂μ =
      ((∫ g : G, adConj (tensorPowRep π t g : Matrix (Fin t → A) (Fin t → A) ℂ) (tensorPowMat ρ t) ∂μ) *
        tensorPowMat O t).trace.re := by
    change ∫ g : G, Complex.reCLM (fOt (adConj (tensorPowRep π t g : Matrix (Fin t → A) (Fin t → A) ℂ) (tensorPowMat ρ t))) ∂μ =
      Complex.reCLM (fOt (∫ g : G, adConj (tensorPowRep π t g : Matrix (Fin t → A) (Fin t → A) ℂ) (tensorPowMat ρ t) ∂μ))
    rw [hcomm2, hcomm1]
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ t =
    ((adConj (tensorPowMat (π g : Matrix A A ℂ) t) (tensorPowMat ρ t)) * tensorPowMat O t).trace.re
  have had : adConj (tensorPowMat (π g : Matrix A A ℂ) t) (tensorPowMat ρ t) * tensorPowMat O t =
      tensorPowMat (adConj (π g : Matrix A A ℂ) ρ * O) t := by
    unfold adConj
    rw [tensorPowMat_conjTranspose, ← tensorPowMat_mul, ← tensorPowMat_mul, ← tensorPowMat_mul]
  have htr_pow : ∀ M : Matrix A A ℂ, (tensorPowMat M t).trace = M.trace ^ t := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, tensorPowMat, Matrix.of_apply]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (a : A) => M a a)]
    simp
  rw [had, htr_pow, hreal_tr g, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Unconditional Theorem 3 & Remark 1 (Eqs. 21, 86–92, 95, `c005`)**:
For any Borel probability measure `μ` on compact `G`, any density matrix `ρ` (`ρ ≥ 0`, `Tr ρ = 1`),
and any Hermitian observable `O`, directly on the true measure-theoretic variance `measureLossVar`:
1. **Exact Schatten `∞ → ∞` Theorem 3 (Eq. 92)**:
   `|Var_μ[ℓ] - Var_G[ℓ]| ≤ (‖A_μ^{(2)}‖_{∞→∞} + 2 ‖A_μ^{(1)}‖_{∞→∞}) ‖O‖₁² ≤ 3 ‖A_μ^{(2)}‖_{∞→∞} ‖O‖₁²`;
2. **Unconditional HS (`2 → 2`) Spectral-Gap Theorem 3** (sharper, immune to `‖A‖_{∞→∞} > 1`!):
   `|Var_μ[ℓ] - Var_G[ℓ]| ≤ 3 ‖A_μ^{(2)}‖_{2→2} ‖O‖₂² ≤ 3 ‖A_μ^{(2)}‖_{2→2} ‖O‖₁²`;
3. **Remark 1 (Eq. 95)**: for every `t : ℕ`,
   `|E_μ[ℓ^t] - E_G[ℓ^t]| ≤ ‖A_μ^{(t)}‖_{2→2} ‖O‖₂^t` and
   `|E_μ[ℓ^t] - E_G[ℓ^t]| ≤ ‖A_μ^{(t)}‖_{∞→∞} ‖O‖₁^t`. -/
theorem theorem3_and_remark1_unconditional [Nonempty A]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ : Measure G) [IsProbabilityMeasure μ]
    {ρ O : Matrix A A ℂ} (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hO : O.IsHermitian) :
    let e2Inf := schattenInfOpNorm (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ)
    let e2HS := hsOpNorm (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ)
    |measureLossVar π μ ρ O - measureLossVar π (compactHaar G) ρ O| ≤
      3 * e2Inf * (schattenOneNormHerm hO) ^ 2 ∧
    |measureLossVar π μ ρ O - measureLossVar π (compactHaar G) ρ O| ≤
      3 * e2HS * hsNormSq O ∧
    |measureLossVar π μ ρ O - measureLossVar π (compactHaar G) ρ O| ≤
      3 * e2HS * (schattenOneNormHerm hO) ^ 2 ∧
    (∀ t : ℕ,
      |(∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ t ∂μ) -
        (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ t ∂(compactHaar G))| ≤
        hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) *
          ‖matToHS O‖ ^ t ∧
      |(∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ t ∂μ) -
        (∫ g : G, (vqaLoss ρ O (π g : Matrix A A ℂ)) ^ t ∂(compactHaar G))| ≤
        schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) *
          (schattenOneNormHerm hO) ^ t) := by
  intro e2Inf e2HS
  have hρ := hρ_psd.isHermitian
  have hdb := density_matrix_norm_bounds hρ_psd hρ_tr
  have hmμ := measure_loss_moments_eq_trace π hπ μ hρ hO
  have hmG := measure_loss_moments_eq_trace π hπ (compactHaar G) hρ hO
  have h8 := lemma8_one_le_two_design_monotonicity π hπ μ
  -- Common algebraic decomposition of `Var_μ - Var_G`
  have hdiff_eq :
      measureLossVar π μ ρ O - measureLossVar π (compactHaar G) ρ O =
        (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re -
          (measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O) *
            (errorLM π hπ μ ρ * O).trace.re := by
    rw [hmμ.2.2.1, hmG.2.2.1]
    have h2sub :
        (momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re -
          (momentOp (twoCopyRep π) (compactHaar G) (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re =
        (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re := by
      change _ = ((momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) -
        momentOp (twoCopyRep π) (compactHaar G) (ρ ⊗ₖ ρ)) * (O ⊗ₖ O)).trace.re
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have h1sub :
        measureLossMean π μ ρ O - measureLossMean π (compactHaar G) ρ O =
          (errorLM π hπ μ ρ * O).trace.re := by
      rw [hmμ.1, hmG.1]
      change _ = ((momentOp π μ ρ - momentOp π (compactHaar G) ρ) * O).trace.re
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have halg : (measureLossMean π μ ρ O) ^ 2 - (measureLossMean π (compactHaar G) ρ O) ^ 2 =
        (measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O) *
          (measureLossMean π μ ρ O - measureLossMean π (compactHaar G) ρ O) := by ring
    calc ((momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re - (measureLossMean π μ ρ O) ^ 2) -
          ((momentOp (twoCopyRep π) (compactHaar G) (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re -
            (measureLossMean π (compactHaar G) ρ O) ^ 2)
        = ((momentOp (twoCopyRep π) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re -
            (momentOp (twoCopyRep π) (compactHaar G) (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re) -
          ((measureLossMean π μ ρ O) ^ 2 - (measureLossMean π (compactHaar G) ρ O) ^ 2) := by ring
      _ = _ := by rw [h2sub, halg, h1sub]
  -- Mean bounds in both norms
  have hO1_nn : 0 ≤ schattenOneNormHerm hO := schattenOneNormHerm_nonneg hO
  have he2Inf_nn : 0 ≤ e2Inf := schattenInfOpNorm_nonneg _
  have he2HS_nn : 0 ≤ e2HS := hsOpNorm_nonneg _
  have hmean_bound_inf : ∀ (ν : Measure G) [IsProbabilityMeasure ν],
      |measureLossMean π ν ρ O| ≤ schattenOneNormHerm hO := by
    intro ν _
    rw [(measure_loss_moments_eq_trace π hπ ν hρ hO).1]
    have hnormM : ‖momentOp π ν ρ‖ ≤ 1 := by
      calc ‖momentOp π ν ρ‖ ≤ schattenInfOpNorm (momentLM π hπ ν) * ‖ρ‖ :=
            l2_opNorm_apply_le (momentLM π hπ ν) ρ
        _ ≤ 1 * ‖ρ‖ := mul_le_mul_of_nonneg_right
            (lemma5_momentOp_contraction_and_eigenvalues π hπ ν).2.1 (norm_nonneg _)
        _ = ‖ρ‖ := one_mul _
        _ ≤ 1 := hdb.2.2.1
    calc |(momentOp π ν ρ * O).trace.re|
        ≤ ‖(momentOp π ν ρ * O).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ‖momentOp π ν ρ‖ * schattenOneNormHerm hO :=
          norm_trace_mul_le_l2_opNorm_mul_schattenOneNormHerm _ hO
      _ ≤ 1 * schattenOneNormHerm hO := mul_le_mul_of_nonneg_right hnormM hO1_nn
      _ = schattenOneNormHerm hO := one_mul _
  have hmean_bound_hs : ∀ (ν : Measure G) [IsProbabilityMeasure ν],
      |measureLossMean π ν ρ O| ≤ ‖matToHS O‖ := by
    intro ν _
    rw [(measure_loss_moments_eq_trace π hπ ν hρ hO).1]
    have hnormM : ‖matToHS (momentOp π ν ρ)‖ ≤ 1 := by
      calc ‖matToHS (momentOp π ν ρ)‖ ≤ hsOpNorm (momentLM π hπ ν) * ‖matToHS ρ‖ :=
            norm_matToHS_apply_le (momentLM π hπ ν) ρ
        _ ≤ 1 * ‖matToHS ρ‖ := mul_le_mul_of_nonneg_right
            (lemma5_momentOp_contraction_and_eigenvalues π hπ ν).1 (norm_nonneg _)
        _ = ‖matToHS ρ‖ := one_mul _
        _ ≤ 1 := hdb.2.1
    calc |(momentOp π ν ρ * O).trace.re|
        ≤ ‖(momentOp π ν ρ * O).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ‖matToHS (momentOp π ν ρ)‖ * ‖matToHS O‖ := norm_trace_mul_le_hs _ _
      _ ≤ 1 * ‖matToHS O‖ := mul_le_mul_of_nonneg_right hnormM (norm_nonneg _)
      _ = ‖matToHS O‖ := one_mul _
  -- Part 1: Schatten ∞ → ∞ bound
  have hpart1 : |measureLossVar π μ ρ O - measureLossVar π (compactHaar G) ρ O| ≤
      3 * e2Inf * (schattenOneNormHerm hO) ^ 2 := by
    rw [hdiff_eq]
    have ht2 : |(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re| ≤
        e2Inf * (schattenOneNormHerm hO) ^ 2 := by
      have hA2 : ‖errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ)‖ ≤ e2Inf := by
        calc ‖errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ)‖
            ≤ e2Inf * ‖ρ ⊗ₖ ρ‖ := l2_opNorm_apply_le _ _
          _ ≤ e2Inf * 1 := mul_le_mul_of_nonneg_left hdb.2.2.2.2.1 he2Inf_nn
          _ = e2Inf := mul_one _
      calc _ ≤ ‖(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ)‖ *
              (schattenOneNormHerm hO) ^ 2 := norm_trace_mul_kronecker_le _ hO
        _ ≤ e2Inf * (schattenOneNormHerm hO) ^ 2 :=
            mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
    have ht1 : |(errorLM π hπ μ ρ * O).trace.re| ≤ e2Inf * schattenOneNormHerm hO := by
      have hA1 : ‖errorLM π hπ μ ρ‖ ≤ e2Inf := by
        calc ‖errorLM π hπ μ ρ‖
            ≤ schattenInfOpNorm (errorLM π hπ μ) * ‖ρ‖ := l2_opNorm_apply_le _ _
          _ ≤ e2Inf * 1 := mul_le_mul h8.2.2 hdb.2.2.1 (norm_nonneg _) he2Inf_nn
          _ = e2Inf := mul_one _
      calc _ ≤ ‖(errorLM π hπ μ ρ * O).trace‖ := Complex.abs_re_le_norm _
        _ ≤ ‖errorLM π hπ μ ρ‖ * schattenOneNormHerm hO :=
            norm_trace_mul_le_l2_opNorm_mul_schattenOneNormHerm _ hO
        _ ≤ e2Inf * schattenOneNormHerm hO := mul_le_mul_of_nonneg_right hA1 hO1_nn
    have hsum_m : |measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O| ≤
        2 * schattenOneNormHerm hO := by
      calc |measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O|
          ≤ |measureLossMean π μ ρ O| + |measureLossMean π (compactHaar G) ρ O| := abs_add_le _ _
        _ ≤ schattenOneNormHerm hO + schattenOneNormHerm hO :=
            add_le_add (hmean_bound_inf μ) (hmean_bound_inf (compactHaar G))
        _ = 2 * schattenOneNormHerm hO := by ring
    calc |(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re -
          (measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O) *
            (errorLM π hπ μ ρ * O).trace.re|
        ≤ |(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re| +
          |measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O| *
            |(errorLM π hπ μ ρ * O).trace.re| := by
            rw [← abs_mul]; exact abs_sub _ _
      _ ≤ e2Inf * (schattenOneNormHerm hO) ^ 2 +
          (2 * schattenOneNormHerm hO) * (e2Inf * schattenOneNormHerm hO) :=
          add_le_add ht2 (mul_le_mul hsum_m ht1 (abs_nonneg _) (mul_nonneg (by norm_num) hO1_nn))
      _ = 3 * e2Inf * (schattenOneNormHerm hO) ^ 2 := by ring
  -- Part 2: HS 2 → 2 bound
  have hpart2 : |measureLossVar π μ ρ O - measureLossVar π (compactHaar G) ρ O| ≤
      3 * e2HS * hsNormSq O := by
    rw [hdiff_eq, ← norm_matToHS_sq O]
    have ht2 : |(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re| ≤
        e2HS * ‖matToHS O‖ ^ 2 := by
      have hA2 : ‖matToHS (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ))‖ ≤ e2HS := by
        calc ‖matToHS (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ))‖
            ≤ e2HS * ‖matToHS (ρ ⊗ₖ ρ)‖ := norm_matToHS_apply_le _ _
          _ ≤ e2HS * 1 := mul_le_mul_of_nonneg_left hdb.2.2.2.1 he2HS_nn
          _ = e2HS := mul_one _
      calc _ ≤ ‖(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖matToHS (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ))‖ *
              ‖matToHS (O ⊗ₖ O)‖ := norm_trace_mul_le_hs _ _
        _ = ‖matToHS (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ))‖ *
              ‖matToHS O‖ ^ 2 := by rw [norm_matToHS_kronecker, pow_two]
        _ ≤ e2HS * ‖matToHS O‖ ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
    have ht1 : |(errorLM π hπ μ ρ * O).trace.re| ≤ e2HS * ‖matToHS O‖ := by
      have hA1 : ‖matToHS (errorLM π hπ μ ρ)‖ ≤ e2HS := by
        calc ‖matToHS (errorLM π hπ μ ρ)‖
            ≤ hsOpNorm (errorLM π hπ μ) * ‖matToHS ρ‖ := norm_matToHS_apply_le _ _
          _ ≤ e2HS * 1 := mul_le_mul h8.2.1 hdb.2.1 (norm_nonneg _) he2HS_nn
          _ = e2HS := mul_one _
      calc _ ≤ ‖(errorLM π hπ μ ρ * O).trace‖ := Complex.abs_re_le_norm _
        _ ≤ ‖matToHS (errorLM π hπ μ ρ)‖ * ‖matToHS O‖ := norm_trace_mul_le_hs _ _
        _ ≤ e2HS * ‖matToHS O‖ := mul_le_mul_of_nonneg_right hA1 (norm_nonneg _)
    have hsum_m : |measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O| ≤
        2 * ‖matToHS O‖ := by
      calc |measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O|
          ≤ |measureLossMean π μ ρ O| + |measureLossMean π (compactHaar G) ρ O| := abs_add_le _ _
        _ ≤ ‖matToHS O‖ + ‖matToHS O‖ :=
            add_le_add (hmean_bound_hs μ) (hmean_bound_hs (compactHaar G))
        _ = 2 * ‖matToHS O‖ := by ring
    calc |(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re -
          (measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O) *
            (errorLM π hπ μ ρ * O).trace.re|
        ≤ |(errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ (ρ ⊗ₖ ρ) * (O ⊗ₖ O)).trace.re| +
          |measureLossMean π μ ρ O + measureLossMean π (compactHaar G) ρ O| *
            |(errorLM π hπ μ ρ * O).trace.re| := by
            rw [← abs_mul]; exact abs_sub _ _
      _ ≤ e2HS * ‖matToHS O‖ ^ 2 + (2 * ‖matToHS O‖) * (e2HS * ‖matToHS O‖) :=
          add_le_add ht2 (mul_le_mul hsum_m ht1 (abs_nonneg _) (by positivity))
      _ = 3 * e2HS * ‖matToHS O‖ ^ 2 := by ring
  have hpart3 : |measureLossVar π μ ρ O - measureLossVar π (compactHaar G) ρ O| ≤
      3 * e2HS * (schattenOneNormHerm hO) ^ 2 := by
    refine hpart2.trans ?_
    rw [← norm_matToHS_sq O]
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_matToHS_le_schattenOneNormHerm hO) 2
    have hnn : 0 ≤ 3 * e2HS := mul_nonneg (by norm_num) he2HS_nn
    exact mul_le_mul_of_nonneg_left hle hnn
  refine ⟨hpart1, hpart2, hpart3, fun t => ?_⟩
  rw [hmμ.2.2.2 t, hmG.2.2.2 t]
  have hsubt :
      (momentOp (tensorPowRep π t) μ (tensorPowMat ρ t) * tensorPowMat O t).trace.re -
        (momentOp (tensorPowRep π t) (compactHaar G) (tensorPowMat ρ t) * tensorPowMat O t).trace.re =
      (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t) *
        tensorPowMat O t).trace.re := by
    change _ = ((momentOp (tensorPowRep π t) μ (tensorPowMat ρ t) -
      momentOp (tensorPowRep π t) (compactHaar G) (tensorPowMat ρ t)) * tensorPowMat O t).trace.re
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hsubt]
  refine ⟨?_, ?_⟩
  · have hAt_hs : ‖matToHS (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ
        (tensorPowMat ρ t))‖ ≤
        hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) := by
      calc ‖matToHS (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ
              (tensorPowMat ρ t))‖
          ≤ hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) *
              ‖matToHS (tensorPowMat ρ t)‖ := norm_matToHS_apply_le _ _
        _ ≤ hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) * 1 :=
            mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2 t).1 (hsOpNorm_nonneg _)
        _ = hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) := mul_one _
    calc |(errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t) *
            tensorPowMat O t).trace.re|
        ≤ ‖(errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t) *
            tensorPowMat O t).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ‖matToHS (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ
            (tensorPowMat ρ t))‖ * ‖matToHS (tensorPowMat O t)‖ := norm_trace_mul_le_hs _ _
      _ = ‖matToHS (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ
            (tensorPowMat ρ t))‖ * ‖matToHS O‖ ^ t := by rw [norm_matToHS_tensorPowMat]
      _ ≤ hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) * ‖matToHS O‖ ^ t :=
          mul_le_mul_of_nonneg_right hAt_hs (pow_nonneg (norm_nonneg _) t)
  · have hAt_inf : ‖errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ
        (tensorPowMat ρ t)‖ ≤
        schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) := by
      calc ‖errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t)‖
          ≤ schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) *
              ‖tensorPowMat ρ t‖ := l2_opNorm_apply_le _ _
        _ ≤ schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) * 1 :=
            mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2 t).2 (schattenInfOpNorm_nonneg _)
        _ = schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) := mul_one _
    calc |(errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t) *
            tensorPowMat O t).trace.re|
        ≤ ‖(errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t) *
            tensorPowMat O t).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ‖errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ (tensorPowMat ρ t)‖ *
            (schattenOneNormHerm hO) ^ t := norm_trace_mul_tensorPowMat_le _ hO
      _ ≤ schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) μ) *
            (schattenOneNormHerm hO) ^ t :=
          mul_le_mul_of_nonneg_right hAt_inf (pow_nonneg hO1_nn t)

/-- **Layered Theorem 3 + Formal Asymptotics (`Asymptotics.IsBigO` & `Filter.Tendsto`, `c005`)**:
For an `L`-layer PQC ensemble `E_L = layeredMeasure μ₁ L` on second-countable compact `G` with
`r := hsOpNorm (errorLM (twoCopyRep π) _ μ₁) < 1` (e.g. from Lemma 6):
1. For every `L ≥ 1`:
   `|Var_{E_L}[ℓ] - Var_G[ℓ]| ≤ 3 * r ^ L * hsNormSq O ≤ 3 * r ^ L * ‖O‖₁²`;
2. `Var_{E_L}[ℓ] - Var_G[ℓ] = O(r ^ L)` as `L → ∞` (`Asymptotics.IsBigO`);
3. `Var_{E_L}[ℓ] → Var_G[ℓ]` as `L → ∞` (`Filter.Tendsto`). -/
theorem theorem3_layered_asymptotic_convergence [Nonempty A] [SecondCountableTopology G]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    (μ₁ : Measure G) [IsProbabilityMeasure μ₁]
    {ρ O : Matrix A A ℂ} (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hO : O.IsHermitian)
    (hr : hsOpNorm (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ₁) < 1) :
    let r := hsOpNorm (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) μ₁)
    (∀ L : ℕ, 1 ≤ L →
      |measureLossVar π (layeredMeasure μ₁ L) ρ O - measureLossVar π (compactHaar G) ρ O| ≤
        3 * r ^ L * hsNormSq O ∧
      |measureLossVar π (layeredMeasure μ₁ L) ρ O - measureLossVar π (compactHaar G) ρ O| ≤
        3 * r ^ L * (schattenOneNormHerm hO) ^ 2) ∧
    (fun L : ℕ => measureLossVar π (layeredMeasure μ₁ L) ρ O - measureLossVar π (compactHaar G) ρ O)
      =O[atTop] (fun L : ℕ => r ^ L) ∧
    Tendsto (fun L : ℕ => measureLossVar π (layeredMeasure μ₁ L) ρ O)
      atTop (nhds (measureLossVar π (compactHaar G) ρ O)) := by
  intro r
  have hr_nn : 0 ≤ r := hsOpNorm_nonneg _
  have hLbound : ∀ L : ℕ, 1 ≤ L →
      |measureLossVar π (layeredMeasure μ₁ L) ρ O - measureLossVar π (compactHaar G) ρ O| ≤
        3 * r ^ L * hsNormSq O ∧
      |measureLossVar π (layeredMeasure μ₁ L) ρ O - measureLossVar π (compactHaar G) ρ O| ≤
        3 * r ^ L * (schattenOneNormHerm hO) ^ 2 := by
    intro L hL
    have h3 := theorem3_and_remark1_unconditional π hπ (layeredMeasure μ₁ L) hρ_psd hρ_tr hO
    have h7 := (lemma7_errorOp_eq_pow_and_spectral_norm (twoCopyRep π) (continuous_twoCopyRep π hπ) μ₁ hL).2.1
    refine ⟨h3.2.1.trans ?_, h3.2.2.1.trans ?_⟩
    · have hnn : 0 ≤ hsNormSq O := hsNormSq_nonneg O
      nlinarith
    · have hnn : 0 ≤ (schattenOneNormHerm hO) ^ 2 := sq_nonneg _
      nlinarith
  have hbigO :
      (fun L : ℕ => measureLossVar π (layeredMeasure μ₁ L) ρ O - measureLossVar π (compactHaar G) ρ O)
        =O[atTop] (fun L : ℕ => r ^ L) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 * hsNormSq O, Filter.eventually_atTop.mpr ⟨1, fun L hL => ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hr_nn L)]
    linarith [(hLbound L hL).1]
  have htend_diff : Tendsto
      (fun L : ℕ => measureLossVar π (layeredMeasure μ₁ L) ρ O - measureLossVar π (compactHaar G) ρ O)
      atTop (nhds 0) :=
    hbigO.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr)
  have htend : Tendsto (fun L : ℕ => measureLossVar π (layeredMeasure μ₁ L) ρ O)
      atTop (nhds (measureLossVar π (compactHaar G) ρ O)) := by
    have hadd := htend_diff.add tendsto_const_nhds (b := measureLossVar π (compactHaar G) ρ O)
    simpa [sub_add_cancel] using hadd
  exact ⟨hLbound, hbigO, htend⟩

end MomentSuperoperators

/-! ### 4D. Concrete Mixing Architectures (`c005`) -/

section ConcreteMixingArchitectures

/-- Uniform discrete probability measure on a finite family `pts : Fin m → G` (`m > 0`). -/
def uniformFiniteMeasure {G : Type*} [MeasurableSpace G] {m : ℕ}
    (pts : Fin m → G) : Measure G :=
  ((m : ℝ≥0∞)⁻¹) • (Finset.univ.sum fun k : Fin m => Measure.dirac (pts k))

theorem uniformFiniteMeasure_isProbabilityMeasure {G : Type*} [MeasurableSpace G]
    {m : ℕ} (hm : 0 < m) (pts : Fin m → G) :
    IsProbabilityMeasure (uniformFiniteMeasure pts) := by
  refine ⟨?_⟩
  unfold uniformFiniteMeasure
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  exact ENNReal.inv_mul_cancel hm0 hmt

private theorem integral_finset_sum_dirac {G E : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (pts : ι → G) (f : G → E) :
    ∫ g : G, f g ∂(s.sum fun k => Measure.dirac (pts k)) = ∑ k ∈ s, f (pts k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : Integrable f (Measure.dirac (pts a)) := integrable_dirac (by simp)
      have h2 : Integrable f (s.sum fun k => Measure.dirac (pts k)) := by
        clear h1 ih ha a
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
            rw [Finset.sum_insert hb]
            exact (integrable_dirac (by simp)).add_measure iht
      rw [MeasureTheory.integral_add_measure h1 h2, MeasureTheory.integral_dirac, ih]

private theorem integral_uniformFiniteMeasure {G E : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (pts : Fin m → G) (f : G → E) :
    ∫ g : G, f g ∂(uniformFiniteMeasure pts) = ((m : ℝ)⁻¹) • ∑ k : Fin m, f (pts k) := by
  unfold uniformFiniteMeasure
  rw [MeasureTheory.integral_smul_measure, integral_finset_sum_dirac]
  have htoReal : ((m : ℝ≥0∞)⁻¹).toReal = (m : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [htoReal]

private theorem uniformFiniteMeasure_isInvInvariant_of_equiv {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {m : ℕ} (pts : Fin m → G) (e : Fin m ≃ Fin m)
    (he : ∀ k : Fin m, (pts k)⁻¹ = pts (e k)) :
    (uniformFiniteMeasure pts).IsInvInvariant := by
  refine ⟨?_⟩
  rw [Measure.inv_def]
  refine Measure.ext fun s hs => ?_
  have hinv_meas : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  rw [Measure.map_apply hinv_meas hs]
  unfold uniformFiniteMeasure
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  congr 1
  have hterm : ∀ k : Fin m, Measure.dirac (pts k) (Inv.inv ⁻¹' s) = Measure.dirac (pts (e k)) s := by
    intro k
    rw [Measure.dirac_apply' _ (hinv_meas hs), Measure.dirac_apply' _ hs, ← he k]
    rfl
  simp_rw [hterm]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Exact Hilbert–Schmidt operator norm from an explicit finite pairwise HS-orthogonal
eigenbasis `B : Fin (card (N × N)) → Matrix N N ℂ` with real eigenvalues `ev`. -/
theorem hsOpNorm_eq_of_orthogonal_eigenbasis
    {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (B : Fin (Fintype.card (N × N)) → Matrix N N ℂ)
    (ev : Fin (Fintype.card (N × N)) → ℝ)
    (hBne : ∀ i, B i ≠ 0)
    (hBorth : ∀ i j, i ≠ j → hsInner (B i) (B j) = 0)
    (hBeig : ∀ i, Φ (B i) = (ev i : ℂ) • B i) :
    have : Nonempty (Fin (Fintype.card (N × N))) := Fin.pos_iff_nonempty.mp Fintype.card_pos
    hsOpNorm Φ = Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |ev i|) := by
  have : Nonempty (Fin (Fintype.card (N × N))) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  -- Normalize `matToHS (B i)` to an orthonormal basis `e` of `EuclideanSpace ℂ (N × N)`
  let v : Fin (Fintype.card (N × N)) → EuclideanSpace ℂ (N × N) :=
    fun i => ((‖matToHS (B i)‖⁻¹ : ℝ) : ℂ) • matToHS (B i)
  have hBnorm_pos : ∀ i, 0 < ‖matToHS (B i)‖ := fun i =>
    norm_pos_iff.mpr fun h0 => hBne i ((matToHS (N := N)).injective (by simpa using h0))
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, inner_smul_left, inner_smul_right, inner_matToHS]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ← inner_matToHS, inner_self_eq_norm_sq_to_K]
      have hne : ‖matToHS (B i)‖ ≠ 0 := ne_of_gt (hBnorm_pos i)
      simp only [Complex.conj_ofReal]
      change (((‖matToHS (B i)‖⁻¹ : ℝ) : ℂ) * (((‖matToHS (B i)‖⁻¹ : ℝ) : ℂ) *
          ((‖matToHS (B i)‖ : ℂ) ^ 2))) = 1
      have hcalc : (((‖matToHS (B i)‖⁻¹ : ℝ) : ℂ) * (((‖matToHS (B i)‖⁻¹ : ℝ) : ℂ) *
          ((‖matToHS (B i)‖ : ℂ) ^ 2))) =
          (((‖matToHS (B i)‖⁻¹ * ‖matToHS (B i)‖⁻¹ * ‖matToHS (B i)‖ ^ 2 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hcalc]
      have hr : ‖matToHS (B i)‖⁻¹ * ‖matToHS (B i)‖⁻¹ * ‖matToHS (B i)‖ ^ 2 = 1 := by
        field_simp [hne]
      rw [hr]; simp
    · rw [ite_eq_right hij, hBorth i j hij, mul_zero, mul_zero]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (N × N)) = Fintype.card (N × N) :=
    finrank_euclideanSpace
  let b := basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent
    (by rw [hfin, Fintype.card_fin])
  have hb_eq : ⇑b = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent
      (by rw [hfin, Fintype.card_fin])
  let e : OrthonormalBasis (Fin (Fintype.card (N × N))) ℂ (EuclideanSpace ℂ (N × N)) :=
    OrthonormalBasis.mk hv_orth (by rw [← hb_eq, b.span_eq])
  have he_apply : ∀ i, e i = v i := fun i => by
    simp [e]
  have hT_eig : ∀ i, toHSCLM Φ (e i) = (ev i : ℂ) • e i := by
    intro i
    rw [he_apply i]
    simp only [v, map_smul, toHSCLM_apply, hBeig i]
    rw [smul_comm]
  let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i => |ev i|)
  have hM_nn : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin (Fintype.card (N × N)))›
    exact le_trans (abs_nonneg (ev i₀)) (Finset.le_sup' (f := fun j => |ev j|) (Finset.mem_univ i₀))
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun u => ?_
    have hexp : u = ∑ i : Fin (Fintype.card (N × N)), e.repr u i • e i := (e.sum_repr u).symm
    have hact : toHSCLM Φ u = ∑ i : Fin (Fintype.card (N × N)), ((ev i : ℂ) * e.repr u i) • e i := by
      conv_lhs => rw [hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hT_eig i, smul_smul, mul_comm]
    have hrepr_act : ∀ i, e.repr (toHSCLM Φ u) i = (ev i : ℂ) * e.repr u i := by
      intro i
      rw [hact, map_sum]
      change (∑ j, e.repr (((ev j : ℂ) * e.repr u j) • e j)).ofLp i = _
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [map_smul, e.repr_self, EuclideanSpace.single]
      · intro j _ hji
        simp only [map_smul, e.repr_self, PiLp.smul_apply, smul_eq_mul]
        have h0 : (EuclideanSpace.single j (1 : ℂ)).ofLp i = 0 := by
          simp [EuclideanSpace.single, hji.symm]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsq : ‖toHSCLM Φ u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
      rw [mul_pow, ← e.repr.norm_map (toHSCLM Φ u), ← e.repr.norm_map u,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hrepr_act i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hle : |ev i| ≤ M := Finset.le_sup' (f := fun j => |ev j|) (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hle 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _))).mp hsq
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |ev i|)
    have hle := (toHSCLM Φ).le_opNorm (e i₀)
    rw [hT_eig i₀, norm_smul, Complex.norm_real, Real.norm_eq_abs, e.orthonormal.1 i₀, mul_one,
      mul_one, ← hi₀] at hle
    exact hle

/-! #### Architecture 1: Single-Qubit Random `X`/`Z` Pauli-Axis Rotation Layer (`Δ_1 = 1/2, Δ_2 = 1/4`) -/

/-- Explicit 8-element inversion-invariant gate set `{I, S_z, Z, S_z†, I, S_x, X, S_x†}` in `U(2)`
realizing the exact `t = 1, 2` moment operator `M = (1/2)(P_Z + P_X)` of continuous random
`X`/`Z` Pauli-axis rotations `½ Unif(e^{-iθZ}) + ½ Unif(e^{-iθX})`. -/
def xzGateMat : Fin 8 → Matrix Bool Bool ℂ
  | 0 => Matrix.of fun a b => if a = b then 1 else 0
  | 1 => Matrix.of fun a b => if a = b then (if a = false then 1 else Complex.I) else 0
  | 2 => Matrix.of fun a b => if a = b then (if a = false then 1 else -1) else 0
  | 3 => Matrix.of fun a b => if a = b then (if a = false then 1 else -Complex.I) else 0
  | 4 => Matrix.of fun a b => if a = b then 1 else 0
  | 5 => Matrix.of fun a b =>
      if a = b then ((1 + Complex.I) / 2) else ((1 - Complex.I) / 2)
  | 6 => Matrix.of fun a b => if a = b then 0 else 1
  | 7 => Matrix.of fun a b =>
      if a = b then ((1 - Complex.I) / 2) else ((1 + Complex.I) / 2)

theorem xzGateMat_mem_unitaryGroup (k : Fin 8) :
    xzGateMat k ∈ Matrix.unitaryGroup Bool ℂ := by
  have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  fin_cases k <;> ext a b <;> cases a <;> cases b <;>
    simp [xzGateMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_I, hstar2] <;>
    (ring_nf; try simp only [Complex.I_sq]; try norm_num)

/-- `xzGateMat` as elements of `U(Bool)`. -/
def xzGate (k : Fin 8) : Matrix.unitaryGroup Bool ℂ :=
  ⟨xzGateMat k, xzGateMat_mem_unitaryGroup k⟩

/-- Single-layer probability measure on `U(2)` for random `X`/`Z` Pauli-axis rotations. -/
def xzLayerMeasure [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] :
    Measure (Matrix.unitaryGroup Bool ℂ) :=
  uniformFiniteMeasure xzGate

private def xzPauliImage : Fin 8 → Fin 4 → Matrix Bool Bool ℂ
  | 0, p => pauli1 p
  | 1, 0 => pauli1 0
  | 1, 1 => pauli1 2
  | 1, 2 => -pauli1 1
  | 1, 3 => pauli1 3
  | 2, 0 => pauli1 0
  | 2, 1 => -pauli1 1
  | 2, 2 => -pauli1 2
  | 2, 3 => pauli1 3
  | 3, 0 => pauli1 0
  | 3, 1 => -pauli1 2
  | 3, 2 => pauli1 1
  | 3, 3 => pauli1 3
  | 4, p => pauli1 p
  | 5, 0 => pauli1 0
  | 5, 1 => pauli1 1
  | 5, 2 => pauli1 3
  | 5, 3 => -pauli1 2
  | 6, 0 => pauli1 0
  | 6, 1 => pauli1 1
  | 6, 2 => -pauli1 2
  | 6, 3 => -pauli1 3
  | 7, 0 => pauli1 0
  | 7, 1 => pauli1 1
  | 7, 2 => -pauli1 3
  | 7, 3 => pauli1 2

private theorem adConj_xzGate_pauli1 (k : Fin 8) (p : Fin 4) :
    adConj (xzGate k : Matrix Bool Bool ℂ) (pauli1 p) = xzPauliImage k p := by
  have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  fin_cases k
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.conj_I]
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.conj_I]
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.conj_I, hstar2] <;> (ring_nf; try simp only [Complex.I_sq]; try norm_num)
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · fin_cases p <;> ext a b <;> cases a <;> cases b <;>
      simp [adConj, xzGate, xzGateMat, xzPauliImage, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.conj_I, hstar2] <;> (ring_nf; try simp only [Complex.I_sq]; try norm_num)

private theorem xzLayer_haar_kill_of_eig_ne_one
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)]
    [CompactSpace (Matrix.unitaryGroup Bool ℂ)]
    [IsProbabilityMeasure (xzLayerMeasure : Measure (Matrix.unitaryGroup Bool ℂ))]
    {M : Type} [Fintype M] [DecidableEq M]
    (π : Matrix.unitaryGroup Bool ℂ →* Matrix.unitaryGroup M ℂ) (hπ : Continuous π)
    (X : Matrix M M ℂ) (c : ℂ) (hc : c ≠ 1)
    (hMeig : momentLM π hπ xzLayerMeasure X = c • X) :
    errorLM π hπ xzLayerMeasure X = c • X := by
  have habs := haarMomentLM_absorption π hπ xzLayerMeasure
  have hMG : haarMomentLM π hπ X = 0 := by
    have h1 : haarMomentLM π hπ (momentLM π hπ xzLayerMeasure X) = haarMomentLM π hπ X :=
      LinearMap.congr_fun habs.1 X
    rw [hMeig, map_smul] at h1
    have hsub : (c - 1) • haarMomentLM π hπ X = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc)
  change momentLM π hπ xzLayerMeasure X - haarMomentLM π hπ X = c • X
  rw [hMeig, hMG, sub_zero]

private theorem xzLayer_hsOpNorm_one
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)]
    [CompactSpace (Matrix.unitaryGroup Bool ℂ)]
    [IsProbabilityMeasure (xzLayerMeasure : Measure (Matrix.unitaryGroup Bool ℂ))] :
    hsOpNorm (errorLM (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)) continuous_id xzLayerMeasure) =
      1 / 2 := by
  have hmom1_sum : ∀ X : Matrix Bool Bool ℂ,
      momentLM (MonoidHom.id _) continuous_id xzLayerMeasure X =
        ((8 : ℝ)⁻¹ : ℂ) • ∑ k : Fin 8, adConj (xzGate k : Matrix Bool Bool ℂ) X := by
    intro X
    change momentOp (MonoidHom.id _) xzLayerMeasure X = _
    rw [momentOp_eq_bochner_integral (MonoidHom.id _) continuous_id xzLayerMeasure X]
    unfold xzLayerMeasure
    change ∫ g : Matrix.unitaryGroup Bool ℂ, adConj (g : Matrix Bool Bool ℂ) X ∂(uniformFiniteMeasure xzGate) = _
    rw [integral_uniformFiniteMeasure xzGate (fun g => adConj (g : Matrix Bool Bool ℂ) X)]
    ext a b; simp [Complex.real_smul]
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  let B1 : Fin (Fintype.card (Bool × Bool)) → Matrix Bool Bool ℂ :=
    fun i => pauli1 (i.cast hcard)
  let ev1 : Fin (Fintype.card (Bool × Bool)) → ℝ :=
    fun i => (![0, 1 / 2, 0, 1 / 2] : Fin 4 → ℝ) (i.cast hcard)
  have hM1 : ∀ p : Fin 4,
      momentLM (MonoidHom.id _) continuous_id xzLayerMeasure (pauli1 p) =
        ((![1, 1 / 2, 0, 1 / 2] : Fin 4 → ℝ) p : ℂ) • pauli1 p := by
    intro p
    rw [hmom1_sum, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    fin_cases p <;>
      (dsimp only [xzPauliImage]; ext a b; simp; try ring)
  have hB1_ne : ∀ i, B1 i ≠ 0 := by
    intro i h0
    have hhs := hsInner_pauli1 (i.cast hcard) (i.cast hcard)
    rw [ite_eq_left rfl] at hhs
    change pauli1 (i.cast hcard) = 0 at h0
    rw [h0] at hhs
    simp [hsInner] at hhs
  have hB1_orth : ∀ i j, i ≠ j → hsInner (B1 i) (B1 j) = 0 := by
    intro i j hij
    dsimp only [B1]
    rw [hsInner_pauli1]
    have hne : i.cast hcard ≠ j.cast hcard := fun h => hij (by ext; exact congrArg Fin.val h)
    rw [ite_eq_right hne]
  have hB1_eig_p : ∀ p : Fin 4,
      errorLM (MonoidHom.id _) continuous_id xzLayerMeasure (pauli1 p) =
        ((![0, 1 / 2, 0, 1 / 2] : Fin 4 → ℝ) p : ℂ) • pauli1 p := by
    intro p
    fin_cases p
    · have hcomm : pauli1 0 ∈ repCommutant (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)) := by
        intro g
        have hI : pauli1 0 = (1 : Matrix Bool Bool ℂ) := by
          ext a b; cases a <;> cases b <;> simp [pauli1]
        rw [hI]
        unfold adConj
        rw [Matrix.mul_one]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp g.2
      change momentLM _ _ xzLayerMeasure (pauli1 0) -
        momentLM _ _ (compactHaar _) (pauli1 0) = _
      rw [(lemma5_momentOp_contraction_and_eigenvalues _ continuous_id xzLayerMeasure).2.2.2 _ hcomm,
        (lemma5_momentOp_contraction_and_eigenvalues _ continuous_id (compactHaar _)).2.2.2 _ hcomm,
        sub_self]
      simp
    · exact xzLayer_haar_kill_of_eig_ne_one _ continuous_id _ _ (by norm_num) (by simpa using hM1 1)
    · exact xzLayer_haar_kill_of_eig_ne_one _ continuous_id _ _ (by norm_num) (by simpa using hM1 2)
    · exact xzLayer_haar_kill_of_eig_ne_one _ continuous_id _ _ (by norm_num) (by simpa using hM1 3)
  have hB1_eig : ∀ i,
      errorLM (MonoidHom.id _) continuous_id xzLayerMeasure (B1 i) = (ev1 i : ℂ) • B1 i :=
    fun i => hB1_eig_p (i.cast hcard)
  rw [hsOpNorm_eq_of_orthogonal_eigenbasis _ B1 ev1 hB1_ne hB1_orth hB1_eig]
  apply le_antisymm
  · have hsup1_p : ∀ p : Fin 4, |(![0, 1 / 2, 0, 1 / 2] : Fin 4 → ℝ) p| ≤ 1 / 2 := by
      intro p; fin_cases p <;> norm_num
    exact Finset.sup'_le _ _ fun i _ => hsup1_p (i.cast hcard)
  · have h1 := Finset.le_sup' (f := fun i : Fin (Fintype.card (Bool × Bool)) => |ev1 i|)
      (Finset.mem_univ ⟨1, by decide⟩)
    have h1' : |ev1 ⟨1, by decide⟩| = 1 / 2 := by
      change |(![0, 1 / 2, 0, 1 / 2] : Fin 4 → ℝ) 1| = 1 / 2
      norm_num
    linarith

private def xzTerms : Fin 16 → List (ℤ × Fin 4 × Fin 4)
  | 0 => [(1, 0, 0)]
  | 1 => [(1, 1, 1), (1, 2, 2), (1, 3, 3)]
  | 2 => [(1, 1, 1), (-1, 3, 3)]
  | 3 => [(1, 0, 3)]
  | 4 => [(1, 3, 0)]
  | 5 => [(1, 0, 1)]
  | 6 => [(1, 1, 0)]
  | 7 => [(1, 1, 2), (-1, 2, 1)]
  | 8 => [(1, 2, 3), (-1, 3, 2)]
  | 9 => [(1, 1, 1), (-2, 2, 2), (1, 3, 3)]
  | 10 => [(1, 0, 2)]
  | 11 => [(1, 2, 0)]
  | 12 => [(1, 1, 3)]
  | 13 => [(1, 3, 1)]
  | 14 => [(1, 1, 2), (1, 2, 1)]
  | _ => [(1, 2, 3), (1, 3, 2)]

private def xzEvalTerms (P : Fin 4 → Fin 4 → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    List (ℤ × Fin 4 × Fin 4) → Matrix (Bool × Bool) (Bool × Bool) ℂ
  | [] => 0
  | (c, p, q) :: rest => (c : ℂ) • P p q + xzEvalTerms P rest

private def xzDotTerms1 (c₁ : ℤ) (pq₁ : Fin 4 × Fin 4) : List (ℤ × Fin 4 × Fin 4) → ℤ
  | [] => 0
  | (c₂, pq₂) :: rest => (if pq₁ == pq₂ then c₁ * c₂ else 0) + xzDotTerms1 c₁ pq₁ rest

private def xzDotTerms : List (ℤ × Fin 4 × Fin 4) → List (ℤ × Fin 4 × Fin 4) → ℤ
  | [], _ => 0
  | (c₁, pq₁) :: rest, l₂ => xzDotTerms1 c₁ pq₁ l₂ + xzDotTerms rest l₂

private theorem xzLayer_hsOpNorm_two
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)]
    [CompactSpace (Matrix.unitaryGroup Bool ℂ)]
    [IsProbabilityMeasure (xzLayerMeasure : Measure (Matrix.unitaryGroup Bool ℂ))] :
    hsOpNorm (errorLM (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)))
      (continuous_twoCopyRep _ continuous_id) xzLayerMeasure) = 3 / 4 := by
  have hmom2_sum : ∀ X : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id) xzLayerMeasure X =
        ((8 : ℝ)⁻¹ : ℂ) • ∑ k : Fin 8,
          adConj ((xzGate k : Matrix Bool Bool ℂ) ⊗ₖ (xzGate k : Matrix Bool Bool ℂ)) X := by
    intro X
    change momentOp (twoCopyRep (MonoidHom.id _)) xzLayerMeasure X = _
    rw [momentOp_eq_bochner_integral (twoCopyRep (MonoidHom.id _))
      (continuous_twoCopyRep _ continuous_id) xzLayerMeasure X]
    unfold xzLayerMeasure
    rw [integral_uniformFiniteMeasure xzGate]
    ext a b; simp [twoCopyRep, Complex.real_smul]
  let P (p q : Fin 4) : Matrix (Bool × Bool) (Bool × Bool) ℂ := pauli1 p ⊗ₖ pauli1 q
  have had_kron : ∀ (k : Fin 8) (p q : Fin 4),
      adConj ((xzGate k : Matrix Bool Bool ℂ) ⊗ₖ (xzGate k : Matrix Bool Bool ℂ)) (P p q) =
        adConj (xzGate k : Matrix Bool Bool ℂ) (pauli1 p) ⊗ₖ
          adConj (xzGate k : Matrix Bool Bool ℂ) (pauli1 q) := by
    intro k p q
    unfold adConj P
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hhs_P : ∀ p₁ q₁ p₂ q₂ : Fin 4,
      hsInner (P p₁ q₁) (P p₂ q₂) = if p₁ = p₂ ∧ q₁ = q₂ then 4 else 0 := by
    intro p₁ q₁ p₂ q₂
    unfold hsInner P
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    change hsInner (pauli1 p₁) (pauli1 p₂) * hsInner (pauli1 q₁) (pauli1 q₂) = _
    rw [hsInner_pauli1, hsInner_pauli1]
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;> simp [hp, hq]
    norm_num
  have hM2_P : ∀ p q : Fin 4,
      momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
          xzLayerMeasure (P p q) =
        ((8 : ℝ)⁻¹ : ℂ) • ∑ k : Fin 8,
          (adConj (xzGate k : Matrix Bool Bool ℂ) (pauli1 p) ⊗ₖ
           adConj (xzGate k : Matrix Bool Bool ℂ) (pauli1 q)) := by
    intro p q
    rw [hmom2_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => had_kron k p q
  have hkron_neg_l : ∀ (A B : Matrix Bool Bool ℂ), (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
    intro A B; ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
  have hkron_neg_r : ∀ (A B : Matrix Bool Bool ℂ), A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
    intro A B; ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
  have hM2_00 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 0 0) = P 0 0 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 0 0 + P 0 0 + P 0 0 + P 0 0 + P 0 0 + P 0 0 + P 0 0 + P 0 0) = P 0 0
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_ofNat]; ring
  have hM2_03 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 0 3) = ((1 / 2 : ℝ) : ℂ) • P 0 3 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_r]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 0 3 + P 0 3 + P 0 3 + P 0 3 + P 0 3 + (-P 0 2) + (-P 0 3) + P 0 2) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_30 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 3 0) = ((1 / 2 : ℝ) : ℂ) • P 3 0 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 3 0 + P 3 0 + P 3 0 + P 3 0 + P 3 0 + (-P 2 0) + (-P 3 0) + P 2 0) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_01 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 0 1) = ((1 / 2 : ℝ) : ℂ) • P 0 1 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_r]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 0 1 + P 0 2 + (-P 0 1) + (-P 0 2) + P 0 1 + P 0 1 + P 0 1 + P 0 1) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_10 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 1 0) = ((1 / 2 : ℝ) : ℂ) • P 1 0 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 1 0 + P 2 0 + (-P 1 0) + (-P 2 0) + P 1 0 + P 1 0 + P 1 0 + P 1 0) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_02 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 0 2) = 0 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_r]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 0 2 + (-P 0 1) + (-P 0 2) + P 0 1 + P 0 2 + P 0 3 + (-P 0 2) + (-P 0 3)) = 0
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hM2_20 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 2 0) = 0 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 2 0 + (-P 1 0) + (-P 2 0) + P 1 0 + P 2 0 + P 3 0 + (-P 2 0) + (-P 3 0)) = 0
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hM2_13 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 1 3) = 0 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 1 3 + P 2 3 + (-P 1 3) + (-P 2 3) + P 1 3 + (-P 1 2) + (-P 1 3) + P 1 2) = 0
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hM2_31 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 3 1) = 0 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 3 1 + P 3 2 + (-P 3 1) + (-P 3 2) + P 3 1 + (-P 2 1) + (-P 3 1) + P 2 1) = 0
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hM2_12 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 1 2) = ((1 / 4 : ℝ) : ℂ) • (P 1 2 - P 2 1) := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r, neg_neg]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 1 2 + (-P 2 1) + P 1 2 + (-P 2 1) + P 1 2 + P 1 3 + (-P 1 2) + (-P 1 3)) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_21 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 2 1) = ((1 / 4 : ℝ) : ℂ) • (P 2 1 - P 1 2) := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r, neg_neg]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 2 1 + (-P 1 2) + P 2 1 + (-P 1 2) + P 2 1 + P 3 1 + (-P 2 1) + (-P 3 1)) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_23 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 2 3) = ((1 / 4 : ℝ) : ℂ) • (P 2 3 - P 3 2) := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r, neg_neg]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 2 3 + (-P 1 3) + (-P 2 3) + P 1 3 + P 2 3 + (-P 3 2) + P 2 3 + (-P 3 2)) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_32 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 3 2) = ((1 / 4 : ℝ) : ℂ) • (P 3 2 - P 2 3) := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r, neg_neg]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 3 2 + (-P 3 1) + (-P 3 2) + P 3 1 + P 3 2 + (-P 2 3) + P 3 2 + (-P 2 3)) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_11 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 1 1) = ((3 / 4 : ℝ) : ℂ) • P 1 1 + ((1 / 4 : ℝ) : ℂ) • P 2 2 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r, neg_neg]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 1 1 + P 2 2 + P 1 1 + P 2 2 + P 1 1 + P 1 1 + P 1 1 + P 1 1) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_22 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 2 2) =
        ((1 / 4 : ℝ) : ℂ) • P 1 1 + ((1 / 2 : ℝ) : ℂ) • P 2 2 + ((1 / 4 : ℝ) : ℂ) • P 3 3 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r, neg_neg]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 2 2 + P 1 1 + P 2 2 + P 1 1 + P 2 2 + P 3 3 + P 2 2 + P 3 3) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hM2_33 : momentLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
      xzLayerMeasure (P 3 3) = ((1 / 4 : ℝ) : ℂ) • P 2 2 + ((3 / 4 : ℝ) : ℂ) • P 3 3 := by
    rw [hM2_P, Fin.sum_univ_eight]
    simp_rw [adConj_xzGate_pauli1]
    dsimp only [xzPauliImage]
    simp only [hkron_neg_l, hkron_neg_r, neg_neg]
    change ((8 : ℝ)⁻¹ : ℂ) • (P 3 3 + P 3 3 + P 3 3 + P 3 3 + P 3 3 + P 2 2 + P 3 3 + P 2 2) = _
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  have hcard16 : Fintype.card ((Bool × Bool) × (Bool × Bool)) = 16 := by decide
  let B2_raw : Fin 16 → Matrix (Bool × Bool) (Bool × Bool) ℂ
    | 0 => P 0 0
    | 1 => P 1 1 + P 2 2 + P 3 3
    | 2 => P 1 1 - P 3 3
    | 3 => P 0 3
    | 4 => P 3 0
    | 5 => P 0 1
    | 6 => P 1 0
    | 7 => P 1 2 - P 2 1
    | 8 => P 2 3 - P 3 2
    | 9 => P 1 1 - (2 : ℂ) • P 2 2 + P 3 3
    | 10 => P 0 2
    | 11 => P 2 0
    | 12 => P 1 3
    | 13 => P 3 1
    | 14 => P 1 2 + P 2 1
    | _ => P 2 3 + P 3 2
  let ev2_raw : Fin 16 → ℝ
    | 2 => 3 / 4
    | 3 => 1 / 2 | 4 => 1 / 2 | 5 => 1 / 2 | 6 => 1 / 2 | 7 => 1 / 2 | 8 => 1 / 2
    | 9 => 1 / 4
    | _ => 0
  have hcomm_00 : P 0 0 ∈ repCommutant (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ))) := by
    intro g
    have hI : P 0 0 = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [P, pauli1]
    rw [hI]
    unfold adConj
    rw [Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (twoCopyRep (MonoidHom.id _) g).2
  have hcomm_S : P 1 1 + P 2 2 + P 3 3 ∈
      repCommutant (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ))) := by
    let swapB : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
    have hdecomp : P 1 1 + P 2 2 + P 3 3 = (2 : ℂ) • swapB - P 0 0 := by
      ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
        simp [P, pauli1, swapB] <;> ring_nf
    have hswap_comm : swapB ∈ repCommutant (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ))) := by
      intro g
      set U : Matrix Bool Bool ℂ := (g : Matrix Bool Bool ℂ)
      have hmul : (U ⊗ₖ U) * swapB = swapB * (U ⊗ₖ U) := by
        ext ⟨a, b⟩ ⟨c, d⟩
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [Matrix.mul_apply, swapB, Matrix.kroneckerMap_apply, Fintype.sum_prod_type] <;> ring
      change (U ⊗ₖ U) * swapB * (U ⊗ₖ U)ᴴ = swapB
      rw [hmul, Matrix.mul_assoc]
      have hUU : (U ⊗ₖ U) * (U ⊗ₖ U)ᴴ = 1 := by
        simpa [twoCopyRep, Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (twoCopyRep (MonoidHom.id _) g).2
      rw [hUU, Matrix.mul_one]
    intro g
    rw [hdecomp]
    have hsub : adConj (twoCopyRep (MonoidHom.id _) g : Matrix (Bool × Bool) (Bool × Bool) ℂ)
        ((2 : ℂ) • swapB - P 0 0) =
        (2 : ℂ) • adConj (twoCopyRep (MonoidHom.id _) g : Matrix (Bool × Bool) (Bool × Bool) ℂ) swapB -
          adConj (twoCopyRep (MonoidHom.id _) g : Matrix (Bool × Bool) (Bool × Bool) ℂ) (P 0 0) := by
      simp [adConj, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub, hswap_comm g, hcomm_00 g]
  -- Sparse 1–3 term representation of each eigenvector for instant HS-orthogonality
  have hB2_terms : ∀ i : Fin 16, B2_raw i = xzEvalTerms P (xzTerms i) := by
    intro i
    fin_cases i
    · change P 0 0 = xzEvalTerms P [(1, 0, 0)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 1 1 + P 2 2 + P 3 3 = xzEvalTerms P [(1, 1, 1), (1, 2, 2), (1, 3, 3)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 1 1 - P 3 3 = xzEvalTerms P [(1, 1, 1), (-1, 3, 3)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 0 3 = xzEvalTerms P [(1, 0, 3)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 3 0 = xzEvalTerms P [(1, 3, 0)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 0 1 = xzEvalTerms P [(1, 0, 1)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 1 0 = xzEvalTerms P [(1, 1, 0)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 1 2 - P 2 1 = xzEvalTerms P [(1, 1, 2), (-1, 2, 1)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 2 3 - P 3 2 = xzEvalTerms P [(1, 2, 3), (-1, 3, 2)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 1 1 - (2 : ℂ) • P 2 2 + P 3 3 = xzEvalTerms P [(1, 1, 1), (-2, 2, 2), (1, 3, 3)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 0 2 = xzEvalTerms P [(1, 0, 2)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 2 0 = xzEvalTerms P [(1, 2, 0)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 1 3 = xzEvalTerms P [(1, 1, 3)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 3 1 = xzEvalTerms P [(1, 3, 1)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 1 2 + P 2 1 = xzEvalTerms P [(1, 1, 2), (1, 2, 1)]
      dsimp only [xzEvalTerms]; push_cast; module
    · change P 2 3 + P 3 2 = xzEvalTerms P [(1, 2, 3), (1, 3, 2)]
      dsimp only [xzEvalTerms]; push_cast; module
  have hhs_add_l : ∀ X Y Z : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      hsInner (X + Y) Z = hsInner X Z + hsInner Y Z := by
    intro X Y Z; simp [hsInner, Matrix.add_mul]
  have hhs_add_r : ∀ X Y Z : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      hsInner X (Y + Z) = hsInner X Y + hsInner X Z := by
    intro X Y Z; simp [hsInner, Matrix.mul_add]
  have hhs_terms1 : ∀ (c₁ : ℤ) (pq₁ : Fin 4 × Fin 4) (l₂ : List (ℤ × Fin 4 × Fin 4)),
      hsInner ((c₁ : ℂ) • P pq₁.1 pq₁.2) (xzEvalTerms P l₂) =
        (4 : ℂ) * (xzDotTerms1 c₁ pq₁ l₂ : ℂ) := by
    intro c₁ pq₁ l₂
    induction l₂ with
    | nil => simp [xzEvalTerms, xzDotTerms1, hsInner]
    | cons hd tl ih =>
        rcases hd with ⟨c₂, p₂, q₂⟩
        change hsInner ((c₁ : ℂ) • P pq₁.1 pq₁.2) ((c₂ : ℂ) • P p₂ q₂ + xzEvalTerms P tl) = _
        rw [hhs_add_r, ih]
        have hhead : hsInner ((c₁ : ℂ) • P pq₁.1 pq₁.2) ((c₂ : ℂ) • P p₂ q₂) =
            (c₁ : ℂ) * (c₂ : ℂ) * hsInner (P pq₁.1 pq₁.2) (P p₂ q₂) := by
          unfold hsInner
          simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, star_intCast]
          ring
        rw [hhead, hhs_P]
        dsimp only [xzDotTerms1]
        have hbeq : (pq₁ == (p₂, q₂)) = true ↔ pq₁.1 = p₂ ∧ pq₁.2 = q₂ := by
          rcases pq₁ with ⟨p₁, q₁⟩
          simp [BEq.beq]
        by_cases h : pq₁.1 = p₂ ∧ pq₁.2 = q₂
        · rw [hbeq.mpr h, ite_eq_left rfl, ite_eq_left h]; push_cast; ring
        · have hne : (pq₁ == (p₂, q₂)) = false := Bool.eq_false_iff.mpr fun ht => h (hbeq.mp ht)
          rw [hne, ite_eq_right Bool.false_ne_true, ite_eq_right h]; push_cast; ring
  have hhs_terms : ∀ l₁ l₂ : List (ℤ × Fin 4 × Fin 4),
      hsInner (xzEvalTerms P l₁) (xzEvalTerms P l₂) = (4 : ℂ) * (xzDotTerms l₁ l₂ : ℂ) := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [xzEvalTerms, xzDotTerms, hsInner]
    | cons hd tl ih =>
        rcases hd with ⟨c₁, p₁, q₁⟩
        change hsInner ((c₁ : ℂ) • P p₁ q₁ + xzEvalTerms P tl) (xzEvalTerms P l₂) = _
        rw [hhs_add_l, hhs_terms1 c₁ (p₁, q₁) l₂, ih]
        dsimp only [xzDotTerms]
        push_cast; ring
  have hdot_ne : ∀ i : Fin 16, xzDotTerms (xzTerms i) (xzTerms i) ≠ 0 := by decide
  have hdot_orth : ∀ i j : Fin 16, i ≠ j → xzDotTerms (xzTerms i) (xzTerms j) = 0 := by decide
  have hB2_raw_ne : ∀ i : Fin 16, B2_raw i ≠ 0 := by
    intro i h0
    have hself := hhs_terms (xzTerms i) (xzTerms i)
    rw [← hB2_terms i, h0] at hself
    have hL : hsInner (0 : Matrix (Bool × Bool) (Bool × Bool) ℂ) 0 = 0 := by simp [hsInner]
    rw [hL] at hself
    have hnz : (4 : ℂ) * (xzDotTerms (xzTerms i) (xzTerms i) : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (hdot_ne i))
    exact hnz hself.symm
  have hB2_raw_orth : ∀ i j : Fin 16, i ≠ j → hsInner (B2_raw i) (B2_raw j) = 0 := by
    intro i j hij
    rw [hB2_terms i, hB2_terms j, hhs_terms, hdot_orth i j hij]
    simp
  have hB2_raw_eig : ∀ i : Fin 16,
      errorLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id)
        xzLayerMeasure (B2_raw i) = (ev2_raw i : ℂ) • B2_raw i := by
    intro i
    fin_cases i
    · change momentLM _ _ xzLayerMeasure (P 0 0) - momentLM _ _ (compactHaar _) (P 0 0) = _
      rw [(lemma5_momentOp_contraction_and_eigenvalues _ _ xzLayerMeasure).2.2.2 _ hcomm_00,
        (lemma5_momentOp_contraction_and_eigenvalues _ _ (compactHaar _)).2.2.2 _ hcomm_00,
        sub_self]; simp [B2_raw, ev2_raw]
    · change momentLM _ _ xzLayerMeasure (P 1 1 + P 2 2 + P 3 3) -
        momentLM _ _ (compactHaar _) (P 1 1 + P 2 2 + P 3 3) = _
      rw [(lemma5_momentOp_contraction_and_eigenvalues _ _ xzLayerMeasure).2.2.2 _ hcomm_S,
        (lemma5_momentOp_contraction_and_eigenvalues _ _ (compactHaar _)).2.2.2 _ hcomm_S,
        sub_self]; simp [B2_raw, ev2_raw]
    · change errorLM _ _ _ (P 1 1 - P 3 3) = ((3 / 4 : ℝ) : ℂ) • (P 1 1 - P 3 3)
      refine xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) ?_
      rw [map_sub, hM2_11, hM2_33]
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_ofNat]; ring
    · change errorLM _ _ _ (P 0 3) = ((1 / 2 : ℝ) : ℂ) • P 0 3
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) hM2_03
    · change errorLM _ _ _ (P 3 0) = ((1 / 2 : ℝ) : ℂ) • P 3 0
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) hM2_30
    · change errorLM _ _ _ (P 0 1) = ((1 / 2 : ℝ) : ℂ) • P 0 1
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) hM2_01
    · change errorLM _ _ _ (P 1 0) = ((1 / 2 : ℝ) : ℂ) • P 1 0
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) hM2_10
    · change errorLM _ _ _ (P 1 2 - P 2 1) = ((1 / 2 : ℝ) : ℂ) • (P 1 2 - P 2 1)
      refine xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) ?_
      rw [map_sub, hM2_12, hM2_21]
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
    · change errorLM _ _ _ (P 2 3 - P 3 2) = ((1 / 2 : ℝ) : ℂ) • (P 2 3 - P 3 2)
      refine xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) ?_
      rw [map_sub, hM2_23, hM2_32]
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
    · change errorLM _ _ _ (P 1 1 - (2 : ℂ) • P 2 2 + P 3 3) =
        ((1 / 4 : ℝ) : ℂ) • (P 1 1 - (2 : ℂ) • P 2 2 + P 3 3)
      refine xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) ?_
      rw [map_add, map_sub, map_smul, hM2_11, hM2_22, hM2_33]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
    · change errorLM _ _ _ (P 0 2) = ((0 : ℝ) : ℂ) • P 0 2
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) (by simpa using hM2_02)
    · change errorLM _ _ _ (P 2 0) = ((0 : ℝ) : ℂ) • P 2 0
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) (by simpa using hM2_20)
    · change errorLM _ _ _ (P 1 3) = ((0 : ℝ) : ℂ) • P 1 3
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) (by simpa using hM2_13)
    · change errorLM _ _ _ (P 3 1) = ((0 : ℝ) : ℂ) • P 3 1
      exact xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) (by simpa using hM2_31)
    · change errorLM _ _ _ (P 1 2 + P 2 1) = ((0 : ℝ) : ℂ) • (P 1 2 + P 2 1)
      refine xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) ?_
      rw [map_add, hM2_12, hM2_21]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_zero]; ring
    · change errorLM _ _ _ (P 2 3 + P 3 2) = ((0 : ℝ) : ℂ) • (P 2 3 + P 3 2)
      refine xzLayer_haar_kill_of_eig_ne_one _ _ _ _ (by norm_num) ?_
      rw [map_add, hM2_23, hM2_32]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_zero]; ring
  let B2 : Fin (Fintype.card ((Bool × Bool) × (Bool × Bool))) →
      Matrix (Bool × Bool) (Bool × Bool) ℂ := fun i => B2_raw (i.cast hcard16)
  let ev2 : Fin (Fintype.card ((Bool × Bool) × (Bool × Bool))) → ℝ :=
    fun i => ev2_raw (i.cast hcard16)
  rw [hsOpNorm_eq_of_orthogonal_eigenbasis _ B2 ev2
    (fun i => hB2_raw_ne _)
    (fun i j hij => hB2_raw_orth _ _ (fun h => hij (by ext; exact congrArg Fin.val h)))
    (fun i => hB2_raw_eig _)]
  apply le_antisymm
  · have hsup2_p : ∀ p : Fin 16, |ev2_raw p| ≤ 3 / 4 := by
      intro p; fin_cases p <;> norm_num [ev2_raw]
    exact Finset.sup'_le _ _ fun i _ => hsup2_p (i.cast hcard16)
  · have h2 := Finset.le_sup'
      (f := fun i : Fin (Fintype.card ((Bool × Bool) × (Bool × Bool))) => |ev2 i|)
      (Finset.mem_univ ⟨2, by decide⟩)
    have h2' : |ev2 ⟨2, by decide⟩| = 3 / 4 := by
      change |ev2_raw 2| = 3 / 4
      norm_num [ev2_raw]
    linarith

/-- **Architecture 1: Single-Qubit Random `X`/`Z` Rotation Layer Exact Spectral Gap & Mixing (`c005`)**:
For the inversion-invariant single-qubit random `X`/`Z` Pauli-axis rotation layer `xzLayerMeasure`
on `G = U(2)`:
1. `xzLayerMeasure` is an inversion-invariant Borel probability measure on compact `U(2)`;
2. Exact 1-design spectral gap: `‖A_{E_1}^{(1)}‖_{2 → 2} = 1 / 2` (`Δ_1 = 1 / 2`);
3. Exact 2-design spectral gap: `‖A_{E_1}^{(2)}‖_{2 → 2} = 3 / 4` (`Δ_2 = 1 / 4`), certified across
   all 16 two-copy eigenvectors;
4. Exact `L`-layer contraction: `‖A_{E_L}^{(2)}‖_{2 → 2} = (3 / 4) ^ L` for every `L ≥ 1`;
5. Concrete unconditional Theorem 3 variance convergence for every 1-qubit density matrix `ρ` and
   Hermitian observable `O`:
   `|Var_{E_L}[ℓ] - Var_{U(2)}[ℓ]| ≤ 3 * (3 / 4) ^ L * hsNormSq O`, converging to `0` as `L → ∞`. -/
theorem arch1_single_qubit_XZ_random_rotation_spectral_gap
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    have : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
      isCompact_iff_compactSpace.mp
        (QatlibQuantumMachineLearning.Papers.ScramblerGrad.complex_unitary_isCompact (N := Bool))
    have : IsProbabilityMeasure (xzLayerMeasure : Measure (Matrix.unitaryGroup Bool ℂ)) :=
      uniformFiniteMeasure_isProbabilityMeasure (by norm_num) xzGate
    (xzLayerMeasure : Measure (Matrix.unitaryGroup Bool ℂ)).IsInvInvariant ∧
    hsOpNorm (errorLM (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)) continuous_id xzLayerMeasure) =
      1 / 2 ∧
    hsOpNorm (errorLM (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)))
      (continuous_twoCopyRep _ continuous_id) xzLayerMeasure) = 3 / 4 ∧
    (∀ L : ℕ, 1 ≤ L →
      hsOpNorm (errorLM (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)))
        (continuous_twoCopyRep _ continuous_id) (layeredMeasure xzLayerMeasure L)) = (3 / 4 : ℝ) ^ L) ∧
    (∀ (ρ O : Matrix Bool Bool ℂ), ρ.PosSemidef → ρ.trace = 1 → O.IsHermitian →
      (∀ L : ℕ, 1 ≤ L →
        |measureLossVar (MonoidHom.id _) (layeredMeasure xzLayerMeasure L) ρ O -
          measureLossVar (MonoidHom.id _) (compactHaar (Matrix.unitaryGroup Bool ℂ)) ρ O| ≤
          3 * (3 / 4 : ℝ) ^ L * hsNormSq O) ∧
      Tendsto (fun L : ℕ => measureLossVar (MonoidHom.id _) (layeredMeasure xzLayerMeasure L) ρ O)
        atTop (nhds (measureLossVar (MonoidHom.id _) (compactHaar (Matrix.unitaryGroup Bool ℂ)) ρ O))) := by
  have : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
    isCompact_iff_compactSpace.mp
      (QatlibQuantumMachineLearning.Papers.ScramblerGrad.complex_unitary_isCompact (N := Bool))
  have : IsProbabilityMeasure (xzLayerMeasure : Measure (Matrix.unitaryGroup Bool ℂ)) :=
    uniformFiniteMeasure_isProbabilityMeasure (by norm_num) xzGate
  let eInv : Fin 8 ≃ Fin 8 :=
    { toFun := ![0, 3, 2, 1, 4, 7, 6, 5]
      invFun := ![0, 3, 2, 1, 4, 7, 6, 5]
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  have hInv : (xzLayerMeasure : Measure (Matrix.unitaryGroup Bool ℂ)).IsInvInvariant := by
    refine uniformFiniteMeasure_isInvInvariant_of_equiv xzGate eInv fun k => ?_
    apply Subtype.ext
    change (xzGateMat k)ᴴ = xzGateMat (eInv k)
    fin_cases k <;> ext a b <;> cases a <;> cases b <;>
      simp [eInv, xzGateMat, Matrix.conjTranspose_apply] <;> ring
  have h1_norm := xzLayer_hsOpNorm_one
  have h2_norm := xzLayer_hsOpNorm_two
  have hL_exact : ∀ L : ℕ, 1 ≤ L →
      hsOpNorm (errorLM (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)))
        (continuous_twoCopyRep _ continuous_id) (layeredMeasure xzLayerMeasure L)) = (3 / 4 : ℝ) ^ L := by
    intro L hL
    have h7 := (lemma7_errorOp_eq_pow_and_spectral_norm
      (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id) xzLayerMeasure hL).2.2.2 hInv
    have heq := h7.1
    rw [h2_norm] at heq
    have hsimp : (1 - (1 - (3 / 4 : ℝ))) = 3 / 4 := by ring
    rwa [hsimp] at heq
  refine ⟨hInv, h1_norm, h2_norm, hL_exact, fun ρ O hρ_psd hρ_tr hO => ?_⟩
  have hlt : hsOpNorm (errorLM (twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ)))
      (continuous_twoCopyRep _ continuous_id) xzLayerMeasure) < 1 := by
    rw [h2_norm]; norm_num
  have hconv := theorem3_layered_asymptotic_convergence (MonoidHom.id _) continuous_id
    xzLayerMeasure hρ_psd hρ_tr hO hlt
  refine ⟨fun L hL => ?_, hconv.2.2⟩
  have hb := (hconv.1 L hL).1
  rwa [h2_norm] at hb

/-! #### Architecture 2: Section VIII.A Alternating `SU(4)` Brick-Layer Moment Operator (`Δ_2 = 21/25`) -/

/-- Corrected 4×4 local `SU(4)` 2nd-moment projection matrix on `{I⊗I, I⊗S, S⊗I, S⊗S}`
(Section VIII.A, Eqs. 81–84, indexed by `Bool × Bool` with `false = I`, `true = S`). -/
def su4MomentBool : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | (false, false), (false, false) => 1
    | (true, true), (true, true) => 1
    | (false, false), (false, true) => 2 / 5
    | (false, false), (true, false) => 2 / 5
    | (true, true), (false, true) => 2 / 5
    | (true, true), (true, false) => 2 / 5
    | _, _ => 0

/-- 3-qubit local `SU(4)` 2nd-moment operator on qubits (1, 2). -/
def brickM12 : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℝ :=
  Matrix.of fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ =>
    if c₁ = c₂ then su4MomentBool (a₁, b₁) (a₂, b₂) else 0

/-- 3-qubit local `SU(4)` 2nd-moment operator on qubits (2, 3). -/
def brickM23 : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℝ :=
  Matrix.of fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ =>
    if a₁ = a₂ then su4MomentBool (b₁, c₁) (b₂, c₂) else 0

/-- Symmetric 3-qubit alternating `SU(4)` brick layer `M_{12} M_{23} M_{12}`. -/
def brickLayer3Q : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℝ :=
  brickM12 * brickM23 * brickM12

/-- Exact global 3-qubit `SU(8)` 2nd-moment projector on `{I, S}^3`. -/
def su8Moment3Q : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | (false, false, false), (false, false, false) => 1
    | (true, true, true), (true, true, true) => 1
    | (false, false, false), (false, false, true) => 10 / 21
    | (false, false, false), (false, true, false) => 10 / 21
    | (false, false, false), (true, false, false) => 10 / 21
    | (true, true, true), (false, false, true) => 4 / 21
    | (true, true, true), (false, true, false) => 4 / 21
    | (true, true, true), (true, false, false) => 4 / 21
    | (false, false, false), (false, true, true) => 4 / 21
    | (false, false, false), (true, false, true) => 4 / 21
    | (false, false, false), (true, true, false) => 4 / 21
    | (true, true, true), (false, true, true) => 10 / 21
    | (true, true, true), (true, false, true) => 10 / 21
    | (true, true, true), (true, true, false) => 10 / 21
    | _, _ => 0

private def arch2Su4Z : Matrix (Bool × Bool) (Bool × Bool) ℤ := fun r c =>
  match r, c with
  | (false, false), (false, false) => 5
  | (true, true), (true, true) => 5
  | (false, false), (false, true) => 2
  | (false, false), (true, false) => 2
  | (true, true), (false, true) => 2
  | (true, true), (true, false) => 2
  | _, _ => 0

private def arch2M12Z : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℤ :=
  fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ =>
    match c₁, c₂ with
    | false, false => arch2Su4Z (a₁, b₁) (a₂, b₂)
    | true, true => arch2Su4Z (a₁, b₁) (a₂, b₂)
    | _, _ => 0

private def arch2M23Z : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℤ :=
  fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ =>
    match a₁, a₂ with
    | false, false => arch2Su4Z (b₁, c₁) (b₂, c₂)
    | true, true => arch2Su4Z (b₁, c₁) (b₂, c₂)
    | _, _ => 0

private def arch2M1223Z : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℤ := fun r c =>
  match r, c with
  | (false, false, false), (false, false, false) => 25
  | (false, false, false), (false, false, true) => 10
  | (false, false, true), (false, false, true) => 4
  | (true, true, true), (false, false, true) => 4
  | (false, false, false), (false, true, false) => 10
  | (false, false, true), (false, true, false) => 4
  | (true, true, true), (false, true, false) => 4
  | (false, false, true), (false, true, true) => 10
  | (true, true, true), (false, true, true) => 10
  | (false, false, false), (true, false, false) => 10
  | (true, true, false), (true, false, false) => 10
  | (false, false, false), (true, false, true) => 4
  | (true, true, false), (true, false, true) => 4
  | (true, true, true), (true, false, true) => 10
  | (false, false, false), (true, true, false) => 4
  | (true, true, false), (true, true, false) => 4
  | (true, true, true), (true, true, false) => 10
  | (true, true, true), (true, true, true) => 25
  | _, _ => 0

private def arch2B3Z : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℤ := fun r c =>
  match r, c with
  | (false, false, false), (false, false, false) => 125
  | (false, false, false), (false, false, true) => 50
  | (false, false, true), (false, false, true) => 20
  | (true, true, true), (false, false, true) => 20
  | (false, false, false), (false, true, false) => 58
  | (true, true, false), (false, true, false) => 8
  | (true, true, true), (false, true, false) => 20
  | (false, false, false), (true, false, false) => 58
  | (true, true, false), (true, false, false) => 8
  | (true, true, true), (true, false, false) => 20
  | (false, false, false), (false, true, true) => 20
  | (false, false, true), (false, true, true) => 8
  | (true, true, true), (false, true, true) => 58
  | (false, false, false), (true, false, true) => 20
  | (false, false, true), (true, false, true) => 8
  | (true, true, true), (true, false, true) => 58
  | (false, false, false), (true, true, false) => 20
  | (true, true, false), (true, true, false) => 20
  | (true, true, true), (true, true, false) => 50
  | (true, true, true), (true, true, true) => 125
  | _, _ => 0

private def arch2S8Z : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℤ := fun r c =>
  match r, c with
  | (false, false, false), (false, false, false) => 21
  | (true, true, true), (true, true, true) => 21
  | (false, false, false), (false, false, true) => 10
  | (false, false, false), (false, true, false) => 10
  | (false, false, false), (true, false, false) => 10
  | (true, true, true), (false, false, true) => 4
  | (true, true, true), (false, true, false) => 4
  | (true, true, true), (true, false, false) => 4
  | (false, false, false), (false, true, true) => 4
  | (false, false, false), (true, false, true) => 4
  | (false, false, false), (true, true, false) => 4
  | (true, true, true), (false, true, true) => 10
  | (true, true, true), (true, false, true) => 10
  | (true, true, true), (true, true, false) => 10
  | _, _ => 0

private def arch2VZ : Bool × Bool × Bool → ℤ
  | (false, false, true) => 21
  | (false, false, false) => -10
  | (true, true, true) => -4
  | _ => 0

/-- **Architecture 2: Section VIII.A `SU(4)` Brick-Layer Moment Operator & Exact 3-Qubit Gap (`c005`)**:
1. The corrected 4×4 local `SU(4)` 2-design matrix `su4MomentBool` is an idempotent rank-2
   projector (`M² = M`, `Tr M = 2`);
2. The 3-qubit `SU(8)` projector `su8Moment3Q` is idempotent (`Tr = 2`) and absorbs `brickLayer3Q`;
3. Exact minimal polynomial on `{I, S}^3`:
   `(brickLayer3Q - su8Moment3Q)² = (4 / 25) • (brickLayer3Q - su8Moment3Q)`,
   with explicit nonzero eigenvector `v = IIS - (10/21) III - (4/21) SSS` of eigenvalue `4/25`,
   certifying exact spectral gap `Δ_2 = 21 / 25`;
4. Exact `L`-layer exponential decay for every `L ≥ 1`:
   `brickLayer3Q ^ L - su8Moment3Q = (4 / 25) ^ (L - 1) • (brickLayer3Q - su8Moment3Q)`. -/
theorem arch2_su4_brick_layer_moment_matrix_and_3qubit_gap :
    su4MomentBool * su4MomentBool = su4MomentBool ∧
    su4MomentBool.trace = 2 ∧
    su8Moment3Q * su8Moment3Q = su8Moment3Q ∧
    su8Moment3Q.trace = 2 ∧
    su8Moment3Q * brickLayer3Q = su8Moment3Q ∧
    brickLayer3Q * su8Moment3Q = su8Moment3Q ∧
    (brickLayer3Q - su8Moment3Q) * (brickLayer3Q - su8Moment3Q) =
      (4 / 25 : ℝ) • (brickLayer3Q - su8Moment3Q) ∧
    (∃ v : Bool × Bool × Bool → ℝ, v ≠ 0 ∧
      (brickLayer3Q - su8Moment3Q) *ᵥ v = (4 / 25 : ℝ) • v) ∧
    (∀ L : ℕ, 1 ≤ L →
      brickLayer3Q ^ L - su8Moment3Q =
        ((4 / 25 : ℝ) ^ (L - 1)) • (brickLayer3Q - su8Moment3Q)) := by
  -- Each `decide` performs at most one 8×8 integer matrix product (<0.01s)
  have hsu4_idemZ : arch2Su4Z * arch2Su4Z = (5 : ℤ) • arch2Su4Z := by decide
  have hsu4_trZ : arch2Su4Z.trace = 10 := by decide
  have hm1223Z : arch2M12Z * arch2M23Z = arch2M1223Z := by decide
  have hB3Z : arch2M1223Z * arch2M12Z = arch2B3Z := by decide
  have hsu8_idemZ : arch2S8Z * arch2S8Z = (21 : ℤ) • arch2S8Z := by decide
  have hsu8_trZ : arch2S8Z.trace = 42 := by decide
  have habs_LZ : arch2S8Z * arch2B3Z = (125 : ℤ) • arch2S8Z := by decide
  have habs_RZ : arch2B3Z * arch2S8Z = (125 : ℤ) • arch2S8Z := by decide
  have hB3_sqZ : arch2B3Z * arch2B3Z = (20 : ℤ) • arch2B3Z + (625 : ℤ) • arch2S8Z := by decide
  have heigZ : ((21 : ℤ) • arch2B3Z - (125 : ℤ) • arch2S8Z) *ᵥ arch2VZ = (420 : ℤ) • arch2VZ := by
    decide
  -- Lift integer matrix identities to `ℝ`
  have hmap_mul : ∀ {α : Type} [Fintype α] (M N : Matrix α α ℤ),
      (M * N).map (Int.castRingHom ℝ) = M.map (Int.castRingHom ℝ) * N.map (Int.castRingHom ℝ) := by
    intro α _ M N; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hmap_smul : ∀ {α : Type} (c : ℤ) (M : Matrix α α ℤ),
      (c • M).map (Int.castRingHom ℝ) = (c : ℝ) • M.map (Int.castRingHom ℝ) := by
    intro α c M; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]
  have hmap_add : ∀ {α : Type} (M N : Matrix α α ℤ),
      (M + N).map (Int.castRingHom ℝ) = M.map (Int.castRingHom ℝ) + N.map (Int.castRingHom ℝ) := by
    intro α M N; ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  have hmap_tr : ∀ {α : Type} [Fintype α] (M : Matrix α α ℤ),
      (M.map (Int.castRingHom ℝ)).trace = (M.trace : ℝ) := by
    intro α _ M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum]
  have hsu4_eq : su4MomentBool = (1 / 5 : ℝ) • arch2Su4Z.map (Int.castRingHom ℝ) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    cases a <;> cases b <;> cases c <;> cases d <;>
      (simp only [su4MomentBool, arch2Su4Z, Matrix.of_apply, Int.coe_castRingHom]; norm_num)
  have hm12_eq : brickM12 = (1 / 5 : ℝ) • arch2M12Z.map (Int.castRingHom ℝ) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    have h := congrFun (congrFun hsu4_eq (a₁, b₁)) (a₂, b₂)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.coe_castRingHom] at h ⊢
    cases c₁ <;> cases c₂ <;> simp [brickM12, arch2M12Z, h]
  have hm23_eq : brickM23 = (1 / 5 : ℝ) • arch2M23Z.map (Int.castRingHom ℝ) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    have h := congrFun (congrFun hsu4_eq (b₁, c₁)) (b₂, c₂)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.coe_castRingHom] at h ⊢
    cases a₁ <;> cases a₂ <;> simp [brickM23, arch2M23Z, h]
  have hB3_eq : brickLayer3Q = (1 / 125 : ℝ) • arch2B3Z.map (Int.castRingHom ℝ) := by
    change brickM12 * brickM23 * brickM12 = _
    rw [hm12_eq, hm23_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, smul_smul, ← hmap_mul, hm1223Z, ← hmap_mul, hB3Z]
    norm_num
  have hS8_eq : su8Moment3Q = (1 / 21 : ℝ) • arch2S8Z.map (Int.castRingHom ℝ) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      (simp only [su8Moment3Q, arch2S8Z, Matrix.of_apply, Int.coe_castRingHom]; norm_num)
  have hsu4_idem : su4MomentBool * su4MomentBool = su4MomentBool := by
    rw [hsu4_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hmap_mul, hsu4_idemZ, hmap_smul,
      smul_smul]
    norm_num
  have hsu4_tr : su4MomentBool.trace = 2 := by
    rw [hsu4_eq, Matrix.trace_smul, smul_eq_mul, hmap_tr, hsu4_trZ]
    norm_num
  have hsu8_idem : su8Moment3Q * su8Moment3Q = su8Moment3Q := by
    rw [hS8_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hmap_mul, hsu8_idemZ, hmap_smul,
      smul_smul]
    norm_num
  have hsu8_tr : su8Moment3Q.trace = 2 := by
    rw [hS8_eq, Matrix.trace_smul, smul_eq_mul, hmap_tr, hsu8_trZ]
    norm_num
  have habs_L : su8Moment3Q * brickLayer3Q = su8Moment3Q := by
    rw [hS8_eq, hB3_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hmap_mul, habs_LZ, hmap_smul,
      smul_smul]
    norm_num
  have habs_R : brickLayer3Q * su8Moment3Q = su8Moment3Q := by
    rw [hB3_eq, hS8_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hmap_mul, habs_RZ, hmap_smul,
      smul_smul]
    norm_num
  have hB3_sq : brickLayer3Q * brickLayer3Q =
      (4 / 25 : ℝ) • brickLayer3Q + (21 / 25 : ℝ) • su8Moment3Q := by
    rw [hB3_eq, hS8_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hmap_mul, hB3_sqZ,
      hmap_add, hmap_smul, hmap_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    norm_num
  have hsq : (brickLayer3Q - su8Moment3Q) * (brickLayer3Q - su8Moment3Q) =
      (4 / 25 : ℝ) • (brickLayer3Q - su8Moment3Q) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hB3_sq, habs_L, habs_R, hsu8_idem]
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have heig : ∃ v : Bool × Bool × Bool → ℝ, v ≠ 0 ∧
      (brickLayer3Q - su8Moment3Q) *ᵥ v = (4 / 25 : ℝ) • v := by
    refine ⟨fun x => (arch2VZ x : ℝ), ?_, ?_⟩
    · intro hv
      have h := congrFun hv (false, false, true)
      norm_num [arch2VZ] at h
    · rw [hB3_eq, hS8_eq]
      ext x
      have hx := congrFun heigZ x
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hx
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul, Int.coe_castRingHom] at hcast ⊢
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at hcast
      have hsum :
          (∑ y : Bool × Bool × Bool,
            ((1 / 125 : ℝ) * (arch2B3Z x y : ℝ) - (1 / 21 : ℝ) * (arch2S8Z x y : ℝ)) * (arch2VZ y : ℝ)) =
          (1 / 2625 : ℝ) * ∑ y : Bool × Bool × Bool,
            (21 * (arch2B3Z x y : ℝ) - 125 * (arch2S8Z x y : ℝ)) * (arch2VZ y : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsum, hcast]
      ring
  have hpow_err : ∀ L : ℕ, 1 ≤ L →
      brickLayer3Q ^ L - su8Moment3Q = (brickLayer3Q - su8Moment3Q) ^ L := by
    intro L hL
    have habs_k : ∀ j : ℕ, su8Moment3Q * brickLayer3Q ^ j = su8Moment3Q := by
      intro j
      induction j with
      | zero => rw [pow_zero, Matrix.mul_one]
      | succ t iht => rw [pow_succ', ← Matrix.mul_assoc, habs_L, iht]
    induction L with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => simp
        | succ r =>
            calc brickLayer3Q ^ (r + 1 + 1) - su8Moment3Q
                = brickLayer3Q * brickLayer3Q ^ (r + 1) - su8Moment3Q := by rw [pow_succ']
              _ = (brickLayer3Q - su8Moment3Q) * (brickLayer3Q ^ (r + 1) - su8Moment3Q) := by
                    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, habs_R, habs_k (r + 1),
                      hsu8_idem]
                    abel
              _ = (brickLayer3Q - su8Moment3Q) * (brickLayer3Q - su8Moment3Q) ^ (r + 1) := by
                    rw [ih (by omega)]
              _ = (brickLayer3Q - su8Moment3Q) ^ (r + 1 + 1) := (pow_succ' _ _).symm
  have hpow_decay : ∀ L : ℕ, 1 ≤ L →
      brickLayer3Q ^ L - su8Moment3Q =
        ((4 / 25 : ℝ) ^ (L - 1)) • (brickLayer3Q - su8Moment3Q) := by
    intro L hL
    rw [hpow_err L hL]
    induction L with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => simp
        | succ r =>
            have ihr := ih (by omega)
            have hsub : r + 1 - 1 = r := by omega
            have hsub2 : r + 1 + 1 - 1 = r + 1 := by omega
            rw [pow_succ', ihr, hsub, hsub2, Matrix.mul_smul, hsq, smul_smul, pow_succ]
  exact ⟨hsu4_idem, hsu4_tr, hsu8_idem, hsu8_tr, habs_L, habs_R, hsq, heig, hpow_decay⟩

/-! #### Architecture 3: Commuting Abelian Layer Exact at Depth `L = 1` (`Δ_t = 1`) -/

/-- **Architecture 3: Commuting Abelian / Single-Layer Haar Exact Design at Depth `L = 1` (`c005`)**:
When a single layer's distribution `μ₁` already equals `compactHaar G` (e.g., commuting generators
spanning a compact abelian torus `U(1)^m` with uniform angles), the error operator vanishes
identically (`‖A_{E_L}^{(t)}‖_{2 → 2} = ‖A_{E_L}^{(t)}‖_{∞ → ∞} = 0`, spectral gap `Δ_t = 1`),
and the variance matches the exact Haar variance at every depth `L ≥ 1`. -/
theorem arch3_commuting_abelian_exact_at_depth_one
    {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (π : G →* Matrix.unitaryGroup A ℂ) (hπ : Continuous π)
    {ρ O : Matrix A A ℂ} (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hO : O.IsHermitian)
    {L : ℕ} (hL : 1 ≤ L) :
    (∀ t : ℕ,
      errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t)
        (layeredMeasure (compactHaar G) L) = 0 ∧
      hsOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t)
        (layeredMeasure (compactHaar G) L)) = 0 ∧
      schattenInfOpNorm (errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t)
        (layeredMeasure (compactHaar G) L)) = 0) ∧
    measureLossVar π (layeredMeasure (compactHaar G) L) ρ O =
      measureLossVar π (compactHaar G) ρ O := by
  have h1t : ∀ t : ℕ, errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t)
      (layeredMeasure (compactHaar G) L) = 0 := by
    intro t
    have h7 := (lemma7_errorOp_eq_pow_and_spectral_norm
      (tensorPowRep π t) (continuous_tensorPowRep π hπ t) (compactHaar G) hL).1
    have h0 : errorLM (tensorPowRep π t) (continuous_tensorPowRep π hπ t) (compactHaar G) = 0 :=
      sub_self _
    rw [h7, h0, zero_pow (by omega)]
  have h12 : errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ)
      (layeredMeasure (compactHaar G) L) = 0 := by
    have h7 := (lemma7_errorOp_eq_pow_and_spectral_norm
      (twoCopyRep π) (continuous_twoCopyRep π hπ) (compactHaar G) hL).1
    have h0 : errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ) (compactHaar G) = 0 :=
      sub_self _
    rw [h7, h0, zero_pow (by omega)]
  refine ⟨fun t => ⟨h1t t, ?_, ?_⟩, ?_⟩
  · rw [h1t t]
    exact le_antisymm ((hsOpNorm_le_iff _ le_rfl).mpr fun X => by simp) (hsOpNorm_nonneg _)
  · rw [h1t t]
    exact le_antisymm ((schattenInfOpNorm_le_iff _ le_rfl).mpr fun X => by simp) (schattenInfOpNorm_nonneg _)
  · have h3 := (theorem3_and_remark1_unconditional π hπ (layeredMeasure (compactHaar G) L)
      hρ_psd hρ_tr hO).2.1
    have hhs2 : hsOpNorm (errorLM (twoCopyRep π) (continuous_twoCopyRep π hπ)
        (layeredMeasure (compactHaar G) L)) = 0 := by
      rw [h12]
      exact le_antisymm ((hsOpNorm_le_iff _ le_rfl).mpr fun X => by simp) (hsOpNorm_nonneg _)
    rw [hhs2] at h3
    simp only [mul_zero, zero_mul] at h3
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h3)

end ConcreteMixingArchitectures

end SpectralGapAndTheorem2

/-! ## Section 6: Strictly Disjoint Source Errata Audit Witnesses (`arXiv:2309.09342v3`)

The standalone theorems below formalize verified mathematical errors and missing hypotheses
found during line-by-line auditing of `arXiv:2309.09342v3`. They are strictly disjoint from
all claim proofs (`c001`–`c005`). -/

section SourceErrataAudit

open scoped ComplexOrder

/-- **ERRATUM 1A (`arXiv:2309.09342v3`, pp. 21–22, Proof of Theorem 2 & Lemma 7 Eq. 72)**:
Page 21 claims every layered PQC moment operator `M_{E_L}^{(t)}` is HS-self-adjoint, and Lemma 7
(Eq. 72) asserts `‖A_{E_L}^{(t)}‖ = ‖A_{E_1}^{(t)}‖^L`.
Refutation on 1 qubit (`G = U(2)`, `t = 1`): the 2-gate layered ensemble `E_1 = Unif{I, Z} * Unif{I, H}`
(realizing the exact `t = 1` moment operator `M_{E_1}^{(1)} = P_Z ∘ P_H` of the 2-gate PQC
`e^{-iθ_1 Z} e^{-iθ_2 H}` with Hadamard `H = (X + Z) / √2`) satisfies:
1. `M_{E_1}^{(1)}` is NOT HS-self-adjoint: `⟨X, M(Z)⟩ = 0 ≠ 1 = ⟨M(X), Z⟩`;
2. `A_{E_1}^{(1)} = M_{E_1}^{(1)} - M_{U(2)}^{(1)}` satisfies `(A_{E_1}^{(1)})^2 = (1/2) • A_{E_1}^{(1)}`;
3. `‖A_{E_1}^{(1)}‖_{2 → 2} = 1 / √2`, yet `‖A_{E_2}^{(1)}‖_{2 → 2} = 1 / (2 √2) ≠ (1 / √2)^2`;
4. `‖A_{E_1}^{(1)}‖_{∞ → ∞} = 1 / √2`, yet `‖A_{E_2}^{(1)}‖_{∞ → ∞} = 1 / (2 √2) ≠ (1 / √2)^2`! -/
theorem erratum_non_selfadjoint_layer_and_lemma7_failure
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    have : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
      isCompact_iff_compactSpace.mp
        (QatlibQuantumMachineLearning.Papers.ScramblerGrad.complex_unitary_isCompact (N := Bool))
    ∃ (μ₁ : Measure (Matrix.unitaryGroup Bool ℂ)),
      ∃ (_ : IsProbabilityMeasure μ₁),
        hsInner (pauli1 1) (momentLM (MonoidHom.id _) continuous_id μ₁ (pauli1 3)) ≠
          hsInner (momentLM (MonoidHom.id _) continuous_id μ₁ (pauli1 1)) (pauli1 3) ∧
        hsOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁) = 1 / Real.sqrt 2 ∧
        hsOpNorm (errorLM (MonoidHom.id _) continuous_id (layeredMeasure μ₁ 2)) =
          1 / (2 * Real.sqrt 2) ∧
        hsOpNorm (errorLM (MonoidHom.id _) continuous_id (layeredMeasure μ₁ 2)) ≠
          (hsOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁)) ^ 2 ∧
        schattenInfOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁) = 1 / Real.sqrt 2 ∧
        schattenInfOpNorm (errorLM (MonoidHom.id _) continuous_id (layeredMeasure μ₁ 2)) =
          1 / (2 * Real.sqrt 2) ∧
        schattenInfOpNorm (errorLM (MonoidHom.id _) continuous_id (layeredMeasure μ₁ 2)) ≠
          (schattenInfOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁)) ^ 2 := by
  have : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
    isCompact_iff_compactSpace.mp
      (QatlibQuantumMachineLearning.Papers.ScramblerGrad.complex_unitary_isCompact (N := Bool))
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos)
  let I_u : Matrix.unitaryGroup Bool ℂ := ⟨pauli1 0, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b; cases a <;> cases b <;> simp [pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
  let Z_u : Matrix.unitaryGroup Bool ℂ := ⟨pauli1 3, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b; cases a <;> cases b <;> simp [pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
  have hsq_c : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← pow_two, inv_pow, hsq2]; norm_num
    rw [← Complex.ofReal_mul, hr]; push_cast; rfl
  let Hmat : Matrix Bool Bool ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauli1 1 + pauli1 3)
  let H_u : Matrix.unitaryGroup Bool ℂ := ⟨Hmat, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hsq_p : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [pow_two]; exact hsq_c
    ext a b; cases a <;> cases b <;>
      simp only [Hmat, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool, smul_eq_mul,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_mul', star_add, map_one,
        map_zero, map_neg, Complex.star_def, Complex.conj_ofReal] <;>
      (ring_nf; try (rw [hsq_p]; norm_num))⟩
  let μZ : Measure (Matrix.unitaryGroup Bool ℂ) := uniformFiniteMeasure ![I_u, Z_u]
  let μH : Measure (Matrix.unitaryGroup Bool ℂ) := uniformFiniteMeasure ![I_u, H_u]
  have : IsProbabilityMeasure μZ := uniformFiniteMeasure_isProbabilityMeasure (by norm_num) _
  have : IsProbabilityMeasure μH := uniformFiniteMeasure_isProbabilityMeasure (by norm_num) _
  let μ₁ : Measure (Matrix.unitaryGroup Bool ℂ) := convolveMeasure μZ μH
  have hprob : IsProbabilityMeasure μ₁ := convolveMeasure_isProbabilityMeasure μZ μH
  refine ⟨μ₁, hprob, ?_⟩
  -- Explicit action of M_{μ₁} = M_{μZ} ∘ M_{μH} on any 2×2 matrix X
  have hM_formula : ∀ X : Matrix Bool Bool ℂ,
      momentLM (MonoidHom.id _) continuous_id μ₁ X =
        ((X false false + X true true) / 2) • pauli1 0 +
        ((X false false + X false true + X true false - X true true) / 4) • pauli1 3 := by
    intro X
    change momentLM (MonoidHom.id _) continuous_id (convolveMeasure μZ μH) X = _
    rw [momentLM_convolveMeasure (MonoidHom.id _) continuous_id μZ μH]
    change momentOp (MonoidHom.id _) μZ (momentOp (MonoidHom.id _) μH X) = _
    rw [momentOp_eq_bochner_integral (MonoidHom.id _) continuous_id μZ,
      momentOp_eq_bochner_integral (MonoidHom.id _) continuous_id μH]
    unfold μZ μH
    change ∫ g : Matrix.unitaryGroup Bool ℂ, adConj (g : Matrix Bool Bool ℂ)
        (∫ h : Matrix.unitaryGroup Bool ℂ, adConj (h : Matrix Bool Bool ℂ) X
          ∂uniformFiniteMeasure ![I_u, H_u])
        ∂uniformFiniteMeasure ![I_u, Z_u] = _
    rw [integral_uniformFiniteMeasure, integral_uniformFiniteMeasure]
    have hsq_p : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [← Complex.ofReal_inv, pow_two]; exact hsq_c
    ext a b; cases a <;> cases b <;>
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
        Matrix.add_apply, adConj, I_u, Z_u, H_u, Hmat, pauli1,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_bool,
        Complex.real_smul, smul_eq_mul, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        star_mul', star_add, map_one, map_zero, map_neg, Complex.star_def, Complex.conj_ofReal] <;>
      (push_cast; ring_nf; try (rw [hsq_p]; ring))
  -- Explicit action of Haar M_{U(2)}^{(1)} on any 2×2 matrix X: (Tr X / 2) I
  have hMG_formula : ∀ X : Matrix Bool Bool ℂ,
      haarMomentLM (MonoidHom.id _) continuous_id X =
        ((X false false + X true true) / 2) • pauli1 0 := by
    intro X
    have h1 := QatlibQuantumMachineLearning.Papers.ScramblerGrad.normalized_haar_matches_first_moment (N := Bool)
    have hhaar := compactHaar_unitaryGroup_eq_normalizedUnitaryHaar (N := Bool)
    change momentOp (MonoidHom.id _) (compactHaar _) X = _
    rw [hhaar]
    ext a b
    have hent := (h1 X a b).2
    change ∫ u : Matrix.unitaryGroup Bool ℂ, adConj (u : Matrix Bool Bool ℂ) X a b ∂_ = _
    have hEq : (fun u : Matrix.unitaryGroup Bool ℂ => adConj (u : Matrix Bool Bool ℂ) X a b) =
        fun u : Matrix.unitaryGroup Bool ℂ =>
          ((u : Matrix Bool Bool ℂ) * X * (u : Matrix Bool Bool ℂ)ᴴ) a b := rfl
    rw [hEq, hent]
    cases a <;> cases b <;> simp [pauli1, Matrix.trace, Matrix.diag_apply] <;> ring
  -- Explicit action of A = errorLM μ₁: A(X) = ((X 0 0 + X 0 1 + X 1 0 - X 1 1) / 4) • Z
  have hA_formula : ∀ X : Matrix Bool Bool ℂ,
      errorLM (MonoidHom.id _) continuous_id μ₁ X =
        ((X false false + X false true + X true false - X true true) / 4) • pauli1 3 := by
    intro X
    change momentLM (MonoidHom.id _) continuous_id μ₁ X -
      haarMomentLM (MonoidHom.id _) continuous_id X = _
    rw [hM_formula X, hMG_formula X, add_sub_cancel_left]
  -- Exact identity A^2 = (1/2) • A
  have hA2 : errorLM (MonoidHom.id _) continuous_id (layeredMeasure μ₁ 2) =
      ((1 / 2 : ℝ) : ℂ) • errorLM (MonoidHom.id _) continuous_id μ₁ := by
    rw [(lemma7_errorOp_eq_pow_and_spectral_norm (MonoidHom.id _) continuous_id μ₁ (by omega)).1]
    ext X a b
    rw [pow_two]
    change (errorLM (MonoidHom.id _) continuous_id μ₁
      (errorLM (MonoidHom.id _) continuous_id μ₁ X)) a b =
      (((1 / 2 : ℝ) : ℂ) • errorLM (MonoidHom.id _) continuous_id μ₁ X) a b
    rw [hA_formula, hA_formula]
    cases a <;> cases b <;> simp [pauli1] <;> ring
  -- 1. Non-self-adjointness: ⟨X, M(Z)⟩ = 0 ≠ 1 = ⟨M(X), Z⟩
  have hnonSA : hsInner (pauli1 1) (momentLM (MonoidHom.id _) continuous_id μ₁ (pauli1 3)) ≠
      hsInner (momentLM (MonoidHom.id _) continuous_id μ₁ (pauli1 1)) (pauli1 3) := by
    rw [hM_formula (pauli1 3), hM_formula (pauli1 1)]
    have hL : hsInner (pauli1 1) (((pauli1 3 false false + pauli1 3 true true) / 2) • pauli1 0 +
        ((pauli1 3 false false + pauli1 3 false true + pauli1 3 true false - pauli1 3 true true) / 4) •
          pauli1 3) = 0 := by
      simp [hsInner, pauli1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    have hR : hsInner (((pauli1 1 false false + pauli1 1 true true) / 2) • pauli1 0 +
        ((pauli1 1 false false + pauli1 1 false true + pauli1 1 true false - pauli1 1 true true) / 4) •
          pauli1 3) (pauli1 3) = 1 := by
      simp [hsInner, pauli1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, map_ofNat]
      norm_num
    rw [hL, hR]
    norm_num
  -- 2. Exact HS norm of A = 1 / √2
  have hZ_hs : ‖matToHS (pauli1 3)‖ = Real.sqrt 2 := by
    rw [norm_matToHS_eq_sqrt, hsNormSq_eq_sum_norm_sq]
    congr 1; simp [pauli1]; norm_num
  have hH_hs : ‖matToHS Hmat‖ = Real.sqrt 2 := by
    rw [norm_matToHS_eq_sqrt, hsNormSq_eq_sum_norm_sq]
    congr 1
    simp only [Fintype.sum_bool, Hmat, pauli1, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
      smul_eq_mul, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    norm_num [abs_of_pos hsq2_pos, hsq2]
  have hA_H : errorLM (MonoidHom.id _) continuous_id μ₁ Hmat =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauli1 3 := by
    rw [hA_formula Hmat]
    congr 1
    simp only [Hmat, pauli1, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    ring
  have hhsA : hsOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁) = 1 / Real.sqrt 2 := by
    apply le_antisymm
    · rw [hsOpNorm_le_iff _ (by positivity)]
      intro X
      rw [hA_formula X, map_smul, norm_smul, hZ_hs]
      have hcs : ‖X false false + X false true + X true false - X true true‖ ≤
          2 * ‖matToHS X‖ := by
        have htr : X false false + X false true + X true false - X true true =
            hsInner (pauli1 1 + pauli1 3) X := by
          simp [hsInner, pauli1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply]
          ring
        rw [htr, ← inner_matToHS]
        have hnorm13 : ‖matToHS (pauli1 1 + pauli1 3)‖ = 2 := by
          rw [norm_matToHS_eq_sqrt, hsNormSq_eq_sum_norm_sq]
          have hs : (∑ i : Bool, ∑ j : Bool, ‖(pauli1 1 + pauli1 3) i j‖ ^ 2) = 4 := by
            simp [pauli1]; norm_num
          rw [hs, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc ‖inner ℂ (matToHS (pauli1 1 + pauli1 3)) (matToHS X)‖
            ≤ ‖matToHS (pauli1 1 + pauli1 3)‖ * ‖matToHS X‖ := norm_inner_le_norm _ _
          _ = 2 * ‖matToHS X‖ := by rw [hnorm13]
      calc ‖(X false false + X false true + X true false - X true true) / 4‖ * Real.sqrt 2
          = (‖X false false + X false true + X true false - X true true‖ / 4) * Real.sqrt 2 := by
            rw [norm_div]; norm_num
        _ ≤ (2 * ‖matToHS X‖ / 4) * Real.sqrt 2 := by gcongr
        _ = (1 / Real.sqrt 2) * ‖matToHS X‖ := by
            field_simp [ne_of_gt hsq2_pos]; rw [hsq2]; ring
    · have hle := norm_matToHS_apply_le (errorLM (MonoidHom.id _) continuous_id μ₁) Hmat
      rw [hA_H, map_smul, norm_smul, hZ_hs, hH_hs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsq2_pos), inv_mul_cancel₀ (ne_of_gt hsq2_pos)] at hle
      have h1 : 1 / Real.sqrt 2 ≤ hsOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁) := by
        rw [div_le_iff₀ hsq2_pos]; linarith
      exact h1
  -- 3. Exact Schatten ∞ → ∞ norm of A = 1 / √2
  have hZ_inf : ‖pauli1 3‖ = 1 := l2_opNorm_unitary Z_u.2
  have hH_inf : ‖Hmat‖ = 1 := l2_opNorm_unitary H_u.2
  have hinfA : schattenInfOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁) = 1 / Real.sqrt 2 := by
    apply le_antisymm
    · rw [schattenInfOpNorm_le_iff _ (by positivity)]
      intro X
      rw [hA_formula X, norm_smul, hZ_inf, mul_one]
      have htrH : (X * Hmat).trace =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (X false false + X false true + X true false - X true true) := by
        simp [Hmat, pauli1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        ring
      have hbd : ‖(X * Hmat).trace‖ ≤ 2 * ‖X‖ := by
        have hH1 : ‖X * Hmat‖ ≤ ‖X‖ := by
          calc ‖X * Hmat‖ ≤ ‖X‖ * ‖Hmat‖ := Matrix.l2_opNorm_mul _ _
            _ = ‖X‖ := by rw [hH_inf, mul_one]
        have hdiag_sum : (X * Hmat).trace = (X * Hmat) false false + (X * Hmat) true true := by
          simp [Matrix.trace, Matrix.diag_apply, add_comm]
        rw [hdiag_sum]
        calc ‖(X * Hmat) false false + (X * Hmat) true true‖
            ≤ ‖(X * Hmat) false false‖ + ‖(X * Hmat) true true‖ := norm_add_le _ _
          _ ≤ ‖X * Hmat‖ + ‖X * Hmat‖ :=
              add_le_add (norm_diag_le_l2_opNorm _ false) (norm_diag_le_l2_opNorm _ true)
          _ ≤ ‖X‖ + ‖X‖ := add_le_add hH1 hH1
          _ = 2 * ‖X‖ := by ring
      rw [htrH, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsq2_pos)] at hbd
      have hsum_le : ‖X false false + X false true + X true false - X true true‖ ≤
          2 * Real.sqrt 2 * ‖X‖ := by
        have h := mul_le_mul_of_nonneg_left hbd (le_of_lt hsq2_pos)
        have hsimp : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ *
            ‖X false false + X false true + X true false - X true true‖) =
            ‖X false false + X false true + X true false - X true true‖ := by
          field_simp [ne_of_gt hsq2_pos]
        linarith
      calc ‖(X false false + X false true + X true false - X true true) / 4‖
          = ‖X false false + X false true + X true false - X true true‖ / 4 := by
            rw [norm_div]; norm_num
        _ ≤ (2 * Real.sqrt 2 * ‖X‖) / 4 := by gcongr
        _ = 1 / Real.sqrt 2 * ‖X‖ := by field_simp [ne_of_gt hsq2_pos]; rw [hsq2]; ring
    · have hle := l2_opNorm_apply_le (errorLM (MonoidHom.id _) continuous_id μ₁) Hmat
      rw [hA_H, norm_smul, hZ_inf, hH_inf, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsq2_pos), ← one_div] at hle
      exact hle
  -- 4. Norms of A^2 = (1/2) • A are (1/2) * (1/√2) = 1/(2√2) ≠ 1/2 = (1/√2)^2!
  have hhsA2 : hsOpNorm (errorLM (MonoidHom.id _) continuous_id (layeredMeasure μ₁ 2)) =
      1 / (2 * Real.sqrt 2) := by
    rw [hA2]
    have hsm : toHSCLM (((1 / 2 : ℝ) : ℂ) • errorLM (MonoidHom.id _) continuous_id μ₁) =
        ((1 / 2 : ℝ) : ℂ) • toHSCLM (errorLM (MonoidHom.id _) continuous_id μ₁) := by
      refine ContinuousLinearMap.ext fun v => ?_; simp [toHSCLM]
    unfold hsOpNorm
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    change (1 / 2) * hsOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁) = _
    rw [hhsA]; ring
  have hinfA2 : schattenInfOpNorm (errorLM (MonoidHom.id _) continuous_id (layeredMeasure μ₁ 2)) =
      1 / (2 * Real.sqrt 2) := by
    rw [hA2]
    have hsm : (((1 / 2 : ℝ) : ℂ) • errorLM (MonoidHom.id _) continuous_id μ₁).toContinuousLinearMap =
        ((1 / 2 : ℝ) : ℂ) • (errorLM (MonoidHom.id _) continuous_id μ₁).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun X => ?_; simp
    unfold schattenInfOpNorm
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    change (1 / 2) * schattenInfOpNorm (errorLM (MonoidHom.id _) continuous_id μ₁) = _
    rw [hinfA]; ring
  have hneq : (1 / (2 * Real.sqrt 2) : ℝ) ≠ (1 / Real.sqrt 2) ^ 2 := by
    intro h
    rw [div_pow, one_pow, hsq2] at h
    have h1 : Real.sqrt 2 = 1 := by
      have hmul := congrArg (fun x => x * (2 * Real.sqrt 2)) h
      field_simp [ne_of_gt hsq2_pos] at hmul
      linarith
    have h2 : (Real.sqrt 2) ^ 2 = 1 ^ 2 := by rw [h1]
    rw [hsq2] at h2
    norm_num at h2
  exact ⟨hnonSA, hhsA, hhsA2, by rw [hhsA, hhsA2]; exact hneq,
    hinfA, hinfA2, by rw [hinfA, hinfA2]; exact hneq⟩

/-- **ERRATUM 1B (`arXiv:2309.09342v3`, pp. 21–22 & 25–26, Eqs. 19–21, 67–68, 72, 86 at `t = 1` & `t = 2`)**:
Even when the single-layer ensemble `μ₁` IS inversion-invariant (so `M_{E_1}^{(t)}` and
`A_{E_1}^{(t)}` are HS-self-adjoint with all eigenvalues in `[0, 1)` and `‖A_{E_1}^{(t)}‖_{2 → 2} < 1`):
- **At `t = 1`** (2 qubits, `G = U(4)`): `μ_2q = (5/6) Unif{I, Z₁, Z₂, Z₁Z₂} + (1/6) Unif(Pauli₂)`
  has HS-self-adjoint `A` with `‖A‖_{2 → 2} = 5/6 < 1`, YET `‖A‖_{∞ → ∞} ≥ 5/4 > 1`,
  `Real.log (1 / ‖A‖_{∞ → ∞}) < 0` (making Theorem 2 Eq. 68's RHS negative!), AND
  `‖A_{E_2}‖_{∞ → ∞} = (5/6) ‖A‖_{∞ → ∞} < ‖A‖_{∞ → ∞}^2` (refuting Lemma 7 Eq. 72 in `∞ → ∞` norm!);
- **At `t = 2`** (1 qubit, `G = U(2)`): `μ_t2 = (7/8) Unif{I, S_z, Z, S_z†} + (1/8) μ_{U(2)}`
  has HS-self-adjoint `A^{(2)}` with `‖A^{(2)}‖_{2 → 2} = 7/8 < 1`, YET `‖A^{(2)}‖_{∞ → ∞} ≥ 7/6 > 1`,
  `Real.log (1 / ‖A^{(2)}‖_{∞ → ∞}) < 0`, AND
  `‖A_{E_2}^{(2)}‖_{∞ → ∞} = (7/8) ‖A^{(2)}‖_{∞ → ∞} < ‖A^{(2)}‖_{∞ → ∞}^2`
  (directly refuting Theorem 2 Eq. 20, Lemma 7, and Theorem 3 Eq. 21/86 under Eq. 19/67)! -/
theorem erratum_selfadjoint_schatten_inf_exceeds_one_t2
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)] [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    have : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
      isCompact_iff_compactSpace.mp
        (QatlibQuantumMachineLearning.Papers.ScramblerGrad.complex_unitary_isCompact (N := Bool))
    ∃ (μ₁ : Measure (Matrix.unitaryGroup Bool ℂ)),
      ∃ (_ : IsProbabilityMeasure μ₁),
        μ₁.IsInvInvariant ∧
        hsOpNorm (errorLM (twoCopyRep (MonoidHom.id _)) (continuous_twoCopyRep _ continuous_id) μ₁) =
          7 / 8 ∧
        7 / 6 ≤ schattenInfOpNorm (errorLM (twoCopyRep (MonoidHom.id _))
          (continuous_twoCopyRep _ continuous_id) μ₁) ∧
        Real.log (1 / schattenInfOpNorm (errorLM (twoCopyRep (MonoidHom.id _))
          (continuous_twoCopyRep _ continuous_id) μ₁)) < 0 ∧
        schattenInfOpNorm (errorLM (twoCopyRep (MonoidHom.id _))
          (continuous_twoCopyRep _ continuous_id) (layeredMeasure μ₁ 2)) <
          (schattenInfOpNorm (errorLM (twoCopyRep (MonoidHom.id _))
            (continuous_twoCopyRep _ continuous_id) μ₁)) ^ 2 := by
  have : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
    isCompact_iff_compactSpace.mp
      (QatlibQuantumMachineLearning.Papers.ScramblerGrad.complex_unitary_isCompact (N := Bool))
  let zGate : Fin 4 → Matrix.unitaryGroup Bool ℂ := fun k => xzGate ⟨k.val, by omega⟩
  let μZ4 : Measure (Matrix.unitaryGroup Bool ℂ) := uniformFiniteMeasure zGate
  have : IsProbabilityMeasure μZ4 := uniformFiniteMeasure_isProbabilityMeasure (by norm_num) zGate
  let eZ : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 3, 2, 1]
      invFun := ![0, 3, 2, 1]
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  have hμZ4_inv : μZ4.IsInvInvariant := by
    refine uniformFiniteMeasure_isInvInvariant_of_equiv zGate eZ fun k => ?_
    apply Subtype.ext
    change (xzGateMat ⟨k.val, by omega⟩)ᴴ = xzGateMat ⟨(eZ k).val, by omega⟩
    fin_cases k <;> ext a b <;> cases a <;> cases b <;>
      simp [eZ, xzGateMat, Matrix.conjTranspose_apply]
  let c7 : ℝ≥0∞ := (7 : ℝ≥0∞) / 8
  let c1 : ℝ≥0∞ := (1 : ℝ≥0∞) / 8
  let μ₁ : Measure (Matrix.unitaryGroup Bool ℂ) := c7 • μZ4 + c1 • compactHaar (Matrix.unitaryGroup Bool ℂ)
  have hprob : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    simp only [μ₁, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, c7, c1]
    rw [← ENNReal.add_div]
    have h8 : (7 : ℝ≥0∞) + 1 = 8 := by norm_num
    rw [h8, ENNReal.div_self (by norm_num) (by norm_num)]
  have hinv : μ₁.IsInvInvariant := by
    refine ⟨?_⟩
    rw [Measure.inv_def]
    refine Measure.ext fun s hs => ?_
    have hmeas : Measurable (Inv.inv : Matrix.unitaryGroup Bool ℂ → Matrix.unitaryGroup Bool ℂ) :=
      continuous_inv.measurable
    rw [Measure.map_apply hmeas hs]
    simp only [μ₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have h1 : μZ4 (Inv.inv ⁻¹' s) = μZ4 s := by
      have := congrArg (fun ν : Measure _ => ν s) hμZ4_inv.inv_eq_self
      rwa [Measure.inv_def, Measure.map_apply hmeas hs] at this
    have h2 : compactHaar (Matrix.unitaryGroup Bool ℂ) (Inv.inv ⁻¹' s) =
        compactHaar (Matrix.unitaryGroup Bool ℂ) s := by
      have := congrArg (fun ν : Measure _ => ν s)
        (compactHaar_isInvInvariant (G := Matrix.unitaryGroup Bool ℂ)).inv_eq_self
      rwa [Measure.inv_def, Measure.map_apply hmeas hs] at this
    rw [h1, h2]
  refine ⟨μ₁, hprob, hinv, ?_⟩
  let π2 := twoCopyRep (MonoidHom.id (Matrix.unitaryGroup Bool ℂ))
  have hπ2 : Continuous π2 := continuous_twoCopyRep _ continuous_id
  -- Exact decomposition: errorLM π2 hπ2 μ₁ = (7/8) • errorLM π2 hπ2 μZ4
  have hA_eq : errorLM π2 hπ2 μ₁ = ((7 / 8 : ℝ) : ℂ) • errorLM π2 hπ2 μZ4 := by
    ext X a b
    have hcont : Continuous (fun g : Matrix.unitaryGroup Bool ℂ =>
        adConj (π2 g : Matrix (Bool × Bool) (Bool × Bool) ℂ) X a b) :=
      continuous_adConj_entry π2 hπ2 X a b
    have hintZ : Integrable (fun g => adConj (π2 g : Matrix (Bool × Bool) (Bool × Bool) ℂ) X a b) μZ4 :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintG : Integrable (fun g => adConj (π2 g : Matrix (Bool × Bool) (Bool × Bool) ℂ) X a b)
        (compactHaar _) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc7 : c7.toReal = 7 / 8 := by simp [c7]
    have hc1 : c1.toReal = 1 / 8 := by simp [c1]
    have hM1 : momentOp π2 μ₁ X a b =
        ((7 / 8 : ℝ) : ℂ) * momentOp π2 μZ4 X a b + ((1 / 8 : ℝ) : ℂ) * haarMomentOp π2 X a b := by
      change ∫ g, adConj (π2 g : Matrix (Bool × Bool) (Bool × Bool) ℂ) X a b ∂(c7 • μZ4 + c1 • compactHaar _) = _
      have hc7_top : c7 ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
      have hc1_top : c1 ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
      rw [MeasureTheory.integral_add_measure (hintZ.smul_measure hc7_top)
          (hintG.smul_measure hc1_top),
        MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure, hc7, hc1]
      simp only [Complex.real_smul]
      rfl
    change momentOp π2 μ₁ X a b - haarMomentOp π2 X a b =
      ((7 / 8 : ℝ) : ℂ) * (momentOp π2 μZ4 X a b - haarMomentOp π2 X a b)
    rw [hM1]
    push_cast; ring
  -- Compute PZ = momentLM π2 hπ2 μZ4 is an idempotent projector on the 16-dim space!
  have hPZ_sum : ∀ X : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      momentLM π2 hπ2 μZ4 X =
        ((4 : ℝ)⁻¹ : ℂ) • ∑ k : Fin 4,
          adConj ((zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ)) X := by
    intro X
    change momentOp π2 μZ4 X = _
    rw [momentOp_eq_bochner_integral π2 hπ2 μZ4 X]
    unfold μZ4
    rw [integral_uniformFiniteMeasure zGate]
    ext a b; simp [π2, twoCopyRep, Complex.real_smul]
  have hPZ_idem : (momentLM π2 hπ2 μZ4).comp (momentLM π2 hπ2 μZ4) = momentLM π2 hπ2 μZ4 := by
    -- `zGate` is the cyclic subgroup {I, S_z, Z, S_z†} of order 4!
    have hmul_z : ∀ j k : Fin 4, zGate j * zGate k = zGate (j + k) := by
      intro j k; apply Subtype.ext
      change xzGateMat ⟨j.val, by omega⟩ * xzGateMat ⟨k.val, by omega⟩ =
        xzGateMat ⟨(j + k).val, by omega⟩
      fin_cases j <;> fin_cases k <;> ext a b <;> cases a <;> cases b <;>
        simp [xzGateMat, Matrix.mul_apply]
    ext X a b
    change momentLM π2 hπ2 μZ4 (momentLM π2 hπ2 μZ4 X) a b = momentLM π2 hπ2 μZ4 X a b
    rw [hPZ_sum, hPZ_sum]
    simp only [Matrix.smul_apply, Matrix.sum_apply, adConj_smul]
    have hshift : ∀ j : Fin 4,
        (∑ k : Fin 4, adConj ((zGate j : Matrix Bool Bool ℂ) ⊗ₖ (zGate j : Matrix Bool Bool ℂ))
          (adConj ((zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ)) X) a b) =
        ∑ k : Fin 4, adConj ((zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ)) X a b := by
      intro j
      have hterm : ∀ k : Fin 4,
          adConj ((zGate j : Matrix Bool Bool ℂ) ⊗ₖ (zGate j : Matrix Bool Bool ℂ))
            (adConj ((zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ)) X) =
          adConj ((zGate (j + k) : Matrix Bool Bool ℂ) ⊗ₖ (zGate (j + k) : Matrix Bool Bool ℂ)) X := by
        intro k
        rw [← adConj_mul, ← Matrix.mul_kronecker_mul]
        have hjk : (zGate j : Matrix Bool Bool ℂ) * (zGate k : Matrix Bool Bool ℂ) =
            (zGate (j + k) : Matrix Bool Bool ℂ) := by
          rw [← hmul_z j k]; rfl
        rw [hjk]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ => rfl
    have hlin : ∀ j : Fin 4,
        adConj ((zGate j : Matrix Bool Bool ℂ) ⊗ₖ (zGate j : Matrix Bool Bool ℂ))
          (∑ k : Fin 4, adConj ((zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ)) X) =
        ∑ k : Fin 4, adConj ((zGate j : Matrix Bool Bool ℂ) ⊗ₖ (zGate j : Matrix Bool Bool ℂ))
          (adConj ((zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ)) X) := by
      intro j
      unfold adConj
      rw [Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [hlin, Matrix.sum_apply, hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [smul_eq_mul]
    push_cast; ring
  -- Hence P_Z - M_G is an idempotent HS-self-adjoint projector!
  have hAZ_idem : (errorLM π2 hπ2 μZ4) ^ 2 = errorLM π2 hπ2 μZ4 := by
    have habs := haarMomentLM_absorption π2 hπ2 μZ4
    rw [pow_two]
    change (momentLM π2 hπ2 μZ4 - haarMomentLM π2 hπ2) *
      (momentLM π2 hπ2 μZ4 - haarMomentLM π2 hπ2) = momentLM π2 hπ2 μZ4 - haarMomentLM π2 hπ2
    rw [sub_mul, mul_sub, mul_sub]
    have h1 : momentLM π2 hπ2 μZ4 * momentLM π2 hπ2 μZ4 = momentLM π2 hπ2 μZ4 := hPZ_idem
    have h2 : momentLM π2 hπ2 μZ4 * haarMomentLM π2 hπ2 = haarMomentLM π2 hπ2 := habs.2.1
    have h3 : haarMomentLM π2 hπ2 * momentLM π2 hπ2 μZ4 = haarMomentLM π2 hπ2 := habs.1
    have h4 : haarMomentLM π2 hπ2 * haarMomentLM π2 hπ2 = haarMomentLM π2 hπ2 := habs.2.2
    rw [h1, h2, h3, h4]
    abel
  -- Therefore A_{E_2} = (7/8) • A_{E_1}!
  have hA2_eq : errorLM π2 hπ2 (layeredMeasure μ₁ 2) = ((7 / 8 : ℝ) : ℂ) • errorLM π2 hπ2 μ₁ := by
    rw [(lemma7_errorOp_eq_pow_and_spectral_norm π2 hπ2 μ₁ (by omega)).1, hA_eq]
    rw [pow_two, smul_mul_smul_comm]
    have hmul : errorLM π2 hπ2 μZ4 * errorLM π2 hπ2 μZ4 = errorLM π2 hπ2 μZ4 := by
      rw [← pow_two]; exact hAZ_idem
    rw [hmul, smul_smul]
  -- Evaluate A_{E_1} on M = diag(1, -1, -1, -1) (`‖M‖ = 1`)
  let M : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.diagonal fun p : Bool × Bool => if p = (false, false) then (1 : ℂ) else -1
  have hM_norm : ‖M‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hle : (Finset.univ.sup fun p : Bool × Bool =>
        ‖if p = (false, false) then (1 : ℂ) else -1‖₊) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun p _ => ?_
        by_cases hp : p = (false, false) <;> simp [hp]
      · have h := Finset.le_sup (f := fun p : Bool × Bool =>
            ‖if p = (false, false) then (1 : ℂ) else -1‖₊) (Finset.mem_univ (false, false))
        exact le_trans (by simp) h
    rw [hle]; simp
  have hPZ_M : momentLM π2 hπ2 μZ4 M = M := by
    -- Every `zGate k` is diagonal unitary, so `zGate k ⊗ zGate k` commutes with diagonal `M`!
    have hfix_z : ∀ k : Fin 4,
        adConj ((zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ)) M = M := by
      intro k
      let d : Bool → ℂ := fun b => xzGateMat ⟨k.val, by omega⟩ b b
      have hdiag_z : (zGate k : Matrix Bool Bool ℂ) = Matrix.diagonal d := by
        fin_cases k <;> ext a b <;> cases a <;> cases b <;> simp [d, zGate, xzGate, xzGateMat]
      have hdk : ∀ b : Bool, d b * star (d b) = 1 := by
        intro b
        fin_cases k <;> cases b <;> simp [d, xzGateMat, Complex.conj_I]
      have hkron_d : (zGate k : Matrix Bool Bool ℂ) ⊗ₖ (zGate k : Matrix Bool Bool ℂ) =
          Matrix.diagonal (fun p : Bool × Bool => d p.1 * d p.2) := by
        rw [hdiag_z]
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
        by_cases h1 : a = c <;> by_cases h2 : b = e <;> simp [h1, h2]
      unfold adConj
      rw [hkron_d, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext ⟨a, b⟩
      change (d a * d b) * (if (a, b) = (false, false) then (1 : ℂ) else -1) * star (d a * d b) =
        if (a, b) = (false, false) then (1 : ℂ) else -1
      rw [star_mul']
      have hunit : (d a * d b) * (star (d a) * star (d b)) = 1 := by
        calc (d a * d b) * (star (d a) * star (d b))
            = (d a * star (d a)) * (d b * star (d b)) := by ring
          _ = 1 * 1 := by rw [hdk a, hdk b]
          _ = 1 := one_mul 1
      calc (d a * d b) * (if (a, b) = (false, false) then (1 : ℂ) else -1) * (star (d a) * star (d b))
          = ((d a * d b) * (star (d a) * star (d b))) *
              (if (a, b) = (false, false) then (1 : ℂ) else -1) := by ring
        _ = if (a, b) = (false, false) then (1 : ℂ) else -1 := by rw [hunit, one_mul]
    rw [hPZ_sum M]
    simp_rw [hfix_z, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ 4 M, smul_smul]
    norm_num
  -- Compute `haarMomentOp π2 M (false, false) (false, false) = -1/3`
  have hMG_M_00 : haarMomentLM π2 hπ2 M (false, false) (false, false) = -(1 / 3 : ℂ) := by
    let P (p q : Fin 4) : Matrix (Bool × Bool) (Bool × Bool) ℂ := pauli1 p ⊗ₖ pauli1 q
    let CM : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      (-(1 / 2 : ℂ)) • P 0 0 + (1 / 6 : ℂ) • (P 1 1 + P 2 2 + P 3 3)
    have hM_split : M = CM + (1 / 2 : ℂ) • P 3 0 + (1 / 2 : ℂ) • P 0 3 +
        (-(1 / 4 : ℂ)) • (P 1 1 - P 3 3) + (1 / 12 : ℂ) • (P 1 1 - (2 : ℂ) • P 2 2 + P 3 3) := by
      ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
        simp only [M, CM, P, pauli1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, smul_eq_mul,
          ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq, and_self, and_false,
          false_and] <;> ring_nf
    -- Commutant fixes CM
    have hCM_comm : CM ∈ repCommutant π2 := by
      let swapB : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
        Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
      have hCM_swap : CM = (-(2 / 3 : ℂ)) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
          (1 / 3 : ℂ) • swapB := by
        ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
          simp only [CM, P, pauli1, swapB, Matrix.add_apply, Matrix.smul_apply,
            Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq, and_self, and_false,
            false_and] <;> (ring_nf; try simp only [Complex.I_sq]; try norm_num)
      intro g
      rw [hCM_swap, adConj_add, adConj_smul, adConj_smul]
      set U : Matrix Bool Bool ℂ := (g : Matrix Bool Bool ℂ)
      have hUU : (U ⊗ₖ U) * (U ⊗ₖ U)ᴴ = 1 := by
        simpa [π2, twoCopyRep, Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (π2 g).2
      have h1 : adConj (π2 g : Matrix (Bool × Bool) (Bool × Bool) ℂ) 1 = 1 := by
        unfold adConj; rw [Matrix.mul_one]; exact hUU
      have h2 : adConj (π2 g : Matrix (Bool × Bool) (Bool × Bool) ℂ) swapB = swapB := by
        have hmul : (U ⊗ₖ U) * swapB = swapB * (U ⊗ₖ U) := by
          ext ⟨a, b⟩ ⟨c, d⟩
          cases a <;> cases b <;> cases c <;> cases d <;>
            simp [Matrix.mul_apply, swapB, Matrix.kroneckerMap_apply, Fintype.sum_prod_type] <;> ring
        change (U ⊗ₖ U) * swapB * (U ⊗ₖ U)ᴴ = swapB
        rw [hmul, Matrix.mul_assoc, hUU, Matrix.mul_one]
      rw [h1, h2]
    have hMG_CM : haarMomentLM π2 hπ2 CM = CM :=
      (lemma5_momentOp_contraction_and_eigenvalues π2 hπ2 (compactHaar _)).2.2.2 CM hCM_comm
    -- Each of the 4 traceless terms is killed by M_G via a single explicit unitary U ∈ U(2)!
    have hkill_by_unitary : ∀ (X : Matrix (Bool × Bool) (Bool × Bool) ℂ)
        (U : Matrix.unitaryGroup Bool ℂ),
        adConj (π2 U : Matrix (Bool × Bool) (Bool × Bool) ℂ) X = -X →
        haarMomentLM π2 hπ2 X = 0 := by
      intro X U hneg
      have hinvU := (lemma2_haarMomentOp_orthogonal_projection π2 hπ2).2.2.1 U X
      change haarMomentOp π2 X = 0
      rw [hneg] at hinvU
      have hneg_op : haarMomentOp π2 (-X) = -haarMomentOp π2 X := by
        change haarMomentLM π2 hπ2 (-X) = -haarMomentLM π2 hπ2 X
        exact map_neg _ X
      rw [hneg_op] at hinvU
      ext a b
      have h := congrFun (congrFun hinvU a) b
      simp only [Matrix.neg_apply] at h
      have h2 : (2 : ℂ) * haarMomentOp π2 X a b = 0 := by
        calc (2 : ℂ) * haarMomentOp π2 X a b = haarMomentOp π2 X a b + haarMomentOp π2 X a b := by ring
          _ = -haarMomentOp π2 X a b + haarMomentOp π2 X a b := by nth_rw 1 [← h]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hMG_30 : haarMomentLM π2 hπ2 (P 3 0) = 0 := by
      refine hkill_by_unitary (P 3 0) (xzGate 6) ?_
      change adConj ((xzGate 6 : Matrix Bool Bool ℂ) ⊗ₖ (xzGate 6 : Matrix Bool Bool ℂ)) (P 3 0) = -P 3 0
      unfold adConj P
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      change adConj (xzGate 6 : Matrix Bool Bool ℂ) (pauli1 3) ⊗ₖ
        adConj (xzGate 6 : Matrix Bool Bool ℂ) (pauli1 0) = -(pauli1 3 ⊗ₖ pauli1 0)
      rw [adConj_xzGate_pauli1, adConj_xzGate_pauli1]
      dsimp only [xzPauliImage]
      ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
    have hMG_03 : haarMomentLM π2 hπ2 (P 0 3) = 0 := by
      refine hkill_by_unitary (P 0 3) (xzGate 6) ?_
      unfold adConj P
      change ((xzGate 6 : Matrix Bool Bool ℂ) ⊗ₖ (xzGate 6 : Matrix Bool Bool ℂ)) *
        (pauli1 0 ⊗ₖ pauli1 3) * ((xzGate 6 : Matrix Bool Bool ℂ) ⊗ₖ (xzGate 6 : Matrix Bool Bool ℂ))ᴴ = _
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      change adConj (xzGate 6 : Matrix Bool Bool ℂ) (pauli1 0) ⊗ₖ
        adConj (xzGate 6 : Matrix Bool Bool ℂ) (pauli1 3) = -(pauli1 0 ⊗ₖ pauli1 3)
      rw [adConj_xzGate_pauli1, adConj_xzGate_pauli1]
      dsimp only [xzPauliImage]
      ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]
    -- Use symmetry `S_z` (swaps X↔Y) and `S_x` (swaps Y↔Z) to show `M_G(P 1 1) = M_G(P 2 2) = M_G(P 3 3)`!
    have hMG_11_eq_22 : haarMomentLM π2 hπ2 (P 1 1) = haarMomentLM π2 hπ2 (P 2 2) := by
      have h1 := (lemma2_haarMomentOp_orthogonal_projection π2 hπ2).2.2.1 (xzGate 1) (P 1 1)
      have had : adConj (π2 (xzGate 1) : Matrix (Bool × Bool) (Bool × Bool) ℂ) (P 1 1) = P 2 2 := by
        unfold adConj P
        change ((xzGate 1 : Matrix Bool Bool ℂ) ⊗ₖ (xzGate 1 : Matrix Bool Bool ℂ)) *
          (pauli1 1 ⊗ₖ pauli1 1) * ((xzGate 1 : Matrix Bool Bool ℂ) ⊗ₖ (xzGate 1 : Matrix Bool Bool ℂ))ᴴ = _
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        change adConj (xzGate 1 : Matrix Bool Bool ℂ) (pauli1 1) ⊗ₖ
          adConj (xzGate 1 : Matrix Bool Bool ℂ) (pauli1 1) = pauli1 2 ⊗ₖ pauli1 2
        rw [adConj_xzGate_pauli1]; rfl
      rw [had] at h1
      exact h1.symm
    have hMG_22_eq_33 : haarMomentLM π2 hπ2 (P 2 2) = haarMomentLM π2 hπ2 (P 3 3) := by
      have h1 := (lemma2_haarMomentOp_orthogonal_projection π2 hπ2).2.2.1 (xzGate 5) (P 2 2)
      have had : adConj (π2 (xzGate 5) : Matrix (Bool × Bool) (Bool × Bool) ℂ) (P 2 2) = P 3 3 := by
        unfold adConj P
        change ((xzGate 5 : Matrix Bool Bool ℂ) ⊗ₖ (xzGate 5 : Matrix Bool Bool ℂ)) *
          (pauli1 2 ⊗ₖ pauli1 2) * ((xzGate 5 : Matrix Bool Bool ℂ) ⊗ₖ (xzGate 5 : Matrix Bool Bool ℂ))ᴴ = _
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        change adConj (xzGate 5 : Matrix Bool Bool ℂ) (pauli1 2) ⊗ₖ
          adConj (xzGate 5 : Matrix Bool Bool ℂ) (pauli1 2) = pauli1 3 ⊗ₖ pauli1 3
        rw [adConj_xzGate_pauli1]; rfl
      rw [had] at h1
      exact h1.symm
    have hMG_M : haarMomentLM π2 hπ2 M = CM := by
      rw [hM_split, map_add, map_add, map_add, map_add, hMG_CM, map_smul, map_smul, map_smul,
        map_smul, map_sub, map_add, map_sub, map_smul, hMG_30, hMG_03, hMG_11_eq_22, hMG_22_eq_33]
      ext a b; simp; ring
    rw [hMG_M]
    simp [CM, P, pauli1]
    norm_num
  -- Now ‖A(M)‖ ≥ ‖A(M) (false, false) (false, false)‖ = 7/6!
  have hAM_00 : errorLM π2 hπ2 μ₁ M (false, false) (false, false) = (7 / 6 : ℂ) := by
    rw [hA_eq]
    change ((7 / 8 : ℝ) : ℂ) * (momentLM π2 hπ2 μZ4 M (false, false) (false, false) -
      haarMomentLM π2 hπ2 M (false, false) (false, false)) = (7 / 6 : ℂ)
    rw [hPZ_M, hMG_M_00]
    simp [M]
    norm_num
  have hinf_ge : (7 / 6 : ℝ) ≤ schattenInfOpNorm (errorLM π2 hπ2 μ₁) := by
    have h1 : (7 / 6 : ℝ) = ‖errorLM π2 hπ2 μ₁ M (false, false) (false, false)‖ := by
      rw [hAM_00]; norm_num
    have h2 : ‖errorLM π2 hπ2 μ₁ M (false, false) (false, false)‖ ≤ ‖errorLM π2 hπ2 μ₁ M‖ :=
      norm_diag_le_l2_opNorm _ (false, false)
    have h3 : ‖errorLM π2 hπ2 μ₁ M‖ ≤ schattenInfOpNorm (errorLM π2 hπ2 μ₁) * ‖M‖ :=
      l2_opNorm_apply_le _ M
    rw [hM_norm, mul_one] at h3
    linarith
  -- Compute exact HS norm of A = 7/8 (since A = (7/8) * nonzero self-adjoint projector!)
  have hhs_eq : hsOpNorm (errorLM π2 hπ2 μ₁) = 7 / 8 := by
    have hSymmZ := (momentLM_and_errorLM_isSymmetric_of_isInvInvariant π2 hπ2 μZ4).2
    have hAZ_norm : hsOpNorm (errorLM π2 hπ2 μZ4) = 1 := by
      obtain ⟨X, ev, hXnorm, hXeig, hnorm_eq⟩ :=
        (hsOpNorm_pow_eq_of_isSymmetric (errorLM π2 hπ2 μZ4) hSymmZ).2 inferInstance
      have hsq_eig : (ev ^ 2 : ℂ) • X = (ev : ℂ) • X := by
        have h1 := LinearMap.congr_fun hAZ_idem X
        rw [pow_two] at h1
        change errorLM π2 hπ2 μZ4 (errorLM π2 hπ2 μZ4 X) = errorLM π2 hπ2 μZ4 X at h1
        rw [hXeig, map_smul, hXeig, smul_smul, ← pow_two] at h1
        exact h1
      have hXne : X ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at hXnorm; norm_num at hXnorm
      have hev_01 : ev = 0 ∨ ev = 1 := by
        have hsub : ((ev ^ 2 - ev : ℝ) : ℂ) • X = 0 := by
          push_cast; rw [sub_smul, hsq_eig, sub_self]
        have h0 := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hXne)
        have hfac : ev * (ev - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h)
      rcases hev_01 with rfl | rfl
      · exfalso
        have h0 : hsOpNorm (errorLM π2 hπ2 μZ4) = 0 := by simpa using hnorm_eq
        have hAMZ : errorLM π2 hπ2 μZ4 M (false, false) (false, false) = (4 / 3 : ℂ) := by
          change momentLM π2 hπ2 μZ4 M (false, false) (false, false) -
            haarMomentLM π2 hπ2 M (false, false) (false, false) = _
          rw [hPZ_M, hMG_M_00]; simp [M]; norm_num
        have hle := norm_matToHS_apply_le (errorLM π2 hπ2 μZ4) M
        rw [h0, zero_mul] at hle
        have hzero : errorLM π2 hπ2 μZ4 M = 0 :=
          (matToHS (N := Bool × Bool)).injective (by simpa using norm_le_zero_iff.mp hle)
        rw [hzero] at hAMZ; simp only [Matrix.zero_apply] at hAMZ; norm_num at hAMZ
      · simpa using hnorm_eq
    rw [hA_eq]
    have hsm : toHSCLM (((7 / 8 : ℝ) : ℂ) • errorLM π2 hπ2 μZ4) =
        ((7 / 8 : ℝ) : ℂ) • toHSCLM (errorLM π2 hπ2 μZ4) := by
      refine ContinuousLinearMap.ext fun v => ?_; simp [toHSCLM]
    unfold hsOpNorm
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
    change (7 / 8) * hsOpNorm (errorLM π2 hπ2 μZ4) = 7 / 8
    rw [hAZ_norm, mul_one]
  -- Negative log and Lemma 7 failure in Schatten ∞ → ∞ norm!
  have hlog_neg : Real.log (1 / schattenInfOpNorm (errorLM π2 hπ2 μ₁)) < 0 := by
    have hgt1 : 1 < schattenInfOpNorm (errorLM π2 hπ2 μ₁) := by linarith
    have hlt1 : 1 / schattenInfOpNorm (errorLM π2 hπ2 μ₁) < 1 :=
      (div_lt_one (by linarith)).mpr hgt1
    exact Real.log_neg (by positivity) hlt1
  have hL2_lt : schattenInfOpNorm (errorLM π2 hπ2 (layeredMeasure μ₁ 2)) <
      (schattenInfOpNorm (errorLM π2 hπ2 μ₁)) ^ 2 := by
    rw [hA2_eq]
    have hsm : (((7 / 8 : ℝ) : ℂ) • errorLM π2 hπ2 μ₁).toContinuousLinearMap =
        ((7 / 8 : ℝ) : ℂ) • (errorLM π2 hπ2 μ₁).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun X => ?_; simp
    unfold schattenInfOpNorm
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
    change (7 / 8) * schattenInfOpNorm (errorLM π2 hπ2 μ₁) <
      (schattenInfOpNorm (errorLM π2 hπ2 μ₁)) ^ 2
    nlinarith
  exact ⟨hhs_eq, hinf_ge, hlog_neg, hL2_lt⟩

/-- **ERRATUM 2 (`arXiv:2309.09342v3`, p. 21, Proof of Lemma 6)**:
Page 21 claims that for any `A ∈ p` (orthogonal to `comm(G)`) with `‖A‖ = 1`, there exists
`Ũ ∈ G` with `|⟨A, Ũ^{⊗ t} A (Ũ†)^{⊗ t}⟩| < 1 - ε`.
Refutation for `G = U(1)_Z = {diag(e^{-iθ}, e^{iθ})}` (`t = 1`): `A = |0⟩⟨1|` satisfies
`‖A‖_2 = 1`, `‖A‖_∞ = 1`, and is HS-orthogonal to every diagonal matrix `D ∈ comm(U(1)_Z)`,
yet `|⟨A, U(θ) A U(θ)†⟩_HS| = 1` for EVERY `θ : ℝ`! -/
theorem erratum_lemma6_abs_inner_product_u1 :
    let A : Matrix Bool Bool ℂ := Matrix.single false true (1 : ℂ)
    ‖matToHS A‖ = 1 ∧
    ‖A‖ = 1 ∧
    (∀ d : Bool → ℂ, hsInner (Matrix.diagonal d) A = 0) ∧
    (∀ θ : ℝ,
      let U : Matrix Bool Bool ℂ :=
        Matrix.diagonal fun b : Bool => if b = false then Complex.exp (-Complex.I * θ)
          else Complex.exp (Complex.I * θ)
      U ∈ Matrix.unitaryGroup Bool ℂ ∧
      ‖hsInner A (adConj U A)‖ = 1) := by
  intro A
  have hhs : ‖matToHS A‖ = 1 := by
    rw [norm_matToHS_eq_sqrt, hsNormSq_eq_sum_norm_sq]
    have hs : (∑ i : Bool, ∑ j : Bool, ‖A i j‖ ^ 2) = 1 := by
      simp [A, Matrix.single_apply]
    rw [hs, Real.sqrt_one]
  have hinf : ‖A‖ = 1 := by
    apply le_antisymm
    · exact (l2_opNorm_le_norm_matToHS A).trans (le_of_eq hhs)
    · let e1 : EuclideanSpace ℂ Bool := EuclideanSpace.single true (1 : ℂ)
      have he1 : ‖e1‖ = 1 := by simp [e1]
      have hact : ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) A e1‖ = 1 := by
        have hsq : ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) A e1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Matrix.ofLp_toEuclideanCLM, A, e1, Matrix.mulVec, dotProduct,
            Matrix.single_apply, EuclideanSpace.single]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
      have hle := (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) A).le_opNorm e1
      rw [Matrix.l2_opNorm_toEuclideanCLM, he1, hact, mul_one] at hle
      exact hle
  have horth : ∀ d : Bool → ℂ, hsInner (Matrix.diagonal d) A = 0 := by
    intro d
    simp [hsInner, A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  refine ⟨hhs, hinf, horth, fun θ => ?_⟩
  dsimp only
  set U : Matrix Bool Bool ℂ :=
    Matrix.diagonal fun b : Bool => if b = false then Complex.exp (-Complex.I * θ)
      else Complex.exp (Complex.I * θ)
  have hU_mem : U ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b; cases a <;> cases b <;>
      simp [U, Matrix.mul_apply, ← Complex.exp_conj, ← Complex.exp_add]
  have hconj : hsInner A (adConj U A) = Complex.exp (-(2 * θ : ℝ) * Complex.I) := by
    simp only [hsInner, adConj, A, U, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.diagonal_apply, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, Complex.star_def,
      ← Complex.exp_conj, map_mul, map_one, map_zero, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    ring_nf
    congr 1; push_cast; ring
  refine ⟨hU_mem, ?_⟩
  rw [hconj]
  simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(2 * θ))

/-- **ERRATUM 3 (`arXiv:2309.09342v3`, p. 27, Section X Eq. 97)**:
Equation (97) lists `i{X_i Z...Z X_j, X_i Z...Z Y_j, Y_i Z...Z X_j, Y_i Z...Z Y_j}_{1 ≤ i < j ≤ n}`
as an orthogonal basis of `so(2n)`. For every `n ≥ 1`, this set has cardinality `2 n (n - 1)`,
strictly smaller than `dim(so(2n)) = n (2n - 1)`, omitting the `n` Cartan elements `{i Z_k}_{k=1}^n`. -/
theorem erratum_eq97_so2n_basis_cardinality {n : ℕ} (hn : 1 ≤ n) :
    4 * Fintype.card (UpperPair n) = 2 * n * (n - 1) ∧
    4 * Fintype.card (UpperPair n) + n = n * (2 * n - 1) ∧
    4 * Fintype.card (UpperPair n) < Fintype.card (UpperPair (2 * n)) := by
  rw [card_upperPair, card_upperPair_two_mul]
  have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  obtain ⟨m, hm⟩ := heven
  have h1 : 4 * (n * (n - 1) / 2) = 2 * n * (n - 1) := by
    have h2m : 2 * n * (n - 1) = 2 * (n * (n - 1)) := by ring
    rw [h2m, hm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    ring
  have h2 : 2 * n * (n - 1) + n = n * (2 * n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
        have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [Nat.add_sub_cancel, hsub]; ring
  refine ⟨h1, by rw [h1, h2], by rw [h1]; omega⟩

/-- **ERRATUM 4 (`arXiv:2309.09342v3`, p. 25 below Eq. 90)**:
Page 25 asserts the strict inequality `‖ρ‖_∞ < 1` for density matrices `ρ` in the proof of
Theorem 3; in fact every pure state `ρ = |0⟩⟨0|^{⊗ n}` (`zeroProjN n`) is a valid density matrix
(`ρ ≥ 0`, `Tr ρ = 1`) with `‖ρ‖_∞ = 1`, NOT `< 1`. -/
theorem erratum_eq90_pure_state_strict_norm (n : ℕ) :
    (zeroProjN n).PosSemidef ∧
    (zeroProjN n).trace = 1 ∧
    ‖zeroProjN n‖ = 1 ∧
    ¬ (‖zeroProjN n‖ < 1) := by
  let z0 : Fin n → Bool := fun _ => false
  have hdiag : zeroProjN n = Matrix.diagonal (fun x : Fin n → Bool => if x = z0 then (1 : ℂ) else 0) := by
    ext x y
    simp only [zeroProjN, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x = z0
      · subst hx; simp [z0]
      · have hx' : ¬ (z0 = x) := fun h => hx h.symm
        simp [hx, hx', z0]
    · have hnot : ¬ (z0 = x ∧ z0 = y) := fun ⟨h1, h2⟩ => hxy (h1.symm.trans h2)
      simp [hxy, hnot, z0]
  have hpsd : (zeroProjN n).PosSemidef := by
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro x; by_cases hx : x = z0 <;> simp [hx]
  have htr : (zeroProjN n).trace = 1 := by
    rw [hdiag, Matrix.trace_diagonal, Finset.sum_eq_single z0]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ z0) h
  have hnorm : ‖zeroProjN n‖ = 1 := by
    rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hsup : (Finset.univ.sup fun x : Fin n → Bool => ‖if x = z0 then (1 : ℂ) else 0‖₊) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun x _ => ?_; by_cases hx : x = z0 <;> simp [hx]
      · have h := Finset.le_sup (f := fun x : Fin n → Bool => ‖if x = z0 then (1 : ℂ) else 0‖₊)
          (Finset.mem_univ z0)
        simpa using h
    rw [hsup]; simp
  exact ⟨hpsd, htr, hnorm, by rw [hnorm]; exact lt_irrefl _⟩

end SourceErrataAudit

end

end QatlibQuantumMachineLearning.Papers.LieBarren23
