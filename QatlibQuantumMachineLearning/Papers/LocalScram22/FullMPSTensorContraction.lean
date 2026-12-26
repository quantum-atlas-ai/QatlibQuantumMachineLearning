module

public import QatlibQuantumMachineLearning.Papers.LocalScram22.MPSBounds
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.LayeredGenerator
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Full Multi-Site Unitarily Embedded MPS Tensor Contraction (Theorem 1, Corollaries 1–2, Theorem 2)

Closes the modeling boundary of `MPSBounds.lean` unconditionally from first principles for
Garcia, Zhao, Bu, and Jaffe (*Barren plateaus from learning scramblers with local cost
functions*, `arXiv:2205.06679v3`, JHEP 01 (2023) 090):

1. **Concrete `n`-site periodic unitarily embedded MPS** (Eqs. 2.1–2.2, Appendix A):
   defines the exact `n`-qudit MPS state vector `mpsState U p₀ : (Fin n → P) → ℂ`, the
   local single-qudit cost `mpsLocalCost U p₀ m O = Re ⟨ψ | I^{⊗ m} ⊗ O ⊗ I^{⊗(n-1-m)} | ψ⟩`,
   and proves its exact identity with the cyclic trace of bond-space transfer matrices.
2. **Actual multi-site calculus derivative and Lemma 1** (Appendix A, Eqs. A.4–A.9):
   proves the exact derivative of `mpsLocalCost` at any differentiated site `k : Fin n`
   and observable site `m : Fin n` (including concrete exponential-gate slices
   `U_k(t) = U_- exp(-i (t - θ) G) U_+`), and proves full multi-site zero-mean gradient
   whenever either `U_-` or `U_+` is a unitary 1-design.
3. **Exact multi-site Weingarten `2 × 2` transfer-matrix contraction** (Appendix B,
   Appendices F–H, Eqs. B.1–B.37): integrates independent unitary 2-design measures across
   all `n` sites via product-measure Fubini (`Measure.pi`), deriving the exact `2 × 2`
   transfer matrix `T = ![![1, ξ], ![0, η]]`, its `L`-step power `T^L`, and ALL SIX
   site-position / 2-design cases (Eqs. B.19, B.23 + `Δ = n - 1` boundary, B.26, B.29,
   B.32, B.35), recovering `mpsOnSiteBothDesignVar` unconditionally.
4. **Unconditional Theorem 1, Corollaries 1–2, and MPS Theorem 2** (`c002`, `c003`, `c004`):
   establishes finite-`n` sandwich bounds, unified all-six-cases upper bounds, formal
   `Filter.Tendsto` and `Asymptotics.IsBigO` barren-plateau dichotomy, Haar-averaged
   linear-XEB `O(2^{-n})` scaling, and Chebyshev gradient concentration directly on the
   actual multi-site MPS cost derivative.
5. **Disjoint source errata witnesses** (`erratum_*`): proves the factor-of-`q` typo in
   Eq. (B.33), the failure of Theorem 1 (Eq. 2.5) for non-traceless observables when
   `D ≥ 2` (both `O = I_d` and `O_n = I_2 + r^n Z` ratio blowup), and the `Δ = n - 1`
   boundary omission in Eq. (B.23).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.LocalScram22

open MeasureTheory Filter Topology Asymptotics
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix Kronecker Matrix.Norms.L2Operator

/-! ## Section 1: Matrix chains, cyclic shift, and concrete `n`-site periodic MPS -/

section MPSCircuit

variable {I B P : Type*} [Fintype I] [DecidableEq I]
variable [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]

/-- Sequential product `M 0 * M 1 * ... * M (n - 1)` of a family of square matrices. -/
def matrixChain : ∀ {n : ℕ}, (Fin n → Matrix I I ℂ) → Matrix I I ℂ
  | 0, _ => 1
  | _ + 1, M => M 0 * matrixChain (fun i => M i.succ)

/-- Cyclic shift on `Fin n` sending `i ↦ (k + i) mod n`. -/
def cyclicShift {n : ℕ} (k : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨(k.val + i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
  invFun j :=
    ⟨(j.val + (n - k.val)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
  left_inv i := by
    ext
    have hk : k.val < n := k.isLt
    have hi : i.val < n := i.isLt
    calc
      ((k.val + i.val) % n + (n - k.val)) % n
          = (k.val + i.val + (n - k.val)) % n := by rw [Nat.mod_add_mod]
      _ = (i.val + n) % n := by congr 1; omega
      _ = i.val % n := Nat.add_mod_right i.val n
      _ = i.val := Nat.mod_eq_of_lt hi
  right_inv j := by
    ext
    have hk : k.val < n := k.isLt
    have hj : j.val < n := j.isLt
    calc
      (k.val + (j.val + (n - k.val)) % n) % n
          = (k.val + (j.val + (n - k.val))) % n := by rw [Nat.add_mod_mod]
      _ = (j.val + n) % n := by congr 1; omega
      _ = j.val % n := Nat.add_mod_right j.val n
      _ = j.val := Nat.mod_eq_of_lt hj

/-- Cyclic clockwise distance `Δ = (m - k) mod n` from site `k` to site `m` on the `n`-site ring. -/
def cyclicDist {n : ℕ} (k m : Fin n) : ℕ :=
  ((cyclicShift k).symm m).val

omit [Fintype I] [DecidableEq I] in
theorem cyclicShift_zero {n : ℕ} (k : Fin n) :
    cyclicShift k ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ = k := by
  ext
  simp [cyclicShift, Nat.mod_eq_of_lt k.isLt]

omit [Fintype I] [DecidableEq I] in
theorem cyclicDist_lt {n : ℕ} (k m : Fin n) : cyclicDist k m < n :=
  ((cyclicShift k).symm m).isLt

omit [Fintype I] [DecidableEq I] in
theorem cyclicDist_eq_zero_iff {n : ℕ} (k m : Fin n) : cyclicDist k m = 0 ↔ k = m := by
  unfold cyclicDist
  constructor
  · intro h
    have h0 : (cyclicShift k).symm m = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ :=
      Fin.ext h
    have hm := congrArg (cyclicShift k) h0
    simpa [cyclicShift_zero] using hm.symm
  · rintro rfl
    have h0 : (cyclicShift k).symm k = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ := by
      apply (cyclicShift k).injective
      simpa using (cyclicShift_zero k).symm
    exact congrArg Fin.val h0

omit [Fintype I] [DecidableEq I] in
theorem cyclicShift_cyclicDist {n : ℕ} (k m : Fin n) :
    cyclicShift k ⟨cyclicDist k m, cyclicDist_lt k m⟩ = m := by
  change cyclicShift k ((cyclicShift k).symm m) = m
  simp

/-- Appending one matrix to the end of a `matrixChain` multiplies on the right. -/
theorem matrixChain_snoc :
    ∀ {r : ℕ} (F : Fin r → Matrix I I ℂ) (A : Matrix I I ℂ),
      matrixChain (Fin.snoc (α := fun _ => Matrix I I ℂ) F A) = matrixChain F * A
  | 0, F, A => by
      simp [matrixChain, Fin.snoc]
  | r + 1, F, A => by
      change (Fin.snoc (α := fun _ => Matrix I I ℂ) F A 0) *
          matrixChain (fun i : Fin (r + 1) => Fin.snoc (α := fun _ => Matrix I I ℂ) F A i.succ) =
        (F 0 * matrixChain (fun i : Fin r => F i.succ)) * A
      have h0 : Fin.snoc (α := fun _ => Matrix I I ℂ) F A 0 = F 0 := by
        simp [Fin.snoc]
      have htail : (fun i : Fin (r + 1) => Fin.snoc (α := fun _ => Matrix I I ℂ) F A i.succ) =
          Fin.snoc (α := fun _ => Matrix I I ℂ) (fun i : Fin r => F i.succ) A := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro j
          have h : j.castSucc.succ = j.succ.castSucc := by ext; simp
          rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [h0, htail, matrixChain_snoc (fun i => F i.succ) A, Matrix.mul_assoc]

private theorem matrixChain_rotate_one {n : ℕ} (M : Fin (n + 1) → Matrix I I ℂ) :
    (matrixChain M).trace =
      (matrixChain (fun i : Fin (n + 1) =>
        M ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)).trace := by
  have hfun : (fun i : Fin (n + 1) =>
      M ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) =
      Fin.snoc (α := fun _ => Matrix I I ℂ) (fun i : Fin n => M i.succ) (M 0) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro j
      have hj : j.val + 1 < n + 1 := Nat.succ_lt_succ j.isLt
      simp [Fin.snoc, Nat.mod_eq_of_lt hj, Fin.succ]
  rw [hfun, matrixChain_snoc, matrixChain, Matrix.trace_mul_comm]

/-- Cyclic invariance of the trace of a `matrixChain` under any shift `k : Fin n`. -/
theorem trace_matrixChain_cyclicShift {n : ℕ} (M : Fin n → Matrix I I ℂ) (k : Fin n) :
    (matrixChain M).trace = (matrixChain (fun i => M (cyclicShift k i))).trace := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
      suffices h : ∀ (s : ℕ) (N : Fin (m + 1) → Matrix I I ℂ),
          (matrixChain N).trace =
            (matrixChain (fun i : Fin (m + 1) =>
              N ⟨(s + i.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)).trace by
        exact h k.val M
      intro s
      induction s with
      | zero =>
          intro N
          apply congrArg Matrix.trace
          apply congrArg matrixChain
          funext i
          apply congrArg N
          ext
          simp [Nat.mod_eq_of_lt i.isLt]
      | succ s ih =>
          intro N
          rw [matrixChain_rotate_one N, ih]
          apply congrArg Matrix.trace
          apply congrArg matrixChain
          funext i
          apply congrArg N
          ext
          calc
            ((s + i.val) % (m + 1) + 1) % (m + 1)
                = (s + i.val + 1) % (m + 1) := by rw [Nat.mod_add_mod]
            _ = (s + 1 + i.val) % (m + 1) := by congr 1; omega

/-- `matrixChain` distributes over Kronecker products. -/
theorem matrixChain_kronecker {J : Type*} [Fintype J] [DecidableEq J] :
    ∀ {n : ℕ} (A : Fin n → Matrix I I ℂ) (C : Fin n → Matrix J J ℂ),
      matrixChain (fun j => A j ⊗ₖ C j) = matrixChain A ⊗ₖ matrixChain C
  | 0, _, _ => by
      simp [matrixChain]
  | _ + 1, A, C => by
      simp only [matrixChain, matrixChain_kronecker, Matrix.mul_kronecker_mul]

/-- `matrixChain` commutes with entrywise complex conjugation `star`. -/
theorem matrixChain_map_star :
    ∀ {n : ℕ} (A : Fin n → Matrix I I ℂ),
      matrixChain (fun j => (A j).map star) = (matrixChain A).map star
  | 0, _ => by
      ext i j
      by_cases h : i = j <;> simp [matrixChain, Matrix.one_apply, h]
  | _ + 1, A => by
      simp only [matrixChain, matrixChain_map_star]
      ext i j
      simp [Matrix.mul_apply]

/-- Casting the index length of a `matrixChain` preserves the product. -/
theorem matrixChain_cast {a b : ℕ} (hab : a = b) (M : Fin b → Matrix I I ℂ) :
    matrixChain (fun i : Fin a => M (Fin.cast hab i)) = matrixChain M := by
  subst hab
  rfl

/-- Splitting a `matrixChain` of length `L₁ + L₂` into prefix times suffix. -/
theorem matrixChain_add {L₁ L₂ : ℕ} (M : Fin (L₁ + L₂) → Matrix I I ℂ) :
    matrixChain M =
      matrixChain (fun i : Fin L₁ => M (Fin.castAdd L₂ i)) *
      matrixChain (fun j : Fin L₂ => M (Fin.natAdd L₁ j)) := by
  induction L₁ with
  | zero =>
      simp only [matrixChain, Matrix.one_mul]
      have h0 : L₂ = 0 + L₂ := (Nat.zero_add L₂).symm
      rw [← matrixChain_cast h0 M]
      congr 1
      funext j
      congr 1
      ext
      simp
  | succ L₁ ih =>
      have hcast : (L₁ + L₂) + 1 = (L₁ + 1) + L₂ := by omega
      rw [← matrixChain_cast hcast M]
      change M (Fin.cast hcast 0) *
          matrixChain (fun i : Fin (L₁ + L₂) => M (Fin.cast hcast i.succ)) =
        (M (Fin.castAdd L₂ 0) * matrixChain (fun i : Fin L₁ => M (Fin.castAdd L₂ i.succ))) *
          matrixChain (fun j : Fin L₂ => M (Fin.natAdd (L₁ + 1) j))
      have h0 : Fin.cast hcast (0 : Fin (L₁ + L₂ + 1)) = Fin.castAdd L₂ (0 : Fin (L₁ + 1)) := by
        ext; simp
      rw [h0, Matrix.mul_assoc]
      congr 1
      rw [ih (fun i : Fin (L₁ + L₂) => M (Fin.cast hcast i.succ))]
      congr 1
      congr 1; funext j; congr 1; ext; simp; omega

/-- Constant `matrixChain` of length `L` equals the matrix power `A ^ L`. -/
theorem matrixChain_const (A : Matrix I I ℂ) :
    ∀ (L : ℕ), matrixChain (fun _ : Fin L => A) = A ^ L
  | 0 => by simp [matrixChain]
  | L + 1 => by simp [matrixChain, matrixChain_const A L, pow_succ']

/-- Multilinearity of `matrixChain` over finite sums at every site. -/
theorem matrixChain_finsetSum {K : Type*} [Fintype K] :
    ∀ {n : ℕ} (F : Fin n → K → Matrix I I ℂ),
      matrixChain (fun j => ∑ x : K, F j x) =
        ∑ xs : Fin n → K, matrixChain (fun j => F j (xs j))
  | 0, _ => by
      simp [matrixChain]
  | n + 1, F => by
      simp only [matrixChain, matrixChain_finsetSum (fun j : Fin n => F j.succ),
        Finset.sum_mul, Finset.mul_sum]
      let e : (Fin n → K) × K ≃ (Fin (n + 1) → K) :=
        { toFun := fun p => Fin.cons p.2 p.1
          invFun := fun xs => (fun i => xs i.succ, xs 0)
          left_inv := fun ⟨f, a⟩ => by ext <;> simp
          right_inv := fun xs => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.sum_prod_type', ← e.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨f, a⟩
      simp [e]

/-- Scalar factoring out of `matrixChain`. -/
theorem matrixChain_smul :
    ∀ {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix I I ℂ),
      matrixChain (fun j => c j • A j) = (∏ j, c j) • matrixChain A
  | 0, _, _ => by simp [matrixChain]
  | n + 1, c, A => by
      simp only [matrixChain, matrixChain_smul (fun j : Fin n => c j.succ) (fun j => A j.succ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_succ, mul_comm]

/-- The `D × D` site tensor `A_j(p)` extracted from a `Dd × Dd` site unitary `U_j`
with fixed physical input `p₀ ∈ P`: `(A_j(p))_{a,b} = star (U_j (a, p₀) (b, p))`. -/
def mpsSiteMat (U : Matrix (B × P) (B × P) ℂ) (p₀ p : P) : Matrix B B ℂ :=
  Matrix.of fun a b => star (U (a, p₀) (b, p))

/-- The concrete `n`-qudit periodic unitarily embedded MPS state vector
`|ψ(U_1, ..., U_n)⟩ ∈ (ℂ^d)^{⊗ n}` (Eq. 2.1):
`ψ(x) = Tr_B(A_1(x_1) A_2(x_2) ⋯ A_n(x_n))`. -/
def mpsState {n : ℕ} (U : Fin n → Matrix.unitaryGroup (B × P) ℂ) (p₀ : P) :
    (Fin n → P) → ℂ :=
  fun x => (matrixChain (fun j => mpsSiteMat (U j : Matrix (B × P) (B × P) ℂ) p₀ (x j))).trace

/-- The local `n`-qudit operator `I_d^{⊗ m} ⊗ O ⊗ I_d^{⊗ (n - 1 - m)}` acting by `O` on site `m`
and by the identity on all other sites (Eq. 2.2). -/
def localObsAtSite {n : ℕ} (m : Fin n) (O : Matrix P P ℂ) :
    Matrix (Fin n → P) (Fin n → P) ℂ :=
  Matrix.of fun x y => if ∀ j : Fin n, j ≠ m → x j = y j then O (x m) (y m) else 0

omit [Fintype P] in
/-- `localObsAtSite m O` is Hermitian whenever `O` is Hermitian. -/
theorem localObsAtSite_isHermitian {n : ℕ} (m : Fin n) {O : Matrix P P ℂ} (hO : O.IsHermitian) :
    (localObsAtSite m O).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, localObsAtSite, Matrix.of_apply]
  have heq : (∀ j : Fin n, j ≠ m → y j = x j) ↔ (∀ j : Fin n, j ≠ m → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j : Fin n, j ≠ m → x j = y j
  · have hy : ∀ j : Fin n, j ≠ m → y j = x j := heq.mpr h
    rw [ite_eq_left_iff.mpr (fun hn => absurd hy hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    have hEntry := congrFun (congrFun hO.eq (x m)) (y m)
    simpa [Matrix.conjTranspose_apply] using hEntry
  · have hy : ¬ ∀ j : Fin n, j ≠ m → y j = x j := fun h' => h (heq.mp h')
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hy), ite_eq_right_iff.mpr (fun hp => absurd hp h),
      star_zero]

/-- The local MPS cost function `C = Re ⟨ψ(U) | I ⊗ O_m ⊗ I | ψ(U)⟩` (Eqs. 2.2, A.1). -/
noncomputable def mpsLocalCost {n : ℕ} (U : Fin n → Matrix.unitaryGroup (B × P) ℂ)
    (p₀ : P) (m : Fin n) (O : Matrix P P ℂ) : ℝ :=
  (pureDensity (mpsState U p₀) * localObsAtSite m O).trace.re

/-- The single-site `D² × D²` virtual transfer matrix `𝒯(U, O)` on `B × B` (Eq. A.2):
`𝒯(U, O)_{(a₁,a₂),(b₁,b₂)} = ∑_{p,q} U_{(a₁,p₀),(b₁,p)} O_{p,q} star(U_{(a₂,p₀),(b₂,q)})`. -/
def mpsTransfer (U : Matrix (B × P) (B × P) ℂ) (p₀ : P) (O : Matrix P P ℂ) :
    Matrix (B × B) (B × B) ℂ :=
  Matrix.of fun a b =>
    ∑ p : P, ∑ q : P, U (a.1, p₀) (b.1, p) * O p q * star (U (a.2, p₀) (b.2, q))

omit [Fintype B] [DecidableEq B] [DecidableEq P] in
private theorem mpsTransfer_eq_sum_kronecker (U : Matrix (B × P) (B × P) ℂ)
    (p₀ : P) (O : Matrix P P ℂ) :
    mpsTransfer U p₀ O =
      ∑ pq : P × P, O pq.1 pq.2 •
        ((mpsSiteMat U p₀ pq.1).map star ⊗ₖ mpsSiteMat U p₀ pq.2) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [mpsTransfer, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.map_apply, mpsSiteMat, star_star, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

omit [Fintype P] in
private theorem prod_localObs_entry {n : ℕ} (m : Fin n) (O : Matrix P P ℂ) (x y : Fin n → P) :
    (∏ j : Fin n, (if j = m then O else (1 : Matrix P P ℂ)) (x j) (y j)) =
      localObsAtSite m O x y := by
  rw [localObsAtSite, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_eq_single m]
    · simp
    · intro j _ hjm
      simp [hjm, Matrix.one_apply, h j hjm]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  · push Not at h
    obtain ⟨j₀, hj₀m, hj₀ne⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [hj₀m, hj₀ne]

/-- Exact complex-valued identity: the full `d^n`-dimensional MPS expectation value
`Tr(|ψ⟩⟨ψ| (I ⊗ O_m ⊗ I))` equals the cyclic trace of the sequential `D² × D²` site
transfer matrices `Tr(∏_j 𝒯(U_j, O_j))` (Eq. A.2). -/
theorem mpsLocalCost_complex_eq_trace_transferChain {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (B × P) ℂ) (p₀ : P) (m : Fin n) (O : Matrix P P ℂ) :
    (pureDensity (mpsState U p₀) * localObsAtSite m O).trace =
      (matrixChain (fun j : Fin n =>
        mpsTransfer (U j : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1))).trace := by
  simp_rw [mpsTransfer_eq_sum_kronecker]
  rw [matrixChain_finsetSum, Matrix.trace_sum]
  let e : ((Fin n → P) × (Fin n → P)) ≃ (Fin n → P × P) :=
    { toFun := fun xy j => (xy.1 j, xy.2 j)
      invFun := fun z => (fun j => (z j).1, fun j => (z j).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hterm (x y : Fin n → P) :
      (matrixChain (fun j : Fin n =>
        (if j = m then O else (1 : Matrix P P ℂ)) (x j) (y j) •
          ((mpsSiteMat (U j : Matrix (B × P) (B × P) ℂ) p₀ (x j)).map star ⊗ₖ
            mpsSiteMat (U j : Matrix (B × P) (B × P) ℂ) p₀ (y j)))).trace =
      star (mpsState U p₀ x) * localObsAtSite m O x y * mpsState U p₀ y := by
    rw [matrixChain_smul, Matrix.trace_smul, smul_eq_mul, prod_localObs_entry,
      matrixChain_kronecker, Matrix.trace_kronecker, matrixChain_map_star]
    have htr_star : ((matrixChain (fun j => mpsSiteMat (U j : Matrix (B × P) (B × P) ℂ) p₀
        (x j))).map star).trace = star (mpsState U p₀ x) := by
      simp [mpsState, Matrix.trace, Matrix.diag_apply]
    rw [htr_star]
    change localObsAtSite m O x y * (star (mpsState U p₀ x) * mpsState U p₀ y) = _
    ring
  simp_rw [e, Equiv.coe_fn_mk, hterm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensity,
    Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Exact equivalence between the full `n`-site MPS local expectation value `mpsLocalCost`
and the sequential bond-space transfer-matrix trace (Eqs. 2.2, A.1–A.2). -/
theorem mpsLocalCost_eq_trace_transferChain {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (B × P) ℂ) (p₀ : P) (m : Fin n) (O : Matrix P P ℂ) :
    mpsLocalCost U p₀ m O =
      (matrixChain (fun j : Fin n =>
        mpsTransfer (U j : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1))).trace.re := by
  unfold mpsLocalCost
  rw [mpsLocalCost_complex_eq_trace_transferChain]

/-- When `O` is Hermitian, the complex transfer-chain trace is real and equals `mpsLocalCost`. -/
theorem mpsLocalCost_complex_eq_ofReal {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (B × P) ℂ) (p₀ : P) (m : Fin n)
    {O : Matrix P P ℂ} (hO : O.IsHermitian) :
    (matrixChain (fun j : Fin n =>
      mpsTransfer (U j : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1))).trace =
      ((mpsLocalCost U p₀ m O : ℝ) : ℂ) := by
  rw [← mpsLocalCost_complex_eq_trace_transferChain]
  have hρ : (pureDensity (mpsState U p₀)).IsHermitian := by
    ext x y
    simp [pureDensity, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hLO : (localObsAtSite m O).IsHermitian := localObsAtSite_isHermitian m hO
  have hstar : star (pureDensity (mpsState U p₀) * localObsAtSite m O).trace =
      (pureDensity (mpsState U p₀) * localObsAtSite m O).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hLO.eq,
      Matrix.trace_mul_comm]
  rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
  exact hstar.symm

end MPSCircuit

/-! ## Section 2: Exact multi-site calculus derivative and exponential-gate slice (Eqs. A.4–A.6) -/

section MultiSiteDeriv

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]

/-- Differentiated single-site transfer matrix `∂_θ 𝒯(U_- U_+(θ), O)` (Eqs. A.4–A.5). -/
def mpsDerivTransfer (Uminus Uplus : Matrix.unitaryGroup (B × P) ℂ)
    (G : Matrix (B × P) (B × P) ℂ) (p₀ : P) (O : Matrix P P ℂ) :
    Matrix (B × B) (B × B) ℂ :=
  Matrix.of fun a b =>
    ∑ p : P, ∑ q : P, O p q *
      ((-Complex.I) *
          ((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p) *
          star (((Uminus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q)) +
        Complex.I *
          (((Uminus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p)) *
          star (((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q)))

/-- Concrete exponential-gate parameter slice `t ↦ exp(-i (t - θ) G) * U_+` (Eq. 2.1). -/
noncomputable def mpsExpSlice (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian)
    (θ : ℝ) (Uplus : Matrix.unitaryGroup (B × P) ℂ) (t : ℝ) :
    Matrix.unitaryGroup (B × P) ℂ :=
  generatorExponential G hG (t - θ) * Uplus

theorem mpsExpSlice_at_self (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian)
    (θ : ℝ) (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
    mpsExpSlice G hG θ Uplus θ = Uplus := by
  apply Subtype.ext
  change (NormedSpace.exp ((θ - θ) • ((-Complex.I) • G))) * (Uplus : Matrix (B × P) (B × P) ℂ) =
    (Uplus : Matrix (B × P) (B × P) ℂ)
  rw [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

theorem mpsExpSlice_hasDerivAt (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian)
    (θ : ℝ) (Uplus : Matrix.unitaryGroup (B × P) ℂ) (i j : B × P) :
    HasDerivAt (fun t => (mpsExpSlice G hG θ Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ := by
  have h0 := single_layer_circuit_hasDerivAt G hG 1 Uplus 0 i j
  dsimp only at h0
  have hval :
      (((-Complex.I) • (((1 : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ) * G *
        ((1 : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ).conjTranspose)) *
        (singleLayerCircuit G hG 1 Uplus 0 : Matrix (B × P) (B × P) ℂ)) i j =
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) := by
    have h1 : (singleLayerCircuit G hG 1 Uplus 0 : Matrix (B × P) (B × P) ℂ) =
        (Uplus : Matrix (B × P) (B × P) ℂ) := by
      change (1 : Matrix (B × P) (B × P) ℂ) * NormedSpace.exp ((0 : ℝ) • ((-Complex.I) • G)) *
        (Uplus : Matrix (B × P) (B × P) ℂ) = _
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.one_mul]
    rw [h1]
    simp
  rw [hval] at h0
  have h0' :
      HasDerivAt (fun s => ((generatorExponential G hG s * Uplus : Matrix.unitaryGroup (B × P) ℂ) :
        Matrix (B × P) (B × P) ℂ) i j)
        (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) 0 := by
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [singleLayerCircuit]
  have hsub : HasDerivAt (fun t : ℝ => t - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have h0'' :
      HasDerivAt (fun s => ((generatorExponential G hG s * Uplus : Matrix.unitaryGroup (B × P) ℂ) :
        Matrix (B × P) (B × P) ℂ) i j)
        (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) (θ - θ) := by
    simpa [sub_self] using h0'
  have hcomp := HasDerivAt.scomp (h := fun t : ℝ => t - θ) θ h0'' hsub
  simpa [Function.comp_def, mpsExpSlice, one_smul] using hcomp

private theorem mpsTransfer_hasDerivAt (Uminus : Matrix.unitaryGroup (B × P) ℂ)
    (Uplus : ℝ → Matrix.unitaryGroup (B × P) ℂ) (G : Matrix (B × P) (B × P) ℂ)
    (p₀ : P) (O : Matrix P P ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) i j) θ)
    (a b : B × B) :
    HasDerivAt
      (fun t => mpsTransfer ((Uminus * Uplus t : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ)
        p₀ O a b)
      (mpsDerivTransfer Uminus (Uplus θ) G p₀ O a b) θ := by
  let V (t : ℝ) : Matrix (B × P) (B × P) ℂ :=
    (Uminus : Matrix (B × P) (B × P) ℂ) * (Uplus t : Matrix (B × P) (B × P) ℂ)
  let dV : Matrix (B × P) (B × P) ℂ :=
    (-Complex.I) • ((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus θ : Matrix (B × P) (B × P) ℂ))
  have hV (i j : B × P) : HasDerivAt (fun t => V t i j) (dV i j) θ := by
    have hmul : dV i j =
        ∑ z : B × P, (Uminus : Matrix (B × P) (B × P) ℂ) i z *
          (((-Complex.I) • G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) z j) := by
      have hm : dV = (Uminus : Matrix (B × P) (B × P) ℂ) * ((-Complex.I) • G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) := by
        dsimp only [dV]
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [hm, Matrix.mul_apply]
    rw [hmul]
    change HasDerivAt (fun t => ∑ z : B × P, (Uminus : Matrix (B × P) (B × P) ℂ) i z * (Uplus t : Matrix (B × P) (B × P) ℂ) z j) _ θ
    exact HasDerivAt.fun_sum fun z _ => (hU z j).const_mul _
  have hVstar (i j : B × P) :
      HasDerivAt (fun t => star (V t i j))
        (Complex.I * star (((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) i j)) θ := by
    have h1 : HasDerivAt (fun t => star (V t i j)) (star (dV i j)) θ := by
      simpa [Function.comp_def, Complex.conjCLE_apply, Complex.star_def] using
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hV i j)
    have hstar_dV : star (dV i j) =
        Complex.I * star (((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) i j) := by
      change star (((-Complex.I) • ((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus θ : Matrix (B × P) (B × P) ℂ))) i j) = _
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul', star_neg, Complex.star_def,
        Complex.conj_I, neg_neg]
    rw [hstar_dV] at h1
    exact h1
  change HasDerivAt
    (fun t => ∑ p : P, ∑ q : P, V t (a.1, p₀) (b.1, p) * O p q * star (V t (a.2, p₀) (b.2, q))) _ θ
  unfold mpsDerivTransfer
  simp only [Matrix.of_apply]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
  have hprod := ((hV (a.1, p₀) (b.1, p)).mul_const (O p q)).mul (hVstar (a.2, p₀) (b.2, q))
  have heq :
      dV (a.1, p₀) (b.1, p) * O p q * star (V θ (a.2, p₀) (b.2, q)) +
        V θ (a.1, p₀) (b.1, p) * O p q *
          (Complex.I * star (((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q))) =
      O p q *
        ((-Complex.I) * ((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p) *
            star (((Uminus : Matrix (B × P) (B × P) ℂ) * (Uplus θ : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q)) +
          Complex.I * (((Uminus : Matrix (B × P) (B × P) ℂ) * (Uplus θ : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p)) *
            star (((Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q))) := by
    dsimp only [dV, V]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← heq]
  exact hprod

/-- Exact complex-valued calculus derivative of the full `n`-site MPS local cost at ANY
differentiated site `k : Fin n` and ANY observable site `m : Fin n` (Eqs. A.4–A.6). -/
theorem mpsLocalCost_deriv_complex_eq {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (B × P) ℂ) (k m : Fin n) (p₀ : P)
    {O : Matrix P P ℂ} (hO : O.IsHermitian)
    (G : Matrix (B × P) (B × P) ℂ)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ) (Uplus : ℝ → Matrix.unitaryGroup (B × P) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    ((deriv (fun t => mpsLocalCost (Function.update U k (Uminus * Uplus t)) p₀ m O) θ : ℝ) : ℂ) =
      (matrixChain (fun r : Fin n =>
        if r.val = 0 then
          mpsDerivTransfer Uminus (Uplus θ) G p₀ (if k = m then O else 1)
        else
          mpsTransfer (U (cyclicShift k r) : Matrix (B × P) (B × P) ℂ) p₀
            (if cyclicShift k r = m then O else 1))).trace := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n' =>
      let rest : Matrix (B × B) (B × B) ℂ :=
        matrixChain (fun j : Fin n' =>
          mpsTransfer (U (cyclicShift k j.succ) : Matrix (B × P) (B × P) ℂ) p₀
            (if cyclicShift k j.succ = m then O else 1))
      let O_k : Matrix P P ℂ := if k = m then O else 1
      have htrace_eq (t : ℝ) :
          ((mpsLocalCost (Function.update U k (Uminus * Uplus t)) p₀ m O : ℝ) : ℂ) =
            (mpsTransfer ((Uminus * Uplus t : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ) p₀ O_k *
              rest).trace := by
        rw [← mpsLocalCost_complex_eq_ofReal _ p₀ m hO, trace_matrixChain_cyclicShift _ k]
        simp only [matrixChain]
        congr 1
        congr 1
        · have h0 : cyclicShift k 0 = k := cyclicShift_zero k
          rw [h0, Function.update_self]
        · congr 1
          funext j
          have hne : cyclicShift k j.succ ≠ k := by
            intro h
            have h0 : j.succ = 0 := (cyclicShift k).injective (h.trans (cyclicShift_zero k).symm)
            exact Fin.succ_ne_zero j h0
          rw [Function.update_of_ne hne]
      have hderivC :
          HasDerivAt
            (fun t => (mpsTransfer ((Uminus * Uplus t : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ)
              p₀ O_k * rest).trace)
            ((mpsDerivTransfer Uminus (Uplus θ) G p₀ O_k * rest).trace) θ := by
        change HasDerivAt
          (fun t => ∑ a : B × B, ∑ b : B × B,
            mpsTransfer ((Uminus * Uplus t : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ) p₀ O_k a b *
              rest b a) _ θ
        exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
          (mpsTransfer_hasDerivAt Uminus Uplus G p₀ O_k θ hU a b).mul_const (rest b a)
      have hderivReal :
          HasDerivAt (fun t => mpsLocalCost (Function.update U k (Uminus * Uplus t)) p₀ m O)
            ((mpsDerivTransfer Uminus (Uplus θ) G p₀ O_k * rest).trace.re) θ := by
        have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hderivC
        simp only [Function.comp_def] at hcomp
        have hfun : (fun t => Complex.reCLM ((mpsTransfer
            ((Uminus * Uplus t : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ) p₀ O_k * rest).trace)) =
            fun t => mpsLocalCost (Function.update U k (Uminus * Uplus t)) p₀ m O := by
          funext t
          rw [← htrace_eq t]
          simp
        rw [hfun] at hcomp
        exact hcomp
      have himZero : ((mpsDerivTransfer Uminus (Uplus θ) G p₀ O_k * rest).trace).im = 0 := by
        have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hderivC
        simp only [Function.comp_def] at hcomp
        have hfun : (fun t => Complex.imCLM ((mpsTransfer
            ((Uminus * Uplus t : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ) p₀ O_k * rest).trace)) =
            fun _ => (0 : ℝ) := by
          funext t
          rw [← htrace_eq t]
          simp
        rw [hfun] at hcomp
        exact hcomp.unique (hasDerivAt_const θ (0 : ℝ))
      rw [hderivReal.deriv]
      have hreal : (((mpsDerivTransfer Uminus (Uplus θ) G p₀ O_k * rest).trace.re : ℝ) : ℂ) =
          (mpsDerivTransfer Uminus (Uplus θ) G p₀ O_k * rest).trace := by
        apply Complex.ext
        · simp
        · simp [himZero]
      rw [hreal]
      simp only [matrixChain, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, O_k, rest]

/-- Exact real-valued calculus derivative of the full `n`-site MPS local cost. -/
theorem mpsLocalCost_deriv_eq {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (B × P) ℂ) (k m : Fin n) (p₀ : P)
    {O : Matrix P P ℂ} (hO : O.IsHermitian)
    (G : Matrix (B × P) (B × P) ℂ)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ) (Uplus : ℝ → Matrix.unitaryGroup (B × P) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    deriv (fun t => mpsLocalCost (Function.update U k (Uminus * Uplus t)) p₀ m O) θ =
      (matrixChain (fun r : Fin n =>
        if r.val = 0 then
          mpsDerivTransfer Uminus (Uplus θ) G p₀ (if k = m then O else 1)
        else
          mpsTransfer (U (cyclicShift k r) : Matrix (B × P) (B × P) ℂ) p₀
            (if cyclicShift k r = m then O else 1))).trace.re := by
  have h := congrArg Complex.re (mpsLocalCost_deriv_complex_eq U k m p₀ hO G Uminus Uplus θ hU)
  simpa using h

/-- Exact 2-copy transfer-chain identity for the squared derivative `(∂_θ C)²` (Eq. B.13). -/
theorem mpsLocalCost_deriv_sq_complex_eq {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (B × P) ℂ) (k m : Fin n) (p₀ : P)
    {O : Matrix P P ℂ} (hO : O.IsHermitian)
    (G : Matrix (B × P) (B × P) ℂ)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ) (Uplus : ℝ → Matrix.unitaryGroup (B × P) ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    (((deriv (fun t => mpsLocalCost (Function.update U k (Uminus * Uplus t)) p₀ m O) θ) ^ 2 : ℝ) : ℂ) =
      (matrixChain (fun r : Fin n =>
        if r.val = 0 then
          let Dk := mpsDerivTransfer Uminus (Uplus θ) G p₀ (if k = m then O else 1)
          Dk ⊗ₖ Dk
        else
          let Tr := mpsTransfer (U (cyclicShift k r) : Matrix (B × P) (B × P) ℂ) p₀
            (if cyclicShift k r = m then O else 1)
          Tr ⊗ₖ Tr)).trace := by
  have h1 := mpsLocalCost_deriv_complex_eq U k m p₀ hO G Uminus Uplus θ hU
  push_cast
  rw [pow_two, h1, ← Matrix.trace_kronecker, ← matrixChain_kronecker]
  congr 1
  congr 1
  funext r
  by_cases hr : r.val = 0 <;> simp [hr]

end MultiSiteDeriv

/-! ## Section 3: Multi-site product measure and matrix-chain Fubini theorem -/

section ProductMeasureFubini

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]

/-- Full multi-site MPS random-unitary configuration space: independent `(U_-, U_+)` at the
differentiated site together with independent site unitaries `U_sites : Fin n → U(Dd)`. -/
abbrev MPSConfig (B P : Type*) [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] (n : ℕ) :=
  (Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ) ×
    (Fin n → Matrix.unitaryGroup (B × P) ℂ)

/-- Independent multi-site product probability measure `(μ_- × μ_+) × ∏_{j=0}^{n-1} μ_j`. -/
noncomputable def mpsProductMeasure {n : ℕ}
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ)) :
    Measure (MPSConfig B P n) :=
  (μMinus.prod μPlus).prod (Measure.pi μSites)

/-- Fully Haar-random multi-site product measure where `U_-`, `U_+`, and all `n` site
unitaries are drawn independently from `normalizedUnitaryHaar`. -/
noncomputable def mpsHaarMeasure (n : ℕ)
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)] :
    Measure (MPSConfig B P n) :=
  mpsProductMeasure normalizedUnitaryHaar normalizedUnitaryHaar (fun _ => normalizedUnitaryHaar)

/-- The actual multi-site MPS cost derivative as a random variable on `MPSConfig B P n`. -/
noncomputable def mpsCostDeriv {n : ℕ} (k m : Fin n) (p₀ : P) (O : Matrix P P ℂ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (θ : ℝ) (ω : MPSConfig B P n) : ℝ :=
  deriv (fun t => mpsLocalCost (Function.update ω.2 k (ω.1.1 * Ucurve ω.1.2 t)) p₀ m O) θ

/-- Canonical Borel measurable space on `Matrix.unitaryGroup N ℂ`. -/
@[instance_reducible] noncomputable def unitaryBorelSpace (N : Type*) [Fintype N] [DecidableEq N] :
    MeasurableSpace (Matrix.unitaryGroup N ℂ) :=
  borel (Matrix.unitaryGroup N ℂ)

/-- Entrywise Fubini factorization for a `matrixChain` over an independent product measure
`Measure.pi μ`. -/
theorem integral_matrixChain_pi {I : Type*} [Fintype I] [DecidableEq I]
    {X : Type*} [MeasurableSpace X] :
    ∀ {r : ℕ} (μ : Fin r → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
      (A : Fin r → X → Matrix I I ℂ)
      (_hInt : ∀ (i : Fin r) (a b : I), Integrable (fun x => A i x a b) (μ i))
      (a b : I),
      Integrable (fun ω : Fin r → X => (matrixChain (fun i => A i (ω i))) a b) (Measure.pi μ) ∧
      (∫ ω : Fin r → X, (matrixChain (fun i => A i (ω i))) a b ∂(Measure.pi μ)) =
        (matrixChain (fun i => Matrix.of fun x y => ∫ u, A i u x y ∂(μ i))) a b
  | 0, μ, _, _, _, a, b => by
      refine ⟨integrable_const _, ?_⟩
      simp [matrixChain]
  | r + 1, μ, _, A, hInt, a, b => by
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      have htail (c : I) :=
        integral_matrixChain_pi (fun i : Fin r => μ i.succ) (fun i => A i.succ)
          (fun i x y => hInt i.succ x y) c b
      have hprodInt (c : I) :
          Integrable (fun p : X × (Fin r → X) =>
            A 0 p.1 a c * (matrixChain (fun i : Fin r => A i.succ (p.2 i))) c b)
            ((μ 0).prod (Measure.pi fun i => μ i.succ)) :=
        (hInt 0 a c).mul_prod (htail c).1
      have hsumInt :
          Integrable (fun p : X × (Fin r → X) =>
            ∑ c : I, A 0 p.1 a c * (matrixChain (fun i : Fin r => A i.succ (p.2 i))) c b)
            ((μ 0).prod (Measure.pi fun i => μ i.succ)) :=
        integrable_finsetSum _ fun c _ => hprodInt c
      have hcomp :
          (fun p : X × (Fin r → X) =>
            (matrixChain (fun i : Fin (r + 1) =>
              A i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0).symm p i))) a b) =
          fun p : X × (Fin r → X) =>
            ∑ c : I, A 0 p.1 a c * (matrixChain (fun i : Fin r => A i.succ (p.2 i))) c b := by
        funext ⟨x₀, xs⟩
        simp [matrixChain, Matrix.mul_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hintPi :
          Integrable (fun ω : Fin (r + 1) → X => (matrixChain (fun i => A i (ω i))) a b)
            (Measure.pi μ) := by
        rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
        change Integrable (fun p => (matrixChain (fun i =>
          A i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0).symm p i))) a b) _
        rw [hcomp]
        exact hsumInt
      refine ⟨hintPi, ?_⟩
      rw [← hmp.integral_comp']
      change (∫ p, (matrixChain (fun i =>
        A i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0).symm p i))) a b
        ∂((μ 0).prod (Measure.pi fun i => μ i.succ))) = _
      rw [hcomp, integral_finsetSum _ fun c _ => hprodInt c]
      simp only [matrixChain, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_prod_mul (f := fun x => A 0 x a c)
        (g := fun xs : Fin r → X => (matrixChain (fun i : Fin r => A i.succ (xs i))) c b),
        (htail c).2]

/-- General trace-of-matrix-chain Fubini theorem on the full multi-site MPS product space
`((X × X) × (Fin n → X), (μMinus × μPlus) × Measure.pi μSites)` for arbitrary `k : Fin n`. -/
theorem integral_trace_matrixChain_mps {n : ℕ} {I X : Type*}
    [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (μMinus μPlus : Measure X) [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (μSites : Fin n → Measure X) [∀ j, IsProbabilityMeasure (μSites j)]
    (k : Fin n)
    (A₀ : X → X → Matrix I I ℂ)
    (hA₀ : ∀ a b, Integrable (fun p : X × X => A₀ p.1 p.2 a b) (μMinus.prod μPlus))
    (M : Fin n → X → Matrix I I ℂ)
    (hM : ∀ (j : Fin n) (a b : I), Integrable (fun x => M j x a b) (μSites j)) :
    Integrable (fun ω : (X × X) × (Fin n → X) =>
      (matrixChain (fun r : Fin n =>
        if r.val = 0 then A₀ ω.1.1 ω.1.2
        else M (cyclicShift k r) (ω.2 (cyclicShift k r)))).trace)
      ((μMinus.prod μPlus).prod (Measure.pi μSites)) ∧
    (∫ ω : (X × X) × (Fin n → X),
      (matrixChain (fun r : Fin n =>
        if r.val = 0 then A₀ ω.1.1 ω.1.2
        else M (cyclicShift k r) (ω.2 (cyclicShift k r)))).trace
      ∂((μMinus.prod μPlus).prod (Measure.pi μSites))) =
    (matrixChain (fun r : Fin n =>
      if r.val = 0 then Matrix.of fun a b => ∫ p, A₀ p.1 p.2 a b ∂(μMinus.prod μPlus)
      else Matrix.of fun a b => ∫ x, M (cyclicShift k r) x a b ∂(μSites (cyclicShift k r)))).trace := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n' =>
      let tail (xs : Fin (n' + 1) → X) : Matrix I I ℂ :=
        matrixChain (fun j : Fin n' => M (cyclicShift k j.succ) (xs (cyclicShift k j.succ)))
      let tailAvg : Matrix I I ℂ :=
        matrixChain (fun j : Fin n' =>
          Matrix.of fun a b => ∫ x, M (cyclicShift k j.succ) x a b ∂(μSites (cyclicShift k j.succ)))
      have htail_pi (a b : I) :
          Integrable (fun xs : Fin (n' + 1) → X => tail xs a b) (Measure.pi μSites) ∧
          (∫ xs : Fin (n' + 1) → X, tail xs a b ∂(Measure.pi μSites)) = tailAvg a b := by
        let eShift := MeasurableEquiv.piCongrLeft (fun _ : Fin (n' + 1) => X) (cyclicShift k)
        have hmpShift : MeasurePreserving eShift
            (Measure.pi fun r => μSites (cyclicShift k r)) (Measure.pi μSites) :=
          measurePreserving_piCongrLeft (μ := μSites) (cyclicShift k)
        let fShift (η : Fin (n' + 1) → X) : ℂ :=
          (matrixChain (fun j : Fin n' => M (cyclicShift k j.succ) (η j.succ))) a b
        have heq_shift (η : Fin (n' + 1) → X) : tail (eShift η) a b = fShift η := by
          dsimp only [tail, fShift, eShift]
          congr 1
          funext j
          have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin (n' + 1) => X)
              (cyclicShift k) η) (cyclicShift k j.succ) = η j.succ := by
            simp [MeasurableEquiv.coe_piCongrLeft]
          rw [h1]
        have hmp0 := (measurePreserving_piFinSuccAbove
          (fun r : Fin (n' + 1) => μSites (cyclicShift k r)) 0).symm
        have htail_inner :=
          integral_matrixChain_pi (fun j : Fin n' => μSites (cyclicShift k j.succ))
            (fun j => M (cyclicShift k j.succ))
            (fun j x y => hM (cyclicShift k j.succ) x y) a b
        have hprodInt :
            Integrable (fun p : X × (Fin n' → X) =>
              (1 : ℂ) * (matrixChain (fun j : Fin n' => M (cyclicShift k j.succ) (p.2 j))) a b)
              ((μSites (cyclicShift k 0)).prod (Measure.pi fun j => μSites (cyclicShift k j.succ))) :=
          (integrable_const (1 : ℂ)).mul_prod htail_inner.1
        have hcomp0 :
            (fun p : X × (Fin n' → X) =>
              fShift ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => X) 0).symm p)) =
            fun p => (1 : ℂ) * (matrixChain (fun j : Fin n' => M (cyclicShift k j.succ) (p.2 j))) a b := by
          funext ⟨x₀, ys⟩
          simp [fShift]
        have hfShiftInt : Integrable fShift (Measure.pi fun r => μSites (cyclicShift k r)) := by
          rw [← hmp0.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
          change Integrable (fun p => fShift ((MeasurableEquiv.piFinSuccAbove _ 0).symm p)) _
          rw [hcomp0]
          exact hprodInt
        have hfShiftEq : (∫ η, fShift η ∂(Measure.pi fun r => μSites (cyclicShift k r))) =
            tailAvg a b := by
          rw [← hmp0.integral_comp']
          change (∫ p, fShift ((MeasurableEquiv.piFinSuccAbove _ 0).symm p) ∂_) = _
          rw [hcomp0, integral_prod_mul (f := fun _ : X => (1 : ℂ))
            (g := fun ys : Fin n' → X =>
              (matrixChain (fun j : Fin n' => M (cyclicShift k j.succ) (ys j))) a b),
            integral_const, probReal_univ, one_smul, one_mul]
          exact htail_inner.2
        have htailInt : Integrable (fun xs => tail xs a b) (Measure.pi μSites) := by
          rw [← hmpShift.integrable_comp_emb eShift.measurableEmbedding]
          have hfun : (fun η => tail (eShift η) a b) = fShift := funext heq_shift
          simpa only [Function.comp_def, hfun] using hfShiftInt
        refine ⟨htailInt, ?_⟩
        rw [← hmpShift.integral_comp']
        have hfun : (fun η => tail (eShift η) a b) = fShift := funext heq_shift
        rw [hfun]
        exact hfShiftEq
      have hexpand (ω : (X × X) × (Fin (n' + 1) → X)) :
          (matrixChain (fun r : Fin (n' + 1) =>
            if r.val = 0 then A₀ ω.1.1 ω.1.2
            else M (cyclicShift k r) (ω.2 (cyclicShift k r)))).trace =
          ∑ a : I, ∑ b : I, A₀ ω.1.1 ω.1.2 a b * tail ω.2 b a := by
        simp only [matrixChain, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
          Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tail]
      simp_rw [hexpand]
      have htermInt (a b : I) :
          Integrable (fun ω : (X × X) × (Fin (n' + 1) → X) => A₀ ω.1.1 ω.1.2 a b * tail ω.2 b a)
            ((μMinus.prod μPlus).prod (Measure.pi μSites)) :=
        (hA₀ a b).mul_prod (htail_pi b a).1
      refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => htermInt a b, ?_⟩
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => htermInt a b]
      simp only [matrixChain, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => htermInt a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_prod_mul (f := fun p : X × X => A₀ p.1 p.2 a b)
        (g := fun xs : Fin (n' + 1) → X => tail xs b a), (htail_pi b a).2]

end ProductMeasureFubini

/-! ## Section 4: Full multi-site Lemma 1 (zero mean gradient, Eqs. A.6–A.9) -/

section FullLemma1

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
variable [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]

local instance : CompactSpace (Matrix.unitaryGroup (B × P) ℂ) :=
  isCompact_iff_compactSpace.mp complex_unitary_isCompact

omit [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)] in
private theorem continuous_unitary_entry (i j : B × P) :
    Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ => (U : Matrix (B × P) (B × P) ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem integrable_of_continuous_unitary [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μ : Measure (Matrix.unitaryGroup (B × P) ℂ)} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.unitaryGroup (B × P) ℂ → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_mpsTransfer_entry [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μ : Measure (Matrix.unitaryGroup (B × P) ℂ)} [IsProbabilityMeasure μ]
    (p₀ : P) (O : Matrix P P ℂ) (a b : B × B) :
    Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ O a b) μ := by
  refine integrable_of_continuous_unitary ?_
  unfold mpsTransfer
  simp only [Matrix.of_apply]
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  exact (((continuous_unitary_entry (a.1, p₀) (b.1, p)).mul continuous_const).mul
    (continuous_unitary_entry (a.2, p₀) (b.2, q)).star)

private theorem integrable_mpsDerivTransfer_entry [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ)}
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (G : Matrix (B × P) (B × P) ℂ) (p₀ : P) (O : Matrix P P ℂ) (a b : B × B) :
    Integrable (fun p : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      mpsDerivTransfer p.1 p.2 G p₀ O a b) (μMinus.prod μPlus) := by
  have hcont : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      mpsDerivTransfer pr.1 pr.2 G p₀ O a b) := by
    have hM1 (i j : B × P) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
        ((pr.1 : Matrix (B × P) (B × P) ℂ) * (pr.2 : Matrix (B × P) (B × P) ℂ)) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun z _ =>
        ((continuous_unitary_entry i z).comp continuous_fst).mul
          ((continuous_unitary_entry z j).comp continuous_snd)
    have hMG (i j : B × P) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
        ((pr.1 : Matrix (B × P) (B × P) ℂ) * G * (pr.2 : Matrix (B × P) (B × P) ℂ)) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun z _ =>
        (continuous_finsetSum _ fun w _ =>
          ((continuous_unitary_entry i w).comp continuous_fst).mul continuous_const).mul
          ((continuous_unitary_entry z j).comp continuous_snd)
    unfold mpsDerivTransfer
    simp only [Matrix.of_apply]
    refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
    exact continuous_const.mul
      (((continuous_const.mul (hMG (a.1, p₀) (b.1, p))).mul (hM1 (a.2, p₀) (b.2, q)).star).add
        ((continuous_const.mul (hM1 (a.1, p₀) (b.1, p))).mul (hMG (a.2, p₀) (b.2, q)).star))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Left 1-design vanishing of the differentiated site transfer matrix (Eq. A.7). -/
theorem integral_mpsDerivTransfer_left_zero
    (μMinus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μMinus)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian)
    (p₀ : P) (O : Matrix P P ℂ) (a b : B × B) :
    (∫ Uminus, mpsDerivTransfer Uminus Uplus G p₀ O a b ∂μMinus) = 0 := by
  let Up : Matrix (B × P) (B × P) ℂ := Uplus
  let K : Matrix (B × P) (B × P) ℂ :=
    Up * (Matrix.single b.1 b.2 (1 : ℂ) ⊗ₖ O) * Upᴴ
  have hrewrite (Uminus : Matrix.unitaryGroup (B × P) ℂ) :
      mpsDerivTransfer Uminus Uplus G p₀ O a b =
        (-Complex.I) * ((Uminus : Matrix (B × P) (B × P) ℂ) * (G * K) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ) (a.1, p₀) (a.2, p₀) +
        Complex.I * ((Uminus : Matrix (B × P) (B × P) ℂ) * (K * G) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ) (a.1, p₀) (a.2, p₀) := by
    have h1 :
        ∑ p : P, ∑ q : P, O p q *
          (((Uminus : Matrix (B × P) (B × P) ℂ) * G * Up) (a.1, p₀) (b.1, p) *
            star (((Uminus : Matrix (B × P) (B × P) ℂ) * Up) (a.2, p₀) (b.2, q))) =
        ((Uminus : Matrix (B × P) (B × P) ℂ) * (G * K) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ) (a.1, p₀) (a.2, p₀) := by
      let A : Matrix (B × P) (B × P) ℂ := (Uminus : Matrix (B × P) (B × P) ℂ) * G * Up
      let C : Matrix (B × P) (B × P) ℂ := (Uminus : Matrix (B × P) (B × P) ℂ) * Up
      have hassoc :
          (Uminus : Matrix (B × P) (B × P) ℂ) * (G * K) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ =
            A * (Matrix.single b.1 b.2 (1 : ℂ) ⊗ₖ O) * Cᴴ := by
        dsimp only [A, C, K]
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      change ∑ p : P, ∑ q : P, O p q * (A (a.1, p₀) (b.1, p) * star (C (a.2, p₀) (b.2, q))) = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, Fintype.sum_prod_type]
      symm
      calc
        ∑ b₂ : B, ∑ q : P,
            (∑ b₁ : B, ∑ p : P, A (a.1, p₀) (b₁, p) *
              ((if b.1 = b₁ ∧ b.2 = b₂ then (1 : ℂ) else 0) * O p q)) *
            star (C (a.2, p₀) (b₂, q))
            = ∑ q : P, (∑ p : P, A (a.1, p₀) (b.1, p) * O p q) * star (C (a.2, p₀) (b.2, q)) := by
              rw [Finset.sum_eq_single b.2]
              · refine Finset.sum_congr rfl fun q _ => ?_
                congr 1
                rw [Finset.sum_eq_single b.1]
                · simp
                · intro b₁ _ hb₁; simp [hb₁.symm]
                · intro h; exact absurd (Finset.mem_univ b.1) h
              · intro b₂ _ hb₂
                refine Finset.sum_eq_zero fun q _ => ?_
                exact mul_eq_zero_of_left
                  (Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun p _ => by simp [hb₂.symm]) _
              · intro h; exact absurd (Finset.mem_univ b.2) h
        _ = ∑ p : P, ∑ q : P, O p q * (A (a.1, p₀) (b.1, p) * star (C (a.2, p₀) (b.2, q))) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have h2 :
        ∑ p : P, ∑ q : P, O p q *
          (((Uminus : Matrix (B × P) (B × P) ℂ) * Up) (a.1, p₀) (b.1, p) *
            star (((Uminus : Matrix (B × P) (B × P) ℂ) * G * Up) (a.2, p₀) (b.2, q))) =
        ((Uminus : Matrix (B × P) (B × P) ℂ) * (K * G) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ) (a.1, p₀) (a.2, p₀) := by
      let A : Matrix (B × P) (B × P) ℂ := (Uminus : Matrix (B × P) (B × P) ℂ) * Up
      let C : Matrix (B × P) (B × P) ℂ := (Uminus : Matrix (B × P) (B × P) ℂ) * G * Up
      have hassoc :
          (Uminus : Matrix (B × P) (B × P) ℂ) * (K * G) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ =
            A * (Matrix.single b.1 b.2 (1 : ℂ) ⊗ₖ O) * Cᴴ := by
        dsimp only [A, C, K]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG.eq]
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      change ∑ p : P, ∑ q : P, O p q * (A (a.1, p₀) (b.1, p) * star (C (a.2, p₀) (b.2, q))) = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, Fintype.sum_prod_type]
      symm
      calc
        ∑ b₂ : B, ∑ q : P,
            (∑ b₁ : B, ∑ p : P, A (a.1, p₀) (b₁, p) *
              ((if b.1 = b₁ ∧ b.2 = b₂ then (1 : ℂ) else 0) * O p q)) *
            star (C (a.2, p₀) (b₂, q))
            = ∑ q : P, (∑ p : P, A (a.1, p₀) (b.1, p) * O p q) * star (C (a.2, p₀) (b.2, q)) := by
              rw [Finset.sum_eq_single b.2]
              · refine Finset.sum_congr rfl fun q _ => ?_
                congr 1
                rw [Finset.sum_eq_single b.1]
                · simp
                · intro b₁ _ hb₁; simp [hb₁.symm]
                · intro h; exact absurd (Finset.mem_univ b.1) h
              · intro b₂ _ hb₂
                refine Finset.sum_eq_zero fun q _ => ?_
                exact mul_eq_zero_of_left
                  (Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun p _ => by simp [hb₂.symm]) _
              · intro h; exact absurd (Finset.mem_univ b.2) h
        _ = ∑ p : P, ∑ q : P, O p q * (A (a.1, p₀) (b.1, p) * star (C (a.2, p₀) (b.2, q))) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    unfold mpsDerivTransfer
    simp only [Matrix.of_apply]
    rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hrewrite]
  rw [integral_add ((hMoment₁ (G * K) (a.1, p₀) (a.2, p₀)).1.const_mul _)
    ((hMoment₁ (K * G) (a.1, p₀) (a.2, p₀)).1.const_mul _),
    integral_const_mul, integral_const_mul,
    (hMoment₁ (G * K) (a.1, p₀) (a.2, p₀)).2,
    (hMoment₁ (K * G) (a.1, p₀) (a.2, p₀)).2,
    Matrix.trace_mul_comm G K]
  ring

/-- Right 1-design vanishing of the differentiated site transfer matrix (Eq. A.8). -/
theorem integral_mpsDerivTransfer_right_zero
    (μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μPlus)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ) (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian)
    (p₀ : P) (O : Matrix P P ℂ) (a b : B × B) :
    (∫ Uplus, mpsDerivTransfer Uminus Uplus G p₀ O a b ∂μPlus) = 0 := by
  let M : Matrix (B × P) (B × P) ℂ := Matrix.single b.1 b.2 (1 : ℂ) ⊗ₖ O
  let Um : Matrix (B × P) (B × P) ℂ := Uminus
  have hrewrite (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
      mpsDerivTransfer Uminus Uplus G p₀ O a b =
        ∑ z : B × P, ∑ w : B × P,
          ((-Complex.I) * (Um * G) (a.1, p₀) z * star (Um (a.2, p₀) w) +
            Complex.I * Um (a.1, p₀) z * star ((Um * G) (a.2, p₀) w)) *
          ((Uplus : Matrix (B × P) (B × P) ℂ) * M * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ) z w := by
    have hK (X Y : Matrix (B × P) (B × P) ℂ) :
        ∑ p : P, ∑ q : P, O p q *
          ((X * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p) *
            star ((Y * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q))) =
        ∑ z : B × P, ∑ w : B × P, X (a.1, p₀) z * star (Y (a.2, p₀) w) *
          ((Uplus : Matrix (B × P) (B × P) ℂ) * M * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ) z w := by
      let Up : Matrix (B × P) (B × P) ℂ := Uplus
      have hM_entry (z w : B × P) :
          (Up * M * Upᴴ) z w =
            ∑ p : P, ∑ q : P, O p q *
              (Up z (b.1, p) * star (Up w (b.2, q))) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.kroneckerMap_apply,
          Matrix.single_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b.2]
        · have hinner (q : P) :
              (∑ b₁ : B, ∑ p' : P, Up z (b₁, p') *
                ((if b.1 = b₁ ∧ b.2 = b.2 then (1 : ℂ) else 0) * O p' q)) =
              ∑ p' : P, Up z (b.1, p') * O p' q := by
            rw [Finset.sum_eq_single b.1]
            · simp
            · intro b₁ _ hb₁; simp [hb₁.symm]
            · intro h; exact absurd (Finset.mem_univ b.1) h
          trans ∑ q : P, (∑ p' : P, Up z (b.1, p') * O p' q) * star (Up w (b.2, q))
          · refine Finset.sum_congr rfl fun q _ => by rw [hinner q]
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        · intro b₂ _ hb₂
          refine Finset.sum_eq_zero fun q _ => ?_
          exact mul_eq_zero_of_left
            (Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun p _ => by simp [hb₂.symm]) _
        · intro h; exact absurd (Finset.mem_univ b.2) h
      change ∑ p : P, ∑ q : P, O p q * ((X * Up) (a.1, p₀) (b.1, p) * star ((Y * Up) (a.2, p₀) (b.2, q))) =
        ∑ z : B × P, ∑ w : B × P, X (a.1, p₀) z * star (Y (a.2, p₀) w) * (Up * M * Upᴴ) z w
      simp_rw [hM_entry]
      simp only [Matrix.mul_apply, star_sum, star_mul']
      trans ∑ pq : P × P, ∑ zw : (B × P) × (B × P),
          O pq.1 pq.2 * (X (a.1, p₀) zw.1 * Up zw.1 (b.1, pq.1) *
            (star (Y (a.2, p₀) zw.2) * star (Up zw.2 (b.2, pq.2))))
      · rw [Fintype.sum_prod_type (α₁ := P) (α₂ := P)]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Fintype.sum_prod_type (α₁ := B × P) (α₂ := B × P)]
        have hdist (a : ℂ) (f g : B × P → ℂ) :
            a * ((∑ z : B × P, f z) * (∑ w : B × P, g w)) =
              ∑ z : B × P, ∑ w : B × P, a * (f z * g w) := by
          rw [Finset.sum_mul Finset.univ f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [hdist]
      · rw [Finset.sum_comm]
        rw [Fintype.sum_prod_type (α₁ := B × P) (α₂ := B × P)]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_prod_type (α₁ := P) (α₂ := P)]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    unfold mpsDerivTransfer
    simp only [Matrix.of_apply]
    have hsplit :
        ∑ p : P, ∑ q : P, O p q *
          ((-Complex.I) * ((Um * G * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p)) *
              star ((Um * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q)) +
            Complex.I * ((Um * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p)) *
              star ((Um * G * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q))) =
        (-Complex.I) * (∑ p : P, ∑ q : P, O p q *
          ((Um * G * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p) *
            star ((Um * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q)))) +
        Complex.I * (∑ p : P, ∑ q : P, O p q *
          ((Um * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.1, p₀) (b.1, p) *
            star ((Um * G * (Uplus : Matrix (B × P) (B × P) ℂ)) (a.2, p₀) (b.2, q)))) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit, hK (Um * G) Um, hK Um (Um * G)]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  simp_rw [hrewrite]
  rw [integral_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun w _ => (hMoment₁ M z w).1.const_mul _]
  have hterm :
      ∑ z : B × P, ∫ Uplus, ∑ w : B × P,
        ((-Complex.I) * (Um * G) (a.1, p₀) z * star (Um (a.2, p₀) w) +
          Complex.I * Um (a.1, p₀) z * star ((Um * G) (a.2, p₀) w)) *
        ((Uplus : Matrix (B × P) (B × P) ℂ) * M * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ) z w ∂μPlus =
      (M.trace / (Fintype.card (B × P) : ℂ)) *
        ((-Complex.I) * ((Um * G * Umᴴ) (a.1, p₀) (a.2, p₀)) +
          Complex.I * ((Um * (Um * G)ᴴ) (a.1, p₀) (a.2, p₀))) := by
    have hstep (z : B × P) :
        (∫ Uplus, ∑ w : B × P,
          ((-Complex.I) * (Um * G) (a.1, p₀) z * star (Um (a.2, p₀) w) +
            Complex.I * Um (a.1, p₀) z * star ((Um * G) (a.2, p₀) w)) *
          ((Uplus : Matrix (B × P) (B × P) ℂ) * M * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ) z w ∂μPlus) =
        (M.trace / (Fintype.card (B × P) : ℂ)) *
          ((-Complex.I) * (Um * G) (a.1, p₀) z * star (Um (a.2, p₀) z) +
            Complex.I * Um (a.1, p₀) z * star ((Um * G) (a.2, p₀) z)) := by
      rw [integral_finsetSum _ fun w _ => (hMoment₁ M z w).1.const_mul _]
      simp_rw [integral_const_mul, (hMoment₁ M z _).2]
      rw [Finset.sum_eq_single z]
      · simp [Matrix.one_apply_eq]; ring
      · intro w _ hwz
        simp [Matrix.one_apply_ne hwz.symm]
      · intro h
        exact absurd (Finset.mem_univ z) h
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    let UmG : Matrix (B × P) (B × P) ℂ := Um * G
    change ∑ z : B × P, (-Complex.I * UmG (a.1, p₀) z * star (Um (a.2, p₀) z) +
        Complex.I * Um (a.1, p₀) z * star (UmG (a.2, p₀) z)) =
      -Complex.I * (UmG * Umᴴ) (a.1, p₀) (a.2, p₀) +
        Complex.I * (Um * UmGᴴ) (a.1, p₀) (a.2, p₀)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hterm]
  have hcancel : Um * (Um * G)ᴴ = Um * G * Umᴴ := by
    rw [Matrix.conjTranspose_mul, hG.eq, Matrix.mul_assoc]
  rw [hcancel]
  ring

/-- Full multi-site Lemma 1 (left 1-design, Eqs. A.6–A.7, A.9): for an `n`-site periodic
unitarily embedded MPS, if `U_-` on the differentiated site `k` forms a unitary 1-design,
the expected derivative of `mpsLocalCost` over the full multi-site product measure vanishes. -/
theorem full_mps_lemma1_mean_zero_left {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hMoment₁ : MatchesFirstMomentMeasure μMinus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) = 0 := by
  have hfun (ω : MPSConfig B P n) :
      ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ) =
        (matrixChain (fun r : Fin n =>
          if r.val = 0 then
            mpsDerivTransfer ω.1.1 ω.1.2 G p₀ (if k = m then O else 1)
          else
            mpsTransfer (ω.2 (cyclicShift k r) : Matrix (B × P) (B × P) ℂ) p₀
              (if cyclicShift k r = m then O else 1))).trace := by
    have h := mpsLocalCost_deriv_complex_eq ω.2 k m p₀ hO G ω.1.1 (Ucurve ω.1.2) θ
      (fun i j => by rw [hAt ω.1.2]; exact hU ω.1.2 i j)
    rw [hAt ω.1.2] at h
    exact h
  have hfub := integral_trace_matrixChain_mps μMinus μPlus μSites k
    (fun Um Up => mpsDerivTransfer Um Up G p₀ (if k = m then O else 1))
    (fun a b => integrable_mpsDerivTransfer_entry G p₀ _ a b)
    (fun j U => mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1))
    (fun j a b => integrable_mpsTransfer_entry p₀ _ a b)
  have hzeroEntry (a b : B × B) :
      (∫ p, mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) a b ∂(μMinus.prod μPlus)) = 0 := by
    rw [integral_prod_symm _ (integrable_mpsDerivTransfer_entry G p₀ _ a b)]
    simp_rw [integral_mpsDerivTransfer_left_zero μMinus hMoment₁ _ G hG p₀ _ a b]
    simp
  have hzeroC :
      (∫ ω, ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ)
        ∂(mpsProductMeasure μMinus μPlus μSites)) = 0 := by
    simp_rw [hfun]
    change (∫ ω, _ ∂((μMinus.prod μPlus).prod (Measure.pi μSites))) = 0
    rw [hfub.2]
    cases n with
    | zero => exact Fin.elim0 k
    | succ n' =>
        simp only [matrixChain, Fin.val_zero, ↓reduceIte]
        have hM0 : (Matrix.of fun a b =>
            ∫ p, mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) a b ∂(μMinus.prod μPlus)) = 0 := by
          ext a b
          exact hzeroEntry a b
        rw [hM0, Matrix.zero_mul, Matrix.trace_zero]
  have hIntC : Integrable (fun ω => ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ))
      (mpsProductMeasure μMinus μPlus μSites) := by
    simp_rw [hfun]
    exact hfub.1
  have hRe := congrArg Complex.re hzeroC
  have hLHS :
      (∫ ω, ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ)
        ∂(mpsProductMeasure μMinus μPlus μSites)).re =
      ∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites) := by
    change Complex.reCLM (∫ ω, ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ)
      ∂(mpsProductMeasure μMinus μPlus μSites)) = _
    rw [← Complex.reCLM.integral_comp_comm hIntC]
    rfl
  rw [hLHS, Complex.zero_re] at hRe
  exact hRe

/-- Full multi-site Lemma 1 (right 1-design, Eqs. A.6, A.8–A.9): if `U_+` on the
differentiated site `k` forms a unitary 1-design, the expected derivative of `mpsLocalCost`
over the full multi-site product measure vanishes. -/
theorem full_mps_lemma1_mean_zero_right {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hMoment₁ : MatchesFirstMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) = 0 := by
  have hfun (ω : MPSConfig B P n) :
      ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ) =
        (matrixChain (fun r : Fin n =>
          if r.val = 0 then
            mpsDerivTransfer ω.1.1 ω.1.2 G p₀ (if k = m then O else 1)
          else
            mpsTransfer (ω.2 (cyclicShift k r) : Matrix (B × P) (B × P) ℂ) p₀
              (if cyclicShift k r = m then O else 1))).trace := by
    have h := mpsLocalCost_deriv_complex_eq ω.2 k m p₀ hO G ω.1.1 (Ucurve ω.1.2) θ
      (fun i j => by rw [hAt ω.1.2]; exact hU ω.1.2 i j)
    rw [hAt ω.1.2] at h
    exact h
  have hfub := integral_trace_matrixChain_mps μMinus μPlus μSites k
    (fun Um Up => mpsDerivTransfer Um Up G p₀ (if k = m then O else 1))
    (fun a b => integrable_mpsDerivTransfer_entry G p₀ _ a b)
    (fun j U => mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1))
    (fun j a b => integrable_mpsTransfer_entry p₀ _ a b)
  have hzeroEntry (a b : B × B) :
      (∫ p, mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) a b ∂(μMinus.prod μPlus)) = 0 := by
    rw [integral_prod _ (integrable_mpsDerivTransfer_entry G p₀ _ a b)]
    simp_rw [integral_mpsDerivTransfer_right_zero μPlus hMoment₁ _ G hG p₀ _ a b]
    simp
  have hzeroC :
      (∫ ω, ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ)
        ∂(mpsProductMeasure μMinus μPlus μSites)) = 0 := by
    simp_rw [hfun]
    change (∫ ω, _ ∂((μMinus.prod μPlus).prod (Measure.pi μSites))) = 0
    rw [hfub.2]
    cases n with
    | zero => exact Fin.elim0 k
    | succ n' =>
        simp only [matrixChain, Fin.val_zero, ↓reduceIte]
        have hM0 : (Matrix.of fun a b =>
            ∫ p, mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) a b ∂(μMinus.prod μPlus)) = 0 := by
          ext a b
          exact hzeroEntry a b
        rw [hM0, Matrix.zero_mul, Matrix.trace_zero]
  have hIntC : Integrable (fun ω => ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ))
      (mpsProductMeasure μMinus μPlus μSites) := by
    simp_rw [hfun]
    exact hfub.1
  have hRe := congrArg Complex.re hzeroC
  have hLHS :
      (∫ ω, ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ)
        ∂(mpsProductMeasure μMinus μPlus μSites)).re =
      ∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites) := by
    change Complex.reCLM (∫ ω, ((mpsCostDeriv k m p₀ O Ucurve θ ω : ℝ) : ℂ)
      ∂(mpsProductMeasure μMinus μPlus μSites)) = _
    rw [← Complex.reCLM.integral_comp_comm hIntC]
    rfl
  rw [hLHS, Complex.zero_re] at hRe
  exact hRe

end FullLemma1

/-! ## Section 5: Weingarten `2 × 2` transfer-matrix algebra (Appendices B, F, H) -/

section TransferMatrix2x2

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]

/-- The two commutant basis vectors `S` (`0`) and `A` (`1`) on the 2-copy virtual bond space
`(B × B) × (B × B)` (Eq. B.5). -/
def basisVec : Fin 2 → ((B × B) × (B × B)) → ℂ
  | ⟨0, _⟩, ((a₁, a₂), (a₃, a₄)) => if a₁ = a₂ ∧ a₃ = a₄ then 1 else 0
  | ⟨1, _⟩, ((a₁, a₂), (a₃, a₄)) => if a₁ = a₄ ∧ a₃ = a₂ then 1 else 0

/-- The `2 × 2` Gram matrix `G_B = ![![D², D], ![D, D²]]` of `{S, A}` on virtual space `B` (Eq. B.12). -/
def gramB (B : Type*) [Fintype B] : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (m := Fin 2) (n := Fin 2)
    ![![(Fintype.card B : ℂ) ^ 2, (Fintype.card B : ℂ)],
      ![(Fintype.card B : ℂ), (Fintype.card B : ℂ) ^ 2]]

/-- Lift a `2 × 2` matrix `C` on `{S, A}` to a rank-2 operator on `(B × B) × (B × B)`. -/
def lift2x2 (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((B × B) × (B × B)) ((B × B) × (B × B)) ℂ :=
  Matrix.of fun x y => ∑ α : Fin 2, ∑ β : Fin 2, C α β * basisVec α x * basisVec β y

/-- The `2 × 2` Weingarten matrix `W = ![![1/q, -1/(Dd q)], ![-1/(Dd q), 1/q]]` (Eq. B.6). -/
noncomputable def weingartenM (B P : Type*) [Fintype B] [Fintype P] :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
  let q : ℂ := Dd ^ 2 - 1
  Matrix.of (m := Fin 2) (n := Fin 2)
    ![![1 / q, -(1 / (Dd * q))],
      ![-(1 / (Dd * q)), 1 / q]]

/-- The diagonal observable contraction matrix `diag((Tr O)², Tr(O²))` (Eqs. H.9–H.10). -/
def obsDiag (O : Matrix P P ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (m := Fin 2) (n := Fin 2) ![![O.trace ^ 2, 0], ![0, (O * O).trace]]

/-- Single-site Weingarten coefficient matrix `W * diag((Tr O)², Tr(O²))`. -/
noncomputable def siteCoeff (B : Type*) [Fintype B] (O : Matrix P P ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  weingartenM B P * obsDiag O

/-- The exact `2 × 2` transfer matrix `M(O) = siteCoeff B O * gramB B` (Eqs. F.1–F.2). -/
noncomputable def transfer2x2 (B : Type*) [Fintype B] (O : Matrix P P ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  siteCoeff B O * gramB B

/-- Inner product of the `{S, A}` basis vectors gives the Gram matrix `gramB` (Eq. B.12). -/
theorem sum_basisVec_mul (α β : Fin 2) :
    (∑ x : (B × B) × (B × B), basisVec α x * basisVec β x) = gramB B α β := by
  fin_cases α <;> fin_cases β
  · simp only [basisVec, gramB, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      ∑ a₁ : B, ∑ a₂ : B, ∑ a₃ : B, ∑ a₄ : B,
          (if a₁ = a₂ ∧ a₃ = a₄ then (1 : ℂ) else 0) *
          (if a₁ = a₂ ∧ a₃ = a₄ then (1 : ℂ) else 0)
          = ∑ a₁ : B, ∑ a₃ : B, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_eq_single a₁]
            · refine Finset.sum_congr rfl fun a₃ _ => ?_
              rw [Finset.sum_eq_single a₃]
              · simp
              · intro a₄ _ h; simp [h.symm]
              · intro h; exact absurd (Finset.mem_univ a₃) h
            · intro a₂ _ h
              refine Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun a₄ _ => ?_
              simp [h.symm]
            · intro h; exact absurd (Finset.mem_univ a₁) h
      _ = (Fintype.card B : ℂ) ^ 2 := by simp [pow_two]
  · simp only [basisVec, gramB, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      ∑ a₁ : B, ∑ a₂ : B, ∑ a₃ : B, ∑ a₄ : B,
          (if a₁ = a₂ ∧ a₃ = a₄ then (1 : ℂ) else 0) *
          (if a₁ = a₄ ∧ a₃ = a₂ then (1 : ℂ) else 0)
          = ∑ a₁ : B, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single a₁]
                · simp
                · intro a₄ _ h; simp [h.symm]
                · intro h; exact absurd (Finset.mem_univ a₁) h
              · intro a₃ _ h
                refine Finset.sum_eq_zero fun a₄ _ => ?_
                simp [h]
              · intro h; exact absurd (Finset.mem_univ a₁) h
            · intro a₂ _ h
              refine Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun a₄ _ => ?_
              simp [h.symm]
            · intro h; exact absurd (Finset.mem_univ a₁) h
      _ = (Fintype.card B : ℂ) := by simp
  · simp only [basisVec, gramB, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      ∑ a₁ : B, ∑ a₂ : B, ∑ a₃ : B, ∑ a₄ : B,
          (if a₁ = a₄ ∧ a₃ = a₂ then (1 : ℂ) else 0) *
          (if a₁ = a₂ ∧ a₃ = a₄ then (1 : ℂ) else 0)
          = ∑ a₁ : B, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single a₁]
                · simp
                · intro a₄ _ h; simp [h.symm]
                · intro h; exact absurd (Finset.mem_univ a₁) h
              · intro a₃ _ h
                refine Finset.sum_eq_zero fun a₄ _ => ?_
                simp [h]
              · intro h; exact absurd (Finset.mem_univ a₁) h
            · intro a₂ _ h
              refine Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun a₄ _ => ?_
              simp [h.symm]
            · intro h; exact absurd (Finset.mem_univ a₁) h
      _ = (Fintype.card B : ℂ) := by simp
  · simp only [basisVec, gramB, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      ∑ a₁ : B, ∑ a₂ : B, ∑ a₃ : B, ∑ a₄ : B,
          (if a₁ = a₄ ∧ a₃ = a₂ then (1 : ℂ) else 0) *
          (if a₁ = a₄ ∧ a₃ = a₂ then (1 : ℂ) else 0)
          = ∑ a₁ : B, ∑ a₃ : B, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₃ _ => ?_
            rw [Finset.sum_eq_single a₃]
            · rw [Finset.sum_eq_single a₁]
              · simp
              · intro a₄ _ h; simp [h.symm]
              · intro h; exact absurd (Finset.mem_univ a₁) h
            · intro a₂ _ h
              refine Finset.sum_eq_zero fun a₄ _ => ?_
              simp [h.symm]
            · intro h; exact absurd (Finset.mem_univ a₃) h
      _ = (Fintype.card B : ℂ) ^ 2 := by simp [pow_two]

/-- Multiplication of rank-2 lifted matrices contracts via `gramB`. -/
theorem lift2x2_mul (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    lift2x2 (B := B) C₁ * lift2x2 (B := B) C₂ = lift2x2 (B := B) (C₁ * gramB B * C₂) := by
  ext x y
  simp only [Matrix.mul_apply, lift2x2, Matrix.of_apply]
  have hlhs :
      (∑ z : (B × B) × (B × B),
        (∑ α : Fin 2, ∑ β : Fin 2, C₁ α β * basisVec α x * basisVec β z) *
        (∑ γ : Fin 2, ∑ δ : Fin 2, C₂ γ δ * basisVec γ z * basisVec δ y)) =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
        C₁ α β * (∑ z : (B × B) × (B × B), basisVec β z * basisVec γ z) *
          C₂ γ δ * basisVec α x * basisVec δ y := by
    have hexp (z : (B × B) × (B × B)) :
        (∑ α : Fin 2, ∑ β : Fin 2, C₁ α β * basisVec α x * basisVec β z) *
        (∑ γ : Fin 2, ∑ δ : Fin 2, C₂ γ δ * basisVec γ z * basisVec δ y) =
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
          C₁ α β * (basisVec β z * basisVec γ z) * C₂ γ δ * basisVec α x * basisVec δ y := by
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hlhs]
  simp_rw [sum_basisVec_mul, Fin.sum_univ_two]
  ring

/-- Trace of a lifted matrix equals `(C * gramB B).trace`. -/
theorem trace_lift2x2 (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (lift2x2 (B := B) C).trace = (C * gramB B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, lift2x2, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h : ∑ x : (B × B) × (B × B), C α β * basisVec α x * basisVec β x =
      C α β * ∑ x : (B × B) × (B × B), basisVec α x * basisVec β x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h, sum_basisVec_mul]
  have hsym : gramB B α β = gramB B β α := by
    fin_cases α <;> fin_cases β <;> rfl
  rw [hsym]

/-- A chain of `r + 1` lifted matrices collapses to a single `lift2x2`. -/
theorem matrixChain_lift2x2 :
    ∀ {r : ℕ} (C : Fin (r + 1) → Matrix (Fin 2) (Fin 2) ℂ),
      matrixChain (fun i => lift2x2 (B := B) (C i)) =
        lift2x2 (B := B) (matrixChain (fun i : Fin r => C i.castSucc * gramB B) * C (Fin.last r))
  | 0, C => by
      simp [matrixChain]
  | r + 1, C => by
      change lift2x2 (B := B) (C 0) * matrixChain (fun i : Fin (r + 1) => lift2x2 (B := B) (C i.succ)) = _
      rw [matrixChain_lift2x2 (fun i : Fin (r + 1) => C i.succ), lift2x2_mul]
      congr 1
      simp only [matrixChain, Matrix.mul_assoc]
      rfl

/-- Exact 2-design integration of a single site's 2-copy transfer matrix
`∫ dU (𝒯(U, O) ⊗ 𝒯(U, O)) = lift2x2 (siteCoeff B O)` (Eqs. B.3, H.9–H.10). -/
theorem integral_mpsTransferTwoCopy_eq_lift2x2
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (hMoment₂ : MatchesSecondMomentMeasure μ)
    (p₀ : P) (O : Matrix P P ℂ) (x y : (B × B) × (B × B)) :
    Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ O ⊗ₖ
        mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ O) x y) μ ∧
    (∫ U : Matrix.unitaryGroup (B × P) ℂ,
      (mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ O ⊗ₖ
        mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ O) x y ∂μ) =
      lift2x2 (B := B) (siteCoeff B O) x y := by
  rcases x with ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩
  rcases y with ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩
  have hexpand (U : Matrix.unitaryGroup (B × P) ℂ) :
      (mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ O ⊗ₖ
        mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ O)
        ((a₁, a₂), (a₃, a₄)) ((b₁, b₂), (b₃, b₄)) =
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        (O p₁ q₁ * O p₂ q₂) *
          (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ))
              ((a₁, p₀), (a₃, p₀)) ((b₁, p₁), (b₃, p₂)) *
            star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ))
              ((a₂, p₀), (a₄, p₀)) ((b₂, q₁), (b₄, q₂)))) := by
    simp only [Matrix.kroneckerMap_apply, mpsTransfer, Matrix.of_apply, star_mul']
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => by ring
  simp_rw [hexpand]
  have hIntTerm (p₁ q₁ p₂ q₂ : P) :
      Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (O p₁ q₁ * O p₂ q₂) *
          (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ))
              ((a₁, p₀), (a₃, p₀)) ((b₁, p₁), (b₃, p₂)) *
            star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ))
              ((a₂, p₀), (a₄, p₀)) ((b₂, q₁), (b₄, q₂))))) μ :=
    (hMoment₂.2 ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀))
      ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂))).1.const_mul _
  refine ⟨integrable_finsetSum _ fun p₁ _ => integrable_finsetSum _ fun q₁ _ =>
    integrable_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun q₂ _ => hIntTerm p₁ q₁ p₂ q₂, ?_⟩
  rw [integral_finsetSum _ fun p₁ _ => integrable_finsetSum _ fun q₁ _ =>
    integrable_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun q₂ _ => hIntTerm p₁ q₁ p₂ q₂]
  simp_rw [integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun p₂ _ =>
    integrable_finsetSum _ fun q₂ _ => hIntTerm _ q₁ p₂ q₂,
    integral_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun q₂ _ => hIntTerm _ _ p₂ q₂,
    integral_finsetSum _ fun q₂ _ => hIntTerm _ _ _ q₂,
    integral_const_mul]
  have hM (p₁ q₁ p₂ q₂ : P) :=
    (hMoment₂.2 ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀))
      ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂))).2
  simp_rw [hM]
  have h1_row : (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
      ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀)) =
      basisVec 0 ((a₁, a₂), (a₃, a₄)) := by
    simp [Matrix.one_apply, basisVec]
  have hS_row : (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
      ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀)) =
      basisVec 1 ((a₁, a₂), (a₃, a₄)) := by
    simp [copySwap, basisVec]
  have h1_col (p₁ q₁ p₂ q₂ : P) :
      (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
        ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂)) =
      basisVec 0 ((b₁, b₂), (b₃, b₄)) *
        (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0) := by
    simp only [Matrix.one_apply, basisVec, Prod.mk.injEq]
    by_cases h1 : b₁ = b₂ <;> by_cases h2 : b₃ = b₄ <;> by_cases h3 : p₁ = q₁ <;>
      by_cases h4 : p₂ = q₂ <;> simp [h1, h2, h3, h4]
  have hS_col (p₁ q₁ p₂ q₂ : P) :
      (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
        ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂)) =
      basisVec 1 ((b₁, b₂), (b₃, b₄)) *
        (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0) := by
    simp only [copySwap, Matrix.of_apply, basisVec, Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases h1 : b₁ = b₄ <;> by_cases h2 : b₃ = b₂ <;> by_cases h3 : p₁ = q₂ <;>
      by_cases h4 : p₂ = q₁ <;> simp [h1, h2, h3, h4]
  have hsumS :
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        O p₁ q₁ * O p₂ q₂ * (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0) = O.trace ^ 2 := by
    calc
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0)
          = ∑ p₁ : P, ∑ p₂ : P, O p₁ p₁ * O p₂ p₂ := by
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_eq_single p₁]
            · refine Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_eq_single p₂]
              · simp
              · intro q₂ _ h; simp [h.symm]
              · intro h; exact absurd (Finset.mem_univ p₂) h
            · intro q₁ _ h
              refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q₂ _ => ?_
              simp [h.symm]
            · intro h; exact absurd (Finset.mem_univ p₁) h
      _ = O.trace ^ 2 := by
            simp only [Matrix.trace, Matrix.diag_apply, pow_two]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hsumA :
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        O p₁ q₁ * O p₂ q₂ * (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0) = (O * O).trace := by
    calc
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0)
          = ∑ p₁ : P, ∑ q₁ : P, O p₁ q₁ * O q₁ p₁ := by
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single q₁]
            · rw [Finset.sum_eq_single p₁]
              · simp
              · intro q₂ _ h; simp [h.symm]
              · intro h; exact absurd (Finset.mem_univ p₁) h
            · intro p₂ _ h
              refine Finset.sum_eq_zero fun q₂ _ => ?_
              simp [h]
            · intro h; exact absurd (Finset.mem_univ q₁) h
      _ = (O * O).trace := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  unfold haarSecondEntry
  simp_rw [h1_row, hS_row, h1_col, hS_col, Fintype.card_prod, Nat.cast_mul]
  set v0x := basisVec 0 ((a₁, a₂), (a₃, a₄))
  set v1x := basisVec 1 ((a₁, a₂), (a₃, a₄))
  set v0y := basisVec 0 ((b₁, b₂), (b₃, b₄))
  set v1y := basisVec 1 ((b₁, b₂), (b₃, b₄))
  set Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
  set q : ℂ := Dd ^ 2 - 1
  have hsplit :
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        O p₁ q₁ * O p₂ q₂ *
          ((v0x * (v0y * if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0) +
              v1x * (v1y * if p₁ = q₂ ∧ p₂ = q₁ then 1 else 0)) / q -
            (v0x * (v1y * if p₁ = q₂ ∧ p₂ = q₁ then 1 else 0) +
              v1x * (v0y * if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0)) / (Dd * q)) =
      (1 / q * v0x * v0y - 1 / (Dd * q) * v1x * v0y) *
        (∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0)) +
      (-(1 / (Dd * q)) * v0x * v1y + 1 / q * v1x * v1y) *
        (∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q₂ _ => by ring
  rw [hsplit, hsumS, hsumA]
  simp only [lift2x2, Matrix.of_apply, Fin.sum_univ_two, siteCoeff, Matrix.mul_apply]
  simp only [weingartenM, obsDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [v0x, v1x, v0y, v1y, Dd, q]
  ring

omit [DecidableEq B] in
/-- Equation (F.1): for an identity site (`O = 1`), the `2 × 2` transfer matrix equals
`Matrix.of ![![1, ξ], ![0, η]]` with eigenvalues `1` and `η = d (D² - 1) / ((Dd)² - 1)`. -/
theorem transfer2x2_one_eq [Nonempty B] (hd : 2 ≤ Fintype.card P) :
    transfer2x2 B (1 : Matrix P P ℂ) =
      Matrix.of (m := Fin 2) (n := Fin 2)
        ![![(1 : ℂ), (mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) : ℂ)],
          ![(0 : ℂ), (mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) : ℂ)]] := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC : ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1 ≠ 0 := by
    have h : (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1 : ℝ) ≠ 0 := hqR.ne'
    exact_mod_cast h
  have hqC' : (Fintype.card B : ℂ) ^ 2 * (Fintype.card P : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← mul_pow]; exact hqC
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := by
    have : 0 < Fintype.card P := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hDdne : (Fintype.card B : ℂ) * (Fintype.card P : ℂ) ≠ 0 := mul_ne_zero hDne hdne
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [transfer2x2, siteCoeff, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
    simp only [weingartenM, obsDiag, gramB, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.trace_one, Matrix.mul_one, mpsXi, mpsEta, mpsWeingartenQ]
    push_cast
    simp only [mul_pow]
    field_simp [hqC', hDdne, hDne, hdne]
    ring

omit [DecidableEq B] in
/-- Equation (F.3): exact `L`-step power of the identity-site `2 × 2` transfer matrix
`(transfer2x2 B 1)^L = Matrix.of ![![1, ξ Γ_L], ![0, η^L]]` by induction on `L`. -/
theorem transfer2x2_one_pow [Nonempty B] (hd : 2 ≤ Fintype.card P) (L : ℕ) :
    (transfer2x2 B (1 : Matrix P P ℂ)) ^ L =
      Matrix.of (m := Fin 2) (n := Fin 2)
        ![![(1 : ℂ), ((mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
            mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L : ℝ) : ℂ)],
          ![(0 : ℂ), ((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L : ℝ) : ℂ)]] := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hη := mpsEta_bounds hD hdR
  have h1η : 1 - mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ≠ 0 := by linarith [hη.2.1]
  induction L with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mpsGamma]
  | succ L ih =>
      rw [pow_succ, ih, transfer2x2_one_eq hd]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        norm_cast
        unfold mpsGamma
        field_simp [h1η]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_one,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
        norm_cast

omit [DecidableEq B] [DecidableEq P] in
/-- Equation (F.2): explicit 4 entries of the observable `2 × 2` transfer matrix `transfer2x2 B O`. -/
theorem transfer2x2_obs_eq [Nonempty B] (hd : 2 ≤ Fintype.card P) (O : Matrix P P ℂ) :
    let D : ℂ := Fintype.card B
    let d : ℂ := Fintype.card P
    let q : ℂ := (D * d) ^ 2 - 1
    transfer2x2 B O =
      Matrix.of (m := Fin 2) (n := Fin 2)
        ![![(D ^ 2 * O.trace ^ 2 - (O * O).trace / d) / q,
            (D * (O.trace ^ 2 - (O * O).trace / d)) / q],
          ![(D * ((O * O).trace - O.trace ^ 2 / d)) / q,
            (D ^ 2 * (O * O).trace - O.trace ^ 2 / d) / q]] := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC : ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1 ≠ 0 := by
    have h : (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1 : ℝ) ≠ 0 := hqR.ne'
    exact_mod_cast h
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := by
    have : 0 < Fintype.card P := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [transfer2x2, siteCoeff, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
    simp only [weingartenM, obsDiag, gramB, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hqC, hDne, hdne]
    ring

end TransferMatrix2x2

/-! ## Section 6: Constants `C₁–C₆`, positivity/norm bounds, and derivative-site 2-design contractions -/

section ConstantsAndDerivativeContractions

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]

/-- Left partial trace `Tr_D` over the virtual bond space `B`, leaving a `d × d` matrix on `P`. -/
def partialTraceLeft (X : Matrix (B × P) (B × P) ℂ) : Matrix P P ℂ :=
  Matrix.of fun p q => ∑ b : B, X (b, p) (b, q)

omit [DecidableEq B] [Fintype P] [DecidableEq P] in
theorem partialTraceLeft_isHermitian {X : Matrix (B × P) (B × P) ℂ} (hX : X.IsHermitian) :
    (partialTraceLeft X).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, partialTraceLeft, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun hX.eq (b, p)) (b, q)
  simpa [Matrix.conjTranspose_apply] using h

omit [DecidableEq B] [DecidableEq P] in
theorem trace_partialTraceLeft (X : Matrix (B × P) (B × P) ℂ) :
    (partialTraceLeft X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [DecidableEq P] in
theorem trace_partialTraceLeft_mul (X : Matrix (B × P) (B × P) ℂ) (M : Matrix P P ℂ) :
    (partialTraceLeft X * M).trace = (X * ((1 : Matrix B B ℂ) ⊗ₖ M)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
  trans ∑ b : B, ∑ p : P, ∑ q : P, X (b, p) (b, q) * M q p
  · trans ∑ p : P, ∑ b : B, ∑ q : P, X (b, p) (b, q) * M q p
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun q _ => by simp
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun q _ => by simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h

/-- Unnormalized state `ρ = U_-† (I_D ⊗ |p₀⟩⟨p₀|) U_-` of Eq. (B.17). -/
def mpsRho (p₀ : P) (Uminus : Matrix.unitaryGroup (B × P) ℂ) : Matrix (B × P) (B × P) ℂ :=
  (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) *
    (Uminus : Matrix (B × P) (B × P) ℂ)

/-- Conjugated observable `σ = U_+ (I_D ⊗ O) U_+†` of Eq. (B.17). -/
def mpsSigma (O : Matrix P P ℂ) (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
    Matrix (B × P) (B × P) ℂ :=
  (Uplus : Matrix (B × P) (B × P) ℂ) * ((1 : Matrix B B ℂ) ⊗ₖ O) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ

theorem mpsRho_isHermitian (p₀ : P) (Uminus : Matrix.unitaryGroup (B × P) ℂ) :
    (mpsRho p₀ Uminus).IsHermitian := by
  have hP : ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)).IsHermitian := by
    change ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    congr 1
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases hp : p₀ = p <;> by_cases hq : p₀ = q <;> simp [hp, hq]
  unfold mpsRho
  change ((Uminus : Matrix (B × P) (B × P) ℂ)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) *
    (Uminus : Matrix (B × P) (B × P) ℂ))ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hP.eq, Matrix.mul_assoc]

theorem mpsRho_mul_self (p₀ : P) (Uminus : Matrix.unitaryGroup (B × P) ℂ) :
    mpsRho p₀ Uminus * mpsRho p₀ Uminus = mpsRho p₀ Uminus := by
  have hU : (Uminus : Matrix (B × P) (B × P) ℂ) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp Uminus.property
  have hP : ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) *
      ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) =
      ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single p₀]
    · simp only [Matrix.single_apply]
      by_cases hp : p₀ = p <;> by_cases hq : p₀ = q <;> simp [hp, hq]
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  unfold mpsRho
  calc
    (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) *
        (Uminus : Matrix (B × P) (B × P) ℂ) *
      ((Uminus : Matrix (B × P) (B × P) ℂ)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) *
        (Uminus : Matrix (B × P) (B × P) ℂ))
        = (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) *
            ((Uminus : Matrix (B × P) (B × P) ℂ) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ) *
            ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) * (Uminus : Matrix (B × P) (B × P) ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ *
          (((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)) *
            ((1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ))) * (Uminus : Matrix (B × P) (B × P) ℂ) := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = mpsRho p₀ Uminus := by rw [hP]; rfl

theorem trace_mpsRho (p₀ : P) (Uminus : Matrix.unitaryGroup (B × P) ℂ) :
    (mpsRho p₀ Uminus).trace = (Fintype.card B : ℂ) := by
  have hU : (Uminus : Matrix (B × P) (B × P) ℂ) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp Uminus.property
  unfold mpsRho
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.trace_kronecker, Matrix.trace_one, Matrix.trace_single_eq_same, mul_one]

theorem mpsSigma_isHermitian {O : Matrix P P ℂ} (hO : O.IsHermitian)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
    (mpsSigma O Uplus).IsHermitian := by
  have hIO : ((1 : Matrix B B ℂ) ⊗ₖ O).IsHermitian := by
    change ((1 : Matrix B B ℂ) ⊗ₖ O)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hO.eq]
  unfold mpsSigma
  change ((Uplus : Matrix (B × P) (B × P) ℂ) * ((1 : Matrix B B ℂ) ⊗ₖ O) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hIO.eq, Matrix.mul_assoc]

/-- Integrand of `C₁` (Eq. B.17): `2 (-Tr_d((Tr_D(U_+† G U_+))²) + D Tr(G²))`. -/
noncomputable def mpsC1Integrand (G : Matrix (B × P) (B × P) ℂ)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) : ℝ :=
  let Gp := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  2 * ((Fintype.card B : ℝ) * (G * G).trace.re -
    (partialTraceLeft Gp * partialTraceLeft Gp).trace.re)

/-- Integrand of `C₂` (Eq. B.17): `2 (-Tr(ρ G ρ G) + Tr(G² ρ²))`. -/
noncomputable def mpsC2Integrand (p₀ : P) (G : Matrix (B × P) (B × P) ℂ)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ) : ℝ :=
  let ρ := mpsRho p₀ Uminus
  2 * ((G * G * (ρ * ρ)).trace.re - (ρ * G * ρ * G).trace.re)

/-- Integrand of `C₃` (Eq. B.17): `2 (-Tr(ρ G)² + D Tr(ρ G²))`. -/
noncomputable def mpsC3Integrand (p₀ : P) (G : Matrix (B × P) (B × P) ℂ)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ) : ℝ :=
  let ρ := mpsRho p₀ Uminus
  2 * ((Fintype.card B : ℝ) * (ρ * (G * G)).trace.re - ((ρ * G).trace.re) ^ 2)

/-- Integrand of `C₅` (Eq. B.17): `2 Tr(σ G [G, σ])`. -/
noncomputable def mpsC5Integrand (O : Matrix P P ℂ) (G : Matrix (B × P) (B × P) ℂ)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) : ℝ :=
  let σ := mpsSigma O Uplus
  2 * (σ * G * (G * σ - σ * G)).trace.re

/-- Integrand of `C₆` (Eq. B.17): `2 (-Tr_d((Tr_D(U_+† G U_+) O)²) + D Tr_d(Tr_D(U_+† G² U_+) O²))`. -/
noncomputable def mpsC6Integrand (O : Matrix P P ℂ) (G : Matrix (B × P) (B × P) ℂ)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) : ℝ :=
  let Gp := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  2 * ((Fintype.card B : ℝ) * (partialTraceLeft (Gp * Gp) * (O * O)).trace.re -
    ((partialTraceLeft Gp * O) * (partialTraceLeft Gp * O)).trace.re)

/-- Constant `C₁ = ∫ dU_+ mpsC1Integrand G U_+` (Eq. B.17). -/
noncomputable def mpsC1 [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (G : Matrix (B × P) (B × P) ℂ) : ℝ :=
  ∫ Uplus, mpsC1Integrand G Uplus ∂μPlus

/-- Constant `C₂ = ∫ dU_- mpsC2Integrand p₀ G U_-` (Eq. B.17). -/
noncomputable def mpsC2 [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (p₀ : P) (G : Matrix (B × P) (B × P) ℂ) : ℝ :=
  ∫ Uminus, mpsC2Integrand p₀ G Uminus ∂μMinus

/-- Constant `C₃ = ∫ dU_- mpsC3Integrand p₀ G U_-` (Eq. B.17). -/
noncomputable def mpsC3 [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (p₀ : P) (G : Matrix (B × P) (B × P) ℂ) : ℝ :=
  ∫ Uminus, mpsC3Integrand p₀ G Uminus ∂μMinus

/-- Constant `C₅ = ∫ dU_+ mpsC5Integrand O G U_+` (Eq. B.17). -/
noncomputable def mpsC5 [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (O : Matrix P P ℂ) (G : Matrix (B × P) (B × P) ℂ) : ℝ :=
  ∫ Uplus, mpsC5Integrand O G Uplus ∂μPlus

/-- Constant `C₆ = ∫ dU_+ mpsC6Integrand O G U_+` (Eq. B.17). -/
noncomputable def mpsC6 [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (O : Matrix P P ℂ) (G : Matrix (B × P) (B × P) ℂ) : ℝ :=
  ∫ Uplus, mpsC6Integrand O G Uplus ∂μPlus

/-! ### Helper HS-norm and operator-norm inequalities for `C₁, C₂, C₃, C₅, C₆` -/

private theorem hsNormSq_mul_le_opNorm_sq_mul {N : Type*} [Fintype N] [DecidableEq N]
    (A M : Matrix N N ℂ) :
    hsNormSq (A * M) ≤ ‖A‖ ^ 2 * hsNormSq M := by
  rw [hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let col : EuclideanSpace ℂ N := WithLp.toLp 2 (fun i => M i j)
  have h1 : (∑ i : N, ‖(A * M) i j‖ ^ 2) = ‖Matrix.toEuclideanLin A col‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have h2 : (∑ i : N, ‖M i j‖ ^ 2) = ‖col‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [h1, h2]
  have hvec : ‖Matrix.toEuclideanLin A col‖ ≤ ‖A‖ * ‖col‖ := A.l2_opNorm_mulVec col
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg col))).mpr hvec
  simpa [mul_pow] using hsq

private theorem hsNormSq_conjTranspose {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) :
    hsNormSq Mᴴ = hsNormSq M := by
  rw [hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

private theorem hsNormSq_mul_right_le {N : Type*} [Fintype N] [DecidableEq N]
    (M A : Matrix N N ℂ) :
    hsNormSq (M * A) ≤ ‖A‖ ^ 2 * hsNormSq M := by
  have h := hsNormSq_mul_le_opNorm_sq_mul Aᴴ Mᴴ
  rw [← Matrix.conjTranspose_mul, hsNormSq_conjTranspose, hsNormSq_conjTranspose,
    Matrix.l2_opNorm_conjTranspose] at h
  exact h

private theorem l2_opNorm_unitary_le_one {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix.unitaryGroup N ℂ) :
    ‖(U : Matrix N N ℂ)‖ ≤ 1 := by
  have hU : (U : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.property
  have hmul := Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix N N ℂ)
  rw [hU] at hmul
  have h1 : ‖(1 : Matrix N N ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp
  nlinarith [norm_nonneg (U : Matrix N N ℂ)]

private theorem l2_opNorm_unitary_conj_le {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix.unitaryGroup N ℂ) (G : Matrix N N ℂ) :
    ‖(U : Matrix N N ℂ)ᴴ * G * (U : Matrix N N ℂ)‖ ≤ ‖G‖ := by
  have hU : ‖(U : Matrix N N ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one U
  have hUh : ‖(U : Matrix N N ℂ)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hU
  calc
    ‖(U : Matrix N N ℂ)ᴴ * G * (U : Matrix N N ℂ)‖
        ≤ ‖(U : Matrix N N ℂ)ᴴ * G‖ * ‖(U : Matrix N N ℂ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(U : Matrix N N ℂ)ᴴ‖ * ‖G‖) * ‖(U : Matrix N N ℂ)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖G‖) * 1 := by
        have h1 : ‖(U : Matrix N N ℂ)ᴴ‖ * ‖G‖ ≤ 1 * ‖G‖ :=
          mul_le_mul_of_nonneg_right hUh (norm_nonneg G)
        exact mul_le_mul h1 hU (norm_nonneg _) (by positivity)
    _ = ‖G‖ := by ring

private theorem hsNormSq_sub_le_two_add {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : Matrix N N ℂ) :
    hsNormSq (X - Y) ≤ 2 * hsNormSq X + 2 * hsNormSq Y := by
  rw [hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  have htri : ‖X i j - Y i j‖ ≤ ‖X i j‖ + ‖Y i j‖ := norm_sub_le _ _
  have hsq : ‖X i j - Y i j‖ ^ 2 ≤ (‖X i j‖ + ‖Y i j‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri
  nlinarith [sq_nonneg (‖X i j‖ - ‖Y i j‖)]

omit [DecidableEq P] in
private theorem hsNormSq_kronecker_one_left (M : Matrix P P ℂ) :
    hsNormSq ((1 : Matrix B B ℂ) ⊗ₖ M) = (Fintype.card B : ℝ) * hsNormSq M := by
  unfold hsNormSq
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_one]
  have h := Complex.mul_re (Fintype.card B : ℂ) (Mᴴ * M).trace
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  exact h

private theorem hsNormSq_le_card_mul_opNorm_sq {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) :
    hsNormSq M ≤ (Fintype.card N : ℝ) * ‖M‖ ^ 2 := by
  have h := hsNormSq_mul_le_opNorm_sq_mul M (1 : Matrix N N ℂ)
  rw [Matrix.mul_one] at h
  have h1 : hsNormSq (1 : Matrix N N ℂ) = (Fintype.card N : ℝ) := by
    unfold hsNormSq
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]
    simp
  rw [h1] at h
  linarith

omit [DecidableEq B] [Fintype P] [DecidableEq P] in
private lemma sum_diag_le_sum_all (f : B → B → ℝ) (hf : ∀ b₁ b₂, 0 ≤ f b₁ b₂) :
    (∑ b : B, f b b) ≤ ∑ b₁ : B, ∑ b₂ : B, f b₁ b₂ :=
  Finset.sum_le_sum fun b _ => Finset.single_le_sum (fun b₂ _ => hf b b₂) (Finset.mem_univ b)

omit [DecidableEq P] in
private theorem hsNormSq_partialTraceLeft_mul_le
    (X : Matrix (B × P) (B × P) ℂ) (M : Matrix P P ℂ) :
    hsNormSq (partialTraceLeft X * M) ≤
      (Fintype.card B : ℝ) * hsNormSq (X * ((1 : Matrix B B ℂ) ⊗ₖ M)) := by
  let Y : Matrix (B × P) (B × P) ℂ := X * ((1 : Matrix B B ℂ) ⊗ₖ M)
  change hsNormSq (partialTraceLeft X * M) ≤ (Fintype.card B : ℝ) * hsNormSq Y
  rw [hsNormSq_eq_sum_norm_sq, hsNormSq_eq_sum_norm_sq]
  have hsplit :
      (∑ i : B × P, ∑ j : B × P, ‖Y i j‖ ^ 2) =
      ∑ b₁ : B, ∑ b₂ : B, ∑ p : P, ∑ q : P, ‖Y (b₁, p) (b₂, q)‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
  have hdiag :
      (∑ b : B, ∑ p : P, ∑ q : P, ‖Y (b, p) (b, q)‖ ^ 2) ≤
      ∑ b₁ : B, ∑ b₂ : B, ∑ p : P, ∑ q : P, ‖Y (b₁, p) (b₂, q)‖ ^ 2 :=
    sum_diag_le_sum_all (fun b₁ b₂ => ∑ p : P, ∑ q : P, ‖Y (b₁, p) (b₂, q)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hsplit]
  have hmain :
      (∑ p : P, ∑ q : P, ‖(partialTraceLeft X * M) p q‖ ^ 2) ≤
      (Fintype.card B : ℝ) * ∑ b : B, ∑ p : P, ∑ q : P, ‖Y (b, p) (b, q)‖ ^ 2 := by
    have hcomm :
        (Fintype.card B : ℝ) * ∑ b : B, ∑ p : P, ∑ q : P, ‖Y (b, p) (b, q)‖ ^ 2 =
        ∑ p : P, ∑ q : P, (Fintype.card B : ℝ) * ∑ b : B, ‖Y (b, p) (b, q)‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    have hentry : (partialTraceLeft X * M) p q = ∑ b : B, Y (b, p) (b, q) := by
      dsimp only [Y]
      simp only [Matrix.mul_apply, partialTraceLeft, Matrix.of_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun r _ => by simp
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun r _ => by simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hentry]
    have htri :
        ‖∑ b : B, Y (b, p) (b, q)‖ ≤ ∑ b : B, (1 : ℝ) * ‖Y (b, p) (b, q)‖ := by
      simpa using norm_sum_le Finset.univ (fun b : B => Y (b, p) (b, q))
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (norm_nonneg _))).mpr htri
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : B => (1 : ℝ))
      (fun b : B => ‖Y (b, p) (b, q)‖)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    exact hsq.trans hcs
  exact hmain.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))

/-- Pointwise nonnegativity and upper bound of `C₁`:
`0 ≤ mpsC1Integrand G U_+ ≤ 2 D Re Tr(G²)`. -/
theorem mpsC1Integrand_bounds {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
    0 ≤ mpsC1Integrand G Uplus ∧
      mpsC1Integrand G Uplus ≤ 2 * (Fintype.card B : ℝ) * (G * G).trace.re := by
  let Gp : Matrix (B × P) (B × P) ℂ :=
    (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  have hGp : Gp.IsHermitian := by
    change ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG.eq, ← Matrix.mul_assoc]
  have hGp2_tr : (Gp * Gp).trace = (G * G).trace := by
    have hU : (Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp Uplus.property
    dsimp only [Gp]
    calc
      ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ) *
          ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))).trace
          = ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (G *
              ((Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ) * G *
              (Uplus : Matrix (B × P) (B × P) ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * ((G * G) * (Uplus : Matrix (B × P) (B × P) ℂ))).trace := by
            rw [hU, Matrix.mul_one]
      _ = ((G * G) * ((Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (G * G).trace := by rw [hU, Matrix.mul_one]
  have hPT : (partialTraceLeft Gp).IsHermitian := partialTraceLeft_isHermitian hGp
  have hhs_pt : hsNormSq (partialTraceLeft Gp) = (partialTraceLeft Gp * partialTraceLeft Gp).trace.re := by
    unfold hsNormSq; rw [hPT.eq]
  have hhs_Gp : hsNormSq Gp = (G * G).trace.re := by
    unfold hsNormSq; rw [hGp.eq, hGp2_tr]
  have hle := hsNormSq_partialTraceLeft_mul_le Gp (1 : Matrix P P ℂ)
  rw [Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one, hhs_pt, hhs_Gp] at hle
  have hnn : 0 ≤ (partialTraceLeft Gp * partialTraceLeft Gp).trace.re := by
    rw [← hhs_pt]; exact hsNormSq_nonneg _
  unfold mpsC1Integrand
  dsimp only
  constructor <;> linarith

/-- Pointwise positivity and Cauchy-Schwarz comparison of `C₂` and `C₃`:
`0 ≤ C₂`, `0 ≤ C₃`, and `C₂ ≤ D * C₃` (so `0 ≤ -C₂ / D + C₃`) unconditionally! -/
theorem mpsC2_C3_integrand_bounds (p₀ : P) {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ) :
    0 ≤ mpsC2Integrand p₀ G Uminus ∧
    0 ≤ mpsC3Integrand p₀ G Uminus ∧
    mpsC2Integrand p₀ G Uminus ≤ (Fintype.card B : ℝ) * mpsC3Integrand p₀ G Uminus := by
  let ρ := mpsRho p₀ Uminus
  have hρ : ρ.IsHermitian := mpsRho_isHermitian p₀ Uminus
  have hρ2 : ρ * ρ = ρ := mpsRho_mul_self p₀ Uminus
  have hρtr : ρ.trace = (Fintype.card B : ℂ) := trace_mpsRho p₀ Uminus
  -- First identity: mpsC2Integrand = hsNormSq (G * ρ - ρ * G) ≥ 0
  have hC2_eq : mpsC2Integrand p₀ G Uminus = hsNormSq (G * ρ - ρ * G) := by
    have hcomm : (G * ρ - ρ * G)ᴴ = ρ * G - G * ρ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hG.eq, hρ.eq]
    unfold hsNormSq mpsC2Integrand
    rw [hcomm]
    have hexp :
        (ρ * G - G * ρ) * (G * ρ - ρ * G) =
          ρ * (G * G) * ρ - ρ * G * ρ * G - G * ρ * G * ρ + G * (ρ * ρ) * G := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have ht1 : (ρ * (G * G) * ρ).trace = (G * G * (ρ * ρ)).trace := by
      calc
        (ρ * (G * G) * ρ).trace = (ρ * (ρ * (G * G))).trace := by rw [Matrix.trace_mul_comm]
        _ = ((ρ * ρ) * (G * G)).trace := by rw [Matrix.mul_assoc]
        _ = (G * G * (ρ * ρ)).trace := by rw [Matrix.trace_mul_comm]
    have ht2 : (G * (ρ * ρ) * G).trace = (G * G * (ρ * ρ)).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have ht3 : (G * ρ * G * ρ).trace = (ρ * G * ρ * G).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [ht1, ht2, ht3]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have hC2_nn : 0 ≤ mpsC2Integrand p₀ G Uminus := by
    rw [hC2_eq]; exact hsNormSq_nonneg _
  -- Second identity: (ρ G ρ) is Hermitian, and by Cauchy-Schwarz on ρ and ρ G ρ:
  -- (Re Tr(ρ G))² ≤ D * Re Tr(ρ G ρ G)
  have hcs : ((ρ * G).trace.re) ^ 2 ≤ (Fintype.card B : ℝ) * (ρ * G * ρ * G).trace.re := by
    have hD_eq : hsNormSq ρ = (Fintype.card B : ℝ) := by
      unfold hsNormSq; rw [hρ.eq, hρ2, hρtr]; simp
    have hM_eq : hsNormSq (ρ * G * ρ) = (ρ * G * ρ * G).trace.re := by
      have hM : (ρ * G * ρ).IsHermitian := by
        change (ρ * G * ρ)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρ.eq, hG.eq, Matrix.mul_assoc]
      unfold hsNormSq
      rw [hM.eq]
      congr 1
      calc
        (ρ * G * ρ * (ρ * G * ρ)).trace
            = (ρ * G * (ρ * ρ) * G * ρ).trace := by simp only [Matrix.mul_assoc]
        _ = (ρ * (ρ * G * ρ * G)).trace := by rw [hρ2, Matrix.trace_mul_comm]
        _ = ((ρ * ρ) * G * ρ * G).trace := by simp only [Matrix.mul_assoc]
        _ = (ρ * G * ρ * G).trace := by rw [hρ2]
    have htr_eq : (ρ * G).trace = (ρᴴ * (ρ * G * ρ)).trace := by
      rw [hρ.eq]
      calc
        (ρ * G).trace = ((ρ * ρ) * G).trace := by rw [hρ2]
        _ = (ρ * (ρ * G)).trace := by rw [Matrix.mul_assoc]
        _ = ((ρ * ρ) * (ρ * G)).trace := by rw [hρ2]
        _ = (ρ * (ρ * G) * ρ).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (ρ * (ρ * G * ρ)).trace := by simp only [Matrix.mul_assoc]
    -- Apply real Cauchy-Schwarz to the entries of ρ and ρ * G * ρ
    have hre_le : |(ρ * G).trace.re| ≤ ∑ i : B × P, ∑ j : B × P, ‖ρ i j‖ * ‖(ρ * G * ρ) i j‖ := by
      rw [htr_eq]
      calc
        |(ρᴴ * (ρ * G * ρ)).trace.re| ≤ ‖(ρᴴ * (ρ * G * ρ)).trace‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : B × P, ∑ j : B × P, star (ρ j i) * (ρ * G * ρ) j i‖ := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ ≤ ∑ i : B × P, ‖∑ j : B × P, star (ρ j i) * (ρ * G * ρ) j i‖ := norm_sum_le _ _
        _ ≤ ∑ i : B × P, ∑ j : B × P, ‖star (ρ j i) * (ρ * G * ρ) j i‖ :=
              Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ = ∑ i : B × P, ∑ j : B × P, ‖ρ i j‖ * ‖(ρ * G * ρ) i j‖ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, norm_star]
    have hsq := (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hre_le
    rw [sq_abs] at hsq
    have hprod_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((B × P) × (B × P)))
      (fun ij => ‖ρ ij.1 ij.2‖) (fun ij => ‖(ρ * G * ρ) ij.1 ij.2‖)
    rw [Fintype.sum_prod_type (α₁ := B × P) (α₂ := B × P),
      Fintype.sum_prod_type (α₁ := B × P) (α₂ := B × P),
      Fintype.sum_prod_type (α₁ := B × P) (α₂ := B × P)] at hprod_cs
    rw [← hsNormSq_eq_sum_norm_sq ρ, ← hsNormSq_eq_sum_norm_sq (ρ * G * ρ), hD_eq, hM_eq] at hprod_cs
    exact hsq.trans hprod_cs
  -- Also Re Tr(ρ G ρ G) ≤ Re Tr(ρ G²) from 0 ≤ mpsC2Integrand
  have hle_G2 : (ρ * G * ρ * G).trace.re ≤ (ρ * (G * G)).trace.re := by
    have h := hC2_nn
    unfold mpsC2Integrand at h
    dsimp only at h
    have ht : (G * G * (ρ * ρ)).trace = (ρ * (G * G)).trace := by
      rw [hρ2, Matrix.trace_mul_comm]
    rw [ht] at h
    linarith
  have hC3_nn : 0 ≤ mpsC3Integrand p₀ G Uminus := by
    unfold mpsC3Integrand
    dsimp only
    have hD_nn : (0 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hC2_le : mpsC2Integrand p₀ G Uminus ≤ (Fintype.card B : ℝ) * mpsC3Integrand p₀ G Uminus := by
    change 2 * ((G * G * (ρ * ρ)).trace.re - (ρ * G * ρ * G).trace.re) ≤
      (Fintype.card B : ℝ) * (2 * ((Fintype.card B : ℝ) * (ρ * (G * G)).trace.re - ((ρ * G).trace.re) ^ 2))
    have ht : (G * G * (ρ * ρ)).trace = (ρ * (G * G)).trace := by
      rw [hρ2, Matrix.trace_mul_comm]
    rw [ht]
    by_cases hB : Fintype.card B = 0
    · have hEmpty : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
      have h0 : ρ = 0 := by ext ⟨b, _⟩ _; exact hEmpty.elim b
      simp [h0]
    · have hD1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hB
      have h1 : 0 ≤ ((Fintype.card B : ℝ) ^ 2 - 1) * ((ρ * (G * G)).trace.re - (ρ * G * ρ * G).trace.re) :=
        mul_nonneg (by nlinarith) (sub_nonneg.mpr hle_G2)
      have h2 : (Fintype.card B : ℝ) * ((ρ * G).trace.re) ^ 2 ≤
          (Fintype.card B : ℝ) * ((Fintype.card B : ℝ) * (ρ * G * ρ * G).trace.re) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
      nlinarith
  exact ⟨hC2_nn, hC3_nn, hC2_le⟩

/-- Pointwise nonnegativity and operator-norm upper bound on `C₅`:
`0 ≤ mpsC5Integrand O G U_+ ≤ 4 D ‖G‖² Δ(O)` (strengthening Eq. G.16). -/
theorem mpsC5Integrand_bounds {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
    0 ≤ mpsC5Integrand O G Uplus ∧
      mpsC5Integrand O G Uplus ≤ 4 * (Fintype.card B : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O := by
  let Gp : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  let O0 : Matrix P P ℂ := tracelessPart O
  let IO : Matrix (B × P) (B × P) ℂ := (1 : Matrix B B ℂ) ⊗ₖ O
  let IO0 : Matrix (B × P) (B × P) ℂ := (1 : Matrix B B ℂ) ⊗ₖ O0
  have hGp : Gp.IsHermitian := by
    change ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG.eq, ← Matrix.mul_assoc]
  have hIO : IO.IsHermitian := by
    change ((1 : Matrix B B ℂ) ⊗ₖ O)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hO.eq]
  have hU1 : (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (Uplus : Matrix (B × P) (B × P) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp Uplus.property
  have hU2 : (Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp Uplus.property
  have hC5_eq : mpsC5Integrand O G Uplus = hsNormSq (Gp * IO0 - IO0 * Gp) := by
    have hshift : Gp * IO - IO * Gp = Gp * IO0 - IO0 * Gp := by
      have hIO_eq : IO0 = IO - (O.trace / (Fintype.card P : ℂ)) • (1 : Matrix (B × P) (B × P) ℂ) := by
        ext ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
        by_cases hb : b₁ = b₂ <;> by_cases hp : p₁ = p₂ <;>
          simp [IO0, IO, O0, tracelessPart, Matrix.kroneckerMap_apply, hb, hp]
      rw [hIO_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      abel
    rw [← hshift]
    have hcomm : (Gp * IO - IO * Gp)ᴴ = IO * Gp - Gp * IO := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul Gp IO,
        Matrix.conjTranspose_mul IO Gp, hGp.eq, hIO.eq]
    unfold hsNormSq mpsC5Integrand mpsSigma
    rw [hcomm]
    have hexp :
        (IO * Gp - Gp * IO) * (Gp * IO - IO * Gp) =
          IO * (Gp * Gp) * IO - IO * Gp * IO * Gp - Gp * IO * Gp * IO + Gp * (IO * IO) * Gp := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have ht1 : (IO * (Gp * Gp) * IO).trace = (Gp * (IO * IO) * Gp).trace := by
      calc
        (IO * (Gp * Gp) * IO).trace = (IO * (IO * (Gp * Gp))).trace := by rw [Matrix.trace_mul_comm]
        _ = ((IO * IO) * (Gp * Gp)).trace := by simp only [Matrix.mul_assoc]
        _ = ((IO * IO) * Gp * Gp).trace := by simp only [Matrix.mul_assoc]
        _ = (Gp * ((IO * IO) * Gp)).trace := by rw [Matrix.trace_mul_comm]
        _ = (Gp * (IO * IO) * Gp).trace := by simp only [Matrix.mul_assoc]
    have ht2 : (Gp * IO * Gp * IO).trace = (IO * Gp * IO * Gp).trace := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    let Up : Matrix (B × P) (B × P) ℂ := Uplus
    have hU1' : Upᴴ * Up = 1 := hU1
    have hU2' : Up * Upᴴ = 1 := hU2
    have hGp2 : Gp * Gp = Upᴴ * (G * G) * Up := by
      change (Upᴴ * G * Up) * (Upᴴ * G * Up) = Upᴴ * (G * G) * Up
      calc
        (Upᴴ * G * Up) * (Upᴴ * G * Up)
            = Upᴴ * (G * (Up * Upᴴ) * G) * Up := by simp only [Matrix.mul_assoc]
        _ = Upᴴ * (G * G) * Up := by rw [hU2', Matrix.mul_one]
    have hσ : (Up * IO * Upᴴ * G * (G * (Up * IO * Upᴴ) - Up * IO * Upᴴ * G)).trace =
        (IO * (Gp * Gp) * IO).trace - (IO * Gp * IO * Gp).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
      refine congrArg₂ (· - ·) ?_ ?_
      · calc
          (Up * IO * Upᴴ * G * (G * (Up * IO * Upᴴ))).trace
              = ((Up * IO * Upᴴ * G * G * Up * IO) * Upᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Upᴴ * (Up * IO * Upᴴ * G * G * Up * IO)).trace := by rw [Matrix.trace_mul_comm]
          _ = ((Upᴴ * Up) * IO * (Upᴴ * (G * G) * Up) * IO).trace := by simp only [Matrix.mul_assoc]
          _ = (IO * (Gp * Gp) * IO).trace := by rw [hU1', Matrix.one_mul, ← hGp2]
      · calc
          (Up * IO * Upᴴ * G * (Up * IO * Upᴴ * G)).trace
              = (Up * (IO * Upᴴ * G * Up * IO * Upᴴ * G)).trace := by simp only [Matrix.mul_assoc]
          _ = (IO * Upᴴ * G * Up * IO * Upᴴ * G * Up).trace := by rw [Matrix.trace_mul_comm]
          _ = (IO * (Upᴴ * G * Up) * IO * (Upᴴ * G * Up)).trace := by simp only [Matrix.mul_assoc]
          _ = (IO * Gp * IO * Gp).trace := rfl
    change 2 * (Up * IO * Upᴴ * G * (G * (Up * IO * Upᴴ) - Up * IO * Upᴴ * G)).trace.re = _
    rw [hσ, ht1, ht2]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  rw [hC5_eq]
  refine ⟨hsNormSq_nonneg _, ?_⟩
  have hsub := hsNormSq_sub_le_two_add (Gp * IO0) (IO0 * Gp)
  have h1 := hsNormSq_mul_le_opNorm_sq_mul Gp IO0
  have h2 := hsNormSq_mul_right_le IO0 Gp
  have hGp_le : ‖Gp‖ ^ 2 ≤ ‖G‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg Gp) (norm_nonneg G)).mpr (l2_opNorm_unitary_conj_le Uplus G)
  have hIO0_hs : hsNormSq IO0 = (Fintype.card B : ℝ) * tracelessHSNormSq O :=
    hsNormSq_kronecker_one_left O0
  have hmul : 4 * ‖Gp‖ ^ 2 * hsNormSq IO0 ≤ 4 * ‖G‖ ^ 2 * hsNormSq IO0 := by
    have := mul_le_mul_of_nonneg_right hGp_le (hsNormSq_nonneg IO0)
    linarith
  rw [hIO0_hs] at h1 h2 hmul
  linarith

/-- Pointwise nonnegativity and upper bounds on `C₆` (Eq. G.17 and traceless strengthening):
`0 ≤ mpsC6Integrand O G U_+ ≤ 4 D² ‖G‖² Re Tr(O²)`. -/
theorem mpsC6Integrand_bounds {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
    0 ≤ mpsC6Integrand O G Uplus ∧
      mpsC6Integrand O G Uplus ≤ 4 * (Fintype.card B : ℝ) ^ 2 * ‖G‖ ^ 2 * (O * O).trace.re := by
  let Gp : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  let X : Matrix P P ℂ := partialTraceLeft Gp
  have hGp : Gp.IsHermitian := by
    change ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG.eq, ← Matrix.mul_assoc]
  have hX : X.IsHermitian := partialTraceLeft_isHermitian hGp
  -- 1. hsNormSq (X * O - O * X) ≥ 0 implies Re Tr((X O)²) ≤ hsNormSq (X * O)
  have hle_hs : ((X * O) * (X * O)).trace.re ≤ hsNormSq (X * O) := by
    have hnn := hsNormSq_nonneg (X * O - O * X)
    have hct : (X * O - O * X)ᴴ = O * X - X * O := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hX.eq, hO.eq]
    unfold hsNormSq at hnn ⊢
    rw [hct] at hnn
    rw [Matrix.conjTranspose_mul, hX.eq, hO.eq]
    have hexp :
        (O * X - X * O) * (X * O - O * X) =
          O * X * (X * O) - O * X * O * X - X * O * X * O + X * O * (O * X) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub] at hnn
    have ht1 : (X * O * (O * X)).trace = (O * X * (X * O)).trace := by
      rw [Matrix.trace_mul_comm]
    have ht2 : (O * X * O * X).trace = (X * O * X * O).trace := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [ht1, ht2] at hnn
    simp only [Complex.add_re, Complex.sub_re, Matrix.mul_assoc] at hnn ⊢
    linarith
  -- 2. hsNormSq (X * O + O * X) ≥ 0 implies -Re Tr((X O)²) ≤ hsNormSq (X * O)
  have hneg_le_hs : -((X * O) * (X * O)).trace.re ≤ hsNormSq (X * O) := by
    have hnn := hsNormSq_nonneg (X * O + O * X)
    have hct : (X * O + O * X)ᴴ = O * X + X * O := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hX.eq, hO.eq]
    unfold hsNormSq at hnn ⊢
    rw [hct] at hnn
    rw [Matrix.conjTranspose_mul, hX.eq, hO.eq]
    have hexp :
        (O * X + X * O) * (X * O + O * X) =
          O * X * (X * O) + O * X * O * X + X * O * X * O + X * O * (O * X) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.mul_assoc]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add] at hnn
    have ht1 : (X * O * (O * X)).trace = (O * X * (X * O)).trace := by
      rw [Matrix.trace_mul_comm]
    have ht2 : (O * X * O * X).trace = (X * O * X * O).trace := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [ht1, ht2] at hnn
    simp only [Complex.add_re, Matrix.mul_assoc] at hnn ⊢
    linarith
  -- 3. hsNormSq (X * O) ≤ D * hsNormSq (Gp * (1 ⊗ O)) = D * Re Tr_d(Tr_D(Gp²) O²)
  have hhs_eq : hsNormSq (Gp * ((1 : Matrix B B ℂ) ⊗ₖ O)) =
      (partialTraceLeft (Gp * Gp) * (O * O)).trace.re := by
    let IO : Matrix (B × P) (B × P) ℂ := (1 : Matrix B B ℂ) ⊗ₖ O
    unfold hsNormSq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hO.eq, hGp.eq, trace_partialTraceLeft_mul]
    congr 1
    calc
      (IO * Gp * (Gp * IO)).trace
          = (IO * ((Gp * Gp) * IO)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Gp * Gp) * IO * IO).trace := by rw [Matrix.trace_mul_comm]
      _ = (Gp * Gp * (IO * IO)).trace := by simp only [Matrix.mul_assoc]
      _ = (Gp * Gp * ((1 : Matrix B B ℂ) ⊗ₖ (O * O))).trace := by
            dsimp only [IO]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hpt_le : hsNormSq (X * O) ≤ (Fintype.card B : ℝ) * (partialTraceLeft (Gp * Gp) * (O * O)).trace.re := by
    rw [← hhs_eq]
    exact hsNormSq_partialTraceLeft_mul_le Gp O
  -- 4. hsNormSq (Gp * (1 ⊗ O)) ≤ ‖G‖² * D * Re Tr(O²)
  have hterm_le :
      (partialTraceLeft (Gp * Gp) * (O * O)).trace.re ≤
        ‖G‖ ^ 2 * (Fintype.card B : ℝ) * (O * O).trace.re := by
    rw [← hhs_eq]
    have h1 := hsNormSq_mul_le_opNorm_sq_mul Gp ((1 : Matrix B B ℂ) ⊗ₖ O)
    rw [hsNormSq_kronecker_one_left] at h1
    have hhsO : hsNormSq O = (O * O).trace.re := by unfold hsNormSq; rw [hO.eq]
    rw [hhsO] at h1
    have hGp_le : ‖Gp‖ ^ 2 ≤ ‖G‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg Gp) (norm_nonneg G)).mpr (l2_opNorm_unitary_conj_le Uplus G)
    have hnn : 0 ≤ (Fintype.card B : ℝ) * (O * O).trace.re := by
      rw [← hhsO]; exact mul_nonneg (Nat.cast_nonneg _) (hsNormSq_nonneg O)
    have h2 := mul_le_mul_of_nonneg_right hGp_le hnn
    linarith
  unfold mpsC6Integrand
  dsimp only
  have hD_nn : (0 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
  constructor
  · linarith
  · calc
      2 * ((Fintype.card B : ℝ) * (partialTraceLeft (Gp * Gp) * (O * O)).trace.re -
          ((X * O) * (X * O)).trace.re)
          ≤ 2 * ((Fintype.card B : ℝ) * (partialTraceLeft (Gp * Gp) * (O * O)).trace.re +
              (Fintype.card B : ℝ) * (partialTraceLeft (Gp * Gp) * (O * O)).trace.re) := by linarith
      _ = 4 * (Fintype.card B : ℝ) * (partialTraceLeft (Gp * Gp) * (O * O)).trace.re := by ring
      _ ≤ 4 * (Fintype.card B : ℝ) * (‖G‖ ^ 2 * (Fintype.card B : ℝ) * (O * O).trace.re) := by
            have := mul_le_mul_of_nonneg_left hterm_le (by positivity : (0 : ℝ) ≤ 4 * (Fintype.card B : ℝ))
            exact this
      _ = 4 * (Fintype.card B : ℝ) ^ 2 * ‖G‖ ^ 2 * (O * O).trace.re := by ring

/-! ### Exact 2-design integration of the differentiated site `U_-` and `U_+` -/

/-- Column-side tensor `Φ(U_+, G, O)` remaining after integrating a 2-design `U_-` out of
`mpsDerivTransfer ⊗ mpsDerivTransfer`. -/
def derivRightKernel (Uplus : Matrix.unitaryGroup (B × P) ℂ)
    (G : Matrix (B × P) (B × P) ℂ) (O : Matrix P P ℂ) :
    ((B × B) × (B × B)) → ℂ :=
  let Gp := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  let Gp2 := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (G * G) * (Uplus : Matrix (B × P) (B × P) ℂ)
  fun ((b₁, b₂), (b₃, b₄)) =>
    ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
      O p₁ q₁ * O p₂ q₂ *
        (-2 * Gp (b₄, q₂) (b₁, p₁) * Gp (b₂, q₁) (b₃, p₂) +
          Gp2 (b₄, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, q₁) (b₃, p₂) +
          (1 : Matrix (B × P) (B × P) ℂ) (b₄, q₂) (b₁, p₁) * Gp2 (b₂, q₁) (b₃, p₂))

/-- Row-side tensor `Ψ(U_-, G)` remaining after integrating a 2-design `U_+` out of
`mpsDerivTransfer ⊗ mpsDerivTransfer`. -/
def derivLeftKernel (Uminus : Matrix.unitaryGroup (B × P) ℂ)
    (G : Matrix (B × P) (B × P) ℂ) (p₀ : P) :
    ((B × B) × (B × B)) → ℂ :=
  let Gm := (Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ
  let Gm2 := (Uminus : Matrix (B × P) (B × P) ℂ) * (G * G) * (Uminus : Matrix (B × P) (B × P) ℂ)ᴴ
  fun ((a₁, a₂), (a₃, a₄)) =>
    -2 * Gm (a₁, p₀) (a₄, p₀) * Gm (a₃, p₀) (a₂, p₀) +
      Gm2 (a₁, p₀) (a₄, p₀) * (if a₃ = a₂ then (1 : ℂ) else 0) +
      (if a₁ = a₄ then (1 : ℂ) else 0) * Gm2 (a₃, p₀) (a₂, p₀)

/-- Integrating `U_-` over any unitary 2-design yields the exact rank-1-on-left formula
`(-1/(Dd q) * v_S(x) + 1/q * v_A(x)) * derivRightKernel U_+ G O y` (Eqs. F.8, F.14). -/
theorem integral_derivTwoCopy_Uminus_eq
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (hMoment₂ : MatchesSecondMomentMeasure μMinus)
    (Uplus : Matrix.unitaryGroup (B × P) ℂ)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (p₀ : P) (O : Matrix P P ℂ) (x y : (B × B) × (B × B)) :
    (∫ Uminus,
      (mpsDerivTransfer Uminus Uplus G p₀ O ⊗ₖ mpsDerivTransfer Uminus Uplus G p₀ O) x y ∂μMinus) =
      let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      let q : ℂ := Dd ^ 2 - 1
      (-(1 / (Dd * q)) * basisVec 0 x + (1 / q) * basisVec 1 x) *
        derivRightKernel Uplus G O y := by
  rcases x with ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩
  rcases y with ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩
  let Up : Matrix (B × P) (B × P) ℂ := Uplus
  let GUp : Matrix (B × P) (B × P) ℂ := G * Up
  have hexpand (Uminus : Matrix.unitaryGroup (B × P) ℂ) :
      (mpsDerivTransfer Uminus Uplus G p₀ O ⊗ₖ mpsDerivTransfer Uminus Uplus G p₀ O)
        ((a₁, a₂), (a₃, a₄)) ((b₁, b₂), (b₃, b₄)) =
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          (O p₁ q₁ * O p₂ q₂ *
            (-GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) -
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)))) *
          (((Uminus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uminus : Matrix (B × P) (B × P) ℂ)) ((a₁, p₀), (a₃, p₀)) (z₁, z₃) *
            star (((Uminus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uminus : Matrix (B × P) (B × P) ℂ)) ((a₂, p₀), (a₄, p₀)) (z₂, z₄))) := by
    have hmul_gup : (Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus : Matrix (B × P) (B × P) ℂ) =
        (Uminus : Matrix (B × P) (B × P) ℂ) * GUp := by
      dsimp only [GUp, Up]; rw [Matrix.mul_assoc]
    have hmul_up : (Uminus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ) =
        (Uminus : Matrix (B × P) (B × P) ℂ) * Up := rfl
    simp only [Matrix.kroneckerMap_apply, mpsDerivTransfer, Matrix.of_apply, hmul_gup, hmul_up]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    simp only [Matrix.mul_apply, star_sum, star_mul']
    have hA (s₁ s₂ t₁ t₂ : B × P → ℂ) :
        (-Complex.I) * (∑ z₁, s₁ z₁) * (∑ z₂, t₁ z₂) +
          Complex.I * (∑ z₁, s₂ z₁) * (∑ z₂, t₂ z₂) =
        ∑ z₁, ∑ z₂, ((-Complex.I) * s₁ z₁ * t₁ z₂ + Complex.I * s₂ z₁ * t₂ z₂) := by
      have h1 (c : ℂ) (s t : B × P → ℂ) :
          c * (∑ z₁, s z₁) * (∑ z₂, t z₂) = ∑ z₁, ∑ z₂, c * s z₁ * t z₂ := by
        rw [Finset.mul_sum Finset.univ s c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_sum]
      rw [h1, h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [← Finset.sum_add_distrib]
    have hinner :
        O p₁ q₁ *
          ((-Complex.I) * (∑ z₁, (Uminus : Matrix (B × P) (B × P) ℂ) (a₁, p₀) z₁ * GUp z₁ (b₁, p₁)) *
              (∑ z₂, star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₂, p₀) z₂) * star (Up z₂ (b₂, q₁))) +
            Complex.I * (∑ z₁, (Uminus : Matrix (B × P) (B × P) ℂ) (a₁, p₀) z₁ * Up z₁ (b₁, p₁)) *
              (∑ z₂, star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₂, p₀) z₂) * star (GUp z₂ (b₂, q₁)))) *
        (O p₂ q₂ *
          ((-Complex.I) * (∑ z₃, (Uminus : Matrix (B × P) (B × P) ℂ) (a₃, p₀) z₃ * GUp z₃ (b₃, p₂)) *
              (∑ z₄, star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₄, p₀) z₄) * star (Up z₄ (b₄, q₂))) +
            Complex.I * (∑ z₃, (Uminus : Matrix (B × P) (B × P) ℂ) (a₃, p₀) z₃ * Up z₃ (b₃, p₂)) *
              (∑ z₄, star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₄, p₀) z₄) * star (GUp z₄ (b₄, q₂))))) =
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          O p₁ q₁ * O p₂ q₂ *
            (-GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) -
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂))) *
          ((Uminus : Matrix (B × P) (B × P) ℂ) (a₁, p₀) z₁ * (Uminus : Matrix (B × P) (B × P) ℂ) (a₃, p₀) z₃ *
            (star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₂, p₀) z₂) * star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₄, p₀) z₄))) := by
      rw [hA, hA]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₃ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₄ _ => ?_
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        (O p₁ q₁ * O p₂ q₂ *
          ((Uminus : Matrix (B × P) (B × P) ℂ) (a₁, p₀) z₁ * (Uminus : Matrix (B × P) (B × P) ℂ) (a₃, p₀) z₃ *
            (star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₂, p₀) z₂) * star ((Uminus : Matrix (B × P) (B × P) ℂ) (a₄, p₀) z₄))) *
          (GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) - Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁))) *
          (GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) - Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)))) * hI2
    exact hinner
  simp_rw [hexpand]
  -- Integrate termwise using MatchesSecondMomentMeasure μMinus
  have hInt8 (p₁ q₁ p₂ q₂ : P) (z₁ z₂ z₃ z₄ : B × P) :
      Integrable (fun Uminus : Matrix.unitaryGroup (B × P) ℂ =>
        (O p₁ q₁ * O p₂ q₂ *
          (-GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) -
            Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
            GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
            Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)))) *
        (((Uminus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uminus : Matrix (B × P) (B × P) ℂ)) ((a₁, p₀), (a₃, p₀)) (z₁, z₃) *
          star (((Uminus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uminus : Matrix (B × P) (B × P) ℂ)) ((a₂, p₀), (a₄, p₀)) (z₂, z₄)))) μMinus :=
    (hMoment₂.2 ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀)) (z₁, z₃) (z₂, z₄)).1.const_mul _
  -- Pull integral inside all 8 finite sums
  have hpull :
      (∫ Uminus, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          (O p₁ q₁ * O p₂ q₂ *
            (-GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) -
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)))) *
          (((Uminus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uminus : Matrix (B × P) (B × P) ℂ)) ((a₁, p₀), (a₃, p₀)) (z₁, z₃) *
            star (((Uminus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uminus : Matrix (B × P) (B × P) ℂ)) ((a₂, p₀), (a₄, p₀)) (z₂, z₄))) ∂μMinus) =
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          (O p₁ q₁ * O p₂ q₂ *
            (-GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) -
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
              Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)))) *
          haarSecondEntry ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀)) (z₁, z₃) (z₂, z₄) := by
    rw [integral_finsetSum _ fun p₁ _ => integrable_finsetSum _ fun q₁ _ =>
      integrable_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun q₂ _ =>
        integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
          integrable_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun p₂ _ =>
      integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun z₁ _ =>
        integrable_finsetSum _ fun z₂ _ => integrable_finsetSum _ fun z₃ _ =>
          integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [integral_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun q₂ _ =>
      integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
        integrable_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [integral_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ => integrable_finsetSum _ fun z₃ _ =>
        integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [integral_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      integrable_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [integral_finsetSum _ fun z₂ _ => integrable_finsetSum _ fun z₃ _ =>
      integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [integral_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₃ _ => ?_
    rw [integral_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₄ _ => ?_
    rw [integral_const_mul, (hMoment₂.2 _ _ _ _).2]
  rw [hpull]
  -- Evaluate the z₁,z₂,z₃,z₄ contractions for 1 (vanishes!) and copySwap (gives derivRightKernel!)
  have h1_row : (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
      ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀)) = basisVec 0 ((a₁, a₂), (a₃, a₄)) := by
    simp [Matrix.one_apply, basisVec]
  have hS_row : (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
      ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀)) = basisVec 1 ((a₁, a₂), (a₃, a₄)) := by
    simp [copySwap, basisVec]
  have hGp_pair (c₁ c₂ : B × P) :
      (∑ z : B × P, GUp z c₁ * star (Up z c₂)) = (Upᴴ * G * Up) c₂ c₁ ∧
      (∑ z : B × P, Up z c₁ * star (GUp z c₂)) = (Upᴴ * G * Up) c₂ c₁ ∧
      (∑ z : B × P, GUp z c₁ * star (GUp z c₂)) = (Upᴴ * (G * G) * Up) c₂ c₁ ∧
      (∑ z : B × P, Up z c₁ * star (Up z c₂)) = (1 : Matrix (B × P) (B × P) ℂ) c₂ c₁ := by
    have hU : Upᴴ * Up = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp Uplus.property
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hEq : Upᴴ * G * Up = Upᴴ * GUp := by dsimp only [GUp]; rw [Matrix.mul_assoc]
      rw [hEq, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun z _ => by ring
    · have hEq : Upᴴ * G * Up = GUpᴴ * Up := by
        dsimp only [GUp]; rw [Matrix.conjTranspose_mul, hG.eq]
      rw [hEq, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun z _ => by ring
    · have hEq : Upᴴ * (G * G) * Up = GUpᴴ * GUp := by
        dsimp only [GUp]; rw [Matrix.conjTranspose_mul, hG.eq]; simp only [Matrix.mul_assoc]
      rw [hEq, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun z _ => by ring
    · rw [← hU, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun z _ => by ring
  -- Inner sum for fixed p₁, q₁, p₂, q₂
  have hinner_eval (p₁ q₁ p₂ q₂ : P) :
      (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
        (O p₁ q₁ * O p₂ q₂ *
          (-GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) -
            Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
            GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
            Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)))) *
        haarSecondEntry ((a₁, p₀), (a₃, p₀)) ((a₂, p₀), (a₄, p₀)) (z₁, z₃) (z₂, z₄)) =
      let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      let q : ℂ := Dd ^ 2 - 1
      (-(1 / (Dd * q)) * basisVec 0 ((a₁, a₂), (a₃, a₄)) +
        (1 / q) * basisVec 1 ((a₁, a₂), (a₃, a₄))) *
        (O p₁ q₁ * O p₂ q₂ *
          (-2 * (Upᴴ * G * Up) (b₄, q₂) (b₁, p₁) * (Upᴴ * G * Up) (b₂, q₁) (b₃, p₂) +
            (Upᴴ * (G * G) * Up) (b₄, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, q₁) (b₃, p₂) +
            (1 : Matrix (B × P) (B × P) ℂ) (b₄, q₂) (b₁, p₁) * (Upᴴ * (G * G) * Up) (b₂, q₁) (b₃, p₂))) := by
    let F (z₁ z₂ z₃ z₄ : B × P) : ℂ :=
      -GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂)) -
        Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
        GUp z₁ (b₁, p₁) * star (Up z₂ (b₂, q₁)) * Up z₃ (b₃, p₂) * star (GUp z₄ (b₄, q₂)) +
        Up z₁ (b₁, p₁) * star (GUp z₂ (b₂, q₁)) * GUp z₃ (b₃, p₂) * star (Up z₄ (b₄, q₂))
    have hF1 :
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          F z₁ z₂ z₃ z₄ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) = 0 := by
      have hcoll :
          (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
            F z₁ z₂ z₃ z₄ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) =
          ∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₁ z₃ z₃ := by
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_eq_single z₁]
        · refine Finset.sum_congr rfl fun z₃ _ => ?_
          rw [Finset.sum_eq_single z₃]
          · simp [Matrix.one_apply_eq]
          · intro z₄ _ h; simp [h.symm]
          · intro h; exact absurd (Finset.mem_univ z₃) h
        · intro z₂ _ h
          refine Finset.sum_eq_zero fun z₃ _ => Finset.sum_eq_zero fun z₄ _ => ?_
          simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ z₁) h
      rw [hcoll]
      have hfactor :
          (∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₁ z₃ z₃) =
          -((∑ z₁, GUp z₁ (b₁, p₁) * star (Up z₁ (b₂, q₁))) *
              (∑ z₃, GUp z₃ (b₃, p₂) * star (Up z₃ (b₄, q₂)))) -
          ((∑ z₁, Up z₁ (b₁, p₁) * star (GUp z₁ (b₂, q₁))) *
              (∑ z₃, Up z₃ (b₃, p₂) * star (GUp z₃ (b₄, q₂)))) +
          ((∑ z₁, GUp z₁ (b₁, p₁) * star (Up z₁ (b₂, q₁))) *
              (∑ z₃, Up z₃ (b₃, p₂) * star (GUp z₃ (b₄, q₂)))) +
          ((∑ z₁, Up z₁ (b₁, p₁) * star (GUp z₁ (b₂, q₁))) *
              (∑ z₃, GUp z₃ (b₃, p₂) * star (Up z₃ (b₄, q₂)))) := by
        simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have h1 : ∀ (a b c d : B × P → ℂ),
            (∑ z₁, ∑ z₃, a z₁ * b z₁ * c z₃ * d z₃) =
              ∑ z₁, ∑ z₃, a z₁ * b z₁ * (c z₃ * d z₃) := fun _ _ _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hneg : ∀ (a b c d : B × P → ℂ),
            (∑ z₁, ∑ z₃, -a z₁ * b z₁ * c z₃ * d z₃) =
              -(∑ z₁, ∑ z₃, a z₁ * b z₁ * (c z₃ * d z₃)) := fun _ _ _ _ => by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg, h1, h1, h1]
      rw [hfactor, (hGp_pair (b₁, p₁) (b₂, q₁)).1, (hGp_pair (b₁, p₁) (b₂, q₁)).2.1,
        (hGp_pair (b₃, p₂) (b₄, q₂)).1, (hGp_pair (b₃, p₂) (b₄, q₂)).2.1]
      ring
    have hFS :
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          F z₁ z₂ z₃ z₄ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) =
        -2 * (Upᴴ * G * Up) (b₄, q₂) (b₁, p₁) * (Upᴴ * G * Up) (b₂, q₁) (b₃, p₂) +
          (Upᴴ * (G * G) * Up) (b₄, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, q₁) (b₃, p₂) +
          (1 : Matrix (B × P) (B × P) ℂ) (b₄, q₂) (b₁, p₁) * (Upᴴ * (G * G) * Up) (b₂, q₁) (b₃, p₂) := by
      have hcoll :
          (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
            F z₁ z₂ z₃ z₄ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) =
          ∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₃ z₃ z₁ := by
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₃ _ => ?_
        rw [Finset.sum_eq_single z₃]
        · rw [Finset.sum_eq_single z₁]
          · simp [copySwap]
          · intro z₄ _ h; simp [copySwap, h.symm]
          · intro h; exact absurd (Finset.mem_univ z₁) h
        · intro z₂ _ h
          refine Finset.sum_eq_zero fun z₄ _ => ?_
          simp [copySwap, h.symm]
        · intro h; exact absurd (Finset.mem_univ z₃) h
      rw [hcoll]
      have hfactor :
          (∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₃ z₃ z₁) =
          -((∑ z₁, GUp z₁ (b₁, p₁) * star (Up z₁ (b₄, q₂))) *
              (∑ z₃, GUp z₃ (b₃, p₂) * star (Up z₃ (b₂, q₁)))) -
          ((∑ z₁, Up z₁ (b₁, p₁) * star (GUp z₁ (b₄, q₂))) *
              (∑ z₃, Up z₃ (b₃, p₂) * star (GUp z₃ (b₂, q₁)))) +
          ((∑ z₁, GUp z₁ (b₁, p₁) * star (GUp z₁ (b₄, q₂))) *
              (∑ z₃, Up z₃ (b₃, p₂) * star (Up z₃ (b₂, q₁)))) +
          ((∑ z₁, Up z₁ (b₁, p₁) * star (Up z₁ (b₄, q₂))) *
              (∑ z₃, GUp z₃ (b₃, p₂) * star (GUp z₃ (b₂, q₁)))) := by
        simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have h1 : ∀ (a b c d : B × P → ℂ),
            (∑ z₁, ∑ z₃, a z₁ * b z₃ * c z₃ * d z₁) =
              ∑ z₁, ∑ z₃, a z₁ * d z₁ * (c z₃ * b z₃) := fun _ _ _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hneg : ∀ (a b c d : B × P → ℂ),
            (∑ z₁, ∑ z₃, -a z₁ * b z₃ * c z₃ * d z₁) =
              -(∑ z₁, ∑ z₃, a z₁ * d z₁ * (c z₃ * b z₃)) := fun _ _ _ _ => by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg, h1, h1, h1]
      rw [hfactor, (hGp_pair (b₁, p₁) (b₄, q₂)).1, (hGp_pair (b₁, p₁) (b₄, q₂)).2.1,
        (hGp_pair (b₁, p₁) (b₄, q₂)).2.2.1, (hGp_pair (b₁, p₁) (b₄, q₂)).2.2.2,
        (hGp_pair (b₃, p₂) (b₂, q₁)).1, (hGp_pair (b₃, p₂) (b₂, q₁)).2.1,
        (hGp_pair (b₃, p₂) (b₂, q₁)).2.2.1, (hGp_pair (b₃, p₂) (b₂, q₁)).2.2.2]
      ring
    unfold haarSecondEntry
    rw [h1_row, hS_row, Fintype.card_prod, Nat.cast_mul]
    set Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
    set q : ℂ := Dd ^ 2 - 1
    set v0 := basisVec 0 ((a₁, a₂), (a₃, a₄))
    set v1 := basisVec 1 ((a₁, a₂), (a₃, a₄))
    have hsplit :
        (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          O p₁ q₁ * O p₂ q₂ * F z₁ z₂ z₃ z₄ *
            ((v0 * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) +
                v1 * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) / q -
              (v0 * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) +
                v1 * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) / (Dd * q))) =
        O p₁ q₁ * O p₂ q₂ *
          (((1 / q) * v0 - (1 / (Dd * q)) * v1) *
              (∑ z₁, ∑ z₂, ∑ z₃, ∑ z₄, F z₁ z₂ z₃ z₄ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) +
            (-(1 / (Dd * q)) * v0 + (1 / q) * v1) *
              (∑ z₁, ∑ z₂, ∑ z₃, ∑ z₄, F z₁ z₂ z₃ z₄ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄))) := by
      rw [mul_add]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₃ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₄ _ => by ring
    change ∑ z₁, ∑ z₂, ∑ z₃, ∑ z₄,
      O p₁ q₁ * O p₂ q₂ * F z₁ z₂ z₃ z₄ * _ = _
    rw [hsplit, hF1, hFS, mul_zero, zero_add]
    ring
  simp_rw [hinner_eval]
  dsimp only [Up, derivRightKernel]
  simp only [← Finset.mul_sum]

/-- Right contraction of `derivRightKernel` against `basisVec 0` (`S`) and `basisVec 1` (`A`)
for identity observable (`O = 1`): gives `0` and `mpsC1Integrand G U_+` (Eqs. H.21–H.22). -/
theorem sum_derivRightKernel_one_mul_basisVec (Uplus : Matrix.unitaryGroup (B × P) ℂ)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) :
    (∑ y : (B × B) × (B × B), derivRightKernel Uplus G (1 : Matrix P P ℂ) y * basisVec 0 y) = 0 ∧
    (∑ y : (B × B) × (B × B), derivRightKernel Uplus G (1 : Matrix P P ℂ) y * basisVec 1 y) =
      ((mpsC1Integrand G Uplus : ℝ) : ℂ) := by
  let Gp : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  let Gp2 : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (G * G) * (Uplus : Matrix (B × P) (B × P) ℂ)
  have hU : (Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp Uplus.property
  have hGp_herm : Gp.IsHermitian := by
    change ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG.eq, ← Matrix.mul_assoc]
  have hGp2_eq : Gp * Gp = Gp2 := by
    dsimp only [Gp, Gp2]
    calc
      (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ) *
          ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))
          = (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * ((Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ) *
              G * (Uplus : Matrix (B × P) (B × P) ℂ) := by simp only [Matrix.mul_assoc]
      _ = (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (G * G) * (Uplus : Matrix (B × P) (B × P) ℂ) := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_Gp2 : Gp2.trace = (G * G).trace := by
    dsimp only [Gp2]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hkern_one (b₁ b₂ b₃ b₄ : B) :
      derivRightKernel Uplus G (1 : Matrix P P ℂ) ((b₁, b₂), (b₃, b₄)) =
      ∑ p₁ : P, ∑ p₂ : P,
        (-2 * Gp (b₄, p₂) (b₁, p₁) * Gp (b₂, p₁) (b₃, p₂) +
          Gp2 (b₄, p₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, p₁) (b₃, p₂) +
          (1 : Matrix (B × P) (B × P) ℂ) (b₄, p₂) (b₁, p₁) * Gp2 (b₂, p₁) (b₃, p₂)) := by
    unfold derivRightKernel
    dsimp only
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single p₁]
    · refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_eq_single p₂]
      · simp [Gp, Gp2]
      · intro q₂ _ h; simp [Matrix.one_apply_ne h.symm]
      · intro h; exact absurd (Finset.mem_univ p₂) h
    · intro q₁ _ h
      refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      simp [Matrix.one_apply_ne h.symm]
    · intro h; exact absurd (Finset.mem_univ p₁) h
  constructor
  · simp only [Fintype.sum_prod_type, hkern_one, basisVec]
    have hcoll :
        (∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B, ∑ b₄ : B,
          (∑ p₁ : P, ∑ p₂ : P,
            (-2 * Gp (b₄, p₂) (b₁, p₁) * Gp (b₂, p₁) (b₃, p₂) +
              Gp2 (b₄, p₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, p₁) (b₃, p₂) +
              (1 : Matrix (B × P) (B × P) ℂ) (b₄, p₂) (b₁, p₁) * Gp2 (b₂, p₁) (b₃, p₂))) *
          (if b₁ = b₂ ∧ b₃ = b₄ then (1 : ℂ) else 0)) =
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          (-2 * Gp (b₃, p₂) (b₁, p₁) * Gp (b₁, p₁) (b₃, p₂) +
            Gp2 (b₃, p₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₁, p₁) (b₃, p₂) +
            (1 : Matrix (B × P) (B × P) ℂ) (b₃, p₂) (b₁, p₁) * Gp2 (b₁, p₁) (b₃, p₂)) := by
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [Finset.sum_eq_single b₃]
        · simp
        · intro b₄ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ b₃) h
      · intro b₂ _ h
        refine Finset.sum_eq_zero fun b₃ _ => Finset.sum_eq_zero fun b₄ _ => ?_
        simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    rw [hcoll]
    have hsum1 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          Gp (b₃, p₂) (b₁, p₁) * Gp (b₁, p₁) (b₃, p₂) = (Gp * Gp).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      trans ∑ b₃ : B, ∑ b₁ : B, ∑ p₂ : P, ∑ p₁ : P,
          Gp (b₃, p₂) (b₁, p₁) * Gp (b₁, p₁) (b₃, p₂)
      · refine Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [Finset.sum_comm]
    have hsum2 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          Gp2 (b₃, p₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₁, p₁) (b₃, p₂) = Gp2.trace := by
      have h1 : ∀ (b₁ b₃ : B) (p₁ p₂ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₁, p₁) (b₃, p₂) =
            if b₁ = b₃ ∧ p₁ = p₂ then 1 else 0 := fun _ _ _ _ => by simp [Matrix.one_apply]
      simp_rw [h1]
      trans ∑ b₁ : B, ∑ p₁ : P, Gp2 (b₁, p₁) (b₁, p₁)
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_eq_single p₁]
          · simp
          · intro p₂ _ h; simp [h.symm]
          · intro h; exact absurd (Finset.mem_univ p₁) h
        · intro b₃ _ h
          refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
          simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    have hsum3 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          (1 : Matrix (B × P) (B × P) ℂ) (b₃, p₂) (b₁, p₁) * Gp2 (b₁, p₁) (b₃, p₂) = Gp2.trace := by
      have h1 : ∀ (b₁ b₃ : B) (p₁ p₂ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₃, p₂) (b₁, p₁) =
            if b₃ = b₁ ∧ p₂ = p₁ then 1 else 0 := fun _ _ _ _ => by simp [Matrix.one_apply]
      simp_rw [h1]
      trans ∑ b₁ : B, ∑ p₁ : P, Gp2 (b₁, p₁) (b₁, p₁)
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_eq_single p₁]
          · simp
          · intro p₂ _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ p₁) h
        · intro b₃ _ h
          refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
          simp [h]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum1, hsum2, hsum3, hGp2_eq]
    ring
  · simp only [Fintype.sum_prod_type, hkern_one, basisVec]
    have hcoll :
        (∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B, ∑ b₄ : B,
          (∑ p₁ : P, ∑ p₂ : P,
            (-2 * Gp (b₄, p₂) (b₁, p₁) * Gp (b₂, p₁) (b₃, p₂) +
              Gp2 (b₄, p₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, p₁) (b₃, p₂) +
              (1 : Matrix (B × P) (B × P) ℂ) (b₄, p₂) (b₁, p₁) * Gp2 (b₂, p₁) (b₃, p₂))) *
          (if b₁ = b₄ ∧ b₃ = b₂ then (1 : ℂ) else 0)) =
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          (-2 * Gp (b₁, p₂) (b₁, p₁) * Gp (b₃, p₁) (b₃, p₂) +
            Gp2 (b₁, p₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₃, p₁) (b₃, p₂) +
            (1 : Matrix (B × P) (B × P) ℂ) (b₁, p₂) (b₁, p₁) * Gp2 (b₃, p₁) (b₃, p₂)) := by
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₃ _ => ?_
      rw [Finset.sum_eq_single b₃]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₄ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · intro b₂ _ h
        refine Finset.sum_eq_zero fun b₄ _ => ?_
        simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ b₃) h
    rw [hcoll]
    have hsum1 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          Gp (b₁, p₂) (b₁, p₁) * Gp (b₃, p₁) (b₃, p₂) =
        (partialTraceLeft Gp * partialTraceLeft Gp).trace := by
      trans ∑ bb : B × B, ∑ pp : P × P, Gp (bb.1, pp.2) (bb.1, pp.1) * Gp (bb.2, pp.1) (bb.2, pp.2)
      · simp only [Fintype.sum_prod_type]
      · rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft,
          Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => ?_
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    have hsum2 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          Gp2 (b₁, p₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₃, p₁) (b₃, p₂) =
        (Fintype.card B : ℂ) * Gp2.trace := by
      have h1 : ∀ (b₃ : B) (p₁ p₂ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₃, p₁) (b₃, p₂) =
            if p₁ = p₂ then 1 else 0 := fun _ _ _ => by simp [Matrix.one_apply]
      simp_rw [h1]
      trans ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, Gp2 (b₁, p₁) (b₁, p₁)
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₃ _ =>
          Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_eq_single p₁]
        · simp
        · intro p₂ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ p₁) h
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    have hsum3 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P,
          (1 : Matrix (B × P) (B × P) ℂ) (b₁, p₂) (b₁, p₁) * Gp2 (b₃, p₁) (b₃, p₂) =
        (Fintype.card B : ℂ) * Gp2.trace := by
      have h1 : ∀ (b₁ : B) (p₁ p₂ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₁, p₂) (b₁, p₁) =
            if p₂ = p₁ then 1 else 0 := fun _ _ _ => by simp [Matrix.one_apply]
      simp_rw [h1]
      trans ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, Gp2 (b₃, p₁) (b₃, p₁)
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₃ _ =>
          Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_eq_single p₁]
        · simp
        · intro p₂ _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ p₁) h
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum1, hsum2, hsum3, htr_Gp2]
    have hG2_real : (G * G).trace = ((G * G).trace.re : ℂ) := by
      have hH : (G * G).IsHermitian := by
        change (G * G)ᴴ = _; rw [Matrix.conjTranspose_mul, hG.eq]
      exact isHermitian_trace_eq_ofReal hH
    have hPT_real : (partialTraceLeft Gp * partialTraceLeft Gp).trace =
        ((partialTraceLeft Gp * partialTraceLeft Gp).trace.re : ℂ) := by
      have hH : (partialTraceLeft Gp * partialTraceLeft Gp).IsHermitian := by
        have hP := partialTraceLeft_isHermitian hGp_herm
        change (partialTraceLeft Gp * partialTraceLeft Gp)ᴴ = _
        rw [Matrix.conjTranspose_mul, hP.eq]
      exact isHermitian_trace_eq_ofReal hH
    unfold mpsC1Integrand
    dsimp only
    conv_lhs => rw [hG2_real, hPT_real]
    push_cast
    ring

private theorem sum_derivRightKernel_obs_mul_basisVec0 (Uplus : Matrix.unitaryGroup (B × P) ℂ)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    {O : Matrix P P ℂ} (hO : O.IsHermitian) :
    (∑ y : (B × B) × (B × B), derivRightKernel Uplus G O y * basisVec 0 y) =
      ((mpsC5Integrand O G Uplus : ℝ) : ℂ) := by
  let Gp : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  let Gp2 : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (G * G) * (Uplus : Matrix (B × P) (B × P) ℂ)
  let IO : Matrix (B × P) (B × P) ℂ := (1 : Matrix B B ℂ) ⊗ₖ O
  have hU1 : (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (Uplus : Matrix (B × P) (B × P) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp Uplus.property
  -- Contraction with basisVec 0 (S): gives C5
  · simp only [Fintype.sum_prod_type, derivRightKernel, basisVec]
    have hcoll :
        (∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B, ∑ b₄ : B,
          (∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
            O p₁ q₁ * O p₂ q₂ *
              (-2 * Gp (b₄, q₂) (b₁, p₁) * Gp (b₂, q₁) (b₃, p₂) +
                Gp2 (b₄, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, q₁) (b₃, p₂) +
                (1 : Matrix (B × P) (B × P) ℂ) (b₄, q₂) (b₁, p₁) * Gp2 (b₂, q₁) (b₃, p₂))) *
          (if b₁ = b₂ ∧ b₃ = b₄ then (1 : ℂ) else 0)) =
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (-2 * Gp (b₃, q₂) (b₁, p₁) * Gp (b₁, q₁) (b₃, p₂) +
              Gp2 (b₃, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₁) (b₃, p₂) +
              (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₂) (b₁, p₁) * Gp2 (b₁, q₁) (b₃, p₂)) := by
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [Finset.sum_eq_single b₃]
        · simp [Gp, Gp2]
        · intro b₄ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ b₃) h
      · intro b₂ _ h
        refine Finset.sum_eq_zero fun b₃ _ => Finset.sum_eq_zero fun b₄ _ => ?_
        simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    rw [hcoll]
    have hsum1 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (Gp (b₃, q₂) (b₁, p₁) * Gp (b₁, q₁) (b₃, p₂)) =
        (IO * Gp * IO * Gp).trace := by
      have hM (X : Matrix (B × P) (B × P) ℂ) (b₁ b₃ : B) (p q : P) :
          (IO * X) (b₁, p) (b₃, q) = ∑ r : P, O p r * X (b₁, r) (b₃, q) := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, IO, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single b₁]
        · refine Finset.sum_congr rfl fun r _ => by simp
        · intro b' _ hb'; refine Finset.sum_eq_zero fun r _ => by simp [hb'.symm]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      have htr : (IO * Gp * IO * Gp).trace = ((IO * Gp) * (IO * Gp)).trace := by
        simp only [Matrix.mul_assoc]
      rw [htr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, hM,
        Finset.sum_mul, Finset.mul_sum]
      trans ∑ b₁ : B, ∑ p₁ : P, ∑ b₃ : B, ∑ p₂ : P, ∑ q₁ : P, ∑ q₂ : P,
          O p₁ q₁ * Gp (b₁, q₁) (b₃, p₂) * (O p₂ q₂ * Gp (b₃, q₂) (b₁, p₁))
      · trans ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ p₂ : P, ∑ q₁ : P, ∑ q₂ : P,
            O p₁ q₁ * O p₂ q₂ * (Gp (b₃, q₂) (b₁, p₁) * Gp (b₁, q₁) (b₃, p₂))
        · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₃ _ =>
            Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun b₃ _ =>
            Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₁ _ =>
              Finset.sum_congr rfl fun q₂ _ => by ring
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun p₁ _ =>
          Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
    have hsum2 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (Gp2 (b₃, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₁) (b₃, p₂)) =
        (IO * Gp2 * IO).trace := by
      have h1 : ∀ (b₁ b₃ : B) (q₁ p₂ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₁) (b₃, p₂) =
            if b₁ = b₃ ∧ q₁ = p₂ then 1 else 0 := fun _ _ _ _ => by simp [Matrix.one_apply]
      simp_rw [h1]
      have hlhs :
          (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
            O p₁ q₁ * O p₂ q₂ * (Gp2 (b₃, q₂) (b₁, p₁) * if b₁ = b₃ ∧ q₁ = p₂ then 1 else 0)) =
          ∑ b₁ : B, ∑ p₁ : P, ∑ q₂ : P, (O * O) p₁ q₂ * Gp2 (b₁, q₂) (b₁, p₁) := by
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          trans ∑ q₁ : P, ∑ q₂ : P, O p₁ q₁ * O q₁ q₂ * Gp2 (b₁, q₂) (b₁, p₁)
          · refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single q₁]
            · refine Finset.sum_congr rfl fun q₂ _ => by simp
            · intro p₂ _ h
              refine Finset.sum_eq_zero fun q₂ _ => by simp [h.symm]
            · intro h; exact absurd (Finset.mem_univ q₁) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
        · intro b₃ _ h
          refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun q₁ _ =>
            Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q₂ _ => by simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      rw [hlhs]
      have htr : (IO * Gp2 * IO).trace = (Gp2 * ((1 : Matrix B B ℂ) ⊗ₖ (O * O))).trace := by
        calc
          (IO * Gp2 * IO).trace = (IO * (IO * Gp2)).trace := by rw [Matrix.trace_mul_comm]
          _ = ((IO * IO) * Gp2).trace := by rw [Matrix.mul_assoc]
          _ = (Gp2 * (IO * IO)).trace := by rw [Matrix.trace_mul_comm]
          _ = (Gp2 * ((1 : Matrix B B ℂ) ⊗ₖ (O * O))).trace := by
            dsimp only [IO]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [htr, ← trace_partialTraceLeft_mul]
      let O2 : Matrix P P ℂ := O * O
      change ∑ b₁ : B, ∑ p₁ : P, ∑ q₂ : P, O2 p₁ q₂ * Gp2 (b₁, q₂) (b₁, p₁) =
        (partialTraceLeft Gp2 * O2).trace
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft,
        Matrix.of_apply, Finset.sum_mul]
      trans ∑ p₁ : P, ∑ q₂ : P, ∑ b₁ : B, Gp2 (b₁, q₂) (b₁, p₁) * O2 p₁ q₂
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun b₁ _ => by ring
      · exact Finset.sum_comm
    have hsum3 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            ((1 : Matrix (B × P) (B × P) ℂ) (b₃, q₂) (b₁, p₁) * Gp2 (b₁, q₁) (b₃, p₂)) =
        (IO * Gp2 * IO).trace := by
      have h1 : ∀ (b₁ b₃ : B) (q₂ p₁ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₂) (b₁, p₁) =
            if b₃ = b₁ ∧ q₂ = p₁ then 1 else 0 := fun _ _ _ _ => by simp [Matrix.one_apply]
      simp_rw [h1]
      have hlhs :
          (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
            O p₁ q₁ * O p₂ q₂ * ((if b₃ = b₁ ∧ q₂ = p₁ then 1 else 0) * Gp2 (b₁, q₁) (b₃, p₂))) =
          ∑ b₁ : B, ∑ p₂ : P, ∑ q₁ : P, (O * O) p₂ q₁ * Gp2 (b₁, q₁) (b₁, p₂) := by
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · trans ∑ p₂ : P, ∑ q₁ : P, ∑ p₁ : P, O p₂ p₁ * O p₁ q₁ * Gp2 (b₁, q₁) (b₁, p₂)
          · trans ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, O p₁ q₁ * O p₂ p₁ * Gp2 (b₁, q₁) (b₁, p₂)
            · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
                Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_eq_single p₁]
              · simp only [true_and, ↓reduceIte, one_mul]
              · intro q₂ _ h; simp [h]
              · intro h; exact absurd (Finset.mem_univ p₁) h
            · rw [Finset.sum_comm]
              trans ∑ q₁ : P, ∑ p₂ : P, ∑ p₁ : P, O p₁ q₁ * O p₂ p₁ * Gp2 (b₁, q₁) (b₁, p₂)
              · refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₁ _ =>
                  Finset.sum_congr rfl fun p₁ _ => by ring
          · refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
        · intro b₃ _ h
          refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun q₁ _ =>
            Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q₂ _ => by simp [h]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      rw [hlhs]
      have htr : (IO * Gp2 * IO).trace = (Gp2 * ((1 : Matrix B B ℂ) ⊗ₖ (O * O))).trace := by
        calc
          (IO * Gp2 * IO).trace = (IO * (IO * Gp2)).trace := by rw [Matrix.trace_mul_comm]
          _ = ((IO * IO) * Gp2).trace := by rw [Matrix.mul_assoc]
          _ = (Gp2 * (IO * IO)).trace := by rw [Matrix.trace_mul_comm]
          _ = (Gp2 * ((1 : Matrix B B ℂ) ⊗ₖ (O * O))).trace := by
            dsimp only [IO]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [htr, ← trace_partialTraceLeft_mul]
      let O2 : Matrix P P ℂ := O * O
      change ∑ b₁ : B, ∑ p₂ : P, ∑ q₁ : P, O2 p₂ q₁ * Gp2 (b₁, q₁) (b₁, p₂) =
        (partialTraceLeft Gp2 * O2).trace
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft,
        Matrix.of_apply, Finset.sum_mul]
      trans ∑ p₂ : P, ∑ q₁ : P, ∑ b₁ : B, Gp2 (b₁, q₁) (b₁, p₂) * O2 p₂ q₁
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun b₁ _ => by ring
      · exact Finset.sum_comm
    have hsplit :
        (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (-2 * Gp (b₃, q₂) (b₁, p₁) * Gp (b₁, q₁) (b₃, p₂) +
              Gp2 (b₃, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₁) (b₃, p₂) +
              (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₂) (b₁, p₁) * Gp2 (b₁, q₁) (b₃, p₂))) =
        (-2) * (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (Gp (b₃, q₂) (b₁, p₁) * Gp (b₁, q₁) (b₃, p₂))) +
        (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (Gp2 (b₃, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₁) (b₃, p₂))) +
        (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            ((1 : Matrix (B × P) (B × P) ℂ) (b₃, q₂) (b₁, p₁) * Gp2 (b₁, q₁) (b₃, p₂))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₃ _ =>
        Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => by ring
    rw [hsplit, hsum1, hsum2, hsum3]
    have hσ_eq : (mpsSigma O Uplus * G * (G * mpsSigma O Uplus - mpsSigma O Uplus * G)).trace =
        (IO * Gp2 * IO).trace - (IO * Gp * IO * Gp).trace := by
      let Up : Matrix (B × P) (B × P) ℂ := Uplus
      have hU1' : Upᴴ * Up = 1 := hU1
      change (Up * IO * Upᴴ * G * (G * (Up * IO * Upᴴ) - Up * IO * Upᴴ * G)).trace = _
      rw [Matrix.mul_sub, Matrix.trace_sub]
      congr 1
      · calc
          (Up * IO * Upᴴ * G * (G * (Up * IO * Upᴴ))).trace
              = ((Up * IO * Upᴴ * G * G * Up * IO) * Upᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Upᴴ * (Up * IO * Upᴴ * G * G * Up * IO)).trace := by rw [Matrix.trace_mul_comm]
          _ = ((Upᴴ * Up) * IO * (Upᴴ * (G * G) * Up) * IO).trace := by simp only [Matrix.mul_assoc]
          _ = (IO * Gp2 * IO).trace := by rw [hU1', Matrix.one_mul]
      · calc
          (Up * IO * Upᴴ * G * (Up * IO * Upᴴ * G)).trace
              = (Up * (IO * Upᴴ * G * Up * IO * Upᴴ * G)).trace := by simp only [Matrix.mul_assoc]
          _ = (IO * Upᴴ * G * Up * IO * Upᴴ * G * Up).trace := by rw [Matrix.trace_mul_comm]
          _ = (IO * Gp * IO * Gp).trace := by dsimp only [Gp, Up]; simp only [Matrix.mul_assoc]
    have hreal : (mpsSigma O Uplus * G * (G * mpsSigma O Uplus - mpsSigma O Uplus * G)).trace =
        ((mpsSigma O Uplus * G * (G * mpsSigma O Uplus - mpsSigma O Uplus * G)).trace.re : ℂ) := by
      have hσ := mpsSigma_isHermitian hO Uplus
      have hstar : star (mpsSigma O Uplus * G * (G * mpsSigma O Uplus - mpsSigma O Uplus * G)).trace =
          (mpsSigma O Uplus * G * (G * mpsSigma O Uplus - mpsSigma O Uplus * G)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.mul_sub, Matrix.conjTranspose_sub,
          Matrix.trace_sub, Matrix.trace_sub]
        congr 1
        · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hσ.eq, hG.eq]
        · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hσ.eq, hG.eq,
            Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
      exact hstar.symm
    unfold mpsC5Integrand
    dsimp only
    push_cast
    rw [← hreal, hσ_eq]
    ring

private theorem sum_derivRightKernel_obs_mul_basisVec1 (Uplus : Matrix.unitaryGroup (B × P) ℂ)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    {O : Matrix P P ℂ} (hO : O.IsHermitian) :
    (∑ y : (B × B) × (B × B), derivRightKernel Uplus G O y * basisVec 1 y) =
      ((mpsC6Integrand O G Uplus : ℝ) : ℂ) := by
  let Gp : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ)
  let Gp2 : Matrix (B × P) (B × P) ℂ := (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (G * G) * (Uplus : Matrix (B × P) (B × P) ℂ)
  have hU2 : (Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp Uplus.property
  have hGp_herm : Gp.IsHermitian := by
    change ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG.eq, ← Matrix.mul_assoc]
  have hGp2_eq : Gp * Gp = Gp2 := by
    dsimp only [Gp, Gp2]
    calc
      (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ) *
          ((Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * (Uplus : Matrix (B × P) (B × P) ℂ))
          = (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * G * ((Uplus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ) *
              G * (Uplus : Matrix (B × P) (B × P) ℂ) := by simp only [Matrix.mul_assoc]
      _ = (Uplus : Matrix (B × P) (B × P) ℂ)ᴴ * (G * G) * (Uplus : Matrix (B × P) (B × P) ℂ) := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  -- Contraction with basisVec 1 (A): gives C6
  · simp only [Fintype.sum_prod_type, derivRightKernel, basisVec]
    have hcoll :
        (∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B, ∑ b₄ : B,
          (∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
            O p₁ q₁ * O p₂ q₂ *
              (-2 * Gp (b₄, q₂) (b₁, p₁) * Gp (b₂, q₁) (b₃, p₂) +
                Gp2 (b₄, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₂, q₁) (b₃, p₂) +
                (1 : Matrix (B × P) (B × P) ℂ) (b₄, q₂) (b₁, p₁) * Gp2 (b₂, q₁) (b₃, p₂))) *
          (if b₁ = b₄ ∧ b₃ = b₂ then (1 : ℂ) else 0)) =
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (-2 * Gp (b₁, q₂) (b₁, p₁) * Gp (b₃, q₁) (b₃, p₂) +
              Gp2 (b₁, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₁) (b₃, p₂) +
              (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₂) (b₁, p₁) * Gp2 (b₃, q₁) (b₃, p₂)) := by
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₃ _ => ?_
      rw [Finset.sum_eq_single b₃]
      · rw [Finset.sum_eq_single b₁]
        · simp only [and_self, ↓reduceIte, mul_one]
        · intro b₄ _ h; simp only [h.symm, false_and, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · intro b₂ _ h
        refine Finset.sum_eq_zero fun b₄ _ => by simp only [h.symm, and_false, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b₃) h
    rw [hcoll]
    have hsum1 :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (Gp (b₁, q₂) (b₁, p₁) * Gp (b₃, q₁) (b₃, p₂)) =
        ((partialTraceLeft Gp * O) * (partialTraceLeft Gp * O)).trace := by
      have h1 :
          (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
            O p₁ q₁ * O p₂ q₂ * (Gp (b₁, q₂) (b₁, p₁) * Gp (b₃, q₁) (b₃, p₂))) =
          ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
            O p₁ q₁ * O p₂ q₂ * (partialTraceLeft Gp q₂ p₁ * partialTraceLeft Gp q₁ p₂) := by
        trans ∑ bb : B × B, ∑ pq : (P × P) × (P × P),
            O pq.1.1 pq.1.2 * O pq.2.1 pq.2.2 *
              (Gp (bb.1, pq.2.2) (bb.1, pq.1.1) * Gp (bb.2, pq.1.2) (bb.2, pq.2.1))
        · simp only [Fintype.sum_prod_type]
        · rw [Finset.sum_comm]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
            Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
          simp only [partialTraceLeft, Matrix.of_apply]
          simp_rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
      rw [h1]
      let e : (P × P) × (P × P) ≃ (P × P) × (P × P) :=
        { toFun := fun ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩ => ⟨⟨q₂, q₁⟩, ⟨p₁, p₂⟩⟩
          invFun := fun ⟨⟨q₂, q₁⟩, ⟨p₁, p₂⟩⟩ => ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      trans ∑ z : (P × P) × (P × P),
          O z.2.1 z.1.2 * O z.2.2 z.1.1 * (partialTraceLeft Gp z.1.1 z.2.1 * partialTraceLeft Gp z.1.2 z.2.2)
      · rw [← e.sum_comp]
        simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₁ _ => ?_
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    have hsum2_gen (M : Matrix (B × P) (B × P) ℂ) :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (M (b₁, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₁) (b₃, p₂)) =
        (Fintype.card B : ℂ) * (partialTraceLeft M * (O * O)).trace := by
      have h1 : ∀ (b₃ : B) (q₁ p₂ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₁) (b₃, p₂) =
            if q₁ = p₂ then 1 else 0 := fun _ _ _ => by simp [Matrix.one_apply]
      trans ∑ b₁ : B, ∑ b₃ : B, ∑ q₂ : P, ∑ p₁ : P, M (b₁, q₂) (b₁, p₁) * (O * O) p₁ q₂
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₃ _ => ?_
        trans ∑ p₁ : P, ∑ q₂ : P, ∑ q₁ : P, O p₁ q₁ * O q₁ q₂ * M (b₁, q₂) (b₁, p₁)
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          trans ∑ q₁ : P, ∑ q₂ : P, O p₁ q₁ * O q₁ q₂ * M (b₁, q₂) (b₁, p₁)
          · refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single q₁]
            · refine Finset.sum_congr rfl fun q₂ _ => by rw [h1]; simp
            · intro p₂ _ h
              refine Finset.sum_eq_zero fun q₂ _ => by rw [h1]; simp only [h.symm, ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ q₁) h
          · exact Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ => by ring
      · have htr_aux (O2 : Matrix P P ℂ) :
            ∑ b₁ : B, ∑ q₂ : P, ∑ p₁ : P, M (b₁, q₂) (b₁, p₁) * O2 p₁ q₂ =
              (partialTraceLeft M * O2).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft,
            Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_comm
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [htr_aux (O * O)]
    have hsum2 := hsum2_gen Gp2
    have hsum3_gen (M : Matrix (B × P) (B × P) ℂ) :
        ∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            ((1 : Matrix (B × P) (B × P) ℂ) (b₁, q₂) (b₁, p₁) * M (b₃, q₁) (b₃, p₂)) =
        (Fintype.card B : ℂ) * (partialTraceLeft M * (O * O)).trace := by
      have h1 : ∀ (b₁ : B) (q₂ p₁ : P),
          (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₂) (b₁, p₁) =
            if q₂ = p₁ then 1 else 0 := fun _ _ _ => by simp [Matrix.one_apply]
      trans ∑ b₁ : B, ∑ b₃ : B, ∑ q₁ : P, ∑ p₂ : P, M (b₃, q₁) (b₃, p₂) * (O * O) p₂ q₁
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₃ _ => ?_
        trans ∑ q₁ : P, ∑ p₂ : P, ∑ p₁ : P, O p₂ p₁ * O p₁ q₁ * M (b₃, q₁) (b₃, p₂)
        · trans ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, O p₁ q₁ * O p₂ p₁ * M (b₃, q₁) (b₃, p₂)
          · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
              Finset.sum_congr rfl fun p₂ _ => ?_
            rw [Finset.sum_eq_single p₁]
            · rw [h1]; simp only [↓reduceIte, one_mul]
            · intro q₂ _ h; rw [h1]; simp only [h, ↓reduceIte, zero_mul, mul_zero]
            · intro h; exact absurd (Finset.mem_univ p₁) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => by ring
        · refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => by ring
      · have htr_aux (O2 : Matrix P P ℂ) :
            ∑ b₃ : B, ∑ q₁ : P, ∑ p₂ : P, M (b₃, q₁) (b₃, p₂) * O2 p₂ q₁ =
              (partialTraceLeft M * O2).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft,
            Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [htr_aux (O * O)]
    have hsum3 := hsum3_gen Gp2
    have hsplit :
        (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (-2 * Gp (b₁, q₂) (b₁, p₁) * Gp (b₃, q₁) (b₃, p₂) +
              Gp2 (b₁, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₁) (b₃, p₂) +
              (1 : Matrix (B × P) (B × P) ℂ) (b₁, q₂) (b₁, p₁) * Gp2 (b₃, q₁) (b₃, p₂))) =
        (-2) * (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (Gp (b₁, q₂) (b₁, p₁) * Gp (b₃, q₁) (b₃, p₂))) +
        (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            (Gp2 (b₁, q₂) (b₁, p₁) * (1 : Matrix (B × P) (B × P) ℂ) (b₃, q₁) (b₃, p₂))) +
        (∑ b₁ : B, ∑ b₃ : B, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ *
            ((1 : Matrix (B × P) (B × P) ℂ) (b₁, q₂) (b₁, p₁) * Gp2 (b₃, q₁) (b₃, p₂))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₃ _ =>
        Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => by ring
    rw [hsplit, hsum1, hsum2, hsum3, ← hGp2_eq]
    have hPT_herm : (partialTraceLeft Gp).IsHermitian := partialTraceLeft_isHermitian hGp_herm
    have hPT2_herm : (partialTraceLeft (Gp * Gp)).IsHermitian := by
      refine partialTraceLeft_isHermitian ?_
      change (Gp * Gp)ᴴ = _; rw [Matrix.conjTranspose_mul, hGp_herm.eq]
    have hO2_herm : (O * O).IsHermitian := by
      change (O * O)ᴴ = _; rw [Matrix.conjTranspose_mul, hO.eq]
    have hreal1 : (partialTraceLeft (Gp * Gp) * (O * O)).trace =
        ((partialTraceLeft (Gp * Gp) * (O * O)).trace.re : ℂ) := by
      have hstar : star (partialTraceLeft (Gp * Gp) * (O * O)).trace =
          (partialTraceLeft (Gp * Gp) * (O * O)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hPT2_herm.eq, hO2_herm.eq,
          Matrix.trace_mul_comm]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
      exact hstar.symm
    have hreal2 : ((partialTraceLeft Gp * O) * (partialTraceLeft Gp * O)).trace =
        (((partialTraceLeft Gp * O) * (partialTraceLeft Gp * O)).trace.re : ℂ) := by
      have hstar : star ((partialTraceLeft Gp * O) * (partialTraceLeft Gp * O)).trace =
          ((partialTraceLeft Gp * O) * (partialTraceLeft Gp * O)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hPT_herm.eq, hO.eq, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
      exact hstar.symm
    unfold mpsC6Integrand
    dsimp only
    conv_lhs => rw [hreal1, hreal2]
    push_cast
    ring

/-- Right contraction of `derivRightKernel` against `basisVec 0` (`S`) and `basisVec 1` (`A`)
for general Hermitian observable `O`: gives `mpsC5Integrand O G U_+` and
`mpsC6Integrand O G U_+` (Eqs. H.45–H.46). -/
theorem sum_derivRightKernel_obs_mul_basisVec (Uplus : Matrix.unitaryGroup (B × P) ℂ)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    {O : Matrix P P ℂ} (hO : O.IsHermitian) :
    (∑ y : (B × B) × (B × B), derivRightKernel Uplus G O y * basisVec 0 y) =
      ((mpsC5Integrand O G Uplus : ℝ) : ℂ) ∧
    (∑ y : (B × B) × (B × B), derivRightKernel Uplus G O y * basisVec 1 y) =
      ((mpsC6Integrand O G Uplus : ℝ) : ℂ) :=
  ⟨sum_derivRightKernel_obs_mul_basisVec0 Uplus hG hO,
   sum_derivRightKernel_obs_mul_basisVec1 Uplus hG hO⟩

/-- Integrating `U_+` over any unitary 2-design yields the exact rank-1-on-right formula
`derivLeftKernel U_- G p₀ x * (-((Tr O)² / (Dd q)) * v_S(y) + (Tr(O²) / q) * v_A(y))`
(Eqs. F.10, F.16–F.19). -/
theorem integral_derivTwoCopy_Uplus_eq
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (hMoment₂ : MatchesSecondMomentMeasure μPlus)
    (Uminus : Matrix.unitaryGroup (B × P) ℂ)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (p₀ : P) (O : Matrix P P ℂ) (x y : (B × B) × (B × B)) :
    (∫ Uplus,
      (mpsDerivTransfer Uminus Uplus G p₀ O ⊗ₖ mpsDerivTransfer Uminus Uplus G p₀ O) x y ∂μPlus) =
      let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      let q : ℂ := Dd ^ 2 - 1
      derivLeftKernel Uminus G p₀ x *
        (-(O.trace ^ 2 / (Dd * q)) * basisVec 0 y + ((O * O).trace / q) * basisVec 1 y) := by
  rcases x with ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩
  rcases y with ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩
  let Um : Matrix (B × P) (B × P) ℂ := Uminus
  let UmG : Matrix (B × P) (B × P) ℂ := Um * G
  have hexpand (Uplus : Matrix.unitaryGroup (B × P) ℂ) :
      (mpsDerivTransfer Uminus Uplus G p₀ O ⊗ₖ mpsDerivTransfer Uminus Uplus G p₀ O)
        ((a₁, a₂), (a₃, a₄)) ((b₁, b₂), (b₃, b₄)) =
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          (O p₁ q₁ * O p₂ q₂ *
            (-UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄) -
              Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
              UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
              Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄))) *
          (((Uplus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uplus : Matrix (B × P) (B × P) ℂ)) (z₁, z₃) ((b₁, p₁), (b₃, p₂)) *
            star (((Uplus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uplus : Matrix (B × P) (B × P) ℂ)) (z₂, z₄) ((b₂, q₁), (b₄, q₂)))) := by
    have hmul_umg : (Uminus : Matrix (B × P) (B × P) ℂ) * G * (Uplus : Matrix (B × P) (B × P) ℂ) =
        UmG * (Uplus : Matrix (B × P) (B × P) ℂ) := rfl
    have hmul_um : (Uminus : Matrix (B × P) (B × P) ℂ) * (Uplus : Matrix (B × P) (B × P) ℂ) =
        Um * (Uplus : Matrix (B × P) (B × P) ℂ) := rfl
    simp only [Matrix.kroneckerMap_apply, mpsDerivTransfer, Matrix.of_apply, hmul_umg, hmul_um]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    simp only [Matrix.mul_apply, star_sum, star_mul']
    have hA (s₁ s₂ t₁ t₂ : B × P → ℂ) :
        (-Complex.I) * (∑ z₁, s₁ z₁) * (∑ z₂, t₁ z₂) +
          Complex.I * (∑ z₁, s₂ z₁) * (∑ z₂, t₂ z₂) =
        ∑ z₁, ∑ z₂, ((-Complex.I) * s₁ z₁ * t₁ z₂ + Complex.I * s₂ z₁ * t₂ z₂) := by
      have h1 (c : ℂ) (s t : B × P → ℂ) :
          c * (∑ z₁, s z₁) * (∑ z₂, t z₂) = ∑ z₁, ∑ z₂, c * s z₁ * t z₂ := by
        rw [Finset.mul_sum Finset.univ s c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_sum]
      rw [h1, h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [← Finset.sum_add_distrib]
    change O p₁ q₁ *
      ((-Complex.I) * (∑ z₁, UmG (a₁, p₀) z₁ * (Uplus : Matrix (B × P) (B × P) ℂ) z₁ (b₁, p₁)) *
          (∑ z₂, star (Um (a₂, p₀) z₂) * star ((Uplus : Matrix (B × P) (B × P) ℂ) z₂ (b₂, q₁))) +
        Complex.I * (∑ z₁, Um (a₁, p₀) z₁ * (Uplus : Matrix (B × P) (B × P) ℂ) z₁ (b₁, p₁)) *
          (∑ z₂, star (UmG (a₂, p₀) z₂) * star ((Uplus : Matrix (B × P) (B × P) ℂ) z₂ (b₂, q₁)))) *
      (O p₂ q₂ *
        ((-Complex.I) * (∑ z₃, UmG (a₃, p₀) z₃ * (Uplus : Matrix (B × P) (B × P) ℂ) z₃ (b₃, p₂)) *
            (∑ z₄, star (Um (a₄, p₀) z₄) * star ((Uplus : Matrix (B × P) (B × P) ℂ) z₄ (b₄, q₂))) +
          Complex.I * (∑ z₃, Um (a₃, p₀) z₃ * (Uplus : Matrix (B × P) (B × P) ℂ) z₃ (b₃, p₂)) *
            (∑ z₄, star (UmG (a₄, p₀) z₄) * star ((Uplus : Matrix (B × P) (B × P) ℂ) z₄ (b₄, q₂))))) = _
    rw [hA, hA]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₃ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₄ _ => ?_
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (O p₁ q₁ * O p₂ q₂ *
        ((Uplus : Matrix (B × P) (B × P) ℂ) z₁ (b₁, p₁) * (Uplus : Matrix (B × P) (B × P) ℂ) z₃ (b₃, p₂) *
          (star ((Uplus : Matrix (B × P) (B × P) ℂ) z₂ (b₂, q₁)) * star ((Uplus : Matrix (B × P) (B × P) ℂ) z₄ (b₄, q₂)))) *
        (UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) - Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂)) *
        (UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄) - Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄))) * hI2
  simp_rw [hexpand]
  have hInt8 (p₁ q₁ p₂ q₂ : P) (z₁ z₂ z₃ z₄ : B × P) :
      Integrable (fun Uplus : Matrix.unitaryGroup (B × P) ℂ =>
        (O p₁ q₁ * O p₂ q₂ *
          (-UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄) -
            Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
            UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
            Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄))) *
        (((Uplus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uplus : Matrix (B × P) (B × P) ℂ)) (z₁, z₃) ((b₁, p₁), (b₃, p₂)) *
          star (((Uplus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uplus : Matrix (B × P) (B × P) ℂ)) (z₂, z₄) ((b₂, q₁), (b₄, q₂))))) μPlus :=
    (hMoment₂.2 (z₁, z₃) (z₂, z₄) ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂))).1.const_mul _
  have hpull :
      (∫ Uplus, ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          (O p₁ q₁ * O p₂ q₂ *
            (-UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄) -
              Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
              UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
              Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄))) *
          (((Uplus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uplus : Matrix (B × P) (B × P) ℂ)) (z₁, z₃) ((b₁, p₁), (b₃, p₂)) *
            star (((Uplus : Matrix (B × P) (B × P) ℂ) ⊗ₖ (Uplus : Matrix (B × P) (B × P) ℂ)) (z₂, z₄) ((b₂, q₁), (b₄, q₂)))) ∂μPlus) =
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          (O p₁ q₁ * O p₂ q₂ *
            (-UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄) -
              Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
              UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
              Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄))) *
          haarSecondEntry (z₁, z₃) (z₂, z₄) ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂)) := by
    rw [integral_finsetSum _ fun p₁ _ => integrable_finsetSum _ fun q₁ _ =>
      integrable_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun q₂ _ =>
        integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
          integrable_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun p₂ _ =>
      integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun z₁ _ =>
        integrable_finsetSum _ fun z₂ _ => integrable_finsetSum _ fun z₃ _ =>
          integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [integral_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun q₂ _ =>
      integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
        integrable_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [integral_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ => integrable_finsetSum _ fun z₃ _ =>
        integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [integral_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      integrable_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [integral_finsetSum _ fun z₂ _ => integrable_finsetSum _ fun z₃ _ =>
      integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [integral_finsetSum _ fun z₃ _ => integrable_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₃ _ => ?_
    rw [integral_finsetSum _ fun z₄ _ => hInt8 p₁ q₁ p₂ q₂ z₁ z₂ z₃ z₄]
    refine Finset.sum_congr rfl fun z₄ _ => ?_
    rw [integral_const_mul, (hMoment₂.2 _ _ _ _).2]
  rw [hpull]
  have hGm_pair (c₁ c₂ : B × P) :
      (∑ z : B × P, UmG c₁ z * star (Um c₂ z)) = (Um * G * Umᴴ) c₁ c₂ ∧
      (∑ z : B × P, Um c₁ z * star (UmG c₂ z)) = (Um * G * Umᴴ) c₁ c₂ ∧
      (∑ z : B × P, UmG c₁ z * star (UmG c₂ z)) = (Um * (G * G) * Umᴴ) c₁ c₂ ∧
      (∑ z : B × P, Um c₁ z * star (Um c₂ z)) = (1 : Matrix (B × P) (B × P) ℂ) c₁ c₂ := by
    have hU : Um * Umᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp Uminus.property
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UmG]
    · have hEq : Um * G * Umᴴ = Um * UmGᴴ := by
        dsimp only [UmG]; rw [Matrix.conjTranspose_mul, hG.eq, Matrix.mul_assoc]
      rw [hEq, Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]
    · have hEq : Um * (G * G) * Umᴴ = UmG * UmGᴴ := by
        dsimp only [UmG]; rw [Matrix.conjTranspose_mul, hG.eq]; simp only [Matrix.mul_assoc]
      rw [hEq, Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]
    · rw [← hU, Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]
  let F (z₁ z₂ z₃ z₄ : B × P) : ℂ :=
    -UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄) -
      Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
      UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₂) * Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₄) +
      Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₂) * UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₄)
  have hF1 :
      ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
        F z₁ z₂ z₃ z₄ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) = 0 := by
    have hcoll :
        (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          F z₁ z₂ z₃ z₄ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) =
        ∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₁ z₃ z₃ := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_eq_single z₁]
      · refine Finset.sum_congr rfl fun z₃ _ => ?_
        rw [Finset.sum_eq_single z₃]
        · simp [Matrix.one_apply_eq]
        · intro z₄ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ z₃) h
      · intro z₂ _ h
        refine Finset.sum_eq_zero fun z₃ _ => Finset.sum_eq_zero fun z₄ _ => ?_
        simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ z₁) h
    rw [hcoll]
    have hfactor :
        (∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₁ z₃ z₃) =
        -((∑ z₁, UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₁)) *
            (∑ z₃, UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₃))) -
        ((∑ z₁, Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₁)) *
            (∑ z₃, Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₃))) +
        ((∑ z₁, UmG (a₁, p₀) z₁ * star (Um (a₂, p₀) z₁)) *
            (∑ z₃, Um (a₃, p₀) z₃ * star (UmG (a₄, p₀) z₃))) +
        ((∑ z₁, Um (a₁, p₀) z₁ * star (UmG (a₂, p₀) z₁)) *
            (∑ z₃, UmG (a₃, p₀) z₃ * star (Um (a₄, p₀) z₃))) := by
      simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have h1 : ∀ (f₁ f₂ f₃ f₄ : B × P → ℂ),
          (∑ z₁, ∑ z₃, f₁ z₁ * f₂ z₁ * f₃ z₃ * f₄ z₃) =
            ∑ z₁, ∑ z₃, f₁ z₁ * f₂ z₁ * (f₃ z₃ * f₄ z₃) := fun _ _ _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hneg : ∀ (f₁ f₂ f₃ f₄ : B × P → ℂ),
          (∑ z₁, ∑ z₃, -f₁ z₁ * f₂ z₁ * f₃ z₃ * f₄ z₃) =
            -(∑ z₁, ∑ z₃, f₁ z₁ * f₂ z₁ * (f₃ z₃ * f₄ z₃)) := fun _ _ _ _ => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg, h1, h1, h1]
    rw [hfactor, (hGm_pair (a₁, p₀) (a₂, p₀)).1, (hGm_pair (a₁, p₀) (a₂, p₀)).2.1,
      (hGm_pair (a₃, p₀) (a₄, p₀)).1, (hGm_pair (a₃, p₀) (a₄, p₀)).2.1]
    ring
  have hFS :
      ∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
        F z₁ z₂ z₃ z₄ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) =
      derivLeftKernel Uminus G p₀ ((a₁, a₂), (a₃, a₄)) := by
    have hcoll :
        (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          F z₁ z₂ z₃ z₄ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) =
        ∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₃ z₃ z₁ := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₃ _ => ?_
      rw [Finset.sum_eq_single z₃]
      · rw [Finset.sum_eq_single z₁]
        · simp [copySwap]
        · intro z₄ _ h; simp [copySwap, h.symm]
        · intro h; exact absurd (Finset.mem_univ z₁) h
      · intro z₂ _ h
        refine Finset.sum_eq_zero fun z₄ _ => by simp [copySwap, h.symm]
      · intro h; exact absurd (Finset.mem_univ z₃) h
    rw [hcoll]
    have hfactor :
        (∑ z₁ : B × P, ∑ z₃ : B × P, F z₁ z₃ z₃ z₁) =
        -((∑ z₁, UmG (a₁, p₀) z₁ * star (Um (a₄, p₀) z₁)) *
            (∑ z₃, UmG (a₃, p₀) z₃ * star (Um (a₂, p₀) z₃))) -
        ((∑ z₁, Um (a₁, p₀) z₁ * star (UmG (a₄, p₀) z₁)) *
            (∑ z₃, Um (a₃, p₀) z₃ * star (UmG (a₂, p₀) z₃))) +
        ((∑ z₁, UmG (a₁, p₀) z₁ * star (UmG (a₄, p₀) z₁)) *
            (∑ z₃, Um (a₃, p₀) z₃ * star (Um (a₂, p₀) z₃))) +
        ((∑ z₁, Um (a₁, p₀) z₁ * star (Um (a₄, p₀) z₁)) *
            (∑ z₃, UmG (a₃, p₀) z₃ * star (UmG (a₂, p₀) z₃))) := by
      simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have h1 : ∀ (f₁ f₂ f₃ f₄ : B × P → ℂ),
          (∑ z₁, ∑ z₃, f₁ z₁ * f₂ z₃ * f₃ z₃ * f₄ z₁) =
            ∑ z₁, ∑ z₃, f₁ z₁ * f₄ z₁ * (f₃ z₃ * f₂ z₃) := fun _ _ _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hneg : ∀ (f₁ f₂ f₃ f₄ : B × P → ℂ),
          (∑ z₁, ∑ z₃, -f₁ z₁ * f₂ z₃ * f₃ z₃ * f₄ z₁) =
            -(∑ z₁, ∑ z₃, f₁ z₁ * f₄ z₁ * (f₃ z₃ * f₂ z₃)) := fun _ _ _ _ => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg, h1, h1, h1]
    rw [hfactor, (hGm_pair (a₁, p₀) (a₄, p₀)).1, (hGm_pair (a₁, p₀) (a₄, p₀)).2.1,
      (hGm_pair (a₁, p₀) (a₄, p₀)).2.2.1, (hGm_pair (a₁, p₀) (a₄, p₀)).2.2.2,
      (hGm_pair (a₃, p₀) (a₂, p₀)).1, (hGm_pair (a₃, p₀) (a₂, p₀)).2.1,
      (hGm_pair (a₃, p₀) (a₂, p₀)).2.2.1, (hGm_pair (a₃, p₀) (a₂, p₀)).2.2.2]
    unfold derivLeftKernel
    simp only [Matrix.one_apply, Prod.mk.injEq, and_true, Um]
    ring
  have h1_col (p₁ q₁ p₂ q₂ : P) :
      (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
        ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂)) =
      basisVec 0 ((b₁, b₂), (b₃, b₄)) * (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0) := by
    simp only [Matrix.one_apply, basisVec, Prod.mk.injEq]
    by_cases h1 : b₁ = b₂ <;> by_cases h2 : b₃ = b₄ <;> by_cases h3 : p₁ = q₁ <;>
      by_cases h4 : p₂ = q₂ <;> simp [h1, h2, h3, h4]
  have hS_col (p₁ q₁ p₂ q₂ : P) :
      (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
        ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂)) =
      basisVec 1 ((b₁, b₂), (b₃, b₄)) * (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0) := by
    simp only [copySwap, Matrix.of_apply, basisVec, Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases h1 : b₁ = b₄ <;> by_cases h2 : b₃ = b₂ <;> by_cases h3 : p₁ = q₂ <;>
      by_cases h4 : p₂ = q₁ <;> simp [h1, h2, h3, h4]
  have hinner_eval (p₁ q₁ p₂ q₂ : P) :
      (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
        (O p₁ q₁ * O p₂ q₂ * F z₁ z₂ z₃ z₄) *
          haarSecondEntry (z₁, z₃) (z₂, z₄) ((b₁, p₁), (b₃, p₂)) ((b₂, q₁), (b₄, q₂))) =
      let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      let q : ℂ := Dd ^ 2 - 1
      derivLeftKernel Uminus G p₀ ((a₁, a₂), (a₃, a₄)) *
        (O p₁ q₁ * O p₂ q₂ *
          (-(1 / (Dd * q)) * (basisVec 0 ((b₁, b₂), (b₃, b₄)) *
              (if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0)) +
            (1 / q) * (basisVec 1 ((b₁, b₂), (b₃, b₄)) *
              (if p₁ = q₂ ∧ p₂ = q₁ then 1 else 0)))) := by
    unfold haarSecondEntry
    rw [h1_col, hS_col, Fintype.card_prod, Nat.cast_mul]
    set Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
    set q : ℂ := Dd ^ 2 - 1
    set c0 := basisVec 0 ((b₁, b₂), (b₃, b₄)) * (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0)
    set c1 := basisVec 1 ((b₁, b₂), (b₃, b₄)) * (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0)
    have hsplit :
        (∑ z₁ : B × P, ∑ z₂ : B × P, ∑ z₃ : B × P, ∑ z₄ : B × P,
          O p₁ q₁ * O p₂ q₂ * F z₁ z₂ z₃ z₄ *
            (((1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) * c0 +
                (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) * c1) / q -
              ((1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) * c1 +
                (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄) * c0) / (Dd * q))) =
        O p₁ q₁ * O p₂ q₂ *
          (((1 / q) * c0 - (1 / (Dd * q)) * c1) *
              (∑ z₁, ∑ z₂, ∑ z₃, ∑ z₄, F z₁ z₂ z₃ z₄ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄)) +
            (-(1 / (Dd * q)) * c0 + (1 / q) * c1) *
              (∑ z₁, ∑ z₂, ∑ z₃, ∑ z₄, F z₁ z₂ z₃ z₄ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (z₁, z₃) (z₂, z₄))) := by
      rw [mul_add]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₃ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₄ _ => by ring
    rw [hsplit, hF1, hFS, mul_zero, zero_add]
    ring
  change ∑ p₁, ∑ q₁, ∑ p₂, ∑ q₂, ∑ z₁, ∑ z₂, ∑ z₃, ∑ z₄,
    O p₁ q₁ * O p₂ q₂ * F z₁ z₂ z₃ z₄ * _ = _
  simp_rw [hinner_eval, ← Finset.mul_sum]
  congr 1
  have hsumS :
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        O p₁ q₁ * O p₂ q₂ * (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0) = O.trace ^ 2 := by
    calc
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₁ ∧ p₂ = q₂ then (1 : ℂ) else 0)
          = ∑ p₁ : P, ∑ p₂ : P, O p₁ p₁ * O p₂ p₂ := by
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_eq_single p₁]
            · refine Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_eq_single p₂]
              · simp
              · intro q₂ _ h; simp [h.symm]
              · intro h; exact absurd (Finset.mem_univ p₂) h
            · intro q₁ _ h
              refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q₂ _ => by simp [h.symm]
            · intro h; exact absurd (Finset.mem_univ p₁) h
      _ = O.trace ^ 2 := by
            simp only [Matrix.trace, Matrix.diag_apply, pow_two]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hsumA :
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        O p₁ q₁ * O p₂ q₂ * (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0) = (O * O).trace := by
    calc
      ∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₂ ∧ p₂ = q₁ then (1 : ℂ) else 0)
          = ∑ p₁ : P, ∑ q₁ : P, O p₁ q₁ * O q₁ p₁ := by
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single q₁]
            · rw [Finset.sum_eq_single p₁]
              · simp
              · intro q₂ _ h; simp [h.symm]
              · intro h; exact absurd (Finset.mem_univ p₁) h
            · intro p₂ _ h
              refine Finset.sum_eq_zero fun q₂ _ => by simp [h]
            · intro h; exact absurd (Finset.mem_univ q₁) h
      _ = (O * O).trace := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  set Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
  set q : ℂ := Dd ^ 2 - 1
  set v0 := basisVec 0 ((b₁, b₂), (b₃, b₄))
  set v1 := basisVec 1 ((b₁, b₂), (b₃, b₄))
  have hsplit2 :
      (∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
        O p₁ q₁ * O p₂ q₂ *
          (-(1 / (Dd * q)) * (v0 * if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0) +
            (1 / q) * (v1 * if p₁ = q₂ ∧ p₂ = q₁ then 1 else 0))) =
      (-(1 / (Dd * q)) * v0) *
        (∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0)) +
      ((1 / q) * v1) *
        (∑ p₁ : P, ∑ q₁ : P, ∑ p₂ : P, ∑ q₂ : P,
          O p₁ q₁ * O p₂ q₂ * (if p₁ = q₂ ∧ p₂ = q₁ then 1 else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q₂ _ => by ring
  rw [hsplit2, hsumS, hsumA]
  ring

/-- Left contraction of `derivLeftKernel` against `basisVec 0` (`S`) and `basisVec 1` (`A`):
gives `mpsC2Integrand p₀ G U_-` and `mpsC3Integrand p₀ G U_-` (Eqs. H.28, H.30). -/
theorem sum_derivLeftKernel_mul_basisVec (Uminus : Matrix.unitaryGroup (B × P) ℂ)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (p₀ : P) :
    (∑ x : (B × B) × (B × B), basisVec 0 x * derivLeftKernel Uminus G p₀ x) =
      ((mpsC2Integrand p₀ G Uminus : ℝ) : ℂ) ∧
    (∑ x : (B × B) × (B × B), basisVec 1 x * derivLeftKernel Uminus G p₀ x) =
      ((mpsC3Integrand p₀ G Uminus : ℝ) : ℂ) := by
  let Um : Matrix (B × P) (B × P) ℂ := Uminus
  let Gm : Matrix (B × P) (B × P) ℂ := Um * G * Umᴴ
  let Gm2 : Matrix (B × P) (B × P) ℂ := Um * (G * G) * Umᴴ
  let ρ : Matrix (B × P) (B × P) ℂ := mpsRho p₀ Uminus
  let P0 : Matrix (B × P) (B × P) ℂ := (1 : Matrix B B ℂ) ⊗ₖ Matrix.single p₀ p₀ (1 : ℂ)
  have hU1 : Umᴴ * Um = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp Uminus.property
  have hU2 : Um * Umᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp Uminus.property
  have hρ_herm : ρ.IsHermitian := mpsRho_isHermitian p₀ Uminus
  have hρ2 : ρ * ρ = ρ := mpsRho_mul_self p₀ Uminus
  have htr_P0 (X : Matrix (B × P) (B × P) ℂ) :
      (∑ a : B, X (a, p₀) (a, p₀)) = (P0 * X).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, P0,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
    symm
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single p₀]
        · simp
        · intro q _ hq; simp [hq.symm]
        · intro h; exact absurd (Finset.mem_univ p₀) h
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ => by simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q _ => by simp [hp.symm]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have htr_P0_sq (X : Matrix (B × P) (B × P) ℂ) :
      (∑ a₁ : B, ∑ a₃ : B, X (a₁, p₀) (a₃, p₀) * X (a₃, p₀) (a₁, p₀)) = (P0 * X * P0 * X).trace := by
    have hP0X (a₁ b : B) (p q : P) :
        (P0 * X) (a₁, p) (b, q) = if p = p₀ then X (a₁, p₀) (b, q) else 0 := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, P0, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single_apply]
      by_cases hp : p = p₀
      · subst hp
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single p]
          · simp
          · intro r _ hr; simp [hr.symm]
          · intro h; exact absurd (Finset.mem_univ p) h
        · intro c _ hc
          refine Finset.sum_eq_zero fun r _ => by simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ a₁) h
      · simp only [hp, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => ?_
        have : p₀ ≠ p := fun h => hp h.symm
        simp [this]
    have htr : (P0 * X * P0 * X).trace = ((P0 * X) * (P0 * X)).trace := by
      simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, hP0X]
    symm
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_eq_single p₀]
    · refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [Finset.sum_eq_single p₀]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun r _ => by simp [hp]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have hP0_Gm : (P0 * Gm).trace = (ρ * G).trace := by
    dsimp only [ρ, mpsRho, Gm, P0]
    calc
      (P0 * (Um * G * Umᴴ)).trace = ((P0 * Um * G) * Umᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Umᴴ * (P0 * Um * G)).trace := by rw [Matrix.trace_mul_comm]
      _ = (Umᴴ * P0 * Um * G).trace := by simp only [Matrix.mul_assoc]
  have hP0_Gm2 : (P0 * Gm2).trace = (ρ * (G * G)).trace := by
    dsimp only [ρ, mpsRho, Gm2, P0]
    calc
      (P0 * (Um * (G * G) * Umᴴ)).trace = ((P0 * Um * (G * G)) * Umᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Umᴴ * (P0 * Um * (G * G))).trace := by rw [Matrix.trace_mul_comm]
      _ = (Umᴴ * P0 * Um * (G * G)).trace := by simp only [Matrix.mul_assoc]
  have hP0_Gm_sq : (P0 * Gm * P0 * Gm).trace = (ρ * G * ρ * G).trace := by
    dsimp only [ρ, mpsRho, Gm, P0]
    calc
      (P0 * (Um * G * Umᴴ) * P0 * (Um * G * Umᴴ)).trace
          = ((P0 * Um * G * Umᴴ * P0 * Um * G) * Umᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Umᴴ * (P0 * Um * G * Umᴴ * P0 * Um * G)).trace := by rw [Matrix.trace_mul_comm]
      _ = (Umᴴ * P0 * Um * G * (Umᴴ * P0 * Um) * G).trace := by simp only [Matrix.mul_assoc]
  have hreal_ρG : (ρ * G).trace = ((ρ * G).trace.re : ℂ) := by
    have hstar : star (ρ * G).trace = (ρ * G).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ_herm.eq, hG.eq,
        Matrix.trace_mul_comm]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
    exact hstar.symm
  have hreal_ρG2 : (ρ * (G * G)).trace = ((ρ * (G * G)).trace.re : ℂ) := by
    have hG2 : (G * G).IsHermitian := by
      change (G * G)ᴴ = _; rw [Matrix.conjTranspose_mul, hG.eq]
    have hstar : star (ρ * (G * G)).trace = (ρ * (G * G)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ_herm.eq, hG2.eq,
        Matrix.trace_mul_comm]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
    exact hstar.symm
  have hreal_ρGρG : (ρ * G * ρ * G).trace = ((ρ * G * ρ * G).trace.re : ℂ) := by
    have hstar : star (ρ * G * ρ * G).trace = (ρ * G * ρ * G).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hρ_herm.eq, hG.eq, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hstar
    exact hstar.symm
  constructor
  · -- basisVec 0 (S) -> C2
    simp only [Fintype.sum_prod_type, basisVec, derivLeftKernel]
    have hcoll :
        (∑ a₁ : B, ∑ a₂ : B, ∑ a₃ : B, ∑ a₄ : B,
          (if a₁ = a₂ ∧ a₃ = a₄ then (1 : ℂ) else 0) *
            (-2 * Gm (a₁, p₀) (a₄, p₀) * Gm (a₃, p₀) (a₂, p₀) +
              Gm2 (a₁, p₀) (a₄, p₀) * (if a₃ = a₂ then 1 else 0) +
              (if a₁ = a₄ then 1 else 0) * Gm2 (a₃, p₀) (a₂, p₀))) =
        ∑ a₁ : B, ∑ a₃ : B,
          (-2 * Gm (a₁, p₀) (a₃, p₀) * Gm (a₃, p₀) (a₁, p₀) +
            Gm2 (a₁, p₀) (a₃, p₀) * (if a₃ = a₁ then 1 else 0) +
            (if a₁ = a₃ then 1 else 0) * Gm2 (a₃, p₀) (a₁, p₀)) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single a₁]
      · refine Finset.sum_congr rfl fun a₃ _ => ?_
        rw [Finset.sum_eq_single a₃]
        · simp [Gm, Gm2]
        · intro a₄ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ a₃) h
      · intro a₂ _ h
        refine Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun a₄ _ => by simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    rw [hcoll]
    have hs2 :
        ∑ a₁ : B, ∑ a₃ : B, Gm2 (a₁, p₀) (a₃, p₀) * (if a₃ = a₁ then (1 : ℂ) else 0) =
          (P0 * Gm2).trace := by
      rw [← htr_P0]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro a₃ _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    have hs3 :
        ∑ a₁ : B, ∑ a₃ : B, (if a₁ = a₃ then (1 : ℂ) else 0) * Gm2 (a₃, p₀) (a₁, p₀) =
          (P0 * Gm2).trace := by
      rw [← htr_P0]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro a₃ _ h; simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [htr_P0_sq Gm, hs2, hs3, hP0_Gm_sq, hP0_Gm2]
    unfold mpsC2Integrand
    dsimp only
    have ht_eq : (G * G * (ρ * ρ)).trace = (ρ * (G * G)).trace := by
      rw [hρ2, Matrix.trace_mul_comm]
    rw [ht_eq]
    conv_lhs => rw [hreal_ρG2, hreal_ρGρG]
    push_cast
    ring
  · -- basisVec 1 (A) -> C3
    simp only [Fintype.sum_prod_type, basisVec, derivLeftKernel]
    have hcoll :
        (∑ a₁ : B, ∑ a₂ : B, ∑ a₃ : B, ∑ a₄ : B,
          (if a₁ = a₄ ∧ a₃ = a₂ then (1 : ℂ) else 0) *
            (-2 * Gm (a₁, p₀) (a₄, p₀) * Gm (a₃, p₀) (a₂, p₀) +
              Gm2 (a₁, p₀) (a₄, p₀) * (if a₃ = a₂ then 1 else 0) +
              (if a₁ = a₄ then 1 else 0) * Gm2 (a₃, p₀) (a₂, p₀))) =
        ∑ a₁ : B, ∑ a₃ : B,
          (-2 * Gm (a₁, p₀) (a₁, p₀) * Gm (a₃, p₀) (a₃, p₀) +
            Gm2 (a₁, p₀) (a₁, p₀) + Gm2 (a₃, p₀) (a₃, p₀)) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [Finset.sum_eq_single a₃]
      · rw [Finset.sum_eq_single a₁]
        · simp [Gm, Gm2]
        · intro a₄ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ a₁) h
      · intro a₂ _ h
        refine Finset.sum_eq_zero fun a₄ _ => by simp [h.symm]
      · intro h; exact absurd (Finset.mem_univ a₃) h
    rw [hcoll]
    simp_rw [Finset.sum_add_distrib]
    have hs1 :
        ∑ a₁ : B, ∑ a₃ : B, -2 * Gm (a₁, p₀) (a₁, p₀) * Gm (a₃, p₀) (a₃, p₀) =
          -2 * (P0 * Gm).trace ^ 2 := by
      rw [← htr_P0, pow_two, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₃ _ => by ring
    have hs2 : ∑ a₁ : B, ∑ _a₃ : B, Gm2 (a₁, p₀) (a₁, p₀) =
        (Fintype.card B : ℂ) * (P0 * Gm2).trace := by
      rw [← htr_P0]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hs3 : ∑ _a₁ : B, ∑ a₃ : B, Gm2 (a₃, p₀) (a₃, p₀) =
        (Fintype.card B : ℂ) * (P0 * Gm2).trace := by
      rw [← htr_P0]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hs1, hs2, hs3, hP0_Gm, hP0_Gm2]
    unfold mpsC3Integrand
    dsimp only
    conv_lhs => rw [hreal_ρG, hreal_ρG2]
    push_cast
    ring

/-! ### Exact 2-design evaluation of `C₁`, `C₅`, `C₆` when `U_+` is ALSO a 2-design! -/

/-- When `U_+` is a unitary 2-design, `C₁ = C₄ * η` (Eq. F.12 / H.40 / H.42). -/
theorem mpsC1_twoDesign_eq [Nonempty B] (hd : 2 ≤ Fintype.card P)
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μPlus]
    (hMoment₂ : MatchesSecondMomentMeasure μPlus)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) :
    mpsC1 μPlus G =
      mpsGeneratorC4 G * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC : ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1 ≠ 0 := by
    have h : (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1 : ℝ) ≠ 0 := hqR.ne'
    exact_mod_cast h
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := by
    have : 0 < Fintype.card P := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  -- Express (partialTraceLeft (Uᴴ G U) * partialTraceLeft (Uᴴ G U)).trace using 2-copy moments of U
  have hexpand (U : Matrix.unitaryGroup (B × P) ℂ) :
      (partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
        partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))).trace =
      ∑ p₁ : P, ∑ p₂ : P, ∑ b₁ : B, ∑ b₂ : B,
        ∑ i₁ : B × P, ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
          (G j₁ i₁ * G j₂ i₂) *
            (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (i₁, i₂) ((b₁, p₂), (b₂, p₁)) *
              star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (j₁, j₂) ((b₁, p₁), (b₂, p₂)))) := by
    let Gp : Matrix (B × P) (B × P) ℂ :=
      (U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)
    change (partialTraceLeft Gp * partialTraceLeft Gp).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft,
      Matrix.of_apply, Matrix.kroneckerMap_apply, star_mul']
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    have hUentry (b : B) (q₁ q₂ : P) :
        Gp (b, q₁) (b, q₂) =
          ∑ i : B × P, ∑ j : B × P,
            star ((U : Matrix (B × P) (B × P) ℂ) j (b, q₁)) * G j i * (U : Matrix (B × P) (B × P) ℂ) i (b, q₂) := by
      dsimp only [Gp]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [hUentry b₁ p₁ p₂, hUentry b₂ p₂ p₁]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  have hIntTerm (p₁ p₂ : P) (b₁ b₂ : B) (i₁ j₁ i₂ j₂ : B × P) :
      Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (G j₁ i₁ * G j₂ i₂) *
          (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (i₁, i₂) ((b₁, p₂), (b₂, p₁)) *
            star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (j₁, j₂) ((b₁, p₁), (b₂, p₂))))) μPlus :=
    (hMoment₂.2 (i₁, i₂) (j₁, j₂) ((b₁, p₂), (b₂, p₁)) ((b₁, p₁), (b₂, p₂))).1.const_mul _
  have hIntC :
      Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
          partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))).trace) μPlus := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun p₁ _ => integrable_finsetSum _ fun p₂ _ =>
      integrable_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
        integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
            hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂
  have hint_val :
      (∫ U, (partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
          partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))).trace ∂μPlus) =
      let D : ℂ := Fintype.card B
      let d : ℂ := Fintype.card P
      let q : ℂ := (D * d) ^ 2 - 1
      (d * (D ^ 2 - 1) / q) * (G.trace ^ 2) +
        (D * (d ^ 2 - 1) / q) * (G * G).trace := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun p₁ _ => integrable_finsetSum _ fun p₂ _ =>
      integrable_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
        integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
            hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
    -- Collapse integral inside all 8 sums
    have hstep (p₁ p₂ : P) (b₁ b₂ : B) :
        (∫ U, ∑ i₁ : B × P, ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
          (G j₁ i₁ * G j₂ i₂) *
            (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (i₁, i₂) ((b₁, p₂), (b₂, p₁)) *
              star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (j₁, j₂) ((b₁, p₁), (b₂, p₂)))) ∂μPlus) =
        let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
        let q : ℂ := Dd ^ 2 - 1
        let c1 : ℂ := if p₂ = p₁ then 1 else 0
        let cS : ℂ := if b₁ = b₂ then 1 else 0
        ((G.trace ^ 2 * c1 + (G * G).trace * cS) / q -
          (G.trace ^ 2 * cS + (G * G).trace * c1) / (Dd * q)) := by
      rw [integral_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun j₁ _ =>
        integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
          hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
      have hsub1 (i₁ : B × P) :
          (∫ U, ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
            (G j₁ i₁ * G j₂ i₂) *
              (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (i₁, i₂) ((b₁, p₂), (b₂, p₁)) *
                star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (j₁, j₂) ((b₁, p₁), (b₂, p₂)))) ∂μPlus) =
          ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
            (G j₁ i₁ * G j₂ i₂) *
              haarSecondEntry (i₁, i₂) (j₁, j₂) ((b₁, p₂), (b₂, p₁)) ((b₁, p₁), (b₂, p₂)) := by
        rw [integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun i₂ _ =>
          integrable_finsetSum _ fun j₂ _ => hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [integral_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
          hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [integral_finsetSum _ fun j₂ _ => hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [integral_const_mul, (hMoment₂.2 _ _ _ _).2]
      simp_rw [hsub1]
      have h1col : (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
          ((b₁, p₂), (b₂, p₁)) ((b₁, p₁), (b₂, p₂)) = if p₂ = p₁ then 1 else 0 := by
        simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
        by_cases h : p₂ = p₁ <;> simp [h]
      have hScol : (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
          ((b₁, p₂), (b₂, p₁)) ((b₁, p₁), (b₂, p₂)) = if b₁ = b₂ then 1 else 0 := by
        simp only [copySwap, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, and_true]
        by_cases h : b₁ = b₂ <;> simp [h, eq_comm]
      have hG1 :
          ∑ i₁ : B × P, ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
            G j₁ i₁ * G j₂ i₂ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂) = G.trace ^ 2 := by
        calc
          _ = ∑ i₁ : B × P, ∑ i₂ : B × P, G i₁ i₁ * G i₂ i₂ := by
                refine Finset.sum_congr rfl fun i₁ _ => ?_
                rw [Finset.sum_eq_single i₁]
                · refine Finset.sum_congr rfl fun i₂ _ => ?_
                  rw [Finset.sum_eq_single i₂]
                  · simp [Matrix.one_apply_eq]
                  · intro j₂ _ h; simp [h.symm]
                  · intro h; exact absurd (Finset.mem_univ i₂) h
                · intro j₁ _ h
                  refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun j₂ _ => by
                    simp [h.symm]
                · intro h; exact absurd (Finset.mem_univ i₁) h
          _ = G.trace ^ 2 := by
                simp only [Matrix.trace, Matrix.diag_apply, pow_two]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hGS :
          ∑ i₁ : B × P, ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
            G j₁ i₁ * G j₂ i₂ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂) = (G * G).trace := by
        calc
          _ = ∑ i₁ : B × P, ∑ i₂ : B × P, G i₂ i₁ * G i₁ i₂ := by
                refine Finset.sum_congr rfl fun i₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i₂ _ => ?_
                rw [Finset.sum_eq_single i₂]
                · rw [Finset.sum_eq_single i₁]
                  · simp [copySwap]
                  · intro j₂ _ h; simp [copySwap, h.symm]
                  · intro h; exact absurd (Finset.mem_univ i₁) h
                · intro j₁ _ h
                  refine Finset.sum_eq_zero fun j₂ _ => by simp [copySwap, h.symm]
                · intro h; exact absurd (Finset.mem_univ i₂) h
          _ = (G * G).trace := by
                rw [Finset.sum_comm]
                simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      unfold haarSecondEntry
      rw [h1col, hScol, Fintype.card_prod, Nat.cast_mul]
      set Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      set q : ℂ := Dd ^ 2 - 1
      set c1 : ℂ := if p₂ = p₁ then 1 else 0
      set cS : ℂ := if b₁ = b₂ then 1 else 0
      have hsp :
          (∑ i₁ : B × P, ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
            G j₁ i₁ * G j₂ i₂ *
              (((1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂) * c1 +
                  (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂) * cS) / q -
                ((1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂) * cS +
                  (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂) * c1) / (Dd * q))) =
          (c1 / q - cS / (Dd * q)) *
            (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, G j₁ i₁ * G j₂ i₂ * (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂)) +
          (cS / q - c1 / (Dd * q)) *
            (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, G j₁ i₁ * G j₂ i₂ * (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ) (i₁, i₂) (j₁, j₂)) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
      rw [hsp, hG1, hGS]
      ring
    have hstep4 (p₁ : P) :
        (∫ U, ∑ p₂ : P, ∑ b₁ : B, ∑ b₂ : B,
          ∑ i₁ : B × P, ∑ j₁ : B × P, ∑ i₂ : B × P, ∑ j₂ : B × P,
            (G j₁ i₁ * G j₂ i₂) *
              (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (i₁, i₂) ((b₁, p₂), (b₂, p₁)) *
                star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) (j₁, j₂) ((b₁, p₁), (b₂, p₂)))) ∂μPlus) =
        ∑ p₂ : P, ∑ b₁ : B, ∑ b₂ : B,
          let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
          let q : ℂ := Dd ^ 2 - 1
          let c1 : ℂ := if p₂ = p₁ then 1 else 0
          let cS : ℂ := if b₁ = b₂ then 1 else 0
          ((G.trace ^ 2 * c1 + (G * G).trace * cS) / q -
            (G.trace ^ 2 * cS + (G * G).trace * c1) / (Dd * q)) := by
      rw [integral_finsetSum _ fun p₂ _ => integrable_finsetSum _ fun b₁ _ =>
        integrable_finsetSum _ fun b₂ _ => integrable_finsetSum _ fun i₁ _ =>
          integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun i₂ _ =>
            integrable_finsetSum _ fun j₂ _ => hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [integral_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
        integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
            hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [integral_finsetSum _ fun b₂ _ => integrable_finsetSum _ fun i₁ _ =>
        integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun i₂ _ =>
          integrable_finsetSum _ fun j₂ _ => hIntTerm p₁ p₂ b₁ b₂ i₁ j₁ i₂ j₂]
      refine Finset.sum_congr rfl fun b₂ _ => hstep p₁ p₂ b₁ b₂
    simp_rw [hstep4]
    have hsum_c1 :
        ∑ p₁ : P, ∑ p₂ : P, ∑ _b₁ : B, ∑ _b₂ : B, (if p₂ = p₁ then (1 : ℂ) else 0) =
          (Fintype.card B : ℂ) ^ 2 * (Fintype.card P : ℂ) := by
      trans ∑ p₁ : P, ∑ _b₁ : B, ∑ _b₂ : B, (1 : ℂ)
      · refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_eq_single p₁]
        · simp
        · intro p₂ _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
        · intro h; exact absurd (Finset.mem_univ p₁) h
      · simp; ring
    have hsum_cS :
        ∑ _p₁ : P, ∑ _p₂ : P, ∑ b₁ : B, ∑ b₂ : B, (if b₁ = b₂ then (1 : ℂ) else 0) =
          (Fintype.card B : ℂ) * (Fintype.card P : ℂ) ^ 2 := by
      trans ∑ _p₁ : P, ∑ _p₂ : P, ∑ _b₁ : B, (1 : ℂ)
      · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₂ _ h; simp [h.symm]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · simp; ring
    set D : ℂ := (Fintype.card B : ℂ)
    set d : ℂ := (Fintype.card P : ℂ)
    set Dd : ℂ := D * d
    set q : ℂ := Dd ^ 2 - 1
    have hsp2 :
        (∑ p₁ : P, ∑ p₂ : P, ∑ b₁ : B, ∑ b₂ : B,
          ((G.trace ^ 2 * (if p₂ = p₁ then (1 : ℂ) else 0) +
              (G * G).trace * (if b₁ = b₂ then (1 : ℂ) else 0)) / q -
            (G.trace ^ 2 * (if b₁ = b₂ then (1 : ℂ) else 0) +
              (G * G).trace * (if p₂ = p₁ then (1 : ℂ) else 0)) / (Dd * q))) =
        (G.trace ^ 2 / q - (G * G).trace / (Dd * q)) *
          (∑ p₁ : P, ∑ p₂ : P, ∑ _b₁ : B, ∑ _b₂ : B, (if p₂ = p₁ then (1 : ℂ) else 0)) +
        ((G * G).trace / q - G.trace ^ 2 / (Dd * q)) *
          (∑ _p₁ : P, ∑ _p₂ : P, ∑ b₁ : B, ∑ b₂ : B, (if b₁ = b₂ then (1 : ℂ) else 0)) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b₂ _ => by ring
    rw [hsp2, hsum_c1, hsum_cS]
    dsimp only [D, d, Dd, q] at *
    field_simp [hqC, hDne, hdne]
    ring
  -- Take real parts and simplify 2 * (D * Tr(G²) - ∫ Tr((Tr_D(U† G U))²))
  have hRe := congrArg Complex.re hint_val
  have hLHS :
      (∫ U, (partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
          partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))).trace ∂μPlus).re =
      ∫ U, (partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
          partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))).trace.re ∂μPlus := by
    change Complex.reCLM (∫ U, _ ∂μPlus) = _
    rw [← Complex.reCLM.integral_comp_comm hIntC]
    rfl
  rw [hLHS] at hRe
  have hIntR : Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
        partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))).trace.re) μPlus :=
    Complex.reCLM.integrable_comp hIntC
  have hG_real : G.trace = (G.trace.re : ℂ) := isHermitian_trace_eq_ofReal hG
  have hG2_real : (G * G).trace = ((G * G).trace.re : ℂ) := by
    have hH : (G * G).IsHermitian := by
      change (G * G)ᴴ = _; rw [Matrix.conjTranspose_mul, hG.eq]
    exact isHermitian_trace_eq_ofReal hH
  have hRHS_re :
      (let D : ℂ := Fintype.card B
       let d : ℂ := Fintype.card P
       let q : ℂ := (D * d) ^ 2 - 1
       ((d * (D ^ 2 - 1) / q) * G.trace ^ 2 +
         (D * (d ^ 2 - 1) / q) * (G * G).trace).re) =
      let D : ℝ := Fintype.card B
      let d : ℝ := Fintype.card P
      let q : ℝ := (D * d) ^ 2 - 1
      (d * (D ^ 2 - 1) / q) * (G.trace.re) ^ 2 +
        (D * (d ^ 2 - 1) / q) * (G * G).trace.re := by
    dsimp only
    rw [hG_real, hG2_real]
    have hcast :
        ((Fintype.card P : ℂ) * ((Fintype.card B : ℂ) ^ 2 - 1) /
            (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1) * (G.trace.re : ℂ) ^ 2 +
          (Fintype.card B : ℂ) * ((Fintype.card P : ℂ) ^ 2 - 1) /
            (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1) * ((G * G).trace.re : ℂ)) =
        ((((Fintype.card P : ℝ) * ((Fintype.card B : ℝ) ^ 2 - 1) /
            (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1) * (G.trace.re) ^ 2 +
          (Fintype.card B : ℝ) * ((Fintype.card P : ℝ) ^ 2 - 1) /
            (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1) * (G * G).trace.re : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hcast]
    simp only [Complex.ofReal_re]
  rw [hRHS_re] at hRe
  unfold mpsC1 mpsC1Integrand
  simp_rw [integral_const_mul]
  rw [integral_sub (integrable_const _) hIntR, integral_const, probReal_univ, one_smul, hRe]
  unfold mpsGeneratorC4 mpsEta mpsWeingartenQ
  rw [Fintype.card_prod, Nat.cast_mul]
  have hDneR : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdneR : (Fintype.card P : ℝ) ≠ 0 := by
    have : 0 < Fintype.card P := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hqneR' : (Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) ^ 2 - 1 ≠ 0 := by
    rw [← mul_pow]; exact hqR.ne'
  simp only [mul_pow]
  field_simp [hDneR, hdneR, hqneR']
  ring

/-- Exact 2-design integration of `derivLeftKernel U_- G p₀`:
`∫ dU_- derivLeftKernel U_- G p₀ x = C₄(G) * (-1/(Dd q) * v_S(x) + 1/q * v_A(x))`
(Eqs. H.35–H.38, F.12, F.20). -/
theorem integral_derivLeftKernel_twoDesign_eq [Nonempty B] (hd : 2 ≤ Fintype.card P)
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μMinus)
    (hMoment₂ : MatchesSecondMomentMeasure μMinus)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (p₀ : P) (x : (B × B) × (B × B)) :
    (∫ Uminus, derivLeftKernel Uminus G p₀ x ∂μMinus) =
      let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      let q : ℂ := Dd ^ 2 - 1
      ((mpsGeneratorC4 G : ℝ) : ℂ) *
        (-(1 / (Dd * q)) * basisVec 0 x + (1 / q) * basisVec 1 x) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC : ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1 ≠ 0 := by
    have h : (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1 : ℝ) ≠ 0 := hqR.ne'
    exact_mod_cast h
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hDdne : (Fintype.card B : ℂ) * (Fintype.card P : ℂ) ≠ 0 := mul_ne_zero hDne hdne
  rcases x with ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩
  have htwirl_entry (U : Matrix.unitaryGroup (B × P) ℂ) :
      ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
      ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀) =
      (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) * (G ⊗ₖ G) *
        ((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ))ᴴ) ((a₁, p₀), (a₃, p₀)) ((a₄, p₀), (a₂, p₀)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [Matrix.kroneckerMap_apply]
  have hInt1 :
      Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        -2 * (((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
          ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀))) μMinus := by
    simp_rw [htwirl_entry]
    have h2 : ∀ U : Matrix.unitaryGroup (B × P) ℂ,
        (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) * (G ⊗ₖ G) *
          ((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ))ᴴ) ((a₁, p₀), (a₃, p₀)) ((a₄, p₀), (a₂, p₀)) =
        ∑ a, ∑ b, (G ⊗ₖ G) a b *
          (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) ((a₁, p₀), (a₃, p₀)) a *
            star (((U : Matrix (B × P) (B × P) ℂ) ⊗ₖ (U : Matrix (B × P) (B × P) ℂ)) ((a₄, p₀), (a₂, p₀)) b)) := by
      intro U
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h2]
    exact (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hMoment₂.2 ((a₁, p₀), (a₃, p₀)) ((a₄, p₀), (a₂, p₀)) a b).1.const_mul _).const_mul _
  have hInt2 :
      Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        ((U : Matrix (B × P) (B × P) ℂ) * (G * G) * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
          (if a₃ = a₂ then (1 : ℂ) else 0)) μMinus :=
    (hMoment₁ (G * G) (a₁, p₀) (a₄, p₀)).1.mul_const _
  have hInt3 :
      Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (if a₁ = a₄ then (1 : ℂ) else 0) *
          ((U : Matrix (B × P) (B × P) ℂ) * (G * G) * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀)) μMinus :=
    (hMoment₁ (G * G) (a₃, p₀) (a₂, p₀)).1.const_mul _
  unfold derivLeftKernel
  dsimp only
  have hassoc :
      (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        -2 * ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
            ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀) +
          ((U : Matrix (B × P) (B × P) ℂ) * (G * G) * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
            (if a₃ = a₂ then 1 else 0) +
          (if a₁ = a₄ then 1 else 0) *
            ((U : Matrix (B × P) (B × P) ℂ) * (G * G) * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀)) =
      fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (-2 * (((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
            ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀)) +
          ((U : Matrix (B × P) (B × P) ℂ) * (G * G) * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
            (if a₃ = a₂ then 1 else 0)) +
          (if a₁ = a₄ then 1 else 0) *
            ((U : Matrix (B × P) (B × P) ℂ) * (G * G) * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀) := by
    funext U; ring
  have hInt12 : Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      -2 * (((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
          ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀)) +
        ((U : Matrix (B × P) (B × P) ℂ) * (G * G) * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
          (if a₃ = a₂ then 1 else 0)) μMinus := hInt1.add hInt2
  rw [hassoc, integral_add hInt12 hInt3, integral_add hInt1 hInt2,
    integral_const_mul, integral_mul_const, integral_const_mul,
    (hMoment₁ (G * G) (a₁, p₀) (a₄, p₀)).2, (hMoment₁ (G * G) (a₃, p₀) (a₂, p₀)).2]
  have htw := two_copy_twirl_measure_apply hMoment₂ (G ⊗ₖ G) ((a₁, p₀), (a₃, p₀)) ((a₄, p₀), (a₂, p₀))
  have htw_lhs :
      (∫ U : Matrix.unitaryGroup (B × P) ℂ,
        ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₁, p₀) (a₄, p₀) *
        ((U : Matrix (B × P) (B × P) ℂ) * G * (U : Matrix (B × P) (B × P) ℂ)ᴴ) (a₃, p₀) (a₂, p₀) ∂μMinus) =
      twoCopyTwirlMeasure μMinus (G ⊗ₖ G) ((a₁, p₀), (a₃, p₀)) ((a₄, p₀), (a₂, p₀)) := by
    simp_rw [htwirl_entry]
    rfl
  rw [htw_lhs, htw]
  have hswapG : ∑ a : (B × P) × (B × P), (G ⊗ₖ G) a a.swap = (G * G).trace := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have htrG : (G ⊗ₖ G).trace = G.trace ^ 2 := by
    rw [Matrix.trace_kronecker, pow_two]
  have h1_idx : (1 : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
      ((a₁, p₀), (a₃, p₀)) ((a₄, p₀), (a₂, p₀)) = basisVec 1 ((a₁, a₂), (a₃, a₄)) := by
    simp [Matrix.one_apply, basisVec]
  have hS_idx : (copySwap : Matrix ((B × P) × (B × P)) ((B × P) × (B × P)) ℂ)
      ((a₁, p₀), (a₃, p₀)) ((a₄, p₀), (a₂, p₀)) = basisVec 0 ((a₁, a₂), (a₃, a₄)) := by
    simp [copySwap, basisVec]
  have h1_prod1 : (1 : Matrix (B × P) (B × P) ℂ) (a₁, p₀) (a₄, p₀) *
      (if a₃ = a₂ then (1 : ℂ) else 0) = basisVec 1 ((a₁, a₂), (a₃, a₄)) := by
    simp only [Matrix.one_apply, Prod.mk.injEq, and_true, basisVec]
    by_cases h1 : a₁ = a₄ <;> by_cases h2 : a₃ = a₂ <;> simp [h1, h2]
  have h1_prod2 : (if a₁ = a₄ then (1 : ℂ) else 0) *
      (1 : Matrix (B × P) (B × P) ℂ) (a₃, p₀) (a₂, p₀) = basisVec 1 ((a₁, a₂), (a₃, a₄)) := by
    simp only [Matrix.one_apply, Prod.mk.injEq, and_true, basisVec]
    by_cases h1 : a₁ = a₄ <;> by_cases h2 : a₃ = a₂ <;> simp [h1, h2]
  have hG_real : G.trace = (G.trace.re : ℂ) := isHermitian_trace_eq_ofReal hG
  have hG2_real : (G * G).trace = ((G * G).trace.re : ℂ) := by
    have hH : (G * G).IsHermitian := by
      change (G * G)ᴴ = _; rw [Matrix.conjTranspose_mul, hG.eq]
    exact isHermitian_trace_eq_ofReal hH
  rw [hswapG, htrG, h1_idx, hS_idx, Fintype.card_prod, Nat.cast_mul]
  have hmul1 :
      ((G * G).trace / ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
        (1 : Matrix (B × P) (B × P) ℂ) (a₁, p₀) (a₄, p₀)) * (if a₃ = a₂ then (1 : ℂ) else 0) =
      ((G * G).trace / ((Fintype.card B : ℂ) * (Fintype.card P : ℂ))) *
        basisVec 1 ((a₁, a₂), (a₃, a₄)) := by
    rw [mul_assoc, h1_prod1]
  have hmul2 :
      (if a₁ = a₄ then (1 : ℂ) else 0) *
        ((G * G).trace / ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
          (1 : Matrix (B × P) (B × P) ℂ) (a₃, p₀) (a₂, p₀)) =
      ((G * G).trace / ((Fintype.card B : ℂ) * (Fintype.card P : ℂ))) *
        basisVec 1 ((a₁, a₂), (a₃, a₄)) := by
    rw [← mul_assoc, mul_comm (if a₁ = a₄ then (1 : ℂ) else 0), mul_assoc, h1_prod2]
  rw [hmul1, hmul2]
  unfold mpsGeneratorC4
  rw [Fintype.card_prod, Nat.cast_mul, hG_real, hG2_real]
  simp only [Complex.ofReal_re]
  have hqC' : (Fintype.card B : ℂ) ^ 2 * (Fintype.card P : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← mul_pow]; exact hqC
  push_cast
  simp only [mul_pow]
  field_simp [hqC', hDdne]
  ring

/-- Both-2-design `2 × 2` coefficient matrix for the differentiated site:
`C₄(G) * (col_A of W) * (row_A of siteCoeff O)` (Eqs. F.12, F.20). -/
noncomputable def bothDesignDerivCoeff (B : Type*) [Fintype B] [DecidableEq B]
    (G : Matrix (B × P) (B × P) ℂ) (O : Matrix P P ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Dd : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
  let q : ℂ := Dd ^ 2 - 1
  Matrix.of fun α β =>
    ((mpsGeneratorC4 G : ℝ) : ℂ) *
      (if α = 0 then -(1 / (Dd * q)) else 1 / q) *
      siteCoeff B O 1 β

/-- Joint 2-design integration over `(U_-, U_+) ~ μMinus.prod μPlus` of the 2-copy
differentiated site transfer matrix yields `lift2x2 (bothDesignDerivCoeff B G O)`. -/
theorem integral_derivTwoCopy_both_eq [Nonempty B] (hd : 2 ≤ Fintype.card P)
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian)
    (p₀ : P) (O : Matrix P P ℂ) (x y : (B × B) × (B × B)) :
    (∫ p, (mpsDerivTransfer p.1 p.2 G p₀ O ⊗ₖ mpsDerivTransfer p.1 p.2 G p₀ O) x y
      ∂(μMinus.prod μPlus)) =
      lift2x2 (B := B) (bothDesignDerivCoeff B G O) x y := by
  have hcont : Continuous (fun p : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      (mpsDerivTransfer p.1 p.2 G p₀ O ⊗ₖ mpsDerivTransfer p.1 p.2 G p₀ O) x y) := by
    have : CompactSpace (Matrix.unitaryGroup (B × P) ℂ) :=
      isCompact_iff_compactSpace.mp complex_unitary_isCompact
    have hD1 (a b : B × B) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
        mpsDerivTransfer pr.1 pr.2 G p₀ O a b) := by
      have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
          (U : Matrix (B × P) (B × P) ℂ) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
      have hM1 (i j : B × P) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
          ((pr.1 : Matrix (B × P) (B × P) ℂ) * (pr.2 : Matrix (B × P) (B × P) ℂ)) i j) := by
        simp only [Matrix.mul_apply]
        exact continuous_finsetSum _ fun z _ =>
          ((hE i z).comp continuous_fst).mul ((hE z j).comp continuous_snd)
      have hMG (i j : B × P) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
          ((pr.1 : Matrix (B × P) (B × P) ℂ) * G * (pr.2 : Matrix (B × P) (B × P) ℂ)) i j) := by
        simp only [Matrix.mul_apply]
        exact continuous_finsetSum _ fun z _ =>
          (continuous_finsetSum _ fun w _ =>
            ((hE i w).comp continuous_fst).mul continuous_const).mul ((hE z j).comp continuous_snd)
      unfold mpsDerivTransfer
      simp only [Matrix.of_apply]
      refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
      exact continuous_const.mul
        (((continuous_const.mul (hMG (a.1, p₀) (b.1, p))).mul (hM1 (a.2, p₀) (b.2, q)).star).add
          ((continuous_const.mul (hM1 (a.1, p₀) (b.1, p))).mul (hMG (a.2, p₀) (b.2, q)).star))
    simp only [Matrix.kroneckerMap_apply]
    exact (hD1 x.1 y.1).mul (hD1 x.2 y.2)
  have : CompactSpace (Matrix.unitaryGroup (B × P) ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hInt : Integrable (fun p : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      (mpsDerivTransfer p.1 p.2 G p₀ O ⊗ₖ mpsDerivTransfer p.1 p.2 G p₀ O) x y) (μMinus.prod μPlus) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hInt]
  simp_rw [integral_derivTwoCopy_Uplus_eq μPlus hM2Plus _ hG p₀ O x y, integral_mul_const,
    integral_derivLeftKernel_twoDesign_eq hd μMinus hM1Minus hM2Minus hG p₀ x]
  simp only [lift2x2, Matrix.of_apply, bothDesignDerivCoeff, Fin.sum_univ_two, siteCoeff,
    Matrix.mul_apply, Fin.isValue, ↓reduceIte]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ↓reduceIte]
  simp only [weingartenM, obsDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end ConstantsAndDerivativeContractions

/-! ## Section 7: ALL SIX exact finite-`n` multi-site MPS variance formulas (Appendix B) -/

section AllSixVarianceCases

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
variable [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]

local instance : CompactSpace (Matrix.unitaryGroup (B × P) ℂ) :=
  isCompact_iff_compactSpace.mp complex_unitary_isCompact

private theorem integrable_derivTwoCopy_prod [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ)}
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (G : Matrix (B × P) (B × P) ℂ) (p₀ : P) (O : Matrix P P ℂ)
    (x y : (B × B) × (B × B)) :
    Integrable (fun p : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      (mpsDerivTransfer p.1 p.2 G p₀ O ⊗ₖ mpsDerivTransfer p.1 p.2 G p₀ O) x y)
      (μMinus.prod μPlus) := by
  have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (U : Matrix (B × P) (B × P) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hM1 (i j : B × P) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      ((pr.1 : Matrix (B × P) (B × P) ℂ) * (pr.2 : Matrix (B × P) (B × P) ℂ)) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun z _ =>
      ((hE i z).comp continuous_fst).mul ((hE z j).comp continuous_snd)
  have hMG (i j : B × P) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      ((pr.1 : Matrix (B × P) (B × P) ℂ) * G * (pr.2 : Matrix (B × P) (B × P) ℂ)) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun z _ =>
      (continuous_finsetSum _ fun w _ =>
        ((hE i w).comp continuous_fst).mul continuous_const).mul ((hE z j).comp continuous_snd)
  have hD (a b : B × B) : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      mpsDerivTransfer pr.1 pr.2 G p₀ O a b) := by
    unfold mpsDerivTransfer
    simp only [Matrix.of_apply]
    refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
    exact continuous_const.mul
      (((continuous_const.mul (hMG (a.1, p₀) (b.1, p))).mul (hM1 (a.2, p₀) (b.2, q)).star).add
        ((continuous_const.mul (hM1 (a.1, p₀) (b.1, p))).mul (hMG (a.2, p₀) (b.2, q)).star))
  have hcont : Continuous (fun pr : Matrix.unitaryGroup (B × P) ℂ × Matrix.unitaryGroup (B × P) ℂ =>
      (mpsDerivTransfer pr.1 pr.2 G p₀ O ⊗ₖ mpsDerivTransfer pr.1 pr.2 G p₀ O) x y) := by
    simp only [Matrix.kroneckerMap_apply]
    exact (hD x.1 y.1).mul (hD x.2 y.2)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_mpsC1Integrand [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ)} [IsProbabilityMeasure μPlus]
    (G : Matrix (B × P) (B × P) ℂ) :
    Integrable (fun U => mpsC1Integrand G U) μPlus := by
  have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (U : Matrix (B × P) (B × P) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hGp (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) i j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun z _ =>
      (continuous_finsetSum _ fun w _ => (hE w i).star.mul continuous_const).mul (hE z j)
  have hPT (p q : P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) p q) :=
    continuous_finsetSum _ fun b _ => hGp (b, p) (b, q)
  have hcont : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ => mpsC1Integrand G U) := by
    unfold mpsC1Integrand
    refine continuous_const.mul (continuous_const.sub ?_)
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      (hPT p q).mul (hPT q p)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_mpsC2Integrand [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μMinus : Measure (Matrix.unitaryGroup (B × P) ℂ)} [IsProbabilityMeasure μMinus]
    (p₀ : P) (G : Matrix (B × P) (B × P) ℂ) :
    Integrable (fun U => mpsC2Integrand p₀ G U) μMinus := by
  have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (U : Matrix (B × P) (B × P) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hρ (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      mpsRho p₀ U i j) := by
    unfold mpsRho
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun z _ =>
      (continuous_finsetSum _ fun w _ => (hE w i).star.mul continuous_const).mul (hE z j)
  have hM (A B' : Matrix.unitaryGroup (B × P) ℂ → Matrix (B × P) (B × P) ℂ)
      (hA : ∀ i j, Continuous (fun U => A U i j))
      (hB' : ∀ i j, Continuous (fun U => B' U i j)) (i j : B × P) :
      Continuous (fun U => (A U * B' U) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun z _ => (hA i z).mul (hB' z j)
  have hρ2 := hM (fun U => mpsRho p₀ U) (fun U => mpsRho p₀ U) hρ hρ
  have hG2ρ2 := hM (fun _ => G * G) (fun U => mpsRho p₀ U * mpsRho p₀ U) (fun _ _ => continuous_const) hρ2
  have hρG := hM (fun U => mpsRho p₀ U) (fun _ => G) hρ (fun _ _ => continuous_const)
  have hρGρG := hM (fun U => mpsRho p₀ U * G) (fun U => mpsRho p₀ U * G) hρG hρG
  have hcont : Continuous (fun U => mpsC2Integrand p₀ G U) := by
    unfold mpsC2Integrand
    refine continuous_const.mul ((Complex.continuous_re.comp ?_).sub (Complex.continuous_re.comp ?_))
    · exact continuous_finsetSum _ fun i _ => hG2ρ2 i i
    · have hassoc (U : Matrix.unitaryGroup (B × P) ℂ) :
          (mpsRho p₀ U * G * mpsRho p₀ U * G).trace =
            ((mpsRho p₀ U * G) * (mpsRho p₀ U * G)).trace := by simp only [Matrix.mul_assoc]
      simp_rw [hassoc]
      exact continuous_finsetSum _ fun i _ => hρGρG i i
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_mpsC3Integrand [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μMinus : Measure (Matrix.unitaryGroup (B × P) ℂ)} [IsProbabilityMeasure μMinus]
    (p₀ : P) (G : Matrix (B × P) (B × P) ℂ) :
    Integrable (fun U => mpsC3Integrand p₀ G U) μMinus := by
  have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (U : Matrix (B × P) (B × P) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hρ (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      mpsRho p₀ U i j) := by
    unfold mpsRho
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun z _ =>
      (continuous_finsetSum _ fun w _ => (hE w i).star.mul continuous_const).mul (hE z j)
  have hcont : Continuous (fun U => mpsC3Integrand p₀ G U) := by
    unfold mpsC3Integrand
    refine continuous_const.mul ((continuous_const.mul (Complex.continuous_re.comp ?_)).sub
      ((Complex.continuous_re.comp ?_).pow 2))
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun z _ =>
        (hρ i z).mul continuous_const
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun z _ =>
        (hρ i z).mul continuous_const
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_mpsC5Integrand [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ)} [IsProbabilityMeasure μPlus]
    (O : Matrix P P ℂ) (G : Matrix (B × P) (B × P) ℂ) :
    Integrable (fun U => mpsC5Integrand O G U) μPlus := by
  have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (U : Matrix (B × P) (B × P) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hσ (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      mpsSigma O U i j) := by
    unfold mpsSigma
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun z _ =>
      (continuous_finsetSum _ fun w _ => (hE i w).mul continuous_const).mul (hE j z).star
  have hM (A B' : Matrix.unitaryGroup (B × P) ℂ → Matrix (B × P) (B × P) ℂ)
      (hA : ∀ i j, Continuous (fun U => A U i j))
      (hB' : ∀ i j, Continuous (fun U => B' U i j)) (i j : B × P) :
      Continuous (fun U => (A U * B' U) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun z _ => (hA i z).mul (hB' z j)
  have hσG := hM (fun U => mpsSigma O U) (fun _ => G) hσ (fun _ _ => continuous_const)
  have hGσ := hM (fun _ => G) (fun U => mpsSigma O U) (fun _ _ => continuous_const) hσ
  have hcomm (i j : B × P) :
      Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ => (G * mpsSigma O U - mpsSigma O U * G) i j) :=
    (hGσ i j).sub (hσG i j)
  have hprod := hM (fun U => mpsSigma O U * G) (fun U => G * mpsSigma O U - mpsSigma O U * G) hσG hcomm
  have hcont : Continuous (fun U => mpsC5Integrand O G U) := by
    unfold mpsC5Integrand
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    exact continuous_finsetSum _ fun i _ => hprod i i
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_mpsC6Integrand [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    {μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ)} [IsProbabilityMeasure μPlus]
    (O : Matrix P P ℂ) (G : Matrix (B × P) (B × P) ℂ) :
    Integrable (fun U => mpsC6Integrand O G U) μPlus := by
  have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (U : Matrix (B × P) (B × P) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hGp (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) i j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun z _ =>
      (continuous_finsetSum _ fun w _ => (hE w i).star.mul continuous_const).mul (hE z j)
  have hGp2 (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
        ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun z _ => (hGp i z).mul (hGp z j)
  have hPT (p q : P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) p q) :=
    continuous_finsetSum _ fun b _ => hGp (b, p) (b, q)
  have hPT2 (p q : P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      partialTraceLeft (((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) *
        ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ))) p q) :=
    continuous_finsetSum _ fun b _ => hGp2 (b, p) (b, q)
  have hPTO (p q : P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
      (partialTraceLeft ((U : Matrix (B × P) (B × P) ℂ)ᴴ * G * (U : Matrix (B × P) (B × P) ℂ)) * O) p q) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun r _ => (hPT p r).mul continuous_const
  have hcont : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ => mpsC6Integrand O G U) := by
    unfold mpsC6Integrand
    refine continuous_const.mul ((continuous_const.mul (Complex.continuous_re.comp ?_)).sub
      (Complex.continuous_re.comp ?_))
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        (hPT2 p q).mul continuous_const
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        (hPTO p q).mul (hPTO q p)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Master second-moment bridge: reduces `∫ (∂_θ C)²` on the full multi-site MPS product space
to the trace of the averaged differentiated site times the lifted `2 × 2` chain of the
remaining `n - 1` unitary 2-design sites. -/
private theorem full_mps_second_moment_master {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    (G : Matrix (B × P) (B × P) ℂ) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    Integrable (fun ω => (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2)
      (mpsProductMeasure μMinus μPlus μSites) ∧
    (((∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2
      ∂(mpsProductMeasure μMinus μPlus μSites)) : ℝ) : ℂ) =
    (matrixChain (fun r : Fin n =>
      if r.val = 0 then
        Matrix.of fun x y =>
          ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) ⊗ₖ
            mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1)) x y ∂(μMinus.prod μPlus)
      else
        lift2x2 (B := B) (siteCoeff B (if cyclicShift k r = m then O else 1)))).trace := by
  have hfun (ω : MPSConfig B P n) :
      (((mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 : ℝ) : ℂ) =
        (matrixChain (fun r : Fin n =>
          if r.val = 0 then
            let Dk := mpsDerivTransfer ω.1.1 ω.1.2 G p₀ (if k = m then O else 1)
            Dk ⊗ₖ Dk
          else
            let Tr := mpsTransfer (ω.2 (cyclicShift k r) : Matrix (B × P) (B × P) ℂ) p₀
              (if cyclicShift k r = m then O else 1)
            Tr ⊗ₖ Tr)).trace := by
    have h := mpsLocalCost_deriv_sq_complex_eq ω.2 k m p₀ hO G ω.1.1 (Ucurve ω.1.2) θ
      (fun i j => by rw [hAt ω.1.2]; exact hU ω.1.2 i j)
    rw [hAt ω.1.2] at h
    exact h
  have hIntSite (j : Fin n) (x y : (B × B) × (B × B)) :
      Integrable (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1) ⊗ₖ
          mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1)) x y) (μSites j) := by
    have hE (i' j' : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (U : Matrix (B × P) (B × P) ℂ) i' j') :=
      (continuous_apply j').comp ((continuous_apply i').comp continuous_subtype_val)
    have hT (a b : B × B) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1) a b) := by
      unfold mpsTransfer; simp only [Matrix.of_apply]
      refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
      exact (((hE (a.1, p₀) (b.1, p)).mul continuous_const).mul (hE (a.2, p₀) (b.2, q)).star)
    have hcont : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1) ⊗ₖ
          mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1)) x y) := by
      simp only [Matrix.kroneckerMap_apply]
      exact (hT x.1 y.1).mul (hT x.2 y.2)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfub := integral_trace_matrixChain_mps μMinus μPlus μSites k
    (fun Um Up => mpsDerivTransfer Um Up G p₀ (if k = m then O else 1) ⊗ₖ
      mpsDerivTransfer Um Up G p₀ (if k = m then O else 1))
    (fun x y => integrable_derivTwoCopy_prod G p₀ _ x y)
    (fun j U => mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1) ⊗ₖ
      mpsTransfer (U : Matrix (B × P) (B × P) ℂ) p₀ (if j = m then O else 1))
    hIntSite
  have hIntC : Integrable (fun ω => (((mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 : ℝ) : ℂ))
      (mpsProductMeasure μMinus μPlus μSites) := by
    simp_rw [hfun]
    exact hfub.1
  have hIntR : Integrable (fun ω => (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2)
      (mpsProductMeasure μMinus μPlus μSites) := by
    have h := Complex.reCLM.integrable_comp hIntC
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h
  refine ⟨hIntR, ?_⟩
  rw [← integral_complex_ofReal]
  simp_rw [hfun]
  change (∫ ω, _ ∂((μMinus.prod μPlus).prod (Measure.pi μSites))) = _
  rw [hfub.2]
  congr 1
  congr 1
  funext r
  by_cases hr : r.val = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have hne : cyclicShift k r ≠ k := by
      intro heq
      have h0 : r = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ :=
        (cyclicShift k).injective (heq.trans (cyclicShift_zero k).symm)
      exact hr (congrArg Fin.val h0)
    ext x y
    exact (integral_mpsTransferTwoCopy_eq_lift2x2 (μSites (cyclicShift k r))
      (hSites₂ _ hne) p₀ _ x y).2

/-- Helper: trace of `(u ⊗ v) * lift2x2 R` on `(B × B) × (B × B)`. -/
private theorem trace_rank1_mul_lift2x2
    (u v : ((B × B) × (B × B)) → ℂ) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Matrix.of fun x y => u x * v y) * lift2x2 (B := B) R).trace =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (∑ y, v y * basisVec α y) * R α β * (∑ x, basisVec β x * u x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, lift2x2]
  trans ∑ α : Fin 2, ∑ β : Fin 2, ∑ y, ∑ x,
      (v y * basisVec α y) * R α β * (basisVec β x * u x)
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ y, ∑ α : Fin 2, ∑ β : Fin 2, ∑ x,
        u x * v y * (R α β * basisVec α y * basisVec β x)
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      trans ∑ α : Fin 2, ∑ β : Fin 2, ∑ y, ∑ x,
          u x * v y * (R α β * basisVec α y * basisVec β x)
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]

omit [DecidableEq B] [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)] in
/-- Helper: evaluate the `2 × 2` chain `M_rest` for the remaining `n - 1` sites after site `k`
when `k = m` (on-site): equals `(transfer2x2 B 1) ^ (n - 1)`. -/
private theorem transferChain_onsite {n : ℕ} (k : Fin n) :
    matrixChain (fun j : Fin (n - 1) =>
      transfer2x2 B (if cyclicShift k ⟨j.val + 1, by have := k.isLt; omega⟩ = k
        then (1 : Matrix P P ℂ) else 1)) =
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ (n - 1) := by
  have hfun : (fun j : Fin (n - 1) =>
      transfer2x2 B (if cyclicShift k ⟨j.val + 1, by have := k.isLt; omega⟩ = k
        then (1 : Matrix P P ℂ) else 1)) =
      fun _ => transfer2x2 B (1 : Matrix P P ℂ) := by
    funext j; split_ifs <;> rfl
  rw [hfun, matrixChain_const]

omit [DecidableEq B] [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)] in
/-- Helper: evaluate the `2 × 2` chain for the remaining `n - 1` sites after site `k`
when `k ≠ m` (off-site, `Δ = cyclicDist k m`, `1 ≤ Δ ≤ n - 1`):
equals `(transfer2x2 B 1) ^ (Δ - 1) * transfer2x2 B O * (transfer2x2 B 1) ^ (n - 1 - Δ)`. -/
private theorem transferChain_offsite {n : ℕ} (k m : Fin n) (hkm : k ≠ m) (O : Matrix P P ℂ) :
    matrixChain (fun j : Fin (n - 1) =>
      transfer2x2 B (if cyclicShift k ⟨j.val + 1, by have := k.isLt; omega⟩ = m
        then O else 1)) =
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ (cyclicDist k m - 1) *
      transfer2x2 B O *
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ (n - 1 - cyclicDist k m) := by
  have hΔ_pos : 1 ≤ cyclicDist k m := by
    have hne : cyclicDist k m ≠ 0 := by
      intro h0; exact hkm ((cyclicDist_eq_zero_iff k m).mp h0)
    omega
  have hΔ_lt : cyclicDist k m < n := cyclicDist_lt k m
  have hlen : n - 1 = (cyclicDist k m - 1) + (1 + (n - 1 - cyclicDist k m)) := by omega
  let L₁ : ℕ := cyclicDist k m - 1
  let L₂ : ℕ := n - 1 - cyclicDist k m
  have hcast_eq :
      matrixChain (fun j : Fin (n - 1) =>
        transfer2x2 B (if cyclicShift k ⟨j.val + 1, by have := k.isLt; omega⟩ = m then O else 1)) =
      matrixChain (fun j : Fin (L₁ + (1 + L₂)) =>
        transfer2x2 B (if cyclicShift k ⟨j.val + 1, by omega⟩ = m then O else 1)) := by
    have hgen : ∀ (a b : ℕ) (hab : a = b) (F : Fin a → Matrix (Fin 2) (Fin 2) ℂ)
        (G' : Fin b → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ i : Fin a, F i = G' (Fin.cast hab i)) → matrixChain F = matrixChain G' := by
      intro a b hab
      subst hab
      intro F G' hFG
      congr 1; funext i; exact hFG i
    exact hgen (n - 1) (L₁ + (1 + L₂)) hlen _ _ (fun _ => rfl)
  rw [hcast_eq, matrixChain_add, matrixChain_add]
  have hleft :
      (fun i : Fin L₁ =>
        transfer2x2 B (if cyclicShift k ⟨(Fin.castAdd (1 + L₂) i).val + 1, by omega⟩ = m
          then O else 1)) =
      fun _ => transfer2x2 B (1 : Matrix P P ℂ) := by
    funext i
    have hne : cyclicShift k ⟨i.val + 1, by omega⟩ ≠ m := by
      intro heq
      have hsym : (⟨i.val + 1, by omega⟩ : Fin n) = (cyclicShift k).symm m := by
        apply (cyclicShift k).injective
        simpa using heq
      have hv := congrArg Fin.val hsym
      change i.val + 1 = cyclicDist k m at hv
      have := i.isLt
      omega
    simp [hne]
  have hmid :
      matrixChain (fun i : Fin 1 =>
        transfer2x2 B (if cyclicShift k ⟨(Fin.natAdd L₁ (Fin.castAdd L₂ i)).val + 1, by omega⟩ = m
          then O else 1)) = transfer2x2 B O := by
    simp only [matrixChain, Matrix.mul_one, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero, add_zero]
    have heq : cyclicShift k ⟨L₁ + 1, by omega⟩ = m := by
      have hidx : (⟨L₁ + 1, by omega⟩ : Fin n) = ⟨cyclicDist k m, hΔ_lt⟩ := by
        ext; simp [L₁]; omega
      rw [hidx]
      exact cyclicShift_cyclicDist k m
    simp [heq]
  have hright :
      (fun j : Fin L₂ =>
        transfer2x2 B (if cyclicShift k ⟨(Fin.natAdd L₁ (Fin.natAdd 1 j)).val + 1, by omega⟩ = m
          then O else 1)) =
      fun _ => transfer2x2 B (1 : Matrix P P ℂ) := by
    funext j
    simp only [Fin.val_natAdd]
    have hne : cyclicShift k ⟨L₁ + (1 + j.val) + 1, by omega⟩ ≠ m := by
      intro heq
      have hsym : (⟨L₁ + (1 + j.val) + 1, by omega⟩ : Fin n) = (cyclicShift k).symm m := by
        apply (cyclicShift k).injective
        simpa using heq
      have hv := congrArg Fin.val hsym
      change L₁ + (1 + j.val) + 1 = cyclicDist k m at hv
      omega
    simp [hne]
  rw [hleft, matrixChain_const, hmid, hright, matrixChain_const, Matrix.mul_assoc]

omit [DecidableEq B] [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)] in
private theorem transferChain_offsite_succ {n' : ℕ} (k m : Fin (n' + 1)) (hkm : k ≠ m)
    (O : Matrix P P ℂ) :
    matrixChain (fun j : Fin n' =>
      transfer2x2 B (if cyclicShift k ⟨j.val + 1, by omega⟩ = m then O else 1)) =
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ (cyclicDist k m - 1) *
      transfer2x2 B O *
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ (n' - cyclicDist k m) := by
  have h := transferChain_offsite (B := B) k m hkm O
  have hsub : n' + 1 - 1 = n' := Nat.add_sub_cancel n' 1
  have hgen : ∀ (a b : ℕ) (hab : a = b) (F : Fin a → Matrix (Fin 2) (Fin 2) ℂ)
      (G' : Fin b → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ (i : Fin a) (j : Fin b), i.val = j.val → F i = G' j) → matrixChain F = matrixChain G' := by
    intro a b hab; subst hab; intro F G' hFG; congr 1; funext i; exact hFG i i rfl
  rw [← hgen (n' + 1 - 1) n' hsub
    (fun j : Fin (n' + 1 - 1) => transfer2x2 B (if cyclicShift k ⟨j.val + 1, by omega⟩ = m then O else 1))
    (fun j : Fin n' => transfer2x2 B (if cyclicShift k ⟨j.val + 1, by omega⟩ = m then O else 1))
    (fun i j hij => by simp [hij]), h, hsub]

omit [DecidableEq B] [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)] in
/-- Helper algebraic contraction: `(row 1 of transfer2x2 B O) * T^L * w_col` equals the exact
Eq. (B.35) factor! -/
private theorem rowA_obs_mul_pow_mul_wcol [Nonempty B] (hd : 2 ≤ Fintype.card P)
    {O : Matrix P P ℂ} (hO : O.IsHermitian) (L : ℕ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let DdC : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
    let qC : ℂ := DdC ^ 2 - 1
    let M : Matrix (Fin 2) (Fin 2) ℂ := transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ L
    M 1 0 * (-(1 / (DdC * qC))) + M 1 1 * (1 / qC) =
      (((1 / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O * (-(1 / d) + D * mpsXi D d * mpsGamma D d L + D ^ 2 * mpsEta D d ^ L) +
          (O.trace.re) ^ 2 * ((D ^ 2 - 1) / d) * mpsEta D d ^ L) : ℝ) : ℂ) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC : ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1 ≠ 0 := by
    have h : (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1 : ℝ) ≠ 0 := hqR.ne'
    exact_mod_cast h
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hO_tr : O.trace = (O.trace.re : ℂ) := isHermitian_trace_eq_ofReal hO
  have hO2_tr : (O * O).trace = ((O * O).trace.re : ℂ) := by
    have hH : (O * O).IsHermitian := by
      change (O * O)ᴴ = _; rw [Matrix.conjTranspose_mul, hO.eq]
    exact isHermitian_trace_eq_ofReal hH
  dsimp only
  rw [transfer2x2_obs_eq hd O, transfer2x2_one_pow hd L]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [hO_tr, hO2_tr]
  rw [tracelessHSNormSq_eq_trace_sub hO]
  unfold mpsWeingartenQ
  push_cast
  field_simp [hqC, hDne, hdne]
  ring

/-! ### Case 6: On-site (`k = m`), BOTH `U_-` and `U_+` 2-designs (Eq. B.35) -/

/-- **Case 6 (Appendix B Eq. B.35)**: For an `n`-site (`n ≥ 1`) periodic unitarily embedded MPS,
when the derivative and local Hermitian observable `O` act on the same site `k = m`, both
`U_-` and `U_+` are unitary 2-designs (with 1-design first moment), and all other `n - 1`
site unitaries are independent unitary 2-designs, the ACTUAL centered gradient variance
equals `mpsOnSiteBothDesignVar D d n (mpsGeneratorC4 G) (tracelessHSNormSq O) (O.trace.re ^ 2)`. -/
theorem full_mps_variance_onsite_both [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k : Fin n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    (∫ ω, (mpsCostDeriv k k p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k k p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 =
      mpsOnSiteBothDesignVar (Fintype.card B : ℝ) (Fintype.card P : ℝ) n
        (mpsGeneratorC4 G) (tracelessHSNormSq O) ((O.trace.re) ^ 2) := by
  rw [full_mps_lemma1_mean_zero_left μMinus μPlus hM1Minus μSites k k p₀ hO G hG θ Ucurve hAt hU,
    zero_pow (by decide : 2 ≠ 0), sub_zero]
  apply Complex.ofReal_injective
  rw [(full_mps_second_moment_master μMinus μPlus μSites k k hSites₂ p₀ hO G θ Ucurve hAt hU).2]
  have hsite0 :
      (Matrix.of fun x y =>
        ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1) ⊗ₖ
          mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1)) x y ∂(μMinus.prod μPlus)) =
      lift2x2 (B := B) (bothDesignDerivCoeff B G O) := by
    ext x y
    simp only [↓reduceIte, Matrix.of_apply]
    exact integral_derivTwoCopy_both_eq hd μMinus μPlus hM1Minus hM2Minus hM2Plus hG p₀ O x y
  cases n with
  | zero => exact Fin.elim0 k
  | succ n' =>
      have hchain_eq :
          matrixChain (fun r : Fin (n' + 1) =>
            if r.val = 0 then
              Matrix.of fun x y =>
                ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1) ⊗ₖ
                  mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1)) x y ∂(μMinus.prod μPlus)
            else
              lift2x2 (B := B) (siteCoeff B (if cyclicShift k r = k then O else 1))) =
          matrixChain (fun r : Fin (n' + 1) =>
            lift2x2 (B := B) (if r.val = 0 then bothDesignDerivCoeff B G O
              else siteCoeff B (1 : Matrix P P ℂ))) := by
        congr 1; funext r
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceIte]; simpa only [↓reduceIte] using hsite0
        · have hne : cyclicShift k r ≠ k := by
            intro h
            have h0 : r = 0 := (cyclicShift k).injective (h.trans (cyclicShift_zero k).symm)
            exact hr (congrArg Fin.val h0)
          simp [hr, hne]
      rw [hchain_eq, matrixChain_lift2x2, trace_lift2x2]
      have hprod :
          (matrixChain (fun i : Fin n' =>
            (if i.castSucc.val = 0 then bothDesignDerivCoeff B G O else siteCoeff B (1 : Matrix P P ℂ)) *
              gramB B) *
            (if (Fin.last n').val = 0 then bothDesignDerivCoeff B G O else siteCoeff B (1 : Matrix P P ℂ))) *
            gramB B =
          (bothDesignDerivCoeff B G O * gramB B) * (transfer2x2 B (1 : Matrix P P ℂ)) ^ n' := by
        cases n' with
        | zero => simp [matrixChain]
        | succ m' =>
            have hlast : (Fin.last (m' + 1)).val ≠ 0 := Nat.succ_ne_zero m'
            simp only [hlast, ↓reduceIte, matrixChain, Fin.val_castSucc, Fin.val_zero,
              Fin.val_succ, Nat.succ_ne_zero, Matrix.mul_assoc]
            congr 1
            congr 1
            have htail :
                (fun i : Fin m' => siteCoeff B (1 : Matrix P P ℂ) * gramB B) =
                fun _ => transfer2x2 B (1 : Matrix P P ℂ) := rfl
            rw [htail, matrixChain_const]
            change (transfer2x2 B 1) ^ m' * transfer2x2 B 1 = (transfer2x2 B 1) ^ (m' + 1)
            rw [← pow_succ]
      rw [hprod]
      -- Simplify trace ((bothDesignDerivCoeff * gramB) * T^n')
      have hrow :
          bothDesignDerivCoeff B G O * gramB B =
            Matrix.of fun α β =>
              ((mpsGeneratorC4 G : ℝ) : ℂ) *
                (if α = 0 then -(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                  (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))
                else 1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) *
                transfer2x2 B O 1 β := by
        ext α β
        simp only [bothDesignDerivCoeff, transfer2x2, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_two]
        ring
      rw [hrow]
      have htr :
          ((Matrix.of fun α β =>
            ((mpsGeneratorC4 G : ℝ) : ℂ) *
              (if α = 0 then -(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))
              else 1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) *
              transfer2x2 B O 1 β) *
            (transfer2x2 B (1 : Matrix P P ℂ)) ^ n').trace =
          ((mpsGeneratorC4 G : ℝ) : ℂ) *
            ((transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ n') 1 0 *
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                  (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              (transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ n') 1 1 *
                (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, ↓reduceIte]
        have h10 : ((1 : Fin 2) = 0) = False := by decide
        simp only [h10, ↓reduceIte]
        ring
      rw [htr, rowA_obs_mul_pow_mul_wcol hd hO n']
      simp only [Nat.add_sub_cancel, mpsOnSiteBothDesignVar]
      push_cast
      ring

/-- Concrete Haar + exponential-gate instantiation of **Case 6 (Eq. B.35)** with zero
abstract design or curve hypotheses: all `n` site unitaries and `U_-`, `U_+` are drawn
independently from `normalizedUnitaryHaar`, and `U_k(t) = U_- exp(-i (t - θ) G) U_+`. -/
theorem full_mps_haar_variance_onsite_both [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (k : Fin n) (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    (∫ ω, (mpsCostDeriv k k p₀ O (mpsExpSlice G hG θ) θ ω) ^ 2 ∂(mpsHaarMeasure (B := B) (P := P) n)) -
      (∫ ω, mpsCostDeriv k k p₀ O (mpsExpSlice G hG θ) θ ω ∂(mpsHaarMeasure (B := B) (P := P) n)) ^ 2 =
      mpsOnSiteBothDesignVar (Fintype.card B : ℝ) (Fintype.card P : ℝ) n
        (mpsGeneratorC4 G) (tracelessHSNormSq O) ((O.trace.re) ^ 2) := by
  have hDim : 1 < Fintype.card (B × P) := by
    rw [Fintype.card_prod]
    have hB : 1 ≤ Fintype.card B := Fintype.card_pos
    nlinarith
  exact full_mps_variance_onsite_both hd normalizedUnitaryHaar normalizedUnitaryHaar
    normalized_haar_matches_first_moment (normalized_haar_matches_second_moment hDim)
    (normalized_haar_matches_second_moment hDim)
    (fun _ => normalizedUnitaryHaar) k
    (fun _ _ => normalized_haar_matches_second_moment hDim)
    p₀ hO hG θ (mpsExpSlice G hG θ) (mpsExpSlice_at_self G hG θ)
    (mpsExpSlice_hasDerivAt G hG θ)

/-! ### Case 3: Off-site (`k ≠ m`), BOTH `U_-` and `U_+` 2-designs (Eq. B.26) -/

/-- **Case 3 (Appendix B Eq. B.26)**: Off-site derivative (`k ≠ m`, cyclic distance
`Δ = cyclicDist k m ∈ {1, ..., n - 1}`) when both `U_-` and `U_+` are unitary 2-designs. -/
theorem full_mps_variance_offsite_both [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (hkm : k ≠ m)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let Δ : ℕ := cyclicDist k m
    (∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 =
      (mpsGeneratorC4 G * mpsEta D d ^ Δ / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O *
            (-(1 / d) + D * mpsXi D d * mpsGamma D d (n - 1 - Δ) + D ^ 2 * mpsEta D d ^ (n - 1 - Δ)) +
          (O.trace.re) ^ 2 * ((D ^ 2 - 1) / d) * mpsEta D d ^ (n - 1 - Δ)) := by
  dsimp only
  rw [full_mps_lemma1_mean_zero_left μMinus μPlus hM1Minus μSites k m p₀ hO G hG θ Ucurve hAt hU,
    zero_pow (by decide : 2 ≠ 0), sub_zero]
  apply Complex.ofReal_injective
  rw [(full_mps_second_moment_master μMinus μPlus μSites k m hSites₂ p₀ hO G θ Ucurve hAt hU).2]
  have hsite0 :
      (Matrix.of fun x y =>
        ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) ⊗ₖ
          mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1)) x y ∂(μMinus.prod μPlus)) =
      lift2x2 (B := B) (bothDesignDerivCoeff B G (1 : Matrix P P ℂ)) := by
    ext x y
    simp only [hkm, ↓reduceIte, Matrix.of_apply]
    exact integral_derivTwoCopy_both_eq hd μMinus μPlus hM1Minus hM2Minus hM2Plus hG p₀ 1 x y
  cases n with
  | zero => exact Fin.elim0 k
  | succ n' =>
      have hchain_eq :
          matrixChain (fun r : Fin (n' + 1) =>
            if r.val = 0 then
              Matrix.of fun x y =>
                ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) ⊗ₖ
                  mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1)) x y ∂(μMinus.prod μPlus)
            else
              lift2x2 (B := B) (siteCoeff B (if cyclicShift k r = m then O else 1))) =
          matrixChain (fun r : Fin (n' + 1) =>
            lift2x2 (B := B) (if r.val = 0 then bothDesignDerivCoeff B G (1 : Matrix P P ℂ)
              else siteCoeff B (if cyclicShift k r = m then O else 1))) := by
        congr 1; funext r
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceIte]; exact hsite0
        · simp only [hr, ↓reduceIte]
      rw [hchain_eq, matrixChain_lift2x2, trace_lift2x2]
      have hprod :
          (matrixChain (fun i : Fin n' =>
            (if i.castSucc.val = 0 then bothDesignDerivCoeff B G (1 : Matrix P P ℂ)
              else siteCoeff B (if cyclicShift k i.castSucc = m then O else 1)) * gramB B) *
            (if (Fin.last n').val = 0 then bothDesignDerivCoeff B G (1 : Matrix P P ℂ)
              else siteCoeff B (if cyclicShift k (Fin.last n') = m then O else 1))) * gramB B =
          (bothDesignDerivCoeff B G (1 : Matrix P P ℂ) * gramB B) *
            matrixChain (fun j : Fin n' =>
              transfer2x2 B (if cyclicShift k ⟨j.val + 1, by omega⟩ = m then O else 1)) := by
        cases n' with
        | zero =>
            exfalso
            fin_cases k; fin_cases m
            exact hkm rfl
        | succ m' =>
            have hlast : (Fin.last (m' + 1)).val ≠ 0 := Nat.succ_ne_zero m'
            simp only [hlast, ↓reduceIte, matrixChain, Fin.val_castSucc, Fin.val_zero,
              Fin.val_succ, Nat.succ_ne_zero, Matrix.mul_assoc]
            congr 1
            congr 1
            have hsnoc := matrixChain_snoc
              (fun i : Fin m' => transfer2x2 B (if cyclicShift k i.succ.castSucc = m then O else 1))
              (transfer2x2 B (if cyclicShift k (Fin.last (m' + 1)) = m then O else 1))
            change matrixChain (fun i : Fin m' =>
                transfer2x2 B (if cyclicShift k i.succ.castSucc = m then O else 1)) *
              transfer2x2 B (if cyclicShift k (Fin.last (m' + 1)) = m then O else 1) =
              matrixChain (fun j : Fin (m' + 1) =>
                transfer2x2 B (if cyclicShift k ⟨j.val + 1, by omega⟩ = m then O else 1))
            rw [← hsnoc]
            congr 1
            funext j
            refine Fin.lastCases ?_ ?_ j
            · simp only [Fin.snoc_last]
              congr 1
            · intro i
              simp only [Fin.snoc_castSucc]
              congr 1
      rw [hprod, transferChain_offsite_succ (B := B) k m hkm O]
      -- Collapse (bothDesignDerivCoeff 1 * gramB) * T^(Δ-1) * M(O) * T^(n'-Δ)
      have hrow :
          bothDesignDerivCoeff B G (1 : Matrix P P ℂ) * gramB B =
            Matrix.of fun α β =>
              ((mpsGeneratorC4 G : ℝ) : ℂ) *
                (if α = 0 then -(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                  (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))
                else 1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) *
                transfer2x2 B (1 : Matrix P P ℂ) 1 β := by
        ext α β
        simp only [bothDesignDerivCoeff, transfer2x2, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_two]
        ring
      rw [hrow]
      let T : Matrix (Fin 2) (Fin 2) ℂ := transfer2x2 B (1 : Matrix P P ℂ)
      let M : Matrix (Fin 2) (Fin 2) ℂ :=
        T ^ (cyclicDist k m - 1) * transfer2x2 B O * T ^ (n' - cyclicDist k m)
      have htr :
          ((Matrix.of fun α β =>
            ((mpsGeneratorC4 G : ℝ) : ℂ) *
              (if α = 0 then -(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))
              else 1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) *
              T 1 β) * M).trace =
          ((mpsGeneratorC4 G : ℝ) : ℂ) *
            ((T * M) 1 0 *
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                  (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              (T * M) 1 1 *
                (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, ↓reduceIte]
        have h10 : ((1 : Fin 2) = 0) = False := by decide
        simp only [h10, ↓reduceIte]
        ring
      rw [htr]
      have hTM : T * M = T ^ cyclicDist k m * (transfer2x2 B O * T ^ (n' - cyclicDist k m)) := by
        dsimp only [M]
        have hΔ_pos : 1 ≤ cyclicDist k m := by
          have hne : cyclicDist k m ≠ 0 := by
            intro h0; exact hkm ((cyclicDist_eq_zero_iff k m).mp h0)
          omega
        have hpow : T * T ^ (cyclicDist k m - 1) = T ^ cyclicDist k m := by
          rw [← pow_succ', Nat.sub_add_cancel hΔ_pos]
        simp only [← Matrix.mul_assoc, hpow]
      rw [hTM]
      have hrow1 (j : Fin 2) :
          (T ^ cyclicDist k m * (transfer2x2 B O * T ^ (n' - cyclicDist k m))) 1 j =
          ((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
            (transfer2x2 B O * T ^ (n' - cyclicDist k m)) 1 j := by
        dsimp only [T]
        rw [transfer2x2_one_pow hd (cyclicDist k m)]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
      rw [hrow1 0, hrow1 1]
      have hpull :
          ((mpsGeneratorC4 G : ℝ) : ℂ) *
            ((((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
                (transfer2x2 B O * T ^ (n' - cyclicDist k m)) 1 0) *
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                  (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              (((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
                (transfer2x2 B O * T ^ (n' - cyclicDist k m)) 1 1) *
                (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) =
          ((mpsGeneratorC4 G : ℝ) : ℂ) *
            ((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
            ((transfer2x2 B O * T ^ (n' - cyclicDist k m)) 1 0 *
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                  (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              (transfer2x2 B O * T ^ (n' - cyclicDist k m)) 1 1 *
                (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) := by
        ring
      rw [hpull, rowA_obs_mul_pow_mul_wcol hd hO (n' - cyclicDist k m)]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-! ### Case 1: Off-site (`k ≠ m`), ONLY `U_-` is a 2-design (Eq. B.19) -/

/-- **Case 1 (Appendix B Eq. B.19)**: Off-site derivative (`k ≠ m`) when only `U_-` is a
unitary 2-design and `U_+` follows any Borel probability measure `μPlus`. -/
theorem full_mps_variance_offsite_Uminus [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (hkm : k ≠ m)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let Δ : ℕ := cyclicDist k m
    (∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 =
      (mpsC1 μPlus G * mpsEta D d ^ (Δ - 1) / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O *
            (-(1 / d) + D * mpsXi D d * mpsGamma D d (n - 1 - Δ) + D ^ 2 * mpsEta D d ^ (n - 1 - Δ)) +
          (O.trace.re) ^ 2 * ((D ^ 2 - 1) / d) * mpsEta D d ^ (n - 1 - Δ)) := by
  dsimp only
  rw [full_mps_lemma1_mean_zero_left μMinus μPlus hM1Minus μSites k m p₀ hO G hG θ Ucurve hAt hU,
    zero_pow (by decide : 2 ≠ 0), sub_zero]
  apply Complex.ofReal_injective
  rw [(full_mps_second_moment_master μMinus μPlus μSites k m hSites₂ p₀ hO G θ Ucurve hAt hU).2]
  have hsite0 (x y : (B × B) × (B × B)) :
      (∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) ⊗ₖ
        mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1)) x y ∂(μMinus.prod μPlus)) =
      let DdC : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      let qC : ℂ := DdC ^ 2 - 1
      (-(1 / (DdC * qC)) * basisVec 0 x + (1 / qC) * basisVec 1 x) *
        (∫ Uplus, derivRightKernel Uplus G (1 : Matrix P P ℂ) y ∂μPlus) := by
    simp only [hkm, ↓reduceIte]
    rw [integral_prod_symm _ (integrable_derivTwoCopy_prod G p₀ 1 x y)]
    simp_rw [integral_derivTwoCopy_Uminus_eq μMinus hM2Minus _ hG p₀ 1 x y, integral_const_mul]
  have hIntKern (y : (B × B) × (B × B)) :
      Integrable (fun Uplus => derivRightKernel Uplus G (1 : Matrix P P ℂ) y) μPlus := by
    have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (U : Matrix (B × P) (B × P) ℂ) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    have hGp (M : Matrix (B × P) (B × P) ℂ) (i j : B × P) :
        Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
          ((U : Matrix (B × P) (B × P) ℂ)ᴴ * M * (U : Matrix (B × P) (B × P) ℂ)) i j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact continuous_finsetSum _ fun z _ =>
        (continuous_finsetSum _ fun w _ => (hE w i).star.mul continuous_const).mul (hE z j)
    rcases y with ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩
    have hcont : Continuous (fun Uplus => derivRightKernel Uplus G (1 : Matrix P P ℂ)
        ((b₁, b₂), (b₃, b₄))) := by
      unfold derivRightKernel
      refine continuous_finsetSum _ fun p₁ _ => continuous_finsetSum _ fun q₁ _ =>
        continuous_finsetSum _ fun p₂ _ => continuous_finsetSum _ fun q₂ _ => ?_
      exact continuous_const.mul
        (((continuous_const.mul (hGp G (b₄, q₂) (b₁, p₁))).mul (hGp G (b₂, q₁) (b₃, p₂))).add
          ((hGp (G * G) (b₄, q₂) (b₁, p₁)).mul continuous_const) |>.add
          (continuous_const.mul (hGp (G * G) (b₂, q₁) (b₃, p₂))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hphi0 :
      (∑ y : (B × B) × (B × B),
        (∫ Uplus, derivRightKernel Uplus G (1 : Matrix P P ℂ) y ∂μPlus) * basisVec 0 y) = 0 := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun y _ => (hIntKern y).mul_const _]
    simp_rw [(sum_derivRightKernel_one_mul_basisVec _ hG).1]
    simp
  have hphi1 :
      (∑ y : (B × B) × (B × B),
        (∫ Uplus, derivRightKernel Uplus G (1 : Matrix P P ℂ) y ∂μPlus) * basisVec 1 y) =
      ((mpsC1 μPlus G : ℝ) : ℂ) := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun y _ => (hIntKern y).mul_const _]
    simp_rw [(sum_derivRightKernel_one_mul_basisVec _ hG).2]
    rw [integral_complex_ofReal]
    rfl
  cases n with
  | zero => exact Fin.elim0 k
  | succ n' =>
      cases n' with
      | zero =>
          exfalso
          fin_cases k; fin_cases m
          exact hkm rfl
      | succ m' =>
          simp only [matrixChain, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
          have htail := matrixChain_lift2x2 (B := B) (r := m')
            (fun j : Fin (m' + 1) => siteCoeff B (if cyclicShift k j.succ = m then O else 1))
          change ((Matrix.of fun x y =>
              ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) ⊗ₖ
                mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1)) x y ∂(μMinus.prod μPlus)) *
            matrixChain (fun j : Fin (m' + 1) =>
              lift2x2 (B := B) (siteCoeff B (if cyclicShift k j.succ = m then O else 1)))).trace = _
          rw [htail]
          set R : Matrix (Fin 2) (Fin 2) ℂ :=
            matrixChain (fun i : Fin m' =>
              siteCoeff B (if cyclicShift k i.castSucc.succ = m then O else 1) * gramB B) *
            siteCoeff B (if cyclicShift k (Fin.last m').succ = m then O else 1)
          have hmat :
              (Matrix.of fun x y =>
                ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1) ⊗ₖ
                  mpsDerivTransfer p.1 p.2 G p₀ (if k = m then O else 1)) x y ∂(μMinus.prod μPlus)) =
              Matrix.of fun x y =>
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) * basisVec 0 x +
                  (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) * basisVec 1 x) *
                (∫ Uplus, derivRightKernel Uplus G (1 : Matrix P P ℂ) y ∂μPlus) := by
            ext x y; exact hsite0 x y
          rw [hmat, trace_rank1_mul_lift2x2]
          have hxu (β : Fin 2) :
              (∑ x : (B × B) × (B × B), basisVec β x *
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) * basisVec 0 x +
                  (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) * basisVec 1 x)) =
              gramB B β 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              gramB B β 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) := by
            have hsp :
                (∑ x : (B × B) × (B × B), basisVec β x *
                  (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                      (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) * basisVec 0 x +
                    (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) * basisVec 1 x)) =
                (∑ x : (B × B) × (B × B), basisVec β x * basisVec 0 x) *
                  (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                      (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                (∑ x : (B × B) × (B × B), basisVec β x * basisVec 1 x) *
                  (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) := by
              simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [hsp, sum_basisVec_mul, sum_basisVec_mul]
          simp only [Fin.sum_univ_two]
          rw [hphi0, hphi1, hxu 0, hxu 1]
          have hRgram :
              R * gramB B =
                (transfer2x2 B (1 : Matrix P P ℂ)) ^ (cyclicDist k m - 1) *
                transfer2x2 B O *
                (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1 - cyclicDist k m) := by
            rw [← transferChain_offsite_succ (B := B) k m hkm O]
            dsimp only [R]
            rw [Matrix.mul_assoc]
            have hsnoc := matrixChain_snoc
              (fun i : Fin m' => transfer2x2 B (if cyclicShift k i.castSucc.succ = m then O else 1))
              (transfer2x2 B (if cyclicShift k (Fin.last m').succ = m then O else 1))
            change matrixChain (fun i : Fin m' =>
                transfer2x2 B (if cyclicShift k i.castSucc.succ = m then O else 1)) *
              transfer2x2 B (if cyclicShift k (Fin.last m').succ = m then O else 1) = _
            rw [← hsnoc]
            congr 1; funext j
            refine Fin.lastCases ?_ ?_ j
            · simp only [Fin.snoc_last]
              congr 1
            · intro i
              simp only [Fin.snoc_castSucc]
              congr 1
          have hRG_eq :
              (0 * R 0 0 * (gramB B 0 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 0 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) +
                0 * R 0 1 * (gramB B 1 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 1 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              (((mpsC1 μPlus G : ℝ) : ℂ) * R 1 0 * (gramB B 0 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 0 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) +
                ((mpsC1 μPlus G : ℝ) : ℂ) * R 1 1 * (gramB B 1 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 1 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) =
              ((mpsC1 μPlus G : ℝ) : ℂ) *
                ((R * gramB B) 1 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  (R * gramB B) 1 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            ring
          rw [hRG_eq, hRgram]
          have hrow1 (j : Fin 2) :
              ((transfer2x2 B (1 : Matrix P P ℂ)) ^ (cyclicDist k m - 1) * transfer2x2 B O *
                (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1 - cyclicDist k m)) 1 j =
              ((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (cyclicDist k m - 1) : ℝ) : ℂ) *
                (transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1 - cyclicDist k m)) 1 j := by
            rw [Matrix.mul_assoc, transfer2x2_one_pow hd (cyclicDist k m - 1)]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
          rw [hrow1 0, hrow1 1]
          have hpull :
              ((mpsC1 μPlus G : ℝ) : ℂ) *
                ((((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (cyclicDist k m - 1) : ℝ) : ℂ) *
                    (transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1 - cyclicDist k m)) 1 0) *
                    (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                      (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  (((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (cyclicDist k m - 1) : ℝ) : ℂ) *
                    (transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1 - cyclicDist k m)) 1 1) *
                    (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) =
              ((mpsC1 μPlus G : ℝ) : ℂ) *
                ((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (cyclicDist k m - 1) : ℝ) : ℂ) *
                ((transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1 - cyclicDist k m)) 1 0 *
                    (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                      (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  (transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1 - cyclicDist k m)) 1 1 *
                    (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) := by
            ring
          rw [hpull, rowA_obs_mul_pow_mul_wcol hd hO (m' + 1 - cyclicDist k m)]
          simp only [Nat.add_sub_cancel]
          push_cast
          ring

/-! ### Case 4: On-site (`k = m`), ONLY `U_-` is a 2-design (Eq. B.29) -/

/-- **Case 4 (Appendix B Eq. B.29)**: On-site derivative (`k = m`, `n ≥ 1`) when only `U_-` is
a unitary 2-design and `U_+` follows any Borel probability measure `μPlus`. -/
theorem full_mps_variance_onsite_Uminus [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k : Fin n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    (∫ ω, (mpsCostDeriv k k p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k k p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 =
      (1 / mpsWeingartenQ D d) *
        (mpsC5 μPlus O G * (-(1 / (D * d)) + mpsXi D d * mpsGamma D d (n - 1)) +
          mpsC6 μPlus O G * mpsEta D d ^ (n - 1)) := by
  dsimp only
  rw [full_mps_lemma1_mean_zero_left μMinus μPlus hM1Minus μSites k k p₀ hO G hG θ Ucurve hAt hU,
    zero_pow (by decide : 2 ≠ 0), sub_zero]
  apply Complex.ofReal_injective
  rw [(full_mps_second_moment_master μMinus μPlus μSites k k hSites₂ p₀ hO G θ Ucurve hAt hU).2]
  have hsite0 (x y : (B × B) × (B × B)) :
      (∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1) ⊗ₖ
        mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1)) x y ∂(μMinus.prod μPlus)) =
      let DdC : ℂ := (Fintype.card B : ℂ) * (Fintype.card P : ℂ)
      let qC : ℂ := DdC ^ 2 - 1
      (-(1 / (DdC * qC)) * basisVec 0 x + (1 / qC) * basisVec 1 x) *
        (∫ Uplus, derivRightKernel Uplus G O y ∂μPlus) := by
    simp only [↓reduceIte]
    rw [integral_prod_symm _ (integrable_derivTwoCopy_prod G p₀ O x y)]
    simp_rw [integral_derivTwoCopy_Uminus_eq μMinus hM2Minus _ hG p₀ O x y, integral_const_mul]
  have hIntKern (y : (B × B) × (B × B)) :
      Integrable (fun Uplus => derivRightKernel Uplus G O y) μPlus := by
    have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (U : Matrix (B × P) (B × P) ℂ) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    have hGp (M : Matrix (B × P) (B × P) ℂ) (i j : B × P) :
        Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
          ((U : Matrix (B × P) (B × P) ℂ)ᴴ * M * (U : Matrix (B × P) (B × P) ℂ)) i j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact continuous_finsetSum _ fun z _ =>
        (continuous_finsetSum _ fun w _ => (hE w i).star.mul continuous_const).mul (hE z j)
    rcases y with ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩
    have hcont : Continuous (fun Uplus => derivRightKernel Uplus G O ((b₁, b₂), (b₃, b₄))) := by
      unfold derivRightKernel
      refine continuous_finsetSum _ fun p₁ _ => continuous_finsetSum _ fun q₁ _ =>
        continuous_finsetSum _ fun p₂ _ => continuous_finsetSum _ fun q₂ _ => ?_
      exact continuous_const.mul
        (((continuous_const.mul (hGp G (b₄, q₂) (b₁, p₁))).mul (hGp G (b₂, q₁) (b₃, p₂))).add
          ((hGp (G * G) (b₄, q₂) (b₁, p₁)).mul continuous_const) |>.add
          (continuous_const.mul (hGp (G * G) (b₂, q₁) (b₃, p₂))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hphi0 :
      (∑ y : (B × B) × (B × B),
        (∫ Uplus, derivRightKernel Uplus G O y ∂μPlus) * basisVec 0 y) =
      ((mpsC5 μPlus O G : ℝ) : ℂ) := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun y _ => (hIntKern y).mul_const _]
    simp_rw [(sum_derivRightKernel_obs_mul_basisVec _ hG hO).1]
    rw [integral_complex_ofReal]; rfl
  have hphi1 :
      (∑ y : (B × B) × (B × B),
        (∫ Uplus, derivRightKernel Uplus G O y ∂μPlus) * basisVec 1 y) =
      ((mpsC6 μPlus O G : ℝ) : ℂ) := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun y _ => (hIntKern y).mul_const _]
    simp_rw [(sum_derivRightKernel_obs_mul_basisVec _ hG hO).2]
    rw [integral_complex_ofReal]; rfl
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC' : (Fintype.card B : ℂ) ^ 2 * (Fintype.card P : ℂ) ^ 2 - 1 ≠ 0 := by
    have h : ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
      rw [← mul_pow]; exact hqR.ne'
    exact_mod_cast h
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := by
    have : 0 < Fintype.card P := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  cases n with
  | zero => exact Fin.elim0 k
  | succ n' =>
      cases n' with
      | zero =>
          simp only [↓reduceIte] at hsite0
          simp only [matrixChain, Fin.val_zero, ↓reduceIte, Nat.sub_self,
            mpsGamma, pow_zero, sub_self, zero_div, mul_zero, add_zero, mul_one]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
          simp_rw [hsite0]
          have hsp :
              (∑ x : (B × B) × (B × B),
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) * basisVec 0 x +
                  (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) * basisVec 1 x) *
                (∫ Uplus, derivRightKernel Uplus G O x ∂μPlus)) =
              (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                  (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) *
                (∑ x, (∫ Uplus, derivRightKernel Uplus G O x ∂μPlus) * basisVec 0 x) +
              (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) *
                (∑ x, (∫ Uplus, derivRightKernel Uplus G O x ∂μPlus) * basisVec 1 x) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsp, hphi0, hphi1]
          unfold mpsWeingartenQ
          push_cast
          simp only [mul_pow]
          field_simp [hqC', hDne, hdne]
      | succ m' =>
          have htail_eq :
              (fun j : Fin (m' + 1) =>
                lift2x2 (B := B) (siteCoeff B (if cyclicShift k j.succ = k then O else 1))) =
              fun _ => lift2x2 (B := B) (siteCoeff B (1 : Matrix P P ℂ)) := by
            funext j
            have hne : cyclicShift k j.succ ≠ k := by
              intro h
              have h0 : j.succ = 0 := (cyclicShift k).injective (h.trans (cyclicShift_zero k).symm)
              exact Fin.succ_ne_zero j h0
            simp [hne]
          simp only [↓reduceIte] at hsite0
          change ((Matrix.of fun x y =>
              ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1) ⊗ₖ
                mpsDerivTransfer p.1 p.2 G p₀ (if k = k then O else 1)) x y ∂(μMinus.prod μPlus)) *
            matrixChain (fun j : Fin (m' + 1) =>
              lift2x2 (B := B) (siteCoeff B (if cyclicShift k j.succ = k then O else 1)))).trace = _
          simp only [Nat.add_sub_cancel, ↓reduceIte]
          rw [htail_eq, matrixChain_lift2x2]
          set R : Matrix (Fin 2) (Fin 2) ℂ :=
            matrixChain (fun _ : Fin m' => siteCoeff B (1 : Matrix P P ℂ) * gramB B) *
            siteCoeff B (1 : Matrix P P ℂ)
          have hmat :
              (Matrix.of fun x y =>
                ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ O ⊗ₖ
                  mpsDerivTransfer p.1 p.2 G p₀ O) x y ∂(μMinus.prod μPlus)) =
              Matrix.of fun x y =>
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) * basisVec 0 x +
                  (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) * basisVec 1 x) *
                (∫ Uplus, derivRightKernel Uplus G O y ∂μPlus) := by
            ext x y; exact hsite0 x y
          rw [hmat, trace_rank1_mul_lift2x2]
          have hxu (β : Fin 2) :
              (∑ x : (B × B) × (B × B), basisVec β x *
                (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) * basisVec 0 x +
                  (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) * basisVec 1 x)) =
              gramB B β 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              gramB B β 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) := by
            have hsp :
                (∑ x : (B × B) × (B × B), basisVec β x *
                  (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                      (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) * basisVec 0 x +
                    (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) * basisVec 1 x)) =
                (∑ x : (B × B) × (B × B), basisVec β x * basisVec 0 x) *
                  (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                      (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                (∑ x : (B × B) × (B × B), basisVec β x * basisVec 1 x) *
                  (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)) := by
              simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [hsp, sum_basisVec_mul, sum_basisVec_mul]
          simp only [Fin.sum_univ_two]
          rw [hphi0, hphi1, hxu 0, hxu 1]
          have hRgram : R * gramB B = (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' + 1) := by
            dsimp only [R]
            rw [Matrix.mul_assoc]
            change matrixChain (fun _ : Fin m' => transfer2x2 B 1) * transfer2x2 B 1 = _
            rw [matrixChain_const, ← pow_succ]
          have hcombine :
              (((mpsC5 μPlus O G : ℝ) : ℂ) * R 0 0 * (gramB B 0 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 0 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) +
                ((mpsC5 μPlus O G : ℝ) : ℂ) * R 0 1 * (gramB B 1 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 1 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
              (((mpsC6 μPlus O G : ℝ) : ℂ) * R 1 0 * (gramB B 0 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 0 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) +
                ((mpsC6 μPlus O G : ℝ) : ℂ) * R 1 1 * (gramB B 1 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  gramB B 1 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) =
              ((mpsC5 μPlus O G : ℝ) : ℂ) *
                ((R * gramB B) 0 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  (R * gramB B) 0 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) +
              ((mpsC6 μPlus O G : ℝ) : ℂ) *
                ((R * gramB B) 1 0 * (-(1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) *
                    (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1)))) +
                  (R * gramB B) 1 1 * (1 / (((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1))) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            ring
          rw [hcombine, hRgram, transfer2x2_one_pow hd (m' + 1)]
          simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            mpsWeingartenQ]
          push_cast
          simp only [mul_pow]
          field_simp [hqC', hDne, hdne]
          ring

/-! ### Group B helper: ONLY `U_+` is a 2-design (Cases 5, 2a, and boundary 2b) -/

/-- Master reduction for `U_+` 2-design when `n ≥ 2` (`n = m' + 2`):
`Var[∂_θ C] = (row 1 of transfer2x2 B O_k) * M_prefix * (siteCoeff B O_last * ![C₂, C₃])`. -/
private theorem full_mps_variance_Uplus_master [Nonempty B] (_hd : 2 ≤ Fintype.card P) {m' : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Plus : MatchesFirstMomentMeasure μPlus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin (m' + 2) → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin (m' + 2))
    (hSites₂ : ∀ j : Fin (m' + 2), j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let O_k : Matrix P P ℂ := if k = m then O else 1
    let O_last : Matrix P P ℂ := if cyclicShift k (Fin.last m').succ = m then O else 1
    let M_pref : Matrix (Fin 2) (Fin 2) ℂ :=
      matrixChain (fun i : Fin m' => transfer2x2 B (if cyclicShift k i.castSucc.succ = m then O else 1))
    let u_end : Fin 2 → ℂ := fun γ =>
      siteCoeff B O_last γ 0 * ((mpsC2 μMinus p₀ G : ℝ) : ℂ) +
        siteCoeff B O_last γ 1 * ((mpsC3 μMinus p₀ G : ℝ) : ℂ)
    ((((∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
        (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2) : ℝ) : ℂ) =
      (transfer2x2 B O_k * M_pref) 1 0 * u_end 0 + (transfer2x2 B O_k * M_pref) 1 1 * u_end 1 := by
  dsimp only
  rw [full_mps_lemma1_mean_zero_right μMinus μPlus hM1Plus μSites k m p₀ hO G hG θ Ucurve hAt hU,
    zero_pow (by decide : 2 ≠ 0), sub_zero]
  rw [(full_mps_second_moment_master μMinus μPlus μSites k m hSites₂ p₀ hO G θ Ucurve hAt hU).2]
  let O_k : Matrix P P ℂ := if k = m then O else 1
  have hsite0 (x y : (B × B) × (B × B)) :
      (∫ p, (mpsDerivTransfer p.1 p.2 G p₀ O_k ⊗ₖ mpsDerivTransfer p.1 p.2 G p₀ O_k) x y
        ∂(μMinus.prod μPlus)) =
      (∫ Uminus, derivLeftKernel Uminus G p₀ x ∂μMinus) *
        (siteCoeff B O_k 1 0 * basisVec 0 y + siteCoeff B O_k 1 1 * basisVec 1 y) := by
    rw [integral_prod _ (integrable_derivTwoCopy_prod G p₀ O_k x y)]
    simp_rw [integral_derivTwoCopy_Uplus_eq μPlus hM2Plus _ hG p₀ O_k x y, integral_mul_const]
    congr 1
    simp only [siteCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [weingartenM, obsDiag, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hIntLeft (x : (B × B) × (B × B)) :
      Integrable (fun Uminus => derivLeftKernel Uminus G p₀ x) μMinus := by
    have hE (i j : B × P) : Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
        (U : Matrix (B × P) (B × P) ℂ) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    have hGm (M : Matrix (B × P) (B × P) ℂ) (i j : B × P) :
        Continuous (fun U : Matrix.unitaryGroup (B × P) ℂ =>
          ((U : Matrix (B × P) (B × P) ℂ) * M * (U : Matrix (B × P) (B × P) ℂ)ᴴ) i j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact continuous_finsetSum _ fun z _ =>
        (continuous_finsetSum _ fun w _ => (hE i w).mul continuous_const).mul (hE j z).star
    rcases x with ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩
    have hcont : Continuous (fun Uminus => derivLeftKernel Uminus G p₀ ((a₁, a₂), (a₃, a₄))) := by
      unfold derivLeftKernel
      exact (((continuous_const.mul (hGm G (a₁, p₀) (a₄, p₀))).mul (hGm G (a₃, p₀) (a₂, p₀))).add
        ((hGm (G * G) (a₁, p₀) (a₄, p₀)).mul continuous_const)).add
        (continuous_const.mul (hGm (G * G) (a₃, p₀) (a₂, p₀)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpsi0 :
      (∑ x : (B × B) × (B × B),
        basisVec 0 x * (∫ Uminus, derivLeftKernel Uminus G p₀ x ∂μMinus)) =
      ((mpsC2 μMinus p₀ G : ℝ) : ℂ) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun x _ => (hIntLeft x).const_mul _]
    simp_rw [(sum_derivLeftKernel_mul_basisVec _ hG p₀).1]
    rw [integral_complex_ofReal]; rfl
  have hpsi1 :
      (∑ x : (B × B) × (B × B),
        basisVec 1 x * (∫ Uminus, derivLeftKernel Uminus G p₀ x ∂μMinus)) =
      ((mpsC3 μMinus p₀ G : ℝ) : ℂ) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun x _ => (hIntLeft x).const_mul _]
    simp_rw [(sum_derivLeftKernel_mul_basisVec _ hG p₀).2]
    rw [integral_complex_ofReal]; rfl
  simp only [matrixChain, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  have htail := matrixChain_lift2x2 (B := B) (r := m')
    (fun j : Fin (m' + 1) => siteCoeff B (if cyclicShift k j.succ = m then O else 1))
  change ((Matrix.of fun x y =>
      ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ O_k ⊗ₖ mpsDerivTransfer p.1 p.2 G p₀ O_k) x y
        ∂(μMinus.prod μPlus)) *
    matrixChain (fun j : Fin (m' + 1) =>
      lift2x2 (B := B) (siteCoeff B (if cyclicShift k j.succ = m then O else 1)))).trace = _
  rw [htail]
  have hmat :
      (Matrix.of fun x y =>
        ∫ p, (mpsDerivTransfer p.1 p.2 G p₀ O_k ⊗ₖ mpsDerivTransfer p.1 p.2 G p₀ O_k) x y
          ∂(μMinus.prod μPlus)) =
      Matrix.of fun x y =>
        (∫ Uminus, derivLeftKernel Uminus G p₀ x ∂μMinus) *
          (siteCoeff B O_k 1 0 * basisVec 0 y + siteCoeff B O_k 1 1 * basisVec 1 y) := by
    ext x y; exact hsite0 x y
  rw [hmat, trace_rank1_mul_lift2x2]
  have hyrow (α : Fin 2) :
      (∑ y : (B × B) × (B × B),
        (siteCoeff B O_k 1 0 * basisVec 0 y + siteCoeff B O_k 1 1 * basisVec 1 y) * basisVec α y) =
      transfer2x2 B O_k 1 α := by
    have hsp :
        (∑ y : (B × B) × (B × B),
          (siteCoeff B O_k 1 0 * basisVec 0 y + siteCoeff B O_k 1 1 * basisVec 1 y) * basisVec α y) =
        siteCoeff B O_k 1 0 * (∑ y : (B × B) × (B × B), basisVec 0 y * basisVec α y) +
        siteCoeff B O_k 1 1 * (∑ y : (B × B) × (B × B), basisVec 1 y * basisVec α y) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsp, sum_basisVec_mul, sum_basisVec_mul]
    simp only [transfer2x2, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  rw [hyrow 0, hyrow 1, hpsi0, hpsi1]
  simp only [transfer2x2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

omit [DecidableEq B] [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)] in
/-- Helper algebra for Case 5 (Eq. B.32) and Case 2a (Eq. B.23):
`(row 1 of transfer2x2 B O) * T^L * (siteCoeff B 1 * ![C₂, C₃])`. -/
private theorem rowA_obs_mul_pow_mul_uend_one [Nonempty B] (hd : 2 ≤ Fintype.card P)
    {O : Matrix P P ℂ} (hO : O.IsHermitian) (L : ℕ) (C2 C3 : ℝ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let M : Matrix (Fin 2) (Fin 2) ℂ := transfer2x2 B O * (transfer2x2 B (1 : Matrix P P ℂ)) ^ L
    let u0 : ℂ := siteCoeff B (1 : Matrix P P ℂ) 0 0 * (C2 : ℂ) +
      siteCoeff B (1 : Matrix P P ℂ) 0 1 * (C3 : ℂ)
    let u1 : ℂ := siteCoeff B (1 : Matrix P P ℂ) 1 0 * (C2 : ℂ) +
      siteCoeff B (1 : Matrix P P ℂ) 1 1 * (C3 : ℂ)
    M 1 0 * u0 + M 1 1 * u1 =
      (((1 / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O *
            (D * d ^ 2 * C2 - C3 +
              (-(C2 * d / D) + C3 * d) * (D * mpsXi D d * mpsGamma D d L + D ^ 2 * mpsEta D d ^ L)) +
          (O.trace.re) ^ 2 * (-(C2 / D) + C3) * (D ^ 2 - 1) * mpsEta D d ^ L) : ℝ) : ℂ) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC : ((Fintype.card B : ℂ) * (Fintype.card P : ℂ)) ^ 2 - 1 ≠ 0 := by
    have h : (((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) ^ 2 - 1 : ℝ) ≠ 0 := hqR.ne'
    exact_mod_cast h
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hO_tr : O.trace = (O.trace.re : ℂ) := isHermitian_trace_eq_ofReal hO
  have hO2_tr : (O * O).trace = ((O * O).trace.re : ℂ) := by
    have hH : (O * O).IsHermitian := by
      change (O * O)ᴴ = _; rw [Matrix.conjTranspose_mul, hO.eq]
    exact isHermitian_trace_eq_ofReal hH
  dsimp only
  rw [transfer2x2_obs_eq hd O, transfer2x2_one_pow hd L]
  simp only [siteCoeff, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [weingartenM, obsDiag, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.trace_one, Matrix.mul_one]
  conv_lhs => rw [hO_tr, hO2_tr]
  rw [tracelessHSNormSq_eq_trace_sub hO]
  unfold mpsWeingartenQ
  push_cast
  field_simp [hqC, hDne, hdne]
  ring

/-! ### Case 5: On-site (`k = m`), ONLY `U_+` is a 2-design (`n ≥ 2`, Eq. B.32) -/

/-- **Case 5 (Appendix B Eq. B.32)**: On-site derivative (`k = m`, `n ≥ 2`) when only `U_+` is
a unitary 2-design and `U_-` follows any Borel probability measure `μMinus`. -/
theorem full_mps_variance_onsite_Uplus [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ} (hn : 2 ≤ n)
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Plus : MatchesFirstMomentMeasure μPlus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k : Fin n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let C2 : ℝ := mpsC2 μMinus p₀ G
    let C3 : ℝ := mpsC3 μMinus p₀ G
    (∫ ω, (mpsCostDeriv k k p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k k p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 =
      (1 / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O *
            (D * d ^ 2 * C2 - C3 +
              (-(C2 * d / D) + C3 * d) *
                (D * mpsXi D d * mpsGamma D d (n - 2) + D ^ 2 * mpsEta D d ^ (n - 2))) +
          (O.trace.re) ^ 2 * (D ^ 2 - 1) * mpsEta D d ^ (n - 2) * (-(C2 / D) + C3)) := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 2 := ⟨n - 2, by omega⟩
  dsimp only
  apply Complex.ofReal_injective
  have hmas := full_mps_variance_Uplus_master hd μMinus μPlus hM1Plus hM2Plus μSites k k hSites₂
    p₀ hO hG θ Ucurve hAt hU
  rw [hmas]
  have hlast_ne : cyclicShift k (Fin.last m').succ ≠ k := by
    intro h
    have h0 := (cyclicShift k).injective (h.trans (cyclicShift_zero k).symm)
    exact Fin.succ_ne_zero _ h0
  have hpref :
      matrixChain (fun i : Fin m' =>
        transfer2x2 B (if cyclicShift k i.castSucc.succ = k then O else 1)) =
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ m' := by
    have hfun : (fun i : Fin m' =>
        transfer2x2 B (if cyclicShift k i.castSucc.succ = k then O else 1)) =
        fun _ => transfer2x2 B (1 : Matrix P P ℂ) := by
      funext i
      have hne : cyclicShift k i.castSucc.succ ≠ k := by
        intro h
        have h0 := (cyclicShift k).injective (h.trans (cyclicShift_zero k).symm)
        exact Fin.succ_ne_zero _ h0
      simp [hne]
    rw [hfun, matrixChain_const]
  simp only [↓reduceIte, hlast_ne, hpref, Nat.add_sub_cancel]
  rw [rowA_obs_mul_pow_mul_uend_one hd hO m' (mpsC2 μMinus p₀ G) (mpsC3 μMinus p₀ G)]
  push_cast
  ring

/-! ### Case 2a: Off-site (`1 ≤ Δ ≤ n - 2`), ONLY `U_+` is a 2-design (Eq. B.23) -/

/-- **Case 2a (Appendix B Eq. B.23)**: Off-site derivative (`k ≠ m`, `1 ≤ Δ ≤ n - 2`) when only
`U_+` is a unitary 2-design and `U_-` follows any Borel probability measure `μMinus`. -/
theorem full_mps_variance_offsite_Uplus [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Plus : MatchesFirstMomentMeasure μPlus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (hkm : k ≠ m) (hΔ : cyclicDist k m + 2 ≤ n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let Δ : ℕ := cyclicDist k m
    let C2 : ℝ := mpsC2 μMinus p₀ G
    let C3 : ℝ := mpsC3 μMinus p₀ G
    (∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 =
      (mpsEta D d ^ Δ / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O *
            (C2 * D * d ^ 2 - C3 +
              (-(C2 * d / D) + C3 * d) *
                (D * mpsXi D d * mpsGamma D d (n - Δ - 2) + D ^ 2 * mpsEta D d ^ (n - Δ - 2))) +
          (O.trace.re) ^ 2 * (-(C2 / D) + C3) * (D ^ 2 - 1) * mpsEta D d ^ (n - Δ - 2)) := by
  have hΔ_pos : 1 ≤ cyclicDist k m := by
    have hne : cyclicDist k m ≠ 0 := by
      intro h0; exact hkm ((cyclicDist_eq_zero_iff k m).mp h0)
    omega
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 2 := ⟨n - 2, by omega⟩
  dsimp only
  apply Complex.ofReal_injective
  have hmas := full_mps_variance_Uplus_master hd μMinus μPlus hM1Plus hM2Plus μSites k m hSites₂
    p₀ hO hG θ Ucurve hAt hU
  rw [hmas]
  have hlast_ne : cyclicShift k (Fin.last m').succ ≠ m := by
    intro h
    have hsym : (Fin.last m').succ = (cyclicShift k).symm m := by
      apply (cyclicShift k).injective; simpa using h
    have hv := congrArg Fin.val hsym
    change m' + 1 = cyclicDist k m at hv
    omega
  -- Split M_pref of length m' into (Δ - 1) + 1 + (m' - Δ)
  have hpref :
      matrixChain (fun i : Fin m' =>
        transfer2x2 B (if cyclicShift k i.castSucc.succ = m then O else 1)) =
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ (cyclicDist k m - 1) *
      transfer2x2 B O *
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ (m' - cyclicDist k m) := by
    let L₁ : ℕ := cyclicDist k m - 1
    let L₂ : ℕ := m' - cyclicDist k m
    have hlen : m' = L₁ + (1 + L₂) := by omega
    have hcast_eq :
        matrixChain (fun i : Fin m' =>
          transfer2x2 B (if cyclicShift k i.castSucc.succ = m then O else 1)) =
        matrixChain (fun i : Fin (L₁ + (1 + L₂)) =>
          transfer2x2 B (if cyclicShift k ⟨i.val + 1, by omega⟩ = m then O else 1)) := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (F : Fin a → Matrix (Fin 2) (Fin 2) ℂ)
          (G' : Fin b → Matrix (Fin 2) (Fin 2) ℂ),
          (∀ i : Fin a, F i = G' (Fin.cast hab i)) → matrixChain F = matrixChain G' := by
        intro a b hab; subst hab; intro F G' hFG; congr 1; funext i; exact hFG i
      exact hgen m' (L₁ + (1 + L₂)) hlen _ _ (fun _ => rfl)
    rw [hcast_eq, matrixChain_add, matrixChain_add]
    have hleft :
        (fun i : Fin L₁ =>
          transfer2x2 B (if cyclicShift k ⟨(Fin.castAdd (1 + L₂) i).val + 1, by omega⟩ = m
            then O else 1)) = fun _ => transfer2x2 B (1 : Matrix P P ℂ) := by
      funext i
      have hne : cyclicShift k ⟨i.val + 1, by omega⟩ ≠ m := by
        intro h
        have hv := congrArg Fin.val ((cyclicShift k).injective (by simpa using h) :
          (⟨i.val + 1, by omega⟩ : Fin (m' + 2)) = (cyclicShift k).symm m)
        change i.val + 1 = cyclicDist k m at hv
        have := i.isLt; omega
      simp [hne]
    have hmid :
        matrixChain (fun i : Fin 1 =>
          transfer2x2 B (if cyclicShift k ⟨(Fin.natAdd L₁ (Fin.castAdd L₂ i)).val + 1, by omega⟩ = m
            then O else 1)) = transfer2x2 B O := by
      simp only [matrixChain, Matrix.mul_one, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero, add_zero]
      have hidx : (⟨L₁ + 1, by omega⟩ : Fin (m' + 2)) = ⟨cyclicDist k m, cyclicDist_lt k m⟩ := by
        ext; simp [L₁]; omega
      rw [hidx, cyclicShift_cyclicDist]; simp
    have hright :
        (fun j : Fin L₂ =>
          transfer2x2 B (if cyclicShift k ⟨(Fin.natAdd L₁ (Fin.natAdd 1 j)).val + 1, by omega⟩ = m
            then O else 1)) = fun _ => transfer2x2 B (1 : Matrix P P ℂ) := by
      funext j
      simp only [Fin.val_natAdd]
      have hne : cyclicShift k ⟨L₁ + (1 + j.val) + 1, by omega⟩ ≠ m := by
        intro h
        have hv := congrArg Fin.val ((cyclicShift k).injective (by simpa using h) :
          (⟨L₁ + (1 + j.val) + 1, by omega⟩ : Fin (m' + 2)) = (cyclicShift k).symm m)
        change L₁ + (1 + j.val) + 1 = cyclicDist k m at hv
        omega
      simp [hne]
    rw [hleft, matrixChain_const, hmid, hright, matrixChain_const, Matrix.mul_assoc]
  simp only [hkm, ↓reduceIte, hlast_ne, hpref]
  let T : Matrix (Fin 2) (Fin 2) ℂ := transfer2x2 B (1 : Matrix P P ℂ)
  have hpow : T * (T ^ (cyclicDist k m - 1) * transfer2x2 B O * T ^ (m' - cyclicDist k m)) =
      T ^ cyclicDist k m * (transfer2x2 B O * T ^ (m' - cyclicDist k m)) := by
    have hp : T * T ^ (cyclicDist k m - 1) = T ^ cyclicDist k m := by
      rw [← pow_succ', Nat.sub_add_cancel hΔ_pos]
    simp only [← Matrix.mul_assoc, hp]
  rw [hpow]
  have hrow1 (j : Fin 2) :
      (T ^ cyclicDist k m * (transfer2x2 B O * T ^ (m' - cyclicDist k m))) 1 j =
      ((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
        (transfer2x2 B O * T ^ (m' - cyclicDist k m)) 1 j := by
    dsimp only [T]
    rw [transfer2x2_one_pow hd (cyclicDist k m)]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
  rw [hrow1 0, hrow1 1]
  have hpull :
      (((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
          (transfer2x2 B O * T ^ (m' - cyclicDist k m)) 1 0) *
          (siteCoeff B (1 : Matrix P P ℂ) 0 0 * ((mpsC2 μMinus p₀ G : ℝ) : ℂ) +
            siteCoeff B (1 : Matrix P P ℂ) 0 1 * ((mpsC3 μMinus p₀ G : ℝ) : ℂ)) +
        (((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
          (transfer2x2 B O * T ^ (m' - cyclicDist k m)) 1 1) *
          (siteCoeff B (1 : Matrix P P ℂ) 1 0 * ((mpsC2 μMinus p₀ G : ℝ) : ℂ) +
            siteCoeff B (1 : Matrix P P ℂ) 1 1 * ((mpsC3 μMinus p₀ G : ℝ) : ℂ)) =
      ((mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m : ℝ) : ℂ) *
        ((transfer2x2 B O * T ^ (m' - cyclicDist k m)) 1 0 *
            (siteCoeff B (1 : Matrix P P ℂ) 0 0 * ((mpsC2 μMinus p₀ G : ℝ) : ℂ) +
              siteCoeff B (1 : Matrix P P ℂ) 0 1 * ((mpsC3 μMinus p₀ G : ℝ) : ℂ)) +
          (transfer2x2 B O * T ^ (m' - cyclicDist k m)) 1 1 *
            (siteCoeff B (1 : Matrix P P ℂ) 1 0 * ((mpsC2 μMinus p₀ G : ℝ) : ℂ) +
              siteCoeff B (1 : Matrix P P ℂ) 1 1 * ((mpsC3 μMinus p₀ G : ℝ) : ℂ))) := by
    ring
  rw [hpull, rowA_obs_mul_pow_mul_uend_one hd hO (m' - cyclicDist k m)
    (mpsC2 μMinus p₀ G) (mpsC3 μMinus p₀ G)]
  have hsub : m' + 2 - cyclicDist k m - 2 = m' - cyclicDist k m := by omega
  rw [hsub]
  push_cast
  ring

/-! ### Case 2b: Off-site boundary (`Δ = n - 1`), ONLY `U_+` is a 2-design -/

/-- **Case 2b (Boundary case `Δ = n - 1`, `n ≥ 2`)**: When only `U_+` is a 2-design and the
observable site `m` immediately precedes the derivative site `k` on the periodic ring
(`cyclicDist k m = n - 1`), the exact gradient variance equals
`(η^{n-1} / q) * (C₃ Re Tr(O²) - (C₂ / (D d)) (Re Tr O)²)`. -/
theorem full_mps_variance_offsite_Uplus_boundary [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Plus : MatchesFirstMomentMeasure μPlus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (hkm : k ≠ m) (hΔ : cyclicDist k m = n - 1)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let C2 : ℝ := mpsC2 μMinus p₀ G
    let C3 : ℝ := mpsC3 μMinus p₀ G
    (∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 =
      (mpsEta D d ^ (n - 1) / mpsWeingartenQ D d) *
        (C3 * (O * O).trace.re - (C2 / (D * d)) * (O.trace.re) ^ 2) := by
  have hn2 : 2 ≤ n := by
    have hΔ_pos : 1 ≤ cyclicDist k m := by
      have hne : cyclicDist k m ≠ 0 := by
        intro h0; exact hkm ((cyclicDist_eq_zero_iff k m).mp h0)
      omega
    omega
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 2 := ⟨n - 2, by omega⟩
  dsimp only
  apply Complex.ofReal_injective
  have hmas := full_mps_variance_Uplus_master hd μMinus μPlus hM1Plus hM2Plus μSites k m hSites₂
    p₀ hO hG θ Ucurve hAt hU
  rw [hmas]
  have hlast_eq : cyclicShift k (Fin.last m').succ = m := by
    have hidx : (Fin.last m').succ = ⟨cyclicDist k m, cyclicDist_lt k m⟩ := by
      ext; simp [hΔ]
    rw [hidx]; exact cyclicShift_cyclicDist k m
  have hpref :
      matrixChain (fun i : Fin m' =>
        transfer2x2 B (if cyclicShift k i.castSucc.succ = m then O else 1)) =
      (transfer2x2 B (1 : Matrix P P ℂ)) ^ m' := by
    have hfun : (fun i : Fin m' =>
        transfer2x2 B (if cyclicShift k i.castSucc.succ = m then O else 1)) =
        fun _ => transfer2x2 B (1 : Matrix P P ℂ) := by
      funext i
      have hne : cyclicShift k i.castSucc.succ ≠ m := by
        intro h
        have hv := congrArg Fin.val ((cyclicShift k).injective (by simpa using h) :
          i.castSucc.succ = (cyclicShift k).symm m)
        change i.val + 1 = cyclicDist k m at hv
        have := i.isLt; omega
      simp [hne]
    rw [hfun, matrixChain_const]
  simp only [hkm, ↓reduceIte, hlast_eq, hpref]
  rw [← pow_succ', transfer2x2_one_pow hd (m' + 1)]
  have hO_tr : O.trace = (O.trace.re : ℂ) := isHermitian_trace_eq_ofReal hO
  have hO2_tr : (O * O).trace = ((O * O).trace.re : ℂ) := by
    have hH : (O * O).IsHermitian := by
      change (O * O)ᴴ = _; rw [Matrix.conjTranspose_mul, hO.eq]
    exact isHermitian_trace_eq_ofReal hH
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hqR : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) :=
    mpsWeingartenQ_pos hD hdR
  have hqC' : (Fintype.card B : ℂ) ^ 2 * (Fintype.card P : ℂ) ^ 2 - 1 ≠ 0 := by
    have h : ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
      rw [← mul_pow]; exact hqR.ne'
    exact_mod_cast h
  have hDne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card P : ℂ) ≠ 0 := by
    have : 0 < Fintype.card P := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  simp only [siteCoeff, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [weingartenM, obsDiag, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, zero_add, mpsWeingartenQ]
  conv_lhs => rw [hO_tr, hO2_tr]
  push_cast
  simp only [mul_pow]
  field_simp [hqC', hDne, hdne]
  ring

end AllSixVarianceCases

/-! ## Section 8: Unconditional Theorem 1, Corollaries 1–2, and MPS Theorem 2 (`c002`, `c003`, `c004`) -/

section UnconditionalMainTheorems

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
variable [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]

local instance : CompactSpace (Matrix.unitaryGroup (B × P) ℂ) :=
  isCompact_iff_compactSpace.mp complex_unitary_isCompact

/-- **Unconditional Theorem 1 (on-site exact sandwich, `c002`, Eq. 2.5)**:
Directly on the ACTUAL multi-site periodic MPS gradient variance (with zero reliance on
assuming Eq. B.35), for any traceless local Hermitian observable `O` (`Tr O = 0`), `D ≥ 1`,
`d ≥ 2`, the variance lies between two explicit `n`-independent rational functions of `(D, d)`
times `Δ(O)`. -/
theorem full_mps_theorem1_onsite_both_sandwich [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k : Fin n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian) (hOtr : O.trace = 0)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let V : ℝ :=
      (∫ ω, (mpsCostDeriv k k p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k k p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2
    tracelessHSNormSq O * (mpsGeneratorC4 G / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) ≤ V ∧
    V ≤ tracelessHSNormSq O * (mpsGeneratorC4 G * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hC4 : 0 ≤ mpsGeneratorC4 G := by
    rw [mpsGeneratorC4_eq_two_dim_mul_traceless hG]
    exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg G)
  dsimp only
  rw [full_mps_variance_onsite_both hd μMinus μPlus hM1Minus hM2Minus hM2Plus μSites k hSites₂
    p₀ hO hG θ Ucurve hAt hU, hOtr, Complex.zero_re, zero_pow (by decide : 2 ≠ 0)]
  exact mps_theorem1_traceless_sandwich hD hdR hC4 (tracelessHSNormSq_nonneg O) n

/-- **Unconditional Theorem 1 (Case 3 off-site both-2-design upper bound, `c002`)**:
For any `k ≠ m` and traceless Hermitian `O`, actual multi-site variance is bounded above
by `Δ(O) * (C₄ (D² - 1/d) / q²)`. -/
theorem full_mps_theorem1_offsite_both_upper [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (hkm : k ≠ m)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian) (hOtr : O.trace = 0)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    (∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 ≤
      tracelessHSNormSq O * (mpsGeneratorC4 G * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hC4 : 0 ≤ mpsGeneratorC4 G := by
    rw [mpsGeneratorC4_eq_two_dim_mul_traceless hG]
    exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg G)
  have hη := mpsEta_bounds hD hdR
  dsimp only
  rw [full_mps_variance_offsite_both hd μMinus μPlus hM1Minus hM2Minus hM2Plus μSites k m hkm
    hSites₂ p₀ hO hG θ Ucurve hAt hU, hOtr, Complex.zero_re, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_mul, add_zero]
  set L := n - 1 - cyclicDist k m
  have hsw := (mps_theorem1_traceless_sandwich hD hdR hC4 (tracelessHSNormSq_nonneg O) (L + 1)).2
  unfold mpsOnSiteBothDesignVar at hsw
  simp only [Nat.add_sub_cancel, zero_mul, add_zero] at hsw
  have hη_le : mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m ≤ 1 :=
    pow_le_one₀ hη.1 hη.2.1.le
  have hfac_nn : 0 ≤ (mpsGeneratorC4 G / mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) *
      (tracelessHSNormSq O * (-(1 / (Fintype.card P : ℝ)) +
        (Fintype.card B : ℝ) * mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
          mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L +
        (Fintype.card B : ℝ) ^ 2 * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L)) := by
    have hlo := (mps_theorem1_traceless_sandwich hD hdR hC4 (tracelessHSNormSq_nonneg O) (L + 1)).1
    unfold mpsOnSiteBothDesignVar at hlo
    simp only [Nat.add_sub_cancel, zero_mul, add_zero] at hlo
    have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
    have hpos : 0 ≤ tracelessHSNormSq O * (mpsGeneratorC4 G /
        (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1))) := by
      have : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1) := by positivity
      exact mul_nonneg (tracelessHSNormSq_nonneg O) (div_nonneg hC4 this.le)
    exact hpos.trans hlo
  calc
    (mpsGeneratorC4 G * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m /
        mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) *
      (tracelessHSNormSq O * (-(1 / (Fintype.card P : ℝ)) +
        (Fintype.card B : ℝ) * mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
          mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L +
        (Fintype.card B : ℝ) ^ 2 * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L))
        = mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ cyclicDist k m *
            ((mpsGeneratorC4 G / mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) *
              (tracelessHSNormSq O * (-(1 / (Fintype.card P : ℝ)) +
                (Fintype.card B : ℝ) * mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
                  mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L +
                (Fintype.card B : ℝ) ^ 2 * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L))) := by
          ring
    _ ≤ 1 * ((mpsGeneratorC4 G / mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) *
          (tracelessHSNormSq O * (-(1 / (Fintype.card P : ℝ)) +
            (Fintype.card B : ℝ) * mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
              mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L +
            (Fintype.card B : ℝ) ^ 2 * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L))) :=
          mul_le_mul_of_nonneg_right hη_le hfac_nn
    _ ≤ tracelessHSNormSq O * (mpsGeneratorC4 G *
          ((Fintype.card B : ℝ) ^ 2 - 1 / (Fintype.card P : ℝ)) /
          mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) := by
          rwa [one_mul]

/-- **Unconditional Theorem 1 (Case 1 off-site `U_-`-only 2-design upper bound, `c002`)**:
For any `k ≠ m` and traceless Hermitian `O`, actual variance is `≤ Δ(O) * (C₁ (D² - 1/d) / q²)`. -/
theorem full_mps_theorem1_offsite_Uminus_upper [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (hkm : k ≠ m)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian) (hOtr : O.trace = 0)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    (∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 ≤
      tracelessHSNormSq O * (mpsC1 μPlus G * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hC1 : 0 ≤ mpsC1 μPlus G :=
    integral_nonneg fun U => (mpsC1Integrand_bounds hG U).1
  have hη := mpsEta_bounds hD hdR
  dsimp only
  rw [full_mps_variance_offsite_Uminus hd μMinus μPlus hM1Minus hM2Minus μSites k m hkm hSites₂
    p₀ hO hG θ Ucurve hAt hU, hOtr, Complex.zero_re, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_mul, add_zero]
  set L := n - 1 - cyclicDist k m
  have hsw := (mps_theorem1_traceless_sandwich hD hdR hC1 (tracelessHSNormSq_nonneg O) (L + 1)).2
  unfold mpsOnSiteBothDesignVar at hsw
  simp only [Nat.add_sub_cancel, zero_mul, add_zero] at hsw
  have hη_le : mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (cyclicDist k m - 1) ≤ 1 :=
    pow_le_one₀ hη.1 hη.2.1.le
  have hfac_nn : 0 ≤ (mpsC1 μPlus G / mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) *
      (tracelessHSNormSq O * (-(1 / (Fintype.card P : ℝ)) +
        (Fintype.card B : ℝ) * mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
          mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L +
        (Fintype.card B : ℝ) ^ 2 * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L)) := by
    have hlo := (mps_theorem1_traceless_sandwich hD hdR hC1 (tracelessHSNormSq_nonneg O) (L + 1)).1
    unfold mpsOnSiteBothDesignVar at hlo
    simp only [Nat.add_sub_cancel, zero_mul, add_zero] at hlo
    have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
    have hpos : 0 ≤ tracelessHSNormSq O * (mpsC1 μPlus G /
        (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1))) := by
      have : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1) := by positivity
      exact mul_nonneg (tracelessHSNormSq_nonneg O) (div_nonneg hC1 this.le)
    exact hpos.trans hlo
  calc
    (mpsC1 μPlus G * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (cyclicDist k m - 1) /
        mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) *
      (tracelessHSNormSq O * (-(1 / (Fintype.card P : ℝ)) +
        (Fintype.card B : ℝ) * mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
          mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L +
        (Fintype.card B : ℝ) ^ 2 * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L))
        = mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (cyclicDist k m - 1) *
            ((mpsC1 μPlus G / mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) *
              (tracelessHSNormSq O * (-(1 / (Fintype.card P : ℝ)) +
                (Fintype.card B : ℝ) * mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
                  mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) L +
                (Fintype.card B : ℝ) ^ 2 * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ L))) := by
          ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hη_le hfac_nn
    _ ≤ _ := by rwa [one_mul]

/-- **Unconditional Theorem 1 (Case 4 on-site `U_-`-only 2-design upper bounds, `c002`, Eqs. G.19 & B.30)**:
Proves BOTH the general Hermitian finite-`n` bound (Eq. G.19) AND the exact finite-`n`
multiplicative `Δ(O)` upper bound for traceless Hermitian `O`! -/
theorem full_mps_theorem1_onsite_Uminus_upper [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Minus : MatchesFirstMomentMeasure μMinus)
    (hM2Minus : MatchesSecondMomentMeasure μMinus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k : Fin n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let V : ℝ :=
      (∫ ω, (mpsCostDeriv k k p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k k p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2
    V ≤ (4 * D * d * ‖G‖ ^ 2 / mpsWeingartenQ D d) *
          (tracelessHSNormSq O * (1 / (D * d) + mpsXi D d * mpsGamma D d (n - 1)) +
            D * ‖O‖ ^ 2 * mpsEta D d ^ (n - 1)) ∧
    (O.trace = 0 →
      V ≤ tracelessHSNormSq O *
        ((4 * D * ‖G‖ ^ 2 / mpsWeingartenQ D d) * (mpsXi D d / (1 - mpsEta D d) + D))) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
  have hη := mpsEta_bounds hD hdR
  have hD0 : (0 : ℝ) < (Fintype.card B : ℝ) := by linarith
  have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
  have hC5_nn : 0 ≤ mpsC5 μPlus O G := integral_nonneg fun U => (mpsC5Integrand_bounds hO hG U).1
  have hC5_le : mpsC5 μPlus O G ≤ 4 * (Fintype.card B : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O := by
    calc
      mpsC5 μPlus O G ≤ ∫ _, (4 * (Fintype.card B : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O) ∂μPlus :=
        integral_mono (integrable_mpsC5Integrand O G) (integrable_const _)
          (fun U => (mpsC5Integrand_bounds hO hG U).2)
      _ = 4 * (Fintype.card B : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O := by
        rw [integral_const, probReal_univ, one_smul]
  have hC6_nn : 0 ≤ mpsC6 μPlus O G := integral_nonneg fun U => (mpsC6Integrand_bounds hO hG U).1
  have hC6_le_tr : mpsC6 μPlus O G ≤ 4 * (Fintype.card B : ℝ) ^ 2 * ‖G‖ ^ 2 * (O * O).trace.re := by
    calc
      mpsC6 μPlus O G ≤ ∫ _, (4 * (Fintype.card B : ℝ) ^ 2 * ‖G‖ ^ 2 * (O * O).trace.re) ∂μPlus :=
        integral_mono (integrable_mpsC6Integrand O G) (integrable_const _)
          (fun U => (mpsC6Integrand_bounds hO hG U).2)
      _ = 4 * (Fintype.card B : ℝ) ^ 2 * ‖G‖ ^ 2 * (O * O).trace.re := by
        rw [integral_const, probReal_univ, one_smul]
  have hO2_le : (O * O).trace.re ≤ (Fintype.card P : ℝ) * ‖O‖ ^ 2 := by
    have hhs : hsNormSq O = (O * O).trace.re := by unfold hsNormSq; rw [hO.eq]
    rw [← hhs]; exact hsNormSq_le_card_mul_opNorm_sq O
  have hC6_le_op : mpsC6 μPlus O G ≤ 4 * (Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) * ‖G‖ ^ 2 * ‖O‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hO2_le (by positivity : 0 ≤ 4 * (Fintype.card B : ℝ) ^ 2 * ‖G‖ ^ 2)
    linarith
  have hxi_nn : 0 ≤ mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) := by
    unfold mpsXi; have : 0 ≤ (Fintype.card P : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg hD0.le this) hq.le
  have h1η_pos : 0 < 1 - mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) := by linarith [hη.2.1]
  have hΓ_nn : 0 ≤ mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1) := by
    unfold mpsGamma
    have hle : mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (n - 1) ≤ 1 :=
      pow_le_one₀ hη.1 hη.2.1.le
    exact div_nonneg (by linarith) h1η_pos.le
  have hΓ_le : mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1) ≤
      1 / (1 - mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ)) := by
    unfold mpsGamma
    have hnn : 0 ≤ mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (n - 1) := pow_nonneg hη.1 _
    exact div_le_div_of_nonneg_right (by linarith) h1η_pos.le
  have hηpow_nn : 0 ≤ mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (n - 1) := pow_nonneg hη.1 _
  have hηpow_le : mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ hη.1 hη.2.1.le
  dsimp only
  rw [full_mps_variance_onsite_Uminus hd μMinus μPlus hM1Minus hM2Minus μSites k hSites₂ p₀ hO hG
    θ Ucurve hAt hU]
  constructor
  · have hC5_le_d : mpsC5 μPlus O G ≤
        4 * (Fintype.card B : ℝ) * (Fintype.card P : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O := by
      have hd1 : (1 : ℝ) ≤ (Fintype.card P : ℝ) := by linarith
      have hnn : 0 ≤ 4 * (Fintype.card B : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O := by
        exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg O)
      nlinarith
    have hterm1 :
        mpsC5 μPlus O G * (-(1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ))) +
            mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
              mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1)) ≤
        (4 * (Fintype.card B : ℝ) * (Fintype.card P : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O) *
          (1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) +
            mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
              mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1)) := by
      have hsub_le : -(1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ))) +
            mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
              mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1) ≤
          1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) +
            mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
              mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1) := by
        have : 0 ≤ 1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) := by positivity
        linarith
      have hpos : 0 ≤ 1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) +
          mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
            mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1) := by
        have : 0 ≤ 1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) := by positivity
        linarith [mul_nonneg hxi_nn hΓ_nn]
      calc
        mpsC5 μPlus O G * (-(1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ))) +
              mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
                mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1))
            ≤ mpsC5 μPlus O G * (1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) +
                mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
                  mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1)) :=
              mul_le_mul_of_nonneg_left hsub_le hC5_nn
        _ ≤ _ := mul_le_mul_of_nonneg_right hC5_le_d hpos
    have hterm2 :
        mpsC6 μPlus O G * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (n - 1) ≤
          (4 * (Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) * ‖G‖ ^ 2 * ‖O‖ ^ 2) *
            mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (n - 1) :=
      mul_le_mul_of_nonneg_right hC6_le_op hηpow_nn
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (div_nonneg zero_le_one hq.le)
    calc
      _ ≤ _ := hsum
      _ = _ := by ring
  · intro hOtr
    have hO2_eq : (O * O).trace.re = tracelessHSNormSq O := by
      rw [tracelessHSNormSq_eq_trace_sub hO, hOtr, Complex.zero_re]
      simp
    rw [hO2_eq] at hC6_le_tr
    have hterm1 :
        mpsC5 μPlus O G * (-(1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ))) +
            mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
              mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1)) ≤
        (4 * (Fintype.card B : ℝ) * ‖G‖ ^ 2 * tracelessHSNormSq O) *
          (mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) /
            (1 - mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ))) := by
      have h1 : -(1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ))) +
            mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
              mpsGamma (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n - 1) ≤
          mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) /
            (1 - mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ)) := by
        have hpos : 0 ≤ 1 / ((Fintype.card B : ℝ) * (Fintype.card P : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hΓ_le hxi_nn
        rw [mul_one_div] at hmul
        linarith
      calc
        _ ≤ mpsC5 μPlus O G * (mpsXi (Fintype.card B : ℝ) (Fintype.card P : ℝ) /
              (1 - mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hC5_nn
        _ ≤ _ := mul_le_mul_of_nonneg_right hC5_le (div_nonneg hxi_nn h1η_pos.le)
    have hterm2 :
        mpsC6 μPlus O G * mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ (n - 1) ≤
          4 * (Fintype.card B : ℝ) ^ 2 * ‖G‖ ^ 2 * tracelessHSNormSq O := by
      calc
        _ ≤ mpsC6 μPlus O G * 1 := mul_le_mul_of_nonneg_left hηpow_le hC6_nn
        _ ≤ _ := by rwa [mul_one]
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (div_nonneg zero_le_one hq.le)
    calc
      _ ≤ _ := hsum
      _ = _ := by ring

/-- **Unconditional Theorem 1 (Case 5 on-site `U_+`-only 2-design sandwich, `c002`, Eq. B.32)**:
Exact `n`-independent lower & upper sandwich bounds on the actual multi-site variance when
only `U_+` is a 2-design (`n ≥ 2`, `Tr O = 0`). -/
theorem full_mps_theorem1_onsite_Uplus_sandwich [Nonempty B] (hd : 2 ≤ Fintype.card P)
    {n : ℕ} (hn : 2 ≤ n)
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Plus : MatchesFirstMomentMeasure μPlus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k : Fin n)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian) (hOtr : O.trace = 0)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let C2 : ℝ := mpsC2 μMinus p₀ G
    let C3 : ℝ := mpsC3 μMinus p₀ G
    let V : ℝ :=
      (∫ ω, (mpsCostDeriv k k p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k k p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2
    tracelessHSNormSq O * ((D * d * C2 + C3) / (mpsWeingartenQ D d * (D ^ 2 * d + 1))) ≤ V ∧
    V ≤ tracelessHSNormSq O * ((D * d * (d - 1) * C2 + (D ^ 2 * d - 1) * C3) / mpsWeingartenQ D d ^ 2) := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < (Fintype.card B : ℝ) := by linarith
  have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
  have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
  have hden : 0 < (Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1 := by positivity
  have hC2_nn : 0 ≤ mpsC2 μMinus p₀ G := integral_nonneg fun U => (mpsC2_C3_integrand_bounds p₀ hG U).1
  have hC3_sub : 0 ≤ -(mpsC2 μMinus p₀ G / (Fintype.card B : ℝ)) + mpsC3 μMinus p₀ G := by
    have hle : mpsC2 μMinus p₀ G ≤ (Fintype.card B : ℝ) * mpsC3 μMinus p₀ G := by
      calc
        mpsC2 μMinus p₀ G ≤ ∫ U, ((Fintype.card B : ℝ) * mpsC3Integrand p₀ G U) ∂μMinus :=
          integral_mono (integrable_mpsC2Integrand p₀ G)
            ((integrable_mpsC3Integrand p₀ G).const_mul _)
            (fun U => (mpsC2_C3_integrand_bounds p₀ hG U).2.2)
        _ = (Fintype.card B : ℝ) * mpsC3 μMinus p₀ G := integral_const_mul _ _
    have hsub := sub_nonneg.mpr hle
    have : -(mpsC2 μMinus p₀ G / (Fintype.card B : ℝ)) + mpsC3 μMinus p₀ G =
        ((Fintype.card B : ℝ) * mpsC3 μMinus p₀ G - mpsC2 μMinus p₀ G) / (Fintype.card B : ℝ) := by
      field_simp [hD0.ne']; ring
    rw [this]; exact div_nonneg hsub hD0.le
  dsimp only
  rw [full_mps_variance_onsite_Uplus hd hn μMinus μPlus hM1Plus hM2Plus μSites k hSites₂ p₀ hO hG
    θ Ucurve hAt hU, hOtr, Complex.zero_re, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_mul, zero_mul, add_zero]
  set D : ℝ := (Fintype.card B : ℝ)
  set d : ℝ := (Fintype.card P : ℝ)
  set C2 : ℝ := mpsC2 μMinus p₀ G
  set C3 : ℝ := mpsC3 μMinus p₀ G
  set F : ℝ := -(1 / d) + D * mpsXi D d * mpsGamma D d (n - 2) + D ^ 2 * mpsEta D d ^ (n - 2)
  have hF_bounds : mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)) ≤ F ∧ F ≤ D ^ 2 - 1 / d := by
    have hsw := mps_theorem1_traceless_sandwich hD hdR (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) (n - 1)
    unfold mpsOnSiteBothDesignVar at hsw
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hsw
    simp only [one_mul, zero_mul, add_zero] at hsw
    have hq2 : 0 < mpsWeingartenQ D d ^ 2 := sq_pos_of_pos hq
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hsw.1 hq2.le
      have hqne : mpsWeingartenQ D d ≠ 0 := hq.ne'
      have hlhs : mpsWeingartenQ D d ^ 2 * (1 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) =
          mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)) := by
        field_simp [hqne, hd0.ne', hden.ne']
      have hrhs : mpsWeingartenQ D d ^ 2 * (1 / mpsWeingartenQ D d ^ 2 * F) = F := by
        field_simp [hqne]
      change mpsWeingartenQ D d ^ 2 * (1 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) ≤
        mpsWeingartenQ D d ^ 2 * (1 / mpsWeingartenQ D d ^ 2 * F) at h1
      rw [hlhs, hrhs] at h1
      exact h1
    · have h2 := mul_le_mul_of_nonneg_left hsw.2 hq2.le
      have hqne : mpsWeingartenQ D d ≠ 0 := hq.ne'
      have hlhs : mpsWeingartenQ D d ^ 2 * (1 / mpsWeingartenQ D d ^ 2 * F) = F := by
        field_simp [hqne]
      have hrhs : mpsWeingartenQ D d ^ 2 * ((D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) = D ^ 2 - 1 / d := by
        field_simp [hqne]
      change mpsWeingartenQ D d ^ 2 * (1 / mpsWeingartenQ D d ^ 2 * F) ≤
        mpsWeingartenQ D d ^ 2 * ((D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) at h2
      rw [hlhs, hrhs] at h2
      exact h2
  have hdecomp :
      D * d ^ 2 * C2 - C3 + (-(C2 * d / D) + C3 * d) *
          (D * mpsXi D d * mpsGamma D d (n - 2) + D ^ 2 * mpsEta D d ^ (n - 2)) =
      (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F := by
    unfold mpsWeingartenQ; dsimp only [F]; field_simp [hD0.ne', hd0.ne']; ring
  rw [hdecomp]
  have hcoeff_nn : 0 ≤ d * (-(C2 / D) + C3) := mul_nonneg hd0.le hC3_sub
  constructor
  · have hstep : (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) *
        (mpsWeingartenQ D d / (d * (D ^ 2 * d + 1))) ≤
        (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F :=
      add_le_add_right (mul_le_mul_of_nonneg_left hF_bounds.1 hcoeff_nn) _
    have hlhs : (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) *
        (mpsWeingartenQ D d / (d * (D ^ 2 * d + 1))) =
        mpsWeingartenQ D d * (D * d * C2 + C3) / (D ^ 2 * d + 1) := by
      field_simp [hD0.ne', hd0.ne', hden.ne']; ring
    rw [hlhs] at hstep
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hstep (tracelessHSNormSq_nonneg O))
      (div_nonneg zero_le_one (sq_nonneg (mpsWeingartenQ D d)))
    have hsim : (1 / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O * (mpsWeingartenQ D d * (D * d * C2 + C3) / (D ^ 2 * d + 1))) =
        tracelessHSNormSq O * ((D * d * C2 + C3) / (mpsWeingartenQ D d * (D ^ 2 * d + 1))) := by
      field_simp [hq.ne', hden.ne']
    linarith
  · have hstep : (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F ≤
        (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * (D ^ 2 - 1 / d) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hF_bounds.2 hcoeff_nn) _
    have hrhs : (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * (D ^ 2 - 1 / d) =
        D * d * (d - 1) * C2 + (D ^ 2 * d - 1) * C3 := by
      unfold mpsWeingartenQ; field_simp [hD0.ne', hd0.ne']; ring
    rw [hrhs] at hstep
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hstep (tracelessHSNormSq_nonneg O))
      (div_nonneg zero_le_one (sq_nonneg (mpsWeingartenQ D d)))
    have hsim : (1 / mpsWeingartenQ D d ^ 2) *
        (tracelessHSNormSq O * (D * d * (d - 1) * C2 + (D ^ 2 * d - 1) * C3)) =
        tracelessHSNormSq O * ((D * d * (d - 1) * C2 + (D ^ 2 * d - 1) * C3) / mpsWeingartenQ D d ^ 2) := by
      ring
    linarith

/-- **Unconditional Theorem 1 (Case 2 off-site `U_+`-only 2-design upper bound, `c002`)**:
Uniform `n`-independent upper bound covering ALL off-site positions `k ≠ m` (BOTH
`1 ≤ Δ ≤ n - 2` AND the boundary `Δ = n - 1`!) for traceless Hermitian `O`. -/
theorem full_mps_theorem1_offsite_Uplus_upper [Nonempty B] (hd : 2 ≤ Fintype.card P) {n : ℕ}
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (μMinus μPlus : Measure (Matrix.unitaryGroup (B × P) ℂ))
    [IsProbabilityMeasure μMinus] [IsProbabilityMeasure μPlus]
    (hM1Plus : MatchesFirstMomentMeasure μPlus)
    (hM2Plus : MatchesSecondMomentMeasure μPlus)
    (μSites : Fin n → Measure (Matrix.unitaryGroup (B × P) ℂ))
    [∀ j, IsProbabilityMeasure (μSites j)]
    (k m : Fin n) (hkm : k ≠ m)
    (hSites₂ : ∀ j : Fin n, j ≠ k → MatchesSecondMomentMeasure (μSites j))
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian) (hOtr : O.trace = 0)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup (B × P) ℂ → ℝ → Matrix.unitaryGroup (B × P) ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix (B × P) (B × P) ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix (B × P) (B × P) ℂ)) i j) θ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    let C2 : ℝ := mpsC2 μMinus p₀ G
    let C3 : ℝ := mpsC3 μMinus p₀ G
    (∫ ω, (mpsCostDeriv k m p₀ O Ucurve θ ω) ^ 2 ∂(mpsProductMeasure μMinus μPlus μSites)) -
      (∫ ω, mpsCostDeriv k m p₀ O Ucurve θ ω ∂(mpsProductMeasure μMinus μPlus μSites)) ^ 2 ≤
      tracelessHSNormSq O *
        ((D * d * (d - 1) * C2 + (D ^ 2 * d ^ 2 - 1) * C3) / mpsWeingartenQ D d ^ 2) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < (Fintype.card B : ℝ) := by linarith
  have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
  have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
  have hη := mpsEta_bounds hD hdR
  have hC2_nn : 0 ≤ mpsC2 μMinus p₀ G := integral_nonneg fun U => (mpsC2_C3_integrand_bounds p₀ hG U).1
  have hC3_nn : 0 ≤ mpsC3 μMinus p₀ G := integral_nonneg fun U => (mpsC2_C3_integrand_bounds p₀ hG U).2.1
  have hC3_sub : 0 ≤ -(mpsC2 μMinus p₀ G / (Fintype.card B : ℝ)) + mpsC3 μMinus p₀ G := by
    have hle : mpsC2 μMinus p₀ G ≤ (Fintype.card B : ℝ) * mpsC3 μMinus p₀ G := by
      calc
        mpsC2 μMinus p₀ G ≤ ∫ U, ((Fintype.card B : ℝ) * mpsC3Integrand p₀ G U) ∂μMinus :=
          integral_mono (integrable_mpsC2Integrand p₀ G)
            ((integrable_mpsC3Integrand p₀ G).const_mul _)
            (fun U => (mpsC2_C3_integrand_bounds p₀ hG U).2.2)
        _ = (Fintype.card B : ℝ) * mpsC3 μMinus p₀ G := integral_const_mul _ _
    have hsub := sub_nonneg.mpr hle
    have : -(mpsC2 μMinus p₀ G / (Fintype.card B : ℝ)) + mpsC3 μMinus p₀ G =
        ((Fintype.card B : ℝ) * mpsC3 μMinus p₀ G - mpsC2 μMinus p₀ G) / (Fintype.card B : ℝ) := by
      field_simp [hD0.ne']; ring
    rw [this]; exact div_nonneg hsub hD0.le
  set D : ℝ := (Fintype.card B : ℝ)
  set d : ℝ := (Fintype.card P : ℝ)
  set C2 : ℝ := mpsC2 μMinus p₀ G
  set C3 : ℝ := mpsC3 μMinus p₀ G
  have hΔ_lt : cyclicDist k m < n := cyclicDist_lt k m
  by_cases hbound : cyclicDist k m + 2 ≤ n
  · rw [full_mps_variance_offsite_Uplus hd μMinus μPlus hM1Plus hM2Plus μSites k m hkm hbound
      hSites₂ p₀ hO hG θ Ucurve hAt hU, hOtr, Complex.zero_re, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_mul, zero_mul, add_zero]
    set L := n - cyclicDist k m - 2
    set F : ℝ := -(1 / d) + D * mpsXi D d * mpsGamma D d L + D ^ 2 * mpsEta D d ^ L
    have hF_bounds : 0 ≤ F ∧ F ≤ D ^ 2 - 1 / d := by
      have hsw := mps_theorem1_traceless_sandwich hD hdR (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 1) (L + 1)
      unfold mpsOnSiteBothDesignVar at hsw
      simp only [Nat.add_sub_cancel, one_mul, zero_mul, add_zero] at hsw
      have hq2 : 0 < mpsWeingartenQ D d ^ 2 := sq_pos_of_pos hq
      constructor
      · have hpos : 0 ≤ 1 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1)) := by
          have : 0 < mpsWeingartenQ D d * d * (D ^ 2 * d + 1) := by positivity
          exact div_nonneg zero_le_one this.le
        have h1 := hpos.trans hsw.1
        rw [one_div, inv_mul_eq_div, div_nonneg_iff] at h1
        rcases h1 with ⟨hF, _⟩ | ⟨_, hneg⟩
        · exact hF
        · linarith
      · have h2 := hsw.2
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hq2] at h2
        have hmul : (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2 * mpsWeingartenQ D d ^ 2 = D ^ 2 - 1 / d := by
          field_simp [hq.ne']
        linarith
    have hdecomp :
        C2 * D * d ^ 2 - C3 + (-(C2 * d / D) + C3 * d) *
            (D * mpsXi D d * mpsGamma D d L + D ^ 2 * mpsEta D d ^ L) =
        (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F := by
      unfold mpsWeingartenQ; dsimp only [F]; field_simp [hD0.ne', hd0.ne']; ring
    rw [hdecomp]
    have hbr_nn : 0 ≤ (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F :=
      add_nonneg (mul_nonneg (div_nonneg hq.le hD0.le) hC2_nn)
        (mul_nonneg (mul_nonneg hd0.le hC3_sub) hF_bounds.1)
    have hbr_le : (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F ≤
        D * d * (d - 1) * C2 + (D ^ 2 * d ^ 2 - 1) * C3 := by
      have h1 : (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F ≤
          (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * (D ^ 2 - 1 / d) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hF_bounds.2 (mul_nonneg hd0.le hC3_sub)) _
      have h2 : (mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * (D ^ 2 - 1 / d) =
          D * d * (d - 1) * C2 + (D ^ 2 * d - 1) * C3 := by
        unfold mpsWeingartenQ; field_simp [hD0.ne', hd0.ne']; ring
      have h3 : (D ^ 2 * d - 1) * C3 ≤ (D ^ 2 * d ^ 2 - 1) * C3 := by
        apply mul_le_mul_of_nonneg_right _ hC3_nn
        have hd2 : d ≤ d ^ 2 := by nlinarith
        have hD2 : (0 : ℝ) ≤ D ^ 2 := sq_nonneg D
        nlinarith
      linarith
    have hη_le : mpsEta D d ^ cyclicDist k m ≤ 1 := pow_le_one₀ hη.1 hη.2.1.le
    calc
      (mpsEta D d ^ cyclicDist k m / mpsWeingartenQ D d ^ 2) *
          (tracelessHSNormSq O * ((mpsWeingartenQ D d / D) * C2 + d * (-(C2 / D) + C3) * F))
          ≤ (1 / mpsWeingartenQ D d ^ 2) *
              (tracelessHSNormSq O * (D * d * (d - 1) * C2 + (D ^ 2 * d ^ 2 - 1) * C3)) := by
            have h1 := mul_le_mul_of_nonneg_left hbr_le (tracelessHSNormSq_nonneg O)
            have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη_le (sq_nonneg (mpsWeingartenQ D d)))
              (mul_nonneg (tracelessHSNormSq_nonneg O) hbr_nn)
            have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one (sq_nonneg (mpsWeingartenQ D d)))
            exact h2.trans h3
      _ = _ := by ring
  · have hΔ_eq : cyclicDist k m = n - 1 := by omega
    rw [full_mps_variance_offsite_Uplus_boundary hd μMinus μPlus hM1Plus hM2Plus μSites k m hkm
      hΔ_eq hSites₂ p₀ hO hG θ Ucurve hAt hU, hOtr, Complex.zero_re, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero]
    have hO2_eq : (O * O).trace.re = tracelessHSNormSq O := by
      rw [tracelessHSNormSq_eq_trace_sub hO, hOtr, Complex.zero_re]; simp
    rw [hO2_eq]
    have hη_le : mpsEta D d ^ (n - 1) ≤ 1 := pow_le_one₀ hη.1 hη.2.1.le
    have hq_eq : mpsWeingartenQ D d = D ^ 2 * d ^ 2 - 1 := by unfold mpsWeingartenQ; ring
    have hC2_term : 0 ≤ D * d * (d - 1) * C2 := by
      have hd1 : 0 ≤ d - 1 := by linarith
      positivity
    calc
      (mpsEta D d ^ (n - 1) / mpsWeingartenQ D d) * (C3 * tracelessHSNormSq O)
          ≤ (1 / mpsWeingartenQ D d) * (C3 * tracelessHSNormSq O) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη_le hq.le)
              (mul_nonneg hC3_nn (tracelessHSNormSq_nonneg O))
      _ = tracelessHSNormSq O * ((D ^ 2 * d ^ 2 - 1) * C3 / mpsWeingartenQ D d ^ 2) := by
            rw [← hq_eq]; field_simp [hq.ne']
      _ ≤ tracelessHSNormSq O *
            ((D * d * (d - 1) * C2 + (D ^ 2 * d ^ 2 - 1) * C3) / mpsWeingartenQ D d ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (tracelessHSNormSq_nonneg O)
            exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Concrete canonical Haar on-site variance function of `n : ℕ` (`n + 1` sites, site `0`
differentiated & measured, exponential-gate slice) for asymptotic `Filter.atTop` statements. -/
noncomputable def mpsHaarOnsiteVariance (B P : Type*) [Fintype B] [DecidableEq B]
    [Fintype P] [DecidableEq P]
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (p₀ : P) (G : Matrix (B × P) (B × P) ℂ) (hG : G.IsHermitian) (θ : ℝ)
    (O : Matrix P P ℂ) (n : ℕ) : ℝ :=
  (∫ ω, (mpsCostDeriv (0 : Fin (n + 1)) 0 p₀ O (mpsExpSlice G hG θ) θ ω) ^ 2
    ∂(mpsHaarMeasure (B := B) (P := P) (n + 1))) -
  (∫ ω, mpsCostDeriv (0 : Fin (n + 1)) 0 p₀ O (mpsExpSlice G hG θ) θ ω
    ∂(mpsHaarMeasure (B := B) (P := P) (n + 1))) ^ 2

/-- **Large-`n` limit of actual multi-site MPS variance (`c002`, Eq. B.36)**:
For fixed Hermitian `O` (even non-traceless!), as `n → ∞`, the actual `(n+1)`-site Haar MPS
on-site variance converges to `Δ(O) * C₄ / (q * d * (D² d + 1))`. -/
theorem full_mps_onsite_both_tendsto [Nonempty B] (hd : 2 ≤ Fintype.card P)
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (p₀ : P) {O : Matrix P P ℂ} (hO : O.IsHermitian)
    {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    Tendsto (fun n : ℕ => mpsHaarOnsiteVariance B P p₀ G hG θ O n) atTop
      (nhds (tracelessHSNormSq O *
        (mpsGeneratorC4 G / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))))) := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
  have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
  have hden : (0 : ℝ) < (Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1 := by positivity
  have hη := mpsEta_bounds hD hdR
  set D : ℝ := (Fintype.card B : ℝ)
  set d : ℝ := (Fintype.card P : ℝ)
  have hfun (n : ℕ) :
      mpsHaarOnsiteVariance B P p₀ G hG θ O n =
        tracelessHSNormSq O * (mpsGeneratorC4 G / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) +
          ((mpsGeneratorC4 G / mpsWeingartenQ D d ^ 2) *
            (tracelessHSNormSq O * (D ^ 2 * (D ^ 2 - 1) * d / (D ^ 2 * d + 1)) +
              (O.trace.re) ^ 2 * ((D ^ 2 - 1) / d))) * mpsEta D d ^ n := by
    unfold mpsHaarOnsiteVariance
    rw [full_mps_haar_variance_onsite_both hd (0 : Fin (n + 1)) p₀ hO hG θ]
    unfold mpsOnSiteBothDesignVar
    simp only [Nat.add_sub_cancel]
    rw [mps_finite_factor_eq hD hdR n]
    dsimp only [D, d] at *
    field_simp [hq.ne', hd0.ne', hden.ne']
    ring
  simp_rw [hfun]
  have hpow : Tendsto (fun n : ℕ => mpsEta D d ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hη.1 hη.2.1
  have hmul := hpow.const_mul ((mpsGeneratorC4 G / mpsWeingartenQ D d ^ 2) *
    (tracelessHSNormSq O * (D ^ 2 * (D ^ 2 - 1) * d / (D ^ 2 * d + 1)) +
      (O.trace.re) ^ 2 * ((D ^ 2 - 1) / d)))
  simpa using tendsto_const_nhds.add hmul

/-- **Unconditional Corollaries 1 & 2 (`c003`, finite-`n` dichotomy)**:
Directly on the ACTUAL multi-site Haar MPS gradient variance (with zero closed-form assumption),
exponential decay of `Δ(O_n)` implies exponential barren-plateau decay of gradient variance,
whereas inverse-polynomial lower bounds on `Δ(O_n)` imply inverse-polynomial lower bounds. -/
theorem full_mps_corollaries_dichotomy [Nonempty B] (hd : 2 ≤ Fintype.card P)
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (p₀ : P) {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    let D : ℝ := Fintype.card B
    let d : ℝ := Fintype.card P
    (∀ (O : ℕ → Matrix P P ℂ) (c r : ℝ),
      (∀ n, (O n).IsHermitian) → (∀ n, (O n).trace = 0) →
      (∀ n, tracelessHSNormSq (O n) ≤ c * r ^ n) →
      ∀ n, mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n ≤
        (c * (mpsGeneratorC4 G * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2)) * r ^ n) ∧
    (∀ (O : ℕ → Matrix P P ℂ) (c : ℝ) (k : ℕ),
      (∀ n : ℕ, (O n).IsHermitian) → (∀ n : ℕ, (O n).trace = 0) →
      (∀ n : ℕ, c / ((n : ℝ) + 1) ^ k ≤ tracelessHSNormSq (O n)) →
      ∀ n : ℕ, (c * (mpsGeneratorC4 G / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1)))) / ((n : ℝ) + 1) ^ k ≤
        mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hC4 : 0 ≤ mpsGeneratorC4 G := by
    rw [mpsGeneratorC4_eq_two_dim_mul_traceless hG]
    exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg G)
  constructor
  · intro O c r hOh hOtr hle n
    unfold mpsHaarOnsiteVariance
    rw [full_mps_haar_variance_onsite_both hd (0 : Fin (n + 1)) p₀ (hOh n) hG θ,
      hOtr n, Complex.zero_re, zero_pow (by decide : 2 ≠ 0)]
    have hsw := (mps_theorem1_traceless_sandwich hD hdR hC4 (tracelessHSNormSq_nonneg (O n)) (n + 1)).2
    have hconst_hi : 0 ≤ mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / (Fintype.card P : ℝ)) /
        mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2 := by
      have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
      have hDd : 1 / (Fintype.card P : ℝ) ≤ (Fintype.card B : ℝ) ^ 2 := by
        rw [div_le_iff₀ hd0]; nlinarith
      exact div_nonneg (mul_nonneg hC4 (sub_nonneg.mpr hDd)) (sq_nonneg _)
    calc
      mpsOnSiteBothDesignVar (Fintype.card B : ℝ) (Fintype.card P : ℝ) (n + 1)
          (mpsGeneratorC4 G) (tracelessHSNormSq (O n)) 0
          ≤ tracelessHSNormSq (O n) *
              (mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / (Fintype.card P : ℝ)) /
                mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) := hsw
      _ ≤ (c * r ^ n) *
              (mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / (Fintype.card P : ℝ)) /
                mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (hle n) hconst_hi
      _ = _ := by ring
  · intro O c k hOh hOtr hge n
    unfold mpsHaarOnsiteVariance
    rw [full_mps_haar_variance_onsite_both hd (0 : Fin (n + 1)) p₀ (hOh n) hG θ,
      hOtr n, Complex.zero_re, zero_pow (by decide : 2 ≠ 0)]
    have hsw := (mps_theorem1_traceless_sandwich hD hdR hC4 (tracelessHSNormSq_nonneg (O n)) (n + 1)).1
    have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
    have hconst_lo : 0 ≤ mpsGeneratorC4 G /
        (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1)) := by
      have : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1) := by positivity
      exact div_nonneg hC4 this.le
    calc
      (c * (mpsGeneratorC4 G /
          (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
            ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1)))) / ((n : ℝ) + 1) ^ k
          = (c / ((n : ℝ) + 1) ^ k) *
              (mpsGeneratorC4 G /
                (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
                  ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1))) := by ring
      _ ≤ tracelessHSNormSq (O n) *
              (mpsGeneratorC4 G /
                (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
                  ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (hge n) hconst_lo
      _ ≤ _ := hsw

/-- **Formal asymptotic Corollary 1 (`c003`, `asymptotic`)**:
If `Δ(O_n) = O(r^n)` (`0 ≤ r < 1`) for traceless Hermitian `O_n`, then the actual multi-site
Haar MPS gradient variance is `=O[atTop] (fun n => r ^ n)` and tends to `0`. -/
theorem full_mps_corollary1_isBigO_exp [Nonempty B] (hd : 2 ≤ Fintype.card P)
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (p₀ : P) {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (O : ℕ → Matrix P P ℂ) (hOh : ∀ n, (O n).IsHermitian) (hOtr : ∀ n, (O n).trace = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hO_exp : (fun n => tracelessHSNormSq (O n)) =O[atTop] (fun n => r ^ n)) :
    (fun n => mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n) =O[atTop] (fun n => r ^ n) ∧
    Tendsto (fun n => mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n) atTop (nhds 0) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hC4 : 0 ≤ mpsGeneratorC4 G := by
    rw [mpsGeneratorC4_eq_two_dim_mul_traceless hG]
    exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg G)
  set K : ℝ := mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / (Fintype.card P : ℝ)) /
    mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ 2
  have hK_nn : 0 ≤ K := by
    have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
    have hDd : 1 / (Fintype.card P : ℝ) ≤ (Fintype.card B : ℝ) ^ 2 := by
      rw [div_le_iff₀ hd0]; nlinarith
    exact div_nonneg (mul_nonneg hC4 (sub_nonneg.mpr hDd)) (sq_nonneg _)
  have hvar_nn (n : ℕ) : 0 ≤ mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n := by
    unfold mpsHaarOnsiteVariance
    rw [full_mps_haar_variance_onsite_both hd (0 : Fin (n + 1)) p₀ (hOh n) hG θ,
      hOtr n, Complex.zero_re, zero_pow (by decide : 2 ≠ 0)]
    have hlo := (mps_theorem1_traceless_sandwich hD hdR hC4 (tracelessHSNormSq_nonneg (O n)) (n + 1)).1
    have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
    have hpos : 0 ≤ tracelessHSNormSq (O n) * (mpsGeneratorC4 G /
        (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1))) := by
      have : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
          ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1) := by positivity
      exact mul_nonneg (tracelessHSNormSq_nonneg (O n)) (div_nonneg hC4 this.le)
    exact hpos.trans hlo
  have hvar_le (n : ℕ) : mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n ≤ tracelessHSNormSq (O n) * K := by
    unfold mpsHaarOnsiteVariance
    rw [full_mps_haar_variance_onsite_both hd (0 : Fin (n + 1)) p₀ (hOh n) hG θ,
      hOtr n, Complex.zero_re, zero_pow (by decide : 2 ≠ 0)]
    exact (mps_theorem1_traceless_sandwich hD hdR hC4 (tracelessHSNormSq_nonneg (O n)) (n + 1)).2
  have hO_var : (fun n => mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n) =O[atTop]
      (fun n => tracelessHSNormSq (O n)) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (hvar_nn n), Real.norm_of_nonneg (tracelessHSNormSq_nonneg (O n)), mul_comm]
    exact hvar_le n
  have hBigO := hO_var.trans hO_exp
  refine ⟨hBigO, ?_⟩
  exact hBigO.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)

/-- **Formal asymptotic Corollary 2 (`c003`, `asymptotic`)**:
If `c / (n + 1)^k ≤ Δ(O_n)` (`c > 0`) for traceless Hermitian `O_n` and non-scalar Hermitian
`G` (`C₄(G) > 0`), then `(fun n => 1 / ((n : ℝ) + 1)^k) =O[atTop] (actual multi-site MPS variance)`
(i.e. `Var[∂_θ C] = Ω(1 / (n + 1)^k)`). -/
theorem full_mps_corollary2_omega_inv_poly [Nonempty B] (hd : 2 ≤ Fintype.card P)
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (p₀ : P) {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (hC4 : 0 < mpsGeneratorC4 G)
    (θ : ℝ) (O : ℕ → Matrix P P ℂ) (hOh : ∀ n, (O n).IsHermitian) (hOtr : ∀ n, (O n).trace = 0)
    {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hge : ∀ n : ℕ, c / ((n : ℝ) + 1) ^ k ≤ tracelessHSNormSq (O n)) :
    (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k) =O[atTop]
      (fun n => mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n) := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
  set α : ℝ := c * (mpsGeneratorC4 G /
    (mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) * (Fintype.card P : ℝ) *
      ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1)))
  have hα_pos : 0 < α := by
    dsimp only [α]
    have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
    have hden : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) *
        (Fintype.card P : ℝ) * ((Fintype.card B : ℝ) ^ 2 * (Fintype.card P : ℝ) + 1) := by
      positivity
    exact mul_pos hc (div_pos hC4 hden)
  have hdich := (full_mps_corollaries_dichotomy hd p₀ hG θ).2 O c k hOh hOtr hge
  refine IsBigO.of_bound α⁻¹ (Eventually.of_forall fun n => ?_)
  have hpos1 : 0 ≤ 1 / ((n : ℝ) + 1) ^ k := by positivity
  have hbound := hdich n
  have hposV : 0 ≤ mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n :=
    le_trans (div_nonneg hα_pos.le (by positivity)) hbound
  rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hposV, le_inv_mul_iff₀ hα_pos]
  calc
    α * (1 / ((n : ℝ) + 1) ^ k) = α / ((n : ℝ) + 1) ^ k := by ring
    _ ≤ mpsHaarOnsiteVariance B P p₀ G hG θ (O n) n := hbound

/-! ### Unconditional MPS Theorem 2 (Linear XEB Haar average, `IsBigO`, Chebyshev, `c004`) -/

/-- **Unconditional MPS Theorem 2 (`c004`, finite-`n` Haar average)**:
Averaging the ACTUAL `n`-site Haar MPS linear-XEB gradient variance (with zero closed-form
assumption!) over an independent `n`-qubit Haar random unitary `V` is bounded above by
`(2 / (2^n + 1)) * (C₄ (D² - 1/2) / (4 D² - 1)²) ≤ (2 * C₄ (D² - 1/2) / (4 D² - 1)²) / 2^n`. -/
theorem full_mps_theorem2_linear_xeb_haar_bound [Nonempty B] (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    (k : Fin n) (p₀ : Fin 2)
    {G : Matrix (B × Fin 2) (B × Fin 2) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (ψ₀ : Fin 2 × (Fin (n - 1) → Fin 2) → ℂ) (hψ₀ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    let D : ℝ := Fintype.card B
    let V_mps (V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ) : ℝ :=
      (∫ ω, (mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ ω) ^ 2
        ∂(mpsHaarMeasure (B := B) (P := Fin 2) n)) -
      (∫ ω, mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ ω
        ∂(mpsHaarMeasure (B := B) (P := Fin 2) n)) ^ 2
    (∫ V, V_mps V ∂normalizedUnitaryHaar) ≤
      (2 / ((2 : ℝ) ^ n + 1)) * (mpsGeneratorC4 G * (D ^ 2 - 1 / 2) / mpsWeingartenQ D 2 ^ 2) ∧
    (∫ V, V_mps V ∂normalizedUnitaryHaar) ≤
      2 * (mpsGeneratorC4 G * (D ^ 2 - 1 / 2) / mpsWeingartenQ D 2 ^ 2) / (2 : ℝ) ^ n := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hd2 : 2 ≤ Fintype.card (Fin 2) := by simp
  have hC4 : 0 ≤ mpsGeneratorC4 G := by
    rw [mpsGeneratorC4_eq_two_dim_mul_traceless hG]
    exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg G)
  have hpoint (V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ) :
      (∫ ω, (mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ ω) ^ 2
        ∂(mpsHaarMeasure (B := B) (P := Fin 2) n)) -
      (∫ ω, mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ ω
        ∂(mpsHaarMeasure (B := B) (P := Fin 2) n)) ^ 2 =
      mpsOnSiteBothDesignVar (Fintype.card B : ℝ) 2 n (mpsGeneratorC4 G)
        (tracelessHSNormSq (linearXEBObservable V ψ₀)) 0 := by
    rw [full_mps_haar_variance_onsite_both hd2 k p₀ (linearXEBObservable_isHermitian V ψ₀) hG θ,
      linearXEBObservable_trace_eq_zero V ψ₀ hψ₀, Complex.zero_re, zero_pow (by decide : 2 ≠ 0),
      Fintype.card_fin]
    norm_num
  dsimp only
  simp_rw [hpoint]
  have h1 := mps_theorem2_linear_xeb_haar_bound n hn hD hC4 ψ₀ hψ₀
  have hF_nn : 0 ≤ mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / 2) /
      mpsWeingartenQ (Fintype.card B : ℝ) 2 ^ 2 := by
    have hD2 : (1 / 2 : ℝ) ≤ (Fintype.card B : ℝ) ^ 2 := by nlinarith
    exact div_nonneg (mul_nonneg hC4 (sub_nonneg.mpr hD2)) (sq_nonneg _)
  exact ⟨h1, h1.trans (linear_xeb_variance_exp_le n hF_nn)⟩

/-- Canonical `n`-indexed Haar-averaged actual `(n+1)`-site MPS linear-XEB gradient variance. -/
noncomputable def mpsLinearXEBHaarAvgVariance (B : Type*) [Fintype B] [DecidableEq B]
    [MeasurableSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    (p₀ : Fin 2) (G : Matrix (B × Fin 2) (B × Fin 2) ℂ) (hG : G.IsHermitian) (θ : ℝ)
    (ψ₀ : ∀ n : ℕ, Fin 2 × (Fin n → Fin 2) → ℂ) (n : ℕ) : ℝ :=
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin n → Fin 2)) ℂ) :=
    unitaryBorelSpace (Fin 2 × (Fin n → Fin 2))
  haveI : BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin n → Fin 2)) ℂ) := ⟨rfl⟩
  ∫ V : Matrix.unitaryGroup (Fin 2 × (Fin n → Fin 2)) ℂ,
    mpsHaarOnsiteVariance B (Fin 2) p₀ G hG θ (linearXEBObservable V (ψ₀ n)) n
    ∂normalizedUnitaryHaar

/-- **Formal asymptotic MPS Theorem 2 (`c004`, `asymptotic`)**:
For fixed bond dimension `D ≥ 1` and Hermitian generator `G`, the Haar-averaged actual
`(n + 1)`-site MPS linear-XEB gradient variance is `=O[atTop] (fun n => (2 : ℝ)⁻¹ ^ n)`
and converges exponentially to `0`. -/
theorem full_mps_theorem2_linear_xeb_isBigO [Nonempty B]
    [MeasurableSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    (p₀ : Fin 2) {G : Matrix (B × Fin 2) (B × Fin 2) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (ψ₀ : ∀ n : ℕ, Fin 2 × (Fin n → Fin 2) → ℂ) (hψ₀ : ∀ n, star (ψ₀ n) ⬝ᵥ (ψ₀ n) = 1) :
    (fun n : ℕ => mpsLinearXEBHaarAvgVariance B p₀ G hG θ ψ₀ n) =O[atTop]
      (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) ∧
    Tendsto (fun n : ℕ => mpsLinearXEBHaarAvgVariance B p₀ G hG θ ψ₀ n) atTop (nhds 0) := by
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hd2 : 2 ≤ Fintype.card (Fin 2) := by simp
  have hC4 : 0 ≤ mpsGeneratorC4 G := by
    rw [mpsGeneratorC4_eq_two_dim_mul_traceless hG]
    exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg G)
  set K : ℝ := mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / 2) /
    mpsWeingartenQ (Fintype.card B : ℝ) 2 ^ 2
  have hK_nn : 0 ≤ K := by
    have hD2 : (1 / 2 : ℝ) ≤ (Fintype.card B : ℝ) ^ 2 := by nlinarith
    exact div_nonneg (mul_nonneg hC4 (sub_nonneg.mpr hD2)) (sq_nonneg _)
  have hbound (n : ℕ) :
      0 ≤ mpsLinearXEBHaarAvgVariance B p₀ G hG θ ψ₀ n ∧
      mpsLinearXEBHaarAvgVariance B p₀ G hG θ ψ₀ n ≤ K * ((2 : ℝ)⁻¹) ^ n := by
    unfold mpsLinearXEBHaarAvgVariance
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin n → Fin 2)) ℂ) :=
      unitaryBorelSpace (Fin 2 × (Fin n → Fin 2))
    have : BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin n → Fin 2)) ℂ) := ⟨rfl⟩
    have hpoint (V : Matrix.unitaryGroup (Fin 2 × (Fin n → Fin 2)) ℂ) :
        mpsHaarOnsiteVariance B (Fin 2) p₀ G hG θ (linearXEBObservable V (ψ₀ n)) n =
          mpsOnSiteBothDesignVar (Fintype.card B : ℝ) 2 (n + 1) (mpsGeneratorC4 G)
            (tracelessHSNormSq (linearXEBObservable V (ψ₀ n))) 0 := by
      unfold mpsHaarOnsiteVariance
      rw [full_mps_haar_variance_onsite_both hd2 (0 : Fin (n + 1)) p₀
        (linearXEBObservable_isHermitian V (ψ₀ n)) hG θ,
        linearXEBObservable_trace_eq_zero V (ψ₀ n) (hψ₀ n), Complex.zero_re,
        zero_pow (by decide : 2 ≠ 0), Fintype.card_fin]
      norm_num
    simp_rw [hpoint]
    constructor
    · refine integral_nonneg fun V => ?_
      have hlo := (mps_theorem1_traceless_sandwich hD (by norm_num : (2 : ℝ) ≤ 2) hC4
        (tracelessHSNormSq_nonneg (linearXEBObservable V (ψ₀ n))) (n + 1)).1
      have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) 2 := mpsWeingartenQ_pos hD (by norm_num)
      have hpos : 0 ≤ tracelessHSNormSq (linearXEBObservable V (ψ₀ n)) *
          (mpsGeneratorC4 G / (mpsWeingartenQ (Fintype.card B : ℝ) 2 * 2 *
            ((Fintype.card B : ℝ) ^ 2 * 2 + 1))) := by
        have : 0 < mpsWeingartenQ (Fintype.card B : ℝ) 2 * 2 * ((Fintype.card B : ℝ) ^ 2 * 2 + 1) := by
          positivity
        exact mul_nonneg (tracelessHSNormSq_nonneg _) (div_nonneg hC4 this.le)
      exact hpos.trans hlo
    · let : MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n + 1 - 1) → Fin 2)) ℂ) :=
        unitaryBorelSpace (Fin 2 × (Fin (n + 1 - 1) → Fin 2))
      have : BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n + 1 - 1) → Fin 2)) ℂ) := ⟨rfl⟩
      have hle1 := mps_theorem2_linear_xeb_haar_bound (n + 1) (Nat.succ_pos n) hD hC4 (ψ₀ n) (hψ₀ n)
      have hle2 :
          (∫ V : Matrix.unitaryGroup (Fin 2 × (Fin n → Fin 2)) ℂ,
            mpsOnSiteBothDesignVar (Fintype.card B : ℝ) 2 (n + 1) (mpsGeneratorC4 G)
              (tracelessHSNormSq (linearXEBObservable V (ψ₀ n))) 0 ∂normalizedUnitaryHaar) ≤
          2 * K / (2 : ℝ) ^ (n + 1) :=
        hle1.trans (linear_xeb_variance_exp_le (n + 1) hK_nn)
      calc
        _ ≤ 2 * K / (2 : ℝ) ^ (n + 1) := hle2
        _ = K * ((2 : ℝ)⁻¹) ^ n := by
            rw [pow_succ', inv_pow]; ring
  have hBigO : (fun n : ℕ => mpsLinearXEBHaarAvgVariance B p₀ G hG θ ψ₀ n) =O[atTop]
      (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (hbound n).1, Real.norm_of_nonneg (by positivity)]
    exact (hbound n).2
  refine ⟨hBigO, ?_⟩
  exact hBigO.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- **Unconditional MPS Theorem 2 + Chebyshev concentration (`c004`, Eq. 2.4)**:
For every fixed `n`-qubit unitary `V`, the Chebyshev tail probability of the ACTUAL
`n`-site Haar MPS linear-XEB gradient satisfies `Prob_θ[|∂_θ χ(V)| ≥ δ] ≤ Δ(O_χ(V)) * K / δ²`,
whose Haar average over `V ~ U(2^n)` decays exponentially as `O(2^{-n} / δ²)`. -/
theorem full_mps_theorem2_linear_xeb_chebyshev [Nonempty B] (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × Fin 2) ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    (k : Fin n) (p₀ : Fin 2)
    {G : Matrix (B × Fin 2) (B × Fin 2) ℂ} (hG : G.IsHermitian) (θ : ℝ)
    (ψ₀ : Fin 2 × (Fin (n - 1) → Fin 2) → ℂ) (hψ₀ : star ψ₀ ⬝ᵥ ψ₀ = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let D : ℝ := Fintype.card B
    let K : ℝ := mpsGeneratorC4 G * (D ^ 2 - 1 / 2) / mpsWeingartenQ D 2 ^ 2
    (∀ V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ,
      (mpsHaarMeasure (B := B) (P := Fin 2) n).real
        {ω | δ ≤ |mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ ω|} ≤
      tracelessHSNormSq (linearXEBObservable V ψ₀) * K / δ ^ 2) ∧
    (∫ V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ,
      (tracelessHSNormSq (linearXEBObservable V ψ₀) * K / δ ^ 2) ∂normalizedUnitaryHaar) ≤
      2 * K / ((2 : ℝ) ^ n * δ ^ 2) := by
  dsimp only
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hd2 : 2 ≤ Fintype.card (Fin 2) := by simp
  have hDim : 1 < Fintype.card (B × Fin 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hB : 1 ≤ Fintype.card B := Fintype.card_pos
    omega
  have hC4 : 0 ≤ mpsGeneratorC4 G := by
    rw [mpsGeneratorC4_eq_two_dim_mul_traceless hG]
    exact mul_nonneg (by positivity) (tracelessHSNormSq_nonneg G)
  set D : ℝ := (Fintype.card B : ℝ)
  set K : ℝ := mpsGeneratorC4 G * (D ^ 2 - 1 / 2) / mpsWeingartenQ D 2 ^ 2
  have hK_nn : 0 ≤ K := by
    have hD2 : (1 / 2 : ℝ) ≤ D ^ 2 := by nlinarith
    exact div_nonneg (mul_nonneg hC4 (sub_nonneg.mpr hD2)) (sq_nonneg _)
  have : IsProbabilityMeasure (mpsHaarMeasure (B := B) (P := Fin 2) n) := by
    unfold mpsHaarMeasure mpsProductMeasure
    infer_instance
  constructor
  · intro V
    have hInt := (full_mps_second_moment_master (B := B) (P := Fin 2)
      normalizedUnitaryHaar normalizedUnitaryHaar (fun _ => normalizedUnitaryHaar) k k
      (fun _ _ => normalized_haar_matches_second_moment hDim) p₀
      (linearXEBObservable_isHermitian V ψ₀) G θ (mpsExpSlice G hG θ)
      (mpsExpSlice_at_self G hG θ) (mpsExpSlice_hasDerivAt G hG θ)).1
    have hcheb := gradient_chebyshev_bound (mpsHaarMeasure (B := B) (P := Fin 2) n)
      (mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ) hInt hδ
    have hmean := full_mps_lemma1_mean_zero_left (B := B) (P := Fin 2)
      normalizedUnitaryHaar normalizedUnitaryHaar normalized_haar_matches_first_moment
      (fun _ => normalizedUnitaryHaar) k k p₀ (linearXEBObservable_isHermitian V ψ₀) G hG θ
      (mpsExpSlice G hG θ) (mpsExpSlice_at_self G hG θ) (mpsExpSlice_hasDerivAt G hG θ)
    change (∫ ω, mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ ω
      ∂(mpsHaarMeasure (B := B) (P := Fin 2) n)) = 0 at hmean
    have hvar := full_mps_haar_variance_onsite_both (B := B) (P := Fin 2) hd2 k p₀
      (linearXEBObservable_isHermitian V ψ₀) hG θ
    change _ - _ ^ 2 = _ at hvar
    rw [hmean, zero_pow (by decide : 2 ≠ 0), sub_zero,
      linearXEBObservable_trace_eq_zero V ψ₀ hψ₀, Complex.zero_re,
      zero_pow (by decide : 2 ≠ 0), Fintype.card_fin] at hvar
    have hsw := (mps_theorem1_traceless_sandwich hD (by norm_num : (2 : ℝ) ≤ 2) hC4
      (tracelessHSNormSq_nonneg (linearXEBObservable V ψ₀)) n).2
    have h2 : (∫ ω, (mpsCostDeriv k k p₀ (linearXEBObservable V ψ₀) (mpsExpSlice G hG θ) θ ω) ^ 2
        ∂(mpsHaarMeasure (B := B) (P := Fin 2) n)) ≤
        tracelessHSNormSq (linearXEBObservable V ψ₀) * K := by
      rw [hvar]
      simp only [Nat.cast_ofNat]
      dsimp only [D, K] at hsw ⊢
      have hcomm : mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / 2) /
            mpsWeingartenQ (Fintype.card B : ℝ) 2 ^ 2 * tracelessHSNormSq (linearXEBObservable V ψ₀) =
          tracelessHSNormSq (linearXEBObservable V ψ₀) *
            (mpsGeneratorC4 G * ((Fintype.card B : ℝ) ^ 2 - 1 / 2) /
              mpsWeingartenQ (Fintype.card B : ℝ) 2 ^ 2) := by ring
      linarith [hsw, hcomm]
    exact hcheb.trans (div_le_div_of_nonneg_right h2 (sq_nonneg δ))
  · have hrewrite (V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ) :
        tracelessHSNormSq (linearXEBObservable V ψ₀) * K / δ ^ 2 =
          tracelessHSNormSq (linearXEBObservable V ψ₀) * (K / δ ^ 2) := by ring
    simp_rw [hrewrite, integral_mul_const,
      haar_avg_tracelessHSNormSq_linearXEB_qubits n hn ψ₀ hψ₀]
    have hle := linear_xeb_variance_exp_le n (div_nonneg hK_nn (sq_nonneg δ))
    calc
      (2 / ((2 : ℝ) ^ n + 1)) * (K / δ ^ 2) ≤ 2 * (K / δ ^ 2) / (2 : ℝ) ^ n := hle
      _ = 2 * K / ((2 : ℝ) ^ n * δ ^ 2) := by ring

end UnconditionalMainTheorems

/-! ## Section 9: Strictly disjoint standalone source errata witnesses -/

section SourceErrata

/-- **Source Erratum 1 (Appendix B Eq. B.33 missing square on `q`)**:
Equation (B.33) on p. 22 prints the large-`n` limit of Case 5 (on-site, only `U_+` is a 2-design)
with prefactor `ε(O) / q`, omitting the exponent `2` on `q²` that appears in Eq. (B.32) on
p. 21 and Eq. (G.24) on p. 53. For every `D ≥ 1`, `d ≥ 2`, and positive numerator, the printed
Eq. (B.33) differs from the true `n → ∞` limit of Eq. (B.32) by an exact factor `q = (Dd)² - 1 ≥ 3`. -/
theorem erratum_eq_B33_missing_square_on_q {D d epsO C2 C3 : ℝ}
    (hD : 1 ≤ D) (hd : 2 ≤ d) (heps : 0 < epsO)
    (hnum : 0 < D * d ^ 2 * C2 - C3 + (-(C2 / D) + C3) * (mpsXi D d * D * d / (1 - mpsEta D d))) :
    let printedB33 := (epsO / mpsWeingartenQ D d) *
      (D * d ^ 2 * C2 - C3 + (-(C2 / D) + C3) * (mpsXi D d * D * d / (1 - mpsEta D d)))
    let trueG24 := (epsO / mpsWeingartenQ D d ^ 2) *
      (D * d ^ 2 * C2 - C3 + (-(C2 / D) + C3) * (mpsXi D d * D * d / (1 - mpsEta D d)))
    printedB33 = mpsWeingartenQ D d * trueG24 ∧
    3 * trueG24 ≤ printedB33 ∧
    printedB33 ≠ trueG24 := by
  have hq_ge3 : 3 ≤ mpsWeingartenQ D d := by
    unfold mpsWeingartenQ
    have hDd : 2 ≤ D * d := by nlinarith
    nlinarith
  have hq_pos : 0 < mpsWeingartenQ D d := by linarith
  have htrue_pos :
      0 < (epsO / mpsWeingartenQ D d ^ 2) *
        (D * d ^ 2 * C2 - C3 + (-(C2 / D) + C3) * (mpsXi D d * D * d / (1 - mpsEta D d))) :=
    mul_pos (div_pos heps (sq_pos_of_pos hq_pos)) hnum
  have hrel :
      (epsO / mpsWeingartenQ D d) *
        (D * d ^ 2 * C2 - C3 + (-(C2 / D) + C3) * (mpsXi D d * D * d / (1 - mpsEta D d))) =
      mpsWeingartenQ D d *
        ((epsO / mpsWeingartenQ D d ^ 2) *
          (D * d ^ 2 * C2 - C3 + (-(C2 / D) + C3) * (mpsXi D d * D * d / (1 - mpsEta D d)))) := by
    field_simp [hq_pos.ne']
  refine ⟨hrel, ?_, ?_⟩
  · rw [hrel]; nlinarith
  · rw [hrel]; nlinarith

/-- **Source Erratum 2a (Theorem 1 Eq. 2.5 fails for non-traceless observables when `D ≥ 2`)**:
In the actual `n`-site periodic unitarily embedded MPS with `D ≥ 2`, `d ≥ 2`, and any
non-scalar Hermitian generator `G` (`C₄(G) > 0`), the identity observable `O = 1` satisfies
constant `(Tr O)² / d = d` and constant `‖O‖² = 1` (both growing slower than exponentially
in `n`), yet `Δ(1) = 0` while the ACTUAL multi-site Haar gradient variance is strictly positive
(`= C₄ d (D² - 1) η^{n-1} / q² > 0`) for EVERY `n ≥ 1`, refuting `Var[∂_θ C] ≤ Δ(O) * K`
for EVERY constant `K : ℝ`. -/
theorem erratum_theorem1_nontraceless_identity_counterexample
    {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
    (hD2 : 2 ≤ Fintype.card B) (hd : 2 ≤ Fintype.card P)
    [MeasurableSpace (Matrix.unitaryGroup (B × P) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (B × P) ℂ)]
    (p₀ : P) {G : Matrix (B × P) (B × P) ℂ} (hG : G.IsHermitian) (hC4 : 0 < mpsGeneratorC4 G)
    (θ : ℝ) (n : ℕ) :
    tracelessHSNormSq (1 : Matrix P P ℂ) = 0 ∧
    (((1 : Matrix P P ℂ).trace.re) ^ 2 / (Fintype.card P : ℝ)) = (Fintype.card P : ℝ) ∧
    0 < mpsHaarOnsiteVariance B P p₀ G hG θ (1 : Matrix P P ℂ) n ∧
    ∀ K : ℝ, ¬ (mpsHaarOnsiteVariance B P p₀ G hG θ (1 : Matrix P P ℂ) n ≤
      tracelessHSNormSq (1 : Matrix P P ℂ) * K) := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hD : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hD_ge2 : (2 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast hD2
  have hdR : (2 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hd
  have hq : 0 < mpsWeingartenQ (Fintype.card B : ℝ) (Fintype.card P : ℝ) := mpsWeingartenQ_pos hD hdR
  have hη_pos : 0 < mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) := by
    unfold mpsEta
    have hDsq : (0 : ℝ) < (Fintype.card B : ℝ) ^ 2 - 1 := by nlinarith
    have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
    exact div_pos (mul_pos hd0 hDsq) hq
  have hΔ0 : tracelessHSNormSq (1 : Matrix P P ℂ) = 0 := by
    rw [tracelessHSNormSq_eq_trace_sub Matrix.isHermitian_one, Matrix.mul_one, Matrix.trace_one]
    have hd0 : (Fintype.card P : ℝ) ≠ 0 := by linarith
    simp only [Complex.natCast_re]
    field_simp [hd0]
    ring
  have htr_const : (((1 : Matrix P P ℂ).trace.re) ^ 2 / (Fintype.card P : ℝ)) = (Fintype.card P : ℝ) := by
    rw [Matrix.trace_one]
    have hd0 : (Fintype.card P : ℝ) ≠ 0 := by linarith
    simp only [Complex.natCast_re]
    field_simp [hd0]
  have hvar_pos : 0 < mpsHaarOnsiteVariance B P p₀ G hG θ (1 : Matrix P P ℂ) n := by
    unfold mpsHaarOnsiteVariance
    rw [full_mps_haar_variance_onsite_both hd (0 : Fin (n + 1)) p₀ Matrix.isHermitian_one hG θ]
    unfold mpsOnSiteBothDesignVar
    rw [hΔ0, Matrix.trace_one, Nat.add_sub_cancel]
    simp only [zero_mul, zero_add, Complex.natCast_re]
    have hDsq : (0 : ℝ) < (Fintype.card B : ℝ) ^ 2 - 1 := by nlinarith
    have hd0 : (0 : ℝ) < (Fintype.card P : ℝ) := by linarith
    have hηpow : 0 < mpsEta (Fintype.card B : ℝ) (Fintype.card P : ℝ) ^ n := pow_pos hη_pos n
    positivity
  refine ⟨hΔ0, htr_const, hvar_pos, fun K hle => ?_⟩
  rw [hΔ0, zero_mul] at hle
  linarith

/-- **Source Erratum 2b (Theorem 1 Eq. 2.5 fails even with strictly positive `Δ(O_n) > 0`)**:
For `D = 2, d = 2` (`η = 2/5`) and `O_n = I_2 + (1/2)^n Z` (wait: `(1/2)^2 = 1/4 < 2/5`!):
- `(Tr O_n)² / 2 = 2` is constant in `n`,
- `‖O_n‖² ≤ 4` is uniformly bounded in `n`,
- `Δ(O_n) = 2 * (1/4)^n > 0` for all `n`,
YET for any non-scalar Hermitian generator `G` (`C₄(G) > 0`), the ratio
`Var[∂_θ C(O_n)] / Δ(O_n)` diverges to `+∞` as `n → ∞` (like `(8/5)^n`), so
`Var[∂_θ C(O_n)]` is NOT `O(Δ(O_n))` as `n → ∞`! -/
theorem erratum_theorem1_nontraceless_ratio_blowup
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)]
    (p₀ : Fin 2) {G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hG : G.IsHermitian) (hC4 : 0 < mpsGeneratorC4 G) (θ : ℝ) :
    let O : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n =>
      Matrix.diagonal ![(1 + ((1 / 2 : ℝ) ^ n : ℝ) : ℂ), (1 - ((1 / 2 : ℝ) ^ n : ℝ) : ℂ)]
    (∀ n, (O n).IsHermitian) ∧
    (∀ n, (((O n).trace.re) ^ 2 / 2) = 2) ∧
    (∀ n, ‖O n‖ ^ 2 ≤ 4) ∧
    (∀ n, tracelessHSNormSq (O n) = 2 * ((1 / 4 : ℝ) ^ n)) ∧
    Tendsto (fun n : ℕ => mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n /
      tracelessHSNormSq (O n)) atTop atTop ∧
    ¬ ((fun n : ℕ => mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n) =O[atTop]
      (fun n : ℕ => tracelessHSNormSq (O n))) := by
  let O : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n =>
    Matrix.diagonal fun x : Fin 2 =>
      (((if x = 0 then (1 : ℝ) + (1 / 2 : ℝ) ^ n else (1 : ℝ) - (1 / 2 : ℝ) ^ n) : ℝ) : ℂ)
  have hO_eq (n : ℕ) :
      Matrix.diagonal ![(1 + ((1 / 2 : ℝ) ^ n : ℝ) : ℂ), (1 - ((1 / 2 : ℝ) ^ n : ℝ) : ℂ)] = O n := by
    congr 1; funext x; fin_cases x <;> simp
  have hOh (n : ℕ) : (O n).IsHermitian := by
    change (O n)ᴴ = _
    dsimp only [O]
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext x; simp
  have hOtr (n : ℕ) : (O n).trace.re = 2 := by
    dsimp only [O]
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp; ring
  have hΔ (n : ℕ) : tracelessHSNormSq (O n) = 2 * (1 / 4 : ℝ) ^ n := by
    dsimp only [O]
    rw [tracelessHSNormSq_diagonal, Fin.sum_univ_two, Fin.sum_univ_two, Fintype.card_fin]
    have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [Fin.isValue, ↓reduceIte]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [h10, ↓reduceIte]
    calc
      (1 + (1 / 2 : ℝ) ^ n) ^ 2 + (1 - (1 / 2 : ℝ) ^ n) ^ 2 -
          (1 + (1 / 2 : ℝ) ^ n + (1 - (1 / 2 : ℝ) ^ n)) ^ 2 / 2
          = 2 * ((1 / 2 : ℝ) ^ n) ^ 2 := by ring
      _ = 2 * (1 / 4 : ℝ) ^ n := by rw [hpow]
  have hnorm (n : ℕ) : ‖O n‖ ^ 2 ≤ 4 := by
    have hle : ‖O n‖ ^ 2 ≤ hsNormSq (O n) := l2_opNorm_sq_le_hsNormSq (O n)
    have hhs : hsNormSq (O n) = 2 + 2 * (1 / 4 : ℝ) ^ n := by
      have h1 := tracelessHSNormSq_eq_trace_sub (hOh n)
      rw [hΔ n, hOtr n, Fintype.card_fin] at h1
      have hhs_eq : hsNormSq (O n) = (O n * O n).trace.re := by unfold hsNormSq; rw [(hOh n).eq]
      rw [hhs_eq]; norm_num at h1; linarith
    have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hratio_ge (n : ℕ) :
      (mpsGeneratorC4 G / 75) * ((8 / 5 : ℝ) ^ n) ≤
        mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n / tracelessHSNormSq (O n) := by
    unfold mpsHaarOnsiteVariance
    rw [full_mps_haar_variance_onsite_both (by simp : 2 ≤ Fintype.card (Fin 2))
      (0 : Fin (n + 1)) p₀ (hOh n) hG θ]
    unfold mpsOnSiteBothDesignVar
    rw [Fintype.card_fin, hΔ n, hOtr n, Nat.add_sub_cancel]
    have hq_val : mpsWeingartenQ (2 : ℝ) 2 = 15 := by unfold mpsWeingartenQ; norm_num
    have hη_val : mpsEta (2 : ℝ) 2 = 2 / 5 := by unfold mpsEta mpsWeingartenQ; norm_num
    have hF_nn : 0 ≤ -(1 / (2 : ℝ)) + 2 * mpsXi 2 2 * mpsGamma 2 2 n + 2 ^ 2 * mpsEta 2 2 ^ n := by
      rw [mps_finite_factor_eq (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 2) n]
      rw [hq_val, hη_val]
      have : 0 ≤ (2 / 5 : ℝ) ^ n := by positivity
      positivity
    simp only [Nat.cast_ofNat]
    rw [hq_val, hη_val]
    have hpos_den : 0 < 2 * (1 / 4 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ hpos_den]
    have hpow_id : (8 / 5 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (2 / 5 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have hterm1 : 0 ≤ 2 * (1 / 4 : ℝ) ^ n * (-(1 / 2) + 2 * mpsXi 2 2 * mpsGamma 2 2 n +
        2 ^ 2 * (2 / 5 : ℝ) ^ n) := mul_nonneg hpos_den.le (by rw [← hη_val]; exact hF_nn)
    have hcalc :
        mpsGeneratorC4 G / 75 * (8 / 5 : ℝ) ^ n * (2 * (1 / 4 : ℝ) ^ n) =
          mpsGeneratorC4 G / 15 ^ 2 * ((2 : ℝ) ^ 2 * ((2 ^ 2 - 1) / 2) * (2 / 5 : ℝ) ^ n) := by
      calc
        mpsGeneratorC4 G / 75 * (8 / 5 : ℝ) ^ n * (2 * (1 / 4 : ℝ) ^ n)
            = (2 * mpsGeneratorC4 G / 75) * ((8 / 5 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) := by ring
        _ = (2 * mpsGeneratorC4 G / 75) * (2 / 5 : ℝ) ^ n := by rw [hpow_id]
        _ = _ := by ring
    rw [hcalc]
    have hle2 : mpsGeneratorC4 G / 15 ^ 2 * (0 + (2 : ℝ) ^ 2 * ((2 ^ 2 - 1) / 2) * (2 / 5 : ℝ) ^ n) ≤
        mpsGeneratorC4 G / 15 ^ 2 *
          (2 * (1 / 4 : ℝ) ^ n * (-(1 / 2) + 2 * mpsXi 2 2 * mpsGamma 2 2 n +
            2 ^ 2 * (2 / 5 : ℝ) ^ n) +
            (2 : ℝ) ^ 2 * ((2 ^ 2 - 1) / 2) * (2 / 5 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hterm1 _) (div_nonneg hC4.le (sq_nonneg _))
    simpa only [zero_add] using hle2
  have htend : Tendsto (fun n : ℕ => mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n /
      tracelessHSNormSq (O n)) atTop atTop := by
    have hbase : Tendsto (fun n : ℕ => (mpsGeneratorC4 G / 75) * ((8 / 5 : ℝ) ^ n)) atTop atTop := by
      have h1 := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8 / 5)
      exact Filter.Tendsto.const_mul_atTop (div_pos hC4 (by norm_num)) h1
    exact tendsto_atTop_mono hratio_ge hbase
  have hnotBigO : ¬ ((fun n : ℕ => mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n) =O[atTop]
      (fun n : ℕ => tracelessHSNormSq (O n))) := by
    intro hO_big
    rw [isBigO_iff] at hO_big
    obtain ⟨C, hC⟩ := hO_big
    have hgt : ∀ᶠ n in atTop, C + 1 ≤
        mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n / tracelessHSNormSq (O n) :=
      htend.eventually (eventually_ge_atTop (C + 1))
    obtain ⟨n, hCn, hgn⟩ := (hC.and hgt).exists
    have hΔpos : 0 < tracelessHSNormSq (O n) := by rw [hΔ n]; positivity
    have hle1 : mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n ≤
        C * tracelessHSNormSq (O n) := by
      have h1 := (le_abs_self _).trans hCn
      rwa [Real.norm_of_nonneg hΔpos.le] at h1
    have hge1 : (C + 1) * tracelessHSNormSq (O n) ≤
        mpsHaarOnsiteVariance (Fin 2) (Fin 2) p₀ G hG θ (O n) n :=
      (le_div_iff₀ hΔpos).mp hgn
    nlinarith
  dsimp only
  simp_rw [hO_eq]
  refine ⟨hOh, fun n => ?_, hnorm, hΔ, htend, hnotBigO⟩
  rw [hOtr n]; norm_num

/-- **Source Erratum 3 (Boundary omission `Δ = n - 1` in Eq. B.23)**:
For Case 2 (off-site, only `U_+` is a 2-design) with `D = 1`, `d = 2`, `n = 2`, and `k = 0, m = 1`
(so `Δ = 1 = n - 1`), Eq. (B.23)'s exponent `n - Δ - 2` equals `-1` while `η = 0` (so `η^{-1}`
divides by zero), whereas the actual multi-site gradient variance equals `0` identically. -/
theorem erratum_eq_B23_boundary_delta_eq_n_sub_one
    [MeasurableSpace (Matrix.unitaryGroup (Fin 1 × Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 1 × Fin 2) ℂ)]
    (μMinus : Measure (Matrix.unitaryGroup (Fin 1 × Fin 2) ℂ))
    [IsProbabilityMeasure μMinus]
    (p₀ : Fin 2) {O : Matrix (Fin 2) (Fin 2) ℂ} (hO : O.IsHermitian)
    {G : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    cyclicDist (0 : Fin 2) (1 : Fin 2) = 1 ∧
    mpsEta (1 : ℝ) 2 = 0 ∧
    (∫ ω, (mpsCostDeriv (0 : Fin 2) (1 : Fin 2) p₀ O (mpsExpSlice G hG θ) θ ω) ^ 2
      ∂(mpsProductMeasure μMinus normalizedUnitaryHaar (fun _ => normalizedUnitaryHaar))) -
    (∫ ω, mpsCostDeriv (0 : Fin 2) (1 : Fin 2) p₀ O (mpsExpSlice G hG θ) θ ω
      ∂(mpsProductMeasure μMinus normalizedUnitaryHaar (fun _ => normalizedUnitaryHaar))) ^ 2 = 0 := by
  have hDim : 1 < Fintype.card (Fin 1 × Fin 2) := by simp
  have hΔ : cyclicDist (0 : Fin 2) (1 : Fin 2) = 1 := by decide
  have hη0 : mpsEta (1 : ℝ) 2 = 0 := by unfold mpsEta mpsWeingartenQ; norm_num
  refine ⟨hΔ, hη0, ?_⟩
  rw [full_mps_variance_offsite_Uplus_boundary (B := Fin 1) (P := Fin 2) (by simp)
    μMinus normalizedUnitaryHaar normalized_haar_matches_first_moment
    (normalized_haar_matches_second_moment hDim)
    (fun _ => normalizedUnitaryHaar) (0 : Fin 2) (1 : Fin 2) (by decide) hΔ
    (fun _ _ => normalized_haar_matches_second_moment hDim) p₀ hO hG θ
    (mpsExpSlice G hG θ) (mpsExpSlice_at_self G hG θ) (mpsExpSlice_hasDerivAt G hG θ)]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, hη0]
  norm_num

end SourceErrata

end QatlibQuantumMachineLearning.Papers.LocalScram22
