module

public import QatlibQuantumMachineLearning.Papers.ErrorTolQCNN24.SPTQCNNErrorTolerance
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Error-Tolerant QCNNs: Multi-Layer Non-Cancellation Induction, Gate-Level Compilation, and Sample-Complexity Bounds

Formalization closing the remaining mathematical, circuit-level, and resource-analysis claims
of `ErrorTolQCNN24` (`arXiv:2307.03711v2` / Quantum 8, 1291 (2024)):
* Petr Zapletal, Nathan A. McMahon, and Michael J. Hartmann,
  "Error-tolerant quantum convolutional neural networks for symmetry-protected topological phases".

Covers:
1. **Appendices G, H, I (Full multi-layer Heisenberg backpropagation & universal non-cancellation)**:
   - Exact commutative operator algebra `XOp` of Pauli `X`-strings with Walsh–Hadamard evaluation
     and linear independence.
   - Exact layer-by-layer backpropagation operators `backpropLayer f` (`QEC_f^X` for odd `f`,
     `QEC_f^Z` for even `f`), exact Eq. (G3) telescoping for arbitrary string length `L ≥ 1`, and
     universal cross-branch non-cancellation across ALL `d` layers (odd layers preserve `T ∩ 3^f ℤ = S`;
     even layers partition `ℤ` into pairwise-disjoint triples `B_m = {3sm - 7s, 3sm, 3sm + 7s}`).
   - Full Appendix I inductive persistence of `H^{(f)}` across ALL layers `f = d-2, ..., 0`,
     yielding non-vanishing coefficients in the FULL `d`-layer multiscale SOP `S_M` for:
     - the length-`L = (3^d + 17)/4` string order parameter `S_{-l_0, l_0}` (Eq. (G12)),
     - at least `16^{2 l_2 + 1} > 2^{3^{d-2}}` distinct SOP products (Eq. (G13)),
     - at least `3^{2 l_2} > 3^{3^{d-4}}` mutually incompatible local Pauli measurement basis settings
       (Eqs. (H2)–(H6)), with injectivity of `U_N` into the input Pauli basis.
2. **Section VI & Appendices B, F (Concrete gate-level unitary compilation for `ZXZ` & `ZXXXZ` QCNNs)**:
   - Explicit multi-qubit unitary matrices for `CZ`, `C_y Y`, `C_x Z`, `C_x C_x Z`, `C_x Y`,
     `C_x C_x Y`, `C_x C_x X`, `SWAP`, and `H^{⊗N}`.
   - Exact entrywise equivalence between the concrete gate-level pooling circuits (`QEC^Z`,
     `QEC^X_{ZXZ}`, `QEC^X_{ZXXXZ}`, `QEC^C_{ZXXXZ}`) and `monomialXUnitary` (`maj3` and `gXBool`),
     plus gate-level derivations of Eqs. (G3)–(G4) and all five Appendix F `Ũ_N†` conjugations.
3. **Section VIII & Appendix H (Variance-dependent shot bounds & classical-shadow comparison)**:
   - Discrete Chebyshev inequality, Cauchy–Schwarz optimal multi-setting shot allocation lower bound
     vs constant-depth QCNN `O(1/(δ ε²))` readout.
   - First-principles Huang–Kueng–Preskill randomized Pauli classical-shadow inverse channel,
     exact shadow norm squared `3^w` for weight-`w` Pauli strings, median-of-means scaling
     `O(3^w log(M/δ)/ε²)`, and exponential-in-`L` / double-exponential-in-`d` separation on `S_M`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ErrorTolQCNN24

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Part 1: Multi-Layer Heisenberg Backpropagation & Universal Non-Cancellation (Apps. G–I) -/

/-- Single-qubit Pauli label `{I, X, Y, Z}` for input-state Pauli strings. -/
inductive LocalPauli
  | I | X | Y | Z
  deriving DecidableEq

/-- Embed a non-identity local measurement basis `{X, Y, Z}` into `LocalPauli`. -/
def LocalPauli.ofBasis : LocalBasis → LocalPauli
  | LocalBasis.X => LocalPauli.X
  | LocalBasis.Y => LocalPauli.Y
  | LocalBasis.Z => LocalPauli.Z

/-- Commutative real algebra of finite linear combinations of Pauli `X`-strings
`X_S = ∏_{j ∈ S} X_j` (`S : Finset ℤ`), with multiplication `X_S * X_T = X_{S ∆ T}`. -/
@[ext]
structure XOp where
  toFinsupp : Finset ℤ →₀ ℝ

noncomputable section

namespace XOp

/-- Coefficient of the Pauli `X`-string `X_S` in `P : XOp`. -/
def coeff (P : XOp) (S : Finset ℤ) : ℝ := P.toFinsupp S

/-- Support of `P : XOp`, i.e. the finite set of `S` with nonzero coefficient. -/
def support (P : XOp) : Finset (Finset ℤ) := P.toFinsupp.support

/-- Monomial `c · X_S`. -/
def single (S : Finset ℤ) (c : ℝ) : XOp := ⟨Finsupp.single S c⟩

/-- Zero operator. -/
def zero : XOp := ⟨0⟩

/-- Identity operator `X_∅ = 1`. -/
def one : XOp := single ∅ 1

/-- Addition of `X`-string operators. -/
def add (P Q : XOp) : XOp := ⟨P.toFinsupp + Q.toFinsupp⟩

/-- Negation of `X`-string operators. -/
def neg (P : XOp) : XOp := ⟨-P.toFinsupp⟩

/-- Scalar multiplication by `r : ℝ`. -/
def smul (r : ℝ) (P : XOp) : XOp := ⟨r • P.toFinsupp⟩

/-- Exact Pauli multiplication `X_S * X_T = X_{S ∆ T}` extended bilinearly. -/
def mul (P Q : XOp) : XOp :=
  ⟨P.toFinsupp.sum fun S a => Q.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)⟩

private lemma finset_symmDiff_of_disjoint {A B : Finset ℤ} (h : Disjoint A B) :
    symmDiff A B = A ∪ B := by
  rw [symmDiff_def, Finset.sup_eq_union, Finset.sdiff_eq_self_of_disjoint h,
    Finset.sdiff_eq_self_of_disjoint h.symm]

instance : CommRing XOp where
  add := add
  add_assoc P Q R := by
    rcases P with ⟨p⟩; rcases Q with ⟨q⟩; rcases R with ⟨r⟩
    exact congrArg XOp.mk (add_assoc p q r)
  zero := zero
  zero_add P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (zero_add p)
  add_zero P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (add_zero p)
  nsmul n P := ⟨n • P.toFinsupp⟩
  nsmul_zero P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (zero_nsmul p)
  nsmul_succ n P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (succ_nsmul p n)
  zsmul n P := ⟨n • P.toFinsupp⟩
  zsmul_zero' P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (zero_zsmul p)
  zsmul_succ' n P := by
    rcases P with ⟨p⟩
    exact congrArg XOp.mk (SubNegMonoid.zsmul_succ' n p)
  zsmul_neg' n P := by
    rcases P with ⟨p⟩
    exact congrArg XOp.mk (negSucc_zsmul p n)
  neg := neg
  sub P Q := add P (neg Q)
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (neg_add_cancel p)
  add_comm P Q := by rcases P with ⟨p⟩; rcases Q with ⟨q⟩; exact congrArg XOp.mk (add_comm p q)
  mul := mul
  mul_assoc P Q R := by
    have hcd : ∀ A B : XOp, ∀ U : Finset ℤ,
        (mul A B).coeff U = ∑ S ∈ A.support, ∑ T ∈ B.support,
          if symmDiff S T = U then A.coeff S * B.coeff T else 0 := by
      intro A B U
      change (A.toFinsupp.sum fun S a =>
        B.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = _
      rw [Finsupp.sum_apply, Finsupp.sum]
      apply Finset.sum_congr rfl; intro S _
      rw [Finsupp.sum_apply, Finsupp.sum]
      apply Finset.sum_congr rfl; intro T _
      exact Finsupp.single_apply
    have hcmL : ∀ A B : XOp, ∀ U : Finset ℤ,
        (mul A B).coeff U = ∑ S ∈ A.support, A.coeff S * B.coeff (symmDiff S U) := by
      intro A B U; rw [hcd]
      apply Finset.sum_congr rfl; intro S _
      by_cases hT : symmDiff S U ∈ B.support
      · rw [Finset.sum_eq_single (symmDiff S U)]
        · simp [symmDiff_symmDiff_cancel_left]
        · intro T _ hne
          have : symmDiff S T ≠ U := fun h => hne (by rw [← h, symmDiff_symmDiff_cancel_left])
          simp [this]
        · intro h; exact False.elim (h hT)
      · have hq0 : B.coeff (symmDiff S U) = 0 := by
          change B.toFinsupp (symmDiff S U) = 0
          change symmDiff S U ∉ B.toFinsupp.support at hT
          rwa [Finsupp.mem_support_iff, not_not] at hT
        rw [hq0, mul_zero]; apply Finset.sum_eq_zero; intro T hTin
        have : symmDiff S T ≠ U := by
          intro h
          have hEq : T = symmDiff S U := by rw [← h, symmDiff_symmDiff_cancel_left]
          exact hT (hEq ▸ hTin)
        simp [this]
    have hcmR : ∀ A B : XOp, ∀ U : Finset ℤ,
        (mul A B).coeff U = ∑ T ∈ B.support, A.coeff (symmDiff T U) * B.coeff T := by
      intro A B U; rw [hcd, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      by_cases hS : symmDiff T U ∈ A.support
      · rw [Finset.sum_eq_single (symmDiff T U)]
        · rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]; simp
        · intro S _ hne
          have : symmDiff S T ≠ U := fun h => hne (by rw [← h, symmDiff_comm S T, symmDiff_symmDiff_cancel_left])
          simp [this]
        · intro h; exact False.elim (h hS)
      · have hp0 : A.coeff (symmDiff T U) = 0 := by
          change A.toFinsupp (symmDiff T U) = 0
          change symmDiff T U ∉ A.toFinsupp.support at hS
          rwa [Finsupp.mem_support_iff, not_not] at hS
        rw [hp0, zero_mul]; apply Finset.sum_eq_zero; intro S hSin
        have : symmDiff S T ≠ U := by
          intro h
          have hEq : S = symmDiff T U := by rw [← h, symmDiff_comm S T, symmDiff_symmDiff_cancel_left]
          exact hS (hEq ▸ hSin)
        simp [this]
    ext U
    change (mul (mul P Q) R).coeff U = (mul P (mul Q R)).coeff U
    rw [hcmR (mul P Q) R U, hcmL P (mul Q R) U]
    simp_rw [hcmL P Q _, hcmR Q R _, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro T _
    have hsd : symmDiff S (symmDiff T U) = symmDiff T (symmDiff S U) := by
      rw [← symmDiff_assoc, symmDiff_comm S T, symmDiff_assoc]
    rw [hsd, mul_assoc]
  one := one
  one_mul P := by
    ext U
    change (mul one P).coeff U = P.coeff U
    change ((Finsupp.single (∅ : Finset ℤ) (1 : ℝ)).sum fun S a =>
      P.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = P.toFinsupp U
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_apply, Finsupp.sum]
    by_cases hU : U ∈ P.toFinsupp.support
    · rw [Finset.sum_eq_single U]
      · simp [← Finset.bot_eq_empty]
      · intro T _ hne
        have : symmDiff ∅ T ≠ U := by simpa [← Finset.bot_eq_empty] using hne
        simp [this]
      · intro h; exact False.elim (h hU)
    · have hp0 : P.toFinsupp U = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hU
      rw [hp0]; apply Finset.sum_eq_zero; intro T hT
      have : symmDiff ∅ T ≠ U := by
        rw [← Finset.bot_eq_empty, bot_symmDiff]
        exact fun h => hU (h ▸ hT)
      simp [this]
  mul_one P := by
    change mul P one = P
    have hcomm : mul P one = mul one P := by
      ext U
      change (P.toFinsupp.sum fun S a =>
        one.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U =
        (one.toFinsupp.sum fun T b =>
        P.toFinsupp.sum fun S a => Finsupp.single (symmDiff T S) (b * a)) U
      rw [Finsupp.sum_apply, Finsupp.sum, Finsupp.sum_apply, Finsupp.sum]
      simp_rw [Finsupp.sum_apply, Finsupp.sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      apply Finset.sum_congr rfl; intro S _
      rw [symmDiff_comm, mul_comm]
    rw [hcomm]
    ext U
    change ((Finsupp.single (∅ : Finset ℤ) (1 : ℝ)).sum fun S a =>
      P.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = P.toFinsupp U
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_apply, Finsupp.sum]
    by_cases hU : U ∈ P.toFinsupp.support
    · rw [Finset.sum_eq_single U]
      · simp [← Finset.bot_eq_empty]
      · intro T _ hne
        have : symmDiff ∅ T ≠ U := by simpa [← Finset.bot_eq_empty] using hne
        simp [this]
      · intro h; exact False.elim (h hU)
    · have hp0 : P.toFinsupp U = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hU
      rw [hp0]; apply Finset.sum_eq_zero; intro T hT
      have : symmDiff ∅ T ≠ U := by
        rw [← Finset.bot_eq_empty, bot_symmDiff]
        exact fun h => hU (h ▸ hT)
      simp [this]
  left_distrib P Q R := by
    have hcmL : ∀ A B : XOp, ∀ U : Finset ℤ,
        (mul A B).coeff U = ∑ S ∈ A.support, A.coeff S * B.coeff (symmDiff S U) := by
      intro A B U
      have hcd : (mul A B).coeff U = ∑ S ∈ A.support, ∑ T ∈ B.support,
          if symmDiff S T = U then A.coeff S * B.coeff T else 0 := by
        change (A.toFinsupp.sum fun S a =>
          B.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = _
        rw [Finsupp.sum_apply, Finsupp.sum]
        apply Finset.sum_congr rfl; intro S _
        rw [Finsupp.sum_apply, Finsupp.sum]
        apply Finset.sum_congr rfl; intro T _
        exact Finsupp.single_apply
      rw [hcd]
      apply Finset.sum_congr rfl; intro S _
      by_cases hT : symmDiff S U ∈ B.support
      · rw [Finset.sum_eq_single (symmDiff S U)]
        · simp [symmDiff_symmDiff_cancel_left]
        · intro T _ hne
          have : symmDiff S T ≠ U := fun h => hne (by rw [← h, symmDiff_symmDiff_cancel_left])
          simp [this]
        · intro h; exact False.elim (h hT)
      · have hq0 : B.coeff (symmDiff S U) = 0 := by
          change B.toFinsupp (symmDiff S U) = 0
          change symmDiff S U ∉ B.toFinsupp.support at hT
          rwa [Finsupp.mem_support_iff, not_not] at hT
        rw [hq0, mul_zero]; apply Finset.sum_eq_zero; intro T hTin
        have : symmDiff S T ≠ U := by
          intro h
          have hEq : T = symmDiff S U := by rw [← h, symmDiff_symmDiff_cancel_left]
          exact hT (hEq ▸ hTin)
        simp [this]
    ext U
    change (mul P (add Q R)).coeff U = (mul P Q).coeff U + (mul P R).coeff U
    rw [hcmL P (add Q R) U, hcmL P Q U, hcmL P R U, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _
    change P.coeff S * (Q.coeff (symmDiff S U) + R.coeff (symmDiff S U)) = _
    ring
  right_distrib P Q R := by
    have hcmR : ∀ A B : XOp, ∀ U : Finset ℤ,
        (mul A B).coeff U = ∑ T ∈ B.support, A.coeff (symmDiff T U) * B.coeff T := by
      intro A B U
      have hcd : (mul A B).coeff U = ∑ S ∈ A.support, ∑ T ∈ B.support,
          if symmDiff S T = U then A.coeff S * B.coeff T else 0 := by
        change (A.toFinsupp.sum fun S a =>
          B.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = _
        rw [Finsupp.sum_apply, Finsupp.sum]
        apply Finset.sum_congr rfl; intro S _
        rw [Finsupp.sum_apply, Finsupp.sum]
        apply Finset.sum_congr rfl; intro T _
        exact Finsupp.single_apply
      rw [hcd, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      by_cases hS : symmDiff T U ∈ A.support
      · rw [Finset.sum_eq_single (symmDiff T U)]
        · rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]; simp
        · intro S _ hne
          have : symmDiff S T ≠ U := fun h => hne (by rw [← h, symmDiff_comm S T, symmDiff_symmDiff_cancel_left])
          simp [this]
        · intro h; exact False.elim (h hS)
      · have hp0 : A.coeff (symmDiff T U) = 0 := by
          change A.toFinsupp (symmDiff T U) = 0
          change symmDiff T U ∉ A.toFinsupp.support at hS
          rwa [Finsupp.mem_support_iff, not_not] at hS
        rw [hp0, zero_mul]; apply Finset.sum_eq_zero; intro S hSin
        have : symmDiff S T ≠ U := by
          intro h
          have hEq : S = symmDiff T U := by rw [← h, symmDiff_comm S T, symmDiff_symmDiff_cancel_left]
          exact hS (hEq ▸ hSin)
        simp [this]
    ext U
    change (mul (add P Q) R).coeff U = (mul P R).coeff U + (mul Q R).coeff U
    rw [hcmR (add P Q) R U, hcmR P R U, hcmR Q R U, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro T _
    change (P.coeff (symmDiff T U) + Q.coeff (symmDiff T U)) * R.coeff T = _
    ring
  zero_mul P := by
    ext U
    change ((0 : Finset ℤ →₀ ℝ).sum fun S a =>
      P.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = 0
    simp
  mul_zero P := by
    ext U
    change (P.toFinsupp.sum fun S a =>
      (0 : Finset ℤ →₀ ℝ).sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = 0
    simp
  mul_comm P Q := by
    ext U
    change (P.toFinsupp.sum fun S a =>
      Q.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U =
      (Q.toFinsupp.sum fun T b =>
      P.toFinsupp.sum fun S a => Finsupp.single (symmDiff T S) (b * a)) U
    rw [Finsupp.sum_apply, Finsupp.sum, Finsupp.sum_apply, Finsupp.sum]
    simp_rw [Finsupp.sum_apply, Finsupp.sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    apply Finset.sum_congr rfl; intro S _
    rw [symmDiff_comm, mul_comm]

instance : Module ℝ XOp where
  smul := smul
  one_smul P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (one_smul ℝ p)
  mul_smul r s P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (mul_smul r s p)
  smul_zero r := by exact congrArg XOp.mk (smul_zero r)
  smul_add r P Q := by rcases P with ⟨p⟩; rcases Q with ⟨q⟩; exact congrArg XOp.mk (smul_add r p q)
  add_smul r s P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (add_smul r s p)
  zero_smul P := by rcases P with ⟨p⟩; exact congrArg XOp.mk (zero_smul ℝ p)

private lemma coeff_zero (S : Finset ℤ) : (0 : XOp).coeff S = 0 := rfl

private lemma coeff_single (S T : Finset ℤ) (c : ℝ) :
    (single S c).coeff T = if S = T then c else 0 := by
  change (Finsupp.single S c) T = if S = T then c else 0
  exact Finsupp.single_apply

private lemma coeff_one (S : Finset ℤ) : (1 : XOp).coeff S = if ∅ = S then 1 else 0 :=
  coeff_single ∅ S 1

private lemma coeff_add (P Q : XOp) (S : Finset ℤ) :
    (P + Q).coeff S = P.coeff S + Q.coeff S := rfl

private lemma coeff_neg (P : XOp) (S : Finset ℤ) :
    (-P).coeff S = -P.coeff S := rfl

private lemma coeff_sub (P Q : XOp) (S : Finset ℤ) :
    (P - Q).coeff S = P.coeff S - Q.coeff S := by
  change P.coeff S + (-Q.coeff S) = P.coeff S - Q.coeff S
  ring

private lemma coeff_smul (r : ℝ) (P : XOp) (S : Finset ℤ) :
    (r • P).coeff S = r * P.coeff S := rfl

private lemma ext_coeff {P Q : XOp} (h : ∀ S, P.coeff S = Q.coeff S) : P = Q := by
  cases P; cases Q; congr 1; ext S; exact h S

private lemma mem_support_iff (P : XOp) (S : Finset ℤ) :
    S ∈ P.support ↔ P.coeff S ≠ 0 := Finsupp.mem_support_iff

private lemma coeff_mul_double (P Q : XOp) (U : Finset ℤ) :
    (P * Q).coeff U =
      ∑ S ∈ P.support, ∑ T ∈ Q.support, if symmDiff S T = U then P.coeff S * Q.coeff T else 0 := by
  change (P.toFinsupp.sum fun S a =>
    Q.toFinsupp.sum fun T b => Finsupp.single (symmDiff S T) (a * b)) U = _
  rw [Finsupp.sum_apply, Finsupp.sum]
  apply Finset.sum_congr rfl; intro S _
  rw [Finsupp.sum_apply, Finsupp.sum]
  apply Finset.sum_congr rfl; intro T _
  exact Finsupp.single_apply

private lemma coeff_mul (P Q : XOp) (U : Finset ℤ) :
    (P * Q).coeff U = ∑ S ∈ P.support, P.coeff S * Q.coeff (symmDiff S U) := by
  rw [coeff_mul_double]
  apply Finset.sum_congr rfl; intro S _
  by_cases hT : symmDiff S U ∈ Q.support
  · rw [Finset.sum_eq_single (symmDiff S U)]
    · simp [symmDiff_symmDiff_cancel_left]
    · intro T _ hne
      have : symmDiff S T ≠ U := by
        intro hEq; apply hne
        rw [← hEq, symmDiff_symmDiff_cancel_left]
      simp [this]
    · intro h; exact False.elim (h hT)
  · have hq0 : Q.coeff (symmDiff S U) = 0 := by
      rwa [mem_support_iff, not_not] at hT
    rw [hq0, mul_zero]
    apply Finset.sum_eq_zero; intro T hTin
    have hne : symmDiff S T ≠ U := by
      intro hEq
      have : T = symmDiff S U := by rw [← hEq, symmDiff_symmDiff_cancel_left]
      exact hT (this ▸ hTin)
    simp [hne]

private lemma coeff_mul_right (P Q : XOp) (U : Finset ℤ) :
    (P * Q).coeff U = ∑ T ∈ Q.support, P.coeff (symmDiff T U) * Q.coeff T := by
  rw [coeff_mul_double, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro T _
  by_cases hS : symmDiff T U ∈ P.support
  · rw [Finset.sum_eq_single (symmDiff T U)]
    · rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]; simp
    · intro S _ hne
      have : symmDiff S T ≠ U := by
        intro hEq; apply hne
        rw [← hEq, symmDiff_comm S T, symmDiff_symmDiff_cancel_left]
      simp [this]
    · intro h; exact False.elim (h hS)
  · have hp0 : P.coeff (symmDiff T U) = 0 := by
      rwa [mem_support_iff, not_not] at hS
    rw [hp0, zero_mul]
    apply Finset.sum_eq_zero; intro S hSin
    have hne : symmDiff S T ≠ U := by
      intro hEq
      have : S = symmDiff T U := by rw [← hEq, symmDiff_comm S T, symmDiff_symmDiff_cancel_left]
      exact hS (this ▸ hSin)
    simp [hne]

private lemma coeff_mul_eq_sum_superset (P Q : XOp) (U : Finset ℤ)
    (A : Finset (Finset ℤ)) (hA : P.support ⊆ A) :
    (P * Q).coeff U = ∑ S ∈ A, P.coeff S * Q.coeff (symmDiff S U) := by
  rw [coeff_mul]
  apply Finset.sum_subset hA
  intro S _ hS
  have : P.coeff S = 0 := by rwa [mem_support_iff, not_not] at hS
  simp [this]

private lemma smul_mul_assoc_xop (r : ℝ) (P Q : XOp) : (r • P) * Q = r • (P * Q) := by
  apply ext_coeff; intro U
  rw [coeff_smul, coeff_mul_right, coeff_mul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro T _
  rw [coeff_smul, mul_assoc]

private lemma single_mul_single (S T : Finset ℤ) (a b : ℝ) :
    single S a * single T b = single (symmDiff S T) (a * b) := by
  apply ext_coeff; intro U
  rw [coeff_mul_eq_sum_superset (single S a) (single T b) U {S}]
  · simp only [Finset.sum_singleton, coeff_single, ↓reduceIte]
    by_cases h : symmDiff S T = U
    · subst h; simp [symmDiff_symmDiff_cancel_left]
    · have h' : T ≠ symmDiff S U := by
        intro hEq; apply h; rw [hEq, symmDiff_symmDiff_cancel_left]
      simp [h, h']
  · intro X hX
    rw [mem_support_iff, coeff_single] at hX
    by_cases h : S = X
    · simp [← h]
    · simp [h] at hX

private lemma single_zero (S : Finset ℤ) : single S 0 = 0 := by
  apply ext_coeff; intro T; simp [coeff_single, coeff_zero]

private lemma smul_single (r : ℝ) (S : Finset ℤ) (c : ℝ) :
    r • single S c = single S (r * c) := by
  apply ext_coeff; intro T; simp [coeff_smul, coeff_single]

private lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → XOp) (U : Finset ℤ) :
    (∑ i ∈ s, f i).coeff U = ∑ i ∈ s, (f i).coeff U := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, coeff_add, ih]

/-- Walsh–Hadamard evaluation of an `X`-string operator on a spin configuration `x : ℤ → Bool`. -/
def eval (P : XOp) (x : ℤ → Bool) : ℝ :=
  ∑ S ∈ P.support, P.coeff S * ∏ j ∈ S, bitSignR (x j)

private lemma eval_eq_sum_superset (P : XOp) (x : ℤ → Bool)
    (A : Finset (Finset ℤ)) (hA : P.support ⊆ A) :
    P.eval x = ∑ S ∈ A, P.coeff S * ∏ j ∈ S, bitSignR (x j) := by
  unfold eval
  apply Finset.sum_subset hA
  intro S _ hS
  have : P.coeff S = 0 := by rwa [mem_support_iff, not_not] at hS
  simp [this]

private lemma bitSignR_mul_self (b : Bool) : bitSignR b * bitSignR b = 1 := by
  cases b <;> norm_num [bitSignR]

private lemma prod_bitSignR_symmDiff (S T : Finset ℤ) (x : ℤ → Bool) :
    (∏ j ∈ S, bitSignR (x j)) * (∏ j ∈ T, bitSignR (x j)) =
      ∏ j ∈ symmDiff S T, bitSignR (x j) := by
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr (fun a h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
  have hd2 : Disjoint (T \ S) (S ∩ T) := Finset.disjoint_left.mpr (fun a h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1)
  have h1 : (∏ j ∈ S, bitSignR (x j)) =
      (∏ j ∈ S \ T, bitSignR (x j)) * (∏ j ∈ S ∩ T, bitSignR (x j)) := by
    rw [← Finset.prod_union hd1, Finset.sdiff_union_inter]
  have h2 : (∏ j ∈ T, bitSignR (x j)) =
      (∏ j ∈ T \ S, bitSignR (x j)) * (∏ j ∈ S ∩ T, bitSignR (x j)) := by
    rw [← Finset.prod_union hd2, Finset.inter_comm, Finset.sdiff_union_inter]
  have hsq : (∏ j ∈ S ∩ T, bitSignR (x j)) * (∏ j ∈ S ∩ T, bitSignR (x j)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one; intro j _; exact bitSignR_mul_self (x j)
  rw [h1, h2, symmDiff_def, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff]
  calc (∏ j ∈ S \ T, bitSignR (x j)) * (∏ j ∈ S ∩ T, bitSignR (x j)) *
        ((∏ j ∈ T \ S, bitSignR (x j)) * (∏ j ∈ S ∩ T, bitSignR (x j)))
      = (∏ j ∈ S \ T, bitSignR (x j)) * (∏ j ∈ T \ S, bitSignR (x j)) *
        ((∏ j ∈ S ∩ T, bitSignR (x j)) * (∏ j ∈ S ∩ T, bitSignR (x j))) := by ring
    _ = (∏ j ∈ S \ T, bitSignR (x j)) * (∏ j ∈ T \ S, bitSignR (x j)) := by rw [hsq, mul_one]

private lemma eval_add (P Q : XOp) (x : ℤ → Bool) :
    (P + Q).eval x = P.eval x + Q.eval x := by
  rw [eval_eq_sum_superset (P + Q) x (P.support ∪ Q.support) (by
        intro S hS; rw [mem_support_iff, coeff_add] at hS
        by_contra h; simp only [Finset.mem_union, not_or, mem_support_iff, not_not] at h
        exact hS (by rw [h.1, h.2, add_zero])),
      eval_eq_sum_superset P x (P.support ∪ Q.support) Finset.subset_union_left,
      eval_eq_sum_superset Q x (P.support ∪ Q.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro S _
  rw [coeff_add, add_mul]

private lemma eval_smul (r : ℝ) (P : XOp) (x : ℤ → Bool) :
    (r • P).eval x = r * P.eval x := by
  rw [eval_eq_sum_superset (r • P) x P.support (by
        intro S hS; rw [mem_support_iff, coeff_smul] at hS
        rw [mem_support_iff]; exact right_ne_zero_of_mul hS),
      eval, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _
  rw [coeff_smul, mul_assoc]

private lemma eval_single (S : Finset ℤ) (c : ℝ) (x : ℤ → Bool) :
    (single S c).eval x = c * ∏ j ∈ S, bitSignR (x j) := by
  rw [eval_eq_sum_superset (single S c) x {S} (by
        intro T hT; rw [mem_support_iff, coeff_single] at hT
        by_cases h : S = T
        · simp [← h]
        · simp [h] at hT)]
  simp [coeff_single]

private lemma eval_one (x : ℤ → Bool) : (1 : XOp).eval x = 1 := by
  change (single ∅ 1).eval x = 1
  simp [eval_single]

private lemma eval_mul (P Q : XOp) (x : ℤ → Bool) :
    (P * Q).eval x = P.eval x * Q.eval x := by
  have hsub : (P * Q).support ⊆ (P.support ×ˢ Q.support).image (fun p => symmDiff p.1 p.2) := by
    intro U hU
    rw [mem_support_iff, coeff_mul_double] at hU
    by_contra hnot
    apply hU
    apply Finset.sum_eq_zero; intro S hS
    apply Finset.sum_eq_zero; intro T hT
    have hne : symmDiff S T ≠ U := by
      intro hEq; apply hnot
      exact Finset.mem_image.mpr ⟨(S, T), Finset.mem_product.mpr ⟨hS, hT⟩, hEq⟩
    simp [hne]
  let A := (P.support ×ˢ Q.support).image (fun p => symmDiff p.1 p.2)
  rw [eval_eq_sum_superset (P * Q) x A hsub]
  simp_rw [coeff_mul_double, Finset.sum_mul]
  rw [Finset.sum_comm]
  trans (∑ S ∈ P.support, ∑ T ∈ Q.support,
      (P.coeff S * ∏ j ∈ S, bitSignR (x j)) * (Q.coeff T * ∏ j ∈ T, bitSignR (x j)))
  · apply Finset.sum_congr rfl; intro S hS
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T hT
    rw [Finset.sum_eq_single (symmDiff S T)]
    · simp only [↓reduceIte, ← prod_bitSignR_symmDiff]; ring
    · intro U _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_image.mpr ⟨(S, T), Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩))
  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

private lemma eval_prod {ι : Type*} (s : Finset ι) (f : ι → XOp) (x : ℤ → Bool) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp [eval_one]
  | insert a s ha ih => simp [Finset.prod_insert ha, eval_mul, ih]

/-- Walsh–Hadamard orthogonality on `{0,1}^Λ`: `∑_{y : Λ → Bool} ∏_{j ∈ U} bitSignR (y j)`
equals `2^|Λ|` if `U = ∅` and `0` if `U ⊆ Λ` is nonempty. -/
private lemma walsh_sum (Λ U : Finset ℤ) (hU : U ⊆ Λ) :
    (∑ y : Λ → Bool, ∏ j ∈ U, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) =
      if U = ∅ then (2 : ℝ) ^ Λ.card else 0 := by
  by_cases hUe : U = ∅
  · subst hUe
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, mul_one, ↓reduceIte]
    norm_cast
  · simp only [hUe, ↓reduceIte]
    obtain ⟨a, haU⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
    have haΛ : a ∈ Λ := hU haU
    let flip : (Λ → Bool) → (Λ → Bool) := fun y => Function.update y ⟨a, haΛ⟩ (!y ⟨a, haΛ⟩)
    have hflip_inv : Function.Involutive flip := by
      intro y; ext ⟨j, hj⟩
      by_cases hja : j = a
      · subst hja; simp [flip]
      · have hne : (⟨j, hj⟩ : Λ) ≠ ⟨a, haΛ⟩ := fun h => hja (congrArg Subtype.val h)
        simp [flip, Function.update_of_ne hne]
    have hneg : ∀ y : Λ → Bool,
        (∏ j ∈ U, bitSignR (if h : j ∈ Λ then flip y ⟨j, h⟩ else false)) =
          -(∏ j ∈ U, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) := by
      intro y
      rw [← Finset.mul_prod_erase U _ haU, ← Finset.mul_prod_erase U _ haU]
      have hrest : (∏ j ∈ U.erase a, bitSignR (if h : j ∈ Λ then flip y ⟨j, h⟩ else false)) =
          ∏ j ∈ U.erase a, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false) := by
        apply Finset.prod_congr rfl; intro j hj
        have hja : j ≠ a := (Finset.mem_erase.mp hj).1
        split_ifs with h
        · have hne : (⟨j, h⟩ : Λ) ≠ ⟨a, haΛ⟩ := fun hEq => hja (congrArg Subtype.val hEq)
          simp [flip, Function.update_of_ne hne]
        · rfl
      have hhead : bitSignR (if h : a ∈ Λ then flip y ⟨a, h⟩ else false) =
          -bitSignR (if h : a ∈ Λ then y ⟨a, h⟩ else false) := by
        simp only [haΛ, ↓reduceDIte, flip, Function.update_self]
        cases y ⟨a, haΛ⟩ <;> norm_num [bitSignR]
      rw [hrest, hhead, neg_mul]
    have hsum_eq : (∑ y : Λ → Bool, ∏ j ∈ U, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) =
        -(∑ y : Λ → Bool, ∏ j ∈ U, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) := by
      calc (∑ y : Λ → Bool, ∏ j ∈ U, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false))
          = ∑ y : Λ → Bool, ∏ j ∈ U, bitSignR (if h : j ∈ Λ then flip y ⟨j, h⟩ else false) := by
            symm
            exact Fintype.sum_equiv hflip_inv.toPerm _ _ (fun _ => rfl)
        _ = ∑ y : Λ → Bool, -(∏ j ∈ U, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) := by
            apply Finset.sum_congr rfl; intro y _; exact hneg y
        _ = -(∑ y : Λ → Bool, ∏ j ∈ U, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) := by
            rw [Finset.sum_neg_distrib]
    linarith

/-- **Walsh–Hadamard Linear Independence of Pauli `X`-Strings**:
If `P : XOp` evaluates to `0` on every spin configuration `x : ℤ → Bool`, then `P = 0`. -/
private lemma eq_zero_of_eval_eq_zero (P : XOp) (h : ∀ x : ℤ → Bool, P.eval x = 0) : P = 0 := by
  apply ext_coeff; intro T
  rw [coeff_zero]
  by_cases hT : T ∈ P.support
  · let Λ : Finset ℤ := P.support.biUnion id
    have hsub : ∀ S ∈ P.support, S ⊆ Λ := fun S hS => Finset.subset_biUnion_of_mem id hS
    have hsum0 : (∑ y : Λ → Bool, P.eval (fun j => if h : j ∈ Λ then y ⟨j, h⟩ else false) *
        ∏ j ∈ T, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) = 0 := by
      apply Finset.sum_eq_zero; intro y _; rw [h, zero_mul]
    have hcalc : (∑ y : Λ → Bool, P.eval (fun j => if h : j ∈ Λ then y ⟨j, h⟩ else false) *
        ∏ j ∈ T, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false)) =
        P.coeff T * (2 : ℝ) ^ Λ.card := by
      simp_rw [eval, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ S ∈ P.support, P.coeff S *
          ∑ y : Λ → Bool, ∏ j ∈ symmDiff S T, bitSignR (if h : j ∈ Λ then y ⟨j, h⟩ else false))
      · apply Finset.sum_congr rfl; intro S _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [mul_assoc, prod_bitSignR_symmDiff]
      · rw [Finset.sum_eq_single T]
        · rw [symmDiff_self, Finset.bot_eq_empty, walsh_sum Λ ∅ (Finset.empty_subset Λ)]; simp
        · intro S hS hne
          have hST_sub : symmDiff S T ⊆ Λ := by
            intro j hj
            rcases Finset.mem_symmDiff.mp hj with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hsub S hS h1
            · exact hsub T hT h2
          have hST_ne : symmDiff S T ≠ ∅ := by
            intro hEq; exact hne (symmDiff_eq_bot.mp hEq)
          rw [walsh_sum Λ (symmDiff S T) hST_sub]
          simp [hST_ne]
        · intro hnot; exact False.elim (hnot hT)
    have hpow : (2 : ℝ) ^ Λ.card ≠ 0 := by positivity
    have : P.coeff T * (2 : ℝ) ^ Λ.card = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hpow
  · rwa [mem_support_iff, not_not] at hT

end XOp

/-! ### Layer-by-Layer Backpropagation Operators (Eqs. (G3)–(G4)) -/

/-- Lattice spacing `s = 3^{f - 1}` at layer `f ≥ 1`. -/
def layerStep (f : ℕ) : ℤ := (3 : ℤ) ^ (f - 1)

/-- Left boundary factor `(1/2)(1 + X_{j-2s} + X_{j-4s} X_{j-2s} - X_{j-4s})` of Eq. (G3). -/
def xLeftFactor (s j : ℤ) : XOp :=
  XOp.single ∅ (1 / 2) + XOp.single {j - 2 * s} (1 / 2) +
    XOp.single {j - 4 * s, j - 2 * s} (1 / 2) + XOp.single {j - 4 * s} (-(1 / 2))

/-- Right boundary factor `(1/2)(1 + X_{j+2s} + X_{j+2s} X_{j+4s} - X_{j+4s})` of Eq. (G3). -/
def xRightFactor (s j : ℤ) : XOp :=
  XOp.single ∅ (1 / 2) + XOp.single {j + 2 * s} (1 / 2) +
    XOp.single {j + 2 * s, j + 4 * s} (1 / 2) + XOp.single {j + 4 * s} (-(1 / 2))

/-- Single-site odd-layer (`QEC_f^X`) backpropagation of `X_j` at step `s = 3^{f-1}` (Eq. (G3)). -/
def xSiteBackprop (s j : ℤ) : XOp :=
  xLeftFactor s j * XOp.single {j} 1 * xRightFactor s j

/-- Single-site even-layer (`QEC_f^Z`) backpropagation of `X_j` at step `s = 3^{f-1}` (Eq. (G4)). -/
def zSiteBackprop (s j : ℤ) : XOp :=
  XOp.single {j - 7 * s} (1 / 2) + XOp.single {j} (1 / 2) +
    XOp.single {j + 7 * s} (1 / 2) + XOp.single {j - 7 * s, j, j + 7 * s} (-(1 / 2))

/-- Odd-layer (`QEC_f^X`) backpropagation of a Pauli `X`-string `X_S`. -/
def backpropXString (s : ℤ) (S : Finset ℤ) : XOp :=
  ∏ j ∈ S, xSiteBackprop s j

/-- Even-layer (`QEC_f^Z`) backpropagation of a Pauli `X`-string `X_S`. -/
def backpropZString (s : ℤ) (S : Finset ℤ) : XOp :=
  ∏ j ∈ S, zSiteBackprop s j

/-- Single-layer Heisenberg backpropagation map `P ↦ QEC_f† P QEC_f` on `XOp`. -/
def backpropLayer (f : ℕ) (P : XOp) : XOp :=
  ∑ S ∈ P.support, P.coeff S •
    (if f % 2 = 1 then backpropXString (layerStep f) S else backpropZString (layerStep f) S)

/-- Backpropagation of `X_0` through `t` layers from the top of a `d`-layer QCNN (`d, d-1, ..., d-t+1`). -/
def backpropSteps (d : ℕ) : ℕ → XOp
  | 0 => XOp.single {0} 1
  | t + 1 => backpropLayer (d - t) (backpropSteps d t)

/-- Exact backpropagated observable `O_f` at layer `f ≤ d` of a `d`-layer alternating QCNN
(starting from `O_d = X_0` and recursing `O_{f-1} = QEC_f† O_f QEC_f`). -/
def backpropAtLayer (d f : ℕ) : XOp := backpropSteps d (d - f)

private lemma backpropAtLayer_top (d : ℕ) : backpropAtLayer d d = XOp.single {0} 1 := by
  simp [backpropAtLayer, backpropSteps]

private lemma backpropAtLayer_step (d f : ℕ) (hf : f < d) :
    backpropAtLayer d f = backpropLayer (f + 1) (backpropAtLayer d (f + 1)) := by
  unfold backpropAtLayer
  have h1 : d - f = (d - (f + 1)) + 1 := by omega
  have h2 : d - (d - (f + 1)) = f + 1 := by omega
  rw [h1, backpropSteps, h2]

/-- Single-layer Boolean postprocessing map `g_f : (ℤ → Bool) → (ℤ → Bool)`. -/
def layerBoolMap (f : ℕ) (x : ℤ → Bool) (j : ℤ) : Bool :=
  let s := layerStep f
  if f % 2 = 1 then
    gXBool (x (j - 4 * s)) (x (j - 2 * s)) (x j) (x (j + 2 * s)) (x (j + 4 * s))
  else
    maj3 (x (j - 7 * s)) (x j) (x (j + 7 * s))

/-- Exact Heisenberg evaluation of `xSiteBackprop s j`: reproduces `1 - 2 gXBool(...)` (Eq. (G3)). -/
private lemma eval_xSiteBackprop (s j : ℤ) (hs : 0 < s) (x : ℤ → Bool) :
    (xSiteBackprop s j).eval x =
      bitSignR (gXBool (x (j - 4 * s)) (x (j - 2 * s)) (x j) (x (j + 2 * s)) (x (j + 4 * s))) := by
  have hLne : j - 4 * s ≠ j - 2 * s := by omega
  have hRne : j + 2 * s ≠ j + 4 * s := by omega
  unfold xSiteBackprop xLeftFactor xRightFactor
  simp only [XOp.eval_mul, XOp.eval_add, XOp.eval_single, Finset.prod_empty, mul_one,
    Finset.prod_singleton, Finset.prod_pair hLne, Finset.prod_pair hRne]
  cases x (j - 4 * s) <;> cases x (j - 2 * s) <;> cases x j <;>
    cases x (j + 2 * s) <;> cases x (j + 4 * s) <;>
    norm_num [gXBool, bitSignR]

/-- Exact Heisenberg evaluation of `zSiteBackprop s j`: reproduces `1 - 2 maj3(...)` (Eq. (G4)). -/
private lemma eval_zSiteBackprop (s j : ℤ) (hs : 0 < s) (x : ℤ → Bool) :
    (zSiteBackprop s j).eval x =
      bitSignR (maj3 (x (j - 7 * s)) (x j) (x (j + 7 * s))) := by
  have h12 : j - 7 * s ≠ j := by omega
  have h13 : j - 7 * s ≠ j + 7 * s := by omega
  have h23 : j ≠ j + 7 * s := by omega
  have h3 : (∏ k ∈ ({j - 7 * s, j, j + 7 * s} : Finset ℤ), bitSignR (x k)) =
      bitSignR (x (j - 7 * s)) * bitSignR (x j) * bitSignR (x (j + 7 * s)) := by
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, mul_assoc]
  unfold zSiteBackprop
  simp only [XOp.eval_add, XOp.eval_single, Finset.prod_singleton, h3]
  cases x (j - 7 * s) <;> cases x j <;> cases x (j + 7 * s) <;>
    norm_num [maj3, bitSignR]

private lemma layerStep_pos (f : ℕ) : 0 < layerStep f := by
  unfold layerStep; positivity

/-- Exact layer Heisenberg duality: `eval (backpropLayer f P) x = eval P (layerBoolMap f x)`. -/
private lemma eval_backpropLayer (f : ℕ) (P : XOp) (x : ℤ → Bool) :
    (backpropLayer f P).eval x = P.eval (layerBoolMap f x) := by
  unfold backpropLayer
  have hsum : ∀ (A : Finset (Finset ℤ)) (g : Finset ℤ → XOp),
      (∑ S ∈ A, g S).eval x = ∑ S ∈ A, (g S).eval x := by
    intro A g
    induction A using Finset.induction with
    | empty =>
      change (0 : XOp).eval x = 0
      simp [XOp.eval, show (0 : XOp).support = ∅ from Finsupp.support_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, XOp.eval_add, ih, Finset.sum_insert ha]
  rw [hsum, XOp.eval]
  apply Finset.sum_congr rfl; intro S _
  rw [XOp.eval_smul]
  congr 1
  split_ifs with hodd
  · rw [backpropXString, XOp.eval_prod]
    apply Finset.prod_congr rfl; intro j _
    rw [eval_xSiteBackprop (layerStep f) j (layerStep_pos f) x]
    simp [layerBoolMap, hodd]
  · rw [backpropZString, XOp.eval_prod]
    apply Finset.prod_congr rfl; intro j _
    rw [eval_zSiteBackprop (layerStep f) j (layerStep_pos f) x]
    simp [layerBoolMap, hodd]

/-! ### Exact Eq. (G3) Telescoping for Arbitrary-Length Strings `G_{jk}^{(f)}` -/

/-- Pauli string `G_{j, j + 2·step·(len-1)}` of `len` sites spaced by `2 * step` (Eq. (G5)). -/
def gStringSet (step j : ℤ) (len : ℕ) : Finset ℤ :=
  (Finset.range len).image (fun m : ℕ => j + (m : ℤ) * (2 * step))

/-- Key telescoping cancellation between adjacent sites at distance `6s = 2 · 3^f`:
`xRightFactor s x * xLeftFactor s (x + 6s) = X_{x+2s} X_{x+4s}`. -/
private lemma xRight_mul_xLeft_telescope (s x : ℤ) (hs : 0 < s) :
    xRightFactor s x * xLeftFactor s (x + 6 * s) = XOp.single {x + 2 * s, x + 4 * s} 1 := by
  apply XOp.eq_zero_of_eval_eq_zero (xRightFactor s x * xLeftFactor s (x + 6 * s) -
      XOp.single {x + 2 * s, x + 4 * s} 1) |> fun h => sub_eq_zero.mp (h _)
  intro y
  have h1 : x + 6 * s - 4 * s = x + 2 * s := by omega
  have h2 : x + 6 * s - 2 * s = x + 4 * s := by omega
  have hne : x + 2 * s ≠ x + 4 * s := by omega
  have hneg : ∀ P Q : XOp, (P - Q).eval y = P.eval y - Q.eval y := by
    intro P Q
    have h0 : P - Q = P + (-1 : ℝ) • Q := by
      apply XOp.ext_coeff; intro S
      rw [XOp.coeff_sub, XOp.coeff_add, XOp.coeff_smul]; ring
    rw [h0, XOp.eval_add, XOp.eval_smul]; ring
  rw [hneg, XOp.eval_mul]
  unfold xRightFactor xLeftFactor
  rw [h1, h2]
  simp only [XOp.eval_add, XOp.eval_single, Finset.prod_empty, mul_one,
    Finset.prod_singleton, Finset.prod_pair hne]
  cases y (x + 2 * s) <;> cases y (x + 4 * s) <;> norm_num [bitSignR]

/-- **Exact Eq. (G3) for Arbitrary String Length `len ≥ 1`**:
Backpropagating `G_{j, k}^{(f)}` (`len` sites at spacing `6s = 2·3^f`, `k = j + 6s(len - 1)`)
through `QEC_f^X` yields `xLeftFactor s j * X_{G_{j,k}^{(f-1)}} * xRightFactor s k`. -/
private lemma backpropXString_gStringSet (s j : ℤ) (hs : 0 < s) :
    ∀ len : ℕ, 1 ≤ len →
      backpropXString s (gStringSet (3 * s) j len) =
        xLeftFactor s j * XOp.single (gStringSet s j (3 * len - 2)) 1 *
          xRightFactor s (j + ((len - 1 : ℕ) : ℤ) * (6 * s)) := by
  intro len hlen
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hlen
  induction m with
  | zero =>
    have h1 : gStringSet (3 * s) j 1 = {j} := by simp [gStringSet]
    have h2 : gStringSet s j 1 = {j} := by simp [gStringSet]
    simp only [Nat.zero_add, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
      show 3 * 1 - 2 = 1 by omega]
    rw [h1, h2, backpropXString, Finset.prod_singleton, xSiteBackprop]
  | succ m ih =>
    have hstep_set : gStringSet (3 * s) j (m + 1 + 1) =
        insert (j + ((m + 1 : ℕ) : ℤ) * (6 * s)) (gStringSet (3 * s) j (m + 1)) := by
      unfold gStringSet
      rw [Finset.range_add_one, Finset.image_insert]
      congr 1; ring
    have hnotmem : j + ((m + 1 : ℕ) : ℤ) * (6 * s) ∉ gStringSet (3 * s) j (m + 1) := by
      simp only [gStringSet, Finset.mem_image, Finset.mem_range]
      rintro ⟨r, hr, hEq⟩
      have : ((r : ℤ) - ((m + 1 : ℕ) : ℤ)) * (6 * s) = 0 := by linarith
      have : (r : ℤ) = ((m + 1 : ℕ) : ℤ) := by
        rcases mul_eq_zero.mp this with h0 | h0
        · linarith
        · omega
      omega
    rw [hstep_set, backpropXString, Finset.prod_insert hnotmem]
    change xSiteBackprop s (j + ((m + 1 : ℕ) : ℤ) * (6 * s)) *
      backpropXString s (gStringSet (3 * s) j (m + 1)) = _
    rw [ih (by omega)]
    have hprev_end : j + ((m + 1 - 1 : ℕ) : ℤ) * (6 * s) = j + (m : ℤ) * (6 * s) := by
      simp
    have hcur_end : j + ((m + 1 : ℕ) : ℤ) * (6 * s) = (j + (m : ℤ) * (6 * s)) + 6 * s := by
      push_cast; ring
    rw [hprev_end, xSiteBackprop]
    have htel : xRightFactor s (j + (m : ℤ) * (6 * s)) *
        xLeftFactor s (j + ((m + 1 : ℕ) : ℤ) * (6 * s)) =
        XOp.single {j + (m : ℤ) * (6 * s) + 2 * s, j + (m : ℤ) * (6 * s) + 4 * s} 1 := by
      rw [hcur_end]; exact xRight_mul_xLeft_telescope s _ hs
    have hG_step :
        symmDiff (symmDiff (gStringSet s j (3 * (m + 1) - 2))
            {j + (m : ℤ) * (6 * s) + 2 * s, j + (m : ℤ) * (6 * s) + 4 * s})
          {j + ((m + 1 : ℕ) : ℤ) * (6 * s)} =
        gStringSet s j (3 * (m + 1 + 1) - 2) := by
      have hdisj1 : Disjoint (gStringSet s j (3 * (m + 1) - 2))
          {j + (m : ℤ) * (6 * s) + 2 * s, j + (m : ℤ) * (6 * s) + 4 * s} := by
        rw [Finset.disjoint_right]
        intro a ha hmem
        simp only [gStringSet, Finset.mem_image, Finset.mem_range] at hmem
        rcases hmem with ⟨r, hr, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hEq | hEq
        · have : ((r : ℤ) - (3 * (m : ℤ) + 1)) * (2 * s) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0 <;> omega
        · have : ((r : ℤ) - (3 * (m : ℤ) + 2)) * (2 * s) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0 <;> omega
      have hdisj2 : Disjoint (gStringSet s j (3 * (m + 1) - 2) ∪
            {j + (m : ℤ) * (6 * s) + 2 * s, j + (m : ℤ) * (6 * s) + 4 * s})
          {j + ((m + 1 : ℕ) : ℤ) * (6 * s)} := by
        rw [Finset.disjoint_singleton_right]
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · simp only [gStringSet, Finset.mem_image, Finset.mem_range] at h1
          rcases h1 with ⟨r, hr, hEq⟩
          have : ((r : ℤ) - (3 * (m : ℤ) + 3)) * (2 * s) = 0 := by push_cast at hEq; linarith
          rcases mul_eq_zero.mp this with h0 | h0 <;> omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with hEq | hEq <;> (push_cast at hEq; nlinarith)
      rw [XOp.finset_symmDiff_of_disjoint hdisj1, XOp.finset_symmDiff_of_disjoint hdisj2]
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        gStringSet, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ((⟨r, hr, rfl⟩ | rfl | rfl) | rfl)
        · exact ⟨r, by omega, rfl⟩
        · exact ⟨3 * m + 1, by omega, by push_cast; ring⟩
        · exact ⟨3 * m + 2, by omega, by push_cast; ring⟩
        · exact ⟨3 * m + 3, by omega, by push_cast; ring⟩
      · rintro ⟨r, hr, rfl⟩
        by_cases h1 : r < 3 * (m + 1) - 2
        · exact Or.inl (Or.inl ⟨r, h1, rfl⟩)
        · have : r = 3 * m + 1 ∨ r = 3 * m + 2 ∨ r = 3 * m + 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl (by push_cast; ring)))
          · exact Or.inl (Or.inr (Or.inr (by push_cast; ring)))
          · exact Or.inr (by push_cast; ring)
    have hmul_sing :
        XOp.single (gStringSet s j (3 * (m + 1) - 2)) 1 *
          XOp.single {j + (m : ℤ) * (6 * s) + 2 * s, j + (m : ℤ) * (6 * s) + 4 * s} 1 *
          XOp.single {j + ((m + 1 : ℕ) : ℤ) * (6 * s)} 1 =
        XOp.single (gStringSet s j (3 * (m + 1 + 1) - 2)) 1 := by
      rw [XOp.single_mul_single, XOp.single_mul_single, one_mul, one_mul, hG_step]
    have hnat : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hnat]
    calc xLeftFactor s (j + ((m + 1 : ℕ) : ℤ) * (6 * s)) *
          XOp.single {j + ((m + 1 : ℕ) : ℤ) * (6 * s)} 1 *
          xRightFactor s (j + ((m + 1 : ℕ) : ℤ) * (6 * s)) *
          (xLeftFactor s j * XOp.single (gStringSet s j (3 * (m + 1) - 2)) 1 *
            xRightFactor s (j + (m : ℤ) * (6 * s)))
        = xLeftFactor s j *
          (XOp.single (gStringSet s j (3 * (m + 1) - 2)) 1 *
            (xRightFactor s (j + (m : ℤ) * (6 * s)) *
              xLeftFactor s (j + ((m + 1 : ℕ) : ℤ) * (6 * s))) *
            XOp.single {j + ((m + 1 : ℕ) : ℤ) * (6 * s)} 1) *
          xRightFactor s (j + ((m + 1 : ℕ) : ℤ) * (6 * s)) := by ring
      _ = xLeftFactor s j * XOp.single (gStringSet s j (3 * (m + 1 + 1) - 2)) 1 *
          xRightFactor s (j + ((m + 1 : ℕ) : ℤ) * (6 * s)) := by rw [htel, hmul_sing]

/-! ### Universal Cross-Branch Non-Cancellation Across All Layers -/

/-- A site set `S : Finset ℤ` lies on the sublattice `q ℤ`. -/
def OnSublattice (q : ℤ) (S : Finset ℤ) : Prop := ∀ j ∈ S, q ∣ j

/-- An operator `P : XOp` is supported exclusively on Pauli `X`-strings in the sublattice `q ℤ`. -/
def OpOnSublattice (q : ℤ) (P : XOp) : Prop := ∀ S ∈ P.support, OnSublattice q S

/-- The 3-site block `B_j = {j - 7s, j, j + 7s}` associated to `j ∈ 3s ℤ` in an even `QEC_f^Z` layer. -/
def zBlock (s j : ℤ) : Finset ℤ := {j - 7 * s, j, j + 7 * s}

private lemma support_add_subset (P Q : XOp) : (P + Q).support ⊆ P.support ∪ Q.support := by
  intro S hS
  rw [XOp.mem_support_iff, XOp.coeff_add] at hS
  by_contra h
  simp only [Finset.mem_union, not_or, XOp.mem_support_iff, not_not] at h
  exact hS (by rw [h.1, h.2, add_zero])

private lemma support_single_subset (S : Finset ℤ) (c : ℝ) : (XOp.single S c).support ⊆ {S} := by
  intro T hT
  rw [XOp.mem_support_iff, XOp.coeff_single] at hT
  by_cases h : S = T
  · simp [← h]
  · simp [h] at hT

private lemma support_mul_mem {P Q : XOp} {U : Finset ℤ} (hU : U ∈ (P * Q).support) :
    ∃ S ∈ P.support, ∃ T ∈ Q.support, symmDiff S T = U := by
  rw [XOp.mem_support_iff, XOp.coeff_mul_double] at hU
  by_contra h
  push Not at h
  apply hU
  apply Finset.sum_eq_zero; intro S hS
  apply Finset.sum_eq_zero; intro T hT
  simp [h S hS T hT]

private lemma support_xLeftFactor (s j : ℤ) :
    ∀ T ∈ (xLeftFactor s j).support, T ⊆ {j - 4 * s, j - 2 * s} := by
  intro T hT
  unfold xLeftFactor at hT
  have hsub := support_add_subset _ _ hT
  rcases Finset.mem_union.mp hsub with h123 | h4
  · rcases Finset.mem_union.mp (support_add_subset _ _ h123) with h12 | h3
    · rcases Finset.mem_union.mp (support_add_subset _ _ h12) with h1 | h2
      · have := Finset.mem_singleton.mp (support_single_subset _ _ h1); subst this; exact Finset.empty_subset _
      · have := Finset.mem_singleton.mp (support_single_subset _ _ h2); subst this; intro a ha; simp_all
    · have := Finset.mem_singleton.mp (support_single_subset _ _ h3); subst this; exact Finset.Subset.rfl
  · have := Finset.mem_singleton.mp (support_single_subset _ _ h4); subst this; intro a ha; simp_all

private lemma support_xRightFactor (s j : ℤ) :
    ∀ T ∈ (xRightFactor s j).support, T ⊆ {j + 2 * s, j + 4 * s} := by
  intro T hT
  unfold xRightFactor at hT
  have hsub := support_add_subset _ _ hT
  rcases Finset.mem_union.mp hsub with h123 | h4
  · rcases Finset.mem_union.mp (support_add_subset _ _ h123) with h12 | h3
    · rcases Finset.mem_union.mp (support_add_subset _ _ h12) with h1 | h2
      · have := Finset.mem_singleton.mp (support_single_subset _ _ h1); subst this; exact Finset.empty_subset _
      · have := Finset.mem_singleton.mp (support_single_subset _ _ h2); subst this; intro a ha; simp_all
    · have := Finset.mem_singleton.mp (support_single_subset _ _ h3); subst this; exact Finset.Subset.rfl
  · have := Finset.mem_singleton.mp (support_single_subset _ _ h4); subst this; intro a ha; simp_all

private lemma support_xSiteBackprop (s j : ℤ) (hs : 0 < s) (hj : (3 * s) ∣ j) :
    ∀ T ∈ (xSiteBackprop s j).support,
      T ⊆ {j - 4 * s, j - 2 * s, j, j + 2 * s, j + 4 * s} ∧
      T.filter (fun a => (3 * s) ∣ a) = {j} := by
  intro T hT
  unfold xSiteBackprop at hT
  obtain ⟨U, hU, R, hR, rfl⟩ := support_mul_mem hT
  obtain ⟨L, hL, C, hC, rfl⟩ := support_mul_mem hU
  have hCeq : C = {j} := Finset.mem_singleton.mp (support_single_subset _ _ hC)
  subst hCeq
  have hLsub := support_xLeftFactor s j L hL
  have hRsub := support_xRightFactor s j R hR
  have hnot_div : ∀ a, a ∈ ({j - 4 * s, j - 2 * s, j + 2 * s, j + 4 * s} : Finset ℤ) → ¬ (3 * s) ∣ a := by
    intro a ha hdiv
    rcases hj with ⟨q, rfl⟩
    rcases hdiv with ⟨p, hp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · have : (3 * (q - p) - 4) * s = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> omega
    · have : (3 * (q - p) - 2) * s = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> omega
    · have : (3 * (q - p) + 2) * s = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> omega
    · have : (3 * (q - p) + 4) * s = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  have hLfilt : L.filter (fun a => (3 * s) ∣ a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha; apply hnot_div a
    have h1 := hLsub ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢; tauto
  have hRfilt : R.filter (fun a => (3 * s) ∣ a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha; apply hnot_div a
    have h1 := hRsub ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢; tauto
  have hfilt_sd : ∀ A B : Finset ℤ,
      (symmDiff A B).filter (fun a => (3 * s) ∣ a) =
        symmDiff (A.filter (fun a => (3 * s) ∣ a)) (B.filter (fun a => (3 * s) ∣ a)) := by
    intro A B; ext a; simp [Finset.mem_symmDiff]; tauto
  constructor
  · intro a ha
    have : a ∈ L ∨ a = j ∨ a ∈ R := by
      rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases Finset.mem_symmDiff.mp h1 with ⟨hL', _⟩ | ⟨hJ', _⟩
        · exact Or.inl hL'
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hJ'))
      · exact Or.inr (Or.inr h2)
    rcases this with h1 | rfl | h3
    · have := hLsub h1; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    · simp
    · have := hRsub h3; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
  · rw [hfilt_sd, hfilt_sd, hLfilt, hRfilt]
    simp [hj]

/-- **Odd-Layer Exact Support Projection Lemma**:
For ANY `S ⊆ 3s ℤ` (`s > 0`), EVERY monomial `T` in `backpropXString s S` satisfies
`OnSublattice s T` AND `T ∩ 3s ℤ = S`! Hence distinct `S₁ ≠ S₂ ⊆ 3s ℤ` have DISJOINT supports. -/
private lemma support_backpropXString (s : ℤ) (hs : 0 < s) (S : Finset ℤ) (hS : OnSublattice (3 * s) S) :
    ∀ T ∈ (backpropXString s S).support,
      OnSublattice s T ∧ T.filter (fun a => (3 * s) ∣ a) = S := by
  induction S using Finset.induction with
  | empty =>
    intro T hT
    have h1 : backpropXString s ∅ = 1 := by simp [backpropXString]
    rw [h1] at hT
    have hTeq : T = ∅ := Finset.mem_singleton.mp (support_single_subset ∅ 1 hT)
    subst hTeq; simp [OnSublattice]
  | insert j S hjS ih =>
    intro T hT
    rw [backpropXString, Finset.prod_insert hjS] at hT
    obtain ⟨A, hA, B, hB, rfl⟩ := support_mul_mem hT
    have hj_div : (3 * s) ∣ j := hS j (Finset.mem_insert_self j S)
    have hS_sub : OnSublattice (3 * s) S := fun k hk => hS k (Finset.mem_insert_of_mem hk)
    obtain ⟨hAsub, hAfilt⟩ := support_xSiteBackprop s j hs hj_div A hA
    obtain ⟨hBsub, hBfilt⟩ := ih hS_sub B hB
    have hA_on : OnSublattice s A := by
      intro a ha
      have ha' := hAsub ha
      rcases hj_div with ⟨q, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with rfl | rfl | rfl | rfl | rfl
      · exact ⟨3 * q - 4, by ring⟩
      · exact ⟨3 * q - 2, by ring⟩
      · exact ⟨3 * q, by ring⟩
      · exact ⟨3 * q + 2, by ring⟩
      · exact ⟨3 * q + 4, by ring⟩
    have hfilt_sd : (symmDiff A B).filter (fun a => (3 * s) ∣ a) =
        symmDiff (A.filter (fun a => (3 * s) ∣ a)) (B.filter (fun a => (3 * s) ∣ a)) := by
      ext a; simp [Finset.mem_symmDiff]; tauto
    constructor
    · intro a ha
      rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hA_on a h1
      · exact hBsub a h2
    · rw [hfilt_sd, hAfilt, hBfilt, XOp.finset_symmDiff_of_disjoint (Finset.disjoint_singleton_left.mpr hjS)]
      simp

private lemma zBlock_disjoint (s : ℤ) (hs : 0 < s) {j k : ℤ}
    (hj : (3 * s) ∣ j) (hk : (3 * s) ∣ k) (hne : j ≠ k) :
    Disjoint (zBlock s j) (zBlock s k) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rcases hj with ⟨q, rfl⟩
  rcases hk with ⟨r, rfl⟩
  have hqr : q ≠ r := fun h => hne (by rw [h])
  simp only [zBlock, Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
  rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with hEq | hEq | hEq
  · have : (3 * (q - r)) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r) - 7) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r) - 14) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r) + 7) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r)) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r) - 7) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r) + 14) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r) + 7) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · have : (3 * (q - r)) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega

private lemma support_zSiteBackprop (s j : ℤ) :
    ∀ T ∈ (zSiteBackprop s j).support,
      T ⊆ zBlock s j ∧ T.Nonempty ∧
      (T = {j - 7 * s} ∨ T = {j} ∨ T = {j + 7 * s} ∨ T = zBlock s j) := by
  intro T hT
  unfold zSiteBackprop at hT
  rcases Finset.mem_union.mp (support_add_subset _ _ hT) with h123 | h4
  · rcases Finset.mem_union.mp (support_add_subset _ _ h123) with h12 | h3
    · rcases Finset.mem_union.mp (support_add_subset _ _ h12) with h1 | h2
      · have := Finset.mem_singleton.mp (support_single_subset _ _ h1); subst this
        exact ⟨by intro a ha; simp_all [zBlock], ⟨j - 7 * s, by simp⟩, Or.inl rfl⟩
      · have := Finset.mem_singleton.mp (support_single_subset _ _ h2); subst this
        exact ⟨by intro a ha; simp_all [zBlock], ⟨j, by simp⟩, Or.inr (Or.inl rfl)⟩
    · have := Finset.mem_singleton.mp (support_single_subset _ _ h3); subst this
      exact ⟨by intro a ha; simp_all [zBlock], ⟨j + 7 * s, by simp⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · have := Finset.mem_singleton.mp (support_single_subset _ _ h4); subst this
    exact ⟨Finset.Subset.rfl, ⟨j - 7 * s, by simp⟩, Or.inr (Or.inr (Or.inr rfl))⟩

private lemma coeff_zSiteBackprop_ne_zero (s j : ℤ) (hs : 0 < s) (T : Finset ℤ)
    (hT : T = {j - 7 * s} ∨ T = {j} ∨ T = {j + 7 * s} ∨ T = zBlock s j) :
    (zSiteBackprop s j).coeff T ≠ 0 := by
  have h12 : j - 7 * s ≠ j := by omega
  have h13 : j - 7 * s ≠ j + 7 * s := by omega
  have h23 : j ≠ j + 7 * s := by omega
  have hne_12 : ({j - 7 * s} : Finset ℤ) ≠ {j} := by simp [h12]
  have hne_13 : ({j - 7 * s} : Finset ℤ) ≠ {j + 7 * s} := by simp [h13]
  have hne_23 : ({j} : Finset ℤ) ≠ {j + 7 * s} := by simp [h23]
  have hne_14 : ({j - 7 * s} : Finset ℤ) ≠ zBlock s j := by
    intro h; have : j ∈ ({j - 7 * s} : Finset ℤ) := h ▸ (by simp [zBlock]); simp [h12.symm] at this
  have hne_24 : ({j} : Finset ℤ) ≠ zBlock s j := by
    intro h; have : j - 7 * s ∈ ({j} : Finset ℤ) := h ▸ (by simp [zBlock]); simp [h12] at this
  have hne_34 : ({j + 7 * s} : Finset ℤ) ≠ zBlock s j := by
    intro h; have : j ∈ ({j + 7 * s} : Finset ℤ) := h ▸ (by simp [zBlock]); simp [h23] at this
  unfold zSiteBackprop
  simp only [XOp.coeff_add, XOp.coeff_single]
  change (if {j - 7 * s} = T then (1 / 2 : ℝ) else 0) +
    (if {j} = T then 1 / 2 else 0) +
    (if {j + 7 * s} = T then 1 / 2 else 0) +
    (if zBlock s j = T then -(1 / 2) else 0) ≠ 0
  rcases hT with rfl | rfl | rfl | rfl
  · simp [hne_12.symm, hne_13.symm, hne_14.symm]
  · simp [hne_12, hne_23.symm, hne_24.symm]
  · simp [hne_13, hne_23, hne_34.symm]
  · simp [hne_14, hne_24, hne_34]

/-- **Even-Layer Disjoint-Block Signature Lemma**:
For ANY `S ⊆ 3s ℤ` (`s > 0`), EVERY monomial `T` in `backpropZString s S` satisfies:
`OnSublattice s T`, `T ⊆ S.biUnion (zBlock s)`, AND for every `k ∈ 3s ℤ`,
`k ∈ S ↔ (T ∩ zBlock s k).Nonempty`! Hence distinct `S₁ ≠ S₂ ⊆ 3s ℤ` have DISJOINT supports. -/
private lemma support_backpropZString (s : ℤ) (hs : 0 < s) (S : Finset ℤ) (hS : OnSublattice (3 * s) S) :
    ∀ T ∈ (backpropZString s S).support,
      OnSublattice s T ∧ T ⊆ S.biUnion (zBlock s) ∧
      ∀ k : ℤ, (3 * s) ∣ k → (k ∈ S ↔ (T ∩ zBlock s k).Nonempty) := by
  induction S using Finset.induction with
  | empty =>
    intro T hT
    have h1 : backpropZString s ∅ = 1 := by simp [backpropZString]
    rw [h1] at hT
    have hTeq : T = ∅ := Finset.mem_singleton.mp (support_single_subset ∅ 1 hT)
    subst hTeq; simp [OnSublattice]
  | insert j S hjS ih =>
    intro T hT
    rw [backpropZString, Finset.prod_insert hjS] at hT
    obtain ⟨A, hA, B, hB, rfl⟩ := support_mul_mem hT
    have hj_div : (3 * s) ∣ j := hS j (Finset.mem_insert_self j S)
    have hS_sub : OnSublattice (3 * s) S := fun k hk => hS k (Finset.mem_insert_of_mem hk)
    obtain ⟨hAsub, hAne, _⟩ := support_zSiteBackprop s j A hA
    obtain ⟨hB_on, hBsub, hBsig⟩ := ih hS_sub B hB
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a haA haB
      have ha_bj := hAsub haA
      obtain ⟨k, hkS, ha_bk⟩ := Finset.mem_biUnion.mp (hBsub haB)
      have hjk : j ≠ k := fun h => hjS (h ▸ hkS)
      exact Finset.disjoint_left.mp (zBlock_disjoint s hs hj_div (hS_sub k hkS) hjk) ha_bj ha_bk
    rw [XOp.finset_symmDiff_of_disjoint hAB_disj]
    have hA_on : OnSublattice s A := by
      intro a ha
      have ha' := hAsub ha
      rcases hj_div with ⟨q, rfl⟩
      simp only [zBlock, Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with rfl | rfl | rfl
      · exact ⟨3 * q - 7, by ring⟩
      · exact ⟨3 * q, by ring⟩
      · exact ⟨3 * q + 7, by ring⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact hA_on a h1
      · exact hB_on a h2
    · rw [Finset.biUnion_insert]
      exact Finset.union_subset_union hAsub hBsub
    · intro k hk_div
      by_cases hkj : k = j
      · subst hkj
        constructor
        · intro _; obtain ⟨a, haA⟩ := hAne
          exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_union_left B haA, hAsub haA⟩⟩
        · intro _; exact Finset.mem_insert_self k S
      · have hA_disj_k : Disjoint A (zBlock s k) :=
          Disjoint.mono_left hAsub (zBlock_disjoint s hs hj_div hk_div (Ne.symm hkj))
        have hinter : (A ∪ B) ∩ zBlock s k = B ∩ zBlock s k := by
          rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hA_disj_k,
            Finset.empty_union]
        rw [hinter, Finset.mem_insert, or_iff_right hkj]
        exact hBsig k hk_div

/-- **Exact Closed-Form Support Criterion for `backpropZString`**:
For `S ⊆ 3s ℤ` and any per-site choice `c : ℤ → Finset ℤ` picking one of the 4 valid terms
`{{j-7s}, {j}, {j+7s}, zBlock s j}` for each `j ∈ S`, the union `T = S.biUnion c` has
EXACT nonzero coefficient `∏ j ∈ S, (zSiteBackprop s j).coeff (c j) ≠ 0` in `backpropZString s S`! -/
private lemma coeff_backpropZString_choice (s : ℤ) (hs : 0 < s) (S : Finset ℤ)
    (hS : OnSublattice (3 * s) S) (c : ℤ → Finset ℤ)
    (hc : ∀ j ∈ S, c j = {j - 7 * s} ∨ c j = {j} ∨ c j = {j + 7 * s} ∨ c j = zBlock s j) :
    (backpropZString s S).coeff (S.biUnion c) = ∏ j ∈ S, (zSiteBackprop s j).coeff (c j) ∧
    (backpropZString s S).coeff (S.biUnion c) ≠ 0 := by
  induction S using Finset.induction with
  | empty =>
    simp [backpropZString, XOp.coeff_one]
  | insert j S hjS ih =>
    have hj_div : (3 * s) ∣ j := hS j (Finset.mem_insert_self j S)
    have hS_sub : OnSublattice (3 * s) S := fun k hk => hS k (Finset.mem_insert_of_mem hk)
    have hc_j := hc j (Finset.mem_insert_self j S)
    have hc_S : ∀ k ∈ S, c k = {k - 7 * s} ∨ c k = {k} ∨ c k = {k + 7 * s} ∨ c k = zBlock s k :=
      fun k hk => hc k (Finset.mem_insert_of_mem hk)
    have hc_sub_block : ∀ k, (c k = {k - 7 * s} ∨ c k = {k} ∨ c k = {k + 7 * s} ∨ c k = zBlock s k) →
        c k ⊆ zBlock s k := by
      intro k hk; rcases hk with h | h | h | h <;> rw [h]
      · intro a ha; simp_all [zBlock]
      · intro a ha; simp_all [zBlock]
      · intro a ha; simp_all [zBlock]
    have hdisj_jS : Disjoint (c j) (S.biUnion c) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨k, hkS, ha_ck⟩ := Finset.mem_biUnion.mp ha2
      have hjk : j ≠ k := fun h => hjS (h ▸ hkS)
      exact Finset.disjoint_left.mp (zBlock_disjoint s hs hj_div (hS_sub k hkS) hjk)
        (hc_sub_block j hc_j ha1) (hc_sub_block k (hc_S k hkS) ha_ck)
    obtain ⟨ih_eq, ih_ne⟩ := ih hS_sub hc_S
    rw [backpropZString, Finset.prod_insert hjS, Finset.biUnion_insert,
      Finset.prod_insert hjS]
    change (zSiteBackprop s j * backpropZString s S).coeff (c j ∪ S.biUnion c) = _ ∧
      (zSiteBackprop s j * backpropZString s S).coeff (c j ∪ S.biUnion c) ≠ 0
    have hcoeff : (zSiteBackprop s j * backpropZString s S).coeff (c j ∪ S.biUnion c) =
        (zSiteBackprop s j).coeff (c j) * (backpropZString s S).coeff (S.biUnion c) := by
      rw [XOp.coeff_mul]
      have hc_mem : c j ∈ (zSiteBackprop s j).support :=
        (XOp.mem_support_iff _ _).mpr (coeff_zSiteBackprop_ne_zero s j hs (c j) hc_j)
      rw [Finset.sum_eq_single (c j)]
      · have hsd : symmDiff (c j) (c j ∪ S.biUnion c) = S.biUnion c := by
          rw [← XOp.finset_symmDiff_of_disjoint hdisj_jS, symmDiff_symmDiff_cancel_left]
        rw [hsd]
      · intro A hA hne
        suffices h0 : (backpropZString s S).coeff (symmDiff A (c j ∪ S.biUnion c)) = 0 by
          rw [h0, mul_zero]
        by_contra hnz
        have hmem : symmDiff A (c j ∪ S.biUnion c) ∈ (backpropZString s S).support :=
          (XOp.mem_support_iff _ _).mpr hnz
        obtain ⟨_, hsub_B, _⟩ := support_backpropZString s hs S hS_sub _ hmem
        have hAsub := (support_zSiteBackprop s j A hA).1
        have hdisj_block : Disjoint (zBlock s j) (S.biUnion (zBlock s)) := by
          rw [Finset.disjoint_biUnion_right]
          intro k hkS
          exact zBlock_disjoint s hs hj_div (hS_sub k hkS) (fun h => hjS (h ▸ hkS))
        have hAeq : A = c j := by
          ext a
          constructor
          · intro haA
            by_contra ha_not
            have ha_in_sd : a ∈ symmDiff A (c j ∪ S.biUnion c) := by
              refine Finset.mem_symmDiff.mpr (Or.inl ⟨haA, ?_⟩)
              intro ha_u
              rcases Finset.mem_union.mp ha_u with h1 | h2
              · exact ha_not h1
              · obtain ⟨k, hkS, hak⟩ := Finset.mem_biUnion.mp h2
                exact Finset.disjoint_left.mp hdisj_block (hAsub haA)
                  (Finset.mem_biUnion.mpr ⟨k, hkS, hc_sub_block k (hc_S k hkS) hak⟩)
            exact Finset.disjoint_left.mp hdisj_block (hAsub haA) (hsub_B ha_in_sd)
          · intro haC
            by_contra ha_not
            have ha_in_sd : a ∈ symmDiff A (c j ∪ S.biUnion c) :=
              Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_left _ haC, ha_not⟩)
            exact Finset.disjoint_left.mp hdisj_block (hc_sub_block j hc_j haC) (hsub_B ha_in_sd)
        exact hne hAeq
      · intro hnot; exact False.elim (hnot hc_mem)
    rw [hcoeff]
    exact ⟨by rw [ih_eq], mul_ne_zero (coeff_zSiteBackprop_ne_zero s j hs (c j) hc_j) ih_ne⟩

/-- **Universal Single-Layer Cross-Branch Non-Cancellation Theorem**:
At EVERY layer `f ≥ 1` (both odd `QEC_f^X` and even `QEC_f^Z`), if `P` is supported on `3^f ℤ`:
1. `backpropLayer f P` is supported on `3^{f-1} ℤ`;
2. Distinct `S₁ ≠ S₂` on `3^f ℤ` produce **PAIRWISE DISJOINT** supports under `backpropLayer f`;
3. Consequently, for EVERY `S` on `3^f ℤ` and EVERY `T` in the support of the single-string
   backpropagation of `S`, NO OTHER BRANCH in `P` can ever contribute to `T`, so
   `(backpropLayer f P).coeff T = P.coeff S * (singleBackprop f S).coeff T`! -/
private lemma backpropLayer_noncancellation (f : ℕ) (hf : 1 ≤ f) (P : XOp)
    (hP : OpOnSublattice ((3 : ℤ) ^ f) P) :
    OpOnSublattice ((3 : ℤ) ^ (f - 1)) (backpropLayer f P) ∧
    ∀ S : Finset ℤ, OnSublattice ((3 : ℤ) ^ f) S →
      let bpS := if f % 2 = 1 then backpropXString (layerStep f) S
                 else backpropZString (layerStep f) S
      ∀ T ∈ bpS.support, (backpropLayer f P).coeff T = P.coeff S * bpS.coeff T := by
  have hs_pos : 0 < layerStep f := layerStep_pos f
  have h3s : (3 : ℤ) * layerStep f = (3 : ℤ) ^ f := by
    unfold layerStep
    conv_rhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
  have hdisj_single : ∀ S₁ S₂ : Finset ℤ,
      OnSublattice ((3 : ℤ) ^ f) S₁ → OnSublattice ((3 : ℤ) ^ f) S₂ → S₁ ≠ S₂ →
      ∀ T, T ∈ (if f % 2 = 1 then backpropXString (layerStep f) S₁
                else backpropZString (layerStep f) S₁).support →
           T ∉ (if f % 2 = 1 then backpropXString (layerStep f) S₂
                else backpropZString (layerStep f) S₂).support := by
    intro S₁ S₂ hS₁ hS₂ hne T hT₁ hT₂
    rw [← h3s] at hS₁ hS₂
    split_ifs at hT₁ hT₂ with hodd
    · have e1 := (support_backpropXString (layerStep f) hs_pos S₁ hS₁ T hT₁).2
      have e2 := (support_backpropXString (layerStep f) hs_pos S₂ hS₂ T hT₂).2
      exact hne (e1.symm.trans e2)
    · have e1 := (support_backpropZString (layerStep f) hs_pos S₁ hS₁ T hT₁).2.2
      have e2 := (support_backpropZString (layerStep f) hs_pos S₂ hS₂ T hT₂).2.2
      apply hne; ext k
      by_cases hk : (3 * layerStep f) ∣ k
      · rw [e1 k hk, e2 k hk]
      · exact ⟨fun h => False.elim (hk (hS₁ k h)), fun h => False.elim (hk (hS₂ k h))⟩
  constructor
  · intro T hT
    rw [XOp.mem_support_iff, backpropLayer, XOp.sum_coeff] at hT
    obtain ⟨S, hS_mem, hS_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    rw [XOp.coeff_smul] at hS_nz
    have hT_in : T ∈ (if f % 2 = 1 then backpropXString (layerStep f) S
                      else backpropZString (layerStep f) S).support :=
      (XOp.mem_support_iff _ _).mpr (right_ne_zero_of_mul hS_nz)
    have hS_on : OnSublattice (3 * layerStep f) S := h3s.symm ▸ hP S hS_mem
    split_ifs at hT_in with hodd
    · exact (support_backpropXString (layerStep f) hs_pos S hS_on T hT_in).1
    · exact (support_backpropZString (layerStep f) hs_pos S hS_on T hT_in).1
  · intro S hS bpS T hT
    unfold backpropLayer
    rw [XOp.sum_coeff]
    by_cases hSm : S ∈ P.support
    · rw [Finset.sum_eq_single S]
      · rw [XOp.coeff_smul]
      · intro S' hS' hne
        have hnot : T ∉ (if f % 2 = 1 then backpropXString (layerStep f) S'
                         else backpropZString (layerStep f) S').support :=
          hdisj_single S S' hS (hP S' hS') hne.symm T hT
        have h0 : (if f % 2 = 1 then backpropXString (layerStep f) S'
                   else backpropZString (layerStep f) S').coeff T = 0 := by
          rwa [XOp.mem_support_iff, not_not] at hnot
        rw [XOp.coeff_smul, h0, mul_zero]
      · intro h; exact False.elim (h hSm)
    · have hP0 : P.coeff S = 0 := by rwa [XOp.mem_support_iff, not_not] at hSm
      rw [hP0, zero_mul]
      apply Finset.sum_eq_zero; intro S' hS'
      have hne : S ≠ S' := fun h => hSm (h ▸ hS')
      have hnot : T ∉ (if f % 2 = 1 then backpropXString (layerStep f) S'
                       else backpropZString (layerStep f) S').support :=
        hdisj_single S S' hS (hP S' hS') hne T hT
      have h0 : (if f % 2 = 1 then backpropXString (layerStep f) S'
                 else backpropZString (layerStep f) S').coeff T = 0 := by
        rwa [XOp.mem_support_iff, not_not] at hnot
      rw [XOp.coeff_smul, h0, mul_zero]

private lemma backpropAtLayer_onSublattice (d f : ℕ) (hf : f ≤ d) :
    OpOnSublattice ((3 : ℤ) ^ f) (backpropAtLayer d f) := by
  have hrec : ∀ t : ℕ, t ≤ d → OpOnSublattice ((3 : ℤ) ^ (d - t)) (backpropSteps d t) := by
    intro t
    induction t with
    | zero =>
      intro _ S hS
      have hSe : S = {0} := Finset.mem_singleton.mp (support_single_subset {0} 1 hS)
      subst hSe; intro j hj; simp [Finset.mem_singleton.mp hj]
    | succ t ih =>
      intro ht
      rw [backpropSteps]
      have h1 : 1 ≤ d - t := by omega
      have hsub := (backpropLayer_noncancellation (d - t) h1 (backpropSteps d t) (ih (by omega))).1
      simpa [show d - (t + 1) = d - t - 1 by omega] using hsub
  simpa [backpropAtLayer, show d - (d - f) = f by omega] using hrec (d - f) (Nat.sub_le d f)

/-! ### Exact Appendix I Definitions `l_f`, `L_j^{(f)}`, `R_k^{(f)}`, `H^{(f)}` & Full Induction -/

/-- Exact length `l_f` of `G^{(f)}_{(j+3^f)(k-3^f)}` in `H^{(f)}` (Eq. (I11) & Table III):
`l_f = (3^{d-f} - 1)/8` for odd `f`, `(3^{d-f} + 13)/8` for even `f`. -/
def lLayer (d f : ℕ) : ℕ :=
  if f % 2 = 1 then (3 ^ (d - f) - 1) / 8 else (3 ^ (d - f) + 13) / 8

/-- Central double-string site set `M_d(f) = G^{(f)}_{outer} ∪ G^{(f)}_{inner} = { m · 3^f | -l_f ≤ m ≤ l_f }`. -/
def midSet (f l : ℕ) : Finset ℤ :=
  (Finset.Icc (-(l : ℤ)) (l : ℤ)).image (fun m => m * (3 : ℤ) ^ f)

/-- Exact left wing site set `L^{(f)}_{j}` of Eqs. (I1)–(I6) at `j = -l_f · 3^f`. -/
def leftWing (d f : ℕ) : Finset ℤ :=
  let j : ℤ := -((lLayer d f : ℤ) * (3 : ℤ) ^ f)
  if f % 2 = 1 then
    (Finset.range ((d - 2 - f) / 2)).biUnion fun g =>
      let kg : ℤ := (((23 * 3 ^ (2 * g) + 1) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ f
      {j - kg - 3 * (3 : ℤ) ^ (f + 2 * g), j - kg}
  else
    (Finset.range ((d - 3 - f) / 2)).biUnion fun g =>
      let lg : ℤ := (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ f
      {j - lg - 9 * (3 : ℤ) ^ (f + 2 * g), j - lg}

/-- Exact right wing site set `R^{(f)}_{k}` of Eqs. (I1)–(I6) at `k = +l_f · 3^f` (mirror of `leftWing`). -/
def rightWing (d f : ℕ) : Finset ℤ :=
  (leftWing d f).image Neg.neg

/-- Exact site set of the Appendix I product `H^{(f)}_{(-l_f 3^f)(+l_f 3^f)}` (Eq. (G7)). -/
def hSet (d f : ℕ) : Finset ℤ :=
  leftWing d f ∪ midSet f (lLayer d f) ∪ rightWing d f

private lemma pow3_even_mod8 (m : ℕ) : 3 ^ (2 * m) % 8 = 1 := by
  induction m with
  | zero => decide
  | succ n ih =>
    have : 3 ^ (2 * (n + 1)) = 9 * 3 ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
    rw [this, Nat.mul_mod, ih]

private lemma pow3_odd_mod8 (m : ℕ) : 3 ^ (2 * m + 1) % 8 = 3 := by
  have : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by rw [pow_succ]; ring
  rw [this, Nat.mul_mod, pow3_even_mod8]

private lemma lLayer_base (k : ℕ) : lLayer (2 * k + 5) (2 * k + 3) = 1 := by
  unfold lLayer
  have hodd : (2 * k + 3) % 2 = 1 := by omega
  have hsub : 2 * k + 5 - (2 * k + 3) = 2 := by omega
  simp [hodd, hsub]

private lemma lLayer_odd_step (k f : ℕ) (hodd : f % 2 = 1) (hfd : f ≤ 2 * k + 3) :
    lLayer (2 * k + 5) (f - 1) = 3 * lLayer (2 * k + 5) f + 2 := by
  unfold lLayer
  have heven : (f - 1) % 2 = 0 := by omega
  simp only [hodd, heven, ↓reduceIte, zero_ne_one]
  obtain ⟨m, hm⟩ : ∃ m, 2 * k + 5 - f = 2 * m := ⟨(2 * k + 5 - f) / 2, by omega⟩
  have hsub : 2 * k + 5 - (f - 1) = 2 * m + 1 := by omega
  rw [hm, hsub]
  have hmod := pow3_even_mod8 m
  have hpow : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by rw [pow_succ]; ring
  have hge1 : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma lLayer_even_step (k f : ℕ) (heven : f % 2 = 0) (hf2 : 2 ≤ f) (hfd : f ≤ 2 * k + 3) :
    lLayer (2 * k + 5) (f - 1) = 3 * lLayer (2 * k + 5) f - 5 := by
  unfold lLayer
  have hodd : (f - 1) % 2 = 1 := by omega
  simp only [hodd, heven, ↓reduceIte, zero_ne_one]
  obtain ⟨m, hm⟩ : ∃ m, 2 * k + 5 - f = 2 * m + 1 := ⟨(2 * k + 5 - f) / 2, by omega⟩
  have hsub : 2 * k + 5 - (f - 1) = 2 * m + 2 := by omega
  rw [hm, hsub]
  have hmod := pow3_odd_mod8 m
  have hpow : 3 ^ (2 * m + 2) = 3 * 3 ^ (2 * m + 1) := by rw [pow_succ]; ring
  have hge3 : 3 ≤ 3 ^ (2 * m + 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma lLayer_ge_one (k f : ℕ) (hfd : f ≤ 2 * k + 3) :
    1 ≤ lLayer (2 * k + 5) f := by
  unfold lLayer
  split_ifs with hodd
  · have hge : 2 ≤ 2 * k + 5 - f := by omega
    have hpow : 9 ≤ 3 ^ (2 * k + 5 - f) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (2 * k + 5 - f) := Nat.pow_le_pow_right (by norm_num) hge
    omega
  · have hpow : 1 ≤ 3 ^ (2 * k + 5 - f) := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma lLayer_even_ge_five (k f : ℕ) (heven : f % 2 = 0) (hfd : f ≤ 2 * k + 3) :
    5 ≤ lLayer (2 * k + 5) f := by
  unfold lLayer
  simp only [heven, zero_ne_one, ↓reduceIte]
  have hge : 3 ≤ 2 * k + 5 - f := by omega
  have hpow : 27 ≤ 3 ^ (2 * k + 5 - f) := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (2 * k + 5 - f) := Nat.pow_le_pow_right (by norm_num) hge
  omega

/-- Exact Wing Recursion (Eqs. (G8)–(G9)): for odd `f`, `leftWing d (f - 1) = leftWing d f`. -/
private lemma leftWing_odd_step (k f : ℕ) (hodd : f % 2 = 1) (hfd : f ≤ 2 * k + 3) :
    leftWing (2 * k + 5) (f - 1) = leftWing (2 * k + 5) f := by
  unfold leftWing
  have heven : (f - 1) % 2 = 0 := by omega
  simp only [hodd, heven, ↓reduceIte, zero_ne_one]
  have hrange : (2 * k + 5 - 3 - (f - 1)) / 2 = (2 * k + 5 - 2 - f) / 2 := by omega
  rw [hrange]
  apply Finset.biUnion_congr rfl; intro g _
  have hl := lLayer_odd_step k f hodd hfd
  have hmod := pow3_even_mod8 g
  have h3pow : (3 : ℤ) ^ f = 3 * (3 : ℤ) ^ (f - 1) := by
    conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
  have h3powg : (3 : ℤ) ^ (f + 2 * g) = 3 * (3 : ℤ) ^ (f - 1 + 2 * g) := by
    conv_lhs => rw [show f + 2 * g = (f - 1 + 2 * g) + 1 by omega, pow_succ']
  have hnum : (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) + 2 =
      3 * (((23 * 3 ^ (2 * g) + 1) / 8 : ℕ) : ℤ) := by
    have hge : 13 ≤ 69 * 3 ^ (2 * g) := by
      have := Nat.one_le_pow (2 * g) 3 (by norm_num); omega
    have hnat : (69 * 3 ^ (2 * g) - 13) / 8 + 2 = 3 * ((23 * 3 ^ (2 * g) + 1) / 8) := by omega
    exact_mod_cast hnat
  have hmul : ((((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) + 2) * (3 : ℤ) ^ (f - 1) =
      3 * (((23 * 3 ^ (2 * g) + 1) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ (f - 1) := by
    rw [hnum]
  have hlZ : (lLayer (2 * k + 5) (f - 1) : ℤ) = 3 * (lLayer (2 * k + 5) f : ℤ) + 2 := by
    exact_mod_cast hl
  have heq_right : -((lLayer (2 * k + 5) (f - 1) : ℤ) * (3 : ℤ) ^ (f - 1)) -
      (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ (f - 1) =
      -((lLayer (2 * k + 5) f : ℤ) * (3 : ℤ) ^ f) -
      (((23 * 3 ^ (2 * g) + 1) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ f := by
    rw [hlZ, h3pow]; linarith
  have heq_span : (9 : ℤ) * (3 : ℤ) ^ (f - 1 + 2 * g) = 3 * (3 : ℤ) ^ (f + 2 * g) := by
    rw [h3powg]; ring
  rw [heq_right, heq_span]

/-- Exact Wing Recursion (Eqs. (G10)–(G11)): for even `f`, `leftWing d (f - 1)` adds the new
pair `{j_{f-1} - 6s, j_{f-1} - 3s}` to `leftWing d f`. -/
private lemma leftWing_even_step (k f : ℕ) (heven : f % 2 = 0) (hf2 : 2 ≤ f) (hfd : f ≤ 2 * k + 3) :
    let s := layerStep f
    let j_new : ℤ := -((lLayer (2 * k + 5) (f - 1) : ℤ) * s)
    leftWing (2 * k + 5) (f - 1) = leftWing (2 * k + 5) f ∪ {j_new - 6 * s, j_new - 3 * s} := by
  dsimp only
  unfold leftWing layerStep
  have hodd : (f - 1) % 2 = 1 := by omega
  simp only [hodd, heven, ↓reduceIte, zero_ne_one]
  have hrange : (2 * k + 5 - 2 - (f - 1)) / 2 = (2 * k + 5 - 3 - f) / 2 + 1 := by omega
  rw [hrange, Finset.range_add_one', Finset.biUnion_insert, Finset.union_comm]
  congr 1
  · have hpair : ∀ g : ℕ,
        ({-((lLayer (2 * k + 5) (f - 1) : ℤ) * (3 : ℤ) ^ (f - 1)) -
            (((23 * 3 ^ (2 * (g + 1)) + 1) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ (f - 1) -
            3 * (3 : ℤ) ^ (f - 1 + 2 * (g + 1)),
          -((lLayer (2 * k + 5) (f - 1) : ℤ) * (3 : ℤ) ^ (f - 1)) -
            (((23 * 3 ^ (2 * (g + 1)) + 1) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ (f - 1)} : Finset ℤ) =
        {-((lLayer (2 * k + 5) f : ℤ) * (3 : ℤ) ^ f) -
            (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ f -
            9 * (3 : ℤ) ^ (f + 2 * g),
          -((lLayer (2 * k + 5) f : ℤ) * (3 : ℤ) ^ f) -
            (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ f} := by
      intro g
      have hl := lLayer_even_step k f heven hf2 hfd
      have hl5 := lLayer_even_ge_five k f heven hfd
      have hmod := pow3_even_mod8 g
      have hmod1 := pow3_even_mod8 (g + 1)
      have hpow9 : 3 ^ (2 * (g + 1)) = 9 * 3 ^ (2 * g) := by
        rw [show 2 * (g + 1) = 2 * g + 2 by omega, pow_add]; ring
      have h3pow : (3 : ℤ) ^ f = 3 * (3 : ℤ) ^ (f - 1) := by
        conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
      have h3powg : (3 : ℤ) ^ (f - 1 + 2 * (g + 1)) = 3 * (3 : ℤ) ^ (f + 2 * g) := by
        conv_lhs => rw [show f - 1 + 2 * (g + 1) = (f + 2 * g) + 1 by omega, pow_succ']
      have hnum : (((23 * 3 ^ (2 * (g + 1)) + 1) / 8 : ℕ) : ℤ) - 5 =
          3 * (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) := by
        have hge1 : 13 ≤ 69 * 3 ^ (2 * g) := by
          have := Nat.one_le_pow (2 * g) 3 (by norm_num); omega
        have hge2 : 5 ≤ (23 * 3 ^ (2 * (g + 1)) + 1) / 8 := by
          have := Nat.one_le_pow (2 * g) 3 (by norm_num); omega
        have hnat : (23 * 3 ^ (2 * (g + 1)) + 1) / 8 - 5 = 3 * ((69 * 3 ^ (2 * g) - 13) / 8) := by
          omega
        omega
      have hlZ : (lLayer (2 * k + 5) (f - 1) : ℤ) = 3 * (lLayer (2 * k + 5) f : ℤ) - 5 := by
        omega
      have heq_right : -((lLayer (2 * k + 5) (f - 1) : ℤ) * (3 : ℤ) ^ (f - 1)) -
          (((23 * 3 ^ (2 * (g + 1)) + 1) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ (f - 1) =
          -((lLayer (2 * k + 5) f : ℤ) * (3 : ℤ) ^ f) -
          (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ f := by
        rw [hlZ, h3pow]
        have hmul : ((((23 * 3 ^ (2 * (g + 1)) + 1) / 8 : ℕ) : ℤ) - 5) * (3 : ℤ) ^ (f - 1) =
            3 * (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) * (3 : ℤ) ^ (f - 1) := by
          rw [hnum]
        linarith
      have heq_span : 3 * (3 : ℤ) ^ (f - 1 + 2 * (g + 1)) = 9 * (3 : ℤ) ^ (f + 2 * g) := by
        rw [h3powg]; ring
      rw [heq_right, heq_span]
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨g', ⟨g, hg, rfl⟩, ha⟩
      exact ⟨g, hg, (hpair g) ▸ ha⟩
    · rintro ⟨g, hg, ha⟩
      exact ⟨g + 1, ⟨g, hg, rfl⟩, (hpair g).symm ▸ ha⟩
  · simp only [mul_zero, pow_zero, mul_one]
    have h24 : ((23 + 1) / 8 : ℕ) = 3 := by decide
    rw [h24]; push_cast; congr 1; ring

private lemma hSet_onSublattice (k f : ℕ) :
    OnSublattice ((3 : ℤ) ^ f) (hSet (2 * k + 5) f) := by
  have hleft : OnSublattice ((3 : ℤ) ^ f) (leftWing (2 * k + 5) f) := by
    intro a ha
    unfold leftWing at ha
    split_ifs at ha with hodd
    · obtain ⟨g, _, ha'⟩ := Finset.mem_biUnion.mp ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      have hpow : (3 : ℤ) ^ (f + 2 * g) = (3 : ℤ) ^ f * (3 : ℤ) ^ (2 * g) := pow_add _ _ _
      rcases ha' with rfl | rfl
      · rw [hpow]; exact ⟨-(lLayer (2 * k + 5) f : ℤ) - (((23 * 3 ^ (2 * g) + 1) / 8 : ℕ) : ℤ) -
          3 * (3 : ℤ) ^ (2 * g), by ring⟩
      · exact ⟨-(lLayer (2 * k + 5) f : ℤ) - (((23 * 3 ^ (2 * g) + 1) / 8 : ℕ) : ℤ), by ring⟩
    · obtain ⟨g, _, ha'⟩ := Finset.mem_biUnion.mp ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      have hpow : (3 : ℤ) ^ (f + 2 * g) = (3 : ℤ) ^ f * (3 : ℤ) ^ (2 * g) := pow_add _ _ _
      rcases ha' with rfl | rfl
      · rw [hpow]; exact ⟨-(lLayer (2 * k + 5) f : ℤ) - (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) -
          9 * (3 : ℤ) ^ (2 * g), by ring⟩
      · exact ⟨-(lLayer (2 * k + 5) f : ℤ) - (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ), by ring⟩
  intro a ha
  unfold hSet at ha
  rcases Finset.mem_union.mp ha with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hleft a h1
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨m, mul_comm _ _⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h3
    exact dvd_neg.mpr (hleft b hb)

/-- Exact separation properties of `leftWing d f` at odd layers:
all sites are `≤ -(l_f + 3) · 3^f`, and distinct sites are separated by `≥ 3 · 3^f = 9s`. -/
private lemma leftWing_odd_bounds (k f : ℕ) (hodd : f % 2 = 1) :
    let d := 2 * k + 5
    let q : ℤ := (3 : ℤ) ^ f
    let j : ℤ := -((lLayer d f : ℤ) * q)
    (∀ a ∈ leftWing d f, a ≤ j - 3 * q) ∧
    (∀ a ∈ leftWing d f, ∀ b ∈ leftWing d f, a ≠ b → 3 * q ≤ |a - b|) := by
  dsimp only
  have hq : (0 : ℤ) < (3 : ℤ) ^ f := by positivity
  let κ : ℕ → ℤ := fun g => (((23 * 3 ^ (2 * g) + 1) / 8 : ℕ) : ℤ)
  have hκ_ge3 : ∀ g, 3 ≤ κ g := by
    intro g; dsimp [κ]
    have h1 : 1 ≤ 3 ^ (2 * g) := Nat.one_le_pow (2 * g) 3 (by norm_num)
    have hnat : 3 ≤ (23 * 3 ^ (2 * g) + 1) / 8 := by omega
    exact_mod_cast hnat
  have hκ_step : ∀ g, κ g + 3 * (3 : ℤ) ^ (2 * g) + 3 ≤ κ (g + 1) := by
    intro g; dsimp [κ]
    have hmod := pow3_even_mod8 g
    have hpow9 : 3 ^ (2 * (g + 1)) = 9 * 3 ^ (2 * g) := by
      rw [show 2 * (g + 1) = 2 * g + 2 by omega, pow_add]; ring
    have hge := Nat.one_le_pow (2 * g) 3 (by norm_num)
    have hnat : (23 * 3 ^ (2 * g) + 1) / 8 + 3 * 3 ^ (2 * g) + 3 ≤
        (23 * 3 ^ (2 * (g + 1)) + 1) / 8 := by omega
    exact_mod_cast hnat
  have hκ_mono : ∀ g₁ g₂, g₁ < g₂ → κ g₁ + 3 * (3 : ℤ) ^ (2 * g₁) + 3 ≤ κ g₂ := by
    intro g₁ g₂ hlt
    induction g₂ with
    | zero => omega
    | succ m ih =>
      by_cases h : g₁ = m
      · subst h; exact hκ_step g₁
      · have h1 := ih (by omega)
        have h2 := hκ_step m
        have h3 : (0 : ℤ) ≤ 3 * (3 : ℤ) ^ (2 * m) := by positivity
        linarith
  have hmem_form : ∀ a ∈ leftWing (2 * k + 5) f,
      ∃ g : ℕ, a = -((lLayer (2 * k + 5) f : ℤ) * (3 : ℤ) ^ f) - κ g * (3 : ℤ) ^ f -
          3 * (3 : ℤ) ^ (2 * g) * (3 : ℤ) ^ f ∨
        a = -((lLayer (2 * k + 5) f : ℤ) * (3 : ℤ) ^ f) - κ g * (3 : ℤ) ^ f := by
    intro a ha
    unfold leftWing at ha
    simp only [hodd, ↓reduceIte] at ha
    obtain ⟨g, _, ha'⟩ := Finset.mem_biUnion.mp ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
    have hpow : (3 : ℤ) ^ (f + 2 * g) = (3 : ℤ) ^ (2 * g) * (3 : ℤ) ^ f := by
      rw [pow_add, mul_comm]
    rcases ha' with rfl | rfl
    · exact ⟨g, Or.inl (by dsimp [κ]; rw [hpow]; ring)⟩
    · exact ⟨g, Or.inr (by dsimp [κ])⟩
  constructor
  · intro a ha
    obtain ⟨g, rfl | rfl⟩ := hmem_form a ha
    · have h1 := hκ_ge3 g
      have h2 : (0 : ℤ) ≤ 3 * (3 : ℤ) ^ (2 * g) := by positivity
      nlinarith
    · have h1 := hκ_ge3 g
      nlinarith
  · intro a ha b hb hne
    obtain ⟨g₁, ha₁ | ha₂⟩ := hmem_form a ha <;> obtain ⟨g₂, hb₁ | hb₂⟩ := hmem_form b hb
    all_goals
      by_cases hlt : g₁ < g₂
      · have hsep := hκ_mono g₁ g₂ hlt
        have hpos1 : (0 : ℤ) ≤ 3 * (3 : ℤ) ^ (2 * g₁) := by positivity
        have hpos2 : (0 : ℤ) ≤ 3 * (3 : ℤ) ^ (2 * g₂) := by positivity
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
      · by_cases hgt : g₂ < g₁
        · have hsep := hκ_mono g₂ g₁ hgt
          have hpos1 : (0 : ℤ) ≤ 3 * (3 : ℤ) ^ (2 * g₁) := by positivity
          have hpos2 : (0 : ℤ) ≤ 3 * (3 : ℤ) ^ (2 * g₂) := by positivity
          rw [abs_of_nonpos (by nlinarith)]
          nlinarith
        · have heq : g₁ = g₂ := by omega
          subst heq
          have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ (2 * g₁) := by
            exact_mod_cast Nat.one_le_pow (2 * g₁) 3 (by norm_num)
          first
          | (exfalso; apply hne; rw [ha₁, hb₁])
          | (exfalso; apply hne; rw [ha₂, hb₂])
          | (rw [ha₁, hb₂, abs_of_nonpos (by nlinarith)]; nlinarith)
          | (rw [ha₂, hb₁, abs_of_nonneg (by nlinarith)]; nlinarith)

/-- Even-layer wing upper bound: all sites of `leftWing d f` (`f` even) are `≤ -(l_f + 7) · 3^f`. -/
private lemma leftWing_even_le (k f : ℕ) (heven : f % 2 = 0) :
    ∀ a ∈ leftWing (2 * k + 5) f,
      a ≤ -((lLayer (2 * k + 5) f : ℤ) * (3 : ℤ) ^ f) - 7 * (3 : ℤ) ^ f := by
  intro a ha
  unfold leftWing at ha
  simp only [heven, zero_ne_one, ↓reduceIte] at ha
  obtain ⟨g, _, ha'⟩ := Finset.mem_biUnion.mp ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
  have hq : (0 : ℤ) < (3 : ℤ) ^ f := by positivity
  have hge1 : 1 ≤ 3 ^ (2 * g) := Nat.one_le_pow (2 * g) 3 (by norm_num)
  have hlg : (7 : ℤ) ≤ (((69 * 3 ^ (2 * g) - 13) / 8 : ℕ) : ℤ) := by
    have : 7 ≤ (69 * 3 ^ (2 * g) - 13) / 8 := by omega
    exact_mod_cast this
  have hpos : (0 : ℤ) ≤ 9 * (3 : ℤ) ^ (f + 2 * g) := by positivity
  rcases ha' with rfl | rfl <;> nlinarith

/-- Disjoint-support multiplication lemma on `XOp`: if every monomial of `P` is contained in `A`,
every monomial of `Q` is contained in `B`, and `Disjoint A B`, then for any `S ⊆ A` and `T ⊆ B`,
`(P * Q).coeff (S ∪ T) = P.coeff S * Q.coeff T`! -/
private lemma coeff_mul_disjoint_domain (P Q : XOp) (A B : Finset ℤ)
    (hP : ∀ U ∈ P.support, U ⊆ A) (hQ : ∀ V ∈ Q.support, V ⊆ B) (hAB : Disjoint A B)
    (S T : Finset ℤ) (hS : S ⊆ A) (hT : T ⊆ B) :
    (P * Q).coeff (S ∪ T) = P.coeff S * Q.coeff T := by
  rw [XOp.coeff_mul]
  have hdisjST : Disjoint S T := Disjoint.mono hS hT hAB
  by_cases hSm : S ∈ P.support
  · rw [Finset.sum_eq_single S]
    · have hsd : symmDiff S (S ∪ T) = T := by
        rw [← XOp.finset_symmDiff_of_disjoint hdisjST, symmDiff_symmDiff_cancel_left]
      rw [hsd]
    · intro U hU hne
      suffices h0 : Q.coeff (symmDiff U (S ∪ T)) = 0 by rw [h0, mul_zero]
      by_contra hnz
      have hVsub := hQ _ ((XOp.mem_support_iff _ _).mpr hnz)
      have hUsub := hP U hU
      apply hne; ext a
      constructor
      · intro haU
        by_contra ha_not
        have ha_sd : a ∈ symmDiff U (S ∪ T) :=
          Finset.mem_symmDiff.mpr (Or.inl ⟨haU, by
            intro h; rcases Finset.mem_union.mp h with h1 | h2
            · exact ha_not h1
            · exact Finset.disjoint_left.mp hAB (hUsub haU) (hT h2)⟩)
        exact Finset.disjoint_left.mp hAB (hUsub haU) (hVsub ha_sd)
      · intro haS
        by_contra ha_not
        have ha_sd : a ∈ symmDiff U (S ∪ T) :=
          Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_left T haS, ha_not⟩)
        exact Finset.disjoint_left.mp hAB (hS haS) (hVsub ha_sd)
    · intro h; exact False.elim (h hSm)
  · have hP0 : P.coeff S = 0 := by rwa [XOp.mem_support_iff, not_not] at hSm
    rw [hP0, zero_mul]
    apply Finset.sum_eq_zero; intro U hU
    suffices h0 : Q.coeff (symmDiff U (S ∪ T)) = 0 by rw [h0, mul_zero]
    by_contra hnz
    have hVsub := hQ _ ((XOp.mem_support_iff _ _).mpr hnz)
    have hUsub := hP U hU
    have hUS : U = S := by
      ext a
      constructor
      · intro haU
        by_contra ha_not
        have ha_sd : a ∈ symmDiff U (S ∪ T) :=
          Finset.mem_symmDiff.mpr (Or.inl ⟨haU, by
            intro h; rcases Finset.mem_union.mp h with h1 | h2
            · exact ha_not h1
            · exact Finset.disjoint_left.mp hAB (hUsub haU) (hT h2)⟩)
        exact Finset.disjoint_left.mp hAB (hUsub haU) (hVsub ha_sd)
      · intro haS
        by_contra ha_not
        have ha_sd : a ∈ symmDiff U (S ∪ T) :=
          Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_left T haS, ha_not⟩)
        exact Finset.disjoint_left.mp hAB (hS haS) (hVsub ha_sd)
    exact hSm (hUS ▸ hU)

/-- Exact coefficient of a site `j` (picking `1` from both `xLeftFactor` and `xRightFactor`)
in `xSiteBackprop s j`: equals `1 / 4`. -/
private lemma coeff_xSiteBackprop_self (s j : ℤ) (hs : 0 < s) :
    (xSiteBackprop s j).coeff {j} = 1 / 4 := by
  have h1 : (xLeftFactor s j).coeff ∅ = 1 / 2 := by
    unfold xLeftFactor
    simp only [XOp.coeff_add, XOp.coeff_single]
    have hne1 : ({j - 2 * s} : Finset ℤ) ≠ ∅ := Finset.singleton_ne_empty _
    have hne2 : ({j - 4 * s, j - 2 * s} : Finset ℤ) ≠ ∅ := Finset.insert_ne_empty _ _
    have hne3 : ({j - 4 * s} : Finset ℤ) ≠ ∅ := Finset.singleton_ne_empty _
    simp [hne1, hne2, hne3]
  have h2 : (xRightFactor s j).coeff ∅ = 1 / 2 := by
    unfold xRightFactor
    simp only [XOp.coeff_add, XOp.coeff_single]
    have hne1 : ({j + 2 * s} : Finset ℤ) ≠ ∅ := Finset.singleton_ne_empty _
    have hne2 : ({j + 2 * s, j + 4 * s} : Finset ℤ) ≠ ∅ := Finset.insert_ne_empty _ _
    have hne3 : ({j + 4 * s} : Finset ℤ) ≠ ∅ := Finset.singleton_ne_empty _
    simp [hne1, hne2, hne3]
  have hA : Disjoint ({j - 4 * s, j - 2 * s} : Finset ℤ) {j} := by
    rw [Finset.disjoint_singleton_right]; simp; omega
  have hB : Disjoint ({j - 4 * s, j - 2 * s, j} : Finset ℤ) {j + 2 * s, j + 4 * s} := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2; omega
  have hLR : ∀ U ∈ (xLeftFactor s j * XOp.single {j} 1).support,
      U ⊆ {j - 4 * s, j - 2 * s, j} := by
    intro U hU
    obtain ⟨L, hL, C, hC, rfl⟩ := support_mul_mem hU
    have hCeq := Finset.mem_singleton.mp (support_single_subset _ _ hC)
    subst hCeq
    have hLsub := support_xLeftFactor s j L hL
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · have := hLsub h1; simp_all
    · simp [Finset.mem_singleton.mp h2]
  have hstep1 : (xLeftFactor s j * XOp.single {j} 1).coeff {j} = 1 / 2 := by
    have := coeff_mul_disjoint_domain (xLeftFactor s j) (XOp.single {j} 1)
      {j - 4 * s, j - 2 * s} {j} (support_xLeftFactor s j)
      (fun V hV => by rw [Finset.mem_singleton.mp (support_single_subset _ _ hV)])
      hA ∅ {j} (Finset.empty_subset _) Finset.Subset.rfl
    simpa [h1, XOp.coeff_single] using this
  have hstep2 := coeff_mul_disjoint_domain (xLeftFactor s j * XOp.single {j} 1) (xRightFactor s j)
    {j - 4 * s, j - 2 * s, j} {j + 2 * s, j + 4 * s} hLR (support_xRightFactor s j)
    hB {j} ∅ (by simp) (Finset.empty_subset _)
  rw [xSiteBackprop]
  have hres : (xLeftFactor s j * XOp.single {j} 1 * xRightFactor s j).coeff {j} = (1 / 2) * (1 / 2) := by
    simpa [hstep1, h2] using hstep2
  rw [hres]; norm_num

/-- Exact coefficient of `xLeftFactor s j` on each of its 4 subsets of `{j-4s, j-2s}`. -/
private lemma coeff_xLeftFactor_all (s j : ℤ) (hs : 0 < s) :
    (xLeftFactor s j).coeff ∅ = 1 / 2 ∧
    (xLeftFactor s j).coeff {j - 2 * s} = 1 / 2 ∧
    (xLeftFactor s j).coeff {j - 4 * s, j - 2 * s} = 1 / 2 ∧
    (xLeftFactor s j).coeff {j - 4 * s} = -(1 / 2) := by
  have hne : j - 4 * s ≠ j - 2 * s := by omega
  have h12 : ({j - 2 * s} : Finset ℤ) ≠ {j - 4 * s, j - 2 * s} := by
    intro h; have : j - 4 * s ∈ ({j - 2 * s} : Finset ℤ) := h ▸ (by simp); simp [hne] at this
  have h13 : ({j - 2 * s} : Finset ℤ) ≠ {j - 4 * s} := by simp [hne.symm]
  have h23 : ({j - 4 * s, j - 2 * s} : Finset ℤ) ≠ {j - 4 * s} := by
    intro h; have : j - 2 * s ∈ ({j - 4 * s} : Finset ℤ) := h ▸ (by simp); simp [hne.symm] at this
  have he1 : (∅ : Finset ℤ) ≠ {j - 2 * s} := (Finset.singleton_ne_empty _).symm
  have he2 : (∅ : Finset ℤ) ≠ {j - 4 * s, j - 2 * s} := (Finset.insert_ne_empty _ _).symm
  have he3 : (∅ : Finset ℤ) ≠ {j - 4 * s} := (Finset.singleton_ne_empty _).symm
  unfold xLeftFactor
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [XOp.coeff_add, XOp.coeff_single, h12, h12.symm, h13, h13.symm, h23, h23.symm,
      he1, he1.symm, he2, he2.symm, he3, he3.symm]

/-- Exact coefficient of `xRightFactor s j` on each of its 4 subsets of `{j+2s, j+4s}`. -/
private lemma coeff_xRightFactor_all (s j : ℤ) (hs : 0 < s) :
    (xRightFactor s j).coeff ∅ = 1 / 2 ∧
    (xRightFactor s j).coeff {j + 2 * s} = 1 / 2 ∧
    (xRightFactor s j).coeff {j + 2 * s, j + 4 * s} = 1 / 2 ∧
    (xRightFactor s j).coeff {j + 4 * s} = -(1 / 2) := by
  have hne : j + 2 * s ≠ j + 4 * s := by omega
  have h12 : ({j + 2 * s} : Finset ℤ) ≠ {j + 2 * s, j + 4 * s} := by
    intro h; have : j + 4 * s ∈ ({j + 2 * s} : Finset ℤ) := h ▸ (by simp); simp [hne.symm] at this
  have h13 : ({j + 2 * s} : Finset ℤ) ≠ {j + 4 * s} := by simp [hne]
  have h23 : ({j + 2 * s, j + 4 * s} : Finset ℤ) ≠ {j + 4 * s} := by
    intro h; have : j + 2 * s ∈ ({j + 4 * s} : Finset ℤ) := h ▸ (by simp); simp [hne] at this
  have he1 : (∅ : Finset ℤ) ≠ {j + 2 * s} := (Finset.singleton_ne_empty _).symm
  have he2 : (∅ : Finset ℤ) ≠ {j + 2 * s, j + 4 * s} := (Finset.insert_ne_empty _ _).symm
  have he3 : (∅ : Finset ℤ) ≠ {j + 4 * s} := (Finset.singleton_ne_empty _).symm
  unfold xRightFactor
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [XOp.coeff_add, XOp.coeff_single, h12, h12.symm, h13, h13.symm, h23, h23.symm,
      he1, he1.symm, he2, he2.symm, he3, he3.symm]

/-- Exact coefficient of any of the 16 terms in `xSiteBackprop s j`:
for ANY `L ⊆ {j-4s, j-2s}` and `R ⊆ {j+2s, j+4s}`, `(xSiteBackprop s j).coeff (L ∪ {j} ∪ R) = ±1/4 ≠ 0`. -/
private lemma coeff_xSiteBackprop_choice (s j : ℤ) (hs : 0 < s)
    (L R : Finset ℤ) (hL : L ⊆ {j - 4 * s, j - 2 * s}) (hR : R ⊆ {j + 2 * s, j + 4 * s}) :
    (xSiteBackprop s j).coeff (L ∪ {j} ∪ R) =
      (xLeftFactor s j).coeff L * (xRightFactor s j).coeff R ∧
    (xSiteBackprop s j).coeff (L ∪ {j} ∪ R) ≠ 0 := by
  have hA : Disjoint ({j - 4 * s, j - 2 * s} : Finset ℤ) {j} := by
    rw [Finset.disjoint_singleton_right]; simp; omega
  have hB : Disjoint ({j - 4 * s, j - 2 * s, j} : Finset ℤ) {j + 2 * s, j + 4 * s} := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2; omega
  have hLR : ∀ U ∈ (xLeftFactor s j * XOp.single {j} 1).support,
      U ⊆ {j - 4 * s, j - 2 * s, j} := by
    intro U hU
    obtain ⟨L', hL', C, hC, rfl⟩ := support_mul_mem hU
    have hCeq := Finset.mem_singleton.mp (support_single_subset _ _ hC)
    subst hCeq
    have hL'sub := support_xLeftFactor s j L' hL'
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · have := hL'sub h1; simp_all
    · simp [Finset.mem_singleton.mp h2]
  have hstep1 : (xLeftFactor s j * XOp.single {j} 1).coeff (L ∪ {j}) = (xLeftFactor s j).coeff L := by
    have := coeff_mul_disjoint_domain (xLeftFactor s j) (XOp.single {j} 1)
      {j - 4 * s, j - 2 * s} {j} (support_xLeftFactor s j)
      (fun V hV => by rw [Finset.mem_singleton.mp (support_single_subset _ _ hV)])
      hA L {j} hL Finset.Subset.rfl
    simpa [XOp.coeff_single] using this
  have hLj_sub : L ∪ {j} ⊆ {j - 4 * s, j - 2 * s, j} := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · have := hL h1; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    · simp [Finset.mem_singleton.mp h2]
  have hstep2 := coeff_mul_disjoint_domain (xLeftFactor s j * XOp.single {j} 1) (xRightFactor s j)
    {j - 4 * s, j - 2 * s, j} {j + 2 * s, j + 4 * s} hLR (support_xRightFactor s j)
    hB (L ∪ {j}) R hLj_sub hR
  rw [hstep1] at hstep2
  have hLnz : (xLeftFactor s j).coeff L ≠ 0 := by
    have h4 := coeff_xLeftFactor_all s j hs
    have hcases : L = ∅ ∨ L = {j - 2 * s} ∨ L = {j - 4 * s, j - 2 * s} ∨ L = {j - 4 * s} := by
      by_cases h1 : j - 4 * s ∈ L <;> by_cases h2 : j - 2 * s ∈ L
      · exact Or.inr (Or.inr (Or.inl (by
          ext a; constructor
          · exact fun ha => hL ha
          · intro ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption)))
      · exact Or.inr (Or.inr (Or.inr (by
          ext a; constructor
          · intro ha; have h := hL ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl; rfl; exact False.elim (h2 ha)
          · intro ha; rw [Finset.mem_singleton.mp ha]; exact h1)))
      · exact Or.inr (Or.inl (by
          ext a; constructor
          · intro ha; have h := hL ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl; exact False.elim (h1 ha); rfl
          · intro ha; rw [Finset.mem_singleton.mp ha]; exact h2))
      · exact Or.inl (by
          ext a; constructor
          · intro ha; have h := hL ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl; exact False.elim (h1 ha); exact False.elim (h2 ha)
          · intro ha; simp at ha)
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
  have hRnz : (xRightFactor s j).coeff R ≠ 0 := by
    have h4 := coeff_xRightFactor_all s j hs
    have hcases : R = ∅ ∨ R = {j + 2 * s} ∨ R = {j + 2 * s, j + 4 * s} ∨ R = {j + 4 * s} := by
      by_cases h1 : j + 2 * s ∈ R <;> by_cases h2 : j + 4 * s ∈ R
      · exact Or.inr (Or.inr (Or.inl (by
          ext a; constructor
          · exact fun ha => hR ha
          · intro ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption)))
      · exact Or.inr (Or.inl (by
          ext a; constructor
          · intro ha; have h := hR ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl; rfl; exact False.elim (h2 ha)
          · intro ha; rw [Finset.mem_singleton.mp ha]; exact h1))
      · exact Or.inr (Or.inr (Or.inr (by
          ext a; constructor
          · intro ha; have h := hR ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl; exact False.elim (h1 ha); rfl
          · intro ha; rw [Finset.mem_singleton.mp ha]; exact h2)))
      · exact Or.inl (by
          ext a; constructor
          · intro ha; have h := hR ha; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl; exact False.elim (h1 ha); exact False.elim (h2 ha)
          · intro ha; simp at ha)
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
  exact ⟨hstep2, by change (xLeftFactor s j * XOp.single {j} 1 * xRightFactor s j).coeff _ ≠ 0
                    rw [hstep2]; exact mul_ne_zero hLnz hRnz⟩

/-- **Separated-Site Product Non-Cancellation Lemma** for `backpropXString`:
if every pair of distinct sites `a ≠ b` in `S` satisfies `|a - b| ≥ 9s` (so their 5-site
neighborhoods `[a-4s, a+4s]` are pairwise disjoint), then ANY independent choice of
`L(j) ⊆ {j-4s, j-2s}` and `R(j) ⊆ {j+2s, j+4s}` across `j ∈ S` yields a nonzero coefficient! -/
private lemma coeff_backpropXString_separated (s : ℤ) (hs : 0 < s) (S : Finset ℤ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 9 * s ≤ |a - b|)
    (L R : ℤ → Finset ℤ)
    (hL : ∀ j ∈ S, L j ⊆ {j - 4 * s, j - 2 * s})
    (hR : ∀ j ∈ S, R j ⊆ {j + 2 * s, j + 4 * s}) :
    let T := S.biUnion (fun j => L j ∪ {j} ∪ R j)
    (backpropXString s S).coeff T ≠ 0 ∧
    (∀ U ∈ (backpropXString s S).support, U ⊆ S.biUnion (fun j => {j - 4 * s, j - 2 * s, j, j + 2 * s, j + 4 * s})) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [backpropXString, XOp.coeff_one]
    · intro U hU
      have h1 : backpropXString s ∅ = 1 := by simp [backpropXString]
      rw [h1] at hU
      rw [Finset.mem_singleton.mp (support_single_subset ∅ 1 hU)]; exact Finset.empty_subset _
  | insert j S hjS ih =>
    have hsepS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 9 * s ≤ |a - b| :=
      fun a ha b hb => hsep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hLS : ∀ k ∈ S, L k ⊆ {k - 4 * s, k - 2 * s} := fun k hk => hL k (Finset.mem_insert_of_mem hk)
    have hRS : ∀ k ∈ S, R k ⊆ {k + 2 * s, k + 4 * s} := fun k hk => hR k (Finset.mem_insert_of_mem hk)
    obtain ⟨ih_nz, ih_sub⟩ := ih hsepS hLS hRS
    let domJ : Finset ℤ := {j - 4 * s, j - 2 * s, j, j + 2 * s, j + 4 * s}
    let domS : Finset ℤ := S.biUnion (fun k => {k - 4 * s, k - 2 * s, k, k + 2 * s, k + 4 * s})
    have hdisj_dom : Disjoint domJ domS := by
      rw [Finset.disjoint_left]
      intro a haJ haS
      obtain ⟨k, hkS, haK⟩ := Finset.mem_biUnion.mp haS
      have hne : j ≠ k := fun h => hjS (h ▸ hkS)
      have hgap := hsep j (Finset.mem_insert_self j S) k (Finset.mem_insert_of_mem hkS) hne
      have ha1 : |a - j| ≤ 4 * s := by
        simp only [domJ, Finset.mem_insert, Finset.mem_singleton] at haJ
        rcases haJ with rfl | rfl | rfl | rfl | rfl
        · rw [show j - 4 * s - j = -(4 * s) by ring, abs_neg, abs_of_pos (by omega)]
        · rw [show j - 2 * s - j = -(2 * s) by ring, abs_neg, abs_of_pos (by omega)]; omega
        · simp; omega
        · rw [show j + 2 * s - j = 2 * s by ring, abs_of_pos (by omega)]; omega
        · rw [show j + 4 * s - j = 4 * s by ring, abs_of_pos (by omega)]
      have ha2 : |a - k| ≤ 4 * s := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at haK
        rcases haK with rfl | rfl | rfl | rfl | rfl
        · rw [show k - 4 * s - k = -(4 * s) by ring, abs_neg, abs_of_pos (by omega)]
        · rw [show k - 2 * s - k = -(2 * s) by ring, abs_neg, abs_of_pos (by omega)]; omega
        · simp; omega
        · rw [show k + 2 * s - k = 2 * s by ring, abs_of_pos (by omega)]; omega
        · rw [show k + 4 * s - k = 4 * s by ring, abs_of_pos (by omega)]
      have htri : |j - k| ≤ |a - j| + |a - k| := by
        have := abs_sub_le j a k
        rw [abs_sub_comm j a] at this; exact this
      omega
    have hdomJ_supp : ∀ U ∈ (xSiteBackprop s j).support, U ⊆ domJ := by
      intro U hU
      unfold xSiteBackprop at hU
      obtain ⟨V, hV, W, hW, rfl⟩ := support_mul_mem hU
      obtain ⟨L', hL', C, hC, rfl⟩ := support_mul_mem hV
      have hCeq := Finset.mem_singleton.mp (support_single_subset _ _ hC)
      subst hCeq
      have hL'sub := support_xLeftFactor s j L' hL'
      have hWsub := support_xRightFactor s j W hW
      intro a ha
      have : a ∈ L' ∨ a = j ∨ a ∈ W := by
        rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
        · rcases Finset.mem_symmDiff.mp h1 with ⟨hL1, _⟩ | ⟨hC1, _⟩
          · exact Or.inl hL1
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp hC1))
        · exact Or.inr (Or.inr h2)
      rcases this with h1 | rfl | h3
      · have := hL'sub h1; simp only [domJ, Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      · simp [domJ]
      · have := hWsub h3; simp only [domJ, Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    have hLj_sub : L j ∪ {j} ∪ R j ⊆ domJ := by
      intro a ha
      rcases Finset.mem_union.mp ha with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have := hL j (Finset.mem_insert_self j S) h1
          simp only [domJ, Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · simp [domJ, Finset.mem_singleton.mp h2]
      · have := hR j (Finset.mem_insert_self j S) h3
        simp only [domJ, Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    have hS_sub : S.biUnion (fun k => L k ∪ {k} ∪ R k) ⊆ domS := by
      intro a ha
      obtain ⟨k, hkS, hak⟩ := Finset.mem_biUnion.mp ha
      refine Finset.mem_biUnion.mpr ⟨k, hkS, ?_⟩
      rcases Finset.mem_union.mp hak with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have := hLS k hkS h1; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · simp [Finset.mem_singleton.mp h2]
      · have := hRS k hkS h3; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    rw [backpropXString, Finset.prod_insert hjS, Finset.biUnion_insert]
    constructor
    · change (xSiteBackprop s j * backpropXString s S).coeff
        ((L j ∪ {j} ∪ R j) ∪ S.biUnion (fun k => L k ∪ {k} ∪ R k)) ≠ 0
      rw [coeff_mul_disjoint_domain _ _ domJ domS hdomJ_supp ih_sub hdisj_dom _ _ hLj_sub hS_sub]
      exact mul_ne_zero (coeff_xSiteBackprop_choice s j hs (L j) (R j)
        (hL j (Finset.mem_insert_self j S)) (hR j (Finset.mem_insert_self j S))).2 ih_nz
    · intro U hU
      obtain ⟨A, hA, B, hB, rfl⟩ := support_mul_mem hU
      rw [Finset.biUnion_insert]
      intro a ha
      rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_union_left _ (hdomJ_supp A hA h1)
      · exact Finset.mem_union_right _ (ih_sub B hB h2)

/-- Base case `f = d - 2` of the Appendix I induction:
for every odd `d = 2k + 5`, `H^{(d-2)} = {-3^{d-2}, 0, +3^{d-2}}` appears in `O_{d-2}`
with exact coefficient `1/32 ≠ 0`! -/
private lemma appendixI_base (k : ℕ) :
    let d := 2 * k + 5
    (backpropAtLayer d (d - 2)).coeff (hSet d (d - 2)) = 1 / 32 := by
  dsimp only
  set d := 2 * k + 5
  have hd_odd : d % 2 = 1 := by omega
  have hd1_even : (d - 1) % 2 = 0 := by omega
  have hstep1 : backpropAtLayer d (d - 1) = backpropLayer d (XOp.single {0} 1) := by
    have h := backpropAtLayer_step d (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, backpropAtLayer_top] at h
    exact h
  have hstep2 : backpropAtLayer d (d - 2) = backpropLayer (d - 1) (backpropAtLayer d (d - 1)) := by
    have h := backpropAtLayer_step d (d - 2) (by omega)
    rw [show d - 2 + 1 = d - 1 by omega] at h
    exact h
  -- Step 1: at layer d - 1, S₁ = {-2·3^{d-1}, 0, +2·3^{d-1}} has coeff 1/4!
  let s_d := layerStep d
  let s_d1 := layerStep (d - 1)
  have hsd_pos : 0 < s_d := layerStep_pos d
  have hsd1_pos : 0 < s_d1 := layerStep_pos (d - 1)
  have hsd_eq : s_d = 3 * s_d1 := by
    dsimp [s_d, s_d1, layerStep]
    conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega, pow_succ']
  let S₁ : Finset ℤ := {-2 * s_d, 0, 2 * s_d}
  have hP_d1 : backpropAtLayer d (d - 1) = xSiteBackprop s_d 0 := by
    rw [hstep1, backpropLayer]
    have hsupp : (XOp.single {0} 1).support = {{0}} := by
      ext U; rw [XOp.mem_support_iff, XOp.coeff_single]
      by_cases h : ({0} : Finset ℤ) = U
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hsupp, Finset.sum_singleton, XOp.coeff_single]
    simp [hd_odd, backpropXString, s_d]
  have hS₁_coeff : (backpropAtLayer d (d - 1)).coeff S₁ = 1 / 4 := by
    rw [hP_d1]
    have hS₁_eq : S₁ = {0 - 2 * s_d} ∪ {0} ∪ {0 + 2 * s_d} := by
      ext a; simp [S₁]
    rw [hS₁_eq]
    have hch := (coeff_xSiteBackprop_choice s_d 0 hsd_pos {0 - 2 * s_d} {0 + 2 * s_d}
      (by simp) (by simp)).1
    rw [hch, (coeff_xLeftFactor_all s_d 0 hsd_pos).2.1,
      (coeff_xRightFactor_all s_d 0 hsd_pos).2.1]
    norm_num
  -- Step 2: from layer d - 1 to d - 2 (even QEC_{d-1}^Z, s = s_d1, ε = 7 s_d1):
  -- S₁ = {-6 s_d1, 0, +6 s_d1} maps to {-s_d1, 0, +s_d1} = hSet d (d - 2) with coeff 1/8!
  have hH_eq : hSet d (d - 2) = {-s_d1, 0, s_d1} := by
    have hlw0 : leftWing d (d - 2) = ∅ := by
      unfold leftWing
      have hodd_d2 : (d - 2) % 2 = 1 := by omega
      simp [hodd_d2]
    have hrw0 : rightWing d (d - 2) = ∅ := by
      unfold rightWing; rw [hlw0]; simp
    have hl : lLayer d (d - 2) = 1 := by
      simpa [d, show 2 * k + 5 - 2 = 2 * k + 3 by omega] using lLayer_base k
    unfold hSet
    rw [hlw0, hrw0, hl, Finset.empty_union, Finset.union_empty]
    unfold midSet
    have hpow : (3 : ℤ) ^ (d - 2) = s_d1 := by
      dsimp [s_d1, layerStep]; congr 1
    rw [hpow]
    ext a
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, ⟨hlo, hhi⟩, rfl⟩
      have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨-1, by omega, by ring⟩
      · exact ⟨0, by omega, by ring⟩
      · exact ⟨1, by omega, by ring⟩
  have hS₁_on : OnSublattice ((3 : ℤ) ^ (d - 1)) S₁ := by
    intro a ha
    have h3eq : (3 : ℤ) ^ (d - 1) = s_d := rfl
    rw [h3eq]
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨-2, by ring⟩
    · exact ⟨0, by ring⟩
    · exact ⟨2, by ring⟩
  let c : ℤ → Finset ℤ := fun j =>
    if j = -2 * s_d then {j + 7 * s_d1}
    else if j = 0 then {j}
    else {j - 7 * s_d1}
  have hc_m : c (-2 * s_d) = {s_d1} := by
    simp only [c, ↓reduceIte]; congr 1; rw [hsd_eq]; ring
  have hc_0 : c 0 = {0} := by
    have hne : (0 : ℤ) ≠ -2 * s_d := by omega
    simp only [c, hne, ↓reduceIte]
  have hc_p : c (2 * s_d) = {-s_d1} := by
    have hne1 : (2 * s_d : ℤ) ≠ -2 * s_d := by omega
    have hne2 : (2 * s_d : ℤ) ≠ 0 := by omega
    simp only [c, hne1, hne2, ↓reduceIte]; congr 1; rw [hsd_eq]; ring
  have hc_valid : ∀ j ∈ S₁, c j = {j - 7 * s_d1} ∨ c j = {j} ∨
      c j = {j + 7 * s_d1} ∨ c j = zBlock s_d1 j := by
    intro j hj
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simp only [c, ↓reduceIte])))
    · exact Or.inr (Or.inl hc_0)
    · exact Or.inl (by
        have hne1 : (2 * s_d : ℤ) ≠ -2 * s_d := by omega
        have hne2 : (2 * s_d : ℤ) ≠ 0 := by omega
        simp only [c, hne1, hne2, ↓reduceIte])
  have hbi : S₁.biUnion c = hSet d (d - 2) := by
    rw [hH_eq]
    ext a
    simp only [S₁, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl | rfl | rfl, ha⟩
      · rw [hc_m, Finset.mem_singleton] at ha; simp [ha]
      · rw [hc_0, Finset.mem_singleton] at ha; simp [ha]
      · rw [hc_p, Finset.mem_singleton] at ha; simp [ha]
    · rintro (rfl | rfl | rfl)
      · exact ⟨2 * s_d, Or.inr (Or.inr rfl), by rw [hc_p]; simp⟩
      · exact ⟨0, Or.inr (Or.inl rfl), by rw [hc_0]; simp⟩
      · exact ⟨-2 * s_d, Or.inl rfl, by rw [hc_m]; simp⟩
  have hS₁_on3 : OnSublattice (3 * s_d1) S₁ := by
    rwa [← hsd_eq]
  obtain ⟨hZ_eq, hZ_ne⟩ := coeff_backpropZString_choice s_d1 hsd1_pos S₁ hS₁_on3 c hc_valid
  rw [hbi] at hZ_eq hZ_ne
  have hnonc := (backpropLayer_noncancellation (d - 1) (by omega) (backpropAtLayer d (d - 1))
    (backpropAtLayer_onSublattice d (d - 1) (by omega))).2 S₁ hS₁_on
  simp only [hd1_even, zero_ne_one, ↓reduceIte] at hnonc
  rw [hstep2, hnonc (hSet d (d - 2)) ((XOp.mem_support_iff _ _).mpr hZ_ne), hS₁_coeff, hZ_eq]
  have hne1 : (-2 * s_d : ℤ) ∉ ({0, 2 * s_d} : Finset ℤ) := by simp; omega
  have hne2 : (0 : ℤ) ∉ ({2 * s_d} : Finset ℤ) := by simp; omega
  have hcz : ∀ j : ℤ, (zSiteBackprop s_d1 j).coeff {j - 7 * s_d1} = 1 / 2 ∧
      (zSiteBackprop s_d1 j).coeff {j} = 1 / 2 ∧
      (zSiteBackprop s_d1 j).coeff {j + 7 * s_d1} = 1 / 2 := by
    intro j
    have h12 : j - 7 * s_d1 ≠ j := by omega
    have h13 : j - 7 * s_d1 ≠ j + 7 * s_d1 := by omega
    have h23 : j ≠ j + 7 * s_d1 := by omega
    have ha : ({j - 7 * s_d1} : Finset ℤ) ≠ {j} := by simp [h12]
    have hb : ({j - 7 * s_d1} : Finset ℤ) ≠ {j + 7 * s_d1} := by simp [h13]
    have hc' : ({j} : Finset ℤ) ≠ {j + 7 * s_d1} := by simp [h23]
    have hd1 : ({j - 7 * s_d1} : Finset ℤ) ≠ zBlock s_d1 j := by
      intro h; have : j ∈ ({j - 7 * s_d1} : Finset ℤ) := h ▸ (by simp [zBlock]); simp [h12.symm] at this
    have hd2 : ({j} : Finset ℤ) ≠ zBlock s_d1 j := by
      intro h; have : j - 7 * s_d1 ∈ ({j} : Finset ℤ) := h ▸ (by simp [zBlock]); simp [h12] at this
    have hd3 : ({j + 7 * s_d1} : Finset ℤ) ≠ zBlock s_d1 j := by
      intro h; have : j ∈ ({j + 7 * s_d1} : Finset ℤ) := h ▸ (by simp [zBlock]); simp [h23] at this
    unfold zSiteBackprop
    have hz_eq : ({j - 7 * s_d1, j, j + 7 * s_d1} : Finset ℤ) = zBlock s_d1 j := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [XOp.coeff_add, XOp.coeff_add, XOp.coeff_add,
        XOp.coeff_single, XOp.coeff_single, XOp.coeff_single, XOp.coeff_single, hz_eq]
      simp only [ha.symm, hb.symm, hd1.symm, ↓reduceIte]
      norm_num
    · rw [XOp.coeff_add, XOp.coeff_add, XOp.coeff_add,
        XOp.coeff_single, XOp.coeff_single, XOp.coeff_single, XOp.coeff_single, hz_eq]
      simp only [ha, hc'.symm, hd2.symm, ↓reduceIte]
      norm_num
    · rw [XOp.coeff_add, XOp.coeff_add, XOp.coeff_add,
        XOp.coeff_single, XOp.coeff_single, XOp.coeff_single, XOp.coeff_single, hz_eq]
      simp only [hb, hc', hd3.symm, ↓reduceIte]
      norm_num
  simp only [S₁, Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton]
  have hc1 : c (-2 * s_d) = {-2 * s_d + 7 * s_d1} := by simp only [c, ↓reduceIte]
  have hc2 : c 0 = {0} := hc_0
  have hc3 : c (2 * s_d) = {2 * s_d - 7 * s_d1} := by
    have hne_a : (2 * s_d : ℤ) ≠ -2 * s_d := by omega
    have hne_b : (2 * s_d : ℤ) ≠ 0 := by omega
    simp only [c, hne_a, hne_b, ↓reduceIte]
  rw [hc1, hc2, hc3, (hcz (-2 * s_d)).2.2, (hcz 0).2.1, (hcz (2 * s_d)).1]
  norm_num

private lemma odd_transition_outer (s : ℤ) (hs : 0 < s) (l : ℕ) :
    let j_out : ℤ := -((l : ℤ) * (3 * s))
    let G_out := gStringSet (3 * s) j_out (l + 1)
    let G_out' := gStringSet s (j_out - 2 * s) (3 * l + 3)
    (backpropXString s G_out).coeff G_out' ≠ 0 ∧
    ∀ U ∈ (backpropXString s G_out).support,
      U ⊆ ((Finset.Icc (-(3 * (l : ℤ) + 4)) (3 * (l : ℤ) + 4)).filter
        (fun m => (m + (l : ℤ)) % 2 = 0)).image (fun m => m * s) := by
  dsimp only
  let j_out : ℤ := -((l : ℤ) * (3 * s))
  let k_out : ℤ := (l : ℤ) * (3 * s)
  let G_mid := gStringSet s j_out (3 * l + 1)
  have htel := backpropXString_gStringSet s j_out hs (l + 1) (by omega)
  have hkeq : j_out + ((l + 1 - 1 : ℕ) : ℤ) * (6 * s) = k_out := by
    simp only [Nat.add_sub_cancel]; dsimp [j_out, k_out]; ring
  have hlen_eq : 3 * (l + 1) - 2 = 3 * l + 1 := by omega
  rw [hkeq, hlen_eq] at htel
  have hdisj1 : Disjoint ({j_out - 4 * s, j_out - 2 * s} : Finset ℤ) G_mid := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with h | h <;> nlinarith
  have hdisj2 : Disjoint (({j_out - 4 * s, j_out - 2 * s} : Finset ℤ) ∪ G_mid)
      {k_out + 2 * s, k_out + 4 * s} := by
    rw [Finset.disjoint_right]; intro a ha2 ha1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
    rcases Finset.mem_union.mp ha1 with hL | hM
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      dsimp [j_out, k_out] at hL ha2; rcases ha2 with rfl | rfl <;> rcases hL with h | h <;> nlinarith
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
      rw [Finset.mem_range] at hr
      have hr' : (r : ℤ) ≤ 3 * (l : ℤ) := by omega
      dsimp [j_out, k_out] at ha2; rcases ha2 with h | h <;> nlinarith
  have hGout'_eq : gStringSet s (j_out - 2 * s) (3 * l + 3) = ({j_out - 2 * s} ∪ G_mid) ∪ {k_out + 2 * s} := by
    ext a
    simp only [G_mid, gStringSet, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      by_cases hr0 : r = 0
      · subst hr0; exact Or.inl (Or.inl (by ring))
      · by_cases hrl : r = 3 * l + 2
        · subst hrl; exact Or.inr (by dsimp [j_out, k_out]; ring)
        · exact Or.inl (Or.inr ⟨r - 1, by omega, by
            have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            rw [this]; ring⟩)
    · rintro ((rfl | ⟨r, hr, rfl⟩) | rfl)
      · exact ⟨0, by omega, by ring⟩
      · exact ⟨r + 1, by omega, by push_cast; ring⟩
      · exact ⟨3 * l + 2, by omega, by dsimp [j_out, k_out]; ring⟩
  have hsupp_mid : ∀ U ∈ (xLeftFactor s j_out * XOp.single G_mid 1).support,
      U ⊆ ({j_out - 4 * s, j_out - 2 * s} : Finset ℤ) ∪ G_mid := by
    intro U hU
    obtain ⟨L', hL', C, hC, rfl⟩ := support_mul_mem hU
    rw [Finset.mem_singleton.mp (support_single_subset _ _ hC)]
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_union_left _ (support_xLeftFactor s j_out L' hL' h1)
    · exact Finset.mem_union_right _ h2
  have hc1 : (xLeftFactor s j_out * XOp.single G_mid 1).coeff ({j_out - 2 * s} ∪ G_mid) = 1 / 2 := by
    have h := coeff_mul_disjoint_domain (xLeftFactor s j_out) (XOp.single G_mid 1)
      {j_out - 4 * s, j_out - 2 * s} G_mid (support_xLeftFactor s j_out)
      (fun V hV => by rw [Finset.mem_singleton.mp (support_single_subset _ _ hV)])
      hdisj1 {j_out - 2 * s} G_mid (by simp) Finset.Subset.rfl
    simpa [(coeff_xLeftFactor_all s j_out hs).2.1, XOp.coeff_single] using h
  have hc2 : (backpropXString s (gStringSet (3 * s) j_out (l + 1))).coeff
      (gStringSet s (j_out - 2 * s) (3 * l + 3)) = 1 / 4 := by
    rw [htel, hGout'_eq]
    have h := coeff_mul_disjoint_domain (xLeftFactor s j_out * XOp.single G_mid 1) (xRightFactor s k_out)
      ({j_out - 4 * s, j_out - 2 * s} ∪ G_mid) {k_out + 2 * s, k_out + 4 * s}
      hsupp_mid (support_xRightFactor s k_out) hdisj2 ({j_out - 2 * s} ∪ G_mid) {k_out + 2 * s}
      (Finset.union_subset_union_left (by simp)) (by simp)
    rw [h, hc1, (coeff_xRightFactor_all s k_out hs).2.1]; norm_num
  refine ⟨by rw [hc2]; norm_num, ?_⟩
  intro U hU
  rw [htel] at hU
  obtain ⟨V, hV, R', hR', rfl⟩ := support_mul_mem hU
  intro a ha
  have ha_all : a ∈ ({j_out - 4 * s, j_out - 2 * s} : Finset ℤ) ∪ G_mid ∨
      a ∈ ({k_out + 2 * s, k_out + 4 * s} : Finset ℤ) := by
    rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (hsupp_mid V hV h1)
    · exact Or.inr (support_xRightFactor s k_out R' hR' h2)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  rcases ha_all with h1 | h2
  · rcases Finset.mem_union.mp h1 with hL | hM
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact ⟨-(3 * (l : ℤ) + 4), ⟨by omega, by omega⟩, by dsimp [j_out]; ring⟩
      · exact ⟨-(3 * (l : ℤ) + 2), ⟨by omega, by omega⟩, by dsimp [j_out]; ring⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
      rw [Finset.mem_range] at hr
      exact ⟨-(3 * (l : ℤ)) + 2 * (r : ℤ), ⟨by omega, by omega⟩, by dsimp [j_out]; ring⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl
    · exact ⟨3 * (l : ℤ) + 2, ⟨by omega, by omega⟩, by dsimp [k_out]; ring⟩
    · exact ⟨3 * (l : ℤ) + 4, ⟨by omega, by omega⟩, by dsimp [k_out]; ring⟩

private lemma odd_transition_inner (s : ℤ) (hs : 0 < s) (l : ℕ) (hl1 : 1 ≤ l) :
    let j_in : ℤ := -(((l - 1 : ℕ) : ℤ) * (3 * s))
    let G_in := gStringSet (3 * s) j_in l
    let G_in' := gStringSet s (j_in - 4 * s) (3 * l + 2)
    (backpropXString s G_in).coeff G_in' ≠ 0 ∧
    ∀ U ∈ (backpropXString s G_in).support,
      U ⊆ ((Finset.Icc (-(3 * (l : ℤ) + 4)) (3 * (l : ℤ) + 4)).filter
        (fun m => (m + (l : ℤ)) % 2 ≠ 0)).image (fun m => m * s) := by
  dsimp only
  let j_in : ℤ := -(((l - 1 : ℕ) : ℤ) * (3 * s))
  let k_in : ℤ := ((l - 1 : ℕ) : ℤ) * (3 * s)
  have hlZ : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
  have htel := backpropXString_gStringSet s j_in hs l hl1
  have hkeq : j_in + ((l - 1 : ℕ) : ℤ) * (6 * s) = k_in := by dsimp [j_in, k_in]; ring
  rw [hkeq] at htel
  let G_mid := gStringSet s j_in (3 * l - 2)
  have hdisj1 : Disjoint ({j_in - 4 * s, j_in - 2 * s} : Finset ℤ) G_mid := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with h | h <;> nlinarith
  have hdisj2 : Disjoint (({j_in - 4 * s, j_in - 2 * s} : Finset ℤ) ∪ G_mid)
      {k_in + 2 * s, k_in + 4 * s} := by
    rw [Finset.disjoint_right]; intro a ha2 ha1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
    rcases Finset.mem_union.mp ha1 with hL | hM
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      dsimp [j_in, k_in] at hL ha2; rcases ha2 with rfl | rfl <;> rcases hL with h | h <;> nlinarith
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
      rw [Finset.mem_range] at hr
      have hr' : (r : ℤ) ≤ 3 * (l : ℤ) - 3 := by omega
      dsimp [j_in, k_in] at ha2; rw [hlZ] at ha2; rcases ha2 with h | h <;> nlinarith
  have hGin'_eq : gStringSet s (j_in - 4 * s) (3 * l + 2) =
      ({j_in - 4 * s, j_in - 2 * s} ∪ G_mid) ∪ {k_in + 2 * s, k_in + 4 * s} := by
    ext a
    simp only [G_mid, gStringSet, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      by_cases hr0 : r = 0
      · subst hr0; exact Or.inl (Or.inl (Or.inl (by ring)))
      · by_cases hr1 : r = 1
        · subst hr1; exact Or.inl (Or.inl (Or.inr (by ring)))
        · by_cases hr2 : r = 3 * l
          · subst hr2; exact Or.inr (Or.inl (by dsimp [j_in, k_in]; rw [hlZ]; ring))
          · by_cases hr3 : r = 3 * l + 1
            · subst hr3; exact Or.inr (Or.inr (by dsimp [j_in, k_in]; rw [hlZ]; ring))
            · exact Or.inl (Or.inr ⟨r - 2, by omega, by
                have : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
                rw [this]; ring⟩)
    · rintro (((rfl | rfl) | ⟨r, hr, rfl⟩) | (rfl | rfl))
      · exact ⟨0, by omega, by ring⟩
      · exact ⟨1, by omega, by ring⟩
      · exact ⟨r + 2, by omega, by push_cast; ring⟩
      · exact ⟨3 * l, by omega, by dsimp [j_in, k_in]; rw [hlZ]; ring⟩
      · exact ⟨3 * l + 1, by omega, by dsimp [j_in, k_in]; rw [hlZ]; ring⟩
  have hsupp_mid : ∀ U ∈ (xLeftFactor s j_in * XOp.single G_mid 1).support,
      U ⊆ ({j_in - 4 * s, j_in - 2 * s} : Finset ℤ) ∪ G_mid := by
    intro U hU
    obtain ⟨L', hL', C, hC, rfl⟩ := support_mul_mem hU
    rw [Finset.mem_singleton.mp (support_single_subset _ _ hC)]
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_union_left _ (support_xLeftFactor s j_in L' hL' h1)
    · exact Finset.mem_union_right _ h2
  have hc1 : (xLeftFactor s j_in * XOp.single G_mid 1).coeff
      ({j_in - 4 * s, j_in - 2 * s} ∪ G_mid) = 1 / 2 := by
    have h := coeff_mul_disjoint_domain (xLeftFactor s j_in) (XOp.single G_mid 1)
      {j_in - 4 * s, j_in - 2 * s} G_mid (support_xLeftFactor s j_in)
      (fun V hV => by rw [Finset.mem_singleton.mp (support_single_subset _ _ hV)])
      hdisj1 {j_in - 4 * s, j_in - 2 * s} G_mid Finset.Subset.rfl Finset.Subset.rfl
    simpa [(coeff_xLeftFactor_all s j_in hs).2.2.1, XOp.coeff_single] using h
  have hc2 : (backpropXString s (gStringSet (3 * s) j_in l)).coeff
      (gStringSet s (j_in - 4 * s) (3 * l + 2)) = 1 / 4 := by
    rw [htel, hGin'_eq]
    have h := coeff_mul_disjoint_domain (xLeftFactor s j_in * XOp.single G_mid 1) (xRightFactor s k_in)
      ({j_in - 4 * s, j_in - 2 * s} ∪ G_mid) {k_in + 2 * s, k_in + 4 * s}
      hsupp_mid (support_xRightFactor s k_in) hdisj2
      ({j_in - 4 * s, j_in - 2 * s} ∪ G_mid) {k_in + 2 * s, k_in + 4 * s}
      Finset.Subset.rfl Finset.Subset.rfl
    rw [h, hc1, (coeff_xRightFactor_all s k_in hs).2.2.1]; norm_num
  refine ⟨by rw [hc2]; norm_num, ?_⟩
  intro U hU
  rw [htel] at hU
  obtain ⟨V, hV, R', hR', rfl⟩ := support_mul_mem hU
  intro a ha
  have ha_all : a ∈ ({j_in - 4 * s, j_in - 2 * s} : Finset ℤ) ∪ G_mid ∨
      a ∈ ({k_in + 2 * s, k_in + 4 * s} : Finset ℤ) := by
    rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (hsupp_mid V hV h1)
    · exact Or.inr (support_xRightFactor s k_in R' hR' h2)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  rcases ha_all with h1 | h2
  · rcases Finset.mem_union.mp h1 with hL | hM
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact ⟨-(3 * (l : ℤ) + 1), ⟨by omega, by omega⟩, by dsimp [j_in]; rw [hlZ]; ring⟩
      · exact ⟨-(3 * (l : ℤ) - 1), ⟨by omega, by omega⟩, by dsimp [j_in]; rw [hlZ]; ring⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
      rw [Finset.mem_range] at hr
      exact ⟨-(3 * (l : ℤ) - 3) + 2 * (r : ℤ), ⟨by omega, by omega⟩,
        by dsimp [j_in]; rw [hlZ]; ring⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl
    · exact ⟨3 * (l : ℤ) - 1, ⟨by omega, by omega⟩, by dsimp [k_in]; rw [hlZ]; ring⟩
    · exact ⟨3 * (l : ℤ) + 1, ⟨by omega, by omega⟩, by dsimp [k_in]; rw [hlZ]; ring⟩

private lemma odd_transition_mid (f l : ℕ) (hf1 : 1 ≤ f) (hl1 : 1 ≤ l) :
    let s := layerStep f
    let domM := (Finset.Icc (-(3 * (l : ℤ) + 4)) (3 * (l : ℤ) + 4)).image (fun m => m * s)
    (backpropXString s (midSet f l)).coeff (midSet (f - 1) (3 * l + 2)) ≠ 0 ∧
    ∀ U ∈ (backpropXString s (midSet f l)).support, U ⊆ domM := by
  dsimp only
  let s := layerStep f
  have hs : 0 < s := layerStep_pos f
  have h3s : (3 : ℤ) ^ f = 3 * s := by
    dsimp [s, layerStep]; conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
  have hsf1 : (3 : ℤ) ^ (f - 1) = s := rfl
  let j_out : ℤ := -((l : ℤ) * (3 * s))
  let j_in : ℤ := -(((l - 1 : ℕ) : ℤ) * (3 * s))
  let G_out := gStringSet (3 * s) j_out (l + 1)
  let G_in := gStringSet (3 * s) j_in l
  have hmid_eq : midSet f l = G_out ∪ G_in := by
    ext a
    simp only [midSet, Finset.mem_image, Finset.mem_Icc, Finset.mem_union,
      G_out, G_in, gStringSet, Finset.mem_range, h3s]
    constructor
    · rintro ⟨m, ⟨hlo, hhi⟩, rfl⟩
      by_cases hpar : (m + (l : ℤ)) % 2 = 0
      · left
        refine ⟨((m + (l : ℤ)) / 2).toNat, by omega, ?_⟩
        have hnat : ((((m + (l : ℤ)) / 2).toNat : ℕ) : ℤ) = (m + (l : ℤ)) / 2 := by omega
        have hdiv : 2 * ((m + (l : ℤ)) / 2) = m + (l : ℤ) := by omega
        rw [hnat]; dsimp [j_out]; nlinarith
      · right
        refine ⟨((m + (l : ℤ) - 1) / 2).toNat, by omega, ?_⟩
        have hnat : ((((m + (l : ℤ) - 1) / 2).toNat : ℕ) : ℤ) = (m + (l : ℤ) - 1) / 2 := by omega
        have hdiv : 2 * ((m + (l : ℤ) - 1) / 2) = m + (l : ℤ) - 1 := by omega
        have hlZ : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
        rw [hnat]; dsimp [j_in]; rw [hlZ]; nlinarith
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨-(l : ℤ) + 2 * (r : ℤ), by omega, by dsimp [j_out]; ring⟩
      · have hlZ : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
        exact ⟨-(l : ℤ) + 1 + 2 * (r : ℤ), by omega, by dsimp [j_in]; rw [hlZ]; ring⟩
  let G_out' := gStringSet s (j_out - 2 * s) (3 * l + 3)
  let G_in' := gStringSet s (j_in - 4 * s) (3 * l + 2)
  have hmid_next : midSet (f - 1) (3 * l + 2) = G_out' ∪ G_in' := by
    ext a
    simp only [midSet, Finset.mem_image, Finset.mem_Icc, Finset.mem_union,
      G_out', G_in', gStringSet, Finset.mem_range, hsf1]
    constructor
    · rintro ⟨m, ⟨hlo, hhi⟩, rfl⟩
      by_cases hpar : (m + (3 * (l : ℤ) + 2)) % 2 = 0
      · left
        refine ⟨((m + (3 * (l : ℤ) + 2)) / 2).toNat, by omega, ?_⟩
        have hnat : ((((m + (3 * (l : ℤ) + 2)) / 2).toNat : ℕ) : ℤ) =
            (m + (3 * (l : ℤ) + 2)) / 2 := by omega
        have hdiv : 2 * ((m + (3 * (l : ℤ) + 2)) / 2) = m + (3 * (l : ℤ) + 2) := by omega
        rw [hnat]; dsimp [j_out]; nlinarith
      · right
        refine ⟨((m + (3 * (l : ℤ) + 1)) / 2).toNat, by omega, ?_⟩
        have hnat : ((((m + (3 * (l : ℤ) + 1)) / 2).toNat : ℕ) : ℤ) =
            (m + (3 * (l : ℤ) + 1)) / 2 := by omega
        have hdiv : 2 * ((m + (3 * (l : ℤ) + 1)) / 2) = m + (3 * (l : ℤ) + 1) := by omega
        have hlZ : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
        rw [hnat]; dsimp [j_in]; rw [hlZ]; nlinarith
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨-(3 * (l : ℤ) + 2) + 2 * (r : ℤ), by push_cast; omega, by dsimp [j_out]; ring⟩
      · have hlZ : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
        exact ⟨-(3 * (l : ℤ) + 1) + 2 * (r : ℤ), by push_cast; omega,
          by dsimp [j_in]; rw [hlZ]; ring⟩
  have hbp_out := odd_transition_outer s hs l
  have hbp_in := odd_transition_inner s hs l hl1
  let domOut := (Finset.Icc (-(3 * (l : ℤ) + 4)) (3 * (l : ℤ) + 4)).filter
    (fun m => (m + (l : ℤ)) % 2 = 0) |>.image (fun m => m * s)
  let domIn := (Finset.Icc (-(3 * (l : ℤ) + 4)) (3 * (l : ℤ) + 4)).filter
    (fun m => (m + (l : ℤ)) % 2 ≠ 0) |>.image (fun m => m * s)
  have hdisj_OI : Disjoint domOut domIn := by
    rw [Finset.disjoint_left]; intro a h1 h2
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m₂, hm₂, hEq⟩ := Finset.mem_image.mp h2
    have hmeq : m₁ = m₂ := mul_right_cancel₀ (ne_of_gt hs) hEq.symm
    subst hmeq
    exact (Finset.mem_filter.mp hm₂).2 (Finset.mem_filter.mp hm₁).2
  have hdisj_G : Disjoint G_out G_in := by
    rw [Finset.disjoint_left]; intro a h1 h2
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r₂, _, hEq⟩ := Finset.mem_image.mp h2
    have hlZ : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
    dsimp [j_out, j_in] at hEq; rw [hlZ] at hEq
    have : (2 * (r₁ : ℤ) - 2 * (r₂ : ℤ) - 1) * (3 * s) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  have hGout'_sub : G_out' ⊆ domOut := hbp_out.2 G_out' ((XOp.mem_support_iff _ _).mpr hbp_out.1)
  have hGin'_sub : G_in' ⊆ domIn := hbp_in.2 G_in' ((XOp.mem_support_iff _ _).mpr hbp_in.1)
  rw [hmid_eq, backpropXString, Finset.prod_union hdisj_G]
  change (backpropXString s G_out * backpropXString s G_in).coeff (midSet (f - 1) (3 * l + 2)) ≠ 0 ∧ _
  constructor
  · rw [hmid_next, coeff_mul_disjoint_domain _ _ domOut domIn hbp_out.2 hbp_in.2 hdisj_OI
      G_out' G_in' hGout'_sub hGin'_sub]
    exact mul_ne_zero hbp_out.1 hbp_in.1
  · intro U hU
    obtain ⟨A, hA, B, hB, rfl⟩ := support_mul_mem hU
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (hbp_out.2 A hA h1)
      exact Finset.mem_image.mpr ⟨m, (Finset.mem_filter.mp hm).1, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (hbp_in.2 B hB h2)
      exact Finset.mem_image.mpr ⟨m, (Finset.mem_filter.mp hm).1, rfl⟩

/-- Odd-layer Appendix I transition (`f` odd, `1 ≤ f ≤ d - 2`):
`hSet d (f - 1)` lies in the support of `backpropXString (3^{f-1}) (hSet d f)`! -/
private lemma appendixI_odd_transition (k f : ℕ) (hodd : f % 2 = 1) (hf1 : 1 ≤ f)
    (hfd : f ≤ 2 * k + 3) :
    hSet (2 * k + 5) (f - 1) ∈ (backpropXString (layerStep f) (hSet (2 * k + 5) f)).support := by
  set d := 2 * k + 5
  let s := layerStep f
  have hs : 0 < s := layerStep_pos f
  have h3s : (3 : ℤ) ^ f = 3 * s := by
    dsimp [s, layerStep]; conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
  let l := lLayer d f
  have hl1 : 1 ≤ l := lLayer_ge_one k f hfd
  have hl_next : lLayer d (f - 1) = 3 * l + 2 := lLayer_odd_step k f hodd hfd
  let domM := (Finset.Icc (-(3 * (l : ℤ) + 4)) (3 * (l : ℤ) + 4)).image (fun m => m * s)
  have hbp_mid := odd_transition_mid f l hf1 hl1
  let W := leftWing d f ∪ rightWing d f
  obtain ⟨hLw_le, hLw_sep⟩ := leftWing_odd_bounds k f hodd
  have hW_sep : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → 9 * s ≤ |a - b| := by
    intro a ha b hb hne
    have hL_le' : ∀ x ∈ leftWing d f, x ≤ -((l : ℤ) * (3 * s)) - 9 * s := by
      intro x hx; have := hLw_le x hx; rw [h3s] at this; linarith
    have hR_ge' : ∀ x ∈ rightWing d f, (l : ℤ) * (3 * s) + 9 * s ≤ x := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := hL_le' y hy; linarith
    rcases Finset.mem_union.mp ha with haL | haR <;> rcases Finset.mem_union.mp hb with hbL | hbR
    · have := hLw_sep a haL b hbL hne; rw [h3s] at this; linarith
    · have h1 := hL_le' a haL; have h2 := hR_ge' b hbR
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
    · have h1 := hR_ge' a haR; have h2 := hL_le' b hbL
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp haR
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hbR
      have hne' : a' ≠ b' := fun h => hne (by rw [h])
      have := hLw_sep a' ha' b' hb' hne'; rw [h3s] at this
      have hab : |-a' - -b'| = |a' - b'| := by
        rw [show (-a' : ℤ) - -b' = -(a' - b') by ring, abs_neg]
      rw [hab]; linarith
  obtain ⟨hW_nz, hW_dom⟩ := coeff_backpropXString_separated s hs W hW_sep
    (fun _ => ∅) (fun _ => ∅) (fun _ _ => Finset.empty_subset _) (fun _ _ => Finset.empty_subset _)
  have hW_bi : W.biUnion (fun j => (∅ : Finset ℤ) ∪ {j} ∪ ∅) = W := by
    ext a; simp
  rw [hW_bi] at hW_nz
  let domW := W.biUnion (fun j => {j - 4 * s, j - 2 * s, j, j + 2 * s, j + 4 * s})
  have hdisj_W_mid : Disjoint W (midSet f l) := by
    rw [Finset.disjoint_left]; intro a haW haM
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp haM
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    rcases Finset.mem_union.mp haW with hL | hR
    · have := hLw_le _ hL; rw [h3s] at this; nlinarith
    · obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hR
      have := hLw_le y hy; rw [h3s] at this; nlinarith
  have hdisj_domW_domM : Disjoint domW domM := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨j, hjW, haj⟩ := Finset.mem_biUnion.mp ha1
    have hj_abs : (3 * (l : ℤ) + 9) * s ≤ |j| := by
      rcases Finset.mem_union.mp hjW with hL | hR
      · have := hLw_le j hL; rw [h3s] at this
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hR
        have := hLw_le y hy; rw [h3s] at this
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
    have ha_close : |a - j| ≤ 4 * s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at haj
      rcases haj with rfl | rfl | rfl | rfl | rfl
      · rw [show j - 4 * s - j = -(4 * s) by ring, abs_neg, abs_of_pos (by omega)]
      · rw [show j - 2 * s - j = -(2 * s) by ring, abs_neg, abs_of_pos (by omega)]; omega
      · simp; omega
      · rw [show j + 2 * s - j = 2 * s by ring, abs_of_pos (by omega)]; omega
      · rw [show j + 4 * s - j = 4 * s by ring, abs_of_pos (by omega)]
    have ha_mid : |a| ≤ (3 * (l : ℤ) + 4) * s := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha2
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
      rw [abs_mul, abs_of_pos hs]
      have : |m| ≤ 3 * (l : ℤ) + 4 := abs_le.mpr ⟨hlo, hhi⟩
      nlinarith
    have htri : |j| ≤ |a| + |a - j| := by
      have := abs_sub_le j a 0
      rw [sub_zero, sub_zero, abs_sub_comm j a] at this; linarith
    nlinarith
  have hH_cur : hSet d f = W ∪ midSet f l := by
    unfold hSet; dsimp only [W, l]; exact Finset.union_right_comm _ _ _
  have hH_next : hSet d (f - 1) = W ∪ midSet (f - 1) (3 * l + 2) := by
    unfold hSet rightWing
    rw [leftWing_odd_step k f hodd hfd, hl_next]
    dsimp only [W, rightWing]
    exact Finset.union_right_comm _ _ _
  have hW_sub_domW : W ⊆ domW := fun a ha => Finset.mem_biUnion.mpr ⟨a, ha, by simp⟩
  have hM_sub_domM : midSet (f - 1) (3 * l + 2) ⊆ domM :=
    hbp_mid.2 _ ((XOp.mem_support_iff _ _).mpr hbp_mid.1)
  rw [XOp.mem_support_iff, hH_cur, hH_next, backpropXString, Finset.prod_union hdisj_W_mid]
  change (backpropXString s W * backpropXString s (midSet f l)).coeff
    (W ∪ midSet (f - 1) (3 * l + 2)) ≠ 0
  rw [coeff_mul_disjoint_domain _ _ domW domM hW_dom hbp_mid.2 hdisj_domW_domM
    W (midSet (f - 1) (3 * l + 2)) hW_sub_domW hM_sub_domM]
  exact mul_ne_zero hW_nz hbp_mid.1

/-- Even-layer Appendix I transition (`f` even, `2 ≤ f ≤ d - 3`):
`hSet d (f - 1)` lies in the support of `backpropZString (3^{f-1}) (hSet d f)`! -/
private lemma appendixI_even_transition (k f : ℕ) (heven : f % 2 = 0) (hf2 : 2 ≤ f)
    (hfd : f ≤ 2 * k + 3) :
    hSet (2 * k + 5) (f - 1) ∈ (backpropZString (layerStep f) (hSet (2 * k + 5) f)).support := by
  set d := 2 * k + 5
  let s := layerStep f
  have hs : 0 < s := layerStep_pos f
  have h3s : (3 : ℤ) ^ f = 3 * s := by
    dsimp [s, layerStep]; conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
  have hsf1 : (3 : ℤ) ^ (f - 1) = s := rfl
  let l := lLayer d f
  have hl5 : 5 ≤ l := lLayer_even_ge_five k f heven hfd
  have hl5Z : (5 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl5
  have hl_next : lLayer d (f - 1) = 3 * l - 5 := lLayer_even_step k f heven hf2 hfd
  have hl_nextZ : (lLayer d (f - 1) : ℤ) = 3 * (l : ℤ) - 5 := by omega
  let j_prev : ℤ := -((l : ℤ) * (3 * s))
  let k_prev : ℤ := (l : ℤ) * (3 * s)
  let j_new : ℤ := -((lLayer d (f - 1) : ℤ) * s)
  let k_new : ℤ := (lLayer d (f - 1) : ℤ) * s
  -- Explicit per-site choice c(x) in zBlock s x = {x - 7s, x, x + 7s}:
  -- - On leftWing ∪ rightWing: pick {x}
  -- - On the two leftmost sites of midSet {j_prev, j_prev + 3s}: pick {x + 7s}
  -- - On the two rightmost sites of midSet {k_prev - 3s, k_prev}: pick {x - 7s}
  -- - On all interior sites of midSet [j_prev + 6s, k_prev - 6s]: pick all three zBlock s x!
  let c : ℤ → Finset ℤ := fun x =>
    if x = j_prev ∨ x = j_prev + 3 * s then {x + 7 * s}
    else if x = k_prev - 3 * s ∨ x = k_prev then {x - 7 * s}
    else if j_prev + 6 * s ≤ x ∧ x ≤ k_prev - 6 * s then zBlock s x
    else {x}
  have hc_valid : ∀ x ∈ hSet d f,
      c x = {x - 7 * s} ∨ c x = {x} ∨ c x = {x + 7 * s} ∨ c x = zBlock s x := by
    intro x _; dsimp [c]; split_ifs <;> tauto
  have hH_on : OnSublattice (3 * s) (hSet d f) := by
    rw [← h3s]; exact hSet_onSublattice k f
  -- Prove (hSet d f).biUnion c = hSet d (f - 1)!
  have hbi : (hSet d f).biUnion c = hSet d (f - 1) := by
    have hL_le := leftWing_even_le k f heven
    have hL_lt : ∀ x ∈ leftWing d f, x < j_prev := by
      intro x hx; have := hL_le x hx; rw [h3s] at this; dsimp [j_prev, l]; linarith
    have hR_gt : ∀ x ∈ rightWing d f, k_prev < x := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := hL_lt y hy; dsimp [j_prev, k_prev] at this ⊢; linarith
    have hwing_c : ∀ x ∈ leftWing d f ∪ rightWing d f, c x = {x} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hL | hR
      · have hlt := hL_lt x hL
        have h1 : ¬(x = j_prev ∨ x = j_prev + 3 * s) := by omega
        have h2 : ¬(x = k_prev - 3 * s ∨ x = k_prev) := by
          dsimp [j_prev, k_prev] at *; rintro (rfl | rfl) <;> nlinarith
        have h3 : ¬(j_prev + 6 * s ≤ x ∧ x ≤ k_prev - 6 * s) := by omega
        simp [c, h1, h2, h3]
      · have hgt := hR_gt x hR
        have h1 : ¬(x = j_prev ∨ x = j_prev + 3 * s) := by
          dsimp [j_prev, k_prev] at *; rintro (rfl | rfl) <;> nlinarith
        have h2 : ¬(x = k_prev - 3 * s ∨ x = k_prev) := by omega
        have h3 : ¬(j_prev + 6 * s ≤ x ∧ x ≤ k_prev - 6 * s) := by omega
        simp [c, h1, h2, h3]
    have hc_left : ∀ m : ℤ, (m = -(l : ℤ) ∨ m = -(l : ℤ) + 1) →
        c (m * (3 * s)) = {m * (3 * s) + 7 * s} := by
      intro m hm
      have hcond : m * (3 * s) = j_prev ∨ m * (3 * s) = j_prev + 3 * s := by
        rcases hm with rfl | rfl
        · left; dsimp [j_prev]; ring
        · right; dsimp [j_prev]; ring
      simp only [c, hcond, ↓reduceIte]
    have hc_right : ∀ m : ℤ, (m = (l : ℤ) - 1 ∨ m = (l : ℤ)) →
        c (m * (3 * s)) = {m * (3 * s) - 7 * s} := by
      intro m hm
      have h1 : ¬(m * (3 * s) = j_prev ∨ m * (3 * s) = j_prev + 3 * s) := by
        dsimp [j_prev]; rintro (h | h) <;> rcases hm with rfl | rfl <;> nlinarith
      have h2 : m * (3 * s) = k_prev - 3 * s ∨ m * (3 * s) = k_prev := by
        rcases hm with rfl | rfl
        · left; dsimp [k_prev]; ring
        · right; rfl
      simp only [c, h1, h2, ↓reduceIte]
    have hc_int : ∀ m : ℤ, -(l : ℤ) + 2 ≤ m → m ≤ (l : ℤ) - 2 →
        c (m * (3 * s)) = zBlock s (m * (3 * s)) := by
      intro m hlo hhi
      have h1 : ¬(m * (3 * s) = j_prev ∨ m * (3 * s) = j_prev + 3 * s) := by
        dsimp [j_prev]; rintro (h | h) <;> nlinarith
      have h2 : ¬(m * (3 * s) = k_prev - 3 * s ∨ m * (3 * s) = k_prev) := by
        dsimp [k_prev]; rintro (h | h) <;> nlinarith
      have h3 : j_prev + 6 * s ≤ m * (3 * s) ∧ m * (3 * s) ≤ k_prev - 6 * s := by
        dsimp [j_prev, k_prev]; constructor <;> nlinarith
      simp only [c, h1, h2, h3, and_self, ↓reduceIte]
    have hmid_mem_iff : ∀ x : ℤ, x ∈ midSet f l ↔ ∃ m : ℤ, -(l : ℤ) ≤ m ∧ m ≤ (l : ℤ) ∧ x = m * (3 * s) := by
      intro x; simp [midSet, h3s, and_assoc, eq_comm]
    have hH_next_eq : hSet d (f - 1) =
        (leftWing d f ∪ rightWing d f) ∪ {j_new - 6 * s, j_new - 3 * s, k_new + 3 * s, k_new + 6 * s} ∪
        midSet (f - 1) (lLayer d (f - 1)) := by
      unfold hSet rightWing
      have hlw : leftWing d (f - 1) = leftWing d f ∪ {j_new - 6 * s, j_new - 3 * s} :=
        leftWing_even_step k f heven hf2 hfd
      have hrw : (leftWing d (f - 1)).image Neg.neg =
          (leftWing d f).image Neg.neg ∪ {k_new + 6 * s, k_new + 3 * s} := by
        rw [hlw, Finset.image_union, Finset.image_insert, Finset.image_singleton]
        congr 1; dsimp [j_new, k_new]; ext a; simp; omega
      rw [hrw, hlw]
      ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hH_next_eq]
    ext a
    constructor
    · intro ha
      obtain ⟨x, hxH, hax⟩ := Finset.mem_biUnion.mp ha
      unfold hSet at hxH
      rcases Finset.mem_union.mp hxH with h12 | hR
      · rcases Finset.mem_union.mp h12 with hL | hM
        · rw [hwing_c x (Finset.mem_union_left _ hL), Finset.mem_singleton] at hax
          subst hax; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hL))
        · obtain ⟨m, hlo, hhi, rfl⟩ := (hmid_mem_iff x).mp hM
          by_cases hmL : m = -(l : ℤ) ∨ m = -(l : ℤ) + 1
          · rw [hc_left m hmL, Finset.mem_singleton] at hax
            apply Finset.mem_union_right; rw [midSet, Finset.mem_image]
            exact ⟨3 * m + 7, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hsf1, hax]; ring⟩
          · by_cases hmR : m = (l : ℤ) - 1 ∨ m = (l : ℤ)
            · rw [hc_right m hmR, Finset.mem_singleton] at hax
              apply Finset.mem_union_right; rw [midSet, Finset.mem_image]
              exact ⟨3 * m - 7, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hsf1, hax]; ring⟩
            · rw [hc_int m (by omega) (by omega)] at hax
              simp only [zBlock, Finset.mem_insert, Finset.mem_singleton] at hax
              rcases hax with rfl | rfl | rfl
              · by_cases hm2 : m = -(l : ℤ) + 2
                · apply Finset.mem_union_left; apply Finset.mem_union_right
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  left; dsimp [j_new]; rw [hm2, hl_nextZ]; ring
                · by_cases hm3 : m = -(l : ℤ) + 3
                  · apply Finset.mem_union_left; apply Finset.mem_union_right
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    right; left; dsimp [j_new]; rw [hm3, hl_nextZ]; ring
                  · apply Finset.mem_union_right; rw [midSet, Finset.mem_image]
                    exact ⟨3 * m - 7, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hsf1]; ring⟩
              · apply Finset.mem_union_right; rw [midSet, Finset.mem_image]
                exact ⟨3 * m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hsf1]; ring⟩
              · by_cases hm2 : m = (l : ℤ) - 3
                · apply Finset.mem_union_left; apply Finset.mem_union_right
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  right; right; left; dsimp [k_new]; rw [hm2, hl_nextZ]; ring
                · by_cases hm3 : m = (l : ℤ) - 2
                  · apply Finset.mem_union_left; apply Finset.mem_union_right
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    right; right; right; dsimp [k_new]; rw [hm3, hl_nextZ]; ring
                  · apply Finset.mem_union_right; rw [midSet, Finset.mem_image]
                    exact ⟨3 * m + 7, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hsf1]; ring⟩
      · rw [hwing_c x (Finset.mem_union_right _ hR), Finset.mem_singleton] at hax
        subst hax; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hR))
    · intro ha
      rw [Finset.mem_biUnion]
      rcases Finset.mem_union.mp ha with h12 | hM
      · rcases Finset.mem_union.mp h12 with hW | h4
        · refine ⟨a, ?_, by rw [hwing_c a hW]; simp⟩
          unfold hSet
          rcases Finset.mem_union.mp hW with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
          · exact Finset.mem_union_right _ hR
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
          rcases h4 with rfl | rfl | rfl | rfl
          · refine ⟨(-(l : ℤ) + 2) * (3 * s), Finset.mem_union_left _ (Finset.mem_union_right _
              ((hmid_mem_iff _).mpr ⟨-(l : ℤ) + 2, by omega, by omega, rfl⟩)), ?_⟩
            rw [hc_int _ (by omega) (by omega)]; simp only [zBlock, Finset.mem_insert, Finset.mem_singleton]
            left; dsimp [j_new]; rw [hl_nextZ]; ring
          · refine ⟨(-(l : ℤ) + 3) * (3 * s), Finset.mem_union_left _ (Finset.mem_union_right _
              ((hmid_mem_iff _).mpr ⟨-(l : ℤ) + 3, by omega, by omega, rfl⟩)), ?_⟩
            rw [hc_int _ (by omega) (by omega)]; simp only [zBlock, Finset.mem_insert, Finset.mem_singleton]
            left; dsimp [j_new]; rw [hl_nextZ]; ring
          · refine ⟨((l : ℤ) - 3) * (3 * s), Finset.mem_union_left _ (Finset.mem_union_right _
              ((hmid_mem_iff _).mpr ⟨(l : ℤ) - 3, by omega, by omega, rfl⟩)), ?_⟩
            rw [hc_int _ (by omega) (by omega)]; simp only [zBlock, Finset.mem_insert, Finset.mem_singleton]
            right; right; dsimp [k_new]; rw [hl_nextZ]; ring
          · refine ⟨((l : ℤ) - 2) * (3 * s), Finset.mem_union_left _ (Finset.mem_union_right _
              ((hmid_mem_iff _).mpr ⟨(l : ℤ) - 2, by omega, by omega, rfl⟩)), ?_⟩
            rw [hc_int _ (by omega) (by omega)]; simp only [zBlock, Finset.mem_insert, Finset.mem_singleton]
            right; right; dsimp [k_new]; rw [hl_nextZ]; ring
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
        obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp hr
        rw [hsf1]
        have hrem : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · let m := r / 3
          have hrm : r = 3 * m := by omega
          refine ⟨m * (3 * s), Finset.mem_union_left _ (Finset.mem_union_right _
            ((hmid_mem_iff _).mpr ⟨m, by omega, by omega, rfl⟩)), ?_⟩
          rw [hc_int m (by omega) (by omega)]; simp only [zBlock, Finset.mem_insert, Finset.mem_singleton]
          right; left; rw [hrm]; ring
        · let m := (r - 7) / 3
          have hrm : r = 3 * m + 7 := by omega
          refine ⟨m * (3 * s), Finset.mem_union_left _ (Finset.mem_union_right _
            ((hmid_mem_iff _).mpr ⟨m, by omega, by omega, rfl⟩)), ?_⟩
          by_cases hmL : m = -(l : ℤ) ∨ m = -(l : ℤ) + 1
          · rw [hc_left m hmL, Finset.mem_singleton]; rw [hrm]; ring
          · rw [hc_int m (by omega) (by omega)]; simp only [zBlock, Finset.mem_insert, Finset.mem_singleton]
            right; right; rw [hrm]; ring
        · let m := (r + 7) / 3
          have hrm : r = 3 * m - 7 := by omega
          refine ⟨m * (3 * s), Finset.mem_union_left _ (Finset.mem_union_right _
            ((hmid_mem_iff _).mpr ⟨m, by omega, by omega, rfl⟩)), ?_⟩
          by_cases hmR : m = (l : ℤ) - 1 ∨ m = (l : ℤ)
          · rw [hc_right m hmR, Finset.mem_singleton]; rw [hrm]; ring
          · rw [hc_int m (by omega) (by omega)]; simp only [zBlock, Finset.mem_insert, Finset.mem_singleton]
            left; rw [hrm]; ring
  rw [XOp.mem_support_iff, ← hbi]
  exact (coeff_backpropZString_choice s hs (hSet d f) hH_on c hc_valid).2

/-- **Full Multi-Layer Appendix I Non-Cancellation Induction (`f = d - 2` down to `0`)**:
For EVERY odd depth `d = 2k + 5` and EVERY layer `f ≤ d - 2`, the Appendix I product `hSet d f`
has a STRICTLY NONZERO coefficient in the FULL backpropagated operator `backpropAtLayer d f`! -/
private lemma appendixI_full_induction (k : ℕ) :
    let d := 2 * k + 5
    ∀ f : ℕ, f ≤ d - 2 → (backpropAtLayer d f).coeff (hSet d f) ≠ 0 := by
  dsimp only
  set d := 2 * k + 5
  -- Induct on m = (d - 2) - f from 0 up to d - 2!
  suffices h : ∀ m : ℕ, m ≤ d - 2 → (backpropAtLayer d (d - 2 - m)).coeff (hSet d (d - 2 - m)) ≠ 0 by
    intro f hf
    simpa [show d - 2 - (d - 2 - f) = f by omega] using h (d - 2 - f) (by omega)
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    rw [appendixI_base k]
    norm_num
  | succ m ih =>
    intro hm
    let f_prev := d - 2 - m
    let f_cur := d - 2 - (m + 1)
    have hf_eq : f_cur = f_prev - 1 := by omega
    have hf_lt : f_cur < d := by omega
    have hf_step : backpropAtLayer d f_cur = backpropLayer f_prev (backpropAtLayer d f_prev) := by
      have := backpropAtLayer_step d f_cur hf_lt
      rwa [show f_cur + 1 = f_prev by omega] at this
    have hprev_nz : (backpropAtLayer d f_prev).coeff (hSet d f_prev) ≠ 0 := ih (by omega)
    have hnonc := (backpropLayer_noncancellation f_prev (by omega) (backpropAtLayer d f_prev)
      (backpropAtLayer_onSublattice d f_prev (by omega))).2
      (hSet d f_prev) (hSet_onSublattice k f_prev)
    rw [hf_step]
    by_cases hodd : f_prev % 2 = 1
    · have hmem : hSet d f_cur ∈ (backpropXString (layerStep f_prev) (hSet d f_prev)).support := by
        rw [hf_eq]; exact appendixI_odd_transition k f_prev hodd (by omega) (by omega)
      simp only [hodd, ↓reduceIte] at hnonc
      rw [hnonc (hSet d f_cur) hmem]
      exact mul_ne_zero hprev_nz ((XOp.mem_support_iff _ _).mp hmem)
    · have heven : f_prev % 2 = 0 := by omega
      have hmem : hSet d f_cur ∈ (backpropZString (layerStep f_prev) (hSet d f_prev)).support := by
        rw [hf_eq]; exact appendixI_even_transition k f_prev heven (by omega) (by omega)
      simp only [heven, zero_ne_one, ↓reduceIte] at hnonc
      rw [hnonc (hSet d f_cur) hmem]
      exact mul_ne_zero hprev_nz ((XOp.mem_support_iff _ _).mp hmem)

/-! ### Input-State Pauli Mapping `U_N (·) U_N†` & Double-Exponential Basis Lower Bound -/

/-- Exact input-state Pauli string `U_N X_T U_N† = (±) ∏_{r ∈ T} (Z_{r-1} X_r Z_{r+1})`
encoded sitewise on `ℤ`: qubit `q` has `X`-bit `q ∈ T` and `Z`-bit `(q-1 ∈ T) ⊕ (q+1 ∈ T)`. -/
def inputPauliOfXSet (T : Finset ℤ) (q : ℤ) : LocalPauli :=
  match decide (q ∈ T), xor (decide (q - 1 ∈ T)) (decide (q + 1 ∈ T)) with
  | false, false => LocalPauli.I
  | true,  false => LocalPauli.X
  | false, true  => LocalPauli.Z
  | true,  true  => LocalPauli.Y

/-- A Pauli string `P : ℤ → LocalPauli` is diagonal in local tensor-product Pauli basis
`B : ℤ → LocalBasis` iff every non-identity site `q` satisfies `P q = ofBasis (B q)`. -/
def CompatibleWithBasis (P : ℤ → LocalPauli) (B : ℤ → LocalBasis) : Prop :=
  ∀ q : ℤ, P q ≠ LocalPauli.I → P q = LocalPauli.ofBasis (B q)

private lemma inputPauliOfXSet_injective : Function.Injective inputPauliOfXSet := by
  intro T₁ T₂ hEq
  ext q
  have hq := congrFun hEq q
  unfold inputPauliOfXSet at hq
  by_cases h1 : q ∈ T₁ <;> by_cases h2 : q ∈ T₂
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · simp only [h1, h2, decide_true, decide_false] at hq
    generalize xor (decide (q - 1 ∈ T₁)) (decide (q + 1 ∈ T₁)) = b₁ at hq
    generalize xor (decide (q - 1 ∈ T₂)) (decide (q + 1 ∈ T₂)) = b₂ at hq
    cases b₁ <;> cases b₂ <;> cases hq
  · simp only [h1, h2, decide_true, decide_false] at hq
    generalize xor (decide (q - 1 ∈ T₁)) (decide (q + 1 ∈ T₁)) = b₁ at hq
    generalize xor (decide (q - 1 ∈ T₂)) (decide (q + 1 ∈ T₂)) = b₂ at hq
    cases b₁ <;> cases b₂ <;> cases hq
  · exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩

private def pickL4 (j : ℤ) : Fin 4 → Finset ℤ
  | 0 => ∅ | 1 => {j - 2} | 2 => {j - 4, j - 2} | 3 => {j - 4}

private def pickR4 (j : ℤ) : Fin 4 → Finset ℤ
  | 0 => ∅ | 1 => {j + 2} | 2 => {j + 2, j + 4} | 3 => {j + 4}

private lemma pick4_pair_eq (j : ℤ) (a₁ a₂ b₁ b₂ : Fin 4)
    (hL1 : j - 4 ∈ pickL4 j a₁ ∪ pickR4 j b₁ ↔ j - 4 ∈ pickL4 j a₂ ∪ pickR4 j b₂)
    (hL2 : j - 2 ∈ pickL4 j a₁ ∪ pickR4 j b₁ ↔ j - 2 ∈ pickL4 j a₂ ∪ pickR4 j b₂)
    (hR1 : j + 2 ∈ pickL4 j a₁ ∪ pickR4 j b₁ ↔ j + 2 ∈ pickL4 j a₂ ∪ pickR4 j b₂)
    (hR2 : j + 4 ∈ pickL4 j a₁ ∪ pickR4 j b₁ ↔ j + 4 ∈ pickL4 j a₂ ∪ pickR4 j b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hbL : ∀ b : Fin 4, j - 4 ∉ pickR4 j b ∧ j - 2 ∉ pickR4 j b := by
    intro b; fin_cases b <;> simp [pickR4] <;> omega
  have haR : ∀ a : Fin 4, j + 2 ∉ pickL4 j a ∧ j + 4 ∉ pickL4 j a := by
    intro a; fin_cases a <;> simp [pickL4] <;> omega
  rw [Finset.mem_union, Finset.mem_union] at hL1 hL2 hR1 hR2
  simp only [(hbL b₁).1, (hbL b₂).1, or_false] at hL1
  simp only [(hbL b₁).2, (hbL b₂).2, or_false] at hL2
  simp only [(haR a₁).1, (haR a₂).1, false_or] at hR1
  simp only [(haR a₁).2, (haR a₂).2, false_or] at hR2
  have hneL : j - 4 ≠ j - 2 := by omega
  have hneR : j + 2 ≠ j + 4 := by omega
  constructor
  · fin_cases a₁ <;> fin_cases a₂ <;> simp [pickL4, hneL, hneL.symm] at hL1 hL2 ⊢
  · fin_cases b₁ <;> fin_cases b₂ <;> simp [pickR4, hneR, hneR.symm] at hR1 hR2 ⊢

/-- **Main Theorem 1 (`math.c004` — Full Multi-Layer Non-Cancellation Induction & Double-Exponential Bounds,
Apps. G–I, Eqs. (G3)–(G15), (H1)–(H6), (I1)–(I17))**:
For every odd QCNN depth `d = 2k + 5` (`d ≥ 5`), starting from the measured output observable
`O_d = X_0` and recursively backpropagating through ALL `d` alternating layers (`QEC_d^X`,
`QEC_{d-1}^Z`, ..., `QEC_2^Z`, `QEC_1^X`) to `O_0 = backpropAtLayer d 0`:
1. **Walsh–Hadamard Faithfulness & Exact Layer Duality**: `O_f` is faithfully represented in the
   Pauli `X`-string basis (`eval P = 0 → P = 0`) and satisfies exact Heisenberg duality at every layer;
2. **Exact Arbitrary-Length Eq. (G3) Telescoping**: for any `s > 0`, `j : ℤ`, `len ≥ 1`,
   `backpropXString s (gStringSet (3*s) j len) = xLeftFactor s j * X_{G^{(f-1)}} * xRightFactor s k`;
3. **Universal Layer-by-Layer Non-Cancellation**: at EVERY layer `1 ≤ f ≤ d`, distinct `S₁ ≠ S₂ ⊆ 3^f ℤ`
   map to pairwise-disjoint supports, so no cross-branch cancellation ever occurs across all `d` layers;
4. **Full Appendix I Inductive Persistence**: at EVERY layer `f ≤ d - 2`, `(backpropAtLayer d f).coeff (hSet d f) ≠ 0`
   (with exact base coefficient `1/32` at `f = d - 2`), and at `f = 0`, `hSet d 0` contains the SOP string
   `gStringSet 1 (-(l_0 - 1)) l_0` mapping under `U_N` to `S_{-l_0, l_0}` of length `L = 2 l_0 + 1 = (3^d + 17)/4`;
5. **Exact Non-Cancelled SOP Product Count (`> 2^{3^{d-2}}`, Eq. (G13))**:
   the FULL `d`-layer observable `O_0` has strictly more than `2^{3^{d-2}}` nonzero Pauli-string terms:
   `2 ^ (3 ^ (d - 2)) < 16 ^ (2 * l_2 + 1) ≤ (backpropAtLayer d 0).support.card`;
6. **Exact Non-Cancelled Incompatible Local Pauli Basis-Cover Lower Bound (`> 3^{3^{d-4}}`, Eq. (H2))**:
   `inputPauliOfXSet` maps distinct `T ∈ O_0.support` injectively into distinct input-state Pauli strings
   (zero cancellation under `U_N`), and EVERY finite family `Bases : Finset (ℤ → LocalBasis)` of local
   tensor-product Pauli bases covering all nonzero terms of the FULL `d`-layer observable `O_0` satisfies
   `3 ^ (3 ^ (d - 4)) < 3 ^ (2 * l_2) ≤ Bases.card`! -/
theorem appendixG_H_I_multilayer_noncancellation_and_basis_cover_bound (k : ℕ) :
    let d := 2 * k + 5
    let l0 := lLayer d 0
    let l2 := lLayer d 2
    -- (1) Faithfulness & exact arbitrary-length Eq. (G3)
    ((∀ P : XOp, (∀ x : ℤ → Bool, P.eval x = 0) → P = 0) ∧
     (∀ (f : ℕ) (P : XOp) (x : ℤ → Bool), (backpropLayer f P).eval x = P.eval (layerBoolMap f x)) ∧
     (∀ (s j : ℤ), 0 < s → ∀ len : ℕ, 1 ≤ len →
        backpropXString s (gStringSet (3 * s) j len) =
          xLeftFactor s j * XOp.single (gStringSet s j (3 * len - 2)) 1 *
            xRightFactor s (j + ((len - 1 : ℕ) : ℤ) * (6 * s)))) ∧
    -- (2) Universal single-layer non-cancellation across ALL layers f ∈ [1, d]
    (∀ f : ℕ, 1 ≤ f → f ≤ d →
      OpOnSublattice ((3 : ℤ) ^ (f - 1)) (backpropAtLayer d (f - 1)) ∧
      ∀ S : Finset ℤ, OnSublattice ((3 : ℤ) ^ f) S →
        let bpS := if f % 2 = 1 then backpropXString (layerStep f) S
                   else backpropZString (layerStep f) S
        ∀ T ∈ bpS.support,
          (backpropAtLayer d (f - 1)).coeff T = (backpropAtLayer d f).coeff S * bpS.coeff T) ∧
    -- (3) Full Appendix I inductive persistence at EVERY layer f ≤ d - 2 & base 1/32
    ((backpropAtLayer d (d - 2)).coeff (hSet d (d - 2)) = 1 / 32 ∧
     (∀ f : ℕ, f ≤ d - 2 → (backpropAtLayer d f).coeff (hSet d f) ≠ 0) ∧
     (gStringSet 1 (-((l0 - 1 : ℕ) : ℤ)) l0 ⊆ hSet d 0 ∧ 4 * (2 * l0 + 1) = 3 ^ d + 17)) ∧
    -- (4) Exact non-cancelled SOP-product cardinality lower bound Eq. (G13)
    (2 ^ (3 ^ (d - 2)) < 16 ^ (2 * l2 + 1) ∧
     16 ^ (2 * l2 + 1) ≤ (backpropAtLayer d 0).support.card) ∧
    -- (5) Injectivity of U_N & exact local Pauli basis-cover lower bound Eq. (H2)
    (Function.Injective inputPauliOfXSet ∧
     ∀ Bases : Finset (ℤ → LocalBasis),
       (∀ T ∈ (backpropAtLayer d 0).support, ∃ B ∈ Bases, CompatibleWithBasis (inputPauliOfXSet T) B) →
       3 ^ (3 ^ (d - 4)) < 3 ^ (2 * l2) ∧ 3 ^ (2 * l2) ≤ Bases.card) := by
  dsimp only
  set d := 2 * k + 5
  set l0 := lLayer d 0
  set l2 := lLayer d 2
  have hl0_eq : l0 = (3 ^ d + 13) / 8 := by simp [l0, lLayer]
  have hl2_eq : l2 = (3 ^ (d - 2) + 13) / 8 := by simp [l2, lLayer]
  -- Part (1)
  have h1 : (∀ P : XOp, (∀ x : ℤ → Bool, P.eval x = 0) → P = 0) ∧
      (∀ (f : ℕ) (P : XOp) (x : ℤ → Bool), (backpropLayer f P).eval x = P.eval (layerBoolMap f x)) ∧
      (∀ (s j : ℤ), 0 < s → ∀ len : ℕ, 1 ≤ len →
        backpropXString s (gStringSet (3 * s) j len) =
          xLeftFactor s j * XOp.single (gStringSet s j (3 * len - 2)) 1 *
            xRightFactor s (j + ((len - 1 : ℕ) : ℤ) * (6 * s))) :=
    ⟨XOp.eq_zero_of_eval_eq_zero, eval_backpropLayer, backpropXString_gStringSet⟩
  -- Part (2)
  have h2 : ∀ f : ℕ, 1 ≤ f → f ≤ d →
      OpOnSublattice ((3 : ℤ) ^ (f - 1)) (backpropAtLayer d (f - 1)) ∧
      ∀ S : Finset ℤ, OnSublattice ((3 : ℤ) ^ f) S →
        let bpS := if f % 2 = 1 then backpropXString (layerStep f) S
                   else backpropZString (layerStep f) S
        ∀ T ∈ bpS.support,
          (backpropAtLayer d (f - 1)).coeff T = (backpropAtLayer d f).coeff S * bpS.coeff T := by
    intro f hf1 hfd
    have hstep := backpropAtLayer_step d (f - 1) (by omega)
    rw [show f - 1 + 1 = f by omega] at hstep
    rw [hstep]
    exact backpropLayer_noncancellation f hf1 (backpropAtLayer d f)
      (backpropAtLayer_onSublattice d f hfd)
  -- Part (3)
  have hG0_sub : gStringSet 1 (-((l0 - 1 : ℕ) : ℤ)) l0 ⊆ hSet d 0 := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hr
    have hl0_ge1 : 1 ≤ l0 := lLayer_ge_one k 0 (by omega)
    have hl0Z : ((l0 - 1 : ℕ) : ℤ) = (l0 : ℤ) - 1 := by omega
    apply Finset.mem_union_left; apply Finset.mem_union_right
    rw [midSet, Finset.mem_image]
    refine ⟨-(l0 : ℤ) + 1 + 2 * (r : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hl0Z]; ring
  have hL0 : 4 * (2 * l0 + 1) = 3 ^ d + 17 := by
    have hmod := pow3_odd_mod8 (k + 2)
    have hpow : 3 ^ d = 3 ^ (2 * (k + 2) + 1) := by rw [show d = 2 * (k + 2) + 1 by omega]
    omega
  have h3 : (backpropAtLayer d (d - 2)).coeff (hSet d (d - 2)) = 1 / 32 ∧
      (∀ f : ℕ, f ≤ d - 2 → (backpropAtLayer d f).coeff (hSet d f) ≠ 0) ∧
      (gStringSet 1 (-((l0 - 1 : ℕ) : ℤ)) l0 ⊆ hSet d 0 ∧ 4 * (2 * l0 + 1) = 3 ^ d + 17) :=
    ⟨appendixI_base k, appendixI_full_induction k, hG0_sub, hL0⟩
  -- Common bridge from layer 2 -> layer 1 -> layer 0 using H^{(2)}!
  have hH2_nz : (backpropAtLayer d 2).coeff (hSet d 2) ≠ 0 :=
    appendixI_full_induction k 2 (by omega)
  have hH2_on9 : OnSublattice 9 (hSet d 2) := by
    simpa using hSet_onSublattice k 2
  -- Layer 2 -> Layer 1: picking {x} for every x ∈ hSet d 2 preserves hSet d 2 at layer 1!
  have hH2_at1_nz : (backpropAtLayer d 1).coeff (hSet d 2) ≠ 0 := by
    have hnonc2 := (h2 2 (by omega) (by omega)).2 (hSet d 2) hH2_on9
    simp only [show 2 % 2 = 0 by decide, zero_ne_one, ↓reduceIte] at hnonc2
    have hs2 : layerStep 2 = 3 := by simp [layerStep]
    have hch := coeff_backpropZString_choice 3 (by norm_num) (hSet d 2)
      (by simpa using hH2_on9) (fun x => {x}) (fun _ _ => Or.inr (Or.inl rfl))
    have hbi : (hSet d 2).biUnion (fun x => ({x} : Finset ℤ)) = hSet d 2 := by ext a; simp
    rw [hbi] at hch
    have hmem : hSet d 2 ∈ (backpropZString (layerStep 2) (hSet d 2)).support := by
      rw [hs2, XOp.mem_support_iff]; exact hch.2
    rw [show 2 - 1 = 1 by omega] at hnonc2
    rw [hnonc2 (hSet d 2) hmem]
    exact mul_ne_zero hH2_nz ((XOp.mem_support_iff _ _).mp hmem)
  -- Since every element of hSet d 2 is divisible by 9, any two distinct elements have |a - b| >= 9!
  have hH2_sep : ∀ a ∈ hSet d 2, ∀ b ∈ hSet d 2, a ≠ b → 9 * (1 : ℤ) ≤ |a - b| := by
    intro a ha b hb hne
    obtain ⟨p, rfl⟩ := hH2_on9 a ha
    obtain ⟨q, rfl⟩ := hH2_on9 b hb
    have hpq : p ≠ q := fun h => hne (by rw [h])
    rw [show 9 * p - 9 * q = 9 * (p - q) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 9)]
    have h1 : 1 ≤ |p - q| := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    linarith
  have hH2_on3 : OnSublattice ((3 : ℤ) ^ 1) (hSet d 2) := by
    intro a ha; obtain ⟨p, rfl⟩ := hH2_on9 a ha; exact ⟨3 * p, by ring⟩
  -- Helper: any per-site choice L(j) ⊆ {j-4, j-2}, R(j) ⊆ {j+2, j+4} across j ∈ hSet d 2
  -- gives a NONZERO term in the FULL d-layer observable backpropAtLayer d 0!
  have hChoice_in_O0 : ∀ (L R : ℤ → Finset ℤ),
      (∀ j ∈ hSet d 2, L j ⊆ {j - 4, j - 2}) →
      (∀ j ∈ hSet d 2, R j ⊆ {j + 2, j + 4}) →
      (hSet d 2).biUnion (fun j => L j ∪ {j} ∪ R j) ∈ (backpropAtLayer d 0).support := by
    intro L R hL hR
    have hsep_nz := (coeff_backpropXString_separated 1 (by norm_num) (hSet d 2) hH2_sep L R
      (by simpa using hL) (by simpa using hR)).1
    have hnonc1 := (h2 1 (by omega) (by omega)).2 (hSet d 2) hH2_on3
    simp only [show 1 % 2 = 1 by decide, ↓reduceIte, show layerStep 1 = 1 by simp [layerStep]] at hnonc1
    have hmem : (hSet d 2).biUnion (fun j => L j ∪ {j} ∪ R j) ∈
        (backpropXString 1 (hSet d 2)).support := (XOp.mem_support_iff _ _).mpr hsep_nz
    rw [XOp.mem_support_iff, hnonc1 _ hmem]
    exact mul_ne_zero hH2_at1_nz hsep_nz
  -- Part (4): SOP product count >= 16^(2*l2 + 1) > 2^(3^(d-2))!
  have hmid2_sub : midSet 2 l2 ⊆ hSet d 2 := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ ha)
  have hmid2_card : (midSet 2 l2).card = 2 * l2 + 1 := by
    unfold midSet
    rw [Finset.card_image_of_injective _ (fun a b h => mul_right_cancel₀ (by norm_num) h),
      Int.card_Icc]
    omega
  have h4_strict : 2 ^ (3 ^ (d - 2)) < 16 ^ (2 * l2 + 1) := by
    have h16 : (16 : ℕ) ^ (2 * l2 + 1) = 2 ^ (4 * (2 * l2 + 1)) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [h16]
    apply Nat.pow_lt_pow_right (by norm_num)
    have hmod := pow3_odd_mod8 (k + 1)
    have hpow : 3 ^ (d - 2) = 3 ^ (2 * (k + 1) + 1) := by rw [show d - 2 = 2 * (k + 1) + 1 by omega]
    omega
  have h4_card : 16 ^ (2 * l2 + 1) ≤ (backpropAtLayer d 0).support.card := by
    -- Inject (Fin (2 * l2 + 1) → Fin 4 × Fin 4) into (backpropAtLayer d 0).support!
    let siteOf : Fin (2 * l2 + 1) → ℤ := fun i => (-(l2 : ℤ) + (i : ℤ)) * 9
    have hsite_mem : ∀ i : Fin (2 * l2 + 1), siteOf i ∈ hSet d 2 := by
      intro i; apply hmid2_sub
      rw [midSet, Finset.mem_image]
      exact ⟨-(l2 : ℤ) + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hpickL_sub : ∀ j c, pickL4 j c ⊆ {j - 4, j - 2} := by
      intro j c; fin_cases c <;> simp [pickL4]
    have hpickR_sub : ∀ j c, pickR4 j c ⊆ {j + 2, j + 4} := by
      intro j c; fin_cases c <;> simp [pickR4]
    let mapChoice : (Fin (2 * l2 + 1) → Fin 4 × Fin 4) → Finset ℤ := fun cfg =>
      (hSet d 2).biUnion fun j =>
        if h : ∃ i : Fin (2 * l2 + 1), siteOf i = j then
          pickL4 j (cfg (Classical.choose h)).1 ∪ {j} ∪ pickR4 j (cfg (Classical.choose h)).2
        else {j}
    have hmap_mem : ∀ cfg, mapChoice cfg ∈ (backpropAtLayer d 0).support := by
      intro cfg
      let L : ℤ → Finset ℤ := fun j =>
        if h : ∃ i : Fin (2 * l2 + 1), siteOf i = j then pickL4 j (cfg (Classical.choose h)).1 else ∅
      let R : ℤ → Finset ℤ := fun j =>
        if h : ∃ i : Fin (2 * l2 + 1), siteOf i = j then pickR4 j (cfg (Classical.choose h)).2 else ∅
      have hEq : mapChoice cfg = (hSet d 2).biUnion (fun j => L j ∪ {j} ∪ R j) := by
        apply Finset.biUnion_congr rfl; intro j _
        dsimp [L, R]; split_ifs <;> simp
      rw [hEq]
      exact hChoice_in_O0 L R
        (fun j _ => by dsimp [L]; split_ifs; exact hpickL_sub _ _; exact Finset.empty_subset _)
        (fun j _ => by dsimp [R]; split_ifs; exact hpickR_sub _ _; exact Finset.empty_subset _)
    have hmap_inj : Function.Injective mapChoice := by
      intro cfg₁ cfg₂ hEq
      funext i
      have hne_other : ∀ j ∈ hSet d 2, j ≠ siteOf i →
          Disjoint ({siteOf i - 4, siteOf i - 2, siteOf i + 2, siteOf i + 4} : Finset ℤ)
            {j - 4, j - 2, j, j + 2, j + 4} := by
        intro j hj hne
        have hgap := hH2_sep (siteOf i) (hsite_mem i) j hj hne.symm
        rw [Finset.disjoint_left]; intro a ha1 ha2
        have h1 : |a - siteOf i| ≤ 4 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
          rcases ha1 with rfl | rfl | rfl | rfl
          · rw [show siteOf i - 4 - siteOf i = -4 by ring]; norm_num
          · rw [show siteOf i - 2 - siteOf i = -2 by ring]; norm_num
          · rw [show siteOf i + 2 - siteOf i = 2 by ring]; norm_num
          · rw [show siteOf i + 4 - siteOf i = 4 by ring]; norm_num
        have h2 : |a - j| ≤ 4 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
          rcases ha2 with rfl | rfl | rfl | rfl | rfl
          · rw [show j - 4 - j = -4 by ring]; norm_num
          · rw [show j - 2 - j = -2 by ring]; norm_num
          · simp
          · rw [show j + 2 - j = 2 by ring]; norm_num
          · rw [show j + 4 - j = 4 by ring]; norm_num
        have htri : |siteOf i - j| ≤ |a - siteOf i| + |a - j| := by
          have := abs_sub_le (siteOf i) a j; rw [abs_sub_comm (siteOf i) a] at this; exact this
        omega
      have hloc : ∀ (cfg : Fin (2 * l2 + 1) → Fin 4 × Fin 4) (a : ℤ),
          a ∈ ({siteOf i - 4, siteOf i - 2, siteOf i + 2, siteOf i + 4} : Finset ℤ) →
          (a ∈ mapChoice cfg ↔ a ∈ pickL4 (siteOf i) (cfg i).1 ∪ pickR4 (siteOf i) (cfg i).2) := by
        intro cfg a ha
        have hex : ∃ i' : Fin (2 * l2 + 1), siteOf i' = siteOf i := ⟨i, rfl⟩
        have hch_eq : Classical.choose hex = i := by
          have hs := Classical.choose_spec hex
          dsimp [siteOf] at hs; ext; omega
        constructor
        · intro hmem
          obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp hmem
          by_cases hji : j = siteOf i
          · subst hji
            simp only [hex, ↓reduceDIte, hch_eq] at haj
            rcases Finset.mem_union.mp haj with h12 | hR
            · rcases Finset.mem_union.mp h12 with hL | hC
              · exact Finset.mem_union_left _ hL
              · exfalso; rw [Finset.mem_singleton] at hC
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega
            · exact Finset.mem_union_right _ hR
          · exfalso
            have ha_in5 : a ∈ ({j - 4, j - 2, j, j + 2, j + 4} : Finset ℤ) := by
              split_ifs at haj with h
              · rcases Finset.mem_union.mp haj with h12 | hR
                · rcases Finset.mem_union.mp h12 with hL | hC
                  · have := hpickL_sub j _ hL; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
                  · simp [Finset.mem_singleton.mp hC]
                · have := hpickR_sub j _ hR; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
              · simp [Finset.mem_singleton.mp haj]
            exact Finset.disjoint_left.mp (hne_other j hj hji) ha ha_in5
        · intro hmem
          refine Finset.mem_biUnion.mpr ⟨siteOf i, hsite_mem i, ?_⟩
          simp only [hex, ↓reduceDIte, hch_eq]
          rcases Finset.mem_union.mp hmem with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
          · exact Finset.mem_union_right _ hR
      have hiff : ∀ a ∈ ({siteOf i - 4, siteOf i - 2, siteOf i + 2, siteOf i + 4} : Finset ℤ),
          a ∈ pickL4 (siteOf i) (cfg₁ i).1 ∪ pickR4 (siteOf i) (cfg₁ i).2 ↔
          a ∈ pickL4 (siteOf i) (cfg₂ i).1 ∪ pickR4 (siteOf i) (cfg₂ i).2 := by
        intro a ha
        rw [← hloc cfg₁ a ha, ← hloc cfg₂ a ha, hEq]
      have hL1 := hiff (siteOf i - 4) (by simp)
      have hL2 := hiff (siteOf i - 2) (by simp)
      have hR1 := hiff (siteOf i + 2) (by simp)
      have hR2 := hiff (siteOf i + 4) (by simp)
      rcases h1 : cfg₁ i with ⟨a₁, b₁⟩
      rcases h2 : cfg₂ i with ⟨a₂, b₂⟩
      rw [h1, h2] at hL1 hL2 hR1 hR2
      obtain ⟨ha_eq, hb_eq⟩ := pick4_pair_eq (siteOf i) a₁ a₂ b₁ b₂ hL1 hL2 hR1 hR2
      exact Prod.ext ha_eq hb_eq
    have hcard_dom : Fintype.card (Fin (2 * l2 + 1) → Fin 4 × Fin 4) = 16 ^ (2 * l2 + 1) := by
      simp [Fintype.card_prod]
    calc 16 ^ (2 * l2 + 1)
        = (Finset.univ : Finset (Fin (2 * l2 + 1) → Fin 4 × Fin 4)).card := by
          rw [Finset.card_univ, hcard_dom]
      _ = (Finset.univ.image mapChoice).card := (Finset.card_image_of_injective _ hmap_inj).symm
      _ ≤ (backpropAtLayer d 0).support.card :=
          Finset.card_le_card (fun T hT => by
            obtain ⟨cfg, _, rfl⟩ := Finset.mem_image.mp hT; exact hmap_mem cfg)
  -- Part (5): Exact local Pauli basis-cover lower bound b >= 3^(2*l2) > 3^(3^(d-4))!
  have h5_strict : 3 ^ (3 ^ (d - 4)) < 3 ^ (2 * l2) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    have hpow9 : 3 ^ (d - 2) = 9 * 3 ^ (d - 4) := by
      rw [show d - 2 = (d - 4) + 2 by omega, pow_add]; ring
    omega
  have h5_cover : ∀ Bases : Finset (ℤ → LocalBasis),
      (∀ T ∈ (backpropAtLayer d 0).support, ∃ B ∈ Bases, CompatibleWithBasis (inputPauliOfXSet T) B) →
      3 ^ (3 ^ (d - 4)) < 3 ^ (2 * l2) ∧ 3 ^ (2 * l2) ≤ Bases.card := by
    classical
    intro Bases hBases
    refine ⟨h5_strict, ?_⟩
    -- For each f : Fin (2 * l2) → Fin 3, construct T_f ∈ (backpropAtLayer d 0).support
    -- whose input Pauli on pair (ζ'_m, ζ'_m + 1) = (-9 l2 + 9m + 4, -9 l2 + 9m + 5) is
    -- (X, Z) if f m = 0, (Z, X) if f m = 1, (Y, Y) if f m = 2!
    let pairSite : Fin (2 * l2) → ℤ := fun m => -9 * (l2 : ℤ) + 9 * (m : ℤ) + 4
    let Tf : (Fin (2 * l2) → Fin 3) → Finset ℤ := fun f =>
      let L : ℤ → Finset ℤ := fun j =>
        if h : ∃ m : Fin (2 * l2), j = pairSite m + 5 then
          if f (Classical.choose h) = 1 ∨ f (Classical.choose h) = 2 then {j - 4} else ∅
        else ∅
      let R : ℤ → Finset ℤ := fun j =>
        if h : ∃ m : Fin (2 * l2), j = pairSite m - 4 then
          if f (Classical.choose h) = 0 ∨ f (Classical.choose h) = 2 then {j + 4} else ∅
        else ∅
      (hSet d 2).biUnion (fun j => L j ∪ {j} ∪ R j)
    have hTf_mem : ∀ f, Tf f ∈ (backpropAtLayer d 0).support := by
      intro f
      exact hChoice_in_O0 _ _
        (fun j _ => by split_ifs <;> simp)
        (fun j _ => by split_ifs <;> simp)
    -- Every element of Tf f satisfies q % 9 ∈ {0, 4, 5}!
    have hTf_mod9 : ∀ f q, q ∈ Tf f → q % 9 = 0 ∨ q % 9 = 4 ∨ q % 9 = 5 := by
      intro f q hq
      obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨r, rfl⟩ := hH2_on9 j hj
      rcases Finset.mem_union.mp hqj with h12 | hR
      · rcases Finset.mem_union.mp h12 with hL | hC
        · dsimp only at hL; split_ifs at hL
          · rw [Finset.mem_singleton.mp hL]; right; right; omega
          · simp at hL
          · simp at hL
        · rw [Finset.mem_singleton.mp hC]; left; omega
      · dsimp only at hR; split_ifs at hR
        · rw [Finset.mem_singleton.mp hR]; right; left; omega
        · simp at hR
        · simp at hR
    -- Exact membership of pairSite m and pairSite m + 1 in Tf f!
    have hTf_pair : ∀ f (m : Fin (2 * l2)),
        (pairSite m ∈ Tf f ↔ f m = 0 ∨ f m = 2) ∧
        (pairSite m + 1 ∈ Tf f ↔ f m = 1 ∨ f m = 2) ∧
        (pairSite m - 1 ∉ Tf f) ∧ (pairSite m + 2 ∉ Tf f) := by
      intro f m
      have hleft_site : pairSite m - 4 ∈ hSet d 2 := by
        apply hmid2_sub; rw [midSet, Finset.mem_image]
        exact ⟨-(l2 : ℤ) + (m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp [pairSite]; ring⟩
      have hright_site : pairSite m + 5 ∈ hSet d 2 := by
        apply hmid2_sub; rw [midSet, Finset.mem_image]
        exact ⟨-(l2 : ℤ) + (m : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp [pairSite]; ring⟩
      have hnot3 : pairSite m - 1 ∉ Tf f := by
        intro h; have hm := hTf_mod9 f _ h; dsimp [pairSite] at hm; omega
      have hnot6 : pairSite m + 2 ∉ Tf f := by
        intro h; have hm := hTf_mod9 f _ h; dsimp [pairSite] at hm; omega
      refine ⟨?_, ?_, hnot3, hnot6⟩
      · constructor
        · intro hmem
          obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hmem
          obtain ⟨r, rfl⟩ := hH2_on9 j hj
          rcases Finset.mem_union.mp hqj with h12 | hR
          · rcases Finset.mem_union.mp h12 with hL | hC
            · dsimp only at hL; split_ifs at hL
              · rw [Finset.mem_singleton] at hL; dsimp [pairSite] at hL; omega
              · simp at hL
              · simp at hL
            · rw [Finset.mem_singleton] at hC; dsimp [pairSite] at hC; omega
          · dsimp only at hR; split_ifs at hR with hex hcond
            · rw [Finset.mem_singleton] at hR
              have hch := Classical.choose_spec hex
              have hm_eq : Classical.choose hex = m := by
                ext; dsimp [pairSite] at hch hR; omega
              rwa [hm_eq] at hcond
            · simp at hR
            · simp at hR
        · intro hcond
          refine Finset.mem_biUnion.mpr ⟨pairSite m - 4, hleft_site, Finset.mem_union_right _ ?_⟩
          have hex : ∃ m' : Fin (2 * l2), pairSite m - 4 = pairSite m' - 4 := ⟨m, rfl⟩
          have hm_eq : Classical.choose hex = m := by
            have hch := Classical.choose_spec hex
            ext; dsimp [pairSite] at hch; omega
          simp only [hex, ↓reduceDIte, hm_eq, hcond, ↓reduceIte, Finset.mem_singleton]
          ring
      · constructor
        · intro hmem
          obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hmem
          obtain ⟨r, rfl⟩ := hH2_on9 j hj
          rcases Finset.mem_union.mp hqj with h12 | hR
          · rcases Finset.mem_union.mp h12 with hL | hC
            · dsimp only at hL; split_ifs at hL with hex hcond
              · rw [Finset.mem_singleton] at hL
                have hch := Classical.choose_spec hex
                have hm_eq : Classical.choose hex = m := by
                  ext; dsimp [pairSite] at hch hL; omega
                rwa [hm_eq] at hcond
              · simp at hL
              · simp at hL
            · rw [Finset.mem_singleton] at hC; dsimp [pairSite] at hC; omega
          · dsimp only at hR; split_ifs at hR
            · rw [Finset.mem_singleton] at hR; dsimp [pairSite] at hR; omega
            · simp at hR
            · simp at hR
        · intro hcond
          refine Finset.mem_biUnion.mpr ⟨pairSite m + 5, hright_site,
            Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
          have hex : ∃ m' : Fin (2 * l2), pairSite m + 5 = pairSite m' + 5 := ⟨m, rfl⟩
          have hm_eq : Classical.choose hex = m := by
            have hch := Classical.choose_spec hex
            ext; dsimp [pairSite] at hch; omega
          simp only [hex, ↓reduceDIte, hm_eq, hcond, ↓reduceIte, Finset.mem_singleton]
          ring
    -- Exact pair Pauli pattern on (pairSite m, pairSite m + 1):
    have hPauli_pair : ∀ f (m : Fin (2 * l2)),
        (inputPauliOfXSet (Tf f) (pairSite m), inputPauliOfXSet (Tf f) (pairSite m + 1)) =
        (LocalPauli.ofBasis (targetTwoQubitBasis (f m)).1,
         LocalPauli.ofBasis (targetTwoQubitBasis (f m)).2) := by
      intro f m
      obtain ⟨hp0, hp1, hnot3, hnot6⟩ := hTf_pair f m
      have hsub1 : pairSite m + 1 - 1 = pairSite m := by ring
      have hadd1 : pairSite m + 1 + 1 = pairSite m + 2 := by ring
      unfold inputPauliOfXSet
      rw [hsub1, hadd1]
      rcases hfm : f m with ⟨v, hv⟩
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with rfl | rfl | rfl
      · have h0 : pairSite m ∈ Tf f := hp0.mpr (Or.inl hfm)
        have h1 : pairSite m + 1 ∉ Tf f := by
          intro h; rcases hp1.mp h with hEq | hEq <;> rw [hfm] at hEq <;> cases hEq
        simp [h0, h1, hnot3, hnot6, targetTwoQubitBasis, LocalPauli.ofBasis]
      · have h0 : pairSite m ∉ Tf f := by
          intro h; rcases hp0.mp h with hEq | hEq <;> rw [hfm] at hEq <;> cases hEq
        have h1 : pairSite m + 1 ∈ Tf f := hp1.mpr (Or.inl hfm)
        simp [h0, h1, hnot3, hnot6, targetTwoQubitBasis, LocalPauli.ofBasis]
      · have h0 : pairSite m ∈ Tf f := hp0.mpr (Or.inr hfm)
        have h1 : pairSite m + 1 ∈ Tf f := hp1.mpr (Or.inr hfm)
        simp [h0, h1, hnot3, hnot6, targetTwoQubitBasis, LocalPauli.ofBasis]
    -- Choose a covering basis B_f ∈ Bases for each f, and prove f ↦ B_f is injective!
    let coverOf : (Fin (2 * l2) → Fin 3) → (ℤ → LocalBasis) :=
      fun f => Classical.choose (hBases (Tf f) (hTf_mem f))
    have hcover_mem : ∀ f, coverOf f ∈ Bases :=
      fun f => (Classical.choose_spec (hBases (Tf f) (hTf_mem f))).1
    have hcover_comp : ∀ f, CompatibleWithBasis (inputPauliOfXSet (Tf f)) (coverOf f) :=
      fun f => (Classical.choose_spec (hBases (Tf f) (hTf_mem f))).2
    have hofBasis_ne_I : ∀ b : LocalBasis, LocalPauli.ofBasis b ≠ LocalPauli.I := by
      intro b; cases b <;> decide
    have hofBasis_inj : Function.Injective LocalPauli.ofBasis := by
      intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> first | rfl | cases h
    have htarget_inj : Function.Injective targetTwoQubitBasis := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp [targetTwoQubitBasis] at h ⊢
    have hcover_inj : Function.Injective coverOf := by
      intro f₁ f₂ hEq
      funext m
      have h1 := hPauli_pair f₁ m
      have h2 := hPauli_pair f₂ m
      have hc1a := hcover_comp f₁ (pairSite m) (by rw [Prod.mk.inj h1 |>.1]; exact hofBasis_ne_I _)
      have hc1b := hcover_comp f₁ (pairSite m + 1) (by rw [Prod.mk.inj h1 |>.2]; exact hofBasis_ne_I _)
      have hc2a := hcover_comp f₂ (pairSite m) (by rw [Prod.mk.inj h2 |>.1]; exact hofBasis_ne_I _)
      have hc2b := hcover_comp f₂ (pairSite m + 1) (by rw [Prod.mk.inj h2 |>.2]; exact hofBasis_ne_I _)
      rw [Prod.mk.inj h1 |>.1] at hc1a
      rw [Prod.mk.inj h1 |>.2] at hc1b
      rw [Prod.mk.inj h2 |>.1] at hc2a
      rw [Prod.mk.inj h2 |>.2] at hc2b
      rw [hEq] at hc1a hc1b
      have hb1 : (targetTwoQubitBasis (f₁ m)).1 = (targetTwoQubitBasis (f₂ m)).1 :=
        hofBasis_inj (hc1a.trans hc2a.symm)
      have hb2 : (targetTwoQubitBasis (f₁ m)).2 = (targetTwoQubitBasis (f₂ m)).2 :=
        hofBasis_inj (hc1b.trans hc2b.symm)
      exact htarget_inj (Prod.ext hb1 hb2)
    have hcard_dom : Fintype.card (Fin (2 * l2) → Fin 3) = 3 ^ (2 * l2) := by
      simp
    calc 3 ^ (2 * l2)
        = (Finset.univ : Finset (Fin (2 * l2) → Fin 3)).card := by rw [Finset.card_univ, hcard_dom]
      _ = (Finset.univ.image coverOf).card := (Finset.card_image_of_injective _ hcover_inj).symm
      _ ≤ Bases.card := Finset.card_le_card (fun B hB => by
          obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB; exact hcover_mem f)
  exact ⟨h1, h2, h3, ⟨h4_strict, h4_card⟩, inputPauliOfXSet_injective, h5_cover⟩

/-! ## Part 2: Concrete Gate-Level Unitary Compilation for `ZXZ` & `ZXXXZ` QCNNs (Sec. VI, Apps. B & F) -/

/-- Single-qubit Pauli `Z_j` in the computational basis on `N` qubits. -/
def singleZ (N : ℕ) (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x => bitSign (x j)

/-- Single-qubit Pauli `X_j` in the computational basis on `N` qubits. -/
def singleX (N : ℕ) (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x => if y = Function.update x j (!x j) then 1 else 0

/-- Single-qubit Pauli `Y_j` in the computational basis on `N` qubits. -/
def singleY (N : ℕ) (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x =>
    if y = Function.update x j (!x j) then (if x j then -Complex.I else Complex.I) else 0

/-- Transversal Hadamard layer `H^{⊗ N}` mapping computational-basis vectors `|x⟩_Z` to
X-basis eigenstates `|x⟩_X`. -/
def hadamardLayer (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x =>
    (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) * ∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1

/-- Two-qubit controlled-Z gate `CZ_{a, b}` in the computational basis (Figs. 10 & 13). -/
def czGate (N : ℕ) (a b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x => if x a && x b then -1 else 1

/-- Two-qubit symmetric controlled-Y gate `C_y Y_{a, b} = (1/2)(I + Y_a + Y_b - Y_a Y_b)` (Fig. 13). -/
def cyYGate (N : ℕ) (a b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (1 + singleY N a + singleY N b - singleY N a * singleY N b)

/-- Controlled-Z gate `C_x Z_{c → t}` with control `c` in the X basis (Figs. 10 & 13). -/
def cxZGate (N : ℕ) (c t : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (1 + singleX N c) + ((1 / 2 : ℂ)) • ((1 - singleX N c) * singleZ N t)

/-- Controlled-controlled-Z gate `C_x C_x Z_{c₁, c₂ → t}` with controls in the X basis (Figs. 10 & 13). -/
def ccxZGate (N : ℕ) (c₁ c₂ t : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  1 + ((1 / 4 : ℂ)) • ((1 - singleX N c₁) * (1 - singleX N c₂) * (singleZ N t - 1))

/-- Controlled-Y gate `C_x Y_{c → t}` with control `c` in the X basis (Fig. 13). -/
def cxYGate (N : ℕ) (c t : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (1 + singleX N c) + ((1 / 2 : ℂ)) • ((1 - singleX N c) * singleY N t)

/-- Controlled-controlled-Y gate `C_x C_x Y_{c₁, c₂ → t}` with controls in the X basis (Fig. 13). -/
def ccxYGate (N : ℕ) (c₁ c₂ t : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  1 + ((1 / 4 : ℂ)) • ((1 - singleX N c₁) * (1 - singleX N c₂) * (singleY N t - 1))

/-- Controlled-controlled-X gate `C_x C_x X_{c₁, c₂ → t}` with controls in the X basis (Fig. 10b/c). -/
def ccxXGate (N : ℕ) (c₁ c₂ t : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  1 + ((1 / 4 : ℂ)) • ((1 - singleX N c₁) * (1 - singleX N c₂) * (singleX N t - 1))

/-- Two-qubit `SWAP_{a, b}` gate (Figs. 10c & 13a). -/
def swapGate (N : ℕ) (a b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x => if y = x ∘ Equiv.swap a b then 1 else 0

/-- Nearest-neighbor `CZ` layer `∏_{k=0}^{N-2} CZ_{k, k+1}` = `ZXZ` disentangler `U_N†` (Fig. 10). -/
def zxzDisentangler (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((List.finRange (N - 1)).map fun k =>
    czGate N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩).prod

/-- Nearest-neighbor `C_y Y` layer `∏_{k=0}^{N-2} C_y Y_{k, k+1}` (Fig. 13). -/
def cyYLayer (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((List.finRange (N - 1)).map fun k =>
    cyYGate N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩).prod

/-- Transversal `Z` layer `∏_{k=0}^{N-1} Z_k` (Fig. 13). -/
def zLayer (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((List.finRange N).map fun k => singleZ N k).prod

/-- Concrete gate-level `ZXXXZ` disentangling unitary `Ũ_N† = (∏ Z_k)(∏ C_y Y_{k,k+1})(∏ CZ_{k,k+1})`
(Fig. 13 & Appendix F). -/
def zxxxzDisentangler (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  zLayer N * cyYLayer N * zxzDisentangler N

/-- Concrete gate-level `QEC^Z` majority pooling circuit on triple `(a, b, c)` (Figs. 10c & 13). -/
def qecZMajCircuit (N : ℕ) (a b c : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ccxZGate N a c b * cxZGate N b a * cxZGate N b c

/-- Concrete gate-level `ZXZ` `QEC^X` pooling circuit (Fig. 10b/c) on 7 qubits
`(i₀, i₁, i₂, i₃, i₄, i₅, i₆) = (j-4, j-2, j-1, j, j+1, j+2, j+4)` with target `i₃ = j`. -/
def qecXZXZCircuit (N : ℕ) (i₀ i₁ i₂ i₃ i₄ i₅ i₆ : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  cxZGate N i₁ i₃ * cxZGate N i₅ i₃ * ccxXGate N i₂ i₄ i₃ *
    ccxZGate N i₅ i₆ i₃ * ccxZGate N i₀ i₁ i₃

/-- Concrete gate-level `ZXXXZ` `QEC^C` pooling circuit (Fig. 13b) on 5 qubits
`(i₀, i₁, i₂, i₃, i₄) = (j-4, j-2, j, j+2, j+4)` with target `i₂ = j`. -/
def qecCZXXXZCircuit (N : ℕ) (i₀ i₁ i₂ i₃ i₄ : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  cxYGate N i₁ i₂ * cxYGate N i₃ i₂ * ccxYGate N i₃ i₄ i₂ * ccxYGate N i₀ i₁ i₂

/-- Concrete gate-level `ZXXXZ` `QEC^X` pooling circuit (Fig. 13a) on 7 qubits
`(i₀, i₁, i₂, i₃, i₄, i₅, i₆) = (j-8, j-4, j-2, j, j+2, j+4, j+8)` with target `i₃ = j`
and 3-qubit block swaps `SWAP(i₁, i₂)` and `SWAP(i₄, i₅)`. -/
def qecXZXXXZCircuit (N : ℕ) (i₀ i₁ i₂ i₃ i₄ i₅ i₆ : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  cxYGate N i₂ i₃ * cxYGate N i₄ i₃ * swapGate N i₁ i₂ * swapGate N i₄ i₅ *
    ccxYGate N i₅ i₆ i₃ * ccxYGate N i₀ i₁ i₃

/-- Alternating-site Pauli-`X` chain `G^{(0)}_{j, j+2r} = ∏_{m=0}^r X_{j+2m}` on `N` qubits. -/
def xEvenChain (N j : ℕ) : (r : ℕ) → (j + 2 * r < N) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  | 0, h => singleX N ⟨j, h⟩
  | r + 1, h => xEvenChain N j r (by omega) * singleX N ⟨j + 2 * (r + 1), h⟩

/-- Exact 16-term Eq. (G3) multi-qubit matrix sum in `{X_a, X_b, X_c, X_d, X_e}`. -/
def eqG3MatrixSum (N : ℕ) (a b c d e : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let Xa := singleX N a; let Xb := singleX N b; let Xc := singleX N c
  let Xd := singleX N d; let Xe := singleX N e
  ((1 / 4 : ℂ)) •
    ((Xc + Xc * Xd + Xc * Xd * Xe + Xb * Xc + Xb * Xc * Xd + Xb * Xc * Xd * Xe +
      Xa * Xb * Xc + Xa * Xb * Xc * Xd + Xa * Xb * Xc * Xd * Xe) -
     (Xc * Xe + Xb * Xc * Xe + Xa * Xb * Xc * Xe) -
     (Xa * Xc + Xa * Xc * Xd + Xa * Xc * Xd * Xe) +
     Xa * Xc * Xe)

/-- Tripled Z-syndrome effective single-site error probability `q_3(p) = 3 p (1 - p)^2 + p^3`
induced by `Ũ_N† Z_j Ũ_N = Y_{j-1} Z_j Y_{j+1}` (Appendix F, p. 18). -/
def tripledSyndromeProb (p : ℝ) : ℝ := 3 * p * (1 - p) ^ 2 + p ^ 3

/-- Boolean postprocessing map of the `ZXXXZ` `QEC^X` layer (Fig. 13a, step 4). -/
def qecXZXXXZBool (x : ℤ → Bool) (j : ℤ) : Bool :=
  gXBool (x (j - 8)) (x (j - 4)) (x j) (x (j + 4)) (x (j + 8))

/-- Boolean postprocessing map of the `ZXXXZ` `QEC^C` layer (Fig. 13b, step 2). -/
def qecCZXXXZBool (x : ℤ → Bool) (j : ℤ) : Bool :=
  gXBool (x (j - 4)) (x (j - 2)) (x j) (x (j + 2)) (x (j + 4))

/-! ### Private Helpers for Multi-Qubit Pauli Algebra, Hadamard Conjugation, and Monomial Unitaries -/

private lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

private lemma bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

private lemma bitSign_star (b : Bool) : star (bitSign b) = bitSign b := by
  cases b <;> simp [bitSign]

private lemma update_flip_invol {N : ℕ} (x : Fin N → Bool) (j : Fin N) :
    Function.update (Function.update x j (!x j)) j (!Function.update x j (!x j) j) = x := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update, h]

private lemma eq_update_flip_iff {N : ℕ} (x y : Fin N → Bool) (j : Fin N) :
    y = Function.update x j (!x j) ↔ x = Function.update y j (!y j) := by
  constructor <;> (intro h; subst h; exact (update_flip_invol _ j).symm)

private lemma singleZ_conjTranspose (N : ℕ) (j : Fin N) : (singleZ N j)ᴴ = singleZ N j := by
  ext y x; unfold singleZ
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp [bitSign_star]
  · simp [h, Ne.symm h]

private lemma singleX_conjTranspose (N : ℕ) (j : Fin N) : (singleX N j)ᴴ = singleX N j := by
  ext y x; unfold singleX
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : y = Function.update x j (!x j)
  · have h' := (eq_update_flip_iff x y j).mp h
    simp only [eq_true h', eq_true h, ↓reduceIte, star_one]
  · have h' : x ≠ Function.update y j (!y j) := fun hc => h ((eq_update_flip_iff x y j).mpr hc)
    simp only [eq_false h', eq_false h, ↓reduceIte, star_zero]

private lemma singleY_conjTranspose (N : ℕ) (j : Fin N) : (singleY N j)ᴴ = singleY N j := by
  ext y x; unfold singleY
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : y = Function.update x j (!x j)
  · have h' := (eq_update_flip_iff x y j).mp h
    have hyj : y j = !x j := by rw [h]; simp
    simp only [eq_true h', eq_true h, ↓reduceIte]
    rw [hyj]
    cases x j <;> simp
  · have h' : x ≠ Function.update y j (!y j) := fun hc => h ((eq_update_flip_iff x y j).mpr hc)
    simp only [eq_false h', eq_false h, ↓reduceIte, star_zero]

private lemma singleZ_mul_self (N : ℕ) (j : Fin N) : singleZ N j * singleZ N j = 1 := by
  ext y x; unfold singleZ
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply, bitSign_mul_self]

private lemma singleX_mul_self (N : ℕ) (j : Fin N) : singleX N j * singleX N j = 1 := by
  ext y x; unfold singleX
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update x j (!x j))]
  · rw [update_flip_invol]; simp
  · intro z _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma singleX_mul_singleZ (N : ℕ) (j : Fin N) :
    singleX N j * singleZ N j = (-Complex.I) • singleY N j := by
  ext y x; unfold singleX singleZ singleY
  rw [Matrix.mul_diagonal]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : y = Function.update x j (!x j)
  · simp only [h, ↓reduceIte, one_mul]
    cases x j <;> simp [bitSign]
  · simp [h]

private lemma singleZ_mul_singleX (N : ℕ) (j : Fin N) :
    singleZ N j * singleX N j = Complex.I • singleY N j := by
  ext y x; unfold singleX singleZ singleY
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : y = Function.update x j (!x j)
  · have hyj : y j = !x j := by rw [h]; simp
    simp only [eq_true h, ↓reduceIte, mul_one]
    rw [hyj]
    cases x j <;> simp [bitSign]
  · simp only [eq_false h, ↓reduceIte, mul_zero]

private lemma singleY_eq_I_mul_XZ (N : ℕ) (j : Fin N) :
    singleY N j = Complex.I • (singleX N j * singleZ N j) := by
  rw [singleX_mul_singleZ, smul_smul]; simp

private lemma singleZ_mul_singleX_anti (N : ℕ) (j : Fin N) :
    singleZ N j * singleX N j = -(singleX N j * singleZ N j) := by
  rw [singleZ_mul_singleX, singleX_mul_singleZ, neg_smul, neg_neg]

private lemma singleY_mul_self (N : ℕ) (j : Fin N) : singleY N j * singleY N j = 1 := by
  rw [singleY_eq_I_mul_XZ, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h1 : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc (singleZ N j), singleZ_mul_singleX_anti,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, singleZ_mul_self, Matrix.mul_one,
    singleX_mul_self]
  simp

private lemma singleX_mul_singleY (N : ℕ) (j : Fin N) :
    singleX N j * singleY N j = Complex.I • singleZ N j := by
  rw [singleY_eq_I_mul_XZ, mul_smul_comm, ← Matrix.mul_assoc, singleX_mul_self, Matrix.one_mul]

private lemma singleY_mul_singleX (N : ℕ) (j : Fin N) :
    singleY N j * singleX N j = (-Complex.I) • singleZ N j := by
  rw [singleY_eq_I_mul_XZ, smul_mul_assoc, Matrix.mul_assoc, singleZ_mul_singleX_anti,
    Matrix.mul_neg, ← Matrix.mul_assoc, singleX_mul_self, Matrix.one_mul, smul_neg, neg_smul]

private lemma singleZ_mul_singleY (N : ℕ) (j : Fin N) :
    singleZ N j * singleY N j = (-Complex.I) • singleX N j := by
  rw [singleY_eq_I_mul_XZ, mul_smul_comm, ← Matrix.mul_assoc, singleZ_mul_singleX_anti,
    Matrix.neg_mul, Matrix.mul_assoc, singleZ_mul_self, Matrix.mul_one, smul_neg, neg_smul]

private lemma singleY_mul_singleZ (N : ℕ) (j : Fin N) :
    singleY N j * singleZ N j = Complex.I • singleX N j := by
  rw [singleY_eq_I_mul_XZ, smul_mul_assoc, Matrix.mul_assoc, singleZ_mul_self, Matrix.mul_one]

private lemma singleY_mul_singleX_anti (N : ℕ) (j : Fin N) :
    singleY N j * singleX N j = -(singleX N j * singleY N j) := by
  rw [singleY_mul_singleX, singleX_mul_singleY, neg_smul]

private lemma singleY_mul_singleZ_anti (N : ℕ) (j : Fin N) :
    singleY N j * singleZ N j = -(singleZ N j * singleY N j) := by
  rw [singleY_mul_singleZ, singleZ_mul_singleY, neg_smul, neg_neg]

private lemma singleZ_comm (N : ℕ) (a b : Fin N) :
    singleZ N a * singleZ N b = singleZ N b * singleZ N a := by
  ext y x; unfold singleZ
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

private lemma singleX_singleZ_comm (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    singleX N a * singleZ N b = singleZ N b * singleX N a := by
  ext y x; unfold singleX singleZ
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply]
  split_ifs with h
  · have hyb : y b = x b := by rw [h]; exact Function.update_of_ne hab.symm _ _
    rw [hyb]; ring
  · simp

private lemma singleX_comm (N : ℕ) (a b : Fin N) :
    singleX N a * singleX N b = singleX N b * singleX N a := by
  by_cases hab : a = b
  · subst hab; rfl
  · ext y x; unfold singleX
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (Function.update x b (!x b)),
        Finset.sum_eq_single (Function.update x a (!x a))]
    · have hupd : Function.update (Function.update x b (!x b)) a
            (!(Function.update x b (!x b) a)) =
          Function.update (Function.update x a (!x a)) b
            (!(Function.update x a (!x a) b)) := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [Function.update, hab]
        · by_cases hib : i = b
          · subst hib; simp [Function.update, hia]
          · simp [Function.update, hia, hib]
      simp [hupd]
    · intro z _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro z _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma singleY_singleX_comm (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    singleY N a * singleX N b = singleX N b * singleY N a := by
  rw [singleY_eq_I_mul_XZ, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Matrix.mul_assoc, ← singleX_singleZ_comm N hab.symm, ← Matrix.mul_assoc,
    singleX_comm N a b, Matrix.mul_assoc]

private lemma singleY_singleZ_comm (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    singleY N a * singleZ N b = singleZ N b * singleY N a := by
  rw [singleY_eq_I_mul_XZ, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Matrix.mul_assoc, singleZ_comm N a b, ← Matrix.mul_assoc,
    singleX_singleZ_comm N hab, Matrix.mul_assoc]

private lemma singleY_comm (N : ℕ) (a b : Fin N) :
    singleY N a * singleY N b = singleY N b * singleY N a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [singleY_eq_I_mul_XZ N b, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, singleY_singleX_comm N hab, Matrix.mul_assoc,
      singleY_singleZ_comm N hab, ← Matrix.mul_assoc]

/-! ### Abstract Symmetric Controlled-Gate & Commuting Layer Helpers -/

private lemma sym_ctrl_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A) :
    let P := ((1 / 2 : ℂ)) • (1 + A + B - A * B)
    P * P = 1 := by
  intro P; dsimp only [P]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hBA : B * A = A * B := hAB.symm
  have hAAB : A * (A * B) = B := by rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
  have hBAB : B * (A * B) = A := by rw [← Matrix.mul_assoc, hBA, Matrix.mul_assoc, hB2, Matrix.mul_one]
  have hABA : (A * B) * A = B := by rw [Matrix.mul_assoc, hBA, ← Matrix.mul_assoc, hA2, Matrix.one_mul]
  have hABB : (A * B) * B = A := by rw [Matrix.mul_assoc, hB2, Matrix.mul_one]
  have hAB2 : (A * B) * (A * B) = 1 := by rw [← Matrix.mul_assoc, hABA, hB2]
  have hexp : (1 + A + B - A * B) * (1 + A + B - A * B) = (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
    have h1 : (1 + A + B - A * B) * (1 + A + B - A * B) =
        1 + A + B - A * B +
        (A + A * A + A * B - A * (A * B)) +
        (B + B * A + B * B - B * (A * B)) -
        (A * B + (A * B) * A + (A * B) * B - (A * B) * (A * B)) := by
      noncomm_ring
    rw [h1, hA2, hB2, hBA, hAAB, hBAB, hABA, hABB, hAB2]
    ext y x; simp; ring
  rw [hexp, smul_smul]; norm_num

private lemma sym_ctrl_conj_anti {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B W : Matrix ι ι ℂ) (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A)
    (hAW : A * W = -(W * A)) (hBW : B * W = W * B) :
    let P := ((1 / 2 : ℂ)) • (1 + A + B - A * B)
    P * W * P = W * B := by
  intro P; dsimp only [P]
  have hPW : (1 + A + B - A * B) * W = W * (1 - A + B + A * B) := by
    have hABW : A * B * W = -(W * (A * B)) := by
      rw [Matrix.mul_assoc, hBW, ← Matrix.mul_assoc, hAW, Matrix.neg_mul, Matrix.mul_assoc]
    calc (1 + A + B - A * B) * W
        = W + A * W + B * W - A * B * W := by noncomm_ring
      _ = W + (-(W * A)) + W * B - (-(W * (A * B))) := by rw [hAW, hBW, hABW]
      _ = W * (1 - A + B + A * B) := by noncomm_ring
  rw [smul_mul_assoc, hPW, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
  have hBA : B * A = A * B := hAB.symm
  have hAAB : A * (A * B) = B := by rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
  have hBAB : B * (A * B) = A := by rw [← Matrix.mul_assoc, hBA, Matrix.mul_assoc, hB2, Matrix.mul_one]
  have hABA : (A * B) * A = B := by rw [Matrix.mul_assoc, hBA, ← Matrix.mul_assoc, hA2, Matrix.one_mul]
  have hABB : (A * B) * B = A := by rw [Matrix.mul_assoc, hB2, Matrix.mul_one]
  have hAB2 : (A * B) * (A * B) = 1 := by rw [← Matrix.mul_assoc, hABA, hB2]
  have hprod : (1 - A + B + A * B) * (1 + A + B - A * B) = (4 : ℂ) • B := by
    have h1 : (1 - A + B + A * B) * (1 + A + B - A * B) =
        1 + A + B - A * B -
        (A + A * A + A * B - A * (A * B)) +
        (B + B * A + B * B - B * (A * B)) +
        (A * B + (A * B) * A + (A * B) * B - (A * B) * (A * B)) := by
      noncomm_ring
    rw [h1, hA2, hB2, hBA, hAAB, hBAB, hABA, hABB, hAB2]
    ext y x; simp; ring
  rw [hprod, mul_smul_comm, smul_smul]; norm_num

private lemma czGate_eq_formula (N : ℕ) (a b : Fin N) :
    czGate N a b = ((1 / 2 : ℂ)) • (1 + singleZ N a + singleZ N b - singleZ N a * singleZ N b) := by
  ext y x; unfold czGate singleZ
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h; simp only [↓reduceIte]
    cases y a <;> cases y b <;> norm_num [bitSign]
  · simp [h]

private lemma czGate_conjTranspose (N : ℕ) (a b : Fin N) : (czGate N a b)ᴴ = czGate N a b := by
  ext y x; unfold czGate
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; cases x a <;> cases x b <;> simp
  · simp [h, Ne.symm h]

private lemma czGate_mul_self (N : ℕ) (a b : Fin N) : czGate N a b * czGate N a b = 1 := by
  rw [czGate_eq_formula]
  exact sym_ctrl_mul_self _ _ (singleZ_mul_self N a) (singleZ_mul_self N b) (singleZ_comm N a b)

private lemma czGate_comm (N : ℕ) (a b c d : Fin N) :
    czGate N a b * czGate N c d = czGate N c d * czGate N a b := by
  ext y x; unfold czGate
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

private lemma czGate_comm_singleZ (N : ℕ) (a b k : Fin N) :
    czGate N a b * singleZ N k = singleZ N k * czGate N a b := by
  ext y x; unfold czGate singleZ
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

private lemma czGate_comm_singleX (N : ℕ) {a b k : Fin N} (ha : a ≠ k) (hb : b ≠ k) :
    czGate N a b * singleX N k = singleX N k * czGate N a b := by
  rw [czGate_eq_formula, smul_mul_assoc, mul_smul_comm]
  congr 1
  have h1 : singleZ N a * singleX N k = singleX N k * singleZ N a := (singleX_singleZ_comm N ha.symm).symm
  have h2 : singleZ N b * singleX N k = singleX N k * singleZ N b := (singleX_singleZ_comm N hb.symm).symm
  calc (1 + singleZ N a + singleZ N b - singleZ N a * singleZ N b) * singleX N k
      = singleX N k + singleZ N a * singleX N k + singleZ N b * singleX N k -
          singleZ N a * (singleZ N b * singleX N k) := by noncomm_ring
    _ = singleX N k + singleX N k * singleZ N a + singleX N k * singleZ N b -
          singleZ N a * (singleX N k * singleZ N b) := by rw [h1, h2]
    _ = singleX N k + singleX N k * singleZ N a + singleX N k * singleZ N b -
          (singleZ N a * singleX N k) * singleZ N b := by rw [Matrix.mul_assoc]
    _ = singleX N k * (1 + singleZ N a + singleZ N b - singleZ N a * singleZ N b) := by
          rw [h1]; noncomm_ring

private lemma czGate_conj_singleX_left (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    czGate N a b * singleX N a * czGate N a b = singleX N a * singleZ N b := by
  rw [czGate_eq_formula]
  exact sym_ctrl_conj_anti (singleZ N a) (singleZ N b) (singleX N a)
    (singleZ_mul_self N a) (singleZ_mul_self N b) (singleZ_comm N a b)
    (singleZ_mul_singleX_anti N a) (singleX_singleZ_comm N hab).symm

private lemma czGate_conj_singleX_right (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    czGate N a b * singleX N b * czGate N a b = singleX N b * singleZ N a := by
  have hsym : czGate N a b = czGate N b a := by
    ext y x; unfold czGate; simp [Bool.and_comm]
  rw [hsym]
  exact czGate_conj_singleX_left N hab.symm

private lemma cyYGate_conjTranspose (N : ℕ) (a b : Fin N) :
    (cyYGate N a b)ᴴ = cyYGate N a b := by
  unfold cyYGate
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, singleY_conjTranspose, singleY_comm N b a]
  congr 1; norm_num

private lemma cyYGate_mul_self (N : ℕ) (a b : Fin N) :
    cyYGate N a b * cyYGate N a b = 1 := by
  unfold cyYGate
  exact sym_ctrl_mul_self _ _ (singleY_mul_self N a) (singleY_mul_self N b) (singleY_comm N a b)

private lemma cyYGate_comm_singleY (N : ℕ) (a b k : Fin N) :
    cyYGate N a b * singleY N k = singleY N k * cyYGate N a b := by
  unfold cyYGate
  rw [smul_mul_assoc, mul_smul_comm]; congr 1
  calc (1 + singleY N a + singleY N b - singleY N a * singleY N b) * singleY N k
      = singleY N k + singleY N a * singleY N k + singleY N b * singleY N k -
          singleY N a * (singleY N b * singleY N k) := by noncomm_ring
    _ = singleY N k + singleY N k * singleY N a + singleY N k * singleY N b -
          (singleY N k * singleY N a) * singleY N b := by
            rw [singleY_comm N b k, ← Matrix.mul_assoc (singleY N a) (singleY N k),
              singleY_comm N a k]
    _ = singleY N k * (1 + singleY N a + singleY N b - singleY N a * singleY N b) := by
          noncomm_ring

private lemma cyYGate_comm (N : ℕ) (a b c d : Fin N) :
    cyYGate N a b * cyYGate N c d = cyYGate N c d * cyYGate N a b := by
  unfold cyYGate
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]; congr 2
  let Q := 1 + singleY N c + singleY N d - singleY N c * singleY N d
  have hc : ∀ k, singleY N k * Q = Q * singleY N k := by
    intro k
    have h := cyYGate_comm_singleY N c d k
    unfold cyYGate at h
    rw [smul_mul_assoc, mul_smul_comm] at h
    have h2 : ((1 / 2 : ℂ)) ≠ 0 := by norm_num
    exact (smul_right_injective _ h2 h).symm
  change (1 + singleY N a + singleY N b - singleY N a * singleY N b) * Q =
    Q * (1 + singleY N a + singleY N b - singleY N a * singleY N b)
  calc (1 + singleY N a + singleY N b - singleY N a * singleY N b) * Q
      = Q + singleY N a * Q + singleY N b * Q - singleY N a * (singleY N b * Q) := by noncomm_ring
    _ = Q + Q * singleY N a + Q * singleY N b - (Q * singleY N a) * singleY N b := by
          rw [hc b, ← Matrix.mul_assoc (singleY N a) Q, hc a]
    _ = Q * (1 + singleY N a + singleY N b - singleY N a * singleY N b) := by
          noncomm_ring

private lemma cyYGate_comm_singleX (N : ℕ) {a b k : Fin N} (ha : a ≠ k) (hb : b ≠ k) :
    cyYGate N a b * singleX N k = singleX N k * cyYGate N a b := by
  unfold cyYGate
  rw [smul_mul_assoc, mul_smul_comm]; congr 1
  have h1 := singleY_singleX_comm N ha
  have h2 := singleY_singleX_comm N hb
  calc (1 + singleY N a + singleY N b - singleY N a * singleY N b) * singleX N k
      = singleX N k + singleY N a * singleX N k + singleY N b * singleX N k -
          singleY N a * (singleY N b * singleX N k) := by noncomm_ring
    _ = singleX N k + singleX N k * singleY N a + singleX N k * singleY N b -
          (singleX N k * singleY N a) * singleY N b := by
            rw [h2, ← Matrix.mul_assoc (singleY N a) (singleX N k), h1]
    _ = singleX N k * (1 + singleY N a + singleY N b - singleY N a * singleY N b) := by
          noncomm_ring

private lemma cyYGate_comm_singleZ (N : ℕ) {a b k : Fin N} (ha : a ≠ k) (hb : b ≠ k) :
    cyYGate N a b * singleZ N k = singleZ N k * cyYGate N a b := by
  unfold cyYGate
  rw [smul_mul_assoc, mul_smul_comm]; congr 1
  have h1 := singleY_singleZ_comm N ha
  have h2 := singleY_singleZ_comm N hb
  calc (1 + singleY N a + singleY N b - singleY N a * singleY N b) * singleZ N k
      = singleZ N k + singleY N a * singleZ N k + singleY N b * singleZ N k -
          singleY N a * (singleY N b * singleZ N k) := by noncomm_ring
    _ = singleZ N k + singleZ N k * singleY N a + singleZ N k * singleY N b -
          (singleZ N k * singleY N a) * singleY N b := by
            rw [h2, ← Matrix.mul_assoc (singleY N a) (singleZ N k), h1]
    _ = singleZ N k * (1 + singleY N a + singleY N b - singleY N a * singleY N b) := by
          noncomm_ring

private lemma cyYGate_conj_singleX_left (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    cyYGate N a b * singleX N a * cyYGate N a b = singleX N a * singleY N b := by
  unfold cyYGate
  exact sym_ctrl_conj_anti (singleY N a) (singleY N b) (singleX N a)
    (singleY_mul_self N a) (singleY_mul_self N b) (singleY_comm N a b)
    (singleY_mul_singleX_anti N a) (singleY_singleX_comm N hab.symm)

private lemma cyYGate_conj_singleX_right (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    cyYGate N a b * singleX N b * cyYGate N a b = singleX N b * singleY N a := by
  have hsym : cyYGate N a b = cyYGate N b a := by
    unfold cyYGate; rw [add_right_comm (1 : Matrix _ _ ℂ), singleY_comm N a b]
  rw [hsym]
  exact cyYGate_conj_singleX_left N hab.symm

private lemma cyYGate_conj_singleZ_left (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    cyYGate N a b * singleZ N a * cyYGate N a b = singleZ N a * singleY N b := by
  unfold cyYGate
  exact sym_ctrl_conj_anti (singleY N a) (singleY N b) (singleZ N a)
    (singleY_mul_self N a) (singleY_mul_self N b) (singleY_comm N a b)
    (singleY_mul_singleZ_anti N a) (singleY_singleZ_comm N hab.symm)

private lemma cyYGate_conj_singleZ_right (N : ℕ) {a b : Fin N} (hab : a ≠ b) :
    cyYGate N a b * singleZ N b * cyYGate N a b = singleZ N b * singleY N a := by
  have hsym : cyYGate N a b = cyYGate N b a := by
    unfold cyYGate; rw [add_right_comm (1 : Matrix _ _ ℂ), singleY_comm N a b]
  rw [hsym]
  exact cyYGate_conj_singleZ_left N hab.symm

/-! ### Commuting Involutive Gate-Layer Conjugation Lemmas -/

private lemma comm_layer_comm_elem {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (hcomm : ∀ a b, f a * f b = f b * f a)
    (L : List α) (a : α) :
    f a * (L.map f).prod = (L.map f).prod * f a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← Matrix.mul_assoc, hcomm a x, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private lemma comm_layer_conjTranspose {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (hherm : ∀ a, (f a)ᴴ = f a)
    (hcomm : ∀ a b, f a * f b = f b * f a) (L : List α) :
    ((L.map f).prod)ᴴ = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, ih, hherm]
    exact (comm_layer_comm_elem f hcomm xs x).symm

private lemma comm_layer_mul_self {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (hsq : ∀ a, f a * f a = 1)
    (hcomm : ∀ a b, f a * f b = f b * f a) (L : List α) :
    (L.map f).prod * (L.map f).prod = 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    calc f x * (xs.map f).prod * (f x * (xs.map f).prod)
        = f x * ((xs.map f).prod * f x) * (xs.map f).prod := by simp only [Matrix.mul_assoc]
      _ = f x * (f x * (xs.map f).prod) * (xs.map f).prod := by
            rw [comm_layer_comm_elem f hcomm xs x]
      _ = (f x * f x) * ((xs.map f).prod * (xs.map f).prod) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hsq x, ih, Matrix.one_mul]

private lemma comm_layer_conj_of_comm {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (hsq : ∀ a, f a * f a = 1)
    (hcomm : ∀ a b, f a * f b = f b * f a) (L : List α) (A : Matrix ι ι ℂ)
    (hA : ∀ a ∈ L, f a * A = A * f a) :
    (L.map f).prod * A * (L.map f).prod = A := by
  have hcommP : (L.map f).prod * A = A * (L.map f).prod := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ih (fun a ha => hA a (List.mem_cons_of_mem x ha)),
        ← Matrix.mul_assoc, hA x List.mem_cons_self, Matrix.mul_assoc]
  rw [hcommP, Matrix.mul_assoc, comm_layer_mul_self f hsq hcomm L, Matrix.mul_one]

private lemma comm_layer_pull_front {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (hcomm : ∀ a b, f a * f b = f b * f a)
    (L₁ L₂ : List α) (a₀ : α) :
    ((L₁ ++ a₀ :: L₂).map f).prod = f a₀ * ((L₁ ++ L₂).map f).prod := by
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← Matrix.mul_assoc, ← comm_layer_comm_elem f hcomm L₁ a₀, Matrix.mul_assoc]

private lemma comm_layer_conj_one {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (hsq : ∀ a, f a * f a = 1)
    (hcomm : ∀ a b, f a * f b = f b * f a) (L : List α) (hnd : L.Nodup)
    (a₀ : α) (ha₀ : a₀ ∈ L) (A : Matrix ι ι ℂ)
    (hA : ∀ a ∈ L, a ≠ a₀ → f a * A = A * f a) :
    (L.map f).prod * A * (L.map f).prod = f a₀ * A * f a₀ := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem ha₀
  have hnd' : a₀ ∉ L₁ ∧ a₀ ∉ L₂ := by
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨_, hnd2, hdisj⟩
    rw [List.nodup_cons] at hnd2
    exact ⟨fun h => hdisj a₀ h a₀ List.mem_cons_self rfl, hnd2.1⟩
  rw [comm_layer_pull_front f hcomm L₁ L₂ a₀]
  have hcommRest : ((L₁ ++ L₂).map f).prod * A * ((L₁ ++ L₂).map f).prod = A := by
    apply comm_layer_conj_of_comm f hsq hcomm (L₁ ++ L₂) A
    intro a ha
    have hne : a ≠ a₀ := by
      intro heq; subst heq
      rcases List.mem_append.mp ha with h1 | h2
      · exact hnd'.1 h1
      · exact hnd'.2 h2
    have hamem : a ∈ L₁ ++ a₀ :: L₂ := by
      rcases List.mem_append.mp ha with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem a₀ h2)
    exact hA a hamem hne
  calc f a₀ * ((L₁ ++ L₂).map f).prod * A * (f a₀ * ((L₁ ++ L₂).map f).prod)
      = f a₀ * ((L₁ ++ L₂).map f).prod * A * (((L₁ ++ L₂).map f).prod * f a₀) := by
          rw [comm_layer_comm_elem f hcomm (L₁ ++ L₂) a₀]
    _ = f a₀ * (((L₁ ++ L₂).map f).prod * A * ((L₁ ++ L₂).map f).prod) * f a₀ := by
          simp only [Matrix.mul_assoc]
    _ = f a₀ * A * f a₀ := by rw [hcommRest]

private lemma comm_layer_conj_two {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (hsq : ∀ a, f a * f a = 1)
    (hcomm : ∀ a b, f a * f b = f b * f a) (L : List α) (hnd : L.Nodup)
    (a₁ a₂ : α) (hne : a₁ ≠ a₂) (ha₁ : a₁ ∈ L) (ha₂ : a₂ ∈ L) (A : Matrix ι ι ℂ)
    (hA : ∀ a ∈ L, a ≠ a₁ → a ≠ a₂ → f a * A = A * f a) :
    (L.map f).prod * A * (L.map f).prod = f a₁ * (f a₂ * A * f a₂) * f a₁ := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem ha₁
  have hnd_sub : (L₁ ++ L₂).Nodup ∧ a₁ ∉ L₁ ∧ a₁ ∉ L₂ := by
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨hnd1, hnd2, hdisj⟩
    rw [List.nodup_cons] at hnd2
    refine ⟨?_, fun h => hdisj a₁ h a₁ List.mem_cons_self rfl, hnd2.1⟩
    rw [List.nodup_append]
    exact ⟨hnd1, hnd2.2, fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem a₁ hy)⟩
  have ha₂' : a₂ ∈ L₁ ++ L₂ := by
    rcases List.mem_append.mp ha₂ with h1 | h2
    · exact List.mem_append_left _ h1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hne rfl)
      · exact List.mem_append_right _ h2'
  rw [comm_layer_pull_front f hcomm L₁ L₂ a₁]
  have hinner : ((L₁ ++ L₂).map f).prod * A * ((L₁ ++ L₂).map f).prod = f a₂ * A * f a₂ := by
    apply comm_layer_conj_one f hsq hcomm (L₁ ++ L₂) hnd_sub.1 a₂ ha₂' A
    intro a ha hne2
    have hne1 : a ≠ a₁ := by
      intro heq; subst heq
      rcases List.mem_append.mp ha with h1 | h2
      · exact hnd_sub.2.1 h1
      · exact hnd_sub.2.2 h2
    have hamem : a ∈ L₁ ++ a₁ :: L₂ := by
      rcases List.mem_append.mp ha with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem a₁ h2)
    exact hA a hamem hne1 hne2
  calc f a₁ * ((L₁ ++ L₂).map f).prod * A * (f a₁ * ((L₁ ++ L₂).map f).prod)
      = f a₁ * ((L₁ ++ L₂).map f).prod * A * (((L₁ ++ L₂).map f).prod * f a₁) := by
          rw [comm_layer_comm_elem f hcomm (L₁ ++ L₂) a₁]
    _ = f a₁ * (((L₁ ++ L₂).map f).prod * A * ((L₁ ++ L₂).map f).prod) * f a₁ := by
          simp only [Matrix.mul_assoc]
    _ = f a₁ * (f a₂ * A * f a₂) * f a₁ := by rw [hinner]

/-! ### Hadamard Conjugation and Monomial X-Basis Unitary Composition -/

private lemma sum_bool_fun_prod {N : ℕ} (f : Fin N → Bool → ℂ) :
    ∑ z : Fin N → Bool, ∏ i : Fin N, f i (z i) = ∏ i : Fin N, (f i false + f i true) := by
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl; intro i _
  simp [add_comm]

private lemma inv_sqrt2_sq_complex :
    (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Complex.ofReal_mul, h]
  norm_num

private lemma hadamardLayer_conjTranspose (N : ℕ) :
    (hadamardLayer N)ᴴ = hadamardLayer N := by
  ext y x; unfold hadamardLayer
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_pow,
    Complex.star_def, Complex.conj_ofReal, map_prod]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  cases x i <;> cases y i <;> simp

private lemma hadamardLayer_mul_self (N : ℕ) :
    hadamardLayer N * hadamardLayer N = 1 := by
  ext y x; unfold hadamardLayer
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hfactor : ∀ z : Fin N → Bool,
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ∏ i : Fin N, if z i && y i then (-1 : ℂ) else 1) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ∏ i : Fin N, if x i && z i then (-1 : ℂ) else 1) =
      ((1 / 2 : ℂ) ^ N) * ∏ i : Fin N, if xor (x i) (y i) && z i then (-1 : ℂ) else 1 := by
    intro z
    have hpow : (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) * (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) =
        (1 / 2 : ℂ) ^ N := by
      rw [← mul_pow, inv_sqrt2_sq_complex]
    rw [mul_mul_mul_comm, hpow, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    cases x i <;> cases y i <;> cases z i <;> norm_num
  simp_rw [hfactor]
  rw [← Finset.mul_sum, sum_bool_fun_prod (fun i b => if xor (x i) (y i) && b then (-1 : ℂ) else 1)]
  have hpow2 : (1 / 2 : ℂ) ^ N = ∏ _ : Fin N, (1 / 2 : ℂ) := by simp
  rw [hpow2, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin N,
      (1 / 2 : ℂ) * ((if xor (x i) (y i) && false then (-1 : ℂ) else 1) +
        (if xor (x i) (y i) && true then (-1 : ℂ) else 1)) =
      if y i = x i then 1 else 0 := by
    intro i; cases x i <;> cases y i <;> norm_num
  simp_rw [hterm]
  by_cases hxy : y = x
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin N, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma hadamardLayer_conj_singleZ (N : ℕ) (j : Fin N) :
    hadamardLayer N * singleZ N j * hadamardLayer N = singleX N j := by
  ext y x; unfold hadamardLayer singleZ singleX
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.of_apply]
  have hfactor : ∀ z : Fin N → Bool,
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * (∏ i : Fin N, if z i && y i then (-1 : ℂ) else 1) *
        bitSign (z j)) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ∏ i : Fin N, if x i && z i then (-1 : ℂ) else 1) =
      ((1 / 2 : ℂ) ^ N) *
        ∏ i : Fin N, if xor (xor (x i) (y i)) (decide (i = j)) && z i then (-1 : ℂ) else 1 := by
    intro z
    have hpow : (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) * (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) =
        (1 / 2 : ℂ) ^ N := by
      rw [← mul_pow, inv_sqrt2_sq_complex]
    have hbit : bitSign (z j) = ∏ i : Fin N, if decide (i = j) && z i then (-1 : ℂ) else 1 := by
      rw [Finset.prod_eq_single j]
      · cases z j <;> simp [bitSign]
      · intro i _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N *
            (∏ i : Fin N, if z i && y i then (-1 : ℂ) else 1) * bitSign (z j)) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ∏ i : Fin N, if x i && z i then (-1 : ℂ) else 1)
        = ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) * (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N)) *
          ((∏ i : Fin N, if z i && y i then (-1 : ℂ) else 1) *
           (∏ i : Fin N, if decide (i = j) && z i then (-1 : ℂ) else 1) *
           (∏ i : Fin N, if x i && z i then (-1 : ℂ) else 1)) := by rw [hbit]; ring
      _ = ((1 / 2 : ℂ) ^ N) *
          ∏ i : Fin N, ((if z i && y i then (-1 : ℂ) else 1) *
            (if decide (i = j) && z i then (-1 : ℂ) else 1) *
            (if x i && z i then (-1 : ℂ) else 1)) := by
            rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = ((1 / 2 : ℂ) ^ N) *
          ∏ i : Fin N, if xor (xor (x i) (y i)) (decide (i = j)) && z i then (-1 : ℂ) else 1 := by
            congr 1; apply Finset.prod_congr rfl; intro i _
            cases x i <;> cases y i <;> cases z i <;> cases decide (i = j) <;> norm_num
  simp_rw [hfactor]
  rw [← Finset.mul_sum,
    sum_bool_fun_prod (fun i b => if xor (xor (x i) (y i)) (decide (i = j)) && b then (-1 : ℂ) else 1)]
  have hpow2 : (1 / 2 : ℂ) ^ N = ∏ _ : Fin N, (1 / 2 : ℂ) := by simp
  rw [hpow2, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin N,
      (1 / 2 : ℂ) * ((if xor (xor (x i) (y i)) (decide (i = j)) && false then (-1 : ℂ) else 1) +
        (if xor (xor (x i) (y i)) (decide (i = j)) && true then (-1 : ℂ) else 1)) =
      if y i = Function.update x j (!x j) i then 1 else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij; cases x i <;> cases y i <;>
        simp [Function.update] <;> norm_num
    · cases hxi : x i <;> cases y i <;>
        simp [Function.update, hij, hxi] <;> norm_num
  simp_rw [hterm]
  by_cases hy : y = Function.update x j (!x j)
  · subst hy; simp
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i : Fin N, y i ≠ Function.update x j (!x j) i := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma hadamardLayer_conj_singleX (N : ℕ) (j : Fin N) :
    hadamardLayer N * singleX N j * hadamardLayer N = singleZ N j := by
  rw [← hadamardLayer_conj_singleZ N j, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hadamardLayer_mul_self N, Matrix.one_mul, Matrix.mul_assoc, hadamardLayer_mul_self N,
    Matrix.mul_one]

private lemma hadamardLayer_conj_singleY (N : ℕ) (j : Fin N) :
    hadamardLayer N * singleY N j * hadamardLayer N = -singleY N j := by
  conv_lhs => rw [singleY_eq_I_mul_XZ N j]
  rw [mul_smul_comm, smul_mul_assoc]
  have h1 : hadamardLayer N * (singleX N j * singleZ N j) * hadamardLayer N =
      (hadamardLayer N * singleX N j * hadamardLayer N) *
      (hadamardLayer N * singleZ N j * hadamardLayer N) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (hadamardLayer N) (hadamardLayer N),
      hadamardLayer_mul_self N, Matrix.one_mul]
  rw [h1, hadamardLayer_conj_singleX, hadamardLayer_conj_singleZ, singleZ_mul_singleX,
    smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma hadamardLayer_conj_mul (N : ℕ) (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    hadamardLayer N * (A * B) * hadamardLayer N =
    (hadamardLayer N * A * hadamardLayer N) * (hadamardLayer N * B * hadamardLayer N) := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (hadamardLayer N) (hadamardLayer N),
    hadamardLayer_mul_self N, Matrix.one_mul]

private lemma monomialXUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₂ G₁ : ι → ι) (φ₂ φ₁ : ι → ℂ) :
    monomialXUnitary G₂ φ₂ * monomialXUnitary G₁ φ₁ =
    monomialXUnitary (G₂ ∘ G₁) (fun x => φ₂ (G₁ x) * φ₁ x) := by
  ext y x; unfold monomialXUnitary
  simp only [Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (G₁ x)]
  · by_cases hy : y = G₂ (G₁ x) <;> simp [hy]
  · intro z _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma monomialXUnitary_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ι) (hG : Function.Injective G) (φ : ι → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1) :
    (monomialXUnitary G φ)ᴴ * monomialXUnitary G φ = 1 ∧
    monomialXUnitary G φ * (monomialXUnitary G φ)ᴴ = 1 := by
  have hL : (monomialXUnitary G φ)ᴴ * monomialXUnitary G φ = 1 := by
    ext x₁ x₂; unfold monomialXUnitary
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (G x₁)]
    · by_cases hx : x₁ = x₂
      · subst hx; simpa using hφ x₁
      · have hne : G x₁ ≠ G x₂ := fun h => hx (hG h)
        simp [hx, hne]
    · intro y _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hR : monomialXUnitary G φ * (monomialXUnitary G φ)ᴴ = 1 := by
    have hsurj : Function.Surjective G := (Finite.injective_iff_bijective.mp hG).2
    ext y₁ y₂; unfold monomialXUnitary
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    obtain ⟨x₁, hx₁⟩ := hsurj y₁
    rw [Finset.sum_eq_single x₁]
    · by_cases hy : y₁ = y₂
      · subst hy; simp only [hx₁, ↓reduceIte]
        rw [mul_comm]; exact hφ x₁
      · simp [hy, hx₁, Ne.symm hy]
    · intro x _ hne
      have hneG : y₁ ≠ G x := fun h => hne (hG (hx₁.trans h).symm)
      simp [hneG]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  exact ⟨hL, hR⟩

private lemma monomialXUnitary_conj_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ι) (hG : Function.Injective G) (φ : ι → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1)
    (d : ι → ℂ) :
    (monomialXUnitary G φ)ᴴ * Matrix.diagonal d * monomialXUnitary G φ =
    Matrix.diagonal (fun x => d (G x)) := by
  ext x₁ x₂; unfold monomialXUnitary
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (G x₁)]
  · by_cases hx : x₁ = x₂
    · subst hx; simp only [↓reduceIte]
      calc star (φ x₁) * d (G x₁) * φ x₁ = (star (φ x₁) * φ x₁) * d (G x₁) := by ring
        _ = d (G x₁) := by rw [hφ x₁, one_mul]
    · have hne : G x₁ ≠ G x₂ := fun h => hx (hG h)
      simp [hx, hne]
  · intro y _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma hadamard_conj_cxZ (N : ℕ) {c t : Fin N} (hct : c ≠ t) :
    hadamardLayer N * cxZGate N c t * hadamardLayer N =
    monomialXUnitary (fun x => Function.update x t (xor (x t) (x c))) (fun _ => 1) := by
  unfold cxZGate
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [hadamardLayer_mul_self N, hadamardLayer_conj_singleX N c,
    hadamardLayer_conj_singleZ N t, hadamardLayer_conj_mul N,
    hadamardLayer_conj_singleX N c, hadamardLayer_conj_singleZ N t]
  ext y x; unfold singleZ singleX monomialXUnitary
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul]
  cases hxc : x c
  · have hupd : Function.update x t (xor (x t) false) = x := by
      funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte, hxc, bitSign]
      have hne : y ≠ Function.update y t (!y t) := by
        intro h; have := congrFun h t; simp at this
      simp [hne]; ring
    · simp only [hyx, ↓reduceIte]
      by_cases hyf : y = Function.update x t (!x t)
      · have hyc : y c = false := by rw [hyf, Function.update_of_ne hct]; exact hxc
        rw [hyc]; simp [hyf, bitSign]
      · simp [hyf]
  · have hupd : Function.update x t (xor (x t) true) = Function.update x t (!x t) := by
      funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    by_cases hyf : y = Function.update x t (!x t)
    · have hyc : y c = true := by rw [hyf, Function.update_of_ne hct]; exact hxc
      have hne : Function.update x t (!x t) ≠ x := by
        intro h; have := congrFun h t; simp at this
      rw [hyc, hyf]; simp [hne, bitSign]; norm_num
    · by_cases hyx : y = x
      · subst hyx; simp [hyf, hxc, bitSign]
      · simp [hyf, hyx]

private lemma hadamard_conj_ccxZ (N : ℕ) {c₁ c₂ t : Fin N}
    (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    hadamardLayer N * ccxZGate N c₁ c₂ t * hadamardLayer N =
    monomialXUnitary (fun x => Function.update x t (xor (x t) (x c₁ && x c₂))) (fun _ => 1) := by
  unfold ccxZGate
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hadamardLayer_mul_self N,
    mul_smul_comm, smul_mul_assoc, hadamardLayer_conj_mul N, hadamardLayer_conj_mul N]
  have hsub1 : hadamardLayer N * (1 - singleX N c₁) * hadamardLayer N = 1 - singleZ N c₁ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleX N c₁]
  have hsub2 : hadamardLayer N * (1 - singleX N c₂) * hadamardLayer N = 1 - singleZ N c₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleX N c₂]
  have hsub3 : hadamardLayer N * (singleZ N t - 1) * hadamardLayer N = singleX N t - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleZ N t]
  rw [hsub1, hsub2, hsub3]
  have hdiag : (1 - singleZ N c₁) * (1 - singleZ N c₂) =
      Matrix.diagonal (fun z => (1 - bitSign (z c₁)) * (1 - bitSign (z c₂))) := by
    ext y x; unfold singleZ
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : y = x <;> simp [h]
    · intro z _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hdiag]
  ext y x; unfold singleX monomialXUnitary
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hcond : (x c₁ && x c₂) = true
  · obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hcond
    have hupd : Function.update x t (xor (x t) (x c₁ && x c₂)) = Function.update x t (!x t) := by
      rw [hcond]; funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    by_cases hyf : y = Function.update x t (!x t)
    · have hy1 : y c₁ = true := by rw [hyf, Function.update_of_ne h1t]; exact hc1
      have hy2 : y c₂ = true := by rw [hyf, Function.update_of_ne h2t]; exact hc2
      have hne : Function.update x t (!x t) ≠ x := by
        intro h; have := congrFun h t; simp at this
      rw [hy1, hy2, hyf]; simp [hne, bitSign]; norm_num
    · by_cases hyx : y = x
      · subst hyx; simp [hyf, hc1, hc2, bitSign]; norm_num
      · simp [hyf, hyx]
  · have hfalse : (x c₁ && x c₂) = false := Bool.eq_false_iff.mpr hcond
    have hupd : Function.update x t (xor (x t) (x c₁ && x c₂)) = x := by
      rw [hfalse]; funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    have hzero : (1 - bitSign (x c₁)) * (1 - bitSign (x c₂)) = 0 := by
      cases h1 : x c₁ <;> cases h2 : x c₂ <;> simp [h1, h2] at hfalse <;> simp [bitSign]
    by_cases hyx : y = x
    · subst hyx; simp [hzero]
    · by_cases hyf : y = Function.update x t (!x t)
      · have hy1 : y c₁ = x c₁ := by rw [hyf, Function.update_of_ne h1t]
        have hy2 : y c₂ = x c₂ := by rw [hyf, Function.update_of_ne h2t]
        simp [hyx, hy1, hy2, hzero]
      · simp [hyx, hyf]

private lemma hadamard_conj_cxY (N : ℕ) {c t : Fin N} (hct : c ≠ t) :
    hadamardLayer N * cxYGate N c t * hadamardLayer N =
    monomialXUnitary (fun x => Function.update x t (xor (x t) (x c)))
      (fun x => if x c then (if x t then Complex.I else -Complex.I) else 1) := by
  unfold cxYGate
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one]
  rw [hadamardLayer_mul_self N, hadamardLayer_conj_singleX N c,
    hadamardLayer_conj_mul N, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    hadamardLayer_mul_self N, hadamardLayer_conj_singleX N c, hadamardLayer_conj_singleY N t]
  ext y x; unfold singleZ singleY monomialXUnitary
  rw [Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul]
  cases hxc : x c
  · have hupd : Function.update x t (xor (x t) false) = x := by
      funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    by_cases hyx : y = x
    · subst hyx
      have hne : y ≠ Function.update y t (!y t) := by
        intro h; have := congrFun h t; simp at this
      simp [hne, hxc, bitSign]; ring
    · by_cases hyf : y = Function.update x t (!x t)
      · have hyc : y c = false := by rw [hyf, Function.update_of_ne hct]; exact hxc
        rw [hyc]; simp [hyf, bitSign]
      · simp [hyx, hyf]
  · have hupd : Function.update x t (xor (x t) true) = Function.update x t (!x t) := by
      funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    by_cases hyf : y = Function.update x t (!x t)
    · have hyc : y c = true := by rw [hyf, Function.update_of_ne hct]; exact hxc
      have hne : Function.update x t (!x t) ≠ x := by
        intro h; have := congrFun h t; simp at this
      rw [hyc, hyf]; simp only [hne, ↓reduceIte, bitSign]
      cases x t <;> simp <;> ring
    · by_cases hyx : y = x
      · subst hyx; simp [hyf, hxc, bitSign]
      · simp [hyf, hyx]

private lemma hadamard_conj_ccxY (N : ℕ) {c₁ c₂ t : Fin N}
    (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    hadamardLayer N * ccxYGate N c₁ c₂ t * hadamardLayer N =
    monomialXUnitary (fun x => Function.update x t (xor (x t) (x c₁ && x c₂)))
      (fun x => if x c₁ && x c₂ then (if x t then Complex.I else -Complex.I) else 1) := by
  unfold ccxYGate
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hadamardLayer_mul_self N,
    mul_smul_comm, smul_mul_assoc, hadamardLayer_conj_mul N, hadamardLayer_conj_mul N]
  have hsub1 : hadamardLayer N * (1 - singleX N c₁) * hadamardLayer N = 1 - singleZ N c₁ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleX N c₁]
  have hsub2 : hadamardLayer N * (1 - singleX N c₂) * hadamardLayer N = 1 - singleZ N c₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleX N c₂]
  have hsub3 : hadamardLayer N * (singleY N t - 1) * hadamardLayer N = -singleY N t - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleY N t]
  rw [hsub1, hsub2, hsub3]
  have hdiag : (1 - singleZ N c₁) * (1 - singleZ N c₂) =
      Matrix.diagonal (fun z => (1 - bitSign (z c₁)) * (1 - bitSign (z c₂))) := by
    ext y x; unfold singleZ
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : y = x <;> simp [h]
    · intro z _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hdiag]
  ext y x; unfold singleY monomialXUnitary
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hcond : (x c₁ && x c₂) = true
  · obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hcond
    have hupd : Function.update x t (xor (x t) (x c₁ && x c₂)) = Function.update x t (!x t) := by
      rw [hcond]; funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    by_cases hyf : y = Function.update x t (!x t)
    · have hy1 : y c₁ = true := by rw [hyf, Function.update_of_ne h1t]; exact hc1
      have hy2 : y c₂ = true := by rw [hyf, Function.update_of_ne h2t]; exact hc2
      have hne : Function.update x t (!x t) ≠ x := by
        intro h; have := congrFun h t; simp at this
      rw [hy1, hy2, hyf]; simp only [hne, hcond, ↓reduceIte, bitSign]
      cases x t <;> simp <;> ring
    · by_cases hyx : y = x
      · subst hyx; simp [hyf, hc1, hc2, bitSign]; norm_num
      · simp [hyf, hyx]
  · have hfalse : (x c₁ && x c₂) = false := Bool.eq_false_iff.mpr hcond
    have hupd : Function.update x t (xor (x t) (x c₁ && x c₂)) = x := by
      rw [hfalse]; funext i; by_cases hi : i = t <;> simp [Function.update, hi]
    rw [hupd]
    have hzero : (1 - bitSign (x c₁)) * (1 - bitSign (x c₂)) = 0 := by
      cases h1 : x c₁ <;> cases h2 : x c₂ <;> simp [h1, h2] at hfalse <;> simp [bitSign]
    by_cases hyx : y = x
    · subst hyx; simp [hfalse, hzero]
    · by_cases hyf : y = Function.update x t (!x t)
      · have hy1 : y c₁ = x c₁ := by rw [hyf, Function.update_of_ne h1t]
        have hy2 : y c₂ = x c₂ := by rw [hyf, Function.update_of_ne h2t]
        simp [hyx, hy1, hy2, hzero]
      · simp [hyx, hyf]

private lemma hadamard_conj_ccxX (N : ℕ) (c₁ c₂ t : Fin N) :
    hadamardLayer N * ccxXGate N c₁ c₂ t * hadamardLayer N =
    monomialXUnitary id (fun x => if x c₁ && x c₂ && x t then -1 else 1) := by
  unfold ccxXGate
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hadamardLayer_mul_self N,
    mul_smul_comm, smul_mul_assoc, hadamardLayer_conj_mul N, hadamardLayer_conj_mul N]
  have hsub : ∀ k : Fin N,
      hadamardLayer N * (1 - singleX N k) * hadamardLayer N = 1 - singleZ N k := by
    intro k
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleX N k]
  have hsub3 : hadamardLayer N * (singleX N t - 1) * hadamardLayer N = singleZ N t - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardLayer_mul_self N,
      hadamardLayer_conj_singleX N t]
  rw [hsub c₁, hsub c₂, hsub3]
  have hdiag : (1 - singleZ N c₁) * (1 - singleZ N c₂) * (singleZ N t - 1) =
      Matrix.diagonal (fun z =>
        (1 - bitSign (z c₁)) * (1 - bitSign (z c₂)) * (bitSign (z t) - 1)) := by
    have hd1 : ∀ k, (1 - singleZ N k) = Matrix.diagonal (fun z => 1 - bitSign (z k)) := by
      intro k; ext y x; unfold singleZ
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases h : y = x <;> simp [h]
    have hd2 : (singleZ N t - 1) = Matrix.diagonal (fun z => bitSign (z t) - 1) := by
      ext y x; unfold singleZ
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases h : y = x <;> simp [h]
    rw [hd1 c₁, hd1 c₂, hd2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  rw [hdiag]
  ext y x; unfold monomialXUnitary
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.of_apply, id_eq, smul_eq_mul]
  by_cases h : y = x
  · subst h; simp only [↓reduceIte]
    cases y c₁ <;> cases y c₂ <;> cases y t <;> norm_num [bitSign]
  · simp [h]

private lemma hadamard_conj_swap (N : ℕ) (a b : Fin N) :
    hadamardLayer N * swapGate N a b * hadamardLayer N =
    monomialXUnitary (fun x => x ∘ Equiv.swap a b) (fun _ => 1) := by
  ext y x; unfold hadamardLayer swapGate monomialXUnitary
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hinner : ∀ z : Fin N → Bool,
      (∑ w : Fin N → Bool,
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ∏ i : Fin N, if w i && y i then (-1 : ℂ) else 1) *
        (if w = z ∘ Equiv.swap a b then 1 else 0)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N *
        ∏ i : Fin N, if z (Equiv.swap a b i) && y i then (-1 : ℂ) else 1 := by
    intro z
    rw [Finset.sum_eq_single (z ∘ Equiv.swap a b)]
    · simp
    · intro w _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hinner]
  have hprod_eq : ∀ z : Fin N → Bool,
      (∏ i : Fin N, if z (Equiv.swap a b i) && y i then (-1 : ℂ) else 1) =
      (∏ i : Fin N, if z i && y (Equiv.swap a b i) then (-1 : ℂ) else 1) := by
    intro z
    refine Fintype.prod_equiv (Equiv.swap a b) _ _ (fun i => ?_)
    simp
  have hfactor : ∀ z : Fin N → Bool,
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N *
        ∏ i : Fin N, if z (Equiv.swap a b i) && y i then (-1 : ℂ) else 1) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N *
        ∏ i : Fin N, if x i && z i then (-1 : ℂ) else 1) =
      ((1 / 2 : ℂ) ^ N) *
        ∏ i : Fin N, if xor (x i) (y (Equiv.swap a b i)) && z i then (-1 : ℂ) else 1 := by
    intro z
    rw [hprod_eq z]
    have hpow : (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) * (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) =
        (1 / 2 : ℂ) ^ N := by
      rw [← mul_pow, inv_sqrt2_sq_complex]
    rw [mul_mul_mul_comm, hpow, ← Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro i _
    cases x i <;> cases y (Equiv.swap a b i) <;> cases z i <;> norm_num
  simp_rw [hfactor]
  rw [← Finset.mul_sum,
    sum_bool_fun_prod (fun i v => if xor (x i) (y (Equiv.swap a b i)) && v then (-1 : ℂ) else 1)]
  have hpow2 : (1 / 2 : ℂ) ^ N = ∏ _ : Fin N, (1 / 2 : ℂ) := by simp
  rw [hpow2, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin N,
      (1 / 2 : ℂ) * ((if xor (x i) (y (Equiv.swap a b i)) && false then (-1 : ℂ) else 1) +
        (if xor (x i) (y (Equiv.swap a b i)) && true then (-1 : ℂ) else 1)) =
      if y (Equiv.swap a b i) = x i then 1 else 0 := by
    intro i; cases x i <;> cases y (Equiv.swap a b i) <;> norm_num
  simp_rw [hterm]
  have hiff : y = x ∘ Equiv.swap a b ↔ ∀ i : Fin N, y (Equiv.swap a b i) = x i := by
    constructor
    · intro h i; rw [h]; simp
    · intro h; funext i; simpa using h (Equiv.swap a b i)
  by_cases hy : y = x ∘ Equiv.swap a b
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i : Fin N, y (Equiv.swap a b i) ≠ x i := by
      by_contra hall; push Not at hall; exact hy (hiff.mpr hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma hadamard_conj_of_monomial {N : ℕ} (Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (G : (Fin N → Bool) → (Fin N → Bool)) (hG : Function.Injective G)
    (φ : (Fin N → Bool) → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1)
    (hQ : hadamardLayer N * Q * hadamardLayer N = monomialXUnitary G φ) :
    Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
    (∀ j : Fin N,
      Qᴴ * singleX N j * Q = hadamardLayer N * Matrix.diagonal (fun x => bitSign (G x j)) * hadamardLayer N) ∧
    (∀ (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (j : Fin N),
      Matrix.trace (singleX N j * (Q * ρ * Qᴴ)) =
      ∑ x : Fin N → Bool, (hadamardLayer N * ρ * hadamardLayer N) x x * bitSign (G x j)) := by
  have hH2 := hadamardLayer_mul_self N
  have hHh := hadamardLayer_conjTranspose N
  have hQeq : Q = hadamardLayer N * monomialXUnitary G φ * hadamardLayer N := by
    calc Q = 1 * Q * 1 := by simp
      _ = (hadamardLayer N * hadamardLayer N) * Q * (hadamardLayer N * hadamardLayer N) := by rw [hH2]
      _ = hadamardLayer N * (hadamardLayer N * Q * hadamardLayer N) * hadamardLayer N := by
            simp only [Matrix.mul_assoc]
      _ = hadamardLayer N * monomialXUnitary G φ * hadamardLayer N := by rw [hQ]
  have hQheq : Qᴴ = hadamardLayer N * (monomialXUnitary G φ)ᴴ * hadamardLayer N := by
    rw [hQeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHh, Matrix.mul_assoc]
  obtain ⟨hUL, hUR⟩ := monomialXUnitary_unitary G hG φ hφ
  have hQuL : Qᴴ * Q = 1 := by
    rw [hQheq, hQeq]
    calc hadamardLayer N * (monomialXUnitary G φ)ᴴ * hadamardLayer N *
          (hadamardLayer N * monomialXUnitary G φ * hadamardLayer N)
        = hadamardLayer N * (monomialXUnitary G φ)ᴴ * (hadamardLayer N * hadamardLayer N) *
          monomialXUnitary G φ * hadamardLayer N := by simp only [Matrix.mul_assoc]
      _ = hadamardLayer N * ((monomialXUnitary G φ)ᴴ * monomialXUnitary G φ) * hadamardLayer N := by
            rw [hH2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUL, Matrix.mul_one, hH2]
  have hQuR : Q * Qᴴ = 1 := by
    rw [hQheq, hQeq]
    calc hadamardLayer N * monomialXUnitary G φ * hadamardLayer N *
          (hadamardLayer N * (monomialXUnitary G φ)ᴴ * hadamardLayer N)
        = hadamardLayer N * monomialXUnitary G φ * (hadamardLayer N * hadamardLayer N) *
          (monomialXUnitary G φ)ᴴ * hadamardLayer N := by simp only [Matrix.mul_assoc]
      _ = hadamardLayer N * (monomialXUnitary G φ * (monomialXUnitary G φ)ᴴ) * hadamardLayer N := by
            rw [hH2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUR, Matrix.mul_one, hH2]
  have hHeis : ∀ j : Fin N,
      Qᴴ * singleX N j * Q =
      hadamardLayer N * Matrix.diagonal (fun x => bitSign (G x j)) * hadamardLayer N := by
    intro j
    rw [hQheq, hQeq, ← hadamardLayer_conj_singleZ N j]
    have hsimp : hadamardLayer N * (monomialXUnitary G φ)ᴴ * hadamardLayer N *
          (hadamardLayer N * singleZ N j * hadamardLayer N) *
          (hadamardLayer N * monomialXUnitary G φ * hadamardLayer N) =
        hadamardLayer N * ((monomialXUnitary G φ)ᴴ * singleZ N j * monomialXUnitary G φ) *
          hadamardLayer N := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (hadamardLayer N) (hadamardLayer N),
        hH2, Matrix.one_mul]
    rw [hsimp, singleZ, monomialXUnitary_conj_diag G hG φ hφ]
  have hTr : ∀ (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (j : Fin N),
      Matrix.trace (singleX N j * (Q * ρ * Qᴴ)) =
      ∑ x : Fin N → Bool, (hadamardLayer N * ρ * hadamardLayer N) x x * bitSign (G x j) := by
    intro ρ j
    let ρX := hadamardLayer N * ρ * hadamardLayer N
    have hcyc : Matrix.trace (singleX N j * (Q * ρ * Qᴴ)) =
        Matrix.trace (diagX j * (monomialXUnitary G φ * ρX * (monomialXUnitary G φ)ᴴ)) := by
      have harg : singleX N j * (Q * ρ * Qᴴ) =
          hadamardLayer N *
            (diagX j * (monomialXUnitary G φ * ρX * (monomialXUnitary G φ)ᴴ)) *
          hadamardLayer N := by
        rw [hQheq, hQeq, ← hadamardLayer_conj_singleZ N j]
        change (hadamardLayer N * diagX j * hadamardLayer N) * _ = _
        dsimp only [ρX]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (hadamardLayer N) (hadamardLayer N),
          hH2, Matrix.one_mul]
      rw [harg, Matrix.trace_mul_cycle, hH2, Matrix.one_mul]
    rw [hcyc]
    exact (eq6_eqB1_boolean_postprocessing_equivalence G hG φ hφ ρX j ∅).2.1
  exact ⟨hQuL, hQuR, hHeis, hTr⟩

private lemma update_xor_inj {N : ℕ} (t : Fin N) (f : (Fin N → Bool) → Bool)
    (hf : ∀ x b, f (Function.update x t b) = f x) :
    Function.Injective (fun x : Fin N → Bool => Function.update x t (xor (x t) (f x))) := by
  intro x y hxy
  have hne_i : ∀ i, i ≠ t → x i = y i := by
    intro i hit
    have hi := congrFun hxy i
    simpa [Function.update, hit] using hi
  have hfeq : f x = f y := by
    have h1 : Function.update y t (x t) = x := by
      funext i; by_cases hit : i = t
      · subst hit; simp
      · simp [Function.update, hit, hne_i i hit]
    rw [← h1, hf y (x t)]
  have hxt : x t = y t := by
    have ht := congrFun hxy t
    simp only [Function.update_self, hfeq] at ht
    cases h1 : x t <;> cases h2 : y t <;> cases h3 : f y <;> simp [h1, h2, h3] at ht ⊢
  funext i; by_cases hit : i = t
  · subst hit; exact hxt
  · exact hne_i i hit

private lemma hadamard_conj_eqG3_diag (N : ℕ) (a b c d e : Fin N) :
    hadamardLayer N * Matrix.diagonal (fun x => bitSign (gXBool (x a) (x b) (x c) (x d) (x e))) *
      hadamardLayer N = eqG3MatrixSum N a b c d e := by
  have hbit : ∀ x : Fin N → Bool,
      bitSign (gXBool (x a) (x b) (x c) (x d) (x e)) =
      ((1 / 4 : ℂ)) *
        ((bitSign (x c) + bitSign (x c) * bitSign (x d) +
          bitSign (x c) * bitSign (x d) * bitSign (x e) +
          bitSign (x b) * bitSign (x c) +
          bitSign (x b) * bitSign (x c) * bitSign (x d) +
          bitSign (x b) * bitSign (x c) * bitSign (x d) * bitSign (x e) +
          bitSign (x a) * bitSign (x b) * bitSign (x c) +
          bitSign (x a) * bitSign (x b) * bitSign (x c) * bitSign (x d) +
          bitSign (x a) * bitSign (x b) * bitSign (x c) * bitSign (x d) * bitSign (x e)) -
         (bitSign (x c) * bitSign (x e) +
          bitSign (x b) * bitSign (x c) * bitSign (x e) +
          bitSign (x a) * bitSign (x b) * bitSign (x c) * bitSign (x e)) -
         (bitSign (x a) * bitSign (x c) +
          bitSign (x a) * bitSign (x c) * bitSign (x d) +
          bitSign (x a) * bitSign (x c) * bitSign (x d) * bitSign (x e)) +
         bitSign (x a) * bitSign (x c) * bitSign (x e)) := by
    intro x
    cases x a <;> cases x b <;> cases x c <;> cases x d <;> cases x e <;>
      norm_num [gXBool, bitSign]
  have hdiag : Matrix.diagonal (fun x : Fin N → Bool =>
        bitSign (gXBool (x a) (x b) (x c) (x d) (x e))) =
      ((1 / 4 : ℂ)) •
        ((singleZ N c + singleZ N c * singleZ N d + singleZ N c * singleZ N d * singleZ N e +
          singleZ N b * singleZ N c + singleZ N b * singleZ N c * singleZ N d +
          singleZ N b * singleZ N c * singleZ N d * singleZ N e +
          singleZ N a * singleZ N b * singleZ N c +
          singleZ N a * singleZ N b * singleZ N c * singleZ N d +
          singleZ N a * singleZ N b * singleZ N c * singleZ N d * singleZ N e) -
         (singleZ N c * singleZ N e + singleZ N b * singleZ N c * singleZ N e +
          singleZ N a * singleZ N b * singleZ N c * singleZ N e) -
         (singleZ N a * singleZ N c + singleZ N a * singleZ N c * singleZ N d +
          singleZ N a * singleZ N c * singleZ N d * singleZ N e) +
         singleZ N a * singleZ N c * singleZ N e) := by
    ext y x; unfold singleZ
    simp only [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : y = x
    · subst h; simp only [↓reduceIte]; exact hbit y
    · simp [h]
  rw [hdiag, mul_smul_comm, smul_mul_assoc]
  unfold eqG3MatrixSum; congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    hadamardLayer_conj_mul N, hadamardLayer_conj_singleZ N]

/-- **Concrete Gate-Level Unitary Compilation of `QEC^Z`, `ZXZ` `QEC^X`, `ZXXXZ` `QEC^C`, and
`ZXXXZ` `QEC^X` Pooling Circuits (Sec. VI, App. B Figs. 10 & 13, App. F, App. G Eqs. (G3)–(G4))**:
For arbitrary qubit count `N` and pairwise-distinct qubit indices:
1. **`QEC^Z` majority circuit** `Q_maj = C_x C_x Z_{a,c→b} · C_x Z_{b→a} · C_x Z_{b→c}` (Fig. 10c/13):
   - Unitary (`Q_majᴴ Q_maj = Q_maj Q_majᴴ = 1`);
   - Exact X-basis monomial form `H^{⊗N} Q_maj H^{⊗N} = monomialXUnitary G_maj 1` with
     `G_maj(x)_b = maj3 (x a) (x b) (x c)` and exact Eq. (B1) readout `Tr(X_b Q_maj ρ Q_majᴴ)`;
   - Exact operator-level Heisenberg conjugation Eq. (G4):
     `Q_majᴴ X_b Q_maj = (1/2)(X_a + X_b + X_c - X_a X_b X_c)`.
2. **`ZXZ` `QEC^X` circuit** `Q_X^{ZXZ}` (Fig. 10b/c, `C_x Z`, `C_x C_x Z`, `C_x C_x X` on 7 qubits):
   - Unitary; exact X-basis monomial form `H^{⊗N} Q_X^{ZXZ} H^{⊗N} = monomialXUnitary G_X φ_X`
     with unit-modulus phase `star (φ_X x) * φ_X x = 1` and `G_X(x)_{i₃} = gXBool(x_{i₀}, x_{i₁}, x_{i₃}, x_{i₅}, x_{i₆})`;
   - Exact operator-level Heisenberg conjugation Eq. (G3): `(Q_X^{ZXZ})ᴴ X_{i₃} Q_X^{ZXZ} = eqG3MatrixSum`.
3. **`ZXXXZ` `QEC^C` circuit** `Q_C^{ZXXXZ}` (Fig. 13b, `C_x Y`, `C_x C_x Y` on 5 qubits):
   - Unitary; exact X-basis monomial form with `|φ_C| = 1` and `G_C(x)_{i₂} = gXBool(x_{i₀}, x_{i₁}, x_{i₂}, x_{i₃}, x_{i₄})`;
   - Identical operator-level Heisenberg conjugation Eq. (G3) on `X_{i₂}`.
4. **`ZXXXZ` `QEC^X` circuit** `Q_X^{ZXXXZ}` (Fig. 13a, `C_x Y`, `SWAP`, `C_x C_x Y` on 7 qubits):
   - Unitary; exact X-basis monomial form with `|φ| = 1` and
     `G(x)_{i₃} = gXBool(x_{i₀}, x_{i₁}, x_{i₃}, x_{i₅}, x_{i₆})` (step-4 `g_X` after 3-qubit block swaps);
   - Exact operator-level Heisenberg conjugation Eq. (G3) on `X_{i₃}` in `{X_{i₀}, X_{i₁}, X_{i₃}, X_{i₅}, X_{i₆}}`. -/
theorem appendixB_F_gate_level_pooling_compilation {N : ℕ} :
    -- (1) QEC^Z majority gate-level circuit
    (∀ a b c : Fin N, a ≠ b → b ≠ c → a ≠ c →
      let Q := qecZMajCircuit N a b c
      ∃ G : (Fin N → Bool) → (Fin N → Bool), Function.Injective G ∧
        hadamardLayer N * Q * hadamardLayer N = monomialXUnitary G (fun _ => 1) ∧
        (∀ x, G x b = maj3 (x a) (x b) (x c)) ∧
        Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
        Qᴴ * singleX N b * Q =
          ((1 / 2 : ℂ)) • (singleX N a + singleX N b + singleX N c -
            singleX N a * singleX N b * singleX N c) ∧
        (∀ ρ, Matrix.trace (singleX N b * (Q * ρ * Qᴴ)) =
          ∑ x : Fin N → Bool, (hadamardLayer N * ρ * hadamardLayer N) x x *
            bitSign (maj3 (x a) (x b) (x c)))) ∧
    -- (2) ZXZ QEC^X gate-level circuit (Fig. 10b/c)
    (∀ i₀ i₁ i₂ i₃ i₄ i₅ i₆ : Fin N,
      i₀ ≠ i₃ → i₁ ≠ i₃ → i₅ ≠ i₃ → i₆ ≠ i₃ →
      let Q := qecXZXZCircuit N i₀ i₁ i₂ i₃ i₄ i₅ i₆
      ∃ (G : (Fin N → Bool) → (Fin N → Bool)) (φ : (Fin N → Bool) → ℂ),
        Function.Injective G ∧ (∀ x, star (φ x) * φ x = 1) ∧
        hadamardLayer N * Q * hadamardLayer N = monomialXUnitary G φ ∧
        (∀ x, G x i₃ = gXBool (x i₀) (x i₁) (x i₃) (x i₅) (x i₆)) ∧
        Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
        Qᴴ * singleX N i₃ * Q = eqG3MatrixSum N i₀ i₁ i₃ i₅ i₆) ∧
    -- (3) ZXXXZ QEC^C gate-level circuit (Fig. 13b)
    (∀ i₀ i₁ i₂ i₃ i₄ : Fin N,
      i₀ ≠ i₂ → i₁ ≠ i₂ → i₃ ≠ i₂ → i₄ ≠ i₂ →
      let Q := qecCZXXXZCircuit N i₀ i₁ i₂ i₃ i₄
      ∃ (G : (Fin N → Bool) → (Fin N → Bool)) (φ : (Fin N → Bool) → ℂ),
        Function.Injective G ∧ (∀ x, star (φ x) * φ x = 1) ∧
        hadamardLayer N * Q * hadamardLayer N = monomialXUnitary G φ ∧
        (∀ x, G x i₂ = gXBool (x i₀) (x i₁) (x i₂) (x i₃) (x i₄)) ∧
        Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
        Qᴴ * singleX N i₂ * Q = eqG3MatrixSum N i₀ i₁ i₂ i₃ i₄) ∧
    -- (4) ZXXXZ QEC^X gate-level circuit (Fig. 13a with block SWAPs)
    (∀ i₀ i₁ i₂ i₃ i₄ i₅ i₆ : Fin N,
      i₀ ≠ i₃ → i₁ ≠ i₃ → i₂ ≠ i₃ → i₄ ≠ i₃ → i₅ ≠ i₃ → i₆ ≠ i₃ →
      i₁ ≠ i₄ → i₁ ≠ i₅ → i₂ ≠ i₄ → i₂ ≠ i₅ →
      let Q := qecXZXXXZCircuit N i₀ i₁ i₂ i₃ i₄ i₅ i₆
      ∃ (G : (Fin N → Bool) → (Fin N → Bool)) (φ : (Fin N → Bool) → ℂ),
        Function.Injective G ∧ (∀ x, star (φ x) * φ x = 1) ∧
        hadamardLayer N * Q * hadamardLayer N = monomialXUnitary G φ ∧
        (∀ x, G x i₃ = gXBool (x i₀) (x i₁) (x i₃) (x i₅) (x i₆)) ∧
        Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
        Qᴴ * singleX N i₃ * Q = eqG3MatrixSum N i₀ i₁ i₃ i₅ i₆) := by
  have hphi_i : ∀ c t : Bool,
      star (if c then (if t then Complex.I else -Complex.I) else (1 : ℂ)) *
        (if c then (if t then Complex.I else -Complex.I) else (1 : ℂ)) = 1 := by
    intro c t; cases c <;> cases t <;> simp
  have hphi_mul : ∀ {u v : ℂ}, star u * u = 1 → star v * v = 1 → star (u * v) * (u * v) = 1 := by
    intro u v hu hv
    calc star (u * v) * (u * v) = (star u * u) * (star v * v) := by rw [star_mul]; ring
      _ = 1 := by rw [hu, hv, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (1) QEC^Z majority circuit
  · intro a b c hab hbc hac
    let g1 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x c (xor (x c) (x b))
    let g2 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x a (xor (x a) (x b))
    let g3 : (Fin N → Bool) → (Fin N → Bool) :=
      fun x => Function.update x b (xor (x b) (x a && x c))
    let G := g3 ∘ g2 ∘ g1
    have hg1 : Function.Injective g1 :=
      update_xor_inj c (fun x => x b) (fun x _ => Function.update_of_ne hbc _ _)
    have hg2 : Function.Injective g2 :=
      update_xor_inj a (fun x => x b) (fun x _ => Function.update_of_ne hab.symm _ _)
    have hg3 : Function.Injective g3 :=
      update_xor_inj b (fun x => x a && x c) (fun x _ => by
        rw [Function.update_of_ne hab, Function.update_of_ne hbc.symm])
    have hGinj : Function.Injective G := hg3.comp (hg2.comp hg1)
    have hHQH : hadamardLayer N * qecZMajCircuit N a b c * hadamardLayer N =
        monomialXUnitary G (fun _ => 1) := by
      unfold qecZMajCircuit
      rw [hadamardLayer_conj_mul N, hadamardLayer_conj_mul N,
        hadamard_conj_ccxZ N hab hbc.symm, hadamard_conj_cxZ N hab.symm,
        hadamard_conj_cxZ N hbc, monomialXUnitary_mul, monomialXUnitary_mul]
      congr 1; funext x; simp
    have hGb : ∀ x, G x b = maj3 (x a) (x b) (x c) := by
      intro x
      dsimp only [G, g3, g2, g1, Function.comp_apply]
      simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hbc,
        Function.update_of_ne hac, Function.update_of_ne hac.symm]
      cases x a <;> cases x b <;> cases x c <;> rfl
    obtain ⟨hUL, hUR, hHeis, hTr⟩ :=
      hadamard_conj_of_monomial (qecZMajCircuit N a b c) G hGinj (fun _ => 1) (fun _ => by simp) hHQH
    have hG4 : (qecZMajCircuit N a b c)ᴴ * singleX N b * qecZMajCircuit N a b c =
        ((1 / 2 : ℂ)) • (singleX N a + singleX N b + singleX N c -
          singleX N a * singleX N b * singleX N c) := by
      rw [hHeis b]
      have hdiag : Matrix.diagonal (fun x : Fin N → Bool => bitSign (G x b)) =
          ((1 / 2 : ℂ)) • (singleZ N a + singleZ N b + singleZ N c -
            singleZ N a * singleZ N b * singleZ N c) := by
        ext y x; unfold singleZ
        simp only [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.add_apply,
          Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
        by_cases h : y = x
        · subst h; simp only [↓reduceIte, hGb y]
          cases y a <;> cases y b <;> cases y c <;> norm_num [maj3, bitSign]
        · simp [h]
      rw [hdiag, mul_smul_comm, smul_mul_assoc]; congr 1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        hadamardLayer_conj_mul N, hadamardLayer_conj_singleZ N]
    refine ⟨G, hGinj, hHQH, hGb, hUL, hUR, hG4, fun ρ => ?_⟩
    rw [hTr ρ b]; apply Finset.sum_congr rfl; intro x _; rw [hGb x]
  -- (2) ZXZ QEC^X circuit (Fig. 10b/c)
  · intro i₀ i₁ i₂ i₃ i₄ i₅ i₆ h03 h13 h53 h63
    let g1 : (Fin N → Bool) → (Fin N → Bool) :=
      fun x => Function.update x i₃ (xor (x i₃) (x i₀ && x i₁))
    let g2 : (Fin N → Bool) → (Fin N → Bool) :=
      fun x => Function.update x i₃ (xor (x i₃) (x i₅ && x i₆))
    let g4 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i₃ (xor (x i₃) (x i₅))
    let g5 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i₃ (xor (x i₃) (x i₁))
    let G := g5 ∘ g4 ∘ id ∘ g2 ∘ g1
    let φ : (Fin N → Bool) → ℂ := fun x =>
      1 * (1 * ((if (g2 (g1 x)) i₂ && (g2 (g1 x)) i₄ && (g2 (g1 x)) i₃ then -1 else 1) * (1 * 1)))
    have hg1 : Function.Injective g1 :=
      update_xor_inj i₃ (fun x => x i₀ && x i₁) (fun x _ => by
        rw [Function.update_of_ne h03, Function.update_of_ne h13])
    have hg2 : Function.Injective g2 :=
      update_xor_inj i₃ (fun x => x i₅ && x i₆) (fun x _ => by
        rw [Function.update_of_ne h53, Function.update_of_ne h63])
    have hg4 : Function.Injective g4 :=
      update_xor_inj i₃ (fun x => x i₅) (fun x _ => Function.update_of_ne h53 _ _)
    have hg5 : Function.Injective g5 :=
      update_xor_inj i₃ (fun x => x i₁) (fun x _ => Function.update_of_ne h13 _ _)
    have hGinj : Function.Injective G := hg5.comp (hg4.comp (Function.injective_id.comp (hg2.comp hg1)))
    have hφ : ∀ x, star (φ x) * φ x = 1 := by
      intro x; dsimp only [φ]
      cases ((g2 (g1 x)) i₂ && (g2 (g1 x)) i₄ && (g2 (g1 x)) i₃) <;> simp
    have hHQH : hadamardLayer N * qecXZXZCircuit N i₀ i₁ i₂ i₃ i₄ i₅ i₆ * hadamardLayer N =
        monomialXUnitary G φ := by
      unfold qecXZXZCircuit
      rw [hadamardLayer_conj_mul N, hadamardLayer_conj_mul N, hadamardLayer_conj_mul N,
        hadamardLayer_conj_mul N, hadamard_conj_cxZ N h13, hadamard_conj_cxZ N h53,
        hadamard_conj_ccxX N i₂ i₄ i₃, hadamard_conj_ccxZ N h53 h63,
        hadamard_conj_ccxZ N h03 h13]
      simp only [monomialXUnitary_mul]
      congr 1; funext x; dsimp only [φ, g2, g1, Function.comp_apply, id_eq]; ring
    have hG3 : ∀ x, G x i₃ = gXBool (x i₀) (x i₁) (x i₃) (x i₅) (x i₆) := by
      intro x
      dsimp only [G, g5, g4, g2, g1, Function.comp_apply, id_eq]
      simp only [Function.update_self, Function.update_of_ne h13,
        Function.update_of_ne h53, Function.update_of_ne h63]
      cases x i₀ <;> cases x i₁ <;> cases x i₃ <;> cases x i₅ <;> cases x i₆ <;> rfl
    obtain ⟨hUL, hUR, hHeis, _⟩ :=
      hadamard_conj_of_monomial (qecXZXZCircuit N i₀ i₁ i₂ i₃ i₄ i₅ i₆) G hGinj φ hφ hHQH
    refine ⟨G, φ, hGinj, hφ, hHQH, hG3, hUL, hUR, ?_⟩
    rw [hHeis i₃]
    have hdiag_eq : (fun x : Fin N → Bool => bitSign (G x i₃)) =
        (fun x : Fin N → Bool => bitSign (gXBool (x i₀) (x i₁) (x i₃) (x i₅) (x i₆))) :=
      funext fun x => congrArg bitSign (hG3 x)
    rw [hdiag_eq]
    exact hadamard_conj_eqG3_diag N i₀ i₁ i₃ i₅ i₆
  -- (3) ZXXXZ QEC^C circuit (Fig. 13b)
  · intro i₀ i₁ i₂ i₃ i₄ h02 h12 h32 h42
    let g1 : (Fin N → Bool) → (Fin N → Bool) :=
      fun x => Function.update x i₂ (xor (x i₂) (x i₀ && x i₁))
    let g2 : (Fin N → Bool) → (Fin N → Bool) :=
      fun x => Function.update x i₂ (xor (x i₂) (x i₃ && x i₄))
    let g3 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i₂ (xor (x i₂) (x i₃))
    let g4 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i₂ (xor (x i₂) (x i₁))
    let G := g4 ∘ g3 ∘ g2 ∘ g1
    let p1 : (Fin N → Bool) → ℂ := fun x => if x i₀ && x i₁ then (if x i₂ then Complex.I else -Complex.I) else 1
    let p2 : (Fin N → Bool) → ℂ := fun x => if x i₃ && x i₄ then (if x i₂ then Complex.I else -Complex.I) else 1
    let p3 : (Fin N → Bool) → ℂ := fun x => if x i₃ then (if x i₂ then Complex.I else -Complex.I) else 1
    let p4 : (Fin N → Bool) → ℂ := fun x => if x i₁ then (if x i₂ then Complex.I else -Complex.I) else 1
    let φ : (Fin N → Bool) → ℂ := fun x => p4 (g3 (g2 (g1 x))) * (p3 (g2 (g1 x)) * (p2 (g1 x) * p1 x))
    have hg1 : Function.Injective g1 :=
      update_xor_inj i₂ (fun x => x i₀ && x i₁) (fun x _ => by
        rw [Function.update_of_ne h02, Function.update_of_ne h12])
    have hg2 : Function.Injective g2 :=
      update_xor_inj i₂ (fun x => x i₃ && x i₄) (fun x _ => by
        rw [Function.update_of_ne h32, Function.update_of_ne h42])
    have hg3 : Function.Injective g3 :=
      update_xor_inj i₂ (fun x => x i₃) (fun x _ => Function.update_of_ne h32 _ _)
    have hg4 : Function.Injective g4 :=
      update_xor_inj i₂ (fun x => x i₁) (fun x _ => Function.update_of_ne h12 _ _)
    have hGinj : Function.Injective G := hg4.comp (hg3.comp (hg2.comp hg1))
    have hφ : ∀ x, star (φ x) * φ x = 1 := fun x =>
      hphi_mul (hphi_i _ _) (hphi_mul (hphi_i _ _) (hphi_mul (hphi_i _ _) (hphi_i _ _)))
    have hHQH : hadamardLayer N * qecCZXXXZCircuit N i₀ i₁ i₂ i₃ i₄ * hadamardLayer N =
        monomialXUnitary G φ := by
      unfold qecCZXXXZCircuit
      rw [hadamardLayer_conj_mul N, hadamardLayer_conj_mul N, hadamardLayer_conj_mul N,
        hadamard_conj_cxY N h12, hadamard_conj_cxY N h32,
        hadamard_conj_ccxY N h32 h42, hadamard_conj_ccxY N h02 h12]
      simp only [monomialXUnitary_mul]
      congr 1; funext x; dsimp only [φ, p4, p3, p2, p1, g3, g2, g1, Function.comp_apply]; ring
    have hG2 : ∀ x, G x i₂ = gXBool (x i₀) (x i₁) (x i₂) (x i₃) (x i₄) := by
      intro x
      dsimp only [G, g4, g3, g2, g1, Function.comp_apply]
      simp only [Function.update_self, Function.update_of_ne h12,
        Function.update_of_ne h32, Function.update_of_ne h42]
      cases x i₀ <;> cases x i₁ <;> cases x i₂ <;> cases x i₃ <;> cases x i₄ <;> rfl
    obtain ⟨hUL, hUR, hHeis, _⟩ :=
      hadamard_conj_of_monomial (qecCZXXXZCircuit N i₀ i₁ i₂ i₃ i₄) G hGinj φ hφ hHQH
    refine ⟨G, φ, hGinj, hφ, hHQH, hG2, hUL, hUR, ?_⟩
    rw [hHeis i₂]
    have hdiag_eq : (fun x : Fin N → Bool => bitSign (G x i₂)) =
        (fun x : Fin N → Bool => bitSign (gXBool (x i₀) (x i₁) (x i₂) (x i₃) (x i₄))) :=
      funext fun x => congrArg bitSign (hG2 x)
    rw [hdiag_eq]
    exact hadamard_conj_eqG3_diag N i₀ i₁ i₂ i₃ i₄
  -- (4) ZXXXZ QEC^X circuit (Fig. 13a with block SWAPs)
  · intro i₀ i₁ i₂ i₃ i₄ i₅ i₆ h03 h13 h23 h43 h53 h63 h14 h15 h24 h25
    let g1 : (Fin N → Bool) → (Fin N → Bool) :=
      fun x => Function.update x i₃ (xor (x i₃) (x i₀ && x i₁))
    let g2 : (Fin N → Bool) → (Fin N → Bool) :=
      fun x => Function.update x i₃ (xor (x i₃) (x i₅ && x i₆))
    let swR : (Fin N → Bool) → (Fin N → Bool) := fun x => x ∘ Equiv.swap i₄ i₅
    let swL : (Fin N → Bool) → (Fin N → Bool) := fun x => x ∘ Equiv.swap i₁ i₂
    let g5 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i₃ (xor (x i₃) (x i₄))
    let g6 : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i₃ (xor (x i₃) (x i₂))
    let G := g6 ∘ g5 ∘ swL ∘ swR ∘ g2 ∘ g1
    let p1 : (Fin N → Bool) → ℂ := fun x => if x i₀ && x i₁ then (if x i₃ then Complex.I else -Complex.I) else 1
    let p2 : (Fin N → Bool) → ℂ := fun x => if x i₅ && x i₆ then (if x i₃ then Complex.I else -Complex.I) else 1
    let p5 : (Fin N → Bool) → ℂ := fun x => if x i₄ then (if x i₃ then Complex.I else -Complex.I) else 1
    let p6 : (Fin N → Bool) → ℂ := fun x => if x i₂ then (if x i₃ then Complex.I else -Complex.I) else 1
    let φ : (Fin N → Bool) → ℂ := fun x =>
      p6 (g5 (swL (swR (g2 (g1 x))))) *
        (p5 (swL (swR (g2 (g1 x)))) * (1 * (1 * (p2 (g1 x) * p1 x))))
    have hg1 : Function.Injective g1 :=
      update_xor_inj i₃ (fun x => x i₀ && x i₁) (fun x _ => by
        rw [Function.update_of_ne h03, Function.update_of_ne h13])
    have hg2 : Function.Injective g2 :=
      update_xor_inj i₃ (fun x => x i₅ && x i₆) (fun x _ => by
        rw [Function.update_of_ne h53, Function.update_of_ne h63])
    have hswR : Function.Injective swR := fun x y h => by
      funext k
      have hk := congrFun h (Equiv.swap i₄ i₅ k)
      dsimp only [swR, Function.comp_apply] at hk
      simpa using hk
    have hswL : Function.Injective swL := fun x y h => by
      funext k
      have hk := congrFun h (Equiv.swap i₁ i₂ k)
      dsimp only [swL, Function.comp_apply] at hk
      simpa using hk
    have hg5 : Function.Injective g5 :=
      update_xor_inj i₃ (fun x => x i₄) (fun x _ => Function.update_of_ne h43 _ _)
    have hg6 : Function.Injective g6 :=
      update_xor_inj i₃ (fun x => x i₂) (fun x _ => Function.update_of_ne h23 _ _)
    have hGinj : Function.Injective G := hg6.comp (hg5.comp (hswL.comp (hswR.comp (hg2.comp hg1))))
    have hφ : ∀ x, star (φ x) * φ x = 1 := fun x =>
      hphi_mul (hphi_i _ _) (hphi_mul (hphi_i _ _)
        (hphi_mul (by simp) (hphi_mul (by simp) (hphi_mul (hphi_i _ _) (hphi_i _ _)))))
    have hHQH : hadamardLayer N * qecXZXXXZCircuit N i₀ i₁ i₂ i₃ i₄ i₅ i₆ * hadamardLayer N =
        monomialXUnitary G φ := by
      unfold qecXZXXXZCircuit
      rw [hadamardLayer_conj_mul N, hadamardLayer_conj_mul N, hadamardLayer_conj_mul N,
        hadamardLayer_conj_mul N, hadamardLayer_conj_mul N,
        hadamard_conj_cxY N h23, hadamard_conj_cxY N h43,
        hadamard_conj_swap N i₁ i₂, hadamard_conj_swap N i₄ i₅,
        hadamard_conj_ccxY N h53 h63, hadamard_conj_ccxY N h03 h13]
      simp only [monomialXUnitary_mul]
      congr 1; funext x; dsimp only [φ, p6, p5, p2, p1, g5, swL, swR, g2, g1, Function.comp_apply]; ring
    have hG3 : ∀ x, G x i₃ = gXBool (x i₀) (x i₁) (x i₃) (x i₅) (x i₆) := by
      intro x
      dsimp only [G, g6, g5, swL, swR, g2, g1]
      have hsw3L : Equiv.swap i₁ i₂ i₃ = i₃ := Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm
      have hsw3R : Equiv.swap i₄ i₅ i₃ = i₃ := Equiv.swap_apply_of_ne_of_ne h43.symm h53.symm
      have hsw4L : Equiv.swap i₁ i₂ i₄ = i₄ := Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm
      have hsw1R : Equiv.swap i₄ i₅ i₁ = i₁ := Equiv.swap_apply_of_ne_of_ne h14 h15
      simp only [Function.comp_apply, Function.update_self, Function.update_of_ne h13,
        Function.update_of_ne h23, Function.update_of_ne h53,
        Function.update_of_ne h63, Equiv.swap_apply_left, Equiv.swap_apply_right,
        hsw3L, hsw3R, hsw4L, hsw1R]
      cases x i₀ <;> cases x i₁ <;> cases x i₃ <;> cases x i₅ <;> cases x i₆ <;> rfl
    obtain ⟨hUL, hUR, hHeis, _⟩ :=
      hadamard_conj_of_monomial (qecXZXXXZCircuit N i₀ i₁ i₂ i₃ i₄ i₅ i₆) G hGinj φ hφ hHQH
    refine ⟨G, φ, hGinj, hφ, hHQH, hG3, hUL, hUR, ?_⟩
    rw [hHeis i₃]
    have hdiag_eq : (fun x : Fin N → Bool => bitSign (G x i₃)) =
        (fun x : Fin N → Bool => bitSign (gXBool (x i₀) (x i₁) (x i₃) (x i₅) (x i₆))) :=
      funext fun x => congrArg bitSign (hG3 x)
    rw [hdiag_eq]
    exact hadamard_conj_eqG3_diag N i₀ i₁ i₃ i₅ i₆

/-! ### Private Layer Conjugation Lemmas for `U_N†` and `Ũ_N†` -/

private lemma zxzDisentangler_herm_invol (N : ℕ) :
    (zxzDisentangler N)ᴴ = zxzDisentangler N ∧ zxzDisentangler N * zxzDisentangler N = 1 :=
  ⟨comm_layer_conjTranspose _ (fun _ => czGate_conjTranspose N _ _)
     (fun _ _ => czGate_comm N _ _ _ _) _,
   comm_layer_mul_self _ (fun _ => czGate_mul_self N _ _)
     (fun _ _ => czGate_comm N _ _ _ _) _⟩

private lemma cyYLayer_herm_invol (N : ℕ) :
    (cyYLayer N)ᴴ = cyYLayer N ∧ cyYLayer N * cyYLayer N = 1 :=
  ⟨comm_layer_conjTranspose _ (fun _ => cyYGate_conjTranspose N _ _)
     (fun _ _ => cyYGate_comm N _ _ _ _) _,
   comm_layer_mul_self _ (fun _ => cyYGate_mul_self N _ _)
     (fun _ _ => cyYGate_comm N _ _ _ _) _⟩

private lemma zLayer_herm_invol (N : ℕ) :
    (zLayer N)ᴴ = zLayer N ∧ zLayer N * zLayer N = 1 :=
  ⟨comm_layer_conjTranspose _ (fun k => singleZ_conjTranspose N k)
     (fun a b => singleZ_comm N a b) _,
   comm_layer_mul_self _ (fun k => singleZ_mul_self N k)
     (fun a b => singleZ_comm N a b) _⟩

private lemma zxzDisentangler_conj_singleZ (N : ℕ) (j : Fin N) :
    zxzDisentangler N * singleZ N j * zxzDisentangler N = singleZ N j :=
  comm_layer_conj_of_comm _ (fun _ => czGate_mul_self N _ _)
    (fun _ _ => czGate_comm N _ _ _ _) _ _ (fun _ _ => czGate_comm_singleZ N _ _ j)

private lemma zxzDisentangler_conj_singleX (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N) :
    zxzDisentangler N * singleX N ⟨j, by omega⟩ * zxzDisentangler N =
    singleZ N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩ := by
  let a₁ : Fin (N - 1) := ⟨j - 1, by omega⟩
  let a₂ : Fin (N - 1) := ⟨j, by omega⟩
  have hne : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega
  have hsplit := comm_layer_conj_two
    (fun k : Fin (N - 1) => czGate N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)
    (fun _ => czGate_mul_self N _ _) (fun _ _ => czGate_comm N _ _ _ _)
    (List.finRange (N - 1)) (List.nodup_finRange _) a₁ a₂ hne
    (List.mem_finRange a₁) (List.mem_finRange a₂) (singleX N ⟨j, by omega⟩)
    (fun k _ hk1 hk2 => by
      have hv1 : k.1 ≠ j - 1 := fun h => hk1 (Fin.ext h)
      have hv2 : k.1 ≠ j := fun h => hk2 (Fin.ext h)
      exact czGate_comm_singleX N (fun h => hv2 (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun h => hv1 (by have := congrArg Fin.val h; dsimp at this; omega)))
  rw [zxzDisentangler, hsplit]
  have hlt1 : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hlt0 : (⟨j - 1, by omega⟩ : Fin N) ≠ ⟨j, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hsub : (⟨j - 1 + 1, by omega⟩ : Fin N) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
  dsimp only [a₁, a₂]
  rw [czGate_conj_singleX_left N hlt1, hsub]
  calc czGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩ *
        (singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩) *
        czGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩
      = (czGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩ * singleX N ⟨j, by omega⟩ *
          czGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩) * singleZ N ⟨j + 1, by omega⟩ := by
          rw [Matrix.mul_assoc (czGate N _ _),
            Matrix.mul_assoc (singleX N _) (singleZ N _) (czGate N _ _),
            (czGate_comm_singleZ N _ _ _).symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = (singleX N ⟨j, by omega⟩ * singleZ N ⟨j - 1, by omega⟩) * singleZ N ⟨j + 1, by omega⟩ := by
          rw [czGate_conj_singleX_right N hlt0]
    _ = singleZ N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩ := by
          rw [singleX_singleZ_comm N hlt0.symm]

private lemma cyYLayer_conj_singleY (N : ℕ) (j : Fin N) :
    cyYLayer N * singleY N j * cyYLayer N = singleY N j :=
  comm_layer_conj_of_comm _ (fun _ => cyYGate_mul_self N _ _)
    (fun _ _ => cyYGate_comm N _ _ _ _) _ _ (fun _ _ => cyYGate_comm_singleY N _ _ j)

private lemma cyYLayer_conj_singleX (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N) :
    cyYLayer N * singleX N ⟨j, by omega⟩ * cyYLayer N =
    singleY N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩ := by
  let a₁ : Fin (N - 1) := ⟨j - 1, by omega⟩
  let a₂ : Fin (N - 1) := ⟨j, by omega⟩
  have hne : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega
  have hsplit := comm_layer_conj_two
    (fun k : Fin (N - 1) => cyYGate N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)
    (fun _ => cyYGate_mul_self N _ _) (fun _ _ => cyYGate_comm N _ _ _ _)
    (List.finRange (N - 1)) (List.nodup_finRange _) a₁ a₂ hne
    (List.mem_finRange a₁) (List.mem_finRange a₂) (singleX N ⟨j, by omega⟩)
    (fun k _ hk1 hk2 => by
      have hv1 : k.1 ≠ j - 1 := fun h => hk1 (Fin.ext h)
      have hv2 : k.1 ≠ j := fun h => hk2 (Fin.ext h)
      exact cyYGate_comm_singleX N (fun h => hv2 (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun h => hv1 (by have := congrArg Fin.val h; dsimp at this; omega)))
  rw [cyYLayer, hsplit]
  have hlt1 : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hlt0 : (⟨j - 1, by omega⟩ : Fin N) ≠ ⟨j, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hsub : (⟨j - 1 + 1, by omega⟩ : Fin N) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
  dsimp only [a₁, a₂]
  rw [cyYGate_conj_singleX_left N hlt1, hsub]
  calc cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩ *
        (singleX N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩) *
        cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩
      = (cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩ * singleX N ⟨j, by omega⟩ *
          cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩) * singleY N ⟨j + 1, by omega⟩ := by
          rw [Matrix.mul_assoc (cyYGate N _ _),
            Matrix.mul_assoc (singleX N _) (singleY N _) (cyYGate N _ _),
            (cyYGate_comm_singleY N _ _ _).symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = (singleX N ⟨j, by omega⟩ * singleY N ⟨j - 1, by omega⟩) * singleY N ⟨j + 1, by omega⟩ := by
          rw [cyYGate_conj_singleX_right N hlt0]
    _ = singleY N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩ := by
          rw [← singleY_singleX_comm N hlt0]

private lemma cyYLayer_conj_singleZ (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N) :
    cyYLayer N * singleZ N ⟨j, by omega⟩ * cyYLayer N =
    singleY N ⟨j - 1, by omega⟩ * singleZ N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩ := by
  let a₁ : Fin (N - 1) := ⟨j - 1, by omega⟩
  let a₂ : Fin (N - 1) := ⟨j, by omega⟩
  have hne : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega
  have hsplit := comm_layer_conj_two
    (fun k : Fin (N - 1) => cyYGate N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)
    (fun _ => cyYGate_mul_self N _ _) (fun _ _ => cyYGate_comm N _ _ _ _)
    (List.finRange (N - 1)) (List.nodup_finRange _) a₁ a₂ hne
    (List.mem_finRange a₁) (List.mem_finRange a₂) (singleZ N ⟨j, by omega⟩)
    (fun k _ hk1 hk2 => by
      have hv1 : k.1 ≠ j - 1 := fun h => hk1 (Fin.ext h)
      have hv2 : k.1 ≠ j := fun h => hk2 (Fin.ext h)
      exact cyYGate_comm_singleZ N (fun h => hv2 (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun h => hv1 (by have := congrArg Fin.val h; dsimp at this; omega)))
  rw [cyYLayer, hsplit]
  have hlt1 : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hlt0 : (⟨j - 1, by omega⟩ : Fin N) ≠ ⟨j, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hsub : (⟨j - 1 + 1, by omega⟩ : Fin N) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
  dsimp only [a₁, a₂]
  rw [cyYGate_conj_singleZ_left N hlt1, hsub]
  calc cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩ *
        (singleZ N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩) *
        cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩
      = (cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩ * singleZ N ⟨j, by omega⟩ *
          cyYGate N ⟨j - 1, by omega⟩ ⟨j, by omega⟩) * singleY N ⟨j + 1, by omega⟩ := by
          rw [Matrix.mul_assoc (cyYGate N _ _),
            Matrix.mul_assoc (singleZ N _) (singleY N _) (cyYGate N _ _),
            (cyYGate_comm_singleY N _ _ _).symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = (singleZ N ⟨j, by omega⟩ * singleY N ⟨j - 1, by omega⟩) * singleY N ⟨j + 1, by omega⟩ := by
          rw [cyYGate_conj_singleZ_right N hlt0]
    _ = singleY N ⟨j - 1, by omega⟩ * singleZ N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩ := by
          rw [← singleY_singleZ_comm N hlt0]

private lemma zLayer_conj_singleZ (N : ℕ) (j : Fin N) :
    zLayer N * singleZ N j * zLayer N = singleZ N j :=
  comm_layer_conj_of_comm _ (fun k => singleZ_mul_self N k)
    (fun a b => singleZ_comm N a b) _ _ (fun k _ => singleZ_comm N k j)

private lemma zLayer_conj_singleX (N : ℕ) (j : Fin N) :
    zLayer N * singleX N j * zLayer N = -singleX N j := by
  have hsplit := comm_layer_conj_one (fun k : Fin N => singleZ N k)
    (fun k => singleZ_mul_self N k) (fun a b => singleZ_comm N a b)
    (List.finRange N) (List.nodup_finRange N) j (List.mem_finRange j) (singleX N j)
    (fun k _ hk => (singleX_singleZ_comm N hk.symm).symm)
  rw [zLayer, hsplit, singleZ_mul_singleX_anti N j, Matrix.neg_mul, Matrix.mul_assoc,
    singleZ_mul_self N j, Matrix.mul_one]

private lemma zLayer_conj_singleY (N : ℕ) (j : Fin N) :
    zLayer N * singleY N j * zLayer N = -singleY N j := by
  have hsplit := comm_layer_conj_one (fun k : Fin N => singleZ N k)
    (fun k => singleZ_mul_self N k) (fun a b => singleZ_comm N a b)
    (List.finRange N) (List.nodup_finRange N) j (List.mem_finRange j) (singleY N j)
    (fun k _ hk => (singleY_singleZ_comm N hk.symm).symm)
  have hanti : singleZ N j * singleY N j = -(singleY N j * singleZ N j) := by
    rw [singleY_mul_singleZ_anti N j, neg_neg]
  rw [zLayer, hsplit, hanti, Matrix.neg_mul, Matrix.mul_assoc,
    singleZ_mul_self N j, Matrix.mul_one]

private lemma conj_invol_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A B : Matrix ι ι ℂ) (hU : U * U = 1) :
    U * (A * B) * U = (U * A * U) * (U * B * U) := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U U, hU, Matrix.one_mul]

private lemma zxxxzDisentangler_conj_decomp (N : ℕ) (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    zxxxzDisentangler N * O * (zxxxzDisentangler N)ᴴ =
    zLayer N * (cyYLayer N * (zxzDisentangler N * O * zxzDisentangler N) * cyYLayer N) *
      zLayer N := by
  unfold zxxxzDisentangler
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (zxzDisentangler_herm_invol N).1, (cyYLayer_herm_invol N).1, (zLayer_herm_invol N).1]
  simp only [Matrix.mul_assoc]

/-- **Concrete Disentangler Compilation (`U_N†` & `Ũ_N†`), Gate-Level Eq. (G6), Appendix F
Conjugations, Syndrome Correction, & Reduced `ZXXXZ` Threshold (Sec. VI, Apps. F & G)**:
For arbitrary qubit count `N`:
1. **`ZXZ` disentangler `U_N† = ∏ CZ_{k, k+1}`**:
   - Unitary and Hermitian (`(U_N†)ᴴ = U_N†`, `U_N† U_N = 1`);
   - Exact interior conjugations: `U_N† Z_j U_N = Z_j`, `U_N† X_j U_N = Z_{j-1} X_j Z_{j+1} = C_j`,
     `U_N† C_j U_N = X_j`;
   - Exact gate-level Eq. (G6) for arbitrary string length `2r + 3`:
     `U_N† G^{(0)}_{j, j+2r} U_N = Z_{j-1} G^{(0)}_{j, j+2r} Z_{j+2r+1} = S_{j-1, j+2r+1}`.
2. **`ZXXXZ` disentangler `Ũ_N† = (∏ Z_k)(∏ C_y Y_{k,k+1})(∏ CZ_{k,k+1})` (Fig. 13 & App. F)**:
   - Unitary (`Ũ_N† Ũ_N = Ũ_N Ũ_N† = 1`);
   - Exact arbitrary-`N` conjugations of ALL FIVE Appendix F operators:
     - Stabilizer `D_j = Z_{j-2} X_{j-1} X_j X_{j+1} Z_{j+2}`: `Ũ_N† D_j Ũ_N = +X_j` (p. 17);
     - `Z_j` error: `Ũ_N† Z_j Ũ_N = +Y_{j-1} Z_j Y_{j+1}` (p. 18);
     - `X_j` error: `Ũ_N† X_j Ũ_N = +Y_{j-2} X_{j-1} X_j X_{j+1} Y_{j+2}` (p. 17);
     - `X_j X_{j+1}` error: `Ũ_N† (X_j X_{j+1}) Ũ_N = +Y_{j-2} Z_{j-1} Z_{j+2} Y_{j+3}` (p. 19);
     - `C_j = Z_{j-1} X_j Z_{j+1}` error: `Ũ_N† C_j Ũ_N = -Y_{j-1} X_j Y_{j+1}` (p. 19).
3. **Appendix F Syndrome Correction (`QEC^X` Fig. 13a & `QEC^C` Fig. 13b)**:
   - `QEC^X` (`qecXZXXXZBool`) clears EVERY isolated `X_k` and `X_k X_{k+1}` syndrome in 1 layer;
   - `QEC^C` (`qecCZXXXZBool`) clears EVERY isolated `C_k` syndrome in 1 layer, clears `X_k` in 1
     layer whenever `3 ∣ k`, maps discarded `X_k` (`k ≢ 0 mod 3`) to a `C`-syndrome `{q-1, q+1}`
     on the `3ℤ` sublattice, and clears EVERY isolated `X_k` and `X_k X_{k+1}` syndrome in 2 layers
     under either subsequent `QEC^Z` (`maj3` at distance `7`) or subsequent `QEC^C`!
4. **Reduced `ZXXXZ` Z-error threshold bracket (`p̃_th ∈ (0.018, 0.019)`, App. F p. 18)**:
   - Exact 3-bit parity probability `tripledSyndromeProb p = 3 p (1 - p)^2 + p^3` from
     `Ũ_N† Z_j Ũ_N = Y_{j-1} Z_j Y_{j+1}`, with `∃ p̃_th ∈ [0.018, 0.019]` solving
     `fZ (fX (tripledSyndromeProb p̃_th)) = tripledSyndromeProb p̃_th` (matching `p̃_th = 0.018`). -/
theorem appendixF_zxz_and_zxxxz_disentangler_compilation_and_syndromes (N : ℕ) :
    -- (1) ZXZ disentangler U_N† and Eq. (G6)
    ((zxzDisentangler N)ᴴ = zxzDisentangler N ∧ zxzDisentangler N * zxzDisentangler N = 1 ∧
     (∀ j : Fin N, zxzDisentangler N * singleZ N j * zxzDisentangler N = singleZ N j) ∧
     (∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N),
       let Cj := singleZ N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩
       zxzDisentangler N * singleX N ⟨j, by omega⟩ * zxzDisentangler N = Cj ∧
       zxzDisentangler N * Cj * zxzDisentangler N = singleX N ⟨j, by omega⟩) ∧
     (∀ (j r : ℕ) (hj1 : 1 ≤ j) (hjr : j + 2 * r + 1 < N),
       zxzDisentangler N * xEvenChain N j r (by omega) * zxzDisentangler N =
         singleZ N ⟨j - 1, by omega⟩ * xEvenChain N j r (by omega) *
           singleZ N ⟨j + 2 * r + 1, hjr⟩)) ∧
    -- (2) ZXXXZ disentangler Ũ_N† and all 5 Appendix F conjugations
    ((zxxxzDisentangler N * (zxxxzDisentangler N)ᴴ = 1 ∧
      (zxxxzDisentangler N)ᴴ * zxxxzDisentangler N = 1) ∧
     (∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N),
       zxxxzDisentangler N * singleZ N ⟨j, by omega⟩ * (zxxxzDisentangler N)ᴴ =
         singleY N ⟨j - 1, by omega⟩ * singleZ N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩) ∧
     (∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N),
       let Cj := singleZ N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩
       zxxxzDisentangler N * Cj * (zxxxzDisentangler N)ᴴ =
         -(singleY N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩)) ∧
     (∀ (j : ℕ) (hj2 : 2 ≤ j) (hjN : j + 2 < N),
       let Dj := singleZ N ⟨j - 2, by omega⟩ * singleX N ⟨j - 1, by omega⟩ *
         singleX N ⟨j, by omega⟩ * singleX N ⟨j + 1, by omega⟩ * singleZ N ⟨j + 2, by omega⟩
       zxxxzDisentangler N * Dj * (zxxxzDisentangler N)ᴴ = singleX N ⟨j, by omega⟩) ∧
     (∀ (j : ℕ) (hj2 : 2 ≤ j) (hjN : j + 2 < N),
       zxxxzDisentangler N * singleX N ⟨j, by omega⟩ * (zxxxzDisentangler N)ᴴ =
         singleY N ⟨j - 2, by omega⟩ * singleX N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ *
           singleX N ⟨j + 1, by omega⟩ * singleY N ⟨j + 2, by omega⟩) ∧
     (∀ (j : ℕ) (hj2 : 2 ≤ j) (hjN : j + 3 < N),
       zxxxzDisentangler N * (singleX N ⟨j, by omega⟩ * singleX N ⟨j + 1, by omega⟩) *
           (zxxxzDisentangler N)ᴴ =
         singleY N ⟨j - 2, by omega⟩ * singleZ N ⟨j - 1, by omega⟩ *
           singleZ N ⟨j + 2, by omega⟩ * singleY N ⟨j + 3, by omega⟩)) ∧
    -- (3) Appendix F syndrome correction for QEC^X (Fig. 13a) & QEC^C (Fig. 13b)
    ((∀ k j : ℤ,
        qecXZXXXZBool (fun m => decide (m = k - 2 ∨ m = k + 2)) j = false ∧
        qecXZXXXZBool (fun m => decide (m = k - 2 ∨ m = k - 1 ∨ m = k + 2 ∨ m = k + 3)) j = false) ∧
     (∀ k j : ℤ, qecCZXXXZBool (fun m => decide (m = k - 1 ∨ m = k + 1)) j = false) ∧
     (∀ k m : ℤ,
        let sx : ℤ → Bool := fun r => decide (r = k - 2 ∨ r = k + 2)
        let sxx : ℤ → Bool := fun r => decide (r = k - 2 ∨ r = k - 1 ∨ r = k + 2 ∨ r = k + 3)
        let yx : ℤ → Bool := fun q => qecCZXXXZBool sx (3 * q)
        let yxx : ℤ → Bool := fun q => qecCZXXXZBool sxx (3 * q)
        (k % 3 = 0 → yx m = false) ∧
        maj3 (yx (m - 7)) (yx m) (yx (m + 7)) = false ∧
        qecCZXXXZBool yx m = false ∧
        maj3 (yxx (m - 7)) (yxx m) (yxx (m + 7)) = false ∧
        qecCZXXXZBool yxx m = false)) ∧
    -- (4) Tripled Z-error syndrome probability & reduced threshold p̃_th ∈ [0.018, 0.019]
    ((∀ p : ℝ, (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if xor (xor a b) c then bernW p a * bernW p b * bernW p c else 0) =
        tripledSyndromeProb p) ∧
     (∃ p_tilde ∈ Set.Icc (18 / 1000 : ℝ) (19 / 1000),
        fZ (fX (tripledSyndromeProb p_tilde)) = tripledSyndromeProb p_tilde)) := by
  have hcz := zxzDisentangler_herm_invol N
  have hcy := cyYLayer_herm_invol N
  have hz := zLayer_herm_invol N
  have hpart1 : (zxzDisentangler N)ᴴ = zxzDisentangler N ∧
      zxzDisentangler N * zxzDisentangler N = 1 ∧
      (∀ j : Fin N, zxzDisentangler N * singleZ N j * zxzDisentangler N = singleZ N j) ∧
      (∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N),
        let Cj := singleZ N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩
        zxzDisentangler N * singleX N ⟨j, by omega⟩ * zxzDisentangler N = Cj ∧
        zxzDisentangler N * Cj * zxzDisentangler N = singleX N ⟨j, by omega⟩) ∧
      (∀ (j r : ℕ) (hj1 : 1 ≤ j) (hjr : j + 2 * r + 1 < N),
        zxzDisentangler N * xEvenChain N j r (by omega) * zxzDisentangler N =
          singleZ N ⟨j - 1, by omega⟩ * xEvenChain N j r (by omega) *
            singleZ N ⟨j + 2 * r + 1, hjr⟩) := by
    refine ⟨hcz.1, hcz.2, zxzDisentangler_conj_singleZ N, ?_, ?_⟩
    · intro j hj1 hj2
      have hX := zxzDisentangler_conj_singleX N j hj1 hj2
      refine ⟨hX, ?_⟩
      calc zxzDisentangler N *
            (singleZ N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩) *
            zxzDisentangler N
          = zxzDisentangler N * (zxzDisentangler N * singleX N ⟨j, by omega⟩ * zxzDisentangler N) *
              zxzDisentangler N := by rw [hX]
        _ = (zxzDisentangler N * zxzDisentangler N) * singleX N ⟨j, by omega⟩ *
              (zxzDisentangler N * zxzDisentangler N) := by simp only [Matrix.mul_assoc]
        _ = singleX N ⟨j, by omega⟩ := by rw [hcz.2, Matrix.one_mul, Matrix.mul_one]
    · intro j r hj1 hjr
      induction r with
      | zero =>
        simpa [xEvenChain] using zxzDisentangler_conj_singleX N j hj1 hjr
      | succ r ih =>
        unfold xEvenChain
        rw [conj_invol_mul _ _ _ hcz.2, ih (by omega),
          zxzDisentangler_conj_singleX N (j + 2 * (r + 1)) (by omega) hjr]
        have hidx : (⟨j + 2 * (r + 1) - 1, by omega⟩ : Fin N) = ⟨j + 2 * r + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        calc singleZ N ⟨j - 1, by omega⟩ * xEvenChain N j r (by omega) *
              singleZ N ⟨j + 2 * r + 1, by omega⟩ *
              (singleZ N ⟨j + 2 * r + 1, by omega⟩ * singleX N ⟨j + 2 * (r + 1), by omega⟩ *
                singleZ N ⟨j + 2 * (r + 1) + 1, hjr⟩)
            = singleZ N ⟨j - 1, by omega⟩ * xEvenChain N j r (by omega) *
              (singleZ N ⟨j + 2 * r + 1, by omega⟩ * singleZ N ⟨j + 2 * r + 1, by omega⟩) *
              singleX N ⟨j + 2 * (r + 1), by omega⟩ * singleZ N ⟨j + 2 * (r + 1) + 1, hjr⟩ := by
                simp only [Matrix.mul_assoc]
          _ = singleZ N ⟨j - 1, by omega⟩ *
              (xEvenChain N j r (by omega) * singleX N ⟨j + 2 * (r + 1), by omega⟩) *
              singleZ N ⟨j + 2 * (r + 1) + 1, hjr⟩ := by
                rw [singleZ_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hUtilde_unit : zxxxzDisentangler N * (zxxxzDisentangler N)ᴴ = 1 ∧
      (zxxxzDisentangler N)ᴴ * zxxxzDisentangler N = 1 := by
    have hR : zxxxzDisentangler N * (zxxxzDisentangler N)ᴴ = 1 := by
      have h1 := zxxxzDisentangler_conj_decomp N 1
      rw [Matrix.mul_one] at h1
      rw [h1, Matrix.mul_one, hcz.2, Matrix.mul_one, hcy.2, Matrix.mul_one, hz.2]
    have hL : (zxxxzDisentangler N)ᴴ * zxxxzDisentangler N = 1 := by
      unfold zxxxzDisentangler
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hcz.1, hcy.1, hz.1]
      calc zxzDisentangler N * (cyYLayer N * zLayer N) * (zLayer N * cyYLayer N * zxzDisentangler N)
          = zxzDisentangler N * cyYLayer N * (zLayer N * zLayer N) * cyYLayer N *
              zxzDisentangler N := by simp only [Matrix.mul_assoc]
        _ = zxzDisentangler N * (cyYLayer N * cyYLayer N) * zxzDisentangler N := by
              rw [hz.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hcy.2, Matrix.mul_one, hcz.2]
    exact ⟨hR, hL⟩
  have hUtilde_Z : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N),
      zxxxzDisentangler N * singleZ N ⟨j, by omega⟩ * (zxxxzDisentangler N)ᴴ =
        singleY N ⟨j - 1, by omega⟩ * singleZ N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩ := by
    intro j hj1 hj2
    rw [zxxxzDisentangler_conj_decomp, zxzDisentangler_conj_singleZ,
      cyYLayer_conj_singleZ N j hj1 hj2, conj_invol_mul _ _ _ hz.2, conj_invol_mul _ _ _ hz.2,
      zLayer_conj_singleY, zLayer_conj_singleZ, zLayer_conj_singleY]
    simp
  have hUtilde_C : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N),
      let Cj := singleZ N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleZ N ⟨j + 1, by omega⟩
      zxxxzDisentangler N * Cj * (zxxxzDisentangler N)ᴴ =
        -(singleY N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ * singleY N ⟨j + 1, by omega⟩) := by
    intro j hj1 hj2; dsimp only
    rw [zxxxzDisentangler_conj_decomp, (hpart1.2.2.2.1 j hj1 hj2).2,
      cyYLayer_conj_singleX N j hj1 hj2, conj_invol_mul _ _ _ hz.2, conj_invol_mul _ _ _ hz.2,
      zLayer_conj_singleY, zLayer_conj_singleX, zLayer_conj_singleY]
    simp
  have hUtilde_D : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjN : j + 2 < N),
      let Dj := singleZ N ⟨j - 2, by omega⟩ * singleX N ⟨j - 1, by omega⟩ *
        singleX N ⟨j, by omega⟩ * singleX N ⟨j + 1, by omega⟩ * singleZ N ⟨j + 2, by omega⟩
      zxxxzDisentangler N * Dj * (zxxxzDisentangler N)ᴴ = singleX N ⟨j, by omega⟩ := by
    intro j hj2 hjN; dsimp only
    let i0 : Fin N := ⟨j - 2, by omega⟩
    let i1 : Fin N := ⟨j - 1, by omega⟩
    let i2 : Fin N := ⟨j, by omega⟩
    let i3 : Fin N := ⟨j + 1, by omega⟩
    let i4 : Fin N := ⟨j + 2, by omega⟩
    have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i2, i3] at this; omega
    have hcz_D : zxzDisentangler N *
        (singleZ N i0 * singleX N i1 * singleX N i2 * singleX N i3 * singleZ N i4) *
        zxzDisentangler N = -(singleY N i1 * singleX N i2 * singleY N i3) := by
      rw [conj_invol_mul _ _ _ hcz.2, conj_invol_mul _ _ _ hcz.2,
        conj_invol_mul _ _ _ hcz.2, conj_invol_mul _ _ _ hcz.2,
        zxzDisentangler_conj_singleZ N i0, zxzDisentangler_conj_singleZ N i4,
        zxzDisentangler_conj_singleX N (j - 1) (by omega) (by omega),
        zxzDisentangler_conj_singleX N j (by omega) (by omega),
        zxzDisentangler_conj_singleX N (j + 1) (by omega) (by omega)]
      have he0 : (⟨j - 1 - 1, by omega⟩ : Fin N) = i0 := Fin.ext (by dsimp only [i0]; omega)
      have he1 : (⟨j - 1 + 1, by omega⟩ : Fin N) = i2 := Fin.ext (by dsimp only [i2]; omega)
      have he2 : (⟨j + 1 - 1, by omega⟩ : Fin N) = i2 := Fin.ext rfl
      have he3 : (⟨j + 1 + 1, by omega⟩ : Fin N) = i4 := Fin.ext rfl
      rw [he0, he1, he2, he3]
      change singleZ N i0 * (singleZ N i0 * singleX N i1 * singleZ N i2) *
          (singleZ N i1 * singleX N i2 * singleZ N i3) *
          (singleZ N i2 * singleX N i3 * singleZ N i4) * singleZ N i4 = _
      have hL : singleZ N i0 * (singleZ N i0 * singleX N i1 * singleZ N i2) =
          singleX N i1 * singleZ N i2 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, singleZ_mul_self, Matrix.one_mul]
      have hR : (singleZ N i2 * singleX N i3 * singleZ N i4) * singleZ N i4 =
          singleZ N i2 * singleX N i3 := by
        rw [Matrix.mul_assoc, singleZ_mul_self, Matrix.mul_one]
      rw [hL, Matrix.mul_assoc _ _ (singleZ N i4), hR]
      calc singleX N i1 * singleZ N i2 * (singleZ N i1 * singleX N i2 * singleZ N i3) *
            (singleZ N i2 * singleX N i3)
          = singleX N i1 * (singleZ N i2 * singleZ N i1) * singleX N i2 *
            (singleZ N i3 * singleZ N i2) * singleX N i3 := by simp only [Matrix.mul_assoc]
        _ = (singleX N i1 * singleZ N i1) * (singleZ N i2 * singleX N i2 * singleZ N i2) *
            (singleZ N i3 * singleX N i3) := by
              rw [singleZ_comm N i2 i1, singleZ_comm N i3 i2]; simp only [Matrix.mul_assoc]
        _ = ((-Complex.I) • singleY N i1) * (-singleX N i2) * (Complex.I • singleY N i3) := by
              rw [singleX_mul_singleZ N i1, singleZ_mul_singleX N i3,
                singleZ_mul_singleX_anti N i2, Matrix.neg_mul,
                Matrix.mul_assoc (singleX N i2) (singleZ N i2) (singleZ N i2),
                singleZ_mul_self N i2, Matrix.mul_one]
        _ = -(singleY N i1 * singleX N i2 * singleY N i3) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
                Matrix.mul_neg, Matrix.neg_mul, smul_neg]
              have hcI : Complex.I * (-Complex.I) = (1 : ℂ) := by
                rw [mul_neg, Complex.I_mul_I, neg_neg]
              rw [hcI, one_smul]
    rw [zxxxzDisentangler_conj_decomp, hcz_D, Matrix.mul_neg, Matrix.neg_mul,
      conj_invol_mul _ _ _ hcy.2, conj_invol_mul _ _ _ hcy.2,
      cyYLayer_conj_singleY N i1, cyYLayer_conj_singleX N j (by omega) (by omega),
      cyYLayer_conj_singleY N i3]
    have hmid : singleY N i1 * (singleY N i1 * singleX N i2 * singleY N i3) * singleY N i3 =
        singleX N i2 := by
      calc singleY N i1 * (singleY N i1 * singleX N i2 * singleY N i3) * singleY N i3
          = (singleY N i1 * singleY N i1) * singleX N i2 * (singleY N i3 * singleY N i3) := by
              simp only [Matrix.mul_assoc]
        _ = singleX N i2 := by rw [singleY_mul_self, singleY_mul_self, Matrix.one_mul, Matrix.mul_one]
    change zLayer N * -(singleY N i1 * (singleY N i1 * singleX N i2 * singleY N i3) * singleY N i3) *
      zLayer N = singleX N i2
    rw [hmid, Matrix.mul_neg, Matrix.neg_mul, zLayer_conj_singleX N i2, neg_neg]
  have hUtilde_X : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjN : j + 2 < N),
      zxxxzDisentangler N * singleX N ⟨j, by omega⟩ * (zxxxzDisentangler N)ᴴ =
        singleY N ⟨j - 2, by omega⟩ * singleX N ⟨j - 1, by omega⟩ * singleX N ⟨j, by omega⟩ *
          singleX N ⟨j + 1, by omega⟩ * singleY N ⟨j + 2, by omega⟩ := by
    intro j hj2 hjN
    let i0 : Fin N := ⟨j - 2, by omega⟩
    let i1 : Fin N := ⟨j - 1, by omega⟩
    let i2 : Fin N := ⟨j, by omega⟩
    let i3 : Fin N := ⟨j + 1, by omega⟩
    let i4 : Fin N := ⟨j + 2, by omega⟩
    have hcy_C : cyYLayer N * (singleZ N i1 * singleX N i2 * singleZ N i3) * cyYLayer N =
        -(singleY N i0 * singleX N i1 * singleX N i2 * singleX N i3 * singleY N i4) := by
      rw [conj_invol_mul _ _ _ hcy.2, conj_invol_mul _ _ _ hcy.2,
        cyYLayer_conj_singleZ N (j - 1) (by omega) (by omega),
        cyYLayer_conj_singleX N j (by omega) (by omega),
        cyYLayer_conj_singleZ N (j + 1) (by omega) (by omega)]
      have he0 : (⟨j - 1 - 1, by omega⟩ : Fin N) = i0 := Fin.ext (by dsimp only [i0]; omega)
      have he1 : (⟨j - 1 + 1, by omega⟩ : Fin N) = i2 := Fin.ext (by dsimp only [i2]; omega)
      have he2 : (⟨j + 1 - 1, by omega⟩ : Fin N) = i2 := Fin.ext rfl
      have he3 : (⟨j + 1 + 1, by omega⟩ : Fin N) = i4 := Fin.ext rfl
      rw [he0, he1, he2, he3]
      change (singleY N i0 * singleZ N i1 * singleY N i2) *
          (singleY N i1 * singleX N i2 * singleY N i3) *
          (singleY N i2 * singleZ N i3 * singleY N i4) = _
      calc (singleY N i0 * singleZ N i1 * singleY N i2) *
            (singleY N i1 * singleX N i2 * singleY N i3) *
            (singleY N i2 * singleZ N i3 * singleY N i4)
          = singleY N i0 * singleZ N i1 * (singleY N i2 * singleY N i1) * singleX N i2 *
            (singleY N i3 * singleY N i2) * singleZ N i3 * singleY N i4 := by
              simp only [Matrix.mul_assoc]
        _ = singleY N i0 * (singleZ N i1 * singleY N i1) *
            (singleY N i2 * singleX N i2 * singleY N i2) *
            (singleY N i3 * singleZ N i3) * singleY N i4 := by
              rw [singleY_comm N i2 i1, singleY_comm N i3 i2]; simp only [Matrix.mul_assoc]
        _ = singleY N i0 * ((-Complex.I) • singleX N i1) * (-singleX N i2) *
            (Complex.I • singleX N i3) * singleY N i4 := by
              rw [singleZ_mul_singleY N i1, singleY_mul_singleZ N i3,
                singleY_mul_singleX_anti N i2, Matrix.neg_mul,
                Matrix.mul_assoc (singleX N i2) (singleY N i2) (singleY N i2),
                singleY_mul_self N i2, Matrix.mul_one]
        _ = -(singleY N i0 * singleX N i1 * singleX N i2 * singleX N i3 * singleY N i4) := by
              simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.mul_neg,
                Matrix.neg_mul, smul_neg]
              have hcI : Complex.I * (-Complex.I) = (1 : ℂ) := by
                rw [mul_neg, Complex.I_mul_I, neg_neg]
              rw [hcI, one_smul]
    rw [zxxxzDisentangler_conj_decomp, zxzDisentangler_conj_singleX N j (by omega) (by omega)]
    change zLayer N * (cyYLayer N * (singleZ N i1 * singleX N i2 * singleZ N i3) * cyYLayer N) *
      zLayer N = _
    rw [hcy_C, Matrix.mul_neg, Matrix.neg_mul,
      conj_invol_mul _ _ _ hz.2, conj_invol_mul _ _ _ hz.2,
      conj_invol_mul _ _ _ hz.2, conj_invol_mul _ _ _ hz.2,
      zLayer_conj_singleY, zLayer_conj_singleX, zLayer_conj_singleX,
      zLayer_conj_singleX, zLayer_conj_singleY]
    simp; rfl
  have hUtilde_XX : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjN : j + 3 < N),
      zxxxzDisentangler N * (singleX N ⟨j, by omega⟩ * singleX N ⟨j + 1, by omega⟩) *
          (zxxxzDisentangler N)ᴴ =
        singleY N ⟨j - 2, by omega⟩ * singleZ N ⟨j - 1, by omega⟩ *
          singleZ N ⟨j + 2, by omega⟩ * singleY N ⟨j + 3, by omega⟩ := by
    intro j hj2 hjN
    have hmul : zxxxzDisentangler N * (singleX N ⟨j, by omega⟩ * singleX N ⟨j + 1, by omega⟩) *
        (zxxxzDisentangler N)ᴴ =
        (zxxxzDisentangler N * singleX N ⟨j, by omega⟩ * (zxxxzDisentangler N)ᴴ) *
        (zxxxzDisentangler N * singleX N ⟨j + 1, by omega⟩ * (zxxxzDisentangler N)ᴴ) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (zxxxzDisentangler N)ᴴ (zxxxzDisentangler N),
        hUtilde_unit.2, Matrix.one_mul]
    rw [hmul, hUtilde_X j hj2 (by omega), hUtilde_X (j + 1) (by omega) hjN]
    let i0 : Fin N := ⟨j - 2, by omega⟩
    let i1 : Fin N := ⟨j - 1, by omega⟩
    let i2 : Fin N := ⟨j, by omega⟩
    let i3 : Fin N := ⟨j + 1, by omega⟩
    let i4 : Fin N := ⟨j + 2, by omega⟩
    let i5 : Fin N := ⟨j + 3, by omega⟩
    have he1 : (⟨j + 1 - 2, by omega⟩ : Fin N) = i1 := Fin.ext rfl
    have he2 : (⟨j + 1 - 1, by omega⟩ : Fin N) = i2 := Fin.ext rfl
    have he4 : (⟨j + 1 + 1, by omega⟩ : Fin N) = i4 := Fin.ext rfl
    have he5 : (⟨j + 1 + 2, by omega⟩ : Fin N) = i5 := Fin.ext rfl
    rw [he1, he2, he4, he5]
    change (singleY N i0 * singleX N i1 * singleX N i2 * singleX N i3 * singleY N i4) *
      (singleY N i1 * singleX N i2 * singleX N i3 * singleX N i4 * singleY N i5) =
      singleY N i0 * singleZ N i1 * singleZ N i4 * singleY N i5
    have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
    have h24 : i2 ≠ i4 := fun h => by have := congrArg Fin.val h; dsimp [i2, i4] at this; omega
    have h34 : i3 ≠ i4 := fun h => by have := congrArg Fin.val h; dsimp [i3, i4] at this; omega
    have hswap1 : singleX N i2 * singleX N i3 * singleY N i4 * singleY N i1 =
        singleY N i1 * singleX N i2 * singleX N i3 * singleY N i4 := by
      calc singleX N i2 * singleX N i3 * singleY N i4 * singleY N i1
          = singleX N i2 * singleX N i3 * (singleY N i1 * singleY N i4) := by
              rw [Matrix.mul_assoc, singleY_comm N i4 i1]
        _ = singleX N i2 * (singleY N i1 * singleX N i3) * singleY N i4 := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (singleX N i3) (singleY N i1),
                ← singleY_singleX_comm N h13, Matrix.mul_assoc]
        _ = singleY N i1 * singleX N i2 * singleX N i3 * singleY N i4 := by
              simp only [← Matrix.mul_assoc]; rw [singleY_singleX_comm N h12]
    have hswap2 : singleY N i4 * singleX N i2 * singleX N i3 =
        singleX N i2 * singleX N i3 * singleY N i4 := by
      rw [singleY_singleX_comm N h24.symm, Matrix.mul_assoc, singleY_singleX_comm N h34.symm,
        ← Matrix.mul_assoc]
    calc (singleY N i0 * singleX N i1 * singleX N i2 * singleX N i3 * singleY N i4) *
          (singleY N i1 * singleX N i2 * singleX N i3 * singleX N i4 * singleY N i5)
        = singleY N i0 * singleX N i1 *
            (singleX N i2 * singleX N i3 * singleY N i4 * singleY N i1) *
            singleX N i2 * singleX N i3 * singleX N i4 * singleY N i5 := by
              simp only [Matrix.mul_assoc]
      _ = singleY N i0 * (singleX N i1 * singleY N i1) *
            (singleX N i2 * singleX N i3 * (singleY N i4 * singleX N i2 * singleX N i3)) *
            singleX N i4 * singleY N i5 := by rw [hswap1]; simp only [Matrix.mul_assoc]
      _ = singleY N i0 * (singleX N i1 * singleY N i1) *
            ((singleX N i2 * singleX N i3 * singleX N i2 * singleX N i3) * singleY N i4) *
            singleX N i4 * singleY N i5 := by rw [hswap2]; simp only [Matrix.mul_assoc]
      _ = singleY N i0 * (singleX N i1 * singleY N i1) * (singleY N i4 * singleX N i4) *
            singleY N i5 := by
              have hxx : singleX N i2 * singleX N i3 * singleX N i2 * singleX N i3 = 1 := by
                rw [Matrix.mul_assoc (singleX N i2) (singleX N i3), singleX_comm N i3 i2,
                  ← Matrix.mul_assoc, singleX_mul_self, Matrix.one_mul, singleX_mul_self]
              rw [hxx, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = singleY N i0 * singleZ N i1 * singleZ N i4 * singleY N i5 := by
              rw [singleX_mul_singleY N i1, singleY_mul_singleX N i4]
              simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
              have hcI : (-Complex.I) * Complex.I = (1 : ℂ) := by
                rw [neg_mul, Complex.I_mul_I, neg_neg]
              rw [hcI, one_smul]
  -- (3) Appendix F syndrome correction
  have hpart3 :
      (∀ k j : ℤ,
        qecXZXXXZBool (fun m => decide (m = k - 2 ∨ m = k + 2)) j = false ∧
        qecXZXXXZBool (fun m => decide (m = k - 2 ∨ m = k - 1 ∨ m = k + 2 ∨ m = k + 3)) j = false) ∧
      (∀ k j : ℤ, qecCZXXXZBool (fun m => decide (m = k - 1 ∨ m = k + 1)) j = false) ∧
      (∀ k m : ℤ,
        let sx : ℤ → Bool := fun r => decide (r = k - 2 ∨ r = k + 2)
        let sxx : ℤ → Bool := fun r => decide (r = k - 2 ∨ r = k - 1 ∨ r = k + 2 ∨ r = k + 3)
        let yx : ℤ → Bool := fun q => qecCZXXXZBool sx (3 * q)
        let yxx : ℤ → Bool := fun q => qecCZXXXZBool sxx (3 * q)
        (k % 3 = 0 → yx m = false) ∧
        maj3 (yx (m - 7)) (yx m) (yx (m + 7)) = false ∧
        qecCZXXXZBool yx m = false ∧
        maj3 (yxx (m - 7)) (yxx m) (yxx (m + 7)) = false ∧
        qecCZXXXZBool yxx m = false) := by
    have hqx : ∀ k j : ℤ,
        qecXZXXXZBool (fun m => decide (m = k - 2 ∨ m = k + 2)) j = false := by
      intro k j; unfold qecXZXXXZBool gXBool
      by_cases h1 : j - 8 = k - 2 ∨ j - 8 = k + 2 <;>
      by_cases h2 : j - 4 = k - 2 ∨ j - 4 = k + 2 <;>
      by_cases h3 : j = k - 2 ∨ j = k + 2 <;>
      by_cases h4 : j + 4 = k - 2 ∨ j + 4 = k + 2 <;>
      by_cases h5 : j + 8 = k - 2 ∨ j + 8 = k + 2 <;>
      (simp only [h1, h2, h3, h4, h5, decide_true, decide_false]; first | rfl | omega)
    have hqxx : ∀ k j : ℤ,
        qecXZXXXZBool (fun m => decide (m = k - 2 ∨ m = k - 1 ∨ m = k + 2 ∨ m = k + 3)) j = false := by
      intro k j
      by_cases hpar : (j - (k - 2)) % 2 = 0
      · have heq : ∀ s : ℤ, (s - (k - 2)) % 2 = 0 →
            decide (s = k - 2 ∨ s = k - 1 ∨ s = k + 2 ∨ s = k + 3) =
            decide (s = k - 2 ∨ s = k + 2) := by
          intro s hs; simp only [decide_eq_decide]; omega
        have h := hqx k j
        unfold qecXZXXXZBool at h ⊢; dsimp only at h ⊢
        rw [heq (j - 8) (by omega), heq (j - 4) (by omega), heq j (by omega),
          heq (j + 4) (by omega), heq (j + 8) (by omega)]
        exact h
      · have heq : ∀ s : ℤ, (s - (k - 2)) % 2 ≠ 0 →
            decide (s = k - 2 ∨ s = k - 1 ∨ s = k + 2 ∨ s = k + 3) =
            decide (s = (k + 1) - 2 ∨ s = (k + 1) + 2) := by
          intro s hs; simp only [decide_eq_decide]; omega
        have h := hqx (k + 1) j
        unfold qecXZXXXZBool at h ⊢; dsimp only at h ⊢
        rw [heq (j - 8) (by omega), heq (j - 4) (by omega), heq j (by omega),
          heq (j + 4) (by omega), heq (j + 8) (by omega)]
        exact h
    have hqc_C : ∀ k j : ℤ, qecCZXXXZBool (fun m => decide (m = k - 1 ∨ m = k + 1)) j = false := by
      intro k j; unfold qecCZXXXZBool gXBool
      by_cases h1 : j - 4 = k - 1 ∨ j - 4 = k + 1 <;>
      by_cases h2 : j - 2 = k - 1 ∨ j - 2 = k + 1 <;>
      by_cases h3 : j = k - 1 ∨ j = k + 1 <;>
      by_cases h4 : j + 2 = k - 1 ∨ j + 2 = k + 1 <;>
      by_cases h5 : j + 4 = k - 1 ∨ j + 4 = k + 1 <;>
      (simp only [h1, h2, h3, h4, h5, decide_true, decide_false]; first | rfl | omega)
    have hqc_X_char : ∀ k j : ℤ,
        qecCZXXXZBool (fun r => decide (r = k - 2 ∨ r = k + 2)) j =
        decide (j = k - 4 ∨ j = k - 2 ∨ j = k + 2 ∨ j = k + 4) := by
      intro k j; unfold qecCZXXXZBool gXBool
      by_cases h1 : j - 4 = k - 2 ∨ j - 4 = k + 2 <;>
      by_cases h2 : j - 2 = k - 2 ∨ j - 2 = k + 2 <;>
      by_cases h3 : j = k - 2 ∨ j = k + 2 <;>
      by_cases h4 : j + 2 = k - 2 ∨ j + 2 = k + 2 <;>
      by_cases h5 : j + 4 = k - 2 ∨ j + 4 = k + 2 <;>
      (simp only [h1, h2, h3, h4, h5, decide_true, decide_false];
       first
       | omega
       | (rw [decide_eq_true (by omega)]; rfl)
       | (rw [decide_eq_false (by omega)]; rfl))
    have hqc_XX_char : ∀ k j : ℤ,
        qecCZXXXZBool (fun r => decide (r = k - 2 ∨ r = k - 1 ∨ r = k + 2 ∨ r = k + 3)) j =
        (if (j - k) % 2 = 0 then
          decide (j = k - 4 ∨ j = k - 2 ∨ j = k + 2 ∨ j = k + 4)
        else
          decide (j = k - 3 ∨ j = k - 1 ∨ j = k + 3 ∨ j = k + 5)) := by
      intro k j
      by_cases hpar : (j - k) % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have heq : ∀ s : ℤ, (s - k) % 2 = 0 →
            decide (s = k - 2 ∨ s = k - 1 ∨ s = k + 2 ∨ s = k + 3) =
            decide (s = k - 2 ∨ s = k + 2) := by
          intro s hs; simp only [decide_eq_decide]; omega
        rw [← hqc_X_char k j]; unfold qecCZXXXZBool; dsimp only
        rw [heq (j - 4) (by omega), heq (j - 2) (by omega), heq j (by omega),
          heq (j + 2) (by omega), heq (j + 4) (by omega)]
      · simp only [hpar, ↓reduceIte]
        have heq : ∀ s : ℤ, (s - k) % 2 ≠ 0 →
            decide (s = k - 2 ∨ s = k - 1 ∨ s = k + 2 ∨ s = k + 3) =
            decide (s = (k + 1) - 2 ∨ s = (k + 1) + 2) := by
          intro s hs; simp only [decide_eq_decide]; omega
        have h := hqc_X_char (k + 1) j
        have hrhs : decide (j = k + 1 - 4 ∨ j = k + 1 - 2 ∨ j = k + 1 + 2 ∨ j = k + 1 + 4) =
            decide (j = k - 3 ∨ j = k - 1 ∨ j = k + 3 ∨ j = k + 5) := by
          simp only [decide_eq_decide]; omega
        rw [← hrhs, ← h]; unfold qecCZXXXZBool; dsimp only
        rw [heq (j - 4) (by omega), heq (j - 2) (by omega), heq j (by omega),
          heq (j + 2) (by omega), heq (j + 4) (by omega)]
    refine ⟨fun k j => ⟨hqx k j, hqxx k j⟩, hqc_C, ?_⟩
    intro k m
    dsimp only
    have hyx_eq : ∀ q : ℤ, qecCZXXXZBool (fun r => decide (r = k - 2 ∨ r = k + 2)) (3 * q) =
        if k % 3 = 0 then false
        else if k % 3 = 1 then decide (q = k / 3 - 1 ∨ q = k / 3 + 1)
        else decide (q = (k / 3 + 1) - 1 ∨ q = (k / 3 + 1) + 1) := by
      intro q
      rw [hqc_X_char k (3 * q)]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · simp only [h0, ↓reduceIte, decide_eq_false_iff_not]; omega
      · simp only [h1, one_ne_zero, ↓reduceIte, decide_eq_decide]; omega
      · simp only [h2, (by decide : (2 : ℤ) ≠ 0), (by decide : (2 : ℤ) ≠ 1),
          ↓reduceIte, decide_eq_decide]; omega
    have hyxx_eq : ∀ q : ℤ,
        qecCZXXXZBool (fun r => decide (r = k - 2 ∨ r = k - 1 ∨ r = k + 2 ∨ r = k + 3)) (3 * q) =
        if k % 3 = 0 then decide (q = k / 3 - 1 ∨ q = k / 3 + 1)
        else if k % 3 = 1 then
          decide (q = k / 3 - 1 ∨ q = k / 3 ∨ q = k / 3 + 1 ∨ q = k / 3 + 2)
        else decide (q = (k / 3 + 1) - 1 ∨ q = (k / 3 + 1) + 1) := by
      intro q
      rw [hqc_XX_char k (3 * q)]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · simp only [h0, ↓reduceIte]
        split_ifs with hp <;> simp only [decide_eq_decide] <;> omega
      · simp only [h1, one_ne_zero, ↓reduceIte]
        split_ifs with hp <;> simp only [decide_eq_decide] <;> omega
      · simp only [h2, (by decide : (2 : ℤ) ≠ 0), (by decide : (2 : ℤ) ≠ 1), ↓reduceIte]
        split_ifs with hp <;> simp only [decide_eq_decide] <;> omega
    have hmaj_small : ∀ (c : ℤ) (S : ℤ → Bool),
        (∀ q, S q = true → c ≤ q ∧ q ≤ c + 3) →
        maj3 (S (m - 7)) (S m) (S (m + 7)) = false := by
      intro c S hS
      cases h1 : S (m - 7) <;> cases h2 : S m <;> cases h3 : S (m + 7)
      all_goals first | rfl | (
        exfalso;
        first
        | (have ha := hS (m - 7) h1; have hb := hS m h2; omega)
        | (have ha := hS (m - 7) h1; have hb := hS (m + 7) h3; omega)
        | (have ha := hS m h2; have hb := hS (m + 7) h3; omega))
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    refine ⟨fun h0 => by rw [hyx_eq]; simp [h0], ?_, ?_, ?_, ?_⟩
    · apply hmaj_small (k / 3 - 1)
      intro q hq; rw [hyx_eq] at hq
      rcases hmod with h0 | h1 | h2
      · simp [h0] at hq
      · simp only [h1, one_ne_zero, ↓reduceIte, decide_eq_true_eq] at hq; omega
      · simp only [h2, (by decide : (2 : ℤ) ≠ 0), (by decide : (2 : ℤ) ≠ 1),
          ↓reduceIte, decide_eq_true_eq] at hq; omega
    · rcases hmod with h0 | h1 | h2
      · have hfn : (fun q => qecCZXXXZBool (fun r => decide (r = k - 2 ∨ r = k + 2)) (3 * q)) =
            fun _ => false := by
          funext q; rw [hyx_eq]; simp [h0]
        rw [hfn]; rfl
      · have hfn : (fun q => qecCZXXXZBool (fun r => decide (r = k - 2 ∨ r = k + 2)) (3 * q)) =
            (fun q => decide (q = k / 3 - 1 ∨ q = k / 3 + 1)) := by
          funext q; rw [hyx_eq]; simp [h1]
        rw [hfn]; exact hqc_C (k / 3) m
      · have hfn : (fun q => qecCZXXXZBool (fun r => decide (r = k - 2 ∨ r = k + 2)) (3 * q)) =
            (fun q => decide (q = (k / 3 + 1) - 1 ∨ q = (k / 3 + 1) + 1)) := by
          funext q; rw [hyx_eq]; simp [h2]
        rw [hfn]; exact hqc_C (k / 3 + 1) m
    · apply hmaj_small (k / 3 - 1)
      intro q hq; rw [hyxx_eq] at hq
      rcases hmod with h0 | h1 | h2
      · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hq; omega
      · simp only [h1, one_ne_zero, ↓reduceIte, decide_eq_true_eq] at hq; omega
      · simp only [h2, (by decide : (2 : ℤ) ≠ 0), (by decide : (2 : ℤ) ≠ 1),
          ↓reduceIte, decide_eq_true_eq] at hq; omega
    · rcases hmod with h0 | h1 | h2
      · have hfn : (fun q => qecCZXXXZBool
            (fun r => decide (r = k - 2 ∨ r = k - 1 ∨ r = k + 2 ∨ r = k + 3)) (3 * q)) =
            (fun q => decide (q = k / 3 - 1 ∨ q = k / 3 + 1)) := by
          funext q; rw [hyxx_eq]; simp [h0]
        rw [hfn]; exact hqc_C (k / 3) m
      · have hfn : (fun q => qecCZXXXZBool
            (fun r => decide (r = k - 2 ∨ r = k - 1 ∨ r = k + 2 ∨ r = k + 3)) (3 * q)) =
            (fun q => decide (q = k / 3 - 1 ∨ q = k / 3 ∨ q = k / 3 + 1 ∨ q = k / 3 + 2)) := by
          funext q; rw [hyxx_eq]; simp [h1]
        rw [hfn]
        by_cases hp : (m - (k / 3 - 1)) % 2 = 0
        · have heq : ∀ s : ℤ, (s - (k / 3 - 1)) % 2 = 0 →
              decide (s = k / 3 - 1 ∨ s = k / 3 ∨ s = k / 3 + 1 ∨ s = k / 3 + 2) =
              decide (s = k / 3 - 1 ∨ s = k / 3 + 1) := by
            intro s hs; simp only [decide_eq_decide]; omega
          have h := hqc_C (k / 3) m; unfold qecCZXXXZBool at h ⊢; dsimp only at h ⊢
          rw [heq (m - 4) (by omega), heq (m - 2) (by omega), heq m (by omega),
            heq (m + 2) (by omega), heq (m + 4) (by omega)]; exact h
        · have heq : ∀ s : ℤ, (s - (k / 3 - 1)) % 2 ≠ 0 →
              decide (s = k / 3 - 1 ∨ s = k / 3 ∨ s = k / 3 + 1 ∨ s = k / 3 + 2) =
              decide (s = (k / 3 + 1) - 1 ∨ s = (k / 3 + 1) + 1) := by
            intro s hs; simp only [decide_eq_decide]; omega
          have h := hqc_C (k / 3 + 1) m; unfold qecCZXXXZBool at h ⊢; dsimp only at h ⊢
          rw [heq (m - 4) (by omega), heq (m - 2) (by omega), heq m (by omega),
            heq (m + 2) (by omega), heq (m + 4) (by omega)]; exact h
      · have hfn : (fun q => qecCZXXXZBool
            (fun r => decide (r = k - 2 ∨ r = k - 1 ∨ r = k + 2 ∨ r = k + 3)) (3 * q)) =
            (fun q => decide (q = (k / 3 + 1) - 1 ∨ q = (k / 3 + 1) + 1)) := by
          funext q; rw [hyxx_eq]; simp [h2]
        rw [hfn]; exact hqc_C (k / 3 + 1) m
  -- (4) Tripled Z-syndrome probability & reduced threshold p̃_th ∈ [0.018, 0.019]
  have hpart4 : (∀ p : ℝ, (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if xor (xor a b) c then bernW p a * bernW p b * bernW p c else 0) =
        tripledSyndromeProb p) ∧
      (∃ p_tilde ∈ Set.Icc (18 / 1000 : ℝ) (19 / 1000),
        fZ (fX (tripledSyndromeProb p_tilde)) = tripledSyndromeProb p_tilde) := by
    refine ⟨fun p => by simp [bernW, tripledSyndromeProb]; ring, ?_⟩
    let g : ℝ → ℝ := fun x => fZ (fX (tripledSyndromeProb x)) - tripledSyndromeProb x
    have hg_cont : Continuous g := by
      unfold g fZ fX tripledSyndromeProb; fun_prop
    have hlo : g (18 / 1000) ≤ 0 := by
      unfold g fZ fX tripledSyndromeProb; norm_num
    have hhi : 0 ≤ g (19 / 1000) := by
      unfold g fZ fX tripledSyndromeProb; norm_num
    obtain ⟨p_tilde, hp_mem, hp_eq⟩ :=
      intermediate_value_Icc (by norm_num : (18 / 1000 : ℝ) ≤ 19 / 1000)
        hg_cont.continuousOn ⟨hlo, hhi⟩
    have hfp : fZ (fX (tripledSyndromeProb p_tilde)) = tripledSyndromeProb p_tilde := by
      have h0 : fZ (fX (tripledSyndromeProb p_tilde)) - tripledSyndromeProb p_tilde = 0 := hp_eq
      linarith
    exact ⟨p_tilde, hp_mem, hfp⟩
  exact ⟨hpart1, ⟨hUtilde_unit, hUtilde_Z, hUtilde_C, hUtilde_D, hUtilde_X, hUtilde_XX⟩,
    hpart3, hpart4⟩

/-! ## Part 3: Variance-Dependent Shot Bounds & Classical-Shadow Sample Complexity (Sec. VIII & App. H) -/

instance : Fintype LocalBasis where
  elems := {LocalBasis.X, LocalBasis.Y, LocalBasis.Z}
  complete := fun b => by cases b <;> simp

/-- `2 × 2` Pauli matrix associated to a `LocalBasis` label `{X, Y, Z}`. -/
def pauliOfBasis : LocalBasis → Matrix (Fin 2) (Fin 2) ℂ
  | LocalBasis.X => pauliX
  | LocalBasis.Y => pauliY
  | LocalBasis.Z => pauliZ

/-- `2 × 2` Pauli matrix associated to a `LocalPauli` label `{I, X, Y, Z}`. -/
def pauliMat : LocalPauli → Matrix (Fin 2) (Fin 2) ℂ
  | LocalPauli.I => pauliI
  | LocalPauli.X => pauliX
  | LocalPauli.Y => pauliY
  | LocalPauli.Z => pauliZ

/-- Single-qubit Pauli eigenprojector `Π_{b, s} = (1/2)(I + (1 - 2s) σ_b)`. -/
def pauliProj (b : LocalBasis) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • (pauliI + bitSign s • pauliOfBasis b)

/-- Single-qubit randomized Pauli measurement channel
`ℳ_1(ρ) = (1/3) ∑_{b ∈ {X,Y,Z}} ∑_{s ∈ {0,1}} Tr(ρ Π_{b,s}) Π_{b,s}` (Huang–Kueng–Preskill). -/
def shadowChannel1 (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 3 : ℂ)) • ∑ b : LocalBasis, ∑ s : Bool,
    Matrix.trace (ρ * pauliProj b s) • pauliProj b s

/-- Exact single-qubit classical-shadow inverse map `ℳ_1⁻¹(A) = 3 A - Tr(A) I`. -/
def shadowInv1 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (3 : ℂ) • A - Matrix.trace A • pauliI

/-- Single-qubit classical-shadow snapshot `ρ̂_{b, s} = ℳ_1⁻¹(Π_{b, s}) = 3 Π_{b, s} - I`. -/
def shadowSnapshot1 (b : LocalBasis) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  shadowInv1 (pauliProj b s)

/-- Single-qubit squared classical-shadow estimator `(Tr(P ρ̂_{b, s}))^2` (outcome-independent). -/
def shadowSq1 (P : LocalPauli) (b : LocalBasis) : ℝ :=
  if P = LocalPauli.I then 1 else if P = LocalPauli.ofBasis b then 9 else 0

/-- `N`-qubit squared classical-shadow estimator for a product Pauli string `P` under random
local Pauli basis `B`. -/
def shadowSqN {N : ℕ} (P : Fin N → LocalPauli) (B : Fin N → LocalBasis) : ℝ :=
  ∏ i : Fin N, shadowSq1 (P i) (B i)

/-- Pauli weight `w(P) = |{i : P_i ≠ I}|` of an `N`-qubit Pauli string. -/
def pauliWeight {N : ℕ} (P : Fin N → LocalPauli) : ℕ :=
  (Finset.univ.filter fun i => P i ≠ LocalPauli.I).card

/-- Finite-window restriction of `inputPauliOfXSet T` to `[-l₀, +l₀]` (`2 l₀ + 1` qubits). -/
def windowPauli (l0 : ℕ) (T : Finset ℤ) : Fin (2 * l0 + 1) → LocalPauli :=
  fun i => inputPauliOfXSet T ((i.1 : ℤ) - (l0 : ℤ))

/-- **Variance-Dependent Finite-Shot Bounds via Discrete Chebyshev & Cauchy–Schwarz vs
Constant-Depth QCNN Readout (Appendix H Eqs. (H1)–(H2) & Section VIII)**:
1. **Discrete Chebyshev inequality**: On any finite probability space `(Ω, p)` (`p ≥ 0, ∑ p = 1`)
   and any real observable `X` with mean `μ` and variance `V = ∑ p_ω (X_ω - μ)^2`,
   `∑_{|X_ω - μ| ≥ ε} p_ω ≤ V / ε²` for every `ε > 0`.
2. **Cauchy–Schwarz optimal multi-setting shot allocation (Eq. (H1))**:
   Given `b` incompatible local Pauli basis settings `S_M = ∑_{m=1}^b O_m` with per-setting
   standard deviations `σ_m ≥ 0` and integer shot counts `M_m ≥ 1` achieving total variance bound
   `∑_m σ_m² / M_m ≤ δ ε²` (`δ, ε > 0`), the total shot budget satisfies:
   - `(∑_m M_m) * (δ ε²) ≥ (∑_m σ_m)²` (variance-dependent optimal allocation bound), AND
   - `∑_m M_m ≥ b` (minimum 1 shot per incompatible setting).
3. **Full `d`-layer non-cancelled shot-budget lower bound (`d = 2k + 5`)**:
   For ANY local Pauli basis cover `Bases` of ALL non-vanishing terms of the full `d`-layer
   backpropagated operator `backpropAtLayer d 0`, if each setting `B ∈ Bases` receives `M_B ≥ 1`
   shots, then the total shot count satisfies `∑_{B ∈ Bases} M_B ≥ Bases.card ≥ 3^{2 l_2} > 3^{3^{d-4}}`.
4. **Constant-depth QCNN simultaneous readout (`b = 1`)**:
   For ANY `N`-qubit distribution `p` and ANY Boolean postprocessing function `G`, the binary QCNN
   output `Y(x) = bitSignR (G x)` satisfies `Var(Y) = 1 - μ² ≤ 1`; hence a SINGLE basis setting
   (`b = 1`) with `M ≥ 1 / (δ ε²)` shots achieves Chebyshev error `Var(Y) / (M ε²) ≤ δ`
   independently of circuit depth `d` and system size `N`. -/
theorem appendixH_chebyshev_shot_budget_vs_constant_depth_qcnn :
    -- (1) Discrete Chebyshev inequality
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p X : Ω → ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → ∀ (ε : ℝ), 0 < ε →
      let μ := ∑ ω, p ω * X ω
      let V := ∑ ω, p ω * (X ω - μ) ^ 2
      (∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |X ω - μ|), p ω) ≤ V / ε ^ 2) ∧
    -- (2) Cauchy–Schwarz optimal multi-setting shot allocation
    (∀ {b : ℕ} (σ : Fin b → ℝ) (M : Fin b → ℕ) (δ ε : ℝ),
      (∀ m, 0 ≤ σ m) → (∀ m, 1 ≤ M m) → 0 < δ → 0 < ε →
      ((∑ m : Fin b, (σ m) ^ 2 / (M m : ℝ)) ≤ δ * ε ^ 2) →
      (∑ m : Fin b, σ m) ^ 2 ≤ (∑ m : Fin b, (M m : ℝ)) * (δ * ε ^ 2) ∧
      b ≤ ∑ m : Fin b, M m) ∧
    -- (3) Direct tie to full d-layer backpropAtLayer d 0 incompatible settings
    (∀ (k : ℕ) (Bases : Finset (ℤ → LocalBasis)) (M : (ℤ → LocalBasis) → ℕ),
      (∀ T ∈ (backpropAtLayer (2 * k + 5) 0).support,
        ∃ B ∈ Bases, CompatibleWithBasis (inputPauliOfXSet T) B) →
      (∀ B ∈ Bases, 1 ≤ M B) →
      let l2 := (3 ^ (2 * k + 3) + 13) / 8
      3 ^ (3 ^ (2 * k + 1)) < 3 ^ (2 * l2) ∧
      3 ^ (2 * l2) ≤ Bases.card ∧
      Bases.card ≤ ∑ B ∈ Bases, M B) ∧
    -- (4) Constant-depth QCNN simultaneous readout: b = 1, Var ≤ 1, O(1/(δ ε²)) shots
    (∀ {N : ℕ} (p : (Fin N → Bool) → ℝ) (G : (Fin N → Bool) → Bool),
      (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ (M : ℕ), (1 / (δ * ε ^ 2) ≤ (M : ℝ)) →
      let μ := ∑ x, p x * bitSignR (G x)
      let V := ∑ x, p x * (bitSignR (G x) - μ) ^ 2
      V = 1 - μ ^ 2 ∧ V ≤ 1 ∧ V / ((M : ℝ) * ε ^ 2) ≤ δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (1) Discrete Chebyshev
  · intro Ω _ _ p X hp0 _ ε hε μ V
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [le_div_iff₀ hε2]
    calc (∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |X ω - μ|), p ω) * ε ^ 2
        = ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |X ω - μ|), p ω * ε ^ 2 := by
            rw [Finset.sum_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ |X ω - μ|), p ω * (X ω - μ) ^ 2 := by
            apply Finset.sum_le_sum; intro ω hω
            have hle : ε ≤ |X ω - μ| := (Finset.mem_filter.mp hω).2
            have hsq : ε ^ 2 ≤ (X ω - μ) ^ 2 := by
              rw [← sq_abs (X ω - μ)]; exact pow_le_pow_left₀ (le_of_lt hε) hle 2
            exact mul_le_mul_of_nonneg_left hsq (hp0 ω)
      _ ≤ ∑ ω : Ω, p ω * (X ω - μ) ^ 2 := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro ω; exact mul_nonneg (hp0 ω) (sq_nonneg _)
  -- (2) Cauchy–Schwarz optimal multi-setting shot allocation
  · intro b σ M δ ε _ hM hδ hε hvar
    have hMpos : ∀ m : Fin b, (0 : ℝ) < (M m : ℝ) := fun m => by exact_mod_cast (hM m)
    have hcs : (∑ m : Fin b, σ m) ^ 2 ≤
        (∑ m : Fin b, (σ m) ^ 2 / (M m : ℝ)) * (∑ m : Fin b, (M m : ℝ)) := by
      have hnn : (0 : ℝ) ≤ ∑ m : Fin b, ∑ n : Fin b,
          (σ m * (M n : ℝ) - σ n * (M m : ℝ)) ^ 2 / ((M m : ℝ) * (M n : ℝ)) :=
        Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hMpos m)) (le_of_lt (hMpos n)))
      have hexp : ∀ m n : Fin b,
          (σ m * (M n : ℝ) - σ n * (M m : ℝ)) ^ 2 / ((M m : ℝ) * (M n : ℝ)) =
          ((σ m) ^ 2 / (M m : ℝ)) * (M n : ℝ) + ((σ n) ^ 2 / (M n : ℝ)) * (M m : ℝ) -
            2 * (σ m * σ n) := by
        intro m n
        have hm : (M m : ℝ) ≠ 0 := ne_of_gt (hMpos m)
        have hn : (M n : ℝ) ≠ 0 := ne_of_gt (hMpos n)
        field_simp [hm, hn]; ring
      simp_rw [hexp] at hnn
      have hsum_eq : (∑ m : Fin b, ∑ n : Fin b,
            (((σ m) ^ 2 / (M m : ℝ)) * (M n : ℝ) + ((σ n) ^ 2 / (M n : ℝ)) * (M m : ℝ) -
              2 * (σ m * σ n))) =
          2 * ((∑ m : Fin b, (σ m) ^ 2 / (M m : ℝ)) * (∑ n : Fin b, (M n : ℝ))) -
          2 * (∑ m : Fin b, σ m) ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sq]
        ring
      rw [hsum_eq] at hnn
      linarith
    have hMsum_nn : 0 ≤ ∑ m : Fin b, (M m : ℝ) :=
      Finset.sum_nonneg fun m _ => Nat.cast_nonneg _
    refine ⟨le_trans hcs ?_, ?_⟩
    · calc (∑ m : Fin b, (σ m) ^ 2 / (M m : ℝ)) * (∑ m : Fin b, (M m : ℝ))
          ≤ (δ * ε ^ 2) * (∑ m : Fin b, (M m : ℝ)) :=
              mul_le_mul_of_nonneg_right hvar hMsum_nn
        _ = (∑ m : Fin b, (M m : ℝ)) * (δ * ε ^ 2) := mul_comm _ _
    · calc b = ∑ _ : Fin b, 1 := by simp
        _ ≤ ∑ m : Fin b, M m := Finset.sum_le_sum fun m _ => hM m
  -- (3) Direct tie to backpropAtLayer d 0
  · intro k Bases M hBases hM
    have hmain := appendixG_H_I_multilayer_noncancellation_and_basis_cover_bound k
    have hcov := hmain.2.2.2.2.2 Bases hBases
    have hcard_le : Bases.card ≤ ∑ B ∈ Bases, M B := by
      calc Bases.card = ∑ _ ∈ Bases, 1 := by simp
        _ ≤ ∑ B ∈ Bases, M B := Finset.sum_le_sum fun B hB => hM B hB
    have hpow_lt : 3 ^ (3 ^ (2 * k + 1)) < 3 ^ (2 * ((3 ^ (2 * k + 3) + 13) / 8)) := by
      have := (eqG3_eqG12_eqG13_eqH2_multiscale_sop_and_basis_lower_bound k).2.2.2.2.2.2.2
      simpa using this
    exact ⟨hpow_lt, hcov.2, hcard_le⟩
  -- (4) Constant-depth QCNN simultaneous readout
  · intro N p G hp0 hp1 δ ε hδ hε M hM μ V
    have hV : V = 1 - μ ^ 2 := by
      have hexp : ∀ x : Fin N → Bool,
          p x * (bitSignR (G x) - μ) ^ 2 =
          p x - 2 * μ * (p x * bitSignR (G x)) + μ ^ 2 * p x := by
        intro x
        have hsq : bitSignR (G x) ^ 2 = 1 := by cases G x <;> norm_num [bitSignR]
        calc p x * (bitSignR (G x) - μ) ^ 2
            = p x * (bitSignR (G x) ^ 2 - 2 * μ * bitSignR (G x) + μ ^ 2) := by ring
          _ = p x - 2 * μ * (p x * bitSignR (G x)) + μ ^ 2 * p x := by rw [hsq]; ring
      dsimp only [V]
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1]
      change 1 - 2 * μ * μ + μ ^ 2 * 1 = 1 - μ ^ 2
      ring
    have hVle : V ≤ 1 := by rw [hV]; linarith [sq_nonneg μ]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos one_pos (mul_pos hδ hε2)) hM
    have hbound : V / ((M : ℝ) * ε ^ 2) ≤ δ := by
      rw [div_le_iff₀ (mul_pos hMpos hε2)]
      have h1 : 1 ≤ δ * ((M : ℝ) * ε ^ 2) := by
        have := (div_le_iff₀ (mul_pos hδ hε2)).mp hM
        linarith
      linarith
    exact ⟨hV, hVle, hbound⟩

private lemma sum_localBasis {α : Type} [AddCommMonoid α] (f : LocalBasis → α) :
    (∑ b : LocalBasis, f b) = f LocalBasis.X + f LocalBasis.Y + f LocalBasis.Z := by
  change (Finset.sum {LocalBasis.X, LocalBasis.Y, LocalBasis.Z} f) = _
  simp [Finset.sum_insert, add_assoc]

/-- **First-Principles Classical Shadows (Huang–Kueng–Preskill), Exact Shadow Norm `3^w`,
Median-of-Means Sample Complexity, & Exponential Separation on `S_M` (Section VIII, pp. 10–11)**:
1. **Single-qubit randomized Pauli channel & exact inverse**:
   For every `2 × 2` complex matrix `ρ`:
   - `shadowChannel1 ρ = (1/3) ρ + (1/3) Tr(ρ) I`, and `shadowInv1 (shadowChannel1 ρ) = ρ`;
   - Unbiasedness: for every `P : LocalPauli`,
     `(1/3) ∑_{b, s} Tr(ρ Π_{b,s}) Tr(P ρ̂_{b,s}) = Tr(P ρ)`;
   - Outcome-independent squared estimator: for every `P, b, s`,
     `(Tr(P ρ̂_{b,s}))^2 = shadowSq1 P b` (`1` for `I`, `9` for `P = σ_b`, `0` otherwise).
2. **Exact `N`-qubit shadow norm squared `‖P‖_{shadow}^2 = 3^w`**:
   For arbitrary `N` and ANY `N`-qubit Pauli string `P : Fin N → LocalPauli` of weight
   `w = pauliWeight P`, the uniform average of `shadowSqN P B` over all `3^N` local Pauli bases `B`
   equals **EXACTLY `3^w`**; hence for any state expectation `μ` (`μ^2 ≤ 1`),
   `3^w - 1 ≤ 3^w - μ^2 ≤ 3^w`.
3. **Elementary median-of-means sample complexity `O(3^w log(M_obs / δ) / ε²)`**:
   For `K` independent batches of size `B` (`B ≥ 9 · 3^w / ε²`, batch Chebyshev fail prob `≤ 1/9`),
   the median failure probability satisfies `∑_{2r ≥ K} C(K, r) (1/9)^r ≤ (2/3)^K`; hence
   `K ≥ log(M_obs / δ) / log(3/2)` guarantees union-bound failure probability `M_obs (2/3)^K ≤ δ`.
4. **Exponential-in-`L` & double-exponential-in-`d` separation on `S_M` (`d = 2k + 5`)**:
   Let `l₀ = (3^d + 13) / 8` and `L = 2 l₀ + 1 = (3^d + 17) / 4` (Eq. (G12)).
   - The length-`L` string order parameter `S_{-l₀, l₀} = U_N G^{(0)}_{-l₀+1, l₀-1} U_N†` has exact
     Pauli weight `w = l₀ + 2 = (L + 3) / 2 = (3^d + 29) / 8`, giving exact classical-shadow norm
     squared `3^{(3^d + 29)/8} = 3^{(L + 3)/2}` (exponential in `L`, double-exponential in `d`);
   - The provably non-vanishing multi-layer term `hSet d 0 ∈ (backpropAtLayer d 0).support` has
     Pauli weight `≥ L = (3^d + 17) / 4 > 3^{d - 2}` on `[-l₀, l₀]`, giving shadow norm squared
     `≥ 3^{(3^d + 17)/4} > 3^{3^{d-2}}`! -/
theorem secVIII_classical_shadow_norm_and_exponential_separation :
    -- (1) Single-qubit shadow channel, exact inverse, unbiasedness, and squared estimator
    ((∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
        shadowChannel1 ρ = ((1 / 3 : ℂ)) • ρ + ((1 / 3 : ℂ)) • (Matrix.trace ρ • pauliI) ∧
        shadowInv1 (shadowChannel1 ρ) = ρ) ∧
     (∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (P : LocalPauli),
        ((1 / 3 : ℂ)) * ∑ b : LocalBasis, ∑ s : Bool,
          Matrix.trace (ρ * pauliProj b s) * Matrix.trace (pauliMat P * shadowSnapshot1 b s) =
        Matrix.trace (pauliMat P * ρ)) ∧
     (∀ (P : LocalPauli) (b : LocalBasis) (s : Bool),
        (Matrix.trace (pauliMat P * shadowSnapshot1 b s)) ^ 2 = (shadowSq1 P b : ℂ))) ∧
    -- (2) Exact N-qubit Pauli shadow norm squared = 3^w
    (∀ {N : ℕ} (P : Fin N → LocalPauli),
      ((1 / 3 : ℝ) ^ N) * ∑ B : Fin N → LocalBasis, shadowSqN P B = (3 : ℝ) ^ (pauliWeight P) ∧
      ∀ μ : ℝ, μ ^ 2 ≤ 1 →
        (3 : ℝ) ^ (pauliWeight P) - 1 ≤ (3 : ℝ) ^ (pauliWeight P) - μ ^ 2 ∧
        (3 : ℝ) ^ (pauliWeight P) - μ ^ 2 ≤ (3 : ℝ) ^ (pauliWeight P)) ∧
    -- (3) Median-of-means binomial tail bound & O(3^w log(M_obs/δ)/ε²) sample count
    ((∀ K : ℕ,
        (∑ r ∈ (Finset.range (K + 1)).filter (fun r => K ≤ 2 * r),
          (Nat.choose K r : ℝ) * (1 / 9 : ℝ) ^ r) ≤ (2 / 3 : ℝ) ^ K) ∧
     (∀ (M_obs K : ℕ) (δ : ℝ), 1 ≤ M_obs → 0 < δ →
        Real.log ((M_obs : ℝ) / δ) / Real.log (3 / 2 : ℝ) ≤ (K : ℝ) →
        (M_obs : ℝ) * (2 / 3 : ℝ) ^ K ≤ δ)) ∧
    -- (4) Direct application to S_M at odd depth d = 2k + 5
    (∀ k : ℕ,
      let d := 2 * k + 5
      let l0 := (3 ^ d + 13) / 8
      let P_sop := windowPauli l0 (gStringSet 1 (-(l0 : ℤ) + 1) l0)
      let P_H0 := windowPauli l0 (hSet d 0)
      hSet d 0 ∈ (backpropAtLayer d 0).support ∧
      pauliWeight P_sop = l0 + 2 ∧
      8 * pauliWeight P_sop = 3 ^ d + 29 ∧
      ((1 / 3 : ℝ) ^ (2 * l0 + 1)) * ∑ B : Fin (2 * l0 + 1) → LocalBasis, shadowSqN P_sop B =
        (3 : ℝ) ^ (l0 + 2) ∧
      pauliWeight P_H0 = 2 * l0 + 1 ∧
      3 ^ (d - 2) < pauliWeight P_H0 ∧
      ((1 / 3 : ℝ) ^ (2 * l0 + 1)) * ∑ B : Fin (2 * l0 + 1) → LocalBasis, shadowSqN P_H0 B =
        (3 : ℝ) ^ (2 * l0 + 1)) := by
  -- (1) Single-qubit shadow channel
  have h1a : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      shadowChannel1 ρ = ((1 / 3 : ℂ)) • ρ + ((1 / 3 : ℂ)) • (Matrix.trace ρ • pauliI) ∧
      shadowInv1 (shadowChannel1 ρ) = ρ := by
    intro ρ
    have hch : shadowChannel1 ρ =
        ((1 / 3 : ℂ)) • ρ + ((1 / 3 : ℂ)) • (Matrix.trace ρ • pauliI) := by
      ext i j
      unfold shadowChannel1
      rw [sum_localBasis (fun b => ∑ s : Bool, Matrix.trace (ρ * pauliProj b s) • pauliProj b s)]
      fin_cases i <;> fin_cases j
      · simp [pauliProj, pauliOfBasis, pauliI, pauliX, pauliY, pauliZ,
          bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [pauliProj, pauliOfBasis, pauliI, pauliX, pauliY, pauliZ,
          bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [pauliProj, pauliOfBasis, pauliI, pauliX, pauliY, pauliZ,
          bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [pauliProj, pauliOfBasis, pauliI, pauliX, pauliY, pauliZ,
          bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
    refine ⟨hch, ?_⟩
    rw [hch]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shadowInv1, pauliI, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;>
      ring
  have h1b : ∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (P : LocalPauli),
      ((1 / 3 : ℂ)) * ∑ b : LocalBasis, ∑ s : Bool,
        Matrix.trace (ρ * pauliProj b s) * Matrix.trace (pauliMat P * shadowSnapshot1 b s) =
      Matrix.trace (pauliMat P * ρ) := by
    intro ρ P
    rw [sum_localBasis (fun b => ∑ s : Bool,
      Matrix.trace (ρ * pauliProj b s) * Matrix.trace (pauliMat P * shadowSnapshot1 b s))]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    cases P
    · simp [pauliMat, shadowSnapshot1, shadowInv1, pauliProj, pauliOfBasis,
        pauliI, pauliX, pauliY, pauliZ, bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]; ring
    · simp [pauliMat, shadowSnapshot1, shadowInv1, pauliProj, pauliOfBasis,
        pauliI, pauliX, pauliY, pauliZ, bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]; ring
    · simp [pauliMat, shadowSnapshot1, shadowInv1, pauliProj, pauliOfBasis,
        pauliI, pauliX, pauliY, pauliZ, bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]
      ring_nf; rw [hI3]; ring
    · simp [pauliMat, shadowSnapshot1, shadowInv1, pauliProj, pauliOfBasis,
        pauliI, pauliX, pauliY, pauliZ, bitSign, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]; ring
  have h1c : ∀ (P : LocalPauli) (b : LocalBasis) (s : Bool),
      (Matrix.trace (pauliMat P * shadowSnapshot1 b s)) ^ 2 = (shadowSq1 P b : ℂ) := by
    intro P b s
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    cases P <;> cases b <;> cases s <;>
      (simp only [pauliMat, shadowSnapshot1, shadowInv1, pauliProj, pauliOfBasis, shadowSq1,
        LocalPauli.ofBasis, pauliI, pauliX, pauliY, pauliZ, bitSign, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, reduceCtorEq, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.ofReal_zero];
       first | (norm_num; done) | (ring_nf; rw [hI4]; norm_num))
  -- (2) Exact N-qubit shadow norm squared = 3^w
  have h2 : ∀ {N : ℕ} (P : Fin N → LocalPauli),
      ((1 / 3 : ℝ) ^ N) * ∑ B : Fin N → LocalBasis, shadowSqN P B = (3 : ℝ) ^ (pauliWeight P) ∧
      ∀ μ : ℝ, μ ^ 2 ≤ 1 →
        (3 : ℝ) ^ (pauliWeight P) - 1 ≤ (3 : ℝ) ^ (pauliWeight P) - μ ^ 2 ∧
        (3 : ℝ) ^ (pauliWeight P) - μ ^ 2 ≤ (3 : ℝ) ^ (pauliWeight P) := by
    intro N P
    have hexact : ((1 / 3 : ℝ) ^ N) * ∑ B : Fin N → LocalBasis, shadowSqN P B =
        (3 : ℝ) ^ (pauliWeight P) := by
      unfold shadowSqN
      rw [← Fintype.prod_sum]
      have hpow : (1 / 3 : ℝ) ^ N = ∏ _ : Fin N, (1 / 3 : ℝ) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      have hsite : ∀ i : Fin N,
          (1 / 3 : ℝ) * ∑ b : LocalBasis, shadowSq1 (P i) b =
          if P i ≠ LocalPauli.I then (3 : ℝ) else 1 := by
        intro i; rw [sum_localBasis (fun b => shadowSq1 (P i) b)]
        cases P i <;> simp [shadowSq1, LocalPauli.ofBasis] <;> norm_num
      simp_rw [hsite]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    exact ⟨hexact, fun μ hμ => ⟨by linarith, by linarith [sq_nonneg μ]⟩⟩
  -- (3) Median-of-means binomial tail bound & sample complexity
  have h3a : ∀ K : ℕ,
      (∑ r ∈ (Finset.range (K + 1)).filter (fun r => K ≤ 2 * r),
        (Nat.choose K r : ℝ) * (1 / 9 : ℝ) ^ r) ≤ (2 / 3 : ℝ) ^ K := by
    intro K
    calc (∑ r ∈ (Finset.range (K + 1)).filter (fun r => K ≤ 2 * r),
            (Nat.choose K r : ℝ) * (1 / 9 : ℝ) ^ r)
        ≤ ∑ r ∈ (Finset.range (K + 1)).filter (fun r => K ≤ 2 * r),
            (Nat.choose K r : ℝ) * (1 / 3 : ℝ) ^ K := by
          apply Finset.sum_le_sum; intro r hr
          have hKr : K ≤ 2 * r := (Finset.mem_filter.mp hr).2
          have h9 : (1 / 9 : ℝ) ^ r = (1 / 3 : ℝ) ^ (2 * r) := by
            rw [pow_mul]; norm_num
          rw [h9]
          have hpow_le : (1 / 3 : ℝ) ^ (2 * r) ≤ (1 / 3 : ℝ) ^ K :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hKr
          exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ ≤ ∑ r ∈ Finset.range (K + 1), (Nat.choose K r : ℝ) * (1 / 3 : ℝ) ^ K := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro r _ _; positivity
      _ = (∑ r ∈ Finset.range (K + 1), (Nat.choose K r : ℝ)) * (1 / 3 : ℝ) ^ K := by
          rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ K * (1 / 3 : ℝ) ^ K := by
          congr 1
          have hbin := add_pow (1 : ℝ) 1 K
          simpa [one_add_one_eq_two] using hbin.symm
      _ = (2 / 3 : ℝ) ^ K := by rw [← mul_pow]; norm_num
  have h3b : ∀ (M_obs K : ℕ) (δ : ℝ), 1 ≤ M_obs → 0 < δ →
      Real.log ((M_obs : ℝ) / δ) / Real.log (3 / 2 : ℝ) ≤ (K : ℝ) →
      (M_obs : ℝ) * (2 / 3 : ℝ) ^ K ≤ δ := by
    intro M_obs K δ hM hδ hK
    have hMpos : (0 : ℝ) < (M_obs : ℝ) := by exact_mod_cast hM
    have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have h1 : Real.log ((M_obs : ℝ) / δ) ≤ Real.log ((3 / 2 : ℝ) ^ K) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog32).mp hK
    have h2' : (M_obs : ℝ) / δ ≤ (3 / 2 : ℝ) ^ K :=
      (Real.log_le_log_iff (div_pos hMpos hδ) (by positivity)).mp h1
    have h3' : (M_obs : ℝ) ≤ δ * (3 / 2 : ℝ) ^ K := by
      have := (div_le_iff₀ hδ).mp h2'; linarith
    have hprod : (3 / 2 : ℝ) ^ K * (2 / 3 : ℝ) ^ K = 1 := by
      rw [← mul_pow]; norm_num
    calc (M_obs : ℝ) * (2 / 3 : ℝ) ^ K
        ≤ (δ * (3 / 2 : ℝ) ^ K) * (2 / 3 : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right h3' (by positivity)
      _ = δ * ((3 / 2 : ℝ) ^ K * (2 / 3 : ℝ) ^ K) := mul_assoc _ _ _
      _ = δ := by rw [hprod, mul_one]
  -- (4) Direct application to S_M at odd depth d = 2k + 5
  have h4 : ∀ k : ℕ,
      let d := 2 * k + 5
      let l0 := (3 ^ d + 13) / 8
      let P_sop := windowPauli l0 (gStringSet 1 (-(l0 : ℤ) + 1) l0)
      let P_H0 := windowPauli l0 (hSet d 0)
      hSet d 0 ∈ (backpropAtLayer d 0).support ∧
      pauliWeight P_sop = l0 + 2 ∧
      8 * pauliWeight P_sop = 3 ^ d + 29 ∧
      ((1 / 3 : ℝ) ^ (2 * l0 + 1)) * ∑ B : Fin (2 * l0 + 1) → LocalBasis, shadowSqN P_sop B =
        (3 : ℝ) ^ (l0 + 2) ∧
      pauliWeight P_H0 = 2 * l0 + 1 ∧
      3 ^ (d - 2) < pauliWeight P_H0 ∧
      ((1 / 3 : ℝ) ^ (2 * l0 + 1)) * ∑ B : Fin (2 * l0 + 1) → LocalBasis, shadowSqN P_H0 B =
        (3 : ℝ) ^ (2 * l0 + 1) := by
    intro k
    dsimp only
    set d := 2 * k + 5
    set l0 := (3 ^ d + 13) / 8
    have hdiv8 : 8 ∣ (3 ^ d + 13) := by
      have hm := pow3_odd_mod8 (k + 2)
      have hd : 2 * (k + 2) + 1 = d := by omega
      rw [hd] at hm; omega
    have hl0_ge : 1 ≤ l0 := by
      have : 3 ^ 5 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hH0_mem : hSet d 0 ∈ (backpropAtLayer d 0).support :=
      (XOp.mem_support_iff _ _).mpr
        ((appendixG_H_I_multilayer_noncancellation_and_basis_cover_bound k).2.2.1.2.1 0 (by omega))
    -- Exact Pauli weight of length-L SOP S_{-l0, l0}: l0 + 2 = (3^d + 29)/8
    let T_sop := gStringSet 1 (-(l0 : ℤ) + 1) l0
    have hTsop_mem : ∀ q : ℤ, q ∈ T_sop ↔
        -(l0 : ℤ) + 1 ≤ q ∧ q ≤ (l0 : ℤ) - 1 ∧ (q + (l0 : ℤ)) % 2 = 1 := by
      intro q; unfold T_sop gStringSet
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩; omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨((q + (l0 : ℤ) - 1) / 2).toNat, by omega, ?_⟩
        have hnat : ((((q + (l0 : ℤ) - 1) / 2).toNat : ℕ) : ℤ) = (q + (l0 : ℤ) - 1) / 2 := by omega
        rw [hnat]; omega
    have hPsop_ne : ∀ i : Fin (2 * l0 + 1),
        windowPauli l0 T_sop i ≠ LocalPauli.I ↔ i.1 = 0 ∨ i.1 = 2 * l0 ∨ i.1 % 2 = 1 := by
      intro i
      unfold windowPauli inputPauliOfXSet
      set q : ℤ := (i.1 : ℤ) - (l0 : ℤ)
      have hq_lo : -(l0 : ℤ) ≤ q := by omega
      have hq_hi : q ≤ (l0 : ℤ) := by omega
      by_cases hi0 : i.1 = 0
      · have hq0 : q ∉ T_sop := by rw [hTsop_mem]; omega
        have hqm : q - 1 ∉ T_sop := by rw [hTsop_mem]; omega
        have hqp : q + 1 ∈ T_sop := by rw [hTsop_mem]; omega
        simp [hq0, hqm, hqp, hi0]
      · by_cases hi2 : i.1 = 2 * l0
        · have hq0 : q ∉ T_sop := by rw [hTsop_mem]; omega
          have hqm : q - 1 ∈ T_sop := by rw [hTsop_mem]; omega
          have hqp : q + 1 ∉ T_sop := by rw [hTsop_mem]; omega
          simp [hq0, hqm, hqp, hi2]
        · by_cases hodd : i.1 % 2 = 1
          · have hq0 : q ∈ T_sop := by rw [hTsop_mem]; omega
            have hqm : q - 1 ∉ T_sop := by rw [hTsop_mem]; omega
            have hqp : q + 1 ∉ T_sop := by rw [hTsop_mem]; omega
            simp [hq0, hqm, hqp, hodd]
          · have hq0 : q ∉ T_sop := by rw [hTsop_mem]; omega
            have hqm : q - 1 ∈ T_sop := by rw [hTsop_mem]; omega
            have hqp : q + 1 ∈ T_sop := by rw [hTsop_mem]; omega
            simp [hq0, hqm, hqp, hi0, hi2, hodd]
    have hw_sop : pauliWeight (windowPauli l0 T_sop) = l0 + 2 := by
      unfold pauliWeight
      let f : Fin (l0 + 2) → Fin (2 * l0 + 1) := fun r =>
        if h0 : r.1 = 0 then ⟨0, by omega⟩
        else if h1 : r.1 = l0 + 1 then ⟨2 * l0, by omega⟩
        else ⟨2 * (r.1 - 1) + 1, by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hval := congrArg Fin.val hab
        dsimp only [f] at hval
        split_ifs at hval <;> (ext; dsimp only at hval; omega)
      have hset_eq : (Finset.univ.filter fun i : Fin (2 * l0 + 1) =>
            windowPauli l0 T_sop i ≠ LocalPauli.I) = Finset.univ.image f := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hPsop_ne]
        constructor
        · rintro (h0 | h2 | hodd)
          · exact ⟨⟨0, by omega⟩, by ext; simp [f, h0]⟩
          · exact ⟨⟨l0 + 1, by omega⟩, by ext; simp [f, h2]⟩
          · refine ⟨⟨i.1 / 2 + 1, by omega⟩, ?_⟩
            ext; dsimp only [f]
            have ha : i.1 / 2 + 1 ≠ 0 := by omega
            have hb : i.1 / 2 + 1 ≠ l0 + 1 := by omega
            simp only [ha, hb, ↓reduceDIte]; omega
        · rintro ⟨r, rfl⟩
          dsimp only [f]; split_ifs <;> (dsimp only; omega)
      rw [hset_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    -- Exact Pauli weight of hSet d 0 on [-l0, l0]: ALL 2*l0 + 1 sites are non-identity!
    have hH0_all : ∀ i : Fin (2 * l0 + 1), windowPauli l0 (hSet d 0) i ≠ LocalPauli.I := by
      intro i
      unfold windowPauli inputPauliOfXSet
      have hl0_eq : lLayer d 0 = l0 := by unfold lLayer; simp [l0]
      have hmem : ((i.1 : ℤ) - (l0 : ℤ)) ∈ hSet d 0 := by
        unfold hSet
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [hl0_eq]
        unfold midSet
        refine Finset.mem_image.mpr ⟨(i.1 : ℤ) - (l0 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        simp
      simp only [hmem, decide_true]
      cases (decide (((i.1 : ℤ) - (l0 : ℤ) - 1) ∈ hSet d 0) ^^
        decide (((i.1 : ℤ) - (l0 : ℤ) + 1) ∈ hSet d 0)) <;> decide
    have hw_H0 : pauliWeight (windowPauli l0 (hSet d 0)) = 2 * l0 + 1 := by
      unfold pauliWeight
      rw [Finset.filter_true_of_mem (fun i _ => hH0_all i), Finset.card_univ, Fintype.card_fin]
    have h8w : 8 * pauliWeight (windowPauli l0 T_sop) = 3 ^ d + 29 := by
      rw [hw_sop]; omega
    have hgt : 3 ^ (d - 2) < pauliWeight (windowPauli l0 (hSet d 0)) := by
      rw [hw_H0]
      have hpow9 : 3 ^ d = 9 * 3 ^ (d - 2) := by
        conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
        ring
      omega
    refine ⟨hH0_mem, hw_sop, h8w, ?_, hw_H0, hgt, ?_⟩
    · rw [(h2 (windowPauli l0 T_sop)).1, hw_sop]
    · rw [(h2 (windowPauli l0 (hSet d 0))).1, hw_H0]
  exact ⟨⟨h1a, h1b, h1c⟩, h2, ⟨h3a, h3b⟩, h4⟩

end

end QatlibQuantumMachineLearning.Papers.ErrorTolQCNN24
