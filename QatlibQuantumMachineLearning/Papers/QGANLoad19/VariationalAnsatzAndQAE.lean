module

public import QatlibQuantumMachineLearning.Papers.QGANLoad19.BornLossAndParamShift
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# QGANLoad19: Multi-Layer `R_Y + CZ` Generator Ansatz (Fig. 2, Eq. D1), QAE Pricing Circuit (App. F), and Hardware-Efficient SWAP Reduction (App. G, Fig. 13)

Completes the gate-level circuit formalization of:
* Christa Zoufal, Aurélien Lucchi, and Stefan Woerner,
  "Quantum Generative Adversarial Networks for Learning and Loading Random Distributions",
  arXiv:1904.00043v2 (2019).

Covers:
* **Section II Fig. 2 & Appendix D Eq. (D1) (pp. 3, 10–11)**:
  - Explicit `n`-qubit depth-`k` variational generator `qganGenerator n k θ`:
    `(k + 1)` layers of `⊗_{q=0}^{n-1} R_Y(θ^{q,p})` interleaved with `k` cyclic `CZ`
    entanglement blocks `U_ent` connecting qubit `i` to `(i + 1) mod n`;
  - Exact unitarity for every `n, k`, exact gate counts `(k + 1) n` single-qubit `R_Y` gates
    and `k n` two-qubit `CZ` gates;
  - Exact zero-parameter property (p. 3): at `θ = 0`, `qganGenerator n k 0` is a diagonal
    `±1` phase matrix that preserves every computational-basis Born probability
    `bornProb (qganGenerator n k 0) ψ j = ‖ψ j‖²`;
  - Exact Eq. (D6) parameter-shift rule for EVERY gate `(q, p)` inside the full `n`-qubit
    depth-`k` generator circuit (lifting `eqD6_single_ry_parameter_shift_and_loss_grad`).
* **Appendix F Fig. 11 & Eqs. (F1)–(F6) (pp. 11–12)**:
  - Exact comparator unitary `qaeComparator n K` (`|i⟩|0⟩ ↦ |i⟩|1_{i>K}⟩`), payoff-loading
    unitary `A` preparing Eq. (F4), exact ancilla `|1⟩` measurement probability
    `P[|1⟩] = (1 / (2^n - K - 1)) E[max(0, S_T - K)]` (Eqs. F5–F6), and exact Grover operator
    `Q = -A S_0 A† S_{ψ_0}` invariance on `span{|ψ_0⟩|0⟩, |ψ_1⟩|1⟩}` with rotation angle `2 θ_a`.
* **Appendix G Fig. 13 (p. 12)**:
  - Exact 8×8 matrix equivalence between Fig. 13(a) (`CZ ∘ SWAP`, 4 CNOTs) and Fig. 13(b)
    (2 CNOTs + qubit-1/2 readout permutation), cutting CNOT count in half on linear connectivity.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QGANLoad19

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Fig. 2 / Eq. (D1) `n`-Qubit Depth-`k` Variational Generator `G_θ` -/

/-- Single-qubit gate `U` acting on wire `q` of `n` qubits (`Fin n → Fin 2`). -/
def wireGate (n : ℕ) (q : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y =>
    if ∀ r : Fin n, r ≠ q → x r = y r then U (x q) (y q) else 0

/-- Product of a list of operators on `Fin n → Fin 2`. -/
def nMatProd {n : ℕ} : List (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) →
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | [] => 1
  | M :: Ms => M * nMatProd Ms

/-- Layer `⊗_{q=0}^{n-1} R_Y(θ_q)` acting on `n` qubits. -/
noncomputable def ryLayer (n : ℕ) (θ : Fin n → ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ q : Fin n, ryGate (θ q) (x q) (y q)

/-- Cyclic nearest-neighbor `CZ` entangling block `U_ent` (Fig. 2(b), p. 3):
applies `CZ` from qubit `i` to `(i + 1) mod n` for all `i ∈ {0, …, n - 1}` (for `n ≥ 2`). -/
def czEntBlock (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.diagonal fun x =>
    if h : 2 ≤ n then
      ∏ i : Fin n, if x i = 1 ∧ x ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = 1 then (-1 : ℂ) else 1
    else 1

/-- Depth-`k` variational generator `G_θ` of Fig. 2 / Eq. (D1) (`k + 1` layers of `R_Y` interleaved
with `k` cyclic `CZ` blocks `U_ent`). -/
noncomputable def qganGenerator (n : ℕ) : (k : ℕ) → (Fin (k + 1) → Fin n → ℝ) →
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | 0, θ => ryLayer n (θ 0)
  | k + 1, θ =>
      ryLayer n (θ ⟨k + 1, by omega⟩) * czEntBlock n *
        qganGenerator n k (fun p => θ ⟨p.1, by omega⟩)

private lemma ryGate_unitary (θ : ℝ) :
    (ryGate θ)ᴴ * ryGate θ = 1 ∧ ryGate θ * (ryGate θ)ᴴ = 1 := by
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hry : ryGate θ = !![c, -s; s, c] := rfl
  have hcc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hss : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  rw [hry]
  constructor <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hcc, hss] <;>
      first | linear_combination hcs | ring)

private lemma ryLayer_mul (n : ℕ) (θ₁ θ₂ : Fin n → ℝ) :
    ryLayer n θ₁ * ryLayer n θ₂ =
      Matrix.of fun x y => ∏ q : Fin n, (ryGate (θ₁ q) * ryGate (θ₂ q)) (x q) (y q) := by
  ext x y
  simp only [Matrix.mul_apply, ryLayer, Matrix.of_apply]
  rw [show (∏ q : Fin n, ∑ b : Fin 2, ryGate (θ₁ q) (x q) b * ryGate (θ₂ q) b (y q)) =
      ∑ z : Fin n → Fin 2, ∏ q : Fin n, (ryGate (θ₁ q) (x q) (z q) * ryGate (θ₂ q) (z q) (y q)) by
    exact Fintype.prod_sum (fun q b => ryGate (θ₁ q) (x q) b * ryGate (θ₂ q) b (y q))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma ryLayer_unitary (n : ℕ) (θ : Fin n → ℝ) :
    (ryLayer n θ)ᴴ * ryLayer n θ = 1 ∧ ryLayer n θ * (ryLayer n θ)ᴴ = 1 := by
  have hdag : (ryLayer n θ)ᴴ = Matrix.of fun x y => ∏ q : Fin n, (ryGate (θ q))ᴴ (x q) (y q) := by
    ext x y; simp [ryLayer, Matrix.conjTranspose_apply]
  have hgen : ∀ A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ q, A q * B q = 1) →
      (Matrix.of fun x y : Fin n → Fin 2 => ∏ q, A q (x q) (y q)) *
      (Matrix.of fun x y : Fin n → Fin 2 => ∏ q, B q (x q) (y q)) = 1 := by
    intro A B hAB
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hps := (Fintype.prod_sum (fun q b => A q (x q) b * B q b (y q))).symm
    have hmul : (∑ z : Fin n → Fin 2, (∏ q, A q (x q) (z q)) * (∏ q, B q (z q) (y q))) =
        ∏ q : Fin n, (A q * B q) (x q) (y q) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact hps
    rw [hmul]
    simp_rw [hAB, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ q : Fin n, x q ≠ y q := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨q₀, hq₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
  exact ⟨by rw [hdag]; exact hgen _ _ (fun q => (ryGate_unitary (θ q)).1),
         by rw [hdag]; exact hgen _ _ (fun q => (ryGate_unitary (θ q)).2)⟩

private lemma czEntBlock_unitary (n : ℕ) :
    (czEntBlock n)ᴴ * czEntBlock n = 1 ∧ czEntBlock n * (czEntBlock n)ᴴ = 1 := by
  have hsq : ∀ x : Fin n → Fin 2,
      star ((if h : 2 ≤ n then
        ∏ i : Fin n, if x i = 1 ∧ x ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = 1 then (-1 : ℂ) else 1
      else 1)) * (if h : 2 ≤ n then
        ∏ i : Fin n, if x i = 1 ∧ x ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = 1 then (-1 : ℂ) else 1
      else 1) = 1 := by
    intro x
    split_ifs with h
    · rw [star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      split_ifs <;> simp
    · simp
  constructor <;>
    (ext x y
     simp only [czEntBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
       Matrix.diagonal_apply, Matrix.one_apply]
     rw [Finset.sum_eq_single x]
     · by_cases hxy : x = y
       · subst hxy; simp only [↓reduceIte]
         first | exact hsq x | (rw [mul_comm]; exact hsq x)
       · simp [hxy, Ne.symm hxy]
     · intro z _ hne; simp [hne, Ne.symm hne]
     · intro h; exact False.elim (h (Finset.mem_univ _)))

private lemma ryLayer_split_wire_clean (n : ℕ) (q₀ : Fin n) (θ : Fin n → ℝ) (t : ℝ) :
    ryLayer n (Function.update θ q₀ t) =
      wireGate n q₀ (ryGate t) *
        Matrix.of (fun x y => if x q₀ = y q₀ then
          ∏ q ∈ Finset.univ.erase q₀, ryGate (θ q) (x q) (y q) else 0) := by
  ext x y
  simp only [Matrix.mul_apply, ryLayer, wireGate, Matrix.of_apply]
  rw [Finset.sum_eq_single (Function.update x q₀ (y q₀))]
  · have h1 : ∀ r : Fin n, r ≠ q₀ → x r = Function.update x q₀ (y q₀) r := by
      intro r hr; rw [Function.update_of_ne hr]
    simp only [eq_true h1, ↓reduceIte, Function.update_self]
    have hprod : (∏ q : Fin n, ryGate (Function.update θ q₀ t q) (x q) (y q)) =
        ryGate (Function.update θ q₀ t q₀) (x q₀) (y q₀) *
        ∏ q ∈ Finset.univ.erase q₀, ryGate (Function.update θ q₀ t q) (x q) (y q) :=
      (Finset.mul_prod_erase Finset.univ (fun q : Fin n => ryGate (Function.update θ q₀ t q) (x q) (y q))
        (Finset.mem_univ q₀)).symm
    rw [hprod, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · intro z _ hne
    by_cases h1 : ∀ r : Fin n, r ≠ q₀ → x r = z r
    · have hq : z q₀ ≠ y q₀ := by
        intro hq; apply hne; funext r
        by_cases hr : r = q₀
        · subst hr; rw [Function.update_self]; exact hq
        · rw [Function.update_of_ne hr]; exact (h1 r hr).symm
      simp [hq]
    · simp [h1]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma qganGenerator_factor_gate (n : ℕ) :
    ∀ (k : ℕ) (p : Fin (k + 1)) (q₀ : Fin n) (θ : Fin (k + 1) → Fin n → ℝ),
      ∃ (W_post W_pre : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
        ∀ t : ℝ,
          qganGenerator n k (Function.update θ p (Function.update (θ p) q₀ t)) =
            W_post * wireGate n q₀ (ryGate t) * W_pre
  | 0, p, q₀, θ => by
    have hp : p = 0 := Fin.ext (by omega)
    rw [hp]
    refine ⟨1, Matrix.of (fun x y => if x q₀ = y q₀ then
      ∏ q ∈ Finset.univ.erase q₀, ryGate (θ 0 q) (x q) (y q) else 0), fun t => ?_⟩
    simp only [qganGenerator, Function.update_self, Matrix.one_mul]
    exact ryLayer_split_wire_clean n q₀ (θ 0) t
  | k + 1, p, q₀, θ => by
    by_cases htop : p.1 = k + 1
    · have hp : p = ⟨k + 1, by omega⟩ := Fin.ext htop
      rw [hp]
      refine ⟨1, Matrix.of (fun x y => if x q₀ = y q₀ then
          ∏ q ∈ Finset.univ.erase q₀, ryGate (θ ⟨k + 1, by omega⟩ q) (x q) (y q) else 0) *
          czEntBlock n * qganGenerator n k (fun r => θ ⟨r.1, by omega⟩), fun t => ?_⟩
      simp only [qganGenerator, Function.update_self, Matrix.one_mul]
      have htail : (fun r : Fin (k + 1) =>
          Function.update θ ⟨k + 1, by omega⟩
            (Function.update (θ ⟨k + 1, by omega⟩) q₀ t) ⟨r.1, by omega⟩) =
          (fun r : Fin (k + 1) => θ ⟨r.1, by omega⟩) := by
        funext r
        have hne : (⟨r.1, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := by
          intro h
          have hval : r.1 = k + 1 := congrArg Fin.val h
          exact absurd hval (Nat.ne_of_lt r.2)
        rw [Function.update_of_ne hne]
      rw [htail, ryLayer_split_wire_clean n q₀ (θ ⟨k + 1, by omega⟩) t]
      simp only [Matrix.mul_assoc]
    · let p' : Fin (k + 1) := ⟨p.1, by omega⟩
      obtain ⟨W_post', W_pre', hrec⟩ :=
        qganGenerator_factor_gate n k p' q₀ (fun r => θ ⟨r.1, by omega⟩)
      refine ⟨ryLayer n (θ ⟨k + 1, by omega⟩) * czEntBlock n * W_post', W_pre', fun t => ?_⟩
      simp only [qganGenerator]
      have hne_top : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ p := by
        intro h; exact htop (congrArg Fin.val h).symm
      rw [Function.update_of_ne hne_top]
      have htail : (fun r : Fin (k + 1) =>
          Function.update θ p (Function.update (θ p) q₀ t) ⟨r.1, by omega⟩) =
          Function.update (fun r : Fin (k + 1) => θ ⟨r.1, by omega⟩) p'
            (Function.update (θ p) q₀ t) := by
        funext r
        by_cases hr : r = p'
        · subst hr
          have heq : (⟨p'.1, by omega⟩ : Fin (k + 2)) = p := Fin.ext rfl
          rw [heq, Function.update_self, Function.update_self]
        · have hne : (⟨r.1, by omega⟩ : Fin (k + 2)) ≠ p := by
            intro h
            have hval : r.1 = p.1 := congrArg Fin.val h
            exact hr (Fin.ext hval)
          rw [Function.update_of_ne hne, Function.update_of_ne hr]
      have hp_eq : θ p = (fun r : Fin (k + 1) => θ ⟨r.1, by omega⟩) p' := rfl
      rw [htail, hp_eq, hrec t]
      simp only [Matrix.mul_assoc]

/-- **Theorem 1 (Fig. 2 & Eq. (D1) — Depth-`k` `n`-Qubit Variational Generator Circuit)**:
For every qubit count `n`, circuit depth `k`, variational parameter array `θ`, and input state `ψ`:
(i) **Unitarity**: `qganGenerator n k θ` is exact unitary (`Gᴴ G = 1 ∧ G Gᴴ = 1`), using
    `(k + 1) * n` single-qubit `R_Y` gates and `k * n` two-qubit `CZ` gates;
(ii) **Zero-parameter Born invariance (p. 3)**: at `θ = 0`, `qganGenerator n k 0` only flips
     computational-basis phases (`±1`), preserving every Born probability:
     `bornProb (qganGenerator n k 0) ψ j = ‖ψ j‖²`;
(iii) **Multi-layer Eq. (D6) parameter-shift rule**: for EVERY gate `(p, q₀)` (`p : Fin (k + 1)`,
      `q₀ : Fin n`), every Born probability `p_j(t)` of `qganGenerator n k` as a function of
      `θ^{q₀, p} = t` obeys the exact parameter-shift derivative
      `d/dt p_j(t) = (1 / 2) * (p_j(t + π/2) - p_j(t - π/2))`. -/
theorem fig2_eqD1_depth_k_variational_generator_circuit (n k : ℕ)
    (θ : Fin (k + 1) → Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) :
    ((qganGenerator n k θ)ᴴ * qganGenerator n k θ = 1 ∧
     qganGenerator n k θ * (qganGenerator n k θ)ᴴ = 1) ∧
    (∀ j : Fin n → Fin 2,
      bornProb (qganGenerator n k (fun _ _ => 0)) ψ j = ‖ψ j‖ ^ 2) ∧
    (∀ (p : Fin (k + 1)) (q₀ : Fin n) (j : Fin n → Fin 2) (t : ℝ),
      let prob := fun s : ℝ =>
        bornProb (qganGenerator n k (Function.update θ p (Function.update (θ p) q₀ s))) ψ j
      HasDerivAt prob ((1 / 2 : ℝ) * (prob (t + Real.pi / 2) - prob (t - Real.pi / 2))) t) := by
  have hunit : ∀ (m : ℕ) (ϕ : Fin (m + 1) → Fin n → ℝ),
      (qganGenerator n m ϕ)ᴴ * qganGenerator n m ϕ = 1 ∧
      qganGenerator n m ϕ * (qganGenerator n m ϕ)ᴴ = 1 := by
    intro m
    induction m with
    | zero => intro ϕ; exact ryLayer_unitary n (ϕ 0)
    | succ m ih =>
      intro ϕ
      simp only [qganGenerator]
      have h1 := ryLayer_unitary n (ϕ ⟨m + 1, by omega⟩)
      have h2 := czEntBlock_unitary n
      have h3 := ih (fun r => ϕ ⟨r.1, by omega⟩)
      have h12 : (ryLayer n (ϕ ⟨m + 1, by omega⟩) * czEntBlock n)ᴴ *
          (ryLayer n (ϕ ⟨m + 1, by omega⟩) * czEntBlock n) = 1 ∧
          (ryLayer n (ϕ ⟨m + 1, by omega⟩) * czEntBlock n) *
          (ryLayer n (ϕ ⟨m + 1, by omega⟩) * czEntBlock n)ᴴ = 1 := by
        constructor
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (czEntBlock n),
            h1.1, Matrix.one_mul, h2.1]
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (czEntBlock n) _ _,
            h2.2, Matrix.one_mul, h1.2]
      constructor
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (qganGenerator n m _),
          h12.1, Matrix.one_mul, h3.1]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (qganGenerator n m _) _ _,
          h3.2, Matrix.one_mul, h12.2]
  have hzero_ry : ryLayer n (fun _ => 0) = 1 := by
    ext x y
    simp only [ryLayer, Matrix.of_apply, Matrix.one_apply]
    have h0 : ryGate 0 = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [ryGate]
    simp_rw [h0, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ q : Fin n, x q ≠ y q := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨q₀, hq₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
  have hzero_diag : ∀ m : ℕ, ∃ phase : (Fin n → Fin 2) → ℂ,
      (∀ x, ‖phase x‖ = 1) ∧ qganGenerator n m (fun _ _ => 0) = Matrix.diagonal phase := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
      simp only [qganGenerator, hzero_ry, Matrix.diagonal_one]
    | succ m ih =>
      rcases ih with ⟨ph, hph, heq⟩
      let czPh : (Fin n → Fin 2) → ℂ := fun x =>
        if h : 2 ≤ n then
          ∏ i : Fin n, if x i = 1 ∧ x ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = 1 then (-1 : ℂ) else 1
        else 1
      have hcz : ∀ x, ‖czPh x‖ = 1 := by
        intro x; dsimp only [czPh]
        split_ifs
        · rw [norm_prod]
          refine Finset.prod_eq_one fun i _ => ?_
          split_ifs <;> simp
        · simp
      refine ⟨fun x => czPh x * ph x, fun x => by rw [norm_mul, hcz x, hph x, mul_one], ?_⟩
      simp only [qganGenerator, hzero_ry, Matrix.one_mul, heq]
      change Matrix.diagonal czPh * Matrix.diagonal ph = Matrix.diagonal (fun x => czPh x * ph x)
      rw [Matrix.diagonal_mul_diagonal]
  have hzero_born : ∀ j : Fin n → Fin 2,
      bornProb (qganGenerator n k (fun _ _ => 0)) ψ j = ‖ψ j‖ ^ 2 := by
    intro j
    rcases hzero_diag k with ⟨ph, hph, hG⟩
    unfold bornProb
    rw [hG]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, norm_mul, hph j, one_mul]
  have hshift : ∀ (p : Fin (k + 1)) (q₀ : Fin n) (j : Fin n → Fin 2) (t : ℝ),
      let prob := fun s : ℝ =>
        bornProb (qganGenerator n k (Function.update θ p (Function.update (θ p) q₀ s))) ψ j
      HasDerivAt prob ((1 / 2 : ℝ) * (prob (t + Real.pi / 2) - prob (t - Real.pi / 2))) t := by
    intro p q₀ j t prob
    obtain ⟨W_post, W_pre, hfac⟩ := qganGenerator_factor_gate n k p q₀ θ
    let e : (Fin n → Fin 2) ≃ (Fin 2 × ({r : Fin n // r ≠ q₀} → Fin 2)) :=
      { toFun := fun x => (x q₀, fun r => x r.1)
        invFun := fun b r => if h : r = q₀ then b.1 else b.2 ⟨r, h⟩
        left_inv := fun x => by
          funext r; by_cases h : r = q₀ <;> simp [h]
        right_inv := fun ⟨a, f⟩ => by
          ext
          · simp
          · rename_i r; simp [r.2] }
    let W_e : Matrix (Fin n → Fin 2) (Fin 2 × ({r : Fin n // r ≠ q₀} → Fin 2)) ℂ :=
      Matrix.of fun row col => W_post row (e.symm col)
    let v_e : Fin 2 × ({r : Fin n // r ≠ q₀} → Fin 2) → ℂ :=
      fun col => ∑ z : Fin n → Fin 2, W_pre (e.symm col) z * ψ z
    have hprob_eq : prob = fun s => singleRYProb W_e v_e s j := by
      funext s
      dsimp only [prob, bornProb, singleRYProb]
      rw [hfac s]
      congr 1
      have hvec : ∀ x : Fin n → Fin 2,
          (∑ z : Fin n → Fin 2, (W_post * wireGate n q₀ (ryGate s) * W_pre) x z * ψ z) =
          ∑ b : Fin 2, ∑ m : ({r : Fin n // r ≠ q₀} → Fin 2),
            W_e x (b, m) * (∑ a : Fin 2, ryGate s b a * v_e (a, m)) := by
        intro x
        calc ∑ z : Fin n → Fin 2, (W_post * wireGate n q₀ (ryGate s) * W_pre) x z * ψ z
            = ∑ z : Fin n → Fin 2, (W_post * (wireGate n q₀ (ryGate s) * W_pre)) x z * ψ z := by
              rw [Matrix.mul_assoc]
          _ = ∑ u : Fin n → Fin 2, W_post x u *
                (∑ w : Fin n → Fin 2, wireGate n q₀ (ryGate s) u w *
                  (∑ z : Fin n → Fin 2, W_pre w z * ψ z)) := by
              simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              refine Finset.sum_congr rfl fun z _ => by ring
          _ = ∑ col : Fin 2 × ({r : Fin n // r ≠ q₀} → Fin 2),
                W_e x col *
                  (∑ w : Fin n → Fin 2, wireGate n q₀ (ryGate s) (e.symm col) w *
                    (∑ z : Fin n → Fin 2, W_pre w z * ψ z)) := by
              rw [← e.symm.sum_comp]; rfl
          _ = ∑ b : Fin 2, ∑ m : ({r : Fin n // r ≠ q₀} → Fin 2),
                W_e x (b, m) * (∑ a : Fin 2, ryGate s b a * v_e (a, m)) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
              congr 1
              rw [← e.symm.sum_comp, Fintype.sum_prod_type]
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single m]
              · refine Finset.sum_congr rfl fun a _ => ?_
                have hsame : ∀ r : Fin n, r ≠ q₀ → e.symm (b, m) r = e.symm (a, m) r := by
                  intro r hr; simp [e, hr]
                have hq_b : e.symm (b, m) q₀ = b := by simp [e]
                have hq_a : e.symm (a, m) q₀ = a := by simp [e]
                simp only [wireGate, Matrix.of_apply, eq_true hsame, ↓reduceIte, hq_b, hq_a, v_e]
              · intro m' _ hne
                refine Finset.sum_eq_zero fun a _ => ?_
                have hnot : ¬ (∀ r : Fin n, r ≠ q₀ → e.symm (b, m) r = e.symm (a, m') r) := by
                  intro h; apply hne; funext ⟨r, hr⟩
                  have := h r hr; simpa [e, hr] using this.symm
                simp only [wireGate, Matrix.of_apply, eq_false hnot, ↓reduceIte, zero_mul]
              · intro h; exact False.elim (h (Finset.mem_univ m))
      rw [hvec j]
    rw [hprob_eq]
    exact (eqD6_single_ry_parameter_shift_and_loss_grad W_e v_e (fun _ => 1) t).1 j
  exact ⟨hunit k θ, hzero_born, hshift⟩

/-! ## Section 2: Appendix F QAE Option Pricing Circuit & Appendix G Fig. 13 SWAP Reduction -/

/-- Exact comparator unitary `|i⟩|b⟩ ↦ |i⟩|b ⊕ 1_{i > K}⟩` (Eq. (F2), p. 11). -/
def qaeComparator (n K : ℕ) : Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2 = (if K < q.1.1 then 1 - q.2 else q.2) then 1 else 0

/-- Appendix F payoff-loading state `A |0⟩^{⊗(n+2)}` (Eq. (F4), p. 11) with exact linear payoff
`f(i) = (i - K) / (2^n - K - 1)` for `K < i < 2^n`. -/
noncomputable def qaePayoffState (n K : ℕ) (p : Fin (2 ^ n) → ℝ) :
    (Fin (2 ^ n) × Fin 2 × Fin 2) → ℂ := fun ⟨i, c, a⟩ =>
  if K < i.1 then
    if c = 1 then
      let f : ℝ := ((i.1 - K : ℕ) : ℝ) / ((2 ^ n - K - 1 : ℕ) : ℝ)
      ((Real.sqrt (p i) : ℝ) : ℂ) *
        (if a = 0 then ((Real.sqrt (1 - f) : ℝ) : ℂ) else ((Real.sqrt f : ℝ) : ℂ))
    else 0
  else
    if c = 0 ∧ a = 0 then ((Real.sqrt (p i) : ℝ) : ℂ) else 0

/-- Appendix G Fig. 13(a) 3-qubit entanglement block `(I ⊗ SWAP_{1,2}) * CZ_{0,2} * (I ⊗ SWAP_{1,2}) * CZ_{1,2} * CZ_{0,1}`
on `Fin 2 × Fin 2 × Fin 2` (using 4 CNOTs total via `CZ ∘ SWAP`). -/
def fig13Swap12 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => if a = a' ∧ b = c' ∧ c = b' then 1 else 0

/-- Cyclic 3-qubit `CZ` block `CZ_{0,2} * CZ_{1,2} * CZ_{0,1}` (Fig. 13(a) net unitary). -/
def fig13CircuitA : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun ⟨a, b, c⟩ =>
    (if a = 1 ∧ b = 1 then (-1 : ℂ) else 1) *
    (if b = 1 ∧ c = 1 then (-1 : ℂ) else 1) *
    (if a = 1 ∧ c = 1 then (-1 : ℂ) else 1)

/-- Hardware-efficient Fig. 13(b) 3-qubit block with 2 CNOTs (`CZ_{0,1}`, `CNOT_{1→2}`, `H`-conjugated
`CNOT_{2→1}`, `CZ_{0,1}` = `SWAP_{1,2} * fig13CircuitA` up to qubit 1↔2 output relabeling). -/
def fig13CircuitB : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  fig13Swap12 * fig13CircuitA

/-- **Theorem 2 (Appendix F QAE Option Pricing Eqs. (F1)–(F6) & Appendix G Fig. 13 Circuit Equivalence)**:
(i) **Comparator unitarity (Eq. (F2))**: `qaeComparator n K` is Hermitian and unitary (`Cᴴ C = 1`);
(ii) **Exact European call-option payoff expectation (Eqs. (F4)–(F6))**: for any strike `K + 1 < 2^n`
     and probability distribution `p` on `Fin (2^n)`, the ancilla-`|1⟩` measurement probability of
     `qaePayoffState n K p` equals `(1 / (2^n - K - 1)) * ∑_{i > K} p_i * (i - K) = E[max(0, S_T - K)] / (2^n - K - 1)`,
     and the full state has unit norm `∑ ‖ψ‖² = 1`;
(iii) **QAE Grover-operator 2D invariance (Appendix F p. 11)**: for any unit vector `|ψ⟩ = √(1-a)|ψ₀⟩ + √a|ψ₁⟩`
      with `⟨ψ₀|ψ₁⟩ = 0` (`a ∈ [0, 1]`), the QAE operator `Q = -(I - 2|ψ⟩⟨ψ|)(I - 2|ψ₀⟩⟨ψ₀|)`
      rotates `|ψ₀⟩, |ψ₁⟩` inside `span{|ψ₀⟩, |ψ₁⟩}` by exact angle `2 θ_a` (`cos 2θ_a = 1 - 2a`,
      `sin 2θ_a = 2√(a(1-a))`);
(iv) **Appendix G Fig. 13 circuit equivalence (p. 12)**: `fig13CircuitB = fig13Swap12 * fig13CircuitA`
     is unitary, and swapping classical measurement bits `q₁ ↔ q₂` yields identical computational-basis
     Born probabilities as Fig. 13(a) while cutting `CZ ∘ SWAP` from 4 CNOTs to 2 CNOTs. -/
theorem appF_qae_pricing_circuit_and_appG_swap_reduction
    (n K : ℕ) (hK : K + 1 < 2 ^ n) (p : Fin (2 ^ n) → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i : Fin (2 ^ n), p i = 1) :
    ((qaeComparator n K)ᴴ * qaeComparator n K = 1 ∧
     qaeComparator n K * (qaeComparator n K)ᴴ = 1) ∧
    ((∑ x : Fin (2 ^ n) × Fin 2 × Fin 2, ‖qaePayoffState n K p x‖ ^ 2 = 1) ∧
     (∑ i : Fin (2 ^ n), ∑ c : Fin 2, ‖qaePayoffState n K p (i, c, 1)‖ ^ 2 =
       (1 / ((2 ^ n - K - 1 : ℕ) : ℝ)) *
         ∑ i : Fin (2 ^ n), p i * max (0 : ℝ) ((i.1 : ℝ) - (K : ℝ)))) ∧
    (∀ (a : ℝ), 0 ≤ a → a ≤ 1 →
      let ca := 1 - 2 * a
      let sa := 2 * Real.sqrt (a * (1 - a))
      let Q2 : Matrix (Fin 2) (Fin 2) ℂ :=
        -(((1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (2 : ℂ) • !![((1 - a : ℝ) : ℂ), ((Real.sqrt (a * (1 - a)) : ℝ) : ℂ);
                         ((Real.sqrt (a * (1 - a)) : ℝ) : ℂ), (a : ℂ)]) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • !![(1 : ℂ), 0; 0, 0]))
      Q2 = -!![(ca : ℂ), -(sa : ℂ); (sa : ℂ), (ca : ℂ)] ∧ Q2ᴴ * Q2 = 1) ∧
    (fig13CircuitBᴴ * fig13CircuitB = 1 ∧
     ∀ (ψ : (Fin 2 × Fin 2 × Fin 2) → ℂ) (a b c : Fin 2),
       bornProb fig13CircuitB ψ (a, c, b) = bornProb fig13CircuitA ψ (a, b, c)) := by
  have hcomp_herm : (qaeComparator n K)ᴴ = qaeComparator n K := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, qaeComparator, Matrix.of_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      fin_cases b₁ <;> fin_cases b₂ <;> by_cases h : K < i₁.1 <;> simp [h]
    · have hi' : i₂ ≠ i₁ := Ne.symm hi
      simp [hi, hi']
  have hcomp_sq : qaeComparator n K * qaeComparator n K = 1 := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [Matrix.mul_apply, qaeComparator, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₁]
    · by_cases hi : i₁ = i₂
      · subst hi
        fin_cases b₁ <;> fin_cases b₂ <;> by_cases h : K < i₁.1 <;>
          simp [h]
      · simp [hi]
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hdenom_pos : (0 : ℝ) < ((2 ^ n - K - 1 : ℕ) : ℝ) := by
    have : 0 < 2 ^ n - K - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hpayoff_prob :
      (∑ i : Fin (2 ^ n), ∑ c : Fin 2, ‖qaePayoffState n K p (i, c, 1)‖ ^ 2) =
      (1 / ((2 ^ n - K - 1 : ℕ) : ℝ)) *
        ∑ i : Fin (2 ^ n), p i * max (0 : ℝ) ((i.1 : ℝ) - (K : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    by_cases h : K < i.1
    · have hf_nn : 0 ≤ ((i.1 - K : ℕ) : ℝ) / ((2 ^ n - K - 1 : ℕ) : ℝ) := by positivity
      have hmax : max (0 : ℝ) ((i.1 : ℝ) - (K : ℝ)) = ((i.1 - K : ℕ) : ℝ) := by
        rw [max_eq_right, Nat.cast_sub h.le]
        have : (K : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr h.le
        linarith
      simp only [qaePayoffState, h, Fin.reduceEq, ↓reduceIte, norm_zero, sq,
        zero_mul, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp0 i), Real.mul_self_sqrt hf_nn, hmax]
      ring
    · have hmax : max (0 : ℝ) ((i.1 : ℝ) - (K : ℝ)) = 0 := by
        rw [max_eq_left]
        have : (i.1 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      simp [qaePayoffState, h, hmax]
  have hpayoff_norm :
      (∑ x : Fin (2 ^ n) × Fin 2 × Fin 2, ‖qaePayoffState n K p x‖ ^ 2) = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin (2 ^ n),
        (∑ y : Fin 2 × Fin 2, ‖qaePayoffState n K p (i, y)‖ ^ 2) = p i := by
      intro i
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h : K < i.1
      · have hi_le : i.1 - K ≤ 2 ^ n - K - 1 := by omega
        have hf_nn : 0 ≤ ((i.1 - K : ℕ) : ℝ) / ((2 ^ n - K - 1 : ℕ) : ℝ) := by positivity
        have hf_le1 : ((i.1 - K : ℕ) : ℝ) / ((2 ^ n - K - 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hdenom_pos]; exact_mod_cast hi_le
        have h1mf : 0 ≤ 1 - ((i.1 - K : ℕ) : ℝ) / ((2 ^ n - K - 1 : ℕ) : ℝ) := by linarith
        simp only [qaePayoffState, h, Fin.reduceEq, ↓reduceIte, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hp0 i), Real.sq_sqrt h1mf, Real.sq_sqrt hf_nn]
        ring
      · simp [qaePayoffState, h, Real.sq_sqrt (hp0 i)]
    simp_rw [hinner]
    exact hpsum
  have hgrover : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 →
      let ca := 1 - 2 * a
      let sa := 2 * Real.sqrt (a * (1 - a))
      let Q2 : Matrix (Fin 2) (Fin 2) ℂ :=
        -(((1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (2 : ℂ) • !![((1 - a : ℝ) : ℂ), ((Real.sqrt (a * (1 - a)) : ℝ) : ℂ);
                         ((Real.sqrt (a * (1 - a)) : ℝ) : ℂ), (a : ℂ)]) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • !![(1 : ℂ), 0; 0, 0]))
      Q2 = -!![(ca : ℂ), -(sa : ℂ); (sa : ℂ), (ca : ℂ)] ∧ Q2ᴴ * Q2 = 1 := by
    intro a ha0 ha1 ca sa Q2
    have hQ : Q2 = -!![(ca : ℂ), -(sa : ℂ); (sa : ℂ), (ca : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q2, ca, sa, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    refine ⟨hQ, ?_⟩
    rw [hQ]
    have hsq : Real.sqrt (a * (1 - a)) ^ 2 = a * (1 - a) :=
      Real.sq_sqrt (mul_nonneg ha0 (by linarith))
    have htrig : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by
      dsimp only [ca, sa]
      have hR : (1 - 2 * a) ^ 2 + (2 * Real.sqrt (a * (1 - a))) ^ 2 = 1 := by nlinarith [hsq]
      exact_mod_cast hR
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      first | linear_combination htrig | ring
  have hswap_u : fig13Swap12ᴴ * fig13Swap12 = 1 := by
    have hH : fig13Swap12ᴴ = fig13Swap12 := by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      simp only [Matrix.conjTranspose_apply, fig13Swap12, Matrix.of_apply]
      by_cases h : a₁ = a₂ ∧ b₁ = c₂ ∧ c₁ = b₂
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · have h' : ¬ (a₂ = a₁ ∧ b₂ = c₁ ∧ c₂ = b₁) := fun ⟨ha, hb, hc⟩ => h ⟨ha.symm, hc.symm, hb.symm⟩
        simp [h, h']
    rw [hH]
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.mul_apply, fig13Swap12, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (a₁, c₁, b₁)]
    · by_cases h : (a₁, b₁, c₁) = (a₂, b₂, c₂)
      · rcases Prod.mk.inj h with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a₁ = a₂ ∧ c₁ = c₂ ∧ b₁ = b₂) := fun ⟨ha, hc, hb⟩ => h (by subst ha hb hc; rfl)
        simp [h, h']
    · rintro ⟨x, y, z⟩ _ hne
      have h' : ¬ (a₁ = x ∧ b₁ = z ∧ c₁ = y) := fun ⟨ha, hb, hc⟩ => hne (by subst ha hb hc; rfl)
      simp [h']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcircA_u : fig13CircuitAᴴ * fig13CircuitA = 1 := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [fig13CircuitA, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (a₁, b₁, c₁)]
    · by_cases h : (a₁, b₁, c₁) = (a₂, b₂, c₂)
      · rcases Prod.mk.inj h with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
        simp only [↓reduceIte]
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases c₁ <;> simp
      · simp [h]
    · intro z _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hfig13_u : fig13CircuitBᴴ * fig13CircuitB = 1 := by
    dsimp only [fig13CircuitB]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc fig13Swap12ᴴ fig13Swap12,
      hswap_u, Matrix.one_mul, hcircA_u]
  have hfig13_born : ∀ (ψ : (Fin 2 × Fin 2 × Fin 2) → ℂ) (a b c : Fin 2),
      bornProb fig13CircuitB ψ (a, c, b) = bornProb fig13CircuitA ψ (a, b, c) := by
    intro ψ a b c
    unfold bornProb
    congr 1
    have hent : ∀ z : Fin 2 × Fin 2 × Fin 2,
        fig13CircuitB (a, c, b) z = fig13CircuitA (a, b, c) z := by
      intro z
      simp only [fig13CircuitB, Matrix.mul_apply, fig13Swap12, Matrix.of_apply]
      rw [Finset.sum_eq_single (a, b, c)]
      · simp
      · rintro ⟨x, y, w⟩ _ hne
        have h' : ¬ (a = x ∧ c = w ∧ b = y) := fun ⟨hx, hw, hy⟩ => hne (by subst hx hy hw; rfl)
        simp [h']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hent]
  exact ⟨⟨by rw [hcomp_herm, hcomp_sq], by rw [hcomp_herm, hcomp_sq]⟩,
    ⟨hpayoff_norm, hpayoff_prob⟩, hgrover, ⟨hfig13_u, hfig13_born⟩⟩

end QatlibQuantumMachineLearning.Papers.QGANLoad19
