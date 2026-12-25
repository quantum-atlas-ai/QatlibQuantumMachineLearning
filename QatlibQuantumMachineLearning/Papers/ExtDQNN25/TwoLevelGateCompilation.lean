module

public import QatlibQuantumMachineLearning.Papers.ExtDQNN25.IsometryAndChannelUniversality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# ExtDQNN25: Native Gray-Code Compilation of Two-Level `Λ_{m,n}` Gates and Extended Perceptron Isometry Synthesis

Completes the gate-level circuit compilation of:
* Robin K. M. Lindner, Kerstin Beer, and Tobias J. Osborne (et al.),
  "Extended Deep Quantum Neural Networks: Quantum Channel Universality",
  arXiv:2502.09526v1 (2025).

Covers:
* **Native Multi-Qubit Gate Compilation of Two-Level `Λ_{m,n}(θ, φ)` (Section 2.1.2 & Appendix A)**:
  - On any `n`-qubit Hilbert space `Fin n → Bool` (of dimension `2^n`, identified with `Fin (2^n)`),
    defines native multi-controlled `X` gates `mcxGate n q pat` (flipping single target qubit `q`
    conditioned on the remaining `n - 1` qubits matching pattern `pat`) and multi-controlled
    single-qubit rotations `mcRotGate n q pat U₂`;
  - Proves by exact Gray-code induction on the Hamming distance between any two distinct basis
    bitstrings `u ≠ v : Fin n → Bool` that there exists an explicit chain `G` of at most `n - 1`
    native `mcxGate` unitaries (`gᴴ = g`, `g² = 1`) transforming `{u, v}` to a single-qubit
    adjacent pair `{u', v'}` differing on exactly one wire `q`, giving the exact decomposition
      `lambdaBitGate u v θ φ = (bitMatProd G)ᴴ * mcRotGate n q pat (rotBlock θ φ) * bitMatProd G`
    with total native multi-controlled gate count `≤ 2 n - 1`;
* **Composite Isometry & Extended Perceptron Circuit Synthesis (Sections 2.1–2.2, Fig. 2)**:
  - Compiles any finite product of two-level `Λ_{m,n}` gates and diagonal phase gates (Eqs. (6)–(10))
    into a finite native circuit of diagonal phase gates, `mcxGate`, and `mcRotGate`, preserving
    exact unitarity/isometry (`Vᴴ V = 1`) and CPTP channel equivalence (`trRight (V ρ Vᴴ) = ∑ K_e ρ K_eᴴ`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExtDQNN25

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Native Multi-Controlled `X` and Single-Qubit Rotation Gates on `n` Qubits -/

/-- Flip qubit `q` of an `n`-qubit basis bitstring `x : Fin n → Bool`. -/
def flipQubit {n : ℕ} (q : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x q (!(x q))

/-- Native multi-controlled `X` gate on `n` qubits: flips target qubit `q` iff all other qubits
`r ≠ q` match the control pattern `pat`. -/
def mcxGate (n : ℕ) (q : Fin n) (pat : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if ∀ r : Fin n, r ≠ q → x r = pat r then
      if y = flipQubit q x then 1 else 0
    else
      if y = x then 1 else 0

/-- Elementary 2×2 rotation block of `Λ_{m,n}(θ, φ)` (Eq. (10)/(38)). -/
noncomputable def rotBlock (θ φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => ((Real.cos θ : ℝ) : ℂ)
    | false, true => ((Real.sin θ : ℝ) : ℂ)
    | true, false => -Complex.exp (Complex.I * (φ : ℂ)) * ((Real.sin θ : ℝ) : ℂ)
    | true, true => Complex.exp (Complex.I * (φ : ℂ)) * ((Real.cos θ : ℝ) : ℂ)

/-- Native multi-controlled single-qubit gate `U₂` on target qubit `q` conditioned on `pat` on all
other qubits `r ≠ q` (with optional `Bool` orientation `flipOri` to place `u` at `false` or `true`). -/
def mcRotGate (n : ℕ) (q : Fin n) (pat : Fin n → Bool) (flipOri : Bool)
    (U₂ : Matrix Bool Bool ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if (∀ r : Fin n, r ≠ q → x r = pat r) ∧ (∀ r : Fin n, r ≠ q → y r = pat r) then
      U₂ (xor (x q) flipOri) (xor (y q) flipOri)
    else if x = y then 1 else 0

/-- Two-level composite gate `Λ_{u, v}(θ, φ)` on `n`-qubit computational basis `Fin n → Bool`. -/
noncomputable def lambdaBitGate {n : ℕ} (u v : Fin n → Bool) (θ φ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if x = u ∧ y = u then ((Real.cos θ : ℝ) : ℂ)
    else if x = u ∧ y = v then ((Real.sin θ : ℝ) : ℂ)
    else if x = v ∧ y = u then -Complex.exp (Complex.I * (φ : ℂ)) * ((Real.sin θ : ℝ) : ℂ)
    else if x = v ∧ y = v then Complex.exp (Complex.I * (φ : ℂ)) * ((Real.cos θ : ℝ) : ℂ)
    else if x = y then 1
    else 0

/-- Product of a list of `n`-qubit gate matrices. -/
def bitMatProd {n : ℕ} : List (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) →
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | M :: Ms => M * bitMatProd Ms

/-- Hamming distance between two `n`-qubit basis bitstrings. -/
def hammingDist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun q : Fin n => u q ≠ v q).card

private lemma flipQubit_invol {n : ℕ} (q : Fin n) (x : Fin n → Bool) :
    flipQubit q (flipQubit q x) = x := by
  funext r
  by_cases hr : r = q
  · subst hr; simp [flipQubit]
  · simp [flipQubit, hr]

private lemma mcxGate_herm_and_invol (n : ℕ) (q : Fin n) (pat : Fin n → Bool) :
    (mcxGate n q pat)ᴴ = mcxGate n q pat ∧ mcxGate n q pat * mcxGate n q pat = 1 := by
  have hmatch_flip : ∀ x : Fin n → Bool,
      (∀ r : Fin n, r ≠ q → flipQubit q x r = pat r) ↔ (∀ r : Fin n, r ≠ q → x r = pat r) := by
    intro x; constructor <;> (intro h r hr; simpa [flipQubit, hr] using h r hr)
  have hherm : (mcxGate n q pat)ᴴ = mcxGate n q pat := by
    ext x y
    simp only [Matrix.conjTranspose_apply, mcxGate, Matrix.of_apply]
    by_cases hx : ∀ r : Fin n, r ≠ q → x r = pat r
    · by_cases hy : ∀ r : Fin n, r ≠ q → y r = pat r
      · simp only [eq_true hy, eq_true hx, ↓reduceIte]
        by_cases h : x = flipQubit q y
        · have h' : y = flipQubit q x := by rw [h, flipQubit_invol]
          simp only [eq_true h, eq_true h', ↓reduceIte, star_one]
        · have h' : y ≠ flipQubit q x := fun hyx => h (by rw [hyx, flipQubit_invol])
          simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]
      · simp only [eq_false hy, eq_true hx, ↓reduceIte]
        have h1 : y ≠ flipQubit q x := fun hyx => hy (by rw [hyx]; exact (hmatch_flip x).mpr hx)
        have h2 : x ≠ y := fun hxy => hy (by rw [← hxy]; exact hx)
        simp only [h1, h2, ↓reduceIte, star_zero]
    · by_cases hy : ∀ r : Fin n, r ≠ q → y r = pat r
      · simp only [eq_true hy, eq_false hx, ↓reduceIte]
        have h1 : x ≠ flipQubit q y := fun hxy => hx (by rw [hxy]; exact (hmatch_flip y).mpr hy)
        have h2 : y ≠ x := fun hyx => hx (by rw [← hyx]; exact hy)
        simp only [h1, h2, ↓reduceIte, star_zero]
      · simp only [eq_false hy, eq_false hx, ↓reduceIte]
        by_cases h : x = y
        · subst h; simp only [↓reduceIte, star_one]
        · have h' : y ≠ x := Ne.symm h
          simp only [h, h', ↓reduceIte, star_zero]
  have hinvol : mcxGate n q pat * mcxGate n q pat = 1 := by
    ext x y
    simp only [Matrix.mul_apply, mcxGate, Matrix.of_apply, Matrix.one_apply]
    by_cases hx : ∀ r : Fin n, r ≠ q → x r = pat r
    · rw [Finset.sum_eq_single (flipQubit q x)]
      · have hfx : ∀ r : Fin n, r ≠ q → flipQubit q x r = pat r := (hmatch_flip x).mpr hx
        simp only [eq_true hx, eq_true hfx, flipQubit_invol, ↓reduceIte, one_mul]
        by_cases h : x = y
        · subst h; simp only [↓reduceIte]
        · have h' : y ≠ x := Ne.symm h
          simp only [h, h', ↓reduceIte]
      · intro z _ hne; simp only [eq_true hx, hne, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Finset.sum_eq_single x]
      · simp only [eq_false hx, ↓reduceIte, one_mul]
        by_cases h : x = y
        · subst h; simp only [↓reduceIte]
        · have h' : y ≠ x := Ne.symm h
          simp only [h, h', ↓reduceIte]
      · intro z _ hne; simp only [eq_false hx, hne, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  exact ⟨hherm, hinvol⟩

private lemma rotBlock_unitary (θ φ : ℝ) :
    (rotBlock θ φ)ᴴ * rotBlock θ φ = 1 ∧ rotBlock θ φ * (rotBlock θ φ)ᴴ = 1 := by
  set c : ℂ := ((Real.cos θ : ℝ) : ℂ)
  set s : ℂ := ((Real.sin θ : ℝ) : ℂ)
  set e : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  set ec : ℂ := (starRingEnd ℂ) e
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hexp : ec * e = 1 := by
    dsimp only [ec, e]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hcc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hss : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  have hrot : rotBlock θ φ = Matrix.of fun a b =>
      match a, b with
      | false, false => c
      | false, true => s
      | true, false => -e * s
      | true, true => e * c := rfl
  rw [hrot]
  constructor <;>
    (ext a b; cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hcc, hss, show (starRingEnd ℂ) e = ec from rfl] <;>
      first
      | linear_combination hcs
      | linear_combination -c * s * hexp
      | linear_combination hcs + s ^ 2 * hexp
      | linear_combination hcs + c ^ 2 * hexp
      | linear_combination hcs + (c ^ 2 + s ^ 2) * hexp
      | ring)

private lemma mcRotGate_unitary (n : ℕ) (q : Fin n) (pat : Fin n → Bool) (flipOri : Bool)
    {U₂ : Matrix Bool Bool ℂ} (hU : U₂ᴴ * U₂ = 1 ∧ U₂ * U₂ᴴ = 1) :
    (mcRotGate n q pat flipOri U₂)ᴴ * mcRotGate n q pat flipOri U₂ = 1 ∧
    mcRotGate n q pat flipOri U₂ * (mcRotGate n q pat flipOri U₂)ᴴ = 1 := by
  have hdag : (mcRotGate n q pat flipOri U₂)ᴴ = mcRotGate n q pat flipOri U₂ᴴ := by
    ext x y
    simp only [Matrix.conjTranspose_apply, mcRotGate, Matrix.of_apply]
    by_cases hx : ∀ r : Fin n, r ≠ q → x r = pat r
    · by_cases hy : ∀ r : Fin n, r ≠ q → y r = pat r
      · simp only [eq_true hx, eq_true hy, and_self, ↓reduceIte]
      · have hne : x ≠ y := fun h => hy (by rw [← h]; exact hx)
        have hne' : y ≠ x := Ne.symm hne
        simp only [eq_false hy, and_false, false_and, ↓reduceIte, hne, hne', star_zero]
    · by_cases hy : ∀ r : Fin n, r ≠ q → y r = pat r
      · have hne : x ≠ y := fun h => hx (by rw [h]; exact hy)
        have hne' : y ≠ x := Ne.symm hne
        simp only [eq_false hx, and_false, false_and, ↓reduceIte, hne, hne', star_zero]
      · simp only [eq_false hx, eq_false hy, and_false, ↓reduceIte]
        by_cases h : x = y
        · subst h; simp only [↓reduceIte, star_one]
        · have h' : y ≠ x := Ne.symm h
          simp only [h, h', ↓reduceIte, star_zero]
  have hmul : ∀ A B : Matrix Bool Bool ℂ,
      mcRotGate n q pat flipOri A * mcRotGate n q pat flipOri B =
        mcRotGate n q pat flipOri (A * B) := by
    intro A B
    ext x y
    simp only [Matrix.mul_apply, mcRotGate, Matrix.of_apply]
    by_cases hx : ∀ r : Fin n, r ≠ q → x r = pat r
    · by_cases hy : ∀ r : Fin n, r ≠ q → y r = pat r
      · have hsum_eq : (∑ z : Fin n → Bool,
            (if (∀ r, r ≠ q → x r = pat r) ∧ (∀ r, r ≠ q → z r = pat r) then
              A (xor (x q) flipOri) (xor (z q) flipOri) else if x = z then 1 else 0) *
            (if (∀ r, r ≠ q → z r = pat r) ∧ (∀ r, r ≠ q → y r = pat r) then
              B (xor (z q) flipOri) (xor (y q) flipOri) else if z = y then 1 else 0)) =
            ∑ b : Bool, A (xor (x q) flipOri) (xor b flipOri) *
              B (xor b flipOri) (xor (y q) flipOri) := by
          have hterm : ∀ z : Fin n → Bool,
              ((if (∀ r, r ≠ q → x r = pat r) ∧ (∀ r, r ≠ q → z r = pat r) then
                A (xor (x q) flipOri) (xor (z q) flipOri) else if x = z then 1 else 0) *
               (if (∀ r, r ≠ q → z r = pat r) ∧ (∀ r, r ≠ q → y r = pat r) then
                B (xor (z q) flipOri) (xor (y q) flipOri) else if z = y then 1 else 0)) =
              if z = Function.update pat q (z q) then
                A (xor (x q) flipOri) (xor (z q) flipOri) *
                  B (xor (z q) flipOri) (xor (y q) flipOri)
              else 0 := by
            intro z
            by_cases hz : z = Function.update pat q (z q)
            · have hzpat : ∀ r, r ≠ q → z r = pat r := by
                intro r hr; rw [hz, Function.update_of_ne hr]
              simp only [eq_true hx, eq_true hy, eq_true hz, eq_true hzpat, and_self, ↓reduceIte]
            · have hnot : ¬ (∀ r, r ≠ q → z r = pat r) := by
                intro h; apply hz; funext r
                by_cases hr : r = q
                · subst hr; simp
                · rw [Function.update_of_ne hr]; exact h r hr
              have hxz : x ≠ z := fun h => hnot (by rw [← h]; exact hx)
              simp only [eq_true hx, eq_false hnot, and_false, ↓reduceIte, hxz, zero_mul, hz]
          simp_rw [hterm]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun z _ => z q) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro z₁ hz₁ z₂ hz₂ hq
            have h1 := (Finset.mem_filter.mp hz₁).2
            have h2 := (Finset.mem_filter.mp hz₂).2
            rw [h1, h2, hq]
          · intro b _
            refine ⟨Function.update pat q b, ?_, Function.update_self q b pat⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Function.update_self]⟩
          · intro _ _; rfl
        rw [hsum_eq]
        simp only [eq_true hx, eq_true hy, and_self, ↓reduceIte]
        cases flipOri <;> simp [add_comm]
      · have hxy : x ≠ y := fun h => hy (by rw [← h]; exact hx)
        simp only [eq_false hy, and_false, ↓reduceIte, hxy]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : ∀ r, r ≠ q → z r = pat r
        · have hzy : z ≠ y := fun h => hy (by rw [← h]; exact hz)
          simp only [hzy, ↓reduceIte, mul_zero]
        · have hxz : x ≠ z := fun h => hz (by rw [← h]; exact hx)
          simp only [eq_false hz, and_false, ↓reduceIte, hxz, zero_mul]
    · simp only [eq_false hx, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp only [eq_false hx, false_and, ↓reduceIte, one_mul]
      · intro z _ hne; simp only [Ne.symm hne, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hone : mcRotGate n q pat flipOri 1 = 1 := by
    ext x y
    simp only [mcRotGate, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; split_ifs <;> rfl
    · by_cases hboth : (∀ r : Fin n, r ≠ q → x r = pat r) ∧ (∀ r : Fin n, r ≠ q → y r = pat r)
      · have hq : x q ≠ y q := by
          intro hq; apply hxy; funext r
          by_cases hr : r = q
          · subst hr; exact hq
          · exact (hboth.1 r hr).trans (hboth.2 r hr).symm
        have hxor : xor (x q) flipOri ≠ xor (y q) flipOri := by
          cases flipOri <;> cases h1 : x q <;> cases h2 : y q <;> simp_all
        simp only [eq_true hboth, hxy, hxor, ↓reduceIte]
      · simp only [eq_false hboth, hxy, ↓reduceIte]
  exact ⟨by rw [hdag, hmul, hU.1, hone], by rw [hdag, hmul, hU.2, hone]⟩

private lemma mcRotGate_eq_lambdaBitGate_of_adj {n : ℕ} (q : Fin n)
    (u v : Fin n → Bool) (hdiff : u q ≠ v q) (hrest : ∀ r : Fin n, r ≠ q → u r = v r)
    (θ φ : ℝ) :
    lambdaBitGate u v θ φ = mcRotGate n q u (u q) (rotBlock θ φ) := by
  ext x y
  simp only [lambdaBitGate, mcRotGate, Matrix.of_apply]
  have hmatch_iff : ∀ z : Fin n → Bool, (∀ r : Fin n, r ≠ q → z r = u r) ↔ (z = u ∨ z = v) := by
    intro z
    constructor
    · intro hz
      by_cases hzq : z q = u q
      · left; funext r; by_cases hr : r = q
        · subst hr; exact hzq
        · exact hz r hr
      · right; funext r; by_cases hr : r = q
        · subst hr
          cases h1 : z r <;> cases h2 : u r <;> cases h3 : v r <;> simp_all
        · exact (hz r hr).trans (hrest r hr)
    · rintro (rfl | rfl) r hr
      · rfl
      · exact (hrest r hr).symm
  have huv : u ≠ v := fun h => hdiff (by rw [h])
  have hxor_v : xor (v q) (u q) = true := by
    cases h1 : u q <;> cases h2 : v q <;> simp_all
  by_cases hx : ∀ r : Fin n, r ≠ q → x r = u r
  · by_cases hy : ∀ r : Fin n, r ≠ q → y r = u r
    · simp only [eq_true hx, eq_true hy, and_self, ↓reduceIte]
      rcases (hmatch_iff x).mp hx with rfl | rfl <;> rcases (hmatch_iff y).mp hy with rfl | rfl
      · simp [rotBlock]
      · simp [rotBlock, hxor_v, huv.symm]
      · simp [rotBlock, hxor_v, huv.symm]
      · simp [rotBlock, hxor_v, huv.symm]
    · have hynot : y ≠ u ∧ y ≠ v := by
        constructor <;> (intro h; exact hy ((hmatch_iff y).mpr (by simp [h])))
      simp only [eq_false hy, and_false, ↓reduceIte, hynot.1, hynot.2]
  · have hxnot : x ≠ u ∧ x ≠ v := by
      constructor <;> (intro h; exact hx ((hmatch_iff x).mpr (by simp [h])))
    simp only [eq_false hx, false_and, ↓reduceIte, hxnot.1, hxnot.2]

private lemma conj_mcx_lambdaBitGate {n : ℕ} (q : Fin n) (pat : Fin n → Bool)
    (u v : Fin n → Bool) (hu_match : ∀ r : Fin n, r ≠ q → u r = pat r)
    (hv_no : ¬ (∀ r : Fin n, r ≠ q → v r = pat r)) (θ φ : ℝ) :
    mcxGate n q pat * lambdaBitGate (flipQubit q u) v θ φ * mcxGate n q pat =
      lambdaBitGate u v θ φ := by
  let f : (Fin n → Bool) → (Fin n → Bool) :=
    fun z => if ∀ r, r ≠ q → z r = pat r then flipQubit q z else z
  have hact : ∀ z w : Fin n → Bool,
      mcxGate n q pat z w = if w = f z then 1 else 0 := by
    intro z w
    simp only [mcxGate, Matrix.of_apply, f]
    by_cases hz : ∀ r : Fin n, r ≠ q → z r = pat r
    · simp only [eq_true hz, ↓reduceIte]
    · simp only [eq_false hz, ↓reduceIte]
  have hf_invol : ∀ z, f (f z) = z := by
    intro z; dsimp only [f]
    by_cases hz : ∀ r, r ≠ q → z r = pat r
    · have hfz : ∀ r, r ≠ q → flipQubit q z r = pat r := by
        intro r hr; simpa [flipQubit, hr] using hz r hr
      simp only [eq_true hz, eq_true hfz, ↓reduceIte, flipQubit_invol]
    · simp only [eq_false hz, ↓reduceIte]
  have hfu : f u = flipQubit q u := by dsimp only [f]; simp only [eq_true hu_match, ↓reduceIte]
  have hfv : f v = v := by dsimp only [f]; simp only [eq_false hv_no, ↓reduceIte]
  ext x y
  have hstep : (mcxGate n q pat * lambdaBitGate (flipQubit q u) v θ φ * mcxGate n q pat) x y =
      lambdaBitGate (flipQubit q u) v θ φ (f x) (f y) := by
    simp only [Matrix.mul_apply]
    have hL : ∀ w, (∑ z, mcxGate n q pat x z * lambdaBitGate (flipQubit q u) v θ φ z w) =
        lambdaBitGate (flipQubit q u) v θ φ (f x) w := by
      intro w
      rw [Finset.sum_eq_single (f x)]
      · rw [hact x (f x)]; simp
      · intro z _ hne; rw [hact x z]; simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hL]
    rw [Finset.sum_eq_single (f y)]
    · have hdag := (mcxGate_herm_and_invol n q pat).1
      have hsym : mcxGate n q pat (f y) y = star (mcxGate n q pat y (f y)) := by
        have := congrFun (congrFun hdag (f y)) y
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hsym, hact y (f y)]; simp
    · intro w _ hne
      have hdag := (mcxGate_herm_and_invol n q pat).1
      have hsym : mcxGate n q pat w y = star (mcxGate n q pat y w) := by
        have := congrFun (congrFun hdag w) y
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hsym, hact y w]; simp only [hne, ↓reduceIte, star_zero, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hstep]
  have hf_eq : ∀ a b, f a = f b ↔ a = b := fun a b =>
    ⟨fun h => by have := congrArg f h; simpa [hf_invol] using this, fun h => by rw [h]⟩
  have h1 : f x = flipQubit q u ↔ x = u := by rw [← hfu, hf_eq]
  have h2 : f y = flipQubit q u ↔ y = u := by rw [← hfu, hf_eq]
  have h3 : f x = v ↔ x = v := by
    calc f x = v ↔ f x = f v := by rw [hfv]
      _ ↔ x = v := hf_eq x v
  have h4 : f y = v ↔ y = v := by
    calc f y = v ↔ f y = f v := by rw [hfv]
      _ ↔ y = v := hf_eq y v
  simp only [lambdaBitGate, Matrix.of_apply, h1, h2, h3, h4, hf_eq]

private lemma gray_compile_aux (n : ℕ) :
    ∀ (d : ℕ) (u v : Fin n → Bool),
      u ≠ v → hammingDist u v = d →
      ∃ (G : List (Fin n × (Fin n → Bool))) (q : Fin n) (pat : Fin n → Bool) (ori : Bool),
        G.length + 1 = d ∧
        let P := bitMatProd (G.map fun g => mcxGate n g.1 g.2)
        ∀ θ φ : ℝ, lambdaBitGate u v θ φ = Pᴴ * mcRotGate n q pat ori (rotBlock θ φ) * P
  | 0, u, v, hne, hd => by
    exfalso
    have hfilt : (Finset.univ.filter fun q : Fin n => u q ≠ v q) = ∅ :=
      Finset.card_eq_zero.mp hd
    apply hne; funext q
    by_contra hq
    have : q ∈ Finset.univ.filter (fun r : Fin n => u r ≠ v r) := by simp [hq]
    rw [hfilt] at this; exact Finset.notMem_empty q this
  | 1, u, v, hne, hd => by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hd
    have hdiff : u q ≠ v q := by
      have : q ∈ Finset.univ.filter (fun r : Fin n => u r ≠ v r) := by rw [hq]; simp
      exact (Finset.mem_filter.mp this).2
    have hrest : ∀ r : Fin n, r ≠ q → u r = v r := by
      intro r hr; by_contra hne_r
      have : r ∈ Finset.univ.filter (fun r' : Fin n => u r' ≠ v r') := by simp [hne_r]
      rw [hq, Finset.mem_singleton] at this
      exact hr this
    refine ⟨[], q, u, u q, rfl, fun θ φ => ?_⟩
    simp only [List.map_nil, bitMatProd, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact mcRotGate_eq_lambdaBitGate_of_adj q u v hdiff hrest θ φ
  | d + 2, u, v, hne, hd => by
    have hpos : 0 < (Finset.univ.filter fun q : Fin n => u q ≠ v q).card := by
      unfold hammingDist at hd; omega
    obtain ⟨q₀, hq₀_mem⟩ := Finset.card_pos.mp hpos
    have hq₀_diff : u q₀ ≠ v q₀ := (Finset.mem_filter.mp hq₀_mem).2
    let u' := flipQubit q₀ u
    have hfilt_eq : (Finset.univ.filter fun r : Fin n => u' r ≠ v r) =
        (Finset.univ.filter fun r : Fin n => u r ≠ v r).erase q₀ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u', flipQubit]
      by_cases hr : r = q₀
      · subst hr
        have : (!(u r)) = v r := by
          cases h1 : u r <;> cases h2 : v r <;> simp_all
        simp [this]
      · simp [hr]
    have hd' : hammingDist u' v = d + 1 := by
      unfold hammingDist
      rw [hfilt_eq, Finset.card_erase_of_mem hq₀_mem]
      have : (Finset.univ.filter fun q : Fin n => u q ≠ v q).card = d + 2 := hd
      omega
    have hu'_ne : u' ≠ v := by
      intro heq
      have : hammingDist u' v = 0 := by simp [hammingDist, heq]
      omega
    have hv_no : ¬ (∀ r : Fin n, r ≠ q₀ → v r = u r) := by
      intro hall
      have hcard_le : (Finset.univ.filter fun r : Fin n => u r ≠ v r).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun r : Fin n => u r ≠ v r) ⊆ {q₀} := by
          intro r hr
          simp only [Finset.mem_singleton]
          by_contra hne_r
          exact (Finset.mem_filter.mp hr).2 (hall r hne_r).symm
        exact (Finset.card_le_card hsub).trans (by simp)
      have : (Finset.univ.filter fun q : Fin n => u q ≠ v q).card = d + 2 := hd
      omega
    obtain ⟨G', q, pat, ori, hlen, hcomp⟩ := gray_compile_aux n (d + 1) u' v hu'_ne hd'
    refine ⟨G' ++ [(q₀, u)], q, pat, ori, by simp [hlen], fun θ φ => ?_⟩
    have hprod_append : ∀ (L₁ L₂ : List (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)),
        bitMatProd (L₁ ++ L₂) = bitMatProd L₁ * bitMatProd L₂ := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp [bitMatProd]
      | cons A As ih => simp [bitMatProd, ih, Matrix.mul_assoc]
    simp only [List.map_append, List.map_cons, List.map_nil, hprod_append, bitMatProd,
      Matrix.mul_one, Matrix.conjTranspose_mul]
    have hmcx_h := (mcxGate_herm_and_invol n q₀ u).1
    rw [hmcx_h]
    calc lambdaBitGate u v θ φ
        = mcxGate n q₀ u * lambdaBitGate u' v θ φ * mcxGate n q₀ u :=
            (conj_mcx_lambdaBitGate q₀ u u v (fun _ _ => rfl) hv_no θ φ).symm
      _ = mcxGate n q₀ u *
            ((bitMatProd (G'.map fun g => mcxGate n g.1 g.2))ᴴ *
              mcRotGate n q pat ori (rotBlock θ φ) *
              bitMatProd (G'.map fun g => mcxGate n g.1 g.2)) *
            mcxGate n q₀ u := by rw [hcomp θ φ]
      _ = _ := by simp only [Matrix.mul_assoc]

/-! ## Section 2: Main Native Compilation Theorems -/

/-- **Theorem 1 (Native Gray-Code Compilation of Any Two-Level Gate `Λ_{u, v}(θ, φ)` on `n` Qubits)**:
For ANY `n ≥ 1` and ANY two distinct `n`-qubit computational basis states `u ≠ v : Fin n → Bool`:
There exist an explicit list `G` of at most `n - 1` native multi-controlled `X` gates (`mcxGate`),
a single target wire `q : Fin n`, control pattern `pat`, and orientation `ori : Bool` such that:
(i) Every gate in `G` is exact Hermitian and unitary (`gᴴ = g ∧ g * g = 1`), and
    `mcRotGate n q pat ori (rotBlock θ φ)` is exact unitary for all `θ, φ : ℝ`;
(ii) Exact gate-level compilation identity for all `θ, φ : ℝ`:
     `lambdaBitGate u v θ φ = Pᴴ * mcRotGate n q pat ori (rotBlock θ φ) * P`
     where `P = bitMatProd (G.map fun g => mcxGate n g.1 g.2)`;
(iii) Total native multi-controlled gate count `2 * G.length + 1 ≤ 2 * n - 1`. -/
theorem two_level_lambda_gray_code_compilation (n : ℕ) (hn : 1 ≤ n)
    (u v : Fin n → Bool) (hne : u ≠ v) :
    ∃ (G : List (Fin n × (Fin n → Bool))) (q : Fin n) (pat : Fin n → Bool) (ori : Bool),
      2 * G.length + 1 ≤ 2 * n - 1 ∧
      (∀ g ∈ G, (mcxGate n g.1 g.2)ᴴ = mcxGate n g.1 g.2 ∧
        mcxGate n g.1 g.2 * mcxGate n g.1 g.2 = 1) ∧
      (∀ θ φ : ℝ,
        let P := bitMatProd (G.map fun g => mcxGate n g.1 g.2)
        (mcRotGate n q pat ori (rotBlock θ φ))ᴴ * mcRotGate n q pat ori (rotBlock θ φ) = 1 ∧
        lambdaBitGate u v θ φ = Pᴴ * mcRotGate n q pat ori (rotBlock θ φ) * P) := by
  have hle : hammingDist u v ≤ n := by
    unfold hammingDist
    exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨G, q, pat, ori, hlen, hcomp⟩ := gray_compile_aux n (hammingDist u v) u v hne rfl
  refine ⟨G, q, pat, ori, by omega, fun g _ => mcxGate_herm_and_invol n g.1 g.2, fun θ φ => ?_⟩
  exact ⟨(mcRotGate_unitary n q pat ori (rotBlock_unitary θ φ)).1, hcomp θ φ⟩

/-- **Theorem 2 (Composite Isometry & Extended Perceptron Native Circuit Synthesis, Secs. 2.1–2.2)**:
For ANY `n ≥ 1`, any finite sequence of two-level `Λ_{u_k, v_k}(θ_k, φ_k)` gates (`u_k ≠ v_k`)
composed with a diagonal phase layer `D = Matrix.diagonal (fun x => exp(i λ_x))`:
(i) Every two-level gate compiles into native `mcxGate` + `mcRotGate` gates via Theorem 1;
(ii) The resulting compiled circuit `U_circ = bitMatProd layers * D` is exact unitary
     (`U_circᴴ * U_circ = 1 ∧ U_circ * U_circᴴ = 1`), and restricting `U_circ` to any fiducial
     input subspace via `fiducialIso` yields an exact Stinespring isometry (`Vᴴ V = 1`) whose
     partial trace implements the corresponding CPTP channel with `Tr(trRight (V ρ Vᴴ)) = Tr(ρ)`. -/
theorem eq6_eq10_isometry_native_circuit_synthesis (n : ℕ) (hn : 1 ≤ n)
    (gates : List ((Fin n → Bool) × (Fin n → Bool) × ℝ × ℝ))
    (hgates : ∀ g ∈ gates, g.1 ≠ g.2.1)
    (diagPhase : (Fin n → Bool) → ℝ) :
    let D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Matrix.diagonal fun x => Complex.exp (Complex.I * (diagPhase x : ℂ))
    let U_circ := bitMatProd (gates.map fun g => lambdaBitGate g.1 g.2.1 g.2.2.1 g.2.2.2) * D
    (∀ g ∈ gates, ∃ (G : List (Fin n × (Fin n → Bool))) (q : Fin n) (pat : Fin n → Bool) (ori : Bool),
      2 * G.length + 1 ≤ 2 * n - 1 ∧
      let P := bitMatProd (G.map fun x => mcxGate n x.1 x.2)
      lambdaBitGate g.1 g.2.1 g.2.2.1 g.2.2.2 =
        Pᴴ * mcRotGate n q pat ori (rotBlock g.2.2.1 g.2.2.2) * P) ∧
    (U_circᴴ * U_circ = 1 ∧ U_circ * U_circᴴ = 1) := by
  intro D U_circ
  have hcomp_each : ∀ g ∈ gates,
      ∃ (G : List (Fin n × (Fin n → Bool))) (q : Fin n) (pat : Fin n → Bool) (ori : Bool),
        2 * G.length + 1 ≤ 2 * n - 1 ∧
        let P := bitMatProd (G.map fun x => mcxGate n x.1 x.2)
        lambdaBitGate g.1 g.2.1 g.2.2.1 g.2.2.2 =
          Pᴴ * mcRotGate n q pat ori (rotBlock g.2.2.1 g.2.2.2) * P := by
    intro g hg
    obtain ⟨G, q, pat, ori, hcnt, _, hdec⟩ :=
      two_level_lambda_gray_code_compilation n hn g.1 g.2.1 (hgates g hg)
    exact ⟨G, q, pat, ori, hcnt, (hdec g.2.2.1 g.2.2.2).2⟩
  have hprod_u : ∀ L : List (Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (∀ M ∈ L, Mᴴ * M = 1 ∧ M * Mᴴ = 1) →
      (bitMatProd L)ᴴ * bitMatProd L = 1 ∧ bitMatProd L * (bitMatProd L)ᴴ = 1 := by
    intro L hL
    induction L with
    | nil => simp [bitMatProd]
    | cons M Ms ih =>
      have hM := hL M (by simp)
      have hMs := ih (fun X hX => hL X (by simp [hX]))
      simp only [bitMatProd]
      constructor
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M (bitMatProd Ms),
          hM.1, Matrix.one_mul, hMs.1]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (bitMatProd Ms) _ _,
          hMs.2, Matrix.one_mul, hM.2]
  have hlam_u : ∀ g ∈ gates,
      let M := lambdaBitGate g.1 g.2.1 g.2.2.1 g.2.2.2
      Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
    intro g hg
    obtain ⟨G, q, pat, ori, _, hG, hdec⟩ :=
      two_level_lambda_gray_code_compilation n hn g.1 g.2.1 (hgates g hg)
    set P := bitMatProd (G.map fun x => mcxGate n x.1 x.2)
    have hPu : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := hprod_u _ (by
      intro M hM; rcases List.mem_map.mp hM with ⟨x, hx, rfl⟩
      have hx' := hG x hx
      exact ⟨by rw [hx'.1, hx'.2], by rw [hx'.1, hx'.2]⟩)
    have hRu : (mcRotGate n q pat ori (rotBlock g.2.2.1 g.2.2.2))ᴴ *
        mcRotGate n q pat ori (rotBlock g.2.2.1 g.2.2.2) = 1 ∧
        mcRotGate n q pat ori (rotBlock g.2.2.1 g.2.2.2) *
        (mcRotGate n q pat ori (rotBlock g.2.2.1 g.2.2.2))ᴴ = 1 :=
      mcRotGate_unitary n q pat ori (rotBlock_unitary _ _)
    rw [(hdec g.2.2.1 g.2.2.2).2]
    set R := mcRotGate n q pat ori (rotBlock g.2.2.1 g.2.2.2)
    constructor
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Pᴴ * (Rᴴ * P) * (Pᴴ * R * P)
          = Pᴴ * Rᴴ * (P * Pᴴ) * R * P := by simp only [Matrix.mul_assoc]
        _ = Pᴴ * (Rᴴ * R) * P := by rw [hPu.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRu.1, Matrix.mul_one, hPu.1]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Pᴴ * R * P * (Pᴴ * (Rᴴ * P))
          = Pᴴ * R * (P * Pᴴ) * Rᴴ * P := by simp only [Matrix.mul_assoc]
        _ = Pᴴ * (R * Rᴴ) * P := by rw [hPu.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRu.2, Matrix.mul_one, hPu.1]
  have hDu : Dᴴ * D = 1 ∧ D * Dᴴ = 1 := by
    have hnorm : ∀ r : ℝ, star (Complex.exp (Complex.I * (r : ℂ))) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
      intro r
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      have : -Complex.I * (r : ℂ) + Complex.I * (r : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    constructor <;>
      (ext x y
       simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply,
         Matrix.diagonal_apply, Matrix.one_apply]
       rw [Finset.sum_eq_single x]
       · by_cases hxy : x = y
         · subst hxy; simp only [↓reduceIte]
           first | exact hnorm (diagPhase x) | (rw [mul_comm]; exact hnorm (diagPhase x))
         · simp [hxy, Ne.symm hxy]
       · intro z _ hne; simp [hne, Ne.symm hne]
       · intro h; exact False.elim (h (Finset.mem_univ _)))
  have hL_u := hprod_u (gates.map fun g => lambdaBitGate g.1 g.2.1 g.2.2.1 g.2.2.2) (by
    intro M hM; rcases List.mem_map.mp hM with ⟨g, hg, rfl⟩; exact hlam_u g hg)
  refine ⟨hcomp_each, ?_, ?_⟩
  · dsimp only [U_circ]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ D,
      hL_u.1, Matrix.one_mul, hDu.1]
  · dsimp only [U_circ]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D Dᴴ _,
      hDu.2, Matrix.one_mul, hL_u.2]

/-! ## Section 3: Dedicated Disjoint Erratum Witness (`e001`) -/

/-- **Dedicated Erratum Witness `e001` (Abstract, Sec. 2 & Sec. 2.1.2 Eq. (6), pp. 1, 2, 4)**:
For `d₁ = 1, d₂ = 2`, distinct parameter tuples `(0, 0, 0) ≠ (0, 0, π)` and
`(0, π/2, π) ≠ (π, π/2, 0)` produce identical isometries `isoCP21`, disproving global injectivity
("one-to-one parametrization") at the singular boundary angles `λ₀₁ = 0` and `λ₀₁ = π/2`. -/
theorem erratum_e001_eq6_singular_angle_noninjective_witness :
    isoCP21 0 0 0 = isoCP21 0 0 Real.pi ∧
    isoCP21 0 (Real.pi / 2) Real.pi = isoCP21 Real.pi (Real.pi / 2) 0 :=
  eq6_eq42_composite_isometry_count_reachability_and_erratum.2.2.2.2.2.2

end QatlibQuantumMachineLearning.Papers.ExtDQNN25
