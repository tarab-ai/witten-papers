/-
Context (true and complete): pure mathematics (an elliptic fibration over a toric surface, its
discriminant and its singular fibres, in Lean 4). Nothing here concerns cryptography, code-breaking
or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, Proposition 3 (`geo`) and its proof.
  * `table`            the orders of the coefficients along the curves `D₀, …, D₉`
  * `no_four_six`      no point of multiplicity `(4, 6)` on `D₁ ∪ … ∪ D₈`
  * `gauge_algebras`   the gauge algebras on `D₁, …, D₈`
  * `IsAlg.unique`     the rules for the gauge algebra do not contradict each other

The surface is covered by the charts at the crossings `D_i ∩ D_{i+1}`, `i = 0, …, 8`; in each chart
the coefficients of the equation are the explicit polynomials `f i`, `g lam i` in two variables.
The gauge algebra is defined by the rules of Tate's algorithm (`IsAlg`), for the types of fibres
which occur in this example. The rules are quoted, not proved. That the algebras belong to a theory
in six dimensions is not claimed. Nothing else is assumed.
-/
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace Chain

/-- `n_i = - D_i²` for `D₁, …, D₈`. -/
def selfInt : ℕ → ℤ := fun i => [0, 2, 3, 1, 3, 2, 2, 1, 12].getD i 0

/-- The rays `(α_i, β_i)`: `D₀ = {s = 0}`, `D₁ = {t = 0}`, `ρ_{i+1} = n_i ρ_i - ρ_{i-1}`. -/
def ray : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | i + 2 => selfInt (i + 1) • ray (i + 1) - ray i

/-- The order of `s^a t^k` along `D_i`, as a section of `-w K_S`. -/
def ord (w : ℤ) (i a k : ℕ) : ℤ := (ray i).1 * a + (ray i).2 * k + w * (1 - (ray i).1 - (ray i).2)

/-- The table of the paper, four rows. -/
theorem table : (List.range 10).map (ord 4 · 0 1) = [0, 1, 2, 1, 3, 4, 5, 6, 5, 14] ∧
    (List.range 10).map (ord 6 · 1 2) = [1, 2, 3, 1, 4, 5, 6, 7, 7, 17] ∧
    (List.range 10).map (ord 6 · 3 3) = [3, 3, 3, 0, 3, 3, 3, 3, 6, 9] ∧
    (List.range 10).map (ord 6 · 6 5) = [6, 5, 4, 1, 3, 2, 1, 0, 5, 0] := by
  decide

/-- The coefficients `f = t`, `g = s t² + λ s³ t³ + s⁶ t⁵` in the chart at `D_i ∩ D_{i+1}` with the
coordinates `x = X 0` (`D_i = {x = 0}`) and `y = X 1` (`D_{i+1} = {y = 0}`). -/
noncomputable def f (i : ℕ) : MvPolynomial (Fin 2) ℂ :=
  .X 0 ^ (ord 4 i 0 1).toNat * .X 1 ^ (ord 4 (i + 1) 0 1).toNat
noncomputable def g (lam : ℂ) (i : ℕ) : MvPolynomial (Fin 2) ℂ :=
  .X 0 ^ (ord 6 i 1 2).toNat * .X 1 ^ (ord 6 (i + 1) 1 2).toNat
    + .C lam * .X 0 ^ (ord 6 i 3 3).toNat * .X 1 ^ (ord 6 (i + 1) 3 3).toNat
    + .X 0 ^ (ord 6 i 6 5).toNat * .X 1 ^ (ord 6 (i + 1) 6 5).toNat
noncomputable def disc (lam : ℂ) (i : ℕ) : MvPolynomial (Fin 2) ℂ := 4 * f i ^ 3 + 27 * g lam i ^ 2

/-- The multiplicity of `p` at the point `P` is at least `k`. -/
def MultGE (p : MvPolynomial (Fin 2) ℂ) (P : Fin 2 → ℂ) (k : ℕ) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, m.degree < k →
    (MvPolynomial.aeval (fun j => (.X j + .C (P j) : MvPolynomial (Fin 2) ℂ)) p).coeff m = 0

/-! ### The coefficients in the charts -/

theorem f_eq {i a b : ℕ} (ha : (ord 4 i 0 1).toNat = a) (hb : (ord 4 (i + 1) 0 1).toNat = b) :
    f i = .X 0 ^ a * .X 1 ^ b := by
  subst ha hb; rfl

theorem g_eq (lam : ℂ) {i a b c d e k : ℕ} (ha : (ord 6 i 1 2).toNat = a)
    (hb : (ord 6 (i + 1) 1 2).toNat = b) (hc : (ord 6 i 3 3).toNat = c)
    (hd : (ord 6 (i + 1) 3 3).toNat = d) (he : (ord 6 i 6 5).toNat = e)
    (hk : (ord 6 (i + 1) 6 5).toNat = k) :
    g lam i = .X 0 ^ a * .X 1 ^ b + .C lam * .X 0 ^ c * .X 1 ^ d + .X 0 ^ e * .X 1 ^ k := by
  subst ha hb hc hd he hk; rfl

/-! ### Multiplicities -/

/-- The coefficients of a monomial after a translation. -/
private theorem coeff_shift (P : Fin 2 → ℂ) (a b k l : ℕ) :
    (MvPolynomial.aeval (fun j => (.X j + .C (P j) : MvPolynomial (Fin 2) ℂ))
      (.X 0 ^ a * .X 1 ^ b : MvPolynomial (Fin 2) ℂ)).coeff (.single 0 k + .single 1 l) =
        a.choose k * P 0 ^ (a - k) * (b.choose l * P 1 ^ (b - l)) := by
  classical
  have h1 (j : Fin 2) (n : ℕ) : (.X j + .C (P j) : MvPolynomial (Fin 2) ℂ) ^ n =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.monomial (.single j i)
        (n.choose i * P j ^ (n - i)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one ((n.choose i : ℂ) * _), ← MvPolynomial.C_mul_monomial,
      ← MvPolynomial.X_pow_eq_monomial]
    simp only [map_mul, map_natCast, map_pow]
    ring
  have h2 (i i' : ℕ) : (.single 0 k + .single 1 l : Fin 2 →₀ ℕ) = .single 0 i + .single 1 i' ↔
      k = i ∧ l = i' := by
    constructor
    · intro h
      have h3 := DFunLike.congr_fun h 0
      have h4 := DFunLike.congr_fun h 1
      simpa using And.intro h3 h4
    · rintro ⟨rfl, rfl⟩; rfl
  rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h1, h1,
    Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, h2]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · intro hl
    rw [Nat.choose_eq_zero_of_lt (show b < l by simpa using hl)]
    simp
  · intro i _ hi
    simp [hi.symm]
  · intro hk
    rw [Nat.choose_eq_zero_of_lt (show a < k by simpa using hk)]
    simp

/-- The value which `coeff_shift` gives. -/
private noncomputable def term (P : Fin 2 → ℂ) (a b k l : ℕ) : ℂ :=
  a.choose k * P 0 ^ (a - k) * (b.choose l * P 1 ^ (b - l))

private theorem degree_lt {k l n : ℕ} (h : k + l < n) :
    (.single 0 k + .single 1 l : Fin 2 →₀ ℕ).degree < n := by
  rwa [map_add, Finsupp.degree_single, Finsupp.degree_single]

private theorem f_mult {P : Fin 2 → ℂ} {i n : ℕ} (hf : MultGE (f i) P n) {a b : ℕ}
    (ha : (ord 4 i 0 1).toNat = a) (hb : (ord 4 (i + 1) 0 1).toNat = b) (k l : ℕ)
    (hkl : k + l < n) : term P a b k l = 0 := by
  have h := hf _ (degree_lt hkl)
  rwa [f_eq ha hb, coeff_shift] at h

private theorem g_mult {lam : ℂ} {P : Fin 2 → ℂ} {i n : ℕ} (hg : MultGE (g lam i) P n)
    {a b c d e e' : ℕ} (ha : (ord 6 i 1 2).toNat = a)
    (hb : (ord 6 (i + 1) 1 2).toNat = b) (hc : (ord 6 i 3 3).toNat = c)
    (hd : (ord 6 (i + 1) 3 3).toNat = d) (he : (ord 6 i 6 5).toNat = e)
    (hk : (ord 6 (i + 1) 6 5).toNat = e') (k l : ℕ) (hkl : k + l < n) :
    term P a b k l + lam * term P c d k l + term P e e' k l = 0 := by
  have h := hg _ (degree_lt hkl)
  rwa [g_eq lam ha hb hc hd he hk, map_add (MvPolynomial.aeval _),
    map_add (MvPolynomial.aeval _), mul_assoc, map_mul (MvPolynomial.aeval _)
    (MvPolynomial.C lam), MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply,
    MvPolynomial.coeff_C_mul, coeff_shift,
    coeff_shift, coeff_shift] at h

/-- No point of multiplicity `(4, 6)` on `D₁ ∪ … ∪ D₈`. -/
theorem no_four_six (lam : ℂ) {i : ℕ} (hi : i ≤ 8) (P : Fin 2 → ℂ)
    (hP : (P 0 = 0 ∧ 1 ≤ i) ∨ (P 1 = 0 ∧ i + 1 ≤ 8)) :
    ¬ (MultGE (f i) P 4 ∧ MultGE (g lam i) P 6) := by
  rintro ⟨hf, hg⟩
  interval_cases i
  · simpa [term] using f_mult hf (a := 0) (b := 1) (by decide) (by decide) 0 1 (by norm_num)
  · simpa [term] using f_mult hf (a := 1) (b := 2) (by decide) (by decide) 1 2 (by norm_num)
  · simpa [term] using f_mult hf (a := 2) (b := 1) (by decide) (by decide) 2 1 (by norm_num)
  · have h := g_mult hg (a := 1) (b := 4) (c := 0) (d := 3) (e := 1) (e' := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) 1 4 (by norm_num)
    simp [term] at h
  · have h := g_mult hg (a := 4) (b := 5) (c := 3) (d := 3) (e := 3) (e' := 2) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3 := h 3 2 (by norm_num)
    rcases hP with ⟨h0, -⟩ | ⟨h0, -⟩
    · have h1 := h 3 1 (by norm_num)
      simp [term, h0] at h1 h3
      have h4 : P 1 = 0 := by linear_combination h1 - P 1 * h3
      simp [h4] at h3
    · simp [term, h0] at h3
  · have h := g_mult hg (a := 5) (b := 6) (c := 3) (d := 3) (e := 2) (e' := 1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) 2 1 (by norm_num)
    rcases hP with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp [term, h0] at h
  · have h := g_mult hg (a := 6) (b := 7) (c := 3) (d := 3) (e := 1) (e' := 0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) 1 0 (by norm_num)
    rcases hP with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp [term, h0] at h
  · have h := g_mult hg (a := 7) (b := 7) (c := 3) (d := 6) (e := 0) (e' := 5) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) 0 5 (by norm_num)
    rcases hP with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp [term, h0] at h
  · have h := g_mult hg (a := 7) (b := 17) (c := 6) (d := 9) (e := 5) (e' := 0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) 5 0 (by norm_num)
    rcases hP with ⟨h0, -⟩ | ⟨h0, h1⟩
    · simp [term, h0] at h
    · omega

open Polynomial in
/-- A section in the chart at `D_{i-1} ∩ D_i` as a polynomial in `y` (`D_i = {y = 0}`) with
coefficients in `ℂ[x]`; `x` is the coordinate `u` of the paper on `D_i`. -/
noncomputable def along (p : MvPolynomial (Fin 2) ℂ) : ℂ[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] p

/-- The gauge algebras which occur, with the rules of Tate's algorithm: from the orders
`(o_f, o_g, o_Δ)` along a curve and the leading coefficients `φ = f / y²`, `γ = g / y^k` at `y = 0`,
in `ℂ(u)`. -/
inductive Alg | none | su2 | su3 | g2 | so7 | so8 | e8
  deriving DecidableEq

open Polynomial in
/-- The rules, for a Weierstrass equation given by `F, G ∈ ℂ[u][y]`. -/
inductive IsAlg (F G : ℂ[X][X]) : Alg → Prop
  | I0 : (4 * F ^ 3 + 27 * G ^ 2).coeff 0 ≠ 0 → IsAlg F G .none
  | II : X ∣ F → X ∣ G → G.coeff 1 ≠ 0 → IsAlg F G .none
  | III : X ∣ F → F.coeff 1 ≠ 0 → X ^ 2 ∣ G → IsAlg F G .su2
  | IV (hF : X ^ 2 ∣ F) (hG : X ^ 2 ∣ G) (h : G.coeff 2 ≠ 0) :
      ¬ IsSquare (algebraMap ℂ[X] (RatFunc ℂ) (G.coeff 2)) → IsAlg F G .su2
  | IVs (hF : X ^ 2 ∣ F) (hG : X ^ 2 ∣ G) (h : G.coeff 2 ≠ 0) :
      IsSquare (algebraMap ℂ[X] (RatFunc ℂ) (G.coeff 2)) → IsAlg F G .su3
  | I0star_irr (hF : X ^ 2 ∣ F) (hG : X ^ 3 ∣ G) (h : 4 * F.coeff 2 ^ 3 + 27 * G.coeff 3 ^ 2 ≠ 0) :
      Irreducible (X ^ 3 + C (algebraMap ℂ[X] (RatFunc ℂ) (F.coeff 2)) * X
        + C (algebraMap ℂ[X] (RatFunc ℂ) (G.coeff 3))) → IsAlg F G .g2
  | I0star_one (hF : X ^ 2 ∣ F) (hG : X ^ 3 ∣ G) (h : 4 * F.coeff 2 ^ 3 + 27 * G.coeff 3 ^ 2 ≠ 0) :
      (X ^ 3 + C (algebraMap ℂ[X] (RatFunc ℂ) (F.coeff 2)) * X
        + C (algebraMap ℂ[X] (RatFunc ℂ) (G.coeff 3))).roots.card = 1 → IsAlg F G .so7
  | I0star_three (hF : X ^ 2 ∣ F) (hG : X ^ 3 ∣ G)
      (h : 4 * F.coeff 2 ^ 3 + 27 * G.coeff 3 ^ 2 ≠ 0) :
      (X ^ 3 + C (algebraMap ℂ[X] (RatFunc ℂ) (F.coeff 2)) * X
        + C (algebraMap ℂ[X] (RatFunc ℂ) (G.coeff 3))).roots.card = 3 → IsAlg F G .so8
  | IIstar : X ^ 4 ∣ F → X ^ 5 ∣ G → G.coeff 5 ≠ 0 → IsAlg F G .e8

/-! ### Squares and cubic polynomials over `ℂ(u)` -/

section Cubic

open Polynomial

/-- A root of a monic polynomial over `ℂ[u]` in `ℂ(u)` is a polynomial in `u`. -/
private theorem exists_root {p : ℂ[X][X]} (hp : p.Monic) {r : RatFunc ℂ}
    (hr : aeval r p = 0) : ∃ q : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) q = r ∧ p.eval q = 0 := by
  obtain ⟨q, hq⟩ := isInteger_of_is_root_of_monic hp hr
  refine ⟨q, hq, RatFunc.algebraMap_injective ℂ ?_⟩
  rw [map_zero, ← hr, ← hq, aeval_algebraMap_apply, coe_aeval_eq_eval]

private theorem isSquare_of_isSquare {p : ℂ[X]} (h : IsSquare (algebraMap ℂ[X] (RatFunc ℂ) p)) :
    IsSquare p := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨q, -, hq⟩ := exists_root (p := X ^ 2 - C p) (monic_X_pow_sub_C p two_ne_zero) (r := r)
    (by simp [hr, sq])
  exact ⟨q, by simpa [sq, sub_eq_zero, eq_comm] using hq⟩

/-- The cubic polynomial which decides about a fibre of type `I₀*`. -/
private noncomputable def cubic (φ γ : ℂ[X]) : (RatFunc ℂ)[X] :=
  X ^ 3 + C (algebraMap ℂ[X] (RatFunc ℂ) φ) * X + C (algebraMap ℂ[X] (RatFunc ℂ) γ)

private theorem cubic_eq (φ γ : ℂ[X]) :
    cubic φ γ = X ^ 3 + (C (algebraMap ℂ[X] (RatFunc ℂ) φ) * X +
      C (algebraMap ℂ[X] (RatFunc ℂ) γ)) := add_assoc _ _ _

private theorem degree_linear (φ γ : ℂ[X]) :
    (C (algebraMap ℂ[X] (RatFunc ℂ) φ) * X + C (algebraMap ℂ[X] (RatFunc ℂ) γ)).degree < 3 :=
  degree_linear_le.trans_lt (by norm_num)

private theorem cubic_monic (φ γ : ℂ[X]) : (cubic φ γ).Monic := by
  rw [cubic_eq]; exact monic_X_pow_add (degree_linear φ γ)

private theorem natDegree_cubic (φ γ : ℂ[X]) : (cubic φ γ).natDegree = 3 := by
  rw [cubic_eq]
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_linear φ γ

private theorem exists_cubic_root {φ γ : ℂ[X]} {r : RatFunc ℂ} (h : (cubic φ γ).IsRoot r) :
    ∃ q : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) q = r ∧ q ^ 3 + φ * q + γ = 0 := by
  have hp : (X ^ 3 + (C φ * X + C γ) : ℂ[X][X]).Monic :=
    monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))
  obtain ⟨q, hq, h1⟩ := exists_root hp (r := r) (by
    simpa [cubic, add_assoc] using h)
  exact ⟨q, hq, by simpa [add_assoc] using h1⟩

private theorem irreducible_cubic {φ γ : ℂ[X]} (h : ∀ q : ℂ[X], q ^ 3 + φ * q + γ ≠ 0) :
    Irreducible (cubic φ γ) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr => ?_
  · rw [natDegree_cubic]; decide
  · obtain ⟨q, -, hq⟩ := exists_cubic_root hr
    exact h q hq

private theorem roots_card_of_irreducible {φ γ : ℂ[X]} (h : Irreducible (cubic φ γ)) :
    (cubic φ γ).roots.card = 0 := by
  rw [(cubic_monic φ γ).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [natDegree_cubic]; norm_num) (natDegree_cubic φ γ).le] at h
  rw [h, Multiset.card_zero]

end Cubic

/-! ### The rules -/

open Polynomial in
/-- The algebra is determined by the rules. -/
theorem IsAlg.unique {F G : Polynomial (Polynomial ℂ)} {A A' : Alg} (h : IsAlg F G A)
    (h' : IsAlg F G A') : A = A' := by
  have hc {φ γ : ℂ[X]} (h1 : Irreducible (X ^ 3 + C (algebraMap ℂ[X] (RatFunc ℂ) φ) * X +
      C (algebraMap ℂ[X] (RatFunc ℂ) γ))) : (X ^ 3 + C (algebraMap ℂ[X] (RatFunc ℂ) φ) * X +
        C (algebraMap ℂ[X] (RatFunc ℂ) γ)).roots.card = 0 := roots_card_of_irreducible h1
  have h0 (h1 : F.coeff 0 = 0) (h2 : G.coeff 0 = 0) : (4 * F ^ 3 + 27 * G ^ 2).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero] at h1 h2 ⊢
    simp [h1, h2]
  cases h <;> cases h' <;> try rfl
  all_goals
    exfalso
    simp only [X_pow_dvd_iff, X_dvd_iff] at *
    simp_all

/-! ### The gauge algebras -/

section Along

open Polynomial

/-- The discriminant in the coordinates of `along`; the rules use this expression. -/
theorem along_disc (lam : ℂ) (i : ℕ) :
    along (disc lam i) = 4 * along (f i) ^ 3 + 27 * along (g lam i) ^ 2 := by
  simp [along, disc]

private theorem along_f {i a b : ℕ} (ha : (ord 4 i 0 1).toNat = a)
    (hb : (ord 4 (i + 1) 0 1).toNat = b) : along (f i) = C (X ^ a) * X ^ b := by
  rw [f_eq ha hb, along]
  simp

private theorem along_g (lam : ℂ) {i a b c d e k : ℕ} (ha : (ord 6 i 1 2).toNat = a)
    (hb : (ord 6 (i + 1) 1 2).toNat = b) (hc : (ord 6 i 3 3).toNat = c)
    (hd : (ord 6 (i + 1) 3 3).toNat = d) (he : (ord 6 i 6 5).toNat = e)
    (hk : (ord 6 (i + 1) 6 5).toNat = k) : along (g lam i) =
      C (X ^ a) * X ^ b + C (C lam * X ^ c) * X ^ d + C (X ^ e) * X ^ k := by
  rw [g_eq lam ha hb hc hd he hk, along]
  simp [IsScalarTower.algebraMap_apply ℂ ℂ[X] ℂ[X][X]]

private theorem dvd_term {n m : ℕ} (h : n ≤ m) (a : ℂ[X]) : (X ^ n : ℂ[X][X]) ∣ C a * X ^ m :=
  (pow_dvd_pow X h).mul_left _

private theorem dvd_term' {m : ℕ} (h : 1 ≤ m) (a : ℂ[X]) : (X : ℂ[X][X]) ∣ C a * X ^ m :=
  (dvd_pow_self X (by omega)).mul_left _

private theorem dvd_sum {n b d k : ℕ} (hb : n ≤ b) (hd : n ≤ d) (hk : n ≤ k) (p q r : ℂ[X]) :
    (X ^ n : ℂ[X][X]) ∣ C p * X ^ b + C q * X ^ d + C r * X ^ k :=
  dvd_add (dvd_add (dvd_term hb _) (dvd_term hd _)) (dvd_term hk _)

private theorem dvd_sum' {b d k : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (hk : 1 ≤ k) (p q r : ℂ[X]) :
    (X : ℂ[X][X]) ∣ C p * X ^ b + C q * X ^ d + C r * X ^ k :=
  dvd_add (dvd_add (dvd_term' hb _) (dvd_term' hd _)) (dvd_term' hk _)

/-- `ψ³ + u ψ + u² + λ u³` has a root in `ℂ[u]` only for `λ = 1`. -/
private theorem no_root_two {lam : ℂ} (h : lam ≠ 1) (q : ℂ[X]) :
    q ^ 3 + X * q + (X ^ 2 + C lam * X ^ 3) ≠ 0 := by
  intro h0
  have h1 : q.eval 0 = 0 := by simpa using congrArg (eval 0) h0
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 (show q.IsRoot 0 from h1)
  rw [C_0, sub_zero] at h0
  have h2 : X * r ^ 3 + r + 1 + C lam * X = 0 := by
    have h3 : X ^ 2 * (X * r ^ 3 + r + 1 + C lam * X) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 X_ne_zero)
  have h4 : r.natDegree = 0 := by
    by_contra h5
    have h6 : (X * r ^ 3).natDegree = 3 * r.natDegree + 1 := by
      rw [natDegree_X_mul (pow_ne_zero 3 fun h => h5 (by rw [h, natDegree_zero])), natDegree_pow]
    have h7 : X * r ^ 3 = -(r + 1 + C lam * X) := by linear_combination h2
    have h8 : (r + 1 + C lam * X).natDegree ≤ r.natDegree := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_) ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
    rw [h7, natDegree_neg] at h6
    omega
  obtain ⟨c, rfl⟩ : ∃ c, r = C c := ⟨_, eq_C_of_natDegree_eq_zero h4⟩
  have h5 : c + 1 = 0 := by simpa using congrArg (eval 0) h2
  have h6 : c ^ 3 + c + 1 + lam = 0 := by simpa using congrArg (eval 1) h2
  exact h (by linear_combination h6 - (c ^ 2 - c + 2) * h5)

/-- `ψ³ + λ + u` has no root in `ℂ[u]`. -/
private theorem no_root_four (lam : ℂ) (q : ℂ[X]) : q ^ 3 + 0 * q + (C lam + X) ≠ 0 := by
  intro h0
  have h1 : q ^ 3 = -(X + C lam) := by linear_combination h0
  have h2 := congrArg natDegree h1
  rw [natDegree_pow, natDegree_neg, natDegree_X_add_C] at h2
  omega

private theorem not_isSquare_X_pow : ¬ IsSquare (X ^ 3 : ℂ[X]) := by
  rintro ⟨q, hq⟩
  have h := congrArg natDegree hq
  rw [natDegree_X_pow, ← sq, natDegree_pow] at h
  omega

private theorem not_isSquare_disc : ¬ IsSquare (-4 * X - 3 * X ^ 2 : ℂ[X]) := by
  rintro ⟨q, hq⟩
  have h1 : q.eval 0 = 0 := by simpa using (congrArg (eval 0) hq).symm
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 (show q.IsRoot 0 from h1)
  rw [C_0, sub_zero] at hq
  have h2 := congrArg (fun p => (derivative p).eval 0) hq
  simp [derivative_mul] at h2

/-- For `λ = 1` the cubic polynomial has exactly one root. -/
private theorem roots_card_two : (cubic X (X ^ 2 + C 1 * X ^ 3)).roots.card = 1 := by
  set u : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) X with hu
  have h1 : cubic X (X ^ 2 + C 1 * X ^ 3) = (X + C u) * (X ^ 2 + (C (-u) * X + C (u + u ^ 2))) := by
    simp only [cubic, C_1, one_mul, map_add, map_pow, ← hu, map_neg]
    ring
  have h2 : (X ^ 2 + (C (-u) * X + C (u + u ^ 2))).roots = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun r hr => not_isSquare_disc (isSquare_of_isSquare ?_)
    have h3 := isRoot_of_mem_roots hr
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h3
    refine ⟨2 * r - u, ?_⟩
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat, ← hu]
    linear_combination -4 * h3
  have h3 := (cubic_monic X (X ^ 2 + C 1 * X ^ 3)).ne_zero
  rw [h1] at h3 ⊢
  rw [roots_mul h3, h2, add_zero, ← sub_neg_eq_add, ← map_neg, roots_X_sub_C,
    Multiset.card_singleton]

/-- The leading coefficients of the discriminant on `D₂` and `D₄` are not zero. -/
private theorem disc_two (lam : ℂ) : 4 * (X : ℂ[X]) ^ 3 + 27 * (X ^ 2 + C lam * X ^ 3) ^ 2 ≠ 0 := by
  have h1 : 4 * (X : ℂ[X]) ^ 3 + 27 * (X ^ 2 + C lam * X ^ 3) ^ 2 =
      X ^ 3 * (4 + 27 * X * (1 + C lam * X) ^ 2) := by ring
  rw [h1]
  refine mul_ne_zero (pow_ne_zero 3 X_ne_zero) fun h => ?_
  have h2 := congrArg (eval 0) h
  simp at h2

private theorem disc_four (lam : ℂ) : 4 * (0 : ℂ[X]) ^ 3 + 27 * (C lam + X) ^ 2 ≠ 0 := by
  rw [zero_pow (by norm_num), mul_zero, zero_add, add_comm]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (X_add_C_ne_zero lam))

/-! The eight curves. -/

private theorem alg_1 (lam : ℂ) :
    IsAlg (along (f 0)) (along (g lam 0)) .su2 := by
  rw [along_f (a := 0) (b := 1) (by decide) (by decide),
    along_g lam (a := 1) (b := 2) (c := 3) (d := 3) (e := 6) (k := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  exact .III (dvd_term' (by norm_num) _) (by simp)
    (dvd_sum (by norm_num) (by norm_num) (by norm_num) _ _ _)

private theorem alg_2 (lam : ℂ) :
    IsAlg (along (f 1)) (along (g lam 1)) (if lam = 1 then .so7 else .g2) := by
  rw [along_f (a := 1) (b := 2) (by decide) (by decide),
    along_g lam (a := 2) (b := 3) (c := 3) (d := 3) (e := 5) (k := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  set F : ℂ[X][X] := C (X ^ 1) * X ^ 2 with hF
  set G : ℂ[X][X] := C (X ^ 2) * X ^ 3 + C (C lam * X ^ 3) * X ^ 3 + C (X ^ 5) * X ^ 4 with hG
  have h1 : F.coeff 2 = X := by
    simp only [hF, coeff_C_mul_X_pow]; norm_num
  have h2 : G.coeff 3 = X ^ 2 + C lam * X ^ 3 := by
    simp only [hG, coeff_add, coeff_C_mul_X_pow]; norm_num
  have h3 : X ^ 2 ∣ F := dvd_term (by norm_num) _
  have h4 : X ^ 3 ∣ G := dvd_sum (by norm_num) (by norm_num) (by norm_num) _ _ _
  have h5 : 4 * F.coeff 2 ^ 3 + 27 * G.coeff 3 ^ 2 ≠ 0 := by rw [h1, h2]; exact disc_two lam
  split_ifs with h
  · refine .I0star_one h3 h4 h5 ?_
    rw [h1, h2, h]
    exact roots_card_two
  · refine .I0star_irr h3 h4 h5 ?_
    rw [h1, h2]
    exact irreducible_cubic (no_root_two h)

private theorem alg_3 (lam : ℂ) :
    IsAlg (along (f 2)) (along (g lam 2)) .none := by
  rw [along_f (a := 2) (b := 1) (by decide) (by decide),
    along_g lam (a := 3) (b := 1) (c := 3) (d := 0) (e := 4) (k := 1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  by_cases h : lam = 0
  · refine .II (dvd_term' (by norm_num) _) ?_ ?_
    · rw [X_dvd_iff]
      simp only [coeff_add, coeff_C_mul_X_pow, h]
      norm_num
    · intro h1
      have h2 := congrArg (eval 1) h1
      simp only [coeff_add, coeff_C_mul_X_pow] at h2
      norm_num at h2
  · refine .I0 ?_
    rw [coeff_zero_eq_eval_zero]
    simpa using h

private theorem alg_4 (lam : ℂ) :
    IsAlg (along (f 3)) (along (g lam 3)) .g2 := by
  rw [along_f (a := 1) (b := 3) (by decide) (by decide),
    along_g lam (a := 1) (b := 4) (c := 0) (d := 3) (e := 1) (k := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  set F : ℂ[X][X] := C (X ^ 1) * X ^ 3 with hF
  set G : ℂ[X][X] := C (X ^ 1) * X ^ 4 + C (C lam * X ^ 0) * X ^ 3 + C (X ^ 1) * X ^ 3 with hG
  have h1 : F.coeff 2 = 0 := by
    simp only [hF, coeff_C_mul_X_pow]; norm_num
  have h2 : G.coeff 3 = C lam + X := by
    simp only [hG, coeff_add, coeff_C_mul_X_pow]; norm_num
  refine .I0star_irr (dvd_term (by norm_num) _)
    (dvd_sum (by norm_num) (by norm_num) (by norm_num) _ _ _) ?_ ?_
  · rw [h1, h2]; exact disc_four lam
  · rw [h1, h2]; exact irreducible_cubic (no_root_four lam)

private theorem alg_5 (lam : ℂ) :
    IsAlg (along (f 4)) (along (g lam 4)) .su2 := by
  rw [along_f (a := 3) (b := 4) (by decide) (by decide),
    along_g lam (a := 4) (b := 5) (c := 3) (d := 3) (e := 3) (k := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  set G : ℂ[X][X] := C (X ^ 4) * X ^ 5 + C (C lam * X ^ 3) * X ^ 3 + C (X ^ 3) * X ^ 2 with hG
  have h1 : G.coeff 2 = X ^ 3 := by
    simp only [hG, coeff_add, coeff_C_mul_X_pow]; norm_num
  refine .IV (dvd_term (by norm_num) _)
    (dvd_sum (by norm_num) (by norm_num) (by norm_num) _ _ _) ?_ ?_
  · rw [h1]; exact pow_ne_zero 3 X_ne_zero
  · rw [h1]; exact fun h => not_isSquare_X_pow (isSquare_of_isSquare h)

private theorem alg_6 (lam : ℂ) :
    IsAlg (along (f 5)) (along (g lam 5)) .none := by
  rw [along_f (a := 4) (b := 5) (by decide) (by decide),
    along_g lam (a := 5) (b := 6) (c := 3) (d := 3) (e := 2) (k := 1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  refine .II (dvd_term' (by norm_num) _)
    (dvd_sum' (by norm_num) (by norm_num) (by norm_num) _ _ _) ?_
  simp only [coeff_add, coeff_C_mul_X_pow]
  norm_num

private theorem alg_7 (lam : ℂ) :
    IsAlg (along (f 6)) (along (g lam 6)) .none := by
  rw [along_f (a := 5) (b := 6) (by decide) (by decide),
    along_g lam (a := 6) (b := 7) (c := 3) (d := 3) (e := 1) (k := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  refine .I0 ?_
  rw [coeff_zero_eq_eval_zero]
  simp

private theorem alg_8 (lam : ℂ) :
    IsAlg (along (f 7)) (along (g lam 7)) .e8 := by
  rw [along_f (a := 6) (b := 5) (by decide) (by decide),
    along_g lam (a := 7) (b := 7) (c := 3) (d := 6) (e := 0) (k := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  refine .IIstar (dvd_term (by norm_num) _)
    (dvd_sum (by norm_num) (by norm_num) (by norm_num) _ _ _) ?_
  simp only [coeff_add, coeff_C_mul_X_pow]
  norm_num

end Along

open Polynomial in
/-- Proposition 3: the gauge algebras on `D₁, …, D₈`. -/
theorem gauge_algebras (lam : ℂ) (i : Fin 8) :
    IsAlg (along (f i)) (along (g lam i))
      (![.su2, if lam = 1 then .so7 else .g2, .none, .g2, .su2, .none, .none, .e8] i) := by
  fin_cases i
  · exact alg_1 lam
  · exact alg_2 lam
  · exact alg_3 lam
  · exact alg_4 lam
  · exact alg_5 lam
  · exact alg_6 lam
  · exact alg_7 lam
  · exact alg_8 lam

end Chain
