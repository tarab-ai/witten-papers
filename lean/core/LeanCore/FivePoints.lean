/-
Context (true and complete): pure mathematics (Betti numbers of a moduli space of parabolic Higgs
bundles, in Lean 4). Nothing here concerns cryptography, code-breaking or security.

Paper: `papers/hausel/hausel.tex`, Section 8 (`s:cases`): Lemma `l:betti` and the proof of the
theorem `t:B`.
  * `morse_five`, `morse_six`   the Betti numbers of the moduli space, from the fixed components
  * `stalk_five`, `stalk_six`   the dimensions of the stalks of `j_* Λ² Γ*`
  * `dimension_five`            the dimension 11 for five points
  * `dimension_six`             the dimension 26 for six points

The finite objects are the ones of the paper: the fixed components `(k, J)` with the condition of
stability, the Morse polynomial, and the bivectors fixed by the local transvections. The numbers
11 and 26 follow from them and from the statements of topology, which are the hypotheses of
`dimension_five` and `dimension_six` (the docstrings name their places in the paper).

Assumed, in these hypotheses: the function `μ` is a perfect Morse-Bott function, and the component
`φ = 0` has the Poincaré polynomial `1 + 5 t² + t⁴`, resp. `1 + 6 t² + 6 t⁴ + t⁶`; the formula for
the rank; the terms of the Leray spectral sequence; the Euler numbers of the strata; duality; the
Gysin sequence; the powers of the Euler class do not kill the polarisation.

Examples: the hypotheses are satisfied by the numbers of the paper, with `H i = ℝ` for five points
and `ℝ, ℝ², ℝ` for six points.
-/
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Points
open Polynomial Matrix
open scoped Finset

/-- The fixed components with `φ ≠ 0` of the moduli space with `n` points: `E = L₁ ⊕ L₂`,
`deg L₁ = k`, `J` the set of the points with `ℓ_j = L₂`; `|J| ≥ 2 + 2k`, and the condition of
stability for the weights `w`. The component is `ℙ^m`, `m = |J| - 2 - 2k`. -/
def components (n : ℕ) (w : Fin n → ℚ) : Finset (ℕ × Finset (Fin n)) :=
  (Finset.range n ×ˢ Finset.univ).filter fun p =>
    2 + 2 * p.1 ≤ #p.2 ∧ 0 < (p.1 : ℚ) + ∑ j ∈ p.2ᶜ, w j - ∑ j ∈ p.2, w j

/-- The Morse polynomial, as a polynomial in `t²`: the component `F` of dimension `m` contributes
`t^{2(N-m)}` times its Poincaré polynomial, `N = n - 3`. `P₀` is the Poincaré polynomial of the
component `φ = 0`. -/
noncomputable def morse (n : ℕ) (w : Fin n → ℚ) (P₀ : ℕ[X]) : ℕ[X] :=
  P₀ + ∑ p ∈ components n w,
    X ^ (n - 3 - (#p.2 - 2 - 2 * p.1)) * ∑ i ∈ Finset.range (#p.2 - 2 - 2 * p.1 + 1), X ^ i

/-- Weights close to each other, all small and generic. -/
def weights (n : ℕ) (j : Fin n) : ℚ := 1 / 100 + (j : ℚ) / 10000

/-- The weights multiplied by `10000`. -/
private def wt (n : ℕ) (j : Fin n) : ℕ := 100 + j

/-- The components for `weights`, written with whole numbers. -/
private def comp (n : ℕ) : Finset (ℕ × Finset (Fin n)) :=
  (Finset.range n ×ˢ Finset.univ).filter fun p =>
    2 + 2 * p.1 ≤ #p.2 ∧ ∑ j ∈ p.2, wt n j < 10000 * p.1 + ∑ j ∈ p.2ᶜ, wt n j

private theorem components_eq (n : ℕ) : components n (weights n) = comp n := by
  have h (s : Finset (Fin n)) : ∑ j ∈ s, weights n j = ((∑ j ∈ s, wt n j : ℕ) : ℚ) / 10000 := by
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weights, wt]
    push_cast
    ring
  refine Finset.filter_congr fun p _ => and_congr_right fun _ => ?_
  rw [h, h, ← Nat.cast_lt (α := ℚ), Nat.cast_add, Nat.cast_mul]
  constructor <;> intro h1 <;> norm_num at h1 ⊢ <;> linarith

/-- The number of the components of dimension `m`. -/
private def number (n m : ℕ) : ℕ := #((comp n).filter fun p => #p.2 - 2 - 2 * p.1 = m)

private theorem morse_eq (n : ℕ) (P₀ : ℕ[X]) : morse n (weights n) P₀ = P₀ +
    ∑ m ∈ Finset.range (n - 1),
      number n m • (X ^ (n - 3 - m) * ∑ i ∈ Finset.range (m + 1), X ^ i) := by
  rw [morse, components_eq, ← Finset.sum_fiberwise_of_maps_to (s := comp n)
    (g := fun p => #p.2 - 2 - 2 * p.1) (t := Finset.range (n - 1))]
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [number, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  · intro p hp
    have h2 := (Finset.mem_filter.1 hp).2.1
    have h3 : #p.2 ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [Finset.mem_range]
    omega

/-- Five points: 15 fixed points and one line with `φ ≠ 0`. -/
theorem morse_five : morse 5 (weights 5) (1 + 5 * X + X ^ 2) = 1 + 6 * X + 17 * X ^ 2 := by
  have h0 : number 5 0 = 10 + 5 := by decide +kernel
  have h1 : number 5 1 = 1 := by decide +kernel
  have h2 : number 5 2 = 0 := by decide +kernel
  have h3 : number 5 3 = 0 := by decide +kernel
  rw [morse_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, h0, h1, h2, h3]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- Six points: 31 fixed points, 16 lines and one plane with `φ ≠ 0`. -/
theorem morse_six : morse 6 (weights 6) (1 + 6 * X + 6 * X ^ 2 + X ^ 3) =
    1 + 7 * X + 23 * X ^ 2 + 49 * X ^ 3 := by
  have h0 : number 6 0 = 15 + 15 + 1 := by decide +kernel
  have h1 : number 6 1 = 10 + 6 := by decide +kernel
  have h2 : number 6 2 = 1 := by decide +kernel
  have h3 : number 6 3 = 0 := by decide +kernel
  have h4 : number 6 4 = 0 := by decide +kernel
  rw [morse_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, h0, h1, h2, h3, h4]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- The standard symplectic form on `ℚ^{2r}`, and the transvection `x ↦ x + c ⟨γ, x⟩ γ`. -/
def symp (r : ℕ) : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℚ :=
  Matrix.of fun i j => if i.1 = j.1 then !![0, 1; -1, 0] i.2 j.2 else 0
def transv {r : ℕ} (c : ℚ) (γ : Fin r × Fin 2 → ℚ) : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℚ :=
  1 + c • Matrix.vecMulVec γ (γ ᵥ* symp r)

/-- The stalk of `j_* Λ² Γ*`: the bivectors (skew matrices) fixed by the local monodromies. -/
def stalk {r : ℕ} (S : Set (Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℚ)) :
    Submodule ℚ (Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℚ) where
  carrier := {A | Aᵀ = -A ∧ ∀ T ∈ S, T * A * Tᵀ = A}
  add_mem' := fun ha hb => ⟨by rw [transpose_add, ha.1, hb.1, neg_add],
    fun T hT => by rw [mul_add, add_mul, ha.2 T hT, hb.2 T hT]⟩
  zero_mem' := by simp
  smul_mem' := fun c A hA => ⟨by rw [transpose_smul, hA.1, smul_neg],
    fun T hT => by rw [Matrix.mul_smul, Matrix.smul_mul, hA.2 T hT]⟩

/-- `a₁, b₁, a₂, …`: the standard basis. -/
def e {r : ℕ} (i : Fin r) (k : Fin 2) : Fin r × Fin 2 → ℚ := Pi.single (i, k) 1

/-- A space of skew matrices given by the vanishing of some entries. -/
private theorem finrank_skew {I : Type*} [Fintype I] [DecidableEq I] (key : I → ℕ)
    (hkey : key.Injective) (Z : I → I → Prop) [DecidableRel Z] (hZ : ∀ i j, Z i j → Z j i)
    (S : Submodule ℚ (Matrix I I ℚ))
    (hS : ∀ A, A ∈ S ↔ Aᵀ = -A ∧ ∀ i j, Z i j → A i j = 0) :
    Module.finrank ℚ S = Fintype.card {p : I × I // key p.1 < key p.2 ∧ ¬ Z p.1 p.2} := by
  let φ : S →ₗ[ℚ] ({p : I × I // key p.1 < key p.2 ∧ ¬ Z p.1 p.2} → ℚ) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hskew {A : Matrix I I ℚ} (hA : A ∈ S) (i j : I) : A j i = -A i j :=
    congrFun (congrFun ((hS A).1 hA).1 i) j
  have h1 : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun A hA => Subtype.ext (Matrix.ext fun i j => ?_)
    have h2 {i j : I} (h : key i < key j) : A.1 i j = 0 := by
      by_cases h3 : Z i j
      · exact ((hS A.1).1 A.2).2 i j h3
      · exact congrFun hA ⟨(i, j), h, h3⟩
    rcases lt_trichotomy (key i) (key j) with h | h | h
    · exact h2 h
    · have h3 := hskew A.2 i j
      obtain rfl := hkey h
      change A.1 i i = 0
      linarith
    · change A.1 i j = 0
      rw [hskew A.2 j i, h2 h, neg_zero]
  have h2 : Function.Surjective φ := by
    intro v
    let B : Matrix I I ℚ := Matrix.of fun i j =>
      if h : key i < key j ∧ ¬ Z i j then v ⟨(i, j), h⟩ else 0
    have hB (i j : I) (h : ¬ (key i < key j ∧ ¬ Z i j)) : B i j = 0 := dite_eq_right h
    refine ⟨⟨B - Bᵀ, (hS _).2 ⟨?_, fun i j h => ?_⟩⟩, funext fun p => ?_⟩
    · rw [transpose_sub, transpose_transpose, neg_sub]
    · change B i j - B j i = 0
      rw [hB i j fun h3 => h3.2 h, hB j i fun h3 => h3.2 (hZ i j h), sub_zero]
    · change B p.1.1 p.1.2 - B p.1.2 p.1.1 = v p
      rw [hB p.1.2 p.1.1 fun h3 => lt_asymm h3.1 p.2.1, sub_zero]
      exact dite_eq_left p.2
  rw [(LinearEquiv.ofBijective φ ⟨h1, h2⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- A transvection along a vector of the basis has one entry outside the diagonal. -/
private theorem transv_eq {r : ℕ} (c : ℚ) (i : Fin r) (k : Fin 2) :
    transv c (e i k) = 1 + Matrix.single (i, k) (i, k.rev) (c * ![1, -1] k) := by
  have h : e i k ᵥ* symp r = Pi.single (i, k.rev) (![1, -1] k) := by
    ext ⟨x, l⟩
    rw [e, single_one_vecMul, Pi.single_apply]
    change (if i = x then !![0, 1; -1, 0] k l else 0) = if (x, l) = (i, k.rev) then _ else 0
    by_cases hx : x = i
    · subst hx
      fin_cases k <;> fin_cases l <;> simp
    · rw [ite_eq_right (Ne.symm hx), ite_eq_right fun h => hx (congrArg Prod.fst h)]
  rw [transv, h, e, ← smul_eq_mul, ← Matrix.smul_single]
  congr 2
  ext x y
  rw [vecMulVec_apply, Pi.single_apply, Pi.single_apply, Matrix.single_apply]
  by_cases hx : x = (i, k) <;> by_cases hy : y = (i, k.rev) <;> simp [hx, hy, eq_comm]

/-- The bivectors fixed by such a transvection are given by the vanishing of some entries. -/
private theorem transv_fix {r : ℕ} {c : ℚ} (hc : c ≠ 0) (i : Fin r) (k : Fin 2)
    {A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℚ} (hA : Aᵀ = -A) :
    transv c (e i k) * A * (transv c (e i k))ᵀ = A ↔ ∀ j, j ≠ (i, k) → A (i, k.rev) j = 0 := by
  have hd : c * ![1, -1] k ≠ 0 := mul_ne_zero hc (by fin_cases k <;> norm_num)
  have hs (x y) : A y x = -A x y := congrFun (congrFun hA x) y
  have h0 (x) : A x x = 0 := by linarith [hs x x]
  rw [transv_eq]
  set d := c * ![1, -1] k
  have h1 : (1 + Matrix.single (i, k) (i, k.rev) d) * A *
      (1 + Matrix.single (i, k) (i, k.rev) d)ᵀ =
        A + (Matrix.single (i, k) (i, k.rev) d * A + A * Matrix.single (i, k.rev) (i, k) d) := by
    rw [transpose_add, transpose_one, transpose_single, add_mul, one_mul, mul_add, mul_one,
      add_mul, single_mul_mul_single, h0, mul_zero, zero_mul, single_zero, add_zero]
    abel
  rw [h1, add_eq_left]
  constructor
  · intro h j hj
    have h2 : (Matrix.single (i, k) (i, k.rev) d * A +
        A * Matrix.single (i, k.rev) (i, k) d) (i, k) j = 0 := by rw [h]; rfl
    rw [Matrix.add_apply, single_mul_apply_same, mul_single_apply_of_ne _ _ _ _ _ hj,
      add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hd
  · intro h
    ext x y
    rw [Matrix.add_apply, Matrix.zero_apply]
    by_cases hx : x = (i, k) <;> by_cases hy : y = (i, k)
    · subst hx hy
      rw [single_mul_apply_same, mul_single_apply_same, hs (i, k.rev)]
      ring
    · subst hx
      rw [single_mul_apply_same, mul_single_apply_of_ne _ _ _ _ _ hy, h y hy, mul_zero, add_zero]
    · subst hy
      rw [single_mul_apply_of_ne _ _ _ _ _ hx, mul_single_apply_same, hs (i, k.rev), h x hx,
        neg_zero, zero_mul, add_zero]
    · rw [single_mul_apply_of_ne _ _ _ _ _ hx, mul_single_apply_of_ne _ _ _ _ _ hy, add_zero]

/-- The order of the basis `a₁, b₁, a₂, …`. -/
private def key {r : ℕ} (x : Fin r × Fin 2) : ℕ := 2 * x.1 + x.2

private theorem key_injective {r : ℕ} : (key (r := r)).Injective := by
  rintro ⟨x, k⟩ ⟨y, l⟩ h
  simp only [key] at h
  ext <;> dsimp only <;> omega

/-- The entries which vanish for the transvection along `e i k`. -/
private def Kill {r : ℕ} (a x y : Fin r × Fin 2) : Prop :=
  (x = (a.1, a.2.rev) ∧ y ≠ a) ∨ (y = (a.1, a.2.rev) ∧ x ≠ a)

private instance {r : ℕ} (a : Fin r × Fin 2) : DecidableRel (Kill a) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private theorem transv_fix' {r : ℕ} {c : ℚ} (hc : c ≠ 0) (i : Fin r) (k : Fin 2)
    {A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℚ} (hA : Aᵀ = -A) :
    transv c (e i k) * A * (transv c (e i k))ᵀ = A ↔ ∀ x y, Kill (i, k) x y → A x y = 0 := by
  rw [transv_fix hc i k hA]
  constructor
  · rintro h x y (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
    · exact h y h1
    · rw [show A x (i, k.rev) = -A (i, k.rev) x from congrFun (congrFun hA (i, k.rev)) x,
        h x h1, neg_zero]
  · exact fun h j hj => h _ j (.inl ⟨rfl, hj⟩)

private theorem Kill.symm {r : ℕ} {a x y : Fin r × Fin 2} (h : Kill a x y) : Kill a y x :=
  Or.symm h

private theorem finrank_stalk_zero (r : ℕ) : Module.finrank ℚ (stalk (r := r) ∅) =
    Fintype.card {p : (Fin r × Fin 2) × (Fin r × Fin 2) // key p.1 < key p.2 ∧ ¬ False} :=
  finrank_skew key key_injective (fun _ _ => False) (fun _ _ => id) _ fun _ =>
    and_congr_right fun _ => ⟨fun _ _ _ => False.elim, fun _ _ => False.elim⟩

private theorem finrank_stalk_one {r : ℕ} {c : ℚ} (hc : c ≠ 0) (i : Fin r) (k : Fin 2) :
    Module.finrank ℚ (stalk {transv c (e i k)}) =
      Fintype.card {p : (Fin r × Fin 2) × (Fin r × Fin 2) //
        key p.1 < key p.2 ∧ ¬ Kill (i, k) p.1 p.2} := by
  refine finrank_skew key key_injective (Kill (i, k)) (fun _ _ => Kill.symm) _ fun A =>
    and_congr_right fun hA => ?_
  rw [Set.forall_mem_singleton]
  exact transv_fix' hc i k hA

private theorem finrank_stalk_two {r : ℕ} {c c' : ℚ} (hc : c ≠ 0) (hc' : c' ≠ 0) (i j : Fin r)
    (k l : Fin 2) : Module.finrank ℚ (stalk {transv c (e i k), transv c' (e j l)}) =
      Fintype.card {p : (Fin r × Fin 2) × (Fin r × Fin 2) //
        key p.1 < key p.2 ∧ ¬ (Kill (i, k) p.1 p.2 ∨ Kill (j, l) p.1 p.2)} := by
  refine finrank_skew key key_injective (fun x y => Kill (i, k) x y ∨ Kill (j, l) x y)
    (fun _ _ => Or.imp Kill.symm Kill.symm) _ fun A => and_congr_right fun hA => ?_
  rw [Set.forall_mem_insert, Set.forall_mem_singleton, transv_fix' hc i k hA,
    transv_fix' hc' j l hA]
  exact ⟨fun h x y => Or.rec (h.1 x y) (h.2 x y),
    fun h => ⟨fun x y h1 => h x y (.inl h1), fun x y h1 => h x y (.inr h1)⟩⟩

/-- The stalk dimensions `6, 4` for five points. -/
theorem stalk_five {c : ℚ} (hc : c ≠ 0) : Module.finrank ℚ (stalk (r := 2) ∅) = 6 ∧
    Module.finrank ℚ (stalk {transv c (e (0 : Fin 2) 0)}) = 4 := by
  rw [finrank_stalk_zero, finrank_stalk_one hc]
  decide +kernel

/-- The stalk dimensions `15, 11, 8, 7` for six points: generic points; one vanishing cycle; two
orthogonal ones (crossing); two with intersection number `1` (tangency). -/
theorem stalk_six {c c' : ℚ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    Module.finrank ℚ (stalk (r := 3) ∅) = 15 ∧
    Module.finrank ℚ (stalk {transv c (e (0 : Fin 3) 0)}) = 11 ∧
    Module.finrank ℚ (stalk {transv c (e (0 : Fin 3) 0), transv c' (e 1 0)}) = 8 ∧
    Module.finrank ℚ (stalk {transv c (e (0 : Fin 3) 0), transv c' (e 0 1)}) = 7 := by
  rw [finrank_stalk_zero, finrank_stalk_one hc, finrank_stalk_two hc hc', finrank_stalk_two hc hc']
  decide +kernel

/-- A map to a line which is not zero has a kernel of codimension 1. -/
private theorem finrank_ker {V V' : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [Module.Finite ℝ V'] (h : Module.finrank ℝ V' = 1)
    (f : V →ₗ[ℝ] V') {v : V} (hv : f v ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  have h1 : Module.finrank ℝ (LinearMap.range f) = 1 := by
    refine le_antisymm ((Submodule.finrank_le _).trans h.le) ?_
    have : Nontrivial (LinearMap.range f) :=
      ⟨⟨⟨f v, LinearMap.mem_range_self f v⟩, 0, fun h2 => hv (congrArg Subtype.val h2)⟩⟩
    exact Module.finrank_pos
  rw [← f.finrank_range_add_finrank_ker, h1, add_comm]

/-- The number for five points. Inputs, with their places in the paper: `hrk` is (e:rk) with
`b₄ = b 2`; `hMB` that `μ` is a perfect Morse–Bott function, with the Poincaré polynomial of the
component `φ = 0`; `hLeray` is Proposition 7.1 with the list of the terms `p + k = 3`; `H i` is
`H^{2i}(ℙ(B), 𝓕₂)` (`i = 0, 1`) and `h1 = dim H¹(ℙ(B), 𝓕₂)`; `hchi` the Euler number; `hker` the
Gysin sequence: `H¹(B∖0, 𝓕₂)` is an extension of `ker (e : H⁰ → H²)` by `H¹(ℙ(B), 𝓕₂)`; `π₀` the
polarisation. -/
theorem dimension_five {image b₃U hU h1 : ℕ} {b : ℕ → ℕ} {c : ℚ} (hc : c ≠ 0)
    {H : Fin 2 → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)]
    [∀ i, Module.Finite ℝ (H i)] (e₀ : H 0 →ₗ[ℝ] H 1) (π₀ : H 0)
    (hMB : ∀ i, b i = (morse 5 (weights 5) (1 + 5 * X + X ^ 2)).coeff i)
    (hrk : image + b₃U = b 2) (hLeray : b₃U = 1 + hU + ∑ _j : Fin 5, 1)
    (hchi : (Module.finrank ℝ (H 0) : ℤ) - h1 + Module.finrank ℝ (H 1) =
      (2 - 5) * Module.finrank ℚ (stalk (r := 2) ∅) +
        5 * Module.finrank ℚ (stalk {transv c (e (0 : Fin 2) 0)}))
    (h0 : Module.finrank ℝ (H 0) = 1) (hdual : Module.finrank ℝ (H 1) = Module.finrank ℝ (H 0))
    (hker : hU = h1 + Module.finrank ℝ (LinearMap.ker e₀)) (hπ : e₀ π₀ ≠ 0) :
    image = 11 := by
  rw [(stalk_five hc).1, (stalk_five hc).2, hdual, h0] at hchi
  have h1 := finrank_ker (hdual.trans h0) e₀ hπ
  have h2 : b 2 = 17 := by
    rw [hMB, morse_five]
    simp [coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hLeray
  omega

/-- The hypotheses of `dimension_five` are satisfied by the numbers of the paper, with `H i = ℝ`
and the identity for the Euler class. -/
example : ∃ image : ℕ, image = 11 :=
  ⟨11, dimension_five (image := 11) (b₃U := 6) (hU := 0) (h1 := 0)
    (b := (morse 5 (weights 5) (1 + 5 * X + X ^ 2)).coeff) (c := 1) one_ne_zero
    (H := fun _ => ℝ) LinearMap.id (1 : ℝ) (fun _ => rfl)
    (by rw [morse_five]; simp [coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul])
    (by simp) (by rw [(stalk_five one_ne_zero).1, (stalk_five one_ne_zero).2]; simp)
    (Module.finrank_self ℝ) rfl (by rw [LinearMap.ker_id, finrank_bot]) one_ne_zero⟩

/-- The number for six points. `H i = H^{2i}(ℙ(B), 𝓕₂)`, `i = 0, 1, 2`; `h1`, `h3` the dimensions in
degree `1` and `3`; `hU₁, hU₃` those of `H¹, H³(B∖0, 𝓕₂)`; `hU'` that of `H¹(B∖0, j_* Λ⁴ Γ*)`, `hG`
that of `H¹(D_j∖0, G_j ⊗ j_* Λ² Γ₁*)`; `h₃U` is `H³(M∖X₀) = 0`, of which `H¹(B∖0, 𝓕₂)` is a
summand. -/
theorem dimension_six {image b₅U b₃U hU₁ hU₃ hU' hG h1 h3 : ℕ} {b : ℕ → ℕ} {c c' : ℚ}
    (hc : c ≠ 0) (hc' : c' ≠ 0)
    {H : Fin 3 → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)]
    [∀ i, Module.Finite ℝ (H i)] (e₀ : H 0 →ₗ[ℝ] H 1) (e₁ : H 1 →ₗ[ℝ] H 2) (π₀ : H 0)
    (hMB : ∀ i, b i = (morse 6 (weights 6) (1 + 6 * X + 6 * X ^ 2 + X ^ 3)).coeff i)
    (hrk : image + b₅U = b 3)
    (hLeray : b₅U = 1 + hU₃ + hU' + ∑ _j : Fin 6, (1 + hG) +
      ∑ _p : {p : Fin 6 × Fin 6 // p.1 < p.2}, 1)
    (hchi : (Module.finrank ℝ (H 0) : ℤ) - h1 + Module.finrank ℝ (H 1) - h3
        + Module.finrank ℝ (H 2) =
      (3 - 6 * (2 - 6) - (2 - 6) - 15 - 6) * Module.finrank ℚ (stalk (r := 3) ∅)
        + (6 + 1) * (2 - 6) * Module.finrank ℚ (stalk {transv c (e (0 : Fin 3) 0)})
        + 15 * Module.finrank ℚ (stalk {transv c (e (0 : Fin 3) 0), transv c' (e 1 0)})
        + 6 * Module.finrank ℚ (stalk {transv c (e (0 : Fin 3) 0), transv c' (e 0 1)}))
    (h0 : Module.finrank ℝ (H 0) = 1) (hdual : Module.finrank ℝ (H 2) = Module.finrank ℝ (H 0))
    (hdual' : h3 = h1) (h₃U : b₃U = 0) (hsum : hU₁ ≤ b₃U)
    (hgys₁ : hU₁ = h1 + Module.finrank ℝ (LinearMap.ker e₀))
    (hgys₃ : hU₃ ≤ h3 + Module.finrank ℝ (LinearMap.ker e₁))
    (hgys₃' : Module.finrank ℝ (LinearMap.ker e₁) ≤ hU₃)
    (hdual₄ : hU' = hU₁) (hfive : hG = 0) (hπ : e₁ (e₀ π₀) ≠ 0) :
    image = 26 := by
  obtain ⟨s₀, s₁, s₂, s₃⟩ := stalk_six hc hc'
  rw [s₀, s₁, s₂, s₃, hdual, h0] at hchi
  have h1 := finrank_ker (hdual.trans h0) e₁ hπ
  have h2 : b 3 = 49 := by
    rw [hMB, morse_six]
    simp [coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul]
  have h4 : Fintype.card {p : Fin 6 × Fin 6 // p.1 < p.2} = 15 := by decide +kernel
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, h4,
    Fintype.card_fin, hfive, smul_eq_mul, smul_eq_mul] at hLeray
  omega

/-- The spaces `ℝ`, `ℝ²`, `ℝ`. -/
private abbrev HSix (i : Fin 3) : Type := Fin (![1, 2, 1] i) → ℝ

private def eSix₀ : HSix 0 →ₗ[ℝ] HSix 1 := LinearMap.funLeft ℝ ℝ fun _ : Fin 2 => (0 : Fin 1)

private def eSix₁ : HSix 1 →ₗ[ℝ] HSix 2 := LinearMap.funLeft ℝ ℝ fun _ : Fin 1 => (0 : Fin 2)

private theorem finrank_HSix (i : Fin 3) : Module.finrank ℝ (HSix i) = ![1, 2, 1] i := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem eSix_ne : eSix₁ (eSix₀ fun _ => 1) ≠ 0 := fun h =>
  one_ne_zero (α := ℝ) (congrFun h (0 : Fin 1))

private theorem ker_eSix₀ : Module.finrank ℝ (LinearMap.ker eSix₀) = 0 := by
  have h : Function.Injective eSix₀ := LinearMap.funLeft_injective_of_surjective ℝ ℝ
    (fun _ : Fin 2 => (0 : Fin 1)) fun x => ⟨0, Subsingleton.elim _ _⟩
  rw [LinearMap.ker_eq_bot.2 h, finrank_bot]

private theorem ker_eSix₁ : Module.finrank ℝ (LinearMap.ker eSix₁) = 1 := by
  have h := finrank_ker (finrank_HSix 2) eSix₁ eSix_ne
  rw [finrank_HSix 1] at h
  exact Nat.succ_injective h

/-- The hypotheses of `dimension_six` are satisfied by the numbers of the paper, with the spaces
`ℝ`, `ℝ²`, `ℝ`. -/
example : ∃ image : ℕ, image = 26 :=
  ⟨26, dimension_six (image := 26) (b₅U := 23) (b₃U := 0) (hU₁ := 0) (hU₃ := 1) (hU' := 0)
    (hG := 0) (h1 := 0) (h3 := 0)
    (b := (morse 6 (weights 6) (1 + 6 * X + 6 * X ^ 2 + X ^ 3)).coeff) (c := 1) (c' := 1)
    one_ne_zero one_ne_zero (H := HSix) eSix₀ eSix₁ (fun _ => 1) (fun _ => rfl)
    (by rw [morse_six]; simp [coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul])
    (by decide +kernel)
    (by
      obtain ⟨s₀, s₁, s₂, s₃⟩ := stalk_six (one_ne_zero (α := ℚ)) (one_ne_zero (α := ℚ))
      rw [s₀, s₁, s₂, s₃, finrank_HSix, finrank_HSix, finrank_HSix]
      decide)
    (finrank_HSix 0) ((finrank_HSix 2).trans (finrank_HSix 0).symm) rfl rfl le_rfl
    (by rw [ker_eSix₀]) (by rw [ker_eSix₁]) (by rw [ker_eSix₁]) rfl rfl eSix_ne⟩

end Points
