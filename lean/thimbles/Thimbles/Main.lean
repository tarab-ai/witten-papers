-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Thimbles.Complex

/-!
# Theorem 1

* `exact_of_ne_zero`, `top_basis`: elementary form, over any commutative ring.
* `K`: the complex `K(c)` as a Mathlib `CochainComplex (ModuleCat R) ℤ`.
* `homology_isZero`, `homology_zero_basis`: its cohomology, over any commutative ring.
* `theorem1`: the statement of the paper, over `ℤ`, for a composition `c`.
-/

universe u

open CategoryTheory

namespace Thimbles

section general
variable (R : Type u) [CommRing R] (N : ℕ) {k : ℕ} (T : Finset (Fin k))
  (ε : Finset (Fin k) → Fin k → ℤˣ)

/-- The signs `ε` make `d` a differential. -/
def IsDifferential : Prop :=
  ∀ p : ℤ, diff R N T ε (p + 1) (p + 1 + 1) rfl ∘ₗ diff R N T ε p (p + 1) rfl = 0

/-- The usual signs `(-1)^{number of bars of S before t}` make `d` a differential. -/
theorem stdSign_isDifferential : IsDifferential R N T stdSign :=
  fun _ => diff_comp_diff R N T stdSign (stdSign_rule T) rfl rfl

/-- More generally, so do all signs that anticommute on the squares of the cube. -/
theorem SignRule.isDifferential (h : SignRule T ε) : IsDifferential R N T ε :=
  fun _ => diff_comp_diff R N T ε h rfl rfl

variable {R N T ε}

/-- **Exactness, elementary form.**  In every degree `p + 1 ≠ 0` each cycle is a boundary. -/
theorem exact_of_ne_zero (hd : IsDifferential R N T ε) (p : ℤ) (hp : p + 1 ≠ 0)
    (x : Term R N T (p + 1)) (hx : diff R N T ε (p + 1) (p + 1 + 1) rfl x = 0) :
    ∃ y : Term R N T p, diff R N T ε p (p + 1) rfl y = x :=
  let _ := lexWord k N
  cube_exact (D := nonAscents) (T := T)
    (b := basisTerm R N T p) (c := basisTerm R N T (p + 1)) (e := basisTerm R N T (p + 1 + 1))
    rfl rfl hp (diff_isCubical ε rfl) (diff_isCubical ε rfl) (hd p) x hx

/-- **The top degree, elementary form.**  The term of degree `p + 1 = 0`, the finest term, modulo
the image of the differential is free, and the classes of the standard basis vectors of the words
`w` with `D(w) = T` are a basis. -/
theorem top_basis (hd : IsDifferential R N T ε) (p : ℤ) (hp : p + 1 = 0) :
    ∃ B : Module.Basis {w : Fin (k + 1) → Fin N // nonAscents w = T} R
        (Term R N T (p + 1) ⧸ LinearMap.range (diff R N T ε p (p + 1) rfl)),
      ∀ w, B w = Submodule.Quotient.mk (basisTerm R N T (p + 1) (topIdx w hp)) := by
  let _ := lexWord k N
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  exact cube_top (D := nonAscents) (T := T)
    (b := basisTerm R N T q) (c := basisTerm R N T (q + 1)) (e := basisTerm R N T (q + 1 + 1))
    rfl rfl hp (diff_isCubical ε rfl) (diff_isCubical ε rfl) (hd q)

variable (R N T ε) in
/-- **The complex `K(c)`**, `c = blocks T`, as a cochain complex of `R`-modules.  Its term in
degree `p` is the sum of the `Λ^S` over the `S ⊆ T` with `|S| - |T| = p`. -/
noncomputable def K (hd : IsDifferential R N T ε) : CochainComplex (ModuleCat.{u} R) ℤ where
  X p := ModuleCat.of R (Term R N T p)
  d p q := if h : p + 1 = q then ModuleCat.ofHom (diff R N T ε p q h) else 0
  shape p q h := dite_eq_right h
  d_comp_d' p q r hpq hqr := by
    obtain rfl : p + 1 = q := hpq
    obtain rfl : p + 1 + 1 = r := hqr
    rw [dite_eq_left rfl, dite_eq_left rfl, ← ModuleCat.ofHom_comp, hd p]
    rfl

lemma K_d (hd : IsDifferential R N T ε) (p : ℤ) :
    (K R N T ε hd).d p (p + 1) = ModuleCat.ofHom (diff R N T ε p (p + 1) rfl) :=
  dite_eq_left rfl

/-- In degrees `≠ 0` the cohomology of `K(c)` vanishes. -/
theorem homology_isZero (hd : IsDifferential R N T ε) (q : ℤ) (hq : q ≠ 0) :
    Limits.IsZero ((K R N T ε hd).homology q) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (K R N T ε hd).d (p + 1) (p + 1 + 1) x = 0 at hx
  change ∃ y, (K R N T ε hd).d p (p + 1) y = x
  rw [K_d] at hx ⊢
  exact exact_of_ne_zero hd p hq x hx

/-- In degree `0` the cohomology of `K(c)` is the cokernel of the last differential. -/
theorem homology_zero_equiv (hd : IsDifferential R N T ε) (p : ℤ) (hp : p + 1 = 0) :
    Nonempty ((K R N T ε hd).homology (p + 1) ≃ₗ[R]
      (Term R N T (p + 1) ⧸ LinearMap.range (diff R N T ε p (p + 1) rfl))) := by
  have e₁ := (K R N T ε hd).homologyIsoSc' p (p + 1) (p + 1 + 1) (by simp) (by simp)
  set S := (K R N T ε hd).sc' p (p + 1) (p + 1 + 1) with hS
  have hg : S.g = 0 := by
    ext x
    have : IsEmpty (BarIdx T (p + 1 + 1)) := ⟨fun S => by
      have h1 := Finset.card_le_card S.2.1
      have h2 := S.2.2
      omega⟩
    exact funext fun i => isEmptyElim i
  have h1 : IsIso S.homologyι := S.isIso_homologyι hg
  have e₂ := (asIso S.homologyι).trans S.moduleCatOpcyclesIso
  have h2 : S.f = ModuleCat.ofHom (diff R N T ε p (p + 1) rfl) := K_d hd p
  have e₃ := (e₁.trans e₂).toLinearEquiv
  rw [h2] at e₃
  exact ⟨e₃⟩

/-- In degree `0` the cohomology of `K(c)` is free, with a basis indexed by the words `w` in
`{0, …, N-1}^(k+1)` with `D(w) = T`. -/
theorem homology_zero_basis (hd : IsDifferential R N T ε) :
    Nonempty (Module.Basis {w : Fin (k + 1) → Fin N // nonAscents w = T} R
      ((K R N T ε hd).homology 0)) := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p + 1 = 0 := ⟨-1, rfl⟩
  rw [← hp]
  obtain ⟨e⟩ := homology_zero_equiv hd p hp
  obtain ⟨B, -⟩ := top_basis hd p hp
  exact ⟨B.map e.symm⟩

end general

/-! ### Compositions -/

/-- The set `T` of bars of a composition `c = (c₁, …, cₘ)` of `n`: the partial sums
`c₁, c₁ + c₂, …` without `n`. The element `i : Fin (n - 1)` is the bar `i + 1` of the paper. -/
def bars (c : List ℕ) : Finset (Fin (c.sum - 1)) :=
  Finset.univ.filter fun i => ∃ j ≤ c.length, (c.take j).sum = i + 1

lemma mem_bars (c : List ℕ) (i : Fin (c.sum - 1)) :
    i ∈ bars c ↔ ∃ j, (c.take j).sum = i + 1 := by
  simp only [bars, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, -, h⟩
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    refine ⟨min j c.length, min_le_right _ _, ?_⟩
    rw [← h]
    congr 1
    rcases le_total j c.length with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, List.take_of_length_le h1, List.take_of_length_le le_rfl]

lemma sum_pos_of_pos {c : List ℕ} (hc : c ≠ []) (hpos : ∀ x ∈ c, 0 < x) : 0 < c.sum := by
  rcases c with _ | ⟨a, t⟩
  · exact absurd rfl hc
  · have := hpos a (by simp)
    simp only [List.sum_cons]
    omega

/-- The blocks cut out by the bars of `c` have the sizes `c`: the finest term is
`Λ^T = ⋀^c₁ ⊗ … ⊗ ⋀^cₘ`. -/
theorem blocks_bars {c : List ℕ} (hc : c ≠ []) (hpos : ∀ x ∈ c, 0 < x) : blocks (bars c) = c := by
  obtain ⟨T, hT, -⟩ := exists_unique_bars (k := c.sum - 1) c hpos (by
    have := sum_pos_of_pos hc hpos
    omega)
  have : T = bars c := by
    ext i
    rw [mem_bars, mem_iff_partial_sum, hT]
  rw [← this, hT]

/-- **Theorem 1.**  Let `c = (c₁, …, cₘ)` be a sequence of positive integers with sum `n`, `T` its
set of bars, and let `K(c)` be the complex over `ℤ` with the terms `Λ^S`, `S ⊆ T`, `Λ^S` in degree
`|S| - |T|`, whose differential has the components `ε S t = ±1` times the comultiplication; the
signs are arbitrary as long as `d ∘ d = 0`.  Then the cohomology of `K(c)` is `0` in all degrees
`≠ 0`; in degree `0`, the degree of the finest term `S = T`, it is free, and its rank is the number
of words `w` of length `n` in `N` letters with `{i : w_i ≥ w_(i+1)} = T`. -/
theorem theorem1 (N : ℕ) (c : List ℕ) (hc : c ≠ []) (hpos : ∀ x ∈ c, 0 < x)
    (ε : Finset (Fin (c.sum - 1)) → Fin (c.sum - 1) → ℤˣ)
    (hd : IsDifferential ℤ N (bars c) ε) :
    blocks (bars c) = c ∧
    (∀ p : ℤ, p ≠ 0 → Limits.IsZero ((K ℤ N (bars c) ε hd).homology p)) ∧
    Module.Free ℤ ((K ℤ N (bars c) ε hd).homology 0) ∧
    Module.finrank ℤ ((K ℤ N (bars c) ε hd).homology 0) =
      Nat.card {w : Fin c.sum → Fin N // ∀ (i : ℕ) (hi : i + 1 < c.sum),
        w ⟨i + 1, hi⟩ ≤ w ⟨i, by omega⟩ ↔ ∃ j, (c.take j).sum = i + 1} := by
  obtain ⟨B⟩ := homology_zero_basis hd
  refine ⟨blocks_bars hc hpos, fun p hp => homology_isZero hd p hp, Module.Free.of_basis B, ?_⟩
  rw [Module.finrank_eq_nat_card_basis B]
  have hn : c.sum - 1 + 1 = c.sum := by
    have := sum_pos_of_pos hc hpos
    omega
  refine Nat.card_congr ((Equiv.arrowCongr (finCongr hn) (Equiv.refl _)).subtypeEquiv fun w => ?_)
  constructor
  · rintro h i hi
    have h1 := congrArg (fun S => (⟨i, by omega⟩ : Fin (c.sum - 1)) ∈ S) h
    simp only [nonAscents, Finset.mem_filter, Finset.mem_univ, true_and, mem_bars, eq_iff_iff] at h1
    exact h1
  · intro h
    ext i
    rw [mem_bars]
    simp only [nonAscents, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h i (by omega)

/-- The usual signs are allowed in `theorem1`. -/
theorem theorem1_stdSign (N : ℕ) (c : List ℕ) : IsDifferential ℤ N (bars c) stdSign :=
  stdSign_isDifferential ℤ N (bars c)

end Thimbles
