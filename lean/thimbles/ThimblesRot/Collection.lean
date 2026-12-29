-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.GradedHom

/-!
# Serre duality on the thimbles of `T^N`

`ThimbleCollection κ C N` is the category of thimbles of `T^N` (`hopN_table`), with the shifts
`Q (2 k) = T_k[k]`, `Q (2 k - 1) = T_{F_k}[k]` that put all morphisms in degree `0`.

We find the orbit of `Q 0` under the Serre functor: with the objects `W q` that are dual to the `Q p`,

  `Q 0 → Q 2 → Q 4 → … → W (N-1) → … → W 1 → Q 0 [1]`,  up to shifts,

so that the Serre functor `S` satisfies `S^(N+1) (Q 0) = Q 0 [N - 1]`.
-/

universe v u w

open CategoryTheory Pretriangulated Limits
open scoped ZeroObject

namespace Thimbles.Rot

/-- The pairs of places with a non-zero morphism: `p → p`, `p → p + 1`, and `p → p + 2` for `p` even, that is
`k-1 → F_k`, `F_k → k`, `k-1 → k` and the identities. -/
def Adj (p q : ℕ) : Prop := q = p ∨ q = p + 1 ∨ (Even p ∧ q = p + 2)

/-- **The category of thimbles of `T^N`** in a triangulated category over a field: the objects, one generator
for each non-zero `Hom`, the product `(k-1 → F_k → k) ≠ 0`, and nothing else. -/
structure ThimbleCollection (κ : Type w) [Field κ] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear κ C] [HasShift C ℤ] (N : ℕ) where
  Q : ℕ → C
  α : ∀ p, Q p ⟶ Q (p + 1)
  zero : ∀ p < N, ∀ q < N, ∀ n : ℤ, ¬ (n = 0 ∧ Adj p q) → ∀ f : Q p ⟶ (Q q)⟦n⟧, f = 0
  gen_id : ∀ p < N, Gen κ (𝟙 (Q p))
  gen_α : ∀ p, p + 1 < N → Gen κ (α p)
  gen_αα : ∀ p, Even p → p + 2 < N → Gen κ (α p ≫ α (p + 1))

variable {κ : Type w} [Field κ] {C : Type u} [Category.{v} C] [Preadditive C] [Linear κ C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {N : ℕ} (D : ThimbleCollection κ C N)

namespace ThimbleCollection

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma van {p q : ℕ} (hp : p < N) (hq : q < N) (h : ¬ Adj p q) : Van (D.Q p) (D.Q q) :=
  fun n f => D.zero p hp q hq n (fun h' => h h'.2) f

omit [HasZeroObject C] [Pretriangulated C] in
lemma zero_left {p q : ℕ} (hp : p < N) (hq : q < N) {n : ℤ} (hn : n ≠ 0) (f : (D.Q p)⟦n⟧ ⟶ D.Q q) :
    f = 0 := by
  let e : ((D.Q q)⟦n⟧)⟦-n⟧ ≅ D.Q q := shiftShiftNeg _ n
  let e' : ((D.Q p)⟦n⟧)⟦-n⟧ ≅ D.Q p := shiftShiftNeg _ n
  have h1 : e'.inv ≫ f⟦-n⟧' = 0 := D.zero p hp q hq (-n) (fun h => hn (by omega)) _
  have h2 : f⟦-n⟧' = 0 := by rw [← cancel_epi e'.inv, h1, comp_zero]
  exact (shiftFunctor C (-n)).map_injective (by rw [h2, Functor.map_zero])

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma zero_right {p q : ℕ} (hp : p < N) (hq : q < N) {n : ℤ} (hn : n ≠ 0) (f : D.Q p ⟶ (D.Q q)⟦n⟧) :
    f = 0 := D.zero p hp q hq n (fun h => hn h.1) f

omit [HasZeroObject C] [Pretriangulated C] in
lemma bij_α {p q : ℕ} (hq : q + 1 < N) (h : (Adj p q ∧ Adj p (q + 1)) ∨ (¬ Adj p q ∧ ¬ Adj p (q + 1)))
    (hp : p < N) : Bij (D.Q p) (D.α q) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hA := fun n hn => D.zero_left hp (show q < N by omega) (n := n) hn
    have hB := fun n hn => D.zero_left hp hq (n := n) hn
    rcases h1 with h | h | ⟨h3, h⟩
    · subst h
      refine bij_of_gen hA hB (D.gen_id _ hp) ?_
      rw [Category.id_comp]; exact D.gen_α _ hq
    · subst h
      have h3 : Even p := by
        rcases h2 with h | h | ⟨h, _⟩
        · omega
        · omega
        · exact h
      exact bij_of_gen hA hB (D.gen_α _ (by omega)) (D.gen_αα _ h3 hq)
    · exfalso
      rcases h2 with h | h | ⟨_, h⟩ <;> omega
  · exact bij_of_van _ (D.van hp (by omega) h1) (D.van hp hq h2)

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma coBij_α {p q : ℕ} (hq : q + 1 < N) (h : (Adj q p ∧ Adj (q + 1) p) ∨ (¬ Adj q p ∧ ¬ Adj (q + 1) p))
    (hp : p < N) : CoBij (D.α q) (D.Q p) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hA := fun n hn => D.zero_right (show q < N by omega) hp (n := n) hn
    have hB := fun n hn => D.zero_right hq hp (n := n) hn
    rcases h1 with h | h | ⟨h3, h⟩
    · exfalso
      rcases h2 with h | h | ⟨_, h⟩ <;> omega
    · subst h
      refine coBij_of_gen hA hB (D.gen_id _ hp) ?_
      rw [Category.comp_id]; exact D.gen_α _ hq
    · subst h
      exact coBij_of_gen hA hB (D.gen_α _ (by omega)) (D.gen_αα _ h3 hp)
  · exact coBij_of_van _ (D.van (by omega) hp h1) (D.van hq hp h2)

/-- `W` is the object dual to `Q q`: `Hom(Q p[n], W)` is zero unless `p = q`, `n = 0`, and then it is the
line of the map `g`.  The third object of the triangle is made of the `Q p` with `p < q`. -/
structure Dual (q : ℕ) (W : C) where
  M : C
  j : M ⟶ D.Q q
  g : D.Q q ⟶ W
  h : W ⟶ M⟦(1 : ℤ)⟧
  dist : Triangle.mk j g h ∈ distTriang C
  built : ∀ Z, (∀ p < q, Van Z (D.Q p)) → Van Z M
  van : ∀ p < q, Van (D.Q p) W

variable {D}

namespace Dual

variable {q : ℕ} {W : C} (W' : D.Dual q W) (hq : q < N)

include W' in
lemma van_M {p : ℕ} (hp : p < N) (h : q ≤ p) : Van (D.Q p) W'.M :=
  W'.built _ fun r hr => D.van hp (by omega) (by rintro (h | h | ⟨_, h⟩) <;> omega)

include W' hq

lemma van_ne {p : ℕ} (hp : p < N) (h : p ≠ q) : Van (D.Q p) W := by
  rcases lt_or_gt_of_ne h with h | h
  · exact W'.van p h
  · exact van_cone W'.dist (W'.van_M hp h.le) (D.van hp hq (by rintro (h | h | ⟨_, h⟩) <;> omega))

lemma bij_g : Bij (D.Q q) W'.g := bij_two W'.dist (W'.van_M hq le_rfl)

lemma zero_left {n : ℤ} (hn : n ≠ 0) (f : (D.Q q)⟦n⟧ ⟶ W) : f = 0 := by
  obtain ⟨k, rfl⟩ := (W'.bij_g hq n).2 f
  change k ≫ W'.g = 0
  rw [D.zero_left hq hq hn k, zero_comp]

lemma gen_g : Gen κ W'.g := by
  let e : (D.Q q)⟦(0 : ℤ)⟧ ≅ D.Q q := (shiftFunctorZero C ℤ).app (D.Q q)
  constructor
  · intro h0
    have h1 : e.hom = 0 := (W'.bij_g hq 0).1 (by
      change e.hom ≫ W'.g = 0 ≫ W'.g
      rw [h0, comp_zero, comp_zero])
    apply (D.gen_id q hq).1
    rw [← e.inv_hom_id, h1, comp_zero]
  · intro f
    obtain ⟨k, hk⟩ := (W'.bij_g hq 0).2 (e.hom ≫ f)
    obtain ⟨c, hc⟩ := (D.gen_id q hq).2 (e.inv ≫ k)
    refine ⟨c, ?_⟩
    have hk' : k ≫ W'.g = e.hom ≫ f := hk
    have h2 : f = (e.inv ≫ k) ≫ W'.g := by rw [Category.assoc, hk', e.inv_hom_id_assoc]
    rw [h2, hc, Linear.smul_comp, Category.id_comp]

/-- **Serre duality for a dual pair**: if `Hom(X, Q p[n])` is a line for `(p, n) = (q, m)` and zero otherwise,
and `W` is dual to `Q q`, then the Serre functor sends `X` to `W[m]`. -/
theorem serrePair [∀ n : ℤ, (shiftFunctor C n).Linear κ] (hgen : Generates D.Q N) {X : C} {m : ℤ}
    (h1 : ∀ p < N, p ≠ q → Van X (D.Q p)) (h2 : Line κ X (D.Q q) m) : SerrePair κ X (W⟦m⟧) := by
  obtain ⟨h0, f₀, hf₀, h2⟩ := h2
  have hne : f₀ ≫ W'.g⟦m⟧' ≠ 0 := by
    intro h
    let e : (D.Q q) ≅ ((D.Q q)⟦m⟧)⟦-m⟧ := (shiftShiftNeg _ m).symm
    have hnat : e.hom ≫ (W'.g⟦m⟧')⟦-m⟧' = W'.g ≫ (shiftShiftNeg W m).inv :=
      ((shiftFunctorCompIsoId C m (-m) (add_neg_cancel m)).inv.naturality W'.g).symm
    have h3 : (f₀⟦-m⟧' ≫ e.inv) ≫ W'.g = 0 := by
      rw [← cancel_mono (shiftShiftNeg W m).inv, Category.assoc, Category.assoc, ← hnat,
        e.inv_hom_id_assoc, ← Functor.map_comp, h, Functor.map_zero, zero_comp]
    obtain ⟨k, hk⟩ := (Triangle.mk W'.j W'.g W'.h).coyoneda_exact₂ W'.dist _ h3
    have hk' : f₀⟦-m⟧' ≫ e.inv = k ≫ W'.j := hk
    have h4 : Van X W'.M := W'.built _ fun r hr => h1 r (by omega) (by omega)
    rw [h4.left (-m) k, zero_comp] at hk'
    have h5 : f₀⟦-m⟧' = 0 := by rw [← cancel_mono e.inv, hk', zero_comp]
    exact hf₀ ((shiftFunctor C (-m)).map_injective (by rw [h5, Functor.map_zero]))
  obtain ⟨tr, htr⟩ : ∃ tr : (X ⟶ W⟦m⟧) →ₗ[κ] κ, tr (f₀ ≫ W'.g⟦m⟧') ≠ 0 := by
    by_contra h
    push Not at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff κ _).mp h)
  refine serrePair_of_generators hgen tr fun p hp n => ?_
  by_cases hpq : p = q
  · subst hpq
    by_cases hn : n = m
    · subst hn
      refine bijective_of_span tr f₀ (W'.g⟦n⟧') h2 (fun g => ?_) htr
      obtain ⟨g', rfl⟩ := (shiftFunctor C n).map_surjective g
      obtain ⟨c, rfl⟩ := (W'.gen_g hq).2 g'
      exact ⟨c, Functor.map_smul _ _ _⟩
    · refine bijective_of_zero tr (h0 n hn) fun g => ?_
      have h6 : ((shiftFunctorAdd' C n (-m) (n - m) (by ring)).app (D.Q p)).hom ≫ g⟦-m⟧' ≫
          (shiftShiftNeg W m).hom = 0 := W'.zero_left hq (by omega) _
      have h7 : g⟦-m⟧' = 0 := by
        rw [← cancel_epi ((shiftFunctorAdd' C n (-m) (n - m) (by ring)).app (D.Q p)).hom,
          ← cancel_mono (shiftShiftNeg W m).hom, Category.assoc, h6]
        simp
      exact (shiftFunctor C (-m)).map_injective (by rw [h7, Functor.map_zero])
  · exact bijective_of_zero tr (h1 p hp hpq n) ((W'.van_ne hq hp hpq).both n m)

end Dual

/-! ### The dual objects -/

variable (D) in
/-- `W 0 = Q 0`. -/
noncomputable def dualZero : D.Dual 0 (D.Q 0) where
  M := 0
  j := 0
  g := 𝟙 _
  h := 0
  dist := contractible_distinguished₁ (D.Q 0)
  built Z _ := fun n f => by
    have h0 : IsZero ((0 : C)⟦n⟧) := (shiftFunctor C n).map_isZero (isZero_zero C)
    exact h0.eq_zero_of_tgt f
  van p hp := absurd hp (by omega)

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
variable (D) in
lemma line_self {p : ℕ} (hp : p < N) : Line κ (D.Q p) (D.Q p) 0 := by
  let e : (D.Q p)⟦(0 : ℤ)⟧ ≅ D.Q p := (shiftFunctorZero C ℤ).app (D.Q p)
  refine ⟨fun n hn f => D.zero_right hp hp hn f, e.inv, fun h => ?_, fun f => ?_⟩
  · apply (D.gen_id p hp).1
    rw [← e.inv_hom_id, h, zero_comp]
  · obtain ⟨c, hc⟩ := (D.gen_id p hp).2 (f ≫ e.hom)
    refine ⟨c, ?_⟩
    rw [← cancel_mono e.hom, hc, Linear.smul_comp, e.inv_hom_id]

/-- The dual object of an even place `a`, with all morphisms from it to the `Q p`. -/
structure EvenDual (D : ThimbleCollection κ C N) (a : ℕ) (V : C) extends D.Dual a V where
  rel : a + 1 < N → j ≫ D.α a = 0
  co : ∀ p < N, a < p → CoBij g (D.Q p)
  self : 0 < a → Van V (D.Q a)
  self_zero : a = 0 → Line κ V (D.Q a) 0
  low : ∀ p, p + 1 < a → Van V (D.Q p)
  line : ∀ p, p + 1 = a → Line κ V (D.Q p) 1

variable (D) in
/-- `W 0 = Q 0`. -/
noncomputable def evenDualZero (hN : 0 < N) : D.EvenDual 0 (D.Q 0) where
  toDual := D.dualZero
  rel _ := zero_comp
  co p hp h n := by
    change Function.Bijective fun f : D.Q 0 ⟶ (D.Q p)⟦n⟧ => 𝟙 (D.Q 0) ≫ f
    simp only [Category.id_comp]
    exact Function.bijective_id
  self h := absurd h (lt_irrefl 0)
  self_zero _ := D.line_self hN
  low p hp := absurd hp (by omega)
  line p hp := absurd hp (by omega)

variable [∀ n : ℤ, (shiftFunctor C n).Linear κ]

variable (D) in
/-- For `a = q + 1 ≥ 2` even, `W a` is the cone of `Q q → Q a`. -/
lemma exists_even {q : ℕ} (hq : q + 1 < N) (ho : ¬ Even q) :
    ∃ (W : C) (W' : D.EvenDual (q + 1) W) (h : W ⟶ (D.Q q)⟦(1 : ℤ)⟧),
      Triangle.mk (D.α q) W'.g h ∈ distTriang C := by
  obtain ⟨W, g, h, hT⟩ := distinguished_cocone_triangle (D.α q)
  have hodd : ∀ p, Even p → q ≠ p := fun p hp h => ho (h ▸ hp)
  have hvan : ∀ p < q, Van (D.Q p) W := fun p hp => by
    refine van_three hT (D.bij_α hq ?_ (by omega))
    by_cases h2 : p + 1 = q
    · have h3 : Even p := by
        rw [← h2, Nat.even_add_one, not_not] at ho; exact ho
      exact Or.inl ⟨Or.inr (Or.inl h2.symm), Or.inr (Or.inr ⟨h3, by omega⟩)⟩
    · refine Or.inr ⟨?_, ?_⟩ <;> rintro (h | h | ⟨h3, h⟩)
      · omega
      · omega
      · subst h; exact ho (by rw [Nat.even_add]; simp [h3])
      · omega
      · omega
      · omega
  have hvanq : Van (D.Q q) W :=
    van_three hT (D.bij_α hq (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩) (by omega))
  have hrel : q + 2 < N → D.α q ≫ D.α (q + 1) = 0 := fun h2 =>
    (D.van (show q < N by omega) h2 (by
      rintro (h | h | ⟨h3, h⟩)
      · omega
      · omega
      · exact ho h3)).zero _
  refine ⟨W, ⟨⟨D.Q q, D.α q, g, h, hT, fun Z hZ => hZ q (by omega), fun p hp => ?_⟩, hrel, ?_, ?_, ?_, ?_, ?_⟩, h, hT⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | rfl
    · exact hvan p h
    · exact hvanq
  · intro p hp h1
    refine coBij_two hT (D.van (by omega) hp ?_)
    rintro (h | h | ⟨h3, h⟩)
    · omega
    · omega
    · exact ho h3
  · intro _
    exact coVan_three hT (D.coBij_α hq (Or.inl ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩) hq)
  · intro h; omega
  · intro p hp
    refine coVan_cone hT (D.van (by omega) (by omega) ?_) (D.van (by omega) (by omega) ?_) <;>
      rintro (h | h | ⟨h3, h⟩) <;> omega
  · rintro p hp
    obtain rfl : p = q := by omega
    refine Line.of_coBij (coBij_three hT (D.van hq (by omega) ?_)) (D.line_self (by omega)).shift
    rintro (h | h | ⟨h3, h⟩) <;> omega

/-- The dual object of the odd place `a + 1`, with all morphisms from it to the `Q p`. -/
structure OddDual (D : ThimbleCollection κ C N) (a : ℕ) (W : C) extends D.Dual (a + 1) W where
  high : ∀ p < N, a < p → Van W (D.Q p)
  self : 0 < a → Van W (D.Q a)
  line_zero : a = 0 → Line κ W (D.Q a) 1
  low : ∀ p, p + 1 < a → Van W (D.Q p)
  line : ∀ p, p + 1 = a → Line κ W (D.Q p) 2

/-- For `a` even, `W (a+1)` is the cone of a map `W a → Q (a+1)`. -/
lemma exists_odd {a : ℕ} (hq : a + 1 < N) (he : Even a) {V : C} (V' : D.EvenDual a V) :
    ∃ (W : C) (W' : D.OddDual a W) (γ : V ⟶ D.Q (a + 1)) (h : W ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk γ W'.g h ∈ distTriang C := by
  obtain ⟨γ, hγ⟩ := (Triangle.mk V'.j V'.g V'.h).yoneda_exact₂ V'.dist (D.α a) (V'.rel hq)
  have hγ' : D.α a = V'.g ≫ γ := hγ
  obtain ⟨W, g, h, hT⟩ := distinguished_cocone_triangle γ
  have hvan : ∀ p < a + 1, Van (D.Q p) W := fun p hp => by
    refine van_three hT ?_
    by_cases h1 : p = a
    · subst h1
      refine bij_of_gen (fun n hn f => V'.zero_left (by omega) hn f)
        (fun n hn f => D.zero_left (by omega) hq hn f) (V'.gen_g (by omega)) ?_
      change Gen κ (V'.g ≫ γ)
      rw [← hγ']; exact D.gen_α _ hq
    · refine bij_of_van _ (V'.van p (by omega)) (D.van (by omega) hq ?_)
      rintro (h | h | ⟨h3, h⟩)
      · omega
      · omega
      · have : a = p + 1 := by omega
        rw [this, Nat.even_add_one] at he; exact he h3
  have hback : ∀ p ≤ a, Van (D.Q (a + 1)) (D.Q p) := fun p hp =>
    D.van hq (by omega) (by rintro (h | h | ⟨h3, h⟩) <;> omega)
  refine ⟨W, ⟨⟨V, γ, g, h, hT, fun Z hZ => ?_, hvan⟩, ?_, ?_, ?_, ?_, ?_⟩, γ, h, hT⟩
  · exact van_cone V'.dist (V'.built Z fun p hp => hZ p (by omega)) (hZ a (by omega))
  · intro p hp h1
    refine coVan_three hT ?_
    have h2 : CoBij (D.α a) (D.Q p) := by
      refine D.coBij_α hq ?_ hp
      by_cases h3 : p = a + 1
      · exact Or.inl ⟨Or.inr (Or.inl h3), Or.inl h3⟩
      by_cases h4 : p = a + 2
      · exact Or.inl ⟨Or.inr (Or.inr ⟨he, h4⟩), Or.inr (Or.inl (by omega))⟩
      · refine Or.inr ⟨?_, ?_⟩ <;> rintro (h | h | ⟨h5, h⟩)
        · omega
        · omega
        · omega
        · omega
        · omega
        · rw [Nat.even_add_one] at h5; exact h5 he
    intro n
    have h3 := V'.co p hp h1 n
    have h4 := h2 n
    have h5 : (fun f : D.Q (a + 1) ⟶ (D.Q p)⟦n⟧ => D.α a ≫ f) =
        (fun f : V ⟶ (D.Q p)⟦n⟧ => V'.g ≫ f) ∘ fun f : D.Q (a + 1) ⟶ (D.Q p)⟦n⟧ => γ ≫ f := by
      funext f
      rw [hγ', Category.assoc]; rfl
    rw [h5] at h4
    exact (Function.Bijective.of_comp_iff' h3 _).mp h4
  · intro ha
    exact coVan_cone hT (V'.self ha) (hback a le_rfl)
  · rintro rfl
    refine Line.of_coBij (coBij_three hT (hback 0 le_rfl)) ?_
    exact (V'.self_zero rfl).shift
  · intro p hp
    exact coVan_cone hT (V'.low p hp) (hback p (by omega))
  · intro p hp
    exact Line.of_coBij (coBij_three hT (hback p (by omega))) (V'.line p hp).shift

end ThimbleCollection

end Thimbles.Rot
