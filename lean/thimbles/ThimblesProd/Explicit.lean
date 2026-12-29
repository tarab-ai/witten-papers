-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Compare

/-!
# The isomorphism with `B` on the finest terms, and the formality of the algebra from the webs

* `webFunctor_cls`: the isomorphism `B(x, y) ≅ H⁰(Hop(x, y))` takes the class of a tensor `r₁ ⊗ … ⊗ r_n` of the finest
  term to the class of the same tensor.
* `mul_webTerm`: so the product `mul` of the finest terms, GMW (5.91), and the contribution `webTerm` of the web with the
  two finest fans have the same class.
* `m₂_top_eq_zero`, `topCoh_hopD`: `Hop → H⁰(Hop)` is a map of differential graded algebras.
-/

universe u

open CategoryTheory

namespace Thimbles.Model

open Theory ThimblesProj

section
variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ)

/-- Inequalities between the positions of the vacua. -/
local macro "vac_omega" : tactic =>
  `(tactic| (simp only [Step, Up, cdeg, shift, len, Vac.index, Fin.lt_def] at *; (try split_ifs at *) <;> omega))

/-- The index of a fan in `Hop(i, j)` in the degree `g(j) - g(i)`. -/
abbrev TopFan (R : Type u) [CommRing R] {N : ℕ} (θ : ℝ) (κ : ℤˣ) (i j : Fin N) (t : List (Fin N)) : Prop :=
  IsFan (tSU R θ N κ).z i t ∧ last i t = j ∧ (tSU R θ N κ).pathDeg i t = shift j - shift i

/-- The product of an edge with an element in one summand. -/
lemma edge_comp {i m j : Fin N} (hs : Step i m) (hd : cdeg i m = shift m - shift i) {t : List (Fin N)}
    (hm : t ≠ [] → 2 * (m : ℕ) < N) (h₂ : TopFan R θ κ m j t) (h : TopFan R θ κ i j (m :: t))
    (r : ⋀[R]^(len i m) (Fin N → R)) (w : (tSU R θ N κ).path m t) :
    arr hθ κ hs hd rfl r ≫ topCoh hθ κ m j (inc h₂ w) = topCoh hθ κ i j (inc h ((tSU R θ N κ).pcons i m t r w)) := by
  by_cases ht : t = []
  · subst ht
    obtain rfl : m = j := h₂.2.1
    rw [topCoh_one, Linear.comp_smul, Category.comp_id, ← map_smul]
    exact congrArg (fun z => topCoh hθ κ i m (inc h z)) ((tSU R θ N κ).pcons_smul_pone i m r _).symm
  · exact congrArg (topCoh hθ κ i j)
      (m₂_edge_lower (T := tSU R θ N κ) (by ring) (hm ht) ht (edgeIdx hθ κ hs hd) h₂ h r w)

lemma lamCast_tcons {a a' : ℕ} {l l' : List ℕ} (h : a :: l = a' :: l') (r : ⋀[R]^a (Fin N → R)) (z : LamN R N l) :
    lamCast h (tcons r z : LamN R N (a :: l)) = tcons (xc (List.cons.inj h).1 r) (lamCast (List.cons.inj h).2 z) := by
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  rfl

lemma pathLam_pcons (i m : Fin N) (t : List (Fin N)) (r : ⋀[R]^(len i m) (Fin N → R)) (w : (tSU R θ N κ).path m t) :
    pathLam κ i (m :: t) ((tSU R θ N κ).pcons i m t r w) = tcons r (pathLam κ m t w) := rfl

lemma nil_of_lens {i : Fin N} {t : List (Fin N)} (h : lens i t = []) : t = [] := by
  rcases t with _ | ⟨m, t⟩
  · rfl
  · cases h

/-- The path that starts in a lower vacuum. -/
lemma walk_eq (m : ℕ) : ∀ (j : ℕ) (hj : 2 * j < N) (y : Vac N) (h : j + m = y.e) (t : List (Fin N))
    (ht : TopFan R θ κ (Vac.lo j hj).index y.index t) (e : lens (Vac.lo j hj).index t = List.replicate m 1 ++ y.rl)
    (u : (tSU R θ N κ).path (Vac.lo j hj).index t),
    (webRep R hθ κ).walk m j hj y h (lamCast e (pathLam κ _ t u)) = topCoh hθ κ _ _ (inc ht u) := by
  induction m with
  | zero =>
    intro j hj y h t ht e u
    cases y with
    | lo j' hj' =>
      obtain rfl : j = j' := h
      obtain rfl := nil_of_lens e
      exact (topCoh_one hθ κ _ ht u).symm
    | up k h1 h2 =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain rfl : j = k := h
      rcases t with _ | ⟨m, t⟩
      · cases e
      · obtain rfl := nil_of_lens (List.cons.inj e).2
        obtain rfl : m = (Vac.up (j + 1) h1 h2).index := ht.2.1
        obtain ⟨r, rfl⟩ := (tSU R θ N κ).exists_pone _ _ u
        refine (congrArg ((webRep R hθ κ).walk 0 j hj (.up (j + 1) h1 h2) rfl)
          (lamCast_tcons e r (pathLam κ _ [] ((tSU R θ N κ).pone _)))).trans ?_
        refine ((webRep R hθ κ).last_up j hj h1 h2 _ _).trans ?_
        refine (one_smul R _).trans ?_
        exact arr_xc hθ κ (by vac_omega) (by vac_omega) _ r
  | succ m ih =>
    intro j hj y h t ht e u
    have hj' : 2 * (j + 1) < N := by have := y.two_e_lt; omega
    rcases t with _ | ⟨n, t⟩
    · cases e
    · have hs : Step (Vac.lo j hj).index n := ((isFan_iff' hθ).mp ht.1).1 n (by simp)
      have hl : len (Vac.lo j hj).index n = 1 := (List.cons.inj e).1
      obtain rfl : n = (Vac.lo (j + 1) hj').index := Fin.ext (by vac_omega)
      have hd : cdeg (Vac.lo j hj).index (Vac.lo (j + 1) hj').index =
        shift (Vac.lo (j + 1) hj').index - shift (Vac.lo j hj).index := by vac_omega
      have h4 : cdeg (Vac.lo j hj).index (Vac.lo (j + 1) hj').index +
        (tSU R θ N κ).pathDeg (Vac.lo (j + 1) hj').index t = _ := ht.2.2
      have h5 : TopFan R θ κ (Vac.lo (j + 1) hj').index y.index t := ⟨ht.1.tail, ht.2.1, by omega⟩
      refine pcons_induction (motive := fun u => (webRep R hθ κ).walk (m + 1) j hj y h
        (lamCast e (pathLam κ _ _ u)) = topCoh hθ κ _ _ (inc ht u)) (fun u u' e₁ e₂ => ?_) (fun r w => ?_) u
      · rw [map_add, map_add, map_add, map_add, map_add, e₁, e₂]; rfl
      · refine (congrArg ((webRep R hθ κ).walk (m + 1) j hj y h) (lamCast_tcons e r (pathLam κ _ t w))).trans ?_
        refine ((webRep R hθ κ).walk_succ m j hj y h hj' (by omega) _ _).trans ?_
        rw [ih (j + 1) hj' y (by omega) t h5 (List.cons.inj e).2 w]
        refine Eq.trans ?_ (edge_comp hθ κ hs hd (fun _ => hj') h5 ht r w)
        exact congrArg (fun f => f ≫ topCoh hθ κ _ _ (inc h5 w)) (arr_xc hθ κ hs hd _ r)

/-- **The isomorphism on the finest terms**: `t` is the fan of the finest term of `Hop(x, y)`, `u ∈ R_J`, `J = x :: t`,
and `pathLam` is the identification of `R_J` with the tensor product of exterior powers.  The class of `u` in `B(x, y)`
goes to the class of `u` in `H⁰(Hop(x, y))`. -/
theorem webFunctor_cls {x y : Vac N} (π : ThimblesProj.Path x y) (t : List (Fin N))
    (ht : TopFan R θ κ x.index y.index t) (e : lens x.index t = π.lst) (u : (tSU R θ N κ).path x.index t) :
    (webFunctor R hθ κ).map (cls π (lamCast e (pathLam κ _ t u))) = topCoh hθ κ x.index y.index (inc ht u) := by
  refine ((webRep R hθ κ).ext_cls π _).trans ?_
  cases π with
  | one k h1 h2 =>
    obtain rfl := nil_of_lens e
    exact (topCoh_one hθ κ _ ht u).symm
  | step _ _ m h =>
    cases x with
    | lo j hj => exact walk_eq hθ κ m j hj y h t ht e u
    | up k h1 h2 =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk : 2 * (k + 1) < N := by have := y.two_e_lt; simp only [Vac.s] at h; omega
      rcases t with _ | ⟨n, t⟩
      · cases e
      · have hs : Step (Vac.up (k + 1) h1 h2).index n := ((isFan_iff' hθ).mp ht.1).1 n (by simp)
        have hl : len (Vac.up (k + 1) h1 h2).index n = 2 * (k + 1) := (List.cons.inj e).1
        obtain rfl : n = (Vac.lo (k + 1) hk).index := Fin.ext (by vac_omega)
        have hd : cdeg (Vac.up (k + 1) h1 h2).index (Vac.lo (k + 1) hk).index =
          shift (Vac.lo (k + 1) hk).index - shift (Vac.up (k + 1) h1 h2).index := by vac_omega
        have h4 : cdeg (Vac.up (k + 1) h1 h2).index (Vac.lo (k + 1) hk).index +
          (tSU R θ N κ).pathDeg (Vac.lo (k + 1) hk).index t = _ := ht.2.2
        have h5 : TopFan R θ κ (Vac.lo (k + 1) hk).index y.index t := ⟨ht.1.tail, ht.2.1, by omega⟩
        refine pcons_induction (motive := fun u => (webRep R hθ κ).W (.step (.up (k + 1) h1 h2) y m h)
          (lamCast e (pathLam κ _ _ u)) = topCoh hθ κ _ _ (inc ht u)) (fun u u' e₁ e₂ => ?_) (fun r w => ?_) u
        · rw [map_add, map_add, map_add, map_add, map_add, e₁, e₂]; rfl
        · refine (congrArg ((webRep R hθ κ).W (.step (.up (k + 1) h1 h2) y m h)) (lamCast_tcons e r (pathLam κ _ t w))).trans ?_
          refine ((webRep R hθ κ).W_up k h1 h2 y m h hk h _ _).trans ?_
          rw [walk_eq hθ κ m (k + 1) hk y h t h5 (List.cons.inj e).2 w]
          refine Eq.trans ?_ (edge_comp hθ κ hs hd (fun _ => hk) h5 ht r w)
          exact congrArg (fun f => f ≫ topCoh hθ κ _ _ (inc h5 w)) (arr_xc hθ κ hs hd _ r)

/-! ### The finest fan -/

lemma lst_self {x : Vac N} (π : ThimblesProj.Path x x) : π.lst = [] := by
  obtain rfl := Subsingleton.elim (ThimblesProj.Path.refl x) π
  cases x <;> rfl

include hθ in
/-- **There is exactly one fan from `x` to `y` in the degree `g(y) - g(x)`**, if there is a path from `x` to `y`, and its
exponents are the list `lst` of the path. -/
theorem existsUnique_topFan {x y : Vac N} (π : ThimblesProj.Path x y) :
    ∃ t, TopFan R θ κ x.index y.index t ∧ lens x.index t = π.lst ∧ ∀ t', TopFan R θ κ x.index y.index t' → t' = t := by
  by_cases hne : x = y
  · subst hne
    refine ⟨[], ⟨isFan_nil _ _, rfl, (sub_self _).symm⟩, (lst_self π).symm, fun t' h => ?_⟩
    exact eq_nil_of_isFan hθ h.1 h.2.1
  · have hT := table_of_path π hne
    have hs := hT.step
    have hk : π.lst.sum - 1 + 1 = len x.index y.index := by
      rw [hT.sum_eq]; have := len_pos x.index y.index; omega
    have hD := hT.topDeg_eq
    have key : ∀ t, TopFan R θ κ x.index y.index t ↔ CFan x.index y.index t ∧
        ((barSet (π.lst.sum - 1) x.index t).card : ℤ) = (allBars (π.lst.sum - 1) x.index y.index).card := fun t =>
      (mem_idx_iff hθ hs hk (T := tSU R θ N κ) rfl rfl).trans (by rw [hD, sub_self, add_zero])
    have hb : ∀ t, TopFan R θ κ x.index y.index t →
        barSet (π.lst.sum - 1) x.index t = allBars (π.lst.sum - 1) x.index y.index := fun t ht =>
      Finset.eq_of_subset_of_card_le ((key t).mp ht).1.barSet_subset (by have := ((key t).mp ht).2; omega)
    have h1 := pathOf_cFan hs (allBars (π.lst.sum - 1) x.index y.index)
    have h2 : barSet (π.lst.sum - 1) x.index (pathOf x.index y.index (allBars (π.lst.sum - 1) x.index y.index)) =
      allBars (π.lst.sum - 1) x.index y.index := barSet_pathOf subset_rfl
    refine ⟨pathOf x.index y.index (allBars (π.lst.sum - 1) x.index y.index), (key _).mpr ⟨h1, by rw [h2]⟩, ?_,
      fun t' ht' => ?_⟩
    · rw [← h1.blocks_barSet hk, h2, ← hT.bars_eq, blocks_bars hT.ne_nil hT.pos]
    · exact barSet_injective hk ((key t').mp ht').1 h1 ((hb t' ht').trans h2.symm)

include hθ in
lemma lens_topFan {x y : Vac N} (π : ThimblesProj.Path x y) {t : List (Fin N)} (ht : TopFan R θ κ x.index y.index t) :
    lens x.index t = π.lst := by
  obtain ⟨t₀, -, h1, h2⟩ := existsUnique_topFan (R := R) hθ κ π
  rw [h2 t ht, h1]

include hθ in
/-- The web with two finest fans has the finest fan at infinity. -/
lemma topFan_glueFan {i j k : Fin N} {t₁ t₂ : List (Fin N)} (h₁ : TopFan R θ κ i j t₁) (h₂ : TopFan R θ κ j k t₂) :
    TopFan R θ κ i k (glueFan j t₁ t₂) := by
  have h3 := isFan_glueFan hθ h₁.1 h₁.2.1 h₂.1
  refine ⟨h3.1, h3.2.trans h₂.2.1, ?_⟩
  have h4 := h₁.2.2
  have h5 := h₂.2.2
  by_cases e₂ : t₂ = []
  · subst e₂
    obtain rfl : j = k := h₂.2.1
    rw [glueFan_nil]; exact h4
  · by_cases e₁ : t₁ = []
    · subst e₁
      obtain rfl : i = j := h₁.2.1
      rw [nil_glueFan]; exact h5
    · obtain ⟨A, rfl⟩ : ∃ A, t₁ = A ++ [j] := ⟨_, eq_dropLast_append e₁ h₁.2.1⟩
      rw [(tSU R θ N κ).glueFan_joint j A e₂, pathDeg_joint hθ rfl e₂ h₁.1 h₂.1, h4, h5]
      ring

/-- **The product `mul` of `ThimblesProj` is the contribution of the web.**  `t₁`, `t₂` are the finest fans from `x` to
`y` and from `y` to `z`; `u₁ ∈ R_J₁`, `u₂ ∈ R_J₂`.  The product (5.91) of `u₁` and `u₂` and the contribution of the web
with the fans `J₁`, `J₂` at its two boundary vertices have the same class in `B(x, z)`. -/
theorem mul_webTerm {x y z : Vac N} (π₁ : ThimblesProj.Path x y) (π₂ : ThimblesProj.Path y z) {t₁ t₂ : List (Fin N)}
    (h₁ : TopFan R θ κ x.index y.index t₁) (h₂ : TopFan R θ κ y.index z.index t₂) (u₁ : (tSU R θ N κ).path x.index t₁)
    (u₂ : (tSU R θ N κ).path y.index t₂) :
    cls (π₁.comp π₂) (mul π₁ π₂ (lamCast (lens_topFan hθ κ π₁ h₁) (pathLam κ _ t₁ u₁))
        (lamCast (lens_topFan hθ κ π₂ h₂) (pathLam κ _ t₂ u₂))) =
      cls (π₁.comp π₂) (lamCast (lens_topFan hθ κ (π₁.comp π₂) (topFan_glueFan hθ κ h₁ h₂))
        (pathLam κ _ _ ((tSU R θ N κ).webTerm x.index y.index t₁ t₂ h₁.2.1 u₁ u₂))) := by
  refine (webFullyFaithful R hθ κ).map_injective ?_
  rw [← cls_mul, Functor.map_comp, webFunctor_cls hθ κ π₁ t₁ h₁, webFunctor_cls hθ κ π₂ t₂ h₂, webFunctor_cls hθ κ
    (π₁.comp π₂) _ (topFan_glueFan hθ κ h₁ h₂)]
  have hd : shift y.index - shift x.index + (shift z.index - shift y.index) = shift z.index - shift x.index := by ring
  exact congrArg (topCoh hθ κ x.index z.index) (m₂_inc (T := tSU R θ N κ) hd h₁ h₂ _ u₁ u₂)

/-! ### Formality -/

include hθ in
/-- A product in the degree `g(k) - g(i)` of two elements of other degrees than `g(j) - g(i)`, `g(k) - g(j)` is `0`. -/
lemma m₂_top_eq_zero {i j k : Fin N} {p q : ℤ} (h : p + q = shift k - shift i) (hp : p ≠ shift j - shift i)
    (x : (tSU R θ N κ).HopTerm i j p) (y : (tSU R θ N κ).HopTerm j k q) : (tSU R θ N κ).m₂ h x y = 0 := by
  rcases lt_or_gt_of_ne hp with h1 | h1
  · rw [hop_top hθ κ (by omega) y, map_zero]
  · rw [hop_top hθ κ h1 x, map_zero, LinearMap.zero_apply]

/-- **Formality** (Corollary 2, the statement about the algebra).  The maps `Hop(i, j) → H⁰(Hop(i, j))`, `topCoh` in the
degree `g(j) - g(i)` and `0` in the other degrees, are a homomorphism of differential graded algebras (`m₁` and the
products of other degrees go to `0`, the units and the products `m₂` go to the units and the products) and a
quasi-isomorphism (they are surjective, the kernel in the degree `g(j) - g(i)` is the image of `m₁`, and in the other
degrees every cocycle is a coboundary). -/
theorem formality :
    (∀ (i j : Fin N) (y : (tSU R θ N κ).HopTerm i j (shift j - shift i - 1)),
      topCoh hθ κ i j ((tSU R θ N κ).hopD i j _ _ (sub_add_cancel _ 1) y) = 0) ∧
    (∀ (i j k : Fin N) (x : (tSU R θ N κ).HopTerm i j (shift j - shift i))
      (y : (tSU R θ N κ).HopTerm j k (shift k - shift j)),
      topCoh hθ κ i k ((tSU R θ N κ).m₂ (by ring) x y) = topCoh hθ κ i j x ≫ topCoh hθ κ j k y) ∧
    (∀ (i j k : Fin N) (p q : ℤ) (h : p + q = shift k - shift i), p ≠ shift j - shift i →
      ∀ (x : (tSU R θ N κ).HopTerm i j p) (y : (tSU R θ N κ).HopTerm j k q), (tSU R θ N κ).m₂ h x y = 0) ∧
    (∀ i j : Fin N, Function.Surjective (topCoh (R := R) hθ κ i j)) ∧
    (∀ (i j : Fin N) (x : (tSU R θ N κ).HopTerm i j (shift j - shift i)), topCoh hθ κ i j x = 0 →
      ∃ y, (tSU R θ N κ).hopD i j _ _ (sub_add_cancel _ 1) y = x) ∧
    (∀ (i j : Fin N) (p : ℤ), p ≠ shift j - shift i → ∀ x : (tSU R θ N κ).HopTerm i j p,
      (tSU R θ N κ).hopD i j p (p + 1) rfl x = 0 → ∃ y, (tSU R θ N κ).hopD i j _ _ (sub_add_cancel p 1) y = x) := by
  refine ⟨fun i j y => (topCoh_eq_zero hθ κ _).mpr (mem_cobnd _ _), fun i j k x y => rfl,
    fun i j k p q h hp x y => m₂_top_eq_zero hθ κ h hp x y, topCoh_surj hθ κ,
    fun i j x hx => (topCoh_eq_zero hθ κ x).mp hx, fun i j p hp x hx => ?_⟩
  obtain ⟨e⟩ := homology_shift (HopSU R hθ κ i j) (shift j - shift i) (p - (shift j - shift i)) p (by ring)
  obtain ⟨e'⟩ := cohIso (tSU_squareZero R hθ κ) i j p
  have h1 := (corollary2 R hθ κ i j).2.1 (p - (shift j - shift i)) (sub_ne_zero.mpr hp)
  have h2 : Subsingleton (((tSU R θ N κ).Hop (tSU_squareZero R hθ κ) i j).homology p) :=
    ModuleCat.subsingleton_of_isZero (h1.of_iso e.symm)
  have h3 : Subsingleton ((tSU R θ N κ).Coh i j p) := e'.symm.toEquiv.subsingleton
  exact (coh_eq_zero (T := tSU R θ N κ) (x := x) hx).mp (Subsingleton.elim _ _)

end

end Thimbles.Model
