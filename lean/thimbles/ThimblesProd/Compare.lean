-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.WebRep

/-!
# The algebra from the webs is the algebra `B` of the thimbles

* `webFunctor`: the functor from the category `Thim R N` of `ThimblesProj` (with the product (5.91)) to the category
  `SUCat` from the webs, which the representation `webRep` defines.
* `webFunctor_full`: every element of `Hop(i, j)` of degree `g(j) - g(i)` is a sum of products of arrows.
* `webFullyFaithful`: the functor is fully faithful.  A surjective map between two finitely generated modules that are
  isomorphic is injective; that they are isomorphic is `hop_cohomology` of `ThimblesModel`.
* `webAlgEquiv`: `B ≅ ⨁_{i, j} H⁰(Hop(i, j))` as algebras, where the right hand side has the product `m₂`.
-/

universe u

open CategoryTheory

namespace Thimbles.Model

open Theory ThimblesProj

section full
variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ)

/-- Inequalities between the positions of the vacua. -/
local macro "vac_omega" : tactic =>
  `(tactic| (simp only [Step, Up, cdeg, shift, len, Vac.index, Fin.lt_def] at *; (try split_ifs at *) <;> omega))

/-- **The functor from `Thim R N` to the category from the webs.** -/
noncomputable def webFunctor (R : Type u) [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ) :
    Thim R N ⥤ SUCat R hθ κ := (webRep R hθ κ).functor

instance : (webFunctor R hθ κ).Additive where
  map_add {_ _ f g} := map_add ((webRep R hθ κ).ext _ _) f g

instance : (webFunctor R hθ κ).Linear R where
  map_smul f c := map_smul ((webRep R hθ κ).ext _ _) c f

lemma arr_xc {i j : Fin N} (hs : Step i j) (hd : cdeg i j = shift j - shift i) {n : ℕ} (hn : n = len i j)
    (x : ⋀[R]^(len i j) (Fin N → R)) : arr hθ κ hs hd hn (xc hn.symm x) = arr hθ κ hs hd rfl x := by
  subst hn; rfl

/-- Every edge of the degree `g(j) - g(i)` is one of the arrows `v`, `a`, `b`. -/
lemma arr_mem (x y : Vac N) (hs : Step x.index y.index) (hd : cdeg x.index y.index = shift y.index - shift x.index)
    (r : ⋀[R]^(len x.index y.index) (Fin N → R)) :
    arr hθ κ hs hd rfl r ∈ LinearMap.range ((webRep R hθ κ).ext x y) := by
  have hE := (webRep R hθ κ).ext_isExt
  cases x with
  | lo j h =>
    cases y with
    | lo j' h' =>
      obtain rfl : j' = j + 1 := by vac_omega
      exact ⟨_, (hE.v j h h' (xc (by vac_omega) r)).trans (arr_xc hθ κ hs hd _ r)⟩
    | up k h1 h2 =>
      obtain rfl : k = j + 1 := by vac_omega
      exact ⟨_, (hE.a j h h2 (xc (by vac_omega) r)).trans (arr_xc hθ κ hs hd _ r)⟩
  | up k h1 h2 =>
    cases y with
    | lo j' h' =>
      obtain rfl : j' = k := by vac_omega
      obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
      exact ⟨_, (hE.b j h2 h' (xc (by vac_omega) r)).trans (arr_xc hθ κ hs hd _ r)⟩
    | up k' h1' h2' => exfalso; vac_omega

lemma coh_inc_pone {T : Theory R (Fin N)} (hθ : SmallAngle θ N) (hz : T.z = vac θ N) {i : Fin N} {p : ℤ} (hp : p = 0)
    (h : IsFan T.z i [] ∧ last i [] = i ∧ T.pathDeg i [] = p) (hx : inc h (T.pone i) ∈ T.cocyc i i p) :
    coh (inc h (T.pone i)) hx = oneCoh hθ hz i hp := by
  subst hp
  refine coh_congr (funext fun t => ?_) hx
  by_cases e : [] = t.1
  · have h1 : T.one i t = T.pathCast i e (T.pone i) := dite_eq_left e
    rw [h1]
    exact congr($(dite_eq_left (t := fun e => T.pathCast i e) (e := fun _ => 0) e) (T.pone i))
  · have h1 : T.one i t = 0 := dite_eq_right e
    rw [h1]
    exact inc_ne h _ fun e' => e e'.symm

/-- The class of `1 ∈ Hop(i, i)`. -/
lemma topCoh_one (i : Fin N) (h : IsFan (tSU R θ N κ).z i [] ∧ last i [] = i ∧
    (tSU R θ N κ).pathDeg i [] = shift i - shift i) (u : (tSU R θ N κ).path i []) :
    topCoh hθ κ i i (inc h u) = (show R from u) • 𝟙 (⟨i⟩ : SUCat R hθ κ) := by
  have h1 : u = (show R from u) • (tSU R θ N κ).pone i := (mul_one (M := R) _).symm
  have h2 : topCoh hθ κ i i (inc h ((tSU R θ N κ).pone i)) = 𝟙 (⟨i⟩ : SUCat R hθ κ) :=
    coh_inc_pone hθ rfl (sub_self _) h _
  refine (congrArg (fun u => topCoh hθ κ i i (inc h u)) h1).trans ?_
  rw [map_smul, map_smul, h2]

theorem inc_mem (t : List (Fin N)) : ∀ (x y : Vac N) (h : IsFan (tSU R θ N κ).z x.index t ∧ last x.index t = y.index ∧
    (tSU R θ N κ).pathDeg x.index t = shift y.index - shift x.index) (u : (tSU R θ N κ).path x.index t),
    topCoh hθ κ x.index y.index (inc h u) ∈ LinearMap.range ((webRep R hθ κ).ext x y) := by
  induction t with
  | nil =>
    intro x y h u
    obtain rfl : x = y := Vac.index_bijective.1 h.2.1
    rw [topCoh_one]
    exact Submodule.smul_mem _ _ ⟨𝟙 _, (webRep R hθ κ).ext_isExt.one x⟩
  | cons m t ih =>
    intro x y h u
    have hf := (isFan_iff' hθ).mp h.1
    have hs : Step x.index m := hf.1 m (by simp)
    have h1 := cdeg_le_shift hs
    rcases t with _ | ⟨m', t⟩
    · obtain rfl : m = y.index := h.2.1
      obtain ⟨r, rfl⟩ := (tSU R θ N κ).exists_pone _ _ u
      have hd : cdeg x.index y.index = shift y.index - shift x.index := (add_zero _).symm.trans h.2.2
      exact arr_mem hθ κ x y hs hd r
    · have hm : 2 * (m : ℕ) < N := by
        have : Up m m' := (List.pairwise_cons.mp hf.2).1 m' (by simp)
        unfold Up at this; omega
      obtain ⟨z, rfl⟩ := Vac.index_bijective.2 m
      have h2 := pathDeg_le (R := R) hθ κ h.1.tail
      have h3 : last z.index (m' :: t) = y.index := h.2.1
      have h4 : cdeg x.index z.index + (tSU R θ N κ).pathDeg z.index (m' :: t) = shift y.index - shift x.index := h.2.2
      rw [h3] at h2
      have hd : cdeg x.index z.index = shift z.index - shift x.index := by omega
      have h5 : IsFan (tSU R θ N κ).z z.index (m' :: t) ∧ last z.index (m' :: t) = y.index ∧
          (tSU R θ N κ).pathDeg z.index (m' :: t) = shift y.index - shift z.index := ⟨h.1.tail, h3, by omega⟩
      refine pcons_induction (motive := fun u => topCoh hθ κ x.index y.index (inc h u) ∈
        LinearMap.range ((webRep R hθ κ).ext x y)) (fun u u' e e' => ?_) (fun r w => ?_) u
      · rw [map_add, map_add]; exact Submodule.add_mem _ e e'
      · obtain ⟨f, hf'⟩ := arr_mem hθ κ x z hs hd r
        obtain ⟨g, hg⟩ := ih z y h5 w
        refine ⟨f ≫ g, ((webRep R hθ κ).ext_isExt.comp f g).trans ?_⟩
        rw [hf', hg]
        exact congrArg (topCoh hθ κ x.index y.index)
          (m₂_edge_lower (T := tSU R θ N κ) (by ring) hm (by simp) (edgeIdx hθ κ hs hd) h5 h r w)

/-- **The functor is full**: `Hop(i, j)` in degree `g(j) - g(i)` is generated by products of arrows. -/
theorem ext_surjective (x y : Vac N) : Function.Surjective ((webRep R hθ κ).ext x y) := by
  intro c
  obtain ⟨w, rfl⟩ := topCoh_surj hθ κ x.index y.index c
  exact hop_mem ((LinearMap.range ((webRep R hθ κ).ext x y)).comap (topCoh hθ κ x.index y.index))
    (fun t ht u => inc_mem hθ κ t x y ht u) w

/-! ### The functor is faithful -/

/-- A surjective map between modules that are isomorphic and finitely generated is injective. -/
lemma injective_of_surj {M A B : Type*} [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Finite R M] (p : M →ₗ[R] A) (hp : Function.Surjective p) (f : A →ₗ[R] B)
    (hf : Function.Surjective f) (e : B ≃ₗ[R] M) : Function.Injective f := by
  have h1 : Function.Injective (e.toLinearMap ∘ₗ f ∘ₗ p) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (e.surjective.comp (hf.comp hp))
  intro a a' h
  obtain ⟨m, rfl⟩ := hp a
  obtain ⟨m', rfl⟩ := hp a'
  rw [h1 (show e (f (p m)) = e (f (p m')) by rw [h])]

instance finite_lam (l : List ℕ) : Module.Finite R (LamN R N l) := by
  have h : ∀ l : List ℕ, Finite (WL N l) := by
    intro l
    induction l with
    | nil => exact inferInstanceAs (Finite Unit)
    | cons h t ih => exact inferInstanceAs (Finite ((Fin h ↪o Fin N) × WL N t))
  have := h l
  exact Module.Finite.of_basis (basisL N R l)

/-- The list of the finest factors of a path is the sequence `c` of table (1). -/
lemma table_of_path {x y : Vac N} (π : Path x y) (hne : x ≠ y) :
    Table N x.index y.index π.lst (shift y.index - shift x.index) := by
  suffices h : ∃ D, Table N x.index y.index π.lst D by
    obtain ⟨D, h⟩ := h
    rwa [h.eq_shift] at h
  cases π with
  | one => exact absurd rfl hne
  | step _ _ m h =>
    cases x with
    | lo j hj =>
      cases y with
      | lo j' hj' =>
        have h' : j + m = j' := h
        have h0 : j ≠ j' := fun e => hne (by subst e; rfl)
        have e : (Path.step (Vac.lo j hj) (Vac.lo j' hj') m h).lst = List.replicate (j' - j) 1 := by
          change [] ++ (List.replicate m 1 ++ []) = _
          rw [List.nil_append, List.append_nil, ← h', Nat.add_sub_cancel_left]
        rw [e]
        exact ⟨_, .a (i := (Vac.lo j hj).index) (j := (Vac.lo j' hj').index) (by vac_omega) hj'⟩
      | up k h1 h2 =>
        have h' : j + m = k - 1 := h
        have e : (Path.step (Vac.lo j hj) (Vac.up k h1 h2) m h).lst =
            List.replicate (k - j - 1) 1 ++ [N - 2 * k + 1] := by
          change [] ++ (List.replicate m 1 ++ [1 + (N - 2 * k)]) = _
          rw [List.nil_append, show m = k - j - 1 by omega, add_comm 1]
        rw [e]
        exact ⟨_, .c (i := (Vac.lo j hj).index) (j := (Vac.up k h1 h2).index) k h1 h2 hj rfl (by vac_omega)⟩
    | up k h1 h2 =>
      cases y with
      | lo j' hj' =>
        have h' : k + m = j' := h
        have e : (Path.step (Vac.up k h1 h2) (Vac.lo j' hj') m h).lst = 2 * k :: List.replicate (j' - k) 1 := by
          change [2 * k] ++ (List.replicate m 1 ++ []) = _
          rw [List.append_nil, ← h', Nat.add_sub_cancel_left]; rfl
        rw [e]
        exact ⟨_, .b (i := (Vac.up k h1 h2).index) (j := (Vac.lo j' hj').index) k h1 h2 rfl hj' (by vac_omega)⟩
      | up t h1' h2' =>
        have h' : k + m = t - 1 := h
        have e : (Path.step (Vac.up k h1 h2) (Vac.up t h1' h2') m h).lst =
            2 * k :: (List.replicate (t - k - 1) 1 ++ [N - 2 * t + 1]) := by
          change [2 * k] ++ (List.replicate m 1 ++ [1 + (N - 2 * t)]) = _
          rw [show m = t - k - 1 by omega, add_comm 1]; rfl
        rw [e]
        exact ⟨_, .d (i := (Vac.up k h1 h2).index) (j := (Vac.up t h1' h2').index) k t h1 (by omega) h2' rfl rfl⟩

/-- `Hom(i, j)` in the category from the webs, by `hop_cohomology`. -/
lemma hom_equiv_quo {x y : Vac N} (π : Path x y) (hne : x ≠ y) :
    Nonempty (((webRep R hθ κ).X x ⟶ (webRep R hθ κ).X y) ≃ₗ[R] Quo R N π.lst) := by
  obtain ⟨-, ⟨e⟩, -⟩ := hop_cohomology R hθ κ (table_of_path π hne)
  obtain ⟨e'⟩ := cohIso (tSU_squareZero R hθ κ) x.index y.index (shift y.index - shift x.index)
  exact ⟨e'.symm.trans e⟩

lemma hom_equiv_self (x : Vac N) :
    Nonempty (((webRep R hθ κ).X x ⟶ (webRep R hθ κ).X x) ≃ₗ[R] R) := by
  obtain ⟨e⟩ := hop_self R hθ κ x.index
  have key : ∀ p : ℤ, p = 0 → Nonempty ((tSU R θ N κ).Coh x.index x.index p ≃ₗ[R] R) := by
    rintro _ rfl
    obtain ⟨e'⟩ := cohIso (tSU_squareZero R hθ κ) x.index x.index 0
    obtain ⟨e₂⟩ := homology_iso e 0
    exact ⟨e'.symm.trans (e₂.trans (HomologicalComplex.singleObjHomologySelfIso _ 0 _)).toLinearEquiv⟩
  exact key _ (sub_self _)

lemma exists_smul_unitL (x : Vac N) (w : LamN R N (ThimblesProj.Path.refl x).lst) : ∃ r : R, w = r • unitL R x := by
  have key : ∀ w : LamN R N [], ∃ r : R, w = r • (nilE R N).symm 1 := fun w =>
    ⟨nilE R N w, by rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  cases x with
  | lo j h => exact key w
  | up k h1 h2 => exact key w

/-- **The functor is faithful.** -/
theorem ext_injective (x y : Vac N) : Function.Injective ((webRep R hθ κ).ext x y) := by
  have key : ∀ π : Path x y, Function.Surjective ((webRep R hθ κ).ext x y ∘ₗ cls (R := R) π) := by
    intro π c
    obtain ⟨f, rfl⟩ := ext_surjective hθ κ x y c
    rcases exists_cls f with rfl | ⟨π', u, rfl⟩
    · exact ⟨0, by rw [map_zero, map_zero]⟩
    · obtain rfl := Subsingleton.elim π π'
      exact ⟨u, rfl⟩
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  rcases exists_cls f with rfl | ⟨π, u, rfl⟩
  · rfl
  let F : Quo R N π.lst →ₗ[R] ((webRep R hθ κ).X x ⟶ (webRep R hθ κ).X y) :=
    (Rel R N π.lst).liftQ ((webRep R hθ κ).ext x y ∘ₗ cls (R := R) π) fun u hu => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, cls_rel π hu, map_zero]
  have hF : Function.Surjective F := fun c => by
    obtain ⟨u, rfl⟩ := key π c
    exact ⟨Submodule.Quotient.mk u, rfl⟩
  have hinj : Function.Injective F := by
    by_cases hne : x = y
    · subst hne
      obtain rfl := Subsingleton.elim (ThimblesProj.Path.refl x) π
      obtain ⟨e⟩ := hom_equiv_self (R := R) hθ κ x
      refine injective_of_surj (LinearMap.toSpanSingleton R (Quo R N (ThimblesProj.Path.refl x).lst)
        (Submodule.Quotient.mk (unitL R x))) (fun c => ?_) F hF e
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨r, rfl⟩ := exists_smul_unitL (R := R) x w
      exact ⟨r, rfl⟩
    · obtain ⟨e⟩ := hom_equiv_quo (R := R) hθ κ π hne
      exact injective_of_surj LinearMap.id Function.surjective_id F hF e
  have h1 : (Submodule.Quotient.mk u : Quo R N π.lst) = 0 := hinj (hf.trans (map_zero F).symm)
  exact cls_rel π ((Submodule.Quotient.mk_eq_zero _).mp h1)

/-- **Fully faithful**: `B(x, y) ≅ H⁰(Hop(x, y))` for all pairs of vacua, compatible with the products and units. -/
noncomputable def webFullyFaithful (R : Type u) [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ) :
    (webFunctor R hθ κ).FullyFaithful where
  preimage {x y} φ := (LinearEquiv.ofBijective ((webRep R hθ κ).ext x.vac y.vac)
    ⟨ext_injective hθ κ _ _, ext_surjective hθ κ _ _⟩).symm φ
  map_preimage {x y} φ := (LinearEquiv.ofBijective ((webRep R hθ κ).ext x.vac y.vac)
    ⟨ext_injective hθ κ _ _, ext_surjective hθ κ _ _⟩).apply_symm_apply φ
  preimage_map {x y} f := (LinearEquiv.ofBijective ((webRep R hθ κ).ext x.vac y.vac)
    ⟨ext_injective hθ κ _ _, ext_surjective hθ κ _ _⟩).symm_apply_apply f

end full

/-! ### The algebras -/

section algebra

/-- Renumbering the objects does not change the algebra. -/
noncomputable def Tot.reindex (R : Type u) [CommRing R] {C ι ι' : Type*} [Category C] [Preadditive C] [Linear R C]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (X : ι' → C) :
    Tot (fun i => X (e i)) ≃ₐ[R] Tot X :=
  (AlgEquiv.ofLinearEquiv
    { toFun := fun f i j => f (e i) (e j)
      invFun := fun f i j => eqToHom (congrArg X (e.apply_symm_apply i).symm) ≫ f (e.symm i) (e.symm j) ≫
        eqToHom (congrArg X (e.apply_symm_apply j))
      left_inv := fun f => Tot.ext fun i j => by
        have h : ∀ i' j' (hi : i = i') (hj : j = j'), eqToHom (congrArg X hi) ≫ f i' j' ≫ eqToHom (congrArg X hj.symm) =
            f i j := by rintro _ _ rfl rfl; simp
        exact h _ _ (e.apply_symm_apply i).symm (e.apply_symm_apply j).symm
      right_inv := fun f => Tot.ext fun i j => by
        have h : ∀ i' j' (hi : i' = i) (hj : j' = j), eqToHom (congrArg (fun i => X (e i)) hi.symm) ≫ f i' j' ≫
            eqToHom (congrArg (fun i => X (e i)) hj) = f i j := by rintro _ _ rfl rfl; simp
        exact h _ _ (e.symm_apply_apply i) (e.symm_apply_apply j)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    (fun f g => Tot.ext fun i k => (e.sum_comp fun j => f (e i) j ≫ g j (e k)).symm) :
      Tot X ≃ₐ[R] Tot fun i => X (e i)).symm

/-- **The algebra of the thimbles from the webs**: `⨁_{i, j} H⁰(Hop(i, j))`, all pairs of vacua `i`, `j`, `H⁰` after the
shift by `g`, with the product `m₂` from the half-plane webs with two boundary vertices. -/
abbrev WebAlg (R : Type u) [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ) : Type _ :=
  Tot fun i : Fin N => (⟨i⟩ : SUCat R hθ κ)

/-- **The algebra from the webs is the algebra `B` with the product (5.91).** -/
noncomputable def webAlgEquiv (R : Type u) [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ) :
    BAlg R N ≃ₐ[R] WebAlg R hθ κ :=
  (Tot.mapEquiv R (webFunctor R hθ κ) (webFullyFaithful R hθ κ) _).trans
    (Tot.reindex R (Equiv.ofBijective _ (Vac.index_bijective (N := N))) fun i => (⟨i⟩ : SUCat R hθ κ))

/-- **From the webs to `ℙ^(N-1)`**, with the first part of Theorem 2: the algebra of the thimbles from the webs is
`⨁ Hom(E_x, E_y)`, the homomorphisms of degree `0` of graded modules. -/
noncomputable def webHomAlgEquiv (R : Type u) [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (κ : ℤˣ) :
    WebAlg R hθ κ ≃ₐ[R] HomAlg R N :=
  (webAlgEquiv R hθ κ).symm.trans (algEquiv R N)

end algebra

end Thimbles.Model
