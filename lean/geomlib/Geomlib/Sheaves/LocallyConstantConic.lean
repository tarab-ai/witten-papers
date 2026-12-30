/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.AdaptedCover
import Geomlib.Sheaves.OpenRestriction

/-!
# Locally constant sheaves are conic

A locally constant sheaf on `X` is conic for every cone in `X`, and so for every conic covering. No
condition on the dimension of the stalks is needed. The reason is that a locally constant sheaf `L`
on `B × (0, 1]` is the inverse image of a sheaf on `B`, for every topological space `B`. A section
near a point of the ray `{b} × (0, 1]` extends along the ray in exactly one way, and over a compact
part of the ray it extends to a common neighborhood of `b`. The extensions agree where they are
defined, and so one neighborhood of `b` is enough for the whole ray.

## Main definitions

* `ModuleSheaf.IsLocallyConstant`: locally constant sheaves, with stalks of any dimension.

## Main results

* `ModuleSheaf.isLocalSystem_iff`: the local systems are the locally constant sheaves with stalks of
  finite dimension.
* `TopologicalCone.isConic_of_isLocallyConstant`, `ConicCover.isConic_of_isLocallyConstant`: locally
  constant sheaves are conic.
* `ConicCover.isConicComplex_of_isLocallyConstant`: the version for bounded complexes.
* `ConicCover.IsAdapted.of_isLocalSystem`: on a connected space every conic covering is adapted to
  complexes whose homology sheaves are local systems.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology

universe w v u

namespace ModuleSheaf

variable {k : Type u} [Field k] {X Y : TopCat.{u}}

/-! ### Locally constant sheaves -/

/-- **Locally constant sheaves**: every point has a neighborhood `U` on which the sheaf is constant.
Nothing is said on the dimension of the stalks. -/
def IsLocallyConstant (F : ModuleSheaf k X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ V : ModuleCat.{u} k,
    Nonempty ((pullback k (openIncl U)).obj F ≅ (const k (TopCat.of U)).obj V)

/-- A sheaf is a local system if and only if it is locally constant and its stalks have finite
dimension. -/
theorem isLocalSystem_iff {F : ModuleSheaf k X} : IsLocalSystem F ↔
    IsLocallyConstant F ∧ ∀ x, Module.Finite k ((stalk k x).obj F) := by
  refine ⟨fun h => ⟨fun x => ?_, h.finite_stalk⟩, fun ⟨h, h'⟩ x => ?_⟩
  · obtain ⟨U, hx, V, -, e⟩ := h x
    exact ⟨U, hx, V, e⟩
  · obtain ⟨U, hx, V, ⟨e⟩⟩ := h x
    refine ⟨U, hx, V, ?_, ⟨e⟩⟩
    let y : TopCat.of U := ⟨x, hx⟩
    let e' : (stalk k x).obj F ≅ V := ((pullbackStalkIso k (openIncl U) y).app F).symm ≪≫
      (stalk k (X := TopCat.of U) y).mapIso e ≪≫ (constStalkIso k (X := TopCat.of U) y).app V
    have := h' x
    exact Module.Finite.equiv e'.toLinearEquiv

namespace IsLocallyConstant

variable {F G : ModuleSheaf k X}

/-- A sheaf that is isomorphic to a locally constant sheaf is locally constant. -/
theorem of_iso (hF : IsLocallyConstant F) (e : F ≅ G) : IsLocallyConstant G := fun x => by
  obtain ⟨U, hx, V, ⟨e'⟩⟩ := hF x
  exact ⟨U, hx, V, ⟨(ModuleSheaf.pullback k (openIncl U)).mapIso e.symm ≪≫ e'⟩⟩

/-- Constant sheaves are locally constant. -/
theorem _root_.ModuleSheaf.isLocallyConstant_const (V : ModuleCat.{u} k) :
    IsLocallyConstant ((const k X).obj V) := fun _ =>
  ⟨⊤, trivial, V, ⟨(constPullbackIso k _).app V⟩⟩

/-- The inverse image of a locally constant sheaf is locally constant. -/
theorem pullback {F : ModuleSheaf k Y} (hF : IsLocallyConstant F) (f : X ⟶ Y) :
    IsLocallyConstant ((ModuleSheaf.pullback k f).obj F) := fun x => by
  obtain ⟨U, hx, V, ⟨e⟩⟩ := hF (f x)
  let W := (Opens.map f).obj U
  let g : TopCat.of W ⟶ TopCat.of U := TopCat.ofHom ⟨fun w => ⟨f w, w.2⟩, by fun_prop⟩
  exact ⟨W, hx, V, ⟨((pullbackComp k (openIncl W) f).app F).symm ≪≫
    (pullbackComp k g (openIncl U)).app F ≪≫ (ModuleSheaf.pullback k g).mapIso e ≪≫
      (constPullbackIso k g).app V⟩⟩

/-- Every point has a neighborhood `U` with a family of sections on `U` whose germs are, at each
point of `U`, all elements of the stalk, without repetition. -/
private theorem exists_frame (hF : IsLocallyConstant F) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ (V : Type u) (c : V → F.obj.obj (op U)), ∀ y (hy : y ∈ U),
      Function.Bijective fun v => F.presheaf.germ U y hy (c v) := by
  obtain ⟨U, hx, V, ⟨e⟩⟩ := hF x
  let j := openIncl U
  let W := (Opens.map j).obj U
  let C := (const k (TopCat.of U)).obj V
  let Φ : F ⟶ (pushforward k j).obj C := (adj k j).unit.app F ≫ (pushforward k j).map e.hom
  -- `Φ` is an isomorphism on the stalks at the points of `U`
  have hΦ (y : X) (hy : y ∈ U) : IsIso ((stalk k y).map Φ) := by
    refine (isIso_stalk_pullback_map_iff j ⟨y, hy⟩ Φ).1 ?_
    have h1 : IsIso ((adj k j).counit.app C) :=
      isIso_counit_app_of_isInducing (isOpenEmbedding_openIncl U).isInducing C
    have h2 : (ModuleSheaf.pullback k j).map Φ ≫ (adj k j).counit.app C = e.hom := by
      simp [Φ]
    have h3 : IsIso ((ModuleSheaf.pullback k j).map Φ ≫ (adj k j).counit.app C) :=
      h2 ▸ inferInstance
    have h4 := IsIso.of_isIso_comp_right ((ModuleSheaf.pullback k j).map Φ)
      ((adj k j).counit.app C)
    infer_instance
  have hΦ' : Function.Surjective (Φ.hom.app (op U)) :=
    (TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective Φ U fun y hy =>
      (ConcreteCategory.isIso_iff_bijective _).1 (hΦ y hy)).surjective
  -- the sections that correspond to the constant sections
  choose c hc using fun v : V => hΦ' (C.obj.map (homOfLE le_top : W ⟶ ⊤).op
    (constSection V (TopCat.of U) v))
  refine ⟨U, hx, V, c, fun y hy => ?_⟩
  let z : TopCat.of U := ⟨y, hy⟩
  let β : (stalk k y).obj F ≅ (stalk k z).obj C :=
    ((pullbackStalkIso k j z).app F).symm ≪≫ (stalk k z).mapIso e
  have h1 (s : F.obj.obj (op U)) : β.hom (F.presheaf.germ U y hy s) =
      C.presheaf.germ W z hy (Φ.hom.app (op U) s) := by
    refine (congrArg ((stalk k z).map e.hom)
      (ConcreteCategory.congr_hom (germ_pullbackStalkIso_inv k j z F hy) s)).trans ?_
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply W z hy e.hom.hom _
  have h2 : (β.hom : (stalk k y).obj F → (stalk k z).obj C) ∘
      (fun v => F.presheaf.germ U y hy (c v)) =
      fun v => C.presheaf.germ ⊤ z trivial (constSection V (TopCat.of U) v) := funext fun v => by
    refine (h1 (c v)).trans ?_
    rw [hc]
    exact TopCat.Presheaf.germ_res_apply _ _ z hy _
  refine (Function.Bijective.of_comp_iff' ((ConcreteCategory.isIso_iff_bijective β.hom).1
    inferInstance) _).1 ?_
  rw [h2]
  exact bijective_constSection_germ V z

end IsLocallyConstant

/-! ### Sections -/

/-- Sections that agree on the intersections are the restrictions of one section. -/
private theorem exists_glue (F : ModuleSheaf k X) {ι : Type*} (U : ι → Opens X)
    (s : ∀ i, F.obj.obj (op (U i))) (h : ∀ i j y (hi : y ∈ U i) (hj : y ∈ U j),
      F.presheaf.germ (U i) y hi (s i) = F.presheaf.germ (U j) y hj (s j)) {V : Opens X}
    (hV : ∀ y, y ∈ V ↔ ∃ i, y ∈ U i) : ∃ t : F.obj.obj (op V), ∀ i y (hy : y ∈ U i) (hy' : y ∈ V),
      F.presheaf.germ V y hy' t = F.presheaf.germ (U i) y hy (s i) := by
  have hUV (i : ι) : U i ≤ V := fun y hy => (hV y).2 ⟨i, hy⟩
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' F U V (fun i => homOfLE (hUV i))
    (fun y hy => Opens.mem_iSup.2 ((hV y).1 hy)) s fun i j => by
      refine TopCat.Presheaf.section_ext F _ _ _ fun y hy => ?_
      exact (TopCat.Presheaf.germ_res_apply _ _ y hy _).trans
        ((h i j y hy.1 hy.2).trans (TopCat.Presheaf.germ_res_apply _ _ y hy _).symm)
  refine ⟨t, fun i y hy hy' => ?_⟩
  rw [← ht i]
  exact (TopCat.Presheaf.germ_res_apply _ (homOfLE (hUV i)) y hy t).symm

/-- The set where two sections agree is open. -/
private theorem isOpen_agree (F : ModuleSheaf k X) {U U' : Opens X} (s : F.obj.obj (op U))
    (s' : F.obj.obj (op U')) : IsOpen {y : X | ∃ (h : y ∈ U) (h' : y ∈ U'),
      F.presheaf.germ U y h s = F.presheaf.germ U' y h' s'} := by
  refine isOpen_iff_forall_mem_open.2 fun y ⟨h, h', hy⟩ => ?_
  obtain ⟨W, hyW, i, i', hW⟩ := F.presheaf.germ_eq y h h' s s' hy
  refine ⟨W, fun z hz => ⟨i.le hz, i'.le hz, ?_⟩, W.isOpen, hyW⟩
  rw [← TopCat.Presheaf.germ_res_apply _ i z hz, ← TopCat.Presheaf.germ_res_apply _ i' z hz]
  exact congrArg _ hW

/-- Two sections of a locally constant sheaf that agree at one point of the connected set `T` agree
on `T`. -/
private theorem IsLocallyConstant.germ_eq {F : ModuleSheaf k X} (hF : IsLocallyConstant F)
    {U U' : Opens X} (s : F.obj.obj (op U)) (s' : F.obj.obj (op U')) {T : Set X}
    (hT : IsPreconnected T) (hU : T ⊆ U) (hU' : T ⊆ U') {x : X} (hx : x ∈ T)
    (h : F.presheaf.germ U x (hU hx) s = F.presheaf.germ U' x (hU' hx) s') {y : X} (hy : y ∈ T) :
    F.presheaf.germ U y (hU hy) s = F.presheaf.germ U' y (hU' hy) s' := by
  let A : Set X := {y | ∃ (h : y ∈ U) (h' : y ∈ U'),
    F.presheaf.germ U y h s = F.presheaf.germ U' y h' s'}
  let B : Set X := {y | ∃ (h : y ∈ U) (h' : y ∈ U'),
    F.presheaf.germ U y h s ≠ F.presheaf.germ U' y h' s'}
  have hB : IsOpen B := by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨h, h', hy⟩ => ?_
    obtain ⟨W, hyW, V, c, hc⟩ := hF.exists_frame y
    obtain ⟨v, hv⟩ := (hc y hyW).surjective (F.presheaf.germ U y h s)
    obtain ⟨v', hv'⟩ := (hc y hyW).surjective (F.presheaf.germ U' y h' s')
    refine ⟨_, ?_, (isOpen_agree F (c v) s).inter (isOpen_agree F (c v') s'),
      ⟨hyW, h, hv⟩, ⟨hyW, h', hv'⟩⟩
    rintro z ⟨⟨hzW, hz, h1⟩, _, hz', h2⟩
    refine ⟨hz, hz', fun h3 => hy ?_⟩
    have h4 : v = v' := (hc z hzW).injective (h1.trans (h3.trans h2.symm))
    exact hv.symm.trans ((congrArg (fun v => F.presheaf.germ W y hyW (c v)) h4).trans hv')
  have h1 : T ⊆ A := hT.subset_left_of_subset_union (isOpen_agree F s s') hB
    (Set.disjoint_left.2 fun y ⟨_, _, h⟩ ⟨_, _, h'⟩ => h' h)
    (fun y hy => (em _).imp (fun h => ⟨hU hy, hU' hy, h⟩) fun h => ⟨hU hy, hU' hy, h⟩)
    ⟨x, hx, hU hx, hU' hx, h⟩
  exact (h1 hy).2.2

/-! ### Sheaves on the product with an interval -/

section Ray

/-- The interval `(0, 1]`. -/
private abbrev J : Type := Set.Ioc (0 : ℝ) 1

private theorem isPreconnected_of_ordConnected {O : Set J} (hO : O.OrdConnected) :
    _root_.IsPreconnected O := by
  refine (IsInducing.subtypeVal.isPreconnected_image).1 (Set.OrdConnected.isPreconnected ⟨?_⟩)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ c hc
  exact ⟨⟨c, a.2.1.trans_le hc.1, hc.2.trans b.2.2⟩, hO.out ha hb hc, rfl⟩

private theorem ordConnected_union {O O' : Set J} (hO : O.OrdConnected) (hO' : O'.OrdConnected)
    {t : J} (ht : t ∈ O) (ht' : t ∈ O') : (O ∪ O').OrdConnected :=
  ((isPreconnected_of_ordConnected hO).union t ht ht'
    (isPreconnected_of_ordConnected hO')).ordConnected

/-- Every neighborhood of `t` contains an open interval that contains `t`. -/
private theorem exists_ordConnected {t : J} {N : Set J} (hN : N ∈ 𝓝 t) :
    ∃ O ⊆ N, IsOpen O ∧ O.OrdConnected ∧ t ∈ O := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨_, h, Metric.isOpen_ball, ⟨fun a ha b hb c hc => ?_⟩, Metric.mem_ball_self hε⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ha hb ⊢
  have h1 : (a : ℝ) ≤ c := hc.1
  have h2 : (c : ℝ) ≤ b := hc.2
  exact ⟨by linarith, by linarith⟩

variable {B : Type u} [TopologicalSpace B]

/-- The set `W × O`. -/
private def box (W : Opens B) (O : Opens J) : Opens (TopCat.of (B × J)) :=
  ⟨(W : Set B) ×ˢ (O : Set J), W.isOpen.prod O.isOpen⟩

private theorem mem_box {W : Opens B} {O : Opens J} {b : B} {t : J} :
    ((b, t) : B × J) ∈ box W O ↔ b ∈ W ∧ t ∈ O := Iff.rfl

private theorem exists_box {U : Opens (TopCat.of (B × J))} {b : B} {t : J}
    (h : ((b, t) : B × J) ∈ U) : ∃ (W : Opens B) (O : Opens J), box W O ≤ U ∧ b ∈ W ∧ t ∈ O ∧
      (O : Set J).OrdConnected := by
  obtain ⟨W, hW, N, hN, h1⟩ := mem_nhds_prod_iff.1 (U.isOpen.mem_nhds h)
  obtain ⟨W', h2, hW', hb⟩ := mem_nhds_iff.1 hW
  obtain ⟨O, h3, hO, hO', ht⟩ := exists_ordConnected hN
  exact ⟨⟨W', hW'⟩, ⟨O, hO⟩, fun p hp => h1 ⟨h2 hp.1, h3 hp.2⟩, hb, ht, hO'⟩

variable {L : ModuleSheaf k (TopCat.of (B × J))} (hL : IsLocallyConstant L)

include hL in
/-- Two sections that agree at `(b, t)` agree on `{b} × T`, for an interval `T` that contains
`t`. -/
private theorem germ_eq_ray {U U' : Opens (TopCat.of (B × J))} (s : L.obj.obj (op U))
    (s' : L.obj.obj (op U')) {b : B} {T : Set J} (hT : T.OrdConnected)
    (hU : ∀ t ∈ T, ((b, t) : B × J) ∈ U) (hU' : ∀ t ∈ T, ((b, t) : B × J) ∈ U') {t : J} (ht : t ∈ T)
    (h : L.presheaf.germ U (b, t) (hU t ht) s = L.presheaf.germ U' (b, t) (hU' t ht) s') {t' : J}
    (ht' : t' ∈ T) :
    L.presheaf.germ U (b, t') (hU t' ht') s = L.presheaf.germ U' (b, t') (hU' t' ht') s' := by
  have h1 : _root_.IsPreconnected (Prod.mk b '' T : Set (TopCat.of (B × J))) :=
    (isPreconnected_of_ordConnected hT).image _ (by fun_prop)
  exact hL.germ_eq s s' h1 (Set.image_subset_iff.2 hU) (Set.image_subset_iff.2 hU')
    (x := ((b, t) : B × J)) ⟨t, ht, rfl⟩ h ⟨t', ht', rfl⟩

/-- The set of the points `b` such that two sections agree at `(b, t)` is open. -/
private theorem isOpen_agree_ray (L : ModuleSheaf k (TopCat.of (B × J)))
    {U U' : Opens (TopCat.of (B × J))} (s : L.obj.obj (op U)) (s' : L.obj.obj (op U')) (t : J) :
    IsOpen {b : B | ∃ (h : ((b, t) : B × J) ∈ U) (h' : ((b, t) : B × J) ∈ U'),
      L.presheaf.germ U (b, t) h s = L.presheaf.germ U' (b, t) h' s'} :=
  (isOpen_agree L s s').preimage (f := fun b : B => ((b, t) : TopCat.of (B × J))) (by fun_prop)

include hL in
/-- **Extension along a ray**: every element of the stalk at `(b, t₀)` is the germ of a section on a
set `W × O`, where `O` is an open interval that contains `t₀` and a given point `t`. -/
private theorem exists_section_box (b : B) (t₀ : J)
    (g : L.presheaf.stalk ((b, t₀) : B × J)) (t : J) :
    ∃ (W : Opens B) (O : Opens J) (hb : b ∈ W) (h₀ : t₀ ∈ O), t ∈ O ∧ (O : Set J).OrdConnected ∧
      ∃ s : L.obj.obj (op (box W O)), L.presheaf.germ (box W O) (b, t₀) ⟨hb, h₀⟩ s = g := by
  let S : Set J := {t | ∃ (W : Opens B) (O : Opens J) (hb : b ∈ W) (h₀ : t₀ ∈ O), t ∈ O ∧
    (O : Set J).OrdConnected ∧
      ∃ s : L.obj.obj (op (box W O)), L.presheaf.germ (box W O) (b, t₀) ⟨hb, h₀⟩ s = g}
  have h0 : t₀ ∈ S := by
    obtain ⟨U, hU, s, hs⟩ := L.presheaf.exists_germ_eq g
    obtain ⟨W, O, hWO, hb, ht, hO⟩ := exists_box hU
    refine ⟨W, O, hb, ht, ht, hO, L.obj.map (homOfLE hWO).op s, ?_⟩
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans hs
  have hS : IsClopen S := by
    refine ⟨isClosed_of_closure_subset fun t ht => ?_, isOpen_iff_forall_mem_open.2 ?_⟩
    · obtain ⟨U₁, hU₁, V, c, hc⟩ := hL.exists_frame ((b, t) : B × J)
      obtain ⟨W₁, O₁, hWO₁, hb₁, ht₁, hO₁⟩ := exists_box hU₁
      obtain ⟨t', ht', W, O, hb, h₀, htO, hO, s, hs⟩ :=
        mem_closure_iff.1 ht (O₁ : Set J) O₁.isOpen ht₁
      -- near `(b, t')` the section `s` is one of the sections `c v`
      obtain ⟨v, hv⟩ := (hc (b, t') (hWO₁ ⟨hb₁, ht'⟩)).surjective
        (L.presheaf.germ (box W O) (b, t') ⟨hb, htO⟩ s)
      let W₂ : Opens B := ⟨_, isOpen_agree_ray L s (c v) t'⟩ ⊓ W₁
      have hbW₂ : b ∈ W₂ := ⟨⟨⟨hb, htO⟩, hWO₁ ⟨hb₁, ht'⟩, hv.symm⟩, hb₁⟩
      have h1 : box W₂ O ≤ box W O := fun p hp => ⟨hp.1.1.1.1, hp.2⟩
      have h2 : box W₂ O₁ ≤ U₁ := fun p hp => hWO₁ ⟨hp.1.2, hp.2⟩
      -- the sections `s` and `c v` agree on the intersection
      have h3 {b' : B} {t'' : J} (hb' : b' ∈ W₂) (ht : t'' ∈ O) (ht₁ : t'' ∈ O₁) :
          L.presheaf.germ (box W O) (b', t'') (h1 ⟨hb', ht⟩) s =
            L.presheaf.germ U₁ (b', t'') (h2 ⟨hb', ht₁⟩) (c v) :=
        germ_eq_ray hL s (c v) (hO.inter hO₁) (fun _ h => h1 ⟨hb', h.1⟩)
          (fun _ h => h2 ⟨hb', h.2⟩) ⟨htO, ht'⟩ hb'.1.2.2 ⟨ht, ht₁⟩
      let U : Bool → Opens (TopCat.of (B × J)) := fun i => cond i (box W₂ O) (box W₂ O₁)
      let σ : ∀ i, L.obj.obj (op (U i))
        | true => L.obj.map (homOfLE h1).op s
        | false => L.obj.map (homOfLE h2).op (c v)
      obtain ⟨r, hr⟩ := exists_glue L U σ (V := box W₂ (O ⊔ O₁)) (by
        rintro (_ | _) (_ | _) ⟨b', t''⟩ hi hj
        · rfl
        · refine (TopCat.Presheaf.germ_res_apply _ (homOfLE h2) _ hi _).trans (Eq.trans ?_
            (TopCat.Presheaf.germ_res_apply _ (homOfLE h1) _ hj _).symm)
          exact (h3 hi.1 hj.2 hi.2).symm
        · refine (TopCat.Presheaf.germ_res_apply _ (homOfLE h1) _ hi _).trans (Eq.trans ?_
            (TopCat.Presheaf.germ_res_apply _ (homOfLE h2) _ hj _).symm)
          exact h3 hi.1 hi.2 hj.2
        · rfl) fun p => ⟨fun hp => hp.2.elim (fun h => ⟨true, hp.1, h⟩) fun h => ⟨false, hp.1, h⟩,
          fun ⟨i, hi⟩ => by cases i; exacts [⟨hi.1, .inr hi.2⟩, ⟨hi.1, .inl hi.2⟩]⟩
      refine ⟨W₂, O ⊔ O₁, hbW₂, .inl h₀, .inr ht₁, ordConnected_union hO hO₁ htO ht', r, ?_⟩
      refine (hr true (b, t₀) ⟨hbW₂, h₀⟩ _).trans ?_
      exact (TopCat.Presheaf.germ_res_apply _ (homOfLE h1) _ _ _).trans hs
    · rintro t ⟨W, O, hb, h₀, ht, hO, s, hs⟩
      exact ⟨O, fun t' ht' => ⟨W, O, hb, h₀, ht', hO, s, hs⟩, O.isOpen, ht⟩
  have : PreconnectedSpace J := ⟨isPreconnected_of_ordConnected Set.ordConnected_univ⟩
  have h1 : t ∈ S := by
    rw [hS.eq_univ ⟨t₀, h0⟩]
    trivial
  exact h1

include hL in
/-- **Extension along all rays near** `b`: every element of the stalk at `(b, t₀)` is the germ of a
section on `W × (0, 1]`, for a neighborhood `W` of `b`. -/
private theorem exists_section_ray (b : B) (t₀ : J) (g : L.presheaf.stalk ((b, t₀) : B × J)) :
    ∃ (W : Opens B) (hb : b ∈ W) (s : L.obj.obj (op (box W ⊤))),
      L.presheaf.germ (box W ⊤) (b, t₀) ⟨hb, trivial⟩ s = g := by
  obtain ⟨W, O, hb, h₀, -, hO, s, hs⟩ := exists_section_box hL b t₀ g t₀
  -- the extensions of the germs of `s` at the points `(b', t₀)`
  choose W' O' hb' h₀' ht' hO' r hr using fun i : W × J =>
    exists_section_box hL i.1 t₀ (L.presheaf.germ (box W O) (i.1, t₀) ⟨i.1.2, h₀⟩ s) i.2
  let N (i : W × J) : Opens B := ⟨_, isOpen_agree_ray L (r i) s t₀⟩
  have hN {i : W × J} {b' : B} (h : b' ∈ N i) : b' ∈ W' i ∧ b' ∈ W :=
    ⟨h.1.1, h.2.1.1⟩
  have h1 (i : W × J) : box (N i) (O' i) ≤ box (W' i) (O' i) := fun p hp => ⟨(hN hp.1).1, hp.2⟩
  obtain ⟨q, hq⟩ := exists_glue L (fun i => box (N i) (O' i))
    (fun i => L.obj.map (homOfLE (h1 i)).op (r i)) (V := box W ⊤) (by
      rintro i j ⟨b', t⟩ hi hj
      refine (TopCat.Presheaf.germ_res_apply _ (homOfLE (h1 i)) _ hi _).trans (Eq.trans ?_
        (TopCat.Presheaf.germ_res_apply _ (homOfLE (h1 j)) _ hj _).symm)
      exact germ_eq_ray hL (r i) (r j) ((hO' i).inter (hO' j)) (fun _ h => h1 i ⟨hi.1, h.1⟩)
        (fun _ h => h1 j ⟨hj.1, h.2⟩) ⟨h₀' i, h₀' j⟩ (hi.1.2.2.trans hj.1.2.2.symm) ⟨hi.2, hj.2⟩)
    fun p => ⟨fun hp => ⟨(⟨p.1, hp.1⟩, p.2), ⟨⟨hb' _, h₀' _⟩, ⟨hp.1, h₀⟩, hr _⟩, ht' _⟩,
      fun ⟨i, hi⟩ => ⟨(hN hi.1).2, trivial⟩⟩
  refine ⟨W, hb, q, ?_⟩
  let i : W × J := (⟨b, hb⟩, t₀)
  have hbi : b ∈ N i := ⟨⟨hb' i, h₀' i⟩, ⟨hb, h₀⟩, hr i⟩
  refine (hq i (b, t₀) ⟨hbi, h₀' i⟩ _).trans ?_
  exact ((TopCat.Presheaf.germ_res_apply _ (homOfLE (h1 i)) _ _ _).trans (hr i)).trans hs

variable (B) in
/-- The projection of `B × (0, 1]` to `B`. -/
private abbrev proj : TopCat.of (B × J) ⟶ TopCat.of B := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

include hL in
/-- A locally constant sheaf on `B × (0, 1]` is the inverse image of its direct image on `B`. -/
private theorem isIso_counit_proj : IsIso ((adj k (proj B)).counit.app L) := by
  refine (isIso_iff_stalk _).2 fun ⟨b, t⟩ => ?_
  let β := L.presheaf.stalkPushforward (ModuleCat.{u} k) (proj B) ((b, t) : B × J)
  have hβ (U : Opens (TopCat.of B)) (hU : b ∈ U)
      (s : L.obj.obj (op ((Opens.map (proj B)).obj U))) :
      β (((pushforward k (proj B)).obj L).presheaf.germ U b hU s) =
        L.presheaf.germ ((Opens.map (proj B)).obj U) (b, t) hU s :=
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ _ (proj B) L.presheaf U ((b, t) : B × J) hU) s
  have h1 : IsIso β := by
    refine (ConcreteCategory.isIso_iff_bijective β).2 ⟨?_, fun g => ?_⟩
    · refine (injective_iff_map_eq_zero β.hom).2 fun u hu => ?_
      obtain ⟨U, hU, s, rfl⟩ := ((pushforward k (proj B)).obj L).presheaf.exists_germ_eq u
      replace hu : L.presheaf.germ ((Opens.map (proj B)).obj U) (b, t) hU s = 0 :=
        (hβ U hU s).symm.trans hu
      -- the section is zero on the rays through the points near `b`
      let W : Opens (TopCat.of B) :=
        ⟨_, isOpen_agree_ray L s (0 : L.obj.obj (op ((Opens.map (proj B)).obj U))) t⟩
      have hW : W ≤ U := fun b' hb' => hb'.1
      have hbW : b ∈ W := ⟨hU, hU, hu.trans (map_zero _).symm⟩
      have h0 : ((pushforward k (proj B)).obj L).obj.map (homOfLE hW).op s = 0 := by
        refine TopCat.Presheaf.section_ext L ((Opens.map (proj B)).obj W) _ _ fun ⟨b', t'⟩ hb' => ?_
        refine (TopCat.Presheaf.germ_res_apply L.presheaf
          ((Opens.map (proj B)).map (homOfLE hW)) _ hb' s).trans ?_
        refine Eq.trans ?_ (map_zero _).symm
        exact (germ_eq_ray hL s (0 : L.obj.obj (op ((Opens.map (proj B)).obj U)))
          (T := Set.univ) Set.ordConnected_univ (fun _ _ => hW hb') (fun _ _ => hW hb') trivial
          hb'.2.2 trivial).trans (map_zero _)
      refine (TopCat.Presheaf.germ_res_apply ((pushforward k (proj B)).obj L).presheaf
        (homOfLE hW) b hbW s).symm.trans ?_
      exact (congrArg _ h0).trans (map_zero _)
    · obtain ⟨W, hb, s, hs⟩ := exists_section_ray hL b t g
      have hW : (Opens.map (proj B)).obj W ≤ box W ⊤ := fun p hp => ⟨hp, trivial⟩
      refine ⟨((pushforward k (proj B)).obj L).presheaf.germ W b hb
        (L.obj.map (homOfLE hW).op s), (hβ W hb _).trans ?_⟩
      exact (TopCat.Presheaf.germ_res_apply _ (homOfLE hW) _ _ _).trans hs
  have h2 : IsIso ((pullbackStalkIso k (proj B) ((b, t) : B × J)).inv.app
      ((pushforward k (proj B)).obj L) ≫ (stalk k _).map ((adj k (proj B)).counit.app L)) := by
    rw [pullbackStalkIso_inv_comp_stalk_counit]
    exact h1
  exact IsIso.of_isIso_comp_left ((pullbackStalkIso k (proj B) ((b, t) : B × J)).inv.app
    ((pushforward k (proj B)).obj L)) _

end Ray

end ModuleSheaf

namespace TopologicalCone

variable {k : Type u} [Field k] {X : TopCat.{u}} (A : TopologicalCone X)

/-- **A locally constant sheaf is conic for every cone.** -/
theorem isConic_of_isLocallyConstant {F : ModuleSheaf k X} (hF : F.IsLocallyConstant) :
    A.isConic k F :=
  have : IsIso ((ModuleSheaf.adj k A.rayProj).counit.app
      ((ModuleSheaf.pullback k A.rayHom).obj F)) :=
    ModuleSheaf.isIso_counit_proj (hF.pullback A.rayHom)
  ⟨_, ⟨(asIso ((ModuleSheaf.adj k A.rayProj).counit.app _)).symm⟩⟩

end TopologicalCone

namespace ConicCover

variable {k : Type u} [Field k] {X : TopCat.{u}} {N : Type v} [PartialOrder N] (C : ConicCover N X)

/-- **A locally constant sheaf is conic for every conic covering.** -/
theorem isConic_of_isLocallyConstant {F : ModuleSheaf k X} (hF : F.IsLocallyConstant) :
    C.isConic k F :=
  fun I => (C.cone I).isConic_of_isLocallyConstant hF

/-- **A bounded complex with locally constant homology sheaves is conic for every conic covering.**
-/
theorem isConicComplex_of_isLocallyConstant [HasDerivedCategory.{w} (ModuleSheaf k X)]
    {K : DerivedCategory (ModuleSheaf k X)} (hK : DerivedCategory.TStructure.t.bounded K)
    (h : ∀ n, ((DerivedCategory.homologyFunctor (ModuleSheaf k X) n).obj K).IsLocallyConstant) :
    C.isConicComplex k K :=
  ⟨hK, fun n => C.isConic_of_isLocallyConstant (h n)⟩

/-- **On a connected space every conic covering is adapted** to bounded complexes whose homology
sheaves are local systems. -/
theorem IsAdapted.of_isLocalSystem [PreconnectedSpace X]
    [∀ Z : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Z)] {ι : Type*}
    {K : ι → DerivedCategory (ModuleSheaf k X)}
    (hK : ∀ i, DerivedCategory.TStructure.t.bounded (K i))
    (h : ∀ i n, ((DerivedCategory.homologyFunctor (ModuleSheaf k X) n).obj (K i)).IsLocalSystem) :
    C.IsAdapted K where
  isConicComplex i := C.isConicComplex_of_isLocallyConstant (hK i) fun n =>
    (ModuleSheaf.isLocalSystem_iff.1 (h i n)).1
  exists_stratum x := ⟨Set.univ, C.index x, isPreconnected_univ, trivial, trivial,
    fun i n => (h i n).isLocalSystemOn _⟩

end ConicCover
