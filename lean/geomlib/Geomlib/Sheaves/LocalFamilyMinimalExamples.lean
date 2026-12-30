/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamilyMinimal

/-!
# A minimal model with a component that raises the dimension by two

On the complex of all faces of a triangle let `M` be the complex of diagrams
`corep {0, 1} ⊕ corep {0, 2} ⟶ corep {0}`, `(a, b) ↦ a + b`, in the degrees `0` and `1`, with
coefficients `ℚ`. The complexes `M {0, 1}` and `M {0, 2}` are exact, `M {0}` has the cohomology `ℚ`
in degree `1`, and `M {0, 1, 2}` has the cohomology `ℚ` in degree `0`. So the only component of the
differential of a minimal model that can be different from zero goes from `{0}` to `{0, 1, 2}`.

* `FaceDiagram.FullTriangle.exists_component_ne_zero`: this component is not zero in any minimal
  model of `M`. So no isomorphism of minimal models removes it.
* `FaceDiagram.FullTriangle.exists_minimalModel_component_ne_zero`: the minimal model of the general
  theorem.
-/

open CategoryTheory LinearMap Finset

namespace FaceDiagram.FullTriangle

open LocalFamily

/-- The nonempty subsets of `{0, 1, 2}`. -/
abbrev Faces : Set (Finset (Fin 3)) := (⊤ : PreAbstractSimplicialComplex (Fin 3)).faces

/-- The vertex `0`. -/
def vertex : Faces := ⟨{0}, singleton_nonempty _⟩

/-- The edge from `0` to the vertex `i`. -/
def edge (i : Fin 3) : Faces := ⟨{0, i}, insert_nonempty _ _⟩

/-- The triangle. -/
def triangle : Faces := ⟨univ, univ_nonempty⟩

/-- The part of degree `q` of the complex at the face `L`, as a subspace of `(ℚ × ℚ) × ℚ`: the pairs
`(a, b)` in degree `0`, where `a` lives on the faces that contain `{0, 1}` and `b` on those that
contain `{0, 2}`, and the numbers `c` in degree `1`, on the faces that contain `0`. -/
def part (q : ℤ) (L : Faces) : Submodule ℚ ((ℚ × ℚ) × ℚ) where
  carrier := {x | (¬(q = 0 ∧ edge 1 ≤ L) → x.1.1 = 0) ∧ (¬(q = 0 ∧ edge 2 ≤ L) → x.1.2 = 0) ∧
    (¬(q = 1 ∧ vertex ≤ L) → x.2 = 0)}
  add_mem' hx hy := ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2.1 h, hy.2.1 h],
    fun h => by simp [hx.2.2 h, hy.2.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' c x hx := ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2.1 h],
    fun h => by simp [hx.2.2 h]⟩

theorem part_mono (q : ℤ) {L L' : Faces} (h : L ≤ L') : part q L ≤ part q L' := fun _ hx =>
  ⟨fun h1 => hx.1 fun h2 => h1 ⟨h2.1, h2.2.trans h⟩,
    fun h1 => hx.2.1 fun h2 => h1 ⟨h2.1, h2.2.trans h⟩,
    fun h1 => hx.2.2 fun h2 => h1 ⟨h2.1, h2.2.trans h⟩⟩

theorem vertex_le_edge (i : Fin 3) : vertex ≤ edge i :=
  singleton_subset_iff.2 (mem_insert_self _ _)

/-- The map `((a, b), c) ↦ (0, a + b)`. -/
def sumMap : Module.End ℚ ((ℚ × ℚ) × ℚ) :=
  LinearMap.inr ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.coprod (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ) 0

theorem sumMap_apply (x : (ℚ × ℚ) × ℚ) : sumMap x = (0, x.1.1 + x.1.2) := by
  simp [sumMap]

theorem sumMap_mem {q q' : ℤ} (h : q + 1 = q') (L : Faces) {x : (ℚ × ℚ) × ℚ} (hx : x ∈ part q L) :
    sumMap x ∈ part q' L := by
  rw [sumMap_apply]
  refine ⟨fun _ => rfl, fun _ => rfl, fun h1 => ?_⟩
  have h2 : x.1.1 = 0 := hx.1 fun h2 => h1 ⟨by omega, (vertex_le_edge 1).trans h2.2⟩
  have h3 : x.1.2 = 0 := hx.2.1 fun h2 => h1 ⟨by omega, (vertex_le_edge 2).trans h2.2⟩
  exact (congrArg₂ _ h2 h3).trans (add_zero 0)

/-- The complex `corep {0, 1} ⊕ corep {0, 2} ⟶ corep {0}` in the degrees `0` and `1`. -/
noncomputable def complex : CochainComplex (Faces ⥤ ModuleCat.{0} ℚ) ℤ where
  X q :=
    { obj L := .of ℚ (part q L)
      map h := ModuleCat.ofHom (Submodule.inclusion (part_mono q (leOfHom h))) }
  d q q' := if h : q + 1 = q' then
    { app L := ModuleCat.ofHom (sumMap.restrict fun _ hx => sumMap_mem h L hx) } else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' q q' q'' h h' := by
    subst h h'
    rw [dite_eq_left rfl, dite_eq_left rfl]
    refine NatTrans.ext (funext fun L => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ?_))
    change sumMap (sumMap x.1) = 0
    simp [sumMap_apply]

theorem coe_d_app {q q' : ℤ} (h : q + 1 = q') (L : Faces) (z : part q L) :
    Subtype.val (p := (· ∈ part q' L)) ((complex.d q q').app L z) = sumMap z := by
  have h1 : complex.d q q' =
      { app L := ModuleCat.ofHom (sumMap.restrict fun _ hx => sumMap_mem h L hx) } :=
    dite_eq_left h
  rw [h1]
  rfl

/-- The products of the terms of the complexes at the faces. -/
noncomputable abbrev prodDiagram : Faces ⥤ ModuleCat.{0} ℚ := complex.asFunctor ⋙ prodFunctor

/-- The element of `(ℚ × ℚ) × ℚ` that is the part of degree `q` of an element of the complex at `L`.
-/
noncomputable def coord (L : Faces) (q : ℤ) : prodDiagram.obj L →ₗ[ℚ] (ℚ × ℚ) × ℚ :=
  (part q L).subtype ∘ₗ LinearMap.proj (φ := fun q => part q L) q

theorem coord_mem (L : Faces) (q : ℤ) (y : prodDiagram.obj L) : coord L q y ∈ part q L :=
  Subtype.property (p := (· ∈ part q L)) _

theorem ext_coord {L : Faces} {y : prodDiagram.obj L} (h : ∀ q, coord L q y = 0) : y = 0 :=
  funext fun q => Subtype.ext (h q)

theorem coord_prodD (L : Faces) (q : ℤ) (y : prodDiagram.obj L) :
    coord L q ((Functor.whiskerLeft complex.asFunctor prodD).app L y) =
      sumMap (coord L (q - 1) y) :=
  coe_d_app (sub_add_cancel q 1) L _

/-- The component of the total differential at a face `J`. -/
theorem coord_D (J : Faces) (q : ℤ) (y : Cochain prodDiagram) :
    coord J q (totalCobd prodDiagram (Functor.whiskerLeft complex.asFunctor prodD) y J) =
      (-1 : ℤ) ^ (#J.1 + 1) • sumMap (coord J (q - 1) (y J)) +
        ∑ i ∈ J.1, (-1 : ℤ) ^ pos i J • if h : (J.1.erase i).Nonempty then
          coord ⟨J.1.erase i, h⟩ q (y ⟨J.1.erase i, h⟩) else 0 := by
  rw [totalCobd_apply, map_add, map_zsmul, map_sum, coord_prodD]
  refine congrArg₂ _ rfl (sum_congr rfl fun i _ => ?_)
  rw [map_zsmul]
  congr 1
  split_ifs with h
  · exact congrArg _ (res_apply (I := (⟨J.1.erase i, h⟩ : Faces)) (erase_subset i J.1) y)
  · rw [res_eq_zero J h, LinearMap.zero_apply, map_zero]

/-- If `y` is closed, a linear form that vanishes on all faces of `J` of codimension one except one,
and on the image of `sumMap`, vanishes on this one too. -/
private theorem map_coord_erase {y : Cochain prodDiagram}
    (hy : totalCobd prodDiagram (Functor.whiskerLeft complex.asFunctor prodD) y = 0)
    (φ : (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ) (J : Faces) (q : ℤ) (h0 : sumMap (coord J (q - 1) (y J)) = 0)
    {i : Fin 3} (hi : i ∈ J.1) (h : (J.1.erase i).Nonempty)
    (h1 : ∀ j ∈ J.1, j ≠ i → ∀ h' : (J.1.erase j).Nonempty,
      ∀ x ∈ part q ⟨J.1.erase j, h'⟩, φ x = 0) :
    φ (coord ⟨J.1.erase i, h⟩ q (y ⟨J.1.erase i, h⟩)) = 0 := by
  have h2 := coord_D J q y
  rw [hy, Pi.zero_apply, map_zero, h0, smul_zero, zero_add] at h2
  replace h2 := congrArg φ h2
  rw [map_zero, map_sum, sum_eq_single i (fun j hj hji => ?_) fun h => absurd hi h, map_zsmul,
    dite_eq_left h] at h2
  · exact ((smul_eq_zero_iff_right (pow_ne_zero _ (by decide))).1 h2.symm)
  · rw [map_zsmul]
    split_ifs with h'
    · rw [h1 j hj hji h' _ (coord_mem _ _ _), smul_zero]
    · rw [map_zero, smul_zero]

/-- The closed elements of degree `1` of the total complex are zero. -/
theorem eq_zero_of_closed {y : (ofComplex complex).Total}
    (hy : y ∈ (ofComplex complex).totalGrading 1) (hD : (ofComplex complex).D y = 0) : y = 0 := by
  have h1 (L : Faces) (q : ℤ) (hq : q ≠ 1 - dim L.1) : coord L q (y L) = 0 :=
    congrArg Subtype.val (mem_prodGrading_iff.1 (mem_piGrading_iff.1 hy L) q hq)
  have h0 : sumMap (coord triangle (0 - 1) (y triangle)) = 0 := by
    have h := coord_mem triangle (0 - 1) (y triangle)
    rw [sumMap_apply, h.1 (by decide), h.2.1 (by decide), add_zero]
    rfl
  have h2 : (coord (edge 1) 0 (y (edge 1))).1.1 = 0 :=
    map_coord_erase hD (LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ _ ℚ) triangle 0
      h0 (i := 2) (mem_univ _) (by decide)
      fun j _ hj h' x hx => hx.1 fun h => by
        clear hx x
        revert j
        decide
  have h3 : (coord (edge 2) 0 (y (edge 2))).1.2 = 0 :=
    map_coord_erase hD (LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ _ ℚ) triangle 0
      h0 (i := 1) (mem_univ _) (by decide)
      fun j _ hj h' x hx => hx.2.1 fun h => by
        clear hx x
        revert j
        decide
  have h4 : (coord (edge 1) 0 (y (edge 1))).1.2 = 0 := (coord_mem _ _ _).2.1 (by decide)
  have h5 : (coord vertex 1 (y vertex)).2 = 0 :=
    map_coord_erase hD (LinearMap.snd ℚ _ ℚ) (edge 1) 1
      (by rw [sumMap_apply]; exact Prod.ext rfl ((congrArg₂ _ h2 h4).trans (add_zero 0)))
      (i := 1) (by decide) (by decide)
      fun j _ hj h' x hx => hx.2.2 fun h => by
        clear hx x
        revert j
        decide
  have h6 (L K : Faces) (h : K ≤ L) (h' : dim K.1 = dim L.1) : K = L :=
    Subtype.ext (eq_of_subset_of_card_le h (by unfold dim at h'; omega))
  refine funext fun L => ext_coord fun q => ?_
  by_cases hq : q = 1 - dim L.1
  · have h7 := coord_mem L q (y L)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · by_cases h : q = 0 ∧ edge 1 ≤ L
      · obtain ⟨rfl, h⟩ := h
        obtain rfl := h6 L _ h (by rw [show dim (edge 1).1 = 1 by decide]; omega)
        exact h2
      · exact h7.1 h
    · by_cases h : q = 0 ∧ edge 2 ≤ L
      · obtain ⟨rfl, h⟩ := h
        obtain rfl := h6 L _ h (by rw [show dim (edge 2).1 = 1 by decide]; omega)
        exact h3
      · exact h7.2.1 h
    · by_cases h : q = 1 ∧ vertex ≤ L
      · obtain ⟨rfl, h⟩ := h
        obtain rfl := h6 L _ h (by rw [show dim vertex.1 = 0 by decide]; omega)
        exact h5
      · exact h7.2.2 h
  · exact h1 L q hq

/-- The complex at the edges from `0` to `1` and from `0` to `2` is exact. -/
private theorem exact_edge {i : Fin 3} (hi : i = 1 ∨ i = 2) {m : prodDiagram.obj (edge i)}
    (hm : (Functor.whiskerLeft complex.asFunctor prodD).app (edge i) m = 0) :
    ∃ m', (Functor.whiskerLeft complex.asFunctor prodD).app (edge i) m' = m := by
  have h1 (x) (hx : x ∈ part 0 (edge i)) (h : sumMap x = 0) : x = 0 := by
    rw [sumMap_apply] at h
    have h' : x.1.1 + x.1.2 = 0 := congrArg Prod.snd h
    have h2 : x.2 = 0 := hx.2.2 (by simp)
    rcases hi with rfl | rfl
    · have h3 : x.1.2 = 0 := hx.2.1 (by decide)
      exact Prod.ext (Prod.ext (by rwa [h3, add_zero] at h') h3) h2
    · have h3 : x.1.1 = 0 := hx.1 (by decide)
      exact Prod.ext (Prod.ext h3 (by rwa [h3, zero_add] at h')) h2
  have h2 (x) (hx : x ∈ part 1 (edge i)) : ∃ v ∈ part 0 (edge i), sumMap v = x := by
    have h3 : x.1.1 = 0 := hx.1 (by simp)
    have h4 : x.1.2 = 0 := hx.2.1 (by simp)
    rcases hi with rfl | rfl
    · exact ⟨((x.2, 0), 0), ⟨fun h => absurd ⟨rfl, le_rfl⟩ h, fun _ => rfl, fun _ => rfl⟩,
        (sumMap_apply _).trans (Prod.ext (Prod.ext h3.symm h4.symm) (add_zero _))⟩
    · exact ⟨((0, x.2), 0), ⟨fun _ => rfl, fun h => absurd ⟨rfl, le_rfl⟩ h, fun _ => rfl⟩,
        (sumMap_apply _).trans (Prod.ext (Prod.ext h3.symm h4.symm) (zero_add _))⟩
  obtain ⟨v, hv, hvm⟩ := h2 _ (coord_mem (edge i) 1 m)
  obtain ⟨m', h3, h4⟩ : ∃ m' : prodDiagram.obj (edge i),
      (∀ q ≠ 0, coord (edge i) q m' = 0) ∧ coord (edge i) 0 m' = v :=
    ⟨Pi.single (M := fun q => part q (edge i)) 0 ⟨v, hv⟩,
      fun q hq => congrArg Subtype.val (Pi.single_eq_of_ne (M := fun q => part q (edge i)) hq _),
      congrArg Subtype.val (Pi.single_eq_same (M := fun q => part q (edge i)) 0 _)⟩
  refine ⟨m', sub_eq_zero.1 (ext_coord fun q => ?_)⟩
  rw [map_sub, coord_prodD, sub_eq_zero]
  by_cases hq : q = 1
  · subst hq
    exact (congrArg sumMap h4).trans hvm
  · rw [h3 _ (by omega), map_zero]
    by_cases hq' : q = 0
    · subst hq'
      refine (h1 _ (coord_mem _ _ _) ?_).symm
      exact (coord_prodD (edge i) 1 m).symm.trans ((congrArg _ hm).trans (map_zero _))
    · have h5 := coord_mem (edge i) q m
      exact (Prod.ext (Prod.ext (h5.1 fun h => hq' h.1) (h5.2.1 fun h => hq' h.1))
        (h5.2.2 fun h => hq h.1)).symm

private theorem diagMap_D_apply (I : Faces) (m : prodDiagram.obj I) :
    diagMap (ofComplex complex).D I m =
      (-1 : ℤ) ^ (#I.1 + 1) • (Functor.whiskerLeft complex.asFunctor prodD).app I m :=
  LinearMap.congr_fun (diagMap_totalCobd _ I) m

private theorem exists_diagMap_eq {i : Fin 3} (hi : i = 1 ∨ i = 2)
    {m : (ofComplex complex).obj (edge i)} (hm : diagMap (ofComplex complex).D (edge i) m = 0) :
    ∃ m', diagMap (ofComplex complex).D (edge i) m' = m := by
  obtain ⟨ε, hε, h⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ ∀ m : prodDiagram.obj (edge i),
      diagMap (ofComplex complex).D (edge i) m =
        ε • (Functor.whiskerLeft complex.asFunctor prodD).app (edge i) m :=
    ⟨_, by rw [← mul_pow]; exact one_pow _, diagMap_D_apply _⟩
  have h1 (z : prodDiagram.obj (edge i)) : ε • ε • z = z := by rw [smul_smul, hε, one_smul]
  obtain ⟨m', hm'⟩ := exact_edge hi (m := m)
    ((h1 _).symm.trans ((congrArg (ε • ·) ((h m).symm.trans hm)).trans (smul_zero ε)))
  exact ⟨ε • m', (map_zsmul _ ε m').trans
    ((congrArg (ε • ·) ((h m').trans (congrArg _ hm'))).trans (h1 m))⟩

private theorem diagMap_D_vertex : diagMap (ofComplex complex).D vertex = 0 := by
  refine LinearMap.ext fun (m : prodDiagram.obj vertex) => (diagMap_D_apply _ m).trans ?_
  have h1 : (Functor.whiskerLeft complex.asFunctor prodD).app vertex m = 0 := ext_coord fun q => by
    have h := coord_mem vertex (q - 1) m
    rw [coord_prodD, sumMap_apply, h.1 fun h => absurd h.2 (by decide),
      h.2.1 fun h => absurd h.2 (by decide), add_zero]
    rfl
  rw [h1]
  exact smul_zero (A := prodDiagram.obj vertex) _

/-- **A minimal model with a component that raises the dimension by two.** In every minimal model
`X` of the complex the modules at the two edges are zero, and the component of the differential from
the vertex `{0}` to the triangle `{0, 1, 2}` is not zero. -/
theorem exists_component_ne_zero {X : LocalFamily Faces ℚ} (hX : IsStrictlyLocal X.D)
    (h : HomotopyEquivalent X (ofComplex complex)) :
    (Subsingleton (X.obj (edge 1)) ∧ Subsingleton (X.obj (edge 2))) ∧
      ∃ x ∈ X.grading vertex 1, X.D (Pi.single vertex x) triangle ≠ 0 := by
  obtain ⟨f, hf, g, hg, k, hk, k', hk', h1, h2, h3, h4⟩ := h
  have h5 (I : Faces) : diagMap X.D I = 0 := X.isLocal_D.isStrictlyLocal_iff.1 hX I
  have hY := (ofComplex complex).isLocal_D
  have h6 (I : Faces) (x : X.obj I) : diagMap g I (diagMap f I x) = x := by
    have h7 := congrArg (fun φ => diagMap φ I x) h3
    change diagMap (LinearMap.id - g ∘ₗ f) I x = diagMap (X.D ∘ₗ k + k ∘ₗ X.D) I x at h7
    rw [diagMap_add, X.isLocal_D.diagMap_comp hk.1, hk.1.diagMap_comp X.isLocal_D, h5, zero_comp,
      comp_zero, add_zero, LinearMap.zero_apply] at h7
    refine (LinearMap.congr_fun (hg.1.diagMap_comp hf.1 I) x).symm.trans (sub_eq_zero.1 ?_).symm
    exact (congrArg (· - diagMap (g ∘ₗ f) I x) (Pi.single_eq_same I x).symm).trans h7
  have h8 (i : Fin 3) (hi : i = 1 ∨ i = 2) : Subsingleton (X.obj (edge i)) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h9 : diagMap (ofComplex complex).D (edge i) (diagMap f (edge i) x) = 0 := by
      refine (LinearMap.congr_fun (hY.diagMap_comp hf.1 _) x).symm.trans ?_
      rw [← h1, hf.1.diagMap_comp X.isLocal_D, h5, comp_zero, LinearMap.zero_apply]
    obtain ⟨m, hm⟩ := exists_diagMap_eq hi h9
    rw [← h6 _ x, ← hm]
    refine (LinearMap.congr_fun (hg.1.diagMap_comp hY _) m).symm.trans ?_
    rw [h2, X.isLocal_D.diagMap_comp hg.1, h5, zero_comp, LinearMap.zero_apply]
  refine ⟨⟨h8 1 (.inl rfl), h8 2 (.inr rfl)⟩, ?_⟩
  -- the generator of the cohomology at the vertex
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (ofComplex complex).grading vertex 1, y ≠ 0 := by
    have h : ((0, 1) : (ℚ × ℚ) × ℚ) ∈ part 1 vertex :=
      ⟨fun _ => rfl, fun _ => rfl, fun h => absurd ⟨rfl, le_rfl⟩ h⟩
    refine ⟨Pi.single (M := fun q => part q vertex) 1 ⟨_, h⟩, mem_prodGrading_iff.2 fun q hq =>
      Pi.single_eq_of_ne (M := fun q => part q vertex) hq _, fun h' => ?_⟩
    have h1 := (congrArg Subtype.val (Pi.single_eq_same (M := fun q => part q vertex) 1
      ⟨_, h⟩)).symm.trans (congrArg (coord vertex 1) h')
    exact one_ne_zero (congrArg Prod.snd h1)
  have h10 : diagMap f vertex (diagMap g vertex y) = y := by
    have h := congrArg (fun φ => diagMap φ vertex y) h4
    change diagMap (LinearMap.id - f ∘ₗ g) vertex y =
      diagMap ((ofComplex complex).D ∘ₗ k' + k' ∘ₗ (ofComplex complex).D) vertex y at h
    rw [diagMap_add, hY.diagMap_comp hk'.1, hk'.1.diagMap_comp hY, diagMap_D_vertex, zero_comp,
      comp_zero, add_zero, LinearMap.zero_apply] at h
    refine (LinearMap.congr_fun (hf.1.diagMap_comp hg.1 _) y).symm.trans (sub_eq_zero.1 ?_).symm
    exact (congrArg (· - diagMap (f ∘ₗ g) vertex y) (Pi.single_eq_same _ y).symm).trans h
  have hx : diagMap g vertex y ∈ X.grading vertex 1 := hg.2.diagMap vertex 1 _ hy
  refine ⟨_, hx, fun h11 => hy0 ?_⟩
  generalize diagMap g vertex y = x at h10 hx h11
  -- the element is closed
  have h12 : X.D (Pi.single vertex x) = 0 := funext fun L => by
    have h13 : ∀ L : Finset (Fin 3), {0} ⊂ L → L = {0, 1} ∨ L = {0, 2} ∨ L = univ := by decide
    by_cases hL : vertex < L
    · rcases h13 L.1 hL with h | h | h
      · obtain rfl : L = edge 1 := Subtype.ext h
        exact (h8 1 (.inl rfl)).elim _ _
      · obtain rfl : L = edge 2 := Subtype.ext h
        exact (h8 2 (.inr rfl)).elim _ _
      · obtain rfl : L = triangle := Subtype.ext h
        exact h11
    · exact isStrictlyLocal_iff.1 hX _ _ hL x
  have h13 : f (Pi.single vertex x) = 0 := by
    refine eq_zero_of_closed (hf.2 1 _ (single_mem_piGrading (by decide) hx)) ?_
    exact (LinearMap.congr_fun h1 _).symm.trans ((congrArg f h12).trans (map_zero f))
  have h14 : x = 0 := by
    have h := LinearMap.congr_fun h3 (Pi.single vertex x)
    replace h : Pi.single vertex x - g (f (Pi.single vertex x)) =
      X.D (k (Pi.single vertex x)) + k (X.D (Pi.single vertex x)) := h
    rw [h12, h13, map_zero, map_zero, sub_zero, add_zero] at h
    refine (Pi.single_eq_same vertex x).symm.trans ((congrFun h vertex).trans (hX _ _ ?_))
    exact fun L hL => absurd ((ssubset_singleton_iff.1 hL)) L.2.ne_empty
  rw [← h10, h14, map_zero]

/-- The minimal model of the general theorem: the modules are the cohomologies of the complexes at
the faces, and the differential has a component from `{0}` to `{0, 1, 2}`. -/
theorem exists_minimalModel_component_ne_zero :
    ∃ X : LocalFamily Faces ℚ, IsStrictlyLocal X.D ∧ HomotopyEquivalent X (ofComplex complex) ∧
      (∀ L n, Nonempty (X.grading L n ≃ₗ[ℚ] (complex.asFunctor.obj L).homology n)) ∧
        ∃ x ∈ X.grading vertex 1, X.D (Pi.single vertex x) triangle ≠ 0 := by
  have h (q : ℤ) (hq : q ≠ 0) (hq' : q ≠ 1) : Limits.IsZero (complex.X q) :=
    Functor.isZero _ fun L => @ModuleCat.isZero_of_subsingleton _ _ _
      (subsingleton_of_forall_eq 0 fun x : part q L => Subtype.ext (Prod.ext (Prod.ext
        (x.2.1 fun h => hq h.1) (x.2.2.1 fun h => hq h.1)) (x.2.2.2 fun h => hq' h.1)))
  have : complex.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun q hq => h q (by omega) (by omega)
  have : complex.IsStrictlyLE 1 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun q hq => h q (by omega) (by omega)
  obtain ⟨X, h1, h2, -, h3⟩ := exists_minimalModel complex 0 1
  exact ⟨X, h1, h2, h3, (exists_component_ne_zero h1 h2).2⟩

end FaceDiagram.FullTriangle
