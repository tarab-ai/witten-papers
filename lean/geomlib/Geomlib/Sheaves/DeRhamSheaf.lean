/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRham
import Geomlib.Sheaves.AcyclicComplex
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The sheaf of the smooth differential forms

Let `M` be a manifold without boundary, modelled on a normed space `E`, and let `F` be a normed
space. A section of the sheaf of the smooth forms of degree `n` on an open set `V` is a family of
alternating maps on the tangent spaces at the points of `V` which is the restriction of a form that
is smooth on `V`. The forms may have values in a normed space over `𝕜 = ℝ` or `ℂ`, and the sheaves
are sheaves of vector spaces over `𝕜`.

## Main definitions

* `DeRhamSheaf.sheaf I M F 𝕜 n`: the sheaf of the smooth forms of degree `n` with values in `F`.
* `DeRhamSheaf.mk`: the section on `V` that is given by a form which is smooth on `V`.
* `DeRhamSheaf.d`: the exterior derivative, as a morphism of sheaves.
* `DeRhamSheaf.complex I M F 𝕜`: the complex of these sheaves, indexed by the integers, with zero in
  the negative degrees; `DeRhamSheaf.complexMk`: the section of the complex given by a form.

## Main results

* `DeRhamSheaf.cocyclesSplit_sheaf`: the cocycles of degree 1 split in the sheaf of the smooth
  forms, for all families of open sets. This is the example for `ModuleSheaf.CocyclesSplit` in
  `Geomlib.Sheaves.AcyclicSheaf`. The conditions on the manifold `M`, besides that it has no
  boundary: it has finite dimension, it is Hausdorff, and it is σ-compact, which for a manifold of
  finite dimension is the same as a countable basis of the topology. They are used for the
  partitions of unity.
* `DeRhamSheaf.isExtAcyclic_complex`: so, under these conditions, the open sets have no cohomology
  with coefficients in the sheaves of this complex, in positive degrees.
* `DeRhamSheaf.isStrictlyLE_complex`: the complex is zero above the dimension.
-/

open CategoryTheory Limits TopologicalSpace Opposite Set Abelian
open scoped Topology

universe u v

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace DeRhamSheaf

section Defs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] (F : Type u) [NormedAddCommGroup F]
  [NormedSpace ℝ F] (𝕜 : Type u) [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (n : ℕ)

/-- The smooth forms as a local predicate on the functions that assign to every point of an open set
a form at this point. -/
noncomputable def predicate : TopCat.LocalPredicate (X := TopCat.of M)
    fun x : M => (TangentSpace I x [⋀^Fin n]→L[ℝ] F) where
  pred {V} s := ∃ ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
    ContMDiffFormOn I ∞ ω V ∧ ∀ x : V, ω x = s x
  res := fun i _ ⟨ω, h, h'⟩ => ⟨ω, h.mono (leOfHom i), fun x => h' ⟨x, leOfHom i x.2⟩⟩
  locality {V} s hs := by
    classical
    refine ⟨fun x => if h : x ∈ V then s ⟨x, h⟩ else 0, .of_locally le_rfl fun x hx => ?_,
      fun x => dite_eq_left x.2⟩
    obtain ⟨W, hW, i, ω, h1, h2⟩ := hs ⟨x, hx⟩
    exact ⟨W, W.isOpen, hW, h1.congr fun y hy =>
      (dite_eq_left (leOfHom i hy)).trans (h2 ⟨y, hy⟩).symm⟩

/-- The smooth forms on the open set `V`: the restrictions to `V` of the forms that are smooth
on `V`. -/
noncomputable def sections (V : Opens M) :
    Submodule 𝕜 (∀ x : V, TangentSpace I x.1 [⋀^Fin n]→L[ℝ] F) where
  carrier := {s | ∃ ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
    ContMDiffFormOn I ∞ ω V ∧ ∀ x : V, ω x = s x}
  zero_mem' := ⟨fun _ => 0, .zero, fun _ => rfl⟩
  add_mem' := fun ⟨_, h, h'⟩ ⟨_, g, g'⟩ => ⟨_, h.add g, fun x => congrArg₂ _ (h' x) (g' x)⟩
  smul_mem' := fun c _ ⟨_, h, h'⟩ => ⟨_, h.const_smul c, fun x => congrArg (c • ·) (h' x)⟩

/-- The presheaf of the smooth forms. -/
noncomputable def presheaf : TopCat.Presheaf (ModuleCat.{u} 𝕜) (TopCat.of M) where
  obj V := .of 𝕜 (sections I M F 𝕜 n V.unop)
  map {V W} i := ModuleCat.ofHom
    { toFun := fun s =>
        ⟨fun x => s.1 ⟨x, leOfHom i.unop x.2⟩, (predicate I M F n).res i.unop s.1 s.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **The sheaf of the smooth forms** of degree `n` with values in `F`. -/
noncomputable def sheaf : ModuleSheaf 𝕜 (TopCat.of M) :=
  ⟨presheaf I M F 𝕜 n, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} 𝕜)) _).2
    (TopCat.subpresheafToTypes.isSheaf (predicate I M F n))⟩

variable {I M F n}

/-- A form that is smooth on `V`, as a section of the sheaf on `V`. Only its values on `V`
matter. -/
noncomputable def mk {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ContMDiffFormOn I ∞ ω V) : (sheaf I M F 𝕜 n).obj.obj (op V) :=
  (⟨fun x => ω x, ω, h, fun _ => rfl⟩ : sections I M F 𝕜 n V)

variable {𝕜}

/-- Every section is given by a form that is smooth on `V`. -/
theorem exists_mk_eq {V : Opens M} (s : (sheaf I M F 𝕜 n).obj.obj (op V)) :
    ∃ (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (h : ContMDiffFormOn I ∞ ω V), mk 𝕜 h = s :=
  let ⟨ω, h, h'⟩ := s.2
  ⟨ω, h, Subtype.ext (funext h')⟩

/-- Two forms give the same section on `V` if and only if they are equal on `V`. -/
theorem mk_eq_mk_iff {V : Opens M} {ω η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {h : ContMDiffFormOn I ∞ ω V} {h' : ContMDiffFormOn I ∞ η V} :
    mk 𝕜 h = mk 𝕜 h' ↔ ∀ x ∈ V, ω x = η x :=
  ⟨fun e x hx => congrFun (congrArg Subtype.val e) ⟨x, hx⟩,
    fun e => Subtype.ext (funext fun x => e x.1 x.2)⟩

end Defs

/-! ### The differential and the complex -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {F : Type u} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {𝕜 : Type u} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {n : ℕ}

/-- The exterior derivative on an open set depends only on the values of the form on this set. -/
theorem mextDeriv_eq_of_eqOn {V : Opens M} {ω η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ∀ x ∈ V, ω x = η x) {x : M} (hx : x ∈ V) : mextDeriv I ω x = mextDeriv I η x :=
  mextDeriv_congr (Filter.eventually_of_mem (V.isOpen.mem_nhds hx) h)

variable (I M F 𝕜 n) in
/-- The exterior derivative on the smooth forms on `V`. -/
noncomputable def sectionsD (V : Opens M) :
    sections I M F 𝕜 n V →ₗ[𝕜] sections I M F 𝕜 (n + 1) V where
  toFun s := ⟨fun x => mextDeriv I (Classical.choose s.2) x, _,
    (Classical.choose_spec s.2).1.mextDeriv V.isOpen le_rfl, fun _ => rfl⟩
  map_add' s t := Subtype.ext (funext fun x => by
    have hs := Classical.choose_spec s.2
    have ht := Classical.choose_spec t.2
    have hst := Classical.choose_spec (s + t).2
    refine (mextDeriv_eq_of_eqOn (fun y hy => ?_) x.2).trans
      (mextDeriv_add (hs.1.mdifferentiableFormAt V.isOpen (by simp) x.2)
        (ht.1.mdifferentiableFormAt V.isOpen (by simp) x.2))
    exact (hst.2 ⟨y, hy⟩).trans (congrArg₂ (· + ·) (hs.2 ⟨y, hy⟩) (ht.2 ⟨y, hy⟩)).symm)
  map_smul' c s := Subtype.ext (funext fun x => by
    have hs := Classical.choose_spec s.2
    have hcs := Classical.choose_spec (c • s).2
    refine (mextDeriv_eq_of_eqOn (fun y hy => ?_) x.2).trans (mextDeriv_const_smul c)
    exact (hcs.2 ⟨y, hy⟩).trans (congrArg (c • ·) (hs.2 ⟨y, hy⟩)).symm)

variable (I M F 𝕜 n) in
/-- **The exterior derivative** as a morphism of sheaves. -/
noncomputable def d : sheaf I M F 𝕜 n ⟶ sheaf I M F 𝕜 (n + 1) :=
  ⟨{ app V := ModuleCat.ofHom (sectionsD I M F 𝕜 n V.unop)
     naturality {V W} i := by
      ext s
      refine Subtype.ext (funext fun x => ?_)
      refine mextDeriv_eq_of_eqOn (fun y hy => ?_) x.2
      exact (((Classical.choose_spec ((sheaf I M F 𝕜 n).obj.map i s).2)).2 ⟨y, hy⟩).trans
        ((Classical.choose_spec s.2).2 ⟨y, leOfHom i.unop hy⟩).symm }⟩

/-- The exterior derivative of the section given by `ω` is the section given by `dω`. -/
theorem d_mk {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ContMDiffFormOn I ∞ ω V) : (d I M F 𝕜 n).hom.app (op V) (mk 𝕜 h) =
      mk 𝕜 (h.mextDeriv V.isOpen le_rfl) :=
  Subtype.ext (funext fun x => mextDeriv_eq_of_eqOn (fun y hy =>
    (Classical.choose_spec (mk 𝕜 h).2).2 ⟨y, hy⟩) x.2)

theorem d_comp_d : d I M F 𝕜 n ≫ d I M F 𝕜 (n + 1) = 0 := by
  ext V s
  obtain ⟨ω, h, rfl⟩ := exists_mk_eq s
  refine (congrArg _ (d_mk h)).trans ((d_mk _).trans ?_)
  exact Subtype.ext (funext fun x => mextDeriv_mextDeriv h V.unop.isOpen (by simp) x.2)

variable (I M F 𝕜) in
/-- **The complex of the sheaves of smooth forms**, with zero in the negative degrees. -/
noncomputable def complex : CochainComplex (ModuleSheaf 𝕜 (TopCat.of M)) ℤ :=
  (CochainComplex.of (sheaf I M F 𝕜) (d I M F 𝕜) fun _ => d_comp_d).extend
    ComplexShape.embeddingUpNat

variable (I M F 𝕜) in
/-- The object in degree `n`. -/
noncomputable def complexXIso (n : ℕ) : (complex I M F 𝕜).X n ≅ sheaf I M F 𝕜 n :=
  HomologicalComplex.extendXIso _ _ rfl

/-- The complex is zero in the negative degrees. -/
instance : (complex I M F 𝕜).IsStrictlyGE 0 := by
  unfold complex
  infer_instance

/-- The differential of the complex, in terms of the exterior derivative of the sheaves. -/
theorem complex_d (n : ℕ) : (complex I M F 𝕜).d n (n + 1 : ℕ) =
    (complexXIso I M F 𝕜 n).hom ≫ d I M F 𝕜 n ≫ (complexXIso I M F 𝕜 (n + 1)).inv := by
  have h : (CochainComplex.of (sheaf I M F 𝕜) (d I M F 𝕜) fun _ => d_comp_d).d n (n + 1) =
      d I M F 𝕜 n := CochainComplex.of_d _ _ _
  refine (HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat (i := n) (j := n + 1) rfl
    rfl).trans ?_
  exact congrArg (fun φ => (complexXIso I M F 𝕜 n).hom ≫ φ ≫ (complexXIso I M F 𝕜 (n + 1)).inv) h

/-! ### The sections of the complex -/

variable (𝕜) in
/-- A form that is smooth on `V`, as a section of the complex in degree `n`. -/
noncomputable def complexMk {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ContMDiffFormOn I ∞ ω V) : ((complex I M F 𝕜).X n).obj.obj (op V) :=
  (complexXIso I M F 𝕜 n).inv.hom.app (op V) (mk 𝕜 h)

theorem complexXIso_complexMk {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ContMDiffFormOn I ∞ ω V) :
    (complexXIso I M F 𝕜 n).hom.hom.app (op V) (complexMk 𝕜 h) = mk 𝕜 h :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (congrArg (fun φ : sheaf I M F 𝕜 n ⟶ sheaf I M F 𝕜 n => φ.hom.app (op V) (mk 𝕜 h))
      (complexXIso I M F 𝕜 n).inv_hom_id)

/-- Every section of the complex in degree `n` is given by a form that is smooth on `V`. -/
theorem exists_complexMk_eq {V : Opens M} (s : ((complex I M F 𝕜).X n).obj.obj (op V)) :
    ∃ (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (h : ContMDiffFormOn I ∞ ω V),
      complexMk 𝕜 h = s := by
  obtain ⟨ω, h, hω⟩ := exists_mk_eq ((complexXIso I M F 𝕜 n).hom.hom.app (op V) s)
  refine ⟨ω, h, (congrArg _ hω).trans ((ConcreteCategory.comp_apply _ _ _).symm.trans ?_)⟩
  exact congrArg (fun φ : (complex I M F 𝕜).X n ⟶ (complex I M F 𝕜).X n => φ.hom.app (op V) s)
    (complexXIso I M F 𝕜 n).hom_inv_id

theorem complexMk_eq_complexMk_iff {V : Opens M}
    {ω η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {h : ContMDiffFormOn I ∞ ω V}
    {h' : ContMDiffFormOn I ∞ η V} : complexMk 𝕜 h = complexMk 𝕜 h' ↔ ∀ x ∈ V, ω x = η x := by
  refine Iff.trans ⟨fun e => ?_, congrArg _⟩ (mk_eq_mk_iff (𝕜 := 𝕜) (h := h) (h' := h'))
  rw [← complexXIso_complexMk, e, complexXIso_complexMk]

theorem complexMk_eq_zero_iff {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {h : ContMDiffFormOn I ∞ ω V} : complexMk 𝕜 h = 0 ↔ ∀ x ∈ V, ω x = 0 :=
  ⟨fun e => complexMk_eq_complexMk_iff.1 (e.trans (map_zero
    ((complexXIso I M F 𝕜 n).inv.hom.app (op V)).hom).symm : complexMk 𝕜 h = complexMk 𝕜 .zero),
    fun e => (complexMk_eq_complexMk_iff.2 e : complexMk 𝕜 h = complexMk 𝕜 .zero).trans
      (map_zero ((complexXIso I M F 𝕜 n).inv.hom.app (op V)).hom)⟩

theorem res_complexMk {U V : Opens M} (hUV : U ≤ V)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ContMDiffFormOn I ∞ ω V) :
    ((complex I M F 𝕜).X n).res hUV (complexMk 𝕜 h) = complexMk 𝕜 (h.mono hUV) :=
  (ModuleSheaf.app_res (complexXIso I M F 𝕜 n).inv hUV (mk 𝕜 h)).symm

/-- The differential of the complex is the exterior derivative. -/
theorem sectionD_complexMk {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ContMDiffFormOn I ∞ ω V) :
    ModuleSheaf.sectionD (complex I M F 𝕜) V n (n + 1 : ℕ) (complexMk 𝕜 h) =
      complexMk 𝕜 (h.mextDeriv V.isOpen le_rfl) := by
  refine (congrArg (fun φ : (complex I M F 𝕜).X n ⟶ (complex I M F 𝕜).X (n + 1 : ℕ) =>
    φ.hom.app (op V) (complexMk 𝕜 h)) (complex_d n)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  refine congrArg ((complexXIso I M F 𝕜 (n + 1)).inv.hom.app (op V)) ?_
  exact (congrArg _ (complexXIso_complexMk h)).trans (d_mk h)

/-- The section is closed in the complex if and only if the form is closed on `V`. -/
theorem complexMk_mem_closedSections_iff {V : Opens M}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {h : ContMDiffFormOn I ∞ ω V} :
    complexMk 𝕜 h ∈ ModuleSheaf.closedSections (complex I M F 𝕜) V n ↔
      ω ∈ closedForms I F n 𝕜 V.isOpen :=
  (Eq.congr_left (sectionD_complexMk h)).trans (complexMk_eq_zero_iff.trans
    ⟨fun e => ⟨h, e⟩, fun e => e.2⟩)

/-! ### The dimension -/

private theorem isZero_of_forall_eq_zero {k : Type u} [Ring k] {X : TopCat.{u}}
    {K : ModuleSheaf k X} (h : ∀ V (s : K.obj.obj (op V)), s = 0) : IsZero K := by
  refine (IsZero.iff_id_eq_zero K).2 ?_
  ext V s
  exact h V.unop s

theorem isZero_complex_of_neg {p : ℤ} (hp : p < 0) : IsZero ((complex I M F 𝕜).X p) :=
  (complex I M F 𝕜).isZero_of_isStrictlyGE 0 p hp

/-- Above the dimension the complex is zero. -/
theorem isStrictlyLE_complex [FiniteDimensional ℝ E] :
    (complex I M F 𝕜).IsStrictlyLE (Module.finrank ℝ E) := by
  refine (CochainComplex.isStrictlyLE_iff _ _).2 fun p hp => ?_
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans hp.le)
  refine isZero_of_forall_eq_zero fun V s => ?_
  obtain ⟨ω, h, rfl⟩ := exists_complexMk_eq s
  exact complexMk_eq_zero_iff.2 fun x _ =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := E) (by exact_mod_cast hp) (ω x)

/-! ### The cocycles split -/

section Split

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- Let `ω i j` be smooth forms on the sets `U i ∩ U j` of a family of open sets, with
`ω i j + ω j l = ω i l` on `U i ∩ U j ∩ U l`. Then there are smooth forms `α i` on `U i` such that
`ω i j = α j - α i` on `U i ∩ U j`. The sets need not cover `M`. -/
theorem exists_sub_eq_of_cocycle {ι : Type*} (U : ι → Opens M)
    {ω : ι → ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hω : ∀ i j, ContMDiffFormOn I ∞ (ω i j) (U i ∩ U j))
    (h : ∀ i j l, ∀ x ∈ (U i ∩ U j ∩ U l : Set M), ω i j x + ω j l x = ω i l x) :
    ∃ α : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      (∀ i, ContMDiffFormOn I ∞ (α i) (U i)) ∧
        ∀ i j, ∀ x ∈ (U i ∩ U j : Set M), ω i j x = α j x - α i x := by
  classical
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  -- the union of the sets is a manifold, and the sets cover it
  let V : Opens M := iSup U
  have := V.isOpen.locallyCompactSpace
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have hU (i : ι) (x : M) : x ∉ U i := fun hx => hV.elim ⟨x, Opens.mem_iSup.2 ⟨i, hx⟩⟩
    exact ⟨fun _ _ => 0, fun _ => .zero, fun i j x hx => (hU i x hx.1).elim⟩
  | inr hV =>
    let v : V → M := Subtype.val
    let g (x : M) : V := if hx : x ∈ V then ⟨x, hx⟩ else hV.some
    have hg (x : M) (hx : x ∈ V) : v (g x) = x := congrArg Subtype.val (dite_eq_left hx)
    have hg' : ContMDiffOn I I ∞ g V := fun x hx =>
      (ContMDiffWithinAt.subtypeVal_comp_iff V g V x).1 (contMDiffWithinAt_id.congr hg (hg x hx))
    have hv : ContMDiff I I ∞ v := contMDiff_subtypeVal
    have hUV (i : ι) : (U i : Set M) ⊆ V := le_iSup U i
    let Q (i : ι) : Set V := v ⁻¹' U i
    have hQ (i : ι) : IsOpen (Q i) := (U i).isOpen.preimage continuous_subtypeVal
    have hcov : ⋃ i, Q i = univ := eq_univ_of_forall fun x =>
      mem_iUnion.2 (Opens.mem_iSup.1 x.2)
    obtain ⟨α, h1, h2⟩ := exists_contMDiffFormOn_sub_eq_of_cocycle (I := I) hQ hcov
      (ω := fun i j => mpullbackForm I I v (ω i j))
      (fun i j => (hω i j).mpullbackForm ((U i).isOpen.inter (U j).isOpen)
        ((hQ i).inter (hQ j)) hv.contMDiffOn le_rfl le_rfl fun x hx => hx)
      fun i j l x hx => congrArg (fun φ : E [⋀^Fin n]→L[ℝ] F =>
        φ.compContinuousLinearMap (mfderiv I I v x : E →L[ℝ] E)) (h i j l (v x) hx)
    refine ⟨fun i => mpullbackForm I I g (α i), fun i => (h1 i).mpullbackForm (hQ i) (U i).isOpen
      (hg'.mono (hUV i)) le_rfl le_rfl fun x hx => ?_, fun i j x hx => ?_⟩
    · exact (congrArg (· ∈ U i) (hg x (hUV i hx))).mpr hx
    · have hxV : x ∈ V := hUV i hx.1
      have hgx : g x ∈ Q i ∩ Q j := (congrArg (· ∈ (U i ∩ U j : Set M)) (hg x hxV)).mpr hx
      have h3 : v ∘ g =ᶠ[𝓝 x] id := Filter.eventually_of_mem (V.isOpen.mem_nhds hxV) hg
      have h4 := mpullbackForm_comp_apply (I := I) (J := I) (K := I) (f := g) (g := v) (x := x)
        ((hv (g x)).mdifferentiableAt (by simp))
        (((hg' x hxV).contMDiffAt (V.isOpen.mem_nhds hxV)).mdifferentiableAt (by simp)) (ω i j)
      rw [mpullbackForm_congr h3, mpullbackForm_id] at h4
      exact h4.trans (congrArg (fun φ : E [⋀^Fin n]→L[ℝ] F =>
        φ.compContinuousLinearMap (mfderiv I I g x : E →L[ℝ] E)) (h2 i j (g x) hgx))

/-- **The cocycles of degree 1 split in the sheaf of the smooth forms.** -/
theorem cocyclesSplit_sheaf : (sheaf I M F 𝕜 n).CocyclesSplit := by
  intro ι U s hs
  choose ω hω h using fun i j => exists_mk_eq (s i j)
  obtain ⟨α, h1, h2⟩ := exists_sub_eq_of_cocycle U hω fun i j l x hx => by
    have h3 := hs i j l
    rw [← h, ← h, ← h] at h3
    exact congrFun (congrArg Subtype.val h3) ⟨x, hx⟩
  refine ⟨fun i => mk 𝕜 (h1 i), fun i j => (h i j).symm.trans ?_⟩
  exact Subtype.ext (funext fun x => h2 i j x x.2)

/-- The cocycles split in every sheaf of the complex. -/
theorem cocyclesSplit_complex (p : ℤ) : ((complex I M F 𝕜).X p).CocyclesSplit := by
  rcases lt_or_ge p 0 with hp | hp
  · exact .of_isZero (isZero_complex_of_neg hp)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    exact cocyclesSplit_sheaf.of_iso (complexXIso I M F 𝕜 n).symm

/-- The open sets have no cohomology with coefficients in the sheaves of the complex. -/
theorem isExtAcyclic_complex (V : Opens (TopCat.of M)) (p : ℤ) :
    IsExtAcyclic.{u} ((ModuleSheaf.free 𝕜 (TopCat.of M)).obj V) ((complex I M F 𝕜).X p) :=
  (cocyclesSplit_complex p).isExtAcyclic_free V

end Split

end DeRhamSheaf
