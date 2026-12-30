/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Smooth
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# De Rham cohomology

The de Rham cohomology of a smooth manifold `M` without boundary, with coefficients in a normed
space `F` over `𝕜 = ℝ` or `ℂ`: the closed smooth forms modulo the exact ones. No metric, no measure
and no orientation is needed. The exterior derivative is `mextDeriv`.

## Main definitions

* `closedForms`, `exactForms`: the closed and the exact smooth forms on an open set `O`, as
  subspaces of the space of all forms. Only the values on `O` matter.
* `DeRhamCohomologyOn I F n 𝕜 hO`: the cohomology of an open set `O`, `hO : IsOpen O`.
* `DeRhamCohomology I M F n 𝕜`: the cohomology of `M`. The class of a closed form is
  `DeRhamCohomology.of`.
* `DeRhamCohomologyOn.map`, `DeRhamCohomology.map`: the pullback by a smooth map.
* `DeRhamCohomologyCompact I F n 𝕜 O`: the cohomology with compact supports in `O`.

## Main statements

* `DeRhamCohomologyOn.opensEquiv`: the cohomology of an open subset `O` of `M` is the cohomology of
  the manifold `O`.
* `DeRhamCohomology.of_eq_zero_iff`: the class of `ω` is zero if and only if `ω = dα` for a smooth
  form `α`.
* `DeRhamCohomologyOn.map_id`, `DeRhamCohomologyOn.map_comp`: the cohomology is a functor;
  `DeRhamCohomology.congr`: diffeomorphic manifolds have isomorphic cohomology.
* `DeRhamCohomologyOn.zeroEquiv`: in degree `0` the cohomology is the space of locally constant
  functions; `DeRhamCohomologyOn.finrank_zero`: for a connected set it has the dimension of `F`.
* `exists_contMDiffFormOn_mextDeriv_eq_of_convex`: **Poincaré's lemma** on a set that is convex in a
  chart; `DeRhamCohomologyOn.subsingleton_of_convex`: such a set has no cohomology in positive
  degree.
* `exists_isOpen_forall_closedForms`: every point has arbitrarily small neighbourhoods on which the
  closed forms of positive degree are exact and the closed functions are constant.
* `SmoothPartitionOfUnity.contMDiffFormOn_finsum_smul`: a partition of unity joins smooth forms on
  the sets of an open cover to a smooth form. `exists_contMDiffFormOn_sub_eq_of_cocycle`: so a
  1-cocycle of smooth forms for an open cover of the whole manifold `M` is a coboundary. (Cocycles
  of higher degree and covers of an open subset are not treated.) This and the statement before are
  what a comparison with the cohomology of the constant sheaf in degree 1 needs.
* `DeRhamCohomologyCompact.equivOfCompactSpace`: on a compact manifold the cohomology with compact
  supports is the cohomology.
-/

open Set Filter Module MeasureTheory
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {O U V W : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-! ### Closed and exact forms -/

variable (I F n 𝕜) in
/-- **The closed smooth forms** of degree `n` on the open set `O`: the forms `ω` which are smooth on
`O`, with `dω = 0` there. -/
def closedForms (hO : IsOpen O) : Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) where
  carrier := {ω | ContMDiffFormOn I ∞ ω O ∧ ∀ x ∈ O, mextDeriv I ω x = 0}
  zero_mem' := ⟨.zero, fun _ _ => mextDeriv_zero⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x hx =>
    (mextDeriv_add (h.1.mdifferentiableFormAt hO (by simp) hx)
      (h'.1.mdifferentiableFormAt hO (by simp) hx)).trans (by rw [h.2 x hx, h'.2 x hx, add_zero])⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x hx =>
    (mextDeriv_const_smul c).trans (by rw [h.2 x hx, smul_zero])⟩

variable (I F 𝕜) in
/-- **The exact smooth forms** on the open set `O`: the forms that are equal to `dα` on `O`, for a
form `α` which is smooth on `O`. In degree 0 these are the functions that are zero on `O`. -/
def exactForms (hO : IsOpen O) : ∀ n : ℕ, Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
  | 0 =>
    { carrier := {ω | ∀ x ∈ O, ω x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {ω η} (h : ∀ x ∈ O, ω x = 0) (h' : ∀ x ∈ O, η x = 0) x hx => by
        rw [Pi.add_apply, h x hx, h' x hx, add_zero]
      smul_mem' := fun c ω (h : ∀ x ∈ O, ω x = 0) x hx => by
        rw [Pi.smul_apply, h x hx, smul_zero] }
  | n + 1 =>
    { carrier := {ω | ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
        ContMDiffFormOn I ∞ α O ∧ ∀ x ∈ O, mextDeriv I α x = ω x}
      zero_mem' := ⟨fun _ => 0, .zero, fun _ _ => mextDeriv_zero⟩
      add_mem' := by
        rintro ω ω' ⟨α, h1, h2⟩ ⟨α', h1', h2'⟩
        exact ⟨_, h1.add h1', fun x hx =>
          (mextDeriv_add (h1.mdifferentiableFormAt hO (by simp) hx)
            (h1'.mdifferentiableFormAt hO (by simp) hx)).trans (congrArg₂ _ (h2 x hx) (h2' x hx))⟩
      smul_mem' := by
        rintro c ω ⟨α, h1, h2⟩
        exact ⟨_, h1.const_smul c, fun x hx =>
          (mextDeriv_const_smul c).trans (congrArg _ (h2 x hx))⟩ }

section basic

variable {hO : IsOpen O} {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem mem_closedForms_iff : ω ∈ closedForms I F n 𝕜 hO ↔
    ContMDiffFormOn I ∞ ω O ∧ ∀ x ∈ O, mextDeriv I ω x = 0 := Iff.rfl

theorem mem_exactForms_zero_iff {ω : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F} :
    ω ∈ exactForms I F 𝕜 hO 0 ↔ ∀ x ∈ O, ω x = 0 := Iff.rfl

theorem mem_exactForms_succ_iff {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} :
    ω ∈ exactForms I F 𝕜 hO (n + 1) ↔ ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ContMDiffFormOn I ∞ α O ∧ ∀ x ∈ O, mextDeriv I α x = ω x := Iff.rfl

/-- Whether a form is closed on `O` depends only on its values on `O`. -/
theorem mem_closedForms_congr (hω : ω ∈ closedForms I F n 𝕜 hO) (h : ∀ x ∈ O, ω' x = ω x) :
    ω' ∈ closedForms I F n 𝕜 hO :=
  ⟨hω.1.congr h, fun x hx =>
    (mextDeriv_congr (Filter.eventually_of_mem (hO.mem_nhds hx) h)).trans (hω.2 x hx)⟩

/-- A form that is zero on `O` is exact on `O`. -/
theorem mem_exactForms_of_eqOn_zero : ∀ {n : ℕ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F},
    (∀ x ∈ O, ω x = 0) → ω ∈ exactForms I F 𝕜 hO n
  | 0, _, h => h
  | _ + 1, _, h => ⟨fun _ => 0, .zero, fun x hx => mextDeriv_zero.trans (h x hx).symm⟩

/-- **Exact forms are closed.** -/
theorem exactForms_le_closedForms (hO : IsOpen O) :
    ∀ n : ℕ, exactForms I F 𝕜 hO n ≤ closedForms I F n 𝕜 hO
  | 0 => fun _ h => mem_closedForms_congr (zero_mem _) h
  | _ + 1 => fun _ ⟨_, h1, h2⟩ => mem_closedForms_congr
      ⟨h1.mextDeriv hO le_rfl, fun _ hx => mextDeriv_mextDeriv h1 hO (by simp) hx⟩
      fun x hx => (h2 x hx).symm

/-- A form that is closed on `V` is closed on every open subset of `V`. -/
theorem closedForms_mono {hV : IsOpen V} (hU : IsOpen U) (h : U ⊆ V) :
    closedForms I F n 𝕜 hV ≤ closedForms I F n 𝕜 hU :=
  fun _ hω => ⟨hω.1.mono h, fun x hx => hω.2 x (h hx)⟩

/-- A form that is exact on `V` is exact on every open subset of `V`. -/
theorem exactForms_mono {hV : IsOpen V} (hU : IsOpen U) (h : U ⊆ V) :
    ∀ n : ℕ, exactForms I F 𝕜 hV n ≤ exactForms I F 𝕜 hU n
  | 0 => fun _ (hω : ∀ x ∈ V, _) x hx => hω x (h hx)
  | _ + 1 => fun _ ⟨α, h1, h2⟩ => ⟨α, h1.mono h, fun x hx => h2 x (h hx)⟩

end basic

/-! ### The cohomology of an open set -/

variable (I F n 𝕜) in
/-- **The de Rham cohomology of an open set** `O` in degree `n`, with coefficients in `F`: the
closed smooth forms on `O` modulo the exact ones. In degree 0 a closed form is a locally constant
function, and two such functions have the same class if they are equal on `O`. -/
abbrev DeRhamCohomologyOn (hO : IsOpen O) : Type _ :=
  closedForms I F n 𝕜 hO ⧸ (exactForms I F 𝕜 hO n).comap (closedForms I F n 𝕜 hO).subtype

namespace DeRhamCohomologyOn

variable {hO : IsOpen O} {hU : IsOpen U} {hV : IsOpen V}

/-- The class of a closed form. -/
noncomputable def mk : closedForms I F n 𝕜 hO →ₗ[𝕜] DeRhamCohomologyOn I F n 𝕜 hO := Submodule.mkQ _

theorem mk_surjective : Function.Surjective (mk : closedForms I F n 𝕜 hO →ₗ[𝕜] _) :=
  Submodule.mkQ_surjective _

theorem mk_eq_zero_iff {ω : closedForms I F n 𝕜 hO} :
    mk ω = 0 ↔ (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈ exactForms I F 𝕜 hO n :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_eq_mk_iff {ω ω' : closedForms I F n 𝕜 hO} : mk ω = mk ω' ↔
    (ω - ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈ exactForms I F 𝕜 hO n :=
  Submodule.Quotient.eq _

/-- Closed forms that are equal on `O` have the same class. -/
theorem mk_eq_mk_of_eqOn {ω ω' : closedForms I F n 𝕜 hO}
    (h : ∀ x ∈ O, (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) x = ω'.1 x) : mk ω = mk ω' :=
  mk_eq_mk_iff.2 (mem_exactForms_of_eqOn_zero fun x hx => sub_eq_zero.2 (h x hx))

/-- The class of a form of positive degree is zero if and only if the form is `dα` on `O`. -/
theorem mk_succ_eq_zero_iff {ω : closedForms I F (n + 1) 𝕜 hO} :
    mk ω = 0 ↔ ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ContMDiffFormOn I ∞ α O ∧ ∀ x ∈ O, mextDeriv I α x = ω.1 x := mk_eq_zero_iff

/-- In degree 0 the class of a form is zero if and only if the form is zero on `O`. -/
theorem mk_zero_eq_zero_iff {ω : closedForms I F 0 𝕜 hO} : mk ω = 0 ↔ ∀ x ∈ O, ω.1 x = 0 :=
  mk_eq_zero_iff

/-- The cohomology in degree `n + 1` is zero if and only if every closed form is exact. -/
theorem subsingleton_succ_iff : Subsingleton (DeRhamCohomologyOn I F (n + 1) 𝕜 hO) ↔
    ∀ ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ ω O →
      (∀ x ∈ O, mextDeriv I ω x = 0) → ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
        ContMDiffFormOn I ∞ α O ∧ ∀ x ∈ O, mextDeriv I α x = ω x := by
  refine ⟨fun h ω h1 h2 => mk_succ_eq_zero_iff.1
    (Subsingleton.elim (mk (𝕜 := 𝕜) (hO := hO) ⟨ω, h1, h2⟩) 0),
    fun h => subsingleton_of_forall_eq 0 fun c => ?_⟩
  obtain ⟨ω, rfl⟩ := mk_surjective c
  exact mk_succ_eq_zero_iff.2 (h ω.1 ω.2.1 ω.2.2)

/-- There is no cohomology in degrees greater than the dimension of the manifold. -/
theorem subsingleton_of_finrank_lt [FiniteDimensional ℝ E] (hn : finrank ℝ E < n) (hO : IsOpen O) :
    Subsingleton (DeRhamCohomologyOn I F n 𝕜 hO) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨ω, rfl⟩ := mk_surjective c
  exact mk_eq_zero_iff.2 (mem_exactForms_of_eqOn_zero fun x _ =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := E) hn (ω.1 x))

end DeRhamCohomologyOn

/-! ### Pullback -/

section pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {f : M → N} {g : N → P}

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The pullback by a composition, at one point; see `mpullbackForm_comp` for maps that are
differentiable everywhere. -/
theorem mpullbackForm_comp_apply {x : M} (hg : MDifferentiableAt J K g (f x))
    (hf : MDifferentiableAt I J f x) (ω : ∀ x : P, TangentSpace K x [⋀^Fin n]→L[ℝ] F) :
    mpullbackForm I K (g ∘ f) ω x = mpullbackForm I J f (mpullbackForm J K g ω) x := by
  rw [mpullbackForm, mfderiv_comp x hg hf]
  rfl

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The pullback depends only on the values of the map near the point. -/
theorem mpullbackForm_congr {f' : M → N} {x : M} (h : f =ᶠ[𝓝 x] f')
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F) :
    mpullbackForm I J f ω x = mpullbackForm I J f' ω x := by
  have h1 : ∀ y, f x = y → ∀ w : Fin n → E', ω (f x) w = ω y w := by
    rintro _ rfl _
    rfl
  ext v
  refine (h1 _ h.eq_of_nhds fun i => (mfderiv I J f x (v i) : E')).trans ?_
  exact congrArg (ω (f' x)) (funext fun i =>
    congrArg (fun L : E →L[ℝ] E' => L (v i)) h.mfderiv_eq)

variable (I F n 𝕜 J) in
/-- The pullback of forms by a map, as a linear map. -/
noncomputable def mpullbackFormₗ (f : M → N) : (∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F) →ₗ[𝕜]
    ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F where
  toFun := mpullbackForm I J f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsManifold J ∞ N] [BoundarylessManifold J N] [IsManifold K ∞ P] [BoundarylessManifold K P]
  {hU : IsOpen U} {V : Set N} {hV : IsOpen V} {W : Set P} {hW : IsOpen W}

theorem mpullbackForm_mem_closedForms (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V)
    {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F} (hω : ω ∈ closedForms J F n 𝕜 hV) :
    mpullbackForm I J f ω ∈ closedForms I F n 𝕜 hU := by
  refine ⟨hω.1.mpullbackForm hV hU hf le_rfl le_rfl hfUV, fun x hx => ?_⟩
  rw [mextDeriv_mpullbackForm (hω.1.mdifferentiableFormAt hV (by simp) (hfUV hx))
    ((hf.contMDiffAt (hU.mem_nhds hx)).of_le (by norm_cast)), mpullbackForm,
    hω.2 _ (hfUV hx)]
  rfl

theorem mpullbackForm_mem_exactForms (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) :
    ∀ {n : ℕ} {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}, ω ∈ exactForms J F 𝕜 hV n →
      mpullbackForm I J f ω ∈ exactForms I F 𝕜 hU n
  | 0, ω, (h : ∀ x ∈ V, ω x = 0) => fun x hx => by
    rw [mpullbackForm, h _ (hfUV hx)]
    rfl
  | _ + 1, ω, ⟨α, h1, h2⟩ => by
    refine ⟨_, h1.mpullbackForm hV hU hf le_rfl le_rfl hfUV, fun x hx => ?_⟩
    rw [mextDeriv_mpullbackForm (h1.mdifferentiableFormAt hV (by simp) (hfUV hx))
      ((hf.contMDiffAt (hU.mem_nhds hx)).of_le (by norm_cast)), mpullbackForm,
      h2 _ (hfUV hx), mpullbackForm]

/-- The pullback of a smooth form on `N` by a smooth map `f : M → N` is smooth. -/
theorem ContMDiffFormOn.mpullbackForm_univ (hf : ContMDiff I J ∞ f)
    {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F} (hω : ContMDiffFormOn J ∞ ω univ) :
    ContMDiffFormOn I ∞ (_root_.mpullbackForm I J f ω) univ :=
  hω.mpullbackForm isOpen_univ isOpen_univ hf.contMDiffOn le_rfl le_rfl (mapsTo_univ f univ)

/-- The pullback of a closed form is closed. -/
theorem mextDeriv_mpullbackForm_eq_zero (hf : ContMDiff I J ∞ f)
    {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F} (hω : ContMDiffFormOn J ∞ ω univ)
    (h : mextDeriv J ω = 0) : mextDeriv I (mpullbackForm I J f ω) = 0 :=
  funext fun x => (mpullbackForm_mem_closedForms (𝕜 := ℝ) (hU := isOpen_univ) (hV := isOpen_univ)
    hf.contMDiffOn (mapsTo_univ f univ) ⟨hω, fun x _ => congrFun h x⟩).2 x trivial

namespace DeRhamCohomologyOn

/-- **The pullback in cohomology** by a smooth map `f` of the open set `U` to the open set `V`. -/
noncomputable def map (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) :
    DeRhamCohomologyOn J F n 𝕜 hV →ₗ[𝕜] DeRhamCohomologyOn I F n 𝕜 hU :=
  Submodule.mapQ _ _ ((mpullbackFormₗ I F n 𝕜 J f).restrict fun _ h =>
    mpullbackForm_mem_closedForms hf hfUV h) fun _ h => mpullbackForm_mem_exactForms hf hfUV h

theorem map_mk (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) (ω : closedForms J F n 𝕜 hV) :
    map (hU := hU) hf hfUV (mk ω) =
      mk ⟨mpullbackForm I J f ω.1, mpullbackForm_mem_closedForms hf hfUV ω.2⟩ := rfl

theorem map_comp (hg : ContMDiffOn J K ∞ g V) (hgVW : MapsTo g V W) (hf : ContMDiffOn I J ∞ f U)
    (hfUV : MapsTo f U V) (c : DeRhamCohomologyOn K F n 𝕜 hW) :
    map (hU := hU) (hg.comp hf hfUV) (hgVW.comp hfUV) c =
      map hf hfUV (map (hU := hV) hg hgVW c) := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rw [map_mk, map_mk, map_mk]
  exact mk_eq_mk_of_eqOn fun x hx => mpullbackForm_comp_apply
    ((hg.contMDiffAt (hV.mem_nhds (hfUV hx))).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) ω.1

/-- The pullback depends only on the values of the map on `U`. -/
theorem map_congr {f' : M → N}
    (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) (hf' : ContMDiffOn I J ∞ f' U)
    (hfUV' : MapsTo f' U V) (h : EqOn f f' U) (c : DeRhamCohomologyOn J F n 𝕜 hV) :
    map (hU := hU) hf hfUV c = map hf' hfUV' c := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rw [map_mk, map_mk]
  exact mk_eq_mk_of_eqOn fun x hx =>
    mpullbackForm_congr (h.eventuallyEq_of_mem (hU.mem_nhds hx)) ω.1

end DeRhamCohomologyOn

end pullback

namespace DeRhamCohomologyOn

variable {hO : IsOpen O} {hU : IsOpen U} {hV : IsOpen V} {hW : IsOpen W}

/-- **The restriction** of cohomology classes to a smaller open set. -/
noncomputable def restrict (h : U ⊆ V) :
    DeRhamCohomologyOn I F n 𝕜 hV →ₗ[𝕜] DeRhamCohomologyOn I F n 𝕜 hU :=
  Submodule.mapQ _ _ (Submodule.inclusion (closedForms_mono hU h)) fun _ hω =>
    exactForms_mono hU h n hω

theorem restrict_mk (h : U ⊆ V) (ω : closedForms I F n 𝕜 hV) :
    restrict (hU := hU) h (mk ω) = mk ⟨ω.1, closedForms_mono hU h ω.2⟩ := rfl

/-- The restriction is the pullback by the identity. -/
theorem restrict_eq_map (h : U ⊆ V) :
    (restrict h : DeRhamCohomologyOn I F n 𝕜 hV →ₗ[𝕜] DeRhamCohomologyOn I F n 𝕜 hU) =
      map contMDiffOn_id h := by
  ext ω
  refine mk_eq_mk_of_eqOn fun x _ => ?_
  exact (congrFun (mpullbackForm_id ω.1) x).symm

@[simp]
theorem restrict_self (c : DeRhamCohomologyOn I F n 𝕜 hU) : restrict subset_rfl c = c := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

theorem restrict_restrict (h : U ⊆ V) (h' : V ⊆ W) (c : DeRhamCohomologyOn I F n 𝕜 hW) :
    restrict (hU := hU) h (restrict (hU := hV) h' c) = restrict (h.trans h') c := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

theorem map_id (c : DeRhamCohomologyOn I F n 𝕜 hU) :
    map contMDiffOn_id (mapsTo_id U) c = c :=
  (DFunLike.congr_fun (restrict_eq_map subset_rfl) c).symm.trans (restrict_self c)

end DeRhamCohomologyOn

/-! ### The cohomology of a manifold -/

variable (I M F n 𝕜) in
/-- **The de Rham cohomology** of the smooth manifold `M` in degree `n`, with coefficients in `F`:
the closed smooth forms modulo the exact ones. The class of a form is `DeRhamCohomology.of`. -/
abbrev DeRhamCohomology : Type _ := DeRhamCohomologyOn I F n 𝕜 (isOpen_univ : IsOpen (univ : Set M))

namespace DeRhamCohomology

variable {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

variable (𝕜) in
/-- **The class of a closed form** `ω`. -/
noncomputable def of (hω : ContMDiffFormOn I ∞ ω univ) (h : mextDeriv I ω = 0) :
    DeRhamCohomology I M F n 𝕜 := .mk ⟨ω, hω, fun x _ => congrFun h x⟩

/-- Every class is the class of a closed form. -/
theorem exists_of_eq (c : DeRhamCohomology I M F n 𝕜) :
    ∃ (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (hω : ContMDiffFormOn I ∞ ω univ)
      (h : mextDeriv I ω = 0), of 𝕜 hω h = c := by
  obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective c
  exact ⟨ω.1, ω.2.1, funext fun x => ω.2.2 x trivial, rfl⟩

/-- **The class of `ω` is zero if and only if `ω = dα`** with a smooth form `α`. -/
theorem of_eq_zero_iff {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {hω : ContMDiffFormOn I ∞ ω univ} {h : mextDeriv I ω = 0} :
    of 𝕜 hω h = 0 ↔ ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ContMDiffFormOn I ∞ α univ ∧ mextDeriv I α = ω :=
  DeRhamCohomologyOn.mk_succ_eq_zero_iff.trans
    (exists_congr fun _ => and_congr_right fun _ => by simp [funext_iff])

/-- Two closed forms have the same class if and only if they differ by a form `dα`. -/
theorem of_eq_of_iff {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {hω : ContMDiffFormOn I ∞ ω univ} {h : mextDeriv I ω = 0} {hω' : ContMDiffFormOn I ∞ ω' univ}
    {h' : mextDeriv I ω' = 0} :
    of 𝕜 hω h = of 𝕜 hω' h' ↔ ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ContMDiffFormOn I ∞ α univ ∧ ω = ω' + mextDeriv I α :=
  DeRhamCohomologyOn.mk_eq_mk_iff.trans (exists_congr fun _ => and_congr_right fun _ => by
    simp only [mem_univ, true_implies, funext_iff, Pi.add_apply, Pi.sub_apply]
    exact forall_congr' fun x => eq_comm.trans sub_eq_iff_eq_add')

/-- In degree 0 different functions have different classes. -/
theorem of_zero_eq_zero_iff {ω : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F}
    {hω : ContMDiffFormOn I ∞ ω univ} {h : mextDeriv I ω = 0} : of 𝕜 hω h = 0 ↔ ω = 0 :=
  DeRhamCohomologyOn.mk_zero_eq_zero_iff.trans (by simp [funext_iff])

theorem of_add (hω : ContMDiffFormOn I ∞ ω univ) (h : mextDeriv I ω = 0)
    (hω' : ContMDiffFormOn I ∞ ω' univ) (h' : mextDeriv I ω' = 0)
    (h'' : mextDeriv I (fun x => ω x + ω' x) = 0) :
    of 𝕜 (hω.add hω') h'' = of 𝕜 hω h + of 𝕜 hω' h' := rfl

theorem of_const_smul (c : 𝕜) (hω : ContMDiffFormOn I ∞ ω univ) (h : mextDeriv I ω = 0)
    (h' : mextDeriv I (fun x => c • ω x) = 0) : of 𝕜 (hω.const_smul c) h' = c • of 𝕜 hω h := rfl

section map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [IsManifold K ∞ P] [BoundarylessManifold K P]
  {f : M → N} {g : N → P}

/-- **The pullback in cohomology** by a smooth map `f : M → N`. -/
noncomputable def map (hf : ContMDiff I J ∞ f) :
    DeRhamCohomology J N F n 𝕜 →ₗ[𝕜] DeRhamCohomology I M F n 𝕜 :=
  DeRhamCohomologyOn.map hf.contMDiffOn (mapsTo_univ f univ)

/-- The pullback of the class of `ω` is the class of `f^* ω`. -/
theorem map_of (hf : ContMDiff I J ∞ f) {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    (hω : ContMDiffFormOn J ∞ ω univ) (h : mextDeriv J ω = 0) : map hf (of 𝕜 hω h) =
      of 𝕜 (hω.mpullbackForm_univ hf) (mextDeriv_mpullbackForm_eq_zero hf hω h) := rfl

@[simp]
theorem map_id (c : DeRhamCohomology I M F n 𝕜) : map contMDiff_id c = c :=
  DeRhamCohomologyOn.map_id c

theorem map_comp (hg : ContMDiff J K ∞ g) (hf : ContMDiff I J ∞ f)
    (c : DeRhamCohomology K P F n 𝕜) : map (hg.comp hf) c = map hf (map hg c) :=
  DeRhamCohomologyOn.map_comp (hV := isOpen_univ) hg.contMDiffOn (mapsTo_univ g univ)
    hf.contMDiffOn (mapsTo_univ f univ) c

variable (F n 𝕜) in
/-- **Diffeomorphic manifolds have isomorphic cohomology.** -/
noncomputable def congr (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    DeRhamCohomology J N F n 𝕜 ≃ₗ[𝕜] DeRhamCohomology I M F n 𝕜 :=
  have h1 (c : DeRhamCohomology J N F n 𝕜) :
      map Φ.symm.contMDiff (map Φ.contMDiff c) = c := by
    rw [← map_comp]
    refine (DeRhamCohomologyOn.map_congr _ _ contMDiffOn_id (mapsTo_id univ)
      (fun x _ => Φ.apply_symm_apply x) c).trans (DeRhamCohomologyOn.map_id c)
  have h2 (c : DeRhamCohomology I M F n 𝕜) :
      map Φ.contMDiff (map Φ.symm.contMDiff c) = c := by
    rw [← map_comp]
    refine (DeRhamCohomologyOn.map_congr _ _ contMDiffOn_id (mapsTo_id univ)
      (fun x _ => Φ.symm_apply_apply x) c).trans (DeRhamCohomologyOn.map_id c)
  .ofLinearMap (map Φ.contMDiff) (map Φ.symm.contMDiff) (LinearMap.ext h2) (LinearMap.ext h1)

theorem congr_apply (Φ : M ≃ₘ^∞⟮I, J⟯ N) (c : DeRhamCohomology J N F n 𝕜) :
    congr F n 𝕜 Φ c = map Φ.contMDiff c := rfl

end map

end DeRhamCohomology

/-! ### Open subsets as manifolds -/

variable (I F n 𝕜) in
/-- **The cohomology of an open set** `O ⊆ M` **is the cohomology of the manifold** `O`. The
isomorphism is the pullback under the inclusion. -/
noncomputable def DeRhamCohomologyOn.opensEquiv (O : TopologicalSpace.Opens M) :
    DeRhamCohomologyOn I F n 𝕜 O.isOpen ≃ₗ[𝕜] DeRhamCohomology I O F n 𝕜 :=
  .ofBijective (map (hU := isOpen_univ) contMDiff_subtypeVal.contMDiffOn fun x _ => x.2) <| by
    classical
    cases isEmpty_or_nonempty O with
    | inl h =>
      have h1 (c : DeRhamCohomologyOn I F n 𝕜 O.isOpen) : c = 0 := by
        obtain ⟨ω, rfl⟩ := mk_surjective c
        exact mk_eq_zero_iff.2 (mem_exactForms_of_eqOn_zero fun x hx => h.elim ⟨x, hx⟩)
      have h2 (c : DeRhamCohomology I O F n 𝕜) : c = 0 := by
        obtain ⟨ω, rfl⟩ := mk_surjective c
        exact mk_eq_zero_iff.2 (mem_exactForms_of_eqOn_zero fun x _ => h.elim x)
      exact ⟨fun a b _ => (h1 a).trans (h1 b).symm, fun c => ⟨0, (map_zero _).trans (h2 c).symm⟩⟩
    | inr h =>
      let g (x : M) : O := if hx : x ∈ O then ⟨x, hx⟩ else h.some
      have hg (x : M) (hx : x ∈ O) : (g x : M) = x := congrArg Subtype.val (dite_eq_left hx)
      have h1 : ContMDiffOn I I ∞ g O := fun x hx =>
        (ContMDiffWithinAt.subtypeVal_comp_iff O g O x).1 (contMDiffWithinAt_id.congr hg (hg x hx))
      refine Function.bijective_iff_has_inverse.2
        ⟨map (hV := isOpen_univ) h1 (mapsTo_univ g O), fun c => ?_, fun c => ?_⟩
      · refine (map_comp (hV := isOpen_univ) contMDiff_subtypeVal.contMDiffOn (fun x _ => x.2) h1
          (mapsTo_univ g O) c).symm.trans ((map_congr _ _ contMDiffOn_id (mapsTo_id _) hg c).trans
            (map_id c))
      · refine (map_comp h1 (mapsTo_univ g O) (hU := isOpen_univ) contMDiff_subtypeVal.contMDiffOn
          (fun x _ => x.2) c).symm.trans ((map_congr _ _ contMDiffOn_id (mapsTo_id _)
            (fun x _ => Subtype.ext (hg x x.2)) c).trans (map_id c))

theorem DeRhamCohomologyOn.opensEquiv_apply (O : TopologicalSpace.Opens M)
    (c : DeRhamCohomologyOn I F n 𝕜 O.isOpen) : opensEquiv I F n 𝕜 O c =
      map (hU := isOpen_univ) contMDiff_subtypeVal.contMDiffOn (fun x _ => x.2) c := rfl

/-! ### Degree zero -/

section zero

variable {hO : IsOpen O} {ω : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F}

/-- **A closed form of degree 0 is a locally constant function.** -/
theorem eventually_eq_of_mem_closedForms (hω : ω ∈ closedForms I F 0 𝕜 hO) {x : M} (hx : x ∈ O) :
    ∀ᶠ y in 𝓝 x, ω y 0 = ω x 0 := by
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  set e := interiorChartAt I x
  have hO' := isOpen_chartSet e hO
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hO' (e x) (mem_chartSet_of_mem hxe hx)
  have h2 : ContDiffOn ℝ ∞ (formInChart I e ω) (Metric.ball (e x) r) := (hω.1 e he).mono h1
  have h3 : EqOn (fderiv ℝ (formInChart I e ω)) 0 (Metric.ball (e x) r) := fun y hy => by
    have h4 : extDeriv (formInChart I e ω) y = 0 := by
      rw [← formInChart_mextDeriv he ω (h1 hy).1, formInChart, hω.2 _ (h1 hy).2]
      rfl
    ext1 X
    rw [← ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_zero]
    exact (congrArg (fun α : E [⋀^Fin 1]→L[ℝ] F => α.curryLeft X) h4).trans rfl
  have h5 : ∀ y ∈ Metric.ball (e x) r, formInChart I e ω y = formInChart I e ω (e x) := fun y hy =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (h2.differentiableOn (by simp)) h3 hy (Metric.mem_ball_self hr)
  filter_upwards [e.open_source.mem_nhds hxe,
    (e.continuousAt hxe).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with y hy hy'
  have h7 : ∀ z ∈ e.source, formInChart I e ω (e z) 0 = ω z 0 := fun z hz =>
    (congrArg (ω (e.symm (e z))) (Subsingleton.elim _ _)).trans
      (congrArg (fun p => ω p 0) (e.left_inv hz))
  rw [← h7 y hy, ← h7 x hxe, h5 _ hy']

/-- A locally constant function on `O`, extended by zero, is a closed form of degree 0. -/
theorem mzeroForm_mem_closedForms {u : M → F} (h : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, u y = u x) :
    mzeroForm I u ∈ closedForms I F 0 𝕜 hO := by
  have h1 : ContMDiffOn I 𝓘(ℝ, F) ∞ u O := fun x hx =>
    ((contMDiffAt_const (c := u x)).congr_of_eventuallyEq (h x hx)).contMDiffWithinAt
  refine ⟨(contMDiffFormOn_mzeroForm_iff hO le_rfl).2 h1, fun x hx => ?_⟩
  have h2 : mextDeriv I (mzeroForm I u) x = mextDeriv I (mzeroForm I fun _ : M => u x) x :=
    mextDeriv_congr ((h x hx).mono fun y hy => ContinuousAlternatingMap.ext fun _ => hy)
  rw [h2, mextDeriv_mzeroForm]
  ext v
  exact DFunLike.congr_fun (mfderiv_const (I := I) (I' := 𝓘(ℝ, F)) (c := u x) (x := x)) (v 0)

namespace DeRhamCohomologyOn

/-- The value of a class of degree 0 at a point of `O`. -/
private noncomputable def toLocallyConstant (hO : IsOpen O) :
    closedForms I F 0 𝕜 hO →ₗ[𝕜] LocallyConstant O F where
  toFun ω := ⟨fun x => ω.1 x 0, (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    continuous_subtypeVal.continuousAt.eventually (eventually_eq_of_mem_closedForms ω.2 x.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
variable (I F 𝕜) in
/-- **The cohomology of degree 0 is the space of locally constant functions.** -/
noncomputable def zeroEquiv (hO : IsOpen O) :
    DeRhamCohomologyOn I F 0 𝕜 hO ≃ₗ[𝕜] LocallyConstant O F :=
  .ofBijective (Submodule.liftQ ((exactForms I F 𝕜 hO 0).comap (closedForms I F 0 𝕜 hO).subtype)
    (toLocallyConstant hO) fun ω h => LinearMap.mem_ker.2 (LocallyConstant.ext fun x =>
      DFunLike.congr_fun ((mem_exactForms_zero_iff (𝕜 := 𝕜) (hO := hO)).1 h x x.2) 0)) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c h
      obtain ⟨ω, rfl⟩ := mk_surjective c
      refine mk_zero_eq_zero_iff.2 fun x hx => ContinuousAlternatingMap.ext fun w => ?_
      rw [Subsingleton.elim w 0]
      exact DFunLike.congr_fun (f := toLocallyConstant hO ω) (g := 0) h ⟨x, hx⟩
    · intro u
      let v : M → F := fun x => if h : x ∈ O then u ⟨x, h⟩ else 0
      have hv (x : O) : v x = u x := dite_eq_left x.2
      have h1 : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, v y = v x := fun x hx => by
        have h2 := (IsLocallyConstant.iff_eventually_eq u).1 u.isLocallyConstant ⟨x, hx⟩
        rw [nhds_subtype_eq_comap, eventually_comap] at h2
        filter_upwards [h2, hO.mem_nhds hx] with y hy hyO
        rw [hv ⟨y, hyO⟩, hv ⟨x, hx⟩]
        exact hy ⟨y, hyO⟩ rfl
      exact ⟨mk ⟨_, mzeroForm_mem_closedForms h1⟩, LocallyConstant.ext hv⟩

theorem zeroEquiv_mk (ω : closedForms I F 0 𝕜 hO) (x : O) :
    zeroEquiv I F 𝕜 hO (mk ω) x = ω.1 x 0 := rfl

/-- **On a connected set the closed forms of degree 0 are the constant functions.** -/
theorem exists_eq_const (hOc : IsPreconnected O) (hω : ω ∈ closedForms I F 0 𝕜 hO) :
    ∃ c : F, ∀ x ∈ O, ω x = mzeroForm I (fun _ => c) x := by
  obtain rfl | ⟨x₀, hx₀⟩ := O.eq_empty_or_nonempty
  · exact ⟨0, fun _ h => h.elim⟩
  refine ⟨ω x₀ 0, fun x hx => ContinuousAlternatingMap.ext fun w => ?_⟩
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hOc
  rw [Subsingleton.elim w 0]
  exact (toLocallyConstant hO ⟨ω, hω⟩).apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩

/-- **The cohomology of degree 0 of a connected set** is `F`: the class of a function is mapped to
its value at a point `x₀`. -/
noncomputable def zeroEquivOfIsPreconnected (hO : IsOpen O) (hOc : IsPreconnected O) {x₀ : M}
    (hx₀ : x₀ ∈ O) : DeRhamCohomologyOn I F 0 𝕜 hO ≃ₗ[𝕜] F :=
  (zeroEquiv I F 𝕜 hO).trans <| .symm <| .ofBijective (LocallyConstant.constₗ 𝕜) <| by
    have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hOc
    exact ⟨fun a b h => DFunLike.congr_fun h (⟨x₀, hx₀⟩ : O), fun u =>
      ⟨u ⟨x₀, hx₀⟩, LocallyConstant.ext fun x => u.apply_eq_of_preconnectedSpace _ _⟩⟩

theorem zeroEquivOfIsPreconnected_mk (hOc : IsPreconnected O) {x₀ : M} (hx₀ : x₀ ∈ O)
    (ω : closedForms I F 0 𝕜 hO) : zeroEquivOfIsPreconnected hO hOc hx₀ (mk ω) = ω.1 x₀ 0 := by
  rw [zeroEquivOfIsPreconnected, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hOc
  exact LocallyConstant.ext fun x =>
    ((zeroEquiv I F 𝕜 hO (mk ω)).apply_eq_of_preconnectedSpace x ⟨x₀, hx₀⟩).trans rfl

/-- For a nonempty connected set the cohomology of degree 0 has the dimension of `F`. -/
theorem finrank_zero (hO : IsOpen O) (hOc : IsPreconnected O) (hne : O.Nonempty) :
    finrank 𝕜 (DeRhamCohomologyOn I F 0 𝕜 hO) = finrank 𝕜 F :=
  (zeroEquivOfIsPreconnected hO hOc hne.some_mem).finrank_eq

end DeRhamCohomologyOn

namespace DeRhamCohomology

variable (I M F 𝕜) in
/-- **The cohomology of degree 0 of a manifold** is the space of locally constant functions. -/
noncomputable def zeroEquiv : DeRhamCohomology I M F 0 𝕜 ≃ₗ[𝕜] LocallyConstant M F :=
  (DeRhamCohomologyOn.zeroEquiv I F 𝕜 isOpen_univ).trans
    (LocallyConstant.congrLeftₗ 𝕜 (Homeomorph.Set.univ M))

theorem zeroEquiv_of (hω : ContMDiffFormOn I ∞ ω univ) (h : mextDeriv I ω = 0) (x : M) :
    zeroEquiv I M F 𝕜 (of 𝕜 hω h) x = ω x 0 := rfl

variable (I M F 𝕜) in
/-- For a connected manifold the cohomology of degree 0 has the dimension of `F`. -/
theorem finrank_zero [ConnectedSpace M] : finrank 𝕜 (DeRhamCohomology I M F 0 𝕜) = finrank 𝕜 F :=
  DeRhamCohomologyOn.finrank_zero isOpen_univ isPreconnected_univ univ_nonempty

end DeRhamCohomology

end zero

/-! ### Poincaré's lemma -/

section poincare

variable [FiniteDimensional ℝ E] [CompleteSpace F] {e : OpenPartialHomeomorph M E} {D : Set E}

/-- **Poincaré's lemma** for smooth forms: a closed smooth form of positive degree on the part `U`
of a chart that corresponds to a convex open set `D` is `dα` with a smooth form `α` on `U`. -/
theorem exists_contMDiffFormOn_mextDeriv_eq_of_convex (he : IsSmoothChart I e) (hD : IsOpen D)
    (hc : Convex ℝ D) (hDe : D ⊆ e.target) {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : ContMDiffFormOn I ∞ ω (e.source ∩ e ⁻¹' D))
    (h0 : ∀ x ∈ e.source ∩ e ⁻¹' D, mextDeriv I ω x = 0) :
    ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ContMDiffFormOn I ∞ α (e.source ∩ e ⁻¹' D) ∧
        ∀ x ∈ e.source ∩ e ⁻¹' D, mextDeriv I α x = ω x := by
  obtain rfl | ⟨y₀, hy₀⟩ := D.eq_empty_or_nonempty
  · exact ⟨fun _ => 0, .zero, fun _ h => h.2.elim⟩
  borelize E
  have h1 : ContDiffOn ℝ ∞ (formInChart I e ω) D := by
    simpa only [chartSet_source_inter_preimage hDe] using hω e he
  have hB : ∀ᵐ y ∂Measure.dirac y₀, y ∈ ({y₀} : Set E) := by simp [ae_dirac_eq]
  have hBD : ({y₀} : Set E) ⊆ D := singleton_subset_iff.2 hy₀
  let β := coneForm (Measure.dirac y₀) (formInChart I e ω)
  have h2 : ContDiffOn ℝ ∞ β D := contDiffOn_coneForm hD hc isCompact_singleton hBD hB h1
  -- `dβ = ω` in the chart
  have h3 : ∀ y ∈ D, extDeriv β y = formInChart I e ω y := fun y hy => by
    have h4 : coneForm (Measure.dirac y₀) (extDeriv (formInChart I e ω)) y = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_prod_Icc_mem hB] with p hp
      have h5 : p.1 + p.2 • (y - p.1) ∈ D := hc.add_smul_sub_mem (hBD hp.1) hy hp.2
      have h6 : extDeriv (formInChart I e ω) (p.1 + p.2 • (y - p.1)) = 0 := by
        rw [← formInChart_mextDeriv he ω (hDe h5), formInChart,
          h0 _ ⟨e.map_target (hDe h5), by rwa [mem_preimage, e.right_inv (hDe h5)]⟩]
        rfl
      rw [coneIntegrand, h6]
      ext v
      simp
    have h7 := extDeriv_coneForm_add_coneForm_extDeriv hD hc isCompact_singleton hBD hB
      (h1.of_le (by simp)) hy
    rwa [h4, add_zero] at h7
  have h4 : ∀ x ∈ e.source ∩ e ⁻¹' D, formInChart I e (ofChart I e β) =ᶠ[𝓝 (e x)] β := fun x hx =>
    Filter.eventually_of_mem (hD.mem_nhds hx.2) fun y hy => formInChart_ofChart he β (hDe hy)
  refine ⟨ofChart I e β, .of_charts le_rfl fun x hx => ⟨e, he, hx.1,
    (h2.contDiffAt (hD.mem_nhds hx.2)).congr_of_eventuallyEq (h4 x hx)⟩, fun x hx => ?_⟩
  rw [mextDeriv_eq_iff he hx.1, (h4 x hx).extDeriv_eq, h3 _ hx.2]

/-- **A set that is convex in a chart has no cohomology in positive degree.** -/
theorem DeRhamCohomologyOn.subsingleton_of_convex (he : IsSmoothChart I e) (hD : IsOpen D)
    (hc : Convex ℝ D) (hDe : D ⊆ e.target) (hO : IsOpen (e.source ∩ e ⁻¹' D)) :
    Subsingleton (DeRhamCohomologyOn I F (n + 1) 𝕜 hO) :=
  subsingleton_succ_iff.2 fun _ => exists_contMDiffFormOn_mextDeriv_eq_of_convex he hD hc hDe

variable (E F n 𝕜) in
/-- **The cohomology of a vector space** is zero in positive degree. -/
theorem DeRhamCohomology.subsingleton_vectorSpace :
    Subsingleton (DeRhamCohomology 𝓘(ℝ, E) E F (n + 1) 𝕜) := by
  refine DeRhamCohomologyOn.subsingleton_succ_iff.2 fun ω h1 h2 => ?_
  have h3 := exists_contMDiffFormOn_mextDeriv_eq_of_convex (ω := ω)
    IsSmoothChart.refl isOpen_univ convex_univ (subset_univ _)
  simpa using h3 (by simpa using h1) (by simpa using h2)

/-- **Local exactness.** Every neighbourhood `O` of a point `x` contains an open neighbourhood `U`
of `x` on which the closed smooth forms of positive degree are exact and the closed forms of degree
0 are constant. -/
theorem exists_isOpen_forall_closedForms (hO : IsOpen O) {x : M} (hx : x ∈ O) :
    ∃ (U : Set M) (hU : IsOpen U), x ∈ U ∧ U ⊆ O ∧ IsPreconnected U ∧
      ∀ n, closedForms I F (n + 1) 𝕜 hU = exactForms I F 𝕜 hU (n + 1) := by
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  set e := interiorChartAt I x
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (isOpen_chartSet e hO) (e x)
    (mem_chartSet_of_mem hxe hx)
  have h2 : Metric.ball (e x) r ⊆ e.target := h1.trans inter_subset_left
  have h3 : e.source ∩ e ⁻¹' Metric.ball (e x) r = e.symm '' Metric.ball (e x) r :=
    (e.symm_image_eq_source_inter_preimage h2).symm
  refine ⟨_, e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hxe, Metric.mem_ball_self hr⟩,
    fun y hy => ?_, ?_, fun n => le_antisymm (fun ω hω => ?_) (exactForms_le_closedForms _ _)⟩
  · have h4 := (h1 hy.2).2
    rwa [mem_preimage, e.left_inv hy.1] at h4
  · rw [h3]
    exact (convex_ball _ _).isPreconnected.image _ (e.continuousOn_symm.mono h2)
  · exact exists_contMDiffFormOn_mextDeriv_eq_of_convex he Metric.isOpen_ball (convex_ball _ _) h2
      hω.1 hω.2

end poincare

/-! ### Partitions of unity -/

section partition

variable {ι : Type*} {s : Set M} {Q : ι → Set M}

/-- **A partition of unity joins smooth forms.** If `ρ` is a smooth partition of unity subordinate
to the open sets `Q i`, and `ω i` is a smooth form on `Q i ∩ O`, then `∑ i, ρ i • ω i` is a smooth
form on `O`. -/
theorem SmoothPartitionOfUnity.contMDiffFormOn_finsum_smul (ρ : SmoothPartitionOfUnity ι I M s)
    (hρ : ρ.IsSubordinate Q) (hQ : ∀ i, IsOpen (Q i)) (hO : IsOpen O)
    {ω : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hω : ∀ i, ContMDiffFormOn I ∞ (ω i) (Q i ∩ O)) :
    ContMDiffFormOn I ∞ (fun x => ∑ᶠ i, ρ i x • ω i x) O := by
  -- every summand is smooth
  have h1 (i : ι) : ContMDiffFormOn I ∞ (fun x => ρ i x • ω i x) O := by
    refine .of_locally le_rfl fun x hx => ?_
    by_cases hxi : x ∈ tsupport (ρ i)
    · exact ⟨Q i ∩ O, (hQ i).inter hO, ⟨hρ i hxi, hx⟩,
        (hω i).smul (ρ i).contMDiff.contMDiffOn le_rfl⟩
    · refine ⟨_, (isClosed_tsupport (ρ i)).isOpen_compl, hxi,
        ContMDiffFormOn.zero.congr fun y hy => ?_⟩
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  -- near every point the sum is finite
  refine .of_locally le_rfl fun x hx => ?_
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 (ρ.eventually_finsupport_subset x)
  refine ⟨V ∩ O, hVo.inter hO, ⟨hxV, hx⟩, (((ContMDiffFormOn.finset_sum (ρ.fintsupport x)
    fun i _ => h1 i).mono inter_subset_right).congr fun y hy => ?_)⟩
  exact finsum_eq_sum_of_support_subset _ fun i hi => hV hy.1 ((ρ.mem_finsupport y).2 fun h0 =>
    hi ((congrArg (· • ω i y) h0).trans (zero_smul ℝ _)))

/-- **The smooth forms have no Čech cohomology of degree 1.** Let `ω i j` be smooth forms on the
sets `Q i ∩ Q j` of an open cover of `M`, with `ω i j + ω j k = ω i k` on `Q i ∩ Q j ∩ Q k`. Then
there are smooth forms `α i` on `Q i` such that `ω i j = α j - α i` on `Q i ∩ Q j`. -/
theorem exists_contMDiffFormOn_sub_eq_of_cocycle [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (hQ : ∀ i, IsOpen (Q i)) (hcov : ⋃ i, Q i = univ)
    {ω : ι → ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hω : ∀ i j, ContMDiffFormOn I ∞ (ω i j) (Q i ∩ Q j))
    (h : ∀ i j k, ∀ x ∈ Q i ∩ Q j ∩ Q k, ω i j x + ω j k x = ω i k x) :
    ∃ α : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      (∀ i, ContMDiffFormOn I ∞ (α i) (Q i)) ∧
        ∀ i j, ∀ x ∈ Q i ∩ Q j, ω i j x = α j x - α i x := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ Q hQ hcov.ge
  refine ⟨fun j x => ∑ᶠ i, ρ i x • ω i j x, fun j =>
    ρ.contMDiffFormOn_finsum_smul hρ hQ (hQ j) fun i => hω i j, fun i j x hx => ?_⟩
  have hf (j : ι) : (Function.support fun k => ρ k x • ω k j x).Finite :=
    (ρ.finsupport x).finite_toSet.subset fun k hk => (ρ.mem_finsupport x).2 fun h0 =>
      hk ((congrArg (· • ω k j x) h0).trans (zero_smul ℝ _))
  rw [← finsum_sub_distrib (hf j) (hf i)]
  have h1 (k : ι) : ρ k x • ω k j x - ρ k x • ω k i x = ρ k x • ω i j x := by
    by_cases hk : x ∈ tsupport (ρ k)
    · rw [← smul_sub, ← h k i j x ⟨⟨hρ k hk, hx.1⟩, hx.2⟩, add_sub_cancel_left]
    · rw [image_eq_zero_of_notMem_tsupport hk]
      simp
  rw [finsum_congr h1, ← finsum_smul, ρ.sum_eq_one trivial, one_smul]

end partition

/-! ### Compact supports -/

variable (I F n 𝕜) in
/-- The closed smooth forms with compact support in `O`. -/
def compactClosedForms (O : Set M) : Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) where
  carrier := {ω | IsTestForm I O ω ∧ mextDeriv I ω = 0}
  zero_mem' := ⟨.zero, funext fun _ => mextDeriv_zero⟩
  add_mem' h h' := ⟨h.1.add h'.1, funext fun x =>
    (mextDeriv_add (h.1.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)
      (h'.1.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)).trans
        (by rw [h.2, h'.2, Pi.zero_apply, add_zero])⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, funext fun x =>
    (mextDeriv_const_smul c).trans (by rw [h.2, Pi.zero_apply, smul_zero])⟩

variable (I F 𝕜) in
/-- The forms `dα`, where `α` is a smooth form with compact support in `O`. In degree 0 only the
function zero is exact. -/
noncomputable def compactExactForms (O : Set M) :
    ∀ n : ℕ, Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
  | 0 => ⊥
  | n + 1 =>
    { carrier := {ω | ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
        IsTestForm I O α ∧ mextDeriv I α = ω}
      zero_mem' := ⟨fun _ => 0, .zero, funext fun _ => mextDeriv_zero⟩
      add_mem' := by
        rintro _ _ ⟨α, h1, rfl⟩ ⟨α', h1', rfl⟩
        exact ⟨_, h1.add h1', funext fun x => mextDeriv_add
          (h1.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)
          (h1'.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)⟩
      smul_mem' := by
        rintro c _ ⟨α, h1, rfl⟩
        exact ⟨_, h1.const_smul c, funext fun x => mextDeriv_const_smul c⟩ }

theorem compactExactForms_le_compactClosedForms (O : Set M) :
    ∀ n : ℕ, compactExactForms I F 𝕜 O n ≤ compactClosedForms I F n 𝕜 O
  | 0 => bot_le
  | _ + 1 => by
    rintro _ ⟨α, h, rfl⟩
    exact ⟨h.mextDeriv, funext fun x =>
      mextDeriv_mextDeriv h.contMDiffFormOn isOpen_univ (by simp) trivial⟩

variable (I F n 𝕜) in
/-- **The de Rham cohomology with compact supports** in the subset `O` of `M`: the closed smooth
forms with compact support in `O` modulo the forms `dα`, where `α` is smooth with compact support in
`O`. A form with compact support in `O` is given as a form on `M` that is zero outside `O`. The
definition is meant for open sets `O`. For another set it need not be the cohomology with compact
supports of the subspace: for a point of the line it is zero in all degrees. -/
abbrev DeRhamCohomologyCompact (O : Set M) : Type _ := compactClosedForms I F n 𝕜 O ⧸
  (compactExactForms I F 𝕜 O n).comap (compactClosedForms I F n 𝕜 O).subtype

namespace DeRhamCohomologyCompact

/-- The class of a closed form with compact support. -/
noncomputable def mk : compactClosedForms I F n 𝕜 O →ₗ[𝕜] DeRhamCohomologyCompact I F n 𝕜 O :=
  Submodule.mkQ _

theorem mk_surjective : Function.Surjective (mk : compactClosedForms I F n 𝕜 O →ₗ[𝕜] _) :=
  Submodule.mkQ_surjective _

/-- The class of a form of positive degree is zero if and only if the form is `dα`, where `α` has
compact support in `O`. -/
theorem mk_succ_eq_zero_iff {ω : compactClosedForms I F (n + 1) 𝕜 O} :
    mk ω = 0 ↔ ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      IsTestForm I O α ∧ mextDeriv I α = ω := Submodule.Quotient.mk_eq_zero _

theorem mk_zero_eq_zero_iff {ω : compactClosedForms I F 0 𝕜 O} : mk ω = 0 ↔ ω = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans Submodule.coe_eq_zero

/-- **Extension by zero**: cohomology classes with compact supports in `U` have compact supports in
every larger set. -/
noncomputable def extend (h : U ⊆ V) :
    DeRhamCohomologyCompact I F n 𝕜 U →ₗ[𝕜] DeRhamCohomologyCompact I F n 𝕜 V :=
  Submodule.mapQ _ _ (Submodule.inclusion fun _ hω => ⟨hω.1.mono h, hω.2⟩) fun ω hω => by
    cases n with
    | zero => exact hω
    | succ n => exact let ⟨α, h1, h2⟩ := hω; ⟨α, h1.mono h, h2⟩

theorem extend_mk (h : U ⊆ V) (ω : compactClosedForms I F n 𝕜 U) :
    extend h (mk ω) = mk ⟨ω.1, ω.2.1.mono h, ω.2.2⟩ := rfl

/-- The map to the cohomology without condition on the supports. -/
noncomputable def toDeRhamCohomologyOn (hO : IsOpen O) :
    DeRhamCohomologyCompact I F n 𝕜 O →ₗ[𝕜] DeRhamCohomologyOn I F n 𝕜 hO :=
  Submodule.mapQ _ _ (Submodule.inclusion fun _ hω =>
    ⟨hω.1.contMDiffFormOn.mono (subset_univ O), fun x _ => congrFun hω.2 x⟩) fun ω hω => by
    cases n with
    | zero => exact fun x _ => congrFun ((Submodule.mem_bot 𝕜).1 hω) x
    | succ n =>
      obtain ⟨α, h1, h2⟩ := hω
      exact ⟨α, h1.contMDiffFormOn.mono (subset_univ O), fun x _ => congrFun h2 x⟩

theorem toDeRhamCohomologyOn_mk (hO : IsOpen O) (ω : compactClosedForms I F n 𝕜 O) :
    toDeRhamCohomologyOn hO (mk ω) = .mk ⟨ω.1, ω.2.1.contMDiffFormOn.mono (subset_univ O),
      fun x _ => congrFun ω.2.2 x⟩ := rfl

variable (I M F n 𝕜) in
/-- **On a compact manifold the cohomology with compact supports is the cohomology.** -/
noncomputable def equivOfCompactSpace [CompactSpace M] :
    DeRhamCohomologyCompact I F n 𝕜 (univ : Set M) ≃ₗ[𝕜] DeRhamCohomology I M F n 𝕜 :=
  have h1 {k : ℕ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F}
      (h : ContMDiffFormOn I ∞ ω univ) : IsTestForm I univ ω :=
    ⟨h, isClosed_closure.isCompact, subset_univ _⟩
  .ofBijective (toDeRhamCohomologyOn isOpen_univ) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c h
      obtain ⟨ω, rfl⟩ := mk_surjective c
      cases n with
      | zero => exact (mk_zero_eq_zero_iff (ω := ω)).2 (Subtype.ext (funext fun x =>
          DeRhamCohomologyOn.mk_zero_eq_zero_iff.1 h x trivial))
      | succ n =>
        obtain ⟨α, h2, h3⟩ := DeRhamCohomologyOn.mk_succ_eq_zero_iff.1 h
        exact mk_succ_eq_zero_iff.2 ⟨α, h1 h2, funext fun x => h3 x trivial⟩
    · intro c
      obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective c
      exact ⟨mk ⟨ω.1, h1 ω.2.1, funext fun x => ω.2.2 x trivial⟩, rfl⟩

end DeRhamCohomologyCompact
