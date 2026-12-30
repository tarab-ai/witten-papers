/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Compact
import Geomlib.Hodge.DeRhamCoefficients
import Geomlib.Manifold.Riemannian.Construct
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The theorem of Hodge and de Rham

The de Rham cohomology of a manifold is the cohomology of the complex of the forms that are locally
in `L²`, with the weak exterior derivative. On a compact manifold it is isomorphic to the space of
harmonic forms, for every continuous metric. So it has finite dimension.

## Main statements

* `DeRhamCohomologyOn.equivLoc`: on an open set `O` the smooth closed forms modulo the exact ones
  are the closed forms locally in `L²` modulo the exact ones. The isomorphism maps the class of a
  smooth form to its class. `O` and the metric are arbitrary.
* `DeRhamCohomology.equivHarmonic`: **the theorem of Hodge**, for the de Rham cohomology of a
  compact manifold; `DeRhamCohomology.equivHarmonic_of_eq_iff` characterizes the isomorphism. For
  forms locally in `L²` this is `LpForm.harmonicEquivLoc` in `Geomlib.Hodge.Compact`.
* `DeRhamCohomology.finiteDimensional`: **the de Rham cohomology of a compact manifold has finite
  dimension**. In this statement there is no metric and no measure.
* `DeRhamCohomology.finrank_harmonic`: the dimension of the space of harmonic forms is the
  dimension of the de Rham cohomology, so it does not depend on the metric.
* `DeRhamCohomologyCompact.exists_mhasWeakExtDeriv_sub`,
  `DeRhamCohomologyCompact.mk_eq_zero_iff_exists_weak`: the comparison for compact supports.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {μ : Measure M} {O U : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### Smooth forms and forms locally in `L²` -/

section loc

/-- A closed smooth form on `O` is a closed form locally in `L²`. -/
theorem closedForms_le_locClosed (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O) :
    closedForms I F n 𝕜 hO ≤ LpForm.locClosed I F n μ 𝕜 hO := fun _ hω =>
  ⟨(hω.1.of_le (by simp)).locMemLpFormOn_of_isLocallyHaarOn hμ hO hOU 2,
    (MHasWeakExtDeriv.of_contMDiffFormOn hO (hω.1.of_le (by simp))).congr (fun _ _ => rfl)
      hω.2⟩

/-- A closed smooth form on `O` is exact as a smooth form if and only if it is exact as a form
locally in `L²`. -/
theorem mem_locExact_iff_mem_exactForms (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hω : ω ∈ closedForms I F n 𝕜 hO) :
    ω ∈ LpForm.locExact I F μ 𝕜 hO n ↔ ω ∈ exactForms I F 𝕜 hO n := by
  cases n with
  | zero => exact ⟨fun h => (hω.1.of_le (by simp)).eqOn_of_ae_eq .zero hμ hO hOU h,
      fun h => (Eventually.of_forall h : ∀ᵐ x ∂μ, x ∈ O → ω x = 0)⟩
  | succ n =>
    constructor
    · rintro ⟨-, v, -, hv⟩
      exact hv.exists_contMDiffFormOn_mextDeriv_eq hμ hOU hω.1
    · rintro ⟨α, h1, h2⟩
      exact ⟨(closedForms_le_locClosed hμ hOU hO hω).1, α,
        (h1.of_le (by simp)).locMemLpFormOn_of_isLocallyHaarOn hμ hO hOU 2,
        (MHasWeakExtDeriv.of_contMDiffFormOn hO (h1.of_le (by simp))).congr (fun _ _ => rfl)
          h2⟩

/-- **Every closed form locally in `L²` differs from a closed smooth form by an exact form.** -/
theorem LpForm.exists_mem_closedForms_sub (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U)
    {hO : IsOpen O} {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : u ∈ locClosed I F n μ 𝕜 hO) :
    ∃ s ∈ closedForms I F n 𝕜 hO, s - u ∈ locExact I F μ 𝕜 hO n := by
  cases n with
  | zero =>
    obtain ⟨s, hs, h1, -⟩ := hu.2.exists_contMDiffFormOn_ae_eq hμ hOU .zero
    have h2 := hu.2.congr_ae hμ hOU h1 (Eventually.of_forall fun _ _ => rfl)
    exact ⟨s, ⟨hs, h2.mextDeriv_eqOn hμ hOU (hs.of_le (by simp)) .zero⟩,
      h1.mono fun x hx hxO => sub_eq_zero.2 (hx hxO).symm⟩
  | succ n =>
    obtain ⟨g, s, hs, hg, h1⟩ := hu.2.exists_contMDiffFormOn_sub hμ hOU one_le_two hu.1 .zero
    have h2 : MHasWeakExtDeriv I O s fun _ => 0 := (hu.2.sub h1.weak_dd).congr
      (fun x _ => sub_sub_cancel (u x) (s x)) fun x _ => sub_zero _
    have h3 : s ∈ closedForms I F (n + 1) 𝕜 hO :=
      ⟨hs, h2.mextDeriv_eqOn hμ hOU (hs.of_le (by simp)) .zero⟩
    refine ⟨s, h3, (closedForms_le_locClosed hμ hOU hO h3).1.sub hu.1, fun x => -g x, hg.neg, ?_⟩
    exact h1.neg.congr (fun _ _ => rfl) fun x _ => neg_sub (u x) (s x)

namespace DeRhamCohomologyOn

/-- The class of a smooth form, as the class of a form locally in `L²`. -/
private noncomputable def toLoc (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O) :
    DeRhamCohomologyOn I F n 𝕜 hO →ₗ[𝕜] LpForm.locClosed I F n μ 𝕜 hO ⧸
      (LpForm.locExact I F μ 𝕜 hO n).comap (LpForm.locClosed I F n μ 𝕜 hO).subtype :=
  Submodule.mapQ ((exactForms I F 𝕜 hO n).comap (closedForms I F n 𝕜 hO).subtype)
    ((LpForm.locExact I F μ 𝕜 hO n).comap (LpForm.locClosed I F n μ 𝕜 hO).subtype)
    (Submodule.inclusion (closedForms_le_locClosed hμ hOU hO))
    fun ω h => (mem_locExact_iff_mem_exactForms hμ hOU hO ω.2).2 h

variable (F n 𝕜) in
/-- **De Rham cohomology with forms locally in `L²`**: on an open set `O` the closed smooth forms
modulo the exact ones are isomorphic to the closed forms locally in `L²` modulo the exact ones. The
class of a smooth form is mapped to its class. -/
noncomputable def equivLoc (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O) :
    DeRhamCohomologyOn I F n 𝕜 hO ≃ₗ[𝕜] LpForm.locClosed I F n μ 𝕜 hO ⧸
      (LpForm.locExact I F μ 𝕜 hO n).comap (LpForm.locClosed I F n μ 𝕜 hO).subtype :=
  .ofBijective (toLoc hμ hOU hO) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c h
      obtain ⟨ω, rfl⟩ := mk_surjective c
      exact mk_eq_zero_iff.2 ((mem_locExact_iff_mem_exactForms hμ hOU hO ω.2).1
        ((Submodule.Quotient.mk_eq_zero ((LpForm.locExact I F μ 𝕜 hO n).comap
          (LpForm.locClosed I F n μ 𝕜 hO).subtype)).1 h))
    · intro c
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨s, hs, h⟩ := LpForm.exists_mem_closedForms_sub hμ hOU u.2
      exact ⟨mk ⟨s, hs⟩, (Submodule.Quotient.eq _).2 h⟩

theorem equivLoc_mk (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O)
    (ω : closedForms I F n 𝕜 hO) : equivLoc F n 𝕜 hμ hOU hO (mk ω) =
      Submodule.Quotient.mk ⟨ω.1, closedForms_le_locClosed hμ hOU hO ω.2⟩ := rfl

end DeRhamCohomologyOn

end loc

/-! ### Compact manifolds -/

section compact

variable [CompactSpace M]

namespace DeRhamCohomology

variable [FiniteDimensional 𝕜 F]

variable (F n 𝕜) in
/-- **The theorem of Hodge**: the de Rham cohomology of a compact manifold is isomorphic to the
space of harmonic forms, for every continuous metric. -/
noncomputable def equivHarmonic (hμ : IsLocallyHaarOn I univ μ) :
    DeRhamCohomology I M F n 𝕜 ≃ₗ[𝕜] LpForm.harmonic I F μ univ 𝕜 n :=
  (DeRhamCohomologyOn.equivLoc F n 𝕜 hμ subset_rfl isOpen_univ).trans
    (LpForm.harmonicEquivLoc F n 𝕜 hμ).symm

/-- The harmonic form `h` belongs to the class of the closed form `ω` if and only if `h - ω` is the
weak exterior derivative of a form in `L²`; in degree 0, if and only if `h = ω` almost everywhere.
-/
theorem equivHarmonic_of_eq_iff (hμ : IsLocallyHaarOn I univ μ)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hω : ContMDiffFormOn I ∞ ω univ)
    (h0 : mextDeriv I ω = 0) {h : LpForm.harmonic I F μ univ 𝕜 n} :
    equivHarmonic F n 𝕜 hμ (of 𝕜 hω h0) = h ↔
      (h - ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ∈
        LpForm.locExact I F μ 𝕜 isOpen_univ n := by
  rw [equivHarmonic, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, eq_comm]
  exact Submodule.Quotient.eq _

/-- **The dimension of the space of harmonic forms** on a compact manifold is the dimension of the
de Rham cohomology. So it depends neither on the metric nor on the measure. -/
theorem finrank_harmonic (hμ : IsLocallyHaarOn I univ μ) :
    finrank 𝕜 (LpForm.harmonic I F μ univ 𝕜 n) = finrank 𝕜 (DeRhamCohomology I M F n 𝕜) :=
  (equivHarmonic F n 𝕜 hμ).finrank_eq.symm

/-- The class of a smooth harmonic form `ω` is mapped to `ω`. In particular it is zero only for
`ω = 0`. -/
theorem equivHarmonic_of (hμ : IsLocallyHaarOn I univ μ)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hω : ContMDiffFormOn I ∞ ω univ)
    (h0 : mextDeriv I ω = 0) (h2 : MemLpForm I ω 2 μ)
    (hh : h2.toLp ∈ LpForm.harmonic I F μ univ 𝕜 n) :
    equivHarmonic F n 𝕜 hμ (of 𝕜 hω h0) = ⟨h2.toLp, hh⟩ :=
  (equivHarmonic_of_eq_iff hμ hω h0).2 (LpForm.mem_locExact_of_ae_eq_zero hμ subset_rfl
    ((LpForm.coeFn_toLp h2).mono fun _ hx _ => sub_eq_zero.2 hx))

end DeRhamCohomology

end compact

/-! ### Compact supports -/

namespace DeRhamCohomologyCompact

/-- **Smooth representatives with compact support.** Let `u` be a closed form of positive degree on
`O` that is locally in `L²` and vanishes outside a compact subset of `O`. Then `u - ω = dg` on `U`
for a closed smooth form `ω` with compact support in `O` and a form `g` in `L²` that vanishes
outside a compact subset of `O`. The set `U` is one on which `μ` is locally comparable with Haar
measure; the two most important cases are `U = O` and `U = M`. -/
theorem exists_mhasWeakExtDeriv_sub (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hu : LocMemLpFormOn I u 2 μ O)
    (h : MHasWeakExtDeriv I O u fun _ => 0) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O)
    (h0 : ∀ᵐ x ∂μ, x ∈ U \ K → u x = 0) :
    ∃ (ω : compactClosedForms I F (n + 1) 𝕜 O) (g : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F),
      MemLpForm I g 2 μ ∧ (∃ K', IsCompact K' ∧ K' ⊆ O ∧ ∀ x ∉ K', g x = 0) ∧
        MHasWeakExtDeriv I U g fun x => u x - ω.1 x := by
  obtain ⟨g, s, hs, hg, hK', h1⟩ := h.exists_isTestForm_sub hμ hOU one_le_two hu .zero hK hKO h0
  have h2 : MHasWeakExtDeriv I O s fun _ => 0 :=
    (h.sub (h1.weak_dd.mono hOU h.isOpen)).congr
      (fun x _ => sub_sub_cancel (u x) (s x)) fun x _ => sub_zero _
  have h3 := h2.mextDeriv_eqOn hμ hOU
    ((hs.contMDiffFormOn.mono (subset_univ O)).of_le (by simp)) .zero
  refine ⟨⟨s, hs, funext fun x => ?_⟩, g, hg, hK', h1⟩
  by_cases hx : x ∈ O
  · exact h3 x hx
  · by_contra h4
    exact hx (hs.mextDeriv.formSupport_subset (subset_closure h4))

/-- **The class with compact support of a smooth form is zero if and only if the form has a weak
primitive with compact support that is locally in `L²`.** So the cohomology with compact supports
can be computed with forms in `L²`. -/
theorem mk_eq_zero_iff_exists_weak (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O)
    {ω : compactClosedForms I F (n + 1) 𝕜 O} : mk ω = 0 ↔
      ∃ v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, MHasWeakExtDeriv I O v ω.1 ∧
        LocMemLpFormOn I v 2 μ O ∧ ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ᵐ x ∂μ, x ∈ O \ K → v x = 0 := by
  rw [mk_succ_eq_zero_iff]
  constructor
  · rintro ⟨α, h1, h2⟩
    have h3 := h1.contMDiffFormOn.mono (subset_univ O)
    refine ⟨α, (MHasWeakExtDeriv.of_contMDiffFormOn hO (h3.of_le (by simp))).congr
      (fun _ _ => rfl) fun x _ => congrFun h2 x,
      (h3.of_le (by simp)).locMemLpFormOn_of_isLocallyHaarOn hμ hO hOU 2,
      _, h1.hasCompactFormSupport, h1.formSupport_subset, Eventually.of_forall fun x hx => ?_⟩
    by_contra h4
    exact hx.2 (subset_closure h4)
  · rintro ⟨v, h1, -, K, hK, hKO, h2⟩
    obtain ⟨s, hs, h3⟩ := h1.exists_isTestForm_mextDeriv_eq hμ hOU
      (ω.2.1.contMDiffFormOn.mono (subset_univ O)) hK hKO h2
    refine ⟨s, hs, funext fun x => ?_⟩
    by_cases hx : x ∈ O
    · exact h3 x hx
    · have h4 {k : ℕ} {η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F} (h : IsTestForm I O η) :
          η x = 0 := by
        by_contra h5
        exact hx (h.formSupport_subset (subset_closure h5))
      rw [h4 hs.mextDeriv, h4 ω.2.1]

end DeRhamCohomologyCompact

end metric

/-! ### Finite dimension -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

private theorem DeRhamCohomology.finiteDimensional_of_innerProductSpace (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] :
    FiniteDimensional 𝕜 (DeRhamCohomology I M F n 𝕜) := by
  obtain ⟨m, f, hf, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let g : ContMDiffRiemannianMetric I 0 E (TangentSpace I : M → Type _) :=
    .ofImmersion f (hf.of_le (by simp)) hinj
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have := g.isContinuousRiemannianBundle
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := FiniteDimensional.completeSpace 𝕜 F
  borelize E M
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have := LpForm.finiteDimensional_harmonic (F := F) (𝕜 := 𝕜) hμ n
  exact (DeRhamCohomology.equivHarmonic F n 𝕜 hμ).symm.finiteDimensional

/-- **The de Rham cohomology of a compact manifold has finite dimension**, for coefficients in a
normed space `F` of finite dimension over `𝕜 = ℝ` or `ℂ`. For the proof the manifold is embedded in
a Euclidean space, which gives a metric, and `F` is mapped to a Euclidean space; then the cohomology
is the space of harmonic forms. -/
theorem DeRhamCohomology.finiteDimensional (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] :
    FiniteDimensional 𝕜 (DeRhamCohomology I M F n 𝕜) := by
  have := finiteDimensional_of_innerProductSpace I M (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) n 𝕜
  let L : F ≃L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) := .ofFinrankEq (by simp)
  exact (DeRhamCohomologyOn.equivCoeff L).symm.finiteDimensional
