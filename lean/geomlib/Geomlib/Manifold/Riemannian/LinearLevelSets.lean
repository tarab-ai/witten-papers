/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Hypersurface
import Geomlib.Manifold.Riemannian.LocalIsometry
import Geomlib.Manifold.Riemannian.RestrictedHessian

/-!
# Flat hypersurfaces in quotients of a Euclidean space

Let `q : V → M` be a local isometry of a Euclidean space onto a flat manifold, for example the
projection to a torus. A set `S ⊂ M` is a *linear level set* of `ξ ≠ 0` if near every point of
`q⁻¹(S)` the set `q⁻¹(S)` is a plane `ξ · x = const`.

## Main statements

* `IsLinearLevelSet.isHypersurface`, `IsLinearLevelSet.isMinimal`: a closed linear level set is a
  minimal hypersurface.
* `IsLinearLevelSet.isDomainWithBoundary`: a domain which is a half-space near every point of its
  boundary.
-/

open Set Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {q : V → M} {S D : Set M} {ξ : V}

/-- Near every point of `q⁻¹(S)` the set `q⁻¹(S)` is the plane `ξ · x = const`. -/
def IsLinearLevelSet (q : V → M) (ξ : V) (S : Set M) : Prop :=
  ∀ x, q x ∈ S → ∃ ε > 0, ∀ y, |⟪ξ, y⟫ - ⟪ξ, x⟫| < ε → (q y ∈ S ↔ ⟪ξ, y⟫ = ⟪ξ, x⟫)

namespace IsLinearLevelSet

/-- Smooth local inverses at all points are smooth on their domains. -/
private theorem contMDiffOn_localInverseAt (hq : IsLocalHomeomorph q)
    (he : ∀ x, ContMDiffAt J 𝓘(ℝ, V) ∞ (hq.localInverseAt x) (q x)) (x : V) :
    ContMDiffOn J 𝓘(ℝ, V) ∞ (hq.localInverseAt x) (hq.localInverseAt x).source := by
  intro p hp
  set e := hq.localInverseAt x
  have h1 : q (e p) = p := hq.apply_localInverseAt_of_mem hp
  have h2 := he (e p)
  rw [h1] at h2
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h3 : ∀ᶠ r in 𝓝 p, e r ∈ (hq.localInverseAt (e p)).target :=
    (e.continuousAt hp).eventually ((hq.localInverseAt (e p)).open_target.mem_nhds
      hq.self_mem_localInverseAt_target)
  have h4 : p ∈ (hq.localInverseAt (e p)).source := by
    have h5 := hq.apply_self_mem_localInverseAt_source (x := e p)
    rwa [h1] at h5
  filter_upwards [h3, e.open_source.mem_nhds hp,
    (hq.localInverseAt (e p)).open_source.mem_nhds h4] with r h5 h6 h7
  refine hq.injOn_localInverseAt_target h5 ((hq.localInverseAt (e p)).map_source h7) ?_
  rw [hq.apply_localInverseAt_of_mem h6, hq.apply_localInverseAt_of_mem h7]

/-- The local equation `σ (ξ · x - z) = 0` of a linear level set. -/
theorem exists_isLocalEquation (hq : IsLocalHomeomorph q) (hqs : ContMDiff 𝓘(ℝ, V) J ∞ q)
    (he : ∀ x, ContMDiffAt J 𝓘(ℝ, V) ∞ (hq.localInverseAt x) (q x)) (h0 : ξ ≠ 0) {x : V} {ε σ : ℝ}
    (hε : 0 < ε) (hσ : σ ≠ 0)
    (h : ∀ y, |⟪ξ, y⟫ - ⟪ξ, x⟫| < ε → (q y ∈ S ↔ ⟪ξ, y⟫ = ⟪ξ, x⟫)) :
    ∃ U f, q x ∈ U ∧ IsLocalEquation J S U f ∧
      ∀ p ∈ U, ∃ y, q y = p ∧ |⟪ξ, y⟫ - ⟪ξ, x⟫| < ε ∧ f p = σ * (⟪ξ, y⟫ - ⟪ξ, x⟫) := by
  set e := hq.localInverseAt x
  have hW : IsOpen {y : V | |⟪ξ, y⟫ - ⟪ξ, x⟫| < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  set U : Set M := e.source ∩ e ⁻¹' {y : V | |⟪ξ, y⟫ - ⟪ξ, x⟫| < ε}
  have hφ : ContDiff ℝ ∞ fun y : V => σ * (⟪ξ, y⟫ - ⟪ξ, x⟫) :=
    contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).sub contDiff_const)
  refine ⟨U, fun p => σ * (⟪ξ, e p⟫ - ⟪ξ, x⟫), ⟨hq.apply_self_mem_localInverseAt_source, ?_⟩,
    ⟨e.isOpen_inter_preimage hW, ?_, fun p hp => ?_, fun p hp hd => ?_⟩, fun p hp =>
    ⟨e p, hq.apply_localInverseAt_of_mem hp.1, hp.2, rfl⟩⟩
  · rw [mem_preimage, hq.localInverseAt_apply_self]
    simpa using hε
  · exact hφ.contMDiff.comp_contMDiffOn
      ((contMDiffOn_localInverseAt hq he x).mono inter_subset_left)
  · have h1 := h (e p) hp.2
    rw [hq.apply_localInverseAt_of_mem hp.1] at h1
    rw [h1, mul_eq_zero, or_iff_right hσ, sub_eq_zero]
  · have h1 : q (e p) = p := hq.apply_localInverseAt_of_mem hp.1
    have hf : MDifferentiableAt J 𝓘(ℝ, ℝ) (fun p => σ * (⟪ξ, e p⟫ - ⟪ξ, x⟫)) (q (e p)) := by
      rw [h1]
      exact ((hφ.contMDiff.comp_contMDiffOn (contMDiffOn_localInverseAt hq he x) p hp.1).contMDiffAt
        (e.open_source.mem_nhds hp.1)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp (e p) hf ((hqs (e p)).mdifferentiableAt (by simp))
    rw [h1, hd] at h2
    have h3 : (fun p => σ * (⟪ξ, e p⟫ - ⟪ξ, x⟫)) ∘ q =ᶠ[𝓝 (e p)]
        fun y => σ * (⟪ξ, y⟫ - ⟪ξ, x⟫) := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hp.1)] with y hy
      have h4 : e (q y) = y := by
        have h5 := e.right_inv hy
        rwa [hq.localInverseAt_symm] at h5
      simp only [Function.comp_apply, h4]
    have h5 : HasFDerivAt (fun y : V => σ * (⟪ξ, y⟫ - ⟪ξ, x⟫)) (σ • innerSL ℝ ξ) (e p) :=
      (((innerSL ℝ ξ).hasFDerivAt).sub_const _).const_mul σ
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, h5.fderiv] at h2
    have h6 := congrArg (fun L : V →L[ℝ] ℝ => L ξ) h2
    have h7 : σ * ⟪ξ, ξ⟫ = 0 := h6
    rw [mul_eq_zero, or_iff_right hσ, inner_self_eq_zero] at h7
    exact h0 h7

/-- A closed linear level set is a hypersurface. -/
theorem isHypersurface (hS : IsLinearLevelSet q ξ S) (hq : IsLocalHomeomorph q)
    (hs : Function.Surjective q) (hqs : ContMDiff 𝓘(ℝ, V) J ∞ q)
    (he : ∀ x, ContMDiffAt J 𝓘(ℝ, V) ∞ (hq.localInverseAt x) (q x)) (h0 : ξ ≠ 0)
    (hc : IsClosed S) : IsHypersurface J S := by
  refine ⟨hc, fun p hp => ?_⟩
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨ε, hε, h⟩ := hS x hp
  obtain ⟨U, f, h1, h2, -⟩ := exists_isLocalEquation hq hqs he h0 hε one_ne_zero h
  exact ⟨U, f, h1, h2⟩

/-- A domain which is a half-space `σ (ξ · x - z) ≤ 0` near every point of its boundary. -/
theorem isDomainWithBoundary (hq : IsLocalHomeomorph q) (hs : Function.Surjective q)
    (hqs : ContMDiff 𝓘(ℝ, V) J ∞ q)
    (he : ∀ x, ContMDiffAt J 𝓘(ℝ, V) ∞ (hq.localInverseAt x) (q x)) (h0 : ξ ≠ 0)
    (hc : IsClosed D) (hf : frontier D = S) (h : ∀ x, q x ∈ S → ∃ ε > 0, ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ y, |⟪ξ, y⟫ - ⟪ξ, x⟫| < ε → (q y ∈ S ↔ ⟪ξ, y⟫ = ⟪ξ, x⟫) ∧
        (q y ∈ D ↔ σ * (⟪ξ, y⟫ - ⟪ξ, x⟫) ≤ 0)) : IsDomainWithBoundary J D S := by
  refine ⟨hc, hf, fun p hp => ?_⟩
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨ε, hε, σ, hσ, h⟩ := h x hp
  obtain ⟨U, f, h1, h2, h3⟩ := exists_isLocalEquation hq hqs he h0 hε hσ fun y hy => (h y hy).1
  refine ⟨U, f, h1, h2, fun p hp => ?_⟩
  obtain ⟨y, rfl, hy, h4⟩ := h3 p hp
  rw [h4]
  exact (h y hy).2

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E (fun x : M => TangentSpace J x)]

/-- **A linear level set is minimal**, because it is totally geodesic. -/
theorem isMinimal (hS : IsLinearLevelSet q ξ S)
    (hq : IsLocalRiemannianIsometry 𝓘(ℝ, V) J q) (hs : Function.Surjective q) :
    IsMinimal J S := by
  refine isMinimal_of_hessAt_eq_zero fun U f hf p hp u hu => ?_
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨(u : V), rfl⟩ := hq.surjective_mfderiv x u
  obtain ⟨ε, hε, h⟩ := hS x hp.1
  have hfs : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ f (q x) :=
    (hf.contMDiffOn _ hp.2).contMDiffAt (hf.isOpen.mem_nhds hp.2)
  have hfx : f (q x) = 0 := (hf.eq_zero _ hp.2).1 hp.1
  have hd : DifferentiableAt ℝ (f ∘ q) x :=
    ((hfs.comp x (hq.contMDiff x)).mdifferentiableAt (by simp)).differentiableAt
  -- `f ∘ q` vanishes on the plane through `x`
  have h1 : ∀ w : V, ⟪ξ, w⟫ = 0 → ∀ᶠ r : ℝ in 𝓝 0, (f ∘ q) (x + r • w) = 0 := fun w hw => by
    have h2 : ContinuousAt (fun r : ℝ => q (x + r • w)) 0 :=
      (hq.contMDiff.continuous.comp (by fun_prop : Continuous fun r : ℝ => x + r • w)).continuousAt
    have h3 : U ∈ 𝓝 (q (x + (0 : ℝ) • w)) := by
      rw [zero_smul, add_zero]
      exact hf.isOpen.mem_nhds hp.2
    filter_upwards [h2.eventually h3] with r hr
    have h4 : ⟪ξ, x + r • w⟫ = ⟪ξ, x⟫ := by
      rw [inner_add_right, real_inner_smul_right, hw, mul_zero, add_zero]
    exact (hf.eq_zero _ hr).1 ((h _ (by rw [h4, sub_self, abs_zero]; exact hε)).2 h4)
  have h2 : ∀ w : V, ⟪ξ, w⟫ = 0 → fderiv ℝ (f ∘ q) x w = 0 := fun w hw => by
    have h3 : HasDerivAt (fun r : ℝ => x + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have h4 : HasFDerivAt (f ∘ q) (fderiv ℝ (f ∘ q) x) (x + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact hd.hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0 : ℝ) h3
    exact h5.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (h1 w hw))
  have h3 : fderiv ℝ (f ∘ q) x u = 0 := by
    have h4 := hq.mvfderiv_comp (hfs.mdifferentiableAt (by simp)) u
    rw [hu] at h4
    rwa [mvfderiv, mfderiv_eq_fderiv] at h4
  -- so `u` is a vector of this plane
  have hu0 : ⟪ξ, u⟫ = 0 := by
    by_contra h4
    refine hf.mfderiv_ne _ hp.2 ?_
    have h5 : fderiv ℝ (f ∘ q) x = 0 := by
      ext w
      have h6 := h2 (w - (⟪ξ, w⟫ / ⟪ξ, u⟫) • u) (by
        rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ h4, sub_self])
      rw [map_sub, map_smul, h3, smul_zero, sub_zero] at h6
      exact h6
    ext w
    obtain ⟨w, rfl⟩ := hq.surjective_mfderiv x w
    have h6 := hq.mvfderiv_comp (hfs.mdifferentiableAt (by simp)) w
    rw [mvfderiv, mfderiv_eq_fderiv, h5] at h6
    exact h6.symm
  refine (hq.hessAt_eq hfs u u).trans ?_
  -- the Hessian along the line `x + r u`
  set γ : ℝ → V := fun r => x + r • u
  have h4 : ∀ r, HasDerivAt γ u r := fun r => by
    change HasDerivAt (fun r => x + r • u) u r
    simpa using ((hasDerivAt_id r).smul_const u).const_add x
  have h5 : γ 0 = x := by simp [γ]
  have h6 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (f ∘ q) (γ 0) := by
    rw [h5]
    exact hfs.comp x (hq.contMDiff x)
  have h7 := isIsometricImmersion_id.hessAt_eq_zero_of_curve (γ := γ) (t := 0)
    (.of_forall fun r => (h4 r).differentiableAt.mdifferentiableAt) (.of_forall h4)
    (hasDerivAt_const (0 : ℝ) u) (fun w => inner_zero_left _) h6 (by
      filter_upwards [h1 u hu0] with r hr
      rw [hr, h5]
      exact hfx.symm)
  have h8 : velocity 𝓘(ℝ, V) γ 0 = u := by
    rw [velocity, mfderiv_eq_fderiv, (h4 0).hasFDerivAt.fderiv]
    exact one_smul ℝ u
  rw [h8] at h7
  have h9 : ∀ y : V, y = x → hessAt 𝓘(ℝ, V) (f ∘ q) y u u = 0 →
      hessAt 𝓘(ℝ, V) (f ∘ q) x u u = 0 := by
    rintro _ rfl h
    exact h
  exact h9 _ h5 h7

end IsLinearLevelSet
