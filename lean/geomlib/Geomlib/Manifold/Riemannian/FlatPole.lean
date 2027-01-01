/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.TruncatedPole
import Geomlib.Manifold.Riemannian.RemovablePoint

/-!
# The pole of a Green function in a flat chart

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

`c` is a flat chart of a manifold of dimension three, `p` is the point with `c p = 0`, and `V` is a
smooth truncation of `1/|x|` that is equal to `1/|x|` near the boundary of the chart. The function
`(4π)⁻¹ (1/|c x| - V (c x))`, continued by `0`, has the singularity of a Green function at `p`, and
outside `p` its Laplacian is a smooth function on the whole manifold.

## Main definitions

* `polePart c V`, `poleDensity c g`.

## Main statements

* `IsTruncatedPole.contMDiff_poleDensity`, `IsTruncatedPole.contMDiffAt_polePart`.
* `IsTruncatedPole.laplaceAt_polePart`: `Δ (polePart c V) = poleDensity c g` outside `p`.
* `IsTruncatedPole.integral_mul_poleDensity`: integrals with the density, in the chart.
-/

open Set Filter MeasureTheory Metric Module Bundle MetricMeasure
open scoped Manifold Topology ContDiff Laplacian

noncomputable section

section

variable {M : Type*} [TopologicalSpace M]

/-- The singular part of a Green function, `(4π)⁻¹ (1/|c x| - V (c x))` in the chart `c`. -/
def polePart (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) : M → ℝ :=
  c.source.indicator fun x => (4 * Real.pi)⁻¹ * (‖c x‖⁻¹ - V (c x))

/-- The function `g` in the chart `c`, continued by `0`. -/
def poleDensity (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) : M → ℝ := c.source.indicator (g ∘ c)

variable {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {a b : ℝ}
  {V g : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The singular part in the coordinates of the chart. -/
theorem polePart_symm {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ c.target) :
    polePart c V (c.symm y) = (4 * Real.pi)⁻¹ * (‖y‖⁻¹ - V y) := by
  rw [polePart, indicator_of_mem (c.map_target hy), c.right_inv hy]

/-- The density in the coordinates of the chart. -/
theorem poleDensity_symm {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ c.target) :
    poleDensity c g (c.symm y) = g y := by
  rw [poleDensity, indicator_of_mem (c.map_target hy), Function.comp_apply, c.right_inv hy]

/-- The singular part vanishes outside the chart. -/
theorem polePart_of_notMem {x : M} (hx : x ∉ c.source) : polePart c V x = 0 :=
  indicator_of_notMem hx _

/-- The density vanishes outside the chart. -/
theorem poleDensity_of_notMem {x : M} (hx : x ∉ c.source) : poleDensity c g x = 0 :=
  indicator_of_notMem hx _

/-- The support of `g` lies in the closed ball of radius `1/a`. -/
theorem tsupport_subset_closedBall_of_isTruncatedPole (h : IsTruncatedPole a b V g) :
    tsupport g ⊆ closedBall 0 a⁻¹ :=
  closure_minimal (fun x hx => by
    by_contra h1
    exact hx (h.eq_zero_of_gt x (by simpa using h1))) isClosed_closedBall

/-- The singular part vanishes near every point outside the chart. -/
theorem IsTruncatedPole.polePart_eventuallyEq [T2Space M] (h : IsTruncatedPole a b V g)
    (ha : closedBall 0 a⁻¹ ⊆ c.target) {x : M} (hx : x ∉ c.source) :
    polePart c V =ᶠ[𝓝 x] fun _ => 0 := by
  have hK : IsClosed (c.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) a⁻¹) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono ha)).isClosed
  have h1 : x ∉ c.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) a⁻¹ := by
    rintro ⟨y, hy, rfl⟩
    exact hx (c.map_target (ha hy))
  filter_upwards [hK.isOpen_compl.mem_nhds h1] with z hz
  by_cases hzs : z ∈ c.source
  · have h2 : a⁻¹ < ‖c z‖ := by
      by_contra h3
      exact hz ⟨c z, mem_closedBall_zero_iff.2 (not_lt.1 h3), c.left_inv hzs⟩
    rw [polePart, indicator_of_mem hzs, h.eq_inv_norm _ h2.le, sub_self, mul_zero]
  · exact polePart_of_notMem hzs

end

section manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x]
  {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {a b : ℝ}
  {V g : EuclideanSpace ℝ (Fin 3) → ℝ}

namespace IsTruncatedPole

/-- The density `g` is smooth. -/
theorem contDiff_density (h : IsTruncatedPole a b V g) : ContDiff ℝ ∞ g := by
  have h1 : g = fun x => -(4 * Real.pi)⁻¹ * ∑ i, SphericalHarmonics.partialDeriv i
      (SphericalHarmonics.partialDeriv i V) x := funext fun x => by
    rw [← SphericalHarmonics.laplacian_eq_sum (h.contDiff.contDiffAt.of_le (by simp)),
      h.laplacian_eq]
    field_simp
  rw [h1]
  refine contDiff_const.mul (ContDiff.sum fun i _ => contDiff_iff_contDiffAt.2 fun x => ?_)
  exact (h.contDiff.contDiffAt.partialDeriv (m := ∞) (by simp) i).partialDeriv (m := ∞) (by simp) i

omit [IsManifold (𝓡 3) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x] in
/-- The density, continued by `0`, is smooth on the manifold. -/
theorem contMDiff_poleDensity (h : IsTruncatedPole a b V g) (hc : IsSmoothChart (𝓡 3) c)
    (ha : closedBall 0 a⁻¹ ⊆ c.target) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (poleDensity c g) :=
  hc.contMDiff_indicator h.contDiff_density h.hasCompactSupport
    ((tsupport_subset_closedBall_of_isTruncatedPole h).trans ha)

/-- In the vector space the singular part is smooth outside `0`. -/
private theorem contDiffAt_pole (h : IsTruncatedPole a b V g) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun y => (4 * Real.pi)⁻¹ * (‖y‖⁻¹ - V y)) y :=
  contDiffAt_const.mul (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).sub
    h.contDiff.contDiffAt)

omit [IsManifold (𝓡 3) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x] in
/-- The singular part is smooth outside the centre. -/
theorem contMDiffAt_polePart (h : IsTruncatedPole a b V g) (hc : IsSmoothChart (𝓡 3) c)
    (ha : closedBall 0 a⁻¹ ⊆ c.target) {x : M} (hx : x ∈ c.source → c x ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (polePart c V) x := by
  by_cases hxs : x ∈ c.source
  · refine ((h.contDiffAt_pole (hx hxs)).contMDiffAt.comp x
      (hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hxs))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hxs] with z hz using indicator_of_mem hz _
  · exact contMDiffAt_const.congr_of_eventuallyEq (h.polePart_eventuallyEq ha hxs)

/-- **The Laplacian of the singular part** is the smooth function `poleDensity c g` outside the
centre. -/
theorem laplaceAt_polePart [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x] (h : IsTruncatedPole a b V g) (hc : IsFlatChart c)
    (ha : closedBall 0 a⁻¹ ⊆ c.target) {x : M} (hx : x ∈ c.source → c x ≠ 0) :
    laplaceAt (𝓡 3) (polePart c V) x = poleDensity c g x := by
  by_cases hxs : x ∈ c.source
  · have hy := c.map_source hxs
    have hy0 := hx hxs
    have h1 : c.symm (c x) = x := c.left_inv hxs
    have h2 : polePart c V ∘ c.symm =ᶠ[𝓝 (c x)] fun y => (4 * Real.pi)⁻¹ * (‖y‖⁻¹ - V y) := by
      filter_upwards [c.open_target.mem_nhds hy] with y hy using polePart_symm hy
    have h3 : ∀ᶠ z in 𝓝 (c.symm (c x)), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (polePart c V) z := by
      rw [h1]
      filter_upwards [c.open_source.mem_nhds hxs, (c.continuousAt hxs).eventually_ne hy0]
        with z _ hz using h.contMDiffAt_polePart hc.isSmoothChart ha fun _ => hz
    have h4 := hc.laplaceAt_symm hy h3
    have h5 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹) (c x) :=
      (contDiffAt_norm ℝ hy0).inv (norm_ne_zero_iff.2 hy0)
    have h6 : ContDiffAt ℝ 2 V (c x) := h.contDiff.contDiffAt.of_le (by simp)
    have h7 : Δ (fun y => (4 * Real.pi)⁻¹ * (‖y‖⁻¹ - V y)) (c x) = g (c x) := by
      refine (InnerProductSpace.laplacian_smul (4 * Real.pi)⁻¹ (h5.sub h6)).trans ?_
      have h8 := h5.laplacian_sub h6
      rw [laplacian_inv_norm hy0, h.laplacian_eq] at h8
      rw [smul_eq_mul]
      refine (congrArg _ h8).trans ?_
      field_simp
      ring
    rw [h1, (InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds, h7] at h4
    rw [h4, poleDensity, indicator_of_mem hxs, Function.comp_apply]
  · rw [laplaceAt_congr_of_eventuallyEq contMDiffAt_const (h.polePart_eventuallyEq ha hxs),
      laplaceAt_const, poleDensity_of_notMem hxs]

end IsTruncatedPole

end manifold

section integral

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x]
  [IsRiemannianManifold (𝓡 3) M] [MeasurableSpace M] [BorelSpace M]
  {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {a b : ℝ}
  {V g : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Integrals with the density are integrals over `ℝ³`. -/
theorem IsTruncatedPole.integral_mul_poleDensity (h : IsTruncatedPole a b V g) (hc : IsFlatChart c)
    (ha : closedBall 0 a⁻¹ ⊆ c.target) (u : M → ℝ) :
    ∫ x, u x * poleDensity c g x ∂vol 3 M = ∫ y, u (c.symm y) * g y := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 3) M
  have h1 : ∀ x ∉ c.source, u x * poleDensity c g x = 0 := fun x hx => by
    rw [poleDensity_of_notMem hx, mul_zero]
  have h2 : ∀ y ∉ c.target, u (c.symm y) * g y = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport fun h3 =>
      hy (ha (tsupport_subset_closedBall_of_isTruncatedPole h h3)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h2, vol_eq_riemannianVolume,
    hc.setIntegral_eq]
  refine setIntegral_congr_fun c.open_target.measurableSet fun y hy => ?_
  simp only [poleDensity_symm hy]

end integral
