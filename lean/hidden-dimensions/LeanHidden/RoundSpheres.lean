import Geomlib.Spectral.SphereMinimal
import LeanHidden.ExamplesSphere
import LeanHidden.OneCentre

/-!
# Minimal hypersurfaces of round spheres

Context: pure mathematics (spectral geometry). The paragraph "Round spheres" after Theorem 4.2 of
the paper "One limit for the hidden dimensions": every closed minimal hypersurface of `S⁷` that is
not empty has at least the area of the equator, the equator is the boundary of a hemisphere, and
with the equator Theorem 4.2 (b) gives `m(S⁷) ≤ 5.2611`, against `m(S⁷) = 4.3499`.

The inequality for the area is the one of Heintze and Karcher with `Ric = n - 1`; it is
`UnitSphere.vol_greatSphere_le` in `geomlib`, for all dimensions `n ≥ 2`.

## Main statements

* `area_equator`, `area_equator_le`: the area of the equator of `Sⁿ`, and the inequality for the
  area, for all `n ≥ 2` and with the area as Hausdorff measure in `ℝⁿ⁺¹`.
* `area_le_sphere_seven`: in `S⁷` the bound is `|S⁶| = 16π³/15`.
* `massNumber_sphere_seven_le_equator`: Theorem 4.2 (b) for the equator of `S⁷`.
* `equator_bound_le`: no other minimal hypersurface gives a better bound in Theorem 4.2 (b).
-/

open MeasureTheory Set Metric Module Bundle Manifold MetricMeasure
open scoped ENNReal Manifold ContDiff MetricExamples

noncomputable section

/-! ### The area, in all dimensions -/

section area

variable {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1 + 1))}

/-- The equator of the sphere in `ℝᵈ⁺²` is the image of the great sphere. -/
private theorem image_greatSphere (e : EuclideanSpace ℝ (Fin (d + 1 + 1))) :
    (UnitSphere.coe '' (UnitSphere.greatSphere e : Set (RoundSphere (d + 1)))) =
      {x | ‖x‖ = 1 ∧ (inner ℝ x e : ℝ) = 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.norm_coe, hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 h1⟩, h2, rfl⟩

/-- The area of the equator of `Sᵈ⁺¹` is `|Sᵈ| = (d + 1) ω_{d+1}`. -/
theorem area_equator (hd : 0 < d) (he : ‖e‖ = 1) :
    (μHE[d] {x : EuclideanSpace ℝ (Fin (d + 1 + 1)) | ‖x‖ = 1 ∧ (inner ℝ x e : ℝ) = 0}).toReal =
      (d + 1) * omega (d + 1) := by
  rw [← image_greatSphere, UnitSphere.euclideanHausdorffMeasure_image_coe]
  exact UnitSphere.vol_real_greatSphere hd he

/-- **Every closed minimal hypersurface** `S` of the unit sphere `Sᵈ⁺¹` in `ℝᵈ⁺²`, `d ≥ 1`, that is
not empty has at least the area of the equator. The metric is the one induced from `ℝᵈ⁺²`, and the
area is the `d`-dimensional Hausdorff measure in `ℝᵈ⁺²`. -/
theorem area_equator_le (hd : 0 < d) (he : ‖e‖ = 1)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)}
    (hS : IsHypersurface (𝓡 (d + 1)) S) (hmin : IsMinimal (𝓡 (d + 1)) S) (hne : S.Nonempty) :
    μHE[d] {x : EuclideanSpace ℝ (Fin (d + 1 + 1)) | ‖x‖ = 1 ∧ (inner ℝ x e : ℝ) = 0} ≤
      μHE[d] (Subtype.val '' S : Set (EuclideanSpace ℝ (Fin (d + 1 + 1)))) := by
  have h1 := UnitSphere.vol_greatSphere_le
    (V := EuclideanSpace ℝ (Fin (d + 1 + 1))) hd he (S := S) hS hmin hne
  rw [← image_greatSphere, UnitSphere.euclideanHausdorffMeasure_image_coe]
  exact h1.trans_eq (UnitSphere.euclideanHausdorffMeasure_image_coe
    (V := EuclideanSpace ℝ (Fin (d + 1 + 1))) d S).symm

end area

/-! ### The sphere `S⁷` -/

/-- In the unit sphere `S⁷` of `ℝ⁸` every closed minimal hypersurface that is not empty has at least
the area `|S⁶| = 16π³/15 = 33.07…`. -/
theorem area_le_sphere_seven {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1)}
    (hS : IsHypersurface (𝓡 7) S) (hmin : IsMinimal (𝓡 7) S) (hne : S.Nonempty) :
    ENNReal.ofReal (16 * Real.pi ^ 3 / 15) ≤
      μHE[6] (Subtype.val '' S : Set (EuclideanSpace ℝ (Fin 8))) := by
  have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 8))‖ = 1 := by simp
  have h1 := area_equator (d := 6) (by norm_num) he
  have h2 : ((6 : ℕ) + 1 : ℝ) * omega (6 + 1) = 16 * Real.pi ^ 3 / 15 := by
    rw [show 6 + 1 = 7 from rfl, omega_seven]
    push_cast
    ring
  rw [← h2, ← h1]
  exact ENNReal.ofReal_toReal_le.trans (area_equator_le (d := 6) (by norm_num) he hS hmin hne)

variable {e : EuclideanSpace ℝ (Fin 8)}

/-- The area of the equator of `S⁷`, for the distance along great circles. -/
theorem vol_real_equator_seven (he : ‖e‖ = 1) :
    (vol 6 (RoundSphere 7)).real (UnitSphere.greatSphere e) = 7 * omega 7 := by
  have h1 := UnitSphere.vol_real_greatSphere (d := 6) (by norm_num) he
  norm_num at h1
  exact h1

/-- **Theorem 4.2 (b) for the equator of `S⁷`.** The equator is a closed minimal hypersurface and
the boundary of the hemisphere `⟪x, e⟫ ≤ 0`. Theorem 4.2 (b) gives `m(S⁷) ≤ π |S⁶| / |S⁷|^{6/7}`,
which is `5.2611`, rounded up; the value is `m(S⁷) = 4.3499`. -/
theorem massNumber_sphere_seven_le_equator (he : ‖e‖ = 1) :
    IsMinimal (𝓡 7) (UnitSphere.greatSphere e : Set (RoundSphere 7)) ∧
    IsDomainWithBoundary (𝓡 7) {x : RoundSphere 7 | (inner ℝ x.1 e : ℝ) ≤ 0}
      (UnitSphere.greatSphere e) ∧
    massNumber 7 (RoundSphere 7) ≤
      Real.pi * (vol 6 (RoundSphere 7)).real (UnitSphere.greatSphere e) /
        (vol 7 (RoundSphere 7)).real univ ^ (6 / 7 : ℝ) ∧
    Real.pi * (vol 6 (RoundSphere 7)).real (UnitSphere.greatSphere e) /
      (vol 7 (RoundSphere 7)).real univ ^ (6 / 7 : ℝ) ∈ Ioo (5.2610 : ℝ) 5.2611 ∧
    massNumber 7 (RoundSphere 7) ∈ Ioo (4.3498 : ℝ) 4.3499 := by
  have h7 : 0 < 7 := by norm_num
  have := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin (7 + 1))) h7
  have := UnitSphere.connectedSpace (V := EuclideanSpace ℝ (Fin (7 + 1))) h7
  have hric : RicciNonneg (𝓡 7) (RoundSphere 7) :=
    ricciNonneg_sphere (EuclideanSpace ℝ (Fin (7 + 1))) h7
  have hD := UnitSphere.isDomainWithBoundary_hemisphere (n := 7) he
  refine ⟨UnitSphere.isMinimal_greatSphere e, hD, ?_, ?_, massNumber_sphere_seven.2⟩
  · have h1 := theorem_4_2_b h7 hric (UnitSphere.isHypersurface_greatSphere he)
      (UnitSphere.isMinimal_greatSphere e)
      (UnitSphere.nonempty_greatSphere h7 ⟨e, mem_sphere_zero_iff_norm.2 he⟩) hD
    norm_num at h1
    exact h1
  · have h1 : (vol 7 (RoundSphere 7)).real univ = 8 * omega 8 := by
      rw [RoundSphere.vol_univ h7]
      norm_num
    rw [vol_real_equator_seven he, h1]
    exact remark_5_2_numbers.2.2

/-- **The equator gives the best bound**: for every closed minimal hypersurface `S` of `S⁷` that is
not empty the number of Theorem 4.2 (b) is at least the one for the equator. -/
theorem equator_bound_le (he : ‖e‖ = 1) {S : Set (RoundSphere 7)} (hS : IsHypersurface (𝓡 7) S)
    (hmin : IsMinimal (𝓡 7) S) (hne : S.Nonempty) :
    Real.pi * (vol 6 (RoundSphere 7)).real (UnitSphere.greatSphere e) /
        (vol 7 (RoundSphere 7)).real univ ^ (6 / 7 : ℝ) ≤
      Real.pi * (vol 6 (RoundSphere 7)).real S /
        (vol 7 (RoundSphere 7)).real univ ^ (6 / 7 : ℝ) := by
  have h0 : 0 < 7 := by norm_num
  have := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin (7 + 1))) h0
  have := UnitSphere.connectedSpace (V := EuclideanSpace ℝ (Fin (7 + 1))) h0
  have h1 := UnitSphere.vol_greatSphere_le (d := 6) (by norm_num) he hS hmin hne
  have h2 := ENNReal.toReal_mono (hS.vol_lt_top h0).ne h1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le) (by positivity)

end
