/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.MeasureTheory.SpherePolar
import Geomlib.Spectral.RadialProfile

/-!
# The inequality of Bishop and Gromov in the Euclidean space

For a measurable set `D` of the Euclidean space that is star-shaped with respect to `x`, the
distance to `x` has on `D` the density `n ω r^{n-1} θ(r)`, where `θ(r)` is the part of the sphere of
radius `r` round `x` that lies in `D`. This part does not increase with `r`.

## Main statements

* `exists_hasRadialProfile_of_starShaped`.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}

variable (D x) in
/-- The directions in which the point at the distance `r` from `x` lies in `D`. -/
def directions (r : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {v | x + r • (v : EuclideanSpace ℝ (Fin n)) ∈ D}

theorem measurableSet_directions (hD : MeasurableSet D) (r : ℝ) :
    MeasurableSet (directions D x r) :=
  (by fun_prop : Measurable fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
    x + r • (v : EuclideanSpace ℝ (Fin n))) hD

/-- The integral over `D` of a function of the distance to `x`. -/
theorem setLIntegral_comp_dist (hn : 0 < n) (hD : MeasurableSet D) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in D, f (dist y x) = ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ (n - 1)) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (directions D x r) * f r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : ∫⁻ y in D, f (dist y x) =
      ∫⁻ y, D.indicator (fun _ => (1 : ℝ≥0∞)) (x + y) * f ‖y‖ := by
    rw [← lintegral_indicator hD, ← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun y => ?_
    by_cases h : x + y ∈ D <;> simp [h]
  have h2 : Measurable fun y : EuclideanSpace ℝ (Fin n) =>
      D.indicator (fun _ => (1 : ℝ≥0∞)) (x + y) * f ‖y‖ :=
    ((measurable_const.indicator hD).comp (measurable_const_add x)).mul (hf.comp measurable_norm)
  have h3 : Measurable fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
      ENNReal.ofReal (z.2 ^ (n - 1)) * (D.indicator (fun _ => (1 : ℝ≥0∞))
        (x + z.2 • (z.1 : EuclideanSpace ℝ (Fin n))) *
          f ‖z.2 • (z.1 : EuclideanSpace ℝ (Fin n))‖) := by
    refine Measurable.mul (by fun_prop) (h2.comp ?_)
    fun_prop
  rw [h1, lintegral_eq_lintegral_sphere_prod volume h2, finrank_euclideanSpace_fin,
    lintegral_prod_symm _ h3.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h4 : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal (r ^ (n - 1)) * (D.indicator (fun _ => (1 : ℝ≥0∞))
        (x + r • (v : EuclideanSpace ℝ (Fin n))) * f ‖r • (v : EuclideanSpace ℝ (Fin n))‖) =
      (ENNReal.ofReal (r ^ (n - 1)) * f r) * (directions D x r).indicator 1 v := fun v => by
    have h5 : ‖r • (v : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
    rw [h5]
    by_cases h : x + r • (v : EuclideanSpace ℝ (Fin n)) ∈ D
    · have : v ∈ directions D x r := h
      simp [h, this]
    · have : v ∉ directions D x r := h
      simp [h, this]
  simp only [h4]
  rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_directions hD r)),
    lintegral_indicator_one (measurableSet_directions hD r)]
  ring

/-- **The inequality of Bishop and Gromov for star-shaped sets of the Euclidean space.** -/
theorem exists_hasRadialProfile_of_starShaped (hn : 0 < n) (hD : MeasurableSet D)
    (hs : ∀ y ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ D) :
    ∃ θ, HasRadialProfile n (volume.restrict D) x θ ∧ ∀ r, θ r ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hω := omega_pos n
  have hσ : σ.real univ = n * omega n := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    rfl
  have hmono : ∀ r s : ℝ, 0 < r → r ≤ s → directions D x s ⊆ directions D x r := by
    intro r s hr hrs v hv
    have hs0 := hr.trans_le hrs
    have h1 := hs _ hv (r / s) ⟨by positivity, (div_le_one hs0).2 hrs⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs0.ne'] at h1
  refine ⟨fun r => σ.real (directions D x r) / (n * omega n), ⟨fun r hr s hs' hrs => ?_,
    fun r _ => by positivity, ?_⟩, fun r => ?_⟩
  · gcongr
    · exact measure_ne_top _ _
    · exact hmono r s hr hrs
  · refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply (by fun_prop) hS, withDensity_apply _ hS, ← lintegral_indicator_one
      ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) => dist y x) hS)]
    have h1 := setLIntegral_comp_dist (x := x) hn hD (f := S.indicator 1)
      (measurable_one.indicator hS)
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    rw [← lintegral_indicator hS]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    by_cases h : r ∈ S
    · have h2 : (n * omega n * r ^ (n - 1) * (σ.real (directions D x r) / (n * omega n))) =
          r ^ (n - 1) * σ.real (directions D x r) := by
        field_simp
      have h3 : (0 : ℝ) ≤ r ^ (n - 1) := pow_nonneg (le_of_lt hr) _
      rw [indicator_of_mem h, indicator_of_mem h, h2, ENNReal.ofReal_mul h3,
        ofReal_measureReal (measure_ne_top _ _)]
      simp [σ]
    · simp [h]
  · rw [div_le_one (by positivity), ← hσ]
    exact measureReal_mono (subset_univ _)

end MetricMeasure
