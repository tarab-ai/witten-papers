/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.QuotientBallVolume
import Geomlib.Crystallographic.OnePoint
import Geomlib.Spectral.BishopGromovLimit
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The density of a point of a flat orbifold

Let `Γ` be a crystallographic group. At the image of a point `x` the orbifold `ℝⁿ / Γ` has the
density `1 / |Γ_x|`, where `Γ_x` is the isotropy group of `x`: a small ball round the image is the
quotient of a Euclidean ball by `Γ_x`. The inequality of Bishop and Gromov holds at every point of
the orbifold: at points with trivial isotropy group by the domain of Dirichlet, and these points are
dense.

## Main statements

* `FlatOrbifold.finite_stabilizer`: the isotropy groups are finite.
* `FlatOrbifold.hasDensityAt_mk`: the density.
* `FlatOrbifold.isBishopGromovAt_mk`: the inequality of Bishop and Gromov.
-/

open MeasureTheory Set Filter Metric Module MetricMeasure
open scoped ENNReal Topology

namespace FlatOrbifold

open Orbifold

variable {n : ℕ} {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))}
  [IsCrystallographic Γ]

/-! ### The isotropy group -/

/-- The isotropy group of a point is finite. -/
instance finite_stabilizer (x : EuclideanSpace ℝ (Fin n)) :
    Finite (MulAction.stabilizer Γ x) := by
  refine Set.Finite.to_subtype ((finite_dist_le (Γ := Γ) x x 0).subset fun γ hγ => ?_)
  rw [mem_ofPred_eq, MulAction.mem_stabilizer_iff.1 hγ, dist_self]

/-- The points of the orbit of `x` which are different from `x` have a positive distance to `x`. -/
theorem exists_forall_dist_lt (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ γ : Γ, dist x (γ • x) < ρ → γ • x = x := by
  have h1 : {γ : Γ | dist x (γ • x) ≤ 1 ∧ γ • x ≠ x}.Finite :=
    (finite_dist_le (Γ := Γ) x x 1).subset fun γ hγ => hγ.1
  rcases eq_empty_or_nonempty {γ : Γ | dist x (γ • x) ≤ 1 ∧ γ • x ≠ x} with h2 | h2
  · refine ⟨1, one_pos, fun γ hγ => ?_⟩
    by_contra h3
    exact (h2 ▸ (⟨hγ.le, h3⟩ : γ ∈ {γ : Γ | dist x (γ • x) ≤ 1 ∧ γ • x ≠ x}) : γ ∈ (∅ : Set Γ))
  · obtain ⟨δ, hδ, hmin⟩ := h1.exists_minimalFor (fun γ : Γ => dist x (γ • x)) _ h2
    refine ⟨dist x (δ • x), dist_pos.2 (Ne.symm hδ.2), fun γ hγ => ?_⟩
    by_contra h3
    exact absurd (hmin ⟨hγ.le.trans hδ.1, h3⟩ hγ.le) (not_le.2 hγ)

/-- For a small radius the elements of `Γ` which bring `y` close to `x` are a coset of the isotropy
group of `x`. -/
private theorem encard_dist_le {x : EuclideanSpace ℝ (Fin n)} {ρ r : ℝ}
    (hρ : ∀ γ : Γ, dist x (γ • x) < ρ → γ • x = x) (hr : 2 * r < ρ) (y : EuclideanSpace ℝ (Fin n)) :
    {γ : Γ | dist y (γ • x) ≤ r}.encard =
      if dist (mk Γ y) (mk Γ x) ≤ r then (Nat.card (MulAction.stabilizer Γ x) : ℕ∞) else 0 := by
  split_ifs with h
  · obtain ⟨δ, hδ⟩ := exists_dist_mk_eq (Γ := Γ) y x
    rw [hδ] at h
    have h1 : {γ : Γ | dist y (γ • x) ≤ r} =
        (fun γ => δ * γ) '' (MulAction.stabilizer Γ x : Set Γ) := by
      ext γ
      constructor
      · intro hγ
        refine ⟨δ⁻¹ * γ, MulAction.mem_stabilizer_iff.2 (hρ _ ?_), by simp⟩
        rw [mul_smul, ← dist_smul δ, smul_inv_smul]
        have h2 := dist_triangle_left (δ • x) (γ • x) y
        have h3 : dist y (γ • x) ≤ r := hγ
        linarith
      · rintro ⟨γ, hγ, rfl⟩
        change dist y ((δ * γ) • x) ≤ r
        rwa [mul_smul, MulAction.mem_stabilizer_iff.1 hγ]
    have : Finite ((MulAction.stabilizer Γ x : Subgroup Γ) : Set Γ) := finite_stabilizer x
    rw [h1, (mul_right_injective δ).encard_image, Set.encard, ENat.card_eq_coe_natCard]
    rfl
  · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
    exact fun γ hγ => h ((dist_mk_le y x γ).trans hγ)

/-- **The volume of small balls**: the ball round `x` has `|Γ_x|` times the volume of the ball round
the image of `x`. -/
theorem exists_card_mul_vol_closedBall_mk (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ r < ρ, (Nat.card (MulAction.stabilizer Γ x) : ℝ≥0∞) *
      vol n (Orbifold Γ) (closedBall (mk Γ x) r) = volume (closedBall x r) := by
  classical
  obtain ⟨ρ, hρ0, hρ⟩ := exists_forall_dist_lt (Γ := Γ) x
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  have hc := countable_of_isCrystallographic Γ
  refine ⟨ρ / 2, half_pos hρ0, fun r hr => ?_⟩
  have h1 (γ : Γ) : ∫⁻ y in D, (closedBall x r).indicator 1 (γ⁻¹ • y) =
      ∫⁻ y in D, {γ : Γ | dist y (γ • x) ≤ r}.indicator (1 : Γ → ℝ≥0∞) γ := by
    refine lintegral_congr fun y => ?_
    have h2 : dist (γ⁻¹ • y) x = dist y (γ • x) := by rw [← dist_smul γ, smul_inv_smul]
    simp only [indicator_apply, mem_closedBall, mem_ofPred_eq, Pi.one_apply, h2]
  have h2 (y : EuclideanSpace ℝ (Fin n)) :
      ∑' γ : Γ, {γ : Γ | dist y (γ • x) ≤ r}.indicator (1 : Γ → ℝ≥0∞) γ =
        (mk Γ ⁻¹' closedBall (mk Γ x) r).indicator
          (fun _ => (Nat.card (MulAction.stabilizer Γ x) : ℝ≥0∞)) y := by
    rw [← tsum_subtype]
    change ∑' _ : {γ : Γ | dist y (γ • x) ≤ r}, (1 : ℝ≥0∞) = _
    rw [ENNReal.tsum_set_one, encard_dist_le hρ (by linarith) y]
    simp only [indicator_apply, mem_preimage, mem_closedBall]
    split_ifs <;> simp
  have hmeas : MeasurableSet (mk Γ ⁻¹' closedBall (mk Γ x) r) :=
    (continuous_mk Γ).measurable measurableSet_closedBall
  rw [← lintegral_indicator_one (μ := volume) (s := closedBall x r) measurableSet_closedBall,
    hD.lintegral_eq_tsum']
  simp_rw [h1]
  rw [← lintegral_tsum fun γ => ?_]
  · simp_rw [h2]
    rw [lintegral_indicator hmeas, setLIntegral_const, vol_orbifold hD,
      Measure.map_apply (continuous_mk Γ).measurable measurableSet_closedBall]
  · have h3 : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | dist y (γ • x) ≤ r} :=
      measurableSet_closedBall
    exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator h3).aemeasurable

variable (Γ) in
/-- **The density of a flat orbifold** at the image of `x` is `1 / |Γ_x|`. -/
theorem hasDensityAt_mk (x : EuclideanSpace ℝ (Fin n)) :
    HasDensityAt n (vol n (Orbifold Γ)) (mk Γ x) (1 / Nat.card (MulAction.stabilizer Γ x)) := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_card_mul_vol_closedBall_mk (Γ := Γ) x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ0] with r hr
  have h1 := congrArg ENNReal.toReal (hρ r hr.2)
  have h2 : (0 : ℝ) < Nat.card (MulAction.stabilizer Γ x) := by exact_mod_cast Nat.card_pos
  have h3 : volume.real (closedBall x r) = omega n * r ^ n := by
    rw [measureReal_def, volume_closedBall_eq_omega x hr.1.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (mul_pos (omega_pos n) (pow_pos hr.1 n)).le]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def, h3] at h1
  have h4 : 0 < omega n * r ^ n := mul_pos (omega_pos n) (pow_pos hr.1 n)
  rw [eq_div_iff h4.ne', ← h1]
  field_simp

/-! ### The inequality of Bishop and Gromov -/

/-- The spheres of a flat orbifold have volume `0`. -/
theorem vol_sphere_mk (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    vol n (Orbifold Γ) (sphere (mk Γ x) r) = 0 := by
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  have hc := countable_of_isCrystallographic Γ
  rw [vol_orbifold hD, Measure.map_apply (continuous_mk Γ).measurable isClosed_sphere.measurableSet]
  refine measure_mono_null (t := ⋃ γ : Γ, sphere (γ • x) r) (fun y hy => ?_)
    (measure_iUnion_null fun γ => ?_)
  · obtain ⟨γ, hγ⟩ := exists_dist_mk_eq (Γ := Γ) y x
    exact mem_iUnion.2 ⟨γ, by rw [mem_sphere, ← hγ]; exact hy⟩
  · exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      (Measure.addHaar_sphere_of_ne_zero _ _ hr)

variable (Γ) in
/-- **The inequality of Bishop and Gromov for flat orbifolds**, at every point. -/
theorem isBishopGromovAt_mk (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    IsBishopGromovAt n (vol n (Orbifold Γ)) (mk Γ x) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfin : IsFiniteMeasure (vol n (Orbifold Γ)) := by
    obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
    have := isFiniteMeasure_restrict.2 (volume_ne_top hD)
    rw [vol_orbifold hD]
    infer_instance
  -- points with trivial isotropy group that converge to `x`
  have hdense : x ∈ closure {y | ∀ γ ∈ Γ, γ ≠ 1 → γ y ≠ y} :=
    (Measure.dense_of_ae (ae_forall_apply_ne Γ)) x
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hdense
  have hlim' : Tendsto (fun i => mk Γ (y i)) atTop (𝓝 (mk Γ x)) :=
    ((continuous_mk Γ).tendsto x).comp hlim
  have h0 := nullSingletonClass_vol hn (Orbifold Γ)
  refine IsBishopGromovAt.of_tendsto (l := atTop) (y := fun i => mk Γ (y i))
    (ν := fun _ => vol n (Orbifold Γ)) (h0.measure_singleton _)
    (fun i => h0.measure_singleton _) (fun i => ?_) fun r hr => ?_
  · obtain ⟨θ, hθ, -⟩ := exists_hasRadialProfile_mk hn (hy i)
    exact hθ.isBishopGromovAt
  · refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop measurableSet_closedBall
        (fun i => measurableSet_closedBall) ?_)
    have h1 : ∀ᵐ q ∂vol n (Orbifold Γ), q ∉ sphere (mk Γ x) r :=
      measure_eq_zero_iff_ae_notMem.1 (vol_sphere_mk x hr.ne')
    filter_upwards [h1] with q hq
    have h2 : Tendsto (fun i => dist q (mk Γ (y i))) atTop (𝓝 (dist q (mk Γ x))) :=
      tendsto_const_nhds.dist hlim'
    simp only [mem_closedBall]
    rcases lt_or_gt_of_ne (show dist q (mk Γ x) ≠ r from hq) with h3 | h3
    · filter_upwards [h2.eventually_lt_const h3] with i hi
      exact iff_of_true hi.le h3.le
    · filter_upwards [h2.eventually_const_lt h3] with i hi
      exact iff_of_false (not_le.2 hi) (not_le.2 h3)

end FlatOrbifold
