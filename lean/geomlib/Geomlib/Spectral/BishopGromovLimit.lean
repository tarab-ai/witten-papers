/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.RadialProfile
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Volumes of balls and limits for the inequality of Bishop and Gromov

`IsBishopGromovAt n μ p` is the inequality of Bishop and Gromov for annuli with centre `p`. If the
point `p` has no mass, it says in particular that `μ (B_r(p)) / r^n` does not increase.

## Main statements

* `isBishopGromovAt_iff_real`: the inequality in terms of the volumes of balls, as real numbers.
* `IsBishopGromovAt.measureReal_closedBall_mul_le`: `μ (B_r(p)) / r^n` does not increase.
* `IsBishopGromovAt.measureReal_closedBall_le`: a ball has at most the volume `d ω r^n`, where `d`
  is the density of the centre.
* `IsBishopGromovAt.exists_hasDensityAt`: the density exists, if the quotients are bounded.
* `card_le_of_isBishopGromovAt`: the number of points of an `ε`-separated set is bounded by `n`, `ε`
  and the diameter.
* `IsBishopGromovAt.of_tendsto`: the inequality passes to a limit of spaces, if the volumes of the
  balls converge.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

/-- For `n > 0` the points have volume `0`. -/
theorem nullSingletonClass_vol {n : ℕ} (hn : 0 < n) (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : NullSingletonClass (vol n X) := by
  have h1 := Measure.nullSingletonClass_hausdorff X (d := (n : ℝ)) (by exact_mod_cast hn)
  refine ⟨fun x => ?_⟩
  rw [vol, Measure.euclideanHausdorffMeasure_def, smul_apply, measure_singleton, smul_zero]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {n : ℕ}
  {p : X} {d : ℝ}

private theorem measureReal_annulus [IsFiniteMeasure μ] {r R : ℝ} (hr : r ≤ R) :
    μ.real {x | r < dist x p ∧ dist x p ≤ R} =
      μ.real (closedBall p R) - μ.real (closedBall p r) := by
  rw [← measureReal_sdiff (closedBall_subset_closedBall hr) measurableSet_closedBall]
  congr 1
  ext x
  simp [and_comm]

/-- The inequality of Bishop and Gromov in terms of the volumes of balls. -/
theorem isBishopGromovAt_iff_real [IsFiniteMeasure μ] : IsBishopGromovAt n μ p ↔
    ∀ ⦃r R s S : ℝ⦄, 0 ≤ r → r < R → s < S → r ≤ s → R ≤ S →
      (μ.real (closedBall p S) - μ.real (closedBall p s)) * (R ^ n - r ^ n) ≤
        (μ.real (closedBall p R) - μ.real (closedBall p r)) * (S ^ n - s ^ n) := by
  refine forall₄_congr fun r R s S => forall_congr' fun h0 => forall_congr' fun h1 =>
    forall_congr' fun h2 => forall_congr' fun h3 => forall_congr' fun h4 => ?_
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal, ← measureReal_def,
    ← measureReal_def, measureReal_annulus h1.le, measureReal_annulus h2.le]
  · exact sub_nonneg.2 (pow_le_pow_left₀ (h0.trans h3) h2.le _)
  · exact sub_nonneg.2 (pow_le_pow_left₀ h0 h1.le _)

/-- **The volume of balls**: `μ (B_r(p)) / r^n` does not increase, if `p` has no mass. -/
theorem IsBishopGromovAt.measureReal_closedBall_mul_le [IsFiniteMeasure μ] (hn : 0 < n)
    (h : IsBishopGromovAt n μ p) (h0 : μ {p} = 0) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    μ.real (closedBall p s) * r ^ n ≤ μ.real (closedBall p r) * s ^ n := by
  have h1 := isBishopGromovAt_iff_real.1 h le_rfl hr (hr.trans_le hrs) le_rfl hrs
  have h2 : μ.real (closedBall p 0) = 0 := by rw [closedBall_zero, measureReal_def, h0]; rfl
  rwa [h2, zero_pow hn.ne', sub_zero, sub_zero, sub_zero, sub_zero] at h1

omit [BorelSpace X] in
/-- A point with a finite density has no mass. -/
theorem HasDensityAt.measure_singleton [IsFiniteMeasure μ] (hn : 0 < n)
    (hd : HasDensityAt n μ p d) : μ {p} = 0 := by
  have h1 : Tendsto (fun r : ℝ => omega n * r ^ n) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => omega n * r ^ n := by fun_prop
    have h2 := this.continuousWithinAt (s := Ioi 0) (x := 0)
    rwa [ContinuousWithinAt, zero_pow hn.ne', mul_zero] at h2
  have h2 := hd.mul h1
  rw [mul_zero] at h2
  have h3 : μ.real {p} ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h4 : omega n * r ^ n ≠ 0 := (mul_pos (omega_pos n) (pow_pos hr n)).ne'
    rw [div_mul_cancel₀ _ h4]
    exact measureReal_mono (singleton_subset_iff.2 (mem_closedBall_self (le_of_lt hr)))
  exact (measureReal_eq_zero_iff).1 (le_antisymm h3 measureReal_nonneg)

/-- A ball has at most the volume of the ball of the same radius in a cone with the density of the
centre. -/
theorem IsBishopGromovAt.measureReal_closedBall_le [IsFiniteMeasure μ] (hn : 0 < n)
    (h : IsBishopGromovAt n μ p) (hd : HasDensityAt n μ p d) {r : ℝ} (hr : 0 < r) :
    μ.real (closedBall p r) ≤ d * (omega n * r ^ n) := by
  have hω := omega_pos n
  rw [← div_le_iff₀ (by positivity)]
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have h1 := h.measureReal_closedBall_mul_le hn (hd.measure_singleton hn) hs.1 hs.2.le
  have h2 := hs.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = omega n * (μ.real (closedBall p r) * s ^ n) := by ring
    _ ≤ omega n * (μ.real (closedBall p s) * r ^ n) := by gcongr
    _ = _ := by ring

/-- **The density exists**, if the volumes of small balls are bounded by a multiple of `r^n`; every
quotient `μ (B_r(p)) / (ω r^n)` is at most the density. -/
theorem IsBishopGromovAt.exists_hasDensityAt [IsFiniteMeasure μ] (hn : 0 < n)
    (h : IsBishopGromovAt n μ p) (h0 : μ {p} = 0) {C : ℝ}
    (hC : ∀ r, 0 < r → μ.real (closedBall p r) ≤ C * (omega n * r ^ n)) :
    ∃ d ≤ C, HasDensityAt n μ p d ∧ ∀ r, 0 < r → μ.real (closedBall p r) / (omega n * r ^ n) ≤ d :=
    by
  have hω := omega_pos n
  let q : ℝ → ℝ := fun r => μ.real (closedBall p r) / (omega n * r ^ n)
  have hq : AntitoneOn q (Ioi 0) := by
    intro r hr s hs hrs
    have hr' : 0 < r := hr
    have hs' : 0 < s := hs
    have h1 := h.measureReal_closedBall_mul_le hn h0 hr hrs
    simp only [q]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = omega n * (μ.real (closedBall p s) * r ^ n) := by ring
      _ ≤ omega n * (μ.real (closedBall p r) * s ^ n) := by gcongr
      _ = _ := by ring
  have hqC : ∀ r, 0 < r → q r ≤ C := fun r hr =>
    (div_le_iff₀ (by positivity)).2 (hC r hr)
  have hbdd : BddAbove (q '' Ioi 0) := ⟨C, by
    rintro _ ⟨r, hr, rfl⟩
    exact hqC r hr⟩
  refine ⟨sSup (q '' Ioi 0), csSup_le ((nonempty_Ioi).image q) ?_,
    hq.tendsto_nhdsGT hbdd, fun r hr => le_csSup hbdd ⟨r, hr, rfl⟩⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hqC r hr

/-- **Separated sets**: in a space of diameter at most `D`, in which the inequality of Bishop and
Gromov holds at all points, a set of points with mutual distances at least `ε` has at most
`(3 D / ε)^n` points (`D ≥ ε`). -/
theorem card_le_of_isBishopGromovAt [IsFiniteMeasure μ] (hn : 0 < n)
    (h : ∀ p, IsBishopGromovAt n μ p) (h0 : ∀ p, μ {p} = 0) (hμ : 0 < μ.real univ) {D ε : ℝ}
    (hD : ∀ x y : X, dist x y ≤ D) (hε : 0 < ε) (hεD : ε ≤ D) (s : Finset X)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) : (s.card : ℝ) ≤ (3 * D / ε) ^ n := by
  have hD0 : 0 < D := hε.trans_le hεD
  have h1 : ∀ x : X, μ.real univ * (ε / 3) ^ n ≤ μ.real (closedBall x (ε / 3)) * D ^ n := by
    intro x
    have h2 := (h x).measureReal_closedBall_mul_le hn (h0 x) (r := ε / 3) (s := D) (by positivity)
      (by linarith)
    rwa [eq_univ_of_forall fun y => mem_closedBall.2 (hD y x)] at h2
  have h2 : ∑ x ∈ s, μ.real (closedBall x (ε / 3)) ≤ μ.real univ := by
    rw [← measureReal_biUnion_finset]
    · exact measureReal_mono (subset_univ _)
    · intro x hx y hy hxy
      exact closedBall_disjoint_closedBall (by linarith [hs x hx y hy hxy])
    · exact fun x _ => measurableSet_closedBall
  have h3 : s.card * (μ.real univ * (ε / 3) ^ n) ≤ μ.real univ * D ^ n := by
    calc s.card * (μ.real univ * (ε / 3) ^ n) = ∑ x ∈ s, μ.real univ * (ε / 3) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, μ.real (closedBall x (ε / 3)) * D ^ n := Finset.sum_le_sum fun x _ => h1 x
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          gcongr
  have h4 : (3 * D / ε) ^ n = D ^ n / (ε / 3) ^ n := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [h4, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hμ
  linarith

/-- **The inequality of Bishop and Gromov passes to a limit** of spaces with base points, if the
volumes of the balls round these points converge. -/
theorem IsBishopGromovAt.of_tendsto [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} [∀ i, IsFiniteMeasure (ν i)] {y : ∀ i, Y i} (h0 : μ {p} = 0)
    (hy : ∀ i, ν i {y i} = 0) (h : ∀ i, IsBishopGromovAt n (ν i) (y i))
    (hν : ∀ r, 0 < r →
      Tendsto (fun i => (ν i).real (closedBall (y i) r)) l (𝓝 (μ.real (closedBall p r)))) :
    IsBishopGromovAt n μ p := by
  have hν' : ∀ r, 0 ≤ r →
      Tendsto (fun i => (ν i).real (closedBall (y i) r)) l (𝓝 (μ.real (closedBall p r))) := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · simp [closedBall_zero, measureReal_def, h0, hy]
    · exact hν r hr
  refine isBishopGromovAt_iff_real.2 fun r R s S h1 h2 h3 h4 h5 => ?_
  have hR := h1.trans h2.le
  have hs := h1.trans h4
  exact le_of_tendsto_of_tendsto'
    (((hν' S (hs.trans h3.le)).sub (hν' s hs)).mul_const _)
    (((hν' R hR).sub (hν' r h1)).mul_const _)
    fun i => isBishopGromovAt_iff_real.1 (h i) h1 h2 h3 h4 h5

/-- Example: the density of the centre of a ball in `ℝⁿ` is found from the volumes of balls. -/
example {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 0 < r) :
    (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).real (closedBall 0 r) ≤
      1 * (omega n * r ^ n) :=
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    ⟨by simpa using measure_closedBall_lt_top⟩
  (hasRadialProfile_closedBall hn hR.le).isBishopGromovAt.measureReal_closedBall_le hn
    (hasDensityAt_closedBall n hR) hr

end MetricMeasure
