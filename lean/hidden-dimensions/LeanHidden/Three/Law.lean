/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Complete

/-!
# Three points: the law with the angle

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Theorem 5.6, the definition of the
law and part (i).

For `s + t + r < 2` the cosine `c` is given by the law of cosines; for `s + t + r > 2` it is uniform
on `[-1, c_*]`.

## Main statements

* `ThreePoints.map_fst_law`: Theorem 5.6 (i), the profile.
* `ThreePoints.symm_left_law`, `ThreePoints.symm_right_law`: rule (R1).
* `ThreePoints.integral_law_mul_cos`: in a mean, `c` can be replaced by its mean `c̄(s, t, r)`.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ThreePoints

/-- `c_* = (s² + t² - (2 - s - t)²) / 2st`. -/
noncomputable def cStar (s t : ℝ) : ℝ := (s ^ 2 + t ^ 2 - (2 - s - t) ^ 2) / (2 * s * t)

/-- The law `P` with the angle: the law of cosines for `s + t + r < 2`, and uniform on `[-1, c_*]`
for `s + t + r > 2`. The last variable of the product is uniform on `[0, 1]`. -/
noncomputable def law : Measure (ℝ × ℝ × ℝ × ℝ) :=
  (distLaw.prod (volume.restrict (Icc (0 : ℝ) 1))).map fun z =>
    (z.1.1, z.1.2.1, z.1.2.2,
      if z.1.1 + z.1.2.1 + z.1.2.2 < 2 then
        (z.1.1 ^ 2 + z.1.2.1 ^ 2 - z.1.2.2 ^ 2) / (2 * z.1.1 * z.1.2.1)
      else -1 + z.2 * (cStar z.1.1 z.1.2.1 + 1))

/-- The mean of `c` for given `(s, t, r)`. -/
noncomputable def cBar (s t r : ℝ) : ℝ :=
  if s + t + r < 2 then (s ^ 2 + t ^ 2 - r ^ 2) / (2 * s * t) else -((1 - s) * (1 - t) / (s * t))

/-- The density of `(s, t)` for given `r`. -/
noncomputable def density (r s t : ℝ) : ℝ := 9 * s ^ 2 * t ^ 2 * kernel s t r

/-- The cosine as a function of the three distances and of a uniform number `u` in `[0, 1]`. -/
noncomputable def cosOf (q : ℝ × ℝ × ℝ) (u : ℝ) : ℝ :=
  if q.1 + q.2.1 + q.2.2 < 2 then (q.1 ^ 2 + q.2.1 ^ 2 - q.2.2 ^ 2) / (2 * q.1 * q.2.1)
  else -1 + u * (cStar q.1 q.2.1 + 1)

theorem measurable_cosOf : Measurable fun z : (ℝ × ℝ × ℝ) × ℝ => cosOf z.1 z.2 := by
  unfold cosOf cStar
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem measurable_lawMap : Measurable fun z : (ℝ × ℝ × ℝ) × ℝ =>
    (z.1.1, z.1.2.1, z.1.2.2, cosOf z.1 z.2) := by
  have := measurable_cosOf
  fun_prop

@[fun_prop]
theorem measurable_cBar : Measurable fun q : ℝ × ℝ × ℝ => cBar q.1 q.2.1 q.2.2 := by
  unfold cBar
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem Measurable.cBar {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => cBar (f x) (g x) (h x) :=
  measurable_cBar.comp (hf.prodMk (hg.prodMk hh))

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp⟩

theorem law_eq : law = (distLaw.prod unif).map fun z => (z.1.1, z.1.2.1, z.1.2.2, cosOf z.1 z.2) :=
  rfl

instance : IsProbabilityMeasure law := by
  rw [law_eq]
  infer_instance

/-- The law of the three distances under `law`. -/
theorem map_law_dist : law.map (fun q => (q.1, q.2.1, q.2.2.1)) = distLaw := by
  rw [law_eq, Measure.map_map (by fun_prop) measurable_lawMap]
  have : ((fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) ∘
      fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.1, z.1.2.1, z.1.2.2, cosOf z.1 z.2)) = Prod.fst := rfl
  rw [this, Measure.map_fst_prod]
  simp

theorem integral_law_dist {f : ℝ × ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f distLaw) :
    ∫ q, f (q.1, q.2.1, q.2.2.1) ∂law = ∫ q, f q ∂distLaw := by
  rw [← map_law_dist] at hf ⊢
  rw [integral_map (by fun_prop) hf]

theorem integrable_law_dist {f : ℝ × ℝ × ℝ → ℝ} (hf : Integrable f distLaw) :
    Integrable (fun q => f (q.1, q.2.1, q.2.2.1)) law := by
  rw [← map_law_dist] at hf
  exact hf.comp_measurable (by fun_prop)

/-- The law of the first distance. -/
theorem map_fst_law_eq : law.map Prod.fst = radial := by
  have h1 : (Prod.fst : ℝ × ℝ × ℝ × ℝ → ℝ) =
      (Prod.fst ∘ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ∘ fun q => (q.1, q.2.1, q.2.2.1) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_law_dist,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_distLaw]
  change (radial.prod radial).map Prod.fst = radial
  rw [Measure.map_fst_prod]
  simp

/-- The first two distances are independent. -/
theorem map_law_fst_snd : law.map (fun q => (q.1, q.2.1)) = radial.prod radial := by
  have h1 : (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1)) =
      (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ∘ fun q => (q.1, q.2.1, q.2.2.1) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_law_dist, map_distLaw]
  rfl

theorem integral_law_fst {f : ℝ → ℝ} (hf : AEStronglyMeasurable f radial) :
    ∫ q, f q.1 ∂law = ∫ r, f r ∂radial := by
  rw [← map_fst_law_eq] at hf ⊢
  rw [integral_map (by fun_prop) hf]

/-- **Theorem 5.6 (i).** The profile is `1` on `(0, 1)` and `0` after. -/
theorem map_fst_law : law.map Prod.fst = (volume.restrict (Ioi 0)).withDensity
    fun r => ENNReal.ofReal (3 * r ^ 2 * if r < 1 then 1 else 0) := by
  rw [map_fst_law_eq, radial, ← restrict_Ioo_eq_restrict_Ioc]
  have h1 : (fun r : ℝ => ENNReal.ofReal (3 * r ^ 2 * if r < 1 then 1 else 0)) =
      (Iio 1).indicator fun r => ENNReal.ofReal (3 * r ^ 2) := by
    ext r
    by_cases h : r < 1
    · simp [h]
    · simp [h]
  rw [h1, withDensity_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio]

theorem symm_left_law : law.map (fun q => (q.2.1, q.1, q.2.2.1)) =
    law.map (fun q => (q.1, q.2.1, q.2.2.1)) := by
  have h1 : (fun q : ℝ × ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2.1)) =
      (fun q : ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2)) ∘ fun q => (q.1, q.2.1, q.2.2.1) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_law_dist, map_distLaw_swap_left]

theorem symm_right_law : law.map (fun q => (q.1, q.2.2.1, q.2.1)) =
    law.map (fun q => (q.1, q.2.1, q.2.2.1)) := by
  have h1 : (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.2.1, q.2.1)) =
      (fun q : ℝ × ℝ × ℝ => (q.1, q.2.2, q.2.1)) ∘ fun q => (q.1, q.2.1, q.2.2.1) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_law_dist, map_distLaw_swap_right]

/-! ### The angle -/

theorem abs_lawOfCosines_le {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : |s - t| ≤ r)
    (h2 : r ≤ s + t) : |(s ^ 2 + t ^ 2 - r ^ 2) / (2 * s * t)| ≤ 1 := by
  have h3 : (s - t) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [neg_abs_le (s - t)])
    ((le_abs_self _).trans h1)
  have h4 : r ^ 2 ≤ (s + t) ^ 2 := pow_le_pow_left₀ ((abs_nonneg _).trans h1) h2 2
  rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem cStar_mem {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (h : 1 ≤ s + t) :
    cStar s t ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  exact abs_le.1 (abs_lawOfCosines_le hs0 ht0 (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith))

theorem abs_cosOf_le {q : ℝ × ℝ × ℝ} (h1 : q.1 ∈ Ioo (0 : ℝ) 1) (h2 : q.2.1 ∈ Ioo (0 : ℝ) 1)
    (h3 : q.2.2 < 1) (h4 : |q.1 - q.2.1| ≤ q.2.2) (h5 : q.2.2 ≤ q.1 + q.2.1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : |cosOf q u| ≤ 1 := by
  unfold cosOf
  split_ifs with h
  · exact abs_lawOfCosines_le h1.1 h2.1 h4 h5
  · obtain ⟨h6, h7⟩ := cStar_mem (Ioo_subset_Ioc_self h1) (Ioo_subset_Ioc_self h2)
      (by linarith)
    have h8 : 0 ≤ u * (cStar q.1 q.2.1 + 1) := mul_nonneg hu.1 (by linarith)
    have h9 : u * (cStar q.1 q.2.1 + 1) ≤ 1 * (cStar q.1 q.2.1 + 1) :=
      mul_le_mul_of_nonneg_right hu.2 (by linarith)
    rw [abs_le]
    constructor <;> linarith

theorem ae_prod_unif : ∀ᵐ z ∂distLaw.prod unif, z.2 ∈ Icc (0 : ℝ) 1 ∧
    z.1.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      |z.1.1 - z.1.2.1| ≤ z.1.2.2 ∧ z.1.2.2 ≤ z.1.1 + z.1.2.1 :=
  (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)).and
    (Measure.quasiMeasurePreserving_fst.ae ae_distLaw)

/-- `P` is supported on triangles. -/
theorem ae_law : ∀ᵐ q ∂law, (q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.1 ∈ Ioo (0 : ℝ) 1 ∧
    q.2.2.1 ∈ Ioo (0 : ℝ) 1) ∧
    |q.1 - q.2.1| ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.1 + q.2.1 ∧ |q.2.2.2| ≤ 1 := by
  rw [law_eq, ae_map_iff measurable_lawMap.aemeasurable (by measurability)]
  filter_upwards [ae_prod_unif] with z ⟨hu, h1, h2, h3, h4, h5⟩
  exact ⟨⟨h1, h2, h3⟩, h4, h5, abs_cosOf_le h1 h2 h3.2 h4 h5 hu⟩

theorem abs_cBar_le {s t r : ℝ} (h : kernel s t r ≠ 0) : |cBar s t r| ≤ 1 := by
  obtain ⟨⟨hs, hs1⟩, ⟨ht, ht1⟩, ⟨hr, hr1⟩, h1, h2⟩ := mem_of_kernel_ne_zero h
  unfold cBar
  split_ifs with h3
  · exact abs_lawOfCosines_le hs ht h1 h2
  · have h4 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (by linarith) (by linarith)
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith

/-- The mean of the cosine for given distances. -/
theorem integral_cosOf {q : ℝ × ℝ × ℝ} (h1 : q.1 ≠ 0) (h2 : q.2.1 ≠ 0) :
    ∫ u, cosOf q u ∂unif = cBar q.1 q.2.1 q.2.2 := by
  unfold cosOf cBar
  split_ifs with h
  · simp
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, integral_id, cStar]
    simp only [intervalIntegral.integral_const]
    field_simp
    ring

/-- In a mean with respect to `law`, `c` can be replaced by `c̄(s, t, r)`. -/
theorem integral_law_mul_cos {f : ℝ × ℝ × ℝ → ℝ} (hf : Integrable f distLaw) :
    Integrable (fun q => f (q.1, q.2.1, q.2.2.1) * q.2.2.2) law ∧
    ∫ q, f (q.1, q.2.1, q.2.2.1) * q.2.2.2 ∂law =
      ∫ q, f q * cBar q.1 q.2.1 q.2.2 ∂distLaw := by
  have h1 : Integrable (fun q : ℝ × ℝ × ℝ × ℝ => f (q.1, q.2.1, q.2.2.1) * q.2.2.2) law := by
    refine (integrable_law_dist hf).mul_bdd (c := 1) (by fun_prop) ?_
    exact ae_law.mono fun q hq => hq.2.2.2
  refine ⟨h1, ?_⟩
  have h2 := h1
  rw [law_eq] at h1 ⊢
  rw [integral_map measurable_lawMap.aemeasurable h1.aestronglyMeasurable]
  have h3 := h1.comp_measurable measurable_lawMap
  refine (integral_prod _ h3).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_distLaw] with q hq
  simp only [Function.comp_apply, Prod.mk.eta]
  rw [integral_const_mul, integral_cosOf hq.1.1.ne' hq.2.1.1.ne']

/-! ### The law for given `r` -/

/-- The mean with respect to `distLaw`, first for given `r`. -/
theorem integral_distLaw_eq {f : ℝ × ℝ × ℝ → ℝ} (hf : Integrable f distLaw) :
    ∫ q, f q ∂distLaw = ∫ r, ∫ z, f (z.1, z.2, r) * kernel z.1 z.2 r ∂radial.prod radial
      ∂radial := by
  rw [integral_distLaw]
  have h1 := integrable_distLaw_iff.1 hf
  have h2 := measurePreserving_prodAssoc radial radial radial
  rw [← h2.integral_comp' (g := fun q : ℝ × ℝ × ℝ => f q * kernel q.1 q.2.1 q.2.2)]
  have h3 := (h2.integrable_comp h1.aestronglyMeasurable).2 h1
  exact integral_prod_symm _ h3

/-- The integral with the density `density r s t`. -/
theorem integral_density (f : ℝ × ℝ → ℝ) (r : ℝ) :
    ∫ z : ℝ × ℝ, f z * density r z.1 z.2 =
      ∫ z, f z * kernel z.1 z.2 r ∂radial.prod radial := by
  set w : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator fun r => ENNReal.ofReal (3 * r ^ 2)
  have hw : Measurable w := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have h1 : radial = volume.withDensity w := by
    rw [radial, withDensity_indicator measurableSet_Ioc]
  have hw' (x : ℝ) : w x < ∞ := by
    simp only [w, indicator_apply]
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have h3 : SFinite (volume.withDensity w) := h1 ▸ inferInstance
  rw [h1, prod_withDensity hw hw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun z => ENNReal.mul_lt_top (hw' _) (hw' _))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [smul_eq_mul, density]
  by_cases h : kernel z.1 z.2 r = 0
  · simp [h]
  · obtain ⟨h3, h4, -⟩ := mem_of_kernel_ne_zero h
    simp only [w, indicator_of_mem h3, indicator_of_mem h4]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring

end ThreePoints
