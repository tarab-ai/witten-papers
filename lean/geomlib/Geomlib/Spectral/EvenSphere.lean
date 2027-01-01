/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Quotient
import Geomlib.MeasureTheory.PolarBall
import Geomlib.Spectral.SphereQuotient

/-!
# Even functions on spheres round the origin

For an even function `w` on `ℝⁿ` and a radius `r > 0` the inequality of Poincaré on the sphere of
radius `r` has the constant `2 n / r²`, the eigenvalue of the spherical harmonics of degree `2`.

## Main statements

* `UnitSphere.mul_variance_le_energy_of_even`: `2 (d + 1) Var(u) ≤ E(u)` for even functions on
  `S^d`.
* `lipAt_sphere_sq_le`: the local Lipschitz constant of `v ↦ w(r v)` on the unit sphere is at most
  `r` times the norm of the tangential part of the derivative of `w`.
* `mul_integral_sphere_sq_le_of_even`: the inequality for `w`.
-/

open MeasureTheory Set Filter Metric Module InnerProductGeometry
open scoped ENNReal NNReal Topology

noncomputable section

/-- **The inequality of Poincaré for even functions on the sphere** `S^d`: the constant is the
eigenvalue `2 (d + 1)` of the spherical harmonics of degree `2`. -/
theorem UnitSphere.mul_variance_le_energy_of_even {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} [Fact (finrank ℝ V = d + 1)]
    (hd : 2 ≤ d) {K : ℝ≥0} {u : UnitSphere V → ℝ} (hu : LipschitzWith K u)
    (hs : ∀ x y : UnitSphere V, y.1 = -x.1 → u y = u x) :
    2 * (d + 1) * MetricMeasure.variance (MetricMeasure.vol d (UnitSphere V)) u ≤
      MetricMeasure.energy (MetricMeasure.vol d (UnitSphere V)) u := by
  let a : UnitSphere V ≃ᵢ UnitSphere V := UnitSphere.map (LinearIsometryEquiv.neg ℝ)
  have ha : ∀ x, (a x).1 = -x.1 := fun x => rfl
  have ha2 : a ^ 2 = 1 := by
    rw [pow_two]
    refine IsometryEquiv.ext fun x => Subtype.ext ?_
    change (a (a x)).1 = x.1
    rw [ha, ha, neg_neg]
  have hord : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ha2⟩
  have hfin : Finite (Subgroup.zpowers a) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hord.orderOf_pos.ne')
  have := Fintype.ofFinite (Subgroup.zpowers a)
  refine le_of_eq_of_le ?_ (mul_variance_le_energy_of_invariant (G := Subgroup.zpowers a) (k := 2)
    hd (fun l hl0 hl2 x y => ?_) hu fun g hg x => ?_)
  · push_cast
    ring
  · obtain rfl : l = 1 := by omega
    set F : Subgroup.zpowers a → ℝ := fun g => zonal d 1 (inner ℝ x.1 (g.1 y).1) with hF
    let b : Subgroup.zpowers a := ⟨a, Subgroup.mem_zpowers _⟩
    have h2 : ∀ g, F (b * g) = -F g := fun g => by
      have h3 : (inner ℝ x.1 (-(g.1 y).1) : ℝ) = -inner ℝ x.1 (g.1 y).1 := inner_neg_right _ _
      refine (congrArg (zonal d 1) h3).trans ?_
      rw [zonal_neg, pow_one, neg_one_mul]
    have h3 : ∑ g, F g = -∑ g, F g := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft b)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun g _ => h2 g
    exact self_eq_neg.1 h3
  · have h2 : ∀ x, u (a x) = u x := fun x => hs x (a x) (ha x)
    have h3 : ∀ k : ℕ, ∀ x, u ((a ^ k) x) = u x := fun k => by
      induction k with
      | zero => exact fun x => rfl
      | succ k ih => exact fun x => (ih (a x)).trans (h2 x)
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff g a).1
      (hord.mem_powers_iff_mem_zpowers.2 hg)
    exact h3 k x

namespace MetricMeasure

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The local Lipschitz constant of `v ↦ w(r v)` on the unit sphere is at most `r` times the norm of
the tangential part of the derivative of `w`. -/
theorem lipAt_sphere_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {w : V → ℝ} {r : ℝ} (hr : 0 < r) (v : UnitSphere V)
    (h : DifferentiableAt ℝ w (r • v.1)) :
    lipAt (fun v : UnitSphere V => w (r • v.1)) v ^ 2 ≤
      ENNReal.ofReal (r ^ 2 * (‖fderiv ℝ w (r • v.1)‖ ^ 2 - fderiv ℝ w (r • v.1) v.1 ^ 2)) := by
  set L := fderiv ℝ w (r • v.1) with hL
  set l := (InnerProductSpace.toDual ℝ V).symm L with hl
  have hL' : ∀ y, L y = inner ℝ l y := fun y => by rw [hl, InnerProductSpace.toDual_symm_apply]
  have hv : ‖v.1‖ = 1 := v.norm_coe
  set t := l - (L v.1) • v.1 with ht
  have ht2 : ‖t‖ ^ 2 = ‖L‖ ^ 2 - L v.1 ^ 2 := by
    rw [ht, norm_sub_sq_real, inner_smul_right, ← hL', norm_smul, hv, hl,
      LinearIsometryEquiv.norm_map, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [← ht2, ← mul_pow, ENNReal.ofReal_pow (by positivity)]
  gcongr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => lipAt_le_of_eventually ?_
  have h1 := h.hasFDerivAt.isLittleO.bound (show 0 < (ε : ℝ) / (2 * r) by positivity)
  have hc : Continuous fun y : UnitSphere V => r • y.1 := by
    have : Continuous fun y : UnitSphere V => y.1 := continuous_subtypeVal
    fun_prop
  have h2 := hc.continuousAt.eventually h1
  have h3 : ∀ᶠ y : UnitSphere V in 𝓝 v, r * |L v.1| * ‖y.1 - v.1‖ < ε := by
    have : Continuous fun y : UnitSphere V => y.1 := continuous_subtypeVal
    refine (Continuous.tendsto' (by fun_prop) v 0 (by simp)).eventually_lt_const ?_
    exact_mod_cast hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds h3] with y hy hy3
  have h4 : ‖y.1 - v.1‖ ≤ dist y v := norm_sub_le_angle y.norm_coe hv
  have h5 : inner ℝ v.1 (y.1 - v.1) = -(‖y.1 - v.1‖ ^ 2 / 2) := by
    have h6 := norm_sub_sq_real y.1 v.1
    rw [y.norm_coe, hv, real_inner_comm] at h6
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hv, h6]
    ring
  have h6 : L (r • y.1 - r • v.1) =
      r * (inner ℝ t (y.1 - v.1) - L v.1 * (‖y.1 - v.1‖ ^ 2 / 2)) := by
    rw [← smul_sub, map_smul, smul_eq_mul, hL', ht, inner_sub_left, inner_smul_left, h5]
    simp only [conj_trivial]
    ring
  have h7 : |w (r • y.1) - w (r • v.1)| ≤ (r * ‖t‖ + ε) * ‖y.1 - v.1‖ := by
    have h8 : |w (r • y.1) - w (r • v.1) - L (r • y.1 - r • v.1)| ≤
        ε / (2 * r) * ‖r • y.1 - r • v.1‖ := hy
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, smul_sub] at h8
    have h9 : ε / (2 * r) * (r * ‖y.1 - v.1‖) = ε / 2 * ‖y.1 - v.1‖ := by field_simp
    rw [h9] at h8
    have h10 : |L (r • y.1 - r • v.1)| ≤ r * ‖t‖ * ‖y.1 - v.1‖ + ε / 2 * ‖y.1 - v.1‖ := by
      rw [h6, abs_mul, abs_of_pos hr]
      have h11 : |inner ℝ t (y.1 - v.1) - L v.1 * (‖y.1 - v.1‖ ^ 2 / 2)| ≤
          ‖t‖ * ‖y.1 - v.1‖ + |L v.1| * (‖y.1 - v.1‖ ^ 2 / 2) := by
        refine (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y.1 - v.1‖ ^ 2 / 2)]
      have h12 := mul_le_mul_of_nonneg_left h11 hr.le
      have h13 := mul_le_mul_of_nonneg_right hy3.le (norm_nonneg (y.1 - v.1))
      nlinarith
    calc |w (r • y.1) - w (r • v.1)| = |w (r • y.1) - w (r • v.1) - L (r • y.1 - r • v.1) +
          L (r • y.1 - r • v.1)| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  rw [← ofReal_norm, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity)
    ε.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h7.trans (by gcongr))

/-- **The inequality of Poincaré for an even function on the sphere of radius `r`.** -/
theorem mul_integral_sphere_sq_le_of_even {n : ℕ} (hn : 3 ≤ n) {w : 𝔼 n → ℝ} {K : ℝ≥0}
    (hw : LipschitzWith K w) (he : ∀ y, w (-y) = w y) {r : ℝ} (hr : 0 < r)
    (hd : ∀ᵐ v : sphere (0 : 𝔼 n) 1 ∂sphereMeasure n, DifferentiableAt ℝ w (r • (v : 𝔼 n))) :
    2 * n * ∫ v : sphere (0 : 𝔼 n) 1, (w (r • (v : 𝔼 n)) - sphereMean w r) ^ 2 ∂sphereMeasure n ≤
      ∫ v : sphere (0 : 𝔼 n) 1, r ^ 2 * (‖fderiv ℝ w (r • (v : 𝔼 n))‖ ^ 2 -
        fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) ^ 2) ∂sphereMeasure n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hF : Fact (finrank ℝ (𝔼 (d + 1)) = d + 1) := ⟨by simp⟩
  have hd0 : 0 < d := by omega
  have hp := UnitSphere.measurePreserving_ofSphere (V := 𝔼 (d + 1)) hd0
  set u : UnitSphere (𝔼 (d + 1)) → ℝ := fun v => w (r • v.1) with hu
  have huL : LipschitzWith (K * r.toNNReal) u := LipschitzWith.of_dist_le_mul fun x y => by
    refine (hw.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hr.le, mul_assoc, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr.le]
    gcongr
    exact norm_sub_le_angle x.norm_coe y.norm_coe
  have hint : ∀ f : UnitSphere (𝔼 (d + 1)) → ℝ, Continuous f →
      ∫ v, f v ∂vol d (UnitSphere (𝔼 (d + 1))) =
        ∫ v : sphere (0 : 𝔼 (d + 1)) 1, f (UnitSphere.ofSphere v) ∂sphereMeasure (d + 1) :=
    fun f hf => by
      rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  have h1 := UnitSphere.mul_variance_le_energy_of_even (by omega : 2 ≤ d) huL fun x y hxy => by
    simp only [hu]
    rw [hxy, smul_neg, he]
  have h2 : ⨍ v, u v ∂vol d (UnitSphere (𝔼 (d + 1))) = sphereMean w r := by
    rw [average_eq, sphereMean, average_eq, hint u huL.continuous, measureReal_def,
      ← hp.map_eq, Measure.map_apply hp.measurable MeasurableSet.univ]
    rfl
  rw [variance, h2, hint (fun v => (u v - sphereMean w r) ^ 2)
    ((huL.continuous.sub continuous_const).pow 2)] at h1
  push_cast
  refine h1.trans ?_
  have h3 : AEStronglyMeasurable (fun v : sphere (0 : 𝔼 (d + 1)) 1 =>
      r ^ 2 * (‖fderiv ℝ w (r • (v : 𝔼 (d + 1)))‖ ^ 2 -
        fderiv ℝ w (r • (v : 𝔼 (d + 1))) (v : 𝔼 (d + 1)) ^ 2)) (sphereMeasure (d + 1)) := by
    have h4 := measurable_fderiv_sphere w r
    have h5 : Measurable fun v : sphere (0 : 𝔼 (d + 1)) 1 => fderiv ℝ w (r • (v : 𝔼 (d + 1))) :=
      (measurable_fderiv ℝ w).comp (by fun_prop)
    exact ((((h5.norm).pow_const 2).sub (h4.pow_const 2)).const_mul _).aestronglyMeasurable
  have hnn : ∀ v : sphere (0 : 𝔼 (d + 1)) 1, 0 ≤ r ^ 2 *
      (‖fderiv ℝ w (r • (v : 𝔼 (d + 1)))‖ ^ 2 -
        fderiv ℝ w (r • (v : 𝔼 (d + 1))) (v : 𝔼 (d + 1)) ^ 2) := fun v => by
    refine mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
    rw [← sq_abs (fderiv ℝ w _ _)]
    gcongr
    simpa using (fderiv ℝ w (r • (v : 𝔼 (d + 1)))).le_opNorm (v : 𝔼 (d + 1))
  rw [energy, integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) h3]
  refine ENNReal.toReal_mono (ne_of_lt ?_) ?_
  · refine (lintegral_mono (g := fun _ => ENNReal.ofReal (r ^ 2 * (K : ℝ) ^ 2))
      fun v => ?_).trans_lt ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      refine (sub_le_self _ (sq_nonneg _)).trans ?_
      gcongr
      exact norm_fderiv_le_of_lipschitz ℝ hw
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · rw [← hp.map_eq, lintegral_map ((measurable_lipAt huL.continuous).pow_const 2) hp.measurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hd] with v hv
    exact lipAt_sphere_sq_le hr (UnitSphere.ofSphere v) hv

end MetricMeasure
