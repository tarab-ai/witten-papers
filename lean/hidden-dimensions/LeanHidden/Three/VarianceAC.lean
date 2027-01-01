/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Three points: variance and energy for all functions of finite energy

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Theorem 5.6 (v), "every function
`g₁(d_p) + g₂(d_q)`", and the last sentence of its proof, "The general case follows by
approximation".

The class of functions is `FiniteEnergy`: `g₁` and `g₂` are absolutely continuous on every
`[a, b] ⊆ (0, 1)`, and `∫ g_i'(s)² 3s² ds < ∞`. This says that the gradient of `g_i(|x|)` is in `L²`
of the unit ball. The functions can be unbounded at `0`, for example `s^{-1/4}`. No condition on
`∫ g_i² 3s² ds` is needed: `|g_i(s)| ≤ D / √s` follows, so all integrals of the theorem converge
(`integrable_of_finiteEnergy`). Nothing is stated for functions outside this class. If `g₁` is
absolutely continuous on every `[a, b] ⊆ (0, 1)`, but `∫ g₁'(s)² 3s² ds = ∞`, then the energy of
`g₁(d_p)` is infinite. In the paper the class is not named.

Proof: the derivatives are truncated at `±N`. This gives Lipschitz functions, for which the theorem
is `ThreePoints.variance_le_energy`, and `N → ∞` by dominated convergence.

## Main statements

* `ThreePoints.FiniteEnergy`, `ThreePoints.FiniteEnergy.of_lipschitz`: the class of functions.
* `ThreePoints.integrable_of_finiteEnergy`: the integrals converge.
* `ThreePoints.variance_le_energy_of_finiteEnergy`: Theorem 5.6 (v) for this class.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology ENNReal NNReal Interval

namespace ThreePoints

/-- The functions `g` of the distance with a gradient in `L²` of the unit ball: `g` is absolutely
continuous on every `[a, b] ⊆ (0, 1)`, and `∫ g'(s)² 3s² ds` is finite. -/
structure FiniteEnergy (g : ℝ → ℝ) : Prop where
  ac : ∀ a b, 0 < a → a ≤ b → b < 1 → AbsolutelyContinuousOnInterval g a b
  energy : Integrable (fun s => deriv g s ^ 2) radial

/-- Lipschitz functions have finite energy. -/
theorem FiniteEnergy.of_lipschitz {g : ℝ → ℝ} (hg : ∃ K, LipschitzWith K g) : FiniteEnergy g where
  ac a b _ _ _ := ac_of_lipschitz hg a b
  energy := (memLp_deriv_of_lipschitz hg 2).integrable_sq

/-! ### Truncation -/

private noncomputable def trunc (N : ℕ) (x : ℝ) : ℝ := max (-N) (min x N)

private theorem abs_trunc_le (N : ℕ) (x : ℝ) : |trunc N x| ≤ N := by
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem abs_trunc_le_abs (N : ℕ) (x : ℝ) : |trunc N x| ≤ |x| := by
  have h0 : (0 : ℝ) ≤ N := N.cast_nonneg
  refine abs_le.2 ⟨?_, max_le (by linarith [abs_nonneg x])
    ((min_le_left _ _).trans (le_abs_self x))⟩
  rcases le_total x N with h | h
  · exact le_max_of_le_right (by rw [min_eq_left h]; exact neg_abs_le x)
  · exact le_max_of_le_right (by rw [min_eq_right h]; linarith [abs_nonneg x])

private theorem tendsto_trunc (x : ℝ) : Tendsto (fun N => trunc N x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with N hN
  have h1 := abs_le.1 (Nat.ceil_le.1 hN)
  rw [trunc, min_eq_left h1.2, max_eq_right h1.1]

private theorem measurable_trunc (N : ℕ) : Measurable (trunc N) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- The function with the truncated derivative and the same value at `1/2`. -/
private noncomputable def approx (g : ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  g (1 / 2) + ∫ u in (1 / 2 : ℝ)..s, trunc N (deriv g u)

private theorem measurable_trunc_deriv (g : ℝ → ℝ) (N : ℕ) :
    Measurable fun u => trunc N (deriv g u) :=
  (measurable_trunc N).comp (measurable_deriv g)

private theorem locallyIntegrable_trunc (g : ℝ → ℝ) (N : ℕ) :
    LocallyIntegrable (fun u => trunc N (deriv g u)) :=
  (locallyIntegrable_const (N : ℝ)).mono (measurable_trunc_deriv g N).aestronglyMeasurable
    (.of_forall fun u => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg N.cast_nonneg]
      exact abs_trunc_le N _)

private theorem intervalIntegrable_trunc (g : ℝ → ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => trunc N (deriv g u)) volume a b :=
  intervalIntegrable_iff.2 (((locallyIntegrable_trunc g N).integrableOn_isCompact
    isCompact_uIcc).mono_set uIoc_subset_uIcc)

private theorem lipschitz_approx (g : ℝ → ℝ) (N : ℕ) : LipschitzWith N (approx g N) := by
  have hi := intervalIntegrable_trunc g N
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, approx, approx, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _), Real.dist_eq, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (C := (N : ℝ))
    fun u _ => abs_trunc_le N (deriv g u)

private theorem ae_deriv_approx (g : ℝ → ℝ) (N : ℕ) :
    ∀ᵐ s, deriv (approx g N) s = trunc N (deriv g s) := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (locallyIntegrable_trunc g N)] with s hs
  exact ((hs (1 / 2)).const_add (g (1 / 2))).deriv

section bounds

variable {g : ℝ → ℝ} (hg : FiniteEnergy g)
include hg

private theorem FiniteEnergy.ac' {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    AbsolutelyContinuousOnInterval g (1 / 2) s := by
  rcases le_total (1 / 2) s with h | h
  · exact hg.ac _ _ (by norm_num) h hs.2
  · exact (hg.ac _ _ hs.1 h (by norm_num)).symm

private theorem FiniteEnergy.eq_integral {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    g s = g (1 / 2) + ∫ u in (1 / 2 : ℝ)..s, deriv g u := by
  rw [(hg.ac' hs).integral_deriv_eq_sub]
  ring

private theorem tendsto_approx {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N => approx g N s) atTop (𝓝 (g s)) := by
  rw [hg.eq_integral hs]
  refine Tendsto.const_add _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => |deriv g u|)
    (.of_forall fun N => (measurable_trunc_deriv g N).aestronglyMeasurable)
    (.of_forall fun N => .of_forall fun u _ => abs_trunc_le_abs N _)
    (hg.ac' hs).intervalIntegrable_deriv.abs (.of_forall fun u _ => tendsto_trunc _)

private theorem exists_abs_approx_le :
    ∃ D, ∀ N, ∀ s ∈ Ioo (0 : ℝ) 1, |approx g N s| ≤ D / √s := by
  set E := ∫ s, deriv g s ^ 2 ∂radial with hE
  refine ⟨|g (1 / 2)| + (E + 1) / 2, fun N s hs => ?_⟩
  have hs0 : 0 < √s := sqrt_pos.2 hs.1
  have hs1 : √s ≤ 1 := sqrt_le_one.2 hs.2.le
  have hsub : Ι (1 / 2) s ⊆ Ioo 0 1 := fun u hu => by
    rw [mem_uIoc] at hu
    rcases hu with hu | hu
    · exact ⟨by linarith [hu.1], hu.2.trans_lt hs.2⟩
    · exact ⟨hs.1.trans hu.1, by linarith [hu.2]⟩
  -- the integral of the square
  have e1 : IntegrableOn (fun u => deriv g u ^ 2 * (3 * u ^ 2)) (Ioo 0 1) := by
    have := integrable_radial_iff.1 hg.energy
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
  have e2 : ∫ u in Ι (1 / 2) s, deriv g u ^ 2 * (3 * u ^ 2) ≤ E := by
    rw [hE, integral_radial, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set e1 (.of_forall fun u => by positivity)
      (.of_forall fun u hu => hsub hu)
  -- the integral of the weight
  have hne : ∀ u ∈ uIcc (1 / 2) s, u ≠ 0 := fun u hu => by
    have := (ordConnected_Ioo.uIcc_subset (by norm_num) hs hu : u ∈ Ioo (0 : ℝ) 1)
    exact this.1.ne'
  have w1 : IntervalIntegrable (fun u : ℝ => (3 * u ^ 2)⁻¹) volume (1 / 2) s := by
    have h1 : ContinuousOn (fun u : ℝ => 3 * u ^ 2) (uIcc (1 / 2) s) := by fun_prop
    refine (h1.inv₀ fun u hu => ?_).intervalIntegrable
    have := hne u hu
    positivity
  have w2 : ∫ u in Ι (1 / 2) s, (3 * u ^ 2)⁻¹ ≤ 1 / s := by
    have h1 : ∫ u in (1 / 2 : ℝ)..s, (3 * u ^ 2)⁻¹ = -(3 * s)⁻¹ - -(3 * (1 / 2))⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => -(3 * u)⁻¹)
        (fun u hu => ?_) w1
      have := hne u hu
      have h2 := (((hasDerivAt_id u).const_mul 3).inv (by simpa using this)).neg
      refine h2.congr_deriv ?_
      simp only [id]
      field_simp
    have h2 : 0 ≤ ∫ u in Ι (1 / 2) s, (3 * u ^ 2)⁻¹ :=
      setIntegral_nonneg measurableSet_uIoc fun u _ => by positivity
    rw [← abs_of_nonneg h2, ← intervalIntegral.abs_intervalIntegral_eq, h1]
    have h3 : 1 ≤ 1 / s := (one_le_div hs.1).2 hs.2.le
    have h4 : (3 * s)⁻¹ = 1 / s / 3 := by field_simp
    rw [h4, abs_le]
    constructor <;> linarith
  have w1' := intervalIntegrable_iff.1 w1
  -- the inequality of the means
  have h1 : |∫ u in (1 / 2 : ℝ)..s, trunc N (deriv g u)| ≤ (E + 1) / 2 / √s := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    calc ∫ u in Ι (1 / 2) s, ‖trunc N (deriv g u)‖
        ≤ ∫ u in Ι (1 / 2) s, (1 / (2 * √s) * (deriv g u ^ 2 * (3 * u ^ 2)) +
            √s / 2 * (3 * u ^ 2)⁻¹) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc fun u hu => ?_
          · exact (intervalIntegrable_iff.1 (intervalIntegrable_trunc g N _ _)).norm
          · exact ((e1.mono_set hsub).const_mul _).add (w1'.const_mul _)
          · have hu0 := (hsub hu).1
            refine (abs_trunc_le_abs N _).trans ?_
            rw [← sub_nonneg]
            have h2 : 1 / (2 * √s) * (deriv g u ^ 2 * (3 * u ^ 2)) + √s / 2 * (3 * u ^ 2)⁻¹ -
                |deriv g u| = (|deriv g u| * (3 * u ^ 2) - √s) ^ 2 / (6 * √s * u ^ 2) := by
              rw [← sq_abs (deriv g u)]
              field_simp
              ring
            rw [h2]
            positivity
      _ = 1 / (2 * √s) * (∫ u in Ι (1 / 2) s, deriv g u ^ 2 * (3 * u ^ 2)) +
            √s / 2 * ∫ u in Ι (1 / 2) s, (3 * u ^ 2)⁻¹ := by
          rw [integral_add ((e1.mono_set hsub).const_mul _) (w1'.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 1 / (2 * √s) * E + √s / 2 * (1 / s) := by gcongr
      _ = _ := by
          nth_rewrite 3 [← sq_sqrt hs.1.le]
          field_simp
  have h2 : |g (1 / 2)| ≤ |g (1 / 2)| / √s := le_div_self (abs_nonneg _) hs0 hs1
  rw [approx, add_div]
  exact (abs_add_le _ _).trans (add_le_add h2 h1)

end bounds

/-! ### Marginals -/

private theorem integrable_marginal_fst {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u : ℝ → ℝ}
    (hu : Integrable u radial) :
    Integrable (fun z : ℝ × ℝ => u z.1 * kernel z.1 z.2 r) (radial.prod radial) := by
  have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => u z.1 * kernel z.1 z.2 r)
      (radial.prod radial) :=
    hu.aestronglyMeasurable.comp_fst.mul (Measurable.aestronglyMeasurable (by fun_prop))
  rw [integrable_prod_iff h1]
  constructor
  · filter_upwards [ae_mem_radial] with s hs
    exact (integrable_kernel_snd hs hr).const_mul _
  · refine hu.norm.congr ?_
    filter_upwards [ae_mem_radial] with s hs
    simp_rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg _ _ _)]
    rw [integral_const_mul, integral_kernel_snd hs hr, mul_one]

private theorem integrable_marginal_snd {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u : ℝ → ℝ}
    (hu : Integrable u radial) :
    Integrable (fun z : ℝ × ℝ => u z.2 * kernel z.1 z.2 r) (radial.prod radial) := by
  refine (integrable_marginal_fst hr hu).swap.congr (.of_forall fun z => ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [kernel_swap_left]

/-! ### The limits -/

private theorem sq_le_of_abs_le {x D s : ℝ} (hs : 0 < s) (h : |x| ≤ D / √s) :
    x ^ 2 ≤ D ^ 2 / s := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
  rw [div_pow, sq_sqrt hs.le]

private theorem tendsto_means {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g₁ g₂ : ℝ → ℝ}
    (h₁ : FiniteEnergy g₁) (h₂ : FiniteEnergy g₂) :
    Tendsto (fun N => ∫ z, (approx g₁ N z.1 + approx g₂ N z.2) ^ 2 * kernel z.1 z.2 r
      ∂radial.prod radial) atTop
      (𝓝 (∫ z, (g₁ z.1 + g₂ z.2) ^ 2 * kernel z.1 z.2 r ∂radial.prod radial)) ∧
    Tendsto (fun N => ∫ z, (approx g₁ N z.1 + approx g₂ N z.2) * kernel z.1 z.2 r
      ∂radial.prod radial) atTop
      (𝓝 (∫ z, (g₁ z.1 + g₂ z.2) * kernel z.1 z.2 r ∂radial.prod radial)) ∧
    Integrable (fun z => (g₁ z.1 + g₂ z.2) ^ 2 * kernel z.1 z.2 r) (radial.prod radial) ∧
    Integrable (fun z => (g₁ z.1 + g₂ z.2) * kernel z.1 z.2 r) (radial.prod radial) := by
  obtain ⟨D₁, hD₁⟩ := exists_abs_approx_le h₁
  obtain ⟨D₂, hD₂⟩ := exists_abs_approx_le h₂
  have hc (N : ℕ) : Measurable fun z : ℝ × ℝ => approx g₁ N z.1 + approx g₂ N z.2 :=
    ((lipschitz_approx g₁ N).continuous.measurable.comp measurable_fst).add
      ((lipschitz_approx g₂ N).continuous.measurable.comp measurable_snd)
  have hk : Measurable fun z : ℝ × ℝ => kernel z.1 z.2 r := by fun_prop
  -- the function that dominates
  let B (z : ℝ × ℝ) : ℝ := kernel z.1 z.2 r + (D₁ ^ 2 * (2 / z.1) * kernel z.1 z.2 r +
    D₂ ^ 2 * (2 / z.2) * kernel z.1 z.2 r)
  have hB : Integrable B (radial.prod radial) :=
    (integrable_kernel_prod (Ioo_subset_Ioc_self hr)).add
      ((integrable_marginal_fst hr (integrable_inv_radial.const_mul (D₁ ^ 2))).add
        (integrable_marginal_snd hr (integrable_inv_radial.const_mul (D₂ ^ 2))))
  have hB' (z : ℝ × ℝ) :
      B z = (1 + (D₁ ^ 2 * (2 / z.1) + D₂ ^ 2 * (2 / z.2))) * kernel z.1 z.2 r := by
    simp only [B]
    ring
  have hsq (N : ℕ) (z : ℝ × ℝ) (hz : z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1) :
      (approx g₁ N z.1 + approx g₂ N z.2) ^ 2 ≤ D₁ ^ 2 * (2 / z.1) + D₂ ^ 2 * (2 / z.2) := by
    have e1 := sq_le_of_abs_le hz.1.1 (hD₁ N _ hz.1)
    have e2 := sq_le_of_abs_le hz.2.1 (hD₂ N _ hz.2)
    have e3 : D₁ ^ 2 * (2 / z.1) + D₂ ^ 2 * (2 / z.2) = 2 * (D₁ ^ 2 / z.1 + D₂ ^ 2 / z.2) := by ring
    rw [e3]
    exact add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add e1 e2) zero_le_two)
  -- the bounds and the pointwise limits
  have b1 (N : ℕ) : ∀ᵐ z ∂radial.prod radial,
      ‖(approx g₁ N z.1 + approx g₂ N z.2) ^ 2 * kernel z.1 z.2 r‖ ≤ B z := by
    filter_upwards [ae_mem_radial_prod] with z hz
    rw [hB', Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _ _),
      abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (kernel_nonneg _ _ _)
    linarith [hsq N z hz]
  have b2 (N : ℕ) : ∀ᵐ z ∂radial.prod radial,
      ‖(approx g₁ N z.1 + approx g₂ N z.2) * kernel z.1 z.2 r‖ ≤ B z := by
    filter_upwards [ae_mem_radial_prod] with z hz
    rw [hB', Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _ _)]
    refine mul_le_mul_of_nonneg_right ?_ (kernel_nonneg _ _ _)
    have h5 := hsq N z hz
    rw [← sq_abs] at h5
    linarith [sq_nonneg (|approx g₁ N z.1 + approx g₂ N z.2| - 1),
      sq_nonneg |approx g₁ N z.1 + approx g₂ N z.2|]
  have t1 : ∀ᵐ z ∂radial.prod radial, Tendsto
      (fun N => (approx g₁ N z.1 + approx g₂ N z.2) ^ 2 * kernel z.1 z.2 r) atTop
      (𝓝 ((g₁ z.1 + g₂ z.2) ^ 2 * kernel z.1 z.2 r)) := by
    filter_upwards [ae_mem_radial_prod] with z hz
    exact (((tendsto_approx h₁ hz.1).add (tendsto_approx h₂ hz.2)).pow 2).mul_const _
  have t2 : ∀ᵐ z ∂radial.prod radial, Tendsto
      (fun N => (approx g₁ N z.1 + approx g₂ N z.2) * kernel z.1 z.2 r) atTop
      (𝓝 ((g₁ z.1 + g₂ z.2) * kernel z.1 z.2 r)) := by
    filter_upwards [ae_mem_radial_prod] with z hz
    exact ((tendsto_approx h₁ hz.1).add (tendsto_approx h₂ hz.2)).mul_const _
  have m1 (N : ℕ) := (((hc N).pow_const 2).mul hk).aestronglyMeasurable (μ := radial.prod radial)
  have m2 (N : ℕ) := ((hc N).mul hk).aestronglyMeasurable (μ := radial.prod radial)
  refine ⟨tendsto_integral_of_dominated_convergence B m1 hB b1 t1,
    tendsto_integral_of_dominated_convergence B m2 hB b2 t2,
    hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop m1 t1) ?_,
    hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop m2 t2) ?_⟩
  · filter_upwards [ae_all_iff.2 b1, t1] with z h3 h4
    exact le_of_tendsto' h4.norm h3
  · filter_upwards [ae_all_iff.2 b2, t2] with z h3 h4
    exact le_of_tendsto' h4.norm h3

private theorem abs_energy_le {c x y X Y : ℝ} (hc : |c| ≤ 1) (hx : |x| ≤ |X|) (hy : |y| ≤ |Y|) :
    |x ^ 2 + y ^ 2 + 2 * c * x * y| ≤ 2 * (X ^ 2 + Y ^ 2) := by
  have a1 := sq_le_sq.2 hx
  have a2 := sq_le_sq.2 hy
  have a3 := abs_le.1 hc
  have b1 := mul_nonneg (by linarith [a3.1] : 0 ≤ 1 + c) (sq_nonneg (x + y))
  have b2 := mul_nonneg (by linarith [a3.2] : 0 ≤ 1 - c) (sq_nonneg (x - y))
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

private theorem tendsto_energy {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g₁ g₂ : ℝ → ℝ}
    (h₁ : FiniteEnergy g₁) (h₂ : FiniteEnergy g₂) :
    Tendsto (fun N => ∫ z, (deriv (approx g₁ N) z.1 ^ 2 + deriv (approx g₂ N) z.2 ^ 2 +
      2 * cBar z.1 z.2 r * deriv (approx g₁ N) z.1 * deriv (approx g₂ N) z.2) * kernel z.1 z.2 r
        ∂radial.prod radial) atTop
      (𝓝 (∫ z, (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2) * kernel z.1 z.2 r
          ∂radial.prod radial)) ∧
    Integrable (fun z => (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
      2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2) * kernel z.1 z.2 r)
        (radial.prod radial) := by
  let G (z : ℝ × ℝ) : ℝ := 2 * (deriv g₁ z.1 ^ 2 * kernel z.1 z.2 r +
    deriv g₂ z.2 ^ 2 * kernel z.1 z.2 r)
  have hG : Integrable G (radial.prod radial) :=
    ((integrable_marginal_fst hr h₁.energy).add (integrable_marginal_snd hr h₂.energy)).const_mul 2
  have hG' (z : ℝ × ℝ) : G z = 2 * (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2) * kernel z.1 z.2 r := by
    simp only [G]
    ring
  have hm (f₁ f₂ : ℝ → ℝ) (m₁ : Measurable f₁) (m₂ : Measurable f₂) :
      Measurable fun z : ℝ × ℝ => (f₁ z.1 ^ 2 + f₂ z.2 ^ 2 + 2 * cBar z.1 z.2 r * f₁ z.1 * f₂ z.2) *
        kernel z.1 z.2 r := by fun_prop
  have hae₁ : ∀ᵐ z ∂radial.prod radial, ∀ N, deriv (approx g₁ N) z.1 = trunc N (deriv g₁ z.1) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 fun N =>
      ae_radial_iff.2 ((ae_deriv_approx g₁ N).mono fun s hs _ => hs))
  have hae₂ : ∀ᵐ z ∂radial.prod radial, ∀ N, deriv (approx g₂ N) z.2 = trunc N (deriv g₂ z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun N =>
      ae_radial_iff.2 ((ae_deriv_approx g₂ N).mono fun s hs _ => hs))
  refine ⟨tendsto_integral_of_dominated_convergence G (fun N =>
    (hm _ _ (measurable_deriv _) (measurable_deriv _)).aestronglyMeasurable) hG (fun N => ?_) ?_,
    hG.mono' (hm _ _ (measurable_deriv _) (measurable_deriv _)).aestronglyMeasurable
      (.of_forall fun z => ?_)⟩
  · filter_upwards [hae₁, hae₂] with z h3 h4
    rw [h3 N, h4 N, hG', Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _ _)]
    by_cases h6 : kernel z.1 z.2 r = 0
    · rw [h6, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (abs_energy_le (abs_cBar_le h6) (abs_trunc_le_abs _ _)
      (abs_trunc_le_abs _ _)) (kernel_nonneg _ _ _)
  · filter_upwards [hae₁, hae₂] with z h3 h4
    simp only [h3, h4]
    have t1 := tendsto_trunc (deriv g₁ z.1)
    have t2 := tendsto_trunc (deriv g₂ z.2)
    exact (((t1.pow 2).add (t2.pow 2)).add ((t1.const_mul _).mul t2)).mul_const _
  · rw [hG', Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _ _)]
    by_cases h6 : kernel z.1 z.2 r = 0
    · rw [h6, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (abs_energy_le (abs_cBar_le h6) le_rfl le_rfl)
      (kernel_nonneg _ _ _)

/-! ### The theorem -/

/-- For functions of finite energy the three integrals of Theorem 5.6 (v) converge. (They are
integrals with the density `density r s t`; see `integral_density`.) -/
theorem integrable_of_finiteEnergy {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g₁ g₂ : ℝ → ℝ}
    (h₁ : FiniteEnergy g₁) (h₂ : FiniteEnergy g₂) :
    Integrable (fun z => (g₁ z.1 + g₂ z.2) ^ 2 * kernel z.1 z.2 r) (radial.prod radial) ∧
    Integrable (fun z => (g₁ z.1 + g₂ z.2) * kernel z.1 z.2 r) (radial.prod radial) ∧
    Integrable (fun z => (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
      2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2) * kernel z.1 z.2 r) (radial.prod radial) :=
  ⟨(tendsto_means hr h₁ h₂).2.2.1, (tendsto_means hr h₁ h₂).2.2.2, (tendsto_energy hr h₁ h₂).2⟩

/-- **Theorem 5.6 (v)** for all functions `g₁(s) + g₂(t)` of finite energy, for given `r`. -/
theorem variance_le_energy_of_finiteEnergy {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g₁ g₂ : ℝ → ℝ}
    (h₁ : FiniteEnergy g₁) (h₂ : FiniteEnergy g₂) :
    besselZero 3 ^ 2 * ((∫ z : ℝ × ℝ, (g₁ z.1 + g₂ z.2) ^ 2 * density r z.1 z.2) -
        (∫ z : ℝ × ℝ, (g₁ z.1 + g₂ z.2) * density r z.1 z.2) ^ 2) ≤
      ∫ z : ℝ × ℝ, (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2) * density r z.1 z.2 := by
  have key (f₁ f₂ : ℝ → ℝ) :
      (∫ z : ℝ × ℝ, (f₁ z.1 + f₂ z.2) ^ 2 * density r z.1 z.2 =
        ∫ z, (f₁ z.1 + f₂ z.2) ^ 2 * kernel z.1 z.2 r ∂radial.prod radial) ∧
      (∫ z : ℝ × ℝ, (f₁ z.1 + f₂ z.2) * density r z.1 z.2 =
        ∫ z, (f₁ z.1 + f₂ z.2) * kernel z.1 z.2 r ∂radial.prod radial) ∧
      ∫ z : ℝ × ℝ, (deriv f₁ z.1 ^ 2 + deriv f₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv f₁ z.1 * deriv f₂ z.2) * density r z.1 z.2 =
        ∫ z, (deriv f₁ z.1 ^ 2 + deriv f₂ z.2 ^ 2 +
          2 * cBar z.1 z.2 r * deriv f₁ z.1 * deriv f₂ z.2) * kernel z.1 z.2 r
            ∂radial.prod radial :=
    ⟨integral_density (fun z => (f₁ z.1 + f₂ z.2) ^ 2) r,
      integral_density (fun z => f₁ z.1 + f₂ z.2) r,
      integral_density (fun z => deriv f₁ z.1 ^ 2 + deriv f₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv f₁ z.1 * deriv f₂ z.2) r⟩
  rw [(key g₁ g₂).1, (key g₁ g₂).2.1, (key g₁ g₂).2.2]
  obtain ⟨l1, l2, -⟩ := tendsto_means hr h₁ h₂
  refine le_of_tendsto_of_tendsto' ((l1.sub (l2.pow 2)).const_mul _) (tendsto_energy hr h₁ h₂).1
    fun N => ?_
  have hN := variance_le_energy hr ⟨_, lipschitz_approx g₁ N⟩ ⟨_, lipschitz_approx g₂ N⟩
  rwa [(key _ _).1, (key _ _).2.1, (key _ _).2.2] at hN

end ThreePoints
