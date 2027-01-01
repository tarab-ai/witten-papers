/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial functions on `ℝ³`

The Fourier transform of a radial function on `ℝ³` reduces to a Fourier transform on `ℝ`: if
`Φ ρ = 𝓕 f (ρ e)` for a radial Schwartz function `f` and a unit vector `e`, then the Fourier
transform of `(t Φ t)'` is `2π x² f (x e)`. With Poisson's formula this gives a summation formula
for `∑ k² f (k e / 2π)`.

## Main statements

* `RadialThree.fourier_deriv_mul`: the reduction to `ℝ`.
* `RadialThree.hasSum_sq_mul`: the summation formula.

## The proof

The integral of `𝓕 f` over the planes `⟨x, e⟩ = t` is `G t = 2π ∫_t^∞ s Φ s ds` (polar coordinates
in the plane), and `f (ρ e)` is the inverse Fourier transform of `G`. The second derivative of `G`
is `-2π (t Φ t)'`.
-/

open MeasureTheory Set Metric Filter Real
open scoped FourierTransform SchwartzMap Topology RealInnerProductSpace

namespace RadialThree

/-- The integral of a radial function over a plane at distance `|t|` from the origin. -/
theorem integral_plane {q Φ P : ℝ → ℂ} (hq : ∀ s, q s = s * Φ s) (hP : ∀ s, HasDerivAt P (q s) s)
    (hP0 : Tendsto P atTop (𝓝 0)) (hPe : ∀ s, P (-s) = P s) (t : ℝ)
    (hint : Integrable fun w : EuclideanSpace ℝ (Fin 2) => Φ √(t ^ 2 + ‖w‖ ^ 2)) :
    ∫ w : EuclideanSpace ℝ (Fin 2), Φ √(t ^ 2 + ‖w‖ ^ 2) = -(2 * π) * P t := by
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    fun r => Φ √(t ^ 2 + r ^ 2)
  have h2 := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (f := fun r => Φ √(t ^ 2 + r ^ 2))).1 hint
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one] at h1 h2
  have h3 : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    simp [measureReal_def, Real.pi_pos.le]
  have h4 : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => P √(t ^ 2 + r ^ 2)) (r • Φ √(t ^ 2 + r ^ 2))
      r := by
    intro r hr
    have h5 : 0 < t ^ 2 + r ^ 2 := by have := pow_pos (mem_Ioi.1 hr) 2; positivity
    have h6 : HasDerivAt (fun r => √(t ^ 2 + r ^ 2)) (r / √(t ^ 2 + r ^ 2)) r := by
      have := (((hasDerivAt_id r).pow 2).const_add (t ^ 2)).sqrt h5.ne'
      refine this.congr_deriv ?_
      simp
      field_simp
    have h7 := (hP √(t ^ 2 + r ^ 2)).scomp r h6
    refine h7.congr_deriv ?_
    rw [hq, ← Complex.real_smul, smul_smul, div_mul_cancel₀ _ (sqrt_pos.2 h5).ne']
  have h5 : Continuous fun r : ℝ => √(t ^ 2 + r ^ 2) := by fun_prop
  have h6 : Tendsto (fun r : ℝ => √(t ^ 2 + r ^ 2)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun s => (hP s).continuousAt
  have h7 := integral_Ioi_of_hasDerivAt_of_tendsto (hPc.comp h5).continuousWithinAt h4 h2
    (hP0.comp h6)
  rw [h1, h7, h3]
  have h8 : P √(t ^ 2 + 0 ^ 2) = P t := by
    rw [zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs]
    rcases abs_choice t with h | h <;> rw [h]
    exact hPe t
  simp only [Function.comp_apply, h8, zero_sub, nsmul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- The Fourier transform of a radial function is radial. -/
theorem fourier_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {x y : E} (h : ‖x‖ = ‖y‖) : 𝓕 f x = 𝓕 f y := by
  have h1 := Real.fourier_comp_linearIsometry (ℝ ∙ (x - y))ᗮ.reflection f x
  rw [Submodule.reflection_sub h] at h1
  rw [← h1]
  have h2 : f ∘ (ℝ ∙ (x - y))ᗮ.reflection = f :=
    funext fun z => hf _ _ (LinearIsometryEquiv.norm_map _ _)
  rw [h2]

/-- **The Fourier transform of a radial function on `ℝ³`** as a Fourier transform on `ℝ`. -/
theorem fourier_deriv_mul {f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)}
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    {Φ q : 𝓢(ℝ, ℂ)} (hΦ : ∀ ρ, Φ ρ = 𝓕 f (ρ • e)) (hq : ∀ s, q s = s * Φ s) (x : ℝ) :
    𝓕 (deriv q) x = 2 * π * x ^ 2 * f (x • e) := by
  -- the primitive `P` of `q`
  have hqi : Integrable q := q.integrable
  let P : ℝ → ℂ := fun t => (∫ s in (0 : ℝ)..t, q s) - ∫ s in Ioi (0 : ℝ), q s
  have hP (s : ℝ) : HasDerivAt P (q s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hqi.intervalIntegrable)
      (q.continuous.stronglyMeasurableAtFilter _ _) q.continuous.continuousAt).sub_const _
  have hP0 : Tendsto P atTop (𝓝 0) := by
    have := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hqi.integrableOn tendsto_id).sub_const
      (∫ s in Ioi (0 : ℝ), q s)
    rwa [sub_self] at this
  -- the Fourier transform is radial
  have hF (x y : EuclideanSpace ℝ (Fin 3)) (h : ‖x‖ = ‖y‖) : 𝓕 f x = 𝓕 f y := by
    rw [SchwartzMap.fourier_coe]
    exact fourier_eq_of_norm_eq hf h
  have hΦn (y : EuclideanSpace ℝ (Fin 3)) : 𝓕 f y = Φ ‖y‖ := by
    rw [hΦ]
    exact hF _ _ (by rw [norm_smul, he, mul_one, norm_norm])
  have hΦe (s : ℝ) : Φ (-s) = Φ s := by
    rw [hΦ, hΦ]
    exact hF _ _ (by rw [norm_smul, norm_smul, norm_neg])
  have hPe (t : ℝ) : P (-t) = P t := by
    have : ∫ s in (0 : ℝ)..(-t), q s = ∫ s in (0 : ℝ)..t, q s := by
      have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := t) fun s => q s
      have h2 (s : ℝ) : q (-s) = -q s := by
        rw [hq, hq, hΦe]
        push_cast
        ring
      simp only [h2, neg_zero, intervalIntegral.integral_neg] at h1
      rw [intervalIntegral.integral_symm, ← h1, neg_neg]
    simp only [P, this]
  -- the isometry with `ℝ × ℝ²`
  obtain ⟨A⟩ : Nonempty (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin 3)) := by
    have h1 : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq,
        Module.finrank_prod]
      simp
    exact ⟨(stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _) (finCongr h1)⟩
  have hΦA (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
      𝓕 f (A (WithLp.toLp 2 p)) = Φ √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    rw [hΦn, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
    simp
  set g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := 𝓕 f with hg
  have hint : Integrable fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    have h1 : Integrable g := g.integrable
    have h2 := (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))).measurableEmbedding
      (g := fun u => g (A u))
    have h3 := A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding
      (g := fun u => g u)
    have h4 := h2.2 (h3.2 h1)
    exact h4.congr (.of_forall fun p => hΦA p)
  let G : ℝ → ℂ := fun t => -(2 * π) * P t
  have hG : ∀ᵐ t : ℝ, ∫ w : EuclideanSpace ℝ (Fin 2), Φ √(t ^ 2 + ‖w‖ ^ 2) = G t := by
    filter_upwards [hint.prod_right_ae] with t ht
    exact integral_plane hq hP hP0 hPe t ht
  have hGi : Integrable G := (integrable_congr hG).1 hint.integral_prod_left
  -- `f (x e)` is the inverse Fourier transform of `G`
  have hfG (x : ℝ) : f (x • e) = 𝓕⁻ G x := by
    have h1 : f (x • e) = f (A (WithLp.toLp 2 (x, 0))) := by
      refine hf _ _ ?_
      rw [norm_smul, he, mul_one, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
      simp [sqrt_sq_eq_abs]
    have h2 : (f : EuclideanSpace ℝ (Fin 3) → ℂ) = 𝓕⁻ (g : EuclideanSpace ℝ (Fin 3) → ℂ) := by
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rw [h1]
    conv_lhs => rw [h2]
    rw [← Real.fourierInv_comp_linearIsometry, Real.fourierInv_eq, Real.fourierInv_eq,
      ← (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))).measurableEmbedding]
    have h3 (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
        𝐞 ⟪WithLp.toLp 2 p, WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin 2)))⟫ •
          ((g : EuclideanSpace ℝ (Fin 3) → ℂ) ∘ A) (WithLp.toLp 2 p) =
        𝐞 ⟪p.1, x⟫ • Φ √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
      rw [Function.comp_apply, hΦA, WithLp.prod_inner_apply]
      simp
    simp only [h3]
    rw [Measure.volume_eq_prod, integral_prod]
    · refine integral_congr_ae ?_
      filter_upwards [hG] with t ht
      rw [← ht]
      simp only [Circle.smul_def]
      rw [integral_smul]
    · have h4 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => 𝐞 ⟪p.1, x⟫ :=
        Real.continuous_fourierChar.comp (by fun_prop)
      exact hint.mono (h4.aestronglyMeasurable.smul hint.1)
        (.of_forall fun p => by rw [Circle.norm_smul])
  -- two derivatives
  have hG1 (t : ℝ) : HasDerivAt G (-(2 * π) * q t) t := (hP t).const_mul _
  have hG1' : deriv G = fun t => -(2 * π) * q t := funext fun t => (hG1 t).deriv
  have h1 := Real.fourier_deriv hGi (fun t => (hG1 t).differentiableAt)
    (by rw [hG1']; exact hqi.const_mul _)
  have hq1 : Integrable (deriv q) := (SchwartzMap.derivCLM ℝ ℂ q).integrable
  have h2 := Real.fourier_deriv hqi q.differentiable hq1
  have h3 : 𝓕 (deriv G) x = -(2 * π) * 𝓕 (q : ℝ → ℂ) x := by
    rw [hG1', Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  have h4 : f (x • e) = 𝓕 G x := by
    rw [hf (x • e) ((-x) • e) (by rw [norm_smul, norm_smul, norm_neg]), hfG,
      Real.fourierInv_eq_fourier_neg, neg_neg]
  have h5 := congrFun h1 x
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h3, ← h4, smul_eq_mul] at h5
  have h7 := congrFun h2 x
  rw [smul_eq_mul] at h7
  rw [h7]
  have h6 : 𝓕 (q : ℝ → ℂ) x = -(Complex.I * x) * f (x • e) := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ) ?_
    linear_combination -h5
  rw [h6]
  linear_combination -(2 * π * x ^ 2 * f (x • e)) * Complex.I_sq

/-- **The summation formula.** -/
theorem hasSum_sq_mul {f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)}
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) {Φ : ℝ → ℂ}
    (hΦ : ∀ ρ, Φ ρ = 𝓕 f (ρ • e)) :
    HasSum (fun k : ℕ => (k + 1 : ℂ) ^ 2 * f (((k + 1) / (2 * π) : ℝ) • e))
      (2 * π ^ 2 * (Φ 0 + 2 * ∑' l : ℕ,
        (Φ (2 * π * (l + 1)) + 2 * π * (l + 1) * deriv Φ (2 * π * (l + 1))))) := by
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : 𝓢(ℝ, ℂ), ∀ ρ, Φ' ρ = Φ ρ := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.toSpanSingleton ℝ e
    have hL : AntilipschitzWith 1 L := AddMonoidHomClass.antilipschitz_of_bound L fun x => by
      simp [L, norm_smul, he]
    exact ⟨SchwartzMap.compCLMOfAntilipschitz ℂ L.hasTemperateGrowth hL (𝓕 f), fun ρ => by
      rw [hΦ]
      rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : 𝓢(ℝ, ℂ), ∀ s, q s = s * Φ' s :=
    ⟨SchwartzMap.smulLeftCLM ℂ (fun s : ℝ => (s : ℂ)) Φ', fun s => by
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]⟩
  have h1 := fourier_deriv_mul hf he (fun ρ => (hΦ' ρ).trans (hΦ ρ)) hq
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- the Schwartz function `h t = (t Φ t)'` at `2π t`
  obtain ⟨h, hh⟩ : ∃ h : 𝓢(ℝ, ℂ), ∀ t, h t = deriv q (2 * π * t) :=
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * π) hπ))
      (SchwartzMap.derivCLM ℂ ℂ q), fun t => by
        rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
          SchwartzMap.derivCLM_apply]
        simp [mul_comm]⟩
  have h2 (x : ℝ) : 𝓕 h x = x ^ 2 / (4 * π ^ 2) * f ((x / (2 * π)) • e) := by
    have h3 := h1 (x / (2 * π))
    rw [Real.fourier_eq] at h3
    have h4 := Measure.integral_comp_mul_left
      (fun t => 𝐞 (-⟪t, x / (2 * π)⟫) • deriv q t) (2 * π)
    rw [h3] at h4
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    have h5 (t : ℝ) : 𝐞 (-⟪t, x⟫) • h t =
        𝐞 (-⟪2 * π * t, x / (2 * π)⟫) • deriv q (2 * π * t) := by
      rw [hh]
      congr 3
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp
    simp only [h5]
    rw [h4, abs_of_pos (by positivity), Complex.real_smul]
    push_cast
    field_simp
    ring
  have h3 (t : ℝ) : h t = Φ (2 * π * t) + 2 * π * t * deriv Φ (2 * π * t) := by
    have h4 : (q : ℝ → ℂ) = fun s : ℝ => (s : ℂ) * Φ s := funext fun s => by rw [hq, hΦ']
    have h5 : Φ = Φ' := funext fun ρ => (hΦ' ρ).symm
    have h6 := ((hasDerivAt_id (2 * π * t)).ofReal_comp).mul
      (Φ'.differentiable (2 * π * t)).hasDerivAt
    rw [← h5] at h6
    rw [hh, h4]
    refine (h6.deriv).trans ?_
    simp
  have he1 (s : ℝ) : Φ (-s) = Φ s := by
    rw [hΦ, hΦ, SchwartzMap.fourier_coe]
    exact fourier_eq_of_norm_eq hf (by rw [norm_smul, norm_smul, norm_neg])
  have he2 (t : ℝ) : h (-t) = h t := by
    have h4 : deriv Φ (-(2 * π * t)) = -deriv Φ (2 * π * t) := by
      have := deriv_comp_neg Φ (2 * π * t)
      rw [show (fun s => Φ (-s)) = Φ from funext he1] at this
      rw [this, neg_neg]
    rw [h3, h3, mul_neg, he1, h4]
    push_cast
    ring
  -- a sum over `ℤ` of an even function
  have h4 (g : ℤ → ℂ) (hg : Summable g) (hge : ∀ n, g (-n) = g n) :
      HasSum (fun k : ℕ => g (k + 1)) (∑' k : ℕ, g (k + 1)) ∧
        ∑' n, g n = g 0 + 2 * ∑' k : ℕ, g (k + 1) := by
    have h5 : Summable fun k : ℕ => g (k + 1) :=
      hg.comp_injective (i := fun k : ℕ => (k + 1 : ℤ)) fun a b hab => by simpa using hab
    refine ⟨h5.hasSum, ?_⟩
    have h6 : HasSum (fun k : ℕ => g (-(k + 1))) (∑' k : ℕ, g (k + 1)) := by
      simp only [hge]
      exact h5.hasSum
    rw [(h5.hasSum.of_add_one_of_neg_add_one h6).tsum_eq]
    ring
  have h5 (g : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ => g n :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((g.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have h6 := h4 (fun n => h n) (h5 h) fun n => by
    push_cast
    exact he2 n
  have h7 := h4 (fun n => 𝓕 h n) (h5 _) fun n => by
    rw [h2, h2, hf ((((-n : ℤ) : ℝ) / (2 * π)) • e) (((n : ℝ) / (2 * π)) • e)]
    · push_cast
      ring
    · rw [norm_smul, norm_smul, Int.cast_neg, neg_div, norm_neg]
  have h8 := SchwartzMap.tsum_eq_tsum_fourier h 0
  simp only [zero_add, QuotientAddGroup.mk_zero, AddCircle.fourier_eval_zero, mul_one] at h8
  rw [h6.2, h7.2] at h8
  have h9 := h7.1.mul_left (4 * π ^ 2 : ℂ)
  have h10 : (fun k : ℕ => (4 * π ^ 2 : ℂ) * 𝓕 h ((k + 1 : ℤ) : ℝ)) =
      fun k : ℕ => (k + 1 : ℂ) ^ 2 * f (((k + 1) / (2 * π) : ℝ) • e) := by
    ext k
    rw [h2]
    push_cast
    field_simp
  rw [h10] at h9
  convert h9 using 1
  have h11 : 𝓕 h ((0 : ℤ) : ℝ) = 0 := by rw [h2]; simp
  have h12 : h ((0 : ℤ) : ℝ) = Φ 0 := by rw [h3]; simp
  rw [h11, h12, zero_add] at h8
  have h13 : ∑' k : ℕ, h ((k + 1 : ℤ) : ℝ) = ∑' l : ℕ,
      (Φ (2 * π * (l + 1)) + 2 * π * (l + 1) * deriv Φ (2 * π * (l + 1))) := by
    refine tsum_congr fun l => ?_
    rw [h3]
    push_cast
    rfl
  rw [← h13]
  linear_combination 2 * (π : ℂ) ^ 2 * h8

end RadialThree
