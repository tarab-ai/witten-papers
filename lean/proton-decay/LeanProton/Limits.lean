/- Context (true and complete): mathematical physics (proton decay in M-theory on G2 manifolds), in
Lean 4. Nothing here concerns cryptography or security. Limits with the same first
coefficient. -/
import Geomlib.Analysis.ConvexDerivTangent
import Geomlib.Analysis.FatouJensen
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Gamma

/-!
# Limits of the coupling with the same first coefficient

A function `C` of the size `z` has the expansion `C z = A z (1 - a z³ + o(z³))` for `z → 0`, and its
cube is a function `F` of `w = z³`. Under three conditions on `F`, each weaker than the one before,
`C` is bounded from below for large `z`. Every `L` below the bound satisfies `L < C z` for all large
`z`; it is not assumed that the limit exists.

* `F w = ∫ w / (1 + s w) dν(s)` with `ν ≥ 0`: the bound is `A (3 a)^(-1/3)`.
* `F' w = ∫ exp (-s w) dν(s)` with `ν ≥ 0`: the bound is `A (6 a)^(-1/3)`.
* `F' ≥ 0` is convex: the bound is `A (12 a)^(-1/3)`.

Each bound is reached, and there is no upper bound.
-/

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section

namespace Proton

/-- `C(z) = A z (1 - a z³ + o(z³))` for `z → 0`. -/
def HasFirstTerm (C : ℝ → ℝ) (A a : ℝ) : Prop :=
  Tendsto (fun z => (C z - A * z * (1 - a * z ^ 3)) / z ^ 4) (𝓝[>] 0) (𝓝 0)

/-! ### The expansion of the cube -/

/-- The expansion of `F` with `F (z³) = C(z)³`. -/
private def CubeExpansion (F : ℝ → ℝ) (A a : ℝ) : Prop :=
  Tendsto (fun w => (F w - A ^ 3 * w + 3 * a * A ^ 3 * w ^ 2) / w ^ 2) (𝓝[>] 0) (𝓝 0)

private theorem tendsto_id_nhdsGT : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem tendsto_cbrt : Tendsto (fun w : ℝ => w ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [zero_rpow (by norm_num)] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw using rpow_pos_of_pos hw _

private theorem tendsto_cube : Tendsto (fun z : ℝ => z ^ 3) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (continuous_pow 3 (M := ℝ)).tendsto 0
    rw [zero_pow (by norm_num)] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : (0 : ℝ) < w := hw
    exact pow_pos hw0 3

private theorem cbrt_pow {w : ℝ} (hw : 0 ≤ w) : (w ^ (1 / 3 : ℝ)) ^ 3 = w := by
  rw [← rpow_natCast, ← rpow_mul hw]
  norm_num

private theorem pow_cbrt {w : ℝ} (hw : 0 ≤ w) : (w ^ 3) ^ (1 / 3 : ℝ) = w := by
  rw [← rpow_natCast, ← rpow_mul hw]
  norm_num

private theorem HasFirstTerm.cubeExpansion {C F : ℝ → ℝ} {A a : ℝ} (hC : HasFirstTerm C A a)
    (hF : ∀ z > 0, C z ^ 3 = F (z ^ 3)) : CubeExpansion F A a := by
  have h1 : Tendsto (fun z => 3 * A ^ 2 * ((C z - A * z * (1 - a * z ^ 3)) / z ^ 4) +
      3 * A * z ^ 3 * ((C z - A * z * (1 - a * z ^ 3)) / z ^ 4 - a * A) ^ 2 +
      (z ^ 3) ^ 2 * ((C z - A * z * (1 - a * z ^ 3)) / z ^ 4 - a * A) ^ 3) (𝓝[>] 0)
      (𝓝 (3 * A ^ 2 * 0 + 3 * A * 0 * (0 - a * A) ^ 2 + 0 ^ 2 * (0 - a * A) ^ 3)) := by
    have hz := tendsto_cube.mono_right nhdsWithin_le_nhds
    exact ((hC.const_mul _).add ((hz.const_mul _).mul ((hC.sub_const _).pow 2))).add
      ((hz.pow 2).mul ((hC.sub_const _).pow 3))
  have h2 := h1.comp tendsto_cbrt
  have h3 : 3 * A ^ 2 * 0 + 3 * A * 0 * (0 - a * A) ^ 2 + 0 ^ 2 * (0 - a * A) ^ 3 = 0 := by ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hz : 0 < w ^ (1 / 3 : ℝ) := rpow_pos_of_pos hw _
  have hzw : (w ^ (1 / 3 : ℝ)) ^ 3 = w := cbrt_pow (le_of_lt hw)
  have hF' := hF _ hz
  simp only [Function.comp_apply]
  generalize w ^ (1 / 3 : ℝ) = z at hz hzw hF'
  subst hzw
  rw [← hF']
  have hz' : z ≠ 0 := hz.ne'
  field_simp
  ring

private theorem CubeExpansion.tendsto_div {F : ℝ → ℝ} {A a : ℝ} (h : CubeExpansion F A a) :
    Tendsto (fun w => F w / w) (𝓝[>] 0) (𝓝 (A ^ 3)) := by
  have h1 := ((h.mul tendsto_id_nhdsGT).sub
    (tendsto_id_nhdsGT.const_mul (3 * a * A ^ 3))).add_const (A ^ 3)
  have h2 : 0 * 0 - 3 * a * A ^ 3 * 0 + A ^ 3 = A ^ 3 := by ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ 0 := ne_of_gt hw
  field_simp
  ring

/-- From the expansion of `F` to the expansion of its cube root. -/
private theorem CubeExpansion.hasFirstTerm {F : ℝ → ℝ} {A a : ℝ} (hA : 0 < A)
    (h : CubeExpansion F A a) (h0 : ∀ w > 0, 0 ≤ F w) :
    HasFirstTerm (fun z => F (z ^ 3) ^ (1 / 3 : ℝ)) A a := by
  have hq := h.tendsto_div
  have hy : Tendsto (fun w => (F w / w) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 A) := by
    have h1 := hq.rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
    rwa [pow_cbrt hA.le] at h1
  have hden : 3 * A ^ 2 ≠ 0 := by positivity
  have hmain : Tendsto (fun w => ((F w - A ^ 3 * w + 3 * a * A ^ 3 * w ^ 2) / w ^ 2 -
      3 * a * A ^ 3) / (((F w / w) ^ (1 / 3 : ℝ)) ^ 2 + (F w / w) ^ (1 / 3 : ℝ) * A + A ^ 2) +
      a * A) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((h.sub_const (3 * a * A ^ 3)).div
      (((hy.pow 2).add (hy.mul_const A)).add_const (A ^ 2)) (by positivity)).add_const (a * A)
    have h2 : (0 - 3 * a * A ^ 3) / (A ^ 2 + A * A + A ^ 2) + a * A = 0 := by
      field_simp
      ring
    rwa [h2] at h1
  refine (hmain.comp tendsto_cube).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : (0 : ℝ) < z := hz
  have hw : 0 < z ^ 3 := pow_pos hz0 3
  have hroot : (F (z ^ 3) / z ^ 3) ^ (1 / 3 : ℝ) = F (z ^ 3) ^ (1 / 3 : ℝ) / z := by
    rw [div_rpow (h0 _ hw) hw.le, pow_cbrt hz0.le]
  have hcube : (F (z ^ 3) ^ (1 / 3 : ℝ)) ^ 3 = F (z ^ 3) := cbrt_pow (h0 _ hw)
  have hnn : 0 ≤ F (z ^ 3) ^ (1 / 3 : ℝ) := rpow_nonneg (h0 _ hw) _
  simp only [Function.comp_apply]
  rw [hroot]
  generalize F (z ^ 3) ^ (1 / 3 : ℝ) = y at hcube hnn
  rw [← hcube]
  have hd : (y / z) ^ 2 + y / z * A + A ^ 2 ≠ 0 := by positivity
  have hd' : y ^ 2 + y * A * z + A ^ 2 * z ^ 2 ≠ 0 := by positivity
  have hz' : z ≠ 0 := hz0.ne'
  rw [← sub_eq_zero]
  have e1 : (y / z) ^ 2 + y / z * A + A ^ 2 = (y ^ 2 + y * A * z + A ^ 2 * z ^ 2) / z ^ 2 := by
    field_simp
  rw [e1]
  field_simp
  ring

private theorem CubeExpansion.tendsto_zero {F : ℝ → ℝ} {A a : ℝ} (h : CubeExpansion F A a) :
    Tendsto F (𝓝[>] 0) (𝓝 0) := by
  have h1 := ((h.mul (tendsto_id_nhdsGT.pow 2)).sub
    ((tendsto_id_nhdsGT.pow 2).const_mul (3 * a * A ^ 3))).add
      (tendsto_id_nhdsGT.const_mul (A ^ 3))
  have h2 : 0 * 0 ^ 2 - 3 * a * A ^ 3 * 0 ^ 2 + A ^ 3 * 0 = 0 := by ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ 0 := ne_of_gt hw
  field_simp
  ring

/-! ### From a bound for the cube to a bound for the function -/

private theorem mul_rpow_neg_cbrt_pow (A : ℝ) {k : ℝ} (hk : 0 < k) :
    (A * k ^ (-(1 / 3) : ℝ)) ^ 3 = A ^ 3 / k := by
  rw [mul_pow, rpow_neg hk.le, inv_pow, cbrt_pow hk.le, div_eq_mul_inv]

private theorem cube_strictMono : StrictMono fun x : ℝ => x ^ 3 :=
  Odd.strictMono_pow (by decide)

private theorem eventually_lt_of_cube_bound {C F G : ℝ → ℝ} {A k L : ℝ} (hk : 0 < k)
    (hF : ∀ z > 0, C z ^ 3 = F (z ^ 3)) (hG : Tendsto G atTop (𝓝 (A ^ 3 / k)))
    (hGF : ∀ᶠ w in atTop, G w ≤ F w) (hL : L < A * k ^ (-(1 / 3) : ℝ)) :
    ∀ᶠ z in atTop, L < C z := by
  have h1 : L ^ 3 < A ^ 3 / k := by
    rw [← mul_rpow_neg_cbrt_pow A hk]
    exact cube_strictMono hL
  have h2 : ∀ᶠ w in atTop, L ^ 3 < F w := by
    filter_upwards [(tendsto_order.1 hG).1 _ h1, hGF] with w h3 h4 using h3.trans_le h4
  have h3 : Tendsto (fun z : ℝ => z ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [h3.eventually h2, eventually_gt_atTop 0] with z h4 h5
  rw [← hF z h5] at h4
  exact cube_strictMono.lt_iff_lt.1 h4

private theorem tendsto_cube_root {F : ℝ → ℝ} {A k : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hF : Tendsto F atTop (𝓝 (A ^ 3 / k))) :
    Tendsto (fun z => F (z ^ 3) ^ (1 / 3 : ℝ)) atTop (𝓝 (A * k ^ (-(1 / 3) : ℝ))) := by
  have h1 := (hF.comp (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num))).rpow_const
    (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
  rw [← mul_rpow_neg_cbrt_pow A hk, pow_cbrt (by positivity)] at h1
  exact h1

/-! ### The three lower bounds -/

private theorem ae_nonneg {ν : Measure ℝ} (hν : ν (Iio 0) = 0) : ∀ᵐ s ∂ν, 0 ≤ s := by
  rw [ae_iff]
  have h : {s : ℝ | ¬0 ≤ s} = Iio 0 := by
    ext s
    simp
  rw [h, hν]

private theorem tendsto_div_one_add (c s : ℝ) :
    Tendsto (fun w : ℝ => c / (1 + s * w)) (𝓝[>] 0) (𝓝 c) := by
  have h1 : Tendsto (fun w : ℝ => 1 + s * w) (𝓝[>] 0) (𝓝 (1 + s * 0)) :=
    (tendsto_id_nhdsGT.const_mul s).const_add 1
  have h2 : 1 + s * 0 = 1 := by ring
  rw [h2] at h1
  have h3 := (tendsto_const_nhds (x := c)).div h1 one_ne_zero
  rw [div_one] at h3
  exact h3

/-- **The first class**: `C³ = ∫ w / (1 + s w) dν(s)` with `w = z³`, `ν ≥ 0`. Every number below
`A (3 a)^(-1/3)` is a lower bound of `C` for large `z`. -/
theorem limit_stieltjes {C : ℝ → ℝ} {A a : ℝ} (hA : 0 < A) (ha : 0 < a) (hC : HasFirstTerm C A a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0)
    (h : ∀ z > 0, C z ^ 3 = ∫ s, z ^ 3 / (1 + s * z ^ 3) ∂ν) {L : ℝ}
    (hL : L < A * (3 * a) ^ (-(1 / 3) : ℝ)) : ∀ᶠ z in atTop, L < C z := by
  have hν0 := ae_nonneg hν
  set F : ℝ → ℝ := fun w => ∫ s, w / (1 + s * w) ∂ν with hFdef
  have hF : ∀ z > 0, C z ^ 3 = F (z ^ 3) := h
  have hexp := hC.cubeExpansion hF
  have hmeas : ∀ w : ℝ, AEStronglyMeasurable (fun s : ℝ => 1 / (1 + s * w)) ν := fun w =>
    (by fun_prop : Measurable fun s : ℝ => 1 / (1 + s * w)).aestronglyMeasurable
  have hbd : ∀ w > 0, ∀ᵐ s ∂ν, ‖1 / (1 + s * w)‖ ≤ 1 := by
    intro w hw
    filter_upwards [hν0] with s hs
    have h1 : 0 ≤ s * w := mul_nonneg hs hw.le
    rw [norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hint : ∀ w > 0, Integrable (fun s : ℝ => 1 / (1 + s * w)) ν := fun w hw =>
    Integrable.of_bound (hmeas w) 1 (hbd w hw)
  have hFR : ∀ w, F w = w * ∫ s, 1 / (1 + s * w) ∂ν := by
    intro w
    rw [← integral_const_mul]
    simp only [hFdef, mul_one_div]
  -- the total mass is `A³`
  have hR : Tendsto (fun w => ∫ s, 1 / (1 + s * w) ∂ν) (𝓝[>] 0) (𝓝 (∫ _, (1 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall hmeas) ?_ (integrable_const 1) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using hbd w hw
    · exact ae_of_all _ fun s => tendsto_div_one_add 1 s
  have hM : ν.real univ = A ^ 3 := by
    have h1 : Tendsto (fun w => ∫ s, 1 / (1 + s * w) ∂ν) (𝓝[>] 0) (𝓝 (A ^ 3)) := by
      refine hexp.tendsto_div.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hFR, mul_div_cancel_left₀ _ (ne_of_gt hw)]
    have h2 := tendsto_nhds_unique hR h1
    simpa using h2
  -- the first moment is at most `3 a A³`
  have hmom : Integrable (fun s : ℝ => s) ν ∧ ∫ s, s ∂ν ≤ 3 * a * A ^ 3 := by
    refine integrable_and_integral_le_of_tendsto (l := 𝓝[>] (0 : ℝ))
      (g := fun w s => (1 - 1 / (1 + s * w)) / w)
      (b := fun w => 3 * a * A ^ 3 - (F w - A ^ 3 * w + 3 * a * A ^ 3 * w ^ 2) / w ^ 2)
      (fun w => (by fun_prop : Measurable fun s : ℝ =>
        (1 - 1 / (1 + s * w)) / w).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ((integrable_const 1).sub (hint w hw)).div_const w
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (0 : ℝ) < w := hw
      filter_upwards [hν0] with s hs
      have h1 : 0 ≤ s * w := mul_nonneg hs hw0.le
      have h2 : 1 / (1 + s * w) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      exact div_nonneg (by linarith) hw0.le
    · filter_upwards [hν0] with s hs
      refine (tendsto_div_one_add s s).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (0 : ℝ) < w := hw
      have h2 : 1 + s * w ≠ 0 := by positivity
      field_simp
      ring
    · simpa using hexp.const_sub (3 * a * A ^ 3)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (0 : ℝ) < w := hw
      rw [integral_div, integral_sub (integrable_const 1) (hint w hw), integral_const, hM, hFR]
      refine le_of_eq ?_
      simp only [smul_eq_mul, mul_one]
      generalize ∫ s, 1 / (1 + s * w) ∂ν = I
      field_simp
      ring
  -- Jensen's inequality
  refine eventually_lt_of_cube_bound (G := fun w => w * (1 / (1 + 3 * a * w) * A ^ 3))
    (by positivity) hF ?_ ?_ hL
  · have h1 : Tendsto (fun w : ℝ => A ^ 3 / (w⁻¹ + 3 * a)) atTop (𝓝 (A ^ 3 / (0 + 3 * a))) :=
      tendsto_const_nhds.div (tendsto_inv_atTop_zero.add_const _) (by positivity)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    have h2 : 1 + 3 * a * w ≠ 0 := by positivity
    have h3 : w⁻¹ + 3 * a ≠ 0 := by positivity
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with w hw
    rw [hFR, ← hM]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    have hp : 0 < 1 + 3 * a * w := by positivity
    refine mul_measureReal_univ_le_integral_of_line (f := fun s => s) (a := 3 * a)
      (k := w / (1 + 3 * a * w) ^ 2) hmom.1 (hint w hw) (by positivity) ?_ ?_
    · filter_upwards [hν0] with s hs
      have hq : 0 < 1 + s * w := by positivity
      have h1 : 1 / (1 + s * w) - (1 / (1 + 3 * a * w) -
          w / (1 + 3 * a * w) ^ 2 * (s - 3 * a)) =
          (w * (s - 3 * a)) ^ 2 / ((1 + s * w) * (1 + 3 * a * w) ^ 2) := by
        field_simp
        ring
      have h2 : 0 ≤ (w * (s - 3 * a)) ^ 2 / ((1 + s * w) * (1 + 3 * a * w) ^ 2) := by positivity
      linarith
    · rw [hM]
      exact hmom.2

/-- The tangent at `0` is a lower bound for the derivative of `F`. -/
private theorem CubeExpansion.line_le {F F' : ℝ → ℝ} {A a : ℝ} (hexp : CubeExpansion F A a)
    (h : ∀ w > 0, HasDerivAt F (F' w) w) (hc : ConvexOn ℝ (Ioi 0) F') {w : ℝ} (hw : 0 < w) :
    A ^ 3 - 6 * a * A ^ 3 * w ≤ F' w := by
  have h1 := hc.line_le_of_tendsto (b := 3 * a * A ^ 3) h hexp hw
  linarith

/-- **The third class**: `C³ = F(z³)` with `F' ≥ 0` convex. Every number below `A (12 a)^(-1/3)` is
a lower bound of `C` for large `z`. -/
theorem limit_convex {C F F' : ℝ → ℝ} {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hC : HasFirstTerm C A a) (hF : ∀ z > 0, C z ^ 3 = F (z ^ 3))
    (h : ∀ w > 0, HasDerivAt F (F' w) w) (h0 : ∀ w > 0, 0 ≤ F' w) (hc : ConvexOn ℝ (Ioi 0) F')
    {L : ℝ} (hL : L < A * (12 * a) ^ (-(1 / 3) : ℝ)) : ∀ᶠ z in atTop, L < C z := by
  have hexp := hC.cubeExpansion hF
  have hbound : ∀ w > 0, A ^ 3 * w - 3 * a * A ^ 3 * w ^ 2 ≤ F w := by
    intro w hw
    have hl : Tendsto (fun w => F w - (A ^ 3 * w - 3 * a * A ^ 3 * w ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hexp.tendsto_zero.sub ((tendsto_id_nhdsGT.const_mul (A ^ 3)).sub
        ((tendsto_id_nhdsGT.pow 2).const_mul (3 * a * A ^ 3)))
      simpa using h1
    have h1 := le_of_hasDerivAt_nonneg_of_tendsto (b := w + 1)
      (g' := fun w => F' w - (A ^ 3 - 6 * a * A ^ 3 * w)) (fun x hx => ?_)
      (fun x hx => sub_nonneg.2 (hexp.line_le h hc hx.1)) hl ⟨hw, by linarith⟩
    · linarith
    · refine ((h x hx.1).sub (((hasDerivAt_id x).const_mul (A ^ 3)).sub
        ((hasDerivAt_pow 2 x).const_mul (3 * a * A ^ 3)))).congr_deriv ?_
      push_cast
      ring
  have hmono : MonotoneOn F (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun x hx => (h x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(h x hx).deriv]
      exact h0 x hx
  refine eventually_lt_of_cube_bound (by positivity) hF tendsto_const_nhds ?_ hL
  have hw1 : 0 < 1 / (6 * a) := by positivity
  filter_upwards [eventually_ge_atTop (1 / (6 * a))] with w hw
  refine le_trans ?_ (hmono hw1 (hw1.trans_le hw) hw)
  have h2 := hbound (1 / (6 * a)) hw1
  have h3 : A ^ 3 * (1 / (6 * a)) - 3 * a * A ^ 3 * (1 / (6 * a)) ^ 2 = A ^ 3 / (12 * a) := by
    field_simp
    ring
  rwa [h3] at h2

private theorem integrable_exp_neg_mul {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν0 : ∀ᵐ s ∂ν, 0 ≤ s) {w : ℝ} (hw : 0 ≤ w) : Integrable (fun s => rexp (-s * w)) ν := by
  have hm : Measurable fun s : ℝ => rexp (-s * w) := by fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hν0] with s hs
  rw [norm_eq_abs, abs_exp, exp_le_one_iff]
  nlinarith

/-- A Laplace transform of a positive measure is convex: the second class lies in the third. -/
theorem convexOn_laplace {ν : Measure ℝ} [IsFiniteMeasure ν] (hν0 : ∀ᵐ s ∂ν, 0 ≤ s) :
    ConvexOn ℝ (Ioi 0) fun w => ∫ s, rexp (-s * w) ∂ν := by
  refine ⟨convex_Ioi 0, fun x hx y hy b c hb hc hbc => ?_⟩
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have ix := integrable_exp_neg_mul hν0 hx0.le
  have iy := integrable_exp_neg_mul hν0 hy0.le
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (ix.const_mul b) (iy.const_mul c)]
  refine integral_mono (integrable_exp_neg_mul hν0 (by positivity))
    ((ix.const_mul b).add (iy.const_mul c)) fun s => ?_
  have h1 := convexOn_exp.2 (mem_univ (-s * x)) (mem_univ (-s * y)) hb hc hbc
  simp only [smul_eq_mul] at h1
  have h2 : -s * (b * x + c * y) = b * (-s * x) + c * (-s * y) := by ring
  simpa only [h2] using h1

private theorem hasDerivAt_exp_form (c k w : ℝ) :
    HasDerivAt (fun w : ℝ => c * (1 - rexp (-k * w))) (c * (k * rexp (-k * w))) w := by
  have h1 : HasDerivAt (fun w : ℝ => -k * w) (-k) w := by
    simpa using (hasDerivAt_id w).const_mul (-k)
  exact ((h1.exp.const_sub 1).const_mul c).congr_deriv (by ring)

private theorem tendsto_exp_form (c : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun w : ℝ => c * (1 - rexp (-k * w))) atTop (𝓝 c) := by
  have h1 : Tendsto (fun w : ℝ => rexp (-k * w)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  simpa using (h1.const_sub 1).const_mul c

/-- **The second class**: `C³ = F(z³)` with `F' = ∫ e^{-s w} dν(s)`, `ν ≥ 0`. Every number below
`A (6 a)^(-1/3)` is a lower bound of `C` for large `z`. -/
theorem limit_bernstein {C F : ℝ → ℝ} {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hC : HasFirstTerm C A a) (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0)
    (hF : ∀ z > 0, C z ^ 3 = F (z ^ 3)) (h : ∀ w > 0, HasDerivAt F (∫ s, rexp (-s * w) ∂ν) w)
    {L : ℝ} (hL : L < A * (6 * a) ^ (-(1 / 3) : ℝ)) : ∀ᶠ z in atTop, L < C z := by
  have hν0 := ae_nonneg hν
  have hexp := hC.cubeExpansion hF
  have hline := fun w hw => hexp.line_le (w := w) h (convexOn_laplace hν0) hw
  have hint := fun w (hw : 0 ≤ w) => integrable_exp_neg_mul hν0 hw
  -- the total mass is `A³`
  have hlim : Tendsto (fun w => ∫ s, rexp (-s * w) ∂ν) (𝓝[>] 0) (𝓝 (ν.real univ)) := by
    have h1 : Tendsto (fun w => ∫ s, rexp (-s * w) ∂ν) (𝓝[>] 0) (𝓝 (∫ _, (1 : ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun w => (by fun_prop :
          Measurable fun s : ℝ => rexp (-s * w)).aestronglyMeasurable) ?_ (integrable_const 1) ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hw0 : (0 : ℝ) < w := hw
        filter_upwards [hν0] with s hs
        rw [norm_eq_abs, abs_exp, exp_le_one_iff]
        nlinarith
      · refine ae_of_all _ fun s => ?_
        have h2 := (by fun_prop : Continuous fun w : ℝ => rexp (-s * w)).tendsto 0
        simp only [mul_zero, exp_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
    simpa using h1
  have hM1 : A ^ 3 ≤ ν.real univ := by
    have h1 : Tendsto (fun w : ℝ => A ^ 3 - 6 * a * A ^ 3 * w) (𝓝[>] 0) (𝓝 (A ^ 3)) := by
      simpa using (tendsto_id_nhdsGT.const_mul (6 * a * A ^ 3)).const_sub (A ^ 3)
    refine le_of_tendsto_of_tendsto h1 hlim ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hline w hw
  have hM2 : ν.real univ ≤ A ^ 3 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    refine ge_of_tendsto hexp.tendsto_div ?_
    filter_upwards [Ioo_mem_nhdsGT hx0] with w hw
    have hl : Tendsto (fun w => F w - w * ∫ s, rexp (-s * x) ∂ν) (𝓝[>] 0) (𝓝 0) := by
      simpa using hexp.tendsto_zero.sub (tendsto_id_nhdsGT.mul_const (∫ s, rexp (-s * x) ∂ν))
    have h1 := le_of_hasDerivAt_nonneg_of_tendsto (b := x)
      (g' := fun w => (∫ s, rexp (-s * w) ∂ν) - ∫ s, rexp (-s * x) ∂ν) (fun y hy => ?_)
      (fun y hy => ?_) hl hw
    · rw [le_div_iff₀ hw.1]
      linarith
    · exact ((h y hy.1).sub ((hasDerivAt_id y).mul_const _)).congr_deriv (by ring)
    · rw [sub_nonneg]
      refine integral_mono_ae (hint x hx0.le) (hint y hy.1.le) ?_
      filter_upwards [hν0] with s hs
      refine exp_le_exp.2 ?_
      nlinarith [hy.2]
  have hM : ν.real univ = A ^ 3 := le_antisymm hM2 hM1
  -- the first moment is at most `6 a A³`
  have hmom : Integrable (fun s : ℝ => s) ν ∧ ∫ s, s ∂ν ≤ 6 * a * A ^ 3 := by
    refine integrable_and_integral_le_of_tendsto (l := 𝓝[>] (0 : ℝ))
      (g := fun w s => (1 - rexp (-s * w)) / w) (b := fun _ => 6 * a * A ^ 3)
      (fun w => (by fun_prop : Measurable fun s : ℝ =>
        (1 - rexp (-s * w)) / w).aestronglyMeasurable) ?_ ?_ ?_ tendsto_const_nhds ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ((integrable_const 1).sub (hint w (le_of_lt hw))).div_const w
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (0 : ℝ) < w := hw
      filter_upwards [hν0] with s hs
      have h1 : rexp (-s * w) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      exact div_nonneg (by linarith) hw0.le
    · refine ae_of_all _ fun s => ?_
      have h1 : HasDerivAt (fun w : ℝ => 1 - rexp (-s * w)) s 0 := by
        refine ((((hasDerivAt_id (0 : ℝ)).const_mul (-s)).exp).const_sub 1).congr_deriv ?_
        simp
      have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun x (hx : (0 : ℝ) < x) => ne_of_gt hx) :
          𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
      refine h2.congr' (Eventually.of_forall fun w => ?_)
      simp only [zero_add, mul_zero, exp_zero, sub_self, sub_zero, smul_eq_mul]
      rw [div_eq_inv_mul]
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (0 : ℝ) < w := hw
      rw [integral_div, integral_sub (integrable_const 1) (hint w hw0.le), integral_const, hM,
        div_le_iff₀ hw0]
      simp only [smul_eq_mul, mul_one]
      linarith [hline w hw0]
  -- Jensen's inequality for the derivative
  have hJ : ∀ w > 0, rexp (-(6 * a) * w) * A ^ 3 ≤ ∫ s, rexp (-s * w) ∂ν := by
    intro w hw
    rw [← hM]
    refine mul_measureReal_univ_le_integral_of_line (f := fun s => s) (a := 6 * a)
      (k := w * rexp (-(6 * a) * w)) hmom.1 (hint w hw.le) (by positivity)
      (ae_of_all _ fun s => ?_) (by rw [hM]; exact hmom.2)
    have h1 := add_one_le_exp (-(s - 6 * a) * w)
    have h2 : rexp (-s * w) = rexp (-(6 * a) * w) * rexp (-(s - 6 * a) * w) := by
      rw [← exp_add]
      congr 1
      ring
    rw [h2]
    nlinarith [exp_pos (-(6 * a) * w)]
  have hbound : ∀ w > 0, A ^ 3 / (6 * a) * (1 - rexp (-(6 * a) * w)) ≤ F w := by
    intro w hw
    have hcont : Continuous fun w : ℝ => A ^ 3 / (6 * a) * (1 - rexp (-(6 * a) * w)) := by
      fun_prop
    have hl : Tendsto (fun w => F w - A ^ 3 / (6 * a) * (1 - rexp (-(6 * a) * w))) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 := hexp.tendsto_zero.sub ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
      simpa using h1
    have h1 := le_of_hasDerivAt_nonneg_of_tendsto (b := w + 1)
      (g' := fun w => (∫ s, rexp (-s * w) ∂ν) - rexp (-(6 * a) * w) * A ^ 3) (fun x hx => ?_)
      (fun x hx => sub_nonneg.2 (hJ x hx.1)) hl ⟨hw, by linarith⟩
    · linarith
    · refine ((h x hx.1).sub (hasDerivAt_exp_form (A ^ 3 / (6 * a)) (6 * a) x)).congr_deriv ?_
      congr 1
      field_simp
  refine eventually_lt_of_cube_bound (G := fun w => A ^ 3 / (6 * a) * (1 - rexp (-(6 * a) * w)))
    (by positivity) hF ?_ ?_ hL
  · exact tendsto_exp_form _ (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with w hw using hbound w hw

/-! ### The bounds are reached -/

private theorem integral_smul_dirac {c : ℝ} (hc : 0 ≤ c) (x : ℝ) (f : ℝ → ℝ) :
    ∫ s, f s ∂(ENNReal.ofReal c • Measure.dirac x) = c * f x := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]

private theorem isFiniteMeasure_smul_dirac (c x : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem smul_dirac_Iio {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    (ENNReal.ofReal c • Measure.dirac x) (Iio 0) = 0 := by
  simp [Measure.dirac_apply' _ measurableSet_Iio, not_lt.2 hx]

/-- The expansion of `w / (1 + s w)` at `0`. -/
private theorem tendsto_expansion_frac {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun w : ℝ => (w / (1 + s * w) - w + s * w ^ 2) / w ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_id_nhdsGT.const_mul (s ^ 2)).mul (tendsto_div_one_add 1 s)
  have h2 : s ^ 2 * 0 * 1 = 0 := by ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : (0 : ℝ) < w := hw
  have h3 : 1 + s * w ≠ 0 := by positivity
  field_simp
  ring

private theorem tendsto_frac_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun w : ℝ => w / (1 + s * w)) atTop (𝓝 (1 / s)) := by
  have h1 : Tendsto (fun w : ℝ => 1 / (w⁻¹ + s)) atTop (𝓝 (1 / (0 + s))) :=
    tendsto_const_nhds.div (tendsto_inv_atTop_zero.add_const s) (by positivity)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  have h2 : 1 + s * w ≠ 0 := by positivity
  have h3 : w⁻¹ + s ≠ 0 := by positivity
  field_simp

/-- The expansion of `1 - exp (-x)` at `0`. -/
private theorem tendsto_expansion_exp :
    Tendsto (fun x : ℝ => (1 - rexp (-x) - x + x ^ 2 / 2) / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_id_nhdsGT
  filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
  have h1 := Real.exp_bound (x := -v) (by rw [abs_neg, abs_of_pos hv.1]; exact hv.2.le)
    (n := 3) (by norm_num)
  have h2 : ∑ m ∈ Finset.range 3, (-v) ^ m / (m.factorial : ℝ) = 1 - v + v ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
    ring
  rw [h2, abs_neg, abs_of_pos hv.1] at h1
  norm_num at h1
  have h3 : 1 - rexp (-v) - v + v ^ 2 / 2 = -(rexp (-v) - (1 - v + v ^ 2 / 2)) := by ring
  rw [norm_eq_abs, abs_div, abs_of_pos (pow_pos hv.1 2), div_le_iff₀ (pow_pos hv.1 2), h3, abs_neg]
  have h4 : 0 < v ^ 3 := pow_pos hv.1 3
  nlinarith

private theorem hasDerivAt_max_sq (y : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max y 0) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_right hy.le, mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with x hx
    rw [max_eq_right (le_of_lt hx)]
    norm_num
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h2 := (continuous_abs (G := ℝ)).tendsto 0
      rw [abs_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t => ?_) h1
    rw [zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      norm_pow, norm_eq_abs, norm_eq_abs]
    have h3 : |max t 0| ≤ |t| := by
      rw [abs_of_nonneg (le_max_right t 0)]
      exact max_le (le_abs_self t) (abs_nonneg t)
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h4 : 0 < |t| := abs_pos.2 ht
      rw [inv_mul_le_iff₀ h4, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  · rw [max_eq_left hy.le]
    refine ((hasDerivAt_pow 2 y).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [Ioi_mem_nhds hy] with x hx
    rw [max_eq_left (le_of_lt hx)]

private theorem hasDerivAt_max_form (c k w : ℝ) :
    HasDerivAt (fun w : ℝ => c * (1 - max (1 - k * w) 0 ^ 2)) (c * (2 * k * max (1 - k * w) 0))
      w := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - k * w) (-k) w := by
    simpa using ((hasDerivAt_id w).const_mul k).const_sub 1
  have h2 : HasDerivAt (fun w : ℝ => max (1 - k * w) 0 ^ 2) (2 * max (1 - k * w) 0 * -k) w :=
    HasDerivAt.comp w (h₂ := fun y : ℝ => max y 0 ^ 2) (hasDerivAt_max_sq (1 - k * w)) h1
  exact ((h2.const_sub 1).const_mul c).congr_deriv (by ring)

private theorem sharp_stieltjes {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∃ C : ℝ → ℝ, HasFirstTerm C A a ∧ Tendsto C atTop (𝓝 (A * (3 * a) ^ (-(1 / 3) : ℝ))) ∧
      ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iio 0) = 0 ∧
        ∀ z > 0, C z ^ 3 = ∫ s, z ^ 3 / (1 + s * z ^ 3) ∂ν := by
  set F : ℝ → ℝ := fun w => A ^ 3 * (w / (1 + 3 * a * w)) with hF
  have h0 : ∀ w > 0, 0 ≤ F w := fun w hw => by positivity
  have hexp : CubeExpansion F A a := by
    have h1 := (tendsto_expansion_frac (s := 3 * a) (by positivity)).const_mul (A ^ 3)
    rw [mul_zero] at h1
    refine h1.congr fun w => ?_
    simp only [hF]
    ring
  refine ⟨_, hexp.hasFirstTerm hA h0, tendsto_cube_root hA (by positivity) ?_,
    ENNReal.ofReal (A ^ 3) • Measure.dirac (3 * a), isFiniteMeasure_smul_dirac _ _,
    smul_dirac_Iio (by positivity) _, fun z hz => ?_⟩
  · have h1 := (tendsto_frac_atTop (s := 3 * a) (by positivity)).const_mul (A ^ 3)
    rwa [mul_one_div] at h1
  · rw [cbrt_pow (h0 _ (pow_pos hz 3)), integral_smul_dirac (by positivity)]

private theorem sharp_bernstein {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∃ C F : ℝ → ℝ, HasFirstTerm C A a ∧ Tendsto C atTop (𝓝 (A * (6 * a) ^ (-(1 / 3) : ℝ))) ∧
      (∀ z > 0, C z ^ 3 = F (z ^ 3)) ∧ ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iio 0) = 0 ∧
        ∀ w > 0, HasDerivAt F (∫ s, rexp (-s * w) ∂ν) w := by
  set F : ℝ → ℝ := fun w => A ^ 3 / (6 * a) * (1 - rexp (-(6 * a) * w)) with hF
  have h6 : 0 < 6 * a := by positivity
  have h0 : ∀ w > 0, 0 ≤ F w := fun w hw => by
    have h1 : rexp (-(6 * a) * w) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    exact mul_nonneg (by positivity) (by linarith)
  have hexp : CubeExpansion F A a := by
    have h1 : Tendsto (fun w : ℝ => 6 * a * w) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_id_nhdsGT.const_mul (6 * a), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact mul_pos h6 hw
    have h2 := (tendsto_expansion_exp.comp h1).const_mul (6 * a * A ^ 3)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ 0 := ne_of_gt hw
    simp only [hF, Function.comp_apply, neg_mul]
    field_simp
    ring
  refine ⟨_, F, hexp.hasFirstTerm hA h0, tendsto_cube_root hA h6 ?_,
    fun z hz => cbrt_pow (h0 _ (pow_pos hz 3)),
    ENNReal.ofReal (A ^ 3) • Measure.dirac (6 * a), isFiniteMeasure_smul_dirac _ _,
    smul_dirac_Iio h6.le _, fun w _ => ?_⟩
  · exact tendsto_exp_form (A ^ 3 / (6 * a)) h6
  · have h1 : ∫ s, rexp (-s * w) ∂(ENNReal.ofReal (A ^ 3) • Measure.dirac (6 * a)) =
        A ^ 3 / (6 * a) * (6 * a * rexp (-(6 * a) * w)) := by
      rw [integral_smul_dirac (by positivity)]
      field_simp
    rw [h1]
    exact hasDerivAt_exp_form (A ^ 3 / (6 * a)) (6 * a) w

private theorem sharp_convex {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∃ C F F' : ℝ → ℝ, HasFirstTerm C A a ∧
      Tendsto C atTop (𝓝 (A * (12 * a) ^ (-(1 / 3) : ℝ))) ∧ (∀ z > 0, C z ^ 3 = F (z ^ 3)) ∧
        (∀ w > 0, HasDerivAt F (F' w) w) ∧ (∀ w > 0, 0 ≤ F' w) ∧ ConvexOn ℝ (Ioi 0) F' := by
  set F : ℝ → ℝ := fun w => A ^ 3 / (12 * a) * (1 - max (1 - 6 * a * w) 0 ^ 2) with hF
  have h6 : 0 < 6 * a := by positivity
  have h0 : ∀ w > 0, 0 ≤ F w := fun w hw => by
    have h1 : max (1 - 6 * a * w) 0 ≤ 1 := max_le (by nlinarith) zero_le_one
    have h2 : max (1 - 6 * a * w) 0 ^ 2 ≤ 1 := pow_le_one₀ (le_max_right _ _) h1
    exact mul_nonneg (by positivity) (by linarith)
  have hexp : CubeExpansion F A a := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (6 * a) by positivity)] with w hw
    have h1 : 6 * a * w < 1 := by
      have h2 := hw.2
      rw [lt_div_iff₀ h6] at h2
      linarith
    have h3 : F w - A ^ 3 * w + 3 * a * A ^ 3 * w ^ 2 = 0 := by
      simp only [hF]
      rw [max_eq_left (by linarith)]
      field_simp
      ring
    rw [h3, zero_div]
  refine ⟨_, F, fun w => A ^ 3 * max (1 - 6 * a * w) 0, hexp.hasFirstTerm hA h0,
    tendsto_cube_root hA (by positivity) ?_, fun z hz => cbrt_pow (h0 _ (pow_pos hz 3)),
    fun w _ => ?_, fun w _ => by positivity, ?_⟩
  · refine (tendsto_const_nhds (x := A ^ 3 / (12 * a))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 / (6 * a))] with w hw
    rw [div_le_iff₀ h6] at hw
    simp only [hF]
    rw [max_eq_right (by linarith)]
    norm_num
  · refine (hasDerivAt_max_form (A ^ 3 / (12 * a)) (6 * a) w).congr_deriv ?_
    field_simp
    ring
  · have h1 : ConvexOn ℝ (Ioi (0 : ℝ)) fun w => 1 - 6 * a * w := by
      refine ⟨convex_Ioi 0, fun x _ y _ b c _ _ hbc => le_of_eq ?_⟩
      simp only [smul_eq_mul]
      linear_combination (1 : ℝ) * (-hbc)
    exact (h1.sup (convexOn_const 0 (convex_Ioi 0))).smul (by positivity : 0 ≤ A ^ 3)

/-- **The three bounds are reached**: by the root form, by `1 - e^{-6aw}`, and by the tangent. -/
theorem limits_sharp {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    (∃ C : ℝ → ℝ, HasFirstTerm C A a ∧ Tendsto C atTop (𝓝 (A * (3 * a) ^ (-(1 / 3) : ℝ))) ∧
      ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iio 0) = 0 ∧
        ∀ z > 0, C z ^ 3 = ∫ s, z ^ 3 / (1 + s * z ^ 3) ∂ν) ∧
    (∃ C F : ℝ → ℝ, HasFirstTerm C A a ∧ Tendsto C atTop (𝓝 (A * (6 * a) ^ (-(1 / 3) : ℝ))) ∧
      (∀ z > 0, C z ^ 3 = F (z ^ 3)) ∧ ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iio 0) = 0 ∧
        ∀ w > 0, HasDerivAt F (∫ s, rexp (-s * w) ∂ν) w) ∧
    (∃ C F F' : ℝ → ℝ, HasFirstTerm C A a ∧
      Tendsto C atTop (𝓝 (A * (12 * a) ^ (-(1 / 3) : ℝ))) ∧ (∀ z > 0, C z ^ 3 = F (z ^ 3)) ∧
        (∀ w > 0, HasDerivAt F (F' w) w) ∧ (∀ w > 0, 0 ≤ F' w) ∧ ConvexOn ℝ (Ioi 0) F') :=
  ⟨sharp_stieltjes hA ha, sharp_bernstein hA ha, sharp_convex hA ha⟩

/-- **No upper bound**, already in the first and smallest class. -/
theorem no_upper_bound {A a : ℝ} (hA : 0 < A) (ha : 0 < a) (B : ℝ) :
    ∃ (C : ℝ → ℝ) (L : ℝ), HasFirstTerm C A a ∧ Tendsto C atTop (𝓝 L) ∧ B < L ∧
      ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iio 0) = 0 ∧
        ∀ z > 0, C z ^ 3 = ∫ s, z ^ 3 / (1 + s * z ^ 3) ∂ν := by
  -- two atoms of the same mass, one of them at a small `d > 0`
  have hA3 : 0 < A ^ 3 := by positivity
  set d : ℝ := min (3 * a) (A ^ 3 / (2 * (|B| ^ 3 + 1))) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hd1 : d ≤ 3 * a := min_le_left _ _
  have hd2 : d ≤ A ^ 3 / (2 * (|B| ^ 3 + 1)) := min_le_right _ _
  set e : ℝ := 6 * a - d with he
  have he0 : 0 < e := by linarith
  set F : ℝ → ℝ := fun w => A ^ 3 / 2 * (w / (1 + e * w)) + A ^ 3 / 2 * (w / (1 + d * w)) with hF
  have h0 : ∀ w > 0, 0 ≤ F w := fun w hw => by positivity
  have hexp : CubeExpansion F A a := by
    have h1 := ((tendsto_expansion_frac he0.le).const_mul (A ^ 3 / 2)).add
      ((tendsto_expansion_frac hd0.le).const_mul (A ^ 3 / 2))
    have h2 : A ^ 3 / 2 * 0 + A ^ 3 / 2 * 0 = 0 := by ring
    rw [h2] at h1
    refine h1.congr fun w => ?_
    simp only [hF, he]
    ring
  have hlim : Tendsto F atTop (𝓝 (A ^ 3 / 2 * (1 / e) + A ^ 3 / 2 * (1 / d))) :=
    ((tendsto_frac_atTop he0).const_mul _).add ((tendsto_frac_atTop hd0).const_mul _)
  set l : ℝ := A ^ 3 / 2 * (1 / e) + A ^ 3 / 2 * (1 / d) with hl
  have hl0 : 0 ≤ l := by positivity
  have hBl : |B| ^ 3 < l := by
    have h1 : |B| ^ 3 + 1 ≤ A ^ 3 / 2 * (1 / d) := by
      rw [le_div_iff₀ (by positivity)] at hd2
      rw [mul_one_div, le_div_iff₀ hd0]
      linarith
    have h2 : 0 < A ^ 3 / 2 * (1 / e) := by positivity
    linarith
  have := isFiniteMeasure_smul_dirac (A ^ 3 / 2) e
  have := isFiniteMeasure_smul_dirac (A ^ 3 / 2) d
  refine ⟨fun z => F (z ^ 3) ^ (1 / 3 : ℝ), l ^ (1 / 3 : ℝ), hexp.hasFirstTerm hA h0, ?_, ?_,
    ENNReal.ofReal (A ^ 3 / 2) • Measure.dirac e + ENNReal.ofReal (A ^ 3 / 2) • Measure.dirac d,
    inferInstance, ?_, fun z hz => ?_⟩
  · exact (hlim.comp (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num))).rpow_const
      (Or.inr (by norm_num))
  · refine (le_abs_self B).trans_lt (cube_strictMono.lt_iff_lt.1 ?_)
    rw [cbrt_pow hl0]
    exact hBl
  · rw [add_apply, smul_dirac_Iio he0.le, smul_dirac_Iio hd0.le, add_zero]
  · have hi : ∀ x : ℝ, Integrable (fun s : ℝ => z ^ 3 / (1 + s * z ^ 3))
        (ENNReal.ofReal (A ^ 3 / 2) • Measure.dirac x) := fun x =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [cbrt_pow (h0 _ (pow_pos hz 3)), integral_add_measure (hi e) (hi d),
      integral_smul_dirac (by positivity), integral_smul_dirac (by positivity)]

/-! ### The classes are nested -/

private theorem ae_nonneg_gamma : ∀ᵐ t ∂(ProbabilityTheory.gammaMeasure 2 1), 0 ≤ t := by
  refine ae_nonneg ?_
  rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl

/-- The Laplace transform of the density `t exp (-t)`. -/
private theorem integral_exp_gamma {c : ℝ} (hc : 0 ≤ c) :
    ∫ t, rexp (-(t * c)) ∂(ProbabilityTheory.gammaMeasure 2 1) = 1 / (1 + c) ^ 2 := by
  have hm : Measurable (ProbabilityTheory.gammaPDF 2 1) :=
    (ProbabilityTheory.measurable_gammaPDFReal 2 1).ennreal_ofReal
  rw [ProbabilityTheory.gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 + c) two_pos (by positivity)
  have h2 : (1 / (1 + c)) ^ (2 : ℝ) * Real.Gamma 2 = 1 / (1 + c) ^ 2 := by
    rw [Real.Gamma_two, mul_one, rpow_two, div_pow, one_pow]
  rw [h2] at h1
  rw [← h1, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with t ht
  have ht0 : t ≠ 0 := ht
  rcases lt_or_gt_of_ne ht0 with h | h
  · rw [ProbabilityTheory.gammaPDF_of_neg h, indicator_of_notMem (notMem_Ioi.2 h.le)]
    simp
  · rw [ProbabilityTheory.gammaPDF_of_nonneg h.le, indicator_of_mem (mem_Ioi.2 h),
      ENNReal.toReal_ofReal (by positivity), Real.Gamma_two, smul_eq_mul]
    have h3 : rexp (-((1 + c) * t)) = rexp (-(1 * t)) * rexp (-(t * c)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [h3, one_rpow]
    ring

/-- **The second class lies in the third**: the Laplace transform of a positive measure is positive
and convex. -/
theorem second_class_subset (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0) :
    (∀ w > 0, 0 ≤ ∫ s, rexp (-s * w) ∂ν) ∧
      ConvexOn ℝ (Ioi 0) fun w => ∫ s, rexp (-s * w) ∂ν :=
  ⟨fun _ _ => integral_nonneg fun _ => (exp_pos _).le,
    convexOn_laplace (by rw [ae_iff]; simpa [Iio] using hν)⟩

/-- **The classes are nested**: the derivative of a function of the first class is the Laplace
transform of a positive measure. The second class lies in the third by `second_class_subset`. -/
theorem first_class_subset (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0) :
    ∃ ν' : Measure ℝ, IsFiniteMeasure ν' ∧ ν' (Iio 0) = 0 ∧ ∀ w > 0,
      HasDerivAt (fun w => ∫ s, w / (1 + s * w) ∂ν) (∫ s, rexp (-s * w) ∂ν') w := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (a := 2) (r := 1) two_pos one_pos
  have hν0 := ae_nonneg hν
  have hmul : Measurable fun p : ℝ × ℝ => p.1 * p.2 := measurable_fst.mul measurable_snd
  have hae : ∀ᵐ p ∂(ν.prod (ProbabilityTheory.gammaMeasure 2 1)), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hν0).and
      (Measure.quasiMeasurePreserving_snd.ae ae_nonneg_gamma)
  refine ⟨(ν.prod (ProbabilityTheory.gammaMeasure 2 1)).map fun p => p.1 * p.2, inferInstance,
    ?_, fun w hw => ?_⟩
  · rw [Measure.map_apply hmul measurableSet_Iio]
    have h1 := ae_iff.1 (hae.mono fun p hp => mul_nonneg hp.1 hp.2)
    have h2 : (fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' Iio 0 = {p | ¬0 ≤ p.1 * p.2} := by
      ext p
      simp
    rw [h2, h1]
  · have hm : ∀ x : ℝ, Measurable fun s : ℝ => rexp (-s * x) := fun x => by fun_prop
    have hE : ∫ s, rexp (-s * w) ∂((ν.prod (ProbabilityTheory.gammaMeasure 2 1)).map
        fun p => p.1 * p.2) = ∫ s, 1 / (1 + s * w) ^ 2 ∂ν := by
      rw [integral_map hmul.aemeasurable (hm w).aestronglyMeasurable, integral_prod]
      · refine integral_congr_ae ?_
        filter_upwards [hν0] with s hs
        rw [← integral_exp_gamma (mul_nonneg hs (le_of_lt hw))]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only
        congr 1
        ring
      · refine Integrable.of_bound ((hm w).comp hmul).aestronglyMeasurable 1 ?_
        filter_upwards [hae] with p hp
        rw [norm_eq_abs, abs_exp, exp_le_one_iff]
        have h1 : 0 ≤ p.1 * p.2 * w := mul_nonneg (mul_nonneg hp.1 hp.2) (le_of_lt hw)
        linarith
    rw [hE]
    have hmF : ∀ x : ℝ, AEStronglyMeasurable (fun s : ℝ => x / (1 + s * x)) ν := fun x =>
      (by fun_prop : Measurable fun s : ℝ => x / (1 + s * x)).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi 0) (bound := fun _ => 1)
      (F' := fun x s => 1 / (1 + s * x) ^ 2) (Ioi_mem_nhds hw) (Eventually.of_forall hmF) ?_ ?_ ?_
      (integrable_const 1) ?_).2
    · refine Integrable.of_bound (hmF w) w ?_
      filter_upwards [hν0] with s hs
      have h1 : 0 ≤ s * w := mul_nonneg hs (le_of_lt hw)
      have hw0 : 0 < w := hw
      rw [norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      nlinarith
    · exact (by fun_prop : Measurable fun s : ℝ => 1 / (1 + s * w) ^ 2).aestronglyMeasurable
    · filter_upwards [hν0] with s hs x hx
      have hx0 : (0 : ℝ) < x := hx
      have h1 : 0 ≤ s * x := mul_nonneg hs hx0.le
      rw [norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith
    · filter_upwards [hν0] with s hs x hx
      have hx0 : (0 : ℝ) < x := hx
      have h1 : 1 + s * x ≠ 0 := by positivity
      refine ((hasDerivAt_id x).div (((hasDerivAt_id x).const_mul s).const_add 1)
        h1).congr_deriv ?_
      simp only [id_eq]
      congr 1
      ring

/-! ### The numbers for the representation 10 -/

private theorem lt_bound_of_cube {c k : ℝ} (hk : 0 < k) (h : c ^ 3 * (8 * k) < √π ^ 3) :
    c < √π / 2 * k ^ (-(1 / 3) : ℝ) := by
  refine cube_strictMono.lt_iff_lt.1 ?_
  rw [mul_rpow_neg_cbrt_pow _ hk, lt_div_iff₀ hk, div_pow, lt_div_iff₀ (by norm_num)]
  linarith

private theorem sqrt_pi_gt : 1.77245 < √π :=
  lt_sqrt_of_sq_lt (by have := pi_gt_d6; norm_num at this ⊢; linarith)

private theorem sqrt_pi_lt : √π < 1.772454 :=
  (sqrt_lt' (by norm_num)).2 (by have := pi_lt_d6; norm_num at this ⊢; linarith)

/-- **The numbers for the representation 10**, where `A = √π / 2` and `a ≤ 6.34`: the three bounds
are larger than `0.332`, `0.2635` and `0.209`. -/
theorem numbers_ten {a : ℝ} (ha : 0 < a) (h : a ≤ 6.34) :
    0.332 < √π / 2 * (3 * a) ^ (-(1 / 3) : ℝ) ∧ 0.2635 < √π / 2 * (6 * a) ^ (-(1 / 3) : ℝ) ∧
      0.209 < √π / 2 * (12 * a) ^ (-(1 / 3) : ℝ) := by
  have h1 : (1.77245 : ℝ) ^ 3 < √π ^ 3 := cube_strictMono sqrt_pi_gt
  refine ⟨lt_bound_of_cube (by positivity) (lt_of_le_of_lt ?_ h1),
    lt_bound_of_cube (by positivity) (lt_of_le_of_lt ?_ h1),
    lt_bound_of_cube (by positivity) (lt_of_le_of_lt ?_ h1)⟩ <;>
  · norm_num at h ⊢
    linarith

/-- The second number for `a = 6.338` is smaller than `0.2636`: it is `0.263` and not `0.264`. -/
theorem second_number_lt : √π / 2 * (6 * 6.338 : ℝ) ^ (-(1 / 3) : ℝ) < 0.2636 := by
  refine cube_strictMono.lt_iff_lt.1 ?_
  rw [mul_rpow_neg_cbrt_pow _ (by norm_num), div_lt_iff₀ (by norm_num), div_pow,
    div_lt_iff₀ (by norm_num)]
  refine lt_of_lt_of_le (cube_strictMono sqrt_pi_lt) ?_
  norm_num

end Proton
