/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderExamples
import Geomlib.Sobolev.Hardy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Operators of first order on the line

Let `D = s d/dx + V` on `L²(ℝ)`, `s ≠ 0`, with a bounded continuous function `V`. If `|V| ≥ m > 0`
outside a bounded interval, then the closure of `D` is a Fredholm operator. The signs of `V` near
the two ends of the line may be different, and then the index is not zero: the operator
`d/dx + tanh x` has the index `1`. The embedding of the domain into `L²(ℝ)` is not compact here.

For the estimate outside an interval we test `D u` with `θ u`, where `θ` is a smooth function which
is equal to the sign of `V` near the two ends.

## Main statements

* `FirstOrder.isFredholm_lineOp_of_le_abs`: the Fredholm property.
* `FirstOrder.mem_ker_lineOp_iff`: the kernel consists of the multiples of `exp (-Φ / s)` in
  `L²(ℝ)`, where `Φ' = V`; `FirstOrder.finrank_ker_lineOp`, `FirstOrder.ker_lineOp_eq_bot`.
* `FirstOrder.index_lineOp_tanh`: the index of `d/dx + tanh x` is `1`;
  `FirstOrder.index_lineOp_of_eq_tanh`: the same if `V x = tanh x` outside a bounded interval.
* `FirstOrder.exists_eNorm_le_of_lineOp_two_mul_div`: for `V x = 2 x / (1 + x²)`, a function which
  tends to zero, there is no estimate of `u` by `D u` on the complement of the kernel, but there is
  one with the weight `1 + |x|`.
* `FirstOrder.exists_subseq_of_lintegral_sq_le`, `FirstOrder.tendsto_of_lintegral_sq_le`,
  `FirstOrder.exists_subseq_separation_of_deriv`: compactness for sequences with bounded derivative,
  with and without a bound for `∫ x² |u|²`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

namespace FirstOrder

variable {s : ℝ} {V : ℝ → ℝ} {u w : Lp ℝ 2 (volume : Measure ℝ)}

/-! ### The Fredholm property -/

/-- The form `∫ (D u) θ u` contains only the values of `u`. -/
private theorem inner_smulLp_lineOp (hV : Continuous V) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hθb : MemLp θ ∞ volume)
    (hq : MemLp (fun x => V x * θ x - s / 2 * deriv θ x) ∞ volume)
    (h : (u, w) ∈ ((lineOp s V).closedOp volume).graph) :
    ⟪w, smulLp ℝ θ hθb u⟫_ℝ = ⟪u, smulLp ℝ _ hq u⟫_ℝ := by
  refine closedOp_induction (P := fun u w => ⟪w, smulLp ℝ θ hθb u⟫_ℝ = ⟪u, smulLp ℝ _ hq u⟫_ℝ)
    (isLocallyBounded_lineOp s hV) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun u w φ hφ hφc h1 h2 => ?_) h
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hd (x : ℝ) : HasDerivAt (fun x => θ x * φ x ^ 2)
      (deriv θ x * φ x ^ 2 + θ x * (2 * φ x * deriv φ x)) x := by
    refine ((hθ.differentiable one_ne_zero x).hasDerivAt.mul
      ((hφ1.differentiable one_ne_zero x).hasDerivAt.pow 2)).congr_deriv ?_
    simp
  have hθ' := hθ.continuous_deriv le_rfl
  have hφ' := hφ1.continuous_deriv le_rfl
  have i1 : Integrable fun x => θ x * φ x ^ 2 :=
    (hθ.continuous.mul (hφ.continuous.pow 2)).integrable_of_hasCompactSupport
      (hφc.mono fun x hx h0 => hx (by simp [h0]))
  have i2 : Integrable fun x => deriv θ x * φ x ^ 2 + θ x * (2 * φ x * deriv φ x) :=
    ((hθ'.mul (hφ.continuous.pow 2)).add (hθ.continuous.mul ((continuous_const.mul
      hφ.continuous).mul hφ'))).integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 => hx (by simp [h0]))
  have i3 : Integrable fun x => φ x * ((V x * θ x - s / 2 * deriv θ x) * φ x) :=
    (hφ.continuous.mul (((hV.mul hθ.continuous).sub (continuous_const.mul hθ')).mul
      hφ.continuous)).integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 => hx (by simp [h0]))
  have h3 := integral_eq_zero_of_hasDerivAt_of_integrable hd i2 i1
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x, ⟪w x, smulLp ℝ θ hθb u x⟫_ℝ
      = ∫ x, (φ x * ((V x * θ x - s / 2 * deriv θ x) * φ x) +
          s / 2 * (deriv θ x * φ x ^ 2 + θ x * (2 * φ x * deriv φ x))) := by
        refine integral_congr_ae ?_
        filter_upwards [h1, h2, coeFn_smulLp ℝ hθb u] with x hx1 hx2 hx3
        rw [hx3, hx2, hx1, lineOp_apply]
        change θ x * φ x * (s * deriv φ x + V x * φ x) = _
        ring
    _ = ∫ x, φ x * ((V x * θ x - s / 2 * deriv θ x) * φ x) := by
        rw [integral_add i3 (i2.const_mul _), integral_const_mul, h3, mul_zero, add_zero]
    _ = ∫ x, ⟪u x, smulLp ℝ _ hq u x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [h1, coeFn_smulLp ℝ hq u] with x hx1 hx2
        rw [hx2, hx1]
        exact mul_comm _ _

/-- On an interval on which `|V| ≥ m > 0`, the sign of `V` is constant. -/
private theorem exists_sign {S : Set ℝ} (hS : IsPreconnected S) (hV : Continuous V) {m : ℝ}
    (hm : 0 < m) (h : ∀ x ∈ S, m ≤ |V x|) : ∃ b : ℝ, |b| ≤ 1 ∧ ∀ x ∈ S, m ≤ V x * b := by
  by_cases h1 : ∃ x ∈ S, V x < 0
  · obtain ⟨x, hx, hx0⟩ := h1
    refine ⟨-1, by simp, fun y hy => ?_⟩
    have h2 : V y < 0 := by
      by_contra! h3
      obtain ⟨z, hz, hz0⟩ := (hS.image V hV.continuousOn).ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        ⟨hx0.le, h3⟩
      have := h z hz
      rw [hz0, abs_zero] at this
      exact this.not_gt hm
    have := h y hy
    rw [abs_of_neg h2] at this
    linarith
  · push Not at h1
    refine ⟨1, by simp, fun y hy => ?_⟩
    have := h y hy
    rwa [abs_of_nonneg (h1 y hy), ← mul_one (V y)] at this

/-- **The estimate outside an interval**: `m ‖u‖ ≤ ‖D u‖` if `u` vanishes in `(-R, R)`. -/
theorem mul_norm_le_lineOp_of_le_abs (hV : Continuous V) {B : ℝ} (hB : ∀ x, |V x| ≤ B) {m R : ℝ}
    (hm : 0 < m) (hR : 0 < R) (hVm : ∀ x, R ≤ |x| → m ≤ |V x|)
    (h : (u, w) ∈ ((lineOp s V).closedOp volume).graph) (h0 : ∀ᵐ x, ‖x‖ < R → u x = 0) :
    m * ‖u‖ ≤ ‖w‖ := by
  obtain ⟨a, ha, haV⟩ := exists_sign isPreconnected_Iic hV hm fun x (hx : x ≤ -R) =>
    hVm x (le_abs.2 (Or.inr (le_neg.2 hx)))
  obtain ⟨b, hb, hbV⟩ := exists_sign isPreconnected_Ici hV hm fun x (hx : R ≤ x) =>
    hVm x (le_abs.2 (Or.inl hx))
  -- the smooth sign
  let τ : ℝ → ℝ := fun x => Real.smoothTransition ((x + R) / (2 * R))
  let θ : ℝ → ℝ := fun x => a + (b - a) * τ x
  have hτ : ContDiff ℝ 1 τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hθ : ContDiff ℝ 1 θ := contDiff_const.add (contDiff_const.mul hτ)
  have hθa (x : ℝ) (hx : x ≤ -R) : θ x = a := by
    have : τ x = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp [θ, this]
  have hθb (x : ℝ) (hx : R ≤ x) : θ x = b := by
    have : τ x = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).2 (by linarith))
    simp [θ, this]
  have hθ1 (x : ℝ) : ‖θ x‖ ≤ 1 := by
    have h1 : 0 ≤ τ x := Real.smoothTransition.nonneg _
    have h2 : τ x ≤ 1 := Real.smoothTransition.le_one _
    rw [Real.norm_eq_abs, show θ x = (1 - τ x) * a + τ x * b by simp only [θ]; ring]
    calc |(1 - τ x) * a + τ x * b| ≤ (1 - τ x) * |a| + τ x * |b| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h2)]
      _ ≤ (1 - τ x) * 1 + τ x * 1 := by gcongr
      _ = 1 := by ring
  have hθ' (x : ℝ) (hx : R < |x|) : deriv θ x = 0 := by
    rcases lt_abs.1 hx with h1 | h1
    · have : θ =ᶠ[𝓝 x] fun _ => b := by
        filter_upwards [Ioi_mem_nhds h1] with y hy using hθb y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have : θ =ᶠ[𝓝 x] fun _ => a := by
        filter_upwards [Iio_mem_nhds (lt_neg.2 h1)] with y hy using hθa y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  have hθc : HasCompactSupport (deriv θ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => hθ' x (by
      simpa using hx)
  obtain ⟨B', hB'⟩ := hθc.exists_bound_of_continuous (hθ.continuous_deriv le_rfl)
  have m1 : MemLp θ ∞ volume :=
    memLp_top_of_bound hθ.continuous.aestronglyMeasurable 1 (Eventually.of_forall hθ1)
  have m2 : MemLp (fun x => V x * θ x - s / 2 * deriv θ x) ∞ volume := by
    refine memLp_top_of_bound ((hV.mul hθ.continuous).sub
      (continuous_const.mul (hθ.continuous_deriv le_rfl))).aestronglyMeasurable
        (B * 1 + ‖s / 2‖ * B') (Eventually.of_forall fun x => ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hB x) (hθ1 x) (norm_nonneg _) ((abs_nonneg _).trans (hB x)))
      (mul_le_mul_of_nonneg_left (hB' x) (norm_nonneg _))
  have h1 := inner_smulLp_lineOp hV hθ m1 m2 h
  have h2 : m * ‖u‖ ^ 2 ≤ ⟪u, smulLp ℝ _ m2 u⟫_ℝ := by
    rw [L2.inner_def, ← Lp.integral_norm_sq_eq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.integrable_norm_sq u).const_mul m)
      (L2.integrable_inner (𝕜 := ℝ) _ _) ?_
    have h3 : ∀ᵐ x : ℝ, |x| ≠ R := by
      filter_upwards [(countable_singleton R).ae_notMem volume,
        (countable_singleton (-R)).ae_notMem volume] with x h3 h4 h5
      rcases eq_or_eq_neg_of_abs_eq h5 with h6 | h6
      · exact h3 h6
      · exact h4 h6
    filter_upwards [h0, h3, coeFn_smulLp ℝ m2 u] with x hx hx3 hx2
    rw [hx2]
    change m * ‖u x‖ ^ 2 ≤ (V x * θ x - s / 2 * deriv θ x) * u x * u x
    rcases lt_or_ge |x| R with h4 | h4
    · rw [hx h4]
      simp
    · rw [hθ' x (lt_of_le_of_ne h4 hx3.symm), mul_zero, sub_zero, mul_assoc, ← sq,
        Real.norm_eq_abs, sq_abs]
      gcongr
      rcases le_abs.1 h4 with h5 | h5
      · rw [hθb x h5]
        exact hbV x h5
      · rw [hθa x (le_neg.1 h5)]
        exact haV x (le_neg.1 h5)
  have h3 : ⟪w, smulLp ℝ θ m1 u⟫_ℝ ≤ ‖w‖ * ‖u‖ :=
    (real_inner_le_norm _ _).trans (by
      gcongr
      simpa using norm_smulLp_apply_le ℝ m1 (Eventually.of_forall hθ1) u)
  rcases (norm_nonneg u).eq_or_lt with h4 | h4
  · rw [← h4, mul_zero]
    exact norm_nonneg w
  · refine le_of_mul_le_mul_right ?_ h4
    rw [mul_assoc, ← sq]
    exact h2.trans (h1 ▸ h3)

/-- **The Fredholm property on the line**: the closure of `s d/dx + V`, `s ≠ 0`, is Fredholm if `V`
is continuous and bounded and `|V| ≥ m > 0` outside a bounded interval. The signs near the two ends
may be different. -/
theorem isFredholm_lineOp_of_le_abs (hs : s ≠ 0) (hV : Continuous V) {B : ℝ}
    (hB : ∀ x, |V x| ≤ B) {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hVm : ∀ x, R ≤ |x| → m ≤ |V x|) :
    ((lineOp s V).closedOp volume).IsFredholm := by
  refine (isElliptic_lineOp hs V).isFredholm_of_exterior_estimate (K' := ‖-s‖₊⁻¹) (R' := R) ?_
    (isLocallyBounded_lineOp s hV) hm
    (fun u w h h0 => mul_norm_le_lineOp_of_le_abs hV hB hm hR hVm h h0) hm fun u w h h0 => ?_
  · rw [formalAdjoint_lineOp]
    exact isElliptic_lineOp (neg_ne_zero.2 hs) V
  · rw [formalAdjoint_lineOp] at h
    exact mul_norm_le_lineOp_of_le_abs hV hB hm hR hVm h h0

/-! ### The kernel -/

private theorem contDiff_of_hasDerivAt (hV : Continuous V) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (V x) x) : ContDiff ℝ 1 Φ :=
  contDiff_one_iff_deriv.2 ⟨fun x => (hΦ x).differentiableAt, by
    rwa [show deriv Φ = V from funext fun x => (hΦ x).deriv]⟩

/-- If `Φ' = V`, then `exp (Φ / s) u` has the weak derivative `exp (Φ / s) (D u) / s`. -/
private theorem hasWeakFDeriv_exp_mul (hs : s ≠ 0) (hV : Continuous V) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (V x) x) (h : (u, w) ∈ ((lineOp s V).closedOp volume).graph) :
    HasWeakFDeriv univ (fun x => Real.exp (Φ x / s) * u x)
      (fun x => (Real.exp (Φ x / s) * (w x / s)) • ContinuousLinearMap.id ℝ ℝ) volume := by
  obtain ⟨u', h1, h2, -⟩ := (isElliptic_lineOp hs V).exists_hasWeakFDeriv
    (isLocallyBounded_lineOp s hV) h
  have hχ : ContDiff ℝ 1 fun x => Real.exp (Φ x / s) :=
    Real.contDiff_exp.comp ((contDiff_of_hasDerivAt hV hΦ).div_const s)
  refine (h1.lipschitz_smul hχ.locallyLipschitz.locallyLipschitzOn).congr_ae
    (Eventually.of_forall fun _ _ => rfl) ?_
  filter_upwards [h2] with x hx _
  have h3 : w x = s * u' x 1 + V x * u x := hx
  refine ContinuousLinearMap.ext_ring ?_
  change fderiv ℝ (fun x => Real.exp (Φ x / s)) x 1 * u x + Real.exp (Φ x / s) * u' x 1 =
    Real.exp (Φ x / s) * (w x / s) * 1
  rw [fderiv_apply_one_eq_deriv, ((hΦ x).div_const s).exp.deriv, h3]
  field_simp
  ring

/-- **The kernel of `s d/dx + V`** consists of the multiples of `exp (-Φ / s)`, where `Φ` is a
primitive of `V`, as far as they are in `L²(ℝ)`. -/
theorem mem_ker_lineOp_iff (hs : s ≠ 0) (hV : Continuous V) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (V x) x) : u ∈ ((lineOp s V).closedOp volume).ker ↔
      ∃ c : ℝ, u =ᵐ[volume] fun x => c * Real.exp (-Φ x / s) := by
  have hD := isLocallyBounded_lineOp s hV
  rw [LinearPMap.mem_ker_iff_mem_graph (T := (lineOp s V).closedOp volume)]
  constructor
  · intro hu
    obtain ⟨c, hc⟩ := (hasWeakFDeriv_exp_mul hs hV hΦ hu).exists_ae_eq_const (by
      filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx _
      rw [hx, Pi.zero_apply, zero_div, mul_zero, zero_smul]) isPreconnected_univ
    refine ⟨c, hc.mono fun x hx => ?_⟩
    have h3 : Real.exp (Φ x / s) * u x = c := hx (mem_univ x)
    dsimp only
    rw [← h3, mul_right_comm, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  · rintro ⟨c, hc⟩
    have h1 : ContDiff ℝ 1 fun x => c * Real.exp (-Φ x / s) :=
      contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_of_hasDerivAt hV hΦ).neg.div_const s))
    refine mem_graph_closedOp_of_hasWeakFDeriv hD (HasWeakFDeriv.of_contDiff h1) hc ?_
    refine (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => ?_)
    have h2 := (lineOp_apply s V (fun x => c * Real.exp (-Φ x / s)) x).symm
    have h3 : HasDerivAt (fun x => c * Real.exp (-Φ x / s))
        (c * (Real.exp (-Φ x / s) * (-V x / s))) x :=
      ((hΦ x).neg.div_const s).exp.const_mul c
    rw [h3.deriv] at h2
    refine Eq.trans ?_ h2
    rw [Pi.zero_apply]
    field_simp
    ring

theorem finrank_ker_lineOp (hs : s ≠ 0) (hV : Continuous V) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (V x) x) (h : MemLp (fun x => Real.exp (-Φ x / s)) 2 volume) :
    Module.finrank ℝ ((lineOp s V).closedOp (volume : Measure ℝ)).ker = 1 := by
  have h1 : h.toLp _ ≠ 0 := by
    intro h0
    have h2 := h.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 volume)
    have h3 : (volume : Measure ℝ) univ = 0 := by
      refine measure_mono_null (fun x _ => ?_) (ae_iff.1 h2)
      exact (Real.exp_pos _).ne'
    simp at h3
  have h2 : ((lineOp s V).closedOp (volume : Measure ℝ)).ker = ℝ ∙ h.toLp _ := by
    ext u
    rw [mem_ker_lineOp_iff hs hV hΦ, Submodule.mem_span_singleton]
    refine exists_congr fun c => ?_
    have h3 : (c • h.toLp _ : Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun x => c * Real.exp (-Φ x / s) := by
      filter_upwards [Lp.coeFn_smul c (h.toLp _), h.coeFn_toLp] with x h4 h5
      rw [h4, Pi.smul_apply, h5, smul_eq_mul]
    exact ⟨fun h => Lp.ext (h3.trans h.symm), fun h => h ▸ h3⟩
  rw [h2, finrank_span_singleton h1]

theorem ker_lineOp_eq_bot (hs : s ≠ 0) (hV : Continuous V) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (V x) x) (h : ¬MemLp (fun x => Real.exp (-Φ x / s)) 2 volume) :
    ((lineOp s V).closedOp (volume : Measure ℝ)).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
  obtain ⟨c, hc⟩ := (mem_ker_lineOp_iff hs hV hΦ).1 hu
  rcases eq_or_ne c 0 with rfl | h0
  · refine Lp.ext ?_
    filter_upwards [hc, Lp.coeFn_zero ℝ 2 volume] with x hx hx0
    rw [hx, hx0, zero_mul, Pi.zero_apply]
  · refine absurd (((Lp.memLp u).ae_eq hc).const_mul c⁻¹ |>.ae_eq ?_) h
    exact Eventually.of_forall fun x => inv_mul_cancel_left₀ h0 _

/-! ### The operator with the hyperbolic tangent -/

private theorem hasDerivAt_log_cosh (x : ℝ) :
    HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh x) x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

private theorem continuous_tanh : Continuous Real.tanh := contDiff_tanh.continuous

private theorem sq_le_sinh_sq (x : ℝ) : x ^ 2 ≤ Real.sinh x ^ 2 := by
  refine sq_le_sq.2 ?_
  rw [Real.abs_sinh]
  exact Real.self_le_sinh_iff.2 (abs_nonneg x)

private theorem memLp_exp_neg_log_cosh :
    MemLp (fun x => Real.exp (-Real.log (Real.cosh x) / 1)) 2 volume := by
  have h1 (x : ℝ) : Real.exp (-Real.log (Real.cosh x) / 1) = (Real.cosh x)⁻¹ := by
    rw [div_one, Real.exp_neg, Real.exp_log (Real.cosh_pos x)]
  simp only [h1]
  have hc : Continuous fun x => (Real.cosh x)⁻¹ :=
    Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne'
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono' (hc.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _), inv_pow]
  refine inv_anti₀ (by positivity) ?_
  rw [Real.cosh_sq, add_comm]
  exact add_le_add_left (sq_le_sinh_sq x) 1

private theorem not_memLp_exp_log_cosh :
    ¬MemLp (fun x => Real.exp (-Real.log (Real.cosh x) / -1)) 2 volume := fun h => by
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 volume := by
    refine h.mono aestronglyMeasurable_const (Eventually.of_forall fun x => ?_)
    rw [neg_div_neg_eq, div_one, Real.exp_log (Real.cosh_pos x), norm_one, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos x)]
    exact Real.one_le_cosh x
  rw [memLp_const_iff ENNReal.ofNat_ne_top] at h1
  simp at h1

private theorem half_le_abs_tanh {x : ℝ} (hx : 1 ≤ |x|) : 1 / 2 ≤ |Real.tanh x| := by
  have h1 : 1 ≤ Real.sinh x ^ 2 := by
    refine le_trans ?_ (sq_le_sinh_sq x)
    rw [← sq_abs]
    exact one_le_pow₀ hx
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_div_iff₀ two_pos (Real.cosh_pos x), one_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, Real.cosh_sq]
  linarith

theorem isFredholm_lineOp_tanh : ((lineOp 1 Real.tanh).closedOp volume).IsFredholm :=
  isFredholm_lineOp_of_le_abs one_ne_zero continuous_tanh (fun x => (Real.abs_tanh_lt_one x).le)
    (m := 1 / 2) (by norm_num) one_pos fun _ => half_le_abs_tanh

/-- **A Fredholm operator on the line whose index is not zero**: the index of `d/dx + tanh x` is
`1`. The kernel is spanned by `1 / cosh x`, the kernel of the adjoint operator is zero. -/
theorem index_lineOp_tanh : ((lineOp 1 Real.tanh).closedOp (volume : Measure ℝ)).index = 1 := by
  have hD := isLocallyBounded_lineOp 1 continuous_tanh
  rw [isFredholm_lineOp_tanh.index_eq (dense_domain_closedOp hD), adjoint_closedOp hD,
    formalAdjoint_lineOp,
    finrank_ker_lineOp one_ne_zero continuous_tanh hasDerivAt_log_cosh memLp_exp_neg_log_cosh,
    ker_lineOp_eq_bot (neg_ne_zero.2 one_ne_zero) continuous_tanh hasDerivAt_log_cosh
      not_memLp_exp_log_cosh, finrank_bot]
  norm_num

/-- **The index depends only on the potential near infinity**: the index of `d/dx + V` is `1` for
every continuous function `V` which is equal to `tanh x` outside a bounded interval. -/
theorem index_lineOp_of_eq_tanh (hV : Continuous V) {R : ℝ}
    (h : ∀ x, R ≤ ‖x‖ → V x = Real.tanh x) : ((lineOp 1 V).closedOp volume).IsFredholm ∧
      ((lineOp 1 V).closedOp (volume : Measure ℝ)).index = 1 := by
  rw [← index_lineOp_tanh]
  refine (isElliptic_lineOp one_ne_zero V).isFredholm_and_index_eq_of_potential_eq
    (K' := ‖(-1 : ℝ)‖₊⁻¹) ?_ (isLocallyBounded_lineOp 1 hV)
    (isLocallyBounded_lineOp 1 continuous_tanh) rfl (R := R) (fun x hx => ?_)
    isFredholm_lineOp_tanh
  · rw [formalAdjoint_lineOp]
    exact isElliptic_lineOp (neg_ne_zero.2 one_ne_zero) V
  · change Real.tanh x • ContinuousLinearMap.id ℝ ℝ = V x • ContinuousLinearMap.id ℝ ℝ
    rw [h x hx]

/-! ### A potential which tends to zero -/

private theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private theorem continuous_one_add_sq : Continuous fun x : ℝ => 1 + x ^ 2 := by fun_prop

private theorem hasDerivAt_log_one_add_sq (x : ℝ) :
    HasDerivAt (fun x => Real.log (1 + x ^ 2)) (2 * x / (1 + x ^ 2)) x := by
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  exact h.log (one_add_sq_pos x).ne'

private theorem continuous_two_mul_div : Continuous fun x : ℝ => 2 * x / (1 + x ^ 2) :=
  (continuous_const.mul continuous_id).div continuous_one_add_sq fun x => (one_add_sq_pos x).ne'

/-- The kernel of `d/dx + 2 x / (1 + x²)` is spanned by `1 / (1 + x²)`. -/
theorem finrank_ker_lineOp_two_mul_div : Module.finrank ℝ
    ((lineOp 1 fun x => 2 * x / (1 + x ^ 2)).closedOp (volume : Measure ℝ)).ker = 1 := by
  refine finrank_ker_lineOp one_ne_zero continuous_two_mul_div hasDerivAt_log_one_add_sq ?_
  have h1 (x : ℝ) : Real.exp (-Real.log (1 + x ^ 2) / 1) = (1 + x ^ 2)⁻¹ := by
    rw [div_one, Real.exp_neg, Real.exp_log (one_add_sq_pos x)]
  simp only [h1]
  have hc : Continuous fun x : ℝ => (1 + x ^ 2)⁻¹ :=
    continuous_one_add_sq.inv₀ fun x => (one_add_sq_pos x).ne'
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono' (hc.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h2 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have h3 : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

private theorem le_inv_sq_mul {r a : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) :
    a ≤ (r ^ 2)⁻¹ * ((1 + r ^ 2) * a) := by
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith

private theorem inv_mul_le_two_mul {r a : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) :
    r⁻¹ * ((1 + r ^ 2) * a) ≤ 2 * (r * a) := by
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha (sub_nonneg.2 (one_le_pow₀ hr : 1 ≤ r ^ 2))]

/-- Hardy's inequality for `v = (1 + x²) u`, since `v' = (1 + x²) D u`. -/
private theorem weighted_two_mul_div (u w : Lp ℝ 2 (volume : Measure ℝ))
    (h : (u, w) ∈ ((lineOp 1 fun x => 2 * x / (1 + x ^ 2)).closedOp volume).graph)
    (h0 : ∀ᵐ x, ‖x‖ < 1 → u x = 0) (h1 : ∃ R : ℝ, ∀ᵐ x, R < ‖x‖ → u x = 0) :
    ENNReal.ofReal (3 / 4) * ‖u‖ₑ ≤ eLpNorm (fun x => ‖x‖ • w x) 2 volume := by
  obtain ⟨R, hR⟩ := h1
  have hv : HasWeakFDeriv univ (fun x => (1 + x ^ 2) * u x)
      (fun x => ((1 + x ^ 2) * w x) • ContinuousLinearMap.id ℝ ℝ) volume := by
    have h2 := hasWeakFDeriv_exp_mul one_ne_zero continuous_two_mul_div hasDerivAt_log_one_add_sq h
    have h3 (x : ℝ) : Real.exp (Real.log (1 + x ^ 2) / 1) = 1 + x ^ 2 := by
      rw [div_one, Real.exp_log (one_add_sq_pos x)]
    simp only [h3] at h2
    simpa only [div_one] using h2
  -- where `u` vanishes on an open set, `D u` vanishes
  have hz {U : Set ℝ} (hU : IsOpen U) (hu : ∀ᵐ x, x ∈ U → u x = 0) :
      ∀ᵐ x, x ∈ U → w x = 0 := by
    have h2 := (hv.mono (subset_univ U) hU).unique ((HasWeakFDeriv.zero hU).congr_ae
      (hu.mono fun x hx hxU => by rw [hx hxU, mul_zero]) (Eventually.of_forall fun _ _ => rfl))
    refine h2.mono fun x hx hxU => ?_
    have h3 := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (hx hxU)
    have h4 : (1 + x ^ 2) * w x * 1 = 0 := h3
    simpa [(one_add_sq_pos x).ne'] using h4
  have hw0 := hz (isOpen_lt continuous_norm continuous_const) h0
  have hwR := hz (isOpen_lt continuous_const continuous_norm) hR
  -- functions with bounded support
  have hL (f : Lp ℝ 2 (volume : Measure ℝ)) (hf : ∀ᵐ x, R < ‖x‖ → f x = 0) :
      MemLp (fun x => (1 + x ^ 2) * f x) 2 volume := by
    refine (Lp.memLp f).of_le_mul (c := 1 + R ^ 2)
      (continuous_one_add_sq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (hf.mono fun x hx => ?_)
    rw [norm_mul, Real.norm_of_nonneg (one_add_sq_pos x).le]
    rcases le_or_gt ‖x‖ R with h2 | h2
    · have h3 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h2 2
      rw [Real.norm_eq_abs, sq_abs] at h3
      gcongr
    · rw [hx h2, norm_zero, mul_zero, mul_zero]
  have key := MemH1.hardy_weighted (a := -1) ⟨hv, hL u hR, (hL w hwR).congr_norm
    ((hL w hwR).aestronglyMeasurable.smul_const _) (Eventually.of_forall fun x => by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one])⟩ one_pos
    (h0.mono fun x hx h2 => by rw [hx h2, mul_zero]) (Or.inl (by norm_num))
  have hsq (x : ℝ) : ‖x‖ ^ 2 = x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have k1 : ‖u‖ₑ ≤ eLpNorm (fun x => ‖x‖ ^ ((-1 : ℝ) - 1) • ((1 + x ^ 2) * u x)) 2 volume := by
    rw [Lp.eNorm_def]
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable u) (h0.mono fun x hx => ?_)
    rcases lt_or_ge ‖x‖ 1 with h2 | h2
    · rw [hx h2, norm_zero]
      positivity
    rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg x),
      Real.rpow_natCast, norm_smul, norm_mul, norm_inv, norm_pow, norm_norm,
      Real.norm_of_nonneg (one_add_sq_pos x).le, ← hsq x]
    exact le_inv_sq_mul h2 (norm_nonneg (u x))
  have hn : AEStronglyMeasurable (fun x : ℝ => ‖x‖ ^ (-1 : ℝ)) volume :=
    ((measurable_norm (α := ℝ)).pow_const (-1 : ℝ)).aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (fun x => ‖x‖ ^ (-1 : ℝ) • ((1 + x ^ 2) * w x) • ContinuousLinearMap.id ℝ ℝ) volume :=
    hn.smul ((hL w hwR).aestronglyMeasurable.smul_const _)
  have k2 : eLpNorm (fun x => ‖x‖ ^ (-1 : ℝ) • ((1 + x ^ 2) * w x) • ContinuousLinearMap.id ℝ ℝ) 2
      volume ≤ ENNReal.ofReal 2 * eLpNorm (fun x => ‖x‖ • w x) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (hw0.mono fun x hx => ?_) 2
    rcases lt_or_ge ‖x‖ 1 with h2 | h2
    · rw [hx h2, mul_zero, zero_smul, smul_zero, smul_zero, norm_zero, norm_zero, mul_zero]
    rw [Real.rpow_neg_one, norm_smul, norm_smul, norm_smul, norm_mul, ContinuousLinearMap.norm_id,
      mul_one, norm_inv, norm_norm, Real.norm_of_nonneg (one_add_sq_pos x).le, ← hsq x]
    exact inv_mul_le_two_mul h2 (norm_nonneg (w x))
  have h4 : (2 * 2 : ℝ≥0∞) = 4 := by norm_num
  have k3 : ENNReal.ofReal 3 * ‖u‖ₑ ≤
      ENNReal.ofReal 4 * eLpNorm (fun x => ‖x‖ • w x) 2 volume := by
    have h2 : |(Module.finrank ℝ ℝ : ℝ) + 2 * -1 - 2| = 3 := by
      rw [Module.finrank_self]
      norm_num
    rw [h2] at key
    refine (mul_le_mul_right k1 _).trans (key.trans ((mul_le_mul_right k2 _).trans_eq ?_))
    rw [← mul_assoc, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, h4]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_eq_inv_mul, mul_assoc]
  exact (ENNReal.inv_mul_le_iff (by simp) ENNReal.ofReal_ne_top).2 k3

example : FiniteDimensional ℝ
    ((lineOp 1 fun x => 2 * x / (1 + x ^ 2)).closedOp (volume : Measure ℝ)).ker :=
  (isElliptic_lineOp one_ne_zero _).finiteDimensional_ker_of_weighted_exterior_estimate
    (isLocallyBounded_lineOp 1 continuous_two_mul_div) (c := 3 / 4) (by norm_num) one_pos
    weighted_two_mul_div

/-- **An estimate with a weight**: for `D = d/dx + 2 x / (1 + x²)` on the line we have
`‖u‖ ≤ C ‖(1 + |x|) D u‖` on the orthogonal complement of the kernel, which has the dimension one.
Without the weight there is no such estimate, since the potential tends to zero at infinity. -/
theorem exists_eNorm_le_of_lineOp_two_mul_div : ∃ C : ℝ≥0, ∀ u w : Lp ℝ 2 (volume : Measure ℝ),
    (u, w) ∈ ((lineOp 1 fun x => 2 * x / (1 + x ^ 2)).closedOp volume).graph →
      u ∈ ((lineOp 1 fun x => 2 * x / (1 + x ^ 2)).closedOp volume).kerᗮ →
        ‖u‖ₑ ≤ C * eLpNorm (fun x => (1 + ‖x‖) • w x) 2 volume :=
  (isElliptic_lineOp one_ne_zero _).exists_eNorm_le_of_weighted_exterior_estimate
    (isLocallyBounded_lineOp 1 continuous_two_mul_div) (c := 3 / 4) (by norm_num) one_pos
    weighted_two_mul_div

/-! ### Compactness on the line -/

/-- The elements of the domain of `d/dx` have a weak derivative in `L²`. -/
private theorem exists_hasWeakFDeriv_lineOp (h : (u, w) ∈ ((lineOp 1 0).closedOp volume).graph) :
    ∃ u', HasWeakFDeriv univ u u' volume ∧ eLpNorm u' 2 volume = ‖w‖ₑ := by
  obtain ⟨u', hu', hw, -⟩ := (isElliptic_lineOp one_ne_zero 0).exists_hasWeakFDeriv
    (isLocallyBounded_lineOp 1 continuous_const) h
  refine ⟨u', hu', ?_⟩
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_norm_ae
    (locallyIntegrableOn_univ.1 hu'.locallyIntegrableOn_deriv).aestronglyMeasurable
    (Lp.aestronglyMeasurable w) (hw.mono fun x hx => ?_)
  have h1 : (lineOp 1 0).applyWith u u' x = u' x 1 := by
    change 1 * u' x 1 + 0 * u x = u' x 1
    ring
  rw [hx, h1]
  refine le_antisymm ((u' x).opNorm_le_bound (norm_nonneg _) fun y => ?_) ?_
  · conv_lhs => rw [← mul_one y, ← smul_eq_mul, map_smul, norm_smul, mul_comm]
  · simpa using (u' x).le_opNorm 1

private theorem tendsto_sq_cocompact : Tendsto (fun x : ℝ => x ^ 2) (cocompact ℝ) atTop := by
  have h1 : Tendsto (fun x : ℝ => ‖x‖ ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  simpa using h1

variable {u w : ℕ → Lp ℝ 2 (volume : Measure ℝ)} {C : ℝ}

/-- A sequence for which `∫ |u|²`, `∫ |u'|²` and `∫ x² |u|²` are bounded has a convergent
subsequence in `L²(ℝ)`. -/
theorem exists_subseq_of_lintegral_sq_le
    (h : ∀ k, (u k, w k) ∈ ((lineOp 1 0).closedOp volume).graph) (hu : ∀ k, ‖u k‖ ≤ C)
    (hw : ∀ k, ‖w k‖ ≤ C) {M : ℝ≥0} (hM : ∀ k, ∫⁻ x, ENNReal.ofReal (x ^ 2) * ‖u k x‖ₑ ^ 2 ≤ M) :
    ∃ (u₀ : Lp ℝ 2 volume) (n : ℕ → ℕ), StrictMono n ∧ Tendsto (fun k => u (n k)) atTop (𝓝 u₀) := by
  obtain ⟨u₀, -, n, hn, -, h1, -⟩ := (isElliptic_lineOp one_ne_zero 0).exists_subseq_of_tight
    (isLocallyBounded_lineOp 1 continuous_const) h hu hw
    (tightL2_of_lintegral_le tendsto_sq_cocompact M (Eventually.of_forall hM))
  exact ⟨u₀, n, hn, h1⟩

/-- If `∫ |u'|²` and `∫ x² |u|²` are bounded, then weak convergence implies convergence in the
norm. -/
theorem tendsto_of_lintegral_sq_le
    (h : ∀ k, (u k, w k) ∈ ((lineOp 1 0).closedOp volume).graph) (hw : ∀ k, ‖w k‖ ≤ C) {M : ℝ≥0}
    (hM : ∀ k, ∫⁻ x, ENNReal.ofReal (x ^ 2) * ‖u k x‖ₑ ^ 2 ≤ M) {u₀ : Lp ℝ 2 volume}
    (h₀ : ∀ y, Tendsto (fun k => ⟪y, u k⟫_ℝ) atTop (𝓝 ⟪y, u₀⟫_ℝ)) : Tendsto u atTop (𝓝 u₀) := by
  choose u' hu' hnorm using fun k => exists_hasWeakFDeriv_lineOp (h k)
  refine tendsto_of_weaklyTendsto_of_tight hu' (fun K _ => ⟨C.toNNReal, fun k => ?_⟩) h₀
    (tightL2_of_lintegral_le tendsto_sq_cocompact M (Eventually.of_forall hM))
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((hnorm k).trans_le ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hw k)

/-- **Separation of scales on the line.** Without a condition at infinity, a part of the mass can
escape. If `∫ |u|²` and `∫ |u'|²` are bounded, then for a subsequence the parts inside `(-R j, R j)`
converge in `L²(ℝ)`, and there is little mass between `R j` and `j R j`. -/
theorem exists_subseq_separation_of_deriv
    (h : ∀ k, (u k, w k) ∈ ((lineOp 1 0).closedOp volume).graph) (hu : ∀ k, ‖u k‖ ≤ C)
    (hw : ∀ k, ‖w k‖ ≤ C) : ∃ (u₀ : Lp ℝ 2 volume) (n : ℕ → ℕ) (R : ℕ → ℝ), StrictMono n ∧
      (∀ j, j ≤ R j) ∧
      Tendsto (fun j => eLpNorm (u (n j)) 2 (volume.restrict {x | R j ≤ ‖x‖ ∧ ‖x‖ < j * R j}))
        atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm ((ball (0 : ℝ) (R j)).indicator (u (n j)) - (u₀ : ℝ → ℝ)) 2 volume)
        atTop (𝓝 0) := by
  choose u' hu' hnorm using fun k => exists_hasWeakFDeriv_lineOp (h k)
  obtain ⟨u₀, n, hn, -, -, h1⟩ := exists_subseq_tendsto_eLpNorm_restrict (𝕜 := ℝ) isOpen_univ hu'
    (fun K _ _ => ⟨C.toNNReal, fun k => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((hnorm k).trans_le (by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hw k)))⟩) hu
  obtain ⟨m, R, hm, hR, h2, h3⟩ := exists_subseq_separation (fun k => hu (n k)) fun r =>
    h1 _ (subset_univ _) (isCompact_closedBall 0 r)
  exact ⟨u₀, n ∘ m, R, hn.comp hm, hR, h2, h3⟩

end FirstOrder
