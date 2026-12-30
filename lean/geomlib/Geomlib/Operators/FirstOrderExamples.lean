/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.ExteriorEstimate
import Geomlib.Operators.Fibrewise
import Geomlib.Operators.FirstOrderSymmetry
import Geomlib.Operators.HarmonicExample

/-!
# Examples for operators of first order

Applications of the general theorems on differential operators of first order, each in a case for
which the theorem was made. They show that the hypotheses can be satisfied.

## Main statements

* `FirstOrder.index_oscillator_of_pos`: the index of `s d/dx + x` for `s > 0`, by the invariance of
  the index along continuous families.
* `FirstOrder.hasCore_even_oscillator`: a core of even functions.
* `FirstOrder.count_closedOp_le_ball_add_compl`: the number of eigenvalues is estimated by an
  operator inside a ball and one outside a ball.
* `FirstOrder.isFredholm_lineOp`, `FirstOrder.index_lineOp_of_eq_const`: the operator `d/dx + V` on
  the line, where `V` is constant and not zero outside an interval, is Fredholm with the index `0`.
* `FirstOrder.exists_norm_sub_tensorRight_le_oscillator`: functions of two variables near the ground
  state of the oscillator in the second variable.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

namespace FirstOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The index along a family -/

/-- The derivative is bounded relatively to `s d/dx + x`. -/
private theorem eLpNorm_deriv_le_oscillator {s : ℝ} (hs : 0 < s) {φ : ℝ → 𝕜} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : eLpNorm (deriv φ) 2 volume ≤
      ENNReal.ofReal (s⁻¹ * (√s + 1)) *
        (eLpNorm φ 2 volume + eLpNorm ((oscillator 𝕜 s).apply φ) 2 volume) := by
  have m1 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have m2 : MemLp ((oscillator 𝕜 s).apply φ) 2 volume :=
    (isLocallyBounded_oscillator s).memLp_apply (hφ.of_le (by simp)) hφc 2
  have m3 : MemLp (deriv φ) 2 volume :=
    (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hφc.deriv
  have h1 := integral_norm_sq_oscillator hs.ne' hφ hφc
  rw [m1.integral_norm_sq_eq, m2.integral_norm_sq_eq, m3.integral_norm_sq_eq] at h1
  have h2 : 0 ≤ ∫ x, x ^ 2 * ‖φ x‖ ^ 2 := integral_nonneg fun x => by positivity
  rw [← ENNReal.ofReal_toReal m1.eLpNorm_ne_top, ← ENNReal.ofReal_toReal m2.eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal m3.eLpNorm_ne_top, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := (eLpNorm φ 2 volume).toReal
  set b := (eLpNorm ((oscillator 𝕜 s).apply φ) 2 volume).toReal
  set d := (eLpNorm (deriv φ) 2 volume).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hs]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h3 : √s ^ 2 = s := Real.sq_sqrt hs.le
  have h4 : 0 ≤ √s := Real.sqrt_nonneg s
  calc (d * s) ^ 2 ≤ (√s * a) ^ 2 + b ^ 2 := by rw [mul_pow, mul_pow, h3]; linarith
    _ ≤ (√s * a + b) ^ 2 := by nlinarith [mul_nonneg (mul_nonneg h4 ha) hb]
    _ ≤ ((√s + 1) * (a + b)) ^ 2 := by
      gcongr
      nlinarith [mul_nonneg h4 hb]

/-- **The index of `s d/dx + x` is `1` for all `s > 0`**: it does not depend on `s`. -/
theorem index_oscillator_of_pos {s : ℝ} (hs : 0 < s) :
    ((oscillator 𝕜 s).closedOp (volume : Measure ℝ)).index = 1 := by
  have : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  rw [← index_oscillator (𝕜 := 𝕜)]
  refine index_closedOp_eq (D := fun t : Ioi (0 : ℝ) => oscillator 𝕜 t.1)
    (fun t => isLocallyBounded_oscillator _) (fun t => isFredholm_oscillator t.2.ne')
    (ε := fun t₀ t => |t.1 - t₀.1| * (t₀.1⁻¹ * (√t₀.1 + 1)))
    (fun t₀ t => mul_nonneg (abs_nonneg _)
      (mul_nonneg (inv_nonneg.2 (le_of_lt t₀.2)) (by positivity))) (fun t₀ => ?_)
    (fun t₀ => Eventually.of_forall fun t φ hφ hφc => ?_) ⟨s, hs⟩ ⟨1, mem_Ioi.2 one_pos⟩
  · refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
  · have h1 : (oscillator 𝕜 t.1).apply φ - (oscillator 𝕜 t₀.1).apply φ =
        ((t.1 - t₀.1 : ℝ) : 𝕜) • deriv φ := by
      funext x
      rw [Pi.sub_apply, oscillator_apply, oscillator_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [h1, eLpNorm_const_smul _ _ _ _, ← ofReal_norm, RCLike.norm_ofReal,
      ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    gcongr
    exact eLpNorm_deriv_le_oscillator t₀.2 hφ hφc

/-! ### Even functions -/

variable (𝕜) in
/-- The group `{1, -1}` acts on a normed space by multiplication. -/
noncomputable def signAction (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ℤˣ →* (E ≃ₗᵢ[𝕜] E) :=
  MonoidHom.mk' (fun g => ⟨DistribMulAction.toLinearEquiv 𝕜 E g, fun v => by
    obtain rfl | rfl := Int.units_eq_one_or g <;> simp⟩) fun g h => by
      ext v
      exact mul_smul g h v

theorem signAction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (g : ℤˣ) (v : E) :
    signAction 𝕜 E g v = g • v := rfl

/-- The operator `s d/dx + x` maps even functions to odd functions. -/
theorem isEquivariant_oscillator (s : ℝ) (g : ℤˣ) :
    IsEquivariant (oscillator 𝕜 s) (oscillator 𝕜 s) (signAction ℝ ℝ g).toContinuousLinearEquiv
      ((1 : ℤˣ →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) g) (signAction 𝕜 𝕜 g) := by
  obtain rfl | rfl := Int.units_eq_one_or g
  · simp only [map_one]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · refine ⟨fun ξ a => ?_, fun x a => ?_⟩
    · have h1 : (ξ ∘L ((signAction ℝ ℝ (-1)).toContinuousLinearEquiv.symm : ℝ →L[ℝ] ℝ)) = -ξ := by
        refine ContinuousLinearMap.ext_ring ?_
        change ξ ((-1 : ℤˣ)⁻¹ • 1) = -ξ 1
        simp
      rw [h1, signAction_apply, symbolAt_oscillator, symbolAt_oscillator]
      change ((s * -ξ 1 : ℝ) : 𝕜) * a = (-1 : ℤˣ) • (((s * ξ 1 : ℝ) : 𝕜) * a)
      rw [Units.neg_smul, one_smul]
      push_cast
      ring
    · change (((-1 : ℤˣ) • x : ℝ) : 𝕜) * a = (-1 : ℤˣ) • ((x : 𝕜) * a)
      rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul]
      push_cast
      ring

/-- **A core of even functions**: the even smooth functions with compact support are a core of the
part of `s d/dx + x` which maps even functions to odd functions. -/
theorem hasCore_even_oscillator (s : ℝ) :
    (((oscillator 𝕜 s).closedOp volume).part (invariants volume (signAction ℝ ℝ) 1)
      (invariants volume (signAction ℝ ℝ) (signAction 𝕜 𝕜))).HasCore
        (((oscillator 𝕜 s).testOp volume).domain.comap
          (invariants volume (signAction ℝ ℝ) (1 : ℤˣ →* (𝕜 ≃ₗᵢ[𝕜] 𝕜))).subtype) :=
  hasCore_invariants (isLocallyBounded_oscillator s) continuous_of_discreteTopology
    continuous_of_discreteTopology (isEquivariant_oscillator s)

/-- The continuous functions which represent an element of the domain of this part are even. -/
example {u : Lp 𝕜 2 (volume : Measure ℝ)}
    (hu : u ∈ invariants volume (signAction ℝ ℝ) (1 : ℤˣ →* (𝕜 ≃ₗᵢ[𝕜] 𝕜))) {φ : ℝ → 𝕜}
    (hφ : Continuous φ) (h : u =ᵐ[volume] φ) (x : ℝ) : φ (-x) = φ x := by
  have h1 := eq_of_mem_invariants hu hφ h (-1) x
  rw [show signAction ℝ ℝ (-1 : ℤˣ)⁻¹ x = -x by simp [signAction_apply]] at h1
  exact h1

/-! ### Counting with a ball and its complement -/

/-- **Localised counting with a ball.** Let the potential of `D₀` agree with that of `D` in the ball
of radius `R` and the potential of `D₁` outside the ball of radius `r < R`. Then the number of
eigenvalues of `D† D` below `Λ` is at most the sum of the numbers for `D₀` and `D₁` below
`Λ + (‖σ‖ π / (2 (R - r)))²`. -/
theorem count_closedOp_le_ball_add_compl {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]
    [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
    [CompleteSpace F'] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {D D₀ D₁ : FirstOrder 𝕜 E F F'} (hD : D.IsLocallyBounded μ) (h₀ : D₀.IsLocallyBounded μ)
    (h₁ : D₁.IsLocallyBounded μ) (hs₀ : D₀.symbol = D.symbol) (hs₁ : D₁.symbol = D.symbol) {r R : ℝ}
    (hr : r < R) (hV₀ : ∀ x, ‖x‖ < R → D₀.potential x = D.potential x)
    (hV₁ : ∀ x, r < ‖x‖ → D₁.potential x = D.potential x) (Λ : ℝ) :
    (D.closedOp μ).count Λ ≤
      (D₀.closedOp μ).count (Λ + (‖D.symbol‖ * (Real.pi / (2 * (R - r)))) ^ 2) +
        (D₁.closedOp μ).count (Λ + (‖D.symbol‖ * (Real.pi / (2 * (R - r)))) ^ 2) := by
  set θ : E → ℝ := RadialPartition.linear r R
  have hθ := RadialPartition.lipschitzWith_linear (E := E) hr
  have hπ : 0 < Real.pi / (2 * (R - r)) := by
    have := sub_pos.2 hr
    positivity
  have h1 := count_closedOp_le_sum hD (RadialPartition.isQuadraticPartition_pair θ)
    (Eventually.of_forall mem_univ) (fun j => ⟨_, RadialPartition.lipschitzWith_pair hθ j⟩)
    (D' := ![D₀, D₁]) (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (Fin.forall_fin_two.2 ⟨hs₀, hs₁⟩)
    (Fin.forall_fin_two.2 ⟨fun x hx => hV₀ x ?_, fun x hx => hV₁ x ?_⟩)
    (C := (‖D.symbol‖ * (Real.pi / (2 * (R - r)))) ^ 2) (Eventually.of_forall fun x v => ?_) Λ
  · rwa [Fin.sum_univ_two] at h1
  · by_contra! h2
    refine hx ?_
    change Real.cos (RadialPartition.linear r R x) = 0
    rw [RadialPartition.linear_of_ge hr h2, Real.cos_pi_div_two]
  · by_contra! h2
    refine hx ?_
    change Real.sin (RadialPartition.linear r R x) = 0
    rw [RadialPartition.linear_of_le hr h2, Real.sin_zero]
  · have h2 := RadialPartition.sum_norm_sq_fderiv_pair_le_of_lipschitz hθ x
    rw [Real.coe_toNNReal _ hπ.le] at h2
    have h3 (ξ : E →L[ℝ] ℝ) : ‖D.symbolAt ξ v‖ ≤ ‖D.symbol‖ * ‖ξ‖ * ‖v‖ := by
      rw [symbolAt_apply, mul_assoc, ← ContinuousLinearMap.norm_smulRight_apply]
      exact D.symbol.le_opNorm _
    calc _ ≤ ∑ j, (‖D.symbol‖ * ‖fderiv ℝ (RadialPartition.pair θ j) x‖ * ‖v‖) ^ 2 := by
          gcongr
          exact h3 _
      _ = ‖D.symbol‖ ^ 2 * (∑ j, ‖fderiv ℝ (RadialPartition.pair θ j) x‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
          rw [mul_pow]
          gcongr

/-! ### Operators on the line with a potential -/

/-- The operator `s d/dx + V` on the line. -/
noncomputable def lineOp (s : ℝ) (V : ℝ → ℝ) : FirstOrder ℝ ℝ ℝ ℝ where
  symbol := s • evalAt ℝ ℝ ℝ 1
  potential x := V x • ContinuousLinearMap.id ℝ ℝ

theorem lineOp_apply (s : ℝ) (V φ : ℝ → ℝ) (x : ℝ) :
    (lineOp s V).apply φ x = s * deriv φ x + V x * φ x := rfl

theorem symbolAt_lineOp (s : ℝ) (V : ℝ → ℝ) (ξ : ℝ →L[ℝ] ℝ) :
    (lineOp s V).symbolAt ξ = (s * ξ 1) • ContinuousLinearMap.id ℝ ℝ :=
  ContinuousLinearMap.ext fun a => (mul_assoc s (ξ 1) a).symm

theorem isLocallyBounded_lineOp (s : ℝ) {V : ℝ → ℝ} (hV : Continuous V) :
    (lineOp s V).IsLocallyBounded volume :=
  .of_continuous _ (hV.smul continuous_const)

theorem formalAdjoint_lineOp (s : ℝ) (V : ℝ → ℝ) :
    (lineOp s V).formalAdjoint = lineOp (-s) V := by
  refine ext_symbolAt (fun ξ => ?_) (funext fun x => ?_)
  · rw [symbolAt_formalAdjoint, symbolAt_lineOp, symbolAt_lineOp, map_smulₛₗ,
      ContinuousLinearMap.adjoint_id, neg_mul, neg_smul]
    rfl
  · change ContinuousLinearMap.adjoint (V x • ContinuousLinearMap.id ℝ ℝ) = _
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id]
    rfl

private theorem norm_eq_norm_apply_one (T : ℝ →L[ℝ] ℝ) : ‖T‖ = ‖T 1‖ := by
  refine le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun y => ?_) (by simpa using T.le_opNorm 1)
  rw [show T y = y * T 1 by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one], norm_mul,
    mul_comm]

theorem isElliptic_lineOp {s : ℝ} (hs : s ≠ 0) (V : ℝ → ℝ) :
    (lineOp s V).IsElliptic ‖s‖₊⁻¹ (volume : Measure ℝ) :=
  .of_pointwise fun T => by
    change ‖T‖ ≤ ‖s‖⁻¹ * ‖s * T 1‖
    rw [norm_eq_norm_apply_one, norm_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hs)]

/-- `‖s u' + m u‖ ≥ |m| ‖u‖` for constant `m`. -/
theorem abs_mul_norm_le_lineOp (s m : ℝ) {u w : Lp ℝ 2 (volume : Measure ℝ)}
    (h : (u, w) ∈ ((lineOp s fun _ => m).closedOp volume).graph) : |m| * ‖u‖ ≤ ‖w‖ := by
  refine closedOp_induction (P := fun v w => |m| * ‖v‖ ≤ ‖w‖)
    (isLocallyBounded_lineOp s continuous_const) (isClosed_le (by fun_prop) (by fun_prop))
    (fun u z φ hφ hφc h1 h2 => ?_) h
  have i1 : Integrable fun x => φ x ^ 2 := (hφ.continuous.pow 2).integrable_of_hasCompactSupport
    (hφc.mono fun x hx h0 => hx (by simp [h0]))
  have i2 : Integrable fun x => 2 * s * m * (deriv φ x * φ x) :=
    ((hφ.continuous_deriv (by simp)).mul hφ.continuous).integrable_of_hasCompactSupport
      (hφc.mono fun x hx h0 => hx (by simp [h0])) |>.const_mul _
  -- the mixed term is a derivative
  have h3 : ∫ x, deriv φ x * φ x = 0 := by
    have hd (x : ℝ) : HasDerivAt φ (deriv φ x) x := (hφ.differentiable (by simp) x).hasDerivAt
    have i3 : Integrable fun x => deriv φ x * φ x :=
      ((hφ.continuous_deriv (by simp)).mul hφ.continuous).integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 => hx (by simp [h0]))
    have h4 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (v := φ) (fun x _ => hd x)
      (fun x _ => hd x) (i3.congr (.of_forall fun x => mul_comm _ _)) i3
      ((hφ.continuous.pow 2).integrable_of_hasCompactSupport
        (hφc.mono fun x hx h0 => hx (by simp [h0])) |>.congr (.of_forall fun x => sq (φ x)))
    simp only [mul_comm (φ _)] at h4
    linarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, sq_abs, ← Lp.integral_norm_sq_eq, ← Lp.integral_norm_sq_eq,
    integral_congr_ae (h1.mono fun x hx => congrArg (‖·‖ ^ 2) hx),
    integral_congr_ae (h2.mono fun x hx => congrArg (‖·‖ ^ 2) hx), ← integral_const_mul]
  have h5 : ∫ x, m ^ 2 * ‖φ x‖ ^ 2 =
      ∫ x, (m ^ 2 * φ x ^ 2 + 2 * s * m * (deriv φ x * φ x)) := by
    rw [integral_add (i1.const_mul _) i2, integral_const_mul (2 * s * m), h3, mul_zero, add_zero]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [h5]
  refine integral_mono ((i1.const_mul _).add i2) ?_ fun x => ?_
  · exact ((isLocallyBounded_lineOp s continuous_const).memLp_apply (hφ.of_le (by simp)) hφc
      2).integrable_norm_pow two_ne_zero
  · dsimp only
    rw [lineOp_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (s * deriv φ x)]

private theorem isFredholm_and_index_lineOp {V : ℝ → ℝ} (hV : Continuous V) {m R : ℝ} (hm : m ≠ 0)
    (h : ∀ x, R ≤ ‖x‖ → V x = m) : ((lineOp 1 V).closedOp volume).IsFredholm ∧
      ((lineOp 1 V).closedOp volume).index = 0 := by
  have h1 (W : ℝ → ℝ) : (lineOp 1 W).formalAdjoint.IsElliptic ‖(-1 : ℝ)‖₊⁻¹ volume := by
    rw [formalAdjoint_lineOp]
    exact isElliptic_lineOp (neg_ne_zero.2 one_ne_zero) W
  have h2 := isLocallyBounded_lineOp 1 (continuous_const (y := m))
  have h3 (s : ℝ) : ((lineOp s fun _ => m).closedOp (volume : Measure ℝ)).ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have h4 := abs_mul_norm_le_lineOp s m (LinearPMap.mem_ker_iff_mem_graph.1 hu)
    rw [norm_zero] at h4
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h4 (abs_pos.2 hm))
  have h5 : ((lineOp 1 fun _ => m).closedOp (volume : Measure ℝ)).IsFredholm := by
    refine (isElliptic_lineOp one_ne_zero _).isFredholm_of_exterior_estimate (h1 _) h2 (R := 0)
      (abs_pos.2 hm) (fun u w h _ => abs_mul_norm_le_lineOp 1 m h) (R' := 0) (abs_pos.2 hm)
      fun u w h _ => ?_
    rw [formalAdjoint_lineOp] at h
    exact abs_mul_norm_le_lineOp (-1) m h
  have h6 := (isElliptic_lineOp one_ne_zero V).isFredholm_and_index_eq_of_potential_eq (h1 V)
    (isLocallyBounded_lineOp 1 hV) h2 rfl (R := R) (fun x hx => by
      change m • ContinuousLinearMap.id ℝ ℝ = V x • ContinuousLinearMap.id ℝ ℝ
      rw [h x hx]) h5
  refine ⟨h6.1, h6.2.trans ?_⟩
  rw [h5.index_eq (dense_domain_closedOp h2), adjoint_closedOp h2, formalAdjoint_lineOp, h3, h3]
  simp

/-- **An operator with continuous spectrum which is Fredholm**: `d/dx + V` on the line, where the
continuous function `V` is equal to a constant `m ≠ 0` outside a bounded interval. The embedding of
the domain is not compact. -/
theorem isFredholm_lineOp {V : ℝ → ℝ} (hV : Continuous V) {m R : ℝ} (hm : m ≠ 0)
    (h : ∀ x, R ≤ ‖x‖ → V x = m) : ((lineOp 1 V).closedOp volume).IsFredholm :=
  (isFredholm_and_index_lineOp hV hm h).1

/-- The operator `d/dx + V` has the index zero if `V` has the same constant value `m ≠ 0` near both
ends of the line. For different signs near the two ends see `FirstOrder.index_lineOp_of_eq_tanh`. -/
theorem index_lineOp_of_eq_const {V : ℝ → ℝ} (hV : Continuous V) {m R : ℝ} (hm : m ≠ 0)
    (h : ∀ x, R ≤ ‖x‖ → V x = m) : ((lineOp 1 V).closedOp volume).index = 0 :=
  (isFredholm_and_index_lineOp hV hm h).2

/-! ### The ground state in one of two variables -/

/-- **Functions near the ground state** of the oscillator `d/dy + y` in the second variable: there
is a unit vector `g` such that every function `u` on a measure space `X` with values in the domain
of the oscillator is at a distance of at most `‖D u‖ / √2` from the function `f(x) g(y)`, where
`f x = ⟪g, u x⟫`. -/
theorem exists_norm_sub_tensorRight_le_oscillator {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ∃ g : Lp 𝕜 2 (volume : Measure ℝ), ‖g‖ = 1 ∧
      ∀ u : (((oscillator 𝕜 1).closedOp volume).fibrewise μ).domain,
        √2 * ‖(u : Lp (Lp 𝕜 2 (volume : Measure ℝ)) 2 μ) -
          Lp.tensorRight 𝕜 μ g ((innerSL 𝕜 g).compLpL 2 μ u.1)‖ ≤
            ‖((oscillator 𝕜 1).closedOp volume).fibrewise μ u‖ := by
  obtain ⟨g₀, h1, h2⟩ := finrank_eq_one_iff'.1 (finrank_ker_oscillator (𝕜 := 𝕜))
  have h3 : ‖(g₀ : Lp 𝕜 2 (volume : Measure ℝ))‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun h => h1 (Subtype.ext h)
  have h4 : ((‖(g₀ : Lp 𝕜 2 (volume : Measure ℝ))‖ : ℝ) : 𝕜)⁻¹ ≠ 0 :=
    inv_ne_zero (RCLike.ofReal_ne_zero.2 h3)
  refine ⟨((‖(g₀ : Lp 𝕜 2 (volume : Measure ℝ))‖ : ℝ) : 𝕜)⁻¹ • g₀.1, ?_, fun u => ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ h3]
  · refine LinearPMap.norm_sub_tensorRight_le ?_ ?_ (Real.sqrt_pos.2 two_pos)
      sqrt_two_mul_norm_le_oscillator u
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ h3]
    · rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h4)]
      refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 g₀.2)
      obtain ⟨c, hc⟩ := h2 ⟨v, hv⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

/-- Local control modulo the kernel, for the oscillator. -/
example (M : ℝ) {η : ℝ} (hη : 0 < η)
    [((oscillator 𝕜 1).closedOp volume).ker.HasOrthogonalProjection] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u w : Lp 𝕜 2 (volume : Measure ℝ),
      (u, w) ∈ ((oscillator 𝕜 1).closedOp volume).graph →
        (eLpNorm (u - ((oscillator 𝕜 1).closedOp volume).ker.starProjection u :
          Lp 𝕜 2 (volume : Measure ℝ)) 2 (volume.restrict (closedBall 0 M))).toReal ≤
            η * ‖u‖ + C * ‖w‖ :=
  (isDiracType_oscillator one_ne_zero).isElliptic.exists_eLpNorm_restrict_sub_starProjection_le
    (isLocallyBounded_oscillator 1) M hη

end FirstOrder
