/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DiracType
import Geomlib.Operators.Fredholm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Example: the operator `d/dx + x` on the line

The operator `D = d/dx + x` on `L²(ℝ)` is the first example of a differential operator with a
non-zero index. Its adjoint is `-d/dx + x`. For functions with compact support
`‖D φ‖² = ‖φ'‖² + ‖x φ‖² - ‖φ‖²` and `‖D† φ‖² = ‖D φ‖² + 2 ‖φ‖²`. So both operators have compact
embedding, the kernel of the adjoint is zero, the kernel of `D` is spanned by `exp (-x² / 2)`, and
the index is `1`. The square root of the next spectral value of `D† D` is `√2`.

We treat both signs at once: `FirstOrder.oscillator 𝕜 s` is the operator `s d/dx + x`.

## Main statements

* `FirstOrder.integral_norm_sq_oscillator`: the formula for `‖D φ‖²`.
* `FirstOrder.hasCompactEmbedding_oscillator`, `FirstOrder.isFredholm_oscillator`.
* `FirstOrder.mem_ker_oscillator_iff`, `FirstOrder.ker_oscillator_neg_one`.
* `FirstOrder.index_oscillator`: the index is `1`.
* `FirstOrder.sqrt_two_mul_norm_le_oscillator`, `FirstOrder.count_oscillator`: the spectral gap.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace LinearPMap
open ContinuousLinearMap (adjoint)

variable {𝕜 : Type*} [RCLike 𝕜]

namespace FirstOrder

variable (𝕜) in
/-- The operator `s d/dx + x` on the line. -/
noncomputable def oscillator (s : ℝ) : FirstOrder 𝕜 ℝ 𝕜 𝕜 where
  symbol := (s : 𝕜) • evalAt 𝕜 ℝ 𝕜 1
  potential x := (x : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜

theorem oscillator_apply (s : ℝ) (φ : ℝ → 𝕜) (x : ℝ) :
    (oscillator 𝕜 s).apply φ x = s * deriv φ x + x * φ x := rfl

theorem symbolAt_oscillator (s : ℝ) (ξ : ℝ →L[ℝ] ℝ) :
    (oscillator 𝕜 s).symbolAt ξ = ((s * ξ 1 : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜 := by
  refine ContinuousLinearMap.ext fun a => ?_
  change (s : 𝕜) * (ξ 1 • a) = ((s * ξ 1 : ℝ) : 𝕜) * a
  rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul, mul_assoc]

theorem symbolVec_oscillator (s v : ℝ) :
    (oscillator 𝕜 s).symbolVec v = ((s * v : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜 := by
  rw [symbolVec, symbolAt_oscillator]
  simp

private theorem adjoint_smul_id (r : ℝ) :
    adjoint ((r : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜) = (r : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜 := by
  rw [map_smulₛₗ, RCLike.conj_ofReal, ContinuousLinearMap.adjoint_id]

theorem formalAdjoint_oscillator (s : ℝ) :
    (oscillator 𝕜 s).formalAdjoint = oscillator 𝕜 (-s) := by
  refine ext_symbolAt (fun ξ => ?_) (funext fun x => adjoint_smul_id x)
  rw [symbolAt_formalAdjoint, symbolAt_oscillator, symbolAt_oscillator, adjoint_smul_id, neg_mul,
    RCLike.ofReal_neg, neg_smul]

theorem isDiracType_oscillator {s : ℝ} (hs : s ≠ 0) : (oscillator 𝕜 s).IsDiracType (s ^ 2) := by
  refine ⟨by positivity, fun v w => ContinuousLinearMap.ext fun a => ?_⟩
  rw [symbolVec_oscillator, symbolVec_oscillator, adjoint_smul_id, adjoint_smul_id]
  have h1 : ⟪v, w⟫_ℝ = v * w := mul_comm _ _
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, h1]
  push_cast
  ring

variable (𝕜) in
/-- The potential `x` as a linear function with values in the linear maps. -/
private noncomputable def potentialCLM : ℝ →L[ℝ] 𝕜 →L[𝕜] 𝕜 :=
  (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).smulRight (ContinuousLinearMap.id 𝕜 𝕜)

private theorem potential_oscillator (s : ℝ) :
    (oscillator 𝕜 s).potential = potentialCLM 𝕜 := rfl

theorem contDiff_potential_oscillator (s : ℝ) : ContDiff ℝ ∞ (oscillator 𝕜 s).potential :=
  (potentialCLM 𝕜).contDiff

private theorem symbolVec_comp_potential (s v x : ℝ) :
    adjoint ((oscillator 𝕜 s).symbolVec v) ∘L (oscillator 𝕜 s).potential x =
      adjoint ((oscillator 𝕜 s).potential x) ∘L (oscillator 𝕜 s).symbolVec v := by
  rw [symbolVec_oscillator, adjoint_smul_id]
  change _ = adjoint ((x : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜) ∘L _
  rw [adjoint_smul_id]
  refine ContinuousLinearMap.ext fun a => ?_
  change ((s * v : ℝ) : 𝕜) * ((x : 𝕜) * a) = (x : 𝕜) * (((s * v : ℝ) : 𝕜) * a)
  ring

/-- The term with the derivative of the potential in the Weitzenböck formula. -/
private theorem re_inner_oscillator (s x : ℝ) (a : 𝕜) :
    RCLike.re ⟪a, ∑ i, adjoint ((oscillator 𝕜 s).symbolVec
      (OrthonormalBasis.singleton (Fin 1) ℝ i))
        (fderiv ℝ (oscillator 𝕜 s).potential x (OrthonormalBasis.singleton (Fin 1) ℝ i) a)⟫_𝕜 =
      s * ‖a‖ ^ 2 := by
  rw [potential_oscillator, ContinuousLinearMap.fderiv, Fin.sum_univ_one,
    OrthonormalBasis.singleton_apply, symbolVec_oscillator, adjoint_smul_id, mul_one]
  change RCLike.re ⟪a, (s : 𝕜) • (((1 : ℝ) : 𝕜) * a)⟫_𝕜 = _
  rw [RCLike.ofReal_one, one_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem isLocallyBounded_oscillator (s : ℝ) : (oscillator 𝕜 s).IsLocallyBounded volume :=
  IsLocallyBounded.of_continuous _ (contDiff_potential_oscillator s).continuous

/-- The formula `‖D φ‖² = s² ‖φ'‖² + ‖x φ‖² - s ‖φ‖²` for `D = s d/dx + x`. -/
theorem integral_norm_sq_oscillator {s : ℝ} (hs : s ≠ 0) {φ : ℝ → 𝕜} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, ‖(oscillator 𝕜 s).apply φ x‖ ^ 2 =
      s ^ 2 * (∫ x, ‖deriv φ x‖ ^ 2) + (∫ x, x ^ 2 * ‖φ x‖ ^ 2) - s * ∫ x, ‖φ x‖ ^ 2 := by
  have h1 := (isDiracType_oscillator (𝕜 := 𝕜) hs).integral_norm_sq_apply (μ := volume)
    (OrthonormalBasis.singleton (Fin 1) ℝ) ((contDiff_potential_oscillator s).of_le (by simp))
    (symbolVec_comp_potential s) hφ hφc
  have h2 (x : ℝ) : ‖(oscillator 𝕜 s).potential x (φ x)‖ ^ 2 = x ^ 2 * ‖φ x‖ ^ 2 := by
    change ‖(x : 𝕜) * φ x‖ ^ 2 = _
    rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  have h3 (x : ℝ) : ∑ i, ‖fderiv ℝ φ x (OrthonormalBasis.singleton (Fin 1) ℝ i)‖ ^ 2 =
      ‖deriv φ x‖ ^ 2 := by
    rw [Fin.sum_univ_one, OrthonormalBasis.singleton_apply, fderiv_apply_one_eq_deriv]
  refine h1.trans (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
  · exact congrArg _ (integral_congr_ae (Eventually.of_forall h3))
  · exact integral_congr_ae (Eventually.of_forall h2)
  · exact (integral_congr_ae (Eventually.of_forall fun x => re_inner_oscillator s x (φ x))).trans
      (integral_const_mul _ _)

theorem hasCompactEmbedding_oscillator {s : ℝ} (hs : s ≠ 0) :
    ((oscillator 𝕜 s).closedOp volume).HasCompactEmbedding := by
  have hW : Tendsto (fun x : ℝ => x ^ 2 - s) (cocompact ℝ) atTop := by
    refine tendsto_atTop_add_const_right _ _ ?_
    have h1 : Tendsto (fun x : ℝ => ‖x‖ ^ 2) (cocompact ℝ) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))
    simpa using h1
  refine (isDiracType_oscillator (𝕜 := 𝕜) hs).hasCompactEmbedding_closedOp
    (OrthonormalBasis.singleton (Fin 1) ℝ) ((contDiff_potential_oscillator s).of_le (by simp))
    (symbolVec_comp_potential s) hW fun x v => ?_
  rw [sub_mul]
  refine le_of_eq (congrArg₂ (· - ·) ?_ (re_inner_oscillator s x v).symm)
  change _ = ‖(x : 𝕜) * v‖ ^ 2
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- The inequality `√2 ‖v‖ ≤ ‖D† v‖` for `D† = -d/dx + x`. -/
theorem sqrt_two_mul_norm_le_oscillator_neg {v w : Lp 𝕜 2 (volume : Measure ℝ)}
    (h : (v, w) ∈ ((oscillator 𝕜 (-1)).closedOp volume).graph) : √2 * ‖v‖ ≤ ‖w‖ := by
  have hD := isLocallyBounded_oscillator (𝕜 := 𝕜) (-1)
  refine closedOp_induction (P := fun v w => √2 * ‖v‖ ≤ ‖w‖) hD
    (isClosed_le (by fun_prop) (by fun_prop)) (fun u z φ hφ hφc h1 h2 => ?_) h
  have h3 := integral_norm_sq_oscillator (𝕜 := 𝕜) (neg_ne_zero.2 one_ne_zero) hφ hφc
  have h4 := integral_norm_sq_oscillator (𝕜 := 𝕜) one_ne_zero hφ hφc
  have h5 : 0 ≤ ∫ x, ‖(oscillator 𝕜 1).apply φ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have h6 : ‖u‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq]
    exact integral_congr_ae (h1.mono fun x hx => by dsimp only; rw [hx])
  have h7 : ‖z‖ ^ 2 = ∫ x, ‖(oscillator 𝕜 (-1)).apply φ x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq]
    exact integral_congr_ae (h2.mono fun x hx => by dsimp only; rw [hx])
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt zero_le_two, h6, h7]
  linarith

/-- The kernel of `-d/dx + x` is zero. -/
theorem ker_oscillator_neg_one :
    ((oscillator 𝕜 (-1)).closedOp (volume : Measure ℝ)).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have h0 : (v, (0 : Lp 𝕜 2 (volume : Measure ℝ))) ∈
      ((oscillator 𝕜 (-1)).closedOp volume).graph :=
    (LinearPMap.mem_ker_iff_mem_graph (T := (oscillator 𝕜 (-1)).closedOp volume)).1 hv
  have h1 := sqrt_two_mul_norm_le_oscillator_neg h0
  rw [norm_zero] at h1
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 (by positivity))

theorem adjoint_closedOp_oscillator (s : ℝ) : ((oscillator 𝕜 s).closedOp volume).adjoint =
    (oscillator 𝕜 (-s)).closedOp volume := by
  rw [adjoint_closedOp (isLocallyBounded_oscillator s), formalAdjoint_oscillator]

theorem isFredholm_oscillator {s : ℝ} (hs : s ≠ 0) :
    ((oscillator 𝕜 s).closedOp volume).IsFredholm := by
  have h1 := isClosed_closedOp (isLocallyBounded_oscillator (𝕜 := 𝕜) s)
  refine LinearPMap.HasCompactEmbedding.isFredholm (T := (oscillator 𝕜 s).closedOp volume) h1
    (dense_domain_closedOp (isLocallyBounded_oscillator s)) (hasCompactEmbedding_oscillator hs) ?_
  rw [adjoint_closedOp_oscillator]
  exact hasCompactEmbedding_oscillator (neg_ne_zero.2 hs)

variable (𝕜) in
/-- The function `exp (-x² / 2)`. -/
noncomputable def gaussian (x : ℝ) : 𝕜 := ((Real.exp (-x ^ 2 / 2) : ℝ) : 𝕜)

theorem contDiff_gaussian : ContDiff ℝ ∞ (gaussian 𝕜) :=
  (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).contDiff.comp
    (Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const 2))

theorem hasDerivAt_gaussian (x : ℝ) : HasDerivAt (gaussian 𝕜) (-(x : 𝕜) * gaussian 𝕜 x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg.div_const 2)
    refine this.congr_deriv ?_
    simp
    ring
  have h2 := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).hasFDerivAt.comp_hasDerivAt x h1.exp
  refine h2.congr_deriv ?_
  change ((Real.exp (-x ^ 2 / 2) * -x : ℝ) : 𝕜) = _
  rw [gaussian, RCLike.ofReal_mul, RCLike.ofReal_neg, mul_comm]

theorem memLp_gaussian : MemLp (gaussian 𝕜) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm contDiff_gaussian.continuous.aestronglyMeasurable]
  refine (integrable_exp_neg_mul_sq one_pos).congr (Eventually.of_forall fun x => ?_)
  dsimp only [gaussian]
  rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The kernel of `d/dx + x` consists of the multiples of `exp (-x² / 2)`. -/
theorem mem_ker_oscillator_iff {u : Lp 𝕜 2 (volume : Measure ℝ)} :
    u ∈ ((oscillator 𝕜 1).closedOp volume).ker ↔
      ∃ c : 𝕜, u =ᵐ[volume] fun x => c * gaussian 𝕜 x := by
  have hD := isLocallyBounded_oscillator (𝕜 := 𝕜) 1
  rw [LinearPMap.mem_ker_iff_mem_graph (T := (oscillator 𝕜 1).closedOp volume)]
  constructor
  · intro hu
    obtain ⟨u', h1, h2, -⟩ :=
      (isDiracType_oscillator (𝕜 := 𝕜) one_ne_zero).isElliptic.exists_hasWeakFDeriv hD hu
    -- the function `exp (x² / 2) u` has weak derivative zero
    set χ : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 2)
    have hχ : ContDiff ℝ ∞ χ := Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2)
    have hχ' (x : ℝ) : fderiv ℝ χ x 1 = χ x * x := by
      have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
        simp
      rw [fderiv_apply_one_eq_deriv]
      exact h3.exp.deriv
    obtain ⟨c, hc⟩ := (h1.smooth_smul hχ).exists_ae_eq_const (by
      filter_upwards [h2, Lp.coeFn_zero 𝕜 2 volume] with x hx hx0 _
      rw [hx0] at hx
      have h3 : u' x 1 = -((x : 𝕜) * u x) := by
        have h4 : (0 : 𝕜) = ((1 : ℝ) : 𝕜) * u' x 1 + (x : 𝕜) * u x := hx
        rw [RCLike.ofReal_one, one_mul] at h4
        exact eq_neg_of_add_eq_zero_left h4.symm
      refine ContinuousLinearMap.ext_ring ?_
      change fderiv ℝ χ x 1 • u x + χ x • u' x 1 = 0
      rw [h3, hχ', mul_smul, ← smul_add, RCLike.real_smul_eq_coe_mul x, add_neg_cancel, smul_zero])
      isPreconnected_univ
    refine ⟨c, hc.mono fun x hx => ?_⟩
    have h3 : (χ x : 𝕜) * u x = c := by
      rw [← RCLike.real_smul_eq_coe_mul]
      exact hx (mem_univ x)
    dsimp only
    rw [← h3, mul_right_comm, gaussian, ← RCLike.ofReal_mul, ← Real.exp_add]
    rw [show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero, RCLike.ofReal_one, one_mul]
  · rintro ⟨c, hc⟩
    have h1 : ContDiff ℝ 1 fun x => c * gaussian 𝕜 x :=
      (contDiff_const.mul contDiff_gaussian).of_le (by simp)
    refine mem_graph_closedOp_of_hasWeakFDeriv hD (HasWeakFDeriv.of_contDiff h1) hc ?_
    refine (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => ?_)
    have h2 := (oscillator_apply (𝕜 := 𝕜) 1 (fun x => c * gaussian 𝕜 x) x).symm
    rw [((hasDerivAt_gaussian x).const_mul c).deriv, RCLike.ofReal_one, one_mul] at h2
    refine Eq.trans ?_ h2
    rw [Pi.zero_apply]
    ring

theorem finrank_ker_oscillator :
    Module.finrank 𝕜 ((oscillator 𝕜 1).closedOp (volume : Measure ℝ)).ker = 1 := by
  obtain ⟨g, hg⟩ : ∃ g : Lp 𝕜 2 (volume : Measure ℝ), g =ᵐ[volume] gaussian 𝕜 :=
    ⟨_, (memLp_gaussian (𝕜 := 𝕜)).coeFn_toLp⟩
  have h1 : g ≠ 0 := by
    intro h0
    have h2 : gaussian 𝕜 =ᵐ[volume] 0 := by
      rw [h0] at hg
      exact hg.symm.trans (Lp.coeFn_zero _ _ _)
    have h3 := congrFun ((contDiff_gaussian.continuous.ae_eq_iff_eq volume continuous_zero).1 h2) 0
    simp [gaussian] at h3
  have h2 : ((oscillator 𝕜 1).closedOp (volume : Measure ℝ)).ker = 𝕜 ∙ g := by
    ext u
    rw [mem_ker_oscillator_iff, Submodule.mem_span_singleton]
    refine exists_congr fun c => ?_
    have h3 : (c • g : Lp 𝕜 2 (volume : Measure ℝ)) =ᵐ[volume] fun x => c * gaussian 𝕜 x := by
      filter_upwards [Lp.coeFn_smul c g, hg] with x h4 h5
      rw [h4, Pi.smul_apply, h5, smul_eq_mul]
    exact ⟨fun h => Lp.ext (h3.trans h.symm), fun h => h ▸ h3⟩
  rw [h2, finrank_span_singleton h1]

/-- **The index of `d/dx + x` is `1`.** -/
theorem index_oscillator : ((oscillator 𝕜 1).closedOp (volume : Measure ℝ)).index = 1 := by
  rw [(isFredholm_oscillator one_ne_zero).index_eq
    (dense_domain_closedOp (isLocallyBounded_oscillator 1)), finrank_ker_oscillator,
    adjoint_closedOp_oscillator, ker_oscillator_neg_one, finrank_bot]
  norm_num

/-- **The spectral gap**: `√2 ‖u‖ ≤ ‖D u‖` on the complement of the kernel, for `D = d/dx + x`. -/
theorem sqrt_two_mul_norm_le_oscillator (u : ((oscillator 𝕜 1).closedOp volume).domain)
    (hu : (u : Lp 𝕜 2 (volume : Measure ℝ)) ∈ ((oscillator 𝕜 1).closedOp volume).kerᗮ) :
    √2 * ‖(u : Lp 𝕜 2 (volume : Measure ℝ))‖ ≤ ‖(oscillator 𝕜 1).closedOp volume u‖ := by
  have hD := isLocallyBounded_oscillator (𝕜 := 𝕜) (-1)
  have h1 := isClosed_closedOp hD
  have h2 := LinearPMap.gap_adjoint (T := (oscillator 𝕜 (-1)).closedOp volume) h1
    (dense_domain_closedOp hD) (Real.sqrt_pos.2 two_pos)
    fun u _ => sqrt_two_mul_norm_le_oscillator_neg (LinearPMap.mem_graph _ u)
  rw [adjoint_closedOp_oscillator, neg_neg] at h2
  exact h2 u hu

/-- Below the level `2` the operator `D† D` has only the eigenvalue zero, with multiplicity `1`. -/
theorem count_oscillator {E : ℝ} (hE : 0 < E) (hE' : E ≤ 2) :
    ((oscillator 𝕜 1).closedOp (volume : Measure ℝ)).count E = 1 := by
  have := (isFredholm_oscillator (𝕜 := 𝕜) one_ne_zero).finiteDimensional_ker
  rw [LinearPMap.count_eq_rank_ker (Real.sqrt_nonneg 2) hE (by rwa [Real.sq_sqrt zero_le_two])
    sqrt_two_mul_norm_le_oscillator, finrank_ker_oscillator, Nat.cast_one]

end FirstOrder
