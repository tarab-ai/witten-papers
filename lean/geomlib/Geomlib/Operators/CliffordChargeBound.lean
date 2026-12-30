/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSectors
import Geomlib.Operators.CliffordSquares
import Geomlib.Operators.SuperOscillator

/-!
# A lower bound for the charge of a zero vector

Let `D = θ(E p + V)` be a supercharge and `S = -i (∂_{A z} + ½ ∑ θ(e) θ(B e))` the generator of a
rotation, on functions on a Euclidean space `Z` with values in a representation of the Clifford
relations. Suppose that `S + K D² ≥ r` as forms on the test functions.

## Main statement

* `CliffordModel.le_charge_of_mem_ker`: a square-integrable zero vector of (the closure of) `D` with
  the charge `c` has `r ≤ c`.

For test functions this is the inequality itself. The zero vector is only in the domain of the
closure of `D`, and it is a weak eigenvector of `S`. For the proof it is multiplied by radial
cut-off functions, which commute with `S`. On a ball the term `∂_{A z}` is bounded by the gradient,
and the gradient by `D`, because `D` is elliptic. No regularity of zero vectors is used; for
smooth zero vectors see `le_charge_of_superOp_eq_zero`.
-/

open Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff
open ContinuousLinearMap (adjoint)

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} [MeasurableSpace Z]
  [BorelSpace Z]

/-! ### Norms of functions -/

/-- The norm in `L²` of a function. -/
private noncomputable def nrm {G : Type*} [NormedAddCommGroup G] (f : Z → G) : ℝ :=
  (eLpNorm f 2 volume).toReal

private theorem nrm_nonneg {G : Type*} [NormedAddCommGroup G] (f : Z → G) : 0 ≤ nrm f :=
  ENNReal.toReal_nonneg

private theorem nrm_le {G G₁ G₂ : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G₁]
    [NormedAddCommGroup G₂] {f : Z → G} {g : Z → G₁} {h : Z → G₂}
    (hfm : AEStronglyMeasurable f volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ z, ‖f z‖ ≤ a * ‖g z‖ + b * ‖h z‖) : nrm f ≤ a * nrm g + b * nrm h := by
  have h1 := hg.norm.const_mul a
  have h2 := hh.norm.const_mul b
  have h3 : eLpNorm f 2 volume ≤
      eLpNorm (fun z => a * ‖g z‖) 2 volume + eLpNorm (fun z => b * ‖h z‖) 2 volume :=
    (eLpNorm_mono_real hfm hf).trans (eLpNorm_add_le one_le_two)
  have h4 : eLpNorm (fun z => a * ‖g z‖) 2 volume = ENNReal.ofReal a * eLpNorm g 2 volume := by
    rw [← eLpNorm_norm g hg.aestronglyMeasurable, ← Real.eNorm_of_nonneg ha]
    exact eLpNorm_const_smul a _ 2 volume
  have h5 : eLpNorm (fun z => b * ‖h z‖) 2 volume = ENNReal.ofReal b * eLpNorm h 2 volume := by
    rw [← eLpNorm_norm h hh.aestronglyMeasurable, ← Real.eNorm_of_nonneg hb]
    exact eLpNorm_const_smul b _ 2 volume
  rw [h4, h5] at h3
  have h6 := ENNReal.toReal_mono (by finiteness [hg.eLpNorm_ne_top, hh.eLpNorm_ne_top]) h3
  rwa [ENNReal.toReal_add (by finiteness [hg.eLpNorm_ne_top]) (by finiteness [hh.eLpNorm_ne_top]),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    at h6

/-! ### One cut-off function -/

variable {A : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ} {E : Z →L[ℝ] Θ} {V : Z → Θ}

omit [FiniteDimensional ℂ S] in
private theorem memLp_rotOp (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ) {φ : Z → S}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : MemLp (rotOp θ A B φ) 2 volume := by
  rw [rotOp_eq_flowGen]
  exact ((continuous_flowGen (hφ.of_le (by simp))).const_smul _).memLp_of_hasCompactSupport
    ((hasCompactSupport_flowGen hc).comp_left (g := (-Complex.I • ·)) (smul_zero _))

/-- On a ball a generator is bounded by a supercharge. -/
private theorem exists_nrm_rotOp_le (hθ : IsCliffordRep θ) (hE : ∀ v, ‖E v‖ = ‖v‖)
    (hV : Continuous V) (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ) {L : Set Z} (hL : IsCompact L) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ φ : Z → S, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ L →
      nrm (rotOp θ A B φ) ≤ a * nrm ((superOp θ E V).apply φ) + b * nrm φ := by
  have hV' : Continuous fun z => (superOp θ E V).potential z := continuous_superOp_potential E hV
  obtain ⟨v, hv⟩ := hL.exists_bound_of_continuousOn hV'.continuousOn
  obtain ⟨ρ, hρ⟩ := hL.isBounded.exists_norm_le
  set k : ℝ := ((√(1 / 2))⁻¹.toNNReal : ℝ)
  have hk : 0 ≤ k := NNReal.coe_nonneg _
  set β := (1 / 2 : ℝ) • cliffordBilin θ B with hβ
  refine ⟨‖A‖ * |ρ| * (k * 1), ‖A‖ * |ρ| * (k * |v|) + ‖β‖, by positivity, by positivity,
    fun φ hφ hc hφL => ?_⟩
  have m1 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have m2 : MemLp ((superOp θ E V).apply φ) 2 volume :=
    (isLocallyBounded_superOp E volume hV).memLp_apply (hφ.of_le (by simp)) hc 2
  have m3 : MemLp (fderiv ℝ φ) 2 volume :=
    (hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have m4 : MemLp (fun z => (superOp θ E V).symbol (fderiv ℝ φ z)) 2 volume :=
    ((superOp θ E V).symbol.restrictScalars ℝ).comp_memLp' m3
  have h0 (z : Z) (hz : z ∉ L) : φ z = 0 ∧ fderiv ℝ φ z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h => hz (hφL h),
      image_eq_zero_of_notMem_tsupport fun h => hz (hφL (tsupport_fderiv_subset ℝ h))⟩
  -- the symbol, the gradient and the generator
  have h1 : nrm (fun z => (superOp θ E V).symbol (fderiv ℝ φ z)) ≤
      1 * nrm ((superOp θ E V).apply φ) + |v| * nrm φ := by
    refine nrm_le m4.aestronglyMeasurable m2 m1 zero_le_one (abs_nonneg _) fun z => ?_
    have h2 : (superOp θ E V).symbol (fderiv ℝ φ z) =
        (superOp θ E V).apply φ z - (superOp θ E V).potential z (φ z) := 
      (add_sub_cancel_right _ _).symm
    rw [h2, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    by_cases hz : z ∈ L
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hv z hz).trans (le_abs_self _)) (norm_nonneg _))
    · simp [(h0 z hz).1]
  have h3 : nrm (fderiv ℝ φ) ≤ k * nrm fun z => (superOp θ E V).symbol (fderiv ℝ φ z) := by
    have h4 := (isDiracType_superOp hθ hE V).isElliptic (μ := volume) φ hφ hc
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top m4.eLpNorm_ne_top) h4
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h5
  have h6 : nrm (rotOp θ A B φ) ≤ ‖A‖ * |ρ| * nrm (fderiv ℝ φ) + ‖β‖ * nrm φ := by
    refine nrm_le (memLp_rotOp θ A B hφ hc).aestronglyMeasurable m3 m1
      (by positivity) (norm_nonneg _) fun z => ?_
    rw [rotOp, norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (β.le_opNorm (φ z)))
    by_cases hz : z ∈ L
    · calc ‖fderiv ℝ φ z (A z)‖ ≤ ‖fderiv ℝ φ z‖ * (‖A‖ * ‖z‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (A.le_opNorm z) (norm_nonneg _))
        _ ≤ ‖fderiv ℝ φ z‖ * (‖A‖ * |ρ|) := by
            gcongr
            exact (hρ z hz).trans (le_abs_self _)
        _ = _ := mul_comm _ _
    · simp [(h0 z hz).2]
  have h7 : 0 ≤ ‖A‖ * |ρ| := by positivity
  calc nrm (rotOp θ A B φ) ≤ _ := h6
    _ ≤ ‖A‖ * |ρ| * (k * (1 * nrm ((superOp θ E V).apply φ) + |v| * nrm φ)) + ‖β‖ * nrm φ := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left h1 hk)
    _ = _ := by ring

omit [FiniteDimensional ℂ S] in
private theorem inner_real_smul_comm (t : ℝ) (x y : S) : ⟪t • x, y⟫_ℂ = ⟪x, t • y⟫_ℂ := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- The bound for the product of the zero vector with a radial cut-off function. -/
private theorem le_charge_cutoff (hθ : IsCliffordRep θ) (hE : ∀ v, ‖E v‖ = ‖v‖) (hV : Continuous V)
    {r K c : ℝ} (h : ∀ φ : Z → S, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      r * ∫ z, ‖φ z‖ ^ 2 ≤ (∫ z, ⟪φ z, rotOp θ A B φ z⟫_ℂ).re +
        K * ∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2) {F : States Z S}
    (h1 : F ∈ ((superOp θ E V).closedOp volume).ker) (h2 : F ∈ chargeSpace θ A B c) {χ : Z → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ z, |χ z| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hχε : ∀ z, ‖θ (E (gradient χ z))‖ ≤ ε) (hχA : ∀ z, fderiv ℝ χ z (A z) = 0) :
    r * ∫ z, ‖χ z • F z‖ ^ 2 ≤ c * (∫ z, ‖χ z • F z‖ ^ 2) + |K| * (ε * ‖F‖) ^ 2 := by
  have := FiniteDimensional.completeSpace ℂ S
  set D := superOp θ E V
  have hD : D.IsLocallyBounded volume := isLocallyBounded_superOp E volume hV
  obtain ⟨φ, hφ, hφc, hlim, hlim'⟩ :=
    FirstOrder.exists_testFunction_seq_of_mem_graph hD (LinearPMap.mem_ker_iff_mem_graph.1 h1)
  have m1 (k) : MemLp (φ k) 2 volume := (hφ k).continuous.memLp_of_hasCompactSupport (hφc k)
  have m2 (k) : MemLp (D.apply (φ k)) 2 volume := hD.memLp_apply ((hφ k).of_le (by simp)) (hφc k) 2
  -- the approximating functions with the cut-off
  set u : ℕ → Z → S := fun k z => χ z • φ k z with hu
  have hu1 (k) : ContDiff ℝ ∞ (u k) := hχ.smul (hφ k)
  have hu2 (k) : HasCompactSupport (u k) := (hφc k).smul_left (f := χ)
  have m3 (k) : MemLp (u k) 2 volume := (hu1 k).continuous.memLp_of_hasCompactSupport (hu2 k)
  have m4 (k) : MemLp (D.apply (u k)) 2 volume := hD.memLp_apply ((hu1 k).of_le (by simp)) (hu2 k) 2
  have m5 (k) : MemLp (rotOp θ A B (u k)) 2 volume := memLp_rotOp θ A B (hu1 k) (hu2 k)
  have hb : MemLp χ ⊤ volume := hχ.continuous.memLp_of_hasCompactSupport hχc
  set U : States Z S := smulLp ℂ χ hb F
  have hU : U =ᵐ[volume] fun z => χ z • F z := coeFn_smulLp ℂ hb F
  -- the limits
  have l1 : Tendsto (fun k => (m1 k).toLp (φ k)) atTop (𝓝 F) := by
    rw [Lp.tendsto_toLp_iff]
    exact hlim
  have l2 : Tendsto (fun k => nrm (φ k)) atTop (𝓝 ‖F‖) := by
    simpa only [nrm, Lp.norm_toLp] using l1.norm
  have l3 : Tendsto (fun k => nrm (D.apply (φ k))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => (m2 k).toLp (D.apply (φ k))) atTop (𝓝 0) := by
      rw [Lp.tendsto_toLp_iff]
      exact hlim'
    simpa only [nrm, Lp.norm_toLp, norm_zero] using h3.norm
  have l4 : Tendsto (fun k => (m3 k).toLp (u k)) atTop (𝓝 U) := by
    refine (((smulLp ℂ χ hb).continuous.tendsto F).comp l1).congr fun k => Lp.ext ?_
    filter_upwards [coeFn_smulLp ℂ hb ((m1 k).toLp (φ k)), (m1 k).coeFn_toLp, (m3 k).coeFn_toLp]
      with z h3 h4 h5
    rw [Function.comp_apply, h3, h4, h5]
  have l5 : Tendsto (fun k => 1 * nrm (D.apply (φ k)) + ε * nrm (φ k)) atTop (𝓝 (ε * ‖F‖)) := by
    simpa using (l3.const_mul 1).add (l2.const_mul ε)
  -- bounds for the functions with the cut-off
  have n1 (k) : nrm (u k) ≤ nrm (φ k) := by
    refine (nrm_le (m3 k).aestronglyMeasurable (m1 k) (m1 k) zero_le_one le_rfl fun z => ?_).trans
      (by simp : 1 * nrm (φ k) + 0 * nrm (φ k) = nrm (φ k)).le
    rw [hu, norm_smul, one_mul, zero_mul, add_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 z)
  have n2 (k) : nrm (D.apply (u k)) ≤ 1 * nrm (D.apply (φ k)) + ε * nrm (φ k) := by
    refine nrm_le (m4 k).aestronglyMeasurable (m2 k) (m1 k) zero_le_one hε fun z => ?_
    rw [hu, superOp_apply_fun_smul _ (hχ.differentiable (by simp) z)
      ((hφ k).differentiable (by simp) z)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχ1 z) (norm_nonneg _)
    · rw [norm_smul, Complex.norm_I, one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hχε z) (norm_nonneg _))
  obtain ⟨a, b, ha, hb', hab⟩ := exists_nrm_rotOp_le hθ hE hV A B hχc
  have n3 (k) : ‖(m5 k).toLp (rotOp θ A B (u k))‖ ≤
      a * (1 * nrm (D.apply (φ k)) + ε * nrm (φ k)) + b * nrm (φ k) := by
    rw [Lp.norm_toLp]
    refine (hab _ (hu1 k) (hu2 k) (tsupport_smul_subset_left χ (φ k))).trans ?_
    gcongr
    exacts [n2 k, n1 k]
  -- the charge of the function with the cut-off
  have l6 (k) : ⟪(m5 k).toLp (rotOp θ A B (u k)), U⟫_ℂ = c * ⟪(m3 k).toLp (u k), U⟫_ℂ := by
    have h3 := h2 (fun z => χ z • u k z) (hχ.smul (hu1 k)) ((hu2 k).smul_left (f := χ))
    rw [L2.inner_def, L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (h3.trans (congrArg _ (integral_congr_ae ?_)))
    · filter_upwards [(m5 k).coeFn_toLp, hU] with z h4 h5
      rw [h4, h5, rotOp_fun_smul (hχ.differentiable (by simp) z)
        ((hu1 k).differentiable (by simp) z) (hχA z), inner_real_smul_comm]
    · filter_upwards [(m3 k).coeFn_toLp, hU] with z h4 h5
      rw [h4, h5, inner_real_smul_comm]
  have l7 : Tendsto (fun k => ⟪(m3 k).toLp (u k), (m5 k).toLp (rotOp θ A B (u k))⟫_ℂ) atTop
      (𝓝 (c * ⟪U, U⟫_ℂ)) := by
    have h3 : Tendsto (fun k => ⟪(m3 k).toLp (u k) - U, (m5 k).toLp (rotOp θ A B (u k))⟫_ℂ) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (n3 k) (norm_nonneg _))) ?_
      have h4 := (tendsto_iff_norm_sub_tendsto_zero.1 l4).mul
        ((l5.const_mul a).add (l2.const_mul b))
      rwa [zero_mul] at h4
    have h5 : Tendsto (fun k => (c : ℂ) * ⟪U, (m3 k).toLp (u k)⟫_ℂ) atTop (𝓝 (c * ⟪U, U⟫_ℂ)) :=
      (tendsto_const_nhds.inner l4).const_mul _
    rw [← zero_add ((c : ℂ) * _)]
    refine (h3.add h5).congr fun k => ?_
    rw [inner_sub_left, ← inner_conj_symm U ((m5 k).toLp _), l6, map_mul, Complex.conj_ofReal,
      inner_conj_symm, sub_add_cancel]
  -- the inequality in the limit
  have n4 (k) : r * ‖(m3 k).toLp (u k)‖ ^ 2 ≤
      (⟪(m3 k).toLp (u k), (m5 k).toLp (rotOp θ A B (u k))⟫_ℂ).re +
        |K| * (1 * nrm (D.apply (φ k)) + ε * nrm (φ k)) ^ 2 := by
    have h3 := h (u k) (hu1 k) (hu2 k)
    rw [(m3 k).integral_norm_sq_eq, (m4 k).integral_norm_sq_eq] at h3
    rw [Lp.norm_toLp, L2.inner_def]
    have h4 : ∫ z, ⟪(m3 k).toLp (u k) z, (m5 k).toLp (rotOp θ A B (u k)) z⟫_ℂ =
        ∫ z, ⟪u k z, rotOp θ A B (u k) z⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [(m3 k).coeFn_toLp, (m5 k).coeFn_toLp] with z h5 h6
      rw [h5, h6]
    rw [h4]
    refine h3.trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _) (n2 k) 2) (abs_nonneg K))
  have key := le_of_tendsto_of_tendsto' ((l4.norm.pow 2).const_mul r)
    (((Complex.continuous_re.tendsto _).comp l7).add ((l5.pow 2).const_mul |K|)) n4
  have h3 : ∫ z, ‖χ z • F z‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [hU] with z hz
    rw [hz]
  rw [h3]
  exact key.trans (le_of_eq (congrArg (· + _) ((Complex.re_ofReal_mul _ _).trans
    (congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) U)))))

/-- **A lower bound for the charge.** If `S + K D² ≥ r` as forms on test functions, for the
generator `S` of a rotation and a supercharge `D = θ(E p + V)` with an isometry `E`, then every
square-integrable zero vector `F ≠ 0` of `D` with the charge `S = c` has `r ≤ c`. -/
theorem le_charge_of_mem_ker (hθ : IsCliffordRep θ) (hE : ∀ v, ‖E v‖ = ‖v‖) (hV : Continuous V)
    (hA : adjoint A = -A) {r K c : ℝ} (h : ∀ φ : Z → S, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      r * ∫ z, ‖φ z‖ ^ 2 ≤ (∫ z, ⟪φ z, rotOp θ A B φ z⟫_ℂ).re +
        K * ∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2) {F : States Z S}
    (h1 : F ∈ ((superOp θ E V).closedOp volume).ker) (h2 : F ∈ chargeSpace θ A B c) (hF : F ≠ 0) :
    r ≤ c := by
  obtain ⟨χ, C, hχ, hχc, hχ1, hχ2, -, hχ3, hχ4⟩ := exists_radial_cutoff_seq Z
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hχ3 0 0)
  set e : ℝ := ‖LinearMap.toContinuousLinearMap θ‖
  have h3 (k : ℕ) := le_charge_cutoff hθ hE hV h h1 h2 (hχ k) (hχc k)
    (fun z => abs_le.2 ⟨by linarith [(hχ1 k z).1], (hχ1 k z).2⟩) (ε := e * (C / (k + 1)))
    (by positivity) (fun z => by
      refine ((LinearMap.toContinuousLinearMap θ).le_opNorm (E (gradient (χ k) z))).trans ?_
      rw [hE, gradient, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (hχ3 k z) (norm_nonneg _)) (fun z => hχ4 k z A hA)
  -- the limit for large radii
  have h4 : Tendsto (fun k => ∫ z, ‖χ k z • F z‖ ^ 2) atTop (𝓝 (‖F‖ ^ 2)) := by
    rw [← Lp.integral_norm_sq_eq]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖ ^ 2) (fun k => ?_)
      (Lp.integrable_norm_sq F) (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · exact (((hχ k).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)).norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg (hχ1 k z).1]
      exact pow_le_pow_left₀ (mul_nonneg (hχ1 k z).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hχ1 k z).2) 2
    · have h5 := (tendsto_cutoff hχ2 z).smul_const (F z)
      rw [one_smul] at h5
      exact h5.norm.pow 2
  have h5 : Tendsto (fun k : ℕ => e * (C / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h6 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (h6.const_div_atTop C).const_mul e
  have h6 := le_of_tendsto_of_tendsto' (h4.const_mul r)
    ((h4.const_mul c).add (((h5.mul_const ‖F‖).pow 2).const_mul |K|)) h3
  have h7 : 0 < ‖F‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h7
  simpa using h6

/-! ### Example -/

/-- The supersymmetric oscillator `D = θ(E p) + θ(V z)` with two isometries `E`, `V` with orthogonal
ranges: a zero vector in the domain of the closure with the fermion number `s` has
`½ dim Z ≤ s`. The Gaussian functions of `gaussian_smul_mem_graph` are such zero vectors. -/
example (hθ : IsCliffordRep θ) {E V : Z →L[ℝ] Θ} (hE : ∀ v, ‖E v‖ = ‖v‖) (hV : ∀ v, ‖V v‖ = ‖v‖)
    (h : ∀ z, adjoint E (V z) = 0) {F : States Z S} (h0 : F ≠ 0) {s : ℝ}
    (h1 : F ∈ ((superOp θ E V).closedOp volume).ker)
    (h2 : F ∈ chargeSpace θ 0 (E ∘L adjoint V - V ∘L adjoint E) s) :
    (Module.finrank ℝ Z / 2 : ℝ) ≤ s := by
  have := FiniteDimensional.completeSpace ℂ S
  refine le_charge_of_mem_ker (K := 1) hθ hE V.continuous (by simp) (fun φ hφ hc => ?_) h1 h2 h0
  have h3 := trace_sub_trace_mul_integral_norm_sq_le (μ := volume) (A := 0)
    (B := E ∘L adjoint V - V ∘L adjoint E) (Q := ContinuousLinearMap.id ℝ Z) (K := 0) (P := 0)
    hθ hE (V := V) (by simp) (by simp) (fun z => (hV z).ge) (fun z => by simp [h]) (by simp)
    (by simp) (fun v => by simp) hφ hc
  simpa using h3

end CliffordModel
