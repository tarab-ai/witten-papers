/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.FewerCharges

/-!
# The estimate for all test functions from the exterior one (claim 8.4, Lemma 4.11)

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Paper: papers/no-bound-states, Section 4, **Lemma 4.11**: if `K_d(𝔤) = 0`, then
`(I_𝔤)`: `‖(1 + |x|) D_u(1, 0) ψ‖ ≥ c ‖ψ‖` for the gauge-invariant test functions `ψ`.

  * `Theory.Exterior`           the estimate `(I_𝔤)`
  * `Theory.ExteriorFar`        the estimate of Proposition 4.10, for functions that vanish near `0`
  * `Theory.integral_norm_sq_D_apply`     `‖D_v ψ‖² = |v|² ‖D_u ψ‖²` for gauge-invariant `ψ`
  * `Theory.exists_subseq_tendsto_zero`   if `K_d(𝔤) = 0`, sequences with `D_u ψ_n → 0` go to
    infinity
  * `Theory.exterior_of_zero`   Lemma 4.11

## What is assumed

`ExteriorFar`, the statement of Proposition 4.10, is a hypothesis of Lemma 4.11, as in the paper.

## Differences to the paper

* The norms are written as integrals of smooth functions with compact support.
* The weak limit of a sequence with `D_u ψ_n → 0` is in the kernel of all `D_v`, because
  `‖D_v ψ‖ = |v| ‖D_u ψ‖` (Lemma 2.1, in `Fewer.lean`). The paper uses this for the limit; here
  it is used for the smooth functions `ψ_n`.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {d N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {Q : Theory d N} {C : MetricLie 𝔤} {θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S}

namespace Theory

/-! ### The estimates -/

variable (Q C θ) in
/-- The estimate `(I_𝔤)`: `‖(1 + |x|) D_u(1, 0) ψ‖ ≥ c ‖ψ‖` for gauge-invariant test functions. -/
def Exterior : Prop := ∃ c : ℝ, 0 < c ∧ ∀ ψ : Bos (Fin d) 𝔤 → S, ContDiff ℝ ∞ ψ →
  HasCompactSupport ψ → (∀ u x, fewGauge C θ u ψ x = 0) →
    c ^ 2 * ∫ x, ‖ψ x‖ ^ 2 ≤ ∫ x, ((1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply ψ x‖) ^ 2

variable (Q C θ) in
/-- The exterior estimate of Proposition 4.10: `‖|x| D_u(1, 0) ψ‖ ≥ c ‖ψ‖` for the gauge-invariant
test functions that vanish for `|x| < R`. -/
def ExteriorFar : Prop := ∃ c R : ℝ, 0 < c ∧ ∀ ψ : Bos (Fin d) 𝔤 → S, ContDiff ℝ ∞ ψ →
  HasCompactSupport ψ → (∀ u x, fewGauge C θ u ψ x = 0) → (∀ x, ‖x‖ < R → ψ x = 0) →
    c ^ 2 * ∫ x, ‖ψ x‖ ^ 2 ≤ ∫ x, (‖x‖ * ‖(Q.D C θ 1 0 Q.u).apply ψ x‖) ^ 2

/-! ### All supercharges have the same square on gauge invariants -/

/-- Lemma 2.1 for `m = 0`: the squares of the supercharges for unit vectors are equal on gauge
invariants. -/
theorem IsOne.exists_square (hQ : Q.IsOne) (hθ : IsCliffordRep θ) {ψ : Bos (Fin d) 𝔤 → S}
    (hψ : ContDiff ℝ 2 ψ) (hg : FewInvariant C θ ψ) : ∃ H : Bos (Fin d) 𝔤 → S,
      ∀ v : Fin N → ℝ, v ⬝ᵥ v = 1 → ∀ x,
        (Q.D C θ 1 0 v).apply ((Q.D C θ 1 0 v).apply ψ) x = H x := by
  have h1 {v : Fin N → ℝ} (hv : v ⬝ᵥ v = 1) :
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← hv, dotProduct]
    exact sum_congr rfl fun i _ => by simp [sq]
  cases hQ with
  | three hε => exact ⟨_, fun v hv x => (lemma_2_1_three_inv hθ hε 1 0 (h1 hv) hψ hg x).trans
      (by rw [zero_smul, add_zero])⟩
  | five hε hδ => exact ⟨_, fun v hv x => (lemma_2_1_five_inv hθ hε 1 0 (h1 hv) hψ hg x).trans
      (by rw [zero_smul, add_zero])⟩

theorem contDiff_D_apply (hγ : IsGamma Q.γ) (v : Fin N → ℝ) {ψ : Bos (Fin d) 𝔤 → S}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ ((Q.D C θ 1 0 v).apply ψ) := by
  rw [D_one_zero hγ]
  exact contDiff_superOp_apply _ (contDiff_famF v) hψ

theorem D_smul_apply (hγ : IsGamma Q.γ) (r : ℝ) (v : Fin N → ℝ) (ψ : Bos (Fin d) 𝔤 → S)
    (x : Bos (Fin d) 𝔤) : (Q.D C θ 1 0 (r • v)).apply ψ x = r • (Q.D C θ 1 0 v).apply ψ x := by
  have h1 (y : Bos (Fin d) 𝔤) : Q.E 𝔤 (r • v) y = r • Q.E 𝔤 v y :=
    congrFun ((Q.famE 𝔤).map_smul r v) y
  rw [D_one_zero hγ, D_one_zero hγ, superOp_apply _ _ _ (stdOrthonormalBasis ℝ _),
    superOp_apply _ _ _ (stdOrthonormalBasis ℝ _), map_smul, Pi.smul_apply, map_smul]
  simp only [h1, map_smul, _root_.smul_apply, smul_add, smul_neg, smul_sum, smul_comm r]

/-- `‖D_v ψ‖² = |v|² ‖D_u ψ‖²` on gauge invariants. -/
theorem integral_norm_sq_D_apply (hQ : Q.IsOne) (hθ : IsCliffordRep θ) {ψ : Bos (Fin d) 𝔤 → S}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hg : FewInvariant C θ ψ) (v : Fin N → ℝ) :
    ∫ x, ‖(Q.D C θ 1 0 v).apply ψ x‖ ^ 2 = (v ⬝ᵥ v) * ∫ x, ‖(Q.D C θ 1 0 Q.u).apply ψ x‖ ^ 2 := by
  have := FiniteDimensional.completeSpace ℂ S
  have hG := hQ.isGood
  obtain ⟨H, hH⟩ := hQ.exists_square hθ (hψ.of_le (by simp)) hg
  have h1 {v : Fin N → ℝ} (hv : v ⬝ᵥ v = 1) :
      ((∫ x, ‖(Q.D C θ 1 0 v).apply ψ x‖ ^ 2 : ℝ) : ℂ) = ∫ x, ⟪ψ x, H x⟫_ℂ := by
    simp only [← hH v hv]
    rw [D_one_zero hG.gamma]
    exact integral_norm_sq_superOp_apply _ volume hθ (contDiff_famF v) hψ hc
  rcases eq_or_ne v 0 with rfl | hv
  · have h2 := D_smul_apply (C := C) (θ := θ) hG.gamma 0 0 ψ
    simp only [zero_smul] at h2
    simp [h2]
  · have h0 : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h => hv ?_
      exact dotProduct_self_eq_zero.1 h.symm
    set r := √(v ⬝ᵥ v)
    have hr : r * r = v ⬝ᵥ v := Real.mul_self_sqrt h0.le
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have h2 : (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, ← hr, smul_eq_mul, smul_eq_mul]
      field_simp
    have h3 (x : Bos (Fin d) 𝔤) : (Q.D C θ 1 0 v).apply ψ x =
        r • (Q.D C θ 1 0 (r⁻¹ • v)).apply ψ x := by
      rw [← D_smul_apply hG.gamma, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    have h4 : ∫ x, ‖(Q.D C θ 1 0 (r⁻¹ • v)).apply ψ x‖ ^ 2 =
        ∫ x, ‖(Q.D C θ 1 0 Q.u).apply ψ x‖ ^ 2 := by
      exact_mod_cast (h1 h2).trans (h1 hG.norm_u).symm
    simp only [h3, norm_smul, mul_pow]
    rw [integral_const_mul, h4, ← hr, Real.norm_eq_abs, sq_abs, sq]

/-! ### Weak limits -/

theorem isLocallyBounded_D (hγ : IsGamma Q.γ) (v : Fin N → ℝ) :
    (Q.D C θ 1 0 v).IsLocallyBounded volume := by
  rw [D_one_zero hγ]
  exact isLocallyBounded_superOp _ _ (contDiff_famF v).continuous

private theorem mem_graph_of_weaklyTendsto_zero {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : H →ₗ.[ℂ] K} (hT : T.IsClosed) {x : ℕ → H} {y : ℕ → K}
    (hxy : ∀ k, (x k, y k) ∈ T.graph) {x₀ : H}
    (h : ∀ z, Tendsto (fun k => ⟪z, x k⟫_ℂ) atTop (𝓝 ⟪z, x₀⟫_ℂ)) (hy : Tendsto y atTop (𝓝 0)) :
    (x₀, 0) ∈ T.graph := by
  refine hT.mem_graph_of_weaklyTendsto (l := atTop)
    (u := fun k => ⟨x k, LinearPMap.mem_domain_of_mem_graph (hxy k)⟩) h fun z => ?_
  have h4 : Tendsto (fun k => ⟪z, y k⟫_ℂ) atTop (𝓝 ⟪z, 0⟫_ℂ) := tendsto_const_nhds.inner hy
  refine h4.congr fun k => congrArg _ ?_
  exact LinearPMap.mem_graph_snd_inj _ (hxy k) (LinearPMap.mem_graph _ _) rfl

/-- Test functions in the domain of the closed operator. -/
theorem toLp_mem_graph (hγ : IsGamma Q.γ) (v : Fin N → ℝ) {ψ : Bos (Fin d) 𝔤 → S}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ((hψ.continuous.memLp_of_hasCompactSupport hc).toLp ψ,
      ((isLocallyBounded_D (C := C) (θ := θ) hγ v).memLp_apply (hψ.of_le (by simp)) hc 2).toLp
        ((Q.D C θ 1 0 v).apply ψ)) ∈
        ((Q.D C θ 1 0 v).closedOp volume).graph := by
  have := FiniteDimensional.completeSpace ℂ S
  exact LinearPMap.le_graph_iff.2 (LinearPMap.le_closure _) (FirstOrder.mem_graph_testOp_iff.2
    ⟨ψ, hψ, hc, MemLp.coeFn_toLp _, MemLp.coeFn_toLp _⟩)

theorem isElliptic_D (hQ : Q.IsGood) (hθ : IsCliffordRep θ) :
    (Q.D C θ 1 0 Q.u).IsElliptic (√(1 / 2))⁻¹.toNNReal volume := by
  have := FiniteDimensional.completeSpace ℂ S
  rw [D_one_zero hQ.gamma]
  exact (isDiracType_superOp hθ hQ.norm_E _).isElliptic

/-- **Low-energy sequences for `m = 0` go to infinity, if `K_d(𝔤) = 0`.** Gauge-invariant test
functions with norm `1` and `D_u(1, 0) ψ_n → 0` tend to `0` on every ball, along a subsequence. The
weak limit is in the kernel of all `D_v(1, 0)`, because these have the same square. -/
theorem exists_subseq_tendsto_zero (hQ : Q.IsOne) (hθ : IsCliffordRep θ) (h0 : Q.zero C θ = ⊥)
    {ψ : ℕ → Bos (Fin d) 𝔤 → S} (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hc : ∀ n, HasCompactSupport (ψ n))
    (hg : ∀ n, FewInvariant C θ (ψ n)) (h1 : ∀ n, ∫ x, ‖ψ n x‖ ^ 2 = 1)
    (h2 : Tendsto (fun n => ∫ x, ‖(Q.D C θ 1 0 Q.u).apply (ψ n) x‖ ^ 2) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ R : ℝ,
      Tendsto (fun k => ∫ x in Metric.closedBall 0 R, ‖ψ (j k) x‖ ^ 2) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace ℂ S
  have hG := hQ.isGood
  have hγ := hG.gamma
  have m1 (n) : MemLp (ψ n) 2 volume := (hψ n).continuous.memLp_of_hasCompactSupport (hc n)
  have m2 (v n) : MemLp ((Q.D C θ 1 0 v).apply (ψ n)) 2 volume :=
    (isLocallyBounded_D hγ v).memLp_apply ((hψ n).of_le (by simp)) (hc n) 2
  set u : ℕ → States (Bos (Fin d) 𝔤) S := fun n => (m1 n).toLp _ with hu
  set w : (Fin N → ℝ) → ℕ → States (Bos (Fin d) 𝔤) S := fun v n => (m2 v n).toLp _ with hw
  have hnorm {f : Bos (Fin d) 𝔤 → S} (hf : MemLp f 2 volume) :
      ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [Lp.norm_toLp, hf.integral_norm_sq_eq]
  have hu1 (n) : ‖u n‖ = 1 := by
    have h3 := hnorm (m1 n)
    rw [h1] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have hw0 (v) : Tendsto (w v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun n => ‖w v n‖ ^ 2) atTop (𝓝 0) := by
      refine (by simpa using h2.const_mul (v ⬝ᵥ v) : Tendsto _ _ _).congr fun n => ?_
      rw [hw, hnorm, integral_norm_sq_D_apply hQ hθ (hψ n) (hc n) (hg n) v]
    simpa using h3.sqrt
  have hgr (v n) : (u n, w v n) ∈ ((Q.D C θ 1 0 v).closedOp volume).graph :=
    toLp_mem_graph hγ v (hψ n) (hc n)
  obtain ⟨B, hB⟩ := (hw0 Q.u).norm.bddAbove_range
  obtain ⟨u₀, j, hj, -, hweak, hloc⟩ := FirstOrder.exists_subseq_tendsto_restrict
    (D := fun _ => Q.D C θ 1 0 Q.u) (C := max 1 B) (fun _ => isElliptic_D hG hθ)
    (fun _ => isLocallyBounded_D hγ _) (fun _ => le_rfl)
    (fun K hK => by
      have h3 := hK.exists_bound_of_continuousOn (f := (Q.D C θ 1 0 Q.u).potential)
        (by rw [D_one_zero hγ]; exact
          (continuous_superOp_potential _ (contDiff_famF _).continuous).continuousOn)
      exact h3.imp fun M hM _ => hM) (hgr Q.u)
    (fun n => (hu1 n).le.trans (le_max_left _ _))
    (fun n => (hB ⟨n, rfl⟩).trans (le_max_right _ _))
  -- the weak limit is in `K_d(𝔤)`
  have h3 : u₀ ∈ Q.zero C θ := by
    refine ⟨Submodule.mem_iInf _ |>.2 fun v => ?_, ?_⟩
    · have h4 := FirstOrder.isClosed_closedOp (isLocallyBounded_D (C := C) (θ := θ) hγ v)
      have h5 := (hw0 v).comp hj.tendsto_atTop
      have h6 := mem_graph_of_weaklyTendsto_zero h4 (x := fun k => u (j k)) (y := w v ∘ j)
        (x₀ := u₀) (fun k => hgr v (j k)) hweak h5
      exact LinearPMap.mem_ker_iff_mem_graph.2 h6
    · have h4 := (hG.isSector_gauge (C := C) hθ Q.u).isClosed
      have := h4.completeSpace_coe
      refine Submodule.mem_of_weaklyTendsto h4 (fun k => ?_) hweak
      refine Submodule.mem_iInf _ |>.2 fun y => ?_
      refine toLp_mem_chargeSpace hθ (C.adjoint_adAll y) (C.adjoint_adAll y) (hψ _) (hc _)
        fun z => ?_
      rw [Complex.ofReal_zero, zero_smul]
      exact hg _ y z
  rw [h0, Submodule.mem_bot] at h3
  subst h3
  refine ⟨j, hj, fun R => ?_⟩
  have h4 (k) : ∫ x in Metric.closedBall 0 R, ‖ψ (j k) x‖ ^ 2 = (eLpNorm (u (j k) -
      (0 : States (Bos (Fin d) 𝔤) S) : Bos (Fin d) 𝔤 → S) 2
        (volume.restrict (Metric.closedBall 0 R))).toReal ^ 2 := by
    rw [((m1 (j k)).restrict _).integral_norm_sq_eq]
    congr 2
    refine eLpNorm_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(m1 (j k)).coeFn_toLp, Lp.coeFn_zero S 2 (volume : Measure (Bos (Fin d) 𝔤))]
      with x h5 h6
    rw [Pi.sub_apply, h6, hu, h5, Pi.zero_apply, sub_zero]
  simp only [h4]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hloc R)).pow 2

/-! ### Lemma 4.11 -/

/-- A smooth function of `|z|` that is `0` for `|z| < R` and `1` for large `|z|`. -/
private theorem exists_radial (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (R : ℝ) : ∃ (η : Z → ℝ) (R' : ℝ), ContDiff ℝ ∞ η ∧
      (∀ z, ‖z‖ < R → η z = 0) ∧ (∀ z, R' < ‖z‖ → η z = 1) ∧ (∀ z, R' < ‖z‖ → gradient η z = 0) ∧
        Continuous (gradient η) ∧ (∀ z, |η z| ≤ 1) ∧ 
        ∀ A : Z →L[ℝ] Z, adjoint A = -A → ∀ z, fderiv ℝ η z (A z) = 0 := by
  have := FiniteDimensional.proper_real Z
  set η : Z → ℝ := fun z => Real.smoothTransition (‖z‖ ^ 2 - R ^ 2) with hη
  have h1 : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  have h2 (z : Z) (hz : |R| + 1 < ‖z‖) : η z = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    nlinarith [abs_nonneg R, sq_abs R]
  refine ⟨η, |R| + 1, h1, fun z hz => ?_, h2, fun z hz => ?_, ?_, fun z => ?_, fun A hA z => ?_⟩
  · refine Real.smoothTransition.zero_of_nonpos ?_
    nlinarith [norm_nonneg z]
  · have h3 : η =ᶠ[𝓝 z] fun _ => 1 :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz) h2
    rw [h3.gradient_eq]
    exact gradient_const _ _
  · exact (toDual ℝ Z).symm.continuous.comp (h1.continuous_fderiv (by simp))
  · exact abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (‖z‖ ^ 2 - R ^ 2)],
      Real.smoothTransition.le_one _⟩
  · have h3 : HasFDerivAt (fun y : Z => ‖y‖ ^ 2 - R ^ 2) (2 • innerSL ℝ z) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const _
    have h4 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (‖z‖ ^ 2 - R ^ 2)).hasDerivAt.comp_hasFDerivAt z h3
    have h5 : ⟪z, A z⟫_ℝ = 0 := by
      have h6 := ContinuousLinearMap.adjoint_inner_left A z z
      rw [hA, _root_.neg_apply, inner_neg_left, real_inner_comm] at h6
      linarith
    rw [show η = Real.smoothTransition ∘ fun y : Z => ‖y‖ ^ 2 - R ^ 2 from rfl, h4.fderiv]
    simp [h5]

private theorem integrable_weight (hQ : Q.IsGood) {f : Bos (Fin d) 𝔤 → S} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {w : Bos (Fin d) 𝔤 → ℝ} (hw : Continuous w) :
    Integrable fun x => (w x * ‖(Q.D C θ 1 0 Q.u).apply f x‖) ^ 2 := by
  refine Continuous.integrable_of_hasCompactSupport
    ((hw.mul (contDiff_D_apply hQ.gamma _ hf).continuous.norm).pow 2) ?_
  have h8 : HasCompactSupport ((Q.D C θ 1 0 Q.u).apply f) := by
    rw [D_one_zero hQ.gamma]
    exact hasCompactSupport_superOp_apply _ hfc
  exact h8.mono fun x hx h9 => hx (by simp only [h9, norm_zero, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])

/-- The exterior estimate for all invariant test functions, with an error on a ball. -/
theorem ExteriorFar.exists_bound (hQ : Q.IsGood) (h : Q.ExteriorFar C θ) :
    ∃ c B R : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ ψ : Bos (Fin d) 𝔤 → S, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      FewInvariant C θ ψ → c ^ 2 * ∫ x, ‖ψ x‖ ^ 2 ≤
        2 * (∫ x, ((1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply ψ x‖) ^ 2) +
          B * ∫ x in Metric.closedBall 0 R, ‖ψ x‖ ^ 2 := by
  have := FiniteDimensional.completeSpace ℂ S
  obtain ⟨c, R, hc0, h⟩ := h
  obtain ⟨η, R', h1, h2, h3, h4, h5, h7, h6⟩ := exists_radial (Bos (Fin d) 𝔤) R
  set V := Q.famF C Q.u
  set E := Q.E 𝔤 Q.u
  -- the error of the cut-off
  set g : Bos (Fin d) 𝔤 → ℝ := fun x => ‖x‖ * ‖θ (E (gradient η x))‖
  have hg : Continuous g := by
    refine continuous_norm.mul (Continuous.norm ?_)
    exact θ.toContinuousLinearMap.continuous.comp (E.continuous.comp h5)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Bos (Fin d) 𝔤) R').exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨c, 2 * B ^ 2 + c ^ 2, R', hc0, by positivity, fun ψ hψ hc hinv => ?_⟩
  set b := Metric.closedBall (0 : Bos (Fin d) 𝔤) R'
  have hb : MeasurableSet b := Metric.isClosed_closedBall.measurableSet
  have k1 : ContDiff ℝ ∞ fun x => η x • ψ x := h1.smul hψ
  have k2 : HasCompactSupport fun x => η x • ψ x := hc.smul_left (f := η)
  have k3 := h _ k1 k2 (fun u x => by
    rw [fewGauge, rotOp_fun_smul (h1.differentiable (by simp) x) (hψ.differentiable (by simp) x)
      (h6 _ (C.adjoint_adAll u) x)]
    exact (congrArg _ (hinv u x)).trans (smul_zero _)) fun x hx => by
      simp only [h2 x hx, zero_smul]
  have c1 {f : Bos (Fin d) 𝔤 → S} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      {w : Bos (Fin d) 𝔤 → ℝ} (hw : Continuous w) :=
    integrable_weight (C := C) (θ := θ) hQ hf hfc hw
  have c2 {f : Bos (Fin d) 𝔤 → S} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      Integrable fun x => ‖f x‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (hf.continuous.norm.pow 2)
      (hfc.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hi := (c2 hψ hc).indicator hb
  -- the two pointwise estimates
  have e1 : ∫ x, ‖ψ x‖ ^ 2 ≤ (∫ x, ‖η x • ψ x‖ ^ 2) + ∫ x in b, ‖ψ x‖ ^ 2 := by
    rw [← integral_indicator hb, ← integral_add (c2 k1 k2) hi]
    refine integral_mono (c2 hψ hc) ((c2 k1 k2).add hi) fun x => ?_
    by_cases hx : x ∈ b
    · simp only [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_left (by positivity)
    · have := h3 x (by simpa [b] using hx)
      simp only [Set.indicator_of_notMem hx, this, one_smul, add_zero, le_refl]
  have e2 : ∫ x, (‖x‖ * ‖(Q.D C θ 1 0 Q.u).apply (fun x => η x • ψ x) x‖) ^ 2 ≤
      2 * (∫ x, ((1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply ψ x‖) ^ 2) +
        2 * B ^ 2 * ∫ x in b, ‖ψ x‖ ^ 2 := by
    rw [← integral_indicator hb, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((c1 hψ hc (by fun_prop)).const_mul _) (hi.const_mul _)]
    refine integral_mono (c1 k1 k2 continuous_norm)
      (((c1 hψ hc (by fun_prop)).const_mul _).add (hi.const_mul _)) fun x => ?_
    have h8 : ‖x‖ * ‖(Q.D C θ 1 0 Q.u).apply (fun x => η x • ψ x) x‖ ≤
        (1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply ψ x‖ + g x * ‖ψ x‖ := by
      rw [D_one_zero hQ.gamma, superOp_apply_fun_smul _ (h1.differentiable (by simp) x)
        (hψ.differentiable (by simp) x)]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg x)).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs, mul_add, mul_assoc]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg x))
      gcongr
      · linarith
      · exact mul_le_of_le_one_left (norm_nonneg _) (h7 x)
    have h9 : (g x * ‖ψ x‖) ^ 2 ≤ B ^ 2 * b.indicator (fun x => ‖ψ x‖ ^ 2) x := by
      by_cases hx : x ∈ b
      · rw [Set.indicator_of_mem hx, mul_pow]
        gcongr
        exact (le_abs_self _).trans (hB x hx)
      · have : g x = 0 := by simp [g, h4 x (by simpa [b] using hx)]
        rw [Set.indicator_of_notMem hx, this]
        simp
    have h10 := pow_le_pow_left₀ (by positivity) h8 2
    beta_reduce
    nlinarith [sq_nonneg ((1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply ψ x‖ - g x * ‖ψ x‖)]
  have e3 := mul_le_mul_of_nonneg_left e1 (sq_nonneg c)
  have e4 := k3.trans e2
  beta_reduce at e4
  rw [mul_add] at e3
  rw [add_mul]
  linarith

/-- **Lemma 4.11 of the paper**: if `K_d(𝔤) = 0`, the exterior estimate holds for all
gauge-invariant test functions, without the condition on the support. -/
theorem exterior_of_zero (hQ : Q.IsOne) (hθ : IsCliffordRep θ) (h0 : Q.zero C θ = ⊥)
    (h : Q.ExteriorFar C θ) : Q.Exterior C θ := by
  have hG := hQ.isGood
  obtain ⟨c, B, R, hc, hB, h⟩ := h.exists_bound hG
  by_contra hcon
  rw [Exterior] at hcon
  push Not at hcon
  choose f hf hfc hinv hlt using fun n : ℕ => hcon ((n : ℝ) + 1)⁻¹ (by positivity)
  set I : ℕ → ℝ := fun n => ∫ x, ‖f n x‖ ^ 2
  have hI (n) : 0 < I n := by
    refine lt_of_le_of_ne (by positivity) fun h1 => (hlt n).not_ge ?_
    rw [show ∫ x, ‖f n x‖ ^ 2 = I n from rfl, ← h1, mul_zero]
    positivity
  -- the normalized functions
  set r : ℕ → ℝ := fun n => (√(I n))⁻¹
  have hr (n) : r n ^ 2 * I n = 1 := by
    rw [inv_pow, Real.sq_sqrt (hI n).le, inv_mul_cancel₀ (hI n).ne']
  set ψ : ℕ → Bos (Fin d) 𝔤 → S := fun n x => r n • f n x with hψ
  have k1 (n) : ContDiff ℝ ∞ (ψ n) := contDiff_const.smul (hf n)
  have k2 (n) : HasCompactSupport (ψ n) := (hfc n).smul_left (f := fun _ => r n)
  have k3 (n) : FewInvariant C θ (ψ n) := fun u x => by
    rw [fewGauge, hψ, rotOp_fun_smul (χ := fun _ => r n) (by fun_prop)
      ((hf n).differentiable (by simp) x) (by simp)]
    exact (congrArg _ (hinv n u x)).trans (smul_zero _)
  have k4 (n) : ∫ x, ‖ψ n x‖ ^ 2 = 1 := by
    simp only [hψ, norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs, sq_abs]
    exact hr n
  have k5 (n x) : (Q.D C θ 1 0 Q.u).apply (ψ n) x = r n • (Q.D C θ 1 0 Q.u).apply (f n) x := by
    rw [D_one_zero hG.gamma, hψ, superOp_apply_fun_smul _ (χ := fun _ => r n) (by fun_prop)
      ((hf n).differentiable (by simp) x)]
    simp
  have k6 (n) : ∫ x, ((1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply (ψ n) x‖) ^ 2 ≤
      ((n : ℝ) + 1)⁻¹ ^ 2 := by
    have h1 (x : Bos (Fin d) 𝔤) : ((1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply (ψ n) x‖) ^ 2 =
        r n ^ 2 * ((1 + ‖x‖) * ‖(Q.D C θ 1 0 Q.u).apply (f n) x‖) ^ 2 := by
      rw [k5, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring
    simp only [h1, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hlt n).le (sq_nonneg _)).trans (le_of_eq ?_)
    rw [mul_left_comm, hr n, mul_one]
  have k7 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.pow 2
  have k8 := squeeze_zero (fun n => by positivity) k6 k7
  -- they tend to zero on every ball
  obtain ⟨j, hj, hloc⟩ := exists_subseq_tendsto_zero hQ hθ h0 k1 k2 k3 k4 <|
    squeeze_zero (fun n => by positivity) (fun n => by
      refine integral_mono ?_ (integrable_weight hG (k1 n) (k2 n) (by fun_prop)) fun x => ?_
      · simpa using integrable_weight (C := C) (θ := θ) hG (k1 n) (k2 n) (w := fun _ => 1)
          continuous_const
      · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg x])) k8
  have k9 := ((k8.comp hj.tendsto_atTop).const_mul 2).add ((hloc R).const_mul B)
  rw [mul_zero, mul_zero, add_zero] at k9
  refine (sq_pos_of_pos hc).not_ge (ge_of_tendsto' k9 fun k => ?_)
  simpa only [k4, mul_one, Function.comp_apply] using h _ (k1 (j k)) (k2 (j k)) (k3 (j k))

end Theory

end LeanD0D4
