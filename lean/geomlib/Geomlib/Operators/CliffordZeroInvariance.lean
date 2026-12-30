/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordOscillator
import Geomlib.Operators.FirstOrderPi
import Geomlib.Operators.MultiplicationLp
import Geomlib.Sobolev.Rellich

/-!
# Zero vectors are invariant under rotations

Let `D r = θ(E r p + V r)` be finitely many supercharges, and suppose that the generator `R` of a
rotation is a sum of anticommutators, `R = ∑ r, {D r, θ(n r z)}`, with linear maps `n r`. We show:
if a space `K` of common zero vectors of the `D r` in `L²` is invariant under the unitary group of
`R`, then the group acts trivially on `K`.

For test functions `φ` and `ψ` in `K` we have `⟪R φ, ψ⟫ = ∑ r, ⟪θ(n r z) (D r φ), ψ⟫`. We use this
for `φ = χ u` with a cut-off function `χ`, which is `1` for `|z| ≤ k` and `0` for `|z| ≥ 2 k`, and
`u` near an element of `K`. The derivative of `χ` is of order `1 / k`, and `n r z` of order `k`, so
the right side is bounded by the part of the norm of `ψ` in `|z| ≥ k`, which tends to `0`.

## Main statements

* `CliffordModel.zero_le_chargeSpace`: the zero vectors have charge `0`.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap Metric
open scoped LinearPMap ContDiff InnerProductSpace

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {ι : Type*} [Fintype ι] {E : ι → Z →L[ℝ] Θ} {V : ι → Z → Θ}
  {n : ι → Z →L[ℝ] Θ} {A : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ}

/-- The part of the norm outside of the ball of radius `k`. -/
private noncomputable def tail (k : ℕ) (ψ : States Z S) : ℝ :=
  (eLpNorm ψ 2 (volume.restrict (closedBall (0 : Z) k)ᶜ)).toReal

omit [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] in
private theorem tendsto_tail (ψ : States Z S) : Tendsto (fun k => tail k ψ) atTop (𝓝 0) := by
  have h1 := (Lp.memLp ψ).tendsto_eLpNorm_compl_closedBall two_ne_zero ENNReal.ofNat_ne_top
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

private theorem tail_l2Flow (hA : adjoint A = -A) {X : S →L[ℂ] S}
    (hX : ∀ x y, ⟪X x, y⟫_ℂ = -⟪x, X y⟫_ℂ) (k : ℕ) (t : ℝ) (ψ : States Z S) :
    tail k (l2Flow hA hX volume t ψ) = tail k ψ := by
  have hs : MeasurableSet (closedBall (0 : Z) k)ᶜ := measurableSet_closedBall.compl
  have h1 := (spaceFlow hA t).measurePreserving
  have h2 := h1.restrict_preimage hs
  have h3 : spaceFlow hA t ⁻¹' (closedBall (0 : Z) k)ᶜ = (closedBall (0 : Z) k)ᶜ := by
    ext z
    simp
  rw [h3] at h2
  have h4 : eLpNorm (fun z => ψ (spaceFlow hA t z)) 2 (volume.restrict (closedBall (0 : Z) k)ᶜ) =
      eLpNorm ψ 2 (volume.restrict (closedBall (0 : Z) k)ᶜ) :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ).restrict h2
  rw [tail, tail, ← h4]
  refine congrArg _ (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _).restrict
    ((Lp.aestronglyMeasurable ψ).restrict.comp_measurePreserving h2) ?_)
  refine ((coeFn_l2Flow hA hX volume t (ae_eq_refl ψ)).filter_mono
    (ae_mono Measure.restrict_le_self)).mono fun z hz => ?_
  rw [hz, norm_flowFun]

private theorem integral_inner_flowFun (hA : adjoint A = -A) {X : S →L[ℂ] S}
    (hX : ∀ x y, ⟪X x, y⟫_ℂ = -⟪x, X y⟫_ℂ) (t : ℝ) {φ : Z → S} (hφ : MemLp φ 2 volume)
    (ψ : States Z S) :
    ∫ z, ⟪flowFun hA hX t φ z, ψ z⟫_ℂ = ∫ z, ⟪φ z, l2Flow hA hX volume (-t) ψ z⟫_ℂ := by
  have h1 := inner_l2Flow_left hA hX volume t (hφ.toLp φ) ψ
  rw [L2.inner_def, L2.inner_def] at h1
  have h2 := coeFn_l2Flow hA hX volume t hφ.coeFn_toLp
  refine Eq.trans (integral_congr_ae (h2.symm.mono fun z hz => ?_)) (h1.trans
    (integral_congr_ae (hφ.coeFn_toLp.mono fun z hz => ?_)))
  · simp only [hz]
  · simp only [hz]

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℂ S] in
private theorem norm_rep_apply_le (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (v : Θ) (x : S) :
    ‖θ v x‖ ≤ ‖LinearMap.toContinuousLinearMap θ‖ * ‖v‖ * ‖x‖ :=
  (θ v).le_of_opNorm_le ((LinearMap.toContinuousLinearMap θ).le_opNorm v) x

omit [FiniteDimensional ℂ S] in
private theorem continuous_rep_apply {Y : Type*} [TopologicalSpace Y] (θ : Θ →ₗ[ℝ] S →L[ℂ] S)
    {v : Y → Θ} (hv : Continuous v) {φ : Y → S} (hφ : Continuous φ) :
    Continuous fun z => θ (v z) (φ z) :=
  ((LinearMap.toContinuousLinearMap θ).continuous.comp hv).clm_apply hφ

/-- For common zero vectors `ψ` only one half of the anticommutators remains. -/
private theorem integral_inner_rotOp_eq (hθ : IsCliffordRep θ) (hV : ∀ r, Continuous (V r))
    (h : ∀ φ : Z → S, ContDiff ℝ ∞ φ → ∀ z, rotOp θ A B φ z =
      ∑ r, ((superOp θ (E r) (V r)).apply (fun y => θ (n r y) (φ y)) z +
        θ (n r z) ((superOp θ (E r) (V r)).apply φ z)))
    {φ : Z → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {ψ : States Z S}
    (hψ : ∀ r, (ψ, 0) ∈ ((superOp θ (E r) (V r)).closedOp volume).graph) :
    ∫ z, ⟪rotOp θ A B φ z, ψ z⟫_ℂ =
      ∑ r, ∫ z, ⟪θ (n r z) ((superOp θ (E r) (V r)).apply φ z), ψ z⟫_ℂ := by
  have := FiniteDimensional.completeSpace ℂ S
  let Θ' : Θ →L[ℝ] S →L[ℝ] S := LinearMap.toContinuousLinearMap
    ((ContinuousLinearMap.restrictScalarsₗ ℂ S S ℝ ℝ) ∘ₗ θ)
  have hD (r : ι) : (superOp θ (E r) (V r)).IsLocallyBounded volume :=
    isLocallyBounded_superOp (E r) volume (hV r)
  -- the functions `θ(n r z) φ`
  have h1 (r : ι) : ContDiff ℝ ∞ fun y => θ (n r y) (φ y) :=
    (Θ'.contDiff.comp (n r).contDiff).clm_apply hφ
  have h2 (r : ι) : HasCompactSupport fun y => θ (n r y) (φ y) :=
    hc.mono' fun z hz => subset_tsupport _ fun h' => hz (by simp [h'])
  have h3 (r : ι) :
      ∫ z, ⟪(superOp θ (E r) (V r)).apply (fun y => θ (n r y) (φ y)) z, ψ z⟫_ℂ = 0 := by
    have h4 := (FirstOrder.mem_graph_closedOp_iff (hD r)).1 (hψ r) _ (h1 r) (h2 r)
    rw [superOp_formalAdjoint (E r) hθ] at h4
    rw [← h4]
    refine integral_eq_zero_of_ae ((Lp.coeFn_zero S 2 volume).mono fun z hz => ?_)
    simp only [hz, Pi.zero_apply, inner_zero_right]
  have i1 (r : ι) : Integrable fun z =>
      ⟪(superOp θ (E r) (V r)).apply (fun y => θ (n r y) (φ y)) z, ψ z⟫_ℂ :=
    MemLp.integrable_inner ℂ ((hD r).memLp_apply ((h1 r).of_le (by simp)) (h2 r) 2) (Lp.memLp ψ)
  have i2 (r : ι) : Integrable fun z =>
      ⟪θ (n r z) ((superOp θ (E r) (V r)).apply φ z), ψ z⟫_ℂ := by
    have h4 : Continuous ((superOp θ (E r) (V r)).apply φ) :=
      ((superOp θ (E r) (V r)).symbol.continuous.comp (hφ.continuous_fderiv (by simp))).add
        (continuous_rep_apply θ (hV r) hφ.continuous)
    refine MemLp.integrable_inner ℂ ((continuous_rep_apply θ (n r).continuous
      h4).memLp_of_hasCompactSupport ?_) (Lp.memLp ψ)
    exact (hasCompactSupport_superOp_apply (θ := θ) (V := V r) (E r) hc).mono' fun z hz =>
      subset_tsupport _ fun h' => hz (by simp [h'])
  simp only [h φ hφ, sum_inner, inner_add_left]
  rw [integral_finsetSum _ fun r _ => Integrable.fun_add (i1 r) (i2 r)]
  exact Finset.sum_congr rfl fun r _ => by rw [integral_add (i1 r) (i2 r), h3, zero_add]

omit [FiniteDimensional ℂ S] in
/-- The estimate for one supercharge and a function which is cut off at the radius `k`. -/
private theorem exists_norm_integral_le (E n : Z →L[ℝ] Θ) (χ : ℕ → Z → ℝ) {C : ℝ}
    (hχ : ∀ k, ContDiff ℝ ∞ (χ k)) (hχ0 : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ (k : ℕ) x, ‖x‖ ≤ k + 1 → χ k x = 1)
    (hχ2 : ∀ (k : ℕ) x, 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0)
    (hχ3 : ∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ C / (k + 1)) :
    ∃ (a : ℕ → ℝ) (b : ℝ), ∀ (V : Z → Θ), Continuous V → ∀ (k : ℕ) (φ : Z → S) (u w ψ : States Z S),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → u =ᵐ[volume] φ →
        w =ᵐ[volume] (superOp θ E V).apply φ →
          ‖∫ z, ⟪θ (n z) ((superOp θ E V).apply (fun y => χ k y • φ y) z), ψ z⟫_ℂ‖ ≤
            a k * ‖w‖ * ‖ψ‖ + b * ‖u‖ * tail k ψ := by
  set c := ‖LinearMap.toContinuousLinearMap θ‖
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hχ3 0 0)
  refine ⟨fun k => c * ‖n‖ * (2 * (k + 1)), c * ‖n‖ * (2 * C) * (c * ‖E‖),
    fun V hV k φ u w ψ hφ hc hu hw => ?_⟩
  set D := superOp θ E V with hD
  have hs : MeasurableSet (closedBall (0 : Z) k)ᶜ := measurableSet_closedBall.compl
  have hk : (0 : ℝ) < k + 1 := by positivity
  -- the estimate at a point
  have h1 (z : Z) : ‖θ (n z) (D.apply (fun y => χ k y • φ y) z)‖ ≤ c * ‖n‖ * (2 * (k + 1)) *
      ‖D.apply φ z‖ + c * ‖n‖ * (2 * C) * (c * ‖E‖) *
        (closedBall (0 : Z) k)ᶜ.indicator (fun z => ‖φ z‖) z := by
    have h2 : D.apply (fun y => χ k y • φ y) z = χ k z • D.apply φ z +
        D.symbolAt (fderiv ℝ (χ k) z) (φ z) :=
      D.apply_fun_smul ((hχ k).differentiable (by simp) z) (hφ.differentiable (by simp) z)
    have h3 (ξ : Z →L[ℝ] ℝ) (x : S) : ‖D.symbolAt ξ x‖ ≤ c * ‖E‖ * ‖ξ‖ * ‖x‖ := by
      obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ Z).surjective ξ
      change ‖D.symbolVec v x‖ ≤ _
      rw [hD, symbolVec_superOp, _root_.smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul,
        LinearIsometryEquiv.norm_map]
      refine (norm_rep_apply_le θ _ _).trans ?_
      rw [mul_assoc c ‖E‖]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (E.le_opNorm v)
        (norm_nonneg _)) (norm_nonneg _)
    have h4 : 0 ≤ (closedBall (0 : Z) k)ᶜ.indicator (fun z => ‖φ z‖) z :=
      indicator_nonneg (fun _ _ => norm_nonneg _) _
    rcases le_or_gt (2 * ((k : ℝ) + 1)) ‖z‖ with hz | hz
    · have h5 : fderiv ℝ (χ k) z = 0 := IsLocalMin.fderiv_eq_zero (.of_forall fun y => by
        rw [hχ2 k z hz]
        exact (hχ0 k y).1)
      rw [h2, h5, hχ2 k z hz, zero_smul, FirstOrder.symbolAt_zero]
      simp only [_root_.zero_apply, add_zero, map_zero, norm_zero]
      positivity
    · have h5 : ‖D.apply (fun y => χ k y • φ y) z‖ ≤ ‖D.apply φ z‖ + c * ‖E‖ * (C / (k + 1)) *
          (closedBall (0 : Z) k)ᶜ.indicator (fun z => ‖φ z‖) z := by
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (hχ0 k z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ0 k z).2
        · by_cases h6 : z ∈ (closedBall (0 : Z) k)ᶜ
          · rw [indicator_of_mem h6]
            refine (h3 _ _).trans ?_
            gcongr
            exact hχ3 k z
          · have h8 : ‖z‖ ≤ k + 1 := by
              rw [notMem_compl_iff, mem_closedBall_zero_iff] at h6
              linarith
            have h7 : fderiv ℝ (χ k) z = 0 := IsLocalMax.fderiv_eq_zero (.of_forall fun y => by
              rw [hχ1 k z h8]
              exact (hχ0 k y).2)
            rw [h7, FirstOrder.symbolAt_zero, _root_.zero_apply, norm_zero]
            positivity
      calc ‖θ (n z) (D.apply (fun y => χ k y • φ y) z)‖
          ≤ c * (‖n‖ * (2 * (k + 1))) * (‖D.apply φ z‖ + c * ‖E‖ * (C / (k + 1)) *
              (closedBall (0 : Z) k)ᶜ.indicator (fun z => ‖φ z‖) z) := by
            refine (norm_rep_apply_le θ _ _).trans ?_
            gcongr
            exact n.le_of_opNorm_le_of_le le_rfl hz.le
        _ = _ := by
            field_simp
  have hD' : D.IsLocallyBounded volume := isLocallyBounded_superOp E volume hV
  have m1 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have m2 : MemLp (D.apply φ) 2 volume := hD'.memLp_apply (hφ.of_le (by simp)) hc 2
  have m3 : MemLp ψ 2 volume := Lp.memLp ψ
  have e1 : (eLpNorm φ 2 volume).toReal = ‖u‖ := by rw [Lp.norm_def, eLpNorm_congr_ae hu]
  have e2 : (eLpNorm (D.apply φ) 2 volume).toReal = ‖w‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hw]
  have i1 : Integrable (fun z => ‖D.apply φ z‖ * ‖ψ z‖) := m2.norm.integrable_mul m3.norm
  have i2 : Integrable (fun z => ‖φ z‖ * ‖ψ z‖) := m1.norm.integrable_mul m3.norm
  have h2 : ‖∫ z, ⟪θ (n z) (D.apply (fun y => χ k y • φ y) z), ψ z⟫_ℂ‖ ≤
      ∫ z, (c * ‖n‖ * (2 * (k + 1)) * (‖D.apply φ z‖ * ‖ψ z‖) + c * ‖n‖ * (2 * C) * (c * ‖E‖) *
        (closedBall (0 : Z) k)ᶜ.indicator (fun z => ‖φ z‖ * ‖ψ z‖) z) := by
    refine norm_integral_le_of_norm_le ((i1.const_mul _).add ((i2.indicator hs).const_mul _))
      (.of_forall fun z => ?_)
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (h1 z)
      (norm_nonneg _)).trans_eq ?_)
    by_cases hz : z ∈ (closedBall (0 : Z) k)ᶜ
    · simp only [indicator_of_mem hz]
      ring
    · simp only [indicator_of_notMem hz]
      ring
  refine h2.trans ?_
  rw [integral_add (i1.const_mul _) ((i2.indicator hs).const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator hs, mul_assoc _ ‖w‖, mul_assoc _ ‖u‖]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [← e2, Lp.norm_def]
    exact m2.integral_norm_mul_norm_le m3
  · refine ((m1.restrict _).integral_norm_mul_norm_le (m3.restrict _)).trans ?_
    rw [← e1]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono m1.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)) ENNReal.toReal_nonneg

/-- **Zero vectors are invariant under rotations.** The generator is a sum of anticommutators of
the supercharges with operators `θ(n r z)`, `n r` linear. Then it annihilates every state of a
space `K` of common zero vectors, if `K` is invariant under the flow of the generator. -/
theorem zero_le_chargeSpace (hθ : IsCliffordRep θ) (hV : ∀ r, Continuous (V r))
    (hA : adjoint A = -A) (hB : adjoint B = -B)
    (h : ∀ φ : Z → S, ContDiff ℝ ∞ φ → ∀ z, rotOp θ A B φ z =
      ∑ r, ((superOp θ (E r) (V r)).apply (fun y => θ (n r y) (φ y)) z +
        θ (n r z) ((superOp θ (E r) (V r)).apply φ z)))
    {K : Submodule ℂ (States Z S)} (hK : K ≤ ⨅ r, ((superOp θ (E r) (V r)).closedOp volume).ker)
    (hinv : ∀ t, ∀ ψ ∈ K, l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t ψ ∈ K) :
    K ≤ chargeSpace θ A B 0 := by
  have := FiniteDimensional.completeSpace ℂ S
  have hX := hθ.inner_half_cliffordBilin_left hB
  have hgr {ψ : States Z S} (hψ : ψ ∈ K) (r : ι) :
      (ψ, 0) ∈ ((superOp θ (E r) (V r)).closedOp volume).graph := by
    obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 ((Submodule.mem_iInf _).1 (hK hψ) r)
    exact (LinearPMap.mem_graph_iff _).2 ⟨y, rfl, hy⟩
  obtain ⟨χ, C, hχ, hχc, hχ0, hχ1, hχ2, hχ3, hχ4⟩ := exists_radial_cutoff_seq Z
  choose a b hab using fun r => exists_norm_integral_le (S := S) (θ := θ) (E r) (n r) χ hχ hχ0 hχ1
    hχ2 hχ3
  have hχ5 (k : ℕ) : MemLp (χ k) ⊤ (volume : Measure Z) :=
    (hχ k).continuous.memLp_of_hasCompactSupport (hχc k)
  have hR (c : ℝ) (x : S) : c • x = (c : ℂ) • x := (Complex.coe_smul c x).symm
  -- the derivative of the matrix elements along the flow
  have key1 {ψ : States Z S} (hψ : ψ ∈ K) (t : ℝ) (k : ℕ) (φ : Z → S) (u : States Z S)
      (w : ι → States Z S) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : u =ᵐ[volume] φ)
      (hw : ∀ r, w r =ᵐ[volume] (superOp θ (E r) (V r)).apply φ) :
      ‖⟪u, smulLp ℂ (χ k) (hχ5 k) (l2Flow hA hX volume (-t) ψ - ψ)⟫_ℂ‖ ≤
        (∑ r, (a r k * ‖w r‖ * ‖ψ‖ + b r * ‖u‖ * tail k ψ)) * |t| := by
    set M := ∑ r, (a r k * ‖w r‖ * ‖ψ‖ + b r * ‖u‖ * tail k ψ)
    set g : Z → S := fun y => χ k y • φ y
    have hg : ContDiff ℝ ∞ g := (hχ k).smul hφ
    have hgc : HasCompactSupport g := (hχc k).smul_right
    have m1 : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    have h1 (s : ℝ) : ‖∫ z, ⟪flowFun hA hX s
        (flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B) g) z, ψ z⟫_ℂ‖ ≤ M := by
      have h2 : flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B) g = Complex.I • rotOp θ A B g := by
        rw [rotOp_eq_flowGen, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      have h3 : ∫ z, ⟪flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B) g z,
          l2Flow hA hX volume (-s) ψ z⟫_ℂ =
            -Complex.I * ∫ z, ⟪rotOp θ A B g z, l2Flow hA hX volume (-s) ψ z⟫_ℂ := by
        rw [h2, ← integral_const_mul]
        simp only [Pi.smul_apply, inner_smul_left, Complex.conj_I]
      rw [integral_inner_flowFun hA hX s ((continuous_flowGen (hg.of_le
        (by simp))).memLp_of_hasCompactSupport (hasCompactSupport_flowGen hgc)), h3, norm_mul,
        norm_neg, Complex.norm_I, one_mul, integral_inner_rotOp_eq hθ hV h hg hgc
          (hgr (hinv (-s) ψ hψ))]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (hab r (V r) (hV r) k φ u (w r) _ hφ hc hu (hw r)).trans_eq ?_
      rw [LinearIsometryEquiv.norm_map, tail_l2Flow]
    have h2 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hasDerivAt_integral_inner_flowFun hA hX volume (hg.of_le (by simp)) hgc
        (Lp.memLp ψ) s).hasDerivWithinAt) (fun s _ => h1 s) (mem_univ 0) (mem_univ t)
    have h3 : ⟪u, smulLp ℂ (χ k) (hχ5 k) (l2Flow hA hX volume (-t) ψ - ψ)⟫_ℂ =
        (∫ z, ⟪flowFun hA hX t g z, ψ z⟫_ℂ) - ∫ z, ⟪flowFun hA hX 0 g z, ψ z⟫_ℂ := by
      rw [integral_inner_flowFun hA hX t m1, integral_inner_flowFun hA hX 0 m1, neg_zero,
        l2Flow_zero, ← integral_sub (MemLp.integrable_inner ℂ m1 (Lp.memLp _))
          (MemLp.integrable_inner ℂ m1 (Lp.memLp _)), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu, coeFn_smulLp ℂ (hχ5 k) (l2Flow hA hX volume (-t) ψ - ψ),
        Lp.coeFn_sub (l2Flow hA hX volume (-t) ψ) ψ] with z h4 h5 h6
      rw [h4, h5, h6, Pi.sub_apply, ← inner_sub_right, hR, inner_smul_right,
        show g z = ((χ k z : ℝ) : ℂ) • φ z from hR _ _, inner_smul_left, Complex.conj_ofReal]
    rw [h3]
    simpa using h2
  -- it holds for the zero vectors `η` in place of `φ`
  have key2 {ψ η : States Z S} (hψ : ψ ∈ K) (hη : η ∈ K) (t : ℝ) (k : ℕ) :
      ‖⟪η, smulLp ℂ (χ k) (hχ5 k) (l2Flow hA hX volume (-t) ψ - ψ)⟫_ℂ‖ ≤
        (∑ r, b r) * ‖η‖ * |t| * tail k ψ := by
    have h1 : (η, fun _ : ι => (0 : States Z S)) ∈ FirstOrder.formGraph
        (fun r => superOp θ (E r) (V r)) univ volume :=
      (FirstOrder.mem_formGraph_univ_iff_forall fun r =>
        isLocallyBounded_superOp (E r) volume (hV r)).2 fun r => hgr hη r
    have h2 : IsClosed {p : States Z S × (ι → States Z S) |
        ‖⟪p.1, smulLp ℂ (χ k) (hχ5 k) (l2Flow hA hX volume (-t) ψ - ψ)⟫_ℂ‖ ≤
          (∑ r, (a r k * ‖p.2 r‖ * ‖ψ‖ + b r * ‖p.1‖ * tail k ψ)) * |t|} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h3 := closure_minimal (fun p hp => ?_) h2 h1
    · refine h3.trans_eq ?_
      simp only [norm_zero, mul_zero, zero_mul, zero_add, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    · obtain ⟨φ, -, hφ, hc, h4, h5⟩ := hp
      exact key1 hψ t k φ p.1 p.2 hφ hc h4 h5
  -- the limit for large radius
  have key3 {ψ η : States Z S} (hψ : ψ ∈ K) (hη : η ∈ K) (t : ℝ) :
      ⟪η, l2Flow hA hX volume (-t) ψ - ψ⟫_ℂ = 0 := by
    set ζ := l2Flow hA hX volume (-t) ψ - ψ
    have h1 : Tendsto (fun k => ⟪η, smulLp ℂ (χ k) (hχ5 k) ζ⟫_ℂ) atTop (𝓝 ⟪η, ζ⟫_ℂ) := by
      have h2 (k : ℕ) : ⟪η, smulLp ℂ (χ k) (hχ5 k) ζ⟫_ℂ = ∫ z, χ k z • ⟪η z, ζ z⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ((coeFn_smulLp ℂ (hχ5 k) ζ).mono fun z hz => ?_)
        simp only [hz, hR, inner_smul_right, Complex.real_smul]
      simp only [h2]
      rw [L2.inner_def]
      have i1 := (MemLp.integrable_inner ℂ (Lp.memLp η) (Lp.memLp ζ))
      refine tendsto_integral_of_dominated_convergence (fun z => ‖⟪η z, ζ z⟫_ℂ‖)
        (fun k => (hχ k).continuous.aestronglyMeasurable.smul i1.aestronglyMeasurable) i1.norm
        (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hχ0 k z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ0 k z).2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with k hk
        rw [hχ1 k z (((Nat.le_ceil _).trans (Nat.cast_le.2 hk)).trans (by simp)), one_smul]
    have h2 := le_of_tendsto_of_tendsto' h1.norm
      ((tendsto_tail ψ).const_mul ((∑ r, b r) * ‖η‖ * |t|)) fun k => key2 hψ hη t k
    rw [mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  intro ψ hψ
  refine (mem_chargeSpace_iff hθ hA hB).2 fun t => ?_
  have h1 := key3 hψ (K.sub_mem (hinv t ψ hψ) hψ) (-t)
  rw [neg_neg, inner_self_eq_zero, sub_eq_zero] at h1
  simpa using h1

/-! ### Example -/

section example_oscillator

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The oscillator on `Y`, with one supercharge `D j = θ(b j, 0) p_j - θ(0, b j) y_j` for each
direction. The generator of a rotation of the bosons alone is the sum of the anticommutators of
`D j` with `θ(b j, 0) ⟪b j, A y⟫`. The space `K` is spanned by the ground state, the product of the
Gaussian function and a vector `s`, and it is not zero. -/
example [Nontrivial S] {θ : WithLp 2 (Y × Y) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    {A : Y →L[ℝ] Y} (hA : adjoint A = -A) : ∃ s : S, s ≠ 0 ∧
      ℂ ∙ (memLp_gaussian_smul (Z := Y) s).toLp _ ≤ chargeSpace θ A 0 0 := by
  obtain ⟨s, hs, h⟩ := exists_oscillator_vacuum hθ
  refine ⟨s, hs, ?_⟩
  set b := stdOrthonormalBasis ℝ Y
  let e (j) : WithLp 2 (Y × Y) := WithLp.toLp 2 (b j, 0)
  let f (j) : WithLp 2 (Y × Y) := WithLp.toLp 2 (0, b j)
  have hef (i j) : ⟪f i, e j⟫_ℝ = 0 := by simp [e, f, WithLp.prod_inner_apply]
  refine zero_le_chargeSpace (E := fun j => (innerSL ℝ (b j)).smulRight (e j))
    (V := fun j y => -(⟪b j, y⟫_ℝ • f j)) (n := fun j => (innerSL ℝ (b j) ∘L A).smulRight (e j))
    hθ (fun j => by fun_prop) hA (by simp) (fun φ hφ y => ?_) ?_ fun t ψ hψ => ?_
  · have h0 (j) (x : WithLp 2 (Y × Y)) :
        adjoint ((innerSL ℝ (b j)).smulRight (e j)) x = ⟪e j, x⟫_ℝ • b j := by
      refine ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [inner_smul_left, inner_smul_right, mul_comm, real_inner_comm]
    have h1 (v : Y) : ⟪v, A v⟫_ℝ = 0 := by
      have h2 := ContinuousLinearMap.adjoint_inner_right A v v
      rw [hA, neg_apply, inner_neg_right, real_inner_comm] at h2
      rw [real_inner_comm]
      linarith
    have h2 (j) : ((innerSL ℝ (b j) ∘L A).smulRight (e j)) ∘L
        adjoint ((innerSL ℝ (b j)).smulRight (e j)) = 0 :=
      ContinuousLinearMap.ext fun x => by simp [h0, h1]
    have h3 (j) := superOp_anticomm_mul (E := (innerSL ℝ (b j)).smulRight (e j))
      (V := fun y => -(⟪b j, y⟫_ℝ • f j)) (n := (innerSL ℝ (b j) ∘L A).smulRight (e j)) hθ
      (hφ.differentiable (by simp) y) (ContinuousLinearMap.differentiableAt _)
    simp only [ContinuousLinearMap.fderiv, h2, map_zero, _root_.zero_apply, smul_zero, sub_zero]
      at h3
    have h4 : A y = ∑ j, ⟪b j, A y⟫_ℝ • b j := by
      conv_lhs => rw [← b.sum_repr (A y)]
      simp only [b.repr_apply_apply]
    have h5 (j) : ‖e j‖ = 1 := by simp [e]
    rw [rotOp_eq_flowGen, Pi.smul_apply, flowGen, map_zero, smul_zero, _root_.zero_apply, add_zero,
      h4, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3]
    simp [h0, h5, hef, inner_smul_left, inner_smul_right]
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_iInf]
    intro j
    rw [LinearPMap.mem_ker_iff_mem_graph]
    refine gaussian_smul_mem_graph (by fun_prop) fun y => ?_
    rw [map_neg, map_smul, neg_apply, ContinuousLinearMap.smulRight_apply, map_smul]
    refine congrArg Neg.neg ?_
    rw [_root_.smul_apply, _root_.smul_apply, smul_comm Complex.I]
    exact congrArg _ (h (b j))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hψ
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
    rw [one_smul]
    refine Lp.ext ((memLp_gaussian_smul s).coeFn_toLp.trans ?_)
    refine EventuallyEq.trans (.of_forall fun y => ?_) (coeFn_l2Flow hA
      (hθ.inner_half_cliffordBilin_left (by simp)) volume t (memLp_gaussian_smul s).coeFn_toLp).symm
    simp [flowFun, valueFlow_apply, gaussian]

end example_oscillator

end CliffordModel
