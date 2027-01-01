/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.EuclideanHeatKernel
import Geomlib.Manifold.Riemannian.CircleManifold
import Geomlib.Manifold.Riemannian.GeodesicPolar
import Geomlib.Manifold.Riemannian.WeakComparison
import Geomlib.Spectral.ClosedManifold
import Geomlib.Spectral.HeatComparison
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The lower bound of Cheeger and Yau for the heat kernel

Let `M` be a closed Riemannian manifold of dimension `n` with `Ric ≥ 0`, with the distance `d`. Its
heat kernel is at least the heat kernel `E_s(d(y, z))` of `ℝⁿ`, taken at the distance of the two
points.

The function `z ↦ E_s(d(y, z))` is a subsolution of the heat equation in the weak sense, because
`Δ d² ≤ 2n`, and its integral is at most `1`. The comparison of a subsolution with the heat
semigroup is `MetricMeasure.IsEigenbasis.integral_mul_le_heat`.

## Main statements

* `IsClosedRicciNonneg.integral_euclideanHeatKernelDeriv_add_dirichlet_le`: the subsolution.
* `IsClosedRicciNonneg.integral_euclideanHeatKernel_le_one`: the mass is at most `1`.
* `IsClosedRicciNonneg.eventually_integral_mul_euclideanHeatKernel_le`: the means with
  `E_s(d(y, z))` for small times.
* `IsClosedRicciNonneg.integral_integral_mul_euclideanHeatKernel_le`: **the lower bound**, for an
  arbitrary eigenbasis, tested with bounded measurable functions `≥ 0`.

## References

J. Cheeger, S.-T. Yau, *A lower bound for the heat kernel*, Comm. Pure Appl. Math. 34 (1981).
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Real
open scoped ENNReal NNReal Topology Manifold ContDiff RealInnerProductSpace

noncomputable section

universe w

/-! ### The Euclidean heat kernel at the distance of two points -/

/-- The Euclidean heat kernel at the distance to a point is a Lipschitz function. -/
theorem exists_lipschitzWith_euclideanHeatKernel_dist {X : Type*} [PseudoMetricSpace X] (n : ℕ)
    (y : X) {s : ℝ} (hs : 0 < s) :
    ∃ K, LipschitzWith K fun z => euclideanHeatKernel n s (dist y z) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_euclideanHeatKernel n hs
  exact ⟨K * 1, hK.comp (LipschitzWith.dist_right y)⟩

/-- The product of two Lipschitz functions on a compact space is a Lipschitz function. -/
private theorem exists_lipschitzWith_mul {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {u v : X → ℝ} (hu : ∃ K, LipschitzWith K u) (hv : ∃ K, LipschitzWith K v) :
    ∃ K, LipschitzWith K fun x => u x * v x := by
  obtain ⟨K, hK⟩ := hu
  obtain ⟨L, hL⟩ := hv
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuous.continuousOn
  have hC (x : X) : 0 ≤ A * L + B * K := by
    have := (norm_nonneg _).trans (hA x (mem_univ x))
    have := (norm_nonneg _).trans (hB x (mem_univ x))
    positivity
  refine ⟨(A * L + B * K).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (hC x), Real.dist_eq,
    show u x * v x - u y * v y = u x * (v x - v y) + v y * (u x - u y) by ring]
  have h1 := hK.dist_le_mul x y
  have h2 := hL.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  calc |u x * (v x - v y) + v y * (u x - u y)|
      ≤ |u x| * |v x - v y| + |v y| * |u x - u y| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ A * (L * dist x y) + B * (K * dist x y) := by
        gcongr
        · exact (norm_nonneg _).trans (hA x (mem_univ x))
        · exact hA x (mem_univ x)
        · exact (norm_nonneg _).trans (hB y (mem_univ y))
        · exact hB y (mem_univ y)
    _ = (A * L + B * K) * dist x y := by ring

namespace IsClosedRicciNonneg

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The Euclidean heat kernel at the distance is a subsolution of the heat equation**, if
`Ric ≥ 0`. -/
theorem integral_euclideanHeatKernelDeriv_add_dirichlet_le (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) (y : M) {s : ℝ} (hs : 0 < s) {u : M → ℝ}
    (hu : ∃ K, LipschitzWith K u) (h0 : ∀ x, 0 ≤ u x) :
    ∫ z, euclideanHeatKernelDeriv n s (dist y z) * u z ∂vol n M +
      dirichlet (vol n M) (fun z => euclideanHeatKernel n s (dist y z)) u ≤ 0 := by
  obtain ⟨_, _, _, _, _, _, _, hRic⟩ := hM
  have := _root_.isFiniteMeasure_vol n M
  obtain ⟨e, he, hc, hR⟩ := geodesicPolarCoordinates n M y
  simp only [dist_comm y]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_euclideanHeatKernel_dist n y hs
  simp only [dist_comm y] at hK
  obtain ⟨L, hL⟩ := id hu
  -- the test function `E_s(d) u`
  obtain ⟨A, hA⟩ := exists_lipschitzWith_mul ⟨K, hK⟩ hu
  have hφ0 (x : M) : 0 ≤ euclideanHeatKernel n s (dist x y) * u x :=
    mul_nonneg (euclideanHeatKernel_nonneg n hs _) (h0 x)
  obtain ⟨hi, h1⟩ := hc.neg_integral_dist_mul_inner_gradAt_le he hn hR hRic hA hφ0
    (HasCompactSupport.of_compactSpace _)
  have hφi : Integrable (fun x => euclideanHeatKernel n s (dist x y) * u x) (vol n M) :=
    hA.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφi2 : Integrable
      (fun x => dist x y ^ 2 / (4 * s ^ 2) * (euclideanHeatKernel n s (dist x y) * u x))
      (vol n M) :=
    Continuous.integrable_of_hasCompactSupport (by have := hA.continuous; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  -- the two gradients
  have h2 : (fun x => ⟪gradAt (𝓡 n) (fun x => euclideanHeatKernel n s (dist x y)) x,
      gradAt (𝓡 n) u x⟫) =ᵐ[vol n M] fun x => -(4 * s)⁻¹ * (2 * dist x y *
        ⟪gradAt (𝓡 n) (fun x => euclideanHeatKernel n s (dist x y) * u x) x,
          gradAt (𝓡 n) (fun x => dist x y) x⟫) -
        dist x y ^ 2 / (4 * s ^ 2) * (euclideanHeatKernel n s (dist x y) * u x) := by
    filter_upwards [hK.ae_mdifferentiableAt_vol (n := n), hL.ae_mdifferentiableAt_vol (n := n),
      (LipschitzWith.dist_left y).ae_mdifferentiableAt_vol (n := n),
      ae_norm_gradAt_dist_eq_one hn y] with x hx1 hx2 hx3 hx4
    have h3 := gradAt_comp (u := fun x => dist x y)
      (hasDerivAt_euclideanHeatKernel_radius n s (dist x y)).differentiableAt hx3
    rw [(hasDerivAt_euclideanHeatKernel_radius n s (dist x y)).deriv] at h3
    have h4 : ⟪gradAt (𝓡 n) (fun x => euclideanHeatKernel n s (dist x y) * u x) x,
        gradAt (𝓡 n) (fun x => dist x y) x⟫ =
        euclideanHeatKernel n s (dist x y) *
            ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) (fun x => dist x y) x⟫ +
          u x * ⟪gradAt (𝓡 n) (fun x => euclideanHeatKernel n s (dist x y)) x,
            gradAt (𝓡 n) (fun x => dist x y) x⟫ := by
      rw [inner_gradAt, inner_gradAt, inner_gradAt, mvfderiv_fun_mul hx1 hx2]
      rfl
    rw [h4, h3, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx4,
      real_inner_comm (gradAt (𝓡 n) u x)]
    field_simp
    ring
  rw [dirichlet_eq_integral_inner_gradAt hK hL, integral_congr_ae h2,
    integral_sub (hi.const_mul _) hφi2, integral_const_mul]
  have h3 : ∫ z, euclideanHeatKernelDeriv n s (dist z y) * u z ∂vol n M =
      (∫ x, dist x y ^ 2 / (4 * s ^ 2) * (euclideanHeatKernel n s (dist x y) * u x) ∂vol n M) -
        n / (2 * s) * ∫ x, euclideanHeatKernel n s (dist x y) * u x ∂vol n M := by
    rw [← integral_const_mul, ← integral_sub hφi2 (hφi.const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [euclideanHeatKernelDeriv]
    ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (4 * s)⁻¹)
  have h5 : (4 * s)⁻¹ * (2 * n * ∫ x, euclideanHeatKernel n s (dist x y) * u x ∂vol n M) =
      n / (2 * s) * ∫ x, euclideanHeatKernel n s (dist x y) * u x ∂vol n M := by
    field_simp
    ring
  rw [h5, mul_neg] at h4
  linarith

/-- **The mass of the Euclidean heat kernel at the distance is at most `1`**, if `Ric ≥ 0`. -/
theorem integral_euclideanHeatKernel_le_one (hn : 0 < n) (hM : IsClosedRicciNonneg n M)
    (y : M) {s : ℝ} (hs : 0 < s) : ∫ z, euclideanHeatKernel n s (dist y z) ∂vol n M ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, hRic⟩ := hM
  obtain ⟨e, he, hc, hR⟩ := geodesicPolarCoordinates n M y
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) y :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y)) (Equiv.refl _)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  have hS : MeasurableSet (ι ⁻¹' segmentDomain e) :=
    (hc.isOpen.preimage ι.continuous).measurableSet
  have h1 : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel n s (dist y z)) ∂vol n M ≤ 1 := by
    rw [hc.lintegral_eq he ι]
    calc _ ≤ ∫⁻ w in ι ⁻¹' segmentDomain e, ENNReal.ofReal (euclideanHeatKernel n s ‖w‖) := by
          refine setLIntegral_mono_ae' hS ?_
          have h2 : ∀ᵐ w : EuclideanSpace ℝ (Fin n), w ≠ 0 := by simp [ae_iff]
          filter_upwards [h2] with w hw0 hw
          have hw1 : 0 < ‖w‖ := norm_pos_iff.2 hw0
          have h3 : ‖w‖ • (‖w‖⁻¹ • ι w) = ι w := smul_inv_smul₀ hw1.ne' _
          have h4 := hc.indicator_jacobianAt_le_one he hR hRic (v := ‖w‖⁻¹ • ι w)
            (by rw [norm_smul, ι.norm_map, norm_inv, norm_norm, inv_mul_cancel₀ hw1.ne']) hw1
          rw [h3, indicator_of_mem (show ι w ∈ segmentDomain e from hw)] at h4
          rw [he.dist_eq hw, ι.norm_map]
          exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 h4)
      _ ≤ ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel n s ‖w‖) := setLIntegral_le_lintegral _ _
      _ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_euclideanHeatKernel_norm finrank_euclideanSpace_fin hs)
            (.of_forall fun w => euclideanHeatKernel_nonneg n hs _),
            integral_euclideanHeatKernel_norm finrank_euclideanSpace_fin hs, ENNReal.ofReal_one]
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun z => euclideanHeatKernel_nonneg n hs _)
    ((continuous_euclideanHeatKernel n s).comp (by fun_prop)).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (h1.trans_eq ENNReal.ofReal_one.symm)

/-- **The means with the Euclidean heat kernel** at the distance are asymptotically at most the
function, uniformly in the point. -/
theorem eventually_integral_mul_euclideanHeatKernel_le (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) {a : M → ℝ} (ha : Continuous a) (h0 : ∀ x, 0 ≤ a x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z,
      ∫ y, a y * euclideanHeatKernel n s (dist y z) ∂vol n M ≤ a z + ε := by
  have hfin := hM.isFiniteMeasure_vol
  have hcs : CompactSpace M := hM.1
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous ha) (ε / 2) (half_pos hε)
  have h2 := (tendsto_euclideanHeatKernel_nhdsGT_zero n hδ.ne').const_mul
    (|A| * (vol n M).real univ)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with s h3 hs z
  have hs0 : 0 < s := hs
  have hE : Continuous fun y : M => euclideanHeatKernel n s (dist y z) :=
    (continuous_euclideanHeatKernel n s).comp (by fun_prop)
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f (vol n M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h4 := integral_euclideanHeatKernel_le_one hn hM z hs0
  simp only [dist_comm z] at h4
  calc ∫ y, a y * euclideanHeatKernel n s (dist y z) ∂vol n M
      ≤ ∫ y, ((a z + ε / 2) * euclideanHeatKernel n s (dist y z) +
          |A| * euclideanHeatKernel n s δ) ∂vol n M := by
        refine integral_mono (hint (ha.mul hE))
          (((hint hE).const_mul _).add (integrable_const _)) fun y => ?_
        have h5 := euclideanHeatKernel_nonneg n hs0 (dist y z)
        have h6 := euclideanHeatKernel_nonneg n hs0 δ
        have h7 : a y ≤ |A| := (le_abs_self _).trans ((hA y (mem_univ y)).trans (le_abs_self _))
        rcases lt_or_ge (dist y z) δ with h | h
        · have h8 := h1 h
          rw [Real.dist_eq] at h8
          have h9 : a y ≤ a z + ε / 2 := by linarith [le_abs_self (a y - a z)]
          exact (mul_le_mul_of_nonneg_right h9 h5).trans
            (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) h6))
        · have h8 := euclideanHeatKernel_le_of_le n hs0 hδ.le h
          have h9 : 0 ≤ a z + ε / 2 := by linarith [h0 z]
          exact (mul_le_mul h7 h8 h5 (abs_nonneg _)).trans
            (le_add_of_nonneg_left (mul_nonneg h9 h5))
    _ = (a z + ε / 2) * ∫ y, euclideanHeatKernel n s (dist y z) ∂vol n M +
          |A| * (vol n M).real univ * euclideanHeatKernel n s δ := by
        rw [integral_add ((hint hE).const_mul _) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
        ring
    _ ≤ (a z + ε / 2) * 1 + ε / 2 := by
        have h9 : 0 ≤ a z + ε / 2 := by linarith [h0 z]
        exact add_le_add (mul_le_mul_of_nonneg_left h4 h9) h3.le
    _ = a z + ε := by ring

/-- **The lower bound for the heat semigroup**, tested with continuous functions: if `u` is the
function `b` after the time `τ`, then `∫ E_τ(d(y, z)) b(z) dz ≤ u(y)` in the weak sense. -/
theorem integral_mul_euclideanHeatKernel_le_of_continuous (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) {φ : ℕ → M → ℝ} {l : ℕ → ℝ} (h : IsEigenbasis (vol n M) φ l)
    (hE : HasEnergySeries (vol n M) φ l) {b u : M → ℝ} (hb : MemLp b 2 (vol n M))
    (hb0 : ∀ x, 0 ≤ b x) {τ : ℝ} (hτ : 0 < τ) (hu : MemLp u 2 (vol n M))
    (hub : ∀ i, ∫ x, φ i x * u x ∂vol n M = exp (-(τ * l i)) * ∫ x, φ i x * b x ∂vol n M)
    {a : M → ℝ} (ha : Continuous a) (h0 : ∀ x, 0 ≤ a x) :
    ∫ y, a y * ∫ z, b z * euclideanHeatKernel n τ (dist y z) ∂vol n M ∂vol n M ≤
      ∫ y, a y * u y ∂vol n M := by
  have hfin := hM.isFiniteMeasure_vol
  have hcs : CompactSpace M := hM.1
  have ha2 : MemLp a 2 (vol n M) :=
    ha.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE2 (s : ℝ) (y : M) :
      MemLp (fun z => euclideanHeatKernel n s (dist y z)) 2 (vol n M) :=
    ((continuous_euclideanHeatKernel n s).comp (by fun_prop)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hB : 0 ≤ ∫ x, b x ∂vol n M := integral_nonneg hb0
  -- the bound with the time `s` in the place of `0`
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∫ y, a y * ∫ z, b z * euclideanHeatKernel n τ (dist y z) ∂vol n M ∂vol n M ≤
        (∑' i, exp (-((τ - s) * l i)) *
          ((∫ x, φ i x * a x ∂vol n M) * ∫ x, φ i x * b x ∂vol n M)) +
          ε * ∫ x, b x ∂vol n M := by
    filter_upwards [hM.eventually_integral_mul_euclideanHeatKernel_le hn ha h0 hε,
      Ioo_mem_nhdsGT hτ] with s h1 hs
    obtain ⟨β, hβ, hβ0, hβ1, hβ2⟩ := h.exists_heat hE hb (.of_forall hb0) (sub_nonneg.2 hs.2.le)
    -- the comparison on `[s, τ]` for a fixed point `y`
    have h2 (y : M) : ∫ z, b z * euclideanHeatKernel n τ (dist y z) ∂vol n M ≤
        ∫ z, euclideanHeatKernel n s (dist y z) * β z ∂vol n M := by
      obtain ⟨C, hC⟩ := exists_euclideanHeatKernel_taylor n (s₁ := τ) hs.1 (diam (univ : Set M))
      have h3 := h.integral_mul_le_heat hE (v := fun s z => euclideanHeatKernel n s (dist y z))
        (v' := fun s z => euclideanHeatKernelDeriv n s (dist y z)) (C := C) hs.2.le
        (fun t ht => exists_lipschitzWith_euclideanHeatKernel_dist n y (hs.1.trans_le ht.1))
        (fun t _ => (continuous_euclideanHeatKernelDeriv n t).comp (by fun_prop))
        (fun t ht t' ht' x => hC t ht t' ht' _ ⟨dist_nonneg,
          dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)⟩)
        (fun t ht u hu hu0 =>
          hM.integral_euclideanHeatKernelDeriv_add_dirichlet_le hn y (hs.1.trans_le ht.1) hu hu0)
        hb (.of_forall hb0)
      rw [← (h.hasSum_mul_integral (hE2 s y) hβ).tsum_eq]
      simp only [mul_comm (b _)]
      refine h3.trans_eq (tsum_congr fun i => ?_)
      rw [hβ2 i]
      ring
    -- exchange of the integrals
    have hβi : Integrable β (vol n M) := hβ.integrable one_le_two
    have hint : Integrable (Function.uncurry fun y z =>
        a y * (euclideanHeatKernel n s (dist y z) * β z)) ((vol n M).prod (vol n M)) := by
      have h3 : Continuous fun p : M × M => a p.1 * euclideanHeatKernel n s (dist p.1 p.2) :=
        (ha.comp continuous_fst).mul ((continuous_euclideanHeatKernel n s).comp continuous_dist)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h3.continuousOn
      refine ((hβi.comp_snd (vol n M)).bdd_mul h3.aestronglyMeasurable
        (.of_forall fun p => hC p (mem_univ p))).congr (.of_forall fun p => ?_)
      simp only [Function.uncurry]
      ring
    have h4 : ∫ y, a y * ∫ z, euclideanHeatKernel n s (dist y z) * β z ∂vol n M ∂vol n M =
        ∫ z, β z * ∫ y, a y * euclideanHeatKernel n s (dist y z) ∂vol n M ∂vol n M := by
      simp only [← integral_const_mul]
      rw [integral_integral_swap hint]
      exact integral_congr_ae (.of_forall fun z =>
        integral_congr_ae (.of_forall fun y => by simp only []; ring))
    have hβa : Integrable (fun z => a z * β z) (vol n M) := ha2.integrable_mul hβ
    calc ∫ y, a y * ∫ z, b z * euclideanHeatKernel n τ (dist y z) ∂vol n M ∂vol n M
        ≤ ∫ y, a y * ∫ z, euclideanHeatKernel n s (dist y z) * β z ∂vol n M ∂vol n M := by
          refine integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (h0 y)
            (integral_nonneg fun z => mul_nonneg (hb0 z) (euclideanHeatKernel_nonneg n hτ _))) ?_
            (.of_forall fun y => mul_le_mul_of_nonneg_left (h2 y) (h0 y))
          simpa only [Function.uncurry, integral_const_mul] using hint.integral_prod_left
      _ = ∫ z, β z * ∫ y, a y * euclideanHeatKernel n s (dist y z) ∂vol n M ∂vol n M := h4
      _ ≤ ∫ z, (a z * β z + ε * β z) ∂vol n M := by
          refine integral_mono_of_nonneg ?_ (hβa.add (hβi.const_mul ε)) ?_
          · filter_upwards [hβ0] with z hz
            exact mul_nonneg hz (integral_nonneg fun y =>
              mul_nonneg (h0 y) (euclideanHeatKernel_nonneg n hs.1 _))
          · filter_upwards [hβ0] with z hz
            exact (mul_le_mul_of_nonneg_left (h1 z) hz).trans_eq (by ring)
      _ = _ := by
          rw [integral_add hβa (hβi.const_mul ε), integral_const_mul, hβ1,
            ← (h.hasSum_mul_integral ha2 hβ).tsum_eq]
          congr 1
          refine tsum_congr fun i => ?_
          rw [hβ2 i]
          ring
  -- the limit `s → 0`
  have h5 : Tendsto (fun s => ∑' i, exp (-((τ - s) * l i)) *
      ((∫ x, φ i x * a x ∂vol n M) * ∫ x, φ i x * b x ∂vol n M)) (𝓝[>] 0)
      (𝓝 (∫ y, a y * u y ∂vol n M)) := by
    have h6 : ∫ y, a y * u y ∂vol n M = ∑' i, exp (-(τ * l i)) *
        ((∫ x, φ i x * a x ∂vol n M) * ∫ x, φ i x * b x ∂vol n M) := by
      rw [← (h.hasSum_mul_integral ha2 hu).tsum_eq]
      refine tsum_congr fun i => ?_
      rw [hub i]
      ring
    rw [h6]
    refine tendsto_tsum_of_dominated_convergence (h.hasSum_mul_integral ha2 hb).summable.norm
      (fun i => ?_) ?_
    · have h7 : Continuous fun s : ℝ => exp (-((τ - s) * l i)) *
          ((∫ x, φ i x * a x ∂vol n M) * ∫ x, φ i x * b x ∂vol n M) := by fun_prop
      simpa using (h7.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hτ] with s hs i
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 ?_)
      have := mul_nonneg (sub_nonneg.2 hs.2.le) (h.nonneg i)
      linarith
  -- the limit `ε → 0`
  have h6 (ε : ℝ) (hε : 0 < ε) :
      ∫ y, a y * ∫ z, b z * euclideanHeatKernel n τ (dist y z) ∂vol n M ∂vol n M ≤
        ∫ y, a y * u y ∂vol n M + ε * ∫ x, b x ∂vol n M :=
    ge_of_tendsto (h5.add_const _) (key ε hε)
  refine le_of_forall_pos_le_add fun η hη => (h6 (η / (∫ x, b x ∂vol n M + 1))
    (by positivity)).trans ?_
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end IsClosedRicciNonneg

/-- An inequality between integrals with all continuous functions `a ≥ 0` holds for all bounded
measurable functions `a ≥ 0`. -/
theorem integral_mul_le_of_forall_continuous {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ a : X → ℝ, Continuous a → (∀ x, 0 ≤ a x) → ∫ x, a x * f x ∂μ ≤ ∫ x, a x * g x ∂μ)
    {a : X → ℝ} (ha : Measurable a) (hab : ∃ C, ∀ x, 0 ≤ a x ∧ a x ≤ C) :
    ∫ x, a x * f x ∂μ ≤ ∫ x, a x * g x ∂μ := by
  obtain ⟨C, hC⟩ := hab
  have ha2 : MemLp a 2 μ := MemLp.of_bound ha.aestronglyMeasurable C
    (.of_forall fun x => by rw [norm_eq_abs, abs_of_nonneg (hC x).1]; exact (hC x).2)
  -- continuous functions `≥ 0` that approximate `a` in `L²`
  have h1 (k : ℕ) : ∃ c : X → ℝ, Continuous c ∧ (∀ x, 0 ≤ c x) ∧ MemLp c 2 μ ∧
      eLpNorm (c - a) 2 μ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨c, hc1, hc2⟩ := ha2.exists_boundedContinuous_eLpNorm_sub_le (by simp)
      (ε := ((k : ℝ≥0∞) + 1)⁻¹) (by simp)
    refine ⟨fun x => max (c x) 0, c.continuous.max continuous_const, fun x => le_max_right _ _,
      hc2.pos_part, (eLpNorm_mono_ae (hc2.pos_part.sub ha2).aestronglyMeasurable
        (.of_forall fun x => ?_)).trans hc1⟩
    have h2 : max (a x) 0 = a x := max_eq_left (hC x).1
    have h3 := abs_max_sub_max_le_abs (c x) (a x) 0
    rw [h2] at h3
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm (a x)] using h3
  choose c hc hc0 hc2 hca using h1
  have h2 : Tendsto (fun k => eLpNorm (c k - a) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hca
    simpa using (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  -- the integrals converge
  have key {F : X → ℝ} (hF : MemLp F 2 μ) :
      Tendsto (fun k => ∫ x, c k x * F x ∂μ) atTop (𝓝 (∫ x, a x * F x ∂μ)) := by
    refine tendsto_integral_of_L1' (fun x => a x * F x)
      (.of_forall fun k => (hc2 k).integrable_mul hF) ?_
    have h3 : Tendsto (fun k => eLpNorm (c k - a) 2 μ * eLpNorm F 2 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const h2 (.inr hF.eLpNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun k => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      ((hc2 k).sub ha2).aestronglyMeasurable hF.aestronglyMeasurable)
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul]
    ring
  exact le_of_tendsto_of_tendsto' (key hf) (key hg) fun k => h _ (hc k) (hc0 k)

/-- An eigenbasis has infinitely many functions, so a space of one point has none. -/
theorem not_isEigenbasis_of_subsingleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [Subsingleton X] {μ : Measure X} {φ : ℕ → X → ℝ} {l : ℕ → ℝ} : ¬ IsEigenbasis μ φ l := by
  intro h
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · have h1 := h.orthonormal 0 0
    simp [Measure.eq_zero_of_isEmpty μ] at h1
  · have h1 (i k : ℕ) : φ i p * φ k p * μ.real univ = if i = k then 1 else 0 := by
      rw [← h.orthonormal i k]
      have h2 : (fun x => φ i x * φ k x) = fun _ => φ i p * φ k p := funext fun x => by
        rw [Subsingleton.elim x p]
      rw [h2, integral_const, smul_eq_mul, mul_comm]
    have h2 := h1 0 0
    have h3 := h1 0 1
    have h4 := h1 1 1
    norm_num at h2 h3 h4
    rcases h3 with (h5 | h5) | h5
    · simp [h5] at h2
    · simp [h5] at h4
    · simp [h5] at h2

/-- **The lower bound of Cheeger and Yau for the heat kernel** of a closed manifold with `Ric ≥ 0`:
`p_τ(y, z) ≥ (4πτ)^{-n/2} exp (-d(y, z)² / 4τ)`. The heat kernel `p_τ` is the series
`∑ exp (-τ l i) φ i (y) φ i (z)` for an arbitrary eigenbasis; the inequality is tested with bounded
measurable functions `a ≥ 0` of `y` and `b ≥ 0` of `z`. -/
theorem IsClosedRicciNonneg.integral_integral_mul_euclideanHeatKernel_le {n : ℕ} {M : Type w}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciNonneg n M)
    {φ : ℕ → M → ℝ} {l : ℕ → ℝ} (hφ : IsEigenbasis (vol n M) φ l) {a b : M → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hab : ∃ C, ∀ x, 0 ≤ a x ∧ a x ≤ C)
    (hbb : ∃ C, ∀ x, 0 ≤ b x ∧ b x ≤ C) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y, ∫ z, a y * b z * euclideanHeatKernel n τ (dist y z) ∂vol n M ∂vol n M ≤
      ∑' i, exp (-(τ * l i)) * (∫ x, a x * φ i x ∂vol n M) * ∫ x, b x * φ i x ∂vol n M := by
  have hM' := hM
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM'
  have := hM.isFiniteMeasure_vol
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton M := by
      have : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
      exact subsingleton_of_univ_subsingleton isPreconnected_univ.subsingleton
    exact absurd hφ not_isEigenbasis_of_subsingleton
  have := nontrivial_of_dim_ne_zero n M hn.ne'
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  obtain ⟨ψ, m, hψ, -, -, -, -, -, -, hE⟩ := exists_isEigenbasis_vol n M
  obtain ⟨Ca, hCa⟩ := hab
  obtain ⟨Cb, hCb⟩ := hbb
  have hb2 : MemLp b 2 (vol n M) := MemLp.of_bound hb.aestronglyMeasurable Cb
    (.of_forall fun x => by rw [norm_eq_abs, abs_of_nonneg (hCb x).1]; exact (hCb x).2)
  have ha2 : MemLp a 2 (vol n M) := MemLp.of_bound ha.aestronglyMeasurable Ca
    (.of_forall fun x => by rw [norm_eq_abs, abs_of_nonneg (hCa x).1]; exact (hCa x).2)
  obtain ⟨u, hu, -, -, hub⟩ := hψ.exists_heat hE hb2 (.of_forall fun x => (hCb x).1) hτ.le
  have hg : MemLp (fun y => ∫ z, b z * euclideanHeatKernel n τ (dist y z) ∂vol n M) 2
      (vol n M) := by
    refine MemLp.of_bound (C := ∫ z, Cb * (4 * π * τ) ^ (-(n / 2 : ℝ)) ∂vol n M) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have h1 : Measurable fun q : M × M => b q.2 * euclideanHeatKernel n τ (dist q.1 q.2) :=
        (hb.comp measurable_snd).mul
          ((measurable_euclideanHeatKernel n τ).comp measurable_dist)
      exact h1.stronglyMeasurable.integral_prod_right.measurable
    · refine .of_forall fun y => norm_integral_le_of_norm_le (integrable_const _)
        (.of_forall fun z => ?_)
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hCb z).1,
        abs_of_nonneg (euclideanHeatKernel_nonneg n hτ _)]
      exact mul_le_mul (hCb z).2 (euclideanHeatKernel_le n hτ _)
        (euclideanHeatKernel_nonneg n hτ _) ((hCb z).1.trans (hCb z).2)
  calc _ = ∫ y, a y * ∫ z, b z * euclideanHeatKernel n τ (dist y z) ∂vol n M ∂vol n M := by
        simp only [mul_assoc, integral_const_mul]
    _ ≤ ∫ y, a y * u y ∂vol n M := integral_mul_le_of_forall_continuous hg hu
        (fun a' h1 h2 => hM.integral_mul_euclideanHeatKernel_le_of_continuous hn hψ hE hb2
          (fun x => (hCb x).1) hτ hu hub h1 h2) ha ⟨Ca, hCa⟩
    _ = ∑' i, (∫ x, φ i x * a x ∂vol n M) * ∫ x, φ i x * u x ∂vol n M :=
        (hφ.hasSum_mul_integral ha2 hu).tsum_eq.symm
    _ = _ := tsum_congr fun i => by
        rw [hφ.integral_mul_eq_exp hψ hb2 hu hub i]
        simp only [mul_comm (φ i _)]
        ring

/-! ### Example: the circle of length `1` -/

/-- On the circle all hypotheses hold: with `a = b = 1` the integral of the Euclidean heat kernel of
the distance is at most the series of the heat kernel. -/
example : ∃ (φ : ℕ → AddCircle (1 : ℝ) → ℝ) (l : ℕ → ℝ),
    IsEigenbasis (vol 1 (AddCircle (1 : ℝ))) φ l ∧ ∀ τ > 0,
      ∫ y, ∫ z, 1 * 1 * euclideanHeatKernel 1 τ (dist y z) ∂vol 1 (AddCircle (1 : ℝ))
          ∂vol 1 (AddCircle (1 : ℝ)) ≤
        ∑' i, exp (-(τ * l i)) * (∫ x, 1 * φ i x ∂vol 1 (AddCircle (1 : ℝ))) *
          ∫ x, 1 * φ i x ∂vol 1 (AddCircle (1 : ℝ)) := by
  have hM : IsClosedRicciNonneg 1 (AddCircle (1 : ℝ)) := isClosedRicciNonneg_addCircle
  obtain ⟨φ, l, h, -⟩ := exists_isEigenbasis one_ne_zero hM
  exact ⟨φ, l, h, fun τ hτ => hM.integral_integral_mul_euclideanHeatKernel_le h measurable_const
    measurable_const ⟨1, fun _ => ⟨zero_le_one, le_rfl⟩⟩ ⟨1, fun _ => ⟨zero_le_one, le_rfl⟩⟩ hτ⟩

end
