/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Manifold.Riemannian.Hypersurface

/-!
# The area of a closed hypersurface is finite

`IsHypersurface I S` says that the closed set `S` is locally `{f = 0}` for a smooth function `f`
with `df ≠ 0`. Near each of its points `S` is mapped by a linear projection in a chart to a
hyperplane, and the inverse of this map is Lipschitz. So the `(n - 1)`-dimensional Hausdorff
measure of a compact piece of `S` is finite.

## Main statements

* `IsCompact.euclideanHausdorffMeasure_lt_top_of_local`: a compact set that is locally mapped to a
  Euclidean space of dimension `d`, with a Lipschitz inverse, has a finite `d`-dimensional measure.
* `IsLocalEquation.contDiffOn_comp_symm`, `IsLocalEquation.fderiv_ne_zero`: a local equation in a
  chart.
* `IsHypersurface.euclideanHausdorffMeasure_lt_top`: the area of a closed hypersurface of a compact
  Riemannian manifold is finite; `IsHypersurface.euclideanHausdorffMeasure_eq_zero`: its volume
  is `0`.
-/

open Set Filter Manifold Bundle MeasureTheory Metric Module
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Sets with Lipschitz parametrisations -/

/-- A compact set `S` has a finite `d`-dimensional measure, if near each of its points there is a
map `Q` to a Euclidean space of dimension `d` with bounded values that does not decrease the
distances of points of `S` by more than a constant factor. -/
theorem IsCompact.euclideanHausdorffMeasure_lt_top_of_local {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : IsCompact S) {d : ℕ}
    (h : ∀ x ∈ S, ∃ T ∈ 𝓝[S] x, ∃ (Q : X → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      Bornology.IsBounded (Q '' T) ∧ ∀ a ∈ T, ∀ b ∈ T, edist a b ≤ K * edist (Q a) (Q b)) :
    μHE[d] S < ⊤ := by
  refine hS.measure_lt_top_of_nhdsWithin fun x hx => ?_
  obtain ⟨T, hT, Q, K, hb, hQ⟩ := h x hx
  refine ⟨T, hT, ?_⟩
  have : Nonempty X := ⟨x⟩
  have hinj : InjOn Q T := fun a ha b hb hab => by
    have h1 := hQ a ha b hb
    rw [hab, edist_self, mul_zero] at h1
    exact edist_le_zero.1 h1
  have h1 : LipschitzOnWith K (Function.invFunOn Q T) (Q '' T) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hinj.leftInvOn_invFunOn ha, hinj.leftInvOn_invFunOn hb]
    exact hQ a ha b hb
  have h2 : Function.invFunOn Q T '' (Q '' T) = T := hinj.invFunOn_image Subset.rfl
  have h3 := h1.euclideanHausdorffMeasure_image_le d
  rw [h2, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h3
  exact h3.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hb.measure_lt_top)

/-! ### A local equation in a chart -/

section chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U : Set M} {f : M → ℝ} {e : OpenPartialHomeomorph M E}

/-- A local equation of a hypersurface is a smooth function in every smooth chart. -/
theorem IsLocalEquation.contDiffOn_comp_symm (h : IsLocalEquation I S U f)
    (he : IsSmoothChart I e) : ContDiffOn ℝ ∞ (f ∘ e.symm) (chartSet e U) :=
  contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn.comp (he.2.mono inter_subset_left)
    fun _ hy => hy.2)

/-- The derivative of a local equation in a chart is not zero. -/
theorem IsLocalEquation.fderiv_ne_zero [IsManifold I ∞ M] (h : IsLocalEquation I S U f)
    (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) (hxU : x ∈ U) :
    fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := by
  intro h0
  refine h.mfderiv_ne x hxU ?_
  have h1 := mvfderiv_eq_fderiv_comp he f hx
  rw [h0, ContinuousLinearMap.zero_comp] at h1
  exact h1

end chart

/-! ### Closed hypersurfaces -/

section area

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [EMetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsManifold I ∞ M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {S U : Set M} {f : M → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Near a point of a hypersurface there is a map to `ℝⁿ⁻¹` that does not decrease the distances
of its points by more than a constant factor. -/
theorem IsLocalEquation.exists_projection (h : IsLocalEquation I S U f) {x : M} (hxU : x ∈ U)
    {d : ℕ} (hd : finrank ℝ E = d + 1) :
    ∃ T ∈ 𝓝[S] x, ∃ (Q : M → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      Bornology.IsBounded (Q '' T) ∧ ∀ a ∈ T, ∀ b ∈ T, edist a b ≤ K * edist (Q a) (Q b) := by
  obtain ⟨e, he, hx, -, hL⟩ := exists_chart_lipschitz I x
  let L := fderiv ℝ (f ∘ e.symm) (e x)
  have hL0 : L ≠ 0 := h.fderiv_ne_zero he hx hxU
  have hxΩ : e x ∈ chartSet e U := mem_chartSet_of_mem hx hxU
  have hΩ : IsOpen (chartSet e U) := isOpen_chartSet e h.isOpen
  have hstrict : HasStrictFDerivAt (f ∘ e.symm) L (e x) :=
    ((h.contDiffOn_comp_symm he).contDiffAt (hΩ.mem_nhds hxΩ)).hasStrictFDerivAt_fderiv (by simp)
  -- the projection to the kernel of the derivative
  let N : Submodule ℝ E := LinearMap.ker L.toLinearMap
  have hN : finrank ℝ N = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have h2 : LinearMap.range L.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective (fun h3 => hL0 (ContinuousLinearMap.ext
        fun v => LinearMap.congr_fun h3 v)))
    rw [h2, finrank_top, Module.finrank_self, hd] at h1
    change finrank ℝ (LinearMap.ker L.toLinearMap) = d
    omega
  let ι : N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ N).reindex (finCongr hN)).repr
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ι.toContinuousLinearEquiv.toContinuousLinearMap ∘L N.orthogonalProjectionOnto
  have hker : LinearMap.ker (L.prod P).toLinearMap = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h1 : L v = 0 ∧ P v = 0 := Prod.ext_iff.1 (LinearMap.mem_ker.1 hv)
    have h2 : N.orthogonalProjectionOnto v = 0 := ι.map_eq_zero_iff.1 h1.2
    have h3 : (N.orthogonalProjectionOnto v : E) = v :=
      Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_ker.2 h1.1)
    rw [← h3, h2]
    rfl
  obtain ⟨C, hC0, hC⟩ := LinearMap.exists_antilipschitzWith _ hker
  -- near `e x` the function `f` is nearly linear
  have hsmall : ∀ᶠ p in 𝓝 (e x, e x), ‖(f ∘ e.symm) p.1 - (f ∘ e.symm) p.2 - L (p.1 - p.2)‖ ≤
      (2 * C : ℝ)⁻¹ * ‖p.1 - p.2‖ := hstrict.isLittleO.def (by positivity)
  rw [nhds_prod_eq] at hsmall
  obtain ⟨W, hW, hsmall⟩ := (eventually_prod_self_iff
    (r := fun a b => ‖(f ∘ e.symm) a - (f ∘ e.symm) b - L (a - b)‖ ≤ (2 * C : ℝ)⁻¹ * ‖a - b‖)).1
      hsmall
  obtain ⟨r, ⟨-, -, hr⟩, hr0⟩ := ((hL 2 one_lt_two).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  let V : Set E := W ∩ chartSet e U ∩ ball (e x) r
  have hV : V ∈ 𝓝 (e x) := inter_mem (inter_mem hW (hΩ.mem_nhds hxΩ)) (ball_mem_nhds _ hr0)
  let T : Set M := S ∩ (e.source ∩ e ⁻¹' V)
  have hT : T ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hV)))
  refine ⟨T, hT, fun y => P (e y), 2 * (2 * C), ?_, ?_⟩
  · refine (P.lipschitzWith.isBounded_image (isBounded_ball (x := e x) (r := r))).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨e y, hy.2.2.2, rfl⟩
  · intro a ha b hb
    have hfa : (f ∘ e.symm) (e a) = 0 := by
      rw [Function.comp_apply, e.left_inv ha.2.1]
      exact (h.eq_zero a (by have := ha.2.2.1.2.2; rwa [mem_preimage, e.left_inv ha.2.1] at this)).1
        ha.1
    have hfb : (f ∘ e.symm) (e b) = 0 := by
      rw [Function.comp_apply, e.left_inv hb.2.1]
      exact (h.eq_zero b (by have := hb.2.2.1.2.2; rwa [mem_preimage, e.left_inv hb.2.1] at this)).1
        hb.1
    have h1 := hsmall (e a) ha.2.2.1.1 (e b) hb.2.2.1.1
    rw [hfa, hfb, sub_zero, zero_sub, norm_neg] at h1
    have h2 := hC.le_mul_dist (e a) (e b)
    have hC' : (0 : ℝ) < C := hC0
    -- the distance in the chart
    have h3 : dist (e a) (e b) ≤ 2 * C * dist (P (e a)) (P (e b)) := by
      have h4 : dist ((L.prod P) (e a)) ((L.prod P) (e b)) =
          max ‖L (e a - e b)‖ (dist (P (e a)) (P (e b))) := by
        rw [Prod.dist_eq]
        simp [dist_eq_norm, map_sub]
      change dist (e a) (e b) ≤ C * dist ((L.prod P) (e a)) ((L.prod P) (e b)) at h2
      rw [h4] at h2
      rcases le_total ‖L (e a - e b)‖ (dist (P (e a)) (P (e b))) with h5 | h5
      · rw [max_eq_right h5] at h2
        nlinarith [mul_nonneg hC'.le (dist_nonneg (x := P (e a)) (y := P (e b)))]
      · rw [max_eq_left h5] at h2
        have h6 : dist (e a) (e b) ≤ 1 / 2 * dist (e a) (e b) := by
          refine h2.trans ((mul_le_mul_of_nonneg_left h1 hC'.le).trans_eq ?_)
          rw [dist_eq_norm]
          field_simp
        have h7 : dist (e a) (e b) = 0 := by linarith [dist_nonneg (x := e a) (y := e b)]
        rw [h7]
        positivity
    have h5 : edist (e a) (e b) ≤ (2 * C : ℝ≥0) * edist (P (e a)) (P (e b)) := by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h3
    have h6 := hr (ball_subset_closedBall ha.2.2.2) (ball_subset_closedBall hb.2.2.2)
    rw [e.left_inv ha.2.1, e.left_inv hb.2.1] at h6
    calc edist a b ≤ (2 : ℝ≥0) * edist (e a) (e b) := h6
      _ ≤ (2 : ℝ≥0) * ((2 * C : ℝ≥0) * edist (P (e a)) (P (e b))) := by gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.coe_mul]

/-- **A closed hypersurface of a compact Riemannian manifold has finite area.** -/
theorem IsHypersurface.euclideanHausdorffMeasure_lt_top [CompactSpace M] (hS : IsHypersurface I S)
    {d : ℕ} (hd : finrank ℝ E = d + 1) : μHE[d] S < ⊤ := by
  refine hS.1.isCompact.euclideanHausdorffMeasure_lt_top_of_local fun x hx => ?_
  obtain ⟨U, f, hxU, h⟩ := hS.2 x hx
  exact h.exists_projection hxU hd

/-- A closed hypersurface of a compact Riemannian manifold has volume `0`. -/
theorem IsHypersurface.euclideanHausdorffMeasure_eq_zero [CompactSpace M]
    (hS : IsHypersurface I S) {d : ℕ} (hd : finrank ℝ E = d + 1) : μHE[d + 1] S = 0 :=
  (Measure.euclideanHausdorffMeasure_zero_or_top (Nat.lt_succ_self d) S).resolve_right
    (hS.euclideanHausdorffMeasure_lt_top hd).ne

end area
