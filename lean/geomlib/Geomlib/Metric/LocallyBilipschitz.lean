/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.NearlyIsometricCharts
import Geomlib.Spectral.RoundSphereVolume
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Maps that are nearly isometric near every point

## Main statements

* `HasStrictFDerivAt.exists_bilipschitz`: if the strict derivative at `a` multiplies the norms by
  `c`, then near `a` the map multiplies the distances by a factor between `c / K` and `c K`.
* `exists_openPartialHomeomorph_of_bilipschitz`: the inverse of a parametrization is a chart.
* `HasNearlyIsometricCharts.of_exists`: charts from parametrizations of small balls.
* `vol_univ_of_locally_similar`: a bijection that multiplies the small distances nearly by `c`
  multiplies the volume by `cᵈ`.
* `euclideanHausdorffMeasure_image_le_of_locally`,
  `euclideanHausdorffMeasure_le_image_of_locally`: the volume of the image under an injective map
  that is bi-Lipschitz near every point.
-/

open MeasureTheory Set Filter Metric MetricMeasure Module
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### The derivative -/

/-- If the strict derivative at `a` multiplies the norms by `c`, then near `a` the map multiplies
the distances by a factor between `c / K` and `c K`. -/
theorem HasStrictFDerivAt.exists_bilipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) {c : ℝ} (hc : 0 < c) (h : ∀ x, ‖f' x‖ = c * ‖x‖) {K : ℝ}
    (hK : 1 < K) : ∃ r > 0, ∀ x ∈ ball a r, ∀ y ∈ ball a r,
      c * ‖x - y‖ ≤ K * ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ K * (c * ‖x - y‖) := by
  have hK0 : 0 < K := one_pos.trans hK
  set ε : ℝ := c * (1 - K⁻¹) with hε
  have hK1 : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
  have hε0 : 0 < ε := mul_pos hc (sub_pos.2 hK1)
  obtain ⟨s, hs, h1⟩ := hf.approximates_deriv_on_nhds (c := ⟨ε, hε0.le⟩) (Or.inr hε0)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  have h2 : ‖f x - f y - f' (x - y)‖ ≤ ε * ‖x - y‖ := h1 x (hrs hx) y (hrs hy)
  have h3 := h (x - y)
  have h4 := norm_sub_norm_le (f' (x - y)) (f x - f y)
  have h5 := norm_sub_norm_le (f x - f y) (f' (x - y))
  rw [norm_sub_rev (f' (x - y))] at h4
  have h6 : 0 ≤ c * ‖x - y‖ := by positivity
  constructor
  · have h7 : K⁻¹ * (c * ‖x - y‖) ≤ ‖f x - f y‖ := by
      have : ε * ‖x - y‖ = c * ‖x - y‖ - K⁻¹ * (c * ‖x - y‖) := by rw [hε]; ring
      linarith
    calc c * ‖x - y‖ = K * (K⁻¹ * (c * ‖x - y‖)) := by rw [mul_inv_cancel_left₀ hK0.ne']
      _ ≤ _ := by gcongr
  · have h7 : ε * ‖x - y‖ ≤ (K - 1) * (c * ‖x - y‖) := by
      have h8 : 1 - K⁻¹ ≤ K - 1 := by
        have : 0 ≤ (K - 1) ^ 2 * K⁻¹ := by positivity
        have h9 : (K - 1) ^ 2 * K⁻¹ = K - 1 - (1 - K⁻¹) := by field_simp
        linarith
      calc ε * ‖x - y‖ = (1 - K⁻¹) * (c * ‖x - y‖) := by rw [hε]; ring
        _ ≤ _ := by gcongr
    linarith

/-! ### Charts -/

/-- The inverse of a parametrization is a chart: `f` is bi-Lipschitz on the open set `s`, and the
open set `O` is contained in `f(s)`. The chart has the domain `O`, its inverse is `f`, and it is
Lipschitz with the same constant. -/
theorem exists_openPartialHomeomorph_of_bilipschitz {F X : Type*} [MetricSpace F] [Nonempty F]
    [MetricSpace X] {f : F → X} {s : Set F} (hs : IsOpen s) {O : Set X} (hO : IsOpen O)
    (hOs : O ⊆ f '' s) {K : ℝ≥0}
    (hf : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ K * dist (f a) (f b) ∧ dist (f a) (f b) ≤ K * dist a b) :
    ∃ e : OpenPartialHomeomorph X F, e.source = O ∧ e.target = s ∩ f ⁻¹' O ∧ ⇑e.symm = f ∧
      LipschitzOnWith K e O := by
  have hinj : InjOn f s := fun a ha b hb hab => by
    have h1 := (hf a ha b hb).1
    rw [hab, dist_self, mul_zero] at h1
    exact dist_le_zero.1 h1
  have hL : LipschitzOnWith K f s := LipschitzOnWith.of_dist_le_mul fun a ha b hb =>
    (hf a ha b hb).2
  let G : X → F := Function.invFunOn f s
  have hG : ∀ y ∈ O, G y ∈ s ∧ f (G y) = y := fun y hy =>
    ⟨Function.invFunOn_mem (hOs hy), Function.invFunOn_eq (hOs hy)⟩
  have hGL : LipschitzOnWith K G O := LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
    have h1 := (hf _ (hG a ha).1 _ (hG b hb).1).1
    rwa [(hG a ha).2, (hG b hb).2] at h1
  exact ⟨{  toFun := G
            invFun := f
            source := O
            target := s ∩ f ⁻¹' O
            map_source' := fun y hy => ⟨(hG y hy).1, by rw [mem_preimage, (hG y hy).2]; exact hy⟩
            map_target' := fun a ha => ha.2
            left_inv' := fun y hy => (hG y hy).2
            right_inv' := fun a ha => hinj (hG _ ha.2).1 ha.1 (hG _ ha.2).2
            open_source := hO
            open_target := hL.continuousOn.isOpen_inter_preimage hs hO
            continuousOn_toFun := hGL.continuousOn
            continuousOn_invFun := hL.continuousOn.mono inter_subset_left }, rfl, rfl, rfl, hGL⟩

/-- Charts from parametrizations: if for every `K > 1` the space `X` has near every point a
parametrization by a ball that multiplies the distances by a factor between `1 / K` and `K`, then
`X` has nearly isometric charts. -/
theorem HasNearlyIsometricCharts.of_exists {F X : Type*} [NormedAddCommGroup F] [MetricSpace X]
    (h : ∀ (x : X) (K : ℝ), 1 < K → ∃ (f : F → X) (r : ℝ), f 0 = x ∧ f '' ball 0 r ∈ 𝓝 x ∧
      ∀ a ∈ ball (0 : F) r, ∀ b ∈ ball (0 : F) r,
        ‖a - b‖ ≤ K * dist (f a) (f b) ∧ dist (f a) (f b) ≤ K * ‖a - b‖) :
    HasNearlyIsometricCharts F X := by
  intro x K hK
  obtain ⟨f, r, hf0, hfr, hf⟩ := h x K (by exact_mod_cast hK)
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 hfr
  simp only [← dist_eq_norm] at hf
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_openPartialHomeomorph_of_bilipschitz isOpen_ball hUo hU hf
  refine ⟨e, h1 ▸ hxU, h1 ▸ h4, ?_⟩
  rw [h2, h3]
  exact LipschitzOnWith.of_dist_le_mul fun a ha b hb => (hf a ha.1 b hb.1).2

/-! ### The volume of the image -/

section image

variable {Z W : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [StandardBorelSpace Z] [MetricSpace W] [SecondCountableTopology W]
  [MeasurableSpace W] [BorelSpace W] {f : Z → W} {C : ℝ≥0}

/-- The image under a map that is Lipschitz near every point. -/
private theorem image_le_aux (hf : Continuous f) (hi : Function.Injective f)
    (h : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith C f U) (d : ℕ) (S : Set Z) :
    μHE[d] (f '' S) ≤ (C : ℝ≥0∞) ^ d * μHE[d] S := by
  have he : MeasurableEmbedding f := hf.measurable.measurableEmbedding hi
  have h1 : (μHE[d] : Measure W).comap f ≤ ((C : ℝ≥0∞) ^ d) • (μHE[d] : Measure Z) := by
    refine Measure.le_of_forall_exists_nhds fun x => ?_
    obtain ⟨U, hU, h2⟩ := h x
    refine ⟨U, hU, fun A hA _ => ?_⟩
    rw [he.comap_apply]
    exact (h2.mono hA).euclideanHausdorffMeasure_image_le d
  rw [← he.comap_apply]
  exact h1 S

/-- The image under a map whose inverse is Lipschitz near every point. -/
private theorem le_image_aux (hf : Continuous f) (hi : Function.Injective f)
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ C * dist (f a) (f b)) (d : ℕ) (S : Set Z) :
    μHE[d] S ≤ (C : ℝ≥0∞) ^ d * μHE[d] (f '' S) := by
  have he : MeasurableEmbedding f := hf.measurable.measurableEmbedding hi
  have h1 : (μHE[d] : Measure Z) ≤ ((C : ℝ≥0∞) ^ d) • (μHE[d] : Measure W).comap f := by
    refine Measure.le_of_forall_exists_nhds fun x => ?_
    obtain ⟨U, hU, h2⟩ := h x
    refine ⟨U, hU, fun A hA _ => ?_⟩
    rw [smul_apply, he.comap_apply]
    refine euclideanHausdorffMeasure_le_of_antilipschitzOn (fun a ha b hb => ?_) d
    rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact h2 a (hA ha) b (hA hb)
  rw [← he.comap_apply]
  exact h1 S

variable {D : Set Z}

omit [SecondCountableTopology Z] [StandardBorelSpace Z] in
/-- The Hausdorff measure of a subset does not depend on the surrounding space. -/
private theorem image_coe_aux (S : Set Z) (hS : S ⊆ D) (d : ℕ) :
    μHE[d] ((↑) ⁻¹' S : Set D) = μHE[d] S := by
  rw [← isometry_subtypeVal.euclideanHausdorffMeasure_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hS]

/-- The volume of the image under an injective map that is `C`-Lipschitz near every point. -/
theorem euclideanHausdorffMeasure_image_le_of_locally (hD : MeasurableSet D)
    (hf : ContinuousOn f D) (hi : InjOn f D)
    (h : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∀ a ∈ D ∩ U, ∀ b ∈ D ∩ U, dist (f a) (f b) ≤ C * dist a b) (d : ℕ)
    {S : Set Z} (hS : S ⊆ D) : μHE[d] (f '' S) ≤ (C : ℝ≥0∞) ^ d * μHE[d] S := by
  have := hD.standardBorel
  have h1 := image_le_aux (f := D.domRestrict f) (C := C) hf.domRestrict (injOn_iff_injective.1 hi)
    (fun x => by
      obtain ⟨U, hU, h2⟩ := h x x.2
      exact ⟨Subtype.val ⁻¹' U, preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hU),
        LipschitzOnWith.of_dist_le_mul fun a ha b hb => h2 a ⟨a.2, ha⟩ b ⟨b.2, hb⟩⟩) d ((↑) ⁻¹' S)
  rwa [image_coe_aux S hS, image_domRestrict, inter_eq_left.2 hS] at h1

/-- The volume of the image under an injective map that does not contract the distances by more
than `1 / C` near every point. -/
theorem euclideanHausdorffMeasure_le_image_of_locally (hD : MeasurableSet D)
    (hf : ContinuousOn f D) (hi : InjOn f D)
    (h : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∀ a ∈ D ∩ U, ∀ b ∈ D ∩ U, dist a b ≤ C * dist (f a) (f b)) (d : ℕ)
    {S : Set Z} (hS : S ⊆ D) : μHE[d] S ≤ (C : ℝ≥0∞) ^ d * μHE[d] (f '' S) := by
  have := hD.standardBorel
  have h1 := le_image_aux (f := D.domRestrict f) (C := C) hf.domRestrict (injOn_iff_injective.1 hi)
    (fun x => by
      obtain ⟨U, hU, h2⟩ := h x x.2
      exact ⟨Subtype.val ⁻¹' U, preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hU),
        fun a ha b hb => h2 a ⟨a.2, ha⟩ b ⟨b.2, hb⟩⟩) d ((↑) ⁻¹' S)
  rwa [image_coe_aux S hS, image_domRestrict, inter_eq_left.2 hS] at h1

/-- Example: the identity. -/
example (S : Set Z) (d : ℕ) : μHE[d] ((fun x : Z => x) '' S) ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ d * μHE[d] S :=
  euclideanHausdorffMeasure_image_le_of_locally MeasurableSet.univ continuousOn_id
    (injOn_id _)
    (fun _ _ => ⟨univ, univ_mem, fun a _ b _ => by simp⟩) d (subset_univ S)

/-- A continuous bijection that near every point multiplies the distances by a factor between
`c / K` and `c K`, for every `K > 1`, multiplies the volume by `cᵈ`. -/
theorem vol_univ_of_locally_similar {c : ℝ≥0} (hc : 0 < c) (hf : Continuous f)
    (hb : Function.Bijective f) (h : ∀ K : ℝ≥0, 1 < K → ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      c * dist a b ≤ K * dist (f a) (f b) ∧ dist (f a) (f b) ≤ K * (c * dist a b)) (d : ℕ) :
    vol d W univ = (c : ℝ≥0∞) ^ d * vol d Z univ := by
  have he : MeasurableEmbedding f := hf.measurable.measurableEmbedding hb.1
  have hu : f '' univ = univ := by rw [image_univ, hb.2.range_eq]
  have h1 : (vol d W).comap f = (c : ℝ≥0∞) ^ d • vol d Z := by
    refine le_antisymm (Measure.le_of_forall_one_lt_exists_nhds d fun K hK x => ?_)
      (Measure.le_of_forall_one_lt_exists_nhds d fun K hK x => ?_)
    all_goals
      obtain ⟨U, hU, h2⟩ := h K hK x
      refine ⟨U, hU, fun A hA _ => ?_⟩
      rw [he.comap_apply, smul_apply, smul_eq_mul]
    · have h3 : LipschitzOnWith (K * c) f A := LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
        rw [NNReal.coe_mul, mul_assoc]
        exact (h2 a (hA ha) b (hA hb)).2
      refine (h3.euclideanHausdorffMeasure_image_le d).trans_eq ?_
      rw [ENNReal.coe_mul, mul_pow, mul_assoc]
    · have h3 : vol d Z A ≤ ((K / c : ℝ≥0) : ℝ≥0∞) ^ d * vol d W (f '' A) := by
        refine euclideanHausdorffMeasure_le_of_antilipschitzOn (fun a ha b hb => ?_) d
        rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
          NNReal.coe_mul, NNReal.coe_div, div_mul_eq_mul_div, le_div_iff₀' (by exact_mod_cast hc)]
        exact (h2 a (hA ha) b (hA hb)).1
      calc (c : ℝ≥0∞) ^ d * vol d Z A
          ≤ (c : ℝ≥0∞) ^ d * (((K / c : ℝ≥0) : ℝ≥0∞) ^ d * vol d W (f '' A)) := by gcongr
        _ = ((c * (K / c) : ℝ≥0) : ℝ≥0∞) ^ d * vol d W (f '' A) := by
            rw [← mul_assoc, ← mul_pow, ENNReal.coe_mul]
        _ = _ := by rw [mul_div_cancel₀ _ hc.ne']
  have h2 : (vol d W).comap f univ = ((c : ℝ≥0∞) ^ d • vol d Z) univ := by rw [h1]
  rw [he.comap_apply, hu] at h2
  exact h2

end image
