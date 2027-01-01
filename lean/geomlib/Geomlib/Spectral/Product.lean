/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.NearlyIsometricCharts
import Geomlib.Spectral.RadialBall
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The lowest eigenvalue of a product

The product of two metric spaces has the distance `√(d₁² + d₂²)`; in Mathlib this is the space
`WithLp 2 (X × Y)`. The two spaces are compact and have nearly isometric charts, for example closed
Riemannian manifolds.

## Main statements

* `ae_lipAt_sq_add_le`: `lip₁(u)² + lip₂(u)² ≤ lip(u)²` almost everywhere, by the theorem of
  Rademacher; `lip₁`, `lip₂` are the local Lipschitz constants in the two variables.
* `variance_prod_le`: the variance on a product is at most the sum of the mean variances in the two
  variables.
* `firstEigenvalue_prod`: **the lowest eigenvalue of a product is the smaller one of the two lowest
  eigenvalues**.
-/

open MeasureTheory Set Filter Metric MetricMeasure Module
open scoped ENNReal NNReal Topology

noncomputable section

variable {F F' X Y : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F'] [MetricSpace X]
  [MetricSpace Y]

/-! ### The local Lipschitz constant in a chart -/

section chart

variable [NormedSpace ℝ F] {K : ℝ≥0} {x : X} {w : F → ℝ} {L : F →L[ℝ] ℝ} {u : X → ℝ}

theorem lipAt_le_of_hasFDerivAt {e : X → F} {s : Set X} (hs : s ∈ 𝓝 x) (he : LipschitzOnWith K e s)
    (hw : HasFDerivAt w L (e x)) (hu : ∀ y ∈ s, u y = w (e y)) : lipAt u x ≤ K * ‖L‖ₑ := by
  have hx := mem_of_mem_nhds hs
  have key : ∀ η : ℝ, 0 < η → lipAt u x ≤ ENNReal.ofReal (K * (‖L‖ + η)) := by
    intro η hη
    refine lipAt_le_of_eventually ?_
    have h1 := ((he.continuousOn.continuousAt hs).tendsto.eventually
      ((hasFDerivAt_iff_isLittleO.1 hw).def hη)).and hs
    filter_upwards [nhdsWithin_le_nhds h1] with y ⟨hy, hys⟩
    have h2 : ‖u y - u x‖ ≤ (‖L‖ + η) * ‖e y - e x‖ := by
      rw [hu y hys, hu x hx]
      have h3 := norm_le_norm_add_norm_sub' (w (e y) - w (e x)) (L (e y - e x))
      have h4 := L.le_opNorm (e y - e x)
      linarith
    have h3 : ‖e y - e x‖ ≤ K * dist y x := by
      rw [← dist_eq_norm]
      exact he.dist_le_mul y hys x hx
    rw [← ofReal_norm, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    calc (‖L‖ + η) * ‖e y - e x‖ ≤ (‖L‖ + η) * (K * dist y x) := by gcongr
      _ = _ := by ring
  have h5 : Tendsto (fun η : ℝ => ENNReal.ofReal (K * (‖L‖ + η))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (K * (‖L‖ + 0)))) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop :
      Continuous fun η : ℝ => (K : ℝ) * (‖L‖ + η))).continuousAt.mono_left nhdsWithin_le_nhds
  rw [add_zero, ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm] at h5
  exact ge_of_tendsto h5 (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)

theorem IsLipschitzChart.le_lipAt_of_hasFDerivAt {e : OpenPartialHomeomorph X F}
    (he : IsLipschitzChart K e) (hK : K ≠ 0) (hx : x ∈ e.source) (hw : HasFDerivAt w L (e x))
    (hu : ∀ y ∈ e.source, u y = w (e y)) : ‖L‖ₑ ≤ K * lipAt u x := by
  have key : ∀ c : ℝ≥0, lipAt u x < c → ‖L‖ₑ ≤ K * c := by
    intro c hc
    suffices h : ‖L‖ ≤ (K : ℝ) * c by
      rw [← ENNReal.coe_mul, eNorm_le_coe]
      exact h
    refine L.opNorm_le_bound (by positivity) fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    -- the points `y_t` with the coordinates `e x + t v`
    have hxt := e.map_source hx
    have h1 : Tendsto (fun t : ℝ => e x + t • v) (𝓝[>] 0) (𝓝 (e x)) :=
      ((by fun_prop : Continuous fun t : ℝ => e x + t • v).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝[>] 0) (𝓝 x) := by
      have := (e.continuousAt_symm hxt).tendsto.comp h1
      rwa [e.left_inv hx] at this
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), e x + t • v ∈ e.target := h1 (e.open_target.mem_nhds hxt)
    have h4 : ∀ᶠ y in 𝓝[≠] x, ‖u y - u x‖ₑ / edist y x < c := eventually_lt_of_limsup_lt hc
    have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (w (e x + t • v) - w (e x))‖ ≤ K * c * ‖v‖ := by
      have h6 : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝[>] 0) (𝓝[≠] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
        filter_upwards [h3, self_mem_nhdsWithin] with t ht ht0 h
        have h7 : e x + t • v = e x := by rw [← e.right_inv ht, h]
        have ht0' : t ≠ 0 := ne_of_gt ht0
        exact smul_ne_zero ht0' hv (by simpa using h7)
      filter_upwards [h3, self_mem_nhdsWithin, h6.eventually h4,
        h6.eventually self_mem_nhdsWithin] with t ht ht0 h7 h8
      have ht0' : 0 < t := ht0
      set y := e.symm (e x + t • v) with hy
      have h9 : e y = e x + t • v := e.right_inv ht
      have h10 : ‖u y - u x‖ₑ ≤ c * edist y x := by
        rw [ENNReal.div_lt_iff (Or.inl (by simpa using h8)) (Or.inl (edist_ne_top _ _))] at h7
        exact h7.le
      have h11 : ‖u y - u x‖ ≤ c * dist y x := by
        rw [← ofReal_norm, edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h10
        exact h10
      have h12 : dist y x ≤ K * (t * ‖v‖) := by
        have := he.lipschitzOnWith_symm.dist_le_mul _ ht _ hxt
        rwa [e.left_inv hx, dist_eq_norm (e x + t • v), add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht0'.le] at this
      rw [hu y (e.map_target ht), hu x hx, h9] at h11
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0'.le, inv_mul_le_iff₀ ht0']
      calc _ ≤ (c : ℝ) * dist y x := h11
        _ ≤ c * (K * (t * ‖v‖)) := by gcongr
        _ = _ := by ring
    have h6 : Tendsto (fun t : ℝ => t⁻¹ • (w (e x + t • v) - w (e x))) (𝓝[>] 0) (𝓝 (L v)) :=
      (hw.hasLineDerivAt v).tendsto_slope_zero_right
    exact le_of_tendsto h6.norm h5
  rcases eq_or_ne (lipAt u x) ⊤ with h | h
  · rw [h, ENNReal.mul_top (by simpa using hK)]
    exact le_top
  · have h1 : ∀ c : ℝ≥0∞, lipAt u x < c → ‖L‖ₑ ≤ K * c := by
      intro c hc
      rcases eq_or_ne c ⊤ with rfl | hc'
      · rw [ENNReal.mul_top (by simpa using hK)]
        exact le_top
      · lift c to ℝ≥0 using hc'
        exact key c hc
    have h2 : Tendsto (fun c : ℝ≥0∞ => K * c) (𝓝[>] (lipAt u x)) (𝓝 (K * lipAt u x)) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.mono_left nhdsWithin_le_nhds
    have : (𝓝[>] (lipAt u x)).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, h.lt_top⟩
    exact ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with c hc using h1 c hc)

end chart

/-! ### The two variables of a product -/

section ae

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F']
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] {k l : ℕ}

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace F'] [BorelSpace F'] in
/-- The squares of the norms of the two parts of a linear form. -/
private theorem enorm_sq_add_enorm_sq (L : WithLp 2 (F × F') →L[ℝ] ℝ) {L₁ : F →L[ℝ] ℝ}
    {L₂ : F' →L[ℝ] ℝ} (h1 : ∀ p, L₁ p = L (WithLp.toLp 2 (p, 0)))
    (h2 : ∀ p, L₂ p = L (WithLp.toLp 2 (0, p))) :
    ‖L₁‖ₑ ^ 2 + ‖L₂‖ₑ ^ 2 = ‖L‖ₑ ^ 2 := by
  set g := (InnerProductSpace.toDual ℝ (WithLp 2 (F × F'))).symm L with hg
  have hL : ∀ v, L v = inner ℝ g v := fun v => by
    rw [hg, InnerProductSpace.toDual_symm_apply]
  have h3 : L₁ = innerSL ℝ g.fst := by
    ext p
    rw [h1, hL, WithLp.prod_inner_apply]
    simp
  have h4 : L₂ = innerSL ℝ g.snd := by
    ext p
    rw [h2, hL, WithLp.prod_inner_apply]
    simp
  have h5 : ‖L‖ = ‖g‖ := by rw [hg, LinearIsometryEquiv.norm_map]
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, h3, h4, h5, innerSL_apply_norm,
    innerSL_apply_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    WithLp.prod_norm_sq_eq_of_L2]

/-- **`lip₁(u)² + lip₂(u)² ≤ lip(u)²` almost everywhere**, for the local Lipschitz constants in the
two variables of a product. -/
theorem ae_lipAt_sq_add_le (hX : HasNearlyIsometricCharts F X) (hY : HasNearlyIsometricCharts F' Y)
    (hk : finrank ℝ F = k) (hl : finrank ℝ F' = l) {u : WithLp 2 (X × Y) → ℝ} {C : ℝ≥0}
    (hu : LipschitzWith C u) : ∀ᵐ z ∂vol (k + l) (WithLp 2 (X × Y)),
      lipAt (fun x => u (WithLp.toLp 2 (x, z.snd))) z.fst ^ 2 +
        lipAt (fun y => u (WithLp.toLp 2 (z.fst, y))) z.snd ^ 2 ≤ lipAt u z ^ 2 := by
  have hkl : finrank ℝ (WithLp 2 (F × F')) = k + l := by
    rw [(WithLp.linearEquiv 2 ℝ (F × F')).finrank_eq, finrank_prod, hk, hl]
  have key : ∀ K : ℝ≥0, 1 < K → ∀ᵐ z ∂vol (k + l) (WithLp 2 (X × Y)),
      lipAt (fun x => u (WithLp.toLp 2 (x, z.snd))) z.fst ^ 2 +
        lipAt (fun y => u (WithLp.toLp 2 (z.fst, y))) z.snd ^ 2 ≤
          (K : ℝ≥0∞) ^ 4 * lipAt u z ^ 2 := by
    intro K hK
    have hK0 : K ≠ 0 := (one_pos.trans hK).ne'
    refine measure_null_of_locally_null _ fun z _ => ?_
    obtain ⟨e, hx, he⟩ := hX z.fst K hK
    obtain ⟨e', hy, he'⟩ := hY z.snd K hK
    have hE := he.l2Prod he'
    set E := e.l2Prod e' with hEdef
    obtain ⟨w, hw, hwu⟩ := ((hu.comp_lipschitzOnWith hE.lipschitzOnWith_symm)).extend_real
    have hwu' : ∀ z ∈ E.source, u z = w (E z) := fun z hz => by
      rw [← hwu (E.map_source hz), Function.comp_apply, E.left_inv hz]
    have h1 : volume {p | ¬ DifferentiableAt ℝ w p} = 0 := hw.ae_differentiableAt (μ := volume)
    have h2 : vol (k + l) (WithLp 2 (X × Y))
        (E.source ∩ E ⁻¹' {p | ¬ DifferentiableAt ℝ w p}) = 0 := by
      refine le_antisymm ((hE.vol_le hkl inter_subset_left).trans ?_) bot_le
      rw [measure_mono_null (fun p hp => ?_) h1, mul_zero]
      have h3 := hp.2.2
      rwa [mem_preimage, E.right_inv hp.1] at h3
    refine ⟨_, inter_mem_nhdsWithin _ (E.open_source.mem_nhds (mem_l2Prod_source.2 ⟨hx, hy⟩)),
      measure_mono_null ?_ h2⟩
    rintro z' ⟨hz1, hz2⟩
    refine ⟨hz2, fun hd => hz1 ?_⟩
    obtain ⟨hzx, hzy⟩ := mem_l2Prod_source.1 hz2
    have hd' : HasFDerivAt w (fderiv ℝ w (E z')) (E z') := hd.hasFDerivAt
    set L := fderiv ℝ w (E z')
    let i₁ : F →L[ℝ] WithLp 2 (F × F') :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ F F').symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ F F')
    let i₂ : F' →L[ℝ] WithLp 2 (F × F') :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ F F').symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ F F')
    have h3 : HasFDerivAt (fun p => w (WithLp.toLp 2 (p, e' z'.snd))) (L.comp i₁) (e z'.fst) := by
      have h8 : HasFDerivAt (fun p : F => i₁ p + WithLp.toLp 2 (0, e' z'.snd)) i₁ (e z'.fst) :=
        i₁.hasFDerivAt.add_const _
      have h9 : ∀ p : F, i₁ p + WithLp.toLp 2 (0, e' z'.snd) = WithLp.toLp 2 (p, e' z'.snd) :=
        fun p => WithLp.ofLp_injective 2 (Prod.ext (add_zero p) (zero_add _))
      rw [funext h9] at h8
      exact HasFDerivAt.comp (e z'.fst) hd' h8
    have h4 : HasFDerivAt (fun p => w (WithLp.toLp 2 (e z'.fst, p))) (L.comp i₂) (e' z'.snd) := by
      have h8 : HasFDerivAt (fun p : F' => i₂ p + WithLp.toLp 2 (e z'.fst, 0)) i₂ (e' z'.snd) :=
        i₂.hasFDerivAt.add_const _
      have h9 : ∀ p : F', i₂ p + WithLp.toLp 2 (e z'.fst, 0) = WithLp.toLp 2 (e z'.fst, p) :=
        fun p => WithLp.ofLp_injective 2 (Prod.ext (zero_add _) (add_zero p))
      rw [funext h9] at h8
      exact HasFDerivAt.comp (e' z'.snd) hd' h8
    have h5 := lipAt_le_of_hasFDerivAt (u := fun x => u (WithLp.toLp 2 (x, z'.snd)))
      (e.open_source.mem_nhds hzx) he.lipschitzOnWith h3
      fun x hx => hwu' _ (mem_l2Prod_source.2 ⟨hx, hzy⟩)
    have h6 := lipAt_le_of_hasFDerivAt (u := fun y => u (WithLp.toLp 2 (z'.fst, y)))
      (e'.open_source.mem_nhds hzy) he'.lipschitzOnWith h4
      fun y hy => hwu' _ (mem_l2Prod_source.2 ⟨hzx, hy⟩)
    have h7 := hE.le_lipAt_of_hasFDerivAt hK0 hz2 hd' hwu'
    calc _ ≤ (K * ‖L.comp i₁‖ₑ) ^ 2 + (K * ‖L.comp i₂‖ₑ) ^ 2 := by gcongr
      _ = (K : ℝ≥0∞) ^ 2 * (‖L.comp i₁‖ₑ ^ 2 + ‖L.comp i₂‖ₑ ^ 2) := by ring
      _ = (K : ℝ≥0∞) ^ 2 * ‖L‖ₑ ^ 2 := by
          rw [enorm_sq_add_enorm_sq L (fun _ => rfl) fun _ => rfl]
      _ ≤ (K : ℝ≥0∞) ^ 2 * (K * lipAt u z') ^ 2 := by gcongr
      _ = _ := by ring
  have h1 : ∀ᵐ z ∂vol (k + l) (WithLp 2 (X × Y)), ∀ j : ℕ,
      lipAt (fun x => u (WithLp.toLp 2 (x, z.snd))) z.fst ^ 2 +
        lipAt (fun y => u (WithLp.toLp 2 (z.fst, y))) z.snd ^ 2 ≤
          ((1 + 1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ^ 4 * lipAt u z ^ 2 :=
    ae_all_iff.2 fun j => key _ (lt_add_of_pos_right _ (by positivity))
  filter_upwards [h1] with z hz
  have h2 : Tendsto (fun j : ℕ => ((1 + 1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ^ 4 * lipAt u z ^ 2)
      atTop (𝓝 (((1 + 0 : ℝ≥0) : ℝ≥0∞) ^ 4 * lipAt u z ^ 2)) := by
    have h3 : Tendsto (fun j : ℕ => (1 + 1 / ((j : ℝ≥0) + 1) : ℝ≥0)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact ENNReal.Tendsto.mul_const (((ENNReal.continuous_pow 4).comp
      ENNReal.continuous_coe).continuousAt.tendsto.comp h3) (Or.inl (by simp))
  rw [add_zero, ENNReal.coe_one, one_pow, one_mul] at h2
  exact ge_of_tendsto' h2 hz

end ae

/-! ### Measurability in both variables -/

section measurable

variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopologyEither X Y]

/-- The local Lipschitz constant in the first variable is a Borel function on the product. -/
theorem measurable_lipAt_fst {v : X × Y → ℝ} (hv : Continuous v) :
    Measurable fun z : X × Y => lipAt (fun x => v (x, z.2)) z.1 := by
  let g : ℕ → X × Y → ℝ≥0∞ := fun k z =>
    ⨆ y ∈ {y | y ≠ z.1 ∧ dist y z.1 < 1 / (k + 1 : ℝ)}, ‖v (y, z.2) - v z‖ₑ / edist y z.1
  have hg : ∀ k, Measurable (g k) := by
    intro k
    refine LowerSemicontinuous.measurable fun x a ha => ?_
    simp only [g, lt_iSup_iff] at ha
    obtain ⟨y, ⟨hy, hd⟩, hay⟩ := ha
    have h1 : ContinuousAt (fun z : X × Y => ‖v (y, z.2) - v z‖ₑ / edist y z.1) x := by
      refine ENNReal.Tendsto.div ?_ (Or.inr ?_) ?_ (Or.inr ?_)
      · exact (continuous_eNorm.comp ((hv.comp (by fun_prop)).sub hv)).continuousAt
      · simpa using hy
      · exact (continuous_const.edist continuous_fst).continuousAt
      · simp
    have h2 : ∀ᶠ z in 𝓝 x, y ≠ z.1 :=
      (continuous_fst.tendsto x).eventually_ne hy.symm |>.mono fun z hz => hz.symm
    have h3 : ∀ᶠ z in 𝓝 x, dist y z.1 < 1 / (k + 1 : ℝ) :=
      (continuous_const.dist continuous_fst).continuousAt.eventually_lt continuousAt_const hd
    filter_upwards [h1.eventually_const_lt hay, h2, h3] with z hz1 hz2 hz3
    exact hz1.trans_le (le_iSup₂
      (f := fun y (_ : y ∈ {y | y ≠ z.1 ∧ dist y z.1 < 1 / (k + 1 : ℝ)}) =>
        ‖v (y, z.2) - v z‖ₑ / edist y z.1) y ⟨hz2, hz3⟩)
  have h : (fun z : X × Y => lipAt (fun x => v (x, z.2)) z.1) = fun z => ⨅ k, g k z := by
    funext z
    have hb : (𝓝[≠] z.1).HasBasis (fun _ : ℕ => True)
        fun k => {y | y ≠ z.1 ∧ dist y z.1 < 1 / (k + 1 : ℝ)} := by
      have := (nhdsWithin_hasBasis nhds_basis_ball_inv_nat_succ {z.1}ᶜ (a := z.1))
      convert this using 2 with k
      ext y
      simp [and_comm]
    rw [lipAt, hb.limsup_eq_iInf_iSup]
    simp [g]
  rw [h]
  exact Measurable.iInf hg

end measurable

namespace MetricMeasure

/-! ### The variance on a product -/

section variance

variable [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
  [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem integrable_of_continuous {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {f : Z → ℝ}
    (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **The variance on a product** is at most the sum of the mean variances in the two variables. -/
theorem variance_prod_le (hμ : 0 < μ.real univ) (hν : 0 < ν.real univ) {v : X × Y → ℝ}
    (hv : Continuous v) : variance (μ.prod ν) v ≤
      (∫ y, variance μ (fun x => v (x, y)) ∂ν) + ∫ x, variance ν (fun y => v (x, y)) ∂μ := by
  set a := μ.real univ
  set b := ν.real univ
  let P : Y → ℝ := fun y => ∫ x, v (x, y) ∂μ
  let Q : X → ℝ := fun x => ∫ y, v (x, y) ∂ν
  have hP : Continuous P := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (f := fun y x => v (x, y))
      (hv.comp continuous_swap) isCompact_univ
    simpa using this
  have hQ : Continuous Q := by
    have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun x y => v (x, y))
      hv isCompact_univ
    simpa using this
  have hab : (μ.prod ν).real univ = a * b := by
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  set I := ∫ z, v z ∂μ.prod ν
  set A := ∫ z, v z ^ 2 ∂μ.prod ν with hA
  -- the integrals of the products of `v`, `P` and `Q`
  have i1 : ∫ z, v z * P z.2 ∂μ.prod ν = ∫ y, P y ^ 2 ∂ν := by
    rw [integral_prod_symm _ (integrable_of_continuous (by fun_prop))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact (integral_mul_const _ _).trans (pow_two _).symm
  have i2 : ∫ z, v z * Q z.1 ∂μ.prod ν = ∫ x, Q x ^ 2 ∂μ := by
    rw [integral_prod _ (integrable_of_continuous (by fun_prop))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (integral_mul_const _ _).trans (pow_two _).symm
  have i3 : ∫ y, P y ∂ν = I := (integral_prod_symm _ (integrable_of_continuous hv)).symm
  have i4 : ∫ x, Q x ∂μ = I := (integral_prod _ (integrable_of_continuous hv)).symm
  have i5 : ∫ z, P z.2 ^ 2 ∂μ.prod ν = a * ∫ y, P y ^ 2 ∂ν := by
    rw [integral_fun_snd (fun y => P y ^ 2), smul_eq_mul]
  have i6 : ∫ z, Q z.1 ^ 2 ∂μ.prod ν = b * ∫ x, Q x ^ 2 ∂μ := by
    rw [integral_fun_fst (fun x => Q x ^ 2), smul_eq_mul]
  have i7 : ∫ z, P z.2 * Q z.1 ∂μ.prod ν = I ^ 2 := by
    calc _ = ∫ z : X × Y, Q z.1 * P z.2 ∂μ.prod ν :=
          integral_congr_ae (.of_forall fun z => mul_comm _ _)
      _ = _ := by rw [integral_prod_mul Q P, i3, i4, pow_two]
  have i8 : ∫ z : X × Y, P z.2 ∂μ.prod ν = a * I := by
    rw [integral_fun_snd P, smul_eq_mul, i3]
  have i9 : ∫ z : X × Y, Q z.1 ∂μ.prod ν = b * I := by
    rw [integral_fun_fst Q, smul_eq_mul, i4]
  -- the three variances
  have v0 : variance (μ.prod ν) v = A - I ^ 2 / (a * b) := by
    rw [variance_eq (integrable_of_continuous hv) (integrable_of_continuous (by fun_prop)), hab]
  have v1 : ∫ y, variance μ (fun x => v (x, y)) ∂ν = A - (∫ y, P y ^ 2 ∂ν) / a := by
    have h1 : ∀ y, variance μ (fun x => v (x, y)) = (∫ x, v (x, y) ^ 2 ∂μ) - P y ^ 2 / a :=
      fun y => variance_eq (integrable_of_continuous (by fun_prop))
        (integrable_of_continuous (by fun_prop))
    have h2 : Integrable (fun z => v z ^ 2) (μ.prod ν) := integrable_of_continuous (by fun_prop)
    rw [integral_congr_ae (.of_forall h1), integral_sub h2.integral_prod_right
      (integrable_of_continuous (by fun_prop)), integral_div, hA, integral_prod_symm _ h2]
  have v2 : ∫ x, variance ν (fun y => v (x, y)) ∂μ = A - (∫ x, Q x ^ 2 ∂μ) / b := by
    have h1 : ∀ x, variance ν (fun y => v (x, y)) = (∫ y, v (x, y) ^ 2 ∂ν) - Q x ^ 2 / b :=
      fun x => variance_eq (integrable_of_continuous (by fun_prop))
        (integrable_of_continuous (by fun_prop))
    have h2 : Integrable (fun z => v z ^ 2) (μ.prod ν) := integrable_of_continuous (by fun_prop)
    rw [integral_congr_ae (.of_forall h1), integral_sub h2.integral_prod_left
      (integrable_of_continuous (by fun_prop)), integral_div, hA, integral_prod _ h2]
  -- the integral of a square
  set c := I / (a * b) with hc
  have h1 : 0 ≤ ∫ z, (v z - P z.2 / a - Q z.1 / b + c) ^ 2 ∂μ.prod ν :=
    integral_nonneg fun z => sq_nonneg _
  have h2 : ∀ z : X × Y, (v z - P z.2 / a - Q z.1 / b + c) ^ 2 =
      v z ^ 2 + 1 / a ^ 2 * P z.2 ^ 2 + 1 / b ^ 2 * Q z.1 ^ 2 + -(2 / a) * (v z * P z.2) +
        -(2 / b) * (v z * Q z.1) + 2 * c * v z + 2 / (a * b) * (P z.2 * Q z.1) +
          -(2 * c / a) * P z.2 + -(2 * c / b) * Q z.1 + c ^ 2 := fun z => by ring
  have hi : ∀ {f : X × Y → ℝ}, Continuous f → Integrable f (μ.prod ν) :=
    fun hf => integrable_of_continuous hf
  rw [integral_congr_ae (.of_forall h2),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop))] at h1
  simp only [integral_const_mul, integral_const, i1, i2, i5, i6, i7, i8, i9, hab, smul_eq_mul] at h1
  rw [v0, v1, v2]
  have h3 : A + 1 / a ^ 2 * (a * ∫ y, P y ^ 2 ∂ν) + 1 / b ^ 2 * (b * ∫ x, Q x ^ 2 ∂μ) +
      -(2 / a) * (∫ y, P y ^ 2 ∂ν) + -(2 / b) * (∫ x, Q x ^ 2 ∂μ) + 2 * c * I +
        2 / (a * b) * I ^ 2 + -(2 * c / a) * (a * I) + -(2 * c / b) * (b * I) + a * b * c ^ 2 =
      A - (∫ y, P y ^ 2 ∂ν) / a - (∫ x, Q x ^ 2 ∂μ) / b + I ^ 2 / (a * b) := by
    rw [hc]
    field_simp
    ring
  linarith [h3 ▸ h1]

end variance

/-! ### The lowest eigenvalue -/

section eigenvalue

/-- The inequality of Poincaré with the constant `λ₁`. -/
theorem firstEigenvalue_mul_variance_le [MeasurableSpace X] {μ : Measure X} {u : X → ℝ} {C : ℝ≥0}
    (hu : LipschitzWith C u) : firstEigenvalue μ * variance μ u ≤ energy μ u := by
  rcases (variance_nonneg μ u).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact energy_nonneg μ u
  · exact (le_div_iff₀ h).1 (firstEigenvalue_le hu h)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace X] [MetricSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem variance_map {μ : Measure X} {f : X → Y} (hf : Measurable f) {u : Y → ℝ}
    (hu : Measurable u) : variance (μ.map f) u = variance μ fun x => u (f x) := by
  have h1 : ⨍ y, u y ∂μ.map f = ⨍ x, u (f x) ∂μ := by
    rw [average_eq, average_eq, integral_map hf.aemeasurable hu.aestronglyMeasurable,
      measureReal_def, measureReal_def, Measure.map_apply hf MeasurableSet.univ, preimage_univ]
  rw [variance, variance, h1, integral_map hf.aemeasurable (by fun_prop)]

/-- A continuous function that is not constant has a positive variance. -/
theorem variance_pos [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {u : X → ℝ} (hu : Continuous u) {x y : X} (h : u x ≠ u y) : 0 < variance μ u := by
  refine (variance_nonneg μ u).lt_of_ne fun h0 => h ?_
  have hc : Continuous fun x => (u x - ⨍ y, u y ∂μ) ^ 2 := (hu.sub continuous_const).pow 2
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_of_continuous (ρ := μ) hc)).1 h0.symm
  have h2 := Continuous.ae_eq_iff_eq μ hc continuous_zero |>.1 h1
  have h3 : ∀ z, u z = ⨍ y, u y ∂μ := fun z => by
    have := congrFun h2 z
    simpa [sub_eq_zero] using this
  rw [h3 x, h3 y]

/-- A `1`-Lipschitz map does not decrease the lowest eigenvalue: `λ₁(μ) ≤ λ₁(f_* μ)`. -/
theorem firstEigenvalue_le_map [CompactSpace Y] [Nontrivial Y] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Y} (hf : LipschitzWith 1 f) [(μ.map f).IsOpenPosMeasure] :
    firstEigenvalue μ ≤ firstEigenvalue (μ.map f) := by
  have hfm := hf.continuous.measurable
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Y
  have h0 : 0 < variance (μ.map f) fun y => dist y p :=
    variance_pos (by fun_prop) (x := p) (y := q) (by simpa using (dist_pos.2 hpq.symm).ne)
  refine le_csInf ⟨_, _, ⟨1, LipschitzWith.dist_left p⟩, h0, rfl⟩ ?_
  rintro _ ⟨u, ⟨C, hC⟩, hu, rfl⟩
  have h1 := variance_map (μ := μ) hfm hC.continuous.measurable
  have h2 : energy μ (fun x => u (f x)) ≤ energy (μ.map f) u := by
    refine ENNReal.toReal_mono (lintegral_lipAt_sq_lt_top hC).ne ?_
    rw [lintegral_map ((measurable_lipAt hC.continuous).pow_const 2) hfm]
    exact lintegral_mono fun x => by gcongr; exact lipAt_comp_le_of_lipschitz hf u x
  rw [h1] at hu ⊢
  exact (firstEigenvalue_le (hC.comp hf) hu).trans (div_le_div_of_nonneg_right h2 hu.le)

variable [CompactSpace X] [CompactSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
  [IsFiniteMeasure ν]

private theorem integrable_variance_snd {v : X × Y → ℝ} (hv : Continuous v) :
    Integrable (fun y => variance μ fun x => v (x, y)) ν := by
  have h1 : ∀ y, variance μ (fun x => v (x, y)) =
      (∫ x, v (x, y) ^ 2 ∂μ) - (∫ x, v (x, y) ∂μ) ^ 2 / μ.real univ :=
    fun y => variance_eq (integrable_of_continuous (by fun_prop))
      (integrable_of_continuous (by fun_prop))
  have h2 : Integrable (fun z => v z ^ 2) (μ.prod ν) := integrable_of_continuous (by fun_prop)
  have h3 : Continuous fun y => ∫ x, v (x, y) ∂μ := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (f := fun y x => v (x, y))
      (hv.comp continuous_swap) isCompact_univ
    simpa using this
  simp only [h1]
  exact h2.integral_prod_right.sub (integrable_of_continuous (by fun_prop))

/-- The mean energy in the first variable. -/
private theorem firstEigenvalue_mul_integral_variance_le {v : X × Y → ℝ} (hv : Continuous v)
    {C : ℝ≥0} (hC : ∀ y, LipschitzWith C fun x => v (x, y)) :
    ENNReal.ofReal (firstEigenvalue μ * ∫ y, variance μ (fun x => v (x, y)) ∂ν) ≤
      ∫⁻ z, lipAt (fun x => v (x, z.2)) z.1 ^ 2 ∂μ.prod ν := by
  have hm : Measurable fun z : X × Y => lipAt (fun x => v (x, z.2)) z.1 ^ 2 :=
    (measurable_lipAt_fst hv).pow_const 2
  rw [lintegral_prod_symm _ hm.aemeasurable, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((integrable_variance_snd hv).const_mul _)
      (.of_forall fun y => mul_nonneg (firstEigenvalue_nonneg μ) (variance_nonneg μ _))]
  refine lintegral_mono fun y => ?_
  refine (ENNReal.ofReal_le_ofReal (firstEigenvalue_mul_variance_le (hC y))).trans ?_
  rw [energy, ENNReal.ofReal_toReal (lintegral_lipAt_sq_lt_top (hC y)).ne]

end eigenvalue

section prod

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F']
  [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
  [BorelSpace Y] {k l : ℕ}

/-- **The lowest eigenvalue of a product is the smaller one of the two lowest eigenvalues.** -/
theorem firstEigenvalue_prod [Nonempty X] [Nonempty Y] (hX : HasNearlyIsometricCharts F X)
    (hY : HasNearlyIsometricCharts F' Y) (hk : finrank ℝ F = k) (hl : finrank ℝ F' = l)
    (hk0 : 0 < k) (hl0 : 0 < l) : firstEigenvalue (vol (k + l) (WithLp 2 (X × Y))) =
      min (firstEigenvalue (vol k X)) (firstEigenvalue (vol l Y)) := by
  have := hX.nontrivial hk hk0
  have := hY.nontrivial hl hl0
  have := hX.isFiniteMeasure_vol hk
  have := hY.isFiniteMeasure_vol hl
  have := hX.isOpenPosMeasure_vol hk
  have := hY.isOpenPosMeasure_vol hl
  have hm : Measurable (WithLp.toLp 2 : X × Y → WithLp 2 (X × Y)) := WithLp.measurable_toLp 2 _
  have hV := hX.vol_prod hY hk hl
  have : IsFiniteMeasure (vol (k + l) (WithLp 2 (X × Y))) := by
    rw [hV]
    exact Measure.isFiniteMeasure_map _ _
  have hμ : 0 < (vol k X).real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  have hν : 0 < (vol l Y).real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  -- the isometric embeddings of the two factors
  have d1 : ∀ (y : Y) (x x' : X),
      dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x', y)) = dist x x' := fun y x x' => by
    rw [WithLp.dist_eq_sqrt]
    simp
  have d2 : ∀ (x : X) (y y' : Y),
      dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x, y')) = dist y y' := fun x y y' => by
    rw [WithLp.dist_eq_sqrt]
    simp
  refine le_antisymm (le_min ?_ ?_) (le_csInf ?_ ?_)
  · -- the projection to `X`
    have hf : LipschitzWith 1 fun z : WithLp 2 (X × Y) => z.fst :=
      LipschitzWith.of_dist_le_mul fun z w => by
        rw [WithLp.dist_eq_sqrt, NNReal.coe_one, one_mul]
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have h1 : (vol (k + l) (WithLp 2 (X × Y))).map (fun z => z.fst) =
        (vol l Y) univ • vol k X := by
      rw [hV, Measure.map_map hf.continuous.measurable hm, ← Measure.map_fst_prod]
      rfl
    have h2 : (vol l Y) univ ≠ 0 := (isOpen_univ.measure_pos _ univ_nonempty).ne'
    have : ((vol (k + l) (WithLp 2 (X × Y))).map fun z => z.fst).IsOpenPosMeasure := by
      rw [h1]
      exact Measure.isOpenPosMeasure_smul _ h2
    refine (firstEigenvalue_le_map hf).trans_eq ?_
    rw [h1, firstEigenvalue_smul_measure h2 (measure_ne_top _ _)]
  · have hf : LipschitzWith 1 fun z : WithLp 2 (X × Y) => z.snd :=
      LipschitzWith.of_dist_le_mul fun z w => by
        rw [WithLp.dist_eq_sqrt, NNReal.coe_one, one_mul]
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have h1 : (vol (k + l) (WithLp 2 (X × Y))).map (fun z => z.snd) =
        (vol k X) univ • vol l Y := by
      rw [hV, Measure.map_map hf.continuous.measurable hm, ← Measure.map_snd_prod]
      rfl
    have h2 : (vol k X) univ ≠ 0 := (isOpen_univ.measure_pos _ univ_nonempty).ne'
    have : ((vol (k + l) (WithLp 2 (X × Y))).map fun z => z.snd).IsOpenPosMeasure := by
      rw [h1]
      exact Measure.isOpenPosMeasure_smul _ h2
    refine (firstEigenvalue_le_map hf).trans_eq ?_
    rw [h1, firstEigenvalue_smul_measure h2 (measure_ne_top _ _)]
  · have hP := hX.prod hY
    have hkl : finrank ℝ (WithLp 2 (F × F')) = k + l := by
      rw [(WithLp.linearEquiv 2 ℝ (F × F')).finrank_eq, finrank_prod, hk, hl]
    have := hP.isOpenPosMeasure_vol hkl
    have : CompactSpace (WithLp 2 (X × Y)) := (WithLp.homeomorphProd 2 X Y).symm.compactSpace
    have : Nonempty (WithLp 2 (X × Y)) := ⟨WithLp.toLp 2 Classical.ofNonempty⟩
    have := hP.nontrivial hkl (by omega)
    obtain ⟨p, q, hpq⟩ := exists_pair_ne (WithLp 2 (X × Y))
    exact ⟨_, _, ⟨1, LipschitzWith.dist_left p⟩, variance_pos (by fun_prop) (x := p) (y := q)
      (by simpa using (dist_pos.2 hpq.symm).ne), rfl⟩
  · rintro _ ⟨u, ⟨C, hC⟩, hu, rfl⟩
    rw [le_div_iff₀ hu]
    let v : X × Y → ℝ := fun z => u (WithLp.toLp 2 z)
    have hv : Continuous v := hC.continuous.comp (WithLp.homeomorphProd 2 X Y).symm.continuous
    have hv1 : ∀ y, LipschitzWith C fun x => v (x, y) := fun y =>
      LipschitzWith.of_dist_le_mul fun x x' => by
        rw [← d1 y]
        exact hC.dist_le_mul _ _
    have hv2 : ∀ x, LipschitzWith C fun y => v (x, y) := fun x =>
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [← d2 x]
        exact hC.dist_le_mul _ _
    have h1 : variance (vol (k + l) (WithLp 2 (X × Y))) u =
        variance ((vol k X).prod (vol l Y)) v := by
      rw [hV, variance_map hm hC.continuous.measurable]
    have h2 := variance_prod_le hμ hν hv
    have h3 := firstEigenvalue_mul_integral_variance_le (μ := vol k X) (ν := vol l Y) hv hv1
    have h4 := firstEigenvalue_mul_integral_variance_le (μ := vol l Y) (ν := vol k X)
      (hv.comp continuous_swap) hv2
    set VX := ∫ y, variance (vol k X) (fun x => v (x, y)) ∂vol l Y with hVX
    set VY := ∫ x, variance (vol l Y) (fun y => v (x, y)) ∂vol k X with hVY
    have hVX0 : 0 ≤ VX := integral_nonneg fun y => variance_nonneg _ _
    have hVY0 : 0 ≤ VY := integral_nonneg fun x => variance_nonneg _ _
    have lX := firstEigenvalue_nonneg (vol k X)
    have lY := firstEigenvalue_nonneg (vol l Y)
    have hm1 : Measurable fun z : X × Y => lipAt (fun x => v (x, z.2)) z.1 ^ 2 :=
      (measurable_lipAt_fst hv).pow_const 2
    have h5 : ∫⁻ z : X × Y, (lipAt (fun x => v (x, z.2)) z.1 ^ 2 +
        lipAt (fun y => v (z.1, y)) z.2 ^ 2) ∂(vol k X).prod (vol l Y) ≤
          ∫⁻ z, lipAt u z ^ 2 ∂vol (k + l) (WithLp 2 (X × Y)) := by
      rw [hV, lintegral_map ((measurable_lipAt hC.continuous).pow_const 2) hm]
      have h6 := ae_lipAt_sq_add_le hX hY hk hl hC
      rw [hV] at h6
      exact lintegral_mono_ae (ae_of_ae_map hm.aemeasurable h6)
    rw [lintegral_add_left hm1, ← lintegral_prod_swap (μ := vol k X) (ν := vol l Y)
      fun z : X × Y => lipAt (fun y => v (z.1, y)) z.2 ^ 2] at h5
    have h7 : min (firstEigenvalue (vol k X)) (firstEigenvalue (vol l Y)) *
        variance (vol (k + l) (WithLp 2 (X × Y))) u ≤
          firstEigenvalue (vol k X) * VX + firstEigenvalue (vol l Y) * VY := by
      rw [h1]
      calc _ ≤ min (firstEigenvalue (vol k X)) (firstEigenvalue (vol l Y)) * (VX + VY) := by
            gcongr
        _ = min (firstEigenvalue (vol k X)) (firstEigenvalue (vol l Y)) * VX +
            min (firstEigenvalue (vol k X)) (firstEigenvalue (vol l Y)) * VY := mul_add _ _ _
        _ ≤ _ := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
    rw [energy, ← ENNReal.ofReal_le_iff_le_toReal (lintegral_lipAt_sq_lt_top hC).ne]
    refine (ENNReal.ofReal_le_ofReal h7).trans (le_trans ?_ h5)
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add h3 h4

end prod

end MetricMeasure

/-! ### Closed manifolds with `Ric ≥ 0` -/

namespace IsClosedRicciNonneg

variable [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
  [BorelSpace Y] {k l : ℕ}

/-- The volume of a product of closed manifolds. -/
theorem vol_prod (hX : IsClosedRicciNonneg k X) (hY : IsClosedRicciNonneg l Y) :
    (vol (k + l) (WithLp 2 (X × Y))).real univ = (vol k X).real univ * (vol l Y).real univ := by
  exact hX.hasNearlyIsometricCharts.vol_real_univ_prod hY.hasNearlyIsometricCharts
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin

/-- **`λ₁` of a product of closed manifolds** is the smaller one of the two numbers. -/
theorem firstEigenvalue_prod (hk : 0 < k) (hl : 0 < l) (hX : IsClosedRicciNonneg k X)
    (hY : IsClosedRicciNonneg l Y) : firstEigenvalue (vol (k + l) (WithLp 2 (X × Y))) =
      min (firstEigenvalue (vol k X)) (firstEigenvalue (vol l Y)) := by
  have : ConnectedSpace X := hX.2.1
  have : ConnectedSpace Y := hY.2.1
  exact MetricMeasure.firstEigenvalue_prod hX.hasNearlyIsometricCharts hY.hasNearlyIsometricCharts
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin hk hl

end IsClosedRicciNonneg
