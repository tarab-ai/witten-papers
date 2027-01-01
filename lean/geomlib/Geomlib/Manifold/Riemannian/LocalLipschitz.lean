/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# A bound for the local Lipschitz constant at every point gives a Lipschitz function

* `lipschitzWith_of_forall_eventually_edist_le`: on a Riemannian manifold, if every point `x` has a
  neighbourhood with `d(f y, f x) ≤ K d(y, x)`, then `f` is Lipschitz with the constant `K`. The
  neighbourhood depends on `x`, and nothing is said about two points different from `x`.
-/

open Set Filter Manifold Bundle MeasureTheory
open scoped Topology ENNReal NNReal

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [PseudoEMetricSpace Y]

/-- Along a `C¹` path of finite length. -/
private theorem edist_le_mul_pathELength {f : M → Y} {K : ℝ≥0}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, edist (f y) (f x) ≤ K * edist y x) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hfin : pathELength I γ 0 1 ≠ ⊤) :
    edist (f (γ 0)) (f (γ 1)) ≤ K * pathELength I γ 0 1 := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => by
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => 0) (h := fun y => K * edist y x) tendsto_const_nhds ?_
      (.of_forall fun _ => zero_le) (h x))
    have h1 : Tendsto (fun y => edist y x) (𝓝 x) (𝓝 0) := tendsto_iff_edist_tendsto_0.1 tendsto_id
    simpa using ENNReal.Tendsto.const_mul (a := K) h1 (.inr ENNReal.coe_ne_top)
  have hchord : ∀ {s t : ℝ}, s ≤ t → edist (γ s) (γ t) ≤ pathELength I γ s t := fun hst => by
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl hst
  set S : Set ℝ := {t | edist (f (γ 0)) (f (γ t)) ≤ K * pathELength I γ 0 t} with hS
  suffices Icc 0 1 ⊆ S from this (right_mem_Icc.2 zero_le_one)
  refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp [hS]) ?_
  · refine IsSeqClosed.isClosed fun t t₀ ht hlim => ?_
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim (.of_forall fun k => (ht k).2)
    refine ⟨?_, ht₀⟩
    have h1 : Tendsto (fun k => pathELength I γ t₀ (t k)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k => ∫⁻ r in Icc t₀ (t k), ‖mfderiv 𝓘(ℝ, ℝ) I γ r 1‖ₑ
          ∂volume.restrict (Icc 0 1)) atTop (𝓝 0) := by
        refine tendsto_setLIntegral_zero hfin ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
          (h := fun k => ENNReal.ofReal (t k - t₀)) tendsto_const_nhds ?_ (fun _ => zero_le)
          fun k => ?_
        · have := ENNReal.tendsto_ofReal (hlim.sub_const t₀)
          simpa using this
        · exact (Measure.restrict_apply_le _ _).trans (by rw [Real.volume_Icc])
      refine h2.congr fun k => ?_
      rw [pathELength, Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2]
      exact Icc_subset_Icc ht₀.1 (ht k).2.2
    have h3 : ∀ k, edist (f (γ 0)) (f (γ (t k))) ≤
        K * (pathELength I γ 0 t₀ + pathELength I γ t₀ (t k)) := fun k => by
      refine (ht k).1.trans ?_
      gcongr
      rcases le_total (t k) t₀ with h4 | h4
      · exact (pathELength_mono le_rfl h4).trans le_self_add
      · exact (pathELength_add ht₀.1 h4).ge
    have h5 := ENNReal.Tendsto.const_mul (a := K) (h1.const_add (pathELength I γ 0 t₀))
      (.inr ENNReal.coe_ne_top)
    rw [add_zero] at h5
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.edist
      (((hf.comp hγ.continuous).tendsto t₀).comp hlim)) h5 h3
  · rintro t ⟨ht, ht0, ht1⟩ y hy
    have h1 : ∀ᶠ s in 𝓝[>] t, edist (f (γ s)) (f (γ t)) ≤ K * edist (γ s) (γ t) :=
      (hγ.continuous.continuousAt.eventually (h (γ t))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs1⟩ := (h1.and (Ioc_mem_nhdsGT hy)).exists
    refine ⟨s, ?_, hs1⟩
    calc edist (f (γ 0)) (f (γ s)) ≤ edist (f (γ 0)) (f (γ t)) + edist (f (γ t)) (f (γ s)) :=
          edist_triangle _ _ _
      _ ≤ K * pathELength I γ 0 t + K * pathELength I γ t s := by
          gcongr
          · exact ht
          · rw [edist_comm]
            refine hs.trans ?_
            gcongr
            rw [edist_comm]
            exact hchord hs1.1.le
      _ = K * pathELength I γ 0 s := by rw [← mul_add, pathELength_add ht0 hs1.1.le]

variable (I) in
include I in
/-- **From points to pairs of points**: if every point `x` of a Riemannian manifold has a
neighbourhood on which `d(f y, f x) ≤ K d(y, x)`, then `f` is Lipschitz with the constant `K`. -/
theorem lipschitzWith_of_forall_eventually_edist_le {f : M → Y} {K : ℝ≥0}
    (hK : K ≠ 0) (h : ∀ x, ∀ᶠ y in 𝓝 x, edist (f y) (f x) ≤ K * edist y x) :
    LipschitzWith K f := by
  intro x y
  rw [IsRiemannianManifold.out (I := I) x y,
    ← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hK) ENNReal.coe_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hl, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hr
    (zero_lt_one (α := ℝ))
  rw [ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hK) ENNReal.coe_ne_top, ← h0, ← h1]
  exact (edist_le_mul_pathELength h hγ hl.ne_top).trans (mul_le_mul_right hl.le _)
