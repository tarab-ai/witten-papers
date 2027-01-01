/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.CircleRecognition
import Geomlib.Manifold.Riemannian.Curvature
import Geomlib.Manifold.Riemannian.SecondCountable

/-!
# Compact Riemannian manifolds of dimension one

A compact Riemannian manifold of dimension `1` with a finite distance is isometric to a circle
`ℝ / Lℤ`. The metric need only be continuous.

For the proof let `C` be a chart with values in `ℝ` near `x`. A short path between two points runs
through all points between them, so the distance is additive for points in the order of `C`. So the
distance from `x`, with a sign, is an isometric chart.

## Main statements

* `isIntervalBall_of_openPartialHomeomorph`: isometric charts, for metric spaces with short paths.
* `IsRiemannianManifold.exists_isometryEquiv_addCircle`: the theorem.
* `nonempty_isometryEquiv_addCircle`: the case of a closed manifold with `Ric ≥ 0`.
-/

open Set Filter Metric Bundle Module
open scoped Manifold Topology ENNReal

/-- **Isometric charts of dimension one.** Let `x` and `y` with `d(x, y) < r` always be joined by a
path on which the distances to `x` and `y` have a sum less than `r`. If a neighbourhood of `x` is
homeomorphic to an open set of `ℝ`, then a ball round `x` is isometric to an interval. -/
theorem isIntervalBall_of_openPartialHomeomorph {X : Type*} [MetricSpace X]
    (hP : ∀ (x y : X) (r : ℝ), dist x y < r → ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧
      γ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist x (γ t) + dist (γ t) y < r)
    (C : OpenPartialHomeomorph X ℝ) {x : X} (hx : x ∈ C.source) : ∃ ρ > 0, IsIntervalBall x ρ := by
  classical
  obtain ⟨ρ₀, hρ₀, hC⟩ := Metric.isOpen_iff.1 C.open_source x hx
  set ρ := ρ₀ / 3 with hρdef
  have hρ : 0 < ρ := by positivity
  have hsub : ball x ρ ⊆ C.source := (ball_subset_ball (by linarith)).trans hC
  have hxρ : x ∈ ball x ρ := mem_ball_self hρ
  -- the distance is additive for points in the order of the chart
  have hadd : ∀ a ∈ ball x ρ, ∀ b ∈ ball x ρ, ∀ z ∈ ball x ρ, C a ≤ C z → C z ≤ C b →
      dist a z + dist z b = dist a b := by
    intro a ha b hb z hz haz hzb
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_) (dist_triangle a z b)
    have hab : dist a b < 2 * ρ := by
      rw [mem_ball] at ha hb
      linarith [dist_triangle_right a b x]
    obtain ⟨γ, hγ, h0, h1, h2⟩ := hP a b (min r (2 * ρ)) (lt_min hr hab)
    have h3 : MapsTo γ (Icc 0 1) C.source := fun t ht => hC (by
      have h4 := (h2 t ht).trans_le (min_le_right _ _)
      rw [mem_ball] at ha ⊢
      have h5 := dist_triangle_left (γ t) x a
      have h6 := dist_nonneg (x := γ t) (y := b)
      linarith)
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one (C.continuousOn.comp hγ h3)
      (show C z ∈ Icc ((C ∘ γ) 0) ((C ∘ γ) 1) by
        rw [Function.comp_apply, Function.comp_apply, h0, h1]
        exact ⟨haz, hzb⟩)
    have h4 : γ t = z := C.injOn (h3 ht) (hsub hz) htz
    rw [← h4]
    exact ((h2 t ht).trans_le (min_le_left _ _)).le
  -- the distance from `x` with a sign
  let f : X → ℝ := fun z => if C x ≤ C z then dist x z else -dist x z
  have hf0 : f x = 0 := by simp [f]
  have hfle : ∀ a ∈ ball x ρ, ∀ b ∈ ball x ρ, C a ≤ C b → f b - f a = dist a b := by
    intro a ha b hb hab
    rcases le_or_gt (C x) (C a) with h1 | h1
    · have h2 : f a = dist x a := ite_eq_left h1
      have h3 : f b = dist x b := ite_eq_left (h1.trans hab)
      rw [h2, h3, ← hadd x hxρ b hb a ha h1 hab]
      ring
    · have h2 : f a = -dist x a := ite_eq_right (not_le.2 h1)
      rcases le_or_gt (C x) (C b) with h3 | h3
      · have h4 : f b = dist x b := ite_eq_left h3
        rw [h2, h4, ← hadd a ha b hb x hxρ h1.le h3, dist_comm a x]
        ring
      · have h4 : f b = -dist x b := ite_eq_right (not_le.2 h3)
        rw [h2, h4, dist_comm x a, dist_comm x b, ← hadd a ha x hxρ b hb hab h3.le]
        ring
  have hf : ∀ a ∈ ball x ρ, ∀ b ∈ ball x ρ, dist (f a) (f b) = dist a b := by
    intro a ha b hb
    rcases le_total (C a) (C b) with h1 | h1
    · rw [dist_comm, Real.dist_eq, hfle a ha b hb h1, abs_of_nonneg dist_nonneg]
    · rw [Real.dist_eq, hfle b hb a ha h1, abs_of_nonneg dist_nonneg, dist_comm]
  have hfc : ContinuousOn f (ball x ρ) := (LipschitzOnWith.of_dist_le_mul (K := 1)
    fun a ha b hb => by rw [hf a ha b hb, NNReal.coe_one, one_mul]).continuousOn
  -- points on both sides of `x`
  have hside : ∀ᶠ s in 𝓝 (C x), s ∈ C.target ∧ C.symm s ∈ ball x ρ :=
    (C.open_target.eventually_mem (C.map_source hx)).and
      ((C.continuousAt_symm (C.map_source hx)).eventually (by
        rw [C.left_inv hx]
        exact isOpen_ball.eventually_mem hxρ))
  obtain ⟨δ, hδ, hside⟩ := Metric.eventually_nhds_iff_ball.1 hside
  have hp := hside (C x + δ / 2) (by
    rw [mem_ball, dist_self_add_left, Real.norm_of_nonneg (by positivity)]
    linarith)
  have hm := hside (C x - δ / 2) (by
    rw [mem_ball, dist_self_sub_left, Real.norm_of_nonneg (by positivity)]
    linarith)
  set p := C.symm (C x + δ / 2)
  set m := C.symm (C x - δ / 2)
  have hCp : C p = C x + δ / 2 := C.right_inv hp.1
  have hCm : C m = C x - δ / 2 := C.right_inv hm.1
  have hfp : f p = dist x p := ite_eq_left (by linarith)
  have hfm : f m = -dist x m := ite_eq_right (not_le.2 (by linarith))
  have hxp : 0 < dist x p := dist_pos.2 fun h => by rw [← h] at hCp; linarith
  have hxm : 0 < dist x m := dist_pos.2 fun h => by rw [← h] at hCm; linarith
  have hpρ : dist x p < ρ := by rw [dist_comm]; exact hp.2
  have hmρ : dist x m < ρ := by rw [dist_comm]; exact hm.2
  set ρ' := min (dist x p) (dist x m)
  have hρ' : 0 < ρ' := lt_min hxp hxm
  have hρ'ρ : ρ' ≤ ρ := (min_le_left _ _).trans hpρ.le
  -- a path from `x` to a point of the ball stays in the ball
  have hpath : ∀ y, dist x y < ρ → ∃ γ : ℝ → X, ContinuousOn (f ∘ γ) (Icc 0 1) ∧ γ 0 = x ∧
      γ 1 = y ∧ MapsTo γ (Icc 0 1) (ball x ρ) := fun y hy => by
    obtain ⟨γ, hγ, h0, h1, h2⟩ := hP x y ρ hy
    have h3 : MapsTo γ (Icc 0 1) (ball x ρ) := fun t ht => by
      rw [mem_ball, dist_comm]
      linarith [h2 t ht, dist_nonneg (x := γ t) (y := y)]
    exact ⟨γ, hfc.comp hγ h3, h0, h1, h3⟩
  have hsurj : ∀ s ∈ ball (0 : ℝ) ρ', ∃ z ∈ ball x ρ, f z = s := fun s hs => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs
    rcases le_total 0 s with h1 | h1
    · obtain ⟨γ, hγ, h2, h3, h4⟩ := hpath p hpρ
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one hγ
        (show s ∈ Icc ((f ∘ γ) 0) ((f ∘ γ) 1) by
          rw [Function.comp_apply, Function.comp_apply, h2, h3, hf0, hfp]
          exact ⟨h1, hs.2.le.trans (min_le_left _ _)⟩)
      exact ⟨γ t, h4 ht, hts⟩
    · obtain ⟨γ, hγ, h2, h3, h4⟩ := hpath m hmρ
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc' zero_le_one hγ
        (show s ∈ Icc ((f ∘ γ) 1) ((f ∘ γ) 0) by
          rw [Function.comp_apply, Function.comp_apply, h2, h3, hf0, hfm]
          exact ⟨(neg_le_neg (min_le_right _ _)).trans hs.1.le, h1⟩)
      exact ⟨γ t, h4 ht, hts⟩
  have : Nonempty X := ⟨x⟩
  choose! g hg hfg using hsurj
  have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ρ' := mem_ball_self hρ'
  have hg0 : g 0 = x := by
    rw [← dist_eq_zero, ← hf _ (hg 0 h0) _ hxρ, hfg 0 h0, hf0, dist_self]
  have hgd : ∀ s ∈ ball (0 : ℝ) ρ', ∀ t ∈ ball (0 : ℝ) ρ', dist (g s) (g t) = dist s t :=
    fun s hs t ht => by rw [← hf _ (hg s hs) _ (hg t ht), hfg s hs, hfg t ht]
  refine ⟨ρ', hρ', g, hg0, Subset.antisymm ?_ fun z hz => ?_, hgd⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [mem_ball, ← hg0, hgd s hs 0 h0]
    exact hs
  · have hzρ : z ∈ ball x ρ := ball_subset_ball hρ'ρ hz
    have h1 : f z ∈ ball (0 : ℝ) ρ' := by
      rw [mem_ball, ← hf0, hf z hzρ x hxρ]
      exact hz
    refine ⟨f z, h1, ?_⟩
    rw [← dist_eq_zero, ← hf _ (hg _ h1) _ hzρ, hfg _ h1, dist_self]

namespace IsRiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I in
/-- Two points of a Riemannian manifold with `d(x, y) < r` are joined by a path on which the
distances to `x` and `y` have a sum less than `r`. -/
theorem exists_path_dist_add_dist_lt {x y : M} {r : ℝ} (h : dist x y < r) :
    ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist x (γ t) + dist (γ t) y < r := by
  have hr : 0 < r := dist_nonneg.trans_lt h
  have h1 : Manifold.riemannianEDist I x y < ENNReal.ofReal r := by
    rw [← IsRiemannianManifold.out (I := I) x y, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).2 h
  obtain ⟨γ, h0, h1', hγ, hl⟩ := Manifold.exists_lt_of_riemannianEDist_lt h1
  refine ⟨γ, hγ.continuousOn, h0, h1', fun t ht => ?_⟩
  have h2 : edist x (γ t) ≤ Manifold.pathELength I γ 0 t := by
    rw [IsRiemannianManifold.out (I := I) x (γ t)]
    exact Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1
  have h3 : edist (γ t) y ≤ Manifold.pathELength I γ t 1 := by
    rw [IsRiemannianManifold.out (I := I) (γ t) y]
    exact Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1' ht.2
  have h4 := (add_le_add h2 h3).trans_lt
    ((Manifold.pathELength_add ht.1 ht.2).trans_lt hl)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at h4
  exact (ENNReal.ofReal_lt_ofReal_iff hr).1 h4

/-- **A compact Riemannian manifold of dimension one is a circle.** -/
theorem exists_isometryEquiv_addCircle [CompactSpace M] [Nonempty M] [BoundarylessManifold I M]
    (hE : finrank ℝ E = 1) : ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ᵢ AddCircle L) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hE
  have := preconnectedSpace I M
  let ψ : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_self])
  exact _root_.exists_isometryEquiv_addCircle (hasIntermediatePoints I M) fun x =>
    isIntervalBall_of_openPartialHomeomorph (fun _ _ _ => exists_path_dist_add_dist_lt I)
      ((interiorChartAt I x).transHomeomorph ψ.toHomeomorph) (mem_interiorChartAt_source x)

end IsRiemannianManifold

/-- **A closed manifold of dimension one is a circle.** -/
theorem nonempty_isometryEquiv_addCircle {M : Type*} [MetricSpace M]
    (hM : IsClosedRicciNonneg 1 M) : ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ᵢ AddCircle L) := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  exact IsRiemannianManifold.exists_isometryEquiv_addCircle (𝓡 1) finrank_euclideanSpace_fin
