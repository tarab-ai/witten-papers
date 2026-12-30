/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Maps near an injective immersion of a torus are injective

Let `Λ` be a group of translations of a convex set `U`, and let `G : U → V` be of class `C¹`.
Suppose that `G` is an immersion at the points of a compact set `K ⊆ U`, and that `G z = G z'` for
`z, z' ∈ K` only if `z' - z ∈ Λ`. Then every map `H` which is invariant under `Λ` and close enough
to `G` in the norm of `C¹` has the same property.

## Main statement

* `exists_forall_injective_of_near`
-/

open Filter Set Metric
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Near a point where the derivative is bounded below, the map is bounded below. -/
theorem exists_ball_le_norm_sub {U : Set E} (hU : Convex ℝ U) {G : E → V} {G' : E → E →L[ℝ] V}
    (hG : ∀ z ∈ U, HasFDerivWithinAt G (G' z) U z) (hG' : ContinuousOn G' U) {z₀ : E} (h₀ : z₀ ∈ U)
    {c : ℝ} (hc : 0 < c) (h : ∀ v, 2 * c * ‖v‖ ≤ ‖G' z₀ v‖) :
    ∃ r > 0, ∀ z ∈ U ∩ ball z₀ r, ∀ w ∈ U ∩ ball z₀ r, c * ‖z - w‖ ≤ ‖G z - G w‖ := by
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1
    ((hG' z₀ h₀).preimage_mem_nhdsWithin (closedBall_mem_nhds (G' z₀) hc))
  refine ⟨r, hr, fun z hz w hw => ?_⟩
  have h2 := (hU.inter (convex_ball z₀ r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := G) (f' := G') (φ := G' z₀) (C := c)
    (fun x (hx : x ∈ U ∩ ball z₀ r) => (hG x hx.1).mono inter_subset_left)
    (fun x (hx : x ∈ U ∩ ball z₀ r) => mem_closedBall_iff_norm.1 (h1 ⟨hx.2, hx.1⟩)) hw hz
  have h3 := norm_sub_norm_le (G' z₀ (z - w)) (G z - G w)
  rw [norm_sub_rev (G' z₀ (z - w))] at h3
  linarith [h (z - w)]

/-- **Maps near an injective immersion are injective**, modulo a group of translations. -/
theorem exists_forall_injective_of_near [FiniteDimensional ℝ E] {U K : Set E} (hU : Convex ℝ U)
    (hK : IsCompact K) (hKU : K ⊆ U) (Λ : AddSubgroup E) (hΛ : ∀ l ∈ Λ, ∀ z ∈ U, z + l ∈ U)
    {G : E → V} {G' : E → E →L[ℝ] V} (hG : ∀ z ∈ U, HasFDerivWithinAt G (G' z) U z)
    (hG' : ContinuousOn G' U) (himm : ∀ z ∈ K, Function.Injective (G' z))
    (hinj : ∀ z ∈ K, ∀ z' ∈ K, G z = G z' → z' - z ∈ Λ) :
    ∃ δ > 0, ∀ (H : E → V) (H' : E → E →L[ℝ] V), (∀ z ∈ U, HasFDerivWithinAt H (H' z) U z) →
      (∀ z ∈ U, ‖H z - G z‖ ≤ δ) → (∀ z ∈ U, ‖H' z - G' z‖ ≤ δ) →
      (∀ l ∈ Λ, ∀ z ∈ U, H (z + l) = H z) →
      ∀ z ∈ K, ∀ z' ∈ K, H z = H z' → z' - z ∈ Λ := by
  by_contra! hcon
  choose H H' hH h0 h1 hHper z hz z' hz' heq hnot using
    fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hGc : ContinuousOn G U := fun z hz => (hG z hz).continuousWithinAt
  -- a limit of the pairs
  obtain ⟨⟨a, a'⟩, ⟨ha, ha'⟩, φ, hφ, hlim⟩ :=
    (hK.prod hK).tendsto_subseq fun n => (⟨hz n, hz' n⟩ : (z n, z' n) ∈ K ×ˢ K)
  have hl : Tendsto (fun n => z (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hl' : Tendsto (fun n => z' (φ n)) atTop (𝓝 a') := (continuous_snd.tendsto _).comp hlim
  have hδφ := hδ.comp hφ.tendsto_atTop
  have hGa : G a = G a' := by
    have e1 : Tendsto (fun n => G (z (φ n))) atTop (𝓝 (G a)) :=
      (hGc a (hKU ha)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall fun n => hKU (hz _)⟩)
    have e2 : Tendsto (fun n => G (z' (φ n))) atTop (𝓝 (G a')) :=
      (hGc a' (hKU ha')).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hl', .of_forall fun n => hKU (hz' _)⟩)
    refine sub_eq_zero.1 (tendsto_nhds_unique (e1.sub e2) (squeeze_zero_norm (fun n => ?_)
      (add_zero (0 : ℝ) ▸ hδφ.add hδφ)))
    have h2 := h0 (φ n) _ (hKU (hz (φ n)))
    have h3 := h0 (φ n) _ (hKU (hz' (φ n)))
    rw [heq, norm_sub_rev] at h2
    calc ‖G (z (φ n)) - G (z' (φ n))‖ = ‖(G (z (φ n)) - H (φ n) (z' (φ n)))
          + (H (φ n) (z' (φ n)) - G (z' (φ n)))‖ := by rw [sub_add_sub_cancel]
      _ ≤ 1 / ((φ n : ℝ) + 1) + 1 / ((φ n : ℝ) + 1) := (norm_add_le _ _).trans (add_le_add h2 h3)
  have hmem := hinj a ha a' ha' hGa
  -- the map `G` is bounded below near `a`
  obtain ⟨c, hc, hca⟩ : ∃ c > 0, ∀ v, 2 * c * ‖v‖ ≤ ‖G' a v‖ := by
    obtain ⟨K₀, hK₀, h2⟩ := (G' a).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 (himm a ha))
    refine ⟨(K₀ : ℝ)⁻¹ / 2, by positivity, fun v => ?_⟩
    have h3 := h2.le_mul_norm (map_zero _) v
    rw [mul_div_cancel₀ _ two_ne_zero, inv_mul_le_iff₀ (by exact_mod_cast hK₀)]
    exact h3
  obtain ⟨r, hr, hball⟩ := exists_ball_le_norm_sub hU hG hG' (hKU ha) hc hca
  have hl2 : Tendsto (fun n => z' (φ n) + -(a' - a)) atTop (𝓝 a) := by
    simpa using hl'.add_const (-(a' - a))
  obtain ⟨n, h2, h3, h4⟩ := ((hl.eventually_mem (ball_mem_nhds a hr)).and
    ((hl2.eventually_mem (ball_mem_nhds a hr)).and (hδφ.eventually_lt_const hc))).exists
  set m := φ n
  have hw := hΛ _ (neg_mem hmem) _ (hKU (hz' m))
  have h5 := hball _ ⟨hKU (hz m), h2⟩ _ ⟨hw, h3⟩
  -- `H - G` has a small Lipschitz constant
  have h6 := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => H m z - G z)
    (f' := fun z => H' m z - G' z) (fun x hx => (hH m x hx).sub (hG x hx)) (h1 m) hw
    (hKU (hz m))
  simp only [hHper m _ (neg_mem hmem) _ (hKU (hz' m)), heq m] at h6
  have h7 : ‖z m - (z' m + -(a' - a))‖ = 0 := by
    have e1 : H m (z' m) - G (z m) - (H m (z' m) - G (z' m + -(a' - a))) =
        -(G (z m) - G (z' m + -(a' - a))) := by abel
    rw [e1, norm_neg] at h6
    by_contra h8
    have h9 : 0 < ‖z m - (z' m + -(a' - a))‖ := (norm_nonneg _).lt_of_ne' h8
    exact absurd ((mul_le_mul_iff_left₀ h9).1 (h5.trans h6)) (not_le.2 h4)
  refine hnot m ?_
  have h8 : z' m - z m = a' - a := by
    rw [sub_eq_zero.1 (norm_eq_zero.1 h7)]; abel
  rw [h8]
  exact hmem

/-! ### Example -/

/-- A closed curve `H : ℝ → ℂ` of period `2π` which is close to the unit circle in the norm of `C¹`
runs once through its image. -/
example : ∃ δ > 0, ∀ H H' : ℝ → ℂ, (∀ x, HasDerivAt H (H' x) x) → (∀ x, H (x + 2 * Real.pi) = H x) →
    (∀ x, ‖H x - Complex.exp (x * Complex.I)‖ ≤ δ) →
    (∀ x, ‖H' x - Complex.exp (x * Complex.I) * Complex.I‖ ≤ δ) →
    ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ x' ∈ Icc (0 : ℝ) (2 * Real.pi), H x = H x' →
      ∃ n : ℤ, x' - x = n * (2 * Real.pi) := by
  let G' : ℝ → ℂ := fun x => Complex.exp (x * Complex.I) * Complex.I
  have hG (x : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (x * Complex.I)) (G' x) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).cexp
  have hs (v : ℂ) : ‖ContinuousLinearMap.toSpanSingleton ℝ v‖ = ‖v‖ := by simp
  have hc : Continuous G' := by fun_prop
  obtain ⟨δ, hδ, h⟩ := exists_forall_injective_of_near (U := univ) convex_univ
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) (subset_univ _)
    (AddSubgroup.zmultiples (2 * Real.pi)) (fun _ _ _ _ => mem_univ _)
    (G := fun x : ℝ => Complex.exp (x * Complex.I))
    (G' := fun x => ContinuousLinearMap.toSpanSingleton ℝ (G' x))
    (fun x _ => (hG x).hasFDerivAt.hasFDerivWithinAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.comp hc).continuousOn
    (fun x _ a b hab => by
      have h1 : G' x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
      exact smul_left_injective ℝ h1 hab)
    (fun x _ x' _ hx => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hx
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨-n, ?_⟩
      have h1 : (x : ℂ) = x' + n * (2 * Real.pi) :=
        mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring))
      have h2 : x = x' + n * (2 * Real.pi) := by exact_mod_cast h1
      rw [h2, zsmul_eq_mul]
      push_cast
      ring)
  refine ⟨δ, hδ, fun H H' hH hper h0 h1 x hx x' hx' hxx => ?_⟩
  have h2 := h H (fun x => ContinuousLinearMap.toSpanSingleton ℝ (H' x))
    (fun x _ => (hH x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => h0 x)
    (fun x _ => by
      have h2 : ContinuousLinearMap.toSpanSingleton ℝ (H' x) -
          ContinuousLinearMap.toSpanSingleton ℝ (G' x) =
            ContinuousLinearMap.toSpanSingleton ℝ (H' x - G' x) := by
        ext; simp
      rw [h2, hs]
      exact h1 x)
    (fun l hl x _ => by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hl
      exact (show Function.Periodic H (2 * Real.pi) from hper).zsmul n x) x hx x' hx' hxx
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩
