/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Holder.Products
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Locally Hölder continuous functions

`LocallyHolderOn α f s` means that every point of `s` is the centre of a ball on which `f` is Hölder
continuous with the exponent `α`. The constant and the radius may depend on the point. It is the
regularity of the second derivatives and of the right sides in the theorems of existence on an open
set `s`.

* `LocallyHolderOn.add`, `LocallyHolderOn.sub`, `LocallyHolderOn.bilinear`: sums and products.
* `ContDiffOn.locallyHolderOn`: functions of class `C¹` on an open set.
* `LocallyHolderOn.exists_holderOnWith`: on compact subsets the function is Hölder continuous.
* `LocallyHolderOn.exists_holderWith`: if it has compact support, it is Hölder continuous on the
  whole space.
-/

open Set Filter Metric HolderSpace
open scoped Topology NNReal

section Metric

variable {X G : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup G] {α β : ℝ≥0} {f g : X → G}
  {s t : Set X}

/-- Every point of `s` is the centre of a ball on which `f` is Hölder continuous with the exponent
`α`. -/
def LocallyHolderOn (α : ℝ≥0) (f : X → G) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ δ > 0, ∃ M : ℝ≥0, HolderOnWith M α f (ball x δ)

theorem HolderOnWith.locallyHolderOn {M : ℝ≥0} (h : HolderOnWith M α f s) (hs : IsOpen s) :
    LocallyHolderOn α f s := fun x hx => by
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hs x hx
  exact ⟨δ, hδ, M, h.mono hδs⟩

namespace LocallyHolderOn

theorem mono (h : LocallyHolderOn α f t) (hst : s ⊆ t) : LocallyHolderOn α f s := fun x hx =>
  h x (hst hx)

/-- A ball in the open set `s` on which `f` is Hölder continuous and bounded by the same constant.
-/
theorem exists_ball (h : LocallyHolderOn α f s) (hs : IsOpen s) {x : X} (hx : x ∈ s) :
    ∃ δ > 0, δ ≤ 1 ∧ ball x δ ⊆ s ∧ ∃ M : ℝ≥0, HolderOnWith M α f (ball x δ) ∧
      ∀ y ∈ ball x δ, ‖f y‖ ≤ M := by
  obtain ⟨δ, hδ, M, hM⟩ := h x hx
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hs x hx
  have h1 : ball x (min 1 (min δ ε)) ⊆ ball x δ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨min 1 (min δ ε), by positivity, min_le_left _ _,
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hεs, M + ‖f x‖₊,
    (hM.mono h1).mono_const le_self_add, fun y hy => ?_⟩
  have h2 := holderOnWith_iff_norm_sub_le.1 hM y (h1 hy) x (mem_ball_self hδ)
  have h3 : dist y x ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one dist_nonneg ((mem_ball.1 hy).le.trans (min_le_left _ _)) α.coe_nonneg
  have h4 := norm_le_norm_add_norm_sub' (f y) (f x)
  have h5 : M * dist y x ^ (α : ℝ) ≤ M := mul_le_of_le_one_right M.coe_nonneg h3
  push_cast
  linarith

theorem congr (h : LocallyHolderOn α f s) (hs : IsOpen s) (hfg : EqOn g f s) :
    LocallyHolderOn α g s := fun x hx => by
  obtain ⟨δ, hδ, -, hδs, M, hM, -⟩ := h.exists_ball hs hx
  refine ⟨δ, hδ, M, holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_⟩
  rw [hfg (hδs hy), hfg (hδs hz)]
  exact holderOnWith_iff_norm_sub_le.1 hM y hy z hz

theorem continuousAt (h : LocallyHolderOn α f s) (hα : 0 < α) {x : X} (hx : x ∈ s) :
    ContinuousAt f x := by
  obtain ⟨δ, hδ, M, hM⟩ := h x hx
  exact (hM.continuousOn hα).continuousAt (ball_mem_nhds x hδ)

theorem continuousOn (h : LocallyHolderOn α f s) (hα : 0 < α) : ContinuousOn f s := fun _ hx =>
  (h.continuousAt hα hx).continuousWithinAt

theorem of_exponent_le (h : LocallyHolderOn β f s) (hs : IsOpen s) (hαβ : α ≤ β) :
    LocallyHolderOn α f s := fun x hx => by
  obtain ⟨δ, hδ, -, -, M, hM, hA⟩ := h.exists_ball hs hx
  exact ⟨δ, hδ, _, hM.of_exponent_le hA hαβ⟩

theorem const (c : G) : LocallyHolderOn α (fun _ : X => c) s := fun _ _ =>
  ⟨1, one_pos, 0, holderOnWith_iff_norm_sub_le.2 fun _ _ _ _ => by simp⟩

theorem add (hf : LocallyHolderOn α f s) (hg : LocallyHolderOn α g s) :
    LocallyHolderOn α (fun x => f x + g x) s := fun x hx => by
  obtain ⟨δ, hδ, M, hM⟩ := hf x hx
  obtain ⟨ε, hε, N, hN⟩ := hg x hx
  refine ⟨min δ ε, lt_min hδ hε, M + N, holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_⟩
  have h1 := holderOnWith_iff_norm_sub_le.1 (hM.mono (ball_subset_ball (min_le_left δ ε))) y hy z hz
  have h2 := holderOnWith_iff_norm_sub_le.1 (hN.mono (ball_subset_ball (min_le_right δ ε))) y hy z
    hz
  rw [add_sub_add_comm, NNReal.coe_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem neg (hf : LocallyHolderOn α f s) : LocallyHolderOn α (fun x => -f x) s := fun x hx => by
  obtain ⟨δ, hδ, M, hM⟩ := hf x hx
  refine ⟨δ, hδ, M, holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact holderOnWith_iff_norm_sub_le.1 hM y hy z hz

theorem sub (hf : LocallyHolderOn α f s) (hg : LocallyHolderOn α g s) :
    LocallyHolderOn α (fun x => f x - g x) s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- On a compact subset a locally Hölder continuous function is Hölder continuous. -/
theorem exists_holderOnWith (h : LocallyHolderOn α f s) (hα : 0 < α) {K : Set X} (hK : IsCompact K)
    (hKs : K ⊆ s) : ∃ M : ℝ≥0, HolderOnWith M α f K :=
  hK.exists_holderOnWith hα fun x hx => h x (hKs hx)

/-- A locally Hölder continuous function with compact support is Hölder continuous on the whole
space. -/
theorem exists_holderWith [ProperSpace X] (h : LocallyHolderOn α f univ) (hα : 0 < α)
    (hc : HasCompactSupport f) : ∃ M : ℝ≥0, HolderWith M α f := by
  obtain ⟨M, hM⟩ := h.exists_holderOnWith hα (hc.isCompact.cthickening (r := 1)) (subset_univ _)
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous (continuousOn_univ.1 (h.continuousOn hα))
  have hA0 : ∀ x, ‖f x‖ ≤ A.toNNReal := fun x => (hA x).trans (Real.le_coe_toNNReal A)
  -- the case that one of the two points is in the support
  have key : ∀ x ∈ tsupport f, ∀ y, ‖f x - f y‖ ≤ (M + 2 * A.toNNReal) * dist x y ^ (α : ℝ) := by
    intro x hx y
    by_cases hxy : dist x y ≤ 1
    · refine (holderOnWith_iff_norm_sub_le.1 hM x (self_subset_cthickening _ hx) y
        (mem_cthickening_of_dist_le y x 1 _ hx (by rwa [dist_comm]))).trans ?_
      gcongr
      linarith [A.toNNReal.coe_nonneg]
    · have h1 : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow (not_le.1 hxy).le α.coe_nonneg
      have h2 := norm_sub_le (f x) (f y)
      have h3 : (M + 2 * A.toNNReal : ℝ) * 1 ≤ (M + 2 * A.toNNReal) * dist x y ^ (α : ℝ) := by
        gcongr
      linarith [hA0 x, hA0 y, M.coe_nonneg]
  refine ⟨M + 2 * A.toNNReal, holderWith_iff_norm_sub_le.2 fun x y => ?_⟩
  push_cast
  by_cases hx : x ∈ tsupport f
  · exact key x hx y
  by_cases hy : y ∈ tsupport f
  · rw [norm_sub_rev, dist_comm]
    exact key y hy x
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, sub_self,
      norm_zero]
    positivity

end LocallyHolderOn

end Metric

section Normed

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {α : ℝ≥0} {s : Set E}

/-- Products, for a continuous bilinear map. -/
theorem LocallyHolderOn.bilinear (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    (hf : LocallyHolderOn α f s) (hg : LocallyHolderOn α g s) (hs : IsOpen s) (hα : 0 < α) :
    LocallyHolderOn α (fun x => B (f x) (g x)) s := fun x hx => by
  obtain ⟨δ, hδ, -, -, M, hM, hA⟩ := hf.exists_ball hs hx
  obtain ⟨ε, hε, -, -, N, hN, hA'⟩ := hg.exists_ball hs hx
  have h1 := ball_subset_ball (x := x) (min_le_left δ ε)
  have h2 := ball_subset_ball (x := x) (min_le_right δ ε)
  have h3 : MemHolderSpace 0 α f (ball x (min δ ε)) :=
    (memHolderSpace_zero_iff hα).2 ⟨⟨M, fun y hy => hA y (h1 hy)⟩, M, hM.mono h1⟩
  have h4 : MemHolderSpace 0 α g (ball x (min δ ε)) :=
    (memHolderSpace_zero_iff hα).2 ⟨⟨N, fun y hy => hA' y (h2 hy)⟩, N, hN.mono h2⟩
  have h5 : MemHolderSpace 0 α (fun x => B (f x) (g x)) (ball x (min δ ε)) := by
    refine ⟨contDiffOn_zero.2 ?_, (eNorm_zero_bilinear_le B h3 h4).trans_lt ?_⟩
    · exact (B.continuous.comp_continuousOn (contDiffOn_zero.1 h3.contDiffOn)).clm_apply
        (contDiffOn_zero.1 h4.contDiffOn)
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top _root_.eNorm_lt_top h3.eNorm_lt_top)
        h4.eNorm_lt_top
  obtain ⟨M', hM'⟩ := ((memHolderSpace_zero_iff hα).1 h5).2
  exact ⟨min δ ε, lt_min hδ hε, M', hM'⟩

theorem LocallyHolderOn.mul {f g : E → ℝ} (hf : LocallyHolderOn α f s) (hg : LocallyHolderOn α g s)
    (hs : IsOpen s) (hα : 0 < α) : LocallyHolderOn α (fun x => f x * g x) s :=
  hf.bilinear (ContinuousLinearMap.mul ℝ ℝ) hg hs hα

/-- Functions of class `C¹` on an open set are locally Hölder continuous. -/
theorem ContDiffOn.locallyHolderOn {f : E → F} (hf : ContDiffOn ℝ 1 f s) (hs : IsOpen s)
    (hα : α ≤ 1) : LocallyHolderOn α f s := by
  have h : LocallyHolderOn 1 f s := fun x hx => by
    obtain ⟨K, t, ht, hK⟩ := (hf.contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
    obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨δ, hδ, K, holderOnWith_one.2 (hK.mono hδt)⟩
  exact h.of_exponent_le hs hα

end Normed

/-- The function `√x` is locally Hölder continuous with the exponent `1` on `(0, ∞)`, but it is not
Hölder continuous with the exponent `1` on this set. -/
example : LocallyHolderOn 1 Real.sqrt (Ioi 0) ∧
    ¬ ∃ M : ℝ≥0, HolderOnWith M 1 Real.sqrt (Ioi 0) := by
  refine ⟨ContDiffOn.locallyHolderOn (fun x hx => ?_) isOpen_Ioi le_rfl, ?_⟩
  · exact (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  · rintro ⟨M, hM⟩
    set t : ℝ := (3 * M + 3)⁻¹ with ht
    have ht0 : 0 < t := by positivity
    have h := holderOnWith_iff_norm_sub_le.1 hM ((2 * t) ^ 2) (mem_Ioi.2 (by positivity)) (t ^ 2)
      (mem_Ioi.2 (by positivity))
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), NNReal.coe_one, Real.rpow_one,
      Real.dist_eq, Real.norm_eq_abs, show 2 * t - t = t by ring, abs_of_pos ht0,
      show (2 * t) ^ 2 - t ^ 2 = 3 * t * t by ring, abs_of_pos (by positivity)] at h
    have h1 : t * (3 * M + 3) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [mul_pos ht0 ht0]
