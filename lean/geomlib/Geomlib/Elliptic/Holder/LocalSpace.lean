/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Holder.Local
import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Functions which are locally in a Hölder space

`LocallyMemHolderSpace k α f s` means that every point of `s` is the centre of a ball on which `f`
is in `C^{k,α}`. On an open set this is the space `C^{k,α}_loc`. It can be described by induction
over `k`: `f` is in the space with `k + 1` if and only if `f` is differentiable and `fderiv ℝ f` is
in the space with `k`.

* `LocallyMemHolderSpace.zero_iff`: for `k = 0` it is `LocallyHolderOn α f s`.
* `LocallyMemHolderSpace.succ_iff`: the induction over `k`.
* `LocallyMemHolderSpace.add`, `LocallyMemHolderSpace.bilinear`, `LocallyMemHolderSpace.comp`: sums,
  products and compositions with functions of class `C^{k+1}`.
* `LocallyMemHolderSpace.of_forall_apply`: a function with values in `E →L[ℝ] F` is in the space if
  its values at each vector are.
* `ContDiffOn.locallyMemHolderSpace`, `LocallyMemHolderSpace.contDiffOn`:
  `C^{k+1} ⊆ C^{k,α}_loc ⊆ C^k`.
* `LocallyMemHolderSpace.contDiffPointwiseHolderAt`: the comparison with the pointwise class
  `ContDiffPointwiseHolderAt` of Mathlib.
-/

open Set Filter Metric HolderSpace
open scoped Topology NNReal ContDiff

variable {E : Type*} {F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ} {α : ℝ≥0} {f g : E → F} {s : Set E}

/-- Every point of `s` is the centre of a ball on which `f` is in `C^{k,α}`. -/
def LocallyMemHolderSpace (k : ℕ) (α : ℝ≥0) (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ δ > 0, MemHolderSpace k α f (ball x δ)

theorem MemHolderSpace.mono_ball {x : E} {δ δ' : ℝ} (h : MemHolderSpace k α f (ball x δ))
    (hδ : δ' ≤ δ) : MemHolderSpace k α f (ball x δ') :=
  h.mono (ball_subset_ball hδ) isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn

namespace LocallyMemHolderSpace

theorem mono {t : Set E} (h : LocallyMemHolderSpace k α f t) (hst : s ⊆ t) :
    LocallyMemHolderSpace k α f s := fun x hx => h x (hst hx)

/-- A ball inside of an open set, with an arbitrarily small radius. -/
theorem exists_ball (h : LocallyMemHolderSpace k α f s) (hs : IsOpen s) {x : E} (hx : x ∈ s) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, δ ≤ ε ∧ ball x δ ⊆ s ∧ MemHolderSpace k α f (ball x δ) := by
  obtain ⟨δ, hδ, hf⟩ := h x hx
  obtain ⟨δ', hδ', hs'⟩ := Metric.isOpen_iff.1 hs x hx
  exact ⟨min ε (min δ δ'), by positivity, min_le_left _ _,
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hs',
    hf.mono_ball ((min_le_right _ _).trans (min_le_left _ _))⟩

theorem congr (h : LocallyMemHolderSpace k α f s) (hs : IsOpen s) (hfg : EqOn g f s) :
    LocallyMemHolderSpace k α g s := fun x hx => by
  obtain ⟨δ, hδ, -, hδs, hf⟩ := h.exists_ball hs hx one_pos
  exact ⟨δ, hδ, hf.congr (hfg.mono hδs)⟩

theorem const (c : F) : LocallyMemHolderSpace k α (fun _ : E => c) s := fun _ _ =>
  ⟨1, one_pos, MemHolderSpace.const c⟩

theorem add (hf : LocallyMemHolderSpace k α f s) (hg : LocallyMemHolderSpace k α g s) :
    LocallyMemHolderSpace k α (fun x => f x + g x) s := fun x hx => by
  obtain ⟨δ, hδ, h1⟩ := hf x hx
  obtain ⟨ε, hε, h2⟩ := hg x hx
  exact ⟨min δ ε, lt_min hδ hε, (h1.mono_ball (min_le_left _ _)).add isOpen_ball.uniqueDiffOn
    (h2.mono_ball (min_le_right _ _))⟩

theorem clm_comp (A : F →L[ℝ] G) (hf : LocallyMemHolderSpace k α f s) :
    LocallyMemHolderSpace k α (fun x => A (f x)) s := fun x hx => by
  obtain ⟨δ, hδ, h1⟩ := hf x hx
  exact ⟨δ, hδ, h1.clm_comp A isOpen_ball.uniqueDiffOn⟩

theorem sub (hf : LocallyMemHolderSpace k α f s) (hg : LocallyMemHolderSpace k α g s) :
    LocallyMemHolderSpace k α (fun x => f x - g x) s := by
  have h := hf.add (hg.clm_comp (-ContinuousLinearMap.id ℝ F))
  simpa [sub_eq_add_neg] using h

theorem sum {ι : Type*} (t : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ t, LocallyMemHolderSpace k α (f i) s) :
    LocallyMemHolderSpace k α (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (0 : F)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Products, for a continuous bilinear map. -/
theorem bilinear (B : F →L[ℝ] G →L[ℝ] H) {g : E → G} (hf : LocallyMemHolderSpace k α f s)
    (hg : LocallyMemHolderSpace k α g s) (hα : α ≤ 1) :
    LocallyMemHolderSpace k α (fun x => B (f x) (g x)) s := fun x hx => by
  obtain ⟨δ, hδ, h1⟩ := hf x hx
  obtain ⟨ε, hε, h2⟩ := hg x hx
  exact ⟨min δ ε, lt_min hδ hε, (h1.mono_ball (min_le_left _ _)).bilinear isOpen_ball.uniqueDiffOn
    (convex_ball _ _) hα B (h2.mono_ball (min_le_right _ _))⟩

theorem prodMk {g : E → G} (hf : LocallyMemHolderSpace k α f s)
    (hg : LocallyMemHolderSpace k α g s) : LocallyMemHolderSpace k α (fun x => (f x, g x)) s := by
  have h := (hf.clm_comp (ContinuousLinearMap.inl ℝ F G)).add
    (hg.clm_comp (ContinuousLinearMap.inr ℝ F G))
  simpa using h

theorem of_succ (h : LocallyMemHolderSpace (k + 1) α f s) (hα : α ≤ 1) :
    LocallyMemHolderSpace k α f s := fun x hx => by
  obtain ⟨δ, hδ, h1⟩ := h x hx
  exact ⟨δ, hδ, h1.of_succ isOpen_ball.uniqueDiffOn (convex_ball _ _) hα⟩

theorem of_le {j : ℕ} (h : LocallyMemHolderSpace k α f s) (hj : j ≤ k) (hα : α ≤ 1) :
    LocallyMemHolderSpace j α f s := by
  induction k, hj using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (h.of_succ hα)

theorem contDiffOn (h : LocallyMemHolderSpace k α f s) : ContDiffOn ℝ k f s := fun x hx => by
  obtain ⟨δ, hδ, h1⟩ := h x hx
  exact (h1.contDiffOn.contDiffAt (ball_mem_nhds x hδ)).contDiffWithinAt

theorem zero_iff (hs : IsOpen s) (hα : 0 < α) :
    LocallyMemHolderSpace 0 α f s ↔ LocallyHolderOn α f s := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := h x hx
    obtain ⟨M, hM⟩ := ((memHolderSpace_zero_iff hα).1 h1).2
    exact ⟨δ, hδ, M, hM⟩
  · obtain ⟨δ, hδ, -, -, M, hM, hMb⟩ := h.exists_ball hs hx
    exact ⟨δ, hδ, (memHolderSpace_zero_iff hα).2 ⟨⟨M, hMb⟩, M, hM⟩⟩

/-- The induction over `k`. -/
theorem succ_iff (hs : IsOpen s) : LocallyMemHolderSpace (k + 1) α f s ↔
    DifferentiableOn ℝ f s ∧ LocallyMemHolderSpace k α (fderiv ℝ f) s := by
  have key : ∀ (x : E) (δ : ℝ), EqOn (fderiv ℝ f) (fderivWithin ℝ f (ball x δ)) (ball x δ) :=
    fun x δ y hy => (fderivWithin_of_isOpen isOpen_ball hy).symm
  refine ⟨fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun ⟨hd, h⟩ x hx => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := h x hx
    exact (((memHolderSpace_succ_iff isOpen_ball.uniqueDiffOn).1 h1).1.differentiableAt
      (ball_mem_nhds x hδ)).differentiableWithinAt
  · obtain ⟨δ, hδ, h1⟩ := h x hx
    exact ⟨δ, hδ, ((memHolderSpace_succ_iff isOpen_ball.uniqueDiffOn).1 h1).2.2.congr (key x δ)⟩
  · obtain ⟨δ, hδ, -, hδs, h1⟩ := h.exists_ball hs hx one_pos
    -- `f` is bounded near `x`
    have h2 : ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖ + 1 :=
      ((hd.differentiableAt (hs.mem_nhds hx)).continuousAt.norm).eventually
        (gt_mem_nhds (lt_add_one _))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨min δ ε, lt_min hδ hε, (memHolderSpace_succ_iff isOpen_ball.uniqueDiffOn).2
      ⟨hd.mono ((ball_subset_ball (min_le_left _ _)).trans hδs), ⟨‖f x‖ + 1, fun y hy =>
        (h3 y (ball_subset_ball (min_le_right _ _) hy)).le⟩, ?_⟩⟩
    exact (h1.mono_ball (min_le_left _ _)).congr fun y hy => (key x _ hy).symm

/-- A function with values in the linear maps from a finite-dimensional space. -/
theorem of_forall_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : E → V →L[ℝ] F}
    (h : ∀ v, LocallyMemHolderSpace k α (fun x => f x v) s) : LocallyMemHolderSpace k α f s := by
  let b := Module.finBasis ℝ V
  have h1 : f = fun x => ∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ V F
      (LinearMap.toContinuousLinearMap (b.coord i)) (f x (b i)) := by
    funext x
    ext v
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [h1]
  exact sum _ fun i _ => (h (b i)).clm_comp _

/-- A ball about a point of an open set on which the derivatives of a function are bounded. -/
private theorem exists_ball_bound {U : Set E} (hU : IsOpen U) {n : ℕ} (hf : ContDiffOn ℝ n f U)
    {x : E} (hx : x ∈ U) : ∃ r > 0, ball x r ⊆ U ∧
      ∃ A, ∀ j ≤ n, ∀ y ∈ ball x r, ‖iteratedFDerivWithin ℝ j f (ball x r) y‖ ≤ A := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range (n + 1),
      ‖iteratedFDerivWithin ℝ j f U y‖ < ‖iteratedFDerivWithin ℝ j f U x‖ + 1 := by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    have h2 := (hf.continuousOn_iteratedFDerivWithin (m := j)
      (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      hU.uniqueDiffOn).continuousAt (hU.mem_nhds hx)
    exact h2.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hU.mem_nhds hx))
  have hrU : ball x r ⊆ U := fun y hy => (h3 y hy).2
  refine ⟨r, hr, hrU, ∑ j ∈ Finset.range (n + 1), (‖iteratedFDerivWithin ℝ j f U x‖ + 1),
    fun j hj y hy => ?_⟩
  have hj' : j ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hy,
    ← iteratedFDerivWithin_of_isOpen j hU (hrU hy)]
  exact ((h3 y hy).1 j hj').le.trans (Finset.single_le_sum
    (f := fun j => ‖iteratedFDerivWithin ℝ j f U x‖ + 1) (fun i _ => by positivity) hj')

/-- Compositions with a function of class `C^{k+1}` on an open set. -/
theorem comp {U : Set F} (hU : IsOpen U) {g : F → G} (hg : ContDiffOn ℝ (k + 1) g U)
    (hf : LocallyMemHolderSpace k α f s) (hs : IsOpen s) (hα : 0 < α) (hα' : α ≤ 1)
    (hfU : MapsTo f s U) : LocallyMemHolderSpace k α (fun x => g (f x)) s := fun x hx => by
  obtain ⟨r, hr, hrU, A, hA⟩ := exists_ball_bound (n := k + 1) hU (by exact_mod_cast hg) (hfU hx)
  have hcont : ContinuousAt f x :=
    ((zero_iff hs hα).1 (hf.of_le (Nat.zero_le k) hα')).continuousAt hα hx
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually (ball_mem_nhds _ hr))
  obtain ⟨δ, hδ, hδε, -, h2⟩ := hf.exists_ball hs hx hε
  exact ⟨δ, hδ, h2.comp isOpen_ball.uniqueDiffOn (convex_ball _ _) hα' isOpen_ball.uniqueDiffOn
    (convex_ball _ _) (fun y hy => h1 y (ball_subset_ball hδε hy)) (hg.mono hrU) hA⟩

/-- Mathlib's class `C^{k+(α)}` at a point `x` compares the `k`-th derivative at the points near `x`
with its value at `x` only. A function that is locally in `C^{k,α}` on `s` is in this class at every
point of `s`. -/
theorem contDiffPointwiseHolderAt {α : unitInterval}
    (h : LocallyMemHolderSpace k ⟨α, α.2.1⟩ f s) {x : E} (hx : x ∈ s) :
    ContDiffPointwiseHolderAt k α f x := by
  obtain ⟨δ, hδ, h1⟩ := h x hx
  obtain ⟨C, hC⟩ : ∃ C, HolderOnWith C ⟨α, α.2.1⟩ (iteratedFDerivWithin ℝ k f (ball x δ))
    (ball x δ) := ⟨_, h1.holderOnWith⟩
  refine .of_contDiffOn_holderOnWith (C := C) h1.contDiffOn (ball_mem_nhds x hδ)
    (holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_)
  have h2 := holderOnWith_iff_norm_sub_le.1 hC y hy z hz
  rwa [iteratedFDerivWithin_of_isOpen k isOpen_ball hy,
    iteratedFDerivWithin_of_isOpen k isOpen_ball hz] at h2

end LocallyMemHolderSpace

/-- Functions of class `C^{k+1}` on an open set are locally in `C^{k,α}`. -/
theorem ContDiffOn.locallyMemHolderSpace (hf : ContDiffOn ℝ (k + 1) f s) (hs : IsOpen s)
    (hα : α ≤ 1) : LocallyMemHolderSpace k α f s := fun x hx => by
  obtain ⟨r, hr, hrs, A, hA⟩ := LocallyMemHolderSpace.exists_ball_bound (n := k + 1) hs
    (by exact_mod_cast hf) hx
  exact ⟨r, hr, memHolderSpace_of_bounded isOpen_ball.uniqueDiffOn (convex_ball _ _) hα
    (hf.mono hrs) fun j hj => ⟨A, hA j hj⟩⟩

/-- A function that is locally in `C^{k,α}` for every `k` is smooth. -/
theorem contDiffOn_infty_of_locallyMemHolderSpace (h : ∀ k, LocallyMemHolderSpace k α f s) :
    ContDiffOn ℝ ∞ f s := contDiffOn_infty.2 fun k => (h k).contDiffOn

/-- The function `x |x|` on the line has the derivative `2 |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h2 : (fun x : ℝ => x * |x|) =ᶠ[𝓝 x] fun x => -(x ^ 2) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]; ring
    rw [h2.hasDerivAt_iff, abs_of_neg hx]
    simpa using (hasDerivAt_pow 2 x).fun_neg
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [abs_zero, mul_zero, sub_zero, smul_zero]
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · exact Eventually.of_forall fun y hy => by simp [hy]
    · have h3 : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_id.abs (a := (0 : ℝ))
      refine squeeze_zero_norm (fun y => ?_) h3
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · rw [mul_div_cancel_left₀ _ hy, Real.norm_eq_abs, abs_abs]
  · have h2 : (fun x : ℝ => x * |x|) =ᶠ[𝓝 x] fun x => x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]; ring
    rw [h2.hasDerivAt_iff, abs_of_pos hx]
    simpa using hasDerivAt_pow 2 x

/-- The function `x |x|` on the line is not of class `C²`. -/
theorem not_contDiff_mul_abs : ¬ ContDiff ℝ 2 fun x : ℝ => x * |x| := by
  intro h
  have h2 : deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| :=
    funext fun x => (hasDerivAt_mul_abs x).deriv
  have h3 : Differentiable ℝ (deriv fun x : ℝ => x * |x|) :=
    ((contDiff_succ_iff_deriv (n := 1)).1
      (by rwa [one_add_one_eq_two])).2.2.differentiable one_ne_zero
  rw [h2] at h3
  refine not_differentiableAt_abs_zero ?_
  simpa using (h3 0).const_mul (2 : ℝ)⁻¹

/-- The function `x |x|` is locally of class `C^{1,1}`, but it is not of class `C²`. -/
example : LocallyMemHolderSpace 1 1 (fun x : ℝ => x * |x|) univ ∧
    ¬ ContDiff ℝ 2 fun x : ℝ => x * |x| := by
  have h1 := hasDerivAt_mul_abs
  refine ⟨?_, not_contDiff_mul_abs⟩
  refine (LocallyMemHolderSpace.succ_iff isOpen_univ).2
    ⟨fun x _ => (h1 x).differentiableAt.differentiableWithinAt, ?_⟩
  have h2 : LocallyMemHolderSpace 0 1 (fun x : ℝ => |x|) univ :=
    (LocallyMemHolderSpace.zero_iff isOpen_univ one_pos).2 (HolderOnWith.locallyHolderOn (M := 1)
      (holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y) isOpen_univ)
  refine LocallyMemHolderSpace.of_forall_apply fun v =>
    (h2.clm_comp ((2 * v) • ContinuousLinearMap.id ℝ ℝ)).congr isOpen_univ fun x _ => ?_
  rw [(h1 x).hasFDerivAt.fderiv]
  simp
  ring
