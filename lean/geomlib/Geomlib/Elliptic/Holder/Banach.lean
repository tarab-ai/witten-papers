/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Holder.Products
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# The Banach spaces `C^{k,α}(s)`

## Main definitions

* `HolderSpace E F k α s`: the normed space of all functions in `C^{k,α}(s)`. An element is a
  function on `E` which is `0` outside `s`, so that equality of elements is equality on `s`. The
  set `s` has unique derivatives (`UniqueDiffOn ℝ s`, as a `Fact`; there are instances for the
  whole space, for open balls and for closed balls of positive radius).
* `HolderSpace.mk f hf`: the element given by a function `f` in `C^{k,α}(s)`.
* `HolderSpace.fderivL`, `HolderSpace.bilinearL`, `HolderSpace.clmL`, `HolderSpace.inclusionL`,
  `HolderSpace.inclusionSuccL`, `HolderSpace.supL`, `HolderSpace.restrictL`: the derivative,
  multiplication by a fixed function, composition with a continuous linear map, the inclusions, and
  restriction as continuous linear maps.

## Main results

* `HolderSpace.completeSpace`: `HolderSpace E F k α s` is complete, if `F` is complete and every
  point of `s` has a neighbourhood whose intersection with `s` is convex.
* `hasFDerivWithinAt_of_eventually_norm_sub_le`: limits of functions whose derivatives within a set
  converge uniformly.
-/

open Set Filter Metric
open scoped NNReal ENNReal Topology

/-! ### Limits of derivatives within a set -/

/-- If the functions `g m` converge at the points of `s` to `G`, and their derivatives within `s`
converge uniformly on `s` to `G'`, then `G'` is the derivative of `G` within `s` at every point
which has a neighbourhood `V` with `s ∩ V` convex. -/
theorem hasFDerivWithinAt_of_eventually_norm_sub_le {E W ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} [l.NeBot]
    {g : ι → E → W} {g' : ι → E → E →L[ℝ] W} {G : E → W} {G' : E → E →L[ℝ] W} {s V : Set E} {x : E}
    (hg : ∀ m, ∀ y ∈ s, HasFDerivWithinAt (g m) (g' m y) s y)
    (hg' : ∀ ε > 0, ∀ᶠ m in l, ∀ y ∈ s, ‖g' m y - G' y‖ ≤ ε)
    (hG : ∀ y ∈ s, Tendsto (fun m => g m y) l (𝓝 (G y))) (hx : x ∈ s) (hV : V ∈ 𝓝 x)
    (hc : Convex ℝ (s ∩ V)) : HasFDerivWithinAt G (G' x) s x := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc0 => ?_)
  obtain ⟨m, hm⟩ := (hg' (c / 4) (by positivity)).exists
  have h1 := Asymptotics.isLittleO_iff.1 (hg m x hx).isLittleO (by positivity : 0 < c / 4)
  filter_upwards [h1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hV] with y h2 hy hyV
  have hxV : x ∈ s ∩ V := ⟨hx, mem_of_mem_nhds hV⟩
  -- the difference `G - g m`
  have h3 : ‖(G y - g m y) - (G x - g m x)‖ ≤ c / 2 * ‖y - x‖ := by
    have hd : ∀ n, ∀ z ∈ s ∩ V,
        HasFDerivWithinAt (fun z => g n z - g m z) (g' n z - g' m z) (s ∩ V) z := fun n z hz =>
      ((hg n z hz.1).fun_sub (hg m z hz.1)).mono inter_subset_left
    refine le_of_tendsto (((hG y hy).sub_const (g m y)).sub ((hG x hx).sub_const (g m x))).norm ?_
    filter_upwards [hg' (c / 4) (by positivity)] with n hn
    refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (hd n) (fun z hz => ?_) hxV ⟨hy, hyV⟩
    have h4 : g' n z - g' m z = (g' n z - G' z) - (g' m z - G' z) := by abel
    rw [h4]
    exact (norm_sub_le _ _).trans (by linarith [hn z hz.1, hm z hz.1])
  have h5 : ‖(g' m x - G' x) (y - x)‖ ≤ c / 4 * ‖y - x‖ :=
    ((g' m x - G' x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm x hx) (norm_nonneg _))
  have h6 : G y - G x - G' x (y - x) = ((G y - g m y) - (G x - g m x)) +
      (g m y - g m x - g' m x (y - x)) + (g' m x - G' x) (y - x) := by
    simp only [sub_apply]; abel
  rw [h6]
  refine (norm_add₃_le).trans ?_
  linarith

/-! ### The space -/

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

variable (E F) in
/-- The functions in `C^{k,α}(s)` which are `0` outside `s`. -/
def holderSubmodule (k : ℕ) (α : ℝ≥0) {s : Set E} (hs : UniqueDiffOn ℝ s) :
    Submodule ℝ (E → F) where
  carrier := {f | MemHolderSpace k α f s ∧ ∀ x ∉ s, f x = 0}
  zero_mem' := ⟨MemHolderSpace.const 0, fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hs hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul hs c, fun x hx => by simp [hf.2 x hx]⟩

instance : Fact (UniqueDiffOn ℝ (univ : Set E)) := ⟨uniqueDiffOn_univ⟩

instance (x : E) (r : ℝ) : Fact (UniqueDiffOn ℝ (ball x r)) := ⟨isOpen_ball.uniqueDiffOn⟩

instance (x : E) (r : ℝ) [hr : Fact (0 < r)] : Fact (UniqueDiffOn ℝ (closedBall x r)) :=
  ⟨uniqueDiffOn_convex (convex_closedBall x r) (by
    rw [interior_closedBall _ hr.out.ne']; exact nonempty_ball.2 hr.out)⟩

variable (E F) in
/-- **The space `C^{k,α}(s)`** with values in `F`: the functions in `C^{k,α}(s)`, extended by `0`.
The norm is the sum of the suprema of the derivatives of order at most `k` and of the Hölder
seminorm of the derivative of order `k`. -/
def HolderSpace (k : ℕ) (α : ℝ≥0) (s : Set E) [hs : Fact (UniqueDiffOn ℝ s)] : Type _ :=
  holderSubmodule E F k α hs.out

namespace HolderSpace

variable {k : ℕ} {α β : ℝ≥0} {s : Set E} [hs : Fact (UniqueDiffOn ℝ s)]

instance : AddCommGroup (HolderSpace E F k α s) :=
  inferInstanceAs (AddCommGroup (holderSubmodule E F k α hs.out))

instance : Module ℝ (HolderSpace E F k α s) :=
  inferInstanceAs (Module ℝ (holderSubmodule E F k α hs.out))

instance : FunLike (HolderSpace E F k α s) E F where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

theorem memHolderSpace (f : HolderSpace E F k α s) : MemHolderSpace k α f s := f.2.1

theorem apply_of_notMem (f : HolderSpace E F k α s) {x : E} (hx : x ∉ s) : f x = 0 := f.2.2 x hx

@[simp] theorem coe_zero : ⇑(0 : HolderSpace E F k α s) = 0 := rfl

@[simp] theorem coe_add (f g : HolderSpace E F k α s) : ⇑(f + g) = f + g := rfl

@[simp] theorem coe_neg (f : HolderSpace E F k α s) : ⇑(-f) = -f := rfl

@[simp] theorem coe_sub (f g : HolderSpace E F k α s) : ⇑(f - g) = f - g := rfl

@[simp] theorem coe_smul (c : ℝ) (f : HolderSpace E F k α s) : ⇑(c • f) = c • ⇑f := rfl

/-- Elements are equal if they are equal on `s`. -/
theorem ext_on {f g : HolderSpace E F k α s} (h : EqOn f g s) : f = g :=
  DFunLike.ext _ _ fun x => by
    by_cases hx : x ∈ s
    · exact h hx
    · rw [f.apply_of_notMem hx, g.apply_of_notMem hx]

noncomputable instance : Norm (HolderSpace E F k α s) := ⟨fun f => (eNorm k α f s).toReal⟩

theorem norm_def (f : HolderSpace E F k α s) : ‖f‖ = (eNorm k α f s).toReal := rfl

private theorem norm_core : NormedSpace.Core ℝ (HolderSpace E F k α s) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    rw [norm_def, coe_smul, eNorm_const_smul hs.out f.memHolderSpace.contDiffOn, ENNReal.toReal_mul,
      toReal_eNorm, norm_def]
  norm_triangle f g := by
    have h := eNorm_add_le (α := α) hs.out f.memHolderSpace.contDiffOn g.memHolderSpace.contDiffOn
    rw [norm_def, norm_def, norm_def, coe_add,
      ← ENNReal.toReal_add f.memHolderSpace.ne_top g.memHolderSpace.ne_top]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨f.memHolderSpace.ne_top, g.memHolderSpace.ne_top⟩) h
  norm_eq_zero_iff f := by
    refine ⟨fun h => ext_on fun _ hx => ?_, fun h => ?_⟩
    · have h1 := norm_apply_le f.memHolderSpace.ne_top hx
      rw [← norm_def, h] at h1
      exact norm_le_zero_iff.1 h1
    · rw [h, norm_def, coe_zero, eNorm_zero, ENNReal.toReal_zero]

noncomputable instance : NormedAddCommGroup (HolderSpace E F k α s) := .ofCore norm_core

noncomputable instance : NormedSpace ℝ (HolderSpace E F k α s) := .ofCore norm_core

theorem ofReal_norm_eq (f : HolderSpace E F k α s) : ENNReal.ofReal ‖f‖ = eNorm k α f s :=
  ENNReal.ofReal_toReal f.memHolderSpace.ne_top

/-- A bound of the norm. -/
theorem norm_le_iff {f : HolderSpace E F k α s} {A : ℝ} (hA : 0 ≤ A) :
    ‖f‖ ≤ A ↔ eNorm k α f s ≤ ENNReal.ofReal A := by
  rw [← ofReal_norm_eq, ENNReal.ofReal_le_ofReal_iff hA]

/-- The values are bounded by the norm. -/
theorem norm_coe_le (f : HolderSpace E F k α s) (x : E) : ‖f x‖ ≤ ‖f‖ := by
  by_cases hx : x ∈ s
  · exact norm_apply_le f.memHolderSpace.ne_top hx
  · rw [f.apply_of_notMem hx, norm_zero]; exact norm_nonneg f

/-- The element given by a function in `C^{k,α}(s)`. -/
noncomputable def mk (f : E → F) (hf : MemHolderSpace k α f s) : HolderSpace E F k α s :=
  ⟨s.indicator f, hf.congr fun _ hx => indicator_of_mem hx f, fun _ hx => indicator_of_notMem hx f⟩

theorem mk_apply {f : E → F} (hf : MemHolderSpace k α f s) {x : E} (hx : x ∈ s) :
    mk f hf x = f x := indicator_of_mem hx f

@[simp] theorem coe_mk_univ {f : E → F} (hf : MemHolderSpace k α f univ) : ⇑(mk f hf) = f :=
  indicator_univ f

theorem norm_mk {f : E → F} (hf : MemHolderSpace k α f s) : ‖mk f hf‖ = (eNorm k α f s).toReal := by
  rw [norm_def, eNorm_congr fun x hx => mk_apply hf hx]

/-! ### Completeness -/

omit hs in
theorem iteratedFDerivWithin_sub {f g : E → F} (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ k f s)
    (hg : ContDiffOn ℝ k g s) {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ s) :
    iteratedFDerivWithin ℝ j (f - g) s x =
      iteratedFDerivWithin ℝ j f s x - iteratedFDerivWithin ℝ j g s x :=
  iteratedFDerivWithin_sub_apply ((hf x hx).of_le (by exact_mod_cast hj))
    ((hg x hx).of_le (by exact_mod_cast hj)) hs hx

/-- **Completeness of `C^{k,α}(s)`.** -/
theorem completeSpace [CompleteSpace F] (hc : ∀ x ∈ s, ∃ V ∈ 𝓝 x, Convex ℝ (s ∩ V)) :
    CompleteSpace (HolderSpace E F k α s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  -- the derivatives of the differences
  have hD : ∀ m n, ∀ j ≤ k, ∀ x ∈ s,
      iteratedFDerivWithin ℝ j (f m - f n : HolderSpace E F k α s) s x =
        iteratedFDerivWithin ℝ j (f m) s x - iteratedFDerivWithin ℝ j (f n) s x :=
    fun m n j hj x hx => iteratedFDerivWithin_sub hs.out (f m).memHolderSpace.contDiffOn
      (f n).memHolderSpace.contDiffOn hj hx
  have hD' : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖f m - f n‖ ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf ε hε
    exact ⟨N, fun m hm n hn => by rw [← dist_eq_norm]; exact (hN m hm n hn).le⟩
  have hsup : ∀ m n, ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j (f m) s x -
      iteratedFDerivWithin ℝ j (f n) s x‖ ≤ ‖f m - f n‖ := fun m n j hj x hx => by
    rw [← hD m n j hj x hx]
    exact norm_iteratedFDerivWithin_le (f m - f n).memHolderSpace.ne_top hj hx
  -- the limits
  have hlim : ∀ j ≤ k, ∀ x ∈ s, ∃ p, Tendsto (fun m => iteratedFDerivWithin ℝ j (f m) s x) atTop
      (𝓝 p) := fun j hj x hx => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hD' (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact ((hsup m n j hj x hx).trans (hN m hm n hn)).trans_lt (by linarith)
  choose! p hp using hlim
  have hunif : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ j ≤ k, ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ j (f m) s x - p j x‖ ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hD' ε hε
    refine ⟨N, fun m hm j hj x hx => le_of_tendsto (tendsto_const_nhds.sub (hp j hj x hx)).norm ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hsup m n j hj x hx).trans (hN m hm n hn)
  -- the limit function and its Taylor series
  let g : E → F := fun x => (p 0 x).curry0
  have hT : HasFTaylorSeriesUpToOn k g (fun x j => p j x) s := by
    refine ⟨fun x _ => rfl, fun j hj x hx => ?_, fun j hj => ?_⟩
    · have hj' : j < k := by exact_mod_cast hj
      obtain ⟨V, hV, hcV⟩ := hc x hx
      refine hasFDerivWithinAt_of_eventually_norm_sub_le (l := atTop)
        (g := fun m => iteratedFDerivWithin ℝ j (f m) s)
        (g' := fun m y => (iteratedFDerivWithin ℝ (j + 1) (f m) s y).curryLeft)
        (G' := fun y => (p (j + 1) y).curryLeft) (fun m y hy => ?_) (fun ε hε => ?_)
        (fun y hy => hp j hj'.le y hy) hx hV hcV
      · exact ((f m).memHolderSpace.contDiffOn.ftaylorSeriesWithin hs.out).fderivWithin j hj y hy
      · obtain ⟨N, hN⟩ := hunif ε hε
        filter_upwards [eventually_ge_atTop N] with m hm y hy
        have h1 := hN m hm (j + 1) hj' y hy
        rw [← (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).norm_map,
          map_sub] at h1
        exact h1
    · have hj' : j ≤ k := by exact_mod_cast hj
      refine continuousOn_of_uniform_approx_of_continuousOn fun U hU => ?_
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
      obtain ⟨N, hN⟩ := hunif (ε / 2) (by positivity)
      refine ⟨iteratedFDerivWithin ℝ j (f N) s,
        (f N).memHolderSpace.contDiffOn.continuousOn_iteratedFDerivWithin hj hs.out,
        fun y hy => hεU ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact (hN N le_rfl j hj' y hy).trans_lt (by linarith)
  have hgp : ∀ j ≤ k, ∀ x ∈ s, iteratedFDerivWithin ℝ j g s x = p j x := fun j hj x hx =>
    (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj) hs.out hx).symm
  -- the norms of the differences
  have hdiff : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, eNorm k α (⇑(f m) - g) s ≤ (k + 2) * ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hunif ε hε
    obtain ⟨N₂, hN₂⟩ := hD' ε hε
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have h1 : ∀ j ≤ k, ∀ x ∈ s, iteratedFDerivWithin ℝ j (⇑(f m) - g) s x =
        iteratedFDerivWithin ℝ j (f m) s x - p j x := fun j hj x hx => by
      rw [iteratedFDerivWithin_sub hs.out (f m).memHolderSpace.contDiffOn hT.contDiffOn hj hx,
        hgp j hj x hx]
    have h2 := eNorm_le (f := ⇑(f m) - g) (k := k) (α := α) (s := s) (A := fun _ => ε) (M := ε)
      (fun j hj x hx => by
        rw [h1 j hj x hx]; exact hN₁ m ((le_max_left _ _).trans hm) j hj x hx)
      (holderOnWith_iff_norm_sub_le.2 fun x hx y hy => by
        rw [h1 k le_rfl x hx, h1 k le_rfl y hy]
        refine le_of_tendsto (((tendsto_const_nhds.sub (hp k le_rfl x hx)).sub
          (tendsto_const_nhds.sub (hp k le_rfl y hy)))).norm ?_
        filter_upwards [eventually_ge_atTop N₂] with n hn
        have h3 := holderOnWith_iff_norm_sub_le.1
          (f m - f n).memHolderSpace.holderOnWith x hx y hy
        rw [hD m n k le_rfl x hx, hD m n k le_rfl y hy] at h3
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
        exact hN₂ m ((le_max_right _ _).trans hm) n hn)
    refine h2.trans (le_of_eq ?_)
    simp
    ring
  have hg : MemHolderSpace k α g s := by
    obtain ⟨N, hN⟩ := hdiff 1 one_pos
    have h1 : MemHolderSpace k α (⇑(f N) - g) s :=
      ⟨(f N).memHolderSpace.contDiffOn.sub hT.contDiffOn, (hN N le_rfl).trans_lt (by finiteness)⟩
    have h2 := (f N).memHolderSpace.sub hs.out h1
    rwa [sub_sub_cancel] at h2
  refine ⟨mk g hg, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hdiff (ε / (2 * (k + 2))).toNNReal (Real.toNNReal_pos.2 (by positivity))
  refine ⟨N, fun m hm => ?_⟩
  have h1 : eNorm k α ⇑(f m - mk g hg) s = eNorm k α (⇑(f m) - g) s :=
    eNorm_congr fun x hx => by simp [mk_apply hg hx]
  have h2 : ((k : ℝ≥0∞) + 2) * (ε / (2 * (k + 2))).toNNReal = ENNReal.ofReal (ε / 2) := by
    have h3 : ((k : ℝ≥0∞) + 2) = ENNReal.ofReal (k + 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rw [h3, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((norm_le_iff (by positivity : 0 ≤ ε / 2)).2 ?_) (half_lt_self hε)
  rw [h1, ← h2]
  exact hN m hm

/-- `C^{k,α}(s)` is complete for a convex set `s`. -/
theorem completeSpace_of_convex [CompleteSpace F] (hc : Convex ℝ s) :
    CompleteSpace (HolderSpace E F k α s) :=
  completeSpace fun _ _ => ⟨univ, univ_mem, by rwa [inter_univ]⟩

/-- `C^{k,α}(s)` is complete for an open set `s`. -/
theorem completeSpace_of_isOpen [CompleteSpace F] (ho : IsOpen s) :
    CompleteSpace (HolderSpace E F k α s) :=
  completeSpace fun x hx => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ho x hx
    exact ⟨ball x r, ball_mem_nhds x hr, by rw [inter_eq_right.2 h]; exact convex_ball x r⟩

instance [CompleteSpace F] : CompleteSpace (HolderSpace E F k α univ) :=
  completeSpace_of_convex convex_univ

instance [CompleteSpace F] (x : E) (r : ℝ) : CompleteSpace (HolderSpace E F k α (ball x r)) :=
  completeSpace_of_convex (convex_ball x r)

instance [CompleteSpace F] (x : E) (r : ℝ) [Fact (0 < r)] :
    CompleteSpace (HolderSpace E F k α (closedBall x r)) :=
  completeSpace_of_convex (convex_closedBall x r)

/-! ### Continuous linear maps between the spaces -/

/-- A continuous linear map to `C^{k,α}(s)` from a map to functions which is linear on `s`, with a
bound of the norm. -/
private noncomputable def ofBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → E → G) (hT : ∀ f, MemHolderSpace k α (T f) s)
    (hadd : ∀ f g, ∀ x ∈ s, T (f + g) x = T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f), ∀ x ∈ s, T (c • f) x = c • T f x) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ f, eNorm k α (T f) s ≤ ENNReal.ofReal C * ENNReal.ofReal ‖f‖) :
    X →L[ℝ] HolderSpace E G k α s :=
  LinearMap.mkContinuous
    { toFun := fun f => mk (T f) (hT f)
      map_add' := fun f g => ext_on fun x hx => by
        simp only [coe_add, Pi.add_apply, mk_apply _ hx, hadd f g x hx]
      map_smul' := fun c f => ext_on fun x hx => by
        simp only [coe_smul, Pi.smul_apply, mk_apply _ hx, hsmul c f x hx, RingHom.id_apply] }
    C fun f => by
      change ‖mk (T f) (hT f)‖ ≤ _
      rw [norm_mk, ← ENNReal.toReal_ofReal (mul_nonneg hC0 (norm_nonneg f))]
      refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_mul hC0]
      exact hC f

private theorem ofBound_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → E → G} (hT : ∀ f, MemHolderSpace k α (T f) s)
    (hadd : ∀ f g, ∀ x ∈ s, T (f + g) x = T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f), ∀ x ∈ s, T (c • f) x = c • T f x) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ f, eNorm k α (T f) s ≤ ENNReal.ofReal C * ENNReal.ofReal ‖f‖) (f : X) {x : E}
    (hx : x ∈ s) : ofBound T hT hadd hsmul C hC0 hC f x = T f x := mk_apply (hT f) hx

private theorem norm_ofBound_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → E → G} (hT : ∀ f, MemHolderSpace k α (T f) s)
    (hadd : ∀ f g, ∀ x ∈ s, T (f + g) x = T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f), ∀ x ∈ s, T (c • f) x = c • T f x) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ f, eNorm k α (T f) s ≤ ENNReal.ofReal C * ENNReal.ofReal ‖f‖) :
    ‖ofBound T hT hadd hsmul C hC0 hC‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC0 _

theorem differentiableOn (f : HolderSpace E F (k + 1) α s) : DifferentiableOn ℝ f s :=
  ((memHolderSpace_succ_iff hs.out).1 f.memHolderSpace).1

variable (E F k α s) in
/-- **The derivative** `C^{k+1,α}(s) → C^{k,α}(s)` as a continuous linear map. -/
noncomputable def fderivL : HolderSpace E F (k + 1) α s →L[ℝ] HolderSpace E (E →L[ℝ] F) k α s :=
  ofBound (fun f => fderivWithin ℝ f s)
    (fun f => ((memHolderSpace_succ_iff hs.out).1 f.memHolderSpace).2.2)
    (fun f g x hx => by
      rw [coe_add, fderivWithin_add (hs.out x hx) (f.differentiableOn x hx)
        (g.differentiableOn x hx)])
    (fun c f x hx => by
      rw [coe_smul, fderivWithin_const_smul (hs.out x hx) (f.differentiableOn x hx)])
    1 zero_le_one fun f => by
      rw [ENNReal.ofReal_one, one_mul, ofReal_norm_eq, eNorm_succ hs.out]
      exact le_add_self

theorem fderivL_apply (f : HolderSpace E F (k + 1) α s) {x : E} (hx : x ∈ s) :
    fderivL E F k α s f x = fderivWithin ℝ f s x := ofBound_apply _ _ _ _ _ _ f hx

theorem norm_fderivL_le : ‖fderivL E F k α s‖ ≤ 1 :=
  norm_ofBound_le _ _ _ _ _ _

variable (E k α s) in
/-- Composition with a continuous linear map `A : F →L[ℝ] G`. -/
noncomputable def clmL (A : F →L[ℝ] G) : HolderSpace E F k α s →L[ℝ] HolderSpace E G k α s :=
  ofBound (fun f x => A (f x)) (fun f => f.memHolderSpace.clm_comp A hs.out)
    (fun f g x _ => by simp) (fun c f x _ => by simp) ‖A‖ (norm_nonneg A) fun f => by
      rw [ofReal_norm_eq, ofReal_norm]
      exact eNorm_clm_comp_le A hs.out f.memHolderSpace

theorem clmL_apply (A : F →L[ℝ] G) (f : HolderSpace E F k α s) {x : E} (hx : x ∈ s) :
    clmL E k α s A f x = A (f x) := ofBound_apply _ _ _ _ _ _ f hx

/-- Multiplication by a fixed function `f` in `C^{k,α}(s)`, by means of a bilinear map `B`; `s` is
convex and `α ≤ 1`. -/
noncomputable def bilinearL (hc : Convex ℝ s) (hα : α ≤ 1) (B : F →L[ℝ] G →L[ℝ] H)
    (f : HolderSpace E F k α s) : HolderSpace E G k α s →L[ℝ] HolderSpace E H k α s :=
  ofBound (fun g x => B (f x) (g x))
    (fun g => f.memHolderSpace.bilinear hs.out hc hα B g.memHolderSpace) (fun g g' x _ => by simp)
    (fun c g x _ => by simp) (7 ^ k * (‖B‖ * ‖f‖)) (by positivity) fun g => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg B), ofReal_norm_eq,
        ofReal_norm_eq, ofReal_norm, ENNReal.ofReal_pow (by norm_num), mul_assoc]
      simpa using eNorm_bilinear_le hs.out hc hα B f.memHolderSpace g.memHolderSpace

theorem bilinearL_apply (hc : Convex ℝ s) (hα : α ≤ 1) (B : F →L[ℝ] G →L[ℝ] H)
    (f : HolderSpace E F k α s) (g : HolderSpace E G k α s) {x : E} (hx : x ∈ s) :
    bilinearL hc hα B f g x = B (f x) (g x) := ofBound_apply _ _ _ _ _ _ g hx

theorem norm_bilinearL_le (hc : Convex ℝ s) (hα : α ≤ 1) (B : F →L[ℝ] G →L[ℝ] H)
    (f : HolderSpace E F k α s) : ‖bilinearL hc hα B f‖ ≤ 7 ^ k * (‖B‖ * ‖f‖) :=
  norm_ofBound_le _ _ _ _ _ _

variable (E F k s) in
/-- The inclusion `C^{k,β}(s) → C^{k,α}(s)` for `α ≤ β`. -/
noncomputable def inclusionL (hαβ : α ≤ β) : HolderSpace E F k β s →L[ℝ] HolderSpace E F k α s :=
  ofBound (fun f => f) (fun f => f.memHolderSpace.of_exponent_le hαβ) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) 3 (by norm_num) fun f => by
      rw [ofReal_norm_eq]
      simpa using eNorm_le_of_exponent_le (f := f) (s := s) (k := k) hαβ

@[simp] theorem inclusionL_apply (hαβ : α ≤ β) (f : HolderSpace E F k β s) (x : E) :
    inclusionL E F k s hαβ f x = f x := by
  by_cases hx : x ∈ s
  · exact ofBound_apply _ _ _ _ _ _ f hx
  · rw [apply_of_notMem _ hx, f.apply_of_notMem hx]

variable (F k β) in
/-- The inclusion `C^{k+1,β}(s) → C^{k,α}(s)` for convex `s` and `α ≤ 1`. -/
noncomputable def inclusionSuccL (hc : Convex ℝ s) (hα : α ≤ 1) :
    HolderSpace E F (k + 1) β s →L[ℝ] HolderSpace E F k α s :=
  ofBound (fun f => f) (fun f => f.memHolderSpace.of_succ hs.out hc hα) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) 3 (by norm_num) fun f => by
      rw [ofReal_norm_eq]
      simpa using eNorm_le_of_succ hs.out hc hα (by exact_mod_cast f.memHolderSpace.contDiffOn) β

@[simp] theorem inclusionSuccL_apply (hc : Convex ℝ s) (hα : α ≤ 1)
    (f : HolderSpace E F (k + 1) β s) (x : E) : inclusionSuccL F k β hc hα f x = f x := by
  by_cases hx : x ∈ s
  · exact ofBound_apply _ _ _ _ _ _ f hx
  · rw [apply_of_notMem _ hx, f.apply_of_notMem hx]

variable (F k α) in
/-- The restriction `C^{k,α}(t) → C^{k,α}(s)` for `s ⊆ t`. -/
noncomputable def restrictL {t : Set E} [ht : Fact (UniqueDiffOn ℝ t)] (hst : s ⊆ t) :
    HolderSpace E F k α t →L[ℝ] HolderSpace E F k α s :=
  ofBound (fun f => f) (fun f => f.memHolderSpace.mono hst hs.out ht.out) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) 1 zero_le_one fun f => by
      rw [ENNReal.ofReal_one, one_mul, ofReal_norm_eq]
      exact eNorm_mono hst hs.out ht.out f.memHolderSpace.contDiffOn

theorem restrictL_apply {t : Set E} [Fact (UniqueDiffOn ℝ t)] (hst : s ⊆ t)
    (f : HolderSpace E F k α t) {x : E} (hx : x ∈ s) : restrictL F k α hst f x = f x :=
  ofBound_apply _ _ _ _ _ _ f hx

theorem memHolderSpace_zero_zero (f : HolderSpace E F k α s) {A : ℝ≥0} (hA : ∀ x ∈ s, ‖f x‖ ≤ A) :
    MemHolderSpace 0 0 f s ∧ eNorm 0 0 f s ≤ 3 * A := by
  have h1 : eNorm 0 0 f s ≤ 3 * A := by
    rw [eNorm_zero_eq]
    have h2 : HolderOnWith (2 * A) 0 f s := holderOnWith_iff_norm_sub_le.2 fun x hx y hy => by
      simp only [NNReal.coe_zero, Real.rpow_zero, mul_one]
      push_cast
      exact (norm_sub_le _ _).trans (by linarith [hA x hx, hA y hy])
    calc _ ≤ (A : ℝ≥0∞) + (2 * A : ℝ≥0) :=
          add_le_add (iSup₂_le fun x hx => by exact_mod_cast hA x hx)
            (HolderWith.restrict_iff.2 h2).eHolderNorm_le
      _ = 3 * A := by push_cast; ring
  exact ⟨⟨f.memHolderSpace.contDiffOn.of_le (by simp), h1.trans_lt (by finiteness)⟩, h1⟩

variable (E F k α s) in
/-- The inclusion of `C^{k,α}(s)` in the space `C^{0,0}(s)`, whose norm is between `sup |f|` and
`3 sup |f|`. -/
noncomputable def supL : HolderSpace E F k α s →L[ℝ] HolderSpace E F 0 0 s :=
  ofBound (fun f => f) (fun f => (f.memHolderSpace_zero_zero (A := ‖f‖₊) fun x _ =>
    f.norm_coe_le x).1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) 3 (by norm_num) fun f => by
      refine (f.memHolderSpace_zero_zero (A := ‖f‖₊) fun x _ => f.norm_coe_le x).2.trans ?_
      rw [ofReal_norm]
      simp [eNorm_eq_nnNorm]

@[simp] theorem supL_apply (f : HolderSpace E F k α s) (x : E) : supL E F k α s f x = f x := by
  by_cases hx : x ∈ s
  · exact ofBound_apply _ _ _ _ _ _ f hx
  · rw [apply_of_notMem _ hx, f.apply_of_notMem hx]

theorem norm_supL_apply_le (f : HolderSpace E F k α s) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ s, ‖f x‖ ≤ A) : ‖supL E F k α s f‖ ≤ 3 * A := by
  have h1 := (f.memHolderSpace_zero_zero (A := ⟨A, hA0⟩) hA).2
  have h2 : eNorm 0 0 (supL E F k α s f) s = eNorm 0 0 f s := eNorm_congr fun x _ => supL_apply f x
  rw [norm_le_iff (by positivity), h2]
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_eq_coe_nnreal hA0, ENNReal.ofReal_ofNat]
  rfl

/-! ### Examples -/

theorem memHolderSpace_cos : MemHolderSpace 1 1 Real.cos univ :=
  memHolderSpace_of_bounded uniqueDiffOn_univ convex_univ le_rfl Real.contDiff_cos.contDiffOn
    fun j _ => ⟨1, fun x _ => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact Real.abs_iteratedDeriv_cos_le_one j x⟩

/-- The derivative of the element `cos` of `C^{1,1}(ℝ)` has the value `-1` at `π / 2`. As the
derivative has a norm at most `1` as an operator, the norm of `cos` is at least `1`. -/
example : fderivL ℝ ℝ 0 1 univ (mk Real.cos memHolderSpace_cos) (Real.pi / 2) 1 = -1 ∧
    1 ≤ ‖mk Real.cos memHolderSpace_cos‖ := by
  have h1 : fderivL ℝ ℝ 0 1 univ (mk Real.cos memHolderSpace_cos) (Real.pi / 2) 1 = -1 := by
    rw [fderivL_apply _ (mem_univ _), coe_mk_univ, fderivWithin_univ,
      (Real.hasDerivAt_cos _).hasFDerivAt.fderiv]
    simp
  refine ⟨h1, ?_⟩
  have h2 := norm_coe_le (fderivL ℝ ℝ 0 1 univ (mk Real.cos memHolderSpace_cos)) (Real.pi / 2)
  have h3 := (fderivL ℝ ℝ 0 1 univ).le_of_opNorm_le norm_fderivL_le (mk Real.cos memHolderSpace_cos)
  have h4 := (fderivL ℝ ℝ 0 1 univ (mk Real.cos memHolderSpace_cos) (Real.pi / 2)).le_opNorm 1
  rw [h1] at h4
  norm_num at h4
  linarith

/-- Completeness: a series in `C^{2,α}(E)` with `‖f m‖ ≤ 2 ^ (-m)` has a sum `g` in `C^{2,α}(E)`, of
norm at most `2`, and the values converge to the values of `g`. So the pointwise sum is `C²`. -/
example (f : ℕ → HolderSpace E ℝ 2 α univ) (hf : ∀ m, ‖f m‖ ≤ (1 / 2) ^ m) :
    ∃ g : HolderSpace E ℝ 2 α univ, ‖g‖ ≤ 2 ∧ (∀ x, HasSum (fun m => f m x) (g x)) ∧
      ContDiffOn ℝ 2 (fun x => ∑' m, f m x) univ := by
  have h1 : Summable f := .of_norm_bounded summable_geometric_two hf
  have h2 : ∀ x, HasSum (fun m => f m x) ((∑' m, f m) x) := fun x => by
    let ev : HolderSpace E ℝ 2 α univ →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
      fun f => by rw [one_mul]; exact norm_coe_le f x
    exact h1.hasSum.mapL ev
  refine ⟨∑' m, f m, ?_, h2, ?_⟩
  · refine (tsum_of_norm_bounded hasSum_geometric_two hf)
  · exact (∑' m, f m).memHolderSpace.contDiffOn.congr fun x _ => (h2 x).tsum_eq

end HolderSpace
