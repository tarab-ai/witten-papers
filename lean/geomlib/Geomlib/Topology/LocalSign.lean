/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Functions that are given locally up to a sign

A family of functions `s i` on open sets `V i` that cover a space `X`, such that near each common
point `s j = ± s i`. On a simply connected space the signs can be chosen: there is one function `c`
on `X` with `c = ± s i` near each point of `V i`. The choices of the sign form a covering of `X`
with two sheets, and a section is a lift of the identity.

## Main statements

* `IsLocalSignFamily V s`: the hypotheses.
* `IsLocalSignFamily.exists_global`: the function `c` on a simply connected space.
* `IsLocalSignFamily.exists_global_of_cover`: the same on a union of two simply connected open sets
  with a connected intersection.
* `eq_or_eq_neg_of_locally`: on a connected space the function is unique up to one sign.
-/

open Set Filter
open scoped Topology

variable {X ι : Type*} [TopologicalSpace X]

/-- The functions `s i` on the open sets `V i`, which cover `X`, agree near each common point up to
a sign, and no `s i` vanishes near a point of `V i`. -/
structure IsLocalSignFamily (V : ι → Set X) (s : ι → X → ℝ) : Prop where
  isOpen : ∀ i, IsOpen (V i)
  exists_mem : ∀ x, ∃ i, x ∈ V i
  exists_sign : ∀ i j, ∀ x ∈ V i ∩ V j, ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, s j y = ((σ : ℤ) : ℝ) * s i y
  frequently_ne : ∀ i, ∀ x ∈ V i, ∃ᶠ y in 𝓝 x, s i y ≠ 0

private theorem sign_mul_self (σ : ℤˣ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num

private theorem sign_eq_or_eq_neg (σ τ : ℤˣ) : τ = σ ∨ τ = -σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
    simp

private theorem sign_ne_neg (σ : ℤˣ) : σ ≠ -σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> decide

/-- The sign is unique. -/
theorem eq_of_eventually_eq_sign_mul {x : X} {f g : X → ℝ} (hf : ∃ᶠ y in 𝓝 x, f y ≠ 0) {σ τ : ℤˣ}
    (h1 : ∀ᶠ y in 𝓝 x, g y = ((σ : ℤ) : ℝ) * f y) (h2 : ∀ᶠ y in 𝓝 x, g y = ((τ : ℤ) : ℝ) * f y) :
    σ = τ := by
  obtain ⟨y, hy, h3, h4⟩ := (hf.and_eventually (h1.and h2)).exists
  have h5 : ((σ : ℤ) : ℝ) = ((τ : ℤ) : ℝ) := mul_right_cancel₀ hy (h3.symm.trans h4)
  exact Units.ext (by exact_mod_cast h5)

namespace IsLocalSignFamily

variable {V : ι → Set X} {s : ι → X → ℝ}

open scoped Classical in
/-- The sign with `s j = ± s i` near `x`. -/
private noncomputable def sgn (h : IsLocalSignFamily V s) (i j : ι) (x : X) : ℤˣ :=
  if hx : x ∈ V i ∩ V j then (h.exists_sign i j x hx).choose else 1

private theorem sgn_spec (h : IsLocalSignFamily V s) {i j : ι} {x : X} (hx : x ∈ V i ∩ V j) :
    ∀ᶠ y in 𝓝 x, s j y = ((h.sgn i j x : ℤ) : ℝ) * s i y := by
  rw [sgn, dite_eq_left hx]
  exact (h.exists_sign i j x hx).choose_spec

private theorem sgn_eventually_eq (h : IsLocalSignFamily V s) {i j : ι} {x : X}
    (hx : x ∈ V i ∩ V j) : ∀ᶠ y in 𝓝 x, h.sgn i j y = h.sgn i j x := by
  filter_upwards [(h.sgn_spec hx).eventually_nhds,
    ((h.isOpen i).inter (h.isOpen j)).mem_nhds hx] with y hy hyV
  exact eq_of_eventually_eq_sign_mul (h.frequently_ne i y hyV.1) (h.sgn_spec hyV) hy

/-- The covering with two sheets whose points are the choices of the sign. -/
private noncomputable def core (h : IsLocalSignFamily V s) : FiberBundleCore ι X ℤˣ where
  baseSet := V
  isOpen_baseSet := h.isOpen
  indexAt x := (h.exists_mem x).choose
  mem_baseSet_at x := (h.exists_mem x).choose_spec
  coordChange i j x v := h.sgn i j x * v
  coordChange_self i x hx v := by
    have h1 : h.sgn i i x = 1 :=
      eq_of_eventually_eq_sign_mul (h.frequently_ne i x hx) (h.sgn_spec ⟨hx, hx⟩)
        (.of_forall fun y => by simp)
    rw [h1, one_mul]
  continuousOn_coordChange i j := by
    rintro ⟨x, v⟩ ⟨hx, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (h.sgn i j) x :=
      continuousAt_const.congr ((h.sgn_eventually_eq hx).mono fun y hy => hy.symm)
    exact (h1.comp (f := Prod.fst) (x := (x, v)) continuousAt_fst).mul continuousAt_snd
  coordChange_comp i j k x hx v := by
    have h1 : h.sgn j k x * h.sgn i j x = h.sgn i k x := by
      refine eq_of_eventually_eq_sign_mul (h.frequently_ne i x hx.1.1) ?_
        (h.sgn_spec ⟨hx.1.1, hx.2⟩)
      filter_upwards [h.sgn_spec ⟨hx.1.2, hx.2⟩, h.sgn_spec hx.1] with y h2 h3
      rw [h2, h3]
      push_cast
      ring
    rw [← h1, mul_assoc]

/-- **On a simply connected space the signs can be chosen**: there is a function `c` on `X` which is
`± s i` near every point of `V i`. -/
theorem exists_global [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : IsLocalSignFamily V s) :
    ∃ c : X → ℝ, ∀ i, ∀ x ∈ V i, ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, c y = ((σ : ℤ) : ℝ) * s i y := by
  let Z := h.core
  have hcov : IsCoveringMap (Bundle.TotalSpace.proj : Bundle.TotalSpace ℤˣ Z.Fiber → X) :=
    FiberBundle.isCoveringMap
  have x₀ : X := Classical.arbitrary X
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    (⟨x₀, (1 : ℤˣ)⟩ : Bundle.TotalSpace ℤˣ Z.Fiber) rfl
  have hF' : ∀ x, (F x).proj = x := fun x => congrFun hF x
  let u : X → ℤˣ := fun x => (F x).snd
  refine ⟨fun x => ((u x : ℤ) : ℝ) * s (Z.indexAt x) x, fun i x hx => ?_⟩
  -- the section in the chart `i`
  let w : X → ℤˣ := fun y => ((Z.localTriv i) (F y)).2
  have hw : ∀ y, w y = h.sgn (Z.indexAt y) i y * u y := fun y => by
    have h1 : w y = h.sgn (Z.indexAt (F y).proj) i (F y).proj * u y := rfl
    rw [h1, hF']
  have hwc : ContinuousAt w x := by
    have h1 : F x ∈ (Z.localTriv i).source := by
      rw [Z.mem_localTriv_source, ← Z.baseSet_at, hF']
      exact hx
    exact (continuous_snd.continuousAt).comp
      (((Z.localTriv i).continuousAt h1).comp F.continuous.continuousAt)
  have hwe : ∀ᶠ y in 𝓝 x, w y = w x :=
    hwc.eventually (IsOpen.mem_nhds (isOpen_discrete {w x}) rfl)
  refine ⟨w x, ?_⟩
  filter_upwards [hwe, (h.isOpen i).mem_nhds hx] with y hy hyV
  have h1 := (h.sgn_spec ⟨Z.mem_baseSet_at y, hyV⟩).self_of_nhds
  rw [← hy, hw, h1]
  push_cast
  linear_combination (-((u y : ℤ) : ℝ) * s (Z.indexAt y) y) *
    sign_mul_self (h.sgn (Z.indexAt y) i y)

end IsLocalSignFamily

/-- **On a connected set the function is unique up to one sign**: if `c' = ± c` near every point of
`N`, then `c' = c` on `N`, or `c' = -c` on `N`. -/
theorem eq_or_eq_neg_of_locally {N : Set X} (hN : IsPreconnected N) {c c' : X → ℝ}
    (hc : ∀ x ∈ N, ∃ᶠ y in 𝓝 x, c y ≠ 0)
    (h : ∀ x ∈ N, ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, c' y = ((σ : ℤ) : ℝ) * c y) :
    ∃ σ : ℤˣ, ∀ x ∈ N, ∀ᶠ y in 𝓝 x, c' y = ((σ : ℤ) : ℝ) * c y := by
  rcases N.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, by simp⟩
  let A : ℤˣ → Set X := fun σ => {x | ∀ᶠ y in 𝓝 x, c' y = ((σ : ℤ) : ℝ) * c y}
  have hA : ∀ σ, IsOpen (A σ) := fun σ => isOpen_iff_mem_nhds.2 fun x hx => hx.eventually_nhds
  obtain ⟨σ, hσ⟩ := h x₀ hx₀
  refine ⟨σ, fun x hx => ?_⟩
  by_contra hcon
  have hcov : N ⊆ A σ ∪ A (-σ) := fun y hy => by
    obtain ⟨τ, hτ⟩ := h y hy
    rcases sign_eq_or_eq_neg σ τ with rfl | rfl
    exacts [Or.inl hτ, Or.inr hτ]
  obtain ⟨y, hyN, hy1, hy2⟩ := hN (A σ) (A (-σ)) (hA _) (hA _) hcov ⟨x₀, hx₀, hσ⟩
    ⟨x, hx, (hcov hx).resolve_left hcon⟩
  exact sign_ne_neg σ (eq_of_eventually_eq_sign_mul (hc y hyN) hy1 hy2)

namespace IsLocalSignFamily

variable {V : ι → Set X} {s : ι → X → ℝ}

/-- The signs can be chosen on every simply connected open subset. -/
theorem exists_on [LocallyPathConnectedSpace X] (h : IsLocalSignFamily V s) {N : Set X}
    (hN : IsOpen N) (hsc : SimplyConnectedSpace N) :
    ∃ c : X → ℝ, ∀ i, ∀ x ∈ V i ∩ N, ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, c y = ((σ : ℤ) : ℝ) * s i y := by
  have hNl : LocallyPathConnectedSpace N := hN.locallyPathConnectedSpace
  have hmap : ∀ x : N, map Subtype.val (𝓝 x) = 𝓝 (x : X) :=
    hN.isOpenEmbedding_subtypeVal.map_nhds_eq
  have h1 : IsLocalSignFamily (fun i => (Subtype.val ⁻¹' V i : Set N)) fun i x => s i x := by
    refine ⟨fun i => (h.isOpen i).preimage continuous_subtypeVal, fun x => h.exists_mem x,
      fun i j x hx => ?_, fun i x hx => ?_⟩
    · obtain ⟨σ, hσ⟩ := h.exists_sign i j x hx
      rw [← hmap, eventually_map] at hσ
      exact ⟨σ, hσ⟩
    · have h2 := h.frequently_ne i x hx
      rwa [← hmap, frequently_map] at h2
  obtain ⟨c, hc⟩ := h1.exists_global
  classical
  refine ⟨fun x => if hx : x ∈ N then c ⟨x, hx⟩ else 0, fun i x hx => ?_⟩
  obtain ⟨σ, hσ⟩ := hc i ⟨x, hx.2⟩ hx.1
  refine ⟨σ, ?_⟩
  rw [← hmap ⟨x, hx.2⟩, eventually_map]
  filter_upwards [hσ] with y hy
  rw [dite_eq_left y.2]
  exact hy

/-- The signs can be chosen on a space that is the union of two simply connected open subsets with a
connected intersection. -/
theorem exists_global_of_cover [LocallyPathConnectedSpace X] (h : IsLocalSignFamily V s)
    {N₁ N₂ : Set X} (h1 : IsOpen N₁) (h2 : IsOpen N₂) (hsc1 : SimplyConnectedSpace N₁)
    (hsc2 : SimplyConnectedSpace N₂) (hcov : N₁ ∪ N₂ = univ) (hconn : IsPreconnected (N₁ ∩ N₂)) :
    ∃ c : X → ℝ, ∀ i, ∀ x ∈ V i, ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 x, c y = ((σ : ℤ) : ℝ) * s i y := by
  obtain ⟨c₁, hc₁⟩ := h.exists_on h1 hsc1
  obtain ⟨c₂, hc₂⟩ := h.exists_on h2 hsc2
  -- comparison on the intersection
  have hne : ∀ x ∈ N₁ ∩ N₂, ∃ᶠ y in 𝓝 x, c₁ y ≠ 0 := fun x hx => by
    obtain ⟨i, hi⟩ := h.exists_mem x
    obtain ⟨σ, hσ⟩ := hc₁ i x ⟨hi, hx.1⟩
    refine ((h.frequently_ne i x hi).and_eventually hσ).mono fun y hy => ?_
    rw [hy.2]
    exact mul_ne_zero (by exact_mod_cast σ.ne_zero) hy.1
  obtain ⟨τ, hτ⟩ := eq_or_eq_neg_of_locally hconn (c := c₁) (c' := c₂) hne fun x hx => by
    obtain ⟨i, hi⟩ := h.exists_mem x
    obtain ⟨σ₁, hσ₁⟩ := hc₁ i x ⟨hi, hx.1⟩
    obtain ⟨σ₂, hσ₂⟩ := hc₂ i x ⟨hi, hx.2⟩
    refine ⟨σ₂ * σ₁, ?_⟩
    filter_upwards [hσ₁, hσ₂] with y hy1 hy2
    rw [hy1, hy2]
    push_cast
    linear_combination (-((σ₂ : ℤ) : ℝ) * s i y) * sign_mul_self σ₁
  classical
  refine ⟨fun x => if x ∈ N₁ then ((τ : ℤ) : ℝ) * c₁ x else c₂ x, fun i x hx => ?_⟩
  by_cases hx1 : x ∈ N₁
  · obtain ⟨σ, hσ⟩ := hc₁ i x ⟨hx, hx1⟩
    refine ⟨τ * σ, ?_⟩
    filter_upwards [hσ, h1.mem_nhds hx1] with y hy hyN
    rw [ite_eq_left hyN, hy]
    push_cast
    ring
  · have hx2 : x ∈ N₂ := (hcov ▸ mem_univ x : x ∈ N₁ ∪ N₂).resolve_left hx1
    obtain ⟨σ, hσ⟩ := hc₂ i x ⟨hx, hx2⟩
    refine ⟨σ, ?_⟩
    filter_upwards [hσ, h2.mem_nhds hx2] with y hy hyN
    by_cases hy1 : y ∈ N₁
    · rw [ite_eq_left hy1, ← (hτ y ⟨hy1, hyN⟩).self_of_nhds, hy]
    · rw [ite_eq_right hy1, hy]

end IsLocalSignFamily
