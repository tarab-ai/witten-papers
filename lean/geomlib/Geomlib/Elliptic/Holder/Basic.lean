/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.ConvexRetraction
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Hölder continuous functions and the norm of `C^{k,α}`

## Main definitions

* `HolderSpace.eNorm k α f s`: the norm of `C^{k,α}(s)`, with values in `ℝ≥0∞`: the sum of the
  suprema of the derivatives of order `0, …, k` within `s`, and the Hölder seminorm with exponent
  `α` of the derivative of order `k`.
* `MemHolderSpace k α f s`: `f` is `C^k` in `s`, and this norm is finite.

## Main results

* `holderOnWith_iff_norm_sub_le`: Hölder continuity as an inequality of real numbers.
* `IsCompact.exists_holderOnWith`: local Hölder continuity implies Hölder continuity on compact
  sets.
* `HolderSpace.eNorm_succ`: the norm of order `k + 1` from the one of the derivative.
* `HolderSpace.eNorm_le_of_exponent_le`, `HolderSpace.eNorm_le_of_succ`: inclusions. For the second
  one the set is convex.
* `HolderOnWith.exists_extension_of_convex`: extension from a closed convex set, with the same
  constant and with values among the values of the given function.
* `HasCompactSupport.memHolderSpace`: smooth functions with compact support are members.

A supremum over the empty set is `0`, so all norms on the empty set are `0`.
-/

open Set Metric
open scoped NNReal ENNReal

variable {X G : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup G] {C α : ℝ≥0} {f : X → G}
  {s : Set X}

/-- Hölder continuity on a set as an inequality for real numbers. -/
theorem holderOnWith_iff_norm_sub_le :
    HolderOnWith C α f s ↔ ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ) := by
  refine forall₄_congr fun x _ y _ => ?_
  rw [← dist_eq_norm, eDist_nnDist, eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp

/-- Hölder continuity as an inequality for real numbers. -/
theorem holderWith_iff_norm_sub_le :
    HolderWith C α f ↔ ∀ x y, ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ) := by
  rw [← holderOnWith_univ, holderOnWith_iff_norm_sub_le]
  simp

/-- A function which is Hölder continuous near every point of a compact set is Hölder continuous on
this set. -/
theorem IsCompact.exists_holderOnWith {K : Set X} (hK : IsCompact K) (hα : 0 < α)
    (h : ∀ x ∈ K, ∃ δ > 0, ∃ M : ℝ≥0, HolderOnWith M α f (ball x δ)) :
    ∃ M : ℝ≥0, HolderOnWith M α f K := by
  choose! δ hδ M hM using h
  have hc : ContinuousOn f K := fun x hx =>
    (((hM x hx).continuousOn hα).continuousAt (ball_mem_nhds x (hδ x hx))).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => ball x (δ x)) fun x hx =>
    ball_mem_nhds x (hδ x hx)
  obtain ⟨η, hη, hηt⟩ := lebesgue_number_lemma_of_metric (c := fun x : t => ball (x : X) (δ x)) hK
    (fun _ => isOpen_ball) (by simpa [iUnion_subtype] using ht)
  have hη' : 0 < η ^ (α : ℝ) := Real.rpow_pos_of_pos hη _
  refine ⟨t.sup M + (2 * |B| / η ^ (α : ℝ)).toNNReal, holderOnWith_iff_norm_sub_le.2 ?_⟩
  intro x hx y hy
  have hd : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), add_mul]
  rcases lt_or_ge (dist x y) η with hxy | hxy
  · obtain ⟨i, hi⟩ := hηt x hx
    have h1 := holderOnWith_iff_norm_sub_le.1 (hM i (htK i i.2)) x (hi (mem_ball_self hη)) y
      (hi (by rwa [mem_ball, dist_comm]))
    have h2 : (M i : ℝ) ≤ t.sup M := NNReal.coe_le_coe.2 (Finset.le_sup i.2)
    have h3 := mul_le_mul_of_nonneg_right h2 hd
    have h4 : 0 ≤ 2 * |B| / η ^ (α : ℝ) * dist x y ^ (α : ℝ) := by positivity
    linarith
  · have h1 : ‖f x - f y‖ ≤ 2 * |B| :=
      (norm_sub_le _ _).trans (by linarith [hB x hx, hB y hy, le_abs_self B])
    have h2 : η ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) := Real.rpow_le_rpow hη.le hxy α.2
    have h3 : 2 * |B| ≤ 2 * |B| / η ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη']
      gcongr
    have h4 : 0 ≤ ((t.sup M : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by positivity
    linarith

/-- The compactness is needed: `x ^ 2` is not Hölder continuous on the whole line, for any
exponent. -/
example (M : ℝ≥0) : ¬ HolderWith M α fun x : ℝ => x ^ 2 := by
  intro h
  have h1 := holderWith_iff_norm_sub_le.1 h (M + 2 : ℝ) (M + 1 : ℝ)
  have h2 : dist (M + 2 : ℝ) (M + 1) = 1 := by
    rw [Real.dist_eq]; norm_num
  have hM : (0 : ℝ) ≤ M := M.2
  rw [h2, Real.one_rpow, mul_one, Real.norm_eq_abs] at h1
  have h3 := (le_abs_self _).trans h1
  nlinarith

/-- A bounded function which is Hölder continuous with the exponent `β` is Hölder continuous with
every smaller exponent. -/
theorem HolderOnWith.of_exponent_le {A B β : ℝ≥0} (hf : HolderOnWith B β f s)
    (hA : ∀ x ∈ s, ‖f x‖ ≤ A) (hαβ : α ≤ β) : HolderOnWith (2 * A + B) α f s := by
  refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
  have hd : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hA0 : (0 : ℝ) ≤ A := A.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  push_cast
  rcases le_total (dist x y) 1 with h | h
  · have h1 := holderOnWith_iff_norm_sub_le.1 hf x hx y hy
    have h2 : dist x y ^ (β : ℝ) ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h α.2 hαβ
    have h3 := mul_le_mul_of_nonneg_left h2 hB0
    have h4 : 0 ≤ 2 * (A : ℝ) * dist x y ^ (α : ℝ) := by positivity
    linarith
  · have h1 : ‖f x - f y‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith [hA x hx, hA y hy])
    have h2 : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow h α.2
    have h3 : 2 * (A : ℝ) * 1 ≤ 2 * A * dist x y ^ (α : ℝ) := by gcongr
    have h4 : 0 ≤ (B : ℝ) * dist x y ^ (α : ℝ) := by positivity
    linarith

/-! ### The norm -/

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace HolderSpace

/-- The norm of `C^{k,α}(s)`: suprema of the derivatives within `s` of order at most `k`, and the
Hölder seminorm of the last one. -/
noncomputable def eNorm (k : ℕ) (α : ℝ≥0) (f : E → F) (s : Set E) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ) +
    eHolderNorm α (s.domRestrict (iteratedFDerivWithin ℝ k f s))

end HolderSpace

/-- `f` is in `C^{k,α}(s)`: it is `C^k` in `s` with bounded derivatives, and the derivative of order
`k` is Hölder continuous with exponent `α`. -/
structure MemHolderSpace (k : ℕ) (α : ℝ≥0) (f : E → F) (s : Set E) : Prop where
  contDiffOn : ContDiffOn ℝ k f s
  eNorm_lt_top : HolderSpace.eNorm k α f s < ⊤

namespace HolderSpace

variable {k j : ℕ} {f g : E → F} {s : Set E} {x : E} {β : ℝ≥0}

theorem enorm_iteratedFDerivWithin_le (hj : j ≤ k) (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ j f s x‖ₑ ≤ eNorm k α f s :=
  calc ‖iteratedFDerivWithin ℝ j f s x‖ₑ ≤ ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ :=
        le_iSup₂ (f := fun x (_ : x ∈ s) => ‖iteratedFDerivWithin ℝ j f s x‖ₑ) x hx
    _ ≤ ∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ :=
        Finset.single_le_sum (f := fun j => ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ)
          (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
    _ ≤ eNorm k α f s := le_self_add

theorem norm_iteratedFDerivWithin_le (h : eNorm k α f s ≠ ⊤) (hj : j ≤ k) (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ j f s x‖ ≤ (eNorm k α f s).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h (enorm_iteratedFDerivWithin_le hj hx)

theorem enorm_apply_le (hx : x ∈ s) : ‖f x‖ₑ ≤ eNorm k α f s := by
  refine le_trans (le_of_eq ?_) (enorm_iteratedFDerivWithin_le (j := 0) (Nat.zero_le k) hx)
  rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDerivWithin_zero]

theorem norm_apply_le (h : eNorm k α f s ≠ ⊤) (hx : x ∈ s) : ‖f x‖ ≤ (eNorm k α f s).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h (enorm_apply_le hx)

theorem holderOnWith_iteratedFDerivWithin (h : eNorm k α f s ≠ ⊤) :
    HolderOnWith (eNorm k α f s).toNNReal α (iteratedFDerivWithin ℝ k f s) s := by
  have h1 : eHolderNorm α (s.domRestrict (iteratedFDerivWithin ℝ k f s)) ≤ eNorm k α f s :=
    le_add_self
  have h2 := (eHolderNorm_ne_top.1 (ne_top_of_le_ne_top h h1)).holderWith
  refine HolderWith.restrict_iff.1 fun x y => (h2 x y).trans ?_
  gcongr
  exact ENNReal.toNNReal_mono h h1

/-- Bounds of the derivatives and a Hölder constant give a bound of the norm. -/
theorem eNorm_le {A : ℕ → ℝ≥0} {M : ℝ≥0}
    (h : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ A j)
    (h' : HolderOnWith M α (iteratedFDerivWithin ℝ k f s) s) :
    eNorm k α f s ≤ ∑ j ∈ Finset.range (k + 1), (A j : ℝ≥0∞) + M := by
  refine add_le_add (Finset.sum_le_sum fun j hj => iSup₂_le fun x hx => ?_)
    (HolderWith.restrict_iff.2 h').eHolderNorm_le
  have h1 := h j (by simpa [Nat.lt_succ_iff] using hj) x hx
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h1

theorem eNorm_congr (h : EqOn f g s) : eNorm k α f s = eNorm k α g s := by
  have h1 : ∀ j, EqOn (iteratedFDerivWithin ℝ j f s) (iteratedFDerivWithin ℝ j g s) s :=
    fun j x hx => iteratedFDerivWithin_congr h hx j
  unfold eNorm
  congr 1
  · exact Finset.sum_congr rfl fun j _ => biSup_congr fun x hx => by rw [h1 j hx]
  · congr 1
    funext x
    exact h1 k x.2

/-- Functions whose values differ by isometries have the same Hölder seminorm. -/
private theorem eHolderNorm_congr_edist {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {f : X → Y} {g : X → Z}
    (h : ∀ x y, edist (f x) (f y) = edist (g x) (g y)) : eHolderNorm α f = eHolderNorm α g := by
  simp [eHolderNorm, HolderWith, h]

/-- The norm of order `0`. -/
theorem eNorm_zero_eq : eNorm 0 α f s = (⨆ x ∈ s, ‖f x‖ₑ) + eHolderNorm α (s.domRestrict f) := by
  unfold eNorm
  rw [zero_add, Finset.sum_range_one]
  congr 1
  · exact biSup_congr fun x hx => by
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDerivWithin_zero]
  · refine eHolderNorm_congr_edist fun x y => ?_
    simp only [domRestrict_apply, edist_dist, dist_iteratedFDerivWithin_zero]

/-- **The norm of order `k + 1`** is the supremum of `f` plus the norm of order `k` of the
derivative. -/
theorem eNorm_succ (hs : UniqueDiffOn ℝ s) : eNorm (k + 1) α f s =
    (⨆ x ∈ s, ‖f x‖ₑ) + eNorm k α (fderivWithin ℝ f s) s := by
  have h1 : eHolderNorm α (s.domRestrict (iteratedFDerivWithin ℝ (k + 1) f s)) =
      eHolderNorm α (s.domRestrict (iteratedFDerivWithin ℝ k (fderivWithin ℝ f s) s)) := by
    refine eHolderNorm_congr_edist fun x y => ?_
    simp only [domRestrict_apply]
    rw [iteratedFDerivWithin_succ_eq_comp_right hs x.2,
      iteratedFDerivWithin_succ_eq_comp_right hs y.2]
    exact (LinearIsometryEquiv.isometry _).edist_eq _ _
  unfold eNorm
  rw [Finset.sum_range_succ', h1, ← add_assoc]
  congr 1
  rw [add_comm]
  congr 1
  · exact biSup_congr fun x _ => by
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDerivWithin_zero]
  · exact Finset.sum_congr rfl fun j _ => biSup_congr fun x hx => by
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDerivWithin_fderivWithin hs hx]

/-- The norm is monotone in the set. -/
theorem eNorm_mono {t : Set E} (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ k f t) : eNorm k α f s ≤ eNorm k α f t := by
  rcases eq_or_ne (eNorm k α f t) ⊤ with h | h
  · rw [h]; exact le_top
  have h1 : ∀ j ≤ k, ∀ x ∈ s, iteratedFDerivWithin ℝ j f s x = iteratedFDerivWithin ℝ j f t x :=
    fun j hj x hx => iteratedFDerivWithin_subset hst hs ht (hf.of_le (by exact_mod_cast hj)) hx
  refine add_le_add (Finset.sum_le_sum fun j hj => iSup₂_le fun x hx => ?_) ?_
  · rw [h1 j (by simpa [Nat.lt_succ_iff] using hj) x hx]
    exact le_iSup₂ (f := fun x (_ : x ∈ t) => ‖iteratedFDerivWithin ℝ j f t x‖ₑ) x (hst hx)
  · refine le_iInf₂ fun C hC => HolderWith.eHolderNorm_le (HolderWith.restrict_iff.2 ?_)
    intro x hx y hy
    rw [h1 k le_rfl x hx, h1 k le_rfl y hy]
    exact HolderWith.restrict_iff.1 hC x (hst hx) y (hst hy)

/-! ### Inclusions -/

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem eHolderNorm_le_of_exponent_le (g : E → F) (hαβ : α ≤ β) :
    eHolderNorm α (s.domRestrict g) ≤
      2 * (⨆ x ∈ s, ‖g x‖ₑ) + eHolderNorm β (s.domRestrict g) := by
  rcases eq_or_ne (⨆ x ∈ s, ‖g x‖ₑ) ⊤ with h | h
  · rw [h]; simp
  rcases eq_or_ne (eHolderNorm β (s.domRestrict g)) ⊤ with h' | h'
  · rw [h']; simp
  have h1 := HolderWith.restrict_iff.1 (eHolderNorm_ne_top.1 h').holderWith
  have h2 := h1.of_exponent_le (A := (⨆ x ∈ s, ‖g x‖ₑ).toNNReal) (fun x hx => by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono h (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx)) hαβ
  refine (HolderWith.restrict_iff.2 h2).eHolderNorm_le.trans (le_of_eq ?_)
  push_cast
  rw [ENNReal.coe_toNNReal h, (eHolderNorm_ne_top.1 h').coe_nnHolderNorm_eq_eHolderNorm]

/-- **Inclusion** for the exponents: `C^{k,β}` is contained in `C^{k,α}`, if `α ≤ β`. -/
theorem eNorm_le_of_exponent_le (hαβ : α ≤ β) : eNorm k α f s ≤ 3 * eNorm k β f s := by
  have h1 : (⨆ x ∈ s, ‖iteratedFDerivWithin ℝ k f s x‖ₑ) ≤
      ∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ :=
    Finset.single_le_sum (f := fun j => ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  have h2 := eHolderNorm_le_of_exponent_le (s := s) (iteratedFDerivWithin ℝ k f s) hαβ
  unfold eNorm
  set A := ∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ
  set B := eHolderNorm β (s.domRestrict (iteratedFDerivWithin ℝ k f s))
  calc _ ≤ A + (2 * A + B) := by gcongr; exact h2.trans (by gcongr)
    _ ≤ A + (2 * A + B) + 2 * B := le_self_add
    _ = 3 * (A + B) := by ring

/-- On a convex set a bound of the derivative is a Lipschitz constant. -/
theorem eHolderNorm_one_le (hc : Convex ℝ s) {g : E → F} (hg : DifferentiableOn ℝ g s) :
    eHolderNorm 1 (s.domRestrict g) ≤ ⨆ x ∈ s, ‖fderivWithin ℝ g s x‖ₑ := by
  rcases eq_or_ne (⨆ x ∈ s, ‖fderivWithin ℝ g s x‖ₑ) ⊤ with h | h
  · rw [h]; exact le_top
  have h1 : HolderOnWith (⨆ x ∈ s, ‖fderivWithin ℝ g s x‖ₑ).toNNReal 1 g s := by
    refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
    rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm]
    refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hg z hz).hasFDerivWithinAt) (fun z hz => ?_) hy hx
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono h (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderivWithin ℝ g s x‖ₑ) z hz)
  refine (HolderWith.restrict_iff.2 h1).eHolderNorm_le.trans ?_
  rw [ENNReal.coe_toNNReal h]

/-- **Inclusion** for the order: on a convex set `C^{k+1,0}` is contained in `C^{k,α}`, if
`α ≤ 1`. -/
theorem eNorm_le_of_succ (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s) (hα : α ≤ 1)
    (hf : ContDiffOn ℝ (k + 1) f s) (β : ℝ≥0) : eNorm k α f s ≤ 3 * eNorm (k + 1) β f s := by
  have h1 : (⨆ x ∈ s, ‖iteratedFDerivWithin ℝ k f s x‖ₑ) ≤
      ∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ :=
    Finset.single_le_sum (f := fun j => ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  have h2 := eHolderNorm_le_of_exponent_le (s := s) (iteratedFDerivWithin ℝ k f s) hα
  have h3 := eHolderNorm_one_le hc
    (hf.differentiableOn_iteratedFDerivWithin (m := k) (by exact_mod_cast k.lt_succ_self) hs)
  have h4 : (⨆ x ∈ s, ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k f s) s x‖ₑ) =
      ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ (k + 1) f s x‖ₑ := biSup_congr fun x _ => by
    rw [← ofReal_norm, ← ofReal_norm, norm_fderivWithin_iteratedFDerivWithin]
  rw [h4] at h3
  unfold eNorm
  rw [Finset.sum_range_succ _ (k + 1)]
  set A := ∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ₑ
  set B := ⨆ x ∈ s, ‖iteratedFDerivWithin ℝ (k + 1) f s x‖ₑ
  calc _ ≤ A + (2 * A + B) := by gcongr; exact h2.trans (by gcongr)
    _ ≤ A + (2 * A + B) + (2 * B + 3 * eHolderNorm β
        (s.domRestrict (iteratedFDerivWithin ℝ (k + 1) f s))) := le_self_add
    _ = _ := by ring

/-! ### Sums and multiples -/

theorem eNorm_zero : eNorm k α (0 : E → F) s = 0 := by
  have h : ∀ j, iteratedFDerivWithin ℝ j (0 : E → F) s = 0 := fun j => iteratedFDerivWithin_zero
  unfold eNorm
  simp only [h]
  have h1 : s.domRestrict (0 : E → E [×k]→L[ℝ] F) = 0 := rfl
  rw [h1, eHolderNorm_zero]
  simp

theorem eNorm_add_le (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    eNorm k α (f + g) s ≤ eNorm k α f s + eNorm k α g s := by
  have h1 : ∀ j ≤ k, ∀ x ∈ s, iteratedFDerivWithin ℝ j (f + g) s x =
      iteratedFDerivWithin ℝ j f s x + iteratedFDerivWithin ℝ j g s x := fun j hj x hx =>
    iteratedFDerivWithin_add_apply ((hf x hx).of_le (by exact_mod_cast hj))
      ((hg x hx).of_le (by exact_mod_cast hj)) hs hx
  have h2 : s.domRestrict (iteratedFDerivWithin ℝ k (f + g) s) =
      s.domRestrict (iteratedFDerivWithin ℝ k f s) +
        s.domRestrict (iteratedFDerivWithin ℝ k g s) := funext fun x => h1 k le_rfl x x.2
  unfold eNorm
  rw [h2, add_add_add_comm, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun j hj => iSup₂_le fun x hx => ?_) eHolderNorm_add_le
  rw [h1 j (by simpa [Nat.lt_succ_iff] using hj) x hx]
  exact (_root_.eNorm_add_le _ _).trans (add_le_add
    (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖iteratedFDerivWithin ℝ j f s x‖ₑ) x hx)
    (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖iteratedFDerivWithin ℝ j g s x‖ₑ) x hx))

theorem eNorm_const_smul (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ k f s) (c : ℝ) :
    eNorm k α (c • f) s = ‖c‖ₑ * eNorm k α f s := by
  have h1 : ∀ j ≤ k, ∀ x ∈ s, iteratedFDerivWithin ℝ j (c • f) s x =
      c • iteratedFDerivWithin ℝ j f s x := fun j hj x hx =>
    iteratedFDerivWithin_const_smul_apply ((hf x hx).of_le (by exact_mod_cast hj)) hs hx
  have h2 : s.domRestrict (iteratedFDerivWithin ℝ k (c • f) s) =
      c • s.domRestrict (iteratedFDerivWithin ℝ k f s) := funext fun x => h1 k le_rfl x x.2
  unfold eNorm
  rw [h2, eHolderNorm_smul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ENNReal.mul_iSup]
  exact biSup_congr fun x hx => by
    rw [h1 j (by simpa [Nat.lt_succ_iff] using hj) x hx, eNorm_smul]

/-- The norm of a constant function on a nonempty set. -/
theorem eNorm_const (hs : s.Nonempty) (c : F) : eNorm k α (fun _ : E => c) s = ‖c‖ₑ := by
  have h0 : (⨆ x ∈ s, ‖c‖ₑ) = ‖c‖ₑ := biSup_const hs
  induction k generalizing F with
  | zero =>
    have h1 : s.domRestrict (fun _ : E => c) = Function.const s c := rfl
    rw [eNorm_zero_eq, h1, eHolderNorm_const, add_zero, h0]
  | succ k _ =>
    unfold eNorm
    have h1 : s.domRestrict (iteratedFDerivWithin ℝ (k + 1) (fun _ : E => c) s) = 0 := by
      rw [iteratedFDerivWithin_succ_const]; rfl
    rw [h1, eHolderNorm_zero, add_zero, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, ← h0]
    · exact biSup_congr fun x _ => by
        rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDerivWithin_zero]
    · intro j _
      simp [iteratedFDerivWithin_succ_const]

end HolderSpace

/-! ### Members -/

namespace MemHolderSpace

open HolderSpace

variable {k : ℕ} {f g : E → F} {s : Set E} {β : ℝ≥0}

theorem ne_top (h : MemHolderSpace k α f s) : eNorm k α f s ≠ ⊤ := h.eNorm_lt_top.ne

theorem holderOnWith (h : MemHolderSpace k α f s) :
    HolderOnWith (eNorm k α f s).toNNReal α (iteratedFDerivWithin ℝ k f s) s :=
  holderOnWith_iteratedFDerivWithin h.ne_top

theorem congr (h : MemHolderSpace k α f s) (hfg : EqOn g f s) : MemHolderSpace k α g s :=
  ⟨h.contDiffOn.congr hfg, (eNorm_congr hfg).trans_lt h.eNorm_lt_top⟩

theorem add (hs : UniqueDiffOn ℝ s) (hf : MemHolderSpace k α f s) (hg : MemHolderSpace k α g s) :
    MemHolderSpace k α (f + g) s :=
  ⟨hf.contDiffOn.add hg.contDiffOn, (eNorm_add_le hs hf.contDiffOn hg.contDiffOn).trans_lt
    (ENNReal.add_lt_top.2 ⟨hf.eNorm_lt_top, hg.eNorm_lt_top⟩)⟩

theorem const_smul (hs : UniqueDiffOn ℝ s) (hf : MemHolderSpace k α f s) (c : ℝ) :
    MemHolderSpace k α (c • f) s :=
  ⟨hf.contDiffOn.const_smul c, (eNorm_const_smul hs hf.contDiffOn c).trans_lt
    (ENNReal.mul_lt_top _root_.eNorm_lt_top hf.eNorm_lt_top)⟩

theorem sub (hs : UniqueDiffOn ℝ s) (hf : MemHolderSpace k α f s) (hg : MemHolderSpace k α g s) :
    MemHolderSpace k α (f - g) s := by
  have h := hf.add hs (hg.const_smul hs (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

theorem const (c : F) : MemHolderSpace k α (fun _ : E => c) s := by
  refine ⟨contDiffOn_const, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [HolderSpace.eNorm, eHolderNorm_of_isEmpty]
  · rw [eNorm_const hs]; exact _root_.eNorm_lt_top

theorem mono {t : Set E} (h : MemHolderSpace k α f t) (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) : MemHolderSpace k α f s :=
  ⟨h.contDiffOn.mono hst, (eNorm_mono hst hs ht h.contDiffOn).trans_lt h.eNorm_lt_top⟩

theorem of_exponent_le (h : MemHolderSpace k β f s) (hαβ : α ≤ β) : MemHolderSpace k α f s :=
  ⟨h.contDiffOn, (eNorm_le_of_exponent_le hαβ).trans_lt
    (ENNReal.mul_lt_top (by simp) h.eNorm_lt_top)⟩

theorem of_succ (h : MemHolderSpace (k + 1) β f s) (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s)
    (hα : α ≤ 1) : MemHolderSpace k α f s := by
  have h1 : ContDiffOn ℝ (k + 1) f s := by exact_mod_cast h.contDiffOn
  exact ⟨h1.of_le le_self_add, (eNorm_le_of_succ hs hc hα h1 β).trans_lt
    (ENNReal.mul_lt_top (by simp) h.eNorm_lt_top)⟩

end MemHolderSpace

/-- Membership of order `k + 1` in terms of the derivative. -/
theorem memHolderSpace_succ_iff {k : ℕ} {f : E → F} {s : Set E} (hs : UniqueDiffOn ℝ s) :
    MemHolderSpace (k + 1) α f s ↔ DifferentiableOn ℝ f s ∧ (∃ A, ∀ x ∈ s, ‖f x‖ ≤ A) ∧
      MemHolderSpace k α (fderivWithin ℝ f s) s := by
  have hA : (⨆ x ∈ s, ‖f x‖ₑ) < ⊤ ↔ ∃ A, ∀ x ∈ s, ‖f x‖ ≤ A := by
    constructor
    · intro h
      refine ⟨(⨆ x ∈ s, ‖f x‖ₑ).toReal, fun x hx => ?_⟩
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono h.ne (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx)
    · rintro ⟨A, hA⟩
      refine lt_of_le_of_lt (iSup₂_le fun x hx => ?_) (ENNReal.ofReal_lt_top (r := A))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hA x hx)
  have hcd : ContDiffOn ℝ (k + 1 : ℕ) f s ↔
      DifferentiableOn ℝ f s ∧ ContDiffOn ℝ k (fderivWithin ℝ f s) s := by
    push_cast
    rw [contDiffOn_succ_iff_fderivWithin hs]
    simp
  constructor
  · intro h
    have h1 := h.eNorm_lt_top
    rw [HolderSpace.eNorm_succ hs, ENNReal.add_lt_top] at h1
    exact ⟨(hcd.1 h.contDiffOn).1, hA.1 h1.1, (hcd.1 h.contDiffOn).2, h1.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hcd.2 ⟨h1, h3.contDiffOn⟩, ?_⟩
    rw [HolderSpace.eNorm_succ hs, ENNReal.add_lt_top]
    exact ⟨hA.2 h2, h3.eNorm_lt_top⟩

/-- Membership of order `0`: bounded and Hölder continuous. -/
theorem memHolderSpace_zero_iff {f : E → F} {s : Set E} (hα : 0 < α) : MemHolderSpace 0 α f s ↔
    (∃ A, ∀ x ∈ s, ‖f x‖ ≤ A) ∧ ∃ M : ℝ≥0, HolderOnWith M α f s := by
  constructor
  · intro h
    have h1 := h.eNorm_lt_top
    rw [HolderSpace.eNorm_zero_eq, ENNReal.add_lt_top] at h1
    obtain ⟨M, hM⟩ := eHolderNorm_lt_top.1 h1.2
    exact ⟨⟨_, fun x hx => HolderSpace.norm_apply_le h.ne_top hx⟩, M, HolderWith.restrict_iff.1 hM⟩
  · rintro ⟨⟨A, hA⟩, M, hM⟩
    refine ⟨by exact_mod_cast contDiffOn_zero.2 (hM.continuousOn hα), ?_⟩
    rw [HolderSpace.eNorm_zero_eq, ENNReal.add_lt_top]
    refine ⟨lt_of_le_of_lt (iSup₂_le fun x hx => ?_) (ENNReal.ofReal_lt_top (r := A)),
      eHolderNorm_lt_top.2 ⟨M, HolderWith.restrict_iff.2 hM⟩⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hA x hx)

/-- Functions of class `C^{k+1}` on a convex set with bounded derivatives of order at most `k + 1`
are in `C^{k,α}`, if `α ≤ 1`. -/
theorem memHolderSpace_of_bounded {k : ℕ} {f : E → F} {s : Set E} (hs : UniqueDiffOn ℝ s)
    (hc : Convex ℝ s) (hα : α ≤ 1) (hf : ContDiffOn ℝ (k + 1) f s)
    (hA : ∀ j ≤ k + 1, ∃ A, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ A) :
    MemHolderSpace k α f s := by
  have h1 : ∀ j, ∃ A : ℝ≥0, j ≤ k + 1 → ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ A := by
    intro j
    by_cases hj : j ≤ k + 1
    · obtain ⟨A, h⟩ := hA j hj
      exact ⟨A.toNNReal, fun _ x hx => (h x hx).trans (Real.le_coe_toNNReal A)⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose A hA using h1
  have h2 : MemHolderSpace (k + 1) 0 f s := by
    refine ⟨by exact_mod_cast hf, (HolderSpace.eNorm_le (A := A)
      (M := 2 * A (k + 1)) (fun j hj x hx => hA j hj x hx) ?_).trans_lt ?_⟩
    · refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => (norm_sub_le _ _).trans ?_
      have h3 := hA (k + 1) le_rfl
      simp only [NNReal.coe_zero, Real.rpow_zero, mul_one]
      push_cast
      linarith [h3 x hx, h3 y hy]
    · exact ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun _ _ => ENNReal.coe_lt_top,
        ENNReal.coe_lt_top⟩
  exact h2.of_succ hs hc hα

/-- Functions of class `C^{k+1}` with compact support are in `C^{k,α}`, if `α ≤ 1`. -/
theorem HasCompactSupport.memHolderSpace {k : ℕ} {f : E → F} (hf : HasCompactSupport f)
    (hd : ContDiff ℝ (k + 1) f) (hα : α ≤ 1) : MemHolderSpace k α f univ :=
  memHolderSpace_of_bounded uniqueDiffOn_univ convex_univ hα hd.contDiffOn fun j hj => by
    obtain ⟨A, hA⟩ := (hd.continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast hj)).bounded_above_of_compact_support (hf.iteratedFDeriv j)
    exact ⟨A, fun x _ => by rw [iteratedFDerivWithin_univ]; exact hA x⟩

/-- **Extension from a closed convex set.** The extension has the same Hölder constant, and its
values are values of `f` on `s`. -/
theorem HolderOnWith.exists_extension_of_convex {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [PseudoEMetricSpace G] {f : E → G} {s : Set E}
    {C : ℝ≥0} (hf : HolderOnWith C α f s) (hs : Convex ℝ s) (hc : IsClosed s) (hn : s.Nonempty) :
    ∃ g : E → G, HolderWith C α g ∧ EqOn g f s ∧ range g ⊆ f '' s := by
  obtain ⟨P, hP, hPs, hPi, -⟩ := hs.exists_lipschitz_retraction hc hn
  refine ⟨fun x => f (P x), fun x y => ?_, fun x hx => by simp [hPi x hx], ?_⟩
  · refine (hf (P x) (hPs x) (P y) (hPs y)).trans ?_
    gcongr
    simpa using hP x y
  · rintro _ ⟨x, rfl⟩
    exact ⟨P x, hPs x, rfl⟩

/-! ### Examples -/

section Examples

open HolderSpace

variable {β : ℝ≥0}

/-- The identity on the closed unit ball has the norm `2` in `C^{0,1}`: the supremum is `1`, and the
Lipschitz constant is `1`. -/
example [Nontrivial E] : eNorm 0 1 (fun x : E => x) (closedBall 0 1) = 2 := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have he' : ‖e‖ₑ = 1 := by rw [← ofReal_norm, he, ENNReal.ofReal_one]
  have heb : e ∈ closedBall (0 : E) 1 := by simp [he]
  have h1 : (⨆ x ∈ closedBall (0 : E) 1, ‖x‖ₑ) = 1 := by
    refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (mem_closedBall_zero_iff.1 hx)
    · rw [← he']
      exact le_iSup₂ (f := fun x (_ : x ∈ closedBall (0 : E) 1) => ‖x‖ₑ) e heb
  have h2 : eHolderNorm 1 ((closedBall (0 : E) 1).domRestrict fun x => x) = 1 := by
    refine le_antisymm ?_ (le_iInf₂ fun C hC => ?_)
    · have h3 : HolderWith 1 1 ((closedBall (0 : E) 1).domRestrict fun x => x) := fun x y => by
        simp [Subtype.edist_eq]
      exact_mod_cast h3.eHolderNorm_le
    · have h3 := HolderWith.restrict_iff.1 hC e heb 0 (by simp)
      simpa [edist_zero_right, he'] using h3
  rw [eNorm_zero_eq, h1, h2, one_add_one_eq_two]

/-- `|x| ^ β` is Hölder continuous with the exponent `β` on the line, with the constant `1`. -/
example (hβ : β ≤ 1) : HolderWith 1 β fun x : ℝ => |x| ^ (β : ℝ) := by
  have h : ∀ a b : ℝ, |a| ^ (β : ℝ) ≤ |b| ^ (β : ℝ) + |a - b| ^ (β : ℝ) := fun a b => by
    refine le_trans ?_ (Real.rpow_add_le_add_rpow (abs_nonneg b) (abs_nonneg (a - b)) β.2 hβ)
    gcongr
    linarith [abs_sub_abs_le_abs_sub a b]
  refine holderWith_iff_norm_sub_le.2 fun x y => ?_
  rw [Real.norm_eq_abs, Real.dist_eq, NNReal.coe_one, one_mul]
  refine abs_le.2 ⟨?_, by linarith [h x y]⟩
  have := h y x
  rw [abs_sub_comm y x] at this
  linarith

/-- `|x| ^ β` is not Hölder continuous near `0` with an exponent `γ > β`. -/
example {γ : ℝ≥0} (hβ : 0 < β) (hγ : β < γ) (M : ℝ≥0) :
    ¬ HolderOnWith M γ (fun x : ℝ => |x| ^ (β : ℝ)) (Icc (-1) 1) := by
  intro h
  have h0 : (0 : ℝ) < β := hβ
  have h1 : (0 : ℝ) < γ - β := sub_pos.2 hγ
  have h2 : ∀ t ∈ Ioc (0 : ℝ) 1, 1 ≤ M * t ^ ((γ : ℝ) - β) := by
    intro t ht
    have h3 := holderOnWith_iff_norm_sub_le.1 h t ⟨by linarith [ht.1], ht.2⟩ 0 (by simp)
    rw [abs_zero, Real.zero_rpow h0.ne', sub_zero, dist_zero_right, Real.norm_eq_abs t,
      abs_of_pos ht.1, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h3
    have h4 : t ^ (γ : ℝ) = t ^ (β : ℝ) * t ^ ((γ : ℝ) - β) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    rw [h4] at h3
    have h5 : 0 < t ^ (β : ℝ) := Real.rpow_pos_of_pos ht.1 _
    refine le_of_mul_le_mul_left ?_ h5
    linarith
  have h3 : Filter.Tendsto (fun t : ℝ => (M : ℝ) * t ^ ((γ : ℝ) - β)) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have h4 : ContinuousAt (fun t : ℝ => (M : ℝ) * t ^ ((γ : ℝ) - β)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr h1.le))
    have h5 := h4.tendsto
    simp only [Real.zero_rpow h1.ne', mul_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  have h4 := ge_of_tendsto h3 (Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) h2)
  exact absurd h4 (by norm_num)

end Examples
