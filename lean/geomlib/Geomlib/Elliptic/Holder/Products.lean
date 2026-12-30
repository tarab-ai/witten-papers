/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Holder.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Products and compositions of functions in `C^{k,α}`

## Main results

* `HolderSpace.eNorm_clm_comp_le`: composition with a continuous linear map.
* `HolderSpace.eNorm_bilinear_le`: **products**. For a continuous bilinear map `B` and functions
  `f`, `g` in `C^{k,α}(s)`, `s` convex, `α ≤ 1`, the function `x ↦ B (f x) (g x)` is in
  `C^{k,α}(s)`, and its norm is at most `7 ^ k ‖B‖` times the product of the norms. For `k = 0` any
  set is allowed.
* `HolderSpace.exists_eNorm_comp_le`: **composition** `g ∘ f` with a function `g` which has bounded
  derivatives of order at most `k + 1` on a convex set that contains `f '' s`.
-/

open Set
open scoped NNReal ENNReal

universe uE uF uG uH v

variable {E : Type uE} {F : Type uF} {G : Type uG} {H : Type uH} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ} {α : ℝ≥0} {s : Set E}

namespace HolderSpace

private theorem enorm_mono {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    {v : V} {w : W} (h : ‖v‖ ≤ ‖w‖) : ‖v‖ₑ ≤ ‖w‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- Composition with a continuous linear map. -/
theorem eNorm_clm_comp_le (A : F →L[ℝ] G) {f : E → F} (hs : UniqueDiffOn ℝ s)
    (hf : MemHolderSpace k α f s) : eNorm k α (fun x => A (f x)) s ≤ ‖A‖ₑ * eNorm k α f s := by
  have h1 : ∀ j ≤ k, ∀ x ∈ s, iteratedFDerivWithin ℝ j (fun x => A (f x)) s x =
      A.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j f s x) := fun j hj x hx =>
    A.iteratedFDerivWithin_comp_left (hf.contDiffOn x hx) hs hx (by exact_mod_cast hj)
  unfold eNorm
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj => iSup₂_le fun x hx => ?_) ?_
  · rw [h1 j (by simpa [Nat.lt_succ_iff] using hj) x hx]
    calc ‖A.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j f s x)‖ₑ
        ≤ ‖A‖ₑ * ‖iteratedFDerivWithin ℝ j f s x‖ₑ := by
          simp only [← ofReal_norm]
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (A.norm_compContinuousMultilinearMap_le _)
      _ ≤ _ := by
          gcongr
          exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖iteratedFDerivWithin ℝ j f s x‖ₑ) x hx
  · have h2 : MemHolder α (s.domRestrict (iteratedFDerivWithin ℝ k f s)) :=
      ⟨_, HolderWith.restrict_iff.2 hf.holderOnWith⟩
    have h3 := holderOnWith_iff_norm_sub_le.1 (HolderWith.restrict_iff.1 h2.holderWith)
    have h4 : HolderOnWith (‖A‖₊ * nnHolderNorm α (s.domRestrict (iteratedFDerivWithin ℝ k f s))) α
        (iteratedFDerivWithin ℝ k (fun x => A (f x)) s) s := by
      refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
      rw [h1 k le_rfl x hx, h1 k le_rfl y hy]
      have h5 : A.compContinuousMultilinearMap (iteratedFDerivWithin ℝ k f s x) -
          A.compContinuousMultilinearMap (iteratedFDerivWithin ℝ k f s y) =
          A.compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ k f s x - iteratedFDerivWithin ℝ k f s y) := by
        ext m; simp
      rw [h5]
      refine (A.norm_compContinuousMultilinearMap_le _).trans ?_
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h3 x hx y hy) (norm_nonneg _)
    refine (HolderWith.restrict_iff.2 h4).eHolderNorm_le.trans (le_of_eq ?_)
    rw [ENNReal.coe_mul, h2.coe_nnHolderNorm_eq_eHolderNorm]
    rfl

/-- Products of order `0`, on any set. -/
theorem eNorm_zero_bilinear_le (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    (hf : MemHolderSpace 0 α f s) (hg : MemHolderSpace 0 α g s) :
    eNorm 0 α (fun x => B (f x) (g x)) s ≤ ‖B‖ₑ * eNorm 0 α f s * eNorm 0 α g s := by
  have hf' := hf.eNorm_lt_top
  have hg' := hg.eNorm_lt_top
  rw [eNorm_zero_eq, ENNReal.add_lt_top] at hf' hg'
  rw [eNorm_zero_eq, eNorm_zero_eq, eNorm_zero_eq]
  have hfm := eHolderNorm_lt_top.1 hf'.2
  have hgm := eHolderNorm_lt_top.1 hg'.2
  rw [← hfm.coe_nnHolderNorm_eq_eHolderNorm, ← hgm.coe_nnHolderNorm_eq_eHolderNorm]
  have hfh := holderOnWith_iff_norm_sub_le.1 (HolderWith.restrict_iff.1 hfm.holderWith)
  have hgh := holderOnWith_iff_norm_sub_le.1 (HolderWith.restrict_iff.1 hgm.holderWith)
  set Mf := nnHolderNorm α (s.domRestrict f)
  set Mg := nnHolderNorm α (s.domRestrict g)
  obtain ⟨Af, hAf⟩ : ∃ A : ℝ≥0, (⨆ x ∈ s, ‖f x‖ₑ) = A := ⟨_, (ENNReal.coe_toNNReal hf'.1.ne).symm⟩
  obtain ⟨Ag, hAg⟩ : ∃ A : ℝ≥0, (⨆ x ∈ s, ‖g x‖ₑ) = A := ⟨_, (ENNReal.coe_toNNReal hg'.1.ne).symm⟩
  rw [hAf, hAg]
  have hfA : ∀ x ∈ s, ‖f x‖ ≤ Af := fun x hx => by
    have h := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx
    rw [hAf] at h
    exact_mod_cast h
  have hgA : ∀ x ∈ s, ‖g x‖ ≤ Ag := fun x hx => by
    have h := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
    rw [hAg] at h
    exact_mod_cast h
  have h1 : ∀ x ∈ s, ‖B (f x) (g x)‖ ≤ (‖B‖₊ * Af * Ag : ℝ≥0) := fun x hx => by
    refine (B.le_opNorm₂ _ _).trans ?_
    push_cast
    gcongr
    exacts [hfA x hx, hgA x hx]
  have h2 : HolderOnWith (‖B‖₊ * (Mf * Ag + Af * Mg)) α (fun x => B (f x) (g x)) s := by
    refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
    have h3 : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
      simp
    have hd : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rw [h3]
    calc _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ + ‖B‖ * ‖f y‖ * ‖g x - g y‖ :=
          (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
      _ ≤ ‖B‖ * (Mf * dist x y ^ (α : ℝ)) * Ag + ‖B‖ * Af * (Mg * dist x y ^ (α : ℝ)) := by
          gcongr
          exacts [hfh x hx y hy, hgA x hx, hfA y hy, hgh x hx y hy]
      _ = _ := by push_cast; ring
  calc _ ≤ ((‖B‖₊ * Af * Ag : ℝ≥0) : ℝ≥0∞) + (‖B‖₊ * (Mf * Ag + Af * Mg) : ℝ≥0) :=
        add_le_add (iSup₂_le fun x hx => by exact_mod_cast h1 x hx)
          (HolderWith.restrict_iff.2 h2).eHolderNorm_le
    _ ≤ (‖B‖₊ * (Af + Mf) * (Ag + Mg) : ℝ≥0) := by
        rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
        have : ‖B‖₊ * (Af + Mf) * (Ag + Mg) =
            ‖B‖₊ * Af * Ag + ‖B‖₊ * (Mf * Ag + Af * Mg) + ‖B‖₊ * Mf * Mg := by ring
        rw [this]
        exact le_self_add
    _ = _ := by push_cast; rfl

/-- The products for spaces in one universe, which contains the one of `E`. -/
private theorem bilinear_aux (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s) (hα : α ≤ 1) (k : ℕ) :
    ∀ {F G H : Type (max uE v)} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H)
      {f : E → F} {g : E → G}, MemHolderSpace k α f s → MemHolderSpace k α g s →
      eNorm k α (fun x => B (f x) (g x)) s ≤ 7 ^ k * (‖B‖ₑ * eNorm k α f s * eNorm k α g s) := by
  induction k with
  | zero =>
    intro F G H _ _ _ _ _ _ B f g hf hg
    simpa using eNorm_zero_bilinear_le B hf hg
  | succ k ih =>
    intro F G H _ _ _ _ _ _ B f g hf hg
    obtain ⟨hfd, -, hf'⟩ := (memHolderSpace_succ_iff hs).1 hf
    obtain ⟨hgd, -, hg'⟩ := (memHolderSpace_succ_iff hs).1 hg
    have hfk : MemHolderSpace k α f s := hf.of_succ hs hc hα
    have hgk : MemHolderSpace k α g s := hg.of_succ hs hc hα
    have hd : EqOn (fderivWithin ℝ (fun x => B (f x) (g x)) s)
        ((fun x => B.precompR E (f x) (fderivWithin ℝ g s x)) +
          fun x => B.precompL E (fderivWithin ℝ f s x) (g x)) s := fun x hx =>
      B.fderivWithin_of_bilinear (hfd x hx) (hgd x hx) (hs x hx)
    have h1 := ih (B.precompR E) hfk hg'
    have h2 := ih (B.precompL E) hf' hgk
    have hB1 : ‖B.precompR E‖ₑ ≤ ‖B‖ₑ := enorm_mono (B.norm_precompR_le E)
    have hB2 : ‖B.precompL E‖ₑ ≤ ‖B‖ₑ := enorm_mono (B.norm_precompL_le E)
    have hcd1 : ContDiffOn ℝ k (fun x => B.precompR E (f x) (fderivWithin ℝ g s x)) s :=
      (B.precompR E).isBoundedBilinearMap.contDiff.comp_contDiffOn
        (hfk.contDiffOn.prodMk hg'.contDiffOn)
    have hcd2 : ContDiffOn ℝ k (fun x => B.precompL E (fderivWithin ℝ f s x) (g x)) s :=
      (B.precompL E).isBoundedBilinearMap.contDiff.comp_contDiffOn
        (hf'.contDiffOn.prodMk hgk.contDiffOn)
    have hf3 : eNorm k α f s ≤ 3 * eNorm (k + 1) α f s :=
      eNorm_le_of_succ hs hc hα (by exact_mod_cast hf.contDiffOn) α
    have hg3 : eNorm k α g s ≤ 3 * eNorm (k + 1) α g s :=
      eNorm_le_of_succ hs hc hα (by exact_mod_cast hg.contDiffOn) α
    have hf1 : eNorm k α (fderivWithin ℝ f s) s ≤ eNorm (k + 1) α f s := by
      rw [eNorm_succ hs]; exact le_add_self
    have hg1 : eNorm k α (fderivWithin ℝ g s) s ≤ eNorm (k + 1) α g s := by
      rw [eNorm_succ hs]; exact le_add_self
    have h0 : (⨆ x ∈ s, ‖B (f x) (g x)‖ₑ) ≤
        ‖B‖ₑ * eNorm (k + 1) α f s * eNorm (k + 1) α g s := iSup₂_le fun x hx => by
      have h3 : ‖B (f x) (g x)‖ₑ ≤ ‖B‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ := by
        simp only [← ofReal_norm]
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (B.le_opNorm₂ (f x) (g x))
      exact h3.trans (by gcongr <;> exact enorm_apply_le hx)
    rw [eNorm_succ hs, eNorm_congr hd]
    set Nf := eNorm (k + 1) α f s
    set Ng := eNorm (k + 1) α g s
    calc _ ≤ ‖B‖ₑ * Nf * Ng +
          (7 ^ k * (‖B‖ₑ * (3 * Nf) * Ng) + 7 ^ k * (‖B‖ₑ * Nf * (3 * Ng))) := by
          refine add_le_add h0 ((eNorm_add_le hs hcd1 hcd2).trans (add_le_add ?_ ?_))
          · exact h1.trans (by gcongr)
          · exact h2.trans (by gcongr)
      _ = (1 + 6 * 7 ^ k) * (‖B‖ₑ * Nf * Ng) := by ring
      _ ≤ (7 ^ k + 6 * 7 ^ k) * (‖B‖ₑ * Nf * Ng) := by
          gcongr
          exact one_le_pow₀ (by norm_num)
      _ = 7 ^ (k + 1) * (‖B‖ₑ * Nf * Ng) := by ring

/-- Composition with a continuous linear map gives a member. -/
theorem _root_.MemHolderSpace.clm_comp (A : F →L[ℝ] G) {f : E → F} (hs : UniqueDiffOn ℝ s)
    (hf : MemHolderSpace k α f s) : MemHolderSpace k α (fun x => A (f x)) s :=
  ⟨A.contDiff.comp_contDiffOn hf.contDiffOn, (eNorm_clm_comp_le A hs hf).trans_lt
    (ENNReal.mul_lt_top _root_.eNorm_lt_top hf.eNorm_lt_top)⟩

private theorem eNorm_isometry_comp_le (A : F ≃ₗᵢ[ℝ] G) {f : E → F} (hs : UniqueDiffOn ℝ s)
    (hf : MemHolderSpace k α f s) : eNorm k α (fun x => A (f x)) s ≤ eNorm k α f s := by
  have h1 : ‖(A.toContinuousLinearEquiv : F →L[ℝ] G)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_)
    simp
  calc eNorm k α (fun x => A (f x)) s
      ≤ ‖(A.toContinuousLinearEquiv : F →L[ℝ] G)‖ₑ * eNorm k α f s :=
        eNorm_clm_comp_le (A.toContinuousLinearEquiv : F →L[ℝ] G) hs hf
    _ ≤ 1 * eNorm k α f s := by gcongr
    _ = eNorm k α f s := one_mul _

/-- **Products.** The norm of `x ↦ B (f x) (g x)` for a continuous bilinear map `B`, on a convex
set. -/
theorem eNorm_bilinear_le (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s) (hα : α ≤ 1)
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} (hf : MemHolderSpace k α f s)
    (hg : MemHolderSpace k α g s) : eNorm k α (fun x => B (f x) (g x)) s ≤
      7 ^ k * (‖B‖ₑ * eNorm k α f s * eNorm k α g s) := by
  -- all spaces are lifted to one universe
  let F' := ULift.{max uE uF uG uH} F
  let G' := ULift.{max uE uF uG uH} G
  let H' := ULift.{max uE uF uG uH} H
  let iF : F' ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ulift ℝ F
  let iG : G' ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  let iH : H' ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.ulift ℝ H
  let B' : F' →L[ℝ] G' →L[ℝ] H' := LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a b => iH.symm (B (iF a) (iG b))) (by simp) (by simp) (by simp) (by simp))
    ‖B‖ fun a b => by simpa using B.le_opNorm₂ (iF a) (iG b)
  have hB' : ‖B'‖ₑ ≤ ‖B‖ₑ := enorm_mono (LinearMap.mkContinuous₂_norm_le _ (norm_nonneg _) _)
  have hf' : MemHolderSpace k α (fun x => iF.symm (f x)) s :=
    hf.clm_comp (iF.symm.toContinuousLinearEquiv : F →L[ℝ] F') hs
  have hg' : MemHolderSpace k α (fun x => iG.symm (g x)) s :=
    hg.clm_comp (iG.symm.toContinuousLinearEquiv : G →L[ℝ] G') hs
  have h1 := bilinear_aux.{uE, max uF uG uH} hs hc hα k B' hf' hg'
  have hmem : MemHolderSpace k α (fun x => B' (iF.symm (f x)) (iG.symm (g x))) s :=
    ⟨B'.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf'.contDiffOn.prodMk hg'.contDiffOn),
      h1.trans_lt (ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        _root_.eNorm_lt_top hf'.eNorm_lt_top) hg'.eNorm_lt_top))⟩
  have h2 := eNorm_isometry_comp_le iH hs hmem
  have h3 : (fun x => iH (B' (iF.symm (f x)) (iG.symm (g x)))) = fun x => B (f x) (g x) := by
    funext x
    simp [B']
  rw [h3] at h2
  refine h2.trans (h1.trans ?_)
  gcongr
  · exact eNorm_isometry_comp_le iF.symm hs hf
  · exact eNorm_isometry_comp_le iG.symm hs hg

/-- Products of members are members. -/
theorem _root_.MemHolderSpace.bilinear (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s) (hα : α ≤ 1)
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} (hf : MemHolderSpace k α f s)
    (hg : MemHolderSpace k α g s) : MemHolderSpace k α (fun x => B (f x) (g x)) s :=
  ⟨B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.contDiffOn.prodMk hg.contDiffOn),
    (eNorm_bilinear_le hs hc hα B hf hg).trans_lt (ENNReal.mul_lt_top (by finiteness)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top _root_.eNorm_lt_top hf.eNorm_lt_top)
        hg.eNorm_lt_top))⟩

/-! ### Composition -/

/-- The composition for spaces `G` in a universe which contains the one of `F`. -/
private theorem comp_aux (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s) (hα : α ≤ 1) {t : Set F}
    (ht : UniqueDiffOn ℝ t) (htc : Convex ℝ t) (A : ℝ≥0) (k : ℕ) :
    ∀ N : ℝ≥0, ∃ C : ℝ≥0, ∀ {G : Type (max uF v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : F → G) (f : E → F), MapsTo f s t → ContDiffOn ℝ (k + 1) g t →
      (∀ j ≤ k + 1, ∀ y ∈ t, ‖iteratedFDerivWithin ℝ j g t y‖ ≤ A) → MemHolderSpace k α f s →
      eNorm k α f s ≤ N → eNorm k α (fun x => g (f x)) s ≤ C := by
  induction k with
  | zero =>
    refine fun N => ⟨A + A * N, fun g f hst hg hA hf hN => ?_⟩
    have h1 : ∀ x ∈ s, ‖g (f x)‖ₑ ≤ A := fun x hx => by
      have h := hA 0 (Nat.zero_le _) (f x) (hst hx)
      rw [norm_iteratedFDerivWithin_zero] at h
      exact_mod_cast h
    have h2 : HolderOnWith (A * N) α (fun x => g (f x)) s := by
      have h3 := hf.eNorm_lt_top
      rw [eNorm_zero_eq] at hN h3
      have h4 := (eHolderNorm_lt_top.1 (ENNReal.add_lt_top.1 h3).2)
      have h5 : nnHolderNorm α (s.domRestrict f) ≤ N := by
        rw [← ENNReal.coe_le_coe, h4.coe_nnHolderNorm_eq_eHolderNorm]
        exact le_add_self.trans hN
      have h6 := holderOnWith_iff_norm_sub_le.1 (HolderWith.restrict_iff.1 h4.holderWith)
      refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
      have h7 : ‖g (f x) - g (f y)‖ ≤ A * ‖f x - f y‖ := by
        refine htc.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z hz => ((hg.differentiableOn (by simp)) z hz).hasFDerivWithinAt)
          (fun z hz => ?_) (hst hy) (hst hx)
        rw [← norm_iteratedFDerivWithin_one g (ht z hz)]
        exact hA 1 le_rfl z hz
      have hd : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
      have h8 : (nnHolderNorm α (s.domRestrict f) : ℝ) ≤ N := h5
      calc _ ≤ A * ‖f x - f y‖ := h7
        _ ≤ A * (nnHolderNorm α (s.domRestrict f) * dist x y ^ (α : ℝ)) := by
            gcongr; exact h6 x hx y hy
        _ ≤ A * (N * dist x y ^ (α : ℝ)) := by gcongr
        _ = _ := by push_cast; ring
    rw [eNorm_zero_eq]
    push_cast
    exact add_le_add (iSup₂_le h1) (by
      exact_mod_cast (HolderWith.restrict_iff.2 h2).eHolderNorm_le)
  | succ k ih =>
    intro N
    obtain ⟨C, hC⟩ := ih (3 * N)
    refine ⟨A + 7 ^ k * (C * N), fun {G} _ _ g f hst hg hA hf hN => ?_⟩
    obtain ⟨hfd, -, hf'⟩ := (memHolderSpace_succ_iff hs).1 hf
    have hfk : MemHolderSpace k α f s := hf.of_succ hs hc hα
    have hg1 : ContDiffOn ℝ ((k + 1) + 1) g t := by exact_mod_cast hg
    have hg' : ContDiffOn ℝ (k + 1) (fderivWithin ℝ g t) t :=
      ((contDiffOn_succ_iff_fderivWithin ht).1 hg1).2.2
    have h1 : ∀ x ∈ s, ‖g (f x)‖ₑ ≤ A := fun x hx => by
      have h := hA 0 (Nat.zero_le _) (f x) (hst hx)
      rw [norm_iteratedFDerivWithin_zero] at h
      exact_mod_cast h
    have hN3 : eNorm k α f s ≤ (3 * N : ℝ≥0) := by
      push_cast
      exact (eNorm_le_of_succ hs hc hα (by exact_mod_cast hf.contDiffOn) α).trans (by gcongr)
    have h2 := hC (fderivWithin ℝ g t) f hst hg' (fun j hj y hy => by
      rw [norm_iteratedFDerivWithin_fderivWithin ht hy]
      exact hA (j + 1) (by omega) y hy) hfk hN3
    have h3 : MemHolderSpace k α (fun x => fderivWithin ℝ g t (f x)) s :=
      ⟨(hg'.of_le le_self_add).comp hfk.contDiffOn hst, h2.trans_lt ENNReal.coe_lt_top⟩
    have hd : EqOn (fderivWithin ℝ (fun x => g (f x)) s) (fun x =>
        ContinuousLinearMap.compL ℝ E F G (fderivWithin ℝ g t (f x)) (fderivWithin ℝ f s x)) s :=
      fun x hx => fderivWithin_comp x ((hg.differentiableOn (by simp)) (f x) (hst hx)) (hfd x hx)
        hst (hs x hx)
    have h4 := eNorm_bilinear_le hs hc hα (ContinuousLinearMap.compL ℝ E F G) h3 hf'
    have h5 : ‖ContinuousLinearMap.compL ℝ E F G‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.norm_compL_le ℝ E F G)
    have h6 : eNorm k α (fderivWithin ℝ f s) s ≤ N := by
      rw [eNorm_succ hs] at hN; exact le_add_self.trans hN
    rw [eNorm_succ hs, eNorm_congr hd]
    push_cast
    refine add_le_add (iSup₂_le h1) (h4.trans ?_)
    calc _ ≤ 7 ^ k * (1 * (C : ℝ≥0∞) * N) := by gcongr
      _ = _ := by rw [one_mul]

/-- **Composition.** Let `g` have derivatives of order at most `k + 1` with the bound `A` on a
convex set `t`, and let `f` map `s` to `t` and have a norm at most `N` in `C^{k,α}(s)`, `s` convex,
`α ≤ 1`. Then the norm of `g ∘ f` in `C^{k,α}(s)` is at most `C`, and `C` does not depend on `f` and
`g`. -/
theorem exists_eNorm_comp_le (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s) (hα : α ≤ 1) {t : Set F}
    (ht : UniqueDiffOn ℝ t) (htc : Convex ℝ t) (k : ℕ) (A N : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (g : F → G) (f : E → F), MapsTo f s t → ContDiffOn ℝ (k + 1) g t →
      (∀ j ≤ k + 1, ∀ y ∈ t, ‖iteratedFDerivWithin ℝ j g t y‖ ≤ A) → MemHolderSpace k α f s →
      eNorm k α f s ≤ N → eNorm k α (fun x => g (f x)) s ≤ C := by
  obtain ⟨C, hC⟩ := comp_aux.{uE, uF, uG} hs hc hα ht htc A k N
  refine ⟨C, fun g f hst hg hA hf hN => ?_⟩
  let iG : ULift.{max uF uG} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  have hg' : ContDiffOn ℝ (k + 1) (iG.symm ∘ g) t := iG.symm.contDiff.comp_contDiffOn hg
  have h1 := hC (iG.symm ∘ g) f hst hg' (fun j hj y hy => by
    rw [iG.symm.norm_iteratedFDerivWithin_comp_left _ ht hy]
    exact hA j hj y hy) hf hN
  have h2 : MemHolderSpace k α (fun x => (iG.symm ∘ g) (f x)) s :=
    ⟨(hg'.of_le le_self_add).comp hf.contDiffOn hst, h1.trans_lt ENNReal.coe_lt_top⟩
  have h3 := eNorm_isometry_comp_le iG hs h2
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at h3
  exact h3.trans h1

/-- Compositions are members. -/
theorem _root_.MemHolderSpace.comp (hs : UniqueDiffOn ℝ s) (hc : Convex ℝ s) (hα : α ≤ 1)
    {t : Set F} (ht : UniqueDiffOn ℝ t) (htc : Convex ℝ t) {A : ℝ} {g : F → G} {f : E → F}
    (hst : MapsTo f s t) (hg : ContDiffOn ℝ (k + 1) g t)
    (hA : ∀ j ≤ k + 1, ∀ y ∈ t, ‖iteratedFDerivWithin ℝ j g t y‖ ≤ A)
    (hf : MemHolderSpace k α f s) : MemHolderSpace k α (fun x => g (f x)) s := by
  obtain ⟨C, hC⟩ := exists_eNorm_comp_le (G := G) hs hc hα ht htc k A.toNNReal
    (eNorm k α f s).toNNReal
  exact ⟨(hg.of_le le_self_add).comp hf.contDiffOn hst, (hC g f hst hg
    (fun j hj y hy => (hA j hj y hy).trans (Real.le_coe_toNNReal A)) hf
    (ENNReal.coe_toNNReal hf.ne_top).ge).trans_lt ENNReal.coe_lt_top⟩

end HolderSpace

/-! ### Examples -/

section Examples

open HolderSpace

/-- The norm in `C^{0,1}([-1, 1])` from the supremum and the Lipschitz constant. -/
private theorem eNorm_Icc_eq {f : ℝ → ℝ} {A M : ℝ≥0} (h1 : ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x‖ ≤ A)
    (h1' : ‖f 1‖ = A) (h2 : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, ‖f x - f y‖ ≤ M * |x - y|)
    (h2' : ∀ C : ℝ≥0, (∀ x ∈ Icc (-1 : ℝ) 1, ‖f 1 - f x‖ ≤ C * |1 - x|) → M ≤ C) :
    HolderSpace.eNorm 0 1 f (Icc (-1) 1) = A + M := by
  have h1m : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  rw [eNorm_zero_eq]
  congr 1
  · refine le_antisymm (iSup₂_le fun x hx => by exact_mod_cast h1 x hx) ?_
    have h : ‖f 1‖ₑ = A := by
      rw [← ofReal_norm, h1', ENNReal.ofReal_coe_nnreal]
    rw [← h]
    exact le_iSup₂ (f := fun x (_ : x ∈ Icc (-1 : ℝ) 1) => ‖f x‖ₑ) 1 h1m
  · refine le_antisymm (HolderWith.eHolderNorm_le (HolderWith.restrict_iff.2
      (holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_))) (le_iInf₂ fun C hC => ?_)
    · simpa [Real.dist_eq] using h2 x hx y hy
    · refine ENNReal.coe_le_coe.2 (h2' C fun x hx => ?_)
      simpa [Real.dist_eq] using
        holderOnWith_iff_norm_sub_le.1 (HolderWith.restrict_iff.1 hC) 1 h1m x hx

/-- The product estimate for `x * x` on `[-1, 1]` in `C^{0,1}`: the norm of `x` is `2`, the norm of
`x * x` is `3` (the supremum `1` and the Lipschitz constant `2`), and `3 ≤ 2 * 2`. -/
example : HolderSpace.eNorm 0 1 (fun x : ℝ => x) (Icc (-1) 1) = 2 ∧
    HolderSpace.eNorm 0 1 (fun x : ℝ => x * x) (Icc (-1) 1) = 3 ∧
    HolderSpace.eNorm 0 1 (fun x : ℝ => x * x) (Icc (-1) 1) ≤ 2 * 2 := by
  have h1 : HolderSpace.eNorm 0 1 (fun x : ℝ => x) (Icc (-1) 1) = 2 := by
    rw [eNorm_Icc_eq (A := 1) (M := 1) (fun x hx => abs_le.2 hx) (by simp) (fun x _ y _ => by simp)
      fun C hC => ?_]
    · norm_num
    · have h := hC 0 (by simp)
      simpa using h
  have h2 : HolderSpace.eNorm 0 1 (fun x : ℝ => x * x) (Icc (-1) 1) = 3 := by
    rw [eNorm_Icc_eq (A := 1) (M := 2) (fun x hx => ?_) (by simp) (fun x hx y hy => ?_)
      fun C hC => ?_]
    · norm_num
    · rw [NNReal.coe_one, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hx.1, hx.2]
    · rw [Real.norm_eq_abs, show x * x - y * y = (x + y) * (x - y) by ring, abs_mul]
      gcongr
      exact abs_le.2 ⟨by push_cast; linarith [hx.1, hy.1], by push_cast; linarith [hx.2, hy.2]⟩
    · by_contra hlt
      have hlt' : (C : ℝ) < 2 := by exact_mod_cast not_le.1 hlt
      have hC0 : (0 : ℝ) ≤ C := C.2
      have h := hC (C / 2) ⟨by linarith, by linarith⟩
      rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - C / 2)] at h
      have h3 := (le_abs_self _).trans h
      nlinarith
  refine ⟨h1, h2, ?_⟩
  have hu : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hm : MemHolderSpace 0 1 (fun x : ℝ => x) (Icc (-1) 1) :=
    ⟨contDiffOn_id, by rw [h1]; simp⟩
  have h3 := eNorm_bilinear_le hu (convex_Icc _ _) le_rfl (ContinuousLinearMap.mul ℝ ℝ) hm hm
  have h4 : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ = 1 := by
    rw [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one]
  rw [h1, h4, pow_zero, one_mul, one_mul] at h3
  exact h3

/-- If `f` is in `C^{k,α}` on the whole space, then `sin ∘ f` is, too. -/
example {f : E → ℝ} (hα : α ≤ 1) (hf : MemHolderSpace k α f univ) :
    MemHolderSpace k α (fun x => Real.sin (f x)) univ :=
  hf.comp uniqueDiffOn_univ convex_univ hα uniqueDiffOn_univ convex_univ (mapsTo_univ _ _)
    Real.contDiff_sin.contDiffOn (A := 1) fun j _ y _ => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact Real.abs_iteratedDeriv_sin_le_one j y

end Examples
