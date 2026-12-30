/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Holder.Basic
import Geomlib.Elliptic.Schauder.Gradient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Schauder estimates for operators with constant coefficients

The Hölder constant of `D² u` is estimated by the Hölder constant of `a (D² u)`, for an elliptic
functional `a`. The proof applies the estimate for symmetric differences of `Gradient.lean` to a
second difference of `u`: this function is small, because `D² u` is Hölder continuous, and
`a (D² ·)` of it is small, because `a (D² u)` is.

## Main results

* `abs_second_difference_sub_le`: a second difference of `u` is close to the second derivative.
* `EllipticFunctional.exists_norm_sub_le_half`: the local step,
  `‖D² u x - D² u y‖ ≤ M ‖x - y‖ ^ α / 2 + C Γ`.
* `EllipticFunctional.exists_holderWith_fderiv_fderiv`: the estimate on the whole space.
-/

open Filter Set Metric
open scoped Topology InnerProductSpace NNReal Real

section SecondDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second differences.** The parallelogram with the vertices `z`, `z + k`, `z + l`, `z + k + l`
lies in a convex subset `s` of the open set `U` where `u` is `C²`, and `‖D² u - A‖ ≤ σ` in `s`, for
a symmetric form `A`. Then the second difference of `u` differs from `A k l` by at most `σ ‖k‖ ‖l‖`.
-/
theorem abs_second_difference_sub_le {u : E → ℝ} {U s : Set E} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hs : Convex ℝ s) (hsU : s ⊆ U) {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hA : ∀ v w, A v w = A w v) {σ : ℝ} (hσ : ∀ w ∈ s, ‖fderiv ℝ (fderiv ℝ u) w - A‖ ≤ σ)
    {z k l : E} (hz : z ∈ s) (hzk : z + k ∈ s) (hzl : z + l ∈ s) (hzkl : z + k + l ∈ s) :
    |u (z + k + l) - u (z + k) - u (z + l) + u z - A k l| ≤ σ * ‖k‖ * ‖l‖ := by
  have hd : ∀ w ∈ s, HasFDerivAt u (fderiv ℝ u w) w := fun w hw =>
    ((hu.contDiffAt (hU.mem_nhds (hsU hw))).differentiableAt (by simp)).hasFDerivAt
  have hd' : ∀ w ∈ s, HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) w) w := fun w hw =>
    (hu.contDiffAt (hU.mem_nhds (hsU hw))).differentiableAt_fderiv.hasFDerivAt
  -- the points of the segments
  have hsegl : ∀ w ∈ segment ℝ z (z + k), w ∈ s ∧ w + l ∈ s := by
    intro w hw
    refine ⟨hs.segment_subset hz hzk hw, ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have h1 := hs hzl hzkl ha hb hab
    have h2 : a • (z + l) + b • (z + k + l) = a • z + b • (z + k) + l := by
      have h3 : l = (a + b) • l := by rw [hab, one_smul]
      nth_rewrite 3 [h3]
      module
    rwa [h2] at h1
  have hφ : ∀ w ∈ segment ℝ z (z + k),
      HasFDerivWithinAt (fun w => u (w + l) - u w - A l w)
        (fderiv ℝ u (w + l) - fderiv ℝ u w - A l) (segment ℝ z (z + k)) w := fun w hw =>
    ((((hasFDerivAt_comp_add_right l).2 (hd _ (hsegl w hw).2)).fun_sub
      (hd _ (hsegl w hw).1)).fun_sub (A l).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ w ∈ segment ℝ z (z + k), ‖fderiv ℝ u (w + l) - fderiv ℝ u w - A l‖ ≤ σ * ‖l‖ := by
    intro w hw
    have h1 : ∀ v ∈ segment ℝ w (w + l), v ∈ s := fun v hv =>
      hs.segment_subset (hsegl w hw).1 (hsegl w hw).2 hv
    have h2 := (convex_segment w (w + l)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => fderiv ℝ u v - A v) (f' := fun v => fderiv ℝ (fderiv ℝ u) v - A) (C := σ)
      (fun v hv => ((hd' v (h1 v hv)).fun_sub A.hasFDerivAt).hasFDerivWithinAt)
      (fun v hv => hσ v (h1 v hv)) (left_mem_segment ℝ w (w + l)) (right_mem_segment ℝ w (w + l))
    rw [add_sub_cancel_left, map_add] at h2
    convert h2 using 2
    abel
  have h1 := (convex_segment z (z + k)).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hb
    (left_mem_segment ℝ z (z + k)) (right_mem_segment ℝ z (z + k))
  rw [add_sub_cancel_left, map_add, Real.norm_eq_abs] at h1
  rw [hA k l]
  calc _ = |u (z + k + l) - u (z + k) - (A l z + A l k) - (u (z + l) - u z - A l z)| := by
        congr 1; ring
    _ ≤ σ * ‖l‖ * ‖k‖ := h1
    _ = σ * ‖k‖ * ‖l‖ := by ring

/-- The norm of a bilinear form from its values at unit vectors. -/
theorem ContinuousLinearMap.norm_le_of_forall_unit {B : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → |B v w| ≤ C) : ‖B‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hC fun v hv =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hC fun w hw => h v w hv hw

end SecondDifference

namespace EllipticFunctional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {lam Lam : ℝ} {α : ℝ≥0}

/-- **The local step.** There are `K` and `C`, which depend on the exponent `α < 1`, on the constant
of ellipticity `lam` and on the bound `Lam` of the trace of `a`, such that: if `D² u` has the Hölder
constant `M` in the ball of radius `3 K ‖x - y‖` about `x`, and `a (D² u)` differs there by at most
`Γ` from its value at `x`, then `‖D² u x - D² u y‖ ≤ M ‖x - y‖ ^ α / 2 + C Γ`. -/
theorem exists_norm_sub_le_half (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ K ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ), EllipticFunctional lam a →
      a (innerBilin E) ≤ Lam → ∀ (u : E → ℝ) (x y : E) (M Γ : ℝ),
      ContDiffOn ℝ 2 u (ball x (3 * K * ‖x - y‖)) →
      (∀ z ∈ ball x (3 * K * ‖x - y‖), ∀ w ∈ ball x (3 * K * ‖x - y‖),
        ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) w‖ ≤ M * ‖z - w‖ ^ (α : ℝ)) →
      (∀ z ∈ ball x (3 * K * ‖x - y‖),
        |a (fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)| ≤ Γ) → 0 ≤ M → 0 ≤ Γ →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        M * ‖x - y‖ ^ (α : ℝ) / 2 + C * Γ := by
  have hα0 : (0 : ℝ) < α := hα
  have hα1 : (α : ℝ) < 1 := hα'
  -- the choice of `ε` and `K`
  obtain ⟨ε, ⟨hε0, hε1⟩, hε⟩ : ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), 2 * (2 * ε) ^ (α : ℝ) ≤ 1 / 4 := by
    have h1 : Tendsto (fun ε : ℝ => 2 * (2 * ε) ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun ε : ℝ => 2 * (2 * ε) ^ (α : ℝ)) 0 :=
        ((continuousAt_id.const_mul 2).rpow_const (Or.inr hα0.le)).const_mul 2
      have h3 := h2.tendsto
      simp only [mul_zero, Real.zero_rpow hα0.ne'] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨ε, h5, h6⟩ :=
      (h4.and (h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    exact ⟨ε, h5, h6⟩
  set k₀ := 2 * (1 + |Lam| / lam) with hk₀
  have hk₀0 : 0 < k₀ := by positivity
  obtain ⟨K, hK2, hK⟩ : ∃ K ≥ (2 : ℝ), k₀ * (3 * K) ^ (α : ℝ) / K ≤ 1 / 4 := by
    have h1 : Tendsto (fun K : ℝ => k₀ * 3 ^ (α : ℝ) * K ^ (-(1 - (α : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hα1)).const_mul (k₀ * 3 ^ (α : ℝ))
    obtain ⟨K, h2, h3⟩ := ((eventually_ge_atTop (2 : ℝ)).and
      (h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    refine ⟨K, h2, le_trans (le_of_eq ?_) h3⟩
    have hK0 : 0 < K := by linarith
    rw [Real.mul_rpow (by norm_num) hK0.le, neg_sub, Real.rpow_sub hK0, Real.rpow_one]
    ring
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK2, 4 * K / (lam * ε ^ 2), by positivity, ?_⟩
  intro a ha hLam u x y M Γ hu hM hΓ hM0 hΓ0
  rcases eq_or_ne x y with rfl | hxy
  · have h0 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x‖ = 0 :=
      (congrArg norm (sub_self _)).trans ContinuousLinearMap.opNorm_zero
    rw [h0]
    positivity
  set r := ‖x - y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set D := fderiv ℝ (fderiv ℝ u) with hD
  set R := 3 * K * r with hR
  have hR0 : 0 < R := by positivity
  have h6r : 6 * r ≤ R := by rw [hR]; gcongr; linarith
  have haI : a (innerBilin E) ≤ |Lam| := hLam.trans (le_abs_self _)
  have hrα : 0 < r ^ (α : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hsymm : ∀ z ∈ ball x R, ∀ v w, D z v w = D z w v := fun z hz => by
    have h1 := hu.contDiffAt (isOpen_ball.mem_nhds hz)
    exact fderiv_fderiv_symm h1.eventually_differentiableAt h1.differentiableAt_fderiv
  have hxR : x ∈ ball x R := mem_ball_self hR0
  have hyR : y ∈ ball x R := by
    rw [mem_ball_iff_norm, norm_sub_rev]; linarith
  refine ContinuousLinearMap.norm_le_of_forall_unit (by positivity) fun ξ ζ hξ hζ => ?_
  set k := (ε * r) • ξ with hk
  set l := (ε * r) • ζ with hl'
  have hεr : 0 < ε * r := by positivity
  have hkn : ‖k‖ = ε * r := by rw [hk, norm_smul, hξ, mul_one, Real.norm_of_nonneg hεr.le]
  have hln : ‖l‖ = ε * r := by rw [hl', norm_smul, hζ, mul_one, Real.norm_of_nonneg hεr.le]
  have hεr2 : ε * r ≤ r / 2 := by nlinarith
  set h : E → ℝ := fun z => u (z + k + l) - u (z + k) - u (z + l) + u z - D x k l with hh
  set m := (2⁻¹ : ℝ) • (x + y) with hm
  have hxm : ‖m - x‖ = r / 2 := by
    rw [hm, show (2⁻¹ : ℝ) • (x + y) - x = (-2⁻¹ : ℝ) • (x - y) by module, norm_smul, ← hr]
    norm_num
    ring
  -- the four vertices are in the ball of radius `R` about `x`
  have hvert : ∀ z ∈ ball m (2 * (K * r)), z ∈ ball x R ∧ z + k ∈ ball x R ∧ z + l ∈ ball x R ∧
      z + k + l ∈ ball x R := by
    intro z hz
    have h1 : ‖z - x‖ < 2 * (K * r) + r / 2 := by
      have h2 := norm_add_le (z - m) (m - x)
      rw [sub_add_sub_cancel, hxm] at h2
      linarith [mem_ball_iff_norm.1 hz]
    have h2 : 2 * (K * r) + r / 2 + r ≤ R := by
      rw [hR]; nlinarith
    simp only [mem_ball_iff_norm]
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rw [show z + k - x = z - x + k by abel]
      linarith [norm_add_le (z - x) k]
    · rw [show z + l - x = z - x + l by abel]
      linarith [norm_add_le (z - x) l]
    · rw [show z + k + l - x = z - x + k + l by abel]
      linarith [norm_add_le (z - x + k) l, norm_add_le (z - x) k]
  have hCD : ∀ z ∈ ball x R, ContDiffAt ℝ 2 u z := fun z hz =>
    hu.contDiffAt (isOpen_ball.mem_nhds hz)
  have htr : ∀ z c : E, z + c ∈ ball x R → ContDiffAt ℝ 2 (fun z => u (z + c)) z :=
    fun z c hz => ContDiffAt.comp z (g := u) (hCD _ hz) (contDiffAt_id.add contDiffAt_const)
  have hhC : ∀ z ∈ ball m (2 * (K * r)), ContDiffAt ℝ 2 h z ∧
      fderiv ℝ (fderiv ℝ h) z = D (z + k + l) - D (z + k) - D (z + l) + D z := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hvert z hz
    have h5 := htr z (k + l) (by rwa [← add_assoc])
    have h6 := htr z k h2
    have h7 := htr z l h3
    have h8 : h = fun z => (u (z + (k + l)) - u (z + k) - u (z + l) + u z) - D x k l := by
      funext z
      change u (z + k + l) - u (z + k) - u (z + l) + u z - D x k l = _
      rw [add_assoc z k l]
    have h9 := ((h5.sub h6).sub h7).add (hCD z h1)
    rw [h8]
    refine ⟨h9.sub contDiffAt_const, ?_⟩
    rw [h9.fderiv_fderiv_sub contDiffAt_const, ((h5.sub h6).sub h7).fderiv_fderiv_add (hCD z h1),
      (h5.sub h6).fderiv_fderiv_sub h7, h5.fderiv_fderiv_sub h6, fderiv_fderiv_comp_add_right,
      fderiv_fderiv_comp_add_right, fderiv_fderiv_comp_add_right, ← add_assoc]
    have : fderiv ℝ (fderiv ℝ fun _ : E => D x k l) z = 0 := by simp
    rw [this, sub_zero]
  -- the bound of `h`
  have hhS : ∀ z ∈ ball m (2 * (K * r)), |h z| ≤ M * R ^ (α : ℝ) * (ε * r) * (ε * r) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hvert z hz
    have h5 := abs_second_difference_sub_le isOpen_ball hu (convex_ball x R) Subset.rfl
      (hsymm x hxR) (σ := M * R ^ (α : ℝ)) (fun w hw => (hM w hw x hxR).trans ?_) h1 h2 h3 h4
    · rwa [hkn, hln] at h5
    · gcongr
      exact (mem_ball_iff_norm.1 hw).le
  -- the bound of `a (D² h)`
  have hhG : ∀ z ∈ ball m (2 * (K * r)), |a (fderiv ℝ (fderiv ℝ h) z)| ≤ 4 * Γ := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hvert z hz
    rw [(hhC z hz).2, show D (z + k + l) - D (z + k) - D (z + l) + D z =
      (D (z + k + l) - D x) - (D (z + k) - D x) - (D (z + l) - D x) + (D z - D x) by abel, map_add,
      bilinFunctional_sub, bilinFunctional_sub]
    have h5 := abs_le.1 (hΓ _ h1)
    have h6 := abs_le.1 (hΓ _ h2)
    have h7 := abs_le.1 (hΓ _ h3)
    have h8 := abs_le.1 (hΓ _ h4)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the estimate for symmetric differences
  have hdiff : |h x - h y| ≤ M * r ^ (α : ℝ) * (ε * r) ^ 2 / 4 + 4 * K * r ^ 2 * Γ / lam := by
    have he : ‖r⁻¹ • (x - y)‖ = 1 := by
      rw [norm_smul, ← hr, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
    have h1 := ha.abs_sub_le hl (fun z hz => (hhC z hz).1.contDiffWithinAt) hhS hhG he
      (t := r / 2) ⟨by positivity, by nlinarith⟩
    have h2 : m + (r / 2) • r⁻¹ • (x - y) = x := by
      rw [smul_smul, hm, show r / 2 * r⁻¹ = 2⁻¹ by field_simp]; module
    have h3 : m - (r / 2) • r⁻¹ • (x - y) = y := by
      rw [smul_smul, hm, show r / 2 * r⁻¹ = 2⁻¹ by field_simp]; module
    rw [h2, h3] at h1
    refine h1.trans ?_
    have h4 : 1 + a (innerBilin E) / lam ≤ k₀ / 2 := by
      rw [hk₀, mul_div_cancel_left₀ _ two_ne_zero]
      gcongr
    have h5 : R ^ (α : ℝ) = (3 * K) ^ (α : ℝ) * r ^ (α : ℝ) :=
      Real.mul_rpow (by positivity) hr0.le
    calc 2 * (r / 2) * (2 * (M * R ^ (α : ℝ) * (ε * r) * (ε * r)) *
          (1 + a (innerBilin E) / lam) / (K * r) + K * r * (4 * Γ) / lam)
        ≤ 2 * (r / 2) * (2 * (M * R ^ (α : ℝ) * (ε * r) * (ε * r)) *
          (k₀ / 2) / (K * r) + K * r * (4 * Γ) / lam) := by gcongr
      _ = M * r ^ (α : ℝ) * (ε * r) ^ 2 * (k₀ * (3 * K) ^ (α : ℝ) / K) +
          4 * K * r ^ 2 * Γ / lam := by rw [h5]; field_simp
      _ ≤ M * r ^ (α : ℝ) * (ε * r) ^ 2 * (1 / 4) + 4 * K * r ^ 2 * Γ / lam := by gcongr
      _ = _ := by ring
  -- second differences at `x` and at `y`
  have hloc : ∀ p ∈ ball x R, closedBall p (2 * ε * r) ⊆ ball x R →
      |u (p + k + l) - u (p + k) - u (p + l) + u p - D p k l| ≤
        M * r ^ (α : ℝ) * (ε * r) ^ 2 / 8 := by
    intro p hp hsub
    have hmem : ∀ v, ‖v‖ ≤ 2 * ε * r → p + v ∈ closedBall p (2 * ε * r) := fun v hv => by
      rwa [mem_closedBall_iff_norm, add_sub_cancel_left]
    have h1 := abs_second_difference_sub_le isOpen_ball hu (convex_closedBall p (2 * ε * r)) hsub
      (hsymm p hp) (σ := M * (2 * ε * r) ^ (α : ℝ))
      (fun w hw => (hM w (hsub hw) p hp).trans ?_) (z := p) (k := k) (l := l)
      (mem_closedBall_self (by positivity)) (hmem k (by linarith)) (hmem l (by linarith))
      (by rw [add_assoc]; exact hmem _ ((norm_add_le k l).trans (by linarith)))
    · refine h1.trans ?_
      rw [hkn, hln, Real.mul_rpow (by positivity) hr0.le]
      calc M * ((2 * ε) ^ (α : ℝ) * r ^ (α : ℝ)) * (ε * r) * (ε * r) =
            M * r ^ (α : ℝ) * (ε * r) ^ 2 * (2 * (2 * ε) ^ (α : ℝ)) / 2 := by ring
        _ ≤ M * r ^ (α : ℝ) * (ε * r) ^ 2 * (1 / 4) / 2 := by gcongr
        _ = _ := by ring
    · gcongr
      exact mem_closedBall_iff_norm.1 hw
  have hεr3 : 2 * ε * r ≤ r := by linarith
  have h1 := hloc x hxR fun z hz => mem_ball_iff_norm.2
    (by linarith [mem_closedBall_iff_norm.1 hz])
  have h2 := hloc y hyR fun z hz => mem_ball_iff_norm.2 (by
    have h3 := norm_add_le (z - y) (y - x)
    rw [sub_add_sub_cancel, norm_sub_rev y x, ← hr] at h3
    linarith [mem_closedBall_iff_norm.1 hz])
  have h3 : |(D x - D y) k l| ≤
      (ε * r) ^ 2 * (M * r ^ (α : ℝ) / 2 + 4 * K / (lam * ε ^ 2) * Γ) := by
    have h4 : (D x - D y) k l = (u (y + k + l) - u (y + k) - u (y + l) + u y - D y k l)
        - h x * 0 - (h y - h x) - h x := by
      simp only [hh, sub_apply]
      ring
    have h5 : |h x| ≤ M * r ^ (α : ℝ) * (ε * r) ^ 2 / 8 := h1
    have h6 : (ε * r) ^ 2 * (M * r ^ (α : ℝ) / 2 + 4 * K / (lam * ε ^ 2) * Γ) =
        M * r ^ (α : ℝ) * (ε * r) ^ 2 / 2 + 4 * K * r ^ 2 * Γ / lam := by
      field_simp
    have h7 := abs_le.1 hdiff
    have h8 := abs_le.1 h2
    have h9 := abs_le.1 h5
    rw [h4, h6]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : (D x - D y) k l = (ε * r) ^ 2 * (D x - D y) ξ ζ := by
    rw [hk, hl']
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h4, abs_mul, abs_of_nonneg (by positivity)] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- **The Schauder estimate on the whole space for constant coefficients.** If `D² u` is Hölder
continuous with some constant, and `a (D² u)` has the Hölder constant `N`, then `D² u` has the
Hölder constant `C N`, where `C` depends on the exponent `α`, on the constant of ellipticity `lam`
and on the bound `Lam` of the trace of `a`. -/
theorem exists_holderWith_fderiv_fderiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ (a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ), EllipticFunctional lam a →
      a (innerBilin E) ≤ Lam → ∀ (u : E → ℝ) (N : ℝ≥0), ContDiff ℝ 2 u →
      MemHolder α (fderiv ℝ (fderiv ℝ u)) →
      HolderWith N α (fun x => a (fderiv ℝ (fderiv ℝ u) x)) →
      HolderWith (C * N) α (fderiv ℝ (fderiv ℝ u)) := by
  obtain ⟨K, hK, C, hC, H⟩ := exists_norm_sub_le_half E hl Lam hα hα'
  have hK0 : 0 < K := by linarith
  refine ⟨⟨2 * (C * (3 * K) ^ (α : ℝ)), by positivity⟩, fun a ha hLam u N hu hmem hN => ?_⟩
  set M := nnHolderNorm α (fderiv ℝ (fderiv ℝ u)) with hM
  have hMh := hmem.holderWith
  rw [← hM] at hMh
  have hMh' := holderWith_iff_norm_sub_le.1 hMh
  have hN' := holderWith_iff_norm_sub_le.1 hN
  have key : HolderWith (M / 2 + ⟨C * (3 * K) ^ (α : ℝ), by positivity⟩ * N) α
      (fderiv ℝ (fderiv ℝ u)) := by
    refine holderWith_iff_norm_sub_le.2 fun x y => ?_
    have h1 := H a ha hLam u x y M (N * (3 * K * ‖x - y‖) ^ (α : ℝ)) hu.contDiffOn
      (fun z _ w _ => by simpa [dist_eq_norm] using hMh' z w) (fun z hz => ?_) M.2 (by positivity)
    · refine h1.trans (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), dist_eq_norm]
      push_cast
      change _ = ((M : ℝ) / 2 + C * (3 * K) ^ (α : ℝ) * N) * ‖x - y‖ ^ (α : ℝ)
      ring
    · rw [bilinFunctional_sub]
      refine (hN' z x).trans ?_
      gcongr
      exact (mem_ball.1 hz).le
  have h1 : M ≤ M / 2 + ⟨C * (3 * K) ^ (α : ℝ), by positivity⟩ * N := key.nnholderNorm_le
  refine hMh.mono ?_
  rw [← NNReal.coe_le_coe] at h1 ⊢
  push_cast at h1 ⊢
  change (M : ℝ) ≤ (M : ℝ) / 2 + C * (3 * K) ^ (α : ℝ) * N at h1
  change (M : ℝ) ≤ 2 * (C * (3 * K) ^ (α : ℝ)) * N
  linarith

/-! ### Examples -/

/-- A harmonic function on the whole space whose second derivative is Hölder continuous is a
quadratic polynomial: its second derivative is constant. -/
example {u : E → ℝ} (hα : 0 < α) (hα' : α < 1) (hu : ContDiff ℝ 2 u)
    (hmem : MemHolder α (fderiv ℝ (fderiv ℝ u)))
    (h0 : ∀ x, laplace E (fderiv ℝ (fderiv ℝ u) x) = 0) (x : E) :
    fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ u) 0 := by
  obtain ⟨C, hC⟩ := exists_holderWith_fderiv_fderiv E one_pos (Module.finrank ℝ E) hα hα'
  have h1 := hC _ ellipticFunctional_laplace laplace_innerBilin.le u 0 hu hmem
    (holderWith_iff_norm_sub_le.2 fun x y => by simp [h0])
  have h2 := holderWith_iff_norm_sub_le.1 h1 x 0
  simp only [mul_zero, NNReal.coe_zero, zero_mul] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

omit [FiniteDimensional ℝ E] in
/-- The second derivative of `x ↦ cos (ℓ x)` is `-cos (ℓ x) ℓ ⊗ ℓ`. -/
theorem fderiv_fderiv_cos_clm (ℓ : E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ fun x => Real.cos (ℓ x)) x = (-Real.cos (ℓ x)) • ℓ.smulRight ℓ := by
  have h := (hasFDerivAt_fderiv_comp (x := x) (φ := fun y => ℓ y) (φ' := fun _ => ℓ) (φ'' := 0)
    (g := Real.cos) (g' := fun s => -Real.sin s) (g'' := -Real.cos (ℓ x))
    (Eventually.of_forall fun y => ℓ.hasFDerivAt) (hasFDerivAt_const _ x)
    (Eventually.of_forall fun y => Real.hasDerivAt_cos _) (Real.hasDerivAt_sin _).fun_neg).fderiv
  rw [h]
  simp

/-- `|cos s - cos t| ≤ 2 |s - t| ^ α` for `α < 1`. -/
theorem abs_cos_sub_cos_le_rpow (hα' : α < 1) (s t : ℝ) :
    |Real.cos s - Real.cos t| ≤ 2 * |s - t| ^ (α : ℝ) := by
  have h0 : (0 : ℝ) ≤ |s - t| ^ (α : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total |s - t| 1 with h | h
  · have h1 : |Real.cos s - Real.cos t| ≤ |s - t| := Real.abs_cos_sub_cos_le s t
    have h2 : |s - t| ≤ |s - t| ^ (α : ℝ) := by
      rcases (abs_nonneg (s - t)).eq_or_lt with h3 | h3
      · rw [← h3]; positivity
      · simpa using Real.rpow_le_rpow_of_exponent_ge h3 h (show (α : ℝ) ≤ 1 from hα'.le)
    linarith
  · have h1 : 1 ≤ |s - t| ^ (α : ℝ) := Real.one_le_rpow h α.2
    have h2 : |Real.cos s - Real.cos t| ≤ 2 :=
      abs_le.2 ⟨by linarith [Real.neg_one_le_cos s, Real.cos_le_one t],
        by linarith [Real.cos_le_one s, Real.neg_one_le_cos t]⟩
    linarith

/-- The estimate for `u x = cos (ℓ x)`, `‖ℓ‖ = 1`, where `Δ u = -u` has the Hölder constant `2`. The
values of `D² u` at `0` and at a point `p` with `ℓ p = π`, `‖p‖ = π` differ by `2`, the norm of
`2 ℓ ⊗ ℓ`; so the constant in the theorem is at least `π ^ (-α)`. -/
example (hα : 0 < α) (hα' : α < 1) {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ = 1) {p : E} (hp : ‖p‖ = π)
    (hℓp : ℓ p = π) : ∃ C : ℝ≥0,
      ‖fderiv ℝ (fderiv ℝ fun x => Real.cos (ℓ x)) p -
        fderiv ℝ (fderiv ℝ fun x => Real.cos (ℓ x)) 0‖ = 2 ∧ (2 : ℝ) ≤ C * 2 * π ^ (α : ℝ) := by
  obtain ⟨C, hC⟩ := exists_holderWith_fderiv_fderiv E one_pos (Module.finrank ℝ E) hα hα'
  have hsub : ∀ s t : ℝ, ‖s • ℓ.smulRight ℓ - t • ℓ.smulRight ℓ‖ = |s - t| := fun s t => by
    have h1 : s • ℓ.smulRight ℓ - t • ℓ.smulRight ℓ = ((s - t) • ℓ).smulRight ℓ := by
      ext v w
      simp [sub_mul, mul_assoc]
    rw [h1, ContinuousLinearMap.norm_smulRight_apply, norm_smul, hℓ, mul_one, mul_one,
      Real.norm_eq_abs]
  have hle : ∀ x y : E, |Real.cos (ℓ x) - Real.cos (ℓ y)| ≤ 2 * dist x y ^ (α : ℝ) := fun x y => by
    refine (abs_cos_sub_cos_le_rpow hα' _ _).trans ?_
    have h1 := ℓ.le_opNorm (x - y)
    rw [hℓ, one_mul, map_sub, Real.norm_eq_abs, ← dist_eq_norm] at h1
    gcongr
  have hD : HolderWith 2 α (fderiv ℝ (fderiv ℝ fun x => Real.cos (ℓ x))) :=
    holderWith_iff_norm_sub_le.2 fun x y => by
      rw [fderiv_fderiv_cos_clm, fderiv_fderiv_cos_clm, hsub, neg_sub_neg, abs_sub_comm]
      exact hle x y
  have h1 := hC _ ellipticFunctional_laplace laplace_innerBilin.le (fun x => Real.cos (ℓ x)) 2
    (Real.contDiff_cos.comp ℓ.contDiff) hD.memHolder (holderWith_iff_norm_sub_le.2 fun x y => by
      rw [fderiv_fderiv_cos_clm, fderiv_fderiv_cos_clm, map_smul, map_smul, laplace_smulRight, hℓ]
      simp only [one_pow, smul_eq_mul, mul_one, Real.norm_eq_abs, neg_sub_neg]
      rw [abs_sub_comm]
      exact hle x y)
  have h2 := holderWith_iff_norm_sub_le.1 h1 p 0
  have h3 : ‖fderiv ℝ (fderiv ℝ fun x => Real.cos (ℓ x)) p -
      fderiv ℝ (fderiv ℝ fun x => Real.cos (ℓ x)) 0‖ = 2 := by
    rw [fderiv_fderiv_cos_clm, fderiv_fderiv_cos_clm, hsub, hℓp, map_zero, Real.cos_pi,
      Real.cos_zero]
    norm_num
  refine ⟨C, h3, ?_⟩
  rw [h3, dist_zero_right, hp] at h2
  simpa using h2

end EllipticFunctional
