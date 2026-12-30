/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Operator
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gradient estimates for operators with constant coefficients

An estimate for symmetric differences `h (m + t e) - h (m - t e)`, by the maximum principle for the
function `(x, t) ↦ h (x + t e) - h (x - t e)`. No representation formula, no mean value property and
no measure theory is used.

## Main results

* `EllipticFunctional.abs_sub_le`:
  `|h (m + t e) - h (m - t e)| ≤ 2 t (2 S (1 + τ) / T + T G / lam)`, if `|h| ≤ S` and
  `|a (D² h)| ≤ G` in the ball of radius `2 T` about `m`; here `τ = a I / lam`.
* `EllipticFunctional.norm_fderiv_le`: the gradient estimate at `m` with the same right side.
* `EllipticFunctional.liouville`: **Liouville's theorem**: a solution of `a (D² h) = 0` on the whole
  space with `h x = o(‖x‖)` is constant.

## References

* [A. Brandt, *Interior estimates for second-order elliptic differential (or finite-difference)
  equations via the maximum principle*], for the method.
-/

open Filter Set Metric
open scoped Topology InnerProductSpace

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative of a translate. -/
theorem fderiv_fderiv_comp_add_right (h : E → ℝ) (c x : E) :
    fderiv ℝ (fderiv ℝ fun y => h (y + c)) x = fderiv ℝ (fderiv ℝ h) (x + c) := by
  have h1 : fderiv ℝ (fun y => h (y + c)) = fun y => fderiv ℝ h (y + c) :=
    funext fun y => fderiv_comp_add_right c
  rw [h1, fderiv_comp_add_right]

/-- The first and second derivative of `t ↦ h (x + t • e)`. -/
theorem ContDiffAt.hasDerivAt_comp_add_smul {h : E → ℝ} {x e : E} {t : ℝ}
    (hh : ContDiffAt ℝ 2 h (x + t • e)) :
    (∀ᶠ s in 𝓝 t, HasDerivAt (fun s : ℝ => h (x + s • e)) (fderiv ℝ h (x + s • e) e) s) ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ h (x + s • e) e)
        (fderiv ℝ (fderiv ℝ h) (x + t • e) e e) t := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun s : ℝ => x + s • e) (𝓝 t) (𝓝 (x + t • e)) := (hl t).continuousAt.tendsto
    exact (h1.eventually hh.eventually_differentiableAt).mono fun s hs =>
      hs.hasFDerivAt.comp_hasDerivAt s (hl s)
  · have h1 := hh.differentiableAt_fderiv.hasFDerivAt.comp_hasDerivAt t (hl t)
    exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt t h1)

end Translation

namespace EllipticFunctional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ} {lam : ℝ}

/-- The estimate for symmetric differences in one direction, with a function that is `C²` near the
closed ball. -/
private theorem sub_le_aux (ha : EllipticFunctional lam a) (hl : 0 < lam) {h : E → ℝ} {m : E}
    {S G T : ℝ} (hT : 0 < T) (hS0 : 0 < S) (hG0 : 0 ≤ G)
    (hh : ∀ z ∈ closedBall m (2 * T), ContDiffAt ℝ 2 h z)
    (hS : ∀ z ∈ closedBall m (2 * T), |h z| ≤ S)
    (hG : ∀ z ∈ closedBall m (2 * T), |a (fderiv ℝ (fderiv ℝ h) z)| ≤ G) {e : E} (he : ‖e‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    h (m + t • e) - h (m - t • e) ≤
      2 * t * (2 * S * (1 + a (innerBilin E) / lam) / T + T * G / lam) := by
  have hprop := FiniteDimensional.proper_real E
  have haI : 0 ≤ a (innerBilin E) := (ha.mono hl.le).apply_innerBilin_nonneg
  set P := 2 * S / T ^ 2 + (G + 2 * S * a (innerBilin E) / T ^ 2) / lam with hP
  have hP0 : 0 < P := by positivity
  have hPT : 2 * S ≤ P * T ^ 2 := by
    have h1 : 2 * S / T ^ 2 * T ^ 2 = 2 * S := by field_simp
    have h2 : 0 ≤ (G + 2 * S * a (innerBilin E) / T ^ 2) / lam * T ^ 2 := by positivity
    rw [hP, add_mul]
    linarith
  -- the points `x ± t e` are in the ball
  have hmem : ∀ x ∈ closedBall m T, ∀ t ∈ Icc 0 T, x + t • e ∈ closedBall m (2 * T) ∧
      x - t • e ∈ closedBall m (2 * T) := by
    intro x hx t ht
    have h1 : ‖t • e‖ ≤ T := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.1]; exact ht.2
    have h2 : ‖x - m‖ ≤ T := mem_closedBall_iff_norm.1 hx
    rw [mem_closedBall_iff_norm, mem_closedBall_iff_norm]
    constructor
    · rw [show x + t • e - m = (x - m) + t • e by abel]
      linarith [norm_add_le (x - m) (t • e)]
    · rw [show x - t • e - m = (x - m) - t • e by abel]
      linarith [norm_sub_le (x - m) (t • e)]
  set F : E × ℝ → ℝ := fun p => h (p.1 + p.2 • e) - h (p.1 - p.2 • e)
    - (2 * S / T ^ 2 * ‖p.1 - m‖ ^ 2 + P * (p.2 * (2 * T - p.2))) with hF
  have hQ : IsCompact (closedBall m T ×ˢ Icc 0 T) := (isCompact_closedBall m T).prod isCompact_Icc
  have hhc : ContinuousOn h (closedBall m (2 * T)) := fun z hz =>
    (hh z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall m T ×ˢ Icc 0 T) := by
    have h1 : ContinuousOn (fun p : E × ℝ => h (p.1 + p.2 • e)) (closedBall m T ×ˢ Icc 0 T) :=
      hhc.comp (by fun_prop) fun p hp => (hmem p.1 hp.1 p.2 hp.2).1
    have h2 : ContinuousOn (fun p : E × ℝ => h (p.1 - p.2 • e)) (closedBall m T ×ˢ Icc 0 T) :=
      hhc.comp (by fun_prop) fun p hp => (hmem p.1 hp.1 p.2 hp.2).2
    exact (h1.sub h2).sub (by fun_prop)
  have hw : ∀ x ∈ closedBall m T, ∀ t ∈ Icc 0 T, h (x + t • e) - h (x - t • e) ≤ 2 * S := by
    intro x hx t ht
    have h1 := (abs_le.1 (hS _ (hmem x hx t ht).1)).2
    have h2 := (abs_le.1 (hS _ (hmem x hx t ht).2)).1
    linarith
  have key : ∀ p ∈ closedBall m T ×ˢ Icc 0 T, F p ≤ 0 := by
    by_contra! hneg
    obtain ⟨q, hq, hq0⟩ := hneg
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hmax⟩ := hQ.exists_isMaxOn ⟨q, hq⟩ hFc
    have hpos : 0 < F (x, t) := hq0.trans_le (hmax hq)
    have hx' : ‖x - m‖ ≤ T := mem_closedBall_iff_norm.1 hx
    have hwx := hw x hx t ht
    have hsq : 0 ≤ 2 * S / T ^ 2 * ‖x - m‖ ^ 2 := by positivity
    have hpt : 0 ≤ P * (t * (2 * T - t)) :=
      mul_nonneg hP0.le (mul_nonneg ht.1 (by linarith [ht.2]))
    change 0 < h (x + t • e) - h (x - t • e)
      - (2 * S / T ^ 2 * ‖x - m‖ ^ 2 + P * (t * (2 * T - t))) at hpos
    -- the maximum is attained at an inner point
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 fun h0 => ?_
      rw [← h0, zero_smul, add_zero, sub_zero, sub_self] at hpos
      rw [← h0] at hpt
      linarith
    have htT : t < T := by
      refine lt_of_le_of_ne ht.2 fun h0 => ?_
      have h1 : P * (t * (2 * T - t)) = P * T ^ 2 := by rw [h0]; ring
      linarith
    have hxT : ‖x - m‖ < T := by
      refine lt_of_le_of_ne hx' fun h0 => ?_
      have h1 : 2 * S / T ^ 2 * ‖x - m‖ ^ 2 = 2 * S := by rw [h0]; field_simp
      linarith
    have hy := hh _ (hmem x hx t ht).1
    have hz := hh _ (hmem x hx t ht).2
    set y := x + t • e with hydef
    set z := x - t • e with hzdef
    set B := fderiv ℝ (fderiv ℝ h) y - fderiv ℝ (fderiv ℝ h) z - (4 * S / T ^ 2) • innerBilin E
      with hB
    -- the test in the variable `x`
    have hBneg : ∀ v, B v v ≤ 0 := by
      have hu1 : ContDiffAt ℝ 2 (fun ξ => h (ξ + t • e)) x :=
        ContDiffAt.comp x (g := h) hy (contDiffAt_id.add contDiffAt_const)
      have hu2 : ContDiffAt ℝ 2 (fun ξ => h (ξ + -(t • e))) x :=
        ContDiffAt.comp x (g := h) (by rwa [← sub_eq_add_neg])
          (contDiffAt_id.add contDiffAt_const)
      have hn : ContDiffAt ℝ 2 (fun ξ => ‖ξ - m‖ ^ 2) x :=
        ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
      have hg := (hu1.sub hu2).sub (contDiffAt_const (c := 2 * S / T ^ 2) |>.mul hn)
      have hloc : IsLocalMax (fun ξ => h (ξ + t • e) - h (ξ + -(t • e))
          - 2 * S / T ^ 2 * ‖ξ - m‖ ^ 2) x := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hxT)] with ξ hξ
        have h1 : F (ξ, t) ≤ F (x, t) := hmax ⟨ball_subset_closedBall hξ, ht⟩
        simp only [hF, sub_eq_add_neg] at h1 ⊢
        linarith
      intro v
      have h1 := hloc.fderiv_fderiv_apply_nonpos hg.eventually_differentiableAt
        hg.differentiableAt_fderiv v
      have h2 : fderiv ℝ (fderiv ℝ fun ξ : E => ‖ξ - m‖ ^ 2) x = (2 : ℝ) • innerBilin E := by
        have : fderiv ℝ (fun ξ : E => ‖ξ - m‖ ^ 2) = fun ξ => (2 : ℝ) • innerBilin E (ξ - m) :=
          funext fun ξ => (SecondOrderOp.hasFDerivAt_norm_sub_sq m ξ).fderiv
        rw [this, (SecondOrderOp.hasFDerivAt_innerBilin_sub m x).fderiv]
      have h3 : fderiv ℝ (fderiv ℝ fun ξ => h (ξ + t • e) - h (ξ + -(t • e))
          - 2 * S / T ^ 2 * ‖ξ - m‖ ^ 2) x = B := by
        rw [(hu1.sub hu2).fderiv_fderiv_sub (contDiffAt_const.mul hn), hu1.fderiv_fderiv_sub hu2,
          hn.fderiv_fderiv_const_mul, h2, fderiv_fderiv_comp_add_right,
          fderiv_fderiv_comp_add_right, ← sub_eq_add_neg, smul_smul, hB]
        congr 2
        ring
      rwa [h3] at h1
    have hBsymm : ∀ v w, B v w = B w v := fun v w => by
      have h1 := fderiv_fderiv_symm hy.eventually_differentiableAt hy.differentiableAt_fderiv v w
      have h2 := fderiv_fderiv_symm hz.eventually_differentiableAt hz.differentiableAt_fderiv v w
      simp only [hB, sub_apply, smul_apply]
      rw [h1, h2, innerBilin_symm]
    -- the test in the variable `t`
    have hBe : B e e ≤ -(2 * P) - 4 * S / T ^ 2 := by
      obtain ⟨h1, h2⟩ := ContDiffAt.hasDerivAt_comp_add_smul (h := h) (x := x) (e := e) (t := t) hy
      have hz' : ContDiffAt ℝ 2 h (x + t • (-e)) := by rwa [smul_neg, ← sub_eq_add_neg]
      obtain ⟨h3, h4⟩ := ContDiffAt.hasDerivAt_comp_add_smul (h := h) hz'
      have h5 : ∀ s : ℝ, HasDerivAt (fun s => P * (s * (2 * T - s))) (P * (2 * T - 2 * s)) s :=
        fun s => by
          have := ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).const_sub (2 * T))).const_mul P
          refine this.congr_deriv ?_
          ring
      have h6 : HasDerivAt (fun s => P * (2 * T - 2 * s)) (-(2 * P)) t := by
        have := (((hasDerivAt_id' t).const_mul 2).const_sub (2 * T)).const_mul P
        refine this.congr_deriv ?_
        ring
      have hloc : IsLocalMax (fun s : ℝ => h (x + s • e) - h (x + s • (-e))
          - P * (s * (2 * T - s))) t := by
        filter_upwards [Ioo_mem_nhds ht0 htT] with s hs
        have h1 : F (x, s) ≤ F (x, t) := hmax ⟨hx, hs.1.le, hs.2.le⟩
        simp only [hF, smul_neg, sub_eq_add_neg] at h1 ⊢
        linarith
      have h7 := hloc.nonpos_of_hasDerivAt_of_hasDerivAt
        ((h1.and h3).mono fun s hs => (hs.1.fun_sub hs.2).fun_sub (h5 s))
        ((h2.fun_sub h4).fun_sub h6)
      have h8 : x + t • (-e) = z := by rw [smul_neg, ← sub_eq_add_neg]
      rw [h8] at h7
      simp only [map_neg, neg_apply, neg_neg] at h7
      have h9 : B e e = fderiv ℝ (fderiv ℝ h) y e e - fderiv ℝ (fderiv ℝ h) z e e
          - 4 * S / T ^ 2 := by
        simp only [hB, sub_apply, smul_apply, innerBilin_apply, real_inner_self_eq_norm_sq, he]
        simp
      rw [h9]
      linarith
    -- ellipticity gives a contradiction
    have h1 := ha B hBsymm hBneg e he.le
    have h2 : a B = a (fderiv ℝ (fderiv ℝ h) y) - a (fderiv ℝ (fderiv ℝ h) z)
        - 4 * S / T ^ 2 * a (innerBilin E) := by
      rw [hB, bilinFunctional_sub, bilinFunctional_sub, map_smul, smul_eq_mul]
    have h3 := (abs_le.1 (hG _ (hmem x hx t ht).1)).1
    have h4 := (abs_le.1 (hG _ (hmem x hx t ht).2)).2
    have h5 := mul_le_mul_of_nonneg_left hBe hl.le
    have h6 : lam * P = lam * (2 * S / T ^ 2) + (G + 2 * S * a (innerBilin E) / T ^ 2) := by
      rw [hP, mul_add]
      congr 1
      field_simp
    have h7 : 0 < lam * (S / T ^ 2) := by positivity
    have h8 : a B ≤ -2 * (lam * (2 * S / T ^ 2) + (G + 2 * S * a (innerBilin E) / T ^ 2))
        - lam * (4 * S / T ^ 2) := by
      rw [← h6]
      linarith
    rw [h2] at h8
    have h9 : 4 * S / T ^ 2 * a (innerBilin E) = 2 * (2 * S * a (innerBilin E) / T ^ 2) := by ring
    have h10 : lam * (4 * S / T ^ 2) = 4 * (lam * (S / T ^ 2)) := by ring
    have h11 : lam * (2 * S / T ^ 2) = 2 * (lam * (S / T ^ 2)) := by ring
    linarith
  have h1 := key (m, t) ⟨mem_closedBall_self hT.le, ht⟩
  simp only [hF, sub_self, norm_zero] at h1
  have h2 : P * (t * (2 * T - t)) ≤ P * (t * (2 * T)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [ht.1]) ht.1) hP0.le
  have h3 : P * (t * (2 * T)) =
      2 * t * (2 * S * (1 + a (innerBilin E) / lam) / T + T * G / lam) := by
    rw [hP]; field_simp; ring
  rw [← h3]
  linarith

/-- **Estimate for symmetric differences.** `h` is `C²` in the ball of radius `2 T` about `m`, with
`|h| ≤ S` and `|a (D² h)| ≤ G` there, `a` is elliptic with the constant `lam > 0`; `e` is a unit
vector and `0 ≤ t < T`. -/
theorem abs_sub_le (ha : EllipticFunctional lam a) (hl : 0 < lam) {h : E → ℝ} {m : E} {S G T : ℝ}
    (hh : ContDiffOn ℝ 2 h (ball m (2 * T))) (hS : ∀ z ∈ ball m (2 * T), |h z| ≤ S)
    (hG : ∀ z ∈ ball m (2 * T), |a (fderiv ℝ (fderiv ℝ h) z)| ≤ G) {e : E} (he : ‖e‖ = 1) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    |h (m + t • e) - h (m - t • e)| ≤
      2 * t * (2 * S * (1 + a (innerBilin E) / lam) / T + T * G / lam) := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hm : m ∈ ball m (2 * T) := mem_ball_self (by linarith)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG m hm)
  have haI : 0 ≤ a (innerBilin E) := (ha.mono hl.le).apply_innerBilin_nonneg
  -- it is enough to prove this for smaller `T'` and larger `S'`
  suffices H : ∀ e : E, ‖e‖ = 1 → h (m + t • e) - h (m - t • e) ≤
      2 * t * (2 * S * (1 + a (innerBilin E) / lam) / T + T * G / lam) by
    refine abs_le.2 ⟨?_, H e he⟩
    have h1 := H (-e) (by rwa [norm_neg])
    rw [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h1
    linarith
  intro e he
  have h1 : ∀ T' ∈ Ioo t T, ∀ S' > S, h (m + t • e) - h (m - t • e) ≤
      2 * t * (2 * S' * (1 + a (innerBilin E) / lam) / T' + T' * G / lam) := by
    intro T' hT' S' hS'
    have hsub : closedBall m (2 * T') ⊆ ball m (2 * T) :=
      closedBall_subset_ball (by linarith [hT'.2])
    exact ha.sub_le_aux hl (ht.1.trans_lt hT'.1)
      (((abs_nonneg _).trans (hS m hm)).trans_lt hS') hG0
      (fun z hz => hh.contDiffAt (isOpen_ball.mem_nhds (hsub hz)))
      (fun z hz => (hS z (hsub hz)).trans hS'.le) (fun z hz => hG z (hsub hz)) he
      ⟨ht.1, hT'.1.le⟩
  have h2 : ∀ T' ∈ Ioo t T, h (m + t • e) - h (m - t • e) ≤
      2 * t * (2 * S * (1 + a (innerBilin E) / lam) / T' + T' * G / lam) := by
    intro T' hT'
    have hc : Continuous fun S' : ℝ =>
        2 * t * (2 * S' * (1 + a (innerBilin E) / lam) / T' + T' * G / lam) := by fun_prop
    exact ge_of_tendsto (hc.continuousWithinAt (s := Ioi S) (x := S)).tendsto
      (eventually_nhdsWithin_of_forall fun S' hS' => h1 T' hT' S' hS')
  have hc : ContinuousAt (fun T' : ℝ =>
      2 * t * (2 * S * (1 + a (innerBilin E) / lam) / T' + T' * G / lam)) T := by
    fun_prop (disch := exact hT.ne')
  exact ge_of_tendsto (hc.continuousWithinAt (s := Iio T)).tendsto
    (Filter.mem_of_superset (Ioo_mem_nhdsLT ht.2) h2)

/-- **Gradient estimate** at the centre of a ball of radius `2 T`. -/
theorem norm_fderiv_le (ha : EllipticFunctional lam a) (hl : 0 < lam) {h : E → ℝ} {m : E}
    {S G T : ℝ} (hT : 0 < T) (hh : ContDiffOn ℝ 2 h (ball m (2 * T)))
    (hS : ∀ z ∈ ball m (2 * T), |h z| ≤ S)
    (hG : ∀ z ∈ ball m (2 * T), |a (fderiv ℝ (fderiv ℝ h) z)| ≤ G) :
    ‖fderiv ℝ h m‖ ≤ 2 * S * (1 + a (innerBilin E) / lam) / T + T * G / lam := by
  have hm : m ∈ ball m (2 * T) := mem_ball_self (by linarith)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG m hm)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS m hm)
  have haI : 0 ≤ a (innerBilin E) := (ha.mono hl.le).apply_innerBilin_nonneg
  set K := 2 * S * (1 + a (innerBilin E) / lam) / T + T * G / lam with hK
  have hK0 : 0 ≤ K := by positivity
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hK0 fun e he => ?_
  have hd : HasFDerivAt h (fderiv ℝ h m) m :=
    ((hh.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hl' : ∀ e : E, HasDerivAt (fun s : ℝ => h (m + s • e)) (fderiv ℝ h m e) 0 := fun e => by
    have h1 : HasDerivAt (fun s : ℝ => m + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add m
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) h1
  have h1 := (hl' e).fun_sub (hl' (-e))
  rw [map_neg, sub_neg_eq_add] at h1
  have h2 : ‖fderiv ℝ h m e + fderiv ℝ h m e‖ ≤ 2 * K := by
    refine h1.le_of_lip' (by positivity) ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hT) hT] with t ht
    have h3 : ‖t‖ ∈ Ico 0 T := ⟨norm_nonneg t, abs_lt.2 ht⟩
    have h4 := ha.abs_sub_le hl hh hS hG he h3
    simp only [zero_smul, add_zero, sub_self, sub_zero, smul_neg, ← sub_eq_add_neg]
    rw [Real.norm_eq_abs] at h4 ⊢
    calc |h (m + t • e) - h (m - t • e)| = |h (m + |t| • e) - h (m - |t| • e)| := by
          rcases abs_choice t with h5 | h5
          · rw [h5]
          · rw [h5, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg, abs_sub_comm]
      _ ≤ 2 * |t| * K := h4
      _ = 2 * K * ‖t‖ := by rw [Real.norm_eq_abs]; ring
  rw [← two_mul, norm_mul, Real.norm_of_nonneg zero_le_two] at h2
  linarith

/-- **Liouville's theorem.** A solution of `a (D² h) = 0` on the whole space which is small compared
with `‖x‖` far away is constant. -/
theorem liouville (ha : EllipticFunctional lam a) (hl : 0 < lam) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (h0 : ∀ x, a (fderiv ℝ (fderiv ℝ h) x) = 0)
    (hgr : ∀ ε > 0, ∃ R, ∀ x, R < ‖x‖ → |h x| ≤ ε * ‖x‖) (x y : E) : h x = h y := by
  have hprop := FiniteDimensional.proper_real E
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hh.differentiable (by simp)) (fun m => ?_) x y
  rw [← norm_le_zero_iff]
  have haI : 0 ≤ a (innerBilin E) := (ha.mono hl.le).apply_innerBilin_nonneg
  set k := 1 + a (innerBilin E) / lam with hk
  have hk0 : 0 < k := by positivity
  have key : ∀ ε > 0, ‖fderiv ℝ h m‖ ≤ 4 * k * ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hgr ε hε
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E) R).image hh.continuous.abs).bddAbove
    have h1 : ∀ T > 0, ‖fderiv ℝ h m‖ ≤ 2 * (|M| + ε * ‖m‖) * k / T + 4 * k * ε := by
      intro T hT
      refine (ha.norm_fderiv_le hl (S := |M| + ε * (‖m‖ + 2 * T)) (G := 0) hT hh.contDiffOn
        (fun z hz => ?_) (fun z _ => by simp [h0])).trans (le_of_eq ?_)
      · have h2 : ‖z‖ ≤ ‖m‖ + 2 * T := by
          have h3 : ‖z - m‖ < 2 * T := mem_ball_iff_norm.1 hz
          have h4 := norm_add_le m (z - m)
          rw [add_sub_cancel] at h4
          linarith
        rcases le_or_gt ‖z‖ R with h3 | h3
        · have h4 : |h z| ≤ M := hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h3))
          have h5 : 0 ≤ ε * (‖m‖ + 2 * T) := by positivity
          linarith [le_abs_self M]
        · have h4 := (hR z h3).trans (mul_le_mul_of_nonneg_left h2 hε.le)
          linarith [abs_nonneg M]
      · rw [← hk]; field_simp; ring
    have h2 : Tendsto (fun T : ℝ => 2 * (|M| + ε * ‖m‖) * k / T + 4 * k * ε) atTop
        (𝓝 (0 + 4 * k * ε)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at h2
    exact ge_of_tendsto h2 ((eventually_gt_atTop 0).mono h1)
  have hc : Continuous fun ε : ℝ => 4 * k * ε := by fun_prop
  have h1 := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  simp only [mul_zero] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall key)

/-! ### Examples -/

/-- A bounded harmonic function with `h 0 = 1` is the constant `1`. -/
example {h : E → ℝ} (hh : ContDiff ℝ 2 h) (h0 : ∀ x, laplace E (fderiv ℝ (fderiv ℝ h) x) = 0)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) (h1 : h 0 = 1) (x : E) : h x = 1 := by
  rw [← h1]
  refine ellipticFunctional_laplace.liouville one_pos hh h0
    (fun ε hε => ⟨M / ε, fun x hx => ?_⟩) x 0
  have h2 := (div_lt_iff₀ hε).1 hx
  linarith [hM x]

/-- The condition of growth in Liouville's theorem is sharp: a covector `ℓ` is harmonic and
satisfies `|ℓ x| ≤ ‖ℓ‖ ‖x‖`. -/
example (ℓ : E →L[ℝ] ℝ) (x : E) : laplace E (fderiv ℝ (fderiv ℝ ℓ) x) = 0 ∧ |ℓ x| ≤ ‖ℓ‖ * ‖x‖ := by
  have h1 : fderiv ℝ ℓ = fun _ => ℓ := funext fun x => ℓ.fderiv
  refine ⟨?_, ℓ.le_opNorm x⟩
  rw [h1, fderiv_const_apply, map_zero]

/-- The gradient estimate for a covector of norm `1` on the ball of radius `2`: the left side is
`1`, the right side is `4 (1 + n)`. -/
example (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ = 1) :
    ‖fderiv ℝ ℓ 0‖ = 1 ∧ ‖fderiv ℝ ℓ 0‖ ≤ 4 * (1 + Module.finrank ℝ E) := by
  have h1 : fderiv ℝ ℓ = fun _ => ℓ := funext fun x => ℓ.fderiv
  refine ⟨by rw [h1, hℓ], ?_⟩
  have h2 := ellipticFunctional_laplace.norm_fderiv_le (h := ℓ) (m := (0 : E)) (S := 2) (G := 0)
    one_pos one_pos ℓ.contDiff.contDiffOn (fun z hz => ?_) (fun z _ => ?_)
  · rw [laplace_innerBilin] at h2
    linarith
  · have h3 := ℓ.le_opNorm z
    rw [hℓ, one_mul] at h3
    have h4 : ‖z‖ < 2 * 1 := mem_ball_zero_iff.1 hz
    exact h3.trans (by linarith)
  · rw [h1, fderiv_const_apply, map_zero, abs_zero]

end EllipticFunctional
