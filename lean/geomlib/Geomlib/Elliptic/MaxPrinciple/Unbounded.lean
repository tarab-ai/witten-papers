/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.MaxPrinciple.Weak
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Maximum principles on unbounded sets

On an unbounded open set the maximum principle needs a condition on the growth of `u`. Each theorem
here is `SecondOrderOp.nonpos_of_supersolution` with an explicit positive supersolution which tends
to infinity.

## Main results

* `SecondOrderOp.nonpos_of_slab`: sets that lie in a slab `|ℓ| ≤ d`, `u = o(‖x‖)`.
* `SecondOrderOp.nonpos_of_halfSpace`: sets that lie in a half space, operators without a term of
  first order, `u = O((1 + ‖x‖) ^ s)` for some `s < 1`.
* `SecondOrderOp.nonpos_of_neg_zerothOrder`: arbitrary open sets, `c ≤ -c₀ < 0`, `u = o(‖x‖)`.
* `SecondOrderOp.abs_le_div`: a bounded function on the whole space satisfies
  `|u| ≤ sup |L u| / c₀`.
* `SecondOrderOp.nonpos_of_strip`: the principle of Phragmén and Lindelöf in a plane strip
  `|ℓ| ≤ d`, for `u = O(exp (θ |m|))` with `θ < π / (2 d)`.

The conditions cannot be dropped; the file has the examples `1 - exp (-x)` on a half line for an
operator with a term of first order, and `cosh m * cos ℓ` in the strip `|ℓ| ≤ π / 2`.
-/

open Filter Set Metric
open EllipticFunctional (innerBilin)
open scoped Topology InnerProductSpace Real

namespace SecondOrderOp

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (L : SecondOrderOp E)

/-- The maximum principle with a barrier: `Φ ≥ κ > 0`, `L Φ < 0` in `Ω`, and `u ≤ ε Φ` far away, for
every `ε > 0`. -/
theorem nonpos_of_barrier {Ω : Set E} (hΩ : IsOpen Ω)
    (ha : ∀ x ∈ Ω, EllipticFunctional 0 (L.a x)) {Φ u : E → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) {κ : ℝ} (hκ : 0 < κ)
    (hΦκ : ∀ x ∈ Ω, κ ≤ Φ x) (hLΦ : ∀ x ∈ Ω, L.app Φ x < 0)
    (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x) (hf : ∀ x ∈ frontier Ω, u x ≤ 0)
    (hR : ∀ ε > 0, ∃ R, ∀ x ∈ Ω, R < ‖x‖ → u x ≤ ε * Φ x) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  intro x hx
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · exact L.nonpos_of_supersolution hΩ ha hΦ hu (fun x hx => hκ.trans_le (hΦκ x hx))
      (fun x hx _ => (hLΦ x hx).le) hLu (fun x hx h => (hLΦ x hx).trans_le (hLu x hx h))
      (exists_compact_of_frontier hΩ huc hf hκ hΦκ hR) x hx
  · exact hf x hx

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : SecondOrderOp E)
  {lam Lam d : ℝ} {ℓ : E →L[ℝ] ℝ}

/-! ### Powers of `1 + ‖x‖ ^ 2` -/

/-- The function `(1 + ‖x‖ ^ 2) ^ p`. -/
noncomputable def growthBarrier (p : ℝ) (x : E) : ℝ := (1 + ‖x‖ ^ 2) ^ p

omit [InnerProductSpace ℝ E] in
theorem one_add_norm_sq_pos (x : E) : 0 < 1 + ‖x‖ ^ 2 := by positivity

omit [InnerProductSpace ℝ E] in
theorem growthBarrier_pos (p : ℝ) (x : E) : 0 < growthBarrier p x :=
  Real.rpow_pos_of_pos (one_add_norm_sq_pos x) p

theorem contDiff_growthBarrier (p : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (growthBarrier p : E → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x => (one_add_norm_sq_pos x).ne'

/-- For `0 ≤ p ≤ 1` the terms of second and first order of `(1 + ‖x‖ ^ 2) ^ p` are at most
`2 p (1 + ‖x‖ ^ 2) ^ (p - 1) (a I + ⟪x, b⟫)`, where `a I` is the trace of `a`. -/
theorem app_growthBarrier_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : E)
    (ha : EllipticFunctional 0 (L.a x)) :
    L.app (growthBarrier p) x ≤ 2 * p * (1 + ‖x‖ ^ 2) ^ (p - 1) *
      (L.a x (innerBilin E) + ⟪x, L.b x⟫_ℝ) + L.c x * growthBarrier p x := by
  have hd : ∀ s : ℝ, 0 < 1 + s → ∀ r : ℝ,
      HasDerivAt (fun s => (1 + s) ^ r) (r * (1 + s) ^ (r - 1)) s := fun s hs r => by
    have h := (Real.hasDerivAt_rpow_const (x := 1 + s) (p := r) (Or.inl hs.ne')).comp s
      ((hasDerivAt_id s).const_add 1)
    simpa [Function.comp_def] using h
  have hpos : ∀ y : E, 0 < 1 + ‖y - 0‖ ^ 2 := fun y => one_add_norm_sq_pos _
  have h := L.app_comp (x := x) (φ := fun y => ‖y - 0‖ ^ 2)
    (φ' := fun y => (2 : ℝ) • innerBilin E (y - 0)) (φ'' := (2 : ℝ) • innerBilin E)
    (g := fun s => (1 + s) ^ p) (g' := fun s => p * (1 + s) ^ (p - 1))
    (g'' := p * ((p - 1) * (1 + ‖x - 0‖ ^ 2) ^ (p - 1 - 1)))
    (Eventually.of_forall fun y => hasFDerivAt_norm_sub_sq 0 y) (hasFDerivAt_innerBilin_sub 0 x)
    (Eventually.of_forall fun y => hd _ (hpos y) p) ((hd _ (hpos x) (p - 1)).const_mul p)
  simp only [sub_zero] at h
  have h0 : L.app (growthBarrier p) x = L.app (fun y => (1 + ‖y‖ ^ 2) ^ p) x := rfl
  rw [h0, h]
  have h1 : p * ((p - 1) * (1 + ‖x‖ ^ 2) ^ (p - 1 - 1)) *
      L.a x (((2 : ℝ) • innerBilin E x).smulRight ((2 : ℝ) • innerBilin E x)) ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (ha.apply_smulRight_nonneg _)
    refine mul_nonpos_of_nonneg_of_nonpos hp (mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_)
    exact (Real.rpow_pos_of_pos (one_add_norm_sq_pos x) _).le
  have h2 : L.a x ((2 : ℝ) • innerBilin E) = 2 * L.a x (innerBilin E) := by
    rw [map_smul, smul_eq_mul]
  have h3 : ((2 : ℝ) • innerBilin E x) (L.b x) = 2 * ⟪x, L.b x⟫_ℝ := by simp
  rw [h2, h3]
  have h4 : (1 + ‖x‖ ^ 2) ^ p = growthBarrier p x := rfl
  rw [h4]
  linarith

/-- For `p = 1 / 2` the terms of second and first order are bounded. -/
theorem app_growthBarrier_half_le (x : E) (ha : EllipticFunctional 0 (L.a x))
    (hL : L.a x (innerBilin E) ≤ Lam) (hb : ‖L.b x‖ ≤ Lam) (hc : L.c x ≤ 0) :
    L.app (growthBarrier (1 / 2)) x ≤ 2 * Lam := by
  refine (L.app_growthBarrier_le (by norm_num) (by norm_num) x ha).trans ?_
  have h0 := one_add_norm_sq_pos x
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans hb
  set r := (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2 - 1) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖])
    (by norm_num)
  have hr2 : r * ‖x‖ ≤ 1 := by
    have h1 : r = (√(1 + ‖x‖ ^ 2))⁻¹ := by
      rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le]
      norm_num
    rw [h1, inv_mul_le_iff₀ (Real.sqrt_pos.2 h0), mul_one]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h2 : ⟪x, L.b x⟫_ℝ ≤ ‖x‖ * Lam :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have h3 := mul_nonpos_of_nonpos_of_nonneg hc (growthBarrier_pos (1 / 2) x).le
  have h4 : r * L.a x (innerBilin E) ≤ 1 * Lam :=
    mul_le_mul hr1 hL ha.apply_innerBilin_nonneg zero_le_one
  have h5 : r * ⟪x, L.b x⟫_ℝ ≤ 1 * Lam := by
    calc r * ⟪x, L.b x⟫_ℝ ≤ r * (‖x‖ * Lam) := mul_le_mul_of_nonneg_left h2 hr0.le
      _ = r * ‖x‖ * Lam := by ring
      _ ≤ 1 * Lam := mul_le_mul_of_nonneg_right hr2 hLam
  linarith

omit [InnerProductSpace ℝ E] in
theorem norm_le_growthBarrier_half (x : E) : ‖x‖ ≤ growthBarrier (1 / 2) x := by
  unfold growthBarrier
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by linarith)

variable [FiniteDimensional ℝ E] {Ω : Set E} {u v : E → ℝ}

/-! ### Slabs -/

/-- **Maximum principle in a slab.** `Ω` is an open subset of `{|ℓ| ≤ d}`, `‖ℓ‖ = 1`; `a` is
elliptic with a constant `lam > 0`, the trace of `a` and `b` are bounded, `c ≤ 0`. If `L u ≥ 0`
where `u > 0`, `u ≤ 0` on the frontier and `u ≤ ε ‖x‖` far away, for every `ε > 0`, then
`u ≤ 0`. -/
theorem nonpos_of_slab (hΩ : IsOpen Ω) (hl : 0 < lam) (hℓ : ‖ℓ‖ = 1) (hd : ∀ x ∈ Ω, |ℓ x| ≤ d)
    (ha : ∀ x ∈ Ω, EllipticFunctional lam (L.a x)) (hL : ∀ x ∈ Ω, L.a x (innerBilin E) ≤ Lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ Lam) (hc : ∀ x ∈ Ω, L.c x ≤ 0) (hu : ContDiffOn ℝ 2 u Ω)
    (huc : ContinuousOn u (closure Ω)) (hf : ∀ x ∈ frontier Ω, u x ≤ 0)
    (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x)
    (hR : ∀ ε > 0, ∃ R, ∀ x ∈ Ω, R < ‖x‖ → u x ≤ ε * ‖x‖) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  have hprop := FiniteDimensional.proper_real E
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (hb z hz)
  set γ := (Lam + lam) / lam with hγ
  have hγ0 : 0 < γ := by positivity
  set κ := (Lam + lam) * Real.exp (-(γ * d)) with hκ
  have hκ0 : 0 < κ := by positivity
  set M := (2 * Lam + 1) / κ with hM
  have hM0 : 0 < M := by positivity
  have hS1 : ∀ x ∈ Ω, 1 ≤ slabBarrier γ d ℓ x := fun x hx => one_le_slabBarrier hγ0.le (hd x hx)
  have hSC : ContDiff ℝ 2 fun x => M * slabBarrier γ d ℓ x :=
    contDiff_const.mul (contDiff_slabBarrier γ d ℓ)
  have hG : ContDiff ℝ 2 (growthBarrier (1 / 2) : E → ℝ) := contDiff_growthBarrier _
  refine L.nonpos_of_barrier hΩ (fun x hx => (ha x hx).mono hl.le)
    (Φ := fun x => M * slabBarrier γ d ℓ x + growthBarrier (1 / 2) x) (hSC.add hG).contDiffOn hu
    huc hM0 (fun x hx => ?_) (fun x hx => ?_) hLu hf fun ε hε => ?_
  · have h1 := growthBarrier_pos (1 / 2) x
    have h2 := le_mul_of_one_le_right hM0.le (hS1 x hx)
    linarith
  · rw [L.app_add hSC.contDiffAt hG.contDiffAt,
      L.app_const_mul (contDiff_slabBarrier γ d ℓ).contDiffAt]
    have h1 := L.app_growthBarrier_half_le x ((ha x hx).mono hl.le) (hL x hx) (hb x hx) (hc x hx)
    have h2 := mul_le_mul_of_nonneg_left
      (L.app_slabBarrier_le hl hℓ (hd x hx) (ha x hx) (hb x hx) (hc x hx)) hM0.le
    rw [← hγ, ← hκ] at h2
    have h3 : M * -κ = -(2 * Lam + 1) := by rw [hM]; field_simp
    linarith
  · obtain ⟨R, hR⟩ := hR ε hε
    refine ⟨R, fun x hx h => (hR x hx h).trans (mul_le_mul_of_nonneg_left ?_ hε.le)⟩
    have h1 := norm_le_growthBarrier_half x
    have h2 := mul_nonneg hM0.le (zero_le_one.trans (hS1 x hx))
    linarith

/-! ### Operators with a negative term of order zero -/

/-- **Maximum principle for `c ≤ -c₀ < 0`**, on any open set, for functions with `u ≤ ε ‖x‖` far
away, for every `ε > 0`. -/
theorem nonpos_of_neg_zerothOrder (hΩ : IsOpen Ω) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (ha : ∀ x ∈ Ω, EllipticFunctional 0 (L.a x)) (hL : ∀ x ∈ Ω, L.a x (innerBilin E) ≤ Lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ Lam) (hc : ∀ x ∈ Ω, L.c x ≤ -c₀) (hu : ContDiffOn ℝ 2 u Ω)
    (huc : ContinuousOn u (closure Ω)) (hf : ∀ x ∈ frontier Ω, u x ≤ 0)
    (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x)
    (hR : ∀ ε > 0, ∃ R, ∀ x ∈ Ω, R < ‖x‖ → u x ≤ ε * ‖x‖) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  have hprop := FiniteDimensional.proper_real E
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (hb z hz)
  set M := (2 * Lam + 1) / c₀ with hM
  have hM0 : 0 < M := by positivity
  have hG : ContDiff ℝ 2 (growthBarrier (1 / 2) : E → ℝ) := contDiff_growthBarrier _
  refine L.nonpos_of_barrier hΩ ha (Φ := fun x => M + growthBarrier (1 / 2) x)
    (contDiff_const.add hG).contDiffOn hu huc hM0
    (fun x _ => by linarith [growthBarrier_pos (1 / 2) x]) (fun x hx => ?_) hLu hf fun ε hε => ?_
  · rw [L.app_add contDiffAt_const hG.contDiffAt, app_const]
    have h1 := L.app_growthBarrier_half_le x (ha x hx) (hL x hx) (hb x hx)
      ((hc x hx).trans (by linarith))
    have h2 := mul_le_mul_of_nonneg_right (hc x hx) hM0.le
    have h3 : -c₀ * M = -(2 * Lam + 1) := by rw [hM]; field_simp
    linarith
  · obtain ⟨R, hR⟩ := hR ε hε
    refine ⟨R, fun x hx h => (hR x hx h).trans (mul_le_mul_of_nonneg_left ?_ hε.le)⟩
    linarith [norm_le_growthBarrier_half x]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A function that is bounded above satisfies the condition of growth. -/
theorem exists_forall_le_mul_norm_of_le {M : ℝ} (hM : ∀ x ∈ Ω, u x ≤ M) :
    ∀ ε > 0, ∃ R, ∀ x ∈ Ω, R < ‖x‖ → u x ≤ ε * ‖x‖ := fun ε hε =>
  ⟨M / ε, fun x hx h => (hM x hx).trans (by rw [mul_comm]; exact ((div_lt_iff₀ hε).1 h).le)⟩

section WholeSpace

variable {c₀ : ℝ} (hc₀ : 0 < c₀) (ha : ∀ x, EllipticFunctional 0 (L.a x))
  (hL : ∀ x, L.a x (innerBilin E) ≤ Lam) (hb : ∀ x, ‖L.b x‖ ≤ Lam) (hc : ∀ x, L.c x ≤ -c₀)

include hc₀ ha hL hb hc

/-- **Comparison on the whole space** for `c ≤ -c₀ < 0`: if `L v ≤ L u` where `u > v`, and `u - v`
is bounded above, then `u ≤ v`. -/
theorem le_of_app_le_of_bddAbove (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) {M : ℝ}
    (hM : ∀ x, u x - v x ≤ M) (hLuv : ∀ x, v x < u x → L.app v x ≤ L.app u x) (x : E) :
    u x ≤ v x := by
  refine sub_nonpos.1 (L.nonpos_of_neg_zerothOrder (u := fun x => u x - v x) isOpen_univ hc₀
    (fun x _ => ha x) (fun x _ => hL x) (fun x _ => hb x) (fun x _ => hc x)
    (hu.sub hv).contDiffOn (hu.sub hv).continuous.continuousOn (by simp) (fun y _ hy => ?_)
    (exists_forall_le_mul_norm_of_le fun x _ => hM x) x (by simp))
  rw [L.app_sub hu.contDiffAt hv.contDiffAt]
  exact sub_nonneg.2 (hLuv y (sub_pos.1 hy))

/-- **The bound on the whole space**: for `c ≤ -c₀ < 0` and bounded `u`, `|u| ≤ sup |L u| / c₀`. -/
theorem abs_le_div (hu : ContDiff ℝ 2 u) {M F : ℝ} (hM : ∀ x, |u x| ≤ M)
    (hF : ∀ x, |L.app u x| ≤ F) (x : E) : |u x| ≤ F / c₀ := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF x)
  have h : ∀ w : E → ℝ, ContDiff ℝ 2 w → (∀ x, w x ≤ M) → (∀ x, -F ≤ L.app w x) →
      w x ≤ F / c₀ := by
    intro w hw hwM hwF
    refine L.le_of_app_le_of_bddAbove hc₀ ha hL hb hc hw contDiff_const (M := M)
      (fun y => ?_) (fun y _ => ?_) x
    · have := div_nonneg hF0 hc₀.le
      linarith [hwM y]
    · rw [app_const]
      have h1 := mul_le_mul_of_nonneg_right (hc y) (div_nonneg hF0 hc₀.le)
      have h2 : -c₀ * (F / c₀) = -F := by field_simp
      linarith [hwF y]
  refine abs_le.2 ⟨?_, h u hu (fun y => (abs_le.1 (hM y)).2) fun y => (abs_le.1 (hF y)).1⟩
  have := h (fun y => -u y) hu.neg (fun y => by linarith [(abs_le.1 (hM y)).1])
    (fun y => by rw [app_neg]; linarith [(abs_le.1 (hF y)).2])
  linarith

end WholeSpace

/-! ### Half spaces -/

/-- The terms of second order of `(1 + ℓ) ^ σ` for `0 ≤ σ ≤ 1`, `b = 0`. -/
theorem app_one_add_rpow_le {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hℓ : ‖ℓ‖ = 1) {x : E}
    (hx : 0 < ℓ x) (ha : EllipticFunctional lam (L.a x)) (hb : L.b x = 0) (hc : L.c x ≤ 0) :
    L.app (fun y => (1 + ℓ y) ^ σ) x ≤ -(σ * (1 - σ) * lam * (1 + ℓ x) ^ (σ - 2)) := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  have hd : ∀ s : ℝ, 0 < 1 + s → ∀ r : ℝ,
      HasDerivAt (fun s => (1 + s) ^ r) (r * (1 + s) ^ (r - 1)) s := fun s hs r => by
    have h := (Real.hasDerivAt_rpow_const (x := 1 + s) (p := r) (Or.inl hs.ne')).comp s
      ((hasDerivAt_id s).const_add 1)
    simpa [Function.comp_def] using h
  have hev : ∀ᶠ y in 𝓝 x, 0 < 1 + ℓ y :=
    (continuous_const.add ℓ.continuous).continuousAt.eventually
      (lt_mem_nhds (show 0 < 1 + ℓ x by linarith))
  have h := L.app_comp (x := x) (φ := fun y => ℓ y) (φ' := fun _ => ℓ) (φ'' := 0)
    (g := fun s => (1 + s) ^ σ) (g' := fun s => σ * (1 + s) ^ (σ - 1))
    (g'' := σ * ((σ - 1) * (1 + ℓ x) ^ (σ - 1 - 1)))
    (Eventually.of_forall fun y => ℓ.hasFDerivAt) (hasFDerivAt_const _ x)
    (hev.mono fun y hy => hd _ hy σ) ((hd _ (by linarith) (σ - 1)).const_mul σ)
  rw [h, hb, map_zero, map_zero, show σ - 1 - 1 = σ - 2 by ring]
  have h0 : 0 < 1 + ℓ x := by linarith
  have h1 : 0 ≤ (1 + ℓ x) ^ (σ - 2) := (Real.rpow_pos_of_pos h0 _).le
  have h2 : L.c x * (1 + ℓ x) ^ σ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_pos_of_pos h0 _).le
  have h3 : lam ≤ L.a x (ℓ.smulRight ℓ) := by simpa [hℓ] using ha.mul_norm_sq_le_apply_smulRight ℓ
  have h4 : σ * (1 - σ) * (1 + ℓ x) ^ (σ - 2) * lam ≤
      σ * (1 - σ) * (1 + ℓ x) ^ (σ - 2) * L.a x (ℓ.smulRight ℓ) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hσ (by linarith)) h1)
  linarith

/-- **Maximum principle in a half space.** `Ω` is an open subset of `{ℓ > 0}`, `‖ℓ‖ = 1`; `a` is
elliptic with a constant `lam > 0` and bounded trace, there is no term of first order, and `c ≤ 0`.
If `L u ≥ 0` where `u > 0`, `u ≤ 0` on the frontier, and `u ≤ C (1 + ‖x‖) ^ s` for some `s < 1`,
then `u ≤ 0`. -/
theorem nonpos_of_halfSpace (hΩ : IsOpen Ω) (hl : 0 < lam) (hℓ : ‖ℓ‖ = 1)
    (hpos : ∀ x ∈ Ω, 0 < ℓ x) (ha : ∀ x ∈ Ω, EllipticFunctional lam (L.a x))
    (hL : ∀ x ∈ Ω, L.a x (innerBilin E) ≤ Lam)
    (hb : ∀ x ∈ Ω, L.b x = 0) (hc : ∀ x ∈ Ω, L.c x ≤ 0) (hu : ContDiffOn ℝ 2 u Ω)
    (huc : ContinuousOn u (closure Ω)) (hf : ∀ x ∈ frontier Ω, u x ≤ 0)
    (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x) {C s : ℝ} (hs : s < 1)
    (hgr : ∀ x ∈ Ω, u x ≤ C * (1 + ‖x‖) ^ s) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  have hprop := FiniteDimensional.proper_real E
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ, max s 0 < σ ∧ σ < 1 := exists_between (max_lt hs one_pos)
  have hσs : s < σ := (le_max_left _ _).trans_lt hσ1
  have hσ0 : 0 < σ := (le_max_right _ _).trans_lt hσ1
  have h1σ : 0 < 1 - σ := by linarith
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hLam : 0 ≤ Lam := (ha z hz).apply_innerBilin_nonneg.trans (hL z hz)
  set κ : ℝ := 2 ^ ((σ - 2) / 2) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos two_pos _
  set M := Lam / (κ * (lam * (1 - σ))) + 1 with hM
  have hM0 : 0 < M := by positivity
  have hG : ContDiff ℝ 2 (growthBarrier (σ / 2) : E → ℝ) := contDiff_growthBarrier _
  have hP : ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y => (1 + ℓ y) ^ σ) x := fun x hx =>
    (contDiffAt_const.add ℓ.contDiff.contDiffAt).rpow_const_of_ne
      (by have := hpos x hx; positivity)
  refine L.nonpos_of_barrier hΩ (fun x hx => (ha x hx).mono hl.le)
    (Φ := fun x => M * (1 + ℓ x) ^ σ + growthBarrier (σ / 2) x)
    (fun x hx => ((contDiffAt_const.mul (hP x hx)).add hG.contDiffAt).contDiffWithinAt) hu huc hM0
    (fun x hx => ?_) (fun x hx => ?_) hLu hf fun ε hε => ?_
  · have h1 := growthBarrier_pos (σ / 2) x
    have h2 : 1 ≤ (1 + ℓ x) ^ σ := Real.one_le_rpow (by linarith [hpos x hx]) hσ0.le
    have h3 := le_mul_of_one_le_right hM0.le h2
    linarith
  · rw [L.app_add (contDiffAt_const.mul (hP x hx)) hG.contDiffAt, L.app_const_mul (hP x hx)]
    have hx0 := hpos x hx
    have hN := one_add_norm_sq_pos x
    have h1 := L.app_growthBarrier_le (p := σ / 2) (by linarith) (by linarith) x
      ((ha x hx).mono hl.le)
    rw [hb x hx, inner_zero_right, add_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (L.app_one_add_rpow_le hσ0.le hσ2.le hℓ hx0 (ha x hx) (hb x hx) (hc x hx)) hM0.le
    have h3 := mul_nonpos_of_nonpos_of_nonneg (hc x hx) (growthBarrier_pos (σ / 2) x).le
    set q := (1 + ‖x‖ ^ 2) ^ (σ / 2 - 1) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hN _
    have h4 : κ * q ≤ (1 + ℓ x) ^ (σ - 2) := by
      have h5 : ℓ x ≤ ‖x‖ := by
        have := (le_abs_self _).trans (ℓ.le_opNorm x)
        rwa [hℓ, one_mul] at this
      have h6 : (1 + ℓ x) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
      have h7 : (1 + ℓ x) ^ (σ - 2) = ((1 + ℓ x) ^ 2) ^ ((σ - 2) / 2) := by
        rw [← Real.rpow_natCast_mul (by linarith)]
        congr 1
        push_cast
        ring
      have h8 : κ * q = (2 * (1 + ‖x‖ ^ 2)) ^ ((σ - 2) / 2) := by
        rw [Real.mul_rpow two_pos.le hN.le, hq, show σ / 2 - 1 = (σ - 2) / 2 by ring]
      rw [h7, h8]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h6 (by linarith)
    have h9 : 2 * (σ / 2) * q * L.a x (innerBilin E) ≤ σ * q * Lam := by
      rw [show 2 * (σ / 2) = σ by ring]
      exact mul_le_mul_of_nonneg_left (hL x hx) (by positivity)
    have h10 : σ * (1 - σ) * lam * (κ * q) ≤ σ * (1 - σ) * lam * (1 + ℓ x) ^ (σ - 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h11 : M * (σ * (1 - σ) * lam * (κ * q)) =
        σ * q * Lam + σ * (1 - σ) * lam * (κ * q) := by
      rw [hM]; field_simp
    have h12 : 0 < σ * (1 - σ) * lam * (κ * q) := by positivity
    have h13 := mul_le_mul_of_nonneg_left h10 hM0.le
    linarith
  · -- `(1 + r) ^ s` is small compared with `(1 + r) ^ σ`
    have hlim := (tendsto_rpow_neg_atTop (y := σ - s) (by linarith)).const_mul (|C| * 2 ^ (σ / 2))
    rw [mul_zero] at hlim
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨R, fun x hx hxR => (hgr x hx).trans ?_⟩
    have h0 : 0 < 1 + ‖x‖ := by positivity
    have h1 := (hR (1 + ‖x‖) (by linarith)).le
    have h2 : (1 + ‖x‖) ^ σ ≤ 2 ^ (σ / 2) * growthBarrier (σ / 2) x := by
      have h3 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
      have h4 : (1 + ‖x‖) ^ σ = ((1 + ‖x‖) ^ 2) ^ (σ / 2) := by
        rw [← Real.rpow_natCast_mul h0.le]
        congr 1
        push_cast
        ring
      unfold growthBarrier
      rw [h4, ← Real.mul_rpow two_pos.le (one_add_norm_sq_pos x).le]
      exact Real.rpow_le_rpow (by positivity) h3 (by linarith)
    have h5 : (1 + ‖x‖) ^ s = (1 + ‖x‖) ^ σ * (1 + ‖x‖) ^ (-(σ - s)) := by
      rw [← Real.rpow_add h0]; congr 1; ring
    have h6 : 0 < (1 + ‖x‖) ^ (-(σ - s)) := Real.rpow_pos_of_pos h0 _
    have h7 := growthBarrier_pos (σ / 2) x
    have h8 : 0 ≤ M * (1 + ℓ x) ^ σ :=
      mul_nonneg hM0.le (Real.rpow_pos_of_pos (by linarith [hpos x hx]) _).le
    calc C * (1 + ‖x‖) ^ s ≤ |C| * (1 + ‖x‖) ^ s :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_pos_of_pos h0 _).le
      _ = |C| * ((1 + ‖x‖) ^ σ * (1 + ‖x‖) ^ (-(σ - s))) := by rw [h5]
      _ ≤ |C| * (2 ^ (σ / 2) * growthBarrier (σ / 2) x * (1 + ‖x‖) ^ (-(σ - s))) := by gcongr
      _ = |C| * 2 ^ (σ / 2) * (1 + ‖x‖) ^ (-(σ - s)) * growthBarrier (σ / 2) x := by ring
      _ ≤ ε * growthBarrier (σ / 2) x := mul_le_mul_of_nonneg_right h1 h7.le
      _ ≤ ε * (M * (1 + ℓ x) ^ σ + growthBarrier (σ / 2) x) := by gcongr; linarith

/-! ### Strips in the plane: the principle of Phragmén and Lindelöf -/

section Strip

variable (e : OrthonormalBasis (Fin 2) ℝ E)

/-- The product `cosh (θ m) cos (η ℓ)` in the plane, where `ℓ`, `m` are the coordinates in an
orthonormal basis. -/
noncomputable def stripBarrier (θ η : ℝ) (x : E) : ℝ :=
  Real.cosh (θ * ⟪e 1, x⟫_ℝ) * Real.cos (η * ⟪e 0, x⟫_ℝ)

omit [FiniteDimensional ℝ E] in
theorem contDiff_stripBarrier (θ η : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (stripBarrier e θ η) :=
  (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)))

/-- `Δ (cosh (θ m) cos (η ℓ)) = (θ² - η²) cosh (θ m) cos (η ℓ)`. -/
theorem laplacian_app_stripBarrier (θ η : ℝ) (x : E) :
    (laplacian E).app (stripBarrier e θ η) x = (θ ^ 2 - η ^ 2) * stripBarrier e θ η x := by
  have hm : ∀ θ' s : ℝ, HasDerivAt (fun s => θ' * s) θ' s := fun θ' s => by
    simpa using (hasDerivAt_id s).const_mul θ'
  have hcosh : ∀ s : ℝ, HasDerivAt (fun s => Real.cosh (θ * s)) (θ * Real.sinh (θ * s)) s :=
    fun s => by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (θ * s)).comp s (hm θ s)
  have hsinh : ∀ s : ℝ, HasDerivAt (fun s => θ * Real.sinh (θ * s))
      (θ * (θ * Real.cosh (θ * s))) s := fun s => by
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_sinh (θ * s)).comp s (hm θ s)).const_mul θ
  have hcos : ∀ s : ℝ, HasDerivAt (fun s => Real.cos (η * s)) (-(η * Real.sin (η * s))) s :=
    fun s => by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (η * s)).comp s (hm η s)
  have hsin : ∀ s : ℝ, HasDerivAt (fun s => -(η * Real.sin (η * s)))
      (-(η * (η * Real.cos (η * s)))) s := fun s => by
    have h : HasDerivAt (fun s => η * Real.sin (η * s)) (η * (η * Real.cos (η * s))) s := by
      simpa [Function.comp_def, mul_comm] using
        ((Real.hasDerivAt_sin (η * s)).comp s (hm η s)).const_mul η
    exact h.fun_neg
  have hf : ∀ (i : Fin 2) (y : E), HasFDerivAt (fun y => ⟪e i, y⟫_ℝ) (innerBilin E (e i)) y :=
    fun i y => (innerBilin E (e i)).hasFDerivAt
  set f : E → ℝ := fun y => Real.cosh (θ * ⟪e 1, y⟫_ℝ) with hfdef
  set g : E → ℝ := fun y => Real.cos (η * ⟪e 0, y⟫_ℝ) with hgdef
  have hfC : ContDiff ℝ 2 f :=
    Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))
  have hgC : ContDiff ℝ 2 g :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))
  have h1 := (laplacian E).app_comp (x := x) (φ' := fun _ => innerBilin E (e 1)) (φ'' := 0)
    (Eventually.of_forall fun y => hf 1 y) (hasFDerivAt_const _ x)
    (Eventually.of_forall fun y => hcosh _) (hsinh _)
  have h2 := (laplacian E).app_comp (x := x) (φ' := fun _ => innerBilin E (e 0)) (φ'' := 0)
    (Eventually.of_forall fun y => hf 0 y) (hasFDerivAt_const _ x)
    (Eventually.of_forall fun y => hcos _) (hsin _)
  have hsq : ∀ i, EllipticFunctional.laplace E
      ((innerBilin E (e i)).smulRight (innerBilin E (e i))) = 1 := fun i => by
    rw [EllipticFunctional.laplace_smulRight]
    have : ‖innerBilin E (e i)‖ = 1 := (innerSL_apply_norm ℝ (e i)).trans (e.norm_eq_one i)
    rw [this, one_pow]
  have hdf : fderiv ℝ f x = (θ * Real.sinh (θ * ⟪e 1, x⟫_ℝ)) • innerBilin E (e 1) :=
    ((hcosh _).comp_hasFDerivAt x (hf 1 x)).fderiv
  have hdg : fderiv ℝ g x = (-(η * Real.sin (η * ⟪e 0, x⟫_ℝ))) • innerBilin E (e 0) :=
    ((hcos _).comp_hasFDerivAt x (hf 0 x)).fderiv
  have h3 := (laplacian E).app_mul (u := f) (v := g) (x := x) hfC.contDiffAt hgC.contDiffAt
  have ho : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have ho' : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hmix : EllipticFunctional.laplace E ((fderiv ℝ f x).smulRight (fderiv ℝ g x)) = 0 ∧
      EllipticFunctional.laplace E ((fderiv ℝ g x).smulRight (fderiv ℝ f x)) = 0 := by
    rw [EllipticFunctional.laplace_apply e, EllipticFunctional.laplace_apply e, hdf, hdg]
    simp [Fin.sum_univ_two, ho, ho']
  simp only [laplacian, hsq, map_zero, zero_mul, add_zero, mul_one, mul_zero] at h1 h2 h3
  rw [hmix.1, hmix.2] at h3
  have h4 : stripBarrier e θ η = fun y => f y * g y := rfl
  have h5 : stripBarrier e θ η x = f x * g x := rfl
  have h1' : (laplacian E).app f x = θ * (θ * f x) := h1
  have h2' : (laplacian E).app g x = -(η * (η * g x)) := h2
  rw [h5, h4]
  refine Eq.trans h3 ?_
  change f x * (laplacian E).app g x + g x * (laplacian E).app f x - 0 + 0 + 0 = _
  rw [h1', h2']
  ring

/-- **Principle of Phragmén and Lindelöf.** `Ω` is an open subset of the strip `|ℓ| ≤ d` in the
plane, where `ℓ`, `m` are the coordinates in an orthonormal basis `e`; the operator is `Δ + c` with
`c ≤ 0`. If `Δ u + c u ≥ 0` where `u > 0`, `u ≤ 0` on the frontier and `u ≤ C exp (θ |m|)` with
`θ < π / (2 d)`, then `u ≤ 0`. -/
theorem nonpos_of_strip (hΩ : IsOpen Ω) (hd0 : 0 < d) (hd : ∀ x ∈ Ω, |⟪e 0, x⟫_ℝ| ≤ d)
    (haL : ∀ x ∈ Ω, L.a x = EllipticFunctional.laplace E) (hb : ∀ x ∈ Ω, L.b x = 0)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0) (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hf : ∀ x ∈ frontier Ω, u x ≤ 0) (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x) {C θ : ℝ}
    (hθ : θ < π / (2 * d)) (hgr : ∀ x ∈ Ω, u x ≤ C * Real.exp (θ * |⟪e 1, x⟫_ℝ|)) :
    ∀ x ∈ closure Ω, u x ≤ 0 := by
  have hprop := FiniteDimensional.proper_real E
  obtain ⟨θ₁, h₁, h₁'⟩ : ∃ θ₁, max θ 0 < θ₁ ∧ θ₁ < π / (2 * d) :=
    exists_between (max_lt hθ (by positivity))
  obtain ⟨θ₂, h₂, h₂'⟩ : ∃ θ₂, θ₁ < θ₂ ∧ θ₂ < π / (2 * d) := exists_between h₁'
  have hθ₁ : θ < θ₁ := (le_max_left _ _).trans_lt h₁
  have hθ₁0 : 0 < θ₁ := (le_max_right _ _).trans_lt h₁
  have hθ₂0 : 0 < θ₂ := hθ₁0.trans h₂
  have hθd : θ₂ * d < π / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h₂'
    linarith
  set κ := Real.cos (θ₂ * d) with hκ
  have hκ0 : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hθ₂0 hd0], hθd⟩
  have hcos : ∀ x ∈ Ω, κ ≤ Real.cos (θ₂ * ⟪e 0, x⟫_ℝ) := fun x hx => by
    rw [← Real.cos_abs (θ₂ * ⟪e 0, x⟫_ℝ), abs_mul, abs_of_pos hθ₂0]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left (hd x hx) hθ₂0.le)
  have hΦ : ∀ x ∈ Ω, Real.cosh (θ₁ * ⟪e 1, x⟫_ℝ) * κ ≤ stripBarrier e θ₁ θ₂ x := fun x hx =>
    mul_le_mul_of_nonneg_left (hcos x hx) (Real.cosh_pos _).le
  have hΦκ : ∀ x ∈ Ω, κ ≤ stripBarrier e θ₁ θ₂ x := fun x hx =>
    (le_mul_of_one_le_left hκ0.le (Real.one_le_cosh _)).trans (hΦ x hx)
  refine L.nonpos_of_barrier hΩ (fun x hx => ?_) (contDiff_stripBarrier e θ₁ θ₂).contDiffOn hu huc
    hκ0 hΦκ (fun x hx => ?_) hLu hf fun ε hε => ?_
  · rw [haL x hx]
    exact EllipticFunctional.ellipticFunctional_laplace.mono zero_le_one
  · have h1 : L.app (stripBarrier e θ₁ θ₂) x = (laplacian E).app (stripBarrier e θ₁ θ₂) x
        + L.c x * stripBarrier e θ₁ θ₂ x := by
      simp [app, laplacian, haL x hx, hb x hx]
    have h2 := hκ0.trans_le (hΦκ x hx)
    have h3 := mul_nonpos_of_nonpos_of_nonneg (hc x hx) h2.le
    have h4 : θ₁ ^ 2 - θ₂ ^ 2 < 0 := by nlinarith
    rw [h1, laplacian_app_stripBarrier]
    linarith [mul_neg_of_neg_of_pos h4 h2]
  · -- `exp (θ t)` is small compared with `cosh (θ₁ t)`
    have hlim : Tendsto (fun t : ℝ => 2 * |C| / κ * Real.exp (-((θ₁ - θ) * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (θ₁ - θ) * t) atTop atTop :=
        tendsto_id.const_mul_atTop (by linarith)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * |C| / κ)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨d + max T 0, fun x hx hxR => (hgr x hx).trans ?_⟩
    set t := |⟪e 1, x⟫_ℝ| with ht
    have ht0 : 0 ≤ t := abs_nonneg _
    have hTt : T ≤ t := by
      by_contra! h
      have h1 : ‖x‖ ^ 2 = ⟪e 0, x⟫_ℝ ^ 2 + ⟪e 1, x⟫_ℝ ^ 2 := by
        rw [← e.sum_sq_norm_inner_right x, Fin.sum_univ_two]
        simp
      have h2 : ⟪e 0, x⟫_ℝ ^ 2 ≤ d ^ 2 := sq_le_sq' (abs_le.1 (hd x hx)).1 (abs_le.1 (hd x hx)).2
      have h3 : ⟪e 1, x⟫_ℝ ^ 2 = t ^ 2 := (sq_abs _).symm
      have h4 : t < max T 0 := h.trans_le (le_max_left _ _)
      have h5 : 0 ≤ max T 0 := le_max_right _ _
      nlinarith [norm_nonneg x]
    have h1 : Real.exp (θ₁ * t) ≤ 2 * Real.cosh (θ₁ * ⟪e 1, x⟫_ℝ) := by
      rw [← Real.cosh_abs (θ₁ * ⟪e 1, x⟫_ℝ), abs_mul, abs_of_pos hθ₁0, Real.cosh_eq]
      linarith [Real.exp_pos (-(θ₁ * t))]
    have h2 : Real.exp (θ * t) = Real.exp (θ₁ * t) * Real.exp (-((θ₁ - θ) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 0 < Real.exp (-((θ₁ - θ) * t)) := Real.exp_pos _
    calc C * Real.exp (θ * t) ≤ |C| * Real.exp (θ * t) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ = |C| * (Real.exp (θ₁ * t) * Real.exp (-((θ₁ - θ) * t))) := by rw [h2]
      _ ≤ |C| * (2 * Real.cosh (θ₁ * ⟪e 1, x⟫_ℝ) * Real.exp (-((θ₁ - θ) * t))) := by gcongr
      _ = 2 * |C| / κ * Real.exp (-((θ₁ - θ) * t)) * (Real.cosh (θ₁ * ⟪e 1, x⟫_ℝ) * κ) := by
          field_simp
      _ ≤ ε * (Real.cosh (θ₁ * ⟪e 1, x⟫_ℝ) * κ) :=
          mul_le_mul_of_nonneg_right (hT t hTt).le (mul_pos (Real.cosh_pos _) hκ0).le
      _ ≤ ε * stripBarrier e θ₁ θ₂ x := mul_le_mul_of_nonneg_left (hΦ x hx) hε.le

/-- The growth condition of `nonpos_of_strip` is sharp: `cosh m cos ℓ` is harmonic, it vanishes on
the frontier of the strip `|ℓ| ≤ π / 2`, where `π / (2 d) = 1`, and its value at `0` is `1`. -/
example : (∀ x, (laplacian E).app (stripBarrier e 1 1) x = 0) ∧
    (∀ x, |⟪e 0, x⟫_ℝ| = π / 2 → stripBarrier e 1 1 x = 0) ∧ stripBarrier e 1 1 0 = 1 := by
  refine ⟨fun x => by rw [laplacian_app_stripBarrier]; ring, fun x hx => ?_, by simp [stripBarrier]⟩
  unfold stripBarrier
  rw [one_mul, one_mul, ← Real.cos_abs ⟪e 0, x⟫_ℝ, hx, Real.cos_pi_div_two, mul_zero]

end Strip

/-! ### A counterexample in a half line -/

/-- In `nonpos_of_halfSpace` the condition `b = 0` cannot be replaced by a bound for `b`. On the
half line `x > 0` the function `u = 1 - exp (-x)` is bounded, vanishes at the end point and solves
`u'' + u' = 0`, but it is positive; its value at `1` is `1 - exp (-1)`. -/
example : ∃ L : SecondOrderOp ℝ, (∀ x, EllipticFunctional 1 (L.a x)) ∧ (∀ x, ‖L.b x‖ ≤ 1) ∧
    (∀ x, L.c x = 0) ∧ (∀ x, L.app (fun x : ℝ => 1 - Real.exp (-x)) x = 0) ∧
    (∀ x ∈ frontier (Ioi (0 : ℝ)), 1 - Real.exp (-x) = 0) ∧
    (∀ x ∈ Ioi (0 : ℝ), 1 - Real.exp (-x) ≤ 1 ∧ 0 < 1 - Real.exp (-x)) := by
  refine ⟨⟨fun _ => EllipticFunctional.laplace ℝ, fun _ => 1, fun _ => 0⟩,
    fun _ => EllipticFunctional.ellipticFunctional_laplace, fun _ => by simp, fun _ => rfl,
    fun x => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · set L : SecondOrderOp ℝ := ⟨fun _ => EllipticFunctional.laplace ℝ, fun _ => 1, fun _ => 0⟩
    have h1 := L.app_exp_clm (-1) (ContinuousLinearMap.id ℝ ℝ) x
    have h2 := L.app_sub (x := x) (u := fun _ => (1 : ℝ))
      (v := fun y => Real.exp (-1 * ContinuousLinearMap.id ℝ ℝ y)) contDiffAt_const
      (Real.contDiff_exp.comp (contDiff_const.mul
        (ContinuousLinearMap.id ℝ ℝ).contDiff)).contDiffAt
    have h3 : L.a x ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) = 1 := by
      change EllipticFunctional.laplace ℝ _ = 1
      rw [EllipticFunctional.laplace_smulRight, ContinuousLinearMap.norm_id, one_pow]
    rw [h1, app_const, h3] at h2
    simpa [L] using h2
  · rw [frontier_Ioi] at hx
    rw [mem_singleton_iff.1 hx]
    simp
  · linarith [Real.exp_pos (-x)]
  · have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by simpa using hx)
    linarith

end SecondOrderOp
