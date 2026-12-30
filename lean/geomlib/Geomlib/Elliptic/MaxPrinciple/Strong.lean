/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.MaxPrinciple.Weak

/-!
# Hopf's boundary lemma and the strong maximum principle

Let `L u ≥ 0`, where `L` is elliptic with bounded coefficients, and let `m` be an upper bound of
`u`. The condition on the term of order zero is `c m ≤ 0` at each point. It contains the three
usual cases: `c = 0`; `c ≤ 0` and `m ≥ 0`; `m = 0` with `c` of any sign.

## Main results

* `SecondOrderOp.exists_gaussian_subsolution`: for large `γ` the function `exp (-γ ‖x - p‖ ^ 2)` is
  a strict subsolution away from `p`.
* `SecondOrderOp.hopf`, `SecondOrderOp.hopf_fderiv`: if `u < m` in a ball and `u x₀ = m` at a point
  `x₀` of the sphere, then the derivative of `u` at `x₀` in the outer normal direction is positive.
* `SecondOrderOp.IsLocallyElliptic`: ellipticity and bounds for the coefficients near each point of
  an open set.
* `SecondOrderOp.strong_maximum`: a subsolution on a connected open set which attains its upper
  bound `m` is constant. The coefficients are only locally bounded, with no regularity.
* `SecondOrderOp.pos_or_eq_zero`: a non-negative supersolution is positive or zero, for `c` of any
  sign.
* `SecondOrderOp.eqOn_of_le_of_touch`: two ordered solutions which touch are equal.
* `SecondOrderOp.IsLocallyElliptic.nonpos_of_frontier`,
  `SecondOrderOp.IsLocallyElliptic.le_of_app_le`, `SecondOrderOp.IsLocallyElliptic.eqOn_of_app_eq`:
  the weak maximum principle, comparison and uniqueness on bounded open sets for coefficients that
  are only locally bounded, and only locally uniformly elliptic.

## References

* [D. Gilbarg, N. Trudinger, *Elliptic Partial Differential Equations of Second Order*],
  Section 3.2.
-/

open Filter Set Metric
open EllipticFunctional (innerBilin innerBilin_apply)
open scoped Topology InnerProductSpace

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : SecondOrderOp E)
  {lam Lam : ℝ}

/-! ### Gaussian functions -/

/-- The function `exp (-γ ‖x - p‖ ^ 2)`. -/
noncomputable def gaussian (γ : ℝ) (p x : E) : ℝ := Real.exp (-γ * ‖x - p‖ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem gaussian_pos (γ : ℝ) (p x : E) : 0 < gaussian γ p x := Real.exp_pos _

omit [InnerProductSpace ℝ E] in
theorem gaussian_le_one {γ : ℝ} (hγ : 0 ≤ γ) (p x : E) : gaussian γ p x ≤ 1 := by
  refine Real.exp_le_one_iff.2 ?_
  have := mul_nonneg hγ (sq_nonneg ‖x - p‖)
  linarith

theorem contDiff_gaussian (γ : ℝ) (p : E) {n : WithTop ℕ∞} : ContDiff ℝ n (gaussian γ p) :=
  Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

theorem app_gaussian (γ : ℝ) (p x : E) :
    L.app (gaussian γ p) x = gaussian γ p x *
      (4 * γ ^ 2 * L.a x ((innerBilin E (x - p)).smulRight (innerBilin E (x - p)))
        - 2 * γ * L.a x (innerBilin E) - 2 * γ * ⟪x - p, L.b x⟫_ℝ + L.c x) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-γ * s)) (-γ * Real.exp (-γ * s)) s :=
    fun s => by
      have := (Real.hasDerivAt_exp (-γ * s)).comp s ((hasDerivAt_id s).const_mul (-γ))
      simpa [mul_comm, Function.comp_def] using this
  have h := L.app_comp (x := x) (φ := fun y => ‖y - p‖ ^ 2)
    (φ' := fun y => (2 : ℝ) • innerBilin E (y - p)) (φ'' := (2 : ℝ) • innerBilin E)
    (g := fun s => Real.exp (-γ * s)) (g' := fun s => -γ * Real.exp (-γ * s))
    (Eventually.of_forall fun y => hasFDerivAt_norm_sub_sq p y) (hasFDerivAt_innerBilin_sub p x)
    (Eventually.of_forall fun y => hg _) ((hg (‖x - p‖ ^ 2)).const_mul (-γ))
  have h1 : L.a x (((2 : ℝ) • innerBilin E (x - p)).smulRight ((2 : ℝ) • innerBilin E (x - p))) =
      4 * L.a x ((innerBilin E (x - p)).smulRight (innerBilin E (x - p))) := by
    have h2 : ((2 : ℝ) • innerBilin E (x - p)).smulRight ((2 : ℝ) • innerBilin E (x - p)) =
        (4 : ℝ) • (innerBilin E (x - p)).smulRight (innerBilin E (x - p)) := by
      ext v w
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      ring
    rw [h2, map_smul, smul_eq_mul]
  have h2 : L.a x ((2 : ℝ) • innerBilin E) = 2 * L.a x (innerBilin E) := by
    rw [map_smul, smul_eq_mul]
  have h3 : ((2 : ℝ) • innerBilin E (x - p)) (L.b x) = 2 * ⟪x - p, L.b x⟫_ℝ := by
    rw [smul_apply, innerBilin_apply, smul_eq_mul]
  rw [h1, h2, h3] at h
  refine Eq.trans h ?_
  unfold gaussian
  ring

/-- **Gaussian functions are strict subsolutions away from the centre.** Given the constant of
ellipticity `lam`, the bound `Lam` of the coefficients and radii `r₀`, `r₁`, for all large `γ` the
terms of second and first order of `G = exp (-γ ‖x - p‖ ^ 2)` are at least `(Lam + 1) G` where
`r₀ ≤ ‖x - p‖ ≤ r₁`. -/
theorem exists_gaussian_subsolution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hl : 0 < lam) (hLam : 0 ≤ Lam) {r₀ : ℝ} (hr₀ : 0 < r₀) (r₁ : ℝ) :
    ∃ γ₀ > 0, ∀ γ ≥ γ₀, ∀ (L : SecondOrderOp E) (p x : E), r₀ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₁ →
      EllipticFunctional lam (L.a x) → L.a x (innerBilin E) ≤ Lam → ‖L.b x‖ ≤ Lam →
      (Lam + 1) * gaussian γ p x ≤ L.app (gaussian γ p) x - L.c x * gaussian γ p x := by
  set N := (2 * Lam * (1 + r₁) + Lam + 1) / (4 * lam * r₀ ^ 2) with hN
  refine ⟨max 1 N, one_pos.trans_le (le_max_left _ _), fun γ hγ L p x h₀ h₁ ha hL hb => ?_⟩
  have hγ1 : 1 ≤ γ := (le_max_left _ _).trans hγ
  have hγ0 : 0 < γ := by linarith
  have hγ2 : 2 * Lam * (1 + r₁) + Lam + 1 ≤ γ * (4 * lam * r₀ ^ 2) := by
    rw [← div_le_iff₀ (by positivity)]
    exact (le_max_right _ _).trans hγ
  have hG := gaussian_pos γ p x
  rw [app_gaussian]
  have h1 : lam * r₀ ^ 2 ≤ L.a x ((innerBilin E (x - p)).smulRight (innerBilin E (x - p))) := by
    refine le_trans ?_ (ha.mul_norm_sq_le_apply_smulRight _)
    rw [show ‖innerBilin E (x - p)‖ = ‖x - p‖ from innerSL_apply_norm ℝ (x - p)]
    gcongr
  have h2 : ⟪x - p, L.b x⟫_ℝ ≤ r₁ * Lam :=
    (real_inner_le_norm _ _).trans (mul_le_mul h₁ hb (norm_nonneg _) ((norm_nonneg _).trans h₁))
  set A := L.a x ((innerBilin E (x - p)).smulRight (innerBilin E (x - p)))
  have h3 : Lam + 1 ≤ γ * (4 * γ * A - 2 * L.a x (innerBilin E) - 2 * ⟪x - p, L.b x⟫_ℝ) := by
    have h4 : γ * (lam * r₀ ^ 2) ≤ γ * A := mul_le_mul_of_nonneg_left h1 hγ0.le
    have h5 : Lam + 1 ≤ 4 * γ * A - 2 * L.a x (innerBilin E) - 2 * ⟪x - p, L.b x⟫_ℝ := by
      linarith
    have h6 := mul_le_mul_of_nonneg_right hγ1 ((by linarith : 0 ≤ Lam + 1).trans h5)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h3 hG.le
  linarith

/-! ### Hopf's lemma -/

variable [FiniteDimensional ℝ E] {Ω : Set E} {u v : E → ℝ}

/-- The operator with `min c 0` in the place of `c`. -/
private def negPart : SecondOrderOp E := ⟨L.a, L.b, fun x => min (L.c x) 0⟩

omit [FiniteDimensional ℝ E] in
private theorem app_negPart (u : E → ℝ) (x : E) :
    L.negPart.app u x = L.app u x - max (L.c x) 0 * u x := by
  have h : min (L.c x) 0 + max (L.c x) 0 = L.c x := by simp
  change L.a x (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (L.b x) + min (L.c x) 0 * u x = _
  rw [app]
  linear_combination u x * h

/-- **Hopf's boundary lemma.** Let `u` be continuous on the closed ball `closedBall p ρ` and `C²` in
the open ball, `u < m` in the open ball, and let `x₀` be a point of the sphere. In the shell
`ρ / 2 < ‖x - p‖ < ρ` let `L u ≥ 0`, with `a` elliptic, bounded coefficients and `c m ≤ 0`. Then `u`
is at most `m - η t` at the distance `t ρ` from `x₀` in the direction of the centre. This is of
interest for `u x₀ = m`; the hypothesis `u x₀ ≤ m` follows from continuity and is there for
convenience. -/
theorem hopf {p x₀ : E} {ρ m : ℝ} (hρ : 0 < ρ) (hl : 0 < lam)
    (ha : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → EllipticFunctional lam (L.a x))
    (hL : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → L.a x (innerBilin E) ≤ Lam)
    (hb : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → ‖L.b x‖ ≤ Lam)
    (hc : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → |L.c x| ≤ Lam)
    (hcm : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → L.c x * m ≤ 0)
    (hu : ContDiffOn ℝ 2 u (ball p ρ)) (huc : ContinuousOn u (closedBall p ρ))
    (hLu : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → 0 ≤ L.app u x)
    (hlt : ∀ x ∈ ball p ρ, u x < m) (hx₀ : ‖x₀ - p‖ = ρ) (hux₀ : u x₀ ≤ m) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) (1 / 2), u (x₀ + t • (p - x₀)) ≤ m - η * t := by
  have hcomp := FiniteDimensional.completeSpace ℝ E
  have hprop := FiniteDimensional.proper_real E
  -- the point in the middle between `x₀` and `p` shows that the shell is not empty
  have hnorm : ∀ t : ℝ, t ≤ 1 → ‖x₀ + t • (p - x₀) - p‖ = (1 - t) * ρ := fun t ht => by
    rw [show x₀ + t • (p - x₀) - p = (1 - t) • (x₀ - p) by module, norm_smul, hx₀,
      Real.norm_of_nonneg (by linarith)]
  have hLam : 0 ≤ Lam := by
    have h1 := hnorm (1 / 4) (by norm_num)
    exact (norm_nonneg _).trans (hb (x₀ + (1 / 4 : ℝ) • (p - x₀))
      (by rw [mem_ball_iff_norm, h1]; linarith) (by rw [h1]; linarith))
  -- `u ≤ m - δ` on the inner sphere
  have hsub : sphere p (ρ / 2) ⊆ ball p ρ := sphere_subset_ball (by linarith)
  obtain ⟨y, hy, hymax⟩ := (isCompact_sphere p (ρ / 2)).exists_isMaxOn
    ⟨x₀ + (1 / 2 : ℝ) • (p - x₀), by
      rw [mem_sphere_iff_norm, hnorm _ (by norm_num)]; ring⟩
    (huc.mono (hsub.trans ball_subset_closedBall))
  set δ := m - u y with hδ
  have hδ0 : 0 < δ := sub_pos.2 (hlt y (hsub hy))
  obtain ⟨γ₀, hγ₀, hγ⟩ := exists_gaussian_subsolution (Lam := Lam) E hl hLam (half_pos hρ) ρ
  have hG := hγ γ₀ le_rfl
  set G := gaussian γ₀ p with hGdef
  set q := Real.exp (-γ₀ * ρ ^ 2) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hqG : ∀ x, ‖x - p‖ ≤ ρ → q ≤ G x := fun x hx => by
    refine Real.exp_le_exp.2 ?_
    have : ‖x - p‖ ^ 2 ≤ ρ ^ 2 := by gcongr
    nlinarith
  have hGC : ContDiff ℝ 2 G := contDiff_gaussian γ₀ p
  -- the comparison function in the shell
  set w : E → ℝ := fun x => (u x - m) + δ * (G x - q) with hw
  set S : Set E := {x | ρ / 2 < ‖x - p‖ ∧ ‖x - p‖ < ρ} with hS
  have hcn : Continuous fun x : E => ‖x - p‖ := (continuous_id.sub continuous_const).norm
  have hSo : IsOpen S := (isOpen_lt continuous_const hcn).inter (isOpen_lt hcn continuous_const)
  have hSb : S ⊆ ball p ρ := fun x hx => mem_ball_iff_norm.2 hx.2
  have hScl : closure S ⊆ {x | ρ / 2 ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ ρ} :=
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const hcn).inter (isClosed_le hcn continuous_const))
  have hScl' : closure S ⊆ closedBall p ρ := fun x hx => mem_closedBall_iff_norm.2 (hScl hx).2
  have hwC : ContDiffOn ℝ 2 w S :=
    ((hu.mono hSb).sub contDiffOn_const).add
      (contDiffOn_const.mul (hGC.contDiffOn.sub contDiffOn_const))
  have hwc : ContinuousOn w (closure S) :=
    ((huc.mono hScl').sub continuousOn_const).add
      (continuousOn_const.mul (hGC.continuous.continuousOn.sub continuousOn_const))
  have hum : ∀ x ∈ closedBall p ρ, u x ≤ m := by
    have h1 : closure (ball p ρ) = closedBall p ρ := closure_ball p hρ.ne'
    intro x hx
    rw [← h1] at hx huc
    exact ContinuousWithinAt.closure_le hx ((huc x hx).mono subset_closure)
      continuousWithinAt_const fun z hz => (hlt z hz).le
  have hwf : ∀ x ∈ frontier S, w x ≤ 0 := by
    intro x hx
    have hx1 := hScl (frontier_subset_closure hx)
    have hx2 : x ∉ S := by
      have := hx.2
      rwa [hSo.interior_eq] at this
    have hG1 : G x ≤ 1 := gaussian_le_one hγ₀.le p x
    rcases hx1.1.eq_or_lt with h | h
    · have h2 : u x ≤ u y := hymax (mem_sphere_iff_norm.2 h.symm)
      have h3 : δ * (G x - q) ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      change (u x - m) + δ * (G x - q) ≤ 0
      linarith
    · have h2 : ‖x - p‖ = ρ := le_antisymm hx1.2 (not_lt.1 fun h3 => hx2 ⟨h, h3⟩)
      have h3 : G x = q := by rw [hGdef, gaussian, h2]
      change (u x - m) + δ * (G x - q) ≤ 0
      rw [h3, sub_self, mul_zero, add_zero]
      exact sub_nonpos.2 (hum x (mem_closedBall_iff_norm.2 h2.le))
  have hLw : ∀ x ∈ S, 0 < L.negPart.app w x := by
    intro x hx
    have hxb := hSb hx
    have hux := hu.contDiffAt (isOpen_ball.mem_nhds hxb)
    have hGx := hGC.contDiffAt (x := x)
    have h1 : L.negPart.app w x = L.negPart.app u x - min (L.c x) 0 * m
        + δ * (L.negPart.app G x - min (L.c x) 0 * q) := by
      rw [app_add _ (hux.sub contDiffAt_const) (contDiffAt_const.mul (hGx.sub contDiffAt_const)),
        app_sub _ hux contDiffAt_const, app_const, app_const_mul _ (hGx.sub contDiffAt_const),
        app_sub _ hGx contDiffAt_const, app_const]
      rfl
    have h2 : 0 ≤ L.negPart.app u x := by
      rw [app_negPart]
      have h3 := hLu x hxb hx.1
      have h4 : max (L.c x) 0 * u x ≤ 0 := by
        rcases le_or_gt (L.c x) 0 with h | h
        · simp [h]
        · have h5 : m ≤ 0 := by
            by_contra! h6
            exact absurd (hcm x hxb hx.1) (not_le.2 (mul_pos h h6))
          exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
            ((hlt x hxb).le.trans h5)
      linarith
    have h3 : min (L.c x) 0 * m ≤ 0 := by
      rcases le_or_gt (L.c x) 0 with h | h
      · rw [min_eq_left h]; exact hcm x hxb hx.1
      · rw [min_eq_right h.le, zero_mul]
    have h4 : 0 < L.negPart.app G x - min (L.c x) 0 * q := by
      have h5 := hG L.negPart p x hx.1.le hx.2.le (ha x hxb hx.1) (hL x hxb hx.1) (hb x hxb hx.1)
      have h6 : L.negPart.c x = min (L.c x) 0 := rfl
      rw [h6] at h5
      have h7 : -Lam ≤ min (L.c x) 0 :=
        le_min (abs_le.1 (hc x hxb hx.1)).1 (by linarith)
      have h8 := hqG x hx.2.le
      have h9 : -Lam * (G x - q) ≤ min (L.c x) 0 * (G x - q) :=
        mul_le_mul_of_nonneg_right h7 (by linarith)
      have h10 : Lam * (G x - q) ≤ Lam * G x := mul_le_mul_of_nonneg_left (by linarith) hLam
      have h11 := gaussian_pos γ₀ p x
      linarith
    rw [h1]
    have := mul_pos hδ0 h4
    linarith
  have key : ∀ x ∈ closure S, w x ≤ 0 := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · have h1 : ∀ x, L.negPart.app (fun _ => 1) x ≤ 0 := fun x => by
        rw [app_const, mul_one]; exact min_le_right _ _
      refine L.negPart.nonpos_of_supersolution (Φ := fun _ => 1) hSo
        (fun x hx => (ha x (hSb hx) hx.1).mono hl.le) contDiffOn_const hwC (fun _ _ => one_pos)
        (fun x _ _ => h1 x) (fun x hx _ => (hLw x hx).le) (fun x hx _ => (h1 x).trans_lt (hLw x hx))
        (exists_compact_of_frontier hSo hwc hwf one_pos (fun _ _ => le_rfl) fun ε _ => ?_) x hx
      refine ⟨‖p‖ + ρ, fun x hx h => absurd h (not_lt.2 ?_)⟩
      calc ‖x‖ = ‖p + (x - p)‖ := by simp
        _ ≤ ‖p‖ + ‖x - p‖ := norm_add_le _ _
        _ ≤ ‖p‖ + ρ := by linarith [hx.2]
    · exact hwf x hx
  refine ⟨δ * (q * (γ₀ * ρ ^ 2)), by positivity, fun t ht => ?_⟩
  set x := x₀ + t • (p - x₀) with hx
  have hxn : ‖x - p‖ = (1 - t) * ρ := hnorm t (by linarith [ht.2])
  have hG2 : q * (1 + γ₀ * ρ ^ 2 * t) ≤ G x := by
    have h1 : G x = q * Real.exp (γ₀ * ρ ^ 2 * (1 - (1 - t) ^ 2)) := by
      rw [hGdef, gaussian, hxn, hq, ← Real.exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hq0.le
    have h2 : γ₀ * ρ ^ 2 * t ≤ γ₀ * ρ ^ 2 * (1 - (1 - t) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [ht.1, ht.2]) (by positivity)
    linarith [Real.add_one_le_exp (γ₀ * ρ ^ 2 * (1 - (1 - t) ^ 2))]
  have hwx : (u x - m) + δ * (G x - q) ≤ 0 := by
    rcases ht.1.eq_or_lt with h | h
    · have h1 : x = x₀ := by rw [hx, ← h, zero_smul, add_zero]
      have h2 : G x = q := by rw [hGdef, gaussian, h1, hx₀]
      rw [h2, h1]
      linarith
    rcases ht.2.eq_or_lt with h' | h'
    · have h1 : x ∈ sphere p (ρ / 2) := by
        rw [mem_sphere_iff_norm, hxn, h']; ring
      have h2 : u x ≤ u y := hymax h1
      have h3 : δ * (G x - q) ≤ δ * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [gaussian_le_one hγ₀.le p x]) hδ0.le
      linarith
    · exact key x (subset_closure ⟨by rw [hxn]; nlinarith, by rw [hxn]; nlinarith⟩)
  have h1 : δ * (q * (γ₀ * ρ ^ 2) * t) ≤ δ * (G x - q) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ0.le
  linarith

/-- **Hopf's lemma for the derivative.** Under the hypotheses of `hopf`, if `u` has a derivative `ℓ`
at `x₀` within the closed ball, then `ℓ` is positive in the outer normal direction. -/
theorem hopf_fderiv {p x₀ : E} {ρ m : ℝ} (hρ : 0 < ρ) (hl : 0 < lam)
    (ha : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → EllipticFunctional lam (L.a x))
    (hL : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → L.a x (innerBilin E) ≤ Lam)
    (hb : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → ‖L.b x‖ ≤ Lam)
    (hc : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → |L.c x| ≤ Lam)
    (hcm : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → L.c x * m ≤ 0)
    (hu : ContDiffOn ℝ 2 u (ball p ρ)) (huc : ContinuousOn u (closedBall p ρ))
    (hLu : ∀ x ∈ ball p ρ, ρ / 2 < ‖x - p‖ → 0 ≤ L.app u x)
    (hlt : ∀ x ∈ ball p ρ, u x < m) (hx₀ : ‖x₀ - p‖ = ρ) (hux₀ : u x₀ = m) {ℓ : E →L[ℝ] ℝ}
    (hℓ : HasFDerivWithinAt u ℓ (closedBall p ρ) x₀) : 0 < ℓ (x₀ - p) := by
  obtain ⟨η, hη, h⟩ := L.hopf hρ hl ha hL hb hc hcm hu huc hLu hlt hx₀ hux₀.le
  have h1 : HasDerivWithinAt (fun t : ℝ => x₀ + t • (p - x₀)) (p - x₀) (Icc 0 (1 / 2)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (p - x₀)).const_add x₀).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => x₀ + t • (p - x₀)) (Icc 0 (1 / 2)) (closedBall p ρ) := by
    intro t ht
    rw [mem_closedBall_iff_norm, show x₀ + t • (p - x₀) - p = (1 - t) • (x₀ - p) by module,
      norm_smul, hx₀, Real.norm_of_nonneg (by linarith [ht.2])]
    nlinarith [ht.1]
  have h2 : HasDerivWithinAt (fun t : ℝ => u (x₀ + t • (p - x₀))) (ℓ (p - x₀)) (Icc 0 (1 / 2)) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) (by simpa using hℓ) h1 hmaps
  have h3 : HasDerivWithinAt (fun t : ℝ => u (x₀ + t • (p - x₀)) + η * t) (ℓ (p - x₀) + η)
      (Icc 0 (1 / 2)) 0 := by
    have h3 : HasDerivWithinAt (fun t : ℝ => η * t) η (Icc 0 (1 / 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul η).hasDerivWithinAt
    exact h2.fun_add h3
  -- the function `t ↦ u (x₀ + t (p - x₀)) + η t` has a maximum at the left end point
  have h4 : ℓ (p - x₀) + η ≤ 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at h3
    have : (𝓝[Icc (0 : ℝ) (1 / 2) \ {0}] 0).NeBot := by
      have h5 : Ioo (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) (1 / 2) \ {0} := fun t ht =>
        ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
      have : (𝓝[Ioo (0 : ℝ) (1 / 2)] 0).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num)]; infer_instance
      exact neBot_of_le (nhdsWithin_mono 0 h5)
    refine le_of_tendsto h3 (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
    have h6 := h t ht.1
    rw [slope_def_field]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    simp only [zero_smul, add_zero, mul_zero, hux₀]
    linarith
  have h5 : ℓ (x₀ - p) = -ℓ (p - x₀) := by rw [← map_neg, neg_sub]
  rw [h5]
  linarith

/-! ### The strong maximum principle -/

/-- The coefficients of `L` are locally bounded in `Ω`, and `a` is locally uniformly elliptic.
Nothing is said about continuity. -/
def IsLocallyElliptic (L : SecondOrderOp E) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∃ lam > 0, ∃ Lam, ∀ᶠ y in 𝓝 x, EllipticFunctional lam (L.a y) ∧
    L.a y (innerBilin E) ≤ Lam ∧ ‖L.b y‖ ≤ Lam ∧ |L.c y| ≤ Lam

/-- **Strong maximum principle.** `Ω` is open and connected, `L` is locally uniformly elliptic with
locally bounded coefficients, `L u ≥ 0` and `u ≤ m` in `Ω`, and `c m ≤ 0`. If `u` has the value `m`
at one point of `Ω`, then `u = m` in `Ω`. -/
theorem strong_maximum (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hE : L.IsLocallyElliptic Ω)
    {m : ℝ} (hcm : ∀ x ∈ Ω, L.c x * m ≤ 0) (hu : ContDiffOn ℝ 2 u Ω)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.app u x) (hle : ∀ x ∈ Ω, u x ≤ m) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hux₀ : u x₀ = m) : ∀ x ∈ Ω, u x = m := by
  have hprop := FiniteDimensional.proper_real E
  set S : Set E := {x | x ∈ Ω ∧ u x = m} with hS
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxm⟩
    obtain ⟨lam, hl, Lam, hev⟩ := hE x hx
    obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 ((hΩ.eventually_mem hx).and hev)
    set r := R / 3 with hr
    have hr0 : 0 < r := by positivity
    refine mem_of_superset (ball_mem_nhds x hr0) fun q hq => ?_
    have hqx : dist q x < r := hq
    have hqΩ : q ∈ Ω := (hRb q (ball_subset_ball (by linarith) hq)).1
    refine ⟨hqΩ, le_antisymm (hle q hqΩ) (not_lt.1 fun hqm => ?_)⟩
    -- the point `x₁` of `S` nearest to `q`
    have hsub : closedBall x (2 * r) ⊆ Ω := fun y hy =>
      (hRb y (closedBall_subset_ball (by linarith) hy)).1
    have hKc : IsCompact (closedBall x (2 * r) ∩ u ⁻¹' {m}) :=
      (isCompact_closedBall x _).of_isClosed_subset
        ((hu.continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall
          isClosed_singleton) inter_subset_left
    have hxK : x ∈ closedBall x (2 * r) ∩ u ⁻¹' {m} := ⟨mem_closedBall_self (by linarith), hxm⟩
    obtain ⟨x₁, hx₁, hdist⟩ := hKc.exists_infDist_eq_dist ⟨x, hxK⟩ q
    have hx₁m : u x₁ = m := hx₁.2
    set ρ := dist q x₁ with hρ
    have hmin : ∀ y ∈ closedBall x (2 * r) ∩ u ⁻¹' {m}, ρ ≤ dist q y := fun y hy =>
      hdist ▸ infDist_le_dist_of_mem hy
    have hρr : ρ < r := (hmin x hxK).trans_lt hqx
    have hρ0 : 0 < ρ := dist_pos.2 fun h => hqm.ne (h ▸ hx₁m)
    have hball : closedBall q ρ ⊆ ball x (2 * r) := fun y hy => by
      have h1 : dist y q ≤ ρ := hy
      have h2 := dist_triangle y q x
      exact mem_ball.2 (by linarith)
    have hcoef : ∀ y ∈ ball q ρ, y ∈ Ω ∧ EllipticFunctional lam (L.a y) ∧
        L.a y (innerBilin E) ≤ Lam ∧ ‖L.b y‖ ≤ Lam ∧ |L.c y| ≤ Lam := fun y hy =>
      hRb y (ball_subset_ball (by linarith) (hball (ball_subset_closedBall hy)))
    have hx₁Ω : x₁ ∈ Ω := hsub hx₁.1
    have hd : HasFDerivAt u (fderiv ℝ u x₁) x₁ :=
      ((hu.contDiffAt (hΩ.mem_nhds hx₁Ω)).differentiableAt (by simp)).hasFDerivAt
    have hhopf := L.hopf_fderiv (p := q) (x₀ := x₁) (m := m) hρ0 hl
      (fun y hy _ => (hcoef y hy).2.1) (fun y hy _ => (hcoef y hy).2.2.1)
      (fun y hy _ => (hcoef y hy).2.2.2.1) (fun y hy _ => (hcoef y hy).2.2.2.2)
      (fun y hy _ => hcm y (hcoef y hy).1) (hu.mono fun y hy => (hcoef y hy).1)
      (hu.continuousOn.mono ((hball.trans ball_subset_closedBall).trans hsub))
      (fun y hy _ => hLu y (hcoef y hy).1) (fun y hy => ?_)
      (by rw [hρ, dist_comm, dist_eq_norm]) hx₁m hd.hasFDerivWithinAt
    · have hloc : IsLocalMax u x₁ := by
        filter_upwards [hΩ.mem_nhds hx₁Ω] with y hy
        rw [hx₁m]; exact hle y hy
      rw [hloc.fderiv_eq_zero] at hhopf
      simp at hhopf
    · refine lt_of_le_of_ne (hle y (hcoef y hy).1) fun h => ?_
      have h1 := hmin y ⟨ball_subset_closedBall (hball (ball_subset_closedBall hy)), h⟩
      have h2 : dist y q < ρ := hy
      rw [dist_comm] at h2
      linarith
  have hcl : closure S ∩ Ω ⊆ S := by
    rintro x ⟨hx, hxΩ⟩
    refine ⟨hxΩ, ?_⟩
    have h1 : ContinuousWithinAt u S x :=
      (hu.continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).continuousWithinAt
    have h2 := h1.mem_closure_image hx
    have h3 : u '' S ⊆ {m} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa using closure_minimal h3 isClosed_singleton h2
  exact fun x hx =>
    (hconn.subset_of_closure_inter_subset hSo ⟨x₀, hx₀, hx₀, hux₀⟩ hcl hx).2

/-- **A non-negative supersolution is positive or zero**, whatever the sign of `c`. -/
theorem pos_or_eq_zero (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hE : L.IsLocallyElliptic Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hLu : ∀ x ∈ Ω, L.app u x ≤ 0) (h0 : ∀ x ∈ Ω, 0 ≤ u x) :
    (∀ x ∈ Ω, 0 < u x) ∨ ∀ x ∈ Ω, u x = 0 := by
  by_cases h : ∀ x ∈ Ω, 0 < u x
  · exact Or.inl h
  · push Not at h
    obtain ⟨x₀, hx₀, h1⟩ := h
    refine Or.inr fun x hx => neg_eq_zero.1 ?_
    exact L.strong_maximum (u := fun x => -u x) hΩ hconn hE (by simp) hu.neg
      (fun x hx => by rw [app_neg]; linarith [hLu x hx]) (fun x hx => by linarith [h0 x hx]) hx₀
      (by linarith [h0 x₀ hx₀]) x hx

/-- **Two ordered solutions which touch are equal**: if `u ≤ v` in `Ω`, `L v ≤ L u`, and `u = v` at
one point, then `u = v`. No condition on the sign of `c`. -/
theorem eqOn_of_le_of_touch (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hE : L.IsLocallyElliptic Ω) (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hLuv : ∀ x ∈ Ω, L.app v x ≤ L.app u x) (hle : ∀ x ∈ Ω, u x ≤ v x) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (h0 : u x₀ = v x₀) : EqOn u v Ω := fun x hx => sub_eq_zero.1 <|
  L.strong_maximum (u := fun x => u x - v x) hΩ hconn hE (by simp) (hu.sub hv)
    (fun y hy => by
      rw [L.app_sub (hu.contDiffAt (hΩ.mem_nhds hy)) (hv.contDiffAt (hΩ.mem_nhds hy))]
      exact sub_nonneg.2 (hLuv y hy))
    (fun y hy => sub_nonpos.2 (hle y hy)) hx₀ (sub_eq_zero.2 h0) x hx

/-! ### Comparison for locally bounded coefficients -/

section LocallyBounded

variable {L}

/-- **Weak maximum principle for locally bounded coefficients.** `Ω` is bounded and open, `L` is
locally uniformly elliptic with locally bounded coefficients, and `c ≤ 0`. If `L u ≥ 0` where
`u > 0`, and `u ≤ 0` on the frontier, then `u ≤ 0`. In `SecondOrderOp.nonpos_of_frontier` the
constants are the same in all of `Ω`, but `c` may be unbounded. -/
theorem IsLocallyElliptic.nonpos_of_frontier [Nontrivial E] (hE : L.IsLocallyElliptic Ω)
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) (hf : ∀ x ∈ frontier Ω, u x ≤ 0)
    (hLu : ∀ x ∈ Ω, 0 < u x → 0 ≤ L.app u x) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  have hprop := FiniteDimensional.proper_real E
  by_contra! hcon
  obtain ⟨x₀, hx₀, h0⟩ := hcon
  have hK : IsCompact (closure Ω) := hbd.isCompact_closure
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ huc
  set m := u z
  have hm : 0 < m := h0.trans_le (hmax hx₀)
  -- the compact set of the points with `u = m`, and its last point `p` in the direction `e`
  have hS : IsCompact (closure Ω ∩ u ⁻¹' {m}) := hK.of_isClosed_subset
    (huc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨p, hp, hpmax⟩ := hS.exists_isMaxOn ⟨z, hz, rfl⟩ (innerBilin E e).continuous.continuousOn
  have hpu : u p = m := hp.2
  have hpΩ : p ∈ Ω := by
    by_contra hn
    have h1 : p ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hp.1, hn⟩
    exact absurd (hf p h1) (by rw [hpu]; exact not_le.2 hm)
  -- in a ball about `p` the function `u` is positive, so it is constant
  have hcu : ∀ᶠ x in 𝓝 p, 0 < u x := (hu.continuousOn.continuousAt (hΩ.mem_nhds hpΩ)).eventually
    (lt_mem_nhds (by rw [hpu]; exact hm))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hΩ.eventually_mem hpΩ).and hcu)
  have hsub : ball p r ⊆ Ω := fun x hx => (hball x hx).1
  have hconst := L.strong_maximum isOpen_ball (convex_ball p r).isPreconnected
    (fun x hx => hE x (hsub hx)) (m := m)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (hc x (hsub hx)) hm.le) (hu.mono hsub)
    (fun x hx => hLu x (hsub hx) (hball x hx).2) (fun x hx => hmax (subset_closure (hsub hx)))
    (mem_ball_self hr) hpu
  -- but `p` is the last point with `u = m` in the direction `e`
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he
  have ht : 0 < r / (2 * ‖e‖) := by positivity
  have hq : p + (r / (2 * ‖e‖)) • e ∈ ball p r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
    linarith
  have h1 : innerBilin E e (p + (r / (2 * ‖e‖)) • e) ≤ innerBilin E e p :=
    hpmax ⟨subset_closure (hsub hq), hconst _ hq⟩
  rw [map_add, map_smul, innerBilin_apply e e, real_inner_self_eq_norm_sq, smul_eq_mul] at h1
  have h2 : 0 < r / (2 * ‖e‖) * ‖e‖ ^ 2 := by positivity
  linarith

/-- **Comparison principle for locally bounded coefficients**: `L v ≤ L u` in `Ω` and `u ≤ v` on
the frontier imply `u ≤ v`. -/
theorem IsLocallyElliptic.le_of_app_le [Nontrivial E] (hE : L.IsLocallyElliptic Ω)
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω)) (hf : ∀ x ∈ frontier Ω, u x ≤ v x)
    (hLuv : ∀ x ∈ Ω, L.app v x ≤ L.app u x) : ∀ x ∈ closure Ω, u x ≤ v x := by
  intro x hx
  refine sub_nonpos.1 (hE.nonpos_of_frontier (u := fun x => u x - v x) hΩ hbd hc (hu.sub hv)
    (huc.sub hvc) (fun y hy => sub_nonpos.2 (hf y hy)) (fun y hy _ => ?_) x hx)
  rw [L.app_sub (hu.contDiffAt (hΩ.mem_nhds hy)) (hv.contDiffAt (hΩ.mem_nhds hy))]
  exact sub_nonneg.2 (hLuv y hy)

/-- **Uniqueness for the Dirichlet problem, for locally bounded coefficients.** -/
theorem IsLocallyElliptic.eqOn_of_app_eq [Nontrivial E] (hE : L.IsLocallyElliptic Ω)
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω)) (hf : EqOn u v (frontier Ω))
    (hLuv : EqOn (L.app u) (L.app v) Ω) : EqOn u v (closure Ω) := fun x hx =>
  le_antisymm
    (hE.le_of_app_le hΩ hbd hc hu huc hv hvc (fun _ hy => (hf hy).le)
      (fun _ hy => (hLuv hy).ge) x hx)
    (hE.le_of_app_le hΩ hbd hc hv hvc hu huc (fun _ hy => (hf hy).ge)
      (fun _ hy => (hLuv hy).le) x hx)

end LocallyBounded

/-! ### Examples -/

/-- The Laplace operator satisfies the hypothesis on the coefficients. -/
theorem isLocallyElliptic_laplacian (Ω : Set E) : (laplacian E).IsLocallyElliptic Ω := fun _ _ =>
  ⟨1, one_pos, Module.finrank ℝ E, Eventually.of_forall fun _ =>
    ⟨EllipticFunctional.ellipticFunctional_laplace, EllipticFunctional.laplace_innerBilin.le,
      by simp [laplacian], by simp [laplacian]⟩⟩

/-- Hopf's lemma for `u = ‖x‖ ^ 2` in the unit ball, where `Δ u = 2 n`. The lemma says that the
derivative at a point `x₀` of the unit sphere is positive in the direction `x₀`; its value is
`2`. -/
example (x₀ : E) (hx₀ : ‖x₀‖ = 1) : 0 < ((2 : ℝ) • innerBilin E (x₀ - 0)) (x₀ - 0) ∧
    ((2 : ℝ) • innerBilin E (x₀ - 0)) (x₀ - 0) = 2 := by
  have hu : ContDiff ℝ 2 fun x : E => ‖x - 0‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  refine ⟨(laplacian E).hopf_fderiv (p := 0) (x₀ := x₀) (m := 1) (Lam := Module.finrank ℝ E)
    one_pos one_pos (fun _ _ _ => EllipticFunctional.ellipticFunctional_laplace)
    (fun _ _ _ => EllipticFunctional.laplace_innerBilin.le) (fun _ _ _ => by simp [laplacian])
    (fun _ _ _ => by simp [laplacian]) (fun _ _ _ => by simp [laplacian]) hu.contDiffOn
    hu.continuous.continuousOn (fun x _ _ => ?_) (fun x hx => ?_) (by simpa using hx₀)
    (by simp [hx₀]) (hasFDerivAt_norm_sub_sq 0 x₀).hasFDerivWithinAt, ?_⟩
  · rw [laplacian_app_norm_sub_sq]; positivity
  · have h1 : ‖x - 0‖ < 1 := mem_ball_iff_norm.1 hx
    exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
  · simp [hx₀]

/-- A non-constant subharmonic function does not attain its supremum in a connected open set. -/
example (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hLu : ∀ x ∈ Ω, 0 ≤ (laplacian E).app u x) {y z : E} (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hyz : u y ≠ u z) : ¬ ∃ x₀ ∈ Ω, ∀ x ∈ Ω, u x ≤ u x₀ := by
  rintro ⟨x₀, hx₀, h⟩
  have := (laplacian E).strong_maximum hΩ hconn (isLocallyElliptic_laplacian Ω)
    (by simp [laplacian]) hu hLu h hx₀ rfl
  exact hyz ((this y hy).trans (this z hz).symm)

/-- Uniqueness for `u'' + u' / x = f` in `(0, 1)` with given boundary values at `0` and `1`. The
coefficient `1 / x` is not bounded in `(0, 1)`, so `SecondOrderOp.eqOn_of_app_eq` does not apply.
Two solutions with the value `0` at `1` need not agree if they are not continuous at `0`, as `log x`
and `0` show. -/
example {u v f : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioo 0 1)) (huc : ContinuousOn u (Icc 0 1))
    (hv : ContDiffOn ℝ 2 v (Ioo 0 1)) (hvc : ContinuousOn v (Icc 0 1)) (h0 : u 0 = v 0)
    (h1 : u 1 = v 1)
    (hu' : ∀ x ∈ Ioo (0 : ℝ) 1, fderiv ℝ (fderiv ℝ u) x 1 1 + fderiv ℝ u x x⁻¹ = f x)
    (hv' : ∀ x ∈ Ioo (0 : ℝ) 1, fderiv ℝ (fderiv ℝ v) x 1 1 + fderiv ℝ v x x⁻¹ = f x) :
    EqOn u v (Icc 0 1) := by
  set L : SecondOrderOp ℝ := ⟨fun _ => EllipticFunctional.laplace ℝ, fun x => x⁻¹, fun _ => 0⟩
  have hL : ∀ (w : ℝ → ℝ) (x : ℝ),
      L.app w x = fderiv ℝ (fderiv ℝ w) x 1 1 + fderiv ℝ w x x⁻¹ := fun w x => by
    simp [app, L, EllipticFunctional.laplace_apply (OrthonormalBasis.singleton Unit ℝ)]
  have hE : L.IsLocallyElliptic (Ioo 0 1) := fun x hx => by
    refine ⟨1, one_pos, max 1 (2 / x), ?_⟩
    filter_upwards [lt_mem_nhds (half_lt_self hx.1)] with y hy
    refine ⟨EllipticFunctional.ellipticFunctional_laplace,
      EllipticFunctional.laplace_innerBilin.le.trans (by simp), ?_, by simp [L]⟩
    have h2 : 0 < x / 2 := half_pos hx.1
    refine le_trans ?_ (le_max_right _ _)
    simp only [L, norm_inv, Real.norm_of_nonneg (h2.trans hy).le]
    rw [← inv_div]
    gcongr
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  rw [← hcl]
  refine hE.eqOn_of_app_eq isOpen_Ioo (isBounded_Ioo 0 1) (fun _ _ => le_rfl) hu (hcl ▸ huc) hv
    (hcl ▸ hvc) (fun x hx => ?_) fun x hx => ?_
  · rw [frontier_Ioo zero_lt_one] at hx
    rcases hx with rfl | rfl
    exacts [h0, h1]
  · rw [hL, hL, hu' x hx, hv' x hx]

end SecondOrderOp
