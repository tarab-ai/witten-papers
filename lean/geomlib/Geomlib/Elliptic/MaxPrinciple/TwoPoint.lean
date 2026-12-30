/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Operator
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A maximum principle for functions of two points

Let `W₁`, `W₂` be functions on `E`, and suppose that `W₂ (y₂) - W₁ (y₁)` has a local maximum at
`(z₁, z₂)` among pairs of points that move on two families of curves
`y₁ = z₁ + r e + ψ₁ (t₁)`, `y₂ = z₂ + r e + ψ₂ (t₂)` with a common shift `r e`. If `e` and the
velocity of the curve span `E`, for both points, and if the derivative of `W₂` at `z₂` in the
direction `e` is zero, then the second derivatives of `W₁` at `z₁` and of `W₂` at `z₂` cannot have
the signs `a₂ (D² W₂) > 0` and `a₁ (D² W₁) < 0` for degenerate elliptic functionals `a₁`, `a₂`.
The two functionals need not be related to each other, although the two
points are different. In the usual maximum principle for functions of two points one has only the
second derivatives along a common shift in all directions; there `a₁` and `a₂` must be equal.

This gives estimates for differences `u (y₂) - u (y₁)` of a solution of an elliptic equation in the
plane, without a derivative of the equation.

## Main results

* `EllipticFunctional.nonpos_or_nonneg_of_two_point`: the statement on bilinear forms.
* `IsLocalMax.second_deriv_two_point`: the first and second derivatives at the maximum.
* `IsLocalMax.elliptic_two_point`: the two together.
-/

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two bilinear forms and two elliptic functionals.** `M₁`, `M₂` are symmetric, `E` is spanned by
`e` and `X₁`, and by `e` and `X₂`, and `M₂ ≤ M₁` in the sense that
`M₂ (r e + t₂ X₂, r e + t₂ X₂) ≤ M₁ (r e + t₁ X₁, r e + t₁ X₁)` for all `r`, `t₁`, `t₂`. Then
`a₂ M₂ ≤ 0` or `0 ≤ a₁ M₁`. -/
theorem EllipticFunctional.nonpos_or_nonneg_of_two_point {lam mu : ℝ}
    {a₁ a₂ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ} (h₁ : EllipticFunctional lam a₁)
    (h₂ : EllipticFunctional mu a₂) {M₁ M₂ : E →L[ℝ] E →L[ℝ] ℝ} (hs₁ : ∀ v w, M₁ v w = M₁ w v)
    (hs₂ : ∀ v w, M₂ v w = M₂ w v) {e X₁ X₂ : E} (hX₁ : ∀ w, ∃ r t : ℝ, w = r • e + t • X₁)
    (hX₂ : ∀ w, ∃ r t : ℝ, w = r • e + t • X₂)
    (h : ∀ r t₁ t₂ : ℝ, M₂ (r • e + t₂ • X₂) (r • e + t₂ • X₂) ≤
      M₁ (r • e + t₁ • X₁) (r • e + t₁ • X₁)) : a₂ M₂ ≤ 0 ∨ 0 ≤ a₁ M₁ := by
  -- if `M₂` is positive somewhere, it is positive at some `e + t₂ X₂`, and then `M₁ ≥ 0`
  by_cases hM : ∀ v, M₂ v v ≤ 0
  · exact Or.inl (h₂.apply_nonpos hs₂ hM)
  · push Not at hM
    obtain ⟨w, hw⟩ := hM
    refine Or.inr ?_
    have hscale (r t : ℝ) (hr : r ≠ 0) (M : E →L[ℝ] E →L[ℝ] ℝ) (X : E) :
        M (r • e + t • X) (r • e + t • X) =
          r ^ 2 * M ((1 : ℝ) • e + (t / r) • X) ((1 : ℝ) • e + (t / r) • X) := by
      have : r • e + t • X = r • ((1 : ℝ) • e + (t / r) • X) := by
        rw [smul_add, smul_smul, smul_smul, mul_one, mul_div_cancel₀ _ hr]
      rw [this, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]
    obtain ⟨r, t, rfl⟩ := hX₂ w
    have hr : r ≠ 0 := by
      rintro rfl
      have := h 0 0 t
      simp only [zero_smul, add_zero, map_zero, zero_add] at this hw
      linarith
    have hpos : ∀ v, 0 ≤ M₁ v v := fun v => by
      obtain ⟨r', t', rfl⟩ := hX₁ v
      rcases eq_or_ne r' 0 with rfl | hr'
      · simpa using h 0 t' 0
      · rw [hscale r' t' hr']
        refine mul_nonneg (sq_nonneg _) (le_trans ?_ (h 1 (t' / r') (t / r)))
        rw [hscale r t hr] at hw
        exact (pos_of_mul_pos_right hw (by positivity)).le
    have := h₁.apply_nonpos (B := -M₁) (fun v w => by simp [hs₁ v w])
      (fun v => by simpa using hpos v)
    rw [bilinFunctional_neg] at this
    linarith

/-- The first two derivatives of `W ∘ c` at a zero of the derivative of `W`. -/
private theorem hasDerivAt_comp_curve {W : E → ℝ} {c : ℝ → E} (hc : ContDiffAt ℝ 2 c 0)
    (hW : ContDiffAt ℝ 2 W (c 0)) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => W (c s)) (fderiv ℝ W (c s) (deriv c s)) s) ∧
      (fderiv ℝ W (c 0) = 0 → HasDerivAt (fun s => fderiv ℝ W (c s) (deriv c s))
        (fderiv ℝ (fderiv ℝ W) (c 0) (deriv c 0) (deriv c 0)) 0) := by
  have hc1 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ c s := hc.eventually_differentiableAt
  have hc2 : DifferentiableAt ℝ (deriv c) 0 :=
    (hc.differentiableAt_fderiv.clm_apply (differentiableAt_const (1 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (fderiv_apply_one_eq_deriv).symm)
  refine ⟨?_, fun h0 => ?_⟩
  · filter_upwards [hc1, hc.continuousAt.eventually hW.eventually_differentiableAt] with s h1 h2
    exact h2.hasFDerivAt.comp_hasDerivAt s h1.hasDerivAt
  · have h1 := (hW.differentiableAt_fderiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hc1.self_of_nhds.hasDerivAt).clm_apply hc2.hasDerivAt
    simpa [h0] using h1

/-- **The derivatives at a maximum of a function of two points.** The points
`z₁ + r e + ψ₁ (t₁)` and `z₂ + r e + ψ₂ (t₂)` move with three parameters `(r, t₁, t₂)`, and
`W₂ - W₁` has a local maximum at `(0, 0, 0)`. If the derivative of `W₂` in the direction `e` is
zero, then both functions have the derivative zero, and the second derivatives satisfy the
inequality of `EllipticFunctional.nonpos_or_nonneg_of_two_point`. -/
theorem IsLocalMax.second_deriv_two_point {W₁ W₂ : E → ℝ} {ψ₁ ψ₂ : ℝ → E} {z₁ z₂ e : E}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ 0) (hψ₂ : ContDiffAt ℝ 2 ψ₂ 0) (h0₁ : ψ₁ 0 = 0) (h0₂ : ψ₂ 0 = 0)
    (hW₁ : ContDiffAt ℝ 2 W₁ z₁) (hW₂ : ContDiffAt ℝ 2 W₂ z₂)
    (hX₁ : ∀ w, ∃ r t : ℝ, w = r • e + t • deriv ψ₁ 0)
    (hX₂ : ∀ w, ∃ r t : ℝ, w = r • e + t • deriv ψ₂ 0)
    (hmax : IsLocalMax (fun p : ℝ × ℝ × ℝ =>
      W₂ (z₂ + (p.1 • e + ψ₂ p.2.2)) - W₁ (z₁ + (p.1 • e + ψ₁ p.2.1))) 0)
    (he : fderiv ℝ W₂ z₂ e = 0) :
    fderiv ℝ W₁ z₁ = 0 ∧ fderiv ℝ W₂ z₂ = 0 ∧ ∀ r t₁ t₂ : ℝ,
      fderiv ℝ (fderiv ℝ W₂) z₂ (r • e + t₂ • deriv ψ₂ 0) (r • e + t₂ • deriv ψ₂ 0) ≤
        fderiv ℝ (fderiv ℝ W₁) z₁ (r • e + t₁ • deriv ψ₁ 0) (r • e + t₁ • deriv ψ₁ 0) := by
  -- the curves for a direction `(r, t)` in the space of parameters
  have hcurve : ∀ {ψ : ℝ → E} (z : E) (_ : ContDiffAt ℝ 2 ψ 0) (_ : ψ 0 = 0) (r t : ℝ),
      ContDiffAt ℝ 2 (fun s : ℝ => z + ((s * r) • e + ψ (s * t))) 0 ∧
      z + (((0 : ℝ) * r) • e + ψ (0 * t)) = z ∧
      deriv (fun s : ℝ => z + ((s * r) • e + ψ (s * t))) 0 = r • e + t • deriv ψ 0 := by
    intro ψ z hψ h0 r t
    have h1 : ContDiffAt ℝ 2 (fun s : ℝ => s * t) 0 := contDiffAt_id.mul contDiffAt_const
    have h2 : ContDiffAt ℝ 2 (fun s : ℝ => ψ (s * t)) 0 :=
      ContDiffAt.comp (g := ψ) (0 : ℝ) (by simpa using hψ) h1
    refine ⟨contDiffAt_const.add (((contDiffAt_id.mul contDiffAt_const).smul
      contDiffAt_const).add h2), by simp [h0], ?_⟩
    have h3 (r : ℝ) : HasDerivAt (fun s : ℝ => s * r) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
    have h5 : HasDerivAt ψ (deriv ψ 0) (0 * t) := by
      simpa using (hψ.differentiableAt (by simp)).hasDerivAt
    exact ((((h3 r).smul_const e).add (h5.scomp 0 (h3 t))).const_add z).deriv
  have key : ∀ r t₁ t₂ : ℝ,
      fderiv ℝ W₂ z₂ (r • e + t₂ • deriv ψ₂ 0) = fderiv ℝ W₁ z₁ (r • e + t₁ • deriv ψ₁ 0) ∧
      (fderiv ℝ W₁ z₁ = 0 → fderiv ℝ W₂ z₂ = 0 →
        fderiv ℝ (fderiv ℝ W₂) z₂ (r • e + t₂ • deriv ψ₂ 0) (r • e + t₂ • deriv ψ₂ 0) ≤
          fderiv ℝ (fderiv ℝ W₁) z₁ (r • e + t₁ • deriv ψ₁ 0) (r • e + t₁ • deriv ψ₁ 0)) := by
    intro r t₁ t₂
    obtain ⟨hc₁, hz₁, hd₁⟩ := hcurve z₁ hψ₁ h0₁ r t₁
    obtain ⟨hc₂, hz₂, hd₂⟩ := hcurve z₂ hψ₂ h0₂ r t₂
    obtain ⟨h1, h2⟩ := hasDerivAt_comp_curve hc₁ (W := W₁) (by rwa [hz₁])
    obtain ⟨h3, h4⟩ := hasDerivAt_comp_curve hc₂ (W := W₂) (by rwa [hz₂])
    have hline : Tendsto (fun s : ℝ => ((s * r, s * t₁, s * t₂) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => ((s * r, s * t₁, s * t₂) : ℝ × ℝ × ℝ) := by fun_prop
      exact this.tendsto' 0 0 (by simp)
    have hm : IsLocalMax (fun s : ℝ => W₂ (z₂ + ((s * r) • e + ψ₂ (s * t₂)))
        - W₁ (z₁ + ((s * r) • e + ψ₁ (s * t₁)))) 0 := by
      have := hline.eventually hmax
      simpa [IsLocalMax, IsMaxFilter] using this
    have hd := (h3.and h1).mono fun s hs => hs.1.sub hs.2
    refine ⟨?_, fun h5 h6 => ?_⟩
    · have := hm.hasDerivAt_eq_zero hd.self_of_nhds
      rw [hz₁, hz₂, hd₁, hd₂] at this
      linarith
    · have := hm.nonpos_of_hasDerivAt_of_hasDerivAt hd
        ((h4 (by rw [hz₂, h6])).sub (h2 (by rw [hz₁, h5])))
      rw [hz₁, hz₂, hd₁, hd₂] at this
      linarith
  have hW₂0 : fderiv ℝ W₂ z₂ = 0 := by
    ext w
    obtain ⟨r, t, rfl⟩ := hX₂ w
    have := (key 0 0 t).1
    simp only [zero_smul, add_zero, map_zero, zero_add] at this
    simp [he, this]
  have hW₁0 : fderiv ℝ W₁ z₁ = 0 := by
    ext w
    obtain ⟨r, t, rfl⟩ := hX₁ w
    rw [← (key r t 0).1, hW₂0]
    simp
  exact ⟨hW₁0, hW₂0, fun r t₁ t₂ => (key r t₁ t₂).2 hW₁0 hW₂0⟩

/-- **A maximum principle for functions of two points.** In the situation of
`IsLocalMax.second_deriv_two_point` let `a₁`, `a₂` be degenerate elliptic functionals. Then
`a₂ (D² W₂) ≤ 0` at `z₂` or `0 ≤ a₁ (D² W₁)` at `z₁`. -/
theorem IsLocalMax.elliptic_two_point {lam mu : ℝ} {a₁ a₂ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ}
    (h₁ : EllipticFunctional lam a₁) (h₂ : EllipticFunctional mu a₂) {W₁ W₂ : E → ℝ}
    {ψ₁ ψ₂ : ℝ → E} {z₁ z₂ e : E} (hψ₁ : ContDiffAt ℝ 2 ψ₁ 0) (hψ₂ : ContDiffAt ℝ 2 ψ₂ 0)
    (h0₁ : ψ₁ 0 = 0) (h0₂ : ψ₂ 0 = 0) (hW₁ : ContDiffAt ℝ 2 W₁ z₁) (hW₂ : ContDiffAt ℝ 2 W₂ z₂)
    (hX₁ : ∀ w, ∃ r t : ℝ, w = r • e + t • deriv ψ₁ 0)
    (hX₂ : ∀ w, ∃ r t : ℝ, w = r • e + t • deriv ψ₂ 0)
    (hmax : IsLocalMax (fun p : ℝ × ℝ × ℝ =>
      W₂ (z₂ + (p.1 • e + ψ₂ p.2.2)) - W₁ (z₁ + (p.1 • e + ψ₁ p.2.1))) 0)
    (he : fderiv ℝ W₂ z₂ e = 0) :
    a₂ (fderiv ℝ (fderiv ℝ W₂) z₂) ≤ 0 ∨ 0 ≤ a₁ (fderiv ℝ (fderiv ℝ W₁) z₁) := by
  obtain ⟨-, -, h⟩ := hmax.second_deriv_two_point hψ₁ hψ₂ h0₁ h0₂ hW₁ hW₂ hX₁ hX₂ he
  exact h₁.nonpos_or_nonneg_of_two_point h₂
    (fderiv_fderiv_symm hW₁.eventually_differentiableAt hW₁.differentiableAt_fderiv)
    (fderiv_fderiv_symm hW₂.eventually_differentiableAt hW₂.differentiableAt_fderiv) hX₁ hX₂ h

/-! ### An example -/

section Example

local notation "P2" => EuclideanSpace ℝ (Fin 2)

/-- The derivatives of `α x² + β h²` on the plane. -/
private theorem hasFDerivAt_quadratic (α β : ℝ) (y : P2) :
    HasFDerivAt (fun y : P2 => α * y 0 ^ 2 + β * y 1 ^ 2)
      (((2 * α) • (EuclideanSpace.proj 0 : P2 →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj 0 : P2 →L[ℝ] ℝ)
        + (2 * β) • (EuclideanSpace.proj 1 : P2 →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj 1 : P2 →L[ℝ] ℝ)) y) y := by
  have h (i : Fin 2) : HasFDerivAt (fun y : P2 => y i) (EuclideanSpace.proj i : P2 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj i : P2 →L[ℝ] ℝ).hasFDerivAt
  refine ((((h 0).pow 2).const_mul α).add (((h 1).pow 2).const_mul β)).congr_fderiv ?_
  ext w
  simp
  ring

private theorem laplace_quadratic (α β : ℝ) (y : P2) :
    EllipticFunctional.laplace P2 (fderiv ℝ (fderiv ℝ fun y : P2 => α * y 0 ^ 2 + β * y 1 ^ 2) y) =
      2 * α + 2 * β := by
  have h := funext fun y => (hasFDerivAt_quadratic α β y).fderiv
  rw [h, ContinuousLinearMap.fderiv, EllipticFunctional.laplace_apply (EuclideanSpace.basisFun _ ℝ)]
  simp

/-- An example with curved lines: `W₁ = 2 x² + h²`, `W₂ = 2 x² - h²`, both points at the origin, and
the curves `t ↦ (r + t², t)`. All hypotheses of `IsLocalMax.elliptic_two_point` hold, with the
Laplace operator at both points. Since `Δ W₂ = 2 > 0`, the second alternative holds. -/
example : 0 ≤ EllipticFunctional.laplace P2
    (fderiv ℝ (fderiv ℝ fun y : P2 => 2 * y 0 ^ 2 + 1 * y 1 ^ 2) 0) := by
  set ψ : ℝ → P2 := fun t => !₂[t ^ 2, t]
  have hψ : ContDiff ℝ 2 ψ := (contDiff_piLp _).2 fun i => by fin_cases i <;> simp [ψ] <;> fun_prop
  have hd : deriv ψ 0 = !₂[(0 : ℝ), 1] := by
    refine HasDerivAt.deriv ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 =>
      ℝ).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_))
    fin_cases i
    · simpa using hasDerivAt_pow 2 (0 : ℝ)
    · simpa using hasDerivAt_id' (0 : ℝ)
  have hspan : ∀ w : P2, ∃ r t : ℝ, w = r • !₂[(1 : ℝ), 0] + t • deriv ψ 0 := fun w =>
    ⟨w 0, w 1, by rw [hd]; ext i; fin_cases i <;> simp⟩
  have hW (α β : ℝ) : ContDiffAt ℝ 2 (fun y : P2 => α * y 0 ^ 2 + β * y 1 ^ 2) 0 := by
    have (i : Fin 2) : ContDiff ℝ 2 (fun y : P2 => y i) :=
      (EuclideanSpace.proj i : P2 →L[ℝ] ℝ).contDiff
    exact ((contDiff_const.mul ((this 0).pow 2)).add
      (contDiff_const.mul ((this 1).pow 2))).contDiffAt
  have hmax : IsLocalMax (fun p : ℝ × ℝ × ℝ =>
      (fun y : P2 => 2 * y 0 ^ 2 + -1 * y 1 ^ 2) (0 + (p.1 • !₂[(1 : ℝ), 0] + ψ p.2.2)) -
        (fun y : P2 => 2 * y 0 ^ 2 + 1 * y 1 ^ 2) (0 + (p.1 • !₂[(1 : ℝ), 0] + ψ p.2.1))) 0 := by
    have hc : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 0, |2 * p.1 + p.2.1 ^ 2 + p.2.2 ^ 2| < 1 / 2 :=
      ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
        |2 * p.1 + p.2.1 ^ 2 + p.2.2 ^ 2|).tendsto' 0 0 (by simp)).eventually
          (gt_mem_nhds (by norm_num))
    filter_upwards [hc] with p hp
    obtain ⟨h1, h2⟩ := abs_lt.1 hp
    simp only [ψ, PiLp.add_apply, PiLp.smul_apply, zero_add, smul_eq_mul]
    simp
    nlinarith [mul_nonneg (sq_nonneg p.2.1)
        (by linarith : 0 ≤ 1 / 2 + (2 * p.1 + p.2.1 ^ 2 + p.2.2 ^ 2)),
      mul_nonneg (sq_nonneg p.2.2) (by linarith : 0 ≤ 1 / 2 - (2 * p.1 + p.2.1 ^ 2 + p.2.2 ^ 2))]
  have key := hmax.elliptic_two_point EllipticFunctional.ellipticFunctional_laplace
    EllipticFunctional.ellipticFunctional_laplace hψ.contDiffAt hψ.contDiffAt
    (by ext i; fin_cases i <;> simp [ψ]) (by ext i; fin_cases i <;> simp [ψ]) (hW 2 1)
    (hW 2 (-1)) hspan hspan
    (by rw [(hasFDerivAt_quadratic _ _ _).fderiv]; simp)
  exact key.resolve_left (by rw [laplace_quadratic]; norm_num)

end Example
