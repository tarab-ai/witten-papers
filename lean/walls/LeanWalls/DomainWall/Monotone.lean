/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.DomainWall.Bound
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Lemma 3.3: monotonicity of `g_R`

Context: pure mathematics (an elliptic equation of Monge-Ampere type, maximum principles).
Paper: `papers/domain-wall/domain-wall.tex`, Lemma 3.3 (label `l3`).

* `lemma_3_3_i`: `∂_x g_R ≤ 0` for `x > 0`, as in the paper.
* `lemma_3_3_star`: `g_R` does not decrease along the curves `x - c (h) = const` in `x ≥ 0`,
  `h ≥ 0`. This is not in the paper. It is proved with the maximum principle for a function of two
  points (`IsApprox.false_of_two_point`).
* `lemma_3_3_ii`: `∂_x g_R (x, 0)` is strictly decreasing.

Difference to the paper: the paper proves (ii) with sectors at a critical point, the Jordan curve
theorem and a count of boundary arcs (its remark (T)). Here the chords of `x ↦ g_R (x, 0)` are
compared with the solutions `-κ (x - c (h)) + C` in the strip between two curves
`x - c (h) = const`; `lemma_3_3_star` gives the inequality on these curves. The statement is the
one of the paper.
-/

open Filter Set Metric
open scoped Topology

namespace DomainWall

variable {a R : ℝ} {g : Plane → ℝ} {z : Plane}

/-! ### Lemma 3.3 (i) -/

/-- **Lemma 3.3 (i)**: `g_x ≤ 0` for `x > 0`. -/
theorem lemma_3_3_i (ha : 0 < a) (hR : √2 < R) (hg : IsApprox a R g) {z : Plane}
    (hz : z ∈ dom a R) (hx : 0 < z 0) : d1 0 g z ≤ 0 := by
  -- the comparison of `g (x, h)` with `g (2 l - x, h) = g (x - 2 l, h)` for `x > l`, `l = z 0`
  set p : Plane := !₂[2 * z 0, 0]
  have hp0 (y : Plane) : (y - p) 0 = y 0 - 2 * z 0 := by simp [p]
  have hp1 (y : Plane) : (y - p) 1 = y 1 := by simp [p]
  set Ω : Set Plane := dom a R ∩ {y | z 0 < y 0}
  have hΩ : IsOpen Ω := isOpen_dom.inter (isOpen_lt continuous_const (continuous_coord 0))
  have hΩb : Bornology.IsBounded Ω := (isBounded_dom ha hR).subset inter_subset_left
  have hΩc : closure Ω ⊆ closure (dom a R) ∩ {y | z 0 ≤ y 0} :=
    closure_minimal (fun y hy => ⟨subset_closure hy.1, (show z 0 < y 0 from hy.2).le⟩)
      (isClosed_closure.inter (isClosed_le continuous_const (continuous_coord 0)))
  have hsq {y : Plane} (hy : z 0 ≤ y 0) : (y 0 - 2 * z 0) ^ 2 ≤ y 0 ^ 2 := by nlinarith
  have hmem {y : Plane} (hy : y ∈ dom a R) (hy' : z 0 ≤ y 0) : y - p ∈ dom a R := by
    rw [mem_dom] at hy ⊢
    rw [hp0, hp1]
    linarith [hsq hy']
  have hmem' {y : Plane} (hy : y ∈ closure (dom a R)) (hy' : z 0 ≤ y 0) :
      y - p ∈ closure (dom a R) := by
    rw [mem_closure_dom ha hR] at hy ⊢
    rw [hp0, hp1]
    linarith [hsq hy']
  have hd : fderiv ℝ (fun y => g (y - p)) = fun y => fderiv ℝ g (y - p) :=
    funext fun y => fderiv_comp_sub p
  have hd2 (y : Plane) : fderiv ℝ (fderiv ℝ fun y => g (y - p)) y =
      fderiv ℝ (fderiv ℝ g) (y - p) := by
    rw [hd]
    exact fderiv_comp_sub p
  have key := comparison hΩ hΩb (u := g) (v := fun y => g (y - p)) (a := a)
    (hg.contDiffOn.mono inter_subset_left) (hg.continuousOn.mono (closure_mono inter_subset_left))
    (hg.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy =>
      hmem hy.1 (le_of_lt hy.2))
    (hg.continuousOn.comp (continuous_id.sub continuous_const).continuousOn fun y hy =>
      hmem' (hΩc hy).1 (hΩc hy).2)
    (fun y hy => hg.elliptic y hy.1)
    (fun y hy w hw => by
      rw [hd2]
      exact hg.elliptic _ (hmem hy.1 (le_of_lt hy.2)) w hw)
    (fun y hy => by
      have h1 : opE a (fun y => g (y - p)) y = opE a g (y - p) := by
        rw [opE_eq, opE_eq, formA, formA, hd2, hd]
      rw [h1, hg.eq _ (hmem hy.1 (le_of_lt hy.2)), hg.eq y hy.1])
    fun y hy => by
      have hyc := hΩc (frontier_subset_closure hy)
      rw [hΩ.frontier_eq] at hy
      by_cases hyd : y ∈ dom a R
      · -- the line `x = l`
        have h1 : y 0 = z 0 := le_antisymm (not_lt.1 fun h => hy.2 ⟨hyd, h⟩) hyc.2
        have h2 : y - p = !₂[-y 0, y 1] := by
          ext i
          fin_cases i
          · simp [hp0, h1]
            ring
          · simp [hp1]
        rw [h2, hg.even_x y hyc.1]
      · have h1 : y ∈ frontier (dom a R) := by
          rw [isOpen_dom.frontier_eq]
          exact ⟨hyc.1, hyd⟩
        have h2 := (hg.bounds _ (hmem' hyc.1 hyc.2)).1
        rw [hp1] at h2
        rw [hg.boundary y h1]
        exact h2
  -- the derivative at `x = l`
  set e : Plane := EuclideanSpace.single 0 1
  have h1 := ((hasDerivAt_line (hg.differentiableAt hz) e).sub
    (hasDerivAt_line (hg.differentiableAt hz) (-e))).tendsto_slope_zero_right
  have h2 : fderiv ℝ g z e - fderiv ℝ g z (-e) = 2 * d1 0 g z := by
    rw [map_neg, d1]
    ring
  rw [h2] at h1
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • e ∈ dom a R := by
    have h4 : Tendsto (fun t : ℝ => z + t • e) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => z + t • e := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    exact h4.eventually (isOpen_dom.mem_nhds hz)
  have h4 : 2 * d1 0 g z ≤ 0 := by
    refine le_of_tendsto h1 ?_
    filter_upwards [h3, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < t := ht0
    have e0 : (z + t • e) 0 = z 0 + t := by simp [e]
    have e1 : (z + t • e) 1 = z 1 := by simp [e]
    have h5 : z + t • e ∈ Ω := ⟨ht, show z 0 < (z + t • e) 0 by rw [e0]; linarith⟩
    have h6 := key _ (subset_closure h5)
    have h7 : z + t • e - p = !₂[-(z + t • -e) 0, (z + t • -e) 1] := by
      ext i
      fin_cases i
      · simp [p, e]
        ring
      · simp [p, e]
    have h8 : z + t • -e ∈ closure (dom a R) := by
      have h9 := hmem' (subset_closure ht) (by rw [e0]; linarith)
      rw [mem_closure_dom ha hR, h7] at h9
      rw [mem_closure_dom ha hR]
      have h10 : (!₂[-(z + t • -e) 0, (z + t • -e) 1] : Plane) 0 = -(z + t • -e) 0 := rfl
      have h11 : (!₂[-(z + t • -e) 0, (z + t • -e) 1] : Plane) 1 = (z + t • -e) 1 := rfl
      rwa [h10, h11, neg_sq] at h9
    rw [h7, hg.even_x _ h8] at h6
    simp only [zero_smul, add_zero, zero_add, smul_eq_mul, Pi.sub_apply, sub_self, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

/-! ### The solutions which are constant along the curves `x - c (h) = const` -/

/-- `V_κ = -κ (x - c (h)) + C`. -/
noncomputable def vk (a κ C : ℝ) (z : Plane) : ℝ := -κ * z 0 + (κ * cc a (z 1) + C)

theorem contDiff_cc (a : ℝ) : ContDiff ℝ 2 (cc a) := by
  unfold cc
  exact contDiff_const.mul (Real.contDiff_cosh.comp (by fun_prop))

theorem contDiff_vk (a κ C : ℝ) : ContDiff ℝ 2 (vk a κ C) :=
  contDiff_linear_add (φ := fun h => κ * cc a h + C) (-κ)
    ((contDiff_const.mul (contDiff_cc a)).add contDiff_const)

theorem opE_vk (ha : 0 < a) {κ : ℝ} (hκ : 0 ≤ κ) (C : ℝ) (z : Plane) : opE a (vk a κ C) z = 0 := by
  refine (opE_linear_add a (-κ) (φ := fun h => κ * cc a h + C)
    (fun h => ((hasDerivAt_cc ha.ne' h).const_mul κ).add_const C)
    ((hasDerivAt_sinh_div a (z 1)).const_mul κ)).trans ?_
  have h1 : (-κ) ^ 2 + (κ * Real.sinh (2 * z 1 / a)) ^ 2 = (κ * Real.cosh (2 * z 1 / a)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.cosh_sq]
    ring
  rw [h1, Real.sqrt_sq (mul_nonneg hκ (Real.cosh_pos _).le)]
  field_simp
  ring

theorem elliptic_vk (ha : 0 < a) {κ : ℝ} (hκ : 0 ≤ κ) (C : ℝ) (z : Plane) :
    Elliptic a (vk a κ C) z := by
  have h1 := Real.cosh_pos (2 * z 1 / a)
  have h2 := elliptic_linear_add ha (-κ) (φ := fun h => κ * cc a h + C)
    (fun h => ((hasDerivAt_cc ha.ne' h).const_mul κ).add_const C)
    ((hasDerivAt_sinh_div a (z 1)).const_mul κ) (by positivity)
  unfold vk
  exact h2

theorem cc_le_cc (ha : 0 < a) {s t : ℝ} (h : |s| ≤ |t|) : cc a s ≤ cc a t :=
  mul_le_mul_of_nonneg_left (cosh_le_cosh_div ha h) (by positivity)

theorem cc_lt_cc (ha : 0 < a) {s t : ℝ} (h : |s| < |t|) : cc a s < cc a t :=
  mul_lt_mul_of_pos_left (cosh_lt_cosh_div ha h) (by positivity)

theorem cc_neg (a h : ℝ) : cc a (-h) = cc a h := by
  rw [cc, cc, mul_neg, neg_div, Real.cosh_neg]

theorem cc_abs (a h : ℝ) : cc a |h| = cc a h := by
  rcases abs_choice h with h1 | h1 <;> rw [h1]
  exact cc_neg a h

/-- On the boundary `c = (a/4) (R² - x²)`. -/
theorem cc_of_eq {x h : ℝ} (hz : x ^ 2 + 2 * Real.cosh (2 * h / a) = R ^ 2) :
    cc a h = a / 4 * (R ^ 2 - x ^ 2) := by
  rw [cc, ← hz]
  ring

theorem IsApprox.apply_abs (hg : IsApprox a R g) {x h : ℝ}
    (hz : (!₂[x, h] : Plane) ∈ closure (dom a R)) : g !₂[x, |h|] = g !₂[x, h] := by
  rcases abs_choice h with h1 | h1 <;> rw [h1]
  exact hg.even_h _ hz

theorem mem_closure_dom' (ha : 0 < a) (hR : √2 < R) {x h : ℝ} :
    (!₂[x, h] : Plane) ∈ closure (dom a R) ↔ x ^ 2 + 2 * Real.cosh (2 * h / a) ≤ R ^ 2 :=
  mem_closure_dom ha hR

/-! ### Step A: the curves `x - c (h) = const` -/

/-- Step A, the second point on the boundary. -/
private theorem IsApprox.star_boundary (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R)
    {x h₁ h₂ : ℝ} (hx : 0 ≤ x) (hh : |h₁| ≤ |h₂|)
    (hz : (x + cc a h₂ - cc a h₁) ^ 2 + 2 * Real.cosh (2 * h₂ / a) = R ^ 2) :
    g !₂[x, h₁] ≤ g !₂[x + cc a h₂ - cc a h₁, h₂] := by
  set x₂ := x + cc a h₂ - cc a h₁ with hx₂
  have h1 := cc_le_cc ha hh
  have hx₂0 : 0 ≤ x₂ := by linarith
  have h2 : 0 < 2 + a * x₂ := by positivity
  set κ := a * x₂ / (2 + a * x₂) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set C := κ * (x₂ - cc a h₂) + (cc a h₂ - R) with hC
  have h3 : (!₂[x, h₁] : Plane) ∈ closure (dom a R) := by
    rw [mem_closure_dom' ha hR]
    have := cosh_le_cosh_div ha hh
    nlinarith
  have h4 := hg.le_of_frontier ha hR (contDiff_vk a κ C) (elliptic_vk ha hκ0 C) (opE_vk ha hκ0 C)
    (fun z hz' => ?_) h3
  · have h5 : g !₂[x₂, h₂] = cc a h₂ - R := hg.boundary _ ((mem_frontier_dom ha hR).2 hz)
    have h6 : vk a κ C !₂[x, h₁] = cc a h₂ - R := by
      have : vk a κ C !₂[x, h₁] = -κ * x + (κ * cc a h₁ + C) := rfl
      rw [this, hC, hx₂]
      ring
    linarith
  · have h5 : vk a κ C z - (cc a (z 1) - R) = a * (z 0 - x₂) ^ 2 / (2 * (2 + a * x₂)) := by
      rw [vk, hC, cc_of_eq hz', cc_of_eq hz, hκ]
      field_simp
      ring
    have h6 : 0 ≤ a * (z 0 - x₂) ^ 2 / (2 * (2 + a * x₂)) := by positivity
    linarith

theorem abs_coord_le (ha : 0 < a) (hR : √2 < R) (hz : z ∈ closure (dom a R)) :
    |z 0| ≤ R ∧ |z 1| ≤ a * R := by
  have hR0 : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  rw [mem_closure_dom ha hR] at hz
  have h2 := one_add_sq_div_two_le_cosh (2 * z 1 / a)
  refine ⟨abs_le_of_sq_le_sq (by nlinarith [Real.cosh_pos (2 * z 1 / a)]) hR0.le, ?_⟩
  have h4 : |2 * z 1 / a| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z 0)]) hR0.le
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_mul, abs_two] at h4
  nlinarith [abs_nonneg (z 1)]

theorem continuous_pair {X : Type*} [TopologicalSpace X] {f h : X → ℝ} (hf : Continuous f)
    (hh : Continuous h) : Continuous fun x => (!₂[f x, h x] : Plane) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hh

/-- The first point `(x, h₁)`, a function of `q = (x, h₁, h₂)`. -/
noncomputable def ζ₁ (q : ℝ × ℝ × ℝ) : Plane := !₂[q.1, q.2.1]

/-- The second point `(x + c (h₂) - c (h₁), h₂)`. -/
noncomputable def ζ₂ (a : ℝ) (q : ℝ × ℝ × ℝ) : Plane := !₂[q.1 + cc a q.2.2 - cc a q.2.1, q.2.2]

/-- The function whose maximum is studied. -/
noncomputable def starFun (a δ : ℝ) (g : Plane → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  g (ζ₁ q) - g (ζ₂ a q) + δ * (kk a (ζ₁ q) + kk a (ζ₂ a q))

@[simp] theorem ζ₁_zero (q : ℝ × ℝ × ℝ) : ζ₁ q 0 = q.1 := rfl

@[simp] theorem ζ₁_one (q : ℝ × ℝ × ℝ) : ζ₁ q 1 = q.2.1 := rfl

@[simp] theorem ζ₂_zero (q : ℝ × ℝ × ℝ) : ζ₂ a q 0 = q.1 + cc a q.2.2 - cc a q.2.1 := rfl

@[simp] theorem ζ₂_one (q : ℝ × ℝ × ℝ) : ζ₂ a q 1 = q.2.2 := rfl

theorem continuous_ζ₁ : Continuous ζ₁ := continuous_pair (by fun_prop) (by fun_prop)

theorem continuous_ζ₂ : Continuous (ζ₂ a) := by
  have hcc := (contDiff_cc a).continuous
  exact continuous_pair (by fun_prop) (by fun_prop)

theorem fderiv_kk_apply (a : ℝ) (z : Plane) :
    fderiv ℝ (kk a) z (EuclideanSpace.single 0 1) = kk a z / a ^ 2 * z 0 := by
  rw [fderiv_kk]
  simp [EuclideanSpace.inner_single_right]

theorem IsApprox.differentiableAt_add (hg : IsApprox a R g) (hz : z ∈ dom a R) (δ : ℝ) :
    DifferentiableAt ℝ (fun y => g y + δ * kk a y) z :=
  (hg.differentiableAt hz).add (((contDiff_kk a).differentiable (by simp) z).const_mul δ)

theorem IsApprox.fderiv_add_apply (hg : IsApprox a R g) (hz : z ∈ dom a R) (δ : ℝ) :
    fderiv ℝ (fun y => g y + δ * kk a y) z (EuclideanSpace.single 0 1) =
      d1 0 g z + δ * (kk a z / a ^ 2 * z 0) := by
  have hk := (contDiff_kk a).differentiable (by simp) z
  rw [fderiv_fun_add (hg.differentiableAt hz) (hk.const_mul δ), fderiv_const_mul hk,
    ← fderiv_kk_apply]
  rfl

/-- The derivative of `starFun` in `x`. -/
private theorem IsApprox.hasDerivAt_starFun (hg : IsApprox a R g) (δ : ℝ) {q : ℝ × ℝ × ℝ}
    (h₁ : ζ₁ q ∈ dom a R) (h₂ : ζ₂ a q ∈ dom a R) :
    HasDerivAt (fun t : ℝ => starFun a δ g (q.1 + t, q.2))
      ((d1 0 g (ζ₁ q) + δ * (kk a (ζ₁ q) / a ^ 2 * q.1)) -
        (d1 0 g (ζ₂ a q) + -δ * (kk a (ζ₂ a q) / a ^ 2 * ζ₂ a q 0))) 0 := by
  have h := (hasDerivAt_line (hg.differentiableAt_add h₁ δ) (EuclideanSpace.single 0 1)).sub
    (hasDerivAt_line (hg.differentiableAt_add h₂ (-δ)) (EuclideanSpace.single 0 1))
  rw [hg.fderiv_add_apply h₁, hg.fderiv_add_apply h₂, ζ₁_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have e1 : ζ₁ (q.1 + t, q.2) = ζ₁ q + t • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  have e2 : ζ₂ a (q.1 + t, q.2) = ζ₂ a q + t • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  simp only [starFun, e1, e2, Pi.sub_apply]
  ring

/-- Step A at an interior maximum: `starFun` has no local maximum with `x > 0` and `g_x ≤ 0` at the
second point. -/
private theorem IsApprox.star_interior (hg : IsApprox a R g) (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ × ℝ × ℝ} (h₁ : ζ₁ q ∈ dom a R) (h₂ : ζ₂ a q ∈ dom a R) (hx : 0 ≤ ζ₂ a q 0)
    (hneg : d1 0 g (ζ₂ a q) ≤ 0) (hmax : IsLocalMax (starFun a δ g) q) : False := by
  have h0 : Tendsto (fun t : ℝ => (q.1 + t, q.2)) (𝓝 0) (𝓝 q) := by
    have : Continuous fun t : ℝ => (q.1 + t, q.2) := by fun_prop
    exact this.tendsto' 0 _ (by simp)
  have h1 : IsLocalMax (fun t : ℝ => starFun a δ g (q.1 + t, q.2)) 0 := by
    filter_upwards [h0.eventually hmax] with t ht
    simpa using ht
  have h2 := h1.hasDerivAt_eq_zero (hg.hasDerivAt_starFun δ h₁ h₂)
  set κ := -(d1 0 g (ζ₂ a q) + -δ * (kk a (ζ₂ a q) / a ^ 2 * ζ₂ a q 0)) with hκ
  have hκ0 : 0 ≤ κ := by
    have h3 := kk_pos a (ζ₂ a q)
    have h4 : 0 ≤ δ * (kk a (ζ₂ a q) / a ^ 2 * ζ₂ a q 0) := by positivity
    rw [hκ]
    linarith
  have hV := contDiff_vk a κ 0
  have hcc := (contDiff_cc a).continuous
  refine hg.false_of_two_point ha hV (elliptic_vk ha hκ0 0) (opE_vk ha hκ0 0) h₂ h₁ hδ
    (q₁ := fun t => cc a (q.2.2 + t) - cc a q.2.2) (q₂ := fun t => cc a (q.2.1 + t) - cc a q.2.1)
    (((contDiff_cc a).comp (contDiff_const.add contDiff_id)).sub contDiff_const)
    (((contDiff_cc a).comp (contDiff_const.add contDiff_id)).sub contDiff_const)
    (by simp) (by simp) ?_ ?_
  · set θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
      (q.1 + p.1 + (cc a (q.2.1 + p.2.2) - cc a q.2.1), q.2.1 + p.2.2, q.2.2 + p.2.1)
    have h3 : Tendsto θ (𝓝 0) (𝓝 q) := by
      have : Continuous θ := by fun_prop
      exact this.tendsto' 0 _ (by simp [θ])
    have e1 (p : ℝ × ℝ × ℝ) :
        ζ₁ q + !₂[p.1 + (cc a (q.2.1 + p.2.2) - cc a q.2.1), p.2.2] = ζ₁ (θ p) := by
      ext i
      fin_cases i
      · simp [θ]
        ring
      · simp [θ]
    have e2 (p : ℝ × ℝ × ℝ) :
        ζ₂ a q + !₂[p.1 + (cc a (q.2.2 + p.2.1) - cc a q.2.2), p.2.1] = ζ₂ a (θ p) := by
      ext i
      fin_cases i
      · simp [θ]
        ring
      · simp [θ]
    have e3 (p : ℝ × ℝ × ℝ) : vk a κ 0 (ζ₁ p) = vk a κ 0 (ζ₂ a p) := by
      simp only [vk, ζ₁_zero, ζ₁_one, ζ₂_zero, ζ₂_one]
      ring
    have e4 : θ 0 = q := by simp [θ]
    filter_upwards [h3.eventually hmax] with p hp
    simp only [starFun] at hp
    simp only [e1, e2, e4, e3]
    linarith
  · have h3 : (fun y => g y - vk a κ 0 y + δ * kk a y) =
        fun y => (g y + δ * kk a y) - vk a κ 0 y := by
      funext y
      ring
    have h4 : fderiv ℝ (vk a κ 0) (ζ₁ q) (EuclideanSpace.single 0 1) = -κ := by
      have h5 := (hasFDerivAt_linear_add (z := ζ₁ q) (-κ) (φ := fun h => κ * cc a h + 0)
        (((hasDerivAt_cc ha.ne' (ζ₁ q 1)).const_mul κ).add_const 0)).fderiv
      unfold vk
      rw [h5]
      simp
    rw [h3, fderiv_fun_sub (hg.differentiableAt_add h₁ δ) (hV.differentiable (by simp) _),
      sub_apply, h4, hg.fderiv_add_apply h₁, ζ₁_zero, hκ]
    linarith

/-- The domain of the parameters in step A; here `h₁ < 0` is allowed. -/
private def starSet (a R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ |q.2.1| ≤ q.2.2 ∧ ζ₂ a q ∈ closure (dom a R)}

private theorem ζ₁_mem (ha : 0 < a) (hR : √2 < R) {q : ℝ × ℝ × ℝ} (hq : q ∈ starSet a R) :
    ζ₁ q ∈ closure (dom a R) := by
  obtain ⟨h1, h2, h3⟩ := hq
  have h4 := cosh_le_cosh_div ha (h2.trans (le_abs_self _))
  have h5 := cc_le_cc ha (h2.trans (le_abs_self _))
  rw [mem_closure_dom ha hR, ζ₂_zero, ζ₂_one] at h3
  rw [mem_closure_dom ha hR, ζ₁_zero, ζ₁_one]
  nlinarith

private theorem isCompact_starSet (ha : 0 < a) (hR : √2 < R) : IsCompact (starSet a R) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod
      ((isCompact_Icc (a := -(a * R)) (b := a * R)).prod
        (isCompact_Icc (a := -(a * R)) (b := a * R)))) ?_ fun q hq => ?_
  · have h1 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {q : ℝ × ℝ × ℝ | |q.2.1| ≤ q.2.2} := isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter (isClosed_closure.preimage continuous_ζ₂))
  · have h1 := abs_coord_le ha hR (ζ₁_mem ha hR hq)
    have h2 := abs_coord_le ha hR hq.2.2
    exact ⟨⟨hq.1, (abs_le.1 h1.1).2⟩, abs_le.1 h1.2, abs_le.1 h2.2⟩

/-- Step A: a maximum of `starFun` on `starSet` has `g (z₁) ≤ g (z₂)`. -/
private theorem IsApprox.star_max (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {δ : ℝ}
    (hδ : 0 < δ) {q : ℝ × ℝ × ℝ} (hq : q ∈ starSet a R)
    (hmax : ∀ p ∈ starSet a R, starFun a δ g p ≤ starFun a δ g q) : g (ζ₁ q) ≤ g (ζ₂ a q) := by
  by_contra! hval
  have hq₁ := ζ₁_mem ha hR hq
  obtain ⟨hx, ht, hq₂⟩ := hq
  have ht' : |q.2.1| < q.2.2 := by
    refine lt_of_le_of_ne ht fun h1 => ?_
    have h2 : ζ₂ a q = !₂[q.1, |q.2.1|] := by
      rw [ζ₂, ← h1, cc_abs, add_sub_cancel_right]
    rw [h2, hg.apply_abs hq₁] at hval
    exact lt_irrefl _ hval
  have hclt := cc_lt_cc ha (ht'.trans_le (le_abs_self _))
  have hx₂ : 0 < ζ₂ a q 0 := by
    rw [ζ₂_zero]
    linarith
  have hD₂ : ζ₂ a q ∈ dom a R := by
    by_contra h1
    have h2 : ζ₂ a q ∈ frontier (dom a R) := by
      rw [isOpen_dom.frontier_eq]
      exact ⟨hq₂, h1⟩
    rw [mem_frontier_dom ha hR, ζ₂_zero, ζ₂_one] at h2
    exact absurd hval (not_lt.2 (hg.star_boundary ha hR hx (ht.trans (le_abs_self _)) h2))
  have hD₁ : ζ₁ q ∈ dom a R := by
    have h2 := cosh_le_cosh_div ha (ht.trans (le_abs_self _))
    rw [mem_dom] at hD₂ ⊢
    rw [ζ₂_zero, ζ₂_one] at hD₂
    rw [ζ₁_zero, ζ₁_one]
    nlinarith
  have hloc : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 q, 0 ≤ p.1 → starFun a δ g p ≤ starFun a δ g q := by
    have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 q, |p.2.1| < p.2.2 := by
      have h2 : IsOpen {p : ℝ × ℝ × ℝ | |p.2.1| < p.2.2} := isOpen_lt (by fun_prop) (by fun_prop)
      exact h2.mem_nhds ht'
    filter_upwards [h1, continuous_ζ₂.continuousAt.eventually (isOpen_dom.mem_nhds hD₂)]
      with p h2 h3 h4
    exact hmax p ⟨h4, h2.le, subset_closure h3⟩
  have hneg := lemma_3_3_i ha hR hg hD₂ hx₂
  rcases hx.eq_or_lt with h0 | h0
  · -- the case `x = 0`
    have h1 : d1 0 g (ζ₁ q) = 0 := by
      have h2 := (hg.d1_neg_x hD₁).1
      have h3 : (!₂[-ζ₁ q 0, ζ₁ q 1] : Plane) = ζ₁ q := by
        ext i
        fin_cases i
        · simp [← h0]
        · simp
      rw [h3] at h2
      linarith
    have h2 := (hg.hasDerivAt_starFun δ hD₁ hD₂).tendsto_slope_zero_right
    have h3 : Tendsto (fun t : ℝ => (q.1 + t, q.2)) (𝓝[>] 0) (𝓝 q) := by
      have : Continuous fun t : ℝ => (q.1 + t, q.2) := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have h4 := le_of_tendsto (b := 0) h2 (by
      filter_upwards [h3.eventually hloc, self_mem_nhdsWithin] with t h4 h5
      have h5' : 0 < t := h5
      simp only [zero_add, add_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (h4 (by linarith))))
    have h5 : 0 < δ * (kk a (ζ₂ a q) / a ^ 2 * ζ₂ a q 0) := by
      have := kk_pos a (ζ₂ a q)
      positivity
    rw [h1, ← h0] at h4
    linarith
  · -- the case `x > 0`: a local maximum in three variables
    refine hg.star_interior ha hδ hD₁ hD₂ hx₂.le hneg ?_
    have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 q, 0 < p.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds h0
    filter_upwards [hloc, h1] with p h2 h3 using h2 h3.le

/-- **Step A** (the new step in the proof of (ii)): `g` does not decrease along the curves
`x - c (h) = const` in `x ≥ 0`, `h ≥ 0`. -/
theorem lemma_3_3_star (ha : 0 < a) (hR : √2 < R) (hg : IsApprox a R g) {x h₁ h₂ : ℝ} (hx : 0 ≤ x)
    (hh : 0 ≤ h₁) (hh' : h₁ ≤ h₂) (hz : !₂[x + cc a h₂ - cc a h₁, h₂] ∈ closure (dom a R)) :
    g !₂[x, h₁] ≤ g !₂[x + cc a h₂ - cc a h₁, h₂] := by
  by_contra! hcon
  have hpK : (x, h₁, h₂) ∈ starSet a R := ⟨hx, by simpa [abs_of_nonneg hh] using hh', hz⟩
  set m := g (ζ₁ (x, h₁, h₂)) - g (ζ₂ a (x, h₁, h₂)) with hm
  have hm0 : 0 < m := sub_pos.2 hcon
  have hDc := isCompact_closure_dom ha hR
  have hkc := (contDiff_kk a).continuous
  obtain ⟨B, hB⟩ := hDc.exists_bound_of_continuousOn hkc.continuousOn
  have hB' : ∀ z ∈ closure (dom a R), kk a z ≤ |B| + 1 := fun z hz => by
    have h1 := (le_abs_self _).trans ((hB z hz).trans (le_abs_self B))
    linarith
  set δ := m / (4 * (|B| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hΦc : ContinuousOn (starFun a δ g) (starSet a R) := by
    unfold starFun
    refine ((hg.continuousOn.comp continuous_ζ₁.continuousOn fun q hq => ζ₁_mem ha hR hq).sub
      (hg.continuousOn.comp continuous_ζ₂.continuousOn fun q hq => hq.2.2)).add ?_
    exact (continuous_const.mul ((hkc.comp continuous_ζ₁).add
      (hkc.comp continuous_ζ₂))).continuousOn
  obtain ⟨q, hqK, hqmax⟩ := (isCompact_starSet ha hR).exists_isMaxOn ⟨_, hpK⟩ hΦc
  have h1 := hg.star_max ha hR hδ hqK fun p hp => hqmax hp
  have h2 : starFun a δ g (x, h₁, h₂) ≤ starFun a δ g q := hqmax hpK
  have h3 : δ * (kk a (ζ₁ q) + kk a (ζ₂ a q)) ≤ m / 2 := by
    calc _ ≤ δ * ((|B| + 1) + (|B| + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hB' _ (ζ₁_mem ha hR hqK)) (hB' _ hqK.2.2)) hδ.le
      _ = m / 2 := by
        rw [hδdef]
        field_simp
        ring
  have h4 : 0 < δ * (kk a (ζ₁ (x, h₁, h₂)) + kk a (ζ₂ a (x, h₁, h₂))) :=
    mul_pos hδ (add_pos (kk_pos _ _) (kk_pos _ _))
  rw [starFun, starFun] at h2
  linarith

/-! ### Step B: the chords of `x ↦ g (x, 0)` -/

theorem mem_dom_axis (hR : √2 < R) {x : ℝ} (hx : 0 ≤ x) (hx' : x < √(R ^ 2 - 2)) :
    (!₂[x, 0] : Plane) ∈ dom a R := by
  have h1 := two_lt_sq hR
  have h2 : x ^ 2 < R ^ 2 - 2 := (Real.lt_sqrt hx).1 hx'
  change x ^ 2 + 2 * Real.cosh (2 * 0 / a) < R ^ 2
  rw [mul_zero, zero_div, Real.cosh_zero]
  linarith

theorem IsApprox.hasDerivAt_axis (hg : IsApprox a R g) {x : ℝ}
    (hz : (!₂[x, 0] : Plane) ∈ dom a R) :
    HasDerivAt (fun x : ℝ => g !₂[x, 0]) (d1 0 g !₂[x, 0]) x := by
  have h1 : HasDerivAt (fun x : ℝ => (!₂[x, 0] : Plane)) (EuclideanSpace.single 0 1) x := by
    have h2 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 =>
      ℝ).symm.hasFDerivAt.comp_hasDerivAt x (f := fun x : ℝ => ![x, 0]) (f' := ![1, 0])
        (hasDerivAt_pi.2 fun i => by
          fin_cases i
          · simpa using hasDerivAt_id' x
          · simpa using hasDerivAt_const x (0 : ℝ))
    refine h2.congr_deriv ?_
    ext i
    fin_cases i <;> simp
  exact (hg.differentiableAt hz).hasFDerivAt.comp_hasDerivAt x h1

theorem cc_zero (a : ℝ) : cc a 0 = a / 2 := by simp [cc]

/-- Every `x` with `x² ≤ R² - 2` is the coordinate of a point of `∂D_R`. -/
theorem exists_boundary (ha : 0 < a) {x : ℝ} (hx : x ^ 2 ≤ R ^ 2 - 2) :
    ∃ h : ℝ, x ^ 2 + 2 * Real.cosh (2 * h / a) = R ^ 2 := by
  refine ⟨a / 2 * Real.arcosh ((R ^ 2 - x ^ 2) / 2), ?_⟩
  have h1 : 2 * (a / 2 * Real.arcosh ((R ^ 2 - x ^ 2) / 2)) / a =
      Real.arcosh ((R ^ 2 - x ^ 2) / 2) := by field_simp
  rw [h1, Real.cosh_arcosh (by linarith)]
  ring

/-- Step A for a point `(x₀, 0)` of the axis. -/
theorem IsApprox.lateral (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hz : z ∈ closure (dom a R)) (h : z 0 - cc a (z 1) + cc a 0 = x₀) : g !₂[x₀, 0] ≤ g z := by
  have h1 : (!₂[z 0, z 1] : Plane) = z := by ext i; fin_cases i <;> rfl
  have h2 : x₀ + cc a |z 1| - cc a 0 = z 0 := by
    rw [cc_abs, ← h]
    ring
  have h3 : (!₂[z 0, |z 1|] : Plane) ∈ closure (dom a R) := by
    rw [mem_closure_dom ha hR] at hz
    rw [mem_closure_dom' ha hR]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (cosh_le_cosh_div ha (abs_abs _).le)
      zero_le_two) _).trans hz
  have h4 := lemma_3_3_star ha hR hg hx₀ le_rfl (abs_nonneg (z 1)) (by rwa [h2])
  rwa [h2, hg.apply_abs (by rwa [h1]), h1] at h4

/-- The end `x₀*` of the curve through `(x₀, 0)` on `∂D_R`. -/
theorem IsApprox.exists_end (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₀' : x₀ < √(R ^ 2 - 2)) :
    ∃ p : ℝ, 0 ≤ p ∧ p ^ 2 ≤ R ^ 2 - 2 ∧ p - a / 4 * (R ^ 2 - p ^ 2) + a / 2 = x₀ ∧
      g !₂[x₀, 0] ≤ a / 4 * (R ^ 2 - p ^ 2) - R := by
  have hR2 := two_lt_sq hR
  have h1 : x₀ ^ 2 < R ^ 2 - 2 := (Real.lt_sqrt hx₀).1 hx₀'
  have h2 := Real.sq_sqrt (by linarith : 0 ≤ R ^ 2 - 2)
  obtain ⟨p, hp, hp'⟩ := intermediate_value_Icc (f := fun p => p - a / 4 * (R ^ 2 - p ^ 2) + a / 2)
    hx₀'.le (by fun_prop) (show x₀ ∈ _ from ⟨by nlinarith, by rw [h2]; linarith⟩)
  have hp0 : 0 ≤ p := hx₀.trans hp.1
  have hp2 : p ^ 2 ≤ R ^ 2 - 2 := by
    rw [← h2]
    exact pow_le_pow_left₀ hp0 hp.2 2
  refine ⟨p, hp0, hp2, hp', ?_⟩
  obtain ⟨h, hh⟩ := exists_boundary ha hp2
  have h3 : (!₂[p, h] : Plane) ∈ frontier (dom a R) := (mem_frontier_dom ha hR).2 hh
  have h4 := hg.lateral ha hR hx₀ (frontier_subset_closure h3) (by
    change p - cc a h + cc a 0 = x₀
    rw [cc_of_eq hh, cc_zero, ← hp'])
  rw [hg.boundary _ h3] at h4
  change _ ≤ cc a h - R at h4
  rwa [cc_of_eq hh] at h4

/-- The part of `D_R` between the curves through `(x₀, 0)` and `(x₁, 0)`. -/
def strip (a R x₀ x₁ : ℝ) : Set Plane :=
  dom a R ∩ {z | z 0 - cc a (z 1) + cc a 0 ∈ Ioo x₀ x₁}

theorem continuous_xi (a : ℝ) : Continuous fun z : Plane => z 0 - cc a (z 1) + cc a 0 :=
  ((continuous_coord 0).sub ((contDiff_cc a).continuous.comp (continuous_coord 1))).add
    continuous_const

theorem isOpen_strip (a R x₀ x₁ : ℝ) : IsOpen (strip a R x₀ x₁) :=
  isOpen_dom.inter (isOpen_Ioo.preimage (continuous_xi a))

theorem closure_strip_subset (a R x₀ x₁ : ℝ) : closure (strip a R x₀ x₁) ⊆
    closure (dom a R) ∩ {z | z 0 - cc a (z 1) + cc a 0 ∈ Icc x₀ x₁} :=
  closure_minimal (fun _ hz => ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
    (isClosed_closure.inter (isClosed_Icc.preimage (continuous_xi a)))

theorem cosh_div_convex (a s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h h' : ℝ) :
    Real.cosh (2 * (s * h + t * h') / a) ≤
      s * Real.cosh (2 * h / a) + t * Real.cosh (2 * h' / a) := by
  have h1 := convexOn_exp.2 (mem_univ (2 * h / a)) (mem_univ (2 * h' / a)) hs ht hst
  have h2 := convexOn_exp.2 (mem_univ (-(2 * h / a))) (mem_univ (-(2 * h' / a))) hs ht hst
  simp only [smul_eq_mul] at h1 h2
  have e1 : s * (2 * h / a) + t * (2 * h' / a) = 2 * (s * h + t * h') / a := by ring
  have e2 : s * -(2 * h / a) + t * -(2 * h' / a) = -(2 * (s * h + t * h') / a) := by ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [Real.cosh_eq]
  linarith

/-- The strip is connected: it is the image of a convex set. -/
theorem isPreconnected_strip (ha : 0 < a) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x₁ : ℝ) :
    IsPreconnected (strip a R x₀ x₁) := by
  set Q : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo x₀ x₁ ∧
    (p.1 + cc a p.2 - cc a 0) ^ 2 + 2 * Real.cosh (2 * p.2 / a) < R ^ 2} with hQ
  have hcc := (contDiff_cc a).continuous
  have h1 : strip a R x₀ x₁ =
      (fun p : ℝ × ℝ => (!₂[p.1 + cc a p.2 - cc a 0, p.2] : Plane)) '' Q := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      refine ⟨(z 0 - cc a (z 1) + cc a 0, z 1), ⟨hz', ?_⟩, ?_⟩
      · have h2 : z 0 - cc a (z 1) + cc a 0 + cc a (z 1) - cc a 0 = z 0 := by ring
        simp only [h2]
        exact hz
      · ext i
        fin_cases i
        · change z 0 - cc a (z 1) + cc a 0 + cc a (z 1) - cc a 0 = z 0
          ring
        · rfl
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      refine ⟨hp', ?_⟩
      have h2 : p.1 + cc a p.2 - cc a 0 - cc a p.2 + cc a 0 = p.1 := by ring
      change p.1 + cc a p.2 - cc a 0 - cc a p.2 + cc a 0 ∈ Ioo x₀ x₁
      rwa [h2]
  have h0 (h : ℝ) : cc a 0 ≤ cc a h := cc_le_cc ha (by simp)
  have h2 : Convex ℝ Q := by
    rintro ⟨x, h⟩ ⟨hx, hxh⟩ ⟨x', h'⟩ ⟨hx', hxh'⟩ s t hs ht hst
    simp only at hx hxh hx' hxh'
    refine ⟨convex_Ioo x₀ x₁ hx hx' hs ht hst, ?_⟩
    change (s * x + t * x' + cc a (s * h + t * h') - cc a 0) ^ 2 +
      2 * Real.cosh (2 * (s * h + t * h') / a) < R ^ 2
    have h3 := cosh_div_convex a s t hs ht hst h h'
    have h4 : cc a (s * h + t * h') ≤ s * cc a h + t * cc a h' := by
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ a / 2)
      simp only [cc]
      linarith
    have h5 : 0 ≤ s * x + t * x' + cc a (s * h + t * h') - cc a 0 := by
      have := h0 (s * h + t * h')
      have h6 : 0 ≤ s * x := mul_nonneg hs (hx₀.trans hx.1.le)
      have h7 : 0 ≤ t * x' := mul_nonneg ht (hx₀.trans hx'.1.le)
      linarith
    set X := x + cc a h - cc a 0
    set X' := x' + cc a h' - cc a 0
    have h6 : s * x + t * x' + cc a (s * h + t * h') - cc a 0 ≤ s * X + t * X' := by
      have : s * X + t * X' = s * x + t * x' + (s * cc a h + t * cc a h') - (s + t) * cc a 0 := by
        simp only [X, X']
        ring
      rw [this, hst]
      linarith
    have h7 := pow_le_pow_left₀ h5 h6 2
    have h8 : (s * X + t * X') ^ 2 ≤ s * X ^ 2 + t * X' ^ 2 := by
      have : s * X ^ 2 + t * X' ^ 2 - (s * X + t * X') ^ 2 = s * t * (X - X') ^ 2 := by
        have ht' : t = 1 - s := by linarith
        rw [ht']
        ring
      have h9 : 0 ≤ s * t * (X - X') ^ 2 := by positivity
      linarith
    have h9 : s * (X ^ 2 + 2 * Real.cosh (2 * h / a)) + t * (X' ^ 2 + 2 * Real.cosh (2 * h' / a)) <
        R ^ 2 := by
      have h10 : R ^ 2 = s * R ^ 2 + t * R ^ 2 := by rw [← add_mul, hst, one_mul]
      rcases hs.eq_or_lt with h11 | h11
      · have : t = 1 := by linarith
        rw [← h11, this]
        linarith
      · have h12 := mul_lt_mul_of_pos_left hxh h11
        have h13 := mul_le_mul_of_nonneg_left hxh'.le ht
        linarith
    linarith
  rw [h1]
  exact h2.isPreconnected.image _ (continuous_pair (by fun_prop) (by fun_prop)).continuousOn

/-- The boundary value `ψ (x) = (1 - κ) (a/4) (R² - x²) + κ x - R` is strictly concave. -/
private theorem le_psi {κ C p q x : ℝ} (hpq : p < q)
    (hp : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - p ^ 2)) + κ * p - R)
    (hq : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - q ^ 2)) + κ * q - R) (hx : p ≤ x) (hx' : x ≤ q) :
    (1 - κ) * (a / 4) * ((q - x) * (x - p)) ≤
      (1 - κ) * (a / 4 * (R ^ 2 - x ^ 2)) + κ * x - R - C := by
  have h1 := mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hx')
  have h2 := mul_le_mul_of_nonneg_left hq (sub_nonneg.2 hx)
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hpq)
  nlinarith

/-- The comparison of `g` with `V_κ` in the strip: `V_κ ≤ g` on the boundary gives `V_κ ≤ g`, and
equality at one point gives equality everywhere. -/
private theorem IsApprox.strip_comparison (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R)
    {x₀ x₁ κ C : ℝ} (hx₀ : 0 ≤ x₀) (hκ0 : 0 ≤ κ)
    (hlat : ∀ z ∈ closure (dom a R), z 0 - cc a (z 1) + cc a 0 = x₀ ∨
      z 0 - cc a (z 1) + cc a 0 = x₁ → vk a κ C z ≤ g z)
    (hbd : ∀ z ∈ frontier (dom a R), z 0 - cc a (z 1) + cc a 0 ∈ Icc x₀ x₁ →
      vk a κ C z ≤ g z) :
    (∀ z ∈ closure (strip a R x₀ x₁), vk a κ C z ≤ g z) ∧
      ∀ z ∈ strip a R x₀ x₁, vk a κ C z = g z → EqOn (vk a κ C) g (closure (strip a R x₀ x₁)) := by
  set G := strip a R x₀ x₁
  have hG : IsOpen G := isOpen_strip a R x₀ x₁
  have hGD : G ⊆ dom a R := inter_subset_left
  have hV := contDiff_vk a κ C
  have hle := comparison hG ((isBounded_dom ha hR).subset hGD) (u := vk a κ C) (v := g) (a := a)
    hV.contDiffOn hV.continuous.continuousOn
    (hg.contDiffOn.mono hGD) (hg.continuousOn.mono (closure_mono hGD))
    (fun z _ => elliptic_vk ha hκ0 C z) (fun z hz => hg.elliptic z (hGD hz))
    (fun z hz => by rw [hg.eq z (hGD hz), opE_vk ha hκ0]) fun z hz => by
      obtain ⟨h1, h2⟩ := closure_strip_subset a R x₀ x₁ (frontier_subset_closure hz)
      rw [hG.frontier_eq] at hz
      by_cases hzD : z ∈ dom a R
      · refine hlat z h1 ?_
        by_contra! h4
        exact hz.2 ⟨hzD, lt_of_le_of_ne h2.1 h4.1.symm, lt_of_le_of_ne h2.2 h4.2⟩
      · refine hbd z ?_ h2
        rw [isOpen_dom.frontier_eq]
        exact ⟨h1, hzD⟩
  refine ⟨hle, fun z hz h => ?_⟩
  have h3 := strong_comparison hG (isPreconnected_strip ha hx₀ x₁)
    hV.contDiffOn (hg.contDiffOn.mono hGD)
    (fun z _ => elliptic_vk ha hκ0 C z) (fun z hz => hg.elliptic z (hGD hz))
    (fun z hz => by rw [hg.eq z (hGD hz), opE_vk ha hκ0]) (fun z hz => hle z (subset_closure hz))
    hz h
  exact h3.of_subset_closure hV.continuous.continuousOn (hg.continuousOn.mono (closure_mono hGD))
    subset_closure subset_rfl

/-- The coordinate `x` of a boundary point is determined by its curve `x - c (h) = const`. -/
private theorem le_of_xi_le (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s - a / 4 * (R ^ 2 - s ^ 2) + a / 2 ≤ t - a / 4 * (R ^ 2 - t ^ 2) + a / 2) : s ≤ t := by
  by_contra! hcon
  have : 0 < (s - t) * (1 + a / 4 * (s + t)) := mul_pos (sub_pos.2 hcon) (by positivity)
  nlinarith

/-- The part of `∂D_R` between the two curves: there `g - V_κ` is strictly concave in `x`. -/
private theorem IsApprox.boundary_gap (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R)
    {x₀ x₁ p q κ C : ℝ} (hx₀ : 0 ≤ x₀) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p < q)
    (hp : p - a / 4 * (R ^ 2 - p ^ 2) + a / 2 = x₀) (hq : q - a / 4 * (R ^ 2 - q ^ 2) + a / 2 = x₁)
    (hψp : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - p ^ 2)) + κ * p - R)
    (hψq : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - q ^ 2)) + κ * q - R) (hz : z ∈ frontier (dom a R))
    (hz' : z 0 - cc a (z 1) + cc a 0 ∈ Icc x₀ x₁) : p ≤ z 0 ∧ z 0 ≤ q ∧
      (1 - κ) * (a / 4) * ((q - z 0) * (z 0 - p)) ≤ g z - vk a κ C z := by
  have h1 := (mem_frontier_dom ha hR).1 hz
  have h2 := cc_of_eq h1
  have h3 : 0 ≤ z 0 := by
    have : cc a 0 ≤ cc a (z 1) := cc_le_cc ha (by simp)
    linarith [hz'.1]
  rw [h2, cc_zero] at hz'
  have h4 : p ≤ z 0 := le_of_xi_le ha hp0 h3 (by rw [hp]; exact hz'.1)
  have h5 : z 0 ≤ q := le_of_xi_le ha h3 hq0 (by rw [hq]; exact hz'.2)
  refine ⟨h4, h5, (le_psi hpq hψp hψq h4 h5).trans (le_of_eq ?_)⟩
  rw [hg.boundary z hz, vk, h2]
  ring

/-- `g` is not equal to `V_κ` on the closure of the strip: the boundary point over the middle of
`[p, q]`. -/
private theorem IsApprox.not_eqOn_strip (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R)
    {x₀ x₁ p q κ C : ℝ} (hx₀ : 0 ≤ x₀) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p < q) (hκ : κ < 1)
    (hq2 : q ^ 2 ≤ R ^ 2 - 2)
    (hp : p - a / 4 * (R ^ 2 - p ^ 2) + a / 2 = x₀) (hq : q - a / 4 * (R ^ 2 - q ^ 2) + a / 2 = x₁)
    (hψp : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - p ^ 2)) + κ * p - R)
    (hψq : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - q ^ 2)) + κ * q - R) :
    ¬ EqOn (vk a κ C) g (closure (strip a R x₀ x₁)) := fun h4 => by
  set y₀ := (p + q) / 2 with hy₀
  obtain ⟨t, ht⟩ := exists_boundary (R := R) ha (x := y₀) (by nlinarith)
  have h5 : (!₂[y₀, t] : Plane) ∈ frontier (dom a R) := (mem_frontier_dom ha hR).2 ht
  have h6 : y₀ - cc a t + cc a 0 ∈ Ioo x₀ x₁ := by
    rw [cc_of_eq ht, cc_zero, ← hp, ← hq]
    have h7 : 0 < (q - p) / 2 * (1 + a / 4 * (y₀ + p)) :=
      mul_pos (by linarith) (by positivity)
    have h8 : 0 < (q - p) / 2 * (1 + a / 4 * (q + y₀)) :=
      mul_pos (by linarith) (by positivity)
    constructor <;> simp only [hy₀] at h7 h8 ⊢ <;> nlinarith
  have h7 : (!₂[y₀, t] : Plane) ∈ closure (strip a R x₀ x₁) := by
    have h8 : IsOpen {z : Plane | z 0 - cc a (z 1) + cc a 0 ∈ Ioo x₀ x₁} :=
      isOpen_Ioo.preimage (continuous_xi a)
    rw [strip, inter_comm]
    refine h8.inter_closure ⟨?_, frontier_subset_closure h5⟩
    exact h6
  have h8 := (hg.boundary_gap ha hR hx₀ hp0 hq0 hpq hp hq hψp hψq h5
    (Ioo_subset_Icc_self h6)).2.2
  rw [h4 h7, sub_self] at h8
  have h9 : 0 < (1 - κ) * (a / 4) * ((q - y₀) * (y₀ - p)) := by
    refine mul_pos (mul_pos (by linarith) (by positivity)) (mul_pos ?_ ?_) <;>
    · rw [hy₀]
      linarith
  exact absurd h9 (not_lt.2 h8)

/-- **Step B**: `x ↦ g (x, 0)` is above its chords on `[0, x_R)`. -/
private theorem IsApprox.lt_chord (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {x₀ x x₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₁ < √(R ^ 2 - 2)) (h₀ : x₀ < x) (h₁ : x < x₁) {κ : ℝ}
    (hκ : g !₂[x₁, 0] = g !₂[x₀, 0] - κ * (x₁ - x₀)) :
    g !₂[x₀, 0] - κ * (x - x₀) < g !₂[x, 0] := by
  have h01 := h₀.trans h₁
  have hax {y : ℝ} (hy : y ∈ Icc x₀ x₁) : (!₂[y, 0] : Plane) ∈ dom a R :=
    mem_dom_axis hR (hx₀.trans hy.1) (hy.2.trans_lt hx₁)
  -- `0 ≤ κ < 1`
  obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => g !₂[x, 0])
    (fun x => d1 0 g !₂[x, 0]) h01
    (fun y hy => (hg.hasDerivAt_axis (hax hy)).continuousAt.continuousWithinAt)
    fun y hy => hg.hasDerivAt_axis (hax (Ioo_subset_Icc_self hy))
  have hyD := hax (Ioo_subset_Icc_self hy)
  have hκ' : d1 0 g !₂[y, 0] = -κ := by
    rw [hy', hκ, div_eq_iff (sub_pos.2 h01).ne']
    ring
  have hκ0 : 0 ≤ κ := by
    have := lemma_3_3_i ha hR hg hyD (hx₀.trans_lt hy.1)
    linarith
  have hκ1 : κ < 1 := by
    have := (abs_lt.1 (lemma_3_2 ha hR hg hyD).2.2.1).1
    linarith
  -- the ends of the two curves on the boundary
  obtain ⟨p, hp0, -, hp, hpg⟩ := hg.exists_end ha hR hx₀ (h01.trans hx₁)
  obtain ⟨q, hq0, hq2, hq, hqg⟩ := hg.exists_end ha hR (hx₀.trans h01.le) hx₁
  have hpq : p < q := lt_of_le_of_ne
      (le_of_xi_le (R := R) ha hp0 hq0 (by rw [hp, hq]; exact h01.le)) fun h => by
    rw [h] at hp
    linarith
  set C := g !₂[x₀, 0] + κ * (x₀ - cc a 0) with hC
  have hC' : C = g !₂[x₁, 0] + κ * (x₁ - cc a 0) := by
    rw [hκ, hC]
    ring
  have hψp : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - p ^ 2)) + κ * p - R := by
    rw [hC, cc_zero]
    nlinarith
  have hψq : C ≤ (1 - κ) * (a / 4 * (R ^ 2 - q ^ 2)) + κ * q - R := by
    rw [hC', cc_zero]
    nlinarith
  have hVz (z : Plane) : vk a κ C z = C - κ * (z 0 - cc a (z 1) + cc a 0) + κ * cc a 0 := by
    rw [vk]
    ring
  have hV₀ : C - κ * x₀ + κ * cc a 0 = g !₂[x₀, 0] := by
    rw [hC]
    ring
  have hV₁ : C - κ * x₁ + κ * cc a 0 = g !₂[x₁, 0] := by
    rw [hC']
    ring
  -- the comparison in the strip
  obtain ⟨hle, heq⟩ := hg.strip_comparison ha hR (x₁ := x₁) (C := C) hx₀ hκ0
    (fun z hz h => by
      rcases h with h | h
      · rw [hVz, h, hV₀]
        exact hg.lateral ha hR hx₀ hz h
      · rw [hVz, h, hV₁]
        exact hg.lateral ha hR (hx₀.trans h01.le) hz h) fun z hz h => by
      obtain ⟨h4, h5, h6⟩ := hg.boundary_gap ha hR hx₀ hp0 hq0 hpq hp hq hψp hψq hz h
      have h7 : 0 ≤ (1 - κ) * (a / 4) * ((q - z 0) * (z 0 - p)) :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity))
          (mul_nonneg (by linarith) (by linarith))
      linarith
  set G := strip a R x₀ x₁
  have hxG : (!₂[x, 0] : Plane) ∈ G := by
    refine ⟨hax ⟨h₀.le, h₁.le⟩, ?_⟩
    change x - cc a 0 + cc a 0 ∈ Ioo x₀ x₁
    rw [sub_add_cancel]
    exact ⟨h₀, h₁⟩
  have hVx : vk a κ C !₂[x, 0] = g !₂[x₀, 0] - κ * (x - x₀) := by
    change -κ * x + (κ * cc a 0 + C) = _
    rw [hC]
    ring
  have h1 := hle _ (subset_closure hxG)
  rw [hVx] at h1
  refine lt_of_le_of_ne h1 fun h2 => ?_
  -- equality at one point: equality in the strip, and on its closure
  exact hg.not_eqOn_strip ha hR hx₀ hp0 hq0 hpq hκ1 hq2 hp hq hψp hψq
    (heq _ hxG (by rw [hVx, h2]))

/-- **Lemma 3.3 (ii)**: `g_x (x, 0)` is strictly decreasing on `(-x_R, x_R)`, `x_R² = R² - 2`. -/
theorem lemma_3_3_ii (ha : 0 < a) (hR : √2 < R) (hg : IsApprox a R g) :
    StrictAntiOn (fun x => d1 0 g !₂[x, 0]) (Ioo (-√(R ^ 2 - 2)) √(R ^ 2 - 2)) := by
  set r := √(R ^ 2 - 2)
  have h1 : StrictConcaveOn ℝ (Ico 0 r) fun x : ℝ => g !₂[x, 0] := by
    refine strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ico 0 r)
      fun {x y z} hx hz hxy hyz => ?_
    set κ := -((g !₂[z, 0] - g !₂[x, 0]) / (z - x)) with hκ
    have hzx : z - x ≠ 0 := (sub_pos.2 (hxy.trans hyz)).ne'
    have h2 : g !₂[z, 0] = g !₂[x, 0] - κ * (z - x) := by
      rw [hκ]
      field_simp
      ring
    have h3 := hg.lt_chord ha hR hx.1 hz.2 hxy hyz h2
    rw [div_lt_div_iff₀ (sub_pos.2 hyz) (sub_pos.2 hxy), h2]
    nlinarith [mul_lt_mul_of_pos_right h3 (sub_pos.2 (hxy.trans hyz))]
  have hmem {x : ℝ} (hx : x ∈ Ico 0 r) : (!₂[x, 0] : Plane) ∈ dom a R := mem_dom_axis hR hx.1 hx.2
  have h2 : StrictAntiOn (fun x => d1 0 g !₂[x, 0]) (Ico 0 r) := by
    have h3 := StrictConcaveOn.strictAntiOn_deriv h1 fun x hx =>
      (hg.hasDerivAt_axis (hmem hx)).differentiableAt
    exact h3.congr fun x hx => (hg.hasDerivAt_axis (hmem hx)).deriv
  -- the derivative is odd
  have hodd {x : ℝ} (hx : x ∈ Ico 0 r) : d1 0 g !₂[-x, 0] = -d1 0 g !₂[x, 0] :=
    (hg.d1_neg_x (hmem hx)).1
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
  simp only
  have h0 : d1 0 g !₂[(0 : ℝ), 0] = 0 := by
    have h3 := hodd (x := 0) ⟨le_rfl, by linarith⟩
    rw [neg_zero] at h3
    linarith
  rcases le_or_gt 0 x with h3 | h3
  · exact h2 ⟨h3, hx'⟩ ⟨h3.trans hxy.le, hy'⟩ hxy
  · have hx2 : -x ∈ Ico 0 r := ⟨by linarith, by linarith⟩
    have h4 := hodd hx2
    rw [neg_neg] at h4
    rcases le_or_gt 0 y with h5 | h5
    · have h6 := h2 ⟨le_rfl, by linarith⟩ hx2 (by linarith : 0 < -x)
      have h7 := h2.antitoneOn ⟨le_rfl, by linarith⟩ (⟨h5, hy'⟩ : y ∈ Ico 0 r) h5
      simp only [h0] at h6 h7
      linarith
    · have hy2 : -y ∈ Ico 0 r := ⟨by linarith, by linarith⟩
      have h6 := h2 hy2 hx2 (by linarith)
      have h7 := hodd hy2
      rw [neg_neg] at h7
      simp only at h6
      linarith

end DomainWall
