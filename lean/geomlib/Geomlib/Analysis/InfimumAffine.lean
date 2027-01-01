/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

/-!
# The infimum of a family of affine functions, without minimisers

Let `A i, B i ≥ 0` and `K X = inf_i (A i + X B i)` for `X > 0`. If a minimiser `i` exists for every
`X` and depends well on `X`, then `K' X = B i`. Here no minimiser is assumed. It is enough that the
value of `A` is almost the same for all almost minimisers: then `K` is continuously differentiable.

## Main statements

* `concaveOn_of_isGLB_affine`: `K` is concave.
* `exists_hasDerivAt_of_isGLB_affine`: the values `A i` of almost minimisers for `X` have a limit
  `N X`, `N` is continuous, and `K' X = (K X - N X) / X`.
* `convexOn_of_tangent_le_left`: a differentiable function on `(0, ∞)` that lies above each of its
  tangents on the left of the point of contact is convex.
-/

open Set Filter
open scoped Topology

section Infimum

variable {ι : Type*} {A B : ι → ℝ} {K : ℝ → ℝ}

/-- An infimum of affine functions is concave. -/
theorem concaveOn_of_isGLB_affine
    (hK : ∀ X > 0, IsGLB (range fun i => A i + X * B i) (K X)) : ConcaveOn ℝ (Ioi 0) K := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  refine (hK _ h1).2 ?_
  rintro _ ⟨i, rfl⟩
  have h2 := (hK x hx).1 ⟨i, rfl⟩
  have h3 := (hK y hy).1 ⟨i, rfl⟩
  simp only [smul_eq_mul] at h2 h3 ⊢
  have h4 := add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h3 hb)
  refine h4.trans_eq ?_
  linear_combination A i * hab

private theorem exists_le_add (hK : ∀ X > 0, IsGLB (range fun i => A i + X * B i) (K X)) {X ε : ℝ}
    (hX : 0 < X) (hε : 0 < ε) : ∃ i, A i + X * B i ≤ K X + ε := by
  obtain ⟨_, ⟨i, rfl⟩, -, h⟩ := (hK X hX).exists_between (lt_add_of_pos_right (K X) hε)
  exact ⟨i, h.le⟩

/-- An almost minimiser for `X` is an almost minimiser for every `X₀` near `X`. -/
theorem eventually_almost_minimiser (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hK : ∀ X > 0, IsGLB (range fun i => A i + X * B i) (K X)) {X₀ ε : ℝ} (hX₀ : 0 < X₀)
    (hε : 0 < ε) :
    ∀ᶠ X in 𝓝 X₀, ∀ i, A i + X * B i ≤ K X + ε / 2 → A i + X₀ * B i ≤ K X₀ + ε := by
  obtain ⟨j, hj⟩ := exists_le_add hK hX₀ (by positivity : 0 < ε / 8)
  have h0 : 0 ≤ K X₀ :=
    (hK X₀ hX₀).2 (by rintro _ ⟨i, rfl⟩; exact add_nonneg (hA i) (mul_nonneg hX₀.le (hB i)))
  set C := 2 * (K X₀ + ε) / X₀ with hC
  have hC0 : 0 ≤ C := by positivity
  have hb := hB j
  have h1 {r : ℝ} (hr : 0 < r) : ∀ᶠ X in 𝓝 X₀, |X - X₀| < r := by
    filter_upwards [Metric.ball_mem_nhds X₀ hr] with X hX using hX
  filter_upwards [h1 (by positivity : 0 < X₀ / 2), h1 (by positivity : 0 < ε / (8 * (B j + 1))),
    h1 (by positivity : 0 < ε / (4 * (C + 1)))] with X g1 g2 g3 i hi
  have g4 : X₀ / 2 < X := by linarith [(abs_lt.1 g1).1]
  rw [lt_div_iff₀ (by positivity)] at g2 g3
  have g5 := (hK X (by linarith)).1 ⟨j, rfl⟩
  simp only at g5
  have g6 : (X - X₀) * B j ≤ |X - X₀| * B j := by gcongr; exact le_abs_self _
  have g7 : |X - X₀| * B j ≤ ε / 8 := by nlinarith [abs_nonneg (X - X₀)]
  have g8 : B i ≤ C := by
    rw [hC, le_div_iff₀ hX₀]
    nlinarith [hA i, hB i]
  have g9 : (X₀ - X) * B i ≤ |X - X₀| * C := by
    rw [abs_sub_comm]
    exact mul_le_mul (le_abs_self _) g8 (hB i) (abs_nonneg _)
  nlinarith [abs_nonneg (X - X₀)]

/-- **The derivative of an infimum of affine functions, without minimisers.** Let `K X` be the
infimum of `A i + X * B i`, and let the values `A i` of almost minimisers for the same `X` be almost
the same. Then these values have a limit `N X`, the function `N` is continuous, and `K` has the
derivative `(K X - N X) / X`, which is the limit of `B i`. -/
theorem exists_hasDerivAt_of_isGLB_affine (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hK : ∀ X > 0, IsGLB (range fun i => A i + X * B i) (K X))
    (h : ∀ X > 0, ∀ η > 0, ∃ ε > 0, ∀ i j, A i + X * B i ≤ K X + ε → A j + X * B j ≤ K X + ε →
      |A i - A j| ≤ η) :
    ∃ N : ℝ → ℝ, ContinuousOn N (Ioi 0) ∧ (∀ X > 0, HasDerivAt K ((K X - N X) / X) X) ∧
      ∀ X > 0, ∀ η > 0, ∃ ε > 0, ∀ i, A i + X * B i ≤ K X + ε → |A i - N X| ≤ η := by
  -- the limit of `A` along almost minimisers
  have h1 : ∀ X > 0, ∃ n : ℝ, ∀ η > 0, ∃ ε > 0, ∀ i, A i + X * B i ≤ K X + ε → |A i - n| ≤ η := by
    intro X hX
    have g1 (k : ℕ) : ∃ i, A i + X * B i ≤ K X + 1 / ((k : ℝ) + 1) :=
      exists_le_add hK hX (by positivity)
    choose i hi using g1
    have g2 : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, A (i k) + X * B (i k) ≤ K X + ε := by
      intro ε hε
      filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε] with k hk
      linarith [hi k]
    have g3 : CauchySeq fun k => A (i k) := by
      refine Metric.cauchySeq_iff'.2 fun η hη => ?_
      obtain ⟨ε, hε, g4⟩ := h X hX (η / 2) (by positivity)
      obtain ⟨n, hn⟩ := eventually_atTop.1 (g2 ε hε)
      refine ⟨n, fun m hm => ?_⟩
      rw [Real.dist_eq]
      linarith [g4 _ _ (hn m hm) (hn n le_rfl)]
    obtain ⟨n, hn⟩ := cauchySeq_tendsto_of_complete g3
    refine ⟨n, fun η hη => ?_⟩
    obtain ⟨ε, hε, g4⟩ := h X hX η hη
    refine ⟨ε, hε, fun j hj => ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub hn).abs) ?_
    filter_upwards [g2 ε hε] with k hk using g4 j (i k) hj hk
  choose! N hN using h1
  refine ⟨N, fun X₀ hX₀ => ContinuousAt.continuousWithinAt ?_, fun X₀ hX₀ => ?_, hN⟩
  · have hX₀' : 0 < X₀ := hX₀
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨ε, hε, g1⟩ := hN X₀ hX₀ (η / 3) (by positivity)
    filter_upwards [eventually_almost_minimiser hA hB hK hX₀ hε, Ioi_mem_nhds hX₀'] with X g2 hX
    obtain ⟨ε', hε', g3⟩ := hN X hX (η / 3) (by positivity)
    obtain ⟨i, hi⟩ := exists_le_add hK hX (by positivity : 0 < min (ε / 2) ε')
    have g4 := abs_le.1 (g1 i (g2 i (hi.trans (by gcongr; exact min_le_left _ _))))
    have g5 := abs_le.1 (g3 i (hi.trans (by gcongr; exact min_le_right _ _)))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    obtain ⟨ε₁, hε₁, g1⟩ := hN X₀ hX₀ (c * X₀ / 2) (by positivity)
    set ε := min ε₁ (c * X₀ / 2) with hεdef
    have hε : 0 < ε := by positivity
    set M := (K X₀ - N X₀) / X₀ with hM
    have hM' : X₀ * M = K X₀ - N X₀ := by rw [hM]; field_simp
    -- `B` of an almost minimiser for `X₀` is near `M`
    have g2 : ∀ i, A i + X₀ * B i ≤ K X₀ + ε → |B i - M| ≤ c := by
      intro i hi
      have g3 := abs_le.1 (g1 i (hi.trans (by gcongr; exact min_le_left _ _)))
      have g4 := (hK X₀ hX₀).1 ⟨i, rfl⟩
      simp only at g4
      have g5 : ε ≤ c * X₀ / 2 := min_le_right _ _
      have g6 : |X₀ * (B i - M)| ≤ X₀ * c := by
        rw [abs_le]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hX₀] at g6
      exact le_of_mul_le_mul_left g6 hX₀
    have g3 : ∀ i, |B i - M| ≤ c → ∀ X, |(X - X₀) * (B i - M)| ≤ c * |X - X₀| := by
      intro i hi X
      rw [abs_mul, mul_comm]
      gcongr
    filter_upwards [eventually_almost_minimiser hA hB hK hX₀ hε, Ioi_mem_nhds hX₀] with X g4 hX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    refine le_of_forall_pos_le_add fun τ hτ => abs_le.2 ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := exists_le_add hK hX (by positivity : 0 < min τ (ε / 2))
      have g5 := g4 i (hi.trans (by gcongr; exact min_le_right _ _))
      have g6 := abs_le.1 (g3 i (g2 i g5) X)
      have g7 := (hK X₀ hX₀).1 ⟨i, rfl⟩
      simp only at g7
      have g8 : min τ (ε / 2) ≤ τ := min_le_left _ _
      nlinarith
    · obtain ⟨i, hi⟩ := exists_le_add hK hX₀ (by positivity : 0 < min τ ε)
      have g5 := hi.trans (by gcongr; exact min_le_right _ _ : K X₀ + min τ ε ≤ K X₀ + ε)
      have g6 := abs_le.1 (g3 i (g2 i g5) X)
      have g7 := (hK X hX).1 ⟨i, rfl⟩
      simp only at g7
      have g8 : min τ ε ≤ τ := min_le_left _ _
      nlinarith

end Infimum

/-- **A differentiable function that lies above its tangents on the left is convex.** It is enough
to compare the value at `x` with the tangent at `y` for `x < y`. -/
theorem convexOn_of_tangent_le_left {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ s, ∀ y ∈ s, x < y → f y + f' y * (x - y) ≤ f x) : ConvexOn ℝ s f := by
  refine convexOn_of_slope_mono_adjacent hs fun {x y z} hx hz hxy hyz => ?_
  by_contra! hneg
  have hss : Icc x z ⊆ s := hs.ordConnected.out hx hz
  -- `g` is the difference of `f` and the chord from `x` to `z`
  set m := (f z - f x) / (z - x) with hm
  set g : ℝ → ℝ := fun w => f w - f x - m * (w - x) with hg
  have hxz : 0 < z - x := by linarith
  have hm' : m * (z - x) = f z - f x := by rw [hm]; field_simp
  have hgc : ContinuousOn g (Icc x z) := fun w hw =>
    (((hf w (hss hw)).continuousAt.sub continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt
  have hgx : g x = 0 := by simp [hg]
  have hgz : g z = 0 := by simp only [hg]; linarith
  have hgy : 0 < g y := by
    have h1 : 0 < y - x := by linarith
    have h2 : 0 < z - y := by linarith
    rw [div_lt_div_iff₀ h2 h1] at hneg
    have h3 : 0 < (z - x) * g y := by
      simp only [hg]
      have h4 : (z - x) * (f y - f x - m * (y - x)) =
          (z - x) * (f y - f x) - (m * (z - x)) * (y - x) := by ring
      rw [h4, hm']
      nlinarith
    exact pos_of_mul_pos_right h3 hxz.le
  obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hxy.le, hyz.le⟩ hgc
  have h1 : 0 < g w := hgy.trans_le (hmax ⟨hxy.le, hyz.le⟩)
  have h2 : x < w := lt_of_le_of_ne hw.1 fun h => by rw [← h, hgx] at h1; exact h1.false
  have h3 : w < z := lt_of_le_of_ne hw.2 fun h => by rw [h, hgz] at h1; exact h1.false
  have h4 : HasDerivAt g (f' w - m) w := by
    have h5 := ((hf w (hss hw)).sub_const (f x)).sub
      (((hasDerivAt_id w).sub_const x).const_mul m)
    rw [mul_one] at h5
    exact h5
  have h5 : f' w - m = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds h2 h3)).hasDerivAt_eq_zero h4
  have h6 := h x hx w (hss hw) h2
  have h7 : f' w = m := by linarith
  simp only [hg] at h1
  rw [h7] at h6
  linarith
