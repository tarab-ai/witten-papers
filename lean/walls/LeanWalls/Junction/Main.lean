/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.Junction.CoreEnd

/-!
# Three walls that meet: the four-fold

Context: pure mathematics (calibrated submanifolds of dimension 4 with an isolated singular orbit).
Paper: `papers/junction/junction.tex`, Theorem 1.2 (label `t:main`).

* `theorem_1_2_geometry`: parts (a), (b), (c) for a slice `g` which is close to an approximate
  solution `f`: the four-fold is immersed, does not meet `c₀`, is closed with `c₀`, has one tangent
  cone at every point of `c₀`, once, and has the symmetries.
* The cone of Harvey and Lawson, turned by the circle action, satisfies the hypotheses.

Differences to the paper.
* Part (b) is corrected. The paper says that the tangent cone at every point of `c₀` is
  `C_HL × ℝ`. At the point with `Im s = σ` it is the image of `C_HL × ℝ` under the circle action
  with the angle `σ`. This is a congruent cone, but in general another one (for example for
  `σ = 1/2`).
* The four-fold is described by its preimage in the universal cover `ℂ⁴` of `X`. The identifications
  of the parameters are a part of the conclusion.
* Part (d) of Theorem 1.2, the walls `W_a` and the rates are not in Lean.
-/

open Set Filter
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### Theorem 1.2, the geometric part -/

/-- **Theorem 1.2, geometric part**, for one four-fold. Let `f` be a slice which is `μ N` for
`t ≤ t₁`, `N = e^t y`, whose distance from `c₀` is at least `c μ e^t`, and let `g` be a slice which
is close to `f` on the scale `ℓ`, with the gain `e^{0.22 t}` at the cone. Then the orbit of `g`
under the circle is an immersion which does not meet `c₀`; with `c₀` it is closed, has the cone of
Harvey and Lawson times `ℝ` as its tangent cone at every point of `c₀`, once, and is invariant. -/
theorem theorem_1_2_geometry {y : ℝ × E2 → E7} (hy : ContDiff ℝ 1 y) {Cy : ℝ}
    (hyends : ∀ t ≤ 0, ∀ x, ‖y (t, x) - linkHL x‖ ≤ Cy * Real.exp (0.22 * t) ∧
      ‖pd 0 y (t, x)‖ ≤ Cy * Real.exp (0.22 * t) ∧
      ∀ k, ‖dd k (fun x => y (t, x)) x - dd k linkHL x‖ ≤ Cy * Real.exp (0.22 * t))
    {μ t₁ : ℝ} (hμ : 0 < μ) {f g : ℝ × E2 → X8} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgG : ∀ t, IsEquivariantX fun x => g (t, x))
    (hfimm : ∀ p, LinearIndependent ℝ fun i => fderiv ℝ (sweep f) p (dir4 i))
    (hfN : ∀ p, p.1 ≤ t₁ → f p = slice ((μ * Real.exp p.1) • y p))
    {ℓ : ℝ × E2 → ℝ} {Cℓ c κ : ℝ} (hℓ : ∀ p, ℓ p ≤ Cℓ * (μ * Real.exp p.1)) (hκ : 0 ≤ κ)
    (hdist : ∀ p, ∀ σ : ℝ, c * (μ * Real.exp p.1) ≤
      ‖f p - EuclideanSpace.single 3 (σ * Complex.I)‖) (hκ1 : κ < 1) (hκc : κ * Cℓ < c)
    (hclose : ∀ p, ‖g p - f p‖ ≤ κ * min 1 (Real.exp (0.22 * p.1)) * ℓ p ∧
      ∀ (α : ℝ) (w : (ℝ × E2) × ℝ), ‖fderiv ℝ (sweep g) (p, α) w - fderiv ℝ (sweep f) (p, α) w‖ ≤
        κ * min 1 (Real.exp (0.22 * p.1)) * ‖fderiv ℝ (sweep f) (p, α) w‖) :
    let S := range (fun p : ((ℝ × E2) × ℝ) × ℤ => sweep g p.1 + p.2 • period) ∪ core₀
    (∀ p, LinearIndependent ℝ fun i => fderiv ℝ (sweep g) p (dir4 i)) ∧
      (∀ t x α k, sweep g ((t, x + latT k), α) = sweep g ((t, x), α)) ∧
      (∀ t x α, sweep g ((t, rotT x), α) + period = sweep g ((t, x), α + 2 * Real.pi / 3)) ∧
      (∀ p, sweep g p ∉ core₀) ∧ IsClosed S ∧
      (∀ p, (c - κ * Cℓ) * (μ * Real.exp p.1.1) ≤ √(‖sweep g p 0‖ ^ 2 + ‖sweep g p 1‖ ^ 2
        + ‖sweep g p 2‖ ^ 2 + (sweep g p 3).re ^ 2)) ∧
      (∀ σ : ℝ, IsTangentCone S (EuclideanSpace.single 3 (σ * Complex.I)) (circ4 σ '' coneR)) ∧
      IsOnceNearCore (sweep g) ∧
      symZ '' S = S ∧ symR₁ '' S = S ∧ symR₂ '' S = S ∧ ∀ α, circ4 α '' S = S := by
  have hC : TendsToLink y atBot linkHL := by
    intro δ hδ
    have h1 : Tendsto (fun t => Cy * Real.exp (0.22 * t)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 0.22))).const_mul Cy
    filter_upwards [h1.eventually_lt_const hδ, eventually_le_atBot 0] with t h2 ht x
    obtain ⟨h3, h4, h5⟩ := hyends t ht x
    exact ⟨h3.trans_lt h2, h4.trans_lt h2, fun k => (h5 k).trans_lt h2⟩
  have hr (t : ℝ) : 0 < μ * Real.exp t := mul_pos hμ (Real.exp_pos t)
  have hmin (t : ℝ) : 0 < min 1 (Real.exp (0.22 * t)) := lt_min one_pos (Real.exp_pos _)
  -- the correction, on the scale `μ e^t`
  have h1 (p) : ‖g p - f p‖ ≤ min 1 (Real.exp (0.22 * p.1)) * (κ * Cℓ) * (μ * Real.exp p.1) := by
    refine (hclose p).1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hℓ p) (mul_nonneg hκ (hmin p.1).le)
    linarith
  have hCℓ : 0 ≤ κ * Cℓ := by
    have h2 := (norm_nonneg _).trans (h1 0)
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h2 (hr _)) (hmin _)
  have hdg (p) : (c - κ * Cℓ) * (μ * Real.exp p.1) ≤ coreDist (g p) := by
    have h2 := hdist p (f p 3).im
    rw [single_eq, ← coreDist_eq] at h2
    have h3 := (abs_le.1 (abs_coreDist_sub_le (g p) (f p))).1
    have h4 : ‖g p - f p‖ ≤ κ * Cℓ * (μ * Real.exp p.1) := (h1 p).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hCℓ (min_le_left _ _)) (hr _).le)
    linarith
  have hk : Tendsto (fun t => Real.exp (0.22 * t) * (κ * Cℓ + κ)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 0.22))).mul_const (κ * Cℓ + κ)
  have h2 (p) : ‖g p - f p‖ ≤ Real.exp (0.22 * p.1) * (κ * Cℓ + κ) * (μ * Real.exp p.1) :=
    (h1 p).trans (mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right _ _) (by linarith) hCℓ
      (Real.exp_pos _).le) (hr _).le)
  have hlimg : TendsToCone g μ := by
    intro δ hδ
    filter_upwards [hk.eventually_lt_const (half_pos hδ), hC (δ / 2) (half_pos hδ),
      eventually_le_atBot t₁] with t h3 h4 h5 x
    have h6 : ‖f (t, x) - slice ((μ * Real.exp t) • linkHL x)‖ ≤ δ / 2 * (μ * Real.exp t) := by
      rw [hfN _ h5, slice_smul, slice_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (hr t).le,
        ← sliceL_apply, ← sliceL_apply, ← map_sub, sliceL.norm_map, mul_comm]
      exact mul_le_mul_of_nonneg_right (h4 x).1.le (hr t).le
    have h7 := norm_sub_le_norm_sub_add_norm_sub (g (t, x)) (f (t, x))
      (slice ((μ * Real.exp t) • linkHL x))
    have h8 := (h2 (t, x)).trans (mul_le_mul_of_nonneg_right h3.le (hr t).le)
    linarith
  have hblow : TendsToBlow g μ := by
    refine (tendsToBlow hy hC hμ hfN).of_close hf hg hμ hk h2 fun p α w => ?_
    refine ((hclose p).2 α w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_comm κ]
    exact mul_le_mul (min_le_right _ _) (by linarith) hκ (Real.exp_pos _).le
  have hc' : 0 < c - κ * Cℓ := sub_pos.2 hκc
  have hd0 (p : (ℝ × E2) × ℝ) : (c - κ * Cℓ) * (μ * Real.exp p.1.1) ≤ coreDist (sweep g p) := by
    rw [sweep, coreDist_circ4]; exact hdg _
  intro S
  have hS : S = swept g := rfl
  rw [hS]
  refine ⟨fun p => ?_, sweep_periodic hgG, sweep_rot hgG, fun p hp => ?_,
    isClosed_swept hgG hμ hc' hdg hlimg hg.continuous, hd0, fun σ => ?_,
    isOnceNearCore hg hgG hμ hc' hdg hlimg hblow, symZ_image hgG, symR₁_image hgG, symR₂_image hgG,
    circ4_image hgG⟩
  · refine linearIndependent_dir4.2
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun w hw => ?_))
    have h3 : fderiv ℝ (sweep g) p w = 0 := hw
    have h4 := (hclose p.1).2 p.2 w
    rw [h3, zero_sub, norm_neg] at h4
    have h5 := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hκ (min_le_left 1 (Real.exp (0.22 * p.1.1))))
      (norm_nonneg (fderiv ℝ (sweep f) (p.1, p.2) w))
    have h6 : ‖fderiv ℝ (sweep f) (p.1, p.2) w‖ = 0 := by
      nlinarith [norm_nonneg (fderiv ℝ (sweep f) (p.1, p.2) w)]
    exact linearIndependent_dir4.1 (hfimm p) ((norm_eq_zero.1 h6).trans (map_zero _).symm)
  · have h3 := hd0 p
    rw [coreDist_eq_zero.2 hp] at h3
    exact absurd h3 (not_le.2 (mul_pos hc' (hr _)))
  · rw [single_eq]
    exact isTangentCone_swept hgG hμ hc' hdg hlimg σ

/-! ### Example: the cone, turned by the circle action -/

/-- The cone of Harvey and Lawson in the slice. -/
noncomputable def turned (p : ℝ × E2) : X8 := slice (expMul (fun p => linkHL p.2) p)

/-- The hypotheses of `theorem_1_2_geometry` hold for the turned cone, with `f = g`, `μ = 1`,
`ℓ = e^t`, `c = 1` and `κ = 0`. -/
example : (∀ p, LinearIndependent ℝ fun i => fderiv ℝ (sweep turned) p (dir4 i)) ∧
    IsClosed (swept turned) ∧
      (∀ σ : ℝ, IsTangentCone (swept turned) (EuclideanSpace.single 3 (σ * Complex.I))
        (circ4 σ '' coneR)) ∧ IsOnceNearCore (sweep turned) := by
  have hy : ContDiff ℝ 1 fun p : ℝ × E2 => linkHL p.2 := contDiff_linkHL.comp contDiff_snd
  have ht : ContDiff ℝ 1 turned := sliceL.contDiff.comp contDiff_cone
  have hn (p : ℝ × E2) : ‖expMul (fun p => linkHL p.2) p‖ = Real.exp p.1 := by
    rw [norm_expMul, norm_linkHL, mul_one]
  have h := theorem_1_2_geometry (y := fun p => linkHL p.2) hy (Cy := 0) (fun t _ x => by
      refine ⟨by simp, by simp [pd_cone], fun k => by simp⟩) (t₁ := 0) one_pos ht ht
    (fun t => (isEquivariant_linkHL.const_smul (Real.exp t)).slice)
    (fun p => linearIndependent_dir4.2 (injective_fderiv_sweep_slice
      (contDiff_cone.differentiable one_ne_zero) linearIndependent_cone p))
    (fun p _ => by rw [one_mul]; rfl) (ℓ := fun p => Real.exp p.1) (Cℓ := 1) (c := 1) (κ := 0)
    (fun p => by simp) le_rfl (fun p σ => by
      rw [single_eq, one_mul, one_mul]
      refine le_trans (le_of_eq ?_) (coreDist_le (turned p) σ)
      rw [turned, coreDist_slice, hn]) one_pos (by simp) (fun p => by simp)
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

end Junction
