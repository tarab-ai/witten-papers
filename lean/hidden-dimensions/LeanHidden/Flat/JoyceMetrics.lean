/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.AverageWave
import LeanHidden.Flat.Joyce

/-!
# The best diagonal metric for the group of Joyce

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 7, the sentence after Proposition 7.4: "A
computation over the finite list of modes and the vertices of one polyhedron shows that no other
diagonal metric gives more for this group." The diagonal metrics are `∑ aᵢ² dxᵢ²` with `aᵢ > 0`, and
the orbifold is `ℝ⁷ / joyceGroup a`.

## The proof

Let `μ = λ₁ / 4π²` and `yᵢ = 1 / aᵢ²`. The functions `cos (2π xᵢ)` for `i = 4, …, 7`,
`cos (4π xᵢ)` for `i = 1, 2, 3`, `sin (2π x₂) sin (2π x₃)` and `cos (2π x₁) cos (2π x₃)` are
invariant, so `μ` is at most `yᵢ` for `i ≥ 4`, at most `4 y₁`, `4 y₂`, `4 y₃`, and at most
`y₂ + y₃` and `y₁ + y₃`. It follows that `y₁ ⋯ y₇ ≥ (3/64) μ⁷`, and `V² = 1 / (64 y₁ ⋯ y₇)`.

## Main statements

* `eigenvalue_joyceGroup_le`: the bound of `λ₁` from one mode.
* `mass_joyceGroup_le`: `m ≤ 2π · 3^(-1/14)` for every diagonal metric.
* `mass_joyceGroup_le_mass_joyce`: so the metric of Proposition 7.4 is the best one.
* `exists_eq_mul_joyceMetric`: the maximum is attained only for the multiples of this metric.
-/

open Module Real MeasureTheory Set LatticeFourier
open scoped RealInnerProductSpace

namespace FlatOrbifold

variable {a : Fin 7 → ℝ}

/-- **The bound from one mode**: `k` is the frequency in the coordinates `xᵢ`, and `u / 4` is a
point at which the exponential has the same value for all eight products. -/
theorem eigenvalue_joyceGroup_le (ha : ∀ i, 0 < a i) (k u : Fin 7 → ℤ) (hk : k ≠ 0)
    (h : ∀ p : Fin 8, (4 : ℤ) ∣
      ∑ i, k i * (joyceSign₈ p i * u i + 2 * joyceShift₈ p i) - ∑ i, k i * u i) :
    eigenvalue (joyceGroup a) 1 ≤ 4 * π ^ 2 * ∑ i, (k i / a i) ^ 2 := by
  have := isCrystallographic_joyceGroup ha
  let ξ : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun i => k i / a i
  let x : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun i => a i * (u i / 4)
  have h1 : ‖ξ‖ ^ 2 = ∑ i, (k i / a i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ξ, Real.norm_eq_abs, sq_abs]
  have h2 : ξ ≠ 0 := fun h0 => hk (funext fun i => by
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 7) => v i) h0
    simpa [ξ, (ha i).ne'] using h3)
  rw [← h1]
  refine eigenvalue_one_le_of_forall_wave_eq (joyceGroup a)
    ((mem_dual_joyceGroup ha).2 ⟨k, fun i => rfl⟩) h2 (x := x) fun γ hγ => ?_
  obtain ⟨p, l, hp⟩ := mem_joyceGroup.1 hγ
  obtain ⟨c, hc⟩ := h p
  have h3 : ⟪ξ, γ x⟫ = ⟪ξ, x⟫ + (c + ∑ i, k i * l i : ℤ) := by
    have hc' := congrArg (fun n : ℤ => (n : ℝ)) hc
    push_cast at hc'
    rw [← Finset.sum_sub_distrib] at hc'
    rw [PiLp.inner_apply, PiLp.inner_apply, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    push_cast
    rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
    refine mul_left_cancel₀ (four_ne_zero (α := ℝ)) ?_
    rw [← hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (ha i).ne'
    rw [hp]
    simp [ξ, x]
    field_simp
    ring
  rw [wave, wave, h3, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨c + ∑ i, k i * l i, by push_cast; ring⟩

/-- The inequality between the seven numbers `yᵢ = 1 / aᵢ²`. -/
private theorem product_le {μ y₁ y₂ y₃ : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 4 * y₁) (h2 : μ ≤ 4 * y₂)
    (h3 : μ ≤ 4 * y₃) (h23 : μ ≤ y₂ + y₃) (h13 : μ ≤ y₁ + y₃) :
    3 / 64 * μ ^ 3 ≤ y₁ * y₂ * y₃ ∧
      (y₁ * y₂ * y₃ = 3 / 64 * μ ^ 3 → y₁ = μ / 4 ∧ y₂ = μ / 4 ∧ y₃ = 3 / 4 * μ) := by
  have h12' : (μ / 4) * (μ / 4) ≤ y₁ * y₂ := by gcongr <;> linarith
  have hy1 : 0 < y₁ := by linarith
  have hy2 : 0 < y₂ := by linarith
  have hy3 : 0 < y₃ := by linarith
  -- `y₁ y₂ = μ²/16` only for `y₁ = y₂ = μ/4`
  have key : y₁ * y₂ ≤ μ / 4 * (μ / 4) → y₁ = μ / 4 ∧ y₂ = μ / 4 := fun h =>
    ⟨by nlinarith, by nlinarith⟩
  rcases le_total y₃ (3 / 4 * μ) with h | h
  · have h4 : (μ - y₃) * (μ - y₃) ≤ y₁ * y₂ := by gcongr <;> linarith
    have h5 : (μ - y₃) * (μ - y₃) * y₃ ≤ y₁ * y₂ * y₃ := by gcongr
    have h6 : (μ - y₃) * (μ - y₃) * y₃ - 3 / 64 * μ ^ 3 =
        (3 / 4 * μ - y₃) * (y₃ * (5 / 4 * μ - y₃) - μ ^ 2 / 16) := by ring
    have h7 : 0 < y₃ * (5 / 4 * μ - y₃) - μ ^ 2 / 16 := by nlinarith
    have h8 : 0 ≤ 3 / 4 * μ - y₃ := by linarith
    refine ⟨by nlinarith [mul_nonneg h8 h7.le], fun h9 => ?_⟩
    have h10 : y₃ = 3 / 4 * μ := by
      by_contra h11
      have h12 : 0 < 3 / 4 * μ - y₃ := h8.lt_of_ne fun h => h11 (by linarith)
      nlinarith [mul_pos h12 h7]
    rw [h10] at h9
    have h11 := key (by nlinarith)
    exact ⟨h11.1, h11.2, h10⟩
  · have h5 : μ / 4 * (μ / 4) * (3 / 4 * μ) ≤ y₁ * y₂ * y₃ := by gcongr
    refine ⟨by linarith, fun h9 => ?_⟩
    have h10 : y₃ = 3 / 4 * μ := by
      by_contra h11
      have h12 : 3 / 4 * μ < y₃ := h.lt_of_ne fun h => h11 h.symm
      nlinarith [mul_pos hμ hμ, mul_le_mul_of_nonneg_right h12' hy3.le]
    rw [h10] at h9
    have h11 := key (by nlinarith)
    exact ⟨h11.1, h11.2, h10⟩

/-- The seven inequalities for `λ₁`, and the volume. -/
private theorem prod_and_eq (ha : ∀ i, 0 < a i) :
    3 / 64 * (eigenvalue (joyceGroup a) 1 / (4 * π ^ 2)) ^ 7 ≤ (∏ i, a i ^ 2)⁻¹ ∧
      ((∏ i, a i ^ 2)⁻¹ = 3 / 64 * (eigenvalue (joyceGroup a) 1 / (4 * π ^ 2)) ^ 7 →
        ∃ c > 0, a = fun i => c * joyceMetric i) := by
  have := isCrystallographic_joyceGroup ha
  have hπ : 0 < 4 * π ^ 2 := by positivity
  set μ := eigenvalue (joyceGroup a) 1 / (4 * π ^ 2) with hμdef
  have hμ : 0 < μ := div_pos (eigenvalue_one_pos _) hπ
  set y : Fin 7 → ℝ := fun i => (a i ^ 2)⁻¹ with hy
  have hy0 : ∀ i, 0 < y i := fun i => inv_pos.2 (pow_pos (ha i) 2)
  have h1 (k u : Fin 7 → ℤ) (hk : k ≠ 0) (h : ∀ p : Fin 8, (4 : ℤ) ∣
      ∑ i, k i * (joyceSign₈ p i * u i + 2 * joyceShift₈ p i) - ∑ i, k i * u i) :
      μ ≤ ∑ i, (k i : ℝ) ^ 2 * y i := by
    rw [hμdef, div_le_iff₀' hπ]
    refine (eigenvalue_joyceGroup_le ha k u hk h).trans_eq ?_
    simp only [hy, div_eq_mul_inv, mul_pow, inv_pow]
  have e0 := h1 ![2, 0, 0, 0, 0, 0, 0] 0 (by decide) (by decide +kernel)
  have e1 := h1 ![0, 2, 0, 0, 0, 0, 0] 0 (by decide) (by decide +kernel)
  have e2 := h1 ![0, 0, 2, 0, 0, 0, 0] 0 (by decide) (by decide +kernel)
  have e3 := h1 ![0, 0, 0, 1, 0, 0, 0] 0 (by decide) (by decide +kernel)
  have e4 := h1 ![0, 0, 0, 0, 1, 0, 0] 0 (by decide) (by decide +kernel)
  have e5 := h1 ![0, 0, 0, 0, 0, 1, 0] 0 (by decide) (by decide +kernel)
  have e6 := h1 ![0, 0, 0, 0, 0, 0, 1] 0 (by decide) (by decide +kernel)
  have e12 := h1 ![0, 1, 1, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 0, 0] (by decide) (by decide +kernel)
  have e02 := h1 ![1, 0, 1, 0, 0, 0, 0] 0 (by decide) (by decide +kernel)
  simp only [Fin.sum_univ_seven] at e0 e1 e2 e3 e4 e5 e6 e12 e02
  norm_num at e0 e1 e2 e3 e4 e5 e6 e12 e02
  have hprod : (∏ i, a i ^ 2)⁻¹ = y 0 * y 1 * y 2 * ((y 3 * y 4) * (y 5 * y 6)) := by
    rw [← Finset.prod_inv_distrib, Fin.prod_univ_seven]
    simp only [hy]
    ring
  obtain ⟨p1, p2⟩ := product_le hμ e0 e1 e2 e12 e02
  have p34 : μ * μ ≤ y 3 * y 4 := by gcongr
  have p56 : μ * μ ≤ y 5 * y 6 := by gcongr
  have p3 : (μ * μ) * (μ * μ) ≤ (y 3 * y 4) * (y 5 * y 6) := by gcongr
  have hQ : 3 / 64 * μ ^ 7 = 3 / 64 * μ ^ 3 * ((μ * μ) * (μ * μ)) := by ring
  rw [hprod, hQ]
  have hy' := hy0 0
  have hy1' := hy0 1
  have hy2' := hy0 2
  have hy3' := hy0 3
  have hy4' := hy0 4
  have hy5' := hy0 5
  have hy6' := hy0 6
  refine ⟨by gcongr, fun h => ?_⟩
  obtain ⟨q1, q2⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos p1 p3 (by positivity)
    (by positivity)).1 h.symm
  obtain ⟨r0, r1, r2⟩ := p2 q1.symm
  obtain ⟨q34, q56⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos p34 p56 (by positivity)
    (by positivity)).1 q2
  obtain ⟨r3, r4⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos e3 e4 hμ hy4').1 q34
  obtain ⟨r5, r6⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos e5 e6 hμ hy6').1 q56
  have hs := Real.sq_sqrt hμ.le
  have hs0 : 0 < √μ := Real.sqrt_pos.2 hμ
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨1 / √μ, by positivity, funext fun i => ?_⟩
  refine (sq_eq_sq₀ (ha i).le (mul_pos (by positivity) (joyceMetric_pos i)).le).1 ?_
  have hi : a i ^ 2 = (y i)⁻¹ := (inv_inv _).symm
  rw [hi, mul_pow, div_pow, hs]
  fin_cases i <;> simp [joyceMetric, r0, r1, r2, ← r3, ← r4, ← r5, ← r6, div_pow, h3] <;>
    field_simp <;> norm_num

/-- The 14th power of `m`. -/
private theorem mass_pow (ha : ∀ i, 0 < a i) [IsCrystallographic (joyceGroup a)] :
    massNumber 7 (Orbifold (joyceGroup a)) ^ 14 =
      (4 * π ^ 2) ^ 7 / 64 * ((eigenvalue (joyceGroup a) 1 / (4 * π ^ 2)) ^ 7 * ∏ i, a i ^ 2) := by
  have h0 := eigenvalue_nonneg (joyceGroup a) 1
  have h1 : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  have h2 : (((∏ i, a i) / 8) ^ (1 / (7 : ℕ) : ℝ)) ^ 7 = (∏ i, a i) / 8 := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  rw [massNumber_orbifold _ (by norm_num), mass, volume_joyceGroup ha, finrank_euclideanSpace_fin,
    mul_pow, show (14 : ℕ) = 2 * 7 from rfl, pow_mul, Real.sq_sqrt h0, mul_comm 2 7, pow_mul, h2,
    Finset.prod_pow]
  field_simp
  norm_num

/-- The 14th power of the bound. -/
private theorem bound_pow : (2 * π * 3 ^ (-(1 / 14) : ℝ)) ^ 14 = (4 * π ^ 2) ^ 7 / 3 := by
  have h1 : ((3 : ℝ) ^ (-(1 / 14) : ℝ)) ^ 14 = 1 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, h1]
  ring

/-- **Section 7, after Proposition 7.4**: for every diagonal metric `∑ aᵢ² dxᵢ²` the orbifold of
Joyce's group has `m ≤ 2π · 3^(-1/14)`. (The group is crystallographic for all `aᵢ > 0`:
`isCrystallographic_joyceGroup`.) -/
theorem mass_joyceGroup_le (ha : ∀ i, 0 < a i) [IsCrystallographic (joyceGroup a)] :
    massNumber 7 (Orbifold (joyceGroup a)) ≤ 2 * π * 3 ^ (-(1 / 14) : ℝ) := by
  have h0 : 0 < ∏ i, a i ^ 2 := Finset.prod_pos fun i _ => pow_pos (ha i) 2
  have h1 := (prod_and_eq ha).1
  rw [← one_div, le_div_iff₀ h0, mul_assoc] at h1
  refine le_of_pow_le_pow_left₀ (n := 14) (by norm_num) (by positivity) ?_
  rw [mass_pow ha, bound_pow]
  calc (4 * π ^ 2) ^ 7 / 64 * _ ≤ (4 * π ^ 2) ^ 7 / 64 * (64 / 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by ring

/-- **No other diagonal metric gives more** than the metric of Proposition 7.4. -/
theorem mass_joyceGroup_le_mass_joyce (ha : ∀ i, 0 < a i) [IsCrystallographic (joyceGroup a)] :
    massNumber 7 (Orbifold (joyceGroup a)) ≤ massNumber 7 (Orbifold (joyceGroup joyceMetric)) :=
  (mass_joyceGroup_le ha).trans_eq mass_joyce.symm

/-- The maximum is attained only for the multiples of the metric of Proposition 7.4. -/
theorem exists_eq_mul_joyceMetric (ha : ∀ i, 0 < a i) [IsCrystallographic (joyceGroup a)]
    (h : massNumber 7 (Orbifold (joyceGroup a)) = 2 * π * 3 ^ (-(1 / 14) : ℝ)) :
    ∃ c > 0, a = fun i => c * joyceMetric i := by
  have h0 : 0 < ∏ i, a i ^ 2 := Finset.prod_pos fun i _ => pow_pos (ha i) 2
  have hπ : 0 < (4 * π ^ 2) ^ 7 := by positivity
  refine (prod_and_eq ha).2 ?_
  have h1 := congrArg (fun x => x ^ 14) h
  simp only [mass_pow ha, bound_pow] at h1
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, ← one_div, eq_div_iff h0.ne']
  set z := (eigenvalue (joyceGroup a) 1 / (4 * π ^ 2)) ^ 7
  have h2 : (4 * π ^ 2) ^ 7 * (z * ∏ i, a i ^ 2) = (4 * π ^ 2) ^ 7 * (64 / 3) := by linarith
  have h3 := mul_left_cancel₀ hπ.ne' h2
  linarith

end FlatOrbifold
