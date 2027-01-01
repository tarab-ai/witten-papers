/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The volume density of a tube, compared with the unit sphere

Let `J > 0` be a function on `[0, T)`, and let `h` be the derivative of `log J`. If
`h' ≤ -h² / m - m c²` and `h(0) ≤ 0`, then `J(t) ≤ cos(c t) ^ m J(0)`. For the Jacobian `J` of the
normal geodesics of a hypersurface this is the comparison with the great sphere of dimension `m` in
the sphere of radius `1 / c`.

## Main statements

* `le_cos_pow_mul_of_riccati`: this bound, at the end `T` of the interval, too.
* `mul_le_pi_div_two_of_riccati`: `c T ≤ π / 2` if `m ≠ 0`.
-/

open Set Filter
open scoped Topology

variable {m : ℕ} {c T : ℝ} {J h h' : ℝ → ℝ}

/-- The bound for `t < T` with `c t < π / 2`. -/
private theorem le_cos_pow_mul_aux (hm : m = 0 → c = 0) (hc : 0 ≤ c) (hJ : ∀ t ∈ Ico 0 T, 0 < J t)
    (hlog : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => Real.log (J t)) (h t) (Ico 0 T) t)
    (hh : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t)
    (hle : ∀ t ∈ Ico 0 T, h' t ≤ -(h t ^ 2 / m) - m * c ^ 2) (h0 : h 0 ≤ 0) {t : ℝ}
    (ht : t ∈ Ico 0 T) (hct : c * t < Real.pi / 2) : J t ≤ Real.cos (c * t) ^ m * J 0 := by
  have hs : ∀ s, HasDerivAt (fun s => Real.sin (c * s)) (Real.cos (c * s) * c) s := fun s =>
    ((hasDerivAt_id s).const_mul c |>.congr_deriv (mul_one c)).sin
  have hco : ∀ s, HasDerivAt (fun s => Real.cos (c * s)) (-Real.sin (c * s) * c) s := fun s =>
    ((hasDerivAt_id s).const_mul c |>.congr_deriv (mul_one c)).cos
  have hsub : ∀ {r}, r ∈ Icc 0 t → Icc 0 r ⊆ Ico 0 T := fun hr s hs =>
    ⟨hs.1, (hs.2.trans hr.2).trans_lt ht.2⟩
  have hcos : ∀ r ∈ Icc 0 t, 0 < Real.cos (c * r) := fun r hr =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hc hr.1, Real.pi_pos],
      (mul_le_mul_of_nonneg_left hr.2 hc).trans_lt hct⟩
  have h00 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have htt : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  -- the function `J^{1/m} (h cos + m c sin)` does not increase
  let u : ℝ → ℝ := fun s => Real.exp (Real.log (J s) / m) *
    (h s * Real.cos (c * s) + m * c * Real.sin (c * s))
  have hu : AntitoneOn u (Icc 0 t) := by
    have h1 : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (Real.exp (Real.log (J s) / m) *
        ((h' s + h s ^ 2 / m + m * c ^ 2) * Real.cos (c * s))) (Icc 0 t) s := fun s hs' => by
      have h2 := ((((hlog s (hsub htt hs')).div_const (m : ℝ)).exp).fun_mul
        (((hh s (hsub htt hs')).fun_mul (hco s).hasDerivWithinAt).fun_add
          ((hs s).hasDerivWithinAt.const_mul (m * c)))).mono (hsub htt)
      refine h2.congr_deriv ?_
      rcases Nat.eq_zero_or_pos m with h3 | h3
      · rw [hm h3, h3]
        simp
      · have h4 : (m : ℝ) ≠ 0 := by positivity
        field_simp
        ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs' => (h1 s hs').continuousWithinAt)
      (fun s hs' => (h1 s (interior_subset hs')).mono interior_subset) fun s hs' => ?_
    have h2 := hle s (hsub htt (interior_subset hs'))
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hcos s (interior_subset hs')).le)
  have h1 : ∀ s ∈ Icc 0 t, h s + m * (c * (Real.sin (c * s) / Real.cos (c * s))) ≤ 0 :=
    fun s hs' => by
      have h2 := hu h00 hs' hs'.1
      have h3 : u 0 ≤ 0 := by
        simp only [u, mul_zero, Real.cos_zero, Real.sin_zero, add_zero, mul_one]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0
      have h4 := nonpos_of_mul_nonpos_right (h2.trans h3) (Real.exp_pos _)
      have h5 := hcos s hs'
      rw [show h s + m * (c * (Real.sin (c * s) / Real.cos (c * s))) =
        (h s * Real.cos (c * s) + m * c * Real.sin (c * s)) / Real.cos (c * s) by field_simp]
      exact div_nonpos_of_nonpos_of_nonneg h4 h5.le
  -- so `log J - m log cos` does not increase
  have h2 : AntitoneOn (fun s => Real.log (J s) - m * Real.log (Real.cos (c * s))) (Icc 0 t) := by
    have h3 : ∀ s ∈ Icc 0 t, HasDerivWithinAt
        (fun s => Real.log (J s) - m * Real.log (Real.cos (c * s)))
        (h s + m * (c * (Real.sin (c * s) / Real.cos (c * s)))) (Icc 0 t) s := fun s hs' => by
      refine (((hlog s (hsub htt hs')).mono (hsub htt)).fun_sub
        (((hco s).log (hcos s hs').ne').const_mul (m : ℝ)).hasDerivWithinAt).congr_deriv ?_
      ring
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs' => (h3 s hs').continuousWithinAt)
      (fun s hs' => (h3 s (interior_subset hs')).mono interior_subset)
      fun s hs' => h1 s (interior_subset hs')
  have h3 := h2 h00 htt ht.1
  simp only [mul_zero, Real.cos_zero, Real.log_one, sub_zero] at h3
  have hJ0 := hJ 0 (hsub htt h00)
  have h4 := pow_pos (hcos t htt) m
  refine (Real.log_le_log_iff (hJ t ht) (mul_pos h4 hJ0)).1 ?_
  rw [Real.log_mul h4.ne' hJ0.ne', Real.log_pow]
  linarith

/-- The bound up to the time `t` with `c t ≤ π / 2`. -/
private theorem le_cos_pow_mul_aux' (hm : m = 0 → c = 0) (hc : 0 ≤ c)
    (hJc : ContinuousOn J (Icc 0 T)) (hJ : ∀ t ∈ Ico 0 T, 0 < J t)
    (hlog : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => Real.log (J t)) (h t) (Ico 0 T) t)
    (hh : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t)
    (hle : ∀ t ∈ Ico 0 T, h' t ≤ -(h t ^ 2 / m) - m * c ^ 2) (h0 : h 0 ≤ 0) {t : ℝ}
    (ht : t ∈ Ioc 0 T) (hct : c * t ≤ Real.pi / 2) : J t ≤ Real.cos (c * t) ^ m * J 0 := by
  have h1 : Tendsto J (𝓝[Ico 0 t] t) (𝓝 (J t)) :=
    (hJc t (Ioc_subset_Icc_self ht)).mono fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  have h2 : Tendsto (fun t => Real.cos (c * t) ^ m * J 0) (𝓝[Ico 0 t] t)
      (𝓝 (Real.cos (c * t) ^ m * J 0)) :=
    ((by fun_prop : Continuous fun t => Real.cos (c * t) ^ m * J 0).tendsto t).mono_left
      nhdsWithin_le_nhds
  have : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico ht.1.ne]
    exact right_mem_Icc.2 ht.1.le)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine le_cos_pow_mul_aux hm hc hJ hlog hh hle h0 ⟨hs.1, hs.2.trans_le ht.2⟩ ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_mul]
    exact Real.pi_div_two_pos
  · exact (mul_lt_mul_of_pos_left hs.2 hc).trans_le hct

/-- **The interval ends at `π / (2 c)`**, if `J` is positive before its end. -/
theorem mul_le_pi_div_two_of_riccati (hm : m ≠ 0) (hc : 0 ≤ c) (hJc : ContinuousOn J (Icc 0 T))
    (hJ : ∀ t ∈ Ico 0 T, 0 < J t)
    (hlog : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => Real.log (J t)) (h t) (Ico 0 T) t)
    (hh : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t)
    (hle : ∀ t ∈ Ico 0 T, h' t ≤ -(h t ^ 2 / m) - m * c ^ 2) (h0 : h 0 ≤ 0) :
    c * T ≤ Real.pi / 2 := by
  by_contra! h1
  have hc0 : 0 < c := hc.lt_of_ne (by
    rintro rfl
    rw [zero_mul] at h1
    exact h1.not_gt Real.pi_div_two_pos)
  have h2 : c * (Real.pi / 2 / c) = Real.pi / 2 := mul_div_cancel₀ _ hc0.ne'
  have h3 : Real.pi / 2 / c < T := (div_lt_iff₀' hc0).2 h1
  have h4 : 0 < Real.pi / 2 / c := div_pos Real.pi_div_two_pos hc0
  have h5 := le_cos_pow_mul_aux' (fun h => absurd h hm) hc hJc hJ hlog hh hle h0 ⟨h4, h3.le⟩ h2.le
  rw [h2, Real.cos_pi_div_two, zero_pow hm, zero_mul] at h5
  exact (hJ _ ⟨h4.le, h3⟩).not_ge h5

/-- **The comparison with the cosine**: if the derivative `h` of `log J` satisfies
`h' ≤ -h² / m - m c²` and `h(0) ≤ 0`, then `J(T) ≤ cos(c T) ^ m J(0)`. For `m = 0` the quotient
`h² / m` is `0`. -/
theorem le_cos_pow_mul_of_riccati (hT : 0 < T) (hc : 0 ≤ c) (hJc : ContinuousOn J (Icc 0 T))
    (hJ : ∀ t ∈ Ico 0 T, 0 < J t)
    (hlog : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => Real.log (J t)) (h t) (Ico 0 T) t)
    (hh : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t)
    (hle : ∀ t ∈ Ico 0 T, h' t ≤ -(h t ^ 2 / m) - m * c ^ 2) (h0 : h 0 ≤ 0) :
    J T ≤ Real.cos (c * T) ^ m * J 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h1 := le_cos_pow_mul_aux' (m := 0) (c := 0) (fun _ => rfl) le_rfl hJc hJ hlog hh
      (by simpa using hle) h0 ⟨hT, le_rfl⟩ (by rw [zero_mul]; exact Real.pi_div_two_pos.le)
    simpa using h1
  · exact le_cos_pow_mul_aux' (fun h => absurd h hm) hc hJc hJ hlog hh hle h0 ⟨hT, le_rfl⟩
      (mul_le_pi_div_two_of_riccati hm hc hJc hJ hlog hh hle h0)

/-- Example: the density of the unit sphere of dimension `m + 1` round a great sphere. The bound is
an equality. -/
example {T : ℝ} (hT : 0 < T) (hT' : T ≤ Real.pi / 2) (m : ℕ) :
    Real.cos T ^ m ≤ Real.cos (1 * T) ^ m * Real.cos 0 ^ m := by
  have hcos : ∀ t ∈ Ico 0 T, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2.trans_le hT'⟩
  refine le_cos_pow_mul_of_riccati (J := fun t => Real.cos t ^ m)
    (h := fun t => m * (-Real.sin t / Real.cos t))
    (h' := fun t => m * ((-Real.cos t * Real.cos t - -Real.sin t * -Real.sin t) / Real.cos t ^ 2))
    hT zero_le_one (by fun_prop) (fun t ht => pow_pos (hcos t ht) m) (fun t ht => ?_)
    (fun t ht => ?_) (fun t ht => ?_) (by simp)
  · simp only [Real.log_pow]
    exact (((Real.hasDerivAt_cos t).log (hcos t ht).ne').const_mul (m : ℝ)).hasDerivWithinAt
  · exact (((Real.hasDerivAt_sin t).fun_neg.fun_div (Real.hasDerivAt_cos t)
      (hcos t ht).ne').const_mul (m : ℝ)).hasDerivWithinAt
  · have h1 := (hcos t ht).ne'
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have h2 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      refine le_of_eq ?_
      field_simp
      ring
