/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.BoxCovering

/-!
# A partition of unity on a box, by functions which are Lipschitz on the whole space

For a covering of a box by boxes of different sizes, `BoxFamily.part` is a partition of unity near
the large box, but its functions need not be continuous far away from it. The functions
`BoxFamily.lipPart` are defined with the denominator `max 1 (∑ w, bump w)`. On the large box they
are the same functions; on the whole space they are Lipschitz, with a constant divided by the
size.

## Main results

* `BoxFamily.IsCovering.sum_lipPart`: on the large box the sum is 1.
* `BoxFamily.lipPart_eventuallyEq_zero`: the support lies in the enlarged box.
* `BoxFamily.IsCovering.abs_lipPart_sub_le`: the Lipschitz constant.
-/

open Set Filter
open scoped Topology

namespace BoxFamily

variable {V κ : Type*} {A : BoxFamily V κ} {α β : κ → ℝ} {c c' : ℝ}

/-- The constant `c` of a covering can be made smaller. -/
theorem IsCovering.mono (h : A.IsCovering α β c) (h0 : 0 < c') (h1 : c' ≤ c) :
    A.IsCovering α β c' := by
  exact { h with
    c_pos := h0
    c_le_one := h1.trans h.c_le_one
    side := fun v i => ⟨(mul_le_mul_of_nonneg_right h1 (h.pos v).le).trans (h.side v i).1,
      (h.side v i).2⟩
    gap := fun v w hm => by
      have h2 : c' * max (A.s v) (A.s w) ≤ c * max (A.s v) (A.s w) :=
        mul_le_mul_of_nonneg_right h1 (le_max_of_le_left (h.pos v).le)
      obtain ⟨i, hi⟩ := h.gap v w hm
      exact ⟨i, hi.imp (fun h3 => by linarith) fun h3 => by linarith⟩ }

variable [Fintype κ]

theorem abs_bump_sub_le {v : V} (hs : 0 < c * A.s v) (x y : κ → ℝ) :
    |A.bump c v x - A.bump c v y| ≤
      Fintype.card κ * (128 * transitionBound / (c * A.s v)) * dist x y := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := A.bump c v) (s := univ)
    (fun x _ => (contDiff_bump v).differentiable (by simp) x)
    (fun x _ => norm_fderiv_bump_le hs x) convex_univ (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs, ← dist_eq_norm] at h1

variable [Fintype V]

variable (A) in
/-- **The partition of unity**, continued to the whole space by functions which are Lipschitz. -/
noncomputable def lipPart (c : ℝ) (v : V) (x : κ → ℝ) : ℝ :=
  A.bump c v x / max 1 (∑ w, A.bump c w x)

theorem lipPart_nonneg (v : V) (x : κ → ℝ) : 0 ≤ A.lipPart c v x := by
  exact div_nonneg (bump_nonneg v x) (le_max_of_le_left zero_le_one)

theorem lipPart_le_one (v : V) (x : κ → ℝ) : A.lipPart c v x ≤ 1 :=
  (div_le_self (bump_nonneg v x) (le_max_left _ _)).trans (bump_le_one v x)

theorem lipPart_eventuallyEq_zero {v : V} (hs : 0 < c * A.s v) {x : κ → ℝ} (hx : x ∉ A.big c v) :
    A.lipPart c v =ᶠ[𝓝 x] 0 := by
  filter_upwards [bump_eventuallyEq_zero hs hx] with y hy
  rw [lipPart, hy, Pi.zero_apply, zero_div]

theorem tsupport_lipPart_subset {v : V} (hs : 0 < c * A.s v) :
    tsupport (A.lipPart c v) ⊆ A.big c v := by
  intro x hx
  by_contra h
  exact notMem_tsupport_iff_eventuallyEq.2 (lipPart_eventuallyEq_zero hs h) hx

namespace IsCovering

variable (h : A.IsCovering α β c)
include h

theorem sum_lipPart {x : κ → ℝ} (hx : ∀ i, α i ≤ x i ∧ x i ≤ β i) : ∑ v, A.lipPart c v x = 1 := by
  have h1 : 1 ≤ ∑ w, A.bump c w x := by
    obtain ⟨v, hv⟩ := h.cover x hx
    have h2 := mul_pos h.c_pos (h.pos v)
    have h3 : A.bump c v x = 1 :=
      bump_eq_one h2 fun i => ⟨by linarith [(hv i).1], by linarith [(hv i).2]⟩
    rw [← h3]
    exact Finset.single_le_sum (fun w _ => bump_nonneg w x) (Finset.mem_univ v)
  simp only [lipPart, max_eq_right h1]
  rw [← Finset.sum_div, div_self (by linarith)]

/-- **The Lipschitz constant** is a constant divided by the size, on the whole space. -/
theorem abs_lipPart_sub_le (v : V) (x y : κ → ℝ) : |A.lipPart c v x - A.lipPart c v y| ≤
    (1 + 2 * (10 / c) ^ Fintype.card κ) * (Fintype.card κ * (128 * transitionBound / c)) / A.s v *
      dist x y := by
  classical
  have hs (w : V) := mul_pos h.c_pos (h.pos w)
  have hc := h.c_pos
  have hsv := h.pos v
  have hL := transitionBound_nonneg
  set K : ℝ := Fintype.card κ * (128 * transitionBound / c)
  have hK : 0 ≤ K := by positivity
  have hd : 0 ≤ dist x y := dist_nonneg
  have h1 (w : V) : |A.bump c w x - A.bump c w y| ≤ K / A.s w * dist x y :=
    (abs_bump_sub_le (hs w) x y).trans_eq (by simp only [K]; field_simp)
  have hN : 0 ≤ (10 / c) ^ Fintype.card κ := by positivity
  have h2 : K / A.s v * dist x y ≤
      (1 + 2 * (10 / c) ^ Fintype.card κ) * K / A.s v * dist x y := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hsv.le) hd
    nlinarith [mul_nonneg hN hK]
  have hP (z : κ → ℝ) : 1 ≤ max 1 (∑ w, A.bump c w z) := le_max_left _ _
  -- if one of the two values is zero, the denominators do not matter
  have h3 (z : κ → ℝ) : A.lipPart c v z ≤ A.bump c v z := div_le_self (bump_nonneg v z) (hP z)
  have h0 (z : κ → ℝ) : 0 ≤ A.lipPart c v z := lipPart_nonneg v z
  by_cases hx : A.bump c v x = 0
  · have h4 : A.lipPart c v x = 0 := by rw [lipPart, hx, zero_div]
    have h5 := h1 v
    rw [hx, zero_sub, abs_neg, abs_of_nonneg (bump_nonneg v y)] at h5
    rw [h4, zero_sub, abs_neg, abs_of_nonneg (h0 y)]
    exact ((h3 y).trans h5).trans h2
  by_cases hy : A.bump c v y = 0
  · have h4 : A.lipPart c v y = 0 := by rw [lipPart, hy, zero_div]
    have h5 := h1 v
    rw [hy, sub_zero, abs_of_nonneg (bump_nonneg v x)] at h5
    rw [h4, sub_zero, abs_of_nonneg (h0 x)]
    exact ((h3 x).trans h5).trans h2
  -- otherwise only the boxes which meet `v` occur in the denominators
  have hbig (w : V) (z : κ → ℝ) (hz : A.bump c w z ≠ 0) : z ∈ A.big c w := by
    by_contra h4
    exact hz (bump_eventuallyEq_zero (hs w) h4).self_of_nhds
  have h4 : |∑ w, A.bump c w x - ∑ w, A.bump c w y| ≤
      (10 / c) ^ Fintype.card κ * (2 * K / A.s v * dist x y) := by
    rw [← Finset.sum_sub_distrib]
    have h5 : ∑ w, (A.bump c w x - A.bump c w y) =
        ∑ w ∈ Finset.univ.filter (A.Meet v), (A.bump c w x - A.bump c w y) := by
      refine (Finset.sum_filter_of_ne fun w _ hw => ?_).symm
      by_contra hm
      have h6 : A.bump c w x = 0 := by
        by_contra h7
        exact hm (h.meet_of_mem_big (hbig v x hx) (hbig w x h7))
      have h7 : A.bump c w y = 0 := by
        by_contra h7
        exact hm (h.meet_of_mem_big (hbig v y hy) (hbig w y h7))
      exact hw (by rw [h6, h7, sub_zero])
    rw [h5]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (2 * K / A.s v * dist x y) fun w hw => ?_).trans ?_)
    · refine (h1 w).trans (mul_le_mul_of_nonneg_right ?_ hd)
      rw [div_le_div_iff₀ (h.pos w) hsv]
      nlinarith [h.comparable v w (Finset.mem_filter.1 hw).2]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h.card_meet_le v) (by positivity)
  set P := max 1 (∑ w, A.bump c w x) with hPx
  set Q := max 1 (∑ w, A.bump c w y) with hQy
  have hP1 : 1 ≤ P := hP x
  have hQ1 : 1 ≤ Q := hP y
  have h5 : |P - Q| ≤ (10 / c) ^ Fintype.card κ * (2 * K / A.s v * dist x y) := by
    refine le_trans ?_ h4
    have h6 := abs_max_sub_max_le_max (1 : ℝ) (∑ w, A.bump c w x) 1 (∑ w, A.bump c w y)
    rwa [sub_self, abs_zero, ← hPx, ← hQy,
      max_eq_right (abs_nonneg (∑ w, A.bump c w x - ∑ w, A.bump c w y))] at h6
  have h6 : A.lipPart c v x - A.lipPart c v y =
      (A.bump c v x - A.bump c v y) / Q + A.lipPart c v x * ((Q - P) / Q) := by
    change A.bump c v x / P - A.bump c v y / Q = _ + A.bump c v x / P * _
    field_simp
    ring
  have h7 : |(A.bump c v x - A.bump c v y) / Q| ≤ K / A.s v * dist x y := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Q)]
    exact (div_le_self (abs_nonneg _) hQ1).trans (h1 v)
  have h8 : |A.lipPart c v x * ((Q - P) / Q)| ≤ |P - Q| := by
    rw [abs_mul, abs_of_nonneg (h0 x), abs_div, abs_of_pos (by linarith : 0 < Q), abs_sub_comm Q P]
    exact (mul_le_of_le_one_left (by positivity) ((h3 x).trans (bump_le_one v x))).trans
      (div_le_self (abs_nonneg _) hQ1)
  rw [h6]
  refine (abs_add_le _ _).trans ((add_le_add h7 (h8.trans h5)).trans_eq ?_)
  ring

end IsCovering

/-! ### Example -/

/-- The intervals `[0, 1]` and `[1, 3]`, with the sizes 1 and 2. -/
private def two : BoxFamily Bool Unit where
  lo v _ := bif v then 1 else 0
  hi v _ := bif v then 3 else 1
  s v := bif v then 2 else 1

/-- The intervals `[0, 1]` and `[1, 3]` are a covering of `[0, 3]`, with the constant `c = 1`. -/
private theorem two_isCovering : two.IsCovering (fun _ => 0) (fun _ => 3) 1 where
  c_pos := one_pos
  c_le_one := le_rfl
  pos v := by cases v <;> norm_num [two]
  subset v i := by cases v <;> norm_num [two]
  cover x hx := by
    rcases le_total (x ()) 1 with h | h
    · exact ⟨false, fun _ => ⟨(hx ()).1, h⟩⟩
    · exact ⟨true, fun _ => ⟨h, (hx ()).2⟩⟩
  disjoint v w hvw x hv hw := by
    have h1 := hv ()
    have h2 := hw ()
    cases v <;> cases w <;> simp [two] at hvw h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  side v i := by cases v <;> norm_num [two]
  comparable v w _ := by cases v <;> cases w <;> norm_num [two]
  gap v w h := (h fun i => by cases v <;> cases w <;> norm_num [two]).elim

/-- **An example**: two functions with the sum 1 on `[0, 3]`, which are Lipschitz on the line. -/
example : (∀ x : Unit → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 3) → ∑ v, two.lipPart 1 v x = 1) ∧
    ∃ C, ∀ v x y, |two.lipPart 1 v x - two.lipPart 1 v y| ≤ C / two.s v * dist x y :=
  ⟨fun _ hx => two_isCovering.sum_lipPart hx, _, two_isCovering.abs_lipPart_sub_le⟩

end BoxFamily
