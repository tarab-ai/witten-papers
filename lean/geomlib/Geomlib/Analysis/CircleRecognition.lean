/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LengthSpace
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Compact length spaces that are locally intervals

A compact connected length space in which every point has a ball that is isometric to an open
interval is isometric to a circle `ℝ / Lℤ`.

For the proof the local isometry at a point is continued to a map `E : ℝ → X` that preserves the
distances up to a fixed number. If `E a = E b`, then `E` has the period `b - a`: the other possible
case, a reflection, would give a point where `E` turns back. By compactness there is a period, the
periods form a discrete subgroup `Lℤ` of `ℝ`, and `E` gives the isometry.

## Main statements

* `HasIntermediatePoints.lipschitzWith_one`: a map of a length space that does not increase small
  distances does not increase distances.
* `exists_isometryEquiv_addCircle`: the theorem.
-/

open Set Filter Metric
open scoped Topology NNReal ENNReal

/-- **A map of a length space that does not increase small distances is `1`-Lipschitz.** -/
theorem HasIntermediatePoints.lipschitzWith_one {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (hX : HasIntermediatePoints X) {f : X → Y} {r : ℝ} (hr : 0 < r)
    (h : ∀ x y, dist x y < r → dist (f x) (f y) ≤ dist x y) : LipschitzWith 1 f := by
  have key : ∀ k : ℕ, ∀ x y, dist x y < 2 ^ k * r → dist (f x) (f y) ≤ dist x y := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro x y hxy
      refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
      have hD : dist x y < min d (2 ^ (k + 1) * r) := lt_min hd hxy
      obtain ⟨s, hs, hs'⟩ := exists_between hD
      have hs0 : 0 < s := dist_nonneg.trans_lt hs
      obtain ⟨m, h1, h2⟩ := hX (x := x) (y := y) (a := ENNReal.ofReal (s / 2))
        (b := ENNReal.ofReal (s / 2)) (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, edist_dist]
          exact (ENNReal.ofReal_lt_ofReal_iff hs0).2 hs)
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1 h2
      have h3 : s < 2 ^ (k + 1) * r := hs'.trans_le (min_le_right _ _)
      rw [pow_succ] at h3
      have h4 := ih x m (h1.trans_lt (by linarith))
      have h5 := ih m y (h2.trans_lt (by linarith))
      have h6 : s < d := hs'.trans_le (min_le_left _ _)
      linarith [dist_triangle (f x) (f m) (f y)]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist x y / r) one_lt_two
  exact key k x y ((div_lt_iff₀ hr).1 hk)

/-- The ball of radius `ρ` round `x` is isometric to the interval `(-ρ, ρ)`. -/
def IsIntervalBall {X : Type*} [PseudoMetricSpace X] (x : X) (ρ : ℝ) : Prop :=
  ∃ g : ℝ → X, g 0 = x ∧ g '' ball 0 ρ = ball x ρ ∧
    ∀ s ∈ ball (0 : ℝ) ρ, ∀ t ∈ ball (0 : ℝ) ρ, dist (g s) (g t) = dist s t

/-- A map that preserves the distances on a set of real numbers with `0` and another number, and
fixes `0`, is `u ↦ u` or `u ↦ -u`. -/
private theorem exists_sign {A : Set ℝ} {σ : ℝ → ℝ} {a : ℝ} (h0 : 0 ∈ A) (ha : a ∈ A)
    (ha0 : a ≠ 0) (hσ0 : σ 0 = 0) (h : ∀ s ∈ A, ∀ t ∈ A, dist (σ s) (σ t) = dist s t) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u ∈ A, σ u = ε * u := by
  have h1 : ∀ s ∈ A, ∀ t ∈ A, (σ s - σ t) ^ 2 = (s - t) ^ 2 := fun s hs t ht => by
    rw [← sq_abs, ← Real.dist_eq, h s hs t ht, Real.dist_eq, sq_abs]
  have h2 : ∀ s ∈ A, σ s ^ 2 = s ^ 2 := fun s hs => by simpa [hσ0] using h1 s hs 0 h0
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ σ a = ε * a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2 a ha) with h3 | h3
    · exact ⟨1, Or.inl rfl, by rw [h3, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h3, neg_one_mul]⟩
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε, hε, fun u hu => ?_⟩
  have h3 := h1 u hu a ha
  rw [hεa] at h3
  have h4 : a * (ε * σ u - u) = 0 := by
    linear_combination (-1 / 2) * h3 + (1 / 2) * h2 u hu + (1 / 2) * a ^ 2 * hε2
  have h5 : ε * σ u = u := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left ha0)
  calc σ u = ε * (ε * σ u) := by rw [← mul_assoc, hε2, one_mul]
    _ = ε * u := by rw [h5]

namespace IsIntervalBall

variable {X : Type*} [MetricSpace X] {x y : X} {ρ : ℝ}

theorem of_dist_lt (h : IsIntervalBall x ρ) (hy : dist y x < ρ / 2) :
    IsIntervalBall y (ρ / 2) := by
  obtain ⟨g, h0, hg, hd⟩ := h
  have hρ : 0 < ρ := by linarith [dist_nonneg (x := y) (y := x)]
  have hyx : y ∈ ball x ρ := by rw [mem_ball]; linarith
  rw [← hg] at hyx
  obtain ⟨s, hs, rfl⟩ := hyx
  have h0' : (0 : ℝ) ∈ ball (0 : ℝ) ρ := mem_ball_self hρ
  have hs2 : dist s 0 < ρ / 2 := by rwa [← hd s hs 0 h0', h0]
  have hmem : ∀ t ∈ ball (0 : ℝ) (ρ / 2), s + t ∈ ball (0 : ℝ) ρ := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [dist_zero_right] at hs2
    exact (norm_add_le s t).trans_lt (by linarith)
  refine ⟨fun t => g (s + t), by simp, Subset.antisymm ?_ fun z hz => ?_, fun t ht u hu => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball, hd _ (hmem t ht) _ hs, dist_self_add_left]
    exact mem_ball_zero_iff.1 ht
  · have hzx : z ∈ ball x ρ := by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z (g s) x]
    rw [← hg] at hzx
    obtain ⟨t, ht, rfl⟩ := hzx
    refine ⟨t - s, ?_, by simp⟩
    rw [mem_ball_zero_iff, ← dist_eq_norm, ← hd t ht s hs]
    exact hz
  · rw [hd _ (hmem t ht) _ (hmem u hu), dist_add_left]

theorem mono (h : IsIntervalBall x ρ) {δ : ℝ} (hδ : δ ≤ ρ) : IsIntervalBall x δ := by
  obtain ⟨g, h0, hg, hd⟩ := h
  have hsub := ball_subset_ball hδ (x := (0 : ℝ))
  refine ⟨g, h0, Subset.antisymm ?_ fun z hz => ?_, fun t ht u hu => hd t (hsub ht) u (hsub hu)⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 := hd t (hsub ht) 0 (hsub (mem_ball_self (pos_of_mem_ball ht)))
    rw [mem_ball, ← h0, h1]
    exact ht
  · have h1 : z ∈ g '' ball 0 ρ := by
      rw [hg]
      exact ball_subset_ball hδ hz
    obtain ⟨t, ht, rfl⟩ := h1
    refine ⟨t, ?_, rfl⟩
    rw [mem_ball, ← hd t ht 0 (hsub (mem_ball_self (pos_of_mem_ball hz))), h0]
    exact hz

/-- In a compact space there is one radius for all points. -/
theorem exists_uniform [CompactSpace X] (h : ∀ x : X, ∃ ρ > 0, IsIntervalBall x ρ) :
    ∃ ρ > 0, ∀ x : X, IsIntervalBall x ρ := by
  have key : ∃ ρ > 0, ∀ x ∈ (univ : Set X), IsIntervalBall x ρ := by
    refine isCompact_univ.induction_on (p := fun S => ∃ ρ > 0, ∀ x ∈ S, IsIntervalBall x ρ)
      ⟨1, one_pos, by simp⟩ (fun S T hST ⟨ρ, hρ, hT⟩ => ⟨ρ, hρ, fun x hx => hT x (hST hx)⟩)
      (fun S T ⟨ρ, hρ, hS⟩ ⟨ρ', hρ', hT⟩ => ⟨min ρ ρ', lt_min hρ hρ', fun x hx => hx.elim
        (fun hx => (hS x hx).mono (min_le_left _ _)) fun hx => (hT x hx).mono (min_le_right _ _)⟩)
      fun x _ => ?_
    obtain ⟨ρ, hρ, hx⟩ := h x
    exact ⟨ball x (ρ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hρ)), ρ / 2,
      half_pos hρ, fun y hy => hx.of_dist_lt hy⟩
  obtain ⟨ρ, hρ, h1⟩ := key
  exact ⟨ρ, hρ, fun x => h1 x (mem_univ x)⟩

end IsIntervalBall

section continuation

variable {X : Type*} [MetricSpace X] {ρ r : ℝ}

/-- `E` preserves on the interval `[a, b]` the distances up to `r`. -/
private def IsPathOn (r a b : ℝ) (E : ℝ → X) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| ≤ r → dist (E s) (E t) = |s - t|

/-- Near the point `s` the path `E` is a chart `g`, or `g` in the opposite direction. -/
private theorem IsPathOn.exists_sign {a b s : ℝ} {E : ℝ → X} (hE : IsPathOn r a b E) (hr : 0 < r)
    (hrρ : r < ρ) {g : ℝ → X} (h0 : g 0 = E s) (hg : g '' ball 0 ρ = ball (E s) ρ)
    (hd : ∀ s ∈ ball (0 : ℝ) ρ, ∀ t ∈ ball (0 : ℝ) ρ, dist (g s) (g t) = dist s t) {A : Set ℝ}
    (hA0 : 0 ∈ A) {u₀ : ℝ} (hu₀ : u₀ ∈ A) (hu₀0 : u₀ ≠ 0) (hAr : ∀ u ∈ A, ∀ v ∈ A, |u - v| ≤ r)
    (hAab : ∀ u ∈ A, s + u ∈ Icc a b) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u ∈ A, E (s + u) = g (ε * u) := by
  have hs : s ∈ Icc a b := by simpa using hAab 0 hA0
  have h1 : ∀ u ∈ A, ∃ t ∈ ball (0 : ℝ) ρ, g t = E (s + u) := fun u hu => by
    have h2 : E (s + u) ∈ ball (E s) ρ := by
      have h3 : |u| ≤ r := by simpa using hAr u hu 0 hA0
      rw [mem_ball, hE _ (hAab u hu) _ hs (by simpa using h3), add_sub_cancel_left]
      exact h3.trans_lt hrρ
    rwa [← hg] at h2
  choose! σ hσ hgσ using h1
  have hρ0 : (0 : ℝ) ∈ ball (0 : ℝ) ρ := mem_ball_self (hr.trans hrρ)
  have hσ0 : σ 0 = 0 := by
    have h2 := hd _ (hσ 0 hA0) 0 hρ0
    rw [hgσ 0 hA0, add_zero, h0, dist_self] at h2
    exact dist_eq_zero.1 h2.symm
  obtain ⟨ε, hε, h2⟩ := _root_.exists_sign hA0 hu₀ hu₀0 hσ0 fun u hu v hv => by
    have h3 : |s + u - (s + v)| = |u - v| := by rw [add_sub_add_left_eq_sub]
    rw [← hd _ (hσ u hu) _ (hσ v hv), hgσ u hu, hgσ v hv, hE _ (hAab u hu) _ (hAab v hv)
      (h3.trans_le (hAr u hu v hv)), h3, Real.dist_eq]
  exact ⟨ε, hε, fun u hu => by rw [← h2 u hu, hgσ u hu]⟩

/-- **Continuation of a path** to the right. -/
private theorem IsPathOn.exists_extend_right (hr : 0 < r) (hrρ : r < ρ)
    (h : ∀ x : X, IsIntervalBall x ρ) {a b : ℝ} (hab : a + r ≤ b) {E : ℝ → X}
    (hE : IsPathOn r a b E) : ∃ E', IsPathOn r a (b + r) E' ∧ ∀ t ≤ b, E' t = E t := by
  obtain ⟨g, h0, hg, hd⟩ := h (E b)
  obtain ⟨ε, hε, h1⟩ := hE.exists_sign hr hrρ h0 hg hd (A := Icc (-r) 0) (u₀ := -r)
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (by linarith)
    (fun u hu v hv => abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  classical
  let E' : ℝ → X := fun t => if t ≤ b then E t else g (ε * (t - b))
  have h2 : ∀ t ≤ b, E' t = E t := fun t ht => ite_eq_left ht
  have h3 : ∀ t, b - r ≤ t → E' t = g (ε * (t - b)) := fun t ht => by
    rcases le_or_gt t b with h4 | h4
    · rw [h2 t h4, ← h1 (t - b) ⟨by linarith, by linarith⟩, add_sub_cancel]
    · exact ite_eq_right (not_le.2 h4)
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hmem : ∀ t, |t - b| ≤ r → ε * (t - b) ∈ ball (0 : ℝ) ρ := fun t ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, hε1, one_mul]
    exact ht.trans_lt hrρ
  -- the case that one of the points is on the right of `b`
  have h5 : ∀ s ∈ Icc a (b + r), ∀ t ∈ Icc a (b + r), b < t → |s - t| ≤ r →
      dist (E' s) (E' t) = |s - t| := fun s hs t ht hbt hst => by
    have h6 := abs_le.1 hst
    rw [h3 s (by linarith), h3 t (by linarith), hd _ (hmem s (abs_le.2 ⟨by linarith, by
      linarith [hs.2]⟩)) _ (hmem t (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)), Real.dist_eq,
      ← mul_sub, abs_mul, hε1, one_mul, sub_sub_sub_cancel_right]
  refine ⟨E', fun s hs t ht hst => ?_, h2⟩
  rcases le_or_gt t b with htb | htb
  · rcases le_or_gt s b with hsb | hsb
    · rw [h2 s hsb, h2 t htb]
      exact hE s ⟨hs.1, hsb⟩ t ⟨ht.1, htb⟩ hst
    · rw [dist_comm, abs_sub_comm]
      exact h5 t ht s hs hsb (by rwa [abs_sub_comm])
  · exact h5 s hs t ht htb hst

/-- Continuation of a path to both sides. -/
private theorem IsPathOn.exists_extend (hr : 0 < r) (hrρ : r < ρ)
    (h : ∀ x : X, IsIntervalBall x ρ) {b : ℝ} (hb : r ≤ b) {E : ℝ → X}
    (hE : IsPathOn r (-b) b E) :
    ∃ E', IsPathOn r (-(b + r)) (b + r) E' ∧ ∀ t ∈ Icc (-b) b, E' t = E t := by
  obtain ⟨E₁, h1, h2⟩ := hE.exists_extend_right hr hrρ h (by linarith)
  have h3 : IsPathOn r (-(b + r)) b fun t => E₁ (-t) := fun s hs t ht hst => by
    have h4 : |-s - -t| = |s - t| := by rw [neg_sub_neg, abs_sub_comm]
    rw [h1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (h4.trans_le hst), h4]
  obtain ⟨E₂, h4, h5⟩ := h3.exists_extend_right hr hrρ h (by linarith)
  refine ⟨fun t => E₂ (-t), fun s hs t ht hst => ?_, fun t ht => ?_⟩
  · have h6 : |-s - -t| = |s - t| := by rw [neg_sub_neg, abs_sub_comm]
    rw [h4 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (h6.trans_le hst), h6]
  · simp only
    rw [h5 (-t) (by linarith [ht.1]), neg_neg, h2 t ht.2]

/-- **The developing map**: a map of the real line to `X` that preserves the distances up to `r`. -/
private theorem exists_path (hr : 0 < r) (hrρ : r < ρ) (h : ∀ x : X, IsIntervalBall x ρ) (x : X) :
    ∃ E : ℝ → X, ∀ s t, |s - t| ≤ r → dist (E s) (E t) = |s - t| := by
  let P : Type _ := {p : ℝ × (ℝ → X) // r ≤ p.1 ∧ IsPathOn r (-p.1) p.1 p.2}
  have hstep : ∀ p : P, ∃ q : P, q.1.1 = p.1.1 + r ∧
      ∀ t ∈ Icc (-p.1.1) p.1.1, q.1.2 t = p.1.2 t := fun p => by
    obtain ⟨E', h1, h2⟩ := p.2.2.exists_extend hr hrρ h p.2.1
    exact ⟨⟨(p.1.1 + r, E'), by linarith [p.2.1], h1⟩, rfl, h2⟩
  choose next hn1 hn2 using hstep
  -- the first path: a chart
  have hstart : ∃ p : P, p.1.1 = r := by
    have h2 : r / 2 < ρ := by linarith
    obtain ⟨g, h0, hg, hd⟩ := h x
    have h3 : IsPathOn r (-(r / 2)) (r / 2) g := fun s hs t ht _ => by
      rw [hd s (by rw [mem_ball_zero_iff]; exact (abs_le.2 hs).trans_lt h2) t
        (by rw [mem_ball_zero_iff]; exact (abs_le.2 ht).trans_lt h2), Real.dist_eq]
    obtain ⟨E₁, h4, -⟩ := h3.exists_extend_right hr hrρ h (by linarith)
    refine ⟨⟨(r, fun t => E₁ (t + r / 2)), le_rfl, fun s hs t ht hst => ?_⟩, rfl⟩
    have h5 : |s + r / 2 - (t + r / 2)| = |s - t| := by rw [add_sub_add_right_eq_sub]
    simp only at hs ht ⊢
    rw [h4 (s + r / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t + r / 2)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (h5.trans_le hst), h5]
  obtain ⟨p₀, hp₀⟩ := hstart
  let p : ℕ → P := fun k => next^[k] p₀
  have hp : ∀ k, p (k + 1) = next (p k) := fun k => Function.iterate_succ_apply' next k p₀
  have hT : ∀ k : ℕ, (p k).1.1 = r + k * r := fun k => by
    induction k with
    | zero => simp [p, hp₀]
    | succ k ih =>
      rw [hp, hn1, ih]
      push_cast
      ring
  have hagree : ∀ k m : ℕ, k ≤ m → ∀ t, |t| ≤ r + k * r → (p m).1.2 t = (p k).1.2 t := by
    intro k m hkm t ht
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih =>
      rw [hp, hn2 (p m) t (abs_le.1 ?_), ih]
      rw [hT]
      have : (k : ℝ) ≤ m := by exact_mod_cast hkm
      exact ht.trans (by gcongr)
  have hN : ∀ t : ℝ, |t| ≤ r + ⌈|t| / r⌉₊ * r := fun t => by
    have := (div_le_iff₀ hr).1 (Nat.le_ceil (|t| / r))
    linarith
  refine ⟨fun t => (p ⌈|t| / r⌉₊).1.2 t, fun s t hst => ?_⟩
  simp only
  rw [← hagree _ _ (le_max_left ⌈|s| / r⌉₊ ⌈|t| / r⌉₊) s (hN s),
    ← hagree _ _ (le_max_right ⌈|s| / r⌉₊ ⌈|t| / r⌉₊) t (hN t)]
  have h1 : ∀ k : ℕ, k ≤ max ⌈|s| / r⌉₊ ⌈|t| / r⌉₊ → ∀ u : ℝ, |u| ≤ r + k * r →
      u ∈ Icc (-(p (max ⌈|s| / r⌉₊ ⌈|t| / r⌉₊)).1.1) (p (max ⌈|s| / r⌉₊ ⌈|t| / r⌉₊)).1.1 :=
    fun k hk u hu => by
      rw [hT]
      have : (k : ℝ) ≤ (max ⌈|s| / r⌉₊ ⌈|t| / r⌉₊ : ℕ) := by exact_mod_cast hk
      exact abs_le.1 (hu.trans (by gcongr))
  exact (p _).2.2 s (h1 _ (le_max_left _ _) s (hN s)) t (h1 _ (le_max_right _ _) t (hN t)) hst

/-! ### Periodicity -/

/-- Two points with the same image: near them the path runs in the same or in the opposite
direction. -/
private theorem same_or_reflect (hr : 0 < r) (hrρ : r < ρ) (h : ∀ x : X, IsIntervalBall x ρ)
    {E : ℝ → X} (hE : ∀ s t, |s - t| ≤ r → dist (E s) (E t) = |s - t|) {a b : ℝ} (hab : E a = E b) :
    (∀ u, |u| ≤ r / 2 → E (a + u) = E (b + u)) ∨ ∀ u, |u| ≤ r / 2 → E (a + u) = E (b - u) := by
  obtain ⟨g, h0, hg, hd⟩ := h (E a)
  have hA : ∀ u ∈ Icc (-(r / 2)) (r / 2), ∀ v ∈ Icc (-(r / 2)) (r / 2), |u - v| ≤ r :=
    fun u hu v hv => abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have key : ∀ c, E c = E a → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ u ∈ Icc (-(r / 2)) (r / 2), E (c + u) = g (ε * u) := fun c hc => by
    have h1 : IsPathOn r (c - r) (c + r) E := fun s _ t _ hst => hE s t hst
    exact h1.exists_sign hr hrρ (by rw [h0, hc]) (by rw [hc]; exact hg) hd
      ⟨by linarith, by linarith⟩ (u₀ := r / 2) ⟨by linarith, le_rfl⟩ (by positivity) hA
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨ε, hε, h1⟩ := key a rfl
  obtain ⟨ε', hε', h2⟩ := key b hab.symm
  have h3 : ε = ε' ∨ ε = -ε' := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  rcases h3 with rfl | rfl
  · exact Or.inl fun u hu => by rw [h1 u (abs_le.1 hu), h2 u (abs_le.1 hu)]
  · refine Or.inr fun u hu => ?_
    rw [h1 u (abs_le.1 hu), sub_eq_add_neg, h2 (-u) (abs_le.1 (by rwa [abs_neg]))]
    congr 1
    ring

/-- The path cannot be reflected: it would turn back in the middle of the two points. -/
private theorem not_reflect (hr : 0 < r) (hrρ : r < ρ) (h : ∀ x : X, IsIntervalBall x ρ)
    {E : ℝ → X} (hE : ∀ s t, |s - t| ≤ r → dist (E s) (E t) = |s - t|) {a b : ℝ} (hab : a ≤ b)
    (hR : ∀ u, |u| ≤ r / 2 → E (a + u) = E (b - u)) : False := by
  have hη : 0 < r / 2 := half_pos hr
  have key : ∀ k : ℕ, ∀ u, |u| ≤ r / 2 → E (a + k * (r / 2) + u) = E (b - k * (r / 2) - u) := by
    intro k
    induction k with
    | zero => simpa using hR
    | succ k ih =>
      have h1 : E (a + (k + 1 : ℕ) * (r / 2)) = E (b - (k + 1 : ℕ) * (r / 2)) := by
        have h2 := ih (r / 2) (abs_of_pos hη).le
        push_cast
        convert h2 using 2 <;> ring
      rcases same_or_reflect hr hrρ h hE h1 with h2 | h2
      · exfalso
        -- the point `b - (k + 1) r / 2 + r / 2` has the same image as `b - (k + 1) r / 2 - r / 2`
        have h3 := ih 0 (by rw [abs_zero]; exact hη.le)
        have h4 := h2 (-(r / 2)) (by rw [abs_neg]; exact (abs_of_pos hη).le)
        have h5 : E (b - (k + 1 : ℕ) * (r / 2) + -(r / 2)) = E (b - k * (r / 2) - 0) := by
          rw [← h3, ← h4]
          congr 1
          push_cast
          ring
        have h6 : b - (k + 1 : ℕ) * (r / 2) + -(r / 2) - (b - k * (r / 2) - 0) = -r := by
          push_cast
          ring
        have h7 := hE (b - (k + 1 : ℕ) * (r / 2) + -(r / 2)) (b - k * (r / 2) - 0) (by
          rw [h6, abs_neg, abs_of_pos hr])
        rw [h5, dist_self, h6, abs_neg, abs_of_pos hr] at h7
        exact hr.ne h7
      · exact h2
  -- the middle of the two points
  set k := ⌊(b - a) / r⌋₊
  have h1 : (k : ℝ) * r ≤ b - a :=
    (le_div_iff₀ hr).1 (Nat.floor_le (div_nonneg (by linarith) hr.le))
  have h2 : b - a < (k + 1) * r := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one _)
  have h3 := key k ((b - a) / 2 - k * (r / 2) - r / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h4 : a + k * (r / 2) + ((b - a) / 2 - k * (r / 2) - r / 2) -
      (b - k * (r / 2) - ((b - a) / 2 - k * (r / 2) - r / 2)) = -r := by ring
  have h5 := hE _ _ (show |a + k * (r / 2) + ((b - a) / 2 - k * (r / 2) - r / 2) -
    (b - k * (r / 2) - ((b - a) / 2 - k * (r / 2) - r / 2))| ≤ r by
      rw [h4, abs_neg, abs_of_pos hr])
  rw [h3, dist_self, h4, abs_neg, abs_of_pos hr] at h5
  exact hr.ne h5

/-- Two points with the same image differ by a period. -/
private theorem periodic_of_eq (hr : 0 < r) (hrρ : r < ρ) (h : ∀ x : X, IsIntervalBall x ρ)
    {E : ℝ → X} (hE : ∀ s t, |s - t| ≤ r → dist (E s) (E t) = |s - t|) {a b : ℝ} (hab : E a = E b) :
    Function.Periodic E (b - a) := by
  have hη : 0 < r / 2 := half_pos hr
  have hloc : ∀ a b, E a = E b → ∀ u, |u| ≤ r / 2 → E (a + u) = E (b + u) := fun a b hab => by
    rcases same_or_reflect hr hrρ h hE hab with h1 | h1
    · exact h1
    · exfalso
      rcases le_total a b with h2 | h2
      · exact not_reflect hr hrρ h hE h2 h1
      · refine not_reflect hr hrρ h hE h2 fun u hu => ?_
        have h3 := h1 (-u) (by rwa [abs_neg])
        rw [sub_neg_eq_add] at h3
        rw [← h3, sub_eq_add_neg]
  have key : ∀ k : ℕ, ∀ u, |u| ≤ k * (r / 2) → E (a + u) = E (b + u) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have : u = 0 := by simpa using hu
      rw [this, add_zero, add_zero, hab]
    | succ k ih =>
      intro u hu
      push_cast at hu
      -- `u = v + w` with `v` in the smaller interval and `w` small
      obtain ⟨v, w, hv, hw, rfl⟩ : ∃ v w : ℝ, |v| ≤ k * (r / 2) ∧ |w| ≤ r / 2 ∧ v + w = u := by
        have hk : (0 : ℝ) < k + 1 := by positivity
        refine ⟨k / (k + 1) * u, 1 / (k + 1) * u, ?_, ?_, by field_simp⟩
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (k : ℝ) / (k + 1) * |u| ≤ k / (k + 1) * ((k + 1) * (r / 2)) := by gcongr
            _ = k * (r / 2) := by field_simp
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (1 : ℝ) / (k + 1) * |u| ≤ 1 / (k + 1) * ((k + 1) * (r / 2)) := by gcongr
            _ = r / 2 := by field_simp
      rw [← add_assoc, ← add_assoc]
      exact hloc _ _ (ih v hv) w hw
  intro t
  obtain ⟨k, hk⟩ := exists_nat_ge (|t - a| / (r / 2))
  have h1 := key k (t - a) ((div_le_iff₀ hη).1 hk)
  rw [add_sub_cancel] at h1
  rw [h1]
  congr 1
  ring

end continuation

/-- **A compact connected length space that is locally isometric to intervals is a circle.** -/
theorem exists_isometryEquiv_addCircle {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PreconnectedSpace X] (hX : HasIntermediatePoints X)
    (h : ∀ x : X, ∃ ρ > 0, IsIntervalBall x ρ) :
    ∃ L : ℝ, 0 < L ∧ Nonempty (X ≃ᵢ AddCircle L) := by
  obtain ⟨ρ, hρ, hρX⟩ := IsIntervalBall.exists_uniform h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hr : 0 < ρ / 2 := half_pos hρ
  have hrρ : ρ / 2 < ρ := half_lt_self hρ
  obtain ⟨E, hE⟩ := exists_path hr hrρ hρX x₀
  set r := ρ / 2
  have hη : 0 < r / 2 := half_pos hr
  -- the path covers a ball round each of its points
  have hcover : ∀ s y, dist y (E s) < r / 2 → ∃ u, |u| = dist y (E s) ∧ E (s + u) = y := by
    intro s y hy
    obtain ⟨g, h0, hg, hd⟩ := hρX (E s)
    have h1 : IsPathOn r (s - r) (s + r) E := fun a _ b _ hab => hE a b hab
    obtain ⟨ε, hε, h2⟩ := h1.exists_sign hr hrρ h0 hg hd (A := Icc (-(r / 2)) (r / 2))
      ⟨by linarith, by linarith⟩ (u₀ := r / 2) ⟨by linarith, le_rfl⟩ (by positivity)
      (fun u hu v hv => abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨v, hv, rfl⟩ : y ∈ g '' ball 0 ρ := by
      rw [hg, mem_ball]
      linarith
    have h3 : dist (g v) (E s) = |v| := by
      rw [← h0, hd v hv 0 (mem_ball_self hρ), dist_zero_right, Real.norm_eq_abs]
    have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [h3] at hy ⊢
    have h4 : |ε * v| = |v| := by rw [abs_mul, hε1, one_mul]
    refine ⟨ε * v, h4, ?_⟩
    rw [h2 _ (abs_le.1 (h4.trans_le hy.le)), ← mul_assoc, hε2, one_mul]
  -- the path is onto
  have hsurj : Function.Surjective E := by
    rw [← range_eq_univ]
    refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun y hy => ?_, isOpen_iff_mem_nhds.2 ?_⟩
      (range_nonempty E)
    · obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.mem_closure_iff.1 hy (r / 2) hη
      obtain ⟨u, -, hu⟩ := hcover s y hs
      exact ⟨_, hu⟩
    · rintro _ ⟨s, rfl⟩
      refine Filter.mem_of_superset (ball_mem_nhds _ hη) fun y hy => ?_
      obtain ⟨u, -, hu⟩ := hcover s y hy
      exact ⟨_, hu⟩
  -- the group of the periods
  let G : AddSubgroup ℝ :=
    { carrier := {c | Function.Periodic E c}
      zero_mem' := fun t => by rw [add_zero]
      add_mem' := fun ha hb => ha.add_period hb
      neg_mem' := fun ha => ha.neg }
  have hG : ∀ a b, E a = E b ↔ b - a ∈ G := fun a b =>
    ⟨fun hab => periodic_of_eq hr hrρ hρX hE hab, fun hab => by
      have h1 : Function.Periodic E (b - a) := hab
      have h2 := h1 a
      rw [add_sub_cancel] at h2
      exact h2.symm⟩
  have hdisj : Disjoint (G : Set ℝ) (Ioo 0 r) := by
    refine Set.disjoint_left.2 fun c hc hcr => ?_
    have h1 : Function.Periodic E c := hc
    have h2 := hE c 0 (by rw [sub_zero, abs_of_pos hcr.1]; exact hcr.2.le)
    rw [h1.eq, dist_self, sub_zero, abs_of_pos hcr.1] at h2
    exact hcr.1.ne h2
  obtain ⟨L, hL, hGL⟩ : ∃ L : ℝ, 0 < L ∧ G = AddSubgroup.zmultiples L := by
    have hcyc := AddSubgroup.isAddCyclic_of_disjoint_Ioo_zero hr hdisj
    obtain ⟨b, hb⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq G).1 hcyc
    -- there is a period, since `X` is compact
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [AddSubgroup.zmultiples_zero_eq_bot] at hb
      obtain ⟨x, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
        (x := fun k : ℕ => E (k * r)) fun k => mem_univ _
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (r / 2) hη
      obtain ⟨u, hu, hu'⟩ := hcover _ _ (hN (N + 1) (Nat.le_succ N))
      have h1 := (hG _ _).1 hu'
      rw [← hb, AddSubgroup.mem_bot] at h1
      have h2 : (φ N : ℝ) + 1 ≤ φ (N + 1) := by exact_mod_cast hφ (Nat.lt_succ_self N)
      have h3 : |u| < r / 2 := hu.trans_lt (hN (N + 1) (Nat.le_succ N))
      have h4 := (abs_lt.1 h3).2
      have h5 : ((φ N : ℝ) + 1) * r ≤ φ (N + 1) * r := by gcongr
      linarith
    refine ⟨|b|, abs_pos.2 hb0, hb.symm.trans ?_⟩
    rcases abs_choice b with h1 | h1
    · rw [h1]
    · rw [h1, AddSubgroup.zmultiples_neg]
  have hper : Function.Periodic E L := by
    have : L ∈ G := by rw [hGL]; exact AddSubgroup.mem_zmultiples L
    exact this
  -- the isometry
  have hE1 : LipschitzWith 1 E := (hasIntermediatePoints_of_normedSpace ℝ).lipschitzWith_one hr
    fun s t hst => (hE s t hst.le).le
  let f : AddCircle L → X := hper.lift
  have hf : ∀ s : ℝ, f (s : AddCircle L) = E s := fun s => hper.lift_coe s
  have hfb : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · induction x using QuotientAddGroup.induction_on with | _ s => ?_
      induction y using QuotientAddGroup.induction_on with | _ t => ?_
      have h1 := (hG s t).1 (by rw [← hf, ← hf]; exact hxy)
      rw [hGL] at h1
      exact QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub])
    · obtain ⟨s, rfl⟩ := hsurj y
      exact ⟨s, hf s⟩
  let F : AddCircle L ≃ X := Equiv.ofBijective f hfb
  have hF : ∀ s : ℝ, F.symm (E s) = s := fun s => by
    rw [← hf]
    exact F.symm_apply_apply (s : AddCircle L)
  have h1 : LipschitzWith 1 F.symm := hX.lipschitzWith_one hη fun x y hxy => by
    obtain ⟨t, rfl⟩ := hsurj y
    obtain ⟨u, hu, rfl⟩ := hcover t x hxy
    rw [hF, hF, ← hu, dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left]
    exact QuotientAddGroup.norm_mk_le_norm
  have h2 : ∀ x y : AddCircle L, dist (f x) (f y) ≤ dist x y := fun x y => by
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    obtain ⟨s, hs⟩ : ∃ s : ℝ, x - (t : AddCircle L) = s := by
      induction x using QuotientAddGroup.induction_on with | _ s => ?_
      exact ⟨s - t, rfl⟩
    -- the representative with the smallest absolute value
    obtain ⟨u, hu, hus⟩ : ∃ u : ℝ, |u| = ‖(s : AddCircle L)‖ ∧ (u : AddCircle L) = s := by
      refine ⟨s - round (L⁻¹ * s) * L, (AddCircle.norm_eq L).symm, ?_⟩
      rw [AddCircle.coe_sub, sub_eq_self, ← zsmul_eq_mul]
      exact (AddCircle.coe_eq_zero_iff L).2 ⟨_, rfl⟩
    have h3 : x = ((t + u : ℝ) : AddCircle L) := by
      rw [AddCircle.coe_add, hus, ← hs, add_sub_cancel]
    have h4 : dist x (t : AddCircle L) = |u| := by rw [dist_eq_norm, hs, hu]
    refine le_trans ?_ h4.ge
    have h5 := hE1.dist_le_mul (t + u) t
    rw [NNReal.coe_one, one_mul, dist_self_add_left, Real.norm_eq_abs] at h5
    rw [h3]
    exact h5
  refine ⟨L, hL, ⟨(IsometryEquiv.mk F (Isometry.of_dist_eq fun x y => ?_)).symm⟩⟩
  refine le_antisymm (h2 x y) ?_
  have h3 := h1.dist_le_mul (F x) (F y)
  rwa [F.symm_apply_apply, F.symm_apply_apply, NNReal.coe_one, one_mul] at h3
