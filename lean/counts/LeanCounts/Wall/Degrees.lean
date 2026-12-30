/-
Context (true and complete): pure mathematics (degrees of weights, in Lean 4). Nothing here
concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Section 3.2, "Degrees", and the parts of Section 3.3 in
which a zero does not contribute.
  * `cone δ`        exponents with `deg_β ≥ 0` and `deg_α + δ deg_β ≥ 0`
  * `dg_mem`, `cross_mem`   all factors that remain have exponents in the cone
  * `dg_abs`, `cross_abs`   the lowest exponent
  * `Conf`          `V = ⊕ S_{L i} ⊗ (α^{a i / 2} z i)`, over a finite set of indices
  * `Conf.low`      the lower bound for the degree in `α`, (3.4) of the paper
  * `Conf.coeff_eq_zero`   the coefficients below the lowest exponent vanish
Nothing is assumed.
-/
import LeanCounts.Wall.ClosedFormula

namespace Counts
namespace Wall

/-! ### Exponents -/

/-- The degree in `β`, doubled. -/
def degB : Wt →+ ℤ where
  toFun s := (ofLex s).1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The degree in `α`, doubled. -/
def degA : Wt →+ ℤ where
  toFun s := (ofLex s).2
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem degB_wt (b a : ℤ) : degB (wt b a) = b := rfl
@[simp] theorem degA_wt (b a : ℤ) : degA (wt b a) = a := rfl

theorem wt_ext {s t : Wt} (h1 : degB s = degB t) (h2 : degA s = degA t) : s = t :=
  ofLex_inj.1 (Prod.ext h1 h2)

theorem wt_pos_iff {b a : ℤ} : 0 < wt b a ↔ 0 < b ∨ b = 0 ∧ 0 < a := by
  rw [Prod.Lex.lt_iff]
  exact or_congr Iff.rfl (and_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl)

theorem abs_wt_pos {b : ℤ} (h : 0 < b) (a : ℤ) : |wt b a| = wt b a :=
  abs_of_pos (wt_pos_iff.2 (Or.inl h))

theorem abs_wt_neg {b : ℤ} (h : b < 0) (a : ℤ) : |wt b a| = wt (-b) (-a) := by
  rw [← abs_neg]
  exact abs_wt_pos (neg_pos.2 h) (-a)

theorem abs_wt_zero (a : ℤ) : |wt 0 a| = wt 0 |a| := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [← abs_neg, abs_of_neg h]
    exact abs_of_pos (wt_pos_iff.2 (Or.inr ⟨neg_zero, neg_pos.2 h⟩))
  · rw [h, abs_zero]; exact abs_zero
  · rw [abs_of_pos h]
    exact abs_of_pos (wt_pos_iff.2 (Or.inr ⟨rfl, h⟩))

/-- Exponents with `deg_β ≥ 0` and `deg_α + δ deg_β ≥ 0`. -/
def cone (δ : ℤ) : AddSubmonoid Wt where
  carrier := {s | 0 ≤ degB s ∧ 0 ≤ degA s + δ * degB s}
  add_mem' {s t} hs ht := by
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨h3, h4⟩ := ht
    refine ⟨?_, ?_⟩
    · rw [map_add]; exact add_nonneg h1 h3
    · rw [map_add, map_add]; linarith
  zero_mem' := by simp

theorem mem_cone {δ : ℤ} {s : Wt} : s ∈ cone δ ↔ 0 ≤ degB s ∧ 0 ≤ degA s + δ * degB s := Iff.rfl

/-- The direction of the lower edge of the cone. -/
theorem isDir_cone (δ : ℤ) : IsDir (cone δ) (wt 1 (-δ)) := by
  have key : ∀ s ∈ cone δ, ∀ s' ∈ cone δ, degA (s + s') + δ * degB (s + s') = 0 →
      s = wt (degB s) (-δ * degB s) := by
    intro s hs s' hs' h
    rw [map_add, map_add] at h
    have h1 := hs.2
    have h2 := hs'.2
    refine wt_ext rfl ?_
    rw [degA_wt]
    linarith
  refine ⟨wt_pos_iff.2 (Or.inl one_pos), ?_, ?_, ?_⟩
  · intro s hs s' hs' h
    rw [key s hs s' hs' (by rw [h]; simp)]
    have h1 : degB s + degB s' = 0 := by rw [← map_add, h, map_zero]
    have h2 : degB s = 0 := by have := hs.1; have := hs'.1; omega
    rw [h2, mul_zero]; rfl
  · intro s hs s' hs' h
    rw [key s hs s' hs' (by rw [h]; simp)]
    have h1 : degB s + degB s' = 1 := by rw [← map_add, h, degB_wt]
    have h2 : degB s = 0 ∨ degB s = 1 := by have := hs.1; have := hs'.1; omega
    rcases h2 with h2 | h2
    · left; rw [h2, mul_zero]; rfl
    · right; rw [h2, mul_one]
  · intro s hs s' hs' h
    rw [key s hs s' hs' (by rw [h, map_add, map_add]; simp; ring)]
    have h1 : degB s + degB s' = 2 := by rw [← map_add, h, map_add, degB_wt]; rfl
    have h2 : degB s = 0 ∨ degB s = 1 ∨ degB s = 2 := by have := hs.1; have := hs'.1; omega
    rcases h2 with h2 | h2 | h2
    · left; rw [h2, mul_zero]; rfl
    · right; left; rw [h2, mul_one]
    · right; right; rw [h2]
      exact wt_ext rfl (by simp [map_add]; ring)

/-- The absolute value of the exponent lies in the cone. -/
theorem abs_mem_cone {δ b a : ℤ} (h1 : 0 < b → 0 ≤ a + δ * b) (h2 : b < 0 → 0 ≤ -a - δ * b) :
    |wt b a| ∈ cone δ := by
  rcases lt_trichotomy b 0 with h | h | h
  · rw [abs_wt_neg h, mem_cone, degB_wt, degA_wt]
    exact ⟨by omega, by linarith [h2 h]⟩
  · rw [h, abs_wt_zero, mem_cone, degB_wt, degA_wt]
    exact ⟨le_rfl, by simp⟩
  · rw [abs_wt_pos h, mem_cone, degB_wt, degA_wt]
    exact ⟨h.le, h1 h⟩

/-! ### All factors that remain lie in the cone -/

section Cone

variable {δ : ℤ} {u : ℂ}

private theorem dat_cone {b a : ℤ} {z : ℂ} (hz : z ≠ 0) (h1 : 0 < b → 0 ≤ a + δ * b)
    (h2 : b < 0 → 0 ≤ -a - δ * b) : dat (wt 1 (-δ)) (wt b a, z) ∈ leads (isDir_cone δ) :=
  dat_mem _ (abs_mem_cone h1 h2) hz

private theorem le_mul_of {m b x : ℤ} (hδ : 0 ≤ δ) (hb : m ≤ b) (hx : 0 ≤ x + δ * m) :
    0 ≤ x + δ * b := by
  have := mul_le_mul_of_nonneg_left hb hδ
  linarith

private theorem le_mul_of' {m b x : ℤ} (hδ : 0 ≤ δ) (hb : b ≤ -m) (hx : 0 ≤ x + δ * m) :
    0 ≤ x - δ * b := by
  have := mul_le_mul_of_nonneg_left hb hδ
  linarith

theorem hq_mem (hu : u ≠ 0) {c : ℤ} {z : ℂ} (hz : z ≠ 0) (h2 : -c ≤ 2 * δ) (h3 : -c - 1 ≤ δ) :
    hq (dat (wt 1 (-δ))) u 0 c z ∈ leads (isDir_cone δ) := by
  have hu' := inv_ne_zero hu
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact dat_cone hz (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
  · exact dat_cone hz (fun _ => by linarith) (fun h => by omega)
  · exact dat_cone (mul_ne_zero hz hu) (fun _ => by linarith) (fun h => by omega)
  · exact dat_cone (mul_ne_zero hz hu') (fun _ => by linarith) (fun h => by omega)

theorem kk_mem (hu : u ≠ 0) (hδ : 0 ≤ δ) (L : ℕ) {c : ℤ} {z : ℂ} (hz : z ≠ 0)
    (h1 : c + 2 ≤ 2 * δ) (h2 : -c ≤ 2 * δ) (h3 : -c - 1 ≤ δ) :
    kk (dat (wt 1 (-δ))) u (2 * L + 2) c z ∈ leads (isDir_cone δ) := by
  have hu' := inv_ne_zero hu
  have hL : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact dat_cone hz (fun h => by omega) fun h => le_mul_of' (m := 2) hδ (by omega) (by linarith)
  · exact dat_cone hz (fun h => by omega) fun h => le_mul_of' (m := 2) hδ (by omega) (by linarith)
  · exact dat_cone hz (fun _ => le_mul_of (m := 2) hδ (by omega) (by linarith)) fun h => by omega
  · exact dat_cone hz (fun _ => le_mul_of (m := 2) hδ (by omega) (by linarith)) fun h => by omega
  · exact dat_cone (mul_ne_zero hz hu) (fun _ => le_mul_of (m := 1) hδ (by omega) (by linarith))
      fun h => by omega
  · exact dat_cone (mul_ne_zero hz hu') (fun _ => le_mul_of (m := 1) hδ (by omega) (by linarith))
      fun h => by omega
  · exact dat_cone (mul_ne_zero hz hu) (fun _ => le_mul_of (m := 1) hδ (by omega) (by linarith))
      fun h => by omega
  · exact dat_cone (mul_ne_zero hz hu') (fun _ => le_mul_of (m := 1) hδ (by omega) (by linarith))
      fun h => by omega

theorem dg_mem (hu : u ≠ 0) (hδ : 0 ≤ δ) (L : ℕ) {c : ℤ} {z : ℂ} (hz : z ≠ 0)
    (h1 : c + 2 ≤ 2 * δ) (h2 : -c ≤ 2 * δ) (h3 : -c - 1 ≤ δ) :
    dg (dat (wt 1 (-δ))) u L c z ∈ leads (isDir_cone δ) := by
  induction L using Nat.twoStepInduction with
  | zero => exact zero_mem _
  | one => exact neg_mem (hq_mem hu hz h2 h3)
  | more L ih _ => exact sub_mem ih (kk_mem hu hδ L hz h1 h2 h3)

theorem rr_mem (hu : u ≠ 0) (hδ : 0 ≤ δ) {b c : ℤ} {z : ℂ} (hz : z ≠ 0)
    (h1 : 0 < b → 0 ≤ c + δ * b ∧ 0 ≤ c + 1 + δ * (b - 1))
    (h2 : b < 0 → 0 ≤ -c - 2 - δ * b) (h3 : b = 0 → c + 1 ≤ δ) :
    rr (dat (wt 1 (-δ))) u b c z ∈ leads (isDir_cone δ) := by
  have hu' := inv_ne_zero hu
  have h4 : b - 1 < 0 → 0 ≤ -(c + 1) - δ * (b - 1) := by
    intro h
    rcases lt_or_ge b 0 with h5 | h5
    · linarith [h2 h5]
    · have h6 : b = 0 := by omega
      rw [h6]; linarith [h3 h6]
  refine sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact dat_cone hz (fun h => (h1 h).1) fun h => by linarith [h2 h]
  · exact dat_cone (mul_ne_zero hz hu) (fun h => (h1 (by omega)).2) h4
  · exact dat_cone (mul_ne_zero hz hu') (fun h => (h1 (by omega)).2) h4
  · exact dat_cone hz (fun h => by linarith [(h1 h).1]) fun h => by linarith [h2 h]

/-- The mixed terms, for `L' ≤ L`. The three conditions are those for `L' = L`, for two different
numbers of equal parity, and for different parity. -/
theorem cross_mem (hu : u ≠ 0) (hδ : 0 ≤ δ) {L L' : ℕ} (hL : L' ≤ L) {a a' : ℤ} {z z' : ℂ}
    (hz : z ≠ 0) (hz' : z' ≠ 0) (h1 : L' = L → |a' + a| + 1 ≤ δ) (h2 : |a' + a| + 2 ≤ 2 * δ)
    (h3 : L % 2 ≠ L' % 2 → |a' + a| + 2 ≤ δ) :
    cross (dat (wt 1 (-δ))) u (str L' a' z') (str L a z) ∈ leads (isDir_cone δ) := by
  rw [cross_str]
  generalize a' + a = c at h1 h2 h3 ⊢
  have hw := mul_ne_zero hz' hz
  have e1 := le_abs_self c
  have e2 := neg_abs_le c
  refine sum_mem fun j hj => sub_mem ?_ ?_
  · have hj := Finset.mem_range.1 hj
    refine rr_mem hu hδ hw (fun h => by omega) (fun h => ?_) (fun h => ?_)
    · by_cases h4 : L % 2 = L' % 2
      · exact le_mul_of' (m := 2) hδ (by omega) (by linarith)
      · exact le_mul_of' (m := 1) hδ (by omega) (by linarith [h3 h4])
    · linarith [h1 (by omega)]
  · have hj := Finset.mem_range.1 hj
    refine rr_mem hu hδ hw (fun h => ⟨?_, ?_⟩) (fun h => by omega) (fun h => by omega)
    · exact le_mul_of (m := 2) hδ (by omega) (by linarith)
    · by_cases h4 : L' = L
      · exact le_mul_of (m := 1) hδ (by omega) (by linarith [h1 h4])
      · exact le_mul_of (m := 2) hδ (by omega) (by linarith)

theorem hyper_mem (hδ : 0 ≤ δ) (hu : u ≠ 0) :
    tot (dat (wt 1 (-δ))) (hyper u) ∈ leads (isDir_cone δ) := by
  simp only [tot, hyper, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  refine add_mem ?_ (add_mem ?_ (add_mem ?_ ?_))
  · exact dat_cone one_ne_zero (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
  · exact dat_cone one_ne_zero (fun _ => by linarith) (fun h => by omega)
  · exact dat_cone hu (fun _ => by linarith) (fun h => by omega)
  · exact dat_cone (inv_ne_zero hu) (fun _ => by linarith) (fun h => by omega)

end Cone

/-! ### The lowest exponent -/

section Abs

variable (u : ℂ)

/-- The absolute value of the exponent. -/
abbrev ab (x : Wt × ℂ) : Wt := |x.1|

theorem kk_abs_two (c : ℤ) (z : ℂ) : kk ab u 2 c z = wt 16 (|c + 2| + 5 * c + 2) := by
  simp only [kk, ab]
  norm_num only
  rw [abs_wt_zero, abs_wt_neg (by norm_num), abs_wt_pos (by norm_num), abs_wt_pos (by norm_num),
    abs_wt_pos (by norm_num), abs_wt_pos (by norm_num)]
  exact wt_ext (by simp only [map_add, degB_wt]; norm_num) (by simp only [map_add, degA_wt]; ring)

theorem kk_abs {e : ℤ} (he : 2 < e) (c : ℤ) (z : ℂ) : kk ab u e c z = wt (8 * e) (4 * c) := by
  simp only [kk, ab]
  rw [abs_wt_neg (by omega), abs_wt_neg (by omega), abs_wt_pos (by omega), abs_wt_pos (by omega),
    abs_wt_pos (by omega), abs_wt_pos (by omega)]
  exact wt_ext (by simp only [map_add, degB_wt]; ring) (by simp only [map_add, degA_wt]; ring)

/-- The terms of one string: degree `4 L²` in `β`. -/
theorem dg_abs {L : ℕ} (hL : 1 ≤ L) (c : ℤ) (z : ℂ) :
    dg ab u L c z = -wt (4 * (L : ℤ) ^ 2) (2 * c * L + |c + 2| + c + 2) := by
  induction L using Nat.twoStepInduction with
  | zero => omega
  | one =>
    simp only [dg, hq, ab]
    rw [abs_wt_zero, abs_wt_pos (by norm_num), abs_wt_pos (by norm_num)]
    exact congrArg _ (wt_ext (by simp only [map_add, degB_wt]; norm_num)
      (by simp only [map_add, degA_wt]; push_cast; ring))
  | more L ih _ =>
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      simp only [dg, Nat.cast_zero, mul_zero, zero_add, kk_abs_two, zero_sub]
      exact congrArg _ (wt_ext (by simp only [degB_wt]; norm_num)
        (by simp only [degA_wt]; push_cast; ring))
    · rw [dg, ih h, kk_abs u (by omega)]
      exact wt_ext (by simp only [map_sub, map_neg, degB_wt]; push_cast; ring)
        (by simp only [map_sub, map_neg, degA_wt]; push_cast; ring)

theorem rr_abs_pos {b : ℤ} (hb : 1 < b) (c : ℤ) (z : ℂ) :
    rr ab u b c z = wt (2 * b - 2) (2 * c) := by
  simp only [rr, ab]
  rw [abs_wt_pos (by omega), abs_wt_pos (by omega), abs_wt_pos (by omega)]
  exact wt_ext (by simp only [map_sub, map_add, degB_wt]; ring)
    (by simp only [map_sub, map_add, degA_wt]; ring)

theorem rr_abs_neg {b : ℤ} (hb : b < 0) (c : ℤ) (z : ℂ) :
    rr ab u b c z = wt (2 - 2 * b) (-2 * c) := by
  simp only [rr, ab]
  rw [abs_wt_neg hb, abs_wt_neg (by omega), abs_wt_neg hb]
  exact wt_ext (by simp only [map_sub, map_add, degB_wt]; ring)
    (by simp only [map_sub, map_add, degA_wt]; ring)

theorem rr_abs_zero (c : ℤ) (z : ℂ) :
    rr ab u 0 c z = wt 2 (-2 * c) + wt 0 (|c| - |c + 2| - 2) := by
  simp only [rr, ab]
  rw [abs_wt_zero, abs_wt_neg (by omega), abs_wt_zero]
  exact wt_ext (by simp only [map_sub, map_add, degB_wt]; norm_num)
    (by simp only [map_sub, map_add, degA_wt]; ring)

/-- The mixed terms do not contribute to the degree in `β`. -/
theorem cross_abs_le {L L' : ℕ} (hL : L' ≤ L) (hL' : 1 ≤ L') (a a' : ℤ) (z z' : ℂ) :
    cross ab u (str L' a' z') (str L a z) = -wt 0 (4 * (a' + a) * L' +
      if L' = L then 2 + |a' + a + 2| - |a' + a| else 0) := by
  rw [cross_str]
  generalize a' + a = c
  obtain ⟨M, rfl⟩ : ∃ M, L' = M + 1 := ⟨L' - 1, by omega⟩
  have key : ∀ j ∈ Finset.range (M + 1),
      rr ab u (2 * j - ((M + 1 : ℕ) - 1) - (L - 1)) c (z' * z) -
        rr ab u (2 * j - ((M + 1 : ℕ) - 1) + (L + 1)) c (z' * z) =
      wt (4 * M - 8 * j) (-4 * c) +
        if j = M then (if M + 1 = L then wt 0 (|c| - |c + 2| - 2) else 0) else 0 := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    rw [rr_abs_pos u (b := 2 * j - ((M + 1 : ℕ) - 1) + (L + 1)) (by push_cast; omega)]
    by_cases h1 : j = M ∧ M + 1 = L
    · obtain ⟨rfl, rfl⟩ := h1
      have : (2 * j - ((j + 1 : ℕ) - 1) - ((j + 1 : ℕ) - 1) : ℤ) = 0 := by push_cast; ring
      rw [this, rr_abs_zero, ite_eq_left rfl, ite_eq_left rfl]
      exact wt_ext (by simp only [map_sub, map_add, degB_wt]; push_cast; ring)
        (by simp only [map_sub, map_add, degA_wt]; ring)
    · rw [rr_abs_neg u (by push_cast; omega)]
      have : (if j = M then (if M + 1 = L then wt 0 (|c| - |c + 2| - 2) else 0) else 0 : Wt) =
          0 := by
        split_ifs with h2 h3
        · exact absurd ⟨h2, h3⟩ h1
        · rfl
        · rfl
      rw [this]
      exact wt_ext (by simp only [map_sub, map_add, degB_wt, map_zero]; push_cast; ring)
        (by simp only [map_sub, map_add, degA_wt, map_zero]; ring)
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (M + 1)),
    ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self M))]
  have h1 : ∑ j ∈ Finset.range (M + 1), (4 * (M : ℤ) - 8 * j) = 0 := by
    have h3 : ∑ j ∈ Finset.range (M + 1), (8 * (j : ℤ)) = 8 * ∑ j ∈ Finset.range (M + 1), (j : ℤ) :=
      (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_sub_distrib, h3]
    have := Finset.sum_range_id_mul_two (M + 1)
    have h2 : (∑ j ∈ Finset.range (M + 1), (j : ℤ)) * 2 = (M + 1) * M := by
      rw [← Nat.cast_sum]; exact_mod_cast this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith
  refine wt_ext ?_ ?_
  · rw [map_add, map_sum]
    simp only [degB_wt, h1, map_neg]
    split_ifs <;> simp
  · rw [map_add, map_sum]
    simp only [degA_wt, map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    split_ifs <;> · simp only [degA_wt, map_zero]; push_cast; ring

theorem cross_abs {L L' : ℕ} (hL : 1 ≤ L) (hL' : 1 ≤ L') (a a' : ℤ) (z z' : ℂ) :
    cross ab u (str L' a' z') (str L a z) = -wt 0 (4 * (a' + a) * (min L' L : ℕ) +
      if L' = L then 2 + |a' + a + 2| - |a' + a| else 0) := by
  rcases le_total L' L with h | h
  · rw [cross_abs_le u h hL', min_eq_left h]
  · rw [cross_comm, cross_abs_le u h hL, min_eq_right h, add_comm a a']
    simp only [eq_comm]

/-- `∑ |b_e|` for `S_L`, up to a factor 2. -/
theorem tot_abs_str (L : ℕ) (a : ℤ) (z : ℂ) :
    tot ab (str L a z) = wt (2 * (L ^ 2 / 4 : ℕ)) (if L % 2 = 1 then |a| else 0) := by
  rw [tot_str]
  simp only [ab]
  induction L using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [abs_wt_zero]
  | more L ih _ =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h1 : ∀ j : ℕ, (2 * (j + 1 : ℕ) - ((L + 2 : ℕ) - 1) : ℤ) = 2 * j - (L - 1) := by
      intro j; push_cast; ring
    have h2 : (2 * (L : ℤ) - (L - 1)) = L + 1 := by ring
    have h3 : (2 * (0 : ℕ) - ((L + 2 : ℕ) - 1) : ℤ) = -(L + 1) := by push_cast; ring
    simp only [h1, h2, h3]
    rw [ih, abs_wt_pos (by omega), abs_wt_neg (by omega)]
    have h4 : (L + 2) ^ 2 / 4 = L ^ 2 / 4 + (L + 1) := by
      rw [show (L + 2) ^ 2 = L ^ 2 + (L + 1) * 4 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [h4, Nat.add_mod_right]
    exact wt_ext (by simp only [map_add, degB_wt]; push_cast; ring)
      (by simp only [map_add, degA_wt]; ring)

theorem tot_fst_str (L : ℕ) (a : ℤ) (z : ℂ) : tot Prod.fst (str L a z) = wt 0 (L * a) := by
  rw [tot_str]
  refine wt_ext ?_ ?_
  · rw [map_sum]
    simp only [degB_wt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    induction L with
    | zero => rfl
    | succ L ih =>
      rw [Finset.sum_range_succ, Finset.sum_const, Finset.card_range] at *
      simp only [nsmul_eq_mul] at *
      push_cast at *
      linarith
  · rw [map_sum]
    simp

end Abs

/-! ### Configurations -/

/-- `V = ⊕ S_{L i} ⊗ (α^{a i / 2} z i)`, with a symmetry `a → -a` that keeps `L`. -/
structure Conf (ι : Type*) [Fintype ι] where
  L : ι → ℕ
  a : ι → ℤ
  z : ι → ℂ
  σ : Equiv.Perm ι
  one_le : ∀ i, 1 ≤ L i
  z_ne : ∀ i, z i ≠ 0
  L_σ : ∀ i, L (σ i) = L i
  a_σ : ∀ i, a (σ i) = -a i

namespace Conf

variable {ι : Type*} [Fintype ι] (C : Conf ι)

/-- The weights of `V`. -/
noncomputable def V : Multiset (Wt × ℂ) := ∑ i, str (C.L i) (C.a i) (C.z i)

/-- The dimension of `M_L`, `L = L i`. -/
def nn (i : ι) : ℕ := (Finset.univ.filter fun j => C.L j = C.L i).card

theorem nn_pos (i : ι) : 1 ≤ C.nn i :=
  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩

theorem sum_neg_eq {f : ι → ℤ} (h : ∀ i, f (C.σ i) = -f i) : ∑ i, f i = 0 := by
  have h1 := Equiv.sum_comp C.σ f
  simp only [h, Finset.sum_neg_distrib] at h1
  omega

theorem tot_fst : tot Prod.fst C.V = 0 := by
  rw [V, tot_sum]
  simp only [tot_fst_str]
  refine wt_ext ?_ ?_
  · simp [map_sum]
  · rw [map_sum, map_zero]
    exact C.sum_neg_eq fun i => by simp only [degA_wt, C.L_σ, C.a_σ]; ring

/-- The conditions on `δ`. -/
structure Adm (δ : ℤ) : Prop where
  one : ∀ i, |C.a i| + 1 ≤ δ
  two : ∀ i, 2 * |C.a i| - 1 ≤ δ
  same : ∀ i j, i ≠ j → C.L i = C.L j → |C.a i + C.a j| + 1 ≤ δ
  parity : ∀ i j, C.L i % 2 ≠ C.L j % 2 → |C.a i + C.a j| + 2 ≤ δ

variable {C} {δ : ℤ} {u : ℂ}

theorem Adm.nonneg (h : C.Adm δ) (i : ι) : 1 ≤ δ := by
  have := h.one i
  have := abs_nonneg (C.a i)
  omega

theorem full_mem (h : C.Adm δ) (hδ : 0 ≤ δ) (hu : u ≠ 0) :
    full (dat (wt 1 (-δ))) u C.V ∈ leads (isDir_cone δ) := by
  refine add_mem (hyper_mem hδ hu) (net_sum_mem _ _ _ _ _ (fun i _ => ?_) fun i _ j _ hij => ?_)
  · rw [net_str]
    have h1 := h.one i
    have h2 := h.two i
    have h3 := le_abs_self (C.a i)
    have h4 := neg_abs_le (C.a i)
    exact dg_mem hu hδ _ (mul_ne_zero (C.z_ne i) (C.z_ne i)) (by linarith) (by linarith)
      (by linarith)
  · have key : ∀ i j, i ≠ j → C.L i ≤ C.L j → cross (dat (wt 1 (-δ))) u
        (str (C.L i) (C.a i) (C.z i)) (str (C.L j) (C.a j) (C.z j)) ∈ leads (isDir_cone δ) := by
      intro i j hij hL
      refine cross_mem hu hδ hL (C.z_ne j) (C.z_ne i) (h.same i j hij) ?_ fun h1 =>
        h.parity i j (Ne.symm h1)
      have h1 := h.one i
      have h2 := h.one j
      have h3 := abs_add_le (C.a i) (C.a j)
      linarith
    rcases le_total (C.L i) (C.L j) with h1 | h1
    · exact key i j hij h1
    · rw [cross_comm]; exact key j i hij.symm h1

theorem chi_mem (h : C.Adm δ) : ∀ x ∈ C.V, |x.1| ∈ cone δ ∧ x.2 ≠ 0 := by
  intro x hx
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
  refine ⟨?_, C.z_ne i⟩
  have h1 := h.one i
  have h2 := h.nonneg i
  have h3 := le_abs_self (C.a i)
  have h4 := neg_abs_le (C.a i)
  exact abs_mem_cone (fun h => le_mul_of (m := 1) (by linarith) (by omega) (by linarith))
    fun h => le_mul_of' (m := 1) (by linarith) (by omega) (by linarith)

/-- Four times the lowest exponent of formula (3.1). -/
theorem four_full : 2 • full ab u C.V = wt (8 - ∑ i, 8 * (C.L i : ℤ) ^ 2)
    (8 - (∑ i, (|2 * C.a i + 2| + |2 * C.a i| + 4 * C.a i + 2) +
      ∑ i, ∑ j, (4 * (C.a i + C.a j) * (min (C.L i) (C.L j) : ℕ) +
        if C.L i = C.L j then 2 + |C.a i + C.a j + 2| - |C.a i + C.a j| else 0))) := by
  have h1 : tot ab (hyper u) = wt 4 4 := by
    simp only [tot, hyper, ab, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    rw [abs_wt_zero, abs_wt_pos (by norm_num), abs_wt_pos (by norm_num)]
    rfl
  rw [full, nsmul_add, V, two_net_sum, h1]
  simp only [net_str]
  have h2 : ∀ i, 2 • dg ab u (C.L i) (C.a i + C.a i) (C.z i * C.z i) - cross ab u
      (str (C.L i) (C.a i) (C.z i)) (str (C.L i) (C.a i) (C.z i)) =
      -wt (8 * (C.L i : ℤ) ^ 2) (|2 * C.a i + 2| + |2 * C.a i| + 4 * C.a i + 2) := by
    intro i
    rw [dg_abs u (C.one_le i), cross_abs u (C.one_le i) (C.one_le i), ite_eq_left rfl, min_self,
      two_nsmul, two_mul (C.a i)]
    exact wt_ext (by simp only [map_sub, map_add, map_neg, degB_wt]; ring)
      (by simp only [map_sub, map_add, map_neg, degA_wt]; ring)
  have h3 : ∀ i j, cross ab u (str (C.L i) (C.a i) (C.z i)) (str (C.L j) (C.a j) (C.z j)) = _ :=
    fun i j => cross_abs u (C.one_le j) (C.one_le i) _ _ _ _
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  simp only [h3]
  refine wt_ext ?_ ?_
  · simp only [map_add, map_sum, map_neg, two_nsmul, degB_wt, Finset.sum_neg_distrib,
      Finset.sum_const_zero, neg_zero]
    ring
  · simp only [map_add, map_sum, map_neg, two_nsmul, degA_wt, Finset.sum_neg_distrib]
    ring

/-- The lower bound (3.4) for the degree in `α`. -/
theorem low : 6 * (Fintype.card ι : ℤ) + 2 * ∑ i, (C.nn i : ℤ) ≤
    ∑ i, (|2 * C.a i + 2| + |2 * C.a i| + 4 * C.a i + 2) +
      ∑ i, ∑ j, (4 * (C.a i + C.a j) * (min (C.L i) (C.L j) : ℕ) +
        if C.L i = C.L j then 2 + |C.a i + C.a j + 2| - |C.a i + C.a j| else 0) := by
  classical
  set G : ι → ℤ := fun i => |2 * C.a i + 2| + |2 * C.a i| + 4 * C.a i + 2 with hG
  set H : ι → ι → ℤ := fun i j => 4 * (C.a i + C.a j) * (min (C.L i) (C.L j) : ℕ) +
    if C.L i = C.L j then 2 + |C.a i + C.a j + 2| - |C.a i + C.a j| else 0 with hH
  have h1 : ∑ i, G (C.σ i) = ∑ i, G i := Equiv.sum_comp C.σ G
  have h2 : ∑ i, ∑ j, H (C.σ i) (C.σ j) = ∑ i, ∑ j, H i j := by
    rw [← Equiv.sum_comp C.σ fun i => ∑ j, H i j]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp C.σ (H (C.σ i))
  have h3 : ∀ i j, (if C.L j = C.L i then 4 else 0) +
      (if i = j then |2 * C.a i + 2| + |2 * C.a i - 2| - 2 * |2 * C.a i| else 0) ≤
      H i j + H (C.σ i) (C.σ j) := by
    intro i j
    have e1 : |-C.a i + -C.a j| = |C.a i + C.a j| := by rw [← abs_neg]; congr 1; ring
    have e2 : |-C.a i + -C.a j + 2| = |C.a i + C.a j - 2| := by rw [← abs_neg]; congr 1; ring
    simp only [hH, C.L_σ, C.a_σ, e1, e2]
    by_cases h4 : i = j
    · subst h4
      simp only [ite_true, ← two_mul]
      linarith
    · rw [ite_eq_right h4]
      by_cases h5 : C.L i = C.L j
      · rw [ite_eq_left h5, ite_eq_left h5, ite_eq_left h5.symm]
        have := abs_add_le (C.a i + C.a j + 2) (C.a i + C.a j - 2)
        have e3 : |C.a i + C.a j + 2 + (C.a i + C.a j - 2)| = 2 * |C.a i + C.a j| := by
          rw [← abs_two (α := ℤ), ← abs_mul, abs_two]; congr 1; ring
        linarith
      · rw [ite_eq_right h5, ite_eq_right h5, ite_eq_right (Ne.symm h5)]
        linarith
  have h4 : ∀ i, 12 ≤ G i + G (C.σ i) +
      (|2 * C.a i + 2| + |2 * C.a i - 2| - 2 * |2 * C.a i|) := by
    intro i
    have e1 : |2 * -C.a i| = |2 * C.a i| := by rw [← abs_neg]; congr 1; ring
    have e2 : |2 * -C.a i + 2| = |2 * C.a i - 2| := by rw [← abs_neg]; congr 1; ring
    simp only [hG, C.a_σ, e1, e2]
    have := abs_sub_abs_le_abs_sub (2 * C.a i + 2) (2 * C.a i - 2)
    have h5 := abs_sub (2 * C.a i + 2) (2 * C.a i - 2)
    have e3 : (2 * C.a i + 2 - (2 * C.a i - 2)) = 4 := by ring
    rw [e3] at h5
    norm_num at h5
    linarith
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 i j
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h1, h2] at h5 h6
  have h7 : ∀ i, ∑ j, (if C.L j = C.L i then (4 : ℤ) else 0) = 4 * C.nn i := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nn]; simp [mul_comm]
  simp only [h7, ← Finset.mul_sum] at h5
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h6
  linarith

/-! ### The coefficients below the lowest exponent -/

variable {Nf : ℕ}

theorem tot_abs : tot ab C.V = wt (∑ i, 2 * (C.L i ^ 2 / 4 : ℕ))
    (∑ i, if C.L i % 2 = 1 then |C.a i| else 0) := by
  rw [V, tot_sum]
  simp only [tot_abs_str]
  exact wt_ext (by simp [map_sum]) (by simp [map_sum])

/-- The four times lowest exponent of the product, with the bounds that are needed. -/
theorem coeff_eq_zero (h : C.Adm δ) (hδ : 0 ≤ δ) (hu : u ≠ 0) (t : Fin Nf → ℂˣ) {b a : ℤ}
    (hs : 4 * b < ∑ i, (8 * (C.L i : ℤ) ^ 2 - 4 * Nf * (C.L i ^ 2 / 4 : ℕ)) - 8 ∨
      4 * (a + δ * b) < 6 * (Fintype.card ι : ℤ) + 2 * ∑ i, (C.nn i : ℤ) - 8 -
        2 * Nf * (∑ i, if C.L i % 2 = 1 then |C.a i| else 0) +
        δ * (∑ i, (8 * (C.L i : ℤ) ^ 2 - 4 * Nf * (C.L i ^ 2 / 4 : ℕ)) - 8)) :
    (formZ C.V u * lambdaChi C.V t).coeff (wt b a) = 0 := by
  obtain ⟨X, hX, h1⟩ := lead_formZ (isDir_cone δ) C.tot_fst (full_mem h hδ hu)
  obtain ⟨Y, hY, h2⟩ := lead_lambdaChi (isDir_cone δ) t C.tot_fst (chi_mem h)
  refine (h1.mul (isDir_cone δ) h2).coeff_eq_zero ?_
  have h3 : (2 : ℕ) • ((2 : ℕ) • X) = -((2 : ℕ) • full ab u C.V : Wt) := by rw [hX]; abel
  rw [four_full] at h3
  rw [tot_abs] at hY
  have eB := congrArg degB h3
  have eA := congrArg degA h3
  have fB := congrArg degB hY
  have fA := congrArg degA hY
  have hl := C.low
  simp only [map_nsmul, map_neg, degB_wt, degA_wt] at eB eA fB fA
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at eB eA fB fA
  rw [mem_cone]
  rintro ⟨h4, h5⟩
  simp only [map_sub, map_add, map_nsmul, degB_wt, degA_wt] at h4 h5
  simp only [nsmul_eq_mul] at h4 h5
  have e1 : ∑ i, (8 * (C.L i : ℤ) ^ 2 - 4 * Nf * (C.L i ^ 2 / 4 : ℕ)) =
      ∑ i, 8 * (C.L i : ℤ) ^ 2 - 2 * Nf * ∑ i, 2 * ((C.L i ^ 2 / 4 : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at hs
  have e2 : ∑ i, 8 * (C.L i : ℤ) ^ 2 - 2 * Nf * ∑ i, 2 * ((C.L i ^ 2 / 4 : ℕ) : ℤ) - 8 =
      4 * (degB X + Nf * degB Y) := by linear_combination -eB - 2 * (Nf : ℤ) * fB
  rw [e2] at hs
  rcases hs with hs | hs
  · linarith
  · have e3 : 2 * (Nf : ℤ) * (∑ i, if C.L i % 2 = 1 then |C.a i| else 0) =
        -(4 * (Nf * degA Y)) := by linear_combination 2 * (Nf : ℤ) * fA
    rw [e3] at hs
    nlinarith

end Conf

end Wall
end Counts
