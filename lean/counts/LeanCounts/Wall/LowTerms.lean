/-
Context (true and complete): pure mathematics (low coefficients of Laurent series, in Lean 4).
Nothing here concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Sections 3.2 and 3.3: the signs of the leading terms and
the terms `X₁`, `X₂`, for the factors that remain in formula (3.1).
  * `la`, `dg_la_even`, `dg_la_odd`, `cross_la`   signs: `-1` for each `S_L` with `L` even
  * `jj`, `dg_jj`, `cross_jj`, `cross_jj'`        the numbers of `Jet`, in the direction `β/α^δ`
  * `prod_lc`                                     the leading coefficient for the fermions `χ`
Nothing is assumed.
-/
import LeanCounts.Wall.Degrees

namespace Counts
namespace Wall

/-! ### Signs -/

/-- The leading coefficients, as elements of an additive group. -/
noncomputable def la (x : Wt × ℂ) : Additive ℂˣ := Additive.ofMul (toU (lam x))

theorem la_pos {b : ℤ} (h : 0 < b) (a : ℤ) (z : ℂ) : la (wt b a, z) = 0 := by
  have h1 : 0 < wt b a := wt_pos_iff.2 (Or.inl h)
  have : lam (wt b a, z) = 1 := by
    rw [lam, ite_eq_right h1.not_gt, ite_eq_right fun h2 => h1.ne' h2.1]
  rw [la, this, toU_eq (a := 1) Units.val_one.symm]; rfl

theorem la_neg {b : ℤ} (h : b < 0) (a : ℤ) (z : ℂ) :
    la (wt b a, z) = Additive.ofMul (toU (-z)) := by
  have h1 : wt b a < 0 := by
    rw [← neg_pos]; exact wt_pos_iff.2 (Or.inl (neg_pos.2 h))
  rw [la, lam, ite_eq_left h1]

theorem la_zero {a : ℤ} (h : 0 ≤ a) : la (wt 0 a, 1) = 0 := by
  have h1 : 0 ≤ wt 0 a := by
    rcases h.lt_or_eq with h | h
    · exact (wt_pos_iff.2 (Or.inr ⟨rfl, h⟩)).le
    · rw [← h]; exact le_rfl
  have : lam (wt 0 a, 1) = 1 := by
    rw [lam, ite_eq_right h1.not_gt, ite_eq_right fun h2 => h2.2 rfl]
  rw [la, this, toU_eq (a := 1) Units.val_one.symm]; rfl

theorem toU_add {z w : ℂ} {a : ℂˣ} (hz : z ≠ 0) (hw : w ≠ 0) (h : z * w = a) :
    Additive.ofMul (toU z) + Additive.ofMul (toU w) = Additive.ofMul a := by
  rw [← ofMul_mul]
  congr 1
  exact Units.ext (by rw [Units.val_mul, coe_toU hz, coe_toU hw, h])

/-- The sign `-1`. -/
noncomputable def sgn : Additive ℂˣ := Additive.ofMul (-1)

theorem sgn_add : sgn + sgn = 0 := by
  rw [sgn, ← ofMul_mul]; simp

theorem la_neg_one {b : ℤ} (h : b < 0) (a : ℤ) : la (wt b a, 1) = sgn := by
  rw [la_neg h, toU_eq (a := -1) (by simp)]; rfl

variable {u : ℂ}

theorem hyper_la : tot la (hyper u) = 0 := by
  simp only [tot, hyper, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  rw [la_zero (by norm_num), la_pos (by norm_num), la_pos (by norm_num), la_pos (by norm_num)]
  simp

theorem kk_la {e : ℤ} (he : 2 < e) (c : ℤ) : kk la u e c 1 = 0 := by
  rw [kk, la_neg_one (by omega), la_neg_one (by omega), la_pos (by omega), la_pos (by omega),
    la_pos (by omega), la_pos (by omega), la_pos (by omega), la_pos (by omega), sgn_add]
  simp

theorem dg_la_even (m : ℕ) {c : ℤ} (hc : -2 ≤ c) : dg la u (2 * m + 2) c 1 = sgn := by
  induction m with
  | zero =>
    have h1 : kk la u 2 c 1 = sgn := by
      simp only [kk]
      norm_num only
      rw [la_zero (by omega), la_neg_one (by omega), la_pos (by omega), la_pos (by omega),
        la_pos (by omega), la_pos (by omega), la_pos (by omega), la_pos (by omega)]
      simp
    simp only [dg, Nat.cast_zero, mul_zero, zero_add, h1, zero_sub]
    exact neg_eq_of_add_eq_zero_left sgn_add
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by ring, dg, ih, kk_la (by push_cast; omega), sub_zero]

theorem dg_la_odd (m : ℕ) {c : ℤ} (hc : -2 ≤ c) : dg la u (2 * m + 1) c 1 = 0 := by
  induction m with
  | zero =>
    simp only [zero_add, dg, hq]
    rw [la_zero (by omega), la_pos (by omega), la_pos (by omega), la_pos (by omega)]
    simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, dg, ih, kk_la (by push_cast; omega), sub_zero]

theorem rr_la_neg (hu : u ≠ 0) {b : ℤ} (hb : b < 0) (c : ℤ) {w : ℂ} (hw : w * w = 1) :
    rr la u b c w = 0 := by
  have hw' : w ≠ 0 := left_ne_zero_of_mul (hw ▸ one_ne_zero)
  rw [rr, la_neg hb, la_neg (by omega), la_neg (by omega), la_neg hb, add_assoc, toU_add (a := 1)
    (neg_ne_zero.2 (mul_ne_zero hw' hu)) (neg_ne_zero.2 (mul_ne_zero hw' (inv_ne_zero hu)))]
  · simp
  · rw [neg_mul_neg, mul_mul_mul_comm, hw, mul_inv_cancel₀ hu]; simp

theorem rr_la_pos {b : ℤ} (hb : 1 < b) (c : ℤ) (w : ℂ) : rr la u b c w = 0 := by
  rw [rr, la_pos (by omega), la_pos (by omega), la_pos (by omega), la_pos (by omega)]
  simp

theorem rr_la_zero (hu : u ≠ 0) : rr la u 0 0 1 = 0 := by
  rw [rr, la_zero le_rfl, la_neg (by omega), la_neg (by omega), la_zero (by omega), add_assoc,
    toU_add (a := 1) (by simpa using hu) (by simpa using hu)]
  · simp
  · simp [hu]

/-- The mixed terms do not contribute to the sign. -/
theorem cross_la (hu : u ≠ 0) {L L' : ℕ} (hL : L' ≤ L) (h2 : L % 2 = L' % 2) {z z' : ℂ} {a a' : ℤ}
    (ha : a' + a = 0) (hw : z' * z * (z' * z) = 1) (hw' : L' = L → z' * z = 1) :
    cross la u (str L' a' z') (str L a z) = 0 := by
  rw [cross_str, ha]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [rr_la_pos (b := 2 * j - (L' - 1) + (L + 1)) (by omega), sub_zero]
  rcases lt_or_ge (2 * j - (L' - 1) - (L - 1) : ℤ) 0 with h | h
  · exact rr_la_neg hu h _ hw
  · have h3 : (2 * j - (L' - 1) - (L - 1) : ℤ) = 0 := by omega
    rw [h3, hw' (by omega)]
    exact rr_la_zero hu

/-! ### The next coefficients -/

/-- The numbers of `Jet`, for the direction `(1, -δ)`. -/
noncomputable def jj (δ : ℤ) (x : Wt × ℂ) : ℂ × ℂ := (jet1 (wt 1 (-δ)) x, jet2 (wt 1 (-δ)) x)

variable {δ : ℤ}

theorem wt_inj {b a b' a' : ℤ} : wt b a = wt b' a' ↔ b = b' ∧ a = a' :=
  ⟨fun h => ⟨congrArg degB h, congrArg degA h⟩, fun h => by rw [h.1, h.2]⟩

theorem jj_eq_zero {b a : ℤ} {z : ℂ} (h1 : |wt b a| ≠ wt 1 (-δ)) (h2 : |wt b a| ≠ wt 2 (-δ - δ)) :
    jj δ (wt b a, z) = 0 := by
  have h2 : |wt b a| ≠ wt 1 (-δ) + wt 1 (-δ) := h2
  rw [jj, jet1, jet2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]; rfl

theorem jj_pos {b a : ℤ} (z : ℂ) (hb : 0 < b) (h1 : b = 1 → a ≠ -δ) (h2 : b = 2 → a ≠ -2 * δ) :
    jj δ (wt b a, z) = 0 := by
  refine jj_eq_zero ?_ ?_ <;> rw [abs_wt_pos hb, Ne, wt_inj]
  · exact fun h => h1 h.1 h.2
  · exact fun h => h2 h.1 (by linarith [h.2])

theorem jj_neg {b a : ℤ} (z : ℂ) (hb : b < 0) (h1 : b = -1 → a ≠ δ) (h2 : b = -2 → a ≠ 2 * δ) :
    jj δ (wt b a, z) = 0 := by
  refine jj_eq_zero ?_ ?_ <;> rw [abs_wt_neg hb, Ne, wt_inj]
  · exact fun h => h1 (by linarith [h.1]) (by linarith [h.2])
  · exact fun h => h2 (by linarith [h.1]) (by linarith [h.2])

theorem jj_zero (a : ℤ) (z : ℂ) : jj δ (wt 0 a, z) = 0 := by
  refine jj_eq_zero ?_ ?_ <;> rw [abs_wt_zero, Ne, wt_inj] <;> exact fun h => by omega

theorem jj_neg_two (z : ℂ) : jj δ (wt (-2) (2 * δ), z) = (0, 2 * z⁻¹) := by
  have h1 : |wt (-2) (2 * δ)| = wt 1 (-δ) + wt 1 (-δ) := by
    rw [abs_wt_neg (by norm_num)]
    exact wt_ext rfl (by simp only [map_add, degA_wt]; ring)
  have h2 : ¬ wt 1 (-δ) + wt 1 (-δ) = wt 1 (-δ) := fun h => by
    have : (1 + 1 : ℤ) = 1 := congrArg degB h
    omega
  have h3 : wt (-2) (2 * δ) < 0 := by
    rw [← neg_pos]; exact (wt_pos_iff (b := 2) (a := -(2 * δ))).2 (Or.inl (by norm_num))
  have h4 : zz (wt (-2) (2 * δ), z) = z⁻¹ := ite_eq_left h3
  rw [jj, jet1, jet2, h1, ite_eq_right h2, ite_eq_right h2, ite_eq_left rfl, h4]

theorem kk_jj {e : ℤ} (he : 4 < e) (c : ℤ) (z : ℂ) : kk (jj δ) u e c z = 0 := by
  rw [kk, jj_neg _ (by omega) (by omega) (by omega), jj_neg _ (by omega) (by omega) (by omega),
    jj_pos _ (by omega) (by omega) (by omega), jj_pos _ (by omega) (by omega) (by omega),
    jj_pos _ (by omega) (by omega) (by omega), jj_pos _ (by omega) (by omega) (by omega),
    jj_pos _ (by omega) (by omega) (by omega), jj_pos _ (by omega) (by omega) (by omega)]
  simp

theorem dg_jj (m : ℕ) (c : ℤ) (z : ℂ) :
    dg (jj δ) u (2 * m + 2) c z = -kk (jj δ) u 2 c z := by
  induction m with
  | zero => simp [dg]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by ring, dg, ih,
      kk_jj (e := 2 * ((2 * m + 2 : ℕ) : ℤ) + 2) (by push_cast; omega), sub_zero]

theorem hyper_jj (hδ : 1 ≤ δ) : tot (jj δ) (hyper u) = 0 := by
  simp only [tot, hyper, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  rw [jj_zero, jj_pos _ (by norm_num) (by omega) (by omega),
    jj_pos _ (by norm_num) (by omega) (by omega), jj_pos _ (by norm_num) (by omega) (by omega)]
  simp

/-- One `S_L`, `L` even, with the largest degree in `α`. -/
theorem kk_two_jj : kk (jj δ) u 2 (2 * δ - 2) 1 = (0, 2) := by
  simp only [kk]
  norm_num only
  rw [jj_zero, show (2 * δ - 2 + 2 : ℤ) = 2 * δ by ring, jj_neg_two,
    jj_pos _ (by norm_num) (by omega) (by omega), jj_pos _ (by norm_num) (by omega) (by omega),
    jj_pos _ (by norm_num) (by omega) (by omega), jj_pos _ (by norm_num) (by omega) (by omega),
    jj_pos _ (by norm_num) (by omega) (by omega), jj_pos _ (by norm_num) (by omega) (by omega)]
  simp

theorem kk_two_jj' : kk (jj 2) u 2 (-2) 1 = 0 := by
  simp only [kk]
  norm_num only
  rw [jj_zero, jj_neg _ (by norm_num) (by omega) (by omega),
    jj_pos _ (by norm_num) (by omega) (by omega), jj_pos _ (by norm_num) (by omega) (by omega),
    jj_pos _ (by norm_num) (by omega) (by omega), jj_pos _ (by norm_num) (by omega) (by omega),
    jj_pos _ (by norm_num) (by omega) (by omega), jj_pos _ (by norm_num) (by omega) (by omega)]
  simp

/-- The mixed terms of two different even numbers. The number `x` is `2` if they differ by 2. -/
theorem cross_jj {L L' : ℕ} (hL : L' < L) (h2 : L % 2 = L' % 2) : ∃ x : ℂ, ∀ z z' : ℂ,
    cross (jj 1) u (str L' 0 z') (str L 0 z) = (0, -(x * (z' * z)⁻¹)) := by
  refine ⟨∑ j ∈ Finset.range L', if (2 * j - (L' - 1) - (L - 1) : ℤ) = -2 then 2 else 0,
    fun z z' => ?_⟩
  rw [cross_str, Finset.sum_mul, ← Finset.sum_neg_distrib, add_zero]
  have h : ∀ (s : Finset ℕ) (f : ℕ → ℂ), ((0, ∑ j ∈ s, f j) : ℂ × ℂ) = ∑ j ∈ s, (0, f j) :=
    fun s f => Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have h3 : rr (jj 1) u (2 * j - (L' - 1) + (L + 1)) 0 (z' * z) = 0 := by
    rw [rr, jj_pos _ (by omega) (by omega) (by omega), jj_pos _ (by omega) (by omega) (by omega),
      jj_pos _ (by omega) (by omega) (by omega), jj_pos _ (by omega) (by omega) (by omega)]
    simp
  rw [h3, sub_zero]
  have hb : (2 * j - (L' - 1) - (L - 1) : ℤ) ≤ -2 := by omega
  generalize (2 * j - (L' - 1) - (L - 1) : ℤ) = b at hb ⊢
  rw [rr, jj_neg _ (by omega) (by omega) (by omega), jj_neg _ (by omega) (by omega) (by omega),
    jj_neg _ (by omega) (by omega) (by omega)]
  split_ifs with h4
  · have := jj_neg_two (δ := 1) (z' * z)
    rw [h4, show (0 + 2 : ℤ) = 2 * 1 by norm_num, this]
    simp
  · rw [jj_neg _ (by omega) (by omega) (by omega)]
    simp only [add_zero, sub_zero, zero_mul, neg_zero]
    rfl

/-- The mixed terms for `J₂`. -/
theorem cross_jj' (L : ℕ) (z z' : ℂ) : cross (jj 2) u (str L (-1) z') (str L 1 z) = 0 := by
  rw [cross_str]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  norm_num only
  have h3 : rr (jj 2) u (2 * j - (L - 1) + (L + 1)) 0 (z' * z) = 0 := by
    rw [rr, jj_pos _ (by omega) (by omega) (by omega), jj_pos _ (by omega) (by omega) (by omega),
      jj_pos _ (by omega) (by omega) (by omega), jj_pos _ (by omega) (by omega) (by omega)]
    simp
  rw [h3, sub_zero]
  have hb : (2 * j - (L - 1) - (L - 1) : ℤ) = 0 ∨ (2 * j - (L - 1) - (L - 1) : ℤ) ≤ -2 := by
    omega
  generalize (2 * j - (L - 1) - (L - 1) : ℤ) = b at hb ⊢
  rcases hb with rfl | hb
  · rw [rr, jj_zero, jj_zero, jj_neg _ (by omega) (by omega) (by omega),
      jj_neg _ (by omega) (by omega) (by omega)]
    simp
  · rw [rr, jj_neg _ (by omega) (by omega) (by omega), jj_neg _ (by omega) (by omega) (by omega),
      jj_neg _ (by omega) (by omega) (by omega), jj_neg _ (by omega) (by omega) (by omega)]
    simp

/-! ### The fermions `χ` -/

/-- A product over the weights of `S_L`: the two at the ends and the others. -/
@[to_additive /-- A sum over the weights of `S_L`: the two at the ends and the others. -/]
theorem prod_ends {M : Type*} [CommMonoid M] (F : ℤ → M) (L : ℕ) :
    ∏ j ∈ Finset.range (L + 2), F (2 * j - ((L + 2 : ℕ) - 1)) =
      F (-(L + 1)) * F (L + 1) * ∏ j ∈ Finset.range L, F (2 * j - (L - 1)) := by
  rw [Finset.prod_range_succ', Finset.prod_range_succ]
  have h1 : ∀ j : ℕ, (2 * (j + 1 : ℕ) - ((L + 2 : ℕ) - 1) : ℤ) = 2 * j - (L - 1) := by
    intro j; push_cast; ring
  have h2 : (2 * (L : ℤ) - (L - 1)) = L + 1 := by ring
  have h3 : (2 * (0 : ℕ) - ((L + 2 : ℕ) - 1) : ℤ) = -(L + 1) := by push_cast; ring
  simp only [h1, h2, h3]
  rw [mul_comm (F _) (F _), mul_assoc, mul_comm]

/-- The leading coefficient of a factor `1 + x`. -/
noncomputable def lc (w : ℂ) (x : Wt × ℂ) : ℂ :=
  if x.1 < 0 then x.2 * w else if x.1 = 0 then 1 + x.2 * w else 1

theorem prod_lc (L : ℕ) {a : ℤ} (z w : ℂ) (h : L % 2 = 1 → a = 0) :
    ((str L a z).map (lc w)).prod = (z * w) ^ (L / 2) * if L % 2 = 1 then 1 + z * w else 1 := by
  rw [str, Multiset.map_map]
  change ∏ j ∈ Finset.range L, lc w (wt (2 * j - (L - 1)) a, z) = _
  induction L using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h1 : (wt 0 0 : Wt) = 0 := rfl
    simp [h rfl, lc, h1]
  | more L ih _ =>
    have h1 : (0 : Wt) < wt (L + 1) a := wt_pos_iff.2 (Or.inl (by omega))
    have h2 : wt (-(L + 1)) a < (0 : Wt) := by
      rw [← neg_pos]
      exact (wt_pos_iff (b := - -(L + 1 : ℤ)) (a := -a)).2 (Or.inl (by omega))
    rw [prod_ends (fun b => lc w (wt b a, z)), ih fun h3 => h (by omega), Nat.add_mod_right,
      show (L + 2) / 2 = L / 2 + 1 by omega, lc, lc, ite_eq_left h2, ite_eq_right h1.not_gt,
      ite_eq_right h1.ne', pow_succ]
    ring

theorem card_str (L : ℕ) (a : ℤ) (z : ℂ) : (str L a z).card = L := by simp [str]

end Wall
end Counts
