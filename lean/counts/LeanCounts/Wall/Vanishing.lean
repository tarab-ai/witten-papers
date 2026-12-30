/-
Context (true and complete): pure mathematics (degrees of weights, in Lean 4). Nothing here
concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Section 3.3: the zeros that do not contribute.
  * `Conf.Strings`       the degrees in `α` of `M_L` come from strings, so they are bounded by the
                         dimension of `M_L`
  * `Conf.vanish`        `𝒫` for `N_f ≤ 7`, and for `N_f = 8` if some `L` is odd or `dim ⊕ M_L ≥ 3`
  * `Conf.vanish_two`    `V = 2 S_L`
  * `Conf.vanish_half`   the sectors `q = -1/2`
Nothing is assumed.
-/
import LeanCounts.Wall.Degrees

namespace Counts
namespace Wall

/-- Four times the contribution of `S_L` to the lowest degree in `β`. -/
def term (Nf L : ℕ) : ℤ := 8 * (L : ℤ) ^ 2 - 4 * Nf * (L ^ 2 / 4 : ℕ)

theorem term_even (Nf m : ℕ) : term Nf (2 * m) = (32 - 4 * Nf) * (m : ℤ) ^ 2 := by
  have : (2 * m) ^ 2 / 4 = m ^ 2 := by rw [mul_pow]; omega
  rw [term, this]; push_cast; ring

theorem term_odd (Nf m : ℕ) :
    term Nf (2 * m + 1) = 8 + (32 - 4 * Nf) * ((m : ℤ) ^ 2 + m) := by
  have : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
    rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]; omega
  rw [term, this]; push_cast; ring

theorem term_nonneg {Nf : ℕ} (h : Nf ≤ 8) (L : ℕ) : 0 ≤ term Nf L := by
  have h1 : (0 : ℤ) ≤ 32 - 4 * Nf := by omega
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' L
  · rw [term_even]; positivity
  · rw [term_odd]; positivity

theorem le_term_odd {Nf : ℕ} (h : Nf ≤ 8) {L : ℕ} (hL : L % 2 = 1) : 8 ≤ term Nf L := by
  have h1 : (0 : ℤ) ≤ 32 - 4 * Nf := by omega
  obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m + 1 := ⟨L / 2, by omega⟩
  rw [term_odd]
  have : 0 ≤ (32 - 4 * Nf : ℤ) * ((m : ℤ) ^ 2 + m) := by positivity
  linarith

theorem le_term_even {Nf : ℕ} (h : Nf ≤ 7) {L : ℕ} (hL : L % 2 = 0) (h0 : 1 ≤ L) :
    4 ≤ term Nf L := by
  have h1 : (4 : ℤ) ≤ 32 - 4 * Nf := by omega
  obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m := ⟨L / 2, by omega⟩
  rw [term_even]
  have h2 : (1 : ℤ) ≤ (m : ℤ) ^ 2 := one_le_pow₀ (by omega)
  nlinarith

theorem term_even_eight {L : ℕ} (hL : L % 2 = 0) : term 8 L = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m := ⟨L / 2, by omega⟩
  rw [term_even]; norm_num

namespace Conf

variable {ι : Type*} [Fintype ι] {C : Conf ι} {Nf : ℕ} {u : ℂ}

/-- The degrees in `α` are bounded by the dimension of `M_L`: for one weight, and for two. -/
structure Strings (C : Conf ι) : Prop where
  one : ∀ i, |C.a i| + 1 ≤ C.nn i
  two : ∀ i j, i ≠ j → C.L i = C.L j → |C.a i + C.a j| + 4 ≤ 2 * C.nn i

theorem adm_large {δ : ℤ} (h : 2 * ∑ i, |C.a i| + 2 ≤ δ) : C.Adm δ := by
  have h1 : ∀ i, |C.a i| ≤ ∑ i, |C.a i| := fun i =>
    Finset.single_le_sum (f := fun i => |C.a i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ∀ i j, |C.a i + C.a j| ≤ 2 * ∑ i, |C.a i| := fun i j => by
    have := abs_add_le (C.a i) (C.a j); have := h1 i; have := h1 j; omega
  have h3 : ∀ i, 0 ≤ |C.a i| := fun i => abs_nonneg _
  exact ⟨fun i => by have := h1 i; have := h3 i; omega, fun i => by have := h1 i; omega,
    fun i j _ _ => by have := h2 i j; omega, fun i j _ => by have := h2 i j; omega⟩

theorem card_le_sum_nn : (Fintype.card ι : ℤ) ≤ ∑ i, (C.nn i : ℤ) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (Nat.cast_le (α := ℤ)).2 (C.nn_pos i)
  simpa using h

private theorem sum_term_eq : ∑ i, (8 * (C.L i : ℤ) ^ 2 - 4 * Nf * (C.L i ^ 2 / 4 : ℕ)) =
    ∑ i, term Nf (C.L i) := rfl

/-- Positive degree in `β`. -/
theorem vanish_big (hu : u ≠ 0) (t : Fin Nf → ℂˣ) (h : 8 < ∑ i, term Nf (C.L i)) {b a : ℤ}
    (hb : b ≤ 0) : (formZ C.V u * lambdaChi C.V t).coeff (wt b a) = 0 := by
  set A := ∑ i, |C.a i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hN : (0 : ℤ) ≤ Nf := Nat.cast_nonneg _
  have h1 : (∑ i, if C.L i % 2 = 1 then |C.a i| else 0) ≤ A :=
    Finset.sum_le_sum fun i _ => by
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _
  have h2 : 0 ≤ Nf * A := mul_nonneg hN hA0
  have h3 := abs_nonneg a
  have hδ : 0 ≤ 2 * A + 2 + 4 * |a| + 8 + 2 * (Nf * A) := by linarith
  refine coeff_eq_zero (δ := 2 * A + 2 + 4 * |a| + 8 + 2 * (Nf * A)) (adm_large (by linarith)) hδ
    hu t (Or.inr ?_)
  rw [sum_term_eq]
  have h4 := card_le_sum_nn (C := C)
  have h5 : (0 : ℤ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left h1 hN
  have h7 := mul_le_mul_of_nonneg_left (show 1 ≤ ∑ i, term Nf (C.L i) - 8 by linarith) hδ
  have h8 := mul_nonneg hδ (neg_nonneg.2 hb)
  have h9 := le_abs_self a
  linarith

/-- Degree `0` in `β`, and at least two strings. -/
theorem vanish_zero (hu : u ≠ 0) (t : Fin Nf → ℂˣ) (h : ∑ i, term Nf (C.L i) = 8)
    (h2 : 2 ≤ Fintype.card ι) (h3 : ∀ i, C.L i % 2 = 1 → C.a i = 0) {b a : ℤ} (hb : b ≤ 0)
    (ha : a ≤ 0) : (formZ C.V u * lambdaChi C.V t).coeff (wt b a) = 0 := by
  have hA0 : 0 ≤ ∑ i, |C.a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hδ : 0 ≤ 2 * ∑ i, |C.a i| + 2 := by linarith
  refine coeff_eq_zero (adm_large le_rfl) hδ hu t (Or.inr ?_)
  have h7 : (∑ i, if C.L i % 2 = 1 then |C.a i| else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      split_ifs with h6
      · rw [h3 i h6, abs_zero]
      · rfl
  rw [sum_term_eq, h, h7]
  have h4 := card_le_sum_nn (C := C)
  have h5 : (2 : ℤ) ≤ Fintype.card ι := by exact_mod_cast h2
  have h8 := mul_nonneg hδ (neg_nonneg.2 hb)
  linarith

/-- `N_f = 8`, all `L` even: degree `-1` in `β`. -/
theorem vanish_even (hu : u ≠ 0) (t : Fin 8 → ℂˣ) (he : ∀ i, C.L i % 2 = 0) {δ : ℤ}
    (hδ : 0 ≤ δ) (h : C.Adm δ) {b a : ℤ}
    (hs : 4 * (a + δ * b) < 6 * (Fintype.card ι : ℤ) + 2 * ∑ i, (C.nn i : ℤ) - 8 - 8 * δ) :
    (formZ C.V u * lambdaChi C.V t).coeff (wt b a) = 0 := by
  refine coeff_eq_zero h hδ hu t (Or.inr ?_)
  rw [sum_term_eq, Finset.sum_eq_zero fun i _ => term_even_eight (he i),
    Finset.sum_eq_zero fun i _ => ite_eq_right (by rw [he i]; exact zero_ne_one)]
  linarith

/-- The largest `M_L`. -/
private theorem exists_max (h : 1 ≤ Fintype.card ι) :
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ Fintype.card ι ∧ (∀ i, (C.nn i : ℤ) ≤ m) ∧
      m * m + (Fintype.card ι - m) ≤ ∑ i, (C.nn i : ℤ) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 h
  obtain ⟨i, hi⟩ := Finite.exists_max C.nn
  refine ⟨C.nn i, by exact_mod_cast C.nn_pos i, ?_, fun j => by exact_mod_cast hi j, ?_⟩
  · exact_mod_cast Finset.card_le_univ _
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => C.L j = C.L i)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => C.L j = C.L i), (C.nn j : ℤ) =
        C.nn i * C.nn i := by
      rw [Finset.sum_congr rfl fun j hj => ?_, Finset.sum_const, nsmul_eq_mul]
      · rfl
      · simp only [nn, (Finset.mem_filter.1 hj).2]
    have h2 : ((Finset.univ.filter fun j => ¬ C.L j = C.L i).card : ℤ) ≤
        ∑ j ∈ Finset.univ.filter (fun j => ¬ C.L j = C.L i), (C.nn j : ℤ) := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.filter (fun j => ¬ C.L j = C.L i)) =>
        (Nat.cast_le (α := ℤ)).2 (C.nn_pos j)
      simpa using this
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j => C.L j = C.L i)
    rw [Finset.card_univ] at h3
    have h4 : (C.nn i : ℤ) + (Finset.univ.filter fun j => ¬ C.L j = C.L i).card =
        Fintype.card ι := by exact_mod_cast h3
    linarith

theorem adm_even (hC : C.Strings) (he : ∀ i, C.L i % 2 = 0) {m δ : ℤ}
    (hm : ∀ i, (C.nn i : ℤ) ≤ m) (h1 : m ≤ δ) (h2 : 2 * m - 3 ≤ δ) : C.Adm δ :=
  ⟨fun i => by have := hC.one i; have := hm i; omega,
    fun i => by have := hC.one i; have := hm i; omega,
    fun i j hij h => by have := hC.two i j hij h; have := hm i; omega,
    fun i j h => absurd ((he i).trans (he j).symm) h⟩

/-- The sector `𝒫`, and more generally non-positive degrees. -/
theorem vanish (hu : u ≠ 0) (t : Fin Nf → ℂˣ) (hC : C.Strings) (hN : Nf ≤ 8)
    (h2 : 2 ≤ Fintype.card ι) (h : Nf ≤ 7 ∨ (∃ i, C.L i % 2 = 1) ∨ 3 ≤ Fintype.card ι) {b a : ℤ}
    (hb : b ≤ 0) (ha : a ≤ 0) : (formZ C.V u * lambdaChi C.V t).coeff (wt b a) = 0 := by
  classical
  rcases lt_or_ge 8 (∑ i, term Nf (C.L i)) with h3 | h3
  · exact vanish_big hu t h3 hb
  have h4 : ∀ i j, i ≠ j → term Nf (C.L i) + term Nf (C.L j) ≤ 8 := by
    intro i j hij
    refine le_trans ?_ h3
    rw [← Finset.sum_pair (f := fun i => term Nf (C.L i)) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => term_nonneg hN _
  by_cases ho : ∃ i, C.L i % 2 = 1
  · obtain ⟨i, hi⟩ := ho
    have h5 := Finset.single_le_sum (f := fun i => term Nf (C.L i))
      (fun j _ => term_nonneg hN _) (Finset.mem_univ i)
    have h6 := le_term_odd hN hi
    refine vanish_zero hu t (le_antisymm h3 (h6.trans h5)) h2 (fun j hj => ?_) hb ha
    have h7 : C.nn j = 1 := by
      refine Finset.card_eq_one.2 ⟨j, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩, fun j' hj' => ?_⟩⟩
      by_contra h8
      have h9 := (Finset.mem_filter.1 hj').2
      have := h4 j' j h8
      have := le_term_odd hN hj
      have := le_term_odd hN (L := C.L j') (by rw [h9]; exact hj)
      omega
    have h8 := hC.one j
    rw [h7] at h8
    have := abs_nonneg (C.a j)
    exact abs_eq_zero.1 (by push_cast at h8; omega)
  · have he : ∀ i, C.L i % 2 = 0 := fun i => by
      have h : ¬ C.L i % 2 = 1 := fun h => ho ⟨i, h⟩
      omega
    rcases Nat.lt_or_ge Nf 8 with h7 | h7
    · refine vanish_zero hu t (le_antisymm h3 ?_) h2 (fun j hj => absurd ⟨j, hj⟩ ho) hb ha
      have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        le_term_even (Nf := Nf) (by omega) (he i) (C.one_le i)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h8
      have : (2 : ℤ) ≤ Fintype.card ι := by exact_mod_cast h2
      linarith
    · obtain rfl : Nf = 8 := le_antisymm hN h7
      have h8 : 3 ≤ Fintype.card ι := by
        rcases h with h | h | h
        · omega
        · exact absurd h ho
        · exact h
      have h9 : (3 : ℤ) ≤ Fintype.card ι := by exact_mod_cast h8
      obtain ⟨m, m1, m2, m3, m4⟩ := exists_max (C := C) (by omega)
      rcases le_total m 3 with h10 | h10
      · refine vanish_even hu t he (δ := m) (by omega) (adm_even hC he m3 le_rfl (by omega)) ?_
        have := mul_nonneg (show 0 ≤ m by omega) (neg_nonneg.2 hb)
        rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl <;> linarith
      · refine vanish_even hu t he (δ := 2 * m - 3) (by omega)
          (adm_even hC he m3 (by omega) le_rfl) ?_
        have := mul_nonneg (show 0 ≤ 2 * m - 3 by omega) (neg_nonneg.2 hb)
        nlinarith

/-- `V = 2 S_L`: no degree in `α`. -/
theorem vanish_two (hu : u ≠ 0) (t : Fin 8 → ℂˣ) (h2 : Fintype.card ι = 2)
    (hn : ∀ i, C.nn i = 2) (h0 : ∀ i, C.a i = 0) (he : ∀ i, C.L i % 2 = 0) {b a : ℤ}
    (hb : b ≤ 0) (ha : a ≤ 0) : (formZ C.V u * lambdaChi C.V t).coeff (wt b a) = 0 := by
  refine vanish_even hu t he (δ := 1) zero_le_one ⟨fun i => by rw [h0]; norm_num,
    fun i => by rw [h0]; norm_num, fun i j _ _ => by rw [h0, h0]; norm_num,
    fun i j h => absurd ((he i).trans (he j).symm) h⟩ ?_
  simp only [hn, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  linarith

/-- The sectors `q = -1/2`. -/
theorem vanish_half (hu : u ≠ 0) (t : Fin 8 → ℂˣ) (hC : C.Strings) (h2 : 2 ≤ Fintype.card ι)
    {b a : ℤ} (hb : b ≤ 0) (ha : a ≤ 0) (h : b + a ≤ -2) :
    (formZ C.V u * lambdaChi C.V t).coeff (wt b a) = 0 := by
  rcases Nat.lt_or_ge 2 (Fintype.card ι) with h3 | h3
  · exact vanish hu t hC le_rfl h2 (Or.inr (Or.inr h3)) hb ha
  by_cases ho : ∃ i, C.L i % 2 = 1
  · exact vanish hu t hC le_rfl h2 (Or.inr (Or.inl ho)) hb ha
  have he : ∀ i, C.L i % 2 = 0 := fun i => by
    have h : ¬ C.L i % 2 = 1 := fun h => ho ⟨i, h⟩
    omega
  have h4 : (Fintype.card ι : ℤ) = 2 := by exact_mod_cast le_antisymm h3 h2
  obtain ⟨m, m1, m2, m3, m4⟩ := exists_max (C := C) (by omega)
  rw [h4] at m2 m4
  refine vanish_even hu t he (δ := m) (by omega) (adm_even hC he m3 le_rfl (by omega)) ?_
  rw [h4]
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl <;> linarith

end Conf

end Wall
end Counts
