-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# The Chan-Paton matrix of the rotation interface: `E^(N+1) = 1`

`chanPaton N` is the matrix (D.1) of GMW (see (7.177)) for `T^N`, where all `R_j` are `ℤ`.  GMW compute its characteristic
polynomial `x^N + … + x + 1`.  Here the relation `E^(N+1) = 1` is proved by a model: `E` is the rotation of the
regular `(N+1)`-gon, acting on the chords

  `T_j ↦ x_(j+1) - x_(N+1-j)` for `2 j < N`,   `T_j ↦ x_(j+1) - x_(j+2)` for `2 j ≥ N`.
-/

namespace Thimbles.Rot

open Matrix

/-- **The Chan-Paton matrix `E` of `𝔍^(+-+)`**, GMW (D.1), with `R_1 = … = R_(N-1) = 1`. -/
def chanPaton (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun i j =>
  - (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0)
  + (if (i : ℕ) = j + 1 then 1 else 0)
  - (if (i : ℕ) = 0 ∧ (j : ℕ) = N - 1 then 1 else 0)
  + (if (1 ≤ (j : ℕ) ∧ 2 * (j : ℕ) < N - 1) ∧ (i : ℕ) = N - j then 1 else 0)
  + (if 2 * (j : ℕ) < N - 2 ∧ (i : ℕ) = N - 1 - j then 1 else 0)

section
variable {N : ℕ}

/-- The row of the vacuum `1`: `T_1 ⊠ 𝔍^(+-+) = T_0`, as in GMW (7.131)-(7.133). -/
lemma chanPaton_one (hN : 2 ≤ N) (j : Fin N) : chanPaton N ⟨1, by omega⟩ j = if (j : ℕ) = 0 then 1 else 0 := by
  have := j.2
  unfold chanPaton
  by_cases h : (j : ℕ) = 0
  · simp only [h]
    rw [ite_eq_right (by omega), ite_eq_left (by simp), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega),
      ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega), ite_eq_right h]
    rfl

/-- The corner `x_a` of the `(N+1)`-gon, `a` modulo `N + 1`. -/
def corner (N a : ℕ) : ZMod (N + 1) → ℤ := Pi.single (a : ZMod (N + 1)) 1

lemma corner_add (a : ℕ) : corner N (a + (N + 1)) = corner N a := by
  unfold corner
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The rotation of the polygon. -/
def turn (N : ℕ) : (ZMod (N + 1) → ℤ) →ₗ[ℤ] (ZMod (N + 1) → ℤ) := LinearMap.funLeft ℤ ℤ fun a => a - 1

lemma turn_corner (a : ℕ) : turn N (corner N a) = corner N (a + 1) := by
  funext b
  change (Pi.single (a : ZMod (N + 1)) 1 : ZMod (N + 1) → ℤ) (b - 1) = (Pi.single ((a + 1 : ℕ) : ZMod (N + 1)) 1 : _ → ℤ) b
  rw [Pi.single_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  push_cast
  exact sub_eq_iff_eq_add

lemma turn_pow : (turn N) ^ (N + 1) = 1 := by
  have h : ∀ n : ℕ, ∀ v b, ((turn N) ^ n) v b = v (b - n) := by
    intro n
    induction n with
    | zero => intro v b; simp
    | succ n ih =>
      intro v b
      rw [pow_succ', mul_apply_eq_comp]
      change ((turn N) ^ n) v (b - 1) = _
      rw [ih]; push_cast; congr 1; ring
  refine LinearMap.ext fun v => funext fun b => ?_
  rw [h, ZMod.natCast_self, sub_zero]; rfl

/-- The chord of the thimble `T_j`. -/
def chord (N j : ℕ) : ZMod (N + 1) → ℤ :=
  corner N (j + 1) - corner N (if 2 * j < N then N + 1 - j else j + 2)

lemma chord_low {j : ℕ} (h : 2 * j < N) : chord N j = corner N (j + 1) - corner N (N + 1 - j) := by
  rw [chord, ite_eq_left h]

lemma chord_high {j : ℕ} (h : ¬ 2 * j < N) : chord N j = corner N (j + 1) - corner N (j + 2) := by
  rw [chord, ite_eq_right h]

lemma sum_at (P : Prop) [Decidable P] {a : ℕ} (ha : P → a < N) :
    ∑ i : Fin N, (if P ∧ (i : ℕ) = a then (1 : ℤ) else 0) • chord N i = if P then chord N a else 0 := by
  by_cases h : P
  · rw [Finset.sum_eq_single (⟨a, ha h⟩ : Fin N)]
    · simp [h]
    · intro b _ hb
      rw [ite_eq_right fun h' => hb (Fin.ext h'.2), zero_smul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · simp [h]

/-- **The matrix `E` is the rotation of the chords.** -/
lemma turn_chord (hN : 2 ≤ N) (j : Fin N) :
    turn N (chord N j) = ∑ i : Fin N, chanPaton N i j • chord N i := by
  have hj := j.2
  have e : ∑ i : Fin N, chanPaton N i j • chord N i =
      -(if (j : ℕ) = 0 then chord N 0 else 0) + (if (j : ℕ) + 1 < N then chord N (j + 1) else 0)
      - (if (j : ℕ) = N - 1 then chord N 0 else 0)
      + (if 1 ≤ (j : ℕ) ∧ 2 * (j : ℕ) < N - 1 then chord N (N - j) else 0)
      + (if 2 * (j : ℕ) < N - 2 then chord N (N - 1 - j) else 0) := by
    rw [← sum_at (N := N) ((j : ℕ) = 0) (a := 0) (by omega), ← sum_at (N := N) ((j : ℕ) + 1 < N) (a := j + 1) (by omega),
      ← sum_at (N := N) ((j : ℕ) = N - 1) (a := 0) (by omega),
      ← sum_at (N := N) (1 ≤ (j : ℕ) ∧ 2 * (j : ℕ) < N - 1) (a := N - j) (by omega),
      ← sum_at (N := N) (2 * (j : ℕ) < N - 2) (a := N - 1 - j) (by omega), ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((i : ℕ) = j + 1) ↔ ((j : ℕ) + 1 < N ∧ (i : ℕ) = j + 1) := by have := i.2; omega
    have h2 : ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ↔ ((j : ℕ) = 0 ∧ (i : ℕ) = 0) := and_comm
    have h3 : ((i : ℕ) = 0 ∧ (j : ℕ) = N - 1) ↔ ((j : ℕ) = N - 1 ∧ (i : ℕ) = 0) := and_comm
    unfold chanPaton
    simp only [← h1, h2, h3]
    module
  rw [e]
  have hper : ∀ a b, a = b + (N + 1) → corner N a = corner N b := fun a b h => by rw [h, corner_add]
  have hturn : turn N (chord N j) = corner N (j + 2) - corner N (if 2 * (j : ℕ) < N then N + 2 - j else j + 3) := by
    rw [chord, map_sub, turn_corner, turn_corner]
    congr 2
    split_ifs <;> omega
  rw [hturn]
  by_cases h0 : (j : ℕ) = 0
  · -- the thimble `T_0`
    rw [h0]
    by_cases h2 : N = 2
    · subst h2
      rw [chord_low (N := 2) (j := 0) (by omega), chord_high (N := 2) (j := 1) (by omega)]
      simp only [show (0 : ℕ) + 1 < 2 by omega, ite_true, show ¬ (0 : ℕ) = 2 - 1 by omega, ite_false,
        show ¬ (1 ≤ 0 ∧ 2 * 0 < 2 - 1) by omega, show ¬ (2 * 0 < 2 - 2) by omega, show 2 * 0 < 2 by omega]
      rw [hper (1 + 2) 0 rfl, hper (2 + 2 - 0) (0 + 1) rfl]
      abel
    · rw [chord_low (N := N) (j := 0) (by omega), chord_low (N := N) (j := 0 + 1) (by omega),
        chord_high (N := N) (j := N - 1 - 0) (by omega)]
      simp only [show (0 : ℕ) + 1 < N by omega, ite_true, show ¬ (0 : ℕ) = N - 1 by omega, ite_false,
        show ¬ (1 ≤ 0 ∧ 2 * 0 < N - 1) by omega, show (2 * 0 < N - 2) by omega, show 2 * 0 < N by omega]
      rw [hper (N + 2 - 0) 1 (by omega), show N + 1 - (0 + 1) = N by omega, show N - 1 - 0 + 1 = N by omega,
        show N - 1 - 0 + 2 = N + 1 - 0 by omega, show 0 + 1 + 1 = 0 + 2 by omega]
      abel
  · by_cases hl : 2 * (j : ℕ) < N
    · -- a lower thimble
      simp only [h0, ite_false, hl, ite_true, show (j : ℕ) + 1 < N by omega, show ¬ (j : ℕ) = N - 1 by omega]
      by_cases h1 : 2 * (j : ℕ) < N - 2
      · simp only [h1, ite_true, show 1 ≤ (j : ℕ) ∧ 2 * (j : ℕ) < N - 1 by omega, and_self]
        rw [chord_low (N := N) (j := j + 1) (by omega), chord_high (N := N) (j := N - j) (by omega),
          chord_high (N := N) (j := N - 1 - j) (by omega), show N + 1 - (j + 1 : ℕ) = N - j by omega,
          show N - 1 - (j : ℕ) + 1 = N - j by omega, show N - 1 - (j : ℕ) + 2 = N - j + 1 by omega,
          show N + 2 - (j : ℕ) = N - j + 2 by omega, show (j : ℕ) + 1 + 1 = j + 2 by omega]
        abel
      · by_cases h3 : 2 * (j : ℕ) + 2 = N
        · simp only [h1, ite_false, show 1 ≤ (j : ℕ) ∧ 2 * (j : ℕ) < N - 1 by omega, and_self, ite_true]
          rw [chord_high (N := N) (j := j + 1) (by omega), chord_high (N := N) (j := N - j) (by omega),
            show N - (j : ℕ) + 1 = j + 1 + 2 by omega, show N + 2 - (j : ℕ) = N - j + 2 by omega,
            show (j : ℕ) + 1 + 1 = j + 2 by omega]
          abel
        · simp only [h1, ite_false, show ¬ (1 ≤ (j : ℕ) ∧ 2 * (j : ℕ) < N - 1) by omega]
          rw [chord_high (N := N) (j := j + 1) (by omega), show N + 2 - (j : ℕ) = j + 1 + 2 by omega,
            show (j : ℕ) + 1 + 1 = j + 2 by omega]
          abel
    · -- an upper thimble
      simp only [h0, ite_false, hl, show ¬ (1 ≤ (j : ℕ) ∧ 2 * (j : ℕ) < N - 1) by omega,
        show ¬ 2 * (j : ℕ) < N - 2 by omega]
      by_cases h1 : (j : ℕ) + 1 < N
      · simp only [h1, ite_true, show ¬ (j : ℕ) = N - 1 by omega, ite_false]
        rw [chord_high (N := N) (j := j + 1) (by omega), show (j : ℕ) + 1 + 1 = j + 2 by omega,
          show (j : ℕ) + 1 + 2 = j + 3 by omega]
        abel
      · have h4 : (j : ℕ) = N - 1 := by omega
        simp only [h4, show ¬ N - 1 + 1 < N by omega, ite_false, ite_true]
        rw [chord_low (N := N) (j := 0) (by omega), show N - 1 + 2 = N + 1 - 0 by omega,
          hper (N - 1 + 3) (0 + 1) (by omega)]
        abel

/-- The chords are linearly independent: they form a tree on the corners of the polygon. -/
lemma chord_injective (c : Fin N → ℤ) (h : ∑ i, c i • chord N i = 0) : c = 0 := by
  have hval : ∀ a b : ℕ, a ≤ N + 1 → b ≤ N → 0 < b → corner N a (b : ZMod (N + 1)) = if a = b then 1 else 0 := by
    intro a b ha hb hb0
    unfold corner
    rw [Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show b < N + 1 by omega)]
    rcases eq_or_lt_of_le ha with h1 | h1
    · subst h1; rw [Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt h1]; exact eq_comm
  -- the coefficient at the corner `j + 1`
  have key : ∀ j : Fin N, (∀ i : Fin N, i ≠ j →
      (c i = 0 ∨ (if 2 * (i : ℕ) < N then N + 1 - (i : ℕ) else i + 2) ≠ j + 1)) → c j = 0 := by
    intro j hj
    have h1 := congrFun h ((j + 1 : ℕ) : ZMod (N + 1))
    rw [Finset.sum_apply, Finset.sum_eq_single j] at h1
    · have hj2 := j.2
      rw [Pi.smul_apply, chord, Pi.sub_apply, hval _ _ (by omega) (by omega) (by omega),
        hval _ _ (by split_ifs <;> omega) (by omega) (by omega), ite_eq_left rfl,
        ite_eq_right (by split_ifs <;> omega)] at h1
      simpa using h1
    · intro i _ hi
      have hi2 := i.2
      have hj2 := j.2
      rcases hj i hi with h2 | h2
      · rw [h2]; simp
      · rw [Pi.smul_apply, chord, Pi.sub_apply, hval _ _ (by omega) (by omega) (by omega),
          hval _ _ (by split_ifs <;> omega) (by omega) (by omega), ite_eq_right h2,
          ite_eq_right fun h' => hi (Fin.ext (by omega))]
        simp
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have hlow : ∀ j : Fin N, 2 * (j : ℕ) < N → c j = 0 := fun j hj => key j fun i _ => by
    refine Or.inr ?_
    have := i.2
    split_ifs <;> omega
  have hall : ∀ m, ∀ j : Fin N, (j : ℕ) = m → c j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      by_cases hl : 2 * (j : ℕ) < N
      · exact hlow j hl
      · refine key j fun i _ => ?_
        by_cases hi : 2 * (i : ℕ) < N
        · exact Or.inl (hlow i hi)
        · by_cases h3 : (i : ℕ) < j
          · exact Or.inl (ih i (by omega) i rfl)
          · refine Or.inr ?_
            rw [ite_eq_right hi]; omega
  exact funext fun j => hall _ j rfl

/-- **`E^(N+1) = 1`** for the Chan-Paton matrix `E` of `𝔍^(+-+)`, for every `N ≥ 2`.  (The shift by `2` acts as `1` on
the Grothendieck group.) -/
theorem chanPaton_pow (hN : 2 ≤ N) : (chanPaton N) ^ (N + 1) = 1 := by
  -- `L c = ∑ c_i · chord i`
  let L : (Fin N → ℤ) →ₗ[ℤ] (ZMod (N + 1) → ℤ) := Fintype.linearCombination ℤ fun i : Fin N => chord N i
  have hL : ∀ c, L c = ∑ i, c i • chord N i := fun c => Fintype.linearCombination_apply ℤ _ c
  have hstep : ∀ c, L ((chanPaton N).mulVec c) = turn N (L c) := by
    intro c
    rw [hL, hL, map_sum]
    simp only [map_smul, turn_chord hN, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hpow : ∀ n c, L (((chanPaton N) ^ n).mulVec c) = ((turn N) ^ n) (L c) := by
    intro n
    induction n with
    | zero => intro c; simp
    | succ n ih =>
      intro c
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih, hstep, pow_succ, mul_apply_eq_comp]
  have h1 : ∀ c, ((chanPaton N) ^ (N + 1)).mulVec c = c := by
    intro c
    have h2 := hpow (N + 1) c
    rw [turn_pow] at h2
    have h3 : L (((chanPaton N) ^ (N + 1)).mulVec c - c) = 0 := by
      rw [map_sub, h2]; simp
    rw [hL] at h3
    exact sub_eq_zero.mp (chord_injective _ h3)
  ext i j
  have h2 := congrFun (h1 (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at h2
  rw [Matrix.col_apply] at h2
  rw [h2, Pi.single_apply, Matrix.one_apply]

end

end Thimbles.Rot
