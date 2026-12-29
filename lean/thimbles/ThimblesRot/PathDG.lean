-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Edges

/-!
# The differential graded algebra behind the Maurer-Cartan equation of `T^N`

`pathDG u` is the path algebra with one generator `[i, k]` of degree `1` for `i < k` and the differential
`d [i, k] = ∑ u(m) [i, m] [m, k]`.  It satisfies all the laws of `ChainDG`, for any signs `u`.

`isMC_iff_pathDG`: for `u(m) = η` (`m` lower), `u(m) = - η` (`m` upper), its Maurer-Cartan equation is the equation of GMW for the
interface amplitudes of `T^N`.
-/

universe u

open Thimbles.Model

namespace Thimbles.Rot

/-- The number of elements of `S` before `m`. -/
def before (S : Finset ℕ) (m : ℕ) : ℕ := (S.filter (· < m)).card

lemma before_erase_of_lt {S : Finset ℕ} {l m : ℕ} (hl : l ∈ S) (h : l < m) : before S m = before (S.erase l) m + 1 := by
  unfold before
  rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hl, h⟩)]
  have : 0 < (S.filter (· < m)).card := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, h⟩⟩
  omega

lemma before_erase_of_gt {S : Finset ℕ} {l m : ℕ} (h : m < l) : before (S.erase l) m = before S m := by
  unfold before
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp only [Finset.mem_filter, not_and]
  omega

/-- The signs of the path algebra. -/
def pathSigns (u : ℕ → ℤˣ) : ChainSigns where
  δ _ _ S m := u m * (-1) ^ before S m
  π _ _ _ _ _ := 1

/-- **The path algebra as a differential graded structure on `C`.** -/
def pathDG (N : ℕ) (u : ℕ → ℤˣ) : ChainDG N where
  toChainSigns := pathSigns u
  d_d i k _ y S _ := by
    let f : ℕ → ℕ → ℤ := fun m l => if l ∈ S.erase m then
      (u m * (-1) ^ before S m : ℤˣ) • (u l * (-1) ^ before (S.erase m) l : ℤˣ) • y ((S.erase m).erase l) else 0
    have h1 : (pathSigns u).d i k ((pathSigns u).d i k y) S = ∑ m ∈ S, ∑ l ∈ S, f m l := by
      refine Finset.sum_congr rfl fun m _ => ?_
      change _ • (∑ l ∈ S.erase m, _) = _
      rw [Finset.smul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun l _ => rfl
      ext l; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    have h2 : ∀ m ∈ S, ∀ l ∈ S, l < m → f l m = - f m l := by
      intro m hm l hl h
      have h3 : l ∈ S.erase m := Finset.mem_erase.mpr ⟨h.ne, hl⟩
      have h4 : m ∈ S.erase l := Finset.mem_erase.mpr ⟨h.ne', hm⟩
      simp only [f, h3, h4, ite_true]
      rw [before_erase_of_gt h, before_erase_of_lt hl h, Finset.erase_right_comm, smul_smul, smul_smul, ← Units.neg_smul]
      congr 1
      rw [pow_succ]
      simp only [mul_neg, mul_one, neg_mul, neg_neg]
      exact (mul_mul_mul_comm _ _ _ _).trans ((congrArg₂ (· * ·) (mul_comm _ _) (mul_comm _ _)).trans
        (mul_mul_mul_comm _ _ _ _))
    have h5 : ∀ m ∈ S, ∀ l ∈ S, f l m = - f m l := by
      intro m hm l hl
      rcases lt_trichotomy l m with h | h | h
      · exact h2 m hm l hl h
      · subst h; simp [f]
      · rw [h2 l hl m hm h, neg_neg]
    have h6 : ∑ m ∈ S, ∑ l ∈ S, f m l = - ∑ m ∈ S, ∑ l ∈ S, f m l := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l hl => h5 m hm l hl
    rw [h1]
    omega
  leibniz i j k _ _ _ r y y' hy S _ := by
    have hmul : ∀ (a b c : ℕ) (y y' : Finset ℕ → ℤ) (S : Finset ℕ), (pathSigns u).mul a b c y y' S =
        if b ∈ S then y (S.filter (· < b)) * y' (S.filter (b < ·)) else 0 := by
      intro a b c y y' S
      unfold ChainSigns.mul pathSigns
      simp only [one_smul]
    rw [hmul, hmul]
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, ite_eq_left hj]
      -- the terms before `j`, `j`, and after `j`
      have hS : S = S.filter (· < j) ∪ insert j (S.filter (j < ·)) := by
        ext m; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
        rcases lt_trichotomy m j with h | h | h
        · constructor
          · exact fun h' => Or.inl ⟨h', h⟩
          · rintro (h' | h' | h'); exacts [h'.1, h' ▸ hj, h'.1]
        · subst h; simp [hj]
        · constructor
          · exact fun h' => Or.inr (Or.inr ⟨h', h⟩)
          · rintro (h' | h' | h'); exacts [h'.1, h' ▸ hj, h'.1]
      have hdis : Disjoint (S.filter (· < j)) (insert j (S.filter (j < ·))) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [Finset.mem_insert, Finset.mem_filter] at h1 h2
        omega
      have hsum : ∀ g : ℕ → ℤ, ∑ m ∈ S, g m = ∑ m ∈ S.filter (· < j), g m + (g j + ∑ m ∈ S.filter (j < ·), g m) := by
        intro g
        conv_lhs => rw [hS]
        rw [Finset.sum_union hdis, Finset.sum_insert (by simp)]
      unfold ChainSigns.d
      simp only [hmul]
      rw [hsum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
        have e1 : (S.erase m).filter (· < j) = (S.filter (· < j)).erase m := Finset.filter_erase _ _ _
        have e2 : (S.erase m).filter (j < ·) = S.filter (j < ·) := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]; simp only [Finset.mem_filter]; omega
        have e3 : before (S.filter (· < j)) m = before S m := by
          unfold before; rw [Finset.filter_filter]; congr 1; ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
        rw [ite_eq_left (Finset.mem_erase.mpr ⟨by omega, hj⟩), e1, e2]
        change _ = ((u m * (-1) ^ before (S.filter (· < j)) m : ℤˣ) • _) * _
        rw [e3, smul_mul_assoc]; rfl
      · rw [ite_eq_right (Finset.notMem_erase j S), smul_zero, zero_add]
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
        have e1 : (S.erase m).filter (j < ·) = (S.filter (j < ·)).erase m := Finset.filter_erase _ _ _
        have e2 : (S.erase m).filter (· < j) = S.filter (· < j) := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]; simp only [Finset.mem_filter]; omega
        have e3 : before S m = (S.filter (· < j)).card + 1 + before (S.filter (j < ·)) m := by
          unfold before
          have h1 : S.filter (· < m) = S.filter (· < j) ∪ insert j ((S.filter (j < ·)).filter (· < m)) := by
            conv_lhs => rw [hS]
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨h | h | h, h'⟩
              exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨h, h'⟩)]
            · rintro (h | h | h)
              exacts [⟨Or.inl h, by omega⟩, ⟨Or.inr (Or.inl h), by omega⟩, ⟨Or.inr (Or.inr h.1), h.2⟩]
          rw [h1, Finset.card_union_of_disjoint, Finset.card_insert_of_notMem (by simp)]
          · ring
          · rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Finset.mem_insert, Finset.mem_filter] at h1 h2
            omega
        rw [ite_eq_left (Finset.mem_erase.mpr ⟨by omega, hj⟩), e1, e2]
        change (u m * (-1) ^ before S m : ℤˣ) • _ =
          _ * (_ * ((u m * (-1) ^ before (S.filter (j < ·)) m : ℤˣ) • _))
        by_cases hr : (S.filter (· < j)).card = r
        · rw [e3, hr, Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
        · rw [hy _ hr]; simp
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hmul, ite_eq_right fun h => hj (Finset.mem_of_mem_erase h), smul_zero]
  assoc i j k l _ hjk _ _ y y' y'' S _ := by
    unfold ChainSigns.mul pathSigns
    simp only [one_smul]
    have e1 : (S.filter (· < k)).filter (· < j) = S.filter (· < j) := by
      ext x; simp only [Finset.mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have e2 : (S.filter (j < ·)).filter (k < ·) = S.filter (k < ·) := by
      ext x; simp only [Finset.mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have e3 : (S.filter (· < k)).filter (j < ·) = (S.filter (j < ·)).filter (· < k) := Finset.filter_comm _ _ _
    simp only [Finset.mem_filter, e1, e2, e3, hjk, and_true]
    by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp [hj, hk, mul_assoc]

/-- The signs of `T^N`: `d [i, k] = η (∑_(m lower) [i, m][m, k] - ∑_(m upper) [i, m][m, k])`. -/
def signsTN (η : ℤˣ) (m : ℕ) : ℤˣ := η * if Even m then 1 else -1

lemma pathDG_ε (N : ℕ) (η : ℤˣ) (p r q : ℕ) : (pathDG N (signsTN η)).ε p r q = signAt η p r q := by
  change -((signsTN η r * (-1) ^ before {r} r) * 1) = _
  have h : before {r} r = 0 := by unfold before; simp
  rw [h, pow_zero, mul_one, mul_one]
  unfold signsTN signAt
  split_ifs <;> simp

/-- **The Maurer-Cartan equation of GMW for the interface amplitudes of `T^N`** is the Maurer-Cartan equation of the
differential graded algebra `pathDG`. -/
theorem isMC_iff_pathDG {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) (η : ℤˣ) (B : Amp (tN R θ N)) :
    IsMC (tN R θ N) η B ↔ (pathDG N (signsTN η)).IsMC (fam hθ B) := by
  rw [isMC_iff_fam hθ, ChainDG.isMC_iff]
  simp only [pathDG_ε]

end Thimbles.Rot
