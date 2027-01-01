/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.SphereCoset
import Mathlib.Topology.Connected.PathConnected

/-!
# The special orthogonal group is connected

## Main statements

* `Matrix.isPathConnected_fixing`: the group of the `g ∈ SO(n)` that fix `eₖ`, `k ∈ S`, is path
  connected.
* `Matrix.isPathConnected_specialOrthogonalGroup`: **`SO(n)` is path connected**.

The proof is by induction on the number of the indices outside of `S`: an element `g` is the product
of two reflections, which can be moved to `1`, and an element that fixes one more basis vector.
-/

open Set
open scoped unitInterval

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Set n} {i : n}

omit [DecidableEq n] in
/-- `w ⬝ᵥ w ≥ 0` for a real vector. -/
theorem dotProduct_self_nonneg' (w : n → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (w k)

/-- The product of the reflections of `w` and `eᵢ` can be joined to `1`, if `w · eᵢ ≥ 0`. -/
theorem joinedIn_refl_mul_refl (hi : i ∉ S) {w : n → ℝ} (hw : w ⬝ᵥ w ≠ 0) (hwS : ∀ k ∈ S, w k = 0)
    (hwi : 0 ≤ w i) :
    JoinedIn (fixing S : Set (Matrix n n ℝ)) 1 (refl w * refl (Pi.single i 1)) := by
  let v : ℝ → n → ℝ := fun t => (1 - t) • Pi.single i 1 + t • w
  have hw0 : 0 < w ⬝ᵥ w := lt_of_le_of_ne (dotProduct_self_nonneg' w) hw.symm
  have hv : ∀ t ∈ I, v t ⬝ᵥ v t ≠ 0 := fun t ht => by
    have h1 : v t ⬝ᵥ v t = (1 - t) ^ 2 + 2 * t * (1 - t) * w i + t ^ 2 * (w ⬝ᵥ w) := by
      simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_single_one, single_one_dotProduct, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same]
      ring
    rw [h1]
    have h2 : 0 ≤ 2 * t * (1 - t) * w i :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.2 ht.2)) hwi
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      norm_num
    · have h3 : 0 < t ^ 2 * (w ⬝ᵥ w) := by positivity
      have h4 := sq_nonneg (1 - t)
      exact ne_of_gt (by linarith)
  have h1 : ∀ k ∈ S, (Pi.single i 1 : n → ℝ) k = 0 := fun k hk =>
    Pi.single_eq_of_ne (fun h : k = i => hi (h ▸ hk)) 1
  refine JoinedIn.ofLine (f := fun t => refl (v t) * refl (Pi.single i 1)) ?_ ?_ ?_ ?_
  · intro t ht
    have h2 : Continuous fun M : Matrix n n ℝ => M * refl (Pi.single i 1 : n → ℝ) :=
      Continuous.matrix_mul continuous_id continuous_const
    have h3 : Continuous v := by fun_prop
    exact (h2.continuousAt.comp ((continuousAt_refl (hv t ht)).comp
      h3.continuousAt)).continuousWithinAt
  · have h2 : v 0 = Pi.single i 1 := by simp [v]
    rw [h2, refl_mul_self (by rw [single_dotProduct_self]; exact one_ne_zero)]
  · have h2 : v 1 = w := by simp [v]
    rw [h2]
  · rintro _ ⟨t, ht, rfl⟩
    refine refl_mul_refl_mem (hv t ht) (by rw [single_dotProduct_self]; exact one_ne_zero)
      (fun k hk => ?_) h1
    simp only [v, Pi.add_apply, Pi.smul_apply, h1 k hk, hwS k hk, smul_zero, add_zero]

/-- For every `g ∈ fixing S` there is an element of `fixing S` with the same value at `eᵢ` that can
be joined to `1`. -/
theorem exists_joinedIn (hi : i ∉ S) (hj : ∃ j, j ∉ S ∧ j ≠ i) {g : Matrix n n ℝ}
    (hg : g ∈ fixing S) : ∃ r ∈ fixing S, r *ᵥ Pi.single i 1 = g *ᵥ Pi.single i 1 ∧
      JoinedIn (fixing S : Set (Matrix n n ℝ)) 1 r := by
  set u : n → ℝ := g *ᵥ Pi.single i 1 with hu
  have hgo := (mem_specialOrthogonalGroup_iff_transpose.1 hg.1).1
  have hu1 : u ⬝ᵥ u = 1 := by
    rw [hu, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, hgo, one_mulVec,
      single_dotProduct_self]
  have hu2 : ∀ k ∈ S, u k = 0 := fun k hk => mulVec_apply_eq_zero hi hg hk
  have h1 : ∀ {m : n}, m ∉ S → ∀ k ∈ S, (Pi.single m 1 : n → ℝ) k = 0 := fun {m} hm k hk =>
    Pi.single_eq_of_ne (fun h : k = m => hm (h ▸ hk)) 1
  have h2 : (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) = 2 * (1 + u i) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu1]
    simp
    ring
  by_cases h3 : (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) = 0
  · obtain ⟨j, hjS, hji⟩ := hj
    have h4 : ∀ m : n, (Pi.single m 1 : n → ℝ) ⬝ᵥ Pi.single m 1 ≠ 0 := fun m => by
      rw [single_dotProduct_self]
      exact one_ne_zero
    refine ⟨_, refl_mul_refl_mem (h4 j) (h4 i) (h1 hjS) (h1 hi), ?_,
      joinedIn_refl_mul_refl hi (h4 j) (h1 hjS) ?_⟩
    · have h5 : (Pi.single j 1 : n → ℝ) ⬝ᵥ Pi.single i 1 = 0 := by
        rw [single_dotProduct, one_mul]
        exact Pi.single_eq_of_ne hji 1
      rw [← mulVec_mulVec, refl_mulVec (Pi.single i 1), single_dotProduct_self, mulVec_sub,
        mulVec_smul, refl_mulVec, h5, mul_zero, zero_smul, sub_zero,
        eq_neg_of_add_eq_zero_right (dotProduct_self_eq_zero.1 h3)]
      module
    · rw [Pi.single_eq_of_ne hji.symm]
  · refine ⟨rot i u, rot_mem hi hu2 h3, rot_mulVec hu1 h3, joinedIn_refl_mul_refl hi h3
      (fun k hk => ?_) ?_⟩
    · rw [Pi.add_apply, h1 hi k hk, hu2 k hk, add_zero]
    · have h4 : 0 ≤ (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) := dotProduct_self_nonneg' _
      rw [h2] at h4
      rw [Pi.add_apply, Pi.single_eq_same]
      linarith

/-- If all basis vectors but one are fixed, then `g = 1`. -/
theorem eq_one_of_forall_mem (h : ∀ j, j ∉ S → j = i) (hi : i ∉ S) {g : Matrix n n ℝ}
    (hg : g ∈ fixing S) : g = 1 := by
  have h1 : g = diagonal fun k => if k = i then g i i else 1 := by
    ext a b
    by_cases hb : b = i
    · subst hb
      by_cases ha : a = b
      · subst ha
        rw [diagonal_apply_eq, ite_eq_left rfl]
      · have h2 : a ∈ S := by_contra fun h3 => ha (h a h3)
        have h3 := mulVec_apply_eq_zero hi hg h2
        rw [mulVec_single_one, col_apply] at h3
        rw [diagonal_apply_ne _ ha, h3]
    · have h2 : b ∈ S := by_contra fun h3 => hb (h b h3)
      have h3 := congrFun (hg.2 b h2) a
      rw [mulVec_single_one, col_apply] at h3
      rw [h3]
      by_cases hab : a = b
      · subst hab
        rw [Pi.single_eq_same, diagonal_apply_eq, ite_eq_right hb]
      · rw [Pi.single_eq_of_ne hab, diagonal_apply_ne _ hab]
  have h2 := (mem_specialOrthogonalGroup_iff_transpose.1 hg.1).2
  rw [h1, det_diagonal, Finset.prod_ite_eq' Finset.univ i (fun _ => g i i),
    ite_eq_left (Finset.mem_univ i)] at h2
  rw [h1, h2]
  simp

/-- Every element of `fixing S` is joined to `1` in `fixing S`; by induction on the number `m` of
the indices outside of `S`. -/
theorem joinedIn_fixing (m : ℕ) : ∀ S : Set n, Nat.card (Sᶜ : Set n) = m → ∀ g ∈ fixing S,
    JoinedIn (fixing S : Set (Matrix n n ℝ)) 1 g := by
  induction m with
  | zero =>
    intro S hS g hg
    have h1 : ∀ k, k ∈ S := fun k => by_contra fun hk => by
      have h2 : IsEmpty (Sᶜ : Set n) := Finite.card_eq_zero_iff.1 hS
      exact h2.false ⟨k, hk⟩
    have h2 : g = 1 := by
      ext a b
      have h3 := congrFun (hg.2 b (h1 b)) a
      rw [mulVec_single_one, col_apply] at h3
      rw [h3, one_eq_pi_single, Pi.single_comm]
    rw [h2]
    exact JoinedIn.refl (one_mem _)
  | succ m ih =>
    intro S hS g hg
    have h1 : (Sᶜ : Set n).Nonempty := by
      rw [← nonempty_coe_sort, ← not_isEmpty_iff, ← Finite.card_eq_zero_iff, hS]
      exact Nat.succ_ne_zero m
    obtain ⟨i, hi⟩ := h1
    by_cases hj : ∃ j, j ∉ S ∧ j ≠ i
    · obtain ⟨r, hr, hrg, h2⟩ := exists_joinedIn hi hj hg
      have hro := (mem_specialOrthogonalGroup_iff_transpose.1 hr.1).1
      have h3 := mul_mem (transpose_mem_fixing hr) hg
      have h4 : rᵀ * g ∈ fixing (insert i S) := by
        refine ⟨h3.1, ?_⟩
        rintro k (rfl | hk)
        · rw [← mulVec_mulVec, ← hrg, mulVec_mulVec, hro, one_mulVec]
        · exact h3.2 k hk
      have h5 : Nat.card ((insert i S)ᶜ : Set n) = m := by
        have h6 : (Sᶜ : Set n) = insert i (insert i S)ᶜ := by
          ext k
          by_cases hk : k = i
          · subst hk
            simpa using hi
          · simp [hk]
        have h7 := Set.ncard_insert_of_notMem (a := i) (s := (insert i S)ᶜ)
          (fun h => h (mem_insert i S)) (toFinite _)
        rw [← h6] at h7
        rw [Nat.card_coe_set_eq] at hS ⊢
        omega
      have h6 := (ih _ h5 _ h4).mono (fixing_anti (subset_insert i S))
      have h7 : Continuous fun M : Matrix n n ℝ => r * M :=
        Continuous.matrix_mul continuous_const continuous_id
      have h8 : JoinedIn (fixing S : Set (Matrix n n ℝ)) (r * 1) (r * (rᵀ * g)) :=
        (h6.map h7.continuousOn).mono (by
          rintro _ ⟨M, hM, rfl⟩
          exact mul_mem hr hM)
      rw [Matrix.mul_one, ← Matrix.mul_assoc, mul_transpose_of_mem hr.1, Matrix.one_mul] at h8
      exact h2.trans h8
    · push Not at hj
      rw [eq_one_of_forall_mem hj hi hg]
      exact JoinedIn.refl (one_mem _)

/-- **The stabilizers `fixing S` are path connected.** -/
theorem isPathConnected_fixing (S : Set n) :
    IsPathConnected (fixing S : Set (Matrix n n ℝ)) :=
  ⟨1, one_mem _, fun {g} hg => joinedIn_fixing _ S rfl g hg⟩

/-- **`SO(n)` is path connected.** -/
theorem isPathConnected_specialOrthogonalGroup :
    IsPathConnected (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
  rw [← fixing_empty]
  exact isPathConnected_fixing ∅

end Matrix
