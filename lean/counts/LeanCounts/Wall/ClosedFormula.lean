/-
Context (true and complete): pure mathematics (multisets of weights, in Lean 4). Nothing here
concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Section 3.2: the cancellations between the numerator and
the denominator of formula (3.1), for `V = ⊕ S_L ⊗ M_L`. Here they are done for each pair of
weights of `⊕ M_L` separately, and for the sum of an arbitrary function `f` of the weights.
  * `str L a z`    the weights of `S_L ⊗ (α^{a/2} z)`
  * `cross_str`    what is left of `S_L ⊗ S_L'`: `L'` weights at each end
  * `net_str`      what is left of `Λ² S_L` and `Sym² S_L`: only weights of the denominator, `kk`
                   for each second weight of `S_L`
Nothing is assumed.
-/
import LeanCounts.Wall.Weights

namespace Counts
namespace Wall

/-- The weights of `S_L ⊗ (α^{a/2} z)`. -/
noncomputable def str (L : ℕ) (a : ℤ) (z : ℂ) : Multiset (Wt × ℂ) :=
  (Multiset.range L).map fun j : ℕ => (wt (2 * (j : ℤ) - (L - 1)) a, z)

section Strings

variable {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) (u : ℂ)

theorem tot_str (L : ℕ) (a : ℤ) (z : ℂ) :
    tot f (str L a z) = ∑ j ∈ Finset.range L, f (wt (2 * j - (L - 1)) a, z) := by
  rw [tot, str, Multiset.map_map]; rfl

/-- The factor that remains at an end of a string. -/
noncomputable def rr (b a : ℤ) (z : ℂ) : A :=
  f (wt b a, z) + f (wt (b - 1) (a + 1), z * u) + f (wt (b - 1) (a + 1), z * u⁻¹) -
    f (wt b (a + 2), z)

/-- The hyperinos. -/
noncomputable def hq (b a : ℤ) (z : ℂ) : A :=
  f (wt b (a + 2), z) + f (wt (b + 2) a, z) + f (wt (b + 1) (a + 1), z * u) +
    f (wt (b + 1) (a + 1), z * u⁻¹)

/-- The factors of the denominator that remain for each second weight of `S_L`. -/
noncomputable def kk (e a : ℤ) (z : ℂ) : A :=
  f (wt (2 - e) (a + 2), z) + f (wt (-e) (a + 2), z) + f (wt e a, z) + f (wt (e + 2) a, z) +
    f (wt (e - 1) (a + 1), z * u) + f (wt (e - 1) (a + 1), z * u⁻¹) +
    f (wt (e + 1) (a + 1), z * u) + f (wt (e + 1) (a + 1), z * u⁻¹)

/-- What remains of `Λ² S_L` and `Sym² S_L`. -/
noncomputable def dg : ℕ → ℤ → ℂ → A
  | 0, _, _ => 0
  | 1, a, z => -hq f u 0 a z
  | L + 2, a, z => dg L a z - kk f u (2 * L + 2) a z

theorem mulW_wt (b a b' a' : ℤ) (z z' : ℂ) :
    mulW (wt b a, z) (wt b' a', z') = (wt (b + b') (a + a'), z * z') := rfl

theorem hh_eq (b a : ℤ) (z : ℂ) : hh f u (wt b a, z) = hq f u b a z := by
  simp only [hh, hq, tot, hyper, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  have h1 : mulW (wt b a, z) (wt 0 2, 1) = (wt b (a + 2), z) :=
    Prod.ext (congrArg₂ wt (add_zero b) rfl) (mul_one z)
  have h2 : mulW (wt b a, z) (wt 2 0, 1) = (wt (b + 2) a, z) :=
    Prod.ext (congrArg₂ wt rfl (add_zero a)) (mul_one z)
  rw [h1, h2]
  change _ + (_ + (f (wt (b + 1) (a + 1), z * u) + f (wt (b + 1) (a + 1), z * u⁻¹))) = _
  abel

theorem pw_eq (b a : ℤ) (z : ℂ) :
    pw f u (wt b a, z) = rr f u b a z - rr f u (b + 2) a z := by
  rw [pw]
  change _ - hh f u (wt b a, z) = _
  rw [hh_eq]
  simp only [tot, gaugino, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  have h1 : mulW (wt b a, z) (0, 1) = (wt b a, z) :=
    Prod.ext (add_zero (wt b a)) (mul_one z)
  have h2 : mulW (wt b a, z) (wt 2 2, 1) = (wt (b + 2) (a + 2), z) :=
    Prod.ext rfl (mul_one z)
  rw [h1, h2]
  simp only [hq, rr]
  have h4 : b + 2 - 1 = b + 1 := by ring
  rw [h4]
  change _ + (_ + (f (wt (b - 1) (a + 1), z * u) + f (wt (b - 1) (a + 1), z * u⁻¹))) - _ = _
  abel

/-- The mixed terms of two strings. -/
theorem cross_str (L L' : ℕ) (a a' : ℤ) (z z' : ℂ) :
    cross f u (str L' a' z') (str L a z) = ∑ j ∈ Finset.range L',
      (rr f u (2 * j - (L' - 1) - (L - 1)) (a' + a) (z' * z) -
        rr f u (2 * j - (L' - 1) + (L + 1)) (a' + a) (z' * z)) := by
  rw [cross, tot_tensor, tot_str]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : ∀ g : Wt × ℂ → A, tot g ((str L a z).map (mulW (wt (2 * j - (L' - 1)) a', z'))) =
      ∑ i ∈ Finset.range L,
        g (mulW (wt (2 * j - (L' - 1)) a', z') (wt (2 * i - (L - 1)) a, z)) := by
    intro g
    rw [tot, str, Multiset.map_map, Multiset.map_map]; rfl
  rw [h0]
  have h := Finset.sum_range_sub' (fun i : ℕ =>
    rr f u (2 * j - (L' - 1) - (L - 1) + 2 * i) (a' + a) (z' * z)) L
  have h1 : (2 * j - (L' - 1) - (L - 1) + 2 * (L : ℕ) : ℤ) = 2 * j - (L' - 1) + (L + 1) := by ring
  rw [h1] at h
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulW_wt, pw_eq]
  congr 2
  · ring
  · push_cast; ring

/-- The pairs `i < j < N`, for a difference of values of a function of `i + j`. -/
private theorem pairs_sum (N : ℕ) (e : ℕ → Wt × ℂ) (r : ℕ → A)
    (h : ∀ i j, f (mulW (e i) (e j)) = r (i + j) - r (i + j + 1)) :
    tot f (ext2 ((Multiset.range N).map e)) =
      ∑ i ∈ Finset.range N, (r (2 * i + 1) - r (N + i)) := by
  induction N with
  | zero => simp [ext2_zero, tot_zero]
  | succ N ih =>
    rw [Multiset.range_succ, Multiset.map_cons, ext2_cons, tot_add, ih, Finset.sum_range_succ]
    have h1 : tot f (((Multiset.range N).map e).map (mulW (e N))) =
        ∑ i ∈ Finset.range N, (r (N + i) - r (N + (i + 1))) := by
      rw [tot, Multiset.map_map, Multiset.map_map, Finset.sum]
      exact congrArg _ (Multiset.map_congr rfl fun i _ => h N i)
    rw [h1, Finset.sum_range_sub' (fun i => r (N + i)) N, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    have h2 := Finset.sum_range_sub' (fun i => r (N + i)) N
    rw [Finset.sum_sub_distrib] at h2
    have h3 : ∑ i ∈ Finset.range N, r (N + 1 + i) = ∑ i ∈ Finset.range N, r (N + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by congr 1; ring
    have h4 : r (2 * N + 1) = r (N + 1 + N) := by congr 1; ring
    rw [h3, h4, ← sub_eq_zero]
    simp only [add_zero] at h2 ⊢
    rw [← sub_eq_zero] at h2
    rw [← neg_eq_zero, ← h2]
    abel

theorem net_str_sum (L : ℕ) (a : ℤ) (z : ℂ) :
    net f u (str L a z) = ∑ i ∈ Finset.range L, (rr f u (4 * i + 4 - 2 * L) (a + a) (z * z) -
      rr f u (2 * i + 2) (a + a) (z * z)) -
      ∑ i ∈ Finset.range L, hq f u (4 * i + 2 - 2 * L) (a + a) (z * z) := by
  rw [net, tot_str, str, pairs_sum (pw f u) L _ (fun s =>
    rr f u (2 * s + 2 - 2 * L) (a + a) (z * z))]
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 2 <;> · push_cast; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulW_wt, hh_eq]
      congr 1
      ring
  · intro i j
    rw [mulW_wt, pw_eq]
    congr 2 <;> · push_cast; ring

/-- The terms of one string. -/
theorem net_str (L : ℕ) (a : ℤ) (z : ℂ) :
    net f u (str L a z) = dg f u L (a + a) (z * z) := by
  rw [net_str_sum]
  generalize a + a = c
  generalize z * z = w
  induction L using Nat.twoStepInduction with
  | zero => simp [dg]
  | one =>
    simp only [Finset.sum_range_one, dg, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one,
      sub_self]
    norm_num
  | more L ih _ =>
    rw [dg, ← ih, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ' _ (L + 1), Finset.sum_range_succ _ L,
      Finset.sum_range_succ _ (L + 1), Finset.sum_range_succ _ L,
      Finset.sum_range_succ' (fun i : ℕ => hq f u (4 * i + 2 - 2 * (L + 2 : ℕ)) c w) (L + 1),
      Finset.sum_range_succ _ L]
    have h1 : ∀ i : ℕ, (4 * (i + 1 : ℕ) + 4 - 2 * (L + 2 : ℕ) : ℤ) = 4 * i + 4 - 2 * L := by
      intro i; push_cast; ring
    have h2 : ∀ i : ℕ, (4 * (i + 1 : ℕ) + 2 - 2 * (L + 2 : ℕ) : ℤ) = 4 * i + 2 - 2 * L := by
      intro i; push_cast; ring
    simp only [h1, h2]
    have h3 : (4 * (0 : ℕ) + 4 - 2 * (L + 2 : ℕ) : ℤ) = 2 - (2 * L + 2) := by push_cast; ring
    have h4 : (4 * (0 : ℕ) + 2 - 2 * (L + 2 : ℕ) : ℤ) = -(2 * L + 2) := by push_cast; ring
    have h5 : (4 * L + 4 - 2 * L : ℤ) = 2 * (L + 1 : ℕ) + 2 := by push_cast; ring
    have h6 : (4 * L + 2 - 2 * L : ℤ) = 2 * L + 2 := by ring
    rw [h3, h4, h5, h6]
    generalize (2 * L + 2 : ℤ) = e
    have h7 : kk f u e c w = -rr f u (2 - e) c w + hq f u (-e) c w + rr f u e c w +
        hq f u e c w := by
      simp only [kk, rr, hq]
      have e1 : -e + 2 = 2 - e := by ring
      have e2 : -e + 1 = 2 - e - 1 := by ring
      rw [e1, e2]
      abel
    rw [h7]
    abel

end Strings

end Wall
end Counts
