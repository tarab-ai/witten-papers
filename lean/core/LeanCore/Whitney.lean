/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.3, proof of Lemma 15.4 (i), formula (15.10).
This file: the algebra behind the gluing map `𝖲_Y`.

`m a` stands for the multiplication by the function `ρ_a`, `e a` for `u ↦ dρ_a ∧ u`, `d` for the
differential.  Formula (15.10) of the paper is a sum over all sequences `(a_0,…,a_p)`; the sequences
with the same set `I` together give `p! W_I ∧ c_I` with the Whitney form
`W_I = Σ_i (-1)^i ρ_{a_i} dρ_{a_0} ∧ … (no i) … ∧ dρ_{a_p}`; `W_I` is `wU` below (`wU_formula`).
-/
import LeanCore.Nerve

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The relations between the multiplications by a partition of unity, the exterior products with the
differentials of its functions, and `d`. -/
structure PartitionOps {R : Type*} [Ring R] (m e : V → R) (d : R) : Prop where
  me : ∀ a b, m a * e b = e b * m a
  ee : ∀ a b, e a * e b = -(e b * e a)
  e2 : ∀ a, e a * e a = 0
  dm : ∀ a, d * m a = e a + m a * d
  de : ∀ a, d * e a = -(e a * d)
  sum_m : ∑ a, m a = 1
  sum_e : ∑ a, e a = 0

section Ops

variable {R : Type*} [Ring R] (m e : V → R)

/-- `dρ_{a_0} ∧ … ∧ dρ_{a_p}` -/
def wE : List V → R
  | [] => 1
  | b :: l => e b * wE l

/-- the Whitney form of the sequence `(a_0,…,a_p)` -/
def wU : List V → R
  | [] => 0
  | b :: l => m b * wE e l - e b * wU l

/-- `W = Σ_i (-1)^i ρ_{a_i} dρ_{a_0} ∧ … (no i) … ∧ dρ_{a_p}` -/
theorem wU_formula (hme : ∀ a b, m a * e b = e b * m a) (l : List V) :
    wU m e l = ∑ i : Fin l.length, (-1 : ℤ) ^ (i : ℕ) • (m (l.get i) * wE e (l.eraseIdx i)) := by
  induction l with
  | nil => simp [wU]
  | cons b l ih =>
    rw [wU, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, pow_zero, List.getElem_cons_zero, one_smul,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ]
    rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wE, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← hme, pow_succ, mul_neg_one, neg_smul]

variable {m e} {d : R}

theorem wE_append (l l' : List V) : wE e (l ++ l') = wE e l * wE e l' := by
  induction l with
  | nil => simp [wE]
  | cons b l ih => simp [wE, ih, mul_assoc]

theorem wE_zero {a : V} (he : e a = 0) {l : List V} (h : a ∈ l) : wE e l = 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rw [wE, he, zero_mul]
    · rw [wE, ih h, mul_zero]

/-- the Whitney form is `0` where one of its functions vanishes -/
theorem wU_zero {a : V} (hm : m a = 0) (he : e a = 0) {l : List V} (h : a ∈ l) : wU m e l = 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rw [wU, he, hm]; simp
    · rw [wU, ih h, wE_zero he h]; simp

variable (P : PartitionOps m e d)
include P

theorem wE_swap (a b : V) (l : List V) : wE e (a :: b :: l) = -wE e (b :: a :: l) := by
  simp only [wE]
  rw [← mul_assoc, P.ee a b]; noncomm_ring

theorem wU_swap (a b : V) (l : List V) : wU m e (a :: b :: l) = -wU m e (b :: a :: l) := by
  simp only [wU, wE]
  have h1 := P.me a b
  have h2 := P.me b a
  have h3 := P.ee a b
  calc m a * (e b * wE e l) - e a * (m b * wE e l - e b * wU m e l)
      = (m a * e b) * wE e l - (e a * m b) * wE e l + (e a * e b) * wU m e l := by noncomm_ring
    _ = (e b * m a) * wE e l - (m b * e a) * wE e l + (-(e b * e a)) * wU m e l := by
        rw [h1, h2, h3]
    _ = _ := by noncomm_ring

theorem wE_mem {b : V} {l : List V} (h : b ∈ l) : wE e (b :: l) = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [wE]; rw [← mul_assoc, P.e2, zero_mul]
    · rw [wE_swap P, wE, ih h, mul_zero, neg_zero]

theorem wU_mem {b : V} {l : List V} (h : b ∈ l) : wU m e (b :: l) = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [wU, wE]
      have h1 := P.me b b
      have h2 := P.e2 b
      calc m b * (e b * wE e l) - e b * (m b * wE e l - e b * wU m e l)
          = (m b * e b) * wE e l - (e b * m b) * wE e l + (e b * e b) * wU m e l := by noncomm_ring
        _ = 0 := by rw [h1, h2]; simp
    · rw [wU_swap P, wU, ih h, wE_mem P h]; simp

/-- the sum over the first element -/
theorem sum_wU (l : List V) : ∑ b, wU m e (b :: l) = wE e l := by
  simp only [wU]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, P.sum_m, P.sum_e]; simp

theorem d_wE (l : List V) : d * wE e l = (-1 : ℤ) ^ l.length • (wE e l * d) := by
  induction l with
  | nil => simp [wE]
  | cons b l ih =>
    rw [wE, ← mul_assoc, P.de, neg_mul, mul_assoc, ih, List.length_cons, pow_succ, mul_neg_one,
      neg_smul, mul_smul_comm, mul_assoc]

/-- `d` of a Whitney form: `d (W_I ∧ u) = (-1)^p W_I ∧ d u + (p+1) dρ_{a_0} ∧ … ∧ dρ_{a_p} ∧ u` -/
theorem d_wU (l : List V) :
    d * wU m e l = -((-1 : ℤ) ^ l.length • (wU m e l * d)) + (l.length : ℤ) • wE e l := by
  induction l with
  | nil => simp [wU]
  | cons b l ih =>
    have h1 : d * wU m e (b :: l) = d * m b * wE e l - d * e b * wU m e l := by
      rw [wU]; noncomm_ring
    rw [h1, P.dm, P.de]
    have h2 : (e b + m b * d) * wE e l - -(e b * d) * wU m e l
        = e b * wE e l + m b * (d * wE e l) + e b * (d * wU m e l) := by noncomm_ring
    rw [h2, d_wE P, ih, List.length_cons, pow_succ, mul_neg_one]
    simp only [wU, wE]
    push_cast
    rw [mul_smul_comm, mul_add, mul_neg, mul_smul_comm, mul_smul_comm, sub_mul, add_smul, one_smul,
      neg_smul, neg_neg, smul_sub, mul_assoc, mul_assoc]
    abel

end Ops

section Sorted

variable {R : Type*} [Ring R] {m e : V → R} {d : R}

theorem wUE_orderedInsert (P : PartitionOps m e d) (b : V) (l : List V)
    (hl : l.Pairwise (· < ·)) (hb : b ∉ l) :
    wU m e (b :: l) = (-1 : ℤ) ^ (l.countP (· < b)) • wU m e (l.orderedInsert (· ≤ ·) b) ∧
    wE e (b :: l) = (-1 : ℤ) ^ (l.countP (· < b)) • wE e (l.orderedInsert (· ≤ ·) b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.mem_cons, not_or] at hb
    by_cases hab : b ≤ a
    · have h0 : (a :: l).countP (· < b) = 0 := by
        rw [List.countP_eq_zero]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simpa using hab
        · simpa using hab.trans (hl.1 c hc).le
      rw [h0, List.orderedInsert_cons_of_le _ _ hab]; simp
    · obtain ⟨h1, h2⟩ := ih hl.2 hb.2
      have hab' : a < b := not_le.mp hab
      have hc : (a :: l).countP (· < b) = l.countP (· < b) + 1 := by
        rw [List.countP_cons_of_pos (by simpa using hab')]
      rw [hc, List.orderedInsert_of_not_le _ _ hab]
      constructor
      · rw [wU_swap P, wU, h1, h2, wU, pow_succ, mul_neg_one, neg_smul, mul_smul_comm,
          mul_smul_comm, smul_sub]
      · rw [wE_swap P, wE, h2, wE, pow_succ, mul_neg_one, neg_smul, mul_smul_comm]

/-- the Whitney form of a finite set -/
def wUF (m e : V → R) (I : Finset V) : R := wU m e (I.sort (· ≤ ·))
/-- the product of the differentials for a finite set -/
def wEF (e : V → R) (I : Finset V) : R := wE e (I.sort (· ≤ ·))

theorem sort_insert_eq {b : V} {I : Finset V} (hb : b ∉ I) :
    (insert b I).sort (· ≤ ·) = (I.sort (· ≤ ·)).orderedInsert (· ≤ ·) b := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm)
    (Finset.pairwise_sort _ _)
    (List.Pairwise.orderedInsert b _ (Finset.pairwise_sort _ _)) ?_
  refine List.Perm.trans ?_ (List.perm_orderedInsert _ b _).symm
  exact (Finset.sort_perm_toList _ _).trans
    ((Finset.toList_insert hb).trans (List.Perm.cons b (Finset.sort_perm_toList _ _).symm))

theorem countP_sort (b : V) (I : Finset V) :
    (I.sort (· ≤ ·)).countP (· < b) = #{c ∈ I | c < b} := by
  rw [List.countP_eq_length_filter, ← Multiset.coe_card, ← Multiset.filter_coe, Finset.sort_eq,
    ← Finset.filter_val]; rfl

theorem wU_cons_sort (P : PartitionOps m e d) {b : V} {I : Finset V} (hb : b ∉ I) :
    wU m e (b :: I.sort (· ≤ ·)) = (-1 : ℤ) ^ (#{c ∈ I | c < b}) • wUF m e (insert b I) := by
  have h1 : (I.sort (· ≤ ·)).Pairwise (· < ·) := Finset.sortedLT_sort I |>.pairwise
  rw [(wUE_orderedInsert P b _ h1 (by simpa using hb)).1, countP_sort, wUF, sort_insert_eq hb]

theorem wUF_zero {a : V} (hm : m a = 0) (he : e a = 0) {I : Finset V} (h : a ∈ I) :
    wUF m e I = 0 := wU_zero hm he (by simpa using h)

end Sorted

section Chain

variable {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [AddCommGroup A] [Module 𝕜 A]
  {m e : V → Module.End 𝕜 A} {d : Module.End 𝕜 A}

/-- **The algebraic core of `d 𝖲_Y = 𝖲_Y D`**, on an open set where every set `J` of vertices is a
simplex or contains a vertex `a` with `ρ_a = 0` there. -/
theorem whitney_chain (P : PartitionOps m e d) (𝒩 : Nerve V)
    (good : ∀ J : Finset V, J.Nonempty → J ∈ 𝒩.simp ∨ ∃ a ∈ J, m a = 0 ∧ e a = 0)
    (x : 𝒩.S → A) :
    d (∑ I, (𝒩.idx.rk I).factorial • wUF m e I.1 (x I))
      = ∑ J, (𝒩.idx.rk J).factorial • wUF m e J.1
          (((-1 : ℤ) ^ 𝒩.idx.rk J) • d (x J) + ∑ I, eps I.1 J.1 • x I) := by
  have hlen : ∀ I : 𝒩.S, (I.1.sort (· ≤ ·)).length = 𝒩.idx.rk I + 1 := by
    intro I
    have h3 := Finset.card_pos.mpr (𝒩.ne I.1 I.2)
    rw [Finset.length_sort]
    change #I.1 = #I.1 - 1 + 1
    omega
  -- `d` of one term
  have h1 : ∀ I : 𝒩.S, d (wUF m e I.1 (x I)) = ((-1 : ℤ) ^ 𝒩.idx.rk I) • wUF m e I.1 (d (x I))
      + (𝒩.idx.rk I + 1) • wEF e I.1 (x I) := by
    intro I
    have h := congrArg (fun f : Module.End 𝕜 A => f (x I)) (d_wU P (I.1.sort (· ≤ ·)))
    rw [hlen, pow_succ, mul_neg_one, neg_smul, neg_neg] at h
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h
    rw [wUF, wEF, h]
    congr 1
    rw [← natCast_zsmul]
  -- the sum over the simplices `J = I ∪ {a}`
  have h2 : ∀ I : 𝒩.S, ∑ J : 𝒩.S, eps I.1 J.1 • ((𝒩.idx.rk J).factorial • wUF m e J.1 (x I))
      = (𝒩.idx.rk I + 1).factorial • wEF e I.1 (x I) := by
    intro I
    rw [sum_eps 𝒩 I.1 (fun J => (𝒩.idx.rk J).factorial • wUF m e J.1 (x I))]
    have h3 : wEF e I.1 (x I) = ∑ a, wU m e (a :: I.1.sort (· ≤ ·)) (x I) := by
      rw [wEF, ← sum_wU P, LinearMap.sum_apply]
    rw [h3, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · have hrk : 𝒩.idx.rk ⟨insert a I.1, h.2⟩ = 𝒩.idx.rk I + 1 := by
        apply 𝒩.eps_rk
        rw [eps_insert h.1]
        exact pow_ne_zero _ (by norm_num)
      rw [hrk, wU_cons_sort P h.1, LinearMap.smul_apply, smul_comm]
    · by_cases ha : a ∈ I.1
      · rw [wU_mem P (by simpa using ha)]; simp
      · have hn : insert a I.1 ∉ 𝒩.simp := fun h' => h ⟨ha, h'⟩
        obtain ⟨b, hb, hm, he⟩ := (good _ (Finset.insert_nonempty a I.1)).resolve_left hn
        rw [wU_zero hm he (a := b) (by simpa using hb)]; simp
  calc d (∑ I, (𝒩.idx.rk I).factorial • wUF m e I.1 (x I))
      = ∑ I, (𝒩.idx.rk I).factorial • (((-1 : ℤ) ^ 𝒩.idx.rk I) • wUF m e I.1 (d (x I)))
        + ∑ I, (𝒩.idx.rk I + 1).factorial • wEF e I.1 (x I) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_nsmul, h1, smul_add, smul_smul, Nat.factorial_succ, mul_comm (𝒩.idx.rk I + 1)]
    _ = ∑ J, (𝒩.idx.rk J).factorial • (((-1 : ℤ) ^ 𝒩.idx.rk J) • wUF m e J.1 (d (x J)))
        + ∑ J : 𝒩.S, ∑ I : 𝒩.S,
            eps I.1 J.1 • ((𝒩.idx.rk J).factorial • wUF m e J.1 (x I)) := by
        rw [Finset.sum_comm (f := fun (J I : 𝒩.S) =>
          eps I.1 J.1 • ((𝒩.idx.rk J).factorial • wUF m e J.1 (x I)))]
        congr 1
        exact Finset.sum_congr rfl fun I _ => (h2 I).symm
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_add, smul_add, map_zsmul, map_sum, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_zsmul, smul_comm]

end Chain

end LeanCore
