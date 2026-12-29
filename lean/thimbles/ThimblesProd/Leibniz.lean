-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Product

/-!
# The Leibniz rule and the associativity of `m₂`

Let `T` be a Theory with the vacua on the circle, which satisfies the three identities `CupLaws` for four vacua.

* `leibniz`: `m₁ (m₂ (x, y)) = m₂ (m₁ x, y) + (-1)^p m₂ (x, m₁ y)`, `p` the degree of `x`.
* `m₂_assoc`: `m₂ (m₂ (x, y), z) = m₂ (x, m₂ (y, z))`, strictly.
-/

universe u

open scoped TensorProduct

namespace Thimbles.Model.Theory

section family
variable {R : Type u} [CommRing R] {𝕍 : Type} {T : Theory R 𝕍} {i j : 𝕍}

/-- The `n`-th term of the differential of a family `X t ∈ R_(i :: t)`. -/
noncomputable def dterm (X : ∀ t, T.path i t) (t : List 𝕍) (n : ℕ) : T.path i t :=
  if h : n + 1 < t.length then T.split i t n h (X (t.eraseIdx n)) else 0

lemma family_cast (X : ∀ t, T.path i t) {t t' : List 𝕍} (h : t = t') : T.pathCast i h (X t) = X t' := by
  subst h; rfl

lemma sum_dterm (X : ∀ t, T.path i t) (t : List 𝕍) :
    ∑ n : Fin (t.length - 1), T.split i t n (by omega) (X (t.eraseIdx n)) =
      ∑ n ∈ Finset.range (t.length - 1), dterm X t n := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℕ) + 1 < t.length := by omega
  rw [dterm, dite_eq_left h]

/-- The Leibniz rule for families. -/
lemma Joint.Laws.leibniz {J : T.Joint j} (hJ : J.Laws) (X Z : ∀ t, T.path i t) (Y : ∀ t, T.path j t)
    (A B : List 𝕍) (hB : B ≠ []) (hf₁ : IsFan T.z i (A ++ J.g B)) (hf₂ : IsFan T.z i (A ++ [j]))
    (hf₃ : IsFan T.z j B)
    (h₁ : ∀ n < A.length, Z (A.eraseIdx n ++ J.g B) = J.cat i (A.eraseIdx n) B (X (A.eraseIdx n ++ [j])) (Y B))
    (h₂ : ∀ n, n + 1 < B.length → Z (A ++ J.g (B.eraseIdx n)) =
      J.cat i A (B.eraseIdx n) (X (A ++ [j])) (Y (B.eraseIdx n)))
    (h₃ : ∀ n < J.s, Z ((A ++ J.g B).eraseIdx (A.length + n)) = 0)
    (he : ∀ n, n + 1 < B.length → J.g (B.eraseIdx n) = (J.g B).eraseIdx (J.s + n)) :
    ∑ n ∈ Finset.range ((A ++ J.g B).length - 1), dterm Z (A ++ J.g B) n =
      J.cat i A B (∑ n ∈ Finset.range ((A ++ [j]).length - 1), dterm X (A ++ [j]) n) (Y B) +
      (T.pathDeg i (A ++ [j])).negOnePow •
        J.cat i A B (X (A ++ [j])) (∑ n ∈ Finset.range (B.length - 1), dterm Y B n) := by
  have hlB : 0 < B.length := List.length_pos_iff.mpr hB
  have hl : (A ++ J.g B).length = A.length + (J.s + B.length) := by rw [List.length_append, hJ.length_g]
  have hl' : (A ++ [j]).length = A.length + 1 := by simp
  have e1 : (A ++ J.g B).length - 1 = A.length + (J.s + (B.length - 1)) := by omega
  have e2 : (A ++ [j]).length - 1 = A.length := by omega
  rw [e1, e2, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have e₁ : A.eraseIdx n ++ J.g B = (A ++ J.g B).eraseIdx n :=
      (List.eraseIdx_append_of_lt_length hn _).symm
    have e₂ : A.eraseIdx n ++ [j] = (A ++ [j]).eraseIdx n :=
      (List.eraseIdx_append_of_lt_length hn _).symm
    rw [dterm, dterm, dite_eq_left (by omega), dite_eq_left (by omega), ← family_cast Z e₁, h₁ n hn,
      ← family_cast X e₂]
    exact hJ.cat_split_left _ n i A B hn hB hf₁ hf₂ hf₃ e₁ e₂ _ _ _ _
  · rw [Finset.sum_eq_zero, zero_add, map_sum, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      have hn' : n + 1 < B.length := by omega
      have e : A ++ J.g (B.eraseIdx n) = (A ++ J.g B).eraseIdx (A.length + (J.s + n)) := by
        rw [he n hn', List.eraseIdx_append_of_length_le (by omega), Nat.add_sub_cancel_left]
      rw [dterm, dterm, dite_eq_left (by omega), dite_eq_left hn', ← family_cast Z e, h₂ n hn']
      exact hJ.cat_split_right _ n B hn' hf₃ A i _ rfl hf₁ hf₂ e _ _ _
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [dterm, h₃ n hn]
      split_ifs
      · exact map_zero _
      · rfl

end family

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {T : Theory R (Fin N)} {i j k l : Fin N}

lemma joint_laws (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) (j : Fin N) :
    (T.joint j).Laws := by
  unfold joint
  split_ifs with h
  · exact lowerJoint_laws j
  · exact upperJoint_laws hT (upper_of_le hθ hz h)

lemma joint_eraseIdx (j : Fin N) (B : List (Fin N)) (n : ℕ) :
    (T.joint j).g (B.eraseIdx n) = ((T.joint j).g B).eraseIdx ((T.joint j).s + n) := by
  unfold joint
  split_ifs with h
  · exact (congrArg (fun m => (j :: B).eraseIdx m) (add_comm 1 n)).symm
  · exact (congrArg (fun m => B.eraseIdx m) (zero_add n)).symm

/-- **The Leibniz rule**: `m₁` is a derivation for `m₂`. -/
theorem leibniz (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p p' q q' r r' : ℤ}
    (hpq : p + q = r) (hpq₁ : p' + q = r') (hpq₂ : p + q' = r') (hp : p + 1 = p') (hq : q + 1 = q')
    (hr : r + 1 = r') (x : T.HopTerm i j p) (y : T.HopTerm j k q) :
    T.hopD i k r r' hr (T.m₂ hpq x y) =
      T.m₂ hpq₁ (T.hopD i j p p' hp x) y + p.negOnePow • T.m₂ hpq₂ x (T.hopD j k q q' hq y) := by
  by_cases hij : i = j
  · subst hij
    have h0 : T.hopD i i p p' hp x = 0 := by
      rcases hop_self_cases hθ hz x with rfl | ⟨h, -⟩
      · exact map_zero _
      · rcases hop_self_cases hθ hz (T.hopD i i p p' hp x) with h1 | ⟨h1, -⟩
        · exact h1
        · omega
    rw [h0, map_zero, LinearMap.zero_apply, zero_add]
    rcases hop_self_cases hθ hz x with rfl | ⟨h, c, hx⟩
    · simp
    · subst h
      obtain rfl : q = r := by omega
      obtain rfl : q' = r' := by omega
      obtain rfl : x = c • T.one i := hop_ext fun t _ _ => hx t
      have h1 : ∀ {q : ℤ} (h : 0 + q = q) (y : T.HopTerm i k q), T.m₂ h (T.one i) y = y :=
        fun h y => hop_ext fun t _ _ => one_m₂ hθ hz h y t
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h1, h1, Int.negOnePow_zero, one_smul,
        map_smul]
  by_cases hjk : j = k
  · subst hjk
    have h0 : T.hopD j j q q' hq y = 0 := by
      rcases hop_self_cases hθ hz y with rfl | ⟨h, -⟩
      · exact map_zero _
      · rcases hop_self_cases hθ hz (T.hopD j j q q' hq y) with h1 | ⟨h1, -⟩
        · exact h1
        · omega
    rw [h0, map_zero, smul_zero, add_zero]
    rcases hop_self_cases hθ hz y with rfl | ⟨h, c, hy⟩
    · simp
    · subst h
      obtain rfl : p = r := by omega
      obtain rfl : p' = r' := by omega
      obtain rfl : y = c • T.one j := hop_ext fun t _ _ => hy t
      have h1 : ∀ {p : ℤ} (h : p + 0 = p) (x : T.HopTerm i j p), T.m₂ h x (T.one j) = x :=
        fun h x => hop_ext fun t _ _ => m₂_one hθ hz h x t
      rw [map_smul, map_smul, h1, map_smul (T.m₂ hpq₁ _), h1]
  by_cases hsj : Step i j
  swap
  · rw [hop_eq_zero hθ hz hij hsj x]; simp
  by_cases hsk : Step j k
  swap
  · rw [hop_eq_zero hθ hz hjk hsk y]; simp
  refine hop_ext fun t ht hl => ?_
  rw [ext_hopD hr _ ht hl, ext_add, ext_smul]
  have ht' := ht
  rw [hz] at ht'
  by_cases hj : 2 * (j : ℕ) < N → j ∈ t
  · obtain ⟨A, B, hB, rfl, hA', hB', hlB⟩ := exists_splitting hθ hsj hsk ht' hl hj
    have hA'' := hA'
    have hB'' := hB'
    rw [← hz] at hA' hB'
    have hJ := joint_laws hθ hz hT j
    rw [← T.joint_g] at ht ht' ⊢
    rw [ext_m₂ hθ hz hpq₁ hij hjk _ _ hB hA' hB' hlB, ext_m₂ hθ hz hpq₂ hij hjk _ _ hB hA' hB' hlB,
      ext_hopD hp x hA' (last_append i j A), ext_hopD hq y hB' hlB, sum_dterm (ext (T.m₂ hpq x y)),
      sum_dterm (ext x), sum_dterm (ext y),
      hJ.leibniz (ext x) (ext (T.m₂ hpq x y)) (ext y) A B hB ht hA' hB' ?_ ?_ ?_ fun n _ => joint_eraseIdx j B n]
    · by_cases hd : T.pathDeg i (A ++ [j]) = p
      · rw [hd]
      · rw [ext_eq_zero x (by tauto)]; simp
    · intro n hn
      have h1 : IsFan T.z i (A.eraseIdx n ++ [j]) := by
        have := hA'.eraseIdx (n := n) (by simpa using hn)
        rwa [List.eraseIdx_append_of_lt_length hn] at this
      exact ext_m₂ hθ hz hpq hij hjk x y hB h1 hB' hlB
    · intro n hn
      have h1 : B.eraseIdx n ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_eraseIdx, ite_eq_left (by omega), List.length_nil] at this
        omega
      exact ext_m₂ hθ hz hpq hij hjk x y h1 hA' (hB'.eraseIdx hn) ((last_eraseIdx j B hn).trans hlB)
    · intro n hn
      have hlow : 2 * (j : ℕ) < N := by
        by_contra h
        have h1 : (T.joint j).s = 0 := by rw [joint, ite_eq_right h]; rfl
        omega
      have h1 : (T.joint j).s = 1 := by rw [joint, ite_eq_left hlow]; rfl
      obtain rfl : n = 0 := by omega
      refine ext_m₂_eq_zero hpq hij x y hlow ?_
      rw [add_zero, List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, T.joint_g, mid, ite_eq_left hlow]
      intro h2
      rcases List.mem_append.mp h2 with h2 | h2
      · exact step_irrefl (step_of_isFan_concat hθ hA'' j h2)
      · exact step_irrefl (((isFan_iff' hθ).mp hB'').1 j h2)
  · obtain ⟨hlow, hjt⟩ : 2 * (j : ℕ) < N ∧ j ∉ t := by tauto
    rw [ext_m₂_eq_zero hpq₁ hij _ _ hlow hjt, ext_m₂_eq_zero hpq₂ hij _ _ hlow hjt, smul_zero, add_zero]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [ext_m₂_eq_zero hpq hij _ _ hlow fun h => hjt (List.mem_of_mem_eraseIdx h), map_zero]

lemma one_m₂' (hθ : SmallAngle θ N) (hz : T.z = vac θ N) {q : ℤ} (h : 0 + q = q) (y : T.HopTerm i k q) :
    T.m₂ h (T.one i) y = y := hop_ext fun t _ _ => one_m₂ hθ hz h y t

lemma m₂_one' (hθ : SmallAngle θ N) (hz : T.z = vac θ N) {p : ℤ} (h : p + 0 = p) (x : T.HopTerm i j p) :
    T.m₂ h x (T.one j) = x := hop_ext fun t _ _ => m₂_one hθ hz h x t

lemma joint_assoc (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) (j k : Fin N) :
    (T.joint j).AssocLaw (T.joint k) := by
  unfold joint
  split_ifs with h h' h'
  · exact lowerJoint_assoc _ _ _
  · exact lowerJoint_assoc _ _ _
  · exact upperJoint_lowerJoint_assoc _ _
  · exact upperJoint_upperJoint_assoc hT (upper_of_le hθ hz h) (upper_of_le hθ hz h')

/-- **The product `m₂` is associative**, strictly. -/
theorem m₂_assoc (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hT : T.CupLaws) {p q s a b r : ℤ}
    (hpq : p + q = a) (hqs : q + s = b) (ha : a + s = r) (hb : p + b = r) (x : T.HopTerm i j p)
    (y : T.HopTerm j k q) (w : T.HopTerm k l s) :
    T.m₂ ha (T.m₂ hpq x y) w = T.m₂ hb x (T.m₂ hqs y w) := by
  by_cases hij : i = j
  · subst hij
    rcases hop_self_cases hθ hz x with rfl | ⟨h, c, hx⟩
    · simp
    · subst h
      obtain rfl : q = a := by omega
      obtain rfl : b = r := by omega
      obtain rfl : x = c • T.one i := hop_ext fun t _ _ => hx t
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, one_m₂' hθ hz, one_m₂' hθ hz,
        map_smul, LinearMap.smul_apply]
  by_cases hjk : j = k
  · subst hjk
    rcases hop_self_cases hθ hz y with rfl | ⟨h, c, hy⟩
    · simp
    · subst h
      obtain rfl : p = a := by omega
      obtain rfl : s = b := by omega
      obtain rfl : y = c • T.one j := hop_ext fun t _ _ => hy t
      rw [map_smul, m₂_one' hθ hz, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        one_m₂' hθ hz, map_smul]
  by_cases hkl : k = l
  · subst hkl
    rcases hop_self_cases hθ hz w with rfl | ⟨h, c, hw⟩
    · simp
    · subst h
      obtain rfl : a = r := by omega
      obtain rfl : q = b := by omega
      obtain rfl : w = c • T.one k := hop_ext fun t _ _ => hw t
      rw [map_smul, map_smul, m₂_one' hθ hz, m₂_one' hθ hz, map_smul]
  by_cases hsj : Step i j
  swap
  · rw [hop_eq_zero hθ hz hij hsj x]; simp
  by_cases hsk : Step j k
  swap
  · rw [hop_eq_zero hθ hz hjk hsk y]; simp
  by_cases hsl : Step k l
  swap
  · rw [hop_eq_zero hθ hz hkl hsl w]; simp
  have hre : ∀ {a b : Fin N}, Step a b → (vac θ N b).re < (vac θ N a).re := re_lt_of_step hθ
  have hik : i ≠ k := by
    rintro rfl
    exact lt_irrefl _ ((hre hsj).trans (hre hsk))
  have hjl : j ≠ l := by
    rintro rfl
    exact lt_irrefl _ ((hre hsk).trans (hre hsl))
  have hst : ∀ {a b : Fin N}, a ≠ b → (vac θ N b).re < (vac θ N a).re → Step a b := by
    intro a b hab h
    by_contra h'
    have : Step b a := by unfold Step at *; omega
    exact lt_irrefl _ (h.trans (hre this))
  have hsik : Step i k := hst hik ((hre hsk).trans (hre hsj))
  have hsjl : Step j l := hst hjl ((hre hsl).trans (hre hsk))
  refine hop_ext fun t ht hl => ?_
  have ht' := ht
  rw [hz] at ht'
  by_cases hj : 2 * (j : ℕ) < N → j ∈ t
  swap
  · obtain ⟨hlow, hjt⟩ : 2 * (j : ℕ) < N ∧ j ∉ t := by tauto
    rw [ext_m₂_eq_zero hb hij _ _ hlow hjt]
    by_cases hk : 2 * (k : ℕ) < N → k ∈ t
    · obtain ⟨A, C, hC, rfl, hA', hC', hlC⟩ := exists_splitting hθ hsik hsl ht' hl hk
      rw [← hz] at hA' hC'
      rw [← T.joint_g, ext_m₂ hθ hz ha hik hkl _ _ hC hA' hC' hlC, ext_m₂_eq_zero hpq hij _ _ hlow, map_zero,
        LinearMap.zero_apply]
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hjt (List.mem_append_left _ h)
      · exact hjk (List.mem_singleton.mp h)
    · obtain ⟨hlow', hkt⟩ : 2 * (k : ℕ) < N ∧ k ∉ t := by tauto
      exact ext_m₂_eq_zero ha hik _ _ hlow' hkt
  by_cases hk : 2 * (k : ℕ) < N → k ∈ t
  swap
  · obtain ⟨hlow, hkt⟩ : 2 * (k : ℕ) < N ∧ k ∉ t := by tauto
    rw [ext_m₂_eq_zero ha hik _ _ hlow hkt]
    obtain ⟨A, B, hB, rfl, hA', hB', hlB⟩ := exists_splitting hθ hsj hsjl ht' hl hj
    rw [← hz] at hA' hB'
    rw [← T.joint_g, ext_m₂ hθ hz hb hij hjl _ _ hB hA' hB' hlB, ext_m₂_eq_zero hqs hjk _ _ hlow, map_zero]
    exact fun h => hkt (List.mem_append_right _ (List.mem_append_right _ h))
  obtain ⟨A', C, hC, rfl, hA', hC', hlC⟩ := exists_splitting hθ hsik hsl ht' hl hk
  have hj' : 2 * (j : ℕ) < N → j ∈ A' ++ [k] := by
    intro h
    rcases List.mem_append.mp (hj h) with h | h
    · exact List.mem_append_left _ h
    · exfalso
      rcases List.mem_append.mp h with h | h
      · unfold mid at h
        split_ifs at h
        · exact hjk (List.mem_singleton.mp h)
        · simp at h
      · have h1 := ((isFan_iff' hθ).mp hC').1 j h
        exact lt_irrefl _ ((hre h1).trans (hre hsk))
  obtain ⟨A, B', hB', e, hA, hB'f, hlB'⟩ := exists_splitting hθ hsj hsk hA' (last_append i k A') hj'
  obtain ⟨B, rfl⟩ : ∃ B, B' = B ++ [k] := ⟨_, eq_dropLast_append hB' hlB'⟩
  have e₁ : A' = A ++ (mid j ++ B) := by
    apply List.append_cancel_right (bs := [k])
    rw [e]; simp only [List.append_assoc]
  subst e₁
  have hBC := isFan_glueFan hθ hB'f (last_append j k B) hC'
  rw [T.glueFan_joint k B hC, ← hz, hlC] at hBC
  rw [← hz] at hA hA' hB'f hC'
  have hBC' : B ++ (T.joint k).g C ≠ [] := by
    rw [T.joint_g]; intro h
    exact hC (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2
  have e₂ : A ++ (T.joint j).g (B ++ [k]) = A ++ (mid j ++ B) ++ [k] := by
    rw [T.joint_g]; simp only [List.append_assoc]
  have e₃ : A ++ (mid j ++ B) ++ (T.joint k).g C = A ++ (T.joint j).g (B ++ (T.joint k).g C) := by
    rw [T.joint_g j]; simp only [List.append_assoc]
  rw [← T.joint_g k] at ht ⊢
  have h1 := ext_m₂ hθ hz ha hik hkl (T.m₂ hpq x y) w hC hA' hC' hlC
  have h2 := ext_m₂ hθ hz hpq hij hjk x y hB' hA hB'f hlB'
  have h3 := ext_m₂ hθ hz hb hij hjl x (T.m₂ hqs y w) hBC' hA hBC.1 hBC.2
  have h4 := ext_m₂ hθ hz hqs hjk hkl y w hC hB'f hC' hlC
  rw [h1, ← pathCast_ext (T.m₂ hb x (T.m₂ hqs y w)) e₃.symm, h3, h4, ← pathCast_ext (T.m₂ hpq x y) e₂, h2]
  have h5 := Joint.cat_assoc (T.joint j) (T.joint k) (joint_assoc hθ hz hT j k)
    (joint_laws hθ hz hT j).ne_nil B C hC hB'f hC' A i _ e₂ e₃ (e₃ ▸ ht) hA (ext x (A ++ [j]))
    (ext y (B ++ [k])) (ext w C)
  rw [← h5, pathCast_trans]
  rfl

end Thimbles.Model.Theory
