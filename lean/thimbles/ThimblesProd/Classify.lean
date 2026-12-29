-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Defs

/-!
# The taut half-plane webs with two or more boundary vertices, for the vacua on the circle

* `BWeb.exists_external`: following a face to infinity.
* `BWeb.Taut.le_two`: a taut web has at most two boundary vertices.
* `glueFan`, `isFan_glueFan`: the fan at infinity of the product.
* `BWeb.taut_two`: the taut webs with two boundary vertices.
-/

open scoped ComplexConjugate

namespace Thimbles.Model

variable {N : ℕ} {θ : ℝ}

/-! ### The order of the vacua by `Re z` -/

lemma re_lt_of_step (hθ : SmallAngle θ N) {i m : Fin N} (h : Step i m) :
    (vac θ N m).re < (vac θ N i).re := by
  have := (re_pos_iff hθ).mpr h
  rw [Complex.sub_re] at this
  linarith

lemma re_injective (hθ : SmallAngle θ N) {i m : Fin N} (h : (vac θ N i).re = (vac θ N m).re) :
    i = m := by
  by_contra hne
  apply re_ne_zero hθ hne
  rw [Complex.sub_re, h, sub_self]

/-- Along a fan `Re z` decreases. -/
lemma fan_re (hθ : SmallAngle θ N) {i : Fin N} {t : List (Fin N)} (h : IsFan (vac θ N) i t)
    (k l : ℕ) (hkl : k < l) (hl : l < (i :: t).length) :
    (vac θ N (i :: t)[l]).re < (vac θ N (i :: t)[k]).re := by
  obtain ⟨h1, h2⟩ := (isFan_iff' hθ).mp h
  have h3 : (i :: t).Pairwise Step := List.pairwise_cons.mpr ⟨h1, h2.imp Or.inl⟩
  exact re_lt_of_step hθ (List.pairwise_iff_getElem.mp h3 k l (by omega) hl hkl)

lemma fan_re_le (hθ : SmallAngle θ N) {i : Fin N} {t : List (Fin N)} (h : IsFan (vac θ N) i t)
    (k l : ℕ) (hkl : k ≤ l) (hl : l < (i :: t).length) :
    (vac θ N (i :: t)[l]).re ≤ (vac θ N (i :: t)[k]).re := by
  rcases hkl.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (fan_re hθ h k l h1 hl).le

/-- The function that increases along a face with the vacuum `l`. -/
noncomputable def hgt (θ : ℝ) (l : Fin N) (p : ℂ) : ℝ := (conj (vac θ N l) * p).re

lemma hgt_boundary (l : Fin N) (y : ℝ) : hgt θ l (y * Complex.I) = y * (vac θ N l).im := by
  simp [hgt]; ring

namespace BWeb
variable {b : ℕ} {j : Fin b → Fin N} {t : Fin b → List (Fin N)} (W : BWeb (vac θ N) j t)

section
include W

/-- `Re z` decreases from one boundary vertex to the next. -/
lemma re_chain (hθ : SmallAngle θ N) (a a' : Fin b) (h : a < a') :
    (vac θ N (j a')).re ≤ (vac θ N (last (j a) (t a))).re := by
  have key : ∀ (n : ℕ) (a a' : Fin b), a'.1 = a.1 + 1 + n →
      (vac θ N (j a')).re ≤ (vac θ N (last (j a) (t a))).re := by
    intro n
    induction n with
    | zero => intro a a' h; rw [W.chain a a' (by omega)]
    | succ n ih =>
      intro a a' h
      have h1 := ih a ⟨a.1 + 1 + n, by omega⟩ rfl
      refine le_trans ?_ h1
      rw [← W.chain ⟨a.1 + 1 + n, by omega⟩ a' (by simp only; omega), last_eq_getElem]
      exact fan_re_le hθ (W.isFan _) 0 _ (Nat.zero_le _) _
  exact key (a'.1 - a.1 - 1) a a' (by have : a.1 < a'.1 := h; omega)

/-- The vacuum on the left of a boundary dart determines the dart. -/
lemma left_injective (hθ : SmallAngle θ N) (d d' : Σ a : Fin b, Fin (t a).length)
    (h : (sides (j d.1) (t d.1) d.2).1 = (sides (j d'.1) (t d'.1) d'.2).1) : d = d' := by
  have key : ∀ d d' : Σ a : Fin b, Fin (t a).length, d.1 < d'.1 →
      (sides (j d.1) (t d.1) d.2).1 ≠ (sides (j d'.1) (t d'.1) d'.2).1 := by
    rintro ⟨a, n⟩ ⟨a', n'⟩ h1 h2
    have h3 := W.re_chain hθ a a' h1
    have h4 := fan_re hθ (W.isFan a) n.1 (t a).length n.2 (by simp)
    have h5 := fan_re_le hθ (W.isFan a') 0 n'.1 (Nat.zero_le _) (by simp)
    rw [← last_eq_getElem] at h4
    have h6 : (j a :: t a)[n.1]'(by simp) = (j a' :: t a')[n'.1]'(by simp) := h2
    rw [h6] at h4
    exact absurd (h4.trans_le (h5.trans h3)) (lt_irrefl _)
  rcases lt_trichotomy d.1 d'.1 with h1 | h1 | h1
  · exact absurd h (key d d' h1)
  · obtain ⟨a, n⟩ := d
    obtain ⟨a', n'⟩ := d'
    obtain rfl : a = a' := h1
    have h6 : (j a :: t a)[n.1]'(by simp) = (j a :: t a)[n'.1]'(by simp) := h
    rcases lt_trichotomy n.1 n'.1 with h2 | h2 | h2
    · have h3 := fan_re hθ (W.isFan a) n.1 n'.1 h2 (by simp)
      rw [h6] at h3; exact absurd h3 (lt_irrefl _)
    · rw [Fin.ext h2]
    · have h3 := fan_re hθ (W.isFan a) n'.1 n.1 h2 (by simp)
      rw [h6] at h3; exact absurd h3 (lt_irrefl _)
  · exact absurd h.symm (key d' d h1)

/-- If a vacuum is on the right of a boundary dart `d'` and on the left of a boundary dart `d`, then the
two darts are neighbours: at the same vertex, or `d` is the first dart at a later vertex, and `d'` the last
dart at its vertex. -/
lemma right_left (hθ : SmallAngle θ N) (d d' : Σ a : Fin b, Fin (t a).length)
    (h : (sides (j d'.1) (t d'.1) d'.2).2 = (sides (j d.1) (t d.1) d.2).1) :
    (d'.1 = d.1 ∧ d.2.1 = d'.2.1 + 1) ∨
      (d'.1 < d.1 ∧ d.2.1 = 0 ∧ d'.2.1 + 1 = (t d'.1).length ∧ j d.1 = last (j d'.1) (t d'.1)) := by
  obtain ⟨a, n⟩ := d
  obtain ⟨a', n'⟩ := d'
  have h6 : (j a' :: t a')[n'.1 + 1]'(by simp) = (j a :: t a)[n.1]'(by simp) := h
  rcases lt_trichotomy a a' with h1 | h1 | h1
  · exfalso
    have h3 := W.re_chain hθ a a' h1
    have h4 := fan_re hθ (W.isFan a) n.1 (t a).length n.2 (by simp)
    rw [← last_eq_getElem] at h4
    have h5 := fan_re_le hθ (W.isFan a') 0 (n'.1 + 1) (Nat.zero_le _) (by simp)
    rw [h6] at h5
    exact absurd (h4.trans_le (h5.trans h3)) (lt_irrefl _)
  · left
    subst h1
    refine ⟨rfl, ?_⟩
    simp only
    rcases lt_trichotomy n.1 (n'.1 + 1) with h2 | h2 | h2
    · have h3 := fan_re hθ (W.isFan a) n.1 (n'.1 + 1) h2 (by simp)
      rw [h6] at h3; exact absurd h3 (lt_irrefl _)
    · exact h2
    · have h3 := fan_re hθ (W.isFan a) (n'.1 + 1) n.1 h2 (by simp)
      rw [h6] at h3; exact absurd h3 (lt_irrefl _)
  · right
    have h3 := W.re_chain hθ a' a h1
    have h4 := fan_re_le hθ (W.isFan a') (n'.1 + 1) (t a').length n'.2 (by simp)
    rw [← last_eq_getElem, h6] at h4
    have h5 := fan_re_le hθ (W.isFan a) 0 n.1 (Nat.zero_le _) (by simp)
    have h7 : (j a :: t a)[0]'(by simp) = j a := rfl
    rw [h7] at h5
    refine ⟨h1, ?_, ?_, re_injective hθ (le_antisymm h3 (h4.trans h5))⟩
    · by_contra h8
      have h9 := fan_re hθ (W.isFan a) 0 n.1 (Nat.pos_of_ne_zero h8) (by simp)
      rw [h7] at h9
      linarith
    · by_contra h8
      have h9 := fan_re hθ (W.isFan a') (n'.1 + 1) (t a').length (by have := n'.2; simp only at h8; omega)
        (by simp)
      rw [← last_eq_getElem, h6] at h9
      linarith

end

lemma lab_ne (d : BDart W.V t) : (W.lab d).1 ≠ (W.lab d).2 := by
  rcases d with ⟨a, n⟩ | ⟨v, s⟩
  · intro h
    have h1 := fan_ne_aux (W.isFan a) n.1 n.2
    exact h1 h
  · have h := cyclic_iff.mp (W.cyclic v)
    change W.fan v s ≠ W.fan v (s + 1)
    fin_cases s <;> simp <;> omega
  where
  fan_ne_aux {i : Fin N} {t : List (Fin N)} (h : IsFan (vac θ N) i t) (n : ℕ) (hn : n < t.length) :
      (i :: t)[n]'(by simp; omega) ≠ t[n] := by
    induction n generalizing i t with
    | zero => cases t with
      | nil => simp at hn
      | cons j t => simpa using h.ne
    | succ n ih => cases t with
      | nil => simp at hn
      | cons j t => simpa using ih h.tail (by simpa using hn)

lemma dir_ne_zero (d : BDart W.V t) : W.dir d ≠ 0 := fun h =>
  W.lab_ne d (vac_injective (sub_eq_zero.mp h))

/-- **Following a face to infinity.**  Let the vacuum `l` be on the left of a dart `d`.  If the function
`Re (conj z_l · p)` is, at every boundary dart with `l` on its right, at most as large as at `d`, then `l`
is on the left of an external dart. -/
lemma exists_external (l : Fin N) (d : BDart W.V t) (hd : (W.lab d).1 = l)
    (h : ∀ m : Σ a : Fin b, Fin (t a).length, (W.lab (.inl m)).2 = l →
      hgt θ l (W.base (.inl m)) ≤ hgt θ l (W.base d)) :
    ∃ d' : W.Ext, (W.lab d'.1).1 = l := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (Finset.univ.filter fun v : W.V =>
    hgt θ l (W.base d) < hgt θ l (W.pos v)).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases hd' : d ∈ Set.range (Sum.elim W.e₁ W.e₂)
    · obtain ⟨x, d', hx⟩ := W.exists_joins d hd'
      obtain ⟨r, hr, h2⟩ := hx.pos
      have h1 := hx.label
      have h3 : hgt θ l (W.base d) < hgt θ l (W.base d') := by
        have h4 := extreme (θ := θ) (W.lab_ne d)
        rw [h2, hgt, hgt, mul_add, Complex.add_re, lt_add_iff_pos_right]
        have h5 : conj (vac θ N l) * (r * W.dir d) =
            (r : ℂ) * (conj (vac θ N (W.lab d).1) * (vac θ N (W.lab d).1 - vac θ N (W.lab d).2)) := by
          rw [← hd]
          change _ * (_ * (vac θ N (W.lab d).1 - vac θ N (W.lab d).2)) = _
          ring
        rw [h5, Complex.re_ofReal_mul]
        exact mul_pos hr h4
      have h6 : (W.lab d').2 = l := by rw [h1]; exact hd
      rcases d' with m | ⟨v, s⟩
      · exact absurd h3 (not_lt.mpr (h m h6))
      · refine ih _ ?_ (.inr (v, s + 1)) h6 (fun m hm => (h m hm).trans h3.le) rfl
        rw [← hn]
        refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact h3.trans hw
        · have h7 : v ∈ Finset.univ.filter fun v : W.V =>
              hgt θ l (W.base d) < hgt θ l (W.pos v) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h3
          have h8 := hsub h7
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h8
          exact lt_irrefl _ h8
    · exact ⟨⟨d, hd'⟩, hd⟩

/-- A vacuum on the left of a boundary dart is on the left of an external dart, unless it is an upper
vacuum between two boundary vertices. -/
lemma exists_external_left (hθ : SmallAngle θ N) (d : Σ a : Fin b, Fin (t a).length)
    (h : ¬ (d.2.1 = 0 ∧ 0 < d.1.1 ∧ 0 < (vac θ N (j d.1)).im)) :
    ∃ d' : W.Ext, (W.lab d'.1).1 = (sides (j d.1) (t d.1) d.2).1 := by
  refine W.exists_external _ (.inl d) rfl fun m hm => ?_
  obtain ⟨a, n⟩ := d
  obtain ⟨a', n'⟩ := m
  change hgt θ _ (W.y a' * Complex.I) ≤ hgt θ _ (W.y a * Complex.I)
  rcases W.right_left hθ ⟨a, n⟩ ⟨a', n'⟩ hm with ⟨h1, -⟩ | ⟨h1, h2, -, -⟩
  · rw [show a' = a from h1]
  · have h1 : a' < a := h1
    have h2 : n.1 = 0 := h2
    have h3 : (vac θ N (j a)).im ≤ 0 := by
      by_contra h4
      exact h ⟨h2, by have : a'.1 < a.1 := h1; simp only; omega, not_le.mp h4⟩
    have h4 : (sides (j a) (t a) n).1 = j a := by
      change (j a :: t a)[n.1]'_ = j a
      simp only [h2]; rfl
    change hgt θ (sides (j a) (t a) n).1 _ ≤ hgt θ (sides (j a) (t a) n).1 _
    rw [h4, hgt_boundary, hgt_boundary]
    exact mul_le_mul_of_nonpos_right (W.y_anti h1).le h3

/-- The number of external edges. -/
lemma sum_length_le (hθ : SmallAngle θ N) : ∑ a, (t a).length ≤ Nat.card W.Ext + (b - 1) := by
  classical
  have h1 : ∀ d : Σ a : Fin b, Fin (t a).length, ¬ (d.2.1 = 0 ∧ 0 < d.1.1) →
      ∃ d' : W.Ext, (W.lab d'.1).1 = (sides (j d.1) (t d.1) d.2).1 := fun d h =>
    W.exists_external_left hθ d fun h' => h ⟨h'.1, h'.2.1⟩
  choose F hF using h1
  let G : (Σ a : Fin b, Fin (t a).length) → W.Ext ⊕ Fin (b - 1) := fun d =>
    if h : d.2.1 = 0 ∧ 0 < d.1.1 then .inr ⟨d.1.1 - 1, by have := d.1.2; omega⟩ else .inl (F d h)
  have hG : Function.Injective G := by
    intro d d' h
    simp only [G] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨a, n⟩ := d
      obtain ⟨a', n'⟩ := d'
      have h3 : a.1 - 1 = a'.1 - 1 := congrArg Fin.val (Sum.inr.inj h)
      simp only at h1 h2
      obtain rfl : a = a' := Fin.ext (by omega)
      obtain rfl : n = n' := Fin.ext (by omega)
      rfl
    · have h3 := Sum.inl.inj h
      exact W.left_injective hθ d d' (by rw [← hF d h1, ← hF d' h2, h3])
  have h2 := Fintype.card_le_of_injective G hG
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at h2
  simpa [Nat.card_eq_fintype_card] using h2

/-- If all inner vacua of the boundary are lower vacua, there are at least as many external edges as edges
at the boundary vertices. -/
lemma sum_length_le' (hθ : SmallAngle θ N) (h : ∀ a : Fin b, 0 < a.1 → (vac θ N (j a)).im ≤ 0) :
    ∑ a, (t a).length ≤ Nat.card W.Ext := by
  classical
  have h1 : ∀ d : Σ a : Fin b, Fin (t a).length,
      ∃ d' : W.Ext, (W.lab d'.1).1 = (sides (j d.1) (t d.1) d.2).1 := fun d =>
    W.exists_external_left hθ d fun h' => absurd h'.2.2 (not_lt.mpr (h d.1 h'.2.1))
  choose F hF using h1
  have hG : Function.Injective F := fun d d' h =>
    W.left_injective hθ d d' (by rw [← hF d, ← hF d', h])
  have h2 := Fintype.card_le_of_injective F hG
  rw [Fintype.card_sigma] at h2
  simpa [Nat.card_eq_fintype_card] using h2

/-- An internal edge does not join two boundary vertices. -/
lemma Joins.not_boundary {W : BWeb (vac θ N) j t} {x : W.E}
    {d d' : Σ a : Fin b, Fin (t a).length} : ¬ W.Joins x (.inl d) (.inl d') := by
  intro h
  obtain ⟨r, hr, h1⟩ := h.pos
  obtain ⟨a, n⟩ := d
  obtain ⟨a', n'⟩ := d'
  have h2 := congrArg Complex.re h1
  have h3 : 0 < (W.dir (.inl ⟨a, n⟩)).re := (W.isFan a).edge_pos n.1 n.2
  rw [Complex.add_re, Complex.re_ofReal_mul] at h2
  simp only [bBase, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add] at h2
  have := mul_pos hr h3
  linarith

/-- The two ends of an internal edge are at different points. -/
lemma Joins.base_ne {W : BWeb (vac θ N) j t} {x : W.E} {d d' : BDart W.V t} (h : W.Joins x d d') :
    W.base d ≠ W.base d' := by
  intro h1
  obtain ⟨r, hr, h2⟩ := h.pos
  rw [h1, left_eq_add, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact hr.ne' (by exact_mod_cast h2)
  · exact W.dir_ne_zero d h2

/-- **A taut half-plane web has at most two boundary vertices.**  (All interior vertices have three edges;
the weights are the vacua on the circle.)  So the operations `m_n` with `n ≥ 3` arguments get no
contributions. -/
theorem Taut.le_two (hθ : SmallAngle θ N) {W : BWeb (vac θ N) j t} (h : W.Taut) : b ≤ 2 := by
  by_contra hb
  unfold Taut at h
  have h1 := W.card_ext
  have h2 := W.sum_length_le hθ
  have h3 : Fintype.card W.V = 0 := by omega
  have h4 : 0 < Fintype.card W.E := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp h4
  have h5 : IsEmpty W.V := Fintype.card_eq_zero_iff.mp h3
  have h6 : W.Joins x (W.e₁ x) (W.e₂ x) := Or.inl ⟨rfl, rfl⟩
  rcases h7 : W.e₁ x with d | ⟨v, s⟩
  · rcases h8 : W.e₂ x with d' | ⟨v, s⟩
    · rw [h7, h8] at h6
      exact h6.not_boundary
    · exact h5.elim v
  · exact h5.elim v

end BWeb

end Thimbles.Model
