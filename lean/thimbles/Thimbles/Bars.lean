-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Thimbles.Words

/-!
# Sets of bars and block sizes

Words have `n = k + 1` letters, at the positions `Fin (k + 1)`.  A bar `i : Fin k` separates the
positions `i.castSucc` and `i.succ`; in the numbering of the paper it is the bar `i + 1`.
`blocks S` is the list of the sizes of the blocks cut out by a set `S` of bars.
-/

universe u

namespace Thimbles

/-- Block sizes, when `a` positions of the first block have already been passed. -/
def blocksFrom : ℕ → (k : ℕ) → (Fin k → Bool) → List ℕ
  | a, 0, _ => [a]
  | a, k + 1, s =>
      if s 0 = true then a :: blocksFrom 1 k (Fin.tail s) else blocksFrom (a + 1) k (Fin.tail s)

/-- The sizes of the blocks into which a set `S ⊆ {1, …, k}` of bars cuts `k + 1` positions. -/
def blocks {k : ℕ} (S : Finset (Fin k)) : List ℕ := blocksFrom 1 k fun i => decide (i ∈ S)

example : blocks (k := 4) ∅ = [5] := by decide
example : blocks (k := 4) {1, 2} = [2, 1, 2] := by decide
example : blocks (k := 4) {0, 1, 2, 3} = [1, 1, 1, 1, 1] := by decide

lemma blocksFrom_sum (a k : ℕ) (s : Fin k → Bool) : (blocksFrom a k s).sum = a + k := by
  induction k generalizing a with
  | zero => simp [blocksFrom]
  | succ k ih =>
    rw [blocksFrom]
    split_ifs
    · rw [List.sum_cons, ih]; omega
    · rw [ih]; omega

lemma blocksFrom_pos (a k : ℕ) (ha : 0 < a) (s : Fin k → Bool) : ∀ x ∈ blocksFrom a k s, 0 < x := by
  induction k generalizing a with
  | zero => simpa [blocksFrom] using ha
  | succ k ih =>
    rw [blocksFrom]
    split_ifs
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih 1 one_pos _ x hx
    · exact ih _ (by omega) _

lemma blocks_sum {k : ℕ} (S : Finset (Fin k)) : (blocks S).sum = k + 1 := by
  rw [blocks, blocksFrom_sum, add_comm]

lemma blocks_pos {k : ℕ} (S : Finset (Fin k)) : ∀ x ∈ blocks S, 0 < x :=
  blocksFrom_pos 1 k one_pos _

lemma blocksFrom_head (a k : ℕ) (s : Fin k → Bool) :
    ∃ b t, blocksFrom a k s = b :: t ∧ a ≤ b := by
  induction k generalizing a with
  | zero => exact ⟨a, [], rfl, le_rfl⟩
  | succ k ih =>
    rw [blocksFrom]
    split_ifs
    · exact ⟨a, _, rfl, le_rfl⟩
    · obtain ⟨b, t, h1, h2⟩ := ih (a + 1) (Fin.tail s)
      exact ⟨b, t, h1, by omega⟩

/-- Every composition of `a + k` whose first entry is at least `a ≥ 1` comes from exactly one
choice of bars. -/
lemma blocksFrom_bij (a k : ℕ) (b : ℕ) (t : List ℕ) (hb : a ≤ b)
    (ht : ∀ x ∈ t, 0 < x) (hs : b + t.sum = a + k) :
    ∃! s : Fin k → Bool, blocksFrom a k s = b :: t := by
  induction k generalizing a b t with
  | zero =>
    have h1 : b = a := by omega
    have h2 : t = [] := by
      rcases t with _ | ⟨x, t⟩
      · rfl
      · have := ht x (by simp)
        simp at hs
        omega
    subst h1 h2
    exact ⟨Fin.elim0, rfl, fun s _ => funext fun i => i.elim0⟩
  | succ k ih =>
    by_cases hab : b = a
    · subst hab
      rcases t with _ | ⟨x, t⟩
      · simp at hs
      · obtain ⟨s, hs1, hs2⟩ := ih 1 x t (ht x (by simp))
          (fun y hy => ht y (by simp [hy])) (by simp at hs; omega)
        refine ⟨Fin.cons true s, ?_, fun s' hs' => ?_⟩
        · simp only [blocksFrom, Fin.cons_zero, ite_true, Fin.tail_cons, hs1]
        · simp only [blocksFrom] at hs'
          split_ifs at hs' with h
          · rw [← hs2 (Fin.tail s') (List.cons.inj hs').2, ← h, Fin.cons_self_tail]
          · obtain ⟨b', t', h1, h2⟩ := blocksFrom_head (b + 1) k (Fin.tail s')
            rw [h1] at hs'
            have := (List.cons.inj hs').1
            omega
    · obtain ⟨s, hs1, hs2⟩ := ih (a + 1) b t (by omega) ht (by omega)
      refine ⟨Fin.cons false s, ?_, fun s' hs' => ?_⟩
      · simp only [blocksFrom, Fin.cons_zero, Bool.false_eq_true, ite_false, Fin.tail_cons, hs1]
      · simp only [blocksFrom] at hs'
        split_ifs at hs' with h
        · exact absurd (List.cons.inj hs').1.symm hab
        · rw [← hs2 (Fin.tail s') hs', ← (Bool.not_eq_true _).mp h, Fin.cons_self_tail]

/-- **Compositions and sets of bars.**  For every non-empty list `c` of positive integers with
sum `k + 1` there is exactly one set `T` of bars with `blocks T = c`. -/
theorem exists_unique_bars {k : ℕ} (c : List ℕ) (hc : ∀ x ∈ c, 0 < x) (hs : c.sum = k + 1) :
    ∃! T : Finset (Fin k), blocks T = c := by
  rcases c with _ | ⟨b, t⟩
  · simp at hs
  obtain ⟨s, h1, h2⟩ := blocksFrom_bij 1 k b t (hc b (by simp)) (fun x hx => hc x (by simp [hx]))
    (by simp at hs; omega)
  refine ⟨Finset.univ.filter fun i => s i = true, ?_, fun T hT => ?_⟩
  · simpa [blocks] using h1
  · have := h2 _ hT
    ext i
    simp [← this]

private lemma mem_blocksFrom (a k : ℕ) (ha : 0 < a) (s : Fin k → Bool) (i : Fin k) :
    s i = true ↔ ∃ j, ((blocksFrom a k s).take j).sum = a + i := by
  induction k generalizing a with
  | zero => exact i.elim0
  | succ k ih =>
    by_cases h : s 0 = true
    · have h1 : blocksFrom a (k + 1) s = a :: blocksFrom 1 k (Fin.tail s) := by
        simp [blocksFrom, h]
      rw [h1]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨fun _ => ⟨1, by simp⟩, fun _ => h⟩
      · refine (ih 1 one_pos (Fin.tail s) i).trans ⟨?_, ?_⟩
        · rintro ⟨j, hj⟩
          exact ⟨j + 1, by rw [List.take_succ_cons, List.sum_cons, hj, Fin.val_succ]; omega⟩
        · rintro ⟨j, hj⟩
          rcases j with _ | j
          · simp at hj
          · rw [List.take_succ_cons, List.sum_cons, Fin.val_succ] at hj
            exact ⟨j, by omega⟩
    · have h1 : blocksFrom a (k + 1) s = blocksFrom (a + 1) k (Fin.tail s) := by
        simp [blocksFrom, h]
      rw [h1]
      refine Fin.cases ?_ (fun i => ?_) i
      · refine ⟨fun h2 => absurd h2 h, ?_⟩
        rintro ⟨j, hj⟩
        obtain ⟨b, t, h2, h3⟩ := blocksFrom_head (a + 1) k (Fin.tail s)
        rw [h2] at hj
        rcases j with _ | j
        · simp at hj; omega
        · simp at hj; omega
      · refine (ih (a + 1) (by omega) (Fin.tail s) i).trans ?_
        rw [Fin.val_succ, show a + 1 + (i : ℕ) = a + (i + 1) by omega]

/-- The bars of `S` are at the partial sums of `blocks S`. -/
theorem mem_iff_partial_sum {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    i ∈ S ↔ ∃ j, ((blocks S).take j).sum = i + 1 := by
  have := mem_blocksFrom 1 k one_pos (fun i => decide (i ∈ S)) i
  rw [decide_eq_true_iff, add_comm] at this
  exact this

/-! ### Cutting -/

private lemma cut_head (a b k : ℕ) (s : Fin k → Bool) :
    Nonempty (Cut (blocksFrom (a + b) k s) (a :: blocksFrom b k s)) := by
  induction k generalizing b with
  | zero => exact ⟨Cut.here a b []⟩
  | succ k ih =>
    simp only [blocksFrom]
    split_ifs
    · exact ⟨Cut.here a b _⟩
    · exact ih (b + 1) _

private lemma cut_blocksFrom (a k : ℕ) (s s' : Fin k → Bool) (t : Fin k) (h0 : s t = false)
    (h1 : s' t = true) (h : ∀ i, i ≠ t → s i = s' i) :
    Nonempty (Cut (blocksFrom a k s) (blocksFrom a k s')) := by
  induction k generalizing a with
  | zero => exact t.elim0
  | succ k ih =>
    simp only [blocksFrom]
    refine Fin.cases (motive := fun t => s t = false → s' t = true → (∀ i, i ≠ t → s i = s' i) → _)
      ?_ ?_ t h0 h1 h
    · intro h0 h1 h
      rw [ite_eq_right (by simp [h0]), ite_eq_left h1]
      have : Fin.tail s = Fin.tail s' := funext fun i => h _ (Fin.succ_ne_zero i)
      rw [this]
      exact cut_head a 1 k _
    · intro t h0 h1 h
      have h2 := fun a => ih a (Fin.tail s) (Fin.tail s') t h0 h1
        (fun i hi => h _ (by simpa using hi))
      rw [h 0 (Fin.succ_ne_zero t).symm]
      split_ifs
      · obtain ⟨c⟩ := h2 1
        exact ⟨Cut.there a c⟩
      · exact h2 (a + 1)

/-- Adding the bar `t` cuts exactly one block.  The cut is unique by `Cut.unique`. -/
theorem cut_blocks {k : ℕ} (S : Finset (Fin k)) (t : Fin k) (ht : t ∈ S) :
    Nonempty (Cut (blocks (S.erase t)) (blocks S)) :=
  cut_blocksFrom 1 k _ _ t (by simp) (by simpa using ht) (by simp +contextual)

/-! ### Words -/

/-- `D(w)`: the bars at which the word `w` does not increase. (In the numbering of the paper
`D(w) = {i : w_i ≥ w_(i+1)}`.) -/
def nonAscents {k N : ℕ} (w : Fin (k + 1) → Fin N) : Finset (Fin k) :=
  Finset.univ.filter fun i => w i.succ ≤ w i.castSucc

/-- The letters of a word as a sequence of natural numbers, continued by `0`. -/
def ext0 {n N : ℕ} (w : Fin n → Fin N) (i : ℕ) : ℕ := if h : i < n then w ⟨i, h⟩ else 0

lemma ext0_apply {n N : ℕ} (w : Fin n → Fin N) {i : ℕ} (hi : i < n) : ext0 w i = w ⟨i, hi⟩ := by
  simp [ext0, hi]

private lemma incrOn_blocksFrom (a k : ℕ) (ha : 0 < a) (s : Fin k → Bool) (x : ℕ → ℕ) :
    IncrOn (blocksFrom a k s) x ↔ (∀ i, i + 1 < a → x i < x (i + 1)) ∧
      ∀ i : Fin k, s i = false → x (a - 1 + i) < x (a + i) := by
  induction k generalizing a x with
  | zero => simp [blocksFrom, IncrOn]
  | succ k ih =>
    simp only [blocksFrom]
    rw [Fin.forall_fin_succ]
    split_ifs with h
    · simp only [IncrOn]
      rw [ih 1 one_pos]
      simp only [h, Fin.tail]
      refine and_congr_right fun _ => ?_
      simp only [Bool.true_eq_false, false_imp_iff, true_and]
      constructor
      · rintro ⟨-, h2⟩ i hi
        have := h2 i hi
        simp only [Fin.val_succ]
        convert this using 2 <;> omega
      · refine fun h2 => ⟨fun i hi => by omega, fun i hi => ?_⟩
        have := h2 i hi
        simp only [Fin.val_succ] at this
        convert this using 2 <;> omega
    · rw [ih (a + 1) (by omega)]
      simp only [(Bool.not_eq_true _).mp h, Fin.tail, forall_const]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => h1 i (by omega), ?_, fun i hi => ?_⟩
        · have := h1 (a - 1) (by omega)
          simp only [Fin.val_zero, add_zero]
          convert this using 2; omega
        · have := h2 i hi
          simp only [Fin.val_succ]
          convert this using 2 <;> omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · by_cases hia : i + 1 < a
          · exact h1 i hia
          · simp only [Fin.val_zero, add_zero] at h2
            convert h2 using 2 <;> omega
        · have := h3 i hi
          simp only [Fin.val_succ] at this
          convert this using 2 <;> omega

/-- A word increases strictly inside the blocks of `S` if and only if `D(w) ⊆ S`. -/
lemma incrOn_blocks {k N : ℕ} (S : Finset (Fin k)) (w : Fin (k + 1) → Fin N) :
    IncrOn (blocks S) (ext0 w) ↔ nonAscents w ⊆ S := by
  rw [blocks, incrOn_blocksFrom 1 k one_pos]
  have h : ∀ i : Fin k, ext0 w (1 - 1 + i) = w i.castSucc ∧ ext0 w (1 + i) = w i.succ := by
    intro i
    constructor
    · rw [ext0_apply w (by omega)]; congr; simp
    · rw [ext0_apply w (by omega)]; congr 2; ext; simp [add_comm]
  simp only [h, decide_eq_false_iff_not]
  constructor
  · rintro ⟨-, h2⟩ i hi
    by_contra hc
    have := h2 i hc
    simp only [nonAscents, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact absurd (Fin.lt_def.mpr this) (not_lt.mpr hi)
  · refine fun h2 => ⟨fun i hi => by omega, fun i hi => ?_⟩
    by_contra hc
    refine hi (h2 ?_)
    simp only [nonAscents, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_lt.mp (fun h => hc (Fin.lt_def.mp h))

/-- The words `w` with `D(w) ⊆ S` index the standard basis of `Lam (blocks S)`. -/
noncomputable def wordEquiv {k : ℕ} (N : ℕ) (S : Finset (Fin k)) :
    WL N (blocks S) ≃ {w : Fin (k + 1) → Fin N // nonAscents w ⊆ S} :=
  Equiv.ofBijective
    (fun w =>
      let v : Fin (k + 1) → Fin N := fun i =>
        ⟨letters (blocks S) w i, letters_lt _ w i (by rw [blocks_sum]; exact i.2)⟩
      ⟨v, by
        rw [← incrOn_blocks]
        have h1 := letters_incr _ w
        have h2 : ext0 v = letters (blocks S) w := by
          ext i
          by_cases hi : i < k + 1
          · rw [ext0_apply v hi]
          · rw [ext0, dite_eq_right hi, letters_beyond _ w i (by rw [blocks_sum]; omega)]
        rwa [h2]⟩)
    (by
      constructor
      · intro w w' h
        refine letters_injective _ w w' fun i hi => ?_
        rw [blocks_sum] at hi
        have := congrFun (congrArg Subtype.val h) ⟨i, hi⟩
        exact congrArg Fin.val this
      · rintro ⟨w, hw⟩
        obtain ⟨v, hv⟩ := letters_surjective (N := N) (blocks S) (ext0 w)
          (fun i hi => by
            rw [blocks_sum] at hi
            rw [ext0_apply w hi]
            exact (w _).2)
          ((incrOn_blocks S w).mpr hw)
        refine ⟨v, Subtype.ext (funext fun i => Fin.ext ?_)⟩
        have := hv i (by rw [blocks_sum]; exact i.2)
        rw [ext0_apply w i.2] at this
        exact this)

lemma letters_wordEquiv_symm {k N : ℕ} (S : Finset (Fin k))
    (w : {w : Fin (k + 1) → Fin N // nonAscents w ⊆ S}) (i : ℕ) :
    letters (blocks S) ((wordEquiv N S).symm w) i = ext0 w.1 i := by
  obtain ⟨v, rfl⟩ := (wordEquiv N S).surjective w
  rw [Equiv.symm_apply_apply]
  by_cases hi : i < k + 1
  · rw [ext0_apply _ hi]; rfl
  · rw [ext0, dite_eq_right hi, letters_beyond _ v i (by rw [blocks_sum]; omega)]

end Thimbles
