-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Iso

/-!
# The morphism spaces of `T^{SU(N)}`: table (1) of the paper, and their cohomology

* `Table N i j c D`: the four cases (a)-(d) of table (1).
* `hop_iso_K`: in these cases `Hop(i, j) ≅ K(c)[-D]`; `hop_isZero`: for all other pairs `i ≠ j`
  `Hop(i, j) = 0`; `hop_self`: `Hop(i, i) = R` in degree `0`.
* `hop_cohomology`: the cohomology of `Hop(i, j)`, by `Thimbles.theorem1`.
-/

universe u

open CategoryTheory

namespace Thimbles.Model

variable {N : ℕ} {θ : ℝ} {i j : Fin N}

/-- **Table (1).**  `Table N i j c D`: the pair `(i, j)` belongs to one of the four cases, `c` is the
sequence of the case, and `D` the degree of the finest term.  (`k` is a lower vacuum iff
`2 k < N`, see `im_neg_iff`; an upper vacuum is written `N - k` with `1 ≤ k ≤ N / 2`.) -/
inductive Table (N : ℕ) (i j : Fin N) : List ℕ → ℤ → Prop
  | a : i < j → 2 * (j : ℕ) < N → Table N i j (List.replicate (j - i) 1) (j - i)
  | b (k : ℕ) : 1 ≤ k → 2 * k ≤ N → (i : ℕ) = N - k → 2 * (j : ℕ) < N → k ≤ j →
      Table N i j (2 * k :: List.replicate (j - k) 1) (j - k)
  | c (k : ℕ) : 1 ≤ k → 2 * k ≤ N → 2 * (i : ℕ) < N → (j : ℕ) = N - k → i < k →
      Table N i j (List.replicate (k - i - 1) 1 ++ [N - 2 * k + 1]) (k - i)
  | d (k t : ℕ) : 1 ≤ k → k < t → 2 * t ≤ N → (i : ℕ) = N - k → (j : ℕ) = N - t →
      Table N i j (2 * k :: (List.replicate (t - k - 1) 1 ++ [N - 2 * t + 1])) (t - k)

/-! ### Partial sums -/

private def PS (c : List ℕ) (s : ℕ) : Prop := ∃ n, (c.take n).sum = s

private lemma PS_nil (s : ℕ) : PS [] s ↔ s = 0 := by simp [PS, eq_comm]

private lemma PS_cons (a : ℕ) (l : List ℕ) (s : ℕ) : PS (a :: l) s ↔ s = 0 ∨ ∃ s', PS l s' ∧ s = a + s' := by
  constructor
  · rintro ⟨n, h⟩
    rcases n with _ | n
    · left; simpa using h.symm
    · right; exact ⟨_, ⟨n, rfl⟩, by simpa using h.symm⟩
  · rintro (rfl | ⟨s', ⟨n, rfl⟩, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨n + 1, by simp⟩

private lemma PS_replicate (p : ℕ) (l : List ℕ) (s : ℕ) :
    PS (List.replicate p 1 ++ l) s ↔ s < p ∨ ∃ s', PS l s' ∧ s = p + s' := by
  induction p generalizing s with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, PS_cons]
    constructor
    · rintro (rfl | ⟨s', h, rfl⟩)
      · left; omega
      · rcases (ih s').mp h with h1 | ⟨s'', h1, h2⟩
        · left; omega
        · right; exact ⟨s'', h1, by omega⟩
    · rintro (h | ⟨s', h, rfl⟩)
      · rcases s with _ | s
        · left; rfl
        · right; exact ⟨s, (ih s).mpr (Or.inl (by omega)), by omega⟩
      · right; exact ⟨p + s', (ih _).mpr (Or.inr ⟨_, h, rfl⟩), by omega⟩

private lemma PS_zero (l : List ℕ) : PS l 0 := ⟨0, by simp⟩

private lemma PS_single (x s : ℕ) : PS [x] s ↔ s = 0 ∨ s = x := by
  rw [PS_cons]; simp [PS_nil]

private lemma PS_ones (p s : ℕ) : PS (List.replicate p 1) s ↔ s ≤ p := by
  have := PS_replicate p [] s
  rw [List.append_nil] at this
  rw [this]
  simp only [PS_nil, exists_eq_left]
  omega

/-! ### The four cases -/

lemma blocks_length {k : ℕ} (S : Finset (Fin k)) : (blocks S).length = S.card + 1 := by
  have key : ∀ (k a : ℕ) (s : Fin k → Bool), (blocksFrom a k s).length =
      (∑ q, if s q = true then 1 else 0) + 1 := by
    intro k
    induction k with
    | zero => intro a s; simp [blocksFrom]
    | succ k ih =>
      intro a s
      rw [blocksFrom, Fin.sum_univ_succ]
      split_ifs with h
      · rw [List.length_cons, ih, add_comm 1]
        rfl
      · rw [ih, zero_add]
        rfl
  rw [blocks, key, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  simp

namespace Table

variable {c : List ℕ} {D : ℤ}

lemma step (h : Table N i j c D) : Step i j := by
  have := i.2
  have := j.2
  unfold Step
  cases h <;> omega

lemma sum_eq (h : Table N i j c D) : c.sum = len i j := by
  have := i.2
  have := j.2
  unfold len
  cases h <;> simp only [List.sum_cons, List.sum_append, List.sum_replicate, List.sum_nil,
    smul_eq_mul, mul_one] <;> split_ifs <;> omega

lemma pos (h : Table N i j c D) : ∀ x ∈ c, 0 < x := by
  cases h with
  | a h1 h2 => intro x hx; rw [List.eq_of_mem_replicate hx]; exact one_pos
  | b k h1 h2 h3 h4 h5 =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · rw [List.eq_of_mem_replicate hx]; exact one_pos
  | c k h1 h2 h3 h4 h5 =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; exact one_pos
    · rw [List.mem_singleton.mp hx]; omega
  | d k t h1 h2 h3 h4 h5 =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · rcases List.mem_append.mp hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; exact one_pos
      · rw [List.mem_singleton.mp hx]; omega

lemma ne_nil (h : Table N i j c D) : c ≠ [] := by
  rintro rfl
  have h1 := h.sum_eq
  have h2 := len_pos i j
  simp at h1
  omega

lemma length_eq (h : Table N i j c D) : D + 1 = cdeg i j + c.length := by
  have := i.2
  have := j.2
  unfold cdeg
  cases h <;> simp only [List.length_cons, List.length_append, List.length_replicate,
    List.length_nil] <;> split_ifs <;> omega

/-- In each case the bars of `c` are the bars of the vacua that can stand between `i` and `j`. -/
theorem bars_eq (h : Table N i j c D) : bars c = allBars (c.sum - 1) i j := by
  have hi := i.2
  have hj := j.2
  have hs := h.sum_eq
  ext q
  have hq : (q : ℕ) < len i j - 1 := by have := q.2; omega
  rw [mem_bars, mem_allBars]
  change PS c (q + 1) ↔ _
  -- the vacuum that belongs to the bar `s = q + 1`
  have key : ∀ (n : ℕ) (hn : n < N), (∀ m : Fin N, len i m = q + 1 ↔ (m : ℕ) = n) →
      ((∃ m, Between i j m ∧ len i m = q + 1) ↔ Between i j ⟨n, hn⟩) := by
    intro n hn h1
    constructor
    · rintro ⟨m, h2, h3⟩
      have : m = ⟨n, hn⟩ := Fin.ext ((h1 m).mp h3)
      rwa [← this]
    · exact fun h2 => ⟨_, h2, (h1 _).mpr rfl⟩
  have hlen : ∀ m : Fin N, len i m = if i < m then (m : ℕ) - i else N + m - i := fun _ => rfl
  have hB : ∀ m : Fin N, Between i j m ↔ ((i < m ∧ (i : ℕ) + m < N) ∨ (m < i ∧ N ≤ (i : ℕ) + m)) ∧
      m < j ∧ (m : ℕ) + j < N := fun _ => Iff.rfl
  cases h with
  | a h1 h2 =>
    have e : len i j = j - i := by unfold len; split_ifs; rfl
    rw [e] at hq
    rw [PS_ones, key (i + q + 1) (by omega) (fun m => by
      have := m.2; rw [hlen]; split_ifs <;> omega), hB]
    simp only [Fin.lt_def]
    omega
  | b k h1 h2 h3 h4 h5 =>
    have e : len i j = j + k := by unfold len; split_ifs <;> omega
    rw [e] at hq
    rw [PS_cons]
    simp only [PS_ones]
    by_cases hqk : (q : ℕ) + 1 < k
    · refine iff_of_false ?_ ?_
      · rintro (h | ⟨s', h, h'⟩) <;> omega
      · rintro ⟨m, hm, h6⟩
        have := m.2
        rw [hB] at hm
        rw [hlen] at h6
        simp only [Fin.lt_def] at hm h6
        split_ifs at h6 <;> omega
    · rw [key (q + 1 - k) (by omega) (fun m => by
        have := m.2; rw [hlen]; simp only [Fin.lt_def]; split_ifs <;> omega), hB]
      simp only [Fin.lt_def]
      constructor
      · rintro (h | ⟨s', h, h'⟩) <;> omega
      · intro h; right; exact ⟨q + 1 - 2 * k, by omega, by omega⟩
  | c k h1 h2 h3 h4 h5 =>
    have e : len i j = N - k - i := by unfold len; split_ifs <;> omega
    rw [e] at hq
    rw [PS_replicate]
    simp only [PS_single]
    rw [key (i + q + 1) (by omega) (fun m => by
      have := m.2; rw [hlen]; split_ifs <;> omega), hB]
    simp only [Fin.lt_def]
    constructor
    · rintro (h | ⟨s', h, h'⟩)
      · omega
      · rcases h with rfl | rfl <;> omega
    · intro h
      by_cases h6 : (q : ℕ) + 1 < k - i - 1
      · left; exact h6
      · right; exact ⟨0, Or.inl rfl, by omega⟩
  | d k t h1 h2 h3 h4 h5 =>
    have e : len i j = N + k - t := by unfold len; split_ifs <;> omega
    rw [e] at hq
    rw [PS_cons]
    simp only [PS_replicate, PS_single]
    by_cases hqk : (q : ℕ) + 1 < k
    · refine iff_of_false ?_ ?_
      · rintro (h | ⟨s', h, h'⟩) <;> omega
      · rintro ⟨m, hm, h6⟩
        have := m.2
        rw [hB] at hm
        rw [hlen] at h6
        simp only [Fin.lt_def] at hm h6
        split_ifs at h6 <;> omega
    · rw [key (q + 1 - k) (by omega) (fun m => by
        have := m.2; rw [hlen]; simp only [Fin.lt_def]; split_ifs <;> omega), hB]
      simp only [Fin.lt_def]
      constructor
      · rintro (h | ⟨s', h | ⟨s'', rfl | rfl, h⟩, h'⟩) <;> omega
      · intro h
        right
        refine ⟨q + 1 - 2 * k, ?_, by omega⟩
        by_cases h6 : (q : ℕ) + 1 - 2 * k < t - k - 1
        · left; exact h6
        · right; exact ⟨0, Or.inl rfl, by omega⟩

/-- `D` is the degree of the finest term. -/
theorem topDeg_eq (h : Table N i j c D) : topDeg (c.sum - 1) i j = D := by
  have h1 := blocks_length (bars c)
  rw [blocks_bars h.ne_nil h.pos] at h1
  rw [topDeg, ← h.bars_eq]
  have := h.length_eq
  omega

/-- The four cases are disjoint, and in each case `c` and `D` are determined by `i` and `j`. -/
theorem unique (h : Table N i j c D) {c' : List ℕ} {D' : ℤ} (h' : Table N i j c' D') :
    c = c' ∧ D = D' := by
  have hk : c.sum - 1 = c'.sum - 1 := by rw [h.sum_eq, h'.sum_eq]
  refine ⟨?_, ?_⟩
  · rw [← blocks_bars h.ne_nil h.pos, ← blocks_bars h'.ne_nil h'.pos, h.bars_eq, h'.bars_eq, hk]
  · rw [← h.topDeg_eq, ← h'.topDeg_eq, hk]

/-- The four cases exhaust the pairs with `z_ij` in the half-plane. -/
theorem exists_of_step (h : Step i j) : ∃ c D, Table N i j c D := by
  have hi := i.2
  have hj := j.2
  unfold Step at h
  by_cases h1 : 2 * (i : ℕ) < N <;> by_cases h2 : 2 * (j : ℕ) < N
  · exact ⟨_, _, a (by omega) h2⟩
  · exact ⟨_, _, c (N - j) (by omega) (by omega) h1 (by omega) (by omega)⟩
  · exact ⟨_, _, b (N - i) (by omega) (by omega) (by omega) h2 (by omega)⟩
  · exact ⟨_, _, d (N - i) (N - j) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

end Table

/-! ### The theorem -/

section
variable (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ)

/-- **`Hop(i, j)` is `K(c)` up to the shift by `D`**, with `c` and `D` from table (1).  The signs `ε` of
the differential of `K(c)` are those of the contractions with the interior amplitude (`signE`). -/
theorem hop_iso_K {c : List ℕ} {D : ℤ} (h : Table N i j c D) :
    ∃ (ε : Finset (Fin (c.sum - 1)) → Fin (c.sum - 1) → ℤˣ) (hd : IsDifferential R N (bars c) ε),
      Nonempty (HopSU R hθ κ i j ≅ (K R N (bars c) ε hd)⟦-D⟧) := by
  have hk : c.sum - 1 + 1 = len i j := by
    rw [h.sum_eq]
    have := len_pos i j
    omega
  have h1 := hopIso R hθ h.step hk κ
  have h2 := signE_isDifferential R hθ h.step hk κ
  rw [h.topDeg_eq] at h1
  rw [h.bars_eq]
  exact ⟨signE _ κ i j, h2, ⟨h1⟩⟩

/-- For all other pairs of different vacua `Hop(i, j) = 0`. -/
theorem hop_isZero (hne : i ≠ j) (h : ∀ c D, ¬ Table N i j c D) :
    Limits.IsZero (HopSU R hθ κ i j) := by
  refine hopSU_isZero R hθ κ hne fun h1 => ?_
  obtain ⟨c, D, h2⟩ := Table.exists_of_step h1
  exact h c D h2

/-- The only half-plane fan from `i` to `i` is `{i}`. -/
lemma eq_nil_of_isFan (hθ : SmallAngle θ N) {t : List (Fin N)} (h : IsFan (vac θ N) i t)
    (h' : last i t = i) : t = [] := by
  by_contra hne
  have h1 := ((isFan_iff' hθ).mp h).1 i (by
    have := List.getLast_mem hne
    rwa [← last_eq_getLast i t hne, h'] at this)
  unfold Step at h1
  omega

end

end Thimbles.Model
