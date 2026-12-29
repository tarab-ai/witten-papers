-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Examples

/-!
# Half-plane fans and sets of bars

Let `z_ij` lie in the half-plane.  The vacua `m` that can be an interior vacuum of a half-plane fan
`{i, …, j}` are those for which `{i, m, j}` is a half-plane fan (`Between i j m`), and every subset
of them gives exactly one half-plane fan.  The vacuum `m` corresponds to the bar
`len i m ∈ {1, …, len i j - 1}`, the total exponent on the way from `i` to `m`.

* `barSet k i t`: the bars of the fan `i :: t`; `allBars k i j`: all bars; `pathOf i j S`: the fan with
  the bars `S`.
* `blocks_barSet`: the block sizes of `barSet k i t` are the exponents `lens i t`.
-/

namespace Thimbles.Model

variable {N : ℕ} {θ : ℝ}

/-- The exponents of the tensor factors of `R_J`, `J = i :: t`. -/
def lens : Fin N → List (Fin N) → List ℕ
  | _, [] => []
  | i, j :: t => len i j :: lens j t

lemma Up.trans {a b c : Fin N} (h : Up a b) (h' : Up b c) : Up a c := by
  unfold Up at *; omega

lemma Step.trans_up {a b c : Fin N} (h : Step a b) (h' : Up b c) : Step a c := by
  unfold Up Step at *; omega

/-- Half-plane fans once more: all vacua are reached from `i` by a `Step`, and any two of them (in
this order) by an `Up`. -/
theorem isFan_iff' (hθ : SmallAngle θ N) {i : Fin N} {t : List (Fin N)} :
    IsFan (vac θ N) i t ↔ (∀ m ∈ t, Step i m) ∧ t.Pairwise Up := by
  have : IsTrans (Fin N) Up := ⟨fun _ _ _ => Up.trans⟩
  rw [isFan_iff hθ]
  rcases t with _ | ⟨j, t⟩
  · simp
  · simp only [List.cons.injEq, and_imp, forall_eq', forall_apply_eq_imp_iff,
      List.isChain_iff_pairwise, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun m hm => h1.trans_up ((List.pairwise_cons.mp h2).1 m hm)⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩

lemma len_injective (i : Fin N) {m m' : Fin N} (h : len i m = len i m') : m = m' := by
  have := m.2
  have := m'.2
  unfold len at h
  ext
  split_ifs at h <;> omega

lemma len_pos (i m : Fin N) : 0 < len i m := by unfold len; split_ifs <;> omega

lemma len_add_of_step {i m j : Fin N} (h : Step i m) (h' : Up m j) :
    len i j = len i m + len m j := by
  refine len_add_of_cyclic ?_
  unfold Step Up at *; omega

lemma lens_injective (i : Fin N) (t t' : List (Fin N)) (h : lens i t = lens i t') : t = t' := by
  induction t generalizing i t' with
  | nil => cases t' with
    | nil => rfl
    | cons j t' => simp [lens] at h
  | cons j t ih => cases t' with
    | nil => simp [lens] at h
    | cons j' t' =>
      simp only [lens, List.cons.injEq] at h
      obtain rfl := len_injective i h.1
      rw [ih j t' h.2]

lemma lens_pos (i : Fin N) (t : List (Fin N)) : ∀ x ∈ lens i t, 0 < x := by
  induction t generalizing i with
  | nil => simp [lens]
  | cons j t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact len_pos _ _
    · exact ih j x hx

lemma lens_length (i : Fin N) (t : List (Fin N)) : (lens i t).length = t.length := by
  induction t generalizing i with
  | nil => rfl
  | cons j t ih => simp [lens, ih]

/-- The exponents add up along a fan. -/
lemma sum_take_lens {i : Fin N} {t : List (Fin N)} (h1 : ∀ m ∈ t, Step i m) (h2 : t.Pairwise Up)
    (n : ℕ) (hn : n < t.length) : ((lens i t).take (n + 1)).sum = len i t[n] := by
  induction t generalizing i n with
  | nil => simp at hn
  | cons j t ih =>
    rcases n with _ | n
    · simp [lens]
    · obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h2
      have hn' : n < t.length := by simpa using hn
      simp only [lens, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih (fun m hm => Or.inl (h3 m hm)) h4 n hn',
        len_add_of_step (h1 j (by simp)) (h3 _ (List.getElem_mem hn'))]

/-- `m` can stand between `i` and `j`: `{i, m, j}` is a half-plane fan. -/
def Between (i j m : Fin N) : Prop := Step i m ∧ Up m j

instance (i j m : Fin N) : Decidable (Between i j m) := inferInstanceAs (Decidable (_ ∧ _))

lemma between_iff (hθ : SmallAngle θ N) {i j m : Fin N} :
    Between i j m ↔ IsFan (vac θ N) i [m, j] := by
  rw [isFan_iff' hθ]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, Between]
  exact ⟨fun h => ⟨⟨h.1, h.1.trans_up h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- The bars of the fan `i :: t`: the numbers `len i m`, `m` an interior vacuum.  (The element
`q : Fin k` stands for the bar `q + 1`.) -/
def barSet (k : ℕ) (i : Fin N) (t : List (Fin N)) : Finset (Fin k) :=
  Finset.univ.filter fun q => ∃ m ∈ t.dropLast, len i m = q + 1

/-- All possible bars. -/
def allBars (k : ℕ) (i j : Fin N) : Finset (Fin k) :=
  Finset.univ.filter fun q => ∃ m, Between i j m ∧ len i m = q + 1

lemma mem_barSet {k : ℕ} {i : Fin N} {t : List (Fin N)} {q : Fin k} :
    q ∈ barSet k i t ↔ ∃ m ∈ t.dropLast, len i m = q + 1 := by simp [barSet]

lemma mem_allBars {k : ℕ} {i j : Fin N} {q : Fin k} :
    q ∈ allBars k i j ↔ ∃ m, Between i j m ∧ len i m = q + 1 := by simp [allBars]

/-- A fan from `i` to `j`, combinatorially. -/
structure CFan (i j : Fin N) (t : List (Fin N)) : Prop where
  ne_nil : t ≠ []
  last : last i t = j
  step : ∀ m ∈ t, Step i m
  up : t.Pairwise Up

lemma cFan_iff (hθ : SmallAngle θ N) {i j : Fin N} (hij : i ≠ j) {t : List (Fin N)} :
    CFan i j t ↔ IsFan (vac θ N) i t ∧ Thimbles.Model.last i t = j := by
  rw [isFan_iff' hθ]
  constructor
  · exact fun h => ⟨⟨h.step, h.up⟩, h.last⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h3, h1, h2⟩
    rintro rfl
    exact hij h3

variable {i j : Fin N} {t : List (Fin N)}

lemma last_eq_getLast (i : Fin N) (t : List (Fin N)) (h : t ≠ []) : last i t = t.getLast h := by
  rcases t with _ | ⟨j, t⟩
  · exact absurd rfl h
  · rw [last_cons, last]

lemma CFan.append (h : CFan i j t) : t.dropLast ++ [j] = t := by
  conv_rhs => rw [← List.dropLast_append_getLast h.ne_nil]
  rw [← last_eq_getLast i t h.ne_nil, h.last]

lemma CFan.between (h : CFan i j t) : ∀ m ∈ t.dropLast, Between i j m := by
  intro m hm
  refine ⟨h.step m (List.mem_of_mem_dropLast hm), ?_⟩
  have h1 := h.up
  rw [← h.append, List.pairwise_append] at h1
  exact h1.2.2 m hm j (by simp)

lemma CFan.step_last (h : CFan i j t) : Step i j := by
  refine h.step j ?_
  rw [← h.append]; simp

lemma CFan.nodup (h : CFan i j t) : t.Nodup :=
  h.up.imp fun h => h.1.ne

lemma CFan.eraseIdx (h : CFan i j t) {n : ℕ} (hn : n + 1 < t.length) :
    CFan i j (t.eraseIdx n) := by
  refine ⟨?_, (last_eraseIdx i t hn).trans h.last,
    fun m hm => h.step m (List.mem_of_mem_eraseIdx hm), h.up.sublist (List.eraseIdx_sublist _ _)⟩
  intro h1
  have := congrArg List.length h1
  rw [List.length_eraseIdx, ite_eq_left (by omega)] at this
  simp at this
  omega

section
variable {k : ℕ} (hk : k + 1 = len i j)
include hk

omit hk in
lemma CFan.barSet_subset (h : CFan i j t) : barSet k i t ⊆ allBars k i j := by
  intro q hq
  obtain ⟨m, hm, h1⟩ := mem_barSet.mp hq
  exact mem_allBars.mpr ⟨m, h.between m hm, h1⟩

lemma CFan.lens_sum (h : CFan i j t) : (lens i t).sum = k + 1 := by
  have h1 : t.length - 1 < t.length := by
    have := List.length_pos_iff.mpr h.ne_nil; omega
  have h2 := sum_take_lens h.step h.up (t.length - 1) h1
  rw [List.take_of_length_le (by rw [lens_length]; omega)] at h2
  rw [h2, hk, ← List.getLast_eq_getElem h.ne_nil, ← last_eq_getLast i t h.ne_nil, h.last]

/-- **The block sizes of the set of bars of a fan are the exponents of `R_J`.** -/
theorem CFan.blocks_barSet (h : CFan i j t) : blocks (barSet k i t) = lens i t := by
  obtain ⟨S, hS, -⟩ := exists_unique_bars (lens i t) (lens_pos i t) (h.lens_sum hk)
  suffices S = barSet k i t by rw [← this, hS]
  ext q
  rw [mem_iff_partial_sum, hS, mem_barSet]
  constructor
  · rintro ⟨n, hn⟩
    rcases n with _ | n
    · simp at hn
    · by_cases h1 : n + 1 < t.length
      · refine ⟨t[n], ?_, ?_⟩
        · rw [List.mem_iff_getElem]
          exact ⟨n, by simp; omega, by simp⟩
        · rw [← hn, sum_take_lens h.step h.up n (by omega)]
      · rw [List.take_of_length_le (by rw [lens_length]; omega), h.lens_sum hk] at hn
        omega
  · rintro ⟨m, hm, h1⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hm
    have hn' : n + 1 < t.length := by simp at hn; omega
    refine ⟨n + 1, ?_⟩
    rw [sum_take_lens h.step h.up n (by omega), ← h1]
    simp

/-- Different fans have different bars. -/
lemma barSet_injective {t t' : List (Fin N)} (h : CFan i j t) (h' : CFan i j t')
    (he : barSet k i t = barSet k i t') : t = t' :=
  lens_injective i t t' (by rw [← h.blocks_barSet hk, ← h'.blocks_barSet hk, he])

lemma len_lt_of_between {m : Fin N} (h : Between i j m) : len i m < k + 1 := by
  rw [hk, len_add_of_step h.1 h.2]
  have := len_pos m j
  omega

lemma CFan.card_barSet (h : CFan i j t) : (barSet k i t).card + 1 = t.length := by
  have h1 : t.dropLast.toFinset.card = t.dropLast.length :=
    List.toFinset_card_of_nodup (h.nodup.sublist (List.dropLast_sublist _))
  have h2 : t.dropLast.toFinset.card = (barSet k i t).card := by
    refine Finset.card_bij (fun m hm => ⟨len i m - 1, ?_⟩) ?_ ?_ ?_
    · have := len_lt_of_between hk (h.between m (List.mem_toFinset.mp hm))
      have := len_pos i m
      omega
    · intro m hm
      rw [mem_barSet]
      refine ⟨m, List.mem_toFinset.mp hm, ?_⟩
      have := len_pos i m
      simp only; omega
    · intro m hm m' hm' he
      have := len_pos i m
      have := len_pos i m'
      simp only [Fin.mk.injEq] at he
      exact len_injective i (by omega)
    · intro q hq
      obtain ⟨m, hm, h1⟩ := mem_barSet.mp hq
      exact ⟨m, List.mem_toFinset.mpr hm, by ext; simp only; omega⟩
  have h3 := List.length_pos_iff.mpr h.ne_nil
  rw [← h2, h1, List.length_dropLast]
  omega

end

/-- The fan with a given set of bars. -/
def pathOf {k : ℕ} (i j : Fin N) (S : Finset (Fin k)) : List (Fin N) :=
  (Finset.univ.filter fun m => Between i j m ∧ ∃ q ∈ S, len i m = q + 1).sort (· ≤ ·) ++ [j]

section
variable {k : ℕ}

lemma mem_dropLast_pathOf (S : Finset (Fin k)) (m : Fin N) :
    m ∈ (pathOf i j S).dropLast ↔ Between i j m ∧ ∃ q ∈ S, len i m = q + 1 := by
  rw [pathOf, List.dropLast_concat, Finset.mem_sort]
  simp

lemma pathOf_cFan (hij : Step i j) (S : Finset (Fin k)) : CFan i j (pathOf i j S) := by
  have h1 : ∀ m ∈ (Finset.univ.filter fun m => Between i j m ∧ ∃ q ∈ S, len i m = q + 1).sort
      (· ≤ ·), Between i j m := by
    intro m hm
    rw [Finset.mem_sort] at hm
    simp only [Finset.mem_filter] at hm
    exact hm.2.1
  refine ⟨by simp [pathOf], last_append i j _, ?_, ?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (h1 m hm).1
    · rw [List.mem_singleton.mp hm]; exact hij
  · rw [pathOf, List.pairwise_append]
    refine ⟨?_, by simp, fun m hm m' hm' => ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ (Finset.sortedLT_sort _).pairwise
      intro a b ha hb hab
      have := h1 a ha
      have := h1 b hb
      unfold Between Up at *
      omega
    · rw [List.mem_singleton.mp hm']
      exact (h1 m hm).2

/-- Every set of possible bars belongs to a fan. -/
lemma barSet_pathOf {S : Finset (Fin k)} (hS : S ⊆ allBars k i j) :
    barSet k i (pathOf i j S) = S := by
  ext q
  rw [mem_barSet]
  constructor
  · rintro ⟨m, hm, h1⟩
    obtain ⟨-, q', hq', h2⟩ := (mem_dropLast_pathOf S m).mp hm
    have : q = q' := by ext; omega
    rwa [this]
  · intro hq
    obtain ⟨m, hm, h1⟩ := mem_allBars.mp (hS hq)
    exact ⟨m, (mem_dropLast_pathOf S m).mpr ⟨hm, q, hq, h1⟩, h1⟩

variable (hk : k + 1 = len i j)
include hk

lemma pathOf_barSet (h : CFan i j t) : pathOf i j (barSet k i t) = t :=
  barSet_injective hk (pathOf_cFan h.step_last _) h (barSet_pathOf h.barSet_subset)

lemma blocks_allBars (h : Step i j) : blocks (allBars k i j) = lens i (pathOf i j (allBars k i j)) := by
  rw [← (pathOf_cFan h _).blocks_barSet hk, barSet_pathOf subset_rfl]

/-- The bar of the `n`-th interior vacuum. -/
lemma CFan.exists_bar (h : CFan i j t) {n : ℕ} (hn : n + 1 < t.length) :
    ∃ q : Fin k, len i t[n] = q + 1 := by
  have h1 : t[n] ∈ t.dropLast := by
    rw [List.mem_iff_getElem]
    exact ⟨n, by simp; omega, by simp⟩
  have h2 := len_lt_of_between hk (h.between _ h1)
  have h3 := len_pos i t[n]
  exact ⟨⟨len i t[n] - 1, by omega⟩, by simp only; omega⟩

omit hk in
/-- Removing the `n`-th interior vacuum removes its bar. -/
lemma CFan.barSet_eraseIdx (h : CFan i j t) {n : ℕ} (hn : n + 1 < t.length) {q : Fin k}
    (hq : len i t[n] = q + 1) : barSet k i (t.eraseIdx n) = (barSet k i t).erase q := by
  have h0 : (t.eraseIdx n).dropLast = t.dropLast.eraseIdx n := by
    refine List.ext_getElem ?_ fun a h1 h2 => ?_
    · simp only [List.length_dropLast, List.length_eraseIdx]
      split_ifs <;> omega
    · simp only [List.getElem_dropLast, List.getElem_eraseIdx]
  ext q'
  rw [Finset.mem_erase, mem_barSet, mem_barSet, h0]
  constructor
  · rintro ⟨m, hm, h1⟩
    refine ⟨?_, m, List.mem_of_mem_eraseIdx hm, h1⟩
    rintro rfl
    have h2 := len_injective i (h1.trans hq.symm)
    obtain ⟨a, ha, hne, h3⟩ := List.mem_eraseIdx_iff_getElem.mp hm
    rw [h2, List.getElem_dropLast] at h3
    exact hne ((List.Nodup.getElem_inj_iff h.nodup).mp h3)
  · rintro ⟨hne, m, hm, h1⟩
    refine ⟨m, ?_, h1⟩
    obtain ⟨a, ha, h3⟩ := List.mem_iff_getElem.mp hm
    refine List.mem_eraseIdx_iff_getElem.mpr ⟨a, ha, ?_, h3⟩
    rintro rfl
    apply hne
    rw [← h3, List.getElem_dropLast, hq] at h1
    ext; omega

end

/-- The degree of `R_J`. -/
lemma CFan.pathDeg {R : Type*} [CommRing R] {T : Theory R (Fin N)} (hdeg : T.deg = cdeg)
    (h : CFan i j t) : T.pathDeg i t + 1 = cdeg i j + t.length := by
  have h1 : ∀ (i : Fin N) (t : List (Fin N)), (i :: t).Pairwise Up → T.pathDeg i t = t.length := by
    intro i t ht
    induction t generalizing i with
    | nil => rfl
    | cons j t ih =>
      obtain ⟨h2, h3⟩ := List.pairwise_cons.mp ht
      rw [Theory.pathDeg, ih j h3, hdeg, cdeg_of_lt (h2 j (by simp)).1]
      push_cast [List.length_cons]; ring
  rcases t with _ | ⟨m, t⟩
  · exact absurd rfl h.ne_nil
  · have h2 : cdeg i j = cdeg i m := by
      have h3 := h.step m (by simp)
      rcases t with _ | ⟨m', t⟩
      · have := h.last
        simp only [last_cons, last_nil] at this
        rw [this]
      · have h4 := h.between m (by simp)
        unfold cdeg
        unfold Between Step Up at *
        split_ifs <;> omega
    rw [Theory.pathDeg, h1 m t h.up, hdeg, h2]
    push_cast [List.length_cons]; ring

end Thimbles.Model
