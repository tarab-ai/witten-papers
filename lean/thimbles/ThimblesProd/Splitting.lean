-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Two

/-!
# Which pairs of fans give the fan `t`

Let `t` be a half-plane fan `{i, …, k}` and `j` a vacuum with `Re z_i > Re z_j > Re z_k`.

* `pre j t`, `post j t`: the vacua of `t` with a larger, a smaller `Re z` than `j`.
* `glueFan_eq`: if `glueFan j t₁ t₂ = t` for nonempty fans `i :: t₁`, `j :: t₂`, then `t₁ = pre j t ++ [j]` and
  `t₂ = post j t`.  So there is at most one web of `m₂` for given `j` and `t`.
* `exists_splitting`: there is one if `j` is an upper vacuum, or if `j` is a lower vacuum and `j ∈ t`.
-/

namespace Thimbles.Model

variable {N : ℕ} {θ : ℝ} {i j k : Fin N}

/-- The vacua of `t` with a larger `Re z` than `j`. -/
def pre (j : Fin N) (t : List (Fin N)) : List (Fin N) := t.filter fun m => Step m j

/-- The vacua of `t` with a smaller `Re z` than `j`. -/
def post (j : Fin N) (t : List (Fin N)) : List (Fin N) := t.filter fun m => Step j m

/-- The vacuum `j` itself, if it is a lower vacuum. -/
def mid (j : Fin N) : List (Fin N) := if 2 * (j : ℕ) < N then [j] else []

lemma glueFan_concat (j : Fin N) (A : List (Fin N)) {B : List (Fin N)} (hB : B ≠ []) :
    glueFan j (A ++ [j]) B = A ++ (mid j ++ B) := by
  by_cases h : 2 * (j : ℕ) < N
  · rw [glueFan_lower h, mid, ite_eq_left h, List.append_assoc]
  · rw [glueFan_upper h _ hB, mid, ite_eq_right h, List.dropLast_concat]; rfl

lemma step_asymm {a b : Fin N} (h : Step a b) (h' : Step b a) : False := by
  unfold Step at *; omega

lemma step_irrefl {a : Fin N} (h : Step a a) : False := step_asymm h h

lemma Up.step {a b : Fin N} (h : Up a b) : Step a b := Or.inl h

lemma pre_post_append {A B : List (Fin N)} (hA : ∀ m ∈ A, Step m j) (hB : ∀ m ∈ B, Step j m) :
    pre j (A ++ (mid j ++ B)) = A ∧ post j (A ++ (mid j ++ B)) = B := by
  have hm : ∀ m ∈ mid j, m = j := by
    intro m hm
    unfold mid at hm
    split_ifs at hm
    · simpa using hm
    · simp at hm
  constructor
  · rw [pre, List.filter_append, List.filter_append, List.filter_eq_self.mpr (by simpa using hA),
      List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr]
    · simp
    · intro m h; simpa using fun h' => step_asymm (hB m h) h'
    · intro m h; rw [hm m h]; simpa using fun h' => step_irrefl h'
  · have e1 : A.filter (fun m => Step j m) = [] :=
      List.filter_eq_nil_iff.mpr fun m h => by simpa using fun h' => step_asymm (hA m h) h'
    have e2 : (mid j).filter (fun m => Step j m) = [] :=
      List.filter_eq_nil_iff.mpr fun m h => by rw [hm m h]; simpa using fun h' => step_irrefl h'
    have e3 : B.filter (fun m => Step j m) = B := List.filter_eq_self.mpr (by simpa using hB)
    rw [post, List.filter_append, List.filter_append, e1, e2, e3]; rfl

lemma step_of_isFan_concat (hθ : SmallAngle θ N) {A : List (Fin N)} (h : IsFan (vac θ N) i (A ++ [j])) :
    ∀ m ∈ A, Step m j := by
  intro m hm
  exact ((List.pairwise_append.mp ((isFan_iff' hθ).mp h).2).2.2 m hm j (by simp)).step

/-- **At most one pair of fans gives the fan `t`.** -/
lemma glueFan_eq (hθ : SmallAngle θ N) (hij : i ≠ j) (hjk : j ≠ k) {t₁ t₂ t : List (Fin N)}
    (h₁ : IsFan (vac θ N) i t₁) (hl₁ : last i t₁ = j) (h₂ : IsFan (vac θ N) j t₂) (hl₂ : last j t₂ = k)
    (h : glueFan j t₁ t₂ = t) : t₁ = pre j t ++ [j] ∧ t₂ = post j t := by
  have hn₁ : t₁ ≠ [] := by rintro rfl; exact hij hl₁
  have hn₂ : t₂ ≠ [] := by rintro rfl; exact hjk hl₂
  have ht := eq_dropLast_append hn₁ hl₁
  rw [ht] at h h₁ ⊢
  rw [glueFan_concat j _ hn₂] at h
  obtain ⟨h3, h4⟩ := pre_post_append (step_of_isFan_concat hθ h₁) ((isFan_iff' hθ).mp h₂).1
  rw [h] at h3 h4
  rw [h3, h4]
  exact ⟨rfl, rfl⟩

lemma eq_pre_post {t : List (Fin N)} (h : t.Pairwise Up) :
    t = pre j t ++ ((if j ∈ t then [j] else []) ++ post j t) := by
  induction t with
  | nil => simp [pre, post]
  | cons m t ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have key : ∀ m', (∀ x ∈ t, Up m' x) → (m' = j ∨ Step j m') → pre j t = [] ∧ post j t = t ∧ j ∉ t := by
      intro m' h3 h4
      have h5 : ∀ x ∈ t, Step j x := by
        intro x hx
        rcases h4 with rfl | h4
        · exact (h3 x hx).step
        · exact h4.trans_up (h3 x hx)
      refine ⟨List.filter_eq_nil_iff.mpr ?_, List.filter_eq_self.mpr (by simpa using h5),
        fun h6 => step_irrefl (h5 j h6)⟩
      intro x hx
      simpa using fun h' => step_asymm (h5 x hx) h'
    by_cases h3 : Step m j
    · have hne : j ≠ m := by rintro rfl; exact step_irrefl h3
      have e1 : pre j (m :: t) = m :: pre j t := List.filter_cons_of_pos (by simpa using h3)
      have e2 : post j (m :: t) = post j t :=
        List.filter_cons_of_neg (by simpa using fun h' => step_asymm h3 h')
      rw [e1, e2, List.cons_append]
      simp only [List.mem_cons, hne, false_or]
      exact congrArg _ (ih h2)
    · by_cases hm : m = j
      · subst hm
        obtain ⟨h4, h5, h6⟩ := key m h1 (Or.inl rfl)
        have e1 : pre m (m :: t) = pre m t := List.filter_cons_of_neg (by simpa using h3)
        have e2 : post m (m :: t) = post m t := List.filter_cons_of_neg (by simpa using h3)
        rw [e1, e2, h4, h5]; simp
      · have h7 : Step j m := by unfold Step at *; omega
        obtain ⟨h4, h5, h6⟩ := key m h1 (Or.inr h7)
        have e1 : pre j (m :: t) = pre j t := List.filter_cons_of_neg (by simpa using h3)
        have e2 : post j (m :: t) = m :: post j t := List.filter_cons_of_pos (by simpa using h7)
        rw [e1, e2, h4, h5]
        have : j ∉ m :: t := by simp [h6, Ne.symm hm]
        simp [this]

/-- **Every fan arises from a pair of fans**, if the vacuum `j` between them is an upper vacuum or occurs in it. -/
lemma exists_splitting (hθ : SmallAngle θ N) (hij : Step i j) (hjk : Step j k) {t : List (Fin N)}
    (h : IsFan (vac θ N) i t) (hl : last i t = k) (hj : 2 * (j : ℕ) < N → j ∈ t) :
    ∃ A B, B ≠ [] ∧ t = A ++ (mid j ++ B) ∧ IsFan (vac θ N) i (A ++ [j]) ∧ IsFan (vac θ N) j B ∧
      last j B = k := by
  obtain ⟨h1, h2⟩ := (isFan_iff' hθ).mp h
  have hn : t ≠ [] := by
    rintro rfl
    obtain rfl : i = k := hl
    exact step_asymm hij hjk
  have ht := eq_dropLast_append hn hl
  have hk : k ∈ t := by rw [ht]; simp
  have hup : ∀ m ∈ t, m ≠ k → Up m k := by
    intro m hm hmk
    rw [ht] at hm h2
    rcases List.mem_append.mp hm with hm | hm
    · exact (List.pairwise_append.mp h2).2.2 m hm k (by simp)
    · exact absurd (by simpa using hm) hmk
  have hjt : (if j ∈ t then [j] else []) = mid j := by
    unfold mid
    by_cases h3 : 2 * (j : ℕ) < N
    · rw [ite_eq_left (hj h3), ite_eq_left h3]
    · rw [ite_eq_right h3, ite_eq_right]
      intro h4
      have h5 : j ≠ k := by rintro rfl; exact step_irrefl hjk
      have h6 := hup j h4 h5
      unfold Up at h6; omega
  have hlast : post j t = post j t.dropLast ++ [k] := by
    conv_lhs => rw [ht]
    rw [post, post, List.filter_append, List.filter_cons_of_pos (by simpa using hjk)]; rfl
  refine ⟨pre j t, post j t, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlast]; simp
  · rw [← hjt]; exact eq_pre_post h2
  · refine (isFan_iff' hθ).mpr ⟨?_, List.pairwise_append.mpr ⟨h2.sublist List.filter_sublist, by simp, ?_⟩⟩
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h1 m (List.mem_of_mem_filter hm)
      · rw [List.mem_singleton.mp hm]; exact hij
    · intro m hm m' hm'
      rw [List.mem_singleton.mp hm']
      have h3 : Step m j := by simpa using (List.mem_filter.mp hm).2
      have h4 : m ≠ k := by rintro rfl; exact step_asymm h3 hjk
      have h5 := hup m (List.mem_of_mem_filter hm) h4
      unfold Step at h3 hjk; unfold Up at h5 ⊢; omega
  · refine (isFan_iff' hθ).mpr ⟨?_, h2.sublist List.filter_sublist⟩
    intro m hm
    simpa using (List.mem_filter.mp hm).2
  · rw [hlast, last_append]

/-- A lower vacuum `j` occurs in the fan of a product. -/
lemma mem_glueFan (hj : 2 * (j : ℕ) < N) (hij : i ≠ j) {t₁ : List (Fin N)} (t₂ : List (Fin N))
    (hl₁ : last i t₁ = j) : j ∈ glueFan j t₁ t₂ := by
  have hn₁ : t₁ ≠ [] := by rintro rfl; exact hij hl₁
  rw [glueFan_lower hj, eq_dropLast_append hn₁ hl₁]
  simp

end Thimbles.Model
