-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Classify

/-!
# The taut half-plane webs with two boundary vertices, for the vacua on the circle

Let `i :: t₁` be a half-plane fan from `i` to `j` and `j :: t₂` a half-plane fan from `j` to `k`.

* `glueFan j t₁ t₂`: `t₁ ++ t₂` if `j` is a lower vacuum, and `t₁ ++ t₂` without `j` if `j` is an upper
  vacuum.  `isFan_glueFan`: this is a half-plane fan from `i` to `k`.
* `BWeb.taut_two`: a planar taut web with the fans `i :: t₁`, `j :: t₂` at its two boundary vertices has the
  fan `i :: glueFan j t₁ t₂` at infinity.  If `j` is a lower vacuum, it has no interior vertex and no
  internal edge (GMW Figure 31(a)); if `j` is an upper vacuum, it has one interior vertex, where the last
  edge of the first fan, the first edge of the second fan and one external edge meet (GMW Figure 31(c)).
-/

namespace Thimbles.Model

variable {N : ℕ} {θ : ℝ}

/-- The fan at infinity of the product of the fans `i :: t₁` and `j :: t₂`.  (If `t₂` is empty, then
`j :: t₂ = {j}` is the fan of the identity of `j`; this case has no web and is added by hand.) -/
def glueFan (j : Fin N) (t₁ t₂ : List (Fin N)) : List (Fin N) :=
  if t₂ = [] ∨ 2 * (j : ℕ) < N then t₁ ++ t₂ else t₁.dropLast ++ t₂

lemma glueFan_lower {j : Fin N} (h : 2 * (j : ℕ) < N) (t₁ t₂ : List (Fin N)) :
    glueFan j t₁ t₂ = t₁ ++ t₂ := ite_eq_left (Or.inr h)

lemma glueFan_nil (j : Fin N) (t₁ : List (Fin N)) : glueFan j t₁ [] = t₁ :=
  (ite_eq_left (Or.inl rfl)).trans (List.append_nil _)

lemma glueFan_upper {j : Fin N} (h : ¬ 2 * (j : ℕ) < N) (t₁ : List (Fin N)) {t₂ : List (Fin N)}
    (h₂ : t₂ ≠ []) : glueFan j t₁ t₂ = t₁.dropLast ++ t₂ := ite_eq_right (by tauto)

/-- A nonempty list with its last element. -/
lemma eq_dropLast_append {i j : Fin N} {t : List (Fin N)} (h : t ≠ []) (hl : last i t = j) :
    t = t.dropLast ++ [j] := by
  conv_lhs => rw [← List.dropLast_append_getLast h]
  rw [← last_eq_getLast i t h, hl]

/-- **The product of two half-plane fans is a half-plane fan.** -/
theorem isFan_glueFan (hθ : SmallAngle θ N) {i j : Fin N} {t₁ t₂ : List (Fin N)}
    (h₁ : IsFan (vac θ N) i t₁) (hl : last i t₁ = j) (h₂ : IsFan (vac θ N) j t₂) :
    IsFan (vac θ N) i (glueFan j t₁ t₂) ∧ last i (glueFan j t₁ t₂) = last j t₂ := by
  by_cases hn : t₂ = []
  · subst hn
    rw [glueFan_nil]
    exact ⟨h₁, hl⟩
  by_cases hn' : t₁ = []
  · subst hn'
    obtain rfl : i = j := hl
    have : glueFan i [] t₂ = t₂ := by unfold glueFan; split_ifs <;> rfl
    rw [this]
    exact ⟨h₂, rfl⟩
  have hlast : ∀ l i', last i' (l ++ t₂) = last j t₂ := by
    intro l i'
    rw [last_append_ne, last_eq_getLast _ _ hn, last_eq_getLast _ _ hn]
  obtain ⟨hs₁, hu₁⟩ := (isFan_iff' hθ).mp h₁
  obtain ⟨hs₂, hu₂⟩ := (isFan_iff' hθ).mp h₂
  have ht := eq_dropLast_append hn' hl
  generalize t₁.dropLast = A at ht
  have hj : Step i j := hs₁ j (by rw [ht]; simp)
  rw [ht, List.pairwise_append] at hu₁
  obtain ⟨hA, -, hAj⟩ := hu₁
  by_cases h : 2 * (j : ℕ) < N
  · rw [glueFan_lower h]
    refine ⟨(isFan_iff' hθ).mpr ⟨?_, ?_⟩, hlast _ _⟩
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hs₁ m hm
      · refine hj.trans_up ?_
        have := hs₂ m hm
        unfold Step at this; unfold Up; omega
    · rw [ht]
      refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hA, by simp, hAj⟩, hu₂, ?_⟩
      intro a ha m hm
      have h3 : Up j m := by
        have := hs₂ m hm
        unfold Step at this; unfold Up; omega
      rcases List.mem_append.mp ha with ha | ha
      · exact (hAj a ha j (by simp)).trans h3
      · rw [List.mem_singleton.mp ha]; exact h3
  · rw [glueFan_upper h _ hn]
    have hd : t₁.dropLast = A := by rw [ht]; simp
    rw [hd]
    refine ⟨(isFan_iff' hθ).mpr ⟨?_, ?_⟩, hlast _ _⟩
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hs₁ m (by rw [ht]; exact List.mem_append_left _ hm)
      · have := hs₂ m hm
        unfold Step at this hj ⊢; omega
    · refine List.pairwise_append.mpr ⟨hA, hu₂, ?_⟩
      intro a ha m hm
      have h3 := hs₂ m hm
      have h4 := hAj a ha j (by simp)
      unfold Step at h3; unfold Up at h4 ⊢; omega

/-- At an upper vacuum `l` the second step is counterclockwise of the first one. -/
lemma crs_upper {a l d : Fin N} (h1 : Step a l) (h2 : Step l d) (hl : ¬ 2 * (l : ℕ) < N) :
    0 < crs (vac θ N l - vac θ N d) (vac θ N a - vac θ N l) := by
  have h3 : Clockwise (vac θ N d - vac θ N l) (vac θ N l - vac θ N a) :=
    clockwise_iff_cyclic.mpr (by unfold Step at h1 h2; omega)
  rw [crs_pos_iff] at h3
  have h4 : crs (vac θ N l - vac θ N d) (vac θ N a - vac θ N l) =
      crs (vac θ N d - vac θ N l) (vac θ N l - vac θ N a) := by
    simp only [crs, Complex.sub_re, Complex.sub_im]; ring
  rwa [h4]

/-- Two rays from the boundary that cross. -/
lemma rays_cross {y₀ y₁ : ℝ} {e f : ℂ} (hy : y₁ < y₀) (he : 0 < e.re) (hf : 0 < f.re)
    (h : 0 < crs f e) : ∃ s r : ℝ, 0 < s ∧ 0 < r ∧
      (y₀ * Complex.I + s * e : ℂ) = y₁ * Complex.I + r * f := by
  have h1 : 0 < y₀ - y₁ := sub_pos.mpr hy
  refine ⟨(y₀ - y₁) * f.re / crs f e, (y₀ - y₁) * e.re / crs f e, by positivity, by positivity, ?_⟩
  have h2 : crs f e = f.im * e.re - f.re * e.im := rfl
  have h3 : crs f e ≠ 0 := h.ne'
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re]
    ring
  · rw [Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im]
    field_simp
    rw [h2]; ring

namespace BWeb

/-- If every edge of a fan `i :: t'` is the label of an external edge, and the numbers agree, then the
external edges are the edges of this fan. -/
lemma ext_equiv (hθ : SmallAngle θ N) {b : ℕ} {j : Fin b → Fin N} {t : Fin b → List (Fin N)}
    (W : BWeb (vac θ N) j t) {i : Fin N} {t' : List (Fin N)} (hf : IsFan (vac θ N) i t')
    (h : ∀ k, ∃ d : W.Ext, W.lab d.1 = sides i t' k) (hc : Nat.card W.Ext ≤ t'.length) :
    ∃ e : Fin t'.length ≃ W.Ext, ∀ k, W.lab (e k).1 = sides i t' k := by
  classical
  choose d hd using h
  have hinj : Function.Injective d := by
    intro k k' h
    have h0 : sides i t' k = sides i t' k' := by rw [← hd k, ← hd k', h]
    have h1 : (i :: t')[k.1]'(by simp) = (i :: t')[k'.1]'(by simp) := congrArg Prod.fst h0
    rcases lt_trichotomy k.1 k'.1 with h2 | h2 | h2
    · have h3 := fan_re hθ hf k.1 k'.1 h2 (by simp)
      rw [h1] at h3; exact absurd h3 (lt_irrefl _)
    · exact Fin.ext h2
    · have h3 := fan_re hθ hf k'.1 k.1 h2 (by simp)
      rw [h1] at h3; exact absurd h3 (lt_irrefl _)
  exact ⟨Equiv.ofBijective d (hinj.bijective_of_nat_card_le (by rwa [Nat.card_fin])), hd⟩

variable {j : Fin 2 → Fin N} {t : Fin 2 → List (Fin N)}

lemma dir_eq {b : ℕ} {j : Fin b → Fin N} {t : Fin b → List (Fin N)} (W : BWeb (vac θ N) j t)
    {d : BDart W.V t} {x y : Fin N} (h : W.lab d = (x, y)) : W.dir d = vac θ N x - vac θ N y := by
  have h' : bLabel j t W.fan d = (x, y) := h
  rw [dir, bDir, h']

/-- The edges at the boundary go into the half-plane. -/
lemma boundary_step (hθ : SmallAngle θ N) {b : ℕ} {j : Fin b → Fin N} {t : Fin b → List (Fin N)}
    (W : BWeb (vac θ N) j t) (d : Σ a : Fin b, Fin (t a).length) {x y : Fin N}
    (h : W.lab (.inl d) = (x, y)) : Step x y := by
  refine (re_pos_iff hθ).mp ?_
  rw [← W.dir_eq h]
  exact (W.isFan d.1).edge_pos d.2.1 d.2.2

/-- The last edge at the first boundary vertex. -/
def lastDart (W : BWeb (vac θ N) j t) : Σ a : Fin 2, Fin (t a).length :=
  ⟨0, ⟨(t 0).length - 1, by have := List.length_pos_iff.mpr (W.ne_nil 0); omega⟩⟩

/-- The first edge at the second boundary vertex. -/
def firstDart (W : BWeb (vac θ N) j t) : Σ a : Fin 2, Fin (t a).length :=
  ⟨1, ⟨0, List.length_pos_iff.mpr (W.ne_nil 1)⟩⟩

lemma label_lastDart (W : BWeb (vac θ N) j t) :
    W.lab (.inl W.lastDart) = (last (j 0) (t 0).dropLast, j 1) := by
  have h1 := eq_dropLast_append (W.ne_nil 0) (W.chain 0 1 rfl)
  change sides (j 0) (t 0) _ = _
  have h2 : ∀ (l : List (Fin N)) (hl : l = (t 0).dropLast ++ [j 1]) (h : l.length - 1 < l.length),
      sides (j 0) l ⟨l.length - 1, h⟩ = (last (j 0) (t 0).dropLast, j 1) := by
    intro l hl h
    subst hl
    have h3 : ((t 0).dropLast ++ [j 1]).length - 1 = (t 0).dropLast.length := by simp
    simp only [h3]
    exact sides_last _ _ _ (by simp)
  exact h2 (t 0) h1 _

lemma label_firstDart (W : BWeb (vac θ N) j t) :
    W.lab (.inl W.firstDart) = (j 1, (t 1).head (W.ne_nil 1)) := by
  change sides (j 1) (t 1) _ = _
  refine Prod.ext rfl ?_
  exact List.getElem_zero _

/-- The ends of an internal edge are determined. -/
lemma Joins.ends {b : ℕ} {j : Fin b → Fin N} {t : Fin b → List (Fin N)} {W : BWeb (vac θ N) j t}
    {x : W.E} {d d' D D' : BDart W.V t} (h : W.Joins x d d') (h' : W.Joins x D D') :
    d = D ∨ d = D' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl (h1.symm.trans h3)
  · exact Or.inr (h1.symm.trans h4)
  · exact Or.inr (h1.symm.trans h4)
  · exact Or.inl (h1.symm.trans h3)

private lemma fin3_aux : ∀ S : Finset (Fin 3), S.card = 2 → ∃ s, s ∉ S ∧ s + 1 ∈ S ∧ s + 1 + 1 ∈ S := by
  decide

/-- The webs without interior vertex. -/
lemma taut_two_lower (hθ : SmallAngle θ N) (W : BWeb (vac θ N) j t) (hW : W.Taut) (hP : W.Planar)
    (hV : Fintype.card W.V = 0) : 2 * (j 1 : ℕ) < N ∧ IsEmpty W.V ∧ IsEmpty W.E ∧
      ∃ e : Fin (t 0 ++ t 1).length ≃ W.Ext, ∀ k, W.lab (e k).1 = sides (j 0) (t 0 ++ t 1) k := by
  unfold Taut at hW
  have h1 := W.card_ext
  rw [Fin.sum_univ_two] at h1
  have hE : Fintype.card W.E = 0 := by omega
  have hV' : IsEmpty W.V := Fintype.card_eq_zero_iff.mp hV
  have hE' : IsEmpty W.E := Fintype.card_eq_zero_iff.mp hE
  have hx : ∀ d : BDart W.V t, d ∉ Set.range (Sum.elim W.e₁ W.e₂) := by
    rintro d ⟨x | x, -⟩ <;> exact hE'.elim x
  have hchain := W.chain 0 1 rfl
  -- the vacuum in the middle is lower, because the picture has no crossings
  have hl : 2 * (j 1 : ℕ) < N := by
    by_contra hl
    have h2 := W.boundary_step hθ _ W.label_lastDart
    have h3 := W.boundary_step hθ _ W.label_firstDart
    have h5 := W.dir_eq W.label_firstDart
    have h6 := W.dir_eq W.label_lastDart
    obtain ⟨s, r, hs, hr, h7⟩ := rays_cross (W.y_anti (show (0 : Fin 2) < 1 by decide))
      ((re_pos_iff hθ).mpr h2) ((re_pos_iff hθ).mpr h3) (crs_upper h2 h3 hl)
    rw [← h5, ← h6] at h7
    have hne : (⟨.inl W.lastDart, hx _⟩ : W.Ext) ≠ ⟨.inl W.firstDart, hx _⟩ := by
      intro h
      have h8 : W.lastDart = W.firstDart := Sum.inl.inj (congrArg Subtype.val h)
      exact absurd (congrArg Sigma.fst h8) (show (0 : Fin 2) ≠ 1 by decide)
    have h9 := hP.disjoint (.inr ⟨.inl W.lastDart, hx _⟩) (.inr ⟨.inl W.firstDart, hx _⟩)
      fun h => hne (Sum.inr.inj h)
    exact Set.disjoint_left.mp h9 ⟨s, hs, rfl⟩ ⟨r, hr, h7⟩
  have hf : IsFan (vac θ N) (j 0) (t 0 ++ t 1) := by
    have := (isFan_glueFan hθ (W.isFan 0) hchain (W.isFan 1)).1
    rwa [glueFan_lower hl] at this
  refine ⟨hl, hV', hE', W.ext_equiv hθ hf ?_ (by rw [List.length_append]; omega)⟩
  rintro ⟨k, hk⟩
  by_cases h2 : k < (t 0).length
  · exact ⟨⟨.inl ⟨0, ⟨k, h2⟩⟩, hx _⟩, (sides_append_left _ _ _ k h2 hk).symm⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = (t 0).length + n := ⟨k - (t 0).length, by omega⟩
    have hn : n < (t 1).length := by rw [List.length_append] at hk; omega
    refine ⟨⟨.inl ⟨1, ⟨n, hn⟩⟩, hx _⟩, ?_⟩
    rw [sides_append_right _ _ _ n hn, hchain]
    rfl

/-- The webs with an interior vertex. -/
lemma taut_two_upper (hθ : SmallAngle θ N) (W : BWeb (vac θ N) j t) (hW : W.Taut)
    (hV : Fintype.card W.V = 1) : ¬ 2 * (j 1 : ℕ) < N ∧
      (∃ e : Fin ((t 0).dropLast ++ t 1).length ≃ W.Ext,
        ∀ k, W.lab (e k).1 = sides (j 0) ((t 0).dropLast ++ t 1) k) ∧
      ∃ (v : W.V) (x₁ x₂ : W.E) (s : Fin 3), (∀ w, w = v) ∧ x₁ ≠ x₂ ∧ (∀ x, x = x₁ ∨ x = x₂) ∧
        W.Joins x₁ (.inl W.lastDart) (.inr (v, s + 1 + 1)) ∧
        W.Joins x₂ (.inl W.firstDart) (.inr (v, s + 1)) ∧
        W.fan v s = last (j 0) (t 0).dropLast ∧ W.fan v (s + 1) = (t 1).head (W.ne_nil 1) ∧
        W.fan v (s + 1 + 1) = j 1 := by
  classical
  have hW' := hW
  unfold Taut at hW'
  have h1 := W.card_ext
  rw [Fin.sum_univ_two] at h1
  have hE : Fintype.card W.E = 2 := by omega
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hV
  have hchain := W.chain 0 1 rfl
  -- every internal edge joins the interior vertex and a boundary vertex
  have h2 : ∀ x : W.E, ∃ (d : Σ a : Fin 2, Fin (t a).length) (s : Fin 3),
      W.Joins x (.inl d) (.inr (v, s)) := by
    intro x
    have h3 : W.Joins x (W.e₁ x) (W.e₂ x) := Or.inl ⟨rfl, rfl⟩
    rcases h4 : W.e₁ x with d | ⟨w, s⟩ <;> rcases h5 : W.e₂ x with d' | ⟨w', s'⟩ <;>
      rw [h4, h5] at h3
    · exact absurd h3 Joins.not_boundary
    · rw [hv w'] at h3; exact ⟨d, s', h3⟩
    · rw [hv w] at h3; exact ⟨d', s, h3.symm⟩
    · rw [hv w, hv w'] at h3; exact absurd rfl h3.base_ne
  choose β σ hβ using h2
  have hσ : Function.Injective σ := fun x x' h => by
    have h3 := (hβ x).symm
    rw [h] at h3
    exact h3.unique (hβ x').symm
  obtain ⟨s, hs0, hs1, hs2⟩ := fin3_aux (Finset.univ.image σ) (by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, hE])
  obtain ⟨x₂, -, hx₂⟩ := Finset.mem_image.mp hs1
  obtain ⟨x₁, -, hx₁⟩ := Finset.mem_image.mp hs2
  have h12 : x₁ ≠ x₂ := by
    rintro rfl
    have h3 := hx₁.symm.trans hx₂
    revert h3
    fin_cases s <;> decide
  have hall : ∀ x, x = x₁ ∨ x = x₂ := by
    intro x
    by_contra h
    push Not at h
    have h3 : ({x, x₁, x₂} : Finset W.E).card ≤ 2 := (Finset.card_le_univ _).trans hE.le
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair h12] at h3
    omega
  have hJ₁ := hβ x₁
  have hJ₂ := hβ x₂
  rw [hx₁] at hJ₁
  rw [hx₂] at hJ₂
  -- the labels
  have hs3 : s + 1 + 1 + 1 = s := by fin_cases s <;> rfl
  have hl₁ : W.lab (.inl (β x₁)) = (W.fan v s, W.fan v (s + 1 + 1)) := by
    have h3 := hJ₁.symm.label
    rw [h3]
    change (W.fan v (s + 1 + 1 + 1), W.fan v (s + 1 + 1)) = _
    rw [hs3]
  have hl₂ : W.lab (.inl (β x₂)) = (W.fan v (s + 1 + 1), W.fan v (s + 1)) := hJ₂.symm.label
  have hext : (.inr (v, s) : BDart W.V t) ∉ Set.range (Sum.elim W.e₁ W.e₂) := by
    intro h
    obtain ⟨x, d', h3⟩ := W.exists_joins _ h
    apply hs0
    rcases h3.ends (hβ x) with h4 | h4
    · cases h4
    · have h5 := (Prod.mk.inj (Sum.inr.inj h4)).2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h5.symm⟩
  have hcyc : IsCyclicFan (vac θ N) (W.fan v s) (W.fan v (s + 1)) (W.fan v (s + 1 + 1)) := by
    fin_cases s
    · exact W.cyclic v
    · exact (W.cyclic v).rotate
    · exact (W.cyclic v).rotate.rotate
  -- the two edges start at different boundary vertices
  have hne : (β x₁).1 ≠ (β x₂).1 := by
    intro h
    obtain ⟨r₁, hr₁, h3⟩ := hJ₁.pos
    obtain ⟨r₂, hr₂, h4⟩ := hJ₂.pos
    have h5 : W.base (.inl (β x₁)) = W.base (.inl (β x₂)) := by
      change (W.y (β x₁).1 : ℂ) * Complex.I = W.y (β x₂).1 * Complex.I
      rw [h]
    have h6 : (r₁ : ℂ) * W.dir (.inl (β x₁)) = r₂ * W.dir (.inl (β x₂)) := by
      have h7 := h3.symm.trans h4
      rw [h5] at h7
      exact add_left_cancel h7
    rw [W.dir_eq hl₁, W.dir_eq hl₂] at h6
    have h9 := crs_pos_iff.mp hcyc.h₂
    have h11 := congrArg (crs (vac θ N (W.fan v (s + 1 + 1)) - vac θ N (W.fan v (s + 1)))) h6
    rw [crs_smul, crs_smul, crs_self, mul_zero] at h11
    rw [← crs_neg_neg, neg_sub, neg_sub] at h9
    exact absurd h11 (mul_pos hr₁ h9).ne'
  obtain ⟨h3, h4, h5, h6⟩ : (β x₁).1 < (β x₂).1 ∧ (β x₂).2.1 = 0 ∧
      (β x₁).2.1 + 1 = (t (β x₁).1).length ∧ j (β x₂).1 = last (j (β x₁).1) (t (β x₁).1) := by
    rcases W.right_left hθ (β x₂) (β x₁) (by
      have h3 := congrArg Prod.snd hl₁
      have h4 := congrArg Prod.fst hl₂
      exact h3.trans h4.symm) with h | h
    · exact absurd h.1 hne
    · exact h
  have hd₁ : β x₁ = W.lastDart := by
    generalize β x₁ = d at *
    obtain ⟨a, n⟩ := d
    have h7 : a = 0 := by
      have h8 : a.1 < (β x₂).1.1 := h3
      have := (β x₂).1.2
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
    subst h7
    have h8 : n.1 + 1 = (t 0).length := h5
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change n.1 = (t 0).length - 1; omega)))
  have hd₂ : β x₂ = W.firstDart := by
    generalize β x₂ = d at *
    obtain ⟨a, n⟩ := d
    have h7 : a = 1 := by
      have h8 : (β x₁).1.1 < a.1 := h3
      exact Fin.ext (by simp only [Fin.val_one]; omega)
    subst h7
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h4))
  rw [hd₁] at hJ₁ hl₁
  rw [hd₂] at hJ₂ hl₂
  have ha : W.fan v s = last (j 0) (t 0).dropLast :=
    congrArg Prod.fst (hl₁.symm.trans W.label_lastDart)
  have hm : W.fan v (s + 1 + 1) = j 1 := congrArg Prod.snd (hl₁.symm.trans W.label_lastDart)
  have hd : W.fan v (s + 1) = (t 1).head (W.ne_nil 1) :=
    congrArg Prod.snd (hl₂.symm.trans W.label_firstDart)
  -- the vacuum in the middle is upper
  have hup : ¬ 2 * (j 1 : ℕ) < N := by
    have h7 := W.boundary_step hθ _ hl₁
    have h7' := W.boundary_step hθ _ hl₂
    have h8 := cyclic_iff.mp hcyc
    rw [← hm]
    unfold Step at h7 h7'
    omega
  have hf : IsFan (vac θ N) (j 0) ((t 0).dropLast ++ t 1) := by
    have := (isFan_glueFan hθ (W.isFan 0) hchain (W.isFan 1)).1
    rwa [glueFan_upper hup _ (W.ne_nil 1)] at this
  have hlen := List.length_pos_iff.mpr (W.ne_nil 0)
  -- the other boundary darts are external
  have hbd : ∀ d : Σ a : Fin 2, Fin (t a).length, d ≠ W.lastDart → d ≠ W.firstDart →
      (.inl d : BDart W.V t) ∉ Set.range (Sum.elim W.e₁ W.e₂) := by
    intro d h7 h8 h
    obtain ⟨x, d', h9⟩ := W.exists_joins _ h
    rcases hall x with rfl | rfl
    · rcases h9.ends hJ₁ with h10 | h10
      · exact h7 (Sum.inl.inj h10)
      · cases h10
    · rcases h9.ends hJ₂ with h10 | h10
      · exact h8 (Sum.inl.inj h10)
      · cases h10
  refine ⟨hup, W.ext_equiv hθ hf ?_ (by
      rw [List.length_append, List.length_dropLast]; omega),
    v, x₁, x₂, s, hv, h12, hall, hJ₁, hJ₂, ha, hd, hm⟩
  rintro ⟨k, hk⟩
  by_cases h7 : k < (t 0).dropLast.length
  · have h8 : k < (t 0).length - 1 := by rwa [List.length_dropLast] at h7
    refine ⟨⟨.inl ⟨0, ⟨k, by omega⟩⟩, hbd _ ?_ ?_⟩, ?_⟩
    · intro h
      have h9 := Fin.val_eq_of_eq (eq_of_heq (Sigma.mk.inj h).2)
      simp only at h9; omega
    · intro h
      exact absurd (congrArg Sigma.fst h) (show (0 : Fin 2) ≠ 1 by decide)
    · rw [sides_append_left _ _ _ k h7, sides_dropLast _ _ k h7]
      rfl
  · obtain ⟨n, rfl⟩ : ∃ n, k = (t 0).dropLast.length + n := ⟨k - (t 0).dropLast.length, by omega⟩
    have hn : n < (t 1).length := by rw [List.length_append] at hk; omega
    rw [sides_append_right _ _ _ n hn]
    rcases n with _ | n
    · refine ⟨⟨.inr (v, s), hext⟩, ?_⟩
      change (W.fan v s, W.fan v (s + 1)) = _
      rw [ha, hd]
      exact Prod.ext rfl (List.getElem_zero _).symm
    · refine ⟨⟨.inl ⟨1, ⟨n + 1, hn⟩⟩, hbd _ ?_ ?_⟩, ?_⟩
      · intro h
        exact absurd (congrArg Sigma.fst h) (show (1 : Fin 2) ≠ 0 by decide)
      · intro h
        have h9 := Fin.val_eq_of_eq (eq_of_heq (Sigma.mk.inj h).2)
        simp only at h9; omega
      · rfl

/-- **The taut webs with two boundary vertices**, for the vacua on the circle.  Let `W` be a planar taut
half-plane web with two boundary vertices, which have the half-plane fans `j 0 :: t 0` and `j 1 :: t 1` (all
interior vertices have cyclic fans of three vacua).  Then

* `j 0 :: glueFan (j 1) (t 0) (t 1)` is a half-plane fan and it is the fan at infinity: the external edges of
  `W` are the edges of this fan;
* if `j 1`, the vacuum between the boundary vertices, is a lower vacuum, there is no interior vertex and no
  internal edge;
* if `j 1` is an upper vacuum, there is exactly one interior vertex `v`, and there are exactly two internal
  edges: `x₁` joins the last edge at the first boundary vertex to `v`, `x₂` joins the first edge at the second
  boundary vertex to `v`; the cyclic fan at `v` consists of the last vacuum but one of the first fan, of the
  second vacuum of the second fan, and of `j 1`. -/
theorem taut_two (hθ : SmallAngle θ N) (W : BWeb (vac θ N) j t) (hW : W.Taut) (hP : W.Planar) :
    IsFan (vac θ N) (j 0) (glueFan (j 1) (t 0) (t 1)) ∧
    (∃ e : Fin (glueFan (j 1) (t 0) (t 1)).length ≃ W.Ext,
      ∀ k, W.lab (e k).1 = sides (j 0) (glueFan (j 1) (t 0) (t 1)) k) ∧
    ((2 * (j 1 : ℕ) < N ∧ IsEmpty W.V ∧ IsEmpty W.E) ∨
      (¬ 2 * (j 1 : ℕ) < N ∧
        ∃ (v : W.V) (x₁ x₂ : W.E) (s : Fin 3), (∀ w, w = v) ∧ x₁ ≠ x₂ ∧ (∀ x, x = x₁ ∨ x = x₂) ∧
          W.Joins x₁ (.inl W.lastDart) (.inr (v, s + 1 + 1)) ∧
          W.Joins x₂ (.inl W.firstDart) (.inr (v, s + 1)) ∧
          W.fan v s = last (j 0) (t 0).dropLast ∧ W.fan v (s + 1) = (t 1).head (W.ne_nil 1) ∧
          W.fan v (s + 1 + 1) = j 1)) := by
  refine ⟨(isFan_glueFan hθ (W.isFan 0) (W.chain 0 1 rfl) (W.isFan 1)).1, ?_⟩
  have h1 : Fintype.card W.V = 0 ∨ Fintype.card W.V = 1 := by
    have h1 := W.card_ext
    have h2 := W.sum_length_le hθ
    have h3 := hW
    unfold Taut at h3
    rw [Fin.sum_univ_two] at h1 h2
    omega
  rcases h1 with h1 | h1
  · obtain ⟨h2, h3, h4, h5⟩ := W.taut_two_lower hθ hW hP h1
    rw [glueFan_lower h2]
    exact ⟨h5, Or.inl ⟨h2, h3, h4⟩⟩
  · obtain ⟨h2, h3, h4⟩ := W.taut_two_upper hθ hW h1
    rw [glueFan_upper h2 _ (W.ne_nil 1)]
    exact ⟨h3, Or.inr ⟨h2, h4⟩⟩

end BWeb

end Thimbles.Model
