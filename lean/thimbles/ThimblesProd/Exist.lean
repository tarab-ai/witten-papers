-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Two

/-!
# Every product occurs: planar taut webs with two boundary vertices

* `directWeb`: the web without interior vertex (GMW Figure 31(a)), for arbitrary weights, if the
  concatenation of the two fans is a half-plane fan.
* `cupWeb`: the web with one interior vertex (GMW Figure 31(c)), for arbitrary weights, if the last edge of
  the first fan and the first edge of the second fan meet.
* `product_web_iff`: for the vacua on the circle there is a planar taut web with the fans `i :: t₁` and
  `j :: t₂` at the boundary and `i :: t'` at infinity if and only if `t' = glueFan j t₁ t₂`.
-/

namespace Thimbles.Model

section
variable {𝕍 : Type} {z : 𝕍 → ℂ}

/-- No boundary vertex lies on an edge. -/
lemma BWeb.boundary_free {b : ℕ} {j : Fin b → 𝕍} {t : Fin b → List 𝕍} (W : BWeb z j t)
    (x : W.E ⊕ W.Ext) (a : Fin b) : (W.y a * Complex.I : ℂ) ∉ W.edgeSet x := by
  have h0 : (W.y a * Complex.I : ℂ).re = 0 := by simp
  have hb : ∀ d : BDart W.V t, 0 ≤ (W.base d).re := by
    rintro (⟨a, n⟩ | ⟨v, s⟩)
    · change 0 ≤ (W.y a * Complex.I : ℂ).re; simp
    · exact (W.pos_re v).le
  rcases x with x | d
  · rintro ⟨s, h1, h2, h3⟩
    obtain ⟨r, hr, h4⟩ := W.parallel x
    have h5 := congrArg Complex.re h3
    rw [h0, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re] at h5
    have h6 := hb (W.e₁ x)
    have h7 := hb (W.e₂ x)
    have h8 : (W.base (W.e₁ x)).re = 0 := by nlinarith
    have h9 : (W.base (W.e₂ x)).re = 0 := by nlinarith
    rcases h10 : W.e₁ x with ⟨a, n⟩ | ⟨v, s⟩
    · have h11 : 0 < (W.dir (W.e₁ x)).re := by
        rw [h10]; exact (W.isFan a).edge_pos n.1 n.2
      have h12 := congrArg Complex.re h4
      rw [Complex.add_re, Complex.re_ofReal_mul] at h12
      have h13 := mul_pos hr h11
      change (W.base (W.e₂ x)).re = (W.base (W.e₁ x)).re + _ at h12
      linarith
    · rw [h10] at h8
      exact absurd h8 (W.pos_re v).ne'
  · rintro ⟨s, h1, h3⟩
    have h5 := congrArg Complex.re h3
    rw [h0, Complex.add_re, Complex.re_ofReal_mul] at h5
    have h6 := hb d.1
    have h7 := mul_pos h1 (W.external d.1 d.2)
    linarith

/-- Two edges of a half-plane fan are not parallel. -/
lemma IsFan.crs_ne {i : 𝕍} {t : List 𝕍} (h : IsFan z i t) (k l : ℕ) (hk : k < t.length)
    (hl : l < t.length) (hkl : k ≠ l) : crs (edgeOf z i t k hk) (edgeOf z i t l hl) ≠ 0 := by
  rcases Nat.lt_or_gt_of_ne hkl with h1 | h1
  · exact (crs_pos_iff.mp (h.edge_clockwise k l h1 hl)).ne'
  · rw [crs_swap]
    exact (neg_lt_zero.mpr (crs_pos_iff.mp (h.edge_clockwise l k h1 hk))).ne

/-- Two rays at one point, in different directions of a fan. -/
lemma IsFan.rays_ne {i : 𝕍} {t : List 𝕍} (h : IsFan z i t) (k l : ℕ) (hk : k < t.length)
    (hl : l < t.length) (hkl : k ≠ l) {P : ℂ} {s r : ℝ} (hr : 0 < r)
    (he : P + s * edgeOf z i t k hk = P + r * edgeOf z i t l hl) : False := by
  have h1 := congrArg (crs (edgeOf z i t k hk)) (add_left_cancel he)
  rw [crs_smul, crs_smul, crs_self, mul_zero] at h1
  rcases mul_eq_zero.mp h1.symm with h2 | h2
  · exact hr.ne' h2
  · exact h.crs_ne k l hk hl hkl h2

lemma edgeOf_eq_sides (i : 𝕍) (t : List 𝕍) (k : ℕ) (hk : k < t.length) :
    edgeOf z i t k hk = z (sides i t ⟨k, hk⟩).1 - z (sides i t ⟨k, hk⟩).2 := rfl

/-! ### The web without interior vertex -/

section direct
variable {i j : 𝕍} {t₁ t₂ : List 𝕍} (h₁ : IsFan z i t₁) (h₂ : IsFan z j t₂) (hl : last i t₁ = j)
  (n₁ : t₁ ≠ []) (n₂ : t₂ ≠ [])

/-- **The web of Figure 31(a)**: two boundary vertices, all edges go to infinity. -/
noncomputable def directWeb : BWeb z ![i, j] ![t₁, t₂] where
  V := Empty
  E := Empty
  y := ![1, 0]
  pos v := v.elim
  fan v := v.elim
  e₁ x := x.elim
  e₂ x := x.elim
  y_anti := by
    intro a a' h
    fin_cases a <;> fin_cases a' <;> simp at h ⊢
  isFan a := by
    fin_cases a
    · exact h₁
    · exact h₂
  ne_nil a := by
    fin_cases a
    · exact n₁
    · exact n₂
  chain a a' h := by
    fin_cases a <;> fin_cases a' <;> simp at h ⊢
    exact hl
  pos_re v := v.elim
  cyclic v := v.elim
  inj x := by rcases x with x | x <;> exact x.elim
  label x := x.elim
  parallel x := x.elim
  external d _ := by
    rcases d with ⟨a, k⟩ | ⟨v, -⟩
    · fin_cases a
      · exact h₁.edge_pos k.1 k.2
      · exact h₂.edge_pos k.1 k.2
    · exact v.elim

lemma directWeb_taut : (directWeb h₁ h₂ hl n₁ n₂).Taut := by
  have h1 : Fintype.card (directWeb h₁ h₂ hl n₁ n₂).V = 0 := Fintype.card_eq_zero (α := Empty)
  have h2 : Fintype.card (directWeb h₁ h₂ hl n₁ n₂).E = 0 := Fintype.card_eq_zero (α := Empty)
  rw [BWeb.Taut, h1, h2]; norm_num

include hl in
lemma directWeb_planar (h : IsFan z i (t₁ ++ t₂)) : (directWeb h₁ h₂ hl n₁ n₂).Planar where
  pos_injective v := v.elim
  vertex _ v := v.elim
  boundary := (directWeb h₁ h₂ hl n₁ n₂).boundary_free
  disjoint := by
    -- a ray at the first vertex and a ray at the second vertex
    have key : ∀ (k l : ℕ) (hk : k < t₁.length) (hl' : l < t₂.length) (s r : ℝ), 0 < s → 0 < r →
        (((1 : ℝ) : ℂ) * Complex.I + s * edgeOf z i t₁ k hk : ℂ) =
          ((0 : ℝ) : ℂ) * Complex.I + r * edgeOf z j t₂ l hl' → False := by
      intro k l hk hl' s r hs hr he
      have h3 := h.edge_clockwise k (t₁.length + l) (by omega) (by rw [List.length_append]; omega)
      have h4 : edgeOf z i (t₁ ++ t₂) k (by rw [List.length_append]; omega) = edgeOf z i t₁ k hk := by
        rw [edgeOf_eq_sides, edgeOf_eq_sides, sides_append_left _ _ _ k hk]
      have h5 : edgeOf z i (t₁ ++ t₂) (t₁.length + l) (by rw [List.length_append]; omega) =
          edgeOf z j t₂ l hl' := by
        rw [edgeOf_eq_sides, edgeOf_eq_sides, sides_append_right _ _ _ l hl', hl]
      rw [h4, h5, crs_pos_iff] at h3
      have h6 := congrArg (crs (edgeOf z i t₁ k hk)) he
      rw [crs_add, crs_add, crs_smul _ _ s, crs_smul _ _ r, crs_self, crs_mul_I, crs_mul_I] at h6
      have h7 := h₁.edge_pos k hk
      have h8 := mul_pos hr h3
      linarith
    rintro (x | ⟨d, hd⟩) (y | ⟨d', hd'⟩) hne
    · exact x.elim
    · exact x.elim
    · exact y.elim
    · refine Set.disjoint_left.mpr ?_
      rintro p ⟨s, hs, hp⟩ ⟨r, hr, hq⟩
      have he := hp.symm.trans hq
      have hne' : d ≠ d' := by
        rintro rfl; exact hne rfl
      rcases d with ⟨a, k⟩ | ⟨v, -⟩
      · rcases d' with ⟨a', k'⟩ | ⟨v, -⟩
        · fin_cases a <;> fin_cases a'
          · refine h₁.rays_ne k.1 k'.1 k.2 k'.2 ?_ hr he
            intro h; exact hne' (by rw [Fin.ext h])
          · exact key k.1 k'.1 k.2 k'.2 s r hs hr he
          · exact key k'.1 k.1 k'.2 k.2 r s hr hs he.symm
          · refine h₂.rays_ne k.1 k'.1 k.2 k'.2 ?_ hr he
            intro h; exact hne' (by rw [Fin.ext h])
        · exact v.elim
      · exact v.elim

end direct

/-! ### The web with one interior vertex -/

section cup
variable {i j d : 𝕍} {A B : List 𝕍}

/-- The heights of the two boundary vertices of `cupWeb`. -/
noncomputable def cupY (z : 𝕍 → ℂ) (a j d : 𝕍) : Fin 2 → ℝ :=
  ![-((z j - z d).re * (z a - z j).im), -((z a - z j).re * (z j - z d).im)]

/-- The interior vertex of `cupWeb`. -/
noncomputable def cupPos (z : 𝕍 → ℂ) (a j d : 𝕍) : ℂ :=
  (((z a - z j).re * (z j - z d).re : ℝ) : ℂ)

lemma cupPos_eq₀ (a j d : 𝕍) :
    cupPos z a j d = cupY z a j d 0 * Complex.I + (z j - z d).re * (z a - z j) := by
  refine Complex.ext ?_ ?_
  · rw [cupPos, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.I_re]
    ring
  · rw [cupPos, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_im,
      Complex.I_im]
    change 0 = -((z j - z d).re * (z a - z j).im) * 1 + _
    ring

lemma cupPos_eq₁ (a j d : 𝕍) :
    cupPos z a j d = cupY z a j d 1 * Complex.I + (z a - z j).re * (z j - z d) := by
  refine Complex.ext ?_ ?_
  · rw [cupPos, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.I_re]
    ring
  · rw [cupPos, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_im,
      Complex.I_im]
    change 0 = -((z a - z j).re * (z j - z d).im) * 1 + _
    ring

lemma cupY_sub (a j d : 𝕍) : cupY z a j d 0 - cupY z a j d 1 = crs (z j - z d) (z a - z j) := by
  change -((z j - z d).re * (z a - z j).im) - -((z a - z j).re * (z j - z d).im) = _
  rw [crs]; ring

variable (h₁ : IsFan z i (A ++ [j])) (h₂ : IsFan z j (d :: B))
  (hc : Clockwise (z j - z d) (z (last i A) - z j))

lemma edgeOf_last : edgeOf z i (A ++ [j]) A.length (by simp) = z (last i A) - z j := by
  rw [edgeOf_eq_sides, sides_last]

include h₁ in
lemma cup_pos₀ : 0 < (z (last i A) - z j).re := by
  rw [← edgeOf_last]; exact h₁.edge_pos _ _

include h₂ in
lemma cup_pos₁ : 0 < (z j - z d).re := h₂.edge_pos 0 (by simp)

/-- **The web of Figure 31(c)**: the last edge at the first boundary vertex and the first edge at the second
boundary vertex meet in an interior vertex, from which one edge goes to infinity. -/
noncomputable def cupWeb : BWeb z ![i, j] ![A ++ [j], d :: B] where
  V := Unit
  E := Bool
  y := cupY z (last i A) j d
  pos _ := cupPos z (last i A) j d
  fan _ := ![last i A, d, j]
  e₁ x := match x with
    | false => .inl ⟨0, ⟨A.length, (by simp : A.length < (A ++ [j]).length)⟩⟩
    | true => .inl ⟨1, ⟨0, (by simp : 0 < (d :: B).length)⟩⟩
  e₂ x := match x with
    | false => .inr ((), 2)
    | true => .inr ((), 1)
  y_anti := by
    intro a a' h
    have h3 := cupY_sub (z := z) (last i A) j d
    have h4 := crs_pos_iff.mp hc
    fin_cases a <;> fin_cases a' <;> simp at h ⊢
    linarith
  isFan a := by
    fin_cases a
    · exact h₁
    · exact h₂
  ne_nil a := by
    fin_cases a
    · exact List.append_ne_nil_of_right_ne_nil _ (by simp)
    · exact List.cons_ne_nil _ _
  chain a a' h := by
    fin_cases a <;> fin_cases a' <;> simp at h ⊢
    exact last_append _ _ _
  pos_re _ := by
    rw [cupPos, Complex.ofReal_re]
    exact mul_pos (cup_pos₀ h₁) (cup_pos₁ h₂)
  cyclic _ := by
    have h3 : Clockwise (z d - z j) (z j - z (last i A)) := by
      rw [crs_pos_iff, ← crs_neg_neg, neg_sub, neg_sub]; exact crs_pos_iff.mp hc
    exact (cyclic_of_clockwise h3).rotate.rotate
  inj := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rintro (x | x) (y | y) h <;> cases x <;> cases y
    · rfl
    · exact absurd (congrArg Sigma.fst (Sum.inl.inj h)) h01
    · exact absurd (congrArg Sigma.fst (Sum.inl.inj h)) h01.symm
    · rfl
    all_goals first | rfl | (exfalso; simp at h)
  label x := by
    cases x
    · change (j, last i A) = (sides i (A ++ [j]) ⟨A.length, _⟩).swap
      rw [sides_last]; rfl
    · rfl
  parallel x := by
    cases x
    · refine ⟨(z j - z d).re, cup_pos₁ h₂, ?_⟩
      have h3 := cupPos_eq₀ (z := z) (last i A) j d
      rw [← edgeOf_last] at h3
      exact h3
    · exact ⟨(z (last i A) - z j).re, cup_pos₀ h₁, cupPos_eq₁ (z := z) (last i A) j d⟩
  external x hx := by
    rcases x with ⟨a, k⟩ | ⟨⟨⟩, s⟩
    · fin_cases a
      · exact h₁.edge_pos k.1 k.2
      · exact h₂.edge_pos k.1 k.2
    · fin_cases s
      · change 0 < (z (last i A) - z d).re
        have h3 := cup_pos₀ h₁
        have h4 := cup_pos₁ h₂
        rw [Complex.sub_re] at *
        linarith
      · exact absurd ⟨.inr true, rfl⟩ hx
      · exact absurd ⟨.inr false, rfl⟩ hx

lemma cupWeb_taut : (cupWeb h₁ h₂ hc).Taut := by
  have h1 : Fintype.card (cupWeb h₁ h₂ hc).V = 1 := Fintype.card_unit
  have h2 : Fintype.card (cupWeb h₁ h₂ hc).E = 2 := Fintype.card_bool
  rw [BWeb.Taut, h1, h2]; norm_num

/-- The five kinds of edges of `cupWeb`. -/
private lemma cup_edges (x : (cupWeb h₁ h₂ hc).E ⊕ (cupWeb h₁ h₂ hc).Ext) (p : ℂ)
    (hp : p ∈ (cupWeb h₁ h₂ hc).edgeSet x) :
    (x = .inl false ∧ ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      p = cupY z (last i A) j d 0 * Complex.I + s * ((z j - z d).re * (z (last i A) - z j))) ∨
    (x = .inl true ∧ ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      p = cupY z (last i A) j d 1 * Complex.I + s * ((z (last i A) - z j).re * (z j - z d))) ∨
    (∃ D, x = .inr D ∧ D.1 = .inr ((), 0) ∧ ∃ s : ℝ, 0 < s ∧
      p = cupPos z (last i A) j d + s * (z (last i A) - z d)) ∨
    (∃ (k : ℕ) (hk : k < (A ++ [j]).length), k < A.length ∧ ∃ D, x = .inr D ∧
      D.1 = .inl ⟨0, ⟨k, hk⟩⟩ ∧ ∃ s : ℝ, 0 < s ∧
      p = cupY z (last i A) j d 0 * Complex.I + s * edgeOf z i (A ++ [j]) k hk) ∨
    (∃ (k : ℕ) (hk : k < (d :: B).length), 0 < k ∧ ∃ D, x = .inr D ∧
      D.1 = .inl ⟨1, ⟨k, hk⟩⟩ ∧ ∃ s : ℝ, 0 < s ∧
      p = cupY z (last i A) j d 1 * Complex.I + s * edgeOf z j (d :: B) k hk) := by
  rcases x with x | ⟨D, hD⟩
  · cases x
    · left
      obtain ⟨s, h3, h4, h5⟩ := hp
      refine ⟨rfl, s, h3, h4, h5.trans ?_⟩
      change cupY z (last i A) j d 0 * Complex.I + s * (cupPos z (last i A) j d -
        cupY z (last i A) j d 0 * Complex.I) = _
      rw [cupPos_eq₀, add_sub_cancel_left]
    · right; left
      obtain ⟨s, h3, h4, h5⟩ := hp
      refine ⟨rfl, s, h3, h4, h5.trans ?_⟩
      change cupY z (last i A) j d 1 * Complex.I + s * (cupPos z (last i A) j d -
        cupY z (last i A) j d 1 * Complex.I) = _
      rw [cupPos_eq₁, add_sub_cancel_left]
  · right; right
    obtain ⟨s, h3, h4⟩ := hp
    rcases D with ⟨a, k⟩ | ⟨⟨⟩, r⟩
    · right
      fin_cases a
      · left
        obtain ⟨k, hk⟩ := k
        have hk' : k < (A ++ [j]).length := hk
        refine ⟨k, hk', ?_, _, rfl, rfl, s, h3, h4⟩
        by_contra h5
        have h6 : k = A.length := by rw [List.length_append, List.length_singleton] at hk'; omega
        subst h6
        exact hD ⟨.inl false, rfl⟩
      · right
        obtain ⟨k, hk⟩ := k
        refine ⟨k, hk, ?_, _, rfl, rfl, s, h3, h4⟩
        by_contra h5
        have h6 : k = 0 := by omega
        subst h6
        exact hD ⟨.inl true, rfl⟩
    · left
      fin_cases r
      · exact ⟨_, rfl, rfl, s, h3, h4⟩
      · exact absurd ⟨.inr true, rfl⟩ hD
      · exact absurd ⟨.inr false, rfl⟩ hD

/-- **The picture has no crossings.** -/
theorem cupWeb_planar (h : IsFan z i (A ++ d :: B)) : (cupWeb h₁ h₂ hc).Planar := by
  set e := z (last i A) - z j with he
  set f := z j - z d with hf
  have hef : z (last i A) - z d = e + f := by rw [he, hf]; ring
  have he0 : 0 < e.re := cup_pos₀ h₁
  have hf0 : 0 < f.re := cup_pos₁ h₂
  have hδ : 0 < crs f e := crs_pos_iff.mp hc
  have hy : cupY z (last i A) j d 0 = cupY z (last i A) j d 1 + crs f e := by
    have := cupY_sub (z := z) (last i A) j d
    linarith
  have hv0 := cupPos_eq₀ (z := z) (last i A) j d
  have hv1 := cupPos_eq₁ (z := z) (last i A) j d
  rw [← he, ← hf] at hv0 hv1
  -- the area forms
  have hE : ∀ k (hk : k < (A ++ [j]).length), k < A.length → 0 < crs (edgeOf z i (A ++ [j]) k hk) e := by
    intro k hk hk'
    have h3 := h₁.edge_clockwise k A.length hk' (by simp)
    rwa [edgeOf_last, crs_pos_iff] at h3
  have hF : ∀ k (hk : k < (d :: B).length), 0 < k → 0 < crs f (edgeOf z j (d :: B) k hk) := by
    intro k hk hk'
    exact crs_pos_iff.mp (h₂.edge_clockwise 0 k hk' hk)
  have hJ0 : ∀ k (hk : k < (A ++ [j]).length) (hk' : k < A.length),
      edgeOf z i (A ++ d :: B) k (by rw [List.length_append]; omega) = edgeOf z i (A ++ [j]) k hk := by
    intro k hk hk'
    rw [edgeOf_eq_sides, edgeOf_eq_sides, sides_append_left _ _ _ k hk', sides_append_left _ _ _ k hk']
  have hJ1 : edgeOf z i (A ++ d :: B) A.length (by simp) = e + f := by
    rw [← hef, edgeOf_eq_sides]
    have := sides_append_right i A (d :: B) 0 (by simp) (by simp)
    exact congrArg (fun p : 𝕍 × 𝕍 => z p.1 - z p.2) this
  have hJ2 : ∀ k (hk : k < (d :: B).length), 0 < k →
      edgeOf z i (A ++ d :: B) (A.length + k) (by rw [List.length_append]; omega) =
        edgeOf z j (d :: B) k hk := by
    intro k hk hk'
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [edgeOf_eq_sides, sides_append_right i A (d :: B) (k + 1) hk]
    rfl
  have hE3 : ∀ k (hk : k < (A ++ [j]).length), k < A.length →
      0 < crs (edgeOf z i (A ++ [j]) k hk) (e + f) := by
    intro k hk hk'
    rw [← hJ0 k hk hk', ← hJ1]
    exact crs_pos_iff.mp (h.edge_clockwise _ _ hk' _)
  have hF3 : ∀ k (hk : k < (d :: B).length), 0 < k → 0 < crs (e + f) (edgeOf z j (d :: B) k hk) := by
    intro k hk hk'
    rw [← hJ2 k hk hk', ← hJ1]
    exact crs_pos_iff.mp (h.edge_clockwise _ _ (by omega) _)
  have hEF : ∀ k (hk : k < (A ++ [j]).length) l (hl : l < (d :: B).length), k < A.length → 0 < l →
      0 < crs (edgeOf z i (A ++ [j]) k hk) (edgeOf z j (d :: B) l hl) := by
    intro k hk l hl hk' hl'
    rw [← hJ0 k hk hk', ← hJ2 l hl hl']
    exact crs_pos_iff.mp (h.edge_clockwise _ _ (by omega) _)
  have hve : cupPos z (last i A) j d = ((e.re * f.re : ℝ) : ℂ) := rfl
  -- the ten pairs of kinds of edges
  have g1 : ∀ p (s r : ℝ), 0 < s → s < 1 → 0 < r → s < 1 → r < 1 →
      p = cupY z (last i A) j d 0 * Complex.I + s * (f.re * e) →
      p = cupY z (last i A) j d 1 * Complex.I + r * (e.re * f) → False := by
    intro p s r hs _ hr hs1 hr1 hp hq
    have h3 := hp.symm.trans hq
    have h4 := congrArg Complex.re h3
    have h5 := congrArg (crs f) h3
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add] at h4
    simp only [crs_add, crs_smul, crs_self, crs_I, mul_zero, hy] at h5
    have h6 : s = r := by
      have h7 : (s - r) * (f.re * e.re) = 0 := by linarith
      rcases mul_eq_zero.mp h7 with h8 | h8
      · linarith
      · exact absurd h8 (mul_pos hf0 he0).ne'
    have h7 : (s - 1) * (f.re * crs f e) = 0 := by linarith
    rcases mul_eq_zero.mp h7 with h8 | h8
    · linarith
    · exact absurd h8 (mul_pos hf0 hδ).ne'
  have g2 : ∀ p (s r : ℝ), s < 1 → 0 < r →
      p = cupY z (last i A) j d 0 * Complex.I + s * (f.re * e) →
      p = cupPos z (last i A) j d + r * (e + f) → False := by
    intro p s r hs1 hr hp hq
    have h4 := congrArg Complex.re (hp.symm.trans hq)
    rw [hve] at h4
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re, mul_zero,
      zero_add] at h4
    have := mul_pos hr (add_pos he0 hf0)
    have := mul_pos (sub_pos.mpr hs1) (mul_pos hf0 he0)
    linarith
  have g3 : ∀ p (s r : ℝ), s < 1 → 0 < r →
      p = cupY z (last i A) j d 1 * Complex.I + s * (e.re * f) →
      p = cupPos z (last i A) j d + r * (e + f) → False := by
    intro p s r hs1 hr hp hq
    have h4 := congrArg Complex.re (hp.symm.trans hq)
    rw [hve] at h4
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re, mul_zero,
      zero_add] at h4
    have := mul_pos hr (add_pos he0 hf0)
    have := mul_pos (sub_pos.mpr hs1) (mul_pos he0 hf0)
    linarith
  have g4 : ∀ p (s r : ℝ) k hk, k < A.length → 0 < s →
      p = cupY z (last i A) j d 0 * Complex.I + s * (f.re * e) →
      p = cupY z (last i A) j d 0 * Complex.I + r * edgeOf z i (A ++ [j]) k hk → False := by
    intro p s r k hk hk' hs hp hq
    have h5 := congrArg (crs (edgeOf z i (A ++ [j]) k hk)) (hp.symm.trans hq)
    simp only [crs_add, crs_smul, crs_self, mul_zero, add_right_inj] at h5
    exact absurd h5 (mul_pos hs (mul_pos hf0 (hE k hk hk'))).ne'
  have g5 : ∀ p (s r : ℝ) k hk, k < A.length → 0 < s → s < 1 →
      p = cupY z (last i A) j d 1 * Complex.I + s * (e.re * f) →
      p = cupY z (last i A) j d 0 * Complex.I + r * edgeOf z i (A ++ [j]) k hk → False := by
    intro p s r k hk hk' hs hs1 hp hq
    have h6 : (e.re * f : ℂ) = crs f e * Complex.I + f.re * e := by
      have h7 := hv0.symm.trans hv1
      rw [hy] at h7
      push_cast at h7
      linear_combination -h7
    have h5 := congrArg (crs (edgeOf z i (A ++ [j]) k hk)) (hp.symm.trans hq)
    rw [h6] at h5
    simp only [crs_add, crs_smul, crs_self, mul_zero, crs_I, hy] at h5
    have h7 := h₁.edge_pos k hk
    have h8 := mul_pos hs (mul_pos hf0 (hE k hk hk'))
    have h9 := mul_pos (sub_pos.mpr hs1) (mul_pos hδ h7)
    linarith
  have g6 : ∀ p (s r : ℝ) k hk, k < A.length → 0 < s →
      p = cupPos z (last i A) j d + s * (e + f) →
      p = cupY z (last i A) j d 0 * Complex.I + r * edgeOf z i (A ++ [j]) k hk → False := by
    intro p s r k hk hk' hs hp hq
    rw [hv0] at hp
    have h5 := congrArg (crs (edgeOf z i (A ++ [j]) k hk)) (hp.symm.trans hq)
    rw [crs_add, crs_add, crs_smul _ _ s, crs_smul _ _ f.re, crs_add _ _ (r * _), crs_smul _ _ r,
      crs_self] at h5
    have h7 := mul_pos hs (hE3 k hk hk')
    have h8 := mul_pos hf0 (hE k hk hk')
    linarith
  have g7 : ∀ p (s r : ℝ) k hk, 0 < k → 0 < s → s < 1 →
      p = cupY z (last i A) j d 0 * Complex.I + s * (f.re * e) →
      p = cupY z (last i A) j d 1 * Complex.I + r * edgeOf z j (d :: B) k hk → False := by
    intro p s r k hk hk' hs hs1 hp hq
    have h6 : (f.re * e : ℂ) = e.re * f - crs f e * Complex.I := by
      have h7 := hv0.symm.trans hv1
      rw [hy] at h7
      push_cast at h7
      linear_combination h7
    have h5 := congrArg (crs (edgeOf z j (d :: B) k hk)) (hp.symm.trans hq)
    rw [h6] at h5
    simp only [crs_add, crs_sub, crs_smul, crs_self, mul_zero, crs_I, hy] at h5
    rw [crs_swap _ f] at h5
    have h7 := h₂.edge_pos k hk
    have h8 := mul_pos hs (mul_pos he0 (hF k hk hk'))
    have h9 := mul_pos (sub_pos.mpr hs1) (mul_pos hδ h7)
    linarith
  have g8 : ∀ p (s r : ℝ) k hk, 0 < k → 0 < r →
      p = cupY z (last i A) j d 1 * Complex.I + s * (e.re * f) →
      p = cupY z (last i A) j d 1 * Complex.I + r * edgeOf z j (d :: B) k hk → False := by
    intro p s r k hk hk' hr hp hq
    have h5 := congrArg (crs f) (hp.symm.trans hq)
    simp only [crs_add, crs_smul, crs_self, mul_zero, add_right_inj] at h5
    exact absurd h5.symm (mul_pos hr (hF k hk hk')).ne'
  have g9 : ∀ p (s r : ℝ) k hk, 0 < k → 0 < r →
      p = cupPos z (last i A) j d + s * (e + f) →
      p = cupY z (last i A) j d 1 * Complex.I + r * edgeOf z j (d :: B) k hk → False := by
    intro p s r k hk hk' hr hp hq
    rw [hv1] at hp
    have h5 := congrArg (crs (e + f)) (hp.symm.trans hq)
    rw [crs_add, crs_add, crs_smul _ _ s, crs_smul _ _ e.re, crs_self, crs_add _ _ (r * _),
      crs_smul _ _ r, crs_swap _ f, crs_add, crs_self] at h5
    have h7 := mul_pos hr (hF3 k hk hk')
    have h8 := mul_pos he0 hδ
    linarith
  have g10 : ∀ p (s r : ℝ) k hk l hl, k < A.length → 0 < l → 0 < r →
      p = cupY z (last i A) j d 0 * Complex.I + s * edgeOf z i (A ++ [j]) k hk →
      p = cupY z (last i A) j d 1 * Complex.I + r * edgeOf z j (d :: B) l hl → False := by
    intro p s r k hk l hl hk' hl' hr hp hq
    have h5 := congrArg (crs (edgeOf z i (A ++ [j]) k hk)) (hp.symm.trans hq)
    simp only [crs_add, crs_smul, crs_self, mul_zero, crs_I, hy] at h5
    have h7 := mul_pos hr (hEF k hk l hl hk' hl')
    have h8 := mul_pos hδ (h₁.edge_pos k hk)
    linarith
  refine ⟨fun _ _ _ => rfl, fun x y hxy => Set.disjoint_left.mpr fun p hp hq => ?_, fun x v hp => ?_,
    (cupWeb h₁ h₂ hc).boundary_free⟩
  · have hx := cup_edges h₁ h₂ hc x p hp
    have hy' := cup_edges h₁ h₂ hc y p hq
    rw [← he, ← hf, hef] at hx hy'
    rcases hx with ⟨hx, s, hs, hs1, hp⟩ | ⟨hx, s, hs, hs1, hp⟩ | ⟨D, hx, hD, s, hs, hp⟩ |
        ⟨k, hk, hk', D, hx, hD, s, hs, hp⟩ | ⟨k, hk, hk', D, hx, hD, s, hs, hp⟩ <;>
      rcases hy' with ⟨hy', r, hr, hr1, hq⟩ | ⟨hy', r, hr, hr1, hq⟩ | ⟨D', hy', hD', r, hr, hq⟩ |
        ⟨l, hl, hl', D', hy', hD', r, hr, hq⟩ | ⟨l, hl, hl', D', hy', hD', r, hr, hq⟩
    · exact hxy (hx.trans hy'.symm)
    · exact g1 p s r hs hs1 hr hs1 hr1 hp hq
    · exact g2 p s r hs1 hr hp hq
    · exact g4 p s r l hl hl' hs hp hq
    · exact g7 p s r l hl hl' hs hs1 hp hq
    · exact g1 p r s hr hr1 hs hr1 hs1 hq hp
    · exact hxy (hx.trans hy'.symm)
    · exact g3 p s r hs1 hr hp hq
    · exact g5 p s r l hl hl' hs hs1 hp hq
    · exact g8 p s r l hl hl' hr hp hq
    · exact g2 p r s hr1 hs hq hp
    · exact g3 p r s hr1 hs hq hp
    · exact hxy (hx.trans ((congrArg Sum.inr (Subtype.ext (hD.trans hD'.symm))).trans hy'.symm))
    · exact g6 p s r l hl hl' hs hp hq
    · exact g9 p s r l hl hl' hr hp hq
    · exact g4 p r s k hk hk' hr hq hp
    · exact g5 p r s k hk hk' hr hr1 hq hp
    · exact g6 p r s k hk hk' hr hq hp
    · refine h₁.rays_ne k l hk hl ?_ hr (hp.symm.trans hq)
      rintro rfl
      exact hxy (hx.trans ((congrArg Sum.inr (Subtype.ext (hD.trans hD'.symm))).trans hy'.symm))
    · exact g10 p s r k hk l hl hk' hl' hr hp hq
    · exact g7 p r s k hk hk' hr hr1 hq hp
    · exact g8 p r s k hk hk' hs hq hp
    · exact g9 p r s k hk hk' hs hq hp
    · exact g10 p r s l hl k hk hl' hk' hs hq hp
    · refine h₂.rays_ne k l hk hl ?_ hr (hp.symm.trans hq)
      rintro rfl
      exact hxy (hx.trans ((congrArg Sum.inr (Subtype.ext (hD.trans hD'.symm))).trans hy'.symm))
  · have hx := cup_edges h₁ h₂ hc x _ hp
    rw [← he, ← hf, hef] at hx
    change (_ ∧ ∃ s : ℝ, _ ∧ _ ∧ cupPos z (last i A) j d = _) ∨
      (_ ∧ ∃ s : ℝ, _ ∧ _ ∧ cupPos z (last i A) j d = _) ∨
      (∃ D, _ ∧ _ ∧ ∃ s : ℝ, _ ∧ cupPos z (last i A) j d = _) ∨
      (∃ k hk, _ ∧ ∃ D, _ ∧ _ ∧ ∃ s : ℝ, _ ∧ cupPos z (last i A) j d = _) ∨
      (∃ k hk, _ ∧ ∃ D, _ ∧ _ ∧ ∃ s : ℝ, _ ∧ cupPos z (last i A) j d = _) at hx
    rcases hx with ⟨-, s, hs, hs1, hp⟩ | ⟨-, s, hs, hs1, hp⟩ | ⟨D, -, -, s, hs, hp⟩ |
        ⟨k, hk, hk', D, -, -, s, hs, hp⟩ | ⟨k, hk, hk', D, -, -, s, hs, hp⟩
    · have h4 := congrArg Complex.re hp
      rw [hve] at h4
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re, mul_zero,
        zero_add] at h4
      have := mul_pos (sub_pos.mpr hs1) (mul_pos hf0 he0)
      linarith
    · have h4 := congrArg Complex.re hp
      rw [hve] at h4
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re, mul_zero,
        zero_add] at h4
      have := mul_pos (sub_pos.mpr hs1) (mul_pos he0 hf0)
      linarith
    · have h4 := congrArg Complex.re (add_eq_left.mp hp.symm)
      rw [Complex.re_ofReal_mul] at h4
      exact absurd h4 (mul_pos hs (add_pos he0 hf0)).ne'
    · have h5 := congrArg (crs (edgeOf z i (A ++ [j]) k hk)) (hv0.symm.trans hp)
      simp only [crs_add, crs_smul, crs_self, mul_zero, add_right_inj] at h5
      exact absurd h5 (mul_pos hf0 (hE k hk hk')).ne'
    · have h5 := congrArg (crs f) (hv1.symm.trans hp)
      simp only [crs_add, crs_smul, crs_self, mul_zero, add_right_inj] at h5
      exact absurd h5.symm (mul_pos hs (hF k hk hk')).ne'

end cup

end

/-! ### The vacua on the circle -/

variable {N : ℕ} {θ : ℝ}

/-- **Any two half-plane fans `i :: t₁` and `j :: t₂` can be multiplied**: there is a planar taut web with
these fans at its two boundary vertices. -/
theorem exists_product_web (hθ : SmallAngle θ N) {i j : Fin N} {t₁ t₂ : List (Fin N)}
    (h₁ : IsFan (vac θ N) i t₁) (hl : last i t₁ = j) (h₂ : IsFan (vac θ N) j t₂)
    (n₁ : t₁ ≠ []) (n₂ : t₂ ≠ []) : ∃ W : BWeb (vac θ N) ![i, j] ![t₁, t₂], W.Taut ∧ W.Planar := by
  have hg := (isFan_glueFan hθ h₁ hl h₂).1
  by_cases h : 2 * (j : ℕ) < N
  · rw [glueFan_lower h] at hg
    exact ⟨directWeb h₁ h₂ hl n₁ n₂, directWeb_taut h₁ h₂ hl n₁ n₂, directWeb_planar h₁ h₂ hl n₁ n₂ hg⟩
  · rw [glueFan_upper h _ n₂] at hg
    have ht := eq_dropLast_append n₁ hl
    generalize t₁.dropLast = A at ht hg
    subst ht
    rcases t₂ with _ | ⟨d, B⟩
    · exact absurd rfl n₂
    have hs1 : Step (last i A) j := (re_pos_iff hθ).mp (cup_pos₀ h₁)
    have hs2 : Step j d := (re_pos_iff hθ).mp (cup_pos₁ h₂)
    have hc : Clockwise (vac θ N j - vac θ N d) (vac θ N (last i A) - vac θ N j) :=
      crs_pos_iff.mpr (crs_upper hs1 hs2 h)
    exact ⟨cupWeb h₁ h₂ hc, cupWeb_taut h₁ h₂ hc, cupWeb_planar h₁ h₂ hc hg⟩

/-- **Which fan occurs at infinity.**  Let `i :: t₁` be a half-plane fan from `i` to `j`, `j :: t₂` one that
starts at `j`, both with at least one edge, and `i :: t'` a half-plane fan.  There is a planar taut half-plane
web with two boundary vertices, with the fans `i :: t₁` and `j :: t₂` at them (all interior vertices having
three edges), and with the fan `i :: t'` at infinity, if and only if `t' = glueFan j t₁ t₂`. -/
theorem product_web_iff (hθ : SmallAngle θ N) {i j : Fin N} {t₁ t₂ t' : List (Fin N)}
    (h₁ : IsFan (vac θ N) i t₁) (hl : last i t₁ = j) (h₂ : IsFan (vac θ N) j t₂)
    (n₁ : t₁ ≠ []) (n₂ : t₂ ≠ []) (h' : IsFan (vac θ N) i t') :
    (∃ W : BWeb (vac θ N) ![i, j] ![t₁, t₂], W.Taut ∧ W.Planar ∧
      ∃ e : Fin t'.length ≃ W.Ext, ∀ k, W.lab (e k).1 = sides i t' k) ↔ t' = glueFan j t₁ t₂ := by
  constructor
  · rintro ⟨W, hW, hP, e, he⟩
    obtain ⟨hf, ⟨e', he'⟩, -⟩ := W.taut_two hθ hW hP
    refine HWeb.fan_eq_of_sides hθ h' hf (e.trans e'.symm) fun k => ?_
    have h3 := he' ((e.trans e'.symm) k)
    rw [Equiv.trans_apply, Equiv.apply_symm_apply] at h3
    exact (he k).symm.trans h3
  · rintro rfl
    obtain ⟨W, hW, hP⟩ := exists_product_web hθ h₁ hl h₂ n₁ n₂
    exact ⟨W, hW, hP, (W.taut_two hθ hW hP).2.1⟩

end Thimbles.Model
