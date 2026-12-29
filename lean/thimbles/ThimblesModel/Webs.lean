-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Bijection

/-!
# Taut half-plane webs with one boundary vertex
(Gaiotto-Moore-Witten, Section 2.2, and Figure 31(b) in Section 4.6.1)

In GMW `m₁ = ρ_β(t_H)` is a sum over the taut half-plane webs with one boundary vertex.  The interior
amplitude `β` has only components on cyclic fans of three vacua, so only the webs contribute in which
every interior vertex has three edges.

* `cyclicFan_deg_eq_two_iff`: the reason, namely `R_I` has degree `2` only for cyclic fans `I` of three vacua.
* `HWeb z i t`: such a web, with the half-plane fan `i :: t` at the boundary vertex.
* `HWeb.Taut`: `d(u) = 2 V_i + V_∂ - E = 2`.
* `HWeb.Planar`: the edges do not cross.
* `HWeb.taut_classification`: for the vacua on the circle every taut web has exactly one interior
  vertex, exactly one edge of the boundary vertex ends there, and if `t'` is the half-plane fan at
  infinity and `m` is the vacuum number `n` of `t'` that is seen at the interior vertex, then `t` arises
  from `t'` by removing `m`.
* `exists_taut_web`: every half-plane fan `t'` with an interior vacuum number `n` occurs, with a planar web.
* `taut_web_iff`: both statements together.

So the taut webs with the fans `i :: t` at the boundary and `i :: t'` at infinity are the ways to insert
one vacuum into `t` that give `t'`, one for each `n`; this is the sum that defines `Theory.hopD`.
-/

namespace Thimbles.Model

section defs
variable {𝕍 : Type}

/-- The ends of edges ("darts"): `inl n` is the edge number `n` at the boundary vertex, `inr (v, s)` the
edge number `s` at the interior vertex `v`, in clockwise order. -/
abbrev Dart (V : Type) (t : List 𝕍) : Type := Fin t.length ⊕ (V × Fin 3)

/-- The vacua on the left and on the right of a dart, seen from its vertex: consecutive vacua in the
fan of the vertex. -/
def dartLabel {V : Type} (i : 𝕍) (t : List 𝕍) (fan : V → Fin 3 → 𝕍) : Dart V t → 𝕍 × 𝕍
  | .inl n => ((i :: t)[n.1]'(by simp), t[n.1])
  | .inr (v, s) => (fan v s, fan v (s + 1))

/-- The position of the vertex of a dart.  The boundary vertex is at `0`. -/
def dartBase {V : Type} (t : List 𝕍) (pos : V → ℂ) : Dart V t → ℂ
  | .inl _ => 0
  | .inr (v, _) => pos v

/-- The direction `z_(jk)` of a dart with the vacuum `j` on the left and `k` on the right. -/
def dartDir {V : Type} (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) (fan : V → Fin 3 → 𝕍) (d : Dart V t) : ℂ :=
  z (dartLabel i t fan d).1 - z (dartLabel i t fan d).2

lemma dartDir_inl {V : Type} (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) (fan : V → Fin 3 → 𝕍) (n : Fin t.length) :
    dartDir z i t fan (.inl n) = z ((i :: t)[n.1]'(by simp)) - z t[n.1] := rfl

lemma dartDir_inr {V : Type} (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) (fan : V → Fin 3 → 𝕍) (v : V)
    (s : Fin 3) : dartDir z i t fan (.inr (v, s)) = z (fan v s) - z (fan v (s + 1)) := rfl

/-- **A half-plane web** in the positive half-plane `Re ≥ 0`, with one boundary vertex, placed at `0`, that
has the half-plane fan `i :: t`, and with interior vertices that have cyclic fans of three vacua. -/
structure HWeb (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) where
  /-- the interior vertices -/
  V : Type
  /-- the internal edges, that is, those with two ends -/
  E : Type
  [finV : Fintype V]
  [finE : Fintype E]
  /-- the position of an interior vertex -/
  pos : V → ℂ
  /-- the cyclic fan at an interior vertex -/
  fan : V → Fin 3 → 𝕍
  /-- the two ends of an internal edge -/
  e₁ : E → Dart V t
  /-- the two ends of an internal edge -/
  e₂ : E → Dart V t
  isFan : IsFan z i t
  pos_re : ∀ v, 0 < (pos v).re
  cyclic : ∀ v, IsCyclicFan z (fan v 0) (fan v 1) (fan v 2)
  /-- every dart belongs to at most one internal edge, and to one end of it -/
  inj : Function.Injective (Sum.elim e₁ e₂)
  /-- the vacua on the two sides of an internal edge are the same at both ends -/
  label : ∀ x, dartLabel i t fan (e₂ x) = (dartLabel i t fan (e₁ x)).swap
  /-- an internal edge with `j` on the left and `k` on the right is parallel to `z_(jk)` -/
  parallel : ∀ x, ∃ r : ℝ, 0 < r ∧
    dartBase t pos (e₂ x) = dartBase t pos (e₁ x) + r * dartDir z i t fan (e₁ x)
  /-- the other edges go to infinity inside the half-plane -/
  external : ∀ d, d ∉ Set.range (Sum.elim e₁ e₂) → 0 < (dartDir z i t fan d).re

namespace HWeb
variable {z : 𝕍 → ℂ} {i : 𝕍} {t : List 𝕍} (W : HWeb z i t)

attribute [instance] HWeb.finV HWeb.finE

/-- `d(u) = 2`, where `d(u) = 2 V_i + V_∂ - E` is GMW (2.20), and `V_∂ = 1`. -/
def Taut : Prop := (2 * Fintype.card W.V + 1 : ℤ) - Fintype.card W.E = 2

/-- The external darts. -/
abbrev Ext : Type := {d : Dart W.V t // d ∉ Set.range (Sum.elim W.e₁ W.e₂)}

/-- The label of a dart. -/
abbrev lab (d : Dart W.V t) : 𝕍 × 𝕍 := dartLabel i t W.fan d

/-- The vertex of a dart. -/
abbrev base (d : Dart W.V t) : ℂ := dartBase t W.pos d

lemma card_ext : 3 * Fintype.card W.V + t.length = 2 * Fintype.card W.E + Nat.card W.Ext := by
  classical
  have h1 : Fintype.card (Dart W.V t) = t.length + Fintype.card W.V * 3 := by
    simp [Dart]
  have h2 : Fintype.card (Set.range (Sum.elim W.e₁ W.e₂)) = Fintype.card W.E + Fintype.card W.E := by
    rw [Set.card_range_of_injective W.inj, Fintype.card_sum]
  have h3 := Fintype.card_subtype_compl (fun d => d ∈ Set.range (Sum.elim W.e₁ W.e₂))
  have h4 : Nat.card W.Ext = Fintype.card {d // ¬ d ∈ Set.range (Sum.elim W.e₁ W.e₂)} :=
    Nat.card_eq_fintype_card
  have h5 := Fintype.card_subtype_le (fun d => d ∈ Set.range (Sum.elim W.e₁ W.e₂))
  have h6 : Fintype.card {d // d ∈ Set.range (Sum.elim W.e₁ W.e₂)} =
      Fintype.card W.E + Fintype.card W.E := h2
  omega

/-- The other end of an internal edge. -/
lemma exists_mate (d : Dart W.V t) (hd : d ∈ Set.range (Sum.elim W.e₁ W.e₂)) :
    ∃ d', W.lab d' = (W.lab d).swap ∧ ∃ r : ℝ, 0 < r ∧
      W.base d' = W.base d + r * dartDir z i t W.fan d := by
  obtain ⟨x | x, rfl⟩ := hd
  · exact ⟨W.e₂ x, W.label x, W.parallel x⟩
  · obtain ⟨r, hr, h⟩ := W.parallel x
    refine ⟨W.e₁ x, ?_, r, hr, ?_⟩
    · change _ = (dartLabel i t W.fan (W.e₂ x)).swap
      rw [W.label x, Prod.swap_swap]
    · change W.base (W.e₁ x) = W.base (W.e₂ x) + _
      have h2 : dartDir z i t W.fan (W.e₂ x) = -dartDir z i t W.fan (W.e₁ x) := by
        rw [dartDir, dartDir, W.label x]; simp
      change _ = dartBase t W.pos (W.e₂ x) + _ * dartDir z i t W.fan (W.e₂ x)
      rw [h, h2]
      ring

/-- The points of an edge, without its ends: an open segment for an internal edge, an open ray for an
external one. -/
def edgeSet : W.E ⊕ W.Ext → Set ℂ
  | .inl x => {p | ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      p = dartBase t W.pos (W.e₁ x) + s * (dartBase t W.pos (W.e₂ x) - dartBase t W.pos (W.e₁ x))}
  | .inr d => {p | ∃ s : ℝ, 0 < s ∧ p = dartBase t W.pos d.1 + s * dartDir z i t W.fan d.1}

/-- **The picture is planar**: different vertices are at different points, the edges do not meet, and no
vertex lies on an edge.  (The interior vertices are not on the boundary by `pos_re`.) -/
structure Planar : Prop where
  pos_injective : Function.Injective W.pos
  disjoint : ∀ x y, x ≠ y → Disjoint (W.edgeSet x) (W.edgeSet y)
  vertex : ∀ x v, W.pos v ∉ W.edgeSet x
  boundary : ∀ x, (0 : ℂ) ∉ W.edgeSet x

end HWeb

end defs

/-! ### The webs of Figure 31(b) -/

section existence
variable {𝕍 : Type} {z : 𝕍 → ℂ}

/-- The edge number `k` of a sequence of vacua. -/
def edgeOf (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) (k : ℕ) (hk : k < t.length) : ℂ :=
  z ((i :: t)[k]'(by simp; omega)) - z t[k]

/-- The vacua on the two sides of the edge number `k` of the fan `i :: t`. -/
def sides (i : 𝕍) (t : List 𝕍) (k : Fin t.length) : 𝕍 × 𝕍 :=
  ((i :: t)[k.1]'(by simp), t[k.1])

lemma edges_getElem (i : 𝕍) (t : List 𝕍) : ∃ h : (edges z i t).length = t.length,
    ∀ (k : ℕ) (hk : k < t.length), (edges z i t)[k]'(by omega) = edgeOf z i t k hk := by
  induction t generalizing i with
  | nil => exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons j t ih =>
    obtain ⟨h1, h2⟩ := ih j
    refine ⟨by simp [edges, h1], fun k hk => ?_⟩
    rcases k with _ | k
    · rfl
    · exact h2 k (by simpa using hk)

lemma IsFan.edge_pos {i : 𝕍} {t : List 𝕍} (h : IsFan z i t) (k : ℕ) (hk : k < t.length) :
    0 < (edgeOf z i t k hk).re := by
  obtain ⟨h1, h2⟩ := edges_getElem (z := z) i t
  rw [← h2 k hk]
  exact h.pos _ (List.getElem_mem _)

lemma IsFan.edge_clockwise {i : 𝕍} {t : List 𝕍} (h : IsFan z i t) (k l : ℕ) (hkl : k < l)
    (hl : l < t.length) : Clockwise (edgeOf z i t k (by omega)) (edgeOf z i t l hl) := by
  obtain ⟨h1, h2⟩ := edges_getElem (z := z) i t
  refine (arg_lt_arg_iff (h.edge_pos k (by omega)) (h.edge_pos l hl)).mp ?_
  rw [← h2 k (by omega), ← h2 l hl]
  exact List.pairwise_iff_getElem.mp h.clockwise k l (by omega) (by omega) hkl

/-- Three weights with one clockwise turn form a cyclic fan. -/
lemma cyclic_of_clockwise {i m j : 𝕍} (h : Clockwise (z i - z m) (z m - z j)) : IsCyclicFan z i m j := by
  refine ⟨h, ?_, ?_⟩ <;>
  · rw [clockwise_iff] at h ⊢
    simp only [Complex.sub_re, Complex.sub_im] at h ⊢
    nlinarith [h]

/-- The area form: `Clockwise u v` means `0 < cr u v`. -/
private def cr (u v : ℂ) : ℝ := u.im * v.re - u.re * v.im

private lemma cr_pos {u v : ℂ} (h : Clockwise u v) : 0 < cr u v := clockwise_iff.mp h
private lemma cr_add (u v w : ℂ) : cr u (v + w) = cr u v + cr u w := by simp [cr]; ring
private lemma cr_smul (u v : ℂ) (s : ℝ) : cr u (s * v) = s * cr u v := by simp [cr]; ring
private lemma cr_self (u : ℂ) : cr u u = 0 := by simp [cr]; ring
private lemma cr_zero (u : ℂ) : cr u 0 = 0 := by simp [cr]
private lemma cr_swap (u v : ℂ) : cr u v = -cr v u := by simp [cr]; ring

section construction
variable {i : 𝕍} {t : List 𝕍}

private lemma erase_getElem (n : ℕ) (hn : n + 1 < t.length) (k : ℕ) (hk : k < (t.eraseIdx n).length) : (t.eraseIdx n)[k] =
    if h1 : k < n then t[k]'(by rw [List.length_eraseIdx, ite_eq_left (by omega)] at hk; omega)
      else t[k + 1]'(by rw [List.length_eraseIdx, ite_eq_left (by omega)] at hk; omega) := by
  rw [List.getElem_eraseIdx]

private lemma erase_cons_getElem (n : ℕ) (hn : n + 1 < t.length) (k : ℕ) (hk : k < (t.eraseIdx n).length) :
    (i :: t.eraseIdx n)[k]'(by simp; omega) =
    if h1 : k ≤ n then (i :: t)[k]'(by
        rw [List.length_eraseIdx, ite_eq_left (by omega)] at hk; simp; omega)
      else t[k]'(by rw [List.length_eraseIdx, ite_eq_left (by omega)] at hk; omega) := by
  rcases k with _ | k
  · simp
  · rw [List.getElem_cons_succ, erase_getElem n hn k (by omega)]
    rcases Nat.lt_or_ge k n with h | h
    · rw [dite_eq_left h, dite_eq_left (by omega)]; rfl
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- The position of the interior vertex: the edge from the boundary vertex is `z_(xy)`, `x` and `y` the
neighbours of the vacuum number `n`. -/
private noncomputable def vertexPos (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) (n : ℕ) (hn : n + 1 < t.length) : ℂ :=
  edgeOf z i t n (by omega) + edgeOf z i t (n + 1) hn

/-- **The web of Figure 31(b)**: the boundary vertex has the half-plane fan `i :: t` without the vacuum
number `n`, its edge number `n` ends at one interior vertex, where the vacuum number `n` appears. -/
noncomputable def standardWeb (h : IsFan z i t) (n : ℕ) (hn : n + 1 < t.length) : HWeb z i (t.eraseIdx n) where
  V := Unit
  E := Unit
  pos _ := vertexPos z i t n hn
  fan _ := ![t[n + 1], (i :: t)[n]'(by simp; omega), t[n]]
  e₁ _ := .inl ⟨n, by rw [List.length_eraseIdx, ite_eq_left (by omega)]; omega⟩
  e₂ _ := .inr ((), 0)
  isFan := h.eraseIdx hn
  pos_re _ := by
    rw [vertexPos, Complex.add_re]
    exact add_pos (h.edge_pos _ _) (h.edge_pos _ _)
  cyclic _ := by
    have h1 := h.edge_clockwise n (n + 1) (by omega) hn
    exact (cyclic_of_clockwise (z := z) (i := (i :: t)[n]'(by simp; omega)) (m := t[n]) (j := t[n + 1])
      h1).rotate.rotate
  inj := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
    · rfl
    · simp at h
    · simp at h
    · rfl
  label _ := by
    refine Prod.ext ?_ ?_
    · change t[n + 1] = (t.eraseIdx n)[n]'_
      rw [erase_getElem n hn, dite_eq_right (by omega)]
    · change (i :: t)[n]'_ = (i :: t.eraseIdx n)[n]'_
      rw [erase_cons_getElem n hn _ (by rw [List.length_eraseIdx, ite_eq_left (by omega)]; omega),
        dite_eq_left (by omega)]
  parallel _ := by
    refine ⟨1, one_pos, ?_⟩
    change vertexPos z i t n hn = 0 + (1 : ℝ) * (z ((i :: t.eraseIdx n)[n]'_) - z ((t.eraseIdx n)[n]'_))
    rw [erase_getElem n hn, dite_eq_right (by omega),
      erase_cons_getElem n hn _ (by rw [List.length_eraseIdx, ite_eq_left (by omega)]; omega),
      dite_eq_left (by omega), vertexPos, edgeOf, edgeOf]
    simp
  external d hd := by
    rcases d with ⟨k, hk⟩ | ⟨⟨⟩, s⟩
    · exact (h.eraseIdx hn).edge_pos k hk
    · fin_cases s
      · exact absurd ⟨.inr (), rfl⟩ hd
      · exact h.edge_pos n (by omega)
      · exact h.edge_pos (n + 1) hn

lemma standardWeb_taut (h : IsFan z i t) (n : ℕ) (hn : n + 1 < t.length) : (standardWeb h n hn).Taut := by
  have h1 : Fintype.card (standardWeb h n hn).V = 1 := Fintype.card_unit
  have h2 : Fintype.card (standardWeb h n hn).E = 1 := Fintype.card_unit
  rw [HWeb.Taut, h1, h2]; norm_num

/-- The external darts of the web, in the order of the fan at infinity. -/
private def extDart (n : ℕ) (hn : n + 1 < t.length) (k : Fin t.length) : Dart Unit (t.eraseIdx n) :=
  if h1 : k.1 < n then .inl ⟨k, by rw [List.length_eraseIdx, ite_eq_left (by omega)]; omega⟩
  else if k.1 = n then .inr ((), 1)
  else if k.1 = n + 1 then .inr ((), 2)
  else .inl ⟨k - 1, by rw [List.length_eraseIdx, ite_eq_left (by omega)]; omega⟩

variable (h : IsFan z i t) (n : ℕ) (hn : n + 1 < t.length)

private lemma extDart_spec (k : Fin t.length) :
    extDart n hn k ∉ Set.range (Sum.elim (standardWeb h n hn).e₁ (standardWeb h n hn).e₂) ∧
    (standardWeb h n hn).lab (extDart n hn k) = sides i t k ∧
    ((k.1 = n ∨ k.1 = n + 1) → (standardWeb h n hn).base (extDart n hn k) = vertexPos z i t n hn) ∧
    (¬ (k.1 = n ∨ k.1 = n + 1) → (standardWeb h n hn).base (extDart n hn k) = 0) := by
  have hl : (t.eraseIdx n).length = t.length - 1 := by
    rw [List.length_eraseIdx, ite_eq_left (by omega)]
  have hr : ∀ d : Dart Unit (t.eraseIdx n),
      d ∈ Set.range (Sum.elim (standardWeb h n hn).e₁ (standardWeb h n hn).e₂) →
      d = .inl ⟨n, by omega⟩ ∨ d = .inr ((), 0) := by
    rintro d ⟨⟨⟩ | ⟨⟩, rfl⟩
    · left; rfl
    · right; rfl
  obtain ⟨k, hk⟩ := k
  unfold extDart
  split_ifs with h1 h2 h3
  · refine ⟨fun h => ?_, ?_, fun h => by simp only at h h1; omega, fun _ => rfl⟩
    · rcases hr _ h with h | h
      · simp at h h1; omega
      · simp at h
    · simp only at h1
      change ((i :: t.eraseIdx n)[k]'_, (t.eraseIdx n)[k]'_) = _
      rw [erase_getElem n hn, dite_eq_left h1, erase_cons_getElem n hn _ (by omega),
        dite_eq_left (by omega)]
      rfl
  · simp only at h2
    subst h2
    refine ⟨fun h => ?_, rfl, fun _ => rfl, fun h => absurd (Or.inl rfl) h⟩
    rcases hr _ h with h | h
    · simp at h
    · simp at h
  · simp only at h3
    subst h3
    refine ⟨fun h => ?_, rfl, fun _ => rfl, fun h => absurd (Or.inr rfl) h⟩
    rcases hr _ h with h | h
    · simp at h
    · simp at h
  · simp only at h1 h2 h3
    refine ⟨fun h => ?_, ?_, fun h => by simp only at h; omega, fun _ => rfl⟩
    · rcases hr _ h with h | h
      · simp at h; omega
      · simp at h
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      change ((i :: t.eraseIdx n)[k]'_, (t.eraseIdx n)[k]'_) = _
      rw [erase_getElem n hn, dite_eq_right (by omega), erase_cons_getElem n hn _ (by omega),
        dite_eq_right (by omega)]
      rfl

private lemma extDart_injective : Function.Injective (extDart (t := t) n hn) := by
  rintro ⟨k, hk⟩ ⟨l, hl⟩ h
  unfold extDart at h
  ext
  simp only at h ⊢
  split_ifs at h <;> simp only [Sum.inl.injEq, Fin.mk.injEq, Sum.inr.injEq, Prod.mk.injEq,
    true_and] at h <;> omega

/-- The external edges of the web are the edges of the fan `i :: t`. -/
private noncomputable def extEquiv : Fin t.length ≃ (standardWeb h n hn).Ext :=
  Equiv.ofBijective (fun k => ⟨extDart n hn k, (extDart_spec h n hn k).1⟩)
    (Function.Injective.bijective_of_nat_card_le
      (fun k l hkl => extDart_injective n hn (congrArg Subtype.val hkl)) (by
        have h1 := (standardWeb h n hn).card_ext
        have h2 : Fintype.card (standardWeb h n hn).V = 1 := Fintype.card_unit
        have h3 : Fintype.card (standardWeb h n hn).E = 1 := Fintype.card_unit
        rw [h2, h3, List.length_eraseIdx, ite_eq_left (by omega)] at h1
        rw [Nat.card_fin]; omega))

/-- The external edges as sets. -/
private lemma edgeSet_ext (k : Fin t.length) (p : ℂ)
    (hp : p ∈ (standardWeb h n hn).edgeSet (.inr (extEquiv h n hn k))) :
    ∃ s : ℝ, 0 < s ∧ (((k.1 = n ∨ k.1 = n + 1) ∧ p = vertexPos z i t n hn + s * edgeOf z i t k k.2) ∨
      (¬ (k.1 = n ∨ k.1 = n + 1) ∧ p = s * edgeOf z i t k k.2)) := by
  obtain ⟨s, hs, hp⟩ := hp
  obtain ⟨-, h2, h3, h4⟩ := extDart_spec h n hn k
  have h5 : dartDir z i (t.eraseIdx n) (standardWeb h n hn).fan (extDart n hn k) = edgeOf z i t k k.2 := by
    change z ((standardWeb h n hn).lab (extDart n hn k)).1 -
      z ((standardWeb h n hn).lab (extDart n hn k)).2 = _
    rw [h2]; rfl
  change p = (standardWeb h n hn).base (extDart n hn k) +
    s * dartDir z i (t.eraseIdx n) (standardWeb h n hn).fan (extDart n hn k) at hp
  rw [h5] at hp
  refine ⟨s, hs, ?_⟩
  by_cases hk : k.1 = n ∨ k.1 = n + 1
  · exact Or.inl ⟨hk, by rw [hp, h3 hk]⟩
  · exact Or.inr ⟨hk, by rw [hp, h4 hk, zero_add]⟩

private lemma edgeSet_int (x : (standardWeb h n hn).E) (p : ℂ)
    (hp : p ∈ (standardWeb h n hn).edgeSet (.inl x)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p = s * vertexPos z i t n hn := by
  obtain ⟨s, h1, h2, hp⟩ := hp
  refine ⟨s, h1, h2, ?_⟩
  change p = 0 + s * (vertexPos z i t n hn - 0) at hp
  rw [hp]; ring

/-- **The picture has no crossings.** -/
theorem standardWeb_planar : (standardWeb h n hn).Planar := by
  -- the signs of the area forms
  have hc : ∀ k l (hkl : k < l) (hl : l < t.length),
      0 < cr (edgeOf z i t k (by omega)) (edgeOf z i t l hl) := fun k l hkl hl =>
    cr_pos (h.edge_clockwise k l hkl hl)
  have hP1 : ∀ k (hk : k < n), 0 < cr (edgeOf z i t k (by omega)) (vertexPos z i t n hn) := by
    intro k hk
    rw [vertexPos, cr_add]
    exact add_pos (hc k n hk (by omega)) (hc k (n + 1) (by omega) hn)
  have hP2 : ∀ k (hk : n + 1 < k) (hk' : k < t.length),
      0 < -cr (edgeOf z i t k hk') (vertexPos z i t n hn) := by
    intro k hk hk'
    rw [vertexPos, cr_add, cr_swap _ (edgeOf z i t n _), cr_swap _ (edgeOf z i t (n + 1) _)]
    have h1 := hc n k (by omega) hk'
    have h2 := hc (n + 1) k hk hk'
    linarith
  have hAB := hc n (n + 1) (by omega) hn
  have hA : cr (edgeOf z i t n (by omega)) (vertexPos z i t n hn) =
      cr (edgeOf z i t n (by omega)) (edgeOf z i t (n + 1) hn) := by
    rw [vertexPos, cr_add, cr_self, zero_add]
  have hB : cr (edgeOf z i t (n + 1) hn) (vertexPos z i t n hn) =
      -cr (edgeOf z i t n (by omega)) (edgeOf z i t (n + 1) hn) := by
    rw [vertexPos, cr_add, cr_self, add_zero, cr_swap]
  have hre : 0 < (vertexPos z i t n hn).re := by
    rw [vertexPos, Complex.add_re]
    exact add_pos (h.edge_pos _ _) (h.edge_pos _ _)
  -- two external edges
  have h2 : ∀ k l : Fin t.length, k < l → ∀ p,
      p ∈ (standardWeb h n hn).edgeSet (.inr (extEquiv h n hn k)) →
      p ∈ (standardWeb h n hn).edgeSet (.inr (extEquiv h n hn l)) → False := by
    rintro ⟨k, hk⟩ ⟨l, hl⟩ hkl p hp hq
    have hkl : k < l := hkl
    obtain ⟨s, hs, hp⟩ := edgeSet_ext h n hn _ p hp
    obtain ⟨r, hr, hq⟩ := edgeSet_ext h n hn _ p hq
    simp only at hp hq
    have h1 := hc k l hkl hl
    have h1' : cr (edgeOf z i t l hl) (edgeOf z i t k hk) = -cr (edgeOf z i t k hk) (edgeOf z i t l hl) :=
      cr_swap _ _
    rcases hp with ⟨hk', hp⟩ | ⟨hk', hp⟩ <;> rcases hq with ⟨hl', hq⟩ | ⟨hl', hq⟩
    · -- both at the interior vertex
      have h3 := congrArg (cr (edgeOf z i t k hk)) (hp.symm.trans hq)
      rw [cr_add, cr_add, cr_smul, cr_smul, cr_self] at h3
      have := mul_pos hr h1
      linarith
    · have h3 := congrArg (cr (edgeOf z i t l hl)) (hp.symm.trans hq)
      rw [cr_add, cr_smul, cr_smul, cr_self, h1'] at h3
      have h4 := hP2 l (by omega) hl
      have := mul_pos hs h1
      linarith
    · have h3 := congrArg (cr (edgeOf z i t k hk)) (hp.symm.trans hq)
      rw [cr_add, cr_smul, cr_smul, cr_self] at h3
      have h4 := hP1 k (by omega)
      have := mul_pos hr h1
      linarith
    · have h3 := congrArg (cr (edgeOf z i t k hk)) (hp.symm.trans hq)
      rw [cr_smul, cr_smul, cr_self] at h3
      have := mul_pos hr h1
      linarith
  -- the internal edge and an external edge
  have h1 : ∀ x (k : Fin t.length) p, p ∈ (standardWeb h n hn).edgeSet (.inl x) →
      p ∈ (standardWeb h n hn).edgeSet (.inr (extEquiv h n hn k)) → False := by
    rintro x ⟨k, hk⟩ p hp hq
    obtain ⟨s, hs, hs1, hp⟩ := edgeSet_int h n hn _ p hp
    obtain ⟨r, hr, hq⟩ := edgeSet_ext h n hn _ p hq
    simp only at hq
    rcases hq with ⟨hk', hq⟩ | ⟨hk', hq⟩
    · have h3 := congrArg (cr (edgeOf z i t k hk)) (hp.symm.trans hq)
      rw [cr_add, cr_smul, cr_smul, cr_self] at h3
      rcases hk' with rfl | rfl
      · rw [hA] at h3; nlinarith
      · rw [hB] at h3; nlinarith
    · have h3 := congrArg (cr (edgeOf z i t k hk)) (hp.symm.trans hq)
      rw [cr_smul, cr_smul, cr_self] at h3
      rcases Nat.lt_or_ge k n with h4 | h4
      · have := mul_pos hs (hP1 k h4); linarith
      · have := mul_pos hs (hP2 k (by omega) hk); linarith
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [Set.disjoint_left]
    intro p hp hq
    rcases x with x | d <;> rcases y with y | d'
    · exact hxy rfl
    · obtain ⟨k, rfl⟩ := (extEquiv h n hn).surjective d'
      exact h1 _ _ p hp hq
    · obtain ⟨k, rfl⟩ := (extEquiv h n hn).surjective d
      exact h1 _ _ p hq hp
    · obtain ⟨k, rfl⟩ := (extEquiv h n hn).surjective d
      obtain ⟨l, rfl⟩ := (extEquiv h n hn).surjective d'
      rcases lt_trichotomy k l with hkl | rfl | hkl
      · exact h2 k l hkl p hp hq
      · exact hxy rfl
      · exact h2 l k hkl p hq hp
  · intro x v hp
    change vertexPos z i t n hn ∈ _ at hp
    rcases x with x | d
    · obtain ⟨s, hs, hs1, hp⟩ := edgeSet_int h n hn _ _ hp
      have h3 := congrArg Complex.re hp
      rw [Complex.re_ofReal_mul] at h3
      nlinarith
    · obtain ⟨⟨k, hk⟩, rfl⟩ := (extEquiv h n hn).surjective d
      obtain ⟨s, hs, hp⟩ := edgeSet_ext h n hn _ _ hp
      simp only at hp
      rcases hp with ⟨-, hp⟩ | ⟨hk', hp⟩
      · have h3 := congrArg Complex.re hp
        rw [Complex.add_re, Complex.re_ofReal_mul] at h3
        have := mul_pos hs (h.edge_pos k hk)
        linarith
      · have h3 := congrArg (cr (edgeOf z i t k hk)) hp
        rw [cr_smul, cr_self] at h3
        rcases Nat.lt_or_ge k n with h4 | h4
        · have := hP1 k h4; linarith
        · have := hP2 k (by omega) hk; linarith
  · intro x hp
    rcases x with x | d
    · obtain ⟨s, hs, hs1, hp⟩ := edgeSet_int h n hn _ _ hp
      have h3 := congrArg Complex.re hp
      rw [Complex.re_ofReal_mul, Complex.zero_re] at h3
      have := mul_pos hs hre
      linarith
    · obtain ⟨⟨k, hk⟩, rfl⟩ := (extEquiv h n hn).surjective d
      obtain ⟨s, hs, hp⟩ := edgeSet_ext h n hn _ _ hp
      simp only at hp
      have h4 := mul_pos hs (h.edge_pos k hk)
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · have h3 := congrArg Complex.re hp
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at h3
        linarith
      · have h3 := congrArg Complex.re hp
        rw [Complex.re_ofReal_mul, Complex.zero_re] at h3
        linarith

/-- **Every half-plane fan `i :: t` with an interior vacuum number `n` occurs**, for arbitrary weights: there
is a planar taut web with one boundary vertex that has the fan `i :: t` at infinity and the fan
`i :: t` without the vacuum number `n` at the boundary vertex. -/
theorem exists_taut_web (h : IsFan z i t) (n : ℕ) (hn : n + 1 < t.length) : ∃ W : HWeb z i (t.eraseIdx n), W.Taut ∧ W.Planar ∧
    ∃ e : Fin t.length ≃ W.Ext, ∀ k, W.lab (e k).1 = sides i t k :=
  ⟨standardWeb h n hn, standardWeb_taut h n hn, standardWeb_planar h n hn, extEquiv h n hn,
    fun k => (extDart_spec h n hn k).2.1⟩

end construction

end existence

/-! ### Why only cyclic fans of three vacua -/

section
variable {N : ℕ} {θ : ℝ}

/-- **An interior amplitude has components only on cyclic fans of three vacua.**  Let `{f 0, …, f (n-1)}` be
a cyclic fan of vacua on the circle, GMW (2.1).  `R_(f 0, f 1) ⊗ … ⊗ R_(f (n-1), f 0)` has degree `2`, the
degree of an interior amplitude, if and only if `n = 3`. -/
theorem cyclicFan_deg_eq_two_iff {n : ℕ} [NeZero n] (f : Fin n → Fin N)
    (h : ∀ k, Clockwise (vac θ N (f k) - vac θ N (f (k + 1)))
      (vac θ N (f (k + 1)) - vac θ N (f (k + 1 + 1)))) :
    ∑ k, cdeg (f k) (f (k + 1)) = 2 ↔ n = 3 := by
  have h1 : ∀ k, (f k < f (k + 1) ∧ f (k + 1) < f (k + 1 + 1)) ∨
      (f (k + 1) < f (k + 1 + 1) ∧ f (k + 1 + 1) < f k) ∨ (f (k + 1 + 1) < f k ∧ f k < f (k + 1)) :=
    fun k => clockwise_iff_cyclic.mp (h k)
  constructor
  · intro hd
    have h2 : (n : ℤ) ≤ ∑ k, (cdeg (f k) (f (k + 1)) + cdeg (f (k + 1)) (f (k + 1 + 1))) := by
      have h3 : (n : ℤ) = ∑ _k : Fin n, (1 : ℤ) := by simp
      rw [h3]
      refine Finset.sum_le_sum fun k _ => ?_
      have := h1 k
      unfold cdeg
      split_ifs <;> omega
    have h3 : ∑ k, cdeg (f (k + 1)) (f (k + 1 + 1)) = ∑ k, cdeg (f k) (f (k + 1)) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun k => cdeg (f k) (f (k + 1))
    rw [Finset.sum_add_distrib, h3, hd] at h2
    have h4 : n ≤ 4 := by omega
    have h5 : n ≠ 0 := NeZero.ne n
    interval_cases n
    · exact absurd rfl h5
    · have := h1 0; simp at this
    · have h0 : f 0 < f 1 ∧ f 1 < f 0 ∨ f 1 < f 0 ∧ f 0 < f 0 ∨ f 0 < f 0 ∧ f 0 < f 1 := h1 0
      omega
    · rfl
    · have a0 : f 0 < f 1 ∧ f 1 < f 2 ∨ f 1 < f 2 ∧ f 2 < f 0 ∨ f 2 < f 0 ∧ f 0 < f 1 := h1 0
      have a1 : f 1 < f 2 ∧ f 2 < f 3 ∨ f 2 < f 3 ∧ f 3 < f 1 ∨ f 3 < f 1 ∧ f 1 < f 2 := h1 1
      have a2 : f 2 < f 3 ∧ f 3 < f 0 ∨ f 3 < f 0 ∧ f 0 < f 2 ∨ f 0 < f 2 ∧ f 2 < f 3 := h1 2
      have a3 : f 3 < f 0 ∧ f 0 < f 1 ∨ f 0 < f 1 ∧ f 1 < f 3 ∨ f 1 < f 3 ∧ f 3 < f 0 := h1 3
      rw [Fin.sum_univ_four] at hd
      change cdeg (f 0) (f 1) + cdeg (f 1) (f 2) + cdeg (f 2) (f 3) + cdeg (f 3) (f 0) = 2 at hd
      unfold cdeg at hd
      split_ifs at hd <;> omega
  · rintro rfl
    have a0 : f 0 < f 1 ∧ f 1 < f 2 ∨ f 1 < f 2 ∧ f 2 < f 0 ∨ f 2 < f 0 ∧ f 0 < f 1 := h1 0
    rw [Fin.sum_univ_three]
    change cdeg (f 0) (f 1) + cdeg (f 1) (f 2) + cdeg (f 2) (f 0) = 2
    unfold cdeg
    split_ifs <;> omega

end

/-! ### Following a face -/

section circle
open scoped ComplexConjugate

variable {N : ℕ} {θ : ℝ} {i : Fin N} {t : List (Fin N)}

/-- `z_l` is an extreme point of the set of the weights: `Re (conj z_l (z_l - z_x)) > 0`. -/
lemma extreme {l x : Fin N} (h : l ≠ x) : 0 < (conj (vac θ N l) * (vac θ N l - vac θ N x)).re := by
  have hn : ∀ k : Fin N, (vac θ N k).re ^ 2 + (vac θ N k).im ^ 2 = 1 := by
    intro k
    rw [vac_re, vac_im, neg_sq, Real.cos_sq_add_sin_sq]
  have h1 := hn l
  have h2 := hn x
  have h3 : 0 < ((vac θ N l).re - (vac θ N x).re) ^ 2 + ((vac θ N l).im - (vac θ N x).im) ^ 2 := by
    by_contra h4
    have h5 : (vac θ N l).re - (vac θ N x).re = 0 := by nlinarith [sq_nonneg ((vac θ N l).re - (vac θ N x).re), sq_nonneg ((vac θ N l).im - (vac θ N x).im)]
    have h6 : (vac θ N l).im - (vac θ N x).im = 0 := by nlinarith [sq_nonneg ((vac θ N l).re - (vac θ N x).re), sq_nonneg ((vac θ N l).im - (vac θ N x).im)]
    exact h (vac_injective (Complex.ext (by linarith) (by linarith)))
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  nlinarith

namespace HWeb
variable (W : HWeb (vac θ N) i t)

/-- The function that increases along a face with the vacuum `l`. -/
private noncomputable def height (l : Fin N) (p : ℂ) : ℝ := (conj (vac θ N l) * p).re

lemma fan_ne (v : W.V) (s : Fin 3) : W.fan v s ≠ W.fan v (s + 1) := by
  have h := cyclic_iff.mp (W.cyclic v)
  fin_cases s <;> simp <;> omega

lemma lab_ne (d : Dart W.V t) : (W.lab d).1 ≠ (W.lab d).2 := by
  rcases d with n | ⟨v, s⟩
  · have key : ∀ (i : Fin N) (t : List (Fin N)) (h : IsFan (vac θ N) i t) (n : ℕ) (hn : n < t.length),
        (i :: t)[n]'(by simp; omega) ≠ t[n] := by
      intro i t h n hn
      induction n generalizing i t with
      | zero => cases t with
        | nil => simp at hn
        | cons j t => simpa using h.ne
      | succ n ih => cases t with
        | nil => simp at hn
        | cons j t => simpa using ih j t h.tail (by simpa using hn)
    exact key i t W.isFan n.1 n.2
  · exact W.fan_ne v s

/-- **Following a face to infinity.**  If the vacuum `l` is on the left of a dart, then `l` is on the left of
an external dart, if the dart starts at the boundary vertex or `l` does not occur there. -/
lemma exists_external (l : Fin N) (d : Dart W.V t) (hd : (W.lab d).1 = l)
    (h : 0 ≤ height (θ := θ) l (W.base d) ∨ l ∉ i :: t) :
    ∃ d' : W.Ext, (W.lab d'.1).1 = l := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (Finset.univ.filter fun v : W.V =>
    height (θ := θ) l (W.base d) < height (θ := θ) l (W.pos v)).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases hd' : d ∈ Set.range (Sum.elim W.e₁ W.e₂)
    · obtain ⟨d', h1, r, hr, h2⟩ := W.exists_mate d hd'
      have h3 : height (θ := θ) l (W.base d) < height (θ := θ) l (W.base d') := by
        have h4 := extreme (θ := θ) (W.lab_ne d)
        rw [h2, height, height, mul_add, Complex.add_re, lt_add_iff_pos_right]
        have h5 : conj (vac θ N l) * (r * dartDir (vac θ N) i t W.fan d) =
            (r : ℂ) * (conj (vac θ N (W.lab d).1) * (vac θ N (W.lab d).1 - vac θ N (W.lab d).2)) := by
          rw [← hd]
          change _ * (_ * (vac θ N (W.lab d).1 - vac θ N (W.lab d).2)) = _
          ring
        rw [h5, Complex.re_ofReal_mul]
        exact mul_pos hr h4
      have h6 : (W.lab d').2 = l := by rw [h1]; exact hd
      rcases d' with m | ⟨v, s⟩
      · exfalso
        rcases h with h | h
        · have h7 : height (θ := θ) l (W.base (.inl m)) = 0 := by
            change (conj (vac θ N l) * 0).re = 0; simp
          linarith
        · apply h
          rw [← h6]
          exact List.mem_cons_of_mem _ (List.getElem_mem m.2)
      · refine ih _ ?_ (.inr (v, s + 1)) h6 (h.imp (fun h => h.trans h3.le) id) rfl
        rw [← hn]
        refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact h3.trans hw
        · have h7 : v ∈ Finset.univ.filter fun v : W.V =>
              height (θ := θ) l (W.base d) < height (θ := θ) l (W.pos v) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h3
          have h8 := hsub h7
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h8
          exact lt_irrefl _ h8
    · exact ⟨⟨d, hd'⟩, hd⟩

/-- If `y, x` are neighbours in a half-plane fan, then no vacuum `w` of the fan forms a cyclic fan
`{x, y, w}`. -/
lemma no_third {i : Fin N} {t : List (Fin N)} (hs : ∀ m ∈ t, Step i m) (hu : t.Pairwise Up)
    {x y w : Fin N} (hw : w ∈ i :: t) (hc : IsCyclicFan (vac θ N) x y w) (n : ℕ) (hn : n < t.length)
    (h1 : (i :: t)[n]'(by simp; omega) = y) (h2 : t[n] = x) : False := by
  have hc' := cyclic_iff.mp hc
  have h3 := List.pairwise_iff_getElem.mp hu
  have hx : Step i x := hs x (h2 ▸ List.getElem_mem hn)
  rcases n with _ | n
  · rw [List.getElem_cons_zero] at h1
    subst h1
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
      have h4 := hs _ hw
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [h2] at hc'; omega
      · have h5 := h3 0 k hn hk hk0
        rw [h2] at h5
        unfold Step at hx h4
        unfold Up at h5
        omega
  · rw [List.getElem_cons_succ] at h1
    have h4 := h3 n (n + 1) (by omega) hn (by omega)
    rw [h1, h2] at h4
    have hy : Step i y := hs y (h1 ▸ List.getElem_mem _)
    unfold Up at h4
    rcases List.mem_cons.mp hw with rfl | hw
    · unfold Step at hx hy
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
      rcases lt_trichotomy k n with h | rfl | h
      · have h5 := (h3 k n hk (by omega) h).1
        rw [h1] at h5; omega
      · rw [h1] at hc'; omega
      · rcases Nat.lt_or_ge (n + 1) k with h | h
        · have h5 := (h3 (n + 1) k hn hk h).1
          rw [h2] at h5; omega
        · obtain rfl : k = n + 1 := by omega
          rw [h2] at hc'; omega

lemma cyclic_rot (v : W.V) (s : Fin 3) :
    IsCyclicFan (vac θ N) (W.fan v s) (W.fan v (s + 1)) (W.fan v (s + 1 + 1)) := by
  fin_cases s
  · exact W.cyclic v
  · exact (W.cyclic v).rotate
  · exact (W.cyclic v).rotate.rotate

/-- **A new vacuum.**  If there is an interior vertex, then some vacuum in the fan of some interior vertex
does not occur at the boundary vertex. -/
lemma exists_new (hθ : SmallAngle θ N) [Nonempty W.V] : ∃ v s, W.fan v s ∉ i :: t := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨hs, hu⟩ := (isFan_iff' hθ).mp W.isFan
  -- the leftmost interior vertex
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => (W.pos v).re)
    (Finset.univ_nonempty (α := W.V))
  -- a dart at `v` that goes to the left
  obtain ⟨s, hs1⟩ : ∃ s : Fin 3, ¬ 0 < (vac θ N (W.fan v s) - vac θ N (W.fan v (s + 1))).re := by
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    change 0 < (vac θ N (W.fan v 0) - vac θ N (W.fan v 1)).re at h0
    change 0 < (vac θ N (W.fan v 1) - vac θ N (W.fan v 2)).re at h1
    change 0 < (vac θ N (W.fan v 2) - vac θ N (W.fan v 0)).re at h2
    simp only [Complex.sub_re] at h0 h1 h2
    linarith
  have hs2 : (vac θ N (W.fan v s) - vac θ N (W.fan v (s + 1))).re < 0 :=
    lt_of_le_of_ne (not_lt.mp hs1) (re_ne_zero hθ (W.fan_ne v s))
  have hd : (.inr (v, s) : Dart W.V t) ∈ Set.range (Sum.elim W.e₁ W.e₂) := by
    by_contra h
    have h5 := W.external _ h
    rw [dartDir_inr] at h5
    exact hs1 h5
  obtain ⟨d', h1, r, hr, h2⟩ := W.exists_mate _ hd
  rcases d' with n | ⟨v', s'⟩
  · have h3 : (i :: t)[n.1]'(by simp) = W.fan v (s + 1) := congrArg Prod.fst h1
    have h4 : t[n.1] = W.fan v s := congrArg Prod.snd h1
    exact no_third hs hu (hall v (s + 1 + 1)) (W.cyclic_rot v s) n.1 n.2 h3 h4
  · have h3 : W.pos v' = W.pos v + r * (vac θ N (W.fan v s) - vac θ N (W.fan v (s + 1))) := by
      rw [dartDir_inr] at h2
      exact h2
    have h4 := hv v' (Finset.mem_univ _)
    rw [h3, Complex.add_re, Complex.re_ofReal_mul] at h4
    have := mul_neg_of_pos_of_neg hr hs2
    linarith

/-- There are more external edges than edges at the boundary vertex. -/
lemma length_lt_card_ext (hθ : SmallAngle θ N) [Nonempty W.V] : t.length + 1 ≤ Nat.card W.Ext := by
  classical
  obtain ⟨hs, hu⟩ := (isFan_iff' hθ).mp W.isFan
  obtain ⟨v, s, hv⟩ := W.exists_new hθ
  obtain ⟨d₀, hd₀⟩ := W.exists_external (W.fan v s) (.inr (v, s)) rfl (Or.inr hv)
  have h1 : ∀ n : Fin t.length, ∃ d : W.Ext, (W.lab d.1).1 = (i :: t)[n.1]'(by simp) := fun n =>
    W.exists_external _ (.inl n) rfl (Or.inl (by
      change 0 ≤ (conj (vac θ N _) * 0).re; simp))
  choose d hd using h1
  have hnd : (i :: t).Nodup := List.nodup_cons.mpr ⟨fun h => by
    have := hs i h; unfold Step at this; omega, hu.imp fun h => h.1.ne⟩
  let F : Option (Fin t.length) → W.Ext := fun o => o.elim d₀ d
  have hF : Function.Injective F := by
    rintro (_ | n) (_ | m) h
    · rfl
    · exfalso
      apply hv
      have h2 : d₀ = d m := h
      rw [← hd₀, h2, hd m]
      exact List.getElem_mem _
    · exfalso
      apply hv
      have h2 : d n = d₀ := h
      rw [← hd₀, ← h2, hd n]
      exact List.getElem_mem _
    · have h2 : d n = d m := h
      have h3 := hd n
      rw [h2, hd m] at h3
      have h4 := (List.Nodup.getElem_inj_iff hnd).mp h3
      exact congrArg some (Fin.ext h4.symm)
  have h2 := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h2

/-- A taut web has one interior vertex and one internal edge. -/
theorem Taut.card (hθ : SmallAngle θ N) {W : HWeb (vac θ N) i t} (h : W.Taut) :
    Fintype.card W.V = 1 ∧ Fintype.card W.E = 1 := by
  unfold Taut at h
  have h1 := W.card_ext
  have h2 : 0 < Fintype.card W.V := by omega
  have : Nonempty W.V := Fintype.card_pos_iff.mp h2
  have h3 := W.length_lt_card_ext hθ
  omega

/-- Inserting a vacuum. -/
lemma isFan_insert (hθ : SmallAngle θ N) {i : Fin N} {l₁ l₂ : List (Fin N)} {m y : Fin N}
    (h : IsFan (vac θ N) i (l₁ ++ y :: l₂)) (h1 : Step (last i l₁) m) (h2 : Step m y)
    (h3 : IsCyclicFan (vac θ N) y (last i l₁) m) : IsFan (vac θ N) i (l₁ ++ m :: y :: l₂) := by
  rw [isFan_iff' hθ] at h ⊢
  obtain ⟨hs, hu⟩ := h
  have hc := cyclic_iff.mp h3
  obtain ⟨hu1, hu2, hu3⟩ := List.pairwise_append.mp hu
  have hyl : ∀ w ∈ l₂, Up y w := (List.pairwise_cons.mp hu2).1
  have hy : Step i y := hs y (by simp)
  -- the two new steps
  have key : Up m y ∧ Step i m ∧ ∀ w ∈ l₁, Up w m := by
    by_cases hl : l₁ = []
    · subst hl
      rw [last_nil] at h1 hc
      refine ⟨?_, h1, by simp⟩
      unfold Step at h1 h2 hy
      unfold Up
      omega
    · have hx := last_eq_getLast i l₁ hl
      have hxm : last i l₁ ∈ l₁ := hx ▸ List.getLast_mem hl
      have hxy : Up (last i l₁) y := hu3 _ hxm y (by simp)
      have hxm' : Up (last i l₁) m := by unfold Step at h1 h2; unfold Up at hxy ⊢; omega
      refine ⟨by unfold Step at h1 h2; unfold Up at hxy ⊢; omega,
        (hs _ (List.mem_append_left _ hxm)).trans_up hxm', fun w hw => ?_⟩
      rw [← List.dropLast_append_getLast hl, ← hx] at hw hu1
      rcases List.mem_append.mp hw with hw | hw
      · exact ((List.pairwise_append.mp hu1).2.2 w hw _ (by simp)).trans hxm'
      · rw [List.mem_singleton.mp hw]; exact hxm'
  obtain ⟨hmy, him, hl⟩ := key
  constructor
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hs w (List.mem_append_left _ hw)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact him
      · exact hs w (List.mem_append_right _ hw)
  · refine List.pairwise_append.mpr ⟨hu1, List.pairwise_cons.mpr ⟨fun w hw => ?_, hu2⟩, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact hmy
      · exact hmy.trans (hyl w hw)
    · intro w hw w' hw'
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact hl w hw
      · exact hu3 w hw w' hw'

lemma getElem_cons_eq_last {𝕍 : Type} (i : 𝕍) (t : List 𝕍) (n : ℕ) (hn : n < t.length) :
    (i :: t)[n]'(by simp; omega) = last i (t.take n) := by
  induction n generalizing i t with
  | zero => simp [last_nil]
  | succ n ih => cases t with
    | nil => simp at hn
    | cons j t =>
      rw [List.getElem_cons_succ, List.take_succ_cons, last_cons]
      exact ih j t (by simpa using hn)

/-- **The taut webs with one boundary vertex**, for the vacua on the circle.  Let `W` be a taut half-plane
web with one boundary vertex, with the half-plane fan `i :: t` there, all interior vertices having cyclic
fans of three vacua.  Then there is a half-plane fan `i :: t'` with the same first and last vacuum, and an
interior vacuum `m = t'[n]` of it, such that

* `t` arises from `t'` by removing `m`;
* `i :: t'` is the half-plane fan at infinity: the external edges of `W` are the edges of this fan;
* `W` has exactly one interior vertex `v` and exactly one internal edge `x`; `x` joins the edge number `n` at
  the boundary vertex to `v`; and the cyclic fan at `v` consists of the two neighbours of `m` in `i :: t'`
  and of `m`. -/
theorem taut_classification (hθ : SmallAngle θ N) (W : HWeb (vac θ N) i t) (hW : W.Taut) :
    ∃ (t' : List (Fin N)) (n : ℕ) (hn : n + 1 < t'.length) (hn' : n < t.length),
      IsFan (vac θ N) i t' ∧ last i t' = last i t ∧ t = t'.eraseIdx n ∧
      (∃ e : Fin t'.length ≃ W.Ext, ∀ k, W.lab (e k).1 = sides i t' k) ∧
      ∃ (v : W.V) (x : W.E) (s : Fin 3), (∀ w, w = v) ∧ (∀ y, y = x) ∧
        ((W.e₁ x = .inl ⟨n, hn'⟩ ∧ W.e₂ x = .inr (v, s)) ∨
          (W.e₂ x = .inl ⟨n, hn'⟩ ∧ W.e₁ x = .inr (v, s))) ∧
        W.fan v s = t'[n + 1] ∧ W.fan v (s + 1) = (i :: t')[n]'(by simp; omega) ∧
        W.fan v (s + 1 + 1) = t'[n] := by
  classical
  obtain ⟨hV, hE⟩ := hW.card hθ
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hV
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hE
  have hb : W.base (W.e₁ x) ≠ W.base (W.e₂ x) := by
    intro h
    obtain ⟨r, hr, h1⟩ := W.parallel x
    change W.base (W.e₂ x) = W.base (W.e₁ x) + _ at h1
    rw [h, left_eq_add, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hr.ne' (by exact_mod_cast h1)
    · exact W.lab_ne (W.e₁ x) (vac_injective (sub_eq_zero.mp h1))
  -- the two ends of the internal edge
  obtain ⟨n, s, hend⟩ : ∃ (n : Fin t.length) (s : Fin 3),
      (W.e₁ x = .inl n ∧ W.e₂ x = .inr (v, s)) ∨ (W.e₂ x = .inl n ∧ W.e₁ x = .inr (v, s)) := by
    rcases h1 : W.e₁ x with n | ⟨w, s⟩ <;> rcases h2 : W.e₂ x with n' | ⟨w', s'⟩
    · rw [h1, h2] at hb; exact absurd rfl hb
    · exact ⟨n, s', Or.inl ⟨rfl, by rw [hv w']⟩⟩
    · exact ⟨n', s, Or.inr ⟨rfl, by rw [hv w]⟩⟩
    · rw [h1, h2, hv w, hv w'] at hb; exact absurd rfl hb
  have hrange : ∀ d : Dart W.V t, d ∈ Set.range (Sum.elim W.e₁ W.e₂) ↔ d = .inl n ∨ d = .inr (v, s) := by
    intro d
    constructor
    · rintro ⟨y | y, rfl⟩ <;> rw [hx y] <;> rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact h1
      · right; exact h2
      · right; exact h2
      · left; exact h1
    · rintro (rfl | rfl) <;> rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨.inl x, h1⟩
      · exact ⟨.inr x, h1⟩
      · exact ⟨.inr x, h2⟩
      · exact ⟨.inl x, h2⟩
  have hlab : W.lab (.inr (v, s)) = (W.lab (.inl n)).swap := by
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := W.label x; rwa [h1, h2] at this
    · have := congrArg Prod.swap (W.label x)
      rw [h1, h2, Prod.swap_swap] at this; exact this.symm
  have hs1 : W.fan v s = t[n.1] := congrArg Prod.fst hlab
  have hs2 : W.fan v (s + 1) = (i :: t)[n.1]'(by simp) := congrArg Prod.snd hlab
  set m := W.fan v (s + 1 + 1) with hm
  have hs3 : s + 1 + 1 + 1 = s := by fin_cases s <;> rfl
  have hne1 : s + 1 ≠ s := by fin_cases s <;> decide
  have hne2 : s + 1 + 1 ≠ s := by fin_cases s <;> decide
  have hx1 : (.inr (v, s + 1) : Dart W.V t) ∉ Set.range (Sum.elim W.e₁ W.e₂) := by
    rw [hrange]; simp [hne1]
  have hx2 : (.inr (v, s + 1 + 1) : Dart W.V t) ∉ Set.range (Sum.elim W.e₁ W.e₂) := by
    rw [hrange]; simp [hne2]
  -- the decomposition of `t`
  have ht : t = t.take n.1 ++ t[n.1] :: t.drop (n.1 + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hln : (t.take n.1).length = n.1 := by rw [List.length_take]; omega
  have hlast : (i :: t)[n.1]'(by simp) = last i (t.take n.1) := getElem_cons_eq_last i t n.1 n.2
  have hst1 : Step (last i (t.take n.1)) m := by
    have h1 := W.external _ hx1
    rw [dartDir_inr, hs2, hlast] at h1
    exact (re_pos_iff hθ).mp h1
  have hst2 : Step m t[n.1] := by
    have h1 := W.external _ hx2
    rw [dartDir_inr, hs3, hs1] at h1
    exact (re_pos_iff hθ).mp h1
  have hcyc : IsCyclicFan (vac θ N) t[n.1] (last i (t.take n.1)) m := by
    have h1 := W.cyclic_rot v s
    rwa [hs1, hs2, hlast] at h1
  have hfan : IsFan (vac θ N) i (t.take n.1 ++ m :: t[n.1] :: t.drop (n.1 + 1)) :=
    isFan_insert hθ (by rw [← ht]; exact W.isFan) hst1 hst2 hcyc
  -- the fan at infinity
  have hins : t.take n.1 ++ m :: t[n.1] :: t.drop (n.1 + 1) = t.insertIdx n.1 m := by
    have key : ∀ (t : List (Fin N)) (n : ℕ), n ≤ t.length →
        t.take n ++ m :: t.drop n = t.insertIdx n m := by
      intro t n
      induction n generalizing t with
      | zero => intro _; simp
      | succ n ih => cases t with
        | nil => simp
        | cons j t =>
          intro h
          rw [List.take_succ_cons, List.drop_succ_cons, List.insertIdx_succ_cons, List.cons_append,
            ih t (by simpa using h)]
    rw [List.getElem_cons_drop, key t n.1 n.2.le]
  rw [hins] at hfan
  have hlen : (t.insertIdx n.1 m).length = t.length + 1 :=
    List.length_insertIdx_of_le_length n.2.le m
  have hg : ∀ (k : ℕ) (hk : k < (t.insertIdx n.1 m).length), (t.insertIdx n.1 m)[k] =
      if h1 : k < n.1 then t[k] else if h2 : k = n.1 then m else t[k - 1]'(by omega) := by
    intro k hk
    rw [List.getElem_insertIdx]
  have hg' : ∀ (k : ℕ) (hk : k < (t.insertIdx n.1 m).length),
      (i :: t.insertIdx n.1 m)[k]'(by simp; omega) =
      if h1 : k < n.1 + 1 then (i :: t)[k]'(by simp; omega) else
        if h2 : k = n.1 + 1 then m else (i :: t)[k - 1]'(by simp; omega) := by
    intro k hk
    rcases k with _ | k
    · simp
    · rw [List.getElem_cons_succ, hg k (by omega)]
      rcases lt_trichotomy k n.1 with h | h | h
      · rw [dite_eq_left h, dite_eq_left (by omega)]; rfl
      · rw [dite_eq_right (by omega), dite_eq_left h, dite_eq_right (by omega),
          dite_eq_left (by omega)]
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega)]
        rfl
  have hext : ∀ k : Fin (t.insertIdx n.1 m).length, ∃ d : W.Ext, W.lab d.1 = sides i (t.insertIdx n.1 m) k := by
    rintro ⟨k, hk⟩
    rw [sides, hg' k hk, hg k hk]
    rcases lt_trichotomy k n.1 with h | h | h
    · refine ⟨⟨.inl ⟨k, by omega⟩, ?_⟩, ?_⟩
      · rw [hrange]; simp [Fin.ext_iff]; omega
      · rw [dite_eq_left (by omega), dite_eq_left h]; rfl
    · subst h
      refine ⟨⟨.inr (v, s + 1), hx1⟩, ?_⟩
      rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left rfl, ← hs2]; rfl
    · by_cases h' : k = n.1 + 1
      · subst h'
        refine ⟨⟨.inr (v, s + 1 + 1), hx2⟩, ?_⟩
        rw [dite_eq_right (by omega), dite_eq_left rfl, dite_eq_right (by omega),
          dite_eq_right (by omega)]
        exact Prod.ext rfl ((congrArg (W.fan v) hs3).trans hs1)
      · refine ⟨⟨.inl ⟨k - 1, by omega⟩, ?_⟩, ?_⟩
        · rw [hrange]; simp [Fin.ext_iff]; omega
        · rw [dite_eq_right (by omega), dite_eq_right h', dite_eq_right (by omega),
            dite_eq_right (by omega)]
          rfl
  choose d hd using hext
  have hnd : (i :: t.insertIdx n.1 m).Nodup := by
    obtain ⟨hs, hu⟩ := (isFan_iff' hθ).mp hfan
    exact List.nodup_cons.mpr ⟨fun h => by
      have := hs i h; unfold Step at this; omega, hu.imp fun h => h.1.ne⟩
  have hinj : Function.Injective d := by
    intro k k' h
    have h1 := congrArg Prod.fst ((hd k).symm.trans ((congrArg (fun d => W.lab d.1) h).trans (hd k')))
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hcard := W.card_ext
  have hbij : Function.Bijective d := hinj.bijective_of_nat_card_le (by
    rw [Nat.card_fin]; omega)
  refine ⟨t.insertIdx n.1 m, n.1, by omega, n.2, hfan, ?_, (List.eraseIdx_insertIdx_self ..).symm,
    ⟨Equiv.ofBijective d hbij, hd⟩, v, x, s, hv, hx, hend, ?_, ?_, ?_⟩
  · rw [← last_eraseIdx i (t.insertIdx n.1 m) (n := n.1) (by omega), List.eraseIdx_insertIdx_self]
  · rw [hg, dite_eq_right (by omega), dite_eq_right (by omega)]; exact hs1
  · rw [hg' n.1 (by omega), dite_eq_left (by omega)]; exact hs2
  · rw [hg, dite_eq_right (by omega), dite_eq_left rfl]

/-- A half-plane fan is determined by its edges. -/
lemma fan_eq_of_sides (hθ : SmallAngle θ N) {i : Fin N} {t t' : List (Fin N)} (h : IsFan (vac θ N) i t)
    (h' : IsFan (vac θ N) i t') (e : Fin t.length ≃ Fin t'.length) (he : ∀ k, sides i t k = sides i t' (e k)) :
    t = t' := by
  obtain ⟨-, hu⟩ := (isFan_iff' hθ).mp h
  obtain ⟨-, hu'⟩ := (isFan_iff' hθ).mp h'
  have h1 : t.Pairwise (· < ·) := hu.imp fun h => h.1
  have h1' : t'.Pairwise (· < ·) := hu'.imp fun h => h.1
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd h1 h2.asymm) h1 h1' ?_
  refine (List.perm_ext_iff_of_nodup (h1.imp fun h => h.ne) (h1'.imp fun h => h.ne)).mpr fun a => ?_
  rw [List.mem_iff_getElem, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(e ⟨k, hk⟩).1, (e ⟨k, hk⟩).2, (congrArg Prod.snd (he ⟨k, hk⟩)).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have h2 := congrArg Prod.snd (he (e.symm ⟨k, hk⟩))
    rw [e.apply_symm_apply] at h2
    exact ⟨(e.symm ⟨k, hk⟩).1, (e.symm ⟨k, hk⟩).2, h2⟩

/-- **The sum in `Theory.hopD` is the sum over the taut webs.**  Let `i :: t'` be a half-plane fan of vacua
on the circle.  There is a planar taut half-plane web with one boundary vertex, with the fan `i :: t` at
the boundary vertex and the fan `i :: t'` at infinity (all interior vertices having three edges), if and
only if `t` arises from `t'` by removing one interior vacuum. -/
theorem taut_web_iff (hθ : SmallAngle θ N) {i : Fin N} {t t' : List (Fin N)}
    (h' : IsFan (vac θ N) i t') :
    (∃ W : HWeb (vac θ N) i t, W.Taut ∧ W.Planar ∧
      ∃ e : Fin t'.length ≃ W.Ext, ∀ k, W.lab (e k).1 = sides i t' k) ↔
    ∃ n, n + 1 < t'.length ∧ t = t'.eraseIdx n := by
  constructor
  · rintro ⟨W, hW, -, e, he⟩
    obtain ⟨t'', n, hn, -, hf, -, ht, ⟨e', he'⟩, -⟩ := W.taut_classification hθ hW
    have h1 : t'' = t' := fan_eq_of_sides hθ hf h' (e'.trans e.symm) fun k => by
      rw [← he, ← he' k, Equiv.trans_apply, Equiv.apply_symm_apply]
    subst h1
    exact ⟨n, hn, ht⟩
  · rintro ⟨n, hn, rfl⟩
    exact exists_taut_web h' n hn

end HWeb
end circle

end Thimbles.Model
