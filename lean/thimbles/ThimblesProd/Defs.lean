-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Webs

/-!
# Half-plane webs with any number of boundary vertices
(Gaiotto-Moore-Witten, Section 2.2)

`BWeb z j t`: a half-plane web in the positive half-plane with `b` boundary vertices, in the order of
decreasing `y` (GMW (2.18)); the vertex number `a` has the half-plane fan `j a :: t a`.  As in
`ThimblesModel/Webs.lean` all interior vertices have three edges; the reason is
`cyclicFan_deg_eq_two_iff` there.

* `BWeb.Taut`: `d(u) = 2 V_i + V_∂ - E = 2`, GMW (2.20).
* `BWeb.Planar`: the edges do not cross.
* `BWeb.card_ext`: the count of the ends of edges.
* `BWeb.Joins`: an internal edge with its two ends.
-/

namespace Thimbles.Model

section defs
variable {𝕍 : Type}

/-- The ends of edges: `inl ⟨a, n⟩` is the edge number `n` at the boundary vertex number `a`,
`inr (v, s)` the edge number `s` at the interior vertex `v`, in clockwise order. -/
abbrev BDart (V : Type) {b : ℕ} (t : Fin b → List 𝕍) : Type :=
  (Σ a : Fin b, Fin (t a).length) ⊕ (V × Fin 3)

/-- The vacua on the left and on the right of a dart, seen from its vertex. -/
def bLabel {V : Type} {b : ℕ} (j : Fin b → 𝕍) (t : Fin b → List 𝕍) (fan : V → Fin 3 → 𝕍) :
    BDart V t → 𝕍 × 𝕍
  | .inl ⟨a, n⟩ => sides (j a) (t a) n
  | .inr (v, s) => (fan v s, fan v (s + 1))

/-- The position of the vertex of a dart.  The boundary vertex number `a` is at `i y_a`. -/
noncomputable def bBase {V : Type} {b : ℕ} (t : Fin b → List 𝕍) (y : Fin b → ℝ) (pos : V → ℂ) :
    BDart V t → ℂ
  | .inl ⟨a, _⟩ => y a * Complex.I
  | .inr (v, _) => pos v

/-- The direction `z_(jk)` of a dart with the vacuum `j` on the left and `k` on the right. -/
def bDir {V : Type} (z : 𝕍 → ℂ) {b : ℕ} (j : Fin b → 𝕍) (t : Fin b → List 𝕍) (fan : V → Fin 3 → 𝕍)
    (d : BDart V t) : ℂ :=
  z (bLabel j t fan d).1 - z (bLabel j t fan d).2

/-- **A half-plane web** in the positive half-plane `Re ≥ 0` with `b` boundary vertices.  The boundary
vertex number `a` is at `i y_a`, `y_0 > y_1 > …`, and has the half-plane fan `j a :: t a` with at least one
edge; the last vacuum there is the first vacuum at the next boundary vertex.  The interior vertices have
cyclic fans of three vacua. -/
structure BWeb (z : 𝕍 → ℂ) {b : ℕ} (j : Fin b → 𝕍) (t : Fin b → List 𝕍) where
  /-- the interior vertices -/
  V : Type
  /-- the internal edges, that is, those with two ends -/
  E : Type
  [finV : Fintype V]
  [finE : Fintype E]
  /-- the heights of the boundary vertices -/
  y : Fin b → ℝ
  /-- the position of an interior vertex -/
  pos : V → ℂ
  /-- the cyclic fan at an interior vertex -/
  fan : V → Fin 3 → 𝕍
  /-- the two ends of an internal edge -/
  e₁ : E → BDart V t
  /-- the two ends of an internal edge -/
  e₂ : E → BDart V t
  y_anti : StrictAnti y
  isFan : ∀ a, IsFan z (j a) (t a)
  ne_nil : ∀ a, t a ≠ []
  /-- the region between two neighbouring boundary vertices has one vacuum -/
  chain : ∀ a a' : Fin b, a.1 + 1 = a'.1 → last (j a) (t a) = j a'
  pos_re : ∀ v, 0 < (pos v).re
  cyclic : ∀ v, IsCyclicFan z (fan v 0) (fan v 1) (fan v 2)
  /-- every dart belongs to at most one internal edge, and to one end of it -/
  inj : Function.Injective (Sum.elim e₁ e₂)
  /-- the vacua on the two sides of an internal edge are the same at both ends -/
  label : ∀ x, bLabel j t fan (e₂ x) = (bLabel j t fan (e₁ x)).swap
  /-- an internal edge with `j` on the left and `k` on the right is parallel to `z_(jk)` -/
  parallel : ∀ x, ∃ r : ℝ, 0 < r ∧
    bBase t y pos (e₂ x) = bBase t y pos (e₁ x) + r * bDir z j t fan (e₁ x)
  /-- the other edges go to infinity inside the half-plane -/
  external : ∀ d, d ∉ Set.range (Sum.elim e₁ e₂) → 0 < (bDir z j t fan d).re

namespace BWeb
variable {z : 𝕍 → ℂ} {b : ℕ} {j : Fin b → 𝕍} {t : Fin b → List 𝕍} (W : BWeb z j t)

attribute [instance] BWeb.finV BWeb.finE

/-- `d(u) = 2`, where `d(u) = 2 V_i + V_∂ - E` is GMW (2.20), and `V_∂ = b`. -/
def Taut : Prop := (2 * Fintype.card W.V + b : ℤ) - Fintype.card W.E = 2

/-- The external darts. -/
abbrev Ext : Type := {d : BDart W.V t // d ∉ Set.range (Sum.elim W.e₁ W.e₂)}

/-- The label of a dart. -/
abbrev lab (d : BDart W.V t) : 𝕍 × 𝕍 := bLabel j t W.fan d

/-- The vertex of a dart. -/
noncomputable abbrev base (d : BDart W.V t) : ℂ := bBase t W.y W.pos d

/-- The direction of a dart. -/
abbrev dir (d : BDart W.V t) : ℂ := bDir z j t W.fan d

/-- **Counting the ends of the edges.** -/
lemma card_ext : 3 * Fintype.card W.V + ∑ a, (t a).length =
    2 * Fintype.card W.E + Nat.card W.Ext := by
  classical
  have h1 : Fintype.card (BDart W.V t) = ∑ a, (t a).length + Fintype.card W.V * 3 := by
    simp [BDart]
  have h2 : Fintype.card (Set.range (Sum.elim W.e₁ W.e₂)) = Fintype.card W.E + Fintype.card W.E := by
    rw [Set.card_range_of_injective W.inj, Fintype.card_sum]
  have h3 := Fintype.card_subtype_compl (fun d => d ∈ Set.range (Sum.elim W.e₁ W.e₂))
  have h4 : Nat.card W.Ext = Fintype.card {d // ¬ d ∈ Set.range (Sum.elim W.e₁ W.e₂)} :=
    Nat.card_eq_fintype_card
  have h5 := Fintype.card_subtype_le (fun d => d ∈ Set.range (Sum.elim W.e₁ W.e₂))
  have h6 : Fintype.card {d // d ∈ Set.range (Sum.elim W.e₁ W.e₂)} =
      Fintype.card W.E + Fintype.card W.E := h2
  omega

/-- The internal edge `x` has the ends `d` and `d'`. -/
def Joins (x : W.E) (d d' : BDart W.V t) : Prop :=
  (W.e₁ x = d ∧ W.e₂ x = d') ∨ (W.e₂ x = d ∧ W.e₁ x = d')

variable {W}

lemma Joins.symm {x : W.E} {d d' : BDart W.V t} (h : W.Joins x d d') : W.Joins x d' d := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

lemma Joins.mem {x : W.E} {d d' : BDart W.V t} (h : W.Joins x d d') :
    d ∈ Set.range (Sum.elim W.e₁ W.e₂) := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr x, rfl⟩

lemma Joins.label {x : W.E} {d d' : BDart W.V t} (h : W.Joins x d d') :
    W.lab d' = (W.lab d).swap := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact W.label x
  · change _ = (bLabel j t W.fan (W.e₂ x)).swap
    rw [W.label x, Prod.swap_swap]

lemma Joins.pos {x : W.E} {d d' : BDart W.V t} (h : W.Joins x d d') :
    ∃ r : ℝ, 0 < r ∧ W.base d' = W.base d + r * W.dir d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact W.parallel x
  · obtain ⟨r, hr, h⟩ := W.parallel x
    refine ⟨r, hr, ?_⟩
    have h2 : bDir z j t W.fan (W.e₂ x) = -bDir z j t W.fan (W.e₁ x) := by
      rw [bDir, bDir, W.label x]; simp
    change _ = bBase t W.y W.pos (W.e₂ x) + _ * bDir z j t W.fan (W.e₂ x)
    rw [h, h2]
    ring

/-- A dart belongs to one internal edge only. -/
lemma Joins.unique {x x' : W.E} {d d' d'' : BDart W.V t} (h : W.Joins x d d') (h' : W.Joins x' d d'') :
    x = x' := by
  have h1 : ∃ q : W.E ⊕ W.E, Sum.elim W.e₁ W.e₂ q = d ∧ (q = .inl x ∨ q = .inr x) := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨.inl x, rfl, Or.inl rfl⟩
    · exact ⟨.inr x, rfl, Or.inr rfl⟩
  have h2 : ∃ q : W.E ⊕ W.E, Sum.elim W.e₁ W.e₂ q = d ∧ (q = .inl x' ∨ q = .inr x') := by
    rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨.inl x', rfl, Or.inl rfl⟩
    · exact ⟨.inr x', rfl, Or.inr rfl⟩
  obtain ⟨q, h3, h4⟩ := h1
  obtain ⟨q', h5, h6⟩ := h2
  obtain rfl := W.inj (h3.trans h5.symm)
  rcases h4 with rfl | rfl <;> rcases h6 with h6 | h6 <;> simp at h6 <;> exact h6

variable (W)

lemma exists_joins (d : BDart W.V t) (hd : d ∈ Set.range (Sum.elim W.e₁ W.e₂)) :
    ∃ x d', W.Joins x d d' := by
  obtain ⟨x | x, rfl⟩ := hd
  · exact ⟨x, W.e₂ x, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨x, W.e₁ x, Or.inr ⟨rfl, rfl⟩⟩

/-- The points of an edge, without its ends: an open segment for an internal edge, an open ray for an
external one. -/
def edgeSet : W.E ⊕ W.Ext → Set ℂ
  | .inl x => {p | ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p = W.base (W.e₁ x) + s * (W.base (W.e₂ x) - W.base (W.e₁ x))}
  | .inr d => {p | ∃ s : ℝ, 0 < s ∧ p = W.base d.1 + s * W.dir d.1}

/-- **The picture is planar**: different vertices are at different points, the edges do not meet, and no
vertex lies on an edge.  (The interior vertices are not on the boundary by `pos_re`, and the boundary
vertices are different by `y_anti`.) -/
structure Planar : Prop where
  pos_injective : Function.Injective W.pos
  disjoint : ∀ x y, x ≠ y → Disjoint (W.edgeSet x) (W.edgeSet y)
  vertex : ∀ x v, W.pos v ∉ W.edgeSet x
  boundary : ∀ x a, (W.y a * Complex.I : ℂ) ∉ W.edgeSet x

end BWeb

end defs

/-! ### The area form and the sides of concatenated fans -/

/-- The area form: `Clockwise u v` means `0 < crs u v`. -/
def crs (u v : ℂ) : ℝ := u.im * v.re - u.re * v.im

lemma crs_pos_iff {u v : ℂ} : Clockwise u v ↔ 0 < crs u v := clockwise_iff
lemma crs_add (u v w : ℂ) : crs u (v + w) = crs u v + crs u w := by simp [crs]; ring
lemma crs_sub (u v w : ℂ) : crs u (v - w) = crs u v - crs u w := by simp [crs]; ring
lemma crs_smul (u v : ℂ) (s : ℝ) : crs u (s * v) = s * crs u v := by simp [crs]; ring
lemma crs_self (u : ℂ) : crs u u = 0 := by simp [crs]; ring
lemma crs_zero (u : ℂ) : crs u 0 = 0 := by simp [crs]
lemma crs_swap (u v : ℂ) : crs u v = -crs v u := by simp [crs]; ring
lemma crs_neg_neg (u v : ℂ) : crs (-u) (-v) = crs u v := by simp [crs]
lemma crs_I (u : ℂ) : crs u Complex.I = -u.re := by simp [crs]
lemma crs_mul_I (u : ℂ) (s : ℝ) : crs u (s * Complex.I) = -(s * u.re) := by
  rw [crs_smul, crs_I]; ring

section lists
variable {𝕍 : Type}

lemma last_eq_getElem (i : 𝕍) (t : List 𝕍) : last i t = (i :: t)[t.length]'(by simp) := by
  rw [last, List.getLast_eq_getElem]; simp

lemma last_append_ne (i : 𝕍) (t₁ t₂ : List 𝕍) : last i (t₁ ++ t₂) = last (last i t₁) t₂ := by
  induction t₁ generalizing i with
  | nil => rfl
  | cons a t₁ ih => rw [List.cons_append, last_cons, last_cons, ih]

/-- The first edges of a concatenated sequence. -/
lemma sides_append_left (i : 𝕍) (t₁ t₂ : List 𝕍) (k : ℕ) (hk : k < t₁.length)
    (hk' : k < (t₁ ++ t₂).length) : sides i (t₁ ++ t₂) ⟨k, hk'⟩ = sides i t₁ ⟨k, hk⟩ := by
  refine Prod.ext ?_ ?_
  · change (i :: (t₁ ++ t₂))[k]'_ = (i :: t₁)[k]'_
    rcases k with _ | k
    · rfl
    · rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_append_left]
  · exact List.getElem_append_left hk

/-- The last edges of a concatenated sequence. -/
lemma sides_append_right (i : 𝕍) (t₁ t₂ : List 𝕍) (k : ℕ) (hk : k < t₂.length)
    (hk' : t₁.length + k < (t₁ ++ t₂).length) :
    sides i (t₁ ++ t₂) ⟨t₁.length + k, hk'⟩ = sides (last i t₁) t₂ ⟨k, hk⟩ := by
  refine Prod.ext ?_ ?_
  · change (i :: (t₁ ++ t₂))[t₁.length + k]'_ = (last i t₁ :: t₂)[k]'_
    rcases k with _ | k
    · change _ = last i t₁
      rw [last_eq_getElem]
      rcases t₁ with _ | ⟨a, t₁⟩
      · rfl
      · simp only [List.length_cons, Nat.add_zero, List.getElem_cons_succ]
        exact List.getElem_append_left (as := a :: t₁) (bs := t₂) (by simp)
    · rw [List.getElem_cons_succ]
      change (t₁ ++ t₂)[t₁.length + k]'_ = _
      rw [List.getElem_append_right (by omega)]
      simp
  · change (t₁ ++ t₂)[t₁.length + k]'_ = t₂[k]
    rw [List.getElem_append_right (by omega)]
    simp

/-- After the first edge the first vacuum does not matter. -/
lemma sides_succ (i j : 𝕍) (t : List 𝕍) (k : ℕ) (hk : k + 1 < t.length) :
    sides i t ⟨k + 1, hk⟩ = sides j t ⟨k + 1, hk⟩ := rfl

/-- The edges of a sequence without its last vacuum. -/
lemma sides_dropLast (i : 𝕍) (t : List 𝕍) (k : ℕ) (hk : k < t.dropLast.length) :
    sides i t.dropLast ⟨k, hk⟩ = sides i t ⟨k, by simp at hk; omega⟩ := by
  refine Prod.ext ?_ ?_
  · change (i :: t.dropLast)[k]'_ = (i :: t)[k]'_
    rcases k with _ | k
    · rfl
    · rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_dropLast]
  · exact List.getElem_dropLast hk

/-- The last edge. -/
lemma sides_last (i x : 𝕍) (l : List 𝕍) (h : l.length < (l ++ [x]).length) :
    sides i (l ++ [x]) ⟨l.length, h⟩ = (last i l, x) :=
  sides_append_right i l [x] 0 (by simp) (by simp)

end lists

end Thimbles.Model
