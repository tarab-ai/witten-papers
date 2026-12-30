/-
Context (true and complete): pure mathematics (cochains on a grid of cells in a half-space, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.9, definitions and geometry. Paper: `papers/hausel-all/hausel-all.tex`, Section 16.3
(file `part2-forms.tex`), the grid with (G1), (G2) and the norm (e:cochnorm) before Lemma 16.3.

* `Cell`, `IsGrid`, `nerve`, `size`, `dim`, `IsBottom`, `cochains`, `δ`, `cn`, `j₁`: the definitions
  of the plan.
* `IsGrid.isCovering`: the cells are a covering by boxes in the sense of the library
  (`BoxFamily.IsCovering`); `IsGrid.meet_iff`: two cells have a common point if and only if all
  sides meet.
* `IsGrid.isCovering_bottom`: the same for the bases of the bottom cells.
* `IsGrid.card_le`: a simplex has at most `(10 / c₁) ^ (m + 1)` vertices.
* `isGrid_fiveCells`: an example with two scales and a simplex with four vertices.

Differences to the paper: `m = 2n` is any natural number; the sides of `Q_a` are at most `s_a`
(`η ≤ 1`); the simplices are the sets of cells which meet pairwise, by the remark after (G2).
-/
import LeanBridge.BoxComplexSum
import LeanBridge.HalfSpaceContraction
import LeanCore.Nerve

open Set MeasureTheory
open scoped ENNReal

namespace LeanBridge.Grid

open LeanCore

variable {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V]

/-- A cell: `Q × [s, 2s]` or, for `bottom = true`, `Q × [0, s]`; `Q = ∏ [lo i, hi i]`. -/
structure Cell (m : ℕ) where
  /-- the lower ends of the sides of `Q` -/
  lo : Fin m → ℝ
  /-- the upper ends of the sides of `Q` -/
  hi : Fin m → ℝ
  /-- the size -/
  s : ℝ
  /-- `true` for a cell over the interval `[0, s]` -/
  bottom : Bool

/-- The lower end of the interval of the last coordinate. -/
def Cell.bot (A : Cell m) : ℝ := if A.bottom then 0 else A.s
/-- The upper end of the interval of the last coordinate. -/
def Cell.top (A : Cell m) : ℝ := if A.bottom then A.s else 2 * A.s

/-- The closed box. -/
def Cell.box (A : Cell m) : Set ((Fin m → ℝ) × ℝ) := Icc A.lo A.hi ×ˢ Icc A.bot A.top

/-- The lower ends of the sides, the last coordinate being `none`. -/
def Cell.low (A : Cell m) : Option (Fin m) → ℝ := fun o => o.elim A.bot A.lo

/-- The upper ends of the sides, the last coordinate being `none`. -/
def Cell.up (A : Cell m) : Option (Fin m) → ℝ := fun o => o.elim A.top A.hi

/-- **A grid** of `D × [0, r]`, `D = ∏ [a i, b i]`, with (G1) and (G2); `m = 2 n`. -/
structure IsGrid (A : V → Cell m) (a b : Fin m → ℝ) (r c₁ : ℝ) : Prop where
  pos : ∀ v, 0 < (A v).s
  cover : ⋃ v, (A v).box = Icc a b ×ˢ Icc 0 r
  disjoint : Pairwise fun v w => Disjoint (interior (A v).box) (interior (A w).box)
  side : ∀ v i, c₁ * (A v).s ≤ (A v).hi i - (A v).lo i ∧ (A v).hi i - (A v).lo i ≤ (A v).s
  comparable : ∀ v w, ((A v).box ∩ (A w).box).Nonempty → (A v).s ≤ 2 * (A w).s
  gap : ∀ v w, ¬ ((A v).box ∩ (A w).box).Nonempty → ∃ o,
    (A v).up o + c₁ * max (A v).s (A w).s / 4 ≤ (A w).low o ∨
    (A w).up o + c₁ * max (A v).s (A w).s / 4 ≤ (A v).low o

open Classical in
/-- The nerve: the sets of cells which meet pairwise. -/
noncomputable def nerve (A : V → Cell m) : Nerve V where
  simp := {I | I.Nonempty ∧ ∀ v ∈ I, ∀ w ∈ I, ((A v).box ∩ (A w).box).Nonempty}
  ne := fun _ hI => (Finset.mem_filter.1 hI).2.1
  down := fun _ hI _ hJ hne => Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, fun v hv w hw =>
    (Finset.mem_filter.1 hI).2.2 v (hJ hv) w (hJ hw)⟩

variable {A : V → Cell m} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `s_I`. -/
noncomputable def size (I : (nerve A).S) : ℝ := I.1.inf' ((nerve A).ne _ I.2) fun v => (A v).s

/-- `p(I)`. -/
def dim (I : (nerve A).S) : ℕ := I.1.card - 1

/-- Bottom simplices. -/
def IsBottom (I : (nerve A).S) : Prop := ∀ v ∈ I.1, (A v).bottom = true

/-- The cochains; for `e ≤ 0` those which vanish on the bottom simplices. -/
def cochains (A : V → Cell m) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (e : ℤ) :
    Submodule ℝ ((nerve A).S → E) where
  carrier := {z | e ≤ 0 → ∀ I, IsBottom I → z I = 0}
  add_mem' := fun {_ _} ha hb h I hI => by rw [Pi.add_apply, ha h I hI, hb h I hI, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx h I hI => by rw [Pi.smul_apply, hx h I hI, smul_zero]

/-- The differential of the cochains. -/
noncomputable def δ (A : V → Cell m) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module.End ℝ ((nerve A).S → E) where
  toFun z J := ∑ I, eps I.1 J.1 • z I
  map_add' z w := by ext J; simp [Finset.sum_add_distrib]
  map_smul' c z := by
    ext J
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

/-- `|s^{-t} z|_β`, (e:cochnorm), with `m = 2 n`. -/
noncomputable def cn (e : ℤ) (r : ℝ) (t : ℤ) (β : ℝ) (z : (nerve A).S → E) : ℝ :=
  Real.sqrt (∑ I, size I ^ ((m : ℤ) + 2 * (e - dim I - t)) * (size I / r) ^ (2 * β) * ‖z I‖ ^ 2)

/-- The constant cochain on the vertices. -/
def j₁ (A : V → Cell m) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] ((nerve A).S → E) where
  toFun x I := if I.1.card = 1 then x else 0
  map_add' x y := by
    ext I
    by_cases h : I.1.card = 1 <;> simp only [h, ite_true, ite_false, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext I
    by_cases h : I.1.card = 1 <;>
      simp only [h, ite_true, ite_false, Pi.smul_apply, smul_zero, RingHom.id_apply]

/-! ### The grid as a covering by boxes -/

section Geometry

theorem Cell.mem_box {B : Cell m} {x : (Fin m → ℝ) × ℝ} :
    x ∈ B.box ↔ (∀ i, B.lo i ≤ x.1 i ∧ x.1 i ≤ B.hi i) ∧ B.bot ≤ x.2 ∧ x.2 ≤ B.top := by
  simp only [Cell.box, mem_prod, mem_Icc, Pi.le_def, forall_and]

theorem Cell.top_sub_bot (B : Cell m) : B.top - B.bot = B.s := by
  rw [Cell.top, Cell.bot]
  split_ifs <;> ring

theorem Cell.mem_interior {B : Cell m} {x : (Fin m → ℝ) × ℝ} : x ∈ interior B.box ↔
    (∀ i, x.1 i ∈ Ioo (B.lo i) (B.hi i)) ∧ x.2 ∈ Ioo B.bot B.top := by
  rw [Cell.box, interior_prod_eq, interior_Icc, ← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [interior_Icc, mem_prod, mem_pi, mem_univ, true_implies]

/-- The cells as a family of boxes, the last coordinate being `none`. -/
def boxes (A : V → Cell m) : BoxFamily V (Option (Fin m)) where
  lo v := (A v).low
  hi v := (A v).up
  s v := (A v).s

/-- The bases of the bottom cells as a family of boxes. -/
def bottomBoxes (A : V → Cell m) : BoxFamily {v // (A v).bottom = true} (Fin m) where
  lo v := (A v).lo
  hi v := (A v).hi
  s v := (A v).s

variable {a b : Fin m → ℝ} {r c₁ : ℝ}

namespace IsGrid

variable (h : IsGrid A a b r c₁) (hc : 0 < c₁)
include h hc

omit [Fintype V] [LinearOrder V] in
theorem lo_lt_hi (v : V) (i : Fin m) : (A v).lo i < (A v).hi i := by
  have h1 := mul_pos hc (h.pos v)
  linarith [(h.side v i).1]

omit [Fintype V] [LinearOrder V] hc in
theorem bot_lt_top (v : V) : (A v).bot < (A v).top := by
  linarith [(A v).top_sub_bot, h.pos v]

omit [Fintype V] [LinearOrder V] in
/-- The boxes have a common point if and only if their sides meet. -/
theorem meet_iff (v w : V) : (boxes A).Meet v w ↔ ((A v).box ∩ (A w).box).Nonempty := by
  constructor
  · intro hm
    refine ⟨⟨fun i => max ((A v).lo i) ((A w).lo i), max (A v).bot (A w).bot⟩,
      Cell.mem_box.2 ⟨fun i => ⟨le_max_left _ _, ?_⟩, le_max_left _ _, ?_⟩,
      Cell.mem_box.2 ⟨fun i => ⟨le_max_right _ _, ?_⟩, le_max_right _ _, ?_⟩⟩
    · exact max_le (h.lo_lt_hi hc v i).le (hm (some i)).2
    · exact max_le (h.bot_lt_top v).le (hm none).2
    · exact max_le (hm (some i)).1 (h.lo_lt_hi hc w i).le
    · exact max_le (hm none).1 (h.bot_lt_top w).le
  · rintro ⟨x, hx, hx'⟩ o
    rw [Cell.mem_box] at hx hx'
    cases o with
    | none => exact ⟨hx.2.1.trans hx'.2.2, hx'.2.1.trans hx.2.2⟩
    | some i => exact ⟨(hx.1 i).1.trans (hx'.1 i).2, (hx'.1 i).1.trans (hx.1 i).2⟩

omit [Fintype V] [LinearOrder V] in
theorem subset (v : V) : (∀ i, a i ≤ (A v).lo i ∧ (A v).hi i ≤ b i) ∧ 0 ≤ (A v).bot ∧
    (A v).top ≤ r := by
  have h1 : (A v).box ⊆ Icc a b ×ˢ Icc 0 r := h.cover ▸ subset_iUnion (fun v => (A v).box) v
  have h2 : ((A v).lo, (A v).bot) ∈ (A v).box :=
    Cell.mem_box.2 ⟨fun i => ⟨le_rfl, (h.lo_lt_hi hc v i).le⟩, le_rfl, (h.bot_lt_top v).le⟩
  have h3 : ((A v).hi, (A v).top) ∈ (A v).box :=
    Cell.mem_box.2 ⟨fun i => ⟨(h.lo_lt_hi hc v i).le, le_rfl⟩, (h.bot_lt_top v).le, le_rfl⟩
  exact ⟨fun i => ⟨(h1 h2).1.1 i, (h1 h3).1.2 i⟩, (h1 h2).2.1, (h1 h3).2.2⟩

omit [Fintype V] [LinearOrder V] in
/-- The sizes are at most `r`. -/
theorem s_le (v : V) : (A v).s ≤ r := by
  have h1 := h.subset hc v
  linarith [(A v).top_sub_bot]

omit [Fintype V] [LinearOrder V] in
/-- **The cells of a grid** are a covering by boxes. -/
theorem isCovering (hc' : c₁ ≤ 1) :
    (boxes A).IsCovering (fun o => o.elim 0 a) (fun o => o.elim r b) c₁ where
  c_pos := hc
  c_le_one := hc'
  pos := h.pos
  subset v o := by
    have h1 := h.subset hc v
    cases o with
    | none => exact h1.2
    | some i => exact h1.1 i
  cover x hx := by
    have h1 : ((fun i => x (some i)), x none) ∈ ⋃ v, (A v).box := by
      rw [h.cover]
      exact ⟨⟨fun i => (hx (some i)).1, fun i => (hx (some i)).2⟩, hx none⟩
    obtain ⟨v, hv⟩ := mem_iUnion.1 h1
    refine ⟨v, fun o => ?_⟩
    cases o with
    | none => exact (Cell.mem_box.1 hv).2
    | some i => exact (Cell.mem_box.1 hv).1 i
  disjoint v w hvw x hx hx' := by
    have h1 : ((fun i => x (some i)), x none) ∈ interior (A v).box :=
      Cell.mem_interior.2 ⟨fun i => hx (some i), hx none⟩
    have h2 : ((fun i => x (some i)), x none) ∈ interior (A w).box :=
      Cell.mem_interior.2 ⟨fun i => hx' (some i), hx' none⟩
    exact Set.disjoint_left.1 (h.disjoint hvw) h1 h2
  side v o := by
    cases o with
    | none =>
      change c₁ * (A v).s ≤ (A v).top - (A v).bot ∧ (A v).top - (A v).bot ≤ (A v).s
      rw [Cell.top_sub_bot]
      exact ⟨mul_le_of_le_one_left (h.pos v).le hc', le_rfl⟩
    | some i => exact h.side v i
  comparable v w hm := h.comparable v w ((h.meet_iff hc v w).1 hm)
  gap v w hm := h.gap v w fun h1 => hm ((h.meet_iff hc v w).2 h1)

omit [Fintype V] [LinearOrder V] in
/-- Two bottom cells meet if and only if their bases meet. -/
theorem meet_bottom_iff (v w : {v // (A v).bottom = true}) :
    (bottomBoxes A).Meet v w ↔ (boxes A).Meet v.1 w.1 := by
  refine ⟨fun hm o => ?_, fun hm i => hm (some i)⟩
  cases o with
  | none =>
    have h1 := h.pos v.1
    have h2 := h.pos w.1
    change (A v.1).bot ≤ (A w.1).top ∧ (A w.1).bot ≤ (A v.1).top
    simp only [Cell.bot, Cell.top, v.2, w.2, ite_true]
    exact ⟨h2.le, h1.le⟩
  | some i => exact hm i

omit [Fintype V] [LinearOrder V] in
/-- **The bases of the bottom cells** are a covering by boxes. -/
theorem isCovering_bottom (hc' : c₁ ≤ 1) (hr : 0 ≤ r) : (bottomBoxes A).IsCovering a b c₁ where
  c_pos := hc
  c_le_one := hc'
  pos v := h.pos v.1
  subset v := (h.subset hc v.1).1
  cover x hx := by
    have h1 : (x, (0 : ℝ)) ∈ ⋃ v, (A v).box := by
      rw [h.cover]
      exact ⟨⟨fun i => (hx i).1, fun i => (hx i).2⟩, le_rfl, hr⟩
    obtain ⟨v, hv⟩ := mem_iUnion.1 h1
    have h2 := Cell.mem_box.1 hv
    refine ⟨⟨v, ?_⟩, h2.1⟩
    by_contra h3
    have h4 : (A v).bot ≤ 0 := h2.2.1
    rw [Cell.bot, ite_eq_right h3] at h4
    exact absurd (h.pos v) h4.not_gt
  disjoint v w hvw x hx hx' := by
    have h1 := h.pos v.1
    have h2 := h.pos w.1
    have h3 := lt_min h1 h2
    have h4 : (x, min (A v.1).s (A w.1).s / 2) ∈ interior (A v.1).box := by
      refine Cell.mem_interior.2 ⟨hx, ?_⟩
      simp only [Cell.bot, Cell.top, v.2, ite_true]
      exact ⟨by linarith, by linarith [min_le_left (A v.1).s (A w.1).s]⟩
    have h5 : (x, min (A v.1).s (A w.1).s / 2) ∈ interior (A w.1).box := by
      refine Cell.mem_interior.2 ⟨hx', ?_⟩
      simp only [Cell.bot, Cell.top, w.2, ite_true]
      exact ⟨by linarith, by linarith [min_le_right (A v.1).s (A w.1).s]⟩
    exact Set.disjoint_left.1 (h.disjoint fun h' => hvw (Subtype.ext h')) h4 h5
  side v i := h.side v.1 i
  comparable v w hm := (h.isCovering hc hc').comparable v.1 w.1
    ((h.meet_bottom_iff hc v w).1 hm)
  gap v w hm := by
    obtain ⟨o, ho⟩ := (h.isCovering hc hc').gap v.1 w.1 fun h1 => hm
      ((h.meet_bottom_iff hc v w).2 h1)
    cases o with
    | none =>
      exfalso
      have h1 := h.pos v.1
      have h2 := h.pos w.1
      have h3 := mul_pos hc (lt_max_of_lt_left h1 : 0 < max (A v.1).s (A w.1).s)
      change (A v.1).top + c₁ * max (A v.1).s (A w.1).s / 4 ≤ (A w.1).bot ∨
        (A w.1).top + c₁ * max (A v.1).s (A w.1).s / 4 ≤ (A v.1).bot at ho
      simp only [Cell.bot, Cell.top, v.2, w.2, ite_true] at ho
      rcases ho with ho | ho <;> linarith
    | some i => exact ⟨i, ho⟩

/-- **The number of the vertices of a simplex is bounded** by a number which depends on `m` and
`c₁` only. -/
theorem card_le (hc' : c₁ ≤ 1) (I : (nerve A).S) : (I.1.card : ℝ) ≤ (10 / c₁) ^ (m + 1) := by
  classical
  have h1 := (Finset.mem_filter.1 I.2).2
  obtain ⟨v, hv⟩ := h1.1
  have h2 := (h.isCovering hc hc').card_meet_le v
  rw [Fintype.card_option, Fintype.card_fin] at h2
  refine (Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)).trans h2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ w, (h.meet_iff hc v w).2 (h1.2 v hv w hw)⟩

end IsGrid

end Geometry

/-! ### An example -/

/-- An example with two scales: a shell cell of size `1/2` over two shell cells and two bottom cells
of size `1/4`, on `[0, 1/2] × [0, 1]`. -/
noncomputable def fiveCells : Fin 5 → Cell 1 :=
  ![⟨fun _ => 0, fun _ => 1 / 2, 1 / 2, false⟩,
    ⟨fun _ => 0, fun _ => 1 / 4, 1 / 4, false⟩, ⟨fun _ => 1 / 4, fun _ => 1 / 2, 1 / 4, false⟩,
    ⟨fun _ => 0, fun _ => 1 / 4, 1 / 4, true⟩, ⟨fun _ => 1 / 4, fun _ => 1 / 2, 1 / 4, true⟩]

theorem isGrid_fiveCells : IsGrid fiveCells (fun _ => 0) (fun _ => 1 / 2) 1 (1 / 2) where
  pos v := by fin_cases v <;> norm_num [fiveCells]
  cover := by
    ext ⟨y, s⟩
    simp only [mem_iUnion, Cell.mem_box, Fin.exists_fin_succ, mem_prod, mem_Icc, Pi.le_def,
      Fin.forall_fin_one]
    simp only [fiveCells, Cell.bot, Cell.top]
    norm_num
    constructor
    · rintro (h | h | h | h | h) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rcases le_total s (1 / 4) with h5 | h5 <;> rcases le_total s (1 / 2) with h6 | h6 <;>
        rcases le_total (y 0) (1 / 4) with h7 | h7
      all_goals first
        | exact .inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        | exact .inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
        | exact .inr (.inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩))
        | exact .inr (.inr (.inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)))
        | exact .inr (.inr (.inr (.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)))
  disjoint v w hvw := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rw [Cell.mem_interior] at hx hx'
    have h1 := hx.1 0
    have h2 := hx'.1 0
    have h3 := hx.2
    have h4 := hx'.2
    clear hx hx'
    simp only [mem_Ioo] at h1 h2 h3 h4
    fin_cases v <;> fin_cases w <;> first
      | exact hvw rfl
      | (simp [fiveCells, Cell.bot, Cell.top] at h1 h2 h3 h4; linarith)
  side v i := by fin_cases v <;> norm_num [fiveCells]
  comparable v w _ := by fin_cases v <;> fin_cases w <;> norm_num [fiveCells]
  gap v w hm := by
    have h1 (s : ℝ) : ¬(((fun _ => 1 / 4, s) : (Fin 1 → ℝ) × ℝ) ∈ (fiveCells v).box ∧
        ((fun _ => 1 / 4, s) : (Fin 1 → ℝ) × ℝ) ∈ (fiveCells w).box) := fun h => hm ⟨_, h⟩
    have h2 := h1 (1 / 4)
    have h3 := h1 (1 / 2)
    clear hm h1
    simp only [Cell.mem_box] at h2 h3
    refine ⟨none, ?_⟩
    fin_cases v <;> fin_cases w <;> first
      | (norm_num [fiveCells, Cell.bot, Cell.top, Cell.low, Cell.up]; done)
      | (norm_num [fiveCells, Cell.bot, Cell.top] at h2; done)
      | norm_num [fiveCells, Cell.bot, Cell.top] at h3

end LeanBridge.Grid
