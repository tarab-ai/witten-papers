/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, coverings by boxes,
in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Step 0 of the proof of Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd
degree (`note-hausel-all/part2-forms.tex`, Section "Step 0: the cells", label `ss:cells`): the
geometry of the sets `O_S(θ')` for a grid of `D × [0, s]`, `D` a box in `Y_x`, and the partition of
unity as functions of `(y, s_P)`.

* `cellLow_none`, `cellUp_none`: the ends of the intervals of `s_P` are `0`, `s_S`, `2 s_S`.
* `GridOn`: a grid with dyadic sizes and the number `θ₁`; an auxiliary list of hypotheses, which
  `Setting.exists_gridOn` proves for admissible boxes.
* `GridOn.isThinPair`: (e:Dpm). `GridOn.nested`: (15.9). `GridOn.vertex`: `O_v ⊂ Y₊`.
* `GridOn.card_le`: the sets `O_v` have a bounded multiplicity.
* `cellRho`: the functions `ρ_v`; `GridOn.abs_cellRho_sub_le`: their Lipschitz constant;
  `GridOn.mem_nerve`, `GridOn.mem_cellO`: their common supports.

Difference to the paper: `ρ_v = ψ_v / max (1, ∑ ψ_w)` is a function on the whole `(y, s_P)`-space,
and it is taken at `max (s_P, s₀)`, `s₀` at most half of the smallest size. So `ρ_v` does not depend
on `s_P` where `s_P ≤ s₀`. On `D̄ × [0, s]` these are the functions of the paper.
-/
import LeanBridge.Induction.Interfaces
import LeanBridge.GridDyadic
import Geomlib.Analysis.BoxCoveringLipschitz

open Set Filter Module
open scoped Topology

namespace LeanBridge.Induction

open LeanCore

variable {M : Type*} [TopologicalSpace M]

/-- The sizes of two cells whose quotient lies between 1 and 2. -/
theorem size_cases {s : ℝ} (hs : 0 < s) {i j : ℕ} (h1 : s / 2 ^ j ≤ s / 2 ^ i)
    (h2 : s / 2 ^ i ≤ 2 * (s / 2 ^ j)) :
    s / 2 ^ i = s / 2 ^ j ∨ s / 2 ^ i = 2 * (s / 2 ^ j) := by
  have h3 : (2 : ℝ) ^ i ≤ 2 ^ j := by
    rwa [div_le_div_iff_of_pos_left hs (by positivity) (by positivity)] at h1
  have h4 : (2 : ℝ) ^ j ≤ 2 ^ (i + 1) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)] at h2
    rw [pow_succ]; nlinarith
  have h5 := (pow_le_pow_iff_right₀ one_lt_two).1 h3
  have h6 := (pow_le_pow_iff_right₀ one_lt_two).1 h4
  rcases h5.eq_or_lt with h7 | h7
  · exact .inl (by rw [h7])
  · obtain rfl : j = i + 1 := by omega
    refine .inr ?_
    rw [pow_succ]; field_simp

section Simplices

variable {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Grid.Cell m} {a b : Fin m → ℝ}
  {s c₁ θ₁ : ℝ} (hA : Grid.IsGrid A a b s c₁) (hc : 0 < c₁)

theorem mem_simp {S : Finset V} : S ∈ (Grid.nerve A).simp ↔
    S.Nonempty ∧ ∀ v ∈ S, ∀ w ∈ S, ((A v).box ∩ (A w).box).Nonempty := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ S))

theorem cellLow_le {S : (Grid.nerve A).S} {v : V} (hv : v ∈ S.1) (o : Option (Fin m)) :
    (A v).low o ≤ cellLow S o ∧ cellUp S o ≤ (A v).up o ∧ Grid.size S ≤ (A v).s := by
  exact ⟨Finset.le_sup' (fun v => (A v).low o) hv, Finset.inf'_le (fun v => (A v).up o) hv,
    Finset.inf'_le (fun v => (A v).s) hv⟩

include hA hc in
/-- The cells of a simplex have a common point. -/
theorem cellLow_le_cellUp (S : (Grid.nerve A).S) (o : Option (Fin m)) :
    cellLow S o ≤ cellUp S o := by
  refine Finset.sup'_le _ _ fun v hv => Finset.le_inf' _ _ fun w hw => ?_
  exact ((hA.meet_iff hc v w).2 ((mem_simp.1 S.2).2 v hv w hw) o).1

include hA in
/-- The sizes of the cells of a simplex are at most `2 s_S`. -/
theorem s_le_size {S : (Grid.nerve A).S} {v : V} (hv : v ∈ S.1) : (A v).s ≤ 2 * Grid.size S := by
  obtain ⟨w, hw, h⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).s
  have h1 : Grid.size S = (A w).s := h
  rw [h1]
  exact hA.comparable v w ((mem_simp.1 S.2).2 v hv w hw)

theorem cellTheta_pos (hθ : 0 < θ₁) (S : (Grid.nerve A).S) :
    0 < cellTheta θ₁ S ∧ cellTheta θ₁ S ≤ θ₁ := by
  have h1 : (1 : ℝ) ≤ 32 ^ Grid.dim S := one_le_pow₀ (by norm_num)
  exact ⟨div_pos hθ (by positivity), div_le_self hθ.le h1⟩

theorem cellTheta_lt (hθ : 0 < θ₁) {S S' : (Grid.nerve A).S} (h : S < S') :
    32 * cellTheta θ₁ S' ≤ cellTheta θ₁ S ∧ Grid.size S' ≤ Grid.size S ∧
      ∀ o, cellLow S o ≤ cellLow S' o ∧ cellUp S' o ≤ cellUp S o := by
  have h1 := Finset.card_lt_card (show S.1 ⊂ S'.1 from h)
  have h2 := ((Grid.nerve A).ne _ S.2).card_pos
  have h3 : Grid.dim S + 1 ≤ Grid.dim S' := by rw [Grid.dim, Grid.dim]; omega
  have h4 : S.1 ⊆ S'.1 := h.le
  refine ⟨?_, Finset.inf'_mono _ h4 _, fun o => ⟨Finset.sup'_mono _ h4 _, Finset.inf'_mono _ h4 _⟩⟩
  have h5 : (32 : ℝ) ^ (Grid.dim S + 1) ≤ 32 ^ Grid.dim S' :=
    pow_le_pow_right₀ (by norm_num) h3
  rw [cellTheta, cellTheta, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ] at h5
  nlinarith

variable (hpow : ∀ v, ∃ i : ℕ, (A v).s = s / 2 ^ i) (hs : 0 < s)
include hA hpow hs

theorem cellLow_none (S : (Grid.nerve A).S) (hS : ¬Grid.IsBottom S) :
    cellLow S none = Grid.size S ∨ cellLow S none = 2 * Grid.size S := by
  obtain ⟨w, hw, h1⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).s
  obtain ⟨v, hv, h2⟩ := Finset.exists_mem_eq_sup' ((Grid.nerve A).ne _ S.2) fun v => (A v).low none
  have h1 : Grid.size S = (A w).s := h1
  have h2 : cellLow S none = (A v).bot := h2
  have h3 : (A v).bottom = false := by
    by_contra h3
    refine hS fun u hu => ?_
    by_contra h4
    have h5 := (cellLow_le hu none).1
    rw [h2] at h5
    have h6 : (A u).bot ≤ (A v).bot := h5
    rw [Grid.Cell.bot, Grid.Cell.bot, ite_eq_right h4, ite_eq_left (by simpa using h3)] at h6
    exact absurd (hA.pos u) h6.not_gt
  have h4 : (A v).bot = (A v).s := by rw [Grid.Cell.bot, h3]; rfl
  rw [h2, h4, h1]
  obtain ⟨i, hi⟩ := hpow v
  obtain ⟨j, hj⟩ := hpow w
  have h5 := s_le_size hA hv
  have h6 := (cellLow_le hv none).2.2
  rw [h1, hi, hj] at h5 h6
  rw [hi, hj]
  exact size_cases hs h6 h5

theorem cellUp_none (S : (Grid.nerve A).S) : cellUp S none = Grid.size S ∨
    ¬Grid.IsBottom S ∧ cellUp S none = 2 * Grid.size S := by
  obtain ⟨w, hw, h1⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).s
  obtain ⟨v, hv, h2⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).up none
  have h1 : Grid.size S = (A w).s := h1
  have h2 : cellUp S none = (A v).top := h2
  have h3 : cellUp S none ≤ (A w).top := (cellLow_le hw none).2.1
  have h4 := (cellLow_le hv none).2.2
  have h5 := s_le_size hA hv
  obtain ⟨i, hi⟩ := hpow v
  obtain ⟨j, hj⟩ := hpow w
  have h6 := hA.pos w
  by_cases hS : Grid.IsBottom S
  · have h7 : (A v).top = (A v).s := by rw [Grid.Cell.top, hS v hv]; rfl
    have h8 : (A w).top = (A w).s := by rw [Grid.Cell.top, hS w hw]; rfl
    exact .inl (le_antisymm (by rw [h1, ← h8]; exact h3) (by rw [h2, h7]; exact h4))
  · have h8 : (A w).top ≤ 2 * (A w).s := by rw [Grid.Cell.top]; split_ifs <;> linarith
    rw [h1, hi, hj] at h4 h5
    rw [h2, h1]
    rcases size_cases hs h4 h5 with h7 | h7 <;> rw [← hi, ← hj] at h7
    · rw [Grid.Cell.top]
      split_ifs
      · exact .inl h7
      · exact .inr ⟨hS, by rw [h7]⟩
    · rw [h2, Grid.Cell.top] at h3
      rw [Grid.Cell.top]
      split_ifs at h3 ⊢
      · exact .inr ⟨hS, h7⟩
      · linarith

end Simplices

/-! ### Coordinates of a box -/

section Coordinates

variable {n : ℕ} {D : Box n} {cl : ℝ} (hcl : 0 < cl)
  (hl : ∀ u, cl⁻¹ * ‖u‖ ≤ ‖D.l u‖ ∧ ‖D.l u‖ ≤ cl * ‖u‖)

include hcl hl in
/-- A vector with small coordinates is small. -/
theorem Box.norm_le {u : Y n} {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, |D.l u i| ≤ R) :
    ‖u‖ ≤ cl * ((2 * n : ℕ) * R) := by
  have h1 := (hl u).1
  rw [inv_mul_le_iff₀ hcl] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (Grid.norm_le_mul_of_forall hR h) hcl.le)

include hl in
/-- A small vector has small coordinates. -/
theorem Box.abs_le (u : Y n) (i : Fin (2 * n)) : |D.l u i| ≤ cl * ‖u‖ := by
  exact (PiLp.norm_apply_le (D.l u) i).trans (hl u).2

/-- The point with the coordinates `x`. -/
noncomputable def Box.pt (D : Box n) (x : Fin (2 * n) → ℝ) : Y n :=
  D.y₀ + D.l.symm (WithLp.toLp 2 x)

theorem Box.pt_apply (x : Fin (2 * n) → ℝ) (i : Fin (2 * n)) : D.l (D.pt x - D.y₀) i = x i := by
  rw [Box.pt, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]

theorem Box.pt_coord (y : Y n) : D.pt (fun i => D.l (y - D.y₀) i) = y := by
  have h1 : WithLp.toLp 2 (fun i => D.l (y - D.y₀) i) = D.l (y - D.y₀) := rfl
  rw [Box.pt, h1, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

theorem Box.coord_add (D : Box n) (y z : Y n) (i : Fin (2 * n)) :
    D.l (y - D.y₀) i = D.l (y - z) i + D.l (z - D.y₀) i := by
  rw [← PiLp.add_apply, ← map_add, sub_add_sub_cancel]

end Coordinates

/-! ### The sets `O_S(θ')` for a grid -/

section CellY

variable {n : ℕ} {D : Box n} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Grid.Cell (2 * n)}
  {θ₁ lam : ℝ} {S : (Grid.nerve A).S}

theorem mem_cellY {y : Y n} : y ∈ cellY D θ₁ S lam ↔
    ∀ i, cellLow S (some i) - lam * cellTheta θ₁ S * Grid.size S < D.l (y - D.y₀) i ∧
      D.l (y - D.y₀) i < cellUp S (some i) + lam * cellTheta θ₁ S * Grid.size S := by
  change y ∈ ⋂ i, (fun y => D.l (y - D.y₀) i) ⁻¹' Ioo _ _ ↔ _
  rw [mem_iInter]
  rfl

variable (S lam) in
theorem convex_cellY : Convex ℝ (cellY D θ₁ S lam : Set (Y n)) := by
  refine convex_iInter fun i => ?_
  have h1 : (fun y : Y n => D.l (y - D.y₀) i) ⁻¹'
      Ioo (cellLow S (some i) - lam * cellTheta θ₁ S * Grid.size S)
        (cellUp S (some i) + lam * cellTheta θ₁ S * Grid.size S) =
      (fun y => D.l y i) ⁻¹' Ioo
        (cellLow S (some i) - lam * cellTheta θ₁ S * Grid.size S + D.l D.y₀ i)
        (cellUp S (some i) + lam * cellTheta θ₁ S * Grid.size S + D.l D.y₀ i) := by
    ext y
    simp only [mem_preimage, mem_Ioo, map_sub, PiLp.sub_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h2 : IsLinearMap ℝ fun y : Y n => D.l y i :=
    ⟨fun x y => by rw [map_add, PiLp.add_apply], fun c x => by rw [map_smul, PiLp.smul_apply]⟩
  rw [h1]
  exact (convex_Ioo _ _).is_linear_preimage h2

end CellY

variable {n : ℕ} (D : Box n) {V : Type*} [Fintype V] [LinearOrder V] (A : V → Grid.Cell (2 * n))

/-- A grid of `D × [0, s]` with sides `≤ η s_v` and dyadic sizes, and the number `θ₁` which is small
against `c₁` and `θ`. -/
structure GridOn (s η c₁ θ₁ θ cl : ℝ) (N : ℕ) : Prop where
  grid : Grid.IsGrid A (fun i => -D.w i) D.w s c₁
  s_pos : 0 < s
  c₁_pos : 0 < c₁
  c₁_le : c₁ ≤ 1
  side : ∀ v j, (A v).hi j - (A v).lo j ≤ η * (A v).s
  pow : ∀ v, ∃ i : ℕ, (A v).s = s / 2 ^ i
  one_le_cl : 1 ≤ cl
  coordinates : ∀ u, cl⁻¹ * ‖u‖ ≤ ‖D.l u‖ ∧ ‖D.l u‖ ≤ cl * ‖u‖
  θ₁_pos : 0 < θ₁
  θ₁_le : 64 * θ₁ ≤ c₁
  θ₁_w : ∀ i, θ₁ * s ≤ θ * D.w i
  θ₁_θ : θ₁ ≤ θ
  dim_le : ∀ S : (Grid.nerve A).S, Grid.dim S ≤ N

namespace GridOn

variable {D A} {s η c₁ θ₁ θ cl : ℝ} {N : ℕ} (G : GridOn D A s η c₁ θ₁ θ cl N)
include G

theorem size_pos (S : (Grid.nerve A).S) : 0 < Grid.size S ∧ Grid.size S ≤ s := by
  obtain ⟨v, hv⟩ := (Grid.nerve A).ne _ S.2
  exact ⟨Grid.size_pos G.grid.pos S, (cellLow_le hv none).2.2.trans (G.grid.s_le G.c₁_pos v)⟩

/-- The numbers `θ_k` lie between `θ₁ / 32 ^ N` and `θ₁`. -/
theorem theta_mem (S : (Grid.nerve A).S) : 0 < cellTheta θ₁ S ∧ θ₁ / 32 ^ N ≤ cellTheta θ₁ S ∧
    cellTheta θ₁ S ≤ θ₁ := by
  obtain ⟨h1, h2⟩ := cellTheta_pos G.θ₁_pos S
  exact ⟨h1, div_le_div_of_nonneg_left G.θ₁_pos.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (G.dim_le S)), h2⟩

theorem cellY_mono (S : (Grid.nerve A).S) {lam lam' : ℝ} (h : lam ≤ lam') :
    cellY D θ₁ S lam ≤ cellY D θ₁ S lam' := by
  intro y hy
  rw [mem_cellY] at hy ⊢
  have h1 : lam * cellTheta θ₁ S * Grid.size S ≤ lam' * cellTheta θ₁ S * Grid.size S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (G.theta_mem S).1.le)
      (G.size_pos S).1.le
  exact fun i => ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

theorem cellY_le (S : (Grid.nerve A).S) {lam : ℝ} (h : lam ≤ 1) :
    cellY D θ₁ S lam ≤ D.dil (1 + θ) := by
  refine (G.cellY_mono S h).trans fun y hy => ?_
  rw [mem_cellY] at hy
  refine Box.mem_dil.2 fun i => ?_
  obtain ⟨v, hv⟩ := (Grid.nerve A).ne _ S.2
  have h1 := (G.grid.subset G.c₁_pos v).1 i
  have h2 := cellLow_le hv (some i)
  have h3 := hy i
  obtain ⟨h4, h5⟩ := G.size_pos S
  obtain ⟨h6, -, h7⟩ := G.theta_mem S
  have h8 : 1 * cellTheta θ₁ S * Grid.size S ≤ θ₁ * s := by
    rw [one_mul]; exact mul_le_mul h7 h5 h4.le G.θ₁_pos.le
  have h9 := G.θ₁_w i
  have h10 : -D.w i ≤ cellLow S (some i) := h1.1.trans h2.1
  have h11 : cellUp S (some i) ≤ D.w i := h2.2.1.trans h1.2
  rw [abs_lt]
  constructor <;> linarith

/-- Every point of the `y`-part of `O_S(θ_k)` is near to a point which lies under all cells. -/
theorem exists_near {S : (Grid.nerve A).S} {y : Y n} (hy : y ∈ cellY D θ₁ S 1) : ∃ y' : Y n,
    (∀ v ∈ S.1, ∀ i, D.l (y' - D.y₀) i ∈ Icc ((A v).lo i) ((A v).hi i)) ∧
      ‖y - y'‖ ≤ cl * ((2 * n : ℕ) * (θ₁ * Grid.size S)) := by
  have h1 (i : Fin (2 * n)) := cellLow_le_cellUp G.grid G.c₁_pos S (some i)
  rw [mem_cellY] at hy
  refine ⟨D.pt fun i => max (cellLow S (some i)) (min (D.l (y - D.y₀) i) (cellUp S (some i))),
    fun v hv i => ?_, Box.norm_le (by linarith [G.one_le_cl]) G.coordinates
      (mul_nonneg G.θ₁_pos.le (G.size_pos S).1.le) fun i => ?_⟩
  · rw [Box.pt_apply]
    exact ⟨(cellLow_le hv (some i)).1.trans (le_max_left _ _),
      (max_le (h1 i) (min_le_right _ _)).trans (cellLow_le hv (some i)).2.1⟩
  · have h2 := D.coord_add y (D.pt fun i => max (cellLow S (some i))
      (min (D.l (y - D.y₀) i) (cellUp S (some i)))) i
    rw [Box.pt_apply] at h2
    have h3 := hy i
    have h4 : 1 * cellTheta θ₁ S * Grid.size S ≤ θ₁ * Grid.size S := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_right (G.theta_mem S).2.2 (G.size_pos S).1.le
    have h5 : 0 < θ₁ * Grid.size S := mul_pos G.θ₁_pos (G.size_pos S).1
    have h6 := h1 i
    have h7 : max (cellLow S (some i)) (min (D.l (y - D.y₀) i) (cellUp S (some i))) ≤
        D.l (y - D.y₀) i + θ₁ * Grid.size S :=
      max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    have h8 : D.l (y - D.y₀) i - θ₁ * Grid.size S ≤
        max (cellLow S (some i)) (min (D.l (y - D.y₀) i) (cellUp S (some i))) :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    rw [abs_le]
    constructor <;> linarith

/-- `s_S ≤ cellUp S none ≤ 2 s_S`, and `0 ≤ cellLow S none`; if `S` is not a bottom simplex,
`s_S ≤ cellLow S none`. -/
theorem none_mem (S : (Grid.nerve A).S) : Grid.size S ≤ cellUp S none ∧
    cellUp S none ≤ 2 * Grid.size S ∧ 0 ≤ cellLow S none ∧
      (¬Grid.IsBottom S → Grid.size S ≤ cellLow S none) := by
  have hs := (G.size_pos S).1
  have h1 := cellUp_none G.grid G.pow G.s_pos S
  refine ⟨?_, ?_, ?_, fun hS => ?_⟩
  · rcases h1 with h1 | ⟨-, h1⟩ <;> linarith
  · rcases h1 with h1 | ⟨-, h1⟩ <;> linarith
  · obtain ⟨v, hv⟩ := (Grid.nerve A).ne _ S.2
    exact (G.grid.subset G.c₁_pos v).2.1.trans (cellLow_le hv none).1
  · rcases cellLow_none G.grid G.pow G.s_pos S hS with h2 | h2 <;> linarith

/-- **(e:Dpm)** for the `y`-parts of the sets `O_S(lam θ_k)`. -/
theorem isThinPair {c : Centre n M} {η' : ℝ} (hη : cl * ((2 * n : ℕ) * (η + 2 * θ₁)) ≤ η')
    (hAd : (D.dil (1 + θ) : Set (Y n)) ⊆ c.Ad) (S : (Grid.nerve A).S) {lam lam' : ℝ}
    (h1 : 1 / 2 ≤ lam) (h2 : lam + 1 / 4 ≤ lam') (h3 : lam' ≤ 1) :
    Setting.IsThinPair c (cellY D θ₁ S lam) (cellY D θ₁ S lam') η' (θ₁ / 32 ^ N / (4 * cl))
      (Grid.size S) := by
  have hcl : 0 < cl := by linarith [G.one_le_cl]
  obtain ⟨hs, -⟩ := G.size_pos S
  obtain ⟨ht, ht1, ht2⟩ := G.theta_mem S
  have hts := mul_pos ht hs
  -- a vector of length `< a s_S` has coordinates `< θ_k s_S / 4`
  have key {u : Y n} (hu : ‖u‖ < θ₁ / 32 ^ N / (4 * cl) * Grid.size S) (i : Fin (2 * n)) :
      |D.l u i| < cellTheta θ₁ S * Grid.size S / 4 := by
    refine (Box.abs_le G.coordinates u i).trans_lt ?_
    calc cl * ‖u‖ < cl * (θ₁ / 32 ^ N / (4 * cl) * Grid.size S) := mul_lt_mul_of_pos_left hu hcl
      _ = θ₁ / 32 ^ N * Grid.size S / 4 := by field_simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ht1 hs.le]
  refine ⟨convex_cellY lam S, convex_cellY lam' S, fun y hy => hAd (G.cellY_le S h3 hy),
    fun y hy y' hy' => ?_, ⟨D.pt fun i => cellLow S (some i), fun y hy => ?_⟩, fun y hy => ?_⟩
  · -- the diameter
    have hy1 := mem_cellY.1 (G.cellY_mono S h3 hy)
    have hy2 := mem_cellY.1 (G.cellY_mono S h3 hy')
    obtain ⟨w, hw, h4⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).s
    have h4 : Grid.size S = (A w).s := h4
    have h5 : ‖y - y'‖ ≤ cl * ((2 * n : ℕ) * ((η + 2 * θ₁) * Grid.size S)) := by
      have h6 (i : Fin (2 * n)) : |D.l (y - y') i| ≤ (η + 2 * θ₁) * Grid.size S := by
        have h7 := G.side w i
        have h8 := cellLow_le hw (some i)
        have h9 : (A w).lo i ≤ cellLow S (some i) := h8.1
        have h10 : cellUp S (some i) ≤ (A w).hi i := h8.2.1
        have h11 := mul_le_mul_of_nonneg_right ht2 hs.le
        have h12 := D.coord_add y y' i
        obtain ⟨h13, h14⟩ := hy1 i
        obtain ⟨h15, h16⟩ := hy2 i
        rw [← h4] at h7
        rw [abs_le]
        constructor <;> linarith
      have h7 : 0 ≤ (η + 2 * θ₁) * Grid.size S ∨ 2 * n = 0 := by
        rcases Nat.eq_zero_or_pos (2 * n) with h8 | h8
        · exact .inr h8
        · exact .inl ((abs_nonneg _).trans (h6 ⟨0, h8⟩))
      rcases h7 with h7 | h7
      · exact Box.norm_le hcl G.coordinates h7 h6
      · have h8 : y - y' = 0 := by
          ext i; exact absurd i.2 (by omega)
        have h9 : ((2 * n : ℕ) : ℝ) = 0 := Nat.cast_eq_zero.2 h7
        rw [h8, norm_zero, h9, zero_mul, mul_zero]
    rw [dist_eq_norm]
    refine h5.trans ?_
    calc _ = cl * ((2 * n : ℕ) * (η + 2 * θ₁)) * Grid.size S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη hs.le
  · -- a ball in the smaller set
    refine mem_cellY.2 fun i => ?_
    have h4 := abs_lt.1 (key (mem_ball_iff_norm.1 hy) i)
    have h5 := D.coord_add y (D.pt fun i => cellLow S (some i)) i
    have h6 := cellLow_le_cellUp G.grid G.c₁_pos S (some i)
    have h7 : cellTheta θ₁ S * Grid.size S / 4 ≤ lam * cellTheta θ₁ S * Grid.size S := by
      rw [mul_assoc]; nlinarith
    rw [Box.pt_apply] at h5
    constructor <;> linarith
  · -- the gap
    obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 hy
    rw [dist_eq_norm] at hd
    have hz' := mem_cellY.1 hz
    refine mem_cellY.2 fun i => ?_
    have h4 := abs_lt.1 (key hd i)
    have h5 := D.coord_add y z i
    have h6 := hz' i
    have h7 : lam * cellTheta θ₁ S * Grid.size S + cellTheta θ₁ S * Grid.size S / 4 ≤
        lam' * cellTheta θ₁ S * Grid.size S := by
      rw [mul_assoc, mul_assoc]; nlinarith
    constructor <;> linarith

/-- (15.9) -/
theorem nested (c : Centre n M) {S S' : (Grid.nerve A).S} (h : S < S') :
    cellO D θ₁ c S' 1 ≤ cellO D θ₁ c S (1 / 2) := by
  obtain ⟨h1, h2, h3⟩ := cellTheta_lt G.θ₁_pos h
  obtain ⟨hs, -⟩ := G.size_pos S
  obtain ⟨hs', -⟩ := G.size_pos S'
  obtain ⟨ht, -, ht1⟩ := G.theta_mem S
  obtain ⟨ht', -, -⟩ := G.theta_mem S'
  have hy : cellY D θ₁ S' 1 ≤ cellY D θ₁ S (1 / 2) := fun y hy => by
    rw [mem_cellY] at hy ⊢
    have h4 : 1 * cellTheta θ₁ S' * Grid.size S' ≤ 1 / 2 * cellTheta θ₁ S * Grid.size S :=
      mul_le_mul (by linarith) h2 hs'.le (by positivity)
    exact fun i => ⟨by linarith [(hy i).1, (h3 (some i)).1],
      by linarith [(hy i).2, (h3 (some i)).2]⟩
  obtain ⟨h4, h5⟩ := h3 none
  obtain ⟨h6, -, h7, -⟩ := G.none_mem S'
  obtain ⟨-, -, h8, -⟩ := G.none_mem S
  have hup : (1 + 1 * cellTheta θ₁ S') * cellUp S' none ≤
      (1 + 1 / 2 * cellTheta θ₁ S) * cellUp S none :=
    mul_le_mul (by linarith) h5 (by linarith) (by positivity)
  by_cases hS' : Grid.IsBottom S'
  · rw [cellO_bottom hS', cellO_bottom (isBottom_of_lt h.le hS')]
    exact Centre.bo_mono hy hup
  rw [cellO_shell hS']
  by_cases hS : Grid.IsBottom S
  · rw [cellO_bottom hS]
    exact Centre.sh_le_bo hy hup
  · rw [cellO_shell hS]
    refine Centre.sh_mono hy (mul_le_mul (by linarith) h4 h8 ?_) hup
    linarith [G.θ₁_le, G.c₁_le]

theorem vertex (c : Centre n M) (S : (Grid.nerve A).S) :
    cellO D θ₁ c S 1 ≤ c.bo (D.dil (1 + θ)) ((1 + θ) * s) := by
  obtain ⟨hs, hs1⟩ := G.size_pos S
  obtain ⟨ht, -, ht1⟩ := G.theta_mem S
  obtain ⟨v, hv⟩ := (Grid.nerve A).ne _ S.2
  have h1 : cellUp S none ≤ s := (cellLow_le hv none).2.1.trans (G.grid.subset G.c₁_pos v).2.2
  have h2 := G.θ₁_θ
  have h3 : (1 + 1 * cellTheta θ₁ S) * cellUp S none ≤ (1 + θ) * s :=
    mul_le_mul (by linarith) h1 (hs.le.trans (G.none_mem S).1) (by linarith)
  by_cases hS : Grid.IsBottom S
  · rw [cellO_bottom hS]
    exact Centre.bo_mono (G.cellY_le S le_rfl) h3
  · rw [cellO_shell hS]
    exact Centre.sh_le_bo (G.cellY_le S le_rfl) h3

/-- A point of `O_v` lies in the enlarged cell. -/
theorem mem_big_of_mem_cellO {c : Centre n M} (hs : ∀ m ∈ c.U, 0 ≤ c.sP m) {m : M}
    {S : (Grid.nerve A).S} (hm : m ∈ cellO D θ₁ c S 1) {v : V} (hv : v ∈ S.1) :
    (fun o : Option (Fin (2 * n)) => o.elim (c.sP m) fun i => D.l (c.y m - D.y₀) i) ∈
      (Grid.boxes A).big c₁ v := by
  obtain ⟨hs0, -⟩ := G.size_pos S
  obtain ⟨ht, -, ht1⟩ := G.theta_mem S
  have h0 := G.θ₁_le
  have h1 := G.grid.pos v
  have h2 := (cellLow_le hv none).2.2
  have h3 : 1 * cellTheta θ₁ S * Grid.size S ≤ θ₁ * (A v).s := by
    rw [one_mul]; exact mul_le_mul ht1 h2 hs0.le G.θ₁_pos.le
  have h4 := mul_le_mul_of_nonneg_right h0 h1.le
  have h5 := mul_pos G.θ₁_pos h1
  have hy : c.y m ∈ cellY D θ₁ S 1 ∧ m ∈ c.U ∧ c.sP m < (1 + 1 * cellTheta θ₁ S) * cellUp S none ∧
      (¬Grid.IsBottom S → (1 - 1 * cellTheta θ₁ S) * cellLow S none < c.sP m) := by
    by_cases hS : Grid.IsBottom S
    · rw [cellO_bottom hS, Centre.mem_bo] at hm
      exact ⟨hm.2.1, hm.1, hm.2.2, absurd hS⟩
    · rw [cellO_shell hS, Centre.mem_sh] at hm
      exact ⟨hm.2.1, hm.1, hm.2.2.2, fun _ => hm.2.2.1⟩
  obtain ⟨h6, h7, h8, h9⟩ := hy
  rintro (_ | i)
  · change (A v).bot - c₁ * (A v).s / 16 < c.sP m ∧ c.sP m < (A v).top + c₁ * (A v).s / 16
    obtain ⟨h10, h11, h12, -⟩ := G.none_mem S
    have h13 : cellUp S none ≤ (A v).top := (cellLow_le hv none).2.1
    have h14 : (A v).bot ≤ cellLow S none := (cellLow_le hv none).1
    constructor
    · by_cases hS : Grid.IsBottom S
      · have h15 : (A v).bot = 0 := by rw [Grid.Cell.bot, hS v hv]; rfl
        rw [h15]
        linarith [hs m h7]
      · have h15 : cellLow S none ≤ 2 * Grid.size S := (cellLow_le_cellUp G.grid G.c₁_pos S
          none).trans h11
        have h16 := h9 hS
        have h17 := mul_le_mul_of_nonneg_left h15 ht.le
        linarith
    · have h15 := mul_le_mul_of_nonneg_left h11 ht.le
      linarith
  · change (A v).lo i - c₁ * (A v).s / 16 < D.l (c.y m - D.y₀) i ∧
      D.l (c.y m - D.y₀) i < (A v).hi i + c₁ * (A v).s / 16
    have h10 := mem_cellY.1 h6 i
    have h11 := cellLow_le hv (some i)
    have h12 : (A v).lo i ≤ cellLow S (some i) := h11.1
    have h13 : cellUp S (some i) ≤ (A v).hi i := h11.2.1
    constructor <;> linarith

/-- **The bounded multiplicity** of the sets `O_v`. -/
theorem card_le (c : Centre n M) (hs : ∀ m ∈ c.U, 0 ≤ c.sP m) (m : M) :
    (Nat.card {S : (Grid.nerve A).S // Grid.dim S = 0 ∧ m ∈ cellO D θ₁ c S 1} : ℝ) ≤
      (10 / c₁) ^ (2 * n + 1) := by
  classical
  have hcov := G.grid.isCovering G.c₁_pos G.c₁_le
  rcases isEmpty_or_nonempty {S : (Grid.nerve A).S // Grid.dim S = 0 ∧ m ∈ cellO D θ₁ c S 1} with
    h | ⟨⟨S₀, hS₀⟩⟩
  · rw [Nat.card_of_isEmpty, Nat.cast_zero]
    have := G.c₁_pos
    positivity
  obtain ⟨v, hv⟩ := (Grid.nerve A).ne _ S₀.2
  have h1 := hcov.card_meet_le v
  rw [Fintype.card_option, Fintype.card_fin] at h1
  refine (Nat.cast_le.2 ?_).trans h1
  -- the vertex of a simplex
  let f : {S : (Grid.nerve A).S // Grid.dim S = 0 ∧ m ∈ cellO D θ₁ c S 1} →
      {w // w ∈ Finset.univ.filter fun w => (Grid.boxes A).Meet v w} := fun S =>
    ⟨((Grid.nerve A).ne _ S.1.2).choose, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hcov.meet_of_mem_big (G.mem_big_of_mem_cellO hs hS₀.2 hv)
        (G.mem_big_of_mem_cellO hs S.2.2 ((Grid.nerve A).ne _ S.1.2).choose_spec)⟩⟩
  have hf : Function.Injective f := fun S S' h => by
    have key (S : {S : (Grid.nerve A).S // Grid.dim S = 0 ∧ m ∈ cellO D θ₁ c S 1}) :
        S.1.1 = {((Grid.nerve A).ne _ S.1.2).choose} := by
      have h2 := ((Grid.nerve A).ne _ S.1.2).choose_spec
      refine (Finset.eq_singleton_iff_unique_mem.2 ⟨h2, fun w hw => ?_⟩)
      have h3 : S.1.1.card - 1 = 0 := S.2.1
      exact Finset.card_le_one.1 (by omega) _ hw _ h2
    refine Subtype.ext (Subtype.ext ?_)
    rw [key S, key S']
    exact congrArg _ (congrArg Subtype.val h)
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end GridOn

/-! ### The partition of unity -/

/-- The coordinates of `(y, s_P)`, with `max s_P s₀` in place of `s_P`. -/
noncomputable def Box.coord (D : Box n) (s₀ : ℝ) (z : Y n × ℝ) (o : Option (Fin (2 * n))) : ℝ :=
  o.elim (max z.2 s₀) fun i => D.l (z.1 - D.y₀) i

theorem Box.continuous_coord (D : Box n) (s₀ : ℝ) : Continuous (D.coord s₀) := by
  refine continuous_pi fun o => ?_
  cases o with
  | none => exact continuous_snd.max continuous_const
  | some i =>
    change Continuous fun z : Y n × ℝ => D.l (z.1 - D.y₀) i
    fun_prop

/-- The constant in the bound for the functions `ρ_v`. -/
noncomputable def rhoC (m : ℕ) (c' : ℝ) : ℝ :=
  (1 + 2 * (10 / c') ^ (m + 1)) * ((m + 1 : ℕ) * (128 * BoxFamily.transitionBound / c'))

/-- The functions `ρ_v` as functions of `(y, s_P)`. -/
noncomputable def cellRho (c' s₀ : ℝ) (v : V) (z : Y n × ℝ) : ℝ :=
  (Grid.boxes A).lipPart c' v (D.coord s₀ z)

namespace GridOn

variable {D A} {s η c₁ θ₁ θ cl : ℝ} {N : ℕ} (G : GridOn D A s η c₁ θ₁ θ cl N) {c' s₀ : ℝ}
include G

/-- **The Lipschitz constant** of the functions `ρ_v`. -/
theorem abs_cellRho_sub_le (h0 : 0 < c') (h1 : c' ≤ c₁) (v : V) (z z' : Y n × ℝ) :
    |cellRho D A c' s₀ v z - cellRho D A c' s₀ v z'| ≤
      rhoC (2 * n) c' * cl / (A v).s * dist z z' := by
  have h2 := G.one_le_cl
  have hcov := (G.grid.isCovering G.c₁_pos G.c₁_le).mono h0 h1
  have h3 := hcov.abs_lipPart_sub_le v (D.coord s₀ z) (D.coord s₀ z')
  rw [Fintype.card_option, Fintype.card_fin] at h3
  have h4 : dist (D.coord s₀ z) (D.coord s₀ z') ≤ cl * dist z z' := by
    have h5 : 0 ≤ dist z z' := dist_nonneg
    refine (dist_pi_le_iff (by positivity)).2 fun o => ?_
    cases o with
    | none =>
      have h6 := abs_max_sub_max_le_max z.2 s₀ z'.2 s₀
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg (z.2 - z'.2))] at h6
      have h7 : |z.2 - z'.2| ≤ dist z z' := le_max_right (dist z.1 z'.1) (dist z.2 z'.2)
      exact (h6.trans h7).trans (le_mul_of_one_le_left h5 h2)
    | some i =>
      have h6 := Box.abs_le G.coordinates (z.1 - z'.1) i
      have h7 : ‖z.1 - z'.1‖ ≤ dist z z' := by
        rw [← dist_eq_norm]; exact le_max_left (dist z.1 z'.1) (dist z.2 z'.2)
      have h8 : D.l (z.1 - D.y₀) i - D.l (z'.1 - D.y₀) i = D.l (z.1 - z'.1) i := by
        rw [D.coord_add z.1 z'.1 i]; ring
      change |D.l (z.1 - D.y₀) i - D.l (z'.1 - D.y₀) i| ≤ _
      rw [h8]
      exact h6.trans (mul_le_mul_of_nonneg_left h7 (by linarith))
  have h5 : 0 ≤ rhoC (2 * n) c' / (A v).s := by
    have := BoxFamily.transitionBound_nonneg
    have := G.grid.pos v
    rw [rhoC]; positivity
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 h5).trans_eq ?_)
  ring

theorem sum_cellRho (h0 : 0 < c') (h1 : c' ≤ c₁) (hs₀ : 0 ≤ s₀) (hs₀' : s₀ ≤ s) {z : Y n × ℝ}
    (hz : z.1 ∈ D.dil 1) (hz' : z.2 ≤ s) : ∑ v, cellRho D A c' s₀ v z = 1 := by
  refine ((G.grid.isCovering G.c₁_pos G.c₁_le).mono h0 h1).sum_lipPart fun o => ?_
  cases o with
  | none => exact ⟨le_max_of_le_right hs₀, max_le hz' hs₀'⟩
  | some i =>
    have h2 := abs_lt.1 (Box.mem_dil.1 hz i)
    rw [one_mul] at h2
    exact ⟨h2.1.le, h2.2.le⟩

/-- The support of `ρ_v` lies in the enlarged cell. -/
theorem coord_mem_big (h0 : 0 < c') {v : V} {z : Y n × ℝ}
    (hz : z ∈ tsupport (cellRho D A c' s₀ v)) : D.coord s₀ z ∈ (Grid.boxes A).big c' v := by
  have h1 := tsupport_comp_subset_preimage ((Grid.boxes A).lipPart c' v) (D.continuous_coord s₀) hz
  exact BoxFamily.tsupport_lipPart_subset (mul_pos h0 (G.grid.pos v)) h1

/-- The common support of the functions `ρ_v`, `v ∈ S`. -/
theorem mem_nerve (h0 : 0 < c') (h1 : c' ≤ c₁) {S : Finset V} (hS : S.Nonempty) {z : Y n × ℝ}
    (hz : ∀ v ∈ S, z ∈ tsupport (cellRho D A c' s₀ v)) : S ∈ (Grid.nerve A).simp := by
  have hcov := G.grid.isCovering G.c₁_pos G.c₁_le
  refine mem_simp.2 ⟨hS, fun v hv w hw => (G.grid.meet_iff G.c₁_pos v w).1 ?_⟩
  exact (hcov.mono h0 h1).meet_of_mem_big (G.coord_mem_big h0 (hz v hv))
    (G.coord_mem_big h0 (hz w hw))

/-- If a point lies in the supports of all `ρ_v`, `v ∈ S`, it lies in `O_S(θ_k / 2)`. -/
theorem mem_cellO (h0 : 0 < c') (h1 : c' ≤ θ₁ / 32 ^ N) (hs₀ : ∀ v, 2 * s₀ ≤ (A v).s)
    {c : Centre n M} (S : (Grid.nerve A).S) {m : M} (hm : m ∈ c.U)
    (hz : ∀ v ∈ S.1, (c.y m, c.sP m) ∈ tsupport (cellRho D A c' s₀ v)) :
    m ∈ cellO D θ₁ c S (1 / 2) := by
  obtain ⟨hs, -⟩ := G.size_pos S
  obtain ⟨ht, ht1, ht2⟩ := G.theta_mem S
  have hts := mul_pos ht hs
  -- the coordinates lie in the intersection of the cells, enlarged by `θ_k s_S / 8`
  have h2 (v : V) (hv : v ∈ S.1) : c' * (A v).s / 16 ≤ cellTheta θ₁ S * Grid.size S / 8 := by
    have h3 := s_le_size G.grid hv
    have h4 := mul_le_mul (h1.trans ht1) h3 (G.grid.pos v).le ht.le
    linarith
  have key (o : Option (Fin (2 * n))) :
      cellLow S o - cellTheta θ₁ S * Grid.size S / 8 < D.coord s₀ (c.y m, c.sP m) o ∧
        D.coord s₀ (c.y m, c.sP m) o < cellUp S o + cellTheta θ₁ S * Grid.size S / 8 := by
    constructor
    · obtain ⟨v, hv, h3⟩ := Finset.exists_mem_eq_sup' ((Grid.nerve A).ne _ S.2)
        fun v => (A v).low o
      have h3 : cellLow S o = (A v).low o := h3
      have h4 := (G.coord_mem_big h0 (hz v hv) o).1
      change (A v).low o - c' * (A v).s / 16 < _ at h4
      linarith [h2 v hv]
    · obtain ⟨v, hv, h3⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2)
        fun v => (A v).up o
      have h3 : cellUp S o = (A v).up o := h3
      have h4 := (G.coord_mem_big h0 (hz v hv) o).2
      change _ < (A v).up o + c' * (A v).s / 16 at h4
      linarith [h2 v hv]
  have hy : c.y m ∈ cellY D θ₁ S (1 / 2) := mem_cellY.2 fun i => by
    have h3 := key (some i)
    change _ < D.l (c.y m - D.y₀) i ∧ D.l (c.y m - D.y₀) i < _ at h3
    constructor <;> linarith
  obtain ⟨h3, -, -, h4⟩ := G.none_mem S
  obtain ⟨h5, h6⟩ := key none
  change _ < max (c.sP m) s₀ at h5
  change max (c.sP m) s₀ < _ at h6
  have h7 : c.sP m < (1 + 1 / 2 * cellTheta θ₁ S) * cellUp S none := by
    have h8 := (le_max_left _ s₀).trans_lt h6
    have h9 := mul_le_mul_of_nonneg_left h3 ht.le
    linarith
  by_cases hS : Grid.IsBottom S
  · rw [cellO_bottom hS]
    exact ⟨hm, hy, h7⟩
  · rw [cellO_shell hS]
    refine ⟨hm, hy, ?_, h7⟩
    have h8 := h4 hS
    have h9 := mul_le_mul_of_nonneg_left h8 ht.le
    have h10 : cellTheta θ₁ S ≤ 1 := by linarith [G.θ₁_le, G.c₁_le]
    have h11 : (1 - 1 / 2 * cellTheta θ₁ S) * cellLow S none < max (c.sP m) s₀ := by linarith
    refine (lt_max_iff.1 h11).resolve_right fun h12 => ?_
    obtain ⟨v, hv⟩ := (Grid.nerve A).ne _ S.2
    -- `s₀` is at most half of the smallest size
    obtain ⟨w, hw, h13⟩ := Finset.exists_mem_eq_inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).s
    have h13 : Grid.size S = (A w).s := h13
    have h14 := hs₀ w
    nlinarith

/-- The support of `ρ_v` lies over `(1 + θ / 2) D`. -/
theorem cellRho_supp (h0 : 0 < c') (h1 : c' ≤ θ₁ / 32 ^ N) (v : V) {z : Y n × ℝ}
    (hz : cellRho D A c' s₀ v z ≠ 0) : z.1 ∈ D.dil (1 + θ / 2) ∧ z.2 ≤ 2 * s := by
  have h2 := G.coord_mem_big h0 (subset_tsupport _ hz)
  have h3 := G.grid.pos v
  have h4 := G.grid.subset G.c₁_pos v
  have h5 := G.grid.s_le G.c₁_pos v
  have h6 := G.θ₁_pos
  have h7 : c' ≤ θ₁ := h1.trans (div_le_self h6.le (one_le_pow₀ (by norm_num)))
  have h8 : c' * (A v).s ≤ θ₁ * s := mul_le_mul h7 h5 h3.le h6.le
  have h9 := G.s_pos
  constructor
  · refine Box.mem_dil.2 fun i => ?_
    have h10 := h2 (some i)
    change (A v).lo i - c' * (A v).s / 16 < D.l (z.1 - D.y₀) i ∧
      D.l (z.1 - D.y₀) i < (A v).hi i + c' * (A v).s / 16 at h10
    have h11 := h4.1 i
    have h12 := G.θ₁_w i
    have h13 : 0 < θ₁ * s := mul_pos h6 h9
    rw [abs_lt]
    constructor <;> linarith
  · have h10 := (h2 none).2
    change max z.2 s₀ < (A v).top + c' * (A v).s / 16 at h10
    have h11 := (le_max_left z.2 s₀).trans_lt h10
    have h12 : θ₁ * s ≤ 1 * s := mul_le_mul_of_nonneg_right
      (by linarith [G.θ₁_le, G.c₁_le]) h9.le
    linarith [h4.2.2]

end GridOn

end LeanBridge.Induction
