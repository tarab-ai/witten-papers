/-
Context (true and complete): pure mathematics (the order in which the constants are chosen in a
proof, in Lean 4). Nothing here concerns cryptography, code-breaking or security.

Paper: `papers/hausel-all/hausel-all.tex`, Lemma 2.1 (`l:order`, file `notation.tex`).
  * `table_ordered`         in the table of the constants each one depends on earlier ones only
  * `Pattern.depth_le`      the depth of a pattern is at most `4 γ - 5`
  * `lemma_2_1_ab`          a complete system of choices exists, with finitely many types
  * `lemma_2_1_length`      the length of a tower is at most `4 γ - 5`
  * `lemma_2_1_c`           the induction over the depth of the last pattern
  * `lemma_2_1_exponents`   the exponents of step (5)

"Each constant depends only on constants which are chosen before it" is a statement on the order of
quantifiers: if each single choice is possible, whatever was chosen before (`Rules.Possible`), then
all choices can be made together (`Choice`). The rules are arbitrary relations.

Assumed: only `Rules.Possible` in `lemma_2_1_ab`, that is, what the other sections of the paper
prove at the separate steps. The table contains the names of the constants, not the inequalities.

Example: `γ = 2`, one constant, one configuration, the pieces are the patterns, and a cover consists
of all patterns of one depth. The choices are possible, and a tower with four patterns occurs.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Multiset.Interval
import Mathlib.Topology.Compactness.Compact

namespace Towers

/-- The constants in the table at the end of Section 2: those of one type and those which depend on
`γ` or on the curve only. -/
inductive Cst
  | rho | A0 | Kn | C10 | Rstar | c7 | Cstar | fstar | Cgamma | CW | cflat | CW'
  | Cflat | cstar | cz
  | ce | co | cq | cs | ca | cx | c8 | cn | ct | CL | Cu | C1 | A1 | cd | A2 | cplus | A3 | cr
  | ctau | eta | theta | theta0 | ceta | theta' | e | Rtau | R | c5 | A4 | K0 | CF | C9 | C2 | varpi
  | eps | epsj
  deriving DecidableEq

open Cst in
/-- The table: each constant with those which its conditions contain (both columns). The four
constants of the section on `Q` stand before `C_γ`, as the table says. -/
def table : List (Cst × List Cst) :=
  [(rho, []), (A0, []), (Kn, []), (C10, []), (Rstar, []), (c7, []), (Cstar, [Rstar]),
    (fstar, [Rstar]), (Cgamma, [A0, Rstar, c7, Cstar, fstar]), (CW, []), (cflat, []), (CW', []),
    (Cflat, [CW']), (cstar, []), (cz, [cstar]), (ce, [cstar, cz]), (co, [cz]), (cq, [co]),
    (cs, [cq]), (ca, [cs, A0, co, cq]), (cx, [ca]), (c8, []), (cn, [cx, c8]), (ct, [cn, cs, A0]),
    (CL, [co]), (Cu, [CL]), (C1, []), (A1, [co, A0, cs, Cu, ct, cn, cx, C1, ca]),
    (cd, [co, ce, C1]), (A2, [A0, A1]), (cplus, [ct, cs, ca, A1]), (A3, [cd, ce]),
    (cr, [cstar, cd]), (ctau, [cstar, cz, ce, co, cq, cs, ca, cx, cn, ct, A1, cd, A2, cplus]),
    (eta, [A2, ctau]), (theta, [A2, ctau]), (theta0, [eta, theta, ctau]),
    (ceta, [eta, theta, ctau]), (theta', [eta, theta, ctau]), (e, [ceta, theta, cplus, cr]),
    (Rtau, [e, A2, CL, Cgamma]), (R, [A1]), (c5, [ce]), (A4, [c5, ce]), (K0, []),
    (CF, [Rtau, theta]), (C9, [CF]), (C2, [CL, A0]), (varpi, [Rtau, theta, CF]),
    (eps, [Rtau, Cflat, C9, varpi]), (epsj, [eps, varpi, C9])]

/-- Lemma 2.1 (b), step (1): in the order of the table each constant depends on earlier ones only,
and no constant occurs twice. -/
theorem table_ordered : (table.map Prod.fst).Nodup ∧ ∀ i < table.length, ∀ x ∈ (table[i]?).toList,
    ∀ y ∈ x.2, y ∈ (table.take i).map Prod.fst := by
  decide

/-- A pattern: the orders `m_κ ≥ 2` of the multiple zeros of a quadratic differential, which has
`4γ - 4` zeros. -/
structure Pattern (γ : ℕ) where
  orders : Multiset ℕ
  two_le : ∀ m ∈ orders, 2 ≤ m
  sum_le : orders.sum ≤ 4 * γ - 4

/-- `depth P = ∑ (m_κ - 1)`. -/
def Pattern.depth {γ : ℕ} (P : Pattern γ) : ℕ := (P.orders.map (· - 1)).sum

private theorem depth_add_card (s : Multiset ℕ) (h : ∀ m ∈ s, 2 ≤ m) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    have h1 := ih fun m hm => h m (Multiset.mem_cons_of_mem hm)
    have h2 := h a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- The depth of a pattern is at most `4γ - 5`, the value for one zero of the order `4γ - 4`. -/
theorem Pattern.depth_le {γ : ℕ} (P : Pattern γ) : P.depth ≤ 4 * γ - 5 := by
  have h1 := depth_add_card P.orders P.two_le
  have h2 := P.sum_le
  rcases eq_or_ne P.orders 0 with h | h
  · simp [Pattern.depth, h]
  · have h3 := Multiset.card_pos.2 h
    rw [Pattern.depth]
    omega

/-- The rules for the choices, for one genus. `Con`: the list of the constants (1) of a type; `Cfg`:
the normalized configurations; `Pc`: the pieces, each with its pattern;
`Sz`: what is chosen last at one
depth, the sizes `e_{f,0}`, `e_I` and the triangulation with the centres `x_I`.
A `Step` is the list of the choices which have been made at the depths `> f`. -/
structure Rules (γ : ℕ) where
  Con : Type
  Cfg : Type
  Pc : Type
  Sz : Type
  pat : Pc → Pattern γ
  [top : TopologicalSpace Cfg]
  /-- The compact set of the configurations of a type. -/
  cfgs : Con → Set Cfg
  /-- (1): `one c p c'`: the constants `c'` are good for the piece `p` after a type with `c`. -/
  one : Con → Pc → Con → Prop
  /-- (2): the pieces `S` cover `Λ_f`, which depends on `c`, `𝔠₀`, `f` and the choices at the
  depths `> f`. -/
  cov : Con → Cfg → ℕ → List Sz → Finset Pc → Prop
  /-- (2): the sizes are good; they may depend on the constants of the following types. -/
  size : Con → Cfg → ℕ → List Sz → Finset Pc → (Pc → Con) → Sz → Prop
  /-- The choices at `𝔠₀` for all depths are good for the configuration `𝔠`. -/
  good : Con → Cfg → List Sz → Cfg → Prop
  /-- (4): the core size `R`, after the core sizes of the types which follow. -/
  core : Con → List (Con × ℝ) → List Sz → ℝ → Prop

attribute [instance] Rules.top

/-- What the paper proves at the separate steps: each choice is possible, whatever was chosen
before. -/
structure Rules.Possible {γ : ℕ} (𝓡 : Rules γ) : Prop where
  compact : ∀ c, IsCompact (𝓡.cfgs c)
  one : ∀ c p, ∃ c', 𝓡.one c p c'
  cov : ∀ c 𝔠 f l, ∃ S, 𝓡.cov c 𝔠 f l S ∧ ∀ p ∈ S, (𝓡.pat p).depth = f
  size : ∀ c 𝔠 f l S con, 𝓡.cov c 𝔠 f l S → (∀ p ∈ S, 𝓡.one c p (con p)) →
    ∃ e, 𝓡.size c 𝔠 f l S con e
  good : ∀ c, ∀ 𝔠 ∈ 𝓡.cfgs c, ∀ l, ∀ᶠ 𝔠' in nhdsWithin 𝔠 (𝓡.cfgs c), 𝓡.good c 𝔠 l 𝔠'
  core : ∀ c l l', ∃ R, 𝓡.core c l l' R

/-- A type: the list of the steps `(𝔠₀, piece)`, the last one first. `[]` is the empty tower. -/
abbrev Ty {γ : ℕ} (𝓡 : Rules γ) := List (𝓡.Cfg × 𝓡.Pc)

/-- The depths which are treated after the type `τ`: below the depth of its last pattern; below
`4γ - 4` for the empty tower (step (3)). -/
def bound {γ : ℕ} {𝓡 : Rules γ} : Ty 𝓡 → ℕ
  | [] => 4 * γ - 4
  | x :: _ => (𝓡.pat x.2).depth

/-- The choices `g` at the depths `f + 1, …, b - 1`. -/
def above {Sz : Type} (f b : ℕ) (g : ℕ → Sz) : List Sz :=
  (List.range (b - f - 1)).map fun i => g (f + 1 + i)

/-- A complete system of choices. -/
structure Choice {γ : ℕ} (𝓡 : Rules γ) (c₀ : 𝓡.Con) where
  types : Finset (Ty 𝓡)
  con : Ty 𝓡 → 𝓡.Con
  /-- The configurations `𝔠₀` which are kept. -/
  kept : Ty 𝓡 → Finset 𝓡.Cfg
  pcs : Ty 𝓡 → 𝓡.Cfg → ℕ → Finset 𝓡.Pc
  sz : Ty 𝓡 → 𝓡.Cfg → ℕ → 𝓡.Sz
  R : Ty 𝓡 → ℝ
  nil_mem : [] ∈ types
  /-- The types which follow `τ`. -/
  cons_mem : ∀ τ x, x :: τ ∈ types ↔
    τ ∈ types ∧ x.1 ∈ kept τ ∧ ∃ f < bound τ, x.2 ∈ pcs τ x.1 f
  con_nil : con [] = c₀
  one : ∀ τ x, x :: τ ∈ types → 𝓡.one (con τ) x.2 (con (x :: τ))
  kept_sub : ∀ τ ∈ types, ∀ 𝔠 ∈ kept τ, 𝔠 ∈ 𝓡.cfgs (con τ)
  cov : ∀ τ ∈ types, ∀ 𝔠 ∈ kept τ, ∀ f < bound τ,
    𝓡.cov (con τ) 𝔠 f (above f (bound τ) (sz τ 𝔠)) (pcs τ 𝔠 f) ∧
      ∀ p ∈ pcs τ 𝔠 f, (𝓡.pat p).depth = f
  size : ∀ τ ∈ types, ∀ 𝔠 ∈ kept τ, ∀ f < bound τ,
    𝓡.size (con τ) 𝔠 f (above f (bound τ) (sz τ 𝔠)) (pcs τ 𝔠 f)
      (fun p => con ((𝔠, p) :: τ)) (sz τ 𝔠 f)
  good : ∀ τ ∈ types, ∀ 𝔠' ∈ 𝓡.cfgs (con τ), ∃ 𝔠 ∈ kept τ,
    𝓡.good (con τ) 𝔠 ((List.range (bound τ)).map (sz τ 𝔠)) 𝔠'
  /-- The core size of `τ` is chosen after those of all types which follow. -/
  core : ∀ τ ∈ types, ∃ l : List (𝓡.Cfg × 𝓡.Pc), (∀ x, x ∈ l ↔ x :: τ ∈ types) ∧
    𝓡.core (con τ) (l.map fun x => (con (x :: τ), R (x :: τ)))
      ((kept τ).toList.flatMap fun 𝔠 => (List.range (bound τ)).map (sz τ 𝔠)) (R τ)

/-! ### Recursion from the longest lists to the shortest -/

/-- A function on lists can be chosen from the longest lists to the shortest. `nx τ` are the
elements which follow the list `τ`. -/
private theorem exists_backward {X β : Type*} (N : ℕ) (nx : List X → List X)
    (hN : ∀ τ, nx τ ≠ [] → τ.length < N) (F : List X → List (X × β) → β) :
    ∃ r : List X → β, ∀ τ, r τ = F τ ((nx τ).map fun x => (x, r (x :: τ))) := by
  let Q : ℕ → List X → β := fun n => Nat.rec (fun τ => F τ [])
    (fun _ q τ => F τ ((nx τ).map fun x => (x, q (x :: τ)))) n
  refine ⟨fun τ => Q (N - τ.length) τ, fun τ => ?_⟩
  by_cases h : nx τ = []
  · rw [h, List.map_nil]
    dsimp only
    cases N - τ.length with
    | zero => rfl
    | succ n => simp only [Q, h, List.map_nil]
  · have h1 : N - τ.length = (N - (τ.length + 1)) + 1 := by have := hN τ h; omega
    simp only [List.length_cons]
    rw [h1]

/-- The types which follow a type. -/
private theorem exists_next {X : Type*} (T : Finset (List X)) :
    ∃ nx : List X → List X, ∀ τ x, x ∈ nx τ ↔ x :: τ ∈ T := by
  classical
  have h (τ : List X) : {x | x :: τ ∈ T}.Finite :=
    T.finite_toSet.preimage fun _ _ _ _ h => (List.cons.inj h).1
  refine ⟨fun τ => (h τ).toFinset.toList, fun τ x => ?_⟩
  rw [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-! ### The choices for one type and one configuration -/

section OneType

variable {γ : ℕ} {𝓡 : Rules γ} (h : 𝓡.Possible)
include h

/-- One depth: the cover, and then the sizes. -/
private theorem exists_step (c : 𝓡.Con) (𝔠 : 𝓡.Cfg) (con : 𝓡.Pc → 𝓡.Con)
    (hcon : ∀ p, 𝓡.one c p (con p)) (f : ℕ) (l : List 𝓡.Sz) :
    ∃ y : Finset 𝓡.Pc × 𝓡.Sz, (𝓡.cov c 𝔠 f l y.1 ∧ ∀ p ∈ y.1, (𝓡.pat p).depth = f) ∧
      𝓡.size c 𝔠 f l y.1 con y.2 := by
  obtain ⟨S, hS⟩ := h.cov c 𝔠 f l
  obtain ⟨e, he⟩ := h.size c 𝔠 f l S con hS.1 fun p _ => hcon p
  exact ⟨(S, e), hS, he⟩

/-- All depths `f < b`, from `b - 1` down to `0`. -/
private theorem exists_depths (c : 𝓡.Con) (𝔠 : 𝓡.Cfg) (con : 𝓡.Pc → 𝓡.Con)
    (hcon : ∀ p, 𝓡.one c p (con p)) (b : ℕ) :
    ∃ y : ℕ → Finset 𝓡.Pc × 𝓡.Sz, ∀ f < b,
      (𝓡.cov c 𝔠 f (above f b fun i => (y i).2) (y f).1 ∧
        ∀ p ∈ (y f).1, (𝓡.pat p).depth = f) ∧
      𝓡.size c 𝔠 f (above f b fun i => (y i).2) (y f).1 con (y f).2 := by
  choose step hstep using exists_step h c 𝔠 con hcon
  let L : ℕ → List 𝓡.Sz := fun n => Nat.rec [] (fun k l => (step (b - 1 - k) l).2 :: l) n
  have hL (k : ℕ) (hk : k < b) :
      L k = above (b - 1 - k) b fun i => (step i (L (b - 1 - i))).2 := by
    induction k with
    | zero =>
      rw [above, show b - (b - 1 - 0) - 1 = 0 by omega]
      rfl
    | succ k ih =>
      have h1 : b - (b - 1 - (k + 1)) - 1 = (b - (b - 1 - k) - 1) + 1 := by omega
      have h2 : b - 1 - (k + 1) + 1 + 0 = b - 1 - k := by omega
      have h3 : b - 1 - (b - 1 - k) = k := by omega
      change (step (b - 1 - k) (L k)).2 :: L k = _
      rw [above, h1, List.range_succ_eq_map, List.map_cons, List.map_map, h2, h3]
      congr 1
      refine (ih (by omega)).trans (List.map_congr_left fun i _ => ?_)
      rw [Function.comp_apply, show b - 1 - k + i.succ = b - 1 - k + 1 + i by omega]
  refine ⟨fun f => step f (L (b - 1 - f)), fun f hf => ?_⟩
  have h1 := hL (b - 1 - f) (by omega)
  rw [show b - 1 - (b - 1 - f) = f by omega] at h1
  rw [← h1]
  exact hstep f _

end OneType

/-! ### The lemma -/

/-- Lemma 2.1 (a), (b): if each choice is possible, whatever was chosen before, then there is a
complete system of choices, with finitely many types. -/
theorem lemma_2_1_ab {γ : ℕ} {𝓡 : Rules γ} (h : 𝓡.Possible) (c₀ : 𝓡.Con) :
    Nonempty (Choice 𝓡 c₀) := by
  classical
  choose next hnext using h.one
  let con : Ty 𝓡 → 𝓡.Con := fun τ => List.rec c₀ (fun x _ c => next c x.2) τ
  have hcon (τ : Ty 𝓡) (𝔠 : 𝓡.Cfg) (p : 𝓡.Pc) : 𝓡.one (con τ) p (con ((𝔠, p) :: τ)) := hnext _ _
  choose y hy using fun (τ : Ty 𝓡) (𝔠 : 𝓡.Cfg) =>
    exists_depths h (con τ) 𝔠 (fun p => con ((𝔠, p) :: τ)) (hcon τ 𝔠) (bound τ)
  -- finitely many configurations
  have hkept (τ : Ty 𝓡) : ∃ s : Finset 𝓡.Cfg, (∀ 𝔠 ∈ s, 𝔠 ∈ 𝓡.cfgs (con τ)) ∧
      ∀ 𝔠' ∈ 𝓡.cfgs (con τ), ∃ 𝔠 ∈ s,
        𝓡.good (con τ) 𝔠 ((List.range (bound τ)).map fun f => (y τ 𝔠 f).2) 𝔠' := by
    obtain ⟨s, hs, h1⟩ := (h.compact (con τ)).elim_nhdsWithin_subcover
      (fun 𝔠 => {𝔠' | 𝓡.good (con τ) 𝔠 ((List.range (bound τ)).map fun f => (y τ 𝔠 f).2) 𝔠'})
      fun 𝔠 hc => h.good (con τ) 𝔠 hc _
    refine ⟨s, hs, fun 𝔠' h2 => ?_⟩
    simpa using h1 h2
  choose kept hsub hgood using hkept
  -- the types
  let Mem : Ty 𝓡 → Prop := fun τ => List.rec True
    (fun x τ q => q ∧ x.1 ∈ kept τ ∧ ∃ f < bound τ, x.2 ∈ (y τ x.1 f).1) τ
  have hMem (τ : Ty 𝓡) (x : 𝓡.Cfg × 𝓡.Pc) : Mem (x :: τ) ↔
      Mem τ ∧ x.1 ∈ kept τ ∧ ∃ f < bound τ, x.2 ∈ (y τ x.1 f).1 := Iff.rfl
  have hbound (τ : Ty 𝓡) : Mem τ → bound τ + τ.length ≤ 4 * γ - 4 := by
    induction τ with
    | nil => exact fun _ => le_rfl
    | cons x τ ih =>
      rintro ⟨h1, -, f, hf, hp⟩
      have h2 := ih h1
      have h3 : bound (x :: τ) = f := ((hy τ x.1 f hf).1).2 x.2 hp
      rw [h3, List.length_cons]
      omega
  have hfin (n : ℕ) : {τ | Mem τ ∧ τ.length = n}.Finite := by
    induction n with
    | zero =>
      exact (Set.finite_singleton []).subset fun τ hτ => List.length_eq_zero_iff.1 hτ.2
    | succ n ih =>
      refine (ih.biUnion fun τ _ => ((kept τ).finite_toSet.biUnion fun 𝔠 _ =>
        (Set.finite_lt_nat (bound τ)).biUnion fun f _ =>
          ((y τ 𝔠 f).1.finite_toSet.image fun p => (𝔠, p) :: τ))).subset ?_
      rintro (_ | ⟨x, τ⟩) ⟨h1, h2⟩
      · simp at h2
      · obtain ⟨h3, h4, f, hf, hp⟩ := h1
        refine Set.mem_biUnion (x := τ) ⟨h3, by simpa using h2⟩ ?_
        refine Set.mem_biUnion (x := x.1) h4 (Set.mem_biUnion (x := f) hf ?_)
        exact ⟨x.2, hp, rfl⟩
  have hall : {τ | Mem τ}.Finite := by
    refine ((Set.finite_le_nat (4 * γ - 4)).biUnion fun n _ => hfin n).subset fun τ hτ => ?_
    exact Set.mem_biUnion (x := τ.length) (show τ.length ≤ 4 * γ - 4 by
      have h1 := hbound τ hτ; omega) ⟨hτ, rfl⟩
  have hmem (τ : Ty 𝓡) : τ ∈ hall.toFinset ↔ Mem τ := by simp
  -- the core sizes
  obtain ⟨nx, hnx⟩ := exists_next hall.toFinset
  choose core hcore using h.core
  obtain ⟨R, hR⟩ := exists_backward (4 * γ - 4) nx (fun τ hτ => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hτ
      have h1 := hbound _ ((hmem _).1 ((hnx τ x).1 hx))
      rw [List.length_cons] at h1
      omega) fun τ l => core (con τ) (l.map fun z => (con (z.1 :: τ), z.2))
        ((kept τ).toList.flatMap fun 𝔠 => (List.range (bound τ)).map fun f => (y τ 𝔠 f).2)
  exact ⟨{
    types := hall.toFinset
    con := con
    kept := kept
    pcs := fun τ 𝔠 f => (y τ 𝔠 f).1
    sz := fun τ 𝔠 f => (y τ 𝔠 f).2
    R := R
    nil_mem := (hmem _).2 trivial
    cons_mem := fun τ x => by rw [hmem, hmem, hMem]
    con_nil := rfl
    one := fun τ x _ => hcon τ x.1 x.2
    kept_sub := fun τ _ => hsub τ
    cov := fun τ _ 𝔠 _ f hf => (hy τ 𝔠 f hf).1
    size := fun τ _ 𝔠 _ f hf => (hy τ 𝔠 f hf).2
    good := fun τ _ => hgood τ
    core := fun τ _ => ⟨nx τ, hnx τ, by
      have h1 := hcore (con τ) ((nx τ).map fun x => (con (x :: τ), R (x :: τ)))
        ((kept τ).toList.flatMap fun 𝔠 => (List.range (bound τ)).map fun f => (y τ 𝔠 f).2)
      rw [hR τ, List.map_map]
      exact h1⟩ }⟩

/-- The depths decrease along a type. -/
private theorem bound_cons_lt {γ : ℕ} {𝓡 : Rules γ} {c₀ : 𝓡.Con} (𝓒 : Choice 𝓡 c₀) {τ : Ty 𝓡}
    {x : 𝓡.Cfg × 𝓡.Pc} (h : x :: τ ∈ 𝓒.types) : bound (x :: τ) < bound τ := by
  obtain ⟨h1, h2, f, hf, hp⟩ := (𝓒.cons_mem τ x).1 h
  exact ((𝓒.cov τ h1 x.1 h2 f hf).2 x.2 hp).trans_lt hf

private theorem bound_add_length {γ : ℕ} {𝓡 : Rules γ} {c₀ : 𝓡.Con} (𝓒 : Choice 𝓡 c₀) :
    ∀ τ ∈ 𝓒.types, bound τ + τ.length ≤ 4 * γ - 4 := by
  intro τ
  induction τ with
  | nil => exact fun _ => le_rfl
  | cons x τ ih =>
    intro h
    have h1 := ih ((𝓒.cons_mem τ x).1 h).1
    have h2 := bound_cons_lt 𝓒 h
    rw [List.length_cons]
    omega

/-- Lemma 2.1 (a): a tower `(x⁰, …, x^ν)` has the length `ν ≤ 4γ - 5`. -/
theorem lemma_2_1_length {γ : ℕ} {𝓡 : Rules γ} {c₀ : 𝓡.Con} (𝓒 : Choice 𝓡 c₀)
    {τ : Ty 𝓡} (hτ : τ ∈ 𝓒.types) : τ.length - 1 ≤ 4 * γ - 5 := by
  have h := bound_add_length 𝓒 τ hτ
  omega

/-- Lemma 2.1 (c): the induction over the depth of the last pattern. -/
theorem lemma_2_1_c {γ : ℕ} {𝓡 : Rules γ} {c₀ : 𝓡.Con} (𝓒 : Choice 𝓡 c₀) {S : Ty 𝓡 → Prop}
    (h : ∀ τ ∈ 𝓒.types, (∀ x, x :: τ ∈ 𝓒.types → S (x :: τ)) → S τ) :
    ∀ τ ∈ 𝓒.types, S τ := by
  intro τ
  induction hn : bound τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    exact fun hτ => h τ hτ fun x hx => ih _ (hn ▸ bound_cons_lt 𝓒 hx) (x :: τ) rfl hx

/-- Step (5): the exponents `ε_τ = F (constants of τ) (the ε of the types which follow)`. -/
theorem lemma_2_1_exponents {γ : ℕ} {𝓡 : Rules γ} {c₀ : 𝓡.Con} (𝓒 : Choice 𝓡 c₀)
    (F : 𝓡.Con → Finset ℝ → ℝ) : ∃ ε : Ty 𝓡 → ℝ, ∀ τ ∈ 𝓒.types, ∃ s : Finset ℝ,
      (∀ y, y ∈ s ↔ ∃ x, x :: τ ∈ 𝓒.types ∧ ε (x :: τ) = y) ∧ ε τ = F (𝓒.con τ) s := by
  classical
  obtain ⟨nx, hnx⟩ := exists_next 𝓒.types
  obtain ⟨ε, hε⟩ := exists_backward (4 * γ - 4) nx (fun τ hτ => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hτ
      have h1 := bound_add_length 𝓒 _ ((hnx τ x).1 hx)
      rw [List.length_cons] at h1
      omega) fun τ l => F (𝓒.con τ) (l.map Prod.snd).toFinset
  refine ⟨ε, fun τ _ => ⟨_, fun z => ?_, hε τ⟩⟩
  simp [hnx]

/-! ### The example -/

namespace Example

private instance (γ : ℕ) : Finite (Pattern γ) := by
  have h (P : Pattern γ) : P.orders ≤ (4 * γ - 4) • Multiset.range (4 * γ - 4 + 1) := by
    refine Multiset.le_iff_count.2 fun a => ?_
    by_cases ha : a ∈ P.orders
    · have h1 := (Multiset.le_sum_of_mem ha).trans P.sum_le
      have h2 := depth_add_card P.orders P.two_le
      have h3 := P.sum_le
      have h4 := Multiset.count_le_card a P.orders
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (Multiset.nodup_range _)
        (Multiset.mem_range.2 (by omega))]
      omega
    · rw [Multiset.count_eq_zero_of_notMem ha]
      exact Nat.zero_le _
  refine Finite.of_injective (β := Set.Iic ((4 * γ - 4) • Multiset.range (4 * γ - 4 + 1)))
    (fun P => ⟨P.orders, h P⟩) fun P Q hPQ => ?_
  cases P
  cases Q
  cases congrArg Subtype.val hPQ
  rfl

/-- One constant, one configuration, the pieces are the patterns, a cover consists of all patterns
of one depth. -/
private def rules (γ : ℕ) : Rules γ where
  Con := Unit
  Cfg := Unit
  Pc := Pattern γ
  Sz := Unit
  pat := id
  cfgs _ := Set.univ
  one _ _ _ := True
  cov _ _ f _ S := ∀ p, p ∈ S ↔ p.depth = f
  size _ _ _ _ _ _ _ := True
  good _ _ _ _ := True
  core _ _ _ _ := True

/-- The choices are possible. -/
private theorem possible (γ : ℕ) : (rules γ).Possible where
  compact _ := isCompact_univ (X := Unit)
  one _ _ := ⟨(), trivial⟩
  cov _ _ f _ := by
    have h := Set.toFinite {p : Pattern γ | p.depth = f}
    exact ⟨h.toFinset, fun p => by simp, fun p hp => h.mem_toFinset.1 hp⟩
  size _ _ _ _ _ _ _ _ := ⟨(), trivial⟩
  good _ _ _ _ := Filter.Eventually.of_forall fun _ => trivial
  core _ _ _ := ⟨0, trivial⟩

example (γ : ℕ) : Nonempty (Choice (rules γ) ()) := lemma_2_1_ab (possible γ) ()

private theorem cons_mem {γ : ℕ} (𝓒 : Choice (rules γ) ()) {τ : Ty (rules γ)} (hτ : τ ∈ 𝓒.types)
    (p : Pattern γ) (hp : p.depth < bound τ) : ((), p) :: τ ∈ 𝓒.types := by
  obtain ⟨𝔠, h𝔠, -⟩ := 𝓒.good τ hτ () trivial
  exact (𝓒.cons_mem τ ((), p)).2 ⟨hτ, h𝔠, _, hp, ((𝓒.cov τ hτ _ h𝔠 _ hp).1 p).2 rfl⟩

/-- For `γ = 2` a type with four patterns occurs, of the depths `3, 2, 1, 0`. So the bound
`4 γ - 5 = 3` of `lemma_2_1_length` is reached. -/
example (𝓒 : Choice (rules 2) ()) : ∃ τ ∈ 𝓒.types, τ.length - 1 = 4 * 2 - 5 := by
  let P (m : ℕ) (h2 : 2 ≤ m) (h4 : m ≤ 4) : Pattern 2 := ⟨{m}, by simpa, by simpa⟩
  let P₀ : Pattern 2 := ⟨0, by simp, by simp⟩
  have h3 := cons_mem 𝓒 𝓒.nil_mem (P 4 (by norm_num) le_rfl) (by simp [P, Pattern.depth, bound])
  have h2 := cons_mem 𝓒 h3 (P 3 (by norm_num) (by norm_num))
    (by simp [P, Pattern.depth, bound, rules])
  have h1 := cons_mem 𝓒 h2 (P 2 le_rfl (by norm_num)) (by simp [P, Pattern.depth, bound, rules])
  have h0 := cons_mem 𝓒 h1 P₀ (by simp [P, P₀, Pattern.depth, bound, rules])
  exact ⟨_, h0, rfl⟩

end Example

end Towers
