/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanCounts.Icosahedral.TypeD
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# The 41 types of Levi subgroups of `E₈` and the sum 139

Context (true and complete): pure mathematics (root systems and finite computations, in Lean 4).
Nothing here concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, the table in the proof of Theorem 2.

A `Row` is a set of nodes of the diagram of `E₈`, given as the list of its connected components.
Each component is a list of nodes for which the submatrix of Mathlib's `CartanMatrix.E 8` is
literally Mathlib's Cartan matrix of the type (`Row.valid`). The nodes are numbered from 0.

* `compNum`: the numbers of Proposition 1; `compNum_A`, `compNum_D` compare them with the theorems
  `comp_SL` and `comp_SO`. For `E₆, E₇, E₈` they are the numbers of the paper.
* `rows`: the 41 rows, in the order of the table of the paper; `rows_valid`, `rows_types`.
* `exists_row`: each of the 256 sets of nodes is a valid row with one of the 41 lists of types;
  `maximal_types`: the types and numbers for the sets with seven nodes.
* `Row.count`: the number of the table for a row; `counts_eq` is the table, `sum_139` the sum,
  `sum_rank` the sums over the ranks, `repeated_types` the 11 types with repeated factors.
* `Row.count_eq_prod`: `Row.count` is a product of numbers `multichoose`.

Nothing is assumed.
-/

namespace Counts.Icosahedral

/-! ## Types -/

/-- a type of a connected Dynkin diagram without multiple edges; `A n` has rank `n` here -/
inductive SType
  | A (n : ℕ)
  | D (n : ℕ)
  | E (n : ℕ)
  deriving DecidableEq

/-- the rank of a type -/
def SType.rank : SType → ℕ
  | .A n => n
  | .D n => n
  | .E n => n

/-- the entries of Mathlib's Cartan matrix of the type -/
def SType.entry : SType → ℕ → ℕ → ℤ
  | .A n, i, j => if h : i < n ∧ j < n then CartanMatrix.A n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  | .D n, i, j => if h : i < n ∧ j < n then CartanMatrix.D n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  | .E n, i, j => if h : i < n ∧ j < n then CartanMatrix.E n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- the numbers of Proposition 1 -/
def compNum : SType → ℕ
  | .A n => [0, 2, 2, 2, 1, 1, 0, 0].getD n 0
  | .D n => [0, 0, 0, 0, 4, 2, 3, 0].getD n 0
  | .E n => [0, 0, 0, 0, 0, 0, 2, 2, 1].getD n 0

/-- For type `A` these are the numbers of `comp_SL`. -/
theorem compNum_A (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 7) :
    compNum (.A n) = Nat.card (Comp (Matrix.SpecialLinearGroup (Fin (n + 1)) ℂ)) := by
  rw [comp_SL (n + 1) (by omega) (by omega)]
  interval_cases n <;> rfl

/-- For type `D` these are the numbers of `comp_SO`. -/
theorem compNum_D (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 7) :
    compNum (.D n) = Nat.card (Comp (SOC (2 * n))) := by
  rw [comp_SO n hn hn']
  interval_cases n <;> rfl

/-! ## Rows -/

/-- a set of nodes, as a list of its components with their types; the order of the nodes is that of
the Cartan matrix of the type -/
abbrev Row := List (SType × List (Fin 8))

/-- the Cartan matrix of each component is that of its type, and different components are not
connected -/
def Row.valid (r : Row) : Bool :=
  (r.all fun c => c.1.rank == c.2.length &&
    (List.range c.2.length).all fun i => (List.range c.2.length).all fun j =>
      CartanMatrix.E 8 (c.2.getD i 0) (c.2.getD j 0) == c.1.entry i j) &&
  r.zipIdx.all fun c => r.zipIdx.all fun d => c.2 == d.2 ||
    c.1.2.all fun i => d.1.2.all fun j => CartanMatrix.E 8 i j == 0

/-- the types of the components -/
def Row.types (r : Row) : List SType := r.map Prod.fst

/-- the set of nodes of a row -/
def Row.nodes (r : Row) : Finset (Fin 8) := (r.map Prod.snd).flatten.toFinset

/-- `Nat.multichoose c m`, by a recursion that the kernel evaluates -/
def mc : ℕ → ℕ → ℕ
  | _, 0 => 1
  | c, m + 1 => mc c m * (c + m) / (m + 1)

theorem mc_eq (c m : ℕ) : mc c m = Nat.multichoose c m := by
  induction m with
  | zero => simp [mc]
  | succ m ih =>
    rw [mc, ih, Nat.multichoose_eq, Nat.multichoose_eq]
    refine Nat.div_eq_of_eq_mul_left (Nat.succ_pos m) ?_
    rcases c with _ | c
    · rcases m with _ | m <;> simp
    · have h := Nat.add_one_mul_choose_eq (c + m) m
      rw [show c + 1 + m - 1 = c + m by omega, show c + 1 + (m + 1) - 1 = c + m + 1 by omega, ← h,
        mul_comm, add_right_comm]

/-- the number of the table: `multichoose c m` for each type with `c` classes that occurs `m`
times -/
def Row.count (r : Row) : ℕ :=
  (r.types.dedup.map fun t => mc (compNum t) (r.types.count t)).prod

theorem Row.count_eq_prod (r : Row) : r.count =
    (r.types.dedup.map fun t => Nat.multichoose (compNum t) (r.types.count t)).prod := by
  simp only [Row.count, mc_eq]

/-- one set of nodes for each of the 41 types of Levi subgroups of `E₈`, in the order of the table
of the paper -/
def rows : List Row := [
  -- ranks 0 to 3
  [], [(.A 1, [0])], [(.A 1, [0]), (.A 1, [1])], [(.A 2, [0, 2])],
  [(.A 1, [0]), (.A 1, [1]), (.A 1, [4])], [(.A 2, [0, 2]), (.A 1, [1])], [(.A 3, [0, 2, 3])],
  -- rank 4
  [(.A 1, [0]), (.A 1, [1]), (.A 1, [4]), (.A 1, [6])], [(.A 2, [0, 2]), (.A 1, [1]), (.A 1, [4])],
  [(.A 3, [1, 3, 4]), (.A 1, [0])], [(.A 2, [0, 2]), (.A 2, [4, 5])], [(.A 4, [0, 2, 3, 1])],
  [(.D 4, [1, 2, 3, 4])],
  -- rank 5
  [(.A 2, [0, 2]), (.A 1, [1]), (.A 1, [4]), (.A 1, [6])],
  [(.A 3, [1, 3, 4]), (.A 1, [0]), (.A 1, [6])], [(.A 2, [0, 2]), (.A 2, [4, 5]), (.A 1, [1])],
  [(.A 4, [0, 2, 3, 1]), (.A 1, [5])], [(.D 4, [1, 2, 3, 4]), (.A 1, [6])],
  [(.A 3, [0, 2, 3]), (.A 2, [5, 6])], [(.A 5, [0, 2, 3, 4, 5])], [(.D 5, [1, 4, 3, 2, 0])],
  -- rank 6
  [(.A 2, [0, 2]), (.A 2, [4, 5]), (.A 1, [1]), (.A 1, [7])],
  [(.A 4, [0, 2, 3, 1]), (.A 1, [5]), (.A 1, [7])],
  [(.A 3, [4, 5, 6]), (.A 2, [0, 2]), (.A 1, [1])], [(.A 5, [1, 3, 4, 5, 6]), (.A 1, [0])],
  [(.D 5, [1, 4, 3, 2, 0]), (.A 1, [6])], [(.A 4, [0, 2, 3, 1]), (.A 2, [5, 6])],
  [(.D 4, [1, 2, 3, 4]), (.A 2, [6, 7])], [(.A 3, [0, 2, 3]), (.A 3, [5, 6, 7])],
  [(.D 6, [1, 2, 3, 4, 5, 6])], [(.E 6, [0, 1, 2, 3, 4, 5])], [(.A 6, [0, 2, 3, 4, 5, 6])],
  -- rank 7
  [(.E 7, [0, 1, 2, 3, 4, 5, 6])], [(.E 6, [0, 1, 2, 3, 4, 5]), (.A 1, [7])],
  [(.D 5, [1, 4, 3, 2, 0]), (.A 2, [6, 7])], [(.A 4, [4, 5, 6, 7]), (.A 2, [0, 2]), (.A 1, [1])],
  [(.A 4, [0, 2, 3, 1]), (.A 3, [5, 6, 7])], [(.D 7, [1, 2, 3, 4, 5, 6, 7])],
  [(.A 7, [0, 2, 3, 4, 5, 6, 7])], [(.A 6, [1, 3, 4, 5, 6, 7]), (.A 1, [0])],
  -- rank 8
  [(.E 8, [0, 1, 2, 3, 4, 5, 6, 7])]]

theorem rows_valid : rows.all Row.valid = true := by decide +kernel

theorem rows_types : rows.length = 41 ∧ (rows.map Row.types).Nodup := by decide +kernel

theorem rows_nodup : rows.Nodup := List.Nodup.of_map _ rows_types.2

/-- the table of the paper -/
theorem counts_eq : rows.map Row.count =
    [1, 2, 3, 2, 4, 4, 2] ++ [5, 6, 4, 3, 1, 4] ++ [8, 6, 6, 2, 8, 4, 1, 2] ++
    [9, 3, 8, 2, 4, 2, 8, 3, 3, 2, 0] ++ [2, 4, 4, 4, 2, 0, 0, 0] ++ [1] := by decide +kernel

theorem sum_139 : (rows.map Row.count).sum = 139 := by decide +kernel

/-- the rank of a row -/
def Row.rank (r : Row) : ℕ := (r.types.map SType.rank).sum

/-- The sums over the rows of rank at most 3, of rank 4, …, 8. -/
theorem sum_rank : ((rows.filter fun r => r.rank ≤ 3).map Row.count).sum = 18 ∧
    [4, 5, 6, 7, 8].map (fun k => ((rows.filter fun r => r.rank == k).map Row.count).sum) =
      [23, 37, 44, 16, 1] := by decide +kernel

/-- the 11 types with repeated factors -/
theorem repeated_types : (rows.map Row.types).filter (fun t => !decide t.Nodup) =
    [[.A 1, .A 1], [.A 1, .A 1, .A 1], [.A 1, .A 1, .A 1, .A 1], [.A 2, .A 1, .A 1],
      [.A 2, .A 2], [.A 2, .A 1, .A 1, .A 1], [.A 3, .A 1, .A 1], [.A 2, .A 2, .A 1],
      [.A 2, .A 2, .A 1, .A 1], [.A 4, .A 1, .A 1], [.A 3, .A 3]] := by decide +kernel

/-! ## The 256 sets of nodes -/

/-- the connected sets of nodes of the diagram of `E₈`, with their types -/
def connected : Row := [
  (.E 8, [0, 1, 2, 3, 4, 5, 6, 7]), (.A 7, [0, 2, 3, 4, 5, 6, 7]), (.D 7, [1, 2, 3, 4, 5, 6, 7]),
  (.E 7, [0, 1, 2, 3, 4, 5, 6]), (.A 6, [0, 2, 3, 4, 5, 6]), (.A 6, [1, 3, 4, 5, 6, 7]),
  (.A 6, [2, 3, 4, 5, 6, 7]), (.D 6, [1, 2, 3, 4, 5, 6]), (.E 6, [0, 1, 2, 3, 4, 5]),
  (.A 5, [0, 2, 3, 4, 5]), (.A 5, [1, 3, 4, 5, 6]), (.A 5, [2, 3, 4, 5, 6]),
  (.A 5, [3, 4, 5, 6, 7]), (.D 5, [1, 4, 3, 2, 0]), (.D 5, [1, 2, 3, 4, 5]), (.A 4, [0, 2, 3, 1]),
  (.A 4, [0, 2, 3, 4]), (.A 4, [1, 3, 4, 5]), (.A 4, [2, 3, 4, 5]), (.A 4, [3, 4, 5, 6]),
  (.A 4, [4, 5, 6, 7]), (.D 4, [1, 2, 3, 4]), (.A 3, [0, 2, 3]), (.A 3, [1, 3, 2]),
  (.A 3, [1, 3, 4]), (.A 3, [2, 3, 4]), (.A 3, [3, 4, 5]), (.A 3, [4, 5, 6]), (.A 3, [5, 6, 7]),
  (.A 2, [0, 2]), (.A 2, [1, 3]), (.A 2, [2, 3]), (.A 2, [3, 4]), (.A 2, [4, 5]), (.A 2, [5, 6]),
  (.A 2, [6, 7]), (.A 1, [0]), (.A 1, [1]), (.A 1, [2]), (.A 1, [3]), (.A 1, [4]), (.A 1, [5]),
  (.A 1, [6]), (.A 1, [7])]

/-- the row of a set of nodes: its connected components -/
def rowOf (J : List (Fin 8)) : Row :=
  connected.filter fun c => c.2.all (J.contains ·) &&
    J.all fun j => c.2.contains j || c.2.all fun k => CartanMatrix.E 8 j k == 0

theorem rowOf_spec : (List.finRange 8).sublists'.all (fun J => (rowOf J).valid &&
    ((rowOf J).map Prod.snd).flatten.isPerm J &&
    (rows.map Row.types).contains (rowOf J).types) = true := by decide +kernel

/-- Each set of nodes is the set of nodes of a valid row, with the types of one of the 41 rows. -/
theorem exists_row (J : Finset (Fin 8)) :
    ∃ r : Row, r.valid = true ∧ r.nodes = J ∧ r.types ∈ rows.map Row.types := by
  have h1 : (List.finRange 8).filter (· ∈ J) ∈ (List.finRange 8).sublists' :=
    List.mem_sublists'.mpr List.filter_sublist
  have h2 := List.all_eq_true.mp rowOf_spec _ h1
  rw [Bool.and_eq_true, Bool.and_eq_true, List.isPerm_iff, List.contains_iff_mem] at h2
  refine ⟨_, h2.1.1, ?_, h2.2⟩
  rw [Row.nodes, List.toFinset_eq_of_perm _ _ h2.1.2]
  ext j
  simp

/-- The types of the eight maximal Levi subgroups, for the nodes `0, …, 7` left out, and the numbers
of the table for them. -/
theorem maximal_types :
    let r := (List.finRange 8).map fun i => rowOf ((List.finRange 8).filter fun j => j != i)
    r.map Row.types = [[.D 7], [.A 7], [.A 6, .A 1], [.A 4, .A 2, .A 1], [.A 4, .A 3],
      [.D 5, .A 2], [.E 6, .A 1], [.E 7]] ∧ r.map Row.count = [0, 0, 0, 4, 2, 4, 4, 2] := by
  decide +kernel

end Counts.Icosahedral
