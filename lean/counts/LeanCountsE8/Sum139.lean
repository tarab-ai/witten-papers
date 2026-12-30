/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanCounts.Icosahedral.RowCount
import LeanCountsE8.Levi

/-!
# Theorem 2: exactly 139 classes

Context (true and complete): pure mathematics (Lie algebras, homomorphisms of finite groups, in
Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, Theorem 2. `Γ` is `SL(2,5)` and `AutE8` is `E₈(ℂ)`.

* `exactly_139`: there are exactly 139 classes of homomorphisms `Γ → AutE8`.

The count itself is proved without assumptions: the 41 rows with their types, compared with
Mathlib's Cartan matrices (`rows_valid`), the numbers of choices up to permutations of equal factors
(`labels_count`), the sum (`sum_139`), and the argument (`card_all_classes`).

## What is assumed

Two hypotheses of `exactly_139`, about the actual group `AutE8`:

* `Lemma1`: Lemma 1 of the paper, with the classification of the Levi subgroups of `E₈`: there are
  41 classes, all of different type, one for each member of `rows`.
* `Components r`, for each of the 41 rows: the group `[L, L]` is the product of its simple factors,
  the numbers of classes for the factors are those of Proposition 1, the automorphisms of a factor
  do not change the class, and the normaliser of `L` induces all permutations of isomorphic factors.

For the factors of type `A` and `D` the numbers of Proposition 1 are theorems (`compNum_A`,
`compNum_D`), for `SL_n` and `SO_{2n}`.

## Differences to the paper

None in the statement. The proof of `Components` from Proposition 1 is not in Lean.
-/

namespace Counts
open Icosahedral
open E8Hom (AutE8 IsConjHom)

/-- conjugacy under the normaliser of the Levi subgroup -/
def NormConj {J : Finset (Fin 8)} (ρ ρ' : Γ →* LeviDer J) : Prop :=
  ∃ n ∈ Subgroup.normalizer (Levi J : Set AutE8), ∀ x, n * incl ρ x * n⁻¹ = incl ρ' x

/-- Input: Lemma 1, with the classification of the Levi subgroups of `E₈`: 41 classes, all of
different type. -/
def Lemma1 : Prop :=
  (∀ ρ : Γ →* AutE8, ∃! r : Row, r ∈ rows ∧
    ∃ ρ' : Γ →* LeviDer r.nodes, (cent ρ').Finite ∧ IsConjHom ρ (incl ρ')) ∧
  ∀ r ∈ rows, ∀ ρ ρ' : Γ →* LeviDer r.nodes, (cent ρ).Finite → (cent ρ').Finite →
    IsConjHom (incl ρ) (incl ρ') → NormConj ρ ρ'

/-- Input: Proposition 1, and the facts in the proof of Theorem 2: `[L,L]` is the product of its
factors, the automorphisms of a factor do not change the component, and all permutations of
isomorphic factors occur. `lab i ρ` is the number of the component of the `i`-th factor. -/
def Components (r : Row) : Prop :=
  ∃ lab : Fin r.length → (Γ →* LeviDer r.nodes) → ℕ,
    (fun ρ : Γ →* LeviDer r.nodes => fun i => lab i ρ) '' {ρ | (cent ρ).Finite} =
      {f | ∀ i, f i < compNum (r.get i).1} ∧
    ∀ ρ ρ' : Γ →* LeviDer r.nodes, (cent ρ).Finite → (cent ρ').Finite →
      (NormConj ρ ρ' ↔ ∃ σ : Equiv.Perm (Fin r.length), ∀ i, (r.get (σ i)).1 = (r.get i).1 ∧
        lab i ρ = lab (σ i) ρ')

/-- **Theorem 2.** There are exactly 139 classes of homomorphisms `SL(2,5) → E₈(ℂ)`. -/
theorem exactly_139 (h1 : Lemma1) (h2 : ∀ r ∈ rows, Components r) :
    Nat.card {S : Set (Γ →* AutE8) // ∃ ρ, S = {ρ' | IsConjHom ρ ρ'}} = 139 :=
  (card_all_classes (fun _ h => h) rows_nodup (fun r => LeviDer r.nodes)
    (fun r => Subgroup.normalizer (Levi r.nodes : Set AutE8)) h1.1 h1.2 h2).trans sum_139

end Counts
