import LeanCounts.Examples.Orientifold
import LeanCounts.Orientifold.Main
/-! # Examples for the table of Theorem 1.1

Context: pure mathematics (matrices, counting). Nothing here concerns cryptography or security.

The parameters are those of `LeanCounts.Examples.Orientifold`.

* `table_sp`: `ℐ - b` is `1` for `Sp(1)`, `M = 2` and for `Sp(3)`, `M = 3`; it is `0` for `Sp(2)`,
  `M = 3`.
* `table_o`: `ℐ - b` is `1` for `O(3)₊` without strings and for `O(2)₋`, `N = 1`; it is `0` for
  `O(4)₋`, `N = 2`, where the index is `1` (`ex_o₂`).
* `table_sp_fin`: `Sp(3)`, `M = 3` with the colour indices `Fin 6` and the flavour indices `Fin 3`.
  -/

namespace Counts.Orientifold.Examples

open Matrix

theorem table_sp :
    (index .sp (J (Fin 1) ℂ) (etaSp 1 0) (√2 / 100) (nuSp 0 fun _ => 1 / 1000) (fun _ => 1) : ℤ) -
      bulkCount .sp 1 2 false = 1 ∧
    (index .sp (J (Fin 3) ℂ) (etaSp 1 1) (√2 / 100) (nuSp 1 fun _ => 1 / 1000) (fun _ => 1) : ℤ) -
      bulkCount .sp 3 3 false = 1 ∧
    (index .sp (J (Fin 2) ℂ) (etaSp 1 1) (√2 / 100) (nuSp 1 fun _ => 1 / 1000) (fun _ => 1) : ℤ) -
      bulkCount .sp 2 3 false = 0 :=
  ⟨(index_sub_bulk_Sp le_rfl (by norm_num) (generic₁ (by norm_num)) false).trans (by decide),
    (index_sub_bulk_Sp (by norm_num) le_rfl (generic₁ (by norm_num)) false).trans (by decide),
    (index_sub_bulk_Sp (by norm_num) le_rfl (generic₁ (by norm_num)) false).trans (by decide)⟩

theorem table_o :
    (index .o (1 : Matrix (Fin 3) (Fin 3) ℂ) (J (Fin 0) ℂ) (√2 / 100)
      (Sum.elim Fin.elim0 fun f => -Fin.elim0 f) (fun _ => 1) : ℤ) - bulkCount .o 3 0 false = 1 ∧
    (index .o (1 : Matrix (Fin 2) (Fin 2) ℂ) (J (Fin 1) ℂ) (√2 / 100)
      (Sum.elim (fun _ => 1 / 1000) fun _ => -(1 / 1000)) det : ℤ) - bulkCount .o 2 2 true = 1 ∧
    (index .o (1 : Matrix (Fin 4) (Fin 4) ℂ) (J (Fin 2) ℂ) (√2 / 100)
      (Sum.elim ![1 / 1000, √3 / 1000] fun f => -![1 / 1000, √3 / 1000] f) det : ℤ) -
      bulkCount .o 4 4 true = 0 :=
  ⟨(index_sub_bulk_O (by norm_num) false (generic₀ (by norm_num))).trans (by decide),
    (index_sub_bulk_O (by norm_num) true (generic₁ (by norm_num))).trans (by decide),
    (index_sub_bulk_O (by norm_num) true (generic₂ (by norm_num))).trans (by decide)⟩

/-- the numbering of the six colour indices of `Sp(3)` -/
def colour : Fin 6 ≃ Fin 3 ⊕ Fin 3 := (finSumFinEquiv (m := 3) (n := 3)).symm

/-- the numbering of three flavour indices -/
def flavour : Fin 3 ≃ (Fin 1 ⊕ Fin 1) ⊕ Fin 1 :=
  (((finSumFinEquiv (m := 1) (n := 1)).sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv).symm

theorem table_sp_fin :
    (index .sp ((J (Fin 3) ℂ).submatrix colour colour) ((etaSp 1 1).submatrix flavour flavour)
      (√2 / 100) (nuSp 1 (fun _ => 1 / 1000) ∘ flavour) (fun _ => 1) : ℤ) -
      bulkCount .sp 3 3 false = 1 :=
  (index_sub_bulk_Sp_rename (by norm_num) le_rfl (generic₁ (by norm_num)) false colour
    flavour).trans (by decide)

end Counts.Orientifold.Examples
