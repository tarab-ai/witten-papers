/-
Context (true and complete): pure mathematics (the Lie algebra `sl₂` over the complex numbers, in
Lean 4). Nothing here concerns cryptography or security.

Example for `LeanCounts/Groups`: for `L = sl₂` with the Hermitian adjoint there is one class of
contributing zeros for `w = √2/5`. That `sl₂` has one class of distinguished homomorphisms is in
`geomlib` (`Geomlib/Algebra/CompactFormExamples.lean`).
-/
import Geomlib.Algebra.CompactFormExamples
import LeanCounts.Groups.Index

namespace Counts.Examples
open Counts.Groups LieAlgebra LieAlgebra.SpecialLinear

/-- The hypotheses of `index_eq_card_distinguished` can hold: for `w = √2/5` there is one class of
contributing zeros in `sl₂`. -/
example : Nat.card {S : Set (sl (Fin 2) ℂ × sl (Fin 2) ℂ × sl (Fin 2) ℂ) // ∃ X A B,
    IsVac CompactForm.slTwo (√2 / 5) X A B ∧ Contributes (√2 / 5) X A B ∧
      S = {z | ∃ φ ∈ compactAut CompactForm.slTwo, z = (φ X, φ A, φ B)}} = 1 := by
  rw [index_eq_card_distinguished CompactForm.slTwo (by positivity)
    (by simpa using irrational_sqrt_two.div_natCast (m := 5) (by norm_num)) ?_ _ le_rfl,
    card_distinguished_slTwo]
  rw [finrank_sl_fin_two]
  have h : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  push_cast
  linarith

end Counts.Examples
