import LeanCounts.Orientifold.Parity
/-! # Examples for the state in the bulk

Context: pure mathematics (matrices, exterior algebra, signs). Nothing here concerns cryptography or
security.

* `ground_e₁`, `ground_neg_e₁`: at the point `x = e₁` the modes 2, 3 are filled, at `-e₁` the modes
  0, 1.
* `ker_e₁`: they span the lowest level (`groundState_spec`).
* `exchange_e₁`: `n` maps the state with the modes 2, 3 to minus the state with the modes 0, 1.
* `bulk_Sp` for `(k, M) = (1, 1)`, `(1, 2)`, `(2, 1)`, `bulk_O` for `O(2)₋`, `O(4)₋`, `O(2)₊`.
* The hypotheses of `heavy_sign` can hold for `e = 1` and `e = -1`, and those of `zeroMode_sign`.
-/

namespace Counts.Orientifold.Examples

open Matrix

/-- the unit vector `e₁` of `ℝ⁵`; its index is `0` -/
def e₁ : Fin 5 → ℝ := Pi.single 0 1

theorem norm_e₁ : ∑ i, e₁ i ^ 2 = 1 := by simp [e₁, Fin.sum_univ_five]

theorem norm_neg_e₁ : ∑ i, (-e₁) i ^ 2 = 1 := by simpa using norm_e₁

/-- the state in which the modes of `S` are filled -/
def filled (S : Finset (Fin 4)) : FockS := Pi.single S 1

theorem smul_filled (c : ℂ) : c • filled {0, 1} = evenVec 0 c 0 0 0 0 0 0 ∧
    c • filled {2, 3} = evenVec 0 0 0 0 0 0 c 0 := by
  constructor <;> ext T
  · by_cases h : T = {0, 1}
    · subst h; simp [filled, evenVec]
    · simp [filled, evenVec, h]
  · by_cases h : T = {2, 3}
    · subst h; simp [filled, (evenVec_apply 0 0 0 0 0 0 c 0).2.2.2.2.2.2.2.1]
    · simp [filled, evenVec, h]

theorem ground_e₁ : groundState e₁ = (4 : ℂ) • filled {2, 3} := by
  rw [groundState_eq, (smul_filled 4).2]
  congr 1 <;> simp [e₁]
  norm_num

theorem ground_neg_e₁ : groundState (-e₁) = (4 : ℂ) • filled {0, 1} := by
  rw [groundState_eq, (smul_filled 4).1]
  congr 1 <;> simp [e₁]
  norm_num

theorem ker_e₁ : LinearMap.ker (Matrix.toLin' (massTerm e₁ + (2 : ℂ) • 1)) =
    Submodule.span ℂ {filled {2, 3}} := by
  rw [(groundState_spec norm_e₁).1, ground_e₁]
  exact Submodule.span_singleton_smul_eq (by norm_num) _

theorem exchange_e₁ : nString *ᵥ filled {2, 3} = -filled {0, 1} := by
  have h := string_sign e₁
  rw [ground_e₁, ground_neg_e₁, mulVec_smul, ← smul_neg] at h
  exact smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) h

/-- The hypothesis of `bulk_Sp` holds for `cs = -1`. -/
theorem sign_strings (x : Fin 5 → ℝ) (_ : ∑ i, x i ^ 2 = 1) :
    nString *ᵥ groundState x = (-1 : ℂ) • groundState (-x) := by
  rw [string_sign, neg_one_smul]

example : bulkSign (-1) (1 * 1) 1 false ≠ 1 := fun h =>
  absurd ((bulk_Sp 1 1 sign_strings).1 h) (by decide)

example : bulkSign (-1) (1 * 2) 1 false = 1 := (bulk_Sp 1 2 sign_strings).2 (by decide)

example : bulkSign (-1) (2 * 1) 2 false = 1 := (bulk_Sp 2 1 sign_strings).2 (by decide)

example : bulkSign 1 0 1 true ≠ 1 := fun h => absurd ((bulk_O 1 0 true).1 h rfl) (by decide)

example : bulkSign 1 0 2 true = 1 := (bulk_O 2 0 true).2 fun _ => by decide

example : bulkSign 1 0 1 false = 1 := (bulk_O 1 0 false).2 fun h => absurd h (by decide)

example : (fromBlocks 0 1 1 0 :
    Matrix ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)) ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)) ℂ).det = 1 :=
  heavy_sign 1 1 (Or.inl rfl) (by simp)

example : (fromBlocks 0 1 (-1) 0 :
    Matrix ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)) ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)) ℂ).det = 1 :=
  heavy_sign 1 (-1) (Or.inr rfl) (by simp)

example : ∏ _a ∈ ({0, 1} : Finset (Fin 4)), (-1 : ℂ) = 1 := zeroMode_sign (by decide)

end Counts.Orientifold.Examples
