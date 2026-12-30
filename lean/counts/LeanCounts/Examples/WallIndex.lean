/-
Context (true and complete): pure mathematics (examples for a formula with Laurent series, in
Lean 4). Nothing here concerns cryptography or security.

Examples for `LeanCounts/Wall/Index.lean` (Theorem 3.1 of `papers/e8-wall/e8-wall.tex`).
  * `isKernelCharacter_formula`   the hypothesis `IsKernelCharacter` holds for every `k` if `K` is
                                  defined by formula (3.1) itself, with all signs `+1`
  * `exists_unit`                 the conditions on `u` can be fulfilled: `u = e^i`
  * the numbers `120`, `119`, `128`, `14`, for `k = 2, 4, 3` with `N_f = 8`, and `(k, N_f) = (2, 7)`
  * `formZ_two`                   formula (3.1) for `V = S₂`, computed directly from the definition
-/
import LeanCounts.Wall.Index
import Mathlib.Analysis.Real.Pi.Irrational

namespace Counts
namespace Wall

/-- Formula (3.1), with all signs `+1`. -/
noncomputable def formulaK (u : ℂ) (n : ℕ × ℕ →₀ ℕ) (g : Stab n) : Ser :=
  HahnSeries.C (1 / density g) * formulaZ g u

theorem isKernelCharacter_formula (k : ℕ) (u : ℂ) : IsKernelCharacter k u (formulaK u) where
  formula _ _ := Filter.Eventually.of_forall fun _ => ⟨1, Or.inl rfl, rfl⟩
  sign := ⟨1, Or.inl rfl, fun _ _ h1 g _ => by rw [formulaK, density_finite h1, div_one]⟩

theorem exists_unit : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ m : ℕ, 0 < m → u ^ m ≠ 1 := by
  refine ⟨Complex.exp Complex.I, ?_, fun m hm h => ?_⟩
  · simpa using Complex.norm_exp_ofReal_mul_I 1
  · rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h1 : (m : ℂ) = n * (2 * Real.pi) := by
      have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring :
        (n : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi) * Complex.I))
      exact this
    have h2 : (m : ℝ) = n * (2 * Real.pi) := by exact_mod_cast h1
    have h3 : n ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul] at h2
      exact hm.ne' (by exact_mod_cast h2)
    refine irrational_pi ⟨(m : ℚ) / (2 * n), ?_⟩
    have h4 : (n : ℝ) ≠ 0 := by exact_mod_cast h3
    push_cast
    rw [h2]
    field_simp

section Numbers

variable {u : ℂ} (hu : ‖u‖ = 1) (hu' : ∀ m : ℕ, 0 < m → u ^ m ≠ 1)

include hu hu'

/-- `k = 2`, `N_f = 8`: the adjoint representation of `SO(16)`. -/
example : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
    index 2 u (1 : Fin 8 → ℂˣ) (formulaK u) 0 = s * 120 := by
  obtain ⟨s, e, hs, -, h⟩ := index_P (Nf := 8) one_le_two (by norm_num) le_rfl hu hu'
    (isKernelCharacter_formula 2 u)
  refine ⟨s, hs, (h 1).trans ?_⟩
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  norm_num [chL2, chV]

/-- `k = 4`, `N_f = 8`: one singlet of the opposite sign. -/
example : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
    index 4 u (1 : Fin 8 → ℂˣ) (formulaK u) 0 = s * (120 - 1) := by
  obtain ⟨s, e, hs, -, h⟩ := index_P (k := 4) (Nf := 8) (by norm_num) (by norm_num) le_rfl hu hu'
    (isKernelCharacter_formula 4 u)
  refine ⟨s, hs, (h 1).trans ?_⟩
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  norm_num [chL2, chV]

/-- `k = 3`, `N_f = 8`: a half-spinor. -/
example : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
    index 3 u (1 : Fin 8 → ℂˣ) (formulaK u) 0 = s * 128 := by
  obtain ⟨s, e, hs, -, h⟩ := index_P (k := 3) (Nf := 8) (by norm_num) (by norm_num) le_rfl hu hu'
    (isKernelCharacter_formula 3 u)
  refine ⟨s, hs, (h 1).trans ?_⟩
  rw [ite_eq_left rfl, ite_eq_left (by decide)]
  norm_num [chSpin]

/-- `k = 2`, `N_f = 7`: the vector of `SO(14)`. -/
example : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
    index 2 u (1 : Fin 7 → ℂˣ) (formulaK u) 0 = s * 14 := by
  obtain ⟨s, e, hs, -, h⟩ := index_P (k := 2) (Nf := 7) (by norm_num) (by norm_num) (by norm_num)
    hu hu' (isKernelCharacter_formula 2 u)
  refine ⟨s, hs, (h 1).trans ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩]
  norm_num [chV]

end Numbers

private theorem fac_wt {b a : ℤ} (z : ℂ) (h : b ≠ 0 ∨ a ≠ 0) :
    fac (wt b a, z) = 1 - mono (wt b a, z) := by
  refine ite_eq_right fun h1 => ?_
  have h2 : wt b a = wt 0 0 := congrArg Prod.fst h1
  have h3 := wt_inj.1 h2
  omega

private theorem fac_one : fac (wt 0 0, 1) = 1 := ite_eq_left rfl

/-- Formula (3.1) for `V = S₂`, from the definition: `-β³` divided by `1 - β/α`, `1 - β²` and
`1 - β^{3/2} α^{1/2} u^{±1}`. -/
theorem formZ_two (u : ℂ) : formZ (str 2 0 1) u =
    -mono (wt 6 0, 1) / ((1 - mono (wt 2 (-2), 1)) * (1 - mono (wt 4 0, 1)) *
      (1 - mono (wt 3 1, u)) * (1 - mono (wt 3 1, u⁻¹))) := by
  have h1 : str 2 0 1 = {(wt 1 0, 1), (wt (-1) 0, 1)} := by
    simp [str, Multiset.range_succ]
  have h2 : ext2 (str 2 0 1) = {(wt 0 0, 1)} := by
    rw [h1, Multiset.insert_eq_cons, ext2_cons, ← Multiset.cons_zero, ext2_cons, ext2_zero]
    simp only [Multiset.map_zero, Multiset.map_cons, zero_add, mulW_wt, one_mul]
    rfl
  have h3 : sym2 (str 2 0 1) = {(wt 0 0, 1), (wt 2 0, 1), (wt (-2) 0, 1)} := by
    rw [sym2, h2, h1]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, mulW_wt, one_mul]
    rfl
  have h4 : ((0 : Wt), (1 : ℂ)) = (wt 0 0, 1) := rfl
  have key : mono (wt 4 2, 1) * (1 - mono (wt 2 (-2), 1)) =
      -mono (wt 6 0, 1) * (1 - mono (wt (-2) 2, 1)) := by
    have e1 : mono (wt 4 2, 1) * mono (wt 2 (-2), 1) = mono (wt 6 0, 1) := by
      rw [mono_mul, one_mul]; rfl
    have e2 : mono (wt 6 0, 1) * mono (wt (-2) 2, 1) = mono (wt 4 2, 1) := by
      rw [mono_mul, one_mul]; rfl
    linear_combination -e1 - e2
  have hne : ∀ (b a : ℤ) (z : ℂ), b ≠ 0 ∨ a ≠ 0 → 1 - mono (wt b a, z) ≠ 0 := fun b a z h => by
    rw [← fac_wt z h]; exact fac_ne_zero _
  have h5 : prodOne (hyper u) = (1 - mono (wt 0 2, 1)) * ((1 - mono (wt 2 0, 1)) *
      ((1 - mono (wt 1 1, u)) * (1 - mono (wt 1 1, u⁻¹)))) := by
    rw [prodOne_eq, hyper]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [fac_wt _ (by simp), fac_wt _ (by simp), fac_wt _ (by simp), fac_wt _ (by simp)]
  rw [formZ, h2, h3, h5, div_eq_div_iff]
  · rw [prodOne_eq, prodOne_eq, hyper, gaugino, h4]
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, tensor_cons, tensor_zero,
      Multiset.map_add, Multiset.prod_add, Multiset.map_cons, Multiset.map_zero, mulW_wt, one_mul,
      Multiset.prod_cons, Multiset.prod_zero, Multiset.card_cons, Multiset.card_zero]
    norm_num only [mul_one]
    rw [fac_one]
    simp only [fac_wt, ne_eq, OfNat.ofNat_ne_zero, not_false_iff, true_or, or_true,
      neg_eq_zero, one_ne_zero]
    linear_combination (1 - mono (wt 0 2, 1)) * (1 - mono (wt 2 0, 1)) *
      (1 - mono (wt 1 1, u)) * (1 - mono (wt 1 1, u⁻¹)) * (1 - mono (wt 2 2, 1)) *
      (1 - mono (wt (-1) 1, u)) * (1 - mono (wt (-1) 1, u⁻¹)) * (1 - mono (wt 4 0, 1)) *
      (1 - mono (wt 3 1, u)) * (1 - mono (wt 3 1, u⁻¹)) * key
  · exact prodOne_ne_zero _
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _ _ _ (by simp)) (hne _ _ _ (by simp)))
      (hne _ _ _ (by simp))) (hne _ _ _ (by simp))

end Wall
end Counts
