/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Harmonic homogeneous polynomials

Let `K` be a field of characteristic `0` and `N ≥ 1` the number of variables. The Laplace operator
maps the homogeneous polynomials of degree `k + 2` onto those of degree `k`, and every homogeneous
polynomial of degree `k` is a sum of polynomials `|x|^{2j} h` with `h` harmonic and homogeneous of
degree `k - 2j`.

## Main statements

* `HarmonicPolynomial.homogeneousSubmodule_le_span`: the decomposition.
* `HarmonicPolynomial.map_laplace`: the Laplace operator is surjective.
* `HarmonicPolynomial.finrank_harmonic_add`, `finrank_harmonic_four`: the dimension of the space of
  harmonic polynomials.
-/

open MvPolynomial Module

namespace HarmonicPolynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

variable (K ι) in
/-- The polynomial `|x|² = ∑ xᵢ²`. -/
noncomputable def normSq : MvPolynomial ι K := ∑ i, X i ^ 2

variable (K ι) in
/-- The Laplace operator `∑ ∂ᵢ²` on polynomials. -/
noncomputable def laplace : MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

variable (K ι) in
/-- The harmonic homogeneous polynomials of degree `k`. -/
noncomputable def harmonic (k : ℕ) : Submodule K (MvPolynomial ι K) :=
  homogeneousSubmodule ι K k ⊓ (laplace K ι).ker

theorem laplace_apply (p : MvPolynomial ι K) : laplace K ι p = ∑ i, pderiv i (pderiv i p) := by
  simp [laplace]

theorem mem_harmonic {k : ℕ} {p : MvPolynomial ι K} :
    p ∈ harmonic K ι k ↔ p.IsHomogeneous k ∧ laplace K ι p = 0 := Iff.rfl

theorem isHomogeneous_normSq : (normSq K ι).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

theorem pderiv_normSq (i : ι) : pderiv i (normSq K ι) = 2 * X i := by
  classical
  simp [normSq, pderiv_X, Pi.single_apply]

/-- `Δ (|x|² p) = (2N + 4k) p + |x|² Δ p` for a homogeneous polynomial `p` of degree `k`. -/
theorem laplace_normSq_mul {k : ℕ} {p : MvPolynomial ι K} (hp : p.IsHomogeneous k) :
    laplace K ι (normSq K ι * p) =
      (2 * Fintype.card ι + 4 * k : K) • p + normSq K ι * laplace K ι p := by
  have h (i : ι) : pderiv i (pderiv i (normSq K ι * p)) =
      2 * p + 4 * (X i * pderiv i p) + normSq K ι * pderiv i (pderiv i p) := by
    have h2 : pderiv i (2 : MvPolynomial ι K) = 0 := (pderiv i).map_natCast 2
    simp only [Derivation.leibniz, pderiv_normSq, map_add, smul_eq_mul, pderiv_X_self, h2]
    ring
  simp only [laplace_apply, h, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_X_mul_pderiv]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_C_mul, nsmul_eq_mul, map_add, map_mul,
    map_natCast, map_ofNat]
  ring

/-- `Δ (|x|^{2j+2} h) = (2j+2)(2j+2k+N) |x|^{2j} h` for a harmonic polynomial `h` of degree `k`. -/
theorem laplace_normSq_pow_mul {k : ℕ} {h : MvPolynomial ι K} (hh : h ∈ harmonic K ι k) (j : ℕ) :
    laplace K ι (normSq K ι ^ (j + 1) * h) =
      ((2 * j + 2) * (2 * j + 2 * k + Fintype.card ι) : K) • (normSq K ι ^ j * h) := by
  induction j with
  | zero =>
    rw [zero_add, pow_one, laplace_normSq_mul hh.1, hh.2, mul_zero, add_zero, pow_zero, one_mul]
    congr 1
    push_cast
    ring
  | succ j ih =>
    have h1 : (normSq K ι ^ (j + 1) * h).IsHomogeneous (2 * (j + 1) + k) :=
      (isHomogeneous_normSq.pow _).mul hh.1
    rw [pow_succ', mul_assoc, laplace_normSq_mul h1, ih, mul_smul_comm, ← mul_assoc, ← pow_succ',
      ← add_smul]
    congr 1
    push_cast
    ring

theorem isHomogeneous_laplace {k : ℕ} {p : MvPolynomial ι K} (hp : p.IsHomogeneous k) :
    (laplace K ι p).IsHomogeneous (k - 2) := by
  rw [laplace_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => hp.pderiv.pderiv

theorem laplace_eq_zero {k : ℕ} (hk : k < 2) {p : MvPolynomial ι K} (hp : p.IsHomogeneous k) :
    laplace K ι p = 0 := by
  rw [laplace_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (pderiv i p).IsHomogeneous 0 := by
    have := hp.pderiv (i := i)
    rwa [show k - 1 = 0 by omega] at this
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h1
  rw [h1, pderiv_C]

variable [CharZero K] [Nonempty ι]

/-- **The decomposition.** Every homogeneous polynomial of degree `k` is a sum of polynomials
`|x|^{2j} h` with `h` harmonic and homogeneous of degree `k - 2j`. -/
theorem homogeneousSubmodule_le_span (k : ℕ) : homogeneousSubmodule ι K k ≤ Submodule.span K
    {p | ∃ j m h, m + 2 * j = k ∧ h ∈ harmonic K ι m ∧ p = normSq K ι ^ j * h} := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p hp
  rcases lt_or_ge k 2 with hk | hk
  · exact Submodule.subset_span ⟨0, k, p, by simp, ⟨hp, laplace_eq_zero hk hp⟩, by simp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : ∀ q ∈ Submodule.span K
      {p | ∃ j m h, m + 2 * j = k ∧ h ∈ harmonic K ι m ∧ p = normSq K ι ^ j * h},
      ∃ s ∈ Submodule.span K {p | ∃ j m h, m + 2 * j = k + 2 ∧ h ∈ harmonic K ι m ∧
        p = normSq K ι ^ j * h}, s.IsHomogeneous (k + 2) ∧ laplace K ι s = q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨j, m, h, hj, hh, rfl⟩ := hq
      have hc : ((2 * j + 2) * (2 * j + 2 * m + Fintype.card ι) : K) ≠ 0 := by
        have : 0 < Fintype.card ι := Fintype.card_pos
        exact_mod_cast (by positivity : (2 * j + 2) * (2 * j + 2 * m + Fintype.card ι) ≠ 0)
      refine ⟨((2 * j + 2) * (2 * j + 2 * m + Fintype.card ι) : K)⁻¹ • (normSq K ι ^ (j + 1) * h),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j + 1, m, h, by omega, hh, rfl⟩), ?_, ?_⟩
      · refine (homogeneousSubmodule ι K _).smul_mem _ ?_
        have := (isHomogeneous_normSq.pow (j + 1)).mul hh.1
        rwa [show 2 * (j + 1) + m = k + 2 by omega] at this
      · rw [map_smul, laplace_normSq_pow_mul hh, inv_smul_smul₀ hc]
    | zero => exact ⟨0, zero_mem _, isHomogeneous_zero _ _ _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, h1, h2, h3⟩ := hx
      obtain ⟨t, h4, h5, h6⟩ := hy
      exact ⟨s + t, add_mem h1 h4, h2.add h5, by rw [map_add, h3, h6]⟩
    | smul a x _ hx =>
      obtain ⟨s, h1, h2, h3⟩ := hx
      exact ⟨a • s, Submodule.smul_mem _ a h1, (homogeneousSubmodule ι K _).smul_mem a h2,
        by rw [map_smul, h3]⟩
  obtain ⟨s, hs, hs', h2⟩ := h1 _ (ih k (by omega) (isHomogeneous_laplace hp))
  have h3 : p - s ∈ harmonic K ι (k + 2) :=
    ⟨(homogeneousSubmodule ι K _).sub_mem hp hs',
      LinearMap.mem_ker.2 (by rw [map_sub, h2, sub_self])⟩
  rw [← sub_add_cancel p s]
  exact add_mem (Submodule.subset_span ⟨0, k + 2, p - s, by simp, h3, by simp⟩) hs

/-- **The Laplace operator is surjective** from the homogeneous polynomials of degree `k + 2` onto
those of degree `k`. -/
theorem map_laplace (k : ℕ) :
    (homogeneousSubmodule ι K (k + 2)).map (laplace K ι) = homogeneousSubmodule ι K k := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact isHomogeneous_laplace hp
  · refine (homogeneousSubmodule_le_span k).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, m, h, hj, hh, rfl⟩
    have hc : ((2 * j + 2) * (2 * j + 2 * m + Fintype.card ι) : K) ≠ 0 := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      exact_mod_cast (by positivity : (2 * j + 2) * (2 * j + 2 * m + Fintype.card ι) ≠ 0)
    refine ⟨((2 * j + 2) * (2 * j + 2 * m + Fintype.card ι) : K)⁻¹ • (normSq K ι ^ (j + 1) * h),
      (homogeneousSubmodule ι K _).smul_mem _ ?_, ?_⟩
    · have := (isHomogeneous_normSq.pow (j + 1)).mul hh.1
      rwa [show 2 * (j + 1) + m = k + 2 by omega] at this
    · rw [map_smul, laplace_normSq_pow_mul hh, inv_smul_smul₀ hc]

omit [CharZero K] [Nonempty ι] in
instance finite_homogeneousSubmodule (k : ℕ) : Module.Finite K (homogeneousSubmodule ι K k) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ k)

omit [CharZero K] [Nonempty ι] in
instance finite_harmonic (k : ℕ) : Module.Finite K (harmonic K ι k) :=
  Submodule.finiteDimensional_of_le (inf_le_left : _ ≤ homogeneousSubmodule ι K k)

omit [CharZero K] [Nonempty ι] in
/-- The dimension of the space of homogeneous polynomials of degree `k`. -/
theorem finrank_homogeneousSubmodule (k : ℕ) :
    finrank K (homogeneousSubmodule ι K k) = (Fintype.card ι).multichoose k := by
  classical
  have h1 : LinearIndependent K
      (fun d : (Finset.univ : Finset ι).finsuppAntidiag k => monomial d.1 (1 : K)) := by
    have := (basisMonomials ι K).linearIndependent.comp
      (Subtype.val : (Finset.univ : Finset ι).finsuppAntidiag k → _) Subtype.val_injective
    simpa [Function.comp_def] using this
  have h2 : homogeneousSubmodule ι K k = Submodule.span K (Set.range
      (fun d : (Finset.univ : Finset ι).finsuppAntidiag k => monomial d.1 (1 : K))) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single]
    congr 1
    ext p
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum, single_eq_monomial]
  rw [h2, finrank_span_eq_card h1, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

/-- **The dimension of the space of harmonic polynomials.** -/
theorem finrank_harmonic_add (k : ℕ) : finrank K (harmonic K ι (k + 2)) +
    (Fintype.card ι).multichoose k = (Fintype.card ι).multichoose (k + 2) := by
  have h1 := ((laplace K ι).domRestrict
    (homogeneousSubmodule ι K (k + 2))).finrank_range_add_finrank_ker
  have h2 : ((laplace K ι).domRestrict (homogeneousSubmodule ι K (k + 2))).ker =
      (harmonic K ι (k + 2)).comap (homogeneousSubmodule ι K (k + 2)).subtype := by
    ext p
    simp [mem_harmonic, LinearMap.mem_ker, (mem_homogeneousSubmodule _ _).1 p.2]
  have h3 : harmonic K ι (k + 2) ≤ homogeneousSubmodule ι K (k + 2) := inf_le_left
  rw [LinearMap.range_domRestrict, map_laplace, finrank_homogeneousSubmodule,
    finrank_homogeneousSubmodule, h2, (Submodule.comapSubtypeEquivOfLe h3).finrank_eq] at h1
  rw [← h1, add_comm]

omit [CharZero K] [Nonempty ι] in
/-- In the degrees `0` and `1` every homogeneous polynomial is harmonic. -/
theorem finrank_harmonic_of_lt {k : ℕ} (hk : k < 2) :
    finrank K (harmonic K ι k) = (Fintype.card ι).multichoose k := by
  have h : harmonic K ι k = homogeneousSubmodule ι K k :=
    inf_eq_left.2 fun p hp => laplace_eq_zero hk hp
  rw [h, finrank_homogeneousSubmodule]

omit [Nonempty ι] in
/-- In four variables the space of harmonic polynomials of degree `k` has the dimension
`(k + 1)²`. -/
theorem finrank_harmonic_four (hι : Fintype.card ι = 4) (k : ℕ) :
    finrank K (harmonic K ι k) = (k + 1) ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h (j : ℕ) : 6 * Nat.multichoose 4 j = (j + 1) * (j + 2) * (j + 3) := by
    rw [Nat.multichoose_eq, show 4 + j - 1 = j + 3 by omega, Nat.choose_symm_add,
      show 6 = Nat.factorial 3 from rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial]
    ring
  obtain hk | ⟨j, rfl⟩ : k < 2 ∨ ∃ j, k = j + 2 := by
    rcases lt_or_ge k 2 with hk | hk
    · exact Or.inl hk
    · exact Or.inr (Nat.exists_eq_add_of_le' hk)
  · have h1 := h k
    rw [finrank_harmonic_of_lt hk, hι]
    interval_cases k <;> omega
  · have h1 := finrank_harmonic_add (K := K) (ι := ι) j
    have h2 := h j
    have h3 := h (j + 2)
    rw [hι] at h1
    nlinarith

end HarmonicPolynomial
