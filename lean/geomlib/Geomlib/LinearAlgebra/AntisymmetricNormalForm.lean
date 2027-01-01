/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The normal form of a complex antisymmetric matrix

For every antisymmetric complex matrix `A` there is a unitary matrix `U` such that `A = U B Uᵀ`,
where `B` is a block diagonal matrix with the blocks `(0, c; -c, 0)`, `c ≥ 0`, and `0`.

The proof works with the conjugate-linear map `J v = A v̄`. It is antisymmetric,
`⟪u, J v⟫ = -⟪v, J u⟫`, so `-J²` is a positive linear map. A unit eigenvector `u` of `-J²` with the
eigenvalue `s² > 0` and the vector `u' = -J u / s` span a plane on which `J` is a block, and the
orthogonal complement of the plane is invariant under `J`. Induction on the dimension.

## Main definitions

* `AntisymmetricNormalForm.IsAntisymm J`: the conjugate-linear map `J` is antisymmetric.
* `AntisymmetricNormalForm.blocks c`: the entries of the normal form.

## Main results

* `AntisymmetricNormalForm.IsAntisymm.exists_orthonormal`: the normal form of an antisymmetric
  conjugate-linear map in an orthonormal basis.
* `AntisymmetricNormalForm.exists_unitary_mul_blocks_mul_transpose`: the normal form of a matrix.

## References

* D. C. Youla, *A normal form for a matrix under the unitary congruence group*,
  Canad. J. Math. 13 (1961), 694-704
-/

open Module
open scoped InnerProductSpace ComplexConjugate

namespace AntisymmetricNormalForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A conjugate-linear map is antisymmetric if `⟪u, J v⟫ = -⟪v, J u⟫`. -/
def IsAntisymm (J : V →ₛₗ[starRingEnd ℂ] V) : Prop := ∀ u v, ⟪u, J v⟫_ℂ = -⟪v, J u⟫_ℂ

theorem IsAntisymm.inner_self {J : V →ₛₗ[starRingEnd ℂ] V} (hJ : IsAntisymm J) (v : V) :
    ⟪v, J v⟫_ℂ = 0 := by
  have h := hJ v v
  linear_combination h / 2

/-- `⟪u, J (J v)⟫ = -⟪J v, J u⟫`. -/
theorem IsAntisymm.inner_apply_apply {J : V →ₛₗ[starRingEnd ℂ] V} (hJ : IsAntisymm J) (u v : V) :
    ⟪u, J (J v)⟫_ℂ = -⟪J v, J u⟫_ℂ := hJ u (J v)

/-- A linear map `T` with `⟪u, T v⟫ = ⟪J v, J u⟫`, that is `T = -J²`. -/
noncomputable def negSq (J : V →ₛₗ[starRingEnd ℂ] V) : V →ₗ[ℂ] V where
  toFun v := -J (J v)
  map_add' u v := by simp only [map_add, neg_add]
  map_smul' c v := by simp

theorem negSq_apply (J : V →ₛₗ[starRingEnd ℂ] V) (v : V) : negSq J v = -J (J v) := rfl

theorem IsAntisymm.inner_negSq {J : V →ₛₗ[starRingEnd ℂ] V} (hJ : IsAntisymm J) (u v : V) :
    ⟪u, negSq J v⟫_ℂ = ⟪J v, J u⟫_ℂ := by
  rw [negSq_apply, inner_neg_right, hJ.inner_apply_apply, neg_neg]

/-- An antisymmetric map which is not zero has a unit vector `u` with `J (J u) = -s² u`, `s > 0`. -/
theorem IsAntisymm.exists_eigenvector [FiniteDimensional ℂ V] {J : V →ₛₗ[starRingEnd ℂ] V}
    (hJ : IsAntisymm J) (h0 : J ≠ 0) :
    ∃ u : V, ‖u‖ = 1 ∧ ∃ s : ℝ, 0 < s ∧ J (J u) = -((s : ℂ) ^ 2 • u) := by
  set T := negSq J with hT
  have hT0 : ∃ x, T x ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (LinearMap.ext fun x => ?_)
    have h1 := hJ.inner_negSq x x
    rw [← hT, h x, inner_zero_right] at h1
    simpa using inner_self_eq_zero.1 h1.symm
  have hmap : ∀ x ∈ LinearMap.range T, T x ∈ LinearMap.range T := fun x _ => ⟨x, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hT0
  have : Nontrivial (LinearMap.range T) :=
    ⟨⟨⟨T x₀, x₀, rfl⟩, 0, fun h => hx₀ (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.restrict hmap)
  obtain ⟨⟨v, y, hy⟩, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hTv : T v = μ • v := congrArg Subtype.val hv.apply_eq_smul
  have h1 : μ * ⟪v, v⟫_ℂ = ⟪J v, J v⟫_ℂ := by
    rw [← hJ.inner_negSq, ← hT, hTv, inner_smul_right]
  have hJv : J v ≠ 0 := fun h => by
    have h2 : T v = 0 := by rw [hT, negSq_apply, h, map_zero, neg_zero]
    have h3 : ⟪v, v⟫_ℂ = 0 := by
      have h4 : ⟪y, T v⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [hT, hJ.inner_negSq, ← inner_conj_symm, ← hJ.inner_negSq, ← hT, hy,
          inner_conj_symm]
      rw [← h4, h2, inner_zero_right]
    exact hv0 (inner_self_eq_zero.1 h3)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hnJ : 0 < ‖J v‖ := norm_pos_iff.2 hJv
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ‖J v‖ / ‖v‖, by positivity, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  · have h5 : J (J v) = -(μ • v) := by rw [← hTv, hT, negSq_apply, neg_neg]
    have h6 : μ = ((‖J v‖ / ‖v‖ : ℝ) : ℂ) ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have h7 : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnv.ne'
      push_cast
      rw [div_pow, eq_div_iff (pow_ne_zero 2 h7)]
      exact h1
    rw [map_smulₛₗ, map_smulₛₗ, h5, h6]
    simp only [Complex.conj_ofReal, smul_neg]
    rw [smul_comm]

/-- An antisymmetric map on a space of dimension at least 2 has an orthonormal pair `u, u'` with
`J u = -s u'`, `J u' = s u`, `s ≥ 0`. -/
theorem IsAntisymm.exists_pair [FiniteDimensional ℂ V] {J : V →ₛₗ[starRingEnd ℂ] V}
    (hJ : IsAntisymm J) (hV : 2 ≤ finrank ℂ V) :
    ∃ u u' : V, ‖u‖ = 1 ∧ ‖u'‖ = 1 ∧ ⟪u, u'⟫_ℂ = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧
      J u = -((s : ℂ) • u') ∧ J u' = (s : ℂ) • u := by
  by_cases h0 : J = 0
  · have b := stdOrthonormalBasis ℂ V
    refine ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b.orthonormal.1 _, b.orthonormal.1 _,
      b.orthonormal.2 (by simp), 0, le_rfl, ?_, ?_⟩ <;> simp [h0]
  · obtain ⟨u, hu, s, hs, h⟩ := hJ.exists_eigenvector h0
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hJu : ‖J u‖ = s := by
      have h1 := hJ.inner_apply_apply u u
      rw [h, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hu] at h1
      have h2 : ‖J u‖ ^ 2 = s ^ 2 := by
        apply Complex.ofReal_injective
        push_cast
        have h3 := neg_injective h1
        simpa using h3.symm
      exact (pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero).1 h2
    refine ⟨u, -(((s⁻¹ : ℝ) : ℂ) • J u), hu, ?_, ?_, s, hs.le, ?_, ?_⟩
    · rw [norm_neg, norm_smul, hJu, Complex.norm_real, norm_inv, Real.norm_of_nonneg hs.le,
        inv_mul_cancel₀ hs.ne']
    · rw [inner_neg_right, inner_smul_right, hJ.inner_self, mul_zero, neg_zero]
    · rw [smul_neg, neg_neg, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hs', one_smul]
    · rw [map_neg, map_smulₛₗ, h, Complex.conj_ofReal, smul_neg, neg_neg, smul_smul,
        Complex.ofReal_inv]
      congr 1
      field_simp

/-- The entries of the normal form: the blocks `(0, c k; -c k, 0)` in the rows and columns
`2 k, 2 k + 1`, and `0` everywhere else. -/
noncomputable def blocks (c : ℕ → ℝ) (i j : ℕ) : ℂ :=
  if i % 2 = 0 ∧ j = i + 1 then (c (i / 2) : ℂ) else
    if j % 2 = 0 ∧ i = j + 1 then -(c (j / 2) : ℂ) else 0

theorem blocks_add_two (c : ℕ → ℝ) (i j : ℕ) :
    blocks c (i + 2) (j + 2) = blocks (fun k => c (k + 1)) i j := by
  have h1 : (i + 2) / 2 = i / 2 + 1 := by omega
  have h2 : (j + 2) / 2 = j / 2 + 1 := by omega
  simp only [blocks, Nat.add_mod_right, h1, h2, Nat.add_right_comm _ 2 1, Nat.add_right_cancel_iff]

theorem blocks_zero_add_two (c : ℕ → ℝ) (j : ℕ) : blocks c 0 (j + 2) = 0 := by simp [blocks]

theorem blocks_one_add_two (c : ℕ → ℝ) (j : ℕ) : blocks c 1 (j + 2) = 0 := by simp [blocks]

theorem blocks_add_two_zero (c : ℕ → ℝ) (i : ℕ) : blocks c (i + 2) 0 = 0 := by simp [blocks]

theorem blocks_add_two_one (c : ℕ → ℝ) (i : ℕ) : blocks c (i + 2) 1 = 0 := by simp [blocks]

/-- **Normal form of an antisymmetric conjugate-linear map.** There is an orthonormal basis in which
the matrix of the map has the blocks `(0, c k; -c k, 0)` with `c k ≥ 0` on the diagonal, and `0`
everywhere else. -/
theorem IsAntisymm.exists_orthonormal : ∀ (n : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {J : V →ₛₗ[starRingEnd ℂ] V},
    IsAntisymm J → finrank ℂ V = n → ∃ e : Fin n → V, Orthonormal ℂ e ∧
      ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ i : Fin n, J (e i) = ∑ j : Fin n, blocks c j i • e j
  | 0, V, _, _, _, J, _, _ =>
    ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, 0, fun _ => le_rfl, fun i => i.elim0⟩
  | 1, V, _, _, _, J, hJ, hV => by
    let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hV)
    refine ⟨b, b.orthonormal, 0, fun _ => le_rfl, fun i => ?_⟩
    rw [← b.sum_repr (J (b i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subsingleton.elim j i, b.repr_apply_apply, hJ.inner_self]
    simp [blocks]
  | n + 2, V, _, _, _, J, hJ, hV => by
    obtain ⟨u, u', hu, hu', huu, s, hs, h1, h2⟩ := hJ.exists_pair (by omega)
    set K : Submodule ℂ V := Submodule.span ℂ (Set.range ![u, u']) with hK
    have ho : Orthonormal ℂ ![u, u'] := by
      refine orthonormal_vecCons_iff.2 ⟨hu, ?_, orthonormal_vecCons_iff.2 ⟨hu', ?_, ?_⟩⟩
      · simpa using huu
      · exact fun i => i.elim0
      · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    have hKn : finrank ℂ K = 2 := by
      rw [hK, finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]
    have hW : finrank ℂ Kᗮ = n := Submodule.finrank_add_finrank_orthogonal' (by omega)
    have hmem : ∀ x, x ∈ Kᗮ ↔ ⟪u, x⟫_ℂ = 0 ∧ ⟪u', x⟫_ℂ = 0 := fun x => by
      rw [hK, Submodule.mem_orthogonal]
      constructor
      · exact fun h => ⟨h u (Submodule.subset_span ⟨0, rfl⟩), h u' (Submodule.subset_span ⟨1, rfl⟩)⟩
      · rintro ⟨e1, e2⟩ y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          fin_cases i
          · exact e1
          · exact e2
        | zero => exact inner_zero_left x
        | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
        | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
    have hJW : ∀ x : Kᗮ, (J.domRestrict Kᗮ) x ∈ Kᗮ := fun x => by
      obtain ⟨e1, e2⟩ := (hmem x).1 x.2
      have f1 : ⟪(x : V), u⟫_ℂ = 0 := by rw [← inner_conj_symm, e1, map_zero]
      have f2 : ⟪(x : V), u'⟫_ℂ = 0 := by rw [← inner_conj_symm, e2, map_zero]
      refine (hmem _).2 ⟨?_, ?_⟩
      · rw [LinearMap.domRestrict_apply, hJ, h1, inner_neg_right, inner_smul_right, f2, mul_zero,
          neg_zero, neg_zero]
      · rw [LinearMap.domRestrict_apply, hJ, h2, inner_smul_right, f1, mul_zero, neg_zero]
    have hJ' : IsAntisymm ((J.domRestrict Kᗮ).codRestrict Kᗮ hJW) := fun x y => hJ x y
    obtain ⟨e, he, c, hc, hec⟩ := hJ'.exists_orthonormal n hW
    refine ⟨Matrix.vecCons u (Matrix.vecCons u' fun i => (e i : V)), ?_,
      fun k => Nat.casesOn k s c, fun k => ?_, fun i => ?_⟩
    · refine orthonormal_vecCons_iff.2 ⟨hu, fun i => ?_, orthonormal_vecCons_iff.2
        ⟨hu', fun i => ((hmem _).1 (e i).2).2, he.comp_linearIsometry Kᗮ.subtypeₗᵢ⟩⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact huu
      · exact ((hmem _).1 (e i).2).1
    · cases k with
      | zero => exact hs
      | succ k => exact hc k
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [h1, blocks]
      · simp [h2, blocks]
      · have h3 : J (e i : V) = ∑ j : Fin n, blocks c j i • (e j : V) := by
          simpa using congrArg Subtype.val (hec i)
        simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.val_succ, Fin.val_zero,
          zero_add, blocks_add_two, blocks_zero_add_two, blocks_one_add_two, zero_smul, h3]

open Matrix WithLp in
/-- **Normal form of a complex antisymmetric matrix.** For every antisymmetric matrix `A` there is a
unitary matrix `U` such that `A = U B Uᵀ`, where `B` has the blocks `(0, c k; -c k, 0)`, `c k ≥ 0`,
on the diagonal, and `0` everywhere else. -/
theorem exists_unitary_mul_blocks_mul_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᵀ = -A) : ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧
      A = U * (of fun i j : Fin n => blocks c i j) * Uᵀ := by
  let J : EuclideanSpace ℂ (Fin n) →ₛₗ[starRingEnd ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun v => toLp 2 (A *ᵥ star (ofLp v))
      map_add' := fun u v => by simp [mulVec_add]
      map_smul' := fun a v => by simp [mulVec_smul] }
  have hJ0 : ∀ v, J v = toLp 2 (A *ᵥ star (ofLp v)) := fun _ => rfl
  have hJ : IsAntisymm J := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hJ0, hJ0,
      dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct]
  obtain ⟨e, he, c, hc, hec⟩ := hJ.exists_orthonormal n (by simp)
  let U : Matrix (Fin n) (Fin n) ℂ := of fun i j => e j i
  have hU : Uᴴ * U = 1 := by
    ext i j
    have h := orthonormal_iff_ite.1 he i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa [U, Matrix.mul_apply, dotProduct, Matrix.one_apply] using h
  have hU' : Uᴴᵀ * Uᵀ = 1 := by
    rw [← transpose_mul, mul_eq_one_comm.1 hU, transpose_one]
  refine ⟨U, mem_unitaryGroup_iff'.2 hU, c, hc, ?_⟩
  have h : A * Uᴴᵀ = U * of fun i j : Fin n => blocks c i j := by
    ext i j
    have h1 := congrFun (congrArg ofLp (hec j)) i
    simp only [hJ0, ofLp_sum, ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simpa [U, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using h1
  rw [← h, Matrix.mul_assoc, hU', Matrix.mul_one]

/-- The matrix of the blocks is antisymmetric. -/
theorem blocks_swap (c : ℕ → ℝ) (i j : ℕ) : blocks c j i = -blocks c i j := by
  simp only [blocks]
  split_ifs with h1 h2 h3 <;> first | omega | simp

/-- The hypothesis of `exists_unitary_mul_blocks_mul_transpose` holds for the block `(0, 1; -1, 0)`,
which is its own normal form. -/
example : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).transpose = -!![0, 1; -1, 0] ∧
    (Matrix.of fun i j : Fin 2 => blocks 1 i j) = !![0, 1; -1, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [blocks]

/-- The matrix of the blocks for `n = 5`. -/
theorem blocks_five (c : ℕ → ℝ) : (Matrix.of fun i j : Fin 5 => blocks c i j) =
    !![0, (c 0 : ℂ), 0, 0, 0; -(c 0 : ℂ), 0, 0, 0, 0; 0, 0, 0, (c 1 : ℂ), 0;
      0, 0, -(c 1 : ℂ), 0, 0; 0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blocks]

end AntisymmetricNormalForm
