/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Geomlib.Lie.IrreducibleCasimir
import Geomlib.Lie.NormalCoset

/-!
# The Berger space as a normal homogeneous space

The Berger space `SO(5) / SO(3)` has the data of `IsNormalCoset`: the Lie algebra `so(5)` is the
orthogonal sum of a space `𝔪` of dimension `7` and of the irreducible `so(3)`, for the inner product
of the Frobenius norm. We compute the Casimir operators with respect to orthonormal bases: `3` for
`so(5)` on itself, `6/5` for `so(3)` on `𝔪`, and `1/5` for `so(3)` on itself.

## Main statements

* `Matrix.symSq_mul_symSqDeriv_mul`: the derivative of the representation of `SO(3)` is equivariant.
* `Matrix.IsBergerSpace.exists_isNormalCoset`: the data.
* `Matrix.exists_orthonormalBasis_skewUnit`: the matrices `(E_ij - E_ji) / √2` are an orthonormal
  basis of `so(5)`.
* `Matrix.sum_norm_br_sq`, `Matrix.sum_norm_br_inr_inl`, `Matrix.sum_norm_br_inr_inr`: the Casimir
  operators.
-/

open Set Module NormedSpace
open scoped NNReal Matrix.Norms.Frobenius

noncomputable section

namespace Matrix

/-- A symmetric double sum with zeros on the diagonal is twice the sum over the pairs `i < j`. -/
theorem sum_sum_eq_two_nsmul {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → Fin n → M)
    (hs : ∀ i j, f i j = f j i) (h0 : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 • ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 := by
  have h1 : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
      fun p => f p.1 p.2).symm
  have h2 : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have h3 : ∀ i j, f i j = (if i < j then f i j else 0) + if j < i then f i j else 0 :=
    fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.not_gt]
      · simp [h0]
      · simp [h, h.not_gt]
  calc ∑ i, ∑ j, f i j = (∑ i, ∑ j, if i < j then f i j else 0) +
        ∑ i, ∑ j, if j < i then f i j else 0 := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h3 i j
    _ = _ := by rw [← h2, h1, two_nsmul]

/-! ### The adjoint representation -/

section deriv

-- the topology of the matrices is here that of the Frobenius norm
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- **The derivative of the representation of `SO(3)` is equivariant**:
`ρ(Q) dρ(X) ρ(Q)⁻¹ = dρ(Q X Q⁻¹)`. -/
theorem symSq_mul_symSqDeriv_mul {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : Xᵀ = -X) :
    symSq Q * symSqDeriv X * (symSq Q)ᵀ = symSqDeriv (Q * X * Qᵀ) := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  have hinv : Q⁻¹ = Qᵀ := inv_eq_left_inv hQ
  have hu : IsUnit Q := IsUnit.of_mul_eq_one _ hQ'
  have h1 := ((hasDerivAt_symSq_exp X).const_mul (symSq Q)).mul_const (symSq Q)ᵀ
  refine h1.unique ((hasDerivAt_symSq_exp (Q * X * Qᵀ)).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  have hs : (t • X)ᵀ = -(t • X) := by rw [transpose_smul, hX, smul_neg]
  have h2 : (exp (t • (Q * X * Qᵀ)) : Matrix (Fin 3) (Fin 3) ℝ) = Q * (exp (t • X) * Qᵀ) := by
    rw [← hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_assoc]
    exact Matrix.exp_conj Q (t • X) hu
  have h3 := (mem_specialOrthogonalGroup_iff_transpose.1 (exp_mem_specialOrthogonalGroup hs)).1
  change symSq Q * symSq (exp (t • X)) * (symSq Q)ᵀ = symSq (exp (t • (Q * X * Qᵀ)))
  rw [h2, symSq_mul Q (by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Qᵀ]
    refine (congrArg (fun M => Q * (M * Qᵀ)) h3).trans ?_
    rw [Matrix.one_mul, hQ']), symSq_mul _ (by rw [transpose_transpose, hQ']), symSq_transpose,
    Matrix.mul_assoc]

end deriv

/-- The image of `SO(3)` normalizes its Lie algebra. -/
theorem exists_symSq_mul_symSqChart {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ y', symSq Q * symSqChart y * (symSq Q)ᵀ = symSqChart y' := by
  obtain ⟨y', hy'⟩ := exists_skewThree_eq (W := Q * skewThree ((√5)⁻¹ • y) * Qᵀ) (by
    rw [transpose_mul, transpose_mul, transpose_transpose, skewThree_transpose,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
  refine ⟨√5 • y', ?_⟩
  rw [symSqChart_apply, symSqChart_apply, inv_smul_smul₀ (by positivity), hy']
  exact symSq_mul_symSqDeriv_mul (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1
    (skewThree_transpose _)

/-- **The adjoint representation of `SO(n)`** in the coordinates of a linear isometry from a
Euclidean space onto the skew matrices. -/
theorem exists_isAdjoint_fixing {n E : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : E →ₗᵢ[ℝ] Matrix n n ℝ}
    (hι : ∀ X : Matrix n n ℝ, Xᵀ = -X ↔ X ∈ range ι) :
    ∃ (Ad : fixing (∅ : Set n) → E →ₗᵢ[ℝ] E) (br : E →ₗ[ℝ] E →ₗ[ℝ] E),
      IsAdjoint (fixing (∅ : Set n)) ι Ad br := by
  have ht : ∀ z, (ι z)ᵀ = -ι z := fun z => (hι _).2 ⟨z, rfl⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ι.toLinearMap
    (LinearMap.ker_eq_bot.2 ι.injective)
  have hg' : ∀ z, g (ι z) = z := fun z => LinearMap.congr_fun hg z
  have hsk : ∀ X : Matrix n n ℝ, Xᵀ = -X → ι (g X) = X := fun X hX => by
    obtain ⟨z, rfl⟩ := (hι X).1 hX
    rw [hg']
  have hGi := isIsometricGroup_fixing (∅ : Set n)
  let Φ (a : fixing (∅ : Set n)) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    LinearMap.mulRight ℝ (a : Matrix n n ℝ)ᵀ ∘ₗ LinearMap.mulLeft ℝ (a : Matrix n n ℝ)
  have hΦ : ∀ a z, ι (g (Φ a (ι z))) = a * ι z * (a : Matrix n n ℝ)ᵀ := fun a z => by
    refine hsk _ ?_
    change ((a : Matrix n n ℝ) * ι z * (a : Matrix n n ℝ)ᵀ)ᵀ =
      -((a : Matrix n n ℝ) * ι z * (a : Matrix n n ℝ)ᵀ)
    rw [transpose_mul, transpose_mul, transpose_transpose, ht, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  let Ad (a : fixing (∅ : Set n)) : E →ₗᵢ[ℝ] E :=
    { toLinearMap := g ∘ₗ Φ a ∘ₗ ι.toLinearMap
      norm_map' := fun z => by
        change ‖g (Φ a (ι z))‖ = ‖z‖
        rw [← ι.norm_map, hΦ, hGi.norm_mul_right _ (transpose_mem_fixing a.2),
          hGi.norm_mul_left _ a.2, ι.norm_map] }
  let br : E →ₗ[ℝ] E →ₗ[ℝ] E :=
    LinearMap.mk₂ ℝ (fun x y => g (ι x * ι y - ι y * ι x))
      (fun x x' y => by
        rw [← map_add, map_add ι]
        congr 1
        noncomm_ring)
      (fun r x y => by
        rw [← map_smul, map_smul ι, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
      (fun x y y' => by
        rw [← map_add, map_add ι]
        congr 1
        noncomm_ring)
      (fun r x y => by
        rw [← map_smul, map_smul ι, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  refine ⟨Ad, br, fun a z => ?_, fun x y => ?_⟩
  · change ι (g (Φ a (ι z))) * a = a * ι z
    rw [hΦ, Matrix.mul_assoc, (mem_specialOrthogonalGroup_iff_transpose.1 a.2.1).1, Matrix.mul_one]
  · refine hsk _ ?_
    rw [transpose_sub, transpose_mul, transpose_mul, ht, ht]
    noncomm_ring

/-- **The data of the Berger space.** `ι` is an isometry of `𝔪 × ℝ³` with the skew `5 × 5` matrices,
and `ℝ³` is the irreducible `so(3)`. -/
theorem IsBergerSpace.exists_isNormalCoset {c : ℝ≥0} (hc : 0 < c) {P : Type*} [MetricSpace P]
    (hP : IsBergerSpace c P) :
    ∃ (𝔪 : Submodule ℝ SkewCoord)
      (ι : WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗᵢ[ℝ] Matrix (Fin 5) (Fin 5) ℝ)
      (hG : IsExpChart (fixing (∅ : Set (Fin 5))) ι) (q : fixing (∅ : Set (Fin 5)) → P)
      (Ad : fixing (∅ : Set (Fin 5)) → WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗᵢ[ℝ]
        WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)))
      (br : WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
        WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3))),
      finrank ℝ 𝔪 = 7 ∧ IsNormalCoset hG irreducibleSO3_le c q Ad br ∧
      (∀ X : Matrix (Fin 5) (Fin 5) ℝ, Xᵀ = -X ↔ X ∈ range ι) ∧
      ∀ y, ι (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) y) = symSqChart y := by
  obtain ⟨q, hs, hq⟩ := isBergerSpace_iff.1 hP
  obtain ⟨𝔪, ι, hG, hH, hd, -, hr, hy⟩ := exists_isCosetMap_irreducibleSO3 hc hs hq
  have hι : ∀ X : Matrix (Fin 5) (Fin 5) ℝ, Xᵀ = -X ↔ X ∈ range ι := fun X => by
    rw [hr]
    refine ⟨fun h => ⟨_, skewFive_skewCoord h⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact skewFive_transpose z
  obtain ⟨Ad, br, hA⟩ := exists_isAdjoint_fixing hι
  refine ⟨𝔪, ι, hG, q, Ad, br, hd, ⟨isIsometricGroup_fixing _, isIsometricGroup_irreducibleSO3, hH,
    hc, hs, innerEDist_fixing_ne_top, hq, hA, ?_⟩, hι, hy⟩
  rintro ⟨_, Q, hQ, rfl⟩ y
  obtain ⟨y', h⟩ := exists_symSq_mul_symSqChart hQ y
  have h0 : (⟨symSq Q, irreducibleSO3_le ⟨Q, hQ, rfl⟩⟩ : fixing (∅ : Set (Fin 5))) *
      ⟨(symSq Q)ᵀ, transpose_mem_fixing (irreducibleSO3_le ⟨Q, hQ, rfl⟩)⟩ = 1 :=
    Subtype.ext (show symSq Q * (symSq Q)ᵀ = 1 from mul_eq_one_comm.1
      (symSq_orthogonal (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1))
  have h1 := hA.apply_ad h0 (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) y)
  rw [hy] at h1
  have h2 := ι.injective (h1.trans (h.trans (hy y').symm))
  rw [h2, l2Inr_fst]

/-! ### The Casimir operators -/

/-- The sum of the products of the entries with those of `E_ij - E_ji`. -/
theorem sum_mul_skewUnit (X : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    ∑ a, ∑ b, X a b * skewUnit i j a b = X i j - X j i := by
  simp only [skewUnit, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp [single_apply, ite_and]

/-- A skew matrix is a combination of the matrices `E_ij - E_ji`, `i < j`. -/
theorem sum_smul_skewUnit {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : Xᵀ = -X) :
    ∑ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, X p.1.1 p.1.2 • skewUnit p.1.1 p.1.2 = X := by
  have h1 : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hX i) j
  have h2 := sum_sum_eq_two_nsmul (fun i j => X i j • skewUnit i j)
    (fun i j => by rw [h1 i j, skewUnit, skewUnit, neg_smul, ← smul_neg, neg_sub])
    (fun i => by rw [skewUnit, sub_self, smul_zero])
  have h3 : ∑ i, ∑ j, X i j • skewUnit i j = 2 • X := by
    have h4 : ∑ i, ∑ j, X i j • single i j (1 : ℝ) = X := by
      conv_rhs => rw [matrix_eq_sum_single X]
      simp
    have h5 : ∑ i, ∑ j, X i j • single j i (1 : ℝ) = Xᵀ := by
      conv_rhs => rw [matrix_eq_sum_single Xᵀ, Finset.sum_comm]
      simp
    simp only [skewUnit, smul_sub, Finset.sum_sub_distrib]
    rw [h4, h5, hX, sub_neg_eq_add, two_nsmul]
  rw [h3] at h2
  ext i j
  have h6 := congrFun (congrFun h2 i) j
  simp only [two_nsmul, Matrix.add_apply] at h6
  linarith

section casimir

/-- The inner product in the coordinates of a linear isometry to the matrices. -/
theorem inner_eq_sum_mul {n E : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ι : E →ₗᵢ[ℝ] Matrix n n ℝ) (x y : E) :
    (inner ℝ x y : ℝ) = ∑ a, ∑ b, ι x a b * ι y a b := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← ι.norm_map,
    ← ι.norm_map x, ← ι.norm_map y, ← sq, ← sq, ← sq, norm_sq_eq_sum, norm_sq_eq_sum,
    norm_sq_eq_sum, map_add, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.add_apply]
  ring

variable {𝔪 : Submodule ℝ SkewCoord}
  {ι : WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗᵢ[ℝ] Matrix (Fin 5) (Fin 5) ℝ}
  {br : WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
    WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3))}
  (hbr : ∀ x y, ι (br x y) = ι x * ι y - ι y * ι x)
  (hι : ∀ X : Matrix (Fin 5) (Fin 5) ℝ, Xᵀ = -X ↔ X ∈ range ι)
  (hy : ∀ y, ι (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) y) = symSqChart y)

/-- The Casimir operator does not depend on the orthonormal basis. -/
theorem sum_norm_br_eq {E E' κ κ' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [Fintype κ] [Fintype κ']
    (br : E' →ₗ[ℝ] E →ₗ[ℝ] E) (b : OrthonormalBasis κ ℝ E') (b' : OrthonormalBasis κ' ℝ E')
    (z : E) : ∑ i, ‖br (b i) z‖ ^ 2 = ∑ i, ‖br (b' i) z‖ ^ 2 := by
  let D : E' →ₗ[ℝ] E' →ₗ[ℝ] ℝ := (innerₗ E).compl₁₂ (br.flip z) (br.flip z)
  have h := b.sum_apply_apply_eq b' D
  simpa only [D, LinearMap.compl₁₂_apply, LinearMap.flip_apply, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq] using h

include hι

/-- An orthonormal basis of the Lie algebra: the matrices `(E_ij - E_ji) / √2`, `i < j`. -/
theorem exists_orthonormalBasis_skewUnit :
    ∃ b : OrthonormalBasis {p : Fin 5 × Fin 5 // p.1 < p.2} ℝ
        (WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3))),
      ∀ p, ι (b p) = (√2)⁻¹ • skewUnit p.1.1 p.1.2 := by
  have h1 : ∀ i j, ∃ z, ι z = (√2)⁻¹ • skewUnit i j := fun i j => (hι _).1 (by
    rw [transpose_smul, skewUnit, transpose_sub, transpose_single, transpose_single, ← smul_neg,
      neg_sub])
  choose f hf using h1
  have t : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h2 : Orthonormal ℝ fun p : {p : Fin 5 × Fin 5 // p.1 < p.2} => f p.1.1 p.1.2 := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨i', j'⟩, hp'⟩
    change i < j at hp
    change i' < j' at hp'
    rw [inner_eq_sum_mul ι, hf, hf]
    have h3 : ∑ a, ∑ b, ((√2)⁻¹ • skewUnit i j) a b * ((√2)⁻¹ • skewUnit i' j') a b =
        2⁻¹ * ∑ a, ∑ b, skewUnit i j a b * skewUnit i' j' a b := by
      simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, ← t]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h3, sum_mul_skewUnit]
    simp only [skewUnit, Matrix.sub_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq]
    by_cases h4 : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h4
      simp [hp.ne', hp.ne]
      norm_num
    · have h5 : ¬(i = j' ∧ j = i') := by
        rintro ⟨rfl, rfl⟩
        exact absurd hp hp'.not_gt
      have h6 : ¬(j = i' ∧ i = j') := fun h => h5 h.symm
      have h7 : ¬(j = j' ∧ i = i') := fun h => h4 h.symm
      simp [h4, h5, h6, h7]
  refine ⟨OrthonormalBasis.mk h2 fun z _ => ?_, fun p => ?_⟩
  · have h3 : z = ∑ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
        (√2 * ι z p.1.1 p.1.2) • f p.1.1 p.1.2 := by
      refine ι.injective ?_
      simp only [map_sum, map_smul, hf, smul_smul]
      conv_lhs => rw [← sum_smul_skewUnit ((hι (ι z)).2 ⟨z, rfl⟩)]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      field_simp
    rw [h3]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [OrthonormalBasis.coe_mk, hf]

include hbr

/-- The Casimir operator of `so(5)` on `so(5)` is `3`. -/
theorem sum_norm_br_sq (z : WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3))) :
    ∑ i, ‖br (stdOrthonormalBasis ℝ (WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3))) i) z‖ ^ 2 =
      3 * ‖z‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_skewUnit hι
  have t : ‖(√2)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  have h1 : ∀ p, ‖br (b p) z‖ ^ 2 =
      2⁻¹ * ‖skewUnit p.1.1 p.1.2 * ι z - ι z * skewUnit p.1.1 p.1.2‖ ^ 2 := fun p => by
    rw [← ι.norm_map, hbr, hb, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul, mul_pow, t]
  rw [sum_norm_br_eq br _ b, Finset.sum_congr rfl fun p _ => h1 p, ← Finset.mul_sum]
  have h2 := sum_sum_eq_two_nsmul (fun i j => ‖skewUnit i j * ι z - ι z * skewUnit i j‖ ^ 2)
    (fun i j => by
      have : skewUnit i j = -skewUnit j i := by rw [skewUnit, skewUnit, neg_sub]
      rw [this, Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg, norm_sub_rev])
    (fun i => by simp [skewUnit])
  rw [sum_norm_commutator_skewUnit ((hι (ι z)).2 ⟨z, rfl⟩), ι.norm_map, two_nsmul] at h2
  linarith

include hy

/-- The Casimir operator of the irreducible `so(3)` on `so(5)`, with the two components. -/
theorem sum_norm_br_inr (z : WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3))) :
    ∑ a, ‖br (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3))
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3)) a)) z‖ ^ 2 =
      6 / 5 * ‖z‖ ^ 2 - ‖z.snd‖ ^ 2 := by
  let L : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ := ![symSqDeriv !![0, 0, 0; 0, 0, -1; 0, 1, 0],
    symSqDeriv !![0, 0, 1; 0, 0, 0; -1, 0, 0], symSqDeriv !![0, -1, 0; 1, 0, 0; 0, 0, 0]]
  have e : ∀ a, ι (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single a 1)) =
      ((√5)⁻¹ * (√2)⁻¹) • L a := fun a => by
    rw [hy, symSqChart_apply, map_smul, symSqDeriv_smul, skewThree_apply, symSqDeriv_smul,
      smul_smul]
    congr 1
    fin_cases a <;> simp [L]
  have t : ((√5)⁻¹ * (√2)⁻¹) ^ 2 = (10 : ℝ)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : ∀ a, ‖br (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single a 1)) z‖ ^ 2 =
      10⁻¹ * ‖L a * ι z - ι z * L a‖ ^ 2 := fun a => by
    rw [← ι.norm_map, hbr, e, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, t]
  have h2 : ∀ a, 10⁻¹ * ((L a)ᵀ * ι z).trace ^ 2 = z.snd a ^ 2 := fun a => by
    have h3 : z.snd a = (√5)⁻¹ * (√2)⁻¹ * ((L a)ᵀ * ι z).trace := by
      have h4 := inner_l2Inr_left (F₁ := 𝔪) (EuclideanSpace.single a (1 : ℝ)) z
      rw [EuclideanSpace.inner_single_left, inner_eq_sum_mul ι, e] at h4
      simp only [map_one, one_mul] at h4
      rw [← h4, trace, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, transpose_apply, mul_assoc]
    rw [h3, mul_pow, t]
  have h3 := sum_norm_commutator_symSqDeriv ((hι (ι z)).2 ⟨z, rfl⟩)
  change ∑ a, ‖L a * ι z - ι z * L a‖ ^ 2 = 12 * ‖ι z‖ ^ 2 - ∑ a, ((L a)ᵀ * ι z).trace ^ 2 at h3
  have h4 := sum_norm_br_eq (br ∘ₗ (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3))).toLinearMap)
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.basisFun (Fin 3) ℝ) z
  refine h4.trans ?_
  have h5 : ∀ a, ‖(br ∘ₗ (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3))).toLinearMap)
      (EuclideanSpace.basisFun (Fin 3) ℝ a) z‖ ^ 2 = 10⁻¹ * ‖L a * ι z - ι z * L a‖ ^ 2 :=
    fun a => by
      rw [EuclideanSpace.basisFun_apply]
      exact h1 a
  rw [Finset.sum_congr rfl fun a _ => h5 a, ← Finset.mul_sum, h3, mul_sub, Finset.mul_sum,
    Finset.sum_congr rfl fun a _ => h2 a, ι.norm_map, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The Casimir operator of the irreducible `so(3)` on its complement `𝔪` is `6/5`. -/
theorem sum_norm_br_inr_inl (x : 𝔪) :
    ∑ a, ‖br (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3))
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3)) a))
      (l2Inl 𝔪 (EuclideanSpace ℝ (Fin 3)) x)‖ ^ 2 = 6 / 5 * ‖x‖ ^ 2 := by
  rw [sum_norm_br_inr hbr hι hy, l2Inl_snd, LinearIsometry.norm_map, norm_zero]
  ring

/-- The Casimir operator of the irreducible `so(3)` on itself is `1/5`. -/
theorem sum_norm_br_inr_inr (y : EuclideanSpace ℝ (Fin 3)) :
    ∑ a, ‖br (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3))
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3)) a))
      (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) y)‖ ^ 2 = 1 / 5 * ‖y‖ ^ 2 := by
  rw [sum_norm_br_inr hbr hι hy, l2Inr_snd, LinearIsometry.norm_map]
  ring

end casimir

end Matrix
