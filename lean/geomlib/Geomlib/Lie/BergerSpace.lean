/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.IrreducibleSO3
import Geomlib.Lie.SubgroupChart

/-!
# The Berger space `SO(5) / SO(3)`

`SO(3)` is embedded in `SO(5)` by its irreducible representation of dimension `5`, the action on the
trace-free symmetric `3 × 3` matrices. The quotient has dimension `7`. We compute its volume for the
normal homogeneous metrics, by `vol(G) = vol(G/H) vol(H)` for `G = SO(5)` and the following two
subgroups `SO(3)`: the matrices that fix two basis vectors, with a tower of spheres as quotient, and
the irreducible one, whose volume is `5^{3/2}` times that of the first.

## Main definition

* `Matrix.IsBergerSpace c P`: `P` is the quotient, with `c` times the distance between the cosets in
  `SO(5)` for the Frobenius norm. The metric of minus the Killing form is the case `c = √3`.

## Main statements

* `Matrix.vol_fixing_empty`: `vol(SO(5)) = vol(S⁴) vol(S³) 2^{7/2} vol(SO(3))`.
* `Matrix.vol_irreducibleSO3`: `vol(ρ(SO(3))) = 5^{3/2} vol(SO(3))`.
* `Matrix.exists_isBergerSpace`, `Matrix.IsBergerSpace.compactSpace`.
* `Matrix.IsBergerSpace.vol_real_univ`: **`vol = c⁷ 2^{7/2} 16 π⁴ / (3 · 5^{3/2})`**.
-/

open Set Filter Metric NormedSpace Module MeasureTheory MetricMeasure
open scoped Topology Matrix.Norms.Frobenius NNReal ENNReal

noncomputable section

namespace Matrix

/-! ### Coordinates for the Lie algebra of `SO(5)` -/

/-- The coordinates `ℝ⁴ × (ℝ³ × ℝ³)` of the skew `5 × 5` matrices: the last column, the fourth
column, and the skew `3 × 3` block. -/
abbrev SkewCoord : Type := WithLp 2 (EuclideanSpace ℝ (Fin 4) ×
  WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))

/-- The skew `5 × 5` matrix with the coordinates `z`. -/
def skewMat (z : SkewCoord) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, -z.snd.snd 2, z.snd.snd 1, z.snd.fst 0, z.fst 0;
    z.snd.snd 2, 0, -z.snd.snd 0, z.snd.fst 1, z.fst 1;
    -z.snd.snd 1, z.snd.snd 0, 0, z.snd.fst 2, z.fst 2;
    -z.snd.fst 0, -z.snd.fst 1, -z.snd.fst 2, 0, z.fst 3;
    -z.fst 0, -z.fst 1, -z.fst 2, -z.fst 3, 0]

/-- The matrices `skewMat z` are skew. -/
theorem skewMat_transpose (z : SkewCoord) : (skewMat z)ᵀ = -skewMat z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMat]

/-- The skew `5 × 5` matrices. The factor `1 / √2` makes the map an isometry for the Frobenius
norm. -/
def skewFive : SkewCoord →ₗᵢ[ℝ] Matrix (Fin 5) (Fin 5) ℝ where
  toFun z := (√2)⁻¹ • skewMat z
  map_add' z w := by
    rw [← smul_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewMat] <;> ring
  map_smul' c z := by
    rw [RingHom.id_apply, smul_comm]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewMat]
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(√2)⁻¹ • skewMat z‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_sq_eq_sum]
    have h : ‖(√2)⁻¹‖ ^ 2 = 1 / 2 := by
      rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two, one_div]
    rw [h]
    simp [skewMat, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
    ring

/-- The coordinates of a skew matrix. -/
def skewCoord (W : Matrix (Fin 5) (Fin 5) ℝ) : SkewCoord :=
  WithLp.toLp 2 (WithLp.toLp 2 ![√2 * W 0 4, √2 * W 1 4, √2 * W 2 4, √2 * W 3 4],
    WithLp.toLp 2 (WithLp.toLp 2 ![√2 * W 0 3, √2 * W 1 3, √2 * W 2 3],
      WithLp.toLp 2 ![√2 * W 2 1, √2 * W 0 2, √2 * W 1 0]))

/-- Every skew `5 × 5` matrix is a `skewFive z`. -/
theorem skewFive_skewCoord {W : Matrix (Fin 5) (Fin 5) ℝ} (hW : Wᵀ = -W) :
    skewFive (skewCoord W) = W := by
  have h1 : ∀ i j, W i j = -W j i := fun i j => congrFun (congrFun hW j) i
  have h2 : ∀ i, W i i = 0 := fun i => by linarith [h1 i i]
  ext i j
  change (√2)⁻¹ * skewMat (skewCoord W) i j = W i j
  fin_cases i <;> fin_cases j <;> simp [skewCoord, skewMat, h2]
  · exact (h1 0 1).symm
  · exact (h1 1 2).symm
  · exact (h1 2 0).symm
  · exact (h1 3 0).symm
  · exact (h1 3 1).symm
  · exact (h1 3 2).symm
  · exact (h1 4 0).symm
  · exact (h1 4 1).symm
  · exact (h1 4 2).symm
  · exact (h1 4 3).symm

/-- The value of `skewFive`. -/
theorem skewFive_apply (z : SkewCoord) : skewFive z = (√2)⁻¹ • skewMat z := rfl

/-- The matrices `skewFive z` are skew. -/
theorem skewFive_transpose (z : SkewCoord) : (skewFive z)ᵀ = -skewFive z := by
  rw [skewFive_apply, transpose_smul, skewMat_transpose, smul_neg]

/-- The exponential chart of `SO(5)`. -/
theorem isExpChart_skewFive : IsExpChart (fixing (∅ : Set (Fin 5))) skewFive :=
  isExpChart_fixing fun W => ⟨by
    rintro ⟨z, rfl⟩
    exact ⟨skewFive_transpose z, fun i hi => hi.elim⟩, fun h => ⟨_, skewFive_skewCoord h.1⟩⟩

/-- The exponential chart of the stabilizer of the last basis vector. -/
theorem isExpChart_skewFour :
    IsExpChart (fixing (insert 4 (∅ : Set (Fin 5)))) (skewFive.comp (l2Inr _ _)) :=
  isExpChart_fixing fun W => ⟨by
    rintro ⟨z, rfl⟩
    refine ⟨skewFive_transpose _, ?_⟩
    rintro i (rfl | hi)
    · rw [mulVec_single_one]
      funext a
      change (√2)⁻¹ * skewMat _ a _ = 0
      fin_cases a <;> simp [l2Inr_apply, skewMat]
    · exact hi.elim, fun h => ⟨(skewCoord W).snd, by
    have h1 : ∀ a, W a 4 = 0 := fun a => by
      have h2 := congrFun (h.2 4 (mem_insert _ _)) a
      rwa [mulVec_single_one] at h2
    have h2 : l2Inr _ _ (skewCoord W).snd = skewCoord W := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
      change 0 = WithLp.toLp 2 ![√2 * W 0 4, √2 * W 1 4, √2 * W 2 4, √2 * W 3 4]
      ext a
      fin_cases a <;> simp [h1]
    change skewFive (l2Inr _ _ (skewCoord W).snd) = W
    rw [h2, skewFive_skewCoord h.1]⟩⟩

/-- The exponential chart of the stabilizer of the last two basis vectors. -/
theorem isExpChart_skewThree : IsExpChart (fixing (insert 3 (insert 4 (∅ : Set (Fin 5)))))
    ((skewFive.comp (l2Inr _ _)).comp (l2Inr _ _)) :=
  isExpChart_fixing fun W => ⟨by
    rintro ⟨z, rfl⟩
    refine ⟨skewFive_transpose _, ?_⟩
    rintro i (rfl | rfl | hi)
    · rw [mulVec_single_one]
      funext a
      change (√2)⁻¹ * skewMat _ a _ = 0
      fin_cases a <;> simp [l2Inr_apply, skewMat]
    · rw [mulVec_single_one]
      funext a
      change (√2)⁻¹ * skewMat _ a _ = 0
      fin_cases a <;> simp [l2Inr_apply, skewMat]
    · exact hi.elim, fun h => ⟨(skewCoord W).snd.snd, by
    have h1 : ∀ a, W a 4 = 0 := fun a => by
      have h2 := congrFun (h.2 4 (mem_insert_of_mem _ (mem_insert _ _))) a
      rwa [mulVec_single_one] at h2
    have h3 : ∀ a, W a 3 = 0 := fun a => by
      have h2 := congrFun (h.2 3 (mem_insert _ _)) a
      rwa [mulVec_single_one] at h2
    have h2 : l2Inr _ _ (l2Inr _ _ (skewCoord W).snd.snd) = skewCoord W := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)))
      · change 0 = WithLp.toLp 2 ![√2 * W 0 4, √2 * W 1 4, √2 * W 2 4, √2 * W 3 4]
        ext a
        fin_cases a <;> simp [h1]
      · change 0 = WithLp.toLp 2 ![√2 * W 0 3, √2 * W 1 3, √2 * W 2 3]
        ext a
        fin_cases a <;> simp [h3]
    change skewFive (l2Inr _ _ (l2Inr _ _ (skewCoord W).snd.snd)) = W
    rw [h2, skewFive_skewCoord h.1]⟩⟩

/-! ### The volume of `SO(5)` -/

-- the topology of the matrices is here that of the Frobenius norm
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- The Borel sets of a group of matrices, for the topology of the Frobenius norm. -/
abbrev borelSubmonoid {n : Type*} [Fintype n] [DecidableEq n] (G : Submonoid (Matrix n n ℝ)) :
    MeasurableSpace G := borel G

/-- `borelSubmonoid G` consists of the Borel sets. -/
theorem borelSpace_submonoid {n : Type*} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℝ)) : @BorelSpace G _ (borelSubmonoid G) :=
  @BorelSpace.mk _ _ (borelSubmonoid G) rfl

attribute [local instance] borelSubmonoid borelSpace_submonoid

/-- `ω₅ = 8π² / 15`. -/
theorem omega_five : omega 5 = 8 * Real.pi ^ 2 / 15 := by
  have h1 : Real.Gamma (((5 : ℕ) : ℝ) / 2 + 1) = 15 / 8 * √Real.pi := by
    rw [show (((5 : ℕ) : ℝ) / 2 + 1) = 1 / 2 + 1 + 1 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h2 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h3 : Real.pi ^ (((5 : ℕ) : ℝ) / 2) = Real.pi ^ 2 * √Real.pi := by
    rw [show (((5 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [omega_eq, h1, h3]
  field_simp

/-- The volume of `SO(5)` and that of its subgroup `SO(3)`, for the Frobenius norm:
`vol(SO(5)) = 2^{7/2} vol(S⁴) vol(S³) vol(SO(3))`. -/
theorem vol_fixing_empty : (vol 10 (fixing (∅ : Set (Fin 5)))).real univ =
    √2 ^ 7 * (16 * Real.pi ^ 4 / 3) *
      (vol 3 (fixing (insert 3 (insert 4 (∅ : Set (Fin 5)))))).real univ := by
  have h1 := vol_fixing (i := (4 : Fin 5)) (S := ∅) (k := 4) (l := 6) (by simp)
    ⟨0, by simp, by simp⟩ isExpChart_skewFive isExpChart_skewFour (fun x a b ha hb => by
      change (√2)⁻¹ * skewMat _ a b = 0
      revert ha hb
      fin_cases a <;> fin_cases b <;> simp [l2Inl_apply, skewMat]) (fun x => skewFive_transpose _)
    (by simp)
    (by rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin])
    (by norm_num) (by simp)
  have h2 := vol_fixing (i := (3 : Fin 5)) (S := insert 4 ∅) (k := 3) (l := 3) (by simp)
    ⟨0, by simp, by simp⟩ isExpChart_skewFour isExpChart_skewThree (fun x a b ha hb => by
      change (√2)⁻¹ * skewMat _ a b = 0
      revert ha hb
      fin_cases a <;> fin_cases b <;> simp [l2Inl_apply, l2Inr_apply, skewMat])
    (fun x => skewFive_transpose _) (by simp) (by simp) (by norm_num) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]
      simp)
  have h3 : omega 4 = Real.pi ^ 2 / 2 := by
    rw [show 4 = 2 * 2 from rfl, omega_two_mul]
    norm_num [Nat.factorial]
  norm_num at h1 h2
  rw [h1, h2, omega_five, h3]
  ring

/-! ### The block subgroup `SO(3)` -/

/-- The matrix with the blocks `Q` and `1`. -/
def blockThree (Q : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![Q 0 0, Q 0 1, Q 0 2, 0, 0; Q 1 0, Q 1 1, Q 1 2, 0, 0; Q 2 0, Q 2 1, Q 2 2, 0, 0;
    0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- `blockThree Q` as a block matrix. -/
theorem blockThree_eq (Q : Matrix (Fin 3) (Fin 3) ℝ) : blockThree Q =
    (fromBlocks Q 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).submatrix (finSumFinEquiv (m := 3)).symm
      (finSumFinEquiv (n := 2)).symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `blockThree Q`. -/
theorem det_blockThree (Q : Matrix (Fin 3) (Fin 3) ℝ) : (blockThree Q).det = Q.det := by
  rw [blockThree_eq]
  refine (det_submatrix_equiv_self _ _).trans ?_
  rw [det_fromBlocks_zero₂₁, det_one, mul_one]

/-- `blockThree` respects the products `Qᵀ Q`. -/
theorem blockThree_transpose_mul (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockThree Q)ᵀ * blockThree Q = blockThree (Qᵀ * Q) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [blockThree, Matrix.mul_apply, Fin.sum_univ_three]

/-- `blockThree 1 = 1`. -/
theorem blockThree_one : blockThree 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockThree]

/-- `blockThree` preserves the distances. -/
theorem norm_blockThree_sub (P Q : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖blockThree P - blockThree Q‖ = ‖P - Q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  simp [Fin.sum_univ_five, Fin.sum_univ_three, blockThree]

/-- `blockThree` maps `SO(3)` to the matrices of `SO(5)` that fix the last two basis vectors. -/
theorem blockThree_mem {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ fixing (∅ : Set (Fin 3))) :
    blockThree Q ∈ fixing (insert 3 (insert 4 (∅ : Set (Fin 5)))) := by
  rw [fixing_empty, mem_specialOrthogonalGroup_iff_transpose] at hQ
  refine ⟨mem_specialOrthogonalGroup_iff_transpose.2 ⟨?_, ?_⟩, ?_⟩
  · rw [blockThree_transpose_mul, hQ.1, blockThree_one]
  · rw [det_blockThree, hQ.2]
  · rintro i (rfl | rfl | hi)
    · rw [mulVec_single_one]
      ext a
      fin_cases a <;> simp [blockThree]
    · rw [mulVec_single_one]
      ext a
      fin_cases a <;> simp [blockThree]
    · exact hi.elim

/-- Every matrix of `SO(5)` that fixes the last two basis vectors comes from `SO(3)`. -/
theorem exists_blockThree_eq {g : Matrix (Fin 5) (Fin 5) ℝ}
    (hg : g ∈ fixing (insert 3 (insert 4 (∅ : Set (Fin 5))))) :
    ∃ Q ∈ fixing (∅ : Set (Fin 3)), blockThree Q = g := by
  have h1 : ∀ g ∈ fixing (insert 3 (insert 4 (∅ : Set (Fin 5)))), ∀ a,
      g a 3 = (Pi.single 3 1 : Fin 5 → ℝ) a ∧ g a 4 = (Pi.single 4 1 : Fin 5 → ℝ) a :=
    fun g hg a => by
    have h2 := congrFun (hg.2 3 (mem_insert _ _)) a
    have h3 := congrFun (hg.2 4 (mem_insert_of_mem _ (mem_insert _ _))) a
    rw [mulVec_single_one] at h2 h3
    exact ⟨h2, h3⟩
  have h2 := h1 g hg
  have h3 := h1 gᵀ (transpose_mem_fixing hg)
  simp only [transpose_apply] at h3
  let Q : Matrix (Fin 3) (Fin 3) ℝ := of fun i j => g (Fin.castLE (by norm_num) i)
    (Fin.castLE (by norm_num) j)
  have h4 : blockThree Q = g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockThree, Q, (h2 _).1, (h2 _).2, (h3 _).1, (h3 _).2]
  have h5 := mem_specialOrthogonalGroup_iff_transpose.1 hg.1
  refine ⟨Q, ?_, h4⟩
  rw [fixing_empty, mem_specialOrthogonalGroup_iff_transpose]
  refine ⟨?_, by rw [← det_blockThree, h4, h5.2]⟩
  have h6 : blockThree (Qᵀ * Q) = blockThree 1 := by
    rw [← blockThree_transpose_mul, h4, h5.1, blockThree_one]
  have h7 := norm_blockThree_sub (Qᵀ * Q) 1
  rw [h6, sub_self, norm_zero] at h7
  exact sub_eq_zero.1 (norm_eq_zero.1 h7.symm)

/-- The block subgroup has the volume of `SO(3)`. -/
theorem vol_block : vol 3 (fixing (insert 3 (insert 4 (∅ : Set (Fin 5))))) univ =
    vol 3 (fixing (∅ : Set (Fin 3))) univ := by
  let f : fixing (∅ : Set (Fin 3)) → fixing (insert 3 (insert 4 (∅ : Set (Fin 5)))) :=
    fun Q => ⟨blockThree Q, blockThree_mem Q.2⟩
  have hf : Isometry f := Isometry.of_dist_eq fun P Q => by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact norm_blockThree_sub _ _
  have : CompactSpace (fixing (∅ : Set (Fin 3))) :=
    (isIsometricGroup_fixing _).compactSpace
  have h1 := vol_univ_of_locally_similar (c := 1) one_pos hf.continuous
    ⟨hf.injective, fun g => by
      obtain ⟨Q, hQ, h⟩ := exists_blockThree_eq g.2
      exact ⟨⟨Q, hQ⟩, Subtype.ext h⟩⟩ (fun K hK x => ⟨univ, univ_mem, fun a _ b _ => by
      have h2 : (1 : ℝ) ≤ K := by exact_mod_cast hK.le
      rw [hf.dist_eq, NNReal.coe_one, one_mul]
      exact ⟨le_mul_of_one_le_left dist_nonneg h2, le_mul_of_one_le_left dist_nonneg h2⟩⟩) 3
  simpa using h1

/-! ### The volume of the irreducible subgroup -/

/-- The distance in the representation, by the distance in `SO(3)`. -/
theorem norm_symSq_sub_sq {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ‖symSq P - symSq Q‖ ^ 2 = (5 - ‖P - Q‖ ^ 2 / 2) * ‖P - Q‖ ^ 2 := by
  have h1 := (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1
  have h2 : P - Q = Q * (Qᵀ * P - 1) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_transpose_of_mem hQ, Matrix.one_mul, Matrix.mul_one]
  have h3 := norm_sub_one_sq (mem_specialOrthogonalGroup_iff_transpose.1
    (mul_mem (transpose_mem_specialOrthogonalGroup hQ) hP)).1
  rw [← norm_mul_left_of_orthogonal h1, ← h2, Fintype.card_fin] at h3
  rw [norm_symSq_sub hP hQ]
  push_cast at h3
  congr 1
  linarith

/-- The representation as a map from `SO(3)` to its image. -/
def toIrreducibleSO3 (Q : fixing (∅ : Set (Fin 3))) : irreducibleSO3 := ⟨symSq Q, Q, Q.2.1, rfl⟩

/-- The distance of two elements of the image, by the distance in `SO(3)`. -/
theorem dist_toIrreducibleSO3_sq (P Q : fixing (∅ : Set (Fin 3))) :
    dist (toIrreducibleSO3 P) (toIrreducibleSO3 Q) ^ 2 = (5 - dist P Q ^ 2 / 2) * dist P Q ^ 2 := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact norm_symSq_sub_sq P.2.1 Q.2.1

/-- The representation multiplies the distances by at most `√5`. -/
theorem dist_toIrreducibleSO3_le (P Q : fixing (∅ : Set (Fin 3))) :
    dist (toIrreducibleSO3 P) (toIrreducibleSO3 Q) ≤ √5 * dist P Q := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_toIrreducibleSO3_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [sq_nonneg (dist P Q), mul_self_nonneg (dist P Q ^ 2)]

/-- The map to the image is continuous. -/
theorem continuous_toIrreducibleSO3 : Continuous toIrreducibleSO3 :=
  (LipschitzWith.of_dist_le_mul (K := ⟨√5, Real.sqrt_nonneg 5⟩) dist_toIrreducibleSO3_le).continuous

/-- The map to the image is bijective. -/
theorem bijective_toIrreducibleSO3 : Function.Bijective toIrreducibleSO3 := by
  refine ⟨fun P Q h => Subtype.ext (symSq_injOn P.2.1 Q.2.1 (congrArg Subtype.val h)), ?_⟩
  rintro ⟨_, Q, hQ, rfl⟩
  exact ⟨⟨Q, by rwa [fixing_empty]⟩, rfl⟩

/-- The image is a closed group, and its multiplications preserve the Frobenius norm. -/
theorem isIsometricGroup_irreducibleSO3 : IsIsometricGroup irreducibleSO3 where
  isClosed := by
    have : CompactSpace (fixing (∅ : Set (Fin 3))) := (isIsometricGroup_fixing _).compactSpace
    have h1 := (isCompact_range (continuous_subtypeVal.comp continuous_toIrreducibleSO3)).isClosed
    rwa [range_comp, bijective_toIrreducibleSO3.2.range_eq, image_univ, Subtype.range_coe] at h1
  exists_inv := by
    rintro _ ⟨Q, hQ, rfl⟩
    have h1 := (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1
    have h2 := mul_transpose_of_mem hQ
    refine ⟨symSq Qᵀ, ⟨_, transpose_mem_specialOrthogonalGroup hQ, rfl⟩, ?_, ?_⟩
    · rw [← symSq_mul _ (by rwa [transpose_transpose]), h2, symSq_one]
    · rw [← symSq_mul _ h1, h1, symSq_one]
  norm_mul_left g hg := (isIsometricGroup_fixing _).norm_mul_left g (irreducibleSO3_le hg)
  norm_mul_right g hg := (isIsometricGroup_fixing _).norm_mul_right g (irreducibleSO3_le hg)

/-- **The volume of the irreducible subgroup** is `5^{3/2}` times that of `SO(3)`. -/
theorem vol_irreducibleSO3 : vol 3 irreducibleSO3 univ =
    (NNReal.sqrt 5 : ℝ≥0∞) ^ 3 * vol 3 (fixing (∅ : Set (Fin 3))) univ := by
  have : CompactSpace (fixing (∅ : Set (Fin 3))) := (isIsometricGroup_fixing _).compactSpace
  refine vol_univ_of_locally_similar (by positivity) continuous_toIrreducibleSO3
    bijective_toIrreducibleSO3 (fun K hK x => ?_) 3
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have h1 : 0 < 1 - ((K : ℝ) ^ 2)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith))
  refine ⟨ball x (√(1 - ((K : ℝ) ^ 2)⁻¹)), ball_mem_nhds _ (Real.sqrt_pos.2 h1),
    fun a ha b hb => ?_⟩
  rw [Real.coe_sqrt, NNReal.coe_ofNat]
  refine ⟨?_, (dist_toIrreducibleSO3_le a b).trans (le_mul_of_one_le_left (by positivity) hK1.le)⟩
  have h2 : dist a b ≤ 2 * √(1 - ((K : ℝ) ^ 2)⁻¹) := by
    have h3 := dist_triangle_right a b x
    rw [mem_ball] at ha hb
    linarith
  have h3 : dist a b ^ 2 ≤ 4 * (1 - ((K : ℝ) ^ 2)⁻¹) := by
    calc dist a b ^ 2 ≤ (2 * √(1 - ((K : ℝ) ^ 2)⁻¹)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt h1.le]; norm_num
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, dist_toIrreducibleSO3_sq, Real.sq_sqrt (by norm_num), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h4 : (K : ℝ) ^ 2 * ((K : ℝ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith [sq_nonneg (K : ℝ)]

/-! ### The space `SO(5) / SO(3)` -/

/-- The Lie algebra of the image consists of skew matrices. -/
theorem exists_skewFive_eq_symSqChart (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ z, skewFive z = symSqChart y := by
  refine ⟨_, skewFive_skewCoord ?_⟩
  rw [symSqChart_apply]
  exact symSqDeriv_transpose (skewThree_transpose _)

/-- The inner distance of `SO(5)` is finite. -/
theorem innerEDist_fixing_ne_top (a b : fixing (∅ : Set (Fin 5))) : innerEDist a b ≠ ⊤ := by
  have h1 : IsPathConnected (fixing (∅ : Set (Fin 5)) : Set (Matrix (Fin 5) (Fin 5) ℝ)) := by
    rw [fixing_empty]
    exact isPathConnected_specialOrthogonalGroup
  have : PreconnectedSpace (fixing (∅ : Set (Fin 5))) :=
    isPreconnected_iff_preconnectedSpace.1 h1.isConnected.isPreconnected
  exact innerEDist_ne_top_of_isExpChart (isIsometricGroup_fixing _) isExpChart_skewFive a b

/-- The quotient map of `fixing ∅ = SO(5)` by the irreducible subgroup is a coset map, for an
exponential chart on `𝔪 × ℝ³` with `dim 𝔪 = 7`, whose image consists of all skew matrices. -/
theorem exists_isCosetMap_irreducibleSO3 {B : Type*} [MetricSpace B]
    {c : ℝ≥0} (hc : 0 < c) {q : fixing (∅ : Set (Fin 5)) → B} (hs : Function.Surjective q)
    (hq : ∀ a b, dist (q a) (q b) =
      c * ⨅ h : irreducibleSO3, innerDist a (b * ⟨h, irreducibleSO3_le h.2⟩)) :
    ∃ (𝔪 : Submodule ℝ SkewCoord)
      (ι : WithLp 2 (𝔪 × EuclideanSpace ℝ (Fin 3)) →ₗᵢ[ℝ] Matrix (Fin 5) (Fin 5) ℝ)
      (hG : IsExpChart (fixing (∅ : Set (Fin 5))) ι),
      IsExpChart irreducibleSO3 (ι.comp (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)))) ∧
        finrank ℝ 𝔪 = 7 ∧ IsCosetMap hG irreducibleSO3 c q ∧ range ι = range skewFive ∧
        ∀ y, ι (l2Inr 𝔪 (EuclideanSpace ℝ (Fin 3)) y) = symSqChart y := by
  obtain ⟨𝔪, ι, hG, hH, hd, hr, hy⟩ := isExpChart_skewFive.exists_prod isExpChart_symSqChart
    exists_skewFive_eq_symSqChart
  refine ⟨𝔪, ι, hG, hH, ?_, isCosetMap_inner hc (isIsometricGroup_fixing _)
    isIsometricGroup_irreducibleSO3 irreducibleSO3_le hG hH innerEDist_fixing_ne_top hs hq, hr, hy⟩
  rw [finrank_euclideanSpace_fin] at hd
  have h1 : finrank ℝ SkewCoord = 10 := by simp [(WithLp.linearEquiv 2 ℝ _).finrank_eq]
  omega

/-- The volume of the quotient of `fixing ∅ = SO(5)` by the irreducible subgroup. -/
theorem vol_quotient_irreducibleSO3 {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    {c : ℝ≥0} (hc : 0 < c) {q : fixing (∅ : Set (Fin 5)) → B} (hs : Function.Surjective q)
    (hq : ∀ a b, dist (q a) (q b) =
      c * ⨅ h : irreducibleSO3, innerDist a (b * ⟨h, irreducibleSO3_le h.2⟩)) :
    (vol 7 B).real univ = c ^ 7 * (2 ^ 3 * √2 * (16 * Real.pi ^ 4 / (3 * (5 * √5)))) := by
  obtain ⟨𝔪, ι, hG, hH, hd, hq, -⟩ := exists_isCosetMap_irreducibleSO3 hc hs hq
  have h1 := hq.vol_univ (isIsometricGroup_fixing _) isIsometricGroup_irreducibleSO3 hG hH
    irreducibleSO3_le hc hd finrank_euclideanSpace_fin
  have h2 := congrArg ENNReal.toReal h1
  have h3 := vol_fixing_empty
  rw [measureReal_def, measureReal_def, vol_block] at h3
  rw [vol_irreducibleSO3, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal, h3,
    Real.coe_sqrt, NNReal.coe_ofNat] at h2
  have : CompactSpace (fixing (∅ : Set (Fin 3))) := (isIsometricGroup_fixing _).compactSpace
  have hch := isExpChart_so3.hasNearlyIsometricCharts (isIsometricGroup_fixing _)
  have hf : vol 3 (fixing (∅ : Set (Fin 3))) univ ≠ ⊤ := by
    have := hch.isFiniteMeasure_vol finrank_euclideanSpace_fin
    exact measure_ne_top _ _
  have hp : vol 3 (fixing (∅ : Set (Fin 3))) univ ≠ 0 := by
    have := hch.isOpenPosMeasure_vol finrank_euclideanSpace_fin
    exact (isOpen_univ.measure_pos _ ⟨1, mem_univ _⟩).ne'
  have h4 := ENNReal.toReal_pos hp hf
  have h5 : √2 ^ 7 = 2 ^ 3 * √2 := by
    rw [show √2 ^ 7 = (√2 ^ 2) ^ 3 * √2 by ring, Real.sq_sqrt zero_le_two]
  have h6 : √5 ^ 3 = 5 * √5 := by
    rw [show √5 ^ 3 = √5 ^ 2 * √5 by ring, Real.sq_sqrt (by norm_num)]
  rw [h5, h6] at h2
  have h7 : 0 < √5 := by positivity
  rw [measureReal_def]
  field_simp
  field_simp at h2
  linarith

/-- **The Berger space `SO(5) / SO(3)`**, for the irreducible subgroup `SO(3)`, with the normal
homogeneous metric of scale `c`. The metric space `P` is a quotient of `SO(5)`, and the distance of
the classes of `A` and `B` is `c` times the smallest length of a curve in `SO(5)`, for the
Frobenius norm, from `A` to the coset `B ρ(SO(3))`. -/
def IsBergerSpace (c : ℝ≥0) (P : Type*) [MetricSpace P] : Prop :=
  ∃ q : specialOrthogonalGroup (Fin 5) ℝ → P, Function.Surjective q ∧ ∀ A B, dist (q A) (q B) =
    c * ⨅ Q : specialOrthogonalGroup (Fin 3) ℝ, innerDist A (B * symSqHom Q)

/-- The Berger space as the quotient by the image of `SO(3)`. -/
theorem isBergerSpace_iff {c : ℝ≥0} {P : Type*} [MetricSpace P] : IsBergerSpace c P ↔
    ∃ q : fixing (∅ : Set (Fin 5)) → P, Function.Surjective q ∧ ∀ a b, dist (q a) (q b) =
      c * ⨅ h : irreducibleSO3, innerDist a (b * ⟨h, irreducibleSO3_le h.2⟩) := by
  have key : ∀ (G : Submonoid (Matrix (Fin 5) (Fin 5) ℝ))
      (hG : G = specialOrthogonalGroup (Fin 5) ℝ) (hH : irreducibleSO3 ≤ G),
      IsBergerSpace c P ↔ ∃ q : G → P, Function.Surjective q ∧ ∀ a b, dist (q a) (q b) =
        c * ⨅ h : irreducibleSO3, innerDist a (b * ⟨h, hH h.2⟩) := by
    rintro _ rfl hH
    let e : specialOrthogonalGroup (Fin 3) ℝ → irreducibleSO3 := fun Q => ⟨symSq Q, Q, Q.2, rfl⟩
    have he : Function.Surjective e := by
      rintro ⟨_, Q, hQ, rfl⟩
      exact ⟨⟨Q, hQ⟩, rfl⟩
    have h0 : ∀ Q, (⟨(e Q : Matrix (Fin 5) (Fin 5) ℝ), hH (e Q).2⟩ :
        specialOrthogonalGroup (Fin 5) ℝ) = symSqHom Q := fun Q => Subtype.ext rfl
    refine exists_congr fun q => and_congr_right fun _ => forall₂_congr fun a b => ?_
    have h1 := he.iInf_comp fun h : irreducibleSO3 =>
      innerDist a (b * (⟨h, hH h.2⟩ : specialOrthogonalGroup (Fin 5) ℝ))
    simp only [h0] at h1
    rw [h1]
  exact key _ fixing_empty irreducibleSO3_le

/-- The Berger space exists, for every scale. -/
theorem exists_isBergerSpace (c : ℝ≥0) :
    ∃ (P : Type) (_ : MetricSpace P), IsBergerSpace c P := by
  obtain ⟨P, hP, q, h1, h2⟩ := exists_inner_quotient (isIsometricGroup_fixing (∅ : Set (Fin 5)))
    isIsometricGroup_irreducibleSO3 irreducibleSO3_le innerEDist_fixing_ne_top c
  exact ⟨P, hP, isBergerSpace_iff.2 ⟨q, h1, h2⟩⟩

/-- The Berger space is compact. -/
theorem IsBergerSpace.compactSpace {c : ℝ≥0} {P : Type*} [MetricSpace P]
    (hP : IsBergerSpace c P) (hc : 0 < c) : CompactSpace P := by
  obtain ⟨q, h1, h2⟩ := isBergerSpace_iff.1 hP
  obtain ⟨𝔪, ι, hG, hH, -, hq, -⟩ := exists_isCosetMap_irreducibleSO3 hc h1 h2
  have : CompactSpace (fixing (∅ : Set (Fin 5))) := (isIsometricGroup_fixing _).compactSpace
  have h3 := hq.continuous (isIsometricGroup_fixing _) hG hH irreducibleSO3_le
  exact ⟨h1.range_eq ▸ isCompact_range h3⟩

/-- **The volume of the Berger space**: `c⁷ 2^{7/2} 16 π⁴ / (3 · 5^{3/2})`. -/
theorem IsBergerSpace.vol_real_univ {c : ℝ≥0} {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [BorelSpace P] (hP : IsBergerSpace c P) (hc : 0 < c) :
    (vol 7 P).real univ = c ^ 7 * (2 ^ 3 * √2 * (16 * Real.pi ^ 4 / (3 * (5 * √5)))) := by
  obtain ⟨q, h1, h2⟩ := isBergerSpace_iff.1 hP
  exact vol_quotient_irreducibleSO3 hc h1 h2

end Matrix
