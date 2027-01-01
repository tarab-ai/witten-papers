/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.CosetVolume
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The special orthogonal group and the stabilizers of basis vectors

The norm of matrices is the Frobenius norm, `|A|² = tr Aᵀ A`.

## Main definitions

* `Matrix.fixing S`: the matrices `g ∈ SO(n)` with `g eᵢ = eᵢ` for `i ∈ S`.

## Main statements

* `Matrix.isIsometricGroup_fixing`: `SO(n)` and these stabilizers are closed, and the
  multiplications by their elements preserve the norm.
* `Matrix.isExpChart_fixing`: the exponentials of the skew matrices `W` with `W eᵢ = 0` for `i ∈ S`
  give a neighbourhood of `1` in `fixing S`.
-/

open Set Filter Metric NormedSpace
open scoped Topology Matrix.Norms.Frobenius

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The Frobenius norm -/

/-- The square of the Frobenius norm is `tr Aᵀ A`. -/
theorem norm_sq_eq_trace (A : Matrix n n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have h := frobenius_norm_sq_eq_trace (α := ℝ) A
  rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- The square of the Frobenius norm is the sum of the squares of the entries. -/
theorem norm_sq_eq_sum (A : Matrix n n ℝ) : ‖A‖ ^ 2 = ∑ a, ∑ b, A a b ^ 2 := by
  rw [norm_sq_eq_trace, trace, Finset.sum_comm]
  simp [Matrix.mul_apply, sq]

/-- The Frobenius norm is determined by `tr Aᵀ A`. -/
theorem norm_eq_of_trace_eq {A B : Matrix n n ℝ} (h : (Aᵀ * A).trace = (Bᵀ * B).trace) :
    ‖A‖ = ‖B‖ := by
  rw [← norm_sq_eq_trace, ← norm_sq_eq_trace] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The multiplication by an orthogonal matrix from the left preserves the Frobenius norm. -/
theorem norm_mul_left_of_orthogonal {g : Matrix n n ℝ} (hg : gᵀ * g = 1) (A : Matrix n n ℝ) :
    ‖g * A‖ = ‖A‖ :=
  norm_eq_of_trace_eq (by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg, Matrix.one_mul])

/-- The multiplication by an orthogonal matrix from the right preserves the Frobenius norm. -/
theorem norm_mul_right_of_orthogonal {g : Matrix n n ℝ} (hg : g * gᵀ = 1) (A : Matrix n n ℝ) :
    ‖A * g‖ = ‖A‖ := by
  rw [← frobenius_norm_transpose, transpose_mul,
    norm_mul_left_of_orthogonal (by rwa [transpose_transpose]), frobenius_norm_transpose]

/-- The elements of `SO(n)` are the matrices with `gᵀ g = 1` and determinant `1`. -/
theorem mem_specialOrthogonalGroup_iff_transpose {g : Matrix n n ℝ} :
    g ∈ specialOrthogonalGroup n ℝ ↔ gᵀ * g = 1 ∧ g.det = 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']

/-- `g gᵀ = 1` for `g ∈ SO(n)`. -/
theorem mul_transpose_of_mem {g : Matrix n n ℝ} (hg : g ∈ specialOrthogonalGroup n ℝ) :
    g * gᵀ = 1 :=
  mul_eq_one_comm.1 (mem_specialOrthogonalGroup_iff_transpose.1 hg).1

/-! ### The stabilizers -/

/-- The matrices `g ∈ SO(n)` with `g eᵢ = eᵢ` for `i ∈ S`. -/
def fixing (S : Set n) : Submonoid (Matrix n n ℝ) where
  carrier := {g | g ∈ specialOrthogonalGroup n ℝ ∧ ∀ i ∈ S, g *ᵥ Pi.single i 1 = Pi.single i 1}
  one_mem' := ⟨one_mem _, fun i _ => one_mulVec _⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun i hi => by
    rw [← mulVec_mulVec, hb.2 i hi, ha.2 i hi]⟩

/-- The elements of `fixing S`. -/
theorem mem_fixing {S : Set n} {g : Matrix n n ℝ} : g ∈ fixing S ↔
    g ∈ specialOrthogonalGroup n ℝ ∧ ∀ i ∈ S, g *ᵥ Pi.single i 1 = Pi.single i 1 := Iff.rfl

/-- `SO(n)` fixes nothing. -/
theorem fixing_empty : fixing (∅ : Set n) = specialOrthogonalGroup n ℝ :=
  Submonoid.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ hi => hi.elim⟩⟩

/-- If more basis vectors are fixed, the group is smaller. -/
theorem fixing_anti {S T : Set n} (h : S ⊆ T) : fixing T ≤ fixing S :=
  fun _ hg => ⟨hg.1, fun i hi => hg.2 i (h hi)⟩

/-- `fixing S` contains the inverses `gᵀ` of its elements. -/
theorem transpose_mem_fixing {S : Set n} {g : Matrix n n ℝ} (hg : g ∈ fixing S) :
    gᵀ ∈ fixing S := by
  have h1 := (mem_specialOrthogonalGroup_iff_transpose.1 hg.1)
  refine ⟨mem_specialOrthogonalGroup_iff_transpose.2 ⟨?_, by rw [det_transpose, h1.2]⟩,
    fun i hi => ?_⟩
  · rw [transpose_transpose, mul_transpose_of_mem hg.1]
  · conv_lhs => rw [← hg.2 i hi]
    rw [mulVec_mulVec, h1.1, one_mulVec]

/-- `fixing S` is a closed group, and its multiplications preserve the Frobenius norm. -/
theorem isIsometricGroup_fixing (S : Set n) : IsIsometricGroup (fixing S) where
  isClosed := by
    have h1 : (fixing S : Set (Matrix n n ℝ)) = {g | gᵀ * g = 1} ∩ {g | g.det = 1} ∩
        ⋂ i ∈ S, {g | g *ᵥ Pi.single i 1 = Pi.single i 1} := by
      ext g
      simp only [SetLike.mem_coe, mem_fixing, mem_specialOrthogonalGroup_iff_transpose,
        mem_inter_iff, mem_ofPred_eq, mem_iInter]
    rw [h1]
    refine (IsClosed.inter ?_ ?_).inter (isClosed_biInter fun i _ => ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
    · exact isClosed_eq (Continuous.matrix_mulVec continuous_id continuous_const) continuous_const
  exists_inv g hg := ⟨gᵀ, transpose_mem_fixing hg, mul_transpose_of_mem hg.1,
    (mem_specialOrthogonalGroup_iff_transpose.1 hg.1).1⟩
  norm_mul_left _ hg :=
    norm_mul_left_of_orthogonal (mem_specialOrthogonalGroup_iff_transpose.1 hg.1).1
  norm_mul_right _ hg := norm_mul_right_of_orthogonal (mul_transpose_of_mem hg.1)

/-! ### The exponential map -/

/-- The exponential of a skew matrix belongs to `SO(n)`. -/
theorem exp_mem_specialOrthogonalGroup {W : Matrix n n ℝ} (hW : Wᵀ = -W) :
    exp W ∈ specialOrthogonalGroup n ℝ := by
  have h1 : ∀ W : Matrix n n ℝ, Wᵀ = -W → (exp W)ᵀ * exp W = 1 := fun W hW => by
    rw [← exp_transpose, hW, ← exp_add_of_commute _ _ (Commute.refl W).neg_left, neg_add_cancel,
      exp_zero]
  refine mem_specialOrthogonalGroup_iff_transpose.2 ⟨h1 W hW, ?_⟩
  -- the determinant is a square
  have h2 : ((1 / 2 : ℝ) • W)ᵀ = -((1 / 2 : ℝ) • W) := by rw [transpose_smul, hW, smul_neg]
  have h3 : exp W = exp ((1 / 2 : ℝ) • W) * exp ((1 / 2 : ℝ) • W) := by
    rw [← exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have h4 := congrArg det (h1 _ h2)
  rw [det_mul, det_transpose, det_one] at h4
  rw [h3, det_mul, h4]

/-- If `W v = 0`, then `exp W v = v`. -/
theorem exp_mulVec_eq {W : Matrix n n ℝ} {v : n → ℝ} (h : W *ᵥ v = 0) : exp W *ᵥ v = v := by
  have h1 : SemiconjBy (vecMulVec v v) (0 : Matrix n n ℝ) W := by
    change vecMulVec v v * 0 = W * vecMulVec v v
    rw [Matrix.mul_zero, mul_vecMulVec, h, zero_vecMulVec]
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  have h2 : vecMulVec v v * exp (0 : Matrix n n ℝ) = exp W * vecMulVec v v := h1.exp_right
  rw [exp_zero, Matrix.mul_one, mul_vecMulVec] at h2
  by_cases hv : v = 0
  · rw [hv, mulVec_zero]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    funext i
    have h3 := congrFun (congrFun h2 i) j
    rw [vecMulVec_apply, vecMulVec_apply] at h3
    exact (mul_right_cancel₀ hj h3).symm

/-- The exponential map is injective near `0`. -/
theorem exists_exp_injOn : ∃ r > 0, InjOn (exp : Matrix n n ℝ → Matrix n n ℝ) (ball 0 r) := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨r, hr, h⟩ := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℝ)).exists_bilipschitz
    one_pos (fun x => (one_mul _).symm) one_lt_two
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  have h1 : 1 * ‖x - y‖ ≤ 2 * ‖(exp x : Matrix n n ℝ) - exp y‖ := (h x hx y hy).1
  rw [hxy, sub_self, norm_zero, mul_zero, one_mul] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- The matrices near `1` are exponentials of matrices near `0`. -/
theorem image_exp_mem_nhds {s : Set (Matrix n n ℝ)} (hs : s ∈ 𝓝 0) :
    (exp : Matrix n n ℝ → Matrix n n ℝ) '' s ∈ 𝓝 1 := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  have h : Filter.map (exp : Matrix n n ℝ → Matrix n n ℝ) (𝓝 0) = 𝓝 (exp 0) :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℝ)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩)
  rw [← exp_zero (𝔸 := Matrix n n ℝ), ← h]
  exact image_mem_map hs

/-- Near `1` the elements of `fixing S` are the exponentials of small skew matrices `W` with
`W eᵢ = 0` for `i ∈ S`. -/
theorem exists_exp_eq (S : Set n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[fixing S] (1 : Matrix n n ℝ), ∃ W : Matrix n n ℝ, ‖W‖ < ε ∧ Wᵀ = -W ∧
      (∀ i ∈ S, W *ᵥ Pi.single i 1 = 0) ∧ exp W = g := by
  obtain ⟨r, hr, hinj⟩ := exists_exp_injOn (n := n)
  have h1 : _ ∈ 𝓝[fixing S] (1 : Matrix n n ℝ) := mem_nhdsWithin_of_mem_nhds
    (image_exp_mem_nhds (ball_mem_nhds (0 : Matrix n n ℝ) (lt_min hr hε)))
  filter_upwards [h1, self_mem_nhdsWithin] with g ⟨W, hW, hWg⟩ hg
  rw [mem_ball_zero_iff, lt_min_iff] at hW
  have hgo := mem_specialOrthogonalGroup_iff_transpose.1 hg.1
  have h2 : Wᵀ = -W := by
    refine hinj (by rw [mem_ball_zero_iff, frobenius_norm_transpose]; exact hW.1)
      (by rw [mem_ball_zero_iff, norm_neg]; exact hW.1) ?_
    rw [exp_transpose, Matrix.exp_neg, hWg]
    exact (inv_eq_left_inv hgo.1).symm
  refine ⟨W, hW.2, h2, fun i hi => ?_, hWg⟩
  -- `W` commutes with the reflection at the hyperplane orthogonal to `eᵢ`
  let E : Matrix n n ℝ := single i i 1
  let R : Matrix n n ℝ := 1 - (2 : ℝ) • E
  have hE : E * E = E := by simp [E]
  have hR : R * R = 1 := by
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hE]
    module
  have hRt : Rᵀ = R := by simp [R, E]
  have hgE : g * E = E := by
    have h3 := hg.2 i hi
    ext a b
    have h4 := congrFun h3 a
    rw [mulVec_single_one, col_apply] at h4
    by_cases hb : b = i
    · subst hb
      simp only [E, mul_single_apply_same, mul_one, h4]
      simp [Pi.single_apply, single_apply, eq_comm]
    · simp only [E]
      rw [mul_single_apply_of_ne _ _ _ _ _ hb, single_apply_of_col_ne _ _ (Ne.symm hb)]
  have hEg : E * g = E := by
    have h3 : gᵀ * E = E := by
      conv_lhs => rw [← hgE]
      rw [← Matrix.mul_assoc, hgo.1, Matrix.one_mul]
    have h4 := congrArg transpose h3
    rw [transpose_mul, transpose_transpose] at h4
    simpa [E] using h4
  have hRg : R * g * R = g := by
    have h3 : R * g = g * R := by
      simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hEg, hgE]
    rw [h3, Matrix.mul_assoc, hR, Matrix.mul_one]
  have h3 : R * W * R = W := by
    refine hinj ?_ (by rw [mem_ball_zero_iff]; exact hW.1) ?_
    · rw [mem_ball_zero_iff, norm_mul_right_of_orthogonal (by rw [hRt, hR]),
        norm_mul_left_of_orthogonal (by rw [hRt, hR])]
      exact hW.1
    · have h4 := exp_units_conj ⟨R, R, hR, hR⟩ W
      change exp (R * W * R) = R * exp W * R at h4
      rw [h4, hWg, hRg]
  have h4 : W * E = E * W := by
    have h5 : R * W = W * R := by
      conv_rhs => rw [← h3]
      rw [Matrix.mul_assoc _ R R, hR, Matrix.mul_one]
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul] at h5
    exact (smul_right_injective _ (two_ne_zero (α := ℝ)) (sub_right_injective h5)).symm
  funext a
  rw [mulVec_single_one, col_apply]
  have h5 := congrFun (congrFun h4 a) i
  by_cases ha : a = i
  · subst ha
    have h6 : W a a = -W a a := congrFun (congrFun h2 a) a
    change W a a = 0
    linarith
  · simp only [E, mul_single_apply_same, mul_one] at h5
    rw [h5, single_mul_apply_of_ne _ _ _ _ _ ha]
    rfl

/-- **The exponential chart of `fixing S`.** -/
theorem isExpChart_fixing {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Set n}
    {ι : F →ₗᵢ[ℝ] Matrix n n ℝ}
    (h : ∀ W : Matrix n n ℝ, (∃ x, ι x = W) ↔ Wᵀ = -W ∧ ∀ i ∈ S, W *ᵥ Pi.single i 1 = 0) :
    IsExpChart (fixing S) ι where
  exp_mem x := by
    obtain ⟨h1, h2⟩ := (h _).1 ⟨x, rfl⟩
    exact ⟨exp_mem_specialOrthogonalGroup h1, fun i hi => exp_mulVec_eq (h2 i hi)⟩
  image_mem s hs := by
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hs
    filter_upwards [exists_exp_eq S hε] with g ⟨W, hW, h1, h2, h3⟩
    obtain ⟨x, rfl⟩ := (h W).2 ⟨h1, h2⟩
    exact ⟨x, hs (by rwa [mem_ball_zero_iff, ← ι.norm_map]), h3⟩

end Matrix
