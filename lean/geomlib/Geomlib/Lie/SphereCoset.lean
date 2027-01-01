/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.SpecialOrthogonal
import Geomlib.Spectral.SphereQuotient

/-!
# The sphere as the quotient `SO(m) / SO(m - 1)`

`Matrix.fixing S` is the group of the `g ∈ SO(n)` that fix `eₖ`, `k ∈ S`. For `i ∉ S` the map
`g ↦ g eᵢ` has values in the unit sphere of the space `coordSpace S = {v | vₖ = 0 for k ∈ S}`, and
its fibres are the cosets of `fixing (insert i S)`. A tangent vector `W` that is orthogonal to the
fibre has the Frobenius norm `√2 |W eᵢ|`.

## Main statements

* `Matrix.isCosetMap_sphere`: `g ↦ g eᵢ` is a coset map with the constant `1 / √2`.
* `Matrix.vol_fixing`: `vol(fixing S) = 2^{k/2} vol(Sᵏ) vol(fixing (insert i S))`.
-/

open Set Filter Metric NormedSpace InnerProductGeometry Module MeasureTheory MetricMeasure
open scoped Topology NNReal ENNReal

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Reflections -/

/-- The reflection at the hyperplane orthogonal to `w`. -/
def refl (w : n → ℝ) : Matrix n n ℝ := 1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

/-- The reflection of a vector. -/
theorem refl_mulVec (w v : n → ℝ) : refl w *ᵥ v = v - (2 / (w ⬝ᵥ w) * (w ⬝ᵥ v)) • w := by
  rw [refl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- A reflection is symmetric. -/
theorem refl_transpose (w : n → ℝ) : (refl w)ᵀ = refl w := by
  rw [refl, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

/-- The square of a reflection is `1`. -/
theorem refl_mul_self {w : n → ℝ} (hw : w ⬝ᵥ w ≠ 0) : refl w * refl w = 1 := by
  have h : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rw [refl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  have h2 : 2 / (w ⬝ᵥ w) * (2 / (w ⬝ᵥ w)) * (w ⬝ᵥ w) = 2 / (w ⬝ᵥ w) + 2 / (w ⬝ᵥ w) := by
    field_simp
    norm_num
  rw [h2, add_smul]
  abel

/-- The determinant of a reflection is `-1`. -/
theorem det_refl {w : n → ℝ} (hw : w ⬝ᵥ w ≠ 0) : (refl w).det = -1 := by
  have h : refl w = 1 + replicateCol Unit (-(2 / (w ⬝ᵥ w)) • w) * replicateRow Unit w := by
    rw [← vecMulVec_eq, smul_vecMulVec, neg_smul, ← sub_eq_add_neg]
    rfl
  rw [h, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  field_simp
  norm_num

/-- The product of two reflections belongs to `SO(n)`. -/
theorem refl_mul_refl_mem {S : Set n} {w w' : n → ℝ} (hw : w ⬝ᵥ w ≠ 0) (hw' : w' ⬝ᵥ w' ≠ 0)
    (h : ∀ k ∈ S, w k = 0) (h' : ∀ k ∈ S, w' k = 0) : refl w * refl w' ∈ fixing S := by
  refine ⟨mem_specialOrthogonalGroup_iff_transpose.2 ⟨?_, ?_⟩, fun k hk => ?_⟩
  · rw [transpose_mul, refl_transpose, refl_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (refl w), refl_mul_self hw, Matrix.one_mul, refl_mul_self hw']
  · rw [det_mul, det_refl hw, det_refl hw']
    norm_num
  · rw [← mulVec_mulVec, refl_mulVec w', dotProduct_single_one, h' k hk, mul_zero, zero_smul,
      sub_zero, refl_mulVec w, dotProduct_single_one, h k hk, mul_zero, zero_smul, sub_zero]

/-- The rotation in the plane of `eᵢ` and `u` that maps `eᵢ` to `u`. -/
def rot (i : n) (u : n → ℝ) : Matrix n n ℝ :=
  refl (Pi.single i 1 + u) * refl (Pi.single i 1)

/-- The basis vectors are unit vectors. -/
theorem single_dotProduct_self (i : n) :
    (Pi.single i 1 : n → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp

/-- `rot i u` maps `eᵢ` to `u`. -/
theorem rot_mulVec {i : n} {u : n → ℝ} (hu : u ⬝ᵥ u = 1)
    (h : (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) ≠ 0) : rot i u *ᵥ Pi.single i 1 = u := by
  have h1 : (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) = 2 * (1 + u i) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu]
    simp
    ring
  have h2 : (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 : n → ℝ) = 1 + u i := by simp
  rw [rot, ← mulVec_mulVec, refl_mulVec (Pi.single i 1), single_dotProduct_self]
  have h3 : (Pi.single i 1 : n → ℝ) - (2 / 1 * 1 : ℝ) • (Pi.single i 1 : n → ℝ) =
      (-1 : ℝ) • Pi.single i 1 := by module
  rw [h3, mulVec_smul, refl_mulVec, h2, h1]
  rw [h1] at h
  have h4 : 2 / (2 * (1 + u i)) * (1 + u i) = 1 := by
    field_simp
    exact div_self (right_ne_zero_of_mul h)
  rw [h4]
  module

/-- `rot i u` fixes `eₖ`, `k ∈ S`, if `u` is orthogonal to these vectors. -/
theorem rot_mem {S : Set n} {i : n} (hi : i ∉ S) {u : n → ℝ} (hu : ∀ k ∈ S, u k = 0)
    (h : (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) ≠ 0) : rot i u ∈ fixing S := by
  have h1 : ∀ k ∈ S, (Pi.single i 1 : n → ℝ) k = 0 := fun k hk =>
    Pi.single_eq_of_ne (fun h : k = i => hi (h ▸ hk)) 1
  refine refl_mul_refl_mem h ?_ (fun k hk => ?_) h1
  · rw [single_dotProduct_self]
    exact one_ne_zero
  · rw [Pi.add_apply, h1 k hk, hu k hk, add_zero]

/-- The square of the length of `2 eᵢ` is `4`. -/
theorem two_dotProduct (i : n) :
    (Pi.single i 1 + Pi.single i 1 : n → ℝ) ⬝ᵥ (Pi.single i 1 + Pi.single i 1) = 4 := by
  rw [add_dotProduct, dotProduct_add, single_dotProduct_self]
  norm_num

/-- `rot i eᵢ = 1`. -/
theorem rot_self (i : n) : rot i (Pi.single i 1) = 1 := by
  have h : refl (Pi.single i 1 + Pi.single i 1 : n → ℝ) = refl (Pi.single i 1) := by
    rw [refl, refl, two_dotProduct, single_dotProduct_self, add_vecMulVec, vecMulVec_add]
    module
  rw [rot, h, refl_mul_self (by rw [single_dotProduct_self]; exact one_ne_zero)]

/-- The reflection depends continuously on the vector. -/
theorem continuousAt_refl {w : n → ℝ} (hw : w ⬝ᵥ w ≠ 0) : ContinuousAt refl w := by
  have h2 : Continuous fun u : n → ℝ => u ⬝ᵥ u := by fun_prop
  refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
  have h3 : ContinuousAt (fun u : n → ℝ => (1 : Matrix n n ℝ) a b - 2 / (u ⬝ᵥ u) * (u a * u b)) w :=
    continuousAt_const.sub ((continuousAt_const.div h2.continuousAt hw).mul
      ((continuous_apply a).mul (continuous_apply b)).continuousAt)
  exact h3

/-- `rot i u` is continuous in `u` at `eᵢ`. -/
theorem continuousAt_rot (i : n) : ContinuousAt (rot i) (Pi.single i 1) := by
  have h1 : ContinuousAt (fun u : n → ℝ => refl (Pi.single i 1 + u)) (Pi.single i 1) :=
    ContinuousAt.comp (g := refl) (f := fun u : n → ℝ => Pi.single i 1 + u)
      (continuousAt_refl (by rw [two_dotProduct]; norm_num))
      (continuousAt_const.add continuousAt_id)
  have h2 : Continuous fun M : Matrix n n ℝ => M * refl (Pi.single i 1 : n → ℝ) :=
    Continuous.matrix_mul continuous_id continuous_const
  exact h2.continuousAt.comp h1

open scoped Matrix.Norms.Frobenius

/-! ### The coset map -/

/-- The vectors with `vₖ = 0` for `k ∈ S`. -/
def coordSpace (S : Set n) : Submodule ℝ (EuclideanSpace ℝ n) where
  carrier := {v | ∀ k ∈ S, v k = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb k hk => by rw [PiLp.add_apply, ha k hk, hb k hk, add_zero]
  smul_mem' := fun c a ha k hk => by rw [PiLp.smul_apply, ha k hk, smul_zero]

/-- `M ↦ M eᵢ`, with values in the Euclidean space. -/
def column (i : n) : Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => WithLp.toLp 2 (M *ᵥ Pi.single i 1)
      map_add' := fun M N => by rw [add_mulVec, WithLp.toLp_add]
      map_smul' := fun c M => by rw [smul_mulVec, WithLp.toLp_smul]; rfl }

/-- The value of `column`. -/
theorem column_apply (i : n) (M : Matrix n n ℝ) :
    column i M = WithLp.toLp 2 (M *ᵥ Pi.single i 1) := rfl

omit [DecidableEq n] in
/-- The inner product of the Euclidean space is the dot product. -/
theorem inner_toLp (v w : n → ℝ) :
    (inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 w : EuclideanSpace ℝ n) : ℝ) = v ⬝ᵥ w := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

/-- An orthogonal matrix preserves the inner products. -/
theorem inner_toLp_mulVec {g : Matrix n n ℝ} (hg : gᵀ * g = 1) (v w : n → ℝ) :
    (inner ℝ (WithLp.toLp 2 (g *ᵥ v)) (WithLp.toLp 2 (g *ᵥ w) : EuclideanSpace ℝ n) : ℝ) =
      inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 w : EuclideanSpace ℝ n) := by
  rw [inner_toLp, inner_toLp, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, hg, one_mulVec]

/-- An orthogonal matrix preserves the norms. -/
theorem norm_toLp_mulVec {g : Matrix n n ℝ} (hg : gᵀ * g = 1) (v : n → ℝ) :
    ‖(WithLp.toLp 2 (g *ᵥ v) : EuclideanSpace ℝ n)‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
  rw [@norm_eq_sqrt_real_inner, @norm_eq_sqrt_real_inner _ _ _ (WithLp.toLp 2 v),
    inner_toLp_mulVec hg]

/-- An orthogonal matrix preserves the angles. -/
theorem angle_toLp_mulVec {g : Matrix n n ℝ} (hg : gᵀ * g = 1) (v w : n → ℝ) :
    angle (WithLp.toLp 2 (g *ᵥ v) : EuclideanSpace ℝ n) (WithLp.toLp 2 (g *ᵥ w)) =
      angle (WithLp.toLp 2 v : EuclideanSpace ℝ n) (WithLp.toLp 2 w) := by
  rw [angle, angle, inner_toLp_mulVec hg, norm_toLp_mulVec hg, norm_toLp_mulVec hg]

/-- The basis vectors have the norm `1`. -/
theorem norm_toLp_single (i : n) :
    ‖(WithLp.toLp 2 (Pi.single i 1) : EuclideanSpace ℝ n)‖ = 1 := by
  rw [@norm_eq_sqrt_real_inner, inner_toLp, single_dotProduct_self, Real.sqrt_one]

variable {S : Set n} {i : n}

/-- For `g ∈ fixing S` and `i ∉ S` the vector `g eᵢ` is orthogonal to `eₖ`, `k ∈ S`. -/
theorem mulVec_apply_eq_zero (hi : i ∉ S) {g : Matrix n n ℝ} (hg : g ∈ fixing S) {k : n}
    (hk : k ∈ S) : (g *ᵥ Pi.single i 1) k = 0 := by
  have h1 := (mem_specialOrthogonalGroup_iff_transpose.1 hg.1).1
  have h2 : (g *ᵥ Pi.single k 1) ⬝ᵥ (g *ᵥ Pi.single i 1) = 0 := by
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, h1, one_mulVec,
      single_dotProduct, one_mul]
    exact Pi.single_eq_of_ne (fun h : k = i => hi (h ▸ hk)) 1
  rwa [hg.2 k hk, single_dotProduct, one_mul] at h2

/-- `g ↦ g eᵢ`, with values in the unit sphere of `coordSpace S`. -/
def sphereMap (hi : i ∉ S) (g : fixing S) : UnitSphere (coordSpace S) :=
  ⟨⟨column i g, fun _ hk => mulVec_apply_eq_zero hi g.2 hk⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖(WithLp.toLp 2 ((g : Matrix n n ℝ) *ᵥ Pi.single i 1) : EuclideanSpace ℝ n)‖ = 1
    rw [norm_toLp_mulVec (mem_specialOrthogonalGroup_iff_transpose.1 g.2.1).1]
    exact norm_toLp_single i⟩

/-- The distance of two points `g eᵢ` of the sphere is their angle. -/
theorem dist_sphereMap (hi : i ∉ S) (a b : fixing S) :
    dist (sphereMap hi a) (sphereMap hi b) =
      angle (column i (a : Matrix n n ℝ)) (column i (b : Matrix n n ℝ)) :=
  rfl

/-- `g eᵢ` is a unit vector. -/
theorem norm_column (g : fixing S) : ‖column i g‖ = 1 := by
  rw [column_apply, norm_toLp_mulVec (mem_specialOrthogonalGroup_iff_transpose.1 g.2.1).1]
  exact norm_toLp_single i

/-- Two elements have the same image if and only if they agree on `eᵢ`. -/
theorem sphereMap_eq_iff (hi : i ∉ S) (a b : fixing S) : sphereMap hi a = sphereMap hi b ↔
    (a : Matrix n n ℝ) *ᵥ Pi.single i 1 = (b : Matrix n n ℝ) *ᵥ Pi.single i 1 := by
  constructor
  · intro h
    exact congrArg (fun x : UnitSphere (coordSpace S) => WithLp.ofLp x.1.1) h
  · intro h
    exact Subtype.ext (Subtype.ext (congrArg (WithLp.toLp 2) h))

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] Matrix n n ℝ}

/-- If all entries of the skew matrix `W` outside of the row and the column `i` vanish, then
`|W| = √2 |W eᵢ|`. -/
theorem norm_column_eq {W : Matrix n n ℝ} (hW : Wᵀ = -W)
    (h : ∀ a b, a ≠ i → b ≠ i → W a b = 0) : ‖column i W‖ = (√2)⁻¹ * ‖W‖ := by
  have h1 : ∀ a b, W a b = -W b a := fun a b => congrFun (congrFun hW b) a
  have h2 : W i i = 0 := by linarith [h1 i i]
  have h3 : ‖W‖ ^ 2 = 2 * ‖column i W‖ ^ 2 := by
    have h4 := norm_sq_eq_sum W
    have h5 : ‖column i W‖ ^ 2 = ∑ a, W a i ^ 2 := by
      rw [column_apply, EuclideanSpace.norm_sq_eq]
      simp
    have h6 : ∀ a b, W a b ^ 2 = (if b = i then W a i ^ 2 else 0) +
        (if a = i then W b i ^ 2 else 0) := by
      intro a b
      by_cases ha : a = i
      · by_cases hb : b = i
        · subst ha hb
          rw [ite_eq_left rfl, h2]
          norm_num
        · subst ha
          rw [ite_eq_right hb, ite_eq_left rfl, zero_add, h1, neg_sq]
      · by_cases hb : b = i
        · subst hb
          rw [ite_eq_right ha, ite_eq_left rfl, add_zero]
        · rw [ite_eq_right ha, ite_eq_right hb, h a b ha hb]
          norm_num
    rw [h4, h5]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h6 a b]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => if a = i then W b i ^ 2 else 0)]
    simp
    ring
  have h7 : ‖W‖ = √2 * ‖column i W‖ := by
    rw [← Real.sqrt_sq (norm_nonneg W), h3, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h7, inv_mul_cancel_left₀ (by positivity)]

/-- **The sphere as a homogeneous space**: `g ↦ g eᵢ` has the fibres `g fixing (insert i S)`. -/
theorem isCosetMap_sphere (hi : i ∉ S) (hj : ∃ j, j ∉ S ∧ j ≠ i) (hG : IsExpChart (fixing S) ι)
    (h : ∀ (x : F₁) (a b : n), a ≠ i → b ≠ i → ι (l2Inl F₁ F₂ x) a b = 0)
    (h' : ∀ x : F₁, (ι (l2Inl F₁ F₂ x))ᵀ = -ι (l2Inl F₁ F₂ x)) :
    IsCosetMap hG (fixing (insert i S)) (NNReal.sqrt 2)⁻¹ (sphereMap hi) where
  surjective u := by
    have hu : (WithLp.ofLp u.1.1 : n → ℝ) ⬝ᵥ WithLp.ofLp u.1.1 = 1 := by
      rw [← inner_toLp, real_inner_self_eq_norm_sq]
      have h1 : ‖u.1.1‖ = 1 := u.norm_coe
      change ‖u.1.1‖ ^ 2 = 1
      rw [h1, one_pow]
    have hu0 : ∀ k ∈ S, (WithLp.ofLp u.1.1 : n → ℝ) k = 0 := u.1.2
    by_cases h1 : (Pi.single i 1 + WithLp.ofLp u.1.1 : n → ℝ) ⬝ᵥ
        (Pi.single i 1 + WithLp.ofLp u.1.1) = 0
    · -- `u = -eᵢ`
      obtain ⟨j, hjS, hji⟩ := hj
      have h2 : ∀ {m : n}, m ∉ S → ∀ k ∈ S, (Pi.single m 1 : n → ℝ) k = 0 := fun {m} hm k hk =>
        Pi.single_eq_of_ne (fun h : k = m => hm (h ▸ hk)) 1
      have h3 : ∀ m : n, (Pi.single m 1 : n → ℝ) ⬝ᵥ Pi.single m 1 ≠ 0 := fun m => by
        rw [single_dotProduct_self]
        exact one_ne_zero
      refine ⟨⟨_, refl_mul_refl_mem (h3 j) (h3 i) (h2 hjS) (h2 hi)⟩, ?_⟩
      refine Subtype.ext (Subtype.ext ?_)
      change WithLp.toLp 2 ((refl (Pi.single j 1) * refl (Pi.single i 1)) *ᵥ Pi.single i 1) = u.1.1
      refine WithLp.ofLp_injective 2 ?_
      change (refl (Pi.single j 1) * refl (Pi.single i 1)) *ᵥ Pi.single i 1 = WithLp.ofLp u.1.1
      have h4 : (Pi.single j 1 : n → ℝ) ⬝ᵥ Pi.single i 1 = 0 := by
        rw [single_dotProduct, one_mul]
        exact Pi.single_eq_of_ne hji 1
      rw [← mulVec_mulVec, refl_mulVec (Pi.single i 1), single_dotProduct_self, mulVec_sub,
        mulVec_smul, refl_mulVec, h4, mul_zero, zero_smul, sub_zero,
        eq_neg_of_add_eq_zero_right (dotProduct_self_eq_zero.1 h1)]
      module
    · refine ⟨⟨_, rot_mem hi hu0 h1⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact congrArg (WithLp.toLp 2) (rot_mulVec hu h1)
  dist_mul g a b := by
    rw [dist_sphereMap, dist_sphereMap]
    have h1 : ∀ a : fixing S, column i (g * a : fixing S) =
        WithLp.toLp 2 ((g : Matrix n n ℝ) *ᵥ ((a : Matrix n n ℝ) *ᵥ Pi.single i 1)) := fun a => by
      rw [mulVec_mulVec]
      rfl
    rw [h1, h1, angle_toLp_mulVec (mem_specialOrthogonalGroup_iff_transpose.1 g.2.1).1]
    rfl
  eq_iff a b := by
    rw [sphereMap_eq_iff]
    have ha := (mem_specialOrthogonalGroup_iff_transpose.1 a.2.1).1
    have ha' := mul_transpose_of_mem a.2.1
    constructor
    · intro h1
      refine ⟨(a : Matrix n n ℝ)ᵀ * b, ⟨(mul_mem (transpose_mem_fixing a.2) b.2).1, ?_⟩, ?_⟩
      · rintro k (rfl | hk)
        · rw [← mulVec_mulVec, ← h1, mulVec_mulVec, ha, one_mulVec]
        · exact (mul_mem (transpose_mem_fixing a.2) b.2).2 k hk
      · rw [← Matrix.mul_assoc, ha', Matrix.one_mul]
    · rintro ⟨h, hh, h1⟩
      rw [h1, ← mulVec_mulVec, hh.2 i (mem_insert i S)]
  similar K hK := by
    set c : ℝ := (√2)⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have hcc : (((NNReal.sqrt 2)⁻¹ : ℝ≥0) : ℝ) = c := by simp [hc]
    set L := √K with hL
    have hL1 : 1 < L := by rw [hL, Real.lt_sqrt one_pos.le]; simpa using hK
    have hL0 : 0 < L := one_pos.trans hL1
    have hLK : L * L = K := Real.mul_self_sqrt (one_pos.trans hK).le
    -- the derivative at `0`
    have hd : HasStrictFDerivAt (fun x : F₁ => column i (exp (ι (l2Inl F₁ F₂ x))))
        (column i ∘L (ι.comp (l2Inl F₁ F₂)).toContinuousLinearMap) 0 :=
      (column i).hasStrictFDerivAt.comp 0 (hasStrictFDerivAt_exp_comp (ι.comp (l2Inl F₁ F₂)))
    obtain ⟨r, hr, h1⟩ := hd.exists_bilipschitz hc0 (fun x => by
      change ‖column i (ι (l2Inl F₁ F₂ x))‖ = _
      rw [norm_column_eq (h' x) (h x), ι.norm_map, (l2Inl F₁ F₂).norm_map]) hL1
    obtain ⟨δ, hδ, h2⟩ := exists_angle_le_mul_norm_sub (V := EuclideanSpace ℝ n) hL1
    set M : ℝ := Real.pi / 2 * (L * c) with hM
    have hM0 : 0 < M := by positivity
    refine ⟨min r (δ / (2 * M)), lt_min hr (by positivity), fun x hx y hy => ?_⟩
    have hx1 := h1 x (ball_subset_ball (min_le_left _ _) hx) y
      (ball_subset_ball (min_le_left _ _) hy)
    have hx2 := mem_ball_zero_iff.1 (ball_subset_ball (min_le_right _ _) hx)
    have hy2 := mem_ball_zero_iff.1 (ball_subset_ball (min_le_right _ _) hy)
    rw [dist_sphereMap, hcc]
    change c * ‖x - y‖ ≤ K * angle (column i (exp (ι (l2Inl F₁ F₂ x))))
        (column i (exp (ι (l2Inl F₁ F₂ y)))) ∧
      angle (column i (exp (ι (l2Inl F₁ F₂ x)))) (column i (exp (ι (l2Inl F₁ F₂ y)))) ≤
        K * (c * ‖x - y‖)
    have hx3 : ‖column i (exp (ι (l2Inl F₁ F₂ x)))‖ = 1 :=
      norm_column (hG.map (l2Inl F₁ F₂ x))
    have hy3 : ‖column i (exp (ι (l2Inl F₁ F₂ y)))‖ = 1 :=
      norm_column (hG.map (l2Inl F₁ F₂ y))
    set X := column i (exp (ι (l2Inl F₁ F₂ x)))
    set Y := column i (exp (ι (l2Inl F₁ F₂ y)))
    have h3 : angle X Y < δ := by
      calc angle X Y ≤ Real.pi / 2 * ‖X - Y‖ := angle_le_mul_norm_sub hx3 hy3
        _ ≤ Real.pi / 2 * (L * (c * ‖x - y‖)) := by
            gcongr
            exact hx1.2
        _ = M * ‖x - y‖ := by rw [hM]; ring
        _ < M * (2 * (δ / (2 * M))) := by
            gcongr
            linarith [norm_sub_le x y]
        _ = δ := by field_simp
    constructor
    · calc c * ‖x - y‖ ≤ L * ‖X - Y‖ := hx1.1
        _ ≤ L * angle X Y := by
            gcongr
            exact norm_sub_le_angle hx3 hy3
        _ ≤ K * angle X Y := by
            gcongr
            · exact angle_nonneg _ _
            · rw [← hLK]
              exact le_mul_of_one_le_left hL0.le hL1.le
    · calc angle X Y ≤ L * ‖X - Y‖ := h2 X Y hx3 hy3 h3
        _ ≤ L * (L * (c * ‖x - y‖)) := by
            gcongr
            exact hx1.2
        _ = _ := by rw [← mul_assoc, hLK]
  exists_near ε hε := by
    have h1 : ContinuousAt (fun v : EuclideanSpace ℝ n => rot i (WithLp.ofLp v))
        (WithLp.toLp 2 (Pi.single i 1)) :=
      ContinuousAt.comp (g := rot i) (f := fun v : EuclideanSpace ℝ n => WithLp.ofLp v)
        (continuousAt_rot i) (PiLp.continuous_ofLp 2 _).continuousAt
    have h2 : ContinuousAt (fun v : EuclideanSpace ℝ n =>
        (Pi.single i 1 + WithLp.ofLp v : n → ℝ) ⬝ᵥ (Pi.single i 1 + WithLp.ofLp v))
        (WithLp.toLp 2 (Pi.single i 1)) := by
      have h3 : Continuous fun u : n → ℝ => (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) := by
        fun_prop
      exact (h3.comp (PiLp.continuous_ofLp 2 _)).continuousAt
    obtain ⟨δ₁, hδ₁, h3⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (ball_mem_nhds _ hε))
    obtain ⟨δ₂, hδ₂, h4⟩ := Metric.eventually_nhds_iff.1 (h2.eventually_ne (y := (0 : ℝ)) (by
      change (Pi.single i 1 + Pi.single i 1 : n → ℝ) ⬝ᵥ (Pi.single i 1 + Pi.single i 1) ≠ 0
      rw [two_dotProduct]
      norm_num))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g hg => ?_⟩
    have hgo := (mem_specialOrthogonalGroup_iff_transpose.1 g.2.1).1
    have h5 : dist (column i (g : Matrix n n ℝ)) (WithLp.toLp 2 (Pi.single i 1)) < min δ₁ δ₂ := by
      refine lt_of_le_of_lt ?_ hg
      rw [dist_sphereMap, dist_eq_norm]
      have h6 : column i ((1 : fixing S) : Matrix n n ℝ) = WithLp.toLp 2 (Pi.single i 1) :=
        congrArg (WithLp.toLp 2) (one_mulVec _)
      rw [h6]
      exact norm_sub_le_angle (norm_column g) (norm_toLp_single i)
    have h6 := h3 (h5.trans_le (min_le_left _ _))
    have h7 := h4 (h5.trans_le (min_le_right _ _))
    set u : n → ℝ := (g : Matrix n n ℝ) *ᵥ Pi.single i 1 with hu
    change rot i u ∈ ball (rot i (Pi.single i 1)) ε at h6
    change (Pi.single i 1 + u) ⬝ᵥ (Pi.single i 1 + u) ≠ 0 at h7
    have hu1 : u ⬝ᵥ u = 1 := by
      rw [← inner_toLp, hu, inner_toLp_mulVec hgo, inner_toLp, single_dotProduct_self]
    have hu2 : ∀ k ∈ S, u k = 0 := fun k hk => mulVec_apply_eq_zero hi g.2 hk
    have h8 := mul_mem (transpose_mem_fixing g.2) (rot_mem hi hu2 h7)
    refine ⟨(g : Matrix n n ℝ)ᵀ * rot i u, ⟨h8.1, ?_⟩, ?_⟩
    · rintro k (rfl | hk)
      · rw [← mulVec_mulVec, rot_mulVec hu1 h7, hu, mulVec_mulVec, hgo, one_mulVec]
      · exact h8.2 k hk
    · rw [← Matrix.mul_assoc, mul_transpose_of_mem g.2.1, Matrix.one_mul]
      rwa [rot_self, mem_ball, dist_eq_norm] at h6

/-! ### The volume -/

-- the topology of the matrices is here that of the Frobenius norm
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

omit [DecidableEq n] in
/-- The dimension of `coordSpace S` is the number of the indices outside of `S`. -/
theorem finrank_coordSpace (S : Set n) : finrank ℝ (coordSpace S) = Nat.card (Sᶜ : Set n) := by
  classical
  let e : coordSpace S ≃ₗ[ℝ] ((Sᶜ : Set n) → ℝ) :=
    { toFun := fun v k => v.1 k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨WithLp.toLp 2 fun k => if h : k ∈ S then 0 else f ⟨k, h⟩, fun k hk => by
        change (if h : k ∈ S then 0 else f ⟨k, h⟩) = 0
        rw [dite_eq_left hk]⟩
      left_inv := fun v => by
        refine Subtype.ext (PiLp.ext fun k => ?_)
        change (if h : k ∈ S then 0 else v.1 k) = v.1 k
        by_cases h : k ∈ S
        · rw [dite_eq_left h, v.2 k h]
        · rw [dite_eq_right h]
      right_inv := fun f => funext fun k => dite_eq_right k.2 }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **`vol(SO(m)) = 2^{(m-1)/2} vol(S^{m-1}) vol(SO(m-1))`** for the Frobenius norm, where
`SO(m) = fixing S` and `SO(m - 1) = fixing (insert i S)`, `m = k + 1`. -/
theorem vol_fixing [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] (hi : i ∉ S)
    (hj : ∃ j, j ∉ S ∧ j ≠ i) (hG : IsExpChart (fixing S) ι)
    (hH : IsExpChart (fixing (insert i S)) (ι.comp (l2Inr F₁ F₂)))
    (h : ∀ (x : F₁) (a b : n), a ≠ i → b ≠ i → ι (l2Inl F₁ F₂ x) a b = 0)
    (h' : ∀ x : F₁, (ι (l2Inl F₁ F₂ x))ᵀ = -ι (l2Inl F₁ F₂ x))
    [MeasurableSpace (fixing S)] [BorelSpace (fixing S)] [MeasurableSpace (fixing (insert i S))]
    [BorelSpace (fixing (insert i S))] {k l : ℕ} (hk : finrank ℝ F₁ = k) (hl : finrank ℝ F₂ = l)
    (hk0 : 0 < k) (hS : Nat.card (Sᶜ : Set n) = k + 1) :
    (vol (k + l) (fixing S)).real univ =
      √2 ^ k * ((k + 1) * omega (k + 1)) * (vol l (fixing (insert i S))).real univ := by
  have : Fact (finrank ℝ (coordSpace S) = k + 1) := ⟨(finrank_coordSpace S).trans hS⟩
  have h1 := (isCosetMap_sphere hi hj hG h h').vol_univ (isIsometricGroup_fixing S)
    (isIsometricGroup_fixing _) hG hH (fixing_anti (subset_insert i S)) (by simp) hk hl
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at h2
  have h3 : (vol k (UnitSphere (coordSpace S))).real univ = (k + 1) * omega (k + 1) :=
    UnitSphere.vol_real_univ _ hk0
  rw [measureReal_def] at h3 ⊢
  rw [measureReal_def, mul_assoc, mul_comm (_ * omega _), ← h3, ← h2, ← mul_assoc, ← mul_pow]
  simp

end Matrix
