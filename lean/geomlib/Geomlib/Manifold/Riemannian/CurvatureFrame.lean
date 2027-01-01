/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CurvatureArray
import Geomlib.Manifold.Riemannian.Rescale
import Geomlib.Manifold.Riemannian.TensorSymmetry

/-!
# The curvature tensor of a manifold with `Ric = 0` in an orthonormal frame

In an orthonormal basis `b` of a tangent space the tensors `R`, `∇R` and `∇²R` are arrays of
numbers. For `Ric = 0` they satisfy the hypotheses of `Geomlib.LinearAlgebra.CurvatureArray`.

## Main statements

* `isWeylArray_curvatureArray`: `R` in an orthonormal basis.
* `sum_nablaArray_trace`, `sum_nablaArray_div`: the traces and the divergence of `∇R` vanish.
* `normSq_curvatureArray`, `sum_normSq_nablaArray`: the norms `|R|²` and `|∇R|²`.
* `tensorInner_roughLaplacianAt_riemannAt`: `⟪ΔR, R⟫ = -(α₁ + 4 α₂)`.
* `jacobiAtₗ`, `nablaJacobiAtₗ`, `riemannAtₗ`: the Jacobi operator `R_v`, its derivative `∇_v R_v`
  and `R(·, a, ·, b)` as bilinear maps.
* `sum_jacobiAt_sq_eq`, `sum_nablaJacobiAt_sq_eq`: `|R_v|²` and `|∇_v R_v|²` in any orthonormal
  basis.
-/

open Set Filter Module Bundle CovariantDerivative CurvatureAlgebra
open scoped Manifold Topology ContDiff

noncomputable section

/-- `∑ B(bᵢ, bⱼ)²` is the same in two orthonormal bases. -/
theorem OrthonormalBasis.sum_sum_apply_sq_eq {V ι ι' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] [Fintype ι'] (s : OrthonormalBasis ι ℝ V)
    (b : OrthonormalBasis ι' ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, ∑ j, B (s i) (s j) ^ 2 = ∑ i, ∑ j, B (b i) (b j) ^ 2 := by
  have h1 : ∀ u, ∑ j, B u (s j) ^ 2 = ∑ j, B u (b j) ^ 2 := fun u => by
    have h := s.sum_apply_apply_eq b ((LinearMap.mul ℝ ℝ).compl₁₂ (B u) (B u))
    simpa [pow_two] using h
  have h2 : ∀ v, ∑ i, B (s i) v ^ 2 = ∑ i, B (b i) v ^ 2 := fun v => by
    have h := s.sum_apply_apply_eq b ((LinearMap.mul ℝ ℝ).compl₁₂ (B.flip v) (B.flip v))
    simpa [pow_two] using h
  calc ∑ i, ∑ j, B (s i) (s j) ^ 2 = ∑ i, ∑ j, B (s i) (b j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => h1 _
    _ = ∑ j, ∑ i, B (s i) (b j) ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, B (b i) (b j) ^ 2 := Finset.sum_congr rfl fun j _ => h2 _
    _ = _ := Finset.sum_comm

/-- A sum over the functions on `Fin (k + 1)`, split at the first value. -/
private theorem sum_cons {k : ℕ} {ι : Type*} [Fintype ι] (G : (Fin (k + 1) → ι) → ℝ) :
    ∑ f, G f = ∑ a, ∑ f, G (Fin.cons a f) :=
  (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => ι) G).symm.trans (Fintype.sum_prod_type _)

/-- The sum over the four-index families as an iterated sum. -/
theorem CurvatureAlgebra.sum_four {ι : Type*} [Fintype ι] (G : (Fin 4 → ι) → ℝ) :
    ∑ f, G f = ∑ a, ∑ b, ∑ c, ∑ d, G ![a, b, c, d] := by
  simp only [sum_cons, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg G ?_
  funext i
  fin_cases i <;> rfl

private theorem sum_five {ι : Type*} [Fintype ι] (G : (Fin 5 → ι) → ℝ) :
    ∑ f, G f = ∑ m, ∑ a, ∑ b, ∑ c, ∑ d, G ![m, a, b, c, d] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_four]
  rfl

/-- A family of vectors with four indices from a basis. -/
theorem CurvatureAlgebra.comp_four {ι V : Type*} (b : ι → V) (f : Fin 4 → ι) :
    (fun i => b (f i)) = ![b (f 0), b (f 1), b (f 2), b (f 3)] := by
  funext i
  fin_cases i <;> rfl

private theorem comp_five {ι V : Type*} (b : ι → V) (f : Fin 5 → ι) :
    (fun i => b (f i)) = ![b (f 0), b (f 1), b (f 2), b (f 3), b (f 4)] := by
  funext i
  fin_cases i <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {x : M} {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x))

/-- The curvature tensor in an orthonormal basis. -/
def curvatureArray (i j k l : Fin d) : ℝ := riemannAt I x ![b i, b j, b k, b l]

/-- The covariant derivative of the curvature tensor in an orthonormal basis. -/
def nablaArray (m i j k l : Fin d) : ℝ :=
  nablaAt I (riemannAt I) x ![b m, b i, b j, b k, b l]

/-- The second covariant derivative of the curvature tensor in an orthonormal basis. -/
def nablaTwoArray (n p i j k l : Fin d) : ℝ :=
  nablaAt I (nablaAt I (riemannAt I)) x ![b n, b p, b i, b j, b k, b l]

/-! ### The norms -/

section norm

theorem normSq_curvatureArray : normSq (curvatureArray b) = riemannNorm I x ^ 2 := by
  rw [riemannNorm_sq]
  refine Eq.trans ?_ (tensorInner_eq_sum (S := isSmoothTensor_riemannAt.toMultilinearMap x)
    (T := isSmoothTensor_riemannAt.toMultilinearMap x) b).symm
  rw [sum_four]
  simp only [comp_four, normSq, curvatureArray, pow_two]
  rfl

variable [T2Space M] in
theorem sum_normSq_nablaArray : ∑ m, normSq (nablaArray b m) = nablaRiemannNorm I x ^ 2 := by
  rw [nablaRiemannNorm_sq]
  refine Eq.trans ?_ (tensorInner_eq_sum
    (S := isSmoothTensor_riemannAt.nablaAt.toMultilinearMap x)
    (T := isSmoothTensor_riemannAt.nablaAt.toMultilinearMap x) b).symm
  rw [sum_five]
  simp only [comp_five, normSq, nablaArray, pow_two]
  rfl

end norm

/-! ### The symmetries -/

section symmetry

variable [T2Space M]

omit [T2Space M] in
private theorem isTraceFree_riemannAt (hRic : RicciFlat I M) :
    IsTraceFree I (M := M) (riemannAt I) 0 2 := by
  intro x d b f
  have h1 : ∀ i, (fun l => b (Function.update (Function.update f 0 i) 2 i l)) =
      ![b i, b (f 1), b i, b (f 3)] := fun i => by
    funext l
    fin_cases l <;> rfl
  have h2 := hRic x (b (f 1)) (b (f 3))
  rw [ricciAt_eq_trace, LinearMap.trace_eq_sum_inner _ b] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1]
  exact real_inner_comm _ _

omit [T2Space M] in
/-- **The curvature tensor of a manifold with `Ric = 0`** in an orthonormal basis. -/
theorem isWeylArray_curvatureArray (hRic : RicciFlat I M) : IsWeylArray (curvatureArray b) where
  swap i j k l := riemannAt_swap_left ..
  pair i j k l := riemannAt_pair_symm ..
  bianchi i j k l := riemannAt_first_bianchi ..
  ricci j l := by
    have h1 := isTraceFree_riemannAt hRic x d b ![j, j, j, l]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (riemannAt I x) ?_) h1
    funext s
    fin_cases s <;> rfl

/-- `∇R` is antisymmetric in the first pair of places of `R`. -/
theorem nablaAt_riemannAt_swap_left (x : M) (m u v w z : TangentSpace I x) :
    nablaAt I (riemannAt I) x ![m, v, u, w, z] = -nablaAt I (riemannAt I) x ![m, u, v, w, z] := by
  have h := (isSmoothTensor_riemannAt (I := I) (M := M)).sum_nablaAt_perm_eq_zero ![1, 1]
    ![1, Equiv.swap 0 1] (fun x a => ?_) x m ![u, v, w, z]
  · have h1 : ![u, v, w, z] ∘ Equiv.swap (0 : Fin 4) 1 = ![v, u, w, z] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, h1] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  · have h1 : a = ![a 0, a 1, a 2, a 3] := by
      funext i
      fin_cases i <;> rfl
    have h2 : a ∘ Equiv.swap (0 : Fin 4) 1 = ![a 1, a 0, a 2, a 3] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, h2]
    rw [riemannAt_swap_left x (a 0) (a 1), ← h1, add_neg_cancel]

/-- `∇R` is symmetric for the exchange of the two pairs of places of `R`. -/
theorem nablaAt_riemannAt_pair_symm (x : M) (m u v w z : TangentSpace I x) :
    nablaAt I (riemannAt I) x ![m, w, z, u, v] = nablaAt I (riemannAt I) x ![m, u, v, w, z] := by
  have h := (isSmoothTensor_riemannAt (I := I) (M := M)).sum_nablaAt_perm_eq_zero ![1, -1]
    ![1, ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩] (fun x a => ?_) x m ![u, v, w, z]
  · have h1 : ![u, v, w, z] ∘ (![2, 3, 0, 1] : Fin 4 → Fin 4) = ![w, z, u, v] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, Equiv.coe_fn_mk, h1, neg_mul] at h
    exact (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h)).symm
  · have h1 : a = ![a 0, a 1, a 2, a 3] := by
      funext i
      fin_cases i <;> rfl
    have h2 : a ∘ (![2, 3, 0, 1] : Fin 4 → Fin 4) = ![a 2, a 3, a 0, a 1] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, Equiv.coe_fn_mk, h2, neg_mul]
    rw [riemannAt_pair_symm x (a 0) (a 1), ← h1, add_neg_cancel]

theorem nablaArray_swap (m i j k l : Fin d) : nablaArray b m j i k l = -nablaArray b m i j k l :=
  nablaAt_riemannAt_swap_left ..

theorem nablaArray_pair (m i j k l : Fin d) : nablaArray b m k l i j = nablaArray b m i j k l :=
  nablaAt_riemannAt_pair_symm ..

/-- The second identity of Bianchi. -/
theorem nablaArray_bianchi (m i j k l : Fin d) :
    nablaArray b m i j k l + nablaArray b i j m k l + nablaArray b j m i k l = 0 :=
  nablaAt_second_bianchi ..

/-- **The traces of `∇R`** are the components of `∇ Ric = 0`. -/
theorem sum_nablaArray_trace (hRic : RicciFlat I M) (m j l : Fin d) :
    ∑ i, nablaArray b m i j i l = 0 := by
  have h1 := (isTraceFree_riemannAt hRic).nablaAt isSmoothTensor_riemannAt (by decide) x d b
    ![m, j, j, j, l]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (nablaAt I (riemannAt I) x) ?_) h1
  funext s
  fin_cases s <;> rfl

/-- **The divergence of `R`** vanishes, by the second identity of Bianchi. -/
theorem sum_nablaArray_div (hRic : RicciFlat I M) (j k l : Fin d) :
    ∑ m, nablaArray b m m j k l = 0 := by
  have h1 : ∀ m, nablaArray b m m j k l = -(-nablaArray b k m l m j + nablaArray b l m k m j) := by
    intro m
    have h2 := nablaArray_bianchi b m k l m j
    rw [nablaArray_swap b k m l, nablaArray_pair b m m j k l] at h2
    linarith
  simp only [h1, Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_nablaArray_trace b hRic]
  simp

private theorem isTraceFree_nabla (hRic : RicciFlat I M) :
    IsTraceFree I (M := M) (nablaAt I (riemannAt I)) 0 1 := by
  intro x d b f
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (nablaAt I (riemannAt I) x) ?_)
    (sum_nablaArray_div b hRic (f 2) (f 3) (f 4))
  funext s
  fin_cases s <;> rfl

/-! ### The second covariant derivative -/

/-- `∇²R` is antisymmetric in the first pair of places of `R`. -/
theorem nablaTwoArray_swap (n p i j k l : Fin d) :
    nablaTwoArray b n p j i k l = -nablaTwoArray b n p i j k l := by
  have h := (isSmoothTensor_riemannAt (I := I) (M := M)).nablaAt.sum_nablaAt_perm_eq_zero ![1, 1]
    ![1, Equiv.swap 1 2] (fun x a => ?_) x (b n) ![b p, b i, b j, b k, b l]
  · have h1 : ![b p, b i, b j, b k, b l] ∘ Equiv.swap (1 : Fin 5) 2 =
        ![b p, b j, b i, b k, b l] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, h1] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  · have h1 : a = ![a 0, a 1, a 2, a 3, a 4] := by
      funext i
      fin_cases i <;> rfl
    have h2 : a ∘ Equiv.swap (1 : Fin 5) 2 = ![a 0, a 2, a 1, a 3, a 4] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, h2]
    rw [nablaAt_riemannAt_swap_left x (a 0) (a 1) (a 2), ← h1, add_neg_cancel]

/-- The second identity of Bianchi for `∇²R`. -/
theorem nablaTwoArray_bianchi (n p i j k l : Fin d) :
    nablaTwoArray b n p i j k l + nablaTwoArray b n i j p k l + nablaTwoArray b n j p i k l =
      0 := by
  have h := (isSmoothTensor_riemannAt (I := I) (M := M)).nablaAt.sum_nablaAt_perm_eq_zero
    ![1, 1, 1]
    ![1, ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩,
      ⟨![2, 0, 1, 3, 4], ![1, 2, 0, 3, 4], by decide, by decide⟩] (fun x a => ?_) x (b n)
    ![b p, b i, b j, b k, b l]
  · have h1 : ![b p, b i, b j, b k, b l] ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5) =
        ![b i, b j, b p, b k, b l] := by
      funext i
      fin_cases i <;> rfl
    have h2 : ![b p, b i, b j, b k, b l] ∘ (![2, 0, 1, 3, 4] : Fin 5 → Fin 5) =
        ![b j, b p, b i, b k, b l] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, Equiv.Perm.coe_one, Function.comp_id, Equiv.coe_fn_mk, h1, h2] at h
    exact h
  · have h1 : a = ![a 0, a 1, a 2, a 3, a 4] := by
      funext i
      fin_cases i <;> rfl
    have h2 : a ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5) = ![a 1, a 2, a 0, a 3, a 4] := by
      funext i
      fin_cases i <;> rfl
    have h3 : a ∘ (![2, 0, 1, 3, 4] : Fin 5 → Fin 5) = ![a 2, a 0, a 1, a 3, a 4] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, Equiv.Perm.coe_one, Function.comp_id, Equiv.coe_fn_mk, h2, h3]
    conv_lhs => enter [1, 1]; rw [h1]
    exact nablaAt_second_bianchi x (a 0) (a 1) (a 2) (a 3) (a 4)

private theorem sum_nablaTwoArray_div (hRic : RicciFlat I M) (n j k l : Fin d) :
    ∑ p, nablaTwoArray b n p p j k l = 0 := by
  have h1 := (isTraceFree_nabla hRic).nablaAt isSmoothTensor_riemannAt.nablaAt (by decide) x d b
    ![n, n, n, j, k, l]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (nablaAt I (nablaAt I
    (riemannAt I)) x) ?_) h1
  funext s
  fin_cases s <;> rfl

private theorem nablaTwoArray_comm (n p i j k l : Fin d) :
    nablaTwoArray b n p i j k l - nablaTwoArray b p n i j k l =
      -∑ q, (curvatureArray b n p q i * curvatureArray b q j k l +
        curvatureArray b n p q j * curvatureArray b i q k l +
        curvatureArray b n p q k * curvatureArray b i j q l +
        curvatureArray b n p q l * curvatureArray b i j k q) := by
  have h := nablaAt_nablaAt_sub_swap (isSmoothTensor_riemannAt (I := I) (M := M)) x (b n) (b p)
    ![b i, b j, b k, b l]
  refine h.trans (congrArg _ ?_)
  have h1 : ∀ s : Fin d, curvatureAt I x (b n) (b p) (b s) =
      ∑ q, curvatureArray b n p q s • b q := by
    intro s
    conv_lhs => rw [← b.sum_repr (curvatureAt I x (b n) (b p) (b s))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [b.repr_apply_apply, real_inner_comm]
    rfl
  have h2 : ∀ (s : Fin 4) (r : Fin d), riemannAt I x (Function.update ![b i, b j, b k, b l] s
      (curvatureAt I x (b n) (b p) (b r))) = ∑ q, curvatureArray b n p q r *
        riemannAt I x (Function.update ![b i, b j, b k, b l] s (b q)) := by
    intro s r
    rw [h1]
    refine ((isSmoothTensor_riemannAt.toMultilinearMap x).map_update_sum _ s _ _).trans ?_
    exact Finset.sum_congr rfl fun q _ => isSmoothTensor_riemannAt.map_update_smul x _ s _ _
  have h3 : ∀ u, Function.update ![b i, b j, b k, b l] 0 u = ![u, b j, b k, b l] := fun u => by
    funext s
    fin_cases s <;> rfl
  have h4 : ∀ u, Function.update ![b i, b j, b k, b l] 1 u = ![b i, u, b k, b l] := fun u => by
    funext s
    fin_cases s <;> rfl
  have h5 : ∀ u, Function.update ![b i, b j, b k, b l] 2 u = ![b i, b j, u, b l] := fun u => by
    funext s
    fin_cases s <;> rfl
  have h6 : ∀ u, Function.update ![b i, b j, b k, b l] 3 u = ![b i, b j, b k, u] := fun u => by
    funext s
    fin_cases s <;> rfl
  rw [Fin.sum_univ_four]
  simp only [Finset.sum_add_distrib]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ((h2 0 i).trans ?_) ((h2 1 j).trans ?_))
    ((h2 2 k).trans ?_)) ((h2 3 l).trans ?_)
  · simp only [h3, curvatureArray]
  · simp only [h4, curvatureArray]
  · simp only [h5, curvatureArray]
  · simp only [h6, curvatureArray]

/-- The Laplacian of a tensor in any orthonormal basis. -/
theorem roughLaplacianAt_eq_sum {k : ℕ} {T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}
    (hT : IsSmoothTensor T) (a : Fin k → TangentSpace I x) :
    roughLaplacianAt I T x a =
      ∑ i, nablaAt I (nablaAt I T) x (Fin.cons (b i) (Fin.cons (b i) a)) := by
  let N := hT.nablaAt.nablaAt.toMultilinearMap x
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => (N.curryLeft u).curryLeft v a)
      (fun u u' v => by simp) (fun c u v => by simp) (fun u v v' => by simp) (fun c u v => by simp)
  exact (stdOrthonormalBasis ℝ (TangentSpace I x)).sum_apply_apply_eq b B

/-- **`⟪ΔR, R⟫` for `Ric = 0`** is a cubic polynomial in the components of `R`. -/
theorem tensorInner_roughLaplacianAt_riemannAt (hRic : RicciFlat I M) :
    tensorInner I x (roughLaplacianAt I (riemannAt I) x) (riemannAt I x) =
      -(alpha₁ (curvatureArray b) + 4 * alpha₂ (curvatureArray b)) := by
  classical
  rw [← (isWeylArray_curvatureArray b hRic).laplace_eq (D := nablaTwoArray b)
    (nablaTwoArray_swap b) (nablaTwoArray_bianchi b) (sum_nablaTwoArray_div b hRic)
    (nablaTwoArray_comm b)]
  let N := (isSmoothTensor_riemannAt (I := I) (M := M)).nablaAt.nablaAt.toMultilinearMap x
  let S : (Fin 4 → TangentSpace I x) →ₘₗ[ℝ] ℝ := ∑ i, (N.curryLeft (b i)).curryLeft (b i)
  have hS : ∀ a, roughLaplacianAt I (riemannAt I) x a = S a := fun a => by
    rw [roughLaplacianAt_eq_sum b isSmoothTensor_riemannAt, _root_.sum_apply]
    rfl
  have h1 : roughLaplacianAt I (riemannAt I) x = S := funext hS
  rw [h1]
  refine (tensorInner_eq_sum (S := S) (T := isSmoothTensor_riemannAt.toMultilinearMap x) b).trans
    ?_
  rw [sum_four]
  simp only [comp_four, ← hS, roughLaplacianAt_eq_sum b isSmoothTensor_riemannAt,
    Finset.sum_mul]
  have h2 : ∀ G : Fin d → Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, G p i j k l = ∑ p, ∑ i, ∑ j, ∑ k, ∑ l, G p i j k l := fun G => by
    simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l p => G p _ _ _ l)]
    simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k p => ∑ l, G p _ _ k l)]
    simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j p => ∑ k, ∑ l, G p _ j k l)]
    exact Finset.sum_comm
  exact h2 fun p i j k l => nablaTwoArray b p p i j k l * curvatureArray b i j k l

end symmetry

/-! ### Jacobi operators as bilinear maps -/

section jacobi

/-- A multilinear map as a bilinear map in the places `p` and `q`. -/
def MultilinearMap.pairₗ {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (F : (Fin k → V) →ₘₗ[ℝ] ℝ) (p q : Fin k) (hpq : p ≠ q) (a : Fin k → V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w => F (Function.update (Function.update a p u) q w))
    (fun u u' w => by
      simp only [fun u => Function.update_comm (β := fun _ => V) hpq u w a]
      exact F.map_update_add _ _ _ _)
    (fun c u w => by
      simp only [fun u => Function.update_comm (β := fun _ => V) hpq u w a]
      exact F.map_update_smul _ _ _ _)
    (fun _ _ _ => F.map_update_add _ _ _ _) (fun _ _ _ => F.map_update_smul _ _ _ _)

/-- The places `1` and `3` of a family of four vectors. -/
theorem CurvatureAlgebra.update_one_three {V : Type*} (a c u w : V) :
    Function.update (Function.update ![a, a, c, a] 1 u) 3 w = ![a, u, c, w] := by
  funext i; fin_cases i <;> rfl

/-- The places `0` and `2` of a family of four vectors. -/
theorem CurvatureAlgebra.update_zero_two {V : Type*} (a c u w : V) :
    Function.update (Function.update ![a, a, a, c] 0 u) 2 w = ![u, a, w, c] := by
  funext i; fin_cases i <;> rfl

private theorem upd24 {V : Type*} (a u w : V) :
    Function.update (Function.update ![a, a, a, a, a] 2 u) 4 w = ![a, a, u, a, w] := by
  funext i; fin_cases i <;> rfl

/-- The Jacobi operator `R_v` as a bilinear map. -/
def jacobiAtₗ (v : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (isSmoothTensor_riemannAt.toMultilinearMap x).pairₗ 1 3 (by decide) ![v, v, v, v]

theorem jacobiAtₗ_apply (v a c : TangentSpace I x) : jacobiAtₗ v a c = jacobiAt I x v a c :=
  congrArg (riemannAt I x) (update_one_three v v a c)

/-- `R(·, a, ·, c)` as a bilinear map. -/
def riemannAtₗ (a c : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (isSmoothTensor_riemannAt.toMultilinearMap x).pairₗ 0 2 (by decide) ![a, a, a, c]

theorem riemannAtₗ_apply (a c u w : TangentSpace I x) :
    riemannAtₗ a c u w = riemannAt I x ![u, a, w, c] :=
  congrArg (riemannAt I x) (update_zero_two a c u w)

variable [T2Space M] in
/-- `∇_v R_v` as a bilinear map. -/
def nablaJacobiAtₗ (v : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (isSmoothTensor_riemannAt.nablaAt.toMultilinearMap x).pairₗ 2 4 (by decide) ![v, v, v, v, v]

variable [T2Space M] in
theorem nablaJacobiAtₗ_apply (v a c : TangentSpace I x) :
    nablaJacobiAtₗ v a c = nablaJacobiAt I x v a c :=
  congrArg (nablaAt I (riemannAt I) x) (upd24 v a c)

/-- `R(u, a, w, c)` for `u = ∑ uᵢ bᵢ` and `w = ∑ wᵢ bᵢ`. -/
theorem riemannAt_sum_smul (a c : TangentSpace I x) (u w : Fin d → ℝ) :
    riemannAt I x ![∑ i, u i • b i, a, ∑ j, w j • b j, c] =
      ∑ i, ∑ j, riemannAt I x ![b i, a, b j, c] * u i * w j := by
  rw [← riemannAtₗ_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, riemannAtₗ_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `|R_v|²` is the same in two orthonormal bases. -/
theorem sum_jacobiAt_sq_eq {d' : ℕ} (b' : OrthonormalBasis (Fin d') ℝ (TangentSpace I x))
    (v : TangentSpace I x) : ∑ i, ∑ j, jacobiAt I x v (b i) (b j) ^ 2 =
      ∑ i, ∑ j, jacobiAt I x v (b' i) (b' j) ^ 2 :=
  by simpa only [jacobiAtₗ_apply] using b.sum_sum_apply_sq_eq b' (jacobiAtₗ v)

variable [T2Space M] in
/-- `|∇_v R_v|²` is the same in two orthonormal bases. -/
theorem sum_nablaJacobiAt_sq_eq {d' : ℕ} (b' : OrthonormalBasis (Fin d') ℝ (TangentSpace I x))
    (v : TangentSpace I x) : ∑ i, ∑ j, nablaJacobiAt I x v (b i) (b j) ^ 2 =
      ∑ i, ∑ j, nablaJacobiAt I x v (b' i) (b' j) ^ 2 :=
  by simpa only [nablaJacobiAtₗ_apply] using b.sum_sum_apply_sq_eq b' (nablaJacobiAtₗ v)

end jacobi

/-! ### Bases that are adapted to vectors -/

section adapted

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- A unit vector is the first vector of an orthonormal basis. -/
theorem exists_orthonormalBasis_zero_eq {n : ℕ} [NeZero n] (hd : finrank ℝ E = n)
    {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x), b 0 = v := by
  have h : Orthonormal ℝ (({0} : Set (Fin n)).domRestrict fun _ => v) :=
    ⟨fun _ => hv, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    ((show finrank ℝ (TangentSpace I x) = n from hd).trans (Fintype.card_fin _).symm)
  exact ⟨b, hb 0 rfl⟩

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- Two vectors `u`, `v` lie in the span of the first two vectors of an orthonormal basis, and
`u` is a multiple of the first one. -/
theorem exists_orthonormalBasis_pair {m : ℕ} (hd : finrank ℝ E = m + 2)
    (u v : TangentSpace I x) :
    ∃ (b : OrthonormalBasis (Fin (m + 2)) ℝ (TangentSpace I x)) (α β γ : ℝ),
      u = α • b 0 ∧ v = β • b 0 + γ • b 1 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let f : Fin (m + 2) → TangentSpace I x := Fin.cons u (Fin.cons v fun _ => 0)
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ)
    ((show finrank ℝ (TangentSpace I x) = m + 2 from hd).trans (Fintype.card_fin _).symm) f
  refine ⟨b, inner ℝ (b 0) u, inner ℝ (b 0) v, inner ℝ (b 1) v, ?_, ?_⟩
  · conv_lhs => rw [← b.sum_repr u]
    rw [Fin.sum_univ_succ]
    simp only [b.repr_apply_apply]
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
    rw [show inner ℝ (b i.succ) u = 0 from
      InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ f (i := 0) (Fin.succ_pos i),
      zero_smul]
  · conv_lhs => rw [← b.sum_repr v]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [b.repr_apply_apply]
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · rfl
    rw [show inner ℝ (b i.succ.succ) v = 0 from
      InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ f (i := 1)
        (by simp [Fin.lt_def]), zero_smul]

/-- The sectional curvatures are the components `R 0 1 0 1` in an adapted basis. -/
theorem riemannAt_eq_mul_curvatureArray {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 2)) ℝ (TangentSpace I x)) (α β γ : ℝ) :
    riemannAt I x ![α • b 0, β • b 0 + γ • b 1, α • b 0, β • b 0 + γ • b 1] =
        (‖α • b 0‖ ^ 2 * ‖β • b 0 + γ • b 1‖ ^ 2 -
          inner ℝ (α • b 0) (β • b 0 + γ • b 1) ^ 2) * curvatureArray b 0 1 0 1 := by
  have h01 : inner ℝ (b 0) (b 1) = (0 : ℝ) := b.orthonormal.2 (by simp)
  have h00 : ∀ i, inner ℝ (b i) (b i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  have h2 : ‖α • b 0‖ ^ 2 * ‖β • b 0 + γ • b 1‖ ^ 2 -
      inner ℝ (α • b 0) (β • b 0 + γ • b 1) ^ 2 = α ^ 2 * γ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h00,
      h01, real_inner_comm (b 0) (b 1)]
    ring
  have z1 : ∀ w, jacobiAt I x (b 0) (b 0) w = 0 := fun w => by
    have := riemannAt_swap_left (I := I) x (b 0) (b 0) (b 0) w
    rw [jacobiAt]
    linarith
  have z2 : ∀ w, jacobiAt I x (b 0) w (b 0) = 0 := fun w => by
    have := riemannAt_swap_right (I := I) x (b 0) w (b 0) (b 0)
    rw [jacobiAt]
    linarith
  have e1 : ∀ v : TangentSpace I x, riemannAt I x ![α • b 0, v, α • b 0, v] =
      α ^ 2 * jacobiAtₗ (b 0) v v := fun v => by
    rw [← riemannAtₗ_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [riemannAtₗ_apply, jacobiAtₗ_apply, jacobiAt]
    ring
  rw [h2, e1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    jacobiAtₗ_apply, z1, z2]
  rw [curvatureArray, jacobiAt]
  ring

end adapted

end
