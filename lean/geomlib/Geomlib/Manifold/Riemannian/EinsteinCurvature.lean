/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.JacobiMean
import Geomlib.Manifold.Riemannian.CurvatureFrame
import Geomlib.Manifold.Riemannian.Geodesic

/-!
# The curvature tensor of an Einstein manifold

Let `Ric = (n - 1) κ g` in the dimension `n`. The tensor `W = R - κ (g ∧ g) / 2` is trace-free, and
`∇W = ∇R`, so `W` in an orthonormal basis satisfies the hypotheses of
`Geomlib.LinearAlgebra.CurvatureArray`. For `κ = 0` this is
`Geomlib.Manifold.Riemannian.CurvatureFrame`.

## Main definitions

* `constCurvatureAt I κ`: the curvature tensor of a space of constant curvature `κ`.
* `traceFreeAt I κ`, `weylArray b κ`: the tensor `W`, and `W` in an orthonormal basis.
* `traceFreeNormSq I κ x`, `traceFreeJacobiSq I κ x v`: `|W|²` and `|W_v|²`, `W_v = W(v, ·, v, ·)`.

## Main statements

* `isWeylArray_weylArray`: `W` in an orthonormal basis.
* `sum_nablaArray_trace_of_einstein`, `sum_nablaArray_div_of_einstein`: the traces and the
  divergence of `∇R` vanish.
* `tensorInner_roughLaplacianAt_riemannAt_of_einstein`:
  `⟪ΔR, R⟫ = 2 (n - 1) κ |W|² - (α₁(W) + 4 α₂(W))`.
* `average_traceFreeJacobiSq`, `traceFreeJacobiSq_le`, `sum_nablaJacobiAt_sq_le_of_einstein`: the
  mean and the maximum of `|W_v|²`, and the maximum of `|∇_v R_v|²`.
* `riemannAt_eq_of_traceFreeNormSq`: for `W = 0` the curvature is constant.
-/

open Set Filter Module Bundle CovariantDerivative CurvatureAlgebra
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The curvature tensor of a space of constant curvature `κ`. -/
def constCurvatureAt (κ : ℝ) (x : M) (a : Fin 4 → TangentSpace I x) : ℝ :=
  κ * (inner ℝ (a 0) (a 2) * inner ℝ (a 1) (a 3) - inner ℝ (a 0) (a 3) * inner ℝ (a 1) (a 2))

variable {I} {κ : ℝ}
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
/-- The curvature tensor of a space of constant curvature is a smooth tensor. -/
theorem isSmoothTensor_constCurvatureAt :
    IsSmoothTensor (I := I) (constCurvatureAt I (M := M) κ) where
  map_update_add x a i u v := by
    fin_cases i <;> simp [constCurvatureAt, inner_add_left, inner_add_right, Function.update] <;>
      ring
  map_update_smul x a i c u := by
    fin_cases i <;> simp [constCurvatureAt, inner_smul_left, inner_smul_right, Function.update] <;>
      ring
  contMDiff A hA x := by
    have h : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (inner ℝ (A i y) (A j y) : ℝ)) x :=
      fun i j => contMDiffAt_inner_tangent (hA i x) (hA j x)
    exact contMDiffAt_const.mul (((h 0 2).mul (h 1 3)).sub ((h 0 3).mul (h 1 2)))

variable [T2Space M]

/-- The curvature tensor of a space of constant curvature is parallel. -/
theorem nablaAt_constCurvatureAt (x : M) (a : Fin 5 → TangentSpace I x) :
    nablaAt I (constCurvatureAt I κ) x a = 0 := by
  choose A hA hAa using fun i : Fin 4 => exists_contMDiff_apply_eq x (a i.succ)
  rw [isSmoothTensor_constCurvatureAt.nablaAt_apply (A := A) (fun i => hA i x) hAa]
  have h : ∀ i j, MDiffAt (fun y => (inner ℝ (A i y) (A j y) : ℝ)) x := fun i j =>
    (contMDiffAt_inner_tangent (hA i x) (hA j x)).mdifferentiableAt (by simp)
  have h1 := fun i j =>
    mvfderiv_inner_tangent (mdiffAt_vectorField (hA i x)) (mdiffAt_vectorField (hA j x)) (a 0)
  have h2 : ∀ i j k l, MDiffAt (fun y => (inner ℝ (A i y) (A j y) * inner ℝ (A k y) (A l y) : ℝ))
    x := fun i j k l => (h i j).mul (h k l)
  have h3 : MDiffAt (fun y => (inner ℝ (A 0 y) (A 2 y) * inner ℝ (A 1 y) (A 3 y) -
    inner ℝ (A 0 y) (A 3 y) * inner ℝ (A 1 y) (A 2 y) : ℝ)) x := (h2 0 2 1 3).sub (h2 0 3 1 2)
  simp only [constCurvatureAt]
  rw [mvfderiv_fun_mul mdifferentiableAt_const h3,
    mvfderiv_fun_sub (h2 0 2 1 3) (h2 0 3 1 2), mvfderiv_fun_mul (h 0 2) (h 1 3),
    mvfderiv_fun_mul (h 0 3) (h 1 2), mvfderiv_const]
  simp only [Fin.sum_univ_four]
  simp [Function.update, h1]
  ring

section sub

variable {k : ℕ} {S T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}

omit [T2Space M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem IsSmoothTensor.sub (hS : IsSmoothTensor S) (hT : IsSmoothTensor T) :
    IsSmoothTensor fun x a => S x a - T x a where
  map_update_add x a i u v := by
    rw [hS.map_update_add, hT.map_update_add]
    ring
  map_update_smul x a i c u := by
    rw [hS.map_update_smul, hT.map_update_smul]
    ring
  contMDiff A hA := (hS.contMDiff A hA).sub (hT.contMDiff A hA)

theorem IsSmoothTensor.nablaAt_sub (hS : IsSmoothTensor S) (hT : IsSmoothTensor T) (x : M)
    (a : Fin (k + 1) → TangentSpace I x) :
    _root_.nablaAt I (fun x a => S x a - T x a) x a =
      _root_.nablaAt I S x a - _root_.nablaAt I T x a := by
  choose A hA hAa using fun i : Fin k => exists_contMDiff_apply_eq x (a i.succ)
  rw [(hS.sub hT).nablaAt_apply (A := A) (fun i => hA i x) hAa,
    hS.nablaAt_apply (A := A) (fun i => hA i x) hAa,
    hT.nablaAt_apply (A := A) (fun i => hA i x) hAa, Finset.sum_sub_distrib,
    mvfderiv_fun_sub ((hS.contMDiff A hA x).mdifferentiableAt (by simp))
      ((hT.contMDiff A hA x).mdifferentiableAt (by simp))]
  rw [_root_.sub_apply]
  ring

end sub

variable {x : M} {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x))

/-- The trace-free part of the curvature tensor of an Einstein metric with `Ric = (d - 1) κ g`, in
an orthonormal basis: `R - κ (δ δ - δ δ)`. -/
def weylArray (κ : ℝ) (i j k l : Fin d) : ℝ :=
  curvatureArray b i j k l - κ * (δ i k * δ j l - δ i l * δ j k)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [T2Space M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem inner_basis (i j : Fin d) : (inner ℝ (b i) (b j) : ℝ) = δ i j :=
  orthonormal_iff_ite.1 b.orthonormal i j

omit [T2Space M] in
/-- The trace of the curvature tensor is the Ricci tensor. -/
theorem sum_curvatureArray_trace (j l : Fin d) :
    ∑ i, curvatureArray b i j i l = ricciAt I x (b j) (b l) := by
  rw [ricciAt_eq_trace, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

variable (I) in
omit [T2Space M] in
/-- The trace-free part of the curvature tensor of an Einstein metric with `Ric = (n - 1) κ g`. -/
def traceFreeAt (κ : ℝ) (x : M) (a : Fin 4 → TangentSpace I x) : ℝ :=
  riemannAt I x a - constCurvatureAt I κ x a

omit [T2Space M] in
theorem weylArray_eq (i j k l : Fin d) : weylArray b κ i j k l =
    riemannAt I x ![b i, b j, b k, b l] - constCurvatureAt I κ x ![b i, b j, b k, b l] := by
  simp only [weylArray, curvatureArray, constCurvatureAt, Matrix.cons_val, inner_basis]

omit [T2Space M] in
/-- **The trace-free part of the curvature** in an orthonormal basis. -/
theorem isWeylArray_weylArray (hRic : ∀ u v : TangentSpace I x,
    ricciAt I x u v = (d - 1) * κ * inner ℝ u v) : IsWeylArray (weylArray b κ) where
  swap i j k l := by
    have := riemannAt_swap_left (I := I) x (b i) (b j) (b k) (b l)
    simp only [weylArray, curvatureArray]
    rw [this]
    ring
  pair i j k l := by
    have := riemannAt_pair_symm (I := I) x (b i) (b j) (b k) (b l)
    simp only [weylArray, curvatureArray]
    rw [this, delta_comm k i, delta_comm l j, delta_comm k j, delta_comm l i]
    ring
  bianchi i j k l := by
    have := riemannAt_first_bianchi (I := I) x (b i) (b j) (b k) (b l)
    simp only [weylArray, curvatureArray]
    rw [delta_comm j i, delta_comm k i, delta_comm k j]
    linear_combination this
  ricci j l := by
    have h1 : ∑ i : Fin d, δ i i * δ j l = d * δ j l := by simp
    have h2 : ∑ i : Fin d, δ i l * δ j i = δ j l := sum_delta_mul (fun i => δ j i) l
    simp only [weylArray, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_curvatureArray_trace, hRic,
      inner_basis, h1, h2]
    ring

omit [T2Space M] in
/-- `|W|² = |R|² - 2 d (d - 1) κ²`. -/
theorem normSq_weylArray (hRic : ∀ u v : TangentSpace I x,
    ricciAt I x u v = (d - 1) * κ * inner ℝ u v) :
    normSq (weylArray b κ) = riemannNorm I x ^ 2 - 2 * d * (d - 1) * κ ^ 2 := by
  have hW := isWeylArray_weylArray b hRic
  have h1 := sum_mul_kn (weylArray b κ) delta hW.swap (fun a b c d => hW.swap_right a b c d)
  simp only [hW.ricci, zero_mul, Finset.sum_const_zero, mul_zero] at h1
  have h2 := sum_kn_sq (ι := Fin d) delta
  have h3 : ∑ a : Fin d, ∑ b, δ a b ^ 2 = d := by simp [delta]
  rw [h3, sum_delta_self, Fintype.card_fin] at h2
  have h4 : ∀ i j k l, curvatureArray b i j k l ^ 2 = weylArray b κ i j k l ^ 2 +
      κ * (weylArray b κ i j k l * kn delta i j k l) + κ ^ 2 / 4 * kn delta i j k l ^ 2 := by
    intro i j k l
    rw [kn_delta, weylArray]
    ring
  rw [← normSq_curvatureArray b]
  simp only [normSq, h4, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-! ### The derivatives -/

section derivatives

omit [T2Space M] in
private theorem isSmoothTensor_traceFreeAt : IsSmoothTensor (I := I) (traceFreeAt I (M := M) κ) :=
  isSmoothTensor_riemannAt.sub isSmoothTensor_constCurvatureAt

private theorem nablaAt_traceFreeAt :
    nablaAt I (traceFreeAt I (M := M) κ) = nablaAt I (riemannAt I) := by
  funext x a
  refine (isSmoothTensor_riemannAt.nablaAt_sub isSmoothTensor_constCurvatureAt x a).trans ?_
  rw [nablaAt_constCurvatureAt, sub_zero]

private theorem nablaTwoArray_swap_right (n p i j k l : Fin d) :
    nablaTwoArray b n p i j l k = -nablaTwoArray b n p i j k l := by
  have h := (isSmoothTensor_riemannAt (I := I) (M := M)).nablaAt.sum_nablaAt_perm_eq_zero ![1, 1]
    ![1, Equiv.swap 3 4] (fun x a => ?_) x (b n) ![b p, b i, b j, b k, b l]
  · have h1 : ![b p, b i, b j, b k, b l] ∘ Equiv.swap (3 : Fin 5) 4 =
        ![b p, b i, b j, b l, b k] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, h1] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  · have h1 : a = ![a 0, a 1, a 2, a 3, a 4] := by
      funext i
      fin_cases i <;> rfl
    have h2 : a ∘ Equiv.swap (3 : Fin 5) 4 = ![a 0, a 1, a 2, a 4, a 3] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Equiv.Perm.coe_one, Function.comp_id, h2]
    rw [← nablaAt_riemannAt_pair_symm x (a 0) (a 1) (a 2) (a 4) (a 3),
      nablaAt_riemannAt_swap_left x (a 0) (a 3) (a 4),
      nablaAt_riemannAt_pair_symm x (a 0) (a 1) (a 2) (a 3) (a 4), ← h1, add_neg_cancel]

variable {n : ℕ} (hd : finrank ℝ E = n)
  (hRic : ∀ (x : M) (u v : TangentSpace I x), ricciAt I x u v = (n - 1) * κ * inner ℝ u v)

include hd hRic

omit [T2Space M] in
private theorem isTraceFree_traceFreeAt : IsTraceFree I (traceFreeAt I (M := M) κ) 0 2 := by
  intro x d b f
  obtain rfl : d = n := by
    rw [← hd, ← Fintype.card_fin d]
    exact (finrank_eq_card_basis b.toBasis).symm
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((isWeylArray_weylArray b (hRic x)).ricci (f 1) (f 3))
  rw [weylArray_eq, traceFreeAt]
  have h1 : (fun l => b (Function.update (Function.update f 0 i) 2 i l)) =
      ![b i, b (f 1), b i, b (f 3)] := by
    funext l
    fin_cases l <;> rfl
  rw [h1]

private theorem isTraceFree_nabla' :
    IsTraceFree I (M := M) (nablaAt I (riemannAt I)) 1 3 := by
  have h := (isTraceFree_traceFreeAt hd hRic).nablaAt isSmoothTensor_traceFreeAt (by decide)
  rwa [nablaAt_traceFreeAt] at h

/-- **The traces of `∇R`** vanish for an Einstein metric. -/
theorem sum_nablaArray_trace_of_einstein (m j l : Fin d) : ∑ i, nablaArray b m i j i l = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (nablaAt I (riemannAt I) x) ?_)
    (isTraceFree_nabla' hd hRic x d b ![m, j, j, j, l])
  funext s
  fin_cases s <;> rfl

/-- **The divergence of `R`** vanishes for an Einstein metric. -/
theorem sum_nablaArray_div_of_einstein (j k l : Fin d) : ∑ m, nablaArray b m m j k l = 0 := by
  have h1 : ∀ m, nablaArray b m m j k l = -(-nablaArray b k m l m j + nablaArray b l m k m j) := by
    intro m
    have h2 := nablaArray_bianchi b m k l m j
    rw [nablaArray_swap b k m l, nablaArray_pair b m m j k l] at h2
    linarith
  simp only [h1, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    sum_nablaArray_trace_of_einstein b hd hRic]
  simp

private theorem sum_nablaTwoArray_trace (n' p j l : Fin d) :
    ∑ i, nablaTwoArray b n' p i j i l = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (nablaAt I (nablaAt I
    (riemannAt I)) x) ?_) ((isTraceFree_nabla' hd hRic).nablaAt isSmoothTensor_riemannAt.nablaAt
      (by decide) x d b ![n', p, j, j, j, l])
  funext s
  fin_cases s <;> rfl

private theorem sum_nablaTwoArray_div (n' j k l : Fin d) :
    ∑ p, nablaTwoArray b n' p p j k l = 0 := by
  have h : IsTraceFree I (M := M) (nablaAt I (riemannAt I)) 0 1 := by
    intro x d b f
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (nablaAt I (riemannAt I) x) ?_)
      (sum_nablaArray_div_of_einstein b hd hRic (f 2) (f 3) (f 4))
    funext s
    fin_cases s <;> rfl
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (nablaAt I (nablaAt I
    (riemannAt I)) x) ?_) (h.nablaAt isSmoothTensor_riemannAt.nablaAt (by decide) x d b
      ![n', n', n', j, k, l])
  funext s
  fin_cases s <;> rfl

omit hd hRic in
/-- The commutator of the second derivatives, applied to the trace-free part. -/
private theorem nablaTwoArray_comm' (n p i j k l : Fin d) :
    nablaTwoArray b n p i j k l - nablaTwoArray b p n i j k l =
      -∑ q, (curvatureArray b n p q i * weylArray b κ q j k l +
        curvatureArray b n p q j * weylArray b κ i q k l +
        curvatureArray b n p q k * weylArray b κ i j q l +
        curvatureArray b n p q l * weylArray b κ i j k q) := by
  have hT := isSmoothTensor_traceFreeAt (I := I) (M := M) (κ := κ)
  have h := nablaAt_nablaAt_sub_swap hT x (b n) (b p) ![b i, b j, b k, b l]
  rw [nablaAt_traceFreeAt] at h
  refine h.trans (congrArg _ ?_)
  have h1 : ∀ s : Fin d, curvatureAt I x (b n) (b p) (b s) =
      ∑ q, curvatureArray b n p q s • b q := by
    intro s
    conv_lhs => rw [← b.sum_repr (curvatureAt I x (b n) (b p) (b s))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [b.repr_apply_apply, real_inner_comm]
    rfl
  have h2 : ∀ (s : Fin 4) (r : Fin d), traceFreeAt I κ x (Function.update ![b i, b j, b k, b l] s
      (curvatureAt I x (b n) (b p) (b r))) = ∑ q, curvatureArray b n p q r *
        traceFreeAt I κ x (Function.update ![b i, b j, b k, b l] s (b q)) := by
    intro s r
    rw [h1]
    refine ((hT.toMultilinearMap x).map_update_sum _ s _ _).trans ?_
    exact Finset.sum_congr rfl fun q _ => hT.map_update_smul x _ s _ _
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
  simp only [Finset.sum_add_distrib, weylArray_eq]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ((h2 0 i).trans ?_) ((h2 1 j).trans ?_))
    ((h2 2 k).trans ?_)) ((h2 3 l).trans ?_)
  · simp only [h3, traceFreeAt]
  · simp only [h4, traceFreeAt]
  · simp only [h5, traceFreeAt]
  · simp only [h6, traceFreeAt]

/-- **`⟪ΔR, R⟫` for an Einstein metric** with `Ric = (d - 1) κ g`, in terms of the trace-free part
`W` of the curvature tensor. -/
theorem tensorInner_roughLaplacianAt_riemannAt_of_einstein :
    tensorInner I x (roughLaplacianAt I (riemannAt I) x) (riemannAt I x) =
      2 * κ * (d - 1) * normSq (weylArray b κ) -
        (alpha₁ (weylArray b κ) + 4 * alpha₂ (weylArray b κ)) := by
  classical
  obtain rfl : d = n := by
    rw [← hd, ← Fintype.card_fin d]
    exact (finrank_eq_card_basis b.toBasis).symm
  have hW := isWeylArray_weylArray b (hRic x)
  have key := hW.laplace_eq_of_einstein κ (D := nablaTwoArray b)
    (nablaTwoArray_swap b) (nablaTwoArray_bianchi b) (sum_nablaTwoArray_div b hd hRic)
    (fun n p i j k l => (nablaTwoArray_comm' (κ := κ) b n p i j k l).trans (by
      simp only [weylArray, sub_add_cancel]))
  rw [Fintype.card_fin] at key
  rw [← key]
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
  refine (h2 fun p i j k l => nablaTwoArray b p p i j k l * curvatureArray b i j k l).trans
    (Finset.sum_congr rfl fun p _ => ?_)
  -- the part of constant curvature has the scalar product zero with the second derivative
  have h3 := sum_mul_kn (nablaTwoArray b p p) delta
    (fun i j k l => nablaTwoArray_swap b p p i j k l)
    (fun i j k l => ?_)
  · simp only [sum_nablaTwoArray_trace b hd hRic, zero_mul, Finset.sum_const_zero, mul_zero] at h3
    have h4 : ∀ i j k l, nablaTwoArray b p p i j k l * curvatureArray b i j k l =
        nablaTwoArray b p p i j k l * weylArray b κ i j k l +
          κ / 2 * (nablaTwoArray b p p i j k l * kn delta i j k l) := by
      intro i j k l
      rw [kn_delta, weylArray]
      ring
    simp only [h4, Finset.sum_add_distrib, ← Finset.mul_sum, h3, mul_zero, add_zero]
  · exact nablaTwoArray_swap_right b p p i j k l

end derivatives

/-! ### The norm and the Jacobi operators -/

section jacobi

omit [T2Space M]

variable (I) in
/-- `|W|²` for the trace-free part `W` of the curvature tensor. -/
def traceFreeNormSq (κ : ℝ) (x : M) : ℝ :=
  tensorInner I x (traceFreeAt I κ x) (traceFreeAt I κ x)

theorem normSq_weylArray_eq : normSq (weylArray b κ) = traceFreeNormSq I κ x := by
  refine Eq.trans ?_ (tensorInner_eq_sum
    (S := (isSmoothTensor_traceFreeAt (κ := κ)).toMultilinearMap x)
    (T := (isSmoothTensor_traceFreeAt (κ := κ)).toMultilinearMap x) b).symm
  rw [sum_four]
  simp only [comp_four, normSq, weylArray_eq, pow_two]
  rfl

variable (I) in
/-- The square of the norm of the Jacobi operator of the trace-free part `W` of the curvature
tensor, the bilinear form `(a, c) ↦ W(v, a, v, c)`. -/
def traceFreeJacobiSq (κ : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∑ i, ∑ j, traceFreeAt I κ x ![v, stdOrthonormalBasis ℝ (TangentSpace I x) i, v,
    stdOrthonormalBasis ℝ (TangentSpace I x) j] ^ 2

theorem traceFreeJacobiSq_nonneg (κ : ℝ) (v : TangentSpace I x) : 0 ≤ traceFreeJacobiSq I κ x v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The norm of the Jacobi operator can be computed in every orthonormal basis. -/
theorem traceFreeJacobiSq_eq_sum (κ : ℝ) (v : TangentSpace I x) :
    traceFreeJacobiSq I κ x v = ∑ i, ∑ j, traceFreeAt I κ x ![v, b i, v, b j] ^ 2 := by
  let F := (isSmoothTensor_traceFreeAt (I := I) (M := M) (κ := κ)).toMultilinearMap x
  let B := F.pairₗ 1 3 (by decide) ![v, v, v, v]
  have h : ∀ a c, B a c = traceFreeAt I κ x ![v, a, v, c] := fun a c =>
    congrArg (traceFreeAt I κ x) (update_one_three v v a c)
  rw [traceFreeJacobiSq]
  simpa only [h] using (stdOrthonormalBasis ℝ (TangentSpace I x)).sum_sum_apply_sq_eq b B

private theorem traceFreeAt_sum_smul (a c : TangentSpace I x) (u w : Fin d → ℝ) :
    traceFreeAt I κ x ![∑ i, u i • b i, a, ∑ j, w j • b j, c] =
      ∑ i, ∑ j, traceFreeAt I κ x ![b i, a, b j, c] * u i * w j := by
  let F := (isSmoothTensor_traceFreeAt (I := I) (M := M) (κ := κ)).toMultilinearMap x
  let B := F.pairₗ 0 2 (by decide) ![a, a, a, c]
  have h : ∀ u w, B u w = traceFreeAt I κ x ![u, a, w, c] := fun u w =>
    congrArg (traceFreeAt I κ x) (update_zero_two a c u w)
  rw [← h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `|W_v|²` is a polynomial in the coordinates of `v`. -/
theorem traceFreeJacobiSq_map (ι : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] TangentSpace I x)
    (v : EuclideanSpace ℝ (Fin d)) : traceFreeJacobiSq I κ x (ι v) =
      ∑ a, ∑ c, (∑ i, ∑ j, weylArray ((EuclideanSpace.basisFun (Fin d) ℝ).map ι) κ i a j c *
        v i * v j) ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).map ι
  rw [traceFreeJacobiSq_eq_sum b]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => congrArg (· ^ 2) ?_
  have h3 : ι v = ∑ i, v i • b i := by
    have := congrArg ι ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v)
    rw [← this, map_sum]
    simp [b]
  rw [h3, traceFreeAt_sum_smul b]
  simp only [weylArray_eq]
  rfl

/-- **The mean of `|W_v|²`** over the unit vectors is `3 |W|² / (2 d (d + 2))`. -/
theorem average_traceFreeJacobiSq [NeZero d] (hRic : ∀ u v : TangentSpace I x,
    ricciAt I x u v = (d - 1) * κ * inner ℝ u v)
    (ι : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] TangentSpace I x) :
    ⨍ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, traceFreeJacobiSq I κ x (ι v)
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      3 * traceFreeNormSq I κ x / (2 * d * (d + 2)) := by
  have h1 := (isWeylArray_weylArray ((EuclideanSpace.basisFun (Fin d) ℝ).map ι)
    hRic).average_jacobi_sq
  rw [normSq_weylArray_eq] at h1
  simp only [traceFreeJacobiSq_map]
  exact h1

variable {m : ℕ} (hd : finrank ℝ E = m + 1) (hm : 2 < m)

include hd hm

/-- `|W_v|² ≤ (m - 2) / (4 (m - 1)) |W|²` for unit vectors `v`, in the dimension `m + 1`. -/
theorem traceFreeJacobiSq_le (hRic : ∀ u v : TangentSpace I x,
    ricciAt I x u v = m * κ * inner ℝ u v) {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    4 * ((m : ℝ) - 1) * traceFreeJacobiSq I κ x v ≤ (m - 2) * traceFreeNormSq I κ x := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_zero_eq hd hv
  have h := (isWeylArray_weylArray b (κ := κ) fun u v => by
    rw [hRic]; push_cast; ring).jacobi_sq_le hm
  rw [normSq_weylArray_eq] at h
  simp only [weylArray_eq, hb] at h
  rw [traceFreeJacobiSq_eq_sum b]
  exact h

/-- `|∇_v R_v|² ≤ m (m - 2) / (4 (m + 2) (m - 1)) |∇R|²` for unit vectors `v`, in the dimension
`m + 1`. -/
theorem sum_nablaJacobiAt_sq_le_of_einstein [T2Space M]
    (hRic : ∀ (x : M) (u v : TangentSpace I x), ricciAt I x u v = m * κ * inner ℝ u v)
    {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    4 * ((m : ℝ) + 2) * (m - 1) * ∑ i, ∑ j, nablaJacobiAt I x v (b i) (b j) ^ 2 ≤
      m * (m - 2) * nablaRiemannNorm I x ^ 2 := by
  have hRic' : ∀ (x : M) (u v : TangentSpace I x),
      ricciAt I x u v = (((m + 1 : ℕ) : ℝ) - 1) * κ * inner ℝ u v := fun x u v => by
    rw [hRic]; push_cast; ring
  obtain ⟨c, hc⟩ := exists_orthonormalBasis_zero_eq hd hv
  have h := nabla_jacobi_sq_le (nablaArray_swap c) (nablaArray_pair c)
    (sum_nablaArray_trace_of_einstein c hd hRic') (sum_nablaArray_div_of_einstein c hd hRic') hm
  rw [sum_normSq_nablaArray] at h
  simp only [nablaArray, hc] at h
  rw [sum_nablaJacobiAt_sq_eq b c]
  exact h

omit hm in
/-- An Einstein manifold with `W = 0` at a point has constant curvature there. -/
theorem riemannAt_eq_of_traceFreeNormSq (hm : 0 < m) (hRic : ∀ u v : TangentSpace I x,
    ricciAt I x u v = m * κ * inner ℝ u v) (h : traceFreeNormSq I κ x = 0)
    (u v : TangentSpace I x) :
    riemannAt I x ![u, v, u, v] = κ * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, α, β, γ, rfl, rfl⟩ := exists_orthonormalBasis_pair hd u v
  rw [riemannAt_eq_mul_curvatureArray, mul_comm]
  congr 1
  rw [← normSq_weylArray_eq b, normSq] at h
  have h1 : weylArray b κ 0 1 0 1 = 0 := by
    simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
    simpa using h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) 0 (Finset.mem_univ _) 1
      (Finset.mem_univ _)
  have h2 : δ (0 : Fin (m + 2)) 1 = 0 := by simp [delta]
  rw [weylArray, delta_self, delta_self, h2] at h1
  linarith

end jacobi

omit [T2Space M] in
/-- `|W|² = |R|² - 2 d (d - 1) κ²`. -/
theorem traceFreeNormSq_eq (hd : finrank ℝ E = d) (hRic : ∀ u v : TangentSpace I x,
    ricciAt I x u v = (d - 1) * κ * inner ℝ u v) :
    traceFreeNormSq I κ x = riemannNorm I x ^ 2 - 2 * d * (d - 1) * κ ^ 2 := by
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (show finrank ℝ (TangentSpace I x) = d from hd))
  rw [← normSq_weylArray_eq b, normSq_weylArray b hRic]

end
