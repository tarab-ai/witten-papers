/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The colour of the matrix models

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The colour of the matrix models. Three structures, each an extension of the one before:

  * `SkewBracket U`     an alternating bracket on a Euclidean space `U` with `⟪[x, y], z⟫` totally
                        antisymmetric; the Jacobi identity is not part of it
  * `MetricLie 𝔤`       a Lie algebra with an invariant scalar product
  * `ColourData 𝔤 W`    in addition an orthogonal representation `W` of `𝔤`

`ColourData.mom` is the moment map `W × W → 𝔤`, and `ColourData.tot` the bracket of `𝔤 ⊕ W`, which
is a `SkewBracket`. In a model `𝔤` is for instance `u(k)`, and `W` a space of matrices.

Papers: papers/one-bound-state, papers/no-bound-states, papers/e8-wall (the fields and their commutators).
-/

open Finset
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-- An alternating bilinear bracket on a Euclidean space with `⟪[x, y], z⟫ = -⟪y, [x, z]⟫`, so that
`⟪[x, y], z⟫` is totally antisymmetric. -/
structure SkewBracket (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  br : U →ₗ[ℝ] U →ₗ[ℝ] U
  br_self : ∀ x, br x x = 0
  inner_br : ∀ x y z, ⟪br x y, z⟫_ℝ = -⟪y, br x z⟫_ℝ

/-- A Lie algebra with an invariant scalar product. -/
structure MetricLie (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    extends SkewBracket 𝔤 where
  jacobi : ∀ x y z, br (br x y) z = br x (br y z) - br y (br x z)

/-- A Lie algebra `𝔤` with an invariant scalar product and an orthogonal representation `W`. -/
structure ColourData (𝔤 W : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] extends MetricLie 𝔤 where
  act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W
  act_br : ∀ x y w, act (br x y) w = act x (act y w) - act y (act x w)
  inner_act : ∀ x v w, ⟪act x v, w⟫_ℝ = -⟪v, act x w⟫_ℝ

/-! ### Brackets -/

namespace SkewBracket

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (C : SkewBracket U)

theorem br_swap (x y : U) : C.br x y = -C.br y x := by
  have h := C.br_self (x + y)
  simp only [map_add, LinearMap.add_apply, C.br_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- `⟪[x, y], z⟫` is invariant under cyclic permutations. -/
theorem inner_br_cycle (x y z : U) : ⟪C.br x y, z⟫_ℝ = ⟪C.br y z, x⟫_ℝ := by
  rw [C.br_swap x y, inner_neg_left, C.inner_br, neg_neg, real_inner_comm]

theorem inner_br_swap (x y z : U) : ⟪C.br y x, z⟫_ℝ = -⟪C.br x y, z⟫_ℝ := by
  rw [C.br_swap, inner_neg_left]

theorem inner_br_self_left (x y : U) : ⟪C.br x y, x⟫_ℝ = 0 := by
  rw [C.inner_br_cycle, C.inner_br_cycle, C.br_self, inner_zero_left]

theorem inner_br_self_right (x y : U) : ⟪C.br x y, y⟫_ℝ = 0 := by
  rw [C.inner_br_cycle, C.br_self, inner_zero_left]

variable [FiniteDimensional ℝ U]

/-- The bracket with a fixed element `u`, as a continuous linear map. -/
noncomputable def ad (u : U) : U →L[ℝ] U := LinearMap.toContinuousLinearMap (C.br u)

@[simp]
theorem ad_apply (u x : U) : C.ad u x = C.br u x := rfl

theorem ad_add (u v : U) : C.ad (u + v) = C.ad u + C.ad v := by
  ext x
  simp

theorem ad_smul (c : ℝ) (u : U) : C.ad (c • u) = c • C.ad u := by
  ext x
  simp

theorem ad_zero : C.ad 0 = 0 := by
  ext x
  simp

theorem ad_sum {ι : Type*} (s : Finset ι) (u : ι → U) :
    C.ad (∑ i ∈ s, u i) = ∑ i ∈ s, C.ad (u i) := by
  ext x
  simp [_root_.sum_apply]

/-- `ad u` is skew. -/
theorem adjoint_ad (u : U) : adjoint (C.ad u) = -C.ad u := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, inner_neg_left, ad_apply, ad_apply,
    C.inner_br, neg_neg]

end SkewBracket

/-! ### The Lie algebra with its representation -/

namespace ColourData

variable {𝔤 W : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (C : ColourData 𝔤 W)

/-- The moment map `W × W → 𝔤`: `⟪T, mom v w⟫ = ⟪act T v, w⟫` (`inner_mom`). For matrices it is the
projection of the commutator to `𝔤`. -/
noncomputable def mom (v w : W) : 𝔤 :=
  ∑ i, ⟪C.act (stdOrthonormalBasis ℝ 𝔤 i) v, w⟫_ℝ • stdOrthonormalBasis ℝ 𝔤 i

theorem inner_mom (T : 𝔤) (v w : W) : ⟪T, C.mom v w⟫_ℝ = ⟪C.act T v, w⟫_ℝ := by
  conv_rhs => rw [← (stdOrthonormalBasis ℝ 𝔤).sum_repr T, map_sum]
  simp only [mom, inner_sum, inner_smul_right, LinearMap.sum_apply, sum_inner, map_smul,
    LinearMap.smul_apply, inner_smul_left, OrthonormalBasis.repr_apply_apply, conj_trivial]
  exact sum_congr rfl fun i _ => by rw [mul_comm, real_inner_comm T]

/-- The moment map is determined by its scalar products. -/
theorem mom_eq_of_inner {v w : W} {t : 𝔤} (h : ∀ T, ⟪T, t⟫_ℝ = ⟪C.act T v, w⟫_ℝ) :
    C.mom v w = t :=
  ext_inner_left ℝ fun T => by rw [C.inner_mom, h]

theorem mom_swap (v w : W) : C.mom v w = -C.mom w v :=
  C.mom_eq_of_inner fun T => by
    rw [inner_neg_right, C.inner_mom, C.inner_act, real_inner_comm, neg_neg]

theorem mom_add_left (v v' w : W) : C.mom (v + v') w = C.mom v w + C.mom v' w :=
  C.mom_eq_of_inner fun T => by
    rw [inner_add_right, C.inner_mom, C.inner_mom, map_add, inner_add_left]

theorem mom_smul_left (c : ℝ) (v w : W) : C.mom (c • v) w = c • C.mom v w :=
  C.mom_eq_of_inner fun T => by
    rw [inner_smul_right, C.inner_mom, map_smul, inner_smul_left, conj_trivial]

theorem mom_add_right (v w w' : W) : C.mom v (w + w') = C.mom v w + C.mom v w' :=
  C.mom_eq_of_inner fun T => by
    rw [inner_add_right, C.inner_mom, C.inner_mom, inner_add_right]

theorem mom_smul_right (c : ℝ) (v w : W) : C.mom v (c • w) = c • C.mom v w :=
  C.mom_eq_of_inner fun T => by
    rw [inner_smul_right, C.inner_mom, inner_smul_right]

theorem mom_self (v : W) : C.mom v v = 0 :=
  C.mom_eq_of_inner fun T => by
    have h := C.inner_act T v v
    rw [real_inner_comm] at h
    rw [inner_zero_right]
    linarith [real_inner_comm v (C.act T v)]

/-- The bracket of `𝔤 ⊕ W`: `[(x, v), (y, w)] = ([x, y] + mom v w, x w - y v)`. The Jacobi identity
holds in `𝔤` and for the action of `𝔤`, in general not in `𝔤 ⊕ W`. -/
noncomputable def tot : SkewBracket (WithLp 2 (𝔤 × W)) where
  br := LinearMap.mk₂ ℝ
    (fun u v => WithLp.toLp 2 (C.br u.fst v.fst + C.mom u.snd v.snd,
      C.act u.fst v.snd - C.act v.fst u.snd))
    (fun u u' v => WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [C.mom_add_left]; abel) (by simp; abel))
    (fun c u v => WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [C.mom_smul_left]) (by simp [smul_sub]))
    (fun u v v' => WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [C.mom_add_right]; abel) (by simp; abel))
    (fun c u v => WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [C.mom_smul_right]) (by simp [smul_sub]))
  br_self u := WithLp.ofLp_injective 2 <| Prod.ext (by simp [C.br_self, C.mom_self]) (by simp)
  inner_br u v w := by
    have h1 := C.inner_mom w.fst u.snd v.snd
    have h2 := C.inner_mom v.fst u.snd w.snd
    have h3 := C.inner_act w.fst u.snd v.snd
    have h4 := C.inner_act u.fst v.snd w.snd
    have h5 := C.inner_br u.fst v.fst w.fst
    rw [real_inner_comm] at h1
    change ⟪C.br u.fst v.fst + C.mom u.snd v.snd, w.fst⟫_ℝ +
      ⟪C.act u.fst v.snd - C.act v.fst u.snd, w.snd⟫_ℝ =
        -(⟪v.fst, C.br u.fst w.fst + C.mom u.snd w.snd⟫_ℝ +
          ⟪v.snd, C.act u.fst w.snd - C.act w.fst u.snd⟫_ℝ)
    rw [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, h1, h2, h3, h4, h5,
      real_inner_comm (C.act w.fst u.snd), h3]
    ring

@[simp]
theorem tot_fst (u v : WithLp 2 (𝔤 × W)) :
    (C.tot.br u v).fst = C.br u.fst v.fst + C.mom u.snd v.snd := rfl

@[simp]
theorem tot_snd (u v : WithLp 2 (𝔤 × W)) :
    (C.tot.br u v).snd = C.act u.fst v.snd - C.act v.fst u.snd := rfl

end ColourData

/-! ### Examples: `su(2)` -/

/-- `su(2)` as `ℝ³` with the cross product. -/
noncomputable def su2 : MetricLie (EuclideanSpace ℝ (Fin 3)) where
  br := (crossProduct (R := ℝ)).compl₁₂ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap |>.compr₂
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  br_self x := by simp
  inner_br x y z := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply]
    ring
  jacobi x y z := by
    ext i
    fin_cases i <;> simp [cross_apply] <;> ring

/-- A Lie algebra acts on itself, so `W = 𝔤` is possible. -/
def MetricLie.adjointData {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    (C : MetricLie 𝔤) : ColourData 𝔤 𝔤 where
  toMetricLie := C
  act := C.br
  act_br := C.jacobi
  inner_act := C.inner_br

/-- For `W = 𝔤` the moment map is the bracket. -/
example {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    (C : MetricLie 𝔤) (x y : 𝔤) : C.adjointData.mom x y = C.br x y :=
  C.adjointData.mom_eq_of_inner fun T => by
    rw [real_inner_comm, C.inner_br_cycle, C.inner_br_cycle]
    rfl

/-- The bracket of `su(2)` is not zero. -/
example : su2.br (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
    EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [su2, cross_apply]

end LeanD0D4
