/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Gauss
import Geomlib.Manifold.Riemannian.Geodesic

/-!
# Geodesics of a Euclidean space

The definitions of `Geomlib.Manifold.Riemannian.Geodesic` in a Euclidean space `V` with its metric:

* `velocity_vectorSpace`: the velocity is the derivative.
* `isParallelOn_const`: constant fields are parallel.
* `isGeodesic_line`: the lines `t ↦ p + t v` are geodesics.
* `isExpAt_vectorSpace`: `v ↦ p + v` is the exponential map at `p`.
* `jacobianAt_vectorSpace`: its Jacobian is `1`.
* `isRiccati_vectorSpace`: the Riccati equation holds with `S = 0`.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a normed space the velocity is the derivative. -/
theorem velocity_vectorSpace (γ : ℝ → V) (t : ℝ) :
    velocity 𝓘(ℝ, V) γ t = (deriv γ t : V) := by
  have h : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t : ℝ →L[ℝ] V) = fderiv ℝ γ t := mfderiv_eq_fderiv
  exact (congrArg (fun L : ℝ →L[ℝ] V => L 1) h).trans fderiv_apply_one_eq_deriv

theorem velocity_line (p v : V) (t : ℝ) :
    velocity 𝓘(ℝ, V) (fun t : ℝ => p + t • v) t = (v : V) := by
  rw [velocity_vectorSpace]
  have h : HasDerivAt (fun t : ℝ => p + t • v) ((1 : ℝ) • v) t :=
    ((hasDerivAt_id t).smul_const v).const_add p
  rw [h.deriv, one_smul]

private theorem hasDerivAt_inner_const {f : ℝ → V} {f' : V} {t : ℝ} (h : HasDerivAt f f' t)
    (a : V) : HasDerivAt (fun r => (inner ℝ a (f r) : ℝ)) (inner ℝ a f') t := by
  simpa using (hasDerivAt_const t a).inner ℝ h

private theorem mfderiv_apply_of_hasFDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : W → V} {L : W →L[ℝ] V} {w : W} (h : HasFDerivAt f L w) (v : W) :
    (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) f w v : V) = L v :=
  congrArg (fun L : W →L[ℝ] V => L v) h.hasMFDerivAt.mfderiv

/-- The identification of the tangent space at `p` with `V`; it is a linear isometry. -/
def tangentIsometry (p : V) : TangentSpace 𝓘(ℝ, V) p →ₗᵢ[ℝ] V where
  toLinearMap := (NormedSpace.fromTangentSpace p).toLinearMap
  norm_map' _ := norm_tangentSpace_vectorSpace.symm

/-- The exponential map `v ↦ p + v` of a Euclidean space. -/
def expVectorSpace (p : V) (v : TangentSpace 𝓘(ℝ, V) p) : V := p + tangentIsometry p v

theorem hasFDerivAt_expVectorSpace (p : V) (w : TangentSpace 𝓘(ℝ, V) p) :
    HasFDerivAt (expVectorSpace p) (tangentIsometry p).toContinuousLinearMap w :=
  (tangentIsometry p).toContinuousLinearMap.hasFDerivAt.const_add p

variable [FiniteDimensional ℝ V]

/-- Constant fields are parallel along every differentiable curve. -/
theorem isParallelOn_const {γ : ℝ → V} (hγ : Differentiable ℝ γ) (a : V) (s : Set ℝ) :
    IsParallelOn 𝓘(ℝ, V) γ (fun _ => a) s := by
  intro X hX t _
  have h1 : DifferentiableAt ℝ (fun y => (X y : V)) (γ t) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.1 (hX (γ t))).differentiableAt (by simp)
  have h2 : HasDerivAt (fun r => (X (γ r) : V)) (fderiv ℝ (fun y => (X y : V)) (γ t) (deriv γ t))
    t := h1.hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
  rw [leviCivitaConnection_vectorSpace (hX _), velocity_vectorSpace]
  exact (hasDerivAt_inner_const h2 a).hasDerivWithinAt

/-- **The lines are geodesics.** -/
theorem isGeodesic_line (p v : V) : IsGeodesic 𝓘(ℝ, V) fun t : ℝ => p + t • v := by
  have h : ContDiff ℝ ∞ fun t : ℝ => p + t • v := by fun_prop
  refine ⟨h.contMDiff, ?_⟩
  have h1 : velocity 𝓘(ℝ, V) (fun t : ℝ => p + t • v) = fun _ => v :=
    funext fun t => velocity_line p v t
  rw [h1]
  exact isParallelOn_const (h.differentiable (by simp)) v univ

/-- **The exponential map** at `p` is `v ↦ p + v`. -/
theorem isExpAt_vectorSpace (p : V) : IsExpAt 𝓘(ℝ, V) p (expVectorSpace p) where
  contMDiff := by
    have h : ContDiff ℝ ∞ (expVectorSpace p) := contDiff_const.add (tangentIsometry p).contDiff
    exact h.contMDiff
  map_zero := by rw [expVectorSpace, map_zero, add_zero]
  isGeodesic v := isGeodesic_line p v
  velocity_zero v := velocity_line p v 0

/-- The Jacobian of the exponential map is `1`. -/
theorem jacobianAt_vectorSpace (p : V) (w : TangentSpace 𝓘(ℝ, V) p) :
    jacobianAt 𝓘(ℝ, V) (expVectorSpace p) w = 1 := by
  have h : ∀ v : TangentSpace 𝓘(ℝ, V) p, (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, V) p) 𝓘(ℝ, V)
      (expVectorSpace p) w v : V) = tangentIsometry p v :=
    mfderiv_apply_of_hasFDerivAt (hasFDerivAt_expVectorSpace p w)
  have h1 : (Matrix.of fun i j => (inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, V) p) 𝓘(ℝ, V) (expVectorSpace p) w
        (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, V) p) i))
      (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, V) p) 𝓘(ℝ, V) (expVectorSpace p) w
        (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, V) p) j)) : ℝ)) = 1 := by
    ext i j
    rw [Matrix.of_apply, h, h, Matrix.one_apply, ← OrthonormalBasis.inner_eq_ite
      (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, V) p))]
    exact (tangentIsometry p).inner_map_map _ _
  rw [jacobianAt, h1, Matrix.det_one, Real.sqrt_one]

/-- The Riccati equation holds in a Euclidean space, with a constant frame and `S = 0`. -/
theorem isRiccati_vectorSpace {ι : Type*} [Fintype ι] [DecidableEq ι] (p v : V) (T : ℝ)
    (b : OrthonormalBasis ι ℝ V) :
    IsRiccati 𝓘(ℝ, V) (expVectorSpace p) v T (fun i _ => b i) (fun _ => 0) where
  parallel i := isParallelOn_const (γ := fun t : ℝ => p + t • v) (by fun_prop) (b i) _
  orthonormal _ _ := ⟨fun i => norm_tangentSpace_vectorSpace.trans (b.orthonormal.1 i),
    fun _ _ hij => b.orthonormal.2 hij⟩
  isSymm _ _ := Matrix.isSymm_zero
  hasDerivAt t _ i j := by
    simp only [jacobiAt, riemannAt, curvatureAt_vectorSpace, inner_zero_left]
    simpa using hasDerivAt_const t (0 : ℝ)
  tendsto _ _ := tendsto_const_nhds
  jacobian t _ := by
    rw [jacobianAt_vectorSpace]
    simp

end
