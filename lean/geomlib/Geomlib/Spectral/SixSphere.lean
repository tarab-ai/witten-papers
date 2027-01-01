/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CrossProductForm
import Geomlib.Spectral.SphereFreeQuotient

/-!
# The six-sphere is nearly Kähler

Context (true and complete): pure mathematics, Riemannian geometry.

Let `×` be a cross product on `ℝ⁷`. On the tangent space `x^⊥` of `S⁶` at `x` the map
`J u = x × u` is an orthogonal complex structure, and `∇ω (m, u, v) = ⟪m × u, v⟫`. This is
alternating and not `0`, so `S⁶` with its round metric is strictly nearly Kähler.

## Main statements

* `mvfderiv_bilinear`: the product rule for a bilinear map.
* `UnitSphere.nablaAt_twoForm_crossJ`: `∇ω (m, u, v) = ⟪m × u, v⟫`.
* `UnitSphere.hasNearlyKaehler`: every sphere with a cross product is nearly Kähler.
* `hasNearlyKaehler_roundSphere`: `S⁶` satisfies `HasNearlyKaehler`.
-/

open Set Module Bundle Manifold Metric CovariantDerivative Matrix
open scoped Manifold Topology ContDiff

noncomputable section

/-- The derivative of `y ↦ B (f y) (g y)` for a bilinear map `B`. -/
theorem mvfderiv_bilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : V →L[ℝ] W →L[ℝ] G) {f : M → V} {g : M → W} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (u : TangentSpace I x) :
    d% (fun y => B (f y) (g y)) x u = B (d% f x u) (g x) + B (f x) (d% g x u) := by
  have h : HasMFDerivAt I 𝓘(ℝ, G) (fun y => B (f y) (g y)) x
      (B.precompR E (f x) (d% g x) + B.precompL E (d% f x) (g x) :
        TangentSpace I x →L[ℝ] G) :=
    ⟨(B.continuous.continuousAt.comp hf.hasMFDerivAt.1).clm_apply hg.hasMFDerivAt.1, by
      simpa using! B.hasFDerivWithinAt_of_bilinear hf.hasMFDerivAt.2 hg.hasMFDerivAt.2⟩
  have h4 : d% (fun y => B (f y) (g y)) x u = _ := congrArg (fun L => L u) h.mfderiv
  rw [h4]
  exact add_comm _ _

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)] (B : V →L[ℝ] V →L[ℝ] V)

/-- The endomorphism `J u = x × u` of the tangent space at `x`, for a bilinear map `×`; more
exactly, the tangential part of `x × u`. It is written with the gradients of the coordinates. -/
def crossJ [FiniteDimensional ℝ V] (x : UnitSphere V) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x :=
  ∑ i, ((innerSL ℝ (stdOrthonormalBasis ℝ V i)).comp ((B x.1).comp
    (mvfderiv (𝓡 n) coe x))).smulRight
      (gradAt (𝓡 n) (fun y : UnitSphere V => inner ℝ y.1 (stdOrthonormalBasis ℝ V i)) x)

variable [FiniteDimensional ℝ V]

theorem inner_crossJ (x : UnitSphere V) (u v : TangentSpace (𝓡 n) x) :
    (inner ℝ (crossJ B x u) v : ℝ) =
      inner ℝ (B x.1 (mvfderiv (𝓡 n) coe x u)) (mvfderiv (𝓡 n) coe x v) := by
  rw [crossJ, _root_.sum_apply, sum_inner,
    ← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, inner_gradAt,
    mvfderiv_inner_coe]
  exact congrArg₂ (· * ·) (real_inner_comm _ _) (real_inner_comm _ _)

variable {B} (h1 : ∀ u v w, (inner ℝ (B u v) w : ℝ) = -inner ℝ v (B u w)) (h2 : ∀ u, B u u = 0)

include h1 h2

theorem mvfderiv_crossJ (x : UnitSphere V) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) coe x (crossJ B x u) = B x.1 (mvfderiv (𝓡 n) coe x u) := by
  obtain ⟨w, hw⟩ := exists_mvfderiv_coe_eq (n := n) x
    (a := B x.1 (mvfderiv (𝓡 n) coe x u)) (by
      rw [real_inner_comm, h1, h2, inner_zero_right, neg_zero])
  rw [← hw]
  congr 1
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_crossJ, ← hw, isIsometricImmersion_coe.inner_eq]

/-- **`∇ω (m, u, v) = ⟪m × u, v⟫`** on the sphere. -/
theorem nablaAt_twoForm_crossJ (x : UnitSphere V) (a : Fin 3 → TangentSpace (𝓡 n) x) :
    nablaAt (𝓡 n) (twoForm n (UnitSphere V) (crossJ B)) x a =
      inner ℝ (B (mvfderiv (𝓡 n) coe x (a 0)) (mvfderiv (𝓡 n) coe x (a 1)))
        (mvfderiv (𝓡 n) coe x (a 2)) := by
  have hF := isIsometricImmersion_coe (V := V) (n := n)
  set X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (a 1) with hXdef
  set Y := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (a 2) with hYdef
  have hX : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) (UnitSphere V))) x :=
    FiberBundle.contMDiffAt_extend (𝓡 n) _ (a 1)
  have hY : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) (UnitSphere V))) x :=
    FiberBundle.contMDiffAt_extend (𝓡 n) _ (a 2)
  have hXx : X x = a 1 := FiberBundle.extend_apply_self ..
  have hYx : Y x = a 2 := FiberBundle.extend_apply_self ..
  have hB : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V)
      (fun y : UnitSphere V => B y.1 (mvfderiv (𝓡 n) coe y (X y))) x :=
    ((B.contMDiff.contMDiffAt.comp x (contMDiff_coe x)).clm_apply
      ((hF.contMDiff x).mvfderiv hX le_rfl)).mdifferentiableAt (by simp)
  have h3 : (fun y => twoForm n (UnitSphere V) (crossJ B) y fun i =>
      FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (a i.succ) y) = fun y =>
        (inner ℝ (B y.1 (mvfderiv (𝓡 n) coe y (X y))) (mvfderiv (𝓡 n) coe y (Y y)) : ℝ) :=
    funext fun y => inner_crossJ B y _ _
  have h4 : mvfderiv (𝓡 n) (fun y : UnitSphere V => B y.1 (mvfderiv (𝓡 n) coe y (X y))) x (a 0) =
      B (mvfderiv (𝓡 n) coe x (a 0)) (mvfderiv (𝓡 n) coe x (X x)) +
        B x.1 (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) coe y (X y)) x (a 0)) :=
    mvfderiv_bilinear B (mdiffAt_coe x) (hF.mdiffAt_mvfderiv hX) (a 0)
  rw [nablaAt, h3, mvfderiv_inner_vectorSpace hB (hF.mdiffAt_mvfderiv hY), h4,
    hF.mvfderiv_eq hX, hF.mvfderiv_eq hY, secondFundamentalAt_coe, secondFundamentalAt_coe,
    Fin.sum_univ_two]
  simp only [twoForm, inner_crossJ]
  rw [Function.update_self, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  change _ - (inner ℝ (B x.1 (mvfderiv (𝓡 n) coe x (leviCivitaConnection (𝓡 n) (UnitSphere V) X x
      (a 0)))) (mvfderiv (𝓡 n) coe x (a 2)) +
    inner ℝ (B x.1 (mvfderiv (𝓡 n) coe x (a 1))) (mvfderiv (𝓡 n) coe x
      (leviCivitaConnection (𝓡 n) (UnitSphere V) Y x (a 0)))) = _
  have h5 : ∀ v, (inner ℝ (B x.1 v) x.1 : ℝ) = 0 := fun v => by
    rw [h1, h2, inner_zero_right, neg_zero]
  rw [hXx, hYx, map_add, map_smul, h2, smul_zero, add_zero, inner_add_left, inner_add_right,
    inner_smul_right, h5]
  ring

omit h1 h2 in
/-- **A sphere with a cross product is nearly Kähler**: `×` is a bilinear map with
`⟪u × v, w⟫ = -⟪v, u × w⟫`, `u × u = 0` and `u × (u × v) = ⟪u, v⟫ u - |u|² v`; the last condition
says that the form `⟪u × v, w⟫` is not `0` on the tangent space of some point. It fails for the
cross product of `ℝ³`, `n = 2`, and holds for that of `ℝ⁷`, `n = 6`. -/
theorem hasNearlyKaehler (h1 : ∀ u v w, (inner ℝ (B u v) w : ℝ) = -inner ℝ v (B u w))
    (h2 : ∀ u, B u u = 0) (h3 : ∀ u v, B u (B u v) = (inner ℝ u v : ℝ) • u - ‖u‖ ^ 2 • v)
    (h4 : ∃ (x : UnitSphere V) (a b c : V), (inner ℝ x.1 a : ℝ) = 0 ∧ (inner ℝ x.1 b : ℝ) = 0 ∧
      (inner ℝ x.1 c : ℝ) = 0 ∧ (inner ℝ (B a b) c : ℝ) ≠ 0) :
    HasNearlyKaehler n (UnitSphere V) := by
  have hF := isIsometricImmersion_coe (V := V) (n := n)
  have hinj : ∀ (x : UnitSphere V) (u v : TangentSpace (𝓡 n) x),
      mvfderiv (𝓡 n) coe x u = mvfderiv (𝓡 n) coe x v → u = v := fun x u v h =>
    ext_inner_right ℝ fun w => by rw [← hF.inner_eq, h, hF.inner_eq]
  have hJ : ∀ (x : UnitSphere V) (u : TangentSpace (𝓡 n) x), crossJ B x (crossJ B x u) = -u :=
    fun x u => hinj x _ _ <| by
      rw [mvfderiv_crossJ h1 h2, mvfderiv_crossJ h1 h2, h3, real_inner_comm, inner_mvfderiv_coe,
        x.norm_coe, zero_smul, one_pow, one_smul, zero_sub, map_neg]
  refine ⟨crossJ B, hJ, fun x u => ?_, fun X hX x => ?_, fun x u v => ?_, ?_⟩
  · have h5 : (inner ℝ (crossJ B x u) (crossJ B x u) : ℝ) = inner ℝ u u := by
      rw [inner_crossJ, h1, ← mvfderiv_crossJ h1 h2, hJ, map_neg, inner_neg_right, neg_neg,
        hF.inner_eq]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h5
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h5
  · refine contMDiffAt_of_forall_inner fun Z hZ => ?_
    simp only [inner_crossJ]
    exact (contDiff_inner (𝕜 := ℝ) (E := V)).contMDiff.contMDiffAt.comp x
      (((B.contMDiff.contMDiffAt.comp x (contMDiff_coe x)).clm_apply
        ((hF.contMDiff x).mvfderiv (hX x) le_rfl)).prodMk_space
          ((hF.contMDiff x).mvfderiv hZ le_rfl))
  · rw [nablaAt_twoForm_crossJ h1 h2]
    change inner ℝ (B (mvfderiv (𝓡 n) coe x u) (mvfderiv (𝓡 n) coe x u)) _ = _
    rw [h2, inner_zero_left]
  · obtain ⟨x, a, b, c, ha, hb, hc, h⟩ := h4
    obtain ⟨u, rfl⟩ := exists_mvfderiv_coe_eq (n := n) x ha
    obtain ⟨v, rfl⟩ := exists_mvfderiv_coe_eq (n := n) x hb
    obtain ⟨w, rfl⟩ := exists_mvfderiv_coe_eq (n := n) x hc
    refine ⟨x, ![u, v, w], ?_⟩
    rw [nablaAt_twoForm_crossJ h1 h2]
    exact h

end UnitSphere

/-! ### The cross product of `ℝ⁷` -/

/-- The cross product of `ℝ⁷` with `e_i × e_{i+1} = e_{i+3}`. -/
def sevenCross : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) →L[ℝ]
    EuclideanSpace ℝ (Fin 7) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun u v => WithLp.toLp 2
      (crossMatrix (fun i j k => (sevenCoeff i j k : ℝ)) u.ofLp *ᵥ v.ofLp))
      (fun u u' v => by
        ext i
        simp [crossMatrix, mulVec, dotProduct, add_mul, Finset.sum_add_distrib])
      (fun t u v => by
        ext i
        simp only [crossMatrix, mulVec, dotProduct, of_apply, PiLp.smul_apply, smul_eq_mul,
          mul_assoc, Finset.mul_sum, Finset.sum_mul])
      (fun u v v' => by simp [mulVec_add])
      (fun t u v => by simp [mulVec_smul]))

theorem sevenCross_apply (u v : EuclideanSpace ℝ (Fin 7)) : sevenCross u v = WithLp.toLp 2
    (crossMatrix (fun i j k => (sevenCoeff i j k : ℝ)) u.ofLp *ᵥ v.ofLp) := rfl

/-- **The unit sphere of dimension 6 is nearly Kähler.** -/
theorem hasNearlyKaehler_roundSphere : HasNearlyKaehler 6 (RoundSphere 6) := by
  have hc := isCrossProductForm_seven
  have hi : ∀ u v : EuclideanSpace ℝ (Fin 7), (inner ℝ u v : ℝ) = u.ofLp ⬝ᵥ v.ofLp := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine UnitSphere.hasNearlyKaehler (B := sevenCross) (fun u v w => ?_) (fun u => ?_)
    (fun u v => ?_) ?_
  · rw [hi, hi, sevenCross_apply, sevenCross_apply, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, hc.transpose_crossMatrix, neg_mulVec, neg_dotProduct, dotProduct_comm]
  · rw [sevenCross_apply, hc.mulVec_self]
    rfl
  · rw [sevenCross_apply, sevenCross_apply, mulVec_mulVec, hc.mul_self, sub_mulVec, smul_mulVec,
      one_mulVec, vecMulVec_mulVec, hi, ← real_inner_self_eq_norm_sq, hi]
    ext i
    simp
  · refine ⟨⟨EuclideanSpace.single 2 1, by simp⟩, EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1, EuclideanSpace.single 3 1, by simp [hi],
      by simp [hi], by simp [hi], ?_⟩
    have h : sevenCoeff 0 1 3 = 1 := by decide
    rw [sevenCross_apply, hi]
    simp [crossMatrix, h]

end
