/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicUnique
import Geomlib.Manifold.Riemannian.PolarCoordinates

/-!
# A geodesic in the opposite direction

## Main statements

* `IsGeodesic.reverse`: `t ↦ γ(a - t)` is a geodesic, if `γ` is one.
* `IsExpAt.exists_reverse`: the vectors at `p` that the exponential map sends to `x` correspond to
  the vectors at `x` that the exponential map at `x` sends to `p`.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

section reverse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The velocity of the curve in the opposite direction. -/
theorem velocity_reverse {γ : ℝ → M} (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) γ) (a t : ℝ) :
    velocity (𝓡 n) (fun t => γ (a - t)) t = -velocity (𝓡 n) γ (a - t) := by
  have h1 : HasDerivAt (fun t : ℝ => a - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub a
  have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) t (hγ (a - t))
    h1.differentiableAt.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a - t) t (1 : ℝ) = (-1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).trans h1.deriv
  refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (γ (a - t)) => L 1) h2).trans ?_
  refine (congrArg (fun u : ℝ => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (a - t) u) h3).trans ?_
  exact (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (a - t)).map_neg (1 : ℝ)

variable [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- **A geodesic in the opposite direction.** -/
theorem IsGeodesic.reverse {γ : ℝ → M} (hγ : IsGeodesic (𝓡 n) γ) (a : ℝ) :
    IsGeodesic (𝓡 n) fun t => γ (a - t) := by
  have hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) γ := hγ.1.mdifferentiable (by simp)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a - t) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub a
  refine ⟨hγ.1.comp (contDiff_const.sub contDiff_id).contMDiff, fun X hX t _ => ?_⟩
  have h2 := ((hγ.2 X hX (a - t) (mem_univ _)).hasDerivAt univ_mem).scomp t (h1 t)
  have h3 := h2.fun_neg
  simp only [velocity_reverse hd]
  refine HasDerivAt.hasDerivWithinAt ?_
  simp only [inner_neg_left, map_neg, inner_neg_right, neg_neg]
  refine h3.congr_deriv ?_
  simp

end reverse

section exp

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] {p x : M} {e : TangentSpace (𝓡 n) p → M}
  {e' : TangentSpace (𝓡 n) x → M}

/-- **The geodesics from `p` to `x` and from `x` to `p`**: a vector `w` at `p` with `e w = x`
corresponds to a vector of the same length at `x` that the exponential map at `x` sends to `p`. -/
theorem IsExpAt.exists_reverse (he : IsExpAt (𝓡 n) p e) (he' : IsExpAt (𝓡 n) x e') :
    ∃ ρ : TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) x, InjOn ρ {w | e w = x} ∧
      ∀ w, e w = x → ‖ρ w‖ = ‖w‖ ∧ e' (ρ w) = p := by
  let ρ : TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) x := fun w =>
    (show EuclideanSpace ℝ (Fin n) from -velocity (𝓡 n) (fun t : ℝ => e (t • w)) (1 - 0))
  have key : ∀ w, e w = x → (fun t : ℝ => e ((1 - t) • w)) = fun t : ℝ => e' (t • ρ w) :=
    fun w hw => by
      refine ((he.isGeodesic w).reverse 1).eq_of_velocity_eq (he'.isGeodesic (ρ w)) ?_ ?_
      · simp [hw, he'.map_zero]
      · refine Eq.trans ?_ (he'.velocity_zero (ρ w)).symm
        exact velocity_reverse ((he.isGeodesic w).1.mdifferentiable (by simp)) 1 0
  refine ⟨ρ, fun w₁ h1 w₂ h2 h12 => ?_, fun w hw => ⟨?_, ?_⟩⟩
  · have h3 : (fun t : ℝ => e ((1 - t) • w₁)) = fun t : ℝ => e ((1 - t) • w₂) := by
      rw [key w₁ h1, key w₂ h2, h12]
    have h4 : (fun t : ℝ => e (t • w₁)) = fun t : ℝ => e (t • w₂) := by
      funext t
      simpa using congrFun h3 (1 - t)
    refine (he.velocity_zero w₁).symm.trans (Eq.trans ?_ (he.velocity_zero w₂))
    exact congrArg (fun γ : ℝ → M => (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0)) h4
  · have h1 : ‖velocity (𝓡 n) (fun t : ℝ => e ((1 - t) • w)) 1‖ = ‖ρ w‖ :=
      (congrArg (fun γ : ℝ → M => ‖velocity (𝓡 n) γ 1‖) (key w hw)).trans
        (he'.norm_velocity (ρ w) 1)
    have h2 := velocity_reverse (n := n) ((he.isGeodesic w).1.mdifferentiable (by simp)) 1 1
    exact h1.symm.trans ((congrArg norm h2).trans ((norm_neg _).trans (he.norm_velocity w _)))
  · have h1 := congrFun (key w hw) 1
    simpa [he.map_zero] using h1.symm

end exp

end
