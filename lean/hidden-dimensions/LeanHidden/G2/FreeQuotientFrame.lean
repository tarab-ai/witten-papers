/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.SphereCone
import Geomlib.Spectral.SphereFreeQuotient

/-!
# The group `Γ` as holonomy of the cone over `S^m / Γ`

Context (true and complete): pure mathematics and mathematical physics. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii), the rows of the table where the
last cone is `ℝᵏ × ℝ^{m+1} / Γ`.

## Main statements

* `IsFreeQuotient.exists_frame`: for a frame `e` of the tangent space of the cone over `S^m / Γ` the
  maps `e g e⁻¹`, `g ∈ Γ`, are parallel transports.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff

noncomputable section

variable {m : ℕ} {Z : Type*} [MetricSpace Z]
  {Γ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))}
  {q : RoundSphere m → Z}

/-- The projection `S^m → S^m / Γ` is invariant under `Γ`. -/
theorem IsFreeQuotient.map_eq (hq : IsFreeQuotient Γ q)
    {g : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))} (hg : g ∈ Γ)
    (x : RoundSphere m) : q (UnitSphere.map g x) = q x :=
  hq.isMetricQuotient.apply_eq (Subgroup.mem_map_of_mem UnitSphere.mapHom hg) x

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [IsManifold (𝓡 m) ∞ Z]
  [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    fun x : Z => TangentSpace (𝓡 m) x]

/-- **The elements of `Γ` are parallel transports of the cone over `S^m / Γ`.** -/
theorem IsFreeQuotient.exists_frame (hm : 2 ≤ m) (hq : IsFreeQuotient Γ q)
    (hl : IsLocalRiemannianIsometry (𝓡 m) (𝓡 m) q) (z : Z) :
    ∃ e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] ConeTangent (𝓡 m) z,
      ∀ g ∈ Γ, ∃ A ∈ coneHolonomy (𝓡 m) z, ∀ v, A (e v) = e (g v) := by
  obtain ⟨x, rfl⟩ := hq.surjective z
  exact ⟨hl.coneFrame x, fun g hg =>
    UnitSphere.exists_mem_coneHolonomy (by omega) hl (hq.map_eq hg) x⟩

end
