/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConeHolonomy
import LeanHidden.Holonomy

/-!
# Cones with holonomy in `G₂`

Context (true and complete): pure mathematics and mathematical physics. Nothing here concerns cryptography
or security.

Paper: `hidden-dimensions.tex`, Theorem 7.1 (ii).

## Main definitions

* `HasG2ConeHolonomy I k z`: the holonomy group of `ℝᵏ × C(Z)` at `z` lies in `G₂`.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff

noncomputable section

section definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I 2 Z]
  [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : Z => TangentSpace I x)]

/-- The holonomy group of `ℝᵏ × C(Z)` at `z` lies in `G₂`: the maps `id ⊕ A` with
`A ∈ coneHolonomy I z`, for a suitable frame. -/
def HasG2ConeHolonomy (k : ℕ) (z : Z) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × ConeTangent I z),
    ∀ A ∈ coneHolonomy I z, ∃ g ∈ g2, ∀ a w,
      e (g (e.symm (WithLp.toLp 2 (a, w)))) = WithLp.toLp 2 (a, A w)

end definitions

end
