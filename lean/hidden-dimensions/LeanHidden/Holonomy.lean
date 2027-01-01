/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Einstein
import Geomlib.Manifold.Riemannian.Holonomy

/-!
# Closed manifolds with holonomy `G₂`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 7. The holonomy group `holonomy I x` is
defined in `Geomlib/Manifold/Riemannian/Holonomy.lean`, by the parallel transports round the smooth
loops at `x`.

## Main definitions

* `g2Form`, `g2`: the `3`-form and the group `G₂`.
* `IsClosedG2`: closed manifolds with holonomy group `G₂`.
* `IsClosedTorsionFreeG2`: the holonomy group lies in `G₂`.
* `BonanTorsionFree`: the statement that closed manifolds with holonomy in `G₂` are Ricci-flat. It
  is proved in `LeanHidden/G2/Bonan.lean`.

## Main statements

* `g2Form_contraction`: `∑ᵢⱼ φᵢⱼₖ φᵢⱼₗ = 6 δₖₗ`. This fixes the size of the form, but not the group:
  it is also true after a change of the sign of `246`, and then the form belongs to the non-compact
  real form of `G₂`.
* `g2Coeff_cross`: `|u × v|² = |u|² |v|² - ⟪u, v⟫²` for the product `⟪u × v, w⟫ = φ(u, v, w)`, in
  coordinates. It is false after a change of the sign of `246`. So `φ` is the form of the compact
  group `G₂`, for the standard metric. `LeanHidden/G2/Compact.lean` proves with it that the group
  `g2` consists of isometries and is compact.
-/

open Filter Set Metric Bundle Manifold
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-! ### The group `G₂` -/

/-- The triples of the `3`-form of `G₂` in Joyce's coordinates, with signs:
`127 + 136 + 145 + 235 - 246 + 347 + 567`. -/
def g2Triples : List (Fin 7 × Fin 7 × Fin 7 × ℤ) :=
  [(0, 1, 6, 1), (0, 2, 5, 1), (0, 3, 4, 1), (1, 2, 4, 1), (1, 3, 5, -1), (2, 3, 6, 1),
    (4, 5, 6, 1)]

/-- The `3`-form of `G₂`. -/
noncomputable def g2Form (u v w : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  (g2Triples.map fun z => (z.2.2.2 : ℝ) * Matrix.det
    !![u z.1, u z.2.1, u z.2.2.1; v z.1, v z.2.1, v z.2.2.1; w z.1, w z.2.1, w z.2.2.1]).sum

/-- The group `G₂`: the linear maps that preserve the form. -/
def g2 : Set (EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)) :=
  {A | ∀ u v w, g2Form (A u) (A v) (A w) = g2Form u v w}

/-- The coefficients `φᵢⱼₖ` of the form. -/
def g2Coeff (i j k : Fin 7) : ℤ :=
  (g2Triples.map fun z => z.2.2.2 * Matrix.det
    !![if z.1 = i then 1 else 0, if z.2.1 = i then 1 else 0, if z.2.2.1 = i then 1 else 0;
      if z.1 = j then 1 else 0, if z.2.1 = j then 1 else 0, if z.2.2.1 = j then 1 else 0;
      if z.1 = k then 1 else 0, if z.2.1 = k then 1 else 0, if z.2.2.1 = k then 1 else 0]).sum

/-- The values of the form on the standard basis. -/
theorem g2Form_single (i j k : Fin 7) :
    g2Form (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
      g2Coeff i j k := by
  rw [g2Form, g2Coeff, Int.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp_apply, Matrix.det_fin_three, PiLp.single_apply, Matrix.of_apply,
    Matrix.cons_val]
  push_cast
  rfl

/-- `∑ᵢⱼ φᵢⱼₖ φᵢⱼₗ = 6 δₖₗ`. This does not distinguish the form of the compact group `G₂` from the
form of the non-compact one; `g2Coeff_cross` does. -/
theorem g2Form_contraction (k l : Fin 7) :
    ∑ i, ∑ j, g2Coeff i j k * g2Coeff i j l = if k = l then 6 else 0 := by
  revert k l
  decide +kernel

/-- **The identity of the cross product**: `|u × v|² = |u|² |v|² - ⟪u, v⟫²` for the product with
`⟪u × v, w⟫ = φ(u, v, w)`, written for the coefficients and symmetrized. It is the property of the
form of the compact group `G₂`: it is false if the sign of `246` is changed. -/
theorem g2Coeff_cross (i j k l : Fin 7) :
    ∑ m, (g2Coeff i j m * g2Coeff k l m + g2Coeff i l m * g2Coeff k j m) =
      2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
        - (if i = j then 1 else 0) * (if k = l then 1 else 0)
        - (if i = l then 1 else 0) * (if k = j then 1 else 0) := by
  revert i j k l
  decide +kernel

/-! ### Closed manifolds -/

/-- `M` with its metric is a closed connected Riemannian manifold with holonomy group `G₂`. -/
def IsClosedG2 (M : Type*) [MetricSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 7)) M)
    (_ : IsManifold (𝓡 7) ∞ M) (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 7) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
      fun x : M => TangentSpace (𝓡 7) x)
    (_ : IsRiemannianManifold (𝓡 7) M),
    haveI : IsContMDiffRiemannianBundle (𝓡 7) 1 (EuclideanSpace ℝ (Fin 7))
      fun x : M => TangentSpace (𝓡 7) x :=
      .of_le (n := ∞) (by exact_mod_cast le_top)
    ∀ x : M, ∃ e : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) x, ∀ A,
        A ∈ holonomy (𝓡 7) x ↔ ∃ g ∈ g2, ∀ u, A (e u) = e (g u)

/-- A closed manifold with a torsion-free `G₂`-structure: the holonomy group lies in `G₂`. -/
def IsClosedTorsionFreeG2 (M : Type*) [MetricSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ HasRiemannianStructure 7 M
    (∀ x : M, ∃ e : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) x,
      ∀ A ∈ holonomy (𝓡 7) x, ∃ g ∈ g2, ∀ u, A (e u) = e (g u))

theorem IsClosedG2.isClosedTorsionFreeG2 {M : Type*} [MetricSpace M] (h : IsClosedG2 M) :
    IsClosedTorsionFreeG2 M := by
  obtain ⟨h1, h2, i1, i2, i3, i4, i5, h3⟩ := h
  refine ⟨h1, h2, i1, i2, i3, i4, i5, fun x => ?_⟩
  obtain ⟨e, he⟩ := h3 x
  exact ⟨e, fun A hA => (he A).1 hA⟩

universe w

/-- E. Bonan, *Sur des variétés riemanniennes à groupe d'holonomie `G₂` ou `Spin(7)`*, C. R. Acad.
Sci. Paris 262 (1966): a torsion-free `G₂`-structure has a Ricci-flat metric. Proved in
`LeanHidden/G2/Bonan.lean`, `bonanTorsionFree`. -/
def BonanTorsionFree : Prop :=
  ∀ (M : Type w) [MetricSpace M], IsClosedTorsionFreeG2 M → IsClosedRicciFlat 7 M
