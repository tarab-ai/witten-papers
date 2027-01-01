/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Volume
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Curvature, gradient and Laplacian of a Riemannian manifold

The definitions use the Levi-Civita connection of Mathlib.
-/

open Set Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

noncomputable section

section curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

open CovariantDerivative VectorField

/-- `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z` for vector fields, with the Levi-Civita
connection of Mathlib. (`cov Z x v` is `∇_v Z` at `x`.) -/
def curvatureField (X Y Z : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (Y y)) x (X x)
    - leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (X y)) x (Y x)
    - leviCivitaConnection I M Z x (mlieBracket I X Y x)

/-- The curvature tensor at a point: the vectors are extended to vector fields that are constant
in the trivialization at `x`. -/
def curvatureAt (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  curvatureField I (FiberBundle.extend E u) (FiberBundle.extend E v) (FiberBundle.extend E w) x

instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)

/-- The Ricci tensor `Ric(v, w) = ∑ ⟪R(eᵢ, v) w, eᵢ⟫` for an orthonormal basis `eᵢ`. -/
def ricciAt (x : M) (v w : TangentSpace I x) : ℝ :=
  ∑ i, inner ℝ (curvatureAt I x (stdOrthonormalBasis ℝ (TangentSpace I x) i) v w)
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)

/-- The gradient of a function. -/
def gradAt (f : M → ℝ) (x : M) : TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mfderiv I 𝓘(ℝ, ℝ) f x)

/-- The Hessian `Hess f (u, v) = ⟪∇_u grad f, v⟫`. -/
def hessAt (f : M → ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  inner ℝ (CovariantDerivative.leviCivitaConnection I M (gradAt I f) x u) v

/-- The Laplacian `tr Hess f` (the sign of calculus, `Δ = ∑ ∂ᵢ²`). -/
def laplaceAt (f : M → ℝ) (x : M) : ℝ :=
  ∑ i, hessAt I f x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)

variable (M)

/-- `Ric ≥ 0`. -/
def RicciNonneg : Prop := ∀ (x : M) (v : TangentSpace I x), 0 ≤ ricciAt I x v v

/-- `Ric = 0`. -/
def RicciFlat : Prop := ∀ (x : M) (v w : TangentSpace I x), ricciAt I x v w = 0

/-- All sectional curvatures are `≥ 0`. -/
def SectionalNonneg : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), 0 ≤ inner ℝ (curvatureAt I x u v v) u

end curvature

/-- `M` with its metric is a closed connected smooth Riemannian manifold of dimension `n` with
`Ric ≥ 0`: compact, connected, and the distance is that of a smooth Riemannian metric with
`Ric ≥ 0`. -/
def IsClosedRicciNonneg (n : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M) (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsRiemannianManifold (𝓡 n) M), RicciNonneg (𝓡 n) M
