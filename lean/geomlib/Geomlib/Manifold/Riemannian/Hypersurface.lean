/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Curvature

/-!
# Hypersurfaces of a Riemannian manifold

Closed embedded hypersurfaces, minimal hypersurfaces, and domains with smooth boundary, by local
equations `f = 0`.
-/

open Set Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

noncomputable section

section hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- `f` is a smooth function on the open set `U` with `S ∩ U = {f = 0}` and `df ≠ 0` on `U`. -/
structure IsLocalEquation (S U : Set M) (f : M → ℝ) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U
  eq_zero : ∀ x ∈ U, x ∈ S ↔ f x = 0
  mfderiv_ne : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0

/-- A closed embedded smooth hypersurface; it may be disconnected or one-sided. -/
def IsHypersurface (S : Set M) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∃ U f, x ∈ U ∧ IsLocalEquation I S U f

/-- **Minimal**: the mean curvature `div (grad f / |grad f|)` of `S = {f = 0}` vanishes on `S`, that
is `|grad f|² Δf = Hess f (grad f, grad f)`, for all local equations `f`. -/
def IsMinimal (S : Set M) : Prop :=
  ∀ U f, IsLocalEquation I S U f → ∀ x ∈ S ∩ U,
    ‖gradAt I f x‖ ^ 2 * laplaceAt I f x = hessAt I f x (gradAt I f x) (gradAt I f x)

/-- `D` is a closed domain with the smooth boundary `S`, on one side of each piece of `S`. -/
def IsDomainWithBoundary (D S : Set M) : Prop :=
  IsClosed D ∧ frontier D = S ∧
    ∀ x ∈ S, ∃ U f, x ∈ U ∧ IsLocalEquation I S U f ∧ ∀ y ∈ U, y ∈ D ↔ f y ≤ 0

end hypersurface
