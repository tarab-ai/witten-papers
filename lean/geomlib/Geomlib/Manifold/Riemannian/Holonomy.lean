/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicExamples
import Geomlib.Manifold.Riemannian.ParallelTransport

/-!
# The holonomy group

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

The holonomy group at a point `x` is the set of the parallel transports round the smooth loops at
`x`. Parallel fields are those of `IsParallelOn`, on the interval `[0, 1]`: `V` is parallel along
`c`, if `d/dt ⟪V, Z⟫ = ⟪V, ∇_{c'} Z⟫` for all smooth vector fields `Z`.

## Main definitions

* `holonomy I x`: the holonomy group, as a set of linear maps of the tangent space at `x`.

## Main statements

* `isParallelOn_const_curve`, `one_mem_holonomy`: the constant loop gives the identity.
* `norm_apply_of_mem_holonomy`: the elements of the holonomy group are isometries.
* `exists_mem_holonomy_of_loop`: in a compact manifold every smooth loop gives an element.
* `holonomy_vectorSpace`: the holonomy group of a Euclidean space is trivial.
-/

open Set Bundle Manifold CovariantDerivative
open scoped Manifold ContDiff

noncomputable section

section definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- The holonomy group at `x`: the parallel transports round the smooth loops at `x`. (A loop may
stand still for a time, so loops with corners give nothing new.) -/
def holonomy (x : M) : Set (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  {A | ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ ∃ (h0 : c 0 = x) (h1 : c 1 = x),
    ∀ v : TangentSpace I x, ∃ V : ∀ t, TangentSpace I (c t),
      IsParallelOn I c V (Icc 0 1) ∧ h0 ▸ V 0 = v ∧ h1 ▸ V 1 = A v}

/-- A constant field along a constant curve is parallel. -/
theorem isParallelOn_const_curve (x : M) (v : TangentSpace I x) (s : Set ℝ) :
    IsParallelOn I (fun _ : ℝ => x) (fun _ => v) s := by
  intro Z _ t _
  have h : velocity I (fun _ : ℝ => x) t = 0 := by
    rw [velocity, mfderiv_const]
    rfl
  rw [h, map_zero, inner_zero_right]
  exact hasDerivWithinAt_const t s (inner ℝ v (Z x))

/-- The constant loop gives the identity. -/
theorem one_mem_holonomy (x : M) : ContinuousLinearMap.id ℝ (TangentSpace I x) ∈ holonomy I x :=
  ⟨fun _ => x, contMDiff_const, rfl, rfl, fun v =>
    ⟨fun _ => v, isParallelOn_const_curve I x v _, rfl, rfl⟩⟩

end definitions

section smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] {x : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
private theorem norm_cast_eq {a : M} (h : a = x) (v : TangentSpace I a) :
    ‖(h ▸ v : TangentSpace I x)‖ = ‖v‖ := by
  subst h
  rfl

/-- The elements of the holonomy group are isometries. -/
theorem norm_apply_of_mem_holonomy [T2Space M] {A : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : A ∈ holonomy I x) (v : TangentSpace I x) : ‖A v‖ = ‖v‖ := by
  obtain ⟨c, hc, h0, h1, h⟩ := hA
  obtain ⟨V, hV, hV0, hV1⟩ := h v
  rw [← hV1, ← hV0, norm_cast_eq, norm_cast_eq, hV.norm_eq hc (right_mem_Icc.2 zero_le_one)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
private theorem exists_cast_map {a b : M} (ha : a = x) (hb : b = x)
    (P : TangentSpace I a →ₗᵢ[ℝ] TangentSpace I b) :
    ∃ A : TangentSpace I x →L[ℝ] TangentSpace I x, ∀ v, ∃ v' : TangentSpace I a,
      ha ▸ v' = v ∧ hb ▸ P v' = A v := by
  subst ha
  subst hb
  exact ⟨P.toContinuousLinearMap, fun v => ⟨v, rfl, rfl⟩⟩

/-- In a compact manifold the parallel transport round every smooth loop is an element of the
holonomy group. -/
theorem exists_mem_holonomy_of_loop [T2Space M] [CompactSpace M] {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (h0 : c 0 = x) (h1 : c 1 = x) :
    ∃ A ∈ holonomy I x, ∀ v : TangentSpace I x, ∃ V : ∀ t, TangentSpace I (c t),
      IsParallelOn I c V (Icc 0 1) ∧ h0 ▸ V 0 = v ∧ h1 ▸ V 1 = A v := by
  obtain ⟨P, hP⟩ := exists_parallelTransport (I := I) hc
  obtain ⟨A, hA⟩ := exists_cast_map h0 h1 P
  have h : ∀ v : TangentSpace I x, ∃ V : ∀ t, TangentSpace I (c t),
      IsParallelOn I c V (Icc 0 1) ∧ h0 ▸ V 0 = v ∧ h1 ▸ V 1 = A v := fun v => by
    obtain ⟨v', h2, h3⟩ := hA v
    obtain ⟨V, hV, hV0, hV1⟩ := hP v'
    exact ⟨V, hV, by rw [hV0, h2], by rw [hV1, h3]⟩
  exact ⟨A, ⟨c, hc, h0, h1, h⟩, h⟩

end smooth

/-- **The holonomy group of a Euclidean space is trivial**: the parallel fields are constant. -/
theorem holonomy_vectorSpace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p : V) :
    holonomy 𝓘(ℝ, V) p = {ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) p)} := by
  refine Subset.antisymm (fun A hA => ContinuousLinearMap.ext fun v => ?_)
    (singleton_subset_iff.2 (one_mem_holonomy _ p))
  obtain ⟨c, hc, rfl, h1, h⟩ := hA
  obtain ⟨W, hW, hW0, hW1⟩ := h v
  have h2 : W 1 = v := hW.eq_of_zero hc
    (isParallelOn_const (hc.contDiff.differentiable (by simp)) v (Icc 0 1)) hW0
      (right_mem_Icc.2 zero_le_one)
  have h3 : ∀ (q : V) (h : c 1 = q) (w : TangentSpace 𝓘(ℝ, V) (c 1)),
      (show V from (h ▸ w : TangentSpace 𝓘(ℝ, V) q)) = (show V from w) := by
    rintro q rfl w
    rfl
  exact hW1.symm.trans ((h3 _ h1 (W 1)).trans h2)

end
