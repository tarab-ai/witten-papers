/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.SerreDuality

/-!
# Serre duality for the vector bundles of Mathlib

The theorems of `Geomlib.Hodge.SerreDuality` for a holomorphic vector bundle of Mathlib
(`FiberBundle F V`, `VectorBundle ℂ F V`, `ContMDiffVectorBundle 1 F V 𝓘(ℂ, ℂ)`) over a compact
Riemann surface. `HolomorphicBundle.ofVectorBundle b V` is this bundle in the sense of the library.

* `RiemannSurface.finiteDimensional_contMDiffSection`: **the space of holomorphic sections has
  finite dimension.** The statement uses only definitions of Mathlib.
* `HolomorphicBundle.isSmooth_ofVectorBundle`: the smooth sections are those that are smooth in the
  trivializations of Mathlib.
* `HolomorphicBundle.continuousLinearMapAt_dbar_ofVectorBundle`: in the trivialization the operator
  `∂̄` is `(∂/∂x + i ∂/∂y) / 2`.
* `SerrePair.exists_dbar_ofVectorBundle_eq_iff`: **`∂̄f = β` has a solution if and only if
  `∫ P(β ∧ w) = 0`** for all holomorphic sections `w` of the partner.
* `SerrePair.exists_forall_integral_ofVectorBundle_eq`: every linear functional on the space of
  holomorphic sections of the partner is such an integral.
-/

open Set Filter Module Bundle
open scoped Manifold Topology RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℂ, ℂ)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ F) {f : ∀ x, V x}

/-- The holomorphic sections of Mathlib, as elements of the space `H⁰` of this library. -/
def HolomorphicBundle.ofContMDiffSection {n : WithTop ℕ∞} (hn : n ≠ 0) :
    Cₛ^n⟮𝓘(ℂ, ℂ); F, V⟯ →ₗ[ℂ] (ofVectorBundle b V).sections where
  toFun s := ⟨s, (mem_sections_ofVectorBundle b).2 (s.contMDiff.mdifferentiable hn)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem HolomorphicBundle.ofContMDiffSection_injective {n : WithTop ℕ∞} (hn : n ≠ 0) :
    Function.Injective (ofContMDiffSection (V := V) b hn) := fun _ _ h =>
  ContMDiffSection.ext fun x => congrFun (congrArg Subtype.val h) x

variable (F V) in
/-- **The space of the holomorphic sections of a holomorphic vector bundle of Mathlib has finite
dimension**, if the base is a compact Riemann surface. -/
theorem finiteDimensional_contMDiffSection [CompactSpace M] [T2Space M] [FiniteDimensional ℂ F]
    {n : WithTop ℕ∞} (hn : n ≠ 0) : FiniteDimensional ℂ Cₛ^n⟮𝓘(ℂ, ℂ); F, V⟯ :=
  .of_injective _ (HolomorphicBundle.ofContMDiffSection_injective (finBasis ℂ F) hn)

/-- **The smooth sections** of a holomorphic vector bundle of Mathlib are those which are smooth in
the trivializations. -/
theorem HolomorphicBundle.isSmooth_ofVectorBundle : (ofVectorBundle b V).IsSmooth f ↔
    ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞
      (fun z => (trivializationAt F V x ⟨z, f z⟩).2) x := by
  have : FiniteDimensional ℂ F := .of_basis b
  refine isSmooth_iff.trans (forall_congr' fun x => ?_)
  have h1 (i : ι) : (ofVectorBundle b V).coord x f i =ᶠ[𝓝 x]
      fun z => b.repr (trivializationAt F V x ⟨z, f z⟩).2 i :=
    eventually_of_mem ((trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x)) fun z hz => by
        change b.equivFun ((trivializationAt F V x).continuousLinearMapAt ℂ z (f z)) i = _
        rw [(trivializationAt F V x).continuousLinearMapAt_apply_of_mem ℂ hz]
        rfl
  constructor
  · intro h
    have h2 : (fun z => (trivializationAt F V x ⟨z, f z⟩).2) = fun z =>
        ∑ i, b.repr (trivializationAt F V x ⟨z, f z⟩).2 i • b i :=
      funext fun z => (b.sum_repr _).symm
    rw [h2]
    exact contMDiffAt_finsetSum fun i _ => (((ContinuousLinearMap.toSpanSingleton ℂ
      (b i)).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x
        ((h i).congr_of_eventuallyEq (h1 i).symm))
  · exact fun h i => (((b.coord i).toContinuousLinearMap.restrictScalars
      ℝ).contDiff.contMDiff.contMDiffAt.comp x h).congr_of_eventuallyEq (h1 i)

/-- **The operator `∂̄` of a holomorphic vector bundle of Mathlib**: if `g` is the section `f` in
the trivialization at `x`, then the value of `∂̄f` at the real tangent vector `1` is
`(∂g/∂x + i ∂g/∂y) / 2`. This is the value at `∂/∂z̄`, as `∂̄f` is a form of type `(0, 1)`. -/
theorem HolomorphicBundle.continuousLinearMapAt_dbar_ofVectorBundle
    (hf : (ofVectorBundle b V).IsSmooth f) (x : M) :
    (trivializationAt F V x).continuousLinearMapAt ℂ x
      ((ofVectorBundle b V).dbar f x (tangentOne x)) =
        (2⁻¹ : ℂ) • (mvfderiv 𝓘(ℝ, ℂ) (fun z => (trivializationAt F V x ⟨z, f z⟩).2) x (1 : ℂ) +
          Complex.I • mvfderiv 𝓘(ℝ, ℂ) (fun z => (trivializationAt F V x ⟨z, f z⟩).2) x
            Complex.I) := by
  have : FiniteDimensional ℂ F := .of_basis b
  set g : M → F := fun z => (trivializationAt F V x ⟨z, f z⟩).2
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) g x :=
    ((isSmooth_ofVectorBundle b).1 hf x).mdifferentiableAt (by simp)
  refine b.equivFun.injective (funext fun i => ?_)
  -- the coordinate with the number `i` as a linear functional over the real numbers
  let L : F →L[ℝ] ℂ := (b.coord i).toContinuousLinearMap.restrictScalars ℝ
  have h1 : (ofVectorBundle b V).coord x f i =ᶠ[𝓝 x] L ∘ g :=
    eventually_of_mem ((trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x)) fun z hz => by
        change b.equivFun ((trivializationAt F V x).continuousLinearMapAt ℂ z (f z)) i = _
        rw [(trivializationAt F V x).continuousLinearMapAt_apply_of_mem ℂ hz]
        rfl
  have h2 (v : ℂ) : mvfderiv 𝓘(ℝ, ℂ) (L ∘ g) x v = L (mvfderiv 𝓘(ℝ, ℂ) g x v) := by
    refine (mvfderiv_comp_apply x L.mdifferentiableAt hg v).trans ?_
    exact congrArg (fun A : F →L[ℝ] ℂ => A (mvfderiv 𝓘(ℝ, ℂ) g x v)) L.mfderiv_eq
  change ((ofVectorBundle b V).frame x).coeff x _ i = _
  rw [dbar_apply_one, ((ofVectorBundle b V).frame x).coeff_sum
    ((ofVectorBundle b V).mem_baseSet x), RiemannSurface.dbar_congr h1, dbar_apply]
  have h3 : tangentI x (1 : ℂ) = Complex.I := mul_one Complex.I
  have h4 : (2⁻¹ : ℂ) * (mvfderiv 𝓘(ℝ, ℂ) (L ∘ g) x (1 : ℂ) +
      Complex.I * mvfderiv 𝓘(ℝ, ℂ) (L ∘ g) x Complex.I) =
        b.coord i ((2⁻¹ : ℂ) • (mvfderiv 𝓘(ℝ, ℂ) g x (1 : ℂ) +
          Complex.I • mvfderiv 𝓘(ℝ, ℂ) g x Complex.I)) := by
    rw [h2, h2, map_smul, map_add, map_smul]
    rfl
  exact (congrArg (fun w => (2⁻¹ : ℂ) * (mvfderiv 𝓘(ℝ, ℂ) (L ∘ g) x (1 : ℂ) +
    Complex.I * mvfderiv 𝓘(ℝ, ℂ) (L ∘ g) x w)) h3).trans h4

/-! ### Serre duality -/

variable [CompactSpace M] [T2Space M] {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {F' : Type*}
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] (b' : Basis ι' ℂ F') {V' : M → Type*}
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle 1 F' V' 𝓘(ℂ, ℂ)]

variable {b b'} in
/-- **The condition for `∂̄f = β`** for bundles of Mathlib: there is a section `f` of `V`, smooth in
the trivializations, with `∂̄f = β` if and only if `∫ P(β ∧ w) = 0` for all holomorphic sections `w`
of `V'`. -/
theorem SerrePair.exists_dbar_ofVectorBundle_eq_iff
    (P : SerrePair (.ofVectorBundle b V) (.ofVectorBundle b' V')) {β : ZeroOneForm V}
    (hβ : (HolomorphicBundle.ofVectorBundle b V).IsSmoothForm β) :
    (∃ f, (∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ (fun z => (trivializationAt F V x ⟨z, f z⟩).2) x) ∧
      (HolomorphicBundle.ofVectorBundle b V).dbar f = β) ↔
      ∀ w, MDifferentiable 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F')) (fun x => TotalSpace.mk' F' x (w x)) →
        integral (P.wedge β w) = 0 := by
  simp only [← HolomorphicBundle.isSmooth_ofVectorBundle b,
    ← HolomorphicBundle.mem_sections_ofVectorBundle b']
  exact P.exists_dbar_eq_iff hβ

variable {b b'} in
/-- **Every linear functional** on the space of the holomorphic sections of `V'` is
`w ↦ ∫ P(β ∧ w)` for a smooth `(0,1)`-form `β` with values in `V`. -/
theorem SerrePair.exists_forall_integral_ofVectorBundle_eq
    (P : SerrePair (.ofVectorBundle b V) (.ofVectorBundle b' V')) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (ℓ : Cₛ^n⟮𝓘(ℂ, ℂ); F', V'⟯ →ₗ[ℂ] ℂ) :
    ∃ β, (HolomorphicBundle.ofVectorBundle b V).IsSmoothForm β ∧
      ∀ w : Cₛ^n⟮𝓘(ℂ, ℂ); F', V'⟯, integral (P.wedge β w) = ℓ w := by
  let L := HolomorphicBundle.ofContMDiffSection (V := V') b' hn
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (HolomorphicBundle.ofContMDiffSection_injective b' hn))
  obtain ⟨β, hβ, h⟩ := P.exists_forall_integral_eq (ℓ ∘ₗ g)
  exact ⟨β, hβ, fun w => (h (L w)).trans (congrArg ℓ (LinearMap.congr_fun hg w))⟩

end RiemannSurface
