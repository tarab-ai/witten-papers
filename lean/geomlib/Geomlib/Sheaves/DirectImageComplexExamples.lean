/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DeRhamComparisonExamples
import Geomlib.Sheaves.DirectImageComplex

/-!
# The direct image of the constant sheaf: the circle over a point

Let `h` be the map from the circle to a point. The complex `h_* Ω^•` of the global forms on the
circle is the direct image of the constant sheaf `ℝ`, and the product with `dθ` is a morphism of
degree `1` from this complex to itself in the derived category.

* `DeRhamSheaf.pushforwardCocycle_circle_ne_zero`: this morphism is not zero.
* `DeRhamSheaf.pushforwardCocycle_circle_exact_eq_zero`: for an exact form in the place of `dθ` this
  morphism is zero.
-/

open CategoryTheory TopologicalSpace Module DerivedCategory Set
open scoped Manifold
open HodgeExamples MetricExamples

universe w

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace DeRhamSheaf

/-- The map from the circle to a point. -/
noncomputable def circleToPoint : TopCat.of Circle ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom (.const _ PUnit.unit)

/-- The form `dθ` on the circle as a closed form. -/
noncomputable def dTheta : closedForms (𝓡 1) ℝ 1 ℝ (isOpen_univ (X := Circle)) :=
  ⟨_, contMDiffFormOn_circleForm, fun x _ => congrFun mextDeriv_circleForm_eq_zero x⟩

variable [∀ Z : TopCat.{0}, HasDerivedCategory.{w} (ModuleSheaf ℝ Z)]

/-- The complex of the global forms on the circle is the direct image of the constant sheaf. -/
theorem isDirectImage_circle :
    ModuleSheaf.IsDirectImage circleToPoint (formsCounit (𝓡 1) ℝ ℝ circleToPoint) :=
  isDirectImage_forms circleToPoint

/-- **The circle over a point**: the product with `dθ` acts on the direct image of the constant
sheaf `ℝ` by a morphism of degree `1` that is not zero. -/
theorem pushforwardCocycle_circle_ne_zero :
    (ModuleSheaf.pushforwardCocycle circleToPoint (wedgeCocycle ℝ dTheta)).derivedClass ≠ 0 :=
  fun h => of_circleForm_ne_zero ((pushforwardCocycle_wedgeCocycle_eq_zero_iff _ dTheta).1 h)

/-- The product with an exact form acts on the direct image by zero. -/
theorem pushforwardCocycle_circle_exact_eq_zero
    {α : ∀ x : Circle, TangentSpace (𝓡 1) x [⋀^Fin 0]→L[ℝ] ℝ}
    (η : closedForms (𝓡 1) ℝ 1 ℝ (isOpen_univ (X := Circle)))
    (hα : ContMDiffFormOn (𝓡 1) ∞ α univ) (h : ∀ x ∈ univ, mextDeriv (𝓡 1) α x = η.1 x) :
    (ModuleSheaf.pushforwardCocycle circleToPoint (wedgeCocycle ℝ η)).derivedClass = 0 :=
  (pushforwardCocycle_wedgeCocycle_eq_zero_iff _ η).2
    (DeRhamCohomologyOn.mk_succ_eq_zero_iff.2 ⟨α, hα, h⟩)

end DeRhamSheaf
