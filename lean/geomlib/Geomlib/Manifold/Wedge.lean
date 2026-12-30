/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Wedge
import Geomlib.Manifold.ExtDeriv

/-!
# The wedge product of forms on a manifold

Let `𝕜` be `ℝ` or `ℂ`, and let `F` be a normed space over `𝕜`. The product `η ∧ u` of a form `η` of
degree `p` with values in `𝕜` and a form `u` of degree `n` with values in `F` is defined at every
point by the product of alternating maps in `Geomlib.Forms.Wedge`. In a chart its expression is the
product of the expressions.

## Main definitions

* `mwedge η u`: the product, of degree `n + p`.
* `mcastDegree`: a form of degree `a` as a form of degree `b = a`.

## Main results

* `ContMDiffFormOn.mwedge`: the product of two forms of class `C^k` is of class `C^k`.
* `mextDeriv_mwedge`: the rule of Leibniz `d (η ∧ u) = dη ∧ u + (-1) ^ p η ∧ du`.
-/

open ContinuousAlternatingMap (wedge wedgeL castDegree)

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n p : ℕ}

/-- A form of degree `a` as a form of degree `b = a`. -/
noncomputable def mcastDegree {a b : ℕ} (h : a = b)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin a]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin b]→L[ℝ] F :=
  (castDegree h (u x : E [⋀^Fin a]→L[ℝ] F) : E [⋀^Fin b]→L[ℝ] F)

theorem mcastDegree_rfl (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    mcastDegree rfl u = u := rfl

theorem formInChart_mcastDegree {a b : ℕ} (h : a = b) (e : OpenPartialHomeomorph M E)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin a]→L[ℝ] F) (y : E) :
    formInChart I e (mcastDegree h u) y = castDegree h (formInChart I e u y) := by
  subst h
  rfl

theorem ContMDiffFormOn.mcastDegree {a b : ℕ} (h : a = b)
    {u : ∀ x : M, TangentSpace I x [⋀^Fin a]→L[ℝ] F} {k : WithTop ℕ∞} {O : Set M}
    (hu : ContMDiffFormOn I k u O) : ContMDiffFormOn I k (_root_.mcastDegree h u) O := by
  subst h
  exact hu

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {η : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] 𝕜} {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

/-- **The wedge product** `η ∧ u` of a form with values in `𝕜` and a form with values in `F`. -/
noncomputable def mwedge (η : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] 𝕜)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin (n + p)]→L[ℝ] F :=
  (wedge (η x : E [⋀^Fin p]→L[ℝ] 𝕜) (u x : E [⋀^Fin n]→L[ℝ] F) : E [⋀^Fin (n + p)]→L[ℝ] F)

/-- The expression of the product in a chart is the product of the expressions. -/
theorem formInChart_mwedge (e : OpenPartialHomeomorph M E)
    (η : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] 𝕜)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (y : E) :
    formInChart I e (mwedge η u) y = wedge (formInChart I e η y) (formInChart I e u y) :=
  ContinuousAlternatingMap.wedge_compContinuousLinearMap (E := E) (E' := E) _ _ _

/-- The product of two forms of class `C^k` is of class `C^k`. -/
theorem ContMDiffFormOn.mwedge {k : WithTop ℕ∞} {O : Set M} (hη : ContMDiffFormOn I k η O)
    (hu : ContMDiffFormOn I k u O) : ContMDiffFormOn I k (_root_.mwedge η u) O := fun e he =>
  ((wedgeL E F n 𝕜 p).isBoundedBilinearMap.contDiff.comp_contDiffOn
    ((hη e he).prodMk (hu e he))).congr fun y _ => formInChart_mwedge e η u y

/-- The product is differentiable where the factors are. -/
theorem MDifferentiableFormAt.mwedge {x : M}
    (hη : MDifferentiableFormAt I η x) (hu : MDifferentiableFormAt I u x) :
    MDifferentiableFormAt I (_root_.mwedge η u) x := by
  have h := ((wedgeL E F n 𝕜 p).hasFDerivAt_of_bilinear hη.hasFDerivAt
    hu.hasFDerivAt).differentiableAt
  exact h.congr_of_eventuallyEq (.of_forall (formInChart_mwedge (interiorChartAt I x) η u))

/-- **The rule of Leibniz** `d (η ∧ u) = dη ∧ u + (-1) ^ p η ∧ du`, where `p` is the degree
of `η`. -/
theorem mextDeriv_mwedge [IsManifold I ∞ M] [BoundarylessManifold I M] {x : M}
    (hη : MDifferentiableFormAt I η x) (hu : MDifferentiableFormAt I u x) :
    mextDeriv I (mwedge η u) x = mwedge (mextDeriv I η) u x +
      (-1 : ℝ) ^ p • mcastDegree (by lia) (mwedge η (mextDeriv I u)) x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  have hy := (interiorChartAt I x).map_source hx
  refine (mextDeriv_eq_iff (η := fun x => mwedge (mextDeriv I η) u x +
      (-1 : ℝ) ^ p • mcastDegree (by lia) (mwedge η (mextDeriv I u)) x) hg hx).2 ?_
  rw [show formInChart I (interiorChartAt I x) (mwedge η u) = fun y => wedge
    (formInChart I (interiorChartAt I x) η y) (formInChart I (interiorChartAt I x) u y) from
      funext (formInChart_mwedge _ η u)]
  refine (extDeriv_wedge hη hu).trans ?_
  rw [formInChart_add, Pi.add_apply, formInChart_smul (χ := fun _ => (-1 : ℝ) ^ p),
    formInChart_mcastDegree, formInChart_mwedge, formInChart_mwedge, formInChart_mextDeriv hg _ hy,
    formInChart_mextDeriv hg _ hy]
