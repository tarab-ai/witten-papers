/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamExamples
import Geomlib.Sheaves.DeRhamWedge

/-!
# Examples for the product of forms and the composition of shifted morphisms

The torus with the forms `dθ₁` and `dθ₂`, both of degree 1. This tests the order of the factors and
the sign of the convention in `Geomlib.Sheaves.DeRhamWedge` in odd degree.

* `DeRhamSheaf.of_torusForm_ne_zero`: the class of `dθ₁ ∧ dθ₂` is not zero, by Stokes' theorem.
* `DeRhamSheaf.wedgeClass_dSnd_comp_dFst`: `[dθ₂].comp [dθ₁]` is the class of `dθ₁ ∧ dθ₂`, and
  `DeRhamSheaf.wedgeClass_dSnd_comp_dFst_ne_zero`: it is not zero.
* `DeRhamSheaf.wedgeClass_dFst_comp_dSnd`: `[dθ₁].comp [dθ₂]` is its negative.
* `DeRhamSheaf.deRhamMap_torusForm`: the same for de Rham's map on the open set `⊤`.
-/

open CategoryTheory TopologicalSpace Module DerivedCategory Set MeasureTheory Bundle
open scoped Manifold ManifoldOrientation
open HodgeExamples MetricExamples
open ContinuousAlternatingMap (oneWedge wedge_ofSubsingleton)

universe w

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)

namespace DeRhamSheaf

/-- The form `dθ₁` on the torus. -/
noncomputable def dFst : closedForms 𝓣 ℝ 1 ℝ (isOpen_univ (X := Circle × Circle)) :=
  ⟨_, contMDiffFormOn_angleForm contMDiff_fst, fun x _ =>
    congrFun (mextDeriv_angleForm_eq_zero contMDiff_fst) x⟩

/-- The form `dθ₂` on the torus. -/
noncomputable def dSnd : closedForms 𝓣 ℝ 1 ℝ (isOpen_univ (X := Circle × Circle)) :=
  ⟨_, contMDiffFormOn_angleForm contMDiff_snd, fun x _ =>
    congrFun (mextDeriv_angleForm_eq_zero contMDiff_snd) x⟩

/-- The product of `dθ₁` and `dθ₂` is the form `dθ₁ ∧ dθ₂` of the library. -/
theorem mwedge_dFst_dSnd : mwedge dFst.1 dSnd.1 = torusForm := by
  funext z
  let L := ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓣 z) ℝ (0 : Fin 1)
  refine Eq.trans ?_ (wedge_ofSubsingleton
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (L.symm (angleForm Prod.fst z))
      (angleForm Prod.snd z))
  exact congrArg (fun η => ContinuousAlternatingMap.wedge
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) η (angleForm Prod.snd z))
      (L.apply_symm_apply (angleForm Prod.fst z)).symm

/-- The product in the other order is the negative. -/
theorem mwedge_dSnd_dFst : mwedge dSnd.1 dFst.1 = -torusForm := by
  rw [← mwedge_dFst_dSnd]
  exact funext fun z => ContinuousAlternatingMap.wedge_comm_one
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (dSnd.1 z) (dFst.1 z)

/-- The form `dθ₁ ∧ dθ₂` is closed. -/
theorem torusForm_mem_closedForms :
    torusForm ∈ closedForms 𝓣 ℝ 2 ℝ (isOpen_univ (X := Circle × Circle)) :=
  mwedge_dFst_dSnd ▸ mcastDegree_mwedge_mem_closedForms (O := ⊤) dFst dSnd rfl

private theorem hodgeStar_degCast_volForm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {d m : ℕ} [Fact (finrank ℝ W = d)] (o : Orientation ℝ W (Fin d))
    (h : 0 + m = d) (h' : d = m) (w : Fin 0 → W) :
    hodgeStar o h (degCast h' (volForm o)) w = 1 := by
  subst h'
  rw [degCast_rfl]
  exact hodgeStar_volForm o h w

/-- The class of `dθ₁ ∧ dθ₂` in the cohomology of the torus is not zero. -/
theorem of_torusForm_ne_zero :
    (DeRhamCohomologyOn.mk ⟨torusForm, torusForm_mem_closedForms⟩ :
      DeRhamCohomology 𝓣 (Circle × Circle) ℝ 2 ℝ) ≠ 0 := by
  intro h
  obtain ⟨α, hα, h1⟩ := DeRhamCohomologyOn.mk_succ_eq_zero_iff.1 h
  have hd : 0 + (1 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by simp
  have h2 := (hα.of_le (by simp)).integral_formStar_mextDeriv_of_compactSpace
    torusOrientation.isOrientationOn hd
  have h3 (z : Circle × Circle) :
      formStar torusOrientation.toFun hd (mextDeriv 𝓣 α) z 0 = 1 := by
    have h4 : mextDeriv 𝓣 α z = degCast finrank_torus
        (riemannianVolumeForm torusOrientation.toFun z) := by
      rw [riemannianVolumeForm_torusOrientation, h1 z (mem_univ z)]
      ext
      simp
    rw [formStar, h4]
    exact hodgeStar_degCast_volForm _ hd _ 0
  rw [integral_congr_ae (.of_forall h3)] at h2
  have h5 : riemannianVolume 𝓣 (Circle × Circle) univ ≠ 0 :=
    (isOpen_univ.measure_pos _ univ_nonempty).ne'
  rw [integral_const, smul_eq_mul, mul_one, measureReal_eq_zero_iff] at h2
  exact h5 h2

section Class

variable [HasDerivedCategory.{w} (ModuleSheaf ℝ (TopCat.of (Circle × Circle)))]

/-- **`[dθ₂].comp [dθ₁] = [dθ₁ ∧ dθ₂]`.** -/
theorem wedgeClass_dSnd_comp_dFst : (wedgeClass ℝ dSnd).comp (wedgeClass ℝ dFst)
    (show ((1 : ℕ) : ℤ) + (1 : ℕ) = (2 : ℕ) from rfl) =
      wedgeClass ℝ ⟨torusForm, torusForm_mem_closedForms⟩ :=
  (wedgeClass_comp_wedgeClass dFst dSnd rfl).trans
    (congrArg (wedgeClass ℝ) (Subtype.ext mwedge_dFst_dSnd))

/-- **`[dθ₁].comp [dθ₂] = -[dθ₁ ∧ dθ₂]`**: the order of the factors matters in odd degree. -/
theorem wedgeClass_dFst_comp_dSnd : (wedgeClass ℝ dFst).comp (wedgeClass ℝ dSnd)
    (show ((1 : ℕ) : ℤ) + (1 : ℕ) = (2 : ℕ) from rfl) =
      -wedgeClass ℝ ⟨torusForm, torusForm_mem_closedForms⟩ := by
  refine (wedgeClass_comp_wedgeClass dSnd dFst rfl).trans ?_
  rw [← deRhamEquiv_mk, ← deRhamEquiv_mk, ← map_neg, ← map_neg]
  exact congrArg (fun ω => deRhamEquiv 𝓣 (Circle × Circle) ℝ ℝ 2 (.mk ω))
    (Subtype.ext mwedge_dSnd_dFst)

/-- **The torus**: the composition of the classes of `dθ₂` and `dθ₁` in `Hom(ℝ, ℝ⟦2⟧)` is not
zero. -/
theorem wedgeClass_dSnd_comp_dFst_ne_zero : (wedgeClass ℝ dSnd).comp (wedgeClass ℝ dFst)
    (show ((1 : ℕ) : ℤ) + (1 : ℕ) = (2 : ℕ) from rfl) ≠ 0 := by
  rw [wedgeClass_dSnd_comp_dFst, ← deRhamEquiv_mk]
  exact (LinearEquiv.map_ne_zero_iff _).2 of_torusForm_ne_zero

/-- **Example** for `DeRhamSheaf.deRhamMap_mwedge`, on the open set `⊤`: the class of `dθ₁ ∧ dθ₂` is
the class of `dθ₂`, followed by the class of `dθ₁`; the class of `dθ₁`, followed by the class of
`dθ₂`, is its negative; and it is not zero. -/
theorem deRhamMap_torusForm :
    let O : Opens (Circle × Circle) := ⊤
    let x := deRhamMap O 2 (.mk ⟨torusForm, torusForm_mem_closedForms⟩)
    have h : ((1 : ℕ) : ℤ) + (1 : ℕ) = (2 : ℕ) := rfl
    (deRhamMap O 1 (.mk dSnd)).comp (wedgeClass ℝ dFst) h = x ∧
      (deRhamMap O 1 (.mk dFst)).comp (wedgeClass ℝ dSnd) h = -x ∧ x ≠ 0 := by
  intro O x h
  refine ⟨(deRhamMap_mwedge dFst O dSnd).symm.trans ?_,
    (deRhamMap_mwedge dSnd O dFst).symm.trans ?_, fun hx => of_torusForm_ne_zero
      ((bijective_deRhamMap O 2).injective (hx.trans (map_zero _).symm))⟩
  · exact congrArg (fun ω => deRhamMap O 2 (.mk ω)) (Subtype.ext mwedge_dFst_dSnd)
  · refine Eq.trans ?_ (map_neg (deRhamMap O 2) _)
    rw [← map_neg]
    exact congrArg (fun ω => deRhamMap O 2 (.mk ω)) (Subtype.ext mwedge_dSnd_dFst)

end Class

end DeRhamSheaf
