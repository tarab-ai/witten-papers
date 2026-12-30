/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.MiddleDegreeExamples
import Geomlib.Hodge.RiemannSurfaceExamples
import Geomlib.Hodge.Surface

/-!
# Examples for the operator `∂̄` in `L²` on an oriented surface

* `HodgeExamples.finrank_harmonic_torus_type`: **on the flat torus the harmonic 1-forms of type
  `(1,0)` have dimension 1, and so do those of type `(0,1)`.** They are the multiples of `dz` and of
  `dz̄`.
* `HodgeExamples.exists_dbar_add_smul_torusDzbar`: on the flat torus every form of type `(0,1)` in
  `L²` is `∂̄u + c dz̄`. The form `dz̄` is not `∂̄u`.
* The Euclidean plane: `∂̄` is a closed operator, and `‖du‖² = 2 ‖∂̄u‖²`.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ManifoldOrientation
open MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "μ𝓣" => riemannianVolume 𝓣 (Circle × Circle)

namespace HodgeExamples

/-- The form `dz̄ = dθ₁ - i dθ₂` on the torus. -/
noncomputable def torusDzbar (z : Circle × Circle) : TangentSpace 𝓣 z [⋀^Fin 1]→L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (torusDz z)

theorem contMDiffFormOn_torusDzbar : ContMDiffFormOn 𝓣 ∞ torusDzbar univ :=
  contMDiffFormOn_torusDz.clm_comp _

theorem mextDeriv_torusDzbar : mextDeriv 𝓣 torusDzbar = 0 := funext fun z => by
  refine (mextDeriv_clm_comp (contMDiffFormOn_torusDz.mdifferentiableFormAt isOpen_univ (by simp)
    (mem_univ z)) _).trans ?_
  rw [mextDeriv_torusDz]
  ext v
  simp

/-- `*dz̄ = i dz̄`. -/
theorem formStar_torusDzbar (h : 1 + 1 = finrank ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) (z : Circle × Circle) :
    formStar torusOrientation.toFun h torusDzbar z = Complex.I • torusDzbar z := by
  refine (formStar_clm_comp (o := torusOrientation.toFun) h
    (Complex.conjCLE : ℂ →L[ℝ] ℂ) torusDz z).trans ?_
  rw [formStar_torusDz]
  ext v
  simp [torusDzbar]

theorem memLpForm_torusDzbar : MemLpForm 𝓣 torusDzbar 2 μ𝓣 :=
  (contMDiffFormOn_torusDzbar.of_le (by simp)).memLpForm_of_compactSpace 2

theorem toLp_torusDzbar_ne_zero : memLpForm_torusDzbar.toLp ≠ 0 := fun h => by
  refine toLp_torusDz_ne_zero ((LpForm.toLp_eq_iff _).2 ?_)
  filter_upwards [(LpForm.toLp_eq_iff memLpForm_torusDzbar).1 h,
    LpForm.coeFn_zero (I := 𝓣) (F := ℂ) (n := 1) (p := 2) (μ := μ𝓣)] with z h1 h2
  rw [h2] at h1 ⊢
  ext v
  simpa [torusDzbar] using DFunLike.congr_fun h1 v

/-- `dz` is of type `(1,0)`. -/
theorem torusDz_mem_oneZero : memLpForm_torusDz.toLp ∈
    LpForm.oneZero ℂ torusOrientation.isOrientationOn finrank_torus_eq := hodgeStar_toLp_torusDz

/-- `dz̄` is of type `(0,1)`. -/
theorem torusDzbar_mem_zeroOne : memLpForm_torusDzbar.toLp ∈
    LpForm.zeroOne ℂ torusOrientation.isOrientationOn finrank_torus_eq := by
  rw [LpForm.mem_zeroOne, LpForm.hodgeStar_toLp, ← LpForm.toLp_const_smul]
  exact (MemLpForm.toLp_eq_toLp_iff _ _).2
    (Eventually.of_forall fun z => formStar_torusDzbar finrank_torus_eq z)

theorem torusDzbar_mem_harmonic :
    memLpForm_torusDzbar.toLp ∈ LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 := by
  have hμ : IsLocallyHaarOn 𝓣 univ μ𝓣 := isLocallyHaarOn_riemannianVolume
  have h1 : memLpForm_torusDzbar.toLp ∈ (LpForm.extDeriv 𝓣 ℂ 1 2 μ𝓣 univ ℂ).ker := by
    have h2 := (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ
      (contMDiffFormOn_torusDzbar.of_le (by simp)))
    rw [mextDeriv_torusDzbar] at h2
    exact (LpForm.mem_ker_extDeriv_iff hμ).2 (h2.congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp memLpForm_torusDzbar).mono fun x hx _ => hx.symm)
        (Eventually.of_forall fun _ _ => rfl))
  refine Submodule.mem_inf.2 ⟨h1, ?_⟩
  rw [← LpForm.hodgeStar_mem_ker_extDeriv_iff_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace
    torusOrientation.isOrientationOn finrank_torus_eq, LpForm.mem_zeroOne.1 torusDzbar_mem_zeroOne]
  exact Submodule.smul_mem _ _ h1

/-- **The harmonic 1-forms on the flat torus, by type**: those of type `(1,0)` have dimension 1, and
so do those of type `(0,1)`. -/
theorem finrank_harmonic_torus_type :
    finrank ℂ ↥(LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 ⊓
      LpForm.oneZero ℂ torusOrientation.isOrientationOn finrank_torus_eq) = 1 ∧
    finrank ℂ ↥(LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 ⊓
      LpForm.zeroOne ℂ torusOrientation.isOrientationOn finrank_torus_eq) = 1 := by
  have hμ : IsLocallyHaarOn 𝓣 univ μ𝓣 := isLocallyHaarOn_riemannianVolume
  have := LpForm.finiteDimensional_harmonic (F := ℂ) (𝕜 := ℂ) hμ 1
  have h0 : finrank ℂ (LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1) = 2 := by
    rw [DeRhamCohomology.finrank_harmonic hμ, DeRhamCohomologyOn.finrank_complex,
      finrank_deRham_torus_one]
  set A := LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 ⊓
    LpForm.oneZero ℂ torusOrientation.isOrientationOn finrank_torus_eq
  set B := LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 ⊓
    LpForm.zeroOne ℂ torusOrientation.isOrientationOn finrank_torus_eq
  have h1 : LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 = A ⊔ B := LpForm.harmonic_one_eq_sup
    hasSmallCutoffs_of_compactSpace torusOrientation.isOrientationOn finrank_torus_eq
  have hA : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le inf_le_left
  have hB : FiniteDimensional ℂ B := Submodule.finiteDimensional_of_le inf_le_left
  have h2 : A ⊓ B = ⊥ := (Submodule.eq_bot_iff _).2 fun α hα =>
    inner_self_eq_zero.1 (LpForm.inner_oneZero_zeroOne hα.1.2 hα.2.2)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← h1, h2, h0, finrank_bot] at h3
  have h4 : 0 < finrank ℂ A := finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, torusDz_mem_harmonic, torusDz_mem_oneZero⟩, fun h => toLp_torusDz_ne_zero
      (congrArg Subtype.val h)⟩
  have h5 : 0 < finrank ℂ B := finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, torusDzbar_mem_harmonic, torusDzbar_mem_zeroOne⟩, fun h => toLp_torusDzbar_ne_zero
      (congrArg Subtype.val h)⟩
  omega

/-- **On the flat torus every form of type `(0,1)` in `L²` is `∂̄u + c dz̄`** with a number `c`. -/
theorem exists_dbar_add_smul_torusDzbar {α : LpForm 𝓣 ℂ 1 2 μ𝓣}
    (hα : α ∈ LpForm.zeroOne ℂ torusOrientation.isOrientationOn finrank_torus_eq) :
    ∃ (u : (LpForm.dbar ℂ torusOrientation.isOrientationOn finrank_torus_eq).domain) (c : ℂ),
      α = LpForm.dbar ℂ torusOrientation.isOrientationOn finrank_torus_eq u +
        c • memLpForm_torusDzbar.toLp := by
  obtain ⟨u, β, hβ, h⟩ := LpForm.exists_dbar_add_harmonic hα
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨_, torusDzbar_mem_harmonic,
    torusDzbar_mem_zeroOne⟩ : ↥(LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 ⊓
      LpForm.zeroOne ℂ torusOrientation.isOrientationOn finrank_torus_eq))
    (fun h => toLp_torusDzbar_ne_zero (congrArg Subtype.val h))).1
      finrank_harmonic_torus_type.2 ⟨β, hβ⟩
  exact ⟨u, c, h.trans (congrArg (_ + ·) (congrArg Subtype.val hc).symm)⟩

/-- The equation `∂̄u = dz̄` has no solution on the flat torus, even with `u` and `du` in `L²`: the
form `dz̄` is orthogonal to the range of `∂̄`. -/
example (u : (LpForm.dbar ℂ torusOrientation.isOrientationOn finrank_torus_eq).domain) :
    LpForm.dbar ℂ torusOrientation.isOrientationOn finrank_torus_eq u ≠
      memLpForm_torusDzbar.toLp := fun h => by
  have h1 := (LpForm.mem_orthogonal_range_dbar_iff hasSmallCutoffs_of_compactSpace
    torusDzbar_mem_zeroOne).2 torusDzbar_mem_harmonic
  exact toLp_torusDzbar_ne_zero (inner_self_eq_zero.1
    ((Submodule.mem_orthogonal _ _).1 h1 _ ⟨u, h⟩))

/-- The kernel of `∂̄` on the flat torus has dimension 1. -/
example : finrank ℂ (LpForm.dbar ℂ torusOrientation.isOrientationOn finrank_torus_eq).ker = 1 := by
  rw [LpForm.finrank_ker_dbar, finrank_self]

/-- On a Euclidean plane, which is complete and not compact, `∂̄` is a closed operator, and
`‖du‖² = 2 ‖∂̄u‖²`. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (h : 1 + 1 = finrank ℝ V) :
    (LpForm.dbar (I := 𝓘(ℝ, V)) (M := V) ℂ (vectorSpaceOrientation V).isOrientationOn h).IsClosed ∧
      ∀ u : (LpForm.extDeriv 𝓘(ℝ, V) ℂ 0 2 (riemannianVolume 𝓘(ℝ, V) V) univ ℂ).domain,
        ‖LpForm.extDeriv 𝓘(ℝ, V) ℂ 0 2 (riemannianVolume 𝓘(ℝ, V) V) univ ℂ u‖ ^ 2 =
          2 * ‖LpForm.dbar ℂ (vectorSpaceOrientation V).isOrientationOn h u‖ ^ 2 :=
  ⟨LpForm.isClosed_dbar hasSmallCutoffs_of_completeSpace,
    LpForm.norm_extDeriv_sq hasSmallCutoffs_of_completeSpace⟩

end HodgeExamples
