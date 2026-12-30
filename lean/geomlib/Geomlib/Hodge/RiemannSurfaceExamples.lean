/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.PoincareDualityExamples
import Geomlib.Hodge.RiemannSurface
import Geomlib.Manifold.ComplexTorus

/-!
# Examples for the theorem of Hodge on compact Riemann surfaces

* Complex tori: `HodgeExamples.finrank_holomorphicOneForms_complexTorus`: **the genus of `ℂ / Λ` is
  1**. So `dim H¹ = 2` (`HodgeExamples.finrank_deRham_complexTorus`) and `dim H^{0,1} = 1`.
* `HodgeExamples.exists_dbar_eq_iff_complexTorus`: `∂̄f = β` has a solution on `ℂ / Λ` if and only
  if `∫ β ∧ dz = 0`. `HodgeExamples.not_exists_dbar_eq_conjForm_dzForm`: for `β = dz̄` there is
  none.
* The integral of a form that is `u dx ∧ dy` in a chart is `∫ u dx dy`.
* `HodgeExamples.finrank_deRham_torus_one`: **`H¹` of the torus `S¹ × S¹` has dimension 2**, and
  `HodgeExamples.exists_eq_angleForm_add`: every closed 1-form on it is `a dθ₁ + b dθ₂ + df`.
* **Genus zero**: a compact Riemann surface that is diffeomorphic to a sphere of dimension 2 has no
  holomorphic 1-form except zero, and `∂̄f = β` has a solution for every smooth `(0,1)`-form `β`
  (`HodgeExamples.exists_dbar_eq_of_sphere`), by `RiemannSurface.exists_dbar_eq_of_finrank_eq_zero`.
* The plane: `z dz` is holomorphic, `z̄ dz` is not, and the standard metric is Hermitian. In the
  chart `w = 2 z` the form `z dz` is `(w / 4) dw`. For a function that is not differentiable
  `∂̄f = 0` says nothing (`HodgeExamples.exists_dbar_eq_zero_not_mdifferentiableAt`).
-/

open Set Filter Module RiemannSurface MeasureTheory MetricExamples Bundle
open scoped Manifold

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)

namespace HodgeExamples

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- **The genus of a complex torus is 1**: the space of holomorphic 1-forms on `ℂ / Λ` has
dimension 1. -/
theorem finrank_holomorphicOneForms_complexTorus :
    finrank ℂ (holomorphicOneForms (ComplexTorus Λ)) = 1 := by
  refine finrank_eq_one (⟨_, ComplexTorus.isHolomorphicOneForm_dzForm Λ⟩ :
    holomorphicOneForms (ComplexTorus Λ)) (fun h => ComplexTorus.dzForm_ne_zero Λ
      (congrArg Subtype.val h)) fun ω => ?_
  obtain ⟨c, hc⟩ := IsHolomorphicOneForm.exists_eq_smul_dzForm ω.2
  exact ⟨c, Subtype.ext hc.symm⟩

/-- **The first Betti number of a complex torus is 2.** -/
theorem finrank_deRham_complexTorus :
    finrank ℝ (DeRhamCohomology 𝓘(ℝ, ℂ) (ComplexTorus Λ) ℝ 1 ℝ) = 2 := by
  rw [finrank_deRham_real_eq_two_mul, finrank_holomorphicOneForms_complexTorus]

/-- The Dolbeault cohomology `H^{0,1}(ℂ / Λ)` has dimension 1. -/
theorem finrank_dolbeaultCohomology_complexTorus :
    finrank ℂ (DolbeaultCohomology (ComplexTorus Λ)) = 1 := by
  rw [finrank_dolbeaultCohomology, finrank_holomorphicOneForms_complexTorus]

/-- `∫ dz̄ ∧ dz ≠ 0` on `ℂ / Λ`. -/
theorem integral_wedge_dzForm_ne_zero : RiemannSurface.integral
    (wedge (conjForm (ComplexTorus.dzForm Λ)) (ComplexTorus.dzForm Λ)) ≠ 0 := fun h =>
  have h1 := isHolomorphicOneForm_iff.1 (ComplexTorus.isHolomorphicOneForm_dzForm Λ)
  ComplexTorus.dzForm_ne_zero Λ (h1.2.1.eq_zero_of_integral_wedge (h1.1.of_le (by simp)) h)

/-- **The energy of `dz` on `ℂ / Λ` is the same for all Hermitian metrics**:
`∫ |dz|² = -i ∫ dz̄ ∧ dz`. -/
example [MeasurableSpace (ComplexTorus Λ)] [BorelSpace (ComplexTorus Λ)]
    [SecondCountableTopology (ComplexTorus Λ)]
    [RiemannianBundle (fun x : ComplexTorus Λ => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : ComplexTorus Λ => TangentSpace 𝓘(ℝ, ℂ) x)]
    (hg : IsHermitianMetric (ComplexTorus Λ)) :
    ∫ x, formInner ℂ (ComplexTorus.dzForm Λ x) (ComplexTorus.dzForm Λ x)
      ∂riemannianVolume 𝓘(ℝ, ℂ) (ComplexTorus Λ) = -Complex.I * RiemannSurface.integral
        (wedge (conjForm (ComplexTorus.dzForm Λ)) (ComplexTorus.dzForm Λ)) := by
  rw [integral_formInner_eq_integral_wedge hg, ← RiemannSurface.integral_smul, ← wedge_smul_right]
  refine congrArg (fun ω => RiemannSurface.integral
    (wedge (conjForm (ComplexTorus.dzForm Λ)) ω)) (funext fun x => ?_)
  have h1 : -(dz.compContinuousLinearMap (Complex.I • ContinuousLinearMap.id ℝ ℂ)) =
      -Complex.I • dz := by
    ext v
    simp
  exact h1

/-- **The equation `∂̄f = dz̄` has no solution on `ℂ / Λ`**, although locally `f = z̄` is one. The
obstruction is `∫ dz̄ ∧ dz ≠ 0`. -/
theorem not_exists_dbar_eq_conjForm_dzForm : ¬ ∃ f : ComplexTorus Λ → ℂ,
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ dbar f = conjForm (ComplexTorus.dzForm Λ) := fun h =>
  have hω := ComplexTorus.isHolomorphicOneForm_dzForm Λ
  have h1 := isHolomorphicOneForm_iff.1 hω
  integral_wedge_dzForm_ne_zero Λ
    ((exists_dbar_eq_iff h1.1.conjForm h1.2.1.conjForm).1 h _ hω)

/-- The value of the pairing of Serre duality on the classes of `dz̄` and `dz` is not zero. -/
example : serreDuality (ComplexTorus Λ) (Submodule.Quotient.mk ⟨conjForm (ComplexTorus.dzForm Λ),
      (isHolomorphicOneForm_iff.1 (ComplexTorus.isHolomorphicOneForm_dzForm Λ)).1.conjForm,
      (isHolomorphicOneForm_iff.1 (ComplexTorus.isHolomorphicOneForm_dzForm Λ)).2.1.conjForm⟩)
    ⟨_, ComplexTorus.isHolomorphicOneForm_dzForm Λ⟩ ≠ 0 := by
  rw [serreDuality_mk]
  exact integral_wedge_dzForm_ne_zero Λ

/-- **The equation `∂̄f = β` on `ℂ / Λ` for a smooth `(0,1)`-form `β = g dz̄`**: there is a solution
if and only if `∫ β ∧ dz = 0`. -/
theorem exists_dbar_eq_iff_complexTorus
    {β : ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hβ : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ β univ) (h01 : IsZeroOne β) :
    (∃ f : ComplexTorus Λ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ dbar f = β) ↔
      RiemannSurface.integral (wedge β (ComplexTorus.dzForm Λ)) = 0 := by
  rw [exists_dbar_eq_iff hβ h01]
  refine ⟨fun h => h _ (ComplexTorus.isHolomorphicOneForm_dzForm Λ), fun h ω hω => ?_⟩
  obtain ⟨c, rfl⟩ := hω.exists_eq_smul_dzForm
  exact (congrArg RiemannSurface.integral (wedge_smul_right c)).trans
    ((RiemannSurface.integral_smul c _).trans (by rw [h, mul_zero]))

/-- **The value of an integral.** There is a 2-form on `ℂ / Λ` that is `u dx ∧ dy` in a chart, that
is with the value `u` on `(∂x, ∂y)`, and zero outside of it. Its integral is `∫ u(z) dx dy`. -/
example (x : ComplexTorus Λ) (u : ℂ → ℂ) (hu : ∀ z ∉ (chartAt ℂ x).target, u z = 0) :
    ∃ η : ∀ p : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 2]→L[ℝ] ℂ,
      (∀ p ∉ (chartAt ℂ x).source, η p = 0) ∧
      (∀ z ∈ (chartAt ℂ x).target, formInChart 𝓘(ℝ, ℂ) (chartAt ℂ x) η z ![1, Complex.I] = u z) ∧
      RiemannSurface.integral η = ∫ z, u z := by
  classical
  let e := chartAt ℂ x
  let A : ℂ [⋀^Fin 2]→L[ℝ] ℂ := (Complex.I / 2) • ContinuousAlternatingMap.wedgeOne dz dzbar
  have hA : A ![1, Complex.I] = 1 := by
    have h1 : A ![1, Complex.I] = Complex.I / 2 * (1 * starRingEnd ℂ Complex.I -
        Complex.I * starRingEnd ℂ 1) := congrArg (Complex.I / 2 * ·)
      (ContinuousAlternatingMap.wedgeOne_apply dz dzbar ![1, Complex.I])
    rw [h1, Complex.conj_I, map_one]
    linear_combination -Complex.I_mul_I
  let η : ∀ p : ComplexTorus Λ, TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 2]→L[ℝ] ℂ := fun p =>
    if p ∈ e.source then (u (e p) • A : ℂ [⋀^Fin 2]→L[ℝ] ℂ) else 0
  have hη : ∀ p ∉ e.source, η p = 0 := fun p hp => ite_eq_right hp
  have h1 (z : ℂ) (hz : z ∈ e.target) : formInChart 𝓘(ℝ, ℂ) e η z ![1, Complex.I] = u z := by
    have h2 : e.symm z ∈ e.source := e.map_target hz
    have h3 : η (e.symm z) = (u z • A : ℂ [⋀^Fin 2]→L[ℝ] ℂ) :=
      (ite_eq_left h2).trans (by rw [e.right_inv hz])
    let G : ComplexTorus Λ → ℂ [⋀^Fin 2]→L[ℝ] ℂ := η
    have h4 : formInChart 𝓘(ℝ, ℂ) e η z ![1, Complex.I] = G (e.symm z) ![1, Complex.I] := by
      rw [ComplexTorus.chartAt_symm_apply]
      exact ComplexTorus.formInChart_chartAt Λ η x z _
    rw [h4, show G (e.symm z) = u z • A from h3, _root_.smul_apply, hA, smul_eq_mul, mul_one]
  refine ⟨η, hη, h1, (integral_eq_setIntegral (IsManifold.chart_mem_maximalAtlas x) hη).trans ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu]
  exact setIntegral_congr_fun e.open_target.measurableSet h1

/-! ### Genus zero -/

section genusZero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [CompactSpace M] [T2Space M]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2 + 1)]

omit [CompactSpace M] [T2Space M] in
/-- A manifold that is diffeomorphic to the sphere of dimension 2 has `H¹ = 0`. -/
theorem finrank_deRham_one_of_sphere (Φ : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Metric.sphere (0 : V) 1) :
    finrank ℝ (DeRhamCohomology 𝓘(ℝ, ℂ) M ℝ 1 ℝ) = 0 := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 2
  rw [← (DeRhamCohomology.congr ℝ 1 ℝ Φ).finrank_eq, finrank_deRham_sphere V two_ne_zero 1]
  simp

/-- **A complex structure on the sphere**: a compact Riemann surface that is diffeomorphic to the
sphere of dimension 2 has no holomorphic 1-form except zero, and `∂̄f = β` has a smooth solution for
every smooth `(0,1)`-form `β`. -/
theorem exists_dbar_eq_of_sphere (Φ : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Metric.sphere (0 : V) 1) :
    (∀ ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ, IsHolomorphicOneForm ω → ω = 0) ∧
      ∀ β : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ β univ →
        IsZeroOne β → ∃ f : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ dbar f = β :=
  ⟨fun _ => isHolomorphicOneForm_eq_zero_of_finrank_eq_zero (finrank_deRham_one_of_sphere Φ),
    fun _ => exists_dbar_eq_of_finrank_eq_zero (finrank_deRham_one_of_sphere Φ)⟩

end genusZero

/-! ### The plane -/

/-- The form `z dz` on `ℂ` is holomorphic. -/
example : IsHolomorphicOneForm (M := ℂ) (fun z => z • dz) :=
  isHolomorphicOneForm_smul_dz_iff.2 differentiable_id

/-- The form `z dz` on `ℂ` in the holomorphic chart `w = 2 z`, which is not in the atlas: it is
`g dw` with a holomorphic function `g`, and `g(1) = 1 / 4`. -/
example : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 = 1 / 4 ∧ ∀ w, formInChart 𝓘(ℝ, ℂ) (M := ℂ)
    (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph (fun z => z • dz) w =
      g w • dz := by
  set e := (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 ℂ := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn
    · exact (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn
  obtain ⟨g, h1, h2⟩ := (isHolomorphicOneForm_smul_dz_iff.2 differentiable_id).exists_eq he
  refine ⟨g, differentiableOn_univ.1 h1, ?_, fun w => h2 w (mem_univ w)⟩
  have h3 : HasFDerivAt (fun w : ℂ => (2 : ℂ)⁻¹ * w)
      ((ContinuousLinearMap.mul ℝ ℂ (2 : ℂ)⁻¹)) (1 : ℂ) :=
    (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ)⁻¹).hasFDerivAt
  have h4 : chartDerivSymm 𝓘(ℝ, ℂ) e 1 (1 : ℂ) = (2 : ℂ)⁻¹ * 1 :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3.hasMFDerivAt.mfderiv
  have h5 := (formInChart_apply_one (e := e) (fun z : ℂ => (z • dz : ℂ [⋀^Fin 1]→L[ℝ] ℂ)) 1
    1).symm.trans (congrArg (fun a : ℂ [⋀^Fin 1]→L[ℝ] ℂ => a ![1]) (h2 1 (mem_univ _)))
  rw [h4] at h5
  have h6 : (2 : ℂ)⁻¹ * 1 * ((2 : ℂ)⁻¹ * 1) = g 1 * 1 := h5
  rw [← mul_one (g 1), ← h6]
  norm_num

/-- **Without differentiability `∂̄f = 0` does not say that `f` is holomorphic**: the function that
is `1` at `0` and `0` elsewhere has by convention the derivative zero at `0`. -/
theorem exists_dbar_eq_zero_not_mdifferentiableAt :
    ∃ f : ℂ → ℂ, dbar f (0 : ℂ) = 0 ∧ ¬ MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f 0 := by
  let f : ℂ → ℂ := Function.update 0 0 1
  have hf : ¬ ContinuousAt f 0 := fun h => by
    have h1 := continuousAt_update_same.1 h
    exact one_ne_zero (tendsto_nhds_unique h1 tendsto_const_nhds)
  refine ⟨f, ?_, fun h => hf h.continuousAt⟩
  have h0 : mvfderiv 𝓘(ℝ, ℂ) f (0 : ℂ) = 0 :=
    mvfderiv_zero_of_not_mdifferentiableAt fun h => hf h.continuousAt
  ext v
  rw [dbar_apply, h0]
  simp

/-- The form `z̄ dz` on `ℂ` is of type `(1,0)` and not holomorphic. -/
example : IsOneZero (M := ℂ) (fun z => starRingEnd ℂ z • dz) ∧
    ¬ IsHolomorphicOneForm (M := ℂ) (fun z => starRingEnd ℂ z • dz) := by
  refine ⟨fun z v => ?_, fun h => ?_⟩
  · have h1 (c w : ℂ) : (c • dz) ![Complex.I * w] = Complex.I * (c • dz) ![w] := by
      simp
      ring
    exact h1 _ v
  · have h1 := (differentiableAt_complex_iff_differentiableAt_real.1
      (isHolomorphicOneForm_smul_dz_iff.1 h 0)).2
    have h3 : HasFDerivAt (starRingEnd ℂ : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    rw [h3.fderiv] at h1
    have h2 := congrArg Complex.im h1
    norm_num at h2

/-- The forms `g dz̄` on `ℂ` are of type `(0,1)`. -/
example (g : ℂ → ℂ) : IsZeroOne (M := ℂ) (fun z => g z • dzbar) :=
  isZeroOne_of_charts fun x => ⟨chartAt ℂ x, IsManifold.chart_mem_maximalAtlas x,
    mem_chart_source ℂ x, g x, by
      rw [chartAt_self_eq, formInChart_refl]
      rfl⟩

/-- The standard metric on `ℂ` is Hermitian. -/
example : IsHermitianMetric ℂ := fun x v => by
  have h1 (w : ℂ) : ‖Complex.I * w‖ = ‖w‖ := by simp
  rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
  exact h1 v

/-! ### The product of two circles -/

/-- **`H¹` of the torus `S¹ × S¹` has dimension 2.** The torus is diffeomorphic to `ℂ / Λ`, and
there `dim H¹ = 2 g` with `g = 1`. -/
theorem finrank_deRham_torus_one : finrank ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 1 ℝ) = 2 :=
  (DeRhamCohomology.congr ℝ 1 ℝ ComplexTorus.diffeomorphCircleProd).finrank_eq.trans
    (finrank_deRham_complexTorus _)

/-- **Every closed 1-form on the torus is `a dθ₁ + b dθ₂ + df`** with numbers `a`, `b` and a smooth
function `f`. -/
theorem exists_eq_angleForm_add {ω : ∀ z : Circle × Circle, TangentSpace 𝓣 z [⋀^Fin 1]→L[ℝ] ℝ}
    (hω : ContMDiffFormOn 𝓣 ∞ ω univ) (h : mextDeriv 𝓣 ω = 0) :
    ∃ (a b : ℝ) (f : Circle × Circle → ℝ), ContMDiff 𝓣 𝓘(ℝ, ℝ) ∞ f ∧ ∀ z, ω z =
      a • angleForm Prod.fst z + b • angleForm Prod.snd z + moneForm 𝓣 (mvfderiv 𝓣 f) z := by
  have h1 := linearIndependent_torus.span_eq_top_of_card_eq_finrank
    (by rw [finrank_deRham_torus_one]; rfl)
  have h2 : DeRhamCohomology.of ℝ hω h ∈ (⊤ : Submodule ℝ _) := Submodule.mem_top
  rw [← h1, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union, Submodule.mem_span_pair] at h2
  obtain ⟨a, b, h3⟩ := h2
  have hs := ((contMDiffFormOn_angleForm contMDiff_fst).const_smul a).add
    ((contMDiffFormOn_angleForm contMDiff_snd).const_smul b)
  have hd : mextDeriv 𝓣 (fun z => a • angleForm Prod.fst z + b • angleForm Prod.snd z) = 0 := by
    funext z
    have h4 (c : ℝ) {p : Circle × Circle → Circle} (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) :=
      ((contMDiffFormOn_angleForm hp).const_smul c).mdifferentiableFormAt isOpen_univ
        (by simp) (mem_univ z)
    rw [mextDeriv_add (h4 a contMDiff_fst) (h4 b contMDiff_snd), mextDeriv_const_smul,
      mextDeriv_const_smul, mextDeriv_angleForm contMDiff_fst, mextDeriv_angleForm contMDiff_snd]
    simp
  have h5 : DeRhamCohomology.of ℝ hω h = DeRhamCohomology.of ℝ hs hd := h3.symm
  obtain ⟨α, hα, h4⟩ := DeRhamCohomology.of_eq_of_iff.1 h5
  obtain ⟨f, rfl⟩ := mzeroForm_surjective α
  refine ⟨a, b, f, contMDiffOn_univ.1 ((contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).1 hα),
    fun z => ?_⟩
  rw [h4, mextDeriv_mzeroForm]
  rfl

end HodgeExamples
