/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamExamples
import Geomlib.Hodge.HomotopyLp
import Geomlib.Manifold.L2.Comparison
import Mathlib.Analysis.Complex.Convex

/-!
# Homotopy invariance: the punctured plane, translations

* `DeRhamCohomology.puncturedEquivSphere`: for a Euclidean space `V` the open set `V ∖ {0}` has the
  cohomology of the unit sphere.
* `HodgeExamples.finrank_deRham_puncturedPlane_one`: `H¹` of the punctured plane has dimension 1, as
  `H¹` of the circle.
* `HodgeExamples.isEmpty_diffeomorph_puncturedPlane`: **the plane is not diffeomorphic to the
  punctured plane.**
* Two maps into a star-shaped open set are homotopic. The cylinder has the cohomology of the circle.
  The class of the angular form is zero on a half-plane. The rotations of the punctured plane act as
  the identity on its cohomology.
* `HodgeExamples.exists_mhasWeakExtDeriv_translation_sub`: a closed form `u` in `L²` on a Euclidean
  space and its translate by `a` differ by `dv` with `‖v‖ ≤ ‖a‖ ‖u‖`. This is the homotopy formula
  for a homotopy through isometries. `HodgeExamples.ae_sub_eq_integral_of_mhasWeakExtDeriv`: in
  degree 0, `f (x + a) - f x` is the integral of the weak derivative of `f` over a segment.
* `HodgeExamples.exists_mhasWeakExtDeriv_mul_left_sub`: on a Lie group the pullbacks of a closed
  form with locally integrable coefficients under the left translations by the two ends of a path
  differ by an exact form. No metric is given here.
-/

open Set Module Metric MeasureTheory Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### The punctured space and the sphere -/

section sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
  [Fact (finrank ℝ V = m + 1)]

open Classical in
/-- The radial projection of `V ∖ {0}` to the unit sphere. At `0` the value is without meaning. -/
noncomputable def sphereProjection [Nonempty (sphere (0 : V) 1)] (x : V) : sphere (0 : V) 1 :=
  if h : x = 0 then Classical.arbitrary _ else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

theorem coe_sphereProjection [Nonempty (sphere (0 : V) 1)] {x : V} (h : x ≠ 0) :
    (sphereProjection x : V) = ‖x‖⁻¹ • x := by
  rw [sphereProjection, dite_eq_right h]

/-- The radial projection is smooth outside `0`. -/
theorem contMDiffOn_sphereProjection [Nonempty (sphere (0 : V) 1)] :
    ContMDiffOn 𝓘(ℝ, V) (𝓡 m) ∞ (sphereProjection : V → sphere (0 : V) 1) {0}ᶜ := by
  intro x hx
  let O : TopologicalSpace.Opens V := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have h1 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ fun y : O => ‖(y : V)‖⁻¹ • (y : V) := fun y =>
    contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ y.2).inv
      (norm_ne_zero_iff.2 y.2)).smul contDiffAt_id).contMDiffAt
  have h2 (y : O) : ‖(y : V)‖⁻¹ • (y : V) ∈ sphere (0 : V) 1 := by
    rw [← coe_sphereProjection y.2]
    exact (sphereProjection (y : V)).2
  have h3 := h1.codRestrict_sphere (n := m) h2 ⟨x, hx⟩
  exact (contMDiffAt_subtype_iff (U := O) (x := ⟨x, hx⟩).1 (h3.congr_of_eventuallyEq
    (.of_forall fun y => Subtype.ext (coe_sphereProjection y.2)))).contMDiffWithinAt

/-- The inclusion of the sphere in `V ∖ {0}` and the radial projection are inverse to each other up
to a homotopy. -/
theorem smoothHomotopicOn_sphereProjection [Nonempty (sphere (0 : V) 1)] :
    SmoothHomotopicOn 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x => (sphereProjection x : V)) id {0}ᶜ {0}ᶜ := by
  let Φ (p : ℝ × V) : V := ((1 - p.1) * ‖p.2‖⁻¹ + p.1) • p.2
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ Φ (univ ×ˢ {0}ᶜ) := by
    have h2 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun x : V => ‖x‖⁻¹) {0}ᶜ := fun x hx =>
      ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).contMDiffAt.contMDiffWithinAt
    exact (((contMDiffOn_const.sub contMDiffOn_fst).mul (h2.comp contMDiffOn_snd
      mapsTo_snd_prod)).add contMDiffOn_fst).smul contMDiffOn_snd
  have h2 : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ {0}ᶜ) {0}ᶜ := fun p hp => by
    have h3 : 0 < ‖p.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp.2)
    have h4 : 0 < (1 - p.1) * ‖p.2‖⁻¹ + p.1 := by
      obtain h5 | h5 := hp.1.1.eq_or_lt
      · simpa [← h5] using hp.2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hp.1.2) h3.le) h5
    exact smul_ne_zero h4.ne' hp.2
  refine (SmoothHomotopicOn.of_contMDiffOn isOpen_compl_singleton h1 h2).congr (fun x hx => ?_)
    fun x _ => ?_
  · simp [Φ, coe_sphereProjection hx]
  · simp [Φ]

variable (V m) in
/-- **The punctured space `V ∖ {0}` has the cohomology of the unit sphere.** The isomorphism is the
restriction of forms to the sphere. -/
noncomputable def DeRhamCohomology.puncturedEquivSphere (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ) (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] :
    DeRhamCohomologyOn 𝓘(ℝ, V) F k 𝕜 (isOpen_compl_singleton (x := (0 : V))) ≃ₗ[𝕜]
      DeRhamCohomology (𝓡 m) (sphere (0 : V) 1) F k 𝕜 :=
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ)
    (by rw [Fact.out (p := finrank ℝ V = m + 1)]; exact m.succ_pos)
  have : Nonempty (sphere (0 : V) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  DeRhamCohomologyOn.equivOfSmoothHomotopicOn F k 𝕜 (f := Subtype.val) (g := sphereProjection)
    isOpen_univ isOpen_compl_singleton contMDiff_coe_sphere.contMDiffOn
    (fun x _ => ne_zero_of_mem_unit_sphere x) contMDiffOn_sphereProjection (mapsTo_univ _ _)
    ((SmoothHomotopicOn.refl isOpen_univ contMDiffOn_id (mapsTo_univ _ _)).congr
      (fun x _ => Subtype.ext (by
        simp [coe_sphereProjection (ne_zero_of_mem_unit_sphere x)])) fun _ _ => rfl)
    smoothHomotopicOn_sphereProjection

end sphere

/-! ### The punctured plane -/

namespace HodgeExamples

/-- The punctured plane has the cohomology of the circle. -/
noncomputable def puncturedPlaneEquivCircle (k : ℕ) :
    DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ k ℝ (isOpen_compl_singleton (x := (0 : ℂ))) ≃ₗ[ℝ]
      DeRhamCohomology (𝓡 1) Circle ℝ k ℝ :=
  have := finrank_real_complex_fact'
  DeRhamCohomology.puncturedEquivSphere ℂ 1 ℝ k ℝ

/-- **`H¹` of the punctured plane has dimension 1.** -/
theorem finrank_deRham_puncturedPlane_one : finrank ℝ
    (DeRhamCohomologyOn 𝓘(ℝ, ℂ) ℝ 1 ℝ (isOpen_compl_singleton (x := (0 : ℂ)))) = 1 := by
  rw [(puncturedPlaneEquivCircle 1).finrank_eq, finrank_deRham_circle_one]

/-- The punctured plane as an open subset of the plane. -/
def puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- **The plane is not diffeomorphic to the punctured plane**, since `H¹` of the plane is zero. -/
theorem isEmpty_diffeomorph_puncturedPlane :
    IsEmpty (ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ puncturedPlane) := by
  refine ⟨fun Φ => ?_⟩
  have h1 := ((DeRhamCohomologyOn.opensEquiv 𝓘(ℝ, ℂ) ℝ 1 ℝ puncturedPlane).trans
    (DeRhamCohomology.congr ℝ 1 ℝ Φ)).finrank_eq
  have := DeRhamCohomology.subsingleton_vectorSpace (E := ℂ) (F := ℝ) (n := 0) (𝕜 := ℝ)
  exact one_ne_zero (finrank_deRham_puncturedPlane_one.symm.trans
    (h1.trans finrank_zero_of_subsingleton))

/-! ### Star-shaped sets and products -/

/-- Two smooth maps from an open set of a manifold to a star-shaped open set `D` of a vector space
are smoothly homotopic: both are homotopic to a constant map. Their compositions with a smooth map
on `D` are homotopic, too. -/
example {E H M V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set M} {D : Set V} {y₀ : V}
    (hU : IsOpen U) (hD : IsOpen D) (hs : StarConvex ℝ y₀ D) {f g : M → V}
    (hf : ContMDiffOn I 𝓘(ℝ, V) ∞ f U) (hfD : MapsTo f U D) (hg : ContMDiffOn I 𝓘(ℝ, V) ∞ g U)
    (hgD : MapsTo g U D) {k : V → P} (hk : ContDiffOn ℝ ∞ k D) :
    SmoothHomotopicOn I 𝓘(ℝ, V) f g U D ∧
      SmoothHomotopicOn I 𝓘(ℝ, P) (k ∘ f) (k ∘ g) U univ := by
  have h1 := SmoothHomotopicOn.of_starConvex hD hs
  have h2 := (h1.comp_right hU hf hfD).trans hU (h1.comp_right hU hg hgD).symm
  exact ⟨h2, h2.comp_left hD hk.contMDiffOn (mapsTo_univ k D)⟩

/-- The class of the angular form in `H¹` of the punctured plane is not zero, but its restriction to
the upper half-plane is zero, since the half-plane is star-shaped. -/
example (hU : {z : ℂ | 0 < z.im} ⊆ {0}ᶜ) :
    DeRhamCohomologyOn.restrict (hU := isOpen_lt continuous_const Complex.continuous_im) hU
      (.mk ⟨angularForm, angularForm_mem_closedForms⟩) = 0 := by
  have := DeRhamCohomologyOn.subsingleton_of_starConvex (F := ℝ) (𝕜 := ℝ) (n := 0)
    (isOpen_lt continuous_const Complex.continuous_im)
    ((convex_halfSpace_im_gt 0).starConvex (x := Complex.I) (by simp))
  exact Subsingleton.elim _ _

/-- `H¹` of the cylinder `ℝ × S¹` has dimension 1. -/
example : finrank ℝ (DeRhamCohomology (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × Circle) ℝ 1 ℝ) = 1 := by
  rw [← (DeRhamCohomology.vectorSpaceProdEquiv (𝓡 1) Circle ℝ 1 ℝ ℝ).finrank_eq,
    finrank_deRham_circle_one]

/-- **The rotations of the punctured plane act as the identity on its cohomology**, here for closed
forms that are only locally in `L²`. -/
example (θ : ℝ) {n : ℕ} {u : ℂ → ℂ [⋀^Fin n]→L[ℝ] ℝ}
    (hu : u ∈ LpForm.locClosed 𝓘(ℝ, ℂ) ℝ n volume ℝ (isOpen_compl_singleton (x := (0 : ℂ)))) :
    (mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => Complex.exp ((1 : ℝ) * θ * Complex.I) * z) u -
      mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => Complex.exp ((0 : ℝ) * θ * Complex.I) * z) u) ∈
        LpForm.locExact 𝓘(ℝ, ℂ) ℝ volume ℝ (isOpen_compl_singleton (x := (0 : ℂ))) n := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)
  have h : ContDiff ℝ 2 fun p : ℝ × ℂ => Complex.exp (p.1 * θ * Complex.I) * p.2 := by
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℂ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    fun_prop
  have hΦ : IsLocalDiffeoHomotopyOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun p : ℝ × ℂ => Complex.exp (p.1 * θ * Complex.I) * p.2) {0}ᶜ {0}ᶜ :=
    { isOpen_source := isOpen_compl_singleton
      isOpen_target := isOpen_compl_singleton
      exists_contMDiffOn := ⟨univ, isOpen_univ, subset_univ _,
        (h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn⟩
      mapsTo := fun p hp => mul_ne_zero (Complex.exp_ne_zero _) hp.2
      bijective := fun t _ z _ => by
        have h2 : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => Complex.exp (t * θ * Complex.I) * z)
            (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (t * θ * Complex.I))) z :=
          (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (t * θ * Complex.I))).hasFDerivAt
        rw [h2.hasMFDerivAt.mfderiv]
        exact mulLeft_bijective₀ _ (Complex.exp_ne_zero _) }
  exact hΦ.mpullbackForm_sub_mem_locExact hμ (subset_univ _) hμ (subset_univ _) hu

/-! ### Translations -/

section translation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {n : ℕ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem mfderiv_translation (a x : V) (t : ℝ) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y => y + t • a) x = ContinuousLinearMap.id ℝ V :=
  ((hasFDerivAt_id x).add_const (t • a)).hasMFDerivAt.mfderiv

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem mfderiv_translation_time (a x : V) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s : ℝ => x + s • a) t (1 : ℝ) : V) = a := by
  have h : HasFDerivAt (fun s : ℝ => x + s • a) ((1 : ℝ →L[ℝ] ℝ).smulRight a) t :=
    ((hasFDerivAt_id t).smul_const a).const_add x
  exact (congrArg (fun L : ℝ →L[ℝ] V => L 1) h.hasMFDerivAt.mfderiv).trans (one_smul ℝ a)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
private theorem mpullbackForm_translation {k : ℕ} (u : V → V [⋀^Fin k]→L[ℝ] F) (a x : V) (t : ℝ) :
    mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y => y + t • a) u x = u (x + t • a) :=
  ContinuousAlternatingMap.ext fun v => congrArg (u (x + t • a)) (funext fun i =>
    congrArg (fun L : V →L[ℝ] V => L (v i)) (mfderiv_translation a x t))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The translations by `t • a` are a homotopy through local diffeomorphisms. -/
theorem isLocalDiffeoHomotopyOn_translation (a : V) :
    IsLocalDiffeoHomotopyOn 𝓘(ℝ, V) 𝓘(ℝ, V) (fun p : ℝ × V => p.2 + p.1 • a) univ univ where
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  exists_contMDiffOn := ⟨univ, isOpen_univ, subset_univ _,
    (contMDiff_snd.add (contMDiff_fst.smul contMDiff_const)).contMDiffOn⟩
  mapsTo := mapsTo_univ _ _
  bijective t _ x _ := by
    rw [mfderiv_translation]
    exact Function.bijective_id

/-- **A closed form `u` in `L²` and its translate by `a` differ by the derivative of a form whose
norm is at most `‖a‖ ‖u‖`.** -/
theorem exists_mhasWeakExtDeriv_translation_sub {u : V → V [⋀^Fin (n + 1)]→L[ℝ] F}
    (hu : MemLpForm 𝓘(ℝ, V) u 2 volume) (h : MHasWeakExtDeriv 𝓘(ℝ, V) univ u fun _ => 0) (a : V) :
    ∃ v : V → V [⋀^Fin n]→L[ℝ] F, MemLpForm 𝓘(ℝ, V) v 2 volume ∧
      MHasWeakExtDeriv 𝓘(ℝ, V) univ v (fun x => u (x + a) - u x) ∧
        eLpNorm (fun x => formNorm (V := V) (v x)) 2 volume ≤
          ‖a‖₊ * eLpNorm (fun x => formNorm (V := V) (u x)) 2 volume := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure V)
  have hΦ := isLocalDiffeoHomotopyOn_translation a
  have h1 := eLpNorm_homotopyOperator_le_of_isometry (u := u) (c := ‖a‖₊) hμ subset_rfl hμ
    subset_rfl hΦ one_le_two ENNReal.ofNat_ne_top (hu.aestronglyMeasurable.restrict univ)
    (fun t _ x _ v => by simp only [mfderiv_translation]; rfl)
    (fun t _ => by
      rw [Measure.restrict_univ]
      exact (measurePreserving_add_right volume (t • a)).map_eq.le)
    fun t _ x _ => by
      rw [mfderiv_translation_time]
      exact norm_tangentSpace_vectorSpace.le
  simp only [Measure.restrict_univ] at h1
  have key {k : ℕ} (w : V → V [⋀^Fin k]→L[ℝ] F) (x : V) : formNorm (V := V) (w x) =
      formNorm (V := TangentSpace 𝓘(ℝ, V) x) (w x) :=
    (FormFibre.norm_eq_formNorm ((FormFibre.equivL V F k).symm (w x))).symm.trans
      (formNorm_tangentSpace w x).symm
  let v : V → V [⋀^Fin n]→L[ℝ] F := homotopyOperator 𝓘(ℝ, V) 𝓘(ℝ, V) (fun p => p.2 + p.1 • a) u
  refine ⟨v, ⟨h1.1, ?_⟩, (h.homotopyOperator hμ subset_rfl hΦ).congr (fun _ _ => rfl)
    fun x _ => ?_, ?_⟩
  · exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h1.2.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.memLp_formNorm.eLpNorm_lt_top))
  · rw [homotopyOperator_zero, sub_zero]
    refine (congrArg₂ _ (mpullbackForm_translation u a x 1)
      (mpullbackForm_translation u a x 0)).trans ?_
    rw [one_smul, zero_smul, add_zero]
    rfl
  · simp only [key v, key u]
    exact h1.2

/-- **The fundamental theorem of calculus for a function with a weak derivative** `η`: for almost
all `x` the difference `f (x + a) - f x` is the integral of `η` over the segment from `x` to `x +
a`. -/
theorem ae_sub_eq_integral_of_mhasWeakExtDeriv {f : V → F} {η : V → V [⋀^Fin 1]→L[ℝ] F}
    (h : MHasWeakExtDeriv 𝓘(ℝ, V) univ (mzeroForm 𝓘(ℝ, V) f) η) (a : V) :
    ∀ᵐ x : V, f (x + a) - f x = ∫ t in Icc (0 : ℝ) 1, η (x + t • a) fun _ => a := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure V)
  have hΦ := isLocalDiffeoHomotopyOn_translation a
  filter_upwards [h.homotopyOperator_ae_eq hμ subset_rfl hΦ hμ] with x hx
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V F (Fin 0)).symm.toContinuousLinearEquiv
  have h1 := congrArg L (hx trivial)
  have h2 (t : ℝ) : L (homotopyIntegrand 𝓘(ℝ, V) 𝓘(ℝ, V) (fun p => p.2 + p.1 • a) η t x) =
      η (x + t • a) fun _ => a := by
    refine (homotopyIntegrand_apply (((contMDiff_snd.add (contMDiff_fst.smul
      contMDiff_const)).mdifferentiable one_ne_zero) _) η 0).trans ?_
    refine congrArg (η (x + t • a)) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact mfderiv_translation_time a x t
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine congrArg₂ (fun y z : V => f y - f z) ?_ ?_
    · exact congrArg (x + ·) (one_smul ℝ a).symm
    · exact ((congrArg (x + ·) (zero_smul ℝ a)).trans (add_zero x)).symm
  · exact (L.integral_comp_comm _).symm.trans (integral_congr_ae (.of_forall h2))

end translation

section leftTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {γ : ℝ → G}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The left translations by the points of a path are a homotopy through local diffeomorphisms. -/
theorem isLocalDiffeoHomotopyOn_mul_left (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) :
    IsLocalDiffeoHomotopyOn I I (fun p : ℝ × G => γ p.1 * p.2) univ univ where
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  exists_contMDiffOn := ⟨univ, isOpen_univ, subset_univ _,
    ((hγ.comp contMDiff_fst).mul contMDiff_snd).contMDiffOn⟩
  mapsTo := mapsTo_univ _ _
  bijective t _ x _ :=
    let L : G ≃ₘ^∞⟮I, I⟯ G := ⟨Equiv.mulLeft (γ t), contMDiff_mul_left, contMDiff_mul_left⟩
    (L.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- **On a Lie group the left translates of a closed form by the ends of a path differ by an exact
form.** The form has locally integrable coefficients, and the derivatives are weak derivatives.
Example for `MHasWeakExtDeriv.homotopyOperator_of_t2Space`. -/
theorem exists_mhasWeakExtDeriv_mul_left_sub [BoundarylessManifold I G] [SecondCountableTopology G]
    [T2Space G] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
    {u : ∀ x : G, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : MHasWeakExtDeriv I univ u fun _ => 0) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) :
    ∃ v : ∀ x : G, TangentSpace I x [⋀^Fin n]→L[ℝ] F, MHasWeakExtDeriv I univ v fun x =>
      mpullbackForm I I (γ 1 * ·) u x - mpullbackForm I I (γ 0 * ·) u x := by
  refine ⟨_, (h.homotopyOperator_of_t2Space (isLocalDiffeoHomotopyOn_mul_left hγ)).congr
    (fun _ _ => rfl) fun x _ => ?_⟩
  rw [homotopyOperator_zero, sub_zero]

/-- The case of the circle, with the path `t ↦ exp (i t θ)`. -/
example (θ : ℝ) {u : ∀ x : Circle, TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : MHasWeakExtDeriv (𝓡 1) univ u fun _ => 0) :
    ∃ v : ∀ x : Circle, TangentSpace (𝓡 1) x [⋀^Fin 0]→L[ℝ] ℝ,
      MHasWeakExtDeriv (𝓡 1) univ v fun x =>
        mpullbackForm (𝓡 1) (𝓡 1) (Circle.exp (1 * θ) * ·) u x -
          mpullbackForm (𝓡 1) (𝓡 1) (Circle.exp (0 * θ) * ·) u x :=
  exists_mhasWeakExtDeriv_mul_left_sub (γ := fun t => Circle.exp (t * θ)) h
    (contMDiff_circleExp.comp (contMDiff_id.mul contMDiff_const))

end leftTranslation

end HodgeExamples
