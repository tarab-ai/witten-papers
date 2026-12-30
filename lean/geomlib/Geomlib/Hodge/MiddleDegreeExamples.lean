/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.MiddleDegree
import Geomlib.Hodge.PoincareDualityExamples
import Geomlib.Manifold.Star.Coefficients

/-!
# Examples for the middle degree and for primitives with bounds

* `HodgeExamples.torusDz`: the form `dz = dθ₁ + i dθ₂` on the flat torus. It is harmonic, with
  `*dz = -i dz`, so that the hypotheses of the theorems on the middle degree hold with `c = -i`.
  `HodgeExamples.norm_toLp_torusDz_sq`: its norm is, up to the factor `i`, its
  self-intersection number. `HodgeExamples.torusDz_notMem_locExact`: it is not exact.
* `HodgeExamples.poincareDuality_torusDz`: a value of the duality, `([dz], [dz]) ↦ -i ∫ |dz|²`.
* `HodgeExamples.eq_zero_of_mem_closure_of_hodgeStar_mem_ker`: on a vector space a closed and
  coclosed form in `L²` that is a limit of closed forms with compact support is zero.
* Primitives with bounds on the punctured plane.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ManifoldOrientation
open MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "μ𝓣" => riemannianVolume 𝓣 (Circle × Circle)

namespace HodgeExamples

/-- The form `dθ₁ + i dθ₂` on the torus, with complex values. If the torus is the quotient of `ℂ` by
a lattice, this is the form `dz`. -/
noncomputable def torusDz (z : Circle × Circle) : TangentSpace 𝓣 z [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (angleForm Prod.fst z) +
    Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap (angleForm Prod.snd z)

theorem contMDiffFormOn_torusDz : ContMDiffFormOn 𝓣 ∞ torusDz univ :=
  ((contMDiffFormOn_angleForm contMDiff_fst).clm_comp Complex.ofRealCLM).add
    (((contMDiffFormOn_angleForm contMDiff_snd).clm_comp Complex.ofRealCLM).const_smul Complex.I)

theorem mextDeriv_torusDz : mextDeriv 𝓣 torusDz = 0 := funext fun z => by
  have h {p : Circle × Circle → Circle} (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) :=
    (contMDiffFormOn_angleForm hp).mdifferentiableFormAt isOpen_univ (by simp) (mem_univ z)
  have h' {p : Circle × Circle → Circle} (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) :=
    ((contMDiffFormOn_angleForm hp).clm_comp Complex.ofRealCLM).mdifferentiableFormAt isOpen_univ
      (by simp) (mem_univ z)
  refine (mextDeriv_add (h' contMDiff_fst) (((contMDiffFormOn_angleForm contMDiff_snd).clm_comp
    Complex.ofRealCLM).const_smul Complex.I |>.mdifferentiableFormAt isOpen_univ (by simp)
      (mem_univ z))).trans ?_
  rw [mextDeriv_const_smul, mextDeriv_clm_comp (h contMDiff_fst),
    mextDeriv_clm_comp (h contMDiff_snd), mextDeriv_angleForm contMDiff_fst,
    mextDeriv_angleForm contMDiff_snd]
  ext v
  simp

/-- `*dz = -i dz`. -/
theorem formStar_torusDz (h : 1 + 1 = finrank ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) (z : Circle × Circle) :
    formStar torusOrientation.toFun h torusDz z = -Complex.I • torusDz z := by
  have h1 (p : Circle × Circle → Circle) := formStar_clm_comp (o := torusOrientation.toFun) h
    Complex.ofRealCLM (angleForm p) z
  refine (hodgeStar_add _ _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (h1 Prod.fst) ((hodgeStar_smul _ _ _ _).trans
    (congrArg (Complex.I • ·) (h1 Prod.snd)))).trans ?_
  rw [formStar_angleForm_fst, formStar_angleForm_snd]
  ext v
  simp [torusDz, ← mul_assoc]
  ring

theorem memLpForm_torusDz : MemLpForm 𝓣 torusDz 2 μ𝓣 :=
  (contMDiffFormOn_torusDz.of_le (by simp)).memLpForm_of_compactSpace 2

/-- The form `dz` is not zero in `L²`: its real part is `dθ₁`. -/
theorem toLp_torusDz_ne_zero : memLpForm_torusDz.toLp ≠ 0 := fun h => by
  refine toLp_angleForm_fst_ne_zero ((LpForm.toLp_eq_iff _).2 ?_)
  filter_upwards [(LpForm.toLp_eq_iff memLpForm_torusDz).1 h,
    LpForm.coeFn_zero (I := 𝓣) (F := ℂ) (n := 1) (p := 2) (μ := μ𝓣),
    LpForm.coeFn_zero (I := 𝓣) (F := ℝ) (n := 1) (p := 2) (μ := μ𝓣)] with z h1 h2 h3
  rw [h3]
  ext v
  simpa [torusDz] using congrArg Complex.re (DFunLike.congr_fun (h1.trans h2) v)

theorem hodgeStar_toLp_torusDz : LpForm.hodgeStar ℂ torusOrientation.isOrientationOn (by simp)
    finrank_torus_eq memLpForm_torusDz.toLp = -Complex.I • memLpForm_torusDz.toLp := by
  rw [LpForm.hodgeStar_toLp, ← LpForm.toLp_const_smul]
  exact (MemLpForm.toLp_eq_toLp_iff _ _).2
    (Eventually.of_forall fun z => formStar_torusDz finrank_torus_eq z)

/-- The form `dz` is harmonic. -/
theorem torusDz_mem_harmonic :
    memLpForm_torusDz.toLp ∈ LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1 := by
  have hμ : IsLocallyHaarOn 𝓣 univ μ𝓣 := isLocallyHaarOn_riemannianVolume
  have h1 : memLpForm_torusDz.toLp ∈ (LpForm.extDeriv 𝓣 ℂ 1 2 μ𝓣 univ ℂ).ker := by
    have h2 := (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ
      (contMDiffFormOn_torusDz.of_le (by simp)))
    rw [mextDeriv_torusDz] at h2
    exact (LpForm.mem_ker_extDeriv_iff hμ).2 (h2.congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp memLpForm_torusDz).mono fun x hx _ => hx.symm)
        (Eventually.of_forall fun _ _ => rfl))
  refine Submodule.mem_inf.2 ⟨h1, ?_⟩
  rw [← LpForm.hodgeStar_mem_ker_extDeriv_iff_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace
    torusOrientation.isOrientationOn finrank_torus_eq, hodgeStar_toLp_torusDz]
  exact Submodule.smul_mem _ _ h1

private theorem starProjection_torusDz :
    (LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1).starProjection memLpForm_torusDz.toLp =
      memLpForm_torusDz.toLp :=
  (LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1).starProjection_eq_self_iff.2 torusDz_mem_harmonic

private theorem hodgeStar_starProjection_torusDz :
    LpForm.hodgeStar ℂ torusOrientation.isOrientationOn (by simp) finrank_torus_eq
      ((LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1).starProjection memLpForm_torusDz.toLp) =
        -Complex.I • (LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1).starProjection memLpForm_torusDz.toLp := by
  rw [starProjection_torusDz, hodgeStar_toLp_torusDz]

private theorem torusDz_mem : memLpForm_torusDz.toLp ∈
    LpForm.compactlySupportedIn 𝓣 ℂ 1 2 μ𝓣 univ ℂ ⊓ (LpForm.extDeriv 𝓣 ℂ 1 2 μ𝓣 univ ℂ).ker :=
  ⟨LpForm.compactlySupportedIn_univ.ge Submodule.mem_top,
    LpForm.harmonic_le_ker 1 torusDz_mem_harmonic⟩

/-- **The norm of `dz` is its self-intersection number, up to the factor `i`.** All hypotheses
of the theorems on the middle degree hold for the form `dz` with the number `c = -i`. -/
theorem norm_toLp_torusDz_sq : ((‖memLpForm_torusDz.toLp‖ ^ 2 : ℝ) : ℂ) = Complex.I *
    inner ℂ memLpForm_torusDz.toLp (LpForm.hodgeStar ℂ torusOrientation.isOrientationOn (by simp)
      finrank_torus_eq memLpForm_torusDz.toLp) := by
  have h2 := LpForm.norm_starProjection_harmonic_sq torusOrientation.isOrientationOn
    finrank_torus_eq hodgeStar_starProjection_torusDz torusDz_mem
  rw [starProjection_torusDz] at h2
  exact h2.trans (by ring)

/-- **The form `dz` is not exact**, not even locally in `L²`, since its projection to the harmonic
forms is not zero. -/
theorem torusDz_notMem_locExact : torusDz ∉ LpForm.locExact 𝓣 ℂ μ𝓣 ℂ isOpen_univ 1 := fun h => by
  refine toLp_torusDz_ne_zero (starProjection_torusDz.symm.trans
    ((LpForm.starProjection_harmonic_eq_zero_iff torusOrientation.isOrientationOn finrank_torus_eq
      hodgeStar_starProjection_torusDz torusDz_mem).2 ?_))
  exact LpForm.mem_locExact_congr_ae isLocallyHaarOn_riemannianVolume subset_rfl h
    ((LpForm.coeFn_toLp memLpForm_torusDz).mono fun x hx _ => hx.symm)

/-- **A value of the duality**: the class of `dz`, twice, gives `∫ ⟨dz, *dz⟩ = -i ∫ |dz|²`. This
is `-∫ dz̄ ∧ dz`, since `dz̄ ∧ dz = 2 i dθ₁ ∧ dθ₂` and `|dz|² = 2`. -/
theorem poincareDuality_torusDz
    (h : 1 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    DeRhamCohomology.poincareDuality torusOrientation.isOrientationOn h
        (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz)
        (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz) =
      -Complex.I * ((∫ x, formNorm (torusDz x) ^ 2 ∂μ𝓣 : ℝ) : ℂ) := by
  rw [DeRhamCohomology.poincareDuality_of, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [formStar_torusDz h x, formInner_smul_right, formInner_self]
  norm_num

/-- The torus with the opposite orientation: the value changes its sign. -/
example (h : 1 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    DeRhamCohomology.poincareDuality torusOrientation.isOrientationOn.neg h
        (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz)
        (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz) =
      Complex.I * ((∫ x, formNorm (torusDz x) ^ 2 ∂μ𝓣 : ℝ) : ℂ) := by
  have h1 := DeRhamCohomologyOn.poincareDuality_neg torusOrientation.isOrientationOn h
    (DeRhamCohomology.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz)
    ((DeRhamCohomologyCompact.equivOfCompactSpace 𝓣 (Circle × Circle) ℂ 1 ℂ).symm
      (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz))
  exact h1.trans ((congrArg Neg.neg (poincareDuality_torusDz h)).trans (by ring))

/-- The torus with the metric of an immersion in a Euclidean space, for example the surface in the
space of dimension 3: the value of the duality is the one for the flat metric. -/
example (h : 1 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) {m : ℕ}
    (f : Circle × Circle → EuclideanSpace ℝ (Fin m)) (hf : ContMDiff 𝓣 𝓘(ℝ, _) (0 + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓣 𝓘(ℝ, _) f x)) :
    (letI : RiemannianBundle fun x : Circle × Circle => TangentSpace 𝓣 x :=
        ⟨(ContMDiffRiemannianMetric.ofImmersion f hf hinj).toRiemannianMetric⟩;
      haveI := (ContMDiffRiemannianMetric.ofImmersion f hf hinj).isContinuousRiemannianBundle;
      DeRhamCohomology.poincareDuality torusOrientation.isOrientationOn h
        (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz)
        (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz)) =
      -Complex.I * ((∫ x, formNorm (torusDz x) ^ 2 ∂μ𝓣 : ℝ) : ℂ) := by
  refine Eq.trans ?_ (poincareDuality_torusDz h)
  have h1 := DeRhamCohomologyOn.poincareDuality_eq_of_metrics (F := ℂ) (𝕜 := ℂ)
    (ContMDiffRiemannianMetric.ofImmersion f hf hinj).toRiemannianMetric
    (RiemannianBundle.g (E := fun x : Circle × Circle => TangentSpace 𝓣 x))
    (ContMDiffRiemannianMetric.ofImmersion f hf hinj).isContinuousRiemannianBundle inferInstance
    torusOrientation.isOrientationOn h
  exact DFunLike.congr_fun (DFunLike.congr_fun h1
      (DeRhamCohomology.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz))
    ((DeRhamCohomologyCompact.equivOfCompactSpace 𝓣 (Circle × Circle) ℂ 1 ℂ).symm
      (.of ℂ contMDiffFormOn_torusDz mextDeriv_torusDz))

/-- Since `dz` is not exact, it is not orthogonal to the projections of all closed forms. -/
example : ∃ z ∈ LpForm.compactlySupportedIn 𝓣 ℂ 1 2 μ𝓣 univ ℂ ⊓
      (LpForm.extDeriv 𝓣 ℂ 1 2 μ𝓣 univ ℂ).ker,
    inner ℂ memLpForm_torusDz.toLp ((LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1).starProjection z) ≠ 0 := by
  by_contra! h
  refine torusDz_notMem_locExact (LpForm.mem_locExact_congr_ae isLocallyHaarOn_riemannianVolume
    subset_rfl ((LpForm.mem_locExact_iff_forall_starProjection torusOrientation.isOrientationOn
      finrank_torus_eq hodgeStar_toLp_torusDz torusDz_mem_harmonic).2 h) ?_)
  exact (LpForm.coeFn_toLp memLpForm_torusDz).mono fun x hx _ => hx

/-- **On the torus every closed form in `L²` is a harmonic form plus an exact one.** The primitive
is locally in `L²`. -/
example {z : LpForm 𝓣 ℂ 1 2 μ𝓣} (hz : z ∈ (LpForm.extDeriv 𝓣 ℂ 1 2 μ𝓣 univ ℂ).ker) :
    ∃ h ∈ LpForm.harmonic 𝓣 ℂ μ𝓣 univ ℂ 1, (↑(z - h) : ∀ x, TangentSpace 𝓣 x [⋀^Fin 1]→L[ℝ] ℂ) ∈
      LpForm.locExact 𝓣 ℂ μ𝓣 ℂ isOpen_univ 1 :=
  ⟨_, Submodule.starProjection_apply_mem _ z,
    LpForm.sub_starProjection_harmonic_mem_locExact isLocallyHaarOn_riemannianVolume hz⟩

/-- The numbers `c` with `*h = c h` in the middle degree: here `c = -i` and `c² = -1`. For forms
with real values there is no such `h` except `0`. -/
example : (-Complex.I) ^ 2 = (-1) ^ 1 ∧ ∀ (c : ℝ) (h : LpForm 𝓣 ℝ 1 2 μ𝓣),
    LpForm.hodgeStar ℝ torusOrientation.isOrientationOn (by simp) finrank_torus_eq h = c • h →
      h = 0 :=
  ⟨LpForm.sq_eq_of_hodgeStar_eq torusOrientation.isOrientationOn finrank_torus_eq
    hodgeStar_toLp_torusDz toLp_torusDz_ne_zero, fun c h h1 => by
      by_contra h0
      have h2 := LpForm.sq_eq_of_hodgeStar_eq torusOrientation.isOrientationOn finrank_torus_eq
        h1 h0
      rw [zero_add, pow_one] at h2
      linarith [sq_nonneg c]⟩

/-- A form with real values has the same norm as a form with complex values. -/
example (z : Circle × Circle) (α : TangentSpace 𝓣 z [⋀^Fin 1]→L[ℝ] ℝ) :
    formNorm (Complex.ofRealLI.toContinuousLinearMap.compContinuousAlternatingMap α) = formNorm α :=
  formNorm_linearIsometry_comp Complex.ofRealLI α

/-! ### Vanishing by cutting off -/

/-- **On a Euclidean space** let `u` be a limit in `L²` of closed forms with compact support, and
let `d(*u) = 0`, where the degree of `*u` is positive. Then `u = 0`: the form `*u` is exact, since
the vector space has no cohomology. -/
theorem eq_zero_of_mem_closure_of_hodgeStar_mem_ker {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {k l : ℕ}
    (h : k + 1 + l = finrank ℝ V) {u : LpForm 𝓘(ℝ, V) ℝ l 2 (riemannianVolume 𝓘(ℝ, V) V)}
    (hu : u ∈ (LpForm.compactlySupportedIn 𝓘(ℝ, V) ℝ l 2 (riemannianVolume 𝓘(ℝ, V) V) univ ℝ ⊓
      (LpForm.extDeriv 𝓘(ℝ, V) ℝ l 2 (riemannianVolume 𝓘(ℝ, V) V) univ ℝ).ker).topologicalClosure)
    (h1 : LpForm.hodgeStar ℝ (vectorSpaceOrientation V).isOrientationOn (by simp) h u ∈
      (LpForm.extDeriv 𝓘(ℝ, V) ℝ (k + 1) 2 (riemannianVolume 𝓘(ℝ, V) V) univ ℝ).ker) : u = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := 𝓘(ℝ, V)) (M := V)
  refine LpForm.eq_zero_of_mem_closure_of_hodgeStar_mem_locExact
    (vectorSpaceOrientation V).isOrientationOn h hu ?_
  have h2 := (DeRhamCohomologyOn.equivLoc ℝ (k + 1) ℝ hμ subset_rfl
    isOpen_univ).toEquiv.subsingleton_congr.1 (DeRhamCohomology.subsingleton_vectorSpace V ℝ k ℝ)
  have h3 := (LpForm.mem_ker_extDeriv_iff hμ).1 h1
  have h4 := (Submodule.Quotient.mk_eq_zero _).1 (h2.elim
    (Submodule.Quotient.mk ⟨_, (LpForm.memLpForm _).locMemLpFormOn univ, h3⟩) 0)
  exact h4

/-! ### Primitives with bounds -/

/-- The theorem on primitives for the punctured plane and forms with support in the annulus
`1 ≤ |z| ≤ 2`, in degree `1`. The form `ψ = d(χ)`, where `χ` is `1` near `0`, shows that it is not
enough to have a primitive with compact support in the plane. -/
example : ∃ (L' : Set ℂ) (C : ℝ), IsCompact L' ∧ annulus ⊆ L' ∧ L' ⊆ {0}ᶜ ∧
    ∀ ψ ∈ LpForm.supportedIn 𝓘(ℝ, ℂ) ℝ 1 2 (riemannianVolume 𝓘(ℝ, ℂ) ℂ) annulus ℝ,
      (∃ v, MHasWeakExtDeriv 𝓘(ℝ, ℂ) {0}ᶜ v ψ ∧
        LocMemLpFormOn 𝓘(ℝ, ℂ) v 2 (riemannianVolume 𝓘(ℝ, ℂ) ℂ) {0}ᶜ ∧ ∃ K, IsCompact K ∧
          K ⊆ {0}ᶜ ∧ ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ, x ∉ K → v x = 0) →
      ∃ η ∈ LpForm.supportedIn 𝓘(ℝ, ℂ) ℝ 0 2 (riemannianVolume 𝓘(ℝ, ℂ) ℂ) L' ℝ,
        (η, ψ) ∈ (LpForm.extDeriv 𝓘(ℝ, ℂ) ℝ 0 2 (riemannianVolume 𝓘(ℝ, ℂ) ℂ) univ ℝ).graph ∧
          ‖η‖ ≤ C * ‖ψ‖ :=
  LpForm.exists_extDeriv_primitive_bound
    ((vectorSpaceOrientation ℂ).isOrientationOn.mono (subset_univ _) isOpen_compl_singleton)
      (by simp) isCompact_annulus annulus_subset

end HodgeExamples
