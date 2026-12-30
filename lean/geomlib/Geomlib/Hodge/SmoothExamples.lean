/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Eigenforms
import Geomlib.Hodge.Examples
import Geomlib.Hodge.FlatHarmonic
import Geomlib.Manifold.Star.SignExamples
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Smooth harmonic forms and eigenforms: examples

The theorems of `Geomlib.Hodge.HarmonicSmooth` and `Geomlib.Hodge.Eigenforms` on the unit sphere of
an oriented Euclidean space, with the metric of the ambient space, and on the line.

* `HodgeExamples.exists_ae_eq_smul_sphereForm`: a harmonic form of top degree in `L²` is almost
  everywhere a constant multiple of the volume form `ι_x vol`. Here `h` is given only almost
  everywhere, and `δh = 0` only in the sense of the closed operator; the theorem on regularity
  gives a smooth representative, and its star is a function with zero derivative.
* `HodgeExamples.sphereForm_mem_harmonic`: the volume form is harmonic, and it is not zero
  (`MetricExamples.sphereForm_ne_zero`), so the hypotheses of the first theorem can be satisfied.
* The theorem of Hodge for smooth closed forms and the Hodge decomposition of smooth forms on a
  sphere.
* `HodgeExamples.laplace_eq_sin`: the form `sin x dx` is an eigenform for the eigenvalue 1.
* `HodgeExamples.harmonicOnNhd_angularForm`: the components of the angular form
  `(x dy - y dx) / (x² + y²)` are harmonic functions on the punctured plane.
-/

open MeasureTheory Set Filter Module Bundle MetricExamples
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1 + 1)] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)] (o : Orientation ℝ V (Fin (n + 1 + 1)))

local notation "vol" => riemannianVolume (𝓡 (n + 1)) (Metric.sphere (0 : V) 1)

/-- The volume form of the sphere is in `L²`. -/
theorem memLpForm_sphereForm : MemLpForm (𝓡 (n + 1)) (sphereForm (n := n + 1) o) 2 vol :=
  ((contMDiffFormOn_sphereForm o).of_le (by simp)).memLpForm_of_compactSpace 2

/-- The volume form of the sphere is a harmonic form in `L²`. -/
theorem sphereForm_mem_harmonic : (memLpForm_sphereForm o).toLp ∈
    LpForm.harmonic (𝓡 (n + 1)) ℝ vol univ ℝ (n + 1) :=
  LpForm.toLp_mem_harmonic_succ hasSmallCutoffs_of_compactSpace
    (isContDiffMetric_sphere.of_le (by simp)) ((contMDiffFormOn_sphereForm o).of_le (by simp)) _
    (mextDeriv_sphereForm o) (mcodiff_sphereForm o)

/-- **The harmonic forms of top degree on a sphere** are the constant multiples of the volume form.
A form `h ∈ L²` with `δh = 0` is almost everywhere equal to `c • ι_x vol` with a constant `c`. -/
theorem exists_ae_eq_smul_sphereForm {h : LpForm (𝓡 (n + 1)) ℝ (n + 1) 2 vol}
    (hh : h ∈ LpForm.harmonic (𝓡 (n + 1)) ℝ vol univ ℝ (n + 1)) :
    ∃ c : ℝ, ∀ᵐ x ∂vol, h x = c • sphereForm (n := n + 1) o x := by
  have hμ : IsLocallyHaarOn (𝓡 (n + 1)) univ vol := isLocallyHaarOn_riemannianVolume
  have ho := (sphereOrientation (n := n + 1) o).isOrientationOn
  have hd : 0 + (n + 1) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  obtain ⟨s, hs, h1, -, h2⟩ := LpForm.exists_contMDiffFormOn_of_harmonic_succ
    isContDiffMetric_sphere isOpen_univ Measure.restrict_univ hh
  -- the star of `s` is a function whose derivative is zero
  have h3 : ContMDiffFormOn (𝓡 (n + 1)) ∞ (formStar (sphereOrientation (n := n + 1) o).toFun hd s)
      univ := hs.formStar ho le_rfl isContDiffMetric_sphere hd
  have h4 : MHasWeakExtDeriv (𝓡 (n + 1)) univ
      (formStar (sphereOrientation (n := n + 1) o).toFun hd s) fun _ => 0 := by
    refine (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ (h3.of_le (by simp))).congr
      (fun _ _ => rfl) fun x hx => ?_
    have h5 := h2 x hx
    rw [mcodiff_eq_starDStar ho hd hx, starDStar, smul_eq_zero, formStar_eq_zero_iff] at h5
    exact h5.resolve_left (pow_ne_zero _ (by norm_num))
  have hV : 1 < Module.rank ℝ V := by
    rw [← finrank_eq_rank, (Fact.out : finrank ℝ V = n + 1 + 1)]
    exact_mod_cast (by omega : 1 < n + 1 + 1)
  have : PreconnectedSpace (Metric.sphere (0 : V) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hV 0 1)
  obtain ⟨c, hc⟩ := h4.exists_ae_eq_const hμ subset_rfl isPreconnected_univ
  refine ⟨c, ?_⟩
  filter_upwards [h1, hc] with x h5 h6
  rw [h5 (mem_univ x)]
  have h7 := h6 (mem_univ x)
  have h9 := congrFun (formStar_sphereForm o hd) x
  have h10 : c • mzeroForm (𝓡 (n + 1)) (fun _ : Metric.sphere (0 : V) 1 => (1 : ℝ)) x =
      mzeroForm (𝓡 (n + 1)) (fun _ => c) x := by
    ext w
    simp [mzeroForm_apply]
  exact hodgeStar_injective _ hd (h7.trans (h10.symm.trans
    ((congrArg (c • ·) h9.symm).trans (hodgeStar_smul _ hd c _).symm)))

/-- The theorem of Hodge on a sphere. -/
example {ω : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 (n + 1)) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hω : ContMDiffFormOn (𝓡 (n + 1)) ∞ ω univ) (h : ∀ x, mextDeriv (𝓡 (n + 1)) ω x = 0) :=
  hω.exists_harmonic_add_mextDeriv h isContDiffMetric_sphere

/-- The Hodge decomposition of a smooth form on a sphere. -/
example {k : ℕ}
    {ω : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 (n + 1)) x [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hω : ContMDiffFormOn (𝓡 (n + 1)) ∞ ω univ) :=
  hω.exists_hodge_decomposition isContDiffMetric_sphere

/-! ### An eigenform on the line -/

open FormExamples

/-- **The form `sin x dx` on the line** satisfies the hypotheses of
`exists_contMDiffFormOn_of_laplace_eq` with the constant `c = 1`: here `du = 0`, `δu = -cos` and
`d(-cos) = sin x dx`. Every form `u` which is equal to it almost everywhere satisfies them, too. -/
theorem laplace_eq_sin {u : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ} (hu : ∀ᵐ x, u x = Real.sin x • dt) :
    ∃ s : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ, ContMDiffFormOn 𝓘(ℝ, ℝ) ∞ s univ ∧
      (∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℝ) ℝ, x ∈ univ → u x = s x) ∧ ∀ x ∈ (univ : Set ℝ),
        mcodiff 𝓘(ℝ, ℝ) (mextDeriv 𝓘(ℝ, ℝ) s) x + mextDeriv 𝓘(ℝ, ℝ) (mcodiff 𝓘(ℝ, ℝ) s) x =
          (1 : ℝ) • s x + (0 : TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ) := by
  have hμ : IsLocallyHaarOn 𝓘(ℝ, ℝ) univ (volume : Measure ℝ) :=
    isLocallyHaarOn_univ_of_isAddHaar volume
  have hs {m : ℕ} {w : ℝ → ℝ [⋀^Fin m]→L[ℝ] ℝ} (hw : ContDiff ℝ ∞ w) :
      ContMDiffFormOn 𝓘(ℝ, ℝ) ∞ w univ :=
    (contMDiffFormOn_iff_contDiffOn isOpen_univ le_rfl).2 hw.contDiffOn
  have hL {m : ℕ} {w : ℝ → ℝ [⋀^Fin m]→L[ℝ] ℝ} (hw : ContDiff ℝ ∞ w) :
      LocMemLpFormOn 𝓘(ℝ, ℝ) w 2 volume univ :=
    ((hs hw).of_le (by simp)).locMemLpFormOn isOpen_univ 2
  have h0 : ContDiff ℝ ∞ fun x : ℝ => Real.sin x • dt := Real.contDiff_sin.smul contDiff_const
  have h1 : ContDiff ℝ ∞ fun x : ℝ => const ℝ (-deriv Real.sin x) := by
    have h2 : (fun x : ℝ => const ℝ (-deriv Real.sin x)) = fun x => (-Real.cos x) • const ℝ 1 := by
      simp only [smul_const, mul_one, Real.deriv_sin]
    rw [h2]
    exact Real.contDiff_cos.neg.smul contDiff_const
  have h2 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => Real.sin x • dt) fun _ => 0 :=
    (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ ((hs h0).of_le (by simp))).congr
      (fun _ _ => rfl) fun x _ => ContinuousAlternatingMap.eq_zero_of_finrank_lt
        (V := TangentSpace 𝓘(ℝ, ℝ) x) (by change finrank ℝ ℝ < 2; simp) _
  have h3 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => const ℝ (-deriv Real.sin x))
      fun x => Real.sin x • dt := by
    refine (mhasWeakExtDeriv_iff volume).2 ?_
    have h : LocallyLipschitzOn univ fun x => -Real.cos x :=
      (Real.contDiff_cos.neg (n := 1)).locallyLipschitz.locallyLipschitzOn
    refine ((weak_const 1 isOpen_univ).lipschitz_smul h).congr (fun x _ => ?_) fun x _ => ?_
    · rw [Real.deriv_sin]
      exact (smul_const _ 1).trans (by rw [mul_one])
    · beta_reduce
      rw [oneWedge_const, fderiv_apply_one_eq_deriv, mul_one, smul_zero, add_zero]
      simp
  have hv := riemannianVolume_eq_volume (V := ℝ)
  refine exists_contMDiffFormOn_of_laplace_eq (f := fun _ => 0) (p := fun _ => 0)
    (isContDiffMetric_euclidean le_rfl) (a := fun _ => 0)
    (h2.congr_ae hμ subset_rfl (hu.mono fun _ hx _ => hx.symm) (.of_forall fun _ _ => rfl)) ?_ ?_
    h3 ?_ ?_ ?_ ?_ ?_ ?_ .zero <;> rw [hv]
  · exact (weakCodiff_smul_dt Real.contDiff_sin).congr_ae (hu.mono fun _ hx _ => hx.symm)
      (.of_forall fun _ _ => rfl)
  · exact .zero isOpen_univ
  · exact hu.mono fun x hx _ => by
      rw [hx]
      exact (zero_add _).trans ((one_smul ℝ _).symm.trans (add_zero _).symm)
  · exact (hL h0).congr_ae (hu.mono fun _ hx _ => hx.symm)
  · exact .zero
  · exact hL h1
  · exact .zero
  · exact hL h0

/-- The angular form is coclosed on the punctured plane. -/
theorem flatCodiff_angularForm {z : ℂ} (hz : z ≠ 0) : flatCodiff angularForm z = 0 := by
  have h0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  rw [flatCodiff_eq Complex.orthonormalBasisOneI,
    show fderiv ℝ angularForm z = _ from (hasFDerivAt_radial (hasDerivAt_inv h0)).fderiv,
    Fin.sum_univ_two, neg_eq_zero, Complex.coe_orthonormalBasisOneI]
  ext v
  refine (congrArg₂ (· + ·) (radial_apply _ _ z 1 _) (radial_apply _ _ z Complex.I _)).trans ?_
  simp
  ring

/-- The angular form on the punctured plane is closed and coclosed, so its components are harmonic
functions. Its values at the vectors 1 and `i` are `-y / (x² + y²)` and `x / (x² + y²)`. -/
theorem harmonicOnNhd_angularForm (w : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z => angularForm z ![w]) {0}ᶜ := by
  have hv : ContDiffOn ℝ 1 angularForm {0}ᶜ := contDiffOn_angularForm.of_le (by simp)
  have h1 : ∀ z ∈ ({0}ᶜ : Set ℂ), extDeriv angularForm z = 0 := fun z hz => by
    rw [← mextDeriv_eq_extDeriv]
    exact weak_angularForm.mextDeriv_eqOn (isLocallyHaarOn_univ_of_isAddHaar volume)
      (subset_univ _) ((contMDiffFormOn_iff_contDiffOn isOpen_compl_singleton (by simp)).2 hv)
        ((contMDiffFormOn_iff_contDiffOn (z := fun _ => 0) isOpen_compl_singleton (by simp)).2
          contDiffOn_const) z hz
  exact fun z hz => (harmonicOnNhd_of_extDeriv_flatCodiff isOpen_compl_singleton
    (contDiffOn_angularForm.of_le (by simp)) h1 (fun _ => flatCodiff_angularForm) z hz).comp_CLM
      (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![w])

end HodgeExamples
