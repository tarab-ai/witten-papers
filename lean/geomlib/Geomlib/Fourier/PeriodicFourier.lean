/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lattice.Dual
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier series of functions with the periods of a lattice

Let `L` be a lattice in a Euclidean space `E`, `D` a fundamental domain and `f` a function with
`f (v + x) = f x` for `v ∈ L`. Its Fourier coefficient at a vector `ξ` of the dual lattice is the
mean of `e^{-2πi⟨ξ, x⟩} f x` over `D`. A basis of `L` identifies `E / L` with the torus `(ℝ / ℤ)ⁿ`,
and the theorems are carried over from Mathlib's file on multiple Fourier series.

## Main definitions

* `LatticeFourier.wave ξ`: the function `x ↦ e^{2πi⟨ξ, x⟩}`.
* `LatticeFourier.coeff D f ξ`: the Fourier coefficient.
* `LatticeFourier.toTorus b`, `LatticeFourier.torusSection b`: the map from `E` to the torus given
  by a basis `b` of `L`, and a section, which preserves the measure.

## Main statements

* `LatticeFourier.setIntegral_wave`, `LatticeFourier.coeff_wave`: orthogonality.
* `LatticeFourier.hasSum_coeff_mul_wave`: the Fourier series of a continuous function converges if
  the coefficients are summable.
* `LatticeFourier.hasSum_sq_norm_coeff`: Parseval's identity.
* `LatticeFourier.exists_sum_wave_near`: trigonometric polynomials are dense.
* `LatticeFourier.setIntegral_fderiv_eq_zero`: the mean of a derivative of a periodic Lipschitz
  function is zero.
* `LatticeFourier.coeff_fderiv`, `LatticeFourier.coeff_laplacian`: the coefficients of derivatives.
* `LatticeFourier.hasSum_sq_norm_fderiv`: Parseval's identity for the gradient of a real periodic
  Lipschitz function.
-/

open Module MeasureTheory Set Filter FlatOrbifold
open scoped RealInnerProductSpace Topology ENNReal Pointwise Laplacian

/-- The measure of `ℝ / ℤ` is normalised to have total volume 1, as in Mathlib's file on
multiple Fourier series. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace LatticeFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `x ↦ e^{2πi⟨ξ, x⟩}`. -/
noncomputable def wave (ξ x : E) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ⟪ξ, x⟫)

theorem norm_wave (ξ x : E) : ‖wave ξ x‖ = 1 := by
  rw [wave, show 2 * (Real.pi : ℂ) * Complex.I * ⟪ξ, x⟫ = ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem wave_zero (x : E) : wave 0 x = 1 := by simp [wave]

theorem wave_add_left (ξ η x : E) : wave (ξ + η) x = wave ξ x * wave η x := by
  rw [wave, wave, wave, ← Complex.exp_add, inner_add_left]; push_cast; ring_nf

theorem wave_add_right (ξ x y : E) : wave ξ (x + y) = wave ξ x * wave ξ y := by
  rw [wave, wave, wave, ← Complex.exp_add, inner_add_right]; push_cast; ring_nf

theorem wave_neg_left (ξ x : E) : wave (-ξ) x = wave ξ (-x) := by simp [wave]

theorem wave_eq_one {L : Submodule ℤ E} {ξ v : E} (hξ : ξ ∈ dual L) (hv : v ∈ L) :
    wave ξ v = 1 := by
  obtain ⟨k, hk⟩ := hξ v hv
  rw [wave, hk, Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

/-- `wave ξ` has the periods `L`, for `ξ` in the dual lattice. -/
theorem wave_periodic {L : Submodule ℤ E} {ξ : E} (hξ : ξ ∈ dual L) :
    ∀ v ∈ L, ∀ x, wave ξ (v + x) = wave ξ x := fun v hv x => by
  rw [wave_add_right, wave_eq_one hξ hv, one_mul]

theorem contDiff_wave (ξ : E) {n : WithTop ℕ∞} : ContDiff ℝ n (wave ξ) := by
  unfold wave
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)))

theorem continuous_wave (ξ : E) : Continuous (wave ξ) := (contDiff_wave ξ (n := 0)).continuous

/-! ### The torus of a lattice -/

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
variable {ι : Type*} [Fintype ι]

/-- The map from `E` to the standard torus given by a basis of the lattice. -/
noncomputable def toTorus (b : Basis ι ℤ L) (x : E) : UnitAddTorus ι :=
  fun i => ((b.ofZLatticeBasis ℝ L).equivFunL x i : UnitAddCircle)

theorem toTorus_eq_iff (b : Basis ι ℤ L) {x y : E} : toTorus b x = toTorus b y ↔ x - y ∈ L := by
  have h : x - y ∈ L ↔ ∀ i, ∃ k : ℤ, (b.ofZLatticeBasis ℝ L).repr (x - y) i = k := by
    conv_lhs => rw [← b.ofZLatticeBasis_span ℝ]
    rw [Basis.mem_span_iff_repr_mem]
    simp [eq_comm]
  rw [h, funext_iff]
  refine forall_congr' fun i => ?_
  rw [toTorus, toTorus, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  simp [eq_comm]

theorem isOpenQuotientMap_toTorus (b : Basis ι ℤ L) : IsOpenQuotientMap (toTorus b) := by
  have h : IsOpenQuotientMap (Pi.map fun (_ : ι) (x : ℝ) => (x : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h.comp (b.ofZLatticeBasis ℝ L).equivFunL.toHomeomorph.isOpenQuotientMap

/-- A measurable section of `toTorus`. -/
noncomputable def torusSection (b : Basis ι ℤ L) (z : UnitAddTorus ι) : E :=
  (b.ofZLatticeBasis ℝ L).equivFunL.symm (UnitAddTorus.measurableEquivPiIoc 0 z).1

theorem toTorus_torusSection (b : Basis ι ℤ L) (z : UnitAddTorus ι) :
    toTorus b (torusSection b z) = z := by
  have h := (UnitAddTorus.measurableEquivPiIoc (0 : ι → ℝ)).symm_apply_apply z
  rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at h
  ext i
  rw [toTorus, torusSection, ContinuousLinearEquiv.apply_symm_apply]
  exact congrFun h i

variable [MeasurableSpace E] [BorelSpace E]

variable (L) in
theorem ofReal_covolume_ne_zero : ENNReal.ofReal (ZLattice.covolume L volume) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (ZLattice.covolume_pos L volume)).ne'

/-- In the coordinates of a basis of the lattice, Lebesgue measure is multiplied by the
covolume. -/
theorem map_equivFunL_volume (b : Basis ι ℤ L) :
    (volume : Measure E).map (b.ofZLatticeBasis ℝ L).equivFunL =
      ENNReal.ofReal (ZLattice.covolume L volume) • volume := by
  set φ := (b.ofZLatticeBasis ℝ L).equivFunL
  have : Measure.IsAddHaarMeasure ((volume : Measure E).map φ) :=
    φ.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul ((volume : Measure E).map φ) volume
  have hD := ZLattice.isAddFundamentalDomain b volume
  have h1 : (volume : Measure E).map φ (univ.pi fun _ => Ico (0 : ℝ) 1) =
      ENNReal.ofReal (ZLattice.covolume L volume) := by
    rw [Measure.map_apply φ.continuous.measurable
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      ZLattice.covolume_eq_measure_fundamentalDomain L volume hD, measureReal_def,
      ENNReal.ofReal_toReal]
    · congr 1
      ext x
      simp [φ, ZSpan.fundamentalDomain]
    · exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [h] at h1 ⊢
  simp only [smul_apply, volume_pi_pi, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    Finset.prod_const_one] at h1
  rw [← h1, show ∀ c : NNReal, c • (1 : ℝ≥0∞) = c from fun c => by simp [ENNReal.smul_def]]
  rfl

theorem measurePreserving_torusSection (b : Basis ι ℤ L) : MeasurePreserving (torusSection b) volume
    ((ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
      volume.restrict (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L))) := by
  set φ := (b.ofZLatticeBasis ℝ L).equivFunL with hφ
  have h1 := UnitAddTorus.measurePreserving_equivPiIoc (0 : ι → ℝ)
  have h2 : MeasurePreserving (Subtype.val : {x : ι → ℝ // ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i)
      ((0 : ι → ℝ) i + 1)} → ι → ℝ) (Measure.comap Subtype.val volume)
      (volume.restrict (univ.pi fun _ => Ioc (0 : ℝ) 1)) := by
    have h3 : MeasurableSet {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} :=
      MeasurableSet.univ_pi' fun i => measurableSet_Ioc
    convert measurePreserving_subtypeVal h3 using 2
    ext x
    simp
  refine (MeasurePreserving.comp ⟨φ.symm.continuous.measurable, ?_⟩ h2).comp h1
  have h4 : (univ.pi fun _ => Ioc (0 : ℝ) 1 : Set (ι → ℝ)) =ᵐ[volume]
      univ.pi fun _ => Ico (0 : ℝ) 1 :=
    Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  have h5 : (volume : Measure (ι → ℝ)) = (ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
      (volume : Measure E).map φ := by
    rw [map_equivFunL_volume, smul_smul, ENNReal.inv_mul_cancel (ofReal_covolume_ne_zero L)
      ENNReal.ofReal_ne_top, one_smul]
  have h6 : φ ⁻¹' (univ.pi fun _ => Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    ext x
    simp [φ, ZSpan.fundamentalDomain]
  rw [Measure.restrict_congr_set h4, h5, Measure.restrict_smul, Measure.map_smul,
    Measure.restrict_map φ.continuous.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
    Measure.map_map φ.symm.continuous.measurable φ.continuous.measurable, h6]
  · simp
  · exact φ.symm.continuous.measurable.aemeasurable

theorem measurableEmbedding_torusSection (b : Basis ι ℤ L) :
    MeasurableEmbedding (torusSection b) := by
  have h3 : MeasurableSet {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} :=
    MeasurableSet.univ_pi' fun i => measurableSet_Ioc
  exact ((b.ofZLatticeBasis ℝ L).equivFunL.symm.toHomeomorph.measurableEmbedding.comp
    (MeasurableEmbedding.subtypeVal h3)).comp (MeasurableEquiv.measurableEmbedding _)

/-! ### Integrals over a fundamental domain -/

section domain

variable {F : Type*} [NormedAddCommGroup F] {D : Set E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The translations by the vectors of `L` are measurable. -/
theorem measurableConstVAdd_lattice (L : Submodule ℤ E) : MeasurableConstVAdd L E :=
  inferInstanceAs (MeasurableConstVAdd L.toAddSubgroup E)

/-- The translations by the vectors of `L` preserve the volume. -/
theorem vaddInvariantMeasure_lattice (L : Submodule ℤ E) : VAddInvariantMeasure L E volume :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E volume)

attribute [local instance] measurableConstVAdd_lattice vaddInvariantMeasure_lattice

/-- The volume of a fundamental domain is finite. -/
theorem volume_domain_ne_top (hD : IsAddFundamentalDomain L D volume) : volume D ≠ ∞ := by
  rw [hD.measure_eq (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume)]
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne

theorem isFiniteMeasure_domain (hD : IsAddFundamentalDomain L D volume) :
    IsFiniteMeasure (volume.restrict D) :=
  isFiniteMeasure_restrict.2 (volume_domain_ne_top hD)

theorem volumeReal_domain (hD : IsAddFundamentalDomain L D volume) :
    volume.real D = ZLattice.covolume L volume :=
  (ZLattice.covolume_eq_measure_fundamentalDomain L volume hD).symm

theorem volumeReal_domain_pos (hD : IsAddFundamentalDomain L D volume) : 0 < volume.real D := by
  rw [volumeReal_domain hD]; exact ZLattice.covolume_pos L volume

theorem memLp_domain_iff {D' : Set E} (hD : IsAddFundamentalDomain L D volume)
    (hD' : IsAddFundamentalDomain L D' volume) {f : E → F} (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) :
    MemLp f 2 (volume.restrict D) ↔ MemLp f 2 (volume.restrict D') := by
  have hf' (v : L) (x : E) : f (v +ᵥ x) = f x := hf v v.2 x
  have h1 (g : E → F) (μ : Measure E) :
      MemLp g 2 μ ↔ AEStronglyMeasurable g μ ∧ Integrable (fun x => ‖g x‖ ^ 2) μ :=
    ⟨fun h => ⟨h.aestronglyMeasurable,
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h⟩,
      fun h => (memLp_two_iff_integrable_sq_norm h.1).2 h.2⟩
  rw [h1, h1]
  exact and_congr (hD.aestronglyMeasurable_on_iff hD' hf')
    (hD.integrableOn_iff hD' fun v x => by rw [hf'])

variable [NormedSpace ℝ F]

/-- The integral of a periodic function over a fundamental domain does not change if the function is
translated. -/
theorem setIntegral_comp_add (hD : IsAddFundamentalDomain L D volume) {f : E → F}
    (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) (w : E) :
    ∫ x in D, f (w + x) = ∫ x in D, f x := by
  have h1 : IsAddFundamentalDomain L (w +ᵥ D) volume := hD.vadd_of_comm w
  rw [← h1.setIntegral_eq hD fun v x => hf v v.2 x]
  exact ((measurePreserving_add_left volume w).setIntegral_image_emb
    (measurableEmbedding_addLeft w) f D).symm

end domain

/-! ### Periodic functions as functions on the torus -/

section lift

variable {F : Type*} {D : Set E}

/-- The function on the torus which belongs to a periodic function. -/
noncomputable def lift (b : Basis ι ℤ L) (f : E → F) (z : UnitAddTorus ι) : F :=
  f (torusSection b z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem lift_toTorus (b : Basis ι ℤ L) {f : E → F} (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) (x : E) :
    lift b f (toTorus b x) = f x := by
  have h := hf _ ((toTorus_eq_iff b).1 (toTorus_torusSection b (toTorus b x))) x
  rwa [sub_add_cancel] at h

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_lift [TopologicalSpace F] (b : Basis ι ℤ L) {f : E → F}
    (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) (hc : Continuous f) : Continuous (lift b f) := by
  rw [(isOpenQuotientMap_toTorus b).isQuotientMap.continuous_iff]
  exact hc.congr fun x => (lift_toTorus b hf x).symm

theorem integral_lift [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Basis ι ℤ L)
    (hD : IsAddFundamentalDomain L D volume) {f : E → F} (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) :
    ∫ z, lift b f z = (volume.real D)⁻¹ • ∫ x in D, f x := by
  have h := (measurePreserving_torusSection b).integral_comp (measurableEmbedding_torusSection b) f
  have := measurableConstVAdd_lattice L
  have := vaddInvariantMeasure_lattice L
  rw [volumeReal_domain hD, hD.setIntegral_eq (ZLattice.isAddFundamentalDomain b volume)
    fun v x => hf v v.2 x]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (ZLattice.covolume_pos L volume).le] at h
  exact h

end lift

/-! ### Fourier coefficients -/

section coeff

variable {D : Set E}

/-- The Fourier coefficient of `f` at `ξ`: the mean of `e^{-2πi⟨ξ, x⟩} f x` over `D`. -/
noncomputable def coeff (D : Set E) (f : E → ℂ) (ξ : E) : ℂ :=
  ((volume.real D)⁻¹ : ℝ) • ∫ x in D, wave (-ξ) x * f x

/-- The vectors of the dual lattice are numbered by the vectors with integer coordinates. -/
noncomputable def dualEquiv [DecidableEq ι] (b : Basis ι ℤ L) : (ι → ℤ) ≃ dual L :=
  (dualBasis b).equivFun.symm.toEquiv

omit [MeasurableSpace E] [BorelSpace E] in
theorem wave_dualEquiv [DecidableEq ι] (b : Basis ι ℤ L) (k : ι → ℤ) (x : E) :
    wave (dualEquiv b k : E) x = UnitAddTorus.mFourier k (toTorus b x) := by
  have h1 (i : ι) : ⟪(dualBasis b i : E), x⟫ = (b.ofZLatticeBasis ℝ L).repr x i := by
    conv_lhs => rw [← (b.ofZLatticeBasis ℝ L).sum_repr x]
    simp [inner_sum, real_inner_smul_right, inner_dualBasis]
  have h2 : (dualEquiv b k : E) = ∑ i, (k i : ℝ) • (dualBasis b i : E) := by
    simp [dualEquiv, Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]
  rw [wave, h2, sum_inner]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus, AddCircle.fourier_coe_apply,
    ← Complex.exp_sum]
  congr 1
  simp only [real_inner_smul_left, h1, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] [MeasurableSpace E]
  [BorelSpace E] in
theorem wave_neg_mul_periodic {f : E → ℂ} (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) {ξ : E}
    (hξ : ξ ∈ dual L) : ∀ v ∈ L, ∀ x, wave (-ξ) (v + x) * f (v + x) = wave (-ξ) x * f x :=
  fun v hv x => by rw [wave_periodic (neg_mem hξ) v hv, hf v hv]

theorem mFourierCoeff_lift [DecidableEq ι] (b : Basis ι ℤ L)
    (hD : IsAddFundamentalDomain L D volume) {f : E → ℂ} (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x)
    (k : ι → ℤ) : UnitAddTorus.mFourierCoeff (lift b f) k = coeff D f (dualEquiv b k) := by
  have h := integral_lift b hD (f := fun x => wave (-(dualEquiv b k : E)) x * f x)
    (wave_neg_mul_periodic hf (dualEquiv b k).2)
  rw [coeff, ← h, UnitAddTorus.mFourierCoeff]
  congr 1
  ext z
  have h1 : -(dualEquiv b k : E) = dualEquiv b (-k) := by simp [dualEquiv, map_neg]
  simp only [lift]
  rw [h1, wave_dualEquiv, toTorus_torusSection, smul_eq_mul]

/-- The coefficients do not depend on the fundamental domain. -/
theorem coeff_eq_coeff {D' : Set E} (hD : IsAddFundamentalDomain L D volume)
    (hD' : IsAddFundamentalDomain L D' volume) {f : E → ℂ} (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x)
    {ξ : E} (hξ : ξ ∈ dual L) : coeff D f ξ = coeff D' f ξ := by
  have := measurableConstVAdd_lattice L
  have := vaddInvariantMeasure_lattice L
  rw [coeff, coeff, volumeReal_domain hD, volumeReal_domain hD',
    hD.setIntegral_eq hD' fun v x => wave_neg_mul_periodic hf hξ v v.2 x]

open scoped Classical in
/-- The integral of `wave ξ` over a fundamental domain is `0`, except for `ξ = 0`. -/
theorem setIntegral_wave (hD : IsAddFundamentalDomain L D volume) {ξ : E} (hξ : ξ ∈ dual L) :
    ∫ x in D, wave ξ x = if ξ = 0 then (volume.real D : ℂ) else 0 := by
  split_ifs with h
  · simp [h, wave_zero]
  · -- translate by a vector `w` with `⟨ξ, w⟩ = 1 / 2`
    have h0 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h1 : wave ξ ((2 * ‖ξ‖ ^ 2)⁻¹ • ξ) = -1 := by
      rw [wave, real_inner_smul_right, real_inner_self_eq_norm_sq, ← Complex.exp_pi_mul_I]
      congr 1
      have h2 : (2 * ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 = 1 / 2 := by field_simp
      rw [h2]
      push_cast
      ring
    have h2 := setIntegral_comp_add hD (wave_periodic hξ) ((2 * ‖ξ‖ ^ 2)⁻¹ • ξ)
    simp only [wave_add_right, h1, integral_const_mul] at h2
    exact self_eq_neg.1 (by linear_combination -h2)

open scoped Classical in
/-- The functions `wave η` are orthonormal. -/
theorem coeff_wave (hD : IsAddFundamentalDomain L D volume) {ξ η : E} (hξ : ξ ∈ dual L)
    (hη : η ∈ dual L) : coeff D (wave η) ξ = if η = ξ then 1 else 0 := by
  have h0 : (volume.real D : ℂ) ≠ 0 := by exact_mod_cast (volumeReal_domain_pos hD).ne'
  simp only [coeff, ← wave_add_left]
  rw [setIntegral_wave hD (add_mem (neg_mem hξ) hη)]
  simp only [neg_add_eq_zero, eq_comm (a := ξ)]
  split_ifs
  · rw [Complex.real_smul]; push_cast; exact inv_mul_cancel₀ h0
  · simp

/-- **The Fourier series converges** at every point, if `f` is continuous and the coefficients are
summable. -/
theorem hasSum_coeff_mul_wave (hD : IsAddFundamentalDomain L D volume) {f : E → ℂ}
    (hc : Continuous f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x)
    (hs : Summable fun ξ : dual L => coeff D f ξ) (x : E) :
    HasSum (fun ξ : dual L => coeff D f ξ * wave (ξ : E) x) (f x) := by
  classical
  let b := Free.chooseBasis ℤ L
  rw [← (dualEquiv b).summable_iff] at hs
  rw [← (dualEquiv b).hasSum_iff]
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := ⟨lift b f, continuous_lift b hf hc⟩)
    (hs.congr fun k => (mFourierCoeff_lift b hD hf k).symm)
    (toTorus b x)
  convert h using 1
  · ext k
    rw [ContinuousMap.coe_mk, mFourierCoeff_lift b hD hf, ← wave_dualEquiv]
    rfl
  · exact (lift_toTorus b hf x).symm

/-- A continuous periodic function is determined by its Fourier coefficients. -/
theorem eq_zero_of_coeff_eq_zero (hD : IsAddFundamentalDomain L D volume) {f : E → ℂ}
    (hc : Continuous f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) (h : ∀ ξ ∈ dual L, coeff D f ξ = 0) :
    f = 0 := by
  have h1 (ξ : dual L) : coeff D f ξ = 0 := h ξ ξ.2
  ext x
  have h2 := hasSum_coeff_mul_wave hD hc hf (by simp [h1, summable_zero]) x
  simp only [h1, zero_mul] at h2
  exact h2.unique hasSum_zero

/-- **Parseval's identity.** -/
theorem hasSum_sq_norm_coeff (hD : IsAddFundamentalDomain L D volume) {f : E → ℂ}
    (h2 : MemLp f 2 (volume.restrict D)) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) :
    HasSum (fun ξ : dual L => ‖coeff D f ξ‖ ^ 2) ((volume.real D)⁻¹ * ∫ x in D, ‖f x‖ ^ 2) := by
  classical
  let b := Free.chooseBasis ℤ L
  have h3 : MemLp (lift b f) 2 volume := by
    rw [memLp_domain_iff hD (ZLattice.isAddFundamentalDomain b volume) hf] at h2
    exact (h2.smul_measure
      (ENNReal.inv_ne_top.2 (ofReal_covolume_ne_zero L))).comp_measurePreserving
      (measurePreserving_torusSection b)
  rw [← (dualEquiv b).hasSum_iff]
  have h4 := UnitAddTorus.hasSum_sq_mFourierCoeff (h3.toLp _)
  have h5 : ∫ z, ‖h3.toLp _ z‖ ^ 2 = (volume.real D)⁻¹ * ∫ x in D, ‖f x‖ ^ 2 := by
    rw [integral_congr_ae (h3.coeFn_toLp.mono fun z hz => by simp only [hz, lift] :
      (fun z => ‖h3.toLp _ z‖ ^ 2) =ᵐ[volume] lift b fun x => ‖f x‖ ^ 2)]
    exact integral_lift b hD (f := fun x => ‖f x‖ ^ 2) fun v hv x => by simp only [hf v hv]
  rw [h5] at h4
  refine h4.congr_fun fun k => ?_
  rw [Function.comp_apply, ← mFourierCoeff_lift b hD hf]
  congr 2
  exact integral_congr_ae (h3.coeFn_toLp.mono fun z hz => by simp only [hz])

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Trigonometric polynomials are dense**: a continuous periodic function is a uniform limit of
finite sums of functions `wave ξ`, `ξ` in the dual lattice. -/
theorem exists_sum_wave_near {f : E → ℂ} (hc : Continuous f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : dual L →₀ ℂ, ∀ x, ‖f x - c.sum fun ξ a => a * wave (ξ : E) x‖ < ε := by
  classical
  let b := Free.chooseBasis ℤ L
  have h : (⟨lift b f, continuous_lift b hf hc⟩ : C(UnitAddTorus _, ℂ)) ∈
      (Submodule.span ℂ (range UnitAddTorus.mFourier)).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 h ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  refine ⟨c.equivMapDomain (dualEquiv b), fun x => ?_⟩
  have h1 := (ContinuousMap.dist_lt_iff hε).1 hfg (toTorus b x)
  rw [ContinuousMap.coe_mk, lift_toTorus b hf, dist_eq_norm] at h1
  convert h1 using 3
  rw [Finsupp.sum_equivMapDomain, Finsupp.sum, Finsupp.sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wave_dualEquiv]
  rfl

end coeff

/-! ### Derivatives of periodic functions -/

section deriv

variable {D : Set E} {G : Type*} [NormedAddCommGroup G]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A continuous periodic function is bounded. -/
theorem exists_norm_le_of_periodic {f : E → G} (hc : Continuous f)
    (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (IsZLattice.isCompact_range_of_periodic L f hc fun z w hw => by
    rw [add_comm, hf w hw]).isBounded.exists_norm_le
  exact ⟨C, (norm_nonneg _).trans (hC _ (mem_range_self 0)), fun x => hC _ (mem_range_self x)⟩

/-- A continuous periodic function is integrable over a fundamental domain. -/
theorem integrable_of_periodic (hD : IsAddFundamentalDomain L D volume) {f : E → G}
    (hc : Continuous f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) :
    Integrable f (volume.restrict D) := by
  have := isFiniteMeasure_domain hD
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_periodic hc hf
  exact .of_bound hc.aestronglyMeasurable C (.of_forall hC)

variable [NormedSpace ℝ G]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]
  [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a periodic function is periodic. -/
theorem fderiv_periodic [NormedSpace ℝ E] {f : E → G} (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) :
    ∀ v ∈ L, ∀ x, fderiv ℝ f (v + x) = fderiv ℝ f x := fun v hv x => by
  rw [← fderiv_comp_add_left]
  congr 1
  ext y
  exact hf v hv y

omit [MeasurableSpace E] [BorelSpace E] in
/-- A periodic function of class `C¹` is Lipschitz. -/
theorem exists_lipschitzWith_of_periodic {f : E → G} (h : ContDiff ℝ 1 f)
    (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) : ∃ K, LipschitzWith K f := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_periodic (h.continuous_fderiv one_ne_zero)
    (fderiv_periodic hf)
  exact ⟨⟨C, hC0⟩, lipschitzWith_of_nnNorm_fderiv_le (h.differentiable one_ne_zero)
    fun x => hC x⟩

/-- **The mean of a derivative of a periodic Lipschitz function is zero.** -/
theorem setIntegral_fderiv_eq_zero [FiniteDimensional ℝ G] (hD : IsAddFundamentalDomain L D volume)
    {f : E → G} {K : NNReal} (h : LipschitzWith K f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) (w : E) :
    Integrable (fun x => fderiv ℝ f x w) (volume.restrict D) ∧
      ∫ x in D, fderiv ℝ f x w = 0 := by
  have := isFiniteMeasure_domain hD
  have hcomp : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  have hproper : ProperSpace G := FiniteDimensional.proper_real G
  borelize G
  have h1 := hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := volume.restrict D)
    (F := fun t x => f (t • w + x)) (F' := fun x => fderiv ℝ f x w) (x₀ := 0) (s := univ)
    (bound := fun _ => K * ‖w‖) univ_mem
    (.of_forall fun t => (h.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (by simpa using integrable_of_periodic hD h.continuous hf)
    (measurable_fderiv_apply_const ℝ f w).aestronglyMeasurable
    (.of_forall fun x => LipschitzOnWith.of_dist_le_mul fun t _ t' _ => by
      have h2 := h.dist_le_mul (t • w + x) (t' • w + x)
      rw [dist_add_right, dist_eq_norm (t • w), ← sub_smul, norm_smul] at h2
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity), dist_eq_norm t]
      linarith)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_of_ae h.ae_differentiableAt] with x hx
      have h2 : HasDerivAt (fun t : ℝ => t • w + x) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).add_const x
      have h3 : HasFDerivAt f (fderiv ℝ f x) ((0 : ℝ) • w + x) := by simpa using hx.hasFDerivAt
      exact h3.comp_hasDerivAt 0 h2)
  refine ⟨h1.1, h1.2.unique ?_⟩
  simp_rw [setIntegral_comp_add hD hf]
  exact hasDerivAt_const _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fderiv_wave (ξ x w : E) :
    fderiv ℝ (wave ξ) x w = 2 * Real.pi * Complex.I * ⟪ξ, w⟫ * wave ξ x := by
  have h1 : HasFDerivAt (fun y : E => ((⟪ξ, y⟫ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ ξ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ ξ).hasFDerivAt
  have h2 := (h1.const_mul (2 * Real.pi * Complex.I)).cexp
  rw [show wave ξ = fun y => Complex.exp (2 * Real.pi * Complex.I * ⟪ξ, y⟫) from rfl, h2.fderiv]
  simp
  ring

/-- **The Fourier coefficients of a derivative.** For a periodic Lipschitz function `f` the
coefficient of `∂_w f` at `ξ` is `2πi⟨ξ, w⟩` times the coefficient of `f`. -/
theorem coeff_fderiv (hD : IsAddFundamentalDomain L D volume) {f : E → ℂ} {K : NNReal}
    (h : LipschitzWith K f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) {ξ : E} (hξ : ξ ∈ dual L) (w : E) :
    coeff D (fun x => fderiv ℝ f x w) ξ = 2 * Real.pi * Complex.I * ⟪ξ, w⟫ * coeff D f ξ := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_of_periodic (contDiff_wave (-ξ))
    (wave_periodic (neg_mem hξ))
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_periodic h.continuous hf
  lift C to NNReal using hC0
  have hg : LipschitzWith (K + K' * C) fun x => wave (-ξ) x * f x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : wave (-ξ) x * f x - wave (-ξ) y * f y =
        wave (-ξ) x * (f x - f y) + (wave (-ξ) x - wave (-ξ) y) * f y := by ring
    have h2 := h.dist_le_mul x y
    have h3 := hK'.dist_le_mul x y
    rw [dist_eq_norm] at h2 h3
    rw [dist_eq_norm, h1]
    calc _ ≤ ‖wave (-ξ) x‖ * ‖f x - f y‖ + ‖wave (-ξ) x - wave (-ξ) y‖ * ‖f y‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 1 * (K * dist x y) + (K' * dist x y) * C := by
          rw [norm_wave]
          gcongr
          exact hC y
      _ = _ := by push_cast; ring
  have h1 := (setIntegral_fderiv_eq_zero hD hg (wave_neg_mul_periodic hf hξ) w).2
  have h2 := (setIntegral_fderiv_eq_zero hD h hf w).1
  have h3 : ∀ᵐ x ∂volume.restrict D, fderiv ℝ (fun x => wave (-ξ) x * f x) x w =
      wave (-ξ) x * fderiv ℝ f x w - 2 * Real.pi * Complex.I * ⟪ξ, w⟫ * (wave (-ξ) x * f x) := by
    filter_upwards [ae_restrict_of_ae h.ae_differentiableAt] with x hx
    have h4 := ((contDiff_wave (-ξ) (n := 1)).differentiable one_ne_zero x).hasFDerivAt.mul
      hx.hasFDerivAt
    rw [show (fun x => wave (-ξ) x * f x) = wave (-ξ) * f from rfl, h4.fderiv]
    simp [fderiv_wave]
    ring
  have h5 : Integrable (fun x => wave (-ξ) x * fderiv ℝ f x w) (volume.restrict D) :=
    h2.bdd_mul (c := 1) (continuous_wave _).aestronglyMeasurable
      (.of_forall fun x => (norm_wave _ _).le)
  have h6 : Integrable (fun x => wave (-ξ) x * f x) (volume.restrict D) :=
    integrable_of_periodic hD hg.continuous (wave_neg_mul_periodic hf hξ)
  rw [integral_congr_ae h3, integral_sub h5 (h6.const_mul _), integral_const_mul, sub_eq_zero] at h1
  rw [coeff, coeff, h1, mul_smul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
theorem laplacian_eq_sum_fderiv {f : E → ℂ} (h : ContDiff ℝ 2 f) (x : E) : Δ f x =
    ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [iteratedFDeriv_two_apply, (h1.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp

/-- **The Fourier coefficients of the Laplacian** of a periodic function of class `C²`. -/
theorem coeff_laplacian (hD : IsAddFundamentalDomain L D volume) {f : E → ℂ}
    (h : ContDiff ℝ 2 f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) {ξ : E} (hξ : ξ ∈ dual L) :
    coeff D (Δ f) ξ = -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * coeff D f ξ := by
  let e := stdOrthonormalBasis ℝ E
  have h1 (i) : ContDiff ℝ 1 fun y => fderiv ℝ f y (e i) :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 (i) : ∀ v ∈ L, ∀ x, fderiv ℝ f (v + x) (e i) = fderiv ℝ f x (e i) :=
    fun v hv x => by rw [fderiv_periodic hf v hv]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_periodic (h.of_le (by norm_num)) hf
  have h3 (i) : coeff D (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i)) ξ =
      -(4 * Real.pi ^ 2 * (⟪ξ, e i⟫ ^ 2 : ℝ)) * coeff D f ξ := by
    obtain ⟨K', hK'⟩ := exists_lipschitzWith_of_periodic (h1 i) (h2 i)
    rw [coeff_fderiv hD hK' (h2 i) hξ, coeff_fderiv hD hK hf hξ]
    push_cast
    linear_combination 4 * Real.pi ^ 2 * (⟪ξ, e i⟫ : ℂ) ^ 2 * coeff D f ξ * Complex.I_sq
  have h4 : coeff D (Δ f) ξ =
      ∑ i, coeff D (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i)) ξ := by
    simp only [coeff, ← Finset.smul_sum]
    rw [← integral_finsetSum]
    · simp only [laplacian_eq_sum_fderiv h, Finset.mul_sum, e]
    · intro i _
      refine integrable_of_periodic hD ((continuous_wave _).mul
        (((h1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const)) fun v hv x => ?_
      rw [wave_periodic (neg_mem hξ) v hv, fderiv_periodic (h2 i) v hv]
  rw [h4]
  simp_rw [h3]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have h5 := e.sum_sq_norm_inner_left ξ
  simp only [Real.norm_eq_abs, sq_abs] at h5
  rw [h5]
  push_cast
  rfl

/-- **Parseval's identity for the gradient** of a real periodic Lipschitz function. -/
theorem hasSum_sq_norm_fderiv (hD : IsAddFundamentalDomain L D volume) {f : E → ℝ} {K : NNReal}
    (h : LipschitzWith K f) (hf : ∀ v ∈ L, ∀ x, f (v + x) = f x) :
    HasSum (fun ξ : dual L => 4 * Real.pi ^ 2 * ‖(ξ : E)‖ ^ 2 *
        ‖coeff D (fun x => (f x : ℂ)) ξ‖ ^ 2)
      ((volume.real D)⁻¹ * ∫ x in D, ‖fderiv ℝ f x‖ ^ 2) := by
  let e := stdOrthonormalBasis ℝ E
  have := isFiniteMeasure_domain hD
  set g : E → ℂ := fun x => (f x : ℂ) with hgdef
  have hg : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Complex.isometry_ofReal.dist_eq]
    exact h.dist_le_mul x y
  have hgp : ∀ v ∈ L, ∀ x, g (v + x) = g x := fun v hv x => by simp only [g, hf v hv]
  have h1 : ∀ᵐ x ∂volume.restrict D, ‖fderiv ℝ f x‖ ^ 2 = ∑ i, ‖fderiv ℝ g x (e i)‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae h.ae_differentiableAt] with x hx
    have h2 : HasFDerivAt g (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hx.hasFDerivAt
    rw [h2.fderiv]
    let v := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
    have h3 (y : E) : fderiv ℝ f x y = ⟪v, y⟫ := by simp [v]
    have h4 : ‖fderiv ℝ f x‖ = ‖v‖ := by simp [v]
    rw [h4, ← e.sum_sq_norm_inner_left v]
    simp [h3]
  have h2 (i) : MemLp (fun x => fderiv ℝ g x (e i)) 2 (volume.restrict D) := by
    refine .of_bound (measurable_fderiv_apply_const ℝ g (e i)).aestronglyMeasurable K
      (.of_forall fun x => ?_)
    calc _ ≤ ‖fderiv ℝ g x‖ * ‖e i‖ := (fderiv ℝ g x).le_opNorm _
      _ ≤ K * 1 := by
        rw [e.norm_eq_one]
        gcongr
        exact norm_fderiv_le_of_lipschitz ℝ hg
      _ = K := mul_one _
  have h3 := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sq_norm_coeff hD (h2 i)
    fun v hv x => by rw [fderiv_periodic hgp v hv]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (h2 i).aestronglyMeasurable).1 (h2 i),
    ← integral_congr_ae h1] at h3
  refine h3.congr_fun fun ξ => ?_
  have h4 (i) := coeff_fderiv hD hg hgp ξ.2 (e i)
  simp only [h4, norm_mul, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
  have h5 := e.sum_sq_norm_inner_left (ξ : E)
  simp only [Complex.norm_real, h5]
  rw [Complex.norm_I, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
  ring

end deriv

end LatticeFourier
