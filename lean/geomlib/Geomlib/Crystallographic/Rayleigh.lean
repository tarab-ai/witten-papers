/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.LatticeDomain

/-!
# The lowest eigenvalue of a flat orbifold as a minimum of Rayleigh quotients

Context (true and complete): pure mathematics, spectral geometry.

Let `Γ` be a crystallographic group of the Euclidean space `E`, `D` a fundamental domain and
`0 = λ₀ < λ₁ ≤ …` the eigenvalues of `E / Γ`. For the real invariant Lipschitz functions `u` with
`∫_D u = 0` the inequality `λ₁ ∫_D u² ≤ ∫_D |∇u|²` holds, with equality for the eigenfunctions
of `λ₁`. The proof uses Parseval's identity on the torus of the lattice of the translations in `Γ`:
the Fourier coefficients of `u` at the vectors `ξ` with `0 < 4 π² ‖ξ‖² < λ₁` vanish.

## Main statements

* `FlatOrbifold.eigenvalue_one_le_of_finrank_ne_zero`: `λ₁` is the smallest eigenvalue `≠ 0`.
* `FlatOrbifold.eigenvalue_one_mul_integral_sq_le`: the inequality.
* `FlatOrbifold.exists_eigenfunction_real`: a real eigenfunction, with equality.
* `FlatOrbifold.eigenvalue_one_isLeast`: `λ₁` is the minimum of the Rayleigh quotients.
-/

open Module Set Filter MeasureTheory LatticeFourier
open scoped Topology RealInnerProductSpace Laplacian Real

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm of the derivative of an invariant function is invariant. -/
theorem norm_fderiv_invariant {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {u : E → ℝ}
    (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) :
    ∀ γ ∈ Γ, ∀ x, ‖fderiv ℝ u (γ x)‖ = ‖fderiv ℝ u x‖ := by
  intro γ hγ x
  have h1 : u = (fun y => u (y + γ 0)) ∘ γ.linearIsometryEquiv.toContinuousLinearEquiv := by
    ext y
    have h2 := hinv γ hγ y
    rw [γ.apply_eq_linear_add] at h2
    exact h2.symm
  conv_rhs => rw [h1, ContinuousLinearEquiv.comp_right_fderiv]
  rw [fderiv_comp_add_right]
  have h3 : γ.linearIsometryEquiv.toContinuousLinearEquiv x + γ 0 = γ x :=
    (γ.apply_eq_linear_add x).symm
  rw [h3]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ γ.linearIsometryEquiv).symm

variable [FiniteDimensional ℝ E] {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ]

/-- `λ₁` is the smallest eigenvalue `≠ 0`. -/
theorem eigenvalue_one_le_of_finrank_ne_zero [Nontrivial E] {μ : ℝ} (hμ : μ ≠ 0)
    (h : finrank ℂ (eigenspace Γ μ) ≠ 0) : eigenvalue Γ 1 ≤ μ := by
  obtain ⟨hfin, h1⟩ := card_eigenvalue_eq Γ μ
  obtain ⟨i, rfl⟩ := (ncard_pos hfin).1 (h1 ▸ Nat.pos_of_ne_zero h)
  have h2 : i ≠ 0 := by
    rintro rfl
    exact hμ (eigenvalue_zero Γ)
  exact monotone_eigenvalue Γ (Nat.one_le_iff_ne_zero.2 h2)

variable [MeasurableSpace E] [BorelSpace E] {D : Set E}

/-- If `4 π² ‖ξ‖²` is not an eigenvalue of `E / Γ`, then the Fourier coefficients at `ξ` of the
invariant functions vanish. -/
theorem coeff_eq_zero_of_finrank_eq_zero (hD : IsFundamentalDomain Γ D volume) {u : E → ℂ}
    (hu : Continuous u) (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) {ξ : E}
    (hξ : ξ ∈ dual (translationLattice Γ))
    (h : finrank ℂ (eigenspace Γ (4 * π ^ 2 * ‖ξ‖ ^ 2)) = 0) :
    coeff (latticeDomain Γ D) u ξ = 0 := by
  have hL := isAddFundamentalDomain_latticeDomain hD
  have hper := wave_neg_mul_periodic (translation_periodic hinv) hξ
  have h1 : average Γ (wave (-ξ)) = 0 := by
    have h2 := average_mem_eigenspace (Γ := Γ) (μ := 4 * π ^ 2 * ‖ξ‖ ^ 2)
      (wave_mem_eigenspace_translations (ξ := -ξ) ⟨neg_mem hξ, by rw [norm_neg]⟩)
    rwa [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at h2
  have h2 (x : E) : ∑ A : pointGroup Γ, wave (-ξ) (rep Γ A x) * u (rep Γ A x) = 0 := by
    rw [Finset.sum_congr rfl fun A _ => by rw [hinv _ (rep_mem Γ A)], ← Finset.sum_mul]
    have h3 := congrFun h1 x
    rw [average_apply, Pi.zero_apply] at h3
    rw [(mul_eq_zero.1 h3).resolve_left (inv_ne_zero (card_pointGroup_ne_zero Γ)), zero_mul]
  rw [coeff, setIntegral_latticeDomain hD (h := fun x => wave (-ξ) x * u x)
    (integrable_of_periodic hL ((continuous_wave _).mul hu) hper)]
  simp_rw [h2]
  simp

section real

variable {u : E → ℝ} {K : NNReal}

omit [FiniteDimensional ℝ E] [IsCrystallographic Γ] [MeasurableSpace E] [BorelSpace E] in
theorem ofReal_invariant (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) :
    ∀ γ ∈ Γ, ∀ x, (u (γ x) : ℂ) = u x := fun γ hγ x => by rw [hinv γ hγ]

/-- **Parseval's identity on the orbifold**, for an invariant Lipschitz function. -/
theorem hasSum_coeff_orbifold (hD : IsFundamentalDomain Γ D volume) (hu : LipschitzWith K u)
    (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) :
    HasSum (fun ξ : dual (translationLattice Γ) =>
        ‖coeff (latticeDomain Γ D) (fun x => (u x : ℂ)) ξ‖ ^ 2)
      ((volume.real (latticeDomain Γ D))⁻¹ *
        (Fintype.card (pointGroup Γ) * ∫ x in D, u x ^ 2)) := by
  have hL := isAddFundamentalDomain_latticeDomain hD
  have := isFiniteMeasure_domain hL
  have hc : Continuous fun x => (u x : ℂ) := Complex.continuous_ofReal.comp hu.continuous
  have hper := translation_periodic (u := fun x => (u x : ℂ)) (ofReal_invariant hinv)
  have h1 : MemLp (fun x => (u x : ℂ)) 2 (volume.restrict (latticeDomain Γ D)) := by
    obtain ⟨C, -, hC⟩ := exists_norm_le_of_periodic hc hper
    exact .of_bound hc.aestronglyMeasurable C (.of_forall hC)
  have h2 := hasSum_sq_norm_coeff hL h1 hper
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  rwa [setIntegral_latticeDomain_of_invariant hD (h := fun x => u x ^ 2) (integrable_of_periodic hL
    (hu.continuous.pow 2) fun v hv x => by rw [translation_periodic hinv v hv])
    fun γ hγ x => by rw [hinv γ hγ], smul_eq_mul] at h2

/-- **Parseval's identity for the gradient on the orbifold**, for an invariant Lipschitz
function. -/
theorem hasSum_coeff_fderiv_orbifold (hD : IsFundamentalDomain Γ D volume) (hu : LipschitzWith K u)
    (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) :
    HasSum (fun ξ : dual (translationLattice Γ) => 4 * π ^ 2 * ‖(ξ : E)‖ ^ 2 *
        ‖coeff (latticeDomain Γ D) (fun x => (u x : ℂ)) ξ‖ ^ 2)
      ((volume.real (latticeDomain Γ D))⁻¹ *
        (Fintype.card (pointGroup Γ) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2)) := by
  have hL := isAddFundamentalDomain_latticeDomain hD
  have := isFiniteMeasure_domain hL
  have h2 := hasSum_sq_norm_fderiv hL hu (translation_periodic hinv)
  have h3 : IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (latticeDomain Γ D) volume := by
    refine Integrable.of_bound ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
      (K ^ 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ hu
  rwa [setIntegral_latticeDomain_of_invariant hD h3
    fun γ hγ x => by rw [norm_fderiv_invariant hinv γ hγ], smul_eq_mul] at h2

/-- The coefficient at `0` is the mean. -/
theorem coeff_zero_orbifold (hD : IsFundamentalDomain Γ D volume) (hu : Continuous u)
    (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) :
    coeff (latticeDomain Γ D) (fun x => (u x : ℂ)) 0 =
      (((volume.real (latticeDomain Γ D))⁻¹ *
        (Fintype.card (pointGroup Γ) * ∫ x in D, u x) : ℝ) : ℂ) := by
  have hL := isAddFundamentalDomain_latticeDomain hD
  have h1 := setIntegral_latticeDomain_of_invariant hD
    (integrable_of_periodic hL hu (translation_periodic hinv)) hinv
  rw [smul_eq_mul] at h1
  rw [← h1, coeff]
  simp only [neg_zero, wave_zero, one_mul]
  rw [integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul]

/-- **The inequality of Rayleigh**: `λ₁ ∫ u² ≤ ∫ |∇u|²` for the invariant Lipschitz functions with
mean `0`. -/
theorem eigenvalue_one_mul_integral_sq_le [Nontrivial E] (hD : IsFundamentalDomain Γ D volume)
    (hu : LipschitzWith K u) (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) (h0 : ∫ x in D, u x = 0) :
    eigenvalue Γ 1 * ∫ x in D, u x ^ 2 ≤ ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  have hL := isAddFundamentalDomain_latticeDomain hD
  have hV := volumeReal_domain_pos hL
  have hN := card_pointGroup_pos Γ
  have h1 := (hasSum_coeff_orbifold hD hu hinv).mul_left (eigenvalue Γ 1)
  have h2 := hasSum_coeff_fderiv_orbifold hD hu hinv
  have h3 := hasSum_le (fun ξ => ?_) h1 h2
  · refine le_of_mul_le_mul_left (a := (volume.real (latticeDomain Γ D))⁻¹ *
      Fintype.card (pointGroup Γ)) ?_ (by positivity)
    linarith
  · by_cases h4 : finrank ℂ (eigenspace Γ (4 * π ^ 2 * ‖(ξ : E)‖ ^ 2)) = 0
    · rw [coeff_eq_zero_of_finrank_eq_zero hD (u := fun x => (u x : ℂ))
        (Complex.continuous_ofReal.comp hu.continuous) (ofReal_invariant hinv) ξ.2 h4]
      simp
    · by_cases h5 : (ξ : E) = 0
      · rw [h5, coeff_zero_orbifold hD hu.continuous hinv, h0]
        simp
      · gcongr
        refine eigenvalue_one_le_of_finrank_ne_zero ?_ h4
        have := norm_pos_iff.2 h5
        positivity

variable (Γ) in
omit [MeasurableSpace E] [BorelSpace E] in
/-- A real eigenfunction for the eigenvalue with the number `i`. -/
theorem exists_eigenfunction_real [Nontrivial E] (i : ℕ) : ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
    (∀ γ ∈ Γ, ∀ x, u (γ x) = u x) ∧ (fun x => (u x : ℂ)) ∈ eigenspace Γ (eigenvalue Γ i) ∧
    ∃ x, u x ≠ 0 := by
  have h1 : eigenspace Γ (eigenvalue Γ i) ≠ ⊥ := fun h =>
    finrank_eigenspace_eigenvalue_ne_zero Γ i (Submodule.finrank_eq_zero.2 h)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hv0
  -- multiply `v` such that the value at `x₀` is real
  set w : E → ℂ := (starRingEnd ℂ (v x₀)) • v
  have hw : w ∈ eigenspace Γ (eigenvalue Γ i) := Submodule.smul_mem _ _ hv
  have hw0 : (w x₀).re ≠ 0 := by
    have h2 : w x₀ = (Complex.normSq (v x₀) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      rfl
    rw [h2, Complex.ofReal_re]
    exact (Complex.normSq_pos.2 hx₀).ne'
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hinv : ∀ γ ∈ Γ, ∀ x, (w (γ x)).re = (w x).re := fun γ hγ x => by rw [hw2 γ hγ]
  refine ⟨fun x => (w x).re, Complex.reCLM.contDiff.comp hw1, hinv,
    ⟨?_, ofReal_invariant (u := fun x => (w x).re) hinv, fun x => ?_⟩, x₀, hw0⟩
  · exact Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hw1)
  · have h3 := (hw1.contDiffAt (x := x)).laplacian_CLM_comp_left
      (l := Complex.ofRealCLM.comp Complex.reCLM)
    have h4 : (Complex.ofRealCLM.comp Complex.reCLM : ℂ →L[ℝ] ℂ) ∘ w = fun x => ((w x).re : ℂ) :=
      rfl
    rw [h4] at h3
    rw [h3]
    change -(((Δ w x).re : ℝ) : ℂ) = _
    have h5 := congrArg Complex.re (hw3 x)
    rw [Complex.neg_re, Complex.re_ofReal_mul] at h5
    rw [← Complex.ofReal_neg, h5, Complex.ofReal_mul]

/-- **`λ₁` is the minimum of the Rayleigh quotients**, for the invariant Lipschitz functions. The
integral over a fundamental domain is the integral over `E / Γ`. -/
theorem eigenvalue_one_isLeast [Nontrivial E] (hD : IsFundamentalDomain Γ D volume) :
    IsLeast {l : ℝ | ∃ u : E → ℝ, (∃ K, LipschitzWith K u) ∧ (∀ γ ∈ Γ, ∀ x, u (γ x) = u x) ∧
      ∫ x in D, u x = 0 ∧ 0 < ∫ x in D, u x ^ 2 ∧
      l * ∫ x in D, u x ^ 2 = ∫ x in D, ‖fderiv ℝ u x‖ ^ 2} (eigenvalue Γ 1) := by
  constructor
  · obtain ⟨u, hu, hinv, ⟨hu1, -, hu2⟩, x₀, hx₀⟩ := exists_eigenfunction_real Γ 1
    have hL := isAddFundamentalDomain_latticeDomain hD
    have hV := volumeReal_domain_pos hL
    have hN := card_pointGroup_pos Γ
    have hpos := eigenvalue_one_pos Γ
    set c : dual (translationLattice Γ) → ℂ := fun ξ =>
      coeff (latticeDomain Γ D) (fun x => (u x : ℂ)) ξ
    obtain ⟨K, hK⟩ := exists_lipschitzWith_of_periodic (hu.of_le (by norm_num))
      (translation_periodic hinv)
    have hcper := translation_periodic (u := fun x => (u x : ℂ)) (ofReal_invariant hinv)
    -- only the coefficients with `4 π² ‖ξ‖² = λ₁` do not vanish
    have h1 (ξ : dual (translationLattice Γ)) :
        4 * π ^ 2 * ‖(ξ : E)‖ ^ 2 = eigenvalue Γ 1 ∨ c ξ = 0 := by
      have h2 := coeff_laplacian hL hu1 hcper ξ.2
      have h3 : Δ (fun x => (u x : ℂ)) = fun x => -(eigenvalue Γ 1 : ℂ) * (u x : ℂ) := by
        ext x
        rw [neg_mul, ← hu2, neg_neg]
      have h4 : coeff (latticeDomain Γ D) (Δ fun x => (u x : ℂ)) ξ =
          -(eigenvalue Γ 1 : ℂ) * c ξ := by
        simp only [c]
        rw [h3, coeff, coeff, mul_smul_comm, ← integral_const_mul]
        congr 2
        ext x
        ring
      rw [h4] at h2
      have h5 : ((4 * π ^ 2 * ‖(ξ : E)‖ ^ 2 - eigenvalue Γ 1 : ℝ) : ℂ) * c ξ = 0 := by
        push_cast
        linear_combination h2
      refine (mul_eq_zero.1 h5).imp (fun h6 => ?_) id
      exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h6)
    have h2 := hasSum_coeff_orbifold hD hK hinv
    have h3 := hasSum_coeff_fderiv_orbifold hD hK hinv
    refine ⟨u, ⟨K, hK⟩, hinv, ?_, ?_, ?_⟩
    · have h4 : c 0 = 0 := (h1 0).resolve_left (by simpa using hpos.ne)
      have h5 : c 0 = _ := coeff_zero_orbifold hD hu.continuous hinv
      rw [h4] at h5
      have h6 := (Complex.ofReal_eq_zero.1 h5.symm)
      simpa [hV.ne', hN.ne'] using h6
    · refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) fun h4 => hx₀ ?_
      rw [← h4, mul_zero, mul_zero] at h2
      have h5 := (hasSum_zero_iff_of_nonneg fun ξ => sq_nonneg _).1 h2
      have h6 := eq_zero_of_coeff_eq_zero hL hu1.continuous hcper fun ξ hξ => by
        have h7 := congrFun h5 ⟨ξ, hξ⟩
        simpa using h7
      simpa using congrFun h6 x₀
    · have h4 := (h2.mul_left (eigenvalue Γ 1)).unique (h3.congr_fun fun ξ => ?_)
      · refine mul_left_cancel₀ (mul_pos (inv_pos.2 hV) hN).ne' ?_
        linear_combination h4
      · rcases h1 ξ with h5 | h5
        · rw [h5]
        · change _ * ‖c ξ‖ ^ 2 = _ * ‖c ξ‖ ^ 2
          rw [h5]
          simp
  · rintro l ⟨u, ⟨K, hK⟩, hinv, h0, h1, h2⟩
    refine le_of_mul_le_mul_right ?_ h1
    rw [h2]
    exact eigenvalue_one_mul_integral_sq_le hD hK hinv h0

end real

end FlatOrbifold
