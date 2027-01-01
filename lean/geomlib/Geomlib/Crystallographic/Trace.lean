/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.LatticeDomain
import Geomlib.Fourier.LatticePoisson

/-!
# The trace formula of a flat orbifold and the linear programming bound

Context (true and complete): pure mathematics, spectral geometry.

Let `Γ` be a crystallographic group of the Euclidean space `E` of dimension `n`, `D` a fundamental
domain, `V` its volume and `0 = λ₀ < λ₁ ≤ λ₂ ≤ …` the eigenvalues of `E / Γ`. For a radial Schwartz
function `f` on `E`

`Σ_i f (√λ_i / 2π) = ∫_D Σ_{γ ∈ Γ} 𝓕 f (x - γ x) dx`.

If `𝓕 f ≥ 0`, all terms on the right are nonnegative, and the term of `γ = 1` is `V 𝓕 f 0`. If also
`f ≤ 0` outside of the ball of radius `r`, this gives an upper bound for `√λ₁ V^(1/n)`. For lattices
this is the method of Cohn and Elkies for sphere packings.

The proof: Poisson summation for the lattice of the translations in `Γ`, for each of the finitely
many rotation parts, and the formula for the dimensions of the eigenspaces.

## Main definitions

* `FlatOrbifold.displacementSum Γ g x`: the sum of `g (x - γ x)` over `γ ∈ Γ`.
* `SchwartzMap.dilate c f`: the function `x ↦ f (c x)`.

## Main statements

* `FlatOrbifold.trace_formula`: the identity.
* `FlatOrbifold.trace_inequality`: the inequality `V 𝓕 f 0 ≤ Σ_i f (√λ_i / 2π)`.
* `FlatOrbifold.mass_le`: the bound for `√λ₁ V^(1/n)`.
* `FlatOrbifold.eq_zero_of_mass_eq`: the case of equality.

## References

* H. Cohn, N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003), 689–714.
-/

open Module Set Filter MeasureTheory LatticeFourier
open scoped Topology RealInnerProductSpace SchwartzMap FourierTransform ComplexOrder Real

/-! ### Sums over a list with multiplicities -/

/-- A sum over the list of the `μ`, each repeated `d μ` times, is the sum with the factors `d μ`. -/
theorem MultiplicityList.IsDiscrete.hasSum_comp_value {d : ℝ → ℕ}
    (h : MultiplicityList.IsDiscrete d) {F : ℝ → ℂ} {S : ℂ}
    (hs : Summable fun μ => (d μ : ℝ) * ‖F μ‖) (hS : HasSum (fun μ => (d μ : ℂ) * F μ) S) :
    HasSum (fun i => F (MultiplicityList.value d i)) S := by
  obtain ⟨e, he⟩ := h.exists_equiv
  let G : (Σ μ : ℝ, Fin (d μ)) → ℂ := fun p => F p.1
  have h1 : Summable fun p => ‖G p‖ := by
    refine (summable_sigma_of_nonneg fun p => norm_nonneg _).2 ⟨fun μ => Summable.of_finite, ?_⟩
    refine hs.congr fun μ => ?_
    simp [G, tsum_fintype]
  have h2 : HasSum (fun μ => ∑ _k : Fin (d μ), F μ) (∑' p, G p) :=
    h1.of_norm.hasSum.sigma fun μ => hasSum_fintype _
  have h3 : HasSum (fun μ => (d μ : ℂ) * F μ) (∑' p, G p) := by simpa using h2
  rw [hS.unique h3]
  have h4 := (e.hasSum_iff (f := G)).2 h1.of_norm.hasSum
  exact h4.congr_fun fun i => by simp [G, he]

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two vectors of the same length are related by a linear isometry. -/
theorem _root_.exists_linearIsometryEquiv_apply_eq [FiniteDimensional ℝ E] {x y : E}
    (h : ‖x‖ = ‖y‖) : ∃ A : E ≃ₗᵢ[ℝ] E, A x = y :=
  ⟨(ℝ ∙ (x - y))ᗮ.reflection, Submodule.reflection_sub h⟩

section fourier

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Fourier transform of a radial function is radial. -/
theorem fourier_radial {f : 𝓢(E, ℂ)} (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {x y : E}
    (h : ‖x‖ = ‖y‖) : 𝓕 f x = 𝓕 f y := by
  obtain ⟨A, rfl⟩ := exists_linearIsometryEquiv_apply_eq h
  have h1 : (f : E → ℂ) ∘ A = f := by
    ext z
    exact hf _ _ (A.norm_map z)
  rw [fourier_coe]
  conv_lhs => rw [← h1]
  exact Real.fourier_comp_linearIsometry A f x

/-- The Fourier transform applied twice to a radial function gives the function back. -/
theorem fourier_fourier_radial {f : 𝓢(E, ℂ)} (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) :
    𝓕 (𝓕 f) = f := by
  ext x
  have h1 : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  have h2 : 𝓕⁻ (𝓕 f) (-x) = 𝓕 (𝓕 f) x := by
    rw [fourierInv_apply_eq]
    simp
  rw [← h2, h1]
  exact hf _ _ (norm_neg x)

end fourier

/-- The function `x ↦ f (c x)`, for `c ≠ 0`. -/
noncomputable def dilate (c : ℝ) (hc : c ≠ 0) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)) f

theorem dilate_apply {c : ℝ} (hc : c ≠ 0) (f : 𝓢(E, ℂ)) (x : E) : dilate c hc f x = f (c • x) :=
  rfl

/-- The Fourier transform of `x ↦ f (c x)` is `x ↦ c⁻ⁿ 𝓕 f (x / c)`. -/
theorem fourier_dilate [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : ℝ}
    (hc : 0 < c) (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (dilate c hc.ne' f) x = ((c ^ finrank ℝ E)⁻¹ : ℝ) • 𝓕 f (c⁻¹ • x) := by
  rw [fourier_coe, fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h1 := Measure.integral_comp_smul (volume : Measure E)
    (fun v => 𝐞 (-⟪v, c⁻¹ • x⟫) • f v) c
  rw [abs_of_nonneg (by positivity)] at h1
  rw [← h1]
  congr 1
  ext v
  rw [dilate_apply, real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hc.ne']

end SchwartzMap

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The sum over the group -/

/-- The sum of `g (x - γ x)` over the elements `γ` of the group. -/
noncomputable def displacementSum (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (g : 𝓢(E, ℂ)) (x : E) : ℂ :=
  ∑' γ : Γ, g (x - γ • x)

variable [FiniteDimensional ℝ E]

section displacementSum

variable {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ]

variable (Γ) in
/-- The sum over the group converges absolutely. -/
theorem summable_norm_displacement (g : 𝓢(E, ℂ)) (x : E) :
    Summable fun γ : Γ => ‖g (x - γ • x)‖ := by
  rw [← (decomp Γ).summable_iff]
  refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ?_
  refine ⟨fun A => ?_, Summable.of_finite⟩
  rw [← (Equiv.neg (translationLattice Γ)).summable_iff]
  refine (summable_norm_comp_add (translationLattice Γ) g (x - rep Γ A x)).congr fun v => ?_
  simp only [Function.comp_apply, decomp_smul, Equiv.neg_apply, NegMemClass.coe_neg]
  congr 2
  abel

variable (Γ) in
/-- The sum over the group as a sum of finitely many sums over the lattice of the translations. -/
theorem displacementSum_eq_sum (g : 𝓢(E, ℂ)) (x : E) : displacementSum Γ g x =
    ∑ A : pointGroup Γ, ∑' v : translationLattice Γ, g (x - rep Γ A x + v) := by
  have h1 := (summable_norm_displacement Γ g x).of_norm
  have h2 := ((decomp Γ).summable_iff.2 h1).tsum_prod
  rw [displacementSum, ← (decomp Γ).tsum_eq]
  refine h2.trans ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← (Equiv.neg (translationLattice Γ)).tsum_eq]
  refine tsum_congr fun v => ?_
  change g (x - (-(v : E) + rep Γ A x)) = _
  congr 1
  abel

variable (Γ) in
theorem continuous_displacementSum (g : 𝓢(E, ℂ)) : Continuous (displacementSum Γ g) := by
  rw [funext (displacementSum_eq_sum Γ g)]
  refine continuous_finsetSum _ fun A _ => ?_
  exact (continuous_tsum_comp_add (translationLattice Γ) g).comp
    (continuous_id.sub (rep Γ A).continuous)

omit [FiniteDimensional ℝ E] [IsCrystallographic Γ] in
/-- For a radial function the sum over the group is an invariant function. -/
theorem displacementSum_invariant {g : 𝓢(E, ℂ)} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) :
    ∀ δ ∈ Γ, ∀ x, displacementSum Γ g (δ x) = displacementSum Γ g x := by
  intro δ hδ x
  rw [displacementSum, displacementSum, ← (MulAut.conj (⟨δ, hδ⟩ : Γ)).toEquiv.tsum_eq]
  refine tsum_congr fun γ => hg _ _ ?_
  have h1 : ((MulAut.conj (⟨δ, hδ⟩ : Γ)).toEquiv γ) • (δ x) = δ (γ • x) := by
    change ((⟨δ, hδ⟩ : Γ) * γ * (⟨δ, hδ⟩ : Γ)⁻¹) • ((⟨δ, hδ⟩ : Γ) • x) = (⟨δ, hδ⟩ : Γ) • (γ • x)
    rw [mul_smul, mul_smul, inv_smul_smul]
  rw [h1, ← dist_eq_norm, δ.dist_map, dist_eq_norm]

end displacementSum

/-! ### The trace formula -/

section trace

variable [MeasurableSpace E] [BorelSpace E]
variable {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ] {D : Set E}

theorem integrableOn_displacementSum {g : 𝓢(E, ℂ)} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y)
    (hD : IsAddFundamentalDomain (translationLattice Γ) D volume) :
    IntegrableOn (displacementSum Γ g) D volume :=
  integrable_of_periodic hD (continuous_displacementSum Γ g)
    (translation_periodic (displacementSum_invariant hg))

/-- The integral of one exponential, for one rotation part. -/
theorem setIntegral_wave_sub_rep (hD : IsAddFundamentalDomain (translationLattice Γ) D volume)
    (A : pointGroup Γ) {ξ : E} (hξ : ξ ∈ dual (translationLattice Γ)) :
    ∫ x in D, wave ξ (x - rep Γ A x) = (volume.real D : ℂ) *
      open Classical in if (A : E ≃ₗᵢ[ℝ] E).symm (-ξ) = -ξ then wave (-ξ) (rep Γ A 0) else 0 := by
  classical
  have h1 (x : E) : wave ξ (x - rep Γ A x) =
      wave (-ξ) (rep Γ A 0) * wave (ξ + (A : E ≃ₗᵢ[ℝ] E).symm (-ξ)) x := by
    rw [sub_eq_add_neg, wave_add_right, ← wave_neg_left, wave_apply_isometry, linear_rep,
      wave_add_left]
    ring
  have h2 : (A : E ≃ₗᵢ[ℝ] E).symm (-ξ) ∈ dual (translationLattice Γ) :=
    (symm_mem_frequencies A (μ := 4 * π ^ 2 * ‖-ξ‖ ^ 2) ⟨neg_mem hξ, rfl⟩).1
  simp_rw [h1]
  rw [integral_const_mul, setIntegral_wave hD (add_mem hξ h2)]
  have h3 : ξ + (A : E ≃ₗᵢ[ℝ] E).symm (-ξ) = 0 ↔ (A : E ≃ₗᵢ[ℝ] E).symm (-ξ) = -ξ := by
    rw [add_comm, add_eq_zero_iff_eq_neg]
  simp only [h3]
  split_ifs <;> ring

/-- The trace formula, with a sum over the dual of the lattice of the translations. -/
theorem hasSum_mul_weight (hD : IsFundamentalDomain Γ D volume) {f : 𝓢(E, ℂ)}
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) :
    HasSum (fun ξ : dual (translationLattice Γ) => f ξ * weight Γ (ξ : E))
      (∫ x in D, displacementSum Γ (𝓕 f) x) := by
  classical
  set L := translationLattice Γ
  have hL := isAddFundamentalDomain_latticeDomain hD
  set T := latticeDomain Γ D
  have hfin := isFiniteMeasure_domain hL
  have hrad : ∀ x y, ‖x‖ = ‖y‖ → 𝓕 f x = 𝓕 f y := fun x y h => SchwartzMap.fourier_radial hf h
  have hN : (Fintype.card (pointGroup Γ) : ℂ) ≠ 0 := card_pointGroup_ne_zero Γ
  have hV : (volume.real T : ℂ) ≠ 0 := by exact_mod_cast (volumeReal_domain_pos hL).ne'
  have hsum : Summable fun ξ : dual L => ‖f ξ‖ := by
    simpa using summable_norm_comp_add (dual L) f 0
  -- the term of one rotation part
  have h1 (A : pointGroup Γ) : HasSum (fun ξ : dual L => f ξ *
      if (A : E ≃ₗᵢ[ℝ] E).symm (-ξ) = -(ξ : E) then wave (-(ξ : E)) (rep Γ A 0) else 0)
      (∫ x in T, ∑' v : L, 𝓕 f (x - rep Γ A x + v)) := by
    have h2 (x : E) : ∑' v : L, 𝓕 f (x - rep Γ A x + v) = ∑' ξ : dual L,
        ((volume.real T)⁻¹ : ℝ) • (f ξ * wave (ξ : E) (x - rep Γ A x)) := by
      have h3 := (hasSum_fourier_mul_wave (L := L) (𝓕 f) (x - rep Γ A x)).tsum_eq
      rw [SchwartzMap.fourier_fourier_radial hf, ← volumeReal_domain hL] at h3
      exact h3.symm
    simp_rw [h2]
    have hcont (ξ : dual L) : Continuous fun x => ((volume.real T)⁻¹ : ℝ) •
        (f ξ * wave (ξ : E) (x - rep Γ A x)) := by
      have h4 : Continuous fun x => wave (ξ : E) (x - rep Γ A x) :=
        (continuous_wave _).comp (continuous_id.sub (rep Γ A).continuous)
      fun_prop
    have hnorm (ξ : dual L) (x : E) : ‖((volume.real T)⁻¹ : ℝ) •
        (f ξ * wave (ξ : E) (x - rep Γ A x))‖ = (volume.real T)⁻¹ * ‖f ξ‖ := by
      rw [norm_smul, norm_mul, norm_wave, mul_one, Real.norm_of_nonneg (by positivity)]
    have h4 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict T)
      (F := fun (ξ : dual L) x => ((volume.real T)⁻¹ : ℝ) •
        (f ξ * wave (ξ : E) (x - rep Γ A x)))
      (fun ξ => .of_bound (hcont ξ).aestronglyMeasurable _ (.of_forall fun x => (hnorm ξ x).le))
      (by
        simp only [hnorm, integral_const]
        exact (hsum.mul_left _).const_smul _)
    refine h4.congr_fun fun ξ => ?_
    rw [integral_smul, integral_const_mul, setIntegral_wave_sub_rep hL A ξ.2, Complex.real_smul]
    push_cast
    field_simp
  have h5 := hasSum_sum (s := Finset.univ) fun A _ => h1 A
  have h6 : ∑ A : pointGroup Γ, ∫ x in T, ∑' v : L, 𝓕 f (x - rep Γ A x + v) =
      (Fintype.card (pointGroup Γ) : ℂ) * ∫ x in D, displacementSum Γ (𝓕 f) x := by
    have h7 := setIntegral_latticeDomain_of_invariant hD (integrableOn_displacementSum hrad hL)
      (displacementSum_invariant hrad)
    rw [Complex.real_smul, Complex.ofReal_natCast] at h7
    rw [← h7, ← integral_finsetSum]
    · simp_rw [displacementSum_eq_sum]
      rfl
    · intro A _
      have hc : Continuous fun x => ∑' v : L, 𝓕 f (x - rep Γ A x + v) :=
        (continuous_tsum_comp_add L (𝓕 f)).comp (continuous_id.sub (rep Γ A).continuous)
      refine integrable_of_periodic hL hc fun v hv x => ?_
      have h8 : v + x - rep Γ A (v + x) =
          (v - (A : E ≃ₗᵢ[ℝ] E) v) + (x - rep Γ A x) := by
        rw [(rep Γ A).apply_eq_linear_add (v + x), (rep Γ A).apply_eq_linear_add x, linear_rep,
          map_add]
        abel
      have h9 : v - (A : E ≃ₗᵢ[ℝ] E) v ∈ L := by
        refine sub_mem hv ?_
        have := linear_mem_translationLattice (rep_mem Γ A) hv
        rwa [linear_rep] at this
      rw [h8]
      exact tsum_comp_add_periodic L (𝓕 f) _ h9 _
  rw [h6] at h5
  have h7 := h5.mul_left (Fintype.card (pointGroup Γ) : ℂ)⁻¹
  rw [inv_mul_cancel_left₀ hN, ← (Equiv.neg (dual L)).hasSum_iff] at h7
  refine h7.congr_fun fun ξ => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, NegMemClass.coe_neg, neg_neg, weight]
  rw [← Finset.mul_sum, hf (-(ξ : E)) ξ (norm_neg _)]
  ring

/-- **The trace formula of a flat orbifold.** For a radial Schwartz function `f` on `E`, a unit
vector `e` and a fundamental domain `D`. The value `f (r • e)` is the value of `f` at the vectors of
length `r`. -/
theorem trace_formula (hD : IsFundamentalDomain Γ D volume) {f : 𝓢(E, ℂ)}
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {e : E} (he : ‖e‖ = 1) :
    HasSum (fun i => f ((√(eigenvalue Γ i) / (2 * π)) • e))
      (∫ x in D, ∑' γ : Γ, 𝓕 f (x - γ • x)) := by
  set L := translationLattice Γ
  have : Nontrivial E := ⟨e, 0, fun h => by simp [h] at he⟩
  let F : ℝ → ℂ := fun μ => f ((√μ / (2 * π)) • e)
  let φ : dual L → ℝ := fun ξ => 4 * π ^ 2 * ‖(ξ : E)‖ ^ 2
  have hF (ξ : dual L) : f ξ = F (φ ξ) := by
    refine hf _ _ ?_
    have h1 : 4 * π ^ 2 * ‖(ξ : E)‖ ^ 2 = (2 * π * ‖(ξ : E)‖) ^ 2 := by ring
    have h2 : √(φ ξ) / (2 * π) = ‖(ξ : E)‖ := by
      simp only [φ]
      rw [h1, Real.sqrt_sq (by positivity)]
      field_simp
    rw [h2, norm_smul, he, mul_one, norm_norm]
  have h1 := hasSum_mul_weight hD hf
  rw [← (Equiv.sigmaFiberEquiv φ).hasSum_iff] at h1
  have hsum : Summable fun ξ : dual L => ‖f ξ‖ := by
    simpa using summable_norm_comp_add (dual L) f 0
  rw [← (Equiv.sigmaFiberEquiv φ).summable_iff] at hsum
  -- the sum over the vectors with the same length
  have h2 (μ : ℝ) : HasSum (fun ξ : {ξ // φ ξ = μ} => f (ξ : dual L) * weight Γ ((ξ : dual L) : E))
      ((finrank ℂ (eigenspace Γ μ) : ℂ) * F μ) := by
    let s := (finite_frequencies L μ).toFinset
    let ε : s ≃ {ξ // φ ξ = μ} :=
      { toFun := fun ξ => ⟨⟨ξ, ((finite_frequencies L μ).mem_toFinset.1 ξ.2).1⟩,
          ((finite_frequencies L μ).mem_toFinset.1 ξ.2).2⟩
        invFun := fun ξ => ⟨((ξ : dual L) : E),
          (finite_frequencies L μ).mem_toFinset.2 ⟨(ξ : dual L).2, ξ.2⟩⟩
        left_inv := fun ξ => rfl
        right_inv := fun ξ => rfl }
    rw [← ε.hasSum_iff, finrank_eigenspace_eq_sum, Finset.sum_mul]
    refine (s.hasSum fun ξ => weight Γ ξ * F μ).congr_fun fun ξ => ?_
    rw [Function.comp_apply, Function.comp_apply, hF, (ε ξ).2, mul_comm]
    rfl
  have h3 : Summable fun μ => (finrank ℂ (eigenspace Γ μ) : ℝ) * ‖F μ‖ := by
    refine .of_nonneg_of_le (fun μ => by positivity) (fun μ => ?_) hsum.sigma
    have h4 : (finrank ℂ (eigenspace Γ μ) : ℝ) * ‖F μ‖ =
        ‖(finrank ℂ (eigenspace Γ μ) : ℂ) * F μ‖ := by simp
    have h5 : Summable fun ξ : {ξ // φ ξ = μ} => ‖f (ξ : dual L)‖ :=
      hsum.sigma_factor μ
    rw [h4]
    refine (h2 μ).norm_le_of_bounded h5.hasSum fun ξ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_weight_le Γ _)
  exact (isDiscrete_finrank_eigenspace Γ).hasSum_comp_value h3 (h1.sigma h2)

/-- The integral of the sum over the group is at least the term of `γ = 1`. In the case of equality
all other terms vanish. -/
theorem volume_mul_le_setIntegral (hD : IsFundamentalDomain Γ D volume) {g : 𝓢(E, ℂ)}
    (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) (hpos : ∀ x, 0 ≤ g x) :
    FlatOrbifold.volume Γ * g 0 ≤ ∫ x in D, displacementSum Γ g x ∧
      (FlatOrbifold.volume Γ * g 0 = ∫ x in D, displacementSum Γ g x →
        ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, g (x - γ x) = 0) := by
  classical
  have := countable_of_isCrystallographic Γ
  have hfin : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 (volume_ne_top hD)
  have hc := continuous_displacementSum Γ g
  have hinv := displacementSum_invariant (Γ := Γ) hg
  have h1 : IntegrableOn (displacementSum Γ g) D volume := by
    obtain ⟨C, -, hC⟩ := exists_norm_le_of_periodic hc (translation_periodic hinv)
    exact Integrable.of_bound hc.aestronglyMeasurable C (.of_forall hC)
  have h2 : ((FlatOrbifold.volume Γ : ℝ) : ℂ) * g 0 = ∫ _x in D, g 0 := by
    rw [integral_const, volume_eq hD, Complex.real_smul, measureReal_restrict_apply_univ]
  have hterm (x : E) (γ : Γ) (hγ : γ ≠ 1) : g 0 + g (x - γ • x) ≤ displacementSum Γ g x := by
    have h3 := (summable_norm_displacement Γ g x).of_norm.sum_le_tsum {1, γ} fun δ _ => hpos _
    rw [Finset.sum_pair hγ.symm] at h3
    simpa [displacementSum] using h3
  have h0 (x : E) : g 0 ≤ displacementSum Γ g x := by
    simpa [displacementSum] using
      (summable_norm_displacement Γ g x).of_norm.le_tsum 1 fun γ _ => hpos _
  rw [h2]
  refine ⟨integral_mono (integrable_const _) h1 h0, fun h γ hγ hγ1 x => ?_⟩
  -- the difference is a continuous invariant function with integral `0`
  have h3 : ∫ x in D, (displacementSum Γ g x - g 0).re = 0 := by
    have h4 := integral_re (𝕜 := ℂ) (h1.sub (integrable_const (g 0)))
    simp only [Pi.sub_apply, RCLike.re_eq_complex_re] at h4
    rw [h4, integral_sub h1 (integrable_const _), h, sub_self, Complex.zero_re]
  have h4 (x : E) : 0 ≤ (displacementSum Γ g x - g 0).re :=
    (Complex.le_def.1 (sub_nonneg.2 (h0 x))).1
  have hcont : Continuous fun x => (displacementSum Γ g x - g 0).re :=
    Complex.continuous_re.comp (hc.sub continuous_const)
  have h5 : volume {x | (displacementSum Γ g x - g 0).re ≠ 0} = 0 := by
    refine hD.measure_zero_of_invariant _ (fun δ => ?_) ?_
    · ext y
      rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq]
      have h6 := hinv _ (inv_mem δ.2) y
      change (displacementSum Γ g ((δ : E ≃ᵃⁱ[ℝ] E)⁻¹ y) - g 0).re ≠ 0 ↔ _
      rw [h6]
    · have h6 := (integral_eq_zero_iff_of_nonneg h4
        (h1.sub (integrable_const (g 0))).re).1 h3
      have h7 := ae_iff.1 h6
      rwa [Measure.restrict_apply₀' hD.nullMeasurableSet] at h7
  have h6 : (fun x => (displacementSum Γ g x - g 0).re) = fun _ => 0 :=
    (hcont.ae_eq_iff_eq volume continuous_const).1 (ae_iff.2 h5)
  have h7 : displacementSum Γ g x = g 0 := by
    have h8 := Complex.le_def.1 (h0 x)
    have h9 := congrFun h6 x
    rw [Complex.sub_re, sub_eq_zero] at h9
    exact Complex.ext h9 h8.2.symm
  have h8 := hterm x ⟨γ, hγ⟩ fun h9 => hγ1 (congrArg Subtype.val h9)
  rw [h7, add_le_iff_nonpos_right] at h8
  exact le_antisymm h8 (hpos _)

/-- **The inequality from the trace formula**: `V 𝓕 f 0 ≤ Σ_i f (√λ_i / 2π)`, if `𝓕 f ≥ 0`. -/
theorem trace_inequality {f : 𝓢(E, ℂ)} (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    (hpos : ∀ x, 0 ≤ 𝓕 f x) {e : E} (he : ‖e‖ = 1) :
    FlatOrbifold.volume Γ * 𝓕 f 0 ≤ ∑' i, f ((√(eigenvalue Γ i) / (2 * π)) • e) := by
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  rw [(trace_formula hD hf he).tsum_eq]
  exact (volume_mul_le_setIntegral hD (fun x y h => SchwartzMap.fourier_radial hf h) hpos).1

/-! ### The linear programming bound -/

section bound

variable [Nontrivial E] {f : 𝓢(E, ℂ)} {r : ℝ}

/-- The bound for the volume from the function `x ↦ f (c x)`, if the number `c √λ₁ / 2π` is at least
`r`; and the case of equality. -/
theorem volume_mul_le_of_dilate (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hpos : ∀ x, 0 ≤ 𝓕 f x)
    (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) {c : ℝ} (hc : 0 < c)
    (h : r ≤ c * (√(eigenvalue Γ 1) / (2 * π))) :
    FlatOrbifold.volume Γ * 𝓕 f 0 ≤ c ^ finrank ℝ E * f 0 ∧
      (FlatOrbifold.volume Γ * 𝓕 f 0 = c ^ finrank ℝ E * f 0 →
        (∀ i, 0 < i → ∀ x, ‖x‖ = c * (√(eigenvalue Γ i) / (2 * π)) → f x = 0) ∧
        ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, 𝓕 f (c⁻¹ • (x - γ x)) = 0) := by
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  set F := SchwartzMap.dilate c hc.ne' f with hFdef
  have hF : ∀ x y, ‖x‖ = ‖y‖ → F x = F y := fun x y hxy => by
    rw [SchwartzMap.dilate_apply, SchwartzMap.dilate_apply]
    exact hf _ _ (by rw [norm_smul, norm_smul, hxy])
  have hcn : (0 : ℂ) < (c : ℂ) ^ finrank ℝ E := by exact_mod_cast pow_pos hc _
  have hFF (x : E) : (c : ℂ) ^ finrank ℝ E * 𝓕 F x = 𝓕 f (c⁻¹ • x) := by
    rw [SchwartzMap.fourier_dilate hc, Complex.real_smul]
    push_cast
    exact mul_inv_cancel_left₀ hcn.ne' _
  have hF0 : F 0 = f 0 := by rw [SchwartzMap.dilate_apply, smul_zero]
  have hFpos (x : E) : 0 ≤ 𝓕 F x := by
    have h1 := hpos (c⁻¹ • x)
    rw [← hFF] at h1
    have h2 := mul_nonneg (inv_nonneg.2 hcn.le) h1
    rwa [inv_mul_cancel_left₀ hcn.ne'] at h2
  have hFF0 : 𝓕 f 0 = (c : ℂ) ^ finrank ℝ E * 𝓕 F 0 := by rw [hFF, smul_zero]
  have h1 := trace_formula hD hF he
  have h2 (i : ℕ) (hi : 0 < i) : F ((√(eigenvalue Γ i) / (2 * π)) • e) ≤ 0 := by
    rw [SchwartzMap.dilate_apply]
    refine hneg _ (h.trans ?_)
    rw [smul_smul, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact monotone_eigenvalue Γ hi
  have h3 := (hasSum_nat_add_iff' 1).2 h1
  simp only [Finset.range_one, Finset.sum_singleton, eigenvalue_zero, Real.sqrt_zero, zero_div,
    zero_smul, hF0] at h3
  have h4 := h3.nonpos fun i => h2 (i + 1) i.succ_pos
  obtain ⟨h5, h6⟩ := volume_mul_le_setIntegral hD
    (fun x y hxy => SchwartzMap.fourier_radial hF hxy) hFpos
  have h7 : ∫ x in D, displacementSum Γ (𝓕 F) x ≤ f 0 := sub_nonpos.1 h4
  have h8 : (FlatOrbifold.volume Γ : ℂ) * 𝓕 f 0 =
      (c : ℂ) ^ finrank ℝ E * (FlatOrbifold.volume Γ * 𝓕 F 0) := by rw [hFF0]; ring
  rw [h8]
  refine ⟨mul_le_mul_of_nonneg_left (h5.trans h7) hcn.le, fun h9 => ?_⟩
  have h10 := mul_left_cancel₀ hcn.ne' h9
  have h11 : ∫ x in D, displacementSum Γ (𝓕 F) x = f 0 := le_antisymm h7 (h10 ▸ h5)
  refine ⟨fun i hi x hx => ?_, fun γ hγ hγ1 x => ?_⟩
  · have h12 : HasSum (fun i => -F ((√(eigenvalue Γ (i + 1)) / (2 * π)) • e)) 0 := by
      have h13 := h3.neg
      change HasSum _ (-((∫ x in D, displacementSum Γ (𝓕 F) x) - f 0)) at h13
      rwa [h11, sub_self, neg_zero] at h13
    have h13 := (hasSum_zero_iff_of_nonneg fun i =>
      neg_nonneg.2 (h2 (i + 1) i.succ_pos)).1 h12
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have h14 := neg_eq_zero.1 (congrFun h13 j)
    rw [SchwartzMap.dilate_apply] at h14
    rw [← h14]
    refine hf _ _ ?_
    rw [hx, smul_smul, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  · rw [← hFF, h6 (h10.trans h11.symm) γ hγ hγ1 x, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The numbers in the bound: `c = 2 π r / √λ₁`. -/
theorem two_pi_mul_div_sqrt (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ] (r : ℝ) :
    2 * π * r / √(eigenvalue Γ 1) * (√(eigenvalue Γ 1) / (2 * π)) = r := by
  have h1 : 0 < √(eigenvalue Γ 1) := Real.sqrt_pos.2 (eigenvalue_one_pos Γ)
  field_simp

/-- In the hypotheses of `mass_le` the radius `r` and the value `f 0` are positive. -/
theorem pos_of_auxiliary (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hpos : ∀ x, 0 ≤ 𝓕 f x) (h0 : 0 < 𝓕 f 0)
    (hr : 0 ≤ r) (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) : 0 < r ∧ 0 < f 0 := by
  have hV : (0 : ℂ) < FlatOrbifold.volume Γ := by exact_mod_cast volume_pos Γ
  have h1 : 0 < √(eigenvalue Γ 1) := Real.sqrt_pos.2 (eigenvalue_one_pos Γ)
  have h2 : 0 < f 0 := by
    have h3 := (volume_mul_le_of_dilate (Γ := Γ) hf hpos hneg
      (c := 2 * π * (r + 1) / √(eigenvalue Γ 1)) (by positivity)
      (by rw [two_pi_mul_div_sqrt]; linarith)).1
    have h4 : (0 : ℂ) < ((2 * π * (r + 1) / √(eigenvalue Γ 1) : ℝ) : ℂ) ^ finrank ℝ E := by
      have h5 : 0 < 2 * π * (r + 1) / √(eigenvalue Γ 1) := by positivity
      exact_mod_cast pow_pos h5 _
    exact (mul_pos_iff_of_pos_left h4).1 ((mul_pos hV h0).trans_le h3)
  refine ⟨lt_of_le_of_ne hr fun h3 => ?_, h2⟩
  exact absurd (hneg 0 (by rw [← h3, norm_zero])) h2.not_ge

/-- **The linear programming bound of Cohn and Elkies, for flat orbifolds.** Let `f` be a radial
Schwartz function with `𝓕 f ≥ 0`, `𝓕 f 0 > 0`, and `f x ≤ 0` for `‖x‖ ≥ r`. Then
`√λ₁ V^(1/n) ≤ 2 π r (f 0 / 𝓕 f 0)^(1/n)`. -/
theorem mass_le (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hpos : ∀ x, 0 ≤ 𝓕 f x) (h0 : 0 < 𝓕 f 0)
    (hr : 0 ≤ r) (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) :
    mass Γ ≤ 2 * π * r * ((f 0).re / (𝓕 f 0).re) ^ (1 / finrank ℝ E : ℝ) := by
  obtain ⟨hr0, hf0⟩ := pos_of_auxiliary Γ hf hpos h0 hr hneg
  have h1 : 0 < √(eigenvalue Γ 1) := Real.sqrt_pos.2 (eigenvalue_one_pos Γ)
  have hV := volume_pos Γ
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  set c := 2 * π * r / √(eigenvalue Γ 1) with hcdef
  have hc : 0 < c := by positivity
  have h2 := (volume_mul_le_of_dilate (Γ := Γ) hf hpos hneg hc
    (two_pi_mul_div_sqrt Γ r).ge).1
  have h3 : FlatOrbifold.volume Γ * (𝓕 f 0).re ≤ c ^ finrank ℝ E * (f 0).re := by
    have h4 := (Complex.le_def.1 h2).1
    rwa [Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h4
  have h4 : 0 < (𝓕 f 0).re := (Complex.lt_def.1 h0).1
  have h5 : 0 < (f 0).re := (Complex.lt_def.1 hf0).1
  have h6 : FlatOrbifold.volume Γ ≤ c ^ finrank ℝ E * ((f 0).re / (𝓕 f 0).re) := by
    rwa [← mul_div_assoc, le_div_iff₀ h4]
  have h7 : FlatOrbifold.volume Γ ^ (1 / finrank ℝ E : ℝ) ≤
      c * ((f 0).re / (𝓕 f 0).re) ^ (1 / finrank ℝ E : ℝ) := by
    refine (Real.rpow_le_rpow hV.le h6 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
      mul_one_div_cancel hn, Real.rpow_one]
  calc mass Γ ≤ √(eigenvalue Γ 1) * (c * ((f 0).re / (𝓕 f 0).re) ^ (1 / finrank ℝ E : ℝ)) := by
        rw [mass]; gcongr
    _ = _ := by rw [hcdef]; field_simp

/-- **The case of equality** in the linear programming bound. With `c = 2 π r / √λ₁` the function
`f` vanishes at the vectors of length `c √λ_i / 2π`, `i ≥ 1`, and `𝓕 f` vanishes at the vectors
`(x - γ x) / c` for `γ ≠ 1`. -/
theorem eq_zero_of_mass_eq (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hpos : ∀ x, 0 ≤ 𝓕 f x)
    (h0 : 0 < 𝓕 f 0) (hr : 0 ≤ r) (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0)
    (h : mass Γ = 2 * π * r * ((f 0).re / (𝓕 f 0).re) ^ (1 / finrank ℝ E : ℝ)) :
    ∃ c > 0, c * √(eigenvalue Γ 1) = 2 * π * r ∧
      FlatOrbifold.volume Γ = c ^ finrank ℝ E * ((f 0).re / (𝓕 f 0).re) ∧
      (∀ i, 0 < i → ∀ x, ‖x‖ = c * (√(eigenvalue Γ i) / (2 * π)) → f x = 0) ∧
      ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, 𝓕 f (c⁻¹ • (x - γ x)) = 0 := by
  obtain ⟨hr0, hf0⟩ := pos_of_auxiliary Γ hf hpos h0 hr hneg
  have h1 : 0 < √(eigenvalue Γ 1) := Real.sqrt_pos.2 (eigenvalue_one_pos Γ)
  have hV := volume_pos Γ
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  set c := 2 * π * r / √(eigenvalue Γ 1) with hcdef
  have hc : 0 < c := by positivity
  have hc1 : c * √(eigenvalue Γ 1) = 2 * π * r := by rw [hcdef]; field_simp
  have h4 : 0 < (𝓕 f 0).re := (Complex.lt_def.1 h0).1
  have h5 : 0 < (f 0).re := (Complex.lt_def.1 hf0).1
  have h6 : FlatOrbifold.volume Γ = c ^ finrank ℝ E * ((f 0).re / (𝓕 f 0).re) := by
    have h7 : FlatOrbifold.volume Γ ^ (1 / finrank ℝ E : ℝ) =
        c * ((f 0).re / (𝓕 f 0).re) ^ (1 / finrank ℝ E : ℝ) := by
      refine mul_left_cancel₀ h1.ne' ?_
      rw [← mul_assoc, mul_comm _ c, hc1, ← h, mass]
    have h8 := congrArg (· ^ (finrank ℝ E : ℝ)) h7
    rw [← Real.rpow_mul hV.le, one_div_mul_cancel hn, Real.rpow_one,
      Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hn, Real.rpow_one, Real.rpow_natCast] at h8
    exact h8
  refine ⟨c, hc, hc1, h6, (volume_mul_le_of_dilate (Γ := Γ) hf hpos hneg hc
    (two_pi_mul_div_sqrt Γ r).ge).2 ?_⟩
  have h7 : ((f 0).re : ℂ) = f 0 := Complex.ext rfl (Complex.lt_def.1 hf0).2
  have h8 : ((𝓕 f 0).re : ℂ) = 𝓕 f 0 := Complex.ext rfl (Complex.lt_def.1 h0).2
  rw [h6]
  push_cast
  rw [h7, h8, mul_assoc, div_mul_cancel₀ _ h0.ne']

end bound

end trace

/-- An example with fixed points: the trace formula of the segment `ℝ / segmentGroup` with the
eigenvalues `4 π² i²`, for the Gaussian. The sum on the left is `Σ_{i ≥ 0} e^{-π i²}`. -/
theorem hasSum_exp_segmentGroup : HasSum (fun i : ℕ => (Real.exp (-(π * (i : ℝ) ^ 2)) : ℂ))
    (∫ x in Ioo (0 : ℝ) (1 / 2), ∑' γ : segmentGroup,
      (Real.exp (-(π * ‖x - γ • x‖ ^ 2)) : ℂ)) := by
  have h := trace_formula isFundamentalDomain_segmentGroup (f := SchwartzMap.gaussian ℝ)
    (fun x y hxy => by simp only [SchwartzMap.gaussian_apply, hxy]) (e := (1 : ℝ)) (by simp)
  simp only [SchwartzMap.fourier_gaussian, SchwartzMap.gaussian_apply] at h
  refine h.congr_fun fun i => ?_
  have h1 : 4 * π ^ 2 * (i : ℝ) ^ 2 = (2 * π * i) ^ 2 := by ring
  rw [eigenvalue_segmentGroup, h1, Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _
    (by positivity), smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs]

end FlatOrbifold
