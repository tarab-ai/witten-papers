/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.EigenvalueList
import Geomlib.Crystallographic.FundamentalDomain
import Geomlib.Fourier.PeriodicFourier
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.UrysohnsLemma

/-!
# The eigenvalues of a flat orbifold

Context (true and complete): pure mathematics, spectral geometry.

Let `Γ` be a crystallographic group of the Euclidean space `E`. A function on the compact flat
orbifold `E / Γ` is a `Γ`-invariant function on `E`, and its Laplacian is the Laplacian on `E`. The
eigenspaces of the Laplace operator are finite-dimensional, and their dimensions give the list
`0 = λ₀ < λ₁ ≤ λ₂ ≤ …` of the eigenvalues with multiplicity.

Let `L` be the lattice of the translations in `Γ`. An eigenfunction is a finite sum of exponentials
`wave ξ : x ↦ e^{2πi⟨ξ, x⟩}` with `ξ` in the dual lattice of `L` and `4 π² ‖ξ‖² = μ`. The mean of a
function over representatives of the finitely many rotation parts of `Γ` projects the eigenspace of
the torus `E / L` onto the eigenspace of `E / Γ`.

## Main definitions

* `FlatOrbifold.eigenspace Γ μ`: the invariant functions `u` of class `C²` with `-Δ u = μ u`.
* `FlatOrbifold.eigenCount Γ t`, `FlatOrbifold.eigenvalue Γ i`: the number of eigenvalues `≤ t`, and
  the eigenvalue with the number `i`, with multiplicity.
* `FlatOrbifold.mass Γ`: the number `√λ₁ · V ^ (1 / n)`, where `V` is the volume of `E / Γ`.
* `FlatOrbifold.pointGroup Γ`, `FlatOrbifold.average Γ`: the group of the rotation parts, and the
  mean over it.

## Main statements

* `FlatOrbifold.finrank_eigenspace_translations`: for a torus the dimension of the eigenspace is the
  number of the vectors `ξ` of the dual lattice with `4 π² ‖ξ‖² = μ`.
* `FlatOrbifold.finrank_eigenspace_eq_sum`: a formula for the dimension for every `Γ`.
* `FlatOrbifold.exists_eigenfunctions_near`: the eigenfunctions are complete.
* `FlatOrbifold.card_eigenvalue_eq`: the list contains every eigenvalue as often as its
  multiplicity.
* `FlatOrbifold.monotone_eigenvalue`, `FlatOrbifold.tendsto_eigenvalue`.
* `FlatOrbifold.eigenvalue_zero`, `FlatOrbifold.eigenvalue_one_pos`: `λ₀ = 0 < λ₁`.
* `FlatOrbifold.eigenvalue_segmentGroup`, `FlatOrbifold.mass_segmentGroup`: for the segment of
  length `1 / 2` the eigenvalues are `4 π² i²`, and `mass` is `π`.
-/

open Module Set Metric Filter MeasureTheory LatticeFourier
open scoped Topology RealInnerProductSpace Laplacian Real

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section definitions

variable [FiniteDimensional ℝ E]

/-- The eigenspace of the Laplace operator of the orbifold `E / Γ` for `μ`: the `Γ`-invariant
functions `u` of class `C²` on `E` with `-Δ u = μ u`. -/
noncomputable def eigenspace (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (μ : ℝ) : Submodule ℂ (E → ℂ) where
  carrier := {u | ContDiff ℝ 2 u ∧ (∀ γ ∈ Γ, ∀ x, u (γ x) = u x) ∧ ∀ x, -(Δ u) x = μ * u x}
  add_mem' := by
    rintro u v ⟨hu, hu1, hu2⟩ ⟨hv, hv1, hv2⟩
    refine ⟨hu.add hv, fun γ hγ x => by simp [hu1 γ hγ, hv1 γ hγ], fun x => ?_⟩
    rw [hu.contDiffAt.laplacian_add hv.contDiffAt, neg_add, hu2, hv2, Pi.add_apply, mul_add]
  zero_mem' := ⟨contDiff_const, by simp, by simp [Pi.zero_def, InnerProductSpace.laplacian_const]⟩
  smul_mem' := by
    rintro c u ⟨hu, hu1, hu2⟩
    refine ⟨hu.const_smul c, fun γ hγ x => by simp [hu1 γ hγ], fun x => ?_⟩
    rw [InnerProductSpace.laplacian_smul c hu.contDiffAt, ← smul_neg, hu2, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

theorem mem_eigenspace {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {μ : ℝ} {u : E → ℂ} : u ∈ eigenspace Γ μ ↔
    ContDiff ℝ 2 u ∧ (∀ γ ∈ Γ, ∀ x, u (γ x) = u x) ∧ ∀ x, -(Δ u) x = μ * u x := Iff.rfl

/-- The number of eigenvalues `≤ t`, counted with multiplicity. -/
noncomputable def eigenCount (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (t : ℝ) : ℕ :=
  ∑ᶠ μ ∈ Iic t, finrank ℂ (eigenspace Γ μ)

/-- The eigenvalues `λ₀ ≤ λ₁ ≤ λ₂ ≤ …` of the Laplace operator of `E / Γ`, with multiplicity. -/
noncomputable def eigenvalue (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (i : ℕ) : ℝ :=
  sInf {t : ℝ | i < eigenCount Γ t}

theorem eigenvalue_eq_value (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    eigenvalue Γ = MultiplicityList.value fun μ => finrank ℂ (eigenspace Γ μ) := rfl

/-- The number `m = √λ₁ · V^(1/n)`. -/
noncomputable def mass [MeasurableSpace E] [BorelSpace E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : ℝ :=
  √(eigenvalue Γ 1) * FlatOrbifold.volume Γ ^ (1 / finrank ℝ E : ℝ)

theorem eigenspace_anti {Γ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E)} (h : Γ ≤ Γ') (μ : ℝ) :
    eigenspace Γ' μ ≤ eigenspace Γ μ :=
  fun _ hu => ⟨hu.1, fun γ hγ => hu.2.1 γ (h hγ), hu.2.2⟩

end definitions

/-! ### The exponentials -/

theorem wave_injective : Function.Injective (wave : E → E → ℂ) := by
  intro ξ η h
  refine ext_inner_right ℝ fun w => ?_
  have h1 := fderiv_wave ξ 0 w
  rw [h, fderiv_wave] at h1
  have h2 : wave η (0 : E) ≠ 0 := by simp [wave]
  have h4 := mul_right_cancel₀ h2 h1
  have h5 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  exact_mod_cast (mul_left_cancel₀ h5 h4).symm

/-- The exponentials `e^{2πi⟨ξ, x⟩}`, `ξ ∈ E`, are linearly independent. -/
theorem linearIndependent_wave : LinearIndependent ℂ (wave : E → E → ℂ) := by
  let f : E → (Multiplicative E →* ℂ) := fun ξ =>
    { toFun := fun x => wave ξ x.toAdd
      map_one' := by simp [wave]
      map_mul' := fun x y => wave_add_right ξ x.toAdd y.toAdd }
  have hf : Function.Injective f := fun ξ η h => wave_injective <| by
    ext x
    exact DFunLike.congr_fun h (Multiplicative.ofAdd x)
  exact (linearIndependent_monoidHom (Multiplicative E) ℂ).comp f hf

/-- An exponential after an isometry `x ↦ A x + a` is a multiple of an exponential. -/
theorem wave_apply_isometry (ξ : E) (γ : E ≃ᵃⁱ[ℝ] E) (x : E) :
    wave ξ (γ x) = wave ξ (γ 0) * wave (γ.linearIsometryEquiv.symm ξ) x := by
  rw [γ.apply_eq_linear_add, wave_add_right, mul_comm]
  congr 1
  rw [wave, wave, ← γ.linearIsometryEquiv.inner_map_map (γ.linearIsometryEquiv.symm ξ),
    LinearIsometryEquiv.apply_symm_apply]

theorem laplacian_wave [FiniteDimensional ℝ E] (ξ x : E) :
    (Δ (wave ξ)) x = -(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) * wave ξ x := by
  rw [laplacian_eq_sum_fderiv (contDiff_wave ξ)]
  have h1 (w : E) : fderiv ℝ (fun y => fderiv ℝ (wave ξ) y w) x w =
      -(4 * π ^ 2 : ℝ) * ((⟪ξ, w⟫ ^ 2 : ℝ) : ℂ) * wave ξ x := by
    have h2 : (fun y => fderiv ℝ (wave ξ) y w) =
        fun y => (2 * π * Complex.I * ⟪ξ, w⟫) * wave ξ y := by
      ext y
      exact fderiv_wave ξ y w
    rw [h2, fderiv_const_mul ((contDiff_wave ξ (n := 1)).differentiable one_ne_zero x),
      smul_apply, fderiv_wave, smul_eq_mul]
    push_cast
    linear_combination 4 * (π : ℂ) ^ 2 * (⟪ξ, w⟫ : ℂ) ^ 2 * wave ξ x * Complex.I_sq
  simp_rw [h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have h5 := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left ξ
  simp only [Real.norm_eq_abs, sq_abs] at h5
  rw [h5]
  push_cast
  ring

/-! ### Tori -/

/-- The vectors `ξ` of the dual lattice with `4 π² ‖ξ‖² = μ`. -/
def frequencies (L : Submodule ℤ E) (μ : ℝ) : Set E :=
  {ξ ∈ dual L | 4 * π ^ 2 * ‖ξ‖ ^ 2 = μ}

theorem mem_frequencies {L : Submodule ℤ E} {μ : ℝ} {ξ : E} :
    ξ ∈ frequencies L μ ↔ ξ ∈ dual L ∧ 4 * π ^ 2 * ‖ξ‖ ^ 2 = μ := Iff.rfl

theorem wave_mem_eigenspace_translations [FiniteDimensional ℝ E] {L : Submodule ℤ E} {μ : ℝ} {ξ : E}
    (hξ : ξ ∈ frequencies L μ) : wave ξ ∈ eigenspace (translations L) μ := by
  refine ⟨contDiff_wave ξ, ?_, fun x => ?_⟩
  · rintro γ ⟨v, hv, h⟩ x
    rw [h, wave_periodic hξ.1 v hv]
  · rw [laplacian_wave, hξ.2, neg_mul, neg_neg]

section torus

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem finite_dual_le (t : ℝ) : {ξ ∈ (dual L : Set E) | 4 * π ^ 2 * ‖ξ‖ ^ 2 ≤ t}.Finite := by
  refine (finite_norm_le (dual L) (√(t / (4 * π ^ 2)))).subset fun ξ hξ => ⟨hξ.1, ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hξ.2

theorem finite_frequencies (μ : ℝ) : (frequencies L μ).Finite :=
  (finite_dual_le L μ).subset fun _ hξ => ⟨hξ.1, hξ.2.le⟩

/-- **The eigenspaces of a torus** are spanned by exponentials. -/
theorem eigenspace_translations (μ : ℝ) :
    eigenspace (translations L) μ = Submodule.span ℂ (wave '' frequencies L μ) := by
  refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨hu1, hu2, hu3⟩ := hu
    borelize E
    have hD := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) (volume : Measure E)
    set D := ZSpan.fundamentalDomain ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)
    have hper : ∀ v ∈ L, ∀ x, u (v + x) = u x := fun v hv x =>
      hu2 _ (constVAdd_mem_translations.2 hv) x
    -- the Fourier coefficients vanish outside of `frequencies L μ`
    have h1 (ξ : E) (hξ : ξ ∈ dual L) (hξ' : ξ ∉ frequencies L μ) : coeff D u ξ = 0 := by
      have h2 := coeff_laplacian hD hu1 hper hξ
      have h3 : Δ u = fun x => -(μ : ℂ) * u x := by
        ext x
        rw [neg_mul, ← hu3, neg_neg]
      have h4 : coeff D (Δ u) ξ = -(μ : ℂ) * coeff D u ξ := by
        rw [h3, coeff, coeff, mul_smul_comm, ← integral_const_mul]
        congr 2
        ext x
        ring
      rw [h4] at h2
      have h5 : ((μ : ℂ) - 4 * π ^ 2 * ‖ξ‖ ^ 2) * coeff D u ξ = 0 := by linear_combination -h2
      refine (mul_eq_zero.1 h5).resolve_left fun h6 => hξ' ⟨hξ, ?_⟩
      exact_mod_cast (sub_eq_zero.1 h6).symm
    have hfin : {ξ : dual L | (ξ : E) ∈ frequencies L μ}.Finite :=
      (finite_frequencies L μ).preimage Subtype.val_injective.injOn
    have h2 (ξ : dual L) (hξ : ξ ∉ hfin.toFinset) : coeff D u ξ = 0 :=
      h1 ξ ξ.2 fun h => hξ (hfin.mem_toFinset.2 h)
    have h3 : u = ∑ ξ ∈ hfin.toFinset, coeff D u ξ • wave (ξ : E) := by
      ext x
      have h4 := hasSum_coeff_mul_wave hD hu1.continuous hper
        (summable_of_ne_finset_zero (s := hfin.toFinset) h2) x
      rw [h4.unique (hasSum_sum_of_ne_finset_zero (s := hfin.toFinset)
        fun ξ hξ => by rw [h2 ξ hξ, zero_mul]), Finset.sum_apply]
      rfl
    rw [h3]
    exact Submodule.sum_mem _ fun ξ hξ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨ξ, hfin.mem_toFinset.1 hξ, rfl⟩)
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact wave_mem_eigenspace_translations hξ

/-- The exponentials as a basis of an eigenspace of a torus. -/
noncomputable def waveBasis (μ : ℝ) :
    Basis (frequencies L μ) ℂ (eigenspace (translations L) μ) :=
  (Basis.span (linearIndependent_wave.comp ((↑) : frequencies L μ → E)
    Subtype.val_injective)).map (LinearEquiv.ofEq _ _ (by
      rw [eigenspace_translations, Set.range_comp, Subtype.range_coe]))

theorem waveBasis_apply (μ : ℝ) (ξ : frequencies L μ) :
    (waveBasis L μ ξ : E → ℂ) = wave (ξ : E) := by
  simp [waveBasis, Basis.span_apply]

/-- **The eigenvalues of a torus** are the numbers `4 π² ‖ξ‖²` with `ξ` in the dual lattice. -/
theorem finrank_eigenspace_translations (μ : ℝ) : finrank ℂ (eigenspace (translations L) μ) =
    {ξ ∈ dual L | 4 * π ^ 2 * ‖ξ‖ ^ 2 = μ}.ncard := by
  have := (finite_frequencies L μ).fintype
  rw [finrank_eq_card_basis (waveBasis L μ), ← Nat.card_eq_fintype_card]
  rfl

theorem finiteDimensional_eigenspace_translations (μ : ℝ) :
    FiniteDimensional ℂ (eigenspace (translations L) μ) :=
  have := (finite_frequencies L μ).fintype
  (waveBasis L μ).finiteDimensional_of_finite

end torus

/-! ### The group of the rotation parts -/

section pointGroup

variable (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E))

/-- The group of the rotation parts of `Γ`. -/
noncomputable def pointGroup : Subgroup (E ≃ₗᵢ[ℝ] E) := Γ.map AffineIsometryEquiv.linearHom

variable {Γ} in
theorem linear_mem_pointGroup {γ : E ≃ᵃⁱ[ℝ] E} (hγ : γ ∈ Γ) :
    γ.linearIsometryEquiv ∈ pointGroup Γ := ⟨γ, hγ, rfl⟩

/-- An element of `Γ` with a given rotation part. -/
noncomputable def rep (A : pointGroup Γ) : E ≃ᵃⁱ[ℝ] E := A.2.choose

theorem rep_mem (A : pointGroup Γ) : rep Γ A ∈ Γ := A.2.choose_spec.1

theorem linear_rep (A : pointGroup Γ) : (rep Γ A).linearIsometryEquiv = A := A.2.choose_spec.2

/-- The group of the rotation parts of a crystallographic group is finite. -/
noncomputable instance fintypePointGroup [FiniteDimensional ℝ E] [IsCrystallographic Γ] :
    Fintype (pointGroup Γ) :=
  have : Finite (pointGroup Γ) := finite_linear_image Γ
  Fintype.ofFinite _

variable {Γ}

theorem translation_periodic {F : Type*} {u : E → F} (hu : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) :
    ∀ v ∈ translationLattice Γ, ∀ x, u (v + x) = u x := fun _ hv x => hu _ hv x

/-- For a function with the periods of `Γ` the value at `γ x` depends only on the rotation part of
`γ`. -/
theorem apply_eq_of_linear_eq {F : Type*} {u : E → F}
    (hu : ∀ v ∈ translationLattice Γ, ∀ x, u (v + x) = u x) {γ δ : E ≃ᵃⁱ[ℝ] E} (hγ : γ ∈ Γ)
    (hδ : δ ∈ Γ) (h : γ.linearIsometryEquiv = δ.linearIsometryEquiv) (x : E) :
    u (γ x) = u (δ x) := by
  have h1 : (γ * δ⁻¹).linearIsometryEquiv = 1 := by
    rw [AffineIsometryEquiv.linearIsometryEquiv_mul,
      AffineIsometryEquiv.linearIsometryEquiv_inv, h, mul_inv_cancel]
  have h2 := AffineIsometryEquiv.eq_constVAdd_of_linear_eq_one h1
  have h3 : (γ * δ⁻¹) 0 ∈ translationLattice Γ := by
    rw [mem_translationLattice, ← h2]
    exact mul_mem hγ (inv_mem hδ)
  have h4 : γ x = (γ * δ⁻¹) 0 + δ x := by
    have h5 := DFunLike.congr_fun h2 (δ x)
    rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, δ.inv_apply_apply] at h5
    exact h5
  rw [h4, hu _ h3]

/-- The rotation parts of `Γ` map the dual of the lattice of the translations into itself. -/
theorem symm_mem_frequencies (A : pointGroup Γ) {ξ : E} {μ : ℝ}
    (hξ : ξ ∈ frequencies (translationLattice Γ) μ) :
    (A : E ≃ₗᵢ[ℝ] E).symm ξ ∈ frequencies (translationLattice Γ) μ := by
  refine ⟨fun v hv => ?_, by rw [LinearIsometryEquiv.norm_map]; exact hξ.2⟩
  obtain ⟨k, hk⟩ := hξ.1 _ (linear_mem_translationLattice (rep_mem Γ A) hv)
  refine ⟨k, ?_⟩
  rw [← hk, linear_rep, ← (A : E ≃ₗᵢ[ℝ] E).inner_map_map, LinearIsometryEquiv.apply_symm_apply]

end pointGroup

/-! ### The mean over the group of the rotation parts -/

section average

variable [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

/-- The mean of the functions `u ∘ γ`, where `γ` runs through representatives of the rotation
parts. -/
noncomputable def average : (E → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun u x := (Fintype.card (pointGroup Γ) : ℂ)⁻¹ * ∑ A : pointGroup Γ, u (rep Γ A x)
  map_add' u v := by
    ext x
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem average_apply (u : E → ℂ) (x : E) :
    average Γ u x = (Fintype.card (pointGroup Γ) : ℂ)⁻¹ * ∑ A : pointGroup Γ, u (rep Γ A x) := rfl

theorem card_pointGroup_ne_zero : (Fintype.card (pointGroup Γ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

variable {Γ}

theorem average_eq_self {u : E → ℂ} (hu : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) : average Γ u = u := by
  ext x
  rw [average_apply, Finset.sum_congr rfl fun A _ => hu _ (rep_mem Γ A) x, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (card_pointGroup_ne_zero Γ)]

/-- The mean of a function with the periods of `Γ` is invariant under `Γ`. -/
theorem average_invariant {u : E → ℂ} (hu : ∀ v ∈ translationLattice Γ, ∀ x, u (v + x) = u x) :
    ∀ γ ∈ Γ, ∀ x, average Γ u (γ x) = average Γ u x := by
  intro γ hγ x
  rw [average_apply, average_apply]
  congr 1
  let D : pointGroup Γ := ⟨γ.linearIsometryEquiv, linear_mem_pointGroup hγ⟩
  rw [← Equiv.sum_comp (Equiv.mulRight D) fun A => u (rep Γ A x)]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine apply_eq_of_linear_eq hu (γ := rep Γ A * γ) (mul_mem (rep_mem Γ A) hγ) (rep_mem Γ _) ?_ x
  rw [linear_rep, AffineIsometryEquiv.linearIsometryEquiv_mul, linear_rep]
  rfl

theorem norm_average_le {u : E → ℂ} {c : ℝ} (hu : ∀ x, ‖u x‖ ≤ c) (x : E) :
    ‖average Γ u x‖ ≤ c := by
  have hN : (0 : ℝ) < Fintype.card (pointGroup Γ) := Nat.cast_pos.2 Fintype.card_pos
  rw [average_apply, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun A _ => hu _).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem average_wave (ξ : E) : average Γ (wave ξ) = (Fintype.card (pointGroup Γ) : ℂ)⁻¹ •
    ∑ A : pointGroup Γ, wave ξ (rep Γ A 0) • wave ((A : E ≃ₗᵢ[ℝ] E).symm ξ) := by
  ext x
  rw [average_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [wave_apply_isometry, linear_rep, Pi.smul_apply, smul_eq_mul]

omit [IsCrystallographic Γ] in
/-- The eigenfunctions of the orbifold are the invariant eigenfunctions of the torus. -/
theorem mem_eigenspace_iff {μ : ℝ} {u : E → ℂ} : u ∈ eigenspace Γ μ ↔
    u ∈ eigenspace (translations (translationLattice Γ)) μ ∧ ∀ γ ∈ Γ, ∀ x, u (γ x) = u x :=
  ⟨fun h => ⟨eigenspace_anti (translations_translationLattice_le Γ) μ h, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩

/-- The mean maps the eigenspace of the torus into the eigenspace of the orbifold. -/
theorem average_mem_eigenspace {μ : ℝ} {u : E → ℂ}
    (hu : u ∈ eigenspace (translations (translationLattice Γ)) μ) :
    average Γ u ∈ eigenspace Γ μ := by
  refine mem_eigenspace_iff.2 ⟨?_, average_invariant (forall_mem_translations.1 hu.2.1)⟩
  rw [eigenspace_translations] at hu
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨ξ, hξ, rfl⟩ := h
    rw [average_wave]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _
      (wave_mem_eigenspace_translations (symm_mem_frequencies A hξ)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c u _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

variable (Γ) in
/-- The eigenspaces are finite-dimensional. -/
instance finiteDimensional_eigenspace (μ : ℝ) : FiniteDimensional ℂ (eigenspace Γ μ) :=
  have := finiteDimensional_eigenspace_translations (translationLattice Γ) μ
  Submodule.finiteDimensional_of_le (eigenspace_anti (translations_translationLattice_le Γ) μ)

variable (Γ) in
open Classical in
/-- The part of the exponential `ξ` in the trace of the mean over the rotation parts. -/
noncomputable def weight (ξ : E) : ℂ := (Fintype.card (pointGroup Γ) : ℂ)⁻¹ *
  ∑ A : pointGroup Γ, if (A : E ≃ₗᵢ[ℝ] E).symm ξ = ξ then wave ξ (rep Γ A 0) else 0

variable (Γ) in
theorem norm_weight_le (ξ : E) : ‖weight Γ ξ‖ ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card (pointGroup Γ) := Nat.cast_pos.2 Fintype.card_pos
  rw [weight, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN, mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun A _ => ?_).trans_eq
    (by simp))
  split_ifs
  · exact (norm_wave _ _).le
  · simp

variable (Γ) in
/-- **The dimension of an eigenspace of `E / Γ`** as a sum over the vectors of the dual lattice with
`4 π² ‖ξ‖² = μ`: the trace of the projection of the eigenspace of the torus onto the invariant
functions. -/
theorem finrank_eigenspace_eq_sum (μ : ℝ) : (finrank ℂ (eigenspace Γ μ) : ℂ) =
    ∑ ξ ∈ (finite_frequencies (translationLattice Γ) μ).toFinset, weight Γ ξ := by
  classical
  set L := translationLattice Γ
  set W := eigenspace (translations L) μ
  have hle : eigenspace Γ μ ≤ W := eigenspace_anti (translations_translationLattice_le Γ) μ
  have hW : FiniteDimensional ℂ W := finiteDimensional_eigenspace_translations L μ
  let P : W →ₗ[ℂ] W := (average Γ).restrict fun u hu => hle (average_mem_eigenspace hu)
  have hP : LinearMap.IsProj ((eigenspace Γ μ).comap W.subtype) P :=
    ⟨fun u => average_mem_eigenspace u.2, fun u hu => Subtype.ext (average_eq_self hu.2.1)⟩
  have h1 := hP.trace
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h1
  have := (finite_frequencies L μ).fintype
  rw [← h1, LinearMap.trace_eq_matrix_trace ℂ (waveBasis L μ), Matrix.trace]
  have h2 (ξ : frequencies L μ) : P (waveBasis L μ ξ) = (Fintype.card (pointGroup Γ) : ℂ)⁻¹ •
      ∑ A : pointGroup Γ, wave (ξ : E) (rep Γ A 0) •
        waveBasis L μ ⟨(A : E ≃ₗᵢ[ℝ] E).symm ξ, symm_mem_frequencies A ξ.2⟩ := by
    refine Subtype.ext ?_
    change average Γ (waveBasis L μ ξ : E → ℂ) = _
    rw [waveBasis_apply, average_wave]
    simp [waveBasis_apply]
  have h3 (ξ : frequencies L μ) :
      (LinearMap.toMatrix (waveBasis L μ) (waveBasis L μ) P).diag ξ = weight Γ ξ := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h2, weight, map_smul, smul_apply,
      map_sum, sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, Basis.repr_self, smul_apply, Finsupp.single_apply, smul_eq_mul]
    simp only [Subtype.ext_iff, mul_ite, mul_one, mul_zero]
    exact if_congr eq_comm rfl rfl
  simp_rw [h3]
  exact (Finset.sum_subtype _ (fun ξ => Finite.mem_toFinset _) _).symm

end average

/-! ### Completeness -/

section complete

variable [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

variable {Γ} in
/-- **The list of the eigenspaces is complete**: every continuous invariant function is a uniform
limit of linear combinations of eigenfunctions. So the Laplace operator on `L²(E / Γ)` has no other
spectrum. -/
theorem exists_eigenfunctions_near {u : E → ℂ} (hu : Continuous u)
    (hinv : ∀ γ ∈ Γ, ∀ x, u (γ x) = u x) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ ⨆ μ, eigenspace Γ μ, ∀ x, ‖u x - v x‖ < ε := by
  obtain ⟨c, hc⟩ := exists_sum_wave_near hu (translation_periodic hinv) (half_pos hε)
  let w : E → ℂ := ∑ ξ ∈ c.support, c ξ • wave (ξ : E)
  have hw (x : E) : (c.sum fun ξ a => a * wave (ξ : E) x) = w x := by
    simp [w, Finsupp.sum]
  refine ⟨average Γ w, ?_, fun x => ?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun ξ _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (4 * π ^ 2 * ‖(ξ : E)‖ ^ 2) ?_)
    exact average_mem_eigenspace (wave_mem_eigenspace_translations ⟨ξ.2, rfl⟩)
  · have h1 : u x - average Γ w x = average Γ (u - w) x := by
      rw [map_sub, average_eq_self hinv, Pi.sub_apply]
    rw [h1]
    refine (norm_average_le (c := ε / 2) (fun y => ?_) x).trans_lt (half_lt_self hε)
    rw [Pi.sub_apply, ← hw]
    exact (hc y).le

/-- There is a continuous invariant function with infinitely many values. -/
theorem exists_invariant_infinite_range [Nontrivial E] : ∃ g : E → ℝ, Continuous g ∧
    (∀ γ ∈ Γ, ∀ x, g (γ x) = g x) ∧ (range g).Infinite := by
  have := countable_of_isCrystallographic Γ
  have hd : ProperlyDiscontinuousSMul Γ E := IsCrystallographic.discrete
  have hc : CompactSpace (Quotient (MulAction.orbitRel Γ E)) := IsCrystallographic.cocompact
  let q : E → Quotient (MulAction.orbitRel Γ E) := Quotient.mk _
  have hq : Continuous q := continuous_quotient_mk'
  -- a point outside of the orbit of `0`
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ MulAction.orbit Γ (0 : E) :=
    ((countable_range fun γ : Γ => γ • (0 : E)).dense_compl ℝ).nonempty
  have hne : q 0 ≠ q x := fun h => hx <| by
    rw [MulAction.mem_orbit_symm]
    exact MulAction.orbitRel_apply.1 (Quotient.exact h)
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := q 0)) (isClosed_singleton (x := q x)) (disjoint_singleton.2 hne)
  refine ⟨f ∘ q, f.continuous.comp hq, fun γ hγ y => congrArg f ?_, ?_⟩
  · exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨γ, hγ⟩, rfl⟩)
  · refine (Icc_infinite (zero_lt_one' ℝ)).mono ?_
    have h1 := intermediate_value_univ 0 x (f.continuous.comp hq)
    have h2 : (f ∘ q) 0 = 0 := hf0 rfl
    have h3 : (f ∘ q) x = 1 := hf1 rfl
    rwa [h2, h3] at h1

/-- The eigenspaces do not span a space of finite dimension. -/
theorem not_finiteDimensional_iSup_eigenspace [Nontrivial E] :
    ¬ FiniteDimensional ℂ (⨆ μ, eigenspace Γ μ : Submodule ℂ (E → ℂ)) := by
  intro hV
  set V : Submodule ℂ (E → ℂ) := ⨆ μ, eigenspace Γ μ
  obtain ⟨g, hg, hinv, hinf⟩ := exists_invariant_infinite_range Γ
  let m := finrank ℂ V + 1
  -- the values at `m` points with different values of `g`
  let t : Fin m → range g := fun i => hinf.natEmbedding _ i
  have ht : Function.Injective t := (hinf.natEmbedding _).injective.comp Fin.val_injective
  choose x hx using fun i => (t i).2
  let ev : V →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun v i => (v : E → ℂ) (x i)
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }
  have hinj : InjOn (fun i => (g (x i) : ℂ)) (Finset.univ : Finset (Fin m)) := by
    intro i _ j _ hij
    refine ht (Subtype.ext ?_)
    rw [← hx i, ← hx j]
    exact Complex.ofReal_injective hij
  have hdense : Dense (LinearMap.range ev : Set (Fin m → ℂ)) := by
    refine Metric.dense_iff.2 fun y ε hε => ?_
    let p := Lagrange.interpolate Finset.univ (fun i => (g (x i) : ℂ)) y
    have hp (i : Fin m) : p.eval (g (x i) : ℂ) = y i :=
      Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i)
    obtain ⟨v, hv, h1⟩ := exists_eigenfunctions_near (Γ := Γ)
      (u := fun z => p.eval (g z : ℂ)) (by fun_prop) (fun γ hγ z => by rw [hinv γ hγ]) hε
    refine ⟨ev ⟨v, hv⟩, mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => ?_), ⟨_, rfl⟩⟩
    rw [dist_comm, dist_eq_norm, ← hp]
    exact h1 (x i)
  have hsurj : LinearMap.range ev = ⊤ := by
    refine SetLike.coe_injective ?_
    rw [← (Submodule.isClosed_of_finiteDimensional (LinearMap.range ev)).closure_eq,
      hdense.closure_eq]
    rfl
  have h1 := LinearMap.finrank_range_le ev
  rw [hsurj, finrank_top, finrank_fin_fun] at h1
  omega

end complete

/-! ### The list of the eigenvalues -/

section list

variable [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

variable {Γ} in
/-- An eigenvalue of `E / Γ` is a number `4 π² ‖ξ‖²` with `ξ` in the dual of the lattice of the
translations. -/
theorem nonempty_frequencies {μ : ℝ} (h : finrank ℂ (eigenspace Γ μ) ≠ 0) :
    (frequencies (translationLattice Γ) μ).Nonempty := by
  by_contra h1
  rw [not_nonempty_iff_eq_empty] at h1
  have h2 := finrank_eigenspace_eq_sum Γ μ
  simp only [h1, Finite.toFinset_empty, Finset.sum_empty] at h2
  exact h (by exact_mod_cast h2)

theorem finrank_eigenspace_of_neg {μ : ℝ} (hμ : μ < 0) : finrank ℂ (eigenspace Γ μ) = 0 := by
  by_contra h
  obtain ⟨ξ, -, hξ⟩ := nonempty_frequencies h
  have : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
  linarith

/-- The harmonic functions on `E / Γ` are the constants. -/
theorem finrank_eigenspace_zero : finrank ℂ (eigenspace Γ 0) = 1 := by
  have h1 : (finite_frequencies (translationLattice Γ) 0).toFinset = {0} := by
    ext ξ
    rw [Finite.mem_toFinset, mem_frequencies, Finset.mem_singleton]
    refine ⟨fun h => ?_, ?_⟩
    · have h2 := h.2
      simpa [Real.pi_ne_zero] using h2
    · rintro rfl
      exact ⟨zero_mem _, by simp⟩
  have h2 := finrank_eigenspace_eq_sum Γ 0
  rw [h1, Finset.sum_singleton] at h2
  have h3 : weight Γ 0 = 1 := by
    simp [weight, wave_zero, card_pointGroup_ne_zero Γ]
  rw [h3] at h2
  exact_mod_cast h2

/-- The dimensions of the eigenspaces satisfy the assumption for the list. -/
theorem isDiscrete_finrank_eigenspace [Nontrivial E] :
    MultiplicityList.IsDiscrete fun μ => finrank ℂ (eigenspace Γ μ) := by
  constructor
  · intro t
    refine ((finite_dual_le (translationLattice Γ) t).image
      fun ξ => 4 * π ^ 2 * ‖ξ‖ ^ 2).subset ?_
    rintro μ ⟨hμ, h⟩
    obtain ⟨ξ, hξ, h1⟩ := nonempty_frequencies h
    exact ⟨ξ, ⟨hξ, h1.trans_le hμ⟩, h1⟩
  · intro hfin
    refine not_finiteDimensional_iSup_eigenspace Γ ?_
    set S := Function.support fun μ => finrank ℂ (eigenspace Γ μ)
    have : Finite S := hfin
    have h1 : (⨆ μ, eigenspace Γ μ) = ⨆ μ : S, eigenspace Γ μ := by
      refine le_antisymm (iSup_le fun μ => ?_) (iSup_le fun μ => le_iSup (eigenspace Γ) μ)
      by_cases hμ : μ ∈ S
      · exact le_iSup (fun μ : S => eigenspace Γ μ) ⟨μ, hμ⟩
      · rw [Submodule.finrank_eq_zero.1 (Function.notMem_support.1 hμ)]
        exact bot_le
    rw [h1]
    infer_instance

/-- **`eigenvalue Γ` lists every eigenvalue as often as its multiplicity.** -/
theorem card_eigenvalue_eq [Nontrivial E] (μ : ℝ) : {i | eigenvalue Γ i = μ}.Finite ∧
    {i | eigenvalue Γ i = μ}.ncard = finrank ℂ (eigenspace Γ μ) :=
  ⟨(isDiscrete_finrank_eigenspace Γ).finite_value_eq μ,
    (isDiscrete_finrank_eigenspace Γ).ncard_value_eq μ⟩

theorem monotone_eigenvalue [Nontrivial E] : Monotone (eigenvalue Γ) :=
  (isDiscrete_finrank_eigenspace Γ).monotone_value

theorem tendsto_eigenvalue [Nontrivial E] : Tendsto (eigenvalue Γ) atTop atTop :=
  (isDiscrete_finrank_eigenspace Γ).tendsto_value

theorem finrank_eigenspace_eigenvalue_ne_zero [Nontrivial E] (i : ℕ) :
    finrank ℂ (eigenspace Γ (eigenvalue Γ i)) ≠ 0 :=
  (isDiscrete_finrank_eigenspace Γ).apply_value_ne_zero i

theorem eigenvalue_nonneg [Nontrivial E] (i : ℕ) : 0 ≤ eigenvalue Γ i := by
  by_contra h
  exact finrank_eigenspace_eigenvalue_ne_zero Γ i (finrank_eigenspace_of_neg Γ (not_le.1 h))

theorem eigenCount_zero [Nontrivial E] : eigenCount Γ 0 = 1 := by
  have h1 := (isDiscrete_finrank_eigenspace Γ).count_eq_add 0
  rw [finsum_mem_eq_zero_of_forall_eq_zero fun μ hμ => finrank_eigenspace_of_neg Γ hμ,
    finrank_eigenspace_zero] at h1
  exact h1

theorem eigenvalue_zero [Nontrivial E] : eigenvalue Γ 0 = 0 := by
  refine le_antisymm ((isDiscrete_finrank_eigenspace Γ).value_le_iff.2 ?_) (eigenvalue_nonneg Γ 0)
  change 0 < eigenCount Γ 0
  rw [eigenCount_zero]
  exact zero_lt_one

theorem eigenvalue_one_pos [Nontrivial E] : 0 < eigenvalue Γ 1 := by
  by_contra h
  have h1 := (isDiscrete_finrank_eigenspace Γ).value_le_iff.1 (not_lt.1 h)
  exact absurd (eigenCount_zero Γ) h1.ne'

end list

/-! ### The segment -/

theorem mem_translationLattice_segmentGroup {v : ℝ} :
    v ∈ translationLattice segmentGroup ↔ ∃ k : ℤ, v = k := by
  rw [mem_translationLattice, mem_segmentGroup]
  constructor
  · rintro ⟨k, h | h⟩ <;> exact ⟨k, by simpa using h 0⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Or.inl fun _ => rfl⟩

theorem mem_dual_segmentGroup {ξ : ℝ} :
    ξ ∈ dual (translationLattice segmentGroup) ↔ ∃ k : ℤ, ξ = k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 1 (mem_translationLattice_segmentGroup.2 ⟨1, by simp⟩)
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, rfl⟩ v hv
    obtain ⟨l, rfl⟩ := mem_translationLattice_segmentGroup.1 hv
    exact ⟨l * k, by simp⟩

theorem apply_neg_segmentGroup {u : ℝ → ℂ} (hu : ∀ γ ∈ segmentGroup, ∀ x, u (γ x) = u x) (x : ℝ) :
    u (-x) = u x :=
  hu (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
    (mem_segmentGroup.2 ⟨0, Or.inr fun y => by simp⟩) x

/-- The eigenspaces of the segment are spanned by the functions `cos (2 π n x)`. -/
theorem eigenspace_segmentGroup (n : ℕ) : eigenspace segmentGroup (4 * π ^ 2 * n ^ 2) =
    Submodule.span ℂ {wave (n : ℝ) + wave (-n : ℝ)} := by
  have hfreq {ξ : ℝ} (hξ : ξ ∈ frequencies (translationLattice segmentGroup)
      (4 * π ^ 2 * n ^ 2)) : ξ = n ∨ ξ = -n := by
    have h1 := mul_left_cancel₀ (by positivity) hξ.2
    rwa [Real.norm_eq_abs, sq_abs, sq_eq_sq_iff_eq_or_eq_neg] at h1
  have hneg (ξ x : ℝ) : wave ξ (-x) = wave (-ξ) x := (wave_neg_left ξ x).symm
  refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 (singleton_subset_iff.2 ?_))
  · let T : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
      { toFun := fun u x => u x + u (-x)
        map_add' := fun u v => by ext x; simp only [Pi.add_apply]; ring
        map_smul' := fun c u => by
          ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have h1 : T u = (2 : ℂ) • u := by
      ext x
      change u x + u (-x) = 2 * u x
      rw [apply_neg_segmentGroup hu.2.1, two_mul]
    have h2 : T u ∈ Submodule.span ℂ {wave (n : ℝ) + wave (-n : ℝ)} := by
      have h3 := (mem_eigenspace_iff.1 hu).1
      rw [eigenspace_translations] at h3
      have h4 := Submodule.mem_map_of_mem (f := T) h3
      refine (Submodule.map_span_le T _ _).2 ?_ h4
      rintro _ ⟨ξ, hξ, rfl⟩
      convert Submodule.mem_span_singleton_self _ using 1
      ext x
      change wave ξ x + wave ξ (-x) = wave (n : ℝ) x + wave (-n : ℝ) x
      rw [hneg]
      rcases hfreq hξ with rfl | rfl
      · rfl
      · rw [neg_neg, add_comm]
    rw [h1] at h2
    exact (Submodule.smul_mem_iff _ two_ne_zero).1 h2
  · have h1 (k : ℤ) (hk : (k : ℝ) ^ 2 = n ^ 2) :
        wave (k : ℝ) ∈ eigenspace (translations (translationLattice segmentGroup))
          (4 * π ^ 2 * n ^ 2) :=
      wave_mem_eigenspace_translations ⟨mem_dual_segmentGroup.2 ⟨k, rfl⟩, by
        rw [Real.norm_eq_abs, sq_abs, hk]⟩
    have h2 := h1 n (by simp)
    have h3 := h1 (-n) (by simp)
    push_cast at h2 h3
    refine mem_eigenspace_iff.2 ⟨Submodule.add_mem _ h2 h3, fun γ hγ x => ?_⟩
    have h4 (k : ℤ) (ξ : ℤ) (y : ℝ) : wave (ξ : ℝ) (k + y) = wave (ξ : ℝ) y :=
      wave_periodic (mem_dual_segmentGroup.2 ⟨ξ, rfl⟩) _
        (mem_translationLattice_segmentGroup.2 ⟨k, rfl⟩) y
    have h5 (k : ℤ) (y : ℝ) : (wave (n : ℝ) + wave (-n : ℝ)) (k + y) =
        (wave (n : ℝ) + wave (-n : ℝ)) y := by
      have h6 := h4 k n y
      have h7 := h4 k (-n) y
      push_cast at h6 h7
      rw [Pi.add_apply, Pi.add_apply, h6, h7]
    obtain ⟨k, hk | hk⟩ := mem_segmentGroup.1 hγ
    · rw [hk, h5]
    · rw [hk, sub_eq_add_neg, h5, Pi.add_apply, Pi.add_apply, hneg, hneg, neg_neg, add_comm]

open Classical in
theorem finrank_eigenspace_segmentGroup (μ : ℝ) : finrank ℂ (eigenspace segmentGroup μ) =
    if μ ∈ range (fun n : ℕ => 4 * π ^ 2 * (n : ℝ) ^ 2) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    rw [eigenspace_segmentGroup]
    refine finrank_span_singleton fun h1 => ?_
    have h2 := congrFun h1 0
    simp [wave] at h2
  · by_contra h1
    obtain ⟨ξ, hξ, h2⟩ := nonempty_frequencies h1
    obtain ⟨k, rfl⟩ := mem_dual_segmentGroup.1 hξ
    refine h ⟨k.natAbs, ?_⟩
    rw [← h2, Real.norm_eq_abs, sq_abs]
    simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The eigenvalues of the segment `ℝ / segmentGroup` of length `1 / 2`. -/
theorem eigenvalue_segmentGroup (i : ℕ) : eigenvalue segmentGroup i = 4 * π ^ 2 * i ^ 2 := by
  have h1 : StrictMono fun n : ℕ => 4 * π ^ 2 * (n : ℝ) ^ 2 := by
    intro m n hmn
    have h2 : (m : ℝ) < n := by exact_mod_cast hmn
    dsimp only
    gcongr
  exact congrFun ((isDiscrete_finrank_eigenspace segmentGroup).value_eq_of_strictMono h1
    finrank_eigenspace_segmentGroup) i

theorem mass_segmentGroup : mass segmentGroup = π := by
  rw [mass, eigenvalue_segmentGroup, volume_segmentGroup, finrank_self]
  have h1 : (4 * π ^ 2 * ((1 : ℕ) : ℝ) ^ 2) = (2 * π) ^ 2 := by push_cast; ring
  rw [h1, Real.sqrt_sq (by positivity), Nat.cast_one, div_one, Real.rpow_one]
  ring

end FlatOrbifold
