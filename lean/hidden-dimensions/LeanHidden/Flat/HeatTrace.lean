/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Flat.Eight
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# The heat trace of flat orbifolds of dimensions 8 and 24

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 3.4 and Corollary 3.5. Let `O` be a
compact flat orbifold of dimension `d ∈ {8, 24}` and volume `1`, and `T_d` the torus of the lattice
`E₈` or of the Leech lattice. Then `Z_O(t) ≥ Z_{T_d}(t)` for the heat traces, for every `t > 0`, and
equality for one `t` implies that `O` is isometric to `T_d`. The same for the sums `Σ_{i ≥ 1}
λᵢ^{-s}` with `s > d / 2`. Both lattices are their own duals, so the torus `T_d` is the torus of
`M`.

## What is assumed

* `UniversalOptimality`: the theorem of Cohn, Kumar, Miller, Radchenko and Viazovska, for the
  periodic configurations of density `1`. The general theorems have the hypothesis
  `IsUniversallyOptimal M` for one lattice `M`.

## The proof

The trace formula for a Gaussian writes `Z_O(t)` as an integral over the points `x` of the orbifold,
and the integrand is `1` plus the energy of the orbit `Γ x`, a periodic configuration of density
`1`. In the case of equality almost every orbit is isometric to `M`. Then `(A - 1) x + b` is a
rational combination of lattice vectors for every element `x ↦ A x + b` of `Γ` and almost every `x`,
so `A = 1`.

## Main statements

* `heatTrace_le`, `heat_trace_eight`, `heat_trace_twentyFour`: Theorem 3.4.
* `sum_rpow_le`: Corollary 3.5.
* `hasSum_heatTrace`: the heat trace as an integral of Gaussians, for every flat orbifold.
* `energy_orbit`: the energy of an orbit as a sum over the group.
-/

open Module Real MeasureTheory Set Filter
open scoped SchwartzMap FourierTransform ENNReal RealInnerProductSpace Topology

namespace FlatOrbifold

/-- The heat trace `Z(t) = ∑ exp (-t λᵢ)`. -/
noncomputable def heatTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (t : ℝ) : ℝ :=
  ∑' i, Real.exp (-(t * eigenvalue Γ i))

/-! ### The heat trace as an integral of Gaussians -/

section formula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gaussian `x ↦ exp (-4 π² t |x|²)` as a Schwartz function. -/
noncomputable def heatFunction (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℝ}
    (ht : 0 < t) : 𝓢(E, ℂ) :=
  SchwartzMap.dilate √(4 * π * t) (by positivity) (SchwartzMap.gaussian E)

theorem heatFunction_apply {t : ℝ} (ht : 0 < t) (x : E) :
    heatFunction E ht x = rexp (-(4 * π ^ 2 * t * ‖x‖ ^ 2)) := by
  rw [heatFunction, SchwartzMap.dilate_apply, SchwartzMap.gaussian_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  congr 3
  ring

theorem fourier_heatFunction [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {t : ℝ}
    (ht : 0 < t) (x : E) : 𝓕 (heatFunction E ht) x =
      ((√(4 * π * t) ^ finrank ℝ E)⁻¹ * rexp (-(‖x‖ ^ 2 / (4 * t))) : ℝ) := by
  have h1 : 0 < √(4 * π * t) := by positivity
  have h2 : π * ((4 * π * t)⁻¹ * ‖x‖ ^ 2) = ‖x‖ ^ 2 / (4 * t) := by field_simp
  rw [heatFunction, SchwartzMap.fourier_dilate h1, SchwartzMap.fourier_gaussian,
    SchwartzMap.gaussian_apply, Complex.real_smul, norm_smul, norm_inv,
    Real.norm_of_nonneg h1.le, mul_pow, inv_pow, Real.sq_sqrt (by positivity), h2,
    Complex.ofReal_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ] {D : Set E}

/-- The sum of the Gaussians `exp (-|x - γ x|² / 4 t)` over the group. -/
noncomputable def gaussSum (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (t : ℝ) (x : E) : ℝ :=
  ∑' γ : Γ, rexp (-(‖x - γ • x‖ ^ 2 / (4 * t)))

variable (Γ) in
theorem summable_gaussSum {t : ℝ} (ht : 0 < t) (x : E) :
    Summable fun γ : Γ => rexp (-(‖x - γ • x‖ ^ 2 / (4 * t))) := by
  have h1 := summable_norm_displacement Γ (𝓕 (heatFunction E ht)) x
  have h2 : 0 < √(4 * π * t) ^ finrank ℝ E := by positivity
  refine (h1.mul_left (√(4 * π * t) ^ finrank ℝ E)).congr fun γ => ?_
  rw [fourier_heatFunction, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_inv_cancel_left₀ h2.ne']

theorem displacementSum_heatFunction {t : ℝ} (ht : 0 < t) (x : E) :
    displacementSum Γ (𝓕 (heatFunction E ht)) x =
      ((√(4 * π * t) ^ finrank ℝ E)⁻¹ * gaussSum Γ t x : ℝ) := by
  rw [displacementSum, gaussSum, ← tsum_mul_left, Complex.ofReal_tsum]
  exact tsum_congr fun γ => fourier_heatFunction ht _

theorem continuous_gaussSum {t : ℝ} (ht : 0 < t) : Continuous (gaussSum Γ t) := by
  have h2 : 0 < √(4 * π * t) ^ finrank ℝ E := by positivity
  have h1 : gaussSum Γ t = fun x => √(4 * π * t) ^ finrank ℝ E *
      (displacementSum Γ (𝓕 (heatFunction E ht)) x).re := by
    ext x
    rw [displacementSum_heatFunction, Complex.ofReal_re, mul_inv_cancel_left₀ h2.ne']
  rw [h1]
  exact continuous_const.mul
    (Complex.continuous_re.comp (continuous_displacementSum Γ (𝓕 (heatFunction E ht))))

/-- **The heat trace**: `Z(t) = (4 π t)^(-d/2) ∫_D Σ_γ exp (-|x - γ x|² / 4 t) dx`. -/
theorem hasSum_heatTrace [Nontrivial E] (hD : IsFundamentalDomain Γ D volume) {t : ℝ}
    (ht : 0 < t) : HasSum (fun i => rexp (-(t * eigenvalue Γ i)))
      ((√(4 * π * t) ^ finrank ℝ E)⁻¹ * ∫ x in D, gaussSum Γ t x) := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  have h1 := trace_formula hD (f := heatFunction E ht)
    (fun x y hxy => by simp only [heatFunction_apply, hxy]) he
  change HasSum _ (∫ x in D, displacementSum Γ (𝓕 (heatFunction E ht)) x) at h1
  simp_rw [displacementSum_heatFunction] at h1
  rw [integral_complex_ofReal, integral_const_mul] at h1
  rw [← Complex.hasSum_ofReal]
  refine h1.congr_fun fun i => ?_
  rw [heatFunction_apply, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity), div_pow,
    Real.sq_sqrt (eigenvalue_nonneg Γ i)]
  congr 3
  field_simp
  ring

end formula

theorem summable_heatTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]
    {t : ℝ} (ht : 0 < t) : Summable fun i => Real.exp (-(t * eigenvalue Γ i)) := by
  borelize E
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  exact (hasSum_heatTrace hD ht).summable

/-! ### Energies of periodic configurations -/

/-- `g : (0, ∞) → ℝ` is completely monotonic: smooth with `(-1)^k g^(k) ≥ 0`. -/
def IsCompletelyMonotonic (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi 0) ∧
    ∀ k : ℕ, ∀ x > 0, 0 ≤ (-1) ^ k * iteratedDerivWithin k g (Ioi 0) x

open scoped Classical in
/-- The energy of the periodic configuration `C = ⋃ i, (v i + L)` for the potential `g (r²)`. It is
finite or `∞`. -/
noncomputable def energy {E : Type*} [NormedAddCommGroup E] {N : ℕ} (L : Submodule ℤ E)
    (v : Fin N → E) (g : ℝ → ℝ) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ i, ∑ k, ∑' w : L,
    if (w : E) + v i - v k = 0 then 0 else ENNReal.ofReal (g (‖(w : E) + v i - v k‖ ^ 2))

/-- `M`, of covolume `1`, is universally optimal, and unique among the periodic configurations:
among those of density `1`, `M` has the smallest energy for every completely monotonic function of
the squared distance; and a periodic configuration with the same finite energy for one such
function, not constant, is isometric to `M`. (For the constant function `0` all energies are `0`.)
-/
def IsUniversallyOptimal {d : ℕ} (M : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N → ZLattice.covolume L volume = N →
    (∀ i k, i ≠ k → v i - v k ∉ L) → ∀ g : ℝ → ℝ, IsCompletelyMonotonic g →
    energy M (fun _ : Fin 1 => 0) g ≤ energy L v g ∧
    ((∃ x > 0, ∃ y > 0, g x ≠ g y) → energy L v g = energy M (fun _ : Fin 1 => 0) g →
      energy L v g ≠ ∞ → ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        e '' (⋃ i, (fun w => w + v i) '' (L : Set (EuclideanSpace ℝ (Fin d)))) = M)

/-- Quoted: H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *Universal optimality of
the `E₈` and Leech lattices and interpolation formulas*, Ann. of Math. (2) 196 (2022),
Theorem 1.4. -/
def UniversalOptimality : Prop :=
  (∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology M] [IsZLattice ℝ M],
    HasGramMatrix (CartanMatrix.E 8) M → IsUniversallyOptimal M) ∧
  ∀ M : Submodule ℤ (EuclideanSpace ℝ (Fin 24)), IsLeech M → IsUniversallyOptimal M

section energy

/-- The function `q ↦ exp (-q / 4 t)` of the squared distance. -/
noncomputable def heatPotential (t q : ℝ) : ℝ := rexp (-(q / (4 * t)))

theorem isCompletelyMonotonic_heatPotential {t : ℝ} (ht : 0 < t) :
    IsCompletelyMonotonic (heatPotential t) := by
  have h1 : heatPotential t = fun q => rexp (-(4 * t)⁻¹ * q) := by
    ext q
    rw [heatPotential]
    congr 1
    ring
  rw [h1]
  refine ⟨by fun_prop, fun k x hx => ?_⟩
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx, iteratedDeriv_exp_const_mul, ← mul_assoc,
    ← mul_pow, neg_mul_neg, one_mul]
  positivity

theorem heatPotential_ne {t : ℝ} (ht : 0 < t) :
    ∃ x > 0, ∃ y > 0, heatPotential t x ≠ heatPotential t y := by
  refine ⟨1, one_pos, 2, two_pos, fun h => ?_⟩
  have h1 := Real.exp_injective h
  field_simp at h1
  norm_num at h1

variable {E : Type*} [NormedAddCommGroup E]

open scoped Classical in
/-- The energy between the points `0` and `y`. -/
noncomputable def pairEnergy (g : ℝ → ℝ) (y : E) : ℝ≥0∞ :=
  if y = 0 then 0 else ENNReal.ofReal (g (‖y‖ ^ 2))

theorem pairEnergy_congr (g : ℝ → ℝ) {y z : E} (h : ‖y‖ = ‖z‖) :
    pairEnergy g y = pairEnergy g z := by
  have h1 : y = 0 ↔ z = 0 := by rw [← norm_eq_zero, h, norm_eq_zero]
  by_cases h2 : z = 0
  · rw [h2, h1.2 h2]
  · rw [pairEnergy, pairEnergy, ite_eq_right h2, ite_eq_right (h1.not.2 h2), h]

theorem energy_lattice (M : Submodule ℤ E) (g : ℝ → ℝ) :
    energy M (fun _ : Fin 1 => 0) g = ∑' w : M, pairEnergy g (w : E) := by
  simp only [energy, Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
  refine tsum_congr fun w => ?_
  rw [add_zero, sub_zero, pairEnergy]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

/-- **The energy of an orbit.** The orbit of `x` is the union of finitely many translates of the
lattice of the translations in `Γ`. -/
theorem energy_orbit {N : ℕ} (e : Fin N ≃ pointGroup Γ) (g : ℝ → ℝ) (x : E) :
    energy (translationLattice Γ) (fun i => rep Γ (e i) x) g =
      ∑' γ : Γ, pairEnergy g (γ • x - x) := by
  have hN : (N : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (Fin N) := ⟨e.symm 1⟩
    exact_mod_cast (Fin.pos_iff_nonempty.2 this).ne'
  have h1 (k : Fin N) : ∑ i, ∑' w : translationLattice Γ,
      pairEnergy g ((w : E) + rep Γ (e i) x - rep Γ (e k) x) =
        ∑' γ : Γ, pairEnergy g (γ • x - x) := by
    rw [e.sum_comp fun A => ∑' w : translationLattice Γ,
      pairEnergy g ((w : E) + rep Γ A x - rep Γ (e k) x), ← tsum_fintype (L := .unconditional _),
      ← tsum_prod (f := fun A (w : translationLattice Γ) =>
        pairEnergy g ((w : E) + rep Γ A x - rep Γ (e k) x))]
    have h2 := (decomp Γ).tsum_eq fun γ => pairEnergy g (γ • x - rep Γ (e k) x)
    simp only [decomp_smul] at h2
    rw [h2, ← (Equiv.mulLeft (repSubtype Γ (e k))).tsum_eq]
    refine tsum_congr fun γ => pairEnergy_congr g ?_
    rw [Equiv.coe_mulLeft, mul_smul, repSubtype_smul, ← dist_eq_norm,
      (rep Γ (e k)).dist_map, dist_eq_norm]
  change (N : ℝ≥0∞)⁻¹ * ∑ i, ∑ k, ∑' w : translationLattice Γ,
    pairEnergy g ((w : E) + rep Γ (e i) x - rep Γ (e k) x) = _
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top N), one_mul]

/-- At a point without stabiliser the sum of the Gaussians is `1` plus the energy of the orbit. -/
theorem ofReal_gaussSum {t : ℝ} (ht : 0 < t) {x : E} (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) :
    ENNReal.ofReal (gaussSum Γ t x) =
      1 + ∑' γ : Γ, pairEnergy (heatPotential t) (γ • x - x) := by
  classical
  borelize E
  rw [gaussSum, ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
    (summable_gaussSum Γ ht x), ← tsum_ite_eq (1 : Γ) (fun _ => (1 : ℝ≥0∞)), ← tsum_add]
  refine tsum_congr fun γ => ?_
  by_cases hγ : γ = 1
  · simp [hγ, pairEnergy]
  · have h1 : γ • x - x ≠ 0 := fun h =>
      hx γ γ.2 (fun h2 => hγ (Subtype.ext h2)) (sub_eq_zero.1 h)
    rw [ite_eq_right hγ, zero_add, pairEnergy, ite_eq_right h1, heatPotential, norm_sub_rev]

end energy

/-! ### Theorem 3.4 -/

section main

variable {d : ℕ}

/-- The heat trace as an integral with values in `[0, ∞]`. -/
theorem ofReal_mul_heatTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ] {D : Set E}
    (hD : IsFundamentalDomain Γ D volume) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (√(4 * π * t) ^ finrank ℝ E * heatTrace Γ t) =
      ∫⁻ x in D, ENNReal.ofReal (gaussSum Γ t x) := by
  have h2 : 0 < √(4 * π * t) ^ finrank ℝ E := by positivity
  have h3 := (hasSum_heatTrace hD ht).tsum_eq
  change heatTrace Γ t = _ at h3
  have h4 : Integrable (gaussSum Γ t) (volume.restrict D) := by
    by_contra h5
    rw [integral_undef h5, mul_zero] at h3
    exact ((summable_heatTrace Γ ht).tsum_pos (fun _ => (Real.exp_pos _).le) 0
      (Real.exp_pos _)).ne' h3
  rw [h3, mul_inv_cancel_left₀ h2.ne', ofReal_integral_eq_lintegral_ofReal h4]
  exact .of_forall fun x => tsum_nonneg fun _ => (Real.exp_pos _).le

/-- For a torus the integrand is constant. -/
theorem ofReal_gaussSum_translations {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] {t : ℝ}
    (ht : 0 < t) (x : E) : ENNReal.ofReal (gaussSum (translations M) t x) =
      1 + energy M (fun _ : Fin 1 => 0) (heatPotential t) := by
  rw [ofReal_gaussSum _ ht, energy_lattice, ← (translationsEquiv M).tsum_eq]
  · congr 1
    refine tsum_congr fun v => ?_
    rw [translationsEquiv_smul, Submodule.vadd_def, vadd_eq_add, add_sub_cancel_right]
  · rintro γ ⟨v, -, hv⟩ h1 h2
    have h3 : v = 0 := by simpa [hv] using h2
    exact h1 (AffineIsometryEquiv.ext fun y => by simp [hv, h3])

/-- Conjugate groups have isometric orbifolds. -/
theorem nonempty_isometryEquiv_of_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ]
    [IsCrystallographic Γ'] {φ : E ≃ᵃⁱ[ℝ] E} (h : ∀ γ, γ ∈ Γ ↔ φ * γ * φ⁻¹ ∈ Γ') :
    Nonempty (Orbifold Γ ≃ᵢ Orbifold Γ') := by
  have h1 (γ : Γ) (x : E) : φ (γ • x) = (φ * γ * φ⁻¹) (φ x) :=
    congrArg (fun y => φ ((γ : E ≃ᵃⁱ[ℝ] E) y)) (AffineIsometryEquiv.inv_apply_apply φ x).symm
  let f : Orbifold Γ → Orbifold Γ' := Quotient.lift (fun x => Orbifold.mk Γ' (φ x)) <| by
    rintro x y ⟨γ, rfl⟩
    change Orbifold.mk Γ' (φ (γ • y)) = _
    rw [h1]
    exact Orbifold.mk_apply ((h γ).1 γ.2) _
  have h2 (x : E) : f (Orbifold.mk Γ x) = Orbifold.mk Γ' (φ x) := rfl
  have h3 : Isometry f := by
    refine Isometry.of_dist_eq fun p q => ?_
    obtain ⟨x, rfl⟩ := Orbifold.mk_surjective Γ p
    obtain ⟨y, rfl⟩ := Orbifold.mk_surjective Γ q
    rw [h2, h2]
    refine le_antisymm ?_ ?_
    · obtain ⟨γ, hγ⟩ := Orbifold.exists_dist_mk_eq (Γ := Γ) x y
      rw [hγ, ← φ.dist_map, h1]
      exact Orbifold.dist_mk_le (Γ := Γ') (φ x) (φ y) ⟨_, (h γ).1 γ.2⟩
    · obtain ⟨γ, hγ⟩ := Orbifold.exists_dist_mk_eq (Γ := Γ') (φ x) (φ y)
      have h4 : φ⁻¹ * (γ : E ≃ᵃⁱ[ℝ] E) * φ ∈ Γ := by
        rw [h]
        simp [mul_assoc]
      have h5 : γ • φ y = φ ((⟨_, h4⟩ : Γ) • y) :=
        (AffineIsometryEquiv.apply_inv_apply φ _).symm
      rw [hγ, h5, φ.dist_map]
      exact Orbifold.dist_mk_le x y _
  refine ⟨IsometryEquiv.mk (Equiv.ofBijective f ⟨h3.injective, fun q => ?_⟩) h3⟩
  obtain ⟨y, rfl⟩ := Orbifold.mk_surjective Γ' q
  exact ⟨Orbifold.mk Γ (φ⁻¹ y), by rw [h2, AffineIsometryEquiv.apply_inv_apply]⟩

/-- For almost every `x` no multiple of a difference `γ x - x` lies in the lattice, if the rotation
part of `γ` is not `1`. -/
theorem ae_smul_sub_notMem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ] :
    ∀ᵐ x : E, ∀ γ ∈ Γ, γ.linearIsometryEquiv ≠ 1 → ∀ j : ℕ, j ≠ 0 →
      j • (γ x - x) ∉ translationLattice Γ := by
  have h0 := countable_of_isCrystallographic Γ
  have h1 : ∀ᵐ x : E, ∀ γ : Γ, ∀ j : ℕ, ∀ w : translationLattice Γ,
      (γ : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv ≠ 1 → j ≠ 0 → j • (γ • x - x) ≠ w := by
    refine ae_all_iff.2 fun γ => ae_all_iff.2 fun j => ae_all_iff.2 fun w => ?_
    by_cases h2 : (γ : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv = 1
    · exact .of_forall fun x h3 => absurd h2 h3
    let δ : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.constVAdd ℝ E (-((j : ℝ)⁻¹ • (w : E))) * γ
    have h3 : δ ≠ 1 := by
      intro h4
      refine h2 ?_
      have h5 := congrArg AffineIsometryEquiv.linearIsometryEquiv h4
      exact (LinearIsometryEquiv.ext fun _ => rfl).trans h5
    filter_upwards [ae_apply_ne h3] with x hx _ hj h4
    refine hx ?_
    have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj
    change -((j : ℝ)⁻¹ • (w : E)) + γ • x = x
    rw [← h4, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hj']
    abel
  filter_upwards [h1] with x hx γ hγ h2 j hj h3
  exact hx ⟨γ, hγ⟩ j ⟨_, h3⟩ h2 hj rfl

/-- The orbit of `x` as a periodic configuration. -/
theorem iUnion_eq_orbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {N : ℕ} (e : Fin N ≃ pointGroup Γ) (x : E) :
    ⋃ i, (fun w => w + rep Γ (e i) x) '' (translationLattice Γ : Set E) =
      {y | ∃ γ ∈ Γ, γ x = y} := by
  ext y
  simp only [mem_iUnion, mem_image, SetLike.mem_coe, mem_ofPred_eq]
  constructor
  · rintro ⟨i, w, hw, rfl⟩
    exact ⟨_, mul_mem (mem_translationLattice.1 hw) (rep_mem Γ (e i)), rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨p, hp⟩ := (decomp Γ).surjective ⟨γ, hγ⟩
    refine ⟨e.symm p.1, p.2, p.2.2, ?_⟩
    have h1 := decomp_smul Γ p x
    rw [hp] at h1
    rw [e.apply_symm_apply]
    exact h1.symm

/-- The points of an orbit without stabiliser are different modulo the lattice. -/
theorem rep_sub_rep_notMem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {x : E} (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) {A B : pointGroup Γ}
    (h : A ≠ B) : rep Γ A x - rep Γ B x ∉ translationLattice Γ := by
  intro hw
  set w := rep Γ A x - rep Γ B x with hwdef
  set δ := AffineIsometryEquiv.constVAdd ℝ E w * rep Γ B with hδ
  have h1 : δ ∈ Γ := mul_mem (mem_translationLattice.1 hw) (rep_mem Γ B)
  have h2 : δ x = rep Γ A x := sub_add_cancel _ _
  have h3 : δ⁻¹ * rep Γ A = 1 := by
    by_contra h4
    refine hx _ (mul_mem (inv_mem h1) (rep_mem Γ A)) h4 ?_
    change δ⁻¹ (rep Γ A x) = x
    rw [← h2, AffineIsometryEquiv.inv_apply_apply]
  have h4 := congrArg AffineIsometryEquiv.linearIsometryEquiv (inv_mul_eq_one.1 h3)
  have h5 : δ.linearIsometryEquiv = (rep Γ B).linearIsometryEquiv :=
    LinearIsometryEquiv.ext fun _ => rfl
  rw [h5, linear_rep, linear_rep] at h4
  exact h (Subtype.ext h4.symm)

/-- If the orbit of a general point is isometric to a lattice `M`, then `Γ` is conjugate to the
translations by the vectors of `M`. -/
theorem exists_conj_of_orbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ] {M : Submodule ℤ E}
    {x : E} (hx : ∀ γ ∈ Γ, γ.linearIsometryEquiv ≠ 1 → ∀ j : ℕ, j ≠ 0 →
      j • (γ x - x) ∉ translationLattice Γ) {ψ : E ≃ᵃⁱ[ℝ] E}
    (hψ : ∀ y, (∃ γ ∈ Γ, γ x = y) ↔ ψ y ∈ M) (γ : E ≃ᵃⁱ[ℝ] E) :
    γ ∈ Γ ↔ ψ * γ * ψ⁻¹ ∈ translations M := by
  have h0 : ψ x ∈ M := (hψ x).1 ⟨1, one_mem _, rfl⟩
  have h1 (z y : E) : ψ (z + y) = ψ.linearIsometryEquiv z + ψ y := ψ.map_vadd y z
  have h2 (z : E) : (∃ γ ∈ Γ, γ x = z + x) ↔ ψ.linearIsometryEquiv z ∈ M := by
    rw [hψ, h1, M.add_mem_iff_left h0]
  -- all rotation parts are `1`
  have h3 : ∀ γ ∈ Γ, γ.linearIsometryEquiv = 1 := by
    intro γ hγ
    by_contra h4
    have h5 : ψ.linearIsometryEquiv (γ x - x) ∈ M := (h2 _).1 ⟨γ, hγ, (sub_add_cancel _ _).symm⟩
    have h6 (k : ℕ) : ∃ δ ∈ Γ, δ x = k • (γ x - x) + x := by
      rw [h2, map_nsmul]
      exact nsmul_mem h5 k
    choose δ hδ hδx using h6
    obtain ⟨k, l, hkl, h7⟩ := Finite.exists_ne_map_eq_of_infinite
      fun k => (⟨_, linear_mem_pointGroup (hδ k)⟩ : pointGroup Γ)
    wlog h8 : k < l generalizing k l
    · exact this l k hkl.symm h7.symm (lt_of_le_of_ne (not_lt.1 h8) hkl.symm)
    refine hx γ hγ h4 (l - k) (by omega) ?_
    have h9 : (δ l * (δ k)⁻¹).linearIsometryEquiv = 1 := by
      have h10 : (δ k).linearIsometryEquiv = (δ l).linearIsometryEquiv := congrArg Subtype.val h7
      rw [AffineIsometryEquiv.linearIsometryEquiv_mul,
        AffineIsometryEquiv.linearIsometryEquiv_inv, h10, mul_inv_cancel]
    have h10 := AffineIsometryEquiv.eq_constVAdd_of_linear_eq_one h9
    have h11 : (δ l * (δ k)⁻¹) 0 ∈ translationLattice Γ := by
      rw [mem_translationLattice, ← h10]
      exact mul_mem (hδ l) (inv_mem (hδ k))
    have h12 : δ l x = (δ l * (δ k)⁻¹) 0 + δ k x := by
      have h13 := congrArg (fun φ : E ≃ᵃⁱ[ℝ] E => φ (δ k x)) h10
      change δ l ((δ k)⁻¹ (δ k x)) = _ at h13
      rwa [AffineIsometryEquiv.inv_apply_apply] at h13
    have h14 : (l - k) • (γ x - x) = (δ l * (δ k)⁻¹) 0 := by
      refine add_right_cancel (b := δ k x) ?_
      rw [← h12, hδx, hδx, ← add_assoc, ← add_smul, Nat.sub_add_cancel h8.le]
    rwa [h14]
  have h4 := eq_translations h3
  have h5 (v : E) : v ∈ translationLattice Γ ↔ ψ.linearIsometryEquiv v ∈ M := by
    rw [← h2]
    refine ⟨fun hv => ⟨_, mem_translationLattice.1 hv, rfl⟩, ?_⟩
    rintro ⟨γ, hγ, h6⟩
    rw [h4] at hγ
    obtain ⟨w, hw, h7⟩ := hγ
    rw [h7] at h6
    rwa [← add_right_cancel h6]
  constructor
  · intro hγ
    rw [h4] at hγ
    obtain ⟨v, hv, h6⟩ := hγ
    refine ⟨_, (h5 v).1 hv, fun y => ?_⟩
    change ψ (γ (ψ⁻¹ y)) = _
    rw [h6, h1, AffineIsometryEquiv.apply_inv_apply]
  · rintro ⟨m, hm, h6⟩
    rw [h4]
    refine ⟨ψ.linearIsometryEquiv.symm m, (h5 _).2 (by
      rwa [LinearIsometryEquiv.apply_symm_apply]), fun y => ψ.injective ?_⟩
    have h7 : ψ (γ (ψ⁻¹ (ψ y))) = m + ψ y := h6 (ψ y)
    rw [AffineIsometryEquiv.inv_apply_apply] at h7
    rw [h7, h1, LinearIsometryEquiv.apply_symm_apply]

/-- **Theorem 3.4.** `M` is `E₈` (`d = 8`) or the Leech lattice (`d = 24`): see `heat_trace_eight`
and `heat_trace_twentyFour`. The proof uses only that `M` is universally optimal and of covolume
`1`. -/
theorem heatTrace_le {d : ℕ} (hd : d ≠ 0) (M : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology M] [IsZLattice ℝ M] (hM : ZLattice.covolume M volume = 1)
    (hopt : IsUniversallyOptimal M)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)))
    [IsCrystallographic Γ] (hV : (MetricMeasure.vol d (Orbifold Γ)).real univ = 1) {t : ℝ}
    (ht : 0 < t) : heatTrace (translations M) t ≤ heatTrace Γ t ∧
      (heatTrace Γ t = heatTrace (translations M) t →
        ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d),
          ∀ γ, γ ∈ Γ ↔ φ * γ * φ⁻¹ ∈ translations M) := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  obtain ⟨D', -, -, hD'⟩ := exists_isFundamentalDomain (translations M)
  have hV1 : volume D = 1 := by
    rw [vol_real_univ_orbifold, volume_eq hD, measureReal_def] at hV
    rw [← ENNReal.ofReal_toReal (volume_ne_top hD), hV, ENNReal.ofReal_one]
  have hV2 : volume D' = 1 := by
    rw [← ENNReal.ofReal_toReal (volume_ne_top hD'), ← measureReal_def, ← volume_eq hD',
      volume_translations, hM, ENNReal.ofReal_one]
  set P := √(4 * π * t) ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) with hPdef
  have hP : 0 < P := by positivity
  set EM := energy M (fun _ : Fin 1 => 0) (heatPotential t) with hEM
  have hZM : ENNReal.ofReal (P * heatTrace (translations M) t) = 1 + EM := by
    rw [ofReal_mul_heatTrace hD' ht]
    simp_rw [ofReal_gaussSum_translations M ht]
    rw [lintegral_const, Measure.restrict_apply_univ, hV2, mul_one]
  have hZM' : ENNReal.ofReal (P * heatTrace (translations M) t) = ∫⁻ x in D, (1 + EM) := by
    rw [hZM, lintegral_const, Measure.restrict_apply_univ, hV1, mul_one]
  have hZ := ofReal_mul_heatTrace hD ht
  rw [← hPdef] at hZ
  -- the orbits as periodic configurations
  let e : Fin (Fintype.card (pointGroup Γ)) ≃ pointGroup Γ := (Fintype.equivFin _).symm
  have hcov : ZLattice.covolume (translationLattice Γ) volume = Fintype.card (pointGroup Γ) := by
    rw [covolume_eq_card_mul_volume, ← vol_real_univ_orbifold, hV, mul_one]
  have hopt' (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) :=
    hopt _ (translationLattice Γ) (fun i => rep Γ (e i) x) Fintype.card_pos hcov
      (fun i k hik => rep_sub_rep_notMem hx (e.injective.ne hik)) _
      (isCompletelyMonotonic_heatPotential ht)
  have hle : ∀ᵐ x ∂volume.restrict D, 1 + EM ≤ ENNReal.ofReal (gaussSum Γ t x) := by
    filter_upwards [ae_restrict_of_ae (ae_forall_apply_ne Γ)] with x hx
    rw [ofReal_gaussSum Γ ht hx, ← energy_orbit Γ e]
    gcongr
    exact (hopt' x hx).1
  constructor
  · have h1 := lintegral_mono_ae hle
    have h2 : 0 ≤ heatTrace Γ t := tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [← hZM', ← hZ, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP.le h2)] at h1
    exact le_of_mul_le_mul_left h1 hP
  · intro h
    have h1 := ae_eq_of_ae_le_of_lintegral_le hle (by rw [← hZM']; exact ENNReal.ofReal_ne_top)
      (ENNReal.measurable_ofReal.comp (continuous_gaussSum ht).measurable).aemeasurable
      (by rw [← hZM', ← hZ, h])
    have h2 : (volume.restrict D) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, hV1]
      exact one_ne_zero
    have : (ae (volume.restrict D)).NeBot := ae_neBot.2 h2
    obtain ⟨x, hx, hx1, hx2⟩ := (h1.and ((ae_restrict_of_ae (ae_forall_apply_ne Γ)).and
      (ae_restrict_of_ae (ae_smul_sub_notMem Γ)))).exists
    have h4 := hx.trans (ofReal_gaussSum Γ ht hx1)
    rw [← energy_orbit Γ e] at h4
    have h3 := (ENNReal.add_right_inj ENNReal.one_ne_top).1 h4
    obtain ⟨ψ, hψ⟩ := (hopt' x hx1).2 (heatPotential_ne ht) h3.symm (by
      rw [← h3]
      intro h4
      rw [h4, add_top] at hZM
      exact ENNReal.ofReal_ne_top hZM)
    rw [iUnion_eq_orbit] at hψ
    refine ⟨ψ.toRealAffineIsometryEquiv, exists_conj_of_orbit hx2 fun y => ?_⟩
    change y ∈ {y | ∃ γ ∈ Γ, γ x = y} ↔ ψ y ∈ (M : Set (EuclideanSpace ℝ (Fin d)))
    rw [← hψ, ψ.injective.mem_set_image]

/-- **Theorem 3.4 in dimension 8.** -/
theorem heat_trace_eight {M : Submodule ℤ (EuclideanSpace ℝ (Fin 8))} [DiscreteTopology M]
    [IsZLattice ℝ M] (hM : HasGramMatrix (CartanMatrix.E 8) M) (hopt : UniversalOptimality)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 8) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 8)))
    [IsCrystallographic Γ] (hV : (MetricMeasure.vol 8 (Orbifold Γ)).real univ = 1) :
    (∀ t > 0, heatTrace (translations M) t ≤ heatTrace Γ t) ∧
      ((∃ t > 0, heatTrace Γ t = heatTrace (translations M) t) →
        Nonempty (Orbifold Γ ≃ᵢ Orbifold (translations M))) := by
  have h (t : ℝ) (ht : 0 < t) :=
    heatTrace_le (by norm_num) M hM.covolume_E₈ (hopt.1 M hM) Γ hV ht
  refine ⟨fun t ht => (h t ht).1, ?_⟩
  rintro ⟨t, ht, h1⟩
  obtain ⟨φ, hφ⟩ := (h t ht).2 h1
  exact nonempty_isometryEquiv_of_conj hφ

/-- **Theorem 3.4 in dimension 24.** -/
theorem heat_trace_twentyFour {M : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology M]
    [IsZLattice ℝ M] (hM : IsLeech M) (hopt : UniversalOptimality)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 24) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 24)))
    [IsCrystallographic Γ] (hV : (MetricMeasure.vol 24 (Orbifold Γ)).real univ = 1) :
    (∀ t > 0, heatTrace (translations M) t ≤ heatTrace Γ t) ∧
      ((∃ t > 0, heatTrace Γ t = heatTrace (translations M) t) →
        Nonempty (Orbifold Γ ≃ᵢ Orbifold (translations M))) := by
  have h (t : ℝ) (ht : 0 < t) :=
    heatTrace_le (by norm_num) M hM.covolume (hopt.2 M hM) Γ hV ht
  refine ⟨fun t ht => (h t ht).1, ?_⟩
  rintro ⟨t, ht, h1⟩
  obtain ⟨φ, hφ⟩ := (h t ht).2 h1
  exact nonempty_isometryEquiv_of_conj hφ

end main

/-! ### Corollary 3.5 -/

section powers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

/-- The growth of the heat trace for small `t`. -/
theorem sqrt_pow_mul_heatTrace_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    √t ^ finrank ℝ E * heatTrace Γ t ≤ heatTrace Γ 1 := by
  borelize E
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  have h1 : ENNReal.ofReal (√(4 * π * t) ^ finrank ℝ E * heatTrace Γ t) ≤
      ENNReal.ofReal (√(4 * π * 1) ^ finrank ℝ E * heatTrace Γ 1) := by
    rw [ofReal_mul_heatTrace hD ht, ofReal_mul_heatTrace hD one_pos]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    refine (summable_gaussSum Γ ht x).tsum_le_tsum (fun γ => ?_) (summable_gaussSum Γ one_pos x)
    gcongr
  have h2 : 0 ≤ heatTrace Γ 1 := tsum_nonneg fun _ => (Real.exp_pos _).le
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), Real.sqrt_mul (by positivity), mul_pow,
    mul_one, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

theorem mul_exp_le_heatTrace {t : ℝ} (ht : 0 < t) (i : ℕ) :
    (i + 1) * rexp (-(t * eigenvalue Γ i)) ≤ heatTrace Γ t := by
  have h1 := (summable_heatTrace Γ ht).sum_le_tsum (Finset.range (i + 1))
    fun _ _ => (Real.exp_pos _).le
  refine le_trans ?_ h1
  have h2 : ∑ _j ∈ Finset.range (i + 1), rexp (-(t * eigenvalue Γ i)) ≤
      ∑ j ∈ Finset.range (i + 1), rexp (-(t * eigenvalue Γ j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h3 := monotone_eigenvalue Γ (Finset.mem_range_succ_iff.1 hj)
    gcongr
  simpa using h2

/-- The sum of `λᵢ ^ (-s)` converges for `s > d / 2`. -/
theorem summable_eigenvalue_rpow {s : ℝ} (hs : (finrank ℝ E / 2 : ℝ) < s) :
    Summable fun i => eigenvalue Γ (i + 1) ^ (-s) := by
  set n := finrank ℝ E with hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  have hs0 : 0 < s := lt_trans (by positivity) hs
  set C := rexp 1 * heatTrace Γ 1 with hCdef
  have hC : 0 < C := by
    have h1 : 0 < heatTrace Γ 1 := lt_of_lt_of_le (by positivity) (mul_exp_le_heatTrace Γ one_pos 0)
    positivity
  have h2 : 1 < 2 * s / n := by
    rw [lt_div_iff₀ hn0]
    linarith
  rw [summable_nat_add_iff (f := fun i => eigenvalue Γ i ^ (-s)) 1]
  have h3 : Summable fun i : ℕ => C ^ (2 * s / n) * (1 / ((i + 1 : ℕ) : ℝ) ^ (2 * s / n)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 h2)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat h3 ?_
  filter_upwards [(tendsto_eigenvalue Γ).eventually_ge_atTop 1] with i hi
  have hl : 0 < eigenvalue Γ i := one_pos.trans_le hi
  have h4 := mul_exp_le_heatTrace Γ (inv_pos.2 hl) i
  have h5 := sqrt_pow_mul_heatTrace_le Γ (inv_pos.2 hl) (inv_le_one_of_one_le₀ hi)
  rw [inv_mul_cancel₀ hl.ne'] at h4
  have h6 : ((i : ℝ) + 1) ≤ C * √(eigenvalue Γ i) ^ n := by
    have h7 : 0 < √(eigenvalue Γ i) ^ n := by positivity
    rw [Real.sqrt_inv, inv_pow, inv_mul_le_iff₀ h7] at h5
    have h8 := h4.trans h5
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)] at h8
    calc (i : ℝ) + 1 ≤ _ := h8
      _ = _ := by rw [hCdef]; ring
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, Real.rpow_neg hl.le, inv_le_comm₀
    (by positivity) (by positivity), inv_div, ← Real.div_rpow (by positivity) hC.le]
  have h7 : eigenvalue Γ i ^ s = (√(eigenvalue Γ i) ^ n) ^ (2 * s / n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_mul hl.le]
    congr 1
    field_simp
  rw [h7]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [div_le_iff₀ hC, mul_comm]
  exact_mod_cast h6

/-- The sum of the powers as an integral of the heat trace. -/
theorem ofReal_mul_tsum_rpow {s : ℝ} (hs : (finrank ℝ E / 2 : ℝ) < s) :
    ENNReal.ofReal (Real.Gamma s * ∑' i, eigenvalue Γ (i + 1) ^ (-s)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * (heatTrace Γ t - 1)) := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hl (i : ℕ) : 0 < eigenvalue Γ (i + 1) :=
    (eigenvalue_one_pos Γ).trans_le (monotone_eigenvalue Γ (by omega))
  have hG := Real.Gamma_pos_of_pos hs0
  have h1 (i : ℕ) : ENNReal.ofReal (Real.Gamma s * eigenvalue Γ (i + 1) ^ (-s)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * rexp (-(eigenvalue Γ (i + 1) * t))) := by
    have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 (hl i)
    have h3 : Real.Gamma s * eigenvalue Γ (i + 1) ^ (-s) =
        (1 / eigenvalue Γ (i + 1)) ^ s * Real.Gamma s := by
      rw [one_div, Real.inv_rpow (hl i).le, Real.rpow_neg (hl i).le, mul_comm]
    rw [h3, ← h2, ofReal_integral_eq_lintegral_ofReal]
    · refine .of_integral_ne_zero ?_
      rw [h2]
      have := hl i
      positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
      positivity
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg hG.le (Real.rpow_nonneg (hl i).le _))
    ((summable_eigenvalue_rpow Γ hs).mul_left _), tsum_congr h1, ← lintegral_tsum]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have h2 := summable_heatTrace Γ ht
    have h3 : heatTrace Γ t - 1 = ∑' i, rexp (-(eigenvalue Γ (i + 1) * t)) := by
      rw [heatTrace, h2.tsum_eq_zero_add, eigenvalue_zero]
      simp [mul_comm]
    rw [h3, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)]
    refine (((summable_nat_add_iff 1).2 h2).mul_left (t ^ (s - 1))).congr fun i => ?_
    rw [mul_comm t]
  · intro i
    fun_prop

end powers

/-- **Corollary 3.5.** The sums converge for `s > d / 2`. -/
theorem sum_rpow_le {d : ℕ} (hd : d ≠ 0) (M : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology M] [IsZLattice ℝ M] (hM : ZLattice.covolume M volume = 1)
    (hopt : IsUniversallyOptimal M)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)))
    [IsCrystallographic Γ] (hV : (MetricMeasure.vol d (Orbifold Γ)).real univ = 1) {s : ℝ}
    (hs : (d / 2 : ℝ) < s) :
    Summable (fun i => eigenvalue Γ (i + 1) ^ (-s)) ∧
      ∑' i, eigenvalue (translations M) (i + 1) ^ (-s) ≤ ∑' i, eigenvalue Γ (i + 1) ^ (-s) ∧
      (∑' i, eigenvalue Γ (i + 1) ^ (-s) = ∑' i, eigenvalue (translations M) (i + 1) ^ (-s) →
        Nonempty (Orbifold Γ ≃ᵢ Orbifold (translations M))) := by
  have : NeZero d := ⟨hd⟩
  have hs' : (finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2 : ℝ) < s := by
    rwa [finrank_euclideanSpace_fin]
  have hG := Real.Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hs)
  have h1 := ofReal_mul_tsum_rpow Γ hs'
  have h2 := ofReal_mul_tsum_rpow (translations M) hs'
  have h3 (t : ℝ) (ht : 0 < t) := heatTrace_le hd M hM hopt Γ hV ht
  have h4 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (t ^ (s - 1) * (heatTrace (translations M) t - 1)) ≤
        ENNReal.ofReal (t ^ (s - 1) * (heatTrace Γ t - 1)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
    have := (h3 t ht).1
    gcongr
  have hpos (Γ' : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)))
      [IsCrystallographic Γ'] : 0 ≤ ∑' i, eigenvalue Γ' (i + 1) ^ (-s) :=
    tsum_nonneg fun i => Real.rpow_nonneg (eigenvalue_nonneg Γ' _) _
  refine ⟨summable_eigenvalue_rpow Γ hs', ?_, fun h5 => ?_⟩
  · have h5 := lintegral_mono_ae h4
    rw [← h1, ← h2, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hG.le (hpos Γ))] at h5
    exact le_of_mul_le_mul_left h5 hG
  · have h6 := ae_eq_of_ae_le_of_lintegral_le h4 (by rw [← h2]; exact ENNReal.ofReal_ne_top)
      ?_ (by rw [← h1, ← h2, h5])
    · have h7 : (volume.restrict (Ioi (0 : ℝ))) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
        exact ENNReal.top_ne_zero
      have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.2 h7
      obtain ⟨t, h8, ht⟩ := (h6.and (ae_restrict_mem measurableSet_Ioi)).exists
      replace ht : 0 < t := ht
      have h9 : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht _
      have h10 (Γ' : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)))
          [IsCrystallographic Γ'] : 1 ≤ heatTrace Γ' t := by
        simpa [eigenvalue_zero] using mul_exp_le_heatTrace Γ' ht 0
      rw [ENNReal.ofReal_eq_ofReal_iff (mul_nonneg h9.le (sub_nonneg.2 (h10 _)))
        (mul_nonneg h9.le (sub_nonneg.2 (h10 _)))] at h8
      have h11 : heatTrace Γ t = heatTrace (translations M) t := by
        linarith [mul_left_cancel₀ h9.ne' h8]
      obtain ⟨φ, hφ⟩ := (h3 t ht).2 h11
      exact nonempty_isometryEquiv_of_conj hφ
    · have h7 : Measurable (heatTrace Γ) := Measurable.tsum fun i => by fun_prop
      fun_prop

end FlatOrbifold
