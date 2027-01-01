/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Torus
import Geomlib.Lattice.EvenUnimodularEight
import Geomlib.Lattice.Gram
import LeanHidden.Flat.Mass

/-!
# Flat orbifolds of dimensions 8 and 24

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 3.3. Every compact flat orbifold of
dimension 8 has `m ≤ 2π√2 = 8.8857…`, with equality only for `ℝ⁸/E₈`. Every compact flat orbifold of
dimension 24 has `m ≤ 4π`, with equality only for the torus of the Leech lattice. The number `m`
does not change under scaling, so equality holds for the tori of `s L`, `s > 0`, where `L` has the
Gram matrix `E₈`, or is a Leech lattice.

## What is assumed

* `ViazovskaFunction`, `CKMRVFunction`: the functions of the papers on sphere packings in the
  dimensions 8 and 24.

`UniqueLeech` is stated, but no theorem here uses it: `IsLeech` characterises the lattice, and
`UniqueLeech` says that this determines it up to isometry (`mass_eq_twentyFour_iff_isometry`).

## Main statements

* `mass_le_eight`, `mass_eq_eight_iff`, `mass_lt_eight`.
* `mass_le_twentyFour`, `mass_eq_twentyFour_iff`.
* `exists_mass_E₈`: the torus of `E₈` has `m = 2π√2`; nothing is assumed.
-/

open Module Real MeasureTheory
open scoped SchwartzMap FourierTransform ComplexOrder RealInnerProductSpace

namespace FlatOrbifold

/-! ### Definitions -/

/-- The Leech lattice, up to isometry: an even lattice of covolume `1` in `ℝ²⁴` without vectors of
square length `2`. -/
structure IsLeech (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) : Prop where
  isZLattice : ∃ _ : DiscreteTopology L, IsZLattice ℝ L
  even : IsEvenLattice L
  covolume : ZLattice.covolume L volume = 1
  no_roots : ∀ v ∈ L, ‖v‖ ^ 2 ≠ 2

/-- The group `Γ` is the group of translations by the vectors `s • v`, `v ∈ L`: the orbifold is
the torus of `L`, scaled by `s`. -/
def IsScaledTorus {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (s : ℝ) (L : Submodule ℤ E) : Prop :=
  ∀ γ, γ ∈ Γ ↔ ∃ v ∈ L, ∀ x, γ x = s • v + x

theorem isScaledTorus_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {s : ℝ} (hs : s ≠ 0) {L : Submodule ℤ E} :
    IsScaledTorus Γ s L ↔ Γ = translations (scaled s hs L) := by
  have h (γ : E ≃ᵃⁱ[ℝ] E) :
      γ ∈ translations (scaled s hs L) ↔ ∃ v ∈ L, ∀ x, γ x = s • v + x := by
    simp only [mem_translations, mem_scaled_iff_exists]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
      exact ⟨v, hv, h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨_, ⟨v, hv, rfl⟩, h⟩
  constructor
  · intro h1
    ext γ
    rw [h1 γ, h γ]
  · rintro rfl
    exact h

/-! ### Quoted theorems -/

/-- Quoted: M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185
(2017), Theorem 3. The condition `f x ≠ 0` is demanded only for `|x| ≥ √2`. -/
def ViazovskaFunction : Prop :=
  ∃ f : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ), (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
    (∀ x, √2 ≤ ‖x‖ → f x ≤ 0) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧ f 0 = 1 ∧ 𝓕 f 0 = 1 ∧
    (∀ x, √2 ≤ ‖x‖ → (¬ ∃ k : ℕ, ‖x‖ ^ 2 = 2 * k) → f x ≠ 0) ∧
    ∀ x, (¬ ∃ k : ℕ, 0 < k ∧ ‖x‖ ^ 2 = 2 * k) → 𝓕 f x ≠ 0

/-- Quoted: H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing problem
in dimension 24*, Ann. of Math. (2) 185 (2017), Section 4. The function of that section satisfies
`f x < 0` for `|x| > 2` if `|x|²` is not an even integer (inequality (4.1)), and `𝓕 f x > 0` for
`|x| > √2` if `|x|²` is not an even integer (formula (4.2) and inequality (4.4)). -/
def CKMRVFunction : Prop :=
  ∃ f : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ), (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
    (∀ x, 2 ≤ ‖x‖ → f x ≤ 0) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧ f 0 = 1 ∧ 𝓕 f 0 = 1 ∧
    (∀ x, 2 ≤ ‖x‖ → (¬ ∃ k : ℕ, ‖x‖ ^ 2 = 2 * k) → f x ≠ 0) ∧
    ∀ x, √2 < ‖x‖ → (¬ ∃ k : ℕ, ‖x‖ ^ 2 = 2 * k) → 𝓕 f x ≠ 0

/-- `E₈` is the only even unimodular lattice of rank 8, proved in
`LeanHidden/Flat/UniqueEight.lean`. -/
def UniqueEvenUnimodularEight : Prop :=
  ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology L] [IsZLattice ℝ L],
    IsEvenLattice L → ZLattice.covolume L volume = 1 → HasGramMatrix (CartanMatrix.E 8) L

/-- Quoted: the Leech lattice is the only even unimodular lattice of rank 24 without vectors of
square length 2: J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. 7 (1969). -/
def UniqueLeech : Prop :=
  ∀ L L', IsLeech L → IsLeech L' →
    ∃ e : EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24), ∀ v, v ∈ L ↔ e v ∈ L'

/-! ### The case of equality -/

section equality

variable {n : ℕ} [NeZero n]
  {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))} [IsCrystallographic Γ]
  {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} {r : ℝ}

/-- For large `k` the number `2k + 1` is above a given bound, and it is not an even integer. -/
theorem exists_odd_gt (b : ℝ) : ∃ w : ℝ, b < w ∧ ¬ ∃ k : ℕ, w ^ 2 = 2 * k := by
  obtain ⟨m, hm⟩ := exists_nat_gt (b ^ 2)
  have h1 : √(2 * m + 1) ^ 2 = 2 * m + 1 := Real.sq_sqrt (by positivity)
  refine ⟨√(2 * m + 1), Real.lt_sqrt_of_sq_lt (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]), ?_⟩
  rintro ⟨k, hk⟩
  rw [h1] at hk
  have h2 : 2 * m + 1 = 2 * k := by exact_mod_cast hk
  omega

/-- **Equality implies that all rotation parts are `1`.** Here `𝓕 f` does not vanish at the vectors
`x` with `‖x‖ > q` for which `‖x‖²` is not an even integer. -/
theorem linear_eq_one_of_mass_eq (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hpos : ∀ x, 0 ≤ 𝓕 f x)
    (h0 : f 0 = 1) (h1 : 𝓕 f 0 = 1) (hr : 0 ≤ r) (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) {q : ℝ}
    (hq : ∀ x, q < ‖x‖ → (¬ ∃ k : ℕ, ‖x‖ ^ 2 = 2 * k) → 𝓕 f x ≠ 0) (h : mass Γ = 2 * π * r) :
    ∀ γ ∈ Γ, γ.linearIsometryEquiv = 1 := by
  obtain ⟨c, hc, -, -, -, h2⟩ := eq_zero_of_mass_eq (Γ := Γ) hf hpos (by rw [h1]; exact one_pos) hr
    hneg (by simpa [h0, h1] using h)
  intro γ hγ
  by_contra h3
  have hγ1 : γ ≠ 1 := by
    rintro rfl
    exact h3 rfl
  obtain ⟨w, hw, hw'⟩ := exists_odd_gt (max q (c⁻¹ * ‖γ 0‖))
  obtain ⟨x, hx⟩ := exists_norm_sub_apply_eq h3 (ρ := c * w) (by
    have h4 := ((le_max_right q (c⁻¹ * ‖γ 0‖)).trans_lt hw).le
    rwa [inv_mul_le_iff₀ hc] at h4)
  have h4 : ‖c⁻¹ • (x - γ x)‖ = w := by
    rw [norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_cancel_left₀ hc.ne']
  exact hq (c⁻¹ • (x - γ x)) (by rw [h4]; exact (le_max_left _ _).trans_lt hw) (by rwa [h4])
    (h2 γ hγ hγ1 x)

/-- **The case of equality in the bound, with a function which vanishes only at the vectors of even
square length**: the orbifold is the torus of `s L`, with an even lattice `L` of covolume `1`
without vectors `≠ 0` shorter than `r`. -/
theorem exists_even_lattice_of_mass_eq (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    (hpos : ∀ x, 0 ≤ 𝓕 f x) (h0 : f 0 = 1) (h1 : 𝓕 f 0 = 1) (hr : 0 ≤ r)
    (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0)
    (hr' : ∀ x, r ≤ ‖x‖ → (¬ ∃ k : ℕ, ‖x‖ ^ 2 = 2 * k) → f x ≠ 0) {q : ℝ}
    (hq : ∀ x, q < ‖x‖ → (¬ ∃ k : ℕ, ‖x‖ ^ 2 = 2 * k) → 𝓕 f x ≠ 0) (h : mass Γ = 2 * π * r) :
    ∃ s > 0, ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), IsEvenLattice L ∧ ZLattice.covolume L volume = 1 ∧
        (∀ v ∈ L, v ≠ 0 → r ≤ ‖v‖) ∧ IsScaledTorus Γ s L := by
  have hΓ := eq_translations (linear_eq_one_of_mass_eq hf hpos h0 h1 hr hneg hq h)
  obtain ⟨c, hc, hc1, hV, h2, -⟩ := eq_zero_of_mass_eq (Γ := Γ) hf hpos
    (by rw [h1]; exact one_pos) hr hneg (by simpa [h0, h1] using h)
  set M := translationLattice Γ
  have hcov : ZLattice.covolume M volume = c ^ n := by
    rw [← volume_translations, ← hΓ, hV, h0, h1]
    simp
  -- the lattice `c M*`
  let L := scaled c hc.ne' (dual M)
  have hmin : ∀ v ∈ L, v ≠ 0 → r ≤ ‖v‖ ∧ f v = 0 := by
    intro v hv hv0
    obtain ⟨ξ, hξ, rfl⟩ := mem_scaled_iff_exists.1 hv
    have hξ0 : ξ ≠ 0 := fun h3 => hv0 (by rw [h3, smul_zero])
    obtain ⟨i, hi, h3⟩ := exists_eigenvalue_translations_eq M hξ hξ0
    rw [← hΓ] at h3
    have h4 : ‖c • ξ‖ = c * (√(eigenvalue Γ i) / (2 * π)) := by
      have h5 : 4 * π ^ 2 * ‖ξ‖ ^ 2 = (2 * π * ‖ξ‖) ^ 2 := by ring
      rw [h3, h5, Real.sqrt_sq (by positivity), norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    refine ⟨?_, h2 i hi _ h4⟩
    have h5 : r = c * (√(eigenvalue Γ 1) / (2 * π)) := by
      rw [← mul_div_assoc, hc1]
      field_simp
    rw [h4, h5]
    gcongr
    exact monotone_eigenvalue Γ hi
  have heven : IsEvenLattice L := by
    intro v hv
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    · by_contra h3
      exact hr' v (hmin v hv hv0).1 h3 (hmin v hv hv0).2
  have hcov' : ZLattice.covolume L volume = 1 := by
    rw [covolume_scaled, covolume_dual, hcov, abs_of_pos hc, finrank_euclideanSpace_fin,
      mul_inv_cancel₀ (pow_pos hc n).ne']
  refine ⟨c, hc, L, inferInstance, inferInstance, heven, hcov', fun v hv hv0 => (hmin v hv hv0).1,
    (isScaledTorus_iff hc.ne').2 ?_⟩
  have h3 : L = scaled c⁻¹ (inv_ne_zero hc.ne') M := by
    rw [← heven.dual_eq_self hcov', dual_scaled, dual_dual]
  rw [h3, scaled_scaled]
  conv_lhs => rw [hΓ]
  congr 1
  ext v
  rw [mem_scaled, mul_inv_cancel₀ hc.ne', inv_one, one_smul]

/-- A scaled torus which is an orbifold: `L` is a lattice, and `m` is the number of the torus
of `L`. -/
theorem IsScaledTorus.mass_eq {s : ℝ} (hs : 0 < s) {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (h : IsScaledTorus Γ s L) : ∃ (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      massNumber n (Orbifold Γ) = mass (translations L) := by
  have h1 := (isScaledTorus_iff hs.ne').1 h
  have h2 : L = scaled s⁻¹ (inv_ne_zero hs.ne') (translationLattice Γ) := by
    rw [h1, translationLattice_translations, scaled_scaled]
    ext v
    rw [mem_scaled, inv_mul_cancel₀ hs.ne', inv_one, one_smul]
  have h3 : DiscreteTopology L := by rw [h2]; infer_instance
  have h4 : IsZLattice ℝ L := by
    -- the type of the instance argument changes with `L`
    refine ⟨?_⟩
    have h5 : IsZLattice ℝ (scaled s⁻¹ (inv_ne_zero hs.ne') (translationLattice Γ)) :=
      inferInstance
    rw [h2]
    exact h5.span_top
  refine ⟨h3, h4, ?_⟩
  rw [massNumber_orbifold Γ (NeZero.ne n)]
  subst h1
  exact mass_translations_scaled L hs

end equality

/-! ### Dimension 8 -/

section eight

/-- **Theorem 3.3 in dimension 8**, the inequality. -/
theorem mass_le_eight (viazovska : ViazovskaFunction)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 8) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 8)))
    [IsCrystallographic Γ] : massNumber 8 (Orbifold Γ) ≤ 2 * π * √2 := by
  obtain ⟨f, hf, hneg, hpos, h0, h1, -⟩ := viazovska
  simpa [h0, h1] using massNumber_le Γ (by norm_num) hf hpos (by rw [h1]; exact one_pos)
    (Real.sqrt_nonneg 2) hneg

/-- The torus of a lattice with the Gram matrix `E₈` has `m = 2π√2`. -/
theorem mass_translations_E₈ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology L]
    [IsZLattice ℝ L] (h : HasGramMatrix (CartanMatrix.E 8) L) :
    mass (translations L) = 2 * π * √2 := by
  have h1 := h.isLeast_norm_sq_E
  rw [← h.dual_E₈] at h1
  rw [mass_translations L h1, h.covolume_E₈, Real.one_rpow, mul_one]

/-- **Theorem 3.3 in dimension 8**, the case of equality. -/
theorem mass_eq_eight_iff (viazovska : ViazovskaFunction)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 8) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 8)))
    [IsCrystallographic Γ] : massNumber 8 (Orbifold Γ) = 2 * π * √2 ↔
      ∃ s > 0, ∃ L, HasGramMatrix (CartanMatrix.E 8) L ∧ IsScaledTorus Γ s L := by
  constructor
  · intro h
    rw [massNumber_orbifold Γ (by norm_num)] at h
    obtain ⟨f, hf, hneg, hpos, h0, h1, h2, h3⟩ := viazovska
    obtain ⟨s, hs, L, _, _, h4, h5, -, h6⟩ := exists_even_lattice_of_mass_eq hf hpos h0 h1
      (Real.sqrt_nonneg 2) hneg h2 (q := 0)
      (fun x _ hx => h3 x fun ⟨k, _, hk⟩ => hx ⟨k, hk⟩) h
    exact ⟨s, hs, L, h4.hasGramMatrix_E₈ finrank_euclideanSpace_fin h5, h6⟩
  · rintro ⟨s, hs, L, h1, h2⟩
    obtain ⟨_, _, h3⟩ := h2.mass_eq hs
    rw [h3, mass_translations_E₈ L h1]

/-- A flat orbifold of dimension 8 with a non-trivial rotation part lies strictly below the bound
(used in Remark 3.7). -/
theorem mass_lt_eight (viazovska : ViazovskaFunction)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 8) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 8)))
    [IsCrystallographic Γ] (h : ∃ γ ∈ Γ, γ.linearIsometryEquiv ≠ 1) :
    massNumber 8 (Orbifold Γ) < 2 * π * √2 := by
  refine lt_of_le_of_ne (mass_le_eight viazovska Γ) fun h1 => ?_
  rw [massNumber_orbifold Γ (by norm_num)] at h1
  obtain ⟨f, hf, hneg, hpos, h0, h2, -, h3⟩ := viazovska
  obtain ⟨γ, hγ, h4⟩ := h
  exact h4 (linear_eq_one_of_mass_eq hf hpos h0 h2 (Real.sqrt_nonneg 2) hneg (q := 0)
    (fun x _ hx => h3 x fun ⟨k, _, hk⟩ => hx ⟨k, hk⟩) h1 γ hγ)

/-- The torus of `E₈` has `m = 2π√2`. Nothing is assumed. -/
theorem exists_mass_E₈ : ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L), HasGramMatrix (CartanMatrix.E 8) L ∧
      massNumber 8 (Orbifold (translations L)) = 2 * π * √2 := by
  obtain ⟨L, _, _, hL⟩ := exists_hasGramMatrix_E₈
  refine ⟨L, inferInstance, inferInstance, hL, ?_⟩
  rw [massNumber_orbifold _ (by norm_num), mass_translations_E₈ L hL]

/-- The value `2π√2 = 8.8857…`. -/
theorem two_pi_mul_sqrt_two_bounds : 8.8857 < 2 * π * √2 ∧ 2 * π * √2 < 8.8858 := by
  have h1 : (1.414213 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < (1.414214 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 := Real.pi_gt_d6
  have h4 := Real.pi_lt_d6
  constructor <;> nlinarith

end eight

/-! ### Dimension 24 -/

section twentyFour

/-- **Theorem 3.3 in dimension 24**, the inequality. -/
theorem mass_le_twentyFour (ckmrv : CKMRVFunction)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 24) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 24)))
    [IsCrystallographic Γ] : massNumber 24 (Orbifold Γ) ≤ 4 * π := by
  obtain ⟨f, hf, hneg, hpos, h0, h1, -⟩ := ckmrv
  have h2 := massNumber_le Γ (by norm_num) hf hpos (by rw [h1]; exact one_pos) zero_le_two hneg
  rw [h0, h1] at h2
  refine h2.trans_eq ?_
  simp
  ring

/-- The torus of a Leech lattice has `m ≥ 4π`. -/
theorem four_pi_le_mass_translations (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)))
    [DiscreteTopology L] [IsZLattice ℝ L] (h : IsLeech L) : 4 * π ≤ mass (translations L) := by
  obtain ⟨m, hm, h1⟩ := exists_isLeast_norm_sq L
  have h2 : 4 ≤ m := by
    obtain ⟨v, hv, h0, rfl⟩ := h1.1
    rw [h.even.dual_eq_self h.covolume] at hv
    have h3 := h.even.two_le_norm_sq hv h0
    have h4 := h.no_roots v hv
    obtain ⟨k, hk⟩ := h.even v hv
    rw [hk] at h3 h4 ⊢
    have h5 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
    have h6 : k ≠ 1 := by
      rintro rfl
      exact h4 (by norm_num)
    have h7 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    linarith
  rw [mass_translations L h1, h.covolume, Real.one_rpow, mul_one]
  have h3 : 2 ≤ √m := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith [Real.pi_pos]

/-- **Theorem 3.3 in dimension 24**, the case of equality. With `UniqueLeech` the lattice `L` is
isometric to any given Leech lattice, see `mass_eq_twentyFour_iff_isometry`. -/
theorem mass_eq_twentyFour_iff (ckmrv : CKMRVFunction)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 24) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 24)))
    [IsCrystallographic Γ] : massNumber 24 (Orbifold Γ) = 4 * π ↔
      ∃ s > 0, ∃ L, IsLeech L ∧ IsScaledTorus Γ s L := by
  constructor
  · intro h
    rw [massNumber_orbifold Γ (by norm_num)] at h
    obtain ⟨f, hf, hneg, hpos, h0, h1, h2, h3⟩ := ckmrv
    obtain ⟨s, hs, L, h4, h5, h6, h7, h8, h9⟩ := exists_even_lattice_of_mass_eq hf hpos h0 h1
      zero_le_two hneg h2 h3 (by rw [h]; ring)
    refine ⟨s, hs, L, ⟨⟨h4, h5⟩, h6, h7, fun v hv h10 => ?_⟩, h9⟩
    have h11 : v ≠ 0 := by
      rintro rfl
      norm_num at h10
    have h12 := h8 v hv h11
    nlinarith
  · rintro ⟨s, hs, L, h1, h2⟩
    refine le_antisymm (mass_le_twentyFour ckmrv Γ) ?_
    obtain ⟨_, _, h3⟩ := h2.mass_eq hs
    rw [h3]
    exact four_pi_le_mass_translations L h1

/-- The case of equality in dimension 24, for a given Leech lattice `L₀`: the orbifold is the torus
of `s e(L₀)`, with a number `s > 0` and a linear isometry `e`. -/
theorem mass_eq_twentyFour_iff_isometry (ckmrv : CKMRVFunction) (unique : UniqueLeech)
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} (hL₀ : IsLeech L₀)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 24) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 24)))
    [IsCrystallographic Γ] : massNumber 24 (Orbifold Γ) = 4 * π →
      ∃ s : ℝ, 0 < s ∧ ∃ e : EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24),
        ∀ γ, γ ∈ Γ ↔ ∃ v ∈ L₀, ∀ x, γ x = s • e v + x := by
  intro h
  obtain ⟨s, hs, L, h1, h2⟩ := (mass_eq_twentyFour_iff ckmrv Γ).1 h
  obtain ⟨e, he⟩ := unique L₀ L hL₀ h1
  refine ⟨s, hs, e, fun γ => (h2 γ).trans ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, h3⟩
    exact ⟨e.symm v, (he _).2 (by rwa [e.apply_symm_apply]), by simpa using h3⟩
  · rintro ⟨v, hv, h3⟩
    exact ⟨e v, (he v).1 hv, h3⟩

end twentyFour

end FlatOrbifold
