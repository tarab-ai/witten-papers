import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module
/-! # The spectrum of the fermion blocks

Context: pure mathematics (linear algebra, counts of states). Nothing here concerns cryptography or
security.

Claim 6.3, first part: Lemma 5.3 of `papers/one-bound-state/one-bound-state.tex`, paragraph "Fermions".

At a zero of the potential the fermion matrix with `J₊ = 1/2` splits into blocks on `Hom_s ⊕ C_s ⊕
Hom_{s+1}`, `s = -1/2 - ζ`, where `Hom_s → C_s → Hom_{s+1}` is the linearised complex with the maps
`d₀`, `d₁`. The paper writes `2 × 2` blocks for the eigenvalues `κ` of `d₁ d₁†` and `d₀† d₀`; here
the whole matrix is used. The inequalities `h₀`, `h₁` are the consequences `κ' ≥ 4(1/2 + ζ)`, `κ ≥
4(1/2 - ζ)` of (5.2). For the matrices of the paper they are `Counts.Vac.norm_d₀_sq_ge` and
`Counts.Vac.norm_d₁_adjoint_sq_ge`.

* `fermion_spectrum`: an eigenvalue `l` belongs either to a class of `H¹`, and then `l = ζ`, or it
  satisfies `GoodMode ζ l`: `|l| > 1/2`, `l ≥ max(ζ, 1 - ζ)` if `l > 0`, `l ≤ -max(-ζ, 1 + ζ)` if `l
  < 0`.
* `fermion_spectrum'`: the two cases exclude each other.

`Lemma53.lean` applies this to the solutions. -/

namespace Counts

/-- The bounds of the paper for the eigenvalues which do not come from `H¹`. -/
def GoodMode (ζ l : ℝ) : Prop :=
  1 / 2 < |l| ∧ (0 < l → max ζ (1 - ζ) ≤ l) ∧ (l < 0 → l ≤ -max (-ζ) (1 + ζ))

theorem GoodMode.neg {ζ l : ℝ} (h : GoodMode (-ζ) (-l)) : GoodMode ζ l := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [abs_neg] at h1, fun hl => ?_, fun hl => ?_⟩
  · have := h3 (by linarith)
    rw [neg_neg, ← sub_eq_add_neg] at this; linarith
  · have := h2 (by linarith)
    rw [sub_neg_eq_add] at this; linarith

/-- The inequalities between real numbers: `κ' = (l - ζ)(l - 1 + ζ)`. -/
theorem goodMode_of_bounds {ζ l : ℝ} (h0 : 0 ≤ (l - ζ) * (l - 1 + ζ))
    (h1 : 4 * (1 / 2 + ζ) ≤ (l - ζ) * (l - 1 + ζ)) (hl : l ≠ ζ) : GoodMode ζ l := by
  rcases le_or_gt (-(1 / 2)) ζ with hζ | hζ
  · have h : ζ + 2 ≤ l ∨ l ≤ -1 - ζ := by
      by_contra! hc
      nlinarith [mul_pos (sub_pos.2 hc.1) (sub_pos.2 hc.2)]
    rcases h with h | h
    · exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self l),
        fun _ => max_le (by linarith) (by linarith), fun h' => by linarith⟩
    · have h2 : l < -(1 / 2) := by
        rcases h.lt_or_eq with h | h
        · linarith
        · rcases hζ.lt_or_eq with h' | h'
          · linarith
          · exact absurd (by linarith) hl
      refine ⟨lt_of_lt_of_le (by linarith) (neg_le_abs l), fun h' => by linarith, fun _ => ?_⟩
      rw [le_neg]; exact max_le (by linarith) (by linarith)
  · have h : 1 - ζ ≤ l ∨ l < ζ := by
      by_contra! hc
      have : ζ < l := lt_of_le_of_ne hc.2 (Ne.symm hl)
      nlinarith [mul_pos (sub_pos.2 this) (sub_pos.2 hc.1)]
    rcases h with h | h
    · exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self l), fun _ => max_le (by linarith) h,
        fun h' => by linarith⟩
    · refine ⟨lt_of_lt_of_le (by linarith) (neg_le_abs l), fun h' => by linarith, fun _ => ?_⟩
      rw [le_neg]; exact max_le (by linarith) (by linarith)

section Spectrum
variable {U₀ C U₁ : Type*}
  [NormedAddCommGroup U₀] [InnerProductSpace ℂ U₀] [FiniteDimensional ℂ U₀]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [FiniteDimensional ℂ C]
  [NormedAddCommGroup U₁] [InnerProductSpace ℂ U₁] [FiniteDimensional ℂ U₁]

open LinearMap (adjoint)

/-- `l` is an eigenvalue, with eigenvector `(u,c,v)`, of the fermion matrix of the paper on
`Hom_s ⊕ C_s ⊕ Hom_{s+1}`, `s = -1/2 - ζ`, `J₊ = 1/2`. -/
def IsFermionMode (d₀ : U₀ →ₗ[ℂ] C) (d₁ : C →ₗ[ℂ] U₁) (ζ l : ℝ) (u : U₀) (c : C) (v : U₁) : Prop :=
  (u, c, v) ≠ 0 ∧ ((1 - ζ : ℝ) : ℂ) • u + adjoint d₀ c = (l : ℂ) • u ∧
    d₀ u + (ζ : ℂ) • c + adjoint d₁ v = (l : ℂ) • c ∧
    d₁ c - ((1 + ζ : ℝ) : ℂ) • v = (l : ℂ) • v

theorem inner_self_eq_ofReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- The case `u ≠ 0`; only the first two equations are used. -/
theorem goodMode_of_ne_zero {d₀ : U₀ →ₗ[ℂ] C} {d₁ : C →ₗ[ℂ] U₁} (hd : d₁ ∘ₗ d₀ = 0) {ζ l : ℝ}
    (h₀ : ∀ u, 4 * (1 / 2 + ζ) * ‖u‖ ^ 2 ≤ ‖d₀ u‖ ^ 2) {u : U₀} {c : C} {v : U₁}
    (ha : ((1 - ζ : ℝ) : ℂ) • u + adjoint d₀ c = (l : ℂ) • u)
    (hb : d₀ u + (ζ : ℂ) • c + adjoint d₁ v = (l : ℂ) • c) (hu : u ≠ 0) :
    GoodMode ζ l ∧ l ≠ ζ := by
  have hd' : adjoint d₀ (adjoint d₁ v) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.adjoint_comp, hd, map_zero, LinearMap.zero_apply]
  have h1 : adjoint d₀ c = ((l - 1 + ζ : ℝ) : ℂ) • u := by
    rw [← sub_eq_iff_eq_add'.2 ha.symm]; push_cast; module
  have h2 : d₀ u = ((l - ζ : ℝ) : ℂ) • c - adjoint d₁ v := by
    have : d₀ u = (l : ℂ) • c - (ζ : ℂ) • c - adjoint d₁ v := by rw [← hb]; abel
    rw [this]; push_cast; module
  have h3 : adjoint d₀ (d₀ u) = (((l - ζ) * (l - 1 + ζ) : ℝ) : ℂ) • u := by
    rw [h2, map_sub, map_smul, hd', h1, sub_zero, smul_smul]; push_cast; rfl
  have h4 : ‖d₀ u‖ ^ 2 = (l - ζ) * (l - 1 + ζ) * ‖u‖ ^ 2 := by
    have := LinearMap.adjoint_inner_left d₀ u (d₀ u)
    rw [h3, inner_smul_left, inner_self_eq_ofReal, inner_self_eq_ofReal,
      Complex.conj_ofReal] at this
    exact_mod_cast this.symm
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  have h5 : 0 ≤ (l - ζ) * (l - 1 + ζ) := by
    have : 0 ≤ (l - ζ) * (l - 1 + ζ) * ‖u‖ ^ 2 := h4 ▸ sq_nonneg _
    exact nonneg_of_mul_nonneg_left this hn
  have h6 : 4 * (1 / 2 + ζ) ≤ (l - ζ) * (l - 1 + ζ) :=
    le_of_mul_le_mul_right ((h₀ u).trans_eq h4) hn
  suffices hl : l ≠ ζ from ⟨goodMode_of_bounds h5 h6 hl, hl⟩
  rintro rfl
  have h7 : d₀ u = 0 := by
    rw [sub_self, zero_mul, zero_mul] at h4
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  have h8 := LinearMap.adjoint_inner_left d₀ u c
  rw [h7, inner_zero_right, h1, inner_smul_left, inner_self_eq_ofReal, Complex.conj_ofReal] at h8
  have h9 : (l - 1 + l) * ‖u‖ ^ 2 = 0 := by exact_mod_cast h8
  have h10 : l - 1 + l = 0 := (mul_eq_zero.1 h9).resolve_right hn.ne'
  rw [sub_self, zero_mul] at h6
  linarith

/-- `fermion_spectrum` with the addition that the two cases exclude each other: `l = ζ` occurs only
for the vectors in `ker d₁ ∩ ker d₀†`. -/
theorem fermion_spectrum' (d₀ : U₀ →ₗ[ℂ] C) (d₁ : C →ₗ[ℂ] U₁) (hd : d₁ ∘ₗ d₀ = 0) {ζ : ℝ}
    (h₀ : ∀ u, 4 * (1 / 2 + ζ) * ‖u‖ ^ 2 ≤ ‖d₀ u‖ ^ 2)
    (h₁ : ∀ v, 4 * (1 / 2 - ζ) * ‖v‖ ^ 2 ≤ ‖adjoint d₁ v‖ ^ 2)
    {l : ℝ} {u : U₀} {c : C} {v : U₁} (h : IsFermionMode d₀ d₁ ζ l u c v) :
    (u = 0 ∧ v = 0 ∧ d₁ c = 0 ∧ adjoint d₀ c = 0 ∧ l = ζ) ∨ (GoodMode ζ l ∧ l ≠ ζ) := by
  obtain ⟨hne, ha, hb, hc⟩ := h
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · subst hu hv
      left
      simp only [map_zero, smul_zero, zero_add, add_zero, sub_zero] at ha hb hc
      have hc0 : c ≠ 0 := fun h => hne (by rw [h]; rfl)
      refine ⟨rfl, rfl, hc, ha, ?_⟩
      have := smul_left_injective ℂ hc0 hb
      exact_mod_cast this.symm
    · right
      refine (goodMode_of_ne_zero (d₀ := adjoint d₁) (d₁ := adjoint d₀) (ζ := -ζ) (l := -l)
        (c := -c) (v := u) ?_ (fun v => ?_) ?_ ?_ hv).imp GoodMode.neg
        fun h hl => h (congrArg _ hl)
      · rw [← LinearMap.adjoint_comp, hd, map_zero]
      · simpa [sub_eq_add_neg] using h₁ v
      · rw [LinearMap.adjoint_adjoint, map_neg]
        have : d₁ c = (l : ℂ) • v + ((1 + ζ : ℝ) : ℂ) • v := by rw [← hc]; abel
        rw [this]; push_cast; module
      · rw [LinearMap.adjoint_adjoint]
        have : d₀ u = (l : ℂ) • c - (ζ : ℂ) • c - adjoint d₁ v := by rw [← hb]; abel
        rw [this]; push_cast; module
  · exact .inr (goodMode_of_ne_zero hd h₀ ha hb hu)

/-- The eigenvalues of the fermion matrix. `h₀`, `h₁` are the bounds from (5.2). -/
theorem fermion_spectrum (d₀ : U₀ →ₗ[ℂ] C) (d₁ : C →ₗ[ℂ] U₁) (hd : d₁ ∘ₗ d₀ = 0) {ζ : ℝ}
    (h₀ : ∀ u, 4 * (1 / 2 + ζ) * ‖u‖ ^ 2 ≤ ‖d₀ u‖ ^ 2)
    (h₁ : ∀ v, 4 * (1 / 2 - ζ) * ‖v‖ ^ 2 ≤ ‖adjoint d₁ v‖ ^ 2)
    {l : ℝ} {u : U₀} {c : C} {v : U₁} (h : IsFermionMode d₀ d₁ ζ l u c v) :
    (u = 0 ∧ v = 0 ∧ d₁ c = 0 ∧ adjoint d₀ c = 0 ∧ l = ζ) ∨ GoodMode ζ l :=
  (fermion_spectrum' d₀ d₁ hd h₀ h₁ h).imp_right And.left
end Spectrum
end Counts
