/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Flat.Seven
import LeanHidden.Hypersurface
import LeanHidden.HypersurfaceEquality

/-!
# The first open question, part (b): the two constants

Context (true and complete): pure mathematics (spectral geometry). Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 10, question 1 (b): "A constant
`C < m*₇/π = 2.7767…` such that every `M` has a separating closed minimal hypersurface with
`|Σ| ≤ C V^{6/7}`, by Theorem 4.2 (b). The `E₇` torus shows that `C ≥ 2.6918` is necessary."

## Main statements

* `HasSeparatingMinimal n M C`: `M` has a separating closed minimal hypersurface with
  `|Σ| ≤ C V^{(n-1)/n}`.
* `massNumber_le_of_hasSeparatingMinimal`: then `m(M) ≤ π C`.
* `massNumber_lt_massBound_of_forall_hasSeparatingMinimal`: a constant `C < m*₇/π` for all `M` gives
  a bound below `m*₇`.
* `massBound_seven_div_pi`: `m*₇/π = 2.7767…`.
* `hasSeparatingMinimal_torus_E₇_iff`: the torus with the dual lattice `E₇` has such a hypersurface
  if and only if `C ≥ 2 · 2^{3/7} = 2.6918…`.
* `lt_of_forall_hasSeparatingMinimal`: so `C > 2.6918` is necessary.
-/

open MeasureTheory Set Bundle Manifold MetricMeasure FlatOrbifold
open scoped ContDiff

noncomputable section

universe w

/-- `S` is a separating closed minimal hypersurface of the Riemannian manifold `M`: it is not empty,
and it is the smooth boundary of a closed domain. -/
def IsSeparatingMinimal (n : ℕ) {M : Type w} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] (S : Set M) : Prop :=
  S.Nonempty ∧ IsHypersurface (𝓡 n) S ∧ IsMinimal (𝓡 n) S ∧
    ∃ D : Set M, IsDomainWithBoundary (𝓡 n) D S

/-- **`M` has a separating closed minimal hypersurface `Σ` with `|Σ| ≤ C V^{(n-1)/n}`.** Here `M` is
a closed Riemannian manifold with `Ric ≥ 0`. -/
def HasSeparatingMinimal (n : ℕ) (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (C : ℝ) : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M) (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsRiemannianManifold (𝓡 n) M), RicciNonneg (𝓡 n) M ∧ ∃ S : Set M,
      IsSeparatingMinimal n S ∧
        (vol (n - 1) M).real S ≤ C * (vol n M).real univ ^ ((n - 1) / n : ℝ)

/-- By Theorem 4.2 (b), `m(M) ≤ π C`. -/
theorem massNumber_le_of_hasSeparatingMinimal {n : ℕ} (hn : 0 < n) {M : Type w} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {C : ℝ} (h : HasSeparatingMinimal n M C) :
    massNumber n M ≤ Real.pi * C := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, hR, S, ⟨hne, hS, hmin, D, hD⟩, hC⟩ := h
  have hM : IsClosedRicciNonneg n M := ⟨i1, i2, i3, i4, i5, i6, i7, hR⟩
  have hV := Real.rpow_pos_of_pos hM.vol_real_univ_pos ((n - 1) / n : ℝ)
  refine (theorem_4_2_b hn hR hS hmin hne hD).trans ?_
  rw [div_le_iff₀ hV, mul_assoc]
  exact mul_le_mul_of_nonneg_left hC Real.pi_pos.le

/-- **Question 1 (b)**: a constant `C < m*₇/π` such that every closed `M⁷` with `Ric ≥ 0` has a
separating closed minimal hypersurface with `|Σ| ≤ C V^{6/7}` would give the explicit bound
`m ≤ π C < m*₇`. -/
theorem massNumber_lt_massBound_of_forall_hasSeparatingMinimal {C : ℝ}
    (hC : C < massBound 7 / Real.pi)
    (h : ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M],
      IsClosedRicciNonneg 7 M → HasSeparatingMinimal 7 M C) :
    Real.pi * C < massBound 7 ∧ ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M],
      IsClosedRicciNonneg 7 M → massNumber 7 M ≤ Real.pi * C :=
  ⟨by rwa [lt_div_iff₀' Real.pi_pos] at hC,
    fun M _ _ _ hM => massNumber_le_of_hasSeparatingMinimal (by norm_num) (h M hM)⟩

/-- `m*₇/π = 2.7767…`. -/
theorem massBound_seven_div_pi : massBound 7 / Real.pi ∈ Ioo (2.7767 : ℝ) 2.7768 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  obtain ⟨h3, h4⟩ := massBound_seven
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    linarith
  · rw [div_lt_iff₀ Real.pi_pos]
    linarith

/-- `2 · 2^{3/7} = 2.6918…`. -/
theorem two_mul_two_rpow_mem_Ioo : 2 * (2 : ℝ) ^ (3 / 7 : ℝ) ∈ Ioo (2.6918 : ℝ) 2.6919 := by
  have h1 : ((2 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (1.3459 : ℝ) < 2 ^ (3 / 7 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 7 (by positivity) (by rw [h1]; norm_num)
  have h3 : (2 : ℝ) ^ (3 / 7 : ℝ) < 1.34595 :=
    lt_of_pow_lt_pow_left₀ 7 (by norm_num) (by rw [h1]; norm_num)
  constructor <;> linarith

/-- **On a flat torus the constant is exactly `m/π`**: there is a separating closed minimal
hypersurface with `|Σ| ≤ C V^{(n-1)/n}` if and only if `m ≤ π C`. Two parallel fibres of a shortest
vector of the dual lattice have the least area. -/
theorem hasSeparatingMinimal_flatTorus_iff {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] {C : ℝ} :
    HasSeparatingMinimal n (Orbifold (translations L)) C ↔
      massNumber n (Orbifold (translations L)) ≤ Real.pi * C := by
  refine ⟨massNumber_le_of_hasSeparatingMinimal hn, fun h => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM := isClosedRicciNonneg_flatTorus L
  obtain ⟨⟨ξ, ⟨hξ, -⟩, hmin⟩, -⟩ := isLeast_minNorm (dual L)
  obtain ⟨i1, i2, i3, i4, i5, hR, -, hc, -, hS, hSm, hD⟩ :=
    exists_riemannian_flatTorus L hn hξ hmin (s := 0) (t := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hM.1, hM.2.1, i1, i2, i3, i4, i5, fun x v => (hR x v v).ge, _,
    ⟨hc.nonempty.mono subset_union_right, hS, hSm, _, hD⟩, ?_⟩
  have h1 := (theorem_4_2_equality_torus L hn hξ hmin (s := 0) (t := 1 / 2)
    (by norm_num) (by norm_num)).2
  rw [h1, div_le_iff₀ (Real.rpow_pos_of_pos hM.vol_real_univ_pos _), mul_assoc] at h
  exact le_of_mul_le_mul_left h Real.pi_pos

/-- **The torus with the dual lattice `E₇`**: `|Σ| ≤ C V^{6/7}` is possible for a separating closed
minimal hypersurface if and only if `C ≥ 2 · 2^{3/7}`. -/
theorem hasSeparatingMinimal_torus_E₇_iff (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7)))
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : HasGramMatrix (CartanMatrix.E 7) (dual L)) {C : ℝ} :
    HasSeparatingMinimal 7 (Orbifold (translations L)) C ↔ 2 * 2 ^ (3 / 7 : ℝ) ≤ C := by
  rw [hasSeparatingMinimal_flatTorus_iff (by norm_num), mass_torus_E₇ L hL,
    show 2 * Real.pi * (2 : ℝ) ^ (3 / 7 : ℝ) = Real.pi * (2 * 2 ^ (3 / 7 : ℝ)) by ring]
  exact mul_le_mul_iff_right₀ Real.pi_pos

/-- **`C ≥ 2.6918` is necessary** for a constant `C` such that every closed `M⁷` with `Ric ≥ 0` has
a separating closed minimal hypersurface with `|Σ| ≤ C V^{6/7}`. -/
theorem lt_of_forall_hasSeparatingMinimal {C : ℝ}
    (h : ∀ (M : Type) [MetricSpace M] [MeasurableSpace M] [BorelSpace M],
      IsClosedRicciNonneg 7 M → HasSeparatingMinimal 7 M C) : 2.6918 < C := by
  obtain ⟨L, i1, i2, hL, -⟩ := exists_mass_torus_E₇
  exact two_mul_two_rpow_mem_Ioo.1.trans_le
    ((hasSeparatingMinimal_torus_E₇_iff L hL).1 (h _ (isClosedRicciNonneg_flatTorus L)))

end
