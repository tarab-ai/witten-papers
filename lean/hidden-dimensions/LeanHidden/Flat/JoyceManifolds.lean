/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.RescaleRicciFlat
import LeanHidden.RicciFlat.Main
import LeanHidden.Convergence
import LeanHidden.Flat.Density
import LeanHidden.Flat.Eight
import LeanHidden.Flat.Joyce
import LeanHidden.G2.Bonan
import LeanHidden.G2.QuotedCones
import LeanHidden.G2.Rescale

/-!
# Manifolds near flat orbifolds

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Proposition 7.4, Remark 3.7 and the row "singular
limits" of Section 8.2.

* Proposition 7.4: there are closed `7`-manifolds with holonomy `G₂` whose values of `m` come
  arbitrarily close to `2π · 3^(-1/14) = 5.80897…`; so the supremum of `m` over these manifolds lies
  between `5.8089` and `8.72345852`.
* Remark 3.7: closed `8`-manifolds with `Ric ≥ 0` which converge without collapse to a flat orbifold
  with a non-trivial rotation part have `m < 2π√2` near the limit. The theorem covers every such
  family. That Joyce's manifolds with holonomy `Spin(7)` from `T⁸ / Γ` are such a family is a
  theorem of Joyce, and it is not stated here.
* Section 8.2: a singular limit of closed manifolds with holonomy `G₂` and volume `1` can have
  `m > 5.8089`, namely Joyce's orbifold, scaled to the volume `1`.

## What is quoted

* `JoyceResolution`: Joyce's theorem, for his first group and all flat metrics `∑ aᵢ² dxᵢ²`.
* `ColdingVolume` (`LeanHidden/Common.lean`), `CheegerColdingEigenvalue`
  (`LeanHidden/Convergence.lean`), `ViazovskaFunction` (`LeanHidden/Flat/Eight.lean`).

The upper bound in Proposition 7.4 is Theorem 6.1 for closed Ricci-flat `7`-manifolds.

## Main statements

* `eventually_mass_lt_eight`: Remark 3.7.
* `exists_closedG2_mass_near`, `sSup_mass_g2`: Proposition 7.4.
* `joyceForm_preserves_g2Form`: Joyce's group preserves the `3`-form of `G₂`.
* `exists_isSingularG2Limit`: a compact non-collapsed limit with a singular point can be scaled to
  the volume `1`, together with the manifolds.
* `exists_isSingularG2Limit_mass`: the lower bound of the row "singular limits".
-/

open MeasureTheory Filter Set MetricMeasure
open scoped Topology ENNReal Real

namespace FlatOrbifold

universe w w'

/-- **Remark 3.7.** If closed 8-manifolds with `Ric ≥ 0` converge without collapse to a flat
orbifold with a non-trivial rotation part, then `m < 2π√2` near the limit. (By a theorem of Joyce,
which is not used here, manifolds with
holonomy `Spin(7)` from `T⁸ / Γ` are such a family.) -/
theorem eventually_mass_lt_eight (viazovska : ViazovskaFunction)
    (colding : ColdingVolume.{w, 0} 8) (cheeger_colding : CheegerColdingEigenvalue.{w, 0} 8)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 8) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 8)))
    [IsCrystallographic Γ] (h : ∃ γ ∈ Γ, γ.linearIsometryEquiv ≠ 1)
    (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (f : ∀ i, M i → Orbifold Γ) (ε : ℕ → ℝ) (v : ℝ≥0∞)
    (hM : ∀ i, IsClosedRicciNonneg 8 (M i)) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv : 0 < v)
    (hvol : ∀ i, v ≤ vol 8 (M i) univ) :
    ∀ᶠ i in atTop, massNumber 8 (M i) < 2 * π * √2 :=
  (tendsto_massNumber colding cheeger_colding hM hε hf hv hvol).eventually_lt_const
    (mass_lt_eight viazovska Γ h)

/-- Quoted: D. D. Joyce, *Compact Riemannian 7-manifolds with holonomy `G₂`. I, II*, J. Differential
Geom. 43 (1996): the orbifold `T⁷ / Γ` of the group with the generators `α, β, γ`, with any of the
flat metrics `∑ aᵢ² dxᵢ²`, has resolutions with metrics of holonomy `G₂` that converge to it, with a
positive lower bound for the volumes. -/
def JoyceResolution : Prop :=
  ∀ (a : Fin 7 → ℝ) (ha : ∀ i, 0 < a i), haveI := isCrystallographic_joyceGroup ha
    ∃ (M : ℕ → Type w) (_ : ∀ i, MetricSpace (M i)) (f : ∀ i, M i → Orbifold (joyceGroup a))
      (ε : ℕ → ℝ), (∀ i, IsClosedG2 (M i)) ∧ Tendsto ε atTop (𝓝 0) ∧
        (∀ i, IsApproxIsometry (ε i) (f i)) ∧ ∃ v > 0, ∀ i, letI := borel (M i)
          haveI : BorelSpace (M i) := ⟨rfl⟩
          v ≤ vol 7 (M i) univ

/-- Joyce's group preserves the `3`-form of `G₂`. -/
theorem joyceForm_preserves_g2Form {a : Fin 7 → ℝ}
    {g : EuclideanSpace ℝ (Fin 7) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 7)} (hg : g ∈ joyceGroup a) :
    (g.linearIsometryEquiv : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)) ∈ g2 := by
  obtain ⟨p, k, hk⟩ := mem_joyceGroup.1 hg
  intro u v w
  have h0 : ∀ p : Fin 8, ∀ z ∈ g2Triples,
      joyceSign₈ p z.1 * joyceSign₈ p z.2.1 * joyceSign₈ p z.2.2.1 = 1 := by decide
  rw [g2Form, g2Form]
  refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
  have h1 : (joyceSign₈ p z.1 * joyceSign₈ p z.2.1 * joyceSign₈ p z.2.2.1 : ℝ) = 1 := by
    exact_mod_cast h0 p z hz
  have h2 (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
      (g.linearIsometryEquiv : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)) x i =
        joyceSign₈ p i * x i := hk.linear x i
  simp only [h2, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  linear_combination ((z.2.2.2 : ℝ) * (u z.1 * v z.2.1 * w z.2.2.1 - u z.1 * v z.2.2.1 * w z.2.1 -
    u z.2.1 * v z.1 * w z.2.2.1 + u z.2.1 * v z.2.2.1 * w z.1 + u z.2.2.1 * v z.1 * w z.2.1 -
    u z.2.2.1 * v z.2.1 * w z.1)) * h1

/-- **Proposition 7.4, the lower bound.** -/
theorem exists_closedG2_mass_near (joyce : JoyceResolution.{0})
    (colding : ColdingVolume.{0, 0} 7) (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M), IsClosedG2 M ∧
      |massNumber 7 M - 2 * π * 3 ^ (-(1 / 14) : ℝ)| < ε := by
  obtain ⟨M, _, f, δ, hM, hδ, hf, v, hv, hvol⟩ := joyce joyceMetric joyceMetric_pos
  let (i : ℕ) : MeasurableSpace (M i) := borel (M i)
  have (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩
  have h1 := tendsto_massNumber colding cheeger_colding
    (fun i => (bonanTorsionFree _ (hM i).isClosedTorsionFreeG2).isClosedRicciNonneg le_rfl)
    hδ hf hv hvol
  rw [mass_joyce] at h1
  obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.1 h1) ε hε).exists
  exact ⟨M i, inferInstance, inferInstance, inferInstance, hM i, by rwa [Real.dist_eq] at hi⟩

/-- **Proposition 7.4.** The upper bound is Theorem 6.1. -/
theorem sSup_mass_g2 (joyce : JoyceResolution.{0})
    (colding : ColdingVolume.{0, 0} 7) (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) :
    5.8089 ≤ sSup {m : ℝ | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M)
      (_ : BorelSpace M), IsClosedG2 M ∧ massNumber 7 M = m} ∧
    sSup {m : ℝ | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M)
      (_ : BorelSpace M), IsClosedG2 M ∧ massNumber 7 M = m} ≤ 8.72345852 := by
  have h1 : ∀ m ∈ {m : ℝ | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M)
      (_ : BorelSpace M), IsClosedG2 M ∧ massNumber 7 M = m}, m ≤ 8.72345852 := by
    rintro _ ⟨M, _, _, _, hM, rfl⟩
    exact (RicciFlat.theorem_6_1 (bonanTorsionFree M hM.isClosedTorsionFreeG2)).2
  obtain ⟨M, _, _, _, hM, h2⟩ := exists_closedG2_mass_near joyce colding cheeger_colding
    (sub_pos.2 lt_mass_joyce)
  have h3 : massNumber 7 M ∈ {m : ℝ | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M)
      (_ : BorelSpace M), IsClosedG2 M ∧ massNumber 7 M = m} := ⟨M, _, _, _, hM, rfl⟩
  refine ⟨le_trans ?_ (le_csSup ⟨_, h1⟩ h3), csSup_le ⟨_, h3⟩ h1⟩
  linarith [(abs_lt.1 h2).1]

end FlatOrbifold

/-! ### The row "singular limits" -/

/-- **Singular limits of volume `1`**: if closed manifolds with holonomy group `G₂` converge without
collapse to a compact space `X` with a singular point, then `X` and the manifolds can be scaled to
the volume `1`, and the number `m` of `X` does not change. -/
theorem exists_isSingularG2Limit (colding : ColdingVolume.{0, 0} 7) {M : ℕ → Type}
    [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {X : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {f : ∀ i, M i → X}
    {ε : ℕ → ℝ} {v : ℝ≥0∞} (hM : ∀ i, IsClosedG2 (M i)) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv : 0 < v) (hvol : ∀ i, v ≤ vol 7 (M i) univ)
    (hx : ∃ x : X, ¬ IsRegularPoint 7 x) :
    ∃ (X' : Type) (_ : MetricSpace X') (_ : MeasurableSpace X') (_ : BorelSpace X'),
      IsSingularG2Limit X' ∧ vol 7 X' univ = 1 ∧ massNumber 7 X' = massNumber 7 X := by
  have hM' : ∀ i, IsClosedRicciNonneg 7 (M i) := fun i =>
    (bonanTorsionFree _ (hM i).isClosedTorsionFreeG2).isClosedRicciNonneg le_rfl
  -- the volumes converge to a positive number
  have h1 := tendsto_vol_univ colding hM' hε hf hv hvol
  have hX := vol_univ_ne_top colding hM' hε hf hv hvol
  have hM1 : ∀ i, vol 7 (M i) univ ≠ ∞ := fun i =>
    have := (hM' i).isFiniteMeasure_vol
    measure_ne_top _ _
  have hV : ∀ i, 0 < (vol 7 (M i)).real univ := fun i =>
    ENNReal.toReal_pos (hv.trans_le (hvol i)).ne' (hM1 i)
  have hV0 : 0 < (vol 7 X).real univ :=
    ENNReal.toReal_pos (hv.trans_le (ge_of_tendsto' h1 hvol)).ne' hX
  -- the factors `vol ^ (-1/7)`
  have key : ∀ V : ℝ, 0 < V → (V ^ (-(1 / 7) : ℝ)) ^ 7 * V = 1 := fun V hV => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hV.ne']
  set c : ℝ := (vol 7 X).real univ ^ (-(1 / 7) : ℝ)
  set a : ℕ → ℝ := fun i => (vol 7 (M i)).real univ ^ (-(1 / 7) : ℝ)
  have hc : Fact (0 < c) := ⟨Real.rpow_pos_of_pos hV0 _⟩
  have ha : ∀ i, Fact (0 < a i) := fun i => ⟨Real.rpow_pos_of_pos (hV i) _⟩
  have hac : Tendsto a atTop (𝓝 c) :=
    ((ENNReal.tendsto_toReal hX).comp h1).rpow_const (Or.inl hV0.ne')
  have hvol1 : ∀ {N : Type} [MetricSpace N] [MeasurableSpace N] [BorelSpace N] (b : ℝ)
      [Fact (0 < b)], b ^ 7 * (vol 7 N).real univ = 1 → vol 7 (Rescaled b N) univ = 1 :=
    fun {N} _ _ _ b hb h => by
      rwa [← (massNumber_of_homothety (by norm_num) (toRescaled b N) hb.out Rescaled.dist_eq).1,
        measureReal_def, ENNReal.toReal_eq_one_iff] at h
  obtain ⟨x, hx⟩ := hx
  refine ⟨Rescaled c X, inferInstance, inferInstance, inferInstance,
    ⟨inferInstanceAs (CompactSpace X), ⟨toRescaled c X x, mt Rescaled.isRegularPoint_iff.1 hx⟩,
    fun i => Rescaled (a i) (M i), inferInstance, inferInstance, inferInstance, _, _,
    fun i => (hM i).rescaled, fun i => hvol1 _ (key _ (hV i)), ?_,
    fun i => (hf i).rescaled (D := Metric.diam (univ : Set X)) (fun b b' =>
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ b) (mem_univ b')) (a i) c⟩,
    hvol1 _ (key _ hV0),
    (massNumber_of_homothety (by norm_num) (toRescaled c X) hc.out Rescaled.dist_eq).2.2⟩
  have h2 := (hε.const_mul c).add (((tendsto_const_nhds (x := c)).sub hac).abs.mul
    (hε.const_add (Metric.diam (univ : Set X))))
  simpa using h2

open FlatOrbifold in
/-- **The row "singular limits" of Section 8.2, the lower bound**: Joyce's flat orbifold with the
volume `1` is such a limit, and its number is `m = 2π · 3^(-1/14) = 5.80897…`. The convergence of
the eigenvalues is not needed: `m` is known for the orbifold itself. -/
theorem exists_isSingularG2Limit_mass (joyce : FlatOrbifold.JoyceResolution.{0})
    (colding : ColdingVolume.{0, 0} 7) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X),
      IsSingularG2Limit X ∧ 5.8089 < massNumber 7 X := by
  obtain ⟨M, _, f, δ, hM, hδ, hf, v, hv, hvol⟩ := joyce joyceMetric joyceMetric_pos
  let (i : ℕ) : MeasurableSpace (M i) := borel (M i)
  have (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩
  obtain ⟨g, hg, h1, h2⟩ := exists_fixed_joyceGroup joyceMetric
  obtain ⟨X, _, _, _, h4, -, h5⟩ := exists_isSingularG2Limit colding hM hδ hf hv hvol
    ⟨_, not_isRegularPoint_mk _ hg h1 h2⟩
  exact ⟨X, inferInstance, inferInstance, inferInstance, h4,
    (lt_mass_joyce.trans_eq mass_joyce.symm).trans_eq h5.symm⟩
