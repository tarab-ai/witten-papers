/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Rayleigh
import Geomlib.Spectral.FirstEigenvalue

/-!
# A flat orbifold as a metric space

Context (true and complete): pure mathematics, spectral geometry.

Let `Γ` be a crystallographic group of the Euclidean space `E`. The orbifold `E / Γ` is a compact
metric space: the distance of two points is the distance of the orbits. The points of `E` which are
fixed only by `1 ∈ Γ` have a neighbourhood on which the projection `E → E / Γ` is an isometry, and
the other points are a null set. So the Hausdorff measure of `E / Γ` is the image of Lebesgue
measure on a fundamental domain, the local Lipschitz constant of a function on `E / Γ` is the norm
of the derivative of the function on `E`, almost everywhere, and the lowest eigenvalue of the metric
measure space `E / Γ` is the eigenvalue `λ₁` of the Laplace operator on invariant functions.

## Main definitions

* `FlatOrbifold.Orbifold Γ`, `FlatOrbifold.Orbifold.mk Γ`: the space `E / Γ` and the projection.

## Main statements

* `FlatOrbifold.Orbifold.exists_dist_mk_eq`: the distance of the orbits is attained.
* `FlatOrbifold.Orbifold.exists_isometry_ball`: the projection is an isometry near a point which is
  fixed only by `1`.
* `FlatOrbifold.vol_orbifold`: the volume is the image of Lebesgue measure on a fundamental domain.
* `FlatOrbifold.vol_real_univ_orbifold`: the total volume.
* `MetricMeasure.lipAt_eq_enorm_fderiv`: the local Lipschitz constant and the derivative.
* `FlatOrbifold.firstEigenvalue_orbifold`: the lowest eigenvalue as an infimum of Rayleigh quotients
  is the eigenvalue `λ₁` of the list.
-/

open Module Set Metric Filter MeasureTheory MetricMeasure
open scoped Topology RealInnerProductSpace Pointwise ENNReal NNReal

/-! ### The local Lipschitz constant of a differentiable function -/

/-- The local Lipschitz constant of a differentiable function is the norm of the derivative. -/
theorem MetricMeasure.lipAt_eq_enorm_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} (h : DifferentiableAt ℝ u x) : lipAt u x = ‖fderiv ℝ u x‖ₑ := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => lipAt_le_of_eventually ?_
    have h1 := h.hasFDerivAt.isLittleO.bound (NNReal.coe_pos.2 hε)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with y hy
    have h2 : ‖u y - u x‖ ≤ (‖fderiv ℝ u x‖ + ε) * ‖y - x‖ := by
      calc ‖u y - u x‖ = ‖(u y - u x - fderiv ℝ u x (y - x)) + fderiv ℝ u x (y - x)‖ := by
            rw [sub_add_cancel]
        _ ≤ ε * ‖y - x‖ + ‖fderiv ℝ u x‖ * ‖y - x‖ :=
            (norm_add_le _ _).trans (add_le_add hy ((fderiv ℝ u x).le_opNorm _))
        _ = _ := by ring
    rw [eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (norm_nonneg _) ε.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
    have h1 : lipAt u x < lipAt u x + ε :=
      ENNReal.lt_add_right hfin.ne (by exact_mod_cast hε.ne')
    have hne : lipAt u x + ε ≠ ∞ := ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.coe_ne_top⟩
    have h2 : ∀ᶠ y in 𝓝 x, ‖u y - u x‖ ≤ (lipAt u x + ε).toReal * ‖y - x‖ := by
      have h3 := eventually_nhdsWithin_iff.1 (eventually_lt_of_limsup_lt h1)
      filter_upwards [h3] with y hy
      rcases eq_or_ne y x with rfl | hyx
      · simp
      · have h4 := (hy hyx).le
        rw [ENNReal.div_le_iff (edist_pos.2 hyx).ne' (edist_ne_top _ _), eDist_eq_eNorm_sub] at h4
        have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top hne eNorm_ne_top) h4
        rwa [ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm] at h5
    have h3 := h.hasFDerivAt.le_of_lip' ENNReal.toReal_nonneg h2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_of_le_toReal h3

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The space `O = E / Γ`. -/
def Orbifold (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : Type _ := MulAction.orbitRel.Quotient Γ E

namespace Orbifold

variable (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E))

/-- The projection `E → E / Γ`. -/
noncomputable def mk (x : E) : Orbifold Γ := Quotient.mk (MulAction.orbitRel Γ E) x

theorem mk_surjective : Function.Surjective (mk Γ) := Quotient.exists_rep

instance : Nonempty (Orbifold Γ) := ⟨mk Γ 0⟩

variable {Γ}

theorem mk_eq_mk {x y : E} : mk Γ x = mk Γ y ↔ ∃ γ : Γ, γ • y = x :=
  Quotient.eq.trans MulAction.orbitRel_apply

theorem mk_smul (γ : Γ) (x : E) : mk Γ (γ • x) = mk Γ x := mk_eq_mk.2 ⟨γ, rfl⟩

theorem mk_apply {γ : E ≃ᵃⁱ[ℝ] E} (hγ : γ ∈ Γ) (x : E) : mk Γ (γ x) = mk Γ x :=
  mk_smul ⟨γ, hγ⟩ x

/-! ### The distance -/

theorem bddBelow_dist (x y : E) : BddBelow (range fun γ : Γ => dist x (γ • y)) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact dist_nonneg⟩

theorem iInf_dist_smul_smul (δ ε : Γ) (x y : E) :
    ⨅ γ : Γ, dist (δ • x) (γ • ε • y) = ⨅ γ : Γ, dist x (γ • y) := by
  refine (Equiv.iInf_congr ((Equiv.mulLeft δ).trans (Equiv.mulRight ε⁻¹)) fun γ => ?_).symm
  change dist (δ • x) ((δ * γ * ε⁻¹) • ε • y) = dist x (γ • y)
  rw [mul_smul, inv_smul_smul, mul_smul, dist_smul]

variable [FiniteDimensional ℝ E] [IsCrystallographic Γ]

theorem finite_dist_le (x y : E) (r : ℝ) : {γ : Γ | dist x (γ • y) ≤ r}.Finite := by
  have h1 := finite_norm_apply_zero_le Γ (‖x‖ + r + ‖y‖)
  refine Set.Finite.of_finite_image (h1.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨γ, hγ, rfl⟩
  refine ⟨γ.2, ?_⟩
  have h2 := dist_triangle4 0 x (γ • y) (γ • (0 : E))
  rw [dist_smul, dist_zero_left, dist_zero_left, dist_zero_right] at h2
  have h3 : dist x (γ • y) ≤ r := hγ
  change ‖γ • (0 : E)‖ ≤ _
  linarith

/-- The infimum of the distances is attained. -/
theorem exists_dist_eq_iInf (x y : E) :
    ∃ γ : Γ, dist x (γ • y) = ⨅ γ : Γ, dist x (γ • y) := by
  have h1 := finite_dist_le (Γ := Γ) x y (dist x y)
  obtain ⟨γ, hγ, hmin⟩ := h1.exists_minimalFor (fun γ : Γ => dist x (γ • y)) _
    ⟨1, by simp⟩
  refine ⟨γ, le_antisymm (le_ciInf fun δ => ?_) (ciInf_le (bddBelow_dist x y) γ)⟩
  by_contra h2
  push Not at h2
  exact absurd (hmin (h2.le.trans hγ) h2.le) (not_le.2 h2)

variable (Γ) in
/-- The distance of `E / Γ` is the distance of the orbits. -/
noncomputable instance : MetricSpace (Orbifold Γ) where
  dist := Quotient.lift₂ (fun x y : E => ⨅ γ : Γ, dist x (γ • y)) fun a b c d hac hbd => by
    obtain ⟨δ, rfl⟩ := MulAction.orbitRel_apply.1 hac
    obtain ⟨ε, rfl⟩ := MulAction.orbitRel_apply.1 hbd
    exact iInf_dist_smul_smul δ ε c d
  dist_self := by
    refine Quotient.ind fun x => le_antisymm ?_ (Real.iInf_nonneg fun _ => dist_nonneg)
    exact (ciInf_le (bddBelow_dist x x) 1).trans_eq (by simp)
  dist_comm := by
    refine Quotient.ind₂ fun x y => ?_
    refine (Equiv.inv Γ).surjective.iInf_congr _ fun γ => ?_
    change dist y (γ⁻¹ • x) = dist x (γ • y)
    rw [← dist_smul γ, smul_inv_smul, dist_comm]
  dist_triangle := by
    refine Quotient.ind fun x => Quotient.ind₂ fun y z => ?_
    obtain ⟨γ, hγ⟩ := exists_dist_eq_iInf (Γ := Γ) x y
    obtain ⟨δ, hδ⟩ := exists_dist_eq_iInf (Γ := Γ) y z
    change ⨅ γ : Γ, dist x (γ • z) ≤ (⨅ γ : Γ, dist x (γ • y)) + ⨅ γ : Γ, dist y (γ • z)
    rw [← hγ, ← hδ]
    refine (ciInf_le (bddBelow_dist x z) (γ * δ)).trans ?_
    refine (dist_triangle _ (γ • y) _).trans_eq ?_
    rw [mul_smul, dist_smul]
  eq_of_dist_eq_zero := by
    intro a b h
    obtain ⟨x, rfl⟩ := mk_surjective Γ a
    obtain ⟨y, rfl⟩ := mk_surjective Γ b
    obtain ⟨γ, hγ⟩ := exists_dist_eq_iInf (Γ := Γ) x y
    exact mk_eq_mk.2 ⟨γ, (dist_eq_zero.1 (hγ.trans h)).symm⟩

theorem dist_mk (x y : E) : dist (mk Γ x) (mk Γ y) = ⨅ γ : Γ, dist x (γ • y) := rfl

/-- The distance of two orbits is attained. -/
theorem exists_dist_mk_eq (x y : E) : ∃ γ : Γ, dist (mk Γ x) (mk Γ y) = dist x (γ • y) :=
  (exists_dist_eq_iInf x y).imp fun _ h => h.symm

theorem dist_mk_le (x y : E) (γ : Γ) : dist (mk Γ x) (mk Γ y) ≤ dist x (γ • y) :=
  ciInf_le (bddBelow_dist x y) γ

variable (Γ) in
theorem lipschitzWith_mk : LipschitzWith 1 (mk Γ) :=
  LipschitzWith.mk_one fun x y => by simpa using dist_mk_le (Γ := Γ) x y 1

variable (Γ) in
theorem continuous_mk : Continuous (mk Γ) := (lipschitzWith_mk Γ).continuous

/-- The image of a ball is a ball. -/
theorem image_mk_ball (x : E) (r : ℝ) : mk Γ '' ball x r = ball (mk Γ x) r := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 := (lipschitzWith_mk Γ).dist_le_mul y x
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans_lt hy
  · obtain ⟨y, rfl⟩ := mk_surjective Γ q
    intro hy
    obtain ⟨γ, hγ⟩ := exists_dist_mk_eq (Γ := Γ) x y
    refine ⟨γ • y, ?_, mk_smul γ y⟩
    rw [mem_ball, dist_comm, ← hγ, dist_comm]
    exact hy

instance : CompactSpace (Orbifold Γ) := by
  obtain ⟨R, hR⟩ := exists_norm_apply_le Γ
  refine ⟨?_⟩
  have h1 : (univ : Set (Orbifold Γ)) = mk Γ '' closedBall 0 R := by
    refine (eq_univ_of_forall fun q => ?_).symm
    obtain ⟨x, rfl⟩ := mk_surjective Γ q
    obtain ⟨γ, hγ, h2⟩ := hR x
    exact ⟨γ x, by simpa using h2, mk_apply hγ x⟩
  rw [h1]
  exact (isCompact_closedBall 0 R).image (continuous_mk Γ)

noncomputable instance : MeasurableSpace (Orbifold Γ) := borel _

instance : BorelSpace (Orbifold Γ) := ⟨rfl⟩

/-! ### Points without stabiliser -/

/-- **The projection is an isometry near a point which is fixed only by `1`.** The other points of
the orbit of a point `z` of the ball are farther away than `z`. -/
theorem exists_isometry_ball {x : E} (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (mk Γ y) (mk Γ z) = dist y z ∧
      ∀ γ : Γ, γ ≠ 1 → dist y z < dist y (γ • z) := by
  have hx' (γ : Γ) (hγ : γ ≠ 1) : γ • x ≠ x :=
    hx γ γ.2 fun h => hγ (Subtype.ext h)
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ γ : Γ, γ ≠ 1 → δ ≤ dist x (γ • x) := by
    have hfin : {γ : Γ | dist x (γ • x) ≤ 1 ∧ γ ≠ 1}.Finite :=
      (finite_dist_le x x 1).subset fun γ hγ => hγ.1
    rcases eq_empty_or_nonempty {γ : Γ | dist x (γ • x) ≤ 1 ∧ γ ≠ 1} with h | h
    · refine ⟨1, one_pos, fun γ hγ => ?_⟩
      by_contra h2
      push Not at h2
      exact (h ▸ (⟨h2.le, hγ⟩ : γ ∈ {γ : Γ | dist x (γ • x) ≤ 1 ∧ γ ≠ 1}) : γ ∈ (∅ : Set Γ))
    · obtain ⟨γ₀, ⟨h2, h3⟩, hmin⟩ := hfin.exists_minimalFor (fun γ : Γ => dist x (γ • x)) _ h
      refine ⟨dist x (γ₀ • x), dist_pos.2 (hx' γ₀ h3).symm, fun γ hγ => ?_⟩
      by_contra h4
      push Not at h4
      exact absurd (hmin ⟨h4.le.trans h2, hγ⟩ h4.le) (not_le.2 h4)
  refine ⟨δ / 4, by positivity, fun y hy z hz => ?_⟩
  have h2 (γ : Γ) (hγ : γ ≠ 1) : dist y z < dist y (γ • z) := by
    have h3 := dist_triangle4 x y (γ • z) (γ • x)
    have h4 := dist_triangle_right y z x
    rw [dist_smul, dist_comm x y] at h3
    rw [mem_ball] at hy hz
    linarith [h1 γ hγ]
  refine ⟨le_antisymm (by simpa using dist_mk_le (Γ := Γ) y z 1) (le_ciInf fun γ => ?_), h2⟩
  by_cases hγ : γ = 1
  · rw [hγ, one_smul]
  · exact (h2 γ hγ).le

/-- Punctured neighbourhoods, at a point which is fixed only by `1`. -/
theorem map_mk_nhdsNE {x : E} (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) :
    map (mk Γ) (𝓝[≠] x) = 𝓝[≠] (mk Γ x) := by
  obtain ⟨r, hr, h⟩ := exists_isometry_ball hx
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) fun s hs => ?_
  · exact (continuous_mk Γ).continuousAt.mono_left nhdsWithin_le_nhds
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin]
      with y hy hyx h1
    have h2 := (h y hy x (mem_ball_self hr)).1
    rw [h1, dist_self] at h2
    exact hyx (dist_eq_zero.1 h2.symm)
  · obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (mem_map.1 hs)
    refine Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, ?_⟩
    rintro q ⟨hq, hqx⟩
    rw [← image_mk_ball] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    exact h1 ⟨hy, fun h2 => hqx (congrArg (mk Γ) h2)⟩

/-- The local Lipschitz constant of a function on `E / Γ`, at a point which is fixed only by
`1`. -/
theorem lipAt_mk (u : Orbifold Γ → ℝ) {x : E} (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) :
    lipAt u (mk Γ x) = lipAt (fun y => u (mk Γ y)) x := by
  obtain ⟨r, hr, h⟩ := exists_isometry_ball hx
  rw [lipAt, ← map_mk_nhdsNE hx, lipAt]
  refine (limsup_comp _ _ _).symm.trans (limsup_congr ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
  rw [Function.comp_apply, edist_dist, edist_dist, (h y hy x (mem_ball_self hr)).1]

end Orbifold

open Orbifold

/-! ### The volume -/

section volume

variable {n : ℕ} {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))}
  [IsCrystallographic Γ] {D : Set (EuclideanSpace ℝ (Fin n))}

/-- The image of a null set is a null set. -/
theorem vol_image_mk_eq_zero {s : Set (EuclideanSpace ℝ (Fin n))} (hs : volume s = 0) :
    vol n (Orbifold Γ) (mk Γ '' s) = 0 := by
  have hc : ((volume : Measure (EuclideanSpace ℝ (Fin n))).addHaarScalarFactor μH[n] : ℝ≥0) ≠ 0 :=
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hs
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, smul_eq_zero] at hs
  rw [vol, Measure.euclideanHausdorffMeasure_def, smul_apply, smul_eq_zero]
  have h1 := (lipschitzWith_mk Γ).hausdorffMeasure_image_le (d := n) n.cast_nonneg s
  rw [hs.resolve_left hc, mul_zero] at h1
  exact Or.inr (nonpos_iff_eq_zero.1 h1)

/-- On a set on which the projection is an isometry it preserves the volume. -/
theorem vol_image_mk_of_isometry {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist (mk Γ x) (mk Γ y) = dist x y) :
    vol n (Orbifold Γ) (mk Γ '' s) = volume s := by
  have h1 : Isometry fun x : s => mk Γ x := Isometry.of_dist_eq fun x y => hs x x.2 y y.2
  have h2 : Isometry fun x : s => (x : EuclideanSpace ℝ (Fin n)) := isometry_subtypeVal
  have h3 := h1.euclideanHausdorffMeasure_image (d := n) univ
  have h4 := h2.euclideanHausdorffMeasure_image (d := n) univ
  rw [image_univ, Subtype.range_coe, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h4
  rw [h4, ← h3, image_univ]
  congr 1
  ext q
  simp

/-- The images of a set `A` on which no two points are equivalent: the volume of `A` is the volume
of the part of the orbit of `A` in a fundamental domain. -/
theorem volume_eq_of_injOn (hD : IsFundamentalDomain Γ D volume)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hinj : ∀ y ∈ A, ∀ z ∈ A, ∀ γ : Γ, γ ≠ 1 → y ≠ γ • z) :
    volume A = volume.restrict D (mk Γ ⁻¹' (mk Γ '' A)) := by
  have := countable_of_isCrystallographic Γ
  have hm (γ : Γ) : MeasurableSet (γ • A) := hA.const_smul γ
  have h1 : mk Γ ⁻¹' (mk Γ '' A) = ⋃ γ : Γ, γ • A := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion, mem_smul_set]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨γ, rfl⟩ := mk_eq_mk.1 h.symm
      exact ⟨γ, y, hy, rfl⟩
    · rintro ⟨γ, y, hy, rfl⟩
      exact ⟨y, hy, (mk_smul γ y).symm⟩
  rw [h1, measure_iUnion _ hm, hD.measure_eq_tsum]
  · exact tsum_congr fun γ => (Measure.restrict_apply (hm γ)).symm
  · intro γ δ hγδ
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
    refine hinj y hy z hz (γ⁻¹ * δ) (fun h2 => hγδ (inv_mul_eq_one.1 h2)) ?_
    have h3 : δ • z = γ • y := h
    rw [mul_smul, h3, inv_smul_smul]

/-- **The `n`-dimensional volume of `E / Γ`** is the image of Lebesgue measure on a fundamental
domain. -/
theorem vol_orbifold (hD : IsFundamentalDomain Γ D volume) :
    vol n (Orbifold Γ) = (volume.restrict D).map (mk Γ) := by
  set F : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x}
  have hF : volume Fᶜ = 0 := ae_iff.1 (ae_forall_apply_ne Γ)
  have hmk := (continuous_mk Γ).measurable
  have h1 (x : EuclideanSpace ℝ (Fin n)) : ∃ r > 0, x ∈ F → ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      dist (mk Γ y) (mk Γ z) = dist y z ∧ ∀ γ : Γ, γ ≠ 1 → dist y z < dist y (γ • z) := by
    by_cases hx : x ∈ F
    · obtain ⟨r, hr, h⟩ := exists_isometry_ball hx
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr h1 using h1
  obtain ⟨T, hTF, hT, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => ball x (r x)) (s := F)
    fun x _ => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x))
  set W : Set (Orbifold Γ) := ⋃ x ∈ T, mk Γ '' ball x (r x)
  have hW : MeasurableSet W := MeasurableSet.biUnion hT fun x _ => by
    rw [image_mk_ball]
    exact measurableSet_ball
  have hWc : mk Γ ⁻¹' Wᶜ ⊆ Fᶜ := by
    intro x hx hxF
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hxF)
    exact hx (mem_iUnion₂.2 ⟨y, hy, x, hxy, rfl⟩)
  -- both measures vanish outside of `W`
  have h2 : (vol n (Orbifold Γ)).restrict W = vol n (Orbifold Γ) := by
    refine Measure.restrict_eq_self_of_ae_mem (measure_mono_null (fun q hq => ?_)
      (vol_image_mk_eq_zero (Γ := Γ) hF))
    obtain ⟨x, rfl⟩ := mk_surjective Γ q
    exact ⟨x, hWc hq, rfl⟩
  have h3 : ((volume.restrict D).map (mk Γ)).restrict W = (volume.restrict D).map (mk Γ) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    change (volume.restrict D).map (mk Γ) Wᶜ = 0
    rw [Measure.map_apply hmk hW.compl]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      (measure_mono_null hWc hF)
  rw [← h2, ← h3, Measure.restrict_biUnion_congr hT]
  intro x hx
  have h4 := h1 x (hTF hx)
  ext s hs
  have hV : MeasurableSet (mk Γ '' ball x (r x)) := by
    rw [image_mk_ball]
    exact measurableSet_ball
  have h5 : s ∩ mk Γ '' ball x (r x) = mk Γ '' (mk Γ ⁻¹' s ∩ ball x (r x)) :=
    (image_preimage_inter _ _ _).symm
  have h6 : vol n (Orbifold Γ) (mk Γ '' (mk Γ ⁻¹' s ∩ ball x (r x))) =
      volume (mk Γ ⁻¹' s ∩ ball x (r x)) :=
    vol_image_mk_of_isometry fun y hy z hz => (h4 y hy.2 z hz.2).1
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.map_apply hmk (hs.inter hV),
    h5, h6]
  refine volume_eq_of_injOn hD ((hmk hs).inter measurableSet_ball) fun y hy z hz γ hγ h6 => ?_
  have h7 := (h4 y hy.2 z hz.2).2 γ hγ
  rw [← h6, dist_self] at h7
  exact absurd h7 (not_lt.2 dist_nonneg)

variable (Γ) in
/-- The total volume of `E / Γ` as a metric space is the volume of a fundamental domain. -/
theorem vol_real_univ_orbifold : (vol n (Orbifold Γ)).real univ = FlatOrbifold.volume Γ := by
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  rw [vol_orbifold hD, volume_eq hD, measureReal_def,
    Measure.map_apply (continuous_mk Γ).measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, measureReal_def]

end volume

/-! ### The lowest eigenvalue -/

section eigenvalue

variable {n : ℕ} {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))}
  [IsCrystallographic Γ] {D : Set (EuclideanSpace ℝ (Fin n))} {u : Orbifold Γ → ℝ} {K : ℝ≥0}

/-- The energy of a Lipschitz function on `E / Γ`. -/
theorem energy_orbifold (hD : IsFundamentalDomain Γ D volume) (hu : LipschitzWith K u) :
    energy (vol n (Orbifold Γ)) u = ∫ x in D, ‖fderiv ℝ (fun y => u (mk Γ y)) x‖ ^ 2 := by
  have hv := hu.comp (lipschitzWith_mk Γ)
  rw [mul_one] at hv
  rw [energy, vol_orbifold hD, lintegral_map ((measurable_lipAt hu.continuous).pow_const 2)
    (continuous_mk Γ).measurable, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x => sq_nonneg _)
    ((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_forall_apply_ne Γ),
    ae_restrict_of_ae hv.ae_differentiableAt] with x hx hd
  rw [lipAt_mk u hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact congrArg (· ^ 2) (lipAt_eq_enorm_fderiv hd)

theorem average_orbifold (hD : IsFundamentalDomain Γ D volume) (hu : Continuous u) :
    ⨍ q, u q ∂vol n (Orbifold Γ) = ⨍ x in D, u (mk Γ x) := by
  rw [average_eq, average_eq, vol_real_univ_orbifold, vol_orbifold hD,
    integral_map (continuous_mk Γ).aemeasurable hu.aestronglyMeasurable, volume_eq hD,
    measureReal_restrict_apply_univ]

theorem variance_orbifold (hD : IsFundamentalDomain Γ D volume) (hu : Continuous u) :
    variance (vol n (Orbifold Γ)) u =
      ∫ x in D, (u (mk Γ x) - ⨍ y in D, u (mk Γ y)) ^ 2 := by
  rw [variance, average_orbifold hD hu, vol_orbifold hD]
  exact integral_map (continuous_mk Γ).aemeasurable
    ((hu.sub continuous_const).pow 2).aestronglyMeasurable

variable (Γ) in
/-- **The lowest eigenvalue of `E / Γ`** as an infimum of Rayleigh quotients on the metric measure
space is the eigenvalue `λ₁` of the list. -/
theorem firstEigenvalue_orbifold (hn : n ≠ 0) :
    firstEigenvalue (vol n (Orbifold Γ)) = eigenvalue Γ 1 := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨D, -, -, hD⟩ := exists_isFundamentalDomain Γ
  have hfin : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 (volume_ne_top hD)
  obtain ⟨⟨v, ⟨K, hK⟩, hinv, h0, h1, h2⟩, hlow⟩ := eigenvalue_one_isLeast hD
  -- the function on the quotient which belongs to `v`
  let w : Orbifold Γ → ℝ := Quotient.lift v fun x y hxy => by
    obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.1 hxy
    exact hinv γ γ.2 y
  have hwv : (fun x => w (mk Γ x)) = v := rfl
  have hw : LipschitzWith K w := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    obtain ⟨x, rfl⟩ := mk_surjective Γ p
    obtain ⟨y, rfl⟩ := mk_surjective Γ q
    obtain ⟨γ, hγ⟩ := exists_dist_mk_eq (Γ := Γ) x y
    rw [hγ]
    have h3 : dist (v x) (v (γ • y)) ≤ K * dist x (γ • y) := hK.dist_le_mul _ _
    have h4 : v (γ • y) = v y := hinv γ γ.2 y
    rwa [h4] at h3
  have hvar : variance (vol n (Orbifold Γ)) w = ∫ x in D, v x ^ 2 := by
    have h3 : ⨍ y in D, v y = 0 := by rw [average_eq, h0, smul_zero]
    rw [variance_orbifold hD hw.continuous, hwv, h3]
    simp only [sub_zero]
    rfl
  have hen : energy (vol n (Orbifold Γ)) w = ∫ x in D, ‖fderiv ℝ v x‖ ^ 2 := by
    rw [energy_orbifold hD hw, hwv]
  have h3 : energy (vol n (Orbifold Γ)) w / variance (vol n (Orbifold Γ)) w = eigenvalue Γ 1 := by
    rw [hvar, hen, ← h2, mul_div_cancel_right₀ _ h1.ne']
  refine le_antisymm ((firstEigenvalue_le hw (hvar ▸ h1)).trans_eq h3)
    (le_csInf ⟨_, w, ⟨K, hw⟩, hvar ▸ h1, rfl⟩ ?_)
  rintro l ⟨u, ⟨K', hu⟩, hpos, rfl⟩
  have huc : Continuous fun x => u (mk Γ x) := hu.continuous.comp (continuous_mk Γ)
  refine hlow ⟨fun x => u (mk Γ x) - ⨍ y in D, u (mk Γ y), ⟨K', ?_⟩, fun γ hγ x => ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_right]
    simpa using (hu.comp (lipschitzWith_mk Γ)).dist_le_mul x y
  · simp only [mk_apply hγ]
  · exact integral_sub_average _ _
  · rwa [← variance_orbifold hD hu.continuous]
  · rw [← variance_orbifold hD hu.continuous, div_mul_cancel₀ _ hpos.ne', energy_orbifold hD hu]
    simp only [fderiv_sub_const]

end eigenvalue

end FlatOrbifold
