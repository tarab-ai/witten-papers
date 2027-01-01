/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Density
import Geomlib.Manifold.Riemannian.RicciFlatLimit
import LeanHidden.Density
import LeanHidden.Flat.Joyce
import LeanHidden.G2.TableNumbers

/-!
# Corollary 2.2 for flat orbifolds

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Corollary 2.2, type (c), for the flat orbifolds
`ℝⁿ / Γ` of Section 3, `Γ` a crystallographic group. The density at the image of a point `x` is
`1 / |Γ_x|`, where `Γ_x` is the isotropy group of `x`, so `m ≤ m*_n |Γ_x|^{-1/n}`. Nothing is
assumed. Closed orbifolds that are not flat are treated in `LeanHidden/Orbifold.lean`
(`corollary_2_2_c`). Stratified spaces that are not orbifolds are not defined in Lean.

## Main statements

* `FlatOrbifold.corollary_2_2_flat`: the density and the bound at every point.
* `FlatOrbifold.massNumber_seven_lt_of_fixed`: a flat orbifold of dimension 7 with a singular point
  has `m < 7.9011`. This is the bound in the last sentence of Theorem 7.1, for `X = ℝ⁷ / Γ`.
* `FlatOrbifold.not_isRegularPoint_mk`: the image of a fixed point of an element `γ ≠ 1` is a
  singular point of the metric space `ℝⁿ / Γ`.
* `FlatOrbifold.exists_fixed_joyceGroup`: Joyce's groups have such elements.
-/

open MetricMeasure Set

namespace FlatOrbifold

variable {n : ℕ} (Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)))
  [IsCrystallographic Γ]

/-- **Corollary 2.2** for the flat orbifold `ℝⁿ / Γ` and the image of the point `x`: the density is
`1 / |Γ_x|`, with the isotropy group `Γ_x` of `x`, and it bounds `m`. -/
theorem corollary_2_2_flat (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ d ∈ Ioc (0 : ℝ) 1, d = 1 / Nat.card (MulAction.stabilizer Γ x) ∧
      HasDensityAt n (vol n (Orbifold Γ)) (Orbifold.mk Γ x) d ∧
        massNumber n (Orbifold Γ) ≤ massBound n * d ^ (1 / n : ℝ) := by
  have h1 : (1 : ℝ) ≤ Nat.card (MulAction.stabilizer Γ x) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := MulAction.stabilizer Γ x))
  have h2 := hasDensityAt_mk Γ x
  exact ⟨_, ⟨by positivity, (div_le_one (by positivity)).2 h1⟩, rfl, h2,
    massNumber_le_of_isBishopGromovAt hn (isBishopGromovAt_mk Γ hn x) h2⟩

omit [IsCrystallographic Γ] in
/-- If an element `γ ≠ 1` of `Γ` fixes `x`, the isotropy group of `x` has at least two elements. -/
private theorem nontrivial_stabilizer {γ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hγ : γ ∈ Γ) (h1 : γ ≠ 1) {x : EuclideanSpace ℝ (Fin n)} (hx : γ x = x) :
    Nontrivial (MulAction.stabilizer Γ x) :=
  ⟨⟨⟨γ, hγ⟩, hx⟩, 1, fun h3 => h1 (congrArg (fun g : MulAction.stabilizer Γ x =>
    ((g : Γ) : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))) h3)⟩

/-- The density at the image of a fixed point of an element `γ ≠ 1` is at most `1/2`. -/
theorem exists_hasDensityAt_le_half {γ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hγ : γ ∈ Γ) (h1 : γ ≠ 1) {x : EuclideanSpace ℝ (Fin n)} (hx : γ x = x) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 2), HasDensityAt n (vol n (Orbifold Γ)) (Orbifold.mk Γ x) d := by
  have h2 := nontrivial_stabilizer Γ hγ h1 hx
  have h3 : (2 : ℝ) ≤ Nat.card (MulAction.stabilizer Γ x) := by
    exact_mod_cast Nat.succ_le_of_lt (Finite.one_lt_card (α := MulAction.stabilizer Γ x))
  exact ⟨_, ⟨by positivity, by gcongr⟩, hasDensityAt_mk Γ x⟩

/-- **Singular points of flat orbifolds**: the image of a fixed point of an element `γ ≠ 1` has no
ball that is isometric to a ball of a Riemannian manifold. -/
theorem not_isRegularPoint_mk {γ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hγ : γ ∈ Γ) (h1 : γ ≠ 1) {x : EuclideanSpace ℝ (Fin n)} (hx : γ x = x) :
    ¬ IsRegularPoint n (Orbifold.mk Γ x) := fun h => by
  obtain ⟨d, hd, h2⟩ := exists_hasDensityAt_le_half Γ hγ h1 hx
  have h3 := tendsto_nhds_unique h2 h.hasDensityAt_vol
  linarith [hd.2]

/-- If an element `γ ≠ 1` of `Γ` has a fixed point, then `m ≤ m*_n (1/2)^{1/n}`. -/
theorem massNumber_le_of_fixed (hn : 0 < n) {γ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
    EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ Γ) (h1 : γ ≠ 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : γ x = x) : massNumber n (Orbifold Γ) ≤ massBound n * (1 / 2 : ℝ) ^ (1 / n : ℝ) := by
  obtain ⟨d, hd, h2⟩ := exists_hasDensityAt_le_half Γ hγ h1 hx
  refine (massNumber_le_of_isBishopGromovAt hn (isBishopGromovAt_mk Γ hn x) h2).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.1.le hd.2 (by positivity)) ?_)
  exact (massBound_pos hn).le

/-- A flat orbifold of dimension 7 with a singular point has `m < 7.9011`. -/
theorem massNumber_seven_lt_of_fixed
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 7) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 7)))
    [IsCrystallographic Γ] {γ : EuclideanSpace ℝ (Fin 7) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 7)}
    (hγ : γ ∈ Γ) (h1 : γ ≠ 1) {x : EuclideanSpace ℝ (Fin 7)} (hx : γ x = x) :
    massNumber 7 (Orbifold Γ) < 7.9011 := by
  have h2 := massNumber_le_of_fixed Γ (by norm_num) hγ h1 hx
  exact lt_of_le_of_lt (by exact_mod_cast h2) table_numbers.1

/-- Joyce's orbifolds have singular points: the element `α` fixes the point `0`. -/
theorem exists_fixed_joyceGroup (a : Fin 7 → ℝ) : ∃ g ∈ joyceGroup a, g ≠ 1 ∧ g 0 = 0 := by
  obtain ⟨g, hg⟩ := exists_joyceForm a 1 0
  refine ⟨g, mem_joyceGroup.2 ⟨1, 0, hg⟩, fun h => ?_, PiLp.ext fun i => ?_⟩
  · have h1 := hg (EuclideanSpace.single 0 1) 0
    rw [h] at h1
    norm_num [joyceSign₈, joyceShift₈] at h1
  · have h1 : joyceShift₈ 1 i = 0 := by
      revert i
      decide
    rw [hg, h1]
    simp

/-- The bound for Joyce's orbifolds. (The group is crystallographic by
`isCrystallographic_joyceGroup`.) -/
example (a : Fin 7 → ℝ) [IsCrystallographic (joyceGroup a)] :
    massNumber 7 (Orbifold (joyceGroup a)) < 7.9011 := by
  obtain ⟨g, hg, h1, h2⟩ := exists_fixed_joyceGroup a
  exact massNumber_seven_lt_of_fixed _ hg h1 h2

end FlatOrbifold
