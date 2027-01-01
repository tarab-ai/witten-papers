/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Quotient
import Geomlib.Spectral.StarShaped

/-!
# The distance to one point of a flat orbifold

Let `Γ` be a crystallographic group and `x` a point that is fixed by no element of `Γ` but the
identity. The domain of Dirichlet with centre `x` is star-shaped, and on it the distance to `x` is
the distance in the quotient. So the inequality of Bishop and Gromov holds at the image of `x`.

## Main statements

* `FlatOrbifold.exists_hasRadialProfile_mk`.
-/

open MeasureTheory Set Filter Metric Module MetricMeasure
open scoped ENNReal NNReal Topology

namespace FlatOrbifold

open Orbifold

variable {n : ℕ} {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

/-- The domain of Dirichlet is star-shaped with respect to its centre. -/
theorem starShaped_dirichletDomain {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ dirichletDomain Γ x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ dirichletDomain Γ x := by
  intro γ hγ hγ1
  have h1 := hy γ hγ hγ1
  have h2 : dist (x + t • (y - x)) x = t * dist y x := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, dist_eq_norm]
  have h3 : dist y (x + t • (y - x)) = (1 - t) * dist y x := by
    have : y - (x + t • (y - x)) = (1 - t) • (y - x) := by module
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), dist_eq_norm]
  have h4 := dist_triangle y (x + t • (y - x)) (γ x)
  linarith

variable [IsCrystallographic Γ]

/-- On the domain of Dirichlet the distance to the centre is the distance in the quotient. -/
theorem dist_mk_of_mem_dirichletDomain {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ dirichletDomain Γ x) : dist (mk Γ y) (mk Γ x) = dist y x := by
  refine le_antisymm (by simpa using dist_mk_le (Γ := Γ) y x 1) ?_
  obtain ⟨γ, hγ⟩ := exists_dist_mk_eq (Γ := Γ) y x
  rw [hγ]
  by_cases h : (γ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) = 1
  · rw [Subgroup.affineIsometry_smul_def, h]
    rfl
  · exact (hy γ γ.2 h).le

/-- **The inequality of Bishop and Gromov for flat orbifolds**, at a point with trivial isotropy
group: the distance to the point has the density `n ω r^{n-1} θ(r)`, `θ ≤ 1` does not increase. -/
theorem exists_hasRadialProfile_mk (hn : 0 < n) (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) :
    ∃ θ, HasRadialProfile n (vol n (Orbifold Γ)) (mk Γ x) θ ∧ ∀ r, θ r ≤ 1 := by
  obtain ⟨θ, hθ, h1⟩ := exists_hasRadialProfile_of_starShaped hn
    (measurableSet_dirichletDomain Γ x) fun y hy t ht => starShaped_dirichletDomain hy ht
  refine ⟨θ, ⟨hθ.antitone, hθ.nonneg, ?_⟩, h1⟩
  rw [vol_orbifold (isFundamentalDomain_dirichletDomain Γ hx), ← hθ.map_dist,
    Measure.map_map (by fun_prop) (continuous_mk Γ).measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_dirichletDomain Γ x)] with y hy
  exact dist_mk_of_mem_dirichletDomain hy

end FlatOrbifold
