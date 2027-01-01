/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The quotient of a metric space by a finite group of isometries

`MetricQuotient G X` is the space of orbits of a finite group `G` of isometries of `X`, with the
distance of the orbits.

## Main statements

* `MetricQuotient.exists_dist_mk_eq`: the distance of two orbits is attained.
* `MetricQuotient.image_mk_ball`: the image of a ball is a ball.
* `MetricQuotient.exists_isometry_ball`: near a point which is fixed only by `1`, the projection is
  an isometry.
* `MetricQuotient.lipschitzWith_lift`: an invariant Lipschitz function goes down to the quotient,
  with the same constant.
-/

open Set Metric
open scoped Topology NNReal

noncomputable section

variable (G X : Type*) [Group G] [MulAction G X]

/-- The space of orbits of a group of isometries. -/
def MetricQuotient : Type _ := MulAction.orbitRel.Quotient G X

namespace MetricQuotient

variable {X} in
/-- The projection to the space of orbits. -/
def mk (x : X) : MetricQuotient G X := Quotient.mk (MulAction.orbitRel G X) x

variable {G X}

theorem mk_surjective : Function.Surjective (mk G : X → MetricQuotient G X) := Quotient.exists_rep

theorem mk_eq_mk {x y : X} : mk G x = mk G y ↔ ∃ g : G, g • y = x :=
  Quotient.eq.trans MulAction.orbitRel_apply

@[simp]
theorem mk_smul (g : G) (x : X) : mk G (g • x) = mk G x := mk_eq_mk.2 ⟨g, rfl⟩

variable [MetricSpace X]

theorem bddBelow_dist (x y : X) : BddBelow (range fun g : G => dist x (g • y)) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩

variable [IsIsometricSMul G X]

theorem iInf_dist_smul_smul (δ ε : G) (x y : X) :
    ⨅ g : G, dist (δ • x) (g • ε • y) = ⨅ g : G, dist x (g • y) := by
  refine (Equiv.iInf_congr ((Equiv.mulLeft δ).trans (Equiv.mulRight ε⁻¹)) fun g => ?_).symm
  change dist (δ • x) ((δ * g * ε⁻¹) • ε • y) = dist x (g • y)
  rw [mul_smul, inv_smul_smul, mul_smul, dist_smul]

variable [Finite G]

variable (G X) in
/-- The distance of the orbits. -/
instance : MetricSpace (MetricQuotient G X) where
  dist := Quotient.lift₂ (fun x y : X => ⨅ g : G, dist x (g • y)) fun a b c d hac hbd => by
    obtain ⟨δ, rfl⟩ := MulAction.orbitRel_apply.1 hac
    obtain ⟨ε, rfl⟩ := MulAction.orbitRel_apply.1 hbd
    exact iInf_dist_smul_smul δ ε c d
  dist_self := by
    refine Quotient.ind fun x => le_antisymm ?_ (Real.iInf_nonneg fun _ => dist_nonneg)
    exact (ciInf_le (bddBelow_dist x x) 1).trans_eq (by simp)
  dist_comm := by
    refine Quotient.ind₂ fun x y => ?_
    refine (Equiv.inv G).surjective.iInf_congr _ fun g => ?_
    change dist y (g⁻¹ • x) = dist x (g • y)
    rw [← dist_smul g, smul_inv_smul, dist_comm]
  dist_triangle := by
    refine Quotient.ind fun x => Quotient.ind₂ fun y z => ?_
    obtain ⟨g, hg⟩ := exists_eq_ciInf_of_finite (f := fun g : G => dist x (g • y))
    obtain ⟨h, hh⟩ := exists_eq_ciInf_of_finite (f := fun g : G => dist y (g • z))
    change ⨅ g : G, dist x (g • z) ≤ (⨅ g : G, dist x (g • y)) + ⨅ g : G, dist y (g • z)
    rw [← hg, ← hh]
    refine (ciInf_le (bddBelow_dist x z) (g * h)).trans ?_
    refine (dist_triangle _ (g • y) _).trans_eq ?_
    rw [mul_smul, dist_smul]
  eq_of_dist_eq_zero := by
    intro a b h
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    obtain ⟨g, hg⟩ := exists_eq_ciInf_of_finite (f := fun g : G => dist x (g • y))
    exact mk_eq_mk.2 ⟨g, (dist_eq_zero.1 (hg.trans h)).symm⟩

/-- The distance of two orbits is attained. -/
theorem exists_dist_mk_eq (x y : X) : ∃ g : G, dist (mk G x) (mk G y) = dist x (g • y) :=
  (exists_eq_ciInf_of_finite (f := fun g : G => dist x (g • y))).imp fun _ h => h.symm

theorem dist_mk_le (x y : X) (g : G) : dist (mk G x) (mk G y) ≤ dist x (g • y) :=
  ciInf_le (bddBelow_dist x y) g

variable (G X) in
theorem lipschitzWith_mk : LipschitzWith 1 (mk G : X → MetricQuotient G X) :=
  LipschitzWith.mk_one fun x y => by simpa using dist_mk_le (G := G) x y 1

variable (G X) in
theorem continuous_mk : Continuous (mk G : X → MetricQuotient G X) :=
  (lipschitzWith_mk G X).continuous

/-- The image of a ball is a ball. -/
theorem image_mk_ball (x : X) (r : ℝ) : mk G '' ball x r = ball (mk G x) r := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 := (lipschitzWith_mk G X).dist_le_mul y x
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans_lt hy
  · obtain ⟨y, rfl⟩ := mk_surjective q
    intro hy
    obtain ⟨g, hg⟩ := exists_dist_mk_eq (G := G) x y
    refine ⟨g • y, ?_, mk_smul g y⟩
    rw [mem_ball, dist_comm, ← hg, dist_comm]
    exact hy

variable (G X) in
theorem isOpenMap_mk : IsOpenMap (mk G : X → MetricQuotient G X) :=
  isOpenMap_iff_nhds_le.2 fun x => by
    refine (nhds_basis_ball.le_basis_iff (nhds_basis_ball.map _)).2 fun r hr => ⟨r, hr, ?_⟩
    rw [image_mk_ball]

instance [CompactSpace X] : CompactSpace (MetricQuotient G X) :=
  mk_surjective.compactSpace (continuous_mk G X)

instance [ConnectedSpace X] : ConnectedSpace (MetricQuotient G X) :=
  mk_surjective.connectedSpace (continuous_mk G X)

variable (G X) in
instance : MeasurableSpace (MetricQuotient G X) := borel _

instance : BorelSpace (MetricQuotient G X) := ⟨rfl⟩

/-- **The projection is an isometry near a point which is fixed only by `1`.** -/
theorem exists_isometry_ball {x : X} (hx : ∀ g : G, g ≠ 1 → g • x ≠ x) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (mk G y) (mk G z) = dist y z := by
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ g : G, g ≠ 1 → δ ≤ dist x (g • x) := by
    have h : ∀ g : G, ∃ δ > 0, g ≠ 1 → δ ≤ dist x (g • x) := fun g => by
      by_cases hg : g = 1
      · exact ⟨1, one_pos, fun h => absurd hg h⟩
      · exact ⟨_, dist_pos.2 (hx g hg).symm, fun _ => le_rfl⟩
    choose d hd h1 using h
    obtain ⟨g₀, h2⟩ := Finite.exists_min d
    exact ⟨d g₀, hd g₀, fun g hg => (h2 g).trans (h1 g hg)⟩
  refine ⟨δ / 4, by positivity, fun y hy z hz => ?_⟩
  refine le_antisymm (by simpa using dist_mk_le (G := G) y z 1) ?_
  obtain ⟨g, hg⟩ := exists_dist_mk_eq (G := G) y z
  by_cases hg1 : g = 1
  · rw [hg, hg1, one_smul]
  · have h3 := dist_triangle4 x y (g • z) (g • x)
    have h4 := dist_triangle_right y z x
    rw [dist_smul, dist_comm x y] at h3
    rw [mem_ball] at hy hz
    linarith [h1 g hg1]

/-- An invariant Lipschitz function goes down to the quotient. -/
theorem lipschitzWith_lift {Y : Type*} [PseudoMetricSpace Y] {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) {f' : MetricQuotient G X → Y} (h : ∀ x, f' (mk G x) = f x) :
    LipschitzWith K f' := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  obtain ⟨x, rfl⟩ := mk_surjective a
  obtain ⟨y, rfl⟩ := mk_surjective b
  obtain ⟨g, hg⟩ := exists_dist_mk_eq (G := G) x y
  rw [hg, ← mk_smul g y, h, h]
  exact hf.dist_le_mul _ _

end MetricQuotient
