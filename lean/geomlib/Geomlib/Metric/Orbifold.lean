/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LengthSpace
import Geomlib.Manifold.Riemannian.Curvature
import Geomlib.Spectral.SphereFreeQuotient

/-!
# Closed orbifolds with `Ric ≥ 0`, seen from the metric space

Context (true and complete): pure mathematics, Riemannian geometry.

## Main definitions

* `IsOrbifoldPoint n x`: a ball round `x` is the quotient of a ball of a Riemannian `n`-manifold
  with `Ric ≥ 0` by a finite group of isometries that contains no reflection.
* `IsClosedOrbifoldRicciNonneg n X`: a closed orbifold, all of whose points are of this kind, with
  its length distance.

## Main statements

* `IsClosedRicciNonneg.isClosedOrbifoldRicciNonneg`: a closed manifold with `Ric ≥ 0` is such an
  orbifold.
* `IsMetricQuotient.isClosedOrbifoldRicciNonneg`: the quotient of a closed manifold with `Ric ≥ 0`
  by a finite group of isometries without reflections is such an orbifold.
* `IsMetricQuotient.hasDensityAt_of_fixed`: at the image of a point that is fixed by `G` the density
  is `1 / |G|`.
* `exists_isClosedOrbifoldRicciNonneg_density`: an example with a singular point, the suspension of
  the real projective space.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

universe w

/-- **`x` is an orbifold point with `Ric ≥ 0`, and no hypersurface of singular points ends at it**:
a ball round `x` is the quotient of a ball `ball q r` of a Riemannian `n`-manifold `N` by a finite
group `G` of isometries that fix `q`; the fixed points of an element `g ≠ 1` have the
`(n - 1)`-dimensional measure `0`, so `g` is not a reflection; and `Ric ≥ 0` on `ball q r`. -/
def IsOrbifoldPoint (n : ℕ) {X : Type w} [MetricSpace X] (x : X) : Prop :=
  ∃ (N : Type w) (_ : MetricSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
    (_ : IsManifold (𝓡 n) ∞ N) (_ : RiemannianBundle fun x : N => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : N => TangentSpace (𝓡 n) x)
    (_ : IsRiemannianManifold (𝓡 n) N) (q : N) (r : ℝ) (G : Subgroup (N ≃ᵢ N)) (φ : N → X),
    0 < r ∧ Finite G ∧ (∀ g ∈ G, g q = q) ∧
      (∀ g ∈ G, g ≠ 1 → letI := borel N; haveI : BorelSpace N := ⟨rfl⟩
        vol (n - 1) N {a ∈ ball q r | g a = a} = 0) ∧
      φ q = x ∧ φ '' ball q r = ball x r ∧
      (∀ a ∈ ball q r, ∀ b ∈ ball q r, dist (φ a) (φ b) = ⨅ g : G, dist a (g.1 b)) ∧
      ∀ a ∈ ball q r, ∀ v : TangentSpace (𝓡 n) a, 0 ≤ ricciAt (𝓡 n) a v v

/-- **A closed orbifold with `Ric ≥ 0` and without a stratum of codimension `1`**, with its length
distance. -/
def IsClosedOrbifoldRicciNonneg (n : ℕ) (X : Type w) [MetricSpace X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ HasIntermediatePoints X ∧ ∀ x : X, IsOrbifoldPoint n x

/-- A closed manifold with `Ric ≥ 0` is such an orbifold. -/
theorem IsClosedRicciNonneg.isClosedOrbifoldRicciNonneg {n : ℕ} {M : Type w} [MetricSpace M]
    (h : IsClosedRicciNonneg n M) : IsClosedOrbifoldRicciNonneg n M := by
  obtain ⟨h1, h2, _, _, _, _, _, h3⟩ := h
  refine ⟨h1, h2, IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M, fun x => ?_⟩
  refine ⟨M, _, _, ‹_›, _, ‹_›, ‹_›, x, 1, ⊥, id, one_pos, inferInstance, fun g hg => ?_,
    fun g hg h => absurd (Subgroup.mem_bot.1 hg) h, rfl, image_id _, fun a _ b _ => ?_,
    fun a _ v => h3 a v⟩
  · rw [Subgroup.mem_bot.1 hg]
    rfl
  · have h4 : ∀ g : (⊥ : Subgroup (M ≃ᵢ M)), dist a (g.1 b) = dist a b := by
      rintro ⟨g, hg⟩
      obtain rfl := Subgroup.mem_bot.1 hg
      rfl
    rw [iInf_congr h4, ciInf_const]
    rfl

namespace IsMetricQuotient

variable {M P : Type w} [MetricSpace M] [MetricSpace P] {G : Subgroup (M ≃ᵢ M)} [Finite G]
  {q : M → P}

/-- The quotient of a space with intermediate points by a finite group has this property too. -/
theorem hasIntermediatePoints (hq : IsMetricQuotient G q) (h : HasIntermediatePoints M) :
    HasIntermediatePoints P := by
  intro x y a b hab
  obtain ⟨x, rfl⟩ := hq.1 x
  obtain ⟨y, rfl⟩ := hq.1 y
  obtain ⟨g, hg⟩ := hq.exists_dist_eq x y
  rw [edist_dist, hg, ← edist_dist] at hab
  obtain ⟨z, h1, h2⟩ := h hab
  have h3 := hq.lipschitzWith x z
  have h4 := hq.lipschitzWith z (g.1 y)
  rw [hq.apply_eq g.2] at h4
  rw [ENNReal.coe_one, one_mul] at h3 h4
  exact ⟨q z, h3.trans h1, h4.trans h2⟩

omit [Finite G] in
variable (G) in
/-- The isotropy group of a point `a`: the elements of `G` that fix `a`. -/
def isotropy (a : M) : Subgroup (M ≃ᵢ M) where
  carrier := {g | g ∈ G ∧ g a = a}
  one_mem' := ⟨G.one_mem, rfl⟩
  mul_mem' {g _} hg hh := ⟨G.mul_mem hg.1 hh.1, (congrArg g hh.2).trans hg.2⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, g.symm_apply_eq.2 hg.2.symm⟩

instance (a : M) : Finite (isotropy G a) :=
  Finite.of_injective (fun g => (⟨g.1, g.2.1⟩ : G)) fun _ _ h =>
    Subtype.ext (congrArg (fun g : G => g.1) h)

/-- Near a point `a` the projection is the quotient by the isotropy group of `a`. -/
theorem exists_ball_stabilizer (hq : IsMetricQuotient G q) (a : M) :
    ∃ r > 0, ∀ y ∈ ball a r, ∀ z ∈ ball a r,
      dist (q y) (q z) = ⨅ g : isotropy G a, dist y (g.1 z) := by
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ g ∈ G, g a ≠ a → δ ≤ dist a (g a) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ g : G, g.1 a ≠ a → δ ≤ dist a (g.1 a) := by
      refine eventually_all.2 fun g => ?_
      by_cases hg : g.1 a = a
      · exact .of_forall fun _ h => absurd hg h
      · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 (Ne.symm hg))] with δ hδ _ using hδ.2.le
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, fun g hg => h2 ⟨g, hg⟩⟩
  have hb : ∀ (S : Subgroup (M ≃ᵢ M)) (y z : M), BddBelow (range fun g : S => dist y (g.1 z)) :=
    fun S y z => ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  refine ⟨δ / 4, by positivity, fun y hy z hz => ?_⟩
  refine le_antisymm (le_ciInf fun g => hq.dist_le y z ⟨g.1, g.2.1⟩) ?_
  obtain ⟨g, hg⟩ := hq.exists_dist_eq y z
  rw [hg]
  by_cases hga : g.1 a = a
  · exact ciInf_le (hb (isotropy G a) y z) ⟨g.1, g.2, hga⟩
  · refine (ciInf_le (hb (isotropy G a) y z) 1).trans ?_
    change dist y z ≤ _
    have h3 := dist_triangle4 a y (g.1 z) (g.1 a)
    have h4 := dist_triangle_right y z a
    rw [g.1.dist_eq, dist_comm a y] at h3
    rw [mem_ball] at hy hz
    linarith [h1 g g.2 hga]

/-- **The quotient of a closed manifold with `Ric ≥ 0`** by a finite group of isometries is a closed
orbifold in the sense above, if the fixed points of the elements `≠ 1` have the
`(n - 1)`-dimensional measure `0`. -/
theorem isClosedOrbifoldRicciNonneg {n : ℕ} [MeasurableSpace M] [BorelSpace M]
    (hq : IsMetricQuotient G q) (hM : IsClosedRicciNonneg n M)
    (hG : ∀ g ∈ G, g ≠ 1 → vol (n - 1) M {a | g a = a} = 0) :
    IsClosedOrbifoldRicciNonneg n P := by
  obtain ⟨h1, h2, _, _, _, _, _, h3⟩ := hM
  refine ⟨hq.1.compactSpace hq.continuous, hq.1.connectedSpace hq.continuous,
    hq.hasIntermediatePoints (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M), fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hq.1 x
  obtain ⟨r, hr, h4⟩ := hq.exists_ball_stabilizer a
  refine ⟨M, _, _, ‹_›, _, ‹_›, ‹_›, a, r, isotropy G a, q, hr, inferInstance,
    fun g hg => hg.2, fun g hg hg1 => ?_, rfl, hq.image_ball a r, h4, fun b _ v => h3 b v⟩
  have h5 := measure_mono_null (inter_subset_right (s := ball a r)) (hG g hg.1 hg1)
  borelize M
  exact h5

/-- The density at the image of a point that is fixed by the group is `1 / |G|`. -/
theorem hasDensityAt_of_fixed {n : ℕ} [MeasurableSpace M] [BorelSpace M] [MeasurableSpace P]
    [BorelSpace P] (hq : IsMetricQuotient G q) (hM : IsClosedRicciNonneg n M)
    (h0 : vol n M (fixedPoints G) = 0) {a : M} (ha : ∀ g ∈ G, g a = a) :
    HasDensityAt n (vol n P) (q a) (Nat.card G : ℝ)⁻¹ := by
  have : CompactSpace M := hM.1
  have h1 : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : ∀ r, (vol n P).real (closedBall (q a) r) =
      (Nat.card G : ℝ)⁻¹ * (vol n M).real (closedBall a r) := fun r => by
    have h3 : q ⁻¹' closedBall (q a) r = closedBall a r := by
      ext x
      obtain ⟨g, hg⟩ := hq.exists_dist_eq x a
      rw [mem_preimage, mem_closedBall, mem_closedBall, hg, ha g g.2]
    have h4 := congrArg (fun μ : Measure P => μ.real (closedBall (q a) r)) (hq.map_vol h0)
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_natCast, measureReal_def,
      Measure.map_apply hq.continuous.measurable measurableSet_closedBall, h3,
      ← measureReal_def] at h4
    rw [h4, inv_mul_cancel_left₀ h1]
  have h5 := (hM.hasDensityAt a).const_mul (Nat.card G : ℝ)⁻¹
  rw [mul_one] at h5
  refine h5.congr fun r => ?_
  rw [h2, mul_div_assoc]

end IsMetricQuotient

/-- **Example: an orbifold with a singular point.** The quotient of `S^n`, `n ≥ 2`, by the map that
fixes a line of `ℝⁿ⁺¹` and is `-1` on its orthogonal complement is the suspension of the real
projective space. Its two vertices have the density `1/2`. -/
theorem exists_isClosedOrbifoldRicciNonneg_density {n : ℕ} (hn : 2 ≤ n) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (x : X),
      IsClosedOrbifoldRicciNonneg n X ∧ HasDensityAt n (vol n X) x (1 / 2) := by
  let e : RoundSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  let c : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (ℝ ∙ e.1).reflection
  let γ : RoundSphere n ≃ᵢ RoundSphere n := UnitSphere.mapHom c
  have h1 : γ ^ 2 = 1 := by
    rw [← map_pow, sq, Submodule.reflection_mul_reflection, map_one]
  have hfix : ∀ x : RoundSphere n, γ x = x → x = e ∨ x.1 = -e.1 := fun x hx => by
    have h2 : x.1 ∈ ℝ ∙ e.1 :=
      (Submodule.reflection_eq_self_iff x.1).1 (congrArg Subtype.val hx)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h2
    have h3 : |t| = 1 := by
      have h4 := x.norm_coe
      rwa [← ht, norm_smul, e.norm_coe, mul_one, Real.norm_eq_abs] at h4
    rcases eq_or_eq_neg_of_abs_eq h3 with rfl | rfl
    · exact .inl (Subtype.ext (by rw [← ht, one_smul]))
    · exact .inr (by rw [← ht, neg_smul, one_smul])
  have hG : ∀ g ∈ Subgroup.zpowers γ, g = 1 ∨ g = γ := by
    rintro _ ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact .inl (by simp only [zpow_mul, zpow_ofNat, h1, one_zpow])
    · exact .inr (by simp only [zpow_add_one, zpow_mul, zpow_ofNat, h1, one_zpow, one_mul])
  have h2 : γ ≠ 1 := fun h => by
    let f : RoundSphere n := ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
    have h3 : Fin.last n ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
    rcases hfix f (by rw [h]; rfl) with h4 | h4
    · have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) (congrArg Subtype.val h4)
      simp [f, e, h3.symm] at h5
    · have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h4
      simp [f, e, h3.symm] at h5
  have h3 : Nat.card (Subgroup.zpowers γ) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime h1 h2]
  have : Finite (Subgroup.zpowers γ) := Nat.finite_of_card_ne_zero (by omega)
  have hnull : ∀ g ∈ Subgroup.zpowers γ, g ≠ 1 →
      vol (n - 1) (RoundSphere n) {a | g a = a} = 0 := fun g hg hg1 => by
    obtain rfl := (hG g hg).resolve_left hg1
    have := nullSingletonClass_vol (by omega : 0 < n - 1) (RoundSphere n)
    have h4 : (Subtype.val ⁻¹' {e.1, -e.1} : Set (RoundSphere n)).Finite :=
      (Set.toFinite _).preimage Subtype.val_injective.injOn
    refine (h4.subset fun x hx => ?_).measure_zero _
    rcases hfix x hx with rfl | h
    · exact .inl rfl
    · exact .inr h
  have hM := RoundSphere.isClosedRicciNonneg (n := n) (by omega)
  obtain ⟨X, _, q, hq⟩ := exists_isMetricQuotient (Subgroup.zpowers γ)
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hd := hq.hasDensityAt_of_fixed hM (UnitSphere.vol_fixedPoints (by omega) _) (a := e)
    fun g hg => ?_
  · refine ⟨X, _, _, this, q e, hq.isClosedOrbifoldRicciNonneg hM hnull, ?_⟩
    rwa [h3, Nat.cast_ofNat, ← one_div] at hd
  · rcases hG g hg with rfl | rfl
    · rfl
    · exact Subtype.ext (Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_span_singleton_self _))

end
