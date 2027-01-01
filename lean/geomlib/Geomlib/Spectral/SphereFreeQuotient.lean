/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConstantCurvature
import Geomlib.Spectral.SphereQuotient

/-!
# Quotients of round spheres by free linear actions

Context (true and complete): pure mathematics, Riemannian geometry.

## Main definitions

* `IsFreeQuotient Γ q`: the metric space `Z` with the projection `q : S^m → Z` is `S^m / Γ`, for a
  group `Γ` of linear isometries that acts freely on the sphere.
* `KillingHopfSphere m`: the statement of the theorem of Killing and Hopf for closed manifolds of
  dimension `m` with sectional curvature `1`.

## Main statements

* `UnitSphere.vol_real_univ_sphere`: the volume of the unit sphere, with the distance of the vector
  space.
* `IsFreeQuotient.isMetricQuotient`: these quotients are quotients by finite groups of isometries.
* `IsFreeQuotient.linkRatio_eq`: `vol(S^m / Γ) = vol(S^m) / |Γ|`.
* `exists_isFreeQuotient`: the quotient by a finite group that acts freely exists.
* `exists_isFreeQuotient_neg`: the real projective space, with half of the volume of the sphere.
-/

open Set Module Bundle Manifold MeasureTheory Metric MetricMeasure InnerProductGeometry
open scoped Manifold Topology ContDiff

noncomputable section

/-- **`Z = S^m / Γ`** with the projection `q`, for a group `Γ` of linear isometries that acts freely
on the sphere with the distance along great circles. -/
structure IsFreeQuotient {m : ℕ} (Γ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)))) {Z : Type*} [MetricSpace Z] (q : RoundSphere m → Z) :
    Prop where
  eq_zero : ∀ g ∈ Γ, g ≠ 1 → ∀ v, g v = v → v = 0
  surjective : Function.Surjective q
  dist_eq : ∀ x y : RoundSphere m,
    dist (q x) (q y) = ⨅ g : Γ, InnerProductGeometry.angle x.1 (g.1 y.1)

/-- The statement of the theorem of Killing and Hopf, `killingHopfSphere`: a closed manifold of
dimension `m ≥ 2` with sectional curvature `1` is a quotient `S^m / Γ` with a finite group `Γ` of
linear isometries that acts freely on the sphere, and the projection is a local isometry. -/
def KillingHopfSphere (m : ℕ) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [ConnectedSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [IsManifold (𝓡 m) ∞ Z]
    [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z],
    2 ≤ m → HasCurvatureOne m Z → ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)))) (q : RoundSphere m → Z), Finite Γ ∧
        IsFreeQuotient Γ q ∧ IsLocalRiemannianIsometry (𝓡 m) (𝓡 m) q

/-! ### The volume of the sphere -/

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The volume of the unit sphere is the same for the distance of the vector space and for the
distance along great circles: `vol(S^m) = (m + 1) ω_{m+1}`. -/
theorem vol_real_univ_sphere {m : ℕ} (hm : 0 < m) :
    (vol m (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).real univ =
      (m + 1) * omega (m + 1) := by
  have h2 := euclideanHausdorffMeasure_image_coe (V := EuclideanSpace ℝ (Fin (m + 1))) m univ
  have h3 := (isometry_subtypeVal (s := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    |>.euclideanHausdorffMeasure_image (d := m) univ
  have h4 : vol m (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ =
      vol m (RoundSphere m) univ := h3.symm.trans h2
  rw [Measure.real, h4]
  exact RoundSphere.vol_univ hm

/-- The linear isometries of `V` act by isometries on the unit sphere. -/
def mapHom : (V ≃ₗᵢ[ℝ] V) →* (UnitSphere V ≃ᵢ UnitSphere V) where
  toFun := map
  map_one' := IsometryEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := IsometryEquiv.ext fun _ => Subtype.ext rfl

theorem coe_mapHom (φ : V ≃ₗᵢ[ℝ] V) (x : UnitSphere V) : (mapHom φ x).1 = φ x.1 := rfl

theorem mapHom_injective : Function.Injective (mapHom : (V ≃ₗᵢ[ℝ] V) →* _) := by
  intro φ ψ h
  refine LinearIsometryEquiv.ext fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, map_zero]
  have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have h2 : φ (‖v‖⁻¹ • v) = ψ (‖v‖⁻¹ • v) :=
    congrArg (fun g => (g ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 h1⟩).1) h
  rw [map_smul, map_smul] at h2
  exact smul_right_injective V (inv_ne_zero (norm_ne_zero_iff.2 hv)) h2

instance (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite Γ] : Finite (Γ.map mapHom) :=
  Finite.of_equiv _ (Γ.equivMapOfInjective _ mapHom_injective).toEquiv

end UnitSphere

/-- `vol(Z) / vol(S^m)` with the value of the volume of the sphere. -/
theorem linkRatio_eq_div {m : ℕ} (hm : 0 < m) (Z : Type*) [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] : linkRatio m Z = (vol m Z).real univ / ((m + 1) * omega (m + 1)) := by
  rw [linkRatio, UnitSphere.vol_real_univ_sphere hm]

/-- The round sphere has the ratio `1`. -/
theorem linkRatio_roundSphere {m : ℕ} (hm : 0 < m) : linkRatio m (RoundSphere m) = 1 := by
  have h := omega_pos (m + 1)
  rw [linkRatio_eq_div hm, RoundSphere.vol_univ hm, div_self (by positivity)]

/-- The round sphere has the curvature `1`. -/
theorem hasCurvatureOne_roundSphere (m : ℕ) : HasCurvatureOne m (RoundSphere m) :=
  fun x u v => riemannAt_sphere (V := EuclideanSpace ℝ (Fin (m + 1))) x u v

/-! ### Quotients by free linear actions -/

namespace IsFreeQuotient

variable {m : ℕ} {Γ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
  EuclideanSpace ℝ (Fin (m + 1)))}

/-- The quotient by a free linear action is a quotient by a group of isometries of the sphere. -/
theorem isMetricQuotient {Z : Type*} [MetricSpace Z] {q : RoundSphere m → Z}
    (hq : IsFreeQuotient Γ q) : IsMetricQuotient (Γ.map UnitSphere.mapHom) q := by
  refine ⟨hq.surjective, fun x y => ?_⟩
  rw [hq.dist_eq]
  exact (Γ.equivMapOfInjective _ UnitSphere.mapHom_injective).toEquiv.iInf_congr fun g => rfl

/-- A group that acts freely on the sphere has no points with isotropy. -/
theorem apply_ne {Z : Type*} [MetricSpace Z] {q : RoundSphere m → Z} (hq : IsFreeQuotient Γ q)
    {g : RoundSphere m ≃ᵢ RoundSphere m} (hg : g ∈ Γ.map UnitSphere.mapHom) (h1 : g ≠ 1)
    (x : RoundSphere m) : g x ≠ x := by
  obtain ⟨φ, hφ, rfl⟩ := hg
  exact fun h => x.coe_ne_zero (hq.eq_zero φ hφ (fun h2 => h1 (by rw [h2, map_one])) x.1
    (congrArg Subtype.val h))

end IsFreeQuotient

/-- The volume of `S^m / Γ`. -/
theorem IsFreeQuotient.linkRatio_eq {m : ℕ} (hm : 1 ≤ m) {Z : Type} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Γ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))}
    [Finite Γ] {q : RoundSphere m → Z} (hq : IsFreeQuotient Γ q) :
    linkRatio m Z = (Nat.card Γ : ℝ)⁻¹ := by
  have h1 := omega_pos (m + 1)
  have h2 : Nat.card (Γ.map UnitSphere.mapHom) = Nat.card Γ :=
    Subgroup.card_map_of_injective UnitSphere.mapHom_injective
  rw [linkRatio_eq_div hm, UnitSphere.vol_real_univ_quotient hm hq.isMetricQuotient, h2]
  field_simp

/-- The sphere is the quotient by the trivial group, so it satisfies the conclusion of
`KillingHopfSphere`. -/
theorem isFreeQuotient_id (m : ℕ) : IsFreeQuotient
    (⊥ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))))
    (id : RoundSphere m → RoundSphere m) where
  eq_zero g hg h := absurd (Subgroup.mem_bot.1 hg) h
  surjective := Function.surjective_id
  dist_eq x y := by
    have h1 : ∀ g : (⊥ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)))), angle x.1 (g.1 y.1) = dist x y := by
      rintro ⟨g, hg⟩
      obtain rfl := Subgroup.mem_bot.1 hg
      rfl
    rw [iInf_congr h1, ciInf_const]
    rfl

/-- The quotient by a finite group of linear isometries that acts freely on the sphere exists. -/
theorem exists_isFreeQuotient {m : ℕ} (Γ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)))) [Finite Γ]
    (h : ∀ g ∈ Γ, g ≠ 1 → ∀ v, g v = v → v = 0) :
    ∃ (Z : Type) (_ : MetricSpace Z) (q : RoundSphere m → Z), IsFreeQuotient Γ q := by
  obtain ⟨Z, _, q, h1, h2⟩ := exists_isMetricQuotient (Γ.map UnitSphere.mapHom)
  refine ⟨Z, _, q, h, h1, fun x y => ?_⟩
  rw [h2]
  exact ((Γ.equivMapOfInjective _ UnitSphere.mapHom_injective).toEquiv.iInf_congr fun g =>
    rfl).symm

private theorem eq_zero_of_neg_eq_self_real {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V}
    (h : -v = v) : v = 0 := by
  have h1 : (2 : ℝ) • v = 0 := by rw [two_smul, ← sub_neg_eq_add, h, sub_self]
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- Example: the real projective space `S^m / {1, -1}` has half of the volume of the sphere. -/
theorem exists_isFreeQuotient_neg {m : ℕ} (hm : 1 ≤ m) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (q : RoundSphere m → Z), IsFreeQuotient (Subgroup.zpowers (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))) q ∧
      linkRatio m Z = 1 / 2 := by
  set c : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearIsometryEquiv.neg ℝ with hc
  have h1 : c ^ 2 = 1 := by
    rw [sq]
    exact LinearIsometryEquiv.ext fun v => neg_neg v
  have h2 : c ≠ 1 := fun h => by
    have h3 : -EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) = EuclideanSpace.single 0 1 :=
      congrArg (fun g : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] _ => g (.single 0 1)) h
    simpa using eq_zero_of_neg_eq_self_real h3
  have h3 : Nat.card (Subgroup.zpowers c) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime h1 h2]
  have : Finite (Subgroup.zpowers c) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨Z, _, q, hq⟩ := exists_isFreeQuotient (Subgroup.zpowers c) fun g hg hg1 v hv => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact absurd (by rw [zpow_mul, zpow_ofNat, h1, one_zpow]) hg1
    · rw [zpow_add_one, zpow_mul, zpow_ofNat, h1, one_zpow, one_mul] at hv
      exact eq_zero_of_neg_eq_self_real hv
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  refine ⟨Z, _, _, this, q, hq, ?_⟩
  rw [hq.linkRatio_eq hm, h3]
  norm_num

end
