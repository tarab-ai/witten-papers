/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Curvature
import Geomlib.Manifold.Riemannian.Descent
import Geomlib.Manifold.Riemannian.IsometrySmooth
import Geomlib.Spectral.MetricQuotient

/-!
# Quotients of closed manifolds with `Ric ≥ 0`

## Main statements

* `IsClosedRicciNonneg.quotient`: the metric quotient of a closed manifold with `Ric ≥ 0` by a
  finite group of isometries that acts freely is a closed manifold with `Ric ≥ 0`. The isometries
  are only assumed to preserve the distances.
* `IsMetricQuotient.vol_real_univ`: the volume of the quotient.
* `IsMetricQuotient.firstEigenvalue_eq`: the lowest eigenvalue of the quotient from the energy of
  the invariant functions.
* `IsMetricQuotient.comp_iff`, `IsMetricQuotient.exists_factor`: quotients in two steps. So a
  quotient by an infinite group can be written as a quotient by a finite group.
-/

open MeasureTheory Set Filter Metric Module Bundle MetricMeasure
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

/-- **The quotient of a closed manifold with `Ric ≥ 0`** by a finite group of isometries that acts
freely. -/
theorem IsClosedRicciNonneg.quotient {n : ℕ} {X P : Type*} [MetricSpace X] [MetricSpace P]
    (hX : IsClosedRicciNonneg n X) {G : Subgroup (X ≃ᵢ X)} [Finite G]
    (hG : ∀ g ∈ G, g ≠ 1 → ∀ x, g x ≠ x) {q : X → P} (hq : IsMetricQuotient G q) :
    IsClosedRicciNonneg n P := by
  obtain ⟨_, _, _, _, _, _, _, hR⟩ := hX
  have : CompactSpace P := hq.1.compactSpace hq.continuous
  have : ConnectedSpace P := hq.1.connectedSpace hq.continuous
  have hF : ∀ x, x ∉ IsMetricQuotient.fixedPoints G := fun x ⟨g, hg, hg1, hx⟩ => hG g hg hg1 x hx
  have ho : IsOpenMap q := by
    refine isOpenMap_iff_nhds_le.2 fun x s hs => ?_
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hs)
    refine Metric.mem_nhds_iff.2 ⟨ε, hε, ?_⟩
    rw [← hq.image_ball]
    exact image_subset_iff.2 h
  refine (isLocalHomeomorph_of_isometry_ball ho fun x => ?_).isClosedRicciNonneg (I := 𝓡 n) hq.1
    (fun x y hxy => ?_) finrank_euclideanSpace_fin
    (fun x y => by simpa using hq.lipschitzWith x y) (fun x y c hc => ?_) hR
  · obtain ⟨r, hr, h⟩ := hq.exists_isometry_ball (hF x)
    exact ⟨r, hr, fun y hy z hz => (h y hy z hz).1⟩
  · obtain ⟨g, hg, h⟩ := hq.eq_iff.1 hxy.symm
    exact ⟨g, h, g.contMDiff_riemannian x, .of_forall fun z => hq.apply_eq hg z,
      g.inner_mfderiv x⟩
  · obtain ⟨g, hg⟩ := hq.exists_dist_eq x y
    refine ⟨x, g.1 y, rfl, hq.apply_eq g.2 y, ?_⟩
    rw [edist_dist, ← hg, ← edist_dist]
    exact hc.le

namespace IsMetricQuotient

section volume

variable {n : ℕ} {X P : Type*} [MetricSpace X] [MetricSpace P] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace P] [BorelSpace P] {G : Subgroup (X ≃ᵢ X)} [Finite G] {q : X → P}

/-- The volume of the quotient is the volume of the space divided by the order of the group. -/
theorem vol_real_univ [SecondCountableTopology X] (hq : IsMetricQuotient G q)
    (h0 : vol n X (fixedPoints G) = 0) :
    (vol n P).real univ = (vol n X).real univ / Nat.card G := by
  have h1 : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 := congrArg (fun μ : Measure P => μ.real univ) (hq.map_vol h0)
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_natCast, measureReal_def,
    Measure.map_apply hq.continuous.measurable MeasurableSet.univ, preimage_univ,
    ← measureReal_def] at h2
  rw [h2, mul_div_cancel_left₀ _ h1]

/-- **The lowest eigenvalue of the quotient** is `b` if `b` is a lower bound of the energy of the
invariant functions of mean `0` and is reached by one of them. -/
theorem firstEigenvalue_eq [SecondCountableTopology X] (hq : IsMetricQuotient G q)
    (h0 : vol n X (fixedPoints G) = 0) {b : ℝ}
    (h : ∀ u : X → ℝ, (∃ K, LipschitzWith K u) → (∀ g ∈ G, ∀ x, u (g x) = u x) →
      b * variance (vol n X) u ≤ energy (vol n X) u)
    (h' : ∃ v : X → ℝ, (∃ K, LipschitzWith K v) ∧ (∀ g ∈ G, ∀ x, v (g x) = v x) ∧
      0 < variance (vol n X) v ∧ energy (vol n X) v ≤ b * variance (vol n X) v) :
    firstEigenvalue (vol n P) = b := by
  obtain ⟨v, ⟨K, hK⟩, hvG, hv0, hv⟩ := h'
  obtain ⟨u, hu, huv⟩ := hq.exists_lipschitzWith_comp_eq hK hvG
  have h1 : variance ((vol n X).map q) u = variance (vol n X) v := by
    rw [hq.variance_map hu.continuous]
    simp only [huv]
  have h2 : energy ((vol n X).map q) u = energy (vol n X) v := by
    rw [hq.energy_map h0 hu.continuous]
    simp only [huv]
  rw [hq.firstEigenvalue_vol h0]
  refine le_antisymm ?_ (le_csInf ⟨_, u, ⟨K, hu⟩, h1 ▸ hv0, rfl⟩ ?_)
  · refine (firstEigenvalue_le hu (h1 ▸ hv0)).trans ?_
    rwa [h1, h2, div_le_iff₀ hv0]
  · rintro _ ⟨w, ⟨L, hL⟩, hw0, rfl⟩
    rw [le_div_iff₀ hw0, hq.variance_map hL.continuous, hq.energy_map h0 hL.continuous]
    exact h _ ⟨_, hL.comp hq.lipschitzWith⟩ fun g hg x => congrArg w (hq.apply_eq hg x)

end volume

/-! ### Quotients in two steps -/

section steps

variable {X Y P : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace P] {G : Subgroup (X ≃ᵢ X)}
  {F : Subgroup (Y ≃ᵢ Y)} {r : X → Y}

private theorem iInf_dist_eq (hr : LipschitzWith 1 r)
    (hr' : ∀ x y, ∃ g ∈ G, r (g y) = r y ∧ dist x (g y) = dist (r x) (r y))
    (h1 : ∀ g ∈ G, ∃ f ∈ F, ∀ x, r (g x) = f (r x))
    (h2 : ∀ f ∈ F, ∃ g ∈ G, ∀ x, r (g x) = f (r x)) (x y : X) :
    ⨅ f : F, dist (r x) (f.1 (r y)) = ⨅ g : G, dist x (g.1 y) := by
  refine le_antisymm (le_ciInf fun ⟨g, hg⟩ => ?_) (le_ciInf fun ⟨f, hf⟩ => ?_)
  · obtain ⟨f, hf, h⟩ := h1 g hg
    refine (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩ (⟨f, hf⟩ : F)).trans ?_
    rw [← h]
    simpa using hr.dist_le_mul x (g y)
  · obtain ⟨g, hg, h⟩ := h2 f hf
    obtain ⟨g', hg', -, h3⟩ := hr' x (g y)
    refine (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
      (⟨g' * g, mul_mem hg' hg⟩ : G)).trans_eq ?_
    rw [← h]
    exact h3

/-- **Quotients in two steps.** `r : X → Y` is a projection whose fibres lie in the orbits of `G`,
and the elements of `G` induce those of `F`. Then `P` with `q'` is the quotient `Y / F` if and only
if it is with `q' ∘ r` the quotient `X / G`. -/
theorem comp_iff (hs : Function.Surjective r) (hr : LipschitzWith 1 r)
    (hr' : ∀ x y, ∃ g ∈ G, r (g y) = r y ∧ dist x (g y) = dist (r x) (r y))
    (h1 : ∀ g ∈ G, ∃ f ∈ F, ∀ x, r (g x) = f (r x))
    (h2 : ∀ f ∈ F, ∃ g ∈ G, ∀ x, r (g x) = f (r x)) {q' : Y → P} :
    IsMetricQuotient G (q' ∘ r) ↔ IsMetricQuotient F q' := by
  refine ⟨fun h => ⟨h.1.of_comp, hs.forall₂.2 fun x y => ?_⟩, fun h =>
    ⟨h.1.comp hs, fun x y => ?_⟩⟩
  · rw [iInf_dist_eq hr hr' h1 h2]
    exact h.2 x y
  · rw [← iInf_dist_eq hr hr' h1 h2]
    exact h.2 (r x) (r y)

/-- A quotient `q : X → X / G` factors through `r`, in the situation of `comp_iff`. -/
theorem exists_factor (hs : Function.Surjective r) (hr : LipschitzWith 1 r)
    (hr' : ∀ x y, ∃ g ∈ G, r (g y) = r y ∧ dist x (g y) = dist (r x) (r y))
    (h1 : ∀ g ∈ G, ∃ f ∈ F, ∀ x, r (g x) = f (r x))
    (h2 : ∀ f ∈ F, ∃ g ∈ G, ∀ x, r (g x) = f (r x)) {q : X → P} (hq : IsMetricQuotient G q) :
    ∃ q' : Y → P, q' ∘ r = q ∧ IsMetricQuotient F q' := by
  have h : (q ∘ Function.surjInv hs) ∘ r = q := funext fun x => by
    obtain ⟨g, hg, -, h3⟩ := hr' (Function.surjInv hs (r x)) x
    rw [Function.surjInv_eq hs, dist_self] at h3
    refine Eq.trans (congrArg q (dist_eq_zero.1 h3)) (hq.apply_eq hg x)
  exact ⟨_, h, (comp_iff hs hr hr' h1 h2).1 (h.symm ▸ hq)⟩

end steps

end IsMetricQuotient

/-- The quotient by an isometry of order two without fixed points, for example by the antipodal map
of a sphere, is a closed manifold. -/
example {n : ℕ} {X P : Type*} [MetricSpace X] [MetricSpace P] (hX : IsClosedRicciNonneg n X)
    (e : X ≃ᵢ X) (h2 : e ^ (2 : ℤ) = 1) (he : ∀ x, e x ≠ x) {q : X → P}
    (hq : IsMetricQuotient (Subgroup.zpowers e) q) : IsClosedRicciNonneg n P := by
  have h1 : IsOfFinOrder e := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by exact_mod_cast h2⟩
  have : Finite (Subgroup.zpowers e) := finite_zpowers.2 h1
  refine hX.quotient (fun g hg hg1 x => ?_) hq
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact absurd (by rw [zpow_mul, h2, one_zpow]) hg1
  · rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
    exact he x

end
