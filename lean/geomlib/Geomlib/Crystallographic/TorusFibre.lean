/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Manifold
import Geomlib.Crystallographic.Quotient
import Geomlib.Manifold.Riemannian.LinearLevelSets
import Geomlib.MeasureTheory.PlaneSections

/-!
# The fibres of the linear functions on a flat torus

Let `ξ ≠ 0` be a vector of the dual lattice of `L ⊂ ℝⁿ`. The function `ξ · x` on the torus `ℝⁿ / L`
has values in `ℝ / ℤ`.

## Main statements

* `FlatOrbifold.vol_image_mk_of_injOn`: the projection preserves the `d`-dimensional measure of the
  sets on which it is injective, for every `d`.
* `FlatOrbifold.torusFibre`: the fibre over `t`.
* `FlatOrbifold.vol_torusFibre`: every fibre has the area `|ξ| · vol (ℝⁿ / L)`.
* `FlatOrbifold.isConnected_torusFibre`: the fibre is connected, if `ξ · v = 1` for some `v ∈ L`.
* `FlatOrbifold.exists_mem_inner_eq_one`: this is so for a shortest vector `ξ`.
* `FlatOrbifold.torusSlab`: the part of the torus between two fibres.
* `FlatOrbifold.exists_riemannian_torus`: the torus is a flat Riemannian manifold, the fibres are
  minimal hypersurfaces, and two fibres bound a slab.
-/

open Module Set Metric Filter MeasureTheory MetricMeasure
open Bundle Manifold
open scoped Topology RealInnerProductSpace ENNReal ContDiff

namespace FlatOrbifold

open Orbifold

section image

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ]

/-- **The projection preserves the `d`-dimensional measure** of a set on which it is injective, if
the group has no fixed points. -/
theorem vol_image_mk_of_injOn (h : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, γ x ≠ x) (d : ℕ) {A : Set E}
    (hA : MeasurableSet A) (hinj : InjOn (mk Γ) A) :
    vol d (Orbifold Γ) (mk Γ '' A) = vol d E A := by
  have h1 (x : E) : ∃ r > 0, ∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (mk Γ y) (mk Γ z) = dist y z :=
    let ⟨r, hr, h1⟩ := exists_isometry_ball fun γ hγ h1 => h γ hγ h1 x
    ⟨r, hr, fun y hy z hz => (h1 y hy z hz).1⟩
  choose r hr h1 using h1
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.countable_cover_nhds fun x => ball_mem_nhds x (hr x)
  have : Countable T := hT
  obtain ⟨x₀, hx₀⟩ : T.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcover.symm ▸ mem_univ (0 : E))
    exact ⟨y, hy⟩
  have : Nonempty T := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨c, hc⟩ := exists_surjective_nat T
  let V : ℕ → Set E := fun i => ball (c i : E) (r (c i))
  set B : ℕ → Set E := fun i => A ∩ disjointed V i
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    hA.inter (MeasurableSet.disjointed (fun _ => measurableSet_ball) i)
  have hU : ⋃ i, B i = A := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
    intro x _
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover.symm ▸ mem_univ x)
    obtain ⟨i, hi⟩ := hc ⟨y, hy⟩
    exact mem_iUnion.2 ⟨i, by simpa only [V, hi] using hxy⟩
  have hd : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
    ((disjoint_disjointed _) hij).mono inter_subset_right inter_subset_right
  have h2 : ∀ i, vol d (Orbifold Γ) (mk Γ '' B i) = vol d E (B i) := fun i => by
    have h3 : ∀ y ∈ B i, ∀ z ∈ B i, dist (mk Γ y) (mk Γ z) = dist y z := fun y hy z hz =>
      h1 (c i) y (disjointed_subset V i hy.2) z (disjointed_subset V i hz.2)
    have h4 : Isometry fun x : B i => mk Γ x := Isometry.of_dist_eq fun x y => h3 x x.2 y y.2
    have h5 := h4.euclideanHausdorffMeasure_image (d := d) univ
    have h6 := (isometry_subtypeVal (s := B i)).euclideanHausdorffMeasure_image (d := d) univ
    rw [image_univ, Subtype.range_coe] at h6
    rw [vol, vol, h6, ← h5, image_univ]
    congr 1
    ext p
    simp
  rw [← hU, image_iUnion, measure_iUnion (fun i j hij => ?_) fun i => ?_,
    measure_iUnion hd hB]
  · exact tsum_congr h2
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h3⟩
    have h4 := hinj hz.1 hy.1 h3
    exact disjoint_left.1 (hd hij) hy (h4 ▸ hz)
  · exact (hB i).image_of_continuousOn_injOn (continuous_mk Γ).continuousOn
      (hinj.mono inter_subset_left)

end image

variable {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}

theorem mk_translations_eq_iff {x y : EuclideanSpace ℝ (Fin n)} :
    mk (translations L) x = mk (translations L) y ↔ x - y ∈ L := by
  rw [mk_eq_mk]
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨v, hv⟩ := (translationsEquiv L).surjective γ
    rw [← hv, translationsEquiv_smul, Submodule.vadd_def, vadd_eq_add, add_sub_cancel_right]
    exact v.2
  · intro h
    exact ⟨translationsEquiv L ⟨x - y, h⟩, by
      rw [translationsEquiv_smul, Submodule.vadd_def, vadd_eq_add, sub_add_cancel]⟩

variable (L) in
/-- The fibre over `t ∈ ℝ / ℤ` of the map `x ↦ ξ · x` on the torus. -/
noncomputable def torusFibre (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Set (Orbifold (translations L)) :=
  mk (translations L) '' {x | ∃ k : ℤ, ⟪ξ, x⟫ = t + k}

variable {ξ : EuclideanSpace ℝ (Fin n)}

theorem mk_mem_torusFibre (hξ : ξ ∈ dual L) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    mk (translations L) x ∈ torusFibre L ξ t ↔ ∃ k : ℤ, ⟪ξ, x⟫ = t + k := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, ⟨k, hk⟩, hy⟩
  obtain ⟨l, hl⟩ := hξ _ (mk_translations_eq_iff.1 hy)
  refine ⟨k - l, ?_⟩
  rw [inner_sub_right] at hl
  push_cast
  linarith

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- A measurable set with exactly one point in every class modulo the lattice. -/
private theorem exists_strict_domain : ∃ D : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet D ∧
    volume.real D = ZLattice.covolume L volume ∧ volume D ≠ ⊤ ∧
      InjOn (mk (translations L)) D ∧ ∀ x, ∃ v ∈ L, v + x ∈ D := by
  set b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hb : Submodule.span ℤ (range b) = L := (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ
  have hF := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L)
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
  refine ⟨ZSpan.fundamentalDomain b, ZSpan.fundamentalDomain_measurableSet b,
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hF).symm,
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne, fun x hx y hy h => ?_, fun x => ?_⟩
  · obtain ⟨v, -, hv⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b y
    have h1 : x - y ∈ Submodule.span ℤ (range b) := hb.symm ▸ mk_translations_eq_iff.1 h
    have h2 := hv ⟨x - y, h1⟩ (by simpa [Submodule.vadd_def] using hx)
    have h3 := hv 0 (by simpa using hy)
    exact sub_eq_zero.1 (congrArg Subtype.val (h2.trans h3.symm))
  · obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    exact ⟨v, hb.le v.2, hv⟩

/-- The area of a fibre by the areas of the sections of a strict fundamental domain. -/
private theorem vol_torusFibre_eq_tsum (d : ℕ) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : MeasurableSet D) (hinj : InjOn (mk (translations L)) D) (hs : ∀ x, ∃ v ∈ L, v + x ∈ D)
    (hξ : ξ ∈ dual L) (h0 : ξ ≠ 0) (s t : ℝ) :
    vol d (Orbifold (translations L)) (torusFibre L ξ t) =
      ∑' k : ℤ, μHE[d] (D ∩ {x | ⟪ξ, x⟫ = s + k}) := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  set c : EuclideanSpace ℝ (Fin n) := ((t - s) / ‖ξ‖ ^ 2) • ξ
  have hc : ⟪ξ, c⟫ = t - s := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn]
  set A : Set (EuclideanSpace ℝ (Fin n)) := ⋃ k : ℤ, D ∩ {x | ⟪ξ, x⟫ = s + k}
  have hm : ∀ k : ℤ, MeasurableSet (D ∩ {x | ⟪ξ, x⟫ = s + k}) := fun k =>
    hD.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  have hA : MeasurableSet A := .iUnion hm
  have hAD : A ⊆ D := iUnion_subset fun k => inter_subset_left
  let τ := IsometryEquiv.addRight c
  have h1 : torusFibre L ξ t = mk (translations L) '' (τ '' A) := by
    ext p
    constructor
    · rintro ⟨x, ⟨k, hk⟩, rfl⟩
      obtain ⟨v, hv, hx⟩ := hs (x - c)
      obtain ⟨l, hl⟩ := hξ v hv
      refine ⟨v + (x - c) + c, ⟨_, mem_iUnion.2 ⟨k + l, hx, ?_⟩, rfl⟩,
        mk_translations_eq_iff.2 ?_⟩
      · rw [mem_ofPred_eq, inner_add_right, inner_sub_right, hl, hk, hc]
        push_cast
        ring
      · rwa [show v + (x - c) + c - x = v by abel]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨k, -, hk⟩ := mem_iUnion.1 hx
      refine ⟨x + c, ⟨k, ?_⟩, rfl⟩
      rw [inner_add_right, hc, hk]
      ring
  have h2 : InjOn (mk (translations L)) (τ '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have h3 := mk_translations_eq_iff.1 h
    rw [hinj (hAD hx) (hAD hy) (mk_translations_eq_iff.2 (by simpa [τ] using h3))]
  have h4 : MeasurableSet (τ '' A) := τ.toHomeomorph.measurableEmbedding.measurableSet_image' hA
  rw [h1, vol_image_mk_of_injOn apply_ne_of_mem_translations d h4 h2,
    vol, τ.isometry.euclideanHausdorffMeasure_image, measure_iUnion (fun k l hkl => ?_) hm]
  refine disjoint_left.2 fun x hx hx' => hkl ?_
  have h3 : s + (k : ℝ) = s + l := hx.2.symm.trans hx'.2
  exact_mod_cast add_left_cancel h3

/-- **The area of a fibre** of `ξ · x` on a flat torus is `|ξ|` times the volume of the torus. -/
theorem vol_torusFibre (hn : 0 < n) (hξ : ξ ∈ dual L) (h0 : ξ ≠ 0) (t : ℝ) :
    vol (n - 1) (Orbifold (translations L)) (torusFibre L ξ t) =
      ENNReal.ofReal (‖ξ‖ * ZLattice.covolume L volume) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨D, hD, hV, hDt, hinj, hs⟩ := exists_strict_domain (L := L)
  obtain ⟨h1, h2⟩ := EuclideanSpace.lintegral_section hD h0
  have h3 : ∫⁻ s : ℝ, μHE[m] (D ∩ {x | ⟪ξ, x⟫ = s}) =
      ∑' k : ℤ, ∫⁻ s in Ioc (0 : ℝ) 1, μHE[m] (D ∩ {x | ⟪ξ, x⟫ = s + k}) := by
    rw [← setLIntegral_univ, ← iUnion_Ioc_intCast ℝ,
      lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_intCast ℝ)]
    refine tsum_congr fun k => ?_
    have h4 := (measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)).setLIntegral_comp_preimage
      (measurableSet_Ioc (a := (k : ℝ)) (b := k + 1)) h1
    rw [← h4]
    congr 2
    ext s
    simp
  have h5 : ∀ k : ℤ, AEMeasurable (fun s : ℝ => μHE[m] (D ∩ {x | ⟪ξ, x⟫ = s + k}))
      (volume.restrict (Ioc 0 1)) := fun k => (h1.comp (measurable_add_const _)).aemeasurable
  rw [← lintegral_tsum h5] at h3
  have h4 : ∀ s : ℝ, ∑' k : ℤ, μHE[m] (D ∩ {x | ⟪ξ, x⟫ = s + k}) =
      vol m (Orbifold (translations L)) (torusFibre L ξ t) := fun s =>
    (vol_torusFibre_eq_tsum m hD hinj hs hξ h0 s t).symm
  simp only [h4, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one] at h3
  rw [Nat.add_sub_cancel, ← h3, h2, ENNReal.ofReal_mul (norm_nonneg ξ), ← hV,
    ofReal_measureReal hDt]

/-! ### Connected fibres -/

/-- If `ξ · v = 1` for a vector `v` of the lattice, the fibres are connected. -/
theorem isConnected_torusFibre (h : ∃ v ∈ L, ⟪ξ, v⟫ = 1) (t : ℝ) :
    IsConnected (torusFibre L ξ t) := by
  obtain ⟨v, hv, h1⟩ := h
  have h2 : torusFibre L ξ t = mk (translations L) '' {x | ⟪ξ, x⟫ = t} := by
    ext p
    constructor
    · rintro ⟨x, ⟨k, hk⟩, rfl⟩
      refine ⟨x - k • v, ?_, mk_translations_eq_iff.2 ?_⟩
      · rw [mem_ofPred_eq, inner_sub_right, hk, ← Int.cast_smul_eq_zsmul ℝ,
          real_inner_smul_right, h1]
        ring
      · rw [show x - k • v - x = -(k • v) by abel]
        exact neg_mem (L.smul_mem k hv)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨0, by rw [show ⟪ξ, x⟫ = t from hx, Int.cast_zero, add_zero]⟩, rfl⟩
  rw [h2]
  have h3 : Convex ℝ {x | ⟪ξ, x⟫ = t} := convex_hyperplane (innerₛₗ ℝ ξ).isLinear t
  refine IsConnected.image ⟨⟨t • v, ?_⟩, h3.isPreconnected⟩ _ (continuous_mk _).continuousOn
  rw [mem_ofPred_eq, real_inner_smul_right, h1, mul_one]

/-- A shortest vector `ξ` of the dual lattice has the product `1` with a vector of the lattice. -/
theorem exists_mem_inner_eq_one (hξ : ξ ∈ dual L) (h0 : ξ ≠ 0)
    (hmin : ∀ η ∈ dual L, η ≠ 0 → ‖ξ‖ ≤ ‖η‖) : ∃ v ∈ L, ⟪ξ, v⟫ = 1 := by
  let A : AddSubgroup ℤ :=
    { carrier := {k | ∃ v ∈ L, ⟪ξ, v⟫ = k}
      add_mem' := by
        rintro k l ⟨v, hv, h1⟩ ⟨w, hw, h2⟩
        exact ⟨v + w, add_mem hv hw, by rw [inner_add_right, h1, h2, Int.cast_add]⟩
      zero_mem' := ⟨0, zero_mem L, by simp⟩
      neg_mem' := by
        rintro k ⟨v, hv, h1⟩
        exact ⟨-v, neg_mem hv, by rw [inner_neg_right, h1, Int.cast_neg]⟩ }
  obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq A).1 inferInstance
  have hmem : ∀ v ∈ L, ∃ k : ℤ, ⟪ξ, v⟫ = d * k := fun v hv => by
    obtain ⟨k, hk⟩ := hξ v hv
    have h1 : k ∈ A := ⟨v, hv, hk⟩
    rw [← hd, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨l, rfl⟩ := h1
    exact ⟨l, by rw [hk, smul_eq_mul, Int.cast_mul, mul_comm]⟩
  have hd0 : (d : ℝ) ≠ 0 := fun h1 => by
    refine h0 (ext_inner_right ℝ fun w => ?_)
    have h2 : w ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [IsZLattice.span_top]
      trivial
    induction h2 using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, hk⟩ := hmem v hv
      rw [hk, h1, zero_mul, inner_zero_left]
    | zero => simp
    | add v w _ _ h3 h4 => rw [inner_add_right, h3, h4, inner_add_right]
    | smul a v _ h3 => rw [real_inner_smul_right, h3, real_inner_smul_right]
  have h2 : (d : ℝ)⁻¹ • ξ ∈ dual L := fun v hv => by
    obtain ⟨k, hk⟩ := hmem v hv
    exact ⟨k, by rw [real_inner_smul_left, hk, inv_mul_cancel_left₀ hd0]⟩
  have h3 := hmin _ h2 (smul_ne_zero (inv_ne_zero hd0) h0)
  have h4 : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have h5 : |(d : ℝ)| ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, le_inv_mul_iff₀ (abs_pos.2 hd0)] at h3
    exact le_of_mul_le_mul_right (by rwa [one_mul]) h4
  have h6 : |d| ≤ 1 := by exact_mod_cast h5
  have h7 : d ≠ 0 := by exact_mod_cast hd0
  have h8 : (1 : ℤ) ∈ A := by
    rw [← hd, AddSubgroup.mem_zmultiples_iff]
    exact ⟨d, by rcases abs_le.1 h6 with ⟨h8, h9⟩; interval_cases d <;> simp_all⟩
  obtain ⟨v, hv, h9⟩ := h8
  exact ⟨v, hv, by rw [h9, Int.cast_one]⟩

/-! ### Slabs -/

variable (L) in
/-- The part of the torus with `s ≤ ξ · x ≤ t` modulo `1`. -/
noncomputable def torusSlab (ξ : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    Set (Orbifold (translations L)) :=
  mk (translations L) '' {x | ⟪ξ, x⟫ ∈ Icc s t}

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem mk_mem_torusSlab (hξ : ξ ∈ dual L) (h1 : ∃ v ∈ L, ⟪ξ, v⟫ = 1)
    {x : EuclideanSpace ℝ (Fin n)} {s t : ℝ} :
    mk (translations L) x ∈ torusSlab L ξ s t ↔ ∃ k : ℤ, ⟪ξ, x⟫ ∈ Icc (s + k) (t + k) := by
  constructor
  · rintro ⟨y, ⟨h2, h3⟩, hy⟩
    obtain ⟨l, hl⟩ := hξ _ (mk_translations_eq_iff.1 hy)
    rw [inner_sub_right] at hl
    refine ⟨-l, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h2, h3⟩
    obtain ⟨v, hv, h1⟩ := h1
    have h4 : ⟪ξ, x - k • v⟫ = ⟪ξ, x⟫ - k := by
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, h1, mul_one]
    refine ⟨x - k • v, ⟨?_, ?_⟩, mk_translations_eq_iff.2 ?_⟩
    · rw [h4]
      linarith
    · rw [h4]
      linarith
    · rw [show x - k • v - x = -(k • v) by abel]
      exact neg_mem (L.smul_mem k hv)

/-! ### Fibres as minimal hypersurfaces -/

theorem isClosed_iff_preimage {S : Set (Orbifold (translations L))} :
    IsClosed S ↔ IsClosed (mk (translations L) ⁻¹' S) :=
  ((isOpenMap_mk.isQuotientMap (continuous_mk _) (mk_surjective _)).isClosed_preimage).symm

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The union of two fibres near one of its points, and the slab between them. -/
private theorem local_slab (hξ : ξ ∈ dual L) (h1 : ∃ v ∈ L, ⟪ξ, v⟫ = 1) {s t : ℝ} (hs : s < t)
    (ht : t < s + 1) (x : EuclideanSpace ℝ (Fin n))
    (hx : mk (translations L) x ∈ torusFibre L ξ s ∪ torusFibre L ξ t) :
    ∃ ε > 0, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ y, |⟪ξ, y⟫ - ⟪ξ, x⟫| < ε →
      (mk (translations L) y ∈ torusFibre L ξ s ∪ torusFibre L ξ t ↔ ⟪ξ, y⟫ = ⟪ξ, x⟫) ∧
        (mk (translations L) y ∈ torusSlab L ξ s t ↔ σ * (⟪ξ, y⟫ - ⟪ξ, x⟫) ≤ 0) := by
  simp only [mem_union, mk_mem_torusFibre hξ, mk_mem_torusSlab hξ h1, mem_Icc] at hx ⊢
  -- an integer that is larger than another one is larger by at least `1`
  have key : ∀ k l : ℤ, (k : ℝ) < l → (k : ℝ) + 1 ≤ l := fun k l h => by
    exact_mod_cast (show k < l by exact_mod_cast h)
  refine ⟨min (t - s) (s + 1 - t), lt_min (by linarith) (by linarith), ?_⟩
  rcases hx with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨-1, by norm_num, fun y hy => ?_⟩
    obtain ⟨h2, h3⟩ := lt_min_iff.1 hy
    rw [abs_lt] at h2 h3
    refine ⟨⟨?_, fun h => .inl ⟨k, by rw [h, hk]⟩⟩, ?_, fun h => ⟨k, ?_, ?_⟩⟩
    · rintro (⟨l, hl⟩ | ⟨l, hl⟩)
      all_goals
        rcases lt_trichotomy (k : ℝ) l with h | h | h
        · linarith [key _ _ h]
        · linarith
        · linarith [key _ _ h]
    · rintro ⟨l, h4, h5⟩
      by_contra! h6
      rcases le_or_gt (k : ℝ) l with h | h
      · linarith
      · linarith [key _ _ h]
    · linarith
    · linarith
  · refine ⟨1, one_ne_zero, fun y hy => ?_⟩
    obtain ⟨h2, h3⟩ := lt_min_iff.1 hy
    rw [abs_lt] at h2 h3
    refine ⟨⟨?_, fun h => .inr ⟨k, by rw [h, hk]⟩⟩, ?_, fun h => ⟨k, ?_, ?_⟩⟩
    · rintro (⟨l, hl⟩ | ⟨l, hl⟩)
      all_goals
        rcases lt_trichotomy (k : ℝ) l with h | h | h
        · linarith [key _ _ h]
        · linarith
        · linarith [key _ _ h]
    · rintro ⟨l, h4, h5⟩
      by_contra! h6
      rcases le_or_gt (l : ℝ) k with h | h
      · linarith
      · linarith [key _ _ h]
    · linarith
    · linarith

theorem isClosed_torusSlab (hξ : ξ ∈ dual L) (h1 : ∃ v ∈ L, ⟪ξ, v⟫ = 1) (s t : ℝ) :
    IsClosed (torusSlab L ξ s t) := by
  rw [isClosed_iff_preimage]
  have h2 : mk (translations L) ⁻¹' torusSlab L ξ s t =
      (fun x => ((⟪ξ, x⟫ : ℝ) : AddCircle (1 : ℝ))) ⁻¹' ((↑) '' Icc s t) := by
    ext x
    rw [mem_preimage, mk_mem_torusSlab hξ h1, mem_preimage]
    constructor
    · rintro ⟨k, h2, h3⟩
      refine ⟨⟪ξ, x⟫ - k, ⟨by linarith, by linarith⟩, ?_⟩
      rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
    · rintro ⟨r, ⟨h2, h3⟩, h4⟩
      rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h4
      obtain ⟨k, hk⟩ := h4
      rw [zsmul_eq_mul, mul_one] at hk
      exact ⟨k, by linarith, by linarith⟩
  rw [h2]
  exact ((isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed).preimage
    ((AddCircle.continuous_mk' 1).comp (by fun_prop))

theorem isClosed_torusFibre (hξ : ξ ∈ dual L) (h1 : ∃ v ∈ L, ⟪ξ, v⟫ = 1) (t : ℝ) :
    IsClosed (torusFibre L ξ t) := by
  have h2 : torusFibre L ξ t = torusSlab L ξ t t := by
    ext p
    obtain ⟨x, rfl⟩ := mk_surjective _ p
    rw [mk_mem_torusFibre hξ, mk_mem_torusSlab hξ h1]
    simp only [Icc_self, mem_singleton_iff]
  rw [h2]
  exact isClosed_torusSlab hξ h1 t t

/-- The boundary of a slab consists of two fibres. -/
theorem frontier_torusSlab (hξ : ξ ∈ dual L) (h0 : ξ ≠ 0) (h1 : ∃ v ∈ L, ⟪ξ, v⟫ = 1) {s t : ℝ}
    (hs : s < t) (ht : t < s + 1) :
    frontier (torusSlab L ξ s t) = torusFibre L ξ s ∪ torusFibre L ξ t := by
  rw [(isClosed_torusSlab hξ h1 s t).frontier_eq]
  ext p
  obtain ⟨x, rfl⟩ := mk_surjective _ p
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨k, h4, h5⟩ := (mk_mem_torusSlab hξ h1).1 h2
    by_contra h6
    rw [mem_union, mk_mem_torusFibre hξ, mk_mem_torusFibre hξ, not_or] at h6
    have h7 : IsOpen {y : EuclideanSpace ℝ (Fin n) | ⟪ξ, y⟫ ∈ Ioo (s + k) (t + k)} :=
      isOpen_Ioo.preimage (by fun_prop)
    refine h3 (mem_interior.2 ⟨mk (translations L) '' _, ?_, isOpenMap_mk _ h7, ⟨x, ⟨?_, ?_⟩, rfl⟩⟩)
    · rintro _ ⟨y, hy, rfl⟩
      exact (mk_mem_torusSlab hξ h1).2 ⟨k, Ioo_subset_Icc_self hy⟩
    · exact lt_of_le_of_ne h4 fun h => h6.1 ⟨k, h.symm⟩
    · exact lt_of_le_of_ne h5 fun h => h6.2 ⟨k, h⟩
  · intro h2
    obtain ⟨ε, hε, σ, hσ, h3⟩ := local_slab hξ h1 hs ht x h2
    refine ⟨((h3 x (by simpa using hε)).2).2 (by simp), fun h4 => ?_⟩
    have h5 : Continuous fun r : ℝ => x + (r * σ) • ξ := by fun_prop
    have h6 : ∀ᶠ r : ℝ in 𝓝 0, mk (translations L) (x + (r * σ) • ξ) ∈ torusSlab L ξ s t := by
      have h7 : Continuous fun r : ℝ => mk (translations L) (x + (r * σ) • ξ) :=
        (continuous_mk _).comp h5
      refine h7.continuousAt.eventually (mem_interior_iff_mem_nhds.1 ?_)
      simpa using h4
    have h7 : ∀ᶠ r : ℝ in 𝓝 0, |⟪ξ, x + (r * σ) • ξ⟫ - ⟪ξ, x⟫| < ε := by
      have h8 : Continuous fun r : ℝ => |⟪ξ, x + (r * σ) • ξ⟫ - ⟪ξ, x⟫| := by fun_prop
      exact h8.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨r, ⟨h8, h9⟩, hr⟩ := (((h6.and h7).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h10 := ((h3 _ h9).2).1 h8
    rw [inner_add_right, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      at h10
    have h11 : 0 < ‖ξ‖ := norm_pos_iff.2 h0
    have h12 : 0 < r := hr
    have h13 : 0 < r * σ ^ 2 * ‖ξ‖ ^ 2 := by positivity
    nlinarith

/-- **The torus as a flat Riemannian manifold.** For every vector `ξ` of the dual lattice with
`ξ · v = 1` for some `v ∈ L` the fibres of `ξ · x` are connected minimal hypersurfaces, and two
fibres bound a slab. -/
theorem exists_riemannian_torus (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Orbifold (translations L)))
      (_ : IsManifold (𝓡 n) ∞ (Orbifold (translations L)))
      (_ : RiemannianBundle fun x : Orbifold (translations L) => TangentSpace (𝓡 n) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        fun x : Orbifold (translations L) => TangentSpace (𝓡 n) x)
      (_ : IsRiemannianManifold (𝓡 n) (Orbifold (translations L))),
      RicciFlat (𝓡 n) (Orbifold (translations L)) ∧
      ∀ ξ ∈ dual L, (∃ v ∈ L, ⟪ξ, v⟫ = 1) → ∀ s t : ℝ, s < t → t < s + 1 →
        IsHypersurface (𝓡 n) (torusFibre L ξ t) ∧ IsConnected (torusFibre L ξ t) ∧
        IsMinimal (𝓡 n) (torusFibre L ξ t) ∧
        IsHypersurface (𝓡 n) (torusFibre L ξ s ∪ torusFibre L ξ t) ∧
        IsMinimal (𝓡 n) (torusFibre L ξ s ∪ torusFibre L ξ t) ∧
        IsDomainWithBoundary (𝓡 n) (torusSlab L ξ s t)
          (torusFibre L ξ s ∪ torusFibre L ξ t) := by
  have hq := isLocalHomeomorph_mk (Γ := translations L) apply_ne_of_mem_translations
  have hs := mk_surjective (translations L)
  obtain ⟨i1, i2, i3, i4, h3, h4⟩ := hq.exists_riemannianMetric hs
    (hasIsometricTransitions_mk (Γ := translations L)) (.refl ℝ (EuclideanSpace ℝ (Fin n)))
  have h5 : IsRiemannianManifold (𝓡 n) (Orbifold (translations L)) := by
    refine h3.isRiemannianManifold hs (fun x => ⟨hq.localInverseAt x,
      hq.localInverseAt_apply_self, (h4 x).of_le (by simp), ?_⟩)
      (fun x y => by simpa using lipschitzWith_mk (translations L) x y) fun x y c hc => ?_
    · filter_upwards [(hq.localInverseAt x).open_source.mem_nhds
        hq.apply_self_mem_localInverseAt_source] with z hz
      exact hq.apply_localInverseAt_of_mem hz
    · obtain ⟨γ, hγ⟩ := exists_dist_mk_eq (Γ := translations L) x y
      refine ⟨x, γ • y, rfl, mk_smul γ y, ?_⟩
      rw [edist_dist, ← hγ, ← edist_dist]
      exact hc.le
  refine ⟨i1, i2, i3, i4, h5, (h3.ricciFlat_iff hs).2 (ricciFlat_vectorSpace _),
    fun ξ hξ h1 s t hst hts => ?_⟩
  have h0 : ξ ≠ 0 := by
    rintro rfl
    obtain ⟨v, -, h1⟩ := h1
    simp at h1
  have h6 : IsLinearLevelSet (mk (translations L)) ξ (torusFibre L ξ s ∪ torusFibre L ξ t) :=
    fun x hx => by
      obtain ⟨ε, hε, σ, -, h⟩ := local_slab hξ h1 hst hts x hx
      exact ⟨ε, hε, fun y hy => (h y hy).1⟩
  have h7 : IsLinearLevelSet (mk (translations L)) ξ (torusFibre L ξ t) := fun x hx => by
    rw [mk_mem_torusFibre hξ] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨1, one_pos, fun y hy => ?_⟩
    rw [mk_mem_torusFibre hξ]
    refine ⟨?_, fun h => ⟨k, by rw [h, hk]⟩⟩
    rintro ⟨l, hl⟩
    rw [hl, hk, add_sub_add_left_eq_sub] at hy
    have h8 : |l - k| < 1 := by exact_mod_cast hy
    rw [hl, hk, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h8)]
  have h8 := (isClosed_torusFibre hξ h1 s).union (isClosed_torusFibre hξ h1 t)
  exact ⟨h7.isHypersurface hq hs h3.contMDiff h4 h0 (isClosed_torusFibre hξ h1 t),
    isConnected_torusFibre h1 t, h7.isMinimal h3 hs, h6.isHypersurface hq hs h3.contMDiff h4 h0 h8,
    h6.isMinimal h3 hs, IsLinearLevelSet.isDomainWithBoundary hq hs h3.contMDiff h4 h0
      (isClosed_torusSlab hξ h1 s t) (frontier_torusSlab hξ h0 h1 hst hts)
      (local_slab hξ h1 hst hts)⟩

end FlatOrbifold
