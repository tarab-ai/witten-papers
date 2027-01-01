/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RemovablePoint
import Geomlib.Manifold.Riemannian.FlatChart
import Geomlib.Manifold.Riemannian.PoissonEquation

/-!
# Bounded solutions of Poisson's equation on a manifold without finitely many points

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

`M` is a compact Riemannian manifold of dimension `≥ 3`, `S` is a finite set of points that have
neighbourhoods with a flat metric, and `u` is bounded and smooth outside `S`, with `Δu = f` there.
If `f` is continuous on `M`, then `Δu = f` on `M` in the sense of distributions.

## Main statements

* `laplaceAt_sum_mul`: the Laplacian of a linear combination of functions that are smooth near a
  point.
* `integral_mul_laplaceAt_of_bounded`: the theorem.
* `integral_mul_nonneg_of_bounded`: if moreover `Δu = -g` with a smooth `g`, then `∫ u g ≥ 0`, the
  energy of `u`; `integral_mul_eq_integral_mul_of_bounded`: the form `∫ u g'` is symmetric.
-/

open Set Filter MeasureTheory Module Bundle MetricMeasure
open scoped Manifold Topology ContDiff Laplacian

noncomputable section

section sum

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

omit [T2Space M] in
/-- The Laplacian of a constant function is `0`. -/
theorem laplaceAt_const (a : ℝ) (x : M) : laplaceAt (𝓡 n) (fun _ => a) x = 0 := by
  have h1 : gradAt (𝓡 n) (fun _ : M => a) = gradAt (𝓡 n) (fun _ : M => (0 : ℝ)) :=
    funext fun y => ext_inner_right ℝ fun v => by
      rw [inner_gradAt, inner_gradAt, mvfderiv_const, mvfderiv_const]
  have h2 := laplaceAt_const_smul (I := 𝓡 n) (contMDiff_const (M := M) (c := (0 : ℝ))) 0 x
  have h3 : ((0 : ℝ) • fun _ : M => (0 : ℝ)) = fun _ => 0 := by
    ext
    simp
  rw [h3, zero_mul] at h2
  simpa only [laplaceAt, hessAt, h1] using h2

/-- **The Laplacian is linear** on functions that are smooth near the point. -/
theorem laplaceAt_sum_mul {ι : Type*} (s : Finset ι) (k : ι → ℝ) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) z) :
    laplaceAt (𝓡 n) (fun y => ∑ i ∈ s, k i * f i y) x = ∑ i ∈ s, k i * laplaceAt (𝓡 n) (f i) x := by
  classical
  -- replace the functions by functions that are smooth on `M`
  have h1 : ∀ i, ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ (i ∈ s → g =ᶠ[𝓝 x] f i) := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨g, hg, hgf⟩ := ContMDiffOn.exists_contMDiff_eventuallyEq (I := 𝓡 n) (f := f i)
        (U := {z | ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) z})
        (fun z hz => ContMDiffAt.contMDiffWithinAt hz) (hf i hi)
      exact ⟨g, hg, fun _ => hgf⟩
    · exact ⟨fun _ => 0, contMDiff_const, fun h => (hi h).elim⟩
  choose g hg hgf using h1
  have h2 : ∀ t : Finset ι, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ t, k i * g i y) ∧
      laplaceAt (𝓡 n) (fun y => ∑ i ∈ t, k i * g i y) x =
        ∑ i ∈ t, k i * laplaceAt (𝓡 n) (g i) x := fun t => by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contMDiff_const, laplaceAt_const 0 x⟩
    | insert i t hi ih =>
      have h3 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (k i • g i) := contMDiff_const.mul (hg i)
      have h4 : (fun y => ∑ j ∈ insert i t, k j * g j y) =
          k i • g i + fun y => ∑ j ∈ t, k j * g j y := funext fun y => by
        simp [Finset.sum_insert hi]
      rw [h4]
      refine ⟨h3.add ih.1, ?_⟩
      rw [laplaceAt_add h3 ih.1, laplaceAt_const_smul (hg i), ih.2, Finset.sum_insert hi]
  have h3 : (fun y => ∑ i ∈ s, k i * f i y) =ᶠ[𝓝 x] fun y => ∑ i ∈ s, k i * g i y := by
    have h4 : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, g i y = f i y :=
      (Finset.eventually_all s).2 fun i hi => hgf i hi
    filter_upwards [h4] with y hy
    exact Finset.sum_congr rfl fun i hi => by rw [hy i hi]
  rw [laplaceAt_congr_of_eventuallyEq ((h2 s).1 x) h3, (h2 s).2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [laplaceAt_congr_of_eventuallyEq (hg i x) (hgf i hi).symm]

omit [T2Space M] in
/-- The Laplacian of a function vanishes outside its support. -/
theorem laplaceAt_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    laplaceAt (𝓡 n) f x = 0 := by
  rw [laplaceAt_congr_of_eventuallyEq (contMDiffAt_const (c := (0 : ℝ)))
    (notMem_tsupport_iff_eventuallyEq.1 hx)]
  exact laplaceAt_const 0 x

end sum

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
private theorem ae_notMem_of_finite (hn : 3 ≤ n) {S : Set M} (hS : S.Finite) :
    ∀ᵐ x ∂vol n M, x ∉ S := by
  refine measure_eq_zero_iff_ae_notMem.1 ?_
  have : (Measure.hausdorffMeasure n : Measure M) S = 0 := by
    have := Measure.nullSingletonClass_hausdorff M (d := n) (by positivity)
    exact hS.measure_zero _
  rw [vol, Measure.euclideanHausdorffMeasure_def, smul_apply, this, smul_zero]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- The product of a continuous function and a function that is bounded and continuous outside a
finite set is integrable. -/
theorem integrable_mul_of_bounded [IsFiniteMeasure (vol n M)] (hn : 3 ≤ n) {S : Set M}
    (hS : S.Finite) {u f : M → ℝ} (hu : ContinuousOn u Sᶜ) {B : ℝ} (hB : ∀ x ∉ S, |u x| ≤ B)
    (hf : Continuous f) : Integrable (fun x => u x * f x) (vol n M) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have h6 : AEStronglyMeasurable u (vol n M) := by
    have h7 := hu.aestronglyMeasurable (μ := vol n M) hS.isClosed.measurableSet.compl
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_notMem_of_finite hn hS)] at h7
  refine Integrable.of_bound (h6.mul hf.aestronglyMeasurable) (|B| * C) ?_
  filter_upwards [ae_notMem_of_finite hn hS] with x hx
  rw [norm_mul]
  exact mul_le_mul ((hB x hx).trans (le_abs_self B)) (hC x (mem_univ x)) (norm_nonneg _)
    (abs_nonneg _)

/-- The case of a test function with support in the chart. -/
private theorem integral_mul_laplaceAt_of_chart (hn : 3 ≤ n) {S : Set M} (hS : S.Finite) {s : M}
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsFlatChart c)
    (hcs : c s = 0) {u f θ : M → ℝ}
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Sᶜ) {B : ℝ} (hB : ∀ x ∉ S, |u x| ≤ B) (hf : Continuous f)
    (huf : ∀ x ∉ S, laplaceAt (𝓡 n) u x = f x) (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hθs : tsupport θ ⊆ c.source ∩ (S \ {s})ᶜ) :
    ∫ x, u x * laplaceAt (𝓡 n) θ x ∂vol n M = ∫ x, f x * θ x ∂vol n M := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have hsm := hc.isSmoothChart
  -- the functions in the chart
  let U : Set (EuclideanSpace ℝ (Fin n)) := c.target ∩ c.symm ⁻¹' (S \ {s})ᶜ
  have hU : IsOpen U := c.isOpen_inter_preimage_symm (hS.subset sdiff_subset).isClosed.isOpen_compl
  have hUS : ∀ y ∈ U \ {0}, c.symm y ∉ S := fun y hy h => by
    refine hy.1.2 ⟨h, fun h1 => hy.2 ?_⟩
    rw [mem_singleton_iff] at h1 ⊢
    rw [← c.right_inv hy.1.1, h1, hcs]
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := u ∘ c.symm
  let t : EuclideanSpace ℝ (Fin n) → ℝ := c.target.indicator (θ ∘ c.symm)
  have hθc : HasCompactSupport θ := .of_compactSpace _
  have hθs' : tsupport θ ⊆ c.source := hθs.trans inter_subset_left
  have ht1 : tsupport t ⊆ c '' tsupport θ := c.tsupport_indicator_comp_symm_subset hθc hθs'
  have ht2 : ContDiff ℝ ∞ t := hsm.contDiff_indicator hθ hθc hθs'
  have ht3 : tsupport t ⊆ U := ht1.trans (by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨c.map_source (hθs' hx), ?_⟩
    rw [mem_preimage, c.left_inv (hθs' hx)]
    exact (hθs hx).2)
  have ht4 : HasCompactSupport t := (hθc.isCompact.image_of_continuousOn
    (c.continuousOn.mono hθs')).of_isClosed_subset (isClosed_tsupport _) ht1
  have hSo : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  have h1 := integral_mul_laplacian_of_bounded (by simpa using hn) hU (φ := φ) (f := f ∘ c.symm)
    (θ := t) (B := B) ?_ (fun y hy => hB _ (hUS y hy))
    (hf.comp_continuousOn (c.continuousOn_symm.mono inter_subset_left)) ?_
    (ht2.of_le (by simp)) ht4 ht3
  · have h2 : ∀ x ∉ c.source, u x * laplaceAt (𝓡 n) θ x = 0 := fun x hx => by
      rw [laplaceAt_eq_zero_of_notMem_tsupport fun h => hx (hθs' h), mul_zero]
    have h3 : ∀ x ∉ c.source, f x * θ x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hθs' h), mul_zero]
    have h4 : ∀ y ∉ c.target, φ y * Δ t y = 0 := fun y hy => by
      rw [laplacian_eq_zero_of_notMem_tsupport fun h => hy (ht3 h).1, mul_zero]
    have h5 : ∀ y ∉ c.target, (f ∘ c.symm) y * t y = 0 := fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (ht3 h).1, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h4,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h5] at h1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h3, vol_eq_riemannianVolume,
      hc.setIntegral_eq, hc.setIntegral_eq]
    refine Eq.trans ?_ (h1.trans ?_)
    · refine setIntegral_congr_fun c.open_target.measurableSet fun y hy => ?_
      have h6 : t =ᶠ[𝓝 y] θ ∘ c.symm := by
        filter_upwards [c.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
      rw [hc.laplaceAt_symm hy (.of_forall fun z => hθ z),
        (InnerProductSpace.laplacian_congr_nhds h6).self_of_nhds]
      rfl
    · refine setIntegral_congr_fun c.open_target.measurableSet fun y hy => ?_
      simp only [t, indicator_of_mem hy]
      rfl
  · refine ContDiffOn.of_le (n := ∞) ?_ (by simp)
    exact contMDiffOn_iff_contDiffOn.1 (hu.comp (hsm.contMDiffOn_symm.mono
      (sdiff_subset.trans inter_subset_left)) hUS)
  · intro y hy
    rw [← hc.laplaceAt_symm hy.1.1, huf _ (hUS y hy)]
    · rfl
    · filter_upwards [hSo.mem_nhds (hUS y hy)] with z hz using hu.contMDiffAt (hSo.mem_nhds hz)

/-- The case of a test function with support outside the set. -/
private theorem integral_mul_laplaceAt_of_compl {S : Set M} (hS : S.Finite)
    {u f θ : M → ℝ} (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Sᶜ)
    (huf : ∀ x ∉ S, laplaceAt (𝓡 n) u x = f x) (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hθs : tsupport θ ⊆ Sᶜ) :
    ∫ x, u x * laplaceAt (𝓡 n) θ x ∂vol n M = ∫ x, f x * θ x ∂vol n M := by
  have hSc : IsClosed S := hS.isClosed
  obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n) (n := ⊤) hSc
    (isClosed_tsupport θ) (disjoint_left.2 fun x hx hx' => hθs hx' hx)
  let v : M → ℝ := fun x => η x * u x
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v := fun x => by
    by_cases hx : x ∈ S
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hη0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp only [v, hy, zero_mul]
    · exact (η.contMDiff x).mul (hu.contMDiffAt (hSc.isOpen_compl.mem_nhds hx))
  have h1 : ∀ x ∈ tsupport θ, v =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [hη1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp only [v, hy, one_mul]
  have h2 : ∀ x, u x * laplaceAt (𝓡 n) θ x = v x * laplaceAt (𝓡 n) θ x := fun x => by
    by_cases hx : x ∈ tsupport θ
    · rw [(h1 x hx).self_of_nhds]
    · rw [laplaceAt_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have h3 : ∀ x, θ x * laplaceAt (𝓡 n) v x = f x * θ x := fun x => by
    by_cases hx : x ∈ tsupport θ
    · rw [laplaceAt_congr_of_eventuallyEq (hu.contMDiffAt (hSc.isOpen_compl.mem_nhds (hθs hx)))
        (h1 x hx), huf x (hθs hx), mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]
  simp only [h2]
  rw [integral_mul_laplaceAt_comm hv hθ]
  simp only [h3]

/-- **Finitely many points with flat neighbourhoods are removable for bounded solutions of Poisson's
equation** on a compact manifold of dimension `≥ 3`. -/
theorem integral_mul_laplaceAt_of_bounded (hn : 3 ≤ n) {S : Set M} (hS : S.Finite)
    (hc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsFlatChart c ∧
      s ∈ c.source ∧ c s = 0) {u f θ : M → ℝ}
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Sᶜ) {B : ℝ} (hB : ∀ x ∉ S, |u x| ≤ B) (hf : Continuous f)
    (huf : ∀ x ∉ S, laplaceAt (𝓡 n) u x = f x) (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ) :
    ∫ x, u x * laplaceAt (𝓡 n) θ x ∂vol n M = ∫ x, f x * θ x ∂vol n M := by
  classical
  have := hS.to_subtype
  have := Fintype.ofFinite S
  have := isFiniteMeasure_vol n M
  choose c hc hsc hcs using hc
  have hSc : IsClosed S := hS.isClosed
  -- a partition of unity: the sets round the points of `S`, and the complement of `S`
  let U : Option S → Set M := fun i =>
    i.elim Sᶜ fun s => (c s s.2).source ∩ (S \ {(s : M)})ᶜ
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | s)
    · exact hSc.isOpen_compl
    · exact (c s s.2).open_source.inter (hS.subset sdiff_subset).isClosed.isOpen_compl
  have hUc : univ ⊆ ⋃ i, U i := fun x _ => by
    rw [mem_iUnion]
    by_cases hx : x ∈ S
    · exact ⟨some ⟨x, hx⟩, hsc x hx, fun h => h.2 rfl⟩
    · exact ⟨none, hx⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ U hU hUc
  have hψs : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ψ i x * θ x := fun i =>
    (ψ i).contMDiff.mul hθ
  have hψt : ∀ i, tsupport (fun x => ψ i x * θ x) ⊆ U i := fun i =>
    tsupport_mul_subset_left.trans (hψ i)
  have h1 : ∀ i, ∫ x, u x * laplaceAt (𝓡 n) (fun x => ψ i x * θ x) x ∂vol n M =
      ∫ x, f x * (ψ i x * θ x) ∂vol n M := by
    rintro (_ | s)
    · exact integral_mul_laplaceAt_of_compl hS hu huf (hψs none) (hψt none)
    · exact integral_mul_laplaceAt_of_chart hn hS (hc s s.2) (hcs s s.2) hu hB hf huf
        (hψs (some s)) (hψt (some s))
  have h2 : ∀ x, ∑ i, ψ i x * θ x = θ x := fun x => by
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ψ.sum_eq_one (mem_univ x), one_mul]
  have h3 : ∀ x, laplaceAt (𝓡 n) θ x = ∑ i, laplaceAt (𝓡 n) (fun x => ψ i x * θ x) x := fun x => by
    have h4 := laplaceAt_sum_mul (n := n) Finset.univ (fun _ => (1 : ℝ)) (x := x)
      (f := fun i x => ψ i x * θ x) fun i _ => .of_forall fun z => hψs i z
    simpa only [one_mul, h2] using h4
  have hi : ∀ i, Integrable (fun x => u x * laplaceAt (𝓡 n) (fun x => ψ i x * θ x) x)
      (vol n M) := fun i =>
    integrable_mul_of_bounded hn hS hu.continuousOn hB (continuous_laplaceAt (hψs i))
  have hi' : ∀ i, Integrable (fun x => f x * (ψ i x * θ x)) (vol n M) := fun i =>
    (hf.mul (hψs i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc ∫ x, u x * laplaceAt (𝓡 n) θ x ∂vol n M
      = ∫ x, ∑ i, u x * laplaceAt (𝓡 n) (fun x => ψ i x * θ x) x ∂vol n M := by
        simp only [h3, Finset.mul_sum]
    _ = ∑ i, ∫ x, f x * (ψ i x * θ x) ∂vol n M := by
        rw [integral_finsetSum _ fun i _ => hi i]
        exact Finset.sum_congr rfl fun i _ => h1 i
    _ = ∫ x, f x * θ x ∂vol n M := by
        rw [← integral_finsetSum _ fun i _ => hi' i]
        simp only [← Finset.mul_sum, h2]

/-- A solution of `Δu = -g` that is smooth on `M`, from a bounded solution outside `S`. -/
private theorem exists_contMDiff_of_bounded (hn : 3 ≤ n) {S : Set M} (hS : S.Finite)
    (hc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsFlatChart c ∧
      s ∈ c.source ∧ c s = 0) {u g : M → ℝ}
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Sᶜ) {B : ℝ} (hB : ∀ x ∉ S, |u x| ≤ B)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (hug : ∀ x ∉ S, laplaceAt (𝓡 n) u x = -g x) :
    ∃ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v ∧ ∀ x, laplaceAt (𝓡 n) v x = -g x := by
  refine exists_laplaceAt_eq_of_integral_eq_zero hg.neg ?_
  have h := integral_mul_laplaceAt_of_bounded (f := fun x => -g x) hn hS hc hu hB
    hg.continuous.neg hug (θ := fun _ => 1) contMDiff_const
  simpa [laplaceAt_const] using h.symm

/-- **The energy of a bounded solution is not negative**: if `u` is bounded and `Δu = -g` outside
the finite set `S`, with a smooth function `g` on `M`, then `∫ u g ≥ 0`. -/
theorem integral_mul_nonneg_of_bounded (hn : 3 ≤ n) {S : Set M} (hS : S.Finite)
    (hc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsFlatChart c ∧
      s ∈ c.source ∧ c s = 0) {u g : M → ℝ}
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Sᶜ) {B : ℝ} (hB : ∀ x ∉ S, |u x| ≤ B)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (hug : ∀ x ∉ S, laplaceAt (𝓡 n) u x = -g x) :
    0 ≤ ∫ x, u x * g x ∂vol n M := by
  obtain ⟨v, hv, hvg⟩ := exists_contMDiff_of_bounded hn hS hc hu hB hg hug
  have h1 := integral_mul_laplaceAt_of_bounded (f := fun x => -g x) hn hS hc hu hB
    hg.continuous.neg hug hv
  have h2 := integral_mul_laplaceAt_self_nonpos hv
  simp only [hvg, mul_neg, neg_mul, integral_neg] at h1 h2
  simp only [mul_comm (v _)] at h2
  linarith

/-- **The symmetry of the energy** of two bounded solutions: if `Δu = -g` and `Δv = -k` outside the
finite set `S`, then `∫ u k = ∫ v g`. -/
theorem integral_mul_eq_integral_mul_of_bounded (hn : 3 ≤ n) {S : Set M} (hS : S.Finite)
    (hc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsFlatChart c ∧
      s ∈ c.source ∧ c s = 0) {u v g k : M → ℝ}
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Sᶜ) {B : ℝ} (hB : ∀ x ∉ S, |u x| ≤ B)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (hug : ∀ x ∉ S, laplaceAt (𝓡 n) u x = -g x)
    (hv : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ v Sᶜ) {C : ℝ} (hC : ∀ x ∉ S, |v x| ≤ C)
    (hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k) (hvk : ∀ x ∉ S, laplaceAt (𝓡 n) v x = -k x) :
    ∫ x, u x * k x ∂vol n M = ∫ x, v x * g x ∂vol n M := by
  obtain ⟨u', hu', hug'⟩ := exists_contMDiff_of_bounded hn hS hc hu hB hg hug
  obtain ⟨v', hv', hvk'⟩ := exists_contMDiff_of_bounded hn hS hc hv hC hk hvk
  have h1 := integral_mul_laplaceAt_of_bounded (f := fun x => -g x) hn hS hc hu hB
    hg.continuous.neg hug hv'
  have h2 := integral_mul_laplaceAt_of_bounded (f := fun x => -k x) hn hS hc hv hC
    hk.continuous.neg hvk hu'
  have h3 := integral_mul_laplaceAt_comm hu' hv'
  simp only [hug', hvk', mul_neg, neg_mul, integral_neg, neg_inj] at h1 h2 h3
  rw [h1, h2]
  simp only [mul_comm (u' _), mul_comm (v' _)] at h3
  exact h3.symm
