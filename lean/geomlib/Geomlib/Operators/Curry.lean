/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Functions of two variables as functions with values in `L²`

For σ-finite measures `μ` on `X` and `ν` on `Y` the space `L²(X × Y; F)` is isometric to
`L²(X; L²(Y; F))`: the function `u` is mapped to `x ↦ u (x, ·)`.

## Main definitions

* `MeasureTheory.Lp.curry`: the isometry.

## Main statements

* `MeasureTheory.Lp.coeFn_curry`: `curry u x = u (x, ·)` for almost every `x`.
* `MeasureTheory.Lp.eq_top_of_indicatorConstLp_mem`,
  `MeasureTheory.Lp.eq_top_of_indicatorConstLp_prod_mem`: a closed subspace of `L^p` which contains
  the multiples of indicator functions, or, on a product space, only those of rectangles, is
  everything.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X Y 𝕜 F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞}

namespace MeasureTheory.Lp

section dense

variable [Fact (1 ≤ p)]

/-- A closed subspace of `L^p` which contains all multiples of indicator functions is everything. -/
theorem eq_top_of_indicatorConstLp_mem (hp : p ≠ ∞) {V : Submodule 𝕜 (Lp F p μ)}
    (hV : IsClosed (V : Set (Lp F p μ)))
    (h : ∀ (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : F),
      indicatorConstLp p hs hμs c ∈ V) : V = ⊤ := by
  refine (Submodule.eq_top_iff'.2 fun f => ?_)
  refine Lp.induction hp (motive := fun f => f ∈ V) (fun c s hs hμs => ?_)
    (fun f g hf hg _ h1 h2 => V.add_mem h1 h2) hV f
  rw [Lp.simpleFunc.coe_indicatorConst]
  exact h s hs hμs.ne c

theorem tendsto_indicatorConstLp_of_monotone (hp : p ≠ ∞) {s : ℕ → Set X}
    (hs : ∀ n, MeasurableSet (s n)) (hsμ : ∀ n, μ (s n) ≠ ∞) (hm : Monotone s) {t : Set X}
    (ht : MeasurableSet t) (htμ : μ t ≠ ∞) (h : ⋃ n, s n = t) (c : F) :
    Tendsto (fun n => indicatorConstLp p (hs n) (hsμ n) c) atTop
      (𝓝 (indicatorConstLp p ht htμ c)) := by
  refine tendsto_indicatorConstLp_set hp ?_
  have h1 (n : ℕ) : μ (symmDiff (s n) t) = μ t - μ (s n) := by
    have h2 : s n ⊆ t := h ▸ subset_iUnion s n
    rw [symmDiff_of_le h2, measure_sdiff h2 (hs n).nullMeasurableSet (hsμ n)]
  simp only [h1]
  have h2 := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [h] at h2
  have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ t)) h2 (Or.inl htμ)
  rwa [tsub_self] at h3

variable [SigmaFinite μ] [SigmaFinite ν]

/-- A closed subspace of `L^p(X × Y)` which contains the multiples of the indicator functions of all
rectangles is everything. -/
theorem eq_top_of_indicatorConstLp_prod_mem (hp : p ≠ ∞) {V : Submodule 𝕜 (Lp F p (μ.prod ν))}
    (hV : IsClosed (V : Set (Lp F p (μ.prod ν))))
    (h : ∀ (s : Set X) (t : Set Y), MeasurableSet s → MeasurableSet t → μ s ≠ ∞ → ν t ≠ ∞ →
      ∀ (hst : MeasurableSet (s ×ˢ t)) (hμ : μ.prod ν (s ×ˢ t) ≠ ∞) (c : F),
        indicatorConstLp p hst hμ c ∈ V) : V = ⊤ := by
  refine eq_top_of_indicatorConstLp_mem hp hV fun s hs hμs c => ?_
  set R : ℕ → Set (X × Y) := fun n => spanningSets μ n ×ˢ spanningSets ν n
  have hR (n : ℕ) : MeasurableSet (R n) :=
    (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n)
  have hRμ (n : ℕ) : μ.prod ν (R n) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_spanningSets_lt_top μ n).ne
      (measure_spanningSets_lt_top ν n).ne
  -- the parts in a rectangle of finite measure
  have key (n : ℕ) (s : Set (X × Y)) (hs : MeasurableSet s) :
      ∀ (t : Set (X × Y)) (ht : MeasurableSet t) (hμt : μ.prod ν t ≠ ∞), t = s ∩ R n →
        indicatorConstLp p ht hμt c ∈ V := by
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
    | empty =>
      intro t ht hμt h1
      simp only [empty_inter] at h1
      subst h1
      rw [indicatorConstLp_empty]
      exact V.zero_mem
    | basic s hs =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hs
      intro t ht hμt h1
      rw [prod_inter_prod] at h1
      subst h1
      exact h _ _ (ha.inter (measurableSet_spanningSets μ n))
        (hb.inter (measurableSet_spanningSets ν n))
        (measure_ne_top_of_subset inter_subset_right (measure_spanningSets_lt_top μ n).ne)
        (measure_ne_top_of_subset inter_subset_right (measure_spanningSets_lt_top ν n).ne) _ _ c
    | compl s hs ih =>
      intro t ht hμt h1
      have h2 : MeasurableSet (s ∩ R n) := hs.inter (hR n)
      have h3 : μ.prod ν (s ∩ R n) ≠ ∞ := measure_ne_top_of_subset inter_subset_right (hRμ n)
      have h4 : indicatorConstLp p ht hμt c =
          indicatorConstLp p (hR n) (hRμ n) c - indicatorConstLp p h2 h3 c := by
        have h5 := indicatorConstLp_disjoint_union (p := p) ht h2 hμt h3 (by
          rw [h1]
          exact (disjoint_compl_left.mono inter_subset_left inter_subset_left)) c
        rw [eq_sub_iff_add_eq, ← h5]
        congr 1
        rw [h1, ← union_inter_distrib_right, compl_union_self, univ_inter]
      rw [h4]
      exact V.sub_mem (h _ _ (measurableSet_spanningSets μ n) (measurableSet_spanningSets ν n)
        (measure_spanningSets_lt_top μ n).ne (measure_spanningSets_lt_top ν n).ne _ _ c)
          (ih _ h2 h3 rfl)
    | iUnion f hf hfm ih =>
      intro t ht hμt h1
      have m1 (k : ℕ) : MeasurableSet (accumulate f k ∩ R n) :=
        (MeasurableSet.biUnion (to_countable _) fun i _ => hfm i).inter (hR n)
      have m2 (k : ℕ) : μ.prod ν (accumulate f k ∩ R n) ≠ ∞ :=
        measure_ne_top_of_subset inter_subset_right (hRμ n)
      have h2 (k : ℕ) : indicatorConstLp p (m1 k) (m2 k) c ∈ V := by
        induction k with
        | zero => exact ih 0 _ _ _ (by rw [accumulate_zero_nat])
        | succ k hk =>
          have m3 := (hfm (k + 1)).inter (hR n)
          have m4 : μ.prod ν (f (k + 1) ∩ R n) ≠ ∞ :=
            measure_ne_top_of_subset inter_subset_right (hRμ n)
          have h5 := indicatorConstLp_disjoint_union (p := p) (m1 k) m3 (m2 k) m4
            ((disjoint_accumulate hf k.lt_succ_self).mono inter_subset_left inter_subset_left) c
          have h6 := V.add_mem hk (ih (k + 1) _ m3 m4 rfl)
          rw [← h5] at h6
          convert h6 using 2
          rw [accumulate_succ, union_inter_distrib_right]
      refine hV.mem_of_tendsto (tendsto_indicatorConstLp_of_monotone hp m1 m2
        (fun i j hij => inter_subset_inter_left _ (monotone_accumulate hij)) ht hμt ?_ c)
          (Eventually.of_forall h2)
      rw [← iUnion_inter, iUnion_accumulate, h1]
  refine hV.mem_of_tendsto (tendsto_indicatorConstLp_of_monotone hp
    (fun n => hs.inter (hR n)) (fun n => measure_ne_top_of_subset inter_subset_right (hRμ n))
    (fun n m hnm => ?_) hs hμs ?_ c) (Eventually.of_forall fun n => key n s hs _ _ _ rfl)
  · exact inter_subset_inter_right _ (prod_mono (monotone_spanningSets μ hnm)
      (monotone_spanningSets ν hnm))
  · rw [← inter_iUnion]
    refine inter_eq_left.2 fun x _ => mem_iUnion.2
      ⟨max (spanningSetsIndex μ x.1) (spanningSetsIndex ν x.2), ?_, ?_⟩
    · exact mem_spanningSets_of_index_le μ _ (le_max_left _ _)
    · exact mem_spanningSets_of_index_le ν _ (le_max_right _ _)

end dense

/-! ### The isometry -/

section graph

variable [SFinite ν]

private theorem ae_ae_of_ae_prod {F : Type*} {f g : X × Y → F} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ x ∂μ, (fun y => f (x, y)) =ᵐ[ν] fun y => g (x, y) :=
  Measure.ae_ae_of_ae_prod h

variable (𝕜 F μ ν) in
/-- The pairs `(u, w)` with `w x = u (x, ·)` for almost every `x`. -/
def curryGraph : Submodule 𝕜 (Lp F 2 (μ.prod ν) × Lp (Lp F 2 ν) 2 μ) where
  carrier := {q | ∀ᵐ x ∂μ, q.2 x =ᵐ[ν] fun y => q.1 (x, y)}
  add_mem' {q r} hq hr := by
    filter_upwards [hq, hr, ae_ae_of_ae_prod (Lp.coeFn_add q.1 r.1), Lp.coeFn_add q.2 r.2]
      with x h1 h2 h3 h4
    rw [Prod.snd_add, h4, Pi.add_apply]
    filter_upwards [h1, h2, h3, Lp.coeFn_add (q.2 x) (r.2 x)] with y e1 e2 e3 e4
    rw [e4, Prod.fst_add, e3, Pi.add_apply, Pi.add_apply, e1, e2]
  zero_mem' := by
    filter_upwards [ae_ae_of_ae_prod (Lp.coeFn_zero F 2 (μ.prod ν)),
      Lp.coeFn_zero (Lp F 2 ν) 2 μ] with x h1 h2
    rw [Prod.snd_zero, h2, Pi.zero_apply]
    filter_upwards [h1, Lp.coeFn_zero F 2 ν] with y e1 e2
    rw [e2, Prod.fst_zero, e1]
    rfl
  smul_mem' c q hq := by
    filter_upwards [hq, ae_ae_of_ae_prod (Lp.coeFn_smul c q.1), Lp.coeFn_smul c q.2]
      with x h1 h2 h3
    rw [Prod.smul_snd, h3, Pi.smul_apply]
    filter_upwards [h1, h2, Lp.coeFn_smul c (q.2 x)] with y e1 e2 e3
    rw [e3, Prod.smul_fst, e2, Pi.smul_apply, Pi.smul_apply, e1]

omit [NormedSpace 𝕜 F] in
theorem eNorm_sq_eq_lintegral (u : Lp F 2 (μ.prod ν)) :
    ‖u‖ₑ ^ 2 = ∫⁻ x, ∫⁻ y, ‖u (x, y)‖ₑ ^ 2 ∂ν ∂μ := by
  rw [Lp.eNorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable u)]
  exact lintegral_prod _ ((Lp.aestronglyMeasurable u).eNorm.pow_const 2)

theorem eNorm_eq_of_mem_curryGraph {q : Lp F 2 (μ.prod ν) × Lp (Lp F 2 ν) 2 μ}
    (hq : q ∈ curryGraph 𝕜 F μ ν) : ‖q.1‖ₑ = ‖q.2‖ₑ := by
  have h1 : ‖q.1‖ₑ ^ 2 = ‖q.2‖ₑ ^ 2 := by
    rw [eNorm_sq_eq_lintegral, Lp.eNorm_def q.2, eLpNorm_two_sq (Lp.aestronglyMeasurable q.2)]
    refine lintegral_congr_ae ?_
    filter_upwards [hq] with x hx
    rw [Lp.eNorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable (q.2 x))]
    exact lintegral_congr_ae (hx.mono fun y hy => by dsimp only; rw [hy])
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1.le)
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1.ge)

private theorem add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have key {a b : ℝ≥0∞} (h : a ≤ b) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
    calc (a + b) ^ 2 ≤ (b + b) ^ 2 := by gcongr
      _ = 4 * b ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_self
  rcases le_total a b with h | h
  · exact key h
  · rw [add_comm a, add_comm (a ^ 2)]
    exact key h

theorem isClosed_curryGraph : IsClosed (curryGraph 𝕜 F μ ν :
    Set (Lp F 2 (μ.prod ν) × Lp (Lp F 2 ν) 2 μ)) := by
  refine isSeqClosed_iff_isClosed.1 fun q q₀ hq hlim => ?_
  have l1 := (tendsto_iff_eNorm_sub_tendsto_zero).1 hlim.fst_nhds
  have l2 := (tendsto_iff_eNorm_sub_tendsto_zero).1 hlim.snd_nhds
  -- the bound for the distance in the fibre over `x`
  set b : ℕ → X → ℝ≥0∞ := fun n x =>
    4 * (‖((q n).2 - q₀.2) x‖ₑ ^ 2 + ∫⁻ y, ‖((q n).1 - q₀.1) (x, y)‖ₑ ^ 2 ∂ν)
  have hbm (n : ℕ) : AEMeasurable (b n) μ := by
    refine (AEMeasurable.add ((Lp.aestronglyMeasurable _).eNorm.pow_const 2) ?_).const_mul 4
    exact ((Lp.aestronglyMeasurable ((q n).1 - q₀.1)).eNorm.pow_const 2).lintegral_prod_right'
  have hb (n : ℕ) : ∫⁻ x, b n x ∂μ = 4 * (‖(q n).2 - q₀.2‖ₑ ^ 2 + ‖(q n).1 - q₀.1‖ₑ ^ 2) := by
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' ((Lp.aestronglyMeasurable
      ((q n).2 - q₀.2)).eNorm.pow_const 2), eNorm_sq_eq_lintegral, Lp.eNorm_def ((q n).2 - q₀.2),
      eLpNorm_two_sq (Lp.aestronglyMeasurable ((q n).2 - q₀.2))]
  have h1 : ∫⁻ x, ⨅ n, b n x ∂μ = 0 := by
    have l3 : Tendsto (fun n => ∫⁻ x, b n x ∂μ) atTop (𝓝 (4 * (0 ^ 2 + 0 ^ 2))) := by
      simp only [hb]
      exact ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.pow l2).add (ENNReal.Tendsto.pow l1))
        (Or.inr (by simp))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero] at l3
    exact le_antisymm (ge_of_tendsto l3 (Eventually.of_forall fun n =>
      lintegral_mono fun x => iInf_le _ n)) zero_le
  rw [lintegral_eq_zero_iff' (AEMeasurable.iInf hbm)] at h1
  have h2 : ∀ᵐ x ∂μ, ∀ n, eLpNorm (fun y => q₀.2 x y - q₀.1 (x, y)) 2 ν ^ 2 ≤ b n x := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [hq n, ae_ae_of_ae_prod (Lp.coeFn_sub (q n).1 q₀.1),
      Lp.coeFn_sub (q n).2 q₀.2, (Lp.aestronglyMeasurable ((q n).1 - q₀.1)).prodMk_left]
      with x e1 e2 e3 e4
    have e5 : (fun y => q₀.2 x y - q₀.1 (x, y)) =ᵐ[ν]
        (fun y => ((q n).1 - q₀.1) (x, y)) - (((q n).2 - q₀.2) x : Lp F 2 ν) := by
      rw [e3]
      filter_upwards [e1, e2, Lp.coeFn_sub ((q n).2 x) (q₀.2 x)] with y d1 d2 d3
      rw [Pi.sub_apply, Pi.sub_apply, d3, Pi.sub_apply, d2, Pi.sub_apply, d1]
      abel
    have e6 : eLpNorm (fun y => q₀.2 x y - q₀.1 (x, y)) 2 ν ≤
        ‖((q n).2 - q₀.2) x‖ₑ + eLpNorm (fun y => ((q n).1 - q₀.1) (x, y)) 2 ν := by
      rw [eLpNorm_congr_ae e5, add_comm, Lp.eNorm_def (((q n).2 - q₀.2) x)]
      exact eLpNorm_sub_le one_le_two
    refine le_trans (by gcongr) ((add_sq_le _ _).trans_eq ?_)
    rw [eLpNorm_two_sq e4]
  filter_upwards [h1, h2] with x h3 h4
  have h5 : eLpNorm (fun y => q₀.2 x y - q₀.1 (x, y)) 2 ν = 0 := by
    have h6 := le_iInf h4
    rw [h3, Pi.zero_apply] at h6
    simpa using h6
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h5
  exact h5.mono fun y hy => sub_eq_zero.1 hy

variable (𝕜 F μ ν) in
/-- The first projection of the graph, as an isometry. -/
private noncomputable def curryFst : curryGraph 𝕜 F μ ν →ₗᵢ[𝕜] Lp F 2 (μ.prod ν) where
  toLinearMap := LinearMap.fst 𝕜 _ _ ∘ₗ (curryGraph 𝕜 F μ ν).subtype
  norm_map' q := by
    have h1 : ‖q.1.1‖ = ‖q.1.2‖ := by
      rw [← toReal_eNorm, eNorm_eq_of_mem_curryGraph q.2, toReal_eNorm]
    change ‖q.1.1‖ = max ‖q.1.1‖ ‖q.1.2‖
    rw [← h1, max_self]

variable (𝕜 F μ ν) in
/-- The second projection of the graph, as an isometry. -/
private noncomputable def currySnd : curryGraph 𝕜 F μ ν →ₗᵢ[𝕜] Lp (Lp F 2 ν) 2 μ where
  toLinearMap := LinearMap.snd 𝕜 _ _ ∘ₗ (curryGraph 𝕜 F μ ν).subtype
  norm_map' q := by
    have h1 : ‖q.1.1‖ = ‖q.1.2‖ := by
      rw [← toReal_eNorm, eNorm_eq_of_mem_curryGraph q.2, toReal_eNorm]
    change ‖q.1.2‖ = max ‖q.1.1‖ ‖q.1.2‖
    rw [h1, max_self]

theorem indicatorConstLp_mem_curryGraph {s : Set X} {t : Set Y} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (hst : MeasurableSet (s ×ˢ t))
    (hμ : μ.prod ν (s ×ˢ t) ≠ ∞) (c : F) : (indicatorConstLp 2 hst hμ c,
      indicatorConstLp 2 hs hμs (indicatorConstLp 2 ht hνt c)) ∈ curryGraph 𝕜 F μ ν := by
  have h1 : (indicatorConstLp 2 hst hμ c : X × Y → F) =ᵐ[μ.prod ν]
    (s ×ˢ t).indicator fun _ => c := indicatorConstLp_coeFn
  have h2 : (indicatorConstLp 2 hs hμs (indicatorConstLp 2 ht hνt c) : X → Lp F 2 ν) =ᵐ[μ]
    s.indicator fun _ => indicatorConstLp 2 ht hνt c := indicatorConstLp_coeFn
  filter_upwards [ae_ae_of_ae_prod h1, h2] with x e1 e2
  rw [e2]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    have h3 : (indicatorConstLp 2 ht hνt c : Y → F) =ᵐ[ν] t.indicator fun _ => c :=
      indicatorConstLp_coeFn
    filter_upwards [e1, h3] with y d1 d2
    rw [d1, d2]
    by_cases hy : y ∈ t <;> simp [hx, hy]
  · rw [indicator_of_notMem hx]
    filter_upwards [e1, Lp.coeFn_zero F 2 ν] with y d1 d2
    rw [d1, d2]
    simp [hx]

end graph

section isometry

variable [CompleteSpace F] [SigmaFinite μ] [SigmaFinite ν]

private theorem surjective_curryFst : Function.Surjective (curryFst 𝕜 F μ ν) := by
  have : CompleteSpace (curryGraph 𝕜 F μ ν) := isClosed_curryGraph.completeSpace_coe
  have hV : IsClosed ((curryFst 𝕜 F μ ν).toLinearMap.range : Set (Lp F 2 (μ.prod ν))) :=
    (curryFst 𝕜 F μ ν).isometry.isClosedEmbedding.isClosed_range
  have h1 := eq_top_of_indicatorConstLp_prod_mem ENNReal.ofNat_ne_top hV
    fun s t hs ht hμs hνt hst hμ c =>
      ⟨⟨_, indicatorConstLp_mem_curryGraph hs ht hμs hνt hst hμ c⟩, rfl⟩
  exact LinearMap.range_eq_top.1 h1

omit [CompleteSpace F] [SigmaFinite μ] in
/-- Indicator functions times a vector depend linearly and continuously on the vector. -/
private theorem exists_clm_indicatorConstLp {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ∃ L : F →L[𝕜] Lp F 2 μ, ∀ c, L c = indicatorConstLp 2 hs hμs c := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun c => indicatorConstLp 2 hs hμs c
      map_add' := fun c c' => indicatorConstLp_add.symm
      map_smul' := fun a c => ?_ } (μ.real s ^ (1 / (2 : ℝ≥0∞).toReal)) fun c => ?_, fun c => rfl⟩
  · refine Lp.ext ?_
    have h1 : (indicatorConstLp 2 hs hμs (a • c) : X → F) =ᵐ[μ] s.indicator fun _ => a • c :=
      indicatorConstLp_coeFn
    have h2 : (indicatorConstLp 2 hs hμs c : X → F) =ᵐ[μ] s.indicator fun _ => c :=
      indicatorConstLp_coeFn
    filter_upwards [h1, h2, Lp.coeFn_smul a (indicatorConstLp 2 hs hμs c)] with x e1 e2 e3
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e2]
    by_cases hx : x ∈ s <;> simp [hx]
  · exact (norm_indicatorConstLp_le (hs := hs) (hμs := hμs) (c := c)).trans_eq (mul_comm _ _)

omit [SigmaFinite μ] in
private theorem surjective_currySnd : Function.Surjective (currySnd 𝕜 F μ ν) := by
  have : CompleteSpace (curryGraph 𝕜 F μ ν) := isClosed_curryGraph.completeSpace_coe
  have hV : IsClosed ((currySnd 𝕜 F μ ν).toLinearMap.range : Set (Lp (Lp F 2 ν) 2 μ)) :=
    (currySnd 𝕜 F μ ν).isometry.isClosedEmbedding.isClosed_range
  have h1 := eq_top_of_indicatorConstLp_mem ENNReal.ofNat_ne_top hV fun s hs hμs v => by
    obtain ⟨L, hL⟩ := exists_clm_indicatorConstLp (𝕜 := 𝕜) (F := Lp F 2 ν) hs hμs
    have hV' : IsClosed ((currySnd 𝕜 F μ ν).toLinearMap.range.comap (L : Lp F 2 ν →ₗ[𝕜] _) :
        Set (Lp F 2 ν)) := hV.preimage L.continuous
    have h2 := eq_top_of_indicatorConstLp_mem ENNReal.ofNat_ne_top hV' fun t ht hνt c => by
        have hμ : μ.prod ν (s ×ˢ t) ≠ ∞ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_ne_top hμs hνt
        refine ⟨⟨_, indicatorConstLp_mem_curryGraph hs ht hμs hνt (hs.prod ht) hμ c⟩, ?_⟩
        exact (hL _).symm
    have h3 : v ∈ (currySnd 𝕜 F μ ν).toLinearMap.range.comap (L : Lp F 2 ν →ₗ[𝕜] _) :=
      h2 ▸ Submodule.mem_top
    rw [← hL]
    exact h3
  exact LinearMap.range_eq_top.1 h1

variable (𝕜 F μ ν) in
/-- **Currying**: `L²(X × Y; F)` is isometric to `L²(X; L²(Y; F))`, by `u ↦ (x ↦ u (x, ·))`. -/
noncomputable def curry : Lp F 2 (μ.prod ν) ≃ₗᵢ[𝕜] Lp (Lp F 2 ν) 2 μ :=
  (LinearIsometryEquiv.ofSurjective (curryFst 𝕜 F μ ν) surjective_curryFst).symm.trans
    (LinearIsometryEquiv.ofSurjective (currySnd 𝕜 F μ ν) surjective_currySnd)

/-- For almost every `x` the value of `curry u` at `x` is the function `u (x, ·)`. -/
theorem coeFn_curry (u : Lp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, curry 𝕜 F μ ν u x =ᵐ[ν] fun y => u (x, y) := by
  set e := LinearIsometryEquiv.ofSurjective (curryFst 𝕜 F μ ν) surjective_curryFst
  have h1 : (e.symm u).1.1 = u := e.apply_symm_apply u
  have h2 : (e.symm u).1 ∈ curryGraph 𝕜 F μ ν := (e.symm u).2
  have h3 : ∀ᵐ x ∂μ, (e.symm u).1.2 x =ᵐ[ν] fun y => (e.symm u).1.1 (x, y) := h2
  rw [h1] at h3
  exact h3

/-- A function on the product which represents `u` gives a function which represents
`curry u`. -/
theorem coeFn_curry_of_ae_eq {u : Lp F 2 (μ.prod ν)} {f : X × Y → F} (h : u =ᵐ[μ.prod ν] f) :
    ∀ᵐ x ∂μ, curry 𝕜 F μ ν u x =ᵐ[ν] fun y => f (x, y) := by
  filter_upwards [coeFn_curry (𝕜 := 𝕜) u, ae_ae_of_ae_prod h] with x h1 h2
  exact h1.trans h2

/-- The product of functions of one variable is mapped to a multiple of a fixed vector. -/
theorem curry_indicatorConstLp {s : Set X} {t : Set Y} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (hst : MeasurableSet (s ×ˢ t))
    (hμ : μ.prod ν (s ×ˢ t) ≠ ∞) (c : F) : curry 𝕜 F μ ν (indicatorConstLp 2 hst hμ c) =
      indicatorConstLp 2 hs hμs (indicatorConstLp 2 ht hνt c) := by
  have h1 := indicatorConstLp_mem_curryGraph (𝕜 := 𝕜) hs ht hμs hνt hst hμ c
  refine Lp.ext ?_
  filter_upwards [coeFn_curry (𝕜 := 𝕜) (indicatorConstLp 2 hst hμ c), h1] with x h2 h3
  exact Lp.ext (h2.trans h3.symm)

end isometry

end MeasureTheory.Lp
