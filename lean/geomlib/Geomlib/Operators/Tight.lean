/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Fredholm
import Geomlib.Operators.RadialPartition
import Geomlib.Operators.WeakLimit
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Sequences which lose no mass at infinity

A family of functions in `L²` is tight if the mass outside large balls is uniformly small. For an
elliptic operator `D` of first order, tight sequences with bounded graph norm have convergent
subsequences. Two estimates give tightness, or replace it: `‖D u‖ ≥ c ‖u‖` for functions which
vanish on a ball, and `‖|x| D u‖ ≥ c ‖u‖` for such functions with bounded support. The second
estimate holds in cases in which zero is in the continuous spectrum.

## Main statements

* `TightL2`: the definition; `tightL2_top_iff_isTightMeasureSet`: comparison with tight sets of
  measures.
* `FirstOrder.IsElliptic.exists_subseq_of_tight`: compactness, with an equation for the limit;
  `FirstOrder.exists_subseq_of_tight_of_tendsto`: the same for a sequence of operators.
* `FirstOrder.IsElliptic.finiteDimensional_ker_of_exterior_estimate`: with the first estimate, the
  kernel has finite dimension and the range is closed;
  `FirstOrder.IsElliptic.isFredholm_of_exterior_estimate`.
* `FirstOrder.IsElliptic.exists_eLpNorm_restrict_le_of_mem_orthogonal`: on the complement of the
  kernel, the mass in a ball is controlled by `D u`.
* `exists_empty_annuli`: annuli with little mass, for any bounded sequence.
* `FirstOrder.IsElliptic.exists_subseq_of_weighted_exterior_estimate`: compactness with the second
  estimate, and `FirstOrder.IsElliptic.exists_eNorm_le_of_weighted_exterior_estimate`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace Real

section tight

variable {ι E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup F]
  {μ : Measure E}

/-- The functions `u i` in `L²` **lose no mass at infinity** along the filter `l`: for every `ε > 0`
there is a ball outside of which the norm of `u i` is at most `ε`, eventually. For `l = ⊤` the
estimate holds for all `i`. -/
def TightL2 (l : Filter ι) (u : ι → Lp F 2 μ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ i in l, eLpNorm (u i) 2 (μ.restrict (closedBall 0 R)ᶜ) ≤ ε

variable {l : Filter ι} {u : ι → Lp F 2 μ}

theorem TightL2.mono (h : TightL2 l u) {l' : Filter ι} (hl : l' ≤ l) : TightL2 l' u :=
  fun ε hε => (h ε hε).imp fun _ hR => hR.filter_mono hl

theorem TightL2.comp (h : TightL2 l u) {κ : Type*} {l' : Filter κ} {φ : κ → ι}
    (hφ : Tendsto φ l' l) : TightL2 l' (u ∘ φ) :=
  fun ε hε => (h ε hε).imp fun _ hR => hφ.eventually hR

theorem TightL2.sup {l' : Filter ι} (h : TightL2 l u) (h' : TightL2 l' u) : TightL2 (l ⊔ l') u := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  obtain ⟨R', hR'⟩ := h' ε hε
  have key {S : ℝ} (hS : S ≤ max R R') (i : ι)
      (hi : eLpNorm (u i) 2 (μ.restrict (closedBall 0 S)ᶜ) ≤ ε) :
      eLpNorm (u i) 2 (μ.restrict (closedBall 0 (max R R'))ᶜ) ≤ ε :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono
      (compl_subset_compl.2 (closedBall_subset_closedBall hS)) le_rfl)).trans hi
  exact ⟨max R R', eventually_sup.2 ⟨hR.mono (key (le_max_left _ _)),
    hR'.mono (key (le_max_right _ _))⟩⟩

/-- A convergent family is tight. -/
theorem tightL2_of_tendsto [BorelSpace E] {u₀ : Lp F 2 μ} (h : Tendsto u l (𝓝 u₀)) :
    TightL2 l u := by
  intro ε hε
  have h2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R, hR⟩ := (((Lp.memLp u₀).tendsto_eLpNorm_compl_closedBall two_ne_zero
    ENNReal.ofNat_ne_top).eventually (ge_mem_nhds h2)).exists
  refine ⟨R, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm', ENNReal.tendsto_nhds_zero] at h
  filter_upwards [h (ε / 2) h2] with i hi
  have h3 : (u i : E → F) = (u i - u₀ : E → F) + u₀ := (sub_add_cancel _ _).symm
  rw [h3, ← ENNReal.add_halves ε]
  exact (eLpNorm_add_le one_le_two).trans
    (add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hi) hR)

/-- For sequences it does not matter whether the estimates hold for all members or for all but
finitely many. -/
theorem tightL2_atTop_iff [BorelSpace E] {u : ℕ → Lp F 2 μ} :
    TightL2 atTop u ↔ TightL2 ⊤ u := by
  refine ⟨fun h => ?_, fun h => h.mono le_top⟩
  have key (N : ℕ) : TightL2 (𝓟 (Iio N)) u := by
    induction N with
    | zero => intro ε _; exact ⟨0, by simp⟩
    | succ N ih =>
      have h1 : TightL2 (pure N) u := tightL2_of_tendsto (tendsto_pure_nhds u N)
      have h2 : 𝓟 (Iio (N + 1)) = 𝓟 (Iio N) ⊔ pure N := by
        rw [← principal_singleton, sup_principal]
        congr 1
        ext n
        simp only [mem_Iio, mem_union, mem_singleton_iff]
        omega
      rw [h2]
      exact ih.sup h1
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hR
  obtain ⟨R', hR'⟩ := key N ε hε
  refine ⟨max R R', eventually_top.2 fun n => ?_⟩
  have mono {S : ℝ} (h1 : S ≤ max R R')
      (h2 : eLpNorm (u n) 2 (μ.restrict (closedBall 0 S)ᶜ) ≤ ε) :
      eLpNorm (u n) 2 (μ.restrict (closedBall 0 (max R R'))ᶜ) ≤ ε :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono
      (compl_subset_compl.2 (closedBall_subset_closedBall h1)) le_rfl)).trans h2
  rcases lt_or_ge n N with h3 | h3
  · exact mono (le_max_right _ _) (eventually_principal.1 hR' n h3)
  · exact mono (le_max_left _ _) (hN n h3)

/-- Comparison with tight sets of measures: the functions `u i` are tight, uniformly in `i`, if and
only if the measures with the densities `|u i|²` form a tight set. -/
theorem tightL2_top_iff_isTightMeasureSet [BorelSpace E] [ProperSpace E] :
    TightL2 ⊤ u ↔
      IsTightMeasureSet (range fun i => μ.withDensity fun x => ‖u i x‖ₑ ^ 2) := by
  have h1 (i : ι) {K : Set E} (hK : IsCompact K) :
      (μ.withDensity fun x => ‖u i x‖ₑ ^ 2) Kᶜ = eLpNorm (u i) 2 (μ.restrict Kᶜ) ^ 2 := by
    rw [withDensity_apply _ hK.measurableSet.compl,
      eLpNorm_two_sq (Lp.aestronglyMeasurable (u i)).restrict]
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ^ 2 ≤ ε := by
      refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
      calc min ε 1 ^ 2 = min ε 1 * min ε 1 := sq _
        _ ≤ ε * 1 := by gcongr; exacts [min_le_left _ _, min_le_right _ _]
        _ = ε := mul_one ε
    obtain ⟨R, hR⟩ := h δ hδ
    refine ⟨closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [h1 i (isCompact_closedBall _ _)]
    exact (pow_le_pow_left₀ zero_le (eventually_top.1 hR i) 2).trans hδε
  · intro h ε hε
    obtain ⟨K, hK, hKε⟩ := h (ε ^ 2) (ENNReal.pow_pos hε 2)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨R, eventually_top.2 fun i => ?_⟩
    have h2 := hKε _ ⟨i, rfl⟩
    rw [h1 i hK] at h2
    refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono
      (compl_subset_compl.2 hR) le_rfl)) ?_
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

/-! ### Annuli with little mass -/

/-- Among the `n` annuli `n ^ i ≤ ‖x‖ < n ^ (i + 1)`, `n ≤ i < 2 n`, there is one which carries at
most the `n`-th part of the integral. -/
theorem exists_annulus_lintegral_le [OpensMeasurableSpace E] (f : E → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n) :
    ∃ i ∈ Finset.Ico n (2 * n),
      ∫⁻ x in {x | (n : ℝ) ^ i ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) ^ (i + 1)}, f x ∂μ ≤ (∫⁻ x, f x ∂μ) / n := by
  set A : ℕ → Set E := fun i => {x | (n : ℝ) ^ i ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) ^ (i + 1)}
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hA (i : ℕ) : MeasurableSet (A i) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    have key {i j : ℕ} (hij : i < j) : Disjoint (A i) (A j) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have h1 : (n : ℝ) ^ (i + 1) ≤ (n : ℝ) ^ j := pow_le_pow_right₀ hn1 hij
      exact absurd hx.2 (not_lt.2 (h1.trans hx'.1))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key h
    · exact (key h).symm
  have h1 : ∑ i ∈ Finset.Ico n (2 * n), ∫⁻ x in A i, f x ∂μ ≤
      ∑ _i ∈ Finset.Ico n (2 * n), (∫⁻ x, f x ∂μ) / n := by
    rw [← lintegral_biUnion_finset (fun i _ j _ hij => hd hij) fun i _ => hA i]
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ico, two_mul, Nat.add_sub_cancel, nsmul_eq_mul,
      ENNReal.mul_div_cancel (by simp; omega) (ENNReal.natCast_ne_top n)]
  by_contra! h2
  exact absurd h1 (not_le.2 (ENNReal.sum_lt_sum_of_nonempty ⟨n, by simp; omega⟩ h2))

/-- One annulus with little mass, for a function in `L²`. -/
theorem exists_annulus_eLpNorm_sq_le [OpensMeasurableSpace E] (f : Lp F 2 μ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ r : ℝ, n ≤ r ∧ r ≤ (n : ℝ) ^ (2 * n) ∧
      eLpNorm f 2 (μ.restrict {x | r ≤ ‖x‖ ∧ ‖x‖ < n * r}) ^ 2 ≤ ‖f‖ₑ ^ 2 / n := by
  obtain ⟨i, hi, h1⟩ := exists_annulus_lintegral_le (μ := μ) (fun x => ‖f x‖ₑ ^ 2) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Finset.mem_Ico] at hi
  refine ⟨(n : ℝ) ^ i, ?_, pow_le_pow_right₀ hn1 hi.2.le, ?_⟩
  · calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hn1 (by omega)
  · rw [eLpNorm_two_sq (Lp.aestronglyMeasurable f).restrict, Lp.eNorm_def,
      eLpNorm_two_sq (Lp.aestronglyMeasurable f)]
    simpa only [pow_succ' (n : ℝ) i] using h1

/-- **Empty annuli.** For a bounded sequence in `L²` there are radii `R k → ∞` such that the mass of
`u k` in the annulus `R k ≤ ‖x‖ < k R k` tends to zero. -/
theorem exists_empty_annuli [OpensMeasurableSpace E] {u : ℕ → Lp F 2 μ} {C : ℝ}
    (hu : ∀ k, ‖u k‖ ≤ C) :
    ∃ R : ℕ → ℝ, (∀ k, k ≤ R k) ∧ (∀ k, 2 ≤ k → R k ≤ (k : ℝ) ^ (2 * k)) ∧
      Tendsto (fun k => eLpNorm (u k) 2 (μ.restrict {x | R k ≤ ‖x‖ ∧ ‖x‖ < k * R k}))
        atTop (𝓝 0) := by
  have h1 (k : ℕ) : ∃ r : ℝ, k ≤ r ∧ (2 ≤ k → r ≤ (k : ℝ) ^ (2 * k) ∧
      eLpNorm (u k) 2 (μ.restrict {x | r ≤ ‖x‖ ∧ ‖x‖ < k * r}) ^ 2 ≤ ‖u k‖ₑ ^ 2 / k) := by
    by_cases hk : 2 ≤ k
    · obtain ⟨r, h1, h2, h3⟩ := exists_annulus_eLpNorm_sq_le (u k) hk
      exact ⟨r, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨k, le_rfl, fun h => absurd h hk⟩
  choose R hR hR' using h1
  refine ⟨R, hR, fun k hk => (hR' k hk).1, ?_⟩
  have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal C ^ 2 / k) atTop (𝓝 0) :=
    ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) |>.trans_eq (by simp)
  have h3 : Tendsto (fun k => eLpNorm (u k) 2
      (μ.restrict {x | R k ≤ ‖x‖ ∧ ‖x‖ < k * R k}) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    refine (hR' k hk).2.trans ?_
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hu k)
  rw [ENNReal.tendsto_nhds_zero] at h3 ⊢
  intro ε hε
  filter_upwards [h3 (ε ^ 2) (ENNReal.pow_pos hε 2)] with k hk
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hk

/-- **Separation of scales.** If a bounded sequence `u k` in `L²` converges to `u₀` on every ball,
then for a subsequence there are radii `R j → ∞` such that the part of `u (n j)` in the ball of
radius `R j` converges to `u₀` in `L²(E)`, and the mass in the annulus `R j ≤ ‖x‖ < j R j` tends to
zero. -/
theorem exists_subseq_separation [BorelSpace E] {u : ℕ → Lp F 2 μ} {u₀ : Lp F 2 μ} {C : ℝ}
    (hu : ∀ k, ‖u k‖ ≤ C) (h : ∀ r : ℝ, Tendsto
      (fun k => eLpNorm (u k - u₀ : E → F) 2 (μ.restrict (closedBall 0 r))) atTop (𝓝 0)) :
    ∃ (n : ℕ → ℕ) (R : ℕ → ℝ), StrictMono n ∧ (∀ j, j ≤ R j) ∧
      Tendsto (fun j => eLpNorm (u (n j)) 2 (μ.restrict {x | R j ≤ ‖x‖ ∧ ‖x‖ < j * R j}))
        atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm ((ball (0 : E) (R j)).indicator (u (n j)) - u₀ : E → F) 2 μ)
        atTop (𝓝 0) := by
  obtain ⟨n, hn, hn'⟩ := extraction_forall_of_eventually (P := fun j k =>
    eLpNorm (u k - u₀ : E → F) 2 (μ.restrict (closedBall 0 ((j : ℝ) ^ (2 * j)))) ≤
      ((j : ℝ≥0∞) + 1)⁻¹) fun j => ENNReal.tendsto_nhds_zero.1 (h _) _ (by simp)
  obtain ⟨R, hR, hR', h0⟩ := exists_empty_annuli (u := fun j => u (n j)) fun j => hu (n j)
  refine ⟨n, R, hn, hR, h0, ?_⟩
  have hb (j : ℕ) : MeasurableSet (ball (0 : E) (R j)) := measurableSet_ball
  -- the tail of the limit
  have h1 : Tendsto (fun j => eLpNorm u₀ 2 (μ.restrict (ball (0 : E) (R (j + 1)))ᶜ)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((Lp.memLp u₀).tendsto_eLpNorm_compl_closedBall two_ne_zero ENNReal.ofNat_ne_top)
      (fun _ => zero_le) fun j => eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)
    refine compl_subset_compl.2 ((closedBall_subset_ball ?_))
    have h2 := hR (j + 1)
    push_cast at h2
    linarith
  have h1' := (tendsto_add_atTop_iff_nat (f := fun j =>
    eLpNorm u₀ 2 (μ.restrict (ball (0 : E) (R j))ᶜ)) 1).1 h1
  have h2 : Tendsto (fun j : ℕ => ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h3 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h3.congr fun j => ?_
    simp
  have h3 := h2.add h1'
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have h4 : ((ball (0 : E) (R j)).indicator (u (n j)) - u₀ : E → F) =
      (ball (0 : E) (R j)).indicator (u (n j) - u₀ : E → F) -
        (ball (0 : E) (R j))ᶜ.indicator u₀ := by
    funext x
    by_cases hx : x ∈ ball (0 : E) (R j)
    · simp [hx]
    · simp [hx]
  rw [h4]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict (hb j).nullMeasurableSet]
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)).trans (hn' j)
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (hR' j hj))
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict (hb j).compl.nullMeasurableSet]

end tight

/-! ### Compactness for elliptic operators -/

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]
  [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {K : ℝ≥0}

omit [NormedSpace ℝ F] [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- Functions in `L²` whose mass is controlled by a weight which tends to infinity are tight. -/
theorem tightL2_of_lintegral_le {ι : Type*} {l : Filter ι} {u : ι → Lp F 2 μ} {W : E → ℝ}
    (hW : Tendsto W (cocompact E) atTop) (C : ℝ≥0)
    (h : ∀ᶠ i in l, ∫⁻ x, ENNReal.ofReal (W x) * ‖u i x‖ₑ ^ 2 ∂μ ≤ C) : TightL2 l u := by
  intro ε hε
  obtain ⟨R, hR⟩ := exists_eLpNorm_compl_closedBall_le (μ := μ) hW C hε
  exact ⟨R, h.mono fun i hi => hR (Lp.aestronglyMeasurable _) hi⟩

namespace FirstOrder

/-- **Compactness for tight sequences.** Let the operators `D k` be elliptic with the same constant,
their symbols convergent, and their potentials convergent uniformly on compact sets, with the limits
in `D₀`. For a tight sequence `u k` with `‖u k‖ ≤ C` and `‖D k (u k)‖ ≤ C`, a subsequence of `u k`
converges in `L²` to an element `u₀` of the domain of `D₀`, and `D k (u k)` converges weakly to
`D₀ u₀`. -/
theorem exists_subseq_of_tight_of_tendsto [FiniteDimensional 𝕜 F] {D : ℕ → FirstOrder 𝕜 E F F'}
    {D₀ : FirstOrder 𝕜 E F F'} (h : ∀ k, (D k).IsElliptic K μ)
    (hD : ∀ k, (D k).IsLocallyBounded μ) (hD₀ : D₀.IsLocallyBounded μ)
    (hs : Tendsto (fun k => (D k).symbol) atTop (𝓝 D₀.symbol))
    (hV : ∀ L, IsCompact L → TendstoUniformlyOn (fun k => (D k).potential) D₀.potential atTop L)
    {u : ℕ → Lp F 2 μ} {w : ℕ → Lp F' 2 μ} (huw : ∀ k, (u k, w k) ∈ ((D k).closedOp μ).graph)
    {C : ℝ} (hu : ∀ k, ‖u k‖ ≤ C) (hw : ∀ k, ‖w k‖ ≤ C) (ht : TightL2 atTop u) :
    ∃ (u₀ : Lp F 2 μ) (w₀ : Lp F' 2 μ) (n : ℕ → ℕ), StrictMono n ∧
      (u₀, w₀) ∈ (D₀.closedOp μ).graph ∧ Tendsto (fun k => u (n k)) atTop (𝓝 u₀) ∧
      ∀ y, Tendsto (fun k => ⟪y, w (n k)⟫_𝕜) atTop (𝓝 ⟪y, w₀⟫_𝕜) := by
  obtain ⟨s, hs'⟩ := hs.norm.bddAbove_range
  have hV' (L : Set E) (hL : IsCompact L) : ∃ M, ∀ k, ∀ x ∈ L, ‖(D k).potential x‖ ≤ M := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hV L hL) 1 one_pos)
    choose M hM using fun k => (hD k).exists_bound L hL
    obtain ⟨M₀, hM₀⟩ := hD₀.exists_bound L hL
    refine ⟨max (M₀ + 1) (∑ j ∈ Finset.range N, |M j|), fun k x hx => ?_⟩
    rcases lt_or_ge k N with h1 | h1
    · refine (hM k x hx).trans ((le_abs_self _).trans (le_trans ?_ (le_max_right _ _)))
      exact Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 h1)
    · refine le_trans ?_ (le_max_left _ _)
      have h2 := hN k h1 x hx
      rw [dist_eq_norm] at h2
      have h3 := norm_le_norm_add_norm_sub (D₀.potential x) ((D k).potential x)
      have h4 := hM₀ x hx
      rw [norm_sub_rev] at h3
      linarith [norm_sub_rev (D₀.potential x) ((D k).potential x)]
  obtain ⟨u₀, n, hn, hlim⟩ := exists_subseq_tendsto_of_tight h hD (fun k => hs' ⟨k, rfl⟩) hV' huw
    hu hw ht
  obtain ⟨w₀, m, hm, -, hwlim⟩ := exists_subseq_weaklyTendsto (𝕜 := 𝕜) fun k => hw (n k)
  have hmt := hm.tendsto_atTop
  have hnm := hn.tendsto_atTop.comp hmt
  refine ⟨u₀, w₀, n ∘ m, hn.comp hm, ?_, hlim.comp hmt, hwlim⟩
  choose a ha ha' using fun k => (LinearPMap.mem_graph_iff _).1 (huw k)
  refine mem_graph_closedOp_of_weaklyTendsto (fun k => hD ((n ∘ m) k)) hD₀ (hs.comp hnm)
    (fun L hL => fun U hU => hnm.eventually (hV L hL U hU)) (u := fun k => a ((n ∘ m) k))
    (fun y => ?_) fun y => ?_
  · simp only [ha]
    exact (hlim.comp hmt).weaklyTendsto y
  · simp only [ha']
    exact hwlim y

variable {D : FirstOrder 𝕜 E F F'}

/-- **Compactness for tight sequences**, for one operator. -/
theorem IsElliptic.exists_subseq_of_tight [FiniteDimensional 𝕜 F] (h : D.IsElliptic K μ)
    (hD : D.IsLocallyBounded μ) {u : ℕ → Lp F 2 μ} {w : ℕ → Lp F' 2 μ}
    (huw : ∀ k, (u k, w k) ∈ (D.closedOp μ).graph) {C : ℝ} (hu : ∀ k, ‖u k‖ ≤ C)
    (hw : ∀ k, ‖w k‖ ≤ C) (ht : TightL2 atTop u) :
    ∃ (u₀ : Lp F 2 μ) (w₀ : Lp F' 2 μ) (n : ℕ → ℕ), StrictMono n ∧
      (u₀, w₀) ∈ (D.closedOp μ).graph ∧ Tendsto (fun k => u (n k)) atTop (𝓝 u₀) ∧
      ∀ y, Tendsto (fun k => ⟪y, w (n k)⟫_𝕜) atTop (𝓝 ⟪y, w₀⟫_𝕜) :=
  exists_subseq_of_tight_of_tendsto (fun _ => h) (fun _ => hD) hD tendsto_const_nhds
    (fun _ _ _ hU => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU) huw hu hw ht

/-- **Local compactness**: if `u k` is bounded and `D (u k)` tends to zero, then a subsequence of
`u k` converges weakly to a zero vector of `D`, and in `L²` of every ball. -/
theorem IsElliptic.exists_subseq_tendsto_restrict_of_tendsto_zero [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {u : ℕ → Lp F 2 μ} {w : ℕ → Lp F' 2 μ}
    (huw : ∀ k, (u k, w k) ∈ (D.closedOp μ).graph) {C : ℝ} (hu : ∀ k, ‖u k‖ ≤ C)
    (hw : Tendsto w atTop (𝓝 0)) :
    ∃ (u₀ : Lp F 2 μ) (n : ℕ → ℕ), StrictMono n ∧ (u₀, 0) ∈ (D.closedOp μ).graph ∧
      (∀ y, Tendsto (fun k => ⟪y, u (n k)⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜)) ∧
      ∀ R : ℝ, Tendsto (fun k => eLpNorm (u (n k) - u₀ : E → F) 2 (μ.restrict (closedBall 0 R)))
        atTop (𝓝 0) := by
  obtain ⟨C', hC'⟩ := hw.norm.bddAbove_range
  obtain ⟨u₀, n, hn, -, hlim, hloc⟩ := exists_subseq_tendsto_restrict (D := fun _ => D)
    (fun _ => h) (fun _ => hD) (fun _ => le_rfl)
    (fun L hL => (hD.exists_bound L hL).imp fun M hM _ => hM) huw (C := max C C')
    (fun k => (hu k).trans (le_max_left _ _)) fun k => (hC' ⟨k, rfl⟩).trans (le_max_right _ _)
  refine ⟨u₀, n, hn, ?_, hlim, hloc⟩
  choose a ha ha' using fun k => (LinearPMap.mem_graph_iff _).1 (huw k)
  have hcl : (D.closedOp μ).IsClosed := isClosed_closedOp hD
  refine LinearPMap.IsClosed.mem_graph_of_weaklyTendsto (𝕜 := 𝕜) hcl (l := atTop)
    (u := fun k => a (n k)) (fun y => ?_) fun y => ?_
  · simp only [ha]
    exact hlim y
  · simp only [ha']
    exact (hw.comp hn.tendsto_atTop).weaklyTendsto y

/-! ### An estimate outside a ball -/

/-- **Cutting out a ball.** For every `R` there are `R'` and `B` such that every element `u` of the
domain can be changed to an element `u₁` which vanishes on the ball of radius `R`, with
`‖u - u₁‖ ≤ a` and `‖D u₁‖ ≤ 2 ‖D u‖ + B a`, where `a` is the norm of `u` on the ball of radius
`R'`. -/
theorem exists_vanishing_on_ball (hD : D.IsLocallyBounded μ) (R : ℝ) :
    ∃ R' B : ℝ, 0 ≤ B ∧ ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      ∃ (u₁ : Lp F 2 μ) (w₁ : Lp F' 2 μ), (u₁, w₁) ∈ (D.closedOp μ).graph ∧
        (∀ᵐ x ∂μ, ‖x‖ < R → u₁ x = 0) ∧
        ‖u - u₁‖ ≤ (eLpNorm u 2 (μ.restrict (closedBall 0 R'))).toReal ∧
        ‖w₁‖ ≤ 2 * ‖w‖ + B * (eLpNorm u 2 (μ.restrict (closedBall 0 R'))).toReal := by
  have := FiniteDimensional.proper_real E
  obtain ⟨χ, hχ, hχ1, hχI⟩ := exists_isTestFunction_eq_one (isCompact_closedBall (0 : E) R)
    isOpen_univ (subset_univ _)
  obtain ⟨R', hR'⟩ := hχ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hχ' : ContDiff ℝ 1 χ := hχ.contDiff.of_le (by simp)
  obtain ⟨L, hL⟩ := hχ'.lipschitzWith_of_hasCompactSupport hχ.hasCompactSupport one_ne_zero
  have hχle (x : E) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχI x).1]
    exact (hχI x).2
  have hb : MemLp χ ⊤ μ := memLp_top_of_bound hχ.contDiff.continuous.aestronglyMeasurable 1
    (Eventually.of_forall hχle)
  have hout (x : E) (hx : x ∉ closedBall (0 : E) R') : χ x = 0 ∧ fderiv ℝ χ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hR' h), image_eq_zero_of_notMem_tsupport
      fun h => hx (hR' (tsupport_fderiv_subset ℝ h))⟩
  refine ⟨R', ‖D.symbol‖ * L, by positivity, fun u w huw => ?_⟩
  set a := (eLpNorm u 2 (μ.restrict (closedBall 0 R'))).toReal
  have h1 := smulLp_mem_graph_closedOp hD huw hL hb
  have h2 : ‖smulLp 𝕜 χ hb u‖ ≤ 1 * a := by
    refine Lp.norm_le_mul_eLpNorm_restrict measurableSet_closedBall zero_le_one ?_ ?_
    · filter_upwards [coeFn_smulLp 𝕜 hb u] with x hx
      rw [hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (hχle x) (norm_nonneg _)
    · filter_upwards [coeFn_smulLp 𝕜 hb u] with x hx hxs
      rw [hx, (hout x hxs).1, zero_smul]
  have h3 : ‖multLp _ (D.memLp_symbolAt_fderiv hL) u‖ ≤ ‖D.symbol‖ * L * a := by
    refine Lp.norm_le_mul_eLpNorm_restrict measurableSet_closedBall (by positivity) ?_ ?_
    · filter_upwards [coeFn_multLp (D.memLp_symbolAt_fderiv hL) u] with x hx
      rw [hx]
      refine (D.norm_symbolAt_apply_le _ _).trans ?_
      gcongr
      exact norm_fderiv_le_of_lipschitz ℝ hL
    · filter_upwards [coeFn_multLp (D.memLp_symbolAt_fderiv hL) u] with x hx hxs
      rw [hx, (hout x hxs).2, symbolAt_zero, zero_apply]
  have h4 : ‖smulLp 𝕜 χ hb w‖ ≤ 1 * ‖w‖ :=
    norm_smulLp_apply_le 𝕜 hb (Eventually.of_forall hχle) w
  refine ⟨u - smulLp 𝕜 χ hb u, w - (smulLp 𝕜 χ hb w + multLp _ (D.memLp_symbolAt_fderiv hL) u),
    Submodule.sub_mem _ huw h1, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub u (smulLp 𝕜 χ hb u), coeFn_smulLp 𝕜 hb u] with x hx hx' hxR
    rw [hx, Pi.sub_apply, hx', hχ1 x (mem_closedBall_zero_iff.2 hxR.le), one_smul, sub_self]
  · rw [sub_sub_cancel]
    simpa using h2
  · refine (norm_sub_le _ _).trans ?_
    have h5 := norm_add_le (smulLp 𝕜 χ hb w) (multLp _ (D.memLp_symbolAt_fderiv hL) u)
    linarith

/-- **Compactness from an estimate outside a ball.** Let `‖D u‖ ≥ c ‖u‖` for all `u` in the domain
which vanish on the ball of radius `R`. Then a bounded sequence `u k` with `D (u k) → 0` has a
subsequence which converges in `L²`; the limit is a zero vector of `D`. -/
theorem IsElliptic.exists_subseq_of_exterior_estimate [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {c R : ℝ} (hc : 0 < c)
    (he : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → c * ‖u‖ ≤ ‖w‖)
    {u : ℕ → Lp F 2 μ} {w : ℕ → Lp F' 2 μ} (huw : ∀ k, (u k, w k) ∈ (D.closedOp μ).graph)
    {C : ℝ} (hu : ∀ k, ‖u k‖ ≤ C) (hw : Tendsto w atTop (𝓝 0)) :
    ∃ (u₀ : Lp F 2 μ) (n : ℕ → ℕ), StrictMono n ∧ (u₀, 0) ∈ (D.closedOp μ).graph ∧
      Tendsto (fun k => u (n k)) atTop (𝓝 u₀) := by
  obtain ⟨u₀, n, hn, hu₀, -, hloc⟩ :=
    h.exists_subseq_tendsto_restrict_of_tendsto_zero hD huw hu hw
  refine ⟨u₀, n, hn, hu₀, ?_⟩
  obtain ⟨R', B, hB, hcut⟩ := exists_vanishing_on_ball (D := D) (μ := μ) hD R
  have h1 (k : ℕ) : (u (n k) - u₀, w (n k)) ∈ (D.closedOp μ).graph := by
    simpa using Submodule.sub_mem _ (huw (n k)) hu₀
  set a : ℕ → ℝ := fun k => (eLpNorm (u (n k) - u₀ : Lp F 2 μ) 2
    (μ.restrict (closedBall 0 R'))).toReal
  have ha : Tendsto a atTop (𝓝 0) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hloc R')
    refine h2.congr fun k => ?_
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      (EventuallyEq.symm (ae_restrict_of_ae (Lp.coeFn_sub (u (n k)) u₀))))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k => c⁻¹ * (2 * ‖w (n k)‖ + B * a k) + a k) atTop (𝓝 0) := by
    have h3 := ((((hw.comp hn.tendsto_atTop).norm.const_mul 2).add (ha.const_mul B)).const_mul
      c⁻¹).add ha
    simpa using h3
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  obtain ⟨u₁, w₁, h4, h5, h6, h7⟩ := hcut _ _ (h1 k)
  have h8 : ‖u₁‖ ≤ c⁻¹ * (2 * ‖w (n k)‖ + B * a k) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact (he _ _ h4 h5).trans h7
  have h9 := norm_le_norm_add_norm_sub u₁ (u (n k) - u₀)
  have h10 := norm_sub_rev u₁ (u (n k) - u₀)
  linarith

/-- **An estimate outside a ball** `‖D u‖ ≥ c ‖u‖` implies that the kernel of an elliptic operator
has finite dimension and that the range is closed. -/
theorem IsElliptic.finiteDimensional_ker_of_exterior_estimate [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {c R : ℝ} (hc : 0 < c)
    (he : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → c * ‖u‖ ≤ ‖w‖) :
    FiniteDimensional 𝕜 (D.closedOp μ).ker ∧ IsClosed (Set.range (D.closedOp μ)) := by
  refine LinearPMap.finiteDimensional_ker_and_isClosed_range_of_seq (T := D.closedOp μ)
    (isClosed_closedOp hD) fun u hu hw => ?_
  obtain ⟨u₀, n, hn, -, hlim⟩ := h.exists_subseq_of_exterior_estimate hD hc he
    (fun k => LinearPMap.mem_graph _ (u k)) hu hw
  exact ⟨u₀, n, hn, hlim⟩

/-- If `D` and its formal adjoint are elliptic and satisfy estimates outside a ball, then the closed
operator is Fredholm. -/
theorem IsElliptic.isFredholm_of_exterior_estimate [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 F'] {K' : ℝ≥0} (h : D.IsElliptic K μ)
    (h' : D.formalAdjoint.IsElliptic K' μ) (hD : D.IsLocallyBounded μ) {c R c' R' : ℝ}
    (hc : 0 < c) (he : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → c * ‖u‖ ≤ ‖w‖) (hc' : 0 < c')
    (he' : ∀ (u : Lp F' 2 μ) (w : Lp F 2 μ), (u, w) ∈ (D.formalAdjoint.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R' → u x = 0) → c' * ‖u‖ ≤ ‖w‖) : (D.closedOp μ).IsFredholm := by
  obtain ⟨h1, h2⟩ := h.finiteDimensional_ker_of_exterior_estimate hD hc he
  obtain ⟨h3, -⟩ := h'.finiteDimensional_ker_of_exterior_estimate hD.formalAdjoint hc' he'
  refine (LinearPMap.isFredholm_iff (T := D.closedOp μ) (isClosed_closedOp hD)).2 ⟨h1, h2, ?_⟩
  rw [← LinearPMap.ker_adjoint (T := D.closedOp μ) (dense_domain_closedOp hD),
    adjoint_closedOp hD]
  exact h3

/-! ### Local control modulo zero vectors -/

/-- **Local control.** On the orthogonal complement of the kernel of an elliptic operator, the norm
on the ball of radius `M` is at most `η ‖u‖ + C ‖D u‖`, for every `η > 0`. No condition on the
behaviour of the potential at infinity is needed. -/
theorem IsElliptic.exists_eLpNorm_restrict_le_of_mem_orthogonal [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      u ∈ (D.closedOp μ).kerᗮ →
        (eLpNorm u 2 (μ.restrict (closedBall 0 M))).toReal ≤ η * ‖u‖ + C * ‖w‖ := by
  set N : Lp F 2 μ → ℝ := fun u => (eLpNorm u 2 (μ.restrict (closedBall 0 M))).toReal
  have hN (u : Lp F 2 μ) : N u ≤ ‖u‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hNs (c : 𝕜) (u : Lp F 2 μ) : N (c • u) = ‖c‖ * N u := by
    simp only [N]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c u)), eLpNorm_const_smul,
      ENNReal.toReal_mul, toReal_eNorm]
  by_contra! hcon
  choose u w huw hu hlt using fun k : ℕ => hcon ((k : ℝ) + 1) (by positivity)
  have hpos (k : ℕ) : 0 < ‖u k‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have h1 := (hlt k).trans_le (hN (u k))
    rw [← h0, mul_zero, zero_add] at h1
    exact absurd h1 (not_lt.2 (by positivity))
  -- normalise
  set c : ℕ → 𝕜 := fun k => ((‖u k‖⁻¹ : ℝ) : 𝕜)
  have hc (k) : ‖c k‖ = ‖u k‖⁻¹ := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  have h1 (k) : ‖c k • u k‖ = 1 := by rw [norm_smul, hc, inv_mul_cancel₀ (hpos k).ne']
  have h2 (k : ℕ) : η + ((k : ℝ) + 1) * ‖c k • w k‖ < N (c k • u k) := by
    rw [hNs, norm_smul, hc]
    calc η + ((k : ℝ) + 1) * (‖u k‖⁻¹ * ‖w k‖) = ‖u k‖⁻¹ * (η * ‖u k‖ + (k + 1) * ‖w k‖) := by
          have := (hpos k).ne'
          field_simp
      _ < _ := mul_lt_mul_of_pos_left (hlt k) (inv_pos.2 (hpos k))
  have h3 : Tendsto (fun k => c k • w k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [le_div_iff₀ (by positivity), mul_comm]
    have h4 := (h2 k).trans_le ((hN _).trans (h1 k).le)
    linarith
  obtain ⟨v, n, hn, hv, hlim, hloc⟩ := h.exists_subseq_tendsto_restrict_of_tendsto_zero hD
    (fun k => Submodule.smul_mem _ (c k) (huw k)) (C := 1) (fun k => (h1 k).le) h3
  have hv0 : v = 0 := by
    refine Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint (D.closedOp μ).ker) v
      (LinearPMap.mem_ker_iff_mem_graph.2 hv) ?_
    exact Submodule.mem_of_weaklyTendsto (𝕜 := 𝕜) (l := atTop) (x := fun k => c (n k) • u (n k))
      (Submodule.isClosed_orthogonal _) (fun k => Submodule.smul_mem _ _ (hu _)) hlim
  have h5 : Tendsto (fun k => N (c (n k) • u (n k))) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hloc M)).congr fun k => ?_
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [Lp.coeFn_zero F 2 μ] with x hx
    rw [hv0, Pi.sub_apply, hx, Pi.zero_apply, sub_zero]
  refine absurd (ge_of_tendsto h5 (Eventually.of_forall fun k => ?_)) (not_le.2 hη)
  exact (le_add_of_nonneg_right (by positivity)).trans (h2 (n k)).le

/-- **Local control modulo zero vectors**, for all elements of the domain; `P` is the orthogonal
projection onto the kernel. -/
theorem IsElliptic.exists_eLpNorm_restrict_sub_starProjection_le [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ)
    [(D.closedOp μ).ker.HasOrthogonalProjection] (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (eLpNorm (u - (D.closedOp μ).ker.starProjection u : Lp F 2 μ) 2
        (μ.restrict (closedBall 0 M))).toReal ≤ η * ‖u‖ + C * ‖w‖ := by
  obtain ⟨C, hC, h1⟩ := h.exists_eLpNorm_restrict_le_of_mem_orthogonal hD M hη
  refine ⟨C, hC, fun u w huw => ?_⟩
  set S := (D.closedOp μ).ker
  have h2 : (S.starProjection u, 0) ∈ (D.closedOp μ).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 (S.starProjection_apply_mem u)
  have h3 : (u - S.starProjection u, w) ∈ (D.closedOp μ).graph := by
    simpa using Submodule.sub_mem _ huw h2
  have h4 : ‖u - S.starProjection u‖ ≤ ‖u‖ := by
    rw [← S.starProjection_orthogonal_val]
    exact Sᗮ.norm_starProjection_apply_le u
  refine (h1 _ w h3 (S.sub_starProjection_mem_orthogonal u)).trans ?_
  gcongr

/-! ### An estimate with the weight `|x|` outside a ball -/

/-- **The tail estimate.** Let `‖|x| D u‖ ≥ c ‖u‖` for all `u` in the domain which vanish on the
ball of radius `R` and outside of some ball. Then for all `u` in the domain and `M > 1` the mass
outside the ball of radius `R M` is at most `c⁻¹ (‖|x| D u‖ + |σ| π / (2 log M) ‖u‖)`. The proof
uses cut-off functions of the logarithm of `|x|`. -/
theorem ofReal_mul_eLpNorm_compl_le_of_weighted (hD : D.IsLocallyBounded μ) {c R : ℝ} (hR : 0 < R)
    (he : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → (∃ R' : ℝ, ∀ᵐ x ∂μ, R' < ‖x‖ → u x = 0) →
        ENNReal.ofReal c * ‖u‖ₑ ≤ eLpNorm (fun x => ‖x‖ • w x) 2 μ) {M : ℝ} (hM : 1 < M)
    {u : Lp F 2 μ} {w : Lp F' 2 μ} (huw : (u, w) ∈ (D.closedOp μ).graph) :
    ENNReal.ofReal c * eLpNorm u 2 (μ.restrict (closedBall 0 (R * M))ᶜ) ≤
      eLpNorm (fun x => ‖x‖ • w x) 2 μ +
        ENNReal.ofReal (‖D.symbol‖ * (π / (2 * Real.log M))) * ‖u‖ₑ := by
  have hRM : R < R * M := lt_mul_of_one_lt_right hR hM
  have hMM : R * M / R = M := by field_simp
  have hlog : 0 < Real.log M := Real.log_pos hM
  have hπ := Real.pi_pos
  -- the function which vanishes on the ball of radius `R`
  set ζ : E → ℝ := RadialPartition.pair (RadialPartition.log R (R * M)) 1
  have hζL := RadialPartition.lipschitzWith_pair
    (RadialPartition.lipschitzWith_log (E := E) hR hRM) 1
  have hζle (x : E) : ‖ζ x‖ ≤ 1 := Real.abs_sin_le_one _
  have hζ0 (x : E) (hx : ‖x‖ ≤ R) : ζ x = 0 := by
    change Real.sin (RadialPartition.log R (R * M) x) = 0
    rw [RadialPartition.log_of_le hx, Real.sin_zero]
  have hζ1 (x : E) (hx : R * M ≤ ‖x‖) : ζ x = 1 := by
    change Real.sin (RadialPartition.log R (R * M) x) = 1
    rw [RadialPartition.log_of_ge hR hRM hx, Real.sin_pi_div_two]
  have hζd (x : E) : ‖x‖ * ‖fderiv ℝ ζ x‖ ≤ π / (2 * Real.log M) := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, zero_mul]
      positivity
    · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := RadialPartition.sum_norm_sq_fderiv_pair_log_le hR hRM hx
      rw [hMM, Fin.sum_univ_two] at h1
      have h2 : ‖fderiv ℝ ζ x‖ ≤ π / (2 * ‖x‖ * Real.log M) :=
        le_of_sq_le_sq ((le_add_of_nonneg_left (by positivity)).trans h1) (by positivity)
      calc _ ≤ ‖x‖ * (π / (2 * ‖x‖ * Real.log M)) := by gcongr
        _ = _ := by field_simp
  have hζb : MemLp ζ ⊤ μ := memLp_top_of_bound hζL.continuous.aestronglyMeasurable 1
    (Eventually.of_forall hζle)
  -- cut-off functions with bounded support
  obtain ⟨χ, ε, hχL, hχI, hχ1, hχ0, hχd, hε⟩ := RadialPartition.exists_slowCutoff_seq E
  choose L hL using hχL
  have hχle (k : ℕ) (x : E) : ‖χ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχI k x).1]
    exact (hχI k x).2
  have hχb (k : ℕ) : MemLp (χ k) ⊤ μ :=
    memLp_top_of_bound (hL k).continuous.aestronglyMeasurable 1 (Eventually.of_forall (hχle k))
  set S := ‖D.symbol‖
  set A := π / (2 * Real.log M)
  have hu2 := Lp.memLp u
  -- the estimate for the product
  have key (k : ℕ) : ENNReal.ofReal c * eLpNorm u 2 (μ.restrict (closedBall 0 (R * M))ᶜ) ≤
      eLpNorm (fun x => ‖x‖ • w x) 2 μ + ENNReal.ofReal (S * (ε k + A)) * ‖u‖ₑ +
        ENNReal.ofReal c * eLpNorm u 2 (μ.restrict (closedBall 0 k)ᶜ) := by
    have g1 := smulLp_mem_graph_closedOp hD huw (hL k) (hχb k)
    set u₁ := smulLp 𝕜 (χ k) (hχb k) u
    set w₁ := smulLp 𝕜 (χ k) (hχb k) w + multLp _ (D.memLp_symbolAt_fderiv (hL k)) u
    have g2 := smulLp_mem_graph_closedOp hD g1 hζL hζb
    set u₂ := smulLp 𝕜 ζ hζb u₁
    set w₂ := smulLp 𝕜 ζ hζb w₁ + multLp _ (D.memLp_symbolAt_fderiv hζL) u₁
    have e1 : ∀ᵐ x ∂μ, u₂ x = ζ x • χ k x • u x := by
      filter_upwards [coeFn_smulLp 𝕜 hζb u₁, coeFn_smulLp 𝕜 (hχb k) u] with x h1 h2
      rw [h1, h2]
    have e2 : ∀ᵐ x ∂μ, w₂ x = ζ x • (χ k x • w x + D.symbolAt (fderiv ℝ (χ k) x) (u x)) +
        D.symbolAt (fderiv ℝ ζ x) (χ k x • u x) := by
      filter_upwards [coeFn_smulLp 𝕜 hζb w₁, coeFn_smulLp 𝕜 (hχb k) u, coeFn_smulLp 𝕜 (hχb k) w,
        coeFn_multLp (D.memLp_symbolAt_fderiv hζL) u₁,
        coeFn_multLp (D.memLp_symbolAt_fderiv (hL k)) u,
        Lp.coeFn_add (smulLp 𝕜 ζ hζb w₁) (multLp _ (D.memLp_symbolAt_fderiv hζL) u₁),
        Lp.coeFn_add (smulLp 𝕜 (χ k) (hχb k) w) (multLp _ (D.memLp_symbolAt_fderiv (hL k)) u)]
        with x h1 h2 h3 h4 h5 h6 h7
      rw [h6, Pi.add_apply, h1, h7, Pi.add_apply, h3, h5, h4, h2]
    have h3 := he u₂ w₂ g2 (e1.mono fun x hx hxR => by rw [hx, hζ0 x hxR.le, zero_smul])
      ⟨((k : ℝ) + 2) ^ 2, e1.mono fun x hx hxR => by
        rw [hx, hχ0 k x hxR.le, zero_smul, smul_zero]⟩
    -- the mass of `u₂`
    have h4 : eLpNorm u 2 (μ.restrict (closedBall 0 (R * M))ᶜ) ≤
        ‖u₂‖ₑ + eLpNorm u 2 (μ.restrict (closedBall 0 k)ᶜ) := by
      have hm : MeasurableSet (closedBall (0 : E) k) := measurableSet_closedBall
      have hm' : MeasurableSet (closedBall (0 : E) (R * M))ᶜ := measurableSet_closedBall.compl
      have h5 : (closedBall (0 : E) (R * M))ᶜ.indicator u =ᵐ[μ]
          ((closedBall (0 : E) (R * M))ᶜ ∩ closedBall 0 k).indicator u₂ +
            ((closedBall (0 : E) (R * M))ᶜ ∩ (closedBall 0 k)ᶜ).indicator u := by
        filter_upwards [e1] with x hx
        by_cases hx1 : x ∈ (closedBall (0 : E) (R * M))ᶜ
        · have h6 : R * M ≤ ‖x‖ := by
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx1
            exact hx1.le
          by_cases hx2 : x ∈ closedBall (0 : E) k
          · have h7 : ‖x‖ ≤ k + 1 := (mem_closedBall_zero_iff.1 hx2).trans (by linarith)
            have h8 : u₂ x = u x := by rw [hx, hζ1 x h6, hχ1 k x h7, one_smul, one_smul]
            simp [hx1, hx2, h8]
          · simp [hx1, hx2]
        · simp [hx1]
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm'.nullMeasurableSet, eLpNorm_congr_ae h5]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
      · rw [Lp.eNorm_def,
          eLpNorm_indicator_eq_eLpNorm_restrict (hm'.inter hm).nullMeasurableSet]
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
      · rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm'.inter hm.compl).nullMeasurableSet]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
    -- the norm of `|x| w₂`
    have h5 : eLpNorm (fun x => ‖x‖ • w₂ x) 2 μ ≤
        eLpNorm (fun x => ‖x‖ • w x) 2 μ + ENNReal.ofReal (S * (ε k + A)) * ‖u‖ₑ := by
      have hnm : AEStronglyMeasurable (fun x : E => ‖x‖) μ :=
        continuous_norm.aestronglyMeasurable
      have hε0 : 0 ≤ ε k := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hχd k 0)
      have hb : ∀ᵐ x ∂μ, ‖‖x‖ • w₂ x‖ ≤ ‖‖‖x‖ • w x‖ + (S * (ε k + A)) • ‖u x‖‖ := by
        filter_upwards [e2] with x hx
        have h6 : ‖w₂ x‖ ≤ ‖w x‖ + S * ‖fderiv ℝ (χ k) x‖ * ‖u x‖ +
            S * ‖fderiv ℝ ζ x‖ * ‖u x‖ := by
          rw [hx]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            refine (mul_le_of_le_one_left (norm_nonneg _) (hζle x)).trans ?_
            refine (norm_add_le _ _).trans (add_le_add ?_ (D.norm_symbolAt_apply_le _ _))
            rw [norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχle k x)
          · refine (D.norm_symbolAt_apply_le _ _).trans ?_
            gcongr
            rw [norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχle k x)
        rw [norm_smul, norm_smul, norm_norm, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        calc ‖x‖ * ‖w₂ x‖ ≤ ‖x‖ * (‖w x‖ + S * ‖fderiv ℝ (χ k) x‖ * ‖u x‖ +
              S * ‖fderiv ℝ ζ x‖ * ‖u x‖) := by gcongr
          _ = ‖x‖ * ‖w x‖ + S * (‖x‖ * ‖fderiv ℝ (χ k) x‖ + ‖x‖ * ‖fderiv ℝ ζ x‖) * ‖u x‖ := by
              ring
          _ ≤ _ := by
              gcongr
              · exact hχd k x
              · exact hζd x
      refine (eLpNorm_mono_ae (hnm.smul (Lp.aestronglyMeasurable w₂)) hb).trans
        ((eLpNorm_add_le one_le_two).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)))
      · exact eLpNorm_norm _ (hnm.smul (Lp.aestronglyMeasurable w))
      · have h7 := eLpNorm_const_smul (S * (ε k + A)) (fun x => ‖u x‖) 2 μ
        refine h7.trans ?_
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.eNorm_def, ← ofReal_norm,
          Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ENNReal.ofReal c * (‖u₂‖ₑ + eLpNorm u 2 (μ.restrict (closedBall 0 k)ᶜ)) := by gcongr
      _ ≤ _ := by
        rw [mul_add]
        gcongr
        exact h3.trans h5
  -- the limit
  have l1 : Tendsto (fun k => eLpNorm (fun x => ‖x‖ • w x) 2 μ +
      ENNReal.ofReal (S * (ε k + A)) * ‖u‖ₑ +
        ENNReal.ofReal c * eLpNorm u 2 (μ.restrict (closedBall 0 k)ᶜ)) atTop
      (𝓝 (eLpNorm (fun x => ‖x‖ • w x) 2 μ + ENNReal.ofReal (S * (0 + A)) * ‖u‖ₑ +
        ENNReal.ofReal c * 0)) := by
    refine (tendsto_const_nhds.add ?_).add (ENNReal.Tendsto.const_mul
      (hu2.tendsto_eLpNorm_compl_closedBall two_ne_zero ENNReal.ofNat_ne_top)
        (Or.inr ENNReal.ofReal_ne_top))
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ((hε.add_const A).const_mul S))
      (Or.inr eNorm_ne_top)
  simpa using ge_of_tendsto l1 (Eventually.of_forall key)

/-- **Compactness from the estimate with weight.** Let `D` be elliptic and `‖|x| D u‖ ≥ c ‖u‖` for
all `u` in the domain which vanish on the ball of radius `R` and outside of some ball. Then every
bounded sequence `u k` with `‖(1 + |x|) D (u k)‖ → 0` has a subsequence which converges in `L²` to a
zero vector of `D`. -/
theorem IsElliptic.exists_subseq_of_weighted_exterior_estimate [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (he : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → (∃ R' : ℝ, ∀ᵐ x ∂μ, R' < ‖x‖ → u x = 0) →
        ENNReal.ofReal c * ‖u‖ₑ ≤ eLpNorm (fun x => ‖x‖ • w x) 2 μ)
    {u : ℕ → Lp F 2 μ} {w : ℕ → Lp F' 2 μ} (huw : ∀ k, (u k, w k) ∈ (D.closedOp μ).graph) {C : ℝ}
    (hu : ∀ k, ‖u k‖ ≤ C)
    (hw : Tendsto (fun k => eLpNorm (fun x => (1 + ‖x‖) • w k x) 2 μ) atTop (𝓝 0)) :
    ∃ (u₀ : Lp F 2 μ) (n : ℕ → ℕ), StrictMono n ∧ (u₀, 0) ∈ (D.closedOp μ).graph ∧
      Tendsto (fun k => u (n k)) atTop (𝓝 u₀) := by
  have hnm : AEStronglyMeasurable (fun x : E => ‖x‖) μ := continuous_norm.aestronglyMeasurable
  have hw1 : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => zero_le)
      fun k => ?_
    simp only [Lp.eNorm_def]
    refine eLpNorm_mono (Lp.aestronglyMeasurable _) fun x => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg x))
  have hw2 : Tendsto (fun k => eLpNorm (fun x => ‖x‖ • w k x) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => zero_le)
      fun k => ?_
    refine eLpNorm_mono (hnm.smul (Lp.aestronglyMeasurable _)) fun x => ?_
    rw [norm_smul, norm_smul, norm_norm, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨u₀, n, hn, hu₀, -, hloc⟩ := h.exists_subseq_tendsto_restrict_of_tendsto_zero hD huw hu hw1
  refine ⟨u₀, n, hn, hu₀, tendsto_of_tendsto_restrict_of_tight hloc ?_⟩
  suffices ht : TightL2 atTop u from ht.comp hn.tendsto_atTop
  intro ε hε
  have hc' : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.2 hc
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal c * ε / 2 :=
    ENNReal.half_pos (ENNReal.mul_pos hc'.ne' hε.ne').ne'
  -- the choice of the radius
  have hM : Tendsto (fun M : ℝ => ENNReal.ofReal (‖D.symbol‖ * (π / (2 * Real.log M))) *
      ENNReal.ofReal C) atTop (𝓝 (ENNReal.ofReal (‖D.symbol‖ * 0) * ENNReal.ofReal C)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (Tendsto.const_mul _ ?_))
      (Or.inr ENNReal.ofReal_ne_top)
    exact (Real.tendsto_log_atTop.const_mul_atTop zero_lt_two).const_div_atTop _
  rw [mul_zero, ENNReal.ofReal_zero, zero_mul] at hM
  obtain ⟨M, hM1, hM2⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hM.eventually (ge_mem_nhds hδ))).exists
  refine ⟨R * M, ?_⟩
  filter_upwards [hw2.eventually (ge_mem_nhds hδ)] with k hk
  have h1 := ofReal_mul_eLpNorm_compl_le_of_weighted hD hR he hM1 (huw k)
  have h2 : ‖u k‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hu k)
  have h3 : ENNReal.ofReal c * eLpNorm (u k) 2 (μ.restrict (closedBall 0 (R * M))ᶜ) ≤
      ENNReal.ofReal c * ε := by
    refine h1.trans ?_
    rw [← ENNReal.add_halves (ENNReal.ofReal c * ε)]
    exact add_le_add hk (le_trans (by gcongr) hM2)
  exact (ENNReal.mul_le_mul_iff_right hc'.ne' ENNReal.ofReal_ne_top).1 h3

/-- With the estimate with weight, the kernel has finite dimension. -/
theorem IsElliptic.finiteDimensional_ker_of_weighted_exterior_estimate [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (he : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → (∃ R' : ℝ, ∀ᵐ x ∂μ, R' < ‖x‖ → u x = 0) →
        ENNReal.ofReal c * ‖u‖ₑ ≤ eLpNorm (fun x => ‖x‖ • w x) 2 μ) :
    FiniteDimensional 𝕜 (D.closedOp μ).ker := by
  refine Submodule.finiteDimensional_of_seq fun u hu hb => ?_
  obtain ⟨u₀, n, hn, -, hlim⟩ := h.exists_subseq_of_weighted_exterior_estimate hD hc hR he
    (w := fun _ => 0) (fun k => LinearPMap.mem_ker_iff_mem_graph.1 (hu k)) hb (by
      have h1 : eLpNorm (fun x => (1 + ‖x‖) • (0 : Lp F' 2 μ) x) 2 μ = 0 := by
        rw [eLpNorm_congr_ae (g := fun _ => (0 : F'))]
        · simp
        · filter_upwards [Lp.coeFn_zero F' 2 μ] with x hx
          rw [hx, Pi.zero_apply, smul_zero]
      simp only [h1]
      exact tendsto_const_nhds)
  exact ⟨u₀, n, hn, hlim⟩

/-- **The estimate with weight on the whole space**, on the orthogonal complement of the kernel:
`‖u‖ ≤ C ‖(1 + |x|) D u‖`. The right side may be infinite. -/
theorem IsElliptic.exists_eNorm_le_of_weighted_exterior_estimate [FiniteDimensional 𝕜 F]
    (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (he : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      (∀ᵐ x ∂μ, ‖x‖ < R → u x = 0) → (∃ R' : ℝ, ∀ᵐ x ∂μ, R' < ‖x‖ → u x = 0) →
        ENNReal.ofReal c * ‖u‖ₑ ≤ eLpNorm (fun x => ‖x‖ • w x) 2 μ) :
    ∃ C : ℝ≥0, ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ), (u, w) ∈ (D.closedOp μ).graph →
      u ∈ (D.closedOp μ).kerᗮ → ‖u‖ₑ ≤ C * eLpNorm (fun x => (1 + ‖x‖) • w x) 2 μ := by
  by_contra! hcon
  choose u w huw hu hlt using fun k : ℕ => hcon ((k : ℝ≥0) + 1)
  have hpos (k : ℕ) : 0 < ‖u k‖ := by
    rw [norm_pos_iff, ← eNorm_ne_zero]
    exact (zero_le.trans_lt (hlt k)).ne'
  set a : ℕ → 𝕜 := fun k => ((‖u k‖⁻¹ : ℝ) : 𝕜)
  have ha (k) : ‖a k‖ = ‖u k‖⁻¹ := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  have h1 (k) : ‖a k • u k‖ = 1 := by rw [norm_smul, ha, inv_mul_cancel₀ (hpos k).ne']
  have h2 (k : ℕ) : eLpNorm (fun x => (1 + ‖x‖) • (a k • w k : Lp F' 2 μ) x) 2 μ =
      ‖a k‖ₑ * eLpNorm (fun x => (1 + ‖x‖) • w k x) 2 μ := by
    rw [← eLpNorm_const_smul]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (a k) (w k)] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_comm]
  have h3 (k : ℕ) : eLpNorm (fun x => (1 + ‖x‖) • (a k • w k : Lp F' 2 μ) x) 2 μ ≤
      ((k : ℝ≥0∞) + 1)⁻¹ := by
    have h4 : ((k : ℝ≥0∞) + 1) * (‖a k‖ₑ * eLpNorm (fun x => (1 + ‖x‖) • w k x) 2 μ) ≤ 1 := by
      calc _ = ‖a k‖ₑ * (((k : ℝ≥0∞) + 1) * eLpNorm (fun x => (1 + ‖x‖) • w k x) 2 μ) := by ring
        _ ≤ ‖a k‖ₑ * ‖u k‖ₑ := by
            gcongr
            simpa using (hlt k).le
        _ = 1 := by
            rw [← eNorm_smul, ← ofReal_norm, h1, ENNReal.ofReal_one]
    rw [h2, ENNReal.le_inv_iff_mul_le, mul_comm]
    exact h4
  have h5 : Tendsto (fun j : ℕ => ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun j => ?_
    simp
  obtain ⟨u₀, n, hn, hu₀, hlim⟩ := h.exists_subseq_of_weighted_exterior_estimate hD hc hR he
    (fun k => Submodule.smul_mem _ (a k) (huw k)) (C := 1) (fun k => (h1 k).le)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) h3)
  have h6 : u₀ ∈ (D.closedOp μ).kerᗮ := (Submodule.isClosed_orthogonal _).mem_of_tendsto hlim
    (Eventually.of_forall fun k => Submodule.smul_mem _ _ (hu _))
  have h7 : u₀ = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) u₀
    (LinearPMap.mem_ker_iff_mem_graph.2 hu₀) h6
  have h8 : ‖u₀‖ = 1 := tendsto_nhds_unique hlim.norm (by simp only [h1]; exact tendsto_const_nhds)
  rw [h7, norm_zero] at h8
  exact zero_ne_one h8

end FirstOrder
