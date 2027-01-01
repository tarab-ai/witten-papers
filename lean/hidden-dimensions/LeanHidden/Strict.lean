import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.Rescale
import LeanHidden.Manifold

/-!
# Theorem 5.3 and Corollary 5.4: the bound with one point is not sharp

Context: pure mathematics (spectral geometry). Section 5.1 of the paper "One limit for the hidden
dimensions": for every `n ≥ 2` there is `δ > 0` with `m(M) ≤ m*_n - δ` for all closed `n`-manifolds
with `Ric ≥ 0`, and there is `c < 1` with `V ≤ c ω Dⁿ` for these manifolds, `D` the diameter.

Quoted theorems, as named hypotheses: `ColdingVolume`, `VolumeRigidity`.

The proof does not need Cheng's bound for the diameter or a lower bound for the mean of the test
function: the profiles are close to `1` by `exists_sub_le_of_le_firstEigenvalue`, and two balls in a
manifold of large diameter would have too much volume.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal Topology

universe w

variable {n : ℕ}

/-- **There is no sequence of closed manifolds with `Ric ≥ 0` whose balls become Euclidean**: if the
diameters are bounded, the volumes tend to `ω`, and the balls of radius `r < 1` have at least the
volume `c ω rⁿ`, `c → 1`, uniformly in the centre, then the limit would be a round ball. -/
theorem not_exists_seq_euclidean (hn : 2 ≤ n)
    (colding : ColdingVolume.{w, 0} n) (volume_rigidity : VolumeRigidity.{w, 0} n)
    (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (hM : ∀ i, IsClosedRicciNonneg n (M i)) {D : ℝ}
    (hD : ∀ i, ∀ x y : M i, dist x y ≤ D)
    (hV : Tendsto (fun i => (vol n (M i)).real univ) atTop (𝓝 (omega n)))
    (hB : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ᶠ i in atTop, ∀ x : M i,
      c i * (omega n * r ^ n) ≤ (vol n (M i)).real (closedBall x r)) : False := by
  have hn0 : 0 < n := by omega
  have hω := omega_pos n
  -- the volumes have a positive lower bound after finitely many steps
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hV.eventually_const_le (half_lt_self hω))
  obtain ⟨X, _, _, _, _, φ, ε, f, hφ, hX, hXi, hε, hf⟩ :=
    exists_subseq_isNoncollapsedLimit hn0 (fun i => M (i + i₀)) (fun i => hM _)
      (fun i p => bishopGromov _ _ (hM _) p) (fun i => hD _) (half_pos hω)
      fun i => hi₀ _ (Nat.le_add_left _ _)
  have hφ' : Tendsto (fun i => φ i + i₀) atTop atTop :=
    (tendsto_add_atTop_nat i₀).comp hφ.tendsto_atTop
  have hv : ∀ i, ENNReal.ofReal (omega n / 2) ≤ vol n (M (φ i + i₀)) univ := fun i => by
    have := (hM (φ i + i₀)).isFiniteMeasure_vol
    exact ENNReal.ofReal_le_of_le_toReal (hi₀ _ (Nat.le_add_left _ _))
  have hXne : Nonempty X := hX.2.1
  -- the volumes of balls of the limit
  have hcol : ∀ x : X, ∃ y : ∀ i, M (φ i + i₀), ∀ r > 0, Tendsto
      (fun i => (vol n (M (φ i + i₀))).real (closedBall (y i) r)) atTop
      (𝓝 ((vol n X).real (closedBall x r))) := fun x => by
    choose y hy using fun i => (hf i).exists_dist_le x
    have hy' : Tendsto (fun i => f i (y i)) atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun i => dist_nonneg) hy hε)
    have := (hX.isBishopGromovAt hn0 colding x).1
    exact ⟨y, fun r hr => (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (colding _ X f ε _ (fun i => hM _) hε hf (by simpa using hω) hv y x hy' r hr)⟩
  have hfin := (hX.isBishopGromovAt hn0 colding (Classical.arbitrary X)).1
  have huniv : (vol n X).real univ = omega n := by
    obtain ⟨y, hy⟩ := hcol (Classical.arbitrary X)
    obtain ⟨D', hD'⟩ := isBounded_iff.1 (isCompact_univ (X := X)).isBounded
    have h1 := hy (max (max D D') 1) (by positivity)
    have h2 : closedBall (Classical.arbitrary X) (max (max D D') 1) = univ :=
      eq_univ_of_forall fun a => (hD' (mem_univ _) (mem_univ _)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : ∀ i, closedBall (y i) (max (max D D') 1) = univ := fun i =>
      eq_univ_of_forall fun a => (hD _ _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    simp only [h2, h3] at h1
    exact tendsto_nhds_unique h1 (hV.comp hφ')
  have hball : ∀ x : X, ∀ r ∈ Ioo (0 : ℝ) 1,
      omega n * r ^ n ≤ (vol n X).real (closedBall x r) := fun x r hr => by
    obtain ⟨y, hy⟩ := hcol x
    obtain ⟨c, hc, hc'⟩ := hB r hr
    have h1 := (hc.comp hφ').mul_const (omega n * r ^ n)
    rw [one_mul] at h1
    refine le_of_tendsto_of_tendsto h1 (hy r hr.1) ?_
    filter_upwards [hφ'.eventually hc'] with i hi
    exact hi (y i)
  have hball1 : ∀ x : X, (vol n X).real (ball x 1) = omega n * 1 ^ n := fun x => by
    refine le_antisymm ?_ ?_
    · rw [one_pow, mul_one, ← huniv]
      exact measureReal_mono (subset_univ _)
    · have h1 : Tendsto (fun r : ℝ => omega n * r ^ n) (𝓝[<] 1) (𝓝 (omega n * 1 ^ n)) :=
        ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
      exact (hball x r hr).trans (measureReal_mono (closedBall_subset_ball hr.2))
  refine vol_univ_ne_of_isEuclideanBall hn hXi one_pos
    (fun x => volume_rigidity X hX x 1 one_pos (hball1 x)) hball1 ?_
  rw [huniv, one_pow, mul_one]

/-- A lower bound for the volume of a ball from a lower bound for the profile. -/
theorem MetricMeasure.HasRadialProfile.mul_le_measureReal_closedBall {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : X} {θ : ℝ → ℝ}
    (hn : 0 < n) (h : HasRadialProfile n μ p θ) {r : ℝ} (hr : 0 < r) :
    θ r * (omega n * r ^ n) ≤ μ.real (closedBall p r) := by
  have hω := omega_pos n
  have h1 : IntegrableOn (fun s => n * omega n * s ^ (n - 1) * θ s) (Ioc 0 r) :=
    h.integrableOn.mono_set Ioc_subset_Ioi_self
  have h2 : ∫ s in Ioc 0 r, n * omega n * s ^ (n - 1) * θ s =
      μ.real {x | 0 < dist x p ∧ dist x p ≤ r} := by
    rw [measureReal_def, h.measure_annulus le_rfl, ← ofReal_integral_eq_lintegral_ofReal h1,
      ENNReal.toReal_ofReal]
    · exact setIntegral_nonneg measurableSet_Ioc fun s hs => by
        have := hs.1
        have := h.nonneg s hs.1
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have := hs.1
      have := h.nonneg s hs.1
      positivity
  have h3 : ∫ s in Ioc 0 r, n * omega n * s ^ (n - 1) * θ r = θ r * (omega n * r ^ n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    field_simp
    simp
  rw [← h3]
  refine le_trans (setIntegral_mono_on ?_ h1 measurableSet_Ioc fun s hs => ?_)
    (h2.le.trans (measureReal_mono fun x hx => hx.2))
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · have := hs.1
    have := h.antitone hs.1 hr hs.2
    gcongr

/-- A closed manifold with `Ric ≥ 0` can be rescaled to a given volume. -/
theorem IsClosedRicciNonneg.exists_vol_eq (hn : 0 < n) {M : Type w} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciNonneg n M) {V : ℝ} (hV : 0 < V) :
    ∃ (M' : Type w) (_ : MetricSpace M') (_ : MeasurableSpace M') (_ : BorelSpace M'),
      IsClosedRicciNonneg n M' ∧ (vol n M').real univ = V ∧ massNumber n M' = massNumber n M := by
  have hV0 := hM.vol_real_univ_pos
  have hc : 0 < (V / (vol n M).real univ) ^ (n⁻¹ : ℝ) := by positivity
  obtain ⟨M', _, e, hM', he⟩ := hM.exists_rescaled hc
  let _ : MeasurableSpace M' := borel M'
  have : BorelSpace M' := ⟨rfl⟩
  obtain ⟨h1, -, h2⟩ := massNumber_of_homothety hn e hc he
  refine ⟨M', inferInstance, inferInstance, inferInstance, hM', ?_, h2⟩
  rw [h1, Real.rpow_inv_natCast_pow (by positivity) hn.ne', div_mul_cancel₀ _ hV0.ne']

/-- **Theorem 5.3.** For every `n ≥ 2` there is `δ > 0` such that every closed `n`-manifold with
`Ric ≥ 0` has `m(M) ≤ m*_n - δ`. -/
theorem theorem_5_3 (hn : 2 ≤ n)
    (colding : ColdingVolume.{w, 0} n) (volume_rigidity : VolumeRigidity.{w, 0} n) :
    ∃ δ > 0, ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M],
      IsClosedRicciNonneg n M → massNumber n M ≤ massBound n - δ := by
  have hn0 : 0 < n := by omega
  have hω := omega_pos n
  have hj := besselZero_pos hn0
  by_contra! hcon
  have hseq : ∀ i : ℕ, ∃ (M : Type w) (_ : MetricSpace M) (_ : MeasurableSpace M)
      (_ : BorelSpace M), IsClosedRicciNonneg n M ∧ (vol n M).real univ = omega n ∧
        massBound n - 1 / (i + 1 : ℝ) < massNumber n M := fun i => by
    obtain ⟨M, _, _, _, hM, h⟩ := hcon (1 / (i + 1 : ℝ)) (by positivity)
    obtain ⟨M', i1, i2, i3, hM', h1, h2⟩ := hM.exists_vol_eq hn0 hω
    exact ⟨M', i1, i2, i3, hM', h1, h2 ▸ h⟩
  choose M _ _ _ hM hV hm using hseq
  have hfin := fun i => (hM i).isFiniteMeasure_vol
  -- the lowest eigenvalue is close to `j²`
  set η : ℕ → ℝ := fun i =>
    2 / (besselZero n * omega n ^ (1 / n : ℝ)) * (1 / (i + 1 : ℝ)) with hηdef
  have hη0 : ∀ i, 0 ≤ η i := fun i => by positivity
  have hη : Tendsto η atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 / (besselZero n * omega n ^ (1 / n : ℝ)))
    rwa [mul_zero] at h1
  have hl : ∀ i, (1 - η i) * (besselZero n / 1) ^ 2 ≤ firstEigenvalue (vol n (M i)) := fun i => by
    have h1 := hm i
    rw [massBound, massNumber, hV i] at h1
    have h2 : besselZero n - 1 / (i + 1 : ℝ) / omega n ^ (1 / n : ℝ) <
        √(firstEigenvalue (vol n (M i))) := by
      have h5 : 0 < omega n ^ (1 / n : ℝ) := by positivity
      refine lt_of_eq_of_lt ?_ ((div_lt_iff₀ h5).2 h1)
      field_simp
    have h3 := Real.sq_sqrt (firstEigenvalue_nonneg (vol n (M i)))
    have h4 : η i * besselZero n ^ 2 =
        2 * besselZero n * (1 / (i + 1 : ℝ) / omega n ^ (1 / n : ℝ)) := by
      rw [hηdef]
      field_simp
    rw [div_one, sub_mul, one_mul, h4, ← h3]
    nlinarith [sq_nonneg (√(firstEigenvalue (vol n (M i))) - besselZero n)]
  -- the balls are almost Euclidean
  have hB : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ i, ∀ x : M i,
      c i * (omega n * r ^ n) ≤ (vol n (M i)).real (closedBall x r) := fun r hr => by
    obtain ⟨C, -, hC'⟩ := exists_sub_le_of_le_firstEigenvalue.{w} hn0 one_pos 1 hr
    refine ⟨fun i => 1 - C * η i, by simpa using (hη.const_mul C).const_sub 1, fun i x => ?_⟩
    obtain ⟨θ, hθ, hθ1, -⟩ :=
      (bishopGromov _ _ (hM i) x).exists_hasRadialProfile hn0 ((hM i).hasDensityAt x)
    have h0 : vol n (M i) ≠ 0 := fun h => by simpa [h] using (hM i).vol_real_univ_pos
    have h1 := hC' hθ hθ1 h0 (by rw [hV i]; simp) (η i) (hη0 i) (hl i)
    refine le_trans ?_ (hθ.mul_le_measureReal_closedBall hn0 hr.1)
    have := hr.1
    gcongr
    linarith
  -- the diameter
  obtain ⟨t, ht, ht1⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, 1 < t ^ n + (1 / 2) ^ n := by
    have h1 : Tendsto (fun t : ℝ => t ^ n + (1 / 2) ^ n) (𝓝[<] 1) (𝓝 (1 ^ n + (1 / 2) ^ n)) :=
      (((continuous_pow n).add continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : (1 : ℝ) < 1 ^ n + (1 / 2) ^ n := by
      rw [one_pow]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨t, h3, h4⟩ := ((h1.eventually_const_lt h2).and
      (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
    exact ⟨t, h4, h3⟩
  obtain ⟨c₁, hc₁, hc₁'⟩ := hB t ht
  obtain ⟨c₂, hc₂, hc₂'⟩ := hB (1 / 2) (by norm_num)
  have hdiam : ∀ᶠ i in atTop, ∀ x y : M i, dist x y ≤ 3 / 2 := by
    have h1 : Tendsto (fun i => c₁ i * t ^ n + c₂ i * (1 / 2) ^ n) atTop
        (𝓝 (1 * t ^ n + 1 * (1 / 2) ^ n)) := (hc₁.mul_const _).add (hc₂.mul_const _)
    rw [one_mul, one_mul] at h1
    filter_upwards [h1.eventually_const_lt ht1] with i hi x y
    by_contra! hxy
    have h2 : Disjoint (closedBall x t) (closedBall y (1 / 2)) :=
      closedBall_disjoint_closedBall (by linarith [ht.2])
    have h3 := measureReal_union (μ := vol n (M i)) h2 measurableSet_closedBall
    have h4 : (vol n (M i)).real (closedBall x t ∪ closedBall y (1 / 2)) ≤ omega n := by
      rw [← hV i]
      exact measureReal_mono (subset_univ _)
    nlinarith [hc₁' i x, hc₂' i y]
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hdiam
  refine not_exists_seq_euclidean hn colding volume_rigidity (fun i => M (i + i₀))
    (fun i => hM _) (D := 3 / 2) (fun i => hi₀ _ (Nat.le_add_left _ _))
    (by simp only [hV]; exact tendsto_const_nhds) fun r hr => ?_
  obtain ⟨c, hc, hc'⟩ := hB r hr
  exact ⟨fun i => c (i + i₀), hc.comp (tendsto_add_atTop_nat i₀), .of_forall fun i => hc' _⟩

/-- **Corollary 5.4.** For every `n ≥ 2` there is `c < 1` such that `V ≤ c ω Dⁿ` for every closed
`n`-manifold with `Ric ≥ 0` and diameter `D`. -/
theorem corollary_5_4 (hn : 2 ≤ n)
    (colding : ColdingVolume.{w, 0} n) (volume_rigidity : VolumeRigidity.{w, 0} n) :
    ∃ c < 1, ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M],
      IsClosedRicciNonneg n M →
        (vol n M).real univ ≤ c * (omega n * diam (univ : Set M) ^ n) := by
  have hn0 : 0 < n := by omega
  have hω := omega_pos n
  by_contra! hcon
  have hseq : ∀ i : ℕ, ∃ (M : Type w) (_ : MetricSpace M) (_ : MeasurableSpace M)
      (_ : BorelSpace M), IsClosedRicciNonneg n M ∧ (∀ x y : M, dist x y ≤ 1) ∧
        (1 - 1 / (i + 1 : ℝ)) * omega n < (vol n M).real univ := fun i => by
    obtain ⟨M, _, _, _, hM, h⟩ := hcon (1 - 1 / (i + 1 : ℝ)) (sub_lt_self _ (by positivity))
    have : CompactSpace M := hM.1
    have : ConnectedSpace M := hM.2.1
    have hfin := hM.isFiniteMeasure_vol
    have hbd : Bornology.IsBounded (univ : Set M) := isCompact_univ.isBounded
    -- the diameter is positive
    have hD : 0 < diam (univ : Set M) := by
      refine diam_nonneg.lt_of_ne fun h0 => ?_
      obtain ⟨p⟩ : Nonempty M := inferInstance
      have h1 : (univ : Set M) = {p} := by
        refine eq_singleton_iff_unique_mem.2 ⟨mem_univ p, fun x _ => dist_le_zero.1 ?_⟩
        exact (dist_le_diam_of_mem hbd (mem_univ x) (mem_univ p)).trans h0.symm.le
      have h2 := hM.vol_real_univ_pos
      rw [h1, measureReal_def, (nullSingletonClass_vol hn0 M).measure_singleton p] at h2
      simp at h2
    obtain ⟨M', _, e, hM', he⟩ := hM.exists_rescaled (inv_pos.2 hD)
    let _ : MeasurableSpace M' := borel M'
    have : BorelSpace M' := ⟨rfl⟩
    obtain ⟨h1, -, -⟩ := massNumber_of_homothety hn0 e (inv_pos.2 hD) he
    refine ⟨M', inferInstance, inferInstance, inferInstance, hM', fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [he, inv_mul_le_one₀ hD]
      exact dist_le_diam_of_mem hbd (mem_univ x) (mem_univ y)
    · rw [h1, inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
  choose M _ _ _ hM hD hV using hseq
  have hfin := fun i => (hM i).isFiniteMeasure_vol
  have hle : ∀ i, ∀ x : M i, ∀ r, 0 < r →
      (vol n (M i)).real (closedBall x r) ≤ omega n * r ^ n := fun i x r hr =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((hM i).vol_closedBall_le hn0 x hr)
  have huniv : ∀ i, ∀ x : M i, closedBall x 1 = univ := fun i x =>
    eq_univ_of_forall fun y => hD i y x
  have hc : Tendsto (fun i : ℕ => 1 - 1 / (i + 1 : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  refine not_exists_seq_euclidean hn colding volume_rigidity M hM hD ?_
    fun r hr => ⟨fun i => 1 - 1 / (i + 1 : ℝ), hc, .of_forall fun i x => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hc.mul_const (omega n))
      tendsto_const_nhds (fun i => (hV i).le) fun i => ?_
    have : ConnectedSpace (M i) := (hM i).2.1
    obtain ⟨x⟩ : Nonempty (M i) := inferInstance
    simpa [huniv i x] using hle i x 1 one_pos
  · have h1 := (bishopGromov _ _ (hM i) x).measureReal_closedBall_mul_le hn0
      ((nullSingletonClass_vol hn0 (M i)).measure_singleton x) hr.1 hr.2.le
    rw [huniv i x, one_pow, mul_one] at h1
    refine le_trans ?_ h1
    have := hr.1
    rw [← mul_assoc]
    gcongr
    exact (hV i).le
