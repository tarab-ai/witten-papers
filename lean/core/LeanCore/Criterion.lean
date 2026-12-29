/-
Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of
square-integrable harmonic forms on hyperkaehler manifolds: monopole moduli spaces, moduli spaces of
Higgs bundles).  Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-sen, **Lemma 2.1** (the criterion).

The paper uses once that the manifold is complete: an `L²` harmonic form is then closed and coclosed.
Here `Coclosed α` is the hypothesis `⟨dβ, α⟩ = 0` for all `β ∈ L²` with compact support and `dβ ∈ L²`; it is
what "coclosed" is used for in the proof.
-/
import LeanCore.Forms

set_option linter.unusedSectionVars false

namespace LeanCore

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {μ : Measure X}

/-- `⟨dβ, α⟩ = 0` for all `L²` forms `β` with compact support and `L²` differential -/
def Coclosed (W : FormCalculus 𝕜 μ F) (α : X → F) : Prop :=
  ∀ β θ, HasCompactSupport β → MemLp β 2 μ → MemLp θ 2 μ → W.IsD univ β θ →
    ∫ x, ⟪α x, θ x⟫_𝕜 ∂μ = 0

namespace FormCalculus

variable (W : FormCalculus 𝕜 μ F)

/-- `dχ = 0` outside the support of `χ` -/
theorem wdg_off {χ : X → ℝ} (hχ : χ ∈ W.lip) {x : X} (hx : x ∉ tsupport χ) : W.wdg χ x = 0 := by
  refine W.wdg_extr hχ x (Or.inl ?_)
  have h : ∀ᶠ y in 𝓝 x, χ y = 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  filter_upwards [h] with y hy
  rw [hy, image_eq_zero_of_notMem_tsupport hx]

/-- the form `χ e`, extended by `0`: `d(χ e) = dχ ∧ e + χ de` on the whole space -/
theorem cut {χ : X → ℝ} (hχ : χ ∈ W.lip) {U : Set X} (hU : IsOpen U) (hs : tsupport χ ⊆ U)
    {e θ : X → F} (h : W.IsD U e θ) :
    W.IsD univ (fun x => (χ x : 𝕜) • e x) (fun x => W.wdg χ x (e x) + (χ x : 𝕜) • θ x) := by
  refine W.glue isOpen_univ fun x _ => ?_
  by_cases hx : x ∈ tsupport χ
  · exact ⟨U, hU, hs hx, W.leibniz hχ h⟩
  · refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl, hx, ?_⟩
    refine W.congr (W.zero (isClosed_tsupport χ).isOpen_compl) ?_ ?_
    · filter_upwards with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    · filter_upwards with y hy
      simp [image_eq_zero_of_notMem_tsupport hy, W.wdg_off hχ hy]

end FormCalculus

theorem integrable_inner_of_memLp {f g : X → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_𝕜) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- Cauchy–Schwarz over a set `S` outside of which `u` vanishes -/
theorem enorm_integral_inner_le {S : Set X} {u v : X → F}
    (hu0 : ∀ x ∉ S, u x = 0) (hu : AEStronglyMeasurable u (μ.restrict S))
    (hv : AEStronglyMeasurable v (μ.restrict S)) :
    ‖∫ x, ⟪v x, u x⟫_𝕜 ∂μ‖ₑ ≤ N2 μ S u * N2 μ S v := by
  have h1 : ∫ x, ⟪v x, u x⟫_𝕜 ∂μ = ∫ x in S, ⟪v x, u x⟫_𝕜 ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [hu0 x hx, inner_zero_right]
  rw [h1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1) (μ := μ.restrict S)
    (fun (a b : F) => ⟪b, a⟫_𝕜) 1 (f := u) (g := v) (continuous_snd.inner continuous_fst) hu hv
    (Eventually.of_forall fun x => by
      simp only [NNReal.coe_one, one_mul]
      rw [mul_comm]; exact norm_inner_le_norm _ _)
  rw [eLpNorm_one_eq_lintegral_eNorm (hv.inner hu)] at h2
  simpa [N2] using h2

/-- **Lemma 2.1 of the paper on Sen's conjecture.**  `α` is in `L²` and coclosed.  There are functions
`χ_n` with compact support and values in `[0,1]`, `χ_n → 1` pointwise, `|dχ_n| ≤ C/s_n`, and `dχ_n = 0`
outside `D_n` (`D_n = supp dχ_n`), and forms `e_n` near `supp χ_n` with `α = de_n` there and
`‖e_n‖_{L²(D_n)} ≤ C s_n`; and `‖α‖_{L²(D_n)} → 0`.  Then `α = 0`. -/
theorem criterion (W : FormCalculus 𝕜 μ F) {α : X → F} (hα : MemLp α 2 μ) (hco : Coclosed W α)
    {C : ℝ} (hC : 0 ≤ C) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {χ : ℕ → X → ℝ} (hχ : ∀ n, χ n ∈ W.lip) (hcomp : ∀ n, HasCompactSupport (χ n))
    (h01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1) (hlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    {D : ℕ → Set X} (hDsub : ∀ n, D n ⊆ tsupport (χ n))
    (hD0 : ∀ n, ∀ x ∉ D n, W.wdg (χ n) x = 0) (hslope : ∀ n x, W.slope (χ n) x ≤ C / s n)
    {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (hsupp : ∀ n, tsupport (χ n) ⊆ U n)
    {e : ℕ → X → F} (he : ∀ n, W.IsD (U n) (e n) α)
    (heL : ∀ n, MemLp (e n) 2 (μ.restrict (tsupport (χ n))))
    (heD : ∀ n, N2 μ (D n) (e n) ≤ ENNReal.ofReal (C * s n))
    (hαD : Tendsto (fun n => N2 μ (D n) α) atTop (𝓝 0)) :
    α =ᵐ[μ] 0 := by
  have hαm := hα.aestronglyMeasurable
  have hm : ∀ n, Measurable (χ n) := fun n => (W.lip_cont (hχ n)).measurable
  have hts : ∀ n, MeasurableSet (tsupport (χ n)) := fun n => (isClosed_tsupport _).measurableSet
  -- `χ_n e_n` and `dχ_n ∧ e_n` are in `L²`
  have hind : ∀ n, ∀ u : X → F, (∀ x ∉ tsupport (χ n), u x = 0) →
      MemLp u 2 (μ.restrict (tsupport (χ n))) → MemLp u 2 μ := by
    intro n u h0 hu
    have : (tsupport (χ n)).indicator u = u := indicator_eq_self.mpr fun x hx => by
      by_contra h; exact hx (h0 x h)
    rw [← this]
    exact (memLp_indicator_iff_restrict (hts n).nullMeasurableSet).mpr hu
  have hslope0 : 0 ≤ C := hC
  have m1 : ∀ n, MemLp (fun x => ((χ n x : ℝ) : 𝕜) • e n x) 2 μ := by
    intro n
    refine hind n _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) ?_
    refine (heL n).of_le ?_ (Eventually.of_forall fun x => ?_)
    · exact ((RCLike.measurable_ofReal.comp (hm n)).aestronglyMeasurable).smul
        (heL n).aestronglyMeasurable
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (h01 n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 n x).2
  have hwb : ∀ n x, ‖W.wdg (χ n) x (e n x)‖ ≤ C / s n * ‖e n x‖ := fun n x =>
    (W.wdg_le (hχ n) x _).trans (by gcongr; exact hslope n x)
  have m2 : ∀ n, MemLp (fun x => W.wdg (χ n) x (e n x)) 2 μ := by
    intro n
    refine hind n _ (fun x hx => by rw [W.wdg_off (hχ n) hx]; rfl) ?_
    exact (heL n).of_le_mul (W.wdg_meas (hχ n) (heL n).aestronglyMeasurable)
      (Eventually.of_forall fun x => hwb n x)
  have m3 : ∀ n, MemLp (fun x => ((χ n x : ℝ) : 𝕜) • α x) 2 μ := by
    intro n
    refine hα.of_le ?_ (Eventually.of_forall fun x => ?_)
    · exact ((RCLike.measurable_ofReal.comp (hm n)).aestronglyMeasurable).smul hαm
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (h01 n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 n x).2
  have m23 : ∀ n, MemLp (fun x => W.wdg (χ n) x (e n x) + ((χ n x : ℝ) : 𝕜) • α x) 2 μ :=
    fun n => (m2 n).add (m3 n)
  have hcs : ∀ n, HasCompactSupport (fun x => ((χ n x : ℝ) : 𝕜) • e n x) := fun n =>
    (hcomp n).mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h; exact hx (by rw [h]; simp)
  -- `0 = ⟨α, d(χ e)⟩ = ⟨α, dχ ∧ e⟩ + ⟨α, χ α⟩`
  have key : ∀ n, ∫ x, ⟪α x, W.wdg (χ n) x (e n x)⟫_𝕜 ∂μ
      + ∫ x, ⟪α x, ((χ n x : ℝ) : 𝕜) • α x⟫_𝕜 ∂μ = 0 := by
    intro n
    have h1 := hco _ _ (hcs n) (m1 n) (m23 n) (W.cut (hχ n) (hU n) (hsupp n) (he n))
    have i1 : Integrable (fun x => ⟪α x, W.wdg (χ n) x (e n x)⟫_𝕜) μ :=
      integrable_inner_of_memLp hα (m2 n)
    have i2 : Integrable (fun x => ⟪α x, ((χ n x : ℝ) : 𝕜) • α x⟫_𝕜) μ :=
      integrable_inner_of_memLp hα (m3 n)
    rw [← integral_add i1 i2, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (inner_add_right _ _ _).symm
  -- the first term tends to `0`
  have t1 : Tendsto (fun n => ∫ x, ⟪α x, W.wdg (χ n) x (e n x)⟫_𝕜 ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    have hb : ∀ n, ‖∫ x, ⟪α x, W.wdg (χ n) x (e n x)⟫_𝕜 ∂μ‖ₑ
        ≤ ENNReal.ofReal (C * C) * N2 μ (D n) α := by
      intro n
      have heS : AEStronglyMeasurable (e n) (μ.restrict (D n)) :=
        (heL n).aestronglyMeasurable.mono_measure (Measure.restrict_mono (hDsub n) le_rfl)
      refine (enorm_integral_inner_le (𝕜 := 𝕜) (fun x hx => by rw [hD0 n x hx]; rfl)
        (W.wdg_meas (hχ n) heS) hαm.restrict).trans ?_
      gcongr
      have hCs : 0 ≤ C / s n := div_nonneg hC (hs n).le
      calc N2 μ (D n) (fun x => W.wdg (χ n) x (e n x))
          ≤ ENNReal.ofReal (C / s n) * N2 μ (D n) (e n) :=
            N2_le_of_bound (W.wdg_meas (hχ n) heS) (Eventually.of_forall fun x => hwb n x)
        _ ≤ ENNReal.ofReal (C / s n) * ENNReal.ofReal (C * s n) := by gcongr; exact heD n
        _ = ENNReal.ofReal (C * C) := by
            rw [← ENNReal.ofReal_mul hCs]
            congr 1
            have := (hs n).ne'
            field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C * C)) hαD (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  -- the second term tends to `‖α‖²`
  have t2 : Tendsto (fun n => ∫ x, ⟪α x, ((χ n x : ℝ) : 𝕜) • α x⟫_𝕜 ∂μ) atTop
      (𝓝 (∫ x, ⟪α x, α x⟫_𝕜 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖α x‖ ^ 2)
      (fun n => hαm.inner (m3 n).aestronglyMeasurable) (hα.integrable_norm_pow (by norm_num))
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (h01 n x).1,
        inner_self_eq_norm_sq_to_K]
      rw [norm_pow, RCLike.norm_ofReal, abs_norm]
      exact mul_le_of_le_one_left (by positivity) (h01 n x).2
    · have h : Tendsto (fun n => ((χ n x : ℝ) : 𝕜) • α x) atTop (𝓝 (((1 : ℝ) : 𝕜) • α x)) :=
        ((RCLike.continuous_ofReal.tendsto 1).comp (hlim x)).smul_const _
      have h2 := (tendsto_const_nhds (x := α x)).inner h (𝕜 := 𝕜)
      simpa using h2
  have h0 : ∫ x, ⟪α x, α x⟫_𝕜 ∂μ = 0 := by
    have h1 := t1.add t2
    simp only [key, zero_add] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  -- so `‖α‖ = 0`
  have h1 : ∫ x, ‖α x‖ ^ 2 ∂μ = 0 := by
    have h2 : ∫ x, ⟪α x, α x⟫_𝕜 ∂μ = ((∫ x, ‖α x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
      rw [← integral_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [h2] at h0
    exact_mod_cast h0
  rw [integral_eq_zero_iff_of_nonneg (fun x => by positivity)
    (hα.integrable_norm_pow (by norm_num))] at h1
  filter_upwards [h1] with x hx
  have : ‖α x‖ ^ 2 = 0 := hx
  simpa using this

end LeanCore
