/-
Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of
square-integrable harmonic forms on hyperkaehler manifolds: monopole moduli spaces, moduli spaces of
Higgs bundles).  Nothing here concerns cryptography, code-breaking or security.

Tools for the last sections of study/note-sen, study/note-hausel-all (Section 21.5) and
study/note-hausel-even (Section 10.1): degrees, the star operator, Stokes' theorem for a closed form with
compact support, and the approximation `α_s` ("Cutting off", "Step 2").
-/
import LeanCore.Criterion

set_option linter.unusedSectionVars false

namespace LeanCore

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {μ : Measure X}

/-- `α` is a form of degree `q`; `Deg q` is the part of degree `q` of the fibre -/
def HasDeg (μ : Measure X) (Deg : ℕ → Submodule 𝕜 F) (q : ℕ) (α : X → F) : Prop :=
  ∀ᵐ x ∂μ, α x ∈ Deg q

/-- `ζ` is in `L²` over the compact subsets of `U` -/
def LocL2On (μ : Measure X) (U : Set X) (ζ : X → F) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → N2 μ K ζ < ∞

theorem LocL2On.mono {U V : Set X} {ζ : X → F} (h : LocL2On μ U ζ) (hV : V ⊆ U) : LocL2On μ V ζ :=
  fun K hK hKV => h K hK (hKV.trans hV)

/-- `ω` is exact on `U`: its class in the cohomology of `U` (computed by the forms with coefficients in
`L²_loc`) is `0` -/
def ExactOn (W : FormCalculus 𝕜 μ F) (U : Set X) (ω : X → F) : Prop :=
  ∃ ζ, LocL2On μ U ζ ∧ W.IsD U ζ ω

/-- The star operator.  `st = *⁻¹` on the fibres (extended to complex forms so that it is linear), so that
`u ∧ v̄ = ⟪st v, u⟫ dvol` if `u ∧ v̄` has the degree `n`, the dimension.  `closed` is Stokes' theorem
`∫ dβ ∧ v̄ = ± ∫ β ∧ dv̄ = 0`, for `β ∈ L²` with compact support and `dβ ∈ L²`. -/
structure HodgeStar (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F) (n : ℕ) where
  st : F →ₗᵢ[𝕜] F
  st_deg : ∀ p ≤ n, ∀ v ∈ Deg p, st v ∈ Deg (n - p)
  st_st : ∀ p ≤ n, ∀ v ∈ Deg p, st (st v) = ((-1 : 𝕜) ^ (p * (n - p))) • v
  closed : ∀ v, MemLp v 2 μ → W.IsD univ v 0 → Coclosed W (fun x => st (v x))

/-- a cut-off function `χ(ϱ/s)`: `1` for `ϱ ≤ 5s/4`, `0` for `ϱ ≥ 7s/4` -/
structure IsCut (W : FormCalculus 𝕜 μ F) (ρ : X → ℝ) (Cχ s : ℝ) (χ : X → ℝ) : Prop where
  lip : χ ∈ W.lip
  mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  one : ∀ x, ρ x ≤ 5 / 4 * s → χ x = 1
  zero : ∀ x, 7 / 4 * s ≤ ρ x → χ x = 0
  slope : ∀ x, W.slope χ x ≤ Cχ / s

section cut
variable {W : FormCalculus 𝕜 μ F} {χ : X → ℝ}

theorem wdg_of_one (hχ : χ ∈ W.lip) (h : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {x : X} (h1 : χ x = 1) :
    W.wdg χ x = 0 :=
  W.wdg_extr hχ x (Or.inr (Eventually.of_forall fun y => by rw [h1]; exact (h y).2))

theorem wdg_of_zero (hχ : χ ∈ W.lip) (h : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {x : X} (h1 : χ x = 0) :
    W.wdg χ x = 0 :=
  W.wdg_extr hχ x (Or.inl (Eventually.of_forall fun y => by rw [h1]; exact (h y).1))

/-- the `L²` norm of `χ v` -/
theorem N2_cut_le (hχ : χ ∈ W.lip) (h : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (S : Set X) (v : X → F) :
    N2 μ S (fun x => ((χ x : ℝ) : 𝕜) • v x) ≤ N2 μ S v := by
  by_cases htop : N2 μ S v = ∞
  · rw [htop]; exact le_top
  · have h2 : N2 μ S (fun x => ((χ x : ℝ) : 𝕜) • v x) ≤ ENNReal.ofReal 1 * N2 μ S v := by
      refine N2_le_of_bound ?_ (Eventually.of_forall fun x => ?_)
      · exact ((RCLike.measurable_ofReal.comp
          (W.lip_cont hχ).measurable).aestronglyMeasurable).smul (aesm_of_N2 htop)
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (h x).1]
        exact mul_le_mul_of_nonneg_right (h x).2 (norm_nonneg _)
    simpa using h2

/-- the `L²` norm of `dχ ∧ v` -/
theorem N2_wdg_le (hχ : χ ∈ W.lip) {c : ℝ} (hc : 0 < c) (h : ∀ x, W.slope χ x ≤ c) (S : Set X)
    (v : X → F) : N2 μ S (fun x => W.wdg χ x (v x)) ≤ ENNReal.ofReal c * N2 μ S v := by
  by_cases htop : N2 μ S v = ∞
  · rw [htop, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc)]; exact le_top
  · exact N2_le_of_bound (W.wdg_meas hχ (aesm_of_N2 htop)) (Eventually.of_forall fun x =>
      (W.wdg_le hχ x _).trans (by gcongr; exact h x))

/-- if `χ` has compact support and `ζ` and `v = dζ` are in `L²` over compact sets near the support, then
`χ ζ` and `d(χ ζ)` are in `L²` -/
theorem cut_memLp (hχ : χ ∈ W.lip) (h : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (hs : ∀ x, W.slope χ x ≤ c) {ζ v : X → F} (hζ : N2 μ (tsupport χ) ζ < ∞)
    (hv : N2 μ (tsupport χ) v < ∞) :
    MemLp (fun x => ((χ x : ℝ) : 𝕜) • ζ x) 2 μ ∧
      MemLp (fun x => W.wdg χ x (ζ x) + ((χ x : ℝ) : 𝕜) • v x) 2 μ := by
  have hm : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  constructor
  · rw [memLp_iff_N2_univ, N2_univ_eq hm fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]]
    exact (N2_cut_le hχ h _ _).trans_lt hζ
  · rw [memLp_iff_N2_univ, N2_univ_eq hm fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx, W.wdg_off hχ hx]]
    refine (N2_add_le _ (fun x => W.wdg χ x (ζ x)) (fun x => ((χ x : ℝ) : 𝕜) • v x)).trans_lt ?_
    exact ENNReal.add_lt_top.mpr
      ⟨(N2_wdg_le hχ hc hs _ _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hζ),
        (N2_cut_le hχ h _ _).trans_lt hv⟩

end cut

/-- the integral of `⟪κ, dζ⟫` is `0` if `κ` is coclosed with compact support, and `ζ` is in `L²_loc` -/
theorem Coclosed.pair_exact {W : FormCalculus 𝕜 μ F} {κ : X → F} (hκ : Coclosed W κ)
    {χ : X → ℝ} (hχ : χ ∈ W.lip) (h : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (hs : ∀ x, W.slope χ x ≤ c) (hcomp : HasCompactSupport χ) (h1 : ∀ x, κ x ≠ 0 → χ x = 1)
    {U : Set X} (hU : IsOpen U) (hχU : tsupport χ ⊆ U) {ζ v : X → F} (hd : W.IsD U ζ v)
    (hζ : N2 μ (tsupport χ) ζ < ∞) (hv : N2 μ (tsupport χ) v < ∞) :
    ∫ x, ⟪κ x, v x⟫_𝕜 ∂μ = 0 := by
  obtain ⟨m1, m2⟩ := cut_memLp hχ h hc hs hζ hv
  have hcs : HasCompactSupport (fun x => ((χ x : ℝ) : 𝕜) • ζ x) := hcomp.mono fun x hx => by
    simp only [Function.mem_support] at hx ⊢
    intro h; exact hx (by rw [h]; simp)
  have h0 := hκ _ _ hcs m1 m2 (W.cut hχ hU hχU hd)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h0
  by_cases hx : κ x = 0
  · change ⟪κ x, v x⟫_𝕜 = ⟪κ x, _⟫_𝕜
    rw [hx, inner_zero_left, inner_zero_left]
  · have h2 := h1 x hx
    have h3 : W.wdg χ x (ζ x) + ((χ x : ℝ) : 𝕜) • v x = v x := by
      rw [h2, wdg_of_one hχ h h2, LinearMap.zero_apply, zero_add, RCLike.ofReal_one, one_smul]
    change ⟪κ x, v x⟫_𝕜 = ⟪κ x, _⟫_𝕜
    rw [h3]

/-- limits in `L²` and the pairing with a fixed `L²` form -/
theorem tendsto_pair {κ f : X → F} {g : ℕ → X → F} (hκ : MemLp κ 2 μ) (hf : MemLp f 2 μ)
    (hg : ∀ n, MemLp (g n) 2 μ) (h : Tendsto (fun n => N2 μ univ (f - g n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪κ x, g n x⟫_𝕜 ∂μ) atTop (𝓝 (∫ x, ⟪κ x, f x⟫_𝕜 ∂μ)) := by
  have h1 : ∀ n, ∫ x, ⟪κ x, f x⟫_𝕜 ∂μ - ∫ x, ⟪κ x, g n x⟫_𝕜 ∂μ
      = ∫ x, ⟪κ x, (f - g n) x⟫_𝕜 ∂μ := fun n => by
    have i1 : Integrable (fun x => ⟪κ x, f x⟫_𝕜) μ := integrable_inner_of_memLp hκ hf
    have i2 : Integrable (fun x => ⟪κ x, g n x⟫_𝕜) μ := integrable_inner_of_memLp hκ (hg n)
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, inner_sub_right]
  have h2 : Tendsto (fun n => ∫ x, ⟪κ x, (f - g n) x⟫_𝕜 ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    have hb : ∀ n, ‖∫ x, ⟪κ x, (f - g n) x⟫_𝕜 ∂μ‖ₑ ≤ N2 μ univ (f - g n) * N2 μ univ κ := fun n =>
      enorm_integral_inner_le (𝕜 := 𝕜) (fun x hx => absurd (mem_univ x) hx)
        (hf.sub (hg n)).aestronglyMeasurable.restrict hκ.aestronglyMeasurable.restrict
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
    have := ENNReal.Tendsto.mul_const (b := N2 μ univ κ) h
      (Or.inr (memLp_iff_N2_univ.mp hκ).ne)
    simpa using this
  have h3 := (tendsto_const_nhds (x := ∫ x, ⟪κ x, f x⟫_𝕜 ∂μ)).sub h2
  simp only [sub_zero] at h3
  exact h3.congr fun n => by rw [← h1 n]; ring

theorem ae_zero_of_inner_self {α : X → F} (hα : MemLp α 2 μ) (h : ∫ x, ⟪α x, α x⟫_𝕜 ∂μ = 0) :
    α =ᵐ[μ] 0 := by
  have h1 : ∫ x, ‖α x‖ ^ 2 ∂μ = 0 := by
    have h2 : ∫ x, ⟪α x, α x⟫_𝕜 ∂μ = ((∫ x, ‖α x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
      rw [← integral_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [h2] at h
    exact_mod_cast h
  rw [integral_eq_zero_iff_of_nonneg (fun x => by positivity)
    (hα.integrable_norm_pow (by norm_num))] at h1
  filter_upwards [h1] with x hx
  have : ‖α x‖ ^ 2 = 0 := hx
  simpa using this

/-- **Cutting off** (Section 21.5 of the paper for odd degree, Step 2 of the paper for even degree).
`α ∈ L²` is closed, and has on `{s < ϱ < 2s}` a primitive `β` with `‖β‖ ≤ C s ‖α‖_{s/2 < ϱ < 4s}`.  Then there
is a closed `L²` form `α_s` with support in `{ϱ ≤ 2s}` and `‖α - α_s‖ ≤ (2 + C C_χ) ‖α‖_{ϱ > s/2}`. -/
theorem cutting_off (W : FormCalculus 𝕜 μ F) {ρ : X → ℝ} (hρ : Continuous ρ) {Cχ C s : ℝ}
    (hs : 0 < s) (hCχ : 0 < Cχ) (hC : 0 ≤ C) {χ : X → ℝ} (hχ : IsCut W ρ Cχ s χ) {α β : X → F}
    (hα : MemLp α 2 μ) (hcl : W.IsD univ α 0) (hβ : W.IsD {x | s < ρ x ∧ ρ x < 2 * s} β α)
    (hβn : N2 μ {x | s < ρ x ∧ ρ x < 2 * s} β
      ≤ ENNReal.ofReal (C * s) * N2 μ {x | s / 2 < ρ x ∧ ρ x < 4 * s} α) :
    ∃ αs : X → F, W.IsD univ αs 0 ∧ MemLp αs 2 μ ∧ (∀ x, αs x ≠ 0 → ρ x ≤ 2 * s) ∧
      N2 μ univ (α - αs) ≤ ENNReal.ofReal (2 + C * Cχ) * N2 μ {x | s / 2 < ρ x} α := by
  classical
  set R : Set X := {x | s < ρ x ∧ ρ x < 2 * s} with hR
  have oR : IsOpen R := (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)
  set αs : X → F := fun x => if ρ x ≤ s then α x else
    if ρ x < 2 * s then W.wdg χ x (β x) + ((χ x : ℝ) : 𝕜) • α x else 0 with hαs
  have v1 : ∀ x, ρ x < 5 / 4 * s → αs x = α x := by
    intro x hx
    simp only [hαs]
    split_ifs with h1 h2
    · rfl
    · have h3 := hχ.one x hx.le
      simp [h3, wdg_of_one hχ.lip hχ.mem h3]
    · linarith
  have v2 : ∀ x ∈ R, αs x = W.wdg χ x (β x) + ((χ x : ℝ) : 𝕜) • α x := by
    intro x hx
    simp only [hαs]
    rw [ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]
  have v3 : ∀ x, 7 / 4 * s < ρ x → αs x = 0 := by
    intro x hx
    simp only [hαs]
    rw [ite_eq_right (by linarith)]
    split_ifs
    · have h3 := hχ.zero x hx.le
      simp [h3, wdg_of_zero hχ.lip hχ.mem h3]
    · rfl
  -- `α_s` is closed
  have c1 : W.IsD univ αs 0 := by
    refine W.glue isOpen_univ fun x _ => ?_
    by_cases h1 : ρ x < 5 / 4 * s
    · refine ⟨{x | ρ x < 5 / 4 * s}, isOpen_lt hρ continuous_const, h1, ?_⟩
      exact W.congr (W.mono hcl (isOpen_lt hρ continuous_const) (subset_univ _))
        (Eventually.of_forall fun y hy => (v1 y hy).symm) (Eventually.of_forall fun _ _ => rfl)
    · by_cases h2 : ρ x < 2 * s
      · refine ⟨R, oR, ⟨by linarith, h2⟩, ?_⟩
        exact W.congr (W.dd (W.leibniz hχ.lip hβ))
          (Eventually.of_forall fun y hy => (v2 y hy).symm) (Eventually.of_forall fun _ _ => rfl)
      · refine ⟨{x | 7 / 4 * s < ρ x}, isOpen_lt continuous_const hρ, ?_, ?_⟩
        · change 7 / 4 * s < ρ x; linarith
        · exact W.congr (W.zero (isOpen_lt continuous_const hρ))
            (Eventually.of_forall fun y hy => (v3 y hy).symm) (Eventually.of_forall fun _ _ => rfl)
  -- the norm of the difference
  set A : ℝ≥0∞ := N2 μ {x | s / 2 < ρ x} α with hA
  have sub1 : R ⊆ {x | s / 2 < ρ x} := fun x hx => by
    change s / 2 < ρ x; linarith [hx.1]
  have hsub2 : {x | s / 2 < ρ x ∧ ρ x < 4 * s} ⊆ {x | s / 2 < ρ x} := fun x hx => hx.1
  have b2 : N2 μ R (α - αs) ≤ A + ENNReal.ofReal (C * Cχ) * A := by
    have e1 : N2 μ R (α - αs) = N2 μ R
        ((fun x => ((1 - χ x : ℝ) : 𝕜) • α x) - fun x => W.wdg χ x (β x)) := by
      refine N2_congr ((ae_restrict_iff' oR.measurableSet).mpr (Eventually.of_forall fun x hx => ?_))
      simp only [Pi.sub_apply]
      rw [v2 x hx]
      push_cast
      rw [sub_smul, one_smul]; abel
    rw [e1]
    refine (N2_sub_le _ _ _).trans (add_le_add ?_ ?_)
    · have hαm : AEStronglyMeasurable α (μ.restrict R) := hα.aestronglyMeasurable.restrict
      have : N2 μ R (fun x => ((1 - χ x : ℝ) : 𝕜) • α x) ≤ ENNReal.ofReal 1 * N2 μ R α := by
        refine N2_le_of_bound ?_ (Eventually.of_forall fun x => ?_)
        · exact ((RCLike.measurable_ofReal.comp (measurable_const.sub
            (W.lip_cont hχ.lip).measurable)).aestronglyMeasurable).smul hαm
        · have := hχ.mem x
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith [this.2])]
          exact mul_le_mul_of_nonneg_right (by linarith [this.1]) (norm_nonneg _)
      rw [ENNReal.ofReal_one, one_mul] at this
      exact this.trans (N2_mono sub1 _)
    · refine (N2_wdg_le hχ.lip (div_pos hCχ hs) hχ.slope _ _).trans ?_
      calc ENNReal.ofReal (Cχ / s) * N2 μ R β
          ≤ ENNReal.ofReal (Cχ / s) * (ENNReal.ofReal (C * s) * A) := by
            gcongr
            exact hβn.trans (by gcongr; exact N2_mono hsub2 _)
        _ = ENNReal.ofReal (C * Cχ) * A := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos hCχ hs).le]
            congr 2; field_simp
  have b1 : N2 μ {x | ρ x ≤ s} (α - αs) = 0 := by
    rw [N2_congr (g := 0) ((ae_restrict_iff' (measurableSet_le hρ.measurable
      measurable_const)).mpr (Eventually.of_forall fun x hx => ?_)), N2_zero]
    have hx : ρ x ≤ s := hx
    simp [v1 x (by linarith)]
  have b3 : N2 μ {x | 2 * s ≤ ρ x} (α - αs) ≤ A := by
    rw [N2_congr (g := α) ((ae_restrict_iff' (measurableSet_le measurable_const
      hρ.measurable)).mpr (Eventually.of_forall fun x hx => ?_))]
    · refine N2_mono (fun x hx => ?_) _
      have hx : 2 * s ≤ ρ x := hx
      change s / 2 < ρ x; linarith
    · have hx : 2 * s ≤ ρ x := hx
      simp [v3 x (by linarith)]
  have b : N2 μ univ (α - αs) ≤ ENNReal.ofReal (2 + C * Cχ) * A := by
    have hun : (univ : Set X) ⊆ ({x | ρ x ≤ s} ∪ R) ∪ {x | 2 * s ≤ ρ x} := by
      intro x _
      by_cases h1 : ρ x ≤ s
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ρ x < 2 * s
        · exact Or.inl (Or.inr ⟨not_le.mp h1, h2⟩)
        · exact Or.inr (not_lt.mp h2)
    calc N2 μ univ (α - αs) ≤ (N2 μ {x | ρ x ≤ s} (α - αs) + N2 μ R (α - αs))
          + N2 μ {x | 2 * s ≤ ρ x} (α - αs) :=
          (N2_mono hun _).trans ((N2_union_le _ _ _).trans (by gcongr; exact N2_union_le _ _ _))
      _ ≤ (0 + (A + ENNReal.ofReal (C * Cχ) * A)) + A := by
          rw [b1]; gcongr
      _ = ENNReal.ofReal (2 + C * Cχ) * A := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity)]
          have : ENNReal.ofReal 2 = 2 := by simp
          rw [this]; ring
  have hAfin : A < ∞ := (N2_mono (subset_univ _) _).trans_lt (memLp_iff_N2_univ.mp hα)
  have m : MemLp (α - αs) 2 μ :=
    memLp_iff_N2_univ.mpr (b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAfin))
  refine ⟨αs, c1, ?_, fun x hx => ?_, b⟩
  · have := hα.sub m
    rwa [sub_sub_cancel] at this
  · by_contra h
    exact hx (v3 x (by linarith))

/-- the norms of an `L²` form over `{ϱ > a s}` tend to `0` -/
theorem tail_zero {ρ : X → ℝ} (hρ : Continuous ρ) {α : X → F} (hα : MemLp α 2 μ) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => N2 μ {x | s n / 2 < ρ x} α) atTop (𝓝 0) := by
  refine N2_tail hα (fun n => (isOpen_lt continuous_const hρ).measurableSet) fun x => ?_
  filter_upwards [hs.eventually_ge_atTop (2 * ρ x)] with n hn
  exact not_lt.mpr (by linarith)

/-- the function `ϱ` on `M`: it is continuous, `{ϱ ≤ R}` is compact (Hitchin's map is proper), and there are
cut-off functions `χ(ϱ/s)` (because `|dϱ| ≤ 1`) -/
structure Exhaustion (W : FormCalculus 𝕜 μ F) (ρ : X → ℝ) : Prop where
  cont : Continuous ρ
  proper : ∀ R, IsCompact {x | ρ x ≤ R}
  cut : ∃ Cχ : ℝ, 0 < Cχ ∧ ∀ s : ℝ, 0 < s → ∃ χ, IsCut W ρ Cχ s χ

section exhaustion
variable {W : FormCalculus 𝕜 μ F} {ρ : X → ℝ}

/-- **Stokes' theorem** `∫ dζ ∧ z̄ = 0` for a closed `L²` form `z` with compact support; nothing is assumed on
the growth of `ζ` -/
theorem stokes {Deg : ℕ → Submodule 𝕜 F} {n : ℕ} (H : HodgeStar W Deg n) (E : Exhaustion W ρ)
    {z v : X → F} (hz : MemLp z 2 μ) (hcl : W.IsD univ z 0) {R : ℝ} (hR : ∀ x, z x ≠ 0 → ρ x ≤ R)
    (hv : MemLp v 2 μ) (hex : ExactOn W univ v) : ∫ x, ⟪H.st (z x), v x⟫_𝕜 ∂μ = 0 := by
  obtain ⟨ζ, h1, h2⟩ := hex
  obtain ⟨Cχ, hCχ, hcut⟩ := E.cut
  set s := max R 1 with hs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨χ, hχ⟩ := hcut s hs0
  have hsup : tsupport χ ⊆ {x | ρ x ≤ 7 / 4 * s} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le E.cont continuous_const)
    by_contra h
    exact hx (hχ.zero x (not_le.mp h).le)
  have hcomp : HasCompactSupport χ :=
    (E.proper _).of_isClosed_subset (isClosed_tsupport _) hsup
  refine (H.closed z hz hcl).pair_exact hχ.lip hχ.mem (div_pos hCχ hs0) hχ.slope hcomp
    (fun x hx => hχ.one x ?_) isOpen_univ (subset_univ _) h2 (h1 _ hcomp (subset_univ _))
    ((N2_mono (subset_univ _) _).trans_lt (memLp_iff_N2_univ.mp hv))
  have h3 : z x ≠ 0 := fun h => hx (by simp [h])
  have h4 : R ≤ s := le_max_left _ _
  linarith [hR x h3]

/-- the forms `α_s` for a sequence `s → ∞` -/
theorem approx_seq (E : Exhaustion W ρ) {α : X → F} (hα : MemLp α 2 μ) (hcl : W.IsD univ α 0)
    {C s₀ : ℝ} (hC : 0 ≤ C)
    (hprim : ∀ s ≥ s₀, ∃ β : X → F, W.IsD {x | s < ρ x ∧ ρ x < 2 * s} β α ∧
      N2 μ {x | s < ρ x ∧ ρ x < 2 * s} β
        ≤ ENNReal.ofReal (C * s) * N2 μ {x | s / 2 < ρ x ∧ ρ x < 4 * s} α) :
    ∃ (a : ℕ → X → F) (R : ℕ → ℝ), (∀ n, W.IsD univ (a n) 0 ∧ MemLp (a n) 2 μ ∧
      ∀ x, a n x ≠ 0 → ρ x ≤ R n) ∧ Tendsto (fun n => N2 μ univ (α - a n)) atTop (𝓝 0) := by
  obtain ⟨Cχ, hCχ, hcut⟩ := E.cut
  set s : ℕ → ℝ := fun n => max s₀ 1 + n with hs
  have b0 : ∀ n, s₀ ≤ s n := fun n =>
    (le_max_left _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have pos : ∀ n, 0 < s n := fun n => lt_of_lt_of_le one_pos
    ((le_max_right _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  have slim : Tendsto s atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  choose β b1 b2 using fun n => hprim (s n) (b0 n)
  choose χ hχ using fun n => hcut (s n) (pos n)
  choose a a1 a2 a3 a4 using fun n =>
    cutting_off W E.cont (pos n) hCχ hC (hχ n) hα hcl (b1 n) (b2 n)
  refine ⟨a, fun n => 2 * s n, fun n => ⟨a1 n, a2 n, a3 n⟩, ?_⟩
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 + C * Cχ)) (tail_zero E.cont hα slim)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) a4

/-- **the end of both proofs**: `α` is the limit of closed forms with compact support, and `± *α` is exact.
Then `‖α‖² = lim ∫ α_s ∧ (*α)‾ = 0`. -/
theorem end_of_proof {Deg : ℕ → Submodule 𝕜 F} {n : ℕ} (H : HodgeStar W Deg n) (E : Exhaustion W ρ)
    {α v : X → F} (hα : MemLp α 2 μ) (hv : MemLp v 2 μ) (hex : ExactOn W univ v) {c₁ c₂ : 𝕜}
    (h1 : ∀ᵐ x ∂μ, α x = c₂ • H.st (v x)) (h2 : ∀ᵐ x ∂μ, H.st (H.st (v x)) = c₁ • v x)
    {a : ℕ → X → F} {R : ℕ → ℝ} (ha : ∀ n, W.IsD univ (a n) 0 ∧ MemLp (a n) 2 μ ∧
      ∀ x, a n x ≠ 0 → ρ x ≤ R n) (hlim : Tendsto (fun n => N2 μ univ (α - a n)) atTop (𝓝 0)) :
    α =ᵐ[μ] 0 := by
  have h3 := tendsto_pair (𝕜 := 𝕜) hα hα (fun n => (ha n).2.1) hlim
  refine ae_zero_of_inner_self (𝕜 := 𝕜) hα (tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => ?_))
  obtain ⟨a1, a2, a3⟩ := ha n
  have h4 := stokes H E a2 a1 a3 hv hex
  have h5 : ∫ x, ⟪α x, a n x⟫_𝕜 ∂μ
      = ∫ x, starRingEnd 𝕜 (c₁ * c₂) * starRingEnd 𝕜 ⟪H.st (a n x), v x⟫_𝕜 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x h6 h7
    rw [h6, inner_smul_left, ← H.st.inner_map_map (H.st (v x)) (a n x), h7, inner_smul_left,
      inner_conj_symm, map_mul]
    ring
  rw [h5, integral_const_mul, integral_conj, h4, map_zero, mul_zero]

end exhaustion

end LeanCore
