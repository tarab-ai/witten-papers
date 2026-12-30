/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.Junction.Circle

/-!
# Three walls that meet: the four-fold near its singular orbit

Context: pure mathematics (tangent cones of calibrated submanifolds of dimension 4). Paper:
`papers/junction/junction.tex`, Theorem 1.2 (a), (b) (label `t:main`) and its proof.

Let `g (t, x)` be a slice which approaches `μ e^t X_C` for `t → -∞`, relatively to its size, and
whose distance from `c₀` is at least `c μ e^t`.

* `isClosed_swept`: the four-fold with `c₀` is closed.
* `isTangentCone_swept`: at the point of `c₀` with `Im s = σ` its tangent cone is the image of
  `C_HL × ℝ` under the circle action with the angle `σ`.
* `tendsToBlow`, `TendsToBlow.of_close`: the magnified four-folds converge in `C¹`.
* `isOnceNearCore`: near `c₀` the four-fold is parametrised once, up to the identifications.
-/

open Set Filter
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### The four-fold near the core -/

/-- The slices of `g` approach `μ e^t X_C`, relatively to their size. -/
def TendsToCone (g : ℝ × E2 → X8) (μ : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ t in atBot, ∀ x,
    ‖g (t, x) - slice ((μ * Real.exp t) • linkHL x)‖ ≤ δ * (μ * Real.exp t)

section Near
variable {g : ℝ × E2 → X8} (hG : ∀ t, IsEquivariantX fun x => g (t, x)) {μ c : ℝ} (hμ : 0 < μ)
  (hc : 0 < c) (hdist : ∀ p, c * (μ * Real.exp p.1) ≤ coreDist (g p)) (hlim : TendsToCone g μ)

include hG in
theorem sweep_cell (t : ℝ) (x : E2) (α : ℝ) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
    sweep g ((t, x), α) = sweep g ((t, s • latT 0 + s' • latT 1), α) := by
  obtain ⟨m, s, hs, s', hs', h⟩ := exists_cell x
  refine ⟨s, hs, s', hs', ?_⟩
  rw [← h]
  exact (periodic_lattice (f := fun x => sweep g ((t, x), α))
    (fun k x => sweep_periodic hG t x α k) m x).symm

include hμ hlim in
/-- Near the core `|g|` is about `μ e^t`, and so is the distance from the core. -/
theorem eventually_bounds {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in atBot, ∀ x,
    ‖g (t, x)‖ ≤ (1 + δ) * (μ * Real.exp t) ∧ coreDist (g (t, x)) ≤ (1 + δ) * (μ * Real.exp t) ∧
      (1 - δ) * (μ * Real.exp t) ≤ coreDist (g (t, x)) ∧
      |(g (t, x) 3).im| ≤ δ * (μ * Real.exp t) := by
  filter_upwards [hlim δ hδ] with t ht x
  have h1 := ht x
  have hr : 0 < μ * Real.exp t := mul_pos hμ (Real.exp_pos t)
  have h2 : ‖(μ * Real.exp t) • linkHL x‖ = μ * Real.exp t := by
    rw [norm_smul, norm_linkHL, mul_one, Real.norm_of_nonneg hr.le]
  have h3 := abs_le.1 (abs_coreDist_sub_le (g (t, x)) (slice ((μ * Real.exp t) • linkHL x)))
  rw [coreDist_slice, h2] at h3
  have h4 := norm_sub_norm_le (g (t, x)) (slice ((μ * Real.exp t) • linkHL x))
  rw [norm_slice, h2] at h4
  have h5 : |(g (t, x) 3).im| ≤ ‖g (t, x) - slice ((μ * Real.exp t) • linkHL x)‖ := by
    have h6 := (Complex.abs_im_le_norm _).trans
      (PiLp.norm_apply_le (g (t, x) - slice ((μ * Real.exp t) • linkHL x)) 3)
    rwa [PiLp.sub_apply, slice_three, Complex.sub_im, Complex.ofReal_im, sub_zero] at h6
  refine ⟨by linarith, by linarith, by linarith, h5.trans h1⟩

include hG hμ hc hdist hlim in
theorem isClosed_swept (hgc : Continuous g) : IsClosed (swept g) := by
  rw [swept_eq hG]
  have hF : Continuous (sweep g) := by
    have h1 : sweep g = fun p => rot4 p.2 (g p.1) + p.2 • ax := funext fun p => circ4_eq _ _
    rw [h1]
    exact ((contDiff_rot4 (m := 0)).continuous.comp continuous_snd).clm_apply
      (hgc.comp continuous_fst) |>.add (continuous_snd.smul continuous_const)
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  simp only [mem_compl_iff, mem_union, not_or] at hz
  obtain ⟨hz, hz0⟩ := hz
  have hd : 0 < coreDist z :=
    (coreDist_nonneg z).lt_of_ne fun h => hz0 (coreDist_eq_zero.1 h.symm)
  set d := coreDist z / 2 with hd'
  have hpos : 0 < d := half_pos hd
  -- the parameters of points near `z` are in a compact set
  have hsm : Tendsto (fun t => (1 + 1) * (μ * Real.exp t)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.const_mul μ).const_mul (1 + 1)
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((eventually_bounds hμ hlim one_pos).and
    (hsm.eventually_lt_const hpos))
  obtain ⟨M, hM⟩ := exists_bound hgc (fun t k x => (hG t).periodic k x) T
    (Real.log (3 * d / (c * μ)))
  let K := sweep g '' ((Icc T (Real.log (3 * d / (c * μ))) ×ˢ
    ((fun q : ℝ × ℝ => q.1 • latT 0 + q.2 • latT 1) '' (Icc 0 1 ×ˢ Icc 0 1))) ×ˢ
      Icc (-(‖z‖ + d + M)) (‖z‖ + d + M))
  have hK : IsClosed K :=
    (((isCompact_Icc.prod isCompact_cell).prod isCompact_Icc).image hF).isClosed
  have hzK : z ∉ K := fun ⟨p, _, hp⟩ => hz ⟨p, hp⟩
  filter_upwards [Metric.ball_mem_nhds z hpos, hK.isOpen_compl.mem_nhds hzK] with w hw hwK
  have h1 := mem_ball_iff_norm.1 hw
  have h2 := abs_le.1 (abs_coreDist_sub_le w z)
  have h3 : ‖w‖ ≤ ‖z‖ + d := by linarith [norm_sub_norm_le w z]
  simp only [mem_compl_iff, mem_union, not_or]
  refine ⟨?_, fun h4 => by rw [← coreDist_eq_zero] at h4; linarith⟩
  rintro ⟨⟨⟨t, x⟩, α⟩, hp⟩
  refine hwK ?_
  obtain ⟨s, hs, s', hs', h4⟩ := sweep_cell hG t x α
  have h5 : coreDist w = coreDist (g (t, x)) := by rw [← hp, sweep, coreDist_circ4]
  have h6 : t ≤ Real.log (3 * d / (c * μ)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    have := hdist (t, x)
    simp only at this
    linarith
  have h7 : T ≤ t := by
    by_contra! h8
    obtain ⟨h9, h10⟩ := hT t h8.le
    linarith [(h9 x).2.1]
  have h8 : |α| ≤ ‖z‖ + d + M := by
    have h9 : α = (w 3).im - (g (t, x) 3).im := by
      rw [← hp]
      simp [sweep, circ4]
    have h10 := (Complex.abs_im_le_norm _).trans (PiLp.norm_apply_le w 3)
    have h11 := (Complex.abs_im_le_norm _).trans (PiLp.norm_apply_le (g (t, x)) 3)
    rw [h9]
    exact (abs_sub _ _).trans (by linarith [hM t ⟨h7, h6⟩ x])
  exact ⟨_, ⟨⟨⟨h7, h6⟩, (s, s'), ⟨hs, hs'⟩, rfl⟩, abs_le.1 h8⟩, h4.symm.trans hp⟩

include hlim in
/-- A limit of points of the four-fold, magnified by `r⁻¹` with `r → 0`, is in the cone. -/
theorem eq_of_tendsto_sweep {r t α : ℕ → ℝ} {X : ℕ → E2} {v : ℕ → X8} {w : X8} {x : E2} {lam : ℝ}
    (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) (hw : Tendsto v atTop (𝓝 w))
    (ht : Tendsto t atTop atBot) (hX : Tendsto X atTop (𝓝 x))
    (hla : Tendsto (fun i => (r i)⁻¹ * (μ * Real.exp (t i))) atTop (𝓝 lam))
    (h : ∀ i, r i • v i = sweep g ((t i, X i), α i)) :
    w = slice (lam • linkHL x) + (w 3).im • ax := by
  -- the slices, in units of `r`
  have hsl : Tendsto (fun i => (r i)⁻¹ • g (t i, X i)) atTop (𝓝 (slice (lam • linkHL x))) := by
    have h3 : Tendsto (fun i => (r i)⁻¹ • (g (t i, X i) -
        slice ((μ * Real.exp (t i)) • linkHL (X i)))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun δ hδ => ?_
      filter_upwards [ht.eventually (hlim (δ / (|lam| + 1)) (by positivity)),
        hla.eventually_lt_const (lt_of_le_of_lt (le_abs_self lam) (lt_add_one _))] with i hi hi'
      have h4 := inv_pos.2 (hr i)
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg h4.le]
      calc _ ≤ (r i)⁻¹ * (δ / (|lam| + 1) * (μ * Real.exp (t i))) :=
            mul_le_mul_of_nonneg_left (hi _) h4.le
        _ = δ / (|lam| + 1) * ((r i)⁻¹ * (μ * Real.exp (t i))) := by ring
        _ < δ / (|lam| + 1) * (|lam| + 1) := mul_lt_mul_of_pos_left hi' (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    have h4 := h3.add ((continuous_slice.tendsto _).comp
      (hla.smul ((continuous_linkHL.tendsto _).comp hX)))
    rw [zero_add] at h4
    refine h4.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [smul_sub, mul_smul (r i)⁻¹ (μ * Real.exp (t i)), slice_smul (r i)⁻¹, sub_add_cancel]
  -- the angles, in units of `r`
  have hal (i : ℕ) : (r i)⁻¹ * α i = (v i 3).im - (((r i)⁻¹ • g (t i, X i)) 3).im := by
    have h3 := congrArg (fun q : X8 => (q 3).im) (h i)
    have h4 : (sweep g ((t i, X i), α i) 3).im = (g (t i, X i) 3).im + α i := by
      simp [sweep, circ4]
    have h5 := (hr i).ne'
    simp only [PiLp.smul_apply, Complex.smul_im, smul_eq_mul] at h3 ⊢
    rw [h4] at h3
    field_simp
    linarith
  have hal' : Tendsto (fun i => (r i)⁻¹ * α i) atTop (𝓝 (w 3).im) := by
    have hc3 : Continuous fun q : X8 => (q 3).im := by fun_prop
    have h3 := ((hc3.tendsto _).comp hw).sub ((hc3.tendsto _).comp hsl)
    rw [slice_three, Complex.ofReal_im, sub_zero] at h3
    exact h3.congr fun i => (hal i).symm
  have hal0 : Tendsto α atTop (𝓝 0) := by
    have h3 := hr0.mul hal'
    rw [zero_mul] at h3
    exact h3.congr fun i => mul_inv_cancel_left₀ (hr i).ne' _
  have h3 : Tendsto (fun i => rot4 (α i) ((r i)⁻¹ • g (t i, X i))) atTop
      (𝓝 (rot4 0 (slice (lam • linkHL x)))) := by
    have h4 : Tendsto (fun i => rot4 (α i)) atTop (𝓝 (rot4 0)) :=
      ((contDiff_rot4 (m := 0)).continuous.tendsto 0).comp hal0
    exact (isBoundedBilinearMap_apply.continuous.tendsto (rot4 0, _)).comp (h4.prodMk_nhds hsl)
  rw [rot4_zero] at h3
  refine tendsto_nhds_unique hw ((h3.add (hal'.smul_const ax)).congr fun i => ?_)
  have h4 : v i = (r i)⁻¹ • sweep g ((t i, X i), α i) := by rw [← h, inv_smul_smul₀ (hr i).ne']
  have h6 : sweep g ((t i, X i), α i) = rot4 (α i) (g (t i, X i)) + α i • ax := circ4_eq _ _
  rw [h4, h6, smul_add, map_smul, mul_smul]

include hμ hlim in
/-- Every point of the cone is a limit of points of the four-fold, magnified. -/
theorem eventually_exists_near {w : X8} (hw : w ∈ coneR) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ v, 0 + r • v ∈ range (sweep g) ∪ core₀ ∧ ‖v - w‖ < δ := by
  obtain ⟨s, hs, x, σ, rfl⟩ := mem_coneR.1 hw
  rcases hs.eq_or_lt with rfl | hs
  · refine .of_forall fun r => ⟨σ • ax, .inr (mem_core₀.2 ⟨r * σ, ?_⟩), ?_⟩
    · rw [zero_add, mul_smul]
    · rwa [zero_smul, ← sliceL_apply, map_zero, zero_add, sub_self, norm_zero]
  · have h1 : Tendsto (fun r => Real.log (r * s / μ)) (𝓝[>] 0) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 : Tendsto (fun r : ℝ => r * s / μ) (𝓝[>] 0) (𝓝 (0 * s / μ)) :=
          (((continuous_mul_const s).div_const μ).tendsto 0).mono_left nhdsWithin_le_nhds
        rwa [zero_mul, zero_div] at h2
      · filter_upwards [self_mem_nhdsWithin] with r hr using div_pos (mul_pos hr hs) hμ
    have h2 : Tendsto (fun r : ℝ => |r * σ| * s) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun r : ℝ => |r * σ| * s := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h4
    filter_upwards [h1.eventually (hlim (δ / 2 / s) (by positivity)), self_mem_nhdsWithin,
      h2.eventually_lt_const (half_pos hδ)] with r h3 hr h5
    have hr : 0 < r := hr
    have h4 : μ * Real.exp (Real.log (r * s / μ)) = r * s := by
      rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hμ.ne']
    refine ⟨r⁻¹ • rot4 (r * σ) (g (Real.log (r * s / μ), x)) + σ • ax,
      .inl ⟨((Real.log (r * s / μ), x), r * σ), ?_⟩, ?_⟩
    · rw [zero_add, smul_add, smul_inv_smul₀ hr.ne', sweep, circ4_eq, mul_smul]
    · have h6 := h3 x
      rw [h4] at h6
      have h7 := norm_rot4_sub_le (r * σ) (slice (s • linkHL x))
      rw [norm_slice, norm_smul, norm_linkHL, mul_one, Real.norm_of_nonneg hs.le] at h7
      have h8 : r⁻¹ • rot4 (r * σ) (g (Real.log (r * s / μ), x)) + σ • ax -
          (slice (s • linkHL x) + σ • ax) =
          r⁻¹ • rot4 (r * σ) (g (Real.log (r * s / μ), x) - slice ((r * s) • linkHL x)) +
            (rot4 (r * σ) (slice (s • linkHL x)) - slice (s • linkHL x)) := by
        rw [map_sub, smul_sub, mul_smul, slice_smul r, map_smul, inv_smul_smul₀ hr.ne']
        abel
      rw [h8]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_rot4, Real.norm_of_nonneg (inv_pos.2 hr).le]
      have h9 : r⁻¹ * ‖g (Real.log (r * s / μ), x) - slice ((r * s) • linkHL x)‖ ≤ δ / 2 := by
        rw [inv_mul_le_iff₀ hr]
        refine h6.trans (le_of_eq ?_)
        field_simp
      linarith

include hG hμ hc hdist hlim in
/-- The tangent cone at the point `0` of the core. -/
theorem isTangentCone_zero : IsTangentCone (swept g) 0 coneR := by
  rw [swept_eq hG]
  refine ⟨fun r v w hr hr0 hv hw => ?_, ?_⟩
  · by_cases hw0 : coreDist w = 0
    · obtain ⟨σ, rfl⟩ := mem_core₀.1 (coreDist_eq_zero.1 hw0)
      exact mem_coneR.2 ⟨0, le_rfl, 0, σ, by rw [zero_smul, ← sliceL_apply, map_zero, zero_add]⟩
    -- the parameters of the points
    have hwd := (continuous_coreDist.tendsto w).comp hw
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hwd.eventually_ne hw0)
    obtain ⟨M, hM⟩ := hwd.bddAbove_range
    have h2 (i : ℕ) : ∃ t s s' α : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ s' ∈ Icc (0 : ℝ) 1 ∧
        r (i + n) • v (i + n) = sweep g ((t, s • latT 0 + s' • latT 1), α) := by
      have h3 := hv (i + n)
      rw [zero_add] at h3
      rcases h3 with ⟨⟨⟨t, x⟩, α⟩, hp⟩ | h3
      · obtain ⟨s, hs, s', hs', h4⟩ := sweep_cell hG t x α
        exact ⟨t, s, s', α, hs, hs', hp.symm.trans h4⟩
      · rw [← coreDist_eq_zero, coreDist_smul (hr _).le] at h3
        exact absurd h3 (mul_ne_zero (hr _).ne' (hn _ (Nat.le_add_left _ _)))
    choose t s s' α hs hs' ht using h2
    let X (i : ℕ) : E2 := s i • latT 0 + s' i • latT 1
    have hr0' := hr0.comp (tendsto_add_atTop_nat n)
    have hw' := hw.comp (tendsto_add_atTop_nat n)
    -- the size `μ e^t` of the points, in units of `r`
    have hdi (i : ℕ) : c * (μ * Real.exp (t i)) ≤ r (i + n) * coreDist (v (i + n)) := by
      rw [← coreDist_smul (hr _).le, ht, sweep, coreDist_circ4]
      exact hdist (t i, _)
    have hlam (i : ℕ) : (r (i + n))⁻¹ * (μ * Real.exp (t i)) ∈ Icc 0 (M / c) := by
      have h3 := hr (i + n)
      refine ⟨by positivity, ?_⟩
      rw [le_div_iff₀ hc, mul_assoc, inv_mul_le_iff₀ h3]
      have h4 : coreDist (v (i + n)) ≤ M := hM (mem_range_self (i + n))
      nlinarith [hdi i, mul_le_mul_of_nonneg_left h4 h3.le]
    have htb : Tendsto t atTop atBot := by
      have h3 : Tendsto (fun i => Real.exp (t i)) atTop (𝓝 0) := by
        have h4 := (hr0'.mul (hwd.comp (tendsto_add_atTop_nat n))).div_const (c * μ)
        rw [zero_mul, zero_div] at h4
        refine squeeze_zero (fun i => (Real.exp_pos _).le) (fun i => ?_) h4
        rw [le_div_iff₀ (by positivity)]
        have := hdi i
        simp only [Function.comp_apply]
        linarith
      exact Real.tendsto_exp_comp_nhds_zero.1 h3
    -- a subsequence on which the parameters converge
    obtain ⟨⟨⟨a, a'⟩, lam⟩, hmem, φ, hφ, hlimφ⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).tendsto_subseq
      fun i => (⟨⟨hs i, hs' i⟩, hlam i⟩ : ((s i, s' i), (r (i + n))⁻¹ * (μ * Real.exp (t i))) ∈
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc 0 (M / c))
    have hxc : Continuous fun q : ℝ × ℝ => q.1 • latT 0 + q.2 • latT 1 := by fun_prop
    have hx : Tendsto (fun i => X (φ i)) atTop (𝓝 (a • latT 0 + a' • latT 1)) :=
      (hxc.tendsto (a, a')).comp ((continuous_fst.tendsto _).comp hlimφ)
    have hla : Tendsto (fun i => (r (φ i + n))⁻¹ * (μ * Real.exp (t (φ i)))) atTop (𝓝 lam) :=
      (continuous_snd.tendsto _).comp hlimφ
    exact mem_coneR.2 ⟨lam, hmem.2.1, a • latT 0 + a' • latT 1, (w 3).im,
      eq_of_tendsto_sweep hlim (fun i => hr (φ i + n)) (hr0'.comp hφ.tendsto_atTop)
        (hw'.comp hφ.tendsto_atTop) (htb.comp hφ.tendsto_atTop) hx hla fun i => ht (φ i)⟩
  · exact fun w hw δ hδ => eventually_exists_near hμ hlim hw hδ

include hG hμ hc hdist hlim in
/-- The tangent cone at any point of the core. -/
theorem isTangentCone_swept (σ : ℝ) : IsTangentCone (swept g) (σ • ax) (circ4 σ '' coneR) := by
  obtain ⟨h1, h2⟩ := isTangentCone_zero hG hμ hc hdist hlim
  have hR (β s : ℝ) (q : X8) : circ4 β (s • ax + q) = rot4 β q + (β + s) • ax := by
    rw [add_comm, circ4_add_smul, circ4_eq, add_assoc, ← add_smul]
  have hS (β : ℝ) {q : X8} (hq : q ∈ swept g) : circ4 β q ∈ swept g := by
    rw [← circ4_image hG β]
    exact mem_image_of_mem _ hq
  have hC {q : X8} (hq : q ∈ coneR) (s : ℝ) : q + s • ax ∈ coneR := by
    obtain ⟨r, hr, x, s', rfl⟩ := mem_coneR.1 hq
    exact mem_coneR.2 ⟨r, hr, x, s' + s, by rw [add_assoc, ← add_smul]⟩
  refine ⟨fun r v w hr hr0 hv hw => ?_, ?_⟩
  · have h3 : rot4 (-σ) w ∈ coneR := by
      refine h1 r (fun i => rot4 (-σ) (v i)) _ hr hr0 (fun i => ?_)
        (((rot4 (-σ)).continuous.tendsto _).comp hw)
      have h4 := hS (-σ) (hv i)
      rwa [hR, neg_add_cancel, zero_smul, add_zero, map_smul, ← zero_add (r i • _)] at h4
    refine ⟨rot4 (-σ) w + (-σ) • ax, hC h3 _, ?_⟩
    rw [circ4_add_smul, circ4_eq, rot4_rot4, add_neg_cancel, rot4_zero, add_assoc, ← add_smul,
      add_neg_cancel, zero_smul, add_zero]
  · rintro _ ⟨w, hw, rfl⟩ δ hδ
    filter_upwards [h2 _ (hC hw σ) δ hδ] with r ⟨v, hv, hvw⟩
    refine ⟨rot4 σ v, ?_, ?_⟩
    · have h4 := hS σ hv
      rwa [zero_add, circ4_eq, map_smul, add_comm] at h4
    · have h5 : circ4 σ w = rot4 σ (w + σ • ax) := by
        rw [circ4_eq, map_add, map_smul, rot4_ax]
      rwa [h5, ← map_sub, norm_rot4]

end Near

/-! ### The magnified four-fold -/

/-- The four-fold near the core, magnified by `r⁻¹`, `r = μ e^t`. -/
noncomputable def blow (g : ℝ × E2 → X8) (μ t : ℝ) (z : (ℝ × E2) × ℝ) : X8 :=
  (μ * Real.exp t)⁻¹ • sweep g ((t + z.1.1, z.1.2), μ * Real.exp t * z.2)

/-- The limit of the magnified four-folds, a parametrisation of `C_HL × ℝ`. -/
noncomputable def blow₀ (z : (ℝ × E2) × ℝ) : X8 :=
  sliceL (expMul (fun p => linkHL p.2) z.1) + z.2 • ax

/-- The slab on which the maps are compared. -/
def slab : Set ((ℝ × E2) × ℝ) := (Icc (-2) 2 ×ˢ univ) ×ˢ Icc (-2) 2

/-- The magnified maps converge in `C¹` on the slab. -/
def TendsToBlow (g : ℝ × E2 → X8) (μ : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ t in atBot, ∀ z ∈ slab,
    ‖blow g μ t z - blow₀ z‖ ≤ δ ∧ ‖fderiv ℝ (blow g μ t) z - fderiv ℝ blow₀ z‖ ≤ δ

theorem contDiff_cone : ContDiff ℝ 1 (expMul fun p : ℝ × E2 => linkHL p.2) :=
  contDiff_expMul (m := 1) ((contDiff_linkHL (m := 1)).comp contDiff_snd)

theorem contDiff_blow₀ : ContDiff ℝ 1 blow₀ :=
  (sliceL.contDiff.comp (contDiff_cone.comp contDiff_fst)).add (contDiff_snd.smul contDiff_const)

theorem fderiv_blow₀ (z w : (ℝ × E2) × ℝ) : fderiv ℝ blow₀ z w =
    sliceL (fderiv ℝ (expMul fun p => linkHL p.2) z.1 w.1) + w.2 • ax := by
  have h1 : HasFDerivAt (fun z : (ℝ × E2) × ℝ => expMul (fun p => linkHL p.2) z.1) _ z :=
    ((contDiff_cone.differentiable one_ne_zero) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt blow₀ _ z :=
    (sliceL.toContinuousLinearMap.hasFDerivAt.comp z h1).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).smul_const ax)
  rw [h2.fderiv]
  rfl

theorem injective_fderiv_blow₀ (z : (ℝ × E2) × ℝ) : Function.Injective (fderiv ℝ blow₀ z) := by
  intro w w' h
  rw [fderiv_blow₀, fderiv_blow₀] at h
  obtain ⟨h1, h2⟩ := sliceL_add_inj h
  exact Prod.ext (linearIndependent_cone z.1 h1) h2

/-- The derivatives of the cone are bounded on the slab. -/
theorem exists_bound_cone : ∃ B, 0 ≤ B ∧ ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ (univ : Set E2),
    ‖expMul (fun p => linkHL p.2) z‖ ≤ B ∧ ‖fderiv ℝ (expMul fun p => linkHL p.2) z‖ ≤ B := by
  have hper (t : ℝ) (k : Fin 2) (x : E2) : expMul (fun p => linkHL p.2) (t, x + latT k) =
      expMul (fun p => linkHL p.2) (t, x) := by
    rw [expMul, expMul, isEquivariant_linkHL.periodic]
  obtain ⟨B, hB⟩ := exists_bound (contDiff_cone.continuous_fderiv one_ne_zero) (fun t k x => by
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := expMul fun p : ℝ × E2 => linkHL p.2)
      (x := (t, x)) ((0 : ℝ), latT k)
    have h2 : (fun p : ℝ × E2 => expMul (fun p => linkHL p.2) (p + ((0 : ℝ), latT k))) =
        expMul fun p => linkHL p.2 := funext fun p => by
      have h3 := hper p.1 k p.2
      rwa [show (p.1, p.2 + latT k) = p + ((0 : ℝ), latT k) by ext <;> simp] at h3
    rw [h2] at h1
    rw [h1, Prod.mk_add_mk, add_zero]) (-2) 2
  refine ⟨max (Real.exp 2) B, (Real.exp_pos 2).le.trans (le_max_left _ _), fun z hz =>
    ⟨le_max_of_le_left ?_, (hB z.1 hz.1 z.2).trans (le_max_right _ _)⟩⟩
  rw [norm_expMul, norm_linkHL, mul_one]
  exact Real.exp_le_exp.2 hz.1.2

theorem contDiff_blow {g : ℝ × E2 → X8} (hg : ContDiff ℝ 1 g) (μ t : ℝ) :
    ContDiff ℝ 1 (blow g μ t) :=
  ((contDiff_sweep (m := 1) hg).comp (by fun_prop)).const_smul _

theorem fderiv_blow {g : ℝ × E2 → X8} (hg : ContDiff ℝ 1 g) (μ t : ℝ) (z w : (ℝ × E2) × ℝ) :
    fderiv ℝ (blow g μ t) z w = (μ * Real.exp t)⁻¹ • fderiv ℝ (sweep g)
      ((t + z.1.1, z.1.2), μ * Real.exp t * z.2) (w.1, μ * Real.exp t * w.2) := by
  have h1 : HasFDerivAt (fun z : (ℝ × E2) × ℝ => ((t + z.1.1, z.1.2), μ * Real.exp t * z.2))
      ((ContinuousLinearMap.fst ℝ (ℝ × E2) ℝ).prod
        ((μ * Real.exp t) • ContinuousLinearMap.snd ℝ (ℝ × E2) ℝ)) z := by
    have h2 : HasFDerivAt (fun z : (ℝ × E2) × ℝ => (t + z.1.1, z.1.2)) _ z :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fst.const_add t).prodMk
        (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).snd
    exact h2.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul (μ * Real.exp t))
  have h3 : HasFDerivAt (blow g μ t) _ z :=
    (((contDiff_sweep (m := 1) hg).differentiable one_ne_zero _).hasFDerivAt.comp z
      h1).const_smul (μ * Real.exp t)⁻¹
  rw [h3.fderiv]
  rfl

/-- The magnified maps of a slice which is a cone near the core converge. -/
theorem tendsToBlow {y : ℝ × E2 → E7} (hy : ContDiff ℝ 1 y) (hminus : TendsToLink y atBot linkHL)
    {μ t₁ : ℝ} (hμ : 0 < μ) {f : ℝ × E2 → X8}
    (hfN : ∀ p, p.1 ≤ t₁ → f p = slice ((μ * Real.exp p.1) • y p)) : TendsToBlow f μ := by
  intro δ hδ
  obtain ⟨B, hB0, hB⟩ := exists_bound_cone
  have hr0 : Tendsto (fun t => μ * Real.exp t * (3 * (B + 1))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.const_mul μ).mul_const (3 * (B + 1))
  have hm : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
  filter_upwards [eventually_near_cone hy hminus hm, eventually_lt_atBot (t₁ - 2),
    hr0.eventually_lt_const (half_pos hδ)] with t ht htt hrt z hz
  obtain ⟨h1, h2⟩ := ht z.1 hz.1
  obtain ⟨h3, h4⟩ := hB z.1 hz.1
  have hr : 0 < μ * Real.exp t := mul_pos hμ (Real.exp_pos t)
  set r := μ * Real.exp t with hrdef
  set H : ℝ × E2 → E7 := expMul fun q => y (t + q.1, q.2) with hH
  have hHd : HasFDerivAt H (fderiv ℝ H z.1) z.1 :=
    ((contDiff_expMul (m := 1) (hy.comp (by fun_prop))).differentiable one_ne_zero _).hasFDerivAt
  have hz2 : |z.2| ≤ 2 := abs_le.2 hz.2
  have hHn : ‖H z.1‖ ≤ B + 1 := by
    linarith [norm_sub_norm_le (H z.1) (expMul (fun p => linkHL p.2) z.1), min_le_left 1 (δ / 2)]
  -- the magnified map in terms of `y`
  have hev : blow f μ t =ᶠ[𝓝 z] fun z => rot4 (r * z.2) (sliceL (H z.1)) + z.2 • ax := by
    have h5 : ∀ᶠ z' : (ℝ × E2) × ℝ in 𝓝 z, z'.1.1 < t₁ - t :=
      (continuous_fst.comp continuous_fst).continuousAt.eventually_lt_const (by
        have := hz.1.1.2; simp only [Function.comp_apply]; linarith)
    filter_upwards [h5] with z' hz'
    rw [blow, sweep, hfN _ (by simp only; linarith), circ4_eq, smul_add, smul_smul r⁻¹,
      inv_mul_cancel_left₀ hr.ne', Real.exp_add, ← mul_assoc, ← hrdef, mul_smul, slice_smul,
      map_smul, inv_smul_smul₀ hr.ne']
    rfl
  have hsub : rot4 (r * z.2) (sliceL (H z.1)) - sliceL (expMul (fun p => linkHL p.2) z.1) =
      (rot4 (r * z.2) (sliceL (H z.1)) - sliceL (H z.1)) +
        sliceL (H z.1 - expMul (fun p => linkHL p.2) z.1) := by
    rw [map_sub]; abel
  have hrz : |r * z.2| ≤ 2 * r := by
    rw [abs_mul, abs_of_pos hr]; nlinarith
  constructor
  · rw [hev.eq_of_nhds, blow₀, add_sub_add_right_eq_sub, hsub]
    refine (norm_add_le _ _).trans ?_
    rw [sliceL.norm_map]
    have h6 := norm_rot4_sub_le (r * z.2) (sliceL (H z.1))
    rw [sliceL.norm_map] at h6
    have h7 : |r * z.2| * ‖H z.1‖ ≤ 2 * r * (B + 1) :=
      mul_le_mul hrz hHn (norm_nonneg _) (by positivity)
    have h8 : 0 ≤ r * (B + 1) := by positivity
    linarith [min_le_right 1 (δ / 2)]
  · refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun w => ?_
    have hR := HasFDerivAt.comp (g := rot4) (f := fun z : (ℝ × E2) × ℝ => r * z.2) z
      (hasDerivAt_rot4 (r * z.2)).hasFDerivAt ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul r)
    have hD : HasFDerivAt
        (fun z : (ℝ × E2) × ℝ => rot4 (r * z.2) (sliceL (H z.1)) + z.2 • ax) _ z :=
      (hR.clm_apply
          (sliceL.toContinuousLinearMap.hasFDerivAt.comp z (hHd.comp z hasFDerivAt_fst))).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).smul_const ax)
    have h5 : fderiv ℝ (blow f μ t) z w = rot4 (r * z.2) (sliceL (fderiv ℝ H z.1 w.1)) +
        (r * w.2) • rot4' (r * z.2) (sliceL (H z.1)) + w.2 • ax := by
      rw [hev.fderiv_eq, hD.fderiv]
      rfl
    have h6 : ‖fderiv ℝ H z.1 w.1 - fderiv ℝ (expMul fun p => linkHL p.2) z.1 w.1‖ ≤
        δ / 2 * ‖w‖ := by
      rw [← _root_.sub_apply]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h2.trans (min_le_right _ _))
        (norm_fst_le w) (norm_nonneg _) (by positivity)))
    have h7 : ‖fderiv ℝ H z.1 w.1‖ ≤ (B + 1) * ‖w‖ := by
      have h8 : ‖fderiv ℝ H z.1‖ ≤ B + 1 := by
        linarith [norm_sub_norm_le (fderiv ℝ H z.1) (fderiv ℝ (expMul fun p => linkHL p.2) z.1),
          min_le_left 1 (δ / 2)]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h8 (norm_fst_le w)
        (norm_nonneg _) (by positivity))
    have h8 : fderiv ℝ (blow f μ t) z w - fderiv ℝ blow₀ z w =
        (rot4 (r * z.2) (sliceL (fderiv ℝ H z.1 w.1)) - sliceL (fderiv ℝ H z.1 w.1)) +
        sliceL (fderiv ℝ H z.1 w.1 - fderiv ℝ (expMul fun p => linkHL p.2) z.1 w.1) +
        (r * w.2) • rot4' (r * z.2) (sliceL (H z.1)) := by
      rw [h5, fderiv_blow₀, map_sub]; abel
    rw [_root_.sub_apply, h8]
    refine (norm_add₃_le).trans ?_
    have h9 := norm_rot4_sub_le (r * z.2) (sliceL (fderiv ℝ H z.1 w.1))
    have h10 := norm_rot4'_le (r * z.2) (sliceL (H z.1))
    rw [sliceL.norm_map] at h9 h10 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    have h11 : |r * z.2| * ‖fderiv ℝ H z.1 w.1‖ ≤ 2 * r * ((B + 1) * ‖w‖) :=
      mul_le_mul hrz h7 (norm_nonneg _) (by positivity)
    have h12 : r * |w.2| * ‖rot4' (r * z.2) (sliceL (H z.1))‖ ≤ r * ‖w‖ * (B + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_snd_le w) hr.le) (h10.trans hHn)
        (norm_nonneg _) (by positivity)
    have h13 := mul_le_mul_of_nonneg_right hrt.le (norm_nonneg w)
    linarith

/-- Convergence is not changed by a correction which is small near the core. -/
theorem TendsToBlow.of_close {f g : ℝ × E2 → X8} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {μ : ℝ} (hμ : 0 < μ) {k : ℝ → ℝ} (hk : Tendsto k atBot (𝓝 0))
    (hfg : ∀ p, ‖g p - f p‖ ≤ k p.1 * (μ * Real.exp p.1))
    (hfg' : ∀ p α w, ‖fderiv ℝ (sweep g) (p, α) w - fderiv ℝ (sweep f) (p, α) w‖ ≤
      k p.1 * ‖fderiv ℝ (sweep f) (p, α) w‖) (h : TendsToBlow f μ) : TendsToBlow g μ := by
  intro δ hδ
  obtain ⟨B, hB0, hB⟩ := exists_bound_cone
  have hC : 0 < Real.exp 2 + B + 2 := by positivity
  have hη : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
  obtain ⟨T, hT⟩ := eventually_atBot.1
    (hk.eventually_lt_const (show 0 < δ / 2 / (Real.exp 2 + B + 2) by positivity))
  filter_upwards [h _ hη, eventually_le_atBot (T - 2)] with t ht htT z hz
  obtain ⟨h1, h2⟩ := ht z hz
  have hr : 0 < μ * Real.exp t := mul_pos hμ (Real.exp_pos t)
  have hkt := (hT (t + z.1.1) (by linarith [hz.1.1.2])).le
  have hC2 : δ / 2 / (Real.exp 2 + B + 2) * (Real.exp 2 + B + 2) = δ / 2 :=
    div_mul_cancel₀ _ hC.ne'
  have hq : 0 < δ / 2 / (Real.exp 2 + B + 2) := by positivity
  have he : Real.exp z.1.1 ≤ Real.exp 2 := Real.exp_le_exp.2 hz.1.1.2
  constructor
  · have h3 : ‖blow g μ t z - blow f μ t z‖ ≤ δ / 2 := by
      rw [blow, blow, ← smul_sub, sweep, sweep, circ4_eq, circ4_eq, add_sub_add_right_eq_sub,
        ← map_sub, norm_smul, norm_rot4, Real.norm_of_nonneg (inv_pos.2 hr).le,
        inv_mul_le_iff₀ hr]
      refine (hfg _).trans ?_
      simp only
      rw [Real.exp_add, ← mul_assoc μ]
      calc _ ≤ δ / 2 / (Real.exp 2 + B + 2) * (μ * Real.exp t * Real.exp 2) :=
            mul_le_mul hkt (mul_le_mul_of_nonneg_left he hr.le) (by positivity) hq.le
        _ = μ * Real.exp t * (δ / 2 / (Real.exp 2 + B + 2) * Real.exp 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hr.le
    have h4 := norm_sub_le_norm_sub_add_norm_sub (blow g μ t z) (blow f μ t z) (blow₀ z)
    linarith [min_le_right 1 (δ / 2)]
  · have hb : ‖fderiv ℝ (blow f μ t) z‖ ≤ B + 2 := by
      have h3 : ‖fderiv ℝ blow₀ z‖ ≤ B + 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        rw [fderiv_blow₀]
        refine (norm_add_le _ _).trans ?_
        rw [sliceL.norm_map, norm_smul, norm_ax, mul_one, add_mul, one_mul]
        exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hB z.1 hz.1).2
          (norm_fst_le w) (norm_nonneg _) hB0)) (norm_snd_le w)
      linarith [norm_sub_norm_le (fderiv ℝ (blow f μ t) z) (fderiv ℝ blow₀ z),
        min_le_left 1 (δ / 2)]
    have h3 : ‖fderiv ℝ (blow g μ t) z - fderiv ℝ (blow f μ t) z‖ ≤ δ / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hδ).le fun w => ?_
      have h4 := ContinuousLinearMap.le_of_opNorm_le _ hb w
      rw [_root_.sub_apply, fderiv_blow hg, fderiv_blow hf, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 hr).le, inv_mul_le_iff₀ hr]
      refine (hfg' _ _ _).trans ?_
      rw [fderiv_blow hf, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le,
        inv_mul_le_iff₀ hr] at h4
      calc _ ≤ δ / 2 / (Real.exp 2 + B + 2) * (μ * Real.exp t * ((B + 2) * ‖w‖)) :=
            mul_le_mul hkt h4 (norm_nonneg _) hq.le
        _ = μ * Real.exp t * ((δ / 2 / (Real.exp 2 + B + 2) * (B + 2)) * ‖w‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by nlinarith [Real.exp_pos 2]) (norm_nonneg _)) hr.le
    have h4 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (blow g μ t) z)
      (fderiv ℝ (blow f μ t) z) (fderiv ℝ blow₀ z)
    linarith [min_le_right 1 (δ / 2)]

/-! ### The four-fold runs once through the points near the core -/

/-- Near `c₀` the set is parametrised once by `(0, ∞) × (T² ×_{ℤ₃} S¹)`: two parameters with the
same point of `X` differ by the identifications only. -/
def IsOnceNearCore (F : (ℝ × E2) × ℝ → X8) : Prop :=
  ∃ ρ > 0, ∀ p p', (∃ q ∈ core₀, ‖F p - q‖ < ρ) → ∀ m : ℤ, F p = F p' + m • period → p.2 ≤ p'.2 →
    p.1.1 = p'.1.1 ∧ ∃ (j : ℕ) (k : Fin 2 → ℤ), p'.2 = p.2 + j * (2 * Real.pi / 3) ∧
      p.1.2 = rotT^[j] p'.1.2 + ∑ i, k i • latT i

theorem isOnceNearCore {g : ℝ × E2 → X8} (hgd : ContDiff ℝ 1 g)
    (hG : ∀ t, IsEquivariantX fun x => g (t, x)) {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hdist : ∀ p, c * (μ * Real.exp p.1) ≤ coreDist (g p)) (hlim : TendsToCone g μ)
    (hblow : TendsToBlow g μ) : IsOnceNearCore (sweep g) := by
  let Λ : AddSubgroup ((ℝ × E2) × ℝ) := AddMonoidHom.range
    ((AddMonoidHom.inl (ℝ × E2) ℝ).comp ((AddMonoidHom.inr ℝ E2).comp
      (∑ k, (zmultiplesHom E2 (latT k)).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) k))))
  have hΛ {l : (ℝ × E2) × ℝ} : l ∈ Λ ↔ ∃ m : Fin 2 → ℤ, l = ((0, ∑ k, m k • latT k), 0) := by
    simp [Λ, eq_comm]
  let K : Set ((ℝ × E2) × ℝ) := (Icc (-1) 1 ×ˢ ((fun q : ℝ × ℝ => q.1 • latT 0 + q.2 • latT 1) ''
    (Icc 0 1 ×ˢ Icc 0 1))) ×ˢ Icc (-1) 1
  obtain ⟨δ, hδ, key⟩ := exists_forall_injective_of_near (U := slab) (K := K)
    (((convex_Icc _ _).prod convex_univ).prod (convex_Icc _ _))
    ((isCompact_Icc.prod isCompact_cell).prod isCompact_Icc)
    (prod_mono (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) (subset_univ _))
      (Icc_subset_Icc (by norm_num) (by norm_num))) Λ
    (fun l hl z hz => by
      obtain ⟨m, rfl⟩ := hΛ.1 hl
      exact ⟨⟨by simpa using hz.1.1, mem_univ _⟩, by simpa using hz.2⟩)
    (fun z _ => ((contDiff_blow₀.differentiable one_ne_zero) z).hasFDerivAt.hasFDerivWithinAt)
    (contDiff_blow₀.continuous_fderiv one_ne_zero).continuousOn
    (fun z _ => injective_fderiv_blow₀ z)
    (fun z _ z' _ hzz => by
      obtain ⟨h1, h2⟩ := sliceL_add_inj hzz
      obtain ⟨h3, m, hm⟩ := cone_inj h1
      exact hΛ.2 ⟨m, Prod.ext (Prod.ext (by simp [h3]) (by simp [hm])) (by simp [h2])⟩)
  obtain ⟨T, hT⟩ := eventually_atBot.1
    ((eventually_bounds hμ hlim (show (0 : ℝ) < 1 / 5 by norm_num)).and (hblow δ hδ))
  refine ⟨c * (μ * Real.exp T), by positivity, ?_⟩
  rintro ⟨⟨t, x⟩, α⟩ ⟨⟨t', x'⟩, α'⟩ ⟨q, hq, hpq⟩ m hpp hαα
  obtain ⟨j, hj, hjm⟩ := exists_sweep_eq hG ((t', x'), α') m
  rw [hj] at hpp
  simp only at hpp hαα ⊢
  set x'' := rotT^[j] x' with hx''
  set α'' := α' + m * (2 * Real.pi / 3) with hα''
  -- both points have `t < T`
  have hd : coreDist (g (t, x)) = coreDist (g (t', x'')) := by
    have h1 := congrArg coreDist hpp
    rwa [sweep, sweep, coreDist_circ4, coreDist_circ4] at h1
  have hdρ : coreDist (g (t, x)) < c * (μ * Real.exp T) := by
    obtain ⟨σ, rfl⟩ := mem_core₀.1 hq
    have h1 := (coreDist_le _ σ).trans_lt hpq
    rwa [sweep, coreDist_circ4] at h1
  have hlt {t : ℝ} {x : E2} (h : coreDist (g (t, x)) < c * (μ * Real.exp T)) : t < T :=
    Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left ((hdist (t, x)).trans_lt h)
      hc.le) hμ.le)
  have ht := hlt hdρ
  have ht' := hlt (hd ▸ hdρ)
  obtain ⟨-, a1, a2, a3⟩ := (hT t ht.le).1 x
  obtain ⟨-, b1, b2, b3⟩ := (hT t' ht'.le).1 x''
  have hr : 0 < μ * Real.exp t := mul_pos hμ (Real.exp_pos t)
  have hr' : 0 < μ * Real.exp t' := mul_pos hμ (Real.exp_pos t')
  -- the parameters are close
  have hle {t t' : ℝ} (h : μ * Real.exp t' ≤ 3 / 2 * (μ * Real.exp t)) : t' - t ≤ 1 := by
    refine Real.exp_le_exp.1 ?_
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have h6 := Real.add_one_le_exp 1
    have h7 : Real.exp t' ≤ 3 / 2 * Real.exp t :=
      le_of_mul_le_mul_left (by linarith) hμ
    nlinarith [Real.exp_pos t]
  have e1 : t' - t ≤ 1 := hle (by linarith)
  have e2 : t - t' ≤ 1 := hle (by linarith)
  have hα : circ4 0 (g (t, x)) = circ4 (α'' - α) (g (t', x'')) := by
    have h1 := congrArg (circ4 (-α)) hpp
    rw [sweep, sweep, circ4_circ4, circ4_circ4, neg_add_cancel] at h1
    rwa [sub_eq_neg_add]
  have e3 : |α'' - α| ≤ μ * Real.exp t := by
    have h1 := congrArg (fun q : X8 => (q 3).im) hα
    have h2 : (g (t, x) 3).im = (g (t', x'') 3).im + (α'' - α) := by simpa [circ4] using h1
    rw [show α'' - α = (g (t, x) 3).im - (g (t', x'') 3).im by linarith]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨n, s, hs, s', hs', h5⟩ := exists_cell x
  obtain ⟨n', σ, hσ, σ', hσ', h6⟩ := exists_cell x''
  have hper (t β : ℝ) (m : Fin 2 → ℤ) (x : E2) :
      sweep g ((t, x + ∑ k, m k • latT k), β) = sweep g ((t, x), β) :=
    periodic_lattice (f := fun x => sweep g ((t, x), β)) (fun k x => sweep_periodic hG t x β k) m x
  have h7 := key (blow g μ t) (fderiv ℝ (blow g μ t))
    (fun z _ => (((contDiff_blow hgd μ t).differentiable one_ne_zero) z).hasFDerivAt
      |>.hasFDerivWithinAt)
    (fun z hz => ((hT t ht.le).2 z hz).1) (fun z hz => ((hT t ht.le).2 z hz).2)
    (fun l hl z _ => by
      obtain ⟨m, rfl⟩ := hΛ.1 hl
      simp only [blow, Prod.fst_add, Prod.snd_add, add_zero, hper])
    ((0, s • latT 0 + s' • latT 1), 0) ⟨⟨by simp, (s, s'), ⟨hs, hs'⟩, rfl⟩, by simp⟩
    ((t' - t, σ • latT 0 + σ' • latT 1), (μ * Real.exp t)⁻¹ * (α'' - α))
    ⟨⟨⟨by linarith, e1⟩, (σ, σ'), ⟨hσ, hσ'⟩, rfl⟩, abs_le.1 (by
      rwa [abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr, mul_one])⟩ (by
      rw [blow, blow, ← h5, ← h6]
      simp only [add_zero, add_sub_cancel, hper, mul_zero, mul_inv_cancel_left₀ hr.ne']
      exact congrArg _ hα)
  obtain ⟨k, hk⟩ := hΛ.1 h7
  have k1 := congrArg (fun z : (ℝ × E2) × ℝ => z.1.1) hk
  have k2 := congrArg (fun z : (ℝ × E2) × ℝ => z.1.2) hk
  have k3 := congrArg Prod.snd hk
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, mul_eq_zero, inv_eq_zero, hr.ne', false_or]
    at k1 k2 k3
  have hα3 : α = α' + m * (2 * Real.pi / 3) := by linarith
  have hm0 : m ≤ 0 := by
    by_contra! h8
    have h9 : (0 : ℝ) < m := by exact_mod_cast h8
    nlinarith [Real.pi_pos, mul_pos h9 (by positivity : 0 < 2 * Real.pi / 3)]
  have hm := hjm hm0
  refine ⟨(sub_eq_zero.1 k1).symm, j, fun i => n' i - n i - k i, ?_, ?_⟩
  · rw [hα3, hm]; push_cast; ring
  · rw [← h5, ← h6, sub_eq_iff_eq_add] at k2
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hx'', eq_sub_of_add_eq k2]
    abel

end Junction
