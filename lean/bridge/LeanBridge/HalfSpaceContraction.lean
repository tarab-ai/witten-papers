/-
Context (true and complete): pure mathematics (differential forms on a half-space, in Lean 4).
Nothing here concerns cryptography or security.

For claim 4.9 (Lemma 16.3 of `papers/hausel-all/hausel-all.tex`): the homotopies `k⁻` and `k⁺`
of Lemma 16.2 (`HalfSpace.lean`) as homotopies in the sense of
`Geomlib/Forms/FormContraction.lean`, that is, with the additivity and the locality which the double
complex needs.

* `minusContraction`: `k⁻ f = ∫₀ˢ f₁` for the forms on `D × (0, r)` which vanish for `s < σ₀`; the
  functional is `0`.
* `plusContraction`: `k⁺` for the forms on `D × (0, r')`, `r < r'`; the functional is `π⁺`, and
  `piPlus_constForm` says that it is the identity on the constants.
-/
import Geomlib.Forms.FormContraction
import LeanBridge.HalfSpace

open Set MeasureTheory Filter
open scoped ENNReal Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.HalfSpace

variable {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {q : ℕ} {D : Set W} {r r' σ₀ : ℝ}

/-- A form on `Om D r` which vanishes for `s < σ₀`. -/
theorem isFormOn_Om {f : HS W → HS W [⋀^Fin q]→L[ℝ] E} :
    IsFormOn (Om D r) {x | x.snd < σ₀} f ↔
      ContDiffOn ℝ ∞ f (Om D r) ∧ ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0 :=
  ⟨fun h => ⟨h.smooth, h.zero⟩, fun h => ⟨h.1, h.2⟩⟩

theorem contDiffOn_lineInt_zero [CompleteSpace E] (hD : IsOpen D) (hσ : 0 < σ₀)
    {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContDiffOn ℝ ∞ f (Om D r))
    (h0 : ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0) : ContDiffOn ℝ ∞ (lineInt 0 f) (Om D r) := by
  intro x hx
  obtain ⟨σ, hσ1, hσ2⟩ := exists_between (lt_min hσ hx.2.1)
  have hσ3 := hσ2.trans_le (min_le_left _ _)
  have hσ4 := hσ2.trans_le (min_le_right _ _)
  have hO : IsOpen {p : ℝ × HS W | p.1 ∈ Ioo 0 σ₀ ∧ p.2 ∈ Om D r} :=
    (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_Om hD r).preimage continuous_snd)
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × HS W => lineInt p.1 f p.2)
      {p : ℝ × HS W | p.1 ∈ Ioo 0 σ₀ ∧ p.2 ∈ Om D r ∧ p.1 < p.2.snd} := by
    refine contDiffOn_lineInt (isOpen_Om hD r) hf ?_ fun p hp t ht =>
      slide_mem_Om hp.1.1 ⟨hp.2.1, hp.2.2⟩ ht
    have h2 := hO.inter (isOpen_lt continuous_fst
      ((prS W).continuous.comp (continuous_snd (X := ℝ) (Y := HS W))))
    convert h2 using 1
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, and_assoc]
    rfl
  have h3 : ContDiffOn ℝ ∞ (lineInt σ f) (Om D r ∩ {x | σ < x.snd}) :=
    h1.comp (f := fun x : HS W => (σ, x)) (by fun_prop) fun y hy => ⟨⟨hσ1, hσ3⟩, hy.1, hy.2⟩
  have h4 := (isOpen_Om_inter hD r σ).mem_nhds ⟨hx, hσ4⟩
  refine (((h3.contDiffAt h4).congr_of_eventuallyEq ?_)).contDiffWithinAt
  filter_upwards [h4] with z hz
  exact lineInt_zero_eq h0 hz.1 hσ1 hσ3 hz.2.le

/-- The segment between two heights in `(0, r)`; the lower end may be `0`. -/
theorem mem_Om_of_mem_uIoc {l : ℝ} (hl : l ∈ Ico 0 r) {x : HS W} (hx : x ∈ Om D r) {s : ℝ}
    (hs : s ∈ Set.uIoc l x.snd) : (WithLp.toLp 2 (x.fst, s) : HS W) ∈ Om D r := by
  have h1 : 0 < x.snd := hx.2.1
  have h2 : x.snd < r := hx.2.2
  rcases Set.mem_uIoc.1 hs with h | h
  · exact toLp_mem_Om hx.1 ⟨hl.1.trans_lt h.1, h.2.trans_lt h2⟩
  · exact toLp_mem_Om hx.1 ⟨h1.trans h.1, h.2.trans_lt hl.2⟩

theorem lineInt_congr {l : ℝ} {f g : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E}
    (hl : l ∈ Ico 0 r) (h : ∀ x ∈ Om D r, f x = g x) {x : HS W} (hx : x ∈ Om D r) :
    lineInt l f x = lineInt l g x :=
  intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
    rw [h _ (mem_Om_of_mem_uIoc hl hx hs)])

theorem lineInt_smul (l c : ℝ) (f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E) (x : HS W) :
    lineInt l (c • f) x = c • lineInt l f x := by
  rw [lineInt, lineInt, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ => rfl

theorem lineInt_add {l : ℝ} (hl : l ∈ Ioo 0 r) {f g : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E}
    (hf : ContinuousOn f (Om D r)) (hg : ContinuousOn g (Om D r)) {x : HS W} (hx : x ∈ Om D r) :
    lineInt l (f + g) x = lineInt l f x + lineInt l g x := by
  have h1 {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContinuousOn f (Om D r)) :
      IntervalIntegrable (fun s => (f (WithLp.toLp 2 (x.fst, s))).curryLeft
        (WithLp.toLp 2 (0, 1))) volume l x.snd := by
    refine ContinuousOn.intervalIntegrable ?_
    have h2 : ContinuousOn (fun s : ℝ => f (WithLp.toLp 2 (x.fst, s))) (uIcc l x.snd) := by
      refine hf.comp (f := fun s : ℝ => (WithLp.toLp 2 (x.fst, s) : HS W)) ?_ fun s hs => ?_
      · simp only [toLp_eq]
        fun_prop
      · exact toLp_mem_Om hx.1 (ordConnected_Ioo.uIcc_subset hl hx.2 hs)
    exact ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := HS W) (F := E)
      (n := q)).continuous.comp_continuousOn h2).clm_apply continuousOn_const
  rw [lineInt, lineInt, lineInt, ← intervalIntegral.integral_add (h1 hf) (h1 hg)]
  exact intervalIntegral.integral_congr fun s _ => rfl

variable [CompleteSpace E]

/-- **The operator `k⁻ f = ∫₀ˢ f₁`** as a homotopy for the forms on `D × (0, r)` which vanish for
`s < σ₀`. The functional `π` is zero: no constant function except zero is among the functions. -/
noncomputable def minusContraction (hD : IsOpen D) (r : ℝ) (hσ : 0 < σ₀) :
    FormContraction (Om D r) {x : HS W | x.snd < σ₀} E where
  k _ f := lineInt 0 f
  π _ := 0
  isFormOn_k hf := ⟨contDiffOn_lineInt_zero hD hσ hf.smooth hf.zero,
    fun _ hx hx0 => lineInt_eq_zero hf.zero hx hx0⟩
  k_congr h _ hx := lineInt_congr ⟨le_rfl, hx.2.1.trans hx.2.2⟩ h hx
  k_add hf hg x hx := by
    obtain ⟨σ, hσ1, hσ2⟩ := exists_between (lt_min hσ hx.2.1)
    have hσ3 := hσ2.trans_le (min_le_left _ _)
    have hσ4 := (hσ2.trans_le (min_le_right _ _)).le
    rw [lineInt_zero_eq (hf.add hg).zero hx hσ1 hσ3 hσ4, lineInt_zero_eq hf.zero hx hσ1 hσ3 hσ4,
      lineInt_zero_eq hg.zero hx hσ1 hσ3 hσ4]
    exact lineInt_add ⟨hσ1, hσ4.trans_lt hx.2.2⟩ hf.smooth.continuousOn hg.smooth.continuousOn hx
  k_smul c _ x _ := lineInt_smul 0 c _ x
  π_congr _ := rfl
  π_add _ _ := (add_zero _).symm
  π_smul c _ := (smul_zero c).symm
  homotopy hf _ hx := (minus_identity hD hσ (hf.smooth.of_le (by simp)) hf.zero hx).symm
  homotopy_zero hf _ hx := ((lemma_16_2_minus_zero hD hσ (hf.smooth.of_le (by simp)) hf.zero _
    hx).symm).trans (sub_zero _).symm

/-! ### The operator `k⁺` -/

section Plus

variable {f g : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E}

omit [CompleteSpace E] in
theorem slide_mem_Om_of_mem {l : ℝ} (hl : l ∈ Ioo 0 r) {x : HS W} (hx : x ∈ Om D r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : slide l (t, x) ∈ Om D r := by
  refine toLp_mem_Om hx.1 ?_
  have h := (convex_Ioo (0 : ℝ) r).add_smul_sub_mem hl hx.2 ht
  simpa using h

theorem half_mem (hr : 0 < r) (hr' : r < r') {l : ℝ} (hl : l ∈ Icc (r / 2) r) : l ∈ Ioo 0 r' :=
  ⟨(half_pos hr).trans_le hl.1, hl.2.trans_lt hr'⟩

variable (hr : 0 < r) (hr' : r < r')
include hr hr'

omit [CompleteSpace E] in
theorem mean_congr {m : ℕ} {f g : HS W → HS W [⋀^Fin m]→L[ℝ] E} (h : ∀ x ∈ Om D r', f x = g x)
    {y : W} (hy : y ∈ D) : mean r f y = mean r g y := by
  rw [mean, mean, integral_half hr, integral_half hr]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun l hl => ?_
  rw [h _ (toLp_mem_Om hy (half_mem hr hr' hl))]

omit [CompleteSpace E] in
theorem mean_add {m : ℕ} {f g : HS W → HS W [⋀^Fin m]→L[ℝ] E} (hf : ContinuousOn f (Om D r'))
    (hg : ContinuousOn g (Om D r')) {y : W} (hy : y ∈ D) :
    mean r (f + g) y = mean r f y + mean r g y := by
  have h1 {f : HS W → HS W [⋀^Fin m]→L[ℝ] E} (hf : ContinuousOn f (Om D r')) :
      IntegrableOn (fun l : ℝ => (f (WithLp.toLp 2 (y, l))).compContinuousLinearMap (inY W))
        (Icc (r / 2) r) :=
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (inY W)).continuous.comp_continuousOn
      (continuousOn_line hf fun l hl => toLp_mem_Om hy (half_mem hr hr' hl))).integrableOn_compact
        isCompact_Icc
  rw [mean, mean, mean, integral_half hr, integral_half hr, integral_half hr, ← smul_add]
  exact congrArg _ (integral_add (h1 hf) (h1 hg))

omit [CompleteSpace E] hr hr' in
theorem mean_smul {m : ℕ} (c : ℝ) (f : HS W → HS W [⋀^Fin m]→L[ℝ] E) (y : W) :
    mean r (c • f) y = c • mean r f y := by
  rw [mean, mean, smul_comm c, ← intervalIntegral.integral_smul c]
  exact congrArg _ (intervalIntegral.integral_congr fun l _ => rfl)

theorem lineIntAverage_add (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f (Om D r'))
    (hg : ContDiffOn ℝ ∞ g (Om D r')) {x : HS W} (hx : x ∈ Om D r') :
    ∫ l in (r / 2)..r, lineInt l (f + g) x =
      (∫ l in (r / 2)..r, lineInt l f x) + ∫ l in (r / 2)..r, lineInt l g x := by
  have h1 {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContDiffOn ℝ ∞ f (Om D r')) :
      IntegrableOn (fun l => lineInt l f x) (Icc (r / 2) r) := by
    have h2 := (contDiffOn_average (isOpen_Om hD r') (isOpen_Om hD r') (fun l hl x hx t ht =>
      slide_mem_Om_of_mem (half_mem hr hr' hl) hx ht) hf).1.continuousOn
    exact (h2.comp (f := fun l => (x, l)) (by fun_prop) fun l hl =>
      ⟨hx, hl⟩).integrableOn_compact isCompact_Icc
  rw [integral_half hr, integral_half hr, integral_half hr, ← integral_add (h1 hf) (h1 hg)]
  exact setIntegral_congr_fun measurableSet_Icc fun l hl =>
    lineInt_add (half_mem hr hr' hl) hf.continuousOn hg.continuousOn hx

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {B : Set W}

/-- **The operator `k⁺`** as a homotopy for the forms on `D × (0, r')`, `r < r'`. The base points of
the lines are the points `(y, l)` with `r/2 < l < r`; the functional is `π⁺`. -/
noncomputable def plusContraction (hD : IsOpen D) (hc : Convex ℝ D) (hBc : IsCompact B)
    (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B) : FormContraction (Om D r') ∅ E where
  k _ f := kPlus ρ r f
  π f := piPlus ρ r f
  isFormOn_k hf := ⟨contDiffOn_kPlus hr (isOpen_Om hD r') (isOpen_Om hD r')
    (fun l hl x hx t ht => slide_mem_Om_of_mem (half_mem hr hr' hl) hx ht) hD hc
    (fun y hy l hl => toLp_mem_Om hy (half_mem hr hr' hl)) (fun x hx => hx.1) hBc hBD hB hf.smooth,
    fun _ _ h => h.elim⟩
  k_congr h x hx := by
    rw [kPlus, kPlus, coneForm_congr hc hBD hB (fun y hy => mean_congr hr hr' h hy)
      (show prY W x ∈ D from hx.1), integral_half hr, integral_half hr,
      setIntegral_congr_fun measurableSet_Icc fun l hl => lineInt_congr
        (Ioo_subset_Ico_self (half_mem hr hr' hl)) h hx]
  k_add {q f g} hf hg x hx := by
    have hm {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : IsFormOn (Om D r') ∅ f) :
        ContinuousOn (mean r f) D :=
      (contDiffOn_mean hD (fun y hy l hl => toLp_mem_Om hy (half_mem hr hr' hl)) hf.smooth
        hr).continuousOn
    have hy : prY W x ∈ D := hx.1
    have h1 : coneForm ρ (mean r (f + g)) (prY W x) =
        coneForm ρ (mean r f) (prY W x) + coneForm ρ (mean r g) (prY W x) := by
      rw [← coneForm_add hc hBc hBD hB (hm hf) (hm hg) hy]
      exact coneForm_congr hc hBD hB (fun y hy => mean_add hr hr' hf.smooth.continuousOn
        hg.smooth.continuousOn hy) hy
    rw [kPlus, kPlus, kPlus, h1, lineIntAverage_add hr hr' hD hf.smooth hg.smooth hx, smul_add,
      add_add_add_comm]
    rfl
  k_smul {q f} c _ x _ := by
    have h1 : mean r (c • f) = c • mean r f := funext fun y => mean_smul c f y
    have h2 : ∫ l in (r / 2)..r, lineInt l (c • f) x = c • ∫ l in (r / 2)..r, lineInt l f x := by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun l _ => lineInt_smul l c f x
    rw [kPlus, kPlus, h1, h2, coneForm_const_smul, smul_add, smul_comm c]
    rfl
  π_congr h := integral_congr_ae (hB.mono fun y hy => congrArg (· ![])
    (mean_congr hr hr' h (hBD hy)))
  π_add {f g} hf hg := by
    have hm {f : HS W → HS W [⋀^Fin 0]→L[ℝ] E} (hf : IsFormOn (Om D r') ∅ f) :
        Integrable (fun y => mean r f y ![]) ρ :=
      integrable_form_apply hBc hBD hB (contDiffOn_mean hD (fun y hy l hl =>
        toLp_mem_Om hy (half_mem hr hr' hl)) hf.smooth hr).continuousOn
    rw [piPlus, piPlus, piPlus, ← integral_add (hm hf) (hm hg)]
    exact integral_congr_ae (hB.mono fun y hy => congrArg (· ![])
      (mean_add hr hr' hf.smooth.continuousOn hg.smooth.continuousOn (hBD hy)))
  π_smul {f} c _ := by
    have h1 : mean r (c • f) = c • mean r f := funext fun y => mean_smul c f y
    rw [piPlus, piPlus, h1]
    exact integral_smul c _
  homotopy hf x hx := (kPlus_identity hr (isOpen_Om hD r') (isOpen_Om hD r')
    (fun l hl x hx t ht => slide_mem_Om_of_mem (half_mem hr hr' hl) hx ht) hD hc
    (fun y hy l hl => toLp_mem_Om hy (half_mem hr hr' hl)) (fun x hx => hx.1) hBc hBD hB
    (hf.smooth.of_le (by simp)) hx).symm
  homotopy_zero {f} hf x hx := by
    ext v
    rw [Subsingleton.elim v ![]]
    exact (kPlus_identity_zero hr (isOpen_Om hD r') (isOpen_Om hD r')
      (fun l hl x hx t ht => slide_mem_Om_of_mem (half_mem hr hr' hl) hx ht) hD hc
      (fun y hy l hl => toLp_mem_Om hy (half_mem hr hr' hl)) (fun x hx => hx.1) hBc hBD hB
      (hf.smooth.of_le (by simp)) hx).symm

omit [CompleteSpace E] [FiniteDimensional ℝ W] [BorelSpace W] hr' in
/-- The functional `π⁺` of a constant. -/
theorem piPlus_constForm [CompleteSpace E] (e : E) : piPlus ρ r (constForm (HS W) e) = e := by
  have h1 (y : W) : mean r (constForm (HS W) e) y ![] = e := by
    change ((2 / r) • ∫ _ in (r / 2)..r, constForm W e y) ![] = e
    rw [intervalIntegral.integral_const, smul_smul, show 2 / r * (r - r / 2) = 1 by
      field_simp
      norm_num, one_smul]
    rfl
  rw [piPlus]
  simp only [h1, integral_const, probReal_univ, one_smul]

end Plus

end LeanBridge.HalfSpace
