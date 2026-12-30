/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): **Proposition 19.2 (`p:S`)**, the contractions of the pairs over thin convex
sets.

* `Setting.exists_loss_of_cover`: a cover by types of smaller depth, for which Theorem 19.1 is
  known, gives the loss `C (t / s) ^ ε`.
* `Setting.exists_radius`: the radius for the unit cores, from a finite list.
* `Setting.TopAt.contraction_of_radius`: from the radius `R` to the size `s`.
* `Setting.contraction_near_core`: one pair near the core.
* `Setting.exists_loss_of_core`: bottom sets of size `s ≤ 4 R_τ` near the core.
* `Setting.propositionS`: the proposition.

Shells, and bottom sets with `σ_P ≥ s / 16 A₂`, have a cover (`Covers`). For the other bottom sets
`σ_P < s / 16 A₂` at a point, so `s ≤ 4 R_τ`, and `UnitCores` is used for a radius `R` with
`u₃ s ≤ R` and `(1 + θ') R ≤ u₄ s`. Here the constant depends on `R_τ`.
-/
import LeanBridge.Induction.Assembly

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace Setting

namespace IsThinPair

variable {n : ℕ} {c : Centre n M} {Dm Dp : Opens (Y n)} {η η' a s : ℝ}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem mono (h : IsThinPair c Dm Dp η a s) (hη : η ≤ η') (hs : 0 ≤ s) :
    IsThinPair c Dm Dp η' a s :=
  { h with diam := fun y hy y' hy' =>
      (h.diam y hy y' hy').trans (mul_le_mul_of_nonneg_right hη hs) }

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem subset (h : IsThinPair c Dm Dp η a s) (ha : 0 < a * s) : Dm ≤ Dp :=
  (Metric.self_subset_thickening ha _).trans h.gap

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem nonempty (h : IsThinPair c Dm Dp η a s) (ha : 0 < a * s) : (Dm : Set (Y n)).Nonempty :=
  h.inradius.imp fun _ hy => hy (Metric.mem_ball_self ha)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- If `σ_P < s / 16 A₂` at a point of `D₊`, then `σ_P ≤ 3 s / 16 A₂` at distance `1` from `D₋`. -/
theorem σ_le (h : IsThinPair c Dm Dp η a s) (ha : 0 < a) (hs : 0 < s) {A : ℝ} (hA : 0 < A)
    {L : NNReal} (hL : LipschitzOnWith L c.σ (Metric.thickening 1 c.Ad))
    (hη : η ≤ 1 / (16 * A * (L + 1))) (hLs : 16 * A * L ≤ s) {y₀ : Y n} (hy₀ : y₀ ∈ Dp)
    (h0 : c.σ y₀ < s / (16 * A)) {y : Y n} (hy : y ∈ Metric.thickening 1 (Dm : Set (Y n))) :
    c.σ y ≤ 3 * s / (16 * A) := by
  have hDD := h.subset (mul_pos ha hs)
  obtain ⟨y', hy', h1⟩ := Metric.mem_thickening_iff.1 hy
  have h2 := hL.dist_le_mul y (Metric.thickening_subset_of_subset 1
    (fun _ hz => h.mem_Ad (hDD hz)) hy) y₀ (Metric.self_subset_thickening one_pos _ (h.mem_Ad hy₀))
  have h3 := h.diam y' (hDD hy') y₀ hy₀
  have h4 : dist y y₀ ≤ 1 + 1 / (16 * A * (L + 1)) * s :=
    (dist_triangle y y' y₀).trans (add_le_add h1.le (h3.trans
      (mul_le_mul_of_nonneg_right hη hs.le)))
  have h5 : (L : ℝ) * (1 / (16 * A * (L + 1)) * s) ≤ s / (16 * A) := by
    rw [div_mul_eq_mul_div, one_mul, mul_div_assoc', div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_pos hs hA, L.coe_nonneg]
  have h6 : (L : ℝ) ≤ s / (16 * A) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h7 := (abs_le.1 (Real.dist_eq _ _ ▸ h2)).2
  have h8 := mul_le_mul_of_nonneg_left h4 L.coe_nonneg
  have h9 : 3 * s / (16 * A) = s / (16 * A) + s / (16 * A) + s / (16 * A) := by ring
  rw [h9]
  linarith

end IsThinPair

variable {𝒮 : Setting I M}

/-- **The loss for a cover.** If Theorem 19.1 is known for the types in `F`, a cover gives the loss
`C (t / s) ^ ε`; Theorem 19.1 is used with `ε / max C₁ 1`. -/
theorem exists_loss_of_cover {R : 𝒮.Ty → ℝ} {τ : 𝒮.Ty} (hR : 𝒮.KnownBelow R τ) {F : Finset 𝒮.Ty}
    (hF : ∀ τ' ∈ F, (𝒮.T τ').depth < (𝒮.T τ).depth) {e₀ : ℝ} (he : 0 < e₀) (C₁ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, ∀ s t : ℝ, 0 < s → s ≤ t → ∀ Q : ℝ → Prop,
      (∀ L L', L ≤ L' → Q L → Q L') → 𝒮.CoverOf R F e₀ C₁ t s Q → Q (C * (t / s) ^ ε) := by
  classical
  set q := max C₁ 1 with hq
  have hq1 : 1 ≤ q := le_max_right _ _
  have hq0 : 0 < q := one_pos.trans_le hq1
  set ε' := ε / q with hε'
  have hε0 : 0 < ε' := div_pos hε hq0
  choose! f hf using fun τ' (h : τ' ∈ F) => hR τ' (hF τ' h) ε' hε0
  obtain ⟨B, hB⟩ := (F.image f).exists_le
  set A := max B 1 * (2 / e₀ + 1) ^ ε' with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (Real.one_le_rpow (by linarith [div_pos two_pos he]) hε0.le)
  refine ⟨q * A ^ q, fun s t hs hst Q hQ ⟨m, τ', c', D', s', h1, h2⟩ => ?_⟩
  have hX : 1 ≤ t / s := (_root_.one_le_div hs).2 hst
  have hX0 : 0 < t / s := one_pos.trans_le hX
  set L := A * (t / s) ^ ε' with hL
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_rpow hX hε0.le)
  -- the losses of the pairs of the cover
  have h3 (i) {σ : ℝ} (hσ : s' i / 2 ≤ σ) : f (τ' i) * ((c' i).t / σ) ^ ε' ≤ L := by
    obtain ⟨hi, -, ht, hs1, -⟩ := h1 i
    have h4 : 0 < e₀ * s := mul_pos he hs
    have hσ0 : 0 < σ := by linarith
    have ht0 : 0 < t := hs.trans_le hst
    have h5 : f (τ' i) ≤ max B 1 :=
      (hB _ (Finset.mem_image_of_mem f hi)).trans (le_max_left _ _)
    have h6 : t / σ ≤ (2 / e₀ + 1) * (t / s) := by
      have h7 : t / σ ≤ t / (e₀ * s / 2) :=
        div_le_div_of_nonneg_left ht0.le (by positivity) (by linarith)
      refine h7.trans ?_
      have h8 : t / (e₀ * s / 2) = 2 / e₀ * (t / s) := by field_simp
      rw [h8]
      exact mul_le_mul_of_nonneg_right (by linarith) hX0.le
    rw [ht, hL, hA, mul_assoc, ← Real.mul_rpow (by positivity) hX0.le]
    calc _ ≤ max B 1 * (t / σ) ^ ε' := by gcongr
      _ ≤ _ := by gcongr
  refine hQ _ _ ?_ (h2 L hL1 fun i => ?_)
  · have h4 : C₁ * L ^ C₁ ≤ q * L ^ q := by
      have h5 : L ^ C₁ ≤ L ^ q := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
      have h6 : 0 ≤ L ^ C₁ := Real.rpow_nonneg (by linarith) _
      exact (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) h6).trans
        (mul_le_mul_of_nonneg_left h5 hq0.le)
    refine h4.trans (le_of_eq ?_)
    rw [hL, Real.mul_rpow (by linarith) (Real.rpow_nonneg hX0.le _), ← Real.rpow_mul hX0.le, hε',
      div_mul_cancel₀ _ hq0.ne', mul_assoc]
  · obtain ⟨hi, hc, -, hs1, -, h5, h6⟩ := h1 i
    have h7 : 0 < s' i := (mul_pos he hs).trans_le hs1
    exact ⟨(hf _ hi _ hc _ _ _ (.inr rfl) h5).mono_loss h7.le (h3 i (by linarith)),
      (hf _ hi _ hc _ _ _ (.inl rfl) h6).mono_loss (by linarith) (h3 i le_rfl)⟩

/-- The radius `R` for the unit cores: one of the numbers `j δ`, `δ = θ u₃ R₀`, `j ≤ N`. -/
theorem exists_radius {u₃ u₄ θ R₀ : ℝ} (h₃ : 0 < u₃) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθu : u₃ * (1 + 3 * θ) ≤ u₄) (hR : 0 < R₀) : ∃ N : ℕ, ∀ s, R₀ ≤ s → s ≤ 4 * R₀ →
      ∃ j ≤ N, u₃ * s ≤ j * (θ * u₃ * R₀) ∧ (1 + θ) * (j * (θ * u₃ * R₀)) ≤ u₄ * s := by
  refine ⟨⌈4 / θ⌉₊, fun s hs hs' => ⟨⌈u₃ * s / (θ * u₃ * R₀)⌉₊, ?_, ?_, ?_⟩⟩
  · refine Nat.ceil_mono ?_
    rw [div_le_div_iff₀ (by positivity) hθ]
    nlinarith [mul_pos hθ h₃]
  · exact (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)
  · have hs0 : 0 < s := hR.trans_le hs
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ u₃ * s / (θ * u₃ * R₀) by positivity)).le
    have h2 : (⌈u₃ * s / (θ * u₃ * R₀)⌉₊ : ℝ) * (θ * u₃ * R₀) ≤ u₃ * s * (1 + θ) := by
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      nlinarith [mul_pos hθ h₃]
    calc _ ≤ (1 + θ) * (u₃ * s * (1 + θ)) := by gcongr
      _ ≤ u₃ * (1 + 3 * θ) * s := by nlinarith [mul_pos h₃ hs0, mul_pos (mul_pos h₃ hs0) hθ]
      _ ≤ _ := by gcongr

/-- For `s ≤ 4 R₀` a loss `b t ^ ε` is a loss `C (t / s) ^ ε`, with `C` depending on `R₀`. -/
theorem loss_le {b B R₀ s t ε : ℝ} (hb : b ≤ B) (hB : 0 ≤ B) (hs : 0 < s) (hs4 : s ≤ 4 * R₀)
    (ht : 0 < t) (hε : 0 < ε) : b * t ^ ε ≤ B * (4 * R₀) ^ ε * (t / s) ^ ε := by
  have hR : 0 < 4 * R₀ := hs.trans_le hs4
  rw [mul_assoc, ← Real.mul_rpow hR.le (by positivity)]
  refine mul_le_mul hb (Real.rpow_le_rpow ht.le ?_ hε.le) (by positivity) hB
  rw [mul_div_assoc', le_div_iff₀ hs]
  nlinarith

/-- A contraction for bottom sets of radius `R` and size `R` gives one for smaller `O₋`, larger `O₊`
and a comparable size. -/
theorem TopAt.contraction_of_radius {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {A₀ ct : ℝ}
    (htop : 𝒮.TopAt τ c A₀ ct) {N : ℕ} (hN : ∀ b, |(𝒮.T τ).boExp b| ≤ N)
    {Dm D₁ Dp : Opens (Y (𝒮.T τ).n)} (hD : D₁ ≤ Dp) {σ R ρ₁ ρ s L : ℝ}
    (hg : c.IsGood A₀ ct Dm σ) (hg' : c.IsGood A₀ ct Dm R) (hσ : σ ≤ R) (hρ : ρ₁ ≤ ρ) (hR : 0 < R)
    (hs : 0 < s) (h1 : R ≤ 16 * s) (h2 : s ≤ 16 * R) (hL : 0 ≤ L)
    (h : HasContraction I (c.bo Dm R) (c.bo D₁ ρ₁) (𝒮.coB τ c Dm R) (𝒮.T τ).boDeg (𝒮.T τ).boExp
      R L) :
    HasContraction I (c.bo Dm σ) (c.bo Dp ρ) (𝒮.coB τ c Dm σ) (𝒮.T τ).boDeg (𝒮.T τ).boExp s
      (16 ^ (N + 2) * L) :=
  (h.mono (Centre.bo_mono le_rfl hσ) (Centre.bo_mono hD hρ) (fun z => htop.coB_res hg hg' _ z)
    hR.le hL le_rfl).rescale (by norm_num) hR hs h1 h2 hN hL

/-- One pair `D₋ ⊂ D₊` near the core, from the contraction of the unit core for a radius `R`. -/
theorem contraction_near_core {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {A₀ ct A₁ : ℝ}
    (htop : 𝒮.TopAt τ c A₀ ct) {N : ℕ} (hN : ∀ b, |(𝒮.T τ).boExp b| ≤ N) (hA₀ : 1 ≤ A₀)
    (hA₂ : 64 * A₀ ≤ (𝒮.T τ).A₂) (hct : 8 * (𝒮.T τ).cp ≤ ct) (hA₁ : 1 ≤ A₁)
    (hA₁cp : 4 * A₁ * (𝒮.T τ).cp ≤ 1) (hA₁₂ : 3 * A₁ ≤ (𝒮.T τ).A₂) (hr : 0 < c.r)
    {Dm Dp : Opens (Y (𝒮.T τ).n)} {η a s u₃ u₄ θ R L₀ L : ℝ} (hD : IsThinPair c Dm Dp η a s)
    (hη : η ≤ 1 / 16) (ha : 0 < a) (hs : 0 < s) (hs' : s ≤ (𝒮.T τ).cp * c.r)
    (hσ : ∀ y ∈ Metric.thickening 1 (Dm : Set (Y (𝒮.T τ).n)), c.σ y ≤ 3 * s / (16 * (𝒮.T τ).A₂))
    (hu₃ : 1 / 16 < u₃) (hu₄ : u₄ ≤ 4) (hθ : 0 < θ) (hθa : θ ≤ a * s) (hR : u₃ * s ≤ R)
    (hR' : (1 + θ) * R ≤ u₄ * s) (hL : 0 ≤ L) (hLL : L₀ ≤ L)
    (h : A₁ * R ≤ c.r → ∀ D : Opens (Y (𝒮.T τ).n), (D : Set (Y (𝒮.T τ).n)).Nonempty →
      Convex ℝ (D : Set (Y (𝒮.T τ).n)) → (D : Set (Y (𝒮.T τ).n)) ⊆ c.Ad →
      (∀ y ∈ D, ∀ y' ∈ D, dist y y' ≤ R) →
      (∀ y ∈ Metric.thickening 1 (D : Set (Y (𝒮.T τ).n)), c.σ y ≤ R / A₁) →
      HasContraction I (c.bo D R)
        (c.bo ⟨Metric.thickening θ (D : Set (Y (𝒮.T τ).n)), Metric.isOpen_thickening⟩ ((1 + θ) * R))
        (𝒮.coB τ c D R) (𝒮.T τ).boDeg (𝒮.T τ).boExp R L₀) :
    HasContraction I (c.bo Dm (u₃ * s)) (c.bo Dp (u₄ * s)) (𝒮.coB τ c Dm (u₃ * s))
      (𝒮.T τ).boDeg (𝒮.T τ).boExp s (16 ^ (N + 2) * L) := by
  have hA₂0 : 0 < (𝒮.T τ).A₂ := by linarith
  have h1 : s / 16 ≤ u₃ * s := by nlinarith
  have hR0 : 0 < R := by linarith
  have h2 : R ≤ 4 * s := by nlinarith
  have hDD := hD.subset (mul_pos ha hs)
  have hne := hD.nonempty (mul_pos ha hs)
  have hgood (σ : ℝ) (h3 : s / 16 ≤ σ) (h4 : σ ≤ 4 * s) : c.IsGood A₀ ct Dm σ := by
    refine ⟨hne, hD.convex_m, fun y hy => hD.mem_Ad (hDD hy), by linarith, fun y hy => ?_, ?_⟩
    · have h5 := hσ y (Metric.self_subset_thickening one_pos _ hy)
      rcases le_total (c.σ y) 0 with h6 | h6
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h6).trans (by linarith)
      · rw [le_div_iff₀ (by positivity)] at h5
        have h7 := mul_le_mul_of_nonneg_left hA₂ h6
        linarith
    · have h5 := mul_le_mul_of_nonneg_right hct hr.le
      linarith
  have hσR (y) (hy : y ∈ Metric.thickening 1 (Dm : Set (Y (𝒮.T τ).n))) : c.σ y ≤ R / A₁ := by
    refine (hσ y hy).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h5 := mul_le_mul_of_nonneg_left hA₁₂ hs.le
    have h6 := mul_le_mul_of_nonneg_right (h1.trans hR) hA₂0.le
    linarith
  have hr1 : A₁ * R ≤ c.r := by
    have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hs' four_pos.le))
      (zero_le_one.trans hA₁)
    have h6 := mul_le_mul_of_nonneg_right hA₁cp hr.le
    linarith
  have hdiam (y) (hy : y ∈ Dm) (y') (hy' : y' ∈ Dm) : dist y y' ≤ R :=
    ((hD.diam y (hDD hy) y' (hDD hy')).trans (mul_le_mul_of_nonneg_right hη hs.le)).trans
      (by linarith)
  exact htop.contraction_of_radius hN ((Metric.thickening_mono hθa _).trans hD.gap)
    (hgood _ h1 (hR.trans h2)) (hgood R (h1.trans hR) h2) hR hR' hR0 hs (by linarith)
    (by linarith) hL ((h hr1 Dm hne hD.convex_m (fun y hy => hD.mem_Ad (hDD hy)) hdiam
      hσR).mono_loss hR0.le hLL)

/-- **Bottom sets near the core**: `σ_P < s / 16 A₂` at a point of `D₊`, so `s ≤ 4 R_τ`. The unit
cores give a contraction for a radius `R` with `u₃ s ≤ R` and `(1 + θ') R ≤ u₄ s`. -/
theorem exists_loss_of_core {τ : 𝒮.Ty} (hk : (𝒮.T τ).kind ≠ .regular) (constants : 𝒮.Constants)
    (lipschitz : 𝒮.Lipschitz) (topology : 𝒮.Topology) (cores : 𝒮.UnitCores) :
    ∃ η > 0, ∀ a > 0, ∀ u₃ u₄ : ℝ, 1 / 16 < u₃ → u₃ < u₄ → u₄ ≤ 4 → ∃ R₀ : ℝ, ∀ Rτ ≥ R₀,
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ c ∈ 𝒮.𝒵 τ, ∀ s, Rτ ≤ s → s ≤ (𝒮.T τ).cp * c.r →
        ∀ Dm Dp : Opens (Y (𝒮.T τ).n), IsThinPair c Dm Dp η a s →
        (∀ y ∈ Dp, s ≤ 4 * 𝒮.sHat τ c Rτ y) → (∃ y ∈ Dp, c.σ y < s / (16 * (𝒮.T τ).A₂)) →
          HasContraction I (c.bo Dm (u₃ * s)) (c.bo Dp (u₄ * s)) (𝒮.coB τ c Dm (u₃ * s))
            (𝒮.T τ).boDeg (𝒮.T τ).boExp s (C * (c.t / s) ^ ε) := by
  obtain ⟨A₀, hA₀, htop⟩ := topology.exists_topAt
  obtain ⟨hA₂, ct, hct, htop⟩ := htop τ
  obtain ⟨k1, k2, k3, -, -, -, k6⟩ := constants τ
  obtain ⟨CL, rL, hL⟩ := lipschitz τ
  obtain ⟨A₁, hA₁, hA₁cp, hA₁₂, hcore⟩ := cores τ hk
  obtain ⟨N, hN⟩ := exists_abs_le (𝒮.T τ).boExp
  set A₂ := (𝒮.T τ).A₂ with hA₂'
  have hA₂0 : 0 < A₂ := by linarith
  refine ⟨min (1 / 16) (1 / (16 * A₂ * (CL + 1))), by positivity, fun a ha u₃ u₄ hu₃ hu hu₄ => ?_⟩
  have hu₃0 : 0 < u₃ := by linarith
  obtain ⟨θ, hθ, hθ1, hθa, hθu⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ a ∧ u₃ * (1 + 3 * θ) ≤ u₄ := by
    have h1 : 0 < (u₄ - u₃) / (3 * u₃) := div_pos (by linarith) (by positivity)
    refine ⟨min (min 1 a) ((u₄ - u₃) / (3 * u₃)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h2 := (le_div_iff₀ (by positivity)).1 (min_le_right (min 1 a) ((u₄ - u₃) / (3 * u₃)))
    linarith
  refine ⟨max (max 1 rL) (max (16 * A₁) (16 * A₂ * CL)), fun Rτ hRτ ε hε => ?_⟩
  have hR1 : 1 ≤ Rτ := ((le_max_left _ _).trans (le_max_left _ _)).trans hRτ
  have hR2 : rL ≤ Rτ := ((le_max_right _ _).trans (le_max_left _ _)).trans hRτ
  have hR3 : 16 * A₁ ≤ Rτ := ((le_max_left _ _).trans (le_max_right _ _)).trans hRτ
  have hR4 : 16 * A₂ * CL ≤ Rτ := ((le_max_right _ _).trans (le_max_right _ _)).trans hRτ
  have hR0 : 0 < Rτ := by linarith
  -- the finite list of radii, and the constants
  obtain ⟨J, hJ⟩ := exists_radius hu₃0 hθ hθ1 hθu hR0
  choose! f hf using fun R (h : R ≥ A₁) => hcore R h θ hθ hθ1 ε hε
  obtain ⟨B, hB⟩ := ((Finset.range (J + 1)).image
    fun j : ℕ => f (j * (θ * u₃ * Rτ))).exists_le
  set B' := max B 0 with hB'
  refine ⟨16 ^ (N + 2) * (B' * (4 * Rτ) ^ ε), fun c hc s hs hs' Dm Dp hD hbot ⟨y₀, hy₀, hσ₀⟩ => ?_⟩
  obtain ⟨hr, hrt, -⟩ := k6 c hc
  have hs0 : 0 < s := hR0.trans_le hs
  have hsr : s ≤ c.r := hs'.trans (mul_le_of_le_one_left hr.le k3)
  have ht : 0 < c.t := hr.trans_le hrt
  have hDD := hD.subset (mul_pos ha hs0)
  have hs4 : s ≤ 4 * Rτ := by
    have h1 := hbot y₀ hy₀
    have h2 : A₂ * c.σ y₀ < s / 16 := by
      rw [lt_div_iff₀ (by positivity)] at hσ₀ ⊢
      linarith
    rcases le_total (A₂ * c.σ y₀) Rτ with h3 | h3
    · rwa [sHat, max_eq_right h3] at h1
    · rw [sHat, max_eq_left h3] at h1
      linarith
  obtain ⟨j, hj, hR5, hR6⟩ := hJ s hs hs4
  set R := j * (θ * u₃ * Rτ) with hR
  have h1 : s / 16 ≤ u₃ * s := by nlinarith
  have hB1 : f R ≤ B' := (hB _ (Finset.mem_image_of_mem
    (fun j : ℕ => f (j * (θ * u₃ * Rτ))) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))).trans
      (le_max_left _ _)
  have hσ (y) (hy : y ∈ Metric.thickening 1 (Dm : Set (Y (𝒮.T τ).n))) :
      c.σ y ≤ 3 * s / (16 * A₂) :=
    hD.σ_le ha hs0 hA₂0 (hL c hc ((hR2.trans hs).trans hsr)).1 (min_le_right _ _)
      (hR4.trans hs) hy₀ hσ₀ hy
  have h2 := contraction_near_core (htop c hc) hN hA₀ hA₂ hct hA₁ hA₁cp hA₁₂ hr hD
    (min_le_left _ _) ha hs0 hs' hσ hu₃ hu₄ hθ
    (hθa.trans (le_mul_of_one_le_right ha.le (hR1.trans hs))) hR5 hR6
    (mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (by positivity))
    (loss_le hB1 (le_max_right _ _) hs0 hs4 ht hε) (hf R (by linarith) c hc)
  rwa [← mul_assoc] at h2

/-- **Proposition 19.2 (`p:S`)**: contractions of the pairs of shells and of bottom sets over thin
convex sets, if Theorem 19.1 is known for the types of smaller depth. -/
theorem propositionS {τ : 𝒮.Ty} (hk : (𝒮.T τ).kind ≠ .regular) (constants : 𝒮.Constants)
    (lipschitz : 𝒮.Lipschitz) (topology : 𝒮.Topology) (covers : 𝒮.Covers) (cores : 𝒮.UnitCores)
    {R : 𝒮.Ty → ℝ} (hR : 𝒮.KnownBelow R τ) : 𝒮.PropositionS τ := by
  obtain ⟨-, k2, k3, -, -, -, k6⟩ := constants τ
  obtain ⟨η₁, hη₁, hcov⟩ := covers R τ hk
  obtain ⟨η₂, hη₂, hcor⟩ := exists_loss_of_core hk constants lipschitz topology cores
  refine ⟨min η₁ η₂, by positivity, fun a ha u₁ u₂ u₃ u₄ h1 h12 h23 h34 h4 => ?_⟩
  obtain ⟨F, e₀, R₁, C₁, hF, he, hcov⟩ := hcov a ha u₁ u₂ u₃ u₄ h1 h12 h23 h34 h4
  obtain ⟨R₂, hcor⟩ := hcor a ha u₃ u₄ (by linarith) h34 h4
  refine ⟨max 1 (max R₁ R₂), fun Rτ hRτ ε hε => ?_⟩
  have hR1 : 1 ≤ Rτ := (le_max_left _ _).trans hRτ
  have hR2 : R₁ ≤ Rτ := ((le_max_left _ _).trans (le_max_right _ _)).trans hRτ
  obtain ⟨C, hC⟩ := exists_loss_of_cover hR hF he C₁ hε
  obtain ⟨C', hC'⟩ := hcor Rτ (((le_max_right _ _).trans (le_max_right _ _)).trans hRτ) ε hε
  refine ⟨max C C', fun c hc s hs hs' Dm Dp hD hsHat => ?_⟩
  obtain ⟨hr, hrt, -⟩ := k6 c hc
  have hs0 : 0 < s := by linarith
  have hst : s ≤ c.t := (hs'.trans (mul_le_of_le_one_left hr.le k3)).trans hrt
  have hX : 0 ≤ (c.t / s) ^ ε := Real.rpow_nonneg (div_nonneg (hs0.le.trans hst) hs0.le) _
  obtain ⟨hsh, hbo⟩ := hcov c hc s (hR2.trans hs) hs' Dm Dp (hD.mono (min_le_left _ _) hs0.le)
    fun y hy => (le_max_left _ _).trans (hsHat y hy)
  refine ⟨(hC s c.t hs0 hst _ (fun _ _ hL h => h.mono_loss hs0.le hL) hsh).mono_loss hs0.le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hX), fun hbot => ?_⟩
  by_cases hσ : ∀ y ∈ Dp, s / (16 * (𝒮.T τ).A₂) ≤ c.σ y
  · exact (hC s c.t hs0 hst _ (fun _ _ hL h => h.mono_loss hs0.le hL) (hbo hσ)).mono_loss hs0.le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
  · push Not at hσ
    exact (hC' c hc s hs hs' Dm Dp (hD.mono (min_le_right _ _) hs0.le) hbot hσ).mono_loss hs0.le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hX)

end Setting

end LeanBridge.Induction
