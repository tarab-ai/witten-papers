/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Claim 1.3: telescoping (Lemma 5.13 of the paper on Sen's conjecture) for differential forms on a Riemannian
manifold, and the functions of Lemma 5.12.

`r` is the coarse position `|Z|`. It need not be continuous; all that is used is
`|r x - r y| ≤ C (1 + dist x y)`, which is Lemma 3.8 (b) of the paper.
-/
import LeanBridge.Mixed
import LeanCore.Telescope
import Geomlib.Analysis.CoarseLipschitz

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- A cut-off function `χ(g)`, for a Lipschitz function `g` near `r`. -/
theorem exists_cutoff_of_lipschitz {r g : M → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    (hgr : ∀ x, r x - C ≤ g x ∧ g x ≤ r x) {a b : ℝ} (hab : a + C < b) :
    ∃ χ : M → ℝ, MLocallyLipschitzOn I univ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, r x ≤ a → χ x = 0) ∧
      (∀ x, b ≤ r x → χ x = 1) ∧ (∀ x, ‖mvfderiv I χ x‖ ≤ C / (b - C - a)) ∧
        ∀ x y, g x = g y → χ x = χ y := by
  have hab' : a < b - C := by linarith
  have h1 := (Real.lipschitzWith_clampCutoff hab').comp hg
  refine ⟨fun x => 1 - Real.clampCutoff a (b - C) (g x), ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_, fun x y hxy => by simp only [hxy]⟩
  · exact (MLocallyLipschitzOn.const 1).sub
      (h1.locallyLipschitz.locallyLipschitzOn (s := univ)).mlocallyLipschitzOn
  · exact sub_nonneg.2 (Real.clampCutoff_le_one _ _ _)
  · exact sub_le_self _ (Real.clampCutoff_nonneg _ _ _)
  · exact sub_eq_zero.2 (Real.clampCutoff_of_le hab' ((hgr x).2.trans hx)).symm
  · exact (congrArg (1 - ·) (Real.clampCutoff_of_ge hab' (by linarith [(hgr x).1]))).trans (sub_zero 1)
  · rw [mvfderiv_const_sub, norm_neg]
    refine (h1.norm_mvfderiv_le x).trans_eq ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (one_div_pos.2 (sub_pos.2 hab')).le, one_div_mul_eq_div]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- **Lemma 5.12 of the paper**, with a constant: it is a consequence of the estimate for `r`. -/
theorem exists_cutoff_of_coarse {r : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) {a b : ℝ} (hab : a + C < b) :
    ∃ χ : M → ℝ, MLocallyLipschitzOn I univ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, r x ≤ a → χ x = 0) ∧
      (∀ x, b ≤ r x → χ x = 1) ∧ ∀ x, ‖mvfderiv I χ x‖ ≤ C / (b - C - a) := by
  lift C to ℝ≥0 using hC
  obtain ⟨g, hg, hgr⟩ := exists_lipschitzWith_of_abs_sub_le hr
  obtain ⟨χ, h1, h2, h3, h4, h5, -⟩ := exists_cutoff_of_lipschitz (I := I) hg hgr hab
  exact ⟨χ, h1, h2, h3, h4, h5⟩

section

open LeanCore.Telescope

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The functions `χ_i` of Lemma 5.13. -/
theorem exists_cutoffs {r : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) {t₀ : ℝ} (h0 : 0 < t₀) (ht : 200 * C ≤ t₀) :
    ∃ χ : ℕ → M → ℝ, ∀ i, MLocallyLipschitzOn I univ (χ i) ∧ (∀ x, χ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, r x ≤ 1.6 * t t₀ i → χ i x = 0) ∧ (∀ x, 2.5 * t t₀ i ≤ r x → χ i x = 1) ∧
      ∀ x, ‖mvfderiv I (χ i) x‖ ≤ 2 * C / t t₀ i := by
  have h : ∀ i, ∃ χ : M → ℝ, MLocallyLipschitzOn I univ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, r x ≤ 1.6 * t t₀ i → χ x = 0) ∧ (∀ x, 2.5 * t t₀ i ≤ r x → χ x = 1) ∧
      ∀ x, ‖mvfderiv I χ x‖ ≤ 2 * C / t t₀ i := fun i => by
    have h1 := t_pos h0 i
    have h2 := t_ge h0 i
    obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_cutoff_of_coarse (I := I) hC hr
      (a := 1.6 * t t₀ i) (b := 2.5 * t t₀ i) (by linarith)
    refine ⟨χ, c1, c2, c3, c4, fun x => (c5 x).trans ?_⟩
    rw [div_le_div_iff₀ (by linarith) h1]
    nlinarith
  choose χ hχ using h
  exact ⟨χ, hχ⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- **Claim 1.3, telescoping, with the values on the shells.** As in `telescoping`; besides, `e'` is
equal to `e_i` at the points with `1.25 t_i ≤ r ≤ 1.6 t_i`. -/
theorem telescoping_shell [CompleteSpace F] {r : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) {t₀ : ℝ} (h0 : 0 < t₀) (ht : 200 * C ≤ t₀) {J : ℕ∞}
    {θ : Form I M F (n + 1)} {e : ℕ → Form I M F n} {B : ℕ → ℝ≥0∞}
    (he : ∀ i : ℕ, (i : ℕ∞) ≤ J → MHasWeakExtDeriv I (Ai r t₀ i) (e i) θ)
    (hz : ∀ i : ℕ, (i : ℕ∞) < J → HasPrimitive (Oi r t₀ i) (B i) (e i - e (i + 1))) :
    ∃ e' : Form I M F n, MHasWeakExtDeriv I (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i) e' θ ∧
      (∀ i : ℕ, (i : ℕ∞) ≤ J → ∀ x, 1.25 * t t₀ i ≤ r x → r x ≤ 1.6 * t t₀ i → e' x = e i x) ∧
      ∀ i : ℕ, (i : ℕ∞) ≤ J → normOn (Ai r t₀ i) e' ≤ ENNReal.ofReal (2 + 2 * C) *
        ∑ j ∈ Finset.Icc (i - 2) (i + 2), ((if (j : ℕ∞) ≤ J then normOn (Ai r t₀ j) (e j) else 0) +
          if (j : ℕ∞) < J then normOn (Oi r t₀ j) (e j - e (j + 1)) + ENNReal.ofReal (t t₀ j)⁻¹ * B j
          else 0) := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  obtain ⟨χ, hχ⟩ := exists_cutoffs (I := I) hC hr h0 ht
  have hχ' : CutOffs (mixedCalculus (F := F) ℝ L) r t₀ χ (2 * C) :=
    ⟨fun i => (hχ i).1, fun i => (hχ i).2.1, fun i => (hχ i).2.2.1, fun i => (hχ i).2.2.2.1,
      fun i => (hχ i).2.2.2.2⟩
  have hO : ∀ i, IsOpen (Oi r t₀ i) := fun i => isOpen_interior
  -- the primitives of the differences
  have hex : ∀ i : ℕ, ∃ z, (i : ℕ∞) < J → MixedWeakExtDeriv L (Oi r t₀ i) z (single L (e i - e (i + 1))) ∧
      LeanCore.N2 (riemannianVolume I M) (Oi r t₀ i) z ≤ B i := fun i => by
    by_cases hi : (i : ℕ∞) < J
    · obtain ⟨z, h1⟩ := (hz i hi).exists_mixed L (hO i)
      exact ⟨z, fun _ => h1⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hzz using hex
  -- `r` changes by at most `2C` near a point
  have hjump : ∀ x, ∀ᶠ y in 𝓝 x, |r y - r x| ≤ 2 * C := fun x => by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    refine (hr y x).trans ?_
    have : dist y x < 1 := hy
    nlinarith
  obtain ⟨h1, h3, h2⟩ := LeanCore.Telescope.telescoping_eh hχ' h0 (by positivity) (Cr := 2 * C)
    (by linarith) hjump (I := J) (e := fun i => single L (e i)) (θ := single L θ)
    (fun i hi => MixedWeakExtDeriv.of_single L (he i hi)) (z := z) (fun i hi => by
      rw [← single_sub]; exact (hzz i hi).1)
  set ee := eh (mixedCalculus (F := F) ℝ L) r t₀ J (fun i => single L (e i)) z χ
  refine ⟨part L ee n, h1.part_of_single L, fun i hi x hx hx' => ?_, fun i hi => ?_⟩
  · rw [part_congr L (h3 i hi x hx hx'), part_single]
  have hA : Ai r t₀ i ⊆ ⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i := subset_iUnion₂_of_subset i hi subset_rfl
  refine (eLpNorm_part_le L ((h1.aestronglyMeasurable L).1.mono_measure
    (Measure.restrict_mono hA le_rfl)) 2 n).trans ((h2 i hi).trans ?_)
  refine mul_le_mul_right (Finset.sum_le_sum fun j _ => add_le_add ?_ ?_) _
  · split_ifs with hj
    · rw [LeanCore.N2, eLpNorm_single L (aestronglyMeasurableForm_of_mhasWeakExtDeriv (he j hj)).1]
      exact le_rfl
    · exact le_rfl
  · split_ifs with hj
    · refine add_le_add ?_ (mul_le_mul_right (hzz j hj).2 _)
      have h3 := ((hzz j hj).1.aestronglyMeasurable L).2
      have h4 := (aestronglyMeasurable_iff_part L).1 h3 n
      rw [part_single] at h4
      rw [← single_sub, LeanCore.N2, eLpNorm_single L h4]
      exact le_rfl
    · exact le_rfl

/-- **Claim 1.3, telescoping.** `A_i` and `O_i` are the interiors of `{t_i/2 < r < 4 t_i}` and
`{√2 t_i < r < 2√2 t_i}`, `t_i = 2^i t₀`; `t₀` is large, `t₀ ≥ 200 C`, and `J` may be infinite.
If `θ = de_i` on `A_i`, and if `e_i - e_{i+1}` has on `O_i` a primitive of norm at most `B_i`, then `θ` has a primitive `e'` on the union of the `A_i`,
with a bound for its norm over `A_i`. In degree 0 the assumption means `e_i = e_{i+1}` on `O_i`. -/
theorem telescoping [CompleteSpace F] {r : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) {t₀ : ℝ} (h0 : 0 < t₀) (ht : 200 * C ≤ t₀) {J : ℕ∞}
    {θ : Form I M F (n + 1)} {e : ℕ → Form I M F n} {B : ℕ → ℝ≥0∞}
    (he : ∀ i : ℕ, (i : ℕ∞) ≤ J → MHasWeakExtDeriv I (Ai r t₀ i) (e i) θ)
    (hz : ∀ i : ℕ, (i : ℕ∞) < J → HasPrimitive (Oi r t₀ i) (B i) (e i - e (i + 1))) :
    ∃ e' : Form I M F n, MHasWeakExtDeriv I (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i) e' θ ∧
      ∀ i : ℕ, (i : ℕ∞) ≤ J → normOn (Ai r t₀ i) e' ≤ ENNReal.ofReal (2 + 2 * C) *
        ∑ j ∈ Finset.Icc (i - 2) (i + 2), ((if (j : ℕ∞) ≤ J then normOn (Ai r t₀ j) (e j) else 0) +
          if (j : ℕ∞) < J then normOn (Oi r t₀ j) (e j - e (j + 1)) + ENNReal.ofReal (t t₀ j)⁻¹ * B j
          else 0) :=
  let ⟨e', h1, _, h2⟩ := telescoping_shell hC hr h0 ht he hz
  ⟨e', h1, h2⟩

end

end LeanBridge
