/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Claim 4.14: Hausel's conjecture in odd degree (Theorem 1.1 of the paper) from Theorem 21.1 and the theorems of
Hitchin and Hausel, for the differential forms of a Riemannian manifold.
-/
import LeanBridge.Cutoff
import LeanBridge.Degrees
import LeanBridge.Harmonic
import LeanCore.HauselOdd

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### Dimension 0 -/

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] in
/-- In dimension 0 every form is smooth. -/
theorem contMDiffFormOn_of_finrank_eq_zero (h : finrank ℝ E = 0) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (ω : Form I M F n) (U : Set M) : ContMDiffFormOn I ∞ ω U := by
  have := finrank_zero_iff.1 h
  intro e _
  rw [show formInChart I e ω = fun _ => formInChart I e ω 0 from
    funext fun y => congrArg _ (Subsingleton.elim y 0)]
  exact contDiffOn_const

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- If `M` has dimension 0 and the map `H_c^0(M) → H^0(M)` is zero, then every form of degree 0 is zero
(`M` is empty). -/
theorem eq_zero_of_finrank_eq_zero (h : finrank ℝ E = 0)
    (hausel : ∀ c : DeRhamCohomologyCompact I ℂ 0 ℂ (univ : Set M),
      DeRhamCohomologyCompact.toDeRhamCohomologyOn isOpen_univ c = 0) (ω : Form I M ℂ 0) : ω = 0 := by
  classical
  funext x
  let η : Form I M ℂ 0 := fun y => if y = x then ω y else 0
  have h1 : η ∈ compactClosedForms I ℂ 0 ℂ (univ : Set M) := by
    refine ⟨⟨contMDiffFormOn_of_finrank_eq_zero h η univ, ?_, subset_univ _⟩, form_eq_zero (by omega) _⟩
    refine isCompact_singleton (x := x) |>.of_isClosed_subset (isClosed_formSupport η)
      (closure_minimal (fun y hy => ?_) isClosed_singleton)
    by_contra h2
    exact hy (ite_eq_right h2)
  have h2 := hausel (.mk ⟨η, h1⟩)
  rw [DeRhamCohomologyCompact.toDeRhamCohomologyOn_mk, DeRhamCohomologyOn.mk_eq_zero_iff] at h2
  exact (ite_eq_left rfl : η x = ω x).symm.trans (h2 x (mem_univ x))

/-! ### Two lemmas in positive degree -/

/-- If the map `H_c^n(M) → H^n(M)` is zero, then a closed form in `L²` with compact support is exact. -/
theorem isExactOn_of_hausel {n : ℕ} (hn : n ≠ 0) (hausel : ∀ c : DeRhamCohomologyCompact I ℂ n ℂ
      (univ : Set M), DeRhamCohomologyCompact.toDeRhamCohomologyOn isOpen_univ c = 0)
    {ζ : Form I M ℂ n} (hζ : MemLpForm I ζ 2 (riemannianVolume I M))
    (hd : MHasWeakExtDeriv I univ ζ (0 : Form I M ℂ (n + 1))) {K : Set M} (hK : IsCompact K)
    (h0 : ∀ x ∉ K, ζ x = 0) : IsExactOn univ ζ := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨ω, g, hg, -, h1⟩ := DeRhamCohomologyCompact.exists_mhasWeakExtDeriv_sub ℂ hμ subset_rfl
    (hζ.locMemLpFormOn univ) hd hK (subset_univ K) (Eventually.of_forall fun x hx => h0 x hx.2)
  have h2 := hausel (.mk ω)
  rw [DeRhamCohomologyCompact.toDeRhamCohomologyOn_mk, DeRhamCohomologyOn.mk_eq_zero_iff] at h2
  obtain ⟨-, v, h3, h4⟩ := (mem_locExact_iff_mem_exactForms (𝕜 := ℂ) hμ subset_rfl isOpen_univ
    ⟨ω.2.1.contMDiffFormOn, fun x _ => congrFun ω.2.2 x⟩).2 h2
  exact ⟨isOpen_univ, hζ.locMemLpFormOn univ, _, h3.add (hg.locMemLpFormOn univ),
    (h4.add h1).congr (fun _ _ => rfl) fun x _ => add_sub_cancel (ω.1 x) (ζ x)⟩

/-- The star of a weakly coclosed form is weakly closed. -/
theorem mhasWeakExtDeriv_formStar_of_mem_compactCoclosed {n l : ℕ} (hn : n ≠ 0)
    (hl : l + n = finrank ℝ E) {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {φ : LpForm I ℂ n 2 (riemannianVolume I M)}
    (hφ : φ ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M) univ ℂ n) :
    MHasWeakExtDeriv I univ (formStar o hl φ) (0 : Form I M ℂ (l + 1)) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 := (LpForm.mhasWeakCodiff_of_mem_graph hμ (LinearPMap.mem_ker_iff_mem_graph.1 hφ.2)).congr_ae
    (Eventually.of_forall fun _ _ => rfl) (LpForm.coeFn_zero.mono fun x hx _ => hx)
  have h2 := (mhasWeakCodiff_iff ho ((φ.memLpForm.locMemLpFormOn univ).mono_exponent hμ one_le_two)
    .zero hl).1 h1
  exact h2.congr (fun _ _ => rfl) fun x _ =>
    (congrArg _ (hodgeStar_zero (o x) _)).trans (smul_zero _)

/-! ### The theorem -/

/-- **Claim 4.14, Hausel's conjecture in odd degree**, from Theorem 21.1 and the theorems of Hitchin and
Hausel. `M` is an oriented Riemannian manifold of dimension `4N` with a smooth metric, `ϱ` is a proper
function with `|dϱ| ≤ 1` (it follows that `M` is complete). Then every square-integrable harmonic form on
`M`, of any degree, is zero. -/
theorem hausel_odd (hg : IsContDiffMetric I M ∞) {N : ℕ} (hN : 2 * N + 2 * N = finrank ℝ E)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} (ho : IsOrientationOn I o univ)
    {ϱ : M → ℝ} (hϱ : MLocallyLipschitzOn I univ ϱ) (hϱ1 : ∀ x, ‖mvfderiv I ϱ x‖ ≤ 1)
    (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R})
    -- Hitchin: square-integrable harmonic forms have the middle degree, and `*ω = (-1)^N ω`
    (hitchin : ∀ n ≠ 2 * N, ∀ ω : Form I M ℂ n, IsL2Harmonic ω → ω = 0)
    (hitchin' : ∀ ω : Form I M ℂ (2 * N), IsL2Harmonic ω → formStar o hN ω = (-1 : ℂ) ^ N • ω)
    -- Hausel: the map `H_c^{2N}(M) → H^{2N}(M)` is zero
    (hausel : ∀ c : DeRhamCohomologyCompact I ℂ (2 * N) ℂ (univ : Set M),
      DeRhamCohomologyCompact.toDeRhamCohomologyOn isOpen_univ c = 0)
    -- Theorem 21.1 of the paper
    (thm21 : ∃ C s₀ : ℝ, ∀ s ≥ s₀, ∀ (n : ℕ) (α : Form I M ℂ n),
      InL2 {x | s / 2 < ϱ x ∧ ϱ x < 4 * s} α → IsExactOn {x | s / 2 < ϱ x ∧ ϱ x < 4 * s} α →
      HasPrimitive {x | s < ϱ x ∧ ϱ x < 2 * s}
        (ENNReal.ofReal (C * s) * normOn {x | s / 2 < ϱ x ∧ ϱ x < 4 * s} α) α)
    {n : ℕ} {ω : Form I M ℂ n} (hω : IsL2Harmonic ω) : ω = 0 := by
  by_cases hn : n = 2 * N
  swap
  · exact hitchin n hn ω hω
  subst hn
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · exact eq_zero_of_finrank_eq_zero (by omega) hausel ω
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hM : HasSmallCutoffs I M := hasSmallCutoffs_of_mlocallyLipschitzOn hϱ hϱ1 hϱc
  -- an oriented frame
  let o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E)) :=
    (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.orientation
  obtain ⟨L, hL⟩ := ho.exists_measurableFrame (by omega) o₀
  let W := mixedCalculus (F := ℂ) ℂ L
  let S := hodgeStarMixed (F := ℂ) ℂ L (m := 4 * N) (by omega) ho hL
  let Harm : (M → MixedFibre (finrank ℝ E) ℂ) → Prop := fun f =>
    ∃ ω : Form I M ℂ (2 * N), IsL2Harmonic ω ∧ ∀ᵐ x ∂riemannianVolume I M, f x = single L ω x
  have hset : LeanCore.HauselOdd.Setting W (degreePart (finrank ℝ E) ℂ ℂ) N S ϱ Harm := by
    refine ⟨exhaustion ℂ L hϱ hϱ1 hϱc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro f - ⟨η, h1, h2⟩
      obtain ⟨h3, h4⟩ := (closed_and_coclosed_single_iff ℂ L h1.memLp).1 (h1.isClosedCoclosed hM hg)
      exact ⟨W.congr h3 (h2.mono fun x hx _ => hx.symm) (Eventually.of_forall fun _ _ => rfl),
        coclosed_congr ℂ L h4 (h2.mono fun x hx => hx.symm)⟩
    · rintro f - ⟨η, h1, h2⟩
      refine ⟨?_, h2.mono fun x hx => ?_⟩
      · filter_upwards [h2, hasDeg_single ℂ L η] with x h3 h4
        rwa [h3]
      · rw [hx]
        refine (starFibre_single ℂ L hL hN η x).trans ?_
        rw [hitchin' η h1]
        exact single_const_smul L _ η x
    · intro z z1 z2 z3 z4
      refine exactOn_of_hasDeg ℂ L z1 (fun K _ _ => LeanCore.memLp_iff_N2.1 (z2.restrict K)) ?_
      have h1 := z4.deriv (2 * N)
      rw [part_zero] at h1
      exact isExactOn_of_hausel (by omega) hausel (memLpForm_part L z2 _) h1 z3 fun x hx => by
        rw [part_congr L (v := 0) (image_eq_zero_of_notMem_tsupport hx), part_zero]; rfl
    · intro z z1 z2 z4
      have h1 := z4.deriv (2 * N)
      rw [part_zero] at h1
      obtain ⟨h, h2, h3, u, du, h4, h5⟩ := exists_decomposition ℂ L (memLpForm_part L z2 (2 * N)) h1
      obtain ⟨η, h6, h7⟩ := h2.exists_isL2Harmonic hg h3
      refine ⟨single L h, memLp_single L h3, ⟨η, h6, h7.mono fun x hx => single_congr L hx⟩, u, du, h4,
        h5.congr fun k => LeanCore.N2_congr ?_⟩
      rw [Measure.restrict_univ]
      filter_upwards [(hasDeg_iff ℂ L).1 z1] with x hx
      simp only [Pi.sub_apply, ← hx]
    · intro α a1 a2 a3 a4
      refine exactOn_of_hasDeg ℂ L a1 (fun K _ _ => LeanCore.memLp_iff_N2.1 (a2.restrict K)) ?_
      have h1 := (memLpForm_part L a2 (2 * N)).locMemLpFormOn univ
      refine isExactOn_of_mem_locExact ℂ ((LpForm.mem_locExact_iff hμ isOpen_univ h1).2 fun φ hφ => ?_)
      obtain ⟨K, hK, -, hφK⟩ : φ ∈ LpForm.compactlySupportedIn I ℂ (2 * N) 2 (riemannianVolume I M)
          univ ℂ := LpForm.compactCoclosed_le _ hφ
      -- the star of `φ`, set to zero outside `K`
      let z : M → MixedFibre (finrank ℝ E) ℂ := K.indicator (single L (formStar o hN φ))
      have hz : ∀ᵐ x ∂riemannianVolume I M, single L (formStar o hN φ) x = z x := by
        filter_upwards [hφK] with x hx
        by_cases hxK : x ∈ K
        · exact (indicator_of_mem hxK _).symm
        · refine Eq.trans ?_ (indicator_of_notMem hxK _).symm
          rw [single_congr L (η := 0) ((congrArg (hodgeStar (o x) hN) (hx hxK)).trans
            (hodgeStar_zero (o x) hN)), single_zero]
          rfl
      have h2 := φ.memLpForm.formStar ho (by simp) hN
      have h3 := a4 z ?_ ((memLp_congr_ae hz).1 (memLp_single L h2)) ?_ ?_
      · rw [← h3]
        refine integral_congr_ae ?_
        filter_upwards [hz, (hasDeg_iff ℂ L).1 a1] with x hx h5
        have h4 : S.st (single L φ x) = z x := (starFibre_single ℂ L hL hN φ x).trans hx
        simp only [← h4, LinearIsometry.inner_map_map]
        rw [h5, inner_single, part_single]
      · filter_upwards [hz, hasDeg_single ℂ L (formStar o hN φ)] with x h3 h4
        rwa [← h3]
      · exact HasCompactSupport.of_support_subset_isCompact hK support_indicator_subset
      · refine W.congr ?_ (hz.mono fun x hx _ => hx) (Eventually.of_forall fun _ _ => rfl)
        rw [← single_zero L (n := 2 * N + 1)]
        exact MixedWeakExtDeriv.of_single L
          (mhasWeakExtDeriv_formStar_of_mem_compactCoclosed (by omega) hN ho hφ)
    · obtain ⟨C, s₀, h⟩ := thm21
      refine ⟨(finrank ℝ E + 1) * max C 0, max s₀ 0, by positivity, fun s hs α b1 b2 b3 => ?_⟩
      have hc : Continuous ϱ := continuousOn_univ.1 hϱ.continuousOn
      have hU : IsOpen {x | s / 2 < ϱ x ∧ ϱ x < 4 * s} :=
        (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
      have hV : IsOpen {x | s < ϱ x ∧ ϱ x < 2 * s} :=
        (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
      have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
      have h1 := (exactOn_iff ℂ L hU fun K hK hKU => LeanCore.memLp_iff_N2.1
        (b1.mono_measure (Measure.restrict_mono hKU le_rfl))).1 b3
      obtain ⟨β, h2, h3⟩ := exists_primitive_of_forall ℂ L hV fun n =>
        h s ((le_max_left _ _).trans hs) n (part L α n) (memLpForm_part L b1 n) (h1 n)
      refine ⟨β, h2, h3.trans ?_⟩
      have h4 : ∀ k ∈ Finset.range (finrank ℝ E + 1), ENNReal.ofReal (C * s) *
          normOn {x | s / 2 < ϱ x ∧ ϱ x < 4 * s} (part L α k) ≤ ENNReal.ofReal (max C 0 * s) *
            LeanCore.N2 (riemannianVolume I M) {x | s / 2 < ϱ x ∧ ϱ x < 4 * s} α := fun k _ =>
        mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hs0))
          (eLpNorm_part_le L b1.aestronglyMeasurable 2 k)
      refine (Finset.sum_le_card_nsmul _ _ _ h4).trans_eq ?_
      have h5 : ((finrank ℝ E + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (finrank ℝ E + 1) := by
        rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
      rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc, h5, ← ENNReal.ofReal_mul (by positivity),
        mul_assoc]
  have h1 := LeanCore.HauselOdd.hausel_odd hset (memLp_single L hω.memLp)
    ⟨ω, hω, Eventually.of_forall fun _ => rfl⟩
  have h2 : ∀ᵐ x ∂riemannianVolume I M, x ∈ univ → ω x = (0 : Form I M ℂ (2 * N)) x := by
    filter_upwards [h1] with x hx _
    have h3 := part_congr L (v := 0) (n := 2 * N) hx
    rwa [part_single, part_zero] at h3
  exact funext fun x => (hω.smooth.of_le (by simp)).eqOn_of_ae_eq .zero hμ isOpen_univ subset_rfl h2 x
    (mem_univ x)

end LeanBridge
