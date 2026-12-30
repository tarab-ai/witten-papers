/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Example for claim 1.4: the hypotheses of `lemma_5_3` hold for a ball `B` in a Euclidean space with
the group `{1, -1}`, for the constant chain `W j = B` and the function `K = 1` (so `a = 0`).
  * `exists_chain_ball`  the hypotheses
  * `kunneth_ball`       the lemma for this ball, for every manifold `N` as the first factor
-/
import Geomlib.Hodge.BoundedPairExamples
import Geomlib.Hodge.EquivariantExamples
import LeanBridge.KunnethSen

open Set Filter MeasureTheory Module Bundle LpForm Metric
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.KunnethBall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {r : ℝ}

attribute [local instance] HodgeExamples.contMDiffConstSMul_units

/-- The volume of the ball. -/
local notation "volB" => Measure.restrict volume (ball (0 : V) r)

/-- The complexes of the example: even forms in `L²` on the ball. -/
local notation "Even" => twisted 𝓘(ℝ, V) (graphOf (1 : ℤˣ →* ℂ))

theorem mapsTo_ball (γ : ℤˣ) : MapsTo (fun x : V => γ • x) (ball 0 r) (ball 0 r) := by
  intro x hx
  rcases Int.units_eq_one_or γ with rfl | rfl
  · simpa using hx
  · simpa [Units.neg_smul] using hx

theorem isIsometricAction_volume : IsIsometricAction 𝓘(ℝ, V) (volume : Measure V)
    (scalarRepresentation ℂ (1 : ℤˣ →* ℂ)) := by
  have h := HodgeExamples.isIsometricAction_neg (V := V) (F := ℝ)
    (τ := scalarRepresentation ℝ (1 : ℤˣ →* ℝ)) (by simp)
  exact ⟨h.norm_mfderiv, h.map_eq, by simp⟩

theorem isIsometricAction_ball : IsIsometricAction 𝓘(ℝ, V) volB
    (scalarRepresentation ℂ (1 : ℤˣ →* ℂ)) :=
  isIsometricAction_volume.restrict measurableSet_ball mapsTo_ball

theorem isLocallyHaarOn_ball : IsLocallyHaarOn 𝓘(ℝ, V) (ball (0 : V) r) volB :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict isOpen_ball (subset_univ _)

theorem memLpForm_one : MemLpForm 𝓘(ℝ, V) (mzeroForm 𝓘(ℝ, V) fun _ : V => (1 : ℂ)) 2 volB := by
  have : IsFiniteMeasure volB := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact memLpForm_mzeroForm_iff.2 (memLp_const 1)

variable (V r) in
/-- The function 1 on the ball, as a form of degree 0. -/
noncomputable def oneBall : LpForm 𝓘(ℝ, V) ℂ 0 2 volB := memLpForm_one.toLp

theorem coeFn_oneBall :
    ∀ᵐ x ∂volB, oneBall V r x = mzeroForm 𝓘(ℝ, V) (fun _ : V => (1 : ℂ)) x :=
  coeFn_toLp memLpForm_one

theorem oneBall_mem : oneBall V r ∈ Even volB 0 := by
  refine (mem_twisted_graphOf_iff isIsometricAction_ball).2 fun γ => ?_
  filter_upwards [coeFn_oneBall, (isIsometricAction_ball.measurePreserving
    γ).quasiMeasurePreserving.ae coeFn_oneBall] with x h2 h3
  rw [mpullbackForm, h2, h3, MonoidHom.one_apply, one_smul]
  ext v
  rfl

theorem closed_oneBall : MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) (oneBall V r) fun _ => 0 :=
  (MHasWeakExtDeriv.const isOpen_ball 1).congr_ae isLocallyHaarOn_ball subset_rfl
    (coeFn_oneBall.mono fun _ hx _ => hx.symm) (.of_forall fun _ _ => rfl)

theorem oneBall_ne_zero (hr : 0 < r) : oneBall V r ≠ 0 := by
  intro h
  have h1 : ∀ᵐ _ ∂volB, False := by
    filter_upwards [coeFn_oneBall (V := V) (r := r), coeFn_zero (I := 𝓘(ℝ, V)) (F := ℂ) (n := 0)
      (p := 2) (μ := volB)] with x h2 h3
    rw [h, h3] at h2
    exact one_ne_zero (congrArg (fun α : V [⋀^Fin 0]→L[ℝ] ℂ => α 0) h2).symm
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h1
  exact (measure_ball_pos volume (0 : V) hr).ne' h1

/-- A closed even function on the ball is a multiple of 1. -/
theorem exists_eq_smul_oneBall {θ : LpForm 𝓘(ℝ, V) ℂ 0 2 volB}
    (h : MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) θ fun _ => 0) : ∃ c : ℂ, θ = c • oneBall V r := by
  obtain ⟨c, hc⟩ := h.exists_ae_eq_const isLocallyHaarOn_ball subset_rfl
    (convex_ball 0 r).isPreconnected
  refine ⟨c, ext ?_⟩
  filter_upwards [hc, ae_restrict_mem measurableSet_ball, coeFn_oneBall, coeFn_smul c (oneBall V r)]
    with x h1 h2 h3 h4
  rw [h1 h2, h4, h3]
  exact ContinuousAlternatingMap.ext fun v => (mul_one c).symm

/-- The even closed forms of positive degree on the ball have even primitives, with one constant for
all degrees. -/
theorem exists_even_primitive (hr : 0 < r) : ∃ s : ℝ, 0 ≤ s ∧ ∀ n,
    ∀ θ ∈ Even volB (n + 1), MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) θ (fun _ => 0) →
      ∃ e ∈ Even volB n, MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) e θ ∧ ‖e‖ ≤ s * ‖θ‖ := by
  have hμ := isLocallyHaarOn_ball (V := V) (r := r)
  choose C hC using HodgeExamples.exists_primitive_eLpNorm_le_ball V ℂ hr
  refine ⟨∑ n ∈ Finset.range (finrank ℝ V), (C n : ℝ), by positivity, fun n θ hθ h => ?_⟩
  by_cases hn : finrank ℝ V < n + 1
  · refine ⟨0, zero_mem _, ?_, by rw [norm_zero]; positivity⟩
    rw [eq_zero_of_finrank_lt hn θ]
    exact (mem_weakGraph_iff (𝕜 := ℂ) hμ).1 (zero_mem _)
  obtain ⟨v, hv, h1, h2⟩ := hC n θ θ.memLpForm h
  have h3 : MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) hv.toLp θ := h1.congr_ae hμ subset_rfl
    ((coeFn_toLp hv).mono fun x hx _ => hx.symm) (.of_forall fun _ _ => rfl)
  have h4 := isIsometricAction_ball.mean_mem_graph_extDeriv hμ mapsTo_ball
    ((mem_graph_extDeriv_iff (𝕜 := ℂ) hμ).2 h3)
  rw [twisted_graphOf_eq_invariants isIsometricAction_ball] at hθ
  rw [isIsometricAction_ball.mean_eq_self hθ] at h4
  refine ⟨_, (twisted_graphOf_eq_invariants isIsometricAction_ball).ge
    (isIsometricAction_ball.mean_mem_invariants _), (mem_graph_extDeriv_iff (𝕜 := ℂ) hμ).1 h4, ?_⟩
  have h5 : ‖hv.toLp‖ ≤ C n * ‖θ‖ := by
    rw [norm_toLp, norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      θ.memLpForm.memLp_formNorm.eLpNorm_ne_top) h2
  refine (isIsometricAction_ball.norm_mean_le _).trans (h5.trans ?_)
  have h6 : (C n : ℝ) ≤ ∑ n ∈ Finset.range (finrank ℝ V), (C n : ℝ) :=
    Finset.single_le_sum (f := fun n => (C n : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      (Finset.mem_range.2 (by lia))
  gcongr

/-- **The hypotheses of Lemma 5.3 hold for a ball** with the group `{1, -1}`, the constant chain and
`K = 1`, with one constant `s` for all lengths `m`. -/
theorem exists_chain_ball (hr : 0 < r) : ∃ s : ℝ, ∀ m, Chain (1 : ℤˣ →* ℂ) volB m
    (fun _ => ball 0 r) (oneBall V r) 1 ‖oneBall V r‖ s := by
  obtain ⟨s, hs, hp⟩ := exists_even_primitive (V := V) hr
  -- the restriction to the same ball changes nothing
  have h0 : ∀ ν : Measure V, ν = volB → ∀ hle : ν ≤ volB,
      (∀ θ ∈ Even ν 0, MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) θ (fun _ => 0) →
        ∃ c : ℂ, θ = c • ofMeasureLE ℂ hle (oneBall V r) ∧ ‖c‖ * ‖oneBall V r‖ = ‖θ‖) ∧
      (∀ n, ∀ θ ∈ Even ν (n + 1), MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) θ (fun _ => 0) →
        ∃ e ∈ Even ν n, MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) e θ ∧ ‖e‖ ≤ s * ‖θ‖) ∧
      ofMeasureLE ℂ hle (oneBall V r) ≠ 0 := by
    rintro ν rfl hle
    rw [ofMeasureLE_self]
    refine ⟨fun θ _ h => ?_, hp, oneBall_ne_zero hr⟩
    obtain ⟨c, rfl⟩ := exists_eq_smul_oneBall h
    exact ⟨c, rfl, (norm_smul c _).symm⟩
  have h1 : (volB).restrict (ball (0 : V) r) = volB := by
    rw [Measure.restrict_restrict measurableSet_ball, inter_self]
  obtain ⟨h2, h3, h4⟩ := h0 _ h1 Measure.restrict_le_self
  refine ⟨s, fun m => ⟨⟨zero_le_one, norm_pos_iff.2 (oneBall_ne_zero hr), hs⟩, isLocallyHaarOn_ball,
    fun _ => isOpen_ball, monotone_const, isIsometricAction_ball, fun γ _ => mapsTo_ball γ,
    oneBall_mem, closed_oneBall, .inr fun _ => h4, fun j _ θ hθ h => ?_,
    fun j _ n hn θ hθ h => ?_⟩⟩
  · obtain ⟨c, h5, h6⟩ := h2 θ hθ h
    refine ⟨c, (h6.trans (one_mul _).symm).le, sub_eq_zero.2 ?_⟩
    rw [← h5]
    exact ofMeasureLE_self θ
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨e, h5, h6, h7⟩ := h3 n θ hθ h
    refine ⟨e, h5, ?_, by rwa [one_mul]⟩
    have h8 := ofMeasureLE_self (𝕜 := ℂ) θ
    exact h8.symm ▸ h6

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [SecondCountableTopology N] [RiemannianBundle (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun z : N × V => TangentSpace (J.prod 𝓘(ℝ, V)) z)]
  [IsContinuousRiemannianBundle (E' × V) (fun z : N × V => TangentSpace (J.prod 𝓘(ℝ, V)) z)]
  {Γ' : Type*} [Group Γ'] [MulAction Γ' N] [ContMDiffConstSMul J ∞ Γ' N] {χ' : Γ' →* ℂ}
  {ν : Measure N} {O : Set N}

/-- **Lemma 5.3 for the ball**: a closed form `θ` in `L²` on `O × B`, even in `B` and with a
character `χ'` in `O`, is `κ + d e` with a closed form `κ` on `O`; the bounds do not depend on `O`,
on the metric of `N` or on the degree. A product metric as in the hypotheses exists for every `N`,
see `exists_isProdMetric`. -/
theorem kunneth_ball (hr : 0 < r) (hg : IsProdMetric J N 𝓘(ℝ, V) V) (hν : IsLocallyHaarOn J O ν)
    (hΓ' : IsIsometricAction J ν (scalarRepresentation ℂ χ')) : ∃ s : ℝ, ∀ (q : ℕ)
      (hle : ν.prod ((volB).restrict (ball (0 : V) r)) ≤ ν.prod volB)
      (hB : IsLocallyHaarOn 𝓘(ℝ, V) (ball (0 : V) r) ((volB).restrict (ball 0 r))),
      ∀ θ ∈ twisted (J.prod 𝓘(ℝ, V)) (prodGraph (1 : ℤˣ →* ℂ) χ') (ν.prod volB) (0 + q),
        MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ ball (0 : V) r) θ (fun _ => 0) →
        ∃ κ ∈ twisted J (graphOf χ') ν q, MHasWeakExtDeriv J O κ (fun _ => 0) ∧
          ‖oneBall V r‖ * ‖κ‖ ≤ ‖θ‖ ∧
          ExactWithin (J.prod 𝓘(ℝ, V)) (twisted (J.prod 𝓘(ℝ, V)) (prodGraph (1 : ℤˣ →* ℂ) χ') _)
            (O ×ˢ ball (0 : V) r) (s * ‖θ‖) _ (ofMeasureLE ℂ hle θ -
              wedgeProd hg hν hB κ (ofMeasureLE ℂ Measure.restrict_le_self (oneBall V r))) := by
  obtain ⟨s, hs⟩ := exists_chain_ball (V := V) hr
  refine ⟨s, fun q hle hB θ hθ hc => ?_⟩
  simpa only [one_mul] using lemma_5_3 (hs _) hg hν hΓ' le_rfl hle hθ hc

end LeanBridge.KunnethBall
