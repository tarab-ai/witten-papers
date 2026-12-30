/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.ExtDeriv
import Geomlib.Operators.MetricChange

/-!
# Change of the metric for `L²` forms

`LinearPMap.metricChange_spec` for the complex of the `L²` forms with the weak exterior derivative.
If a second metric is near the first one, then its inner product on the `L²` forms of degree `n` is
`⟪T n ·, ·⟫` with a bounded operator `T n` near `1`, given by a linear map in every fibre. Nothing
is supposed on the derivatives of the second metric.

## Main result

* `LpForm.exists_change_of_metric`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold ENNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {μ : Measure M} {O : Set M}
  {n : ℕ}

/-- **Change of the metric for `L²` forms.** Let `T₀`, `T₁` be bounded operators on the forms of
degree `n` and `n + 1` which differ from `1` by at most `ε ≤ 1 / 2`. Let `u` be a form with
`d u = w`, and let `v` be its codifferential for the inner products `⟪T₀ ·, ·⟫`, `⟪T₁ ·, ·⟫`. Then
there is a form `u''` with the same differential, `‖u - u''‖ ≤ ε ‖u‖`, whose codifferential `v'` for
the old inner products exists, with `‖v'‖ ≤ 2 ‖v‖ + ε ‖u‖`. -/
theorem LpForm.exists_change_of_metric (hμ : IsLocallyHaarOn I O μ)
    {T₀ : LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ}
    {T₁ : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F (n + 1) 2 μ} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h₀ : ‖T₀ - ContinuousLinearMap.id 𝕜 _‖ ≤ ε) (h₁ : ‖T₁ - ContinuousLinearMap.id 𝕜 _‖ ≤ ε)
    {u : LpForm I F (n + 1) 2 μ} {v : LpForm I F n 2 μ} {w : LpForm I F (n + 2) 2 μ}
    (hv : (u, v) ∈ (extDeriv I F n 2 μ O 𝕜).adjointFor T₀ T₁) (hw : MHasWeakExtDeriv I O u w) :
    ∃ u'' : LpForm I F (n + 1) 2 μ, ∃ v', ‖u - u''‖ ≤ ε * ‖u‖ ∧ MHasWeakExtDeriv I O u'' w ∧
      (u'', v') ∈ (extDeriv I F n 2 μ O 𝕜)†.graph ∧ ‖v'‖ ≤ 2 * ‖v‖ + ε * ‖u‖ := by
  obtain ⟨h1, h2, h3⟩ := LinearPMap.metricChange_spec (B := extDeriv I F (n + 1) 2 μ O 𝕜)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) hε h₀ h₁ u
  obtain ⟨v', h4, h5⟩ := h3 v hv
  exact ⟨_, v', h1, (mem_graph_extDeriv_iff hμ).1 (h2 w ((mem_graph_extDeriv_iff hμ).2 hw)), h4, h5⟩

namespace LpForm

/-- An example: inner products which are multiplied by different numbers `a` and `b` in the two
degrees, as for the metric `r ² g` with a constant `r`. The codifferential is multiplied by
`b / a`. -/
example (hμ : IsLocallyHaarOn I O μ) {a b ε : ℝ} (hε : ε ≤ 1 / 2) (ha : |a - 1| ≤ ε)
    (hb : |b - 1| ≤ ε) {u : LpForm I F (n + 1) 2 μ} {z : LpForm I F n 2 μ}
    {w : LpForm I F (n + 2) 2 μ} (hz : (u, z) ∈ (extDeriv I F n 2 μ O 𝕜)†.graph)
    (hw : MHasWeakExtDeriv I O u w) :
    ∃ u'' : LpForm I F (n + 1) 2 μ, ∃ v', ‖u - u''‖ ≤ ε * ‖u‖ ∧ MHasWeakExtDeriv I O u'' w ∧
      (u'', v') ∈ (extDeriv I F n 2 μ O 𝕜)†.graph ∧
      ‖v'‖ ≤ 2 * ‖((b / a : ℝ) : 𝕜) • z‖ + ε * ‖u‖ := by
  have key {X : Type _} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {c : ℝ} (hc : |c - 1| ≤ ε) :
      ‖(c : 𝕜) • ContinuousLinearMap.id 𝕜 X - ContinuousLinearMap.id 𝕜 X‖ ≤ ε := by
    have h1 : (c : 𝕜) • ContinuousLinearMap.id 𝕜 X - ContinuousLinearMap.id 𝕜 X =
        ((c - 1 : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 X := by
      rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    rw [h1]
    refine (norm_smul_le _ _).trans ?_
    rw [RCLike.norm_ofReal]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans hc
  have ha0 : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 fun h => by
    rw [h, zero_sub, abs_neg, abs_one] at ha
    linarith
  refine exists_change_of_metric hμ hε (T₀ := (a : 𝕜) • ContinuousLinearMap.id 𝕜 _)
    (T₁ := (b : 𝕜) • ContinuousLinearMap.id 𝕜 _) (key ha) (key hb) ?_ hw
  have h2 := Submodule.smul_mem _ (b : 𝕜) hz
  have h3 : (a : 𝕜) • ((b / a : ℝ) : 𝕜) • z = (b : 𝕜) • z := by
    rw [smul_smul, RCLike.ofReal_div, mul_div_cancel₀ _ ha0]
  change ((b : 𝕜) • u, (a : 𝕜) • ((b / a : ℝ) : 𝕜) • z) ∈
    (extDeriv I F n 2 μ O 𝕜)†.graph
  rw [h3]
  exact h2

end LpForm
