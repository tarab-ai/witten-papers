/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The cut-off functions `χ(ϱ/s)` for a proper function `ϱ` with `|dϱ| ≤ 1`: all fields of the structure
`Exhaustion` of `lean-core`.
-/
import LeanBridge.Mixed
import LeanCore.HodgeTools
import Geomlib.Manifold.Complete.Cutoff

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (L : MeasurableFrame I M)

/-- The cut-off function `χ(ϱ/s)`, with the constant `2`. The function `ϱ` need not be differentiable. -/
theorem isCut_clampCutoff {ϱ : M → ℝ} (hϱ : MLocallyLipschitzOn I univ ϱ)
    (hϱ1 : ∀ x, ‖mvfderiv I ϱ x‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    LeanCore.IsCut (mixedCalculus (F := F) 𝕜 L) ϱ 2 s (Real.clampCutoff (5 / 4 * s) (7 / 4 * s) ∘ ϱ) := by
  have hab : 5 / 4 * s < 7 / 4 * s := by linarith
  refine ⟨MLocallyLipschitzOn.comp (Real.lipschitzWith_clampCutoff hab).locallyLipschitz hϱ,
    fun x => ⟨Real.clampCutoff_nonneg _ _ _, Real.clampCutoff_le_one _ _ _⟩,
    fun x hx => Real.clampCutoff_of_le hab hx, fun x hx => Real.clampCutoff_of_ge hab hx, fun x => ?_⟩
  refine (norm_mvfderiv_clampCutoff_comp_le_of_continuousAt hab
    ((continuousOn_univ.1 hϱ.continuousOn).continuousAt)).trans ?_
  rw [div_le_div_iff₀ (by linarith) hs]
  nlinarith [hϱ1 x]

/-- All fields of `Exhaustion`. -/
theorem exhaustion {ϱ : M → ℝ} (hϱ : MLocallyLipschitzOn I univ ϱ) (hϱ1 : ∀ x, ‖mvfderiv I ϱ x‖ ≤ 1)
    (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R}) :
    LeanCore.Exhaustion (mixedCalculus (F := F) 𝕜 L) ϱ :=
  ⟨continuousOn_univ.1 hϱ.continuousOn, hϱc, 2, two_pos, fun _ hs =>
    ⟨_, isCut_clampCutoff 𝕜 L hϱ hϱ1 hs⟩⟩

end LeanBridge
