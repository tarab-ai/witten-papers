/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Claim 1.1: the criterion for the vanishing of a coclosed form in `L²` (Lemma 2.1 of the paper on Sen's
conjecture), for differential forms on a Riemannian manifold.
-/
import LeanBridge.Mixed
import LeanCore.Criterion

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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- A weakly coclosed form in `L²` is coclosed in the sense of `lean-core`. -/
theorem coclosed_single (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [CompleteSpace F] (L : MeasurableFrame I M) {α : Form I M F (n + 1)}
    (hα : MemLpForm I α 2 (riemannianVolume I M))
    (hco : MHasWeakCodiff I univ (riemannianVolume I M) α (0 : Form I M F n)) :
    LeanCore.Coclosed (mixedCalculus 𝕜 L) (single L α) := by
  intro β θ hβc hβ hθ h
  have h1 := integral_formInner_eq_of_mhasWeakCodiff 𝕜 hco (hα.locMemLpFormOn univ) .zero (h.deriv n)
    (memLpForm_part L hβ n) (memLpForm_part L hθ (n + 1)) hβc (Eventually.of_forall fun x hx => by
      rw [part_congr L (v := 0) (image_eq_zero_of_notMem_tsupport hx), part_zero]; rfl)
  simp only [inner_single]
  have h2 : ∀ x, formInner 𝕜 (α x) (part L θ (n + 1) x) =
      starRingEnd 𝕜 (formInner 𝕜 (part L θ (n + 1) x) (α x)) := fun x => (formInner_conj_symm _ _).symm
  simp only [h2]
  rw [integral_conj, h1]
  simp

/-- **Claim 1.1.** `M` is a Riemannian manifold, which need not be complete, and `α` is a form in `L²`
with `δα = 0`. Suppose that there are functions `χ_j` with compact support and values in `[0,1]`, which
converge to `1` pointwise, with `|dχ_j| ≤ C/s_j`, and forms `e_j` near `supp χ_j` with `α = de_j`, with
norm at most `C s_j` over `D_j`, where `dχ_j = 0` outside `D_j`, and that the norm of `α` over `D_j` tends
to zero. Then `α = 0`. -/
theorem criterion [CompleteSpace F] {α : Form I M F (n + 1)}
    (hα : MemLpForm I α 2 (riemannianVolume I M))
    (hco : MHasWeakCodiff I univ (riemannianVolume I M) α (0 : Form I M F n))
    {C : ℝ} {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) {χ : ℕ → M → ℝ}
    (hχ : ∀ j, MLocallyLipschitzOn I univ (χ j)) (hcomp : ∀ j, HasCompactSupport (χ j))
    (h01 : ∀ j x, χ j x ∈ Icc (0 : ℝ) 1) (hlim : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (hslope : ∀ j x, ‖mvfderiv I (χ j) x‖ ≤ C / s j)
    {D : ℕ → Set M} (hDsub : ∀ j, D j ⊆ tsupport (χ j))
    (hD : ∀ j, ∀ x ∉ D j, mvfderiv I (χ j) x = 0)
    {U : ℕ → Set M} (hsupp : ∀ j, tsupport (χ j) ⊆ U j) {e : ℕ → Form I M F n}
    (he : ∀ j, MHasWeakExtDeriv I (U j) (e j) α) (heL : ∀ j, InL2 (tsupport (χ j)) (e j))
    (heD : ∀ j, normOn (D j) (e j) ≤ ENNReal.ofReal (C * s j))
    (hαD : Tendsto (fun j => normOn (D j) α) atTop (𝓝 0)) :
    ∀ᵐ x ∂riemannianVolume I M, α x = 0 := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  have hD' : ∀ j, (riemannianVolume I M).restrict (D j) ≤
      (riemannianVolume I M).restrict (tsupport (χ j)) := fun j => Measure.restrict_mono (hDsub j) le_rfl
  have h := LeanCore.criterion (mixedCalculus ℝ L) (memLp_single L hα) (coclosed_single ℝ L hα hco)
    (le_max_right C 0) hs hχ hcomp h01 hlim hDsub
    (fun j x hx => mixedWedge_eq_zero ℝ L (hD j x hx))
    (fun j x => (hslope j x).trans (div_le_div_of_nonneg_right (le_max_left C 0) (hs j).le))
    (fun j => (he j).isOpen) hsupp (fun j => MixedWeakExtDeriv.of_single L (he j))
    (fun j => memLp_single L (heL j))
    (fun j => by
      rw [LeanCore.N2, eLpNorm_single L ((heL j).aestronglyMeasurable.mono_measure (hD' j))]
      exact (heD j).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (hs j).le)))
    (hαD.congr fun j => by
      rw [LeanCore.N2, eLpNorm_single L (hα.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
      rfl)
  filter_upwards [h] with x hx
  have h1 := part_congr L (v := 0) (n := n + 1) hx
  rwa [part_single, part_zero] at h1

end LeanBridge
