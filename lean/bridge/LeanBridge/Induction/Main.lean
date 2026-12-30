/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): `Setting.theorem_19_1`. For all types of towers there are core sizes `R_τ`, not
smaller than given numbers, such that for every `ε > 0` the pairs of Theorem 19.1 have contractions
with the loss `C (t / s) ^ ε`, with one constant for all centres, boxes and sizes.

The proof is an induction over the depth of the towers (`Setting.exists_coreSizes`). For one type:

* all orders regular: `caseResult_regular`;
* no classes in `𝒦`: `caseResult_noK` (Step 1 of the paper);
* all zeros double: `caseResult_double` (Step 2);
* all orders even, some order at least 4: `caseResult_deep` (Step 3).

Before that come Proposition S (`propositionS`), the cells (`cellsExist`), the bounds (e:four)
(`fourBoundsStep`) and the contraction modulo `𝒦` (`quotientStep`).

What is assumed: the ten inputs `Constants`, …, `DeepZeros` of `Induction/Statement.lean`, each with
its number in the paper; `M` has an orientation `o` and the dimension `4 (n + δ)`. All of them hold
together in the example `S4` of `Induction/Example.lean`, to which the theorem is applied at the end
of this file; there is no type with zeros of the kinds of `RegularCells`, `DoubleZeros`, `DeepZeros`
in it.
-/
import LeanBridge.Induction.CellsExist
import LeanBridge.Induction.Double
import LeanBridge.Induction.Example
import LeanBridge.Induction.FourBounds
import LeanBridge.Induction.NoK
import LeanBridge.Induction.PropS

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace Setting

/-- **Theorem 19.1 (`t:ind`)** of the paper on Hausel's conjecture in odd degree: core sizes `R_τ`
for all types, and for every `ε > 0` one constant for each type, such that all pairs have
contractions with the loss `C (t / s) ^ ε`. The hypotheses are the inputs of the induction, each
with its number in the paper in `Induction/Statement.lean`. -/
theorem theorem_19_1 (𝒮 : Setting I M)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ)
    (hdim : ∀ τ, finrank ℝ E = 4 * ((𝒮.T τ).n + (𝒮.T τ).δ))
    (constants : 𝒮.Constants) (gradients : 𝒮.Gradients) (lipschitz : 𝒮.Lipschitz)
    (region : 𝒮.Region) (topology : 𝒮.Topology) (regular : 𝒮.RegularCells) (covers : 𝒮.Covers)
    (cores : 𝒮.UnitCores) (double : 𝒮.DoubleZeros o) (deep : 𝒮.DeepZeros) (Rmin : 𝒮.Ty → ℝ) :
    ∃ R : 𝒮.Ty → ℝ, (∀ τ, Rmin τ ≤ R τ) ∧ ∀ τ, ∀ ε > 0, ∃ C, 𝒮.Conclusion (R τ) τ ε C := by
  refine exists_coreSizes (fun τ => ?_) Rmin
  have cells : (𝒮.T τ).kind ≠ .regular → ∀ R, 𝒮.KnownBelow R τ → 𝒮.CellsExist τ :=
    fun hk R hR => cellsExist hk constants gradients lipschitz region topology
      (propositionS hk constants lipschitz topology covers cores hR)
  cases hk : (𝒮.T τ).kind with
  | regular => exact caseResult_regular hk constants regular
  | noK =>
    exact caseResult_noK hk constants lipschitz region topology (cells (by rw [hk]; decide))
      (quotientStep _) (fourBoundsStep τ)
  | double =>
    exact caseResult_double ho (hdim τ) hk constants gradients lipschitz region topology
      (cells (by rw [hk]; decide)) (quotientStep _) (fourBoundsStep τ) double
  | deep =>
    exact caseResult_deep hk constants lipschitz region topology (cells (by rw [hk]; decide))
      (quotientStep _) (fourBoundsStep τ) deep

end Setting

open Example in
/-- **Example**: Theorem 19.1 for the setting `S4` on `ℝ⁴`, where all its hypotheses hold. The
conclusion is not empty there: for the core size `R` of the theorem and every `θ` there is a centre
with an admissible box. The kinds `regular`, `double`, `deep` do not occur in this example. -/
example (Rmin : S4.Ty → ℝ) : ∃ R : S4.Ty → ℝ, (∀ τ, Rmin τ ≤ R τ) ∧
    (∀ τ, ∀ ε : ℝ, 0 < ε → ∃ C, S4.Conclusion (R τ) τ ε C) ∧
    ∀ θ, ∃ c ∈ S4.𝒵 (), ∃ D s, 0 < s ∧ Admissible (S4.T ()) (R ()) c D s θ := by
  obtain ⟨R, h1, h2⟩ := S4.theorem_19_1 (o := _)
    ((_root_.HodgeExamples.vectorSpaceOrientation R4).isOrientationOn)
    (fun _ => finrank_euclideanSpace_fin) constants gradients lipschitz region topology
    regularCells covers unitCores (doubleZeros _) deepZeros Rmin
  refine ⟨R, h1, h2, fun θ => ?_⟩
  obtain ⟨-, -, c, hc, D, s, hs, hD, -⟩ := exists_admissible (R ()) θ
  exact ⟨c, hc, D, s, hs, hD⟩

end LeanBridge.Induction
