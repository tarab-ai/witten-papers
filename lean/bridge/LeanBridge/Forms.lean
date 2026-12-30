/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The notions in which the final statements are written: the `L²` norm of a differential form over a set,
primitives with a bound, square-integrable harmonic forms.
-/
import Geomlib.Hodge.Complete
import Geomlib.Hodge.HarmonicSmooth
import Geomlib.Hodge.EquivariantHodge
import Geomlib.Hodge.PoincareDuality

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

section form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential forms of degree `n` on `M` with values in `F`; nothing is asked of the
coefficients. -/
abbrev Form (n : ℕ) : Type _ := ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F

end form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- The `L²` norm `‖u‖_{L²(U)}` of a form over the set `U`, for the volume of the metric. -/
noncomputable def normOn (U : Set M) (u : Form I M F n) : ℝ≥0∞ :=
  eLpNorm (fun x => formNorm (u x)) 2 ((riemannianVolume I M).restrict U)

/-- The form `u` is in `L²(U)`. -/
def InL2 (U : Set M) (u : Form I M F n) : Prop := MemLpForm I u 2 ((riemannianVolume I M).restrict U)

/-- **`θ` has on the open set `U` a primitive of `L²` norm at most `B`**: `θ = de` weakly on `U`, with
`‖e‖_{L²(U)} ≤ B`. In degree 0 this means `θ = 0` almost everywhere on `U`. -/
def HasPrimitive (U : Set M) (B : ℝ≥0∞) : ∀ {n : ℕ}, Form I M F n → Prop
  | 0, θ => ∀ᵐ x ∂riemannianVolume I M, x ∈ U → θ x = 0
  | n + 1, θ => ∃ e : Form I M F n, MHasWeakExtDeriv I U e θ ∧ normOn U e ≤ B

/-- **`θ` is exact on the open set `U`**: it is `de` weakly on `U` for a form `e` with coefficients in
`L²_loc(U)`. In degree 0 this means `θ = 0` almost everywhere on `U`. For smooth closed forms this is
exactness in the sense of de Rham (`mem_locExact_iff_mem_exactForms`). -/
def IsExactOn [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] (U : Set M)
    (θ : Form I M F n) : Prop :=
  ∃ hU : IsOpen U, θ ∈ LpForm.locExact I F (riemannianVolume I M) ℝ hU n

/-- `u` is a weakly closed and weakly coclosed form: `du = 0` and `δu = 0` in the sense of
distributions. In degree 0 the second condition is empty. -/
def IsClosedCoclosed : ∀ {n : ℕ}, Form I M F n → Prop
  | 0, u => MHasWeakExtDeriv I univ u (0 : Form I M F 1)
  | n + 1, u => MHasWeakExtDeriv I univ u (0 : Form I M F (n + 2)) ∧
      MHasWeakCodiff I univ (riemannianVolume I M) u (0 : Form I M F n)

/-- **The Laplace operator of Hodge** `Δ = dδ + δd` on smooth forms. -/
noncomputable def laplace : ∀ {n : ℕ}, Form I M F n → Form I M F n
  | 0, ω => mcodiff I (mextDeriv I ω)
  | _ + 1, ω => mextDeriv I (mcodiff I ω) + mcodiff I (mextDeriv I ω)

/-- **Square-integrable harmonic forms**: `ω` is smooth, `Δω = 0`, and `∫ |ω|² < ∞`. -/
structure IsL2Harmonic (ω : Form I M F n) : Prop where
  smooth : ContMDiffFormOn I ∞ ω univ
  laplace_eq_zero : ∀ x, laplace ω x = 0
  memLp : MemLpForm I ω 2 (riemannianVolume I M)

end LeanBridge
