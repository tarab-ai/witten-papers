/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.AnyTwo.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Walls between any two vacua: the cover of the strip, the spaces and the equation

# Walls between any two vacua: the cover of the strip, the spaces and the equation

Context: pure mathematics (an elliptic system on a branched cover of a strip).
Paper: `papers/walls-any-two/walls-any-two.tex`, Section 3, the set-up of Theorem 3.1 (label `AT`).

* `cover`, `HasSymmetries`: the `N`-fold cover of the strip in the coordinate `χ`, `χ^N = x + iη`,
  and the conditions on `(A, B)`: monodromy, (BC), the symmetries (iv).
* `IsReference`, `exists_isReference`: the reference map `û_ref`, and its existence. The formula is
  `A = c(z) e^{-iπl/2} χ^{Nl} (-iz)^{-l}` with a cut-off function `c`, `B(χ) = e^{iπl} A(χ̄)`.
* `coverMeasure`, `sobolev`: the Banach space `W^{1,p}` with the homogeneous conditions, such that
  `𝓑 = û_ref + sobolev`.
* `heightFn`, `residual`, `coverEq`: the function `h/a`, the equation (Seps), and the equation
  `F(ε, û)` in the coordinate `χ`. `contDiff_heightFn`: the height is a smooth function.
* `HasDataSymmetries`, `dataSpace`: the symmetries of the values of `F`, and the space of the data.
* `IsRegularMap`, `IsPositive`: the solutions that are smooth off the core; the condition `ζ₁ > 0`.

Differences to the paper.
* `sobolev` is defined as the closure of the smooth maps with compact support, in the norm of
  `(u, du)`, and not by weak derivatives and traces; `dataSpace` in the same way.
* The metric of the cover is replaced by `conf² |dχ|²` with an explicit factor `conf`; the quotient
  of the two is bounded from above and from below.
* The paper writes `F : [0, ε₁] × 𝓑 → L^p`. The values of `F` have the symmetries of the data (see
  `Data.lean`), and only on the space of these data is `D_û F` a Fredholm operator. So the target is
  `dataSpace`. This is what the proof of Lemma 3.3 uses.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology

namespace WallAnyTwo

/-! ### The cover of the strip -/

/-- The `N`-fold cyclic cover `Σ̂` of the strip `|η| ≤ η₀`, branched at `0`: the set of the `χ` with
`χ^N` in the strip. The coordinate of the strip is `z = x + i η = χ^N`. -/
def cover (N : ℕ) (η₀ : ℝ) : Set ℂ := {χ | |(χ ^ N).im| ≤ η₀}

/-- The conditions on `û = (A, B)` on the cover, with `ω = exp (2πi/N)`: the monodromy
`û(ω χ) = (e^{2πil} A(χ), e^{-2πil} B(χ))`; the boundary conditions `A = cA` on the top and `B = cB`
on the bottom of the main sheet `|arg χ| < π/N` (on the other sheets they follow from `deck`); and
the symmetries (iv), `û(-z̄) = conj û(z)` and `(A, B)(z̄) = (e^{-iπl} B(z), e^{iπl} A(z))`. In the
paper `cA = 1`, `cB = e^{iπl}`; for differences of two such maps `cA = cB = 0`. -/
structure HasSymmetries (N : ℕ) (l η₀ : ℝ) (cA cB : ℂ) (u : ℂ → ℂ × ℂ) : Prop where
  deck : ∀ χ ∈ cover N η₀, u (Complex.exp (2 * Real.pi * Complex.I / N) * χ) =
    (Complex.exp (2 * Real.pi * l * Complex.I) * (u χ).1,
      Complex.exp (-(2 * Real.pi * l * Complex.I)) * (u χ).2)
  top : ∀ χ, (χ ^ N).im = η₀ → |χ.arg| < Real.pi / N → (u χ).1 = cA
  bottom : ∀ χ, (χ ^ N).im = -η₀ → |χ.arg| < Real.pi / N → (u χ).2 = cB
  symm₁ : ∀ χ ∈ cover N η₀, u (Complex.exp (Real.pi * Complex.I / N) * conj χ) =
    (conj (u χ).1, conj (u χ).2)
  symm₂ : ∀ χ ∈ cover N η₀, u (conj χ) = (Complex.exp (-(Real.pi * l * Complex.I)) * (u χ).2,
    Complex.exp (Real.pi * l * Complex.I) * (u χ).1)

/-- The reference map `û_ref`: smooth, with the conditions, and equal to the vacuum `(1, e^{iπl})`
near the right end of the main sheet (so at all ends equal to the limits). -/
structure IsReference (N : ℕ) (l η₀ : ℝ) (u : ℂ → ℂ × ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  symm : HasSymmetries N l η₀ 1 (Complex.exp (Real.pi * l * Complex.I)) u
  vacuum : ∃ L, ∀ χ ∈ cover N η₀, |χ.arg| < Real.pi / N → L ≤ (χ ^ N).re →
    u χ = (1, Complex.exp (Real.pi * l * Complex.I))

/-! ### The spaces -/

/-- The conformal factor of the metric of the cover, up to bounded factors: the metric is `|dχ|²`
near `0` and `|dz|² = |N χ^{N-1}|² |dχ|²` far away. -/
noncomputable def conf (N : ℕ) (χ : ℂ) : ℝ := max 1 (N * ‖χ‖ ^ (N - 1))

/-- The measure on the cover such that `∫ |f|^p dν_q = ∫ |f / conf^{q/p}|^p dvol`: `q = 0` for
functions, `q = p` for coefficients of `1`-forms in the coordinate `χ`. -/
noncomputable def coverMeasure (N : ℕ) (η₀ q : ℝ) : Measure ℂ :=
  (volume.restrict (cover N η₀)).withDensity fun χ => ENNReal.ofReal (conf N χ ^ (2 - q))

theorem HasSymmetries.zero (N : ℕ) (l η₀ : ℝ) : HasSymmetries N l η₀ 0 0 0 := by
  constructor <;> intros <;> simp <;> rfl

theorem HasSymmetries.add {N : ℕ} {l η₀ : ℝ} {cA cB cA' cB' : ℂ} {u u' : ℂ → ℂ × ℂ}
    (h : HasSymmetries N l η₀ cA cB u) (h' : HasSymmetries N l η₀ cA' cB' u') :
    HasSymmetries N l η₀ (cA + cA') (cB + cB') (u + u') := by
  constructor <;> intro χ hχ
  · simp [h.deck χ hχ, h'.deck χ hχ, mul_add]
  · intro h1
    simp [h.top χ hχ h1, h'.top χ hχ h1]
  · intro h1
    simp [h.bottom χ hχ h1, h'.bottom χ hχ h1]
  · simp [h.symm₁ χ hχ, h'.symm₁ χ hχ]
  · simp [h.symm₂ χ hχ, h'.symm₂ χ hχ, mul_add]

theorem HasSymmetries.smul {N : ℕ} {l η₀ : ℝ} {u : ℂ → ℂ × ℂ} (h : HasSymmetries N l η₀ 0 0 u)
    (c : ℝ) : HasSymmetries N l η₀ 0 0 (c • u) := by
  constructor <;> intro χ hχ
  · simp [h.deck χ hχ, mul_left_comm]
  · intro h1
    simp [h.top χ hχ h1]
  · intro h1
    simp [h.bottom χ hχ h1]
  · simp [h.symm₁ χ hχ]
  · simp [h.symm₂ χ hχ, mul_left_comm]

/-- The smooth maps with compact support and with the homogeneous conditions. -/
def testMaps (N : ℕ) (l η₀ : ℝ) : Submodule ℝ (ℂ → ℂ × ℂ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ HasSymmetries N l η₀ 0 0 u}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.1.add h'.2.1, by
    simpa using h.2.2.add h'.2.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, .zero N l η₀⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.1.smul_left (f := fun _ => c), h.2.2.smul c⟩

/-- The Banach space `W^{1,p}(Σ̂, ℂ²)` with the homogeneous conditions, as the closure of the smooth
maps, `u ↦ (u, du)`. The affine space `𝓑` of the paper is `û_ref + tangentSpace`. -/
noncomputable def sobolev (N : ℕ) (l η₀ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (ℂ × ℂ) p (coverMeasure N η₀ 0) ×
      Lp (ℂ →L[ℝ] ℂ × ℂ) p (coverMeasure N η₀ p.toReal)) :=
  Submodule.topologicalClosure
    { carrier := {w | ∃ u ∈ testMaps N l η₀, w.1 =ᵐ[coverMeasure N η₀ 0] u ∧
        w.2 =ᵐ[coverMeasure N η₀ p.toReal] fderiv ℝ u}
      add_mem' := by
        rintro v w ⟨u, hu, h1, h2⟩ ⟨u', hu', h1', h2'⟩
        refine ⟨u + u', add_mem hu hu', ?_, ?_⟩
        · filter_upwards [Lp.coeFn_add v.1 w.1, h1, h1'] with χ h3 h4 h5
          rw [Prod.fst_add, h3, Pi.add_apply, h4, h5, Pi.add_apply]
        · filter_upwards [Lp.coeFn_add v.2 w.2, h2, h2'] with χ h3 h4 h5
          rw [Prod.snd_add, h3, Pi.add_apply, h4, h5, fderiv_add (hu.1.differentiable (by simp) χ)
            (hu'.1.differentiable (by simp) χ)]
      zero_mem' := ⟨0, zero_mem _, Lp.coeFn_zero _ _ _, by
        filter_upwards [Lp.coeFn_zero (ℂ →L[ℝ] ℂ × ℂ) p (coverMeasure N η₀ p.toReal)] with χ h3
        rw [Prod.snd_zero, h3, fderiv_zero]⟩
      smul_mem' := by
        rintro c w ⟨u, hu, h1, h2⟩
        refine ⟨c • u, Submodule.smul_mem _ c hu, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_smul c w.1, h1] with χ h3 h4
          rw [Prod.smul_fst, h3, Pi.smul_apply, h4, Pi.smul_apply]
        · filter_upwards [Lp.coeFn_smul c w.2, h2] with χ h3 h4
          rw [Prod.smul_snd, h3, Pi.smul_apply, h4,
            fderiv_const_smul (hu.1.differentiable (by simp) χ)] }

/-! ### The equation (Seps), multiplied by `conj (dz/dχ)` -/

/-- `s = h / a` as a function of `ε`, `η`, `A`, `B`: the solution of
`ε η = s + ½ ε² (|A|² e^{2s} - |B|² e^{-2s})`. -/
noncomputable def heightFn (ε η : ℝ) (A B : ℂ) : ℝ :=
  Function.invFun (fun s : ℝ => s + ε ^ 2 / 2 * (‖A‖ ^ 2 * Real.exp (2 * s)
    - ‖B‖ ^ 2 * Real.exp (-(2 * s)))) (ε * η)

/-- The difference of both sides of (S) in the variables `(x, η)`, `η = μ/a`, `ε = 1/a`. The
arguments are `A`, `B` and their derivatives. -/
noncomputable def residual (ε η : ℝ) (u ux uη : ℂ × ℂ) : ℂ × ℂ :=
  let s := heightFn ε η u.1 u.2
  let P := ε ^ 2 * (‖u.1‖ ^ 2 * Real.exp (2 * s))
  let Q := ε ^ 2 * (‖u.2‖ ^ 2 * Real.exp (-(2 * s)))
  (uη.1 - Complex.I / (1 + P + Q : ℝ) * (((1 + P) * Real.exp (-(2 * s)) : ℝ) * conj ux.2
      + ε ^ 2 * u.1 * conj u.2 * conj ux.1),
    uη.2 + Complex.I / (1 + P + Q : ℝ) * (((1 + Q) * Real.exp (2 * s) : ℝ) * conj ux.1
      + ε ^ 2 * conj u.1 * u.2 * conj ux.2))

/-- The map `F(ε, û)` of the paper at the point `χ`, for a map `u` with the derivative `du`: the
equations for `f_χ̄`, `g_χ̄`, `f = A + B̄`, `g = Ā - B`. -/
noncomputable def coverEq (N : ℕ) (ε : ℝ) (u : ℂ → ℂ × ℂ) (du : ℂ → ℂ →L[ℝ] ℂ × ℂ) (χ : ℂ) :
    ℂ × ℂ :=
  let j : ℂ := N * χ ^ (N - 1)
  let R := residual ε (χ ^ N).im (u χ) (du χ j⁻¹) (du χ (Complex.I * j⁻¹))
  (conj j * (Complex.I / 2) * (R.1 + conj R.2), conj j * (Complex.I / 2) * (conj R.1 - R.2))

/-! ### The space of the values of `F` -/

/-- The symmetries of the values of `F` on a subset `S` of the cover. If `u` has the monodromy and
the symmetries (iv), then `f = coverEq N ε u du` has these, see `HasSymmetries.coverEq` in
`Data.lean`. In the coordinate `z` they are the monodromy of `f_z̄`, `g_z̄` and the formulas
`f_z̄(-z̄) = -conj f_z̄(z)`, `f_z̄(z̄) = e^{-iπl} conj f_z̄(z)`,
`g_z̄(z̄) = -e^{iπl} conj g_z̄(z)` in the proof of Lemma 3.3 of the paper; the additional factors
come from `conj (dz/dχ)`. -/
structure HasDataSymmetries (N : ℕ) (l : ℝ) (S : Set ℂ) (f : ℂ → ℂ × ℂ) : Prop where
  deck : ∀ χ ∈ S, f (Complex.exp (2 * Real.pi * Complex.I / N) * χ) =
    (Complex.exp (2 * Real.pi * Complex.I / N) *
        (Complex.exp (2 * Real.pi * l * Complex.I) * (f χ).1),
      Complex.exp (2 * Real.pi * Complex.I / N) *
        (Complex.exp (-(2 * Real.pi * l * Complex.I)) * (f χ).2))
  symm₁ : ∀ χ ∈ S, f (Complex.exp (Real.pi * Complex.I / N) * conj χ) =
    (Complex.exp (Real.pi * Complex.I / N) * conj (f χ).1,
      Complex.exp (Real.pi * Complex.I / N) * conj (f χ).2)
  symm₂ : ∀ χ ∈ S, f (conj χ) = (Complex.exp (-(Real.pi * l * Complex.I)) * conj (f χ).1,
    -(Complex.exp (Real.pi * l * Complex.I) * conj (f χ).2))

/-- The continuous maps with compact support and with the symmetries of the data. -/
def dataMaps (N : ℕ) (l η₀ : ℝ) : Submodule ℝ (ℂ → ℂ × ℂ) where
  carrier := {f | Continuous f ∧ HasCompactSupport f ∧ HasDataSymmetries N l (cover N η₀) f}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.1.add h'.2.1, by
    constructor <;> intro χ hχ
    · simp [h.2.2.deck χ hχ, h'.2.2.deck χ hχ, mul_add]
    · simp [h.2.2.symm₁ χ hχ, h'.2.2.symm₁ χ hχ, mul_add]
    · simp [h.2.2.symm₂ χ hχ, h'.2.2.symm₂ χ hχ, mul_add, add_comm]⟩
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero, by
    constructor <;> intros <;> simp <;> rfl⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.1.smul_left (f := fun _ => c), by
    constructor <;> intro χ hχ
    · simp [h.2.2.deck χ hχ, mul_left_comm]
    · simp [h.2.2.symm₁ χ hχ, mul_left_comm]
    · simp [h.2.2.symm₂ χ hχ, mul_left_comm]⟩

/-- The space `L^p` of the data with the symmetries, as the closure of the continuous maps with
compact support. It is the target of `F`: the values of `F` have the symmetries, so in the full
space `L^p` the range of `D_û F` would have infinite codimension. -/
noncomputable def dataSpace (N : ℕ) (l η₀ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (ℂ × ℂ) p (coverMeasure N η₀ p.toReal)) :=
  Submodule.topologicalClosure
    { carrier := {f | ∃ g ∈ dataMaps N l η₀, f =ᵐ[coverMeasure N η₀ p.toReal] g}
      add_mem' := by
        rintro f f' ⟨g, hg, h1⟩ ⟨g', hg', h1'⟩
        exact ⟨g + g', add_mem hg hg', (Lp.coeFn_add f f').trans (h1.add h1')⟩
      zero_mem' := ⟨0, zero_mem _, Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro c f ⟨g, hg, h1⟩
        exact ⟨c • g, Submodule.smul_mem _ c hg, (Lp.coeFn_smul c f).trans (h1.const_smul c)⟩ }

/-! ### The input "solutions in `W^{1,p}` are smooth off the core" and the set `𝒵⁺` -/

/-- `u` is a map on the cover with the conditions, continuous, `C²` up to the boundary off the core,
and tends to the vacuum at the ends. -/
structure IsRegularMap (N : ℕ) (l η₀ : ℝ) (u : ℂ → ℂ × ℂ) : Prop where
  continuousOn : ContinuousOn u (cover N η₀)
  symm : HasSymmetries N l η₀ 1 (Complex.exp (Real.pi * l * Complex.I)) u
  contDiff : ∀ χ ∈ cover N η₀, χ ≠ 0 → ∃ U, IsOpen U ∧ χ ∈ U ∧ ∃ u' : ℂ → ℂ × ℂ,
    ContDiffOn ℝ 2 u' U ∧ EqOn u u' (U ∩ cover N η₀)
  vacuum : ∀ δ > 0, ∃ L, ∀ χ ∈ cover N η₀, |χ.arg| < Real.pi / N → L ≤ (χ ^ N).re →
    ‖u χ - (1, Complex.exp (Real.pi * l * Complex.I))‖ < δ

/-- `ζ₁ > 0` off the core, for the continuous map which represents `û_ref + w`
(`ζ = v w = A B`). -/
def IsPositive {N : ℕ} {l η₀ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (uref : ℂ → ℂ × ℂ)
    (w : sobolev N l η₀ p) : Prop :=
  ∃ u : ℂ → ℂ × ℂ, ContinuousOn u (cover N η₀) ∧
    (u =ᵐ[coverMeasure N η₀ 0] fun χ => uref χ + w.1.1 χ) ∧
    ∀ χ ∈ cover N η₀, χ ≠ 0 → 0 < ((u χ).1 * (u χ).2).re

/-! ### Topology and measure of the cover -/

theorem isClosed_cover (N : ℕ) (η₀ : ℝ) : IsClosed (cover N η₀) :=
  isClosed_le (by fun_prop) continuous_const

theorem isOpen_cover_lt (N : ℕ) (η₀ : ℝ) : IsOpen {χ : ℂ | |(χ ^ N).im| < η₀} :=
  isOpen_lt (by fun_prop) continuous_const

theorem mem_interior_cover {N : ℕ} {η₀ : ℝ} {χ : ℂ} (h : |(χ ^ N).im| < η₀) :
    χ ∈ interior (cover N η₀) :=
  interior_maximal (fun _ => le_of_lt (α := ℝ)) (isOpen_cover_lt N η₀) h

theorem zero_mem_cover {N : ℕ} (hN : N ≠ 0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    (0 : ℂ) ∈ interior (cover N η₀) :=
  mem_interior_cover (by simpa [hN] using hη₀)

/-- The cover is the closure of its interior. -/
theorem cover_subset_closure {N : ℕ} (hN : N ≠ 0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    cover N η₀ ⊆ closure (interior (cover N η₀)) := by
  intro χ hχ
  have h1 : Tendsto (fun r : ℝ => (r : ℂ) * χ) (𝓝[<] 1) (𝓝 χ) := by
    have h2 : Continuous fun r : ℝ => (r : ℂ) * χ := by fun_prop
    simpa using (h2.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  refine mem_interior_cover ?_
  have h3 : (((r : ℂ) * χ) ^ N).im = r ^ N * (χ ^ N).im := by
    rw [mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  rw [h3, abs_mul, abs_of_pos (pow_pos hr.1 N)]
  have h4 : r ^ N < 1 := pow_lt_one₀ hr.1.le hr.2 hN
  have h5 : |(χ ^ N).im| ≤ η₀ := hχ
  nlinarith [abs_nonneg (χ ^ N).im, pow_pos hr.1 N]

theorem conf_pos (N : ℕ) (χ : ℂ) : 0 < conf N χ := zero_lt_one.trans_le (le_max_left _ _)

theorem continuous_density (N : ℕ) (q : ℝ) :
    Continuous fun χ => ENNReal.ofReal (conf N χ ^ (2 - q)) := by
  have h1 : Continuous (conf N) := by
    unfold conf
    fun_prop
  exact ENNReal.continuous_ofReal.comp (h1.rpow_const fun χ => .inl (conf_pos N χ).ne')

/-- The null sets of the measures `coverMeasure` are those of the Lebesgue measure on the cover. -/
theorem ae_coverMeasure {N : ℕ} {η₀ q : ℝ} {P : ℂ → Prop} :
    (∀ᵐ χ ∂coverMeasure N η₀ q, P χ) ↔ ∀ᵐ χ ∂volume.restrict (cover N η₀), P χ := by
  rw [coverMeasure, ae_withDensity_iff (continuous_density N q).measurable]
  refine eventually_congr (Eventually.of_forall fun χ => ?_)
  simp [Real.rpow_pos_of_pos (conf_pos N χ)]

/-- On compact subsets of the cover the Lebesgue measure is bounded by `coverMeasure`. -/
theorem exists_restrict_le {N : ℕ} {η₀ : ℝ} (q : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKc : K ⊆ cover N η₀) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (volume : Measure ℂ).restrict K ≤ c • coverMeasure N η₀ q := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ENNReal.zero_ne_top, by simp⟩
  obtain ⟨χ₀, -, hmin⟩ := hK.exists_isMinOn hne (continuous_density N q).continuousOn
  set m := ENNReal.ofReal (conf N χ₀ ^ (2 - q))
  have hm : m ≠ 0 := by simp [m, Real.rpow_pos_of_pos (conf_pos N χ₀)]
  refine ⟨m⁻¹, ENNReal.inv_ne_top.2 hm, ?_⟩
  have h1 : m • (volume : Measure ℂ).restrict K ≤ coverMeasure N η₀ q := by
    calc m • (volume : Measure ℂ).restrict K
        = ((volume : Measure ℂ).restrict K).withDensity fun _ => m := (withDensity_const m).symm
      _ ≤ ((volume : Measure ℂ).restrict K).withDensity fun χ =>
          ENNReal.ofReal (conf N χ ^ (2 - q)) := withDensity_mono
            ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun χ hχ => hmin hχ))
      _ = (coverMeasure N η₀ q).restrict K := by
          rw [coverMeasure, restrict_withDensity hK.measurableSet,
            Measure.restrict_restrict_of_subset hKc]
      _ ≤ _ := Measure.restrict_le_self
  calc (volume : Measure ℂ).restrict K = m⁻¹ • m • (volume : Measure ℂ).restrict K := by
        rw [smul_smul, ENNReal.inv_mul_cancel hm ENNReal.ofReal_ne_top, one_smul]
    _ ≤ m⁻¹ • coverMeasure N η₀ q := Measure.le_iff.2 fun S _ => by
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul' le_rfl (h1 S)

/-! ### The height -/

section height

variable (ε : ℝ) (A B : ℂ)

/-- `s + ½ ε² (|A|² e^{2s} - |B|² e^{-2s})` -/
noncomputable def heightEq (s : ℝ) : ℝ :=
  s + ε ^ 2 / 2 * (‖A‖ ^ 2 * Real.exp (2 * s) - ‖B‖ ^ 2 * Real.exp (-(2 * s)))

theorem strictMono_heightEq : StrictMono (heightEq ε A B) := by
  intro s t hst
  have h1 : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(2 * t)) ≤ Real.exp (-(2 * s)) := Real.exp_le_exp.2 (by linarith)
  refine add_lt_add_of_lt_of_le hst ?_
  gcongr

theorem surjective_heightEq : Function.Surjective (heightEq ε A B) := by
  have hc : Continuous (heightEq ε A B) := by
    unfold heightEq
    fun_prop
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_right atTop (-(ε ^ 2 / 2 * ‖B‖ ^ 2)) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with s hs
    have h1 : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : ε ^ 2 / 2 * (-‖B‖ ^ 2) ≤
        ε ^ 2 / 2 * (‖A‖ ^ 2 * Real.exp (2 * s) - ‖B‖ ^ 2 * Real.exp (-(2 * s))) := by
      gcongr
      nlinarith [sq_nonneg ‖B‖, mul_nonneg (sq_nonneg ‖A‖) (Real.exp_pos (2 * s)).le]
    simp only [heightEq, id]
    linarith
  · refine tendsto_atBot_mono' _ ?_
      (tendsto_atBot_add_const_right atBot (ε ^ 2 / 2 * ‖A‖ ^ 2) tendsto_id)
    filter_upwards [eventually_le_atBot 0] with s hs
    have h1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : ε ^ 2 / 2 * (‖A‖ ^ 2 * Real.exp (2 * s) - ‖B‖ ^ 2 * Real.exp (-(2 * s))) ≤
        ε ^ 2 / 2 * ‖A‖ ^ 2 := by
      gcongr
      nlinarith [sq_nonneg ‖A‖, mul_nonneg (sq_nonneg ‖B‖) (Real.exp_pos (-(2 * s))).le]
    simp only [heightEq, id]
    linarith

variable {ε A B}

theorem heightEq_heightFn (η : ℝ) : heightEq ε A B (heightFn ε η A B) = ε * η :=
  Function.invFun_eq (surjective_heightEq ε A B (ε * η))

theorem heightFn_eq {η s : ℝ} (h : heightEq ε A B s = ε * η) : heightFn ε η A B = s :=
  (strictMono_heightEq ε A B).injective ((heightEq_heightFn η).trans h.symm)

/-- The height depends on `|A|` and `|B|` only. -/
theorem heightFn_congr {A' B' : ℂ} (hA : ‖A'‖ = ‖A‖) (hB : ‖B'‖ = ‖B‖) (η : ℝ) :
    heightFn ε η A' B' = heightFn ε η A B := by
  rw [heightFn, heightFn, hA, hB]

attribute [irreducible] heightFn

/-- An example: for the vacua the height is `0` at `η = 0`. -/
example : heightFn ε 0 1 (Complex.exp Complex.I) = 0 :=
  heightFn_eq (by simp [heightEq, Complex.norm_exp])

variable (ε) in
/-- The height is a smooth function of `η`, `A`, `B`, by the implicit function theorem. -/
theorem contDiff_heightFn : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => heightFn ε q.1 q.2.1 q.2.2 := by
  let G : (ℝ × ℂ × ℂ) × ℝ → ℝ := fun q => heightEq ε q.1.2.1 q.1.2.2 q.2 - ε * q.1.1
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℂ × ℂ) × ℝ => ‖q.1.2.1‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℂ × ℂ) × ℝ => ‖q.1.2.2‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp (by fun_prop)
    simp only [G, heightEq]
    fun_prop
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  set s := heightFn ε q.1 q.2.1 q.2.2
  have hd : HasDerivAt (fun t => G (q, t)) (1 + ε ^ 2 * (‖q.2.1‖ ^ 2 * Real.exp (2 * s)
      + ‖q.2.2‖ ^ 2 * Real.exp (-(2 * s)))) s := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    have h2 := ((hasDerivAt_id s).add (((h1.exp.const_mul (‖q.2.1‖ ^ 2)).sub
      (h1.neg.exp.const_mul (‖q.2.2‖ ^ 2))).const_mul (ε ^ 2 / 2))).sub_const (ε * q.1)
    refine h2.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hG0 : G (q, s) = 0 := sub_eq_zero.2 (heightEq_heightFn q.1)
  have hinv : (fderiv ℝ G (q, s) ∘L .inr ℝ (ℝ × ℂ × ℂ) ℝ).IsInvertible := by
    have h3 := ((hG.differentiable (by simp) (q, s)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_right q s)).unique hd.hasFDerivAt
    rw [h3]
    have h4 : 1 + ε ^ 2 * (‖q.2.1‖ ^ 2 * Real.exp (2 * s)
        + ‖q.2.2‖ ^ 2 * Real.exp (-(2 * s))) ≠ 0 := by positivity
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h4), by ext; simp⟩
  have h5 := (hG.contDiffAt (x := (q, s))).contDiffAt_implicitFunction (by simp) hinv
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [(hG.contDiffAt (x := (q, s))).eventually_apply_implicitFunction (by simp) hinv]
    with q' hq'
  exact heightFn_eq (sub_eq_zero.1 (hq'.trans hG0))

theorem continuousOn_heightFn {Z : Type*} [TopologicalSpace Z] {S : Set Z} {η : Z → ℝ}
    {A B : Z → ℂ} (hη : ContinuousOn η S) (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun z => heightFn ε (η z) (A z) (B z)) S :=
  (contDiff_heightFn ε).continuous.comp_continuousOn (hη.prodMk (hA.prodMk hB))

end height

/-! ### The reference map -/

section reference

variable {N : ℕ} {l η₀ : ℝ} {χ : ℂ}

/-- `ω^N = 1`, `ω = exp (2πi/N)`. -/
theorem deck_pow (hN : N ≠ 0) (χ : ℂ) :
    (Complex.exp (2 * Real.pi * Complex.I / N) * χ) ^ N = χ ^ N := by
  have h1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [mul_pow, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ h1, Complex.exp_two_pi_mul_I, one_mul]

/-- The reflection `z ↦ -z̄` in the coordinate `χ`. -/
theorem symm_pow (hN : N ≠ 0) (χ : ℂ) :
    (Complex.exp (Real.pi * Complex.I / N) * conj χ) ^ N = -conj (χ ^ N) := by
  have h1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [mul_pow, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ h1, Complex.exp_pi_mul_I, map_pow]
  ring

/-- The cut-off function of the reference map in the coordinate `z = x + iη`. It is even in `x`,
equal to `0` near the ray `x = 0`, `η ≤ 0`, and equal to `1` for `η = η₀` and for `|x| ≥ 2` in the
strip. -/
noncomputable def refCut (η₀ : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (z.re ^ 2 + 2 * z.im / η₀ - 1 / 2)

/-- The first component of the reference map: `c(z) e^{-iπl/2} χ^m (-iz)^{-l}`, `z = χ^N`,
`m = N l`, where the root is cut along the ray `x = 0`, `η ≤ 0`. On every sheet this is `c(z)` times
a constant of absolute value `1`. -/
noncomputable def refFun (N m : ℕ) (l η₀ : ℝ) (χ : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * l * Complex.I / 2)) * refCut η₀ (χ ^ N) * χ ^ m *
    Complex.exp (-l * Complex.log (-(Complex.I * χ ^ N)))

theorem refCut_eq_one (hη₀ : 0 < η₀) {z : ℂ} (h : z.im = η₀ ∨ -η₀ ≤ z.im ∧ 2 ≤ |z.re|) :
    refCut η₀ z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rcases h with h | ⟨h1, h2⟩
  · rw [h, mul_div_cancel_right₀ _ hη₀.ne']
    nlinarith [sq_nonneg z.re]
  · have h3 : -2 ≤ 2 * z.im / η₀ := by
      rw [le_div_iff₀ hη₀]
      linarith
    have h4 : 4 ≤ z.re ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith

/-- The cut-off function vanishes near the cut. -/
theorem refCut_eventually (hη₀ : 0 < η₀) {z : ℂ} (h : -(Complex.I * z) ∉ Complex.slitPlane) :
    ∀ᶠ z' in 𝓝 z, refCut η₀ z' = 0 := by
  have h1 : z.im ≤ 0 ∧ z.re = 0 := by
    simpa [Complex.mem_slitPlane_iff] using h
  have h2 : Continuous fun z : ℂ => z.re ^ 2 + 2 * z.im / η₀ - 1 / 2 := by fun_prop
  have h3 : z.re ^ 2 + 2 * z.im / η₀ - 1 / 2 < 0 := by
    have : 2 * z.im / η₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [h1.1]) hη₀.le
    rw [h1.2]
    linarith
  filter_upwards [h2.continuousAt.eventually_lt continuousAt_const h3] with z' hz'
  exact Real.smoothTransition.zero_of_nonpos hz'.le

theorem contDiff_refCut (η₀ : ℝ) : ContDiff ℝ ∞ (refCut η₀) :=
  Real.smoothTransition.contDiff.comp ((((Complex.reCLM.contDiff (n := ∞)).pow 2).add
    ((contDiff_const.mul (Complex.imCLM.contDiff (n := ∞))).div_const η₀)).sub contDiff_const)

theorem contDiff_refFun (N m : ℕ) (l : ℝ) (hη₀ : 0 < η₀) : ContDiff ℝ ∞ (refFun N m l η₀) := by
  refine contDiff_iff_contDiffAt.2 fun χ => ?_
  have hp (j : ℕ) : ContDiff ℝ ∞ fun χ : ℂ => χ ^ j := contDiff_id.pow j
  by_cases h : -(Complex.I * χ ^ N) ∈ Complex.slitPlane
  · have h1 : ContDiffAt ℝ ∞ (fun χ : ℂ => Complex.log (-(Complex.I * χ ^ N))) χ :=
      ((Complex.contDiffAt_log h).restrict_scalars ℝ).comp (f := fun χ : ℂ => -(Complex.I * χ ^ N))
        χ (contDiff_const.mul (hp N)).neg.contDiffAt
    have h2 : ContDiff ℝ ∞ fun χ : ℂ => (refCut η₀ (χ ^ N) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_refCut η₀).comp (hp N))
    exact ((contDiffAt_const.mul h2.contDiffAt).mul (hp m).contDiffAt).mul
      (contDiffAt_const.mul h1).cexp
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have h1 : ContinuousAt (fun χ : ℂ => χ ^ N) χ := by fun_prop
    filter_upwards [h1.eventually (refCut_eventually hη₀ h)] with χ' hχ'
    simp [refFun, hχ']

/-- On the main sheet, outside the quadrant `x ≤ 0`, `η ≤ 0`, the phase is `1`. -/
theorem refFun_main {m : ℕ} (hN : N ≠ 0) (hm : N * l = m) (hχ : |χ.arg| < Real.pi / N)
    (h : 0 < (χ ^ N).im ∨ 0 < (χ ^ N).re) : refFun N m l η₀ χ = refCut η₀ (χ ^ N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have h0 : χ ≠ 0 := by
    rintro rfl
    simp [hN] at h
  set w := Complex.log χ
  have hw : Complex.exp w = χ := Complex.exp_log h0
  have hwi : w.im = χ.arg := Complex.log_im χ
  have hz : χ ^ N = Complex.exp (N * w) := by rw [Complex.exp_natCast_mul, hw]
  have him : ((N : ℂ) * w).im = N * χ.arg := by simp [hwi]
  have h1 : |N * χ.arg| < Real.pi := by
    rw [abs_mul, abs_of_pos hN']
    rwa [lt_div_iff₀' hN'] at hχ
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have h4 : -(Real.pi / 2) < N * χ.arg := by
    rw [hz, Complex.exp_im, Complex.exp_re, him] at h
    by_contra! h5
    rcases h with h | h
    · have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [Real.pi_pos]) h2.le
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le this))
    · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(N * χ.arg)) (by linarith)
        (by linarith)
      rw [Real.cos_neg] at this
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le this))
  have h5 : Complex.log (-(Complex.I * χ ^ N)) = N * w - Real.pi / 2 * Complex.I := by
    rw [← Complex.log_exp (x := N * w - Real.pi / 2 * Complex.I), Complex.exp_sub, ← hz,
      Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
    · ring_nf
    · rw [Complex.sub_im, him]
      simp
      linarith
    · rw [Complex.sub_im, him]
      simp
      linarith [Real.pi_pos]
  have h6 : χ ^ m = Complex.exp (m * w) := by rw [Complex.exp_natCast_mul, hw]
  have h7 : (m : ℂ) = N * l := by exact_mod_cast hm.symm
  rw [refFun, h5, h6, h7]
  calc _ = (refCut η₀ (χ ^ N) : ℂ) * (Complex.exp (-(Real.pi * l * Complex.I / 2)) *
        Complex.exp (N * l * w) * Complex.exp (-l * (N * w - Real.pi / 2 * Complex.I))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      ring_nf
      simp

theorem refFun_deck {m : ℕ} (hN : N ≠ 0) (hm : N * l = m) (χ : ℂ) :
    refFun N m l η₀ (Complex.exp (2 * Real.pi * Complex.I / N) * χ) =
      Complex.exp (2 * Real.pi * l * Complex.I) * refFun N m l η₀ χ := by
  have h7 : (m : ℂ) = N * l := by exact_mod_cast hm.symm
  have h1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h2 : Complex.exp (2 * Real.pi * Complex.I / N) ^ m =
      Complex.exp (2 * Real.pi * l * Complex.I) := by
    rw [← Complex.exp_natCast_mul, h7]
    congr 1
    field_simp
  rw [refFun, deck_pow hN, mul_pow, h2, refFun]
  ring

theorem refFun_symm {m : ℕ} (hN : N ≠ 0) (hm : N * l = m) (hη₀ : 0 < η₀) (χ : ℂ) :
    refFun N m l η₀ (Complex.exp (Real.pi * Complex.I / N) * conj χ) =
      conj (refFun N m l η₀ χ) := by
  have h7 : (m : ℂ) = N * l := by exact_mod_cast hm.symm
  have h1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h2 : Complex.exp (Real.pi * Complex.I / N) ^ m = Complex.exp (Real.pi * l * Complex.I) := by
    rw [← Complex.exp_natCast_mul, h7]
    congr 1
    field_simp
  have h3 (z : ℂ) : refCut η₀ (-conj z) = refCut η₀ z := by simp [refCut]
  rw [refFun, symm_pow hN, h3, refFun]
  by_cases h : -(Complex.I * χ ^ N) ∈ Complex.slitPlane
  · have h4 : -(Complex.I * -conj (χ ^ N)) = conj (-(Complex.I * χ ^ N)) := by simp
    rw [h4, Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.1 h).1, mul_pow, h2]
    simp only [map_mul, ← Complex.exp_conj, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_I,
      map_pow, map_ofNat]
    have h5 : Complex.exp (-(Real.pi * l * -Complex.I / 2)) =
        Complex.exp (-(Real.pi * l * Complex.I / 2)) * Complex.exp (Real.pi * l * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [h5]
    ring
  · simp [(refCut_eventually hη₀ h).self_of_nhds]

/-- The reference map: `A = refFun`, `B(χ) = e^{iπl} A(χ̄)`. -/
theorem isReference_refFun {m : ℕ} (hN : N ≠ 0) (hm : N * l = m) (hη₀ : 0 < η₀) :
    IsReference N l η₀ fun χ => (refFun N m l η₀ χ,
      Complex.exp (Real.pi * l * Complex.I) * refFun N m l η₀ (conj χ)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have harg {χ : ℂ} (h : |χ.arg| < Real.pi / N) : |(conj χ).arg| < Real.pi / N := by
    rw [Complex.arg_conj]
    split_ifs with h1
    · rwa [h1] at h
    · rwa [abs_neg]
  constructor
  · have h1 := contDiff_refFun N m l hη₀
    exact h1.prodMk (contDiff_const.mul (h1.comp Complex.conjCLE.contDiff))
  · constructor
    · intro χ _
      refine Prod.ext (refFun_deck hN hm χ) ?_
      set r := Complex.exp (2 * Real.pi * Complex.I / N)
      have h1 : r * conj r = 1 := by
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp [neg_div, map_ofNat]
      have h2 := refFun_deck (η₀ := η₀) hN hm (conj (r * χ))
      rw [map_mul, ← mul_assoc, h1, one_mul] at h2
      change _ * refFun N m l η₀ (conj (r * χ)) = _ * (_ * refFun N m l η₀ (conj χ))
      rw [h2, map_mul, Complex.exp_neg]
      field_simp
    · intro χ h1 h2
      change refFun N m l η₀ χ = 1
      rw [refFun_main hN hm h2 (.inl (h1.symm ▸ hη₀)), refCut_eq_one hη₀ (.inl h1),
        Complex.ofReal_one]
    · intro χ h1 h2
      have h3 : (conj χ ^ N).im = η₀ := by rw [← map_pow, Complex.conj_im, h1, neg_neg]
      change _ * refFun N m l η₀ (conj χ) = _
      rw [refFun_main hN hm (harg h2) (.inl (h3.symm ▸ hη₀)), refCut_eq_one hη₀ (.inl h3),
        Complex.ofReal_one, mul_one]
    · intro χ _
      refine Prod.ext (refFun_symm hN hm hη₀ χ) ?_
      set r := Complex.exp (Real.pi * Complex.I / N)
      have h1 : Complex.exp (2 * Real.pi * Complex.I / N) * conj r = r := by
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp
        ring
      have h2 := refFun_deck (η₀ := η₀) hN hm (conj r * χ)
      have h3 := refFun_symm (η₀ := η₀) hN hm hη₀ (conj χ)
      rw [← mul_assoc, h1] at h2
      rw [Complex.conj_conj, h2] at h3
      change _ * refFun N m l η₀ (conj (r * conj χ)) = conj (_ * refFun N m l η₀ (conj χ))
      have h4 : Complex.exp (Real.pi * l * Complex.I) =
          conj (Complex.exp (Real.pi * l * Complex.I)) *
            Complex.exp (2 * Real.pi * l * Complex.I) := by
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp
        ring
      rw [map_mul, map_mul, Complex.conj_conj, ← h3, ← mul_assoc, ← h4]
    · intro χ _
      refine Prod.ext ?_ ?_
      · change refFun N m l η₀ (conj χ) = _ * (_ * refFun N m l η₀ (conj χ))
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      · change _ * refFun N m l η₀ (conj (conj χ)) = _
        rw [Complex.conj_conj]
  · refine ⟨2, fun χ h1 h2 h3 => ?_⟩
    have h4 := abs_le.1 (show |(χ ^ N).im| ≤ η₀ from h1)
    have h5 : 2 ≤ |(χ ^ N).re| := h3.trans (le_abs_self _)
    refine Prod.ext ?_ ?_
    · change refFun N m l η₀ χ = 1
      rw [refFun_main hN hm h2 (.inr (by linarith)), refCut_eq_one hη₀ (.inr ⟨h4.1, h5⟩),
        Complex.ofReal_one]
    · change _ * refFun N m l η₀ (conj χ) = _
      have h6 : conj χ ^ N = conj (χ ^ N) := (map_pow _ _ _).symm
      rw [refFun_main hN hm (harg h2) (.inr (by rw [h6, Complex.conj_re]; linarith)),
        refCut_eq_one hη₀ (.inr (by rw [h6, Complex.conj_re, Complex.conj_im]
                                    exact ⟨by linarith [h4.2], h5⟩)), Complex.ofReal_one, mul_one]

end reference

/-- There is a reference map. -/
theorem exists_isReference {n k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ u, IsReference (n / n.gcd k) (k / n) η₀ u := by
  have hn : 0 < n := by omega
  have hg : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k hn
  refine ⟨_, isReference_refFun (m := k / n.gcd k)
    (Nat.div_pos (Nat.le_of_dvd hn (n.gcd_dvd_left k)) hg).ne' ?_ hη₀⟩
  have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h2 : (n.gcd k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  rw [Nat.cast_div (n.gcd_dvd_left k) h2, Nat.cast_div (n.gcd_dvd_right k) h2]
  field_simp

end WallAnyTwo
