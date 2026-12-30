/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.PeriodicMean
import LeanWalls.JunctionFixedPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three walls that meet: the symmetry of the linearised operator

Context: pure mathematics (a linear differential operator of first order on `ℝ × T²`, built from an
alternating 4-form). Paper: `papers/junction/junction.tex`, formula (Ly) and Lemma 4.1 (label
`l:sa`).

* `linOp Φ γ y v`: the operator `𝓛_y v = [v_t + γ v, y₁, y₂] + [Y, v₁, y₂] + [Y, y₁, v₂]`,
  `Y = y + y_t`.
* `linOp_sub`: the pointwise identity. The difference of the two sides is a divergence.
* `lemma_4_1`: the formal adjoint for the weight `γ` is the operator for the weight `-2 - γ`.
* `SymmetryExample.value`: an example with a corner in `t` in which both sides are `-1`.

Differences to the paper.
* The frame `N` does not occur. The statement is about the fields `v = N d`, `v' = N d'`.
* `Φ` is any alternating 4-form on a real vector space of finite dimension; in the paper `Φ = ⋆φ` on
  `ℝ⁷`.
* The fields are piecewise smooth in `t`: smooth on each of `n` slabs up to the boundary, and equal
  at the joints. The fields on a slab are given on all of `ℝ × ℝ²`; only their values on the slab
  occur in the statement. The test field vanishes at the two ends. (The points `t i` need not be
  increasing.)
-/

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Junction

/-- Integral over the torus `ℝ² / (ℤ b₀ + ℤ b₁)`, normalised to total mass 1. -/
noncomputable def torusMean (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, f (s • b 0 + s' • b 1)

/-- The three unit vectors of `ℝ × ℝ²`. -/
noncomputable def dir (i : Fin 3) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  ![(1, 0), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)] i

section fields

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The partial derivatives of a field on `ℝ × ℝ²`: `i = 0` is `∂_t`, `i = 1, 2` are `∂₁, ∂₂`. -/
noncomputable def pd (i : Fin 3) (f : ℝ × EuclideanSpace ℝ (Fin 2) → V)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : V :=
  fderiv ℝ f p (![(1, 0), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)] i)

theorem pd_eq (i : Fin 3) (f : ℝ × EuclideanSpace ℝ (Fin 2) → V)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : pd i f p = fderiv ℝ f p (dir i) := rfl

variable {f g : ℝ × EuclideanSpace ℝ (Fin 2) → V} {p : ℝ × EuclideanSpace ℝ (Fin 2)}

theorem contDiff_pd {m : ℕ∞} (hf : ContDiff ℝ (m + 1) f) (i : Fin 3) : ContDiff ℝ m (pd i f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem continuous_pd (hf : ContDiff ℝ 1 f) (i : Fin 3) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem pd_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    pd i (fun p => f p + g p) p = pd i f p + pd i g p := by
  rw [pd_eq, fderiv_fun_add hf hg]
  rfl

/-- Second derivatives are symmetric. -/
theorem pd_pd_comm (hf : ContDiff ℝ 2 f) (i k : Fin 3) : pd i (pd k f) p = pd k (pd i f) p := by
  have h1 (k : Fin 3) : HasFDerivAt (pd k f) ((fderiv ℝ (fderiv ℝ f) p).flip (dir k)) p := by
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
      ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) p
    refine (h2.hasFDerivAt.clm_apply (hasFDerivAt_const (dir k) p)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp
  have h3 : IsSymmSndFDerivAt ℝ f p := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [pd_eq, (h1 k).fderiv, pd_eq, (h1 i).fderiv]
  exact h3 (dir i) (dir k)

end fields

section alternating

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Φ : V [⋀^Fin 4]→L[ℝ] ℝ)

theorem swap₀₁ (a b c d : V) : Φ ![b, a, c, d] = -Φ ![a, b, c, d] := by
  refine Eq.trans (congrArg Φ ?_) (Φ.map_swap ![a, b, c, d] (show (0 : Fin 4) ≠ 1 by decide))
  ext i; fin_cases i <;> rfl

theorem swap₁₂ (a b c d : V) : Φ ![a, c, b, d] = -Φ ![a, b, c, d] := by
  refine Eq.trans (congrArg Φ ?_) (Φ.map_swap ![a, b, c, d] (show (1 : Fin 4) ≠ 2 by decide))
  ext i; fin_cases i <;> rfl

theorem swap₂₃ (a b c d : V) : Φ ![a, b, d, c] = -Φ ![a, b, c, d] := by
  refine Eq.trans (congrArg Φ ?_) (Φ.map_swap ![a, b, c, d] (show (2 : Fin 4) ≠ 3 by decide))
  ext i; fin_cases i <;> rfl

theorem alt_add₀ (a a' b c d : V) : Φ ![a + a', b, c, d] = Φ ![a, b, c, d] + Φ ![a', b, c, d] := by
  have h1 (x : V) : ![x, b, c, d] = Function.update ![a, b, c, d] 0 x := by
    ext i; fin_cases i <;> rfl
  rw [h1 (a + a'), h1 a', Φ.map_update_add, ← h1, ← h1]

theorem alt_smul₀ (r : ℝ) (a b c d : V) : Φ ![r • a, b, c, d] = r * Φ ![a, b, c, d] := by
  have h1 (x : V) : ![x, b, c, d] = Function.update ![a, b, c, d] 0 x := by
    ext i; fin_cases i <;> rfl
  rw [h1 (r • a), Φ.map_update_smul, ← h1, smul_eq_mul]

variable {a b c d : ℝ × EuclideanSpace ℝ (Fin 2) → V} {p : ℝ × EuclideanSpace ℝ (Fin 2)}

/-- The product rule for `Φ (a, b, c, d)`. -/
theorem pd_alt (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hc : DifferentiableAt ℝ c p) (hd : DifferentiableAt ℝ d p) (i : Fin 3) :
    pd i (fun p => Φ ![a p, b p, c p, d p]) p =
      Φ ![pd i a p, b p, c p, d p] + Φ ![a p, pd i b p, c p, d p] + Φ ![a p, b p, pd i c p, d p]
        + Φ ![a p, b p, c p, pd i d p] := by
  have h1 (k : Fin 4) : HasFDerivAt (![a, b, c, d] k)
      (![fderiv ℝ a p, fderiv ℝ b p, fderiv ℝ c p, fderiv ℝ d p] k) p := by
    fin_cases k
    exacts [ha.hasFDerivAt, hb.hasFDerivAt, hc.hasFDerivAt, hd.hasFDerivAt]
  have h2 := (hasFDerivAt_const Φ p).continuousAlternatingMap_apply h1
  have h3 (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
      (fun k => ![a, b, c, d] k q) = ![a q, b q, c q, d q] := by
    ext k; fin_cases k <;> rfl
  simp only [h3] at h2
  have e₀ (x : V) : Function.update ![a p, b p, c p, d p] 0 x = ![x, b p, c p, d p] := by
    ext k; fin_cases k <;> rfl
  have e₁ (x : V) : Function.update ![a p, b p, c p, d p] 1 x = ![a p, x, c p, d p] := by
    ext k; fin_cases k <;> rfl
  have e₂ (x : V) : Function.update ![a p, b p, c p, d p] 2 x = ![a p, b p, x, d p] := by
    ext k; fin_cases k <;> rfl
  have e₃ (x : V) : Function.update ![a p, b p, c p, d p] 3 x = ![a p, b p, c p, x] := by
    ext k; fin_cases k <;> rfl
  rw [pd_eq, h2.fderiv]
  simp [Fin.sum_univ_four, pd_eq, e₀, e₁, e₂, e₃]

theorem contDiff_alt {m : ℕ∞} (ha : ContDiff ℝ m a) (hb : ContDiff ℝ m b) (hc : ContDiff ℝ m c)
    (hd : ContDiff ℝ m d) : ContDiff ℝ m fun p => Φ ![a p, b p, c p, d p] := by
  refine Φ.toContinuousMultilinearMap.contDiff.comp (contDiff_pi.2 fun k => ?_)
  fin_cases k
  exacts [ha, hb, hc, hd]

end alternating

section operator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- (Ly): the linearisation `𝓛_y v`, with the weight function `γ`. -/
noncomputable def linOp (Φ : V [⋀^Fin 4]→L[ℝ] ℝ) (γ : ℝ → ℝ)
    (y v : ℝ × EuclideanSpace ℝ (Fin 2) → V) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : V :=
  bracket Φ (pd 0 v p + γ p.1 • v p) (pd 1 y p) (pd 2 y p)
    + bracket Φ (y p + pd 0 y p) (pd 1 v p) (pd 2 y p)
    + bracket Φ (y p + pd 0 y p) (pd 1 y p) (pd 2 v p)

variable (Φ : V [⋀^Fin 4]→L[ℝ] ℝ) (γ : ℝ → ℝ) {y v v' : ℝ × EuclideanSpace ℝ (Fin 2) → V}

theorem inner_linOp (p : ℝ × EuclideanSpace ℝ (Fin 2)) (w : V) :
    ⟪linOp Φ γ y v p, w⟫_ℝ = Φ ![pd 0 v p, pd 1 y p, pd 2 y p, w]
      + γ p.1 * Φ ![v p, pd 1 y p, pd 2 y p, w] + Φ ![y p + pd 0 y p, pd 1 v p, pd 2 y p, w]
      + Φ ![y p + pd 0 y p, pd 1 y p, pd 2 v p, w] := by
  rw [linOp, inner_add_left, inner_add_left, inner_bracket, inner_bracket, inner_bracket, alt_add₀,
    alt_smul₀]

/-- **The pointwise identity**: the difference of the two sides of Lemma 4.1 is a divergence. -/
theorem linOp_sub (hy : ContDiff ℝ 2 y) (hv : ContDiff ℝ 1 v) (hv' : ContDiff ℝ 1 v')
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ⟪linOp Φ γ y v p, v' p⟫_ℝ - ⟪v p, linOp Φ (fun s => -2 - γ s) y v' p⟫_ℝ =
      pd 0 (fun p => Φ ![v p, pd 1 y p, pd 2 y p, v' p]) p
        + pd 1 (fun p => Φ ![y p + pd 0 y p, v p, pd 2 y p, v' p]) p
        + pd 2 (fun p => Φ ![y p + pd 0 y p, pd 1 y p, v p, v' p]) p := by
  have d1 (k) : DifferentiableAt ℝ (pd k y) p :=
    (contDiff_pd (m := 1) hy k).differentiable one_ne_zero p
  have d2 : DifferentiableAt ℝ y p := hy.differentiable two_ne_zero p
  have d3 : DifferentiableAt ℝ (fun p => y p + pd 0 y p) p := d2.add (d1 0)
  have d4 : DifferentiableAt ℝ v p := hv.differentiable one_ne_zero p
  have d5 : DifferentiableAt ℝ v' p := hv'.differentiable one_ne_zero p
  rw [real_inner_comm _ (v p), inner_linOp, inner_linOp, pd_alt Φ d4 (d1 1) (d1 2) d5,
    pd_alt Φ d3 d4 (d1 2) d5, pd_alt Φ d3 (d1 1) d4 d5, pd_add d2 (d1 0), pd_add d2 (d1 0),
    pd_pd_comm hy 1 0, pd_pd_comm hy 2 0, pd_pd_comm hy 2 1]
  generalize pd 0 v p = v0
  generalize pd 1 v p = v1
  generalize pd 2 v p = v2
  generalize pd 0 v' p = w0
  generalize pd 1 v' p = w1
  generalize pd 2 v' p = w2
  generalize pd 0 (pd 1 y) p = y01
  generalize pd 0 (pd 2 y) p = y02
  generalize pd 1 (pd 2 y) p = y12
  generalize y p + pd 0 y p = Y
  generalize pd 1 y p = y1
  generalize pd 2 y p = y2
  generalize v p = u
  generalize v' p = w
  rw [alt_add₀, alt_add₀]
  -- the order `u, w` in all terms, `u` before the derivatives of `y`
  have s03 (a b c d : V) : Φ ![d, b, c, a] = -Φ ![a, b, c, d] := by
    rw [swap₂₃, swap₁₂, swap₀₁, swap₁₂, swap₂₃]
    ring
  have s02 (a b c d : V) : Φ ![c, b, a, d] = -Φ ![a, b, c, d] := by
    rw [swap₀₁, swap₁₂, swap₀₁]
    ring
  have s13 (a b c d : V) : Φ ![a, d, c, b] = -Φ ![a, b, c, d] := by
    rw [swap₁₂, swap₂₃, swap₁₂]
    ring
  linear_combination (2 + γ p.1) * s03 u y1 y2 w - s03 u y1 y2 w0 - s13 Y u y2 w1
    - swap₂₃ Φ Y y1 u w2 - swap₀₁ Φ u y01 y2 w - s02 u y1 y02 w - swap₁₂ Φ Y u y12 w
    - swap₀₁ Φ u y1 y2 w - s02 u y1 y2 w

end operator

section integrals

variable (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
  {f g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (t₀ t₁ : ℝ)

/-- The integral over a slab. -/
noncomputable def slabInt (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ s in t₀..t₁, torusMean b fun x => f (s, x)

theorem continuous_inner_int {X : Type*} [TopologicalSpace X] {f : X × ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x => ∫ s in (0 : ℝ)..1, f (x, s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x s => f (x, s)) hf 0 1

variable {b}

theorem continuous_torusMean (hf : Continuous f) :
    Continuous fun s => torusMean b fun x => f (s, x) := by
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.1.2 • b 0 + q.2 • b 1) := by fun_prop
  exact continuous_inner_int (continuous_inner_int h1)

theorem torusMean_add {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (hg : Continuous g) : torusMean b (fun x => f x + g x) = torusMean b f + torusMean b g := by
  have h1 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
      Continuous fun q : ℝ × ℝ => f (q.1 • b 0 + q.2 • b 1) := by fun_prop
  have h2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (s : ℝ) :
      Continuous fun s' : ℝ => f (s • b 0 + s' • b 1) := by fun_prop
  rw [torusMean, torusMean, torusMean, ← intervalIntegral.integral_add
    ((continuous_inner_int (h1 hf)).intervalIntegrable _ _)
    ((continuous_inner_int (h1 hg)).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_add
    ((h2 hf s).intervalIntegrable _ _) ((h2 hg s).intervalIntegrable _ _)

theorem slabInt_add (hf : Continuous f) (hg : Continuous g) :
    slabInt b t₀ t₁ (fun p => f p + g p) = slabInt b t₀ t₁ f + slabInt b t₀ t₁ g := by
  rw [slabInt, slabInt, slabInt, ← intervalIntegral.integral_add
    ((continuous_torusMean hf).intervalIntegrable _ _)
    ((continuous_torusMean hg).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun s _ => torusMean_add (by fun_prop) (by fun_prop)

theorem slabInt_neg (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :
    slabInt b t₀ t₁ (fun p => -f p) = -slabInt b t₀ t₁ f := by
  simp only [slabInt, torusMean, intervalIntegral.integral_neg]

/-- Exchange of two integrals of a continuous function. -/
theorem integral_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    ∫ s in a..b, ∫ t in c..d, f (s, t) = ∫ t in c..d, ∫ s in a..b, f (s, t) := by
  refine intervalIntegral_intervalIntegral_swap (F := fun s t => f (s, t)) ?_
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- Exchange of the integral in `t` with the integral over the torus. -/
theorem slabInt_eq (hf : Continuous f) :
    slabInt b t₀ t₁ f = torusMean b fun x => ∫ s in t₀..t₁, f (s, x) := by
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.1.2 • b 0 + q.2 • b 1) :=
    hf.comp (by fun_prop)
  have h2 (σ : ℝ) : Continuous fun q : ℝ × ℝ => f (q.1, σ • b 0 + q.2 • b 1) :=
    hf.comp (by fun_prop)
  refine (integral_swap (continuous_inner_int h1) t₀ t₁ 0 1).trans ?_
  exact intervalIntegral.integral_congr fun σ _ => integral_swap (h2 σ) t₀ t₁ 0 1

/-- The fundamental theorem of calculus in the direction `t`. -/
theorem integral_pd_zero (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ s in t₀..t₁, pd 0 f (s, x) = f (t₁, x) - f (t₀, x) := by
  have h1 : Continuous fun s : ℝ => pd 0 f (s, x) :=
    (continuous_pd hf 0).comp (continuous_id.prodMk continuous_const)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (s, x)) (fun s _ => ?_)
    (h1.intervalIntegrable _ _)
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact (hf.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s h2

theorem torusMean_neg (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    torusMean b (fun x => -f x) = -torusMean b f := by
  simp only [torusMean, intervalIntegral.integral_neg]

/-- The `t`-derivative: only the ends of the slab remain. -/
theorem slabInt_pd_zero (hf : ContDiff ℝ 1 f) :
    slabInt b t₀ t₁ (pd 0 f) =
      torusMean b (fun x => f (t₁, x)) - torusMean b fun x => f (t₀, x) := by
  have h1 (s : ℝ) : Continuous fun x => f (s, x) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun x => -f (t₀, x) := (h1 t₀).neg
  rw [slabInt_eq t₀ t₁ (continuous_pd hf 0), sub_eq_add_neg, ← torusMean_neg,
    ← torusMean_add (h1 t₁) h2]
  exact congrArg (torusMean b) (funext fun x => integral_pd_zero t₀ t₁ hf x)

/-- The derivatives along the torus integrate to zero. -/
theorem slabInt_pd_eq_zero (hf : ContDiff ℝ 1 f) (hper : ∀ k p, f (p + (0, b k)) = f p)
    {i : Fin 3} {w : EuclideanSpace ℝ (Fin 2)} (hi : dir i = (0, w)) :
    slabInt b t₀ t₁ (pd i f) = 0 := by
  have h1 (s : ℝ) : torusMean b (fun x => pd i f (s, x)) = 0 := by
    have h2 : ContDiff ℝ 1 fun x => f (s, x) := hf.comp (contDiff_const.prodMk contDiff_id)
    have h3 := integral_integral_fderiv_eq_zero_of_periodic b h2 (fun k x => by
      simpa using hper k (s, x)) w
    have h4 (x : EuclideanSpace ℝ (Fin 2)) :
        fderiv ℝ (fun x => f (s, x)) x w = pd i f (s, x) := by
      have h5 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (s, x))
          (ContinuousLinearMap.inr ℝ ℝ _) x := (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
      have h6 := (hf.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x h5
      rw [pd_eq, hi]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L w) h6.fderiv
    simp only [h4] at h3
    exact h3
  rw [slabInt]
  simp only [h1, intervalIntegral.integral_zero]

end integrals

section lemma41

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The derivatives along the torus depend on the values on the slice only. -/
theorem pd_congr_slice {f g : ℝ × EuclideanSpace ℝ (Fin 2) → V} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {s : ℝ} (h : ∀ x, f (s, x) = g (s, x)) {i : Fin 3}
    {w : EuclideanSpace ℝ (Fin 2)} (hi : dir i = (0, w)) (x : EuclideanSpace ℝ (Fin 2)) :
    pd i f (s, x) = pd i g (s, x) := by
  have key {f : ℝ × EuclideanSpace ℝ (Fin 2) → V} (hf : Differentiable ℝ f) :
      fderiv ℝ (fun x => f (s, x)) x w = pd i f (s, x) := by
    have h5 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (s, x))
        (ContinuousLinearMap.inr ℝ ℝ _) x := (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have h6 := (hf (s, x)).hasFDerivAt.comp x h5
    rw [pd_eq, hi]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] V => L w) h6.fderiv
  rw [← key hf, ← key hg, funext h]

theorem pd_periodic {f : ℝ × EuclideanSpace ℝ (Fin 2) → V} {e : ℝ × EuclideanSpace ℝ (Fin 2)}
    (h : ∀ p, f (p + e) = f p) (i : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    pd i f (p + e) = pd i f p := by
  rw [pd_eq, pd_eq, ← fderiv_comp_add_right, funext h]

variable [FiniteDimensional ℝ V] (Φ : V [⋀^Fin 4]→L[ℝ] ℝ) {γ : ℝ → ℝ}
  (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))

theorem continuous_inner_linOp (hγ : Continuous γ) {y v v' : ℝ × EuclideanSpace ℝ (Fin 2) → V}
    (hy : ContDiff ℝ 2 y) (hv : ContDiff ℝ 1 v) (hv' : ContDiff ℝ 1 v') :
    Continuous fun p => ⟪linOp Φ γ y v p, v' p⟫_ℝ := by
  have hy1 : ContDiff ℝ 1 y := hy.of_le one_le_two
  have h0 (a b c d : ℝ × EuclideanSpace ℝ (Fin 2) → V) (ha : Continuous a) (hb : Continuous b)
      (hc : Continuous c) (hd : Continuous d) : Continuous fun p => Φ ![a p, b p, c p, d p] :=
    contDiff_zero.1 (contDiff_alt (m := 0) Φ (contDiff_zero.2 ha) (contDiff_zero.2 hb)
      (contDiff_zero.2 hc) (contDiff_zero.2 hd))
  have hY := hy.continuous.add (continuous_pd hy1 0)
  simp only [inner_linOp]
  exact (((h0 _ _ _ _ (continuous_pd hv 0) (continuous_pd hy1 1) (continuous_pd hy1 2)
    hv'.continuous).add ((hγ.comp continuous_fst).mul (h0 _ _ _ _ hv.continuous
      (continuous_pd hy1 1) (continuous_pd hy1 2) hv'.continuous))).add
    (h0 _ _ _ _ hY (continuous_pd hv 1) (continuous_pd hy1 2) hv'.continuous)).add
    (h0 _ _ _ _ hY (continuous_pd hy1 1) (continuous_pd hv 2) hv'.continuous)

/-- Lemma 4.1 on one slab: only the boundary terms remain. -/
theorem slabInt_linOp_sub (hγ : Continuous γ) {y v v' : ℝ × EuclideanSpace ℝ (Fin 2) → V}
    (hy : ContDiff ℝ 2 y) (hv : ContDiff ℝ 1 v) (hv' : ContDiff ℝ 1 v')
    (hper : ∀ k p, y (p + (0, b k)) = y p ∧ v (p + (0, b k)) = v p ∧ v' (p + (0, b k)) = v' p)
    (t₀ t₁ : ℝ) :
    slabInt b t₀ t₁ (fun p => ⟪linOp Φ γ y v p, v' p⟫_ℝ)
        - slabInt b t₀ t₁ (fun p => ⟪v p, linOp Φ (fun s => -2 - γ s) y v' p⟫_ℝ) =
      torusMean b (fun x => Φ ![v (t₁, x), pd 1 y (t₁, x), pd 2 y (t₁, x), v' (t₁, x)])
        - torusMean b (fun x => Φ ![v (t₀, x), pd 1 y (t₀, x), pd 2 y (t₀, x), v' (t₀, x)]) := by
  have hp (k : Fin 3) : ContDiff ℝ 1 (pd k y) := contDiff_pd (m := 1) hy k
  have hY : ContDiff ℝ 1 fun p => y p + pd 0 y p := (hy.of_le one_le_two).add (hp 0)
  have c0 := contDiff_alt (m := 1) Φ hv (hp 1) (hp 2) hv'
  have c1 := contDiff_alt (m := 1) Φ hY hv (hp 2) hv'
  have c2 := contDiff_alt (m := 1) Φ hY (hp 1) hv hv'
  have hL := continuous_inner_linOp Φ hγ hy hv hv'
  have hR : Continuous fun p => ⟪v p, linOp Φ (fun s => -2 - γ s) y v' p⟫_ℝ := by
    simp only [real_inner_comm _ (v _)]
    exact continuous_inner_linOp Φ (continuous_const.sub hγ) hy hv' hv
  have hR' : Continuous fun p => -⟪v p, linOp Φ (fun s => -2 - γ s) y v' p⟫_ℝ := hR.neg
  have p1 := slabInt_pd_eq_zero (b := b) t₀ t₁ c1 (fun k p => by
    simp only [(hper k p).1, (hper k p).2.1, (hper k p).2.2, pd_periodic fun p => (hper k p).1])
    (i := 1) rfl
  have p2 := slabInt_pd_eq_zero (b := b) t₀ t₁ c2 (fun k p => by
    simp only [(hper k p).1, (hper k p).2.1, (hper k p).2.2, pd_periodic fun p => (hper k p).1])
    (i := 2) rfl
  rw [sub_eq_add_neg, ← slabInt_neg, ← slabInt_add t₀ t₁ hL hR']
  simp only [← sub_eq_add_neg, linOp_sub Φ γ hy hv hv']
  have c01 : Continuous fun p => pd 0 (fun p => Φ ![v p, pd 1 y p, pd 2 y p, v' p]) p
      + pd 1 (fun p => Φ ![y p + pd 0 y p, v p, pd 2 y p, v' p]) p :=
    (continuous_pd c0 0).add (continuous_pd c1 1)
  rw [slabInt_add t₀ t₁ c01 (continuous_pd c2 2),
    slabInt_add t₀ t₁ (continuous_pd c0 0) (continuous_pd c1 1), p1, p2, add_zero, add_zero]
  exact slabInt_pd_zero t₀ t₁ c0

/-- **Lemma 4.1** (symmetry). `y, v, v'` are continuous, and `C²`, `C¹`, `C¹` on each of the `n`
slabs `t i ≤ t ≤ t (i+1)` up to its boundary. In the paper `v = N d`, `v' = N d'`. -/
theorem lemma_4_1 (hγ : Continuous γ) (n : ℕ) (t : ℕ → ℝ)
    (y v v' : ℕ → ℝ × EuclideanSpace ℝ (Fin 2) → V) (hy : ∀ i, ContDiff ℝ 2 (y i))
    (hv : ∀ i, ContDiff ℝ 1 (v i)) (hv' : ∀ i, ContDiff ℝ 1 (v' i))
    (hper : ∀ i k p, y i (p + (0, b k)) = y i p ∧ v i (p + (0, b k)) = v i p ∧
      v' i (p + (0, b k)) = v' i p)
    (hglue : ∀ i x, y i (t (i + 1), x) = y (i + 1) (t (i + 1), x) ∧
      v i (t (i + 1), x) = v (i + 1) (t (i + 1), x) ∧
      v' i (t (i + 1), x) = v' (i + 1) (t (i + 1), x))
    (h0 : ∀ x, v' 0 (t 0, x) = 0) (h1 : ∀ x, v' n (t n, x) = 0) :
    ∑ i ∈ Finset.range n, ∫ s in t i..t (i + 1),
        torusMean b (fun x => ⟪linOp Φ γ (y i) (v i) (s, x), v' i (s, x)⟫_ℝ) =
      ∑ i ∈ Finset.range n, ∫ s in t i..t (i + 1),
        torusMean b (fun x => ⟪v i (s, x), linOp Φ (fun s => -2 - γ s) (y i) (v' i) (s, x)⟫_ℝ) := by
  let u : ℕ → ℝ := fun i => torusMean b fun x =>
    Φ ![v i (t i, x), pd 1 (y i) (t i, x), pd 2 (y i) (t i, x), v' i (t i, x)]
  have h2 (i : ℕ) : (∫ s in t i..t (i + 1),
      torusMean b (fun x => ⟪linOp Φ γ (y i) (v i) (s, x), v' i (s, x)⟫_ℝ)) -
      ∫ s in t i..t (i + 1),
        torusMean b (fun x => ⟪v i (s, x), linOp Φ (fun s => -2 - γ s) (y i) (v' i) (s, x)⟫_ℝ) =
      u (i + 1) - u i := by
    refine (slabInt_linOp_sub Φ b hγ (hy i) (hv i) (hv' i) (hper i) _ _).trans ?_
    have h3 (j) : Differentiable ℝ (y j) := (hy j).differentiable two_ne_zero
    have h4 (x) : pd 1 (y i) (t (i + 1), x) = pd 1 (y (i + 1)) (t (i + 1), x) :=
      pd_congr_slice (h3 i) (h3 (i + 1)) (fun x => (hglue i x).1) rfl x
    have h5 (x) : pd 2 (y i) (t (i + 1), x) = pd 2 (y (i + 1)) (t (i + 1), x) :=
      pd_congr_slice (h3 i) (h3 (i + 1)) (fun x => (hglue i x).1) rfl x
    simp only [u, h4, h5, (hglue i _).2.1, (hglue i _).2.2]
  have h3 (a b c : V) : Φ ![a, b, c, 0] = 0 := Φ.map_coord_zero 3 rfl
  have h4 : u n = 0 := by simp [u, h1, h3, torusMean]
  have h5 : u 0 = 0 := by simp [u, h0, h3, torusMean]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_range_sub, h4, h5, sub_zero]

end lemma41

/-! ### An example -/

namespace SymmetryExample

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩

/-- The volume form of `ℝ⁴`. -/
noncomputable def vol4 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.volumeForm.mkContinuous 1 fun m => by
    rw [one_mul]
    exact Orientation.abs_volumeForm_apply_le _ m

theorem vol4_apply (a b c d : EuclideanSpace ℝ (Fin 4)) :
    vol4 ![a, b, c, d] = Matrix.det !![a 0, b 0, c 0, d 0; a 1, b 1, c 1, d 1;
      a 2, b 2, c 2, d 2; a 3, b 3, c 3, d 3] := by
  change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.volumeForm ![a, b, c, d] = _
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 4) ℝ) rfl,
    Module.Basis.det_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]

/-- The coordinates `x₁, x₂` on `ℝ × ℝ²`. -/
noncomputable def crd (k : Fin 2) : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ ℝ _)

/-- The unit circle in the plane of the coordinates `i`, `j` of `ℝ⁴`. -/
noncomputable def circ (i j : Fin 4) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Real.cos θ • EuclideanSpace.single i 1 + Real.sin θ • EuclideanSpace.single j 1

theorem hasDerivAt_circ (i j : Fin 4) (θ : ℝ) :
    HasDerivAt (circ i j) (circ i j (θ + Real.pi / 2)) θ := by
  have h1 := ((Real.hasDerivAt_cos θ).smul_const (EuclideanSpace.single i (1 : ℝ))).add
    ((Real.hasDerivAt_sin θ).smul_const (EuclideanSpace.single j (1 : ℝ)))
  refine h1.congr_deriv ?_
  rw [circ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem contDiff_circ (i j : Fin 4) {m : ℕ∞} : ContDiff ℝ m (circ i j) := by
  unfold circ
  fun_prop

theorem pd_circ (i j : Fin 4) (k : Fin 2) (l : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    pd l (fun p => circ i j (crd k p)) p = crd k (dir l) • circ i j (crd k p + Real.pi / 2) := by
  have h1 := (hasDerivAt_circ i j (crd k p)).hasFDerivAt.comp p (crd k).hasFDerivAt
  rw [pd_eq]
  exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => L (dir l)) h1.fderiv).trans
    (by simp)

/-- The product of two circles in `ℝ⁴`. -/
noncomputable def torus (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  circ 0 1 (crd 0 p) + circ 2 3 (crd 1 p)

/-- The radius of the first circle. -/
noncomputable def fld (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  circ 0 1 (crd 0 p)

/-- The function of `t` with a corner at `t = 1`: `t` on the first slab, `2 - t` on the second. -/
noncomputable def hat : ℕ → ℝ → ℝ
  | 0, s => s
  | _ + 1, s => 2 - s

/-- The test field: the radius of the second circle, times `hat`. -/
noncomputable def tst (i : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  hat i p.1 • circ 2 3 (crd 1 p)

theorem contDiff_hat (i : ℕ) {m : ℕ∞} : ContDiff ℝ m (hat i) := by
  cases i
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The lattice `(2 π ℤ)²`. -/
noncomputable def lat : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul (w := fun _ => 2 * Real.pi)
    fun _ => (by positivity : 2 * Real.pi ≠ 0).isUnit

theorem crd_add_lat (k l : Fin 2) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    crd k (p + (0, lat l)) = crd k p + if k = l then 2 * Real.pi else 0 := by
  simp [crd, lat, Module.Basis.isUnitSMul_apply]

theorem circ_periodic (i j : Fin 4) (k l : Fin 2) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    circ i j (crd k (p + (0, lat l))) = circ i j (crd k p) := by
  rw [crd_add_lat]
  split_ifs
  · rw [circ, circ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [add_zero]

theorem crd_dir (k : Fin 2) (l : Fin 3) : crd k (dir l) = if l = k.succ then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [crd, dir]

theorem pd_torus (l : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    pd l torus p = crd 0 (dir l) • circ 0 1 (crd 0 p + Real.pi / 2)
      + crd 1 (dir l) • circ 2 3 (crd 1 p + Real.pi / 2) := by
  have h1 (i j k) : DifferentiableAt ℝ (fun p => circ i j (crd k p)) p :=
    ((contDiff_circ i j (m := 1)).comp (crd k).contDiff).differentiable one_ne_zero p
  exact (pd_add (h1 0 1 0) (h1 2 3 1) l).trans (by rw [pd_circ, pd_circ])

/-- The integrand on the left side. -/
theorem inner_linOp_example (i : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ⟪linOp vol4 (fun _ => 0) torus fld p, tst i p⟫_ℝ = -hat i p.1 := by
  have h1 (l) : pd l fld p = crd 0 (dir l) • circ 0 1 (crd 0 p + Real.pi / 2) := pd_circ 0 1 0 l p
  rw [inner_linOp]
  simp only [h1, pd_torus, crd_dir, torus, tst, vol4_apply, circ, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  have h2 : (Fin.succAbove 1 2 : Fin 4) = 3 := rfl
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h2]
  have e₀ := Real.sin_sq_add_cos_sq (crd 0 p)
  have e₁ := Real.sin_sq_add_cos_sq (crd 1 p)
  linear_combination -hat i p.1 * (Real.sin (crd 1 p) ^ 2 + Real.cos (crd 1 p) ^ 2) * e₀
    - hat i p.1 * e₁

/-- An example with `n = 2`, `V = ℝ⁴`, `Φ` the volume form, `y` the product of two circles, `γ = 0`,
and a test field with a corner at `t = 1`. Both sides are `-1`. -/
theorem value :
    ∑ i ∈ Finset.range 2, ∫ s in (i : ℝ)..((i + 1 : ℕ) : ℝ), torusMean lat (fun x =>
        ⟪linOp vol4 (fun _ => 0) torus fld (s, x), tst i (s, x)⟫_ℝ) = -1 ∧
      ∑ i ∈ Finset.range 2, ∫ s in (i : ℝ)..((i + 1 : ℕ) : ℝ), torusMean lat (fun x =>
        ⟪fld (s, x), linOp vol4 (fun _ => -2 - 0) torus (tst i) (s, x)⟫_ℝ) = -1 := by
  have hc (i j k) {m : ℕ∞} : ContDiff ℝ m fun p => circ i j (crd k p) :=
    (contDiff_circ i j).comp (crd k).contDiff
  have h1 := lemma_4_1 vol4 (γ := fun _ => 0) lat continuous_const 2 (fun i => (i : ℝ))
    (fun _ => torus) (fun _ => fld) tst
    (fun _ => (hc 0 1 0 (m := 2)).add (hc 2 3 1 (m := 2))) (fun _ => hc 0 1 0 (m := 1))
    (fun i => ((contDiff_hat i (m := 1)).comp contDiff_fst).smul (hc 2 3 1 (m := 1)))
    (fun i k p => by
      simp only [torus, fld, tst, circ_periodic, Prod.fst_add, add_zero, and_self])
    (fun i x => by
      refine ⟨rfl, rfl, ?_⟩
      cases i
      · norm_num [tst, hat]
      · rfl)
    (fun x => by simp [tst, hat]) (fun x => by simp [tst, hat])
  have h2 : ∑ i ∈ Finset.range 2, ∫ s in (i : ℝ)..((i + 1 : ℕ) : ℝ), torusMean lat (fun x =>
        ⟪linOp vol4 (fun _ => 0) torus fld (s, x), tst i (s, x)⟫_ℝ) = -1 := by
    simp only [inner_linOp_example, torusMean, intervalIntegral.integral_const]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hat, zero_add, sub_zero, one_smul,
      intervalIntegral.integral_neg, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat]
    rw [intervalIntegral.integral_sub (f := fun _ => 2) (g := fun x => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _), integral_id, integral_id,
      intervalIntegral.integral_const]
    norm_num
  exact ⟨h2, h1 ▸ h2⟩

end SymmetryExample

end Junction
