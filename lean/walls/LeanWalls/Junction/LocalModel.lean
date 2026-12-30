/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.FixedPointBall
import LeanWalls.Junction.Circle
import LeanWalls.JunctionFixedPoint
import Mathlib.Algebra.Order.Chebyshev

/-!
# Three walls that meet: the local model, an associative three-fold

Context: pure mathematics (existence of calibrated submanifolds by a contraction argument). Paper:
`papers/junction/junction.tex`, Section 5, Theorem 5.8 (label `t:C`).

The unknown is `y : ℝ × T² → ℝ⁷`; the map `F = e^t y` has associative tangent planes if and only if
`Ξ(y) = [Y, y₁, y₂] = 0`, `Y = y + y_t`. One looks for `y = ŷ + φ v` near an approximate solution
`ŷ`, with a positive weight `φ (t)`.

* `IsSmoothUpToParam`: the image is smooth, for maps of class `C¹`.
* `Xi_glue`: `Ξ(ŷ + φ v) / φ` is a constant plus a linear, a quadratic and a cubic term in `v`.
* `existsUnique_projected`: the projected equation has exactly one solution in a ball.
* `exists_associative_of_approx`: the solution gives an associative immersion of class `C¹`; this
  is `theorem_5_8` without the ends, with general numbers. Example: the cone, moved by `s₀ e_h`.
* `end_cone`, `end_infinity`: the rates (endsC), also for the derivative in `t`.
* `theorem_5_8`: Theorem 5.8, from the inputs named in its statement.

What is assumed in `theorem_5_8`, with the names of the hypotheses:
* computed by machine: Theorem 4.8 (`theorem_4_8`), Proposition 5.6 with the estimates of Section
  5.4 (`residue`, `linear`, `quadratic`, `cubic_term` and the bounds of the numbers), the numbers in
  `small` and `transversal`, `λ` (`hlam`);
* proved in the paper: Lemma 5.7 (`lemma_5_7`), Lemmas 5.2 and 5.3 (`hC1`, `small`, `decay`), the
  properties of `ŷ` and of the profile `n`, `ψ` (`hn` to `hyh1`; `hdeg`: the area of `n` is `12π`);
* quoted: associative immersions of class `C¹` have a smooth image (`regularity`).

Differences to the paper.
* The immersion is of class `C¹` and its image is smooth. The paper says "smooth immersion", but
  `ŷ` is only of class `C¹` in `t` (see `study/lean-claims/errata.md`).
* The unknown is `v`; the unknown of the paper is `e = Θ v`. The space `𝒴`, the operator
  `P f = 𝖭ᵀ Θ f`, its domain `𝒟`, and the space `𝒳` of the fields `v` are arbitrary.
* The cubic term is estimated for three different fields, with the constant `2 c₃`. The paper uses
  `c₃`; this is right as well, by Banach's theorem on symmetric multilinear forms on a Hilbert
  space, which is not used here.
* Uniqueness is in the ball of radius `5.5·10⁻⁹`, as in the theorem. Proposition 5.5 gives it for
  `2η/(1-δ) = 5.467·10⁻⁹`; the contraction constant for the larger ball is `0.8722`.
* The frame `𝖭` does not occur, so `IsTransversal` is about three of the seven columns of the matrix
  in the proof of Lemma 5.7.
-/

open MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### Smoothness of the image -/

/-- `F` is smooth up to the choice of the parameters: near every point there is a change of the
parameters, of class `C¹` in both directions, after which `F` is of class `C^∞`. This is what the
regularity theorem for minimal submanifolds of class `C¹` gives. It does not give that `F` itself
is smooth: `F = e^{s(t)} X_C(x)` with `s = t` for `t ≤ 0` and `s = t + t²` for `t ≥ 0` is a
parametrisation of the cone of Harvey and Lawson of class `C¹`, and it is not of class `C²`. -/
def IsSmoothUpToParam {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E → V) : Prop :=
  ∀ p, ∃ e : OpenPartialHomeomorph E E, p ∈ e.source ∧ ContDiffOn ℝ 1 e e.source ∧
    ContDiffOn ℝ 1 e.symm e.target ∧ ContDiffOn ℝ ∞ (F ∘ e.symm) e.target

/-- A smooth map after a homeomorphism of class `C¹`, for example the map in the definition. -/
theorem isSmoothUpToParam_comp {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V} (hF : ContDiff ℝ ∞ F) (e : E ≃ₜ E)
    (he : ContDiff ℝ 1 e) (he' : ContDiff ℝ 1 e.symm) : IsSmoothUpToParam (F ∘ e) := fun p => by
  refine ⟨e.toOpenPartialHomeomorph, mem_univ p, he.contDiffOn, he'.contDiffOn, ?_⟩
  refine hF.contDiffOn.congr fun x _ => ?_
  simp

/-! ### The equation for `y = ŷ + φ v` -/

section equation

variable {γ φ : ℝ → ℝ} {yh v v' : ℝ × E2 → E7} {p : ℝ × E2}

/-- `𝗐 = (½ (|y₁|² + |y₂|²))^{1/2}`. -/
noncomputable def wid (y : ℝ × E2 → E7) (p : ℝ × E2) : ℝ :=
  √((‖pd 1 y p‖ ^ 2 + ‖pd 2 y p‖ ^ 2) / 2)

/-- The symmetric bilinear form `𝖡₂(v, v')` of (cubic), with `z = v_t + γ v`. -/
noncomputable def symB₂ (γ : ℝ → ℝ) (yh v v' : ℝ × E2 → E7) (p : ℝ × E2) : E7 :=
  (2⁻¹ : ℝ) • (bracket starPhi (yh p + pd 0 yh p) (pd 1 v p) (pd 2 v' p)
    + bracket starPhi (yh p + pd 0 yh p) (pd 1 v' p) (pd 2 v p)
    + bracket starPhi (pd 0 v p + γ p.1 • v p) (pd 1 v' p) (pd 2 yh p)
    + bracket starPhi (pd 0 v' p + γ p.1 • v' p) (pd 1 v p) (pd 2 yh p)
    + bracket starPhi (pd 0 v p + γ p.1 • v p) (pd 1 yh p) (pd 2 v' p)
    + bracket starPhi (pd 0 v' p + γ p.1 • v' p) (pd 1 yh p) (pd 2 v p))

/-- The trilinear form `[z_v, v'₁, v''₂]`, with `𝖡₃(v)` on the diagonal. -/
noncomputable def triB₃ (γ : ℝ → ℝ) (v v' v'' : ℝ × E2 → E7) (p : ℝ × E2) : E7 :=
  bracket starPhi (pd 0 v p + γ p.1 • v p) (pd 1 v' p) (pd 2 v'' p)

theorem contDiff_weight (hγ : Continuous γ) (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t) :
    ContDiff ℝ 1 φ := by
  have h1 : Differentiable ℝ φ := fun t => (hφ' t).differentiableAt
  refine contDiff_one_iff_deriv.2 ⟨h1, ?_⟩
  rw [show deriv φ = fun t => (γ t - 1) * φ t from funext fun t => (hφ' t).deriv]
  exact (hγ.sub continuous_const).mul h1.continuous

theorem contDiff_glue (hγ : Continuous γ) (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (hyh : ContDiff ℝ 1 yh) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 fun p => yh p + φ p.1 • v p :=
  hyh.add (((contDiff_weight hγ hφ').comp contDiff_fst).smul hv)

theorem hasFDerivAt_glue (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (hyh : DifferentiableAt ℝ yh p) (hv : DifferentiableAt ℝ v p) :
    HasFDerivAt (fun p => yh p + φ p.1 • v p) (fderiv ℝ yh p + (φ p.1 • fderiv ℝ v p +
      (((γ p.1 - 1) * φ p.1) • ContinuousLinearMap.fst ℝ ℝ E2).smulRight (v p))) p :=
  hyh.hasFDerivAt.add (((hφ' p.1).comp_hasFDerivAt p hasFDerivAt_fst).smul hv.hasFDerivAt)

theorem pd_zero_glue (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (hyh : DifferentiableAt ℝ yh p) (hv : DifferentiableAt ℝ v p) :
    pd 0 (fun p => yh p + φ p.1 • v p) p =
      pd 0 yh p + (((γ p.1 - 1) * φ p.1) • v p + φ p.1 • pd 0 v p) := by
  rw [pd, (hasFDerivAt_glue hφ' hyh hv).fderiv]
  simp [pd, add_comm]

theorem pd_succ_glue (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (hyh : DifferentiableAt ℝ yh p) (hv : DifferentiableAt ℝ v p) (k : Fin 2) :
    pd k.succ (fun p => yh p + φ p.1 • v p) p = pd k.succ yh p + φ p.1 • pd k.succ v p := by
  rw [pd, (hasFDerivAt_glue hφ' hyh hv).fderiv]
  fin_cases k <;> simp [pd]

/-- (cubic) for the fields. -/
theorem Xi_glue (hφ : ∀ t, 0 < φ t) (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (hyh : Differentiable ℝ yh) (hv : Differentiable ℝ v) :
    (fun p => (φ p.1)⁻¹ • Xi (fun p => yh p + φ p.1 • v p) p) =
      (fun p => (φ p.1)⁻¹ • Xi yh p) + linOp starPhi γ yh v + (fun p => φ p.1 • symB₂ γ yh v v p) +
        fun p => φ p.1 ^ 2 • triB₃ γ v v v p := by
  funext p
  have h1 := cubic starPhi (yh p + pd 0 yh p) (pd 1 yh p) (pd 2 yh p) (v p) (pd 0 v p) (pd 1 v p)
    (pd 2 v p) (γ := γ p.1) (hφ p.1).ne'
  have h2 : pd 1 (fun p => yh p + φ p.1 • v p) p = _ := pd_succ_glue hφ' (hyh p) (hv p) 0
  have h3 : pd 2 (fun p => yh p + φ p.1 • v p) p = _ := pd_succ_glue hφ' (hyh p) (hv p) 1
  simp only [Pi.add_apply, Xi, linOp, symB₂, triB₃]
  rw [pd_zero_glue hφ' (hyh p) (hv p), h2, h3]
  rw [show yh p + φ p.1 • v p + (pd 0 yh p + (((γ p.1 - 1) * φ p.1) • v p + φ p.1 • pd 0 v p)) =
    yh p + pd 0 yh p + φ p.1 • v p + (((γ p.1 - 1) * φ p.1) • v p + φ p.1 • pd 0 v p) by abel]
  refine h1.trans ?_
  module

theorem pd_smul (r : ℝ) (hv : DifferentiableAt ℝ v p) (i : Fin 3) :
    pd i (r • v) p = r • pd i v p := by
  rw [pd, fderiv_const_smul hv]; rfl

theorem pd_sub (hv : DifferentiableAt ℝ v p) (hv' : DifferentiableAt ℝ v' p) (i : Fin 3) :
    pd i (v - v') p = pd i v p - pd i v' p := by
  rw [pd, fderiv_sub hv hv']; rfl

theorem linOp_add (hv : Differentiable ℝ v) (hv' : Differentiable ℝ v') :
    linOp starPhi γ yh (v + v') = linOp starPhi γ yh v + linOp starPhi γ yh v' := by
  funext p
  have h1 (i : Fin 3) : pd i (v + v') p = pd i v p + pd i v' p := pd_add (hv p) (hv' p) i
  simp only [Pi.add_apply, linOp, h1, smul_add]
  rw [add_add_add_comm (pd 0 v p)]
  simp only [bracket_add₁, bracket_add₂, bracket_add₃]
  abel

theorem linOp_smul (r : ℝ) (hv : Differentiable ℝ v) :
    linOp starPhi γ yh (r • v) = r • linOp starPhi γ yh v := by
  funext p
  simp only [Pi.smul_apply, linOp, pd_smul r (hv p)]
  rw [smul_comm (γ p.1), ← smul_add, bracket_smul₁, bracket_smul₂, bracket_smul₃, smul_add,
    smul_add]

theorem symB₂_sub (hv : Differentiable ℝ v) (hv' : Differentiable ℝ v') :
    (fun p => φ p.1 • symB₂ γ yh v v p) - (fun p => φ p.1 • symB₂ γ yh v' v' p) =
      fun p => φ p.1 • symB₂ γ yh (v + v') (v - v') p := by
  funext p
  have h1 (i : Fin 3) : pd i (v + v') p = pd i v p + pd i v' p := pd_add (hv p) (hv' p) i
  have h2 (i : Fin 3) := pd_sub (hv p) (hv' p) i
  have h3 : pd 0 v p + pd 0 v' p + γ p.1 • (v p + v' p) =
    (pd 0 v p + γ p.1 • v p) + (pd 0 v' p + γ p.1 • v' p) := by module
  have h4 : pd 0 v p - pd 0 v' p + γ p.1 • (v p - v' p) =
    (pd 0 v p + γ p.1 • v p) + (-1 : ℝ) • (pd 0 v' p + γ p.1 • v' p) := by module
  have h5 (a b : E7) : a - b = a + (-1 : ℝ) • b := by module
  simp only [Pi.sub_apply, Pi.add_apply, symB₂, h1, h2, h3, h4]
  simp only [h5 (pd _ _ _), bracket_add₁, bracket_add₂, bracket_add₃, bracket_smul₁, bracket_smul₂,
    bracket_smul₃]
  module

theorem triB₃_sub (hv : Differentiable ℝ v) (hv' : Differentiable ℝ v') :
    (fun p => φ p.1 ^ 2 • triB₃ γ v v v p) - (fun p => φ p.1 ^ 2 • triB₃ γ v' v' v' p) =
      (fun p => φ p.1 ^ 2 • triB₃ γ (v - v') v v p) +
        (fun p => φ p.1 ^ 2 • triB₃ γ v' (v - v') v p) +
        fun p => φ p.1 ^ 2 • triB₃ γ v' v' (v - v') p := by
  funext p
  have h2 (i : Fin 3) := pd_sub (hv p) (hv' p) i
  have h4 : pd 0 v p - pd 0 v' p + γ p.1 • (v p - v' p) =
    (pd 0 v p + γ p.1 • v p) + (-1 : ℝ) • (pd 0 v' p + γ p.1 • v' p) := by module
  have h5 (a b : E7) : a - b = a + (-1 : ℝ) • b := by module
  simp only [Pi.sub_apply, Pi.add_apply, triB₃, h2, h4]
  simp only [h5 (pd _ _ _), bracket_add₁, bracket_add₂, bracket_add₃, bracket_smul₁, bracket_smul₂,
    bracket_smul₃]
  module

end equation

/-! ### The fixed point -/

/-- The projected equation has exactly one solution in the ball of radius `ρ`. The unknown is
`x = L₁ v`. -/
theorem existsUnique_projected {yh : ℝ × E2 → E7} (hyh : ContDiff ℝ 1 yh) {γ φ : ℝ → ℝ}
    (hφ : ∀ t, 0 < φ t) (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (𝒳 : Submodule ℝ (ℝ × E2 → E7)) {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    [CompleteSpace 𝒴] (L₁ : 𝒳 ≃ₗ[ℝ] 𝒴) (𝒟 : Submodule ℝ (ℝ × E2 → E7)) (P : 𝒟 →ₗ[ℝ] 𝒴)
    {η δ b c₃ ρ : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hc₃ : 0 ≤ c₃) (hρ : 0 ≤ ρ)
    (h₁ : η + δ * ρ + b * ρ ^ 2 + c₃ * ρ ^ 3 ≤ ρ) (h₂ : δ + 2 * b * ρ + 3 * c₃ * ρ ^ 2 < 1)
    (residue : ∃ h, ‖P ⟨fun p => (φ p.1)⁻¹ • Xi yh p, h⟩‖ ≤ η)
    (linear : ∀ v : 𝒳, ∃ h, ‖P ⟨linOp starPhi γ yh v.1, h⟩ - L₁ v‖ ≤ δ * ‖L₁ v‖)
    (quadratic : ∀ v v' : 𝒳, ∃ h, ‖P ⟨fun p => φ p.1 • symB₂ γ yh v.1 v'.1 p, h⟩‖ ≤
      b * ‖L₁ v‖ * ‖L₁ v'‖)
    (cubic_term : ∀ v v' v'' : 𝒳, ∃ h, ‖P ⟨fun p => φ p.1 ^ 2 • triB₃ γ v.1 v'.1 v''.1 p, h⟩‖ ≤
      c₃ * ‖L₁ v‖ * ‖L₁ v'‖ * ‖L₁ v''‖)
    (hC1 : ∀ v ∈ 𝒳, ContDiff ℝ 1 v) :
    ∃! v : 𝒳, ‖L₁ v‖ ≤ ρ ∧
      ∃ h, P ⟨fun p => (φ p.1)⁻¹ • Xi (fun p => yh p + φ p.1 • v.1 p) p, h⟩ = 0 := by
  obtain ⟨hr, hr'⟩ := residue
  choose hl hl' using linear
  choose hq hq' using quadratic
  choose hc hc' using cubic_term
  have hd (v : 𝒳) : Differentiable ℝ v.1 := (hC1 v v.2).differentiable one_ne_zero
  -- the linear part
  let A₀ : 𝒴 →ₗ[ℝ] 𝒴 :=
    { toFun := fun x => P ⟨_, hl (L₁.symm x)⟩
      map_add' := fun x x' => by
        rw [← map_add]
        refine congrArg P (Subtype.ext ?_)
        rw [map_add]
        exact linOp_add (hd _) (hd _)
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg P (Subtype.ext ?_)
        rw [map_smul]
        exact linOp_smul r (hd _) }
  have hA (x : 𝒴) : ‖A₀ x - x‖ ≤ δ * ‖x‖ := by
    have h1 := hl' (L₁.symm x)
    rw [L₁.apply_symm_apply] at h1
    exact h1
  let A : 𝒴 →L[ℝ] 𝒴 := A₀.mkContinuous (δ + 1) fun x => by
    have h1 := norm_add_le (A₀ x - x) x
    rw [sub_add_cancel] at h1
    linarith [hA x]
  -- the terms of second and third order
  let Q : 𝒴 → 𝒴 := fun x => P ⟨_, hq (L₁.symm x) (L₁.symm x)⟩ +
    P ⟨_, hc (L₁.symm x) (L₁.symm x) (L₁.symm x)⟩
  have hQ (x y : 𝒴) : ‖Q x - Q y‖ ≤ (b * (‖x‖ + ‖y‖) +
      c₃ * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2)) * ‖x - y‖ := by
    set v := L₁.symm x with hv
    set w := L₁.symm y with hw
    have e1 : L₁ v = x := L₁.apply_symm_apply x
    have e2 : L₁ w = y := L₁.apply_symm_apply y
    have h1 : Q x - Q y = P ⟨_, hq (v + w) (v - w)⟩ + (P ⟨_, hc (v - w) v v⟩ +
        P ⟨_, hc w (v - w) v⟩ + P ⟨_, hc w w (v - w)⟩) := by
      rw [← map_add P ⟨_, hc (v - w) v v⟩, ← map_add P (_ + _)]
      change P _ + P _ - (P _ + P _) = _
      rw [add_sub_add_comm, ← map_sub, ← map_sub]
      exact congrArg₂ (· + ·) (congrArg P (Subtype.ext (symB₂_sub (hd v) (hd w))))
        (congrArg P (Subtype.ext (triB₃_sub (hd v) (hd w))))
    have h2 := hq' (v + w) (v - w)
    have h3 := hc' (v - w) v v
    have h4 := hc' w (v - w) v
    have h5 := hc' w w (v - w)
    rw [map_add, map_sub, e1, e2] at h2
    rw [map_sub, e1, e2] at h3 h4 h5
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le x y) hb)
      (norm_nonneg (x - y))
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add h2 (norm_add₃_le.trans
      (add_le_add_three h3 h4 h5))).trans ?_)
    linarith
  have h0 : Q 0 = 0 := by
    have h1 := hq' (L₁.symm 0) (L₁.symm 0)
    have h2 := hc' (L₁.symm 0) (L₁.symm 0) (L₁.symm 0)
    simp only [L₁.apply_symm_apply, norm_zero, mul_zero] at h1 h2
    simp only [Q]
    rw [norm_le_zero_iff.1 h1, norm_le_zero_iff.1 h2, add_zero]
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := existsUnique_zero_of_approx_inverse (A := A)
    (P := ContinuousLinearMap.id ℝ 𝒴) (Q := Q) (e := P ⟨_, hr⟩) (η := η) (δ := δ) (β := b)
    (γ := c₃) (R := ρ) Function.injective_id h0 hρ hb hc₃ hr'
    (ContinuousLinearMap.opNorm_le_bound _ hδ fun x => by
      rw [_root_.sub_apply, norm_sub_rev]
      exact hA x) (fun x _ y _ => hQ x y) h₁ h₂
  -- the equation in the form of the theorem
  have key (v : 𝒳) : ∃ h, P ⟨fun p => (φ p.1)⁻¹ • Xi (fun p => yh p + φ p.1 • v.1 p) p, h⟩ =
      P ⟨_, hr⟩ + A (L₁ v) + Q (L₁ v) := by
    have h1 := Xi_glue (γ := γ) hφ hφ' (hyh.differentiable one_ne_zero) (hd v)
    have h2 := 𝒟.add_mem (𝒟.add_mem (𝒟.add_mem hr (hl v)) (hq v v)) (hc v v v)
    refine ⟨by rw [h1]; exact h2, ?_⟩
    have h3 : P ⟨_, h2⟩ = P ⟨_, hr⟩ + P ⟨_, hl v⟩ + (P ⟨_, hq v v⟩ + P ⟨_, hc v v v⟩) := by
      rw [← map_add, ← map_add, ← map_add]
      exact congrArg P (Subtype.ext (add_assoc _ _ _))
    refine (congrArg P (Subtype.ext h1)).trans (h3.trans ?_)
    simp [A, A₀, Q]
  refine ⟨L₁.symm x, ⟨by simpa using hx, ?_⟩, fun v hv => ?_⟩
  · obtain ⟨h, h'⟩ := key (L₁.symm x)
    rw [L₁.apply_symm_apply, hx'] at h'
    exact ⟨h, h'⟩
  · obtain ⟨hv1, h, hv2⟩ := hv
    obtain ⟨h1, h'⟩ := key v
    exact (L₁.symm_apply_eq.2 (hu (L₁ v) ⟨by simpa using hv1, h'.symm.trans hv2⟩).symm).symm

/-! ### The immersion -/

/-- The vectors `y₁/𝗐`, `y₂/𝗐`, `Y/|Y|` are independent, uniformly: `1/c_T` is a lower bound for the
smallest singular value (in the paper for a larger matrix, with the frame `𝖭`). -/
def IsTransversal (y : ℝ × E2 → E7) (cT : ℝ) : Prop :=
  ∀ p, 0 < wid y p ∧ 0 < ‖y p + pd 0 y p‖ ∧ ∀ c : EuclideanSpace ℝ (Fin 3),
    ‖c‖ ≤ cT * ‖(c 0 / wid y p) • pd 1 y p + (c 1 / wid y p) • pd 2 y p +
      (c 2 / ‖y p + pd 0 y p‖) • (y p + pd 0 y p)‖

/-- Three vectors which are uniformly independent stay independent after a small change. -/
theorem linearIndependent_of_close {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : Fin 3 → V} {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) {cT κ : ℝ} (hcT : 0 ≤ cT)
    (hκ : cT * κ * √3 < 1)
    (ha : ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ cT * ‖∑ i, (c i / w i) • a i‖)
    (hb : ∀ i, ‖b i - a i‖ ≤ κ * w i) : LinearIndependent ℝ b := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => g i * w i
  have h0 (i) : c i / w i = g i := mul_div_cancel_right₀ _ (hw i).ne'
  have h1 := ha c
  simp only [h0] at h1
  have hκ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (hw 0)
  have h2 : ‖∑ i, g i • a i‖ ≤ κ * ∑ i, |c i| := by
    have h3 : ∑ i, g i • a i = -∑ i, g i • (b i - a i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, hg, zero_sub, neg_neg]
    rw [h3, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)).trans_eq ?_
    simp only [c, abs_mul, abs_of_pos (hw i)]
    ring
  have h3 : ∑ i, |c i| ≤ √3 * ‖c‖ := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |c i|)
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h4
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq]
    exact h4
  have h4 : ‖c‖ ≤ cT * κ * √3 * ‖c‖ := by
    refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans
      (mul_le_mul_of_nonneg_left h3 hκ0)) hcT).trans_eq ?_)
    ring
  have h5 : c = 0 := by
    by_contra h6
    have h7 := norm_pos_iff.2 h6
    nlinarith
  intro i
  rw [← h0 i, h5]
  simp

/-- A solution of the equation with independent derivatives gives an associative immersion. -/
theorem isAssociativeImmersion_of_Xi {y : ℝ × E2 → E7} (hy : Differentiable ℝ y)
    (h : ∀ p, Xi y p = 0) (hi : ∀ p, LinearIndependent ℝ ![pd 1 y p, pd 2 y p, y p + pd 0 y p]) :
    IsAssociativeImmersion (expMul y) := fun p => by
  have h1 := h p
  rw [Xi, bracket_starPhi, brk_eq_zero_iff] at h1
  rw [pd_zero_expMul (hy p), pd_one_expMul (hy p), pd_two_expMul (hy p), gram3_smul, phi_smul]
  refine ⟨?_, by rw [mul_pow, h1]; ring⟩
  have h2 : gram3 (y p + pd 0 y p) (pd 1 y p) (pd 2 y p) ≠ 0 := by
    have h3 := gram3_pos (hi p)
    rw [← gram3_cycl] at h3
    exact h3.ne'
  refine linearIndependent_of_gram3 ?_
  rw [gram3_smul]
  exact mul_ne_zero (pow_pos (Real.exp_pos _) 6).ne' h2

/-- **Existence near an approximate solution.** The equation `Ξ(ŷ + φ v) = 0` has exactly one
solution `v` in the ball of radius `R` of the space `𝒳`, and `F = e^t (ŷ + φ v)` is an associative
immersion of class `C¹`. The numbers are general; `h₁`, `h₂` are (NKcond). -/
theorem exists_associative_of_approx {yh : ℝ × E2 → E7} (hyh : ContDiff ℝ 1 yh) {γ φ : ℝ → ℝ}
    (hγ : Continuous γ) (hφ : ∀ t, 0 < φ t) (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (𝒳 : Submodule ℝ (ℝ × E2 → E7)) {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    [CompleteSpace 𝒴] (L₁ : 𝒳 ≃ₗ[ℝ] 𝒴) (𝒟 : Submodule ℝ (ℝ × E2 → E7)) (P : 𝒟 →ₗ[ℝ] 𝒴)
    {η δ b c₃ R cT κ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hb : 0 ≤ b) (hc₃ : 0 ≤ c₃)
    (hR : 2 * η / (1 - δ) ≤ R)
    (h₁ : δ + 2 * b * R + 3 * c₃ * R ^ 2 < 1) (h₂ : cT * κ * √3 < 1)
    (residue : ∃ h, ‖P ⟨fun p => (φ p.1)⁻¹ • Xi yh p, h⟩‖ ≤ η)
    (linear : ∀ v : 𝒳, ∃ h, ‖P ⟨linOp starPhi γ yh v.1, h⟩ - L₁ v‖ ≤ δ * ‖L₁ v‖)
    (quadratic : ∀ v v' : 𝒳, ∃ h, ‖P ⟨fun p => φ p.1 • symB₂ γ yh v.1 v'.1 p, h⟩‖ ≤
      b * ‖L₁ v‖ * ‖L₁ v'‖)
    (cubic_term : ∀ v v' v'' : 𝒳, ∃ h, ‖P ⟨fun p => φ p.1 ^ 2 • triB₃ γ v.1 v'.1 v''.1 p, h⟩‖ ≤
      c₃ * ‖L₁ v‖ * ‖L₁ v'‖ * ‖L₁ v''‖)
    (full : ∀ v : 𝒳, ‖L₁ v‖ ≤ R →
      (∃ h, P ⟨fun p => (φ p.1)⁻¹ • Xi (fun p => yh p + φ p.1 • v.1 p) p, h⟩ = 0) →
      ∀ p, Xi (fun p => yh p + φ p.1 • v.1 p) p = 0)
    (hC1 : ∀ v ∈ 𝒳, ContDiff ℝ 1 v)
    (small : ∀ v : 𝒳, ‖L₁ v‖ ≤ R → ∀ p, φ p.1 * ‖pd 1 v.1 p‖ ≤ κ * wid yh p ∧
      φ p.1 * ‖pd 2 v.1 p‖ ≤ κ * wid yh p ∧
      φ p.1 * ‖pd 0 v.1 p + γ p.1 • v.1 p‖ ≤ κ * ‖yh p + pd 0 yh p‖)
    (transversal : IsTransversal yh cT) :
    ∃ v : 𝒳, ‖L₁ v‖ ≤ 2 * η / (1 - δ) ∧
      ContDiff ℝ 1 (fun p => yh p + φ p.1 • v.1 p) ∧
      IsAssociativeImmersion (expMul fun p => yh p + φ p.1 • v.1 p) ∧
      ∀ v' : 𝒳, ‖L₁ v'‖ ≤ R → (∀ p, Xi (fun p => yh p + φ p.1 • v'.1 p) p = 0) → v' = v := by
  have hη : 0 ≤ η := by
    obtain ⟨h, h'⟩ := residue
    exact (norm_nonneg _).trans h'
  have hδ1 : 0 < 1 - δ := by linarith
  set ρ := 2 * η / (1 - δ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρη : ρ * (1 - δ) = 2 * η := div_mul_cancel₀ _ hδ1.ne'
  have hR0 := hρ0.trans hR
  -- the conditions of the fixed point theorem for every radius between `ρ` and `R`
  have key (r : ℝ) (h1 : ρ ≤ r) (h2 : r ≤ R) := by
    have hr := hρ0.trans h1
    have h3 : b * r ≤ b * R := mul_le_mul_of_nonneg_left h2 hb
    have h4 : c₃ * r ^ 2 ≤ c₃ * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h2 2) hc₃
    have h5 : δ + 2 * b * r + 3 * c₃ * r ^ 2 < 1 := by linarith
    have h6 : 0 ≤ c₃ * r ^ 2 := by positivity
    have h7 : η + δ * r + b * r ^ 2 + c₃ * r ^ 3 ≤ r := by
      have h8 := mul_le_mul_of_nonneg_right h1 hδ1.le
      have h9 := mul_le_mul_of_nonneg_right
        (show b * r + c₃ * r ^ 2 ≤ (1 - δ) / 2 by linarith) hr
      linarith
    exact existsUnique_projected hyh hφ hφ' 𝒳 L₁ 𝒟 P hδ0 hb hc₃ hr h7 h5 residue linear quadratic
      cubic_term hC1
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := key ρ le_rfl hR
  have hd : Differentiable ℝ yh := hyh.differentiable one_ne_zero
  have hdv : Differentiable ℝ v.1 := (hC1 v v.2).differentiable one_ne_zero
  have hy := contDiff_glue hγ hφ' hyh (hC1 v v.2)
  refine ⟨v, hv, hy, isAssociativeImmersion_of_Xi (hy.differentiable one_ne_zero)
    (full v (hv.trans hR) hv') fun p => ?_, fun v' h1 h2 => ?_⟩
  · obtain ⟨t1, t2, t3⟩ := transversal p
    obtain ⟨s1, s2, s3⟩ := small v (hv.trans hR) p
    have hcT : 0 ≤ cT := by
      have h1 := t3 (EuclideanSpace.single 0 1)
      rw [EuclideanSpace.orthonormal_single.1] at h1
      exact (pos_of_mul_pos_left (one_pos.trans_le h1) (norm_nonneg _)).le
    refine linearIndependent_of_close (a := ![pd 1 yh p, pd 2 yh p, yh p + pd 0 yh p])
      (w := ![wid yh p, wid yh p, ‖yh p + pd 0 yh p‖]) (Fin.forall_fin_succ.2 ⟨t1,
        Fin.forall_fin_two.2 ⟨t1, t2⟩⟩) hcT h₂ (fun c => ?_) (Fin.forall_fin_succ.2 ⟨?_,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    · rw [Fin.sum_univ_three]
      exact t3 c
    · change ‖pd 1 _ p - pd 1 yh p‖ ≤ κ * wid yh p
      rw [show pd 1 (fun p => yh p + φ p.1 • v.1 p) p = _ from pd_succ_glue hφ' (hd p) (hdv p) 0]
      change ‖pd 1 yh p + φ p.1 • pd 1 v.1 p - pd 1 yh p‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hφ _).le]
      exact s1
    · change ‖pd 2 _ p - pd 2 yh p‖ ≤ κ * wid yh p
      rw [show pd 2 (fun p => yh p + φ p.1 • v.1 p) p = _ from pd_succ_glue hφ' (hd p) (hdv p) 1]
      change ‖pd 2 yh p + φ p.1 • pd 2 v.1 p - pd 2 yh p‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hφ _).le]
      exact s2
    · change ‖yh p + φ p.1 • v.1 p + pd 0 _ p - (yh p + pd 0 yh p)‖ ≤ κ * ‖yh p + pd 0 yh p‖
      rw [pd_zero_glue hφ' (hd p) (hdv p), show yh p + φ p.1 • v.1 p + (pd 0 yh p +
        (((γ p.1 - 1) * φ p.1) • v.1 p + φ p.1 • pd 0 v.1 p)) - (yh p + pd 0 yh p) =
          φ p.1 • (pd 0 v.1 p + γ p.1 • v.1 p) by module, norm_smul,
        Real.norm_of_nonneg (hφ _).le]
      exact s3
  · obtain ⟨u, -, hu⟩ := key R hR le_rfl
    have h4 : (fun p => (φ p.1)⁻¹ • Xi (fun p => yh p + φ p.1 • v'.1 p) p) = 0 :=
      funext fun p => by rw [h2, smul_zero]; rfl
    refine (hu v' ⟨h1, by rw [h4]; exact 𝒟.zero_mem, ?_⟩).trans (hu v ⟨hv.trans hR, hv'⟩).symm
    rw [← map_zero P]
    exact congrArg P (Subtype.ext h4)

/-! ### Example: the cone, moved along the axis -/

section moved

/-- The unit vector in the direction `h`. -/
noncomputable def axisH : E7 := WithLp.toLp 2 (0, 1)

/-- The approximate solution `ŷ = X_C + s e_h`. -/
noncomputable def moved (s : ℝ) (p : ℝ × E2) : E7 := linkHL p.2 + s • axisH

theorem inner_axisH (q : E7) : ⟪axisH, q⟫ = q.snd := by
  rw [inner_E7]; simp [axisH]

theorem contDiff_moved (s : ℝ) : ContDiff ℝ 1 (moved s) :=
  ((contDiff_linkHL (m := 1)).comp contDiff_snd).add contDiff_const

theorem pd_moved (s : ℝ) (i : Fin 3) (p : ℝ × E2) :
    pd i (moved s) p = ![0, dd 0 linkHL p.2, dd 1 linkHL p.2] i := by
  rw [← pd_cone, pd, pd]
  congr 1
  exact fderiv_add_const _

/-- `Ξ(X_C + s e_h) = s [e_h, X_{C,1}, X_{C,2}]`. -/
theorem Xi_moved (s : ℝ) (p : ℝ × E2) :
    Xi (moved s) p = s • brk axisH (dd 0 linkHL p.2) (dd 1 linkHL p.2) := by
  have h1 : brk (linkHL p.2) (dd 0 linkHL p.2) (dd 1 linkHL p.2) = 0 := by
    rw [brk_eq_zero_iff, phi_linkHL, gram3_linkHL]
  rw [Xi, pd_moved, pd_moved, pd_moved]
  change bracket starPhi (linkHL p.2 + s • axisH + 0) (dd 0 linkHL p.2) (dd 1 linkHL p.2) = _
  rw [add_zero, bracket_add₁, bracket_smul₁, bracket_starPhi, bracket_starPhi, h1, zero_add]

/-- The bracket of the axis with the tangent plane of the link is not zero. -/
theorem brk_axisH_ne (x : E2) : brk axisH (dd 0 linkHL x) (dd 1 linkHL x) ≠ 0 := by
  have h1 (k : Fin 2) : ⟪axisH, dd k linkHL x⟫ = 0 := by
    rw [inner_axisH, dd_linkHL, hlVec_snd]
  have h2 : phi axisH (dd 0 linkHL x) (dd 1 linkHL x) = 0 := by
    rw [phi, dd_linkHL, dd_linkHL, hlVec_snd, hlVec_snd, Matrix.det_fin_three]
    simp [axisH, kap, hlVec_fst]
    exact Finset.sum_eq_zero fun j _ => by ring
  obtain ⟨-, -, h3, h4⟩ := linkHL_gram x
  rw [Ne, brk_eq_zero_iff, h2, gram3_eq, h1, h1, h3, h3, h4, inner_axisH]
  norm_num [axisH]

theorem one_le_norm_moved (s : ℝ) (p : ℝ × E2) : 1 ≤ ‖moved s p‖ := by
  have h1 := real_inner_le_norm (linkHL p.2) (moved s p)
  rwa [moved, inner_add_right, inner_smul_right, (linkHL_gram p.2).1, real_inner_comm, inner_axisH,
    show (linkHL p.2).snd = 0 from rfl, mul_zero, add_zero, norm_linkHL, one_mul] at h1

/-- The vectors of the frame of `X_C + s e_h` are orthogonal. -/
theorem isTransversal_moved (s : ℝ) : IsTransversal (moved s) 1 := fun p => by
  obtain ⟨h1, h2, h3, h4⟩ := linkHL_gram p.2
  have h5 (k : Fin 2) : ⟪axisH, dd k linkHL p.2⟫ = 0 := by
    rw [inner_axisH, dd_linkHL, hlVec_snd]
  have e0 : pd 0 (moved s) p = 0 := pd_moved s 0 p
  have e1 : pd 1 (moved s) p = dd 0 linkHL p.2 := pd_moved s 1 p
  have e2 : pd 2 (moved s) p = dd 1 linkHL p.2 := pd_moved s 2 p
  have n1 (k : Fin 2) : ‖dd k linkHL p.2‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, h3]
  have hw : wid (moved s) p ^ 2 = 1 / 2 := by
    rw [wid, Real.sq_sqrt (by positivity), e1, e2, n1, n1]; norm_num
  have hw0 : 0 < wid (moved s) p := by
    refine (Real.sqrt_nonneg _).lt_of_ne' fun h => ?_
    rw [wid, h] at hw
    norm_num at hw
  have o (k : Fin 2) : ⟪dd k linkHL p.2, moved s p⟫ = 0 := by
    rw [real_inner_comm, moved, inner_add_left, inner_smul_left, h2, h5]; simp
  have hY : 0 < ‖moved s p‖ := one_pos.trans_le (one_le_norm_moved s p)
  rw [e0, e1, e2, add_zero]
  refine ⟨hw0, hY, fun c => ?_⟩
  rw [one_mul]
  refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq (_ + _)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h3, h4, o,
    real_inner_comm (dd 0 linkHL p.2) (dd 1 linkHL p.2),
    real_inner_comm (dd _ linkHL p.2) (moved s p), real_inner_self_eq_norm_sq (moved s p)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h6 := hw0.ne'
  have h7 := hY.ne'
  simp only [conj_trivial]
  field_simp
  rw [hw]
  linear_combination (-2 * c 2 ^ 2 * ‖moved s p‖) * hw

/-- The space `𝒳` of the example: the constant fields `s e_h`. -/
noncomputable def axisLine : Submodule ℝ (ℝ × E2 → E7) := ℝ ∙ fun _ => axisH

theorem axisH_ne : (fun _ : ℝ × E2 => axisH) ≠ 0 := fun h => by
  have h1 := congrArg WithLp.snd (congrFun h 0)
  simp [axisH] at h1

/-- The coordinate `s e_h ↦ s`, the operator `L₁` of the example. -/
noncomputable def axisCoord : axisLine ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.toSpanNonzeroSingleton ℝ _ _ axisH_ne).symm

variable (v v' v'' : axisLine)

theorem axisLine_eq : v.1 = fun _ => axisCoord v • axisH :=
  (LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul ℝ _ _ axisH_ne v).symm

theorem pd_axisLine (i : Fin 3) (p : ℝ × E2) : pd i v.1 p = 0 := by
  rw [axisLine_eq, pd, fderiv_fun_const]; rfl

theorem moved_add (s : ℝ) :
    (fun p => moved s p + (1 : ℝ) • v.1 p) = moved (s + axisCoord v) := by
  funext p
  rw [axisLine_eq, moved, moved]
  module

theorem linOp_moved (s : ℝ) : linOp starPhi (fun _ => 1) (moved s) v.1 =
    fun p => axisCoord v • brk axisH (dd 0 linkHL p.2) (dd 1 linkHL p.2) := by
  funext p
  have z₂ (a c : E7) : bracket starPhi a 0 c = 0 := by simpa using bracket_smul₂ starPhi a 0 c 0
  have z₃ (a c : E7) : bracket starPhi a c 0 = 0 := by simpa using bracket_smul₃ starPhi a c 0 0
  simp only [linOp, pd_axisLine, z₂, z₃, add_zero, zero_add, one_smul]
  rw [axisLine_eq, bracket_smul₁, bracket_starPhi]
  exact congrArg₂ (fun a b => _ • brk axisH a b) (pd_moved s 1 p) (pd_moved s 2 p)

theorem symB₂_moved (s : ℝ) (p : ℝ × E2) : symB₂ (fun _ => 1) (moved s) v.1 v'.1 p = 0 := by
  have z₂ (a c : E7) : bracket starPhi a 0 c = 0 := by simpa using bracket_smul₂ starPhi a 0 c 0
  have z₃ (a c : E7) : bracket starPhi a c 0 = 0 := by simpa using bracket_smul₃ starPhi a c 0 0
  simp only [symB₂, pd_axisLine, z₂, z₃, add_zero, smul_zero]

theorem triB₃_moved (p : ℝ × E2) : triB₃ (fun _ => 1) v.1 v'.1 v''.1 p = 0 := by
  have z₂ (a c : E7) : bracket starPhi a 0 c = 0 := by simpa using bracket_smul₂ starPhi a 0 c 0
  simp only [triB₃, pd_axisLine, z₂]

/-- The map `P` of the example: the component of `f(0)` along `[e_h, X_{C,1}, X_{C,2}](0)`. -/
noncomputable def axisProj : (⊤ : Submodule ℝ (ℝ × E2 → E7)) →ₗ[ℝ] ℝ where
  toFun f := ⟪brk axisH (dd 0 linkHL 0) (dd 1 linkHL 0), f.1 0⟫ /
    ⟪brk axisH (dd 0 linkHL 0) (dd 1 linkHL 0), brk axisH (dd 0 linkHL 0) (dd 1 linkHL 0)⟫
  map_add' f g := by simp [inner_add_right, add_div]
  map_smul' r f := by simp [inner_smul_right, mul_div_assoc]

theorem axisProj_apply {f : ℝ × E2 → E7} {s : ℝ}
    (h : ∀ p, f p = s • brk axisH (dd 0 linkHL p.2) (dd 1 linkHL p.2)) (hf : f ∈ ⊤) :
    axisProj ⟨f, hf⟩ = s := by
  change ⟪_, f 0⟫ / _ = s
  rw [h, inner_smul_right]
  exact mul_div_cancel_right₀ _ (inner_self_ne_zero.2 (brk_axisH_ne 0))

theorem small_moved {s : ℝ} (h : ‖axisCoord v‖ ≤ 2 * |s|) (p : ℝ × E2) :
    1 * ‖pd 1 v.1 p‖ ≤ 2 * |s| * wid (moved s) p ∧
      1 * ‖pd 2 v.1 p‖ ≤ 2 * |s| * wid (moved s) p ∧
      1 * ‖pd 0 v.1 p + (1 : ℝ) • v.1 p‖ ≤ 2 * |s| * ‖moved s p + pd 0 (moved s) p‖ := by
  have h1 : 0 ≤ 2 * |s| * wid (moved s) p := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have h2 : ‖axisH‖ = 1 := by
    have h3 := real_inner_self_eq_norm_sq axisH
    rw [inner_axisH, show axisH.snd = 1 from rfl] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3.symm
  simp only [pd_axisLine, norm_zero, mul_zero]
  refine ⟨h1, h1, ?_⟩
  rw [show pd 0 (moved s) p = 0 from pd_moved s 0 p, axisLine_eq, zero_add, add_zero, one_smul,
    one_mul, norm_smul, h2, mul_one]
  exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_norm_moved s p))

/-- `ŷ = X_C + s₀ e_h` is not associative for `s₀ ≠ 0`; the theorem finds the correction `-s₀ e_h`
in the space of the constant fields `s e_h`. -/
example (s₀ : ℝ) (hs : s₀ ≠ 0) (hs' : |s₀| < 1 / 8) : (∃ p, Xi (moved s₀) p ≠ 0) ∧
    ∃ s : ℝ, |s| ≤ 2 * |s₀| ∧ IsAssociativeImmersion (expMul (moved (s₀ + s))) := by
  refine ⟨⟨0, by rw [Xi_moved]; exact smul_ne_zero hs (brk_axisH_ne 0)⟩, ?_⟩
  refine Exists.elim (exists_associative_of_approx (contDiff_moved s₀) (γ := fun _ => 1)
    (φ := fun _ => 1) continuous_const (fun _ => one_pos)
    (fun t => by simpa using hasDerivAt_const t (1 : ℝ)) axisLine axisCoord ⊤ axisProj
    (η := |s₀|) (δ := 0) (b := 0) (c₃ := 0) (R := 2 * |s₀|) (cT := 1) (κ := 2 * |s₀|) le_rfl
    one_pos le_rfl le_rfl (by simp) (by simp) ?_ ⟨Submodule.mem_top, ?_⟩
    (fun v => ⟨Submodule.mem_top, ?_⟩) (fun v v' => ⟨Submodule.mem_top, ?_⟩)
    (fun v v' v'' => ⟨Submodule.mem_top, ?_⟩) (fun v _ h p => ?_) (fun v hv => ?_)
    (fun v h p => small_moved v h p) (isTransversal_moved s₀)) fun v hv => ?_
  · have h1 : √3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [abs_nonneg s₀, Real.sqrt_nonneg 3]
  · rw [axisProj_apply (s := s₀) fun p => by rw [Xi_moved, inv_one, one_smul], Real.norm_eq_abs]
  · rw [axisProj_apply (s := axisCoord v) fun p => by rw [linOp_moved], sub_self, norm_zero,
      zero_mul]
  · rw [axisProj_apply (s := 0) fun p => by rw [symB₂_moved, smul_zero, zero_smul], norm_zero,
      zero_mul, zero_mul]
  · rw [axisProj_apply (s := 0) fun p => by rw [triB₃_moved, smul_zero, zero_smul], norm_zero,
      zero_mul, zero_mul, zero_mul]
  · obtain ⟨_, h⟩ := h
    simp only [moved_add v s₀] at h ⊢
    rw [axisProj_apply (s := s₀ + axisCoord v) fun p => by rw [Xi_moved, inv_one, one_smul]] at h
    rw [Xi_moved, h, zero_smul]
  · rw [show v = _ from axisLine_eq ⟨v, hv⟩]
    exact contDiff_const
  · obtain ⟨h1, -, h2, -⟩ := hv
    rw [moved_add v s₀] at h2
    exact ⟨axisCoord v, by simpa using h1, h2⟩

end moved

/-! ### The symmetries -/

theorem IsEquivariant.add {f g : E2 → E7} (hf : IsEquivariant f) (hg : IsEquivariant g) :
    IsEquivariant fun x => f x + g x where
  periodic k x := by rw [hf.periodic, hg.periodic]
  rot x := by rw [hf.rot, hg.rot]; ext j <;> [fin_cases j; skip] <;> simp
  shift x := by rw [hf.shift, hg.shift]; ext j <;> simp
  refl₂ x := by rw [hf.refl₂, hg.refl₂]; ext j <;> [fin_cases j; skip] <;> simp [add_comm]
  refl₁ x := by rw [hf.refl₁, hg.refl₁]; ext j <;> [fin_cases j; skip] <;> simp

/-! ### The two ends -/

section ends

variable {lam C₀ C₁ : ℝ} {n ψ : E2 → E7} {yh v : ℝ × E2 → E7} {γ φ : ℝ → ℝ}

/-- The difference of `y = ŷ + φ v` and `ŷ`, with the derivatives. -/
theorem glue_sub_le (hyh : Differentiable ℝ yh) (hv : Differentiable ℝ v) (hφ : ∀ t, 0 < φ t)
    (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t) {t A B : ℝ} {x : E2}
    (hA : φ t * (‖v (t, x)‖ + ‖pd 1 v (t, x)‖ + ‖pd 2 v (t, x)‖) ≤ A)
    (hB : φ t * ‖pd 0 v (t, x) + γ t • v (t, x)‖ ≤ B) :
    ‖yh (t, x) + φ t • v (t, x) - yh (t, x)‖ ≤ A ∧
      ‖pd 0 (fun p => yh p + φ p.1 • v p) (t, x) - pd 0 yh (t, x)‖ ≤ B + A ∧
      ∀ k, ‖dd k (fun x => yh (t, x) + φ t • v (t, x)) x - dd k (fun x => yh (t, x)) x‖ ≤ A := by
  have h0 := (hφ t).le
  have h1 := mul_nonneg h0 (norm_nonneg (v (t, x)))
  have h2 := mul_nonneg h0 (norm_nonneg (pd 1 v (t, x)))
  have h3 := mul_nonneg h0 (norm_nonneg (pd 2 v (t, x)))
  have h4 (u : E7) : ‖φ t • u‖ = φ t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [add_sub_cancel_left, h4]
    linarith
  · rw [pd_zero_glue hφ' (hyh _) (hv _), show pd 0 yh (t, x) + (((γ t - 1) * φ t) • v (t, x) +
      φ t • pd 0 v (t, x)) - pd 0 yh (t, x) = φ t • (pd 0 v (t, x) + γ t • v (t, x)) -
        φ t • v (t, x) by module]
    refine (norm_sub_le _ _).trans ?_
    rw [h4, h4]
    linarith
  · have hd : Differentiable ℝ fun p => yh p + φ p.1 • v p := fun p =>
      (hasFDerivAt_glue hφ' (hyh p) (hv p)).differentiableAt
    have h5 := dd_slice (k := k) (hd (t, x))
    have h6 := dd_slice (k := k) (hyh (t, x))
    rw [pd_succ_glue hφ' (hyh _) (hv _)] at h5
    rw [h6]
    refine le_trans (le_of_eq (congrArg _ (congrArg (· - _) h5))) ?_
    simp only []
    rw [add_sub_cancel_left, h4]
    fin_cases k
    · change φ t * ‖pd 1 v (t, x)‖ ≤ A
      linarith
    · change φ t * ‖pd 2 v (t, x)‖ ≤ A
      linarith

/-- (endsC) at the cone. -/
theorem end_cone (hyh : Differentiable ℝ yh) (hv : Differentiable ℝ v) (hφ : ∀ t, 0 < φ t)
    (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (hyh0 : ∀ t ≤ 0, ∀ x, ‖yh (t, x) - linkHL x‖ ≤ C₀ * Real.exp t ∧
      ‖pd 0 yh (t, x)‖ ≤ C₀ * Real.exp t ∧
      ∀ k, ‖dd k (fun x => yh (t, x)) x - dd k linkHL x‖ ≤ C₀ * Real.exp t)
    (decay : ∀ t x, φ t * (‖v (t, x)‖ + ‖pd 1 v (t, x)‖ + ‖pd 2 v (t, x)‖) ≤
        C₁ * min (Real.exp (0.22 * t)) (Real.exp (-0.875 * t)) ∧
      φ t * ‖pd 0 v (t, x) + γ t • v (t, x)‖ ≤
        C₁ * min (Real.exp (0.22 * t)) (Real.exp (-0.444 * t)))
    (hC₁ : 0 ≤ C₁) {t : ℝ} (ht : t ≤ 0) (x : E2) :
    ‖yh (t, x) + φ t • v (t, x) - linkHL x‖ ≤ (C₀ + 6 * C₁) * Real.exp (0.22 * t) ∧
      ‖pd 0 (fun p => yh p + φ p.1 • v p) (t, x)‖ ≤ (C₀ + 6 * C₁) * Real.exp (0.22 * t) ∧
      ∀ k, ‖dd k (fun x => yh (t, x) + φ t • v (t, x)) x - dd k linkHL x‖ ≤
        (C₀ + 6 * C₁) * Real.exp (0.22 * t) := by
  obtain ⟨h1, h2, h3⟩ := hyh0 t ht x
  obtain ⟨d1, d2⟩ := decay t x
  obtain ⟨g1, g2, g3⟩ := glue_sub_le hyh hv hφ hφ'
    (d1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₁))
    (d2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₁))
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos t)
  have h4 : C₀ * Real.exp t ≤ C₀ * Real.exp (0.22 * t) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC₀
  have h5 : 0 ≤ C₁ * Real.exp (0.22 * t) := mul_nonneg hC₁ (Real.exp_pos _).le
  refine ⟨?_, ?_, fun k => ?_⟩
  · linarith [norm_sub_le_norm_sub_add_norm_sub (yh (t, x) + φ t • v (t, x)) (yh (t, x))
      (linkHL x)]
  · linarith [norm_le_norm_sub_add (pd 0 (fun p => yh p + φ p.1 • v p) (t, x)) (pd 0 yh (t, x))]
  · linarith [g3 k, h3 k, norm_sub_le_norm_sub_add_norm_sub
      (dd k (fun x => yh (t, x) + φ t • v (t, x)) x) (dd k (fun x => yh (t, x)) x)
      (dd k linkHL x)]

/-- (endsC) at infinity. -/
theorem end_infinity (hlam : lam ∈ Icc 0.56970062420829 0.56970062422346)
    (hyh : Differentiable ℝ yh) (hv : Differentiable ℝ v) (hφ : ∀ t, 0 < φ t)
    (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    (hyh1 : ∀ t ≥ 0, ∀ x, let e := 0.40925 * Real.exp (-(1 - lam) * t)
      ‖yh (t, x) - n x - e • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ‖pd 0 yh (t, x) + ((1 - lam) * e) • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ∀ k, ‖dd k (fun x => yh (t, x)) x - dd k n x - e • dd k ψ x‖ ≤ C₀ * e ^ 2)
    (decay : ∀ t x, φ t * (‖v (t, x)‖ + ‖pd 1 v (t, x)‖ + ‖pd 2 v (t, x)‖) ≤
        C₁ * min (Real.exp (0.22 * t)) (Real.exp (-0.875 * t)) ∧
      φ t * ‖pd 0 v (t, x) + γ t • v (t, x)‖ ≤
        C₁ * min (Real.exp (0.22 * t)) (Real.exp (-0.444 * t)))
    (hC₁ : 0 ≤ C₁) {t : ℝ} (ht : 0 ≤ t) (x : E2) :
    let e := 0.40925 * Real.exp (-(1 - lam) * t)
    ‖yh (t, x) + φ t • v (t, x) - n x - e • ψ x‖ ≤ (C₀ + 6 * C₁) * e ^ 2 ∧
      ‖pd 0 (fun p => yh p + φ p.1 • v p) (t, x) + ((1 - lam) * e) • ψ x‖ ≤
        (C₀ + 6 * C₁) * Real.exp (-0.444 * t) ∧
      ∀ k, ‖dd k (fun x => yh (t, x) + φ t • v (t, x)) x - dd k n x - e • dd k ψ x‖ ≤
        (C₀ + 6 * C₁) * e ^ 2 := by
  intro e
  obtain ⟨h1, h2, h3⟩ : ‖yh (t, x) - n x - e • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ‖pd 0 yh (t, x) + ((1 - lam) * e) • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ∀ k, ‖dd k (fun x => yh (t, x)) x - dd k n x - e • dd k ψ x‖ ≤ C₀ * e ^ 2 := hyh1 t ht x
  obtain ⟨d1, d2⟩ := decay t x
  obtain ⟨g1, g2, g3⟩ := glue_sub_le hyh hv hφ hφ'
    (d1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁))
    (d2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁))
  have he : 0 < e := by positivity
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (by positivity)
  obtain ⟨l1, l2⟩ := hlam
  -- `e^{-0.875 t} ≤ 6 ε²` and `ε² ≤ e^{-0.444 t}`
  have e0 : e ^ 2 = 0.40925 ^ 2 * Real.exp (-2 * (1 - lam) * t) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have e1 : Real.exp (-0.875 * t) ≤ Real.exp (-2 * (1 - lam) * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht)
  have e2 : Real.exp (-2 * (1 - lam) * t) ≤ Real.exp (-0.444 * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht)
  have e3 : Real.exp (-0.875 * t) ≤ 6 * e ^ 2 := by
    rw [e0]
    linarith [Real.exp_pos (-2 * (1 - lam) * t)]
  have e4 : e ^ 2 ≤ Real.exp (-0.444 * t) := by
    rw [e0]
    linarith [Real.exp_pos (-2 * (1 - lam) * t)]
  have k1 := mul_le_mul_of_nonneg_left e3 hC₁
  have k2 := mul_le_mul_of_nonneg_left (e1.trans e2) hC₁
  have k3 := mul_le_mul_of_nonneg_left e4 hC₀
  have k4 : 0 ≤ C₁ * Real.exp (-0.444 * t) := mul_nonneg hC₁ (Real.exp_pos _).le
  refine ⟨?_, ?_, fun k => ?_⟩
  · have h5 := norm_add_le (yh (t, x) + φ t • v (t, x) - yh (t, x)) (yh (t, x) - n x - e • ψ x)
    rw [show yh (t, x) + φ t • v (t, x) - yh (t, x) + (yh (t, x) - n x - e • ψ x) =
      yh (t, x) + φ t • v (t, x) - n x - e • ψ x by abel] at h5
    linarith
  · have h5 := norm_add_le (pd 0 (fun p => yh p + φ p.1 • v p) (t, x) - pd 0 yh (t, x))
      (pd 0 yh (t, x) + ((1 - lam) * e) • ψ x)
    rw [← add_assoc, sub_add_cancel] at h5
    linarith
  · have h5 := norm_add_le (dd k (fun x => yh (t, x) + φ t • v (t, x)) x -
      dd k (fun x => yh (t, x)) x) (dd k (fun x => yh (t, x)) x - dd k n x - e • dd k ψ x)
    rw [← add_sub_assoc, sub_add_sub_cancel] at h5
    linarith [g3 k, h3 k]

/-- The rates at the cone give the convergence in `C¹`. -/
theorem tendsToLink_cone {y : ℝ × E2 → E7} {C : ℝ}
    (h : ∀ t ≤ 0, ∀ x, ‖y (t, x) - linkHL x‖ ≤ C * Real.exp (0.22 * t) ∧
      ‖pd 0 y (t, x)‖ ≤ C * Real.exp (0.22 * t) ∧
      ∀ k, ‖dd k (fun x => y (t, x)) x - dd k linkHL x‖ ≤ C * Real.exp (0.22 * t)) :
    TendsToLink y atBot linkHL := by
  intro δ hδ
  have h1 : Tendsto (fun t => C * Real.exp (0.22 * t)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 0.22))).const_mul C
  filter_upwards [h1.eventually_lt_const hδ, eventually_le_atBot 0] with t h2 ht x
  obtain ⟨h3, h4, h5⟩ := h t ht x
  exact ⟨h3.trans_lt h2, h4.trans_lt h2, fun k => (h5 k).trans_lt h2⟩

/-- The coefficient `ψ` and its derivatives are bounded: compare two values of `t`. -/
theorem exists_bound_profile (hlam : lam < 1) (hyh : ContDiff ℝ 1 yh)
    (hper : ∀ t k x, yh (t, x + latT k) = yh (t, x))
    (hyh1 : ∀ t ≥ 0, ∀ x, let e := 0.40925 * Real.exp (-(1 - lam) * t)
      ‖yh (t, x) - n x - e • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ‖pd 0 yh (t, x) + ((1 - lam) * e) • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ∀ k, ‖dd k (fun x => yh (t, x)) x - dd k n x - e • dd k ψ x‖ ≤ C₀ * e ^ 2) :
    ∃ B, ∀ x, ‖ψ x‖ ≤ B ∧ ∀ k, ‖dd k ψ x‖ ≤ B := by
  obtain ⟨K₀, hK₀⟩ := exists_bound hyh.continuous hper 0 1
  have h1 (i : Fin 3) : ∃ K, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖pd i yh (t, x)‖ ≤ K := by
    refine exists_bound (continuous_pd hyh i) (fun t k x => ?_) 0 1
    have h2 := pd_periodic (e := (0, latT k)) (f := yh) (fun p => by
      rw [show p + (0, latT k) = (p.1, p.2 + latT k) from Prod.ext (add_zero _) rfl, hper]) i (t, x)
    rwa [show (t, x) + (0, latT k) = (t, x + latT k) from Prod.ext (add_zero _) rfl] at h2
  choose K hK using h1
  set a : ℝ := 0.40925 * Real.exp (-(1 - lam) * 0) with ha
  set b : ℝ := 0.40925 * Real.exp (-(1 - lam) * 1) with hb
  have hab : 0 < a - b := by
    have : Real.exp (-(1 - lam) * 1) < Real.exp (-(1 - lam) * 0) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [ha, hb]
    linarith
  -- two values `u₀, u₁` with the same limit and the coefficient `w`
  have key {u₀ u₁ m w : E7} {M : ℝ} (k₀ : ‖u₀‖ ≤ M) (k₁ : ‖u₁‖ ≤ M)
      (h₀ : ‖u₀ - m - a • w‖ ≤ C₀ * a ^ 2) (h₁ : ‖u₁ - m - b • w‖ ≤ C₀ * b ^ 2) :
      ‖w‖ ≤ (2 * M + C₀ * a ^ 2 + C₀ * b ^ 2) / (a - b) := by
    rw [le_div_iff₀ hab, mul_comm, ← Real.norm_of_nonneg hab.le, ← norm_smul,
      show (a - b) • w = u₀ - u₁ - ((u₀ - m - a • w) - (u₁ - m - b • w)) by module]
    linarith [norm_sub_le (u₀ - u₁) ((u₀ - m - a • w) - (u₁ - m - b • w)), norm_sub_le u₀ u₁,
      norm_sub_le (u₀ - m - a • w) (u₁ - m - b • w)]
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs (t : ℝ) (k : Fin 2) (x : E2) : dd k (fun x => yh (t, x)) x = pd k.succ yh (t, x) :=
    dd_slice (hyh.differentiable one_ne_zero (t, x)) k
  refine ⟨(2 * (|K₀| + |K 1| + |K 2|) + C₀ * a ^ 2 + C₀ * b ^ 2) / (a - b), fun x => ?_⟩
  have l0 := le_abs_self K₀
  have l1 := le_abs_self (K 1)
  have l2 := le_abs_self (K 2)
  have l0' := abs_nonneg K₀
  have l1' := abs_nonneg (K 1)
  have l2' := abs_nonneg (K 2)
  obtain ⟨h₀, -, h₀'⟩ := hyh1 0 le_rfl x
  obtain ⟨h₁, -, h₁'⟩ := hyh1 1 zero_le_one x
  refine ⟨key ((hK₀ 0 m0 x).trans (by linarith)) ((hK₀ 1 m1 x).trans (by linarith)) h₀ h₁,
    fun k => key (u₀ := dd k (fun x => yh (0, x)) x) (u₁ := dd k (fun x => yh (1, x)) x) ?_ ?_
      (h₀' k) (h₁' k)⟩
  · rw [hs]
    fin_cases k
    · exact (hK 1 0 m0 x).trans (by linarith)
    · exact (hK 2 0 m0 x).trans (by linarith)
  · rw [hs]
    fin_cases k
    · exact (hK 1 1 m1 x).trans (by linarith)
    · exact (hK 2 1 m1 x).trans (by linarith)

/-- The rates at infinity give the convergence in `C¹`. -/
theorem tendsToLink_infinity (hlam : lam < 1) {y : ℝ × E2 → E7} {C B : ℝ}
    (hB : ∀ x, ‖ψ x‖ ≤ B ∧ ∀ k, ‖dd k ψ x‖ ≤ B)
    (h : ∀ t ≥ 0, ∀ x, let e := 0.40925 * Real.exp (-(1 - lam) * t)
      ‖y (t, x) - n x - e • ψ x‖ ≤ C * e ^ 2 ∧
      ‖pd 0 y (t, x) + ((1 - lam) * e) • ψ x‖ ≤ C * Real.exp (-0.444 * t) ∧
      ∀ k, ‖dd k (fun x => y (t, x)) x - dd k n x - e • dd k ψ x‖ ≤ C * e ^ 2) :
    TendsToLink y atTop n := by
  intro δ hδ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have h0 : Tendsto (fun t => 0.40925 * Real.exp (-(1 - lam) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(1 - lam) < 0))).const_mul 0.40925
  have h1 : Tendsto (fun t => C * Real.exp (-0.444 * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-0.444 : ℝ) < 0))).const_mul C
  have h2 : Tendsto (fun t => C * (0.40925 * Real.exp (-(1 - lam) * t)) ^ 2 +
      0.40925 * Real.exp (-(1 - lam) * t) * B) atTop (𝓝 0) := by
    simpa using ((h0.pow 2).const_mul C).add (h0.mul_const B)
  have h3 : Tendsto (fun t => C * Real.exp (-0.444 * t) +
      (1 - lam) * (0.40925 * Real.exp (-(1 - lam) * t)) * B) atTop (𝓝 0) := by
    simpa using h1.add ((h0.const_mul (1 - lam)).mul_const B)
  filter_upwards [h2.eventually_lt_const hδ, h3.eventually_lt_const hδ, eventually_ge_atTop 0]
    with t k2 k3 ht x
  obtain ⟨q1, q2, q3⟩ := h t ht x
  obtain ⟨b1, b2⟩ := hB x
  have he : 0 ≤ 0.40925 * Real.exp (-(1 - lam) * t) := by positivity
  set e := 0.40925 * Real.exp (-(1 - lam) * t)
  -- a difference with the first order term
  have key {u w : E7} {q s r : ℝ} (hs : 0 ≤ s) (hw : ‖w‖ ≤ B) (hu : ‖u - s • w‖ ≤ q)
      (hr : q + s * B < r) : ‖u‖ < r := by
    have k := norm_le_norm_sub_add u (s • w)
    rw [norm_smul, Real.norm_of_nonneg hs] at k
    linarith [mul_le_mul_of_nonneg_left hw hs]
  refine ⟨key he b1 q1 k2, ?_, fun k => key he (b2 k) (q3 k) k2⟩
  refine key (s := (1 - lam) * e) (w := -ψ x) (mul_nonneg (by linarith) he) (by rwa [norm_neg])
    ?_ k3
  rwa [smul_neg, sub_neg_eq_add]

end ends

/-! ### The theorem -/

/-- **Theorem 5.8** of `junction.tex`, from Theorem 4.8, the numbers of Proposition 5.6, Lemma 5.7
and the regularity theorem. The abstract objects are the space `𝒴`, the map
`P f = 𝖭ᵀ Θ f` and the space `𝒳` of the fields `v = Θ⁻¹ 𝖭 d`; the fields, the equation and the ends
are those of the paper. -/
theorem theorem_5_8 {lam : ℝ} (hlam : lam ∈ Icc 0.56970062420829 0.56970062422346)
    -- the profile at infinity: the conformal map `n` of degree 3 and `ψ`
    {n ψ : E2 → E7} (hn : ContDiff ℝ ∞ n) (hn1 : ∀ x, ‖n x‖ = 1)
    (hdeg : torusInt (fun x => √(gram3 (n x) (dd 0 n x) (dd 1 n x))) = 12 * Real.pi)
    -- the approximate solution
    {yh : ℝ × E2 → E7} (hyh : ContDiff ℝ 1 yh) (hyhG : ∀ t, IsEquivariant fun x => yh (t, x))
    {C₀ : ℝ}
    (hyh0 : ∀ t ≤ 0, ∀ x, ‖yh (t, x) - linkHL x‖ ≤ C₀ * Real.exp t ∧
      ‖pd 0 yh (t, x)‖ ≤ C₀ * Real.exp t ∧
      ∀ k, ‖dd k (fun x => yh (t, x)) x - dd k linkHL x‖ ≤ C₀ * Real.exp t)
    (hyh1 : ∀ t ≥ 0, ∀ x, let e := 0.40925 * Real.exp (-(1 - lam) * t)
      ‖yh (t, x) - n x - e • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ‖pd 0 yh (t, x) + ((1 - lam) * e) • ψ x‖ ≤ C₀ * e ^ 2 ∧
      ∀ k, ‖dd k (fun x => yh (t, x)) x - dd k n x - e • dd k ψ x‖ ≤ C₀ * e ^ 2)
    -- the weight
    {γ φ : ℝ → ℝ} (hγ : Continuous γ) (hφ : ∀ t, 0 < φ t)
    (hφ' : ∀ t, HasDerivAt φ ((γ t - 1) * φ t) t)
    -- the spaces, and Theorem 4.8: `v ↦ 𝖭ᵀ 𝓛₁ Θ v` is bijective
    (𝒳 : Submodule ℝ (ℝ × E2 → E7)) {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    [CompleteSpace 𝒴] (theorem_4_8 : 𝒳 ≃ₗ[ℝ] 𝒴)
    -- `f ↦ 𝖭ᵀ Θ f`, on a space `𝒟` of fields
    (𝒟 : Submodule ℝ (ℝ × E2 → E7)) (P : 𝒟 →ₗ[ℝ] 𝒴)
    -- Proposition 5.6 with the estimates of Section 5.4
    {η δ₀ δ₁ b c₃ : ℝ} (hη : η ≤ 1.148e-9) (hδ₀ : δ₀ ≤ 0.276) (hδ₁ : δ₁ ≤ 0.304)
    (hb : b ≤ 2.65e7) (hc₃ : c₃ ≤ 3.62e12)
    (residue : ∃ h, ‖P ⟨fun p => (φ p.1)⁻¹ • Xi yh p, h⟩‖ ≤ η)
    (linear : ∀ v : 𝒳, ∃ h, ‖P ⟨linOp starPhi γ yh v.1, h⟩ - theorem_4_8 v‖ ≤
      (δ₀ + δ₁) * ‖theorem_4_8 v‖)
    (quadratic : ∀ v v' : 𝒳, ∃ h, ‖P ⟨fun p => φ p.1 • symB₂ γ yh v.1 v'.1 p, h⟩‖ ≤
      b * ‖theorem_4_8 v‖ * ‖theorem_4_8 v'‖)
    -- `c₃` is the constant of the paper, for `v = v' = v''`. For three fields it holds by Banach's
    -- theorem on symmetric forms, which is not used here: hence the factor 2
    (cubic_term : ∀ v v' v'' : 𝒳, ∃ h, ‖P ⟨fun p => φ p.1 ^ 2 • triB₃ γ v.1 v'.1 v''.1 p, h⟩‖ ≤
      2 * c₃ * ‖theorem_4_8 v‖ * ‖theorem_4_8 v'‖ * ‖theorem_4_8 v''‖)
    -- Lemma 5.7
    (lemma_5_7 : ∀ v : 𝒳, ‖theorem_4_8 v‖ ≤ 5.5e-9 →
      (∃ h, P ⟨fun p => (φ p.1)⁻¹ • Xi (fun p => yh p + φ p.1 • v.1 p) p, h⟩ = 0) →
      ∀ p, Xi (fun p => yh p + φ p.1 • v.1 p) p = 0)
    -- Lemmas 5.2, 5.3: the fields of `𝒳` are `C¹`, equivariant, small in the ball, and decay
    (hC1 : ∀ v ∈ 𝒳, ContDiff ℝ 1 v ∧ ∀ t, IsEquivariant fun x => v (t, x))
    (small : ∀ v : 𝒳, ‖theorem_4_8 v‖ ≤ 5.5e-9 → ∀ p, φ p.1 * ‖pd 1 v.1 p‖ ≤ 0.01 * wid yh p ∧
      φ p.1 * ‖pd 2 v.1 p‖ ≤ 0.01 * wid yh p ∧
      φ p.1 * ‖pd 0 v.1 p + γ p.1 • v.1 p‖ ≤ 0.01 * ‖yh p + pd 0 yh p‖)
    -- the number `c_T` in the proof of Lemma 5.7
    (transversal : IsTransversal yh 2.68)
    (decay : ∀ v : 𝒳, ∃ C : ℝ, ∀ t x,
      φ t * (‖v.1 (t, x)‖ + ‖pd 1 v.1 (t, x)‖ + ‖pd 2 v.1 (t, x)‖) ≤
        C * min (Real.exp (0.22 * t)) (Real.exp (-0.875 * t)) ∧
      φ t * ‖pd 0 v.1 (t, x) + γ t • v.1 (t, x)‖ ≤
        C * min (Real.exp (0.22 * t)) (Real.exp (-0.444 * t)))
    -- associative immersions of class `C¹` have a smooth image [HL], [Mo]
    (regularity : ∀ F : ℝ × E2 → E7, ContDiff ℝ 1 F → IsAssociativeImmersion F →
      IsSmoothUpToParam F) :
    ∃ v : 𝒳, ‖theorem_4_8 v‖ ≤ 5.5e-9 ∧
      let y := fun p => yh p + φ p.1 • v.1 p
      -- `F = e^t y` is an equivariant associative immersion of class `C¹` with smooth image, the
      -- only one in the ball
      ContDiff ℝ 1 y ∧ IsSmoothUpToParam (expMul y) ∧ (∀ t, IsEquivariant fun x => y (t, x)) ∧
      IsAssociativeImmersion (expMul y) ∧
      (∀ v' : 𝒳, ‖theorem_4_8 v'‖ ≤ 5.5e-9 → (∀ p, Xi (fun p => yh p + φ p.1 • v'.1 p) p = 0) →
        v' = v) ∧
      -- (endsC)
      (∃ C : ℝ, (∀ t ≤ 0, ∀ x, ‖y (t, x) - linkHL x‖ ≤ C * Real.exp (0.22 * t) ∧
          ‖pd 0 y (t, x)‖ ≤ C * Real.exp (0.22 * t) ∧
          ∀ k, ‖dd k (fun x => y (t, x)) x - dd k linkHL x‖ ≤ C * Real.exp (0.22 * t)) ∧
        ∀ t ≥ 0, ∀ x, let e := 0.40925 * Real.exp (-(1 - lam) * t)
          ‖y (t, x) - n x - e • ψ x‖ ≤ C * e ^ 2 ∧
          ‖pd 0 y (t, x) + ((1 - lam) * e) • ψ x‖ ≤ C * Real.exp (-0.444 * t) ∧
          ∀ k, ‖dd k (fun x => y (t, x)) x - dd k n x - e • dd k ψ x‖ ≤ C * e ^ 2) ∧
      -- `N`: never `0` (uniformly), closed with `0`, tangent cone `C_HL` with multiplicity one
      (∃ c > 0, ∀ p, c ≤ ‖y p‖) ∧ (∀ p, expMul y p ≠ 0) ∧ IsClosed (range (expMul y) ∪ {0}) ∧
      IsTangentCone (range (expMul y) ∪ {0}) 0 coneHL ∧ IsOnceNear (expMul y) := by
  have hsq : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨v, hv, hy, hassoc, huniq⟩ := exists_associative_of_approx hyh hγ hφ hφ' 𝒳 theorem_4_8 𝒟 P
    (η := 1.148e-9) (δ := 0.58) (b := 2.65e7) (c₃ := 2 * 3.62e12) (R := 5.5e-9) (cT := 2.68)
    (κ := 0.01) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (residue.imp fun _ h => h.trans hη)
    (fun v => (linear v).imp fun _ h => h.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun v v' => (quadratic v v').imp fun _ h => h.trans (by gcongr))
    (fun v v' v'' => (cubic_term v v' v'').imp fun _ h => h.trans (by gcongr))
    lemma_5_7 (fun v hv => (hC1 v hv).1) small transversal
  have hG (t : ℝ) : IsEquivariant fun x => yh (t, x) + φ t • v.1 (t, x) :=
    (hyhG t).add (((hC1 v v.2).2 t).const_smul _)
  have hd := hyh.differentiable one_ne_zero
  have hdv := (hC1 v v.2).1.differentiable one_ne_zero
  obtain ⟨C₁, hC₁⟩ := decay v
  have hC0 : 0 ≤ C₁ := by
    have h1 := (hC₁ 0 0).2
    have h2 := (mul_nonneg (hφ 0).le (norm_nonneg _)).trans h1
    exact nonneg_of_mul_nonneg_left h2 (lt_min (Real.exp_pos _) (Real.exp_pos _))
  have e0 (t : ℝ) (ht : t ≤ 0) (x : E2) := end_cone hd hdv hφ hφ' hyh0 hC₁ hC0 ht x
  have e1 (t : ℝ) (ht : t ≥ 0) (x : E2) := end_infinity hlam hd hdv hφ hφ' hyh1 hC₁ hC0 ht x
  have hlam1 : lam < 1 := hlam.2.trans_lt (by norm_num)
  obtain ⟨B, hB⟩ := exists_bound_profile hlam1 hyh (fun t => (hyhG t).periodic) hyh1
  have hm := tendsToLink_cone (y := fun p => yh p + φ p.1 • v.1 p) e0
  have hp := tendsToLink_infinity (y := fun p => yh p + φ p.1 • v.1 p) hlam1 hB e1
  have hn' : ContDiff ℝ 1 n := hn.of_le (by exact_mod_cast le_top)
  obtain ⟨g1, g2, g3, g4⟩ := theorem_5_8_geometry hy (fun t => (hG t).periodic)
    (fun t => (hG t).shift) hassoc hm hn' hn1 hp (by
      have h1 : 0 < Real.pi / √3 := by positivity
      rw [hdeg]
      nlinarith [Real.pi_pos])
  obtain ⟨c, hc, _, h⟩ := exists_norm_bounds_of_ends hy.continuous (fun t => (hG t).periodic)
    (fun p h => g1 p (by rw [expMul, h, smul_zero])) hm norm_linkHL hp hn1
  exact ⟨v, hv.trans (by norm_num), hy, regularity _ (contDiff_expMul (m := 1) hy) hassoc, hG,
    hassoc, huniq, ⟨_, e0, e1⟩, ⟨c, hc, fun p => (h p).1⟩, g1, g2, g3, g4⟩

end Junction
