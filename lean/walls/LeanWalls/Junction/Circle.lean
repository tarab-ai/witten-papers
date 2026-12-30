/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.Junction.ConeEnd

/-!
# Three walls that meet: the circle action on the space of the four-folds

Context: pure mathematics (calibrated submanifolds of dimension 4 in a flat space with a circle
action). Paper: `papers/junction/junction.tex`, formulas (four), (syms), Section 2 and
Theorem 1.2.

The four-folds are invariant under a circle, so they are given by maps `g` of `ℝ × T²` into the
slice and near it. This file has the algebra and the calculus of the action.

* `X8`, `period`, `circ4`, `slice`: the universal cover `ℂ⁴` of `X`, the generator of its deck
  group, the circle action, the slice `ℝ⁷`.
* `core₀`, `coneR`: the singular orbit `c₀`, and `C_HL × ℝ`; `coneR_ne_submodule`: this is not a
  plane.
* `coreDist`: the distance from `c₀`; the action preserves it.
* `sweep`, `swept`: the four-fold swept out by `g`; `sweep_rot`, `exists_sweep_eq`: the
  identifications of the parameters.
* `symZ_image`, `symR₁_image`, `symR₂_image`, `circ4_image`: the symmetries (c) of Theorem 1.2.
* `injective_fderiv_sweep_slice`: an immersed three-fold in the slice sweeps out an immersed
  four-fold.

Differences to the paper: there is no quotient by `s ↦ s + 2πi/3`; the sets are given by their
preimages in `ℂ⁴`.
-/

open Set Filter
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### `X`, the circle action, the group -/

/-- The universal cover `ℂ⁴ ∋ (z, v, w, s)` of `X`, in units of `a`. `X` is the quotient by
`s ↦ s + 2πi/3`. -/
abbrev X8 := EuclideanSpace ℂ (Fin 4)

/-- The translation `s ↦ s + 2πi/3`, a generator of the deck group of `X8 → X`. -/
noncomputable def period : X8 := EuclideanSpace.single 3 (2 * Real.pi * Complex.I / 3)

/-- The circle action `(z, v, w, s) ↦ (z, e^{iα} v, e^{-iα} w, s + iα)`. -/
noncomputable def circ4 (α : ℝ) (q : X8) : X8 :=
  !₂[q 0, Complex.exp (α * Complex.I) * q 1, Complex.exp (-(α * Complex.I)) * q 2,
    q 3 + α * Complex.I]

/-- The slice `ℝ⁷ = {Im s = 0}` in `X8`, in the coordinates (four) of `E7`:
`z = (t₁ + t₂ + t₃)/√3`, `v = (t₁ + ω̄ t₂ + ω t₃)/√3`, `w = (t₁ + ω t₂ + ω̄ t₃)/√3`, `s = h`. -/
noncomputable def slice (q : E7) : X8 :=
  let o : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  !₂[(q.fst 0 + q.fst 1 + q.fst 2) / √3, (q.fst 0 + o ^ 2 * q.fst 1 + o * q.fst 2) / √3,
    (q.fst 0 + o * q.fst 1 + o ^ 2 * q.fst 2) / √3, q.snd]

/-- The core orbit `c₀ = {z = v = w = 0, Re s = 0}`. -/
def core₀ : Set X8 := {q | ∃ σ : ℝ, q = EuclideanSpace.single 3 (σ * Complex.I)}

/-- `C_HL × ℝ`, `ℝ` the direction of `Im s`. -/
def coneR : Set X8 :=
  {q | ∃ c ∈ coneHL, ∃ σ : ℝ, q = slice c + EuclideanSpace.single 3 (σ * Complex.I)}

/-- The first of the three lifts (syms): `Z`. -/
noncomputable def symZ (q : X8) : X8 :=
  !₂[Complex.exp (2 * Real.pi * Complex.I / 3) * q 0, q 1,
    Complex.exp (-(2 * Real.pi * Complex.I / 3)) * q 2, q 3]
/-- The second lift in (syms): `R₁`. -/
noncomputable def symR₁ (q : X8) : X8 := !₂[conj (q 0), conj (q 1), conj (q 2), conj (q 3)]
/-- The third lift in (syms): `R₂`. -/
noncomputable def symR₂ (q : X8) : X8 := !₂[q 0, q 2, q 1, -q 3]

/-- The four-fold swept out by the circle action from a map `f` of `ℝ × T²`; `t = log (r/μ)`. -/
noncomputable def sweep (f : ℝ × E2 → X8) (p : (ℝ × E2) × ℝ) : X8 := circ4 p.2 (f p.1)

/-- The four vectors `∂_t, ∂₁, ∂₂, ∂_α`. -/
noncomputable def dir4 : Fin 4 → (ℝ × E2) × ℝ := ![(dir 0, 0), (dir 1, 0), (dir 2, 0), (0, 1)]

/-- The class `𝒮`: fields along the slice, with values in `X8`, equivariant under `G`. -/
structure IsEquivariantX (f : E2 → X8) : Prop where
  periodic : ∀ k x, f (x + latT k) = f x
  rot : ∀ x, f (rotT x) =
    circ4 (2 * Real.pi / 3) (f x) - period
  shift : ∀ x, f (x + shiftT) =
    symZ (circ4 (2 * Real.pi / 3) (f x) - period)
  refl₂ : ∀ x, f !₂[x 0, -x 1] = symR₂ (f x)
  refl₁ : ∀ x, f !₂[-x 0, x 1] = symR₁ (f x)

/-! ### The action, the slice and the distance from the core -/

/-- The unit vector in the direction of `Im s`. -/
noncomputable def ax : X8 := EuclideanSpace.single 3 Complex.I

theorem single_eq (σ : ℝ) : (EuclideanSpace.single 3 (σ * Complex.I) : X8) = σ • ax := by
  ext j
  fin_cases j <;> simp [ax]

theorem period_eq : period = (2 * Real.pi / 3) • ax := by
  rw [← single_eq, period]
  congr 1
  push_cast
  ring

/-- The projections of `X8` in which the circle action is `P₀ + cos α P₁ + sin α P₂`. -/
noncomputable def P₀ : X8 →L[ℝ] X8 := LinearMap.toContinuousLinearMap
  { toFun := fun q => !₂[q 0, 0, 0, q 3]
    map_add' := fun p q => by ext j; fin_cases j <;> simp
    map_smul' := fun c q => by ext j; fin_cases j <;> simp }

@[inherit_doc P₀] noncomputable def P₁ : X8 →L[ℝ] X8 := LinearMap.toContinuousLinearMap
  { toFun := fun q => !₂[0, q 1, q 2, 0]
    map_add' := fun p q => by ext j; fin_cases j <;> simp
    map_smul' := fun c q => by ext j; fin_cases j <;> simp }

@[inherit_doc P₀] noncomputable def P₂ : X8 →L[ℝ] X8 := LinearMap.toContinuousLinearMap
  { toFun := fun q => !₂[0, Complex.I * q 1, -(Complex.I * q 2), 0]
    map_add' := fun p q => by ext j; fin_cases j <;> simp <;> ring
    map_smul' := fun c q => by ext j; fin_cases j <;> simp <;> ring }

theorem P₀_apply (q : X8) : P₀ q = !₂[q 0, 0, 0, q 3] := rfl
theorem P₁_apply (q : X8) : P₁ q = !₂[0, q 1, q 2, 0] := rfl
theorem P₂_apply (q : X8) : P₂ q = !₂[0, Complex.I * q 1, -(Complex.I * q 2), 0] := rfl

/-- The linear part of the circle action, `(z, e^{iα} v, e^{-iα} w, s)`. -/
noncomputable def rot4 (α : ℝ) : X8 →L[ℝ] X8 := P₀ + (Real.cos α • P₁ + Real.sin α • P₂)

/-- The derivative of `rot4` with respect to `α`. -/
noncomputable def rot4' (α : ℝ) : X8 →L[ℝ] X8 := -Real.sin α • P₁ + Real.cos α • P₂

theorem exp_neg_eq (α : ℝ) : Complex.exp (-(α * Complex.I)) =
    Complex.cos α - Complex.sin α * Complex.I := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

theorem rot4_apply (α : ℝ) (q : X8) : rot4 α q =
    !₂[q 0, Complex.exp (α * Complex.I) * q 1, Complex.exp (-(α * Complex.I)) * q 2, q 3] := by
  have h1 : rot4 α q = P₀ q + (Real.cos α • P₁ q + Real.sin α • P₂ q) := rfl
  rw [h1, exp_neg_eq, Complex.exp_mul_I]
  ext j
  fin_cases j <;> simp [P₀_apply, P₁_apply, P₂_apply] <;> ring

theorem rot4'_apply (α : ℝ) (q : X8) : rot4' α q = !₂[0, Complex.I * (Complex.exp (α * Complex.I)
    * q 1), -(Complex.I * (Complex.exp (-(α * Complex.I)) * q 2)), 0] := by
  have h1 : rot4' α q = -Real.sin α • P₁ q + Real.cos α • P₂ q := rfl
  have h2 := Complex.I_sq
  rw [h1, exp_neg_eq, Complex.exp_mul_I]
  ext j
  fin_cases j
  · simp [P₁_apply, P₂_apply]
  · simp [P₁_apply, P₂_apply]
    linear_combination (-(Complex.sin α * q 1)) * h2
  · simp [P₁_apply, P₂_apply]
    linear_combination (-(Complex.sin α * q 2)) * h2
  · simp [P₁_apply, P₂_apply]

theorem circ4_eq (α : ℝ) (q : X8) : circ4 α q = rot4 α q + α • ax := by
  rw [rot4_apply, ← single_eq, circ4]
  ext j
  fin_cases j <;> simp

theorem hasDerivAt_rot4 (α : ℝ) : HasDerivAt rot4 (rot4' α) α := by
  exact ((Real.hasDerivAt_cos α).smul_const P₁).add
    ((Real.hasDerivAt_sin α).smul_const P₂) |>.const_add P₀

theorem norm_exp_neg (α : ℝ) : ‖Complex.exp (-(α * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem norm_rot4 (α : ℝ) (q : X8) : ‖rot4 α q‖ = ‖q‖ := by
  rw [rot4_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four, Complex.norm_exp_ofReal_mul_I, norm_exp_neg]

theorem norm_rot4'_le (α : ℝ) (q : X8) : ‖rot4' α q‖ ≤ ‖q‖ := by
  rw [rot4'_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_four]
  simp [Complex.norm_exp_ofReal_mul_I, norm_exp_neg]
  nlinarith [sq_nonneg ‖q 0‖, sq_nonneg ‖q 3‖]

theorem rot4_zero (q : X8) : rot4 0 q = q := by
  rw [rot4_apply]
  ext j
  fin_cases j <;> simp

theorem norm_rot4_sub_le (α : ℝ) (q : X8) : ‖rot4 α q - q‖ ≤ |α| * ‖q‖ := by
  have h1 (x : ℝ) : HasDerivAt (fun α => rot4 α q) (rot4' x q) x := by
    simpa using (hasDerivAt_rot4 x).clm_apply (hasDerivAt_const x q)
  have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => norm_rot4'_le x q) (mem_univ 0) (mem_univ α)
  rw [rot4_zero, sub_zero, Real.norm_eq_abs, mul_comm] at h2
  exact h2

theorem rot4_ax (α : ℝ) : rot4 α ax = ax := by
  rw [rot4_apply]
  ext j
  fin_cases j <;> simp [ax]

theorem rot4_rot4 (α β : ℝ) (q : X8) : rot4 α (rot4 β q) = rot4 (α + β) q := by
  have e (α : ℝ) (q : X8) : rot4 α q 0 = q 0 ∧ rot4 α q 1 = Complex.exp (α * Complex.I) * q 1 ∧
      rot4 α q 2 = Complex.exp (-(α * Complex.I)) * q 2 ∧ rot4 α q 3 = q 3 := by
    rw [rot4_apply]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a0, a1, a2, a3⟩ := e α (rot4 β q)
  obtain ⟨b0, b1, b2, b3⟩ := e β q
  obtain ⟨c0, c1, c2, c3⟩ := e (α + β) q
  refine PiLp.ext (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2
    ⟨?_, Fin.forall_fin_succ.2 ⟨?_, fun j => j.elim0⟩⟩⟩⟩)
  · exact a0.trans (b0.trans c0.symm)
  · refine a1.trans (Eq.trans ?_ c1.symm)
    rw [b1, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
  · refine a2.trans (Eq.trans ?_ c2.symm)
    rw [b2, Complex.ofReal_add, add_mul, neg_add, Complex.exp_add, mul_assoc]
  · exact a3.trans (b3.trans c3.symm)

theorem circ4_circ4 (α β : ℝ) (q : X8) : circ4 α (circ4 β q) = circ4 (α + β) q := by
  rw [circ4_eq, circ4_eq, circ4_eq, map_add, map_smul, rot4_ax, rot4_rot4, add_smul, add_assoc,
    add_comm (β • ax)]

theorem circ4_zero (q : X8) : circ4 0 q = q := by rw [circ4_eq, rot4_zero, zero_smul, add_zero]

theorem circ4_add_smul (α s : ℝ) (q : X8) : circ4 α (q + s • ax) = circ4 α q + s • ax := by
  rw [circ4_eq, circ4_eq, map_add, map_smul, rot4_ax, add_right_comm]

theorem contDiff_rot4 {m : ℕ∞} : ContDiff ℝ m rot4 := by
  exact contDiff_const.add ((Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const))

theorem contDiff_sweep {m : ℕ∞} {f : ℝ × E2 → X8} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (sweep f) := by
  have h1 : sweep f = fun p => rot4 p.2 (f p.1) + p.2 • ax := funext fun p => circ4_eq _ _
  rw [h1]
  exact ((contDiff_rot4.comp contDiff_snd).clm_apply (hf.comp contDiff_fst)).add
    (contDiff_snd.smul contDiff_const)

/-- `slice` as a linear map. -/
noncomputable def sliceₗ : E7 →ₗ[ℝ] X8 where
  toFun := slice
  map_add' p q := by
    ext j
    fin_cases j <;> simp [slice] <;> ring
  map_smul' c q := by
    ext j
    fin_cases j <;> simp [slice] <;> ring

theorem exp_third : Complex.exp (2 * Real.pi * Complex.I / 3) = ⟨-1 / 2, √3 / 2⟩ := by
  have h1 : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1]
  have h2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have h3 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, h2]
  · rw [Complex.exp_ofReal_mul_I_im, h3]

theorem exp_third_pow : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
  rw [← Complex.exp_natCast_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast; ring

theorem exp_neg_third : Complex.exp (-(2 * Real.pi * Complex.I / 3)) =
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
  rw [Complex.exp_neg]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact exp_third_pow)

theorem conj_exp_third : conj (Complex.exp (2 * Real.pi * Complex.I / 3)) =
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
  rw [← exp_neg_third, ← Complex.exp_conj]
  congr 1
  simp [neg_div, Complex.conj_ofNat]

theorem slice_three (q : E7) : slice q 3 = q.snd := rfl

theorem norm_slice (q : E7) : ‖slice q‖ = ‖q‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
    rw [exp_third, sq]
    apply Complex.ext
    · rw [Complex.mul_re]
      linear_combination (-1 / 4) * h3
    · rw [Complex.mul_im]
      ring
  have h6 (w : ℂ) : ‖w / (√3 : ℂ)‖ ^ 2 = (w.re * w.re + w.im * w.im) / 3 := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h3,
      Complex.sq_norm, Complex.normSq_apply]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  have e0 : slice q 0 = (q.fst 0 + q.fst 1 + q.fst 2) / √3 := rfl
  have e1 : slice q 1 = (q.fst 0 + Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * q.fst 1 +
    Complex.exp (2 * Real.pi * Complex.I / 3) * q.fst 2) / √3 := rfl
  have e2 : slice q 2 = (q.fst 0 + Complex.exp (2 * Real.pi * Complex.I / 3) * q.fst 1 +
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * q.fst 2) / √3 := rfl
  rw [e0, e1, e2, h6, h6, h6, h5, exp_third, slice_three, Complex.norm_real]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]
  linear_combination (1 / 6 * ((q.fst 1).re ^ 2 + (q.fst 1).im ^ 2 + (q.fst 2).re ^ 2 +
    (q.fst 2).im ^ 2) - 1 / 3 * ((q.fst 1).re * (q.fst 2).re + (q.fst 1).im * (q.fst 2).im)) * h3

/-- `slice` as a linear isometry. -/
noncomputable def sliceL : E7 →ₗᵢ[ℝ] X8 := ⟨sliceₗ, norm_slice⟩

theorem sliceL_apply (q : E7) : sliceL q = slice q := rfl

/-- The distance from `core₀`. -/
noncomputable def coreDist (q : X8) : ℝ :=
  √(‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2 + (q 3).re ^ 2)

theorem norm_sub_smul_ax_sq (q : X8) (σ : ℝ) :
    ‖q - σ • ax‖ ^ 2 = ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2 + (q 3).re ^ 2 + ((q 3).im - σ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  have h1 : ‖(q - σ • ax) 3‖ ^ 2 = (q 3).re ^ 2 + ((q 3).im - σ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [ax]
    ring
  rw [h1]
  simp [ax]
  ring

theorem coreDist_eq (q : X8) : coreDist q = ‖q - (q 3).im • ax‖ := by
  rw [coreDist, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← sq,
    norm_sub_smul_ax_sq, sub_self]
  ring

theorem coreDist_le (q : X8) (σ : ℝ) : coreDist q ≤ ‖q - σ • ax‖ := by
  rw [coreDist]
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [norm_sub_smul_ax_sq]
  nlinarith [sq_nonneg ((q 3).im - σ)]

theorem coreDist_nonneg (q : X8) : 0 ≤ coreDist q := Real.sqrt_nonneg _

theorem coreDist_circ4 (α : ℝ) (q : X8) : coreDist (circ4 α q) = coreDist q := by
  simp [coreDist, circ4, Complex.norm_exp_ofReal_mul_I, norm_exp_neg]

theorem coreDist_add_smul (s : ℝ) (q : X8) : coreDist (q + s • ax) = coreDist q := by
  simp [coreDist, ax]

theorem coreDist_smul {r : ℝ} (hr : 0 ≤ r) (q : X8) : coreDist (r • q) = r * coreDist q := by
  have h1 : ((r • q) 3).im = r * (q 3).im := by simp
  rw [coreDist_eq, coreDist_eq, h1, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hr]

theorem mem_core₀ {q : X8} : q ∈ core₀ ↔ ∃ σ : ℝ, q = σ • ax :=
  exists_congr fun σ => by rw [single_eq]

theorem coreDist_eq_zero {q : X8} : coreDist q = 0 ↔ q ∈ core₀ := by
  rw [mem_core₀]
  constructor
  · intro h
    rw [coreDist_eq, norm_eq_zero, sub_eq_zero] at h
    exact ⟨_, h⟩
  · rintro ⟨σ, rfl⟩
    exact le_antisymm ((coreDist_le _ σ).trans (by simp)) (coreDist_nonneg _)

theorem abs_coreDist_sub_le (q q' : X8) : |coreDist q - coreDist q'| ≤ ‖q - q'‖ := by
  have h (q q' : X8) : coreDist q - coreDist q' ≤ ‖q - q'‖ := by
    have h1 := coreDist_le q (q' 3).im
    have h2 := norm_sub_le_norm_sub_add_norm_sub q q' ((q' 3).im • ax)
    rw [← coreDist_eq q'] at h2
    linarith
  exact abs_sub_le_iff.2 ⟨h q q', by rw [norm_sub_rev]; exact h q' q⟩

theorem continuous_coreDist : Continuous coreDist := by
  have h1 : LipschitzWith 1 coreDist := LipschitzWith.of_dist_le_mul fun q q' => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_coreDist_sub_le q q'
  exact h1.continuous

theorem coreDist_slice (q : E7) : coreDist (slice q) = ‖q‖ := by
  rw [coreDist_eq, slice_three, Complex.ofReal_im, zero_smul, sub_zero, norm_slice]

/-! ### The symmetries -/

theorem symZ_circ4 (α : ℝ) (q : X8) : symZ (circ4 α q) = circ4 α (symZ q) := by
  ext j
  fin_cases j <;> simp [symZ, circ4]
  ring

theorem symR₁_circ4 (α : ℝ) (q : X8) : symR₁ (circ4 α q) = circ4 (-α) (symR₁ q) := by
  ext j
  fin_cases j <;> simp [symR₁, circ4, ← Complex.exp_conj]

theorem symR₂_circ4 (α : ℝ) (q : X8) : symR₂ (circ4 α q) = circ4 (-α) (symR₂ q) := by
  ext j
  fin_cases j <;> simp [symR₂, circ4, add_comm]

theorem symZ_add_smul (s : ℝ) (q : X8) : symZ (q + s • ax) = symZ q + s • ax := by
  ext j
  fin_cases j <;> simp [symZ, ax]

theorem symR₁_add_smul (s : ℝ) (q : X8) : symR₁ (q + s • ax) = symR₁ q + (-s) • ax := by
  ext j
  fin_cases j <;> simp [symR₁, ax]

theorem symR₂_add_smul (s : ℝ) (q : X8) : symR₂ (q + s • ax) = symR₂ q + (-s) • ax := by
  ext j
  fin_cases j <;> simp [symR₂, ax, add_comm]

theorem symZ_symZ_symZ (q : X8) : symZ (symZ (symZ q)) = q := by
  have h1 := exp_third_pow
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I / 3)) ^ 3 = 1 := by
    rw [Complex.exp_neg, inv_pow, h1, inv_one]
  ext j
  fin_cases j
  · simp only [symZ]
    exact (by linear_combination (q 0) * h1 :
      Complex.exp (2 * Real.pi * Complex.I / 3) * (Complex.exp (2 * Real.pi * Complex.I / 3) *
        (Complex.exp (2 * Real.pi * Complex.I / 3) * q 0)) = q 0)
  · rfl
  · simp only [symZ]
    exact (by linear_combination (q 2) * h2 :
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) * (Complex.exp (-(2 * Real.pi * Complex.I / 3)) *
        (Complex.exp (-(2 * Real.pi * Complex.I / 3)) * q 2)) = q 2)
  · rfl

theorem symR₁_symR₁ (q : X8) : symR₁ (symR₁ q) = q := by
  ext j
  fin_cases j <;> simp [symR₁]

theorem symR₂_symR₂ (q : X8) : symR₂ (symR₂ q) = q := by
  ext j
  fin_cases j <;> simp [symR₂]

theorem rotT_rotT_rotT (x : E2) : rotT (rotT (rotT x)) = x := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext j
  fin_cases j
  · simp [rotT]
    linear_combination (√3 * x 1 / 8 + 3 * x 0 / 8) * h3
  · simp [rotT]
    linear_combination (-(√3 * x 0 / 8) + 3 * x 1 / 8) * h3

theorem norm_ax : ‖ax‖ = 1 := by simp [ax]

theorem sliceL_im (q : E7) : (sliceL q 3).im = 0 := Complex.ofReal_im _

theorem ax_im (σ : ℝ) : ((σ • ax) 3).im = σ := by simp [ax]

/-- `slice` and the direction of `Im s` are independent. -/
theorem sliceL_add_inj {q q' : E7} {σ σ' : ℝ} (h : sliceL q + σ • ax = sliceL q' + σ' • ax) :
    q = q' ∧ σ = σ' := by
  have h1 := congrArg (fun q : X8 => (q 3).im) h
  simp only [PiLp.add_apply, Complex.add_im, sliceL_im, ax_im, zero_add] at h1
  rw [h1] at h
  exact ⟨sliceL.injective (add_right_cancel h), h1⟩

theorem slice_smul (r : ℝ) (q : E7) : slice (r • q) = r • slice q := sliceL.map_smul r q

theorem continuous_slice : Continuous slice := sliceL.continuous

theorem mem_coneR {q : X8} : q ∈ coneR ↔ ∃ r : ℝ, 0 ≤ r ∧ ∃ x, ∃ σ : ℝ,
    q = slice (r • linkHL x) + σ • ax := by
  simp only [coneR, coneHL, single_eq]
  constructor
  · rintro ⟨_, ⟨r, hr, x, rfl⟩, σ, rfl⟩
    exact ⟨r, hr, x, σ, rfl⟩
  · rintro ⟨r, hr, x, σ, rfl⟩
    exact ⟨_, ⟨r, hr, x, rfl⟩, σ, rfl⟩

/-- The tangent cone is not a plane. -/
theorem coneR_ne_submodule (V : Submodule ℝ X8) : (V : Set X8) ≠ coneR := by
  intro h
  have h1 : slice (linkHL 0) ∈ coneR := mem_coneR.2 ⟨1, zero_le_one, 0, 0, by simp⟩
  have h2 : -slice (linkHL 0) ∈ coneR := by
    rw [← h] at h1 ⊢
    exact V.neg_mem h1
  obtain ⟨r, hr, x, σ, h3⟩ := mem_coneR.1 h2
  have h4 : sliceL (-linkHL 0) + (0 : ℝ) • ax = sliceL (r • linkHL x) + σ • ax := by
    rw [map_neg, zero_smul, add_zero]
    exact h3
  have h5 := (sliceL_add_inj h4).1
  have h6 := congrArg norm h5
  rw [norm_neg, norm_smul, norm_linkHL, norm_linkHL, mul_one, Real.norm_of_nonneg hr] at h6
  rw [← h6, one_smul] at h5
  have h7 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √3 ≠ 0)
  have h8 (j : Fin 3) : Complex.exp (ang x j * Complex.I) = -1 := by
    have h9 := congrArg (fun q : E7 => q.fst j) h5
    fin_cases j <;> simp [linkHL, ang] at h9 ⊢ <;>
      rw [eq_div_iff h7, neg_mul, inv_mul_cancel₀ h7] at h9 <;> exact h9.symm
  have h9 : ang x 0 + ang x 1 + ang x 2 = 0 := by simp [ang]; ring
  have h10 : Complex.exp ((ang x 0 + ang x 1 + ang x 2 : ℝ) * Complex.I) = -1 := by
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, h8, h8, h8]
    norm_num
  rw [h9] at h10
  norm_num at h10

/-! ### The swept four-fold and its symmetries -/

/-- The preimage in `X8` of the four-fold swept out by `g`, with the core. -/
noncomputable def swept (g : ℝ × E2 → X8) : Set X8 :=
  range (fun p : ((ℝ × E2) × ℝ) × ℤ => sweep g p.1 + p.2 • period) ∪ core₀

theorem zsmul_period (m : ℤ) : m • period = (m * (2 * Real.pi / 3)) • ax := by
  rw [period_eq, mul_smul, Int.cast_smul_eq_zsmul]

theorem circ4_sub_period (α : ℝ) (q : X8) : circ4 α (q - period) = circ4 α q - period := by
  rw [period_eq, sub_eq_add_neg, ← neg_smul, circ4_add_smul, neg_smul, ← sub_eq_add_neg]

theorem core₀_eq : core₀ = range fun σ : ℝ => σ • ax :=
  Set.ext fun _ => mem_core₀.trans (exists_congr fun _ => eq_comm)

/-- An affine map of finite order which maps `S` into itself maps it onto itself. -/
theorem image_eq_of_mapsTo {α : Type*} {S : Set α} {f f' : α → α} (h : MapsTo f S S)
    (h' : MapsTo f' S S) (hf : ∀ q, f (f' q) = q) : f '' S = S :=
  (image_subset_iff.2 h).antisymm fun q hq => ⟨f' q, h' hq, hf q⟩

section Sweep
variable {g : ℝ × E2 → X8} (hG : ∀ t, IsEquivariantX fun x => g (t, x))
include hG

theorem sweep_periodic (t : ℝ) (x : E2) (α : ℝ) (k : Fin 2) :
    sweep g ((t, x + latT k), α) = sweep g ((t, x), α) :=
  congrArg (circ4 α) ((hG t).periodic k x)

theorem sweep_rot (t : ℝ) (x : E2) (α : ℝ) :
    sweep g ((t, rotT x), α) + period = sweep g ((t, x), α + 2 * Real.pi / 3) := by
  have h1 : sweep g ((t, rotT x), α) = circ4 α (circ4 (2 * Real.pi / 3) (g (t, x)) - period) :=
    congrArg (circ4 α) ((hG t).rot x)
  rw [h1, circ4_sub_period, sub_add_cancel, circ4_circ4, sweep]

theorem sweep_rot_iterate (t : ℝ) (α : ℝ) (j : ℕ) (x : E2) :
    sweep g ((t, rotT^[j] x), α) + (j * (2 * Real.pi / 3)) • ax =
      sweep g ((t, x), α + j * (2 * Real.pi / 3)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h1 := sweep_rot hG t x (α + j * (2 * Real.pi / 3))
    have h2 : α + (j + 1 : ℕ) * (2 * Real.pi / 3) =
        α + j * (2 * Real.pi / 3) + 2 * Real.pi / 3 := by
      push_cast; ring
    rw [h2, ← h1, ← ih (rotT x), Function.iterate_succ_apply, period_eq, add_assoc, ← add_smul]
    congr 2
    push_cast; ring

/-- The translates of the four-fold are parametrised by the four-fold itself. -/
theorem exists_sweep_eq (p : (ℝ × E2) × ℝ) (m : ℤ) : ∃ j : ℕ,
    sweep g p + m • period = sweep g ((p.1.1, rotT^[j] p.1.2), p.2 + m * (2 * Real.pi / 3)) ∧
      (m ≤ 0 → m = -j) := by
  obtain ⟨⟨t, x⟩, α⟩ := p
  rw [zsmul_period]
  rcases le_or_gt m 0 with hm | hm
  · obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat hm
    refine ⟨j, ?_, fun _ => rfl⟩
    have h1 := sweep_rot_iterate hG t (α - j * (2 * Real.pi / 3)) j x
    rw [sub_add_cancel] at h1
    rw [← h1, add_assoc, ← add_smul]
    push_cast
    rw [neg_mul, add_neg_cancel, zero_smul, add_zero, ← sub_eq_add_neg]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    refine ⟨2 * j, ?_, fun h => absurd h (not_le.2 hm)⟩
    have h1 := sweep_rot_iterate hG t α j (rotT^[2 * j] x)
    have h2 : rotT^[j] (rotT^[2 * j] x) = x := by
      rw [← Function.iterate_add_apply, show j + 2 * j = 3 * j by ring, Function.iterate_mul]
      exact Function.iterate_fixed (rotT_rotT_rotT x) j
    rw [h2] at h1
    exact h1

theorem swept_eq : swept g = range (sweep g) ∪ core₀ := by
  rw [swept]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨p, m⟩, rfl⟩
    obtain ⟨j, h1, -⟩ := exists_sweep_eq hG p m
    exact ⟨_, h1.symm⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨(p, 0), by simp⟩

theorem symZ_image : symZ '' swept g = swept g := by
  have h1 : MapsTo symZ (swept g) (swept g) := by
    rw [swept_eq hG]
    rintro _ (⟨⟨⟨t, x⟩, α⟩, rfl⟩ | h)
    · have h2 := (hG t).shift x
      rw [period_eq, sub_eq_add_neg, ← neg_smul, symZ_add_smul, symZ_circ4, neg_smul,
        ← sub_eq_add_neg, ← period_eq] at h2
      have h3 : symZ (sweep g ((t, x), α)) =
          sweep g ((t, x + shiftT), α - 2 * Real.pi / 3) + (1 : ℤ) • period := by
        rw [sweep, sweep]
        change _ = circ4 (α - 2 * Real.pi / 3) (g (t, x + shiftT)) + _
        rw [h2, circ4_sub_period, one_zsmul, sub_add_cancel, circ4_circ4, sub_add_cancel,
          symZ_circ4]
      rw [h3, ← swept_eq hG]
      exact .inl ⟨(_, 1), rfl⟩
    · obtain ⟨σ, rfl⟩ := mem_core₀.1 h
      refine .inr (mem_core₀.2 ⟨σ, ?_⟩)
      have h2 := symZ_add_smul σ 0
      rwa [zero_add, show symZ 0 = 0 by ext j; fin_cases j <;> simp [symZ], zero_add] at h2
  exact image_eq_of_mapsTo h1 (h1.comp h1) symZ_symZ_symZ

theorem symR₁_image : symR₁ '' swept g = swept g := by
  have h1 : MapsTo symR₁ (swept g) (swept g) := by
    rw [swept_eq hG]
    rintro _ (⟨⟨⟨t, x⟩, α⟩, rfl⟩ | h)
    · refine .inl ⟨((t, !₂[-x 0, x 1]), -α), ?_⟩
      rw [sweep, sweep, symR₁_circ4]
      exact congrArg _ ((hG t).refl₁ x)
    · obtain ⟨σ, rfl⟩ := mem_core₀.1 h
      refine .inr (mem_core₀.2 ⟨-σ, ?_⟩)
      have h2 := symR₁_add_smul σ 0
      rwa [zero_add, show symR₁ 0 = 0 by ext j; fin_cases j <;> simp [symR₁], zero_add] at h2
  exact image_eq_of_mapsTo h1 h1 symR₁_symR₁

theorem symR₂_image : symR₂ '' swept g = swept g := by
  have h1 : MapsTo symR₂ (swept g) (swept g) := by
    rw [swept_eq hG]
    rintro _ (⟨⟨⟨t, x⟩, α⟩, rfl⟩ | h)
    · refine .inl ⟨((t, !₂[x 0, -x 1]), -α), ?_⟩
      rw [sweep, sweep, symR₂_circ4]
      exact congrArg _ ((hG t).refl₂ x)
    · obtain ⟨σ, rfl⟩ := mem_core₀.1 h
      refine .inr (mem_core₀.2 ⟨-σ, ?_⟩)
      have h2 := symR₂_add_smul σ 0
      rwa [zero_add, show symR₂ 0 = 0 by ext j; fin_cases j <;> simp [symR₂], zero_add] at h2
  exact image_eq_of_mapsTo h1 h1 symR₂_symR₂

theorem circ4_image (α : ℝ) : circ4 α '' swept g = swept g := by
  have h1 (α : ℝ) : MapsTo (circ4 α) (swept g) (swept g) := by
    rw [swept_eq hG]
    rintro _ (⟨⟨p, β⟩, rfl⟩ | h)
    · exact .inl ⟨(p, α + β), by rw [sweep, sweep, circ4_circ4]⟩
    · obtain ⟨σ, rfl⟩ := mem_core₀.1 h
      refine .inr (mem_core₀.2 ⟨α + σ, ?_⟩)
      rw [circ4_eq, map_smul, rot4_ax, ← add_smul, add_comm]
  exact image_eq_of_mapsTo (h1 α) (h1 (-α)) fun q => by
    rw [circ4_circ4, add_neg_cancel, circ4_zero]

end Sweep

/-! ### Immersions -/

/-- The four vectors `dir4` are a basis. -/
theorem linearIndependent_dir4 {L : (ℝ × E2) × ℝ →L[ℝ] X8} :
    (LinearIndependent ℝ fun i => L (dir4 i)) ↔ Function.Injective L := by
  have h (w : (ℝ × E2) × ℝ) :
      L w = ∑ i, (![w.1.1, w.1.2 0, w.1.2 1, w.2] : Fin 4 → ℝ) i • L (dir4 i) := by
    have h1 := apply_eq_sum (L.comp (ContinuousLinearMap.inl ℝ (ℝ × E2) ℝ)) w.1
    have h2 : L w = L (w.1, 0) + w.2 • L (0, 1) := by
      rw [← map_smul, ← map_add]; simp
    rw [h2, Fin.sum_univ_four]
    exact congrArg (· + w.2 • L (0, 1)) h1
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h1
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun w hw => ?_)
    have h2 := h1 _ ((h w).symm.trans hw)
    refine Prod.ext (Prod.ext (h2 0) ?_) (h2 3)
    ext k
    fin_cases k
    exacts [h2 1, h2 2]
  · intro h1 b hb
    have h2 : L ((b 0, !₂[b 1, b 2]), b 3) = L 0 := by
      rw [map_zero, ← hb, h]
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> rfl
    have h3 := h1 h2
    intro i
    fin_cases i
    · exact congrArg (fun w : (ℝ × E2) × ℝ => w.1.1) h3
    · exact congrArg (fun w : (ℝ × E2) × ℝ => w.1.2 0) h3
    · exact congrArg (fun w : (ℝ × E2) × ℝ => w.1.2 1) h3
    · exact congrArg Prod.snd h3

/-- The four-fold swept out by an immersed three-fold in the slice is immersed. -/
theorem injective_fderiv_sweep_slice {F : ℝ × E2 → E7} (hF : Differentiable ℝ F)
    (h : ∀ p, Function.Injective (fderiv ℝ F p)) (p : (ℝ × E2) × ℝ) :
    Function.Injective (fderiv ℝ (sweep fun p => slice (F p)) p) := by
  have h1 : HasFDerivAt (fun p : (ℝ × E2) × ℝ => sliceL (F p.1)) _ p :=
    sliceL.toContinuousLinearMap.hasFDerivAt.comp p ((hF p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  have h2 := HasFDerivAt.comp (g := rot4) (f := fun p : (ℝ × E2) × ℝ => p.2) p
    (hasDerivAt_rot4 p.2).hasFDerivAt (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h3 : HasFDerivAt (fun p : (ℝ × E2) × ℝ => rot4 p.2 (sliceL (F p.1)) + p.2 • ax) _ p :=
    (h2.clm_apply h1).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul_const ax)
  have h4 : (sweep fun p => slice (F p)) = fun p => rot4 p.2 (sliceL (F p.1)) + p.2 • ax :=
    funext fun p => circ4_eq _ _
  have h5 (w : (ℝ × E2) × ℝ) : fderiv ℝ (sweep fun p => slice (F p)) p w =
      rot4 p.2 (sliceL (fderiv ℝ F p.1 w.1)) + w.2 • rot4' p.2 (sliceL (F p.1)) + w.2 • ax := by
    rw [h4, h3.fderiv]; rfl
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun w hw => ?_)
  have h6 : fderiv ℝ (sweep fun p => slice (F p)) p w = 0 := hw
  rw [h5] at h6
  have h7 : w.2 = 0 := by
    have h8 := congrArg (fun q : X8 => (q 3).im) h6
    have h9 : (ax 3).im = 1 := by simp [ax]
    simpa [rot4_apply, rot4'_apply, sliceL_im, h9] using h8
  rw [h7, zero_smul, zero_smul, add_zero, add_zero] at h6
  have h9 : ‖fderiv ℝ F p.1 w.1‖ = 0 := by
    rw [← sliceL.norm_map, ← norm_rot4 p.2, h6, norm_zero]
  exact Prod.ext (h p.1 ((norm_eq_zero.1 h9).trans (map_zero _).symm)) h7

/-- The symmetries of a slice, from those in the coordinates of `ℝ⁷`. -/
theorem IsEquivariant.slice {u : E2 → E7} (hu : IsEquivariant u) :
    IsEquivariantX fun x => Junction.slice (u x) := by
  have h1 := exp_third_pow
  have h2 := exp_neg_third
  have h3 := conj_exp_third
  have h4 : ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I / 3 := by
    push_cast; ring
  refine ⟨fun k x => congrArg _ (hu.periodic k x), fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · simp only [hu.rot]
    ext j
    fin_cases j
    · simp [Junction.slice, circ4, period]; ring
    · simp only [Junction.slice, circ4, period, h4, h2]
      simp
      linear_combination (-(u x).fst 1 / √3) * h1
    · simp only [Junction.slice, circ4, period, h4, h2]
      simp
      linear_combination (-((u x).fst 1 + Complex.exp (2 * Real.pi * Complex.I / 3) * (u x).fst 2)
        / √3) * h1
    · simp [Junction.slice, circ4, period]; ring
  · simp only [hu.shift]
    ext j
    fin_cases j
    · simp [Junction.slice, circ4, period, symZ]; ring
    · simp only [Junction.slice, circ4, period, symZ, h4, h2]
      simp
      ring
    · simp only [Junction.slice, circ4, period, symZ, h4, h2]
      simp
      linear_combination (-(Complex.exp (2 * Real.pi * Complex.I / 3) *
        ((u x).fst 0 + Complex.exp (2 * Real.pi * Complex.I / 3) * (u x).fst 1 +
        Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * (u x).fst 2)) / √3) * h1
    · simp [Junction.slice, circ4, period, symZ]; ring
  · simp only [hu.refl₂]
    ext j
    fin_cases j <;> simp [Junction.slice, symR₂] <;> ring
  · simp only [hu.refl₁]
    ext j
    fin_cases j
    · simp [Junction.slice, symR₁]; ring
    · simp only [Junction.slice, symR₁]
      simp [h3]
      linear_combination (-(Complex.exp (2 * Real.pi * Complex.I / 3) * conj ((u x).fst 1))) * h1
    · simp only [Junction.slice, symR₁]
      simp [h3]
      linear_combination (-(Complex.exp (2 * Real.pi * Complex.I / 3) * conj ((u x).fst 2))) * h1
    · simp [Junction.slice, symR₁]

theorem IsEquivariant.const_smul {u : E2 → E7} (hu : IsEquivariant u) (r : ℝ) :
    IsEquivariant fun x => r • u x where
  periodic k x := by simp only [hu.periodic]
  rot x := by
    simp only [hu.rot]
    ext j <;> [fin_cases j <;> simp; simp]
  shift x := by
    simp only [hu.shift]
    ext j <;> [simp [mul_left_comm]; simp]
  refl₂ x := by
    simp only [hu.refl₂]
    ext j <;> [fin_cases j <;> simp; simp]
  refl₁ x := by
    simp only [hu.refl₁]
    ext j <;> [fin_cases j <;> simp; simp]

end Junction
