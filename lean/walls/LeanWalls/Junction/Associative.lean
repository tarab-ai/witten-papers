/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.Junction.Symmetry
import LeanWalls.Junction.Monotone
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Three walls that meet: associative 3-planes in `ℝ⁷` and the cone of Harvey and Lawson

Context: pure mathematics (the cross product of `ℝ⁷`, calibrated 3-planes). Paper:
`papers/junction/junction.tex`, formulas (four), (phit), (cross), Section 2 and Proposition 2.2
(i).

* `phi`, `cross`, `starPhi`: the associative form, its cross product and its dual 4-form, on
  `ℝ⁷ = ℂ³ × ℝ`.
* `cross_cross_self`, `inner_cross_cross`: the identities of the cross product, by coordinates.
  Everything else follows by polarisation.
* `norm_bracket_sq_add`: the identity of Harvey and Lawson `|[a, b, c]|² + φ(a, b, c)² =
  |a ∧ b ∧ c|²`.
* `linkHL`, `coneHL`: the cone of Harvey and Lawson and its link `X_C`, a torus in the unit sphere.
* `linkHL_inj`, `isEquivariant_linkHL`: `X_C` is injective on the torus and has the symmetries.
* `IsAssociativeImmersion`, `isAssociativeImmersion_cone`: the cone is associative.

Differences to the paper: the torus is `ℝ²` modulo the lattice `latT`, and the integral over it is
an integral over the cell. The symmetries are written for maps on `ℝ²`.
-/

open Set Filter
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### `ℝ⁷ = ℂ³ × ℝ` with the associative form (phit) -/

/-- `ℝ⁷ = ℂ³ × ℝ` with the coordinates `(t₁, t₂, t₃, h)` of (four). -/
abbrev E7 := WithLp 2 (EuclideanSpace ℂ (Fin 3) × ℝ)

/-- `κ₃ = (i/2) Σ dt_j ∧ dt̄_j`. -/
noncomputable def kap (b c : EuclideanSpace ℂ (Fin 3)) : ℝ := ∑ j, (conj (b j) * c j).im

/-- (phit): `φ = dh ∧ κ₃ - Re (dt₁ ∧ dt₂ ∧ dt₃)`. -/
noncomputable def phi (a b c : E7) : ℝ :=
  a.snd * kap b.fst c.fst + b.snd * kap c.fst a.fst + c.snd * kap a.fst b.fst
    - (Matrix.det !![a.fst 0, a.fst 1, a.fst 2; b.fst 0, b.fst 1, b.fst 2;
        c.fst 0, c.fst 1, c.fst 2]).re

/-- (cross): the cross product of `φ`, `⟪a × b, c⟫ = φ (a, b, c)`. -/
noncomputable def cross (a b : E7) : E7 :=
  WithLp.toLp 2 (!₂[a.snd * Complex.I * b.fst 0 - b.snd * Complex.I * a.fst 0
        - conj (a.fst 1 * b.fst 2 - a.fst 2 * b.fst 1),
      a.snd * Complex.I * b.fst 1 - b.snd * Complex.I * a.fst 1
        - conj (a.fst 2 * b.fst 0 - a.fst 0 * b.fst 2),
      a.snd * Complex.I * b.fst 2 - b.snd * Complex.I * a.fst 2
        - conj (a.fst 0 * b.fst 1 - a.fst 1 * b.fst 0)], kap a.fst b.fst)

theorem inner_E7 (a b : E7) : ⟪a, b⟫ =
    ((a.fst 0).re * (b.fst 0).re + (a.fst 0).im * (b.fst 0).im)
      + ((a.fst 1).re * (b.fst 1).re + (a.fst 1).im * (b.fst 1).im)
      + ((a.fst 2).re * (b.fst 2).re + (a.fst 2).im * (b.fst 2).im) + a.snd * b.snd := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp [Complex.inner]
  ring

theorem kap_eq (b c : EuclideanSpace ℂ (Fin 3)) : kap b c =
    ((b 0).re * (c 0).im - (b 0).im * (c 0).re) + ((b 1).re * (c 1).im - (b 1).im * (c 1).re)
      + ((b 2).re * (c 2).im - (b 2).im * (c 2).re) := by
  rw [kap, Fin.sum_univ_three]
  simp
  ring

theorem inner_cross (a b c : E7) : ⟪cross a b, c⟫ = phi a b c := by
  rw [inner_E7, phi, kap_eq, kap_eq, kap_eq, Matrix.det_fin_three]
  simp [cross, kap_eq]
  ring

@[ext] theorem E7.ext {a b : E7} (h : ∀ j, a.fst j = b.fst j) (h' : a.snd = b.snd) : a = b := by
  refine (WithLp.equiv 2 _).injective (Prod.ext ?_ h')
  ext j
  exact h j

theorem cross_self (a : E7) : cross a a = 0 := by
  ext j
  · fin_cases j <;> simp [cross] <;> ring
  · simp [cross, kap_eq]; ring

theorem cross_add_left (a a' b : E7) : cross (a + a') b = cross a b + cross a' b := by
  ext j
  · fin_cases j <;> simp [cross] <;> ring
  · simp [cross, kap_eq]; ring

theorem cross_smul_left (r : ℝ) (a b : E7) : cross (r • a) b = r • cross a b := by
  ext j
  · fin_cases j <;> simp [cross] <;> ring
  · simp [cross, kap_eq]; ring

theorem cross_comm (a b : E7) : cross a b = -cross b a := by
  ext j
  · fin_cases j <;> simp [cross] <;> ring
  · simp [cross, kap_eq]; ring

/-- `a × (a × b) = -|a|² b + ⟪a, b⟫ a`. -/
theorem cross_cross_self (a b : E7) :
    cross a (cross a b) = -(⟪a, a⟫ • b) + ⟪a, b⟫ • a := by
  rw [inner_E7, inner_E7]
  ext j
  · fin_cases j <;> apply Complex.ext <;> simp [cross, kap_eq] <;> ring
  · simp [cross, kap_eq]; ring

theorem cross_add_right (a b b' : E7) : cross a (b + b') = cross a b + cross a b' := by
  rw [cross_comm, cross_add_left, cross_comm b, cross_comm b', neg_add, neg_neg, neg_neg]

theorem cross_smul_right (r : ℝ) (a b : E7) : cross a (r • b) = r • cross a b := by
  rw [cross_comm, cross_smul_left, cross_comm b, smul_neg, neg_neg]

theorem phi_cycl (a b c : E7) : phi a b c = phi b c a := by
  rw [phi, phi, Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

theorem phi_swap (a b c : E7) : phi a b c = -phi b a c := by
  rw [← inner_cross, cross_comm, inner_neg_left, inner_cross]

theorem inner_cross_left (a b : E7) : ⟪a, cross a b⟫ = 0 := by
  rw [real_inner_comm, inner_cross, phi_cycl, phi_cycl, ← inner_cross, cross_self, inner_zero_left]

/-- The polarisation of `cross_cross_self`. -/
theorem cross_cross_add (a b c : E7) :
    cross a (cross b c) + cross b (cross a c) =
      -((2 * ⟪a, b⟫) • c) + ⟪a, c⟫ • b + ⟪b, c⟫ • a := by
  have h1 := cross_cross_self (a + b) c
  simp only [cross_add_left, cross_add_right, cross_cross_self, inner_add_left,
    inner_add_right] at h1
  rw [real_inner_comm a b] at h1
  have h2 : cross a (cross b c) + cross b (cross a c) =
      (-(⟪a, a⟫ • c) + ⟪a, c⟫ • a + cross b (cross a c) +
        (cross a (cross b c) + (-(⟪b, b⟫ • c) + ⟪b, c⟫ • b))) -
      ((-(⟪a, a⟫ • c) + ⟪a, c⟫ • a) + (-(⟪b, b⟫ • c) + ⟪b, c⟫ • b)) := by abel
  rw [h2]
  have h3 : (-(⟪a, a⟫ • c) + ⟪a, c⟫ • a + cross b (cross a c) +
      (cross a (cross b c) + (-(⟪b, b⟫ • c) + ⟪b, c⟫ • b))) =
      -((⟪a, a⟫ + ⟪a, b⟫ + (⟪a, b⟫ + ⟪b, b⟫)) • c) + (⟪a, c⟫ + ⟪b, c⟫) • (a + b) := by
    rw [← h1]
  rw [h3]
  module

theorem inner_cross_cross (a b c : E7) :
    ⟪cross a b, cross a c⟫ = ⟪a, a⟫ * ⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫ := by
  rw [inner_cross, phi_cycl, phi_cycl, phi_swap, ← inner_cross, cross_cross_self, inner_add_left,
    inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm b c]
  ring

/-- The bracket as a combination of cross products. -/
noncomputable def brk (a b c : E7) : E7 := -cross a (cross b c) - ⟪a, b⟫ • c + ⟪a, c⟫ • b

theorem brk_self_right (a b : E7) : brk a b b = 0 := by
  have h1 : cross a 0 = 0 := by simpa using cross_smul_right 0 a 0
  rw [brk, cross_self, h1]
  module

theorem brk_self_left (a b : E7) : brk a a b = 0 := by
  rw [brk, cross_cross_self]
  module

theorem brk_self_outer (a b : E7) : brk a b a = 0 := by
  have h1 : cross a (cross b a) = -cross a (cross a b) := by
    rw [cross_comm b a, ← neg_one_smul ℝ, cross_smul_right, neg_one_smul]
  rw [brk, h1, cross_cross_self]
  module

theorem inner_brk_fst (a b c : E7) : ⟪brk a b c, a⟫ = 0 := by
  rw [brk, inner_add_left, inner_sub_left, inner_neg_left, real_inner_comm, inner_cross_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm a c, real_inner_comm a b]
  ring

theorem inner_brk_trd (a b c : E7) : ⟪brk a b c, c⟫ = 0 := by
  have h1 : ⟪cross a (cross b c), c⟫ = -⟪cross c a, cross c b⟫ := by
    rw [inner_cross, phi_cycl, phi_cycl, ← inner_cross, cross_comm b c, inner_neg_right]
  rw [brk, inner_add_left, inner_sub_left, inner_neg_left, h1, inner_cross_cross,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm a c, real_inner_comm b c]
  ring

theorem inner_brk_snd (a b c : E7) : ⟪brk a b c, b⟫ = 0 := by
  have h1 : ⟪cross a (cross b c), b⟫ = ⟪cross b a, cross b c⟫ := by
    rw [inner_cross, phi_cycl, phi_cycl, ← inner_cross]
  rw [brk, inner_add_left, inner_sub_left, inner_neg_left, h1, inner_cross_cross,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm a b, real_inner_comm b c]
  ring

theorem norm_cross_le (a b : E7) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← real_inner_self_eq_norm_sq, inner_cross_cross, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  nlinarith [mul_self_nonneg ⟪a, b⟫]

theorem norm_brk_le (a b c : E7) : ‖brk a b c‖ ≤ 3 * (‖a‖ * ‖b‖ * ‖c‖) := by
  have h1 : ‖cross a (cross b c)‖ ≤ ‖a‖ * (‖b‖ * ‖c‖) := (norm_cross_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_cross_le _ _) (norm_nonneg _))
  have h2 : ‖⟪a, b⟫ • c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
  have h3 : ‖⟪a, c⟫ • b‖ ≤ ‖a‖ * ‖c‖ * ‖b‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
  have h4 : ‖brk a b c‖ ≤ ‖cross a (cross b c)‖ + ‖⟪a, b⟫ • c‖ + ‖⟪a, c⟫ • b‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
    rw [norm_neg]
  nlinarith

/-- `⋆φ`, as `⋆φ (a, b, c, d) = ⟪-a × (b × c) - ⟪a, b⟫ c + ⟪a, c⟫ b, d⟫`
(`= (½ κ₃² + dh ∧ Im dt₁dt₂dt₃) (a, b, c, d)`). -/
noncomputable def starPhi : E7 [⋀^Fin 4]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    { toFun := fun v => ⟪brk (v 0) (v 1) (v 2), v 3⟫
      map_update_add' := by
        intro inst v i x y
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin 4)
        fin_cases i <;>
        simp [brk, cross_add_left, cross_add_right, inner_add_left, inner_add_right, add_smul,
          inner_sub_left, -WithLp.prod_inner_apply] <;> ring
      map_update_smul' := by
        intro inst v i r x
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin 4)
        fin_cases i <;>
        simp [brk, cross_smul_left, cross_smul_right, inner_add_left, real_inner_smul_left,
          real_inner_smul_right, inner_sub_left, -WithLp.prod_inner_apply] <;> ring
      map_eq_zero_of_eq' := by
        intro v i j h hij
        fin_cases i <;> fin_cases j <;> simp [-WithLp.prod_inner_apply] at h hij ⊢ <;>
        simp [h, brk_self_left, brk_self_right, brk_self_outer, inner_brk_fst, inner_brk_snd,
          inner_brk_trd, -WithLp.prod_inner_apply] } 3 fun v => by
    simp only [Fin.prod_univ_four]
    change |⟪brk (v 0) (v 1) (v 2), v 3⟫| ≤ _
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖brk (v 0) (v 1) (v 2)‖ * ‖v 3‖ ≤ 3 * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) * ‖v 3‖ :=
        mul_le_mul_of_nonneg_right (norm_brk_le _ _ _) (norm_nonneg _)
      _ = _ := by ring

theorem starPhi_apply (a b c d : E7) : starPhi ![a, b, c, d] = ⟪brk a b c, d⟫ := rfl

/-- The bracket of `⋆φ` is `brk`. -/
theorem bracket_starPhi (a b c : E7) : bracket starPhi a b c = brk a b c :=
  ext_inner_right ℝ fun d => by rw [inner_bracket, starPhi_apply]

/-- The Gram determinant `|a ∧ b ∧ c|²`. -/
noncomputable def gram3 (a b c : E7) : ℝ :=
  Matrix.det !![⟪a, a⟫, ⟪a, b⟫, ⟪a, c⟫; ⟪b, a⟫, ⟪b, b⟫, ⟪b, c⟫; ⟪c, a⟫, ⟪c, b⟫, ⟪c, c⟫]

theorem gram3_eq (a b c : E7) : gram3 a b c =
    ⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ + 2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪a, c⟫
    - ⟪a, a⟫ * ⟪b, c⟫ ^ 2 - ⟪b, b⟫ * ⟪a, c⟫ ^ 2 - ⟪c, c⟫ * ⟪a, b⟫ ^ 2 := by
  rw [gram3, Matrix.det_fin_three]
  simp [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]
  ring

/-- Harvey and Lawson: `|[a, b, c]|² + φ(a, b, c)² = |a ∧ b ∧ c|²`. -/
theorem norm_bracket_sq_add (a b c : E7) :
    ‖bracket starPhi a b c‖ ^ 2 + phi a b c ^ 2 = gram3 a b c := by
  have h1 : ⟪cross a (cross b c), c⟫ = -⟪cross c a, cross c b⟫ := by
    rw [inner_cross, phi_cycl, phi_cycl, ← inner_cross, cross_comm b c, inner_neg_right]
  have h2 : ⟪cross a (cross b c), b⟫ = ⟪cross b a, cross b c⟫ := by
    rw [inner_cross, phi_cycl, phi_cycl, ← inner_cross]
  have h3 : ⟪a, cross b c⟫ = phi a b c := by rw [real_inner_comm, inner_cross, ← phi_cycl]
  have h4 := inner_cross_cross a (cross b c) (cross b c)
  rw [inner_cross_cross b, h3] at h4
  rw [inner_cross_cross] at h1 h2
  rw [bracket_starPhi, ← real_inner_self_eq_norm_sq, gram3_eq]
  have h5 : ⟪brk a b c, brk a b c⟫ = ⟪cross a (cross b c), cross a (cross b c)⟫
      + 2 * (⟪a, b⟫ * ⟪cross a (cross b c), c⟫ - ⟪a, c⟫ * ⟪cross a (cross b c), b⟫)
      + (⟪a, b⟫ ^ 2 * ⟪c, c⟫ + ⟪a, c⟫ ^ 2 * ⟪b, b⟫ - 2 * ⟪a, b⟫ * ⟪a, c⟫ * ⟪b, c⟫) := by
    simp only [brk, inner_add_left, inner_sub_left, inner_neg_left, inner_add_right,
      inner_sub_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (cross a (cross b c)) b, real_inner_comm (cross a (cross b c)) c,
      real_inner_comm b c]
    ring
  rw [h5, h4, h1, h2, real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
  ring

/-- For vectors with `[a, b, c] = 0`, `φ (a, b, c)² = |a ∧ b ∧ c|²`. -/
theorem brk_eq_zero_iff (a b c : E7) : brk a b c = 0 ↔ phi a b c ^ 2 = gram3 a b c := by
  rw [← norm_bracket_sq_add, bracket_starPhi]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    have h1 : ‖brk a b c‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-! ### The torus and the group -/

/-- The derivatives `∂θ_j / ∂x_k`. -/
noncomputable def angC : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![-1 / 2, -(√3 / 2)], ![-1 / 2, √3 / 2]]

/-- The angles `θ₁, θ₂, θ₃` as functions of `x₁, x₂`. -/
noncomputable def ang (x : E2) : Fin 3 → ℝ :=
  ![x 0, -(x 0) / 2 - √3 / 2 * x 1, -(x 0) / 2 + √3 / 2 * x 1]

theorem ang_eq (x : E2) (j : Fin 3) : ang x j = angC j 0 * x 0 + angC j 1 * x 1 := by
  fin_cases j <;> simp [ang, angC] <;> ring

theorem ang_sum (x : E2) : ang x 0 + ang x 1 + ang x 2 = 0 := by
  simp [ang]; ring

/-- The angle `θ_j` as a linear form. -/
noncomputable def angL (j : Fin 3) : E2 →L[ℝ] ℝ :=
  angC j 0 • EuclideanSpace.proj 0 + angC j 1 • EuclideanSpace.proj 1

theorem angL_apply (j : Fin 3) (x : E2) : angL j x = ang x j := by
  rw [ang_eq]; simp [angL]

theorem angL_single (j : Fin 3) (k : Fin 2) : angL j (EuclideanSpace.single k 1) = angC j k := by
  fin_cases k <;> simp [angL]

theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The lattice of the torus `T² = {θ ∈ (ℝ/2π)³ : θ₁ + θ₂ + θ₃ = 0}` in the coordinates `x`: the
vectors with `θ = 2π (1, -1, 0)` and `2π (0, -1, 1)`. -/
noncomputable def latT : Module.Basis (Fin 2) ℝ E2 :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := ![!₂[2 * Real.pi, 2 * Real.pi / √3], !₂[0, 4 * Real.pi / √3]])
    (LinearIndependent.pair_iff.2 fun s t h => by
      have h0 := congrArg (fun v : E2 => v 0) h
      have h1 := congrArg (fun v : E2 => v 1) h
      have h3 : √3 ≠ 0 := by positivity
      simp [Real.pi_ne_zero] at h0
      subst h0
      simp [Real.pi_ne_zero] at h1
      exact ⟨rfl, h1⟩) (by simp)

theorem latT_zero : latT 0 = !₂[2 * Real.pi, 2 * Real.pi / √3] := by simp [latT]
theorem latT_one : latT 1 = !₂[0, 4 * Real.pi / √3] := by simp [latT]

theorem ang_latT_zero : ang (latT 0) = ![2 * Real.pi, -(2 * Real.pi), 0] := by
  have h3 : √3 ≠ 0 := by positivity
  rw [latT_zero]
  ext j; fin_cases j <;> simp [ang] <;> field_simp <;> ring

theorem ang_latT_one : ang (latT 1) = ![0, -(2 * Real.pi), 2 * Real.pi] := by
  have h3 : √3 ≠ 0 := by positivity
  rw [latT_one]
  ext j; fin_cases j <;> simp [ang] <;> field_simp <;> ring

theorem ang_add (x y : E2) (j : Fin 3) : ang (x + y) j = ang x j + ang y j := by
  simp only [← angL_apply, map_add]

/-- The parametrisation `X_C` of the link of the cone of Harvey and Lawson. -/
noncomputable def linkHL (x : E2) : E7 :=
  WithLp.toLp 2 (!₂[Complex.exp (ang x 0 * Complex.I) / √3, Complex.exp (ang x 1 * Complex.I) / √3,
    Complex.exp (ang x 2 * Complex.I) / √3], 0)

/-- The cone `C_HL`. -/
def coneHL : Set E7 := {v | ∃ r : ℝ, 0 ≤ r ∧ ∃ x, v = r • linkHL x}

/-- `P₀` on the torus: the rotation by `2π/3`. -/
noncomputable def rotT (x : E2) : E2 := !₂[-(x 0) / 2 - √3 / 2 * x 1, √3 / 2 * x 0 - x 1 / 2]

/-- `Z P₀` on the torus: the translation by this vector, `θ = (2π/3) (1, 1, -2)`. -/
noncomputable def shiftT : E2 := !₂[2 * Real.pi / 3, -(2 * Real.pi / √3)]

/-- `f` is a map on the torus which is equivariant under the group `G` of order `36`, generated by
`P₀ : t ↦ (t₂, t₃, t₁)`, `Z P₀ : t ↦ ω t`, `R₂ : (t, h) ↦ (t₁, t₃, t₂, -h)`,
`R₁ : t ↦ (t̄₁, t̄₃, t̄₂)`. -/
structure IsEquivariant (f : E2 → E7) : Prop where
  periodic : ∀ k x, f (x + latT k) = f x
  rot : ∀ x, f (rotT x) = WithLp.toLp 2 (!₂[(f x).fst 1, (f x).fst 2, (f x).fst 0], (f x).snd)
  shift : ∀ x, f (x + shiftT) =
    WithLp.toLp 2 (Complex.exp (2 * Real.pi * Complex.I / 3) • (f x).fst, (f x).snd)
  refl₂ : ∀ x, f !₂[x 0, -x 1] =
    WithLp.toLp 2 (!₂[(f x).fst 0, (f x).fst 2, (f x).fst 1], -(f x).snd)
  refl₁ : ∀ x, f !₂[-x 0, x 1] =
    WithLp.toLp 2 (!₂[conj ((f x).fst 0), conj ((f x).fst 2), conj ((f x).fst 1)], (f x).snd)

/-- The integral over the torus, `= area · mean`. -/
noncomputable def torusInt (f : E2 → ℝ) : ℝ := 8 * Real.pi ^ 2 / √3 * torusMean latT f

/-! ### The cone of Harvey and Lawson -/

/-- The vector with the components `c_j e^{iθ_j} / √3` and `h = 0`. -/
noncomputable def hlVec (c : Fin 3 → ℂ) (x : E2) : E7 :=
  WithLp.toLp 2 (WithLp.toLp 2 fun j => c j * Complex.exp (ang x j * Complex.I) / √3, 0)

theorem hlVec_fst (c : Fin 3 → ℂ) (x : E2) (j : Fin 3) :
    (hlVec c x).fst j = c j * Complex.exp (ang x j * Complex.I) / √3 := rfl

theorem hlVec_snd (c : Fin 3 → ℂ) (x : E2) : (hlVec c x).snd = 0 := rfl

theorem linkHL_eq (x : E2) : linkHL x = hlVec (fun _ => 1) x := by
  ext j
  · fin_cases j <;> simp [linkHL, hlVec]
  · rfl

theorem inner_hlVec (c d : Fin 3 → ℂ) (x : E2) : ⟪hlVec c x, hlVec d x⟫ =
    ((c 0 * conj (d 0)).re + (c 1 * conj (d 1)).re + (c 2 * conj (d 2)).re) / 3 := by
  have h1 (j : Fin 3) (z w : ℂ) : (z * Complex.exp (ang x j * Complex.I) / √3).re *
      (w * Complex.exp (ang x j * Complex.I) / √3).re +
      (z * Complex.exp (ang x j * Complex.I) / √3).im *
      (w * Complex.exp (ang x j * Complex.I) / √3).im = (z * conj w).re / 3 := by
    have h2 := Real.sin_sq_add_cos_sq (ang x j)
    have h3 := sqrt3_sq
    have h4 : √3 ≠ 0 := by positivity
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im]
    rw [div_mul_div_comm, div_mul_div_comm, h3, ← add_div]
    congr 1
    linear_combination (z.re * w.re + z.im * w.im) * h2
  rw [inner_E7]
  simp only [hlVec_fst, hlVec_snd, h1]
  ring

theorem phi_hlVec (a b c : Fin 3 → ℂ) (x : E2) : phi (hlVec a x) (hlVec b x) (hlVec c x) =
    -(Matrix.det !![a 0, a 1, a 2; b 0, b 1, b 2; c 0, c 1, c 2] / (√3 * √3 * √3 : ℝ)).re := by
  have h1 : Complex.exp (ang x 0 * Complex.I) * Complex.exp (ang x 1 * Complex.I) *
      Complex.exp (ang x 2 * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_add, ang_sum]
    simp
  rw [phi, hlVec_snd, hlVec_snd, hlVec_snd, zero_mul, zero_mul, zero_mul, add_zero, add_zero,
    zero_sub, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [hlVec_fst]
  congr 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one]
  push_cast
  generalize Complex.exp (ang x 0 * Complex.I) = e0 at *
  generalize Complex.exp (ang x 1 * Complex.I) = e1 at *
  generalize Complex.exp (ang x 2 * Complex.I) = e2 at *
  have h4 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √3 ≠ 0)
  field_simp
  linear_combination (a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0
    + a 2 * b 0 * c 1 - a 2 * b 1 * c 0) * h1

theorem norm_linkHL (x : E2) : ‖linkHL x‖ = 1 := by
  have h1 : ‖linkHL x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, linkHL_eq, inner_hlVec]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- `X_C` as a combination of fixed vectors. -/
theorem hlVec_eq_sum (c : Fin 3 → ℂ) (x : E2) : hlVec c x =
    ∑ j, (Real.cos (ang x j) • WithLp.toLp 2 (EuclideanSpace.single j (c j / √3), (0 : ℝ))
      + Real.sin (ang x j) •
        WithLp.toLp 2 (EuclideanSpace.single j (c j * Complex.I / √3), (0 : ℝ)) : E7) := by
  have key (j : Fin 3) : Complex.exp (ang x j * Complex.I) =
      Real.cos (ang x j) + Real.sin (ang x j) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; rfl
  ext i
  · rw [hlVec_fst, key]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  · simp [Fin.sum_univ_three, hlVec]

theorem hasFDerivAt_hlVec (c : Fin 3 → ℂ) (x : E2) : ∃ f' : E2 →L[ℝ] E7,
    HasFDerivAt (hlVec c) f' x ∧
      ∀ k, f' (EuclideanSpace.single k 1) = hlVec (fun j => c j * Complex.I * angC j k) x := by
  have h1 (j : Fin 3) : HasFDerivAt (fun x => ang x j) (angL j) x :=
    (angL j).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun x => (angL_apply j x).symm)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((h1 j).cos.smul_const (WithLp.toLp 2 (EuclideanSpace.single j (c j / √3), (0 : ℝ)) : E7)).add
      ((h1 j).sin.smul_const
        (WithLp.toLp 2 (EuclideanSpace.single j (c j * Complex.I / √3), (0 : ℝ)) : E7))
  refine ⟨_, h2.congr_of_eventuallyEq (.of_forall fun x => hlVec_eq_sum c x), fun k => ?_⟩
  rw [hlVec_eq_sum]
  simp only [_root_.sum_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, angL_single, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext i
  · fin_cases j <;> fin_cases i <;> simp <;> ring_nf <;> simp
  · simp

theorem differentiable_linkHL : Differentiable ℝ linkHL := fun x => by
  obtain ⟨f', h1, -⟩ := hasFDerivAt_hlVec (fun _ => 1) x
  exact (h1.congr_of_eventuallyEq (.of_forall linkHL_eq)).differentiableAt

theorem contDiff_linkHL {m : ℕ∞} : ContDiff ℝ m linkHL := by
  rw [show linkHL = fun x => hlVec (fun _ => 1) x from funext linkHL_eq]
  simp only [hlVec_eq_sum, ← angL_apply]
  fun_prop

theorem dd_linkHL (k : Fin 2) (x : E2) :
    dd k linkHL x = hlVec (fun j => Complex.I * angC j k) x := by
  obtain ⟨f', h1, h2⟩ := hasFDerivAt_hlVec (fun _ => 1) x
  rw [dd, (h1.congr_of_eventuallyEq (.of_forall linkHL_eq)).fderiv, h2]
  simp

theorem ang_injective : Function.Injective ang := fun x y h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 : √3 ≠ 0 := by positivity
  simp [ang] at h0 h1 h2
  ext k
  fin_cases k
  · exact h0
  · refine mul_left_cancel₀ h3 ?_
    change √3 * x 1 = √3 * y 1
    linarith

theorem ang_smul (r : ℝ) (x : E2) (j : Fin 3) : ang (r • x) j = r * ang x j := by
  simp only [← angL_apply, map_smul, smul_eq_mul]

theorem exp_add_two_pi (θ : ℝ) (n : ℤ) :
    Complex.exp ((θ + n * (2 * Real.pi) : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

theorem ang_add_lattice (x : E2) (m : Fin 2 → ℤ) (j : Fin 3) :
    ang (x + ∑ k, m k • latT k) j = ang x j + (![m 0, -m 0 - m 1, m 1] j : ℤ) * (2 * Real.pi) := by
  rw [ang_add, Fin.sum_univ_two, ang_add, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
    ang_smul, ang_smul, ang_latT_zero, ang_latT_one]
  fin_cases j <;> simp; ring

theorem linkHL_add_lattice (x : E2) (m : Fin 2 → ℤ) :
    linkHL (x + ∑ k, m k • latT k) = linkHL x := by
  rw [linkHL_eq, linkHL_eq]
  ext j
  · rw [hlVec_fst, hlVec_fst, ang_add_lattice, exp_add_two_pi]
  · rw [hlVec_snd, hlVec_snd]

/-- `X_C` is injective on the torus. -/
theorem linkHL_inj {x x' : E2} (h : linkHL x = linkHL x') :
    ∃ m : Fin 2 → ℤ, x' = x + ∑ k, m k • latT k := by
  have h3 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √3 ≠ 0)
  have h1 (j : Fin 3) : ∃ n : ℤ, ang x' j = ang x j + n * (2 * Real.pi) := by
    have h2 := congrArg (fun v : E7 => v.fst j) h
    simp only [linkHL_eq, hlVec_fst, one_mul] at h2
    have h4 := (div_left_inj₀ h3).1 h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4.symm
    refine ⟨n, ?_⟩
    have h5 : ((ang x' j : ℝ) : ℂ) = ((ang x j + n * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
      push_cast; ring
    exact_mod_cast h5
  choose n hn using h1
  have h2 : (n 0 + n 1 + n 2 : ℤ) = 0 := by
    have h4 := ang_sum x'
    rw [hn, hn, hn] at h4
    have h5 : ((n 0 + n 1 + n 2 : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
      push_cast; linarith [ang_sum x]
    exact_mod_cast (mul_eq_zero.1 h5).resolve_right (by positivity)
  refine ⟨![n 0, n 2], ang_injective (funext fun j => ?_)⟩
  rw [ang_add_lattice, hn]
  congr 3
  fin_cases j
  · rfl
  · simp; lia
  · rfl

theorem linkHL_shift (x : E2) : linkHL (x + shiftT) =
    WithLp.toLp 2 (Complex.exp (2 * Real.pi * Complex.I / 3) • (linkHL x).fst, (linkHL x).snd) := by
  have h3 : √3 ≠ 0 := by positivity
  have h1 (j : Fin 3) : Complex.exp (ang (x + shiftT) j * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I / 3) * Complex.exp (ang x j * Complex.I) := by
    rw [← Complex.exp_add, ang_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨![0, 0, -1] j, ?_⟩
    have h2 : ang shiftT j = 2 * Real.pi / 3 + (![0, 0, -1] j : ℤ) * (2 * Real.pi) := by
      fin_cases j <;> simp [ang, shiftT] <;> field_simp <;> ring
    rw [h2]
    push_cast; ring
  rw [linkHL_eq, linkHL_eq]
  ext j
  · rw [hlVec_fst, h1, WithLp.toLp_fst, PiLp.smul_apply, hlVec_fst, smul_eq_mul]
    ring
  · rw [hlVec_snd, WithLp.toLp_snd, hlVec_snd]

/-- `X_C` is equivariant. -/
theorem isEquivariant_linkHL : IsEquivariant linkHL where
  periodic k x := by
    have h1 := linkHL_add_lattice x (Pi.single k 1)
    have h2 : ∑ i, (Pi.single k 1 : Fin 2 → ℤ) i • latT i = latT k := by
      simp [Pi.single_apply]
    rwa [h2] at h1
  rot x := by
    have h1 : ang (rotT x) = ![ang x 1, ang x 2, ang x 0] := by
      have h2 := sqrt3_sq
      ext j; fin_cases j
      · simp [ang, rotT]
      · simp [ang, rotT]; linear_combination (-(x 0) / 4) * h2
      · simp [ang, rotT]; linear_combination (x 0 / 4) * h2
    ext j
    · fin_cases j <;> simp [linkHL, h1]
    · simp [linkHL]
  shift := linkHL_shift
  refl₂ x := by
    have h1 : ang !₂[x 0, -x 1] = ![ang x 0, ang x 2, ang x 1] := by
      ext j; fin_cases j <;> simp [ang]; ring
    ext j
    · fin_cases j <;> simp [linkHL, h1]
    · simp [linkHL]
  refl₁ x := by
    have h1 : ang !₂[-x 0, x 1] = ![-ang x 0, -ang x 2, -ang x 1] := by
      ext j; fin_cases j <;> simp [ang] <;> ring
    ext j
    · fin_cases j <;> simp [linkHL, h1, ← Complex.exp_conj]
    · simp [linkHL]

/-! ### Associative immersions of the form `F = e^t y (t, x)` -/

/-- `Ξ(y) = [y + y_t, y₁, y₂]`. -/
noncomputable def Xi (y : ℝ × E2 → E7) (p : ℝ × E2) : E7 :=
  bracket starPhi (y p + pd 0 y p) (pd 1 y p) (pd 2 y p)

/-- The map `F = e^t y`. -/
noncomputable def expMul (y : ℝ × E2 → E7) (p : ℝ × E2) : E7 := Real.exp p.1 • y p

/-- `F` is an immersion with associative tangent spaces (`φ = ± vol` on them). -/
def IsAssociativeImmersion (F : ℝ × E2 → E7) : Prop :=
  ∀ p, LinearIndependent ℝ ![pd 0 F p, pd 1 F p, pd 2 F p] ∧
    phi (pd 0 F p) (pd 1 F p) (pd 2 F p) ^ 2 = gram3 (pd 0 F p) (pd 1 F p) (pd 2 F p)

section expMul

variable {y : ℝ × E2 → E7} {p : ℝ × E2}

theorem hasFDerivAt_expMul (hy : DifferentiableAt ℝ y p) : HasFDerivAt (expMul y)
    (Real.exp p.1 • fderiv ℝ y p + (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ E2).smulRight (y p))
    p :=
  hasFDerivAt_fst.exp.smul hy.hasFDerivAt

theorem pd_zero_expMul (hy : DifferentiableAt ℝ y p) :
    pd 0 (expMul y) p = Real.exp p.1 • (y p + pd 0 y p) := by
  rw [pd, (hasFDerivAt_expMul hy).fderiv]
  simp [pd, add_comm]

theorem pd_one_expMul (hy : DifferentiableAt ℝ y p) :
    pd 1 (expMul y) p = Real.exp p.1 • pd 1 y p := by
  rw [pd, (hasFDerivAt_expMul hy).fderiv]
  simp [pd]

theorem pd_two_expMul (hy : DifferentiableAt ℝ y p) :
    pd 2 (expMul y) p = Real.exp p.1 • pd 2 y p := by
  rw [pd, (hasFDerivAt_expMul hy).fderiv]
  simp [pd]

/-- The derivatives on the torus of the slices of a function on `ℝ × ℝ²`. -/
theorem dd_slice {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {y : ℝ × E2 → V}
    {t : ℝ} {x : E2} (hy : DifferentiableAt ℝ y (t, x)) (k : Fin 2) :
    dd k (fun x => y (t, x)) x = pd k.succ y (t, x) := by
  have h1 : HasFDerivAt (fun x => y (t, x)) _ x :=
    hy.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [dd, h1.fderiv, pd]
  fin_cases k <;> simp

end expMul

theorem brk_smul_left (r : ℝ) (a b c : E7) : brk (r • a) b c = r • brk a b c := by
  rw [brk, brk, cross_smul_left, real_inner_smul_left, real_inner_smul_left]
  module

theorem differentiable_cone : Differentiable ℝ fun p : ℝ × E2 => linkHL p.2 :=
  differentiable_linkHL.comp differentiable_snd

theorem pd_cone (i : Fin 3) (p : ℝ × E2) : pd i (fun p : ℝ × E2 => linkHL p.2) p =
    ![0, dd 0 linkHL p.2, dd 1 linkHL p.2] i := by
  have h1 : HasFDerivAt (fun p : ℝ × E2 => linkHL p.2) _ p :=
    (differentiable_linkHL p.2).hasFDerivAt.comp p hasFDerivAt_snd
  rw [pd, h1.fderiv]
  fin_cases i <;> simp [dd]

/-- The Gram matrix of `X_C`, `∂₁X_C`, `∂₂X_C` is diagonal, with entries `1`, `1/2`, `1/2`. -/
theorem linkHL_gram (x : E2) : ⟪linkHL x, linkHL x⟫ = 1 ∧ (∀ k, ⟪linkHL x, dd k linkHL x⟫ = 0) ∧
    (∀ k, ⟪dd k linkHL x, dd k linkHL x⟫ = 1 / 2) ∧ ⟪dd 0 linkHL x, dd 1 linkHL x⟫ = 0 := by
  have h1 := sqrt3_sq
  refine ⟨?_, fun k => ?_, fun k => ?_, ?_⟩
  · rw [linkHL_eq, inner_hlVec]; norm_num
  · rw [dd_linkHL, linkHL_eq, inner_hlVec]
    simp
  · rw [dd_linkHL, inner_hlVec]
    fin_cases k <;> simp [angC, map_ofNat] <;> linarith
  · rw [dd_linkHL, dd_linkHL, inner_hlVec]
    simp [angC]

theorem phi_linkHL (x : E2) : phi (linkHL x) (dd 0 linkHL x) (dd 1 linkHL x) ^ 2 = 1 / 4 := by
  have h3 : √3 ≠ 0 := by positivity
  have h1 : phi (linkHL x) (dd 0 linkHL x) (dd 1 linkHL x) = -(1 / 2) := by
    rw [dd_linkHL, dd_linkHL, linkHL_eq, phi_hlVec, Complex.div_ofReal_re]
    have h2 : (Matrix.det !![(1 : ℂ), 1, 1; Complex.I * angC 0 0, Complex.I * angC 1 0,
        Complex.I * angC 2 0; Complex.I * angC 0 1, Complex.I * angC 1 1,
        Complex.I * angC 2 1]).re = 3 * √3 / 2 := by
      rw [Matrix.det_fin_three]
      simp [angC]
      ring
    rw [h2, sqrt3_sq]
    field_simp
  rw [h1]; norm_num

theorem gram3_linkHL (x : E2) : gram3 (linkHL x) (dd 0 linkHL x) (dd 1 linkHL x) = 1 / 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := linkHL_gram x
  rw [gram3_eq, h1, h2, h2, h3, h3, h4]
  norm_num

theorem gram3_smul (r : ℝ) (a b c : E7) : gram3 (r • a) (r • b) (r • c) = r ^ 6 * gram3 a b c := by
  simp only [gram3_eq, real_inner_smul_left, real_inner_smul_right]
  ring

theorem phi_smul (r : ℝ) (a b c : E7) : phi (r • a) (r • b) (r • c) = r ^ 3 * phi a b c := by
  rw [← inner_cross, ← inner_cross, cross_smul_left, cross_smul_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem gram3_eq_det (a b c : E7) : gram3 a b c = (Matrix.gram ℝ ![a, b, c]).det := by
  rw [gram3]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- If the Gram determinant is not zero, the vectors are independent. -/
theorem linearIndependent_of_gram3 {a b c : E7} (h : gram3 a b c ≠ 0) :
    LinearIndependent ℝ ![a, b, c] :=
  Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) (gram3_eq_det a b c ▸ h)

theorem gram3_pos {a b c : E7} (h : LinearIndependent ℝ ![a, b, c]) : 0 < gram3 a b c := by
  rw [gram3_eq_det]
  exact (Matrix.posDef_gram_of_linearIndependent h).det_pos

/-- The cone of Harvey and Lawson is associative: Proposition 2.2 (i). -/
theorem isAssociativeImmersion_cone : IsAssociativeImmersion (expMul fun p => linkHL p.2) := by
  intro p
  have h1 := Real.exp_pos p.1
  rw [pd_zero_expMul (differentiable_cone p), pd_one_expMul (differentiable_cone p),
    pd_two_expMul (differentiable_cone p), pd_cone, pd_cone, pd_cone]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero]
  refine ⟨linearIndependent_of_gram3 ?_, ?_⟩
  · rw [gram3_smul, gram3_linkHL]
    positivity
  · rw [phi_smul, gram3_smul, gram3_linkHL, mul_pow, phi_linkHL]
    ring

end Junction
