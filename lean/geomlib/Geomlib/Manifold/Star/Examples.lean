/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Star

/-!
# The signs of the star operator in dimensions two and three

Let `b` be a positively oriented orthonormal basis, and `dx, dy, dz` the dual basis. The star of
every product of these forms is computed from the definition; the general theorem
`hodgeStar_hodgeStar` is not used. So the signs can be compared with the usual ones:

* in the plane `*1 = dx ∧ dy`, `*dx = dy`, `*dy = -dx`, `*(dx ∧ dy) = 1`; hence `** = -1` in
  degree `1`, and `** = 1` in the degrees `0` and `2`;
* in space `*1 = dx ∧ dy ∧ dz`, `*dx = dy ∧ dz`, `*dy = dz ∧ dx`, `*dz = dx ∧ dy`,
  `*(dy ∧ dz) = dx`, `*(dz ∧ dx) = dy`, `*(dx ∧ dy) = dz`, `*(dx ∧ dy ∧ dz) = 1`; hence `** = 1`
  in all degrees.
-/

open ContinuousAlternatingMap

namespace FormExamples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}

/-- The form `1` of degree `0`. -/
noncomputable def one (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V [⋀^Fin 0]→L[ℝ] ℝ := constOfIsEmpty ℝ V (Fin 0) (1 : ℝ)

/-- The product `bᵢ^* ∧ α` with a linear form of the dual basis. -/
noncomputable def dual {k : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (i : Fin d)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) : V [⋀^Fin (k + 1)]→L[ℝ] ℝ := oneWedge (innerSL ℝ (b i)) α

theorem curryLeft_dual_one (b : OrthonormalBasis (Fin d) ℝ V) (i j : Fin d) :
    (dual b i (one V)).curryLeft (b j) = if i = j then one V else 0 := by
  rw [dual, curryLeft_oneWedge_zero, innerSL_apply_apply, b.inner_eq_ite]
  split <;> simp

theorem curryLeft_dual {k : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (i j : Fin d)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (dual b i α).curryLeft (b j) = (if i = j then α else 0) - dual b i (α.curryLeft (b j)) := by
  rw [dual, curryLeft_oneWedge, innerSL_apply_apply, b.inner_eq_ite, dual]
  split <;> simp

@[simp]
theorem dual_zero {k : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (i : Fin d) :
    dual b i (0 : V [⋀^Fin k]→L[ℝ] ℝ) = 0 := oneWedge_zero _

theorem dual_neg {k : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (i : Fin d) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    dual b i (-α) = -dual b i α := by
  rw [dual, ← neg_one_smul ℝ α, oneWedge_smul, neg_one_smul, dual]

theorem curryLeft_neg_form {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (v : V) :
    (-α).curryLeft v = -α.curryLeft v := rfl

theorem dual_dual_comm {k : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (i j : Fin d)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) : dual b i (dual b j α) = -dual b j (dual b i α) :=
  oneWedge_oneWedge_comm _ _ _

/-- A form of the highest degree with the value `1` on the basis is the volume form. -/
theorem volForm_eq [Fact (Module.finrank ℝ V = d)] {o : Orientation ℝ V (Fin d)}
    (b : OrthonormalBasis (Fin d) ℝ V) (hb : b.toBasis.orientation = o)
    {ω : V [⋀^Fin d]→L[ℝ] ℝ} (h : ω b = 1) : volForm o = ω := by
  ext v
  have h1 := AlternatingMap.congr_fun (ω.toAlternatingMap.eq_smul_basis_det b.toBasis) v
  have h2 : ω.toAlternatingMap b.toBasis = 1 := h
  rw [h2, one_smul] at h1
  rw [volForm_apply, o.volumeForm_robust b hb]
  exact h1.symm

section star

variable [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = d)] {k l : ℕ}

/-- `*1 = vol`, in the notation of this file. -/
theorem hodgeStar_one (o : Orientation ℝ V (Fin d)) (h : d + 0 = d) :
    hodgeStar o h (one V) = volForm o := by
  ext v
  rw [hodgeStar_zero_apply]
  exact mul_one _

/-- The contraction with the form `1` changes nothing. -/
theorem formContract_one (τ : V [⋀^Fin (l + 0)]→L[ℝ] ℝ) : formContract 0 (one V) τ = τ := by
  ext v
  exact mul_one _

omit [Fact (Module.finrank ℝ V = d)] in
theorem formContract_dual (b : OrthonormalBasis (Fin d) ℝ V) (i : Fin d)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (τ : V [⋀^Fin (l + (k + 1))]→L[ℝ] ℝ) :
    formContract (k + 1) (dual b i α) τ =
      formContract (l := l) k α (ContinuousAlternatingMap.curryLeft (n := l + k) τ (b i)) :=
  formContract_oneWedge (fun _ => rfl) k α τ

end star

/-! ### The plane -/

section plane

variable [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = 2)] {o : Orientation ℝ V (Fin 2)}
  (b : OrthonormalBasis (Fin 2) ℝ V) (hb : b.toBasis.orientation = o)

include hb

omit [FiniteDimensional ℝ V] in
/-- `vol = dx ∧ dy`. -/
theorem volForm_plane : volForm o = dual b 0 (dual b 1 (one V)) := by
  refine volForm_eq b hb ?_
  have h : (b : Fin 2 → V) = Matrix.vecCons (b 0) (Matrix.vecCons (b 1) ![]) := by
    funext i
    fin_cases i <;> rfl
  have h1 : ((dual b 0 (dual b 1 (one V))).curryLeft (b 0)).curryLeft (b 1) = one V := by
    simp [curryLeft_dual, curryLeft_dual_one]
  rw [h, ← curryLeft_apply_apply, ← curryLeft_apply_apply, h1]
  rfl

/-- `*1 = dx ∧ dy`. -/
theorem star_plane_one : hodgeStar o (l := 2) (k := 0) rfl (one V) =
    dual b 0 (dual b 1 (one V)) := by
  rw [hodgeStar_one, volForm_plane b hb]

/-- **`*dx = dy`.** -/
theorem star_plane_dx :
    hodgeStar o (l := 1) (k := 1) rfl (dual b 0 (one V)) = dual b 1 (one V) := by
  rw [hodgeStar, degCast_rfl, volForm_plane b hb, formContract_dual, formContract_one,
    curryLeft_dual, curryLeft_dual_one]
  simp

/-- **`*dy = -dx`.** -/
theorem star_plane_dy :
    hodgeStar o (l := 1) (k := 1) rfl (dual b 1 (one V)) = -dual b 0 (one V) := by
  rw [hodgeStar, degCast_rfl, volForm_plane b hb, formContract_dual, formContract_one,
    curryLeft_dual, curryLeft_dual_one]
  simp

/-- `*(dx ∧ dy) = 1`. -/
theorem star_plane_dx_dy :
    hodgeStar o (l := 0) (k := 2) rfl (dual b 0 (dual b 1 (one V))) = one V := by
  rw [← volForm_plane b hb]
  ext v
  rw [hodgeStar_volForm]
  rfl

/-- `**1 = 1`. -/
theorem star_star_plane_one : hodgeStar o (l := 0) (k := 2) rfl
    (hodgeStar o (l := 2) (k := 0) rfl (one V)) = one V := by
  rw [star_plane_one b hb, star_plane_dx_dy b hb]

/-- **`**dx = -dx`** in the plane, as in `hodgeStar_hodgeStar` with `k * l = 1`. -/
theorem star_star_plane_dx : hodgeStar o (l := 1) (k := 1) rfl
    (hodgeStar o (l := 1) (k := 1) rfl (dual b 0 (one V))) = -dual b 0 (one V) := by
  rw [star_plane_dx b hb, star_plane_dy b hb]

/-- `**dy = -dy`. -/
theorem star_star_plane_dy : hodgeStar o (l := 1) (k := 1) rfl
    (hodgeStar o (l := 1) (k := 1) rfl (dual b 1 (one V))) = -dual b 1 (one V) := by
  rw [star_plane_dy b hb, hodgeStar_neg, star_plane_dx b hb]

/-- `**(dx ∧ dy) = dx ∧ dy`. -/
theorem star_star_plane_dx_dy : hodgeStar o (l := 2) (k := 0) rfl
    (hodgeStar o (l := 0) (k := 2) rfl (dual b 0 (dual b 1 (one V)))) =
      dual b 0 (dual b 1 (one V)) := by
  rw [star_plane_dx_dy b hb, star_plane_one b hb]

end plane

/-! ### Space -/

section space

variable [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = 3)] {o : Orientation ℝ V (Fin 3)}
  (b : OrthonormalBasis (Fin 3) ℝ V) (hb : b.toBasis.orientation = o)

include hb

omit [FiniteDimensional ℝ V] in
/-- `vol = dx ∧ dy ∧ dz`. -/
theorem volForm_space : volForm o = dual b 0 (dual b 1 (dual b 2 (one V))) := by
  refine volForm_eq b hb ?_
  have h : (b : Fin 3 → V) =
      Matrix.vecCons (b 0) (Matrix.vecCons (b 1) (Matrix.vecCons (b 2) ![])) := by
    funext i
    fin_cases i <;> rfl
  have h1 : (((dual b 0 (dual b 1 (dual b 2 (one V)))).curryLeft (b 0)).curryLeft
      (b 1)).curryLeft (b 2) = one V := by
    simp [curryLeft_dual, curryLeft_dual_one]
  rw [h, ← curryLeft_apply_apply, ← curryLeft_apply_apply, ← curryLeft_apply_apply, h1]
  rfl

/-- `*1 = dx ∧ dy ∧ dz`. -/
theorem star_space_one : hodgeStar o (l := 3) (k := 0) rfl (one V) =
    dual b 0 (dual b 1 (dual b 2 (one V))) := by
  rw [hodgeStar_one, volForm_space b hb]

/-- `*(dx ∧ dy ∧ dz) = 1`. -/
theorem star_space_dx_dy_dz : hodgeStar o (l := 0) (k := 3) rfl
    (dual b 0 (dual b 1 (dual b 2 (one V)))) = one V := by
  rw [← volForm_space b hb]
  ext v
  rw [hodgeStar_volForm]
  rfl

/-- `*bᵢ^* = ι_{bᵢ} vol`. -/
private theorem star_space_one_form (i : Fin 3) :
    hodgeStar o (l := 2) (k := 1) rfl (dual b i (one V)) = ContinuousAlternatingMap.curryLeft
      (n := 2) (dual b 0 (dual b 1 (dual b 2 (one V)))) (b i) := by
  rw [hodgeStar, degCast_rfl, volForm_space b hb, formContract_dual, formContract_one]

/-- `*(bᵢ^* ∧ bⱼ^*) = ι_{bⱼ} ι_{bᵢ} vol`. -/
private theorem star_space_two_form (i j : Fin 3) :
    hodgeStar o (l := 1) (k := 2) rfl (dual b i (dual b j (one V))) =
      ContinuousAlternatingMap.curryLeft (n := 1) (ContinuousAlternatingMap.curryLeft
        (n := 2) (dual b 0 (dual b 1 (dual b 2 (one V)))) (b i)) (b j) := by
  rw [hodgeStar, degCast_rfl, volForm_space b hb, formContract_dual, formContract_dual,
    formContract_one]

/-- **`*dx = dy ∧ dz`.** -/
theorem star_space_dx : hodgeStar o (l := 2) (k := 1) rfl (dual b 0 (one V)) =
    dual b 1 (dual b 2 (one V)) := by
  rw [star_space_one_form b hb]
  simp [curryLeft_dual, curryLeft_dual_one]

/-- **`*dy = dz ∧ dx`.** -/
theorem star_space_dy : hodgeStar o (l := 2) (k := 1) rfl (dual b 1 (one V)) =
    dual b 2 (dual b 0 (one V)) := by
  rw [star_space_one_form b hb, dual_dual_comm b 2 0]
  simp [curryLeft_dual, curryLeft_dual_one]

/-- **`*dz = dx ∧ dy`.** -/
theorem star_space_dz : hodgeStar o (l := 2) (k := 1) rfl (dual b 2 (one V)) =
    dual b 0 (dual b 1 (one V)) := by
  rw [star_space_one_form b hb]
  simp [curryLeft_dual, curryLeft_dual_one, dual_neg]

/-- `*(dy ∧ dz) = dx`. -/
theorem star_space_dy_dz : hodgeStar o (l := 1) (k := 2) rfl (dual b 1 (dual b 2 (one V))) =
    dual b 0 (one V) := by
  rw [star_space_two_form b hb]
  simp [curryLeft_dual, curryLeft_dual_one, curryLeft_neg_form]

/-- `*(dz ∧ dx) = dy`. -/
theorem star_space_dz_dx : hodgeStar o (l := 1) (k := 2) rfl (dual b 2 (dual b 0 (one V))) =
    dual b 1 (one V) := by
  rw [star_space_two_form b hb]
  simp [curryLeft_dual, curryLeft_dual_one, dual_neg]

/-- `*(dx ∧ dy) = dz`. -/
theorem star_space_dx_dy : hodgeStar o (l := 1) (k := 2) rfl (dual b 0 (dual b 1 (one V))) =
    dual b 2 (one V) := by
  rw [star_space_two_form b hb]
  simp [curryLeft_dual, curryLeft_dual_one]

/-- **`** = 1` in space**, on the basis of the forms of degree `1`. -/
theorem star_star_space_one_form (i : Fin 3) : hodgeStar o (l := 1) (k := 2) rfl
    (hodgeStar o (l := 2) (k := 1) rfl (dual b i (one V))) = dual b i (one V) := by
  fin_cases i
  · exact (congrArg _ (star_space_dx b hb)).trans (star_space_dy_dz b hb)
  · exact (congrArg _ (star_space_dy b hb)).trans (star_space_dz_dx b hb)
  · exact (congrArg _ (star_space_dz b hb)).trans (star_space_dx_dy b hb)

/-- `** = 1` in space, on the basis `bᵢ₊₁^* ∧ bᵢ₊₂^*` of the forms of degree `2`. -/
theorem star_star_space_two_form (i : Fin 3) : hodgeStar o (l := 2) (k := 1) rfl
    (hodgeStar o (l := 1) (k := 2) rfl (dual b (i + 1) (dual b (i + 2) (one V)))) =
      dual b (i + 1) (dual b (i + 2) (one V)) := by
  fin_cases i
  · exact (congrArg _ (star_space_dy_dz b hb)).trans (star_space_dx b hb)
  · exact (congrArg _ (star_space_dz_dx b hb)).trans (star_space_dy b hb)
  · exact (congrArg _ (star_space_dx_dy b hb)).trans (star_space_dz b hb)

/-- `**1 = 1` in space. -/
theorem star_star_space_one : hodgeStar o (l := 0) (k := 3) rfl
    (hodgeStar o (l := 3) (k := 0) rfl (one V)) = one V := by
  rw [star_space_one b hb, star_space_dx_dy_dz b hb]

/-- `** = 1` in space, on the volume form. -/
theorem star_star_space_dx_dy_dz : hodgeStar o (l := 3) (k := 0) rfl
    (hodgeStar o (l := 0) (k := 3) rfl (dual b 0 (dual b 1 (dual b 2 (one V))))) =
      dual b 0 (dual b 1 (dual b 2 (one V))) := by
  rw [star_space_dx_dy_dz b hb, star_space_one b hb]

end space

end FormExamples
