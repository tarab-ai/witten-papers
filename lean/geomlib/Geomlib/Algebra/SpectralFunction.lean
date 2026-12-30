/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordRep
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Functions of a symmetric map

Let `E` be a Euclidean space with an orthonormal basis `b`. For real numbers `r i` the map
`OrthonormalBasis.diag b r` multiplies `b i` by `r i`. If `C` is the map with the numbers `c i`,
and `r i` depends on `c i` only, then the map with the numbers `r i` is a function of `C`: it
commutes with every map that commutes with `C`.

As an application, a bilinear `∑ e, θ(e) θ(B e)` in a representation of a Clifford algebra is
bounded by `½ tr P`, where `P` is a symmetric map `≥ 0` with `‖B v‖ ≤ ‖P v‖`, for instance `|B|`.

## Main statements

* `OrthonormalBasis.diag_apply_self`, `diag_comp_diag`, `adjoint_diag`, `trace_diag`,
  `inner_diag_self`: the rules of calculation.
* `OrthonormalBasis.eq_diag`: a map with the eigenvectors `b i` is `diag b c`.
* `OrthonormalBasis.diag_commute`: functions of `C` commute with what commutes with `C`.
* `IsCliffordRep.norm_cliffordBilin_apply_le_trace`: the bound of the bilinear.
-/

open Finset
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace OrthonormalBasis

variable (b : OrthonormalBasis ι ℝ E) (r s : ι → ℝ)

/-- The map that multiplies the vector `b i` of the orthonormal basis `b` by the number `r i`. -/
noncomputable def diag : E →L[ℝ] E := ∑ i, r i • (innerSL ℝ (b i)).smulRight (b i)

theorem diag_apply (v : E) : b.diag r v = ∑ i, (r i * ⟪b i, v⟫_ℝ) • b i := by
  simp [diag, _root_.sum_apply, mul_smul]

@[simp]
theorem diag_apply_self (i : ι) : b.diag r (b i) = r i • b i := by
  classical
  rw [diag_apply, sum_eq_single i (fun j _ hj => by rw [b.inner_eq_zero hj, mul_zero, zero_smul])
    (by simp), real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]

variable {b r s}

/-- Two maps are equal if they agree on the orthonormal basis. -/
theorem clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : E →L[ℝ] F}
    (h : ∀ i, A (b i) = B (b i)) : A = B :=
  ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => by simpa using h i)

theorem eq_diag {A : E →L[ℝ] E} {c : ι → ℝ} (h : ∀ i, A (b i) = c i • b i) : A = b.diag c :=
  b.clm_ext fun i => by rw [h, diag_apply_self]

theorem diag_comp_diag : b.diag r ∘L b.diag s = b.diag fun i => r i * s i :=
  eq_diag fun i => by
    rw [ContinuousLinearMap.comp_apply, diag_apply_self, map_smul, diag_apply_self, smul_smul,
      mul_comm]

theorem diag_one : b.diag (fun _ => 1) = ContinuousLinearMap.id ℝ E :=
  (eq_diag fun i => by rw [one_smul, ContinuousLinearMap.id_apply]).symm

theorem diag_add : b.diag (fun i => r i + s i) = b.diag r + b.diag s :=
  (eq_diag fun i => by
    rw [_root_.add_apply, diag_apply_self, diag_apply_self, add_smul]).symm

theorem diag_const_mul (c : ℝ) : b.diag (fun i => c * r i) = c • b.diag r :=
  (eq_diag fun i => by rw [_root_.smul_apply, diag_apply_self, smul_smul]).symm

theorem inner_diag_left (v w : E) : ⟪b.diag r v, w⟫_ℝ = ⟪v, b.diag r w⟫_ℝ := by
  rw [diag_apply, diag_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm (b i) v]
  ring

theorem adjoint_diag [FiniteDimensional ℝ E] : adjoint (b.diag r) = b.diag r :=
  ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_diag_left]

theorem inner_diag_self (v : E) : ⟪b.diag r v, v⟫_ℝ = ∑ i, r i * ⟪b i, v⟫_ℝ ^ 2 := by
  rw [diag_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, conj_trivial]
  ring

theorem trace_diag : LinearMap.trace ℝ E (b.diag r).toLinearMap = ∑ i, r i := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, diag_apply_self, inner_smul_right, real_inner_self_eq_norm_sq,
    b.norm_eq_one, one_pow, mul_one]

/-- If `r i` is a function of `c i`, then `diag b r` commutes with every map `A` that commutes with
`diag b c`. -/
theorem diag_commute {c : ι → ℝ} (f : ℝ → ℝ) {A : E →L[ℝ] E}
    (h : A ∘L b.diag c = b.diag c ∘L A) :
    A ∘L (b.diag fun i => f (c i)) = (b.diag fun i => f (c i)) ∘L A := by
  refine b.clm_ext fun i => InnerProductSpace.ext_inner_left_basis b.toBasis fun j => ?_
  rw [b.coe_toBasis]
  have h1 := congrArg (fun B : E →L[ℝ] E => ⟪b j, B (b i)⟫_ℝ) h
  simp only [ContinuousLinearMap.comp_apply, diag_apply_self, map_smul, inner_smul_right,
    ← inner_diag_left, inner_smul_left, conj_trivial] at h1 ⊢
  rcases eq_or_ne (c i) (c j) with h2 | h2
  · rw [h2]
  · have h3 : (c i - c j) * ⟪b j, A (b i)⟫_ℝ = 0 := by linear_combination h1
    rw [(mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2), mul_zero, mul_zero]

end OrthonormalBasis

/-! ### The bound of a bilinear by a trace -/

/-- `‖∑ e, θ(e) θ(B e) x‖ ≤ ½ (tr P) ‖x‖` for a symmetric map `P ≥ 0` with `‖B v‖ ≤ ‖P v‖`. -/
theorem IsCliffordRep.norm_cliffordBilin_apply_le_trace {Θ S : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {θ : Θ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {B P : Θ →L[ℝ] Θ} (hP : adjoint P = P)
    (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ) (hB : ∀ v, ‖B v‖ ≤ ‖P v‖) (x : S) :
    ‖cliffordBilin θ B x‖ ≤ LinearMap.trace ℝ Θ P.toLinearMap / 2 * ‖x‖ := by
  have hs : P.toLinearMap.IsSymmetric := fun v w => by
    change ⟪P v, w⟫_ℝ = ⟪v, P w⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right, hP]
  let b := hs.eigenvectorBasis rfl
  have hb (i) : P (b i) = hs.eigenvalues rfl i • b i := hs.apply_eigenvectorBasis rfl i
  refine (hθ.norm_cliffordBilin_apply_le B b x).trans ?_
  rw [OrthonormalBasis.eq_diag hb, b.trace_diag]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_)
    zero_le_two) (norm_nonneg _)
  have h1 := h0 (b i)
  rw [hb, inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one, conj_trivial, one_pow,
    mul_one] at h1
  refine (hB _).trans ?_
  rw [hb, norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_nonneg h1]

/-! ### Examples -/

/-- The square root of a positive diagonal map, as a function of this map. -/
example (b : OrthonormalBasis ι ℝ E) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (b.diag fun i => √(c i)) ∘L (b.diag fun i => √(c i)) = b.diag c := by
  rw [OrthonormalBasis.diag_comp_diag]
  exact congrArg b.diag (funext fun i => Real.mul_self_sqrt (hc i))

/-- For an isometry `B` the bilinear is bounded by half of the dimension. -/
example {Θ S : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    {B : Θ →L[ℝ] Θ} (hB : ∀ v, ‖B v‖ = ‖v‖) (x : S) :
    ‖cliffordBilin θ B x‖ ≤ Module.finrank ℝ Θ / 2 * ‖x‖ := by
  have h := hθ.norm_cliffordBilin_apply_le_trace (P := ContinuousLinearMap.id ℝ Θ)
    ContinuousLinearMap.adjoint_id (fun v => real_inner_self_nonneg) (fun v => (hB v).le) x
  rwa [show (ContinuousLinearMap.id ℝ Θ).toLinearMap = LinearMap.id from rfl,
    LinearMap.trace_id] at h
