/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Sl2Weights
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Trace

/-!
# The number of irreducible summands of a unitary representation of `sl₂`

Let `V` be a finite-dimensional inner product space over `ℝ` or `ℂ` with operators `h`, `e`, `f`
that satisfy the relations of `sl₂`, and let `f` be the adjoint of `e`. The Casimir operator
`C = h² + 2 (e f + f e)` is symmetric and commutes with `h`, `e`, `f`; on an irreducible summand of
dimension `n + 1` it is `n (n + 2)`, so `1 + C = (n + 1)²`. The kernel of `e` contains one line of
each irreducible summand. So

`dim ker e = tr (1 + C) ^ (-1/2)`.

We prove this without the decomposition into irreducible summands. The commutator of `e` and
`X = 2 m⁻¹ f (m + 1 - h)⁻¹`, where `m = (1 + C) ^ (1/2)`, is the difference of the projection to
`ker e` and of `m⁻¹`, and the trace of a commutator is `0`.

## Main definitions

* `Sl2Relations.casimir h e f`: the operator `h² + 2 (e f + f e)`.

## Main statements

* `Sl2Relations.casimir_eq`: `C = h² + 2 h + 4 f e`.
* `Sl2Relations.exists_basis_eigenvector`: there is a basis of joint eigenvectors of `h` and `C`.
* `Sl2Relations.finrank_ker_e_eq_sum`: `dim ker e = ∑ i, 1 / √(1 + c i)` for every basis of
  eigenvectors of `C` with the eigenvalues `c i`.
* `Sl2Relations.finrank_ker_h_le`: the space of weight `0` has at most the dimension of `ker e`.
-/

open Module Finset
open scoped InnerProductSpace

namespace Sl2Relations

/-! ### The Casimir operator -/

section Ring

variable {A : Type*} [Ring A] {h e f : A}

/-- The Casimir operator `h² + 2 (e f + f e)`. -/
def casimir (h e f : A) : A := h * h + 2 • (e * f + f * e)

theorem casimir_eq (H : Sl2Relations h e f) : casimir h e f = h * h + 2 • h + 4 • (f * e) := by
  rw [casimir, sub_eq_iff_eq_add.1 H.e_mul_f]
  abel

theorem casimir_eq' (H : Sl2Relations h e f) : casimir h e f = h * h - 2 • h + 4 • (e * f) := by
  rw [casimir, ← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 H.e_mul_f)]
  abel

theorem commute_casimir_h (H : Sl2Relations h e f) : Commute (casimir h e f) h := by
  have h1 : h * (f * e) = (f * e) * h := by
    have h2 : h * f = f * h - 2 • f := by rw [sub_eq_iff_eq_add'.1 H.h_mul_f]; abel
    have h3 : h * e = e * h + 2 • e := by rw [sub_eq_iff_eq_add'.1 H.h_mul_e]
    rw [← mul_assoc, h2, sub_mul, mul_assoc, h3, mul_add, mul_assoc, smul_mul_assoc, mul_smul_comm]
    abel
  rw [H.casimir_eq, Commute, SemiconjBy]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, mul_assoc]

theorem commute_casimir_e (H : Sl2Relations h e f) : Commute (casimir h e f) e := by
  have h1 : h * e = e * h + 2 • e := by rw [sub_eq_iff_eq_add'.1 H.h_mul_e]
  have h2 : h * h * e = e * (h * h) + 4 • (e * h) + 4 • e := by
    rw [mul_assoc, h1, mul_add, ← mul_assoc, h1, mul_smul_comm, h1, add_mul, mul_assoc,
      smul_mul_assoc]
    abel
  calc casimir h e f * e = h * h * e - 2 • (h * e) + 4 • (e * f * e) := by
        rw [H.casimir_eq', add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]
    _ = e * (h * h) + 2 • (e * h) + 4 • (e * f * e) := by
        rw [h2, h1]
        abel
    _ = e * casimir h e f := by
        rw [H.casimir_eq, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_assoc e f e]

end Ring

/-! ### Functions of an operator with a basis of eigenvectors -/

section Basis

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two linear maps agree at `x` if they agree at the vectors of a basis that occur in `x`. -/
theorem _root_.Module.Basis.apply_eq_of_forall_repr {W : Type*} [AddCommGroup W] [Module K W]
    (b : Basis ι K V) {A B : V →ₗ[K] W} {x : V} (h : ∀ i, b.repr x i ≠ 0 → A (b i) = B (b i)) :
    A x = B x := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, map_finsuppSum,
    map_finsuppSum]
  refine Finsupp.sum_congr fun i hi => ?_
  rw [map_smul, map_smul, h i (Finsupp.mem_support_iff.1 hi)]

/-- The coordinates of an eigenvector in a basis of eigenvectors: only the vectors of the basis with
the same eigenvalue occur. -/
theorem _root_.Module.Basis.eq_of_repr_ne_zero (b : Basis ι K V) {T : End K V} {t : ι → K}
    (hT : ∀ i, T (b i) = t i • b i) {x : V} {s : K} (hx : T x = s • x) {i : ι}
    (hi : b.repr x i ≠ 0) : t i = s := by
  have h : b.repr (T x) i = t i * b.repr x i := by
    have h1 : (b.coord i) ∘ₗ T = t i • b.coord i := b.ext fun j => by
      simp only [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, Basis.coord_apply,
        Basis.repr_self, smul_eq_mul]
      rcases eq_or_ne j i with rfl | hij
      · rfl
      · rw [Finsupp.single_eq_of_ne' hij, mul_zero, mul_zero]
    exact LinearMap.congr_fun h1 x
  rw [hx, map_smul, _root_.smul_apply, smul_eq_mul] at h
  exact (mul_right_cancel₀ hi h).symm

/-- If `T` has a basis of eigenvectors and `A` is the operator `a(T)`, defined by its values on this
basis, then `A x = a(s) x` for every eigenvector `x` of `T`. -/
theorem _root_.Module.Basis.apply_eq_smul_of_eigenvector (b : Basis ι K V) {T A : End K V}
    {t : ι → K} (hT : ∀ i, T (b i) = t i • b i) {a : K → K} (hA : ∀ i, A (b i) = a (t i) • b i)
    {x : V} {s : K} (hx : T x = s • x) : A x = a s • x :=
  b.apply_eq_of_forall_repr (B := a s • LinearMap.id) fun i hi => by
    rw [hA, b.eq_of_repr_ne_zero hT hx hi, LinearMap.smul_apply, LinearMap.id_apply]

/-- The trace of an operator with a basis of eigenvectors. -/
theorem _root_.Module.Basis.trace_eq_sum_eigenvalues [Fintype ι] (b : Basis ι K V) {T : End K V}
    {t : ι → K} (hT : ∀ i, T (b i) = t i • b i) : LinearMap.trace K V T = ∑ i, t i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hT, map_smul, _root_.smul_apply,
    Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The dimension of the kernel of an operator with a basis of eigenvectors is the number of the
eigenvalues `0`. -/
theorem _root_.Module.Basis.finrank_ker_eq_card [Fintype ι] (b : Basis ι K V) {T : End K V}
    {t : ι → K} (hT : ∀ i, T (b i) = t i • b i) [DecidablePred fun i => t i = 0] :
    finrank K (LinearMap.ker T) = #{i | t i = 0} := by
  have h : LinearMap.ker T = Submodule.span K (Set.range fun i : {i // t i = 0} => b i) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [Set.range_comp', Subtype.range_coe_subtype, b.mem_span_image]
      intro i hi
      exact b.eq_of_repr_ne_zero hT (s := 0) (by rw [zero_smul]; exact hx)
        (Finsupp.mem_support_iff.1 hi)
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hT, i.2, zero_smul]
  rw [h, ← Fintype.card_subtype]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

end Basis

/-! ### Unitary representations -/

section Unitary

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {h e f : End 𝕜 V}

theorem inner_f_left (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜) (x y : V) :
    ⟪f x, y⟫_𝕜 = ⟪x, e y⟫_𝕜 := by
  rw [← inner_conj_symm, ← hef, inner_conj_symm]

/-- If `f` is the adjoint of `e`, then `h` is symmetric. -/
theorem isSymmetric_h (H : Sl2Relations h e f) (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜) :
    h.IsSymmetric := fun x y => by
  rw [← H.e_mul_f, LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right]
  simp only [mul_apply_eq_comp, hef, inner_f_left hef]

theorem isSymmetric_casimir (H : Sl2Relations h e f) (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜) :
    (casimir h e f).IsSymmetric := fun x y => by
  have hh := H.isSymmetric_h hef
  simp only [casimir, LinearMap.add_apply, mul_apply_eq_comp, inner_add_left, inner_add_right,
    two_smul, hef, inner_f_left hef, hh _ _]

/-- On an eigenvector of `h` and `C` the operator `4 f e` is the number `(1 + c) - (w + 1)²`. -/
theorem f_e_apply (H : Sl2Relations h e f) {v : V} {w c : ℝ} (hw : h v = (w : 𝕜) • v)
    (hc : casimir h e f v = (c : 𝕜) • v) :
    f (e v) = ((((1 + c) - (w + 1) ^ 2) / 4 : ℝ) : 𝕜) • v := by
  rw [H.casimir_eq] at hc
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hw, map_smul] at hc
  have h4 : (4 : 𝕜) • f (e v) = (c : 𝕜) • v - (w : 𝕜) • (w : 𝕜) • v - (2 : 𝕜) • (w : 𝕜) • v := by
    rw [← hc]
    module
  rw [← one_smul 𝕜 (f (e v)), show (1 : 𝕜) = 4⁻¹ * 4 by norm_num, mul_smul, h4]
  push_cast
  module

/-- On an eigenvector of `h` and `C` the operator `4 e f` is the number `(1 + c) - (w - 1)²`. -/
theorem e_f_apply (H : Sl2Relations h e f) {v : V} {w c : ℝ} (hw : h v = (w : 𝕜) • v)
    (hc : casimir h e f v = (c : 𝕜) • v) :
    e (f v) = ((((1 + c) - (w - 1) ^ 2) / 4 : ℝ) : 𝕜) • v := by
  have h1 : e (f v) = f (e v) + h v := by
    rw [← H.e_mul_f]
    simp
  rw [h1, H.f_e_apply hw hc, hw]
  push_cast
  module

/-- For an eigenvector of `h` and `C` with the eigenvalues `w` and `m² - 1`, `m = √(1 + c)`: the
number `c` is not negative, and `1 - m ≤ w ≤ m - 1`. -/
theorem le_of_eigenvector (H : Sl2Relations h e f) (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜) {v : V}
    (hv : v ≠ 0) {w c : ℝ} (hw : h v = (w : 𝕜) • v) (hc : casimir h e f v = (c : 𝕜) • v) :
    0 ≤ c ∧ 1 - √(1 + c) ≤ w ∧ w ≤ √(1 + c) - 1 := by
  have hv' : 0 < ‖v‖ ^ 2 := by positivity
  have h1 : ((1 + c) - (w + 1) ^ 2) / 4 * ‖v‖ ^ 2 = ‖e v‖ ^ 2 := by
    have h : ⟪e v, e v⟫_𝕜 = _ := (hef v (e v)).trans (by rw [H.f_e_apply hw hc])
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h.symm
  have h2 : ((1 + c) - (w - 1) ^ 2) / 4 * ‖v‖ ^ 2 = ‖f v‖ ^ 2 := by
    have h : ⟪f v, f v⟫_𝕜 = _ := (inner_f_left hef v (f v)).trans (by rw [H.e_f_apply hw hc])
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h.symm
  have h3 : 0 ≤ ((1 + c) - (w + 1) ^ 2) / 4 :=
    nonneg_of_mul_nonneg_left (h1 ▸ by positivity) hv'
  have h4 : 0 ≤ ((1 + c) - (w - 1) ^ 2) / 4 :=
    nonneg_of_mul_nonneg_left (h2 ▸ by positivity) hv'
  have hc0 : 0 ≤ c := by nlinarith [sq_nonneg w]
  have h5 : |w + 1| ≤ √(1 + c) := Real.abs_le_sqrt (by nlinarith)
  have h6 : |w - 1| ≤ √(1 + c) := Real.abs_le_sqrt (by nlinarith)
  exact ⟨hc0, by linarith [neg_abs_le (w - 1)], by linarith [le_abs_self (w + 1)]⟩

/-- There is a basis of joint eigenvectors of `h` and of the Casimir operator. -/
theorem exists_basis_eigenvector [FiniteDimensional 𝕜 V] (H : Sl2Relations h e f)
    (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜) :
    ∃ (n : ℕ) (b : Basis (Fin n) 𝕜 V) (w c : Fin n → ℝ), ∀ i,
      h (b i) = (w i : 𝕜) • b i ∧ casimir h e f (b i) = (c i : 𝕜) • b i := by
  classical
  have hint := LinearMap.IsSymmetric.directSum_isInternal_of_commute (H.isSymmetric_casimir hef)
    (H.isSymmetric_h hef) H.commute_casimir_h
  let b := hint.collectedBasis fun i => finBasis 𝕜 _
  have hreal {T : End 𝕜 V} (hT : T.IsSymmetric) {v : V} (hv : v ≠ 0) {μ : 𝕜}
      (h : T v = μ • v) : T v = ((RCLike.re μ : ℝ) : 𝕜) • v := by
    rw [RCLike.conj_eq_iff_re.1 (hT.conj_eigenvalue_eq_self
      (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 h, hv⟩)), h]
  have := FiniteDimensional.fintypeBasisIndex b
  refine ⟨_, b.reindex (Fintype.equivFin _), fun i => RCLike.re ((Fintype.equivFin _).symm i).1.1,
    fun i => RCLike.re ((Fintype.equivFin _).symm i).1.2, fun i => ?_⟩
  have hm := hint.collectedBasis_mem (fun i => finBasis 𝕜 _) ((Fintype.equivFin _).symm i)
  rw [b.reindex_apply]
  exact ⟨hreal (H.isSymmetric_h hef) (b.ne_zero _) (End.mem_eigenspace_iff.1 hm.2),
    hreal (H.isSymmetric_casimir hef) (b.ne_zero _) (End.mem_eigenspace_iff.1 hm.1)⟩

variable {ι : Type*} [Fintype ι]

/-- The trace of the commutator of `e` and an operator `f g(h, C)` is `0`: the sum over a basis of
joint eigenvectors of `h` and `C`, with the eigenvalues `w` and `c`. -/
theorem sum_commutator_eq_zero (H : Sl2Relations h e f) (b : Basis ι 𝕜 V) {w c : ι → ℝ}
    (hb : ∀ i, h (b i) = (w i : 𝕜) • b i ∧ casimir h e f (b i) = (c i : 𝕜) • b i)
    (g : ℝ → ℝ → ℝ) :
    ∑ i, (g (w i) (c i) * (((1 + c i) - (w i - 1) ^ 2) / 4) -
      g (w i + 2) (c i) * (((1 + c i) - (w i + 1) ^ 2) / 4)) = 0 := by
  let X : End 𝕜 V := b.constr 𝕜 fun i => (g (w i) (c i) : 𝕜) • f (b i)
  have hX (x : V) (w' c' : ℝ) (h1 : h x = (w' : 𝕜) • x) (h2 : casimir h e f x = (c' : 𝕜) • x) :
      X x = (g w' c' : 𝕜) • f x := by
    refine b.apply_eq_of_forall_repr (B := (g w' c' : 𝕜) • f) fun i hi => ?_
    have e1 : w i = w' :=
      RCLike.ofReal_injective (K := 𝕜) (b.eq_of_repr_ne_zero (fun i => (hb i).1) h1 hi)
    have e2 : c i = c' :=
      RCLike.ofReal_injective (K := 𝕜) (b.eq_of_repr_ne_zero (fun i => (hb i).2) h2 hi)
    rw [b.constr_basis, e1, e2, LinearMap.smul_apply]
  have h3 (i : ι) : (e * X - X * e) (b i) = ((g (w i) (c i) * (((1 + c i) - (w i - 1) ^ 2) / 4) -
      g (w i + 2) (c i) * (((1 + c i) - (w i + 1) ^ 2) / 4) : ℝ) : 𝕜) • b i := by
    obtain ⟨h1, h2⟩ := hb i
    have h4 : h (e (b i)) = ((w i + 2 : ℝ) : 𝕜) • e (b i) := by
      have := LinearMap.congr_fun H.h_mul_e (b i)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, h1, map_smul, LinearMap.smul_apply] at this
      rw [sub_eq_iff_eq_add.1 this]
      push_cast
      module
    have h5 : casimir h e f (e (b i)) = (c i : 𝕜) • e (b i) := by
      have := LinearMap.congr_fun H.commute_casimir_e.eq (b i)
      rwa [mul_apply_eq_comp, mul_apply_eq_comp, h2, map_smul] at this
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hX _ _ _ h1 h2,
      hX _ _ _ h4 h5, map_smul, H.e_f_apply h1 h2, H.f_e_apply h1 h2]
    push_cast
    module
  have h6 := b.trace_eq_sum_eigenvalues h3
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, ← RCLike.ofReal_sum] at h6
  exact_mod_cast h6.symm

/-- The kernels of `e` and of `f e` are equal, since `f` is the adjoint of `e`. -/
theorem ker_e_eq (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜) :
    LinearMap.ker e = LinearMap.ker (f * e) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rw [LinearMap.mem_ker, mul_apply_eq_comp, LinearMap.mem_ker.1 hx, map_zero]
  · rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := 𝕜), hef]
    rw [LinearMap.mem_ker, mul_apply_eq_comp] at hx
    rw [hx, inner_zero_right]

open scoped Classical in
/-- The dimension of the kernel of `e` is the number of the highest weights. -/
theorem finrank_ker_e_eq_card (H : Sl2Relations h e f) (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜)
    (b : Basis ι 𝕜 V) {w c : ι → ℝ}
    (hb : ∀ i, h (b i) = (w i : 𝕜) • b i ∧ casimir h e f (b i) = (c i : 𝕜) • b i) :
    (finrank 𝕜 (LinearMap.ker e) : ℝ) = ∑ i, if w i = √(1 + c i) - 1 then 1 else 0 := by
  rw [ker_e_eq hef, b.finrank_ker_eq_card (fun i => H.f_e_apply (hb i).1 (hb i).2),
    ← sum_boole]
  refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  obtain ⟨h0, h1, h2⟩ := H.le_of_eigenvector hef (b.ne_zero i) (hb i).1 (hb i).2
  have h3 := Real.sq_sqrt (show 0 ≤ 1 + c i by linarith)
  have h4 : 1 ≤ √(1 + c i) := Real.one_le_sqrt.2 (by linarith)
  rw [RCLike.ofReal_eq_zero]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]
    nlinarith

/-- **The number of irreducible summands as a trace.** Let `b` be a basis of eigenvectors of the
Casimir operator `C` with the eigenvalues `c i`. Then `dim ker e = ∑ i, 1 / √(1 + c i)`. -/
theorem finrank_ker_e_eq_sum (H : Sl2Relations h e f) (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜)
    (b : Basis ι 𝕜 V) {c : ι → ℝ} (hb : ∀ i, casimir h e f (b i) = (c i : 𝕜) • b i) :
    (finrank 𝕜 (LinearMap.ker e) : ℝ) = ∑ i, 1 / √(1 + c i) := by
  classical
  have := b.finiteDimensional_of_finite
  obtain ⟨n, b', w, c', hb'⟩ := H.exists_basis_eigenvector hef
  have h1 : ∑ i, 1 / √(1 + c i) = ∑ i, 1 / √(1 + c' i) := by
    let A : End 𝕜 V := b.constr 𝕜 fun i => ((1 / √(1 + c i) : ℝ) : 𝕜) • b i
    have hA (i : ι) : A (b i) = ((1 / √(1 + c i) : ℝ) : 𝕜) • b i := b.constr_basis _ _ _
    have hA' (i : Fin n) : A (b' i) = ((1 / √(1 + c' i) : ℝ) : 𝕜) • b' i := by
      have := b.apply_eq_smul_of_eigenvector hb (A := A)
        (a := fun z => ((1 / √(1 + RCLike.re z) : ℝ) : 𝕜))
        (fun i => by rw [hA, RCLike.ofReal_re]) (hb' i).2
      rwa [RCLike.ofReal_re] at this
    have h2 := (b.trace_eq_sum_eigenvalues hA).symm.trans (b'.trace_eq_sum_eigenvalues hA')
    rw [← RCLike.ofReal_sum, ← RCLike.ofReal_sum] at h2
    exact_mod_cast h2
  rw [h1, H.finrank_ker_e_eq_card hef b' hb', ← sub_eq_zero, ← sum_sub_distrib]
  refine (sum_congr rfl fun i _ => ?_).trans
    (H.sum_commutator_eq_zero b' hb' fun w c => 2 / (√(1 + c) * (√(1 + c) + 1 - w)))
  obtain ⟨h0, h2, h3⟩ := H.le_of_eigenvector hef (b'.ne_zero i) (hb' i).1 (hb' i).2
  have h4 := Real.sq_sqrt (show 0 ≤ 1 + c' i by linarith)
  have h5 : 1 ≤ √(1 + c' i) := Real.one_le_sqrt.2 (by linarith)
  set m := √(1 + c' i)
  rw [← h4]
  split_ifs with h6
  · rw [h6]
    have : m + 1 - (m - 1) ≠ 0 := by norm_num
    field_simp
    ring
  · have h7 : m + 1 - w i ≠ 0 := by linarith
    have h8 : m + 1 - (w i + 2) ≠ 0 := fun h => h6 (by linarith)
    field_simp
    ring

/-- The space of the vectors of weight `0` has at most the dimension of the kernel of `e`: every
irreducible summand has at most one line of weight `0`. -/
theorem finrank_ker_h_le [FiniteDimensional 𝕜 V] (H : Sl2Relations h e f)
    (hef : ∀ x y, ⟪e x, y⟫_𝕜 = ⟪x, f y⟫_𝕜) :
    finrank 𝕜 (LinearMap.ker h) ≤ finrank 𝕜 (LinearMap.ker e) := by
  classical
  obtain ⟨n, b, w, c, hb⟩ := H.exists_basis_eigenvector hef
  have h1 : (finrank 𝕜 (LinearMap.ker h) : ℝ) = ∑ i, if w i = 0 then 1 else 0 := by
    rw [b.finrank_ker_eq_card fun i => (hb i).1, ← sum_boole]
    exact sum_congr rfl fun i _ => if_congr RCLike.ofReal_eq_zero rfl rfl
  rw [← Nat.cast_le (α := ℝ), h1, H.finrank_ker_e_eq_card hef b hb, ← sub_nonneg,
    ← sum_sub_distrib]
  refine (H.sum_commutator_eq_zero b hb fun w c =>
    if 0 < w then 4 / ((1 + c) - (w - 1) ^ 2) else 0).ge.trans (sum_le_sum fun i _ => ?_)
  obtain ⟨h0, h2, h3⟩ := H.le_of_eigenvector hef (b.ne_zero i) (hb i).1 (hb i).2
  have h4 := Real.sq_sqrt (show 0 ≤ 1 + c i by linarith)
  have h5 : 1 ≤ √(1 + c i) := Real.one_le_sqrt.2 (by linarith)
  set m := √(1 + c i)
  have h9 : w i + 2 - 1 = w i + 1 := by ring
  rw [← h4, h9]
  have key (x : ℝ) (hx : x ≠ 0) : 4 / x * (x / 4) = 1 := by field_simp
  have hw (hw : 0 < w i) : m ^ 2 - (w i - 1) ^ 2 ≠ 0 := by
    have : 0 < (m - w i + 1) * (m + w i - 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  rcases eq_or_ne (w i) (m - 1) with h6 | h6
  · have h7 : m ^ 2 - (w i + 1) ^ 2 = 0 := by rw [h6]; ring
    rw [h7, zero_div, mul_zero, sub_zero, ite_eq_left h6]
    split_ifs with h8 h10 h10
    · exact absurd h10 h8.ne'
    · rw [key _ (hw h8), sub_zero]
    · simp
    · simp
  · have h7 : m ^ 2 - (w i + 1) ^ 2 ≠ 0 := by
      have : 0 < (m - w i - 1) * (m + w i + 1) :=
        mul_pos (by have := lt_of_le_of_ne h3 h6; linarith) (by linarith)
      nlinarith
    rw [ite_eq_right h6]
    split_ifs with h8 h10 h11 h11 h10 h11 h11
    all_goals first
      | (exfalso; linarith)
      | (rw [key _ h7, key _ (hw h8)]; norm_num)
      | (rw [key _ h7]; norm_num)
      | norm_num

end Unitary

/-! ### Examples -/

section examples

/-- The matrices `h`, `e`, `f` of the representation of dimension `2`. -/
private theorem sl2Relations_two : Sl2Relations (Matrix.toEuclideanLin !![(1 : ℂ), 0; 0, -1])
    (Matrix.toEuclideanLin !![(0 : ℂ), 1; 0, 0]) (Matrix.toEuclideanLin !![(0 : ℂ), 0; 1, 0]) := by
  have hm (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix.toEuclideanLin M * Matrix.toEuclideanLin N = Matrix.toEuclideanLin (M * N) := by
    ext x : 1
    simp [Matrix.toLpLin_apply]
  constructor <;> simp only [hm, ← map_sub, ← map_nsmul, ← map_neg] <;> congr 1 <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> norm_num

private theorem inner_e_two (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪Matrix.toEuclideanLin !![(0 : ℂ), 1; 0, 0] x, y⟫_ℂ =
      ⟪x, Matrix.toEuclideanLin !![(0 : ℂ), 0; 1, 0] y⟫_ℂ := by
  simp [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.vecHead, Matrix.vecTail, mul_comm]

/-- The representation of dimension `2`: `C = 3`, and `dim ker e = 1/2 + 1/2`. -/
example : finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin !![(0 : ℂ), 1; 0, 0])) = 1 := by
  have hC (i : Fin 2) : casimir (Matrix.toEuclideanLin !![(1 : ℂ), 0; 0, -1])
      (Matrix.toEuclideanLin !![(0 : ℂ), 1; 0, 0]) (Matrix.toEuclideanLin !![(0 : ℂ), 0; 1, 0])
      ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis i) =
        (((fun _ => 3 : Fin 2 → ℝ) i : ℝ) : ℂ) •
          (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis i := by
    rw [sl2Relations_two.casimir_eq]
    ext j
    fin_cases i <;> fin_cases j <;> simp [Matrix.toLpLin_apply] <;> norm_num
  have h := sl2Relations_two.finrank_ker_e_eq_sum inner_e_two _ hC
  have h4 : √(1 + 3) = 2 := by rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num]; simp
  rw [Fin.sum_univ_two] at h
  change _ = 1 / √(1 + 3) + 1 / √(1 + 3) at h
  rw [h4] at h
  exact Nat.cast_injective (R := ℝ) (h.trans (by norm_num))

/-- The representation of dimension `2` has only the weights `1` and `-1`: the left side is `0`, the
right side is `1`. -/
example : finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin !![(1 : ℂ), 0; 0, -1])) ≤
    finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin !![(0 : ℂ), 1; 0, 0])) :=
  sl2Relations_two.finrank_ker_h_le inner_e_two

end examples

end Sl2Relations
