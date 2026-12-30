/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Diagonal
import Geomlib.Operators.FormSpectrum

/-!
# Examples of semibounded forms

Let `b` be a Hilbert basis of `H`.

* `SemiboundedForm.diagForm`: the form `∑ l i |x i|²` with real numbers `l i ≥ c`, on all `x` for
  which the series converges. It is closed, and its operator is the diagonal operator with the
  entries `l i` (`SemiboundedForm.operator_diagForm`).
* `SemiboundedForm.not_isClosable_coordSum`, `SemiboundedForm.not_isRestriction_coordSum`: the form
  `|x 0 + x 1 + …|²` on the finite linear combinations of the vectors of the basis is not negative,
  but it is not closable, and has no closed extension.
-/

open Filter Topology
open scoped LinearPMap InnerProductSpace

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

namespace SemiboundedForm

/-! ### Diagonal forms -/

/-- **The diagonal form** `∑ l i |x i|²` in the Hilbert basis `b`, for real numbers `l i ≥ c`. -/
noncomputable def diagForm (b : HilbertBasis ι 𝕜 H) (l : ι → ℝ) (c : ℝ) : SemiboundedForm 𝕜 H :=
  (ofLinearPMap (LinearPMap.diagOp b fun i => ((√(l i - c) : ℝ) : 𝕜))).shift c

variable {b : HilbertBasis ι 𝕜 H} {l : ι → ℝ} {c : ℝ}

private theorem norm_sqrt_mul_sq (hl : ∀ i, c ≤ l i) (i : ι) (z : 𝕜) :
    ‖((√(l i - c) : ℝ) : 𝕜) * z‖ ^ 2 = l i * ‖z‖ ^ 2 - c * ‖z‖ ^ 2 := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (sub_nonneg.2 (hl i)), sub_mul]

theorem mem_domain_diagForm_iff (hl : ∀ i, c ≤ l i) {x : H} :
    x ∈ (diagForm b l c).domain ↔ Summable fun i => l i * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
  have h1 := (b.hasSum_norm_inner_sq x).summable.mul_left c
  have h2 (i : ι) : ‖((√(l i - c) : ℝ) : 𝕜)‖ ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2 =
      l i * ‖⟪b i, x⟫_𝕜‖ ^ 2 - c * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, norm_sqrt_mul_sq hl]
  change x ∈ (LinearPMap.diagOp b fun i => ((√(l i - c) : ℝ) : 𝕜)).domain ↔ _
  rw [LinearPMap.mem_domain_diagOp_iff]
  simp only [h2]
  exact ⟨fun h => (h.add h1).congr fun i => sub_add_cancel _ _, fun h => h.sub h1⟩

omit [CompleteSpace H] in
/-- The value of the diagonal form is the sum of the series. -/
theorem hasSum_quad_diagForm (hl : ∀ i, c ≤ l i) (x : (diagForm b l c).domain) :
    HasSum (fun i => l i * ‖⟪b i, (x : H)⟫_𝕜‖ ^ 2) ((diagForm b l c).quad x) := by
  let T := LinearPMap.diagOp b fun i => ((√(l i - c) : ℝ) : 𝕜)
  have h1 : (diagForm b l c).quad x = ‖T x‖ ^ 2 + c * ‖(x : H)‖ ^ 2 :=
    (quad_shift (q := ofLinearPMap T) c x).trans
      (congrArg (· + _) (quad_ofLinearPMap (T := T) x))
  rw [h1]
  refine ((b.hasSum_norm_inner_sq (T x)).add
    ((b.hasSum_norm_inner_sq (x : H)).mul_left c)).congr_fun fun i => ?_
  have h2 : ⟪b i, T x⟫_𝕜 = _ := LinearPMap.inner_diagOp_apply i x
  rw [h2, norm_sqrt_mul_sq hl, sub_add_cancel]

theorem isClosed_diagForm : (diagForm b l c).IsClosed :=
  (isClosed_ofLinearPMap_iff.2 LinearPMap.isClosed_diagOp).shift c

omit [CompleteSpace H] in
theorem dense_domain_diagForm : Dense ((diagForm b l c).domain : Set H) :=
  LinearPMap.dense_domain_diagOp

/-- **The operator of the diagonal form is the diagonal operator.** -/
theorem operator_diagForm (hl : ∀ i, c ≤ l i) :
    (diagForm b l c).operator = LinearPMap.diagOp b fun i => ((l i : ℝ) : 𝕜) := by
  have hd := LinearPMap.dense_domain_diagOp (b := b) (a := fun i => ((√(l i - c) : ℝ) : 𝕜))
  rw [diagForm, operator_shift
    (q := ofLinearPMap (LinearPMap.diagOp b fun i => ((√(l i - c) : ℝ) : 𝕜))) hd,
    operator_ofLinearPMap hd,
    LinearPMap.adjointCompSelf_diagOp]
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun z => ?_)
  rw [LinearPMap.mem_graph_vadd_iff, LinearPMap.mem_graph_diagOp_iff,
    LinearPMap.mem_graph_diagOp_iff]
  refine forall_congr' fun i => ?_
  have h1 : (‖((√(l i - c) : ℝ) : 𝕜)‖ ^ 2 : ℝ) = l i - c := by
    rw [RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (sub_nonneg.2 (hl i))]
  change ⟪b i, z.2 - (c : 𝕜) • z.1⟫_𝕜 = _ ↔ _
  rw [h1, inner_sub_right, inner_smul_right, RCLike.ofReal_sub, sub_mul, sub_left_inj]

/-- The domain of a diagonal form is complete with the norm of the form. -/
example {d : ℝ} (hd : (diagForm b l c).IsShift d) : CompleteSpace (FormSpace hd) :=
  (isClosed_iff_completeSpace hd).1 isClosed_diagForm

/-- The sum of two diagonal forms is closed. -/
example (l' : ι → ℝ) (c' : ℝ) : (diagForm b l c + diagForm b l' c').IsClosed :=
  isClosed_diagForm.add isClosed_diagForm

/-- Diagonal forms with entries which can be estimated by each other are closed at the same time. -/
example {l' : ι → ℝ} {a d : ℝ} (hl : ∀ i, c ≤ l i) (hl' : ∀ i, c ≤ l' i)
    (h1 : ∀ i, l i ≤ a * l' i + d) (h2 : ∀ i, l' i ≤ a * l i + d)
    (hdom : (diagForm b l' c).domain = (diagForm b l c).domain) : (diagForm b l' c).IsClosed := by
  have key {l l' : ι → ℝ} (hl : ∀ i, c ≤ l i) (hl' : ∀ i, c ≤ l' i)
      (h : ∀ i, l' i ≤ a * l i + d) (x : (diagForm b l' c).domain) (y : (diagForm b l c).domain)
      (hxy : (x : H) = y) :
      (diagForm b l' c).quad x ≤ a * (diagForm b l c).quad y + d * ‖(x : H)‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) (hasSum_quad_diagForm hl' x)
      (((hasSum_quad_diagForm hl y).mul_left a).add ((b.hasSum_norm_inner_sq (x : H)).mul_left d))
    rw [← hxy, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  refine (isClosed_diagForm (b := b) (l := l) (c := c)).of_le hdom (key hl hl' h2) fun x y hxy => ?_
  rw [hxy]
  exact key hl' hl h1 y x hxy.symm

/-- If the entries tend to infinity, then a sequence with bounded values of the form has a
convergent subsequence. -/
example (hl : ∀ i, c ≤ l i) (h : Tendsto l cofinite atTop) (u : ℕ → (diagForm b l c).domain) (C : ℝ)
    (h1 : ∀ n, ‖(u n : H)‖ ≤ C) (h2 : ∀ n, (diagForm b l c).quad (u n) ≤ C) :
    ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 w) := by
  refine (isClosed_diagForm.hasCompactEmbedding_operator_iff_seq dense_domain_diagForm).1 ?_ u C h1
    h2
  rw [operator_diagForm hl, LinearPMap.hasCompactEmbedding_diagOp_iff]
  refine (tendsto_abs_atTop_atTop.comp h).congr fun i => ?_
  rw [Function.comp_apply, RCLike.norm_ofReal]

/-- The form `⟪A x, y⟫` of the diagonal operator `A` has the closure `∑ l i |x i|²`. -/
example (hl : ∀ i, c ≤ l i) :
    ((isClosed_diagForm (b := b) (l := l) (c := c)).isSemibounded_operator
      dense_domain_diagForm).form.closure = diagForm b l c ∧
        (diagForm b l c).operator = LinearPMap.diagOp b fun i => ((l i : ℝ) : 𝕜) :=
  ⟨isClosed_diagForm.closure_form_operator dense_domain_diagForm, operator_diagForm hl⟩

/-! ### A form which is not closable -/

omit [CompleteSpace H] in
variable (b) in
/-- The sum of the coordinates, on the finite linear combinations of the vectors of the basis. -/
noncomputable def coordSum : H →ₗ.[𝕜] 𝕜 where
  domain := Submodule.span 𝕜 (Set.range b)
  toFun := (Module.Basis.span b.orthonormal.linearIndependent).constr ℕ fun _ => 1

omit [CompleteSpace H] in
theorem coordSum_basis (i : ι) (hi : b i ∈ Submodule.span 𝕜 (Set.range b)) :
    (coordSum b).toFun ⟨b i, hi⟩ = 1 := by
  have h1 : Module.Basis.span b.orthonormal.linearIndependent i = ⟨b i, hi⟩ :=
    Module.Basis.span_apply _ _
  have h2 := (Module.Basis.span b.orthonormal.linearIndependent).constr_basis ℕ
    (fun _ => (1 : 𝕜)) i
  rwa [h1] at h2

omit [CompleteSpace H] in
/-- **The form `|x 0 + x 1 + …|²` is not closable.** The vectors `(b 0 + … + b (n - 1)) / n` tend to
zero, and the form has the value `1` on each of them. -/
theorem not_isClosable_coordSum (b : HilbertBasis ℕ 𝕜 H) :
    ¬ (ofLinearPMap (coordSum b)).IsClosable := by
  intro h
  have hb (i : ℕ) : b i ∈ Submodule.span 𝕜 (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
  let u (n : ℕ) : (coordSum b).domain :=
    ((n + 1 : ℕ) : 𝕜)⁻¹ • ∑ i ∈ Finset.range (n + 1), ⟨b i, hb i⟩
  have hn (n : ℕ) : ((n + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have h1 (n : ℕ) : coordSum b (u n) = 1 := by
    have h2 : (coordSum b).toFun (∑ i ∈ Finset.range (n + 1), ⟨b i, hb i⟩) = (n + 1 : ℕ) := by
      rw [map_sum, Finset.sum_congr rfl fun i _ => coordSum_basis i (hb i)]
      simp
    rw [LinearPMap.map_smul]
    exact (congrArg (_ • ·) h2).trans (inv_mul_cancel₀ (hn n))
  have h2 (n : ℕ) : ‖(u n : H)‖ ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have h3 : ‖∑ i ∈ Finset.range (n + 1), b i‖ ^ 2 = ((n + 1 : ℕ) : ℝ) := by
      have h4 := b.orthonormal.inner_sum (fun _ => 1) (fun _ => 1) (Finset.range (n + 1))
      simp only [one_smul, map_one, mul_one, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at h4
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), h4, RCLike.natCast_re]
    have h5 : (u n : H) = ((n + 1 : ℕ) : 𝕜)⁻¹ • ∑ i ∈ Finset.range (n + 1), b i := by
      simp [u]
    rw [h5, norm_smul, mul_pow, h3, norm_inv, RCLike.norm_natCast]
    field_simp
  have h3 : Tendsto (fun n => (u n : H)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h4 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
    have h5 := (Real.continuous_sqrt.tendsto _).comp h4
    rw [Real.sqrt_zero] at h5
    refine h5.congr fun n => ?_
    rw [Function.comp_apply, ← h2, Real.sqrt_sq (norm_nonneg _)]
  have h4 := h u h3 (tendsto_const_nhds.congr fun m => ?_)
  · refine zero_ne_one (tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun n => ?_))
    rw [quad_ofLinearPMap, h1, norm_one, one_pow]
  · refine Eq.symm ((quad_ofLinearPMap (T := coordSum b) (u m.1 - u m.2)).trans ?_)
    rw [LinearPMap.map_sub, h1, h1, sub_self, norm_zero, zero_pow two_ne_zero]

omit [CompleteSpace H] in
/-- The form `|x 0 + x 1 + …|²` has no closed extension. -/
theorem not_isRestriction_coordSum (b : HilbertBasis ℕ 𝕜 H)
    {p : SemiboundedForm 𝕜 H} (hp : p.IsClosed) : ¬ (ofLinearPMap (coordSum b)).IsRestriction p :=
  fun h => not_isClosable_coordSum b (isClosable_iff_exists_isClosed.2 ⟨p, hp, h⟩)

end SemiboundedForm
