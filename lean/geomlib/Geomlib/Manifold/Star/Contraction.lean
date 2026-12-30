/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Geomlib.Forms.OneWedge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# The contraction of two alternating maps

Let `V` be a real inner product space of finite dimension. For `α` of degree `k` with values in `F`
and `τ` of degree `l + k` with real values, `formContract k α τ`, written `α ⌟ τ`, is the
alternating map of degree `l` that inserts an orthonormal basis into `α` and into the first `k`
places of `τ`: `(α ⌟ τ) w = (1 / k!) ∑ τ (b i₁, …, b iₖ, w) • α (b i₁, …, b iₖ)`.

The definition is by recursion on `k`. The degree `l + (k + 1)` is `(l + k) + 1` by definition, so
no change of the type is needed there. Elsewhere `degCast` changes the type of the degree.

## Main statements

* `formContract_succ`: the recursion, for every orthonormal basis.
* `formContract_apply`: the closed formula.
* `formContract_oneWedge`: `(ℓ ∧ α) ⌟ τ = α ⌟ ι_v τ`, where `v` represents `ℓ`.
* `formContract_curryLeft`: `α ⌟ ι_u τ = (-1)^k ι_u (α ⌟ τ)`.
* `formContract_oneWedge_right`: `β ⌟ (ℓ ∧ τ) = (-1)^k ℓ ∧ (β ⌟ τ) + (ι_v β) ⌟ τ`.
* `formContract_comp_linearIsometryEquiv`: isometries respect the contraction.
* `contDiff_formContract`: the contraction is a smooth function of `α` and `τ`.
-/

open Finset ContinuousAlternatingMap
open scoped Nat

/-! ### Change of the type of the degree -/

section degCast

section topological

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m m' : ℕ}

/-- An alternating map of degree `m`, regarded as an alternating map of degree `m' = m`. -/
def degCast (h : m = m') (τ : V [⋀^Fin m]→L[ℝ] F) : V [⋀^Fin m']→L[ℝ] F := h ▸ τ

@[simp]
theorem degCast_rfl (τ : V [⋀^Fin m]→L[ℝ] F) : degCast rfl τ = τ := rfl

theorem degCast_apply (h : m = m') (τ : V [⋀^Fin m]→L[ℝ] F) (v : Fin m' → V) :
    degCast h τ v = τ fun i => v (Fin.cast h i) := by
  subst h
  rfl

end topological

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m m' : ℕ}

@[simp]
theorem degCast_degCast {m'' : ℕ} (h : m = m') (h' : m' = m'') (τ : V [⋀^Fin m]→L[ℝ] F) :
    degCast h' (degCast h τ) = degCast (h.trans h') τ := by
  subst h h'
  rfl

theorem degCast_add (h : m = m') (τ τ' : V [⋀^Fin m]→L[ℝ] F) :
    degCast h (τ + τ') = degCast h τ + degCast h τ' := by
  subst h
  rfl

theorem degCast_sub (h : m = m') (τ τ' : V [⋀^Fin m]→L[ℝ] F) :
    degCast h (τ - τ') = degCast h τ - degCast h τ' := by
  subst h
  rfl

theorem degCast_smul (h : m = m') (c : ℝ) (τ : V [⋀^Fin m]→L[ℝ] F) :
    degCast h (c • τ) = c • degCast h τ := by
  subst h
  rfl

@[simp]
theorem degCast_zero (h : m = m') : degCast h (0 : V [⋀^Fin m]→L[ℝ] F) = 0 := by
  subst h
  rfl

theorem degCast_compContinuousLinearMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : m = m') (τ : V [⋀^Fin m]→L[ℝ] F) (L : W →L[ℝ] V) :
    degCast h (τ.compContinuousLinearMap L) = (degCast h τ).compContinuousLinearMap L := by
  subst h
  rfl

theorem contDiff_degCast (h : m = m') {r : WithTop ℕ∞} :
    ContDiff ℝ r (degCast h : (V [⋀^Fin m]→L[ℝ] F) → V [⋀^Fin m']→L[ℝ] F) := by
  subst h
  exact contDiff_id

theorem curryLeft_degCast (h : m + 1 = m' + 1) (τ : V [⋀^Fin (m + 1)]→L[ℝ] F) (u : V) :
    (degCast h τ).curryLeft u = degCast (Nat.succ_injective h) (τ.curryLeft u) := by
  obtain rfl : m = m' := Nat.succ_injective h
  rfl

theorem oneWedge_degCast (h : m = m') (ℓ : V →L[ℝ] ℝ) (τ : V [⋀^Fin m]→L[ℝ] F) :
    oneWedge ℓ (degCast h τ) = degCast (congrArg (· + 1) h) (oneWedge ℓ τ) := by
  subst h
  rfl

end degCast

/-! ### The contraction -/

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*} [Fintype ι] {l : ℕ}

section definition

variable [FiniteDimensional ℝ V]

/-- **The contraction `α ⌟ τ`** of `τ` with `α` in the first `k` places. The definition uses the
standard orthonormal basis; every orthonormal basis gives the same (`formContract_succ`). -/
noncomputable def formContract :
    ∀ k : ℕ, V [⋀^Fin k]→L[ℝ] F → V [⋀^Fin (l + k)]→L[ℝ] ℝ → V [⋀^Fin l]→L[ℝ] F
  | 0, α, τ => (ContinuousLinearMap.toSpanSingleton ℝ (α 0)).compContinuousAlternatingMap τ
  | k + 1, α, τ => ((k + 1 : ℝ)⁻¹) • ∑ i, formContract k
      (α.curryLeft (stdOrthonormalBasis ℝ V i)) (τ.curryLeft (stdOrthonormalBasis ℝ V i))

theorem formContract_zero_apply (α : V [⋀^Fin 0]→L[ℝ] F) (τ : V [⋀^Fin (l + 0)]→L[ℝ] ℝ)
    (w : Fin l → V) : formContract 0 α τ w = τ w • α 0 := rfl

theorem formContract_add : ∀ (k : ℕ) (α β : V [⋀^Fin k]→L[ℝ] F) (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ),
    formContract k (α + β) τ = formContract k α τ + formContract k β τ
  | 0, α, β, τ => by
    ext
    simp [formContract]
  | k + 1, α, β, τ => by simp [formContract, formContract_add k, sum_add_distrib]

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem formContract_smul {R : Type*} [Monoid R] [DistribMulAction R F] [ContinuousConstSMul R F]
    [SMulCommClass ℝ R F] : ∀ (k : ℕ) (c : R) (α : V [⋀^Fin k]→L[ℝ] F)
    (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ), formContract k (c • α) τ = c • formContract k α τ
  | 0, c, α, τ => by
    ext v
    simp only [formContract_zero_apply, _root_.smul_apply]
    exact smul_comm _ _ _
  | k + 1, c, α, τ => by
    have h : ∀ u, (c • α).curryLeft u = c • α.curryLeft u := fun u => rfl
    simp only [formContract, h, formContract_smul k, ← smul_sum]
    rw [smul_comm]

theorem formContract_add_right : ∀ (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F)
    (τ τ' : V [⋀^Fin (l + k)]→L[ℝ] ℝ),
    formContract k α (τ + τ') = formContract k α τ + formContract k α τ'
  | 0, α, τ, τ' => by
    ext
    simp [formContract, add_smul]
  | k + 1, α, τ, τ' => by simp [formContract, formContract_add_right k, sum_add_distrib]

theorem formContract_smul_right : ∀ (k : ℕ) (c : ℝ) (α : V [⋀^Fin k]→L[ℝ] F)
    (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ), formContract k α (c • τ) = c • formContract k α τ
  | 0, c, α, τ => by
    ext
    simp [formContract, smul_smul]
  | k + 1, c, α, τ => by
    simp only [formContract, curryLeft_smul, _root_.smul_apply, formContract_smul_right k,
      ← smul_sum]
    rw [smul_comm]

/-- The contraction as a bilinear map. -/
noncomputable def formContractₗ (l k : ℕ) : (V [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ]
    (V [⋀^Fin (l + k)]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin l]→L[ℝ] F :=
  LinearMap.mk₂ ℝ (formContract k) (formContract_add k) (formContract_smul k)
    (formContract_add_right k) fun c α τ => formContract_smul_right k c α τ

@[simp]
theorem formContractₗ_apply (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F) (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ) :
    formContractₗ l k α τ = formContract k α τ := rfl

/-- The contraction with a vector, as a linear map. -/
private noncomputable def curryₗ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (α : V [⋀^Fin (m + 1)]→L[ℝ] W) : V →ₗ[ℝ] V [⋀^Fin m]→L[ℝ] W :=
  (α.curryLeft : V →L[ℝ] V [⋀^Fin m]→L[ℝ] W).toLinearMap

/-- **The recursion for the contraction**, for every orthonormal basis. -/
theorem formContract_succ (b : OrthonormalBasis ι ℝ V) (k : ℕ) (α : V [⋀^Fin (k + 1)]→L[ℝ] F)
    (τ : V [⋀^Fin (l + (k + 1))]→L[ℝ] ℝ) : formContract (k + 1) α τ =
      ((k + 1 : ℝ)⁻¹) • ∑ i, formContract (l := l) k (α.curryLeft (b i))
        (ContinuousAlternatingMap.curryLeft (n := l + k) τ (b i)) :=
  congrArg (((k + 1 : ℝ)⁻¹) • ·) ((stdOrthonormalBasis ℝ V).sum_apply_apply_eq b
    ((formContractₗ l k).compl₁₂ (curryₗ α) (curryₗ (m := l + k) τ)))

/-- The same without a denominator. -/
theorem sum_formContract_curryLeft (b : OrthonormalBasis ι ℝ V) (k : ℕ)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] F) (τ : V [⋀^Fin (l + (k + 1))]→L[ℝ] ℝ) :
    ∑ i, formContract (l := l) k (α.curryLeft (b i))
      (ContinuousAlternatingMap.curryLeft (n := l + k) τ (b i)) =
        (k + 1 : ℝ) • formContract (k + 1) α τ := by
  rw [formContract_succ b, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

end definition

section rules

variable [FiniteDimensional ℝ V]

/-- The contraction vanishes if one of the two maps does. -/
@[simp]
theorem formContract_zero (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F) :
    formContract k α (0 : V [⋀^Fin (l + k)]→L[ℝ] ℝ) = 0 := map_zero (formContractₗ l k α)

theorem formContract_neg_right (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F) (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ) :
    formContract k α (-τ) = -formContract k α τ := map_neg (formContractₗ l k α) τ

theorem formContract_neg (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F) (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ) :
    formContract k (-α) τ = -formContract k α τ := by
  rw [← formContractₗ_apply, map_neg]
  rfl

theorem formContract_sub (k : ℕ) (α β : V [⋀^Fin k]→L[ℝ] F) (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ) :
    formContract k (α - β) τ = formContract k α τ - formContract k β τ := by
  rw [sub_eq_add_neg, formContract_add, formContract_neg, sub_eq_add_neg]

theorem formContract_sub_right (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F)
    (τ τ' : V [⋀^Fin (l + k)]→L[ℝ] ℝ) :
    formContract k α (τ - τ') = formContract k α τ - formContract k α τ' :=
  map_sub (formContractₗ l k α) τ τ'

omit [FiniteDimensional ℝ V] in
/-- `∑ ℓ (b i) • ι_{b i} τ = ι_v τ` for the vector `v` that represents `ℓ`. -/
private theorem sum_smul_curryLeft {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (b : OrthonormalBasis ι ℝ V) {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w)
    (τ : V [⋀^Fin (m + 1)]→L[ℝ] W) : ∑ i, ℓ (b i) • τ.curryLeft (b i) = τ.curryLeft v := by
  conv_rhs => rw [← b.sum_smul_eq_of_forall_inner hv]
  rw [_root_.map_sum]
  exact sum_congr rfl fun i _ => (map_smul τ.curryLeft _ _).symm

/-- **`(ℓ ∧ α) ⌟ τ = α ⌟ ι_v τ`**, where `v` represents `ℓ`. -/
theorem formContract_oneWedge {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w) :
    ∀ (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F) (τ : V [⋀^Fin (l + (k + 1))]→L[ℝ] ℝ),
      formContract (k + 1) (oneWedge ℓ α) τ =
        formContract (l := l) k α (ContinuousAlternatingMap.curryLeft (n := l + k) τ v)
  | 0, α, τ => by
    let b := stdOrthonormalBasis ℝ V
    rw [formContract_succ b, ← sum_smul_curryLeft b hv, ← formContractₗ_apply, _root_.map_sum]
    simp only [curryLeft_oneWedge_zero, formContract_smul, map_smul, formContractₗ_apply]
    simp
  | k + 1, α, τ => by
    let b := stdOrthonormalBasis ℝ V
    have h1 : ∀ i, formContract (l := l) (k + 1) ((oneWedge ℓ α).curryLeft (b i))
        (ContinuousAlternatingMap.curryLeft (n := l + (k + 1)) τ (b i)) =
        ℓ (b i) • formContract (l := l) (k + 1) α
          (ContinuousAlternatingMap.curryLeft (n := l + (k + 1)) τ (b i)) +
        formContract (l := l) k (α.curryLeft (b i)) (ContinuousAlternatingMap.curryLeft (n := l + k)
          (ContinuousAlternatingMap.curryLeft (n := l + (k + 1)) τ v) (b i)) := fun i => by
      rw [curryLeft_oneWedge, formContract_sub, formContract_smul,
        formContract_oneWedge hv k (α.curryLeft (b i)), sub_eq_add_neg, ← formContract_neg_right]
      congr 2
      exact (neg_eq_iff_eq_neg.2 (curryLeft_curryLeft_comm (n := l + k) τ (b i) v))
    rw [formContract_succ b]
    simp only [h1, sum_add_distrib, sum_formContract_curryLeft]
    have h2 : ∑ i, ℓ (b i) • formContract (l := l) (k + 1) α
        (ContinuousAlternatingMap.curryLeft (n := l + (k + 1)) τ (b i)) =
        formContract (l := l) (k + 1) α
          (ContinuousAlternatingMap.curryLeft (n := l + (k + 1)) τ v) := by
      rw [← sum_smul_curryLeft (m := l + (k + 1)) b hv τ, ← formContractₗ_apply, _root_.map_sum]
      simp only [map_smul, formContractₗ_apply]
    rw [h2]
    have h3 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    nth_rewrite 1 [← one_smul ℝ (formContract (k + 1) α _)]
    rw [← add_smul, smul_smul]
    push_cast
    rw [add_comm (1 : ℝ), inv_mul_cancel₀ h3, one_smul]

/-- **`α ⌟ ι_u τ = (-1)^k ι_u (α ⌟ τ)`** for `α` of degree `k`. -/
theorem formContract_curryLeft (u : V) : ∀ (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F)
    (τ : V [⋀^Fin (l + k + 1)]→L[ℝ] ℝ), formContract k α (τ.curryLeft u) =
      (-1 : ℝ) ^ k • (formContract (l := l + 1) k α (degCast (by omega) τ)).curryLeft u
  | 0, α, τ => by
    ext w
    simp only [pow_zero, one_smul]
    rfl
  | k + 1, α, τ => by
    let b := stdOrthonormalBasis ℝ V
    have h1 : ∀ i, formContract (l := l) k (α.curryLeft (b i))
        (ContinuousAlternatingMap.curryLeft (n := l + k) (τ.curryLeft u) (b i)) =
        -((-1 : ℝ) ^ k • (formContract (l := l + 1) k (α.curryLeft (b i))
          (ContinuousAlternatingMap.curryLeft (n := l + 1 + k)
            (degCast (by omega) τ) (b i))).curryLeft u) := fun i => by
      rw [curryLeft_curryLeft_comm (n := l + k), formContract_neg_right,
        formContract_curryLeft u k, curryLeft_degCast (m := l + k + 1) (m' := l + 1 + k)]
    rw [formContract_succ b, formContract_succ b (l := l + 1)]
    simp only [h1, sum_neg_distrib, ← smul_sum]
    ext w
    simp only [_root_.smul_apply, _root_.neg_apply, curryLeft_apply_apply, _root_.sum_apply]
    rw [pow_succ, smul_comm, mul_neg_one, neg_smul, smul_neg]

/-- The case `k = 0` of the next theorem. -/
theorem formContract_zero_oneWedge (ℓ : V →L[ℝ] ℝ) (β : V [⋀^Fin 0]→L[ℝ] F)
    (τ : V [⋀^Fin l]→L[ℝ] ℝ) :
    formContract (l := l + 1) 0 β (oneWedge ℓ τ) = oneWedge ℓ (formContract (l := l) 0 β τ) := by
  ext w
  simp only [formContract_zero_apply, oneWedge_apply, sum_smul]
  exact sum_congr rfl fun i _ => by rw [smul_assoc, smul_assoc]

/-- **`β ⌟ (ℓ ∧ τ) = (-1)^k ℓ ∧ (β ⌟ τ) + (ι_v β) ⌟ τ`** for `β` of degree `k`, where `v` represents
`ℓ`. Here `k` is written as `k + 1`; for degree `0` see `formContract_zero_oneWedge`. -/
theorem formContract_oneWedge_right {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w) :
    ∀ (k : ℕ) (β : V [⋀^Fin (k + 1)]→L[ℝ] F) (τ : V [⋀^Fin (l + 1 + k)]→L[ℝ] ℝ),
      formContract (l := l + 1) (k + 1) β (oneWedge ℓ τ) =
        (-1 : ℝ) ^ (k + 1) • oneWedge ℓ (formContract (l := l) (k + 1) β (degCast (by omega) τ)) +
          formContract (l := l + 1) k (β.curryLeft v) τ
  | 0, β, τ => by
    let b := stdOrthonormalBasis ℝ V
    have h1 : ∀ i, formContract (l := l + 1) 0 (β.curryLeft (b i))
        (ContinuousAlternatingMap.curryLeft (n := l + 1) (oneWedge ℓ τ) (b i)) =
        formContract (l := l + 1) 0 (ℓ (b i) • β.curryLeft (b i)) τ -
          oneWedge ℓ (formContract (l := l) 0 (β.curryLeft (b i))
            (ContinuousAlternatingMap.curryLeft (n := l) τ (b i))) := fun i => by
      rw [curryLeft_oneWedge (n := l) ℓ τ (b i), formContract_sub_right, formContract_smul_right,
        formContract_smul, formContract_zero_oneWedge]
    have h2 : ∑ i, formContract (l := l + 1) 0 (ℓ (b i) • β.curryLeft (b i)) τ =
        formContract (l := l + 1) 0 (β.curryLeft v) τ := by
      rw [← sum_smul_curryLeft b hv β]
      exact (LinearMap.congr_fun (_root_.map_sum (formContractₗ (F := F) (l + 1) 0) _ _) τ
        |>.trans (LinearMap.sum_apply _ _ _)).symm
    have h3 : ∑ i, oneWedge ℓ (formContract (l := l) 0 (β.curryLeft (b i))
        (ContinuousAlternatingMap.curryLeft (n := l) τ (b i))) =
        oneWedge ℓ (formContract (l := l) 1 β (degCast (by omega) τ)) := by
      have h := (_root_.map_sum (oneWedgeL V F l ℓ) (fun i => formContract (l := l) 0
        (β.curryLeft (b i)) (ContinuousAlternatingMap.curryLeft (n := l) τ (b i))) univ).symm
      refine h.trans (congrArg (oneWedge ℓ) ?_)
      rw [formContract_succ b (l := l)]
      simp
    rw [formContract_succ b]
    simp only [h1, sum_sub_distrib, h2, h3]
    simp only [CharP.cast_eq_zero, zero_add, inv_one, one_smul, pow_one, neg_smul]
    abel
  | k + 1, β, τ => by
    let b := stdOrthonormalBasis ℝ V
    have h1 : ∀ i, formContract (l := l + 1) (k + 1) (β.curryLeft (b i))
        (ContinuousAlternatingMap.curryLeft (n := l + 1 + (k + 1)) (oneWedge ℓ τ) (b i)) =
        formContract (l := l + 1) (k + 1) (ℓ (b i) • β.curryLeft (b i)) τ -
          (-1 : ℝ) ^ (k + 1) • oneWedge ℓ (formContract (l := l) (k + 1) (β.curryLeft (b i))
            (degCast (by omega) (ContinuousAlternatingMap.curryLeft (n := l + 1 + k) τ (b i)))) +
          formContract (l := l + 1) k ((β.curryLeft v).curryLeft (b i))
            (ContinuousAlternatingMap.curryLeft (n := l + 1 + k) τ (b i)) := fun i => by
      rw [curryLeft_oneWedge (n := l + 1 + k) ℓ τ (b i), formContract_sub_right,
        formContract_smul_right, formContract_smul, formContract_oneWedge_right hv k,
        curryLeft_curryLeft_comm β (b i) v, formContract_neg]
      abel
    have h2 : ∑ i, formContract (l := l + 1) (k + 1) (ℓ (b i) • β.curryLeft (b i)) τ =
        formContract (l := l + 1) (k + 1) (β.curryLeft v) τ := by
      rw [← sum_smul_curryLeft b hv β]
      exact (LinearMap.congr_fun (_root_.map_sum (formContractₗ (F := F) (l + 1) (k + 1)) _ _) τ
        |>.trans (LinearMap.sum_apply _ _ _)).symm
    have h3 : ∑ i, oneWedge ℓ (formContract (l := l) (k + 1) (β.curryLeft (b i))
        (degCast (by omega) (ContinuousAlternatingMap.curryLeft (n := l + 1 + k) τ (b i)))) =
        ((k + 1 : ℕ) + 1 : ℝ) • oneWedge ℓ
          (formContract (l := l) (k + 1 + 1) β (degCast (by omega) τ)) := by
      have h := (_root_.map_sum (oneWedgeL V F l ℓ) (fun i => formContract (l := l) (k + 1)
        (β.curryLeft (b i)) (degCast (by omega)
          (ContinuousAlternatingMap.curryLeft (n := l + 1 + k) τ (b i)))) univ).symm
      refine h.trans ?_
      rw [← oneWedge_smul, ← sum_formContract_curryLeft b]
      refine congrArg (oneWedge ℓ) (sum_congr rfl fun i _ => ?_)
      rw [curryLeft_degCast (m := l + 1 + k) (m' := l + (k + 1))]
    rw [formContract_succ b]
    simp only [h1, sum_add_distrib, sum_sub_distrib, h2, ← smul_sum, h3,
      sum_formContract_curryLeft]
    have h4 : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [inv_smul_eq_iff₀ h4]
    push_cast
    rw [pow_succ (-1 : ℝ) (k + 1)]
    module

/-- **The contraction in closed form**: `(α ⌟ τ) w = (1 / k!) ∑ τ (b i₁, …, b iₖ, w) • α (b i₁, …)`,
the sum over all tuples. -/
theorem formContract_apply (b : OrthonormalBasis ι ℝ V) : ∀ (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] F)
    (τ : V [⋀^Fin (l + k)]→L[ℝ] ℝ) (w : Fin l → V), formContract k α τ w =
      ((k ! : ℝ)⁻¹) • ∑ i : Fin k → ι,
        τ (Fin.append (b ∘ i) w ∘ Fin.cast (add_comm l k)) • α (b ∘ i)
  | 0, α, τ, w => by
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, univ_unique, sum_singleton,
      formContract_zero_apply]
    congr 2
    · funext j
      rw [Fin.append_left_nil _ _ rfl]
      rfl
    · exact Subsingleton.elim _ _
  | k + 1, α, τ, w => by
    rw [formContract_succ b, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, _root_.smul_apply, _root_.sum_apply]
    push_cast
    congr 1
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [formContract_apply b k]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have h1 : b ∘ (Fin.consEquiv fun _ => ι) (i, j) = Matrix.vecCons (b i) (b ∘ j) := by
      funext m
      refine Fin.cases rfl (fun m => rfl) m
    rw [h1]
    congr 1
    refine congrArg τ ?_
    have h2 := Fin.append_cons (b i) (b ∘ j) w
    funext m
    refine Eq.trans ?_ (congrFun h2 (Fin.cast (add_comm l (k + 1)) m)).symm
    refine Fin.cases rfl (fun m => rfl) m

/-- **The contraction is a smooth function of both arguments.** -/
theorem contDiff_formContract {r : WithTop ℕ∞} : ∀ k : ℕ, ContDiff ℝ r
    fun p : (V [⋀^Fin k]→L[ℝ] F) × (V [⋀^Fin (l + k)]→L[ℝ] ℝ) => formContract (l := l) k p.1 p.2
  | 0 => by
    have h1 : ContDiff ℝ r fun p : (V [⋀^Fin 0]→L[ℝ] F) × (V [⋀^Fin (l + 0)]→L[ℝ] ℝ) =>
        ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (p.1 0) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).contDiff.comp
        ((ContinuousAlternatingMap.apply ℝ V F (0 : Fin 0 → V)).contDiff.comp contDiff_fst)
    exact ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ V ℝ F (Fin l)).contDiff.comp
      h1).clm_apply contDiff_snd
  | k + 1 => by
    have h1 : ∀ i, ContDiff ℝ r fun p : (V [⋀^Fin (k + 1)]→L[ℝ] F) ×
        (V [⋀^Fin (l + (k + 1))]→L[ℝ] ℝ) => formContract (l := l) k
          (p.1.curryLeft (stdOrthonormalBasis ℝ V i)) (ContinuousAlternatingMap.curryLeft
            (n := l + k) p.2 (stdOrthonormalBasis ℝ V i)) := fun i =>
      (contDiff_formContract k).comp
        (((((curryLeftLI (𝕜 := ℝ) (E := V) (F := F)).toContinuousLinearMap).contDiff.comp
          contDiff_fst).clm_apply contDiff_const).prodMk
        (((curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ) (n := l + k)).toContinuousLinearMap.contDiff.comp
          contDiff_snd).clm_apply contDiff_const))
    exact (ContDiff.sum fun i _ => h1 i).const_smul _

end rules

section isometry

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W]

/-- **Isometries respect the contraction.** -/
theorem formContract_comp_linearIsometryEquiv (L : V ≃ₗᵢ[ℝ] W) :
    ∀ (k : ℕ) (α : W [⋀^Fin k]→L[ℝ] F) (τ : W [⋀^Fin (l + k)]→L[ℝ] ℝ),
      formContract k (α.compContinuousLinearMap (L : V →L[ℝ] W))
          (τ.compContinuousLinearMap (L : V →L[ℝ] W)) =
        (formContract k α τ).compContinuousLinearMap (L : V →L[ℝ] W)
  | 0, α, τ => by
    ext w
    simp only [formContract_zero_apply, compContinuousLinearMap_apply]
    congr 2
    exact Subsingleton.elim _ _
  | k + 1, α, τ => by
    let b := stdOrthonormalBasis ℝ V
    rw [formContract_succ b, formContract_succ (b.map L)]
    ext w
    simp only [_root_.smul_apply, _root_.sum_apply, compContinuousLinearMap_apply,
      OrthonormalBasis.map_apply]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [curryLeft_compContinuousLinearMap, curryLeft_compContinuousLinearMap (n := l + k) τ,
      formContract_comp_linearIsometryEquiv L k]
    rfl

end isometry
