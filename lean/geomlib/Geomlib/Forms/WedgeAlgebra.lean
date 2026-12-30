/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Bidegree
import Geomlib.Forms.Wedge
import Geomlib.Manifold.Riemannian.FormInner

/-!
# The algebra of alternating maps: associativity, commutativity, norms

For the product `wedge η u` of `Geomlib.Forms.Wedge`, of degree `n + p` for `η` of degree `p` and
`u` of degree `n`.

## Main results

* `ContinuousAlternatingMap.wedge_assoc`: `(a ∧ b) ∧ c = a ∧ (b ∧ c)`.
* `ContinuousAlternatingMap.wedge_comm`: `η ∧ u = (-1) ^ (p n) u ∧ η` for scalar forms.
* `ContinuousAlternatingMap.wedge_wedge_wedge_comm`: `(a ∧ g) ∧ (b ∧ g') = ± ((a ∧ b) ∧ g) ∧ g'`.
* `ContinuousAlternatingMap.oneWedge_wedge`, `ContinuousAlternatingMap.wedge_oneWedge`: the
  products with a linear form.
* `ContinuousAlternatingMap.norm_wedge_le`: `‖η ∧ u‖ ≤ (n + p choose p) ‖η‖ ‖u‖` for the operator
  norms.
* `ContinuousAlternatingMap.formNorm_wedge_le`: `|η ∧ u| ≤ C |η| |u|` for the Euclidean norms, where
  `C = wedgeConst d n p` depends only on the degrees and the dimension.
* `ContinuousAlternatingMap.wedge_clm_comp`: the product with a map of the values.
-/

open ContinuousLinearMap
open scoped Nat

namespace ContinuousAlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m n p : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### The change of the degree -/

theorem curryLeft_castDegree {a b : ℕ} (h : a + 1 = b + 1) (ω : E [⋀^Fin (a + 1)]→L[ℝ] F) (v : E) :
    (castDegree h ω).curryLeft v = castDegree (Nat.succ_injective h) (ω.curryLeft v) := by
  obtain rfl : a = b := Nat.succ_injective h
  rfl

theorem castDegree_smul {R : Type*} [Monoid R] [DistribMulAction R F] [ContinuousConstSMul R F]
    [SMulCommClass ℝ R F] {a b : ℕ} (h : a = b) (c : R) (ω : E [⋀^Fin a]→L[ℝ] F) :
    castDegree h (c • ω) = c • castDegree h ω := by
  subst h
  rfl

theorem castDegree_wedge {a b : ℕ} (h : a = b) (η : E [⋀^Fin a]→L[ℝ] 𝕜)
    (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge (castDegree h η) u = castDegree (congrArg (n + ·) h) (wedge η u) := by
  subst h
  rfl

theorem wedge_castDegree {a b : ℕ} (h : a = b) (η : E [⋀^Fin p]→L[ℝ] 𝕜)
    (u : E [⋀^Fin a]→L[ℝ] F) :
    wedge η (castDegree h u) = castDegree (congrArg (· + p) h) (wedge η u) := by
  subst h
  rfl

/-- Real scalars in the first factor. -/
theorem smul_wedge_real (c : ℝ) (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge (c • η) u = c • wedge η u := map_smul₂ (wedgeL E F n 𝕜 p) _ _ _

/-- Real scalars in the second factor. -/
theorem wedge_smul_real (c : ℝ) (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge η (c • u) = c • wedge η u := map_smul (wedgeL E F n 𝕜 p η) _ _

/-! ### Associativity -/

/-- **The wedge product is associative**: `(a ∧ b) ∧ c = a ∧ (b ∧ c)`. -/
theorem wedge_assoc : ∀ {p : ℕ} (a : E [⋀^Fin p]→L[ℝ] 𝕜) (b : E [⋀^Fin n]→L[ℝ] 𝕜)
    (c : E [⋀^Fin m]→L[ℝ] F),
    wedge (wedge a b) c = castDegree (add_assoc m n p) (wedge a (wedge b c))
  | 0, a, b, c => by
    rw [wedge_zero_left a b, wedge_zero_left a (wedge b c)]
    exact smul_wedge _ b c
  | p + 1, a, b, c => by
    have h1 : wedgeRight (wedgeRight a.curryLeft b) c =
        (castDegree (add_assoc m n p)).toContinuousLinearMap ∘L
          wedgeRight a.curryLeft (wedge b c) := by
      ext1 v
      exact wedge_assoc (a.curryLeft v) b c
    have h2 := alternatizeUncurryFin_wedge (wedgeRight a.curryLeft b) c
    rw [h1, alternatizeUncurryFin_castDegree] at h2
    have h3 : wedge (wedge a b) c = (p + 1 : ℝ)⁻¹ •
        wedge (alternatizeUncurryFin (wedgeRight a.curryLeft b)) c := smul_wedge_real _ _ c
    have h4 := castDegree_smul (add_assoc m n (p + 1)) (p + 1 : ℝ)⁻¹
      (alternatizeUncurryFin (wedgeRight a.curryLeft (wedge b c)))
    exact h3.trans ((congrArg _ h2).trans h4.symm)

/-! ### Linear forms -/

/-- `(ℓ ∧ η) ∧ u = ℓ ∧ (η ∧ u)` for a real linear form `ℓ`. -/
theorem oneWedge_wedge (ℓ : E →L[ℝ] ℝ) (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge (oneWedge ℓ η) u = oneWedge ℓ (wedge η u) := by
  rw [oneWedge_eq_alternatizeUncurryFin, oneWedge_eq_alternatizeUncurryFin]
  refine (alternatizeUncurryFin_wedge _ u).trans (congrArg _ (ContinuousLinearMap.ext fun v => ?_))
  exact smul_wedge_real (ℓ v) η u

/-- `η ∧ (ℓ ∧ u) = (-1) ^ p ℓ ∧ (η ∧ u)` for a real linear form `ℓ` and `η` of degree `p`. -/
theorem wedge_oneWedge (ℓ : E →L[ℝ] ℝ) (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge η (oneWedge ℓ u) =
      (-1 : ℝ) ^ p • castDegree (by lia) (oneWedge ℓ (wedge η u)) := by
  rw [oneWedge_eq_alternatizeUncurryFin, oneWedge_eq_alternatizeUncurryFin]
  refine (wedge_alternatizeUncurryFin η _).trans (congrArg (fun T => (-1 : ℝ) ^ p •
    castDegree _ (alternatizeUncurryFin T)) (ContinuousLinearMap.ext fun v => ?_))
  exact wedge_smul_real (ℓ v) η u

/-! ### Commutativity -/

/-- The step of the induction for `wedge_comm`. -/
private theorem wedge_comm_succ {n p : ℕ} (η : E [⋀^Fin (p + 1)]→L[ℝ] 𝕜)
    (u : E [⋀^Fin (n + 1)]→L[ℝ] 𝕜)
    (h1 : ∀ v, wedge (η.curryLeft v) u =
      (-1 : ℝ) ^ (p * (n + 1)) • castDegree (add_comm p (n + 1)) (wedge u (η.curryLeft v)))
    (h2 : ∀ v, wedge η (u.curryLeft v) =
      (-1 : ℝ) ^ ((p + 1) * n) • castDegree (add_comm (p + 1) n) (wedge (u.curryLeft v) η)) :
    wedge η u =
      (-1 : ℝ) ^ ((p + 1) * (n + 1)) • castDegree (add_comm (p + 1) (n + 1)) (wedge u η) := by
  refine ext_curryLeft (n := n + 1 + p) fun v => ?_
  have h0 : ∀ (ω : E [⋀^Fin (p + 1 + n + 1)]→L[ℝ] 𝕜) (h : p + 1 + n + 1 = n + 1 + p + 1),
      (castDegree h ω).curryLeft v = castDegree (Nat.succ_injective h) (ω.curryLeft v) :=
    fun ω h => curryLeft_castDegree h ω v
  let w : E [⋀^Fin (p + 1 + (n + 1))]→L[ℝ] 𝕜 := wedge u η
  have h3 := h0 w (add_comm (p + 1) (n + 1))
  refine (curryLeft_wedge η u v).trans ?_
  refine Eq.trans ?_ (congrArg ((-1 : ℝ) ^ ((p + 1) * (n + 1)) • ·) h3).symm
  have h4 := curryLeft_wedge u η v
  have h5 := congrArg (castDegree (F := 𝕜) (E := E) (show p + 1 + n = n + 1 + p by lia)) h4
  rw [map_add, castDegree_smul, castDegree_castDegree] at h5
  have h6 : (-1 : ℝ) ^ (p * (n + 1)) = (-1) ^ ((p + 1) * (n + 1)) * (-1) ^ (n + 1) := by
    rw [← pow_add]
    exact neg_one_pow_congr (by grind)
  have h7 : (-1 : ℝ) ^ (p + 1) * (-1) ^ ((p + 1) * n) = (-1) ^ ((p + 1) * (n + 1)) := by
    rw [← pow_add]
    exact neg_one_pow_congr (by grind)
  rw [h5, h1, h2, castDegree_smul, castDegree_castDegree, smul_smul, h7, smul_add, smul_smul, ← h6]
  exact add_comm _ _

/-- **The wedge product is commutative in the graded sense**: `η ∧ u = (-1) ^ (p n) u ∧ η` for
scalar forms of degrees `p` and `n`. -/
theorem wedge_comm : ∀ {n p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] 𝕜),
    wedge η u = (-1 : ℝ) ^ (p * n) • castDegree (add_comm p n) (wedge u η)
  | n, 0, η, u => by
    ext v
    rw [zero_mul, pow_zero, one_smul, wedge_zero_left, castDegree_apply, wedge_zero_right_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  | 0, p + 1, η, u => by
    ext v
    rw [mul_zero, pow_zero, one_smul, wedge_zero_left, wedge_zero_right_apply, castDegree_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  | n + 1, p + 1, η, u =>
    wedge_comm_succ η u (fun v => wedge_comm (η.curryLeft v) u) fun v =>
      wedge_comm η (u.curryLeft v)
termination_by n p => p + n

/-- **`(a ∧ g) ∧ (b ∧ g') = (-1)^(deg g deg b) ((a ∧ b) ∧ g) ∧ g'`.** -/
theorem wedge_wedge_wedge_comm {q l : ℕ} (a : E [⋀^Fin p]→L[ℝ] 𝕜) (g : E [⋀^Fin q]→L[ℝ] 𝕜)
    (b : E [⋀^Fin l]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge (wedge a g) (wedge b u) = (-1 : ℝ) ^ (q * l) •
      castDegree (by lia) (wedge (wedge (wedge a b) g) u) := by
  have h1 : wedge g (wedge b u) = (-1 : ℝ) ^ (q * l) •
      castDegree (by lia) (wedge b (wedge g u)) := by
    have h2 : wedge g (wedge b u) = castDegree (add_assoc n l q).symm (wedge (wedge g b) u) := by
      rw [wedge_assoc, castDegree_castDegree]
      rfl
    rw [h2, wedge_comm g b, smul_wedge_real, castDegree_smul, castDegree_wedge, wedge_assoc,
      castDegree_castDegree, castDegree_castDegree]
  rw [wedge_assoc a g, h1, wedge_smul_real, castDegree_smul, wedge_castDegree, wedge_assoc,
    wedge_assoc a b]
  simp only [castDegree_castDegree]

/-! ### Maps of the values -/

/-- The product of `η` with values in `𝕜` and `T ∘ u`, for a map `T` that is linear over `𝕜`. -/
theorem wedge_clm_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    [SMulCommClass ℝ 𝕜 F'] [IsScalarTower ℝ 𝕜 F'] (T : F →L[ℝ] F')
    (hT : ∀ (c : 𝕜) x, T (c • x) = c • T x) : ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜)
      (u : E [⋀^Fin n]→L[ℝ] F),
      wedge η (T.compContinuousAlternatingMap u) = T.compContinuousAlternatingMap (wedge η u)
  | 0, η, u => by
    rw [wedge_zero_left, wedge_zero_left]
    ext v
    exact (hT _ _).symm
  | p + 1, η, u => by
    ext v
    rw [wedge_succ_apply]
    refine Eq.trans ?_ (congrArg T (wedge_succ_apply η u v)).symm
    rw [_root_.map_smul, _root_.map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [wedge_clm_comp T hT, map_zsmul]
    rfl

/-- The product and a ring homomorphism of the values, for example the complex conjugation. -/
theorem wedge_ringHom_comp (T : 𝕜 →L[ℝ] 𝕜) (hT : ∀ x y, T (x * y) = T x * T y) :
    ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] 𝕜),
      wedge (T.compContinuousAlternatingMap η) (T.compContinuousAlternatingMap u) =
        T.compContinuousAlternatingMap (wedge η u)
  | 0, η, u => by
    rw [wedge_zero_left, wedge_zero_left]
    ext v
    exact (hT _ _).symm
  | p + 1, η, u => by
    ext v
    rw [wedge_succ_apply]
    refine Eq.trans ?_ (congrArg T (wedge_succ_apply η u v)).symm
    rw [_root_.map_smul, _root_.map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul]
    exact congrArg _ (DFunLike.congr_fun (wedge_ringHom_comp T hT (η.curryLeft (v i)) u) _)

/-! ### Norms -/

/-- **The operator norm of the product** is at most the binomial coefficient times the product of
the norms. -/
theorem norm_wedge_le : ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F),
    ‖wedge η u‖ ≤ (n + p).choose p * ‖η‖ * ‖u‖
  | 0, η, u => by
    rw [wedge_zero_left, norm_smul, Nat.choose_zero_right, Nat.cast_one, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using η.le_opNorm ![]
  | p + 1, η, u => by
    have h1 : ‖wedgeRight η.curryLeft u‖ ≤ (n + p).choose p * ‖η‖ * ‖u‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      refine (norm_wedge_le (η.curryLeft v) u).trans ?_
      have h2 : ‖η.curryLeft v‖ ≤ ‖η‖ * ‖v‖ := by
        simpa using η.curryLeft.le_opNorm v
      calc _ ≤ (n + p).choose p * (‖η‖ * ‖v‖) * ‖u‖ := by gcongr
        _ = _ := by ring
    have h2 : ((n + p + 1).choose (p + 1) : ℝ) = (p + 1 : ℝ)⁻¹ * ((n + p + 1) *
        (n + p).choose p) := by
      have h3 := Nat.add_one_mul_choose_eq (n + p) p
      rw [eq_inv_mul_iff_mul_eq₀ (by positivity)]
      have h4 : (((n + p + 1) * (n + p).choose p : ℕ) : ℝ) =
        (((n + p + 1).choose (p + 1) * (p + 1) : ℕ) : ℝ) := by rw [h3]
      push_cast at h4
      linarith
    rw [wedge_succ, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_alternatizeUncurryFin_le _) (by positivity)).trans ?_
    rw [← add_assoc, h2]
    push_cast
    calc _ ≤ (p + 1 : ℝ)⁻¹ * ((n + p + 1) * ((n + p).choose p * ‖η‖ * ‖u‖)) := by gcongr
      _ = _ := by ring

/-- The constant in `formNorm_wedge_le`: `(n + p choose p) (d ^ (n + p) / (n + p)!) ^ (1/2)`. -/
noncomputable def wedgeConst (d n p : ℕ) : ℝ :=
  √(((n + p)! : ℝ)⁻¹ * (d : ℝ) ^ (n + p)) * (n + p).choose p

theorem wedgeConst_nonneg (d n p : ℕ) : 0 ≤ wedgeConst d n p := by
  unfold wedgeConst
  positivity

section inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F]
  [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- **`|η ∧ u| ≤ C |η| |u|`** for the Euclidean norms of alternating maps; the constant depends only
on the degrees and the dimension. -/
theorem formNorm_wedge_le (η : V [⋀^Fin p]→L[ℝ] 𝕜) (u : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (wedge η u) ≤ wedgeConst (Module.finrank ℝ V) n p * formNorm η * formNorm u := by
  have h1 := formNorm_le (wedge η u)
  have h2 : formNorm (wedge η u) ≤
      √(((n + p)! : ℝ)⁻¹ * (Module.finrank ℝ V : ℝ) ^ (n + p)) * ‖wedge η u‖ := by
    refine (sq_le_sq₀ (formNorm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h1
  refine h2.trans ?_
  rw [wedgeConst, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_wedge_le η u).trans ?_) (by positivity)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul (norm_le_formNorm 𝕜 η) (norm_le_formNorm 𝕜 u) (norm_nonneg _)
    (formNorm_nonneg _)

end inner

end ContinuousAlternatingMap
