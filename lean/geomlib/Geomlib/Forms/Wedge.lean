/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.OneWedge
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.RCLike.Basic

/-!
# The wedge product of alternating maps in all degrees

Let `𝕜` be `ℝ` or `ℂ`, and let `F` be a normed space over `𝕜`. The product `η ∧ u` of a continuous
alternating map `η` of degree `p` with values in `𝕜` and one `u` of degree `n` with values in `F` is
an alternating map of degree `n + p` with values in `F`. It is defined by recursion on `p`: for
`p = 0` it is `η • u`, and

  `(p + 1) η ∧ u = Alt (v ↦ ι_v η ∧ u)`,

where `ι_v` is the contraction with `v`, Mathlib's `curryLeft`, and `Alt` is Mathlib's
`alternatizeUncurryFin`, `(Alt T) v = ∑ i, (-1) ^ i T (v i) (v without v i)`. This is the usual
product without factorials, for which `(ℓ ∧ ℓ') (v, w) = ℓ v ℓ' w - ℓ w ℓ' v` for linear forms: see
`wedge_ofSubsingleton` and `curryLeft_wedge`. Mathlib's exterior derivative is
`extDeriv ω x = Alt (fderiv ω x)`. So the rule of Leibniz follows from the two rules for the product
of `Alt T` with a form.

The degree is written `n + p`, since `n + (p + 1)` and `(n + p) + 1` are equal by definition. In
some formulas the degrees are equal, but not by definition. Then `castDegree` is used.

## Main definitions

* `ContinuousAlternatingMap.wedge`: the product. `ContinuousAlternatingMap.wedgeL`: the same as a
  continuous bilinear map.
* `ContinuousAlternatingMap.castDegree`: a form of degree `a` as a form of degree `b = a`.

## Main results

* `ContinuousAlternatingMap.wedge_ofSubsingleton`: for a linear form the product is `oneWedge`.
* `ContinuousAlternatingMap.wedge_zero_left`, `ContinuousAlternatingMap.wedge_zero_right_apply`,
  `ContinuousAlternatingMap.wedge_one_apply`: the values of the product if one of the factors has
  degree 0, or the first one has degree 1.
* `ContinuousAlternatingMap.curryLeft_wedge`: `ι_v (η ∧ u) = ι_v η ∧ u + (-1) ^ p η ∧ ι_v u`.
* `ContinuousAlternatingMap.alternatizeUncurryFin_wedge`,
  `ContinuousAlternatingMap.wedge_alternatizeUncurryFin`: `Alt T ∧ u = Alt (T ∧ u)` and
  `η ∧ Alt T = (-1) ^ p Alt (η ∧ T)`.
* `ContinuousAlternatingMap.wedge_compContinuousLinearMap`: `L^* (η ∧ u) = L^* η ∧ L^* u`.
* `extDeriv_wedge`: the rule of Leibniz `d (η ∧ u) = dη ∧ u + (-1) ^ p η ∧ du`.
-/

open ContinuousLinearMap

namespace ContinuousAlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n p : ℕ}

/-! ### The change of the degree -/

/-- A form of degree `a` as a form of degree `b = a`. -/
noncomputable def castDegree {a b : ℕ} (h : a = b) :
    (E [⋀^Fin a]→L[ℝ] F) ≃L[ℝ] E [⋀^Fin b]→L[ℝ] F :=
  h ▸ .refl ℝ _

@[simp]
theorem castDegree_rfl (ω : E [⋀^Fin n]→L[ℝ] F) : castDegree rfl ω = ω := rfl

theorem castDegree_castDegree {a b c : ℕ} (h : a = b) (h' : b = c) (ω : E [⋀^Fin a]→L[ℝ] F) :
    castDegree h' (castDegree h ω) = castDegree (h.trans h') ω := by
  subst h
  subst h'
  rfl

theorem castDegree_apply {a b : ℕ} (h : a = b) (ω : E [⋀^Fin a]→L[ℝ] F) (v : Fin b → E) :
    castDegree h ω v = ω (v ∘ Fin.cast h) := by
  subst h
  rfl

theorem alternatizeUncurryFin_castDegree {a b : ℕ} (h : a = b) (T : E →L[ℝ] E [⋀^Fin a]→L[ℝ] F) :
    alternatizeUncurryFin ((castDegree h).toContinuousLinearMap ∘L T) =
      castDegree (congrArg (· + 1) h) (alternatizeUncurryFin T) := by
  subst h
  rfl

/-! ### Two rules for the alternatization -/

/-- `ι_v (Alt T) = T v - Alt (ι_v T)`. -/
theorem curryLeft_alternatizeUncurryFin (T : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) (v : E) :
    (alternatizeUncurryFin T).curryLeft v =
      T v - alternatizeUncurryFin ((curryLeftLI.toContinuousLinearMap ∘L T).flip v) := by
  ext w
  have h (j : Fin (n + 1)) : (Fin.removeNth j.succ (Matrix.vecCons v w) : Fin (n + 1) → E) =
      Matrix.vecCons v (j.removeNth w) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.removeNth]
  have h0 : (Fin.removeNth 0 (Matrix.vecCons v w) : Fin (n + 1) → E) = w := by
    funext k
    simp [Fin.removeNth]
  rw [curryLeft_apply_apply, alternatizeUncurryFin_apply, Fin.sum_univ_succ, _root_.sub_apply,
    alternatizeUncurryFin_apply]
  simp only [h, h0, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

/-- Two alternatizations anticommute. -/
theorem alternatizeUncurryFin_comm (B : E →L[ℝ] E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) :
    alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E F ∘L B) =
      -alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E F ∘L B.flip) := by
  have h := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (f := B + B.flip) fun x y => by
      simp only [_root_.add_apply, flip_apply]
      exact add_comm _ _
  rw [comp_add, alternatizeUncurryFin_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### The product -/

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]

variable (E F n 𝕜) in
/-- The wedge product as a continuous bilinear map, by recursion on the degree of the first
factor. -/
noncomputable def wedgeL :
    ∀ p : ℕ, (E [⋀^Fin p]→L[ℝ] 𝕜) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] E [⋀^Fin (n + p)]→L[ℝ] F
  | 0 => (lsmul ℝ 𝕜 : 𝕜 →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] E [⋀^Fin n]→L[ℝ] F) ∘L
      ((constOfIsEmptyLIE ℝ E 𝕜 (Fin 0)).symm : (E [⋀^Fin 0]→L[ℝ] 𝕜) →L[ℝ] 𝕜)
  | p + 1 => ((p + 1 : ℝ)⁻¹) • (compL ℝ _ _ _ (alternatizeUncurryFinCLM ℝ E F (n := n + p))) ∘L
      (compL ℝ _ _ _).flip (wedgeL p).flip ∘L (compL ℝ E _ _).flip ∘L
        curryLeftLI.toContinuousLinearMap

/-- **The wedge product** `η ∧ u` of an alternating map `η` with values in `𝕜` and one with values
in `F`. -/
noncomputable def wedge (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    E [⋀^Fin (n + p)]→L[ℝ] F := wedgeL E F n 𝕜 p η u

theorem wedgeL_apply (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedgeL E F n 𝕜 p η u = wedge η u := rfl

theorem wedge_zero_left (η : E [⋀^Fin 0]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge η u = η ![] • u :=
  congrArg (fun c : 𝕜 => c • u) (congrArg η (Subsingleton.elim _ _))

/-- The map `v ↦ T v ∧ u`. -/
noncomputable def wedgeRight (T : E →L[ℝ] E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    E →L[ℝ] E [⋀^Fin (n + p)]→L[ℝ] F := (wedgeL E F n 𝕜 p).flip u ∘L T

@[simp]
theorem wedgeRight_apply (T : E →L[ℝ] E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) (v : E) :
    wedgeRight T u v = wedge (T v) u := rfl

theorem wedge_succ (η : E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge η u = (p + 1 : ℝ)⁻¹ • alternatizeUncurryFin (wedgeRight η.curryLeft u) := rfl

/-- The recursion for the values. -/
theorem wedge_succ_apply (η : E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F)
    (v : Fin (n + p + 1) → E) : wedge η u v = (p + 1 : ℝ)⁻¹ •
      ∑ i : Fin (n + p + 1), (-1) ^ (i : ℕ) • wedge (η.curryLeft (v i)) u (i.removeNth v) := by
  rw [wedge_succ, _root_.smul_apply, alternatizeUncurryFin_apply]
  rfl

/-- The values of the product with a form `α` of degree 1:
`(α ∧ u) v = ∑ i, (-1) ^ i α (v i) u (v without v i)`. -/
theorem wedge_one_apply (α : E [⋀^Fin 1]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) (v : Fin (n + 1) → E) :
    wedge α u v = ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • α ![v i] • u (i.removeNth v) := by
  refine (wedge_succ_apply (p := 0) α u v).trans ?_
  rw [Nat.cast_zero, zero_add, inv_one, one_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact congrArg (fun ω => ω (i.removeNth v)) (wedge_zero_left (α.curryLeft (v i)) u)

/-- Two scalar forms of degree 1 anticommute. -/
theorem wedge_comm_one (α β : E [⋀^Fin 1]→L[ℝ] 𝕜) : wedge α β = -wedge β α := by
  ext v
  have h1 : (Fin.removeNth 0 v : Fin 1 → E) = ![v 1] := funext (Fin.forall_fin_one.2 rfl)
  have h2 : (Fin.removeNth 1 v : Fin 1 → E) = ![v 0] := funext (Fin.forall_fin_one.2 rfl)
  refine (wedge_one_apply α β v).trans (Eq.trans ?_ (congrArg Neg.neg (wedge_one_apply β α v)).symm)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h1, h2]
  simp
  ring

/-- `Alt (v ↦ ι_v η ∧ u) = (p + 1) η ∧ u`. -/
theorem alternatizeUncurryFin_wedgeRight_curryLeft (η : E [⋀^Fin (p + 1)]→L[ℝ] 𝕜)
    (u : E [⋀^Fin n]→L[ℝ] F) :
    alternatizeUncurryFin (wedgeRight η.curryLeft u) = (p + 1 : ℝ) • wedge η u := by
  rw [wedge_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem add_wedge (η η' : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge (η + η') u = wedge η u + wedge η' u := map_add₂ (wedgeL E F n 𝕜 p) _ _ _

theorem wedge_add (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u u' : E [⋀^Fin n]→L[ℝ] F) :
    wedge η (u + u') = wedge η u + wedge η u' := map_add _ _ _

theorem wedge_zero (η : E [⋀^Fin p]→L[ℝ] 𝕜) : wedge η (0 : E [⋀^Fin n]→L[ℝ] F) = 0 :=
  _root_.map_zero (wedgeL E F n 𝕜 p η)

theorem zero_wedge (u : E [⋀^Fin n]→L[ℝ] F) : wedge (0 : E [⋀^Fin p]→L[ℝ] 𝕜) u = 0 :=
  map_zero₂ (wedgeL E F n 𝕜 p) _

/-- The scalars may be complex, if `𝕜 = ℂ`. -/
theorem wedge_smul (c : 𝕜) : ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F),
    wedge η (c • u) = c • wedge η u
  | 0, η, u => by rw [wedge_zero_left, wedge_zero_left, smul_comm]
  | p + 1, η, u => by
    have h : wedgeRight η.curryLeft (c • u) = c • wedgeRight η.curryLeft u := by
      ext1 v
      exact wedge_smul c (η.curryLeft v) u
    rw [wedge_succ, wedge_succ, h, alternatizeUncurryFin_smul, smul_comm]

theorem smul_wedge (c : 𝕜) : ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F),
    wedge (c • η) u = c • wedge η u
  | 0, η, u => by
    rw [wedge_zero_left, wedge_zero_left]
    exact mul_smul c (η ![]) u
  | p + 1, η, u => by
    have h : wedgeRight (c • η).curryLeft u = c • wedgeRight η.curryLeft u := by
      ext1 v
      exact smul_wedge c (η.curryLeft v) u
    rw [wedge_succ, wedge_succ, h, alternatizeUncurryFin_smul, smul_comm]

/-- For a linear form the product is `oneWedge`. -/
theorem wedge_ofSubsingleton (ℓ : E →L[ℝ] ℝ) (u : E [⋀^Fin n]→L[ℝ] F) :
    wedge (ofSubsingleton ℝ E ℝ (0 : Fin 1) ℓ) u = oneWedge ℓ u := by
  rw [wedge_succ, oneWedge_eq_alternatizeUncurryFin]
  simp only [Nat.cast_zero, zero_add, inv_one, one_smul]
  congr 1

/-- The product with a form `u` of degree `0`: `(η ∧ u) v = η v • u`. -/
theorem wedge_zero_right_apply : ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin 0]→L[ℝ] F)
    (v : Fin (0 + p) → E), wedge η u v = η (v ∘ Fin.cast (zero_add p).symm) • u ![]
  | 0, η, u, v => by
    rw [wedge_zero_left, _root_.smul_apply]
    exact congrArg₂ _ (congrArg η (Subsingleton.elim _ _)) (congrArg u (Subsingleton.elim _ _))
  | p + 1, η, u, v => by
    let v' : Fin (p + 1) → E := v ∘ Fin.cast (zero_add (p + 1)).symm
    have h1 : ((p + 1 : ℕ) • η) v' = ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) •
        η (Matrix.vecCons (v' i) (i.removeNth v')) := by
      rw [← alternatizeUncurryFin_curryLeft, alternatizeUncurryFin_apply]
      rfl
    have h2 : alternatizeUncurryFin (wedgeRight η.curryLeft u) v =
        (((p + 1 : ℕ) • η) v') • u ![] := by
      rw [h1, Finset.sum_smul, alternatizeUncurryFin_apply]
      refine Fintype.sum_equiv (finCongr (zero_add (p + 1))) _ _ fun i => ?_
      rw [wedgeRight_apply, wedge_zero_right_apply, smul_assoc]
      have h3 : (i.removeNth v : Fin (0 + p) → E) ∘ Fin.cast (zero_add p).symm =
          (finCongr (zero_add (p + 1)) i).removeNth v' := by
        funext k
        refine congrArg v (Fin.ext ?_)
        simp only [Fin.succAbove, Fin.lt_def, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
        split_ifs <;> rfl
      exact congrArg
        (fun w : Fin p → E => (-1 : ℤ) ^ (i : ℕ) • η (Matrix.vecCons (v i) w) • u ![]) h3
    rw [wedge_succ, _root_.smul_apply, h2, _root_.smul_apply, ← smul_assoc,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- `(Alt T) ∧ u = Alt (T ∧ u)`. -/
theorem alternatizeUncurryFin_wedge : ∀ {p : ℕ} (T : E →L[ℝ] E [⋀^Fin p]→L[ℝ] 𝕜)
    (u : E [⋀^Fin n]→L[ℝ] F),
    wedge (alternatizeUncurryFin T) u = alternatizeUncurryFin (wedgeRight T u)
  | 0, T, u => by
    rw [wedge_succ]
    simp only [Nat.cast_zero, zero_add, inv_one, one_smul]
    congr 1
    ext1 v
    rw [wedgeRight_apply, wedgeRight_apply]
    congr 1
    ext w
    simp [alternatizeUncurryFin_apply, Subsingleton.elim (Fin.removeNth 0 (Matrix.vecCons v w)) w]
  | p + 1, T, u => by
    let B : E →L[ℝ] E →L[ℝ] E [⋀^Fin p]→L[ℝ] 𝕜 := curryLeftLI.toContinuousLinearMap ∘L T
    let W := (compL ℝ E _ _ ((wedgeL E F n 𝕜 p).flip u)) ∘L B
    have h1 : wedgeRight (alternatizeUncurryFin T).curryLeft u =
        wedgeRight T u - alternatizeUncurryFinCLM ℝ E F ∘L W.flip := by
      ext1 v
      rw [wedgeRight_apply, curryLeft_alternatizeUncurryFin]
      refine (map_sub ((wedgeL E F n 𝕜 (p + 1)).flip u) _ _).trans ?_
      exact congrArg (wedge (T v) u - ·) (alternatizeUncurryFin_wedge (B.flip v) u)
    have h2 : alternatizeUncurryFinCLM ℝ E F ∘L W = (p + 1 : ℝ) • wedgeRight T u := by
      ext1 v
      exact alternatizeUncurryFin_wedgeRight_curryLeft (T v) u
    have h3 : alternatizeUncurryFin (wedgeRight T u - alternatizeUncurryFinCLM ℝ E F ∘L W.flip) =
        alternatizeUncurryFin (wedgeRight T u) -
          alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E F ∘L W.flip) :=
      map_sub (alternatizeUncurryFinCLM ℝ E F) _ _
    have h4 := alternatizeUncurryFin_comm W
    rw [h2, alternatizeUncurryFin_smul] at h4
    rw [wedge_succ, h1, h3, ← neg_eq_iff_eq_neg.2 h4, sub_neg_eq_add]
    nth_rewrite 1 [← one_smul ℝ (alternatizeUncurryFin (wedgeRight T u))]
    rw [← add_smul, smul_smul]
    convert one_smul ℝ _
    push_cast
    field_simp
    ring

/-- `η ∧ Alt T = (-1) ^ p Alt (η ∧ T)`. -/
theorem wedge_alternatizeUncurryFin : ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜)
    (T : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F),
    wedge η (alternatizeUncurryFin T) = (-1 : ℝ) ^ p • castDegree (by lia)
      (alternatizeUncurryFin (wedgeL E F n 𝕜 p η ∘L T))
  | 0, η, T => by
    rw [wedge_zero_left, pow_zero, one_smul, castDegree_rfl, ← alternatizeUncurryFin_smul]
    congr 1
    ext1 v
    exact (wedge_zero_left η (T v)).symm
  | p + 1, η, T => by
    let W : E →L[ℝ] E →L[ℝ] E [⋀^Fin (n + p)]→L[ℝ] F :=
      (compL ℝ E _ _).flip T ∘L wedgeL E F n 𝕜 p ∘L η.curryLeft
    have hd : n + p + 1 = n + 1 + p := by lia
    have h1 : wedgeRight η.curryLeft (alternatizeUncurryFin T) = (-1 : ℝ) ^ p •
        ((castDegree hd).toContinuousLinearMap ∘L alternatizeUncurryFinCLM ℝ E F ∘L W) := by
      ext1 v
      exact wedge_alternatizeUncurryFin (η.curryLeft v) T
    have h2 : alternatizeUncurryFinCLM ℝ E F ∘L W.flip =
        (p + 1 : ℝ) • (wedgeL E F n 𝕜 (p + 1) η ∘L T) := by
      ext1 v
      exact alternatizeUncurryFin_wedgeRight_curryLeft η (T v)
    rw [wedge_succ, h1, alternatizeUncurryFin_smul, alternatizeUncurryFin_castDegree,
      alternatizeUncurryFin_comm, h2, alternatizeUncurryFin_smul, map_neg, map_smul, smul_neg,
      smul_neg, smul_smul, smul_smul, ← neg_smul, pow_succ]
    congr 1
    have h4 : (p + 1 : ℝ) ≠ 0 := by positivity
    field_simp

/-- **The contraction with a vector is an antiderivation.** Together with `wedge_zero_left` and
`wedge_zero_right_apply` this determines the product. -/
theorem curryLeft_wedge : ∀ {p : ℕ} (η : E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) (u : E [⋀^Fin (n + 1)]→L[ℝ] F)
    (v : E), (wedge η u).curryLeft v = wedge (η.curryLeft v) u +
      (-1 : ℝ) ^ (p + 1) • castDegree (by lia) (wedge η (u.curryLeft v))
  | 0, η, u, v => by
    let T : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F := wedgeRight (n := n + 1) (p := 0) η.curryLeft u
    have h0 : ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
    have h1 : wedge η u = alternatizeUncurryFin T := by
      refine Eq.trans ?_ (alternatizeUncurryFin_wedgeRight_curryLeft η u).symm
      rw [h0, one_smul]
    have h2 : (curryLeftLI.toContinuousLinearMap ∘L T).flip v =
        wedgeRight η.curryLeft (u.curryLeft v) := by
      ext1 w
      refine (congrArg (fun ω => curryLeft ω v) (wedge_zero_left (η.curryLeft w) u)).trans ?_
      exact (wedge_zero_left (η.curryLeft w) (u.curryLeft v)).symm
    have h3 : (-1 : ℝ) ^ (0 + 1) = -1 := by norm_num
    rw [h1, curryLeft_alternatizeUncurryFin, h2, alternatizeUncurryFin_wedgeRight_curryLeft, h0,
      one_smul, h3, neg_one_smul, castDegree_rfl, ← sub_eq_add_neg]
    rfl
  | p + 1, η, u, v => by
    have hd : n + (p + 1) = n + 1 + p := by lia
    let T : E →L[ℝ] E [⋀^Fin (n + 1 + p + 1)]→L[ℝ] F :=
      wedgeRight (n := n + 1) (p := p + 1) η.curryLeft u
    have h1 : wedge η u = ((p + 1 : ℕ) + 1 : ℝ)⁻¹ • alternatizeUncurryFin T := rfl
    have h2 : (curryLeftLI.toContinuousLinearMap ∘L T).flip v =
        -wedgeRight (η.curryLeft v).curryLeft u + (-1 : ℝ) ^ (p + 1) •
          ((castDegree hd).toContinuousLinearMap ∘L wedgeRight η.curryLeft (u.curryLeft v)) := by
      ext1 w
      refine (curryLeft_wedge (η.curryLeft w) u v).trans (congrArg (· + _) ?_)
      rw [curryLeft_curryLeft_comm]
      exact map_neg₂ (wedgeL E F (n + 1) 𝕜 p) _ _
    have h3 : T v = wedge (η.curryLeft v) u := rfl
    have h4 : alternatizeUncurryFin (-wedgeRight (η.curryLeft v).curryLeft u) =
        -((p + 1 : ℝ) • wedge (η.curryLeft v) u) := by
      rw [← alternatizeUncurryFin_wedgeRight_curryLeft]
      exact _root_.map_neg (alternatizeUncurryFinCLM ℝ E F) _
    rw [h1, curryLeft_smul, _root_.smul_apply, curryLeft_alternatizeUncurryFin, h2,
      alternatizeUncurryFin_add, h4, alternatizeUncurryFin_smul, alternatizeUncurryFin_castDegree,
      alternatizeUncurryFin_wedgeRight_curryLeft, h3, map_smul]
    have h5 : ((p + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    push_cast at h5 ⊢
    match_scalars <;> field_simp <;> ring

/-- **The product is compatible with linear maps**: `L^* (η ∧ u) = L^* η ∧ L^* u`. -/
theorem wedge_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : E' →L[ℝ] E) : ∀ {p : ℕ} (η : E [⋀^Fin p]→L[ℝ] 𝕜) (u : E [⋀^Fin n]→L[ℝ] F),
    (wedge η u).compContinuousLinearMap L =
      wedge (η.compContinuousLinearMap L) (u.compContinuousLinearMap L)
  | 0, η, u => by
    rw [wedge_zero_left, wedge_zero_left]
    ext v
    simp [Subsingleton.elim (L ∘ ![]) ![]]
  | p + 1, η, u => by
    have hA (X : E →L[ℝ] E [⋀^Fin (n + p)]→L[ℝ] F) (Y : E' →L[ℝ] E' [⋀^Fin (n + p)]→L[ℝ] F)
        (h : ∀ v, Y v = (X (L v)).compContinuousLinearMap L) :
        (alternatizeUncurryFin X).compContinuousLinearMap L = alternatizeUncurryFin Y := by
      ext v
      simp only [compContinuousLinearMap_apply, alternatizeUncurryFin_apply, h]
      rfl
    rw [wedge_succ, wedge_succ, ← hA (wedgeRight η.curryLeft u) _ fun v => ?_]
    · rfl
    · rw [wedgeRight_apply, wedgeRight_apply, wedge_compContinuousLinearMap L,
        curryLeft_compContinuousLinearMap]

end ContinuousAlternatingMap

/-! ### The rule of Leibniz -/

open ContinuousAlternatingMap in
/-- **The rule of Leibniz** `d (η ∧ u) = dη ∧ u + (-1) ^ p η ∧ du`, where `p` is the degree
of `η`. -/
theorem extDeriv_wedge {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {n p : ℕ} {η : E → E [⋀^Fin p]→L[ℝ] 𝕜} {u : E → E [⋀^Fin n]→L[ℝ] F}
    {x : E} (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x) :
    extDeriv (fun x => wedge (η x) (u x)) x = wedge (extDeriv η x) (u x) +
      (-1 : ℝ) ^ p • castDegree (by lia) (wedge (η x) (extDeriv u x)) := by
  have h1 : fderiv ℝ (fun x => wedge (η x) (u x)) x =
      wedgeL E F n 𝕜 p (η x) ∘L fderiv ℝ u x + wedgeRight (fderiv ℝ η x) (u x) :=
    ((wedgeL E F n 𝕜 p).hasFDerivAt_of_bilinear hη.hasFDerivAt hu.hasFDerivAt).fderiv
  rw [extDeriv, h1, alternatizeUncurryFin_add, extDeriv, extDeriv, alternatizeUncurryFin_wedge,
    wedge_alternatizeUncurryFin]
  refine (add_comm _ _).trans (congrArg _ ?_)
  rw [map_smul, castDegree_castDegree, smul_smul, ← mul_pow]
  norm_num
