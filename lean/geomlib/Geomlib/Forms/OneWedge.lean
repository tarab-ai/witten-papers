/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# The wedge product of a linear form and an alternating map

For a continuous linear form `ℓ` and a continuous alternating map `ω` of degree `n` we define
`ℓ ∧ ω`, of degree `n + 1`, by `(ℓ ∧ ω) v = ∑ i, (-1) ^ i • ℓ (v i) • ω (v without v i)`.
The normalisation is the one of Mathlib's `extDeriv`: `d (φ • ω) = dφ ∧ ω + φ • dω`.

## Main statements

* `ContinuousAlternatingMap.oneWedgeL`: the product as a continuous bilinear map.
* `ContinuousAlternatingMap.norm_oneWedge_le`: `‖ℓ ∧ ω‖ ≤ (n + 1) * ‖ℓ‖ * ‖ω‖`.
* `ContinuousAlternatingMap.oneWedge_oneWedge_comm`: `ℓ ∧ (ℓ' ∧ ω) = - ℓ' ∧ (ℓ ∧ ω)`.
* `ContinuousAlternatingMap.curryLeft_oneWedge`: `ι_v (ℓ ∧ ω) = ℓ v • ω - ℓ ∧ ι_v ω`, where the
  contraction `ι_v ω` with a vector is Mathlib's `ω.curryLeft v`.
* `ContinuousAlternatingMap.oneWedge_compContinuousLinearMap`: `L^* (ℓ ∧ ω) = (ℓ ∘ L) ∧ L^* ω`.
-/

namespace ContinuousAlternatingMap

section TopologicalVectorSpace

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup F]
  [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {n : ℕ}

/-- The wedge product `ℓ ∧ ω` of a linear form and an alternating map. No norm is needed; so it is
defined on the tangent spaces of a manifold without a metric. -/
noncomputable def oneWedge (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    E [⋀^Fin (n + 1)]→L[ℝ] F where
  toAlternatingMap :=
    AlternatingMap.alternatizeUncurryFin ((ℓ : E →ₗ[ℝ] ℝ).smulRight ω.toAlternatingMap)
  cont := by
    change Continuous fun v : Fin (n + 1) → E =>
      AlternatingMap.alternatizeUncurryFin ((ℓ : E →ₗ[ℝ] ℝ).smulRight ω.toAlternatingMap) v
    simp only [AlternatingMap.alternatizeUncurryFin_apply]
    refine continuous_finsetSum _ fun i _ => ?_
    have h : Continuous fun v : Fin (n + 1) → E => (i.removeNth v : Fin n → E) :=
      continuous_pi fun j => continuous_apply (i.succAbove j)
    exact ((ℓ.continuous.comp (continuous_apply i)).smul (ω.cont.comp h)).const_smul
      ((-1 : ℤ) ^ (i : ℕ))

theorem oneWedge_apply (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) (v : Fin (n + 1) → E) :
    oneWedge ℓ ω v = ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • ℓ (v i) • ω (i.removeNth v) :=
  AlternatingMap.alternatizeUncurryFin_apply _ _

theorem oneWedge_add (ℓ : E →L[ℝ] ℝ) (ω ω' : E [⋀^Fin n]→L[ℝ] F) :
    oneWedge ℓ (ω + ω') = oneWedge ℓ ω + oneWedge ℓ ω' := by
  ext v
  simp [oneWedge_apply, Finset.sum_add_distrib]

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem oneWedge_smul {R : Type*} [Monoid R] [DistribMulAction R F] [ContinuousConstSMul R F]
    [SMulCommClass ℝ R F] (c : R) (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    oneWedge ℓ (c • ω) = c • oneWedge ℓ ω := by
  ext v
  simp only [oneWedge_apply, _root_.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm (ℓ (v i)) c, smul_comm ((-1 : ℤ) ^ _) c]

@[simp]
theorem oneWedge_zero (ℓ : E →L[ℝ] ℝ) : oneWedge ℓ (0 : E [⋀^Fin n]→L[ℝ] F) = 0 := by
  ext v
  simp [oneWedge_apply]

theorem add_oneWedge (ℓ ℓ' : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    oneWedge (ℓ + ℓ') ω = oneWedge ℓ ω + oneWedge ℓ' ω := by
  ext v
  simp [oneWedge_apply, add_smul, Finset.sum_add_distrib]

theorem smul_oneWedge (c : ℝ) (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    oneWedge (c • ℓ) ω = c • oneWedge ℓ ω := by
  ext v
  simp only [oneWedge_apply, _root_.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_smul, smul_comm ((-1 : ℤ) ^ _) c]

@[simp]
theorem zero_oneWedge (ω : E [⋀^Fin n]→L[ℝ] F) : oneWedge (0 : E →L[ℝ] ℝ) ω = 0 := by
  ext v
  simp [oneWedge_apply]

theorem sum_oneWedge {ι : Type*} (s : Finset ι) (ℓ : ι → E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    oneWedge (∑ i ∈ s, ℓ i) ω = ∑ i ∈ s, oneWedge (ℓ i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_oneWedge, ih]

/-- The pullback under a linear map is compatible with the wedge product. -/
theorem oneWedge_compContinuousLinearMap {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] (ℓ : E' →L[ℝ] ℝ) (ω : E' [⋀^Fin n]→L[ℝ] F) (L : E →L[ℝ] E') :
    (oneWedge ℓ ω).compContinuousLinearMap L =
      oneWedge (ℓ ∘L L) (ω.compContinuousLinearMap L) := by
  ext v
  simp only [compContinuousLinearMap_apply, oneWedge_apply, ContinuousLinearMap.comp_apply]
  rfl

end TopologicalVectorSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The wedge product in terms of Mathlib's alternatization, which defines `extDeriv`. -/
theorem oneWedge_eq_alternatizeUncurryFin (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    oneWedge ℓ ω = alternatizeUncurryFin (ℓ.smulRight ω) := by
  ext v
  rw [oneWedge_apply, alternatizeUncurryFin_apply]
  rfl

theorem norm_oneWedge_le (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    ‖oneWedge ℓ ω‖ ≤ (n + 1) * (‖ℓ‖ * ‖ω‖) := by
  rw [oneWedge_eq_alternatizeUncurryFin]
  refine (norm_alternatizeUncurryFin_le _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]

variable (E F n) in
/-- The wedge product with a linear form, as a continuous bilinear map. -/
noncomputable def oneWedgeL :
    (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ oneWedge add_oneWedge smul_oneWedge oneWedge_add fun c ℓ ω =>
      oneWedge_smul c ℓ ω) (n + 1) fun ℓ ω => (norm_oneWedge_le ℓ ω).trans_eq (mul_assoc _ _ _).symm

@[simp]
theorem oneWedgeL_apply (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    oneWedgeL E F n ℓ ω = oneWedge ℓ ω := rfl

/-- Two linear forms anticommute. -/
theorem oneWedge_oneWedge_comm (ℓ ℓ' : E →L[ℝ] ℝ) (ω : E [⋀^Fin n]→L[ℝ] F) :
    oneWedge ℓ (oneWedge ℓ' ω) = -oneWedge ℓ' (oneWedge ℓ ω) := by
  have key : ∀ a b : E →L[ℝ] ℝ, oneWedge a (oneWedge b ω) =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E F ∘L a.smulRight (b.smulRight ω)) := by
    intro a b
    rw [oneWedge_eq_alternatizeUncurryFin]
    congr 1
    ext1 u
    simp [oneWedge_eq_alternatizeUncurryFin, ContinuousLinearMap.smulRight_apply]
  have h := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (f := ℓ.smulRight (ℓ'.smulRight ω) + ℓ'.smulRight (ℓ.smulRight ω)) (by
      intro x y
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply]
      module)
  rw [ContinuousLinearMap.comp_add, alternatizeUncurryFin_add, ← key, ← key] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `ι_v (ℓ ∧ ω) = ℓ v • ω` for `ω` of degree 0. -/
theorem curryLeft_oneWedge_zero (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin 0]→L[ℝ] F) (v : E) :
    (oneWedge ℓ ω).curryLeft v = ℓ v • ω := by
  ext w
  simp [oneWedge_apply, Subsingleton.elim (Fin.removeNth 0 (Matrix.vecCons v w)) w]

/-- `ι_v (ℓ ∧ ω) = ℓ v • ω - ℓ ∧ ι_v ω`: contraction with a vector is an antiderivation. -/
theorem curryLeft_oneWedge (ℓ : E →L[ℝ] ℝ) (ω : E [⋀^Fin (n + 1)]→L[ℝ] F) (v : E) :
    (oneWedge ℓ ω).curryLeft v = ℓ v • ω - oneWedge ℓ (ω.curryLeft v) := by
  ext w
  have h : ∀ j : Fin (n + 1), (Fin.removeNth j.succ (Matrix.vecCons v w) : Fin (n + 1) → E) =
      Matrix.vecCons v (j.removeNth w) := by
    intro j; funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.removeNth]
  have h0 : (Fin.removeNth 0 (Matrix.vecCons v w) : Fin (n + 1) → E) = w := by
    funext k; simp [Fin.removeNth]
  rw [curryLeft_apply_apply, oneWedge_apply, Fin.sum_univ_succ, _root_.sub_apply,
    _root_.smul_apply, oneWedge_apply]
  simp only [h, h0, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg,
    curryLeft_apply_apply]

/-- Contractions with two vectors anticommute. -/
theorem curryLeft_curryLeft_comm (ω : E [⋀^Fin (n + 2)]→L[ℝ] F) (u v : E) :
    (ω.curryLeft u).curryLeft v = -(ω.curryLeft v).curryLeft u := by
  ext w
  have h := ω.map_swap (Matrix.vecCons v (Matrix.vecCons u w)) (i := 0) (j := 1) (by simp)
  have e : Matrix.vecCons v (Matrix.vecCons u w) ∘ Equiv.swap (0 : Fin (n + 2)) 1 =
      Matrix.vecCons u (Matrix.vecCons v w) := by
    funext k
    refine Fin.cases (by simp) (fun k => Fin.cases (by simp) (fun k => ?_) k) k
    have h0 : (k.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (k.succ.succ : Fin (n + 2)) ≠ 1 := fun h => by simp [Fin.ext_iff] at h
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [e] at h
  exact h

end ContinuousAlternatingMap
