/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.OneWedge
import Geomlib.Manifold.Star.Star
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Alternating maps on a direct sum: the components of bidegree `(q, p)`

Let `j : W → U` and `i : V → U` be linear maps, in the applications the inclusions of the two
summands of `U = W ⊕ V`. The component of bidegree `(q, p)` of an alternating map `α` on `U` is
`(b, a) ↦ α (j b₁, …, j b_q, i a₁, …, i a_p)`, an alternating map on `W` with values in the
alternating maps on `V`. The vectors of `W` come first; this fixes the signs.

## Main definitions

* `ContinuousAlternatingMap.bidegree j i h α`, for `h : q + p = n`: the component.
* `fibreBidegree`: the same with values in `FormFibre V F p`, which has the norm `formNorm`.
* `fibreBidegreeEquiv`: all components, as a linear isometry equivalence.

## Main results

* `curryLeft_bidegree`, `bidegree_curryLeft_right`: contractions with vectors of `W` and of `V`,
  the second one with the sign `(-1) ^ q`.
* `bidegree_oneWedge_left`, `bidegree_oneWedge_right`: products with a linear form on `W` and on
  `V`, the second one with the sign `(-1) ^ q`.
* `ext_bidegree`, `exists_bidegree_eq`: an alternating map is determined by its components, and
  every family of components occurs.
* `formNorm_sq_eq_sum_bidegree`: `|α|² = ∑ |α (q, p)|²` for an orthogonal sum.
-/

open Function
open scoped InnerProductSpace

namespace ContinuousAlternatingMap

variable {U V W F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n p q : ℕ}

private theorem append_update_left {α : Type*} (u : Fin q → α) (v : Fin p → α) (k : Fin q) (x : α) :
    Fin.append (update u k x) v = update (Fin.append u v) (Fin.castAdd p k) x := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · by_cases h : l = k
    · subst h
      simp
    · rw [Fin.append_left, update_of_ne h, update_of_ne (by simpa using h), Fin.append_left]
  · rw [Fin.append_right, update_of_ne, Fin.append_right]
    exact Fin.ne_of_val_ne (by simp; omega)

private theorem append_update_right {α : Type*} (u : Fin q → α) (v : Fin p → α) (k : Fin p)
    (x : α) : Fin.append u (update v k x) = update (Fin.append u v) (Fin.natAdd q k) x := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · rw [Fin.append_left, update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_left]
  · by_cases h : l = k
    · subst h
      simp
    · rw [Fin.append_right, update_of_ne h, update_of_ne (by simpa using h), Fin.append_right]

/-- The vectors `j b₁, …, j b_q, i a₁, …, i a_p`. -/
private def tuple (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n) (b : Fin q → W) (a : Fin p → V) :
    Fin n → U := fun k => Fin.append (j ∘ b) (i ∘ a) (Fin.cast h.symm k)

private theorem norm_apply_tuple_le (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) (b : Fin q → W) (a : Fin p → V) :
    ‖α (tuple j i h b a)‖ ≤ ‖α‖ * ‖j‖ ^ q * ‖i‖ ^ p * (∏ l, ‖b l‖) * ∏ l, ‖a l‖ := by
  subst h
  refine (α.le_opNorm _).trans ?_
  rw [Fin.prod_univ_add]
  have h1 : ∏ l, ‖tuple j i rfl b a (Fin.castAdd p l)‖ ≤ ‖j‖ ^ q * ∏ l, ‖b l‖ := by
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
    simpa [tuple] using j.le_opNorm (b l)
  have h2 : ∏ l, ‖tuple j i rfl b a (Fin.natAdd q l)‖ ≤ ‖i‖ ^ p * ∏ l, ‖a l‖ := by
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
    simpa [tuple] using i.le_opNorm (a l)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (norm_nonneg α)).trans_eq (by ring)

private theorem tuple_rfl (j : W →L[ℝ] U) (i : V →L[ℝ] U) (b : Fin q → W) (a : Fin p → V) :
    tuple j i rfl b a = Fin.append (j ∘ b) (i ∘ a) := rfl

/-- `bidegree j i h α b` as an alternating map of `a`. -/
private noncomputable def bidegreeAux (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) (b : Fin q → W) : V [⋀^Fin p]→L[ℝ] F :=
  AlternatingMap.mkContinuous
    { toFun := fun a => α (tuple j i h b a)
      map_update_add' := fun {inst} a k x y => by
        subst h
        rw [Subsingleton.elim inst (instDecidableEqFin p)]
        simp only [tuple_rfl, Function.comp_update, append_update_right, map_add, α.map_update_add]
      map_update_smul' := fun {inst} a k c x => by
        subst h
        rw [Subsingleton.elim inst (instDecidableEqFin p)]
        simp only [tuple_rfl, Function.comp_update, append_update_right, map_smul,
          α.map_update_smul, RingHom.id_apply]
      map_eq_zero_of_eq' := fun a k l h1 h2 => by
        subst h
        refine α.map_eq_zero_of_eq _ (i := Fin.natAdd q k) (j := Fin.natAdd q l) ?_ (by simpa)
        simp [tuple_rfl, h1] } (‖α‖ * ‖j‖ ^ q * ‖i‖ ^ p * ∏ l, ‖b l‖)
    fun a => (norm_apply_tuple_le j i h α b a).trans_eq (by ring)

private theorem bidegreeAux_apply (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) (b : Fin q → W) (a : Fin p → V) :
    bidegreeAux j i h α b a = α (tuple j i h b a) := rfl

/-- **The component of bidegree `(q, p)`** of an alternating map `α` on `U`, for `j : W → U` and
`i : V → U`: `(b, a) ↦ α (j b₁, …, j b_q, i a₁, …, i a_p)`. -/
noncomputable def bidegree (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) : W [⋀^Fin q]→L[ℝ] V [⋀^Fin p]→L[ℝ] F :=
  AlternatingMap.mkContinuous
    { toFun := bidegreeAux j i h α
      map_update_add' := fun {inst} b k x y => by
        subst h
        rw [Subsingleton.elim inst (instDecidableEqFin q)]
        ext a
        simp only [add_apply, bidegreeAux_apply, tuple_rfl, Function.comp_update,
          append_update_left, map_add, α.map_update_add]
      map_update_smul' := fun {inst} b k c x => by
        subst h
        rw [Subsingleton.elim inst (instDecidableEqFin q)]
        ext a
        simp only [smul_apply, bidegreeAux_apply, tuple_rfl, Function.comp_update,
          append_update_left, map_smul, α.map_update_smul, RingHom.id_apply]
      map_eq_zero_of_eq' := fun b k l h1 h2 => by
        subst h
        ext a
        refine α.map_eq_zero_of_eq _ (i := Fin.castAdd p k) (j := Fin.castAdd p l) ?_ (by simpa)
        simp [tuple_rfl, h1] } (‖α‖ * ‖j‖ ^ q * ‖i‖ ^ p) fun b =>
    AlternatingMap.mkContinuous_norm_le _ (by positivity) fun a =>
      (norm_apply_tuple_le j i h α b a).trans_eq (by ring)

theorem bidegree_apply_apply (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) (b : Fin q → W) (a : Fin p → V) : bidegree j i h α b a =
      α fun k => Fin.append (j ∘ b) (i ∘ a) (Fin.cast h.symm k) := rfl

theorem norm_bidegree_le (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) : ‖bidegree j i h α‖ ≤ ‖α‖ * ‖j‖ ^ q * ‖i‖ ^ p :=
  AlternatingMap.mkContinuous_norm_le _ (by positivity) _

/-- `bidegree` as a continuous linear map. -/
noncomputable def bidegreeL (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (j : W →L[ℝ] U)
    (i : V →L[ℝ] U) (h : q + p = n) :
    (U [⋀^Fin n]→L[ℝ] F) →L[ℝ] W [⋀^Fin q]→L[ℝ] V [⋀^Fin p]→L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := bidegree j i h
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl } (‖j‖ ^ q * ‖i‖ ^ p) fun α =>
    (norm_bidegree_le j i h α).trans_eq (by ring)

theorem bidegreeL_apply (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) : bidegreeL F j i h α = bidegree j i h α := rfl

theorem bidegree_neg (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n) (α : U [⋀^Fin n]→L[ℝ] F) :
    bidegree j i h (-α) = -bidegree j i h α := map_neg (bidegreeL F j i h) α

theorem bidegree_sub (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n) (α β : U [⋀^Fin n]→L[ℝ] F) :
    bidegree j i h (α - β) = bidegree j i h α - bidegree j i h β := map_sub (bidegreeL F j i h) α β

theorem bidegree_add (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n) (α β : U [⋀^Fin n]→L[ℝ] F) :
    bidegree j i h (α + β) = bidegree j i h α + bidegree j i h β := map_add (bidegreeL F j i h) α β

theorem bidegree_smul (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n) (c : ℝ)
    (α : U [⋀^Fin n]→L[ℝ] F) : bidegree j i h (c • α) = c • bidegree j i h α :=
  map_smul (bidegreeL F j i h) c α

theorem bidegree_zero (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + p = n) :
    bidegree j i h (0 : U [⋀^Fin n]→L[ℝ] F) = 0 :=
  _root_.map_zero (bidegreeL F j i h)

/-- The contraction with a vector of `W`. -/
theorem curryLeft_bidegree (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + 1 + p = n + 1)
    (h' : q + p = n) (α : U [⋀^Fin (n + 1)]→L[ℝ] F) (b : W) :
    (bidegree j i h α).curryLeft b = bidegree j i h' (α.curryLeft (j b)) := by
  subst h'
  ext b' a
  rw [curryLeft_apply_apply, bidegree_apply_apply, bidegree_apply_apply, curryLeft_apply_apply]
  refine congrArg α ?_
  have h1 : (j ∘ Matrix.vecCons b b' : Fin (q + 1) → U) = Fin.cons (j b) (j ∘ b') := by
    funext k
    refine Fin.cases rfl (fun _ => rfl) k
  rw [h1, Fin.append_cons]
  rfl

/-- An alternating map of positive degree is determined by its contractions. -/
theorem ext_curryLeft {α β : U [⋀^Fin (n + 1)]→L[ℝ] F} (h : ∀ u, α.curryLeft u = β.curryLeft u) :
    α = β := by
  ext v
  have := congrArg (fun γ : U [⋀^Fin n]→L[ℝ] F => γ (Matrix.vecTail v)) (h (Matrix.vecHead v))
  simpa only [curryLeft_apply_apply, Matrix.cons_head_tail] using this

theorem bidegree_zero_left_apply (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : 0 + p = p)
    (α : U [⋀^Fin p]→L[ℝ] F) (b : Fin 0 → W) :
    bidegree j i h α b = α.compContinuousLinearMap i := by
  ext a
  rw [bidegree_apply_apply, compContinuousLinearMap_apply]
  refine congrArg α (funext fun k => ?_)
  rw [Subsingleton.elim (j ∘ b) Fin.elim0, Fin.elim0_append]
  rfl

/-- The contraction with a vector of `V`. The sign comes from the `q` vectors of `W`. -/
theorem bidegree_curryLeft_right (j : W →L[ℝ] U) (i : V →L[ℝ] U) (h : q + (p + 1) = n + 1)
    (h' : q + p = n) (α : U [⋀^Fin (n + 1)]→L[ℝ] F) (a : V) (b : Fin q → W) :
    bidegree j i h' (α.curryLeft (i a)) b = (-1 : ℝ) ^ q • (bidegree j i h α b).curryLeft a := by
  induction q generalizing n with
  | zero =>
    obtain rfl : p = n := by omega
    ext a'
    rw [bidegree_zero_left_apply, bidegree_zero_left_apply, pow_zero, one_smul,
      compContinuousLinearMap_apply, curryLeft_apply_apply, curryLeft_apply_apply,
      compContinuousLinearMap_apply]
    exact congrArg α (funext fun k => Fin.cases rfl (fun _ => rfl) k)
  | succ q ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨q + p, by omega⟩
    have h1 : b = Matrix.vecCons (Matrix.vecHead b) (Matrix.vecTail b) :=
      (Matrix.cons_head_tail b).symm
    rw [h1, ← curryLeft_apply_apply, ← curryLeft_apply_apply, curryLeft_bidegree _ _ _ (by omega),
      curryLeft_bidegree _ _ _ (by omega), curryLeft_curryLeft_comm, bidegree_neg, neg_apply,
      ih (by omega) (by omega), pow_succ, mul_neg_one, neg_smul]

/-! ### Products with a linear form -/

/-- The component of bidegree `(0, p)` of `ℓ ∧ α` is zero, if `ℓ` is zero on `V`. -/
theorem bidegree_oneWedge_left_zero (j : W →L[ℝ] U) (i : V →L[ℝ] U) {ℓ : U →L[ℝ] ℝ}
    (hℓ : ℓ ∘L i = 0) (h : 0 + p = n + 1) (α : U [⋀^Fin n]→L[ℝ] F) :
    bidegree j i h (oneWedge ℓ α) = 0 := by
  obtain rfl : p = n + 1 := by omega
  ext1 b
  rw [bidegree_zero_left_apply, oneWedge_compContinuousLinearMap, hℓ, zero_oneWedge]
  rfl

/-- The components of `ℓ ∧ α` for a linear form `ℓ` that is zero on `V`. -/
theorem bidegree_oneWedge_left (j : W →L[ℝ] U) (i : V →L[ℝ] U) {ℓ : U →L[ℝ] ℝ} (hℓ : ℓ ∘L i = 0)
    (h : q + 1 + p = n + 1) (h' : q + p = n) (α : U [⋀^Fin n]→L[ℝ] F) :
    bidegree j i h (oneWedge ℓ α) = oneWedge (ℓ ∘L j) (bidegree j i h' α) := by
  induction q generalizing n with
  | zero =>
    refine ext_curryLeft fun b => ?_
    rw [curryLeft_bidegree _ _ _ h', curryLeft_oneWedge_zero]
    cases n with
    | zero => rw [curryLeft_oneWedge_zero, bidegree_smul, ContinuousLinearMap.comp_apply]
    | succ n =>
      rw [curryLeft_oneWedge, bidegree_sub, bidegree_oneWedge_left_zero _ _ hℓ, sub_zero,
        bidegree_smul, ContinuousLinearMap.comp_apply]
  | succ q ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨q + p, by omega⟩
    refine ext_curryLeft fun b => ?_
    rw [curryLeft_bidegree _ _ _ h', curryLeft_oneWedge, curryLeft_oneWedge, bidegree_sub,
      bidegree_smul, ih (by omega) (by omega), curryLeft_bidegree _ _ _ (by omega),
      ContinuousLinearMap.comp_apply]

/-- The components of `ℓ ∧ α` for a linear form `ℓ` that is zero on `W`. -/
theorem bidegree_oneWedge_right (j : W →L[ℝ] U) (i : V →L[ℝ] U) {ℓ : U →L[ℝ] ℝ} (hℓ : ℓ ∘L j = 0)
    (h : q + (p + 1) = n + 1) (h' : q + p = n) (α : U [⋀^Fin n]→L[ℝ] F) (b : Fin q → W) :
    bidegree j i h (oneWedge ℓ α) b = (-1 : ℝ) ^ q • oneWedge (ℓ ∘L i) (bidegree j i h' α b) := by
  induction q generalizing n with
  | zero =>
    obtain rfl : p = n := by omega
    rw [bidegree_zero_left_apply, bidegree_zero_left_apply, oneWedge_compContinuousLinearMap,
      pow_zero, one_smul]
  | succ q ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨q + p, by omega⟩
    have h1 : b = Matrix.vecCons (Matrix.vecHead b) (Matrix.vecTail b) :=
      (Matrix.cons_head_tail b).symm
    have h2 : ℓ (j (Matrix.vecHead b)) = 0 := DFunLike.congr_fun hℓ _
    rw [h1, ← curryLeft_apply_apply, ← curryLeft_apply_apply, curryLeft_bidegree _ _ _ (by omega),
      curryLeft_bidegree _ _ _ (by omega), curryLeft_oneWedge, h2, zero_smul, zero_sub,
      bidegree_neg, neg_apply, ih (by omega) (by omega), pow_succ, mul_neg_one, neg_smul]

/-- The component of bidegree `(q, 0)` of `ℓ ∧ α` is zero, if `ℓ` is zero on `W`. -/
theorem bidegree_oneWedge_right_zero (j : W →L[ℝ] U) (i : V →L[ℝ] U) {ℓ : U →L[ℝ] ℝ}
    (hℓ : ℓ ∘L j = 0) (h : q + 0 = n + 1) (α : U [⋀^Fin n]→L[ℝ] F) :
    bidegree j i h (oneWedge ℓ α) = 0 := by
  obtain rfl : q = n + 1 := by omega
  ext b a
  have h1 : (oneWedge ℓ α).compContinuousLinearMap j = 0 := by
    rw [oneWedge_compContinuousLinearMap, hℓ, zero_oneWedge]
  refine Eq.trans ?_ (DFunLike.congr_fun h1 b)
  rw [bidegree_apply_apply, compContinuousLinearMap_apply]
  refine congrArg _ (funext fun k => ?_)
  rw [Fin.append_right_nil _ _ rfl]
  rfl

/-! ### A form is determined by its components -/

/-- **A form is determined by its components.** -/
theorem eq_zero_of_bidegree {j : W →L[ℝ] U} {i : V →L[ℝ] U} (hs : ∀ u, ∃ w v, u = j w + i v)
    {α : U [⋀^Fin n]→L[ℝ] F} (hα : ∀ q p (h : q + p = n), bidegree j i h α = 0) : α = 0 := by
  induction n with
  | zero =>
    ext u
    have h1 := congrArg (fun γ : W [⋀^Fin 0]→L[ℝ] V [⋀^Fin 0]→L[ℝ] F => γ ![] ![])
      (hα 0 0 rfl)
    refine Eq.trans ?_ h1
    rw [bidegree_apply_apply]
    exact congrArg α (Subsingleton.elim _ _)
  | succ n ih =>
    refine ext_curryLeft fun u => ?_
    obtain ⟨w, v, rfl⟩ := hs u
    have h1 : α.curryLeft (j w) = 0 := ih fun q p h => by
      rw [← curryLeft_bidegree j i (by omega) h, hα]
      rfl
    have h2 : α.curryLeft (i v) = 0 := ih fun q p h => by
      ext1 b
      rw [bidegree_curryLeft_right j i (by omega) h, hα]
      simp
    rw [map_add, h1, h2, add_zero]
    rfl

theorem ext_bidegree {j : W →L[ℝ] U} {i : V →L[ℝ] U} (hs : ∀ u, ∃ w v, u = j w + i v)
    {α β : U [⋀^Fin n]→L[ℝ] F}
    (h : ∀ q p (h : q + p = n), bidegree j i h α = bidegree j i h β) : α = β :=
  sub_eq_zero.1 (eq_zero_of_bidegree hs fun q p hqp => by rw [bidegree_sub, h, sub_self])

/-- **Every family of components occurs**: here for one component, with zero for the others. The
maps `r` and `s` are the projections of `U` to `W` and to `V`. -/
theorem exists_bidegree_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {j : W →L[ℝ] U} {i : V →L[ℝ] U} {r : U →L[ℝ] W} {s : U →L[ℝ] V}
    (hrj : ∀ w, r (j w) = w) (hri : ∀ v, r (i v) = 0) (hsi : ∀ v, s (i v) = v)
    (hsj : ∀ w, s (j w) = 0) (h : q + p = n) (β : W [⋀^Fin q]→L[ℝ] V [⋀^Fin p]→L[ℝ] F) :
    ∃ α : U [⋀^Fin n]→L[ℝ] F, bidegree j i h α = β ∧
      ∀ q' p' (h' : q' + p' = n), q' ≠ q → bidegree j i h' α = 0 := by
  induction q generalizing n with
  | zero =>
    obtain rfl : p = n := by omega
    refine ⟨(β ![]).compContinuousLinearMap s, ?_, fun q' p' h' hq => ?_⟩
    · ext b a
      rw [bidegree_zero_left_apply, compContinuousLinearMap_apply, compContinuousLinearMap_apply,
        Subsingleton.elim b ![]]
      exact congrArg _ (funext fun k => hsi (a k))
    · ext b a
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
      rw [bidegree_apply_apply, compContinuousLinearMap_apply]
      refine (β ![]).map_coord_zero (Fin.cast h' (Fin.castAdd p' 0)) ?_
      rw [Function.comp_apply]
      simp [hsj]
  | succ q ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨q + p, by omega⟩
    let b := stdOrthonormalBasis ℝ W
    choose α h1 h2 using fun k => ih (n := n) (by omega) (β.curryLeft (b k))
    have h3 (k) : (innerSL ℝ (b k) ∘L r) ∘L i = 0 := by
      ext v
      simp [hri]
    have h4 (k) : (innerSL ℝ (b k) ∘L r) ∘L j = innerSL ℝ (b k) := by
      ext w
      simp [hrj]
    refine ⟨(q + 1 : ℝ)⁻¹ • ∑ k, oneWedge (innerSL ℝ (b k) ∘L r) (α k), ?_, fun q' p' h' hq => ?_⟩
    · rw [bidegree_smul, ← bidegreeL_apply, _root_.map_sum]
      simp only [bidegreeL_apply, bidegree_oneWedge_left j i (h3 _) h (by omega : q + p = n), h1,
        h4]
      rw [sum_oneWedge_curryLeft, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    · rw [bidegree_smul, ← bidegreeL_apply, _root_.map_sum]
      simp only [bidegreeL_apply]
      rw [Finset.sum_eq_zero, smul_zero]
      intro k _
      cases q' with
      | zero => exact bidegree_oneWedge_left_zero j i (h3 k) h' _
      | succ q' =>
        rw [bidegree_oneWedge_left j i (h3 k) h' (by omega : q' + p' = n), h2 k q' p' _ (by omega),
          oneWedge_zero]

end ContinuousAlternatingMap

section fibre

open ContinuousAlternatingMap

variable {U V W F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {n p q : ℕ} {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F]

/-- The component of bidegree `(q, p)`, as a form with values in the space `FormFibre V F p` with
the norm `formNorm`. -/
noncomputable def fibreBidegree (j : W →ₗᵢ[ℝ] U) (i : V →ₗᵢ[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) : W [⋀^Fin q]→L[ℝ] FormFibre V F p :=
  ((FormFibre.equivL V F p).symm : (V [⋀^Fin p]→L[ℝ] F) →L[ℝ] FormFibre V F p)
    |>.compContinuousAlternatingMap
      (bidegree j.toContinuousLinearMap i.toContinuousLinearMap h α)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem fibreBidegree_apply (j : W →ₗᵢ[ℝ] U) (i : V →ₗᵢ[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) (b : Fin q → W) : fibreBidegree j i h α b =
      bidegree j.toContinuousLinearMap i.toContinuousLinearMap h α b := rfl

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem norm_fibreBidegree_apply (j : W →ₗᵢ[ℝ] U) (i : V →ₗᵢ[ℝ] U) (h : q + p = n)
    (α : U [⋀^Fin n]→L[ℝ] F) (b : Fin q → W) : ‖fibreBidegree j i h α b‖ =
      formNorm (bidegree j.toContinuousLinearMap i.toContinuousLinearMap h α b) :=
  FormFibre.norm_eq_formNorm _

private theorem succ_mul_formNorm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (α : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    (n + 1 : ℝ) * formNorm α ^ 2 = ∑ k, formNorm (α.curryLeft (b k)) ^ 2 := by
  simpa only [formInner_self, RCLike.ofReal_real_eq_id, id] using
    succ_mul_formInner (𝕜 := ℝ) b α α

omit [FiniteDimensional ℝ U] in
private theorem succ_mul_fibreBidegree_left (j : W →ₗᵢ[ℝ] U) (i : V →ₗᵢ[ℝ] U)
    (h : q + 1 + p = n + 1) (h' : q + p = n) (α : U [⋀^Fin (n + 1)]→L[ℝ] F) :
    (q + 1 : ℝ) * formNorm (fibreBidegree j i h α) ^ 2 = ∑ k, formNorm
      (fibreBidegree j i h' (α.curryLeft (j (stdOrthonormalBasis ℝ W k)))) ^ 2 := by
  rw [succ_mul_formNorm_sq (stdOrthonormalBasis ℝ W)]
  refine Finset.sum_congr rfl fun k _ => congrArg (formNorm · ^ 2) ?_
  ext1 b
  exact congrArg (fun γ : W [⋀^Fin q]→L[ℝ] V [⋀^Fin p]→L[ℝ] F => γ b)
    (curryLeft_bidegree j.toContinuousLinearMap i.toContinuousLinearMap h h' α _)

omit [FiniteDimensional ℝ U] in
private theorem succ_mul_fibreBidegree_right (j : W →ₗᵢ[ℝ] U) (i : V →ₗᵢ[ℝ] U)
    (h : q + (p + 1) = n + 1) (h' : q + p = n) (α : U [⋀^Fin (n + 1)]→L[ℝ] F) :
    (p + 1 : ℝ) * formNorm (fibreBidegree j i h α) ^ 2 = ∑ k, formNorm
      (fibreBidegree j i h' (α.curryLeft (i (stdOrthonormalBasis ℝ V k)))) ^ 2 := by
  simp only [formNorm_sq_eq ℝ (stdOrthonormalBasis ℝ W), ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  simp only [FormFibre.norm_eq_formNorm]
  refine (succ_mul_formNorm_sq (F := F) (stdOrthonormalBasis ℝ V) (bidegree
    j.toContinuousLinearMap i.toContinuousLinearMap h α (stdOrthonormalBasis ℝ W ∘ l))).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have := bidegree_curryLeft_right j.toContinuousLinearMap i.toContinuousLinearMap h h' α
    (stdOrthonormalBasis ℝ V k) (stdOrthonormalBasis ℝ W ∘ l)
  refine Eq.trans ?_ (congrArg (formNorm · ^ 2) this).symm
  rw [formNorm_smul]
  simp

/-- **The norm of a form on an orthogonal sum**: `|α|² = ∑ |α (q, p)|²`. -/
theorem formNorm_sq_eq_sum_bidegree {j : W →ₗᵢ[ℝ] U} {i : V →ₗᵢ[ℝ] U}
    (hji : ∀ w v, ⟪j w, i v⟫_ℝ = 0) (hs : ∀ u, ∃ w v, u = j w + i v) (α : U [⋀^Fin n]→L[ℝ] F) :
    formNorm α ^ 2 = ∑ x : Finset.antidiagonal n,
      formNorm (fibreBidegree j i (Finset.mem_antidiagonal.1 x.2) α) ^ 2 := by
  let g (n : ℕ) (α : U [⋀^Fin n]→L[ℝ] F) (x : ℕ × ℕ) : ℝ :=
    if h : x.1 + x.2 = n then formNorm (fibreBidegree j i h α) ^ 2 else 0
  have hg {n : ℕ} {x : ℕ × ℕ} (h : x.1 + x.2 = n) (α : U [⋀^Fin n]→L[ℝ] F) :
      g n α x = formNorm (fibreBidegree j i h α) ^ 2 := dite_eq_left h
  have h1 (n : ℕ) (α : U [⋀^Fin n]→L[ℝ] F) : ∑ x : Finset.antidiagonal n,
      formNorm (fibreBidegree j i (Finset.mem_antidiagonal.1 x.2) α) ^ 2 =
        ∑ x ∈ Finset.antidiagonal n, g n α x := by
    rw [← Finset.sum_coe_sort (Finset.antidiagonal n)]
    exact Finset.sum_congr rfl fun x _ => (hg (Finset.mem_antidiagonal.1 x.2) α).symm
  let w := stdOrthonormalBasis ℝ W
  let v := stdOrthonormalBasis ℝ V
  have horth : Orthonormal ℝ (Sum.elim (j ∘ w) (i ∘ v)) := by
    refine ⟨?_, ?_⟩
    · rintro (k | k)
      · simp [w.orthonormal.1 k]
      · simp [v.orthonormal.1 k]
    · rintro (k | k) (l | l) hkl
      · simpa using w.orthonormal.2 (fun h => hkl (congrArg Sum.inl h))
      · exact hji _ _
      · exact (real_inner_comm _ _).trans (hji _ _)
      · simpa using v.orthonormal.2 (fun h => hkl (congrArg Sum.inr h))
  let b : OrthonormalBasis _ ℝ U := OrthonormalBasis.mk horth <| by
    rintro u -
    obtain ⟨w', v', rfl⟩ := hs u
    rw [← w.sum_repr w', ← v.sum_repr v', _root_.map_sum, _root_.map_sum]
    simp only [LinearIsometry.map_smul]
    exact add_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, rfl⟩))
      (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩))
  rw [h1]
  induction n with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hg (n := 0) (x := (0, 0)) rfl, formNorm_of_isEmpty]
    have h2 := (FormFibre.norm_eq_formNorm (fibreBidegree j i (rfl : 0 + 0 = 0) α ![])).trans
      (formNorm_of_isEmpty (F := F) _)
    refine congrArg (· ^ 2) (Eq.trans ?_ ((formNorm_of_isEmpty _).trans h2).symm)
    refine Eq.trans ?_ (congrArg norm (bidegree_apply_apply j.toContinuousLinearMap
      i.toContinuousLinearMap (rfl : 0 + 0 = 0) α ![] ![])).symm
    exact congrArg (‖α ·‖) (Subsingleton.elim _ _)
  | succ n ih =>
    have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ h2 ?_
    have h3 : (n + 1 : ℝ) * ∑ x ∈ Finset.antidiagonal (n + 1), g (n + 1) α x =
        ∑ x ∈ Finset.antidiagonal (n + 1), (x.1 : ℝ) * g (n + 1) α x +
          ∑ x ∈ Finset.antidiagonal (n + 1), (x.2 : ℝ) * g (n + 1) α x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← add_mul]
      congr 1
      exact_mod_cast (Finset.mem_antidiagonal.1 hx).symm
    rw [h3, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
      succ_mul_formNorm_sq b, Fintype.sum_sum_type]
    simp only [CharP.cast_eq_zero, zero_mul, zero_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_congr rfl fun k _ => ih (α.curryLeft (b (Sum.inl k))), Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.1 hx
      rw [hg (x := (x.1 + 1, x.2)) (by omega : x.1 + 1 + x.2 = n + 1)]
      simp only [hg hx']
      push_cast
      rw [succ_mul_fibreBidegree_left j i _ hx']
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [b, w]
    · rw [Finset.sum_congr rfl fun k _ => ih (α.curryLeft (b (Sum.inr k))), Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.1 hx
      rw [hg (x := (x.1, x.2 + 1)) (by omega : x.1 + (x.2 + 1) = n + 1)]
      simp only [hg hx']
      push_cast
      rw [succ_mul_fibreBidegree_right j i _ hx']
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [b, v]

open ContinuousLinearMap (adjoint)

variable (𝕜 F n) in
/-- **The components of a form on an orthogonal sum**, as an isometry: the forms of degree `n` on
`U = W ⊕ V` are the families of forms of degree `q` on `W` with values in the forms of degree `p`
on `V`, for `q + p = n`. -/
noncomputable def fibreBidegreeEquiv (j : W →ₗᵢ[ℝ] U) (i : V →ₗᵢ[ℝ] U)
    (hji : ∀ w v, ⟪j w, i v⟫_ℝ = 0) (hs : ∀ u, ∃ w v, u = j w + i v) : FormFibre U F n ≃ₗᵢ[𝕜]
      PiLp 2 fun x : Finset.antidiagonal n => FormFibre W (FormFibre V F x.1.2) x.1.1 :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun α => WithLp.toLp 2 fun x =>
        fibreBidegree j i (Finset.mem_antidiagonal.1 x.2) α
      map_add' := fun α β => rfl
      map_smul' := fun c α => rfl
      norm_map' := fun α => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, FormFibre.norm_eq_formNorm]
        exact ((formNorm_sq_eq_sum_bidegree hji hs α).trans (Finset.sum_congr rfl fun x _ =>
          congrArg (· ^ 2) (FormFibre.norm_eq_formNorm _).symm)).symm } fun β => by
    have h1 (w : W) (v : V) : ⟪i v, j w⟫_ℝ = 0 := (real_inner_comm _ _).trans (hji w v)
    choose α h2 h3 using fun x : Finset.antidiagonal n => exists_bidegree_eq
      (j := j.toContinuousLinearMap) (i := i.toContinuousLinearMap)
      (r := adjoint j.toContinuousLinearMap) (s := adjoint i.toContinuousLinearMap)
      (fun w => ext_inner_right ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_left])
      (fun v => ext_inner_right ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_left, h1])
      (fun v => ext_inner_right ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_left])
      (fun w => ext_inner_right ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_left, hji])
      (Finset.mem_antidiagonal.1 x.2)
      ((FormFibre.equivL V F x.1.2 : FormFibre V F x.1.2 →L[ℝ] V [⋀^Fin x.1.2]→L[ℝ] F)
        |>.compContinuousAlternatingMap (β x))
    refine ⟨∑ x, α x, PiLp.ext fun x => ?_⟩
    have h4 := h2 x
    replace h4 : bidegree j.toContinuousLinearMap i.toContinuousLinearMap
        (Finset.mem_antidiagonal.1 x.2) (∑ x, α x) =
          ((FormFibre.equivL V F x.1.2 : FormFibre V F x.1.2 →L[ℝ] V [⋀^Fin x.1.2]→L[ℝ] F)
            |>.compContinuousAlternatingMap (β x)) := by
      rw [← bidegreeL_apply, _root_.map_sum, Finset.sum_eq_single x]
      · exact h4
      · intro y _ hy
        refine h3 y _ _ _ fun h => hy (Subtype.ext (Prod.ext h.symm ?_))
        have h5 := Finset.mem_antidiagonal.1 x.2
        have h6 := Finset.mem_antidiagonal.1 y.2
        omega
      · exact fun h => (h (Finset.mem_univ x)).elim
    refine ContinuousAlternatingMap.ext fun b => ?_
    exact congrArg (fun γ : W [⋀^Fin x.1.1]→L[ℝ] V [⋀^Fin x.1.2]→L[ℝ] F => γ b) h4

theorem fibreBidegreeEquiv_apply (j : W →ₗᵢ[ℝ] U) (i : V →ₗᵢ[ℝ] U)
    (hji : ∀ w v, ⟪j w, i v⟫_ℝ = 0) (hs : ∀ u, ∃ w v, u = j w + i v) (α : FormFibre U F n)
    (x : Finset.antidiagonal n) : fibreBidegreeEquiv F n 𝕜 j i hji hs α x =
      fibreBidegree j i (Finset.mem_antidiagonal.1 x.2) α := rfl

end fibre
