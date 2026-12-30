/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Moments
import Geomlib.Forms.Wedge

/-!
# The wedge product of forms on two factors

Let `η` be a form of degree `q` on `E'` and `u` a form of degree `p` on `E`. The form
`pr₁^* η ∧ pr₂^* u` on `E' × E` has only one component that is not zero, of bidegree `(q, p)`, and
its value there is `η(b) u(a)`, with the constant 1 and without a sign.

## Main results

* `ContinuousAlternatingMap.wedge_fst_snd_prodTuple`: the value on the vectors
  `(b₁, 0), …, (b_q, 0), (0, a₁), …, (0, a_p)`.
* `ContinuousAlternatingMap.wedge_fst_snd_prodTuple_of_ne`: the other components are zero.
-/

variable {E' E F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n p q p' q' : ℕ}

omit [NormedSpace ℝ E'] [NormedSpace ℝ E] in
/-- The tuple `prodTuple` with one more vector of the first factor. -/
theorem prodTuple_succ (h : q + 1 + p = n + 1) (h' : q + p = n) (b : Fin (q + 1) → E')
    (a : Fin p → E) :
    prodTuple h b a = Matrix.vecCons ((b 0, 0) : E' × E) (prodTuple h' (Fin.tail b) a) := by
  subst h'
  refine funext fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact Fin.append_left (fun i => ((b i, 0) : E' × E)) (fun i => ((0, a i) : E' × E)) 0
  · rw [Matrix.cons_val_succ]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · refine (Fin.append_left (fun i => ((b i, 0) : E' × E)) (fun i => ((0, a i) : E' × E))
        i.succ).trans (Fin.append_left (fun i => ((Fin.tail b i, 0) : E' × E))
          (fun i => ((0, a i) : E' × E)) i).symm
    · refine Eq.trans ?_ (Fin.append_right (fun i => ((Fin.tail b i, 0) : E' × E))
          (fun i => ((0, a i) : E' × E)) i).symm
      refine Eq.trans (congrArg (Fin.append (fun i => ((b i, 0) : E' × E))
        (fun i => ((0, a i) : E' × E))) (Fin.ext ?_)) (Fin.append_right
          (fun i => ((b i, 0) : E' × E)) (fun i => ((0, a i) : E' × E)) i)
      simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
      lia

namespace ContinuousAlternatingMap

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- A form on the first factor, on a tuple with a vector of the second factor. -/
theorem compContinuousLinearMap_fst_prodTuple (h : q + p = n) (hp : p ≠ 0)
    (η : E' [⋀^Fin n]→L[ℝ] F) (b : Fin q → E') (a : Fin p → E) :
    η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E) (prodTuple h b a) = 0 := by
  subst h
  refine η.map_coord_zero (Fin.natAdd q ⟨0, Nat.pos_of_ne_zero hp⟩) ?_
  exact congrArg Prod.fst (Fin.append_right (fun i => ((b i, 0) : E' × E)) _ _)

theorem compContinuousLinearMap_snd_prodTuple (h : q + p = n) (hq : q ≠ 0)
    (u : E [⋀^Fin n]→L[ℝ] F) (b : Fin q → E') (a : Fin p → E) :
    u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E) (prodTuple h b a) = 0 := by
  subst h
  refine u.map_coord_zero (Fin.castAdd p ⟨0, Nat.pos_of_ne_zero hq⟩) ?_
  exact congrArg Prod.snd (Fin.append_left (fun i => ((b i, 0) : E' × E))
    (fun i => ((0, a i) : E' × E)) ⟨0, Nat.pos_of_ne_zero hq⟩)

/-- One more vector of the first factor goes into the first form. -/
private theorem wedge_fst_snd_succ (η : E' [⋀^Fin (q + 1)]→L[ℝ] 𝕜) (u : E [⋀^Fin p]→L[ℝ] F)
    (h : q' + 1 + p' = p + q + 1) (h' : q' + p' = p + q) (b : Fin (q' + 1) → E') (a : Fin p' → E) :
    wedge (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E))
        (u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E)) (prodTuple h b a) =
      wedge ((η.curryLeft (b 0)).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E))
        (u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E))
        (prodTuple h' (Fin.tail b) a) := by
  have h1 : (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E)).curryLeft (b 0, 0) =
      (η.curryLeft (b 0)).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E) := by
    ext v
    refine congrArg η (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [prodTuple_succ h h']
  change (wedge (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E))
    (u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E))).curryLeft (b 0, 0) _ = _
  cases p with
  | zero =>
    rw [curryLeft_apply_apply]
    refine (wedge_zero_right_apply (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E))
      (u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E)) _).trans
        (Eq.trans ?_ (wedge_zero_right_apply _ _ _).symm)
    refine congrArg (fun c : 𝕜 => c • _) (congrArg η (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  | succ p =>
    have h2 : (u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E)).curryLeft (b 0, 0) =
        0 := by
      ext v
      exact u.map_coord_zero 0 rfl
    rw [curryLeft_wedge, h1, h2, wedge_zero, (castDegree _).map_zero, smul_zero,
      add_zero]

/-- **The component of bidegree `(q, p)` of `pr₁^* η ∧ pr₂^* u`** is `η(b) u(a)`. -/
theorem wedge_fst_snd_prodTuple : ∀ {q : ℕ} (h : q + p = p + q) (η : E' [⋀^Fin q]→L[ℝ] 𝕜)
    (u : E [⋀^Fin p]→L[ℝ] F) (b : Fin q → E') (a : Fin p → E),
    wedge (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E))
      (u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E)) (prodTuple h b a) = η b • u a
  | 0, h, η, u, b, a => by
    rw [wedge_zero_left, _root_.smul_apply]
    refine congrArg₂ _ (congrArg η (Subsingleton.elim _ _)) (congrArg u (funext fun i => ?_))
    refine Eq.trans ?_ (congrArg Prod.snd (Fin.append_right (fun i => ((b i, 0) : E' × E))
      (fun i => ((0, a i) : E' × E)) i))
    exact congrArg (fun k => (Fin.append (fun i => ((b i, 0) : E' × E))
      (fun i => ((0, a i) : E' × E)) k).2) (Fin.ext (by simp))
  | q + 1, h, η, u, b, a => by
    rw [wedge_fst_snd_succ η u h (by lia), wedge_fst_snd_prodTuple]
    exact congrArg (· • u a) (congrArg η (Fin.cons_self_tail b))

/-- The other components are zero. -/
theorem wedge_fst_snd_prodTuple_of_ne : ∀ {q q' : ℕ} (h : q' + p' = p + q) (_ : q' ≠ q)
    (η : E' [⋀^Fin q]→L[ℝ] 𝕜) (u : E [⋀^Fin p]→L[ℝ] F) (b : Fin q' → E') (a : Fin p' → E),
    wedge (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E))
      (u.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E)) (prodTuple h b a) = 0
  | 0, q', h, hq, η, u, b, a => by
    rw [wedge_zero_left, _root_.smul_apply, compContinuousLinearMap_snd_prodTuple h hq, smul_zero]
  | q + 1, 0, h, _, η, u, b, a => by
    refine (wedge_succ_apply _ _ _).trans ?_
    refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (smul_zero _)
    have h1 : (η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E)).curryLeft
        (prodTuple h b a i) = 0 := by
      ext v
      refine η.map_coord_zero 0 ?_
      exact Fin.addCases (motive := fun k => (Fin.append (fun i => ((b i, 0) : E' × E))
        (fun i => ((0, a i) : E' × E)) k).1 = 0) (fun k => k.elim0)
          (fun k => congrArg Prod.fst (Fin.append_right _ _ k)) (Fin.cast h.symm i)
    rw [h1, zero_wedge, zero_apply, smul_zero]
  | q + 1, q' + 1, h, hq, η, u, b, a => by
    rw [wedge_fst_snd_succ η u h (by lia),
      wedge_fst_snd_prodTuple_of_ne _ (fun h => hq (congrArg _ h))]

end ContinuousAlternatingMap
