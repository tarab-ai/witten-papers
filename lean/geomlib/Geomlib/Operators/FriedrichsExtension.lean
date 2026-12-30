/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Form

/-!
# The Friedrichs extension of a semibounded operator

Let `S` be a symmetric operator on a Hilbert space `H` with a dense domain and
`c ‖x‖² ≤ ⟪S x, x⟫` (`LinearPMap.IsSemibounded`). The form `⟪S x, y⟫` is closable
(`LinearPMap.IsSemibounded.isClosable_form`). **The Friedrichs extension** of `S` is the operator of
the closure of this form (`LinearPMap.IsSemibounded.friedrichs`).

## Main results

* `LinearPMap.IsSemibounded.isSelfAdjoint_friedrichs`, `LinearPMap.IsSemibounded.le_friedrichs`: it
  is a self-adjoint extension of `S`, with the same lower bounds
  (`LinearPMap.IsSemibounded.le_re_inner_friedrichs`).
* `LinearPMap.IsSemibounded.eq_friedrichs`: it is the only self-adjoint extension whose domain is
  contained in the domain of the closed form.
* `LinearPMap.IsSemibounded.friedrichs_eq_closure`: if `S` is essentially self-adjoint, then it is
  the closure of `S`.
* `LinearPMap.IsSemibounded.friedrichs_eq_adjointCompSelf`: if `S` is a restriction of `T† T` to a
  core of the closed operator `T`, then it is `T† T`.
* `LinearPMap.IsSemibounded.friedrichs_eq_self`,
  `SemiboundedForm.IsClosed.closure_form_operator`: the closed forms with a dense domain correspond
  to the semibounded self-adjoint operators, by `q ↦ q.operator`.

## References

* T. Kato, *Perturbation theory for linear operators*, VI, §2.
* M. Reed, B. Simon, *Methods of modern mathematical physics II*, Theorem X.23.
-/

open Filter Topology
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

namespace LinearPMap

/-- **Semibounded operators**: symmetric, with `c ‖x‖² ≤ ⟪S x, x⟫` for a real number `c`. -/
structure IsSemibounded (S : H →ₗ.[𝕜] H) : Prop where
  symm : S.IsFormalAdjoint S
  bddBelow : ∃ c : ℝ, ∀ x : S.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜

namespace IsSemibounded

variable {S A : H →ₗ.[𝕜] H}

/-- **The form `⟪S x, y⟫`** of a semibounded operator, on the domain of the operator. -/
noncomputable def form (hS : S.IsSemibounded) : SemiboundedForm 𝕜 H where
  domain := S.domain
  toFun := LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (.id 𝕜) (fun x y => ⟪S x, y⟫_𝕜)
    (fun x x' y => by rw [S.map_add, inner_add_left])
    (fun c x y => by rw [S.map_smul, inner_smul_left, smul_eq_mul])
    (fun x y y' => by rw [Submodule.coe_add, inner_add_right])
    (fun c x y => by rw [Submodule.coe_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul])
  isSymm := ⟨fun x y => (inner_conj_symm _ _).trans (hS.symm y x).symm⟩
  bddBelow := hS.bddBelow

theorem form_apply (hS : S.IsSemibounded) (x y : S.domain) : hS.form x y = ⟪S x, y⟫_𝕜 := rfl

/-- **The form of a semibounded operator is closable.** -/
theorem isClosable_form (hS : S.IsSemibounded) : hS.form.IsClosable := by
  intro (u : ℕ → S.domain) hu h
  obtain ⟨c, hc⟩ := hS.form.exists_isShift
  -- the limit `v` of the sequence in the completion for the norm of the form
  have h1 := (SemiboundedForm.tendsto_norm_toFormSpace_iff hc).2
    ⟨SemiboundedForm.tendsto_norm_sub (q := hS.form) hu, h⟩
  have h2 : CauchySeq fun n => SemiboundedForm.toLinearPMap hc (u n) :=
    SemiboundedForm.cauchySeq_iff_tendsto_norm.2
      (h1.congr fun m => (SemiboundedForm.norm_toLinearPMap_sub hc _ _).symm)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h2
  -- it is orthogonal to the domain of `S`, because `⟪uₙ, S y⟫ → 0`
  have h3 (y : S.domain) : ⟪v, SemiboundedForm.toLinearPMap hc y⟫_𝕜 = 0 := by
    refine tendsto_nhds_unique (hv.inner (𝕜 := 𝕜) tendsto_const_nhds) ?_
    have h4 := (hu.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := S y))).add
      ((hu.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := (y : H)))).const_mul (c : 𝕜))
    rw [inner_zero_left, inner_zero_left, mul_zero, add_zero] at h4
    refine h4.congr fun n => ?_
    rw [← hS.symm]
    exact (SemiboundedForm.inner_toLinearPMap hc (u n) y).symm
  have h5 : v = 0 := by
    refine (UniformSpace.Completion.denseRange_coe).eq_zero_of_inner_left (𝕜 := 𝕜) ?_
    exact h3
  rw [h5, tendsto_zero_iff_norm_tendsto_zero] at hv
  exact ((SemiboundedForm.tendsto_norm_toFormSpace_iff hc).1 (hv.congr fun n =>
    UniformSpace.Completion.norm_coe _)).2

/-- **The Friedrichs extension** of a semibounded operator with a dense domain: the operator of the
closure of its form. -/
noncomputable def friedrichs (hS : S.IsSemibounded) : H →ₗ.[𝕜] H := hS.form.closure.operator

theorem dense_domain_closure_form (hS : S.IsSemibounded) (hd : Dense (S.domain : Set H)) :
    Dense (hS.form.closure.domain : Set H) :=
  hd.mono hS.form.isRestriction_closure.1

variable [CompleteSpace H]

/-- **The Friedrichs extension is self-adjoint.** -/
theorem isSelfAdjoint_friedrichs (hS : S.IsSemibounded) (hd : Dense (S.domain : Set H)) :
    IsSelfAdjoint hS.friedrichs :=
  hS.isClosable_form.isClosed_closure.isSelfAdjoint_operator (hS.dense_domain_closure_form hd)

omit [CompleteSpace H] in
/-- For the equation `q(x, y) = ⟪w, y⟫` it is enough to take `y` in the domain of `S`. -/
private theorem mem_graph_friedrichs (hS : S.IsSemibounded) (hd : Dense (S.domain : Set H))
    {x : hS.form.closure.domain} {w : H}
    (h : ∀ y : S.domain, hS.form.closure x (Submodule.inclusion hS.form.isRestriction_closure.1 y) =
      ⟪w, y⟫_𝕜) : ((x : H), w) ∈ hS.friedrichs.graph := by
  refine (SemiboundedForm.mem_graph_operator_iff (hS.dense_domain_closure_form hd)).2
    ⟨x.2, fun y => ?_⟩
  obtain ⟨u, h1, h2⟩ := hS.isClosable_form.exists_seq y
  have h3 := SemiboundedForm.tendsto_apply (q := hS.form.closure) (u := fun _ : ℕ => x)
    (v := fun n => Submodule.inclusion hS.form.isRestriction_closure.1 (u n)) (x := x) (y := y)
      tendsto_const_nhds (by simp) h1 h2
  exact tendsto_nhds_unique h3 ((tendsto_const_nhds.inner h1).congr fun n => (h (u n)).symm)

omit [CompleteSpace H] in
/-- **The Friedrichs extension is an extension.** -/
theorem le_friedrichs (hS : S.IsSemibounded) (hd : Dense (S.domain : Set H)) :
    S ≤ hS.friedrichs := by
  refine le_of_le_graph fun z hz => ?_
  obtain ⟨x, hx1, hx2⟩ := (mem_graph_iff _).1 hz
  have h1 := hS.mem_graph_friedrichs hd
    (x := Submodule.inclusion hS.form.isRestriction_closure.1 x) (w := S x)
    fun y => hS.form.isRestriction_closure.2 x y
  rw [show z = ((x : H), S x) from Prod.ext hx1.symm hx2.symm]
  exact h1

/-- **The Friedrichs extension has the same lower bounds.** -/
theorem le_re_inner_friedrichs (hS : S.IsSemibounded) (hd : Dense (S.domain : Set H)) {c : ℝ}
    (hc : ∀ x : S.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜) (x : hS.friedrichs.domain) :
    c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪hS.friedrichs x, x⟫_𝕜 :=
  (hS.isClosable_form.isClosed_closure.isLowerBound_iff_operator
    (hS.dense_domain_closure_form hd)).1 (hS.isClosable_form.isLowerBound_closure_iff.2 hc) x

omit [CompleteSpace H] in
theorem domain_friedrichs_le (hS : S.IsSemibounded) :
    hS.friedrichs.domain ≤ hS.form.closure.domain :=
  SemiboundedForm.domain_operator_le

/-- **Uniqueness.** The Friedrichs extension is the only self-adjoint extension whose domain is
contained in the domain of the closure of the form. -/
theorem eq_friedrichs (hS : S.IsSemibounded) (hd : Dense (S.domain : Set H))
    (hA : IsSelfAdjoint A) (hSA : S ≤ A) (h : A.domain ≤ hS.form.closure.domain) :
    A = hS.friedrichs := by
  have hd' := hS.dense_domain_closure_form hd
  have h1 : A ≤ hS.friedrichs := by
    refine le_of_le_graph fun z hz => ?_
    obtain ⟨x, hx1, hx2⟩ := (mem_graph_iff _).1 hz
    rw [show z = ((x : H), A x) from Prod.ext hx1.symm hx2.symm]
    refine hS.mem_graph_friedrichs hd (x := ⟨x, h x.2⟩) fun y => ?_
    -- `q(x, y) = ⟪x, S y⟫ = ⟪A x, y⟫`
    have h2 := (SemiboundedForm.mem_graph_operator_iff hd').1
      (le_graph_of_le (hS.le_friedrichs hd) (S.mem_graph y))
    rw [← SemiboundedForm.conj_apply]
    refine (congrArg (starRingEnd 𝕜) (h2.2 ⟨x, h x.2⟩)).trans ?_
    rw [inner_conj_symm, hSA.2 (x := y) (y := ⟨y, hSA.1 y.2⟩) rfl]
    exact (hA.isEssentiallySelfAdjoint.isFormalAdjoint x ⟨y, hSA.1 y.2⟩).symm
  rw [hA.isEssentiallySelfAdjoint.eq_closure (hS.isSelfAdjoint_friedrichs hd) h1, hA.closure_eq]

/-- If `S` is essentially self-adjoint, then the Friedrichs extension is the closure of `S`. -/
theorem friedrichs_eq_closure (hS : S.IsSemibounded) (hd : Dense (S.domain : Set H))
    (h : S.IsEssentiallySelfAdjoint) : hS.friedrichs = S.closure :=
  h.eq_closure (hS.isSelfAdjoint_friedrichs hd) (hS.le_friedrichs hd)

/-- **The converse of the first representation theorem.** Every semibounded self-adjoint operator is
the operator of a closed form, the closure of `⟪S x, y⟫`. -/
theorem friedrichs_eq_self (hS : S.IsSemibounded) (h : IsSelfAdjoint S) :
    hS.friedrichs = S := by
  rw [hS.friedrichs_eq_closure h.dense_domain h.isEssentiallySelfAdjoint, h.closure_eq]

/-- **The Friedrichs extension of a restriction of `T† T`** to a core of `T` is `T† T`. -/
theorem friedrichs_eq_adjointCompSelf [CompleteSpace K] (hS : S.IsSemibounded) {T : H →ₗ.[𝕜] K}
    (hT : T.IsClosed) (hd : Dense (S.domain : Set H)) (hST : S ≤ T.adjointCompSelf)
    (hcore : T.HasCore S.domain) : hS.friedrichs = T.adjointCompSelf := by
  have hle : S.domain ≤ T.domain := hcore.le_domain
  have hd' : Dense (T.domain : Set H) := hd.mono hle
  have h1 (x y : S.domain) : ⟪T ⟨x, hle x.2⟩, T ⟨y, hle y.2⟩⟫_𝕜 = ⟪S x, y⟫_𝕜 := by
    rw [hST.2 (x := x) (y := ⟨x, hST.1 x.2⟩) rfl]
    exact (inner_adjointCompSelf hd' ⟨x, hST.1 x.2⟩ ⟨y, hle y.2⟩).symm
  have hp := SemiboundedForm.isClosed_ofLinearPMap_iff.2 hT
  have hres : hS.form.IsRestriction (SemiboundedForm.ofLinearPMap T) := ⟨hle, h1⟩
  have h2 : hS.form.closure = SemiboundedForm.ofLinearPMap T := by
    refine (hS.isClosable_form.closure_isRestriction hp hres).antisymm
      (hS.isClosable_form.isClosed_closure.isRestriction_of_exists_seq (D := S.domain)
        hS.form.isRestriction_closure.1 (fun x y x' y' hx hy hxx' hyy' => ?_) fun x => ?_)
    · obtain rfl : Submodule.inclusion hS.form.isRestriction_closure.1 ⟨x, hx⟩ = x' :=
        Subtype.ext hxx'
      obtain rfl : Submodule.inclusion hS.form.isRestriction_closure.1 ⟨y, hy⟩ = y' :=
        Subtype.ext hyy'
      exact (hS.form.isRestriction_closure.2 ⟨x, hx⟩ ⟨y, hy⟩).trans (h1 ⟨x, hx⟩ ⟨y, hy⟩).symm
    · obtain ⟨u, hu, h3, h4⟩ := (hasCore_iff_exists_seq hT hle).1 hcore x
      refine ⟨u, hu, h3, SemiboundedForm.tendsto_quad_ofLinearPMap_iff.2 ?_⟩
      exact (tendsto_sub_nhds_zero_iff.2 h4).congr fun n => (LinearPMap.map_sub _ _ _).symm
  rw [friedrichs, h2, SemiboundedForm.operator_ofLinearPMap hd']

end IsSemibounded

/-- A restriction of `T† T` is semibounded, with the lower bound `0`. -/
theorem isSemibounded_of_le_adjointCompSelf [CompleteSpace H] [CompleteSpace K]
    {S : H →ₗ.[𝕜] H} {T : H →ₗ.[𝕜] K} (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (hS : S ≤ T.adjointCompSelf) : S.IsSemibounded := by
  have h1 (u : S.domain) := hS.2 (x := u) (y := ⟨u, hS.1 u.2⟩) rfl
  refine ⟨fun u v => ?_, 0, fun u => ?_⟩
  · rw [h1, h1]
    exact (isSelfAdjoint_adjointCompSelf hT hd).isEssentiallySelfAdjoint.isFormalAdjoint
      ⟨u, hS.1 u.2⟩ ⟨v, hS.1 v.2⟩
  · have h2 := inner_adjointCompSelf hd ⟨u, hS.1 u.2⟩ ⟨u, domain_adjointCompSelf_le (hS.1 u.2)⟩
    rw [zero_mul, h1]
    exact (inner_self_nonneg (𝕜 := 𝕜)).trans (congrArg RCLike.re h2).ge

/-! ### Closed forms and self-adjoint operators -/

theorem _root_.SemiboundedForm.IsClosed.isSemibounded_operator [CompleteSpace H]
    {q : SemiboundedForm 𝕜 H} (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) :
    q.operator.IsSemibounded where
  symm := (hq.isSelfAdjoint_operator hd).isEssentiallySelfAdjoint.isFormalAdjoint
  bddBelow := by
    obtain ⟨c, hc⟩ := q.bddBelow
    exact ⟨c, (hq.isLowerBound_iff_operator hd).1 hc⟩

/-- **Closed forms with a dense domain correspond to semibounded self-adjoint operators**: the form
of the operator of `q` has the closure `q`. The other half is
`LinearPMap.IsSemibounded.friedrichs_eq_self`. -/
theorem _root_.SemiboundedForm.IsClosed.closure_form_operator [CompleteSpace H]
    {q : SemiboundedForm 𝕜 H} (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) :
    (hq.isSemibounded_operator hd).form.closure = q := by
  have hA := hq.isSelfAdjoint_operator hd
  have hS := hq.isSemibounded_operator hd
  exact hS.isClosable_form.isClosed_closure.eq_of_operator_eq hq
    (hS.dense_domain_closure_form hA.dense_domain) hd (hS.friedrichs_eq_self hA)

end LinearPMap
