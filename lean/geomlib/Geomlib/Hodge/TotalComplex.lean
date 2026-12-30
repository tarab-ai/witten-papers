/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Graph

/-!
# Products of Hilbert complexes: homotopies

A complex of Hilbert spaces is given here by its spaces `H p` and by linear relations
`d p : Submodule 𝕜 (H p × H (p + 1))`, the graph of the differential in degree `p`. The space `E q`
of a second complex, with the relation `D q`, need not have a norm.

An element `θ` of degree `(q, p)` of the product of `E` and `H` is given by its *slices*
`w ↦ ⟨w, θ⟩`, a conjugate linear map from `H p` to `E q`. The total differential
`(D θ) (q, p) = d_E (θ (q - 1, p)) + (-1) ^ q d_H (θ (q, p - 1))` is defined by its slices at the
elements `w` of the domain of the adjoint of `d_H`. So neither of the two terms has to exist alone,
and no tensor product of Hilbert spaces is used.

## Main definitions

* `IsTotalDeriv D d θ η`: `η` is the total differential of `θ`.
* `IsHomotopy d d' T S`: `T d + d T = S`, for bounded maps `T` of degree `-1` and `S` of degree 0.
* `sliceMap S θ`, `sliceHomotopy T θ`: the slices of `(1 ⊗ S) θ` and of `(1 ⊗ T) θ`, the second one
  with the sign `(-1) ^ q`.
* `Submodule.perturb d Q`: the relation of `d + Q`, for an operator `Q` that is defined everywhere.

## Main results

* `IsTotalDeriv.homotopy`: **a bounded homotopy of `H` gives a homotopy of the product of `E` and
  `H`, for every complex `E`.**
* `exists_isHomotopy_of_primitives`: **from bounded primitives with loss of domain to a homotopy
  that is bounded in the norms of the spaces `H p`** (not only in the norm of the graph).
* `exists_isHomotopy_starProjection`: the same without loss of domain, between the identity and the
  projection to the harmonic elements.
* `isTotalDeriv_perturb_iff`: bounded changes of the two differentials.
* `IsTotalDeriv.unique`: the total differential is unique.
-/

open Module
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Perturbation of a linear relation -/

namespace Submodule

section perturb

variable {E E' : Type*} [AddCommGroup E] [Module 𝕜 E] [AddCommGroup E'] [Module 𝕜 E']

/-- The relation of `d + Q`: the pairs `(u, v + Q u)` with `(u, v)` in the relation `d`. -/
def perturb (d : Submodule 𝕜 (E × E')) (Q : E →ₗ[𝕜] E') : Submodule 𝕜 (E × E') :=
  d.comap ((LinearMap.fst 𝕜 E E').prod (LinearMap.snd 𝕜 E E' - Q ∘ₗ LinearMap.fst 𝕜 E E'))

theorem mem_perturb_iff {d : Submodule 𝕜 (E × E')} {Q : E →ₗ[𝕜] E'} {u : E} {v : E'} :
    (u, v) ∈ d.perturb Q ↔ (u, v - Q u) ∈ d := Iff.rfl

theorem add_mem_perturb {d : Submodule 𝕜 (E × E')} {Q : E →ₗ[𝕜] E'} {u : E} {v : E'}
    (h : (u, v) ∈ d) : (u, v + Q u) ∈ d.perturb Q := by
  rwa [mem_perturb_iff, add_sub_cancel_right]

/-- The kernel of a relation: the elements `u` with `(u, 0)` in the relation. For a differential
these are the closed elements. -/
def relKer (d : Submodule 𝕜 (E × E')) : Submodule 𝕜 E := d.comap (LinearMap.inl 𝕜 E E')

theorem mem_relKer_iff {d : Submodule 𝕜 (E × E')} {u : E} : u ∈ d.relKer ↔ (u, (0 : E')) ∈ d :=
  Iff.rfl

end perturb

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K]
  [InnerProductSpace 𝕜 K]

/-- A closed relation remains closed if a bounded operator is added. -/
theorem isClosed_perturb {d : Submodule 𝕜 (H × K)} (hd : IsClosed (d : Set (H × K)))
    (Q : H →L[𝕜] K) : IsClosed (d.perturb (Q : H →ₗ[𝕜] K) : Set (H × K)) :=
  hd.preimage (continuous_fst.prodMk (continuous_snd.sub (Q.continuous.comp continuous_fst)))

theorem isClosed_relKer {d : Submodule 𝕜 (H × K)} (hd : IsClosed (d : Set (H × K))) :
    IsClosed (d.relKer : Set H) := hd.preimage (continuous_id.prodMk continuous_const)

theorem completeSpace_relKer [CompleteSpace H] {d : Submodule 𝕜 (H × K)}
    (hd : IsClosed (d : Set (H × K))) : CompleteSpace d.relKer :=
  (isClosed_relKer hd).completeSpace_coe

open ContinuousLinearMap (adjoint) in
/-- `(d + Q)† = d† + Q†`. -/
theorem mem_adjoint_perturb_iff [CompleteSpace H] [CompleteSpace K] {d : Submodule 𝕜 (H × K)}
    {Q : H →L[𝕜] K} {w : K} {w' : H} : (w, w') ∈ (d.perturb (Q : H →ₗ[𝕜] K)).adjoint ↔
      (w, w' - adjoint Q w) ∈ d.adjoint := by
  simp only [mem_adjoint_iff, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  constructor
  · intro h u v huv
    have := h u (v + Q u) (add_mem_perturb huv)
    rw [inner_add_left] at this
    linear_combination this
  · intro h u v huv
    have := h u (v - Q u) huv
    rw [inner_sub_left] at this
    linear_combination this

/-- If a closed relation is the graph of a function, then the domain of the adjoint is dense. -/
theorem dense_adjoint [CompleteSpace H] [CompleteSpace K] {d : Submodule 𝕜 (H × K)}
    (hd : IsClosed (d : Set (H × K))) (h : ∀ v, (0, v) ∈ d → v = 0) :
    Dense (Prod.fst '' (d.adjoint : Set (K × H))) := by
  change Dense ((d.adjoint.map (LinearMap.fst 𝕜 K H) : Submodule 𝕜 K) : Set K)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro v hv
  refine h v ?_
  rw [← IsClosed.submodule_topologicalClosure_eq hd, ← adjoint_adjoint, mem_adjoint_iff]
  intro w w' hw
  rw [(Submodule.mem_orthogonal _ v).1 hv w ⟨_, hw, rfl⟩, inner_zero_right, sub_zero]

end Submodule

variable {H K : ℕ → Type*} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace 𝕜 (H p)]
  [∀ p, NormedAddCommGroup (K p)] [∀ p, InnerProductSpace 𝕜 (K p)]

/-! ### The total differential -/

section total

variable {E : ℕ → Type*} [∀ q, AddCommGroup (E q)] [∀ q, Module 𝕜 (E q)]

/-- **The total differential of the product of `E` and `H`, in the weak form.** An element of degree
`(q, p)` is given by its slices `θ q p w ∈ E q`, `w ∈ H p`. The statement is `D θ = η` for
`(D θ) (q, p) = d_E θ (q - 1, p) + (-1) ^ q d_H θ (q, p - 1)`, tested with the elements `w` of the
domain of the adjoint of `d_H`; `w.2` is the value of the adjoint at `w.1`. There is no term of
degree `(0, 0)`, so `η 0 0 = 0`. -/
structure IsTotalDeriv (D : ∀ q, Submodule 𝕜 (E q × E (q + 1)))
    (d : ∀ p, Submodule 𝕜 (H p × H (p + 1))) (θ η : ∀ q p, H p →ₗ⋆[𝕜] E q) : Prop where
  zero : η 0 0 = 0
  bottom : ∀ p, ∀ w ∈ (d p).adjoint, η 0 (p + 1) w.1 = θ 0 p w.2
  left : ∀ q w, (θ q 0 w, η (q + 1) 0 w) ∈ D q
  succ : ∀ q p, ∀ w ∈ (d p).adjoint,
    (θ q (p + 1) w.1, η (q + 1) (p + 1) w.1 - (-1 : 𝕜) ^ (q + 1) • θ (q + 1) p w.2) ∈ D q

variable {D : ∀ q, Submodule 𝕜 (E q × E (q + 1))} {d : ∀ p, Submodule 𝕜 (H p × H (p + 1))}

/-- The slices of `e ⊗ h`. -/
def sliceTmul {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [AddCommGroup E]
    [Module 𝕜 E] (e : E) (h : H) : H →ₗ⋆[𝕜] E where
  toFun w := ⟪w, h⟫_𝕜 • e
  map_add' w w' := by rw [inner_add_left, add_smul]
  map_smul' c w := by rw [inner_smul_left, mul_smul]

theorem sliceTmul_apply {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [AddCommGroup E] [Module 𝕜 E] (e : E) (h w : H) :
    sliceTmul (𝕜 := 𝕜) e h w = ⟪w, h⟫_𝕜 • e := rfl

/-- **The rule of Leibniz**: `D (e ⊗ h) = d e ⊗ h + (-1) ^ q e ⊗ d h`. Here `e` and `h` have
components in all degrees, and `e'`, `h'` are their differentials. -/
theorem isTotalDeriv_tmul {e e' : ∀ q, E q} {h h' : ∀ p, H p} (he0 : e' 0 = 0)
    (he : ∀ q, (e q, e' (q + 1)) ∈ D q) (hh0 : h' 0 = 0) (hh : ∀ p, (h p, h' (p + 1)) ∈ d p) :
    IsTotalDeriv D d (fun q p => sliceTmul (e q) (h p))
      fun q p => sliceTmul (e' q) (h p) + (-1 : 𝕜) ^ q • sliceTmul (e q) (h' p) := by
  have h1 (p : ℕ) (w : H (p + 1) × H p) (hw : w ∈ (d p).adjoint) :
      ⟪w.1, h' (p + 1)⟫_𝕜 = ⟪w.2, h p⟫_𝕜 := by
    have h2 := Submodule.mem_adjoint_iff _ _ |>.1 hw _ _ (hh p)
    rw [← inner_conj_symm, sub_eq_zero.1 h2, inner_conj_symm]
  refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
  · ext w
    simp [sliceTmul_apply, he0, hh0]
  · simp [sliceTmul_apply, he0, h1 p w hw]
  · simpa [sliceTmul_apply, hh0] using (D q).smul_mem ⟪w, h 0⟫_𝕜 (he q)
  · simpa [sliceTmul_apply, h1 p w hw] using (D q).smul_mem ⟪w.1, h (p + 1)⟫_𝕜 (he q)

namespace IsTotalDeriv

variable {θ θ' η η' : ∀ q p, H p →ₗ⋆[𝕜] E q}

protected theorem add (h : IsTotalDeriv D d θ η) (h' : IsTotalDeriv D d θ' η') :
    IsTotalDeriv D d (fun q p => θ q p + θ' q p) fun q p => η q p + η' q p := by
  refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
  · rw [h.zero, h'.zero, add_zero]
  · simp only [LinearMap.add_apply, h.bottom p w hw, h'.bottom p w hw]
  · exact (D q).add_mem (h.left q w) (h'.left q w)
  · have := (D q).add_mem (h.succ q p w hw) (h'.succ q p w hw)
    convert this using 1
    simp only [LinearMap.add_apply, smul_add, Prod.mk_add_mk, Prod.mk.injEq, true_and]
    abel

protected theorem smul (c : 𝕜) (h : IsTotalDeriv D d θ η) :
    IsTotalDeriv D d (fun q p => c • θ q p) fun q p => c • η q p := by
  refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
  · rw [h.zero, smul_zero]
  · simp only [LinearMap.smul_apply, h.bottom p w hw]
  · exact (D q).smul_mem c (h.left q w)
  · have := (D q).smul_mem c (h.succ q p w hw)
    convert this using 1
    simp only [LinearMap.smul_apply, Prod.smul_mk, smul_sub, smul_comm c]

protected theorem sub (h : IsTotalDeriv D d θ η) (h' : IsTotalDeriv D d θ' η') :
    IsTotalDeriv D d (fun q p => θ q p - θ' q p) fun q p => η q p - η' q p := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (h'.smul (-1))

/-- The total differential is unique on the domain of the adjoint of `d`, if the relations `D q` are
graphs of functions. -/
theorem apply_eq (h : IsTotalDeriv D d θ η) (h' : IsTotalDeriv D d θ η')
    (hD : ∀ q x, (0, x) ∈ D q → x = 0) (q p : ℕ) {w : H (p + 1) × H p} (hw : w ∈ (d p).adjoint) :
    η q (p + 1) w.1 = η' q (p + 1) w.1 := by
  cases q with
  | zero => rw [h.bottom p w hw, h'.bottom p w hw]
  | succ q =>
    refine sub_eq_zero.1 (hD q _ ?_)
    simpa using (D q).sub_mem (h.succ q p w hw) (h'.succ q p w hw)

/-- The total differential is unique in the degrees `(q, 0)`, if the relations `D q` are graphs of
functions. -/
theorem eq_of_right_zero (h : IsTotalDeriv D d θ η) (h' : IsTotalDeriv D d θ η')
    (hD : ∀ q x, (0, x) ∈ D q → x = 0) (q : ℕ) : η q 0 = η' q 0 := by
  cases q with
  | zero => rw [h.zero, h'.zero]
  | succ q =>
    ext w
    refine sub_eq_zero.1 (hD q _ ?_)
    simpa using (D q).sub_mem (h.left q w) (h'.left q w)

/-- **The total differential is unique**, if the relations `D q` are graphs of functions and the
domains of the adjoints of the `d p` are dense; for the density see `Submodule.dense_adjoint`. The
slices of the `L²` forms with values in `H p` are continuous, see `LpForm.continuous_slice`. -/
protected theorem unique [∀ q, TopologicalSpace (E q)] [∀ q, T2Space (E q)]
    (h : IsTotalDeriv D d θ η) (h' : IsTotalDeriv D d θ η') (hη : ∀ q p, Continuous (η q p))
    (hη' : ∀ q p, Continuous (η' q p)) (hD : ∀ q x, (0, x) ∈ D q → x = 0)
    (hd : ∀ p, Dense (Prod.fst '' ((d p).adjoint : Set (H (p + 1) × H p)))) (q p : ℕ) :
    η q p = η' q p := by
  cases p with
  | zero => exact h.eq_of_right_zero h' hD q
  | succ p =>
    refine DFunLike.coe_injective ((hη q _).ext_on (hd p) (hη' q _) ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact h.apply_eq h' hD q p hw

end IsTotalDeriv

section complete

variable [∀ p, CompleteSpace (H p)] [∀ p, CompleteSpace (K p)]

open ContinuousLinearMap (adjoint)

/-- The slices of `P θ + (-1) ^ q Q θ`, for operators `P` on `E` and `Q` on `H` of degree 1. -/
noncomputable def slicePerturb (P : ∀ q, E q →ₗ[𝕜] E (q + 1)) (Q : ∀ p, H p →L[𝕜] H (p + 1))
    (θ : ∀ q p, H p →ₗ⋆[𝕜] E q) : ∀ q p, H p →ₗ⋆[𝕜] E q
  | 0, 0 => 0
  | 0, p + 1 => (θ 0 p).comp (adjoint (Q p) : H (p + 1) →ₗ[𝕜] H p)
  | q + 1, 0 => (P q).comp (θ q 0)
  | q + 1, p + 1 => (P q).comp (θ q (p + 1)) +
      (-1 : 𝕜) ^ (q + 1) • (θ (q + 1) p).comp (adjoint (Q p) : H (p + 1) →ₗ[𝕜] H p)

/-- **Bounded changes of the differentials.** If `P` is added to the differential of `E` and `Q` to
that of `H`, then `P θ + (-1) ^ q Q θ` is added to the total differential of `θ`. -/
theorem isTotalDeriv_perturb_iff {P : ∀ q, E q →ₗ[𝕜] E (q + 1)} {Q : ∀ p, H p →L[𝕜] H (p + 1)}
    {θ η : ∀ q p, H p →ₗ⋆[𝕜] E q} :
    IsTotalDeriv (fun q => (D q).perturb (P q))
      (fun p => (d p).perturb (Q p : H p →ₗ[𝕜] H (p + 1))) θ
      (fun q p => η q p + slicePerturb P Q θ q p) ↔ IsTotalDeriv D d θ η := by
  have hadj (p : ℕ) (w : H (p + 1) × H p) :
      w ∈ ((d p).perturb (Q p : H p →ₗ[𝕜] H (p + 1))).adjoint ↔
        (w.1, w.2 - adjoint (Q p) w.1) ∈ (d p).adjoint := Submodule.mem_adjoint_perturb_iff
  have hadj' (p : ℕ) (w : H (p + 1) × H p) (hw : w ∈ (d p).adjoint) :
      (w.1, w.2 + adjoint (Q p) w.1) ∈ ((d p).perturb (Q p : H p →ₗ[𝕜] H (p + 1))).adjoint := by
    rw [hadj, add_sub_cancel_right]
    exact hw
  constructor
  · intro h
    refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
    · simpa [slicePerturb] using h.zero
    · simpa [slicePerturb] using h.bottom p _ (hadj' p w hw)
    · simpa [slicePerturb, Submodule.mem_perturb_iff] using h.left q w
    · have := h.succ q p _ (hadj' p w hw)
      rw [Submodule.mem_perturb_iff] at this
      convert this using 2
      simp only [slicePerturb, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, map_add, smul_add]
      abel
  · intro h
    refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
    · simpa [slicePerturb] using h.zero
    · have := h.bottom p _ ((hadj p w).1 hw)
      simp only [slicePerturb, LinearMap.add_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, map_sub] at this ⊢
      rw [this, sub_add_cancel]
    · simpa [slicePerturb, Submodule.mem_perturb_iff] using h.left q w
    · have := h.succ q p _ ((hadj p w).1 hw)
      rw [Submodule.mem_perturb_iff]
      convert this using 2
      simp only [slicePerturb, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, map_sub, smul_sub]
      abel

/-! ### Bounded chain maps and bounded homotopies -/

/-- The slices of `(1 ⊗ S) θ`. -/
noncomputable def sliceMap (S : ∀ p, H p →L[𝕜] K p) (θ : ∀ q p, H p →ₗ⋆[𝕜] E q) (q p : ℕ) :
    K p →ₗ⋆[𝕜] E q := (θ q p).comp (adjoint (S p) : K p →ₗ[𝕜] H p)

/-- The slices of `(1 ⊗ T) θ`, for maps `T` of degree `-1`, with the sign `(-1) ^ q`. -/
noncomputable def sliceHomotopy (T : ∀ p, H (p + 1) →L[𝕜] K p) (θ : ∀ q p, H p →ₗ⋆[𝕜] E q)
    (q p : ℕ) : K p →ₗ⋆[𝕜] E q :=
  (-1 : 𝕜) ^ q • (θ q (p + 1)).comp (adjoint (T p) : K p →ₗ[𝕜] H (p + 1))

theorem sliceMap_apply (S : ∀ p, H p →L[𝕜] K p) (θ : ∀ q p, H p →ₗ⋆[𝕜] E q) (q p : ℕ) (w : K p) :
    sliceMap S θ q p w = θ q p (adjoint (S p) w) := rfl

theorem sliceHomotopy_apply (T : ∀ p, H (p + 1) →L[𝕜] K p) (θ : ∀ q p, H p →ₗ⋆[𝕜] E q) (q p : ℕ)
    (w : K p) : sliceHomotopy T θ q p w = (-1 : 𝕜) ^ q • θ q (p + 1) (adjoint (T p) w) := rfl

namespace IsTotalDeriv

variable {d' : ∀ p, Submodule 𝕜 (K p × K (p + 1))} {θ η : ∀ q p, H p →ₗ⋆[𝕜] E q}

/-- **A bounded chain map of `H` acts on the product of `E` and `H`.** -/
protected theorem map (hθ : IsTotalDeriv D d θ η) {S : ∀ p, H p →L[𝕜] K p}
    (hS : ∀ p, ∀ u ∈ d p, (S p u.1, S (p + 1) u.2) ∈ d' p) :
    IsTotalDeriv D d' (sliceMap S θ) (sliceMap S η) := by
  have h (p : ℕ) (w : K (p + 1) × K p) (hw : w ∈ (d' p).adjoint) :
      (adjoint (S (p + 1)) w.1, adjoint (S p) w.2) ∈ (d p).adjoint := by
    rw [Submodule.mem_adjoint_iff] at hw ⊢
    intro u v huv
    simpa only [ContinuousLinearMap.adjoint_inner_right] using hw _ _ (hS p _ huv)
  exact ⟨by rw [sliceMap, hθ.zero, LinearMap.zero_comp], fun p w hw => hθ.bottom p _ (h p w hw),
    fun q w => hθ.left q _, fun q p w hw => hθ.succ q p _ (h p w hw)⟩

/-- **Maps that are zero on `d u`.** If `C (d u) = 0`, then `(1 ⊗ C) θ` commutes with the
differential of `E` alone. In particular `(1 ⊗ C) θ` is closed, if `θ` is closed. -/
theorem map_mem {G : ℕ → Type*} [∀ p, NormedAddCommGroup (G p)] [∀ p, InnerProductSpace 𝕜 (G p)]
    [∀ p, CompleteSpace (G p)] (hθ : IsTotalDeriv D d θ η) {C : ∀ p, H p →L[𝕜] G p}
    (hC : ∀ p, ∀ u ∈ d p, C (p + 1) u.2 = 0) (q : ℕ) :
    ∀ p (g : G p), (sliceMap C θ q p g, sliceMap C η (q + 1) p g) ∈ D q
  | 0, g => hθ.left q _
  | p + 1, g => by
    have h : (adjoint (C (p + 1)) g, (0 : H p)) ∈ (d p).adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro u v huv
      rw [ContinuousLinearMap.adjoint_inner_right, hC p _ huv, inner_zero_left, inner_zero_right,
        sub_zero]
    simpa [sliceMap_apply] using hθ.succ q p _ h

end IsTotalDeriv

end complete

end total

/-! ### Bounded homotopies -/

/-- `T d + d T = S` for bounded maps `T` of degree `-1` and `S` of degree 0 from the complex `H` to
the complex `K`. -/
structure IsHomotopy (d : ∀ p, Submodule 𝕜 (H p × H (p + 1)))
    (d' : ∀ p, Submodule 𝕜 (K p × K (p + 1))) (T : ∀ p, H (p + 1) →L[𝕜] K p)
    (S : ∀ p, H p →L[𝕜] K p) : Prop where
  zero : ∀ u ∈ d 0, T 0 u.2 = S 0 u.1
  succ : ∀ p, ∀ u ∈ d (p + 1), (T p u.1, S (p + 1) u.1 - T (p + 1) u.2) ∈ d' p

namespace IsHomotopy

variable {d : ∀ p, Submodule 𝕜 (H p × H (p + 1))} {d' : ∀ p, Submodule 𝕜 (K p × K (p + 1))}
  {T : ∀ p, H (p + 1) →L[𝕜] K p} {S : ∀ p, H p →L[𝕜] K p}

/-- For a closed element `u` of positive degree, `S u = d (T u)`. -/
theorem mem_of_closed (h : IsHomotopy d d' T S) {p : ℕ} {u : H (p + 1)}
    (hu : (u, (0 : H (p + 2))) ∈ d (p + 1)) : (T p u, S (p + 1) u) ∈ d' p := by
  simpa using h.succ p _ hu

/-- For a closed element `u` of degree 0, `S u = 0`. -/
theorem eq_zero_of_closed (h : IsHomotopy d d' T S) {u : H 0} (hu : (u, (0 : H 1)) ∈ d 0) :
    S 0 u = 0 := by
  simpa using (h.zero _ hu).symm

/-- If `T d + d T = S`, then `S` is a chain map. -/
theorem chainMap (h : IsHomotopy d d' T S)
    (hd : ∀ p, ∀ u ∈ d p, (u.2, (0 : H (p + 2))) ∈ d (p + 1))
    (hd' : ∀ p, ∀ u ∈ d' p, (u.2, (0 : K (p + 2))) ∈ d' (p + 1)) :
    ∀ p, ∀ u ∈ d p, (S p u.1, S (p + 1) u.2) ∈ d' p
  | 0, u, hu => by
    rw [← h.zero u hu]
    exact h.mem_of_closed (hd 0 u hu)
  | p + 1, u, hu => by
    have := (d' (p + 1)).add_mem (hd' p _ (h.succ p u hu)) (h.mem_of_closed (hd (p + 1) u hu))
    simpa using this

section adjoint

variable [∀ p, CompleteSpace (H p)] [∀ p, CompleteSpace (K p)]

open ContinuousLinearMap (adjoint)

theorem adjoint_zero (h : IsHomotopy d d' T S) (w : K 0) :
    (adjoint (T 0) w, adjoint (S 0) w) ∈ (d 0).adjoint := by
  rw [Submodule.mem_adjoint_iff]
  intro u v huv
  simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [h.zero _ huv, sub_self]

theorem adjoint_succ (h : IsHomotopy d d' T S) (p : ℕ) {w : K (p + 1) × K p}
    (hw : w ∈ (d' p).adjoint) :
    (adjoint (T (p + 1)) w.1, adjoint (S (p + 1)) w.1 - adjoint (T p) w.2) ∈
      (d (p + 1)).adjoint := by
  rw [Submodule.mem_adjoint_iff] at hw ⊢
  intro u v huv
  have := hw _ _ (h.succ p _ huv)
  simp only [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_sub_left] at this ⊢
  linear_combination -this

end adjoint

end IsHomotopy

/-- **A bounded homotopy of `H` gives a homotopy of the product of `E` and `H`**, for every complex
`E`: if `T d + d T = S` and `D θ = η`, then `D (𝐓 θ) = S θ - 𝐓 η`, where `𝐓 = (-1) ^ q (1 ⊗ T)`. -/
theorem IsTotalDeriv.homotopy [∀ p, CompleteSpace (H p)] [∀ p, CompleteSpace (K p)] {E : ℕ → Type*}
    [∀ q, AddCommGroup (E q)] [∀ q, Module 𝕜 (E q)] {D : ∀ q, Submodule 𝕜 (E q × E (q + 1))}
    {d : ∀ p, Submodule 𝕜 (H p × H (p + 1))} {d' : ∀ p, Submodule 𝕜 (K p × K (p + 1))}
    {T : ∀ p, H (p + 1) →L[𝕜] K p} {S : ∀ p, H p →L[𝕜] K p} {θ η : ∀ q p, H p →ₗ⋆[𝕜] E q}
    (hθ : IsTotalDeriv D d θ η) (h : IsHomotopy d d' T S) :
    IsTotalDeriv D d' (sliceHomotopy T θ) fun q p => sliceMap S θ q p - sliceHomotopy T η q p := by
  have h1 (q : ℕ) (x : E (q + 1)) : (-1 : 𝕜) ^ q • (-1 : 𝕜) ^ (q + 1) • x = -x := by
    rw [smul_smul, ← pow_add, show q + (q + 1) = 2 * q + 1 by ring, pow_succ, pow_mul]
    simp
  have h2 (q : ℕ) (x : E (q + 1)) : (-1 : 𝕜) ^ (q + 1) • (-1 : 𝕜) ^ (q + 1) • x = x := by
    rw [smul_smul, ← mul_pow]
    simp
  have h3 (q : ℕ) (x : E (q + 1)) : (-1 : 𝕜) ^ (q + 1) • x = -((-1 : 𝕜) ^ q • x) := by
    rw [pow_succ]; simp
  refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
  · ext w
    simpa [sliceHomotopy_apply, sliceMap_apply, sub_eq_zero] using
      (hθ.bottom 0 _ (h.adjoint_zero w)).symm
  · have := hθ.bottom (p + 1) _ (h.adjoint_succ p hw)
    simp only [LinearMap.sub_apply, sliceHomotopy_apply, sliceMap_apply, pow_zero, one_smul,
      map_sub] at this ⊢
    rw [this]; abel
  · have := (D q).smul_mem ((-1 : 𝕜) ^ q) (hθ.succ q 0 _ (h.adjoint_zero w))
    convert this using 1
    simp only [LinearMap.sub_apply, sliceHomotopy_apply, sliceMap_apply, Prod.smul_mk, smul_sub,
      h1, Prod.mk.injEq, true_and]
    rw [h3]
    abel
  · have := (D q).smul_mem ((-1 : 𝕜) ^ q) (hθ.succ q (p + 1) _ (h.adjoint_succ p hw))
    convert this using 1
    simp only [LinearMap.sub_apply, sliceHomotopy_apply, sliceMap_apply, Prod.smul_mk, smul_sub,
      h1, h2, map_sub, Prod.mk.injEq, true_and]
    rw [h3]
    abel

/-! ### From primitives with loss of domain to bounded homotopies -/

/-- **Primitives by bounded operators.** Let `Z` be a closed subspace, for example the closed forms
on a domain, and let every `u ∈ Z` satisfy `r u = k g + d e` with bounds. If `k g` is in the range
of `d` only for `g = 0`, then `g` and the primitive `e` of least norm are given by bounded
operators. They are extended by zero to the orthogonal complement of `Z`. -/
theorem exists_clm_primitive_add {L L₁ L₁' G : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    [NormedAddCommGroup L₁] [InnerProductSpace 𝕜 L₁] [NormedAddCommGroup L₁']
    [InnerProductSpace 𝕜 L₁'] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {Z : Submodule 𝕜 L}
    [Z.HasOrthogonalProjection] {d : Submodule 𝕜 (L₁ × L₁')} [d.relKer.HasOrthogonalProjection]
    {r : L →L[𝕜] L₁'} {k : G →L[𝕜] L₁'} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u ∈ Z, ∃ g e, (e, r u - k g) ∈ d ∧ ‖e‖ ≤ a * ‖u‖ ∧ ‖g‖ ≤ b * ‖u‖)
    (hk : ∀ g e, (e, k g) ∈ d → g = 0) :
    ∃ (P : L →L[𝕜] L₁) (C : L →L[𝕜] G), ‖P‖ ≤ a ∧ ‖C‖ ≤ b ∧
      (∀ u ∈ Z, (P u, r u - k (C u)) ∈ d) ∧ (∀ u, P u ∈ d.relKerᗮ) ∧
      (∀ u ∈ Z, ∀ x, (x, r u) ∈ d → P u = x - d.relKer.starProjection x ∧ C u = 0) ∧
      ∀ u, P (Z.starProjection u) = P u ∧ C (Z.starProjection u) = C u := by
  classical
  have h1 (u : Z) : ∃ x : L₁ × G, (x.1, r u - k x.2) ∈ d ∧ x.1 ∈ d.relKerᗮ ∧
      ‖x.1‖ ≤ a * ‖u‖ ∧ ‖x.2‖ ≤ b * ‖u‖ := by
    obtain ⟨g, e, h2, h3, h4⟩ := h u u.2
    refine ⟨(e - d.relKer.starProjection e, g), ?_, ?_, le_trans ?_ h3, h4⟩
    · have := d.sub_mem h2 (Submodule.mem_relKer_iff.1 (d.relKer.starProjection_apply_mem e))
      simpa using this
    · exact d.relKer.sub_starProjection_mem_orthogonal e
    · rw [← Submodule.starProjection_orthogonal_val]
      exact Submodule.norm_starProjection_apply_le _ e
  have huniq {u : L} {x y : L₁ × G} (hx : (x.1, r u - k x.2) ∈ d) (hx' : x.1 ∈ d.relKerᗮ)
      (hy : (y.1, r u - k y.2) ∈ d) (hy' : y.1 ∈ d.relKerᗮ) : x = y := by
    have h2 := d.sub_mem hx hy
    simp only [Prod.mk_sub_mk, sub_sub_sub_cancel_left, ← map_sub] at h2
    have h3 := hk _ _ h2
    rw [h3, map_zero] at h2
    have h4 := Submodule.disjoint_def.1 d.relKer.orthogonal_disjoint _ h2
      (Submodule.sub_mem _ hx' hy')
    exact Prod.ext (sub_eq_zero.1 h4) (sub_eq_zero.1 h3).symm
  choose f hf hf' hf1 hf2 using h1
  let F : Z →ₗ[𝕜] L₁ × G :=
    { toFun := f
      map_add' := fun u v => by
        refine huniq (hf (u + v)) (hf' _) ?_ (Submodule.add_mem _ (hf' u) (hf' v))
        convert d.add_mem (hf u) (hf v) using 1
        simp only [Submodule.coe_add, map_add, Prod.snd_add, Prod.fst_add, Prod.mk_add_mk,
          Prod.mk.injEq, true_and]
        abel
      map_smul' := fun c u => by
        refine huniq (hf (c • u)) (hf' _) ?_ (Submodule.smul_mem _ c (hf' u))
        convert d.smul_mem c (hf u) using 1
        simp [smul_sub] }
  let P₀ : Z →L[𝕜] L₁ := LinearMap.mkContinuous (LinearMap.fst 𝕜 L₁ G ∘ₗ F) a hf1
  let C₀ : Z →L[𝕜] G := LinearMap.mkContinuous (LinearMap.snd 𝕜 L₁ G ∘ₗ F) b hf2
  have hproj (u : L) (hu : u ∈ Z) : Z.orthogonalProjectionOnto u = ⟨u, hu⟩ :=
    Z.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩
  refine ⟨P₀ ∘L Z.orthogonalProjectionOnto, C₀ ∘L Z.orthogonalProjectionOnto, ?_, ?_,
    fun u hu => ?_, fun u => hf' _, fun u hu x hx => ?_, fun u => ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul
      (LinearMap.mkContinuous_norm_le _ ha _) Z.orthogonalProjectionOnto_norm_le (norm_nonneg _)
      ha).trans_eq (mul_one a)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul
      (LinearMap.mkContinuous_norm_le _ hb _) Z.orthogonalProjectionOnto_norm_le (norm_nonneg _)
      hb).trans_eq (mul_one b)
  · simp only [ContinuousLinearMap.comp_apply, hproj u hu]
    exact hf ⟨u, hu⟩
  · simp only [ContinuousLinearMap.comp_apply, hproj u hu]
    have h6 : f ⟨u, hu⟩ = (x - d.relKer.starProjection x, 0) := by
      refine huniq (hf ⟨u, hu⟩) (hf' _) ?_ (d.relKer.sub_starProjection_mem_orthogonal x)
      simpa using d.sub_mem hx (Submodule.mem_relKer_iff.1 (d.relKer.starProjection_apply_mem x))
    exact ⟨congrArg Prod.fst h6, congrArg Prod.snd h6⟩
  · have h5 : Z.orthogonalProjectionOnto (Z.starProjection u) = Z.orthogonalProjectionOnto u :=
      hproj _ (Z.starProjection_apply_mem u)
    simp only [ContinuousLinearMap.comp_apply, h5, and_self]

private theorem opNorm_comp_le_of_le_one {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup V'] [NormedSpace 𝕜 V'] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {x : V' →L[𝕜] W} {y : V →L[𝕜] V'} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ 1) : ‖x ∘L y‖ ≤ c :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans_eq (mul_one c)

/-- **From bounded primitives with loss of domain to a homotopy that is bounded in the norms of the
spaces.** `L j p` are the forms of degree `p` on the domain number `j`; the domains increase with
`j`; `X p` are the forms on a domain that contains all of them. The maps `r`, `s` and `t` are the
restrictions from the domain `j + 1` to `j`, from `X` to the domain `j`, and from the domain `j` to
the domain 0. In degree `p` only one step of the domains is used, from the number `p + 1` to the
number `p`: there a closed form `u` is `k p g + d e`, with `‖e‖ ≤ a ‖u‖` and `‖g‖ ≤ b ‖u‖`, and
`k p g` is exact only for `g = 0`. Then on the domain 0
`u - k (C u) = d (T u) + T (d u)` with `‖T‖ ≤ a` and `‖C‖ ≤ b`. -/
theorem exists_isHomotopy_of_primitives {X : ℕ → Type*} [∀ p, NormedAddCommGroup (X p)]
    [∀ p, InnerProductSpace 𝕜 (X p)] {L : ℕ → ℕ → Type*} [∀ j p, NormedAddCommGroup (L j p)]
    [∀ j p, InnerProductSpace 𝕜 (L j p)] [∀ j p, CompleteSpace (L j p)]
    {G : ℕ → Type*} [∀ p, NormedAddCommGroup (G p)] [∀ p, NormedSpace 𝕜 (G p)]
    {dX : ∀ p, Submodule 𝕜 (X p × X (p + 1))} {dL : ∀ j p, Submodule 𝕜 (L j p × L j (p + 1))}
    (hd : ∀ j p, IsClosed (dL j p : Set (L j p × L j (p + 1))))
    (hdd : ∀ j p, ∀ u ∈ dL j p, (u.2, (0 : L j (p + 2))) ∈ dL j (p + 1))
    {r : ∀ j p, L (j + 1) p →L[𝕜] L j p}
    {s : ∀ j p, X p →L[𝕜] L j p} (hs1 : ∀ j p, ‖s j p‖ ≤ 1)
    (hs : ∀ j p, ∀ u ∈ dX p, (s j p u.1, s j (p + 1) u.2) ∈ dL j p)
    (hrs : ∀ j p u, r j p (s (j + 1) p u) = s j p u)
    {t : ∀ j p, L j p →L[𝕜] L 0 p} (ht1 : ∀ j p, ‖t j p‖ ≤ 1)
    (ht : ∀ j p, ∀ u ∈ dL j p, (t j p u.1, t j (p + 1) u.2) ∈ dL 0 p)
    (ht0 : ∀ p u, t 0 p u = u) (htr : ∀ j p u, t j p (r j p u) = t (j + 1) p u)
    (k : ∀ p, G p →L[𝕜] L p p) {a b : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p)
    (h0 : ∀ u : L 1 0, (u, (0 : L 1 1)) ∈ dL 1 0 → ∃ g, r 0 0 u = k 0 g ∧ ‖g‖ ≤ b 0 * ‖u‖)
    (h : ∀ p, ∀ u : L (p + 2) (p + 1), (u, (0 : L (p + 2) (p + 2))) ∈ dL (p + 2) (p + 1) →
      ∃ g e, (e, r (p + 1) (p + 1) u - k (p + 1) g) ∈ dL (p + 1) p ∧ ‖e‖ ≤ a p * ‖u‖ ∧
        ‖g‖ ≤ b (p + 1) * ‖u‖)
    (hk0 : ∀ g, k 0 g = 0 → g = 0)
    (hk : ∀ p g e, (e, k (p + 1) g) ∈ dL (p + 1) p → g = 0) :
    ∃ (T : ∀ p, X (p + 1) →L[𝕜] L 0 p) (C : ∀ p, X p →L[𝕜] G p),
      (∀ p, ‖T p‖ ≤ a p) ∧ (∀ p, ‖C p‖ ≤ b p) ∧ (∀ p, ∀ u ∈ dX p, C (p + 1) u.2 = 0) ∧
      IsHomotopy dX (dL 0) T fun p => s 0 p - t p p ∘L k p ∘L C p := by
  have (j p : ℕ) : CompleteSpace (dL j p).relKer := Submodule.completeSpace_relKer (hd j p)
  -- the operators for one step in positive degree
  choose P C h1 h2 h3 _ h4 h5 using fun p => exists_clm_primitive_add
    (Z := (dL (p + 2) (p + 1)).relKer) (d := dL (p + 1) p) (r := r (p + 1) (p + 1))
    (k := k (p + 1)) (ha p) (hb (p + 1)) (h p) (hk p)
  -- the same in degree 0
  obtain ⟨C₀, h6, h7, h8⟩ : ∃ C₀ : L 1 0 →L[𝕜] G 0, ‖C₀‖ ≤ b 0 ∧
      (∀ u ∈ (dL 1 0).relKer, r 0 0 u = k 0 (C₀ u)) ∧
      ∀ u, C₀ ((dL 1 0).relKer.starProjection u) = C₀ u := by
    have : (⊥ : Submodule 𝕜 (𝕜 × L 0 0)).relKer.HasOrthogonalProjection := inferInstance
    obtain ⟨_, C₀, _, h6, h7, _, _, h8⟩ := exists_clm_primitive_add (Z := (dL 1 0).relKer)
      (d := (⊥ : Submodule 𝕜 (𝕜 × L 0 0))) (r := r 0 0) (k := k 0) le_rfl (hb 0)
      (fun u hu => by
        obtain ⟨g, hg, hg'⟩ := h0 u hu
        exact ⟨g, 0, by simp [hg], by simp, hg'⟩)
      fun g e hg => hk0 g (congrArg Prod.snd ((Submodule.mem_bot 𝕜).1 hg))
    exact ⟨C₀, h6, fun u hu => by
      simpa [sub_eq_zero] using congrArg Prod.snd ((Submodule.mem_bot 𝕜).1 (h7 u hu)),
      fun u => (h8 u).2⟩
  -- the closed form `d u` on the domain number `p + 2`
  have h9 (p : ℕ) (u : X p × X (p + 1)) (hu : u ∈ dX p) :
      s (p + 2) (p + 1) u.2 ∈ (dL (p + 2) (p + 1)).relKer := hdd _ _ _ (hs (p + 2) p u hu)
  have h10 (p : ℕ) (u : X p × X (p + 1)) (hu : u ∈ dX p) :
      P p (s (p + 2) (p + 1) u.2) = s (p + 1) p u.1 -
        (dL (p + 1) p).relKer.starProjection (s (p + 1) p u.1) ∧ C p (s (p + 2) (p + 1) u.2) = 0 :=
    h4 p _ (h9 p u hu) _ (by rw [hrs]; exact hs (p + 1) p u hu)
  have hts (j p : ℕ) (u : X p) : t j p (s j p u) = s 0 p u := by
    induction j with
    | zero => exact ht0 p _
    | succ j ih => rw [← htr, hrs, ih]
  refine ⟨fun p => t (p + 1) p ∘L P p ∘L s (p + 2) (p + 1), fun p => match p with
    | 0 => C₀ ∘L s 1 0
    | p + 1 => C p ∘L s (p + 2) (p + 1), fun p => ?_, fun p => ?_, fun p u hu => (h10 p u hu).2,
    fun u hu => ?_, fun p u hu => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul (ht1 _ _)
      (opNorm_comp_le_of_le_one (h1 p) (hs1 _ _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · match p with
    | 0 => exact opNorm_comp_le_of_le_one h6 (hs1 _ _)
    | p + 1 => exact opNorm_comp_le_of_le_one (h2 p) (hs1 _ _)
  · change t 1 0 (P 0 (s 2 1 u.2)) = s 0 0 u.1 - t 0 0 (k 0 (C₀ (s 1 0 u.1)))
    rw [(h10 0 u hu).1, map_sub, hts, ← h8, ← h7 _ (Submodule.starProjection_apply_mem _ _), htr]
  · change (t (p + 1) p (P p (s (p + 2) (p + 1) u.1)), s 0 (p + 1) u.1 -
      t (p + 1) (p + 1) (k (p + 1) (C p (s (p + 2) (p + 1) u.1))) -
        t (p + 2) (p + 1) (P (p + 1) (s (p + 3) (p + 2) u.2))) ∈ dL 0 p
    have h11 := ht _ _ _ (h3 p _ (Submodule.starProjection_apply_mem _ (s (p + 2) (p + 1) u.1)))
    rw [(h5 p _).1, (h5 p _).2] at h11
    convert h11 using 2
    rw [(h10 (p + 1) u hu).1, map_sub, map_sub, hts, htr]
    abel

/-- **Primitives without loss of domain.** Let `N p` be a space of closed elements that is
orthogonal to the elements `d x`, for example the harmonic forms, and let every closed element `u`
that is orthogonal to `N` have a primitive of norm at most `a ‖u‖`. In degree 0 let `N 0` contain
all closed elements. Then there is a homotopy, with the bound `a`, between the identity and the
orthogonal projection to `N`. It is zero on `N`, and its values are orthogonal to the closed
elements. -/
theorem exists_isHomotopy_starProjection {X : ℕ → Type*} [∀ p, NormedAddCommGroup (X p)]
    [∀ p, InnerProductSpace 𝕜 (X p)] [∀ p, CompleteSpace (X p)]
    {d : ∀ p, Submodule 𝕜 (X p × X (p + 1))} (hd : ∀ p, IsClosed (d p : Set (X p × X (p + 1))))
    (hdd : ∀ p, ∀ u ∈ d p, (u.2, (0 : X (p + 2))) ∈ d (p + 1)) {N : ∀ p, Submodule 𝕜 (X p)}
    [∀ p, (N p).HasOrthogonalProjection] (hN : ∀ p, N p ≤ (d p).relKer)
    (hN0 : (d 0).relKer ≤ N 0) (hNd : ∀ p, ∀ u ∈ d p, u.2 ∈ (N (p + 1))ᗮ) {a : ℕ → ℝ}
    (ha : ∀ p, 0 ≤ a p) (h : ∀ p, ∀ u ∈ (N (p + 1))ᗮ, (u, (0 : X (p + 2))) ∈ d (p + 1) →
      ∃ e, (e, u) ∈ d p ∧ ‖e‖ ≤ a p * ‖u‖) :
    ∃ T : ∀ p, X (p + 1) →L[𝕜] X p, (∀ p, ‖T p‖ ≤ a p) ∧ (∀ p u, T p u ∈ (d p).relKerᗮ) ∧
      (∀ p, ∀ u ∈ N (p + 1), T p u = 0) ∧
      IsHomotopy d d T fun p => ContinuousLinearMap.id 𝕜 (X p) - (N p).starProjection := by
  have (p : ℕ) : CompleteSpace (d p).relKer := Submodule.completeSpace_relKer (hd p)
  let Z : ∀ p, Submodule 𝕜 (X p) := fun p => (d p).relKer ⊓ (N p)ᗮ
  have (p : ℕ) : CompleteSpace (Z p) :=
    ((Submodule.isClosed_relKer (hd p)).inter (N p).isClosed_orthogonal).completeSpace_coe
  choose T _ h1 _ h2 h3 h4 h5 using fun p => exists_clm_primitive_add (Z := Z (p + 1)) (d := d p)
    (r := ContinuousLinearMap.id 𝕜 _) (k := (0 : PUnit.{1} →L[𝕜] X (p + 1))) (ha p) le_rfl
    (fun u hu => by
      obtain ⟨e, h6, h7⟩ := h p u hu.2 hu.1
      exact ⟨0, e, by simpa using h6, h7, by simp⟩)
    fun g _ _ => Subsingleton.elim g 0
  have h6 (p : ℕ) (u : X p) :
      (Z p).starProjection u = (d p).relKer.starProjection u - (N p).starProjection u := by
    have h7 := (d p).relKer.sub_starProjection_mem_orthogonal u
    refine Submodule.eq_starProjection_of_mem_orthogonal' (z := u - (d p).relKer.starProjection u +
      (N p).starProjection u) ⟨sub_mem (Submodule.starProjection_apply_mem _ u)
        (hN p (Submodule.starProjection_apply_mem _ u)), ?_⟩ (add_mem ?_ ?_) (by abel)
    · have h8 := sub_mem ((N p).sub_starProjection_mem_orthogonal u)
        (Submodule.orthogonal_le (hN p) h7)
      rwa [sub_sub_sub_cancel_left] at h8
    · exact Submodule.orthogonal_le inf_le_left h7
    · exact Submodule.orthogonal_le inf_le_right
        ((N p).le_orthogonal_orthogonal (Submodule.starProjection_apply_mem _ u))
  have h7 (p : ℕ) (u : X p × X (p + 1)) (hu : u ∈ d p) :
      T p u.2 = u.1 - (d p).relKer.starProjection u.1 :=
    (h4 p u.2 ⟨Submodule.mem_relKer_iff.2 (hdd p u hu), hNd p u hu⟩ u.1 hu).1
  refine ⟨T, h1, h3, fun p u hu => ?_, fun u hu => ?_, fun p u hu => ?_⟩
  · rw [← (h5 p u).1, h6, Submodule.starProjection_eq_self_iff.2 (hN _ hu),
      Submodule.starProjection_eq_self_iff.2 hu, sub_self, map_zero]
  · have h9 : (N 0).starProjection u.1 = (d 0).relKer.starProjection u.1 := by
      have h10 := h6 0 u.1
      have h11 : (Z 0).starProjection u.1 = 0 := by
        have h12 := Submodule.starProjection_apply_mem (Z 0) u.1
        exact Submodule.disjoint_def.1 (N 0).orthogonal_disjoint _ (hN0 h12.1) h12.2
      rw [h11] at h10
      exact (sub_eq_zero.1 h10.symm).symm
    rw [h7 0 u hu, ← h9]
    rfl
  · have h8 := h2 p _ (Submodule.starProjection_apply_mem (Z (p + 1)) u.1)
    have h9 : (d (p + 1)).relKer.starProjection u.1 - (N (p + 1)).starProjection u.1 - 0 =
        u.1 - (N (p + 1)).starProjection u.1 - T (p + 1) u.2 := by
      rw [h7 (p + 1) u hu]
      abel
    rw [(h5 p u.1).1, h6] at h8
    exact h9 ▸ h8
