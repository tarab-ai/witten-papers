/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordCharges
import Geomlib.Operators.CliffordTrace
import Geomlib.Operators.CliffordZeroInvariance
import LeanD0D4.FewerStates

/-!
# The charges of the zero-energy states (claim 8.4, Lemmas 2.2 and 2.3)

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Paper: papers/no-bound-states, Section 2, **Lemma 2.2** and **Lemma 2.3**. `K_d(𝔤)` is the space
`Theory.zero` of the gauge-invariant states with `D_v(1, 0) ψ = 0` for all `v`.

  * `Theory.zero_le`         Lemma 2.2: the states of `K_d(𝔤)` are invariant under all rotations,
    and they are even
  * `Theory.exists_charge`   Lemma 2.3: if `K_d(𝔤) ≠ 0`, it contains a joint eigenvector of the
    charges with `S ≤ 0`
  * `Theory.l2Flow_mem_zero`, `Theory.exists_reflection`   the symmetries of `K_d(𝔤)`: rotations,
    and for `d = 3` a reflection which changes the sign of the charge

## What is assumed

Nothing beyond the statements.

## Differences to the paper

* The reflection for `d = 3` is the one of the paper, `x ↦ -x` together with a map `Ω` of the
  fermions, but `Ω` is chosen in the flow of a rotation: `Ω` is skew with `Ω² = -1`, and it
  anticommutes with the `γ_i`. Then the reflection commutes with the gauge transformations. In the
  paper this holds up to a character of the gauge group, which is trivial for semisimple `𝔤`. Here
  `𝔤` may be any Lie algebra with an invariant scalar product.
* `K_d(𝔤)` may have infinite dimension here; that its dimension is finite is not used.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel PauliString Filter Topology
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {d N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {Q : Theory d N} {C : MetricLie 𝔤} {θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S}

namespace Theory

/-! ### The supercharges as a linear family -/

variable (Q 𝔤) in
/-- The part of the first order, linear in the spinor `v`. -/
noncomputable def famE : (Fin N → ℝ) →ₗ[ℝ] Bos (Fin d) 𝔤 → Bos (Fin N) 𝔤 where
  toFun v x := Q.E 𝔤 v x
  map_add' v w := by
    ext x α
    simp [E, Matrix.mulVec_add, add_smul, sum_add_distrib]
  map_smul' c v := by
    ext x α
    simp [E, Matrix.mulVec_smul, mul_smul, smul_sum]

variable (Q C) in
/-- The part of order zero of `D_v(1, 0)`, linear in the spinor `v`. -/
noncomputable def famF : (Fin N → ℝ) →ₗ[ℝ] Bos (Fin d) 𝔤 → Bos (Fin N) 𝔤 where
  toFun v x := -Q.F C v x
  map_add' v w := by
    ext x α
    simp only [F, SkewBracket.quadF_apply, PiLp.neg_apply, Matrix.mulVec_add, smul_add,
      Pi.add_apply, add_smul, sum_add_distrib, PiLp.add_apply, neg_add]
  map_smul' c v := by
    ext x α
    simp only [F, SkewBracket.quadF_apply, PiLp.neg_apply, Matrix.mulVec_smul, Pi.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_neg, smul_sum, smul_smul, RingHom.id_apply]
    exact congrArg Neg.neg (sum_congr rfl fun K _ => sum_congr rfl fun L _ => by ring_nf)

theorem D_one_zero (hγ : IsGamma Q.γ) (v : Fin N → ℝ) :
    Q.D C θ 1 0 v = superOp θ (Q.E 𝔤 v) (Q.famF C v) := by
  rw [D_eq_massD hγ, massD]
  exact congrArg _ (funext fun x => by simp [famF])

theorem mem_zero_iff (hγ : IsGamma Q.γ) {ψ : States (Bos (Fin d) 𝔤) S} : ψ ∈ Q.zero C θ ↔
    (∀ v, (ψ, 0) ∈ ((superOp θ (Q.E 𝔤 v) (Q.famF C v)).closedOp volume).graph) ∧
      ∀ u, ψ ∈ chargeSpace θ (C.adAll u) (C.adAll u) 0 := by
  simp only [zero, fewGaugeSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearPMap.mem_ker_iff_mem_graph, D_one_zero hγ]

theorem contDiff_famF (v : Fin N → ℝ) : ContDiff ℝ ∞ (Q.famF C v) := (contDiff_F v).neg

/-- **The space `K_d(𝔤)` is invariant under rotations** `(A, Y)`, also if they act only on the
fermions. -/
theorem l2Flow_mem_zero (hγ : IsGamma Q.γ) (hθ : IsCliffordRep θ) {A : Matrix (Fin d) (Fin d) ℝ}
    {Y : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = -A) (hY : Yᵀ = -Y) (h : IsCovariant Q.γ A Y)
    {A' : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤} (hA' : adjoint A' = -A') (hAA' : A' = spin A)
    {ψ : States (Bos (Fin d) 𝔤) S} (hψ : ψ ∈ Q.zero C θ) (t : ℝ) :
    l2Flow hA' (hθ.inner_half_cliffordBilin_left (adjoint_spin_skew hY)) volume t ψ ∈
      Q.zero C θ := by
  subst hAA'
  rw [mem_zero_iff hγ] at hψ ⊢
  refine ⟨fun v => ?_, fun u => l2Flow_mem_chargeSpace hθ (adjoint_spin_skew hA)
    (adjoint_spin_skew hY) (C.adjoint_adAll u) (C.adjoint_adAll u) (C.adAll_comp_spin u A).symm
    (C.adAll_comp_spin u Y).symm (hψ.2 u) t⟩
  refine l2Flow_mem_graph_zero hθ (W₀ := Q.famE 𝔤) (W := Q.famF C)
    (R := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Y)) (fun _ _ => rfl)
    (fun v => (contDiff_famF v).differentiable (by simp)) (adjoint_spin_skew hA)
    (adjoint_spin_skew hY) (fun v x => ?_) (fun v x => ?_) hψ.1 t v
  · exact vertex_covariant (R := A) (fun K => h.one v K) x
  · have h1 : HasFDerivAt (Q.famF C v) (-C.quadF' (fun K L =>
        (1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ v) x) x := (C.hasFDerivAt_quadF _ x).neg
    have h2 := quadF_covariant C.toSkewBracket (R := A) (Y := Y)
      (w := fun K L => (1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ v) (fun K L => h.two v K L) x
    rw [h1.fderiv]
    refine Eq.trans ?_ ((congrArg Neg.neg h2).trans (map_neg _ _).symm)
    rw [neg_add]
    rfl

/-- **Lemma 2.2 of the paper, first part**: the states of `K_d(𝔤)` are invariant under all
rotations. -/
theorem zero_le_rotations (hQ : Q.IsGood) (hθ : IsCliffordRep θ) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : Rᵀ = -R) : Q.zero C θ ≤ chargeSpace θ (spin R) (spin (spinRep Q.γ R)) 0 := by
  obtain ⟨W, hW⟩ := hQ.ids R hR
  have hY : (spinRep Q.γ R)ᵀ = -spinRep Q.γ R := by
    rw [hQ.gamma.transpose_spinRep, hR, spinRep_neg]
  set e := EuclideanSpace.basisFun (Fin N) ℝ
  have h1 (K : Fin d) : ∑ r, Matrix.vecMulVec (W K *ᵥ (e r).ofLp) (e r).ofLp = W K := by
    conv_rhs => rw [← mul_one (W K), ← sum_vecMulVec_basis e, mul_sum]
    exact sum_congr rfl fun r _ => (Matrix.mul_vecMulVec _ _ _).symm
  refine zero_le_chargeSpace hθ (ι := Fin N) (E := fun r => Q.E 𝔤 (e r).ofLp)
    (V := fun r => Q.famF C (e r).ofLp) (n := fun r => vertex fun K => W K *ᵥ (e r).ofLp)
    (fun r => (contDiff_famF _).continuous) (adjoint_spin_skew hR) (adjoint_spin_skew hY)
    (fun φ hφ x => ?_) (fun ψ hψ => ?_) fun t ψ hψ =>
      l2Flow_mem_zero hQ.gamma hθ hR hY (hQ.gamma.spinRep_mul hR) _ rfl hψ t
  · have h2 := (allFields (Fin d) (Fin N) 𝔤).sum_anticomm_ids (C := C.toSkewBracket) (h := 1)
      (s := Q.s) (T := Q.T) (fun r => FieldContent.compatible_allFields C.toSkewBracket (e r).ofLp)
      hQ.gamma hθ h1 hR hW ((hφ.differentiable (by simp)) x)
    have h3 (v : Fin N → ℝ) : (allFields (Fin d) (Fin N) 𝔤).D C.toSkewBracket θ Q.γ Q.s Q.T 1 0 v =
        superOp θ (Q.E 𝔤 v) (Q.famF C v) := by
      rw [← D_one_zero hQ.gamma, Theory.D, fewD, fewV_eq_V hQ.gamma, FieldContent.D]
      congr 1
      ext x : 1
      exact FieldContent.toFer_allFields _
    have h4 (r : Fin N) (x) : (allFields (Fin d) (Fin N) 𝔤).lin (fun K => W K *ᵥ (e r).ofLp) x =
        vertex (fun K => W K *ᵥ (e r).ofLp) x := FieldContent.toFer_allFields _
    simp only [h3, h4, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_smul, sub_zero,
      spin_zero, FieldContent.onFer_allFields, map_zero, _root_.zero_apply, smul_zero] at h2
    rw [h2, FieldContent.J, FieldContent.onFer_allFields, FieldContent.onBos_allFields]
  · rw [Submodule.mem_iInf]
    exact fun r => LinearPMap.mem_ker_iff_mem_graph.2 (((mem_zero_iff hQ.gamma).1 hψ).1 _)

/-- **Lemma 2.2 of the paper**: the states of `K_d(𝔤)` are even. -/
theorem zero_le_evenStates (hQ : Q.IsGood) (hθ : IsCliffordRep θ) :
    Q.zero C θ ≤ evenStates (Q.parity θ) := by
  obtain ⟨K, M, hKM, hR⟩ := hQ.plane
  have h1 : Q.Rᵀ = -Q.R := by
    rw [hR, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]
  have h2 : Q.R * Q.R * Q.R = -Q.R := by
    rw [hR]
    simp [sub_mul, mul_sub, hKM, hKM.symm, neg_add_eq_sub]
  refine (zero_le_rotations hQ hθ h1).trans (chargeSpace_le_evenStates hθ (adjoint_spin_skew h1) ?_
    (adjoint_spin_skew (by rw [hQ.gamma.transpose_spinRep, h1, spinRep_neg])))
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, spin_comp, spin_comp, h2, spin_neg]

/-- **Lemma 2.2 of the paper**: all states in `K_d(𝔤)` are even and invariant under all
rotations. -/
theorem zero_le (hQ : Q.IsOne) (hθ : IsCliffordRep θ) :
    Q.zero C θ ≤ evenStates (Q.parity θ) ∧ ∀ F : Matrix (Fin d) (Fin d) ℝ, Fᵀ = -F →
      Q.zero C θ ≤ chargeSpace θ (spin F) (spin (spinRep Q.γ F)) 0 :=
  ⟨zero_le_evenStates hQ.isGood hθ, fun _ hF => zero_le_rotations hQ.isGood hθ hF⟩

/-! ### The eigenvalues of the charges -/

/-- The space `K_d(𝔤)` contains an eigenvector of every rotation of the fermions which commutes with
the matrices `γ_i`. -/
theorem exists_zero_charge (hγ : IsGamma Q.γ) (hθ : IsCliffordRep θ) {X : Matrix (Fin N) (Fin N) ℝ}
    (hX : Xᵀ = -X) (h : ∀ K, X * Q.γ K = Q.γ K * X) (h0 : Q.zero C θ ≠ ⊥) :
    ∃ c : ℝ, Q.zero C θ ⊓ chargeSpace θ 0 (spin X) c ≠ ⊥ :=
  exists_mem_chargeSpace hθ (adjoint_spin_skew hX) (by simp) (fun t _ hψ =>
    l2Flow_mem_zero (A := 0) hγ hθ (by simp) hX (fun K => by simp [h K]) (by simp)
      spin_zero.symm hψ t) h0

/-- A state of `K_d(𝔤)` has the charge `(A, S(A) + X)` if it has the charge `(0, X)`. -/
theorem mem_chargeSpace_of_zero (hQ : Q.IsGood) (hθ : IsCliffordRep θ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) {B X : Matrix (Fin N) (Fin N) ℝ}
    (hB : B = spinRep Q.γ A + X) {c : ℝ} {ψ : States (Bos (Fin d) 𝔤) S} (hψ : ψ ∈ Q.zero C θ)
    (h : ψ ∈ chargeSpace θ 0 (spin X) c) : ψ ∈ chargeSpace θ (spin A) (spin B) c := by
  have h1 := mem_chargeSpace_add (zero_le_rotations hQ hθ hA hψ) h
  rwa [add_zero, zero_add, ← spin_add, ← hB] at h1

/-- **The reflection of Lemma 2.3.** Let `Ω` be a skew matrix with `Ω² = -1` which anticommutes with
the `γ_i`. The reflection `x ↦ -x` with a lift of `Ω` to the values preserves `K_d(𝔤)`, and changes
the sign of the charges `X`, skew, with `X Ω = -Ω X`. -/
theorem exists_reflection (hγ : IsGamma Q.γ) (hθ : IsCliffordRep θ) {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ωᵀ = -Ω) (hΩΩ : Ω * Ω = -1) (h : ∀ K, Ω * Q.γ K = -(Q.γ K * Ω))
    {X : Matrix (Fin N) (Fin N) ℝ} (hXs : Xᵀ = -X) (hX : X * Ω = -(Ω * X)) {c : ℝ}
    (h0 : Q.zero C θ ⊓ chargeSpace θ 0 (spin X) c ≠ ⊥) :
    Q.zero C θ ⊓ chargeSpace θ 0 (spin X) (-c) ≠ ⊥ := by
  have hB : adjoint (spin Ω : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) = -spin Ω := adjoint_spin_skew hΩ
  have hsq (v : Bos (Fin N) 𝔤) : spin Ω (spin Ω v) = -v := by
    have h1 := congr($(spin_comp (U := 𝔤) Ω Ω) v)
    rwa [hΩΩ, spin_neg, spin_one] at h1
  have hflow (v : Bos (Fin N) 𝔤) : spaceFlow hB (Real.pi / 2) v = spin Ω v := by
    rw [spaceFlow_apply, NormedSpace.exp_smul_of_pow_three]
    · simp [hsq]
    · ext v : 1
      exact hsq (spin Ω v)
  set U := (spaceFlow hB (Real.pi / 2)).symm
  have hU (v : Bos (Fin N) 𝔤) : U v = -spin Ω v := by
    rw [LinearIsometryEquiv.symm_apply_eq, map_neg, hflow, hsq, neg_neg]
  set W := valueFlow (hθ.inner_half_cliffordBilin_left hB) (Real.pi / 2)
  have hW (v : Bos (Fin N) 𝔤) (x : S) : W (θ v x) = θ (U v) (W x) := by
    rw [← valueFlow_cliffordRep hθ hB, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨ψ, ⟨hψ, hψc⟩, hψ0⟩ := (Submodule.ne_bot_iff _).1 h0
  replace hψ := (mem_zero_iff hγ).1 hψ
  refine (Submodule.ne_bot_iff _).2 ⟨Lp.transport volume
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv W ψ, ⟨(mem_zero_iff hγ).2 ⟨fun b => ?_,
      fun u => ?_⟩, ?_⟩, by simpa using hψ0⟩
  · -- the supercharge `D_a` with `a = Ω b` becomes `D_b`
    have h1 (K : Fin d) : Ω *ᵥ (Q.γ K *ᵥ (Ω *ᵥ b)) = Q.γ K *ᵥ b := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, neg_mul, mul_assoc, hΩΩ]
      simp
    have h2 (K L : Fin d) : Ω *ᵥ ((1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ (Ω *ᵥ b)) =
        -((1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ b) := by
      have h3 : Ω * (Q.γ K * Q.γ L) * Ω = -(Q.γ K * Q.γ L) := by
        rw [← mul_assoc, h, neg_mul, mul_assoc (Q.γ K), h, mul_neg, neg_neg, mul_assoc,
          mul_assoc, hΩΩ]
        simp
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3, Matrix.neg_mulVec,
        smul_neg]
    have h3 := isEquivariant_superOp_isometry (R := .neg ℝ) (E := Q.E 𝔤 (Ω *ᵥ b)) (E' := Q.E 𝔤 b)
      (V := Q.famF C (Ω *ᵥ b)) (V' := Q.famF C b) hW (fun x => ?_) fun x => ?_
    · have h4 := (h3.transport_mem_graph_closedOp_iff (μ := volume)
        (isLocallyBounded_superOp _ _ (contDiff_famF _).continuous)
        (isLocallyBounded_superOp _ _ (contDiff_famF _).continuous)).2 (hψ.1 (Ω *ᵥ b))
      rwa [map_zero] at h4
    · have h4 := vertex_covariant (R := (0 : Matrix (Fin d) (Fin d) ℝ)) (Y := Ω)
        (n' := fun K => Q.γ K *ᵥ b) (n := fun K => Q.γ K *ᵥ (Ω *ᵥ b)) (fun K => by rw [h1]; simp) x
      rw [spin_zero, _root_.zero_apply, map_zero, add_zero] at h4
      rw [hU, E, E, ← h4]
      simp
    · have h4 := quadF_covariant C.toSkewBracket (R := (0 : Matrix (Fin d) (Fin d) ℝ)) (Y := Ω)
        (w' := fun K L => -((1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ b))
        (w := fun K L => (1 / 2 : ℝ) • (Q.γ K * Q.γ L) *ᵥ (Ω *ᵥ b)) (fun K L => by rw [h2]; simp) x
      rw [spin_zero, _root_.zero_apply, map_zero, add_zero] at h4
      have h5 : Q.F C b (-x) = Q.F C b x := by simpa using F_smul (C := C) (Q := Q) b (-1) x
      change -Q.F C b (-x) = U (-Q.F C (Ω *ᵥ b) x)
      rw [hU, map_neg, neg_neg, h5]
      refine Eq.trans ?_ h4
      ext α
      simp [F, SkewBracket.quadF_apply]
  · refine transport_mem_chargeSpace hθ hW (C.adjoint_adAll u) (C.adjoint_adAll u)
      (C.adjoint_adAll u) (C.adjoint_adAll u) (by simp) (fun v => ?_) (hψ.2 u)
    rw [hU, hU, map_neg]
    exact congrArg Neg.neg congr($(C.adAll_comp_spin u Ω) v)
  · have h1 := transport_mem_chargeSpace (R := .neg ℝ) (A₂ := 0) (B₂ := -spin X) hθ hW (by simp)
      (by simp) (adjoint_spin_skew hXs) (by rw [map_neg, adjoint_spin_skew hXs]) (by simp)
      (fun v => ?_) hψc
    · simpa using mem_chargeSpace_neg h1
    · have h2 := congr($(congrArg (spin (U := 𝔤)) hX) v)
      rw [spin_neg, ← spin_comp, ← spin_comp] at h2
      rw [hU, hU, map_neg, _root_.neg_apply, neg_neg]
      exact h2

/-- The matrix `Ω` for three matrices. -/
theorem exists_reflection_three {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ∃ Ω : Matrix (Fin 4) (Fin 4) ℝ,
    Ωᵀ = -Ω ∧ Ω * Ω = -1 ∧ (∀ K, Ω * gam3 ε K = -(gam3 ε K * Ω)) ∧ T3 ε * Ω = -(Ω * T3 ε) := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hN := (table_gam3 e).size
  have hc : (allBelow 2 fun e =>
      (add (transp 2 4 [(7, 1)]) [(7, 1)]).isEmpty &&
      ((add (mul 2 4 [(7, 1)] [(7, 1)]) [(0, 1)]).isEmpty &&
      ((allBelow 3 fun K => (add (mul 2 4 [(7, 1)] (tab3 e K))
        (mul 2 4 (tab3 e K) [(7, 1)])).isEmpty) &&
      (add (mul 2 4 (tabT 2 4 (tab3 e)) [(7, 1)])
        (mul 2 4 [(7, 1)] (tabT 2 4 (tab3 e)))).isEmpty))) = true := by decide +kernel
  have h := allBelow_iff.1 hc e he
  simp only [Bool.and_eq_true, allBelow_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have key {l l' : List (ℕ × ℤ)} (h : (add l l').isEmpty = true) :
      eval 2 4 ℝ l = -eval 2 4 ℝ l' := by
    have h5 := eval_eq_zero_of_isEmpty (n := 2) (N := 4) (R := ℝ) h
    rw [eval_add] at h5
    exact eq_neg_of_add_eq_zero_left h5
  have h1 := key h1
  have h2 := key h2
  have h4 := key h4
  rw [eval_transp] at h1
  rw [eval_mul hN, ← one_eq_eval] at h2
  rw [eval_mul hN, eval_mul hN, ← T3_eq_eval] at h4
  refine ⟨eval 2 4 ℝ [(7, 1)], h1, h2, fun K => ?_, h4⟩
  have h5 := key (h3 K K.2)
  rwa [eval_mul hN, eval_mul hN, ← (table_gam3 e).eq_eval] at h5

/-- **Lemma 2.3 of the paper**: if `K_d(𝔤) ≠ 0`, then it contains a joint eigenvector of the charges
with `S ≤ 0`. (For semisimple `𝔤 ≠ 0` this is a step in a proof that `K_d(𝔤) = 0`. For `𝔤 = 0` the
space `K_d(𝔤) = S` is not zero, and the charges are zero.) -/
theorem exists_charge (hQ : Q.IsOne) (hθ : IsCliffordRep θ) {ψ : States (Bos (Fin d) 𝔤) S}
    (hψ : ψ ∈ Q.zero C θ) (h0 : ψ ≠ 0) :
    ∃ c : Fin Q.n → ℝ, (∀ i, i.val = 0 → c i ≤ 0) ∧ Q.zero C θ ⊓ Q.charge θ c ≠ ⊥ := by
  replace h0 := (Submodule.ne_bot_iff _).2 ⟨ψ, hψ, h0⟩
  have hG := hQ.isGood
  cases hQ with
  | @three ε hε =>
    obtain ⟨c, hc⟩ := exists_zero_charge (X := -T3 ε) hG.gamma hθ
      (by rw [Matrix.transpose_neg, T3_transpose hε])
      (fun K => by rw [neg_mul, mul_neg]; exact congrArg Neg.neg (T3_comm hε K)) h0
    -- the sign of `c` can be chosen
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, c ≤ 0 ∧
        (theory3 ε).zero C θ ⊓ chargeSpace θ 0 (spin (-T3 ε)) c ≠ ⊥ := by
      rcases le_total c 0 with h | h
      · exact ⟨c, h, hc⟩
      · obtain ⟨Ω, h1, h2, h3, h4⟩ := exists_reflection_three hε
        exact ⟨-c, neg_nonpos.2 h, exists_reflection hG.gamma hθ h1 h2 h3
          (by rw [Matrix.transpose_neg, T3_transpose hε]) (by rw [neg_mul, h4, mul_neg]) hc⟩
    obtain ⟨ψ, ⟨hψ, hψc⟩, hψ0⟩ := (Submodule.ne_bot_iff _).1 hc
    refine ⟨fun _ => c, fun _ _ => hc0, (Submodule.ne_bot_iff _).2 ⟨ψ, ⟨hψ, ?_⟩, hψ0⟩⟩
    refine Submodule.mem_iInf _ |>.2 fun i => mem_chargeSpace_of_zero hG hθ (hG.skew_A i) ?_ hψ hψc
    change -spinRep _ _ - T3 ε = spinRep _ (-_) + -T3 ε
    rw [spinRep_neg, sub_eq_add_neg]
    rfl
  | @five ε δ hε hδ =>
    have hγ := isGamma_gam5 hε
    obtain ⟨c, hc⟩ := exists_zero_charge (X := -((1 / 2 : ℝ) • unit5 0)) hG.gamma hθ
      (by rw [Matrix.transpose_neg, Matrix.transpose_smul, (unit5_mul 0 0).1, smul_neg])
      (fun K => by
        rw [neg_mul, mul_neg, Matrix.smul_mul, Matrix.mul_smul]
        exact congrArg (fun M => -((1 / 2 : ℝ) • M)) (unit5_comm hε 0 K)) h0
    obtain ⟨ψ, ⟨hψ, hψc⟩, hψ0⟩ := (Submodule.ne_bot_iff _).1 hc
    refine ⟨![0, c], fun i hi => ?_, (Submodule.ne_bot_iff _).2 ⟨ψ, ⟨hψ, ?_⟩, hψ0⟩⟩
    · obtain rfl : i = (0 : Fin 2) := Fin.ext hi
      exact le_rfl
    · refine Submodule.mem_iInf _ |>.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · exact zero_le_rotations hG hθ (hG.skew_A (0 : Fin 2)) hψ
      · refine mem_chargeSpace_of_zero hG hθ (hG.skew_A (1 : Fin 2)) ?_ hψ hψc
        change B5 ε = spinRep (gam5 ε) _ + -((1 / 2 : ℝ) • unit5 0)
        rw [B5, sub_eq_add_neg]
        rfl

end Theory

end LeanD0D4
