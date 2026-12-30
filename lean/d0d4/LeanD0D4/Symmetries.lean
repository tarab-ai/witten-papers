/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSquares
import LeanD0D4.D4LowerBound
import LeanD0D4.D4Rotations
import LeanD0D4.Parity
import LeanD0D4.WallSquare

/-!
# Symmetries of the supercharges on the states

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The behaviour of the supercharges `D_a(h, m)` under rotations and gauge transformations, for every
model of the type `FieldContent`.

  * `vertex_covariant`, `quadF_covariant`     rotations and the linear and quadratic parts of the
                                              supercharges
  * `IsGamma.spinRep_mulVec`, `IsGamma.spinRep_mulVec_two`   the conditions for `E_a` and `B_a`
  * `quadF_gauge`                             gauge transformations and the quadratic part
  * `ids_rotation`                            for the nine matrices of size 16 every rotation is a
                                              sum of anticommutators with all sixteen supercharges
  * `FieldContent.integral_gauge_eq_zero`     a gauge transformation with a parameter that depends
                                              on the point is orthogonal to the invariant states
  * `FieldContent.Compatible.mem_graph_zero`  invariant states which are annihilated by one
                                              supercharge `D_u(h, 0)` are annihilated by all

In the papers the generators of `so(9)` which are not in `so(5) ⊕ so(4)` are found by a group
theoretic argument; here `ids_rotation` treats all of them in one computation.

Papers: papers/one-bound-state Section 3, papers/bound-states-groups Section 2.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel PauliString
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {γ : κ → Matrix σ σ ℝ} {R : Matrix κ κ ℝ}

/-! ### Rotations and gauge transformations of the fields -/

omit [DecidableEq κ] [DecidableEq σ] in
/-- The maps `z ↦ ∑ K, n_K ⊗ z_K` with `n'_K + ∑ M, R_MK n_M = Y n_K` rotate into each other. -/
theorem vertex_covariant {n n' : κ → σ → ℝ} {Y : Matrix σ σ ℝ}
    (h : ∀ K, n' K + ∑ M, R M K • n M = Y *ᵥ n K) (z : Bos κ U) :
    (vertex n' z : Bos σ U) + vertex n (spin R z) = spin Y (vertex n z) := by
  have h1 : (Matrix.of fun α K => n' K α) + (Matrix.of fun α K => n K α) * R =
      Y * Matrix.of fun α K => n K α := by
    ext α K
    have h2 := congrFun (h K) α
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm (R _ K)] using h2
  have h2 := congr($(congrArg (spin (U := U)) h1) z)
  rwa [spin_add, ← spin_comp, ← spin_comp] at h2

/-- `n_K = γ_K a` with `Y = S(R)`. -/
theorem IsGamma.spinRep_mulVec (hγ : IsGamma γ) (hR : Rᵀ = -R) (a : σ → ℝ) (K : κ) :
    γ K *ᵥ (spinRep γ R *ᵥ a) + ∑ M, R M K • γ M *ᵥ a = spinRep γ R *ᵥ (γ K *ᵥ a) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hγ.spinRep_mul hR, Matrix.add_mulVec,
    Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

omit [DecidableEq κ] [DecidableEq σ] in
/-- The quadratic maps `B(z) = ∑ K L, w_KL ⊗ [z_K, z_L]` rotate into each other:
`B'(z) + dB(z) (R z) = Y B(z)`. -/
theorem quadF_covariant (C : SkewBracket U) {w w' : κ → κ → σ → ℝ} {Y : Matrix σ σ ℝ}
    (h : ∀ K L, w' K L + ∑ M, (R M L • w K M + R M K • w M L) = Y *ᵥ w K L) (z : Bos κ U) :
    C.quadF w' z + C.quadF' w z (spin R z) = spin Y (C.quadF w z) := by
  ext α
  have h1 (K L : κ) : ∑ β, Y α β * w K L β =
      w' K L α + ∑ M, (R M L * w K M α + R M K * w M L α) := by
    simpa [Matrix.mulVec, dotProduct] using (congrFun (h K L) α).symm
  have h2 : ∑ K, ∑ M, (w M K α) • C.br (z K) (∑ L, R M L • z L) =
      -∑ K, ∑ L, (∑ M, R M K * w M L α) • C.br (z K) (z L) := by
    rw [sum_comm (f := fun K L => (∑ M, R M K * w M L α) • C.br (z K) (z L)), ← sum_neg_distrib]
    refine sum_congr rfl fun K _ => ?_
    simp only [map_sum, map_smul, smul_sum, sum_smul, smul_smul, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun L _ => sum_congr rfl fun M _ => ?_
    rw [C.br_swap (z L), smul_neg, neg_neg, mul_comm]
  have h3 : ∑ K, ∑ M, (w K M α) • C.br (z K) (∑ L, R M L • z L) =
      ∑ K, ∑ L, (∑ M, R M L * w K M α) • C.br (z K) (z L) := by
    refine sum_congr rfl fun K _ => ?_
    simp only [map_sum, map_smul, smul_sum, sum_smul, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun L _ => sum_congr rfl fun M _ => by rw [mul_comm]
  have h4 : ∑ β, Y α β • ∑ K, ∑ L, w K L β • C.br (z K) (z L) =
      ∑ K, ∑ L, (∑ β, Y α β * w K L β) • C.br (z K) (z L) := by
    simp only [smul_sum, sum_smul, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun K _ => sum_comm
  rw [PiLp.add_apply, C.quadF'_apply, C.quadF_apply, spin_apply]
  simp only [spin_apply, C.quadF_apply, sub_smul, sum_sub_distrib, h2, h3, h4, h1, add_smul,
    sum_add_distrib]
  abel

/-- `w_KL = ½ γ_K γ_L a` with `Y = S(R)`. -/
theorem IsGamma.spinRep_mulVec_two (hγ : IsGamma γ) (hR : Rᵀ = -R) (a : σ → ℝ) (K L : κ) :
    (1 / 2 : ℝ) • (γ K * γ L) *ᵥ (spinRep γ R *ᵥ a) + ∑ M, (R M L • (1 / 2 : ℝ) • (γ K * γ M) *ᵥ a +
      R M K • (1 / 2 : ℝ) • (γ M * γ L) *ᵥ a) =
        spinRep γ R *ᵥ ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) := by
  have h1 : spinRep γ R * (γ K * γ L) = γ K * γ L * spinRep γ R + ∑ M, (R M L • (γ K * γ M) +
      R M K • (γ M * γ L)) := by
    rw [← mul_assoc, hγ.spinRep_mul hR, add_mul, mul_assoc, hγ.spinRep_mul hR, mul_add, mul_sum,
      sum_mul, sum_add_distrib, mul_assoc, add_assoc]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.add_mulVec,
    Matrix.sum_mulVec, smul_add, smul_sum]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_comm (1 / 2 : ℝ)]

omit [DecidableEq κ] [DecidableEq σ] in
/-- `B_a'(z) [u, z] = [u, B_a(z)]`, if `u` acts by derivations. -/
theorem quadF_gauge (C : SkewBracket U) {u : U}
    (hu : ∀ x y, C.br u (C.br x y) = C.br (C.br u x) y + C.br x (C.br u y)) (w : κ → κ → σ → ℝ)
    (z : Bos κ U) : C.quadF' w z (C.adAll u z) = C.adAll u (C.quadF w z) := by
  ext α
  rw [C.quadF'_apply, C.adAll_apply, C.quadF_apply]
  simp only [C.adAll_apply, map_sum, map_smul, hu, sub_smul, smul_add, sum_sub_distrib,
    sum_add_distrib]
  rw [sum_comm (f := fun K L => w L K α • C.br (z K) (C.br u (z L))), sub_eq_iff_eq_add, add_comm,
    ← add_assoc, right_eq_add, ← sum_add_distrib]
  refine sum_eq_zero fun K _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun L _ => ?_
  rw [C.br_swap (z L), smul_neg, neg_add_cancel]

/-! ### Rotations as sums of anticommutators -/

/-- The matrices `N_M = (9/112) ∑ K, R_KM Γ_K + (1/28) Γ_M S(R)`. -/
noncomputable def Nall (R : Matrix (Fin 9) (Fin 9) ℝ) (M : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  (9 / 112 : ℝ) • ∑ K, R K M • Gam K + (1 / 28 : ℝ) • (Gam M * spinRep Gam R)

theorem ids_Erot (i j : Fin 9) : Ids Gam (Nall (Erot i j)) (Erot i j) 0 0 := by
  have hc : allBelow 9 (fun i => allBelow 9 fun j =>
      forceList (Table.listS 4 16 9 tab9 (erot i j)) fun l =>
        Table.idsCheck 4 16 9 tab9 (fun K M => 112 * erot i j K M) [] (fun _ _ _ => 0) fun M =>
          add (smul 9 (sumUpTo 9 fun K => smul (erot i j K M) (tab9 K))) (mul 4 16 (tab9 M) l)) =
      true := by decide +kernel
  have h1 := allBelow_iff.1 (allBelow_iff.1 hc i i.2) j j.2
  rw [forceList_eq] at h1
  refine Table.ids table_Gam isGamma_Gam (D := 112) (by norm_num) (fun M => ?_) (fun K M => ?_)
    (by simp) (by simp) h1
  · rw [eval_add, eval_smul, Table.eval_sumUpTo_fin, eval_mul table_Gam.size,
      Table.eval_listS table_Gam (R := Erot i j) (D := 1) (fun K M => by simp [Erot_apply]),
      ← Gam_eq_eval, Nall]
    simp only [eval_smul, ← Gam_eq_eval, ← Erot_apply, Matrix.mul_smul]
    push_cast
    module
  · rw [Erot_apply]
    push_cast
    ring

/-- **Every rotation is a sum of anticommutators with the sixteen supercharges**: the three
identities for the matrices `N_M`, for all `R ∈ so(9)`. -/
theorem ids_rotation {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : Rᵀ = -R) : Ids Gam (Nall R) R 0 0 := by
  have hadd (R R' : Matrix (Fin 9) (Fin 9) ℝ) (h : Ids Gam (Nall R) R 0 0)
      (h' : Ids Gam (Nall R') R' 0 0) : Ids Gam (Nall (R + R')) (R + R') 0 0 := by
    have h1 := h.add h'
    rw [add_zero, add_zero] at h1
    convert h1 using 1
    funext M
    simp only [Nall, Pi.add_apply, Matrix.add_apply, add_smul, sum_add_distrib, spinRep_add,
      mul_add, smul_add]
    abel
  have hsmul (c : ℝ) (R : Matrix (Fin 9) (Fin 9) ℝ) (h : Ids Gam (Nall R) R 0 0) :
      Ids Gam (Nall (c • R)) (c • R) 0 0 := by
    have h1 := h.smul c
    rw [smul_zero, smul_zero] at h1
    convert h1 using 1
    funext M
    simp only [Nall, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, spinRep_smul,
      Matrix.mul_smul, smul_add, smul_sum, smul_comm c]
  have hzero : Ids Gam (Nall 0) 0 0 0 := by simpa using hsmul 0 _ (ids_Erot 0 0)
  rw [eq_sum_Erot hR]
  exact sum_induction _ (fun R => Ids Gam (Nall R) R 0 0) hadd hzero fun i _ =>
    sum_induction _ (fun R => Ids Gam (Nall R) R 0 0) hadd hzero fun j _ => hsmul _ _ (ids_Erot i j)

/-! ### Symmetries of the supercharges -/

namespace FieldContent

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  (F : FieldContent κ σ U Z Θ) (C : SkewBracket U)

omit [DecidableEq κ] [DecidableEq σ] in
theorem adjoint_onBos_adAll (u : U) :
    adjoint (F.onBos (C.adAll u)) = -F.onBos (C.adAll u) := by
  rw [adjoint_onBos, C.adjoint_adAll]
  ext1 z
  simp

variable [MeasurableSpace Z] [BorelSpace Z] {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

omit [DecidableEq κ] [DecidableEq σ] [FiniteDimensional ℂ S] [MeasurableSpace Z]
  [BorelSpace Z] in
/-- The generators of the gauge transformations are linear in the parameter. -/
theorem G_sum_smul {ι : Type*} (I : Finset ι) (c : ι → ℝ) (u : ι → U) (φ : Z → S) (z : Z) :
    F.G C θ (∑ i ∈ I, c i • u i) φ z = ∑ i ∈ I, c i • F.G C θ (u i) φ z := by
  let g : U →ₗ[ℝ] S :=
    { toFun := fun u => F.G C θ u φ z
      map_add' := fun u v => by
        simp only [G, rotOp, C.adAll_add, onBos_add, onFer_add, map_add, _root_.add_apply]
        module
      map_smul' := fun c u => by
        simp only [G, rotOp, C.adAll_smul, onBos_smul, onFer_smul, map_smul, _root_.smul_apply,
          RingHom.id_apply]
        module }
  change g _ = ∑ i ∈ I, c i • g (u i)
  simp only [map_sum, map_smul]

omit [DecidableEq κ] [DecidableEq σ] [FiniteDimensional ℂ S] in
/-- **Gauge transformations with a parameter which depends on the point.** Let `l(z)` be a linear
function with values in the space `W` of generators, with `l([u, z]) = [u, l(z)]`. Then `G(l(z)) φ`
is orthogonal to the invariant states, times a radial function `χ`. -/
theorem integral_gauge_eq_zero (W : Submodule ℝ U) (l : Z →L[ℝ] U) (hl : ∀ z, l z ∈ W)
    (hl' : ∀ u ∈ W, ∀ z, l (F.onBos (C.adAll u) z) = C.br u (l z)) {ψ : States Z S}
    (hψ : ψ ∈ F.gaugeSpace C θ (W : Set U)) {φ : Z → S} {χ : Z → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hχ : ContDiff ℝ ∞ χ)
    (hrad : ∀ z (A : Z →L[ℝ] Z), adjoint A = -A → fderiv ℝ χ z (A z) = 0) :
    ∫ z, ⟪F.G C θ (l z) φ z, χ z • ψ z⟫_ℂ = 0 := by
  set b := stdOrthonormalBasis ℝ W
  have hsum (u : U) (hu : u ∈ W) : u = ∑ i, ⟪(b i : U), u⟫_ℝ • (b i : U) := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
    rw [Submodule.coe_sum] at h1
    refine h1.symm.trans (sum_congr rfl fun i _ => ?_)
    rw [Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner]
  set f : Fin (Module.finrank ℝ W) → Z → ℝ := fun i z => χ z * ⟪(b i : U), l z⟫_ℝ with hf
  have hfs (i) : ContDiff ℝ ∞ (f i) := hχ.mul (contDiff_const.inner ℝ l.contDiff)
  have hf0 (i) (z : Z) : fderiv ℝ (f i) z (F.onBos (C.adAll (b i : U)) z) = 0 := by
    have h1 : HasFDerivAt (fun z => ⟪(b i : U), l z⟫_ℝ) (innerSL ℝ (b i : U) ∘L l) z :=
      (innerSL ℝ (b i : U) ∘L l).hasFDerivAt
    have h2 : fderiv ℝ (f i) z = _ := ((hχ.differentiable (by simp) z).hasFDerivAt.mul h1).fderiv
    rw [h2, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      hrad z _ (F.adjoint_onBos_adAll C _), smul_zero, add_zero]
    change χ z • ⟪(b i : U), l (F.onBos (C.adAll (b i : U)) z)⟫_ℝ = 0
    rw [hl' _ (b i).2, real_inner_comm, C.inner_br, real_inner_comm, C.br_self, inner_zero_left,
      neg_zero, smul_zero]
  have h1 (z : Z) : ⟪F.G C θ (l z) φ z, χ z • ψ z⟫_ℂ =
      ∑ i, ⟪F.G C θ (b i : U) (fun y => f i y • φ y) z, ψ z⟫_ℂ := by
    have h2 (i) := rotOp_fun_smul (θ := θ) (B := F.onFer (C.adAll (b i : U)))
      ((hfs i).differentiable (by simp) z) (hφ.differentiable (by simp) z) (hf0 i z)
    have h3 : F.G C θ (l z) φ z = ∑ i, ⟪(b i : U), l z⟫_ℝ • F.G C θ (b i : U) φ z := by
      conv_lhs => rw [hsum (l z) (hl z), F.G_sum_smul C]
    rw [h3, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [show F.G C θ (b i : U) (fun y => f i y • φ y) z = _ from h2 i, hf]
    change _ = ⟪(χ z * ⟪(b i : U), l z⟫_ℝ) • F.G C θ (b i : U) φ z, ψ z⟫_ℂ
    simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring
  have h2 (i) : ∫ z, ⟪F.G C θ (b i : U) (fun y => f i y • φ y) z, ψ z⟫_ℂ = 0 := by
    have h3 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hψ (b i : U)) (b i).2
    exact (h3 _ ((hfs i).smul hφ) hc.smul_left).trans (by rw [Complex.ofReal_zero, zero_mul])
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => ?_]
  · exact sum_eq_zero fun i _ => h2 i
  · refine MemLp.integrable_inner ℂ (Continuous.memLp_of_hasCompactSupport ?_ ?_) (Lp.memLp ψ)
    · rw [G, rotOp_eq_flowGen]
      exact (continuous_flowGen (((hfs i).smul hφ).of_le (by simp))).const_smul _
    · rw [G, rotOp_eq_flowGen]
      exact (hasCompactSupport_flowGen hc.smul_left).smul_left (f := fun _ => -Complex.I)

variable {F C}

/-- **One supercharge is enough**: an invariant state which is annihilated by one supercharge
`D_u(h, 0)` with a unit vector `u` is annihilated by every other one. The squares of the two
supercharges differ by a gauge transformation. -/
theorem Compatible.mem_graph_zero {u a : σ → ℝ} (hu : F.Compatible C γ u) (ha : F.Compatible C γ a)
    (hγ : IsGamma γ) (hF : Fierz γ) (hθ : IsCliffordRep θ) (hu1 : u ⬝ᵥ u = 1) (ha1 : a ⬝ᵥ a = 1)
    (hq : ∀ z, ‖(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) : Bos σ U)‖ =
      ‖(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ u) (F.bos z) : Bos σ U)‖)
    (W : Submodule ℝ U) (hWu : ∀ z, gaugePar γ u (F.bos z) ∈ W)
    (hWa : ∀ z, gaugePar γ a (F.bos z) ∈ W)
    (hW : ∀ v ∈ W, ∀ z, C.adAll v (F.bos z) ∈ Set.range F.bos) (s : κ → ℝ) (T : Matrix σ σ ℝ)
    (h : ℝ) {ψ : States Z S} (hψ : ψ ∈ F.gaugeSpace C θ (W : Set U))
    (h0 : (ψ, 0) ∈ ((F.D C θ γ s T h 0 u).closedOp volume).graph) :
    (ψ, 0) ∈ ((F.D C θ γ s T h 0 a).closedOp volume).graph := by
  refine mem_graph_zero_of_apply_apply hθ (hu.norm_E hγ hu1) (F.contDiff_V C γ s T h 0 _)
    (F.contDiff_V C γ s T h 0 _) (c := 1) h0 fun φ χ hφ hc hχ hχc hrad => ?_
  change ∫ z, ⟪(F.D C θ γ s T h 0 a).apply ((F.D C θ γ s T h 0 a).apply φ) z, χ z • ψ z⟫_ℂ =
    ((1 : ℝ) : ℂ) *
      ∫ z, ⟪(F.D C θ γ s T h 0 u).apply ((F.D C θ γ s T h 0 u).apply φ) z, χ z • ψ z⟫_ℂ
  let l : Z →L[ℝ] U := LinearMap.toContinuousLinearMap
    ((gaugePar γ a - gaugePar γ u) ∘ₗ F.bos.toLinearMap)
  have hl (z : Z) : l z = gaugePar γ a (F.bos z) - gaugePar γ u (F.bos z) := rfl
  have h1 := F.integral_gauge_eq_zero C W l (fun z => W.sub_mem (hWa z) (hWu z))
    (fun v hv z => by
      rw [hl, onBos_apply, F.bos_toBos (hW v hv z), hl, map_sub]
      simp only [gaugePar_apply, map_sum, map_smul, C.adAll_apply]) hψ hφ hc hχ hrad
  have h2 (z : Z) : F.G C θ (l z) φ z =
      F.G C θ (gaugePar γ a (F.bos z)) φ z - F.G C θ (gaugePar γ u (F.bos z)) φ z := by
    have h3 := F.G_sum_smul C (θ := θ) univ ![1, -1]
      ![gaugePar γ a (F.bos z), gaugePar γ u (F.bos z)] φ z
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      neg_smul, ← sub_eq_add_neg] at h3
    exact h3
  have hi {a : σ → ℝ} : Integrable fun z =>
      ⟪(F.D C θ γ s T h 0 a).apply ((F.D C θ γ s T h 0 a).apply φ) z, χ z • ψ z⟫_ℂ := by
    have h3 := contDiff_superOp_apply (θ := θ) (F.E γ a) (F.contDiff_V C γ s T h 0 a)
      (contDiff_superOp_apply (θ := θ) (F.E γ a) (F.contDiff_V C γ s T h 0 a) hφ)
    refine (MemLp.integrable_inner ℂ ((hχ.continuous.smul h3.continuous).memLp_of_hasCompactSupport
      hχc.smul_right) (Lp.memLp ψ)).congr (.of_forall fun z => ?_)
    simp only [← Complex.coe_smul, Pi.smul_apply', inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rfl
  rw [Complex.ofReal_one, one_mul, ← sub_eq_zero, ← integral_sub hi hi, ← mul_zero (h : ℂ), ← h1,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h3 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  change ⟪_, _⟫_ℂ - ⟪_, _⟫_ℂ = (h : ℂ) * ⟪_, _⟫_ℂ
  rw [← inner_sub_left, ha.D_massless_sq hγ hF hθ ha1 s T h h3 z,
    hu.D_massless_sq hγ hF hθ hu1 s T h h3 z, hq, h2, ← Complex.conj_ofReal, ← inner_smul_left,
    Complex.coe_smul]
  congr 1
  module

end FieldContent

end LeanD0D4
