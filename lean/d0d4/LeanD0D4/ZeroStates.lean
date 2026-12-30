/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Symmetries

/-!
# Sectors and zero vectors of the matrix models

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

For every model of the type `FieldContent`:

  * `FieldContent.D_eq_massD`           the supercharge `D_a(h, m)` as an operator `massD`
  * `FieldContent.Fits`                 a map of all fields maps the fields of the model to
                                        themselves
  * `FieldContent.Fits.lin_comm`, `FieldContent.Fits.quad_comm`   linear and quadratic parts which
                                        commute with a symmetry
  * `FieldContent.FitsMass.isSector_gaugeSpace`  the gauge-invariant states are a sector
  * `FieldContent.FitsMass.isSector_rotSpace`    the same for a rotation which fixes the spinor `a`
  * `FieldContent.l2Flow_mem_graph_zero_family`   symmetries preserve the common zero vectors of a
                                        family of supercharges
  * `FieldContent.l2Flow_mem_graph_zero_rot`, `FieldContent.l2Flow_mem_gaugeSpace`
                                        rotations preserve the common zero vectors of the
                                        supercharges and the gauge-invariant states
  * `FieldContent.mem_graph_zero_smul`  zero vectors for the spinor `a` are zero vectors for `c a`

Papers: papers/one-bound-state Section 3, papers/bound-states-groups Section 2.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

namespace FieldContent

variable {κ σ : Type*} [Fintype κ] [Fintype σ]
variable {U Z Θ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  {F : FieldContent κ σ U Z Θ} {C : SkewBracket U}

variable (F) in
/-- The maps `A` of the bosons and `B` of the fermions map the fields of the model to
themselves. -/
structure Fits (A : Bos κ U →L[ℝ] Bos κ U) (B : Bos σ U →L[ℝ] Bos σ U) : Prop where
  bos : ∀ z, A (F.bos z) ∈ Set.range F.bos
  fer : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer

theorem Fits.bos_onBos {A : Bos κ U →L[ℝ] Bos κ U} {B : Bos σ U →L[ℝ] Bos σ U} (h : F.Fits A B)
    (z : Z) : F.bos (F.onBos A z) = A (F.bos z) := by rw [onBos_apply, F.bos_toBos (h.bos z)]

omit [FiniteDimensional ℝ U] in
theorem fits_allFields (A : Bos κ U →L[ℝ] Bos κ U) (B : Bos σ U →L[ℝ] Bos σ U) :
    (allFields κ σ U).Fits A B := ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

/-- Generators which commute on all fields commute on the fields of the model. -/
theorem Fits.commute {A A' : Bos κ U →L[ℝ] Bos κ U} {B B' : Bos σ U →L[ℝ] Bos σ U}
    (h : F.Fits A B) (h' : F.Fits A' B') (hA : A ∘L A' = A' ∘L A) (hB : B ∘L B' = B' ∘L B) :
    Commute (F.onBos A) (F.onBos A') ∧ Commute (F.onFer B) (F.onFer B') := by
  constructor
  · refine ContinuousLinearMap.ext fun z => ?_
    change F.toBos (A (F.bos (F.onBos A' z))) = F.toBos (A' (F.bos (F.onBos A z)))
    rw [h.bos_onBos, h'.bos_onBos]
    exact congrArg F.toBos congr($hA (F.bos z))
  · refine ContinuousLinearMap.ext fun z => ?_
    change F.toFer (B (F.fer (F.toFer (B' (F.fer z))))) =
      F.toFer (B' (F.fer (F.toFer (B (F.fer z)))))
    rw [F.fer_toFer (h'.fer z), F.fer_toFer (h.fer z)]
    exact congrArg F.toFer congr($hB (F.fer z))

/-- Equivariant linear parts, in the model. -/
theorem Fits.lin {A : Bos κ U →L[ℝ] Bos κ U} {B : Bos σ U →L[ℝ] Bos σ U} (h : F.Fits A B)
    {n n' : κ → σ → ℝ} (hn : ∀ z, vertex n (F.bos z) ∈ Set.range F.fer)
    (hB : ∀ z, (vertex n' z : Bos σ U) + vertex n (A z) = B (vertex n z)) (z : Z) :
    F.lin n' z + F.lin n (F.onBos A z) = F.onFer B (F.lin n z) := by
  rw [onFer_apply, lin_apply, lin_apply, lin_apply, h.bos_onBos, F.fer_toFer (hn z), ← hB, map_add]

/-- Equivariant quadratic parts, in the model. -/
theorem Fits.quad {A : Bos κ U →L[ℝ] Bos κ U} {B : Bos σ U →L[ℝ] Bos σ U} (h : F.Fits A B)
    {w w' : κ → κ → σ → ℝ} (hw : ∀ z, C.quadF w (F.bos z) ∈ Set.range F.fer)
    (hB : ∀ z, C.quadF w' z + C.quadF' w z (A z) = B (C.quadF w z)) (z : Z) :
    F.quad C w' z + fderiv ℝ (F.quad C w) z (F.onBos A z) = F.onFer B (F.quad C w z) := by
  rw [(F.hasFDerivAt_quad C w z).fderiv]
  change F.toFer _ + F.toFer (C.quadF' w (F.bos z) (F.bos (F.onBos A z))) = F.toFer (B (F.fer _))
  rw [h.bos_onBos, FieldContent.quad, F.fer_toFer (hw z), ← hB, map_add]

/-- A linear part which commutes with `A` and `B`, in the model. -/
theorem Fits.lin_comm {A : Bos κ U →L[ℝ] Bos κ U} {B : Bos σ U →L[ℝ] Bos σ U} (h : F.Fits A B)
    {n : κ → σ → ℝ} (hn : ∀ z, vertex n (F.bos z) ∈ Set.range F.fer)
    (hB : ∀ z, (vertex n (A z) : Bos σ U) = B (vertex n z)) (z : Z) :
    F.lin n (F.onBos A z) = F.onFer B (F.lin n z) := by
  rw [onFer_apply, lin_apply, lin_apply, h.bos_onBos, F.fer_toFer (hn z), hB]

/-- A quadratic part which commutes with `A` and `B`, in the model. -/
theorem Fits.quad_comm {A : Bos κ U →L[ℝ] Bos κ U} {B : Bos σ U →L[ℝ] Bos σ U} (h : F.Fits A B)
    {w : κ → κ → σ → ℝ} (hw : ∀ z, C.quadF w (F.bos z) ∈ Set.range F.fer)
    (hB : ∀ z, C.quadF' w z (A z) = B (C.quadF w z)) (z : Z) :
    fderiv ℝ (F.quad C w) z (F.onBos A z) = F.onFer B (F.quad C w z) := by
  rw [(F.hasFDerivAt_quad C w z).fderiv]
  change F.toFer (C.quadF' w (F.bos z) (F.bos (F.onBos A z))) = F.toFer (B (F.fer _))
  rw [h.bos_onBos, FieldContent.quad, F.fer_toFer (hw z), ← hB]

variable [DecidableEq κ] [DecidableEq σ] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {γ : κ → Matrix σ σ ℝ} {s : κ → ℝ} {T : Matrix σ σ ℝ} {a : σ → ℝ}

omit [DecidableEq κ] [DecidableEq σ] in
theorem D_eq_massD (h m : ℝ) :
    F.D C θ γ s T h m a = massD θ (F.E γ a) (F.B C γ a) (F.L γ s T a) h m := rfl

omit [DecidableEq κ] [DecidableEq σ] [FiniteDimensional ℝ Z] in
theorem contDiff_B : ContDiff ℝ ∞ (F.B C γ a) :=
  F.toFer.contDiff.comp ((C.contDiff_quadF _).comp F.bos.toContinuousLinearMap.contDiff)

section linear

omit [DecidableEq κ] [DecidableEq σ]

theorem E_smul (c : ℝ) (a : σ → ℝ) (z : Z) : F.E γ (c • a) z = c • F.E γ a z := by
  rw [E, E, lin_apply, lin_apply, ← map_smul]
  congr 1
  ext α
  simp [vertex_apply, Matrix.mulVec_smul, smul_sum, mul_smul]

theorem E_add (a a' : σ → ℝ) (z : Z) : F.E γ (a + a') z = F.E γ a z + F.E γ a' z := by
  rw [E, E, E, lin_apply, lin_apply, lin_apply, ← map_add]
  congr 1
  ext α
  simp [vertex_apply, Matrix.mulVec_add, add_smul, sum_add_distrib]

omit [FiniteDimensional ℝ Z] in
theorem B_smul (c : ℝ) (a : σ → ℝ) (z : Z) : F.B C γ (c • a) z = c • F.B C γ a z := by
  rw [B, B, FieldContent.quad, FieldContent.quad, ← map_smul]
  congr 1
  ext α
  simp [Matrix.mulVec_smul, smul_sum, smul_smul, mul_assoc, mul_left_comm c]

omit [FiniteDimensional ℝ Z] in
theorem B_add (a a' : σ → ℝ) (z : Z) : F.B C γ (a + a') z = F.B C γ a z + F.B C γ a' z := by
  rw [B, B, B, FieldContent.quad, FieldContent.quad, FieldContent.quad, ← map_add]
  congr 1
  ext α
  simp [Matrix.mulVec_add, add_smul, sum_add_distrib]

omit [FiniteDimensional ℝ Z] in
/-- The map `B_a` is homogeneous of degree 2. -/
theorem B_apply_smul (r : ℝ) (a : σ → ℝ) (z : Z) : F.B C γ a (r • z) = r ^ 2 • F.B C γ a z := by
  rw [B, FieldContent.quad, FieldContent.quad, ← map_smul]
  congr 1
  ext α
  simp only [C.quadF_apply, map_smul, PiLp.smul_apply, LinearMap.smul_apply, smul_sum, smul_smul]
  exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => by congr 1; ring

end linear

variable (F C γ s T) in
/-- The three maps of a supercharge have values in the fermions of the model. -/
structure FitsMass (a : σ → ℝ) : Prop extends F.Compatible C γ a where
  L_mem : ∀ z, vertex (fun K => s K • (γ K * T) *ᵥ a) (F.bos z) ∈ Set.range F.fer

omit [DecidableEq κ] [DecidableEq σ] in
/-- Symmetries of all supercharges `D_a(h, m)`. -/
theorem FitsMass.isSymmetry (hK : F.FitsMass C γ s T a) (hθ : IsCliffordRep θ)
    {A : Bos κ U →L[ℝ] Bos κ U} {B : Bos σ U →L[ℝ] Bos σ U} (h : F.Fits A B)
    (hA : adjoint (F.onBos A) = -F.onBos A) (hB : adjoint (F.onFer B) = -F.onFer B)
    (h1 : ∀ z, vertex (fun K => γ K *ᵥ a) (A z) = B (vertex (fun K => γ K *ᵥ a) z))
    (h2 : ∀ z, C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z (A z) =
      B (C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z))
    (h3 : ∀ z, vertex (fun K => s K • (γ K * T) *ᵥ a) (A z) =
      B (vertex (fun K => s K • (γ K * T) *ᵥ a) z)) (c m : ℝ) :
    IsSymmetry θ (F.D C θ γ s T c m a) (F.onBos A) (F.onFer B) :=
  isSymmetry_massD hθ LinearIsometry.id (contDiff_B.differentiable (by simp)) hA hB
    (h.lin_comm hK.E_mem h1) (h.quad_comm hK.B_mem h2) (h.lin_comm hK.L_mem h3) c m

variable [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℂ S]

omit [DecidableEq κ] in
/-- **The gauge-invariant states are a sector** of the supercharges `D_a(h, m)`, if the generators
act by derivations. -/
theorem FitsMass.isSector_gaugeSpace (hK : F.FitsMass C γ s T a) (hθ : IsCliffordRep θ)
    {P : S →L[ℂ] S} (hP : IsParity θ P) {G : Set U} (hG : ∀ u ∈ G, F.Fits (C.adAll u) (C.adAll u))
    (hder : ∀ u ∈ G, ∀ x y, C.br u (C.br x y) = C.br (C.br u x) y + C.br x (C.br u y)) :
    IsSector θ (F.E γ a) (F.B C γ a) (F.L γ s T a) P (F.gaugeSpace C θ G) := by
  rw [gaugeSpace, iInf_subtype']
  refine .iInf fun ⟨u, hu⟩ => ?_
  have h1 (n : κ → σ → ℝ) (z : Bos κ U) :
      (vertex n (C.adAll u z) : Bos σ U) = C.adAll u (vertex n z) :=
    congr($(C.adAll_comp_spin u _) z).symm
  exact isSector_chargeSpace hθ LinearIsometry.id rfl contDiff_B (fun h m => hK.isSymmetry hθ
    (hG u hu) (F.adjoint_onBos_adAll C u) (F.adjoint_onFer_adAll C u) (h1 _)
      (quadF_gauge C (hder u hu) _) (h1 _) h m) (hP.cliffordBilin_comm _) 0

/-- **The states with a given value of `J(R)` are a sector** of `D_a(h, m)`, if the rotation fixes
the spinor `a`, the weights and `T`. -/
theorem FitsMass.isSector_rotSpace (hK : F.FitsMass C γ s T a) (hγ : IsGamma γ)
    (hθ : IsCliffordRep θ) {P : S →L[ℂ] S} (hP : IsParity θ P) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R)
    (hF : F.Fits (spin R) (spin (spinRep γ R))) (ha : spinRep γ R *ᵥ a = 0)
    (hT : spinRep γ R * T = T * spinRep γ R) (hs : ∀ K M, R M K * s M = R M K * s K) (x : ℝ) :
    IsSector θ (F.E γ a) (F.B C γ a) (F.L γ s T a) P (F.rotSpace θ γ R x) := by
  have h1 {n : κ → σ → ℝ} (hn : ∀ K, ∑ M, R M K • n M = spinRep γ R *ᵥ n K) (z : Bos κ U) :
      (vertex n (spin R z) : Bos σ U) = spin (spinRep γ R) (vertex n z) := by
    have h2 := vertex_covariant (n := n) (n' := 0) (R := R) (Y := spinRep γ R)
      (fun K => by rw [Pi.zero_apply, zero_add, hn]) z
    have h3 : (vertex (0 : κ → σ → ℝ) z : Bos σ U) = 0 := by
      ext α
      simp [vertex_apply]
    rwa [h3, zero_add] at h2
  refine isSector_chargeSpace hθ LinearIsometry.id rfl contDiff_B (fun h m => hK.isSymmetry hθ
    hF (F.adjoint_onBos_spin hR) (F.adjoint_onFer_spinRep hγ hR) (h1 fun K => ?_) (fun z => ?_)
      (h1 fun K => ?_) h m) (hP.cliffordBilin_comm _) x
  · have h2 := hγ.spinRep_mulVec hR a K
    rwa [ha, Matrix.mulVec_zero, zero_add] at h2
  · have h2 := quadF_covariant C (R := R) (w' := 0)
      (w := fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (Y := spinRep γ R) (fun K L => by
        have h3 := hγ.spinRep_mulVec_two hR a K L
        rwa [ha, Matrix.mulVec_zero, smul_zero] at h3) z
    have h3 : (C.quadF (0 : κ → κ → σ → ℝ) z : Bos σ U) = 0 := by
      ext α
      simp
    rwa [h3, zero_add] at h2
  · have h2 := hγ.spinRep_mulVec hR (T *ᵥ a) K
    have h3 : spinRep γ R *ᵥ (T *ᵥ a) = 0 := by
      rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
    rw [h3, Matrix.mulVec_zero, zero_add] at h2
    rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← h2, smul_sum]
    refine sum_congr rfl fun M _ => ?_
    rw [smul_smul, smul_smul, hs, mul_comm, Matrix.mulVec_mulVec]

omit [DecidableEq κ] [DecidableEq σ] in
/-- **Symmetries preserve the common zero vectors** of the supercharges `D_a(h, 0)`, `a = j(b)`, if
the maps `E_a`, `B_a` are mapped into each other. -/
theorem l2Flow_mem_graph_zero_family (hθ : IsCliffordRep θ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →ₗ[ℝ] σ → ℝ) (R' : V →L[ℝ] V) {A : Z →L[ℝ] Z}
    {B : Θ →L[ℝ] Θ} (hA : adjoint A = -A) (hB : adjoint B = -B)
    (h1 : ∀ b z, F.E γ (j (R' b)) z + F.E γ (j b) (A z) = B (F.E γ (j b) z))
    (h2 : ∀ b z, F.B C γ (j (R' b)) z + fderiv ℝ (F.B C γ (j b)) z (A z) = B (F.B C γ (j b) z))
    (h : ℝ) {ψ : States Z S}
    (hψ : ∀ b, (ψ, 0) ∈ ((F.D C θ γ s T h 0 (j b)).closedOp volume).graph) (t : ℝ) (b : V) :
    (l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t ψ, 0) ∈
      ((F.D C θ γ s T h 0 (j b)).closedOp volume).graph := by
  let W₀ : V →ₗ[ℝ] Z → Θ :=
    { toFun := fun b z => F.E γ (j b) z
      map_add' := fun b b' => funext fun z => by rw [map_add, E_add]; rfl
      map_smul' := fun c b => funext fun z => by rw [map_smul, E_smul]; rfl }
  let W₁ : V →ₗ[ℝ] Z → Θ :=
    { toFun := fun b z => F.B C γ (j b) z
      map_add' := fun b b' => funext fun z => by rw [map_add, B_add]; rfl
      map_smul' := fun c b => funext fun z => by rw [map_smul, B_smul]; rfl }
  have hW (b : V) : F.V C γ s T h 0 (j b) = ((-h) • W₁) b := by
    funext z
    change -(h • F.B C γ (j b) z) + (0 : ℝ) • F.L γ s T (j b) z = (-h) • F.B C γ (j b) z
    rw [zero_smul, add_zero, neg_smul]
  have hd (b : V) : Differentiable ℝ (W₁ b) := contDiff_B.differentiable (by simp)
  simp only [FieldContent.D, hW] at hψ ⊢
  refine l2Flow_mem_graph_zero (E := fun b => F.E γ (j b)) (W₀ := W₀) (W := (-h) • W₁) (R := R') hθ
    (fun _ _ => rfl) (fun b => (hd b).const_smul (-h)) hA hB h1 (fun b z => ?_) hψ t b
  have h3 : fderiv ℝ (((-h) • W₁) b) z = (-h) • fderiv ℝ (F.B C γ (j b)) z :=
    (((hd b) z).hasFDerivAt.const_smul (-h)).fderiv
  rw [h3]
  change (-h) • F.B C γ (j (R' b)) z + (-h) • fderiv ℝ (F.B C γ (j b)) z (A z) =
    B ((-h) • F.B C γ (j b) z)
  rw [map_smul, ← smul_add]
  exact congrArg _ (h2 b z)

/-- **Rotations preserve the common zero vectors** of the supercharges `D_a(h, 0)`, `a = j(b)`, if
the spinors `j(b)` are mapped into each other. -/
theorem l2Flow_mem_graph_zero_rot (hγ : IsGamma γ) (hθ : IsCliffordRep θ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →ₗ[ℝ] σ → ℝ)
    (hK : ∀ b, F.Compatible C γ (j b)) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R) (R' : V →L[ℝ] V)
    (hj : ∀ b, j (R' b) = spinRep γ R *ᵥ j b) (hF : F.Fits (spin R) (spin (spinRep γ R))) (h : ℝ)
    {ψ : States Z S}
    (hψ : ∀ b, (ψ, 0) ∈ ((F.D C θ γ s T h 0 (j b)).closedOp volume).graph) (t : ℝ) (b : V) :
    (l2Flow (F.adjoint_onBos_spin hR) (hθ.inner_half_cliffordBilin_left
      (F.adjoint_onFer_spinRep hγ hR)) volume t ψ, 0) ∈
        ((F.D C θ γ s T h 0 (j b)).closedOp volume).graph := by
  refine l2Flow_mem_graph_zero_family hθ j R' (F.adjoint_onBos_spin hR)
    (F.adjoint_onFer_spinRep hγ hR) (fun b z => ?_) (fun b z => ?_) h hψ t b
  · rw [hj b]
    exact hF.lin (n := fun K => γ K *ᵥ j b) (n' := fun K => γ K *ᵥ (spinRep γ R *ᵥ j b))
      (hK b).E_mem (vertex_covariant (hγ.spinRep_mulVec hR (j b))) z
  · rw [hj b]
    exact hF.quad (C := C) (w := fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ j b)
      (w' := fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ (spinRep γ R *ᵥ j b))
      (hK b).B_mem (quadF_covariant C (hγ.spinRep_mulVec_two hR (j b))) z

/-- **Rotations preserve the gauge-invariant states.** -/
theorem l2Flow_mem_gaugeSpace (hγ : IsGamma γ) (hθ : IsCliffordRep θ) {G : Set U}
    (hG : ∀ u ∈ G, F.Fits (C.adAll u) (C.adAll u)) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R)
    (hF : F.Fits (spin R) (spin (spinRep γ R))) {ψ : States Z S} (hψ : ψ ∈ F.gaugeSpace C θ G)
    (t : ℝ) : l2Flow (F.adjoint_onBos_spin hR) (hθ.inner_half_cliffordBilin_left
      (F.adjoint_onFer_spinRep hγ hR)) volume t ψ ∈ F.gaugeSpace C θ G := by
  refine (Submodule.mem_iInf _).2 fun u => (Submodule.mem_iInf _).2 fun hu => ?_
  obtain ⟨h1, h2⟩ := hF.commute (hG u hu) (C.adAll_comp_spin u _).symm (C.adAll_comp_spin u _).symm
  exact l2Flow_mem_chargeSpace hθ (F.adjoint_onBos_spin hR) (F.adjoint_onFer_spinRep hγ hR)
    (F.adjoint_onBos_adAll C u) (F.adjoint_onFer_adAll C u) h1 h2
    ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hψ u) hu) t

omit [DecidableEq κ] in
/-- A supercharge `D_a(h, 0)` is linear in `a`. So zero vectors for `a` are zero vectors for
`c a`. -/
theorem mem_graph_zero_smul (hθ : IsCliffordRep θ) {h : ℝ} (c : ℝ) {ψ : States Z S}
    (hψ : (ψ, 0) ∈ ((F.D C θ γ s T h 0 a).closedOp volume).graph) :
    (ψ, 0) ∈ ((F.D C θ γ s T h 0 (c • a)).closedOp volume).graph := by
  have := FiniteDimensional.completeSpace ℂ S
  have hb (a : σ → ℝ) := isLocallyBounded_superOp (θ := θ) (F.E γ a) (volume : Measure Z)
    (F.contDiff_V C γ s T h 0 a).continuous
  have hV (z : Z) : F.V C γ s T h 0 (c • a) z = c • F.V C γ s T h 0 a z := by
    rw [V, V, B_smul, zero_smul, zero_smul, add_zero, add_zero, smul_neg, smul_comm]
  have h1 (φ : Z → S) (z : Z) : (F.D C θ γ s T h 0 (c • a)).apply φ z =
      (c : ℂ) • (F.D C θ γ s T h 0 a).apply φ z := by
    rw [D, D, superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z),
      superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z), Complex.coe_smul]
    simp only [E_smul, hV, map_smul, _root_.smul_apply, ← smul_sum, smul_comm Complex.I c]
    module
  refine (FirstOrder.mem_graph_closedOp_iff (hb _)).2 fun φ hφ hc => ?_
  have h2 := (FirstOrder.mem_graph_closedOp_iff (hb _)).1 hψ φ hφ hc
  rw [superOp_formalAdjoint _ hθ] at h2 ⊢
  have h3 : ∫ z, ⟪φ z, (0 : States Z S) z⟫_ℂ = 0 := by
    refine integral_eq_zero_of_ae ((Lp.coeFn_zero S 2 volume).mono fun z hz => ?_)
    simp only [hz, Pi.zero_apply, inner_zero_right]
  rw [h3] at h2 ⊢
  change 0 = ∫ z, ⟪(F.D C θ γ s T h 0 (c • a)).apply φ z, ψ z⟫_ℂ
  simp only [h1, inner_smul_left, Complex.conj_ofReal, integral_const_mul]
  exact (mul_eq_zero_of_right _ h2.symm).symm

end FieldContent

end LeanD0D4
