/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSupercharge
import LeanD0D4.Colour

/-!
# The fields and the operators of the matrix models

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The fields of the matrix models.

  * `Bos κ U`          `κ` many elements of `U`: the bosons `z_K`, or a spinor with values in `U`
  * `spin M`           the map `M ⊗ 1` for a real matrix `M`
  * `vertex n`         the map `z ↦ ∑ K, n K ⊗ z K` for spinors `n K`
  * `C.adAll u`        the bracket with `u` in all components
  * `C.quadF w`        the map `z ↦ ∑ K L, w K L ⊗ [z K, z L]`, and its derivative
  * `FieldContent`     the fields of a model: a space `Z` of bosons inside `U^κ`, and a space `Θ`
                       of fermions inside `ℝ^σ ⊗ U`; the operators of a model are compressions

Papers: papers/one-bound-state, papers/no-bound-states, papers/e8-wall (Section 2 of each).
-/

open Finset InnerProductSpace
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-- `κ` many elements of `U`, with the Euclidean scalar product. -/
abbrev Bos (κ U : Type*) [Fintype κ] [NormedAddCommGroup U] := PiLp 2 fun _ : κ => U

variable {κ σ τ : Type*} [Fintype κ] [Fintype σ] [Fintype τ]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-! ### Real matrices -/

/-- The linear map `M ⊗ 1`: `(M z)_α = ∑ K, M α K z_K`. -/
noncomputable def spin (M : Matrix σ κ ℝ) : Bos κ U →L[ℝ] Bos σ U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun α => ∑ K, M α K • z K
      map_add' := fun z w => by
        ext α
        simp [smul_add, sum_add_distrib]
      map_smul' := fun c z => by
        ext α
        simp [smul_sum, smul_comm c] }

@[simp]
theorem spin_apply (M : Matrix σ κ ℝ) (z : Bos κ U) (α : σ) :
    (spin M : Bos κ U →L[ℝ] Bos σ U) z α = ∑ K, M α K • z K := rfl

theorem spin_comp (M : Matrix τ σ ℝ) (N : Matrix σ κ ℝ) :
    spin M ∘L spin N = (spin (M * N) : Bos κ U →L[ℝ] Bos τ U) := by
  ext z α
  simp only [ContinuousLinearMap.comp_apply, spin_apply, smul_sum, Matrix.mul_apply, sum_smul,
    smul_smul]
  exact sum_comm

theorem spin_add (M N : Matrix σ κ ℝ) :
    (spin (M + N) : Bos κ U →L[ℝ] Bos σ U) = spin M + spin N := by
  ext z α
  simp [add_smul, sum_add_distrib]

theorem spin_smul (c : ℝ) (M : Matrix σ κ ℝ) :
    (spin (c • M) : Bos κ U →L[ℝ] Bos σ U) = c • spin M := by
  ext z α
  simp [smul_sum, mul_smul]

theorem spin_neg (M : Matrix σ κ ℝ) : (spin (-M) : Bos κ U →L[ℝ] Bos σ U) = -spin M := by
  ext z α
  simp

theorem spin_sub (M N : Matrix σ κ ℝ) :
    (spin (M - N) : Bos κ U →L[ℝ] Bos σ U) = spin M - spin N := by
  rw [sub_eq_add_neg, spin_add, spin_neg, sub_eq_add_neg]

theorem spin_zero : (spin (0 : Matrix σ κ ℝ) : Bos κ U →L[ℝ] Bos σ U) = 0 := by
  ext z α
  simp

theorem spin_one [DecidableEq σ] :
    (spin (1 : Matrix σ σ ℝ) : Bos σ U →L[ℝ] Bos σ U) = ContinuousLinearMap.id ℝ _ := by
  ext z α
  simp [Matrix.one_apply]

theorem spin_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix σ κ ℝ) :
    (spin (∑ i ∈ s, M i) : Bos κ U →L[ℝ] Bos σ U) = ∑ i ∈ s, spin (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spin_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, spin_add, ih]

theorem inner_spin (M : Matrix σ κ ℝ) (z : Bos κ U) (w : Bos σ U) :
    ⟪spin M z, w⟫_ℝ = ∑ α, ∑ K, M α K * ⟪z K, w α⟫_ℝ := by
  simp [PiLp.inner_apply, sum_inner, inner_smul_left]

theorem adjoint_spin (M : Matrix σ κ ℝ) :
    adjoint (spin M : Bos κ U →L[ℝ] Bos σ U) = spin Mᵀ := by
  refine ContinuousLinearMap.ext fun w => ext_inner_right ℝ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, inner_spin, inner_spin, sum_comm]
  simp only [Matrix.transpose_apply, real_inner_comm]

/-- The map `z ↦ ∑ K, n K ⊗ z K` for spinors `n K`. -/
noncomputable def vertex (n : κ → σ → ℝ) : Bos κ U →L[ℝ] Bos σ U :=
  spin (Matrix.of fun α K => n K α)

@[simp]
theorem vertex_apply (n : κ → σ → ℝ) (z : Bos κ U) (α : σ) :
    (vertex n : Bos κ U →L[ℝ] Bos σ U) z α = ∑ K, n K α • z K := rfl

/-- `⟪∑ K, n K ⊗ z K, ∑ L, n' L ⊗ w L⟫ = ∑ K L, ⟨n K, n' L⟩ ⟪z K, w L⟫`. -/
theorem inner_vertex {κ' : Type*} [Fintype κ'] (n : κ → σ → ℝ) (n' : κ' → σ → ℝ) (z : Bos κ U)
    (w : Bos κ' U) :
    ⟪(vertex n z : Bos σ U), vertex n' w⟫_ℝ = ∑ K, ∑ L, (n K ⬝ᵥ n' L) * ⟪z K, w L⟫_ℝ := by
  have h (α : σ) : ⟪(vertex n z : Bos σ U) α, vertex n' w α⟫_ℝ =
      ∑ K, ∑ L, n K α * n' L α * ⟪z K, w L⟫_ℝ := by
    simp only [vertex_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
      mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => by ring
  simp only [PiLp.inner_apply, h, dotProduct, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun K _ => sum_comm

/-- For orthonormal spinors the norm of `∑ K, n K ⊗ z K` is the norm of `z`. -/
theorem norm_sq_vertex [DecidableEq κ] {n : κ → σ → ℝ} (c : κ → ℝ)
    (hn : ∀ K L, n K ⬝ᵥ n L = if K = L then c K else 0) (z : Bos κ U) :
    ‖(vertex n z : Bos σ U)‖ ^ 2 = ∑ K, c K * ‖z K‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vertex]
  exact sum_congr rfl fun K _ => by simp [hn]

/-! ### The bracket in all components -/

namespace SkewBracket

variable (C : SkewBracket U)

/-- The bracket with `u` in all components: `(ad u z)_K = [u, z_K]`. -/
noncomputable def adAll {κ : Type*} [Fintype κ] (u : U) : Bos κ U →L[ℝ] Bos κ U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun K => C.br u (z K)
      map_add' := fun z w => by
        ext K
        simp
      map_smul' := fun c z => by
        ext K
        simp }

@[simp]
theorem adAll_apply (u : U) (z : Bos κ U) (K : κ) : C.adAll u z K = C.br u (z K) := rfl

theorem adAll_add (u v : U) :
    (C.adAll (u + v) : Bos κ U →L[ℝ] Bos κ U) = C.adAll u + C.adAll v := by
  ext z K
  simp

theorem adAll_smul (c : ℝ) (u : U) : (C.adAll (c • u) : Bos κ U →L[ℝ] Bos κ U) = c • C.adAll u := by
  ext z K
  simp

theorem adAll_zero : (C.adAll 0 : Bos κ U →L[ℝ] Bos κ U) = 0 := by
  ext z K
  simp

theorem adAll_sum {ι : Type*} (s : Finset ι) (u : ι → U) :
    (C.adAll (∑ i ∈ s, u i) : Bos κ U →L[ℝ] Bos κ U) = ∑ i ∈ s, C.adAll (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adAll_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, adAll_add, ih]

theorem adjoint_adAll (u : U) : adjoint (C.adAll u : Bos κ U →L[ℝ] Bos κ U) = -C.adAll u := by
  refine ContinuousLinearMap.ext fun z => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, inner_neg_left]
  simp [PiLp.inner_apply, C.inner_br]

theorem adAll_comp_spin (u : U) (M : Matrix σ κ ℝ) :
    C.adAll u ∘L spin M = spin M ∘L C.adAll u := by
  ext z α
  simp

/-! ### Quadratic maps -/

/-- The map `z ↦ ∑ K L, w K L ⊗ [z K, z L]` for spinors `w K L`. -/
noncomputable def quadF (w : κ → κ → σ → ℝ) (z : Bos κ U) : Bos σ U :=
  WithLp.toLp 2 fun α => ∑ K, ∑ L, w K L α • C.br (z K) (z L)

@[simp]
theorem quadF_apply (w : κ → κ → σ → ℝ) (z : Bos κ U) (α : σ) :
    C.quadF w z α = ∑ K, ∑ L, w K L α • C.br (z K) (z L) := rfl

/-- The quadratic map as a map of the pairs `[z_K, z_L]`. -/
theorem quadF_eq_vertex (w : κ → κ → σ → ℝ) (z : Bos κ U) :
    C.quadF w z = vertex (fun p : κ × κ => w p.1 p.2)
      (WithLp.toLp 2 fun p : κ × κ => C.br (z p.1) (z p.2)) := by
  ext α
  simp [Fintype.sum_prod_type]

/-- The derivative of the quadratic map at the point `z`. -/
noncomputable def quadF' (w : κ → κ → σ → ℝ) (z : Bos κ U) : Bos κ U →L[ℝ] Bos σ U :=
  ∑ K, vertex (fun L => w K L - w L K) ∘L C.adAll (z K)

theorem quadF'_apply (w : κ → κ → σ → ℝ) (z ζ : Bos κ U) (α : σ) :
    C.quadF' w z ζ α = ∑ K, ∑ L, (w K L α - w L K α) • C.br (z K) (ζ L) := by
  simp [quadF', _root_.sum_apply]

/-- A quadratic map `z ↦ B(z, z)` between spaces of finite dimension has the derivative
`ζ ↦ B(z, ζ) + B(ζ, z)`. -/
theorem _root_.LinearMap.hasFDerivAt_diag {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (z : E) : HasFDerivAt (fun z => B z z)
      (LinearMap.toContinuousLinearMap (B z + B.flip z)) z := by
  let B' : E →L[ℝ] E →L[ℝ] F := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := F)).toLinearMap ∘ₗ B)
  exact (B'.hasFDerivAt.clm_apply (hasFDerivAt_id z)).congr_fderiv (by ext ζ; rfl)

theorem contDiff_quadF {n : WithTop ℕ∞} (w : κ → κ → σ → ℝ) : ContDiff ℝ n (C.quadF w) := by
  let B : U →L[ℝ] U →L[ℝ] U := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := U) (F' := U)).toLinearMap ∘ₗ C.br)
  refine contDiff_piLp' 2 fun α => ?_
  refine ContDiff.sum fun K _ => ContDiff.sum fun L _ => ContDiff.const_smul _ ?_
  exact (B.contDiff.comp (contDiff_piLp_apply 2)).clm_apply (contDiff_piLp_apply 2)

theorem hasFDerivAt_quadF (w : κ → κ → σ → ℝ) (z : Bos κ U) :
    HasFDerivAt (C.quadF w) (C.quadF' w z) z := by
  let B : Bos κ U →ₗ[ℝ] Bos κ U →ₗ[ℝ] Bos σ U := LinearMap.mk₂ ℝ
    (fun z ζ => WithLp.toLp 2 fun α => ∑ K, ∑ L, w K L α • C.br (z K) (ζ L))
    (fun z z' ζ => by ext α; simp [smul_add, sum_add_distrib])
    (fun c z ζ => by ext α; simp [smul_sum, smul_comm c])
    (fun z ζ ζ' => by ext α; simp [smul_add, sum_add_distrib])
    (fun c z ζ => by ext α; simp [smul_sum, smul_comm c])
  refine (B.hasFDerivAt_diag z).congr_fderiv ?_
  ext ζ α
  change ∑ K, ∑ L, w K L α • C.br (z K) (ζ L) + ∑ K, ∑ L, w K L α • C.br (ζ K) (z L) = _
  rw [quadF'_apply, sum_comm (f := fun K L => w K L α • C.br (ζ K) (z L))]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => ?_
  rw [C.br_swap (ζ L), smul_neg, sub_smul, sub_eq_add_neg]

end SkewBracket

/-! ### The fields of a model -/

/-- The fields of a model: the bosons `Z` as a subspace of `U^κ`, and the fermions `Θ` as a subspace
of `ℝ^σ ⊗ U`. The subspaces are given by isometric embeddings. -/
structure FieldContent (κ σ U Z Θ : Type*) [Fintype κ] [Fintype σ] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] where
  bos : Z →ₗᵢ[ℝ] Bos κ U
  fer : Θ →ₗᵢ[ℝ] Bos σ U

/-- All `z ∈ U^κ` and all spinors with values in `U`. -/
noncomputable def allFields (κ σ U : Type*) [Fintype κ] [Fintype σ] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] : FieldContent κ σ U (Bos κ U) (Bos σ U) where
  bos := LinearIsometry.id
  fer := LinearIsometry.id

namespace FieldContent

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  (F : FieldContent κ σ U Z Θ) (C : SkewBracket U)

/-- The projection to the fermions: the adjoint of the embedding. -/
noncomputable def toFer : Bos σ U →L[ℝ] Θ := adjoint F.fer.toContinuousLinearMap

/-- The projection to the bosons: the adjoint of the embedding. -/
noncomputable def toBos : Bos κ U →L[ℝ] Z := adjoint F.bos.toContinuousLinearMap

@[simp]
theorem toFer_fer (ψ : Θ) : F.toFer (F.fer ψ) = ψ := by
  refine ext_inner_right ℝ fun ψ' => ?_
  rw [toFer, ContinuousLinearMap.adjoint_inner_left]
  exact F.fer.inner_map_map ψ ψ'

@[simp]
theorem toBos_bos (z : Z) : F.toBos (F.bos z) = z := by
  refine ext_inner_right ℝ fun z' => ?_
  rw [toBos, ContinuousLinearMap.adjoint_inner_left]
  exact F.bos.inner_map_map z z'

theorem inner_toFer (w : Bos σ U) (ψ : Θ) : ⟪F.toFer w, ψ⟫_ℝ = ⟪w, F.fer ψ⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem inner_toBos (w : Bos κ U) (z : Z) : ⟪F.toBos w, z⟫_ℝ = ⟪w, F.bos z⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- A spinor that lies in the space of the fermions is not changed by the projection. -/
theorem fer_toFer {w : Bos σ U} (hw : w ∈ Set.range F.fer) : F.fer (F.toFer w) = w := by
  obtain ⟨ψ, rfl⟩ := hw
  rw [toFer_fer]

theorem bos_toBos {w : Bos κ U} (hw : w ∈ Set.range F.bos) : F.bos (F.toBos w) = w := by
  obtain ⟨z, rfl⟩ := hw
  rw [toBos_bos]

/-- The part of a map of `U^κ` on the bosons. -/
noncomputable def onBos (A : Bos κ U →L[ℝ] Bos κ U) : Z →L[ℝ] Z :=
  F.toBos ∘L A ∘L F.bos.toContinuousLinearMap

/-- The part of a map of `ℝ^σ ⊗ U` on the fermions. -/
noncomputable def onFer (B : Bos σ U →L[ℝ] Bos σ U) : Θ →L[ℝ] Θ :=
  F.toFer ∘L B ∘L F.fer.toContinuousLinearMap

@[simp]
theorem onBos_apply (A : Bos κ U →L[ℝ] Bos κ U) (z : Z) : F.onBos A z = F.toBos (A (F.bos z)) := rfl

@[simp]
theorem onFer_apply (B : Bos σ U →L[ℝ] Bos σ U) (ψ : Θ) : F.onFer B ψ = F.toFer (B (F.fer ψ)) := rfl

theorem onBos_add (A A' : Bos κ U →L[ℝ] Bos κ U) : F.onBos (A + A') = F.onBos A + F.onBos A' := by
  ext z
  simp

theorem onBos_smul (c : ℝ) (A : Bos κ U →L[ℝ] Bos κ U) : F.onBos (c • A) = c • F.onBos A := by
  ext z
  simp

theorem onFer_add (B B' : Bos σ U →L[ℝ] Bos σ U) : F.onFer (B + B') = F.onFer B + F.onFer B' := by
  ext ψ
  simp

theorem onFer_smul (c : ℝ) (B : Bos σ U →L[ℝ] Bos σ U) : F.onFer (c • B) = c • F.onFer B := by
  ext ψ
  simp

theorem onFer_neg (B : Bos σ U →L[ℝ] Bos σ U) : F.onFer (-B) = -F.onFer B := by
  ext ψ
  simp

theorem onFer_sub (B B' : Bos σ U →L[ℝ] Bos σ U) : F.onFer (B - B') = F.onFer B - F.onFer B' := by
  ext ψ
  simp

theorem onFer_sum {ι : Type*} (s : Finset ι) (B : ι → Bos σ U →L[ℝ] Bos σ U) :
    F.onFer (∑ i ∈ s, B i) = ∑ i ∈ s, F.onFer (B i) := by
  ext ψ
  simp [_root_.sum_apply]

theorem onBos_sum {ι : Type*} (s : Finset ι) (A : ι → Bos κ U →L[ℝ] Bos κ U) :
    F.onBos (∑ i ∈ s, A i) = ∑ i ∈ s, F.onBos (A i) := by
  ext z
  simp [_root_.sum_apply]

theorem adjoint_onBos (A : Bos κ U →L[ℝ] Bos κ U) : adjoint (F.onBos A) = F.onBos (adjoint A) := by
  refine ContinuousLinearMap.ext fun z => ext_inner_right ℝ fun z' => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, onBos_apply, onBos_apply, real_inner_comm,
    F.inner_toBos, F.inner_toBos, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

theorem adjoint_onFer (B : Bos σ U →L[ℝ] Bos σ U) : adjoint (F.onFer B) = F.onFer (adjoint B) := by
  refine ContinuousLinearMap.ext fun z => ext_inner_right ℝ fun z' => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, onFer_apply, onFer_apply, real_inner_comm,
    F.inner_toFer, F.inner_toFer, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- `z ↦ ∑ K, n K ⊗ z K`, projected to the fermions. -/
noncomputable def lin (n : κ → σ → ℝ) : Z →L[ℝ] Θ :=
  F.toFer ∘L vertex n ∘L F.bos.toContinuousLinearMap

@[simp]
theorem lin_apply (n : κ → σ → ℝ) (z : Z) : F.lin n z = F.toFer (vertex n (F.bos z)) := rfl

/-- `z ↦ ∑ K L, w K L ⊗ [z K, z L]`, projected to the fermions. -/
noncomputable def quad (w : κ → κ → σ → ℝ) (z : Z) : Θ := F.toFer (C.quadF w (F.bos z))

theorem hasFDerivAt_quad (w : κ → κ → σ → ℝ) (z : Z) :
    HasFDerivAt (F.quad C w)
      (F.toFer ∘L C.quadF' w (F.bos z) ∘L F.bos.toContinuousLinearMap) z :=
  F.toFer.hasFDerivAt.comp z ((C.hasFDerivAt_quadF w (F.bos z)).comp z
    F.bos.toContinuousLinearMap.hasFDerivAt)

@[simp]
theorem bos_allFields (z : Bos κ U) : (allFields κ σ U).bos z = z := rfl

@[simp]
theorem toFer_allFields (w : Bos σ U) : (allFields κ σ U).toFer w = w :=
  (allFields κ σ U).toFer_fer w

@[simp]
theorem onBos_allFields (A : Bos κ U →L[ℝ] Bos κ U) : (allFields κ σ U).onBos A = A := by
  ext z : 1
  exact (allFields κ σ U).toBos_bos _

@[simp]
theorem onFer_allFields (B : Bos σ U →L[ℝ] Bos σ U) : (allFields κ σ U).onFer B = B := by
  ext z : 1
  exact (allFields κ σ U).toFer_fer _

/-! ### The operators of a model -/

/-- `S(R) = ¼ ∑ K L, R K L γ_K γ_L` -/
noncomputable def _root_.LeanD0D4.spinRep [DecidableEq σ] (γ : κ → Matrix σ σ ℝ)
    (R : Matrix κ κ ℝ) : Matrix σ σ ℝ :=
  (1 / 4 : ℝ) • ∑ K, ∑ L, R K L • (γ K * γ L)

theorem _root_.LeanD0D4.spinRep_add [DecidableEq σ] (γ : κ → Matrix σ σ ℝ) (R R' : Matrix κ κ ℝ) :
    spinRep γ (R + R') = spinRep γ R + spinRep γ R' := by
  simp only [spinRep, Matrix.add_apply, add_smul, sum_add_distrib, smul_add]

theorem _root_.LeanD0D4.spinRep_smul [DecidableEq σ] (γ : κ → Matrix σ σ ℝ) (c : ℝ)
    (R : Matrix κ κ ℝ) : spinRep γ (c • R) = c • spinRep γ R := by
  simp only [spinRep, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum, smul_comm c]

theorem _root_.LeanD0D4.spinRep_neg [DecidableEq σ] (γ : κ → Matrix σ σ ℝ) (R : Matrix κ κ ℝ) :
    spinRep γ (-R) = -spinRep γ R := by
  simpa using spinRep_smul γ (-1) R

theorem _root_.LeanD0D4.spinRep_zero [DecidableEq σ] (γ : κ → Matrix σ σ ℝ) :
    spinRep γ 0 = 0 := by
  simp [spinRep]

theorem _root_.LeanD0D4.spinRep_sum [DecidableEq σ] (γ : κ → Matrix σ σ ℝ) {ι : Type*}
    (s : Finset ι) (R : ι → Matrix κ κ ℝ) : spinRep γ (∑ i ∈ s, R i) = ∑ i ∈ s, spinRep γ (R i) :=
  map_sum (AddMonoidHom.mk' (spinRep γ) (spinRep_add γ)) R s

/-- `R(a)_KM = s_M ⟨γ_K a, γ_M T a⟩` -/
def _root_.LeanD0D4.rotOf [DecidableEq σ] (γ : κ → Matrix σ σ ℝ) (s : κ → ℝ) (T : Matrix σ σ ℝ)
    (a : σ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun K M => s M * (γ K *ᵥ a ⬝ᵥ (γ M * T) *ᵥ a)

variable [DecidableEq σ] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (γ : κ → Matrix σ σ ℝ) (s : κ → ℝ) (T : Matrix σ σ ℝ) (h m : ℝ)

/-- `E_a z = ∑ K, γ_K a ⊗ z_K` -/
noncomputable def E (a : σ → ℝ) : Z →L[ℝ] Θ := F.lin fun K => γ K *ᵥ a

/-- `B_a(z) = ½ ∑ K L, γ_K γ_L a ⊗ [z_K, z_L]` -/
noncomputable def B (a : σ → ℝ) : Z → Θ := F.quad C fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a

/-- `L_a z = ∑ K, s_K γ_K T a ⊗ z_K` -/
noncomputable def L (a : σ → ℝ) : Z →L[ℝ] Θ := F.lin fun K => s K • (γ K * T) *ᵥ a

/-- The part of order zero of the supercharge: `V_a(z) = -h B_a(z) + m L_a z`. -/
noncomputable def V (a : σ → ℝ) (z : Z) : Θ := -(h • F.B C γ a z) + m • F.L γ s T a z

/-- **The supercharge** `D_a(h, m) = θ·(E_a p - h B_a(z) + m L_a z)`. -/
noncomputable def D (a : σ → ℝ) : FirstOrder ℂ Z S S := superOp θ (F.E γ a) (F.V C γ s T h m a)

/-- The generator `J(R)` of the rotation `R` on bosons and fermions. -/
noncomputable def J (R : Matrix κ κ ℝ) : (Z → S) → Z → S :=
  rotOp θ (F.onBos (spin R)) (F.onFer (spin (spinRep γ R)))

/-- The generator of the gauge transformation `u`: the bracket with `u` on all bosons and fermions.
-/
noncomputable def G (u : U) : (Z → S) → Z → S :=
  rotOp θ (F.onBos (C.adAll u)) (F.onFer (C.adAll u))

end FieldContent

end LeanD0D4
