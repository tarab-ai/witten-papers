/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.ModelSymmetries

/-!
# The fixed part of a model under an involution

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `SkewBracket.quadF_compwise`      automorphisms of the bracket commute with the maps `B_a`
  * `FieldContent.IsFixedPart`        `F'` is the part of the field content `F` which is fixed by an
                                      involution; `IsFixedPart.add_mem`: `z + τ z` is fixed
  * `IsFixedPart.compatible`          the four conditions for the supercharges pass from `F` to
                                      `F'`, if `E_a`, `B_a`, `l(z)` commute with the involution
  * `IsFixedPart.adjoint_quadF'_mem`  so does the condition on the transposes of `dB_a(z)`
  * `FieldContent.isoBos`, `FieldContent.isoFer`   isometries of the fields of a model
  * `Grading.Involution`              an involution of a model with two kinds of fields: a
                                      reflection `ρ` of `𝔤`, a map `ρ'` of `W`, and on the image of
                                      `q` (the strings) in addition a rotation `K` with `K² = -1`,
                                      on the spinors `S(K)`
  * `Grading.Involution.invol_mem_bos`, `invol_mem_fer`, `invol_invol`   it is an involution of the
                                      bosons and of the fermions of the model
  * `Grading.Involution.quadF_invol`  it commutes with the maps `B_a`
  * `Grading.Involution.compatible`   so the supercharges restrict to its fixed part

Paper: papers/orientifold, Section 2. The model of D0-branes and D4-branes at an orientifold
plane satisfies all hypotheses of this file: `d4_involution` in `OrientifoldModel`.

## What is assumed

Nothing.

## Differences to the paper

The paper says "and on the strings `J` = the transpose of `I`". In real fields this is a complex
conjugation, which does not commute with the condition `J y = j y` of the strings; together with the
rotation `K`, which anticommutes with `J`, it does.
-/

open Finset InnerProductSpace
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### Quadratic maps: automorphisms and polarisation -/

namespace SkewBracket

variable {κ σ U : Type*} [Fintype κ] [Fintype σ] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] (C : SkewBracket U) (w : κ → κ → σ → ℝ)

private theorem sum_swap (z ζ : Bos κ U) (α : σ) : ∑ K, ∑ L, w L K α • C.br (z K) (ζ L) =
    -∑ K, ∑ L, w K L α • C.br (ζ K) (z L) := by
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun L _ => by rw [C.br_swap, smul_neg]

theorem quadF_add (z ζ : Bos κ U) :
    C.quadF w (z + ζ) = C.quadF w z + C.quadF' w z ζ + C.quadF w ζ := by
  ext α
  simp only [PiLp.add_apply, quadF_apply, quadF'_apply, map_add, LinearMap.add_apply, smul_add,
    sub_smul, sum_add_distrib, sum_sub_distrib]
  rw [C.sum_swap w z ζ]
  abel

theorem quadF'_comm (z ζ : Bos κ U) : C.quadF' w z ζ = C.quadF' w ζ z := by
  have h := C.quadF_add w z ζ
  rw [add_comm z, C.quadF_add w ζ z] at h
  have h1 : C.quadF w ζ + C.quadF' w ζ z + C.quadF w z =
      C.quadF w ζ + C.quadF' w z ζ + C.quadF w z := by rw [h]; abel
  exact (add_left_cancel (add_right_cancel h1)).symm

theorem quadF'_self (z : Bos κ U) : C.quadF' w z z = (2 : ℝ) • C.quadF w z := by
  ext α
  simp only [quadF'_apply, PiLp.smul_apply, quadF_apply, sub_smul, sum_sub_distrib]
  refine (congrArg (_ - ·) (C.sum_swap w z z α)).trans ?_
  rw [sub_neg_eq_add, two_smul]

/-- An automorphism of the bracket commutes with the quadratic maps. -/
theorem quadF_compwise {f : U →L[ℝ] U} (hf : ∀ x y, f (C.br x y) = C.br (f x) (f y))
    (z : Bos κ U) : C.quadF w (compwise f z) = compwise f (C.quadF w z) := by
  ext α
  simp [hf]

end SkewBracket

/-! ### The fixed part of a field content -/

namespace FieldContent

variable {κ σ U Z Θ Z' Θ' : Type*} [Fintype κ] [Fintype σ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ']

/-- `F'` is the part of the field content `F` which is fixed by the symmetric maps `τ` of the bosons
and `τ'` of the fermions; they are involutions of the fields of `F`. -/
structure IsFixedPart (F' : FieldContent κ σ U Z' Θ') (F : FieldContent κ σ U Z Θ)
    (τ : Bos κ U →L[ℝ] Bos κ U) (τ' : Bos σ U →L[ℝ] Bos σ U) : Prop where
  symm : ∀ z w, ⟪τ z, w⟫_ℝ = ⟪z, τ w⟫_ℝ
  symm' : ∀ ψ χ, ⟪τ' ψ, χ⟫_ℝ = ⟪ψ, τ' χ⟫_ℝ
  mem : ∀ z, τ (F.bos z) ∈ Set.range F.bos
  mem' : ∀ ψ, τ' (F.fer ψ) ∈ Set.range F.fer
  sq : ∀ z, τ (τ (F.bos z)) = F.bos z
  sq' : ∀ ψ, τ' (τ' (F.fer ψ)) = F.fer ψ
  range_bos : ∀ w, w ∈ Set.range F'.bos ↔ w ∈ Set.range F.bos ∧ τ w = w
  range_fer : ∀ ψ, ψ ∈ Set.range F'.fer ↔ ψ ∈ Set.range F.fer ∧ τ' ψ = ψ

variable {F' : FieldContent κ σ U Z' Θ'} {F : FieldContent κ σ U Z Θ}
  {τ : Bos κ U →L[ℝ] Bos κ U} {τ' : Bos σ U →L[ℝ] Bos σ U} {C : SkewBracket U}

/-- Every boson `z` of `F` gives a fixed boson `z + τ z`, and every fermion a fixed fermion. -/
theorem IsFixedPart.add_mem (h : F'.IsFixedPart F τ τ') (z : Z) (ψ : Θ) :
    F.bos z + τ (F.bos z) ∈ Set.range F'.bos ∧ F.fer ψ + τ' (F.fer ψ) ∈ Set.range F'.fer := by
  obtain ⟨w, hw⟩ := h.mem z
  obtain ⟨χ, hχ⟩ := h.mem' ψ
  exact ⟨(h.range_bos _).2 ⟨⟨z + w, by rw [map_add, hw]⟩, by rw [map_add, h.sq, add_comm]⟩,
    (h.range_fer _).2 ⟨⟨ψ + χ, by rw [map_add, hχ]⟩, by rw [map_add, h.sq', add_comm]⟩⟩

/-- The projection to the fixed bosons is `½ (1 + τ)` after the projection to the bosons. -/
theorem IsFixedPart.bos_toBos (h : F'.IsFixedPart F τ τ') (w : Bos κ U) :
    F'.bos (F'.toBos w) =
      (1 / 2 : ℝ) • (F.bos (F.toBos w) + τ (F.bos (F.toBos w))) := by
  obtain ⟨z₁, hz₁⟩ := h.mem (F.toBos w)
  obtain ⟨z₂, hz₂⟩ : (1 / 2 : ℝ) • (F.bos (F.toBos w) + τ (F.bos (F.toBos w))) ∈
      Set.range F'.bos := (h.range_bos _).2
    ⟨⟨(1 / 2 : ℝ) • (F.toBos w + z₁), by rw [map_smul, map_add, hz₁]⟩, by
      rw [map_smul, map_add, h.sq, add_comm]⟩
  rw [← hz₂]
  congr 1
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨⟨y', hy'⟩, hy⟩ := (h.range_bos _).1 ⟨y, rfl⟩
  rw [F'.inner_toBos, ← F'.bos.inner_map_map z₂, hz₂, inner_smul_left, inner_add_left, h.symm, hy,
    ← hy', F.bos.inner_map_map, F.inner_toBos, conj_trivial]
  ring

/-- A map which commutes with the involution maps the fixed bosons to fixed bosons. -/
theorem IsFixedPart.mem_bos (h : F'.IsFixedPart F τ τ') {A : Bos κ U →L[ℝ] Bos κ U}
    (hA : ∀ z, A (F.bos z) ∈ Set.range F.bos) (hc : ∀ z, A (τ z) = τ (A z)) (z : Z') :
    A (F'.bos z) ∈ Set.range F'.bos := by
  obtain ⟨⟨y, hy⟩, hz⟩ := (h.range_bos _).1 ⟨z, rfl⟩
  exact (h.range_bos _).2 ⟨hy ▸ hA y, by rw [← hc, hz]⟩

/-- A map which commutes with the involution maps the fixed fermions to fixed fermions. -/
theorem IsFixedPart.mem_fer (h : F'.IsFixedPart F τ τ') {B : Bos σ U →L[ℝ] Bos σ U}
    (hB : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer) (hc : ∀ ψ, B (τ' ψ) = τ' (B ψ)) (ψ : Θ') :
    B (F'.fer ψ) ∈ Set.range F'.fer := by
  obtain ⟨⟨y, hy⟩, hψ⟩ := (h.range_fer _).1 ⟨ψ, rfl⟩
  exact (h.range_fer _).2 ⟨hy ▸ hB y, by rw [← hc, hψ]⟩

/-- A linear map which commutes with the involutions maps the fixed bosons to fixed fermions. -/
theorem IsFixedPart.lin_mem (h : F'.IsFixedPart F τ τ') {V : Bos κ U →L[ℝ] Bos σ U}
    (hV : ∀ z, V (F.bos z) ∈ Set.range F.fer) (hc : ∀ z, V (τ z) = τ' (V z)) (z : Z') :
    V (F'.bos z) ∈ Set.range F'.fer := by
  obtain ⟨⟨y, hy⟩, hz⟩ := (h.range_bos _).1 ⟨z, rfl⟩
  exact (h.range_fer _).2 ⟨hy ▸ hV y, by rw [← hc, hz]⟩

/-- The transpose of a linear map which commutes with the involutions maps the fixed fermions to
fixed bosons. -/
theorem IsFixedPart.adjoint_lin_mem (h : F'.IsFixedPart F τ τ') {V : Bos κ U →L[ℝ] Bos σ U}
    (hV : ∀ ψ, adjoint V (F.fer ψ) ∈ Set.range F.bos)
    (hc : ∀ z, V (τ (F.bos z)) = τ' (V (F.bos z))) (ψ : Θ') :
    adjoint V (F'.fer ψ) ∈ Set.range F'.bos := by
  obtain ⟨⟨y, hy⟩, hψ⟩ := (h.range_fer _).1 ⟨ψ, rfl⟩
  rw [← hy] at hψ ⊢
  refine (h.range_bos _).2 ⟨hV y, ?_⟩
  obtain ⟨z, hz⟩ := hV y
  obtain ⟨z', hz'⟩ := h.mem z
  rw [← hz, ← hz']
  congr 1
  refine ext_inner_right ℝ fun x => ?_
  rw [← F.bos.inner_map_map, ← F.bos.inner_map_map, hz', hz, h.symm,
    ContinuousLinearMap.adjoint_inner_left, hc, ← h.symm', hψ,
    ContinuousLinearMap.adjoint_inner_left]

section

variable [DecidableEq σ] {γ : κ → Matrix σ σ ℝ} {a : σ → ℝ}

/-- **The conditions for the supercharges** pass to the fixed part, if the maps `E_a`, `B_a` and
`l(z)` commute with the involutions. -/
theorem IsFixedPart.compatible (h : F'.IsFixedPart F τ τ') (hK : F.Compatible C γ a)
    (hE : ∀ z, vertex (fun K => γ K *ᵥ a) (τ z) = τ' (vertex (fun K => γ K *ᵥ a) z))
    (hB : ∀ z, C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (τ (F.bos z)) =
      τ' (C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z)))
    (hl : ∃ P : U →L[ℝ] U, adjoint P = P ∧
      ∀ w, gaugePar γ a (τ (F.bos (F.toBos w))) = P (gaugePar γ a w)) :
    F'.Compatible C γ a where
  E_mem := h.lin_mem hK.E_mem hE
  adjoint_E_mem := h.adjoint_lin_mem hK.adjoint_E_mem fun z => hE _
  B_mem z := by
    obtain ⟨⟨y, hy⟩, hz⟩ := (h.range_bos _).1 ⟨z, rfl⟩
    rw [← hy] at hz ⊢
    exact (h.range_fer _).2 ⟨hK.B_mem y, by rw [← hB, hz]⟩
  gauge := by
    obtain ⟨P, hP, hP'⟩ := hK.gauge
    obtain ⟨R, hR, hR'⟩ := hl
    refine ⟨(1 / 2 : ℝ) • (P + R), ?_, fun w => ?_⟩
    · rw [map_smulₛₗ, map_add, hP, hR, conj_trivial]
    · rw [h.bos_toBos, map_smul, map_add, hP', hR']
      rfl

omit [DecidableEq σ] in
/-- The transposes of the derivatives of a quadratic map which commutes with the involutions map the
fixed fermions to fixed bosons. -/
theorem IsFixedPart.adjoint_quadF'_mem (h : F'.IsFixedPart F τ τ') {w : κ → κ → σ → ℝ}
    (hd : ∀ z ψ, adjoint (C.quadF' w (F.bos z)) (F.fer ψ) ∈ Set.range F.bos)
    (hB : ∀ z, C.quadF w (τ (F.bos z)) = τ' (C.quadF w (F.bos z))) (z : Z') (ψ : Θ') :
    adjoint (C.quadF' w (F'.bos z)) (F'.fer ψ) ∈ Set.range F'.bos := by
  obtain ⟨⟨y, hy⟩, hz⟩ := (h.range_bos _).1 ⟨z, rfl⟩
  rw [← hy] at hz ⊢
  refine h.adjoint_lin_mem (hd y) (fun x => ?_) ψ
  have h1 : HasFDerivAt (fun y => C.quadF w (τ (F.bos y)))
      (C.quadF' w (τ (F.bos y)) ∘L τ ∘L F.bos.toContinuousLinearMap) y :=
    HasFDerivAt.comp (g := C.quadF w) (f := fun y => τ (F.bos y)) y
      (C.hasFDerivAt_quadF w (τ (F.bos y))) (τ ∘L F.bos.toContinuousLinearMap).hasFDerivAt
  have h2 : HasFDerivAt (fun y => τ' (C.quadF w (F.bos y)))
      (τ' ∘L C.quadF' w (F.bos y) ∘L F.bos.toContinuousLinearMap) y :=
    τ'.hasFDerivAt.comp y ((C.hasFDerivAt_quadF w (F.bos y)).comp y
      F.bos.toContinuousLinearMap.hasFDerivAt)
  rw [funext hB] at h1
  have h3 := congr($(h1.unique h2) x)
  rw [hz] at h3
  exact h3

end

/-! ### Isometries of the fields -/

/-- An isometry of all bosons which maps the bosons of the model to themselves, on the model. -/
noncomputable def isoBos (F : FieldContent κ σ U Z Θ) (A : Bos κ U ≃ₗᵢ[ℝ] Bos κ U)
    (hA : ∀ z, A (F.bos z) ∈ Set.range F.bos) : Z ≃ₗᵢ[ℝ] Z :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (F.onBos A.toContinuousLinearEquiv).toLinearMap
      norm_map' := fun z => by
        change ‖F.toBos (A (F.bos z))‖ = ‖z‖
        rw [← F.bos.norm_map, F.bos_toBos (hA z), A.norm_map, F.bos.norm_map] } rfl

/-- An isometry of all spinors which maps the fermions of the model to themselves, on the model. -/
noncomputable def isoFer (F : FieldContent κ σ U Z Θ) (B : Bos σ U ≃ₗᵢ[ℝ] Bos σ U)
    (hB : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer) : Θ ≃ₗᵢ[ℝ] Θ :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (F.onFer B.toContinuousLinearEquiv).toLinearMap
      norm_map' := fun ψ => by
        change ‖F.toFer (B (F.fer ψ))‖ = ‖ψ‖
        rw [← F.fer.norm_map, F.fer_toFer (hB ψ), B.norm_map, F.fer.norm_map] } rfl

variable (F) in
theorem bos_isoBos {A : Bos κ U ≃ₗᵢ[ℝ] Bos κ U} (hA : ∀ z, A (F.bos z) ∈ Set.range F.bos) (z : Z) :
    F.bos (F.isoBos A hA z) = A (F.bos z) := F.bos_toBos (hA z)

variable (F) in
theorem fer_isoFer {B : Bos σ U ≃ₗᵢ[ℝ] Bos σ U} (hB : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer) (ψ : Θ) :
    F.fer (F.isoFer B hB ψ) = B (F.fer ψ) := F.fer_toFer (hB ψ)

/-- A map of all spinors which commutes with the isometry, on the model. -/
theorem onFer_isoFer {B : Bos σ U ≃ₗᵢ[ℝ] Bos σ U} (hB : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer)
    {A : Bos σ U →L[ℝ] Bos σ U} (hA : ∀ ψ, A (F.fer ψ) ∈ Set.range F.fer)
    (h : ∀ ψ, A (B ψ) = B (A ψ)) (ψ : Θ) :
    F.onFer A (F.isoFer B hB ψ) = F.isoFer B hB (F.onFer A ψ) := F.fer.injective (by
  rw [F.fer_isoFer, onFer_apply, onFer_apply, F.fer_toFer (hA _), F.fer_toFer (hA _), F.fer_isoFer,
    h])

/-- A linear map which commutes with the isometries, on the model. -/
theorem lin_isoBos {A : Bos κ U ≃ₗᵢ[ℝ] Bos κ U} (hA : ∀ z, A (F.bos z) ∈ Set.range F.bos)
    {B : Bos σ U ≃ₗᵢ[ℝ] Bos σ U} (hB : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer) {n : κ → σ → ℝ}
    (hn : ∀ z, vertex n (F.bos z) ∈ Set.range F.fer)
    (h : ∀ z, (vertex n (A z) : Bos σ U) = B (vertex n z)) (z : Z) :
    F.lin n (F.isoBos A hA z) = F.isoFer B hB (F.lin n z) := F.fer.injective (by
  rw [F.fer_isoFer, lin_apply, lin_apply, F.fer_toFer (hn _), F.fer_toFer (hn _), F.bos_isoBos, h])

/-- A quadratic map which commutes with the isometries, on the model. -/
theorem quad_isoBos {A : Bos κ U ≃ₗᵢ[ℝ] Bos κ U} (hA : ∀ z, A (F.bos z) ∈ Set.range F.bos)
    {B : Bos σ U ≃ₗᵢ[ℝ] Bos σ U} (hB : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer) {w : κ → κ → σ → ℝ}
    (hw : ∀ z, C.quadF w (F.bos z) ∈ Set.range F.fer)
    (h : ∀ z, C.quadF w (A z) = B (C.quadF w z)) (z : Z) :
    F.quad C w (F.isoBos A hA z) = F.isoFer B hB (F.quad C w z) := F.fer.injective (by
  rw [F.fer_isoFer, quad, quad, F.fer_toFer (hw _), F.fer_toFer (hw _), F.bos_isoBos, h])

end FieldContent

/-! ### Involutions of a model with two kinds of fields -/

namespace Grading

variable {κ σ 𝔤 W : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The data of an involution of a model with two kinds of fields: the reflection `ρ` of `𝔤`, the
map `ρ'` of `W`, which is an involution on `ker q` and has the square `-1` on the image of `q`, and
a rotation `K` of the bosons in `W` with `K² = -1`. On the image of `q` the involution is `ρ'` times
the rotation `K`, on the bosons and on the spinors; it commutes with the condition `J y = j y`,
because `K` anticommutes with `J` and `ρ'` with `j`. -/
structure Involution (G : Grading κ σ W) (C : ColourData 𝔤 W) (γ : κ → Matrix σ σ ℝ)
    (ρ : 𝔤 →ₗ[ℝ] 𝔤) (ρ' : W →ₗ[ℝ] W) (K : Matrix κ κ ℝ) : Prop where
  br : ∀ x y, ρ (C.br x y) = C.br (ρ x) (ρ y)
  act : ∀ x y, ρ' (C.act x y) = C.act (ρ x) (ρ' y)
  inner : ∀ x y, ⟪ρ x, ρ y⟫_ℝ = ⟪x, y⟫_ℝ
  inner' : ∀ v w, ⟪ρ' v, ρ' w⟫_ℝ = ⟪v, w⟫_ℝ
  sq : ∀ x, ρ (ρ x) = x
  sq' : ∀ y, ρ' (ρ' y) = y - (2 : ℝ) • G.q y
  q_q : ∀ y, G.q (G.q y) = G.q y
  inner_q : ∀ v w, ⟪G.q v, w⟫_ℝ = ⟪v, G.q w⟫_ℝ
  j_q : ∀ y, G.j (G.q y) = G.j y
  q_comm : ∀ y, G.q (ρ' y) = ρ' (G.q y)
  j_anti : ∀ y, G.j (ρ' y) = -ρ' (G.j y)
  K_skew : Kᵀ = -K
  K_zero : ∀ L ∈ G.p, ∀ M, K M L = 0
  K_sq : ∀ L ∉ G.p, ∀ M, (K * K) M L = if M = L then -1 else 0
  K_J : G.J * K = -(K * G.J)
  S_Pf : spinRep γ K * G.Pf = 0
  S_sq : spinRep γ K * spinRep γ K = G.Pf - 1
  S_Js : G.Js * spinRep γ K = -(spinRep γ K * G.Js)

/-- The map `(x, y) ↦ (ρ x, ρ' y)` of `𝔤 ⊕ W`. -/
noncomputable def pairMap (ρ : 𝔤 →ₗ[ℝ] 𝔤) (ρ' : W →ₗ[ℝ] W) :
    WithLp 2 (𝔤 × W) →L[ℝ] WithLp 2 (𝔤 × W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (ρ u.fst, ρ' u.snd)
      map_add' := fun u v => WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
      map_smul' := fun c u => WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp) }

/-- The involution of the bosons (`A = K`) and of the fermions (`A = S(K)`): `(ρ, ρ')` in all
components, and in addition the matrix `A` on the image of `q`. -/
noncomputable def invol {ι : Type*} [Fintype ι] (G : Grading κ σ W) (ρ : 𝔤 →ₗ[ℝ] 𝔤)
    (ρ' : W →ₗ[ℝ] W) (A : Matrix ι ι ℝ) :
    Bos ι (WithLp 2 (𝔤 × W)) →L[ℝ] Bos ι (WithLp 2 (𝔤 × W)) :=
  compwise (pairMap ρ ρ') ∘L (ContinuousLinearMap.id ℝ _ - compwise (repMap 𝔤 G.q) +
    spin A ∘L compwise (repMap 𝔤 G.q))

variable {G : Grading κ σ W} {C : ColourData 𝔤 W} {γ : κ → Matrix σ σ ℝ} {a : σ → ℝ}
  {ρ : 𝔤 →ₗ[ℝ] 𝔤} {ρ' : W →ₗ[ℝ] W} {K : Matrix κ κ ℝ}
  {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- Isometric maps of `𝔤` and `W` which respect the bracket and the action give an automorphism of
the bracket of `𝔤 ⊕ W`. -/
theorem pairMap_br (h1 : ∀ x y, ρ (C.br x y) = C.br (ρ x) (ρ y))
    (h2 : ∀ x y, ρ' (C.act x y) = C.act (ρ x) (ρ' y)) (h3 : ∀ x y, ⟪ρ x, ρ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (h4 : ∀ v w, ⟪ρ' v, ρ' w⟫_ℝ = ⟪v, w⟫_ℝ) (hs : Function.Surjective ρ)
    (u v : WithLp 2 (𝔤 × W)) : pairMap ρ ρ' (C.tot.br u v) =
      C.tot.br (pairMap ρ ρ' u) (pairMap ρ ρ' v) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ρ (C.br u.fst v.fst + C.mom u.snd v.snd) =
      C.br (ρ u.fst) (ρ v.fst) + C.mom (ρ' u.snd) (ρ' v.snd)
    rw [map_add, h1]
    refine congrArg _ (C.mom_eq_of_inner fun T => ?_).symm
    obtain ⟨T, rfl⟩ := hs T
    rw [h3, C.inner_mom, ← h4, h2]
  · change ρ' (C.act u.fst v.snd - C.act v.fst u.snd) =
      C.act (ρ u.fst) (ρ' v.snd) - C.act (ρ v.fst) (ρ' u.snd)
    rw [map_sub, h2, h2]

/-- Maps which commute with `q` and `j` map the bosons to bosons. -/
theorem pairMap_mem_bos (hq : ∀ y, G.q (ρ' y) = ρ' (G.q y)) (hj : ∀ y, G.j (ρ' y) = ρ' (G.j y))
    {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) :
    compwise (pairMap ρ ρ') z ∈ G.bosSub 𝔤 := by
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun K => ?_⟩
  · change ρ' (z K).snd = 0
    rw [hz.1 K hK, map_zero]
  · change ρ (z K).fst = 0
    rw [hz.2.1 K hK, map_zero]
  · change ∑ M, G.J K M • G.q (ρ' (z M).snd) = G.j (ρ' (z K).snd)
    simp only [hq, hj, ← map_smul ρ', ← map_sum ρ', hz.2.2]

/-- Maps which commute with `q` and `j` map the fermions to fermions. -/
theorem pairMap_mem_fer (hq : ∀ y, G.q (ρ' y) = ρ' (G.q y)) (hj : ∀ y, G.j (ρ' y) = ρ' (G.j y))
    {ψ : Bos σ (WithLp 2 (𝔤 × W))} (hψ : ψ ∈ G.ferSub 𝔤) :
    compwise (pairMap ρ ρ') ψ ∈ G.ferSub 𝔤 := by
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · change ∑ β, G.Pf α β • ρ (ψ β).fst = ρ (ψ α).fst
    simp only [← map_smul ρ, ← map_sum ρ, hψ.1]
  · change ∑ β, G.Pf α β • ρ' (ψ β).snd = 0
    simp only [← map_smul ρ', ← map_sum ρ', hψ.2.1, map_zero]
  · change ∑ β, G.Js α β • G.q (ρ' (ψ β).snd) = G.j (ρ' (ψ α).snd)
    simp only [hq, hj, ← map_smul ρ', ← map_sum ρ', hψ.2.2]

/-- A map of the colour space which commutes with `(ρ, ρ')` and `q` commutes with the involution. -/
theorem compwise_invol {f : WithLp 2 (𝔤 × W) →L[ℝ] WithLp 2 (𝔤 × W)}
    (h1 : ∀ u, f (pairMap ρ ρ' u) = pairMap ρ ρ' (f u))
    (h2 : ∀ u, f (repMap 𝔤 G.q u) = repMap 𝔤 G.q (f u)) (z : Bos ι (WithLp 2 (𝔤 × W))) :
    compwise f (G.invol ρ ρ' A z) = G.invol ρ ρ' A (compwise f z) := by
  ext1 i
  change f (pairMap ρ ρ' (z i - repMap 𝔤 G.q (z i) + ∑ l, A i l • repMap 𝔤 G.q (z l))) =
    pairMap ρ ρ' (f (z i) - repMap 𝔤 G.q (f (z i)) + ∑ l, A i l • repMap 𝔤 G.q (f (z l)))
  simp only [h1, map_add, map_sub, map_sum, map_smul, h2]

/-- A matrix which commutes with `A` commutes with the involution. -/
theorem spin_invol {M : Matrix ι ι ℝ} (hM : M * A = A * M) (z : Bos ι (WithLp 2 (𝔤 × W))) :
    spin M (G.invol ρ ρ' A z) = G.invol ρ ρ' A (spin M z) := by
  have h1 (y : Bos ι (WithLp 2 (𝔤 × W))) : spin M (spin A y) = spin A (spin M y) := by
    rw [← ContinuousLinearMap.comp_apply, spin_comp, hM, ← spin_comp,
      ContinuousLinearMap.comp_apply]
  change spin M (compwise _ (z - compwise _ z + spin A (compwise _ z))) =
    compwise _ (spin M z - compwise _ (spin M z) + spin A (compwise _ (spin M z)))
  simp only [← compwise_spin, map_add, map_sub, h1]

theorem invol_fst (z : Bos ι (WithLp 2 (𝔤 × W))) (i : ι) :
    (G.invol ρ ρ' A z i).fst = ρ (z i).fst := by
  change ρ (z i - repMap 𝔤 G.q (z i) + ∑ l, A i l • repMap 𝔤 G.q (z l)).fst = _
  rw [WithLp.add_fst, WithLp.sub_fst, fst_sum]
  simp [repMap_apply]

theorem invol_snd (z : Bos ι (WithLp 2 (𝔤 × W))) (i : ι) : (G.invol ρ ρ' A z i).snd =
    ρ' ((z i).snd - G.q (z i).snd + ∑ l, A i l • G.q (z l).snd) := by
  change ρ' (z i - repMap 𝔤 G.q (z i) + ∑ l, A i l • repMap 𝔤 G.q (z l)).snd = _
  rw [WithLp.add_snd, WithLp.sub_snd, snd_sum]
  simp [repMap_apply]

namespace Involution

variable (h : G.Involution C γ ρ ρ' K)
include h

theorem q_invol (z : Bos ι (WithLp 2 (𝔤 × W))) (i : ι) :
    G.q (G.invol ρ ρ' A z i).snd = ρ' (∑ l, A i l • G.q (z l).snd) := by
  rw [invol_snd, h.q_comm, map_add, map_sub, h.q_q, sub_self, zero_add, map_sum]
  simp only [map_smul, h.q_q]

/-- The square of the involution. -/
theorem invol_invol {z : Bos ι (WithLp 2 (𝔤 × W))}
    (hA : ∀ i, ∑ l, (A * A) i l • G.q (z l).snd = -G.q (z i).snd) :
    G.invol ρ ρ' A (G.invol ρ ρ' A z) = z := by
  ext1 i
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (invol_fst _ i).trans ((congrArg ρ (invol_fst z i)).trans (h.sq _))
  · refine (invol_snd _ i).trans ?_
    change _ = (z i).snd
    have h1 : ∑ l, A i l • G.q (G.invol ρ ρ' A z l).snd = -ρ' (G.q (z i).snd) := by
      simp only [h.q_invol, ← map_smul ρ', ← map_sum ρ']
      rw [← map_neg, ← hA]
      refine congrArg ρ' ?_
      simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
      exact sum_comm
    rw [h1, h.q_invol, invol_snd, ← map_sub, ← sub_eq_add_neg, ← map_sub, h.sq']
    simp only [map_add, map_sub, h.q_q]
    simp only [add_sub_cancel_right, sub_self, zero_sub]
    module

theorem inner_ρ (x y : 𝔤) : ⟪ρ x, y⟫_ℝ = ⟪x, ρ y⟫_ℝ := by rw [← h.inner, h.sq]

theorem inner_ρ' (v w : W) : ⟪ρ' v, w⟫_ℝ = ⟪v - (2 : ℝ) • G.q v, ρ' w⟫_ℝ := by
  rw [← h.inner', h.sq']

/-- The involution is symmetric, if `A` is skew. -/
theorem inner_invol (hA : Aᵀ = -A) (z w : Bos ι (WithLp 2 (𝔤 × W))) :
    ⟪G.invol ρ ρ' A z, w⟫_ℝ = ⟪z, G.invol ρ ρ' A w⟫_ℝ := by
  have e1 (i : ι) : ⟪G.invol ρ ρ' A z i, w i⟫_ℝ = ⟪(z i).fst, ρ (w i).fst⟫_ℝ +
      (⟪(z i).snd - G.q (z i).snd, ρ' (w i).snd⟫_ℝ -
        ∑ l, A i l * ⟪G.q (z l).snd, ρ' (w i).snd⟫_ℝ) := by
    change ⟪(G.invol ρ ρ' A z i).fst, (w i).fst⟫_ℝ + ⟪(G.invol ρ ρ' A z i).snd, (w i).snd⟫_ℝ = _
    rw [invol_fst, invol_snd, h.inner_ρ, h.inner_ρ']
    congr 1
    simp only [map_add, map_sub, h.q_q, map_sum, map_smul, sub_self, zero_add]
    rw [show ∀ a b : W, a + b - (2 : ℝ) • b = a - b from fun a b => by module, inner_sub_left,
      sum_inner]
    simp only [inner_smul_left, conj_trivial]
  have e2 (i : ι) : ⟪z i, G.invol ρ ρ' A w i⟫_ℝ = ⟪(z i).fst, ρ (w i).fst⟫_ℝ +
      (⟪(z i).snd - G.q (z i).snd, ρ' (w i).snd⟫_ℝ +
        ∑ l, A i l * ⟪G.q (z i).snd, ρ' (w l).snd⟫_ℝ) := by
    change ⟪(z i).fst, (G.invol ρ ρ' A w i).fst⟫_ℝ + ⟪(z i).snd, (G.invol ρ ρ' A w i).snd⟫_ℝ = _
    rw [invol_fst, invol_snd, map_add, map_sub, map_sum, inner_add_right, inner_sub_right,
      inner_sub_left, inner_sum]
    simp only [map_smul, inner_smul_right, ← h.q_comm, h.inner_q]
  have h2 : ∑ i, ∑ l, A i l * ⟪G.q (z l).snd, ρ' (w i).snd⟫_ℝ =
      -∑ i, ∑ l, A i l * ⟪G.q (z i).snd, ρ' (w l).snd⟫_ℝ := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [show A l i = -A i l from congrFun (congrFun hA i) l, neg_mul]
  simp only [PiLp.inner_apply, e1, e2, sum_add_distrib, sum_sub_distrib]
  rw [h2, sub_neg_eq_add]

/-! ### The fields -/

theorem K_zero' {L : κ} (hL : L ∈ G.p) (M : κ) : K L M = 0 := by
  have h1 := congrFun (congrFun h.K_skew M) L
  rw [Matrix.transpose_apply, Matrix.neg_apply, h.K_zero L hL, neg_zero] at h1
  exact h1

/-- `K² = -1` on the image of `q`. -/
theorem sum_K_sq {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) (i : κ) :
    ∑ l, (K * K) i l • G.q (z l).snd = -G.q (z i).snd := by
  rw [sum_eq_single i]
  · by_cases hi : i ∈ G.p
    · rw [hz.1 i hi, map_zero, smul_zero, neg_zero]
    · rw [h.K_sq i hi, ite_eq_left rfl, neg_one_smul]
  · intro l _ hl
    by_cases hl' : l ∈ G.p
    · rw [hz.1 l hl', map_zero, smul_zero]
    · rw [h.K_sq l hl', ite_eq_right hl.symm, zero_smul]
  · exact fun hi => absurd (mem_univ i) hi

/-- The involution maps the bosons to bosons. -/
theorem invol_mem_bos {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) :
    G.invol ρ ρ' K z ∈ G.bosSub 𝔤 := by
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun L => ?_⟩
  · rw [invol_snd, hz.1 L hL]
    simp [h.K_zero' hL]
  · rw [invol_fst, hz.2.1 L hL, map_zero]
  · have h1 : G.j (G.invol ρ ρ' K z L).snd = -ρ' (∑ M, K L M • G.j (z M).snd) := by
      rw [invol_snd, h.j_anti, map_add, map_sub, h.j_q, sub_self, zero_add, map_sum]
      simp only [map_smul, h.j_q]
    rw [h1]
    simp only [h.q_invol, ← map_smul ρ', ← map_sum ρ']
    rw [← map_neg]
    refine congrArg ρ' ?_
    simp only [← hz.2.2, smul_sum, smul_smul]
    rw [sum_comm, sum_comm (f := fun M N => (K L M * G.J M N) • G.q (z N).snd), ← sum_neg_distrib]
    refine sum_congr rfl fun N _ => ?_
    rw [← sum_smul, ← sum_smul, ← neg_smul]
    exact congrArg (· • _) (congrFun (congrFun h.K_J L) N)

/-- `S(K)² = -1` on the image of `q`. -/
theorem sum_S_sq {ψ : Bos σ (WithLp 2 (𝔤 × W))} (hψ : ψ ∈ G.ferSub 𝔤) (α : σ) :
    ∑ β, (spinRep γ K * spinRep γ K) α β • G.q (ψ β).snd = -G.q (ψ α).snd := by
  have h1 : ∑ β, G.Pf α β • G.q (ψ β).snd = 0 := by
    simp only [← map_smul G.q, ← map_sum G.q, hψ.2.1, map_zero]
  simp only [h.S_sq, Matrix.sub_apply, sub_smul, sum_sub_distrib, h1, Matrix.one_apply, ite_smul,
    one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true, zero_sub]

/-- The involution maps the fermions to fermions. -/
theorem invol_mem_fer (hG : G.Adapted C γ) (hγ : IsGamma γ) {ψ : Bos σ (WithLp 2 (𝔤 × W))}
    (hψ : ψ ∈ G.ferSub 𝔤) : G.invol ρ ρ' (spinRep γ K) ψ ∈ G.ferSub 𝔤 := by
  have h0 : G.Pf * spinRep γ K = 0 := by
    have h1 := congrArg Matrix.transpose h.S_Pf
    rwa [Matrix.transpose_mul, hG.Pf_symm, hγ.transpose_spinRep, h.K_skew, spinRep_neg, mul_neg,
      Matrix.transpose_zero, neg_eq_zero] at h1
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · simp only [invol_fst, ← map_smul ρ, ← map_sum ρ, hψ.1]
  · have h1 : ∑ β, G.Pf α β • ∑ l, spinRep γ K β l • G.q (ψ l).snd = 0 := by
      simp only [smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_eq_zero fun l _ => ?_
      rw [← sum_smul, ← Matrix.mul_apply, h0, Matrix.zero_apply, zero_smul]
    have h2 : ∑ β, G.Pf α β • G.q (ψ β).snd = 0 := by
      simp only [← map_smul G.q, ← map_sum G.q, hψ.2.1, map_zero]
    simp only [invol_snd, ← map_smul ρ', ← map_sum ρ', smul_add, smul_sub, sum_add_distrib,
      sum_sub_distrib, h1, hψ.2.1, h2, sub_zero, add_zero, map_zero]
  · have h1 : G.j (G.invol ρ ρ' (spinRep γ K) ψ α).snd =
        -ρ' (∑ β, spinRep γ K α β • G.j (ψ β).snd) := by
      rw [invol_snd, h.j_anti, map_add, map_sub, h.j_q, sub_self, zero_add, map_sum]
      simp only [map_smul, h.j_q]
    rw [h1]
    simp only [h.q_invol, ← map_smul ρ', ← map_sum ρ']
    rw [← map_neg]
    refine congrArg ρ' ?_
    simp only [← hψ.2.2, smul_sum, smul_smul]
    rw [sum_comm, sum_comm (f := fun β δ => (spinRep γ K α β * G.Js β δ) • G.q (ψ δ).snd),
      ← sum_neg_distrib]
    refine sum_congr rfl fun δ _ => ?_
    rw [← sum_smul, ← sum_smul, ← neg_smul]
    exact congrArg (· • _) (congrFun (congrFun h.S_Js α) δ)

/-- **The fixed part.** The fields of `F'` are the fields of the model which are fixed by the
involution. -/
theorem isFixedPart (hG : G.Adapted C γ) (hγ : IsGamma γ) {Z' Θ' : Type*} [NormedAddCommGroup Z']
    [InnerProductSpace ℝ Z'] [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ']
    {F' : FieldContent κ σ (WithLp 2 (𝔤 × W)) Z' Θ'}
    (h1 : ∀ z, z ∈ Set.range F'.bos ↔ z ∈ G.bosSub 𝔤 ∧ G.invol ρ ρ' K z = z)
    (h2 : ∀ ψ, ψ ∈ Set.range F'.fer ↔ ψ ∈ G.ferSub 𝔤 ∧ G.invol ρ ρ' (spinRep γ K) ψ = ψ) :
    F'.IsFixedPart (G.content 𝔤) (G.invol ρ ρ' K) (G.invol ρ ρ' (spinRep γ K)) where
  symm := h.inner_invol h.K_skew
  symm' := h.inner_invol (by rw [hγ.transpose_spinRep, h.K_skew, spinRep_neg])
  mem z := mem_range_bos.2 (h.invol_mem_bos z.2)
  mem' ψ := mem_range_fer.2 (h.invol_mem_fer hG hγ ψ.2)
  sq z := h.invol_invol (h.sum_K_sq z.2)
  sq' ψ := h.invol_invol (h.sum_S_sq ψ.2)
  range_bos z := by rw [h1, mem_range_bos]
  range_fer ψ := by rw [h2, mem_range_fer]

/-! ### The supercharges -/

omit h in
theorem invol_eq (z : Bos ι (WithLp 2 (𝔤 × W))) : G.invol ρ ρ' A z = compwise (pairMap ρ ρ')
    (z - compwise (repMap 𝔤 G.q) z + spin A (compwise (repMap 𝔤 G.q) z)) := rfl

/-- **Linear maps** `z ↦ ∑ L, n_L ⊗ z_L` commute with the involution, if `K` acts on the spinors
`n_L` as the rotation `S(K)`. -/
theorem vertex_invol {n : κ → σ → ℝ} (hn : ∀ L, ∑ M, K M L • n M = spinRep γ K *ᵥ n L)
    (z : Bos κ (WithLp 2 (𝔤 × W))) :
    vertex n (G.invol ρ ρ' K z) = G.invol ρ ρ' (spinRep γ K) (vertex n z) := by
  have h1 (y : Bos κ (WithLp 2 (𝔤 × W))) :
      vertex n (spin K y) = spin (spinRep γ K) (vertex n y) := by
    have h2 := vertex_covariant (n := n) (n' := 0) (R := K) (Y := spinRep γ K)
      (fun L => by rw [← hn, Pi.zero_apply, zero_add]) y
    rw [← h2, right_eq_add]
    ext1 α
    simp
  rw [invol_eq, invol_eq, vertex, ← compwise_spin, map_add, map_sub, ← vertex, h1, vertex,
    compwise_spin]

theorem mulVec_eq_zero (ha : G.Spinor a) : spinRep γ K *ᵥ a = 0 := by
  rw [← ha.Pf_mulVec, Matrix.mulVec_mulVec, h.S_Pf, Matrix.zero_mulVec]

/-- `E_a` commutes with the involution. -/
theorem vertex_invol_E (hγ : IsGamma γ) (ha : G.Spinor a) (z : Bos κ (WithLp 2 (𝔤 × W))) :
    vertex (fun K => γ K *ᵥ a) (G.invol ρ ρ' K z) =
      G.invol ρ ρ' (spinRep γ K) (vertex (fun K => γ K *ᵥ a) z) :=
  h.vertex_invol (fun L => by
    rw [← hγ.spinRep_mulVec h.K_skew, h.mulVec_eq_zero ha, Matrix.mulVec_zero, zero_add]) z

/-- The moment map of a string and a vector in the kernel of `q` is `0`. -/
theorem mom_eq_zero (hG : G.Adapted C γ) {v w : W} (hv : G.q v = 0) (hw : G.q w = w) :
    C.mom v w = 0 := C.mom_eq_of_inner fun T => by
  rw [inner_zero_right, ← hw, ← h.inner_q, hG.q_act, hv, map_zero, inner_zero_left]

theorem pairMap_br (u v : WithLp 2 (𝔤 × W)) : pairMap ρ ρ' (C.tot.br u v) =
    C.tot.br (pairMap ρ ρ' u) (pairMap ρ ρ' v) :=
  Grading.pairMap_br h.br h.act h.inner h.inner' (fun x => ⟨ρ x, h.sq x⟩) u v

omit h in
theorem _root_.LeanD0D4.quadF'_add_left {κ σ U : Type*} [Fintype κ] [Fintype σ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (C : SkewBracket U)
    (w : κ → κ → σ → ℝ) (z z' ζ : Bos κ U) :
    C.quadF' w (z + z') ζ = C.quadF' w z ζ + C.quadF' w z' ζ := by
  rw [C.quadF'_comm, map_add, C.quadF'_comm w ζ z, C.quadF'_comm w ζ z']

/-- **The quadratic maps `B_a`** commute with the involution. -/
theorem quadF_invol (hG : G.Adapted C γ) (hγ : IsGamma γ) (ha : G.Spinor a)
    {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) :
    C.tot.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (G.invol ρ ρ' K z) =
      G.invol ρ ρ' (spinRep γ K)
        (C.tot.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z) := by
  set w : κ → κ → σ → ℝ := fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a with hw
  set Q : WithLp 2 (𝔤 × W) →L[ℝ] WithLp 2 (𝔤 × W) := repMap 𝔤 G.q with hQ
  set z₁ := compwise Q z with hz₁
  set z₀ := z - z₁ with hz₀
  set S := spinRep γ K
  -- the rotation `K` and the quadratic map
  have cov (y : Bos κ (WithLp 2 (𝔤 × W))) :
      C.tot.quadF' w y (spin K y) = spin S (C.tot.quadF w y) := by
    have h1 := quadF_covariant C.tot (w := w) (w' := 0) (R := K) (Y := S) (fun L M => by
      have h2 := hγ.spinRep_mulVec_two h.K_skew a L M
      rwa [h.mulVec_eq_zero ha, Matrix.mulVec_zero, smul_zero] at h2) y
    rw [← h1, right_eq_add]
    ext1 α
    simp
  have pol (y ζ : Bos κ (WithLp 2 (𝔤 × W))) : C.tot.quadF' w y (spin K ζ) +
      C.tot.quadF' w ζ (spin K y) = spin S (C.tot.quadF' w y ζ) := by
    have h1 := cov (y + ζ)
    rw [C.tot.quadF_add, quadF'_add_left, map_add (spin K), map_add (C.tot.quadF' w y),
      map_add (C.tot.quadF' w ζ), map_add (spin S), map_add (spin S), cov, cov] at h1
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel
  -- the components
  have q1 (L : κ) : z₁ L = WithLp.toLp 2 (0, G.q (z L).snd) := rfl
  have q0 (L : κ) : G.q (z₀ L).snd = 0 := by
    change G.q ((z L).snd - G.q (z L).snd) = 0
    rw [map_sub, h.q_q, sub_self]
  have b1 {u v : WithLp 2 (𝔤 × W)} (hu : u.fst = 0) (hv : v.fst = 0) : (C.tot.br u v).snd = 0 := by
    rw [ColourData.tot_snd, hu, hv]
    simp
  have f1 : compwise Q (C.tot.quadF w z₀) = 0 := by
    ext1 α
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    change G.q (C.tot.quadF w z₀ α).snd = 0
    simp [snd_sum, hG.q_act, q0]
  have f2' (α : σ) : (C.tot.quadF w z₁ α).snd = 0 := by
    rw [SkewBracket.quadF_apply, snd_sum]
    refine sum_eq_zero fun L _ => ?_
    rw [snd_sum]
    refine sum_eq_zero fun M _ => ?_
    rw [WithLp.smul_snd, b1 rfl rfl, smul_zero]
  have f2 : compwise Q (C.tot.quadF w z₁) = 0 := by
    ext1 α
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    change G.q (C.tot.quadF w z₁ α).snd = 0
    rw [f2', map_zero]
  have f3 : compwise Q (C.tot.quadF' w z₀ z₁) = C.tot.quadF' w z₀ z₁ := by
    ext1 α
    rw [compwise_apply, C.tot.quadF'_apply]
    simp only [map_sum, map_smul]
    refine sum_congr rfl fun L _ => sum_congr rfl fun M _ => congrArg _ ?_
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (0 : 𝔤) = C.br (z₀ L).fst 0 + C.mom (z₀ L).snd (G.q (z M).snd)
      rw [h.mom_eq_zero hG (q0 L) (h.q_q _), map_zero, add_zero]
    · change G.q (C.act (z₀ L).fst (G.q (z M).snd) - C.act 0 (z₀ L).snd) =
        C.act (z₀ L).fst (G.q (z M).snd) - C.act 0 (z₀ L).snd
      rw [map_zero, LinearMap.zero_apply, sub_zero, hG.q_act, h.q_q]
  have f4 : C.tot.quadF' w z₀ (spin K z₁) = spin S (C.tot.quadF' w z₀ z₁) := by
    rw [← pol, left_eq_add]
    ext1 α
    rw [C.tot.quadF'_apply]
    refine sum_eq_zero fun L _ => sum_eq_zero fun M _ => ?_
    have h1 : (spin K z₀ M).fst = 0 := by
      rw [spin_apply, fst_sum]
      refine sum_eq_zero fun N _ => ?_
      by_cases hN : N ∈ G.p
      · rw [h.K_zero N hN, zero_smul]
        rfl
      · rw [WithLp.smul_fst]
        change K M N • ((z N).fst - 0) = 0
        rw [hz.2.1 N hN, sub_zero, smul_zero]
    have h2 : G.q (spin K z₀ M).snd = 0 := by
      rw [spin_apply, snd_sum, map_sum]
      exact sum_eq_zero fun N _ => by rw [WithLp.smul_snd, map_smul, q0, smul_zero]
    rw [show C.tot.br (z₁ L) (spin K z₀ M) = 0 from WithLp.ofLp_injective 2 (Prod.ext (by
      change C.br 0 _ + C.mom (G.q (z L).snd) _ = 0
      rw [map_zero, LinearMap.zero_apply, zero_add, C.mom_swap,
        h.mom_eq_zero hG h2 (h.q_q _), neg_zero]) (b1 rfl h1)), smul_zero]
  have hz₁' : z₁ ∈ G.bosSub 𝔤 := by
    refine ⟨fun L hL => ?_, fun L _ => rfl, fun L => ?_⟩
    · change G.q (z L).snd = 0
      rw [hz.1 L hL, map_zero]
    · change ∑ M, G.J L M • G.q (G.q (z M).snd) = G.j (G.q (z L).snd)
      simp only [h.q_q, h.j_q, hz.2.2]
  have f5 : C.tot.quadF w (spin K z₁) = C.tot.quadF w z₁ := by
    have h1 := pol z₁ (spin K z₁)
    have h2 : spin K (spin K z₁) = -z₁ := by
      ext1 L
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change (spin K (spin K z₁) L).fst = -(0 : 𝔤)
        rw [spin_apply, fst_sum, neg_zero]
        refine sum_eq_zero fun M _ => ?_
        rw [WithLp.smul_fst, spin_apply, fst_sum]
        simp [q1]
      · have h3 := h.sum_K_sq hz L
        change (spin K (spin K z₁) L).snd = -G.q (z L).snd
        rw [← h3, ← ContinuousLinearMap.comp_apply, spin_comp, spin_apply, snd_sum]
        rfl
    have h3 : spin S (C.tot.quadF w z₁) = 0 := by
      obtain ⟨ψ, hψ⟩ := (hG.compatible hγ ha).B_mem ⟨z₁, hz₁'⟩
      have h4 (α : σ) : ∑ β, G.Pf α β • (C.tot.quadF w z₁ β).fst = (C.tot.quadF w z₁ α).fst := by
        have h5 := ψ.2.1 α
        have h6 : ψ.1 = C.tot.quadF w z₁ := hψ
        rw [h6] at h5
        exact h5
      ext1 α
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change (spin S (C.tot.quadF w z₁) α).fst = 0
        rw [spin_apply, fst_sum]
        simp only [WithLp.smul_fst]
        rw [sum_congr rfl fun β _ => by rw [← h4 β]]
        simp only [smul_sum, smul_smul]
        rw [sum_comm]
        refine sum_eq_zero fun δ _ => ?_
        rw [← sum_smul, show ∑ β, S α β * G.Pf β δ = 0 from congrFun (congrFun h.S_Pf α) δ,
          zero_smul]
      · change (spin S (C.tot.quadF w z₁) α).snd = 0
        rw [spin_apply, snd_sum]
        exact sum_eq_zero fun β _ => by rw [WithLp.smul_snd, f2', smul_zero]
    rw [h2, map_neg, C.tot.quadF'_self, C.tot.quadF'_self, cov, h3, map_zero,
      neg_add_eq_zero] at h1
    exact (smul_right_injective _ (two_ne_zero (α := ℝ)) h1).symm
  have e1 : C.tot.quadF w z = C.tot.quadF w z₀ + C.tot.quadF' w z₀ z₁ + C.tot.quadF w z₁ := by
    rw [← C.tot.quadF_add, hz₀, sub_add_cancel]
  rw [invol_eq, invol_eq, C.tot.quadF_compwise w h.pairMap_br]
  congr 1
  change C.tot.quadF w (z₀ + spin K z₁) = _
  rw [C.tot.quadF_add, f4, f5, e1, map_add, map_add, f1, f2, f3, zero_add, add_zero]
  abel

/-- `l(z)` and the involution. -/
theorem gaugePar_invol (hG : G.Adapted C γ) (ha : G.Spinor a) : ∃ P : WithLp 2 (𝔤 × W) →L[ℝ] _,
    adjoint P = P ∧ ∀ w, gaugePar γ a (G.invol ρ ρ' K
      ((G.content 𝔤).bos ((G.content 𝔤).toBos w))) = P (gaugePar γ a w) := by
  refine ⟨pairMap ρ 0, ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_,
    fun w => ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪u.fst, ρ v.fst⟫_ℝ + ⟪u.snd, (0 : W)⟫_ℝ = ⟪ρ u.fst, v.fst⟫_ℝ + ⟪(0 : W), v.snd⟫_ℝ
    rw [inner_zero_right, inner_zero_left, h.inner_ρ]
  · rw [hG.gaugePar_eq ha, hG.gaugePar_eq ha, map_sum]
    refine sum_congr rfl fun L hL => ?_
    rw [map_smul]
    refine congrArg _ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · refine (invol_fst _ L).trans ?_
      rw [bos_toBos_apply hL]
      rfl
    · refine (invol_snd _ L).trans ?_
      rw [bos_toBos_apply hL]
      simp only [h.K_zero' hL, zero_smul, sum_const_zero, add_zero]
      change ρ' (0 - G.q 0) = 0
      rw [map_zero, sub_zero, map_zero]

/-- **The supercharges of the fixed part**: the four conditions. -/
theorem compatible (hG : G.Adapted C γ) (hγ : IsGamma γ) (ha : G.Spinor a) {Z' Θ' : Type*}
    [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']
    [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ']
    {F' : FieldContent κ σ (WithLp 2 (𝔤 × W)) Z' Θ'}
    (hF : F'.IsFixedPart (G.content 𝔤) (G.invol ρ ρ' K) (G.invol ρ ρ' (spinRep γ K))) :
    F'.Compatible C.tot γ a :=
  hF.compatible (hG.compatible hγ ha) (h.vertex_invol_E hγ ha)
    (fun z => h.quadF_invol hG hγ ha z.2) (h.gaugePar_invol hG ha)

/-- The transposes of the derivatives of `B_a` map the fixed fermions to fixed bosons. -/
theorem adjoint_quadF'_mem (hG : G.Adapted C γ) (hγ : IsGamma γ) (ha : G.Spinor a)
    (hJP : G.Js * G.Pf = 0) {Z' Θ' : Type*}
    [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']
    [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ']
    {F' : FieldContent κ σ (WithLp 2 (𝔤 × W)) Z' Θ'}
    (hF : F'.IsFixedPart (G.content 𝔤) (G.invol ρ ρ' K) (G.invol ρ ρ' (spinRep γ K)))
    (z : Z') (ψ : Θ') :
    adjoint (C.tot.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F'.bos z)) (F'.fer ψ) ∈
      Set.range F'.bos :=
  hF.adjoint_quadF'_mem
    (fun z ψ => mem_range_bos.2 (hG.adjoint_quadF'_mem ha hJP z.2 ψ.2))
    (fun z => h.quadF_invol hG hγ ha z.2) z ψ

end Involution

end Grading

end LeanD0D4
