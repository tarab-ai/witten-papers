/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Square

/-!
# Models with two kinds of fields

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The colour space is `𝔤 ⊕ W` (`ColourData`). Some of the bosons `z_K` lie in `𝔤`, the others in `W`;
the fermions lie in `𝔤` on the image of a projection `Pf`, and in `W` on its kernel. A part of `W`
(the strings between two kinds of branes) can have a complex structure `j`. It is coupled to a
complex structure `J` of the bosons by the condition `J y = j y`.

  * `Grading`                         the data `p`, `J`, `Pf`, `Js`, `q`, `j`
  * `Grading.bosSub`, `ferSub`        the spaces of bosons and fermions
  * `Grading.content`                 the field content
  * `Grading.Adapted`                 the relations between the data and the matrices `γ_K`
  * `Grading.bos_toBos_apply`         the projection to the bosons, for the indices in `p`
  * `Grading.compatible`              the four conditions of `FieldContent.Compatible`, so that the
                                      square of the supercharge and the criterion hold

Papers: papers/one-bound-state Section 2 (`k` D0-branes on `N` D4-branes), papers/e8-wall Section 2.
-/

open Finset InnerProductSpace
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable {𝔤 W : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem fst_sum {ι : Type*} (s : Finset ι) (u : ι → WithLp 2 (𝔤 × W)) :
    (∑ i ∈ s, u i).fst = ∑ i ∈ s, (u i).fst := map_sum (WithLp.fstₗ 2 ℝ 𝔤 W) u s

theorem snd_sum {ι : Type*} (s : Finset ι) (u : ι → WithLp 2 (𝔤 × W)) :
    (∑ i ∈ s, u i).snd = ∑ i ∈ s, (u i).snd := map_sum (WithLp.sndₗ 2 ℝ 𝔤 W) u s

theorem sum_mulVec_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Matrix σ σ ℝ) (v : σ → ℝ)
    (x : σ → V) : ∑ α, (A *ᵥ v) α • x α = ∑ α, v α • ∑ β, Aᵀ α β • x β := by
  simp only [Matrix.mulVec, dotProduct, sum_smul, smul_sum, smul_smul, Matrix.transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

/-- The data of a model with two kinds of fields: `p` is the set of the bosons in `𝔤`, `Pf` the
projection to the fermions in `𝔤`. On the image of `q` in `W` the fields satisfy `J y = j y`, and
`Js ψ = j ψ` for the fermions. -/
structure Grading (κ σ W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  p : Finset κ
  J : Matrix κ κ ℝ
  Pf : Matrix σ σ ℝ
  Js : Matrix σ σ ℝ
  q : W →ₗ[ℝ] W
  j : W →ₗ[ℝ] W

namespace Grading

variable (G : Grading κ σ W) (𝔤)

/-- The bosons: `z_K ∈ 𝔤` for `K ∈ p`, `z_K ∈ W` for the others, and `∑ M, J_KM q(z_M) = j(z_K)`. -/
def bosSub : Submodule ℝ (Bos κ (WithLp 2 (𝔤 × W))) where
  carrier := {z | (∀ K ∈ G.p, (z K).snd = 0) ∧ (∀ K ∉ G.p, (z K).fst = 0) ∧
    ∀ K, ∑ M, G.J K M • G.q (z M).snd = G.j (z K).snd}
  add_mem' := fun {z z'} hz hz' => ⟨fun K hK => by simp [hz.1 K hK, hz'.1 K hK],
    fun K hK => by simp [hz.2.1 K hK, hz'.2.1 K hK],
    fun K => by simp [smul_add, sum_add_distrib, hz.2.2 K, hz'.2.2 K]⟩
  zero_mem' := ⟨fun K _ => rfl, fun K _ => rfl, fun K => by simp⟩
  smul_mem' := fun c z hz => ⟨fun K hK => by simp [hz.1 K hK],
    fun K hK => by simp [hz.2.1 K hK],
    fun K => by simp [smul_comm _ c, ← smul_sum, hz.2.2 K]⟩

/-- The fermions: the image of `Pf` with values in `𝔤`, its kernel with values in `W`, and
`∑ β, Js_αβ q(ψ_β) = j(ψ_α)`. -/
def ferSub : Submodule ℝ (Bos σ (WithLp 2 (𝔤 × W))) where
  carrier := {ψ | (∀ α, ∑ β, G.Pf α β • (ψ β).fst = (ψ α).fst) ∧
    (∀ α, ∑ β, G.Pf α β • (ψ β).snd = 0) ∧ ∀ α, ∑ β, G.Js α β • G.q (ψ β).snd = G.j (ψ α).snd}
  add_mem' := fun {z z'} hz hz' => ⟨fun K => by simp [smul_add, sum_add_distrib, hz.1 K, hz'.1 K],
    fun K => by simp [smul_add, sum_add_distrib, hz.2.1 K, hz'.2.1 K],
    fun K => by simp [smul_add, sum_add_distrib, hz.2.2 K, hz'.2.2 K]⟩
  zero_mem' := ⟨fun K => by simp, fun K => by simp, fun K => by simp⟩
  smul_mem' := fun c z hz => ⟨fun K => by simp [smul_comm _ c, ← smul_sum, hz.1 K],
    fun K => by simp [smul_comm _ c, ← smul_sum, hz.2.1 K],
    fun K => by simp [smul_comm _ c, ← smul_sum, hz.2.2 K]⟩

/-- The field content of the model. -/
noncomputable def content : FieldContent κ σ (WithLp 2 (𝔤 × W)) (G.bosSub 𝔤) (G.ferSub 𝔤) where
  bos := (G.bosSub 𝔤).subtypeₗᵢ
  fer := (G.ferSub 𝔤).subtypeₗᵢ

variable {G 𝔤}

theorem mem_range_bos {z : Bos κ (WithLp 2 (𝔤 × W))} :
    z ∈ Set.range (G.content 𝔤).bos ↔ z ∈ G.bosSub 𝔤 := by
  change z ∈ Set.range (Subtype.val : G.bosSub 𝔤 → _) ↔ _
  rw [Subtype.range_coe]
  rfl

theorem mem_range_fer {ψ : Bos σ (WithLp 2 (𝔤 × W))} :
    ψ ∈ Set.range (G.content 𝔤).fer ↔ ψ ∈ G.ferSub 𝔤 := by
  change ψ ∈ Set.range (Subtype.val : G.ferSub 𝔤 → _) ↔ _
  rw [Subtype.range_coe]
  rfl

/-- The relations between the data of the model and the matrices `γ_K`: `Pf` is symmetric, commutes
with `γ_K` for the bosons in `𝔤`, and `Pf γ_K = γ_K (1 - Pf)` for the others; `J` is a rotation of
the bosons in `W`, and `Js` acts on the spinors as this rotation; the maps `q` and `j` commute with
the action of `𝔤`. -/
structure Adapted (G : Grading κ σ W) (C : ColourData 𝔤 W) (γ : κ → Matrix σ σ ℝ) : Prop where
  Pf_symm : G.Pfᵀ = G.Pf
  Pf_comm : ∀ K ∈ G.p, G.Pf * γ K = γ K * G.Pf
  Pf_anti : ∀ K ∉ G.p, G.Pf * γ K = γ K - γ K * G.Pf
  J_skew : G.Jᵀ = -G.J
  J_eq_zero : ∀ K ∈ G.p, ∀ M, G.J M K = 0
  Js_skew : G.Jsᵀ = -G.Js
  Js_comm : ∀ L, G.Js * γ L = γ L * G.Js + ∑ M, G.J M L • γ M
  q_act : ∀ x y, G.q (C.act x y) = C.act x (G.q y)
  j_act : ∀ x y, G.j (C.act x y) = C.act x (G.j y)

variable {C : ColourData 𝔤 W} {γ : κ → Matrix σ σ ℝ} {a : σ → ℝ}

theorem Adapted.J_eq_zero' (hG : G.Adapted C γ) {K : κ} (hK : K ∈ G.p) (M : κ) : G.J K M = 0 := by
  have h := congrFun (congrFun hG.J_skew M) K
  rw [Matrix.transpose_apply, Matrix.neg_apply, hG.J_eq_zero K hK, neg_zero] at h
  exact h

/-- **The projection to the bosons** for the indices in `p`: it is the projection to `𝔤`. -/
theorem bos_toBos_apply {K : κ} (hK : K ∈ G.p) (w : Bos κ (WithLp 2 (𝔤 × W))) :
    (G.content 𝔤).bos ((G.content 𝔤).toBos w) K = WithLp.toLp 2 ((w K).fst, 0) := by
  refine ext_inner_right ℝ fun u => ?_
  let v : Bos κ (WithLp 2 (𝔤 × W)) := PiLp.single 2 K (WithLp.toLp 2 (u.fst, 0))
  have hv (M : κ) : (v M).snd = 0 := by
    by_cases h : M = K
    · subst h
      simp [v]
    · simp [v, h]
  have h1 : v ∈ G.bosSub 𝔤 :=
    ⟨fun M _ => hv M, fun M hM => by simp [v, show M ≠ K from fun h => hM (h ▸ hK)],
      fun M => by simp [hv]⟩
  have h2 (w' : Bos κ (WithLp 2 (𝔤 × W))) : ⟪w', v⟫_ℝ = ⟪(w' K).fst, u.fst⟫_ℝ := by
    rw [PiLp.inner_apply, sum_eq_single K (fun M _ h => by simp [v, h])
      fun h => absurd (mem_univ K) h, PiLp.single_eq_same]
    change ⟪(w' K).fst, u.fst⟫_ℝ + ⟪(w' K).snd, (0 : W)⟫_ℝ = _
    rw [inner_zero_right, add_zero]
  have h3 : ((G.content 𝔤).bos ((G.content 𝔤).toBos w) K).snd = 0 :=
    ((G.content 𝔤).toBos w).2.1 K hK
  change ⟪((G.content 𝔤).bos ((G.content 𝔤).toBos w) K).fst, u.fst⟫_ℝ +
    ⟪((G.content 𝔤).bos ((G.content 𝔤).toBos w) K).snd, u.snd⟫_ℝ =
      ⟪(w K).fst, u.fst⟫_ℝ + ⟪(0 : W), u.snd⟫_ℝ
  rw [h3, inner_zero_left, ← h2, ← h2]
  congr 1
  exact ((G.content 𝔤).bos.inner_map_map _ ⟨v, h1⟩).trans ((G.content 𝔤).inner_toBos w ⟨v, h1⟩)

/-- The spinors `a` for which the supercharge `D_a` belongs to the model. -/
structure Spinor (G : Grading κ σ W) (a : σ → ℝ) : Prop where
  Pf_mulVec : G.Pf *ᵥ a = a
  Js_mulVec : G.Js *ᵥ a = 0

/-- `⟨a, γ_K a⟩ = 0` for the bosons in `W`. -/
theorem Adapted.dot_eq_zero (hG : G.Adapted C γ) (ha : G.Spinor a) {K : κ} (hK : K ∉ G.p) :
    a ⬝ᵥ γ K *ᵥ a = 0 := by
  have h1 : a ⬝ᵥ (G.Pf * γ K) *ᵥ a = a ⬝ᵥ γ K *ᵥ a := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.Pf_symm,
      ha.Pf_mulVec]
  rw [hG.Pf_anti K hK, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ha.Pf_mulVec,
    sub_self] at h1
  exact h1.symm

variable (𝔤 W) in
/-- The projection of `𝔤 ⊕ W` to `𝔤`. -/
noncomputable def projAlg : WithLp 2 (𝔤 × W) →L[ℝ] WithLp 2 (𝔤 × W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (u.fst, 0)
      map_add' := fun u v => WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
      map_smul' := fun c u => WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp) }

theorem projAlg_apply (u : WithLp 2 (𝔤 × W)) : projAlg 𝔤 W u = WithLp.toLp 2 (u.fst, 0) := rfl

theorem adjoint_projAlg : adjoint (projAlg 𝔤 W) = projAlg 𝔤 W := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪u.fst, v.fst⟫_ℝ + ⟪u.snd, (0 : W)⟫_ℝ = ⟪u.fst, v.fst⟫_ℝ + ⟪(0 : W), v.snd⟫_ℝ
  rw [inner_zero_right, inner_zero_left]

/-! ### The four conditions -/

/-- `Js γ_L a = ∑ M, J_ML γ_M a` -/
theorem Adapted.Js_mulVec (hG : G.Adapted C γ) (ha : G.Spinor a) (L : κ) :
    G.Js *ᵥ (γ L *ᵥ a) = ∑ M, G.J M L • γ M *ᵥ a := by
  rw [Matrix.mulVec_mulVec, hG.Js_comm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ha.Js_mulVec,
    Matrix.mulVec_zero, zero_add, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

theorem Adapted.Pf_mulVec_mem (hG : G.Adapted C γ) (ha : G.Spinor a) {K : κ} (hK : K ∈ G.p) :
    G.Pf *ᵥ (γ K *ᵥ a) = γ K *ᵥ a := by
  rw [Matrix.mulVec_mulVec, hG.Pf_comm K hK, ← Matrix.mulVec_mulVec, ha.Pf_mulVec]

theorem Adapted.Pf_mulVec_notMem (hG : G.Adapted C γ) (ha : G.Spinor a) {K : κ} (hK : K ∉ G.p) :
    G.Pf *ᵥ (γ K *ᵥ a) = 0 := by
  rw [Matrix.mulVec_mulVec, hG.Pf_anti K hK, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ha.Pf_mulVec, sub_self]

/-- A linear map `z ↦ ∑ K, c_K ⊗ z_K` has its values in the space of the fermions, if the spinors
`c_K` have the symmetries of `γ_K a`. -/
theorem vertex_mem {c : κ → σ → ℝ} (h1 : ∀ K ∈ G.p, G.Pf *ᵥ c K = c K)
    (h2 : ∀ K ∉ G.p, G.Pf *ᵥ c K = 0) (h3 : ∀ L ∉ G.p, G.Js *ᵥ c L = ∑ M, G.J M L • c M)
    {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) : vertex c z ∈ G.ferSub 𝔤 := by
  have e1 (β : σ) : (vertex c z β).fst = ∑ K, c K β • (z K).fst := by simp [fst_sum]
  have e2 (β : σ) : (vertex c z β).snd = ∑ K, c K β • (z K).snd := by simp [snd_sum]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · simp only [e1, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [← sum_smul]
    by_cases hK : K ∈ G.p
    · exact congrArg (· • (z K).fst) (congrFun (h1 K hK) α)
    · rw [hz.2.1 K hK, smul_zero, smul_zero]
  · simp only [e2, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_eq_zero fun K _ => ?_
    rw [← sum_smul]
    by_cases hK : K ∈ G.p
    · rw [hz.1 K hK, smul_zero]
    · rw [show ∑ β, G.Pf α β * c K β = 0 from congrFun (h2 K hK) α, zero_smul]
  · simp only [e2, map_sum, map_smul, smul_sum, smul_smul, ← hz.2.2]
    rw [sum_comm, sum_comm (f := fun K L => (c K α * G.J K L) • G.q (z L).snd)]
    refine sum_congr rfl fun L _ => ?_
    rw [← sum_smul, ← sum_smul]
    by_cases hL : L ∈ G.p
    · rw [hz.1 L hL, map_zero, smul_zero, smul_zero]
    · congr 1
      refine (congrFun (h3 L hL) α).trans ?_
      rw [Finset.sum_apply]
      exact sum_congr rfl fun M _ => mul_comm _ _

/-- A quadratic map `z ↦ ∑ K L, w_KL ⊗ [z_K, z_L]` has its values in the space of the fermions, if
the spinors `w_KL` have the symmetries of `γ_K γ_L a`. -/
theorem quadF_mem (hq : ∀ x y, G.q (C.act x y) = C.act x (G.q y))
    (hj : ∀ x y, G.j (C.act x y) = C.act x (G.j y)) {w : κ → κ → σ → ℝ}
    (h1 : ∀ K L, (K ∈ G.p ↔ L ∈ G.p) → G.Pf *ᵥ w K L = w K L)
    (h2 : ∀ K ∈ G.p, ∀ L ∉ G.p, G.Pf *ᵥ (w K L - w L K) = 0)
    (h3 : ∀ K ∈ G.p, ∀ L ∉ G.p, G.Js *ᵥ (w K L - w L K) = ∑ M, G.J M L • (w K M - w M K))
    {z : Bos κ (WithLp 2 (𝔤 × W))} (hz : z ∈ G.bosSub 𝔤) : C.tot.quadF w z ∈ G.ferSub 𝔤 := by
  have e1 (β : σ) : (C.tot.quadF w z β).fst =
      ∑ K, ∑ L, w K L β • (C.br (z K).fst (z L).fst + C.mom (z K).snd (z L).snd) := by
    simp [fst_sum]
  have e2 (β : σ) : (C.tot.quadF w z β).snd =
      ∑ K, ∑ L, (w K L - w L K) β • C.act (z K).fst (z L).snd := by
    simp only [SkewBracket.quadF_apply, snd_sum, WithLp.smul_snd, ColourData.tot_snd,
      Pi.sub_apply, smul_sub, sub_smul, sum_sub_distrib]
    rw [sum_comm (f := fun K L => w K L β • C.act (z L).fst (z K).snd)]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · simp only [e1, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun L _ => ?_
    rw [← sum_smul]
    by_cases hK : K ∈ G.p <;> by_cases hL : L ∈ G.p
    · exact congrArg (· • _) (congrFun (h1 K L (by tauto)) α)
    · rw [hz.1 K hK, hz.2.1 L hL, map_zero, C.mom_swap, ← zero_smul ℝ (0 : W), C.mom_smul_right]
      simp
    · rw [hz.1 L hL, hz.2.1 K hK, map_zero, ← zero_smul ℝ (0 : W), C.mom_smul_right]
      simp
    · exact congrArg (· • _) (congrFun (h1 K L (by tauto)) α)
  · simp only [e2, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_eq_zero fun K _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun L _ => ?_
    rw [← sum_smul]
    by_cases hK : K ∈ G.p <;> by_cases hL : L ∈ G.p
    · rw [hz.1 L hL, map_zero, smul_zero]
    · rw [show ∑ β, G.Pf α β * (w K L - w L K) β = 0 from congrFun (h2 K hK L hL) α, zero_smul]
    · rw [hz.1 L hL, map_zero, smul_zero]
    · rw [hz.2.1 K hK, map_zero, LinearMap.zero_apply, smul_zero]
  · simp only [e2, map_sum, map_smul, hq, hj, ← hz.2.2, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_comm, sum_comm (f := fun L M => ((w K L - w L K) α * G.J L M) •
      C.act (z K).fst (G.q (z M).snd))]
    refine sum_congr rfl fun L _ => ?_
    rw [← sum_smul, ← sum_smul]
    by_cases hK : K ∈ G.p
    · by_cases hL : L ∈ G.p
      · rw [hz.1 L hL, map_zero, map_zero, smul_zero, smul_zero]
      · congr 1
        refine (congrFun (h3 K hK L hL) α).trans ?_
        rw [Finset.sum_apply]
        exact sum_congr rfl fun M _ => mul_comm _ _
    · rw [hz.2.1 K hK, map_zero, LinearMap.zero_apply, smul_zero, smul_zero]

/-- The parameter `l(z) = ∑ K, ⟨a, γ_K a⟩ z_K` of the gauge transformation contains only the bosons
in `𝔤`. -/
theorem Adapted.gaugePar_eq (hG : G.Adapted C γ) (ha : G.Spinor a)
    (w : Bos κ (WithLp 2 (𝔤 × W))) :
    gaugePar γ a w = ∑ K ∈ G.p, (a ⬝ᵥ γ K *ᵥ a) • w K := by
  rw [gaugePar_apply, ← sum_subset (subset_univ G.p)]
  intro K _ hK
  rw [hG.dot_eq_zero ha hK, zero_smul]

/-- **The condition on `l(z)`**: the projection to the bosons acts on `l(z)` as the projection of
`𝔤 ⊕ W` to `𝔤`. -/
theorem Adapted.gaugePar_bos_toBos (hG : G.Adapted C γ) (ha : G.Spinor a)
    (w : Bos κ (WithLp 2 (𝔤 × W))) :
    gaugePar γ a ((G.content 𝔤).bos ((G.content 𝔤).toBos w)) = projAlg 𝔤 W (gaugePar γ a w) := by
  rw [hG.gaugePar_eq ha, hG.gaugePar_eq ha, map_sum]
  refine sum_congr rfl fun K hK => ?_
  rw [bos_toBos_apply hK, map_smul, projAlg_apply]

/-- **The four conditions** hold for the models with two kinds of fields. -/
theorem Adapted.compatible (hG : G.Adapted C γ) (hγ : IsGamma γ) (ha : G.Spinor a) :
    (G.content 𝔤).Compatible C.tot γ a where
  E_mem z := mem_range_fer.2 (vertex_mem (fun K hK => hG.Pf_mulVec_mem ha hK)
    (fun K hK => hG.Pf_mulVec_notMem ha hK) (fun L _ => hG.Js_mulVec ha L) z.2)
  adjoint_E_mem ψ := mem_range_bos.2 (by
    have h1 (M : κ) : adjoint (vertex (fun K => γ K *ᵥ a) : Bos κ (WithLp 2 (𝔤 × W)) →L[ℝ]
        Bos σ (WithLp 2 (𝔤 × W))) ((G.content 𝔤).fer ψ) M = ∑ α, (γ M *ᵥ a) α • ψ.1 α := by
      rw [vertex, adjoint_spin]
      rfl
    refine ⟨fun K hK => ?_, fun K hK => ?_, fun K => ?_⟩
    · rw [h1, snd_sum, ← hG.Pf_mulVec_mem ha hK]
      simp only [WithLp.smul_snd]
      rw [sum_mulVec_smul, hG.Pf_symm]
      simp only [ψ.2.2.1, smul_zero, sum_const_zero]
    · have h2 := sum_mulVec_smul G.Pf (γ K *ᵥ a) fun α => (ψ.1 α).fst
      rw [hG.Pf_symm, hG.Pf_mulVec_notMem ha hK] at h2
      simp only [ψ.2.1, Pi.zero_apply, zero_smul, sum_const_zero] at h2
      rw [h1, fst_sum]
      simpa only [WithLp.smul_fst] using h2.symm
    · have h2 := sum_mulVec_smul G.Js (γ K *ᵥ a) fun α => G.q (ψ.1 α).snd
      simp only [hG.Js_skew, Matrix.neg_apply, neg_smul, sum_neg_distrib, ψ.2.2.2, smul_neg,
        hG.Js_mulVec ha] at h2
      simp only [h1, snd_sum, WithLp.smul_snd, map_sum, map_smul]
      rw [← neg_neg (∑ α, (γ K *ᵥ a) α • G.j (ψ.1 α).snd), ← h2]
      have h3 (M : κ) : G.J K M = -G.J M K := congrFun (congrFun hG.J_skew M) K
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_smul, h3, smul_sum, smul_smul,
        neg_mul, neg_smul, sum_neg_distrib]
      rw [sum_comm])
  B_mem z := mem_range_fer.2 (by
    have h0 (K L : κ) : (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a = (1 / 2 : ℝ) • γ K *ᵥ (γ L *ᵥ a) := by
      rw [Matrix.mulVec_mulVec]
    have h1 {K L : κ} (hKL : K ≠ L) : (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a -
        (1 / 2 : ℝ) • (γ L * γ K) *ᵥ a = γ K *ᵥ (γ L *ᵥ a) := by
      rw [hγ.mul_comm_of_ne hKL.symm, Matrix.mulVec_mulVec, Matrix.neg_mulVec]
      module
    have h2 {K L : κ} (hK : K ∈ G.p) (hL : L ∉ G.p) : K ≠ L := fun h => hL (h ▸ hK)
    refine quadF_mem hG.q_act hG.j_act (fun K L hKL => ?_) (fun K hK L hL => ?_)
      (fun K hK L hL => ?_) z.2
    · rw [h0, Matrix.mulVec_smul]
      congr 1
      by_cases hK : K ∈ G.p
      · rw [Matrix.mulVec_mulVec, hG.Pf_comm K hK, ← Matrix.mulVec_mulVec,
          hG.Pf_mulVec_mem ha (hKL.1 hK)]
      · rw [Matrix.mulVec_mulVec, hG.Pf_anti K hK, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
          hG.Pf_mulVec_notMem ha (fun h => hK (hKL.2 h)), Matrix.mulVec_zero, sub_zero]
    · rw [h1 (h2 hK hL), Matrix.mulVec_mulVec, hG.Pf_comm K hK, ← Matrix.mulVec_mulVec,
        hG.Pf_mulVec_notMem ha hL, Matrix.mulVec_zero]
    · rw [h1 (h2 hK hL), Matrix.mulVec_mulVec, hG.Js_comm, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec, hG.Js_mulVec ha, Matrix.sum_mulVec, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hG.J_eq_zero K hK, zero_smul,
        Matrix.zero_mulVec, sum_const_zero, add_zero]
      refine sum_congr rfl fun M _ => ?_
      by_cases hM : M ∈ G.p
      · rw [hG.J_eq_zero' hM, zero_smul, zero_smul]
      · rw [h1 (h2 hK hM)])
  gauge := ⟨projAlg 𝔤 W, adjoint_projAlg, hG.gaugePar_bos_toBos ha⟩

end Grading

end LeanD0D4
