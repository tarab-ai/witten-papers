/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Contraction
import Geomlib.Manifold.Riemannian.FormInner
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# The star operator of an oriented inner product space

Let `V` be a real inner product space of dimension `d` with an orientation `o`, and `l + k = d`. The
star operator sends an alternating map `α` of degree `k`, with values in a real or complex inner
product space, to the alternating map `α ⌟ vol` of degree `l`. The convention is the usual one:
`α ∧ *β = ⟪α, β⟫ vol`; so `*dx = dy` and `*dy = -dx` on the plane.

## Main statements

* `sum_oneWedge_curryLeft`: Euler's identity `∑ bᵢ^* ∧ ι_{bᵢ} α = (deg α) • α`.
* `hodgeStar_oneWedge`: `*(ℓ ∧ α) = (-1)^k ι_v (*α)`, where `v` represents `ℓ`.
* `hodgeStar_curryLeft`: `*(ι_v β) = (-1)^k ℓ ∧ *β` for `β` of degree `k + 1`.
* `hodgeStar_hodgeStar`: `**α = (-1)^(k * l) α`.
* `formInner_hodgeStar`: `⟪*α, *β⟫ = ⟪α, β⟫`.
* `hodgeStarₗᵢ`: the star operator as a linear isometry equivalence.
* `hodgeStar_map`: isometries respect the star operator.
* `formInner_comp_hodgeStar_comp`: `⟪L^* a, *(L^* c)⟫ = s ⟪a, *c⟫` for every linear map `L` with
  `L^* vol = s vol`. So `⟪a, *c⟫` depends on the inner product only through the volume form.
* `volForm_basis_of_eq`, `volForm_basis_of_ne`: the volume form on a basis is `± √det ⟪vᵢ, vⱼ⟫`.
-/

open Finset ContinuousAlternatingMap
open scoped Nat

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*} [Fintype ι] {k l d : ℕ}

/-- **Euler's identity** `∑ bᵢ^* ∧ ι_{bᵢ} α = (k + 1) • α` for `α` of degree `k + 1`. -/
theorem sum_oneWedge_curryLeft (b : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin (k + 1)]→L[ℝ] F) :
    ∑ i, oneWedge (innerSL ℝ (b i)) (α.curryLeft (b i)) = (k + 1 : ℝ) • α := by
  have h1 : ∑ i, (innerSL ℝ (b i)).smulRight (α.curryLeft (b i)) = α.curryLeft := by
    ext1 v
    rw [_root_.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ← map_smul]
    rw [← _root_.map_sum]
    congr 1
    conv_rhs => rw [← b.sum_repr v]
    exact sum_congr rfl fun i _ => by rw [b.repr_apply_apply]
  simp only [oneWedge_eq_alternatizeUncurryFin]
  have h2 := (_root_.map_sum (alternatizeUncurryFinCLM ℝ V F (n := k))
    (fun i => (innerSL ℝ (b i)).smulRight (α.curryLeft (b i))) univ).symm
  refine h2.trans ?_
  rw [h1]
  change alternatizeUncurryFin α.curryLeft = _
  rw [alternatizeUncurryFin_curryLeft]
  ext v
  simp [← Nat.cast_smul_eq_nsmul ℝ, add_smul]

/-! ### The volume form -/

section volForm

variable [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d))

/-- Mathlib's volume form `o.volumeForm` as a continuous alternating map. -/
noncomputable def volForm : V [⋀^Fin d]→L[ℝ] ℝ :=
  o.volumeForm.mkContinuous 1 fun v => by
    rw [one_mul]
    exact o.abs_volumeForm_apply_le v

@[simp]
theorem volForm_apply (v : Fin d → V) : volForm o v = o.volumeForm v := rfl

theorem volForm_neg : volForm (-o) = -volForm o := by
  ext v
  simp [Orientation.volumeForm_neg_orientation]

/-- An alternating map of a degree larger than the dimension is zero. -/
theorem ContinuousAlternatingMap.eq_zero_of_finrank_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (h : Module.finrank ℝ V < k)
    (α : V [⋀^Fin k]→L[ℝ] F) : α = 0 := by
  ext v
  refine α.toAlternatingMap.map_linearDependent v fun hv => ?_
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem volForm_apply_sq (b : OrthonormalBasis (Fin d) ℝ V) : volForm o b * volForm o b = 1 := by
  rw [volForm_apply, ← abs_mul_abs_self, o.abs_volumeForm_apply_of_orthonormal b, one_mul]

variable {o} in
theorem volForm_apply_of_orientation_eq (b : OrthonormalBasis (Fin d) ℝ V)
    (hb : b.toBasis.orientation = o) : volForm o b = 1 := by
  rw [volForm_apply, o.volumeForm_robust b hb]
  exact b.toBasis.det_self

end volForm

/-! ### The definition -/

variable [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d))

/-- **The star operator** `*α = α ⌟ vol`, from degree `k` to degree `l`, where `l + k = d`. -/
noncomputable def hodgeStar (h : l + k = d) (α : V [⋀^Fin k]→L[ℝ] F) : V [⋀^Fin l]→L[ℝ] F :=
  formContract k α (degCast h.symm (volForm o))

theorem hodgeStar_add (h : l + k = d) (α β : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (α + β) = hodgeStar o h α + hodgeStar o h β := formContract_add _ _ _ _

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem hodgeStar_smul {R : Type*} [Monoid R] [DistribMulAction R F] [ContinuousConstSMul R F]
    [SMulCommClass ℝ R F] (h : l + k = d) (c : R) (α : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (c • α) = c • hodgeStar o h α := formContract_smul _ _ _ _

/-- The star operator as a linear map. -/
noncomputable def hodgeStarₗ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : l + k = d) : (V [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] V [⋀^Fin l]→L[ℝ] F where
  toFun := hodgeStar o h
  map_add' := hodgeStar_add o h
  map_smul' := hodgeStar_smul o h

@[simp]
theorem hodgeStarₗ_apply (h : l + k = d) (α : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStarₗ o F h α = hodgeStar o h α := rfl

@[simp]
theorem hodgeStar_zero (h : l + k = d) : hodgeStar o h (0 : V [⋀^Fin k]→L[ℝ] F) = 0 :=
  map_zero (hodgeStarₗ o F h)

theorem hodgeStar_neg (h : l + k = d) (α : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (-α) = -hodgeStar o h α := map_neg (hodgeStarₗ o F h) α

theorem hodgeStar_sub (h : l + k = d) (α β : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (α - β) = hodgeStar o h α - hodgeStar o h β := map_sub (hodgeStarₗ o F h) α β

theorem hodgeStar_sum {κ : Type*} (s : Finset κ) (h : l + k = d) (α : κ → V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (∑ i ∈ s, α i) = ∑ i ∈ s, hodgeStar o h (α i) :=
  _root_.map_sum (hodgeStarₗ o F h) α s

/-- The other orientation changes the sign. -/
theorem hodgeStar_neg_orientation (h : l + k = d) (α : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar (-o) h α = -hodgeStar o h α := by
  subst h
  rw [hodgeStar, volForm_neg, degCast_rfl, formContract_neg_right]
  rfl

/-! ### Contraction and wedge product -/

/-- **`*(ℓ ∧ α) = (-1)^k ι_v (*α)`** for `α` of degree `k`, where `v` represents `ℓ`. -/
theorem hodgeStar_oneWedge {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w)
    (h : l + (k + 1) = d) (h' : l + 1 + k = d) (α : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (oneWedge ℓ α) = (-1 : ℝ) ^ k • (hodgeStar o h' α).curryLeft v := by
  subst h
  rw [hodgeStar, hodgeStar, degCast_rfl, formContract_oneWedge hv]
  exact formContract_curryLeft v k α (volForm o)

/-- **`*(ι_v β) = (-1)^k ℓ ∧ *β`** for `β` of degree `k + 1`, where `v` represents `ℓ`. -/
theorem hodgeStar_curryLeft {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w)
    (h : l + (k + 1) = d) (h' : l + 1 + k = d) (β : V [⋀^Fin (k + 1)]→L[ℝ] F) :
    hodgeStar o h' (β.curryLeft v) = (-1 : ℝ) ^ k • oneWedge ℓ (hodgeStar o h β) := by
  subst h'
  have h1 := formContract_oneWedge_right hv k β (volForm o)
  have h2 : oneWedge ℓ (volForm o) = 0 := eq_zero_of_finrank_lt (by
    rw [Fact.out (p := Module.finrank ℝ V = l + 1 + k)]
    omega) _
  rw [h2] at h1
  have h3 := h1.symm.trans (formContract_zero (l := l + 1) (k + 1) β)
  rw [hodgeStar, hodgeStar, degCast_rfl, eq_neg_of_add_eq_zero_right h3, pow_succ]
  simp

/-! ### The degrees `0` and `d` -/

/-- In degree `0`: `*α = vol • α`. In particular `*1 = vol`. -/
theorem hodgeStar_zero_apply (h : d + 0 = d) (α : V [⋀^Fin 0]→L[ℝ] F) (w : Fin d → V) :
    hodgeStar o h α w = volForm o w • α 0 := rfl

/-- In degree `d`, before the sum is computed. -/
private theorem hodgeStar_top_eq_sum (h : 0 + d = d) (α : V [⋀^Fin d]→L[ℝ] F)
    (b : OrthonormalBasis (Fin d) ℝ V) (w : Fin 0 → V) : hodgeStar o h α w =
      ((d ! : ℝ)⁻¹) • ∑ i : Fin d → Fin d, volForm o (b ∘ i) • α (b ∘ i) := by
  rw [hodgeStar, formContract_apply b]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [degCast_apply]
  refine congrArg (· • α (b ∘ i)) (congrArg (volForm o) (funext fun j => ?_))
  exact Fin.append_left (b ∘ i) w j

/-- In degree `d`: `*α` is the value of `α` on an orthonormal basis, up to the sign that the basis
has. -/
theorem hodgeStar_top_apply (h : 0 + d = d) (α : V [⋀^Fin d]→L[ℝ] F)
    (b : OrthonormalBasis (Fin d) ℝ V) (w : Fin 0 → V) :
    hodgeStar o h α w = volForm o b • α b := by
  rw [hodgeStar_top_eq_sum o h α b]
  have h2 : ∑ i : Fin d → Fin d, volForm o (b ∘ i) • α (b ∘ i) =
      ∑ _σ : Equiv.Perm (Fin d), volForm o b • α b := by
    refine (Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin d) => (σ : Fin d → Fin d))
      DFunLike.coe_injective _ _ (fun i hi => ?_) fun σ => ?_).symm
    · have hi' : ¬ Function.Injective i := fun h' =>
        hi ⟨Equiv.ofBijective i (Finite.injective_iff_bijective.1 h'), rfl⟩
      rw [α.map_eq_zero_of_not_injective _ fun h' => hi' h'.of_comp, smul_zero]
    · have e1 : volForm o (b ∘ σ) = Equiv.Perm.sign σ • volForm o b :=
        o.volumeForm.map_perm b σ
      have e2 : α (b ∘ σ) = Equiv.Perm.sign σ • α b := α.toAlternatingMap.map_perm b σ
      rw [e1, e2]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [h2, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

omit [FiniteDimensional ℝ V] in
variable (V d) in
/-- An orthonormal basis indexed by `Fin d`. -/
theorem nonempty_orthonormalBasis_fin [FiniteDimensional ℝ V] :
    Nonempty (OrthonormalBasis (Fin d) ℝ V) :=
  ⟨(stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)⟩

/-- **`*vol = 1`.** -/
theorem hodgeStar_volForm (h : 0 + d = d) (w : Fin 0 → V) : hodgeStar o h (volForm o) w = 1 := by
  obtain ⟨b⟩ := nonempty_orthonormalBasis_fin V d
  rw [hodgeStar_top_apply o h _ b, smul_eq_mul, volForm_apply_sq]

/-! ### The star operator applied twice -/

/-- **`**α = (-1)^(k * l) α`** for `α` of degree `k`, where `k + l = d`. -/
theorem hodgeStar_hodgeStar : ∀ (k : ℕ) {l : ℕ} (h : l + k = d) (h' : k + l = d)
    (α : V [⋀^Fin k]→L[ℝ] F), hodgeStar o h' (hodgeStar o h α) = (-1 : ℝ) ^ (k * l) • α
  | 0, l, h, h', α => by
    obtain rfl : l = d := by omega
    obtain ⟨b⟩ := nonempty_orthonormalBasis_fin V l
    ext w
    rw [hodgeStar_top_apply o h' _ b, hodgeStar_zero_apply, smul_smul, volForm_apply_sq]
    simp only [one_smul, Nat.zero_mul, pow_zero]
    exact congrArg α (Subsingleton.elim _ _)
  | k + 1, l, h, h', α => by
    let b := stdOrthonormalBasis ℝ V
    have h1 : ∀ i, hodgeStar o h' (hodgeStar o h (oneWedge (innerSL ℝ (b i)) (α.curryLeft (b i)))) =
        (-1 : ℝ) ^ ((k + 1) * l) • oneWedge (innerSL ℝ (b i)) (α.curryLeft (b i)) := fun i => by
      have hv : ∀ w, innerSL ℝ (b i) w = inner ℝ (b i) w := fun w => rfl
      rw [hodgeStar_oneWedge o hv h (by omega), hodgeStar_smul,
        hodgeStar_curryLeft o hv (l := k) (k := l) (by omega) h',
        hodgeStar_hodgeStar k (l := l + 1) (by omega) (by omega), oneWedge_smul, smul_smul,
        smul_smul, ← pow_add, ← pow_add]
      congr 1
      rw [show k + l + k * (l + 1) = (k + 1) * l + 2 * k by ring, pow_add, pow_mul (-1 : ℝ) 2]
      simp
    have h2 : (k + 1 : ℝ) ≠ 0 := by positivity
    refine smul_right_injective _ h2 ?_
    dsimp only
    rw [← hodgeStar_smul, ← hodgeStar_smul, ← sum_oneWedge_curryLeft b α, hodgeStar_sum,
      hodgeStar_sum]
    simp only [h1]
    rw [← smul_sum, sum_oneWedge_curryLeft b α, smul_comm]

/-- The inverse of the star operator is `(-1)^(k * l) *`. -/
theorem smul_hodgeStar_hodgeStar (h : l + k = d) (h' : k + l = d) (α : V [⋀^Fin k]→L[ℝ] F) :
    (-1 : ℝ) ^ (k * l) • hodgeStar o h' (hodgeStar o h α) = α := by
  rw [hodgeStar_hodgeStar, smul_smul, ← mul_pow]
  simp

theorem hodgeStar_injective (h : l + k = d) :
    Function.Injective (hodgeStar o h : (V [⋀^Fin k]→L[ℝ] F) → V [⋀^Fin l]→L[ℝ] F) := by
  intro α β hαβ
  have h1 := congrArg (hodgeStar o ((add_comm k l).trans h)) hαβ
  rw [hodgeStar_hodgeStar, hodgeStar_hodgeStar] at h1
  exact smul_right_injective _ (pow_ne_zero _ (by norm_num)) h1

/-! ### The star operator is an isometry -/

section inner

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

omit [Fact (Module.finrank ℝ V = d)] in
private theorem formInner_smul_smul (c : ℝ) (hc : c * c = 1) (α β : V [⋀^Fin k]→L[ℝ] F) :
    formInner 𝕜 (c • α) (c • β) = formInner 𝕜 α β := by
  have h1 : ∀ γ : V [⋀^Fin k]→L[ℝ] F, c • γ = (c : 𝕜) • γ := fun γ => by
    ext v
    simp only [_root_.smul_apply]
    rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  rw [h1, h1, formInner_smul_left, formInner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
    ← RCLike.ofReal_mul, hc, RCLike.ofReal_one, one_mul]

omit [Fact (Module.finrank ℝ V = d)] [IsScalarTower ℝ 𝕜 F] in
/-- In degree `0` the inner product is the inner product of the values. -/
theorem formInner_of_isEmpty (α β : V [⋀^Fin 0]→L[ℝ] F) :
    formInner 𝕜 α β = inner 𝕜 (α 0) (β 0) := by
  rw [formInner]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, univ_unique, sum_singleton]
  congr 2 <;> exact Subsingleton.elim _ _

/-- **`⟪*α, *β⟫ = ⟪α, β⟫`.** -/
theorem formInner_hodgeStar : ∀ (k : ℕ) {l : ℕ} (h : l + k = d) (α β : V [⋀^Fin k]→L[ℝ] F),
    formInner 𝕜 (hodgeStar o h α) (hodgeStar o h β) = formInner 𝕜 α β
  | 0, l, h, α, β => by
    obtain rfl : l = d := by omega
    obtain ⟨b⟩ := nonempty_orthonormalBasis_fin V l
    have h1 : ((l ! : ℝ)⁻¹) * ∑ i : Fin l → Fin l, volForm o (b ∘ i) * volForm o (b ∘ i) = 1 :=
      (hodgeStar_top_eq_sum o (zero_add l) (volForm o) b ![]).symm.trans (hodgeStar_volForm o _ _)
    have h2 : ∀ i : Fin l → Fin l,
        inner 𝕜 (hodgeStar o h α (b ∘ i)) (hodgeStar o h β (b ∘ i)) =
        ((volForm o (b ∘ i) * volForm o (b ∘ i) : ℝ) : 𝕜) * inner 𝕜 (α 0) (β 0) := fun i => by
      rw [hodgeStar_zero_apply, hodgeStar_zero_apply, ← algebraMap_smul 𝕜 (volForm o _) (α 0),
        ← algebraMap_smul 𝕜 (volForm o _) (β 0), inner_smul_left, inner_smul_right,
        RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, ← mul_assoc, RCLike.ofReal_mul]
    rw [formInner_eq b, formInner_of_isEmpty]
    simp only [h2]
    rw [← sum_mul, ← mul_assoc, ← RCLike.ofReal_sum, ← RCLike.ofReal_natCast, ← RCLike.ofReal_inv,
      ← RCLike.ofReal_mul, h1, RCLike.ofReal_one, one_mul]
  | k + 1, l, h, α, β => by
    let b := stdOrthonormalBasis ℝ V
    have hs : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    have h' : l + 1 + k = d := by omega
    have h1 : ∀ i, formInner 𝕜 (hodgeStar o h (oneWedge (innerSL ℝ (b i)) (α.curryLeft (b i))))
        (hodgeStar o h β) = formInner 𝕜 (α.curryLeft (b i)) (β.curryLeft (b i)) := fun i => by
      have hv : ∀ w, innerSL ℝ (b i) w = inner ℝ (b i) w := fun w => rfl
      rw [← formInner_hodgeStar k h' (α.curryLeft (b i)), hodgeStar_oneWedge o hv h h',
        hodgeStar_curryLeft o hv h h' β, ← formInner_smul_smul _ hs, smul_smul, hs, one_smul,
        ← oneWedge_smul, ← formInner_conj_symm, ← formInner_oneWedge hv, formInner_conj_symm,
        oneWedge_smul]
    have h2 : (k + 1 : 𝕜) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    refine mul_left_cancel₀ h2 ?_
    rw [succ_mul_formInner b, ← sum_congr rfl fun i _ => h1 i]
    have h3 := congrArg (hodgeStar o h) (sum_oneWedge_curryLeft b α)
    have h4 : ((k : ℝ) + 1) • hodgeStar o h α = ((k + 1 : 𝕜)) • hodgeStar o h α := by
      ext v
      simp only [_root_.smul_apply]
      rw [← algebraMap_smul 𝕜 ((k : ℝ) + 1)]
      simp
    rw [hodgeStar_smul, h4, hodgeStar_sum] at h3
    have h5 := congrArg (fun γ => formInner 𝕜 γ (hodgeStar o h β)) h3
    rw [formInner_smul_left] at h5
    refine Eq.trans ?_ (h5.symm.trans ?_)
    · simp
    · exact sum_inner (E := FormFibre V F l) univ (fun i => hodgeStar o h
        (oneWedge (innerSL ℝ (b i)) (α.curryLeft (b i)))) (hodgeStar o h β)

variable (𝕜) in
include 𝕜 in
/-- **`|*α| = |α|`.** -/
theorem formNorm_hodgeStar (h : l + k = d) (α : V [⋀^Fin k]→L[ℝ] F) :
    formNorm (hodgeStar o h α) = formNorm α := by
  have h1 := formInner_hodgeStar (𝕜 := 𝕜) o k h α α
  rw [formInner_self, formInner_self] at h1
  exact (sq_eq_sq₀ (formNorm_nonneg _) (formNorm_nonneg _)).1 (by exact_mod_cast h1)

end inner

/-- **The star operator as a linear isometry equivalence** between the spaces of the values of
forms. -/
noncomputable def hodgeStarₗᵢ (𝕜 F : Type*) [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (h : l + k = d) :
    FormFibre V F k ≃ₗᵢ[𝕜] FormFibre V F l where
  toFun := hodgeStar (F := F) o h
  invFun α := (-1 : ℝ) ^ (k * l) • hodgeStar (F := F) o ((add_comm k l).trans h) α
  map_add' := hodgeStar_add o h
  map_smul' := hodgeStar_smul o h
  left_inv α := smul_hodgeStar_hodgeStar (F := F) o h ((add_comm k l).trans h) α
  right_inv α := (hodgeStar_smul (F := F) o h _ _).trans <| by
    rw [mul_comm k l]
    exact smul_hodgeStar_hodgeStar (F := F) o ((add_comm k l).trans h) h α
  norm_map' α := (FormFibre.norm_eq_formNorm _).trans <|
    (formNorm_hodgeStar o 𝕜 h _).trans (FormFibre.norm_eq_formNorm _).symm

@[simp]
theorem hodgeStarₗᵢ_apply {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (h : l + k = d) (α : FormFibre V F k) :
    hodgeStarₗᵢ o 𝕜 F h α = hodgeStar (F := F) o h α := rfl

/-! ### Isometries -/

/-- **Isometries respect the star operator**: `*(L^* α) = L^* (*α)`, for the orientation that `L`
carries from `V` to `W`. -/
theorem hodgeStar_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Fact (Module.finrank ℝ W = d)] (L : V ≃ₗᵢ[ℝ] W) (h : l + k = d)
    (α : W [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o h (α.compContinuousLinearMap (L : V →L[ℝ] W)) =
      (hodgeStar (Orientation.map (Fin d) L.toLinearEquiv o) h α).compContinuousLinearMap
        (L : V →L[ℝ] W) := by
  subst h
  have h1 : volForm o = (volForm (Orientation.map (Fin (l + k)) L.toLinearEquiv o)
      ).compContinuousLinearMap (L : V →L[ℝ] W) := by
    ext v
    rw [compContinuousLinearMap_apply, volForm_apply, volForm_apply, o.volumeForm_map L]
    refine congrArg o.volumeForm (funext fun j => ?_)
    exact (L.symm_apply_apply (v j)).symm
  rw [hodgeStar, hodgeStar, degCast_rfl, degCast_rfl, h1, formContract_comp_linearIsometryEquiv]

/-- **The star operator in coordinates**: for an isometry `L` of an inner product space `W` onto `V`
the pullback of `*α` is the contraction of the pullbacks of `α` and of the volume form. -/
theorem hodgeStar_comp_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (L : W ≃ₗᵢ[ℝ] V) (h : l + k = d)
    (α : V [⋀^Fin k]→L[ℝ] F) :
    (hodgeStar o h α).compContinuousLinearMap (L : W →L[ℝ] V) =
      formContract k (α.compContinuousLinearMap (L : W →L[ℝ] V))
        (degCast h.symm ((volForm o).compContinuousLinearMap (L : W →L[ℝ] V))) := by
  rw [degCast_compContinuousLinearMap, formContract_comp_linearIsometryEquiv]
  rfl

/-! ### The pairing of `a` and `*c` depends on the volume form only -/

theorem eq_volForm_smul (h : 0 + d = d) (c : V [⋀^Fin d]→L[ℝ] F) (w : Fin d → V) :
    c w = volForm o w • hodgeStar o h c 0 := by
  have h1 := hodgeStar_hodgeStar o d h (add_zero d) c
  rw [Nat.mul_zero, pow_zero, one_smul] at h1
  conv_lhs => rw [← h1]
  rfl

/-- **`⟪ℓ ∧ a, *c⟫ = (-1)^k ⟪a, *(ℓ ∧ c)⟫`** for `c` of degree `k`. -/
theorem formInner_oneWedge_hodgeStar {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (h : l + 1 + k = d) (h' : l + (k + 1) = d) (ℓ : V →L[ℝ] ℝ)
    (a : V [⋀^Fin l]→L[ℝ] F) (c : V [⋀^Fin k]→L[ℝ] F) :
    formInner 𝕜 (oneWedge ℓ a) (hodgeStar o h c) =
      (-1 : 𝕜) ^ k * formInner 𝕜 a (hodgeStar o h' (oneWedge ℓ c)) := by
  have hv := fun w => (inner_oneFormSharp ℓ w).symm
  rw [formInner_oneWedge hv, hodgeStar_oneWedge o hv h' h]
  have h1 : (-1 : ℝ) ^ k • (hodgeStar o h c).curryLeft (oneFormSharp ℓ) =
      (-1 : 𝕜) ^ k • (hodgeStar o h c).curryLeft (oneFormSharp ℓ) := by
    ext w
    simp only [_root_.smul_apply]
    rw [← algebraMap_smul 𝕜 ((-1 : ℝ) ^ k)]
    simp
  rw [h1, formInner_smul_right, ← mul_assoc, ← mul_pow]
  simp

/-- **`⟪L^* a, *(L^* c)⟫ = s ⟪a, *c⟫`** for every linear map `L` with `L^* vol = s vol`. The map `L`
need not be an isometry. -/
theorem formInner_comp_hodgeStar_comp {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [Fact (Module.finrank ℝ V' = d)] {o' : Orientation ℝ V' (Fin d)}
    {L : V' →L[ℝ] V} {s : ℝ} (hL : (volForm o).compContinuousLinearMap L = s • volForm o') :
    ∀ (l : ℕ) {k : ℕ} (h : l + k = d) (a : V [⋀^Fin l]→L[ℝ] F) (c : V [⋀^Fin k]→L[ℝ] F),
      formInner 𝕜 (a.compContinuousLinearMap L)
          (hodgeStar o' h (c.compContinuousLinearMap L)) =
        (s : 𝕜) * formInner 𝕜 a (hodgeStar o h c)
  | 0, k, h, a, c => by
    obtain rfl : k = d := by omega
    obtain ⟨b'⟩ := nonempty_orthonormalBasis_fin V' k
    have h1 : hodgeStar o' h (c.compContinuousLinearMap L) 0 = s • hodgeStar o h c 0 := by
      have h2 := congrArg (fun τ => τ b') hL
      simp only [compContinuousLinearMap_apply, _root_.smul_apply, smul_eq_mul] at h2
      rw [hodgeStar_top_apply o' h _ b', compContinuousLinearMap_apply, eq_volForm_smul o h c, h2,
        smul_smul, mul_left_comm, volForm_apply_sq, mul_one]
    have h2 : a.compContinuousLinearMap L 0 = a 0 := congrArg a (Subsingleton.elim _ _)
    rw [formInner_of_isEmpty, formInner_of_isEmpty, h1, h2, ← algebraMap_smul 𝕜 s,
      inner_smul_right, RCLike.algebraMap_eq_ofReal]
  | l + 1, k, h, a, c => by
    let b := stdOrthonormalBasis ℝ V
    have h' : l + (k + 1) = d := by omega
    -- the statement for `ℓ ∧ a'`
    have h1 : ∀ (ℓ : V →L[ℝ] ℝ) (a' : V [⋀^Fin l]→L[ℝ] F),
        formInner 𝕜 ((oneWedge ℓ a').compContinuousLinearMap L)
          (hodgeStar o' h (c.compContinuousLinearMap L)) =
        (s : 𝕜) * formInner 𝕜 (oneWedge ℓ a') (hodgeStar o h c) := fun ℓ a' => by
      rw [oneWedge_compContinuousLinearMap, formInner_oneWedge_hodgeStar o' h h',
        ← oneWedge_compContinuousLinearMap, formInner_comp_hodgeStar_comp hL l h',
        formInner_oneWedge_hodgeStar o h h', mul_left_comm]
    have h2 : a = ((l + 1 : ℝ)⁻¹) • ∑ i, oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i)) := by
      rw [sum_oneWedge_curryLeft, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have h3 : ∀ a' : V [⋀^Fin (l + 1)]→L[ℝ] F, ((l + 1 : ℝ)⁻¹) • a' = ((l + 1 : 𝕜)⁻¹) • a' := by
      intro a'
      ext w
      simp only [_root_.smul_apply]
      rw [← algebraMap_smul 𝕜 ((l + 1 : ℝ)⁻¹)]
      simp
    have h4 : (∑ i, oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i))).compContinuousLinearMap L =
        ∑ i, (oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i))).compContinuousLinearMap L := by
      ext w
      simp [_root_.sum_apply]
    have h5 : ∀ (c' : 𝕜) (a' : V [⋀^Fin (l + 1)]→L[ℝ] F),
        (c' • a').compContinuousLinearMap L = c' • a'.compContinuousLinearMap L := fun c' a' => rfl
    rw [h2, h3, h5, h4, formInner_smul_left, formInner_smul_left, mul_left_comm]
    congr 1
    have h6 := sum_inner (𝕜 := 𝕜) (E := FormFibre V' F (l + 1)) univ (fun i =>
      (oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i))).compContinuousLinearMap L)
      (hodgeStar o' h (c.compContinuousLinearMap L))
    have h7 := sum_inner (𝕜 := 𝕜) (E := FormFibre V F (l + 1)) univ (fun i =>
      oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i))) (hodgeStar o h c)
    refine h6.trans (Eq.trans ?_ (congrArg ((s : 𝕜) * ·) h7).symm)
    rw [mul_sum]
    exact sum_congr rfl fun i _ => h1 _ _

/-! ### The volume form on a basis -/

section basis

omit [FiniteDimensional ℝ V]

theorem volForm_sq_eq_det (b : OrthonormalBasis (Fin d) ℝ V) (v : Fin d → V) :
    volForm o v ^ 2 = (Matrix.of fun i j => inner ℝ (v i) (v j)).det := by
  have h1 : Matrix.of (fun i j => inner ℝ (v i) (v j)) =
      (b.toBasis.toMatrix v).transpose * b.toBasis.toMatrix v := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← b.sum_inner_mul_inner (v i) (v j)]
    refine sum_congr rfl fun m _ => ?_
    rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply,
      b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.repr_apply_apply,
      real_inner_comm]
  rw [h1, Matrix.det_mul, Matrix.det_transpose, ← sq, ← sq_abs, volForm_apply,
    o.volumeForm_robust' b, sq_abs, Module.Basis.det_apply]

/-- The volume form of the orientation of a basis is positive on the basis. -/
theorem volForm_orientation_pos (v : Module.Basis (Fin d) ℝ V) : 0 < volForm v.orientation v := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [volForm_apply, Module.Basis.orientation_isEmpty, Orientation.volumeForm_zero_pos]
    exact one_pos
  · let b := v.orientation.finOrthonormalBasis hd Fact.out
    have hb : b.toBasis.orientation = v.orientation :=
      v.orientation.finOrthonormalBasis_orientation hd Fact.out
    rw [volForm_apply, v.orientation.volumeForm_robust b hb]
    exact b.toBasis.orientation_eq_iff_det_pos v |>.1 hb

/-- **The volume form on a basis `v`** with the orientation `o` is `√det ⟪vᵢ, vⱼ⟫`. -/
theorem volForm_basis_of_eq [FiniteDimensional ℝ V] (v : Module.Basis (Fin d) ℝ V)
    (hv : v.orientation = o) :
    volForm o v = √(Matrix.of fun i j => inner ℝ (v i) (v j)).det := by
  obtain ⟨b⟩ := nonempty_orthonormalBasis_fin V d
  subst hv
  rw [← volForm_sq_eq_det _ b, Real.sqrt_sq (volForm_orientation_pos v).le]

/-- The volume form on a basis with the other orientation. -/
theorem volForm_basis_of_ne [FiniteDimensional ℝ V] (v : Module.Basis (Fin d) ℝ V)
    (hv : v.orientation ≠ o) :
    volForm o v = -√(Matrix.of fun i j => inner ℝ (v i) (v j)).det := by
  have h1 : v.orientation = -o := by
    rw [(v.orientation_ne_iff_eq_neg o).1 hv.symm, neg_neg]
  rw [← volForm_basis_of_eq (-o) v h1, volForm_neg]
  simp

end basis
