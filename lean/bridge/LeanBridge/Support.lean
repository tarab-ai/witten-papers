/-
Context (true and complete): pure mathematics (the cohomology of the fibres of a Hitchin map as a
module over an exterior algebra, in Lean 4). Nothing here concerns cryptography, code-breaking or
security.

Paper: `papers/hausel-all/hausel-all.tex`, Proposition 6.8 (b) (`p:K`, file `geo1-slices.tex`),
Steps 4 to 6 of the proof.
  * `prop_6_8`      `𝒦` begins in degree `2δ`; the dimensions; the basis of the products `ϑ_S v`
  * `step_6`        `η^n` is injective on `𝒦^{2δ}`
  * `step_6_onto`   `η^n` maps `𝒦^{2δ}` onto `𝒦^{2N}`, `N = δ + n`

The operators of multiplication by classes of degree 1 and the derivations `ι_a` satisfy the
relations of creation and annihilation operators; the rest is `Geomlib.Algebra.FockModule`.

Assumed, as the fields of `Data`: the derivations (Steps 1, 2), the non-degenerate pairing (Step 3),
`𝒦^j = 0` for `j > 2N`, and the dimensions from Poincaré duality on `𝒦` (Step 5). The dimension of
`𝒦^{2δ}` is not used: the theorem is for every dimension, and for dimension 1 it is the statement of
the paper.

Example: `A = 𝒦 = Λ(ℚ²)`, `n = 1`, `δ = 0`, `η = θ¹ θ²`.
-/
import Geomlib.Algebra.FockExterior
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.GradedAlgebra.Basic

open Module

namespace Support

variable {A : Type*} [Ring A] [Algebra ℚ A] (𝒜 : ℕ → Submodule ℚ A) [GradedAlgebra 𝒜] {n δ : ℕ}

/-- What Steps 1 to 3 of the proof give for `A = H^*(W)`, `𝒦` the image of the cohomology with
compact supports, and a basis `κ_a` of `U`: `ι a` is the derivation `ι_{κ_a}`,
`η` the class of Step 3. -/
structure Data (𝒦 : Submodule ℚ A) (ι : Fin (2 * n) → Module.End ℚ A) (η : A) : Prop where
  comm : ∀ i j, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b = (-1 : ℚ) ^ (i * j) • (b * a)
  /-- `H⁰(W) = ℚ`, Lemma 6.4 (d). -/
  connected : 𝒜 0 = 1
  ideal : ∀ a, ∀ x ∈ 𝒦, a * x ∈ 𝒦
  homogeneous : ∀ x ∈ 𝒦, ∀ j, (DirectSum.decompose 𝒜 x j : A) ∈ 𝒦
  /-- Step 2. -/
  degree : ∀ a j, ∀ x ∈ 𝒜 (j + 1), ι a x ∈ 𝒜 j
  degree_zero : ∀ a, ∀ x ∈ 𝒜 0, ι a x = 0
  leibniz : ∀ a j, ∀ x ∈ 𝒜 j, ∀ y, ι a (x * y) = ι a x * y + (-1 : ℚ) ^ j • (x * ι a y)
  anticomm : ∀ a b, ι a * ι b = -(ι b * ι a)
  maps : ∀ a, ∀ x ∈ 𝒦, ι a x ∈ 𝒦
  /-- Step 3: the pairing `E`. -/
  eta : η ∈ 𝒜 2
  nondeg : ∃ F : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ, IsUnit F.det ∧
    ∀ a b, ι a (ι b η) = algebraMap ℚ A (F a b)
  /-- `𝒦^j = 0` for `j > 2N`, and Poincaré duality on `𝒦`, `2N + 2δ = 2 (2δ + n)`. -/
  high : ∀ j, 2 * δ + 2 * n < j → 𝒦 ⊓ 𝒜 j = ⊥
  dual : ∀ j ≤ 4 * δ + 2 * n, Module.finrank ℚ ↥(𝒦 ⊓ 𝒜 j) =
    Module.finrank ℚ ↥(𝒦 ⊓ 𝒜 (4 * δ + 2 * n - j))
  finite : FiniteDimensional ℚ 𝒦

/-! ### The grading of `𝒦` by the integers -/

/-- The part of degree `j` of `𝒦`, for an integer `j`. -/
private def part (𝒦 : Submodule ℚ A) : ℤ → Submodule ℚ 𝒦
  | (i : ℕ) => (𝒜 i).comap 𝒦.subtype
  | Int.negSucc _ => ⊥

omit [GradedAlgebra 𝒜] in
private theorem mem_part {𝒦 : Submodule ℚ A} {i : ℕ} {x : 𝒦} : x ∈ part 𝒜 𝒦 i ↔ (x : A) ∈ 𝒜 i :=
  Iff.rfl

omit [GradedAlgebra 𝒜] in
private theorem part_of_neg {𝒦 : Submodule ℚ A} {j : ℤ} (hj : j < 0) : part 𝒜 𝒦 j = ⊥ := by
  cases j with
  | ofNat i => exact absurd hj (by simp)
  | negSucc i => rfl

private theorem isInternal_part {𝒦 : Submodule ℚ A}
    (h : ∀ x ∈ 𝒦, ∀ j, (DirectSum.decompose 𝒜 x j : A) ∈ 𝒦) :
    DirectSum.IsInternal (part 𝒜 𝒦) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (eq_top_iff.2 ?_)
  · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv h0 j hj => ?_
    cases j with
    | negSucc i => exact hv _ hj
    | ofNat i =>
      have h1 := congrArg (fun x : 𝒦 => (DirectSum.decompose 𝒜 (x : A) i : A)) h0
      dsimp only at h1
      rw [Submodule.coe_sum, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
        Finset.sum_eq_single_of_mem _ hj] at h1
      · refine Subtype.ext ((DirectSum.decompose_of_mem_same 𝒜 (hv _ hj)).symm.trans (h1.trans ?_))
        simp
      · intro k hk hkj
        cases k with
        | negSucc l => rw [show v (Int.negSucc l) = 0 from hv _ hk]; simp
        | ofNat l =>
          exact DirectSum.decompose_of_mem_ne 𝒜 (hv _ hk) fun h2 => hkj (by rw [h2])
  · rintro x -
    have h1 : x = ∑ i ∈ (DirectSum.decompose 𝒜 (x : A)).support,
        (⟨DirectSum.decompose 𝒜 (x : A) i, h x x.2 i⟩ : 𝒦) :=
      Subtype.ext (by
        rw [Submodule.coe_sum]
        exact (DirectSum.sum_support_decompose 𝒜 (x : A)).symm)
    rw [h1]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (i : ℤ) ?_
    exact (DirectSum.decompose 𝒜 (x : A) i).2

omit [GradedAlgebra 𝒜] in
/-- The two descriptions of the part of degree `i`. -/
private def partEquiv (𝒦 : Submodule ℚ A) (i : ℕ) : ↥(𝒦 ⊓ 𝒜 i) ≃ₗ[ℚ] part 𝒜 𝒦 i where
  toFun x := ⟨⟨x, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1, x.1.2, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [GradedAlgebra 𝒜] in
private theorem finrank_part (𝒦 : Submodule ℚ A) (i : ℕ) :
    finrank ℚ (part 𝒜 𝒦 i) = finrank ℚ ↥(𝒦 ⊓ 𝒜 i) :=
  (partEquiv 𝒜 𝒦 i).finrank_eq.symm

/-- `ϑ_{i₁} ⋯ ϑ_{i_j}` for `S = {i₁ < … < i_j}`. -/
def prod (θ : Fin (2 * n) → A) (S : Finset (Fin (2 * n))) : A := ((S.sort (· ≤ ·)).map θ).prod

/-! ### The operators -/

section Operators

variable {𝒜} {𝒦 : Submodule ℚ A} {ι : Fin (2 * n) → Module.End ℚ A} {η : A}
  (h : Data 𝒜 (δ := δ) 𝒦 ι η)
include h

/-- The multiplication by `a` on `𝒦`. -/
private def op (a : A) : End ℚ 𝒦 := (LinearMap.mulLeft ℚ a).restrict (h.ideal a)

/-- The derivation `ι a` on `𝒦`. -/
private def der (a : Fin (2 * n)) : End ℚ 𝒦 := (ι a).restrict (h.maps a)

private theorem op_apply (a : A) (x : 𝒦) : (op h a x : A) = a * x := rfl

private theorem der_apply (a : Fin (2 * n)) (x : 𝒦) : (der h a x : A) = ι a x := rfl

private theorem hasDegree_op {k : ℕ} {a : A} (ha : a ∈ 𝒜 k) :
    LinearMap.HasDegree (part 𝒜 𝒦) (part 𝒜 𝒦) k (op h a) := by
  intro j x hx
  cases j with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast, ← Nat.cast_add, mem_part, op_apply, add_comm]
    exact SetLike.mul_mem_graded ha hx
  | negSucc i =>
    rw [show x = 0 from hx, map_zero]
    exact zero_mem _

private theorem hasDegree_der (a : Fin (2 * n)) :
    LinearMap.HasDegree (part 𝒜 𝒦) (part 𝒜 𝒦) (-1) (der h a) := by
  intro j x hx
  cases j with
  | ofNat i =>
    cases i with
    | zero =>
      rw [show der h a x = 0 from Subtype.ext (h.degree_zero a x hx)]
      exact zero_mem _
    | succ i =>
      rw [show Int.ofNat (i + 1) + -1 = i by simp]
      exact h.degree a i x hx
  | negSucc i =>
    rw [show x = 0 from hx, map_zero]
    exact zero_mem _

/-- The relations of Step 4, for classes `θ b` of degree 1. -/
private theorem relations {θ : Fin (2 * n) → A} {F : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ}
    (hθ : ∀ b, θ b ∈ 𝒜 1) (hF : ∀ a b, ι a (θ b) = algebraMap ℚ A (F a b)) :
    Fock.Relations F (fun b => op h (θ b)) (der h) := by
  have h1 (a b) : op h (θ a) * op h (θ b) = -(op h (θ b) * op h (θ a)) := by
    ext x
    have h2 := h.comm 1 1 _ (hθ a) _ (hθ b)
    rw [mul_one, pow_one, neg_one_smul] at h2
    change θ a * (θ b * x) = -(θ b * (θ a * x))
    rw [← mul_assoc, h2, neg_mul, mul_assoc]
  have h3 (a b) : der h a * der h b = -(der h b * der h a) := by
    ext x
    exact LinearMap.congr_fun (h.anticomm a b) x
  have h4 {T : End ℚ 𝒦} (hT : T = -T) : T = 0 := by
    have h5 : (2 : ℚ) • T = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 hT
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  refine ⟨fun a => h4 (h1 a a), h1, fun a => h4 (h3 a a), h3, fun a b => ?_⟩
  ext x
  change ι a (θ b * x) = F a b • (x : A) - θ b * ι a x
  rw [h.leibniz a 1 _ (hθ b), hF, pow_one, neg_one_smul, ← Algebra.smul_def, sub_eq_add_neg]

/-- `𝒦` begins in degree `2δ` (Step 5). -/
private theorem low {j : ℕ} (hj : j < 2 * δ) : 𝒦 ⊓ 𝒜 j = ⊥ := by
  have := h.finite
  have : FiniteDimensional ℚ ↥(𝒦 ⊓ 𝒜 j) := Submodule.finiteDimensional_of_le inf_le_left
  rw [← Submodule.finrank_eq_zero (R := ℚ), h.dual j (by omega), h.high _ (by omega), finrank_bot]

omit h [GradedAlgebra 𝒜] in
private theorem part_eq_bot {j : ℕ} (hj : 𝒦 ⊓ 𝒜 j = ⊥) : part 𝒜 𝒦 j = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
  exact (Submodule.mem_bot ℚ).1 (hj.le ⟨x.2, hx⟩)

/-- The formula (e:vac) of Step 5. -/
private theorem vac_eq {θ : Fin (2 * n) → A} {F : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ}
    (hθ : ∀ b, θ b ∈ 𝒜 1) (hF : ∀ a b, ι a (θ b) = algebraMap ℚ A (F a b)) (hdet : IsUnit F.det) :
    Fock.vac (der h) = part 𝒜 𝒦 (2 * δ : ℕ) := by
  let := (isInternal_part 𝒜 h.homogeneous).chooseDecomposition
  rw [← Fock.vac_dualOps hdet]
  refine Fock.vac_eq ((relations h hθ hF).dualOps hdet)
    (fun b => by simpa using hasDegree_op h (hθ b)) (fun c => ?_) (fun j hj => ?_) fun j hj => ?_
  · exact LinearMap.HasDegree.sum fun a _ q x hx =>
      Submodule.smul_mem _ _ (hasDegree_der h a q x hx)
  · rcases lt_or_ge j 0 with h0 | h0
    · exact part_of_neg 𝒜 h0
    · lift j to ℕ using h0
      exact part_eq_bot (low h (by omega))
  · rw [Fintype.card_fin] at hj
    lift j to ℕ using by omega
    exact part_eq_bot (h.high j (by omega))

private theorem coe_setProd (θ : Fin (2 * n) → A) (S : Finset (Fin (2 * n))) (x : 𝒦) :
    (Fock.setProd (fun b => op h (θ b)) S x : A) = prod θ S * x := by
  rw [Fock.setProd, prod]
  induction S.sort (· ≤ ·) with
  | nil => simp
  | cons a l ih =>
    rw [Fock.listProd_cons, mul_apply_eq_comp, op_apply, ih, List.map_cons, List.prod_cons,
      mul_assoc]

end Operators

/-! ### The theorems -/

/-- Proposition 6.8 (b): `𝒦` begins in degree `2δ`; if `det (ι_a ϑ_b) ≠ 0`, the products `ϑ_S`,
applied to a basis of `𝒦^{2δ}`, are a basis of `𝒦`. For `dim 𝒦^{2δ} = 1` this is the statement of
the paper. -/
theorem prop_6_8 {𝒦 : Submodule ℚ A} {ι : Fin (2 * n) → Module.End ℚ A} {η : A}
    (h : Data 𝒜 (δ := δ) 𝒦 ι η) :
    (∀ j < 2 * δ, 𝒦 ⊓ 𝒜 j = ⊥) ∧
    (∀ i, Module.finrank ℚ ↥(𝒦 ⊓ 𝒜 (2 * δ + i)) =
      (2 * n).choose i * Module.finrank ℚ ↥(𝒦 ⊓ 𝒜 (2 * δ))) ∧
    ∀ (θ : Fin (2 * n) → A) (F : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ), (∀ b, θ b ∈ 𝒜 1) →
      (∀ a b, ι a (θ b) = algebraMap ℚ A (F a b)) → F.det ≠ 0 →
      ∀ {R : Type*} (v : Module.Basis R ℚ ↥(𝒦 ⊓ 𝒜 (2 * δ))),
        LinearIndependent ℚ (fun p : Finset (Fin (2 * n)) × R => prod θ p.1 * (v p.2 : A)) ∧
        Submodule.span ℚ (Set.range fun p : Finset (Fin (2 * n)) × R =>
          prod θ p.1 * (v p.2 : A)) = 𝒦 := by
  have := h.finite
  let := (isInternal_part 𝒜 h.homogeneous).chooseDecomposition
  refine ⟨fun j hj => low h hj, fun i => ?_, fun θ F hθ hF hdet R v => ?_⟩
  · obtain ⟨E, hE, hη⟩ := h.nondeg
    have hθ (b) : ι b η ∈ 𝒜 1 := h.degree b 1 η h.eta
    have h1 := Fock.finrank_eq_choose_mul ((relations h hθ hη).dualOps hE)
      (fun b => by simpa using hasDegree_op h (hθ b)) ((Fock.vac_dualOps hE).trans
        (vac_eq h hθ hη hE)) i
    rwa [← Nat.cast_add, finrank_part, finrank_part, Fintype.card_fin] at h1
  · have hF' : IsUnit F.det := isUnit_iff_ne_zero.2 hdet
    have hvac := vac_eq h hθ hF hF'
    have H := (relations h hθ hF).dualOps hF'
    let u : ↥(𝒦 ⊓ 𝒜 (2 * δ)) ≃ₗ[ℚ] Fock.vac (Fock.dualOps F (der h)) :=
      (partEquiv 𝒜 𝒦 (2 * δ)).trans
        (LinearEquiv.ofEq _ _ ((Fock.vac_dualOps hF').trans hvac).symm)
    let b : Basis (Finset (Fin (2 * n)) × R) ℚ 𝒦 :=
      ((Pi.basis fun _ : Finset (Fin (2 * n)) => v.map u).map (Fock.fockEquiv H)).reindex
        (Equiv.sigmaEquivProd _ _)
    have hb (p : Finset (Fin (2 * n)) × R) : (b p : A) = prod θ p.1 * (v p.2 : A) := by
      rw [show b p = Fock.fockEquiv H (Pi.single p.1 (u (v p.2))) by simp [b, Pi.basis_apply]]
      exact (congrArg Subtype.val (Fock.sumMap_single _ p.1 (u (v p.2)))).trans
        (coe_setProd h θ p.1 _)
    have hb' : (fun p : Finset (Fin (2 * n)) × R => prod θ p.1 * (v p.2 : A)) =
        𝒦.subtype ∘ b := funext fun p => (hb p).symm
    rw [hb']
    refine ⟨b.linearIndependent.map' _ (Submodule.ker_subtype 𝒦), ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Step 6: `η^n` maps `𝒦^{2δ}` isomorphically to `𝒦^{2N}`; so the form (e:form) has the rank
`dim 𝒦^{2δ}`. -/
theorem step_6 {𝒦 : Submodule ℚ A} {ι : Fin (2 * n) → Module.End ℚ A} {η : A}
    (h : Data 𝒜 (δ := δ) 𝒦 ι η) : ∀ x ∈ 𝒦 ⊓ 𝒜 (2 * δ), η ^ n * x = 0 → x = 0 := by
  rintro x ⟨hx, hx'⟩ h0
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨E, hE, hη⟩ := h.nondeg
  let := (isInternal_part 𝒜 h.homogeneous).chooseDecomposition
  have hθ (b) : ι b η ∈ 𝒜 1 := h.degree b 1 η h.eta
  have H := relations h hθ hη
  have hvac := vac_eq h hθ hη hE
  have hEt : E.transpose = -E := by
    ext a b
    refine (algebraMap ℚ A).injective ?_
    rw [Matrix.transpose_apply, Matrix.neg_apply, map_neg, ← hη, ← hη]
    exact LinearMap.congr_fun (h.anticomm b a) η
  have hquad : op h η = Fock.quad E (fun b => op h (ι b η)) := by
    refine Fock.eq_quad H hE hEt (fun b => by simpa using hasDegree_op h (hθ b)) hvac
      (fun v hv => hasDegree_op h h.eta _ v hv) (fun a => ?_) fun c => ?_
    · ext y
      have h2 := h.comm 2 1 _ h.eta _ (hθ a)
      rw [mul_one, neg_one_sq, one_smul] at h2
      change η * (ι a η * y) = ι a η * (η * y)
      rw [← mul_assoc, h2, mul_assoc]
    · ext y
      change ι c (η * y) = η * ι c y + ι c η * y
      rw [h.leibniz c 2 _ h.eta, neg_one_sq, one_smul, add_comm]
  have hpow (k : ℕ) (y : 𝒦) : ((op h η ^ k) y : A) = η ^ k * y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, op_apply, ih, pow_succ', mul_assoc]
  refine congrArg Subtype.val (Fock.eq_zero_of_quad_pow_apply H hE hEt (Fintype.card_fin _)
    (v := ⟨x, hx⟩) (hvac.ge hx') ?_)
  rw [← hquad]
  exact Subtype.ext ((hpow n _).trans h0)

/-- Step 6: `η^n` maps `𝒦^{2δ}` onto `𝒦^{2N}`, `2N = 2δ + 2n`. -/
theorem step_6_onto {𝒦 : Submodule ℚ A} {ι : Fin (2 * n) → Module.End ℚ A} {η : A}
    (h : Data 𝒜 (δ := δ) 𝒦 ι η) :
    ∀ y ∈ 𝒦 ⊓ 𝒜 (2 * δ + 2 * n), ∃ x ∈ 𝒦 ⊓ 𝒜 (2 * δ), η ^ n * x = y := by
  have := h.finite
  have (j : ℕ) : FiniteDimensional ℚ ↥(𝒦 ⊓ 𝒜 j) := Submodule.finiteDimensional_of_le inf_le_left
  have hη : η ^ n ∈ 𝒜 (2 * n) := by
    simpa [mul_comm] using SetLike.pow_mem_graded n h.eta
  let f : ↥(𝒦 ⊓ 𝒜 (2 * δ)) →ₗ[ℚ] ↥(𝒦 ⊓ 𝒜 (2 * δ + 2 * n)) :=
    (LinearMap.mulLeft ℚ (η ^ n)).restrict fun x hx =>
      ⟨h.ideal _ x hx.1, add_comm (2 * n) (2 * δ) ▸ SetLike.mul_mem_graded hη hx.2⟩
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx =>
    Subtype.ext (step_6 𝒜 h x x.2 (congrArg Subtype.val hx))
  have h1 := (prop_6_8.{_, 0} 𝒜 h).2.1 (2 * n)
  rw [Nat.choose_self, one_mul] at h1
  intro y hy
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1.symm).1 hf ⟨y, hy⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

/-! ### The example -/

namespace Example

section Exterior

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The contraction with a linear form. -/
private abbrev contr (d : Dual ℚ V) : End ℚ (ExteriorAlgebra ℚ V) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ V)) d

private theorem contr_ι_mul (d : Dual ℚ V) (m : V) (x : ExteriorAlgebra ℚ V) :
    contr d (ExteriorAlgebra.ι ℚ m * x) = d m • x - ExteriorAlgebra.ι ℚ m * contr d x :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

private theorem ι_mul_comm (m : V) {j : ℕ} {y : ExteriorAlgebra ℚ V} (hy : y ∈ ⋀[ℚ]^j V) :
    ExteriorAlgebra.ι ℚ m * y = (-1 : ℚ) ^ j • (y * ExteriorAlgebra.ι ℚ m) := by
  change y ∈ LinearMap.range (ExteriorAlgebra.ι ℚ (M := V)) ^ j at hy
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [pow_zero, one_smul, Algebra.commutes]
  | add x y i _ _ hx hy => rw [mul_add, hx, hy, add_mul, smul_add]
  | mem_mul m' hm i x hx ih =>
    obtain ⟨m', rfl⟩ := hm
    have h : ExteriorAlgebra.ι ℚ m * ExteriorAlgebra.ι ℚ m' =
        -(ExteriorAlgebra.ι ℚ m' * ExteriorAlgebra.ι ℚ m) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m m')
    rw [← mul_assoc, h, neg_mul, mul_assoc, ih, mul_smul_comm, mul_assoc, pow_succ, mul_neg_one,
      neg_smul]

private theorem mul_comm_graded {i j : ℕ} {x y : ExteriorAlgebra ℚ V} (hx : x ∈ ⋀[ℚ]^i V)
    (hy : y ∈ ⋀[ℚ]^j V) : x * y = (-1 : ℚ) ^ (i * j) • (y * x) := by
  change x ∈ LinearMap.range (ExteriorAlgebra.ι ℚ (M := V)) ^ i at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [zero_mul, pow_zero, one_smul, Algebra.commutes]
  | add x x' i _ _ hx hx' => rw [add_mul, hx, hx', mul_add, smul_add]
  | mem_mul m hm i x hx ih =>
    obtain ⟨m, rfl⟩ := hm
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, ι_mul_comm m hy, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_add, Nat.succ_mul]

private theorem contr_mul (d : Dual ℚ V) {j : ℕ} {x : ExteriorAlgebra ℚ V} (hx : x ∈ ⋀[ℚ]^j V)
    (y : ExteriorAlgebra ℚ V) :
    contr d (x * y) = contr d x * y + (-1 : ℚ) ^ j • (x * contr d y) := by
  change x ∈ LinearMap.range (ExteriorAlgebra.ι ℚ (M := V)) ^ j at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [← Algebra.smul_def, map_smul, CliffordAlgebra.contractLeft_algebraMap, zero_mul, zero_add,
      pow_zero, one_smul, Algebra.smul_def]
  | add x x' i _ _ hx hx' =>
    rw [add_mul, map_add, hx, hx', map_add, add_mul, add_mul, smul_add]
    abel
  | mem_mul m hm i x hx ih =>
    obtain ⟨m, rfl⟩ := hm
    rw [mul_assoc, contr_ι_mul, ih, contr_ι_mul, sub_mul, smul_mul_assoc, mul_add, mul_smul_comm,
      pow_succ, mul_neg_one, neg_smul, mul_assoc, mul_assoc]
    abel

end Exterior

/-- The basis vectors of `ℚ²` in the exterior algebra. -/
private noncomputable def m (a : Fin 2) : ExteriorAlgebra ℚ (Fin 2 → ℚ) :=
  ExteriorAlgebra.ι ℚ (Pi.single a 1)

private theorem contr_m (a b : Fin 2) : contr (LinearMap.proj a : Dual ℚ (Fin 2 → ℚ)) (m b) =
    algebraMap ℚ _ (if a = b then 1 else 0) := by
  rw [m, contr, CliffordAlgebra.contractLeft_ι]
  simp [Pi.single_apply]

/-- The hypotheses are satisfied by `A = 𝒦 = Λ(ℚ²)`, `n = 1`, `δ = 0`, with the contractions and
`η = m 0 * m 1`. -/
private theorem data : Data (fun i : ℕ => ⋀[ℚ]^i (Fin 2 → ℚ)) (n := 1) (δ := 0) ⊤
    (fun a : Fin 2 => contr (LinearMap.proj a)) (m 0 * m 1) where
  comm i j a ha b hb := mul_comm_graded ha hb
  connected := pow_zero _
  ideal _ _ _ := trivial
  homogeneous _ _ _ := trivial
  degree a j x hx := by
    have h := Fock.hasDegree_contractLeft (LinearMap.proj a : Dual ℚ (Fin 2 → ℚ)) (j + 1 : ℕ) x hx
    rwa [Nat.cast_add_one, add_neg_cancel_right] at h
  degree_zero a x hx := by
    have h : x ∈ (1 : Submodule ℚ (ExteriorAlgebra ℚ (Fin 2 → ℚ))) :=
      (pow_zero (LinearMap.range (ExteriorAlgebra.ι ℚ (M := Fin 2 → ℚ)))).le hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 h
    exact CliffordAlgebra.contractLeft_algebraMap (Q := (0 : QuadraticForm ℚ (Fin 2 → ℚ))) _ _
  leibniz a j x hx y := contr_mul _ hx y
  anticomm _ _ := LinearMap.ext fun x => CliffordAlgebra.contractLeft_comm _ _ x
  maps _ _ _ := trivial
  eta := by
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι ℚ (M := Fin 2 → ℚ)) ^ 2
    rw [sq]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  nondeg := by
    refine ⟨(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ), by simp, fun a b => ?_⟩
    have h (b : Fin 2) : contr (LinearMap.proj b : Dual ℚ (Fin 2 → ℚ)) (m 0 * m 1) =
        (if b = 0 then (1 : ℚ) else 0) • m 1 - (if b = 1 then (1 : ℚ) else 0) • m 0 := by
      rw [m, contr_ι_mul, ← m, contr_m, ← Algebra.commutes, ← Algebra.smul_def]
      simp [Pi.single_apply]
    change contr (LinearMap.proj a : Dual ℚ (Fin 2 → ℚ))
      (contr (LinearMap.proj b : Dual ℚ (Fin 2 → ℚ)) (m 0 * m 1)) = _
    rw [h, map_sub, map_smul, map_smul, contr_m, contr_m]
    revert a b
    change ∀ a b : Fin 2, _
    intro a b
    fin_cases a <;> fin_cases b <;> simp
  high j hj := by
    rw [top_inf_eq, ← Submodule.finrank_eq_zero (R := ℚ), exteriorPower.finrank_eq,
      finrank_fin_fun, Nat.choose_eq_zero_of_lt (by simpa using hj)]
  dual j hj := by
    rw [top_inf_eq, top_inf_eq, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
      finrank_fin_fun]
    exact (Nat.choose_symm (by simpa using hj)).symm
  finite := by
    have := Module.Finite.equiv (Fock.scalarsEquiv (Pi.basisFun ℚ (Fin 2)))
    have := Module.Finite.equiv
      (Fock.fockEquiv (Fock.relations_exteriorAlgebra (Pi.basisFun ℚ (Fin 2))))
    infer_instance

/-- In the example the parts of degree 0, 1, 2 have the dimensions 1, 2, 1. -/
example (i : ℕ) : finrank ℚ ↥(⊤ ⊓ ⋀[ℚ]^(0 + i) (Fin 2 → ℚ)) =
    Nat.choose 2 i * finrank ℚ ↥(⊤ ⊓ ⋀[ℚ]^0 (Fin 2 → ℚ)) :=
  (prop_6_8.{_, 0} _ data).2.1 i

end Example

end Support
