/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.FormInner
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# The inner product of alternating maps: comparison and examples

## Main statements

* `formInner_eq_sum_orderEmbedding`: the inner product as a sum over increasing tuples, without a
  factor.
* `formInner_eq_inner_exteriorPower`: agreement with the inner product of Mathlib's exterior power
  `⋀[ℝ]^n V`.
* `formNorm_of_eq_volumeForm`: the volume form has norm `1`.
* Examples in the plane: `|dx ∧ dy| = 1` and `|2 dx + dy|² = 5`.
-/

open Finset
open ContinuousAlternatingMap (oneWedge)
open scoped Nat

section permutations

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

/-- A sum over all tuples of a function that vanishes on tuples with a repetition and does not
change under permutations is `n!` times the sum over increasing tuples. -/
theorem sum_tuple_eq_factorial_smul_sum_orderEmbedding {G : Type*} [AddCommMonoid G]
    (f : (Fin n → ι) → G) (h0 : ∀ i, ¬Function.Injective i → f i = 0)
    (hσ : ∀ i (σ : Equiv.Perm (Fin n)), f (i ∘ σ) = f i) :
    ∑ i, f i = n ! • ∑ i : Fin n ↪o ι, f i := by
  classical
  have h1 : ∑ p : (Fin n ↪o ι) × Equiv.Perm (Fin n), f (p.1 ∘ p.2) = ∑ i, f i := by
    refine Finset.sum_of_injOn (fun p => p.1 ∘ p.2) ?_ (fun _ _ => mem_coe.2 (mem_univ _)) ?_
      fun _ _ => rfl
    · rintro ⟨g, σ⟩ - ⟨g', σ'⟩ - h
      simp only at h
      have h2 : (g : Fin n → ι) = g' := by
        refine (g.strictMono.range_inj_of_wellFoundedLT g'.strictMono).1 ?_
        rw [← σ.surjective.range_comp g, h, σ'.surjective.range_comp g']
      have h3 : g = g' := DFunLike.coe_injective h2
      subst h3
      exact Prod.ext rfl (Equiv.ext fun k => g.injective (congrFun h k))
    · intro i _ hi
      refine h0 i fun hinj => hi ?_
      have hs : StrictMono (i ∘ Tuple.sort i) :=
        (Tuple.monotone_sort i).strictMono_of_injective (hinj.comp (Tuple.sort i).injective)
      refine ⟨(OrderEmbedding.ofStrictMono _ hs, (Tuple.sort i)⁻¹), by simp, ?_⟩
      funext k
      simp
  rw [← h1, Fintype.sum_prod_type]
  simp only [hσ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_sum]

end permutations

variable {𝕜 : Type*} [RCLike 𝕜] {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {n : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The inner product as a sum over increasing tuples** `i₁ < … < iₙ`. -/
theorem formInner_eq_sum_orderEmbedding (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 α β = ∑ i : Fin n ↪o ι, inner 𝕜 (α (b ∘ i)) (β (b ∘ i)) := by
  rw [formInner_eq b, sum_tuple_eq_factorial_smul_sum_orderEmbedding
    fun i : Fin n → ι => inner 𝕜 (α (b ∘ i)) (β (b ∘ i)), nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast n.factorial_ne_zero)]
  · intro i hi
    have h1 : α (b ∘ i) = 0 := by
      simp only [Function.Injective, not_forall] at hi
      obtain ⟨j, k, hjk, hne⟩ := hi
      exact α.map_eq_zero_of_eq _ (congrArg b hjk) hne
    rw [h1, inner_zero_left]
  · intro i σ
    have h1 : ∀ γ : V [⋀^Fin n]→L[ℝ] F, γ (b ∘ i ∘ σ) = Equiv.Perm.sign σ • γ (b ∘ i) :=
      fun γ => γ.toAlternatingMap.map_perm (b ∘ i) σ
    rw [h1, h1]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Agreement with Mathlib's exterior power.** Real alternating maps are the linear forms on
`⋀[ℝ]^n V`, and these are the products with elements `ξ` of `⋀[ℝ]^n V`. The inner product of the
alternating maps is the inner product of the elements. -/
theorem formInner_eq_inner_exteriorPower {α β : V [⋀^Fin n]→L[ℝ] ℝ} {ξ η : ⋀[ℝ]^n V}
    (hα : ∀ v, α v = inner ℝ ξ (exteriorPower.ιMulti ℝ n v))
    (hβ : ∀ v, β v = inner ℝ η (exteriorPower.ιMulti ℝ n v)) :
    formInner ℝ α β = inner ℝ ξ η := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : ∀ s, b.exteriorPower n s =
      exteriorPower.ιMulti ℝ n (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := fun s => by
    rw [← OrthonormalBasis.coe_toBasis (b.exteriorPower n), b.toBasis_exteriorPower,
      exteriorPower.basis_apply, b.coe_toBasis]
    rfl
  rw [formInner_eq_sum_orderEmbedding b, ← (b.exteriorPower n).sum_inner_mul_inner ξ η,
    ← Set.powersetCard.ofFinEmbEquiv.symm.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  rw [hα, hβ, h1, real_inner_comm _ η]
  simp [mul_comm]

/-- **The volume form of an oriented Euclidean space has norm `1`.** -/
theorem formNorm_of_eq_volumeForm [Fact (Module.finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))
    {α : V [⋀^Fin n]→L[ℝ] ℝ} (hα : ∀ v, α v = o.volumeForm v) : formNorm α = 1 := by
  let b : OrthonormalBasis (Fin n) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out : Module.finrank ℝ V = n))
  have hsub : Subsingleton (Fin n ↪o Fin n) := by
    refine ⟨fun g g' => DFunLike.coe_injective ?_⟩
    refine (g.strictMono.range_inj_of_wellFoundedLT g'.strictMono).1 ?_
    rw [(Finite.injective_iff_surjective.1 g.injective).range_eq,
      (Finite.injective_iff_surjective.1 g'.injective).range_eq]
  have h1 : formNorm α ^ 2 = 1 := by
    have h2 := formInner_self (𝕜 := ℝ) α
    rw [formInner_eq_sum_orderEmbedding b, Fintype.sum_subsingleton _ (RelEmbedding.refl _)] at h2
    have h3 : α (b ∘ (RelEmbedding.refl (· ≤ ·) : Fin n ↪o Fin n)) ^ 2 = 1 := by
      rw [hα, ← sq_abs, o.volumeForm_robust' b]
      have h4 : b.toBasis.det (b ∘ (RelEmbedding.refl (· ≤ ·) : Fin n ↪o Fin n)) = 1 := by
        have h5 := b.toBasis.det_self
        rwa [b.coe_toBasis] at h5
      rw [h4]
      simp
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, h3] at h2
    exact_mod_cast h2.symm
  exact (pow_eq_one_iff_of_nonneg (formNorm_nonneg α) two_ne_zero).1 h1

section examples

/-- The form `dxᵢ` of degree 1 on the plane. -/
private noncomputable def dx (i : Fin 2) : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj i)

/-- `|2 dx + dy|² = 5`. -/
example : formNorm ((2 : ℝ) • dx 0 + dx 1) ^ 2 = 5 := by
  rw [formNorm_sq_eq ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [dx, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  norm_num

/-- `(dx ∧ dy)(u, w) = u₀ w₁ - u₁ w₀`, and `|dx ∧ dy| = 1`. -/
example : formNorm (oneWedge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (dx 1)) = 1 := by
  set α := oneWedge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (dx 1)
  have h1 : ∀ v, α v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := fun v => by
    simp [α, dx, ContinuousAlternatingMap.oneWedge_apply, Fin.sum_univ_two, Fin.removeNth,
      Fin.succAbove, sub_eq_add_neg]
  have h2 : formNorm α ^ 2 = 1 := by
    rw [formNorm_sq_eq ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp only [h1]
    simp [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (formNorm_nonneg α) two_ne_zero).1 h2

end examples
