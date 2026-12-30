/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamExamples
import Geomlib.Hodge.DeRhamProduct
import Geomlib.Hodge.PoincareDualityExamples
import Geomlib.Hodge.ProductWedge
import Geomlib.Hodge.RiemannSurfaceExamples

/-!
# Products of circles

* The torus `S¹ × S¹`: Künneth's formula gives the Betti numbers `1, 2, 1`. The dimension of `H¹` is
  known from the theory of Riemann surfaces (`HodgeExamples.finrank_deRham_torus_one`, `2 g` with
  `g = 1`), and the dimension of `H²` from Poincaré duality
  (`HodgeExamples.finrank_deRham_torus_two`). The values agree.
* `HodgeExamples.finrank_deRham_threeTorus`: the Betti numbers `1, 3, 3, 1` of `S¹ × (S¹ × S¹)`.
* `H¹(S¹ × S¹; ℂ)` has the dimension 4 over `ℝ`.
* `HodgeExamples.isProdMetric_torus`: the metric that the torus has as a submanifold of `ℂ × ℂ` is
  the product metric.
* `HodgeExamples.norm_mfderiv_torus`: tangent vectors of length 3 and 4 of the two circles give a
  tangent vector of length 5 of the torus.
* `HodgeExamples.exists_primitive_torus`: if every exact form `v` of degree 1 on the circle has a
  primitive of norm at most `a ‖v‖`, then the same is true, with the same constant, for the exact
  forms of all degrees on the torus, with values in any Hilbert space `F`. Such a constant exists.
  The harmonic forms with values in `F` have infinite dimension if `F` has infinite dimension
  (`HodgeExamples.not_finiteDimensional_harmonic_circle`).
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology
open MetricExamples LpForm

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "vol₁" => riemannianVolume (𝓡 1) Circle

namespace HodgeExamples

/-! ### Betti numbers -/

theorem finrank_deRham_circle_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ n ℝ) = 0 := by
  have : Subsingleton (DeRhamCohomology (𝓡 1) Circle ℝ n ℝ) :=
    DeRhamCohomologyOn.subsingleton_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; lia)
      isOpen_univ
  exact finrank_zero_of_subsingleton

theorem finrank_deRham_torus_zero :
    finrank ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 0 ℝ) = 1 := by
  rw [DeRhamCohomology.finrank_prod, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    finrank_deRham_circle_zero, mul_one]

/-- **Two proofs that `b₁(S¹ × S¹) = 2`**: the sum in Künneth's formula is `1 * 1 + 1 * 1`, and the
left side is known from the theory of Riemann surfaces. -/
example : ∑ x ∈ Finset.antidiagonal 1, finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.1 ℝ) *
      finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.2 ℝ) = 1 * 1 + 1 * 1 ∧
    ∑ x ∈ Finset.antidiagonal 1, finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.1 ℝ) *
      finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.2 ℝ) = 2 := by
  constructor
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, finrank_deRham_circle_zero, finrank_deRham_circle_one]
  · rw [← DeRhamCohomology.finrank_prod, finrank_deRham_torus_one]

/-- **Two proofs that `b₂(S¹ × S¹) = 1`**: by Künneth's formula and by Poincaré duality. -/
example : ∑ x ∈ Finset.antidiagonal 2, finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.1 ℝ) *
      finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.2 ℝ) = 1 * 0 + 1 * 1 + 0 * 1 ∧
    ∑ x ∈ Finset.antidiagonal 2, finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.1 ℝ) *
      finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℝ x.2 ℝ) = 1 := by
  constructor
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, finrank_deRham_circle_zero,
      finrank_deRham_circle_one, finrank_deRham_circle_of_two_le le_rfl]
  · rw [← DeRhamCohomology.finrank_prod, finrank_deRham_torus_two]

/-- **The Betti numbers of the torus of dimension 3** are `1, 3, 3, 1`. -/
theorem finrank_deRham_threeTorus :
    (fun n : Fin 4 => finrank ℝ
      (DeRhamCohomology ((𝓡 1).prod 𝓣) (Circle × Circle × Circle) ℝ n ℝ)) = ![1, 3, 3, 1] := by
  have h3 : finrank ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 3 ℝ) = 0 := by
    have : Subsingleton (DeRhamCohomology 𝓣 (Circle × Circle) ℝ 3 ℝ) :=
      DeRhamCohomologyOn.subsingleton_of_finrank_lt (by simp) isOpen_univ
    exact finrank_zero_of_subsingleton
  funext n
  fin_cases n <;> simp [DeRhamCohomology.finrank_prod (𝓡 1) Circle 𝓣 (Circle × Circle),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    finrank_deRham_circle_zero, finrank_deRham_circle_one, finrank_deRham_circle_of_two_le,
    finrank_deRham_torus_zero, finrank_deRham_torus_one, finrank_deRham_torus_two, h3]

/-- `H¹(S¹; ℂ)` has dimension 2 over `ℝ`: real and imaginary part. -/
theorem finrank_real_deRham_circle_one_complex :
    finrank ℝ (DeRhamCohomology (𝓡 1) Circle ℂ 1 ℝ) = 2 := by
  have : FiniteDimensional ℝ (DeRhamCohomology (𝓡 1) Circle ℝ 1 ℝ) :=
    .of_finrank_pos (by rw [finrank_deRham_circle_one]; exact one_pos)
  rw [(DeRhamCohomologyOn.complexEquiv (𝓡 1) 1 isOpen_univ).finrank_eq, finrank_prod,
    finrank_deRham_circle_one]

/-- The real dimension of `H¹(S¹ × S¹; ℂ)` is `1 * 2 + 1 * 2 = 4`. -/
example : finrank ℝ (DeRhamCohomology 𝓣 (Circle × Circle) ℂ 1 ℝ) = 4 := by
  rw [DeRhamCohomology.finrank_prod, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, finrank_deRham_circle_zero,
    finrank_deRham_circle_one, DeRhamCohomology.finrank_zero, Complex.finrank_real_complex,
    finrank_real_deRham_circle_one_complex]

/-! ### The metric and the constant for the primitives -/

/-- **The metric of the flat torus in `ℂ × ℂ` is the product of the metrics of the circles in
`ℂ`.** -/
theorem isProdMetric_torus : IsProdMetric (𝓡 1) Circle (𝓡 1) Circle := by
  intro y x b b' a a'
  let D (z : Circle × Circle) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] WithLp 2 (ℂ × ℂ) :=
    mfderiv 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z
  let D₁ (z : Circle) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z
  have h1 (z : Circle × Circle) (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
      D z v = WithLp.toLp 2 (D₁ z.1 v.1, D₁ z.2 v.2) := by
    have hT := (contMDiff_torusMap z).mdifferentiableAt (by simp)
    have hc (x : Circle) : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x :=
      (contMDiff_coe_circle x).mdifferentiableAt (by simp)
    let L : WithLp 2 (ℂ × ℂ) →L[ℝ] ℂ × ℂ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ
    let p₁ : WithLp 2 (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ ∘L L
    let p₂ : WithLp 2 (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ ∘L L
    have h2 : HasMFDerivAt 𝓣 𝓘(ℝ, ℂ) (p₁ ∘ torusMap) z _ :=
      p₁.hasMFDerivAt.comp z hT.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓣 𝓘(ℝ, ℂ) (p₂ ∘ torusMap) z _ :=
      p₂.hasMFDerivAt.comp z hT.hasMFDerivAt
    have e1 := hasMFDerivAt_unique h2 ((hc z.1).hasMFDerivAt.comp z (hasMFDerivAt_fst z))
    have e2 := hasMFDerivAt_unique h3 ((hc z.2).hasMFDerivAt.comp z (hasMFDerivAt_snd z))
    exact WithLp.ofLp_injective 2 (Prod.ext (DFunLike.congr_fun e1 v) (DFunLike.congr_fun e2 v))
  change inner ℝ (D (y, x) (b, a)) (D (y, x) (b', a')) =
    inner ℝ (D₁ y b) (D₁ y b') + inner ℝ (D₁ x a) (D₁ x a')
  rw [h1, h1, WithLp.prod_inner_apply]

/-- **`3² + 4² = 5²`**: the two circles through a point of the torus are orthogonal, and the
derivatives of the inclusions are isometries. -/
theorem norm_mfderiv_torus {y x : Circle} {b : TangentSpace (𝓡 1) y} {a : TangentSpace (𝓡 1) x}
    (hb : ‖b‖ = 3) (ha : ‖a‖ = 4) :
    ‖mfderiv (𝓡 1) 𝓣 (fun y' : Circle => (y', x)) y b +
      mfderiv (𝓡 1) 𝓣 (fun x' : Circle => (y, x')) x a‖ = 5 := by
  obtain ⟨h1, h2, h3⟩ := isProdMetric_iff_mfderiv.1 isProdMetric_torus y x
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 ((norm_add_sq_real _ _).trans ?_)
  rw [h1, h2, h3, hb, ha]
  norm_num

theorem isLocallyHaarOn_circle : IsLocallyHaarOn (𝓡 1) univ vol₁ :=
  isLocallyHaarOn_riemannianVolume

/-- On the circle there is a constant `a` such that every exact form `v` in `L²` has a primitive `w`
in `L²` with `‖w‖ ≤ a ‖v‖`. -/
theorem exists_primitive_circle : ∃ a : ℝ, 0 ≤ a ∧
    ∀ (u : LpForm (𝓡 1) ℝ 0 2 vol₁) (v : LpForm (𝓡 1) ℝ 1 2 vol₁),
      MHasWeakExtDeriv (𝓡 1) univ u v →
        ∃ w : LpForm (𝓡 1) ℝ 0 2 vol₁, MHasWeakExtDeriv (𝓡 1) univ w v ∧ ‖w‖ ≤ a * ‖v‖ :=
  exists_primitive_of_isClosed_l2Exact (𝕜 := ℝ) isLocallyHaarOn_circle
    (isClosed_l2Exact isLocallyHaarOn_circle 1)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The constant for the real functions on the circle is also a constant for the torus**, in every
degree and for the forms with values in any Hilbert space. -/
theorem exists_primitive_torus {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ (u : LpForm (𝓡 1) ℝ 0 2 vol₁) (v : LpForm (𝓡 1) ℝ 1 2 vol₁),
      MHasWeakExtDeriv (𝓡 1) univ u v →
        ∃ w : LpForm (𝓡 1) ℝ 0 2 vol₁, MHasWeakExtDeriv (𝓡 1) univ w v ∧ ‖w‖ ≤ a * ‖v‖)
    {n : ℕ} {u : LpForm 𝓣 F n 2 (riemannianVolume 𝓣 (Circle × Circle))}
    {v : LpForm 𝓣 F (n + 1) 2 (riemannianVolume 𝓣 (Circle × Circle))}
    (huv : MHasWeakExtDeriv 𝓣 univ u v) :
    ∃ w : LpForm 𝓣 F n 2 (riemannianVolume 𝓣 (Circle × Circle)),
      MHasWeakExtDeriv 𝓣 univ w v ∧ ‖w‖ ≤ a * ‖v‖ := by
  have h1 : ∀ p (u : LpForm (𝓡 1) ℝ p 2 vol₁) (v : LpForm (𝓡 1) ℝ (p + 1) 2 vol₁),
      MHasWeakExtDeriv (𝓡 1) univ u v →
        ∃ w : LpForm (𝓡 1) ℝ p 2 vol₁, MHasWeakExtDeriv (𝓡 1) univ w v ∧ ‖w‖ ≤ a * ‖v‖
    | 0, u, v, huv => h u v huv
    | p + 1, u, v, huv => by
      have h : v = 0 := LpForm.ext (LpForm.coeFn_zero.mono fun x hx =>
        (ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := EuclideanSpace ℝ (Fin 1))
          (by rw [finrank_euclideanSpace_fin]; lia) (v x)).trans hx.symm)
      subst h
      refine ⟨0, ?_, by simp⟩
      exact (MHasWeakExtDeriv.zero isOpen_univ).congr_ae isLocallyHaarOn_circle subset_rfl
        (LpForm.coeFn_zero.mono fun x hx _ => hx.symm)
        (LpForm.coeFn_zero.mono fun x hx _ => hx.symm)
  have h2 := isProdMetric_torus.riemannianVolume_prod
  revert u v
  rw [h2]
  intro u v huv
  rw [← univ_prod_univ] at huv ⊢
  have h3 := exists_primitive_prod_le_max (𝕜 := ℝ) isProdMetric_torus isLocallyHaarOn_circle
    isLocallyHaarOn_circle ha ha
    (fun p _ _ huv => exists_primitive_hilbert isLocallyHaarOn_circle ha (h1 p) huv) h1 huv
  rwa [max_self] at h3

/-- If `F` has infinite dimension, then the space of the harmonic functions on the circle with
values in `F`, the constant functions, has infinite dimension. -/
theorem not_finiteDimensional_harmonic_circle (hF : ¬ FiniteDimensional ℝ F) :
    ¬ FiniteDimensional ℝ (harmonic (𝓡 1) F vol₁ (univ : Set Circle) ℝ 0) := by
  intro h
  have h1 := finrank_harmonic_zero (F := ℝ) (𝕜 := ℝ) isLocallyHaarOn_circle
  rw [finrank_self] at h1
  have := nontrivial_of_finrank_pos (h1 ▸ one_pos)
  obtain ⟨⟨e, he⟩, he0⟩ := exists_ne (0 : harmonic (𝓡 1) ℝ vol₁ (univ : Set Circle) ℝ 0)
  have h2 (y : F) : mapValues (ContinuousLinearMap.toSpanSingleton ℝ y) e ∈
      harmonic (𝓡 1) F vol₁ (univ : Set Circle) ℝ 0 := by
    rw [harmonic_zero, ← l2Closed_eq_ker isLocallyHaarOn_circle] at he ⊢
    exact mapValues_mem_l2Closed isLocallyHaarOn_circle _ he
  let Φ : F →ₗ[ℝ] harmonic (𝓡 1) F vol₁ (univ : Set Circle) ℝ 0 :=
    { toFun := fun y => ⟨_, h2 y⟩
      map_add' := fun y z => Subtype.ext
        ((congrArg (mapValues · e) (ContinuousLinearMap.toSpanSingleton_add ..)).trans
          (mapValues_add_apply _ _ e))
      map_smul' := fun c y => Subtype.ext
        ((congrArg (mapValues · e) (ContinuousLinearMap.toSpanSingleton_smul ..)).trans
          (mapValues_smul_apply c _ e)) }
  refine hF (FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun y hy => ?_))
  have h3 := (norm_mapValues_toSpanSingleton y e).symm.trans
    (norm_eq_zero.2 (congrArg Subtype.val hy))
  exact norm_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left fun h => he0 (Subtype.ext
    (norm_eq_zero.1 h)))

end HodgeExamples
