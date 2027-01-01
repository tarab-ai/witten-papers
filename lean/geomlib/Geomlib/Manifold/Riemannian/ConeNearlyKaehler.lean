/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CrossProductComplement
import Geomlib.Manifold.Riemannian.ConeHolonomy
import Geomlib.Manifold.Riemannian.CurveWithVelocity
import Geomlib.Manifold.Riemannian.NearlyKaehler

/-!
# Cones with a parallel cross product

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

If the cone `C(Z)` of a closed manifold `Z` of dimension at least 3 has a parallel cross product
`P`, then `Z` is strictly nearly Kähler: on `T_z Z` let `J u = ∂ᵣ × u` and `ω(u, v) = ⟪J u, v⟫`.
Since `∇_w ∂ᵣ = w / r` on the cone, `(∇_w ω)(u, v) = ⟪w × u, v⟫`, and this is alternating and not
`0`. Dimension 6 is the case of a cone with holonomy group in `G₂`.

## Main statements

* `crossTensor P`: the form `⟪u × v, w⟫` as a multilinear map.
* `hasNearlyKaehler_of_crossProduct`: the theorem.
-/

open Set Module Bundle Manifold CovariantDerivative WithLp
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

/-- The form `⟪u × v, w⟫` as a multilinear map. -/
def crossTensor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] V) : (Fin 3 → V) →ₘₗ[ℝ] ℝ where
  toFun v := ⟪P (v 0) (v 1), v 2⟫
  map_update_add' := by
    intro inst m i x y
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    fin_cases i <;> simp [inner_add_left, inner_add_right]
  map_update_smul' := by
    intro inst m i c x
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    fin_cases i <;> simp [real_inner_smul_left, real_inner_smul_right]

/-- The value of the form `⟪u × v, w⟫`. -/
theorem crossTensor_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] V) (v : Fin 3 → V) : crossTensor P v = ⟪P (v 0) (v 1), v 2⟫ := rfl

section inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- The inner product of `f ∂ᵣ + X / r` and `g ∂ᵣ + Y / r`. -/
theorem inner_coneTangent {z : Z} (f g : ℝ) (X Y : TangentSpace I z) :
    (⟪(toLp 2 (f, X) : ConeTangent I z), toLp 2 (g, Y)⟫ : ℝ) = f * g + ⟪X, Y⟫ := by
  rw [WithLp.prod_inner_apply, Real.inner_apply]

end inner

section nearlyKaehler

variable {n : ℕ} {Z : Type*} [MetricSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
  [IsManifold (𝓡 n) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x]

private theorem eq_zero_of_inner_one (b : ℝ) (h : ⟪b, (1 : ℝ)⟫ = 0) : b = 0 := by
  rwa [Real.inner_apply, mul_one] at h

/-- **The link of a cone with a parallel cross product is nearly Kähler.** The hypothesis is that
the `3`-form `⟪u × v, w⟫` of a cross product at one point is invariant under the holonomy group of
the cone. -/
theorem hasNearlyKaehler_of_crossProduct [CompactSpace Z] [ConnectedSpace Z] (hn : 3 ≤ n) {z₀ : Z}
    {P₀ : ConeTangent (𝓡 n) z₀ →ₗ[ℝ] ConeTangent (𝓡 n) z₀ →ₗ[ℝ] ConeTangent (𝓡 n) z₀}
    (hP₀ : IsVectorCrossProduct P₀)
    (h : ∀ A ∈ coneHolonomy (𝓡 n) z₀, ∀ u v w, ⟪P₀ (A u) (A v), A w⟫ = ⟪P₀ u v, w⟫) :
    HasNearlyKaehler n Z := by
  obtain ⟨T, hT, -, hL⟩ := exists_isParallelConeTensor (crossTensor P₀)
    fun A hA v => h A hA (v 0) (v 1) (v 2)
  have key (z : Z) : ∃ P : ConeTangent (𝓡 n) z →ₗ[ℝ] ConeTangent (𝓡 n) z →ₗ[ℝ] ConeTangent (𝓡 n) z,
      IsVectorCrossProduct P ∧ T z = crossTensor P := by
    obtain ⟨L, hL⟩ := hL z
    refine ⟨IsVectorCrossProduct.conj P₀ L.symm, hP₀.isVectorCrossProduct_conj L.symm,
      MultilinearMap.ext fun v => (hL v).trans ?_⟩
    rw [crossTensor_apply, crossTensor_apply, IsVectorCrossProduct.conj_apply, ← L.inner_map_map,
      L.apply_symm_apply]
    rfl
  choose P hP hPT using key
  have hT' (z : Z) (u v w : ConeTangent (𝓡 n) z) : T z ![u, v, w] = ⟪P z u v, w⟫ := by
    rw [hPT]
    rfl
  have h1 : ‖(1 : ℝ)‖ = 1 := norm_one
  have h0 (z : Z) := (hP z).snd_apply_inl_inl h1 eq_zero_of_inner_one
  -- the almost complex structure
  let J (z : Z) : TangentSpace (𝓡 n) z →L[ℝ] TangentSpace (𝓡 n) z :=
    LinearMap.toContinuousLinearMap (crossLeft (P z) (1 : ℝ))
  have hJP (z : Z) (r : ℝ) (v : TangentSpace (𝓡 n) z) :
      P z (toLp 2 (1, 0)) (toLp 2 (r, v)) = toLp 2 (0, J z v) := by
    have h2 : (toLp 2 (r, v) : ConeTangent (𝓡 n) z) = r • toLp 2 (1, 0) + toLp 2 (0, v) := by
      rw [← toLp_smul, ← toLp_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, add_zero,
        smul_eq_mul, mul_one]
    rw [h2, map_add, map_smul, (hP z).self, smul_zero, zero_add]
    exact (hP z).apply_inl_inr (h0 z) v
  have hJ (z : Z) (u v : TangentSpace (𝓡 n) z) :
      ⟪J z u, v⟫ = T z ![toLp 2 (1, 0), toLp 2 (0, u), toLp 2 (0, v)] := by
    rw [hT', hJP, inner_coneTangent, mul_zero, zero_add]
  -- the form `ω` in terms of the parallel tensor
  let u : Fin 3 → Z → ℝ := fun i _ => (![1, 0, 0] : Fin 3 → ℝ) i
  have hu : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u i) := fun i => contMDiff_const
  let Y (A : Fin 2 → Π z : Z, TangentSpace (𝓡 n) z) : Fin 3 → Π z : Z, TangentSpace (𝓡 n) z :=
    ![0, A 0, A 1]
  have hY {A : Fin 2 → Π z : Z, TangentSpace (𝓡 n) z} (hA : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun z => (⟨z, A i z⟩ : TangentBundle (𝓡 n) Z)) (i : Fin 3) :
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun z => (⟨z, Y A i z⟩ : TangentBundle (𝓡 n) Z) := by
    fin_cases i
    · exact contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) : Z → Type _)
    · exact hA 0
    · exact hA 1
  have hωT (A : Fin 2 → Π z : Z, TangentSpace (𝓡 n) z) (z : Z) :
      twoForm n Z J z (fun i => A i z) = T z fun i => toLp 2 (u i z, Y A i z) := by
    rw [twoForm, hJ]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hω : IsSmoothTensor (twoForm n Z J) := by
    refine ⟨fun x a i u v => ?_, fun x a i c u => ?_, fun A hA =>
      (hT.contMDiff hu (hY hA)).congr (hωT A)⟩
    · fin_cases i <;> simp [twoForm, inner_add_left, inner_add_right]
    · fin_cases i <;> simp [twoForm, real_inner_smul_left, real_inner_smul_right]
  -- the covariant derivative of `ω`
  have hnabla (x : Z) (a : Fin 3 → TangentSpace (𝓡 n) x) :
      nablaAt (𝓡 n) (twoForm n Z J) x a = crossForm (P x) (a 0) (a 1) (a 2) := by
    choose A hA hAx using fun i : Fin 2 => exists_contMDiff_apply_eq x (a i.succ)
    have a1 : A 0 x = a 1 := hAx 0
    have a2 : A 1 x = a 2 := hAx 1
    rw [hω.nablaAt_apply (fun i => hA i x) hAx, funext (hωT A), hT.mvfderiv_eq hu (hY hA)
      (mdiffAt_function (hT.contMDiff hu (hY hA) x)), Fin.sum_univ_three, Fin.sum_univ_two]
    have hd (i : Fin 3) (v : TangentSpace (𝓡 n) x) : d% (u i) x v = 0 := by
      rw [mvfderiv_const]
      rfl
    have e0 : Function.update (fun i => toLp 2 (u i x, Y A i x)) 0
        (coneCovDeriv (u 0) (Y A 0) x (a 0)) =
          ![toLp 2 (0, a 0), toLp 2 (0, a 1), toLp 2 (0, a 2)] := by
      have h2 : coneCovDeriv (u 0) (Y A 0) x (a 0) = toLp 2 (0, a 0) := by
        have h3 : leviCivitaConnection (𝓡 n) Z (Y A 0) x (a 0) = 0 :=
          congrArg (fun F => F x (a 0)) (leviCivitaConnection (𝓡 n) Z).zero
        have h4 : ⟪a 0, Y A 0 x⟫ = 0 := inner_zero_right _
        have h5 : u 0 x = 1 := rfl
        rw [coneCovDeriv, hd, h3, h4, h5, sub_zero, zero_add, one_smul]
      rw [h2]
      funext i
      fin_cases i
      · rfl
      · exact congrArg (fun v => toLp 2 ((0 : ℝ), v)) a1
      · exact congrArg (fun v => toLp 2 ((0 : ℝ), v)) a2
    have e1 : Function.update (fun i => toLp 2 (u i x, Y A i x)) 1
        (coneCovDeriv (u 1) (Y A 1) x (a 0)) = ![toLp 2 (1, 0), toLp 2 (-⟪a 0, A 0 x⟫,
          leviCivitaConnection (𝓡 n) Z (A 0) x (a 0)), toLp 2 (0, A 1 x)] := by
      have h5 : u 1 x = 0 := rfl
      rw [coneCovDeriv, hd, h5, zero_sub, zero_smul, add_zero]
      funext i
      fin_cases i <;> rfl
    have e2 : Function.update (fun i => toLp 2 (u i x, Y A i x)) 2
        (coneCovDeriv (u 2) (Y A 2) x (a 0)) = ![toLp 2 (1, 0), toLp 2 (0, A 0 x),
          toLp 2 (-⟪a 0, A 1 x⟫, leviCivitaConnection (𝓡 n) Z (A 1) x (a 0))] := by
      have h5 : u 2 x = 0 := rfl
      rw [coneCovDeriv, hd, h5, zero_sub, zero_smul, add_zero]
      funext i
      fin_cases i <;> rfl
    have e3 : twoForm n Z J x (Function.update (fun j => A j x) 0
        (leviCivitaConnection (𝓡 n) Z (A 0) x (a 0))) =
          ⟪J x (leviCivitaConnection (𝓡 n) Z (A 0) x (a 0)), A 1 x⟫ := rfl
    have e4 : twoForm n Z J x (Function.update (fun j => A j x) 1
        (leviCivitaConnection (𝓡 n) Z (A 1) x (a 0))) =
          ⟪J x (A 0 x), leviCivitaConnection (𝓡 n) Z (A 1) x (a 0)⟫ := rfl
    rw [e0, e1, e2, e3, e4, hT', hT', hT', hJP, hJP, inner_coneTangent 0 0 (J x _),
      inner_coneTangent 0 (-⟪a 0, A 1 x⟫) (J x _), crossForm_apply]
    ring
  refine ⟨J, fun x u => (hP x).crossLeft_crossLeft (h0 x) h1 u, fun x u => ?_, fun X hX x => ?_,
    fun x u v => ?_, z₀, ?_⟩
  · exact ((hP x).norm_crossLeft (h0 x) u).trans (by rw [h1, one_mul])
  · exact contMDiffAt_of_forall_inner fun W hW => hω.contMDiffAt (A := ![X, W]) (x := x) fun i => by
      fin_cases i
      · exact hX x
      · exact hW
  · rw [hnabla]
    change crossForm (P x) u u v = 0
    rw [crossForm_apply, (hP x).self, inner_zero_left]
  · have hd : finrank ℝ (TangentSpace (𝓡 n) z₀) = n := finrank_euclideanSpace_fin
    obtain ⟨u, v, w, h2⟩ := (hP z₀).exists_crossForm_ne_zero h1 eq_zero_of_inner_one
      (by rwa [hd])
    exact ⟨![u, v, w], by rwa [hnabla]⟩

end nearlyKaehler

end
