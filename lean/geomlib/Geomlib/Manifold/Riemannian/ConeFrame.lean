/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Cone
import Geomlib.Manifold.Riemannian.ParsevalFrame

/-!
# Frames and holonomy of a cone

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

`Z` is a manifold with a Riemannian metric `g_Z`, and `ℝᵏ × ℝ × Z` has the metric
`da² + e²ᵗ (dt² + g_Z)` of `ℝᵏ × C(Z)`.

## Main definitions

* `coneParsevalFrame`: the fields `∂ₐ`, `e⁻ᵗ ∂ₜ`, `e⁻ᵗ Uⱼ`, for vector fields `Uⱼ` of `Z`.
* `IsConeMetric.tangentEquiv`: the tangent space at `(a, 0, z)` is `ℝᵏ ⊕ ConeTangent I z`.

## Main statements

* `IsConeMetric.isParsevalFrame`: `coneParsevalFrame` is a Parseval frame if the fields `Uⱼ` are
  one.
* `IsConeMetric.exists_mem_holonomy`: for `A ∈ coneHolonomy I z` the map `id ⊕ A` belongs to the
  holonomy group of `ℝᵏ × C(Z)` at `(a, 0, z)`.
-/

open Set Filter Bundle Manifold CovariantDerivative
open scoped Topology Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z] {k : ℕ}

local notation "𝓒" => ModelWithCorners.prod (𝓡 k) (ModelWithCorners.prod 𝓘(ℝ, ℝ) I)

/-- **The frame of a cone**: `∂ₐ`, `e⁻ᵗ ∂ₜ`, `e⁻ᵗ Uⱼ`. -/
def coneParsevalFrame (I : ModelWithCorners ℝ E H) (k : ℕ) {ι : Type*}
    (U : ι → Π z : Z, TangentSpace I z) :
    Fin k ⊕ Unit ⊕ ι → Π q : EuclideanSpace ℝ (Fin k) × ℝ × Z,
      TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q
  | .inl i, q => coneField I (EuclideanSpace.single i 1) 0 (fun _ => 0) q
  | .inr (.inl _), q => Real.exp (-q.2.1) • coneField I 0 1 (fun _ => 0) q
  | .inr (.inr j), q => Real.exp (-q.2.1) • coneField I 0 0 (U j) q

omit [FiniteDimensional ℝ E] in
/-- The frame of a cone is smooth. -/
theorem contMDiff_coneParsevalFrame {ι : Type*} {U : ι → Π z : Z, TangentSpace I z}
    (hU : ∀ j, CMDiff ∞ (T% (U j))) (i : Fin k ⊕ Unit ⊕ ι) :
    CMDiff ∞ (T% (coneParsevalFrame I k U i)) := by
  have h0 : CMDiff ∞ (T% (fun z : Z => (0 : TangentSpace I z))) := contMDiff_zeroSection ℝ _
  have h1 : ContMDiff 𝓒 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z => Real.exp (-q.2.1)) := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-t) := by fun_prop
    exact h2.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)
  intro q
  rcases i with i | _ | j
  · exact contMDiffAt_coneField _ _ (h0 _)
  · exact ContMDiffAt.smul_section (h1 q) (contMDiffAt_coneField _ _ (h0 _))
  · exact ContMDiffAt.smul_section (h1 q) (contMDiffAt_coneField _ _ (hU j _))

variable [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [RiemannianBundle fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
    TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q]

namespace IsConeMetric

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z] in
/-- The components of a tangent vector in the frame of a cone. -/
theorem inner_coneParsevalFrame (h : IsConeMetric (Z := Z) I k) {ι : Type*}
    (U : ι → Π z : Z, TangentSpace I z) (q : EuclideanSpace ℝ (Fin k) × ℝ × Z)
    (α : EuclideanSpace ℝ (Fin k)) (σ : ℝ) (w : TangentSpace I q.2.2) :
    (∀ i, (inner ℝ (show TangentSpace 𝓒 q from ((α, σ, w) : EuclideanSpace ℝ (Fin k) × ℝ × E))
      (coneParsevalFrame I k U (.inl i) q) : ℝ) = α i) ∧
    (inner ℝ (show TangentSpace 𝓒 q from ((α, σ, w) : EuclideanSpace ℝ (Fin k) × ℝ × E))
      (coneParsevalFrame I k U (.inr (.inl ())) q) : ℝ) = Real.exp q.2.1 * σ ∧
    ∀ j, (inner ℝ (show TangentSpace 𝓒 q from ((α, σ, w) : EuclideanSpace ℝ (Fin k) × ℝ × E))
      (coneParsevalFrame I k U (.inr (.inr j)) q) : ℝ) =
        Real.exp q.2.1 * inner ℝ w (U j q.2.2) := by
  have h1 : Real.exp (-q.2.1) * Real.exp (2 * q.2.1) = Real.exp q.2.1 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h0 : (inner ℝ w (0 : TangentSpace I q.2.2) : ℝ) = 0 := inner_zero_right w
  refine ⟨fun i => ?_, ?_, fun j => ?_⟩
  · refine (h q α (EuclideanSpace.single i 1) σ 0 w (0 : TangentSpace I q.2.2)).trans ?_
    rw [h0]
    simp [EuclideanSpace.inner_single_right]
  · refine (real_inner_smul_right _ _ _).trans ((congrArg (Real.exp (-q.2.1) * ·)
      (h q α 0 σ 1 w (0 : TangentSpace I q.2.2))).trans ?_)
    rw [h0, inner_zero_right, ← h1]
    ring
  · refine (real_inner_smul_right _ _ _).trans ((congrArg (Real.exp (-q.2.1) * ·)
      (h q α 0 σ 0 w (U j q.2.2))).trans ?_)
    rw [inner_zero_right, ← h1]
    ring

omit [FiniteDimensional ℝ E] in
/-- **The cone has a Parseval frame** if its link has one. -/
theorem isParsevalFrame (h : IsConeMetric (Z := Z) I k) {ι : Type*} [Fintype ι]
    {U : ι → Π z : Z, TangentSpace I z} (hU : IsParsevalFrame I U) :
    IsParsevalFrame 𝓒 (coneParsevalFrame I k U) := by
  refine ⟨contMDiff_coneParsevalFrame hU.contMDiff, fun q u => ext_inner_right ℝ fun v => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.inner_coneParsevalFrame U q u.1 u.2.1 u.2.2
  obtain ⟨h1', h2', h3'⟩ := h.inner_coneParsevalFrame U q v.1 v.2.1 v.2.2
  have h4 : ∀ i, (inner ℝ (coneParsevalFrame I k U i q) v : ℝ) =
      inner ℝ v (coneParsevalFrame I k U i q) := fun i => real_inner_comm _ _
  have h5 : Real.exp q.2.1 * Real.exp q.2.1 = Real.exp (2 * q.2.1) := by
    rw [← Real.exp_add, two_mul]
  have h7 : ∀ f : Unit → ℝ, ∑ i, f i = f () := fun f => Fintype.sum_unique f
  rw [sum_inner]
  simp only [real_inner_smul_left, h4]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h7]
  refine Eq.trans ?_ (h q u.1 v.1 u.2.1 v.2.1 u.2.2 v.2.2).symm
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (h1 i) (h1' i)).trans ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) h2 h2')
      (Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (h3 j) (h3' j))).trans ?_
    rw [← hU.sum_inner_mul_inner q.2.2 u.2.2 v.2.2, mul_add, Finset.mul_sum, ← h5]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => ?_)
    rw [real_inner_comm (show TangentSpace I q.2.2 from v.2.2) (U j q.2.2)]
    ring

/-- **The tangent space of the cone** at the point `(a, 0, z)`, where `r = 1`, is
`ℝᵏ ⊕ ConeTangent I z`. -/
def tangentEquiv (h : IsConeMetric (Z := Z) I k) (a : EuclideanSpace ℝ (Fin k)) (z : Z) :
    TangentSpace 𝓒 ((a, 0, z) : EuclideanSpace ℝ (Fin k) × ℝ × Z) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × ConeTangent I z) where
  toFun u := WithLp.toLp 2 (u.1, WithLp.toLp 2 (u.2.1, u.2.2))
  invFun v := (v.fst, v.snd.fst, v.snd.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h1 := h ((a, 0, z) : EuclideanSpace ℝ (Fin k) × ℝ × Z) u.1 u.1 u.2.1 u.2.1 u.2.2 u.2.2
    have h2 : ‖u‖ ^ 2 = ‖u.1‖ ^ 2 + (u.2.1 ^ 2 + ‖(show TangentSpace I z from u.2.2)‖ ^ 2) := by
      refine (real_inner_self_eq_norm_sq u).symm.trans (h1.trans ?_)
      rw [mul_zero, Real.exp_zero, one_mul, real_inner_self_eq_norm_sq, ← pow_two]
      exact congrArg (fun x => ‖u.1‖ ^ 2 + (u.2.1 ^ 2 + x)) (real_inner_self_eq_norm_sq _)
    refine Eq.trans ?_ h2.symm
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
    refine congrArg (‖u.1‖ ^ 2 + ·) ((WithLp.prod_norm_sq_eq_of_L2 _).trans ?_)
    exact congrArg (· + ‖(show TangentSpace I z from u.2.2)‖ ^ 2) (sq_abs u.2.1)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) 1 (EuclideanSpace ℝ (Fin k) × ℝ × E)
    fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z => TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q]

/-- **The holonomy group of the cone contains the maps `id ⊕ A`**, `A ∈ coneHolonomy I z`. -/
theorem exists_mem_holonomy (h : IsConeMetric (Z := Z) I k) (a : EuclideanSpace ℝ (Fin k)) {z : Z}
    {A : ConeTangent I z →L[ℝ] ConeTangent I z} (hA : A ∈ coneHolonomy I z) :
    ∃ B ∈ holonomy 𝓒 ((a, 0, z) : EuclideanSpace ℝ (Fin k) × ℝ × Z), ∀ α w,
      h.tangentEquiv a z (B ((h.tangentEquiv a z).symm (WithLp.toLp 2 (α, w)))) =
        WithLp.toLp 2 (α, A w) := by
  obtain ⟨c, hc, h0, h1, hA⟩ := hA
  let P : WithLp 2 (EuclideanSpace ℝ (Fin k) × ConeTangent I z) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × ConeTangent I z) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin k))
        (ConeTangent I z)).symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ _).prodMap A).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin k))
          (ConeTangent I z)).toContinuousLinearMap)
  let e := (h.tangentEquiv a z).toContinuousLinearEquiv
  let B : TangentSpace 𝓒 ((a, 0, z) : EuclideanSpace ℝ (Fin k) × ℝ × Z) →L[ℝ]
      TangentSpace 𝓒 ((a, 0, z) : EuclideanSpace ℝ (Fin k) × ℝ × Z) :=
    e.symm.toContinuousLinearMap.comp (P.comp e.toContinuousLinearMap)
  have key : ∀ (x : Z) (hx : x = z) (α : EuclideanSpace ℝ (Fin k)) (σ : ℝ) (X : TangentSpace I x)
      (hx' : ((a, 0, x) : EuclideanSpace ℝ (Fin k) × ℝ × Z) = (a, 0, z)),
      (hx' ▸ (show TangentSpace 𝓒 ((a, 0, x) : EuclideanSpace ℝ (Fin k) × ℝ × Z) from
        ((α, σ, X) : EuclideanSpace ℝ (Fin k) × ℝ × E)) :
          TangentSpace 𝓒 ((a, 0, z) : EuclideanSpace ℝ (Fin k) × ℝ × Z)) =
      (h.tangentEquiv a z).symm (WithLp.toLp 2 (α, WithLp.toLp 2 (σ, hx ▸ X))) := by
    intro x hx α σ X hx'
    subst hx
    rfl
  refine ⟨B, ⟨fun t => (a, 0, c t), contMDiff_const.prodMk (contMDiff_const.prodMk hc),
    congrArg (fun x => (a, 0, x)) h0, congrArg (fun x => (a, 0, x)) h1, fun v => ?_⟩, fun α w => ?_⟩
  · obtain ⟨f, X, hX, hX0, hX1⟩ := hA (h.tangentEquiv a z v).snd
    refine ⟨fun t => ((v.1, f t, X t) : EuclideanSpace ℝ (Fin k) × ℝ × E),
      hX.isParallelOn h hc a v.1, ?_, ?_⟩
    · rw [key _ h0, hX0]
      exact (h.tangentEquiv a z).symm_apply_apply v
    · rw [key _ h1, hX1]
      rfl
  · change h.tangentEquiv a z ((h.tangentEquiv a z).symm (P (h.tangentEquiv a z
      ((h.tangentEquiv a z).symm (WithLp.toLp 2 (α, w)))))) = _
    rw [(h.tangentEquiv a z).apply_symm_apply, (h.tangentEquiv a z).apply_symm_apply]
    rfl

end IsConeMetric

end
