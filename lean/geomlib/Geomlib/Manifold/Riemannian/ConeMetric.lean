/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Construct

/-!
# The metric of a cone

Context (true and complete): pure mathematics, Riemannian geometry.

`Z` is a manifold with a Riemannian metric `g_Z`. The metric cone over `Z`, times `ℝᵏ`, is outside
`ℝᵏ × {o}` the manifold `ℝᵏ × ℝ × Z` with the metric `da² + e²ᵗ (dt² + g_Z)`, where `r = exp t` is
the distance from `ℝᵏ × {o}`.

## Main definitions

* `IsConeMetric I k`: the Riemannian metric of `ℝᵏ × ℝ × Z` is this metric.

## Main statements

* `exists_riemannianBundle_isConeMetric`: the metric exists, as a scalar product of every tangent
  space. Its smoothness is not proved here.
-/

open Bundle Manifold
open scoped Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
  [RiemannianBundle (fun x : Z => TangentSpace I x)]

/-- **The metric of `ℝᵏ × C(Z)` outside `ℝᵏ × {o}`**, in the coordinates `(a, t, z)` with
`r = exp t`: `da² + e²ᵗ (dt² + g_Z)`. -/
def IsConeMetric (k : ℕ)
    [RiemannianBundle fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
      TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q] : Prop :=
  ∀ (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) (α α' : EuclideanSpace ℝ (Fin k)) (σ σ' : ℝ)
    (w w' : TangentSpace I q.2.2),
    inner ℝ (show TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q from
        ((α, σ, w) : EuclideanSpace ℝ (Fin k) × ℝ × E))
      (show TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q from
        ((α', σ', w') : EuclideanSpace ℝ (Fin k) × ℝ × E)) =
      inner ℝ α α' + Real.exp (2 * q.2.1) * (σ * σ' + inner ℝ w w')

variable (Z) in
/-- **The metric of the cone exists.** -/
theorem exists_riemannianBundle_isConeMetric [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ _ : RiemannianBundle fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
      TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q, IsConeMetric (Z := Z) I k := by
  let F := EuclideanSpace ℝ (Fin k) × ℝ × E
  let p₁ : F →L[ℝ] EuclideanSpace ℝ (Fin k) := .fst ℝ _ _
  let p₂ : F →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp (.snd ℝ _ _)
  let p₃ : F →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp (.snd ℝ _ _)
  let b₁ : F →L[ℝ] F →L[ℝ] ℝ := (innerSL ℝ (E := EuclideanSpace ℝ (Fin k))).bilinearComp p₁ p₁
  let b₂ : F →L[ℝ] F →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp p₂ p₂
  let b₃ (z : Z) : F →L[ℝ] F →L[ℝ] ℝ :=
    (innerSL ℝ (E := TangentSpace I z)).bilinearComp p₃ p₃
  let b (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) : F →L[ℝ] F →L[ℝ] ℝ :=
    b₁ + Real.exp (2 * q.2.1) • (b₂ + b₃ q.2.2)
  have hb (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) (u w : F) : b q u w = inner ℝ u.1 w.1 +
      Real.exp (2 * q.2.1) * (u.2.1 * w.2.1 + inner ℝ (show TangentSpace I q.2.2 from u.2.2)
        (show TangentSpace I q.2.2 from w.2.2)) := rfl
  have hpos (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) (v : F) (hv : v ≠ 0) : 0 < b q v v := by
    have h1 := real_inner_self_nonneg (x := v.1)
    have h2 := mul_self_nonneg v.2.1
    have h3 := real_inner_self_nonneg (x := (show TangentSpace I q.2.2 from v.2.2))
    have h4 := Real.exp_pos (2 * q.2.1)
    rw [hb]
    refine lt_of_le_of_ne (by positivity) fun h => hv ?_
    obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg h1
      (mul_nonneg h4.le (add_nonneg h2 h3))).1 h.symm
    obtain ⟨h7, h8⟩ := (add_eq_zero_iff_of_nonneg h2 h3).1
      ((mul_eq_zero.1 h6).resolve_left h4.ne')
    exact Prod.ext (inner_self_eq_zero.1 h5) (Prod.ext (mul_self_eq_zero.1 h7)
      (inner_self_eq_zero (𝕜 := ℝ) (E := TangentSpace I q.2.2).1 h8))
  let G : RiemannianMetric fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
      TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q :=
    { inner := b
      symm := fun q v w => by
        refine (hb q v w).trans (Eq.trans ?_ (hb q w v).symm)
        rw [real_inner_comm, mul_comm v.2.1, real_inner_comm
          (show TangentSpace I q.2.2 from v.2.2)]
      pos := hpos
      continuousAt := fun q => ((b q).continuous.clm_apply continuous_id).continuousAt
      isVonNBounded := fun q => ContinuousLinearMap.isVonNBounded_of_pos (b q) (hpos q) }
  exact ⟨⟨G⟩, fun q α α' σ σ' w w' => rfl⟩

end
