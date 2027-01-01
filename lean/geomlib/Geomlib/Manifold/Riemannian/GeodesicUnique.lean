/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Geodesic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# A geodesic is determined by its initial velocity

In a chart and a frame of vector fields the equation of geodesics is a system of ordinary
differential equations of the first order, for the coordinates of the point and the components of
the velocity.

## Main statements

* `IsGeodesic.eq_of_inner_eq`, `IsGeodesic.eq_of_velocity_eq`: two geodesics with the same point and
  the same velocity at the time `0` are equal.
* `IsExpAt.unique`: the exponential map at a point is unique.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- The point and the velocity of two curves are the same at the time `t`; the velocities are
compared by the scalar products with vector fields. -/
private def SameAt (γ₁ γ₂ : ℝ → M) (t : ℝ) : Prop :=
  γ₁ t = γ₂ t ∧ ∀ X : Π x : M, TangentSpace (𝓡 n) x,
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) →
      (inner ℝ (velocity (𝓡 n) γ₁ t) (X (γ₁ t)) : ℝ) = inner ℝ (velocity (𝓡 n) γ₂ t) (X (γ₂ t))

omit [T2Space M] in
private theorem IsGeodesic.hasDerivAt_inner {γ : ℝ → M} (hγ : IsGeodesic (𝓡 n) γ)
    {X : Π x : M, TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))) (t : ℝ) :
    HasDerivAt (fun r => (inner ℝ (velocity (𝓡 n) γ r) (X (γ r)) : ℝ))
      (inner ℝ (velocity (𝓡 n) γ t)
        (leviCivitaConnection (𝓡 n) M X (γ t) (velocity (𝓡 n) γ t))) t :=
  (hγ.2 X hX t (mem_univ t)).hasDerivAt univ_mem

private theorem isClosed_sameAt {γ₁ γ₂ : ℝ → M} (h1 : IsGeodesic (𝓡 n) γ₁)
    (h2 : IsGeodesic (𝓡 n) γ₂) : IsClosed {t | SameAt (n := n) γ₁ γ₂ t} := by
  simp only [SameAt, ofPred_and, ofPred_forall]
  refine (isClosed_eq h1.1.continuous h2.1.continuous).inter
    (isClosed_iInter fun X => isClosed_iInter fun hX => isClosed_eq ?_ ?_)
  · exact continuous_iff_continuousAt.2 fun t => (h1.hasDerivAt_inner hX t).continuousAt
  · exact continuous_iff_continuousAt.2 fun t => (h2.hasDerivAt_inner hX t).continuousAt

private theorem isOpen_sameAt {γ₁ γ₂ : ℝ → M} (h1 : IsGeodesic (𝓡 n) γ₁)
    (h2 : IsGeodesic (𝓡 n) γ₂) : IsOpen {t | SameAt (n := n) γ₁ γ₂ t} := by
  refine isOpen_iff_mem_nhds.2 fun t₀ ht₀ => ?_
  obtain ⟨hp, hv⟩ := ht₀
  set x₀ := γ₁ t₀ with hx₀
  -- a frame of vector fields and the coordinates of a chart
  obtain ⟨W, -, hW, hb⟩ := exists_contMDiff_orthonormalFrame x₀
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x₀))
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) x₀
  have hxc := mem_interiorChartAt_source (I := 𝓡 n) x₀
  set c := interiorChartAt (𝓡 n) x₀
  let d := finrank ℝ (TangentSpace (𝓡 n) x₀)
  let cj : Fin n → M → ℝ := fun j y => c y j
  have hcj : ∀ j, ∀ y ∈ c.source, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (cj j) y := fun j y hy => by
    have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ c y :=
      hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hy)
    have h4 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin n) => v j := by fun_prop
    exact h4.contMDiff.contMDiffAt.comp y h3
  let g : Fin n → Fin d → M → ℝ := fun j k y => inner ℝ (gradAt (𝓡 n) (cj j) y) (W k y)
  let Γ : Fin d → Fin d → Fin d → M → ℝ := fun j l k y =>
    inner ℝ (W j y) (leviCivitaConnection (𝓡 n) M (W k) y (W l y))
  let m : (Fin n → ℝ) → M := fun ξ => c.symm (WithLp.toLp 2 ξ)
  let Φ : (Fin n → ℝ) × (Fin d → ℝ) → (Fin n → ℝ) × (Fin d → ℝ) := fun z =>
    (fun j => ∑ k, z.2 k * g j k (m z.1), fun k => ∑ j, ∑ l, z.2 j * z.2 l * Γ j l k (m z.1))
  let y : (ℝ → M) → ℝ → (Fin n → ℝ) × (Fin d → ℝ) := fun γ t =>
    (fun j => cj j (γ t), fun k => inner ℝ (velocity (𝓡 n) γ t) (W k (γ t)))
  have hm0 : ∀ x ∈ c.source, m (fun j => cj j x) = x := fun x hx => c.left_inv hx
  -- the equation of geodesics
  have key : ∀ {γ : ℝ → M}, IsGeodesic (𝓡 n) γ → γ t₀ = x₀ →
      ∀ᶠ t in 𝓝 t₀, HasDerivAt (y γ) (Φ (y γ t)) t := by
    intro γ hγ hγ0
    have h3 : ContinuousAt γ t₀ := hγ.1.continuous.continuousAt
    rw [ContinuousAt, hγ0] at h3
    filter_upwards [h3.eventually hb, h3.eventually (c.open_source.mem_nhds hxc)]
      with t ⟨b, hbW⟩ hts
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t := hγ.1.mdifferentiableAt (by simp)
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun j => ?_) (hasDerivAt_pi.2 fun k => ?_)
    · have h4 := hasDerivAt_comp_velocity ((hcj j _ hts).mdifferentiableAt (by simp)) hγt
      refine h4.congr_deriv ?_
      change _ = ∑ k, inner ℝ (velocity (𝓡 n) γ t) (W k (γ t)) * g j k (m fun j => cj j (γ t))
      rw [hm0 _ hts, ← inner_gradAt, real_inner_comm, ← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hbW, real_inner_comm (gradAt (𝓡 n) (cj j) (γ t))]
    · refine (hγ.hasDerivAt_inner (hW k) t).congr_deriv ?_
      change _ = ∑ j, ∑ l, inner ℝ (velocity (𝓡 n) γ t) (W j (γ t)) *
        inner ℝ (velocity (𝓡 n) γ t) (W l (γ t)) * Γ j l k (m fun j => cj j (γ t))
      rw [hm0 _ hts, ← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h5 : velocity (𝓡 n) γ t = ∑ l, inner ℝ (velocity (𝓡 n) γ t) (b l) • b l := by
        conv_lhs => rw [← b.sum_repr (velocity (𝓡 n) γ t)]
        exact Finset.sum_congr rfl fun l _ => by rw [b.repr_apply_apply, real_inner_comm]
      have h6 := congrArg (leviCivitaConnection (𝓡 n) M (W k) (γ t)) h5
      rw [map_sum] at h6
      rw [h6, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, inner_smul_right, hbW, hbW]
      ring
  -- the right-hand side is smooth
  have hξ0 : m (fun j => cj j x₀) = x₀ := hm0 _ hxc
  have hms : ∀ {f : M → ℝ}, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x₀ →
      ContDiffAt ℝ ∞ (fun ξ : Fin n → ℝ => f (m ξ)) fun j => cj j x₀ := by
    intro f hf
    have h3 : ContDiff ℝ ∞ fun ξ : Fin n → ℝ => (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.contDiff
    have h4 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ c.symm (c x₀) :=
      hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))
    have h5 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ m fun j => cj j x₀ :=
      ContMDiffAt.comp (fun j => cj j x₀) h4 h3.contMDiff.contMDiffAt
    rw [← hξ0] at hf
    exact (hf.comp _ h5).contDiffAt
  have hΦ : ContDiffAt ℝ 1 Φ (y γ₁ t₀) := by
    have h3 : ∀ {f : M → ℝ}, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x₀ →
        ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × (Fin d → ℝ) => f (m z.1)) (y γ₁ t₀) := by
      intro f hf
      have h4 : ContDiffAt ℝ 1 (fun ξ : Fin n → ℝ => f (m ξ)) (y γ₁ t₀).1 :=
        (hms hf).of_le (by simp)
      exact h4.comp (y γ₁ t₀) contDiffAt_fst
    have h4 : ∀ k : Fin d, ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × (Fin d → ℝ) => z.2 k)
        (y γ₁ t₀) := fun k => by fun_prop
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun j => ContDiffAt.sum fun k _ => ?_)
      (contDiffAt_pi.2 fun k => ContDiffAt.sum fun j _ => ContDiffAt.sum fun l _ => ?_)
    · exact (h4 k).mul (h3 (contMDiffAt_inner_tangent (contMDiffAt_gradAt (hcj j _ hxc))
        (hW k x₀)))
    · exact ((h4 j).mul (h4 l)).mul (h3 (contMDiffAt_inner_tangent (hW j x₀)
        (contMDiffAt_leviCivitaConnection (hW l x₀) (hW k x₀))))
  obtain ⟨K, s, hs, hK⟩ := hΦ.exists_lipschitzOnWith
  have hy0 : y γ₁ t₀ = y γ₂ t₀ := by
    refine Prod.ext (funext fun j => ?_) (funext fun k => hv (W k) (hW k))
    exact congrArg (cj j) hp
  have hγ20 : γ₂ t₀ = x₀ := hp.symm
  have hy : y γ₁ =ᶠ[𝓝 t₀] y γ₂ := by
    refine ODE_solution_unique_of_eventually (v := fun _ => Φ) (s := fun _ => s) (K := K)
      (.of_forall fun _ => hK) ((key h1 rfl).and ?_) ((key h2 hγ20).and ?_) hy0
    · exact (key h1 rfl).self_of_nhds.continuousAt.eventually hs
    · refine (key h2 hγ20).self_of_nhds.continuousAt.eventually ?_
      rwa [hy0] at hs
  have hcont1 : ContinuousAt γ₁ t₀ := h1.1.continuous.continuousAt
  have hcont2 : ContinuousAt γ₂ t₀ := h2.1.continuous.continuousAt
  rw [ContinuousAt, hγ20] at hcont2
  filter_upwards [hy, hcont1.eventually (c.open_source.mem_nhds hxc),
    hcont2.eventually (c.open_source.mem_nhds hxc), hcont1.eventually hb, hcont2.eventually hb]
    with t hyt ht1 ht2 ⟨b, hbW⟩ ⟨b', hbW'⟩
  have hpt : γ₁ t = γ₂ t := by
    rw [← hm0 _ ht1, ← hm0 _ ht2]
    exact congrArg m (congrArg Prod.fst hyt)
  refine ⟨hpt, fun X hX => ?_⟩
  have h3 : ∀ k, (inner ℝ (velocity (𝓡 n) γ₁ t) (W k (γ₁ t)) : ℝ) =
      inner ℝ (velocity (𝓡 n) γ₂ t) (W k (γ₂ t)) := fun k => congrFun (congrArg Prod.snd hyt) k
  rw [← b.sum_inner_mul_inner, ← b'.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hbW, hbW', h3 k]
  exact congrArg _ (congrArg (fun x => (inner ℝ (W k x) (X x) : ℝ)) hpt)

/-- **A geodesic is determined by its point and its velocity at the time `0`**; the velocities are
compared by the scalar products with vector fields. -/
theorem IsGeodesic.eq_of_inner_eq {γ₁ γ₂ : ℝ → M} (h1 : IsGeodesic (𝓡 n) γ₁)
    (h2 : IsGeodesic (𝓡 n) γ₂) (hp : γ₁ 0 = γ₂ 0) (hv : ∀ X : Π x : M, TangentSpace (𝓡 n) x,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) →
      (inner ℝ (velocity (𝓡 n) γ₁ 0) (X (γ₁ 0)) : ℝ) =
        inner ℝ (velocity (𝓡 n) γ₂ 0) (X (γ₂ 0))) : γ₁ = γ₂ := by
  have h3 : IsClopen {t | SameAt (n := n) γ₁ γ₂ t} := ⟨isClosed_sameAt h1 h2, isOpen_sameAt h1 h2⟩
  have h4 := h3.eq_univ ⟨0, hp, hv⟩
  exact funext fun t => (h4 ▸ mem_univ t : t ∈ {t | SameAt (n := n) γ₁ γ₂ t}).1

/-- **A geodesic is determined by its point and its velocity at the time `0`.** All tangent spaces
are the same vector space for Lean, so the velocities at the two equal points can be compared. -/
theorem IsGeodesic.eq_of_velocity_eq {γ₁ γ₂ : ℝ → M} (h1 : IsGeodesic (𝓡 n) γ₁)
    (h2 : IsGeodesic (𝓡 n) γ₂) (hp : γ₁ 0 = γ₂ 0)
    (hv : (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₁ 0) =
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₂ 0)) : γ₁ = γ₂ := by
  refine h1.eq_of_inner_eq h2 hp fun X _ => ?_
  have h3 : ∀ {x y : M} (_ : x = y) (u : EuclideanSpace ℝ (Fin n)),
      inner ℝ (E := TangentSpace (𝓡 n) x) u (X x) =
        inner ℝ (E := TangentSpace (𝓡 n) y) u (X y) := by
    rintro x _ rfl u
    rfl
  refine Eq.trans ?_ (h3 hp (velocity (𝓡 n) γ₂ 0))
  exact congrArg (fun u : EuclideanSpace ℝ (Fin n) =>
    (inner ℝ (E := TangentSpace (𝓡 n) (γ₁ 0)) u (X (γ₁ 0)) : ℝ)) hv

/-- **The exponential map at a point is unique.** -/
theorem IsExpAt.unique {p : M} {e e' : TangentSpace (𝓡 n) p → M} (he : IsExpAt (𝓡 n) p e)
    (he' : IsExpAt (𝓡 n) p e') : e = e' := by
  funext w
  have h1 := (he.isGeodesic w).eq_of_velocity_eq (he'.isGeodesic w)
    (by simp [he.map_zero, he'.map_zero]) ((he.velocity_zero w).trans (he'.velocity_zero w).symm)
  simpa using congrFun h1 1

end
