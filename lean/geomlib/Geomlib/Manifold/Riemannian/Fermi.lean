/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HopfRinow
import Geomlib.Manifold.Riemannian.Hypersurface
import Geomlib.Manifold.Riemannian.NormalChart

/-!
# Fermi coordinates of a hypersurface

`S` is a set in a Riemannian manifold, near `p` a hypersurface. In Fermi coordinates the plane
`ν^⊥` of the tangent space at `p` is mapped into `S`, and the lines in the direction `ν` are mapped
to the geodesics that are orthogonal to `S`. The map is defined on the whole tangent space.

## Main definitions

* `IsFermiMap S e ν`: `e` is a map of this kind.

## Main statements

* `IsLocalEquation.exists_isFermiMap`: **Fermi coordinates exist** near every point of a
  hypersurface `f = 0` of a complete manifold, with the normal vectors in the direction of `∇f`.
* `IsFermiMap.neg`: the other side of the hypersurface.
* `IsFermiMap.inner_mfderiv`: **the lemma of Gauss**, `⟪de_w ν, de_w u⟫ = ⟪ν, u⟫` for all `w`.
* `IsFermiMap.eq_or_eq`: **the foot point**, a minimal geodesic from a point to the hypersurface is
  one of the two normal geodesics.
* `isFermiMap_vectorSpace`: the example of a hyperplane in a Euclidean space.

## References

* A. Gray, *Tubes*, Chapter 2.
-/

open Set Filter Metric Bundle Manifold Module
open scoped Topology Manifold ContDiff

noncomputable section

/-! ### Preparations -/

/-- An injective linear map between spaces of the same finite dimension is invertible. -/
private theorem isInvertible_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hEF : finrank ℝ E = finrank ℝ F) {L : E →L[ℝ] F} (hL : Function.Injective L) :
    L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hL hEF).toContinuousLinearEquiv, by
    ext; rfl⟩

/-- The diffeomorphism from a Euclidean space to a ball preserves the lines through the centre. -/
private theorem univBall_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℝ}
    (hδ : 0 < δ) (w : V) : OpenPartialHomeomorph.univBall (0 : V) δ w =
      (δ * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
  rw [OpenPartialHomeomorph.univBall, dite_eq_left hδ]
  change δ • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) + 0 = _
  rw [add_zero, smul_smul]

section fermi

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- **Fermi coordinates**: the plane `ν^⊥` is mapped into the hypersurface `S`, and the lines in the
direction `ν` are mapped to the geodesics orthogonal to `S`. -/
structure IsFermiMap (S : Set M) {p : M} (e : TangentSpace (𝓡 n) p → M)
    (ν : TangentSpace (𝓡 n) p) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e
  norm_eq_one : ‖ν‖ = 1
  isGeodesic : ∀ w, IsGeodesic (𝓡 n) fun t : ℝ => e (w + t • ν)
  inner_mfderiv_zero : ∀ w, inner ℝ ν w = 0 → ∀ u,
    (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) : ℝ) = inner ℝ ν u
  injOn : InjOn e {w | inner ℝ ν w = 0}
  jacobian_pos : ∀ w, inner ℝ ν w = 0 → 0 < jacobianAt (𝓡 n) e w
  mem_iff : ∀ w, inner ℝ ν w = 0 → ∀ᶠ y in 𝓝 w, (e y ∈ S ↔ inner ℝ ν y = 0)

variable {S : Set M} {p : M} {e : TangentSpace (𝓡 n) p → M} {ν w : TangentSpace (𝓡 n) p}

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The derivative of a function along the curve `r ↦ e (w + r z)`. -/
private theorem hasDerivAt_comp_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e) {ψ : M → F}
    (hψ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) ψ (e w)) (z : TangentSpace (𝓡 n) p) :
    HasDerivAt (fun r : ℝ => ψ (e (w + r • z)))
      (mvfderiv (𝓡 n) ψ (e w) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w z)) 0 := by
  have h1 : HasFDerivAt (ψ ∘ e) ((mvfderiv (𝓡 n) ψ (e w)).comp
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w) : TangentSpace (𝓡 n) p →L[ℝ] F) w :=
    (hψ.hasMFDerivAt.comp w (he.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => w + r • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add w
  have h3 := HasFDerivAt.comp_hasDerivAt (l := ψ ∘ e) (f := fun r : ℝ => w + r • z) (0 : ℝ)
    (by rw [zero_smul, add_zero]; exact h1) h2
  exact h3

/-! ### Properties of Fermi coordinates -/

/-- The other side of the hypersurface. -/
theorem IsFermiMap.neg (he : IsFermiMap S e ν) : IsFermiMap S e (-ν) where
  contMDiff := he.contMDiff
  norm_eq_one := by rw [norm_neg, he.norm_eq_one]
  isGeodesic w := by
    have h := (he.isGeodesic w).comp_affine (-1) 0
    simpa using h
  inner_mfderiv_zero w hw u := by
    rw [inner_neg_left, neg_eq_zero] at hw
    have h := he.inner_mfderiv_zero w hw u
    have h1 : mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w (-ν) =
        -mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν := map_neg _ _
    exact (congrArg (inner ℝ · _) h1).trans ((inner_neg_left _ _).trans
      ((congrArg Neg.neg h).trans (inner_neg_left _ _).symm))
  injOn := by simpa using he.injOn
  jacobian_pos w hw := he.jacobian_pos w (by simpa using hw)
  mem_iff w hw := by simpa using he.mem_iff w (by simpa using hw)

/-- The orthogonal projection of `w` to the plane `ν^⊥`. -/
theorem IsFermiMap.inner_sub_smul_eq_zero (he : IsFermiMap S e ν) (w : TangentSpace (𝓡 n) p) :
    (inner ℝ ν (w - (inner ℝ ν w : ℝ) • ν) : ℝ) = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he.norm_eq_one, one_pow,
    mul_one, sub_self]

/-- The normal geodesics have the speed `1`. -/
theorem IsFermiMap.norm_mfderiv (he : IsFermiMap S e ν) (w : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν‖ = 1 := by
  have h0 := he.inner_sub_smul_eq_zero w
  have hw : w - (inner ℝ ν w : ℝ) • ν + (inner ℝ ν w : ℝ) • ν = w := sub_add_cancel _ _
  generalize w - (inner ℝ ν w : ℝ) • ν = w₀ at h0 hw
  have h1 := (he.isGeodesic w₀).norm_velocity_eq (inner ℝ ν w) 0
  rw [velocity_add_smul he.contMDiff, velocity_add_smul he.contMDiff, hw, zero_smul,
    add_zero] at h1
  have h2 := he.inner_mfderiv_zero w₀ h0 ν
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he.norm_eq_one, one_pow,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h2
  rw [h1, h2]

/-- **The lemma of Gauss** for Fermi coordinates. -/
theorem IsFermiMap.inner_mfderiv (he : IsFermiMap S e ν) (w u : TangentSpace (𝓡 n) p) :
    (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) : ℝ) = inner ℝ ν u := by
  have h0 := he.inner_sub_smul_eq_zero w
  have hw : w - (inner ℝ ν w : ℝ) • ν + (inner ℝ ν w : ℝ) • ν = w := sub_add_cancel _ _
  generalize w - (inner ℝ ν w : ℝ) • ν = w₀ at h0 hw
  let G : TangentSpace (𝓡 n) p → ℝ := fun z =>
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z ν)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z u)
  have h1 : (fun z => (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z ν)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z ν) : ℝ)) = fun _ => 1 := funext fun z => by
    rw [real_inner_self_eq_norm_sq, he.norm_mfderiv, one_pow]
  have h2 : ∀ t : ℝ, HasDerivAt (fun r : ℝ => G (w₀ + r • ν)) 0 t := fun t => by
    refine (hasDerivAt_inner_mfderiv_of_isGeodesic he.contMDiff (he.isGeodesic w₀) u t).congr_deriv
      ?_
    rw [h1]
    simp
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv)
    (inner ℝ ν w) 0
  simp only [hw, zero_smul, add_zero] at h3
  exact h3.trans (he.inner_mfderiv_zero w₀ h0 u)

/-- The plane `ν^⊥` is mapped into the hypersurface. -/
theorem IsFermiMap.mem (he : IsFermiMap S e ν) (hw : inner ℝ ν w = 0) : e w ∈ S :=
  (he.mem_iff w hw).self_of_nhds.2 hw

/-- A vector at a point of the hypersurface that is orthogonal to the hypersurface is a multiple of
the normal vector. -/
theorem IsFermiMap.eq_smul_of_inner_eq_zero (he : IsFermiMap S e ν) (hw : inner ℝ ν w = 0)
    {g : TangentSpace (𝓡 n) (e w)} (hg : ∀ u, inner ℝ ν u = 0 →
      (inner ℝ g (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) : ℝ) = 0) :
    g = (inner ℝ g (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν) : ℝ) •
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν := by
  refine ext_inner_right ℝ fun a => ?_
  obtain ⟨z, rfl⟩ : ∃ z : TangentSpace (𝓡 n) p,
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w z = a :=
    (bijective_mfderiv_of_jacobianAt_pos (he.jacobian_pos w hw)).2 a
  have h1 := hg _ (he.inner_sub_smul_eq_zero z)
  have h2 := (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w).map_sub z ((inner ℝ ν z : ℝ) • ν)
  have h3 := (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w).map_smul (inner ℝ ν z : ℝ) ν
  have h4 := (congrArg (inner ℝ g) (h2.trans (congrArg _ h3))).symm.trans h1
  rw [inner_sub_right, sub_eq_zero, inner_smul_right] at h4
  rw [inner_smul_left, he.inner_mfderiv]
  exact h4.trans (mul_comm _ _)

/-! ### Straight coordinates, and the unit normal field -/

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- **Straight coordinates**: near `p` there are coordinates with values in the whole tangent space
at `p`, in which the hypersurface `f = 0` is the plane `ν^⊥`. -/
private theorem exists_straight {W : Set M} (hW : IsOpen W) (hpW : p ∈ W) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f W) (h0 : f p = 0) (hν : ‖ν‖ = 1)
    (hd : mvfderiv (𝓡 n) f p ν ≠ 0) :
    ∃ K : OpenPartialHomeomorph M (TangentSpace (𝓡 n) p), p ∈ K.source ∧ K.source ⊆ W ∧
      K.target = univ ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) ∞ K K.source ∧
        ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ K.symm ∧
          ∀ w, f (K.symm w) = 0 ↔ inner ℝ ν w = 0 := by
  have hx := mem_interiorChartAt_source (I := 𝓡 n) p
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) p
  set c := interiorChartAt (𝓡 n) p
  have hx' : c p ∈ c.target := c.map_source hx
  have hνa : ∀ (a : TangentSpace (𝓡 n) p) (s : ℝ),
      inner ℝ ν (a - (inner ℝ ν a : ℝ) • ν + s • ν) = s := fun a s => by
    rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one, mul_one, sub_self, zero_add]
  -- the map to the tangent space
  let L : TangentSpace (𝓡 n) p ≃L[ℝ] EuclideanSpace ℝ (Fin n) := hc.mfderivEquiv hx
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) p := L.symm
  have hΩ : IsOpen (c.target ∩ c.symm ⁻¹' W) := c.isOpen_inter_preimage_symm hW
  have hpΩ : c p ∈ c.target ∩ c.symm ⁻¹' W := ⟨hx', by rwa [mem_preimage, c.left_inv hx]⟩
  set Ω := c.target ∩ c.symm ⁻¹' W with hΩd
  have hfΩ : ContDiffOn ℝ ∞ (f ∘ c.symm) Ω := contMDiffOn_iff_contDiffOn.1
    (hf.comp (hc.contMDiffOn_symm.mono inter_subset_left) fun _ hy => hy.2)
  set D := fderiv ℝ (f ∘ c.symm) (c p) with hD
  have hDL : ∀ a, D (L a) = mvfderiv (𝓡 n) f p a := fun a => by
    rw [mvfderiv_eq_fderiv_comp hc f hx]
    rfl
  let Φ : EuclideanSpace ℝ (Fin n) → TangentSpace (𝓡 n) p := fun y =>
    A (y - c p) - (inner ℝ ν (A (y - c p)) : ℝ) • ν + (f ∘ c.symm) y • ν
  have hΦs : ContDiffOn ℝ ∞ Φ Ω := by
    have h1 : ContDiff ℝ ∞ fun y => A (y - c p) := A.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (h1.sub ((contDiff_const.inner ℝ h1).smul contDiff_const)).contDiffOn.add
      (hfΩ.smul contDiffOn_const)
  have hΦν : ∀ y, inner ℝ ν (Φ y) = f (c.symm y) := fun y => hνa _ _
  have hΦd : HasFDerivAt Φ (A - ((innerSL ℝ ν).comp A).smulRight ν + D.smulRight ν) (c p) := by
    have h1 : HasFDerivAt (fun y => A (y - c p)) A (c p) :=
      A.hasFDerivAt.comp (c p) ((hasFDerivAt_id (c p)).sub_const (c p))
    have h2 : HasFDerivAt (f ∘ c.symm) D (c p) :=
      ((hfΩ.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.sub (((innerSL ℝ ν).hasFDerivAt.comp _ h1).smul_const ν)).add (h2.smul_const ν)
  have hinv : (fderiv ℝ Φ (c p)).IsInvertible := by
    rw [hΦd.fderiv]
    refine isInvertible_of_injective rfl ((injective_iff_map_eq_zero _).2 fun u hu => ?_)
    obtain ⟨a, rfl⟩ := L.surjective u
    have h1 : a - (inner ℝ ν a : ℝ) • ν + D (L a) • ν = 0 := by
      have h2 : A (L a) = a := L.symm_apply_apply a
      change A (L a) - (inner ℝ ν (A (L a)) : ℝ) • ν + D (L a) • ν = 0 at hu
      rwa [h2] at hu
    have h2 : D (L a) = 0 := by rw [← hνa a (D (L a)), h1, inner_zero_right]
    rw [h2, zero_smul, add_zero, sub_eq_zero] at h1
    rw [hDL, h1, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hd] at h2
    rw [h1, h2, zero_smul, map_zero]
  obtain ⟨Θ, hpΘ, hΘΩ, hΘ, hΘs, hΘs'⟩ := hΦs.exists_openPartialHomeomorph hΩ hpΩ hinv
  -- the ball in the tangent space is mapped to the whole space
  have h0Θ : Θ (c p) = 0 := by
    rw [hΘ]
    simp only [Φ, sub_self, map_zero, inner_zero_right, zero_smul, Function.comp_apply,
      c.left_inv hx, h0, add_zero]
  obtain ⟨δ, hδ, hδΘ⟩ := Metric.isOpen_iff.1 Θ.open_target 0 (h0Θ ▸ Θ.map_source hpΘ)
  let B : OpenPartialHomeomorph (TangentSpace (𝓡 n) p) (TangentSpace (𝓡 n) p) :=
    OpenPartialHomeomorph.univBall 0 δ
  have hBs : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hBt : B.target = ball 0 δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hBw : ∀ w, ∃ l : ℝ, l ≠ 0 ∧ B w = l • w := fun w =>
    ⟨_, by positivity, univBall_apply hδ w⟩
  have hBΘ : ∀ w, B w ∈ Θ.target := fun w =>
    hδΘ (hBt ▸ B.map_source (hBs ▸ mem_univ w))
  have hK : ∀ w, Θ.symm (B w) ∈ Ω := fun w => hΘΩ (Θ.map_target (hBΘ w))
  have hs : (c.trans (Θ.trans B.symm)).source =
      c.source ∩ c ⁻¹' (Θ.source ∩ Θ ⁻¹' ball 0 δ) := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, hBt]
  refine ⟨c.trans (Θ.trans B.symm), ?_, ?_, ?_, ?_, ?_, fun w => ?_⟩
  · rw [hs]
    exact ⟨hx, hpΘ, by rw [mem_preimage, h0Θ]; exact mem_ball_self hδ⟩
  · rw [hs]
    rintro y ⟨hy, hy', -⟩
    have h1 := (hΘΩ hy').2
    rwa [mem_preimage, c.left_inv hy] at h1
  · refine eq_univ_of_forall fun w => ?_
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_target, hBs]
    exact ⟨⟨mem_univ _, hBΘ w⟩, (hK w).1⟩
  · rw [hs]
    have h1 : ContDiffOn ℝ ∞ (B.symm ∘ Θ) (Θ.source ∩ Θ ⁻¹' ball 0 δ) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm.comp (hΘs.mono inter_subset_left)
        fun y hy => hy.2
    exact h1.contMDiffOn.comp (hc.contMDiffOn.mono inter_subset_left) fun y hy => hy.2
  · have h1 : ContDiff ℝ ∞ (Θ.symm ∘ B) := contDiffOn_univ.1
      (hΘs'.comp OpenPartialHomeomorph.contDiff_univBall.contDiffOn fun w _ => hBΘ w)
    exact contMDiffOn_univ.1 (hc.contMDiffOn_symm.comp h1.contMDiff.contMDiffOn
      fun w _ => (hK w).1)
  · obtain ⟨l, hl, hBl⟩ := hBw w
    change f (c.symm (Θ.symm (B w))) = 0 ↔ _
    rw [← hΦν, ← hΘ, Θ.right_inv (hBΘ w), hBl, inner_smul_right, mul_eq_zero, or_iff_right hl]

/-- Near a point of a hypersurface `f = 0` the unit normal field `∇f / |∇f|` agrees with a vector
field that is smooth on the whole manifold. -/
private theorem IsLocalEquation.exists_normalField {U : Set M} {f : M → ℝ}
    (hf : IsLocalEquation (𝓡 n) S U f) (hp : p ∈ U) :
    ∃ X : Π y : M, TangentSpace (𝓡 n) y, CMDiff ∞ (T% X) ∧ ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, gradAt (𝓡 n) f y ≠ 0 ∧ X y = ‖gradAt (𝓡 n) f y‖⁻¹ • gradAt (𝓡 n) f y := by
  have h0 : ∀ y ∈ U, gradAt (𝓡 n) f y ≠ 0 := fun y hy h => hf.mfderiv_ne y hy (by
    ext v
    have h1 := inner_gradAt (I := 𝓡 n) f y v
    rw [h, inner_zero_left] at h1
    exact h1.symm)
  obtain ⟨ψ, hψ, hψf⟩ := hf.contMDiffOn.exists_contMDiff_eventuallyEq (hf.isOpen.mem_nhds hp)
  have h1 : ∀ᶠ y in 𝓝 p, y ∈ U ∧ gradAt (𝓡 n) ψ y = gradAt (𝓡 n) f y := by
    filter_upwards [hf.isOpen.mem_nhds hp, eventually_eventually_nhds.2 hψf] with y hy hy'
    exact ⟨hy, congrArg (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 n) y)).symm
      (EventuallyEq.mfderiv_eq hy')⟩
  obtain ⟨X, hX, hXN⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 n) (x := p)
    (X := fun y => ‖gradAt (𝓡 n) ψ y‖⁻¹ • gradAt (𝓡 n) ψ y) (h1.mono fun y hy => by
      have h2 : CMDiffAt ∞ (fun y => (inner ℝ (gradAt (𝓡 n) ψ y) (gradAt (𝓡 n) ψ y) : ℝ)) y :=
        contMDiffAt_inner_tangent (hψ.gradAt y) (hψ.gradAt y)
      have h3 : (inner ℝ (gradAt (𝓡 n) ψ y) (gradAt (𝓡 n) ψ y) : ℝ) ≠ 0 := by
        rw [hy.2]
        exact inner_self_ne_zero.2 (h0 y hy.1)
      have h4 : (fun y => ‖gradAt (𝓡 n) ψ y‖⁻¹) = (fun r : ℝ => (√r)⁻¹) ∘ fun y =>
          (inner ℝ (gradAt (𝓡 n) ψ y) (gradAt (𝓡 n) ψ y) : ℝ) := funext fun y => by
        rw [Function.comp_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      have h5 : CMDiffAt ∞ (fun y => ‖gradAt (𝓡 n) ψ y‖⁻¹) y := by
        rw [h4]
        refine ContMDiffAt.comp y (ContDiffAt.contMDiffAt ?_) h2
        exact (contDiffAt_id.sqrt h3).inv (Real.sqrt_ne_zero'.2
          (lt_of_le_of_ne real_inner_self_nonneg h3.symm))
      exact h5.smul_section (hψ.gradAt y))
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 (h1.and hXN)
  exact ⟨X, hX, W, hWo, hpW, fun y hy => (hW y hy).1.1, fun y hy =>
    ⟨h0 y (hW y hy).1.1, by rw [(hW y hy).2, (hW y hy).1.2]⟩⟩

/-- The geodesics with the initial velocities `X (q v)` depend smoothly on `v`. -/
private theorem contMDiff_family_of_field {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Π y : M, TangentSpace (𝓡 n) y} (hX : CMDiff ∞ (T% X)) {γ : M → ℝ → M}
    (hγ : ∀ x, IsGeodesic (𝓡 n) (γ x)) (hγ0 : ∀ x, γ x 0 = x)
    (hγv : ∀ x, (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) (γ x) 0) =
      (show EuclideanSpace ℝ (Fin n) from X x)) {q : P → M} (hq : ContMDiff 𝓘(ℝ, P) (𝓡 n) ∞ q) :
    ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 n) ∞ fun z : P × ℝ => γ (q z.1) z.2 := by
  refine contMDiff_family_of_contMDiff (Γ := fun v => γ (q v)) (fun v => hγ _) hq
    (fun v => hγ0 _) fun {c} hc v hv => ?_
  have h1 : ContDiffAt ℝ ∞ (c ∘ q) v :=
    ((hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hv)).comp v (hq v)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fieldInChart (𝓡 n) c X) (c (q v)) :=
    (hX.contDiffOn_fieldInChart hc le_rfl).contDiffAt (c.open_target.mem_nhds (c.map_source hv))
  refine (ContDiffAt.comp (g := fieldInChart (𝓡 n) c X) v h2 h1).congr_of_eventuallyEq ?_
  filter_upwards [hq.continuous.continuousAt.eventually (c.open_source.mem_nhds hv)] with v' hv'
  rw [(hc.velocity_eq_iff ((hγ _).1.mdifferentiableAt (by simp)) hv' (hγ0 _) (X (q v'))).1 (hγv _)]
  have h3 : ∀ y, q v' = y → (hc.mfderivEquiv hv' (X (q v')) : EuclideanSpace ℝ (Fin n)) =
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c y (X y) := by
    rintro _ rfl
    rfl
  exact h3 _ (c.left_inv hv').symm

variable [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]

/-! ### The foot point -/

/-- **The foot point**: a minimal geodesic from a point to the hypersurface is orthogonal to the
hypersurface. -/
theorem IsFermiMap.eq_or_eq (he : IsFermiMap S e ν) (hw : inner ℝ ν w = 0) {x : M}
    (hx : dist (e w) x = infDist x S) :
    x = e (w + infDist x S • ν) ∨ x = e (w + infDist x S • (-ν)) := by
  have hinf : ∀ z ∈ S, infDist x S ≤ dist z x := fun z hz => by
    rw [dist_comm]
    exact infDist_le_dist_of_mem hz
  have h0 : 0 ≤ infDist x S := infDist_nonneg
  generalize infDist x S = l at hx hinf h0 ⊢
  rcases h0.eq_or_lt with rfl | hl
  · left
    rw [zero_smul, add_zero]
    exact (dist_eq_zero.1 hx).symm
  -- a minimal geodesic from the point of the hypersurface
  obtain ⟨f, hf⟩ := exists_isExpAt (n := n) (e w)
  obtain ⟨v, hv, hvl⟩ := hf.exists_norm_eq_dist x
  rw [hx] at hvl
  obtain ⟨u, hu, rfl⟩ : ∃ u : TangentSpace (𝓡 n) (e w), ‖u‖ = 1 ∧ f (l • u) = x :=
    ⟨l⁻¹ • v, by rw [norm_smul, hvl, norm_inv, Real.norm_of_nonneg h0, inv_mul_cancel₀ hl.ne'],
      by rw [smul_inv_smul₀ hl.ne', hv]⟩
  have hle : ∀ {a b : ℝ}, a ≤ b → dist (f (a • u)) (f (b • u)) ≤ b - a := fun hab => by
    simpa [hu] using hf.dist_le u hab
  have hf0 : f ((0 : ℝ) • u) = e w := by rw [zero_smul, hf.map_zero]
  -- a point `m` of the geodesic near the hypersurface
  obtain ⟨r, hr, hball⟩ := exists_normal_ball (n := n) (e w)
  obtain ⟨δ, hδ, hδr, hδl⟩ : ∃ δ > 0, δ < r ∧ δ ≤ l :=
    ⟨min (r / 2) l, lt_min (half_pos hr) hl, (min_le_left _ _).trans_lt (half_lt_self hr),
      min_le_right _ _⟩
  set m := f (δ • u) with hm
  have hd : ∀ t ∈ Icc 0 δ, dist (f (t • u)) m = δ - t := fun t ht => by
    have h1 := hle ht.1
    have h2 := hle ht.2
    have h3 := hle hδl
    have h4 := dist_triangle4 (e w) (f (t • u)) m (f (l • u))
    rw [hf0] at h1
    rw [← hm] at h2 h3
    linarith
  have hdw : dist (e w) m = δ := by rw [← hf0, hd 0 ⟨le_rfl, hδ.le⟩, sub_zero]
  let ψ : M → ℝ := fun y => -dist y m
  have hψ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) ψ (e w) := by
    have h1 : m ∈ ball (e w) r := by rwa [mem_ball, dist_comm, hdw]
    have h2 : e w ∈ ball (e w) r \ {m} := ⟨mem_ball_self hr, fun h => by
      rw [mem_singleton_iff] at h
      rw [← h, dist_self] at hdw
      exact hδ.ne hdw⟩
    exact ((hball m h1).1.contMDiffAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h2)).neg.mdifferentiableAt (by simp)
  -- the function `ψ` has on the hypersurface a maximum at `e w`
  have h1 : ∀ z, inner ℝ ν z = 0 → (inner ℝ (gradAt (𝓡 n) ψ (e w))
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w z) : ℝ) = 0 := by
    intro z hz
    have h4 := hasDerivAt_comp_add_smul he.contMDiff hψ z
    rw [inner_gradAt]
    refine IsLocalMax.hasDerivAt_eq_zero (.of_forall fun r => ?_) h4
    have h5 := hinf _ (he.mem (w := w + r • z) (by
      rw [inner_add_right, inner_smul_right, hw, hz, mul_zero, add_zero]))
    have h6 := dist_triangle (e (w + r • z)) m (f (l • u))
    have h7 := hle hδl
    simp only [ψ, zero_smul, add_zero, hdw]
    linarith
  -- the gradient of `ψ` is the velocity of the geodesic
  have h2 : velocity (𝓡 n) (fun t : ℝ => f (t • u)) 0 = gradAt (𝓡 n) ψ (f ((0 : ℝ) • u)) := by
    refine velocity_eq_gradAt ((hf.isGeodesic u).1.mdifferentiableAt (by simp))
      (by rwa [hf0]) ?_ ((hf.norm_velocity u 0).trans hu).le
      (uniqueDiffOn_Icc hδ 0 (left_mem_Icc.2 hδ.le)) ?_
    · have h3 : LipschitzWith 1 ψ := (LipschitzWith.dist_left m).neg
      exact h3.norm_mvfderiv_le (I := 𝓡 n) _
    · refine (((hasDerivAt_id (0 : ℝ)).sub_const δ).hasDerivWithinAt).congr (fun t ht => ?_) ?_
      · simp only [ψ, hd t ht, id, neg_sub]
      · simp only [ψ, hd 0 (left_mem_Icc.2 hδ.le), id, neg_sub]
  have h3 : (show EuclideanSpace ℝ (Fin n) from gradAt (𝓡 n) ψ (f ((0 : ℝ) • u))) =
      (show EuclideanSpace ℝ (Fin n) from gradAt (𝓡 n) ψ (e w)) :=
    apply_tangent_congr (I := 𝓡 n) (fun y _ => (show EuclideanSpace ℝ (Fin n) from
      gradAt (𝓡 n) ψ y)) hf0 (u := 0) (v := 0) rfl
  have h4 : ‖gradAt (𝓡 n) ψ (e w)‖ = 1 := by
    rw [← hu, ← hf.norm_velocity u 0, h2]
    exact apply_tangent_congr (I := 𝓡 n) (fun _ a => ‖a‖) hf0.symm h3.symm
  -- the geodesic is one of the two normal geodesics
  have key : ∀ {ν'}, IsFermiMap S e ν' → gradAt (𝓡 n) ψ (e w) =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν' → f (l • u) = e (w + l • ν') := by
    intro ν' he' h5
    have h6 := (hf.isGeodesic u).eq_comp_const_add (he'.isGeodesic w) (a := 0) (b := 0)
      (by rw [hf0, zero_smul, add_zero]) ?_ l
    · simpa using h6
    · have h7 : ∀ y : TangentSpace (𝓡 n) p, w = y →
          (show EuclideanSpace ℝ (Fin n) from
            mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν') =
              (show EuclideanSpace ℝ (Fin n) from
                mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y ν') := by
        rintro _ rfl
        rfl
      exact (Eq.trans h2 h3).trans (Eq.trans h5 ((h7 _ (by simp)).trans
        (velocity_add_smul he'.contMDiff w ν' 0).symm))
  have h5 := he.eq_smul_of_inner_eq_zero hw h1
  have h6 := h4
  rw [h5, norm_smul, he.norm_mfderiv, mul_one, Real.norm_eq_abs] at h6
  rcases eq_or_eq_neg_of_abs_eq h6 with h7 | h7
  · rw [h7, one_smul] at h5
    exact .inl (key he h5)
  · rw [h7, neg_one_smul] at h5
    exact .inr (key he.neg (h5.trans (map_neg _ _).symm))

/-! ### Existence -/

/-- **The normal geodesics**: for a smooth map `Q` and a smooth vector field `X` there is a smooth
map `e` that agrees with `Q` on the plane `ν^⊥` and maps the lines in the direction `ν` to the
geodesics with the initial velocities `X`. -/
private theorem exists_normalGeodesics
    {X : Π y : M, TangentSpace (𝓡 n) y} (hX : CMDiff ∞ (T% X)) (hν : ‖ν‖ = 1)
    {Q : TangentSpace (𝓡 n) p → M} (hQ : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ Q) :
    ∃ e : TangentSpace (𝓡 n) p → M, ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e ∧
      (∀ w, IsGeodesic (𝓡 n) fun t : ℝ => e (w + t • ν)) ∧
        ∀ w, inner ℝ ν w = 0 → e w = Q w ∧
          mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν = X (e w) := by
  have hνν : (inner ℝ ν ν : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hin : ContDiff ℝ ∞ fun w : TangentSpace (𝓡 n) p => (inner ℝ ν w : ℝ) :=
    contDiff_const.inner ℝ contDiff_id
  have hq : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞
      fun w : TangentSpace (𝓡 n) p => Q (w - (inner ℝ ν w : ℝ) • ν) :=
    hQ.comp (contDiff_id.sub (hin.smul contDiff_const)).contMDiff
  choose γ hγ hγ0 hγv using fun x : M => exists_isGeodesic (n := n) x (X x)
  obtain ⟨e, hed⟩ : ∃ e : TangentSpace (𝓡 n) p → M, ∀ w,
      e w = γ (Q (w - (inner ℝ ν w : ℝ) • ν)) (inner ℝ ν w) := ⟨_, fun _ => rfl⟩
  have he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e := by
    rw [show e = _ from funext hed]
    exact (contMDiff_family_of_field hX hγ hγ0 hγv hq).comp (contDiff_id.prodMk hin).contMDiff
  have heν : ∀ w, (fun t : ℝ => e (w + t • ν)) =
      fun t => γ (Q (w - (inner ℝ ν w : ℝ) • ν)) (1 * t + inner ℝ ν w) :=
    fun w => funext fun t => by
      have h1 : (inner ℝ ν (w + t • ν) : ℝ) = 1 * t + inner ℝ ν w := by
        rw [inner_add_right, inner_smul_right, hνν]
        ring
      have h2 : w + t • ν - (1 * t + inner ℝ ν w : ℝ) • ν = w - (inner ℝ ν w : ℝ) • ν := by
        module
      rw [hed, h1, h2]
  refine ⟨e, he, fun w => ?_, fun w hw => ?_⟩
  · rw [heν]
    exact (hγ _).comp_affine 1 _
  · have h1 : e w = Q w := by rw [hed, hw, hγ0, zero_smul, sub_zero]
    refine ⟨h1, ?_⟩
    have h2 : (fun t : ℝ => e (w + t • ν)) = γ (e w) := by
      rw [heν, h1, hw, zero_smul, sub_zero]
      simp only [one_mul, add_zero]
    have h3 := velocity_add_smul he w ν 0
    have h4 : ∀ y : TangentSpace (𝓡 n) p, y = w →
        (show EuclideanSpace ℝ (Fin n) from
          mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y ν) =
            (show EuclideanSpace ℝ (Fin n) from
              mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν) := by
      rintro _ rfl
      rfl
    have h5 : (show EuclideanSpace ℝ (Fin n) from
        velocity (𝓡 n) (fun t : ℝ => e (w + t • ν)) 0) =
          (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) (γ (e w)) 0) :=
      congrArg (fun g : ℝ → M => (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) g 0)) h2
    exact (h4 _ (by simp)).symm.trans ((Eq.symm h3).trans (h5.trans (hγv (e w))))

omit [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] in
/-- The map of `exists_normalGeodesics` for straight coordinates `K` of the hypersurface `f = 0` and
its unit normal field `X`. -/
private theorem isFermiMap_of_straight {U W : Set M} {f : M → ℝ} {X : Π y : M, TangentSpace (𝓡 n) y}
    (hf : IsLocalEquation (𝓡 n) S U f) (hWU : W ⊆ U) (hX1 : ∀ y ∈ W, ‖X y‖ = 1)
    (hXf : ∀ y ∈ W, gradAt (𝓡 n) f y ≠ 0 ∧ gradAt (𝓡 n) f y = ‖gradAt (𝓡 n) f y‖ • X y)
    (hν : ‖ν‖ = 1) {K : OpenPartialHomeomorph M (TangentSpace (𝓡 n) p)} (hKW : K.source ⊆ W)
    (hKt : K.target = univ) (hKs : ContMDiffOn (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) ∞ K K.source)
    (hK : ∀ w, f (K.symm w) = 0 ↔ inner ℝ ν w = 0)
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hγ : ∀ w, IsGeodesic (𝓡 n) fun t : ℝ => e (w + t • ν))
    (heK : ∀ w, inner ℝ ν w = 0 → e w = K.symm w)
    (heX : ∀ w, inner ℝ ν w = 0 →
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν = X (e w)) : IsFermiMap S e ν := by
  have hνν : (inner ℝ ν ν : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hKr : ∀ w, K (K.symm w) = w := fun w => K.right_inv (hKt ▸ mem_univ w)
  have heKs : ∀ w, inner ℝ ν w = 0 → e w ∈ K.source := fun w hw =>
    heK w hw ▸ K.map_target (hKt ▸ mem_univ w)
  have hKe : ∀ w, inner ℝ ν w = 0 → K (e w) = w := fun w hw => by rw [heK w hw, hKr]
  have hef : ∀ w, inner ℝ ν w = 0 → f (e w) = 0 := fun w hw => by
    rw [heK w hw]
    exact (hK w).2 hw
  have hplane : ∀ {w u : TangentSpace (𝓡 n) p}, inner ℝ ν w = 0 → inner ℝ ν u = 0 → ∀ r : ℝ,
      inner ℝ ν (w + r • u) = 0 := fun hw hu r => by
    rw [inner_add_right, inner_smul_right, hw, hu, mul_zero, add_zero]
  -- the derivatives in the plane are orthogonal to the normal vector
  have horth : ∀ w u, inner ℝ ν w = 0 → inner ℝ ν u = 0 →
      (inner ℝ (X (e w)) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) : ℝ) = 0 := by
    intro w u hw hu
    have hW := hKW (heKs w hw)
    have h1 := hasDerivAt_comp_add_smul he (((hf.contMDiffOn.contMDiffAt
      (hf.isOpen.mem_nhds (hWU hW))).mdifferentiableAt (by simp))) u
    have h2 : (fun r : ℝ => f (e (w + r • u))) = fun _ => 0 :=
      funext fun r => hef _ (hplane hw hu r)
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const _ _)
    rw [← inner_gradAt, (hXf _ hW).2, inner_smul_left, mul_eq_zero] at h3
    exact h3.resolve_left (norm_ne_zero_iff.2 (hXf _ hW).1)
  -- the lemma of Gauss at the points of the plane
  have hgauss : ∀ w, inner ℝ ν w = 0 → ∀ u : TangentSpace (𝓡 n) p,
      (inner ℝ (X (e w)) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) : ℝ) = inner ℝ ν u := by
    intro w hw u
    have h1 : inner ℝ ν (u - (inner ℝ ν u : ℝ) • ν) = 0 := by
      rw [inner_sub_right, inner_smul_right, hνν, mul_one, sub_self]
    have h2 := horth w _ hw h1
    have h3 := ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w).map_sub u
      ((inner ℝ ν u : ℝ) • ν)).trans (congrArg _ ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e
        w).map_smul (inner ℝ ν u : ℝ) ν))
    have h4 := (congrArg (inner ℝ (X (e w))) h3).symm.trans h2
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h4
    have h5 : (inner ℝ (X (e w)) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν) : ℝ) = 1 := by
      refine (congrArg (inner ℝ (X (e w))) (heX w hw)).trans ?_
      rw [real_inner_self_eq_norm_sq, hX1 _ (hKW (heKs w hw)), one_pow]
    exact h4.trans ((congrArg _ h5).trans (mul_one _))
  have hpos : ∀ w, inner ℝ ν w = 0 → 0 < jacobianAt (𝓡 n) e w := by
    intro w hw
    refine (jacobianAt_pos_iff_injective e w).2 ((injective_iff_map_eq_zero _).2
      fun (u : TangentSpace (𝓡 n) p) hu => ?_)
    have h1 : inner ℝ ν u = 0 := by
      rw [← hgauss w hw u]
      exact (congrArg (inner ℝ (X (e w))) hu).trans (inner_zero_right _)
    have h2 := hasDerivAt_comp_add_smul he ((hKs.contMDiffAt
      (K.open_source.mem_nhds (heKs w hw))).mdifferentiableAt (by simp)) u
    have h3 : (fun r : ℝ => K (e (w + r • u))) = fun r => w + r • u :=
      funext fun r => hKe _ (hplane hw h1 r)
    rw [h3] at h2
    have h4 : HasDerivAt (fun r : ℝ => w + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    exact (h4.unique h2).trans ((congrArg _ hu).trans (map_zero _))
  refine ⟨he, hν, hγ, fun w hw u => ?_, fun w hw u hu h => ?_, hpos, fun w hw => ?_⟩
  · exact (congrArg (inner ℝ · _) (heX w hw)).trans (hgauss w hw u)
  · rw [← hKe w hw, h, hKe u hu]
  · obtain ⟨V, hV, hinj⟩ := he.exists_injOn_of_jacobianAt_pos (hpos w hw)
    have h1 : ContinuousAt (fun y => K (e y)) w :=
      (K.continuousAt (heKs w hw)).comp he.continuous.continuousAt
    have h2 : ∀ᶠ y in 𝓝 w, K (e y) ∈ V := h1.eventually (by
      change V ∈ 𝓝 (K (e w))
      rwa [hKe w hw])
    filter_upwards [hV, h2, he.continuous.continuousAt.eventually
      (K.open_source.mem_nhds (heKs w hw))] with y hy hy2 hy3
    rw [hf.eq_zero _ (hWU (hKW hy3))]
    refine ⟨fun h => ?_, hef y⟩
    have h3 : inner ℝ ν (K (e y)) = 0 := (hK _).1 (by rwa [K.left_inv hy3])
    have h4 : e (K (e y)) = e y := by rw [heK _ h3, K.left_inv hy3]
    rwa [hinj hy2 hy h4] at h3

/-- **Existence of Fermi coordinates**, with the direction of the gradient of `f`. -/
theorem IsLocalEquation.exists_isFermiMap
    {U : Set M} {f : M → ℝ} (hf : IsLocalEquation (𝓡 n) S U f) (hp : p ∈ S ∩ U) :
    ∃ (e : TangentSpace (𝓡 n) p → M) (ν : TangentSpace (𝓡 n) p), IsFermiMap S e ν ∧
      (∀ w, inner ℝ ν w = 0 → e w ∈ S ∩ U ∧
        gradAt (𝓡 n) f (e w) = ‖gradAt (𝓡 n) f (e w)‖ •
          mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν) ∧
      ∀ᶠ y in 𝓝 p, y ∈ S → ∃ w, inner ℝ ν w = 0 ∧ e w = y := by
  obtain ⟨X, hX, W, hW, hpW, hWU, hXW⟩ := hf.exists_normalField hp.2
  have hX1 : ∀ y ∈ W, ‖X y‖ = 1 := fun y hy => by
    rw [(hXW y hy).2, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hXW y hy).1)]
  have hXf : ∀ y ∈ W, gradAt (𝓡 n) f y ≠ 0 ∧ gradAt (𝓡 n) f y = ‖gradAt (𝓡 n) f y‖ • X y :=
    fun y hy => ⟨(hXW y hy).1, by
      rw [(hXW y hy).2, smul_inv_smul₀ (norm_ne_zero_iff.2 (hXW y hy).1)]⟩
  have hd : mvfderiv (𝓡 n) f p (X p) ≠ 0 := by
    rw [← inner_gradAt, (hXf p hpW).2, inner_smul_left, real_inner_self_eq_norm_sq, hX1 p hpW,
      one_pow, mul_one]
    exact norm_ne_zero_iff.2 (hXW p hpW).1
  obtain ⟨K, hpK, hKW, hKt, hKs, hKs', hK⟩ := exists_straight hW hpW (hf.contMDiffOn.mono hWU)
    ((hf.eq_zero p hp.2).1 hp.1) (hX1 p hpW) hd
  obtain ⟨e, he, hγ, h⟩ := exists_normalGeodesics hX (hX1 p hpW) hKs'
  have h1 := isFermiMap_of_straight hf hWU hX1 hXf (hX1 p hpW) hKW hKt hKs hK he hγ
    (fun w hw => (h w hw).1) fun w hw => (h w hw).2
  have heW : ∀ w, inner ℝ (X p) w = 0 → e w ∈ W := fun w hw => by
    rw [(h w hw).1]
    exact hKW (K.map_target (hKt ▸ mem_univ w))
  refine ⟨e, X p, h1, fun w hw => ⟨⟨h1.mem hw, hWU (heW w hw)⟩, ?_⟩, ?_⟩
  · rw [(h w hw).2]
    exact (hXf _ (heW w hw)).2
  · filter_upwards [K.open_source.mem_nhds hpK] with y hy hyS
    have h2 : inner ℝ (X p) (K y) = 0 := (hK _).1 (by
      rw [K.left_inv hy]
      exact (hf.eq_zero y (hWU (hKW hy))).1 hyS)
    exact ⟨K y, h2, by rw [(h _ h2).1, K.left_inv hy]⟩

end fermi

/-! ### The example of a hyperplane -/

/-- In a Euclidean space `w ↦ p + w` is a Fermi map for the hyperplane through `p` that is
orthogonal to `ν`. -/
theorem isFermiMap_vectorSpace {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) {ν : TangentSpace (𝓡 n) p}
    (hν : ‖ν‖ = 1) : IsFermiMap (n := n) {x | (inner ℝ (tangentIsometry p ν) (x - p) : ℝ) = 0}
      (expVectorSpace p) ν where
  contMDiff := (isExpAt_vectorSpace p).contMDiff
  norm_eq_one := hν
  isGeodesic w := by
    have h : (fun t : ℝ => expVectorSpace p (w + t • ν)) =
        fun t => p + tangentIsometry p w + t • tangentIsometry p ν := funext fun t => by
      rw [expVectorSpace, map_add, map_smul, add_assoc]
    rw [h]
    exact isGeodesic_line _ _
  inner_mfderiv_zero w _ u := by
    have h : (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) (expVectorSpace p) w :
        TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          (tangentIsometry p).toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact (hasFDerivAt_expVectorSpace p w).fderiv
    exact (congrArg (fun L : TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      (inner ℝ (L ν) (L u) : ℝ)) h).trans ((tangentIsometry p).inner_map_map _ _)
  injOn u _ v _ h := (tangentIsometry p).injective (add_left_cancel h)
  jacobian_pos w _ := (jacobianAt_vectorSpace p w).symm ▸ one_pos
  mem_iff w _ := .of_forall fun y => by
    rw [mem_ofPred_eq, expVectorSpace, add_sub_cancel_left, (tangentIsometry p).inner_map_map]

end
