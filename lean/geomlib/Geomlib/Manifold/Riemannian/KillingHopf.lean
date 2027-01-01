/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ExpCurvatureOne
import Geomlib.Manifold.Riemannian.LocalIsometryGeodesic
import Geomlib.Spectral.SphereFreeQuotient
import Geomlib.Spectral.SphereGeodesic

/-!
# The theorem of Killing and Hopf for curvature 1

Context (true and complete): pure mathematics, Riemannian geometry.

A complete connected Riemannian manifold `Z` of dimension `m ≥ 2` with all sectional curvatures
equal to `1` is the quotient of the unit sphere by a finite group of linear isometries that acts
freely.

The proof uses no covering spaces. Outside the point `-x` of the sphere there is the local isometry
`exp_x w ↦ exp_z (L w)`, `|w| < π`, because the differential of the exponential map depends only on
the curvature. The two local isometries for two orthogonal points `x`, `x'` with the same value and
the same derivative at `x'` agree, because local isometries commute with the exponential maps; they
give a local isometry `q` of the whole sphere. Two points over the same point of `Z` are mapped to
each other by a linear isometry `g` with `q ∘ g = q`, because a local isometry is determined by its
value and its derivative at one point.

## Main definitions

* `UnitSphere.deckGroup q`: the linear isometries `g` with `q ∘ g = q` on the sphere.

## Main statements

* `HasCurvatureOne.exists_isometric_compl_neg`: the local isometry outside one point.
* `HasCurvatureOne.exists_isLocalRiemannianIsometry`: the local isometry of the sphere.
* `UnitSphere.exists_linearIsometryEquiv_of_tangent`: a linear isometry of two tangent spaces of the
  sphere comes from a linear isometry of the vector space.
* `IsLocalRiemannianIsometry.eq_zero_of_mem_deckGroup`, `exists_mem_deckGroup`, `finite_deckGroup`,
  `dist_eq_iInf`: the group is free, transitive on the fibres and finite, and the distance of `Z` is
  the distance of the fibres.
* `HasCurvatureOne.exists_isFreeQuotient`, `killingHopfSphere`: **the theorem of Killing and Hopf.**
* `HasCurvatureOne.exists_linkRatio_eq`: the volume is `vol(S^m) / k` with a natural number `k`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 8.
-/

open Set Filter Module Bundle Manifold Metric InnerProductGeometry
open scoped Manifold Topology ContDiff

noncomputable section

universe w

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [hV : Fact (finrank ℝ V = n + 1)]
  {Z : Type w} [MetricSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
  [IsManifold (𝓡 n) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x]

omit [IsManifold (𝓡 n) ∞ Z] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x] in
/-- If two maps agree near a point, their derivatives there have the same norms. -/
theorem Filter.EventuallyEq.norm_mfderiv_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f f' : N → Z} {y : N} (h : f =ᶠ[𝓝 y] f')
    (u : TangentSpace (𝓡 n) y) :
    ‖mfderiv (𝓡 n) (𝓡 n) f y u‖ = ‖mfderiv (𝓡 n) (𝓡 n) f' y u‖ := by
  have h1 : (mfderiv (𝓡 n) (𝓡 n) f y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      mfderiv (𝓡 n) (𝓡 n) f' y := h.mfderiv_eq
  exact apply_tangent_congr (I := 𝓡 n) (fun z (v : TangentSpace (𝓡 n) z) => ‖v‖) h.self_of_nhds
    (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h1)

/-- The sphere in an arbitrary Euclidean space has curvature `1`. -/
theorem UnitSphere.hasCurvatureOne : HasCurvatureOne n (UnitSphere V) :=
  fun x u v => riemannAt_sphere (V := V) x u v

/-! ### The map outside one point -/

/-- **The local isometry on the sphere without one point**: `exp_x w ↦ exp_z (L w)` for
`|w| < π`. -/
theorem HasCurvatureOne.exists_isometric_compl_neg (hn : 0 < n) (hZ : HasCurvatureOne n Z)
    {x : UnitSphere V} {z : Z} {e : TangentSpace (𝓡 n) x → UnitSphere V}
    (he : IsExpAt (𝓡 n) x e) {e' : TangentSpace (𝓡 n) z → Z} (he' : IsExpAt (𝓡 n) z e')
    (L : TangentSpace (𝓡 n) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) z) :
    ∃ Ψ : UnitSphere V → Z, ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ψ {-x}ᶜ ∧
      (∀ y ∈ ({-x}ᶜ : Set (UnitSphere V)), ∀ u : TangentSpace (𝓡 n) y,
        ‖mfderiv (𝓡 n) (𝓡 n) Ψ y u‖ = ‖u‖) ∧
      ∀ w, ‖w‖ < Real.pi → Ψ (e w) = e' (L w) := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have := UnitSphere.isRiemannianManifold (V := V) hn
  have := UnitSphere.connectedSpace (V := V) hn
  have hS : HasCurvatureOne n (UnitSphere V) := UnitSphere.hasCurvatureOne
  have hJ : ∀ w, ‖w‖ < Real.pi → 0 < jacobianAt (𝓡 n) e w := fun w hw =>
    jacobianAt_pos_of_injective ((hS.sectionalBound.isGaussMap one_pos he).injective w
      (by rwa [Real.sqrt_one, div_one]))
  let Ψ : UnitSphere V → Z := fun y => e' (L (Function.invFunOn e (ball 0 Real.pi) y))
  have hΨ : ∀ w, ‖w‖ < Real.pi → Ψ (e w) = e' (L w) := fun w hw =>
    congrArg (fun w => e' (L w))
      ((UnitSphere.injOn_exp he).leftInvOn_invFunOn (mem_ball_zero_iff.2 hw))
  have hLd : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) x) 𝓘(ℝ, TangentSpace (𝓡 n) z) ∞ L :=
    L.toContinuousLinearEquiv.contDiff.contMDiff
  have hsm : ∀ w, ‖w‖ < Real.pi → ContMDiffAt (𝓡 n) (𝓡 n) ∞ Ψ (e w) := by
    intro w hw
    obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) x
    obtain ⟨b, hb, hwb, hbe⟩ := he.exists_normalChart ι (w := ι.symm w) (by simpa using hJ w hw)
    have h1 : b.symm (ι.symm w) = e w := by rw [hbe _ hwb, ι.apply_symm_apply]
    have h2 : e w ∈ b.source := h1 ▸ b.map_target hwb
    have h3 : b (e w) = ι.symm w := by rw [← h1, b.right_inv hwb]
    have hιd : ContMDiff (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) x) ∞ ι :=
      ι.toContinuousLinearEquiv.contDiff.contMDiff
    have h4 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun y => e' (L (ι (b y)))) (e w) :=
      (he'.contMDiff.comp (hLd.comp hιd)).contMDiffAt.comp (e w)
        (hb.contMDiffOn.contMDiffAt (b.open_source.mem_nhds h2))
    refine h4.congr_of_eventuallyEq ?_
    have h5 : ∀ᶠ y in 𝓝 (e w), ‖ι (b y)‖ < Real.pi := by
      refine ((ι.continuous.continuousAt.comp (b.continuousAt h2)).norm).eventually
        (gt_mem_nhds ?_)
      change ‖ι (b (e w))‖ < Real.pi
      rwa [h3, ι.apply_symm_apply]
    filter_upwards [h5, b.open_source.mem_nhds h2] with y hy hy'
    rw [← hΨ _ hy, ← hbe _ (b.map_source hy'), b.left_inv hy']
  refine ⟨Ψ, fun y hy => ?_, fun y hy u => ?_, hΨ⟩
  · obtain ⟨w, hw, rfl⟩ := UnitSphere.exists_exp_eq hn he hy
    exact (hsm w hw).contMDiffWithinAt
  · obtain ⟨w, hw, rfl⟩ := UnitSphere.exists_exp_eq hn he hy
    obtain ⟨u, rfl⟩ := (bijective_mfderiv_of_jacobianAt_pos (hJ w hw)).surjective u
    rw [← hS.norm_mfderiv_eq he hZ he' L hw u]
    have h1 := ((hsm w hw).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      (he.contMDiff.mdifferentiableAt (x := w) (by simp)).hasMFDerivAt
    have h2 := (he'.contMDiff.mdifferentiableAt (x := L w) (by simp)).hasMFDerivAt.comp w
      L.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    have h3 : Ψ ∘ e =ᶠ[𝓝 w] e' ∘ L := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with v hv
      exact hΨ v (mem_ball_zero_iff.1 hv)
    have h4 := h1.mfderiv.symm.trans (h3.mfderiv_eq.trans h2.mfderiv)
    exact apply_tangent_congr (I := 𝓡 n) (fun z (v : TangentSpace (𝓡 n) z) => ‖v‖) (hΨ w hw)
      (congrArg (fun A : TangentSpace (𝓡 n) x →L[ℝ] EuclideanSpace ℝ (Fin n) => A u) h4)

/-! ### The map on the sphere -/

section glue

omit hV in
private theorem smul_add_smul_notMem {P : Submodule ℝ V} {y v : V} (hy : y ∈ P) (hv : v ∈ Pᗮ)
    (hv0 : v ≠ 0) {a b : ℝ} (hb : b ≠ 0) : a • y + b • v ∉ P := fun h => by
  have h1 : b • v ∈ P := (P.add_mem_iff_right (P.smul_mem a hy)).1 h
  have h2 : v ∈ P := (P.smul_mem_iff hb).1 h1
  exact hv0 (inner_self_eq_zero (𝕜 := ℝ).1 (Submodule.inner_right_of_mem_orthogonal h2 hv))

/-- Two continuous maps on an open set of the sphere that agree outside a plane are equal. -/
private theorem eqOn_of_eqOn_compl_plane (hn : 2 ≤ n) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {Ψ Ψ' : UnitSphere V → Y} {O : Set (UnitSphere V)} (hO : IsOpen O)
    (h : ContinuousOn Ψ O) (h' : ContinuousOn Ψ' O) (a b : V)
    (heq : ∀ y ∈ O, y.1 ∉ Submodule.span ℝ {a, b} → Ψ y = Ψ' y) : EqOn Ψ Ψ' O := by
  intro y hy
  set P := Submodule.span ℝ {a, b} with hP
  by_cases hyP : y.1 ∈ P
  swap
  · exact heq y hy hyP
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have hd : finrank ℝ V = n + 1 := Fact.out
  have h1 : finrank ℝ P ≤ 2 := by
    classical
    have h2 := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset V)
    rw [Finset.coe_insert, Finset.coe_singleton] at h2
    exact h2.trans Finset.card_le_two
  have h2 := P.finrank_add_finrank_orthogonal
  have : Nontrivial Pᗮ := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨v, hv⟩, hv1⟩ := exists_norm_eq Pᗮ zero_le_one
  have hv1 : ‖v‖ = 1 := hv1
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  have hyv : (inner ℝ y.1 v : ℝ) = 0 := Submodule.inner_right_of_mem_orthogonal hyP hv
  set γ := UnitSphere.greatCircle y v hv1 hyv with hγ
  have hγc : Continuous γ := (UnitSphere.contMDiff_greatCircle n).continuous
  have hγ0 : γ 0 = y := UnitSphere.greatCircle_zero
  have hcomp : ∀ {Φ : UnitSphere V → Y}, ContinuousOn Φ O →
      Tendsto (Φ ∘ γ) (𝓝[>] 0) (𝓝 (Φ y)) := fun {Φ} hΦ => by
    have h3 : ContinuousAt Φ (γ 0) := by
      rw [hγ0]
      exact hΦ.continuousAt (hO.mem_nhds hy)
    have h4 := (h3.comp hγc.continuousAt).tendsto
    rw [Function.comp_apply, hγ0] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((hcomp h).congr' ?_) (hcomp h')
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ O :=
    (hγc.continuousAt.eventually (hO.mem_nhds (by rwa [hγ0]))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h3, Ioo_mem_nhdsGT Real.pi_pos] with t ht ht'
  exact heq _ ht (smul_add_smul_notMem hyP hv hv0 (Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2).ne')

variable [IsRiemannianManifold (𝓡 n) Z] [CompleteSpace Z]

variable (V) in
/-- **A complete manifold of curvature `1` is the image of the sphere under a local isometry.** -/
theorem HasCurvatureOne.exists_isLocalRiemannianIsometry [Nonempty Z] (hn : 2 ≤ n)
    (hZ : HasCurvatureOne n Z) :
    ∃ q : UnitSphere V → Z, IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q := by
  classical
  have hn0 : 0 < n := by omega
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have := UnitSphere.isRiemannianManifold (V := V) hn0
  have := UnitSphere.connectedSpace (V := V) hn0
  obtain ⟨x⟩ : Nonempty (UnitSphere V) := inferInstance
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨a, ha, hxa⟩ := UnitSphere.exists_orthogonal hn0 x
  let x' : UnitSphere V := ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
  have hxx' : (inner ℝ x.1 x'.1 : ℝ) = 0 := hxa
  have hne : x' ≠ -x := fun h => by
    rw [h, UnitSphere.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq, x.norm_coe] at hxx'
    norm_num at hxx'
  have hne' : x ≠ x' := fun h => by
    rw [← h, real_inner_self_eq_norm_sq, x.norm_coe] at hxx'
    norm_num at hxx'
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) x
  obtain ⟨ι'⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) z
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) x
  obtain ⟨e', he'⟩ := exists_isExpAt (n := n) x'
  obtain ⟨E, hE⟩ := exists_isExpAt (n := n) z
  -- the map outside `-x`
  obtain ⟨Ψ, hΨs, hΨi, -⟩ := hZ.exists_isometric_compl_neg hn0 he hE (ι.symm.trans ι')
  obtain ⟨E', hE'⟩ := exists_isExpAt (n := n) (Ψ x')
  -- the map outside `-x'` with the same value and the same derivative at `x'`
  obtain ⟨Ψ', hΨs', hΨi', hΨe'⟩ := hZ.exists_isometric_compl_neg hn0 he' hE'
    (tangentEquivOfNorm (hΨi x' hne))
  have hO : IsOpen ({-x}ᶜ : Set (UnitSphere V)) := isClosed_singleton.isOpen_compl
  have hO' : IsOpen ({-x'}ᶜ : Set (UnitSphere V)) := isClosed_singleton.isOpen_compl
  -- the two maps agree
  have key : EqOn Ψ Ψ' ({-x}ᶜ ∩ {-x'}ᶜ) := by
    refine eqOn_of_eqOn_compl_plane hn (hO.inter hO') (hΨs.continuousOn.mono inter_subset_left)
      (hΨs'.continuousOn.mono inter_subset_right) x.1 x'.1 fun y hy hyP => ?_
    obtain ⟨w, hw, rfl⟩ := UnitSphere.exists_exp_eq hn0 he' hy.2
    rw [hΨe' w hw, tangentEquivOfNorm_apply]
    refine he'.apply_of_isometric hE' hO hΨs hΨi fun t ht => hyP ?_
    have hxP : x.1 ∈ Submodule.span ℝ {x.1, x'.1} := Submodule.subset_span (mem_insert _ _)
    have hxP' : x'.1 ∈ Submodule.span ℝ {x.1, x'.1} := Submodule.subset_span (by simp)
    have h1 : Real.cos ‖t • w‖ • x'.1 + Real.sinc ‖t • w‖ • mvfderiv (𝓡 n) UnitSphere.coe x' (t • w)
        = -x.1 := (UnitSphere.coe_exp he' (t • w)).symm.trans (congrArg UnitSphere.coe ht)
    rw [map_smul, smul_smul] at h1
    have h2 : Real.sinc ‖t • w‖ * t ≠ 0 := fun h0 => by
      rw [h0, zero_smul, add_zero] at h1
      have h3 := congrArg (fun v => (inner ℝ x.1 v : ℝ)) h1
      simp only [inner_smul_right, hxx', inner_neg_right, real_inner_self_eq_norm_sq,
        x.norm_coe] at h3
      norm_num at h3
    have h3 : mvfderiv (𝓡 n) UnitSphere.coe x' w ∈ Submodule.span ℝ {x.1, x'.1} := by
      refine (Submodule.smul_mem_iff _ h2).1 ?_
      rw [← eq_sub_iff_add_eq'] at h1
      rw [h1]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ hxP) (Submodule.smul_mem _ _ hxP')
    have h4 : (e' w).1 = Real.cos ‖w‖ • x'.1 + Real.sinc ‖w‖ •
        mvfderiv (𝓡 n) UnitSphere.coe x' w := UnitSphere.coe_exp he' w
    rw [h4]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxP') (Submodule.smul_mem _ _ h3)
  let q : UnitSphere V → Z := Function.update Ψ (-x) (Ψ' (-x))
  have hq : ∀ y ≠ -x, q =ᶠ[𝓝 y] Ψ := fun y hy => by
    filter_upwards [hO.mem_nhds hy] with z hz using Function.update_of_ne hz _ _
  have hxn : -x ≠ -x' := fun h => hne' (Subtype.ext (neg_injective (congrArg Subtype.val h)))
  have hq' : q =ᶠ[𝓝 (-x)] Ψ' := by
    filter_upwards [hO'.mem_nhds hxn] with y hy
    rcases eq_or_ne y (-x) with rfl | h
    · exact Function.update_self _ _ _
    · exact (Function.update_of_ne h _ _).trans (key ⟨h, hy⟩)
  refine ⟨q, .of_norm (fun y => ?_) fun y u => ?_⟩
  · rcases eq_or_ne y (-x) with rfl | h
    · exact (hΨs'.contMDiffAt (hO'.mem_nhds hxn)).congr_of_eventuallyEq hq'
    · exact (hΨs.contMDiffAt (hO.mem_nhds h)).congr_of_eventuallyEq (hq y h)
  · rcases eq_or_ne y (-x) with rfl | h
    · rw [hq'.norm_mfderiv_eq, hΨi' _ hxn]
    · rw [(hq y h).norm_mfderiv_eq, hΨi _ h]

end glue

/-! ### Linear isometries and the derivative -/

namespace UnitSphere

/-- The derivative of the restriction of a linear isometry `g` to the sphere is `g`. -/
private theorem mvfderiv_coe_mfderiv_map (g : V ≃ₗᵢ[ℝ] V) (x : UnitSphere V)
    (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) coe (map g x) (mfderiv (𝓡 n) (𝓡 n) (map g) x u) =
      g (mvfderiv (𝓡 n) coe x u) := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have h1 := (contMDiff_isometry n (map g) x).mdifferentiableAt (by simp)
  have h3 := (mdiffAt_coe (n := n) (map g x)).hasMFDerivAt.comp x h1.hasMFDerivAt
  have h4 := g.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.comp x
    (mdiffAt_coe (n := n) x).hasMFDerivAt
  exact congrArg (fun L => L u) (hasMFDerivAt_unique h3 h4)

/-- A linear isometry gives a local isometry of the sphere. -/
theorem isLocalRiemannianIsometry_map (g : V ≃ₗᵢ[ℝ] V) :
    IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (map g : UnitSphere V → UnitSphere V) := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  refine .of_norm (contMDiff_isometry n (map g)) fun x u => ?_
  rw [← norm_mvfderiv_coe, mvfderiv_coe_mfderiv_map, g.norm_map, norm_mvfderiv_coe]

/-- A point and the images of an orthonormal basis of its tangent space are an orthonormal basis of
the vector space. -/
private theorem exists_basis (x : UnitSphere V) {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (TangentSpace (𝓡 n) x)) :
    ∃ c : OrthonormalBasis (Option (Fin k)) ℝ V, c none = x.1 ∧
      ∀ i, c (some i) = mvfderiv (𝓡 n) coe x (b i) := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  let f : Option (Fin k) → V := fun o => o.elim x.1 fun i => mvfderiv (𝓡 n) coe x (b i)
  have hf : Orthonormal ℝ f := by
    constructor
    · rintro (_ | i)
      · exact x.norm_coe
      · exact (norm_mvfderiv_coe x _).trans (b.norm_eq_one i)
    · rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact (real_inner_comm _ _).trans (inner_mvfderiv_coe x _)
      · exact inner_mvfderiv_coe x _
      · exact (isIsometricImmersion_coe.inner_eq x _ _).trans
          (b.orthonormal.2 fun h => hij (congrArg some h))
  have hk : k = n := by
    have h1 := Module.finrank_eq_card_basis b.toBasis
    rw [Fintype.card_fin] at h1
    exact h1.symm.trans finrank_euclideanSpace_fin
  refine ⟨.mk hf (hf.linearIndependent.span_eq_top_of_card_eq_finrank' ?_).ge, ?_, fun i => ?_⟩
  · rw [Fintype.card_option, Fintype.card_fin, hk]
    exact (Fact.out : finrank ℝ V = n + 1).symm
  · rw [OrthonormalBasis.coe_mk]
    rfl
  · rw [OrthonormalBasis.coe_mk]
    rfl

/-- **A linear isometry of two tangent spaces of the sphere comes from a linear isometry of the
vector space.** -/
theorem exists_linearIsometryEquiv_of_tangent (x y : UnitSphere V)
    (L : TangentSpace (𝓡 n) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) y) :
    ∃ g : V ≃ₗᵢ[ℝ] V, g x.1 = y.1 ∧
      ∀ u, g (mvfderiv (𝓡 n) coe x u) = mvfderiv (𝓡 n) coe y (L u) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  obtain ⟨c, hc, hcb⟩ := exists_basis x b
  obtain ⟨c', hc', hcb'⟩ := exists_basis y (b.map L)
  have hg : ∀ o, c.equiv c' (Equiv.refl _) (c o) = c' o := fun o => by simp
  refine ⟨c.equiv c' (Equiv.refl _), by rw [← hc, hg, hc'], fun u => ?_⟩
  have h1 : (c.equiv c' (Equiv.refl _)).toLinearEquiv.toLinearMap ∘ₗ
      (mvfderiv (𝓡 n) (coe : UnitSphere V → V) x).toLinearMap =
        (mvfderiv (𝓡 n) (coe : UnitSphere V → V) y).toLinearMap ∘ₗ
          L.toLinearEquiv.toLinearMap := by
    refine b.toBasis.ext fun i => ?_
    have h2 := hg (some i)
    rw [hcb, hcb'] at h2
    simpa using h2
  exact congrArg (fun A => A u) h1

end UnitSphere

/-! ### The group -/

/-- The linear isometries `g` of the vector space with `q ∘ g = q` on the sphere. -/
def UnitSphere.deckGroup {Y : Type*} (q : UnitSphere V → Y) : Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {g | ∀ y, q (UnitSphere.map g y) = q y}
  mul_mem' {g h} hg hh y := (hg (UnitSphere.map h y)).trans (hh y)
  one_mem' _ := rfl
  inv_mem' {g} hg y := by
    have h1 : UnitSphere.map g (UnitSphere.map g⁻¹ y) = y :=
      Subtype.ext (g.apply_symm_apply y.1)
    exact (hg _).symm.trans (congrArg q h1)

namespace IsLocalRiemannianIsometry

open UnitSphere (deckGroup)

variable {q : UnitSphere V → Z}

omit [IsManifold (𝓡 n) ∞ Z] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x] in
/-- **The group acts freely.** -/
theorem eq_zero_of_mem_deckGroup (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q)
    {g : V ≃ₗᵢ[ℝ] V} (hg : g ∈ deckGroup q) (h1 : g ≠ 1) {v : V} (hv : g v = v) : v = 0 := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  by_contra h0
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  let x : UnitSphere V := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 hn⟩
  have hx : g x.1 = x.1 := by
    change g (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v
    rw [map_smul, hv]
  have hx' : UnitSphere.map g x = x := Subtype.ext hx
  have hgd := (UnitSphere.isLocalRiemannianIsometry_map (n := n) g).mdifferentiableAt x
  -- the derivative of `g` at `x` is the identity
  have h2 : ∀ x' : UnitSphere V, x' = x → ∀ (u' : TangentSpace (𝓡 n) x') (u : TangentSpace (𝓡 n) x),
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q x' u') =
        (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q x u) →
      mvfderiv (𝓡 n) UnitSphere.coe x' u' = mvfderiv (𝓡 n) UnitSphere.coe x u := by
    rintro _ rfl u' u h
    exact congrArg _ (hq.injective_mfderiv _ h)
  have h3 : ∀ u : TangentSpace (𝓡 n) x,
      g (mvfderiv (𝓡 n) UnitSphere.coe x u) = mvfderiv (𝓡 n) UnitSphere.coe x u := fun u => by
    rw [← UnitSphere.mvfderiv_coe_mfderiv_map]
    refine h2 _ hx' _ u ?_
    have h4 : q ∘ UnitSphere.map g = q := funext hg
    have h5 := mfderiv_comp x (hq.mdifferentiableAt (UnitSphere.map g x)) hgd
    have h6 : (mfderiv (𝓡 n) (𝓡 n) (q ∘ UnitSphere.map g) x :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          mfderiv (𝓡 n) (𝓡 n) q x := (Filter.EventuallyEq.of_eq h4).mfderiv_eq
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
      (h5.symm.trans h6)
  refine h1 (LinearIsometryEquiv.ext fun a => ?_)
  obtain ⟨u, hu⟩ := UnitSphere.exists_mvfderiv_coe_eq (n := n) x
    (a := a - (inner ℝ x.1 a : ℝ) • x.1) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, x.norm_coe]
      ring)
  have h4 := h3 u
  rw [hu, map_sub, map_smul, hx, sub_left_inj] at h4
  exact h4

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x] in
/-- The group is finite. -/
theorem finite_deckGroup (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (hn : 0 < n) :
    Finite (deckGroup q) := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have := UnitSphere.connectedSpace (V := V) hn
  obtain ⟨x⟩ : Nonempty (UnitSphere V) := inferInstance
  have : Finite (q ⁻¹' {q x}) := hq.finite_fibre (q x)
  refine Finite.of_injective (fun g : deckGroup q =>
    (⟨UnitSphere.map g.1 x, g.2 x⟩ : q ⁻¹' {q x})) fun g h hgh => ?_
  have h1 : g.1 x.1 = h.1 x.1 := congrArg (fun y => y.1.1) hgh
  have h2 : (h⁻¹ * g).1 x.1 = x.1 := (congrArg h.1.symm h1).trans (h.1.symm_apply_apply x.1)
  by_contra hne
  refine x.coe_ne_zero (hq.eq_zero_of_mem_deckGroup (h⁻¹ * g).2 (fun h3 => hne ?_) h2)
  exact (inv_mul_eq_one.1 (Subtype.ext h3)).symm

variable [IsRiemannianManifold (𝓡 n) Z] [CompleteSpace Z]

/-- **The group acts transitively on the fibres.** -/
theorem exists_mem_deckGroup (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (hn : 0 < n)
    {x y : UnitSphere V} (h : q x = q y) : ∃ g ∈ deckGroup q, UnitSphere.map g x = y := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have := UnitSphere.isRiemannianManifold (V := V) hn
  have key : ∀ (z : Z) (_ : q y = z) (A : TangentSpace (𝓡 n) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) z),
      ∃ L : TangentSpace (𝓡 n) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) y, ∀ u,
        (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q y (L u)) =
          (show EuclideanSpace ℝ (Fin n) from A u) := by
    rintro _ rfl A
    exact ⟨A.trans (hq.tangentEquiv y).symm, fun u => (hq.tangentEquiv y).apply_symm_apply (A u)⟩
  obtain ⟨L, hL⟩ := key _ h.symm (hq.tangentEquiv x)
  obtain ⟨g, hg, hgL⟩ := UnitSphere.exists_linearIsometryEquiv_of_tangent x y L
  have hx : UnitSphere.map g x = y := Subtype.ext hg
  have hgi := UnitSphere.isLocalRiemannianIsometry_map (n := n) g
  have h2 : ∀ y' : UnitSphere V, y' = y → ∀ (u' : TangentSpace (𝓡 n) y') (u : TangentSpace (𝓡 n) y),
      mvfderiv (𝓡 n) UnitSphere.coe y' u' = mvfderiv (𝓡 n) UnitSphere.coe y u →
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q y' u') =
        (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q y u) := by
    rintro _ rfl u' u h
    exact congrArg (fun u => (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q _ u))
      (injective_mvfderiv_subtypeVal_sphere (E := V) (n := n) _ h)
  have h3 : q ∘ UnitSphere.map g = q := by
    refine (hq.comp hgi).eq_of_mfderiv_eq hq (x := x) ((congrArg q hx).trans h.symm) fun u => ?_
    have h5 := mfderiv_comp x (hq.mdifferentiableAt (UnitSphere.map g x)) (hgi.mdifferentiableAt x)
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
      h5).trans ((h2 _ hx _ (L u) ?_).trans (hL u))
    rw [← hgL u]
    exact UnitSphere.mvfderiv_coe_mfderiv_map g x u
  exact ⟨g, congrFun h3, hx⟩

/-- **The distance of the image**: the minimum of the distances of the points of the fibres. -/
theorem dist_eq_iInf (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (hn : 0 < n)
    (x y : UnitSphere V) : dist (q x) (q y) = ⨅ g : deckGroup q, angle x.1 (g.1 y.1) := by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have := UnitSphere.isRiemannianManifold (V := V) hn
  refine le_antisymm (le_ciInf fun g => ?_) ?_
  · rw [← g.2 y]
    exact hq.dist_le x (UnitSphere.map g.1 y)
  · obtain ⟨y', h1, h2⟩ := hq.exists_dist_eq x (q y)
    obtain ⟨g, hg, rfl⟩ := hq.exists_mem_deckGroup hn h1.symm
    rw [← h2]
    exact ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact angle_nonneg _ _⟩ (⟨g, hg⟩ : deckGroup q)

end IsLocalRiemannianIsometry

/-! ### The theorem -/

/-- **The theorem of Killing and Hopf for curvature `1`**: a complete connected Riemannian manifold
of dimension `m ≥ 2` with sectional curvature `1` is the quotient of the unit sphere by a finite
group of linear isometries that acts freely, and the projection is a local isometry. The manifold
need not be assumed compact, and it is connected because its distance is the Riemannian one. -/
theorem HasCurvatureOne.exists_isFreeQuotient {m : ℕ} (hm : 2 ≤ m) {Z : Type w} [MetricSpace Z]
    [CompleteSpace Z] [Nonempty Z] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z]
    [IsManifold (𝓡 m) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z]
    (hZ : HasCurvatureOne m Z) :
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))))
      (q : RoundSphere m → Z), Finite Γ ∧ IsFreeQuotient Γ q ∧
        IsLocalRiemannianIsometry (𝓡 m) (𝓡 m) q := by
  have hm0 : 0 < m := by omega
  have := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin (m + 1))) hm0
  have := UnitSphere.connectedSpace (V := EuclideanSpace ℝ (Fin (m + 1))) hm0
  obtain ⟨q, hq⟩ := hZ.exists_isLocalRiemannianIsometry (EuclideanSpace ℝ (Fin (m + 1))) hm
  exact ⟨UnitSphere.deckGroup q, q, hq.finite_deckGroup hm0,
    ⟨fun g hg h1 v hv => hq.eq_zero_of_mem_deckGroup hg h1 hv, hq.surjective,
      hq.dist_eq_iInf hm0⟩, hq⟩

/-- **The theorem of Killing and Hopf** for closed manifolds of curvature `1`, in every
dimension. -/
theorem killingHopfSphere (m : ℕ) : KillingHopfSphere m := by
  intro Z _ _ _ _ _ _ _ _ hm hZ
  exact hZ.exists_isFreeQuotient hm

/-- The volume of a closed manifold of curvature `1` is the volume of the sphere divided by a
natural number. -/
theorem HasCurvatureOne.exists_linkRatio_eq {m : ℕ} (hm : 2 ≤ m) {Z : Type} [MetricSpace Z]
    [CompleteSpace Z] [Nonempty Z] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z]
    [IsManifold (𝓡 m) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z] [MeasurableSpace Z]
    [BorelSpace Z] (hZ : HasCurvatureOne m Z) :
    ∃ k : ℕ, 0 < k ∧ linkRatio m Z = (k : ℝ)⁻¹ := by
  obtain ⟨Γ, q, hΓ, hq, -⟩ := hZ.exists_isFreeQuotient hm
  exact ⟨Nat.card Γ, Nat.card_pos, hq.linkRatio_eq (by omega)⟩

/-- Example: the hypotheses hold for the sphere itself, for every dimension `m ≥ 2`. -/
example {m : ℕ} (hm : 2 ≤ m) : ∃ k : ℕ, 0 < k ∧ linkRatio m (RoundSphere m) = (k : ℝ)⁻¹ := by
  have := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (by omega)
  have := UnitSphere.connectedSpace (V := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (by omega)
  exact (hasCurvatureOne_roundSphere m).exists_linkRatio_eq hm

end
