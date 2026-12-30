/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Bidegree
import Geomlib.Manifold.L2.FibreLp
import Geomlib.Manifold.L2.Space
import Geomlib.Manifold.Riemannian.Product
import Geomlib.Operators.Curry

/-!
# `L²` forms on a product of Riemannian manifolds

Let `N × M` have the product metric (`IsProdMetric`) and the product `ν × μ` of two locally Haar
measures. A form of degree `n` on `N × M` has a component of bidegree `(q, p)` for `q + p = n`: a
form of degree `q` on `N`, whose value at `y` is a form of degree `p` on `M`. All components
together give an isometry

`L²(N × M, Λⁿ; F) = ⨁_{q + p = n} L²(N, Λ^q; L²(M, Λ^p; F))`.

The norm on the right side is the sum of the squares, without a factor.

## Main definitions

* `formBidegree h ω y x`: the component of bidegree `(q, p)` of a form `ω` on `N × M`; the vectors
  of `N` come first.
* `LpForm.prodEquiv`: the isometry.
* `lpProdEquiv`: the same for functions on a product of measure spaces with values in the
  alternating maps on `W ⊕ V`.

## Main statement

* `LpForm.coeFn_prodEquiv`: the components of `prodEquiv u` are the components of `u`, almost
  everywhere.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### The two parts of a Euclidean space -/

section split

variable {U W V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inclusion of the first summand of `U = W ⊕ V`. -/
noncomputable def splitInl (K : U ≃ₗᵢ[ℝ] WithLp 2 (W × V)) : W →ₗᵢ[ℝ] U where
  toFun b := K.symm (WithLp.toLp 2 (b, 0))
  map_add' b b' := by rw [← map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' c b := by
    rw [RingHom.id_apply, ← map_smul, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  norm_map' b := by
    refine (K.symm.norm_map _).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- The inclusion of the second summand of `U = W ⊕ V`. -/
noncomputable def splitInr (K : U ≃ₗᵢ[ℝ] WithLp 2 (W × V)) : V →ₗᵢ[ℝ] U where
  toFun a := K.symm (WithLp.toLp 2 (0, a))
  map_add' b b' := by rw [← map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' c b := by
    rw [RingHom.id_apply, ← map_smul, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  norm_map' b := by
    refine (K.symm.norm_map _).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp

variable (K : U ≃ₗᵢ[ℝ] WithLp 2 (W × V))

theorem inner_splitInl_splitInr (b : W) (a : V) : ⟪splitInl K b, splitInr K a⟫_ℝ = 0 := by
  refine (K.symm.inner_map_map _ _).trans ?_
  rw [WithLp.prod_inner_apply]
  simp

theorem exists_eq_splitInl_add_splitInr (u : U) : ∃ b a, u = splitInl K b + splitInr K a := by
  refine ⟨(K u).fst, (K u).snd, ?_⟩
  refine (K.symm_apply_apply u).symm.trans ((congrArg K.symm ?_).trans (map_add K.symm _ _))
  exact WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)

end split

/-! ### Functions on a product of measure spaces with values in forms on an orthogonal sum -/

section functions

variable {U V W F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure Y}
  {μ : Measure X} [SigmaFinite ν] [SigmaFinite μ]

variable (𝕜 F n ν μ) in
/-- `L²` functions on `Y × X` with values in the forms on `U = W ⊕ V` are families of `L²` functions
on `Y` with values in the forms on `W` with values in the `L²` functions on `X` with values in the
forms on `V`. -/
noncomputable def lpProdEquiv (K : U ≃ₗᵢ[ℝ] WithLp 2 (W × V)) :
    Lp (FormFibre U F n) 2 (ν.prod μ) ≃ₗᵢ[𝕜] PiLp 2 fun x : Finset.antidiagonal n =>
      Lp (FormFibre W (Lp (FormFibre V F x.1.2) 2 μ) x.1.1) 2 ν :=
  ((lpMapEquiv (ν.prod μ) 2 (fibreBidegreeEquiv F n 𝕜 (splitInl K) (splitInr K)
      (inner_splitInl_splitInr K) (exists_eq_splitInl_add_splitInr K))).trans
    (lpPiEquiv 𝕜 (ν.prod μ) _)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun x =>
      (Lp.curry 𝕜 (FormFibre W (FormFibre V F x.1.2) x.1.1) ν μ).trans
        (lpMapEquiv ν 2 (lpFormEquiv 𝕜 μ W (FormFibre V F x.1.2) x.1.1)))

theorem coeFn_lpProdEquiv (K : U ≃ₗᵢ[ℝ] WithLp 2 (W × V))
    (f : Lp (FormFibre U F n) 2 (ν.prod μ)) (x : Finset.antidiagonal n) :
    ∀ᵐ y ∂ν, ∀ b : Fin x.1.1 → W, ∀ᵐ m ∂μ,
      FormFibre.equivL W _ _ (lpProdEquiv F n 𝕜 ν μ K f x y) b m =
        fibreBidegree (splitInl K) (splitInr K) (Finset.mem_antidiagonal.1 x.2) (f (y, m)) b := by
  let T := fibreBidegreeEquiv F n 𝕜 (splitInl K) (splitInr K) (inner_splitInl_splitInr K)
    (exists_eq_splitInl_add_splitInr K)
  let g := lpMapEquiv (ν.prod μ) 2 T f
  let u := lpPiEquiv 𝕜 (ν.prod μ) _ g x
  have h1 : u =ᵐ[ν.prod μ] fun z => T (f z) x := by
    filter_upwards [coeFn_lpPiEquiv (𝕜 := 𝕜) g x, coeFn_lpMapEquiv T f] with z h1 h2
    exact h1.trans (congrArg (fun v => v x) h2)
  filter_upwards [Lp.coeFn_curry_of_ae_eq (𝕜 := 𝕜) h1,
    coeFn_lpMapEquiv (p := 2) (lpFormEquiv 𝕜 μ W (FormFibre V F x.1.2) x.1.1)
      (Lp.curry 𝕜 _ ν μ u)] with y h2 h3 b
  filter_upwards [h2, coeFn_lpFormEquiv (𝕜 := 𝕜) (Lp.curry 𝕜 _ ν μ u y) b] with m h4 h5
  refine Eq.trans ?_ (h5.trans ?_)
  · exact congrArg (fun α : FormFibre W (Lp (FormFibre V F x.1.2) 2 μ) x.1.1 =>
      FormFibre.equivL W _ _ α b m) h3
  · exact congrArg (fun α : FormFibre W (FormFibre V F x.1.2) x.1.1 =>
      FormFibre.equivL W _ _ α b) h4

end functions

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] {n p q : ℕ}

variable [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The component of bidegree `(q, p)` of a form on `N × M`, as a form on `T_y N` with values in the
forms on `T_x M`. -/
noncomputable def formBidegree [NormedSpace ℝ F] (h : q + p = n)
    (ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F) (y : N) (x : M) :
    TangentSpace J y [⋀^Fin q]→L[ℝ] TangentSpace I x [⋀^Fin p]→L[ℝ] F :=
  (ω (y, x)).bidegree (ContinuousLinearMap.inl ℝ E' E : TangentSpace J y →L[ℝ] E' × E)
    (ContinuousLinearMap.inr ℝ E' E : TangentSpace I x →L[ℝ] E' × E) h

theorem formBidegree_apply [NormedSpace ℝ F] (h : q + p = n)
    (ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F) (y : N) (x : M)
    (b : Fin q → TangentSpace J y) (a : Fin p → TangentSpace I x) : formBidegree h ω y x b a =
      ω (y, x) fun k => Fin.append (fun l => (show TangentSpace (J.prod I) (y, x) from
        ((b l, 0) : E' × E))) (fun l => (show TangentSpace (J.prod I) (y, x) from
          ((0, a l) : E' × E))) (Fin.cast h.symm k) :=
  ContinuousAlternatingMap.bidegree_apply_apply _ _ _ _ _ _

variable [FiniteDimensional ℝ E'] [MeasurableSpace N] [BorelSpace N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N]
  [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]
  [InnerProductSpace ℝ F]

theorem MeasurableFrame.prod_iso_splitInl (hg : IsProdMetric J N I M)
    (K : EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (L' : MeasurableFrame J N) (L : MeasurableFrame I M) (z : N × M)
    (b : EuclideanSpace ℝ (Fin (finrank ℝ E'))) :
    (MeasurableFrame.prod hg K L' L).iso z (splitInl K b) = ((L'.iso z.1 b, 0) : E' × E) := by
  have h : K (splitInl K b) = WithLp.toLp 2 (b, 0) := K.apply_symm_apply _
  exact Prod.ext (congrArg (fun u => L'.iso z.1 (WithLp.fst u)) h)
    ((congrArg (fun u => L.iso z.2 (WithLp.snd u)) h).trans (map_zero (L.iso z.2)))

theorem MeasurableFrame.prod_iso_splitInr (hg : IsProdMetric J N I M)
    (K : EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (L' : MeasurableFrame J N) (L : MeasurableFrame I M) (z : N × M)
    (a : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    (MeasurableFrame.prod hg K L' L).iso z (splitInr K a) = ((0, L.iso z.2 a) : E' × E) := by
  have h : K (splitInr K a) = WithLp.toLp 2 (0, a) := K.apply_symm_apply _
  exact Prod.ext ((congrArg (fun u => L'.iso z.1 (WithLp.fst u)) h).trans (map_zero (L'.iso z.1)))
    (congrArg (fun u => L.iso z.2 (WithLp.snd u)) h)

/-- The components in the product of two frames. -/
theorem MeasurableFrame.fibreBidegree_inFrame_prod (hg : IsProdMetric J N I M)
    (K : EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (L' : MeasurableFrame J N) (L : MeasurableFrame I M) (h : q + p = n)
    (ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F) (y : N) (x : M)
    (b : Fin q → EuclideanSpace ℝ (Fin (finrank ℝ E'))) :
    fibreBidegree (splitInl K) (splitInr K) h
        ((MeasurableFrame.prod hg K L' L).inFrame ω (y, x)) b =
      ((formBidegree h ω y x fun l => L'.iso y (b l)).compContinuousLinearMap
        ((L.iso x).toContinuousLinearEquiv : _ →L[ℝ] TangentSpace I x)) := by
  refine (fibreBidegree_apply _ _ _ _ _).trans (ContinuousAlternatingMap.ext fun a => ?_)
  refine (ContinuousAlternatingMap.bidegree_apply_apply _ _ _ _ _ _).trans
    (Eq.trans ?_ (formBidegree_apply h ω y x _ _).symm)
  have h1 (k : Fin (q + p)) : (MeasurableFrame.prod hg K L' L).iso (y, x)
      (Fin.append (fun l => splitInl K (b l)) (fun l => splitInr K (a l)) k) =
      Fin.append (fun l => (show TangentSpace (J.prod I) (y, x) from
        ((L'.iso y (b l), 0) : E' × E))) (fun l => (show TangentSpace (J.prod I) (y, x) from
          ((0, L.iso x (a l)) : E' × E))) k := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · rw [Fin.append_left, Fin.append_left]
      exact MeasurableFrame.prod_iso_splitInl hg K L' L (y, x) (b l)
    · rw [Fin.append_right, Fin.append_right]
      exact MeasurableFrame.prod_iso_splitInr hg K L' L (y, x) (a l)
  exact congrArg (ω (y, x)) (funext fun k => h1 (Fin.cast h.symm k))

variable [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle (E' × E) (fun z : N × M => TangentSpace (J.prod I) z)]
  [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {ν : Measure N} {μ : Measure M} {O : Set N} {B : Set M}

namespace LpForm

section aux

variable [SigmaFinite ν] [SigmaFinite μ]

variable (F n 𝕜 ν μ) in
/-- The isometry `prodEquiv`, for given frames. -/
noncomputable def prodEquivAux (hg : IsProdMetric J N I M)
    (K : EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (L' : MeasurableFrame J N) (L : MeasurableFrame I M) :
    LpForm (J.prod I) F n 2 (ν.prod μ) ≃ₗᵢ[𝕜]
      PiLp 2 fun x : Finset.antidiagonal n => LpForm J (LpForm I F x.1.2 2 μ) x.1.1 2 ν :=
  ((frameIsometry 𝕜 (MeasurableFrame.prod hg K L' L)).trans (lpProdEquiv F n 𝕜 ν μ K)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun x =>
      (lpMapEquiv ν 2 (fibreMapEquiv (EuclideanSpace ℝ (Fin (finrank ℝ E'))) x.1.1
        (frameIsometry (I := I) (F := F) (n := x.1.2) (p := 2) (μ := μ) 𝕜 L).symm)).trans
        (frameIsometry 𝕜 L').symm)

theorem coeFn_prodEquivAux (hg : IsProdMetric J N I M)
    (K : EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (L' : MeasurableFrame J N) (L : MeasurableFrame I M)
    (u : LpForm (J.prod I) F n 2 (ν.prod μ)) (x : Finset.antidiagonal n) :
    ∀ᵐ y ∂ν, ∀ b : Fin x.1.1 → TangentSpace J y, ∀ᵐ m ∂μ,
      (prodEquivAux F n 𝕜 ν μ hg K L' L u x y b : LpForm I F x.1.2 2 μ) m =
        formBidegree (Finset.mem_antidiagonal.1 x.2) u y m b := by
  let f := frameIsometry 𝕜 (MeasurableFrame.prod hg K L' L) u
  let v := lpProdEquiv F n 𝕜 ν μ K f x
  have h1 := Measure.ae_ae_of_ae_prod (coeFn_frameIsometry 𝕜 (MeasurableFrame.prod hg K L' L) u)
  let S := fibreMapEquiv (EuclideanSpace ℝ (Fin (finrank ℝ E'))) x.1.1
    (frameIsometry (I := I) (F := F) (n := x.1.2) (p := 2) (μ := μ) 𝕜 L).symm
  have h2 := coeFn_frameIsometry 𝕜 L' (prodEquivAux F n 𝕜 ν μ hg K L' L u x)
  have h3 : frameIsometry 𝕜 L' (prodEquivAux F n 𝕜 ν μ hg K L' L u x) = lpMapEquiv ν 2 S v :=
    (frameIsometry 𝕜 L').apply_symm_apply _
  rw [h3] at h2
  filter_upwards [h1, h2, coeFn_lpMapEquiv S v, coeFn_lpProdEquiv (𝕜 := 𝕜) K f x]
    with y h4 h5 h6 h7 b
  let b₀ : Fin x.1.1 → EuclideanSpace ℝ (Fin (finrank ℝ E')) := fun l => (L'.iso y).symm (b l)
  have hb : (fun l => L'.iso y (b₀ l)) = b := funext fun l => (L'.iso y).apply_symm_apply (b l)
  -- the value at `b` in the two frames
  let w : Lp (FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F x.1.2) 2 μ :=
    FormFibre.equivL _ _ _ (v y) b₀
  let θ : LpForm I F x.1.2 2 μ := prodEquivAux F n 𝕜 ν μ hg K L' L u x y b
  have h8 : frameIsometry 𝕜 L θ = w := by
    have h9 : θ = (frameIsometry 𝕜 L).symm w := by
      have h10 := congrArg (fun α : FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E')))
        (LpForm I F x.1.2 2 μ) x.1.1 => FormFibre.equivL _ _ _ α b₀) (h5.symm.trans h6)
      exact (congrArg (prodEquivAux F n 𝕜 ν μ hg K L' L u x y) hb).symm.trans h10
    rw [h9, LinearIsometryEquiv.apply_symm_apply]
  have h9 := coeFn_frameIsometry 𝕜 L θ
  rw [h8] at h9
  filter_upwards [h4, h9, h7 b₀] with m h10 h11 h12
  have h13 := h12.trans ((congrArg (fun α : FormFibre _ F n => fibreBidegree (splitInl K)
    (splitInr K) (Finset.mem_antidiagonal.1 x.2) α b₀) h10).trans
      (MeasurableFrame.fibreBidegree_inFrame_prod hg K L' L _ u y m b₀))
  rw [hb] at h13
  refine ContinuousAlternatingMap.ext fun a => ?_
  have ha : (fun l => L.iso m ((L.iso m).symm (a l))) = a :=
    funext fun l => (L.iso m).apply_symm_apply (a l)
  have h14 := congrArg (fun α : EuclideanSpace ℝ (Fin (finrank ℝ E)) [⋀^Fin x.1.2]→L[ℝ] F =>
    α fun l => (L.iso m).symm (a l)) (h11.symm.trans h13)
  exact (congrArg (θ m) ha).symm.trans (h14.trans (congrArg
    (formBidegree (Finset.mem_antidiagonal.1 x.2) u y m b) ha))

end aux

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E]

variable (F n 𝕜) in
/-- **`L²` forms on `N × M` are `L²` forms on `N` with values in the `L²` forms on `M`**: the family
of the components of all bidegrees `(q, p)` with `q + p = n`. This is an isometry for the product
metric and the product measure. -/
noncomputable def prodEquiv (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) : LpForm (J.prod I) F n 2 (ν.prod μ) ≃ₗᵢ[𝕜]
      PiLp 2 fun x : Finset.antidiagonal n => LpForm J (LpForm I F x.1.2 2 μ) x.1.1 2 ν :=
  have := hν.sigmaFinite
  have := hμ.sigmaFinite
  prodEquivAux F n 𝕜 ν μ hg (exists_euclidean_prod E' E).some nonempty_measurableFrame.some
    nonempty_measurableFrame.some

/-- **The meaning of `prodEquiv`**: for almost every `y` and all tangent vectors `b₁, …, b_q` of `N`
at `y`, the component at `y` and `b` is the form `x ↦ u (y, x) (b₁, …, b_q, ⬝, …, ⬝)` on `M`. -/
theorem coeFn_prodEquiv (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (u : LpForm (J.prod I) F n 2 (ν.prod μ))
    (x : Finset.antidiagonal n) : ∀ᵐ y ∂ν, ∀ b : Fin x.1.1 → TangentSpace J y, ∀ᵐ m ∂μ,
      (prodEquiv F n 𝕜 hg hν hμ u x y b : LpForm I F x.1.2 2 μ) m =
        formBidegree (Finset.mem_antidiagonal.1 x.2) u y m b := by
  have := hν.sigmaFinite
  have := hμ.sigmaFinite
  exact coeFn_prodEquivAux hg _ _ _ u x

end LpForm
