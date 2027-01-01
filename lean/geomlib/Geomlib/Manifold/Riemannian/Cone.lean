/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConeHolonomy
import Geomlib.Manifold.Riemannian.ConeMetric
import Geomlib.Manifold.Riemannian.ProductCurvature

/-!
# The cone over a Riemannian manifold

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

`Z` is a manifold with a Riemannian metric `g_Z`. Outside `ℝᵏ × {o}` the product of `ℝᵏ` and the
metric cone over `Z` is the manifold `ℝᵏ × ℝ × Z` with the metric `da² + e²ᵗ (dt² + g_Z)`, where
`r = exp t`. Here are its existence, its Levi-Civita connection, and the parallel fields along the
curves in the slice `r = 1`.

## Main definitions

* `coneField I α σ Y`: the vector field `(α, σ, Y)` on `ℝᵏ × ℝ × Z`, `α` and `σ` constant.

## Main statements

* `contMDiffAt_bilin_of_forall`: a field of bilinear forms is smooth if its values on smooth vector
  fields are smooth; the manifold may have a boundary.
* `exists_isConeMetric`: the metric exists and is smooth.
* `IsConeMetric.leviCivitaConnection_coneField`: the connection, `∇_{(α, σ, X)} (α', σ', Y) =
  (0, σ σ' - ⟪X, Y⟫, σ Y + σ' X + ∇ᶻ_X Y)`.
* `IsConeParallelOn.isParallelOn`: the equations `f' = ⟪c', X⟫`, `∇ᶻ_{c'} X = - f c'` are the
  equations of the parallel fields `α + f ∂ᵣ + X / r` along the curve `(a, 0, c)`.
-/

open Set Filter Bundle Manifold CovariantDerivative VectorField
open scoped Topology Manifold ContDiff

noncomputable section

/-! ### Smooth fields of bilinear forms -/

section criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A field of bilinear forms on the tangent spaces is smooth** if its values on vector fields
that are smooth at `x₀` are smooth at `x₀`. The manifold may have a boundary. -/
theorem contMDiffAt_bilin_of_forall {b : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x₀ : M} (h : ∀ X Y : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% X) x₀ →
      CMDiffAt ∞ (T% Y) x₀ → CMDiffAt ∞ (fun x => b x (X x) (Y x)) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (b x)) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) x₀ with he
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  -- the vector fields that are constant in the trivialization
  let S (u : E) (x : M) : TangentSpace I x := e.symm x u
  have hS : ∀ u, CMDiffAt ∞ (T% (S u)) x₀ := fun u => by
    have h1 := FiberBundle.contMDiffAt_extend (k := ∞) I E (x := x₀) (S u x₀)
    have h2 : FiberBundle.extend E (S u x₀) = S u := by
      funext x
      exact congrArg (fun p : M × E => e.symm x p.2) (e.apply_mk_symm hmem u)
    rwa [h2] at h1
  -- a bilinear form is the sum of its values on a basis
  let a := Module.finBasis ℝ E
  let ℓ i : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (a.coord i)
  have hℓ : ∀ B : E →L[ℝ] E →L[ℝ] ℝ, B = ∑ i, ∑ j, B (a i) (a j) • (ℓ i).smulRight (ℓ j) := by
    intro B
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
    have h1 : B u w = ∑ i, ∑ j, a.repr u i * (a.repr w j * B (a i) (a j)) := by
      conv_lhs => rw [← a.sum_repr u, ← a.sum_repr w]
      rw [map_sum, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [-Module.Basis.sum_repr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp [ℓ, mul_comm, mul_left_comm]
  have h1 : CMDiffAt ∞ (fun x => ∑ i, ∑ j, (b x (S (a i) x) (S (a j) x)) •
      ((ℓ i).smulRight (ℓ j) : E →L[ℝ] E →L[ℝ] ℝ)) x₀ :=
    ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      (h _ _ (hS _) (hS _)).smul contMDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hmem] with x hx
  refine (hℓ _).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  refine (inCoordinates_apply_eq₂ (E₁ := (TangentSpace I : M → Type _))
    (E₂ := (TangentSpace I : M → Type _)) (E₃ := Bundle.Trivial M ℝ) hx hx (mem_univ _)).trans ?_
  exact LinearMap.congr_fun (Bundle.Trivial.linearMapAt_trivialization ℝ M ℝ x) _

end criterion

/-! ### Components of vector fields on a product -/

section components

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g : M → M₁ × M₂} {X : ∀ x, TangentSpace (I₁.prod I₂) (g x)} {x : M}

/-- The first component of a smooth vector field on a product is smooth. -/
theorem contMDiffAt_fst_tangentBundle
    (hX : CMDiffAt ∞ (fun x => (⟨g x, X x⟩ : TangentBundle (I₁.prod I₂) (M₁ × M₂))) x) :
    CMDiffAt ∞ (fun x => (⟨(g x).1, (X x).1⟩ : TangentBundle I₁ M₁)) x := by
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by simp)
  exact ((contMDiff_equivTangentBundleProd (n := ∞) (I := I₁) (M := M₁) (I' := I₂)
    (M' := M₂)).contMDiffAt.comp x hX).fst

/-- The second component of a smooth vector field on a product is smooth. -/
theorem contMDiffAt_snd_tangentBundle
    (hX : CMDiffAt ∞ (fun x => (⟨g x, X x⟩ : TangentBundle (I₁.prod I₂) (M₁ × M₂))) x) :
    CMDiffAt ∞ (fun x => (⟨(g x).2, (X x).2⟩ : TangentBundle I₂ M₂)) x := by
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by simp)
  exact ((contMDiff_equivTangentBundleProd (n := ∞) (I := I₁) (M := M₁) (I' := I₂)
    (M' := M₂)).contMDiffAt.comp x hX).snd

end components

/-! ### The cone as a Riemannian manifold -/

section cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)]

variable (I Z) in
/-- **The metric of the cone** `ℝᵏ × C(Z)` outside `ℝᵏ × {o}` exists and is smooth. -/
theorem exists_isConeMetric (k : ℕ) :
    ∃ (_ : RiemannianBundle fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
        TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q)
      (_ : IsContMDiffRiemannianBundle ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) ∞
        (EuclideanSpace ℝ (Fin k) × ℝ × E) fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
          TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q), IsConeMetric (Z := Z) I k := by
  let V := EuclideanSpace ℝ (Fin k) × ℝ × E
  let p₁ : V →L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearMap.fst ℝ _ _
  let p₂ : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let p₃ : V →L[ℝ] E := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let b (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) : V →L[ℝ] V →L[ℝ] ℝ :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin k))).bilinearComp p₁ p₁ +
      Real.exp (2 * q.2.1) • ((innerSL ℝ (E := ℝ)).bilinearComp p₂ p₂ +
        (innerSL ℝ (E := TangentSpace I q.2.2)).bilinearComp p₃ p₃)
  have hb (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) (u w : V) : b q u w =
      inner ℝ u.1 w.1 + Real.exp (2 * q.2.1) * (u.2.1 * w.2.1 +
        inner ℝ (show TangentSpace I q.2.2 from u.2.2) (show TangentSpace I q.2.2 from w.2.2)) := by
    rw [mul_comm u.2.1]
    rfl
  have hsymm (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) (u w : V) : b q u w = b q w u := by
    rw [hb, hb, mul_comm u.2.1, real_inner_comm, real_inner_comm (_ : TangentSpace I q.2.2)]
  have hpos (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) (v : V) (hv : v ≠ 0) : 0 < b q v v := by
    rw [hb]
    have h0 : 0 ≤ (inner ℝ v.1 v.1 : ℝ) := real_inner_self_nonneg
    have h1 : 0 ≤ v.2.1 * v.2.1 := mul_self_nonneg _
    have h2 : 0 ≤ (inner ℝ (show TangentSpace I q.2.2 from v.2.2)
      (show TangentSpace I q.2.2 from v.2.2) : ℝ) := real_inner_self_nonneg
    have h3 := Real.exp_pos (2 * q.2.1)
    refine lt_of_le_of_ne (add_nonneg h0 (mul_nonneg h3.le (add_nonneg h1 h2))) fun h => hv ?_
    have h4 := (add_eq_zero_iff_of_nonneg h0 (mul_nonneg h3.le (add_nonneg h1 h2))).1 h.symm
    have h5 := (add_eq_zero_iff_of_nonneg h1 h2).1 ((mul_eq_zero.1 h4.2).resolve_left h3.ne')
    exact Prod.ext (inner_self_eq_zero.1 h4.1)
      (Prod.ext (mul_self_eq_zero.1 h5.1)
        ((inner_self_eq_zero (𝕜 := ℝ) (E := TangentSpace I q.2.2)).1 h5.2))
  let G : ContMDiffRiemannianMetric ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) ∞ V
      (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z => TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q) :=
    { inner := b
      symm := hsymm
      pos := hpos
      isVonNBounded := fun q => ContinuousLinearMap.isVonNBounded_of_pos (b q) (hpos q)
      contMDiff := fun q => by
        refine contMDiffAt_bilin_of_forall fun X Y hX hY => ?_
        have h1 := contMDiffAt_fst_tangentBundle hX
        have h2 := contMDiffAt_fst_tangentBundle hY
        have h3 := contMDiffAt_snd_tangentBundle hX
        have h4 := contMDiffAt_snd_tangentBundle hY
        have h5 := ContMDiffAt.inner_bundle (F := EuclideanSpace ℝ (Fin k)) h1 h2
        have h6 := ContMDiffAt.inner_bundle (F := ℝ) (E := fun t : ℝ => TangentSpace 𝓘(ℝ, ℝ) t)
          (contMDiffAt_fst_tangentBundle h3) (contMDiffAt_fst_tangentBundle h4)
        have h7 := ContMDiffAt.inner_bundle (F := E) (E := fun z : Z => TangentSpace I z)
          (contMDiffAt_snd_tangentBundle h3) (contMDiffAt_snd_tangentBundle h4)
        have h8 : ContMDiffAt ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
            (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z => Real.exp (2 * q.2.1)) q := by
          have h9 : ContDiff ℝ ∞ fun t : ℝ => Real.exp (2 * t) := by fun_prop
          exact h9.contMDiff.contMDiffAt.comp q
            ((contMDiffAt_fst (I := 𝓘(ℝ, ℝ)) (J := I)).comp q contMDiffAt_snd)
        exact h5.add (h8.mul (h6.add h7)) }
  let g : RiemannianBundle fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
    TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q := ⟨G.toRiemannianMetric⟩
  exact ⟨g, ⟨G.inner, G.contMDiff, fun _ _ _ => rfl⟩, fun q α α' σ σ' w w' => hb q _ _⟩

/-- The vector field `(α, σ, Y)` on `ℝᵏ × ℝ × Z`, where `α` and `σ` are constant. -/
def coneField (I : ModelWithCorners ℝ E H) {k : ℕ} (α : EuclideanSpace ℝ (Fin k)) (σ : ℝ)
    (Y : Π z : Z, TangentSpace I z) (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) :
    TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q :=
  ((α, σ, Y q.2.2) : EuclideanSpace ℝ (Fin k) × ℝ × E)

variable {k : ℕ} {q : EuclideanSpace ℝ (Fin k) × ℝ × Z} {X Y : Π z : Z, TangentSpace I z}

/-- The constant vector field on a vector space. -/
private def constField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) (x : V) :
    TangentSpace 𝓘(ℝ, V) x := v

/-- A constant field is smooth. -/
private theorem contMDiff_constField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    CMDiff ∞ (T% (constField v)) :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

/-- Constant fields commute. -/
private theorem mlieBracket_constField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v w : V) : mlieBracket 𝓘(ℝ, V) (constField v) (constField w) = constField 0 := by
  funext x
  have h : lieBracket ℝ (fun _ : V => v) (fun _ => w) x = 0 := by
    rw [lieBracket_eq]
    simp
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact (congrFun lieBracketWithin_univ x).trans h

omit [IsManifold I ∞ Z] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- The field of the cone as a field on a product. -/
private theorem coneField_eq (α : EuclideanSpace ℝ (Fin k)) (σ : ℝ)
    (Y : Π z : Z, TangentSpace I z) :
    coneField I α σ Y = prodField (𝓡 k) (𝓘(ℝ, ℝ).prod I) (constField α)
      (prodField 𝓘(ℝ, ℝ) I (constField σ) Y) := rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- The field `(α, σ, Y)` is smooth where `Y` is smooth. -/
theorem contMDiffAt_coneField (α : EuclideanSpace ℝ (Fin k)) (σ : ℝ)
    (hY : CMDiffAt ∞ (T% Y) q.2.2) : CMDiffAt ∞ (T% (coneField I α σ Y)) q :=
  contMDiffAt_prodField (contMDiff_constField α _)
    (contMDiffAt_prodField (contMDiff_constField σ _) hY)

omit [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- The Lie bracket of the fields `(α, σ, X)` and `(α', σ', Y)` is `(0, 0, [X, Y])`. -/
theorem mlieBracket_coneField (α α' : EuclideanSpace ℝ (Fin k)) (σ σ' : ℝ)
    (hX : CMDiffAt ∞ (T% X) q.2.2) (hY : CMDiffAt ∞ (T% Y) q.2.2) :
    mlieBracket ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) (coneField I α σ X) (coneField I α' σ' Y) q =
      coneField I 0 0 (mlieBracket I X Y) q := by
  rw [coneField_eq, coneField_eq, mlieBracket_prodField (contMDiff_constField α _)
    (contMDiff_constField α' _) (contMDiffAt_prodField (contMDiff_constField σ _) hX)
    (contMDiffAt_prodField (contMDiff_constField σ' _) hY), mlieBracket_constField, coneField_eq]
  refine congrArg (fun v : ℝ × E => ((0, v) : EuclideanSpace ℝ (Fin k) × ℝ × E)) ?_
  exact (mlieBracket_prodField (contMDiff_constField σ _) (contMDiff_constField σ' _) hX hY).trans
    (by rw [mlieBracket_constField])

variable [RiemannianBundle fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
  TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q]

namespace IsConeMetric

omit [IsManifold I ∞ Z] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- The scalar product of two fields of the cone. -/
theorem inner_coneField (h : IsConeMetric (Z := Z) I k) (α α' : EuclideanSpace ℝ (Fin k))
    (σ σ' : ℝ) (q : EuclideanSpace ℝ (Fin k) × ℝ × Z) :
    (inner ℝ (coneField I α σ X q) (coneField I α' σ' Y q) : ℝ) =
      inner ℝ α α' + Real.exp (2 * q.2.1) * (σ * σ' + inner ℝ (X q.2.2) (Y q.2.2)) :=
  h q _ _ _ _ _ _

omit [FiniteDimensional ℝ E] in
/-- The derivative of the scalar product of two fields `(α, σ, X)`, `(α', σ', Y)`. -/
theorem mvfderiv_inner_coneField (h : IsConeMetric (Z := Z) I k) (α α' : EuclideanSpace ℝ (Fin k))
    (σ σ' : ℝ) (hX : CMDiffAt ∞ (T% X) q.2.2) (hY : CMDiffAt ∞ (T% Y) q.2.2)
    (u : TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q) :
    mvfderiv ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
        (inner ℝ (coneField I α σ X q) (coneField I α' σ' Y q) : ℝ)) q u =
      Real.exp (2 * q.2.1) * (2 * u.2.1 * (σ * σ' + inner ℝ (X q.2.2) (Y q.2.2)) +
        mvfderiv I (fun z => (inner ℝ (X z) (Y z) : ℝ)) q.2.2 u.2.2) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => (inner ℝ (X z) (Y z) : ℝ)) q.2.2 :=
    MDifferentiableAt.inner_bundle (mdiffAt_vectorField hX) (mdiffAt_vectorField hY)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * q.2.1) * 2) q.2.1 := by
    simpa using ((hasDerivAt_id q.2.1).const_mul 2).exp
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => Real.exp (2 * t)) q.2.1 :=
    h2.differentiableAt.mdifferentiableAt
  have h4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Z => Real.exp (2 * p.1)) q.2 := h3.comp q.2 mdifferentiableAt_fst
  have h5 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Z => (inner ℝ (X p.2) (Y p.2) : ℝ)) q.2 := h1.comp q.2 mdifferentiableAt_snd
  have h6 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Z => σ * σ' + (inner ℝ (X p.2) (Y p.2) : ℝ)) q.2 :=
    mdifferentiableAt_const.add h5
  have h7 : (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
      (inner ℝ (coneField I α σ X q) (coneField I α' σ' Y q) : ℝ)) = fun q =>
      (fun p : ℝ × Z => inner ℝ α α' + Real.exp (2 * p.1) *
        (σ * σ' + inner ℝ (X p.2) (Y p.2))) q.2 :=
    funext fun q => h.inner_coneField α α' σ σ' q
  have h8 : mvfderiv 𝓘(ℝ, ℝ) (fun t : ℝ => Real.exp (2 * t)) q.2.1 u.2.1 =
      u.2.1 * (Real.exp (2 * q.2.1) * 2) := by
    rw [mvfderiv_eq_fderiv, h2.hasFDerivAt.fderiv]
    rfl
  have h10 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (fun p : ℝ × Z =>
      Real.exp (2 * p.1) * (σ * σ' + inner ℝ (X p.2) (Y p.2))) q.2 := h4.mul h6
  have h11 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (fun p : ℝ × Z => inner ℝ α α' +
      Real.exp (2 * p.1) * (σ * σ' + inner ℝ (X p.2) (Y p.2))) q.2 :=
    mdifferentiableAt_const.add h10
  rw [h7]
  refine (mvfderiv_comp_snd h11 u).trans ?_
  rw [mvfderiv_fun_add mdifferentiableAt_const h10, mvfderiv_fun_mul h4 h6,
    mvfderiv_fun_add mdifferentiableAt_const h5, mvfderiv_const, mvfderiv_const, zero_add, zero_add]
  have h9 : ∀ (a b : ℝ) (L L' : TangentSpace (𝓘(ℝ, ℝ).prod I) q.2 →L[ℝ] ℝ)
      (v : TangentSpace (𝓘(ℝ, ℝ).prod I) q.2), (a • L + b • L') v = a * L v + b * L' v :=
    fun _ _ _ _ _ => rfl
  refine (h9 _ _ _ _ _).trans ((congrArg₂ (fun a b => Real.exp (2 * q.2.1) * a +
    (σ * σ' + inner ℝ (X q.2.2) (Y q.2.2)) * b) (mvfderiv_comp_snd h1 u.2)
    ((mvfderiv_comp_fst h3 u.2).trans h8)).trans ?_)
  ring

/-- **The Levi-Civita connection of the cone**, in the coordinates `(a, t, z)` with `r = exp t`:
`∇_{(α, σ, X)} (α', σ', Y) = (0, σ σ' - ⟪X, Y⟫, σ Y + σ' X + ∇ᶻ_X Y)`. -/
theorem leviCivitaConnection_coneField [IsContMDiffRiemannianBundle
      ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) 1 (EuclideanSpace ℝ (Fin k) × ℝ × E)
      fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z => TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q]
    (h : IsConeMetric (Z := Z) I k) (α α' : EuclideanSpace ℝ (Fin k)) (σ σ' : ℝ)
    (hX : CMDiffAt ∞ (T% X) q.2.2) (hY : CMDiffAt ∞ (T% Y) q.2.2) :
    leviCivitaConnection ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) (EuclideanSpace ℝ (Fin k) × ℝ × Z)
        (coneField I α' σ' Y) q (coneField I α σ X q) =
      coneField I 0 (σ * σ' - inner ℝ (X q.2.2) (Y q.2.2))
        (fun z => σ • Y z + σ' • X z + leviCivitaConnection I Z Y z (X z)) q := by
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨W, hW, hW1⟩ : ∃ W : Π z : Z, TangentSpace I z, CMDiffAt ∞ (T% W) q.2.2 ∧
      W q.2.2 = w.2.2 :=
    ⟨_, FiberBundle.contMDiffAt_extend I E _, FiberBundle.extend_apply_self E _⟩
  have hw : w = coneField I w.1 w.2.1 W q := Prod.ext rfl (Prod.ext rfl hW1.symm)
  rw [hw, leviCivitaConnection_apply_inner _
    (mdiffAt_vectorField (contMDiffAt_coneField α σ hX))
    (mdiffAt_vectorField (contMDiffAt_coneField α' σ' hY))
    (mdiffAt_vectorField (contMDiffAt_coneField w.1 w.2.1 hW)),
    h.mvfderiv_inner_coneField _ _ _ _ hY hW, h.mvfderiv_inner_coneField _ _ _ _ hW hX,
    h.mvfderiv_inner_coneField _ _ _ _ hX hY]
  simp only [mlieBracket_coneField _ _ _ _ hX hW, mlieBracket_coneField _ _ _ _ hY hX,
    mlieBracket_coneField _ _ _ _ hW hY, h.inner_coneField, inner_add_left,
    leviCivitaConnection_apply_inner I (mdiffAt_vectorField hX) (mdiffAt_vectorField hY)
      (mdiffAt_vectorField hW)]
  simp only [coneField, inner_zero_right, inner_zero_left, real_inner_smul_left]
  rw [real_inner_comm (X q.2.2) (W q.2.2)]
  ring

end IsConeMetric

local notation "𝓒" => ModelWithCorners.prod (𝓡 k) (ModelWithCorners.prod 𝓘(ℝ, ℝ) I)

/-- **Parallel fields of the cone**: `α + f ∂ᵣ + X / r` along the curve `(a, 0, c)` is parallel
for the metric of `ℝᵏ × C(Z)` if `(f, X)` is parallel in the sense of `IsConeParallelOn`. -/
theorem IsConeParallelOn.isParallelOn
    [IsContMDiffRiemannianBundle ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) 1
      (EuclideanSpace ℝ (Fin k) × ℝ × E) fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
        TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I)) q] (h : IsConeMetric (Z := Z) I k)
    {c : ℝ → Z} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {f : ℝ → ℝ} {X : ∀ t, TangentSpace I (c t)}
    {s : Set ℝ} (hX : IsConeParallelOn I c f X s) (a α : EuclideanSpace ℝ (Fin k)) :
    IsParallelOn ((𝓡 k).prod (𝓘(ℝ, ℝ).prod I))
      (fun t => ((a, 0, c t) : EuclideanSpace ℝ (Fin k) × ℝ × Z))
      (fun t => ((α, f t, X t) : EuclideanSpace ℝ (Fin k) × ℝ × E)) s := by
  intro Y hY t ht
  let γ : ℝ → EuclideanSpace ℝ (Fin k) × ℝ × Z := fun t => (a, 0, c t)
  have hct : MDifferentiableAt 𝓘(ℝ, ℝ) I c t := hc.mdifferentiableAt (by simp)
  -- the velocity of the curve
  have hγ' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓒 γ t ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin k)).prod
      ((0 : ℝ →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, ℝ) I c t : ℝ →L[ℝ] E))) :=
    (hasMFDerivAt_const a t).prodMk ((hasMFDerivAt_const (0 : ℝ) t).prodMk hct.hasMFDerivAt)
  have hv : velocity 𝓒 γ t = ((0, 0, velocity I c t) : EuclideanSpace ℝ (Fin k) × ℝ × E) := by
    rw [velocity, hγ'.mfderiv]
    rfl
  -- the components of `Y` on the slice
  let ι : Z → EuclideanSpace ℝ (Fin k) × ℝ × Z := fun z => (a, 0, z)
  have hι : ContMDiff I 𝓒 ∞ ι := contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  have hslice : ∀ z, CMDiffAt ∞ (fun z : Z => (⟨ι z, Y (ι z)⟩ : TangentBundle 𝓒 _)) z :=
    fun z => (hY _).comp z (hι z)
  let w (z : Z) : TangentSpace I z := (Y (ι z)).2.2
  let p₁ (z : Z) : ℝ := inner ℝ α (Y (ι z)).1
  let p₂ (z : Z) : ℝ := (Y (ι z)).2.1
  have hw : CMDiff ∞ (T% w) := fun z =>
    contMDiffAt_snd_tangentBundle (contMDiffAt_snd_tangentBundle (hslice z))
  have hp₁ : CMDiff ∞ p₁ := fun z => ContMDiffAt.inner_bundle (F := EuclideanSpace ℝ (Fin k))
    (E := fun x : EuclideanSpace ℝ (Fin k) => TangentSpace (𝓡 k) x)
    (b := fun _ : Z => a) (v := fun _ => constField α a) contMDiffAt_const
    (contMDiffAt_fst_tangentBundle (hslice z))
  have hp₂ : CMDiff ∞ p₂ := fun z => by
    have h1 := ContMDiffAt.inner_bundle (F := ℝ) (E := fun t : ℝ => TangentSpace 𝓘(ℝ, ℝ) t)
      (b := fun _ : Z => (0 : ℝ)) (v := fun _ => constField (1 : ℝ) 0) contMDiffAt_const
      (contMDiffAt_fst_tangentBundle (contMDiffAt_snd_tangentBundle (hslice z)))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => (mul_one _).symm)
  have hinner : ∀ (z : Z) (α : EuclideanSpace ℝ (Fin k)) (σ : ℝ) (u : TangentSpace I z),
      (inner ℝ (show TangentSpace 𝓒 (ι z) from ((α, σ, u) : EuclideanSpace ℝ (Fin k) × ℝ × E))
        (Y (ι z)) : ℝ) = inner ℝ α (Y (ι z)).1 + (σ * p₂ z + inner ℝ u (w z)) := fun z α σ u => by
    refine (h (ι z) α (Y (ι z)).1 σ (Y (ι z)).2.1 u (Y (ι z)).2.2).trans ?_
    rw [mul_zero, Real.exp_zero, one_mul]
  -- the derivatives of the components along the curve
  have hd₁ := hasDerivAt_comp_velocity (mdiffAt_function (hp₁ (c t))) hct
  have hd₂ := hasDerivAt_comp_velocity (mdiffAt_function (hp₂ (c t))) hct
  set d₁ := d% p₁ (c t) (velocity I c t)
  set d₂ := d% p₂ (c t) (velocity I c t)
  -- a field through the vector `X t`
  obtain ⟨W, hW, hW1⟩ : ∃ W : Π z : Z, TangentSpace I z, CMDiffAt ∞ (T% W) (c t) ∧
      W (c t) = X t :=
    ⟨_, FiberBundle.contMDiffAt_extend I E _, FiberBundle.extend_apply_self E _⟩
  obtain ⟨V, hV, hV1⟩ : ∃ V : Π z : Z, TangentSpace I z, CMDiffAt ∞ (T% V) (c t) ∧
      V (c t) = velocity I c t :=
    ⟨_, FiberBundle.contMDiffAt_extend I E _, FiberBundle.extend_apply_self E _⟩
  have hT := contMDiffAt_coneField (q := γ t) α (f t) hW
  -- the derivative of `⟪(α, f t, W), Y⟫` along the curve, with the connection of the cone
  have h1 := hasDerivAt_comp_velocity (I := 𝓒) (γ := γ)
    (f := fun q => (inner ℝ (coneField I α (f t) W q) (Y q) : ℝ))
    (MDifferentiableAt.inner_bundle (mdiffAt_vectorField hT) (mdiffAt_vectorField (hY _)))
    hγ'.mdifferentiableAt
  have hv' : velocity 𝓒 γ t = coneField I 0 0 V (γ t) := hv.trans
    (congrArg (fun u : E => ((0, 0, u) : EuclideanSpace ℝ (Fin k) × ℝ × E)) hV1.symm)
  have h2 : d% (fun q => (inner ℝ (coneField I α (f t) W q) (Y q) : ℝ)) (γ t) (velocity 𝓒 γ t) =
      inner ℝ (leviCivitaConnection 𝓒 _ (coneField I α (f t) W) (γ t) (coneField I 0 0 V (γ t)))
        (Y (γ t)) + inner ℝ (coneField I α (f t) W (γ t))
          (leviCivitaConnection 𝓒 _ Y (γ t) (velocity 𝓒 γ t)) := by
    rw [hv']
    exact (isMetricCompatible_leviCivitaConnection 𝓒
      (M := EuclideanSpace ℝ (Fin k) × ℝ × Z)).mvfderiv_inner_eq (coneField I 0 0 V)
        (mdiffAt_vectorField hT) (mdiffAt_vectorField (hY (γ t)))
  have h3 : (inner ℝ (leviCivitaConnection 𝓒 _ (coneField I α (f t) W) (γ t)
      (coneField I 0 0 V (γ t))) (Y (γ t)) : ℝ) = -inner ℝ (velocity I c t) (X t) * p₂ (c t) +
        (f t * inner ℝ (velocity I c t) (w (c t)) +
          inner ℝ (leviCivitaConnection I Z W (c t) (velocity I c t)) (w (c t))) := by
    rw [h.leviCivitaConnection_coneField 0 α 0 (f t) hV hW]
    refine (hinner (c t) 0 _ _).trans ?_
    simp only [γ, hV1, hW1, inner_zero_left, zero_mul, zero_sub, zero_smul, zero_add,
      inner_add_left, real_inner_smul_left]
  -- the same derivative, with the components
  have h4 := hasDerivAt_comp_velocity (I := I) (f := fun z => (inner ℝ (W z) (w z) : ℝ))
    (MDifferentiableAt.inner_bundle (mdiffAt_vectorField hW) (mdiffAt_vectorField (hw _))) hct
  rw [mvfderiv_inner_tangent (mdiffAt_vectorField hW) (mdiffAt_vectorField (hw _))] at h4
  have h5 := hd₁.add ((hd₂.const_mul (f t)).add h4)
  have h6 := h1.unique (h5.congr_of_eventuallyEq
    (Eventually.of_forall fun r => hinner (c r) α (f t) (W (c r))))
  have h7 : (inner ℝ (coneField I α (f t) W (γ t))
      (leviCivitaConnection 𝓒 _ Y (γ t) (velocity 𝓒 γ t)) : ℝ) =
        inner ℝ (show TangentSpace 𝓒 (γ t) from
          ((α, f t, X t) : EuclideanSpace ℝ (Fin k) × ℝ × E))
            (leviCivitaConnection 𝓒 _ Y (γ t) (velocity 𝓒 γ t)) := by
    simp only [coneField, γ, hW1]
  rw [h2, h3, h7, hW1] at h6
  -- the derivative with the equations of a parallel field
  have h8 := hd₁.hasDerivWithinAt (s := s) |>.add
    (((hX.1 t ht).mul hd₂.hasDerivWithinAt).add (hX.2 w hw t ht))
  refine (h8.congr (fun r _ => hinner (c r) α (f r) (X r))
    (hinner (c t) α (f t) (X t))).congr_deriv ?_
  refine Eq.trans ?_ (eq_sub_of_add_eq' h6).symm
  ring

end cone

end
