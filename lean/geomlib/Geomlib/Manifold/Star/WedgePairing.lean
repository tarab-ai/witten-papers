/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.WedgeAlgebra
import Geomlib.Manifold.Wedge
import Geomlib.Manifold.Star.Coefficients
import Geomlib.Manifold.Star.StarForm

/-!
# The star operator and the wedge product

For scalar forms on an oriented manifold of dimension `d` the inner product with `*c` is the wedge
product with `c`: `⟪a, *c⟫ vol = c ∧ ā`, for `a` of degree `l` and `c` of degree `k`, `l + k = d`.
The coefficient of a form of degree `d` for the volume form is `(*ω) 0`.

## Main results

* `ContinuousAlternatingMap.formInner_hodgeStar_eq`: the formula at a point.
* `formInner_formStar_eq`: the formula for forms on a manifold.
* `LpForm.inner_hodgeStar_eq`: `⟪u, *v⟫ = ∫ v ∧ ū` for forms in `L²`.
* `mconjForm`: the complex conjugate of a form.
* `formNorm_mwedge_le`: `|η ∧ u| ≤ C |η| |u|` on a Riemannian manifold.
-/

open Set MeasureTheory Module Bundle
open scoped Manifold ComplexConjugate ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace ContinuousAlternatingMap

/-! ### At a point -/

section point

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝕜 : Type*} [RCLike 𝕜] {d k l : ℕ} [Fact (finrank ℝ V = d)] (o : Orientation ℝ V (Fin d))

omit [FiniteDimensional ℝ V] in
/-- The complex conjugate of an alternating map. -/
noncomputable abbrev conjMap (a : V [⋀^Fin l]→L[ℝ] 𝕜) : V [⋀^Fin l]→L[ℝ] 𝕜 :=
  (RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).compContinuousAlternatingMap a

omit [FiniteDimensional ℝ V] in
theorem conjMap_oneWedge (ℓ : V →L[ℝ] ℝ) (a : V [⋀^Fin l]→L[ℝ] 𝕜) :
    conjMap (oneWedge ℓ a) = oneWedge ℓ (conjMap a) := by
  ext v
  change conj (oneWedge ℓ a v) = _
  rw [oneWedge_apply, oneWedge_apply, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, RCLike.real_smul_eq_coe_mul, map_mul, RCLike.conj_ofReal,
    ← RCLike.real_smul_eq_coe_mul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem conjMap_add (a a' : V [⋀^Fin l]→L[ℝ] 𝕜) : conjMap (a + a') = conjMap a + conjMap a' :=
  ContinuousAlternatingMap.ext fun _ => map_add (starRingEnd 𝕜) _ _

omit [FiniteDimensional ℝ V] in
theorem conjMap_smul_real (r : ℝ) (a : V [⋀^Fin l]→L[ℝ] 𝕜) :
    conjMap (r • a) = r • conjMap a :=
  ContinuousAlternatingMap.ext fun _ => map_smul (RCLike.conjCLE (K := 𝕜)) r _

/-- Both sides of `formInner_hodgeStar_eq` are linear over `ℝ` in `a`. -/
private noncomputable def leftSide (h : l + k = d) (c : V [⋀^Fin k]→L[ℝ] 𝕜) :
    (V [⋀^Fin l]→L[ℝ] 𝕜) →ₗ[ℝ] 𝕜 where
  toFun a := formInner 𝕜 a (hodgeStar o h c)
  map_add' a a' := formInner_add_left _ _ _
  map_smul' r a := by
    have h1 : r • a = (r : 𝕜) • a := ContinuousAlternatingMap.ext fun v =>
      RCLike.real_smul_eq_coe_mul r (a v)
    rw [h1, formInner_smul_left, RCLike.conj_ofReal]
    exact (RCLike.real_smul_eq_coe_mul r _).symm

/-- See `leftSide`. -/
private noncomputable def rightSide (h : l + k = d) (c : V [⋀^Fin k]→L[ℝ] 𝕜) :
    (V [⋀^Fin l]→L[ℝ] 𝕜) →ₗ[ℝ] 𝕜 where
  toFun a := hodgeStar o (zero_add d) (castDegree h (wedge c (conjMap a))) 0
  map_add' a a' := by
    rw [conjMap_add, wedge_add, map_add, hodgeStar_add]
    rfl
  map_smul' r a := by
    rw [conjMap_smul_real, wedge_smul_real, castDegree_smul, hodgeStar_smul]
    rfl

/-- **`⟪a, *c⟫ vol = c ∧ ā`** for scalar alternating maps `a`, `c` of degrees `l` and `k`,
`l + k = d`. The coefficient for the volume form is the value of the star operator. -/
theorem formInner_hodgeStar_eq : ∀ {l k : ℕ} (h : l + k = d) (a : V [⋀^Fin l]→L[ℝ] 𝕜)
    (c : V [⋀^Fin k]→L[ℝ] 𝕜), formInner 𝕜 a (hodgeStar o h c) =
      hodgeStar o (zero_add d) (castDegree h (wedge c (conjMap a))) 0
  | 0, k, h, a, c => by
    obtain rfl : k = d := by lia
    obtain ⟨b⟩ := nonempty_orthonormalBasis_fin V k
    rw [formInner_of_isEmpty, hodgeStar_top_apply o h c b, hodgeStar_top_apply o _ _ b,
      castDegree_apply, wedge_zero_right_apply, RCLike.inner_apply, smul_mul_assoc, smul_eq_mul]
    refine congrArg _ (congrArg₂ _ rfl ?_)
    exact congrArg (fun v => conj (a v)) (Subsingleton.elim _ _)
  | l + 1, k, h, a, c => by
    let b := stdOrthonormalBasis ℝ V
    have h' : l + (k + 1) = d := by lia
    have h1 : ∀ i, leftSide o h c (oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i))) =
        rightSide o h c (oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i))) := fun i => by
      refine (formInner_oneWedge_hodgeStar o h h' _ _ _).trans ?_
      rw [formInner_hodgeStar_eq h' (a.curryLeft (b i)), oneWedge_wedge]
      refine Eq.trans ?_ (congrArg (fun ω => hodgeStar o (zero_add d) (castDegree h (wedge c ω)) 0)
        (conjMap_oneWedge (innerSL ℝ (b i)) (a.curryLeft (b i)))).symm
      rw [wedge_oneWedge, castDegree_smul, castDegree_castDegree, hodgeStar_smul]
      refine Eq.trans ?_ (RCLike.real_smul_eq_coe_mul _ _).symm
      push_cast
      rfl
    have h2 := congrArg (leftSide o h c) (sum_oneWedge_curryLeft b a)
    have h3 := congrArg (rightSide o h c) (sum_oneWedge_curryLeft b a)
    rw [_root_.map_sum, Finset.sum_congr rfl fun i _ => h1 i, ← _root_.map_sum, h3,
      _root_.map_smul, _root_.map_smul] at h2
    exact (smul_right_injective 𝕜 (by positivity : (l + 1 : ℝ) ≠ 0) h2).symm

end point

end ContinuousAlternatingMap

/-! ### On a manifold -/

open ContinuousAlternatingMap (wedge castDegree conjMap wedgeConst)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {𝕜 : Type*} [RCLike 𝕜] {n p k l : ℕ}

section norm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F]
  [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]

omit [FiniteDimensional ℝ E] in
/-- The wedge product of forms at a point is the wedge product on the tangent space with its
Riemannian norm. -/
theorem mwedge_apply_tangentSpace (η : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] 𝕜)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) :
    mwedge η u x = wedge (E := TangentSpace I x) (η x) (u x) :=
  ContinuousAlternatingMap.wedge_compContinuousLinearMap (E := E) (E' := TangentSpace I x)
    (ContinuousLinearMap.id ℝ E) (η x) (u x)

/-- **`|η ∧ u| ≤ C |η| |u|`** on a Riemannian manifold; the constant depends only on the degrees and
the dimension. -/
theorem formNorm_mwedge_le (η : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] 𝕜)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) :
    formNorm (mwedge η u x) ≤
      wedgeConst (finrank ℝ E) n p * formNorm (η x) * formNorm (u x) := by
  rw [mwedge_apply_tangentSpace]
  exact ContinuousAlternatingMap.formNorm_wedge_le (V := TangentSpace I x) (η x) (u x)

end norm

/-- The complex conjugate of a form. -/
noncomputable def mconjForm (a : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] 𝕜) (x : M) :
    TangentSpace I x [⋀^Fin l]→L[ℝ] 𝕜 :=
  (RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).compContinuousAlternatingMap (a x)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem mconjForm_mconjForm (a : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] 𝕜) :
    mconjForm (mconjForm a) = a := by
  funext x
  ext v
  exact RCLike.conj_conj _

/-- `|ā| = |a|`. -/
theorem formNorm_mconjForm (a : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] 𝕜) (x : M) :
    formNorm (mconjForm a x) = formNorm (a x) := by
  have key : ∀ b : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] 𝕜,
      formNorm (mconjForm b x) ≤ formNorm (b x) := fun b => by
    refine (formNorm_clm_comp_le (V := TangentSpace I x) (RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜)
      (b x)).trans ?_
    rw [RCLike.conjCLE_norm, one_mul]
  refine (key a).antisymm ?_
  conv_lhs => rw [← mconjForm_mconjForm a]
  exact key _

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem mcastDegree_apply {a b : ℕ} (hab : a = b) (ω : ∀ x : M, TangentSpace I x [⋀^Fin a]→L[ℝ] 𝕜)
    (x : M) : mcastDegree hab ω x = castDegree (E := E) (F := 𝕜) hab (ω x) := by
  subst hab
  rfl

variable {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {O : Set M}

/-- **`⟪a, *c⟫ vol = c ∧ ā`** for scalar forms `a`, `c` of degrees `l` and `k`, `l + k = dim M`. The
coefficient of a form `ω` of top degree for the volume form is `(*ω) 0`. -/
theorem formInner_formStar_eq (h : l + k = finrank ℝ E)
    (a : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] 𝕜)
    (c : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] 𝕜) (x : M) :
    formInner 𝕜 (a x) (formStar o h c x) =
      formStar o (zero_add _) (mcastDegree h (mwedge c (mconjForm a))) x 0 := by
  have h1 : mcastDegree h (mwedge c (mconjForm a)) x =
      castDegree (E := TangentSpace I x) h
        (wedge (E := TangentSpace I x) (c x) (conjMap (a x))) := by
    refine Eq.trans ?_ (congrArg (castDegree (E := TangentSpace I x) h)
      (mwedge_apply_tangentSpace c (mconjForm a) x))
    generalize mwedge c (mconjForm a) = ω
    revert ω
    generalize finrank ℝ E = d at h
    subst h
    exact fun ω => rfl
  refine (ContinuousAlternatingMap.formInner_hodgeStar_eq (o x) h (a x) (c x)).trans ?_
  exact congrArg (fun ω => hodgeStar (o x) (zero_add _) ω 0) h1.symm

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **`⟪u, *v⟫ = ∫ v ∧ ū`** for scalar forms in `L²` of degrees `l` and `k`, `l + k = dim M`. -/
theorem LpForm.inner_hodgeStar_eq (ho : IsOrientationOn I o O) (h0 : μ Oᶜ = 0)
    (h : l + k = finrank ℝ E) (u : LpForm I 𝕜 l 2 μ) (v : LpForm I 𝕜 k 2 μ) :
    inner 𝕜 u (LpForm.hodgeStar 𝕜 ho h0 h v) =
      ∫ x, formStar o (zero_add _) (mcastDegree h (mwedge v (mconjForm u))) x 0 ∂μ := by
  rw [LpForm.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpForm.coeFn_hodgeStar (𝕜 := 𝕜) ho h0 h v] with x hx
  rw [hx]
  exact formInner_formStar_eq h u v x
