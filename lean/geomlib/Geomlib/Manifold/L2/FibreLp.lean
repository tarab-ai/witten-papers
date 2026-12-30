/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Geomlib.Manifold.Star.Star
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# `L²` functions with values in alternating maps

The space `L²(X; Λ^q(W; G))` of the functions with values in the alternating maps on a Euclidean
space `W` is isometric to `Λ^q(W; L²(X; G))`: a function `U` corresponds to the alternating map
`b ↦ (x ↦ U x b)`.

## Main definitions

* `lpMapEquiv e`: a linear isometry equivalence `e` of the values acts on `Lp`.
* `lpPiEquiv`: `L²` functions with values in a finite sum are finite families of `L²` functions.
* `fibreMapEquiv e`: a linear isometry equivalence `e` of the values acts on alternating maps.
* `lpFormEquiv`: `L²(X; Λ^q(W; G)) = Λ^q(W; L²(X; G))`.
-/

open MeasureTheory Module
open ContinuousAlternatingMap (oneWedge)
open scoped ENNReal InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Isometries of the values -/

section map

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z]
  [NormedSpace 𝕜 Z] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (μ p) in
/-- A linear isometry equivalence of the values acts on `Lp`. -/
noncomputable def lpMapEquiv (e : Y ≃ₗᵢ[𝕜] Z) : Lp Y p μ ≃ₗᵢ[𝕜] Lp Z p μ where
  toFun f := (e.toContinuousLinearEquiv : Y →L[𝕜] Z).compLp f
  invFun f := (e.symm.toContinuousLinearEquiv : Z →L[𝕜] Y).compLp f
  map_add' f g := map_add ((e.toContinuousLinearEquiv : Y →L[𝕜] Z).compLpₗ p μ) f g
  map_smul' c f := map_smul ((e.toContinuousLinearEquiv : Y →L[𝕜] Z).compLpₗ p μ) c f
  left_inv f := by
    refine Lp.ext ?_
    filter_upwards [(e.symm.toContinuousLinearEquiv : Z →L[𝕜] Y).coeFn_compLp
      ((e.toContinuousLinearEquiv : Y →L[𝕜] Z).compLp f),
      (e.toContinuousLinearEquiv : Y →L[𝕜] Z).coeFn_compLp f] with x h1 h2
    rw [h1, h2]
    exact e.symm_apply_apply _
  right_inv f := by
    refine Lp.ext ?_
    filter_upwards [(e.toContinuousLinearEquiv : Y →L[𝕜] Z).coeFn_compLp
      ((e.symm.toContinuousLinearEquiv : Z →L[𝕜] Y).compLp f),
      (e.symm.toContinuousLinearEquiv : Z →L[𝕜] Y).coeFn_compLp f] with x h1 h2
    rw [h1, h2]
    exact e.apply_symm_apply _
  norm_map' f := by
    change ‖(e.toContinuousLinearEquiv : Y →L[𝕜] Z).compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    have h0 := ((e.toContinuousLinearEquiv : Y →L[𝕜] Z).coeFn_compLp f)
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [(e.toContinuousLinearEquiv : Y →L[𝕜] Z).coeFn_compLp f] with x h
    rw [h]
    exact e.norm_map _

theorem coeFn_lpMapEquiv (e : Y ≃ₗᵢ[𝕜] Z) (f : Lp Y p μ) :
    ∀ᵐ x ∂μ, lpMapEquiv μ p e f x = e (f x) :=
  (e.toContinuousLinearEquiv : Y →L[𝕜] Z).coeFn_compLp f

end map

/-! ### Finite sums -/

section pi

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)]
  [∀ i, NormedSpace 𝕜 (Y i)]

variable (𝕜 μ Y) in
/-- **`L²` functions with values in a finite sum** are finite families of `L²` functions. -/
noncomputable def lpPiEquiv : Lp (PiLp 2 Y) 2 μ ≃ₗᵢ[𝕜] PiLp 2 fun i => Lp (Y i) 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f => WithLp.toLp 2 fun i => (PiLp.proj 2 Y i : PiLp 2 Y →L[𝕜] Y i).compLp f
      map_add' := fun f g => PiLp.ext fun i =>
        map_add ((PiLp.proj 2 Y i : PiLp 2 Y →L[𝕜] Y i).compLpₗ 2 μ) f g
      map_smul' := fun c f => PiLp.ext fun i =>
        map_smul ((PiLp.proj 2 Y i : PiLp 2 Y →L[𝕜] Y i).compLpₗ 2 μ) c f
      norm_map' := fun f => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, ← Lp.integral_norm_sq_eq f]
        have h (i : ι) : ‖(PiLp.proj 2 Y i : PiLp 2 Y →L[𝕜] Y i).compLp f‖ ^ 2 =
            ∫ x, ‖f x i‖ ^ 2 ∂μ := by
          rw [← Lp.integral_norm_sq_eq]
          refine integral_congr_ae ?_
          filter_upwards [(PiLp.proj 2 Y i : PiLp 2 Y →L[𝕜] Y i).coeFn_compLp f] with x hx
          rw [hx]
          rfl
        refine (Finset.sum_congr rfl fun i _ => h i).trans ?_
        rw [← integral_finsetSum _ fun i _ => ?_]
        · exact integral_congr_ae (ae_of_all _ fun x => (PiLp.norm_sq_eq_of_L2 _ (f x)).symm)
        · exact ((Lp.memLp f).eval_piLp i).integrable_norm_pow two_ne_zero } fun g => by
    have h : MemLp (fun x => WithLp.toLp 2 fun i => g i x) 2 μ :=
      MemLp.of_eval_piLp fun i => Lp.memLp (g i)
    refine ⟨h.toLp, PiLp.ext fun i => Lp.ext ?_⟩
    filter_upwards [(PiLp.proj 2 Y i : PiLp 2 Y →L[𝕜] Y i).coeFn_compLp h.toLp, h.coeFn_toLp]
      with x h1 h2
    refine h1.trans ?_
    rw [h2]
    rfl

theorem coeFn_lpPiEquiv (f : Lp (PiLp 2 Y) 2 μ) (i : ι) :
    ∀ᵐ x ∂μ, lpPiEquiv 𝕜 μ Y f i x = f x i :=
  (PiLp.proj 2 Y i : PiLp 2 Y →L[𝕜] Y i).coeFn_compLp f

end pi

/-! ### Alternating maps -/

section forms

variable {W G G' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [InnerProductSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]
  [NormedAddCommGroup G'] [InnerProductSpace ℝ G'] [InnerProductSpace 𝕜 G'] [IsScalarTower ℝ 𝕜 G']
  {q : ℕ}

variable (W q) in
/-- A linear isometry equivalence of the values acts on alternating maps. -/
noncomputable def fibreMapEquiv (e : G ≃ₗᵢ[𝕜] G') : FormFibre W G q ≃ₗᵢ[𝕜] FormFibre W G' q where
  toFun α := ((e.toContinuousLinearEquiv : G →L[𝕜] G').restrictScalars
    ℝ).compContinuousAlternatingMap (FormFibre.equivL W G q α)
  invFun α := ((e.symm.toContinuousLinearEquiv : G' →L[𝕜] G).restrictScalars
    ℝ).compContinuousAlternatingMap (FormFibre.equivL W G' q α)
  map_add' α β := ContinuousAlternatingMap.ext fun b => map_add e _ _
  map_smul' c α := ContinuousAlternatingMap.ext fun b => map_smul e _ _
  left_inv α := ContinuousAlternatingMap.ext fun b => e.symm_apply_apply _
  right_inv α := ContinuousAlternatingMap.ext fun b => e.apply_symm_apply _
  norm_map' α := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [FormFibre.norm_eq_formNorm, FormFibre.norm_eq_formNorm]
    refine (formNorm_sq_eq ℝ (stdOrthonormalBasis ℝ W) _).trans
      (Eq.trans ?_ (formNorm_sq_eq ℝ (stdOrthonormalBasis ℝ W) (F := G) α).symm)
    exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (e.norm_map _))

theorem fibreMapEquiv_apply (e : G ≃ₗᵢ[𝕜] G') (α : FormFibre W G q) (b : Fin q → W) :
    FormFibre.equivL W G' q (fibreMapEquiv W q e α) b = e (FormFibre.equivL W G q α b) := rfl

variable (W G q) in
/-- **Every alternating map is a finite sum of products** of scalar forms, that do not depend on it,
with its values at some families of vectors. -/
theorem exists_eq_sum_smul : ∃ (ι : Type) (_ : Fintype ι) (θ : ι → W [⋀^Fin q]→L[ℝ] ℝ)
    (v : ι → Fin q → W), ∀ (α : W [⋀^Fin q]→L[ℝ] G) b, α b = ∑ i, θ i b • α (v i) := by
  induction q with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) 1,
      fun _ => ![], fun α b => ?_⟩
    simp [Subsingleton.elim b ![]]
  | succ q ih =>
    obtain ⟨ι, _, θ, v, h⟩ := ih
    let e := stdOrthonormalBasis ℝ W
    refine ⟨Fin (finrank ℝ W) × ι, inferInstance,
      fun x => (q + 1 : ℝ)⁻¹ • oneWedge (innerSL ℝ (e x.1)) (θ x.2),
      fun x => Matrix.vecCons (e x.1) (v x.2), fun α b => ?_⟩
    have h2 : α = (q + 1 : ℝ)⁻¹ • ∑ k, oneWedge (innerSL ℝ (e k)) (α.curryLeft (e k)) := by
      rw [sum_oneWedge_curryLeft, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have h3 (k) (b' : Fin q → W) :
        α.curryLeft (e k) b' = ∑ i, θ i b' • α (Matrix.vecCons (e k) (v i)) :=
      h (α.curryLeft (e k)) b'
    have h4 (k) : oneWedge (innerSL ℝ (e k)) (α.curryLeft (e k)) b =
        ∑ i, oneWedge (innerSL ℝ (e k)) (θ i) b • α (Matrix.vecCons (e k) (v i)) := by
      simp only [ContinuousAlternatingMap.oneWedge_apply, h3, Finset.smul_sum, Finset.sum_smul]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun l _ => ?_)
      rw [smul_assoc, smul_assoc]
    have h5 := congrFun (congrArg DFunLike.coe h2) b
    rw [h5, smul_apply, sum_apply, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h4, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, smul_smul, smul_eq_mul]

variable (𝕜 W G) in
/-- The value of an alternating map at `b`, as a continuous linear map. -/
noncomputable def fibreEval (b : Fin q → W) : FormFibre W G q →L[𝕜] G where
  toFun α := FormFibre.equivL W G q α b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.apply ℝ W G b).continuous.comp
    (FormFibre.equivL W G q).continuous

variable (𝕜 G) in
/-- The product of a scalar form with a vector, as a continuous linear map of the vector. -/
noncomputable def fibreTmul (θ : W [⋀^Fin q]→L[ℝ] ℝ) : G →L[𝕜] FormFibre W G q :=
  LinearMap.mkContinuous
    { toFun := fun g => (FormFibre.equivL W G q).symm
        ((ContinuousLinearMap.toSpanSingleton ℝ g).compContinuousAlternatingMap θ)
      map_add' := fun g g' => ContinuousAlternatingMap.ext fun b => smul_add (θ b) g g'
      map_smul' := fun c g => ContinuousAlternatingMap.ext fun b => smul_comm (θ b) c g }
    (formNorm θ) fun g => by
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (formNorm_nonneg _) (norm_nonneg _))).1 ?_)
      rw [FormFibre.norm_eq_formNorm]
      refine (formNorm_sq_eq ℝ (stdOrthonormalBasis ℝ W) _).trans ?_
      rw [mul_pow, formNorm_sq_eq ℝ (stdOrthonormalBasis ℝ W) θ, mul_assoc, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_pow, ← norm_smul]
      rfl

theorem fibreTmul_apply (θ : W [⋀^Fin q]→L[ℝ] ℝ) (g : G) (b : Fin q → W) :
    FormFibre.equivL W G q (fibreTmul 𝕜 G θ g) b = θ b • g := rfl

/-- The alternating map `b ↦ (x ↦ U x b)`. -/
private theorem exists_lpFormAux (U : Lp (FormFibre W G q) 2 μ) : ∃ β : W [⋀^Fin q]→L[ℝ] Lp G 2 μ,
    ∀ b, β b = (fibreEval 𝕜 W G b).compLp U := by
  obtain ⟨ι, _, θ, v, h⟩ := exists_eq_sum_smul W G q
  refine ⟨∑ i, (ContinuousLinearMap.toSpanSingleton ℝ
    ((fibreEval 𝕜 W G (v i)).compLp U)).compContinuousAlternatingMap (θ i), fun b => Lp.ext ?_⟩
  rw [sum_apply]
  have h1 : ∀ᵐ x ∂μ, ∀ i, (θ i b • (fibreEval 𝕜 W G (v i)).compLp U : Lp G 2 μ) x =
      θ i b • fibreEval 𝕜 W G (v i) (U x) := ae_all_iff.2 fun i => by
    filter_upwards [Lp.coeFn_smul (θ i b) ((fibreEval 𝕜 W G (v i)).compLp U),
      (fibreEval 𝕜 W G (v i)).coeFn_compLp U] with x h2 h3
    rw [h2, Pi.smul_apply, h3]
  filter_upwards [(fibreEval 𝕜 W G b).coeFn_compLp U, h1,
    Lp.coeFn_finsetSum Finset.univ fun i => θ i b • (fibreEval 𝕜 W G (v i)).compLp U]
    with x h2 h3 h4
  refine h4.trans ?_
  rw [h2, Finset.sum_apply]
  exact (Finset.sum_congr rfl fun i _ => h3 i).trans (h (FormFibre.equivL W G q (U x)) b).symm

variable (𝕜 μ W G q) in
/-- **`L²(X; Λ^q(W; G)) = Λ^q(W; L²(X; G))`**, by `U ↦ (b ↦ (x ↦ U x b))`. -/
noncomputable def lpFormEquiv : Lp (FormFibre W G q) 2 μ ≃ₗᵢ[𝕜] FormFibre W (Lp G 2 μ) q :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun U => (FormFibre.equivL W (Lp G 2 μ) q).symm (exists_lpFormAux (𝕜 := 𝕜) U).choose
      map_add' := fun U V => ContinuousAlternatingMap.ext fun b =>
        ((exists_lpFormAux (U + V)).choose_spec b).trans
          ((map_add ((fibreEval 𝕜 W G b).compLpₗ 2 μ) U V).trans (congrArg₂ (· + ·)
            ((exists_lpFormAux U).choose_spec b).symm ((exists_lpFormAux V).choose_spec b).symm))
      map_smul' := fun c U => ContinuousAlternatingMap.ext fun b =>
        ((exists_lpFormAux (c • U)).choose_spec b).trans
          ((map_smul ((fibreEval 𝕜 W G b).compLpₗ 2 μ) c U).trans (congrArg (c • ·)
            ((exists_lpFormAux U).choose_spec b).symm))
      norm_map' := fun U => by
        let e := stdOrthonormalBasis ℝ W
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        refine (congrArg (· ^ 2) (FormFibre.norm_eq_formNorm _)).trans
          ((formNorm_sq_eq ℝ e _).trans ?_)
        rw [← Lp.integral_norm_sq_eq U]
        have h (i : Fin q → Fin (finrank ℝ W)) :
            ‖(fibreEval 𝕜 W G (e ∘ i)).compLp U‖ ^ 2 =
              ∫ x, ‖FormFibre.equivL W G q (U x) (e ∘ i)‖ ^ 2 ∂μ := by
          rw [← Lp.integral_norm_sq_eq]
          refine integral_congr_ae ?_
          filter_upwards [(fibreEval 𝕜 W G (e ∘ i)).coeFn_compLp U] with x hx
          rw [hx]
          rfl
        refine (congrArg _ (Finset.sum_congr rfl fun i _ => (congrArg (‖·‖ ^ 2)
          ((exists_lpFormAux U).choose_spec (e ∘ i))).trans (h i))).trans ?_
        rw [← integral_finsetSum _ fun i _ => ?_, ← integral_const_mul]
        · refine integral_congr_ae (ae_of_all _ fun x => ?_)
          exact ((congrArg (· ^ 2) (FormFibre.norm_eq_formNorm (U x))).trans
            (formNorm_sq_eq ℝ e (FormFibre.equivL W G q (U x)))).symm
        · exact ((fibreEval 𝕜 W G (e ∘ i)).comp_memLp U).integrable_norm_pow two_ne_zero }
    fun β => by
      obtain ⟨ι, _, θ, v, h⟩ := exists_eq_sum_smul W (Lp G 2 μ) q
      let β' := FormFibre.equivL W (Lp G 2 μ) q β
      refine ⟨∑ i, (fibreTmul 𝕜 G (θ i)).compLp (β' (v i)), ContinuousAlternatingMap.ext fun b =>
        ((exists_lpFormAux _).choose_spec b).trans ?_⟩
      refine Eq.trans ?_ (h β' b).symm
      refine (map_sum ((fibreEval 𝕜 W G b).compLpₗ 2 μ) _ _).trans
        (Finset.sum_congr rfl fun i _ => Lp.ext ?_)
      filter_upwards [(fibreEval 𝕜 W G b).coeFn_compLp ((fibreTmul 𝕜 G (θ i)).compLp (β' (v i))),
        (fibreTmul 𝕜 G (θ i)).coeFn_compLp (β' (v i)), Lp.coeFn_smul (θ i b) (β' (v i))]
        with x h1 h2 h3
      refine h1.trans ?_
      rw [h2, h3]
      rfl

theorem coeFn_lpFormEquiv (U : Lp (FormFibre W G q) 2 μ) (b : Fin q → W) :
    ∀ᵐ x ∂μ, FormFibre.equivL W (Lp G 2 μ) q (lpFormEquiv 𝕜 μ W G q U) b x =
      FormFibre.equivL W G q (U x) b := by
  filter_upwards [(fibreEval 𝕜 W G b).coeFn_compLp U] with x hx
  exact (congrArg (fun f : Lp G 2 μ => f x) ((exists_lpFormAux U).choose_spec b)).trans hx

end forms
