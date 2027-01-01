/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.SectionFrame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# The Levi-Civita connection of a smooth metric is smooth

* `contMDiffAt_of_forall_inner`: a vector field is smooth at a point if its scalar products with
  the vector fields that are smooth at this point are smooth.
* `contMDiffAt_leviCivitaConnection`: `∇_X Y` is smooth at every point where `X` and `Y` are smooth.
* `contMDiff_leviCivitaConnection`: the global form.
* `contMDiffAt_mlieBracket`: the same for the Lie bracket `[X, Y]`.
* `mvfderiv_mlieBracket`: `[X, Y] f = X (Y f) - Y (X f)`.
-/

open Set Filter Module Bundle VectorField CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

/-! ### Functions and vector fields that are smooth at a point -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A function that is smooth at `x` is differentiable at `x`. -/
theorem mdiffAt_function {f : M → ℝ} (hf : CMDiffAt ∞ f x) : MDiffAt f x :=
  hf.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
/-- A vector field that is smooth at `x` is differentiable at `x`. -/
theorem mdiffAt_vectorField (hX : CMDiffAt ∞ (T% X) x) : MDiffAt (T% X) x :=
  hX.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivative of a function at a point depends only on the germ. -/
theorem mvfderiv_congr_of_eventuallyEq {f g : M → ℝ} (h : ∀ᶠ y in 𝓝 x, f y = g y)
    (u : TangentSpace I x) : d% f x u = d% g x u :=
  congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L u) (EventuallyEq.mfderiv_eq h)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivative of a finite sum of functions. -/
theorem mvfderiv_fun_finset_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i, MDiffAt (f i) x) (u : TangentSpace I x) :
    d% (fun y => ∑ i ∈ s, f i y) x u = ∑ i ∈ s, d% (f i) x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | insert i s hi ih =>
    have h1 : MDiffAt (fun y => ∑ i ∈ s, f i y) x := by
      have h2 := MDifferentiableAt.sum (t := s) fun i _ => hf i
      have h3 : ∑ i ∈ s, f i = fun y => ∑ i ∈ s, f i y := funext fun y => Finset.sum_apply y s f
      rwa [h3] at h2
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add (hf i) h1, _root_.add_apply, ih]

omit [FiniteDimensional ℝ E] in
/-- A vector field that is smooth at `x` is differentiable at all points near `x`. -/
theorem ContMDiffAt.eventually_mdifferentiableAt_tangent (hX : CMDiffAt ∞ (T% X) x) :
    ∀ᶠ y in 𝓝 x, MDiffAt (T% X) y :=
  have h : CMDiffAt 1 (T% X) x := hX.of_le (by exact_mod_cast le_top)
  ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
    fun _ hy => hy.mdifferentiableAt one_ne_zero

/-- The Lie bracket of vector fields that are smooth at `x` is smooth at `x`. -/
theorem contMDiffAt_mlieBracket (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (T% (mlieBracket I X Y)) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := inferInstanceAs (IsManifold I ∞ M)
  exact ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX hY
    (by rw [minSmoothness_of_isRCLikeNormedField]; rfl)

/-- `[X, Y] f = X (Y f) - Y (X f)`, for functions `f` that are smooth at the point. -/
theorem mvfderiv_mlieBracket {f : M → ℝ} (hf : CMDiffAt ∞ f x) (hX : CMDiffAt ∞ (T% X) x)
    (hY : CMDiffAt ∞ (T% Y) x) :
    d% f x (mlieBracket I X Y x) =
      d% (fun y => d% f y (Y y)) x (X x) - d% (fun y => d% f y (X y)) x (Y x) := by
  by_cases h0 : ∃ v : TangentSpace I x, v ≠ 0
  swap
  · push Not at h0
    simp [h0 (mlieBracket I X Y x), h0 (X x), h0 (Y x)]
  obtain ⟨v, hv⟩ := h0
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  set Z : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hZ : CMDiffAt ∞ (T% Z) x := FiberBundle.contMDiffAt_extend I E v
  have hj : ∀ {A B C : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% A) x → CMDiffAt ∞ (T% B) x →
      CMDiffAt ∞ (T% C) x → mlieBracket I A (mlieBracket I B C) x =
        mlieBracket I (mlieBracket I A B) C x + mlieBracket I B (mlieBracket I A C) x := by
    intro A B C hA hB hC
    have h2 : minSmoothness ℝ 2 ≤ ∞ := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
    exact leibniz_identity_mlieBracket_apply (hA.of_le h2) (hB.of_le h2) (hC.of_le h2)
  have hd : ∀ {g : M → ℝ}, CMDiffAt ∞ g x → ∀ᶠ y in 𝓝 x, MDiffAt g y := by
    intro g hg
    have h : CMDiffAt 1 g x := hg.of_le (by exact_mod_cast le_top)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
      fun _ hy => hy.mdifferentiableAt one_ne_zero
  have hk : ∀ {A B : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% A) x → CMDiffAt ∞ (T% B) x →
      mlieBracket I A (mlieBracket I B (f • Z)) x =
        d% (fun y => d% f y (B y)) x (A x) • Z x + d% f x (B x) • mlieBracket I A Z x +
          (d% f x (A x) • mlieBracket I B Z x + f x • mlieBracket I A (mlieBracket I B Z) x) := by
    intro A B hA hB
    have hB' : CMDiffAt ∞ (fun y => d% f y (B y)) x := hf.mvfderiv hB le_rfl
    have hBZ := contMDiffAt_mlieBracket hB hZ
    have h1 : mlieBracket I B (f • Z) =ᶠ[𝓝 x]
        ((fun y => d% f y (B y)) • Z + f • mlieBracket I B Z) := by
      filter_upwards [hd hf, hZ.eventually_mdifferentiableAt_tangent] with y h3 h4
      exact mlieBracket_smul_right h3 h4
    rw [EventuallyEq.rfl.mlieBracket_vectorField_eq h1, mlieBracket_add_right
      (((hB'.smul_section hZ)).mdifferentiableAt (by simp))
      ((hf.smul_section hBZ).mdifferentiableAt (by simp)),
      mlieBracket_smul_right (hd hB').self_of_nhds (hZ.mdifferentiableAt (by simp)),
      mlieBracket_smul_right (hd hf).self_of_nhds (hBZ.mdifferentiableAt (by simp))]
  have h1 := hj hX hY (hf.smul_section hZ)
  have h2 := hj hX hY hZ
  rw [hk hX hY, hk hY hX, mlieBracket_smul_right (hd hf).self_of_nhds
    (hZ.mdifferentiableAt (by simp)), h2] at h1
  have h3 : (d% f x (mlieBracket I X Y x) - (d% (fun y => d% f y (Y y)) x (X x) -
      d% (fun y => d% f y (X y)) x (Y x))) • Z x = 0 := by
    linear_combination (norm := module) -h1
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd ((FiberBundle.extend_apply_self E v).symm.trans h4) hv

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- **A vector field is smooth at `x` if its scalar products with the vector fields that are smooth
at `x` are smooth at `x`.** -/
theorem contMDiffAt_of_forall_inner (h : ∀ Z : Π y : M, TangentSpace I y, CMDiffAt ∞ (T% Z) x →
    CMDiffAt ∞ (fun y => (inner ℝ (X y) (Z y) : ℝ)) x) : CMDiffAt ∞ (T% X) x := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨W, -, hW⟩ := exists_orthonormalFrameAt x (stdOrthonormalBasis ℝ (TangentSpace I x))
  have h1 : CMDiffAt ∞ (T% (fun y => ∑ i, (inner ℝ (X y) (W i y) : ℝ) • W i y)) x :=
    ContMDiffAt.sum_section fun i _ =>
      (h _ (hW.self_of_nhds.1 i)).smul_section (hW.self_of_nhds.1 i)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hW] with y hy
  obtain ⟨b, hb⟩ := hy.2
  have h2 := b.sum_repr (X y)
  simp only [b.repr_apply_apply, hb] at h2
  simp only [real_inner_comm (W _ y), h2]

/-- **The Levi-Civita connection of a smooth metric is smooth**: `∇_X Y` is smooth at every point
where `X` and `Y` are smooth. -/
theorem contMDiffAt_leviCivitaConnection (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (T% (fun y => leviCivitaConnection I M Y y (X y))) x := by
  refine contMDiffAt_of_forall_inner fun Z hZ => ?_
  have h : (fun y => (inner ℝ (leviCivitaConnection I M Y y (X y)) (Z y) : ℝ)) =ᶠ[𝓝 x] fun y =>
      (d% (fun y => (inner ℝ (Y y) (Z y) : ℝ)) y (X y) +
        d% (fun y => (inner ℝ (Z y) (X y) : ℝ)) y (Y y) -
        d% (fun y => (inner ℝ (X y) (Y y) : ℝ)) y (Z y) -
        inner ℝ (Y y) (mlieBracket I X Z y) - inner ℝ (Z y) (mlieBracket I Y X y) +
        inner ℝ (X y) (mlieBracket I Z Y y)) / 2 := by
    filter_upwards [hX.eventually_mdifferentiableAt_tangent,
      hY.eventually_mdifferentiableAt_tangent, hZ.eventually_mdifferentiableAt_tangent]
      with y h1 h2 h3
    exact leviCivitaConnection_apply_inner I h1 h2 h3
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h
  have hd : ∀ {A B C : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% A) x → CMDiffAt ∞ (T% B) x →
      CMDiffAt ∞ (T% C) x →
        CMDiffAt ∞ (fun y => d% (fun y => (inner ℝ (A y) (B y) : ℝ)) y (C y)) x :=
    fun hA hB hC => (contMDiffAt_inner_tangent hA hB).mvfderiv hC le_rfl
  have hi : ∀ {A B C : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% A) x → CMDiffAt ∞ (T% B) x →
      CMDiffAt ∞ (T% C) x → CMDiffAt ∞ (fun y => (inner ℝ (A y) (mlieBracket I B C y) : ℝ)) x :=
    fun hA hB hC => contMDiffAt_inner_tangent hA (contMDiffAt_mlieBracket hB hC)
  exact (((((hd hY hZ hX).add (hd hZ hX hY)).sub (hd hX hY hZ)).sub (hi hY hX hZ)).sub
    (hi hZ hY hX)).add (hi hX hZ hY) |>.div_const 2

/-- `∇_X Y` is smooth if the vector fields `X` and `Y` are smooth. -/
theorem contMDiff_leviCivitaConnection (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun y => leviCivitaConnection I M Y y (X y))) :=
  fun x => contMDiffAt_leviCivitaConnection (hX x) (hY x)

/-- The statement in the form of Mathlib: `Y ↦ ∇Y` maps smooth vector fields to smooth sections of
the bundle of endomorphisms of the tangent spaces. -/
instance contMDiffCovariantDerivative_leviCivitaConnection :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞ where
  contMDiff := ⟨fun {Y} hY => by
    intro x _
    have hY' : CMDiffAt ∞ (T% Y) x := (hY x (mem_univ x)).contMDiffAt univ_mem
    rw [contMDiffWithinAt_univ, contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    set b := finBasis ℝ E
    set t := trivializationAt E (TangentSpace I : M → Type _) x with ht
    have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have h1 : ∀ v : E, CMDiffAt ∞ (fun y => (t ⟨y, leviCivitaConnection I M Y y
        (FiberBundle.extend E (t.symm x v) y)⟩).2) x := fun v =>
      (Bundle.contMDiffAt_section_iff x).1
        (contMDiffAt_leviCivitaConnection (FiberBundle.contMDiffAt_extend I E _) hY')
    have h2 : CMDiffAt ∞ (fun y => ∑ i, (b.coord i).toContinuousLinearMap.smulRight
        (t ⟨y, leviCivitaConnection I M Y y
          (FiberBundle.extend E (t.symm x (b i)) y)⟩).2) x := by
      refine ContMDiffAt.sum fun i _ => ?_
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E
        (b.coord i).toContinuousLinearMap).contMDiff.contMDiffAt).comp x (h1 (b i))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 : ∀ w : E, (FiberBundle.extend E (t.symm x w) y : TangentSpace I y) = t.symm y w := by
      intro w
      have h4 := congrArg Prod.snd (t.apply_mk_symm hx w)
      exact congrArg (t.symm y) h4
    set L : E →L[ℝ] E := ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) E
      (TangentSpace I : M → Type _) x y x y (leviCivitaConnection I M Y y) with hL
    have h4 : ∀ w : E, L w = (t ⟨y, leviCivitaConnection I M Y y (t.symm y w)⟩).2 := by
      intro w
      rw [hL, ContinuousLinearMap.inCoordinates_eq hy hy]
      rfl
    change L v = _
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [h3, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h4]
    rfl⟩

end
