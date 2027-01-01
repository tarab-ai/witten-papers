/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Notation

/-!
# Smooth orthonormal frames of vector fields

* `exists_orthonormalFrameAt`: every orthonormal basis of a tangent space is the value of vector
  fields which are smooth and orthonormal near the point.
* `exists_contMDiff_eventuallyEq`: a vector field that is smooth near a point agrees near this point
  with a vector field that is smooth on the whole manifold.
* `ContMDiffOn.exists_contMDiff_eventuallyEq`: the same for a function with values in a normed
  space.
* `exists_contMDiff_apply_eq`: every tangent vector is the value of a smooth vector field.
* `exists_contMDiff_orthonormalFrame`: an orthonormal frame near a point of global vector fields.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section frame

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
/-- The scalar product of two vector fields that are smooth at `x` is smooth at `x`. -/
theorem contMDiffAt_inner_tangent {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (fun y => (inner ℝ (X y) (Y y) : ℝ)) x :=
  ContMDiffAt.inner_bundle hX hY

omit [FiniteDimensional ℝ E] in
/-- The Gram–Schmidt process keeps the smoothness of vector fields. -/
theorem contMDiffAt_gramSchmidt {d : ℕ} {s : Fin d → Π y : M, TangentSpace I y}
    {y : M} (hs : ∀ i, CMDiffAt ∞ (T% (s i)) y)
    (hl : LinearIndependent ℝ fun i => s i y) (n : Fin d) :
    CMDiffAt ∞ (T% (fun z => InnerProductSpace.gramSchmidt ℝ (fun i => s i z) n)) y := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    have h1 : (fun z => InnerProductSpace.gramSchmidt ℝ (fun i => s i z) n) = fun z =>
        s n z - ∑ i ∈ Finset.Iio n, ((inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun i => s i z) i)
          (s n z) / inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun i => s i z) i)
          (InnerProductSpace.gramSchmidt ℝ (fun i => s i z) i) : ℝ)) •
            InnerProductSpace.gramSchmidt ℝ (fun i => s i z) i := by
      funext z
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ (fun i => s i z) n]
      simp only [real_inner_self_eq_norm_sq]
      rfl
    have h2 := congrArg (fun X : Π z : M, TangentSpace I z => CMDiffAt ∞ (T% X) y) h1
    refine h2.mpr ?_
    refine (hs n).sub_section (ContMDiffAt.sum_section fun i hi => ?_)
    have hi' := ih i (Finset.mem_Iio.1 hi)
    refine ContMDiffAt.smul_section ((contMDiffAt_inner_tangent hi' (hs n)).div₀
      (contMDiffAt_inner_tangent hi' hi') ?_) hi'
    exact inner_self_ne_zero.2 (InnerProductSpace.gramSchmidt_ne_zero i hl)

/-- **Smooth orthonormal frames near a point**: every orthonormal basis `b` of the tangent space at
`x` is the value at `x` of vector fields which are smooth and orthonormal near `x`. -/
theorem exists_orthonormalFrameAt (x : M) {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x)) :
    ∃ W : Fin d → Π y : M, TangentSpace I y, (∀ i, W i x = b i) ∧
      ∀ᶠ y in 𝓝 x, (∀ i, CMDiffAt ∞ (T% (W i)) y) ∧
        ∃ b' : OrthonormalBasis (Fin d) ℝ (TangentSpace I y), ∀ i, b' i = W i y := by
  set t := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let s : Fin d → Π y : M, TangentSpace I y := fun i => FiberBundle.extend E (b i)
  have hsx : (fun i => s i x) = b := funext fun i => FiberBundle.extend_apply_self E (b i)
  have hs : ∀ i, ∀ y ∈ t.baseSet, CMDiffAt ∞ (T% (s i)) y := by
    intro i y hy
    rw [t.contMDiffAt_section_iff (IB := I) (n := ∞) (s := s i) hy]
    refine (contMDiffAt_const (c := (t ⟨x, b i⟩).2)).congr_of_eventuallyEq ?_
    filter_upwards [t.open_baseSet.mem_nhds hy] with z hz
    simp only [s, FiberBundle.extend]
    have h1 := congrArg Prod.snd (t.apply_mk_symm hz (t ⟨x, b i⟩).2)
    exact h1
  have hl : ∀ y ∈ t.baseSet, LinearIndependent ℝ fun i => s i y := by
    intro y hy
    have h1 : (fun i => s i y) =
        ((t.linearEquivAt ℝ x hx).trans (t.linearEquivAt ℝ y hy).symm) ∘ b := by
      funext i
      simp [s, FiberBundle.extend, t]
    rw [h1]
    exact b.toBasis.linearIndependent.map' _ (LinearEquiv.ker _)
  refine ⟨fun i y => InnerProductSpace.gramSchmidtNormed ℝ (fun i => s i y) i, fun i => ?_, ?_⟩
  · have h1 : InnerProductSpace.gramSchmidt ℝ (fun i => s i x) = b := by
      rw [hsx]
      exact InnerProductSpace.gramSchmidt_of_orthogonal ℝ fun i j hij => b.orthonormal.2 hij
    have h2 := b.orthonormal.1 i
    simp only [InnerProductSpace.gramSchmidtNormed, h1]
    rw [h2]
    simp
  · filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    have h2 := InnerProductSpace.gramSchmidtNormed_orthonormal (hl y hy)
    refine ⟨fun i => ?_, OrthonormalBasis.mk h2 ?_,
      fun i => congrFun (OrthonormalBasis.coe_mk h2 _) i⟩
    · have h3 := contMDiffAt_gramSchmidt (fun i => hs i y hy) (hl y hy) i
      have h4 : (0 : ℝ) < inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun i => s i y) i)
          (InnerProductSpace.gramSchmidt ℝ (fun i => s i y) i) :=
        real_inner_self_pos.2 (InnerProductSpace.gramSchmidt_ne_zero i (hl y hy))
      refine ContMDiffAt.smul_section (f := fun z => (‖InnerProductSpace.gramSchmidt ℝ
        (fun i => s i z) i‖ : ℝ)⁻¹) ?_ h3
      have h5 : (fun z => (‖InnerProductSpace.gramSchmidt ℝ (fun i => s i z) i‖ : ℝ)⁻¹) =
          (fun r : ℝ => (√r)⁻¹) ∘ fun z => inner ℝ (InnerProductSpace.gramSchmidt ℝ
            (fun i => s i z) i) (InnerProductSpace.gramSchmidt ℝ (fun i => s i z) i) := by
        funext z
        simp
      rw [h5]
      refine ContMDiffAt.comp y (ContDiffAt.contMDiffAt ?_) (contMDiffAt_inner_tangent h3 h3)
      exact ((contDiffAt_id.sqrt h4.ne').inv (Real.sqrt_pos.2 h4).ne')
    · refine (LinearIndependent.span_eq_top_of_card_eq_finrank' h2.linearIndependent ?_).ge
      have h6 : finrank ℝ (TangentSpace I x) = d := by simpa using finrank_eq_card_basis b.toBasis
      exact (Fintype.card_fin d).trans h6.symm

end frame

/-- **Extension of germs.** A vector field that is smooth near `x` agrees near `x` with a vector
field that is smooth on the whole manifold. -/
theorem exists_contMDiff_eventuallyEq [T2Space M] {x : M} {X : Π y : M, TangentSpace I y}
    (hX : ∀ᶠ y in 𝓝 x, CMDiffAt ∞ (T% X) y) :
    ∃ Y : Π y : M, TangentSpace I y, CMDiff ∞ (T% Y) ∧ ∀ᶠ y in 𝓝 x, Y y = X y := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hX
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hUo.mem_nhds hxU)
  refine ⟨(f : M → ℝ) • X, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport f.contMDiff.contMDiffOn hUo hf
      fun y hy => (hU y hy).contMDiffWithinAt
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]

/-- **Extension of germs** for functions. A function that is smooth on a neighbourhood of `x` agrees
near `x` with a function that is smooth on the whole manifold. -/
theorem ContMDiffOn.exists_contMDiff_eventuallyEq [T2Space M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {U : Set M} (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) {x : M}
    (hU : U ∈ 𝓝 x) : ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (interior_mem_nhds.2 hU)
  refine ⟨fun y => χ y • f y, contMDiff_of_tsupport fun y hy => ?_, ?_⟩
  · exact χ.contMDiffAt.smul (hf.contMDiffAt (mem_interior_iff_mem_nhds.1
      (hχ (tsupport_smul_subset_left _ _ hy))))
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

/-- Every tangent vector is the value of a vector field that is smooth on the whole manifold. -/
theorem exists_contMDiff_apply_eq [T2Space M] (x : M) (v : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧ X x = v := by
  obtain ⟨s, hs, h⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E v
  obtain ⟨X, hX, hXv⟩ := exists_contMDiff_eventuallyEq (X := FiberBundle.extend E v)
    ((eventually_mem_nhds_iff.2 hs).mono fun y hy => h.contMDiffAt hy)
  exact ⟨X, hX, hXv.self_of_nhds.trans (FiberBundle.extend_apply_self E v)⟩

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- **Global vector fields that are an orthonormal frame near `x`**, with a given value at `x`. -/
theorem exists_contMDiff_orthonormalFrame [T2Space M] (x : M) {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x)) :
    ∃ W : Fin d → Π y : M, TangentSpace I y, (∀ i, W i x = b i) ∧ (∀ i, CMDiff ∞ (T% (W i))) ∧
      ∀ᶠ y in 𝓝 x, ∃ b' : OrthonormalBasis (Fin d) ℝ (TangentSpace I y), ∀ i, b' i = W i y := by
  obtain ⟨V, hV, hV'⟩ := exists_orthonormalFrameAt x b
  choose W hW hWV using fun i => exists_contMDiff_eventuallyEq (hV'.mono fun y hy => hy.1 i)
  refine ⟨W, fun i => (hWV i).self_of_nhds.trans (hV i), hW, ?_⟩
  filter_upwards [hV', eventually_all.2 hWV] with y hy hy'
  obtain ⟨b', hb'⟩ := hy.2
  exact ⟨b', fun i => (hb' i).trans (hy' i).symm⟩

end
