/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.LocalIsometry
import Geomlib.Manifold.Riemannian.Product
import Geomlib.Manifold.Riemannian.Rescale
import Mathlib.LinearAlgebra.Trace

/-!
# The curvature of a product of Riemannian manifolds

Let `N × M` have the product metric (`IsProdMetric`), and let `V` and `X` be vector fields on `N`
and on `M`. The vector field `(V, X)` on `N × M` is `prodField V X`.

## Main statements

* `mlieBracket_prodField`: `[(V, X), (W, Y)] = ([V, W], [X, Y])`.
* `IsProdMetric.leviCivitaConnection_prodField`: `∇_{(a, b)} (W, Y) = (∇_a W, ∇_b Y)`.
* `IsProdMetric.curvatureAt_eq`: the curvature is the sum of the two curvatures.
* `IsProdMetric.ricciAt_eq`: `Ric((a, b), (a', b')) = Ric(a, a') + Ric(b, b')`.
* `IsProdMetric.ricciNonneg`: the product of manifolds with `Ric ≥ 0` has `Ric ≥ 0`.
* `IsProdMetric.isContMDiffRiemannianBundle`: the product of smooth metrics is smooth.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (J I) in
/-- The vector field `(V, X)` on `N × M`. -/
def prodField (V : Π y : N, TangentSpace J y) (X : Π x : M, TangentSpace I x) (z : N × M) :
    TangentSpace (J.prod I) z := ((V z.1, X z.2) : E' × E)

variable {V W : Π y : N, TangentSpace J y} {X Y : Π x : M, TangentSpace I x} {z : N × M}

section smooth

variable [IsManifold J ∞ N] [IsManifold I ∞ M]

theorem contMDiffAt_prodField (hV : CMDiffAt ∞ (T% V) z.1) (hX : CMDiffAt ∞ (T% X) z.2) :
    CMDiffAt ∞ (T% (prodField J I V X)) z := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (contMDiff_equivTangentBundleProd_symm (I := J) (M := N) (I' := I) (M' := M)
    ((⟨z.1, V z.1⟩ : TangentBundle J N), (⟨z.2, X z.2⟩ : TangentBundle I M))).comp z
      ((hV.comp z contMDiffAt_fst).prodMk (hX.comp z contMDiffAt_snd))

omit [IsManifold J ∞ N] [IsManifold I ∞ M] in
theorem mvfderiv_comp_fst {f : N → ℝ} (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f z.1)
    (u : TangentSpace (J.prod I) z) :
    mvfderiv (J.prod I) (fun z : N × M => f z.1) z u = mvfderiv J f z.1 u.1 := by
  have h := hf.hasMFDerivAt.comp z (hasMFDerivAt_fst (I := J) (I' := I) z)
  exact congrArg (fun L : E' × E →L[ℝ] ℝ => L u) h.mfderiv

omit [IsManifold J ∞ N] [IsManifold I ∞ M] in
theorem mvfderiv_comp_snd {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f z.2)
    (u : TangentSpace (J.prod I) z) :
    mvfderiv (J.prod I) (fun z : N × M => f z.2) z u = mvfderiv I f z.2 u.2 := by
  have h := hf.hasMFDerivAt.comp z (hasMFDerivAt_snd (I := J) (I' := I) z)
  exact congrArg (fun L : E' × E →L[ℝ] ℝ => L u) h.mfderiv

omit [IsManifold I ∞ M] in
/-- Tangent vectors are equal, if the derivatives of all functions are equal. -/
theorem eq_of_forall_mvfderiv_eq {x : M} [IsManifold I ∞ M] {a b : TangentSpace I x}
    (h : ∀ f : M → ℝ, CMDiffAt ∞ f x → mvfderiv I f x a = mvfderiv I f x b) : a = b := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) x)
  refine L.injective ((SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) (V := E)).2 fun ℓ => ?_)
  have hg : CMDiffAt ∞ (extChartAt I x) x := contMDiffAt_extChartAt
  have h1 : ∀ a : TangentSpace I x, mvfderiv I (fun y => ℓ (extChartAt I x y)) x a = ℓ (L a) :=
    fun a => by
      have h2 := (ℓ.hasFDerivAt.hasMFDerivAt (x := extChartAt I x x)).comp x
        (hg.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [← hL] at h2
      exact congrArg (fun T : E →L[ℝ] ℝ => T a) h2.mfderiv
  have h3 := h _ (ℓ.contDiff.contMDiff.contMDiffAt.comp x hg)
  exact (h1 a).symm.trans (h3.trans (h1 b))

variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E]

/-- **The Lie bracket of vector fields on a product.** -/
theorem mlieBracket_prodField (hV : CMDiffAt ∞ (T% V) z.1) (hW : CMDiffAt ∞ (T% W) z.1)
    (hX : CMDiffAt ∞ (T% X) z.2) (hY : CMDiffAt ∞ (T% Y) z.2) :
    mlieBracket (J.prod I) (prodField J I V X) (prodField J I W Y) z =
      prodField J I (mlieBracket J V W) (mlieBracket I X Y) z := by
  have hVX := contMDiffAt_prodField hV hX
  have hWY := contMDiffAt_prodField hW hY
  have h1 : ∀ {f : N → ℝ}, CMDiffAt ∞ f z.1 → ∀ᶠ z' in 𝓝 z, MDifferentiableAt J 𝓘(ℝ, ℝ) f z'.1 :=
    fun {f} hf => by
      have h : CMDiffAt 1 f z.1 := hf.of_le (by exact_mod_cast le_top)
      exact (continuousAt_fst (p := z)).eventually
        (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono fun _ hy =>
          hy.mdifferentiableAt one_ne_zero)
  have h2 : ∀ {f : M → ℝ}, CMDiffAt ∞ f z.2 → ∀ᶠ z' in 𝓝 z, MDifferentiableAt I 𝓘(ℝ, ℝ) f z'.2 :=
    fun {f} hf => by
      have h : CMDiffAt 1 f z.2 := hf.of_le (by exact_mod_cast le_top)
      exact (continuousAt_snd (p := z)).eventually
        (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono fun _ hy =>
          hy.mdifferentiableAt one_ne_zero)
  refine Prod.ext (eq_of_forall_mvfderiv_eq (I := J) (x := z.1) fun f hf => ?_)
    (eq_of_forall_mvfderiv_eq (I := I) (x := z.2) fun f hf => ?_)
  · have hd := hf.mdifferentiableAt (by simp)
    have h3 := mvfderiv_mlieBracket (hf.comp z contMDiffAt_fst) hVX hWY
    have h4 : ∀ (V : Π y : N, TangentSpace J y) (X : Π x : M, TangentSpace I x),
        (fun z' => mvfderiv (J.prod I) (f ∘ Prod.fst) z' (prodField J I V X z')) =ᶠ[𝓝 z]
          fun z' => mvfderiv J f z'.1 (V z'.1) := fun V X =>
      (h1 hf).mono fun z' hz' => mvfderiv_comp_fst hz' _
    rw [mvfderiv_congr_of_eventuallyEq (h4 W Y), mvfderiv_congr_of_eventuallyEq (h4 V X),
      mvfderiv_comp_fst ((hf.mvfderiv hW le_rfl).mdifferentiableAt (by simp)),
      mvfderiv_comp_fst ((hf.mvfderiv hV le_rfl).mdifferentiableAt (by simp))] at h3
    exact ((mvfderiv_comp_fst hd _).symm.trans h3).trans (mvfderiv_mlieBracket hf hV hW).symm
  · have hd := hf.mdifferentiableAt (by simp)
    have h3 := mvfderiv_mlieBracket (hf.comp z contMDiffAt_snd) hVX hWY
    have h4 : ∀ (V : Π y : N, TangentSpace J y) (X : Π x : M, TangentSpace I x),
        (fun z' => mvfderiv (J.prod I) (f ∘ Prod.snd) z' (prodField J I V X z')) =ᶠ[𝓝 z]
          fun z' => mvfderiv I f z'.2 (X z'.2) := fun V X =>
      (h2 hf).mono fun z' hz' => mvfderiv_comp_snd hz' _
    rw [mvfderiv_congr_of_eventuallyEq (h4 W Y), mvfderiv_congr_of_eventuallyEq (h4 V X),
      mvfderiv_comp_snd ((hf.mvfderiv hY le_rfl).mdifferentiableAt (by simp)),
      mvfderiv_comp_snd ((hf.mvfderiv hX le_rfl).mdifferentiableAt (by simp))] at h3
    exact ((mvfderiv_comp_snd hd _).symm.trans h3).trans (mvfderiv_mlieBracket hf hX hY).symm

end smooth

/-! ### The connection and the curvature -/

namespace IsProdMetric

variable [IsManifold J ∞ N] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]

omit [IsManifold J ∞ N] [IsManifold I ∞ M] in
theorem inner_prodField (hg : IsProdMetric J N I M) (z : N × M) :
    (inner ℝ (prodField J I V X z) (prodField J I W Y z) : ℝ) =
      inner ℝ (V z.1) (W z.1) + inner ℝ (X z.2) (Y z.2) :=
  hg z.1 z.2 _ _ _ _

variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N => TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- **The product of smooth metrics is smooth.** -/
theorem isContMDiffRiemannianBundle [BoundarylessManifold J N] [BoundarylessManifold I M]
    (hg : IsProdMetric J N I M) : IsContMDiffRiemannianBundle (J.prod I) ∞ (E' × E)
      (fun z : N × M => TangentSpace (J.prod I) z) := by
  refine isContMDiffRiemannianBundle_of_charts le_rfl fun z => ?_
  have h1 := isSmoothChart_interiorChartAt (I := J) z.1
  have h2 := isSmoothChart_interiorChartAt (I := I) z.2
  have hz : z ∈ ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).source :=
    ⟨mem_interiorChartAt_source (I := J) z.1, mem_interiorChartAt_source (I := I) z.2⟩
  refine ⟨_, h1.prod h2, hz, ?_⟩
  have ho := ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).open_target
  refine ContDiffOn.contDiffAt ?_ (ho.mem_nhds (OpenPartialHomeomorph.map_source _ hz))
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => ?_
  refine ContDiffOn.congr (f := fun y : E' × E =>
    metricInChart J (interiorChartAt J z.1) y.1 u.1 w.1 +
      metricInChart I (interiorChartAt I z.2) y.2 u.2 w.2) ?_
    fun y hy => hg.metricInChart_prod h1 h2 hy u w
  have h3 := isContDiffMetric_of_isContMDiffRiemannianBundle (I := J) (M := N) le_rfl _ h1
  have h4 := isContDiffMetric_of_isContMDiffRiemannianBundle (I := I) (M := M) le_rfl _ h2
  have h5 : MapsTo Prod.fst ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).target
    (interiorChartAt J z.1).target := fun y hy => hy.1
  have h6 : MapsTo Prod.snd ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).target
    (interiorChartAt I z.2).target := fun y hy => hy.2
  exact (((h3.comp contDiffOn_fst h5).clm_apply contDiffOn_const).clm_apply
    contDiffOn_const).add (((h4.comp contDiffOn_snd h6).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const)

variable [IsContMDiffRiemannianBundle (J.prod I) ∞ (E' × E)
  (fun z : N × M => TangentSpace (J.prod I) z)]

/-- **The Levi-Civita connection of a product**: `∇_{(V, X)} (W, Y) = (∇_V W, ∇_X Y)`. -/
theorem leviCivitaConnection_prodField (hg : IsProdMetric J N I M)
    (hV : CMDiffAt ∞ (T% V) z.1) (hW : CMDiffAt ∞ (T% W) z.1)
    (hX : CMDiffAt ∞ (T% X) z.2) (hY : CMDiffAt ∞ (T% Y) z.2) :
    leviCivitaConnection (J.prod I) (N × M) (prodField J I W Y) z (prodField J I V X z) =
      prodField J I (fun y => leviCivitaConnection J N W y (V y))
        (fun x => leviCivitaConnection I M Y x (X x)) z := by
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨A, hA, hA1⟩ : ∃ A : Π y : N, TangentSpace J y, CMDiffAt ∞ (T% A) z.1 ∧ A z.1 = w.1 :=
    ⟨_, FiberBundle.contMDiffAt_extend J E' _, FiberBundle.extend_apply_self E' _⟩
  obtain ⟨B, hB, hB1⟩ : ∃ B : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% B) z.2 ∧ B z.2 = w.2 :=
    ⟨_, FiberBundle.contMDiffAt_extend I E _, FiberBundle.extend_apply_self E _⟩
  have hw : w = prodField J I A B z := Prod.ext hA1.symm hB1.symm
  have hd : ∀ {P Q : Π y : N, TangentSpace J y} {R S : Π x : M, TangentSpace I x},
      CMDiffAt ∞ (T% P) z.1 → CMDiffAt ∞ (T% Q) z.1 → CMDiffAt ∞ (T% R) z.2 →
      CMDiffAt ∞ (T% S) z.2 → ∀ u : TangentSpace (J.prod I) z,
      mvfderiv (J.prod I) (fun z : N × M =>
        (inner ℝ (prodField J I P R z) (prodField J I Q S z) : ℝ)) z u =
        mvfderiv J (fun y => (inner ℝ (P y) (Q y) : ℝ)) z.1 u.1 +
          mvfderiv I (fun x => (inner ℝ (R x) (S x) : ℝ)) z.2 u.2 := by
    intro P Q R S hP hQ hR hS u
    have h1 : MDifferentiableAt J 𝓘(ℝ, ℝ) (fun y => (inner ℝ (P y) (Q y) : ℝ)) z.1 :=
      MDifferentiableAt.inner_bundle (mdiffAt_vectorField hP) (mdiffAt_vectorField hQ)
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => (inner ℝ (R x) (S x) : ℝ)) z.2 :=
      MDifferentiableAt.inner_bundle (mdiffAt_vectorField hR) (mdiffAt_vectorField hS)
    have h3 : (fun z : N × M => (inner ℝ (prodField J I P R z) (prodField J I Q S z) : ℝ)) =
        fun z => (inner ℝ (P z.1) (Q z.1) : ℝ) + inner ℝ (R z.2) (S z.2) :=
      funext fun z => hg.inner_prodField z
    have h4 : MDifferentiableAt (J.prod I) 𝓘(ℝ, ℝ)
        (fun z : N × M => (inner ℝ (P z.1) (Q z.1) : ℝ)) z := h1.comp z mdifferentiableAt_fst
    have h5 : MDifferentiableAt (J.prod I) 𝓘(ℝ, ℝ)
        (fun z : N × M => (inner ℝ (R z.2) (S z.2) : ℝ)) z := h2.comp z mdifferentiableAt_snd
    rw [h3]
    exact (congrArg (fun L => L u) (mvfderiv_fun_add h4 h5)).trans
      (congrArg₂ (· + ·) (mvfderiv_comp_fst h1 u) (mvfderiv_comp_snd h2 u))
  rw [hw, hg.inner_prodField, leviCivitaConnection_apply_inner (J.prod I)
    (mdiffAt_vectorField (contMDiffAt_prodField hV hX))
    (mdiffAt_vectorField (contMDiffAt_prodField hW hY))
    (mdiffAt_vectorField (contMDiffAt_prodField hA hB)),
    leviCivitaConnection_apply_inner J (mdiffAt_vectorField hV) (mdiffAt_vectorField hW)
      (mdiffAt_vectorField hA),
    leviCivitaConnection_apply_inner I (mdiffAt_vectorField hX) (mdiffAt_vectorField hY)
      (mdiffAt_vectorField hB),
    hd hW hA hY hB, hd hA hV hB hX, hd hV hW hX hY]
  simp only [mlieBracket_prodField hV hA hX hB, mlieBracket_prodField hW hV hY hX,
    mlieBracket_prodField hA hW hB hY, hg.inner_prodField]
  simp only [prodField]
  ring

/-- **The curvature of a product** is the sum of the two curvatures. -/
theorem curvatureAt_eq [T2Space N] [T2Space M] (hg : IsProdMetric J N I M) (z : N × M)
    (u v w : TangentSpace (J.prod I) z) : curvatureAt (J.prod I) z u v w =
      ((curvatureAt J z.1 u.1 v.1 w.1, curvatureAt I z.2 u.2 v.2 w.2) : E' × E) := by
  obtain ⟨A, hA, hA1⟩ := exists_contMDiff_apply_eq (I := J) z.1 u.1
  obtain ⟨B, hB, hB1⟩ := exists_contMDiff_apply_eq (I := J) z.1 v.1
  obtain ⟨C, hC, hC1⟩ := exists_contMDiff_apply_eq (I := J) z.1 w.1
  obtain ⟨X, hX, hX1⟩ := exists_contMDiff_apply_eq (I := I) z.2 u.2
  obtain ⟨Y, hY, hY1⟩ := exists_contMDiff_apply_eq (I := I) z.2 v.2
  obtain ⟨Z, hZ, hZ1⟩ := exists_contMDiff_apply_eq (I := I) z.2 w.2
  have hu : prodField J I A X z = u := Prod.ext hA1 hX1
  have hv : prodField J I B Y z = v := Prod.ext hB1 hY1
  have hw : prodField J I C Z z = w := Prod.ext hC1 hZ1
  rw [curvatureField_eq_curvatureAt' (contMDiffAt_prodField (hA _) (hX _))
    (contMDiffAt_prodField (hB _) (hY _)) (contMDiffAt_prodField (hC _) (hZ _)) hu hv hw,
    curvatureField_eq_curvatureAt' (hA _) (hB _) (hC _) hA1 hB1 hC1,
    curvatureField_eq_curvatureAt' (hX _) (hY _) (hZ _) hX1 hY1 hZ1]
  have h1 : ∀ {P : Π y : N, TangentSpace J y} {R : Π x : M, TangentSpace I x},
      CMDiff ∞ (T% P) → CMDiff ∞ (T% R) →
      (fun z' : N × M => leviCivitaConnection (J.prod I) (N × M) (prodField J I C Z) z'
        (prodField J I P R z')) = prodField J I (fun y => leviCivitaConnection J N C y (P y))
          (fun x => leviCivitaConnection I M Z x (R x)) := fun hP hR => funext fun z' =>
    hg.leviCivitaConnection_prodField (hP _) (hC _) (hR _) (hZ _)
  have h2 : ∀ {P Q : Π y : N, TangentSpace J y} {R S : Π x : M, TangentSpace I x},
      CMDiff ∞ (T% P) → CMDiff ∞ (T% Q) → CMDiff ∞ (T% R) → CMDiff ∞ (T% S) →
      leviCivitaConnection (J.prod I) (N × M)
        (prodField J I (fun y => leviCivitaConnection J N C y (P y))
          (fun x => leviCivitaConnection I M Z x (R x))) z (prodField J I Q S z) =
        prodField J I (fun y => leviCivitaConnection J N
          (fun y => leviCivitaConnection J N C y (P y)) y (Q y))
          (fun x => leviCivitaConnection I M
            (fun x => leviCivitaConnection I M Z x (R x)) x (S x)) z := fun hP hQ hR hS =>
    hg.leviCivitaConnection_prodField (hQ _) (contMDiffAt_leviCivitaConnection (hP _) (hC _))
      (hS _) (contMDiffAt_leviCivitaConnection (hR _) (hZ _))
  rw [curvatureField, h1 hB hY, h1 hA hX, h2 hB hA hY hX, h2 hA hB hX hY,
    mlieBracket_prodField (hA _) (hB _) (hX _) (hY _),
    hg.leviCivitaConnection_prodField (contMDiffAt_mlieBracket (hA _) (hB _)) (hC _)
      (contMDiffAt_mlieBracket (hX _) (hY _)) (hZ _)]
  rfl

/-- **The Ricci tensor of a product.** -/
theorem ricciAt_eq [T2Space N] [T2Space M] (hg : IsProdMetric J N I M) (z : N × M)
    (v w : TangentSpace (J.prod I) z) :
    ricciAt (J.prod I) z v w = ricciAt J z.1 v.1 w.1 + ricciAt I z.2 v.2 w.2 := by
  have h : (curvatureEnd (J.prod I) z v w : E' × E →ₗ[ℝ] E' × E) =
      LinearMap.prodMap (curvatureEnd J z.1 v.1 w.1 : E' →ₗ[ℝ] E')
        (curvatureEnd I z.2 v.2 w.2 : E →ₗ[ℝ] E) :=
    LinearMap.ext fun u => hg.curvatureAt_eq z u v w
  refine (ricciAt_eq_trace z v w).trans ((congrArg (LinearMap.trace ℝ (E' × E)) h).trans ?_)
  exact (LinearMap.trace_prodMap' _ _).trans (congrArg₂ (· + ·)
    (ricciAt_eq_trace (I := J) z.1 v.1 w.1).symm (ricciAt_eq_trace (I := I) z.2 v.2 w.2).symm)

/-- **The product of two manifolds with `Ric ≥ 0`** has `Ric ≥ 0`. -/
theorem ricciNonneg [T2Space N] [T2Space M] (hg : IsProdMetric J N I M) (hN : RicciNonneg J N)
    (hM : RicciNonneg I M) : RicciNonneg (J.prod I) (N × M) := fun z v => by
  rw [hg.ricciAt_eq]
  exact add_nonneg (hN _ _) (hM _ _)

end IsProdMetric

end
