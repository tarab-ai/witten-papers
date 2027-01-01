/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Geodesic
import Geomlib.Manifold.Riemannian.ProductCurvature

/-!
# The connection along a map

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

`Φ : M → M'` is smooth near a point `x`, and `M'` has a Riemannian metric. For a vector field `Y` of
`M` the field `dΦ Y` along `Φ` has a covariant derivative `D_q (dΦ Y)` in the direction of a tangent
vector `q` at `x`. In an orthonormal frame `W₁, …, W_d` of `M'` near `Φ x` it is
`∑ₐ (q ⟪Wₐ, dΦ Y⟫) Wₐ + ⟪Wₐ, dΦ Y⟫ ∇_{dΦ q} Wₐ`. Nothing is assumed about the rank of `dΦ` or about
the boundaries of `M` and `M'`.

## Main definitions

* `connectionAlong W Φ Y x q`: the vector `D_q (dΦ Y)`.

## Main statements

* `mvfderiv_inner_mfderiv_mfderiv`: `q ⟪dΦ Y, dΦ Z⟫ = ⟪D_q (dΦ Y), dΦ Z⟫ + ⟪dΦ Y, D_q (dΦ Z)⟫`.
* `connectionAlong_sub_swap`: `D_X (dΦ Y) - D_Y (dΦ X) = dΦ [X, Y]`.
* `inner_connectionAlong`: the formula of Koszul for the tensor `⟪dΦ ·, dΦ ·⟫`.
* `IsParallelOn.hasDerivWithinAt_inner_mfderiv`: for a field `V` that is parallel along `Φ ∘ c`,
  `d/dt ⟪V, dΦ Y⟫ = ⟪V, D_{c'} (dΦ Y)⟫`.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

section products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of a finite sum of products of functions. -/
theorem mvfderiv_fun_finset_sum_mul {κ : Type*} (s : Finset κ) {f g : κ → M → ℝ} {x : M}
    (hf : ∀ a, MDiffAt (f a) x) (hg : ∀ a, MDiffAt (g a) x) (q : TangentSpace I x) :
    d% (fun y => ∑ a ∈ s, f a y * g a y) x q =
      ∑ a ∈ s, (f a x * d% (g a) x q + d% (f a) x q * g a x) := by
  rw [mvfderiv_fun_finset_sum s (f := fun a y => f a y * g a y) fun a => (hf a).mul (hg a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mvfderiv_fun_mul (hf a) (hg a)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [RiemannianBundle (fun x : M' => TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' => TangentSpace I' x)]

/-- The Hessian is symmetric at a point where the function is smooth. -/
theorem hessAt_comm_of_contMDiffAt {φ : M' → ℝ} {z : M'} (hφ : CMDiffAt ∞ φ z)
    (u v : TangentSpace I' z) : hessAt I' φ z u v = hessAt I' φ z v u := by
  have hU : CMDiffAt ∞ (T% (FiberBundle.extend E' u : Π y : M', TangentSpace I' y)) z :=
    FiberBundle.contMDiffAt_extend I' E' u
  have hV : CMDiffAt ∞ (T% (FiberBundle.extend E' v : Π y : M', TangentSpace I' y)) z :=
    FiberBundle.contMDiffAt_extend I' E' v
  have h1 := mvfderiv_mlieBracket hφ hU hV
  rw [← leviCivitaConnection_sub_swap (mdiffAt_vectorField hU) (mdiffAt_vectorField hV),
    map_sub] at h1
  have h2 := hessAt_apply hφ hV u
  have h3 := hessAt_apply hφ hU v
  simp only [FiberBundle.extend_apply_self] at h1 h2 h3
  rw [h2, h3]
  linarith

variable {d : ℕ} {W : Fin d → Π z : M', TangentSpace I' z} {Φ : M → M'} {x : M}
  {X Y Z : Π x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The function `⟪A ∘ Φ, dΦ Y⟫` is smooth. -/
theorem contMDiffAt_inner_mfderiv {A : Π z : M', TangentSpace I' z} (hΦ : CMDiffAt ∞ Φ x)
    (hA : CMDiffAt ∞ (T% A) (Φ x)) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (fun y => (inner ℝ (A (Φ y)) (mfderiv I I' Φ y (Y y)) : ℝ)) x := by
  have h1 : ContMDiffAt I I'.tangent ∞
      (fun y => (⟨Φ y, mfderiv I I' Φ y (Y y)⟩ : TangentBundle I' M')) x :=
    (ContMDiffAt.contMDiffAt_tangentMap (X := (⟨x, Y x⟩ : TangentBundle I M)) hΦ le_rfl).comp x hY
  exact ContMDiffAt.inner_bundle (hA.comp x hΦ) h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The function `⟪dΦ Y, dΦ Z⟫` is smooth. -/
theorem contMDiffAt_inner_mfderiv_mfderiv (hΦ : CMDiffAt ∞ Φ x) (hY : CMDiffAt ∞ (T% Y) x)
    (hZ : CMDiffAt ∞ (T% Z) x) : CMDiffAt ∞
      (fun y => (inner ℝ (mfderiv I I' Φ y (Y y)) (mfderiv I I' Φ y (Z y)) : ℝ)) x := by
  have h1 : ∀ {Y : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% Y) x → ContMDiffAt I I'.tangent ∞
      (fun y => (⟨Φ y, mfderiv I I' Φ y (Y y)⟩ : TangentBundle I' M')) x := fun {Y} hY =>
    (ContMDiffAt.contMDiffAt_tangentMap (X := (⟨x, Y x⟩ : TangentBundle I M)) hΦ le_rfl).comp x hY
  exact ContMDiffAt.inner_bundle (h1 hY) (h1 hZ)

/-- **The derivative `D_q (dΦ Y)` of the field `dΦ Y` along `Φ`**, in an orthonormal frame `W` of
`M'` near `Φ x`. -/
def connectionAlong (W : Fin d → Π z : M', TangentSpace I' z) (Φ : M → M')
    (Y : Π x : M, TangentSpace I x) (x : M) (q : TangentSpace I x) : TangentSpace I' (Φ x) :=
  ∑ a, (d% (fun y => (inner ℝ (W a (Φ y)) (mfderiv I I' Φ y (Y y)) : ℝ)) x q • W a (Φ x) +
    (inner ℝ (W a (Φ x)) (mfderiv I I' Φ x (Y x)) : ℝ) •
      leviCivitaConnection I' M' (W a) (Φ x) (mfderiv I I' Φ x q))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- `D_q (dΦ Y)` is linear in `q`. -/
theorem connectionAlong_sum_smul {κ : Type*} (s : Finset κ) (r : κ → ℝ)
    (q : κ → TangentSpace I x) : connectionAlong W Φ Y x (∑ i ∈ s, r i • q i) =
      ∑ i ∈ s, r i • connectionAlong W Φ Y x (q i) := by
  simp only [connectionAlong, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_smul]
  · exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

section frame

variable (hΦ : CMDiffAt ∞ Φ x) (hW : ∀ a, CMDiff ∞ (T% (W a)))
  (hW' : ∀ᶠ z in 𝓝 (Φ x), ∃ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I' z),
    ∀ a, b a = W a z)

include hΦ hW hW'

omit [FiniteDimensional ℝ E] in
/-- **The connection along a map is compatible with the metric.** -/
theorem mvfderiv_inner_mfderiv_mfderiv (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x)
    (q : TangentSpace I x) :
    d% (fun y => (inner ℝ (mfderiv I I' Φ y (Y y)) (mfderiv I I' Φ y (Z y)) : ℝ)) x q =
      inner ℝ (connectionAlong W Φ Y x q) (mfderiv I I' Φ x (Z x)) +
        inner ℝ (mfderiv I I' Φ x (Y x)) (connectionAlong W Φ Z x q) := by
  have h1 : ∀ᶠ y in 𝓝 x, (inner ℝ (mfderiv I I' Φ y (Y y)) (mfderiv I I' Φ y (Z y)) : ℝ) =
      ∑ a, (inner ℝ (W a (Φ y)) (mfderiv I I' Φ y (Y y)) : ℝ) *
        inner ℝ (W a (Φ y)) (mfderiv I I' Φ y (Z y)) := by
    filter_upwards [hΦ.continuousAt.eventually hW'] with y hy
    obtain ⟨b, hb⟩ := hy
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun a _ => by rw [hb, real_inner_comm (W a (Φ y))]
  have h2 : ∀ {Y : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% Y) x → ∀ a, MDiffAt
      (fun y => (inner ℝ (W a (Φ y)) (mfderiv I I' Φ y (Y y)) : ℝ)) x := fun hY a =>
    mdiffAt_function (contMDiffAt_inner_mfderiv hΦ (hW a _) hY)
  rw [mvfderiv_congr_of_eventuallyEq h1, mvfderiv_fun_finset_sum_mul _ (h2 hY) (h2 hZ)]
  obtain ⟨b, hb⟩ := hW'.self_of_nhds
  -- the terms with the connection of `M'` cancel
  have h3 : ∀ u v : TangentSpace I' (Φ x), ∑ a, ((inner ℝ (W a (Φ x)) u : ℝ) *
      inner ℝ (leviCivitaConnection I' M' (W a) (Φ x) (mfderiv I I' Φ x q)) v +
        inner ℝ (W a (Φ x)) v *
          inner ℝ u (leviCivitaConnection I' M' (W a) (Φ x) (mfderiv I I' Φ x q))) = 0 := by
    intro u v
    have h4 : ∀ (u v : TangentSpace I' (Φ x)) a, (inner ℝ (W a (Φ x)) u : ℝ) *
        inner ℝ (leviCivitaConnection I' M' (W a) (Φ x) (mfderiv I I' Φ x q)) v =
        ∑ c, (inner ℝ (W a (Φ x)) u : ℝ) * inner ℝ (W c (Φ x)) v *
          inner ℝ (W c (Φ x)) (leviCivitaConnection I' M' (W a) (Φ x) (mfderiv I I' Φ x q)) := by
      intro u v a
      rw [← b.sum_inner_mul_inner (leviCivitaConnection I' M' (W a) (Φ x) _) v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hb, real_inner_comm (W c (Φ x)) (leviCivitaConnection I' M' (W a) (Φ x) _)]
      ring
    rw [Finset.sum_add_distrib]
    simp only [fun a => real_inner_comm
      (leviCivitaConnection I' M' (W a) (Φ x) (mfderiv I I' Φ x q)) u, h4]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [inner_leviCivitaConnection_frame hW hW' (mfderiv I I' Φ x q) a c]
    ring
  rw [connectionAlong, connectionAlong, sum_inner, inner_sum, ← Finset.sum_add_distrib,
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (neg_eq_zero.2 (h3 (mfderiv I I' Φ x (Y x)) (mfderiv I I' Φ x (Z x))))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (W a (Φ x)) (mfderiv I I' Φ x (Y x))]
  ring

/-- **The connection along a map has no torsion.** -/
theorem connectionAlong_sub_swap (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    connectionAlong W Φ Y x (X x) - connectionAlong W Φ X x (Y x) =
      mfderiv I I' Φ x (mlieBracket I X Y x) := by
  refine eq_of_forall_mvfderiv_eq fun φ hφ => ?_
  obtain ⟨b, hb⟩ := hW'.self_of_nhds
  have hd : ∀ {f : M' → ℝ}, CMDiffAt ∞ f (Φ x) → ∀ᶠ y in 𝓝 x, ∀ u : TangentSpace I y,
      d% (fun y => f (Φ y)) y u = d% f (Φ y) (mfderiv I I' Φ y u) := by
    intro f hf
    have h1 : ∀ᶠ z in 𝓝 (Φ x), MDiffAt f z := by
      have h : CMDiffAt 1 f (Φ x) := hf.of_le (by exact_mod_cast le_top)
      exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
        fun _ hy => hy.mdifferentiableAt one_ne_zero
    have h2 : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I' Φ y := by
      have h : ContMDiffAt I I' 1 Φ x := hΦ.of_le (by exact_mod_cast le_top)
      exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
        fun _ hy => hy.mdifferentiableAt one_ne_zero
    filter_upwards [hΦ.continuousAt.eventually h1, h2] with y h3 h4 u
    exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L u) (mfderiv_comp y h3 h4)
  have hg : ∀ a, CMDiffAt ∞ (fun z => d% φ z (W a z)) (Φ x) := fun a =>
    hφ.mvfderiv (hW a _) le_rfl
  -- the second derivative of `φ ∘ Φ`
  have key : ∀ {Y : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% Y) x → ∀ q : TangentSpace I x,
      d% (fun y => d% (fun y => φ (Φ y)) y (Y y)) x q = d% φ (Φ x) (connectionAlong W Φ Y x q) +
        hessAt I' φ (Φ x) (mfderiv I I' Φ x q) (mfderiv I I' Φ x (Y x)) := by
    intro Y hY q
    have h1 : ∀ᶠ y in 𝓝 x, d% (fun y => φ (Φ y)) y (Y y) =
        ∑ a, (inner ℝ (W a (Φ y)) (mfderiv I I' Φ y (Y y)) : ℝ) * d% φ (Φ y) (W a (Φ y)) := by
      filter_upwards [hΦ.continuousAt.eventually hW', hd hφ] with y hy hy'
      obtain ⟨b, hb⟩ := hy
      rw [hy']
      conv_lhs => rw [← b.sum_repr (mfderiv I I' Φ y (Y y)), map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, b.repr_apply_apply, hb, smul_eq_mul]
    have h2 : ∀ a, MDiffAt (fun y => (inner ℝ (W a (Φ y)) (mfderiv I I' Φ y (Y y)) : ℝ)) x :=
      fun a => mdiffAt_function (contMDiffAt_inner_mfderiv hΦ (hW a _) hY)
    have h3 : ∀ a, MDiffAt (fun y => d% φ (Φ y) (W a (Φ y))) x := fun a =>
      mdiffAt_function ((hg a).comp x hΦ)
    rw [mvfderiv_congr_of_eventuallyEq h1, mvfderiv_fun_finset_sum_mul _ h2 h3]
    simp only [fun a => (hd (hg a)).self_of_nhds q]
    have h4 : hessAt I' φ (Φ x) (mfderiv I I' Φ x q) (mfderiv I I' Φ x (Y x)) =
        ∑ a, (inner ℝ (W a (Φ x)) (mfderiv I I' Φ x (Y x)) : ℝ) *
          hessAt I' φ (Φ x) (mfderiv I I' Φ x q) (W a (Φ x)) := by
      rw [hessAt]
      conv_lhs => rw [← b.sum_repr (mfderiv I I' Φ x (Y x)), inner_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [real_inner_smul_right, b.repr_apply_apply, hb]
        rfl
    rw [h4, connectionAlong, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hessAt_apply hφ (hW a _), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h1 := mvfderiv_mlieBracket (f := fun y => φ (Φ y)) (hφ.comp x hΦ) hX hY
  rw [(hd hφ).self_of_nhds, key hY, key hX, hessAt_comm_of_contMDiffAt hφ] at h1
  rw [h1, map_sub]
  ring

/-- **The formula of Koszul** for the connection along a map. -/
theorem inner_connectionAlong (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x)
    (hZ : CMDiffAt ∞ (T% Z) x) :
    (inner ℝ (connectionAlong W Φ Y x (X x)) (mfderiv I I' Φ x (Z x)) : ℝ) =
      (d% (fun y => (inner ℝ (mfderiv I I' Φ y (Y y)) (mfderiv I I' Φ y (Z y)) : ℝ)) x (X x) +
        d% (fun y => (inner ℝ (mfderiv I I' Φ y (Z y)) (mfderiv I I' Φ y (X y)) : ℝ)) x (Y x) -
        d% (fun y => (inner ℝ (mfderiv I I' Φ y (X y)) (mfderiv I I' Φ y (Y y)) : ℝ)) x (Z x) -
        inner ℝ (mfderiv I I' Φ x (Y x)) (mfderiv I I' Φ x (mlieBracket I X Z x)) -
        inner ℝ (mfderiv I I' Φ x (Z x)) (mfderiv I I' Φ x (mlieBracket I Y X x)) +
        inner ℝ (mfderiv I I' Φ x (X x)) (mfderiv I I' Φ x (mlieBracket I Z Y x))) / 2 := by
  rw [mvfderiv_inner_mfderiv_mfderiv hΦ hW hW' hY hZ,
    mvfderiv_inner_mfderiv_mfderiv hΦ hW hW' hZ hX,
    mvfderiv_inner_mfderiv_mfderiv hΦ hW hW' hX hY, ← connectionAlong_sub_swap hΦ hW hW' hX hZ,
    ← connectionAlong_sub_swap hΦ hW hW' hY hX, ← connectionAlong_sub_swap hΦ hW hW' hZ hY]
  simp only [inner_sub_right]
  rw [real_inner_comm (connectionAlong W Φ Y x (Z x)),
    real_inner_comm (connectionAlong W Φ Z x (Y x)),
    real_inner_comm (connectionAlong W Φ X x (Z x)),
    real_inner_comm (connectionAlong W Φ Y x (X x))]
  ring

end frame

omit [FiniteDimensional ℝ E] in
/-- **The derivative of `⟪V, dΦ Y⟫` along a curve**, for a field `V` that is parallel along
`Φ ∘ c`. -/
theorem IsParallelOn.hasDerivWithinAt_inner_mfderiv {c : ℝ → M} {t : ℝ} {s : Set ℝ}
    {V : ∀ t, TangentSpace I' (Φ (c t))} (hV : IsParallelOn I' (fun t => Φ (c t)) V s) (ht : t ∈ s)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c t) (hΦ : CMDiffAt ∞ Φ (c t))
    (hW : ∀ a, CMDiff ∞ (T% (W a))) (hW' : ∀ᶠ z in 𝓝 (Φ (c t)),
      ∃ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I' z), ∀ a, b a = W a z)
    (hY : CMDiffAt ∞ (T% Y) (c t)) :
    HasDerivWithinAt (fun r => (inner ℝ (V r) (mfderiv I I' Φ (c r) (Y (c r))) : ℝ))
      (inner ℝ (V t) (connectionAlong W Φ Y (c t) (velocity I c t))) s t := by
  have hv : velocity I' (fun t => Φ (c t)) t = mfderiv I I' Φ (c t) (velocity I c t) :=
    congrArg (fun L : ℝ →L[ℝ] E' => L 1)
      (mfderiv_comp t (hΦ.mdifferentiableAt (by simp)) hc)
  have h1 : ∀ᶠ r in 𝓝 t, (inner ℝ (V r) (mfderiv I I' Φ (c r) (Y (c r))) : ℝ) =
      ∑ a, (inner ℝ (V r) (W a (Φ (c r))) : ℝ) *
        inner ℝ (W a (Φ (c r))) (mfderiv I I' Φ (c r) (Y (c r))) := by
    filter_upwards [(hΦ.continuousAt.comp hc.continuousAt).eventually hW'] with r hr
    obtain ⟨b, hb⟩ := hr
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun a _ => by
      rw [hb]
      rfl
  have h2 : ∀ a, HasDerivWithinAt
      (fun r => (inner ℝ (W a (Φ (c r))) (mfderiv I I' Φ (c r) (Y (c r))) : ℝ))
      (d% (fun y => (inner ℝ (W a (Φ y)) (mfderiv I I' Φ y (Y y)) : ℝ)) (c t) (velocity I c t))
      s t := fun a => (hasDerivAt_comp_velocity (I := I)
      (mdiffAt_function (contMDiffAt_inner_mfderiv hΦ (hW a _) hY)) hc).hasDerivWithinAt
  have h3 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
    (hV (W a) (hW a) t ht).mul (h2 a)
  refine (h3.congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds)
    h1.self_of_nhds).congr_deriv ?_
  rw [connectionAlong, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hv]
  ring

end
