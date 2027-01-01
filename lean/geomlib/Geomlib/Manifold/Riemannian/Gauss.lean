/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureIdentities
import Geomlib.Manifold.Riemannian.Examples

/-!
# The Gauss equation

`F : M → V` is a smooth map to a Euclidean space `V`, and the metric of `M` is induced by `F`:
`⟪u, v⟫ = ⟪dF u, dF v⟫`.

## Definitions

* `IsIsometricImmersion I F`: `F` is smooth and induces the metric of `M`.
* `secondFundamentalAt I F x u v`: the second fundamental form, the difference of the derivative in
  `V` and of the Levi-Civita connection. It takes values in the normal space.

## Main statements

* `IsIsometricImmersion.mvfderiv_eq`: `D_u (dF Y) = dF (∇_u Y) + II(u, Y)`.
* `IsIsometricImmersion.inner_secondFundamentalAt`: `II(u, v)` is normal to `M`.
* `IsIsometricImmersion.secondFundamentalAt_comm`: `II(u, v) = II(v, u)`.
* `IsIsometricImmersion.inner_curvatureAt`: **the Gauss equation**,
  `⟪R(u, v) w, z⟫ = ⟪II(u, z), II(v, w)⟫ - ⟪II(v, z), II(u, w)⟫`.
* `leviCivitaConnection_vectorSpace`, `curvatureAt_vectorSpace`: on a Euclidean space the
  connection is the derivative, and the curvature is `0`.
* `curvatureAt_sphere`: `R(u, v) w = ⟪v, w⟫ u - ⟪u, w⟫ v` on the unit sphere.
* `ricciAt_sphere`, `riemannNorm_sq_sphere`: `Ric = (n - 1) g` and `|R|² = 2 n (n - 1)` there.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Functions with values in a Euclidean space -/

/-- The product rule for the inner product of two functions with values in a Euclidean space. -/
theorem mvfderiv_inner_vectorSpace {A B : M → V} {x : M} (hA : MDiffAt A x) (hB : MDiffAt B x)
    (u : TangentSpace I x) : d% (fun y => (inner ℝ (A y) (B y) : ℝ)) x u =
      inner ℝ (d% A x u) (B x) + inner ℝ (A x) (d% B x u) := by
  have h : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => (inner ℝ (A y) (B y) : ℝ)) x
      ((fderivInnerCLM ℝ (A x, B x)).comp ((d% A x).prod (d% B x)) : TangentSpace I x →L[ℝ] ℝ) :=
    ⟨hA.hasMFDerivAt.1.inner hB.hasMFDerivAt.1, by
      simpa using! hA.hasMFDerivAt.2.inner ℝ hB.hasMFDerivAt.2⟩
  have h4 : d% (fun y => (inner ℝ (A y) (B y) : ℝ)) x u = _ := congrArg (fun L => L u) h.mfderiv
  rw [h4]
  exact add_comm _ _

variable [IsManifold I ∞ M]

/-- `[X, Y] f = X (Y f) - Y (X f)` for functions `f` with values in a Euclidean space. -/
theorem mvfderiv_mlieBracket_vectorSpace [FiniteDimensional ℝ E] {F : M → V} {x : M}
    {X Y : Π x : M, TangentSpace I x} (hF : CMDiffAt ∞ F x) (hX : CMDiffAt ∞ (T% X) x)
    (hY : CMDiffAt ∞ (T% Y) x) : d% F x (mlieBracket I X Y x) =
      d% (fun y => d% F y (Y y)) x (X x) - d% (fun y => d% F y (X y)) x (Y x) := by
  have h1 : ∀ {G : M → V} {y : M} (e : V), MDiffAt G y → ∀ u : TangentSpace I y,
      d% (fun y => (inner ℝ (G y) e : ℝ)) y u = inner ℝ (d% G y u) e := by
    intro G y e hG u
    rw [mvfderiv_inner_vectorSpace hG mdifferentiableAt_const, mvfderiv_const]
    simp
  refine ext_inner_right ℝ fun e => ?_
  have hFe : CMDiffAt ∞ (fun y => (inner ℝ (F y) e : ℝ)) x :=
    (contDiff_id.inner ℝ contDiff_const).contMDiff.contMDiffAt.comp x hF
  have hF1 : ∀ᶠ y in 𝓝 x, MDiffAt F y := by
    have h : CMDiffAt 1 F x := hF.of_le (by exact_mod_cast le_top)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
      fun _ hy => hy.mdifferentiableAt one_ne_zero
  have h2 : ∀ {Z : Π x : M, TangentSpace I x},
      (fun y => d% (fun y => (inner ℝ (F y) e : ℝ)) y (Z y)) =ᶠ[𝓝 x]
        fun y => (inner ℝ (d% F y (Z y)) e : ℝ) :=
    hF1.mono fun y hy => h1 e hy _
  have h3 := mvfderiv_mlieBracket hFe hX hY
  rw [mvfderiv_congr_of_eventuallyEq h2, mvfderiv_congr_of_eventuallyEq h2,
    h1 e (hF.mdifferentiableAt (by simp)),
    h1 e ((hF.mvfderiv hX le_rfl).mdifferentiableAt (by simp)),
    h1 e ((hF.mvfderiv hY le_rfl).mdifferentiableAt (by simp))] at h3
  rw [h3, inner_sub_left]

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-! ### Isometric immersions -/

variable (I) in
/-- `F : M → V` is smooth, and the metric of `M` is induced by `F`: `⟪dF u, dF v⟫ = ⟪u, v⟫`. -/
structure IsIsometricImmersion (F : M → V) : Prop where
  contMDiff : CMDiff ∞ F
  inner_eq : ∀ (x : M) (u v : TangentSpace I x),
    (inner ℝ (d% F x u) (d% F x v) : ℝ) = inner ℝ u v

variable [FiniteDimensional ℝ E]

variable (I) in
/-- **The second fundamental form** of `F : M → V`, with values in `V`: the derivative in `V` minus
the Levi-Civita connection. The vector `v` is extended to a vector field that is constant in the
trivialization at `x`. -/
def secondFundamentalAt (F : M → V) (x : M) (u v : TangentSpace I x) : V :=
  d% (fun y => d% F y (FiberBundle.extend E v y)) x u -
    d% F x (leviCivitaConnection I M (FiberBundle.extend E v) x u)

namespace IsIsometricImmersion

variable {F : M → V} {x : M} {X Y Z : Π x : M, TangentSpace I x}

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [FiniteDimensional ℝ E] in
theorem mdiffAt_mvfderiv (hF : IsIsometricImmersion I F) (hY : CMDiffAt ∞ (T% Y) x) :
    MDiffAt (fun y => d% F y (Y y)) x :=
  ((hF.contMDiff x).mvfderiv hY le_rfl).mdifferentiableAt (by simp)

/-- **The Levi-Civita connection is the tangential part of the derivative in `V`.** -/
theorem inner_mvfderiv_mvfderiv (hF : IsIsometricImmersion I F) (hY : CMDiffAt ∞ (T% Y) x)
    (u w : TangentSpace I x) : (inner ℝ (d% (fun y => d% F y (Y y)) x u) (d% F x w) : ℝ) =
      inner ℝ (leviCivitaConnection I M Y x u) w := by
  -- the difference is symmetric in the first two fields and skew in the last two
  have h1 : ∀ {X Y : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x →
      ∀ w : TangentSpace I x, (inner ℝ (d% (fun y => d% F y (Y y)) x (X x)) (d% F x w) : ℝ) -
        inner ℝ (leviCivitaConnection I M Y x (X x)) w =
        (inner ℝ (d% (fun y => d% F y (X y)) x (Y x)) (d% F x w) : ℝ) -
          inner ℝ (leviCivitaConnection I M X x (Y x)) w := by
    intro X Y hX hY w
    have h := mvfderiv_mlieBracket_vectorSpace (hF.contMDiff x) hX hY
    rw [← leviCivitaConnection_sub_swap (mdiffAt_vectorField hX) (mdiffAt_vectorField hY),
      map_sub] at h
    have h' := congrArg (fun a => (inner ℝ a (d% F x w) : ℝ)) h
    simp only [inner_sub_left, hF.inner_eq] at h'
    linarith
  have h2 : ∀ {Y Z : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% Y) x → CMDiffAt ∞ (T% Z) x →
      ∀ u : TangentSpace I x, (inner ℝ (d% (fun y => d% F y (Y y)) x u) (d% F x (Z x)) : ℝ) -
        inner ℝ (leviCivitaConnection I M Y x u) (Z x) =
        -((inner ℝ (d% (fun y => d% F y (Z y)) x u) (d% F x (Y x)) : ℝ) -
          inner ℝ (leviCivitaConnection I M Z x u) (Y x)) := by
    intro Y Z hY hZ u
    have h3 := mvfderiv_inner_vectorSpace (hF.mdiffAt_mvfderiv hY) (hF.mdiffAt_mvfderiv hZ) u
    simp only [hF.inner_eq] at h3
    rw [mvfderiv_inner_tangent (mdiffAt_vectorField hY) (mdiffAt_vectorField hZ),
      real_inner_comm (leviCivitaConnection I M Z x u),
      real_inner_comm (d% (fun y => d% F y (Z y)) x u)] at h3
    linarith
  obtain ⟨X, hX, rfl⟩ : ∃ X : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% X) x ∧ X x = u :=
    ⟨_, FiberBundle.contMDiffAt_extend I E u, FiberBundle.extend_apply_self E u⟩
  obtain ⟨Z, hZ, rfl⟩ : ∃ Z : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% Z) x ∧ Z x = w :=
    ⟨_, FiberBundle.contMDiffAt_extend I E w, FiberBundle.extend_apply_self E w⟩
  have e1 := h1 hX hY (Z x)
  have e2 := h2 hX hZ (Y x)
  have e3 := h1 hY hZ (X x)
  have e4 := h2 hZ hY (X x)
  have e5 := h1 hX hZ (Y x)
  have e6 := h2 hY hZ (X x)
  have e7 := h2 hZ hX (Y x)
  have e8 := h2 hX hY (Z x)
  linarith

/-- **`D_u (dF Y) = dF (∇_u Y) + II(u, Y)`** for all fields `Y` that are smooth at `x`. -/
theorem mvfderiv_eq (hF : IsIsometricImmersion I F) (hY : CMDiffAt ∞ (T% Y) x)
    (u : TangentSpace I x) : d% (fun y => d% F y (Y y)) x u =
      d% F x (leviCivitaConnection I M Y x u) + secondFundamentalAt I F x u (Y x) := by
  let Φ : (Π x : M, TangentSpace I x) → V := fun Y =>
    d% (fun y => d% F y (Y y)) x u - d% F x (leviCivitaConnection I M Y x u)
  have h : Φ Y = Φ (FiberBundle.extend E (Y x)) := by
    refine eq_of_forall_contMDiffAt (fun X Y hX hY => ?_) (fun f X hf hX => ?_) hY
      (FiberBundle.contMDiffAt_extend I E _) (FiberBundle.extend_apply_self E _).symm
    · simp only [Φ, Pi.add_apply, map_add]
      rw [mvfderiv_fun_add (hF.mdiffAt_mvfderiv hX) (hF.mdiffAt_mvfderiv hY),
        leviCivitaConnection_add hX hY, _root_.add_apply, _root_.add_apply, map_add]
      abel
    · simp only [Φ, Pi.smul_apply', map_smul]
      rw [mvfderiv_fun_smul (mdiffAt_function hf) (hF.mdiffAt_mvfderiv hX),
        leviCivitaConnection_smul hf hX, map_add, map_smul, map_smul, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
      module
  rw [secondFundamentalAt]
  exact (sub_eq_iff_eq_add'.1 h)

/-- The second fundamental form is normal to `M`. -/
theorem inner_secondFundamentalAt (hF : IsIsometricImmersion I F) (x : M)
    (u v w : TangentSpace I x) : (inner ℝ (secondFundamentalAt I F x u v) (d% F x w) : ℝ) = 0 := by
  rw [secondFundamentalAt, inner_sub_left, hF.inner_eq,
    hF.inner_mvfderiv_mvfderiv (FiberBundle.contMDiffAt_extend I E v), sub_self]

/-- The second fundamental form is symmetric. -/
theorem secondFundamentalAt_comm (hF : IsIsometricImmersion I F) (x : M) (u v : TangentSpace I x) :
    secondFundamentalAt I F x u v = secondFundamentalAt I F x v u := by
  obtain ⟨X, hX, rfl⟩ : ∃ X : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% X) x ∧ X x = u :=
    ⟨_, FiberBundle.contMDiffAt_extend I E u, FiberBundle.extend_apply_self E u⟩
  obtain ⟨Y, hY, rfl⟩ : ∃ Y : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% Y) x ∧ Y x = v :=
    ⟨_, FiberBundle.contMDiffAt_extend I E v, FiberBundle.extend_apply_self E v⟩
  have h := mvfderiv_mlieBracket_vectorSpace (hF.contMDiff x) hX hY
  rw [← leviCivitaConnection_sub_swap (mdiffAt_vectorField hX) (mdiffAt_vectorField hY),
    hF.mvfderiv_eq hX, hF.mvfderiv_eq hY, map_sub] at h
  linear_combination (norm := module) -h

/-- **The Gauss equation.** -/
theorem inner_curvatureAt [T2Space M] (hF : IsIsometricImmersion I F) (x : M)
    (u v w z : TangentSpace I x) : (inner ℝ (curvatureAt I x u v w) z : ℝ) =
      inner ℝ (secondFundamentalAt I F x u z) (secondFundamentalAt I F x v w) -
        inner ℝ (secondFundamentalAt I F x v z) (secondFundamentalAt I F x u w) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_apply_eq x u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_apply_eq x v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_apply_eq x w
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_apply_eq x z
  have hD : ∀ {A B : Π x : M, TangentSpace I x}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      CMDiff ∞ fun y => d% (fun y => d% F y (B y)) y (A y) := fun hA hB =>
    (hF.contMDiff.mvfderiv hB le_rfl).mvfderiv hA le_rfl
  -- `⟪D_A D_B Z, W⟫ = ⟪∇_A ∇_B Z, W⟫ - ⟪II(B, Z), II(A, W)⟫`
  have h1 : ∀ {A B : Π x : M, TangentSpace I x}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      (inner ℝ (d% (fun y => d% (fun y => d% F y (Z y)) y (B y)) x (A x)) (d% F x (W x)) : ℝ) =
        inner ℝ (leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (B y)) x (A x))
          (W x) - inner ℝ (secondFundamentalAt I F x (B x) (Z x))
            (secondFundamentalAt I F x (A x) (W x)) := by
    intro A B hA hB
    have h2 := mvfderiv_inner_vectorSpace ((hD hB hZ x).mdifferentiableAt (by simp))
      (hF.mdiffAt_mvfderiv (hW x)) (A x)
    simp only [hF.inner_mvfderiv_mvfderiv (hZ _)] at h2
    rw [mvfderiv_inner_tangent
      (mdiffAt_vectorField (contMDiffAt_leviCivitaConnection (hB x) (hZ x)))
      (mdiffAt_vectorField (hW x)), hF.mvfderiv_eq (hW x), hF.mvfderiv_eq (hZ x),
      inner_add_left, inner_add_right, inner_add_right, hF.inner_eq,
      hF.inner_secondFundamentalAt, real_inner_comm (secondFundamentalAt I F x (A x) (W x)),
      hF.inner_secondFundamentalAt] at h2
    linarith
  have h3 := mvfderiv_mlieBracket_vectorSpace ((hF.contMDiff.mvfderiv hZ le_rfl) x) (hX x) (hY x)
  have h4 := congrArg (fun a => (inner ℝ a (d% F x (W x)) : ℝ)) h3
  simp only [inner_sub_left, h1 hX hY, h1 hY hX, hF.inner_mvfderiv_mvfderiv (hZ x)] at h4
  rw [← curvatureField_eq_curvatureAt hX hY hZ, curvatureField, inner_sub_left, inner_sub_left, h4,
    real_inner_comm (secondFundamentalAt I F x (X x) (W x)),
    real_inner_comm (secondFundamentalAt I F x (Y x) (W x))]
  ring

/-- **`dF (R(u, v) w) = 0` for a totally geodesic immersion**: the case `II = 0`. -/
theorem curvatureAt_eq_zero [T2Space M] (hF : IsIsometricImmersion I F)
    (h : ∀ u v : TangentSpace I x, secondFundamentalAt I F x u v = 0) (u v w : TangentSpace I x) :
    curvatureAt I x u v w = 0 :=
  ext_inner_right ℝ fun z => by simp [hF.inner_curvatureAt, h]

end IsIsometricImmersion

/-! ### Euclidean spaces -/

section vectorSpace

variable {x : V} {Y : Π x : V, TangentSpace 𝓘(ℝ, V) x}

theorem mvfderiv_id_apply (x : V) (u : TangentSpace 𝓘(ℝ, V) x) :
    d% (fun x : V => x) x u = (u : V) :=
  congrArg (fun L : V →L[ℝ] V => L u) (mfderiv_id (I := 𝓘(ℝ, V)) (x := x))

/-- A Euclidean space is isometrically immersed in itself. -/
theorem isIsometricImmersion_id : IsIsometricImmersion 𝓘(ℝ, V) (fun x : V => x) where
  contMDiff := contMDiff_id
  inner_eq x u v := by
    rw [mvfderiv_id_apply, mvfderiv_id_apply]
    rfl

variable [FiniteDimensional ℝ V]

/-- **On a Euclidean space, Mathlib's Levi-Civita connection is the derivative.** -/
theorem leviCivitaConnection_vectorSpace (hY : CMDiffAt ∞ (T% Y) x) (u : TangentSpace 𝓘(ℝ, V) x) :
    leviCivitaConnection 𝓘(ℝ, V) V Y x u = fderiv ℝ (fun y => (Y y : V)) x u := by
  refine ext_inner_right ℝ fun w => ?_
  rw [← isIsometricImmersion_id.inner_mvfderiv_mvfderiv hY]
  have h : (fun y => d% (fun x : V => x) y (Y y)) = fun y => (Y y : V) :=
    funext fun y => mvfderiv_id_apply y (Y y)
  rw [h, mvfderiv_id_apply]
  exact congrArg (fun L : V →L[ℝ] V => (inner ℝ (L u) w : ℝ))
    (mfderiv_eq_fderiv (f := fun y => (Y y : V)))

/-- **A Euclidean space has curvature `0`.** -/
theorem curvatureAt_vectorSpace (x : V) (u v w : TangentSpace 𝓘(ℝ, V) x) :
    curvatureAt 𝓘(ℝ, V) x u v w = 0 := by
  refine isIsometricImmersion_id.curvatureAt_eq_zero (fun u v => ?_) u v w
  have h := isIsometricImmersion_id.inner_secondFundamentalAt x u v
    (secondFundamentalAt 𝓘(ℝ, V) (fun x : V => x) x u v)
  rw [mvfderiv_id_apply] at h
  exact inner_self_eq_zero.1 h

end vectorSpace

/-! ### Spheres -/

section sphere

open scoped MetricExamples

variable {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- The unit sphere, with the metric `sphereMetric`, is isometrically immersed. -/
theorem isIsometricImmersion_sphere :
    IsIsometricImmersion (𝓡 n) (fun x : Metric.sphere (0 : V) 1 => (x : V)) where
  contMDiff := contMDiff_coe_sphere
  inner_eq _ _ _ := rfl

/-- The second fundamental form of the unit sphere is `-⟪u, v⟫ x`. -/
theorem secondFundamentalAt_sphere (x : Metric.sphere (0 : V) 1) (u v : TangentSpace (𝓡 n) x) :
    secondFundamentalAt (𝓡 n) (fun x : Metric.sphere (0 : V) 1 => (x : V)) x u v =
      -(inner ℝ u v : ℝ) • (x : V) := by
  set F : Metric.sphere (0 : V) 1 → V := fun x => (x : V)
  have hF : IsIsometricImmersion (𝓡 n) F := isIsometricImmersion_sphere
  have hx : (inner ℝ (x : V) (x : V) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hr : ∀ a : V, inner ℝ (x : V) a = (0 : ℝ) → ∃ w : TangentSpace (𝓡 n) x, d% F x w = a := by
    intro a ha
    have h : a ∈ (ℝ ∙ (x : V))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 ha
    rw [← range_mvfderiv_subtypeVal (n := n) x] at h
    exact h
  -- the tangent space is orthogonal to `x`
  have ht : ∀ (y : Metric.sphere (0 : V) 1) (w : TangentSpace (𝓡 n) y),
      (inner ℝ (d% F y w) (y : V) : ℝ) = 0 := by
    intro y w
    have h : d% F y w ∈ (ℝ ∙ (y : V))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n) y]
      exact ⟨w, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 h
  -- the normal component
  have h1 : (inner ℝ (secondFundamentalAt (𝓡 n) F x u v) (x : V) : ℝ) = -inner ℝ u v := by
    have hY : CMDiffAt ∞ (T% (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v)) x :=
      FiberBundle.contMDiffAt_extend (𝓡 n) _ v
    have h2 := mvfderiv_inner_vectorSpace (hF.mdiffAt_mvfderiv hY)
      ((hF.contMDiff x).mdifferentiableAt (by simp)) u
    have h3 : (fun y => (inner ℝ (d% F y (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y))
        (F y) : ℝ)) = fun _ => 0 := funext fun y => ht y _
    rw [h3, mvfderiv_const, FiberBundle.extend_apply_self, hF.inner_eq] at h2
    rw [secondFundamentalAt, inner_sub_left, ht, real_inner_comm v u]
    simp only [_root_.zero_apply] at h2
    linarith
  -- the tangential component
  obtain ⟨w, hw⟩ := hr (secondFundamentalAt (𝓡 n) F x u v - -(inner ℝ u v : ℝ) • (x : V)) (by
    rw [inner_sub_right, inner_smul_right, hx, real_inner_comm, h1]
    ring)
  have h4 : (inner ℝ (secondFundamentalAt (𝓡 n) F x u v - -(inner ℝ u v : ℝ) • (x : V))
      (d% F x w) : ℝ) = 0 := by
    rw [inner_sub_left, inner_smul_left, hF.inner_secondFundamentalAt,
      real_inner_comm (d% F x w) (x : V), ht]
    simp
  rw [hw] at h4
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)

/-- **The curvature of the unit sphere**: `R(u, v) w = ⟪v, w⟫ u - ⟪u, w⟫ v`. -/
theorem curvatureAt_sphere (x : Metric.sphere (0 : V) 1) (u v w : TangentSpace (𝓡 n) x) :
    curvatureAt (𝓡 n) x u v w = (inner ℝ v w : ℝ) • u - (inner ℝ u w : ℝ) • v := by
  refine ext_inner_right ℝ fun z => ?_
  have hx : (inner ℝ (x : V) (x : V) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [isIsometricImmersion_sphere.inner_curvatureAt]
  simp only [secondFundamentalAt_sphere, inner_smul_left, inner_smul_right, hx, inner_sub_left]
  simp

/-- Two orthogonal unit vectors of the unit sphere span a plane of sectional curvature `1`. -/
theorem inner_curvatureAt_sphere (x : Metric.sphere (0 : V) 1) {u v : TangentSpace (𝓡 n) x}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = (0 : ℝ)) :
    (inner ℝ (curvatureAt (𝓡 n) x u v v) u : ℝ) = 1 := by
  rw [curvatureAt_sphere, huv, zero_smul, sub_zero, inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hu, hv]
  simp

/-- **The Ricci tensor of the unit sphere** is `n - 1` times the metric. -/
theorem ricciAt_sphere (x : Metric.sphere (0 : V) 1) (v w : TangentSpace (𝓡 n) x) :
    ricciAt (𝓡 n) x v w = (n - 1) * inner ℝ v w := by
  have h : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  simp only [ricciAt, curvatureAt_sphere, inner_sub_left, inner_smul_left, Finset.sum_sub_distrib]
  simp only [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, conj_trivial, one_pow,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h, nsmul_eq_mul]
  have h1 := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).sum_inner_mul_inner v w
  rw [← h1, sub_mul, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, real_inner_comm w]

/-- The norm of the curvature tensor of the unit sphere: `|R|² = 2 n (n - 1)`. -/
theorem riemannNorm_sq_sphere (x : Metric.sphere (0 : V) 1) :
    riemannNorm (𝓡 n) x ^ 2 = 2 * n * (n - 1) := by
  have h : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  have h1 : ∀ {k : ℕ} {ι : Type} [Fintype ι] (G : (Fin (k + 1) → ι) → ℝ),
      ∑ f, G f = ∑ a, ∑ f, G (Fin.cons a f) := fun {k ι} _ G =>
    (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => ι) G).symm.trans
      (Fintype.sum_prod_type _)
  rw [riemannNorm_sq, tensorInner]
  simp only [riemannAt, curvatureAt_sphere, inner_sub_left, inner_smul_left,
    OrthonormalBasis.inner_eq_ite, conj_trivial]
  simp only [h1, Fintype.sum_unique]
  have h2 : ∀ (a b c d : Fin (finrank ℝ (TangentSpace (𝓡 n) x))) (e : Fin 0 → _),
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d e))) :
        Fin 4 → Fin (finrank ℝ (TangentSpace (𝓡 n) x))) = ![a, b, c, d] := fun a b c d e => by
    funext i
    fin_cases i <;> rfl
  have h3 : ∀ a b c d : Fin (finrank ℝ (TangentSpace (𝓡 n) x)),
      (((if b = d then 1 else 0) * if a = c then 1 else 0) -
        (if a = d then 1 else 0) * if b = c then 1 else 0 : ℝ) *
      (((if b = d then 1 else 0) * if a = c then 1 else 0) -
        (if a = d then 1 else 0) * if b = c then 1 else 0 : ℝ) =
      (if b = d then if a = c then 1 else 0 else 0) +
        (if a = d then if b = c then 1 else 0 else 0) -
        2 * (if a = d then if a = c then if a = b then 1 else 0 else 0 else 0) := by
    intro a b c d
    grind
  simp only [h2, Matrix.cons_val]
  simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [h]
  ring

end sphere

end
