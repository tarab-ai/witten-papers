/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Gradient
import Geomlib.Manifold.Riemannian.Tensor

/-!
# Identities of the curvature tensor

* `riemannAt_swap_left`, `riemannAt_swap_right`, `riemannAt_pair_symm`: the symmetries.
* `riemannAt_first_bianchi`, `nablaAt_second_bianchi`: the two Bianchi identities.
* `nablaAt_nablaAt_sub_swap`: the Ricci identity for covariant tensors.
* `inner_leviCivitaConnection_frame`, `IsSmoothTensor.mvfderiv_frame`: the connection and the
  components of a tensor in an orthonormal frame.
* `hessAt_apply`: `Hess f (u, V) = u (V f) - (∇_u V) f`.
* `mvfderiv_tensorInner`: `u ⟪S, T⟫ = ⟪∇_u S, T⟫ + ⟪S, ∇_u T⟫`.
* `hessAt_tensorInner`, `laplaceAt_tensorInner`: the Hessian and the Laplacian of `|T|²`.
-/

open Set Filter Module Bundle VectorField CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-! ### The connection is metric and has no torsion -/

section connection

variable {X Y Z W : Π x : M, TangentSpace I x} {x : M}

/-- `u ⟪Z, W⟫ = ⟪∇_u Z, W⟫ + ⟪Z, ∇_u W⟫`. -/
theorem mvfderiv_inner_tangent (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x)
    (u : TangentSpace I x) : d% (fun y => (inner ℝ (Z y) (W y) : ℝ)) x u =
      inner ℝ (leviCivitaConnection I M Z x u) (W x) +
        inner ℝ (Z x) (leviCivitaConnection I M W x u) := by
  have h := (isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq
    (FiberBundle.extend E u) hZ hW
  simpa only [FiberBundle.extend_apply_self] using h

/-- `∇_X Y - ∇_Y X = [X, Y]`. -/
theorem leviCivitaConnection_sub_swap (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
      mlieBracket I X Y x :=
  (torsion_eq_zero_iff _).1 (torsion_leviCivitaConnection_eq_zero I (M := M)) hX hY

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- Jacobi's identity `[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0`. -/
theorem mlieBracket_cyclic (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x)
    (hZ : CMDiffAt ∞ (T% Z) x) : mlieBracket I X (mlieBracket I Y Z) x +
      mlieBracket I Y (mlieBracket I Z X) x + mlieBracket I Z (mlieBracket I X Y) x = 0 := by
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have h3 := leibniz_identity_mlieBracket_apply (hX.of_le h2) (hY.of_le h2) (hZ.of_le h2)
  have h4 : mlieBracket I Y (mlieBracket I Z X) x = -mlieBracket I Y (mlieBracket I X Z) x := by
    rw [mlieBracket_swap (V := Z) (W := X)]
    have h := mlieBracket_const_smul_right (I := I) (V := Y) (c := (-1 : ℝ))
      (mdiffAt_vectorField (contMDiffAt_mlieBracket hX hZ))
    simpa using h
  rw [h3, h4, mlieBracket_swap_apply (V := Z)]
  abel

end connection

/-! ### The symmetries -/

section symmetries

variable (x : M) (u v w z : TangentSpace I x)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
private theorem exists_field : ∃ X : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% X) x ∧ X x = u :=
  ⟨FiberBundle.extend E u, FiberBundle.contMDiffAt_extend I E u, by simp⟩

/-- `R(v, u, w, z) = -R(u, v, w, z)`. -/
theorem riemannAt_swap_left :
    riemannAt I x ![v, u, w, z] = -riemannAt I x ![u, v, w, z] := by
  simp [riemannAt, curvatureAt_swap x u v]

/-- `⟪R(u, v) z, w⟫ = -⟪R(u, v) w, z⟫`: the connection is metric. -/
theorem inner_curvatureAt_swap :
    inner ℝ (curvatureAt I x u v z) w = -inner ℝ (curvatureAt I x u v w) z := by
  obtain ⟨X, hX, rfl⟩ := exists_field x u
  obtain ⟨Y, hY, rfl⟩ := exists_field x v
  obtain ⟨Z, hZ, rfl⟩ := exists_field x z
  obtain ⟨W, hW, rfl⟩ := exists_field x w
  have key : ∀ {X Y : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x →
      d% (fun y => d% (fun z => (inner ℝ (Z z) (W z) : ℝ)) y (Y y)) x (X x) =
        inner ℝ (leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (Y y)) x (X x))
          (W x) + inner ℝ (leviCivitaConnection I M Z x (Y x))
            (leviCivitaConnection I M W x (X x)) +
        (inner ℝ (leviCivitaConnection I M Z x (X x)) (leviCivitaConnection I M W x (Y x)) +
          inner ℝ (Z x) (leviCivitaConnection I M (fun y => leviCivitaConnection I M W y (Y y)) x
            (X x))) := by
    intro X Y hX hY
    have h1 := contMDiffAt_leviCivitaConnection hY hZ
    have h2 := contMDiffAt_leviCivitaConnection hY hW
    have h3 : (fun y => d% (fun z => (inner ℝ (Z z) (W z) : ℝ)) y (Y y)) =ᶠ[𝓝 x] fun y =>
        (inner ℝ (leviCivitaConnection I M Z y (Y y)) (W y) : ℝ) +
          inner ℝ (Z y) (leviCivitaConnection I M W y (Y y)) := by
      filter_upwards [hZ.eventually_mdifferentiableAt_tangent,
        hW.eventually_mdifferentiableAt_tangent] with y h4 h5
      exact mvfderiv_inner_tangent h4 h5 _
    rw [mvfderiv_congr_of_eventuallyEq h3,
      mvfderiv_fun_add (mdiffAt_function (contMDiffAt_inner_tangent h1 hW))
      (mdiffAt_function (contMDiffAt_inner_tangent hZ h2)), _root_.add_apply,
      mvfderiv_inner_tangent (mdiffAt_vectorField h1) (mdiffAt_vectorField hW),
      mvfderiv_inner_tangent (mdiffAt_vectorField hZ) (mdiffAt_vectorField h2)]
  have h1 := mvfderiv_mlieBracket (contMDiffAt_inner_tangent hZ hW) hX hY
  rw [key hX hY, key hY hX,
    mvfderiv_inner_tangent (mdiffAt_vectorField hZ) (mdiffAt_vectorField hW)] at h1
  rw [curvatureField_eq_curvatureAt' hX hY hZ rfl rfl rfl,
    curvatureField_eq_curvatureAt' hX hY hW rfl rfl rfl]
  simp only [curvatureField, inner_sub_left, inner_sub_right, real_inner_comm (Z x)] at h1 ⊢
  linarith

/-- `R(u, v, z, w) = -R(u, v, w, z)`. -/
theorem riemannAt_swap_right :
    riemannAt I x ![u, v, z, w] = -riemannAt I x ![u, v, w, z] :=
  inner_curvatureAt_swap x u v z w

/-- **The first Bianchi identity** `R(u, v) w + R(v, w) u + R(w, u) v = 0`. -/
theorem curvatureAt_first_bianchi :
    curvatureAt I x u v w + curvatureAt I x v w u + curvatureAt I x w u v = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_field x u
  obtain ⟨Y, hY, rfl⟩ := exists_field x v
  obtain ⟨Z, hZ, rfl⟩ := exists_field x w
  have key : ∀ {X Y Z : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x →
      CMDiffAt ∞ (T% Z) x →
      leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (Y y)) x (X x) -
        leviCivitaConnection I M (fun y => leviCivitaConnection I M Y y (Z y)) x (X x) =
      leviCivitaConnection I M X x (mlieBracket I Y Z x) +
        mlieBracket I X (mlieBracket I Y Z) x := by
    intro X Y Z hX hY hZ
    have h1 := contMDiffAt_leviCivitaConnection hY hZ
    have h2 := contMDiffAt_leviCivitaConnection hZ hY
    have h3 := contMDiffAt_mlieBracket hY hZ
    have h4 : leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (Y y)) x =
        leviCivitaConnection I M ((fun y => leviCivitaConnection I M Y y (Z y)) +
          mlieBracket I Y Z) x := by
      refine leviCivitaConnection_congr h1 (h2.add_section h3) ?_
      filter_upwards [hY.eventually_mdifferentiableAt_tangent,
        hZ.eventually_mdifferentiableAt_tangent] with y h5 h6
      rw [Pi.add_apply, ← leviCivitaConnection_sub_swap h5 h6]
      abel
    rw [h4, leviCivitaConnection_add h2 h3, _root_.add_apply, add_sub_cancel_left,
      ← leviCivitaConnection_sub_swap (mdiffAt_vectorField hX) (mdiffAt_vectorField h3)]
    abel
  have h3 := mlieBracket_cyclic hX hY hZ
  have h4 := key hX hY hZ
  have h5 := key hY hZ hX
  have h6 := key hZ hX hY
  rw [curvatureField_eq_curvatureAt' hX hY hZ rfl rfl rfl,
    curvatureField_eq_curvatureAt' hY hZ hX rfl rfl rfl,
    curvatureField_eq_curvatureAt' hZ hX hY rfl rfl rfl]
  simp only [curvatureField]
  linear_combination (norm := module) h4 + h5 + h6 + h3

/-- **The first Bianchi identity** for the curvature tensor with four lower indices. -/
theorem riemannAt_first_bianchi :
    riemannAt I x ![u, v, w, z] + riemannAt I x ![v, w, u, z] +
      riemannAt I x ![w, u, v, z] = 0 := by
  have h := congrArg (fun a => (inner ℝ a z : ℝ)) (curvatureAt_first_bianchi x u v w)
  simp only [inner_add_left, inner_zero_left] at h
  have h1 := inner_curvatureAt_swap x u v z w
  have h2 := inner_curvatureAt_swap x v w z u
  have h3 := inner_curvatureAt_swap x w u z v
  change inner ℝ (curvatureAt I x u v z) w + inner ℝ (curvatureAt I x v w z) u +
    inner ℝ (curvatureAt I x w u z) v = 0
  linarith

/-- `R(w, z, u, v) = R(u, v, w, z)`. -/
theorem riemannAt_pair_symm :
    riemannAt I x ![w, z, u, v] = riemannAt I x ![u, v, w, z] := by
  have b := fun a b c d => riemannAt_first_bianchi (I := I) x a b c d
  have l := fun a b c d => riemannAt_swap_left (I := I) x a b c d
  have r := fun a b c d => riemannAt_swap_right (I := I) x a b c d
  linarith [b u v w z, b v w z u, b w z u v, b z u v w, l u v w z, l v w z u, l w z u v,
    l z u v w, r u v w z, r v w z u, r w z u v, r z u v w, l w u v z, l z v w u, l u w z v,
    l v z u w, r w u v z, r z v w u, r u w z v, r v z u w]

end symmetries

/-! ### The second Bianchi identity -/

section secondBianchi

variable [T2Space M] {X U V W Z : Π x : M, TangentSpace I x} {x : M}

/-- `∇R` for vector fields:
`(∇_X R)(U, V) Z = ∇_X (R(U, V) Z) - R(∇_X U, V) Z - R(U, ∇_X V) Z - R(U, V) ∇_X Z`. -/
theorem nablaAt_riemannAt (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) (x : M) (m : TangentSpace I x) :
    nablaAt I (riemannAt I) x ![m, U x, V x, W x, Z x] =
      inner ℝ (leviCivitaConnection I M (curvatureField I U V Z) x m -
        curvatureAt I x (leviCivitaConnection I M U x m) (V x) (Z x) -
        curvatureAt I x (U x) (leviCivitaConnection I M V x m) (Z x) -
        curvatureAt I x (U x) (V x) (leviCivitaConnection I M Z x m)) (W x) := by
  have hR := contMDiffAt_curvatureField (hU x) (hV x) (hZ x)
  rw [isSmoothTensor_riemannAt.nablaAt_apply (A := ![U, V, W, Z])
    (fun i => by fin_cases i <;> apply_assumption) (fun i => by fin_cases i <;> rfl)]
  have h1 : (fun y => riemannAt I y fun i => (![U, V, W, Z] : Fin 4 → Π x : M,
      TangentSpace I x) i y) = fun y => (inner ℝ (curvatureField I U V Z y) (W y) : ℝ) := by
    funext y
    rw [curvatureField_eq_curvatureAt hU hV hZ]
    rfl
  rw [h1, mvfderiv_inner_tangent (mdiffAt_vectorField hR) (mdiffAt_vectorField (hW x)),
    curvatureField_eq_curvatureAt hU hV hZ]
  simp [Fin.sum_univ_four, riemannAt, Function.update, inner_sub_left]
  ring

/-- **The second Bianchi identity.** -/
theorem nablaAt_second_bianchi (x : M) (m u v w z : TangentSpace I x) :
    nablaAt I (riemannAt I) x ![m, u, v, w, z] + nablaAt I (riemannAt I) x ![u, v, m, w, z] +
      nablaAt I (riemannAt I) x ![v, m, u, w, z] = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_apply_eq x m
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_apply_eq x u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_apply_eq x v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_apply_eq x w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_apply_eq x z
  rw [nablaAt_riemannAt hU hV hW hZ, nablaAt_riemannAt hV hX hW hZ, nablaAt_riemannAt hX hU hW hZ,
    ← inner_add_left, ← inner_add_left]
  refine (congrArg (fun a => (inner ℝ a (W x) : ℝ)) ?_).trans (inner_zero_left _)
  -- `∇_A (R(B, C) Z) - R(B, C) ∇_A Z`
  have h1 : ∀ {A B C : Π x : M, TangentSpace I x}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      CMDiff ∞ (T% C) → leviCivitaConnection I M (curvatureField I B C Z) x (A x) =
        leviCivitaConnection I M (fun y => leviCivitaConnection I M
          (fun y => leviCivitaConnection I M Z y (C y)) y (B y)) x (A x) -
        leviCivitaConnection I M (fun y => leviCivitaConnection I M
          (fun y => leviCivitaConnection I M Z y (B y)) y (C y)) x (A x) -
        (leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (A y)) x
          (mlieBracket I B C x) + leviCivitaConnection I M Z x
          (mlieBracket I A (mlieBracket I B C) x)) -
        curvatureAt I x (A x) (mlieBracket I B C x) (Z x) := by
    intro A B C hA hB hC
    have h2 := contMDiffAt_mlieBracket (hB x) (hC x)
    have h3 := contMDiffAt_leviCivitaConnection (hB x) (contMDiffAt_leviCivitaConnection
      (hC x) (hZ x))
    have h4 := contMDiffAt_leviCivitaConnection (hC x) (contMDiffAt_leviCivitaConnection
      (hB x) (hZ x))
    have h5 := contMDiffAt_leviCivitaConnection h2 (hZ x)
    have h6 : leviCivitaConnection I M (curvatureField I B C Z) x =
        leviCivitaConnection I M (((fun y => leviCivitaConnection I M
          (fun y => leviCivitaConnection I M Z y (C y)) y (B y)) - fun y => leviCivitaConnection I M
          (fun y => leviCivitaConnection I M Z y (B y)) y (C y)) - fun y =>
          leviCivitaConnection I M Z y (mlieBracket I B C y)) x := rfl
    rw [h6, leviCivitaConnection_sub (h3.sub_section h4) h5, leviCivitaConnection_sub h3 h4,
      curvatureField_eq_curvatureAt' (hA x) h2 (hZ x) rfl rfl rfl]
    simp only [curvatureField, _root_.sub_apply]
    abel
  have h2 : ∀ {A B C : Π x : M, TangentSpace I x}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      CMDiff ∞ (T% C) → curvatureAt I x (B x) (C x) (leviCivitaConnection I M Z x (A x)) =
        leviCivitaConnection I M (fun y => leviCivitaConnection I M
          (fun y => leviCivitaConnection I M Z y (A y)) y (C y)) x (B x) -
        leviCivitaConnection I M (fun y => leviCivitaConnection I M
          (fun y => leviCivitaConnection I M Z y (A y)) y (B y)) x (C x) -
        leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (A y)) x
          (mlieBracket I B C x) := fun hA hB hC =>
    curvatureField_eq_curvatureAt' (hB x) (hC x)
      (contMDiffAt_leviCivitaConnection (hA x) (hZ x)) rfl rfl rfl
  have h3 : ∀ {B C : Π x : M, TangentSpace I x} (a : TangentSpace I x), CMDiff ∞ (T% B) →
      CMDiff ∞ (T% C) → curvatureAt I x a (mlieBracket I B C x) (Z x) =
        curvatureAt I x a (leviCivitaConnection I M C x (B x)) (Z x) -
          curvatureAt I x a (leviCivitaConnection I M B x (C x)) (Z x) := by
    intro B C a hB hC
    rw [← leviCivitaConnection_sub_swap (mdiffAt_vectorField (hB x)) (mdiffAt_vectorField (hC x)),
      curvatureAt_sub_middle]
  have h4 := congrArg (leviCivitaConnection I M Z x) (mlieBracket_cyclic (hX x) (hU x) (hV x))
  rw [map_add, map_add, map_zero] at h4
  rw [h1 hX hU hV, h1 hV hX hU, h1 hU hV hX, h2 hX hU hV, h2 hV hX hU, h2 hU hV hX,
    h3 _ hU hV, h3 _ hV hX, h3 _ hX hU, curvatureAt_swap x (V x) (leviCivitaConnection I M U x _),
    curvatureAt_swap x (U x) (leviCivitaConnection I M X x _),
    curvatureAt_swap x (X x) (leviCivitaConnection I M V x _)]
  linear_combination (norm := module) -h4

end secondBianchi

/-! ### Tensors with a vector field in the first place; the Ricci identity -/

section ricci

variable [T2Space M] {k : ℕ}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [T2Space M] in
/-- A smooth tensor with a smooth vector field in the first place is a smooth tensor. -/
theorem IsSmoothTensor.cons {T : ∀ x : M, (Fin (k + 1) → TangentSpace I x) → ℝ}
    (hT : IsSmoothTensor T) {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    IsSmoothTensor fun x a => T x (Fin.cons (V x) a) where
  map_update_add x a i u v := by simp only [Fin.cons_update, hT.map_update_add]
  map_update_smul x a i c u := by simp only [Fin.cons_update, hT.map_update_smul]
  contMDiff A hA := by
    have h := hT.contMDiff (Fin.cons V A) (fun i => Fin.cases hV hA i)
    refine h.congr fun x => congrArg (T x) (funext fun i => ?_)
    exact Fin.cases rfl (fun _ => rfl) i

/-- `∇_u (T(V, ·)) = (∇_u T)(V, ·) + T(∇_u V, ·)`. -/
theorem IsSmoothTensor.nablaAt_cons {T : ∀ x : M, (Fin (k + 1) → TangentSpace I x) → ℝ}
    (hT : IsSmoothTensor T) {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M)
    (u : TangentSpace I x) (a : Fin k → TangentSpace I x) :
    _root_.nablaAt I (fun y b => T y (Fin.cons (V y) b)) x (Fin.cons u a) =
      _root_.nablaAt I T x (Fin.cons u (Fin.cons (V x) a)) +
        T x (Fin.cons (leviCivitaConnection I M V x u) a) := by
  choose A hA hAa using fun i => exists_contMDiff_apply_eq x (a i)
  have ha : a = fun i => A i x := funext fun i => (hAa i).symm
  subst ha
  rw [(hT.cons hV).nablaAt_apply (A := A) (fun i => hA i x) (fun i => rfl),
    hT.nablaAt_apply (A := Fin.cons V A) (fun i => Fin.cases (hV x) (fun i => hA i x) i)
      (fun i => Fin.cases rfl (fun _ => rfl) i), Fin.sum_univ_succ]
  have h1 : ∀ y, (fun i => (Fin.cons V A : Fin (k + 1) → Π x : M, TangentSpace I x) i y) =
      (Fin.cons (V y) fun i => A i y : Fin (k + 1) → TangentSpace I y) := fun y =>
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  simp only [h1, Fin.cons_zero, Fin.cons_succ, Fin.cons_update, Fin.update_cons_zero]
  ring

/-- The second covariant derivative of a tensor, for vector fields. The sums over `i` that are
symmetric in the two directions are not simplified. -/
private theorem nablaAt_nablaAt {T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}
    (hT : IsSmoothTensor T) {U V : Π x : M, TangentSpace I x}
    {A : Fin k → Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hA : ∀ i, CMDiff ∞ (T% (A i))) (x : M) :
    nablaAt I (nablaAt I T) x (Fin.cons (U x) (Fin.cons (V x) fun i => A i x)) =
      d% (fun y => d% (fun z => T z fun i => A i z) y (V y)) x (U x) -
        ∑ i, d% (fun y => T y (Function.update (fun j => A j y) i
          (leviCivitaConnection I M (A i) y (V y)))) x (U x) -
        ∑ i, nablaAt I T x (Fin.cons (V x) (Function.update (fun j => A j x) i
          (leviCivitaConnection I M (A i) x (U x)))) -
        nablaAt I T x (Fin.cons (leviCivitaConnection I M V x (U x)) fun i => A i x) := by
  have hN := hT.nablaAt
  have h1 := hN.nablaAt_cons hV x (U x) fun i => A i x
  rw [(hN.cons hV).nablaAt_apply (A := A) (fun i => hA i x) (fun i => rfl)] at h1
  have h2 : (fun y => nablaAt I T y (Fin.cons (V y) fun i => A i y)) = fun y =>
      d% (fun z => T z fun i => A i z) y (V y) - ∑ i, T y (Function.update (fun j => A j y) i
          (leviCivitaConnection I M (A i) y (V y))) := by
    funext y
    exact hT.nablaAt_apply (A := A) (fun i => hA i y) fun i => rfl
  have h3 : CMDiffAt ∞ (fun y => d% (fun z => T z fun i => A i z) y (V y)) x :=
    (hT.contMDiff A hA x).mvfderiv (hV x) le_rfl
  have h4 : ∀ i, CMDiffAt ∞ (fun y => T y (Function.update (fun j => A j y) i
      (leviCivitaConnection I M (A i) y (V y)))) x := by
    intro i
    have h5 := hT.contMDiffAt (contMDiffAt_update_vectorField (fun j => hA j x) i
      (contMDiffAt_leviCivitaConnection (hV x) (hA i x)))
    simpa only [update_vectorField_apply] using h5
  have h6 : MDiffAt (fun y => ∑ i, T y (Function.update (fun j => A j y) i
      (leviCivitaConnection I M (A i) y (V y)))) x :=
    mdiffAt_function (ContMDiffAt.sum fun i _ => h4 i)
  rw [h2, mvfderiv_fun_sub (mdiffAt_function h3) h6, _root_.sub_apply,
    mvfderiv_fun_finset_sum _ fun i => mdiffAt_function (h4 i)] at h1
  simp only [Fin.cons_zero] at h1
  linarith

/-- **The Ricci identity** for a covariant tensor. -/
theorem nablaAt_nablaAt_sub_swap {T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}
    (hT : IsSmoothTensor T) (x : M) (u v : TangentSpace I x) (a : Fin k → TangentSpace I x) :
    nablaAt I (nablaAt I T) x (Fin.cons u (Fin.cons v a)) -
      nablaAt I (nablaAt I T) x (Fin.cons v (Fin.cons u a)) =
      -∑ i, T x (Function.update a i (curvatureAt I x u v (a i))) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_apply_eq x u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_apply_eq x v
  choose A hA hAa using fun i => exists_contMDiff_apply_eq x (a i)
  have ha : a = fun i => A i x := funext fun i => (hAa i).symm
  subst ha
  have hUV := contMDiffAt_mlieBracket (hU x) (hV x)
  have hTA := hT.contMDiff A hA x
  -- the sums that are symmetric in `U` and `V`
  let Q : (U V : Π x : M, TangentSpace I x) → ℝ := fun U V => ∑ i, ∑ j, if j = i then 0 else
    T x (Function.update (Function.update (fun l => A l x) j
      (leviCivitaConnection I M (A j) x (V x))) i (leviCivitaConnection I M (A i) x (U x)))
  have hQ : Q U V = Q V U := by
    simp only [Q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Function.update_comm h]
  have key : ∀ {U V : Π x : M, TangentSpace I x}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      ∑ i, nablaAt I T x (Fin.cons (V x) (Function.update (fun j => A j x) i
        (leviCivitaConnection I M (A i) x (U x)))) =
      ∑ i, d% (fun y => T y (Function.update (fun j => A j y) i
        (leviCivitaConnection I M (A i) y (U y)))) x (V x) -
      ∑ i, T x (Function.update (fun j => A j x) i
        (leviCivitaConnection I M (fun y => leviCivitaConnection I M (A i) y (U y)) x (V x))) -
      Q U V := by
    intro U V hU hV
    simp only [Q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := contMDiffAt_leviCivitaConnection (hU x) (hA i x)
    rw [hT.nablaAt_apply (A := Function.update A i fun y => leviCivitaConnection I M (A i) y (U y))
      (contMDiffAt_update_vectorField (fun j => hA j x) i h1)
      (fun j => congrFun (update_vectorField_apply A i _ x) j)]
    simp only [update_vectorField_apply, Fin.cons_zero]
    have h2 : ∀ j, T x (Function.update (Function.update (fun l => A l x) i
        (leviCivitaConnection I M (A i) x (U x))) j (leviCivitaConnection I M
          (Function.update A i (fun y => leviCivitaConnection I M (A i) y (U y)) j) x (V x))) =
        (if j = i then T x (Function.update (fun j => A j x) i (leviCivitaConnection I M
          (fun y => leviCivitaConnection I M (A i) y (U y)) x (V x))) else 0) +
        if j = i then 0 else T x (Function.update (Function.update (fun l => A l x) j
          (leviCivitaConnection I M (A j) x (V x))) i
            (leviCivitaConnection I M (A i) x (U x))) := by
      intro j
      split_ifs with h
      · subst h
        rw [Function.update_self, Function.update_idem, add_zero]
      · rw [Function.update_of_ne h, Function.update_comm (Ne.symm h), zero_add]
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), sub_sub]
  have hR : ∀ i, T x (Function.update (fun j => A j x) i (curvatureAt I x (U x) (V x) (A i x))) =
      T x (Function.update (fun j => A j x) i
        (leviCivitaConnection I M (fun y => leviCivitaConnection I M (A i) y (V y)) x (U x))) -
      T x (Function.update (fun j => A j x) i
        (leviCivitaConnection I M (fun y => leviCivitaConnection I M (A i) y (U y)) x (V x))) -
      T x (Function.update (fun j => A j x) i
        (leviCivitaConnection I M (A i) x (mlieBracket I U V x))) := by
    intro i
    rw [curvatureField_eq_curvatureAt' (hU x) (hV x) (hA i x) rfl rfl rfl, curvatureField,
      hT.map_update_sub, hT.map_update_sub]
  have hN : nablaAt I T x (Fin.cons (leviCivitaConnection I M V x (U x)) fun i => A i x) -
      nablaAt I T x (Fin.cons (leviCivitaConnection I M U x (V x)) fun i => A i x) =
      d% (fun z => T z fun i => A i z) x (mlieBracket I U V x) -
        ∑ i, T x (Function.update (fun j => A j x) i
          (leviCivitaConnection I M (A i) x (mlieBracket I U V x))) := by
    rw [hT.nablaAt_apply (A := A) (fun i => hA i x) (fun i => rfl),
      hT.nablaAt_apply (A := A) (fun i => hA i x) (fun i => rfl),
      ← leviCivitaConnection_sub_swap (mdiffAt_vectorField (hU x)) (mdiffAt_vectorField (hV x))]
    simp only [Fin.cons_zero, map_sub, hT.map_update_sub, Finset.sum_sub_distrib]
    ring
  rw [nablaAt_nablaAt hT hV hA, nablaAt_nablaAt hT hU hA, key hU hV, key hV hU, hQ,
    Finset.sum_congr rfl fun i _ => hR i, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hB := mvfderiv_mlieBracket hTA (hU x) (hV x)
  linarith

end ricci

/-! ### The Laplacian of `|T|²` -/

section laplace

variable {f : M → ℝ} {x : M}

/-- The gradient is smooth at a point if the function is; this holds also at the boundary. -/
theorem contMDiffAt_gradAt (hf : CMDiffAt ∞ f x) : CMDiffAt ∞ (T% (gradAt I f)) x :=
  contMDiffAt_of_forall_inner fun Z hZ => by
    simp only [inner_gradAt]
    exact hf.mvfderiv hZ le_rfl

/-- `Hess f (u, V) = u (V f) - (∇_u V) f`. -/
theorem hessAt_apply (hf : CMDiffAt ∞ f x) {V : Π x : M, TangentSpace I x}
    (hV : CMDiffAt ∞ (T% V) x) (u : TangentSpace I x) :
    hessAt I f x u (V x) =
      d% (fun y => d% f y (V y)) x u - d% f x (leviCivitaConnection I M V x u) := by
  have h := mvfderiv_inner_tangent (mdiffAt_vectorField (contMDiffAt_gradAt hf))
    (mdiffAt_vectorField hV) u
  simp only [inner_gradAt] at h
  rw [hessAt, h]
  ring

variable [T2Space M] {k : ℕ} {S T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}

/-- A sum over the components of two tensors that vanishes for a skew matrix `c`. -/
theorem sum_skew_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → ι → ℝ}
    (hc : ∀ p q, c p q = -c q p) (A B : (Fin k → ι) → ℝ) (i : Fin k) :
    ∑ f : Fin k → ι, ∑ q, c (f i) q * (A f * B (Function.update f i q)) +
      ∑ f : Fin k → ι, ∑ q, c (f i) q * (B f * A (Function.update f i q)) = 0 := by
  have hinv : Function.Involutive
      fun p : (Fin k → ι) × ι => (Function.update p.1 i p.2, p.1 i) := by
    rintro ⟨f, q⟩
    simp
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinv.toPerm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [Function.Involutive.coe_toPerm, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  rw [hc]
  ring

omit [T2Space M] in
/-- The matrix `⟪W_q, ∇_u W_p⟫` of the connection in an orthonormal frame `W` is skew. -/
theorem inner_leviCivitaConnection_frame {d : ℕ} {W : Fin d → Π y : M, TangentSpace I y}
    (hW : ∀ i, CMDiff ∞ (T% (W i))) (hW' : ∀ᶠ y in 𝓝 x, ∃ b : OrthonormalBasis (Fin d) ℝ
      (TangentSpace I y), ∀ i, b i = W i y) (u : TangentSpace I x) (p q : Fin d) :
    inner ℝ (W q x) (leviCivitaConnection I M (W p) x u) =
      -inner ℝ (W p x) (leviCivitaConnection I M (W q) x u) := by
  have h2 : ∀ᶠ y in 𝓝 x, (inner ℝ (W p y) (W q y) : ℝ) = if p = q then 1 else 0 := by
    filter_upwards [hW'] with y hy
    obtain ⟨b, hb⟩ := hy
    rw [← hb, ← hb]
    exact b.inner_eq_ite p q
  have h3 := mvfderiv_inner_tangent (mdiffAt_vectorField (hW p x))
    (mdiffAt_vectorField (hW q x)) u
  rw [mvfderiv_congr_of_eventuallyEq h2, mvfderiv_const, real_inner_comm (W q x)] at h3
  simp only [_root_.zero_apply] at h3
  linarith

/-- **The derivative of the components of a tensor** in an orthonormal frame `W`. -/
theorem IsSmoothTensor.mvfderiv_frame (hT : IsSmoothTensor T) {d : ℕ}
    {W : Fin d → Π y : M, TangentSpace I y} (hW : ∀ i, CMDiff ∞ (T% (W i)))
    (b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x)) (hWx : ∀ i, W i x = b i)
    (u : TangentSpace I x) (f : Fin k → Fin d) :
    d% (fun y => T y fun i => W (f i) y) x u =
      _root_.nablaAt I T x (Fin.cons u fun i => b (f i)) + ∑ i, ∑ q,
        inner ℝ (b q) (leviCivitaConnection I M (W (f i)) x u) *
          T x fun j => b (Function.update f i q j) := by
  have h2 : ∀ i, T x (Function.update (fun j => W (f j) x) i
      (leviCivitaConnection I M (W (f i)) x u)) =
      ∑ q, inner ℝ (b q) (leviCivitaConnection I M (W (f i)) x u) *
        T x fun j => b (Function.update f i q j) := by
    intro i
    have h3 : leviCivitaConnection I M (W (f i)) x u =
        ∑ q, (inner ℝ (b q) (leviCivitaConnection I M (W (f i)) x u) : ℝ) • b q := by
      have h4 := b.sum_repr (leviCivitaConnection I M (W (f i)) x u)
      simp only [b.repr_apply_apply] at h4
      exact h4.symm
    conv_lhs => rw [h3]
    refine ((hT.toMultilinearMap x).map_update_sum _ i _ _).trans ?_
    refine Finset.sum_congr rfl fun q _ => (hT.map_update_smul x _ i _ _).trans ?_
    congr 2
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h, hWx]
  rw [hT.nablaAt_apply (A := fun i => W (f i)) (fun i => hW (f i) x)
    (fun i => hWx (f i)), Finset.sum_congr rfl fun i _ => (h2 i).symm]
  simp only [Fin.cons_zero]
  ring

/-- **The connection is metric for tensors**: `u ⟪S, T⟫ = ⟪∇_u S, T⟫ + ⟪S, ∇_u T⟫`. -/
theorem mvfderiv_tensorInner (hS : IsSmoothTensor S) (hT : IsSmoothTensor T) (x : M)
    (u : TangentSpace I x) : d% (fun y => tensorInner I y (S y) (T y)) x u =
      tensorInner I x (fun a => nablaAt I S x (Fin.cons u a)) (T x) +
        tensorInner I x (S x) (fun a => nablaAt I T x (Fin.cons u a)) := by
  classical
  obtain ⟨d, ⟨b⟩⟩ : ∃ d, Nonempty (OrthonormalBasis (Fin d) ℝ (TangentSpace I x)) :=
    ⟨_, ⟨stdOrthonormalBasis ℝ (TangentSpace I x)⟩⟩
  obtain ⟨W, hWx, hW, hW'⟩ := exists_contMDiff_orthonormalFrame x b
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_apply_eq x u
  have h1 : ∀ᶠ y in 𝓝 x, tensorInner I y (S y) (T y) =
      ∑ f : Fin k → Fin d, S y (fun i => W (f i) y) * T y (fun i => W (f i) y) := by
    filter_upwards [hW'] with y hy
    obtain ⟨b', hb'⟩ := hy
    have h := tensorInner_eq_sum (S := hS.toMultilinearMap y) (T := hT.toMultilinearMap y) b'
    simp only [hb'] at h
    exact h
  have hs : ∀ {R : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}, IsSmoothTensor R →
      ∀ f : Fin k → Fin d, CMDiffAt ∞ (fun y => R y fun i => W (f i) y) x := fun hR f =>
    hR.contMDiff _ (fun i => hW (f i)) x
  -- the matrix of the connection in the frame
  let c : Fin d → Fin d → ℝ := fun p q =>
    inner ℝ (b q) (leviCivitaConnection I M (W p) x (U x))
  have hc : ∀ p q, c p q = -c q p := fun p q => by
    simpa only [hWx] using inner_leviCivitaConnection_frame hW hW' (U x) p q
  have e1 := tensorInner_eq_sum (S := (hS.nablaAt.cons hU).toMultilinearMap x)
    (T := hT.toMultilinearMap x) b
  have e2 := tensorInner_eq_sum (S := hS.toMultilinearMap x)
    (T := (hT.nablaAt.cons hU).toMultilinearMap x) b
  refine Eq.trans ?_ (congrArg₂ (· + ·) e1 e2).symm
  have h2 : ∀ f : Fin k → Fin d, d% (fun y => S y (fun i => W (f i) y) *
      T y (fun i => W (f i) y)) x (U x) =
        nablaAt I S x (Fin.cons (U x) fun i => b (f i)) * T x (fun i => b (f i)) +
        S x (fun i => b (f i)) * nablaAt I T x (Fin.cons (U x) fun i => b (f i)) +
        ∑ i, (∑ q, c (f i) q * (S x (fun i => b (f i)) *
            T x fun j => b (Function.update f i q j)) +
          ∑ q, c (f i) q * (T x (fun i => b (f i)) *
            S x fun j => b (Function.update f i q j))) := by
    intro f
    rw [mvfderiv_fun_mul (mdiffAt_function (hs hS f)) (mdiffAt_function (hs hT f)),
      _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hS.mvfderiv_frame hW b hWx,
      hT.mvfderiv_frame hW b hWx]
    simp only [c, hWx, smul_eq_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      mul_left_comm (inner ℝ (b _) _)]
    ring
  rw [mvfderiv_congr_of_eventuallyEq h1, mvfderiv_fun_finset_sum (f := fun f y =>
      S y (fun i => W (f i) y) * T y (fun i => W (f i) y)) _ fun f =>
    mdiffAt_function ((hs hS f).mul (hs hT f)), Finset.sum_congr rfl fun f _ => h2 f,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h3 : ∑ f : Fin k → Fin d, ∑ i, (∑ q, c (f i) q * (S x (fun i => b (f i)) *
      T x fun j => b (Function.update f i q j)) + ∑ q, c (f i) q * (T x (fun i => b (f i)) *
        S x fun j => b (Function.update f i q j))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_add_distrib]
    exact sum_skew_eq_zero hc (fun f => S x fun i => b (f i)) (fun f => T x fun i => b (f i)) i
  rw [h3, add_zero]
  rfl

/-- The inner product of two smooth tensors is a smooth function. -/
theorem contMDiffAt_tensorInner (hS : IsSmoothTensor S) (hT : IsSmoothTensor T) (x : M) :
    CMDiffAt ∞ (fun y => tensorInner I y (S y) (T y)) x := by
  obtain ⟨d, ⟨b⟩⟩ : ∃ d, Nonempty (OrthonormalBasis (Fin d) ℝ (TangentSpace I x)) :=
    ⟨_, ⟨stdOrthonormalBasis ℝ (TangentSpace I x)⟩⟩
  obtain ⟨W, -, hW, hW'⟩ := exists_contMDiff_orthonormalFrame x b
  have h1 : CMDiffAt ∞ (fun y => ∑ f : Fin k → Fin d,
      S y (fun i => W (f i) y) * T y (fun i => W (f i) y)) x :=
    ContMDiffAt.sum fun f _ => (hS.contMDiff _ (fun i => hW (f i)) x).mul
      (hT.contMDiff _ (fun i => hW (f i)) x)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hW'] with y hy
  obtain ⟨b', hb'⟩ := hy
  have h := tensorInner_eq_sum (S := hS.toMultilinearMap y) (T := hT.toMultilinearMap y) b'
  simp only [hb'] at h
  exact h

/-- **The Hessian of `|T|²`**: `Hess |T|² (u, v) = 2 ⟪∇²T(u, v; ·), T⟫ + 2 ⟪∇_u T, ∇_v T⟫`. -/
theorem hessAt_tensorInner (hT : IsSmoothTensor T) (x : M) (u v : TangentSpace I x) :
    hessAt I (fun y => tensorInner I y (T y) (T y)) x u v =
      2 * tensorInner I x (fun a => nablaAt I (nablaAt I T) x (Fin.cons u (Fin.cons v a))) (T x) +
        2 * tensorInner I x (fun a => nablaAt I T x (Fin.cons u a))
          (fun a => nablaAt I T x (Fin.cons v a)) := by
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_apply_eq x v
  have hN := hT.nablaAt
  have h1 : (fun y => d% (fun y => tensorInner I y (T y) (T y)) y (V y)) = fun y =>
      (2 : ℝ) * tensorInner I y (fun a => nablaAt I T y (Fin.cons (V y) a)) (T y) := by
    funext y
    rw [mvfderiv_tensorInner hT hT, tensorInner_comm (T y)]
    ring
  rw [hessAt_apply (contMDiffAt_tensorInner hT hT x) (hV x), h1, mvfderiv_tensorInner hT hT,
    mvfderiv_fun_mul mdifferentiableAt_const
      (mdiffAt_function (contMDiffAt_tensorInner (hN.cons hV) hT x)), mvfderiv_const, smul_zero,
    add_zero, _root_.smul_apply, mvfderiv_tensorInner (hN.cons hV) hT, tensorInner_comm (T x)]
  simp only [hN.nablaAt_cons hV]
  rw [tensorInner_add_left, smul_eq_mul,
    tensorInner_comm (fun a => nablaAt I T x (Fin.cons (V x) a))]
  ring

/-- **The Laplacian of `|T|²`**: `Δ |T|² = 2 |∇T|² + 2 ⟪ΔT, T⟫`. -/
theorem laplaceAt_tensorInner (hT : IsSmoothTensor T) (x : M) :
    laplaceAt I (fun y => tensorInner I y (T y) (T y)) x =
      2 * tensorInner I x (nablaAt I T x) (nablaAt I T x) +
        2 * tensorInner I x (roughLaplacianAt I T x) (T x) := by
  have h1 : tensorInner I x (nablaAt I T x) (nablaAt I T x) =
      ∑ i, tensorInner I x
        (fun a => nablaAt I T x (Fin.cons (stdOrthonormalBasis ℝ (TangentSpace I x) i) a))
        (fun a => nablaAt I T x (Fin.cons (stdOrthonormalBasis ℝ (TangentSpace I x) i) a)) := by
    simp only [tensorInner]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) =>
      Fin (finrank ℝ (TangentSpace I x)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h : (fun i => stdOrthonormalBasis ℝ (TangentSpace I x) (Fin.consEquiv
        (fun _ : Fin (k + 1) => Fin (finrank ℝ (TangentSpace I x))) p i)) =
        (Fin.cons (stdOrthonormalBasis ℝ (TangentSpace I x) p.1) fun i =>
          stdOrthonormalBasis ℝ (TangentSpace I x) (p.2 i) : Fin (k + 1) → TangentSpace I x) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [h]
  have h2 : tensorInner I x (roughLaplacianAt I T x) (T x) = ∑ i, tensorInner I x
      (fun a => nablaAt I (nablaAt I T) x (Fin.cons (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (Fin.cons (stdOrthonormalBasis ℝ (TangentSpace I x) i) a))) (T x) := by
    simp only [tensorInner, roughLaplacianAt, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hessAt_tensorInner hT]
  ring

end laplace

end
