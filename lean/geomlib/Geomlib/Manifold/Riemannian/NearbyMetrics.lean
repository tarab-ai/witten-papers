/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConnectionAlong
import Geomlib.Manifold.Riemannian.ParallelReparam
import Geomlib.Manifold.Riemannian.ParallelTransport
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Parallel transport for two metrics that are close to each other

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Let `Φ : M → M'` be a map of Riemannian manifolds that is smooth near a set `K`. The function
`pullbackError Φ U V = ⟪dΦ U, dΦ V⟫ - ⟪U, V⟫` measures how far `Φ` is from an isometry. Let `U₁, …`
be a Parseval frame of `M`. If the functions `pullbackError Φ Uᵢ Uⱼ`, their derivatives in the
directions `Uₖ`, and `pullbackError Φ [Uᵢ, Uⱼ] Uₖ` are at most `δ` on `K`, then the parallel
transports along a curve `c` in `K` and along `Φ ∘ c` in `M'` differ by at most a constant times
`δ`.

## Main definitions

* `pullbackError Φ U V`.
* `IsNearIsometryOn I I' Φ U K δ`: the three bounds on the set `K`.
* `IsNearIsometry Φ U δ`: the three bounds on `M`, for a diffeomorphism `Φ`.

## Main statements

* `isNearIsometry_refl`: the identity, with `δ = 0`.
* `IsNearIsometryOn.abs_connectionAlong_sub_le`: the difference of the two connections, by the
  formula of Koszul.
* `IsNearIsometryOn.abs_norm_sq_sub_le`: `| |dΦ w|² - |w|² | ≤ N² δ |w|²`.
* `IsNearIsometryOn.abs_inner_parallel_sub_le`: the difference of the parallel transports along a
  curve in `K`.
* `IsNearIsometry.abs_inner_parallel_sub_le`: the same for a diffeomorphism.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-! ### The distance from an isometry -/

section error

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun x : M' => TangentSpace I' x)]

/-- `⟪dΦ U, dΦ V⟫ - ⟪U, V⟫` for a map `Φ : M → M'` and vector fields `U`, `V` on `M`. -/
def pullbackError (Φ : M → M') (U V : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  inner ℝ (mfderiv I I' Φ x (U x)) (mfderiv I I' Φ x (V x)) - inner ℝ (U x) (V x)

/-- **`Φ` is near to an isometry**, up to first derivatives, measured with the vector fields `Uᵢ`
and their brackets. -/
structure IsNearIsometry {ι : Type*} (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (U : ι → Π x : M, TangentSpace I x)
    (δ : ℝ) : Prop where
  abs_error_le : ∀ i j x, |pullbackError (I' := I') Φ (U i) (U j) x| ≤ δ
  abs_mvfderiv_le : ∀ i j k x,
    |d% (pullbackError (I' := I') Φ (U i) (U j)) x (U k x)| ≤ δ
  abs_error_mlieBracket_le : ∀ i j k x,
    |pullbackError (I' := I') Φ (U i) (mlieBracket I (U j) (U k)) x| ≤ δ

variable (I I') in
/-- **`Φ` is near to an isometry on the set `K`**, up to first derivatives, measured with the vector
fields `U i` and their brackets: `IsNearIsometry` without the condition that `Φ` is a
diffeomorphism. -/
structure IsNearIsometryOn {ι : Type*} (Φ : M → M') (U : ι → Π x : M, TangentSpace I x) (K : Set M)
    (δ : ℝ) : Prop where
  abs_error_le : ∀ i j, ∀ x ∈ K, |pullbackError (I := I) (I' := I') Φ (U i) (U j) x| ≤ δ
  abs_mvfderiv_le : ∀ i j k, ∀ x ∈ K,
    |mvfderiv I (pullbackError (I := I) (I' := I') Φ (U i) (U j)) x (U k x)| ≤ δ
  abs_error_mlieBracket_le : ∀ i j k, ∀ x ∈ K,
    |pullbackError (I := I) (I' := I') Φ (U i) (mlieBracket I (U j) (U k)) x| ≤ δ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Example: the identity is an isometry. -/
theorem isNearIsometry_refl {ι : Type*} (U : ι → Π x : M, TangentSpace I x) :
    IsNearIsometry (Diffeomorph.refl I M ∞) U 0 := by
  have h : ∀ V W : Π x : M, TangentSpace I x,
      pullbackError (I := I) (I' := I) (Diffeomorph.refl I M ∞) V W = fun _ => 0 := fun V W => by
    funext x
    have h1 : mfderiv I I (Diffeomorph.refl I M ∞) x = ContinuousLinearMap.id ℝ _ := mfderiv_id
    rw [pullbackError, h1]
    exact sub_self _
  refine ⟨fun i j x => ?_, fun i j k x => ?_, fun i j k x => ?_⟩
  · rw [h, abs_zero]
  · rw [h, mvfderiv_const]
    simp
  · rw [h, abs_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
/-- A diffeomorphism that is near to an isometry is near to an isometry on every set. -/
theorem IsNearIsometry.isNearIsometryOn {ι : Type*} {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    {U : ι → Π x : M, TangentSpace I x} {δ : ℝ} (h : IsNearIsometry Φ U δ) (K : Set M) :
    IsNearIsometryOn I I' Φ U K δ :=
  ⟨fun i j x _ => h.abs_error_le i j x, fun i j k x _ => h.abs_mvfderiv_le i j k x,
    fun i j k x _ => h.abs_error_mlieBracket_le i j k x⟩

namespace IsNearIsometryOn

variable {ι : Type*} {Φ : M → M'} {U : ι → Π x : M, TangentSpace I x} {K : Set M} {δ : ℝ} {x : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
/-- The three bounds on a smaller set. -/
theorem mono (h : IsNearIsometryOn I I' Φ U K δ) {K' : Set M} (hK : K' ⊆ K) :
    IsNearIsometryOn I I' Φ U K' δ :=
  ⟨fun i j x hx => h.abs_error_le i j x (hK hx),
    fun i j k x hx => h.abs_mvfderiv_le i j k x (hK hx),
    fun i j k x hx => h.abs_error_mlieBracket_le i j k x (hK hx)⟩

section frame

variable [Fintype ι]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
/-- `|⟪dΦ w, dΦ Uⱼ⟫ - ⟪w, Uⱼ⟫| ≤ N |w| δ`. -/
theorem abs_inner_mfderiv_sub_le (hU : IsParsevalFrame I U) (h : IsNearIsometryOn I I' Φ U K δ)
    (hx : x ∈ K) (w : TangentSpace I x) (j : ι) :
    |(inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U j x)) : ℝ) - inner ℝ w (U j x)| ≤
      Fintype.card ι * ‖w‖ * δ := by
  have h1 : (inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U j x)) : ℝ) - inner ℝ w (U j x) =
      ∑ r, inner ℝ w (U r x) * pullbackError (I' := I') Φ (U r) (U j) x := by
    have h2 : (inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U j x)) : ℝ) =
        ∑ r, inner ℝ w (U r x) * inner ℝ (mfderiv I I' Φ x (U r x)) (mfderiv I I' Φ x (U j x)) := by
      conv_lhs => rw [← hU.sum_smul x w, map_sum, sum_inner]
      simp only [map_smul, real_inner_smul_left]
    rw [h2, ← hU.sum_inner_mul_inner x w (U j x), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [pullbackError]; ring
  rw [h1]
  calc |∑ r, inner ℝ w (U r x) * pullbackError (I' := I') Φ (U r) (U j) x|
      ≤ ∑ _r : ι, ‖w‖ * δ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hU.abs_inner_le x w r) (h.abs_error_le r j x hx) (abs_nonneg _)
          (norm_nonneg _)
    _ = Fintype.card ι * ‖w‖ * δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
/-- **`dΦ` is nearly an isometry**: `| |dΦ w|² - |w|² | ≤ N² δ |w|²`. -/
theorem abs_norm_sq_sub_le (hU : IsParsevalFrame I U) (h : IsNearIsometryOn I I' Φ U K δ)
    (hx : x ∈ K) (w : TangentSpace I x) :
    |‖mfderiv I I' Φ x w‖ ^ 2 - ‖w‖ ^ 2| ≤ Fintype.card ι ^ 2 * δ * ‖w‖ ^ 2 := by
  have h1 : ‖mfderiv I I' Φ x w‖ ^ 2 - ‖w‖ ^ 2 = ∑ j, inner ℝ w (U j x) *
      ((inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U j x)) : ℝ) - inner ℝ w (U j x)) := by
    have h2 : ‖mfderiv I I' Φ x w‖ ^ 2 =
        ∑ j, inner ℝ w (U j x) * (inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U j x)) : ℝ) := by
      have h3 : mfderiv I I' Φ x w =
          ∑ j, (inner ℝ w (U j x) : ℝ) • mfderiv I I' Φ x (U j x) := by
        conv_lhs => rw [← hU.sum_smul x w, map_sum]
        simp only [map_smul]
      calc ‖mfderiv I I' Φ x w‖ ^ 2 = inner ℝ (mfderiv I I' Φ x w)
            (∑ j, (inner ℝ w (U j x) : ℝ) • mfderiv I I' Φ x (U j x)) := by
              rw [← h3, real_inner_self_eq_norm_sq]
        _ = _ := by simp only [inner_sum, real_inner_smul_right]
    rw [h2, ← hU.sum_inner_sq x w, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h1]
  calc _ ≤ ∑ _j : ι, ‖w‖ * (Fintype.card ι * ‖w‖ * δ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hU.abs_inner_le x w j) (h.abs_inner_mfderiv_sub_le hU hx w j)
          (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
/-- `|w| ≤ 2 |dΦ w|`, if `N² δ ≤ 1/2`. -/
theorem norm_le_two_mul (hU : IsParsevalFrame I U) (h : IsNearIsometryOn I I' Φ U K δ)
    (hδ : Fintype.card ι ^ 2 * δ ≤ 1 / 2) (hx : x ∈ K) (w : TangentSpace I x) :
    ‖w‖ ≤ 2 * ‖mfderiv I I' Φ x w‖ := by
  have h1 := (abs_le.1 (h.abs_norm_sq_sub_le hU hx w)).1
  have h2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖w‖)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg ‖mfderiv I I' Φ x w‖]

omit [IsManifold I' ∞ M'] in
/-- The derivative of a map that is near to an isometry is surjective, if the dimensions are the
same. -/
theorem surjective_mfderiv (hU : IsParsevalFrame I U) (h : IsNearIsometryOn I I' Φ U K δ)
    (hdim : finrank ℝ E = finrank ℝ E') (hδ : Fintype.card ι ^ 2 * δ ≤ 1 / 2) (hx : x ∈ K) :
    Function.Surjective (mfderiv I I' Φ x) := by
  have h1 : Function.Injective (mfderiv I I' Φ x) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 := h.norm_le_two_mul hU hδ hx w
    rw [hw, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := E) (V₂ := E')
    (f := (mfderiv I I' Φ x).toLinearMap) hdim).1 h1

end frame

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' => TangentSpace I' x)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The derivative of `⟪dΦ A, dΦ B⟫`. -/
theorem _root_.mvfderiv_inner_mfderiv_eq_pullbackError (hΦ : CMDiffAt ∞ Φ x)
    {A B : Π x : M, TangentSpace I x} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x)
    (q : TangentSpace I x) :
    d% (fun y => (inner ℝ (mfderiv I I' Φ y (A y)) (mfderiv I I' Φ y (B y)) : ℝ)) x q =
      d% (pullbackError (I' := I') Φ A B) x q + d% (fun y => (inner ℝ (A y) (B y) : ℝ)) x q := by
  have h1 := contMDiffAt_inner_mfderiv_mfderiv hΦ hA hB
  have h2 : CMDiffAt ∞ (fun y => (inner ℝ (A y) (B y) : ℝ)) x := contMDiffAt_inner_tangent hA hB
  have h3 : CMDiffAt ∞ (pullbackError (I' := I') Φ A B) x := h1.sub h2
  have h4 := mvfderiv_fun_add (mdiffAt_function h3) (mdiffAt_function h2)
  simp only [pullbackError, sub_add_cancel] at h4
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L q) h4

section connection

variable {d : ℕ} {W : Fin d → Π z : M', TangentSpace I' z}

/-- **The difference of the two connections**, by the formula of Koszul. -/
theorem abs_connectionAlong_sub_le (hU : ∀ i, CMDiff ∞ (T% (U i)))
    (h : IsNearIsometryOn I I' Φ U K δ) (hx : x ∈ K) (hΦ : CMDiffAt ∞ Φ x)
    (hW : ∀ a, CMDiff ∞ (T% (W a))) (hW' : ∀ᶠ z in 𝓝 (Φ x),
      ∃ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I' z), ∀ a, b a = W a z) (i j k : ι) :
    |(inner ℝ (connectionAlong W Φ (U j) x (U i x)) (mfderiv I I' Φ x (U k x)) : ℝ) -
      inner ℝ (leviCivitaConnection I M (U j) x (U i x)) (U k x)| ≤ 3 * δ := by
  have hU' : ∀ i, MDiffAt (T% (U i)) x := fun i => mdiffAt_vectorField (hU i x)
  rw [inner_connectionAlong hΦ hW hW' (hU i x) (hU j x) (hU k x),
    leviCivitaConnection_apply_inner I (hU' i) (hU' j) (hU' k),
    mvfderiv_inner_mfderiv_eq_pullbackError hΦ (hU j x) (hU k x),
    mvfderiv_inner_mfderiv_eq_pullbackError hΦ (hU k x) (hU i x),
    mvfderiv_inner_mfderiv_eq_pullbackError hΦ (hU i x) (hU j x)]
  have hb : ∀ a b c, (inner ℝ (mfderiv I I' Φ x (U a x))
      (mfderiv I I' Φ x (mlieBracket I (U b) (U c) x)) : ℝ) =
      pullbackError (I' := I') Φ (U a) (mlieBracket I (U b) (U c)) x +
        inner ℝ (U a x) (mlieBracket I (U b) (U c) x) := fun a b c => by
    rw [pullbackError, sub_add_cancel]
  simp only [hb]
  have h1 := abs_le.1 (h.abs_mvfderiv_le j k i x hx)
  have h2 := abs_le.1 (h.abs_mvfderiv_le k i j x hx)
  have h3 := abs_le.1 (h.abs_mvfderiv_le i j k x hx)
  have h4 := abs_le.1 (h.abs_error_mlieBracket_le j i k x hx)
  have h5 := abs_le.1 (h.abs_error_mlieBracket_le k j i x hx)
  have h6 := abs_le.1 (h.abs_error_mlieBracket_le i k j x hx)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

variable [Fintype ι] [T2Space M]

/-- The derivative of `⟪V', dΦ V⟫` for parallel fields `V` and `V'` is small. -/
theorem abs_sum_connectionAlong_le (hU : IsParsevalFrame I U) (h : IsNearIsometryOn I I' Φ U K δ)
    (hx : x ∈ K) (hΦ : CMDiffAt ∞ Φ x) (hW : ∀ a, CMDiff ∞ (T% (W a)))
    (hW' : ∀ᶠ z in 𝓝 (Φ x), ∃ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I' z),
      ∀ a, b a = W a z) {C : ℝ} (hC : ∀ i j, ‖leviCivitaConnection I M (U j) x (U i x)‖ ≤ C)
    (v w q : TangentSpace I x) :
    |∑ m, ((inner ℝ v (leviCivitaConnection I M (U m) x q) : ℝ) *
        inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U m x)) +
      inner ℝ v (U m x) *
        inner ℝ (mfderiv I I' Φ x w) (connectionAlong W Φ (U m) x q))| ≤
      Fintype.card ι ^ 3 * (C + 3) * δ * ‖v‖ * ‖w‖ * ‖q‖ := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hN]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans
    (h.abs_error_le (Classical.arbitrary ι) (Classical.arbitrary ι) x hx)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary ι) (Classical.arbitrary ι))
  -- the connection of `M` in the direction `q`
  have hq : ∀ m, leviCivitaConnection I M (U m) x q =
      ∑ p, (inner ℝ q (U p x) : ℝ) • leviCivitaConnection I M (U m) x (U p x) := fun m => by
    conv_lhs => rw [← hU.sum_smul x q, map_sum]
    simp only [map_smul]
  have h1 : ∀ m, |(inner ℝ v (leviCivitaConnection I M (U m) x q) : ℝ)| ≤ N * ‖q‖ * ‖v‖ * C := by
    intro m
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h2 : ‖leviCivitaConnection I M (U m) x q‖ ≤ N * ‖q‖ * C := by
      rw [hq]
      calc _ ≤ ∑ _p : ι, ‖q‖ * C := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            rw [norm_smul]
            exact mul_le_mul (hU.abs_inner_le x q p) (hC p m) (norm_nonneg _) (norm_nonneg _)
        _ = N * ‖q‖ * C := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    calc _ ≤ ‖v‖ * (N * ‖q‖ * C) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  -- the difference of the connections
  have h3 : ∀ m, |(inner ℝ (mfderiv I I' Φ x w)
        (connectionAlong W Φ (U m) x q) : ℝ) -
      inner ℝ w (leviCivitaConnection I M (U m) x q)| ≤ N ^ 2 * ‖w‖ * ‖q‖ * (3 * δ) := by
    intro m
    have h4 : (inner ℝ (mfderiv I I' Φ x w)
        (connectionAlong W Φ (U m) x q) : ℝ) -
        inner ℝ w (leviCivitaConnection I M (U m) x q) =
        ∑ r, ∑ p, inner ℝ w (U r x) * inner ℝ q (U p x) *
          (inner ℝ (connectionAlong W Φ (U m) x (U p x)) (mfderiv I I' Φ x (U r x)) -
            inner ℝ (leviCivitaConnection I M (U m) x (U p x)) (U r x)) := by
      have h5 : (inner ℝ (mfderiv I I' Φ x w)
          (connectionAlong W Φ (U m) x q) : ℝ) =
          ∑ r, ∑ p, inner ℝ w (U r x) * inner ℝ q (U p x) *
            inner ℝ (connectionAlong W Φ (U m) x (U p x)) (mfderiv I I' Φ x (U r x)) := by
        conv_lhs => rw [← hU.sum_smul x w, ← hU.sum_smul x q, connectionAlong_sum_smul]
        simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
          real_inner_smul_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
        rw [mul_left_comm, ← mul_assoc]
        congr 1
        exact real_inner_comm _ _
      have h6 : (inner ℝ w (leviCivitaConnection I M (U m) x q) : ℝ) =
          ∑ r, ∑ p, inner ℝ w (U r x) * inner ℝ q (U p x) *
            inner ℝ (leviCivitaConnection I M (U m) x (U p x)) (U r x) := by
        conv_lhs => rw [← hU.sum_smul x w, hq]
        simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
        rw [mul_left_comm, ← mul_assoc]
        congr 1
        exact real_inner_comm _ _
      rw [h5, h6, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h4]
    calc _ ≤ ∑ _r : ι, ∑ _p : ι, ‖w‖ * ‖q‖ * (3 * δ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [abs_mul, abs_mul]
          refine mul_le_mul (mul_le_mul (hU.abs_inner_le x w r) (hU.abs_inner_le x q p)
            (abs_nonneg _) (norm_nonneg _)) ?_ (abs_nonneg _) (by positivity)
          exact h.abs_connectionAlong_sub_le hU.contMDiff hx hΦ hW hW' p m r
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  -- the main terms cancel
  have h7 := hU.sum_leviCivitaConnection x v w q
  have h8 : ∑ m, ((inner ℝ v (leviCivitaConnection I M (U m) x q) : ℝ) *
        inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U m x)) +
      inner ℝ v (U m x) * inner ℝ (mfderiv I I' Φ x w) (connectionAlong W Φ (U m) x q)) =
      ∑ m, ((inner ℝ v (leviCivitaConnection I M (U m) x q) : ℝ) *
        (inner ℝ (mfderiv I I' Φ x w) (mfderiv I I' Φ x (U m x)) - inner ℝ w (U m x)) +
      inner ℝ v (U m x) * (inner ℝ (mfderiv I I' Φ x w)
        (connectionAlong W Φ (U m) x q) -
          inner ℝ w (leviCivitaConnection I M (U m) x q))) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h7]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [real_inner_comm w (U m x), real_inner_comm w (leviCivitaConnection I M (U m) x q)]
    ring
  rw [h8]
  calc _ ≤ ∑ _m : ι, (N * ‖q‖ * ‖v‖ * C * (N * ‖w‖ * δ) +
          ‖v‖ * (N ^ 2 * ‖w‖ * ‖q‖ * (3 * δ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (h1 m) (h.abs_inner_mfderiv_sub_le hU hx w m) (abs_nonneg _) (by positivity))
          (mul_le_mul (hU.abs_inner_le x v m) (h3 m) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end connection

/-- **The parallel transports along `c` and along `Φ ∘ c` differ by at most a constant times `δ`**,
if `Φ` is smooth near the curve `c` and near to an isometry on it: if `V` is parallel along `c` and
`V'` is parallel along `Φ ∘ c`, then `⟪V', dΦ V⟫` changes on `[0, 1]` by at most a constant times
`δ`. -/
theorem abs_inner_parallel_sub_le [T2Space M] [T2Space M'] {ι : Type*} [Fintype ι]
    {U : ι → Π x : M, TangentSpace I x} (hU : IsParsevalFrame I U) {Φ : M → M'} {O : Set M}
    (hO : IsOpen O) (hΦ : ContMDiffOn I I' ∞ Φ O) (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    {δ : ℝ} (hδ : Fintype.card ι ^ 2 * δ ≤ 1 / 2) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hcO : c '' Icc 0 1 ⊆ O) (h : IsNearIsometryOn I I' Φ U (c '' Icc 0 1) δ) {K S : ℝ}
    (hK : ∀ i j, ∀ x ∈ c '' Icc 0 1, ‖leviCivitaConnection I M (U j) x (U i x)‖ ≤ K)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ‖velocity I c t‖ ≤ S) {V : ∀ t, TangentSpace I (c t)}
    (hV : IsParallelOn I c V (Icc 0 1)) {V' : ∀ t, TangentSpace I' (Φ (c t))}
    (hV' : IsParallelOn I' (fun t => Φ (c t)) V' (Icc 0 1)) :
    |(inner ℝ (V' 1) (mfderiv I I' Φ (c 1) (V 1)) : ℝ) -
        inner ℝ (V' 0) (mfderiv I I' Φ (c 0) (V 0))| ≤
      2 * Fintype.card ι ^ 3 * (K + 3) * S * δ * ‖V 0‖ * ‖V' 0‖ := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h3 : ∀ (x : M) (u : TangentSpace I x), u = 0 := fun x u => by
      rw [← hU.sum_smul x u, Finset.univ_eq_empty, Finset.sum_empty]
    rw [h3 _ (V 1), h3 _ (V 0)]
    simp [hN]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ c '' Icc 0 1 := fun t ht => mem_image_of_mem c ht
  have h0 := hmem 0 (by simp)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans
    (h.abs_error_le (Classical.arbitrary ι) (Classical.arbitrary ι) (c 0) h0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans
    (hK (Classical.arbitrary ι) (Classical.arbitrary ι) (c 0) h0)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have hct : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I c t := fun t => hc.mdifferentiableAt (by simp)
  have hΦc : ∀ t ∈ Icc (0 : ℝ) 1, CMDiffAt ∞ Φ (c t) := fun t ht =>
    hΦ.contMDiffAt (hO.mem_nhds (hcO (hmem t ht)))
  have hc' : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) I' (fun t => Φ (c t)) t :=
    fun t ht => ((hΦc t ht).mdifferentiableAt (by simp)).comp t (hct t)
  -- the function in the frame
  have h1 : ∀ t, (inner ℝ (V' t) (mfderiv I I' Φ (c t) (V t)) : ℝ) = ∑ m,
      inner ℝ (V t) (U m (c t)) * inner ℝ (V' t) (mfderiv I I' Φ (c t) (U m (c t))) := fun t => by
    conv_lhs => rw [← hU.sum_smul (c t) (V t), map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right]
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ F : ℝ, HasDerivWithinAt
      (fun t => (inner ℝ (V' t) (mfderiv I I' Φ (c t) (V t)) : ℝ)) F (Icc 0 1) t ∧
      ‖F‖ ≤ 2 * N ^ 3 * (K + 3) * S * δ * ‖V 0‖ * ‖V' 0‖ := by
    intro t ht
    have hd : FiniteDimensional ℝ (TangentSpace I' (Φ (c t))) :=
      inferInstanceAs (FiniteDimensional ℝ E')
    obtain ⟨W, -, hW, hW'⟩ := exists_contMDiff_orthonormalFrame (Φ (c t))
      (stdOrthonormalBasis ℝ (TangentSpace I' (Φ (c t))))
    have h3 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun m _ =>
      (hV (U m) (hU.contMDiff m) t ht).mul (hV'.hasDerivWithinAt_inner_mfderiv ht (hct t)
        (hΦc t ht) hW hW' (hU.contMDiff m (c t)))
    refine ⟨_, h3.congr (fun r _ => h1 r) (h1 t), ?_⟩
    obtain ⟨w, hw⟩ := h.surjective_mfderiv hU hdim hδ (hmem t ht) (V' t)
    have h5 := h.abs_sum_connectionAlong_le hU (hmem t ht) (hΦc t ht) hW hW'
      (fun i j => hK i j (c t) (hmem t ht)) (V t) w (velocity I c t)
    have h6 := h.norm_le_two_mul hU hδ (hmem t ht) w
    rw [hw] at h5 h6
    rw [Real.norm_eq_abs]
    refine h5.trans ?_
    rw [hV.norm_eq hc ht]
    rw [hV'.norm_eq_of_mdifferentiableAt hc' ht] at h6
    calc N ^ 3 * (K + 3) * δ * ‖V 0‖ * ‖w‖ * ‖velocity I c t‖
        ≤ N ^ 3 * (K + 3) * δ * ‖V 0‖ * (2 * ‖V' 0‖) * S := by
          gcongr
          exact hS t ht
      _ = _ := by ring
  choose! F hF hF' using h2
  have h4 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hF hF'
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using h4

end IsNearIsometryOn

/-- **The parallel transports of two metrics that are close to each other**: if `V` is parallel
along `c` and `V'` is parallel along `Φ ∘ c`, then `⟪V', dΦ V⟫` changes on `[0, 1]` by at most a
constant times `δ`. -/
theorem IsNearIsometry.abs_inner_parallel_sub_le
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' => TangentSpace I' x)]
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} {ι : Type*} {U : ι → Π x : M, TangentSpace I x} {δ : ℝ} [Fintype ι]
    [T2Space M] (hU : IsParsevalFrame I U) (h : IsNearIsometry Φ U δ)
    (hδ : Fintype.card ι ^ 2 * δ ≤ 1 / 2) {K S : ℝ}
    (hK : ∀ i j x, ‖leviCivitaConnection I M (U j) x (U i x)‖ ≤ K) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hS : ∀ t ∈ Icc (0 : ℝ) 1, ‖velocity I c t‖ ≤ S)
    [T2Space M'] {V : ∀ t, TangentSpace I (c t)} (hV : IsParallelOn I c V (Icc 0 1))
    {V' : ∀ t, TangentSpace I' (Φ (c t))}
    (hV' : IsParallelOn I' (fun t => Φ (c t)) V' (Icc 0 1)) :
    |(inner ℝ (V' 1) (mfderiv I I' Φ (c 1) (V 1)) : ℝ) -
        inner ℝ (V' 0) (mfderiv I I' Φ (c 0) (V 0))| ≤
      2 * Fintype.card ι ^ 3 * (K + 3) * S * δ * ‖V 0‖ * ‖V' 0‖ :=
  (h.isNearIsometryOn _).abs_inner_parallel_sub_le hU isOpen_univ Φ.contMDiff.contMDiffOn
    (Φ.mfderivToContinuousLinearEquiv (by simp) (c 0)).toLinearEquiv.finrank_eq hδ hc
    (subset_univ _) (fun i j x _ => hK i j x) hS hV hV'

end error

/-! ### Bounds for the connection in a Parseval frame -/

section bound

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {ι : Type*} [Fintype ι] {U : ι → Π x : M, TangentSpace I x}

/-- A bound for the connection in a Parseval frame on a compact set. -/
theorem IsParsevalFrame.exists_norm_leviCivitaConnection_le_on (hU : IsParsevalFrame I U)
    {s : Set M} (hs : IsCompact s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j, ∀ x ∈ s, ‖leviCivitaConnection I M (U j) x (U i x)‖ ≤ K := by
  have h1 : ∀ p : ι × ι, ∃ K : ℝ, ∀ x ∈ s,
      ‖leviCivitaConnection I M (U p.2) x (U p.1 x)‖ ≤ K := fun p => by
    have h2 := contMDiff_leviCivitaConnection (hU.contMDiff p.1) (hU.contMDiff p.2)
    have h3 : CMDiff ∞ fun x => (inner ℝ (leviCivitaConnection I M (U p.2) x (U p.1 x))
        (leviCivitaConnection I M (U p.2) x (U p.1 x)) : ℝ) := fun x =>
      contMDiffAt_inner_tangent (h2 x) (h2 x)
    have h4 : Continuous fun x => ‖leviCivitaConnection I M (U p.2) x (U p.1 x)‖ := by
      simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
        h3.continuous.sqrt
    obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn h4.continuousOn
    exact ⟨K, fun x hx => (le_abs_self _).trans (hK x hx)⟩
  choose K hK using h1
  refine ⟨∑ p, |K p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun i j x hx => ?_⟩
  exact ((hK (i, j) x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun p => |K p|) (fun p _ => abs_nonneg _) (Finset.mem_univ (i, j)))

/-- A bound for the connection in a Parseval frame of a compact manifold. -/
theorem IsParsevalFrame.exists_norm_leviCivitaConnection_le [CompactSpace M]
    (hU : IsParsevalFrame I U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j x, ‖leviCivitaConnection I M (U j) x (U i x)‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := hU.exists_norm_leviCivitaConnection_le_on isCompact_univ
  exact ⟨K, hK0, fun i j x => hK i j x (mem_univ x)⟩

end bound

end
