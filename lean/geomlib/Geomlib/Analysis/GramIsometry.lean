/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Families of vectors with the same Gram matrix

Two families of vectors of a finite-dimensional inner product space with the same inner products
are carried to each other by an isometry of the space. The family is arbitrary: it can be infinite,
and the vectors can be linearly dependent.

## Main statements

* `exists_linearIsometryEquiv_of_inner_eq`: the statement for an inner product space over `ℝ` or
  `ℂ`.
* `Matrix.exists_mem_unitaryGroup_mulVec_eq`: the same with columns of numbers and a unitary matrix.

For two vectors of a real space of any dimension see `exists_linearIsometryEquiv_pair`.
-/

open Module Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- **Two families of vectors with the same inner products are congruent.** -/
theorem exists_linearIsometryEquiv_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {x y : ι → E}
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) : ∃ e : E ≃ₗᵢ[𝕜] E, ∀ i, e (x i) = y i := by
  set A := Finsupp.linearCombination 𝕜 x
  set B := Finsupp.linearCombination 𝕜 y
  have hn (c : ι →₀ 𝕜) : ‖A c‖ = ‖B c‖ := by
    have h1 : ⟪A c, A c⟫ = ⟪B c, B c⟫ := by
      simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
        inner_smul_left, inner_smul_right, h]
    rw [@norm_eq_sqrt_re_inner 𝕜, @norm_eq_sqrt_re_inner 𝕜, h1]
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hg' (s : LinearMap.range A) : A (g s) = s := congrArg Subtype.val (LinearMap.congr_fun hg s)
  let L : LinearMap.range A →ₗᵢ[𝕜] E :=
    { toLinearMap := B ∘ₗ g
      norm_map' := fun s => by
        rw [LinearMap.comp_apply, ← hn, hg', Submodule.norm_coe] }
  have hL (c : ι →₀ 𝕜) : L ⟨A c, c, rfl⟩ = B c := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    change ‖B (g _) - B c‖ = 0
    rw [← map_sub, ← hn, map_sub, hg', sub_self, norm_zero]
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have h2 : L.extend (A (Finsupp.single i 1)) = B (Finsupp.single i 1) :=
    (L.extend_apply ⟨A (Finsupp.single i 1), _, rfl⟩).trans (hL _)
  simpa [A, B] using h2

/-- **Two families of columns with the same inner products differ by a unitary matrix.** -/
theorem Matrix.exists_mem_unitaryGroup_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {x y : ι → n → 𝕜} (h : ∀ i j, star (x i) ⬝ᵥ x j = star (y i) ⬝ᵥ y j) :
    ∃ U ∈ unitaryGroup n 𝕜, ∀ i, U *ᵥ x i = y i := by
  have hi (v w : n → 𝕜) : ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫ = star v ⬝ᵥ w := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_inner_eq (𝕜 := 𝕜)
    (x := fun i => WithLp.toLp 2 (x i)) (y := fun i => WithLp.toLp 2 (y i))
    fun i j => by rw [hi, hi, h]
  have hU (v : n → 𝕜) : Matrix.of (fun a i => e (EuclideanSpace.single i 1) a) *ᵥ v =
      e (WithLp.toLp 2 v) := by
    have h1 : WithLp.toLp 2 v = ∑ i, v i • EuclideanSpace.single i (1 : 𝕜) := by
      ext a
      simp [Pi.single_apply]
    ext a
    rw [h1, map_sum]
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨_, ?_, fun i => by rw [hU, he]⟩
  rw [mem_unitaryGroup_iff']
  ext i j
  have h2 : ⟪e (EuclideanSpace.single i 1), e (EuclideanSpace.single j 1)⟫ =
      (1 : Matrix n n 𝕜) i j := by
    rw [e.inner_map_map, EuclideanSpace.inner_single_left]
    simp [Matrix.one_apply]
  rw [← h2, PiLp.inner_apply]
  simp [Matrix.mul_apply, star_eq_conjTranspose, mul_comm]
