/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordCounting
import Geomlib.Operators.CliffordRotations

/-!
# The representation of a symmetry on the zero vectors

In `Geomlib.Operators.CliffordCounting` the zero vectors of `D(1, 0)` in a sector are counted by the
index of `D(h, 1)`. Here a unitary symmetry `U`, given by an isometry of the space and a unitary map
of the values, acts on both spaces of zero vectors. For large `h` the trace of `U` on the zero
vectors of `D(1, 0)` is the trace on the even zero vectors of `D(h, 1)` minus the trace on the odd
ones. If a finite group acts, this gives an isomorphism of the representations.

It is assumed that every low-energy sequence comes from the zero vectors of `D(1, 0)`. Then the
space of these zero vectors has finite dimension. The index does not have to be constant.

## Main statements

* `LinearMap.trace_restrict_eq_of_projection`: the trace on a space of approximate vectors.
* `CliffordModel.isEquivariant_superOp_isometry`, `CliffordModel.transport_mem_chargeSpace`: the
  action of isometries on supercharges and on charge spaces.
* `CliffordModel.finiteDimensional_of_splitsInto`: the space of the zero vectors has finite
  dimension, if every low-energy sequence comes from it.
* `CliffordModel.trace_zero`: the theorem.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff InnerProductSpace
open ContinuousLinearMap (adjoint)

/-- Let `U` be an isometry which preserves the space `N` of finite dimension. Let `j : L → H` be
equivariant for a map `u` of `L`, and suppose that `j` followed by the projection to `N` is an
isomorphism `e`. Then the traces of `u` and of `U` on `N` agree. -/
theorem LinearMap.trace_restrict_eq_of_projection {𝕜 H L : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [AddCommGroup L] [Module 𝕜 L] {N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 N] (U : H →ₗᵢ[𝕜] H) (hU : ∀ x ∈ N, U x ∈ N) (u : L →ₗ[𝕜] L)
    (j : L →ₗ[𝕜] H) (hj : ∀ v, j (u v) = U (j v)) (e : L ≃ₗ[𝕜] N)
    (he : ∀ v, ∀ x ∈ N, ⟪x, j v - e v⟫_𝕜 = 0) :
    LinearMap.trace 𝕜 N (U.toLinearMap.restrict hU) = LinearMap.trace 𝕜 L u := by
  set T := U.toLinearMap.restrict hU
  have hT : Function.Surjective T := LinearMap.injective_iff_surjective.1 fun x y h =>
    Subtype.ext (U.injective (congrArg Subtype.val h))
  have h1 (v : L) : e (u v) = T (e v) := by
    refine sub_eq_zero.1 (Subtype.ext ?_)
    set x : N := e (u v) - T (e v)
    have h2 : ⟪(x : H), U (j v - e v)⟫_𝕜 = 0 := by
      obtain ⟨y, hy⟩ := hT x
      rw [← hy]
      exact (U.inner_map_map _ _).trans (he v y y.2)
    have h3 : (x : H) = U (j v - e v) - (j (u v) - e (u v)) := by
      rw [map_sub, ← hj]
      change (e (u v) : H) - U (e v) = _
      abel
    have h4 : ⟪(x : H), x⟫_𝕜 = 0 := by
      conv_lhs => rw [h3, inner_sub_right]
      rw [← h3, h2, he _ _ x.2, sub_zero]
    exact inner_self_eq_zero.1 h4
  have h2 : T = e.conj u := LinearMap.ext fun x => by
    rw [LinearEquiv.conj_apply_apply, h1, e.apply_symm_apply]
  rw [h2, LinearMap.trace_conj']

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ} {P : S →L[ℂ] S}
  {M K : Submodule ℂ (States Z S)}

/-! ### Symmetries given by isometries -/

section isometries

variable {R : Z ≃ₗᵢ[ℝ] Z} {T : Θ ≃ₗᵢ[ℝ] Θ} {W : S ≃ₗᵢ[ℂ] S}

omit [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ Θ] [FiniteDimensional ℂ S] in
/-- Isometries `R` of the space, `T` of the fermions and a unitary map `W` of the values which
implements `T` give an equivalence of the supercharges. -/
theorem isEquivariant_superOp_isometry (hW : ∀ v s, W (θ v s) = θ (T v) (W s)) {E' : Z →L[ℝ] Θ}
    {V V' : Z → Θ} (hE : ∀ z, E' (R z) = T (E z)) (hV : ∀ z, V' (R z) = T (V z)) :
    (superOp θ E V).IsEquivariant (superOp θ E' V') R.toContinuousLinearEquiv W W where
  symbolAt_comp ξ v := by
    obtain ⟨ζ, rfl⟩ := (InnerProductSpace.toDual ℝ Z).surjective ξ
    have h1 : (InnerProductSpace.toDual ℝ Z ζ : Z →L[ℝ] ℝ) ∘L
        (R.toContinuousLinearEquiv.symm : Z →L[ℝ] Z) = innerSL ℝ (R ζ) := by
      ext z
      exact (R.inner_map_eq_flip ζ z).symm
    rw [h1]
    change (superOp θ E' V').symbolVec _ _ = W ((superOp θ E V).symbolVec ζ v)
    rw [symbolVec_superOp, symbolVec_superOp, _root_.smul_apply, _root_.smul_apply, map_smul, hE,
      hW]
  potential_apply z v := by
    change θ (V' (R z)) (W v) = W (θ (V z) v)
    rw [hV, hW]

omit [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ Z] [FiniteDimensional ℂ S] in
/-- The unitary map `W` maps the bilinear with the matrix `B` to the one with `T B T⁻¹`. -/
theorem apply_cliffordBilin (hW : ∀ v s, W (θ v s) = θ (T v) (W s)) {B₁ B₂ : Θ →L[ℝ] Θ}
    (h : ∀ v, B₂ (T v) = T (B₁ v)) (s : S) :
    W (cliffordBilin θ B₁ s) = cliffordBilin θ B₂ (W s) := by
  have b := stdOrthonormalBasis ℝ Θ
  rw [cliffordBilin_eq_sum θ B₁ b, cliffordBilin_eq_sum θ B₂ (b.map T)]
  simp only [_root_.sum_apply, map_sum, mul_apply_eq_comp, hW,
    OrthonormalBasis.map_apply, h]

/-- The symmetries map the states of charge `s` for `(A, B)` to the ones for
`(R A R⁻¹, T B T⁻¹)`. -/
theorem transport_mem_chargeSpace (hθ : IsCliffordRep θ) (hW : ∀ v s, W (θ v s) = θ (T v) (W s))
    {A₁ A₂ : Z →L[ℝ] Z} {B₁ B₂ : Θ →L[ℝ] Θ} (hA₁ : adjoint A₁ = -A₁) (hA₂ : adjoint A₂ = -A₂)
    (hB₁ : adjoint B₁ = -B₁) (hB₂ : adjoint B₂ = -B₂) (hA : ∀ z, A₂ (R z) = R (A₁ z))
    (hB : ∀ v, B₂ (T v) = T (B₁ v)) {s : ℝ} {ψ : States Z S} (hψ : ψ ∈ chargeSpace θ A₁ B₁ s) :
    Lp.transport volume R.toContinuousLinearEquiv W ψ ∈ chargeSpace θ A₂ B₂ s := by
  have := FiniteDimensional.completeSpace ℂ S
  rw [mem_chargeSpace_iff hθ hA₁ hB₁] at hψ
  rw [mem_chargeSpace_iff hθ hA₂ hB₂]
  intro t
  have h1 (t : ℝ) (z : Z) : spaceFlow hA₂ t (R z) = R (spaceFlow hA₁ t z) := by
    have h2 := ContinuousLinearMap.eq_exp_smul_apply (B := A₂) (w := fun t => R (spaceFlow hA₁ t z))
      (fun t => ((R.toContinuousLinearEquiv : Z →L[ℝ] Z).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_exp_smul_const' A₁ t).clm_apply (hasDerivAt_const t z))).congr_deriv (by
          rw [map_zero, add_zero, hA]; rfl)) t
    simp only [spaceFlow_zero] at h2
    exact h2.symm
  have h2 (t : ℝ) (x : S) : valueFlow (hθ.inner_half_cliffordBilin_left hB₂) t (W x) =
      W (valueFlow (hθ.inner_half_cliffordBilin_left hB₁) t x) := by
    let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℝ _
    set f := W.toContinuousLinearEquiv.conjContinuousAlgEquiv
    have h3 : t • (1 / 2 : ℝ) • cliffordBilin θ B₂ = f (t • (1 / 2 : ℝ) • cliffordBilin θ B₁) := by
      ext y
      change _ = W ((t • (1 / 2 : ℝ) • cliffordBilin θ B₁) (W.symm y))
      simp only [← Complex.coe_smul, _root_.smul_apply, map_smul]
      rw [apply_cliffordBilin hW hB, W.apply_symm_apply]
    rw [valueFlow_apply, valueFlow_apply, h3, ← NormedSpace.map_exp f f.continuous]
    refine (ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply _ _ _).trans ?_
    rw [show W.toContinuousLinearEquiv.symm (W x) = x from W.symm_apply_apply x]
    rfl
  have h3 : l2Flow hA₂ (hθ.inner_half_cliffordBilin_left hB₂) volume t
      (Lp.transport volume R.toContinuousLinearEquiv W ψ) =
        Lp.transport volume R.toContinuousLinearEquiv W
          (l2Flow hA₁ (hθ.inner_half_cliffordBilin_left hB₁) volume t ψ) := by
    rw [l2Flow, l2Flow, ← Lp.transport_trans, ← Lp.transport_trans]
    congr 2
    · ext z
      exact h1 _ z
    · ext x
      exact h2 _ x
  rw [h3, hψ t]
  exact (Lp.transport volume R.toContinuousLinearEquiv W).map_smul _ ψ

end isometries

/-! ### The trace -/

omit [FiniteDimensional ℂ S] in
/-- The dilations commute with the symmetries. -/
theorem transport_toScale (R : Z ≃ₗᵢ[ℝ] Z) (W : S ≃ₗᵢ[ℂ] S) (h : ℝ) (F : States Z S) :
    Lp.transport volume R.toContinuousLinearEquiv W (toScale h F) =
      toScale h (Lp.transport volume R.toContinuousLinearEquiv W F) := by
  refine Lp.ext ?_
  rcases le_or_gt h 0 with hh | hh
  · rw [toScale, dite_eq_right hh.not_gt]
    exact .rfl
  · have hr : 0 < h ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hh _
    filter_upwards [Lp.coeFn_transport_isometry R W (coeFn_toScale hh F),
      coeFn_toScale hh (Lp.transport volume R.toContinuousLinearEquiv W F),
      (Measure.quasiMeasurePreserving_smul volume hr.ne').ae
        (Lp.coeFn_transport_isometry R W (ae_eq_refl F))] with z h1 h2 h3
    rw [h1, h2, h3, map_smul, map_smul]

/-- If every low-energy sequence comes from `K`, then `K` has finite dimension. -/
theorem finiteDimensional_of_splitsInto (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z)
    (hM : IsSector θ E B L P M) (hK : K = ((massD θ E B L 1 0).closedOp volume).ker ⊓ M)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hsplit : SplitsInto (V := V) (fun h : ℝ => massD θ E B L h 1) M K 0) :
    FiniteDimensional ℂ K := by
  obtain ⟨J, hJ1, hJ2, -, hJ4⟩ := exists_lowEnergy_of_zero (L := L) (E := E) hθ hB hB2
  have hKk : K ≤ ((massD θ E B L 1 0).closedOp volume).ker := hK.le.trans inf_le_left
  have hKM : K ≤ M := hK.le.trans inf_le_right
  by_contra hinf
  -- an orthonormal sequence of `K`
  obtain ⟨f, hf⟩ : ∃ f : ℕ → K, Orthonormal ℂ f := by
    have : Infinite (Module.Basis.ofVectorSpaceIndex ℂ K) := not_finite_iff_infinite.1 fun _ =>
      hinf (.of_basis (Module.Basis.ofVectorSpace ℂ K))
    exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal
      ((Module.Basis.ofVectorSpace ℂ K).linearIndependent.comp _
        (Infinite.natEmbedding _).injective)⟩
  -- at a suitable large `h n` the vector `J_h (f n)` is almost a zero vector
  choose w hw hw' using hJ2
  have hex (n : ℕ) : ∃ h : ℝ, n < h ∧ 0 < h ∧
      ‖J h ⟨f n, hKk (f n).2⟩ - toScale h (f n : States Z S)‖ < 1 / (n + 2) ∧
      ‖w ⟨f n, hKk (f n).2⟩ h‖ < 1 / (n + 2) := by
    have h0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    exact ((eventually_gt_atTop (n : ℝ)).and ((eventually_gt_atTop 0).and
      (((hJ1 _).eventually (gt_mem_nhds h0)).and
        ((tendsto_zero_iff_norm_tendsto_zero.1 (hw' _)).eventually (gt_mem_nhds h0))))).exists
  choose h hn hpos h1 h2 using hex
  set x : ℕ → States Z S := fun n => J (h n) ⟨f n, hKk (f n).2⟩
  have hfn (n : ℕ) : ‖toScale (h n) (f n : States Z S)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hf.1 n
  have hx (n : ℕ) : |‖x n‖ - 1| < 1 / (n + 2) := by
    rw [show |‖x n‖ - 1| = |‖x n‖ - ‖toScale (h n) (f n : States Z S)‖| by rw [hfn]]
    exact (abs_norm_sub_norm_le _ _).trans_lt (h1 n)
  have h12 (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    gcongr
    linarith [n.cast_nonneg (α := ℝ)]
  have hx2 (n : ℕ) : 1 / 2 < ‖x n‖ := by linarith [(abs_lt.1 (hx n)).1, h12 n]
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlow : IsLowEnergy (fun h : ℝ => massD θ E B L h 1) M h
      fun n => ((‖x n‖⁻¹ : ℝ) : ℂ) • x n := by
    refine ⟨tendsto_atTop_mono (fun n => (hn n).le) tendsto_natCast_atTop_atTop, hpos,
      fun n => M.smul_mem _ (hJ4 P M hM _ _ (hKM (f n).2)), fun n => ?_,
      fun n => ((‖x n‖⁻¹ : ℝ) : ℂ) • w _ (h n),
      fun n => Submodule.smul_mem _ _ (hw _ _ (hpos n)), ?_⟩
    · have h3 : ‖x n‖ ≠ 0 := by linarith [hx2 n]
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h3]
    · refine squeeze_zero_norm (fun n => ?_) (by simpa only [mul_zero] using hlim0.const_mul 2)
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
      have h3 : ‖x n‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith [hx2 n]) two_pos]
        linarith [hx2 n]
      exact mul_le_mul h3 (h2 n).le (norm_nonneg _) zero_le_two
  obtain ⟨j, hj, F, -, v, hlim⟩ := hsplit h _ hlow
  -- the vectors `f (j n)` converge to `F`, but they are orthonormal
  have h3 : Tendsto (fun n => (f (j n) : States Z S)) atTop (𝓝 F) := by
    have h3 := hlim.add ((hlim0.comp hj.tendsto_atTop).const_mul 2)
    rw [mul_zero, add_zero] at h3
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) h3)
    set a := toScale (h (j n)) (f (j n) : States Z S)
    set b := toScale (h (j n)) F
    set y := ((‖x (j n)‖⁻¹ : ℝ) : ℂ) • x (j n)
    have h4 : ‖y - x (j n)‖ = |‖x (j n)‖ - 1| := by
      have h5 : y - x (j n) = ((‖x (j n)‖⁻¹ - 1 : ℝ) : ℂ) • x (j n) := by
        rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
      have h6 : ‖x (j n)‖ ≠ 0 := by linarith [hx2 (j n)]
      rw [h5, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← abs_norm (x (j n)), ← abs_mul,
        abs_norm, sub_mul, inv_mul_cancel₀ h6, one_mul, abs_sub_comm]
    have h5 : a - b = (y - b) - (y - x (j n)) - (x (j n) - a) := by abel
    have h6 : ‖(f (j n) : States Z S) - F‖ = ‖a - b‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h7 := (norm_sub_le ((y - b) - (y - x (j n))) (x (j n) - a)).trans
      (add_le_add_left (norm_sub_le (y - b) (y - x (j n))) _)
    have h8 : ‖y - b - (0 : ℝ → V →ₗ[ℂ] States Z S) (h (j n)) v‖ = ‖y - b‖ := by
      rw [Pi.zero_apply, LinearMap.zero_apply, sub_zero]
    rw [h6, h5, Function.comp_apply, h8]
    linarith [h1 (j n), hx (j n)]
  have h4 : ‖F‖ = 1 := tendsto_nhds_unique h3.norm
    (tendsto_const_nhds.congr fun n => (hf.1 (j n)).symm)
  have h5 : ⟪F, F⟫_ℂ = 0 := tendsto_nhds_unique
    (h3.inner (h3.comp (tendsto_add_atTop_nat 1)))
    (tendsto_const_nhds.congr fun n => (hf.2 (hj (Nat.lt_succ_self n)).ne).symm)
  rw [inner_self_eq_zero.1 h5, norm_zero] at h4
  exact zero_ne_one h4

/-- **The representation of a symmetry on the zero vectors.** `U` is given by an isometry `R` of the
space and a unitary map `W` of the values. `K` is the space of the zero vectors of `D(1, 0)` in the
sector `M`. `K` is even and preserved by `U`, `D(h, 1)` has compact resolvent on the sector, and
every low-energy sequence comes from `K`. For arbitrarily large `h`, the trace of `U` on the even
zero vectors of `D(h, 1)` in the sector minus the trace on the odd ones is `t`. Then `t` is the
trace of `U` on `K`. -/
theorem trace_zero (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (hP : IsParity θ P)
    (hM : IsSector θ E B L P M) (hK : K = ((massD θ E B L 1 0).closedOp volume).ker ⊓ M)
    (heven : K ≤ evenStates P) (hc : ∀ h : ℝ, 0 < h → CompactOn M (massD θ E B L h 1))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hsplit : SplitsInto (V := V) (fun h : ℝ => massD θ E B L h 1) M K 0)
    {R : Z ≃ₗᵢ[ℝ] Z} {W : S ≃ₗᵢ[ℂ] S} {U : States Z S →ₗᵢ[ℂ] States Z S}
    (hU : ∀ F, U F = Lp.transport volume R.toContinuousLinearEquiv W F)
    (hUK : ∀ F ∈ K, U F ∈ K) {t : ℂ}
    (ht : ∃ᶠ h : ℝ in atTop,
      ∃ (h1 : ∀ ψ ∈ ((massD θ E B L h 1).closedOp volume).ker ⊓ M ⊓ evenStates P,
          U ψ ∈ ((massD θ E B L h 1).closedOp volume).ker ⊓ M ⊓ evenStates P)
        (h2 : ∀ ψ ∈ ((massD θ E B L h 1).closedOp volume).ker ⊓ M ⊓ oddStates P,
          U ψ ∈ ((massD θ E B L h 1).closedOp volume).ker ⊓ M ⊓ oddStates P),
      LinearMap.trace ℂ _ (U.toLinearMap.restrict h1) -
        LinearMap.trace ℂ _ (U.toLinearMap.restrict h2) = t) :
    LinearMap.trace ℂ K (U.toLinearMap.restrict hUK) = t := by
  have hfin := finiteDimensional_of_splitsInto hθ hB hB2 hM hK hsplit
  have := hM.isClosed.completeSpace_coe
  have hKk : K ≤ ((massD θ E B L 1 0).closedOp volume).ker := hK.le.trans inf_le_left
  have hKM : K ≤ M := hK.le.trans inf_le_right
  obtain ⟨χ, J, hJ0, hJ1, hJ2, hJ3, hJ4⟩ :=
    exists_lowEnergy_of_zero_radial (L := L) (E := E) hθ hB hB2
  -- the maps `J_h` are equivariant
  have hJU (h : ℝ) (F : K) : J h ⟨U F, hKk (hUK F F.2)⟩ = U (J h ⟨F, hKk F.2⟩) := by
    refine Lp.ext ((hJ0 h _).trans ?_)
    change (fun z => χ ‖z‖ • (toScale h (U F) : States Z S) z) =ᵐ[volume] _
    rw [hU, hU, ← transport_toScale]
    filter_upwards [Lp.coeFn_transport_isometry R W (hJ0 h ⟨F, hKk F.2⟩),
      Lp.coeFn_transport_isometry R W (ae_eq_refl (toScale h (F : States Z S)))] with z h1 h2
    rw [h1, h2, LinearIsometryEquiv.norm_map]
    exact (map_smul (W.toLinearEquiv.restrictScalars ℝ) _ _).symm
  obtain ⟨h, hht, hh⟩ := exists_seq_forall_of_frequently (ht.and_eventually (eventually_gt_atTop 0))
  have key := LinearPMap.IsSupercharge.eventually_equiv_ker_part (γ := P.compLpL 2 volume)
    (D := fun n => (massD θ E B L (h n) 1).closedOp volume) (M := M)
    (fun n => isSupercharge_massD hθ hB hP _ _) (fun n => hM.reduces hθ hB _ _) hM.parity
    (fun n => hc _ (hh n).2) (fun n => J (h n) ∘ₗ Submodule.inclusion hKk)
    (fun n F => ⟨hJ4 P M hM _ _ (hKM F.2), hJ3 P _ _ (heven F.2)⟩)
    (fun F => (tendsto_norm_of_sub_toScale (hJ1 ⟨F, hKk F.2⟩)).comp hht) (fun F => ?_)
    (fun φ hφ ψ w hψ hψ1 hw hw' => ?_) (.inl hfin)
  · obtain ⟨n, -, hn⟩ := key.2.exists
    have hn' := (hh n).1
    generalize ((massD θ E B L (h n) 1).closedOp volume).ker ⊓ M = N at hn hn'
    obtain ⟨hn, e, he⟩ := hn
    obtain ⟨h1, h2, h3⟩ := hn'
    -- there are no odd zero vectors
    have h4 (ψ) (hψ : ψ ∈ N ⊓ oddStates P) : ψ = 0 := by
      have h5 : P.compLpL 2 volume ψ = ψ := hn hψ.1
      have h6 : P.compLpL 2 volume ψ = -ψ := hψ.2
      have h7 : (2 : ℂ) • ψ = 0 := by
        rw [two_smul]
        nth_rw 1 [h5.symm.trans h6]
        exact neg_add_cancel ψ
      exact (smul_eq_zero.1 h7).resolve_left two_ne_zero
    have : Subsingleton (N ⊓ oddStates P : Submodule ℂ (States Z S)) :=
      ⟨fun a b => Subtype.ext ((h4 a a.2).trans (h4 b b.2).symm)⟩
    have h5 : N ⊓ evenStates P = N := inf_eq_left.2 hn
    have h6 : FiniteDimensional ℂ (N ⊓ evenStates P : Submodule ℂ (States Z S)) := by
      rw [h5]
      exact e.finiteDimensional
    rw [Subsingleton.elim (U.toLinearMap.restrict h2) 0, map_zero, sub_zero] at h3
    rw [← h3]
    exact (LinearMap.trace_restrict_eq_of_projection (j := J (h n) ∘ₗ Submodule.inclusion hKk) U h1
      (U.toLinearMap.restrict hUK) (fun F => hJU (h n) F)
      (e := e.trans (LinearEquiv.ofEq _ _ h5.symm)) fun F ψ hψ => he F ψ hψ.1).symm
  · obtain ⟨w, hw, hw'⟩ := hJ2 ⟨F, hKk F.2⟩
    exact ⟨fun n => w (h n), fun n => hw _ (hh n).2, hw'.comp hht⟩
  · obtain ⟨j, hj, F, hF, v, hlim⟩ := hsplit (h ∘ φ) ψ
      ⟨hht.comp hφ.tendsto_atTop, fun n => (hh _).2, hψ, hψ1, w, hw, hw'⟩
    refine ⟨j, hj, ⟨F, hF⟩, ?_⟩
    have h2 := (hJ1 ⟨F, hKk hF⟩).comp ((hht.comp hφ.tendsto_atTop).comp hj.tendsto_atTop)
    have h3 := hlim.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
    rw [Pi.zero_apply, LinearMap.zero_apply, sub_zero, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, norm_sub_rev (J _ _)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end CliffordModel
