/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordCounting
import Geomlib.Operators.CliffordTrace
import Geomlib.Operators.FirstOrderFibre

/-!
# Sectors given by kernels, discrete symmetries and spectator fermions

Context (true and complete): pure mathematics, functional analysis. We continue
`Geomlib.Operators.CliffordSectors`: there the eigenspaces of the generators of symmetries are
sectors of the supercharges `D(h, m)`. Here are three other kinds of sectors, and facts on the index
of the supercharges in a sector.

## Main statements

* `CliffordModel.isSector_ker`: the kernel of a bounded operator on the states which commutes with
  the supercharges, the parity, the dilations and the radial multipliers.
* `CliffordModel.isSector_ker_compLpL`: the states with values in the kernel of an operator which
  commutes with the fermions and the parity.
* `CliffordModel.isSector_fixed`: the states which are fixed by a unitary symmetry, for instance by
  a reflection.
* `CliffordModel.compactOn_mono`: a compact resolvent in a sector gives one in smaller sectors.
* `CliffordModel.sectorIndex_eq_sub`: the index in a sector is the number of the even eigenvalues
  below `E₀` minus the number of the odd ones, for every `E₀ > 0`.
* `CliffordModel.sumMap`, `CliffordModel.cliffordBilin_sumMap`: fermions of two kinds; bilinears of
  a direct sum of maps are sums of bilinears.
* `CliffordModel.cliffordBilin_comm`: an operator which commutes, or anticommutes, with all fermions
  commutes with all bilinears.
* `CliffordModel.isTrial_zero_general`: the empty family of trial states.

The examples at the end: the eigenspaces of a bilinear of fermions which do not occur in the
supercharge; the reflection `z ↦ -z` for the supercharges of an oscillator; the index on a point.
-/

open Finset InnerProductSpace MeasureTheory Filter Topology
open scoped ContDiff LinearPMap
open ContinuousLinearMap (adjoint)

namespace CliffordModel

/-! ### Sectors -/

section sectors

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ} {P : S →L[ℂ] S}
  {M M' : Submodule ℂ (States Z S)}

/-- **The kernel of an operator on the states is a sector**, if the operator commutes with the
supercharges, the parity, the dilations and the radial multipliers. -/
theorem isSector_ker (hθ : IsCliffordRep θ) (hB : Continuous B)
    (T : States Z S →L[ℂ] States Z S)
    (h1 : ∀ h m x y, (x, y) ∈ ((massD θ E B L h m).closedOp volume).graph →
      (T x, T y) ∈ ((massD θ E B L h m).closedOp volume).graph)
    (h2 : ∀ ψ, P.compLpL 2 volume (T ψ) = T (P.compLpL 2 volume ψ))
    (h3 : ∀ h ψ, toScale h (T ψ) = T (toScale h ψ))
    (h4 : ∀ (χ : ℝ → ℝ) (ψ ψ' : States Z S), ψ' =ᵐ[volume] (fun z => χ ‖z‖ • ψ z) →
      T ψ' =ᵐ[volume] fun z => χ ‖z‖ • T ψ z) :
    IsSector θ E B L P (LinearMap.ker (T : States Z S →ₗ[ℂ] States Z S)) := by
  have := FiniteDimensional.completeSpace ℂ S
  have key (h m : ℝ) (x y : States Z S)
      (hxy : (x, y) ∈ ((massD θ E B L h m).closedOp volume).graph) (z : ℂ) (hz : z.im ≠ 0)
      (h0 : T (y - z • x) = 0) : T x = 0 := by
    have h5 := (isSelfAdjoint_massD (E := E) (L := L) hθ hB h m).abs_im_mul_norm_le (z := z)
      (h1 h m x y hxy)
    rw [map_sub, map_smul, sub_eq_zero] at h0
    rw [h0, sub_self, norm_zero] at h5
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h5 (abs_pos.2 hz))
  refine ⟨T.isClosed_ker, fun h m x y hxy => ⟨fun hx => ?_, fun hx => ?_⟩, fun ψ hψ => ?_,
    fun h ψ => ?_, fun χ _ _ ψ hψ ψ' h5 => ?_⟩
  · refine key h m x y hxy (-Complex.I) (by simp) ?_
    rw [neg_smul, sub_neg_eq_add]
    exact hx
  · exact key h m x y hxy Complex.I (by simp) hx
  · change T _ = 0
    rw [← h2, show T ψ = 0 from hψ, map_zero]
  · change T _ = 0 ↔ T ψ = 0
    rw [← h3, map_eq_zero_iff _ (toScale h).injective]
  · refine Lp.ext ((h4 χ ψ ψ' h5).trans ?_)
    rw [show T ψ = 0 from hψ]
    filter_upwards [Lp.coeFn_zero S 2 (volume : Measure Z)] with z hz
    rw [hz, Pi.zero_apply, smul_zero]

/-- The states with values in the kernel of `A` are a sector, if `A` commutes with the fermions and
the parity. -/
theorem isSector_ker_compLpL (hθ : IsCliffordRep θ) (hB : Continuous B) {A : S →L[ℂ] S}
    (hA : ∀ v s, A (θ v s) = θ v (A s)) (hP : ∀ s, P (A s) = A (P s)) :
    IsSector θ E B L P
      (LinearMap.ker (A.compLpL 2 volume : States Z S →L[ℂ] States Z S).toLinearMap) := by
  have := FiniteDimensional.completeSpace ℂ S
  have hb (h m : ℝ) : (massD θ E B L h m).IsLocallyBounded (volume : Measure Z) :=
    isLocallyBounded_massD hB h m
  have hi (h m : ℝ) : (massD θ E B L h m).Intertwines (massD θ E B L h m) A A :=
    { symbolAt_apply := fun ξ v => by
        obtain ⟨ζ, rfl⟩ := (InnerProductSpace.toDual ℝ Z).surjective ξ
        change (superOp θ E _).symbolVec ζ (A v) = A ((superOp θ E _).symbolVec ζ v)
        rw [symbolVec_superOp, _root_.smul_apply, _root_.smul_apply, map_smul, hA]
      potential_apply := fun z v => (hA _ v).symm }
  have hA' (ψ : States Z S) := A.coeFn_compLpL (μ := (volume : Measure Z)) ψ
  refine isSector_ker hθ hB _ (fun h m x y hxy => (hi h m).mem_graph_closedOp (hb h m) (hb h m) hxy)
    (fun ψ => Lp.ext ?_) (fun h ψ => Lp.ext ?_) fun χ ψ ψ' h1 => ?_
  · have h1 := P.coeFn_compLpL (μ := (volume : Measure Z)) ψ
    filter_upwards [hA' ψ, h1, hA' (P.compLpL 2 volume ψ),
      P.coeFn_compLpL (μ := (volume : Measure Z)) (A.compLpL 2 volume ψ)] with z e1 e2 e3 e4
    exact e4.trans ((congrArg P e1).trans ((hP _).trans ((congrArg A e2).symm.trans e3.symm)))
  · rcases le_or_gt h 0 with hh | hh
    · rw [toScale, dite_eq_right hh.not_gt]
      exact .rfl
    · have hr : 0 < h ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hh _
      filter_upwards [coeFn_toScale hh (A.compLpL 2 volume ψ), hA' (toScale h ψ),
        coeFn_toScale hh ψ, (Measure.quasiMeasurePreserving_smul volume hr.ne').ae (hA' ψ)]
        with z e1 e2 e3 e4
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [e3, map_smul]
      exact congrArg _ e4
  · filter_upwards [hA' ψ, hA' ψ', h1] with z e1 e2 e3
    refine e2.trans ?_
    rw [e3, ← Complex.coe_smul, map_smul, Complex.coe_smul]
    exact congrArg _ e1.symm

/-- The states which are fixed by a unitary symmetry are a sector. -/
theorem isSector_fixed (hθ : IsCliffordRep θ) (hB : Continuous B) {R : Z ≃ₗᵢ[ℝ] Z} {T : Θ ≃ₗᵢ[ℝ] Θ}
    {W : S ≃ₗᵢ[ℂ] S} (hW : ∀ v s, W (θ v s) = θ (T v) (W s)) (h1 : ∀ z, E (R z) = T (E z))
    (h2 : ∀ z, B (R z) = T (B z)) (h3 : ∀ z, L (R z) = T (L z)) (hP : ∀ s, P (W s) = W (P s)) :
    IsSector θ E B L P (LinearMap.eqLocus
      (Lp.transport volume R.toContinuousLinearEquiv W).toLinearEquiv.toLinearMap
        LinearMap.id) := by
  set U : States Z S ≃ₗᵢ[ℂ] States Z S := Lp.transport volume R.toContinuousLinearEquiv W with hU
  have hb (h m : ℝ) : (massD θ E B L h m).IsLocallyBounded (volume : Measure Z) :=
    isLocallyBounded_massD hB h m
  have hU' (ψ : States Z S) : U ψ =ᵐ[volume] fun z => W (ψ (R.symm z)) :=
    Lp.coeFn_transport_isometry R W (ae_eq_refl ψ)
  have hR := R.symm.measurePreserving.quasiMeasurePreserving
  have h4 : LinearMap.eqLocus U.toLinearEquiv.toLinearMap LinearMap.id =
      LinearMap.ker (((U.toContinuousLinearEquiv : States Z S →L[ℂ] States Z S) -
        ContinuousLinearMap.id ℂ _ : States Z S →L[ℂ] States Z S) :
          States Z S →ₗ[ℂ] States Z S) := by
    ext ψ
    exact sub_eq_zero.symm
  rw [h4]
  refine isSector_ker hθ hB _ (fun h m x y hxy => ?_) (fun ψ => ?_) (fun h ψ => ?_)
    fun χ ψ ψ' h1 => ?_
  · refine Submodule.sub_mem _ (((isEquivariant_superOp_isometry hW h1 fun z => ?_)
      |>.transport_mem_graph_closedOp_iff (hb h m) (hb h m)).2 hxy) hxy
    simp only [h2, h3, map_add, map_neg, map_smul]
  · change P.compLpL 2 volume (U ψ - ψ) = U (P.compLpL 2 volume ψ) - P.compLpL 2 volume ψ
    rw [map_sub]
    refine congrArg (· - _) (Lp.ext ?_)
    filter_upwards [hU' ψ, hU' (P.compLpL 2 volume ψ), P.coeFn_compLpL (U ψ),
      hR.ae (P.coeFn_compLpL (μ := (volume : Measure Z)) ψ)] with z e1 e2 e3 e4
    exact e3.trans ((congrArg P e1).trans ((hP _).trans ((congrArg W e4).symm.trans e2.symm)))
  · change toScale h (U ψ - ψ) = U (toScale h ψ) - toScale h ψ
    rw [map_sub, hU, transport_toScale]
  · change ((U ψ' - ψ' : States Z S) : Z → S) =ᵐ[volume]
      fun z => χ ‖z‖ • (U ψ - ψ : States Z S) z
    filter_upwards [hU' ψ, hU' ψ', h1, hR.ae h1, Lp.coeFn_sub (U ψ') ψ', Lp.coeFn_sub (U ψ) ψ]
      with z e1 e2 e3 e4 e5 e6
    rw [e5, e6, Pi.sub_apply, Pi.sub_apply, e1, e2, e3, e4, smul_sub, R.symm.norm_map,
      ← Complex.coe_smul, map_smul, Complex.coe_smul]

omit [FiniteDimensional ℝ Z] [BorelSpace Z] [FiniteDimensional ℂ S] in
/-- If an operator has compact embedding in `N × N'`, then also in smaller closed subspaces. -/
theorem _root_.LinearPMap.HasCompactEmbedding.part_of_le {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : H →ₗ.[ℂ] K}
    {N N₁ : Submodule ℂ H} {N' N₁' : Submodule ℂ K} [CompleteSpace N₁]
    (h : (T.part N N').HasCompactEmbedding) (h1 : N₁ ≤ N) (h2 : N₁' ≤ N') :
    (T.part N₁ N₁').HasCompactEmbedding := by
  rw [LinearPMap.hasCompactEmbedding_iff_seq]
  intro u C h3 h4
  obtain ⟨w, φ, hφ, hw⟩ := h.exists_seq
    (fun n => ⟨⟨(u n : N₁), h1 (u n : N₁).2⟩, (u n).2.1, h2 (u n).2.2⟩) C h3 h4
  have h5 : CauchySeq fun n => (u (φ n) : N₁) :=
    N₁.subtypeₗᵢ.cauchySeq_comp_iff.1 (N.subtypeₗᵢ.cauchySeq_comp_iff.2 hw.cauchySeq)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h5
  exact ⟨v, φ, hφ, hv⟩

/-- The sectors inside a sector with compact resolvent have compact resolvent. -/
theorem compactOn_mono {D : FirstOrder ℂ Z S S} (h : CompactOn M D) (hM : M' ≤ M)
    (hM' : IsClosed (M' : Set (States Z S))) : CompactOn M' D := by
  have := hM'.completeSpace_coe
  exact h.part_of_le hM hM

/-- The index in a sector by counting: for every `E₀ > 0` it is the number of the even eigenvalues
below `E₀` minus the number of the odd ones, and both numbers are finite. -/
theorem sectorIndex_eq_sub (hθ : IsCliffordRep θ) (hB : Continuous B) (hP : IsParity θ P)
    (hM : IsSector θ E B L P M) {h m : ℝ} (hc : CompactOn M (massD θ E B L h m)) {E₀ : ℝ}
    (hE : 0 < E₀) : ∃ n n' : ℕ, numEven P M (massD θ E B L h m) E₀ = n ∧
      numOdd P M (massD θ E B L h m) E₀ = n' ∧ sectorIndex P M (massD θ E B L h m) = n - n' := by
  have := FiniteDimensional.completeSpace ℂ S
  have := hM.isClosed.completeSpace_coe
  set γ : States Z S →L[ℂ] States Z S := P.compLpL 2 volume
  set Q := (massD θ E B L h m).closedOp (volume : Measure Z)
  have h1 : LinearPMap.IsSupercharge γ Q := isSupercharge_massD hθ hB hP h m
  have h2 : Q.Reduces M M := hM.reduces hθ hB h m
  -- the parity commutes with the projection to `M`
  have h3 (x : States Z S) : M.starProjection (γ x) = γ (M.starProjection x) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hM.parity _ (M.starProjection_apply_mem x)) fun w hw => ?_
    rw [← map_sub]
    refine (h1.isGrading.isSymmetric _ _).trans ?_
    exact (Submodule.mem_orthogonal' _ _).1 (M.sub_starProjection_mem_orthogonal x) _
      (hM.parity w hw)
  have := (hM.isClosed.inter (ContinuousLinearMap.isClosed_evenPart (γ := γ))).completeSpace_coe
  have := (hM.isClosed.inter (ContinuousLinearMap.isClosed_oddPart (γ := γ))).completeSpace_coe
  have h4 : Q.Reduces (M ⊓ γ.evenPart) (M ⊓ γ.oddPart) := by
    refine h2.inf h1.reduces (fun x => ?_) fun x => ?_
    · rw [h1.isGrading.starProjection_evenPart, h1.isGrading.starProjection_evenPart, map_smul,
        map_add, h3]
    · rw [h1.isGrading.starProjection_oddPart, h1.isGrading.starProjection_oddPart, map_smul,
        map_sub, h3]
  set T := Q.part (M ⊓ γ.evenPart) (M ⊓ γ.oddPart) with hT
  have h5 : T† = Q.part (M ⊓ γ.oddPart) (M ⊓ γ.evenPart) := by
    rw [hT, h4.adjoint_part h1.dense_domain, LinearPMap.isSelfAdjoint_def.1 h1.isSelfAdjoint]
  have h6 : T.HasCompactEmbedding := hc.part_of_le inf_le_left inf_le_left
  have h7 : T†.HasCompactEmbedding := h5 ▸ hc.part_of_le inf_le_left inf_le_left
  have hd := h4.dense_domain_part h1.dense_domain
  have h8 := (h6.count_lt_top E₀).ne
  have h9 := (h7.count_lt_top E₀).ne
  refine ⟨(T.count E₀).toNat, (T†.count E₀).toNat, (ENat.natCast_toNat h8).symm, ?_,
    (h6.isFredholm (h1.isClosed.part) hd h7).index_eq_count_sub_count hd hE
      (ENat.natCast_toNat h8).symm (ENat.natCast_toNat h9).symm⟩
  rw [ENat.natCast_toNat h9, h5]
  rfl

omit [FiniteDimensional ℂ S] in
/-- For `V = 0` there are no trial states. -/
theorem isTrial_zero_general (P : S →L[ℂ] S) (D : ℝ → FirstOrder ℂ Z S S)
    (M : Submodule ℂ (States Z S)) : IsTrial (V := EuclideanSpace ℂ (Fin 0)) P D M 0 where
  mem := .of_forall fun _ _ => Submodule.zero_mem _
  norm v := by
    rw [Subsingleton.elim v 0]
    simp
  energy v := ⟨0, .of_forall fun _ => Submodule.zero_mem _, tendsto_const_nhds⟩
  escape v R := by
    refine tendsto_const_nhds.congr fun h => ?_
    rw [Pi.zero_apply, LinearMap.zero_apply]
    exact ((eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero S 2 volume))).trans
      eLpNorm_zero).symm

end sectors

/-! ### Two kinds of fermions -/

section sums

variable {Θ₁ Θ₂ S : Type*} [NormedAddCommGroup Θ₁] [InnerProductSpace ℝ Θ₁] [FiniteDimensional ℝ Θ₁]
  [NormedAddCommGroup Θ₂] [InnerProductSpace ℝ Θ₂] [FiniteDimensional ℝ Θ₂]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- A map of the first summand and a map of the second summand side by side. -/
noncomputable def sumMap (f : Θ₁ →L[ℝ] Θ₁) (g : Θ₂ →L[ℝ] Θ₂) :
    WithLp 2 (Θ₁ × Θ₂) →L[ℝ] WithLp 2 (Θ₁ × Θ₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Θ₁ Θ₂).symm.toContinuousLinearMap ∘L (f.prodMap g) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ Θ₁ Θ₂).toContinuousLinearMap

omit [FiniteDimensional ℝ Θ₁] [FiniteDimensional ℝ Θ₂] in
/-- `sumMap f g (v, w) = (f v, g w)`. -/
theorem sumMap_apply (f : Θ₁ →L[ℝ] Θ₁) (g : Θ₂ →L[ℝ] Θ₂) (x : WithLp 2 (Θ₁ × Θ₂)) :
    sumMap f g x = WithLp.toLp 2 (f x.fst, g x.snd) := rfl

omit [FiniteDimensional ℝ Θ₁] [FiniteDimensional ℝ Θ₂] in
/-- On the first summand `sumMap f g` is `f`. -/
theorem sumMap_inl (f : Θ₁ →L[ℝ] Θ₁) (g : Θ₂ →L[ℝ] Θ₂) (v : Θ₁) :
    sumMap f g (WithLp.inlIsometry ℝ Θ₁ Θ₂ v) = WithLp.inlIsometry ℝ Θ₁ Θ₂ (f v) := by
  rw [sumMap_apply]
  simp

theorem adjoint_sumMap {f : Θ₁ →L[ℝ] Θ₁} {g : Θ₂ →L[ℝ] Θ₂} (hf : adjoint f = -f)
    (hg : adjoint g = -g) : adjoint (sumMap f g) = -sumMap f g := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, inner_neg_left, sumMap_apply,
    sumMap_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪x.fst, f y.fst⟫_ℝ + ⟪x.snd, g y.snd⟫_ℝ = -(⟪f x.fst, y.fst⟫_ℝ + ⟪g x.snd, y.snd⟫_ℝ)
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left g, hf, hg,
    _root_.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_left, neg_add]

/-- The bilinears of the two kinds of fermions add up. -/
theorem cliffordBilin_sumMap (θ : WithLp 2 (Θ₁ × Θ₂) →ₗ[ℝ] S →L[ℂ] S) (f : Θ₁ →L[ℝ] Θ₁)
    (g : Θ₂ →L[ℝ] Θ₂) : cliffordBilin θ (sumMap f g) =
      cliffordBilin (θ ∘ₗ (WithLp.inlIsometry ℝ Θ₁ Θ₂).toLinearMap) f +
        cliffordBilin (θ ∘ₗ (WithLp.inrIsometry ℝ Θ₁ Θ₂).toLinearMap) g := by
  rw [cliffordBilin_eq_sum θ _ ((stdOrthonormalBasis ℝ Θ₁).prod (stdOrthonormalBasis ℝ Θ₂)),
    cliffordBilin_eq_sum _ _ (stdOrthonormalBasis ℝ Θ₁),
    cliffordBilin_eq_sum _ _ (stdOrthonormalBasis ℝ Θ₂), Fintype.sum_sum_type]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_
  · rw [OrthonormalBasis.prod_apply, sumMap_apply]
    simp
  · rw [OrthonormalBasis.prod_apply, sumMap_apply]
    simp

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]

/-- An operator which commutes with all fermions, or anticommutes with all, commutes with the
bilinears. -/
theorem cliffordBilin_comm {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {A : S →L[ℂ] S} {ε : ℝ} (hε : ε * ε = 1)
    (hA : ∀ v s, A (θ v s) = ε • θ v (A s)) (B : Θ →L[ℝ] Θ) (s : S) :
    A (cliffordBilin θ B s) = cliffordBilin θ B (A s) := by
  rw [cliffordBilin_eq_sum θ B (stdOrthonormalBasis ℝ Θ)]
  simp only [_root_.sum_apply, map_sum, mul_apply_eq_comp, hA]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, smul_smul, ← Complex.ofReal_mul, hε,
    Complex.ofReal_one, one_smul]

/-- A symmetric map with square `1` is an isometry. -/
noncomputable def involution {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (f : V →L[𝕜] V) (h1 : ∀ v w, ⟪f v, w⟫_𝕜 = ⟪v, f w⟫_𝕜) (h2 : ∀ v, f (f v) = v) :
    V ≃ₗᵢ[𝕜] V where
  toLinearEquiv := LinearEquiv.ofInvolutive f.toLinearMap h2
  norm_map' v := by
    change ‖f v‖ = ‖v‖
    have h := h1 v (f v)
    rw [h2, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

end sums

/-! ### Examples -/

section examples

variable {Z Θ Θ' S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ']
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- **Spectators.** The fermions `θ(0, c)` do not occur in the supercharge of the fermions
`θ(v, 0)`. The eigenspaces of their bilinears are sectors, if the parity commutes with the
spectators. -/
example {θ : WithLp 2 (Θ × Θ') →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {E L : Z →L[ℝ] Θ}
    {B : Z → Θ} (hB : Continuous B) {P : S →L[ℂ] S}
    (hP : ∀ c s, P (θ (WithLp.toLp 2 (0, c)) s) = θ (WithLp.toLp 2 (0, c)) (P s))
    (g : Θ' →L[ℝ] Θ') (l : ℂ) :
    IsSector (θ ∘ₗ (WithLp.inlIsometry ℝ Θ Θ').toLinearMap) E B L P
      (LinearMap.ker ((cliffordBilin (θ ∘ₗ (WithLp.inrIsometry ℝ Θ Θ').toLinearMap) g -
        l • 1).compLpL 2 volume : States Z S →L[ℂ] States Z S).toLinearMap) := by
  refine isSector_ker_compLpL hθ.inl hB (fun v s => ?_) fun s => ?_
  · simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, map_sub, map_smul]
    refine congrArg (· - _) (cliffordBilin_comm (ε := -1) (by norm_num) (fun c s => ?_) g s).symm
    rw [neg_one_smul]
    exact hθ.anticomm_inl_inr v c s
  · simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, map_sub, map_smul]
    exact congrArg (· - _) (cliffordBilin_comm (ε := 1) (by norm_num)
      (fun c s => (hP c s).trans (one_smul ℝ _).symm) g s)

/-- **A reflection.** The supercharges `θ(E p + m L z)` commute with the reflection `z ↦ -z`
together with the parity on the values. The states which it fixes are a sector. -/
example {θ : Θ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {E L : Z →L[ℝ] Θ} {P : S →L[ℂ] S}
    (hP : IsParity θ P) : ∃ W : S ≃ₗᵢ[ℂ] S, (∀ s, W s = P s) ∧
      IsSector θ E (fun _ => 0) L P (LinearMap.eqLocus (Lp.transport volume
        (LinearIsometryEquiv.neg ℝ (E := Z)).toContinuousLinearEquiv W).toLinearEquiv.toLinearMap
          LinearMap.id) :=
  ⟨involution P hP.symm hP.sq, fun _ => rfl, isSector_fixed (T := LinearIsometryEquiv.neg ℝ) hθ
    continuous_const (fun v s => (hP.anti v s).trans (by simp; rfl)) (fun z => by simp)
      (fun z => by simp) (fun z => by simp) fun _ => rfl⟩

/-- **The index on a point.** All states are zero vectors, and the index is the number of the even
ones minus the number of the odd ones. -/
example [Subsingleton Z] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {E L : Z →L[ℝ] Θ}
    {P : S →L[ℂ] S} (hP : IsParity θ P) (h m : ℝ) [FiniteDimensional ℂ (States Z S)] :
    ∃ n n' : ℕ, numEven P ⊤ (massD θ E (fun _ : Z => 0) L h m) 1 = n ∧
      numOdd P ⊤ (massD θ E (fun _ : Z => 0) L h m) 1 = n' ∧
        sectorIndex P ⊤ (massD θ E (fun _ : Z => 0) L h m) = n - n' :=
  sectorIndex_eq_sub hθ continuous_const hP (isSector_top _)
    (compactOn_mono (M := ⊤) (LinearPMap.hasCompactEmbedding_of_finiteDimensional _) le_rfl
      isClosed_univ) one_pos

end examples

end CliffordModel
