/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.PoincareDuality

/-!
# Closed forms with support in a compact set, modulo exact forms, with bounds

The closed forms in `L²` with support in a compact set `L` are, up to derivatives of forms with
compact support, combinations of finitely many of them; the coefficients and the primitive are
bounded by the norm of the form. This holds also inside a subspace of forms, for example for the
forms that are equivariant under a group.

## Main statements

* `Submodule.exists_coordinates_of_finiteDimensional_quotient`: coordinates modulo a closed subspace
  of finite codimension.
* `LpForm.exists_sum_add_extDeriv_of_isCompact`: the theorem for forms.
-/

open Set Filter MeasureTheory Module Bundle LpForm
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- **Coordinates modulo a closed subspace of finite codimension.** There are finitely many vectors
`x i` and continuous linear functionals `a i` such that `v - ∑ i, a i v • x i` is in `P` for all
`v`. -/
theorem Submodule.exists_coordinates_of_finiteDimensional_quotient {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {P : Submodule 𝕜 V} (hP : IsClosed (P : Set V))
    [FiniteDimensional 𝕜 (V ⧸ P)] :
    ∃ (m : ℕ) (x : Fin m → V) (a : Fin m → V →L[𝕜] 𝕜), ∀ v, v - ∑ i, a i v • x i ∈ P := by
  have : IsClosed (P : Set V) := hP
  let b := finBasis 𝕜 (V ⧸ P)
  choose x hx using fun i => P.mkQ_surjective (b i)
  refine ⟨_, x, fun i => (LinearMap.toContinuousLinearMap (b.coord i)).comp P.mkQL, fun v => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, hx]
  exact (b.sum_repr (P.mkQ v)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {l : ℕ}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LpForm

omit [FiniteDimensional 𝕜 F] in
/-- The forms with support in `L` that have a primitive with compact support, by the star
operator. -/
private theorem hodgeStar_mem_iff (ho : IsOrientationOn I o univ) {k : ℕ}
    (h : k + (l + 1) = finrank ℝ E) {L : Set M} (hL : IsCompact L)
    {z : LpForm I F (l + 1) 2 (riemannianVolume I M)}
    (hz : z ∈ supportedIn I F (l + 1) 2 (riemannianVolume I M) L 𝕜) :
    hodgeStar 𝕜 ho (by simp) h z ∈ compactCoexact I F k (riemannianVolume I M) univ 𝕜 ↔
      ∃ v : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F, MHasWeakExtDeriv I univ v z ∧
        LocMemLpFormOn I v 2 (riemannianVolume I M) univ ∧ ∃ K, IsCompact K ∧ K ⊆ univ ∧
          ∀ᵐ x ∂riemannianVolume I M, x ∉ K → v x = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h' : l + 1 + k = finrank ℝ E := by omega
  have hs : (-1 : ℝ) ^ ((l + 1) * k) * (-1) ^ ((l + 1) * k) = 1 := by
    rw [← mul_pow]
    simp
  have h1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ univ →
      formStar o h' (hodgeStar 𝕜 ho (by simp) h z) x = (-1 : ℝ) ^ ((l + 1) * k) • z x :=
    (coeFn_hodgeStar (𝕜 := 𝕜) ho (by simp) h z).mono fun x hx _ => by
      rw [formStar, hx]
      exact formStar_formStar h h' x
  rw [mem_compactCoexact_iff_formStar ho h', hodgeStar_mem_compactlySupportedIn_iff ho h,
    and_iff_right ⟨L, hL, subset_univ L, hz⟩]
  constructor
  · rintro ⟨v, h2, h3, K, hK, hKO, h4⟩
    refine ⟨fun x => (-1 : ℝ) ^ ((l + 1) * k) • v x, (h2.const_smul _).congr_ae hμ subset_rfl
      (.of_forall fun _ _ => rfl) (h1.mono fun x hx hxO => ?_), h3.const_smul _, K, hK, hKO,
        h4.mono fun x hx hxK => ?_⟩
    · rw [hx hxO, smul_smul, hs, one_smul]
    · exact (congrArg _ (hx hxK)).trans (smul_zero _)
  · rintro ⟨v, h2, h3, K, hK, hKO, h4⟩
    exact ⟨fun x => (-1 : ℝ) ^ ((l + 1) * k) • v x, (h2.const_smul _).congr_ae hμ subset_rfl
      (.of_forall fun _ _ => rfl) (h1.mono fun x hx hxO => (hx hxO).symm), h3.const_smul _, K, hK,
        hKO, h4.mono fun x hx hxK => (congrArg _ (hx hxK)).trans (smul_zero _)⟩

/-- **Closed forms with support in a compact set `L`, modulo exact forms, with bounds.** Let `W` be
a subspace of the forms in `L²` of degree `l + 1` on an oriented manifold. There are finitely many
closed forms `x i` in `W` with support in `L`, a compact set `L'` and a number `C` such that every
closed form `ψ` in `W` with support in `L` is `∑ i, c i • x i + dη`, where `η` has support in `L'`,
`‖c i‖ ≤ C ‖ψ‖` and `‖η‖ ≤ C ‖ψ‖`. The orientation does not occur in the conclusion; the proof
uses the star operator. -/
theorem exists_sum_add_extDeriv_of_isCompact (ho : IsOrientationOn I o univ)
    (h : l + 1 ≤ finrank ℝ E) {L : Set M} (hL : IsCompact L)
    (W : Submodule 𝕜 (LpForm I F (l + 1) 2 (riemannianVolume I M))) :
    ∃ (m : ℕ) (x : Fin m → LpForm I F (l + 1) 2 (riemannianVolume I M)) (L' : Set M) (C : ℝ),
      (∀ i, x i ∈ W ∧ x i ∈ supportedIn I F (l + 1) 2 (riemannianVolume I M) L 𝕜 ∧
        MHasWeakExtDeriv I univ (x i) fun _ => 0) ∧ IsCompact L' ∧ 0 ≤ C ∧
      ∀ ψ ∈ W, ψ ∈ supportedIn I F (l + 1) 2 (riemannianVolume I M) L 𝕜 →
        MHasWeakExtDeriv I univ ψ (fun _ => 0) →
        ∃ c : Fin m → 𝕜, (∀ i, ‖c i‖ ≤ C * ‖ψ‖) ∧
          ∃ η ∈ supportedIn I F l 2 (riemannianVolume I M) L' 𝕜,
            (η, ψ - ∑ i, c i • x i) ∈ (extDeriv I F l 2 (riemannianVolume I M) univ 𝕜).graph ∧
              ‖η‖ ≤ C * ‖ψ‖ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have hk : k + (l + 1) = finrank ℝ E := by omega
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  let S := hodgeStar 𝕜 ho (p := 2) (μ := riemannianVolume I M) (F := F) (by simp) hk
  -- the closed forms in `W` with support in `L`, and their images under the star operator
  let Z : Submodule 𝕜 (LpForm I F (l + 1) 2 (riemannianVolume I M)) :=
    W ⊓ supportedIn I F (l + 1) 2 (riemannianVolume I M) L 𝕜 ⊓
      (extDeriv I F (l + 1) 2 (riemannianVolume I M) univ 𝕜).ker
  let Z₀ : Submodule 𝕜 (LpForm I F k 2 (riemannianVolume I M)) :=
    compactCoclosed I F (riemannianVolume I M) univ 𝕜 k ⊓
      supportedIn I F k 2 (riemannianVolume I M) L 𝕜
  have hS (z : LpForm I F (l + 1) 2 (riemannianVolume I M)) (hz : z ∈ Z) : S z ∈ Z₀ := by
    refine ⟨(hodgeStar_mem_compactCoclosed_iff ho isOpen_univ hk).2
      ⟨⟨L, hL, subset_univ L, hz.1.2⟩, (mem_ker_extDeriv_iff hμ).1 hz.2⟩, ?_⟩
    refine mem_supportedIn_iff.2 ?_
    filter_upwards [coeFn_hodgeStar (𝕜 := 𝕜) ho (by simp) hk z, mem_supportedIn_iff.1 hz.1.2]
      with x h1 h2 hx
    rw [h1, formStar_eq_zero_iff]
    exact h2 hx
  let T : Z →ₗ[𝕜] Z₀ := (S.toLinearEquiv.toLinearMap.domRestrict Z).codRestrict Z₀
    fun z => hS z z.2
  let N : Submodule 𝕜 Z₀ := (compactCoexact I F k (riemannianVolume I M) univ 𝕜).comap Z₀.subtype
  let P : Submodule 𝕜 Z := N.comap T
  have h1 : FiniteDimensional 𝕜 (Z₀ ⧸ N) :=
    finiteDimensional_compactCoclosed_quotient hμ isOpen_univ hL (subset_univ L) k
  have h2 : FiniteDimensional 𝕜 (Z ⧸ P) := by
    refine FiniteDimensional.of_injective (P.mapQ N T le_rfl) (LinearMap.ker_eq_bot.1 ?_)
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    obtain ⟨z, rfl⟩ := P.mkQ_surjective z
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hz
    exact (Submodule.Quotient.mk_eq_zero P).2 hz
  have h3 : IsClosed (P : Set Z) := by
    have h4 := (isClosed_compactCoexact_inf (F := F) (𝕜 := 𝕜) hμ isOpen_univ hL (subset_univ L)
      k).preimage (S.continuous.comp continuous_subtypeVal : Continuous fun z : Z => S z)
    convert h4 using 1
    ext z
    exact ⟨fun h => ⟨h, (hS z z.2).2⟩, fun h => h.1⟩
  obtain ⟨m, x, a, h4⟩ := Submodule.exists_coordinates_of_finiteDimensional_quotient h3
  obtain ⟨L', C, hL', -, -, h5⟩ :=
    exists_extDeriv_primitive_bound (F := F) (𝕜 := 𝕜) ho h hL (subset_univ L)
  have hA : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hB : 0 ≤ ∑ i, ‖a i‖ * ‖x i‖ := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨m, fun i => x i, L', ∑ i, ‖a i‖ + |C| * (1 + ∑ i, ‖a i‖ * ‖x i‖),
    fun i => ⟨(x i).2.1.1, (x i).2.1.2, (mem_ker_extDeriv_iff hμ).1 (x i).2.2⟩, hL',
      by positivity, fun ψ hψ hψL hψ' => ?_⟩
  let z : Z := ⟨ψ, ⟨hψ, hψL⟩, (mem_ker_extDeriv_iff hμ).2 hψ'⟩
  have hz : ‖z‖ = ‖ψ‖ := rfl
  have h6 (i : Fin m) : ‖a i z‖ ≤ ‖a i‖ * ‖ψ‖ := (a i).le_opNorm z
  have h7 : ((z - ∑ i, a i z • x i : Z) : LpForm I F (l + 1) 2 (riemannianVolume I M)) =
      ψ - ∑ i, a i z • (x i : LpForm I F (l + 1) 2 (riemannianVolume I M)) := by
    simp [z]
  have h8 := (hodgeStar_mem_iff (𝕜 := 𝕜) ho hk hL (z - ∑ i, a i z • x i : Z).2.1.2).1 (h4 z)
  rw [h7] at h8
  obtain ⟨η, h9, h10, h11⟩ := h5 _ (h7 ▸ (z - ∑ i, a i z • x i : Z).2.1.2) h8
  refine ⟨fun i => a i z, fun i => (h6 i).trans ?_, η, h9, h10, h11.trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ)
    exact (Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (by positivity))
  · have h12 : ‖ψ - ∑ i, a i z • (x i : LpForm I F (l + 1) 2 (riemannianVolume I M))‖ ≤
        (1 + ∑ i, ‖a i‖ * ‖x i‖) * ‖ψ‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul, one_mul, Finset.sum_mul]
      refine add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _
      rw [norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (h6 i) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left h12 (abs_nonneg C)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (norm_nonneg ψ)

end LpForm
