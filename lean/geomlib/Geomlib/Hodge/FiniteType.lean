/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.HomotopyLp
import Geomlib.Hodge.LossOfDomain
import Geomlib.Hodge.PoincareDuality
import Geomlib.Manifold.Riemannian.Exists

/-!
# Manifolds and domains that can be deformed into a compact subset

**Finite type.** Let `O` be an open subset of a manifold, and let the identity of `O` be homotopic
in `O` to a map `f` with values in a compact subset `K` of `O`. Then the de Rham cohomology of `O`
has finite dimension in every degree, since the identity of the cohomology factors through the
restriction to a relatively compact neighbourhood of `K`, which has finite rank. In these theorems
there is no metric; for the proofs a metric exists by `Bundle.ContMDiffRiemannianMetric.nonempty`.

* `DeRhamCohomologyOn.finiteDimensional_range_restrict`: the restriction to a relatively compact
  open subset has finite rank on the de Rham cohomology.
* `DeRhamCohomologyOn.finiteDimensional_of_smoothHomotopicOn`,
  `DeRhamCohomology.finiteDimensional_of_homotopy`: finite type.
* `DeRhamCohomologyCompact.finiteDimensional_of_smoothHomotopicOn`: the same for compact supports,
  if `O` is oriented.

**Closed range.** Let `O` have compact closure, and let `Φ` be a homotopy near the closure of `O`
which starts at the identity and maps `O` to `O`, through local diffeomorphisms, such that `Φ₁` maps
the closure of `O` to `O`. For example `Φ` is the flow of a vector field that points inwards at the
boundary. The boundary need not be smooth, and the maps `Φ_t` need not be injective.

* `IsLocalDiffeoHomotopyOn.exists_primitive_eLpNorm_le`: the forms in `L²(O)` that are exact on `O`,
  locally in `L²`, have primitives `v` in `L²(O)` with `‖v‖ ≤ C ‖u‖`.
* `IsLocalDiffeoHomotopyOn.isClosed_range_extDeriv`: the exterior derivative on `L²(O)`, without
  boundary conditions, has closed range.
* `IsLocalDiffeoHomotopyOn.exists_eLpNorm_sub_const_le`: **Poincaré's inequality** if `O` is
  connected: `‖f - c‖ ≤ C ‖df‖` in `L²(O)` with a constant `c` that depends on `f`.

For the proof let `u = dw` on `O`. Then `u = dv` near the compact set `Φ₁(closure O)` with a bound
for `v`, and `u = Φ₁^* u - d(P u) = d(Φ₁^* v - P u)` with the homotopy operator `P`. Since `Φ` is
defined near the closure of `O`, the estimates for `P` and for `Φ₁^*` on compact sets hold on `O`.

The hypothesis of the theorems on finite type cannot be omitted: `H¹` of the plane without the
integers has infinite dimension. This and the plane without finitely many points are in
`Geomlib.Hodge.FiniteTypeExamples`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Finite dimension -/

section finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {O U V : Set M}

namespace DeRhamCohomologyOn

private theorem finiteDimensional_range_restrict_of_innerProductSpace {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F] (hU : IsOpen U) (hV : IsOpen V) (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V) : FiniteDimensional 𝕜 (restrict (I := I) (F := F) (n := n) (𝕜 := 𝕜)
      (hU := hU) (hV := hV) (subset_closure.trans hUV)).range := by
  obtain ⟨g⟩ := ContMDiffRiemannianMetric.nonempty I M
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have := g.isContinuousRiemannianBundle
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := FiniteDimensional.completeSpace 𝕜 F
  borelize E M
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  -- the class of a form on `U` modulo the forms that are exact locally in `L²`
  let j : DeRhamCohomologyOn I F n 𝕜 hU →ₗ[𝕜] _ :=
    (Submodule.mapQ _ (LpForm.locExact I F (riemannianVolume I M) 𝕜 hU n)
      (LpForm.locClosed I F n (riemannianVolume I M) 𝕜 hU).subtype le_rfl) ∘ₗ
        (equivLoc F n 𝕜 hμ (subset_univ U) hU).toLinearMap
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun c hc => ?_
    obtain ⟨ω, rfl⟩ := mk_surjective c
    exact mk_eq_zero_iff.2 ((mem_locExact_iff_mem_exactForms hμ (subset_univ U) hU ω.2).1
      ((Submodule.Quotient.mk_eq_zero _).1 hc))
  have h1 := LpForm.finiteDimensional_map_locClosed (F := F) (𝕜 := 𝕜) hμ hU hV hUc hUV n
  have h2 : (restrict (I := I) (F := F) (n := n) (𝕜 := 𝕜) (hU := hU) (hV := hV)
      (subset_closure.trans hUV)).range.map j ≤
        (LpForm.locClosed I F n (riemannianVolume I M) 𝕜 hV).map
          (LpForm.locExact I F (riemannianVolume I M) 𝕜 hU n).mkQ := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨ω, rfl⟩ := mk_surjective c
    exact ⟨ω.1, closedForms_le_locClosed hμ (subset_univ V) hV ω.2, rfl⟩
  have := Submodule.finiteDimensional_of_le h2
  exact (Submodule.equivMapOfInjective j hj _).symm.finiteDimensional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The restriction to a relatively compact open subset has finite rank on the de Rham
cohomology.** For forms locally in `L²` this is `LpForm.finiteDimensional_map_locClosed`. -/
theorem finiteDimensional_range_restrict (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) :
    FiniteDimensional 𝕜 (restrict (I := I) (F := F) (n := n) (𝕜 := 𝕜)
      (hU := hU) (hV := hV) (subset_closure.trans hUV)).range := by
  let L : F ≃L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) := .ofFinrankEq (by simp)
  have h1 := finiteDimensional_range_restrict_of_innerProductSpace (I := I)
    (F := EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) (n := n) (𝕜 := 𝕜) hU hV hUc hUV
  have h2 : (restrict (I := I) (F := F) (n := n) (𝕜 := 𝕜) (hU := hU) (hV := hV)
      (subset_closure.trans hUV)).range ≤
        (restrict (I := I) (F := EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) (n := n) (𝕜 := 𝕜)
          (hU := hU) (hV := hV) (subset_closure.trans hUV)).range.map
            (equivCoeff L).symm.toLinearMap := by
    rintro _ ⟨c, rfl⟩
    refine ⟨_, ⟨equivCoeff L c, rfl⟩, (LinearEquiv.symm_apply_eq _).2 ?_⟩
    exact restrict_mapCoeff _ _ c
  exact Submodule.finiteDimensional_of_le h2

/-- **Finite type.** If the identity of the open set `O` is homotopic in `O` to a map with values in
a compact subset `K` of `O`, then the de Rham cohomology of `O` has finite dimension. -/
theorem finiteDimensional_of_smoothHomotopicOn {f : M → M} {K : Set M}
    (h : SmoothHomotopicOn I I id f O O) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hf : MapsTo f O K) : FiniteDimensional 𝕜 (DeRhamCohomologyOn I F n 𝕜 hO) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨U, hU, hKU, hUO, hUc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  have h1 := finiteDimensional_range_restrict (I := I) (F := F) (n := n) (𝕜 := 𝕜) hU hO hUc hUO
  have := FiniteDimensional.completeSpace 𝕜 F
  -- the identity of the cohomology factors through the restriction to `U`
  have h2 (c : DeRhamCohomologyOn I F n 𝕜 hO) :
      map (hU := hO) h.contMDiffOn_right (hf.mono_right hKU)
        (restrict (hU := hU) (subset_closure.trans hUO) c) = c := by
    have h3 : MapsTo id U O := subset_closure.trans hUO
    rw [restrict_eq_map]
    exact (map_comp contMDiffOn_id h3 h.contMDiffOn_right (hf.mono_right hKU) c).symm.trans
      ((map_eq_of_smoothHomotopicOn h contMDiffOn_id (mapsTo_id O) _ _ c).symm.trans (map_id c))
  exact Module.Finite.of_injective _ ((LinearMap.injective_rangeRestrict_iff _).2
    (Function.LeftInverse.injective h2))

end DeRhamCohomologyOn

/-- **Finite type**, for a manifold: if there is a smooth homotopy `Φ` from the identity of `M` to a
map with values in a compact set, then the de Rham cohomology of `M` has finite dimension. For a
compact manifold `Φ (t, x) = x` is such a homotopy. -/
theorem DeRhamCohomology.finiteDimensional_of_homotopy (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F] {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ)
    (h0 : ∀ x, Φ (0, x) = x) {K : Set M} (hK : IsCompact K) (h1 : ∀ x, Φ (1, x) ∈ K) :
    FiniteDimensional 𝕜 (DeRhamCohomology I M F n 𝕜) :=
  DeRhamCohomologyOn.finiteDimensional_of_smoothHomotopicOn (f := fun x => Φ (1, x))
    ((SmoothHomotopicOn.of_contMDiff hΦ).congr (fun x _ => h0 x) fun _ _ => rfl) isOpen_univ hK
    (subset_univ K) fun x _ => h1 x

/-- **Finite type, for compact supports**: if the identity of an oriented open set `O` is homotopic
in `O` to a map with values in a compact subset of `O`, then the cohomology with compact supports of
`O` has finite dimension. -/
theorem DeRhamCohomologyCompact.finiteDimensional_of_smoothHomotopicOn {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F] {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o O) {f : M → M} {K : Set M} (h : SmoothHomotopicOn I I id f O O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hf : MapsTo f O K) :
    FiniteDimensional 𝕜 (DeRhamCohomologyCompact I F n 𝕜 O) := by
  obtain hn | hn := le_or_gt n (finrank ℝ E)
  · obtain ⟨g⟩ := ContMDiffRiemannianMetric.nonempty I M
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    have := g.isContinuousRiemannianBundle
    have := I.secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact H M
    have := FiniteDimensional.completeSpace 𝕜 F
    borelize E M
    exact (DeRhamCohomologyOn.finiteDimensional_iff_compact ho (Nat.sub_add_cancel hn)).1
      (DeRhamCohomologyOn.finiteDimensional_of_smoothHomotopicOn h ho.isOpen hK hKO hf)
  · have : Subsingleton (DeRhamCohomologyCompact I F n 𝕜 O) := by
      refine subsingleton_of_forall_eq 0 fun c => ?_
      obtain ⟨ω, rfl⟩ := DeRhamCohomologyCompact.mk_surjective c
      rw [show ω = 0 from Subtype.ext (funext fun x =>
        ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := E) hn _), map_zero]
    infer_instance

end finite

/-! ### Closed range -/

section range

/-- If every value `T w` has a preimage with norm at most `C ‖T w‖`, then the range of the closed
operator `T` is closed. -/
private theorem LinearPMap.isClosed_range_of_exists_norm_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [CompleteSpace Y] {T : X →ₗ.[𝕜] Y} (hT : T.IsClosed) {C : ℝ}
    (hC : ∀ w : T.domain, ∃ v : T.domain, T v = T w ∧ ‖(v : X)‖ ≤ C * ‖T w‖) :
    _root_.IsClosed (Set.range T) := by
  refine (LinearPMap.isClosed_range_iff_exists_gap hT).2
    ⟨(|C| + 1)⁻¹, by positivity, fun w hw => ?_⟩
  obtain ⟨v, h1, h2⟩ := hC w
  have h3 : ((w - v : T.domain) : X) ∈ T.ker :=
    LinearPMap.mem_ker_iff.2 ⟨w - v, rfl, by rw [map_sub, h1, sub_self]⟩
  have h4 : ‖(w : X)‖ ≤ ‖(v : X)‖ := by
    have h5 : inner 𝕜 (w : X) (w : X) = inner 𝕜 (w : X) (v : X) := by
      have h6 := inner_eq_zero_symm.1 (hw _ h3)
      rwa [Submodule.coe_sub, inner_sub_right, sub_eq_zero] at h6
    have h7 : ‖(w : X)‖ * ‖(w : X)‖ ≤ ‖(w : X)‖ * ‖(v : X)‖ := by
      rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜), h5]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    obtain h8 | h8 := (norm_nonneg (w : X)).eq_or_lt
    · exact h8.symm.trans_le (norm_nonneg _)
    · exact le_of_mul_le_mul_left h7 h8
  rw [inv_mul_le_iff₀ (by positivity)]
  refine h4.trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  linarith [le_abs_self C]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {μ : Measure M} {O U : Set M} {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {Φ : ℝ × M → M}

/-- **Primitives in `L²(O)` with a bound**. Let `O` be an open set with compact closure, and let `Φ`
be a homotopy of the inclusion of `O` through local diffeomorphisms near the closure of `O`, with
`Φ_t(O) ⊆ O`, such that `Φ₁` maps the closure of `O` to `O`. Then there is a constant `C`, such that
every form in `L²(O)` which is exact on `O`, locally in `L²`, has a primitive `v` in `L²(O)` with
`‖v‖ ≤ C ‖u‖`. -/
theorem IsLocalDiffeoHomotopyOn.exists_primitive_eLpNorm_le (hμ : IsLocallyHaarOn I univ μ)
    (hΦ : IsLocalDiffeoHomotopyOn I I Φ U univ) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOU : closure O ⊆ U) (h0 : ∀ x ∈ O, Φ (0, x) = x) (hΦO : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ O) O)
    (h1 : ∀ x ∈ closure O, Φ (1, x) ∈ O) (n : ℕ) : ∃ C : ℝ≥0,
      ∀ u ∈ LpForm.locExact I F μ 𝕜 hO (n + 1), MemLpForm I u 2 (μ.restrict O) →
        ∃ v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, MemLpForm I v 2 (μ.restrict O) ∧
          MHasWeakExtDeriv I O v u ∧ eLpNorm (fun x => formNorm (v x)) 2 (μ.restrict O) ≤
            C * eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict O) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hU := hΦ.isOpen_source
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hf : ContMDiffOn I I 1 (fun x => Φ (1, x)) U := (hΦ.contMDiffOn_slice h01).of_le one_le_two
  -- the exact forms have primitives near the image of the closure of `O`
  obtain ⟨K, hK, h2, hKO⟩ := exists_compact_between
    (hOc.image_of_continuousOn (hf.continuousOn.mono hOU)) hO (image_subset_iff.2 h1)
  obtain ⟨K', C₁, hK', -, hK'O, H₁⟩ :=
    LpForm.exists_primitive_norm_le (F := F) (𝕜 := 𝕜) hμ hO hK hKO n
  let U' := U ∩ (fun x => Φ (1, x)) ⁻¹' interior K
  have hU' : IsOpen U' := hf.continuousOn.isOpen_inter_preimage hU isOpen_interior
  have hOU' : closure O ⊆ U' := fun x hx => ⟨hOU hx, h2 (mem_image_of_mem _ hx)⟩
  obtain ⟨L₂, -, hL₂, C₂, H₂⟩ := hμ.exists_eLpNorm_mpullbackForm_le (F := F) (p := 2)
    isOpen_interior (subset_univ (interior K)) hμ hU' (subset_univ _) (hf.mono inter_subset_left)
    (fun x hx => hx.2) (fun x hx => hΦ.bijective 1 h01 x hx.1) one_le_two n hOc hOU'
  obtain ⟨L₃, -, hL₃, C₃, H₃⟩ := hμ.exists_eLpNorm_homotopyOperator_le (F := F) (p := 2)
    subset_rfl hμ (subset_univ U) hΦ one_le_two ENNReal.ofNat_ne_top n hOc hOU
  refine ⟨C₂ * C₁.toNNReal + C₃, fun u hu hu2 => ?_⟩
  obtain ⟨v, -, hv, hvC⟩ := H₁ u hu
  obtain ⟨-, _, -, huc⟩ := LpForm.mem_locExact_succ_iff.1 hu
  -- the form `u`, extended by zero
  classical
  let w (x : M) : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F := if x ∈ O then u x else 0
  have hwu (x : M) (hx : x ∈ O) : u x = w x := (ite_eq_left hx).symm
  have hw : MemLpForm I w 2 μ := by
    rw [← Measure.restrict_add_restrict_compl (μ := μ) hO.measurableSet]
    refine (hu2.congr_ae ?_).add_measure (MemLpForm.zero.congr_ae ?_)
    · exact (ae_restrict_mem hO.measurableSet).mono hwu
    · exact (ae_restrict_mem hO.measurableSet.compl).mono fun x hx => (ite_eq_right hx).symm
  have hwn : eLpNorm (fun x => formNorm (w x)) 2 μ =
      eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict O) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hO.measurableSet.nullMeasurableSet]
    refine congrArg (eLpNorm · 2 μ) (funext fun x => ?_)
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx, hwu x hx]
    · rw [indicator_of_notMem hx, show w x = 0 from ite_eq_right hx, formNorm_zero]
  -- `d (Φ₁^* v) = Φ₁^* u` and `d (P u) = Φ₁^* u - u`
  have hΦ' : IsLocalDiffeoHomotopyOn I I Φ O O :=
    { isOpen_source := hO
      isOpen_target := hO
      exists_contMDiffOn := (hΦ.mono hO (subset_closure.trans hOU) isOpen_univ
        subset_rfl).exists_contMDiffOn
      mapsTo := hΦO
      bijective := fun t ht x hx => hΦ.bijective t ht x (hOU (subset_closure hx)) }
  have h3 := (hv.pullback hU' (hf.mono inter_subset_left) (fun x hx => hx.2)
    (fun x hx => hΦ.bijective 1 h01 x hx.1)).mono (subset_closure.trans hOU') hO
  have h4 := (huc.weak_dd.congr hwu fun _ _ => rfl).homotopyOperator hμ (subset_univ O) hΦ'
  have h5 (x : M) (hx : x ∈ O) : mpullbackForm I I (fun x => Φ (1, x)) u x -
      (mpullbackForm I I (fun x => Φ (1, x)) w x - mpullbackForm I I (fun x => Φ (0, x)) w x -
        homotopyOperator I I Φ (fun _ => 0) x) = u x := by
    have h6 : mpullbackForm I I (fun x => Φ (1, x)) w x =
        mpullbackForm I I (fun x => Φ (1, x)) u x := by
      ext a
      exact DFunLike.congr_fun (hwu _ (h1 x (subset_closure hx))).symm _
    have h7 : mpullbackForm I I (fun x => Φ (0, x)) w x = u x := by
      rw [mpullbackForm_congr (f' := id) ((hO.eventually_mem hx).mono h0), mpullbackForm_id,
        hwu x hx]
    rw [h6, h7, homotopyOperator_zero, sub_zero, sub_sub_cancel]
  obtain ⟨h6, h7⟩ := H₂ v (v.memLpForm.aestronglyMeasurable.restrict L₂)
  obtain ⟨h8, h9⟩ := H₃ w (hw.aestronglyMeasurable.restrict L₃)
  have hle : μ.restrict O ≤ μ.restrict (closure O) := Measure.restrict_mono subset_closure le_rfl
  have hvn : eLpNorm (fun x => formNorm (v x)) 2 μ ≤
      C₁.toNNReal * eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict O) := by
    have h10 := eLpNorm_mono_measure (p := 2) (fun x => formNorm (u x))
      (Measure.restrict_mono hK'O (le_refl μ))
    rw [← ENNReal.ofReal_toReal v.memLpForm.memLp_formNorm.eLpNorm_ne_top, ← LpForm.norm_def]
    refine (ENNReal.ofReal_le_ofReal hvC).trans ?_
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    exact mul_le_mul_right (ENNReal.ofReal_toReal_le.trans h10) _
  have hm := (h6.mono_measure hle).sub (h8.mono_measure hle)
  have hn : eLpNorm (fun x => formNorm (mpullbackForm I I (fun x => Φ (1, x)) v x -
      homotopyOperator I I Φ w x)) 2 (μ.restrict O) ≤
        ↑(C₂ * C₁.toNNReal + C₃) * eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict O) := by
    refine (eLpNorm_mono_real (hm.formNorm ℝ) fun x => (Real.norm_of_nonneg
      (formNorm_nonneg _)).trans_le (formNorm_sub_le _ _)).trans
        ((eLpNorm_add_le one_le_two).trans ?_)
    rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]
    refine add_le_add ((eLpNorm_mono_measure _ hle).trans (h7.trans (mul_le_mul_right ?_ _)))
      ((eLpNorm_mono_measure _ hle).trans (h9.trans (mul_le_mul_right ?_ _)))
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hvn
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq hwn
  exact ⟨_, ⟨hm, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hn.trans_lt (ENNReal.mul_lt_top
    ENNReal.coe_lt_top hu2.memLp_formNorm.eLpNorm_lt_top))⟩,
      (h3.sub h4).congr (fun _ _ => rfl) h5, hn⟩

/-- **Closed range on domains.** Under the hypotheses of the last theorem the exterior derivative on
`L²(O)`, with no condition at the boundary, has closed range. -/
theorem IsLocalDiffeoHomotopyOn.isClosed_range_extDeriv (hμ : IsLocallyHaarOn I univ μ)
    (hΦ : IsLocalDiffeoHomotopyOn I I Φ U univ) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOU : closure O ⊆ U) (h0 : ∀ x ∈ O, Φ (0, x) = x) (hΦO : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ O) O)
    (h1 : ∀ x ∈ closure O, Φ (1, x) ∈ O) (n : ℕ) :
    _root_.IsClosed (Set.range (LpForm.extDeriv I F n 2 (μ.restrict O) O 𝕜)) := by
  have hμ' := hμ.restrict hO (subset_univ O)
  obtain ⟨C, hC⟩ := hΦ.exists_primitive_eLpNorm_le (F := F) (𝕜 := 𝕜) hμ hO hOc hOU h0 hΦO h1 n
  refine LinearPMap.isClosed_range_of_exists_norm_le (C := C) (LpForm.isClosed_extDeriv hμ')
    fun w => ?_
  set u := LpForm.extDeriv I F n 2 (μ.restrict O) O 𝕜 w with hu
  have h2 : u.rep ∈ LpForm.locExact I F μ 𝕜 hO (n + 1) :=
    LpForm.mem_locExact_succ_iff.2 ⟨locMemLpFormOn_restrict_iff.1 (u.memLpForm.locMemLpFormOn O), _,
      locMemLpFormOn_restrict_iff.1 (w.1.memLpForm.locMemLpFormOn O),
      LpForm.mhasWeakExtDeriv_extDeriv hμ' w⟩
  obtain ⟨v, hv, h3, h4⟩ := hC _ h2 u.memLpForm
  have h5 : (hv.toLp, u) ∈ (LpForm.extDeriv I F n 2 (μ.restrict O) O 𝕜).graph :=
    (LpForm.mem_graph_extDeriv_iff hμ').2 (h3.congr_ae hμ' subset_rfl
      ((LpForm.coeFn_toLp hv).mono fun x hx _ => hx.symm) (.of_forall fun _ _ => rfl))
  obtain ⟨v', h6, h7⟩ := LinearPMap.mem_graph_iff _ |>.1 h5
  refine ⟨v', h7, ?_⟩
  rw [h6, LpForm.norm_toLp, LpForm.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    u.memLpForm.memLp_formNorm.eLpNorm_ne_top) h4

omit [CompleteSpace F] in
/-- **Poincaré's inequality** on a connected open set `O` that can be pushed inwards: let `f` be a
function that is locally in `L²` on `O`, with a weak derivative `η` in `L²(O)`. Then there is a
constant `c` with `‖f - c‖ ≤ C ‖η‖` in `L²(O)`, where `C` does not depend on `f`. The boundary of
`O` need not be smooth. The homotopy `Φ` is as in the theorem on primitives. -/
theorem IsLocalDiffeoHomotopyOn.exists_eLpNorm_sub_const_le [FiniteDimensional ℝ F]
    (hμ : IsLocallyHaarOn I univ μ) (hΦ : IsLocalDiffeoHomotopyOn I I Φ U univ) (hO : IsOpen O)
    (hc : IsPreconnected O) (hOc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    (h0 : ∀ x ∈ O, Φ (0, x) = x) (hΦO : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ O) O)
    (h1 : ∀ x ∈ closure O, Φ (1, x) ∈ O) : ∃ C : ℝ≥0,
      ∀ (f : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F)
        (η : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F), LocMemLpFormOn I f 2 μ O →
        MHasWeakExtDeriv I O f η → MemLpForm I η 2 (μ.restrict O) →
        ∃ c : F, eLpNorm (fun x => formNorm (f x - mzeroForm I (fun _ => c) x)) 2 (μ.restrict O) ≤
          C * eLpNorm (fun x => formNorm (η x)) 2 (μ.restrict O) := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨C, hC⟩ := hΦ.exists_primitive_eLpNorm_le (F := F) (𝕜 := ℝ) hμ hO hOc hOU h0 hΦO h1 0
  refine ⟨C, fun f η hf h hη => ?_⟩
  -- the primitive `v` with a bound and `f` have the same derivative
  obtain ⟨v, -, hdv, hvC⟩ := hC η
    ⟨fun K hK _ => hη.mono_measure (Measure.restrict_mono_set μ hK), f, hf, h⟩ hη
  obtain ⟨c, hc'⟩ := ((h.sub hdv).congr (fun _ _ => rfl) fun x _ =>
    sub_self (η x)).exists_ae_eq_const hμ (subset_univ O) hc
  refine ⟨c, le_trans (eLpNorm_congr_ae ?_).le hvC⟩
  refine (ae_restrict_iff' hO.measurableSet).2 (hc'.mono fun x hx hxO => congrArg formNorm ?_)
  rw [← hx hxO]
  exact sub_sub_cancel (f x) (v x)

end range
