/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamCoefficients
import Geomlib.Hodge.DeRhamHodge
import Geomlib.Hodge.Homotopy
import Geomlib.Hodge.MiddleDegree

/-!
# Vanishing of harmonic forms, and hyperkähler metrics

Let `M` be a manifold for which the map `H_c^m(M) ⟶ H^m(M)` from the cohomology with compact
supports is zero. Then a closed form of degree `m` that is exact outside a compact set is exact.
For an oriented Riemannian manifold this gives a vanishing theorem for harmonic forms in `L²`.

A hyperkähler metric is given here by three closed 2-forms whose endomorphisms of the tangent spaces
satisfy the relations of the quaternions.

## Main definitions

* `IsHyperkahler ω₁ ω₂ ω₃`: the metric of `M` and the three forms are a hyperkähler structure.
* `CompactCohomologyMapsToZero I M`: the map `H_c^n(M) ⟶ H^n(M)` is zero in all degrees.

## Main results

* `IsHyperkahler.formNorm_sq`: the forms of a hyperkähler structure have the constant norm
  `|ω_i|² = dim M / 2`.
* `DeRhamCohomologyCompact.toDeRhamCohomologyOn_eq_zero`: if `H_c^m ⟶ H^m` is zero for real
  coefficients, then it is zero for all coefficients of finite dimension.
* `compactCohomologyMapsToZero_vectorSpace_prod`: the map `H_c^n ⟶ H^n` is zero for a product with a
  vector space `V ≠ 0`.
* `LpForm.mem_locExact_of_mem_locExact_compl`: a closed form that is exact outside a compact set is
  exact.
* `LpForm.eq_zero_of_toDeRhamCohomologyOn_eq_zero`: the vanishing theorem.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ManifoldOrientation Nat

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Hyperkähler metrics -/

section Hyperkahler

section Linear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An endomorphism `J` with `J² = -1` such that `⟪J u, v⟫` is alternating is an isometry. -/
private theorem norm_map_of_alternating {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {J : V →ₗ[ℝ] V}
    (h : ∀ u v, ω ![u, v] = inner ℝ (J u) v) (hJ : J ∘ₗ J = -LinearMap.id) (u : V) :
    ‖J u‖ = ‖u‖ := by
  have h1 : ω ![u, J u] = -ω ![J u, u] := by
    have h2 := ω.toAlternatingMap.map_swap ![u, J u] (i := 0) (j := 1) (by decide)
    have h3 : ![u, J u] ∘ Equiv.swap (0 : Fin 2) 1 = ![J u, u] := by
      funext i
      fin_cases i <;> rfl
    rw [h3] at h2
    exact (neg_eq_iff_eq_neg.2 h2).symm
  have h4 : J (J u) = -u := LinearMap.congr_fun hJ u
  rw [h, h, h4, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The norm of the 2-form `⟪J u, v⟫`, where `J² = -1`. -/
private theorem formNorm_sq_of_alternating [FiniteDimensional ℝ V] {ω : V [⋀^Fin 2]→L[ℝ] ℝ}
    {J : V →ₗ[ℝ] V} (h : ∀ u v, ω ![u, v] = inner ℝ (J u) v) (hJ : J ∘ₗ J = -LinearMap.id) :
    formNorm ω ^ 2 = finrank ℝ V / 2 := by
  let b := stdOrthonormalBasis ℝ V
  have h1 (i : Fin 2 → Fin (finrank ℝ V)) : b ∘ i = ![b (i 0), b (i 1)] := by
    funext j
    fin_cases j <;> rfl
  have h2 (i : Fin (finrank ℝ V)) : ∑ j, ‖inner ℝ (J (b i)) (b j)‖ ^ 2 = 1 := by
    rw [b.sum_sq_norm_inner_left, norm_map_of_alternating h hJ, b.norm_eq_one, one_pow]
  rw [formNorm_sq_eq ℝ b, ← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
  simp only [h1, h, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  simp
  ring

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- **Hyperkähler metrics**: the metric of `M` and three closed 2-forms such that the endomorphisms
`J₁, J₂, J₃` with `ω_i(u, v) = ⟪J_i u, v⟫` satisfy the relations of the quaternions. -/
structure IsHyperkahler (ω₁ ω₂ ω₃ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  contMDiff : ContMDiffFormOn I ∞ ω₁ univ ∧ ContMDiffFormOn I ∞ ω₂ univ ∧
    ContMDiffFormOn I ∞ ω₃ univ
  closed : mextDeriv I ω₁ = 0 ∧ mextDeriv I ω₂ = 0 ∧ mextDeriv I ω₃ = 0
  quaternions (x : M) : ∃ J₁ J₂ J₃ : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
    (∀ u v, ω₁ x ![u, v] = inner ℝ (J₁ u) v ∧ ω₂ x ![u, v] = inner ℝ (J₂ u) v ∧
      ω₃ x ![u, v] = inner ℝ (J₃ u) v) ∧
    J₁ ∘ₗ J₁ = -LinearMap.id ∧ J₂ ∘ₗ J₂ = -LinearMap.id ∧ J₃ ∘ₗ J₃ = -LinearMap.id ∧
      J₁ ∘ₗ J₂ = J₃ ∧ J₂ ∘ₗ J₁ = -J₃

namespace IsHyperkahler

variable {ω₁ ω₂ ω₃ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The three forms may be permuted cyclically. -/
theorem rotate (h : IsHyperkahler ω₁ ω₂ ω₃) : IsHyperkahler ω₂ ω₃ ω₁ where
  contMDiff := ⟨h.contMDiff.2.1, h.contMDiff.2.2, h.contMDiff.1⟩
  closed := ⟨h.closed.2.1, h.closed.2.2, h.closed.1⟩
  quaternions x := by
    obtain ⟨J₁, J₂, J₃, h0, h1, h2, h3, h4, h5⟩ := h.quaternions x
    refine ⟨J₂, J₃, J₁, fun u v => ⟨(h0 u v).2.1, (h0 u v).2.2, (h0 u v).1⟩, h2, h3, h1, ?_, ?_⟩
    · rw [← h4, ← LinearMap.comp_assoc, h5, ← h4, LinearMap.neg_comp, LinearMap.comp_assoc, h2]
      ext
      simp
    · rw [← h4, LinearMap.comp_assoc, h2]
      ext
      simp

/-- **The forms of a hyperkähler structure have constant norm**: `|ω_i|² = dim M / 2`. -/
theorem formNorm_sq [FiniteDimensional ℝ E] (h : IsHyperkahler ω₁ ω₂ ω₃) (x : M) :
    formNorm (ω₁ x) ^ 2 = finrank ℝ E / 2 ∧ formNorm (ω₂ x) ^ 2 = finrank ℝ E / 2 ∧
      formNorm (ω₃ x) ^ 2 = finrank ℝ E / 2 := by
  have key {α β γ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (h : IsHyperkahler α β γ) :
      formNorm (α x) ^ 2 = finrank ℝ E / 2 :=
    let ⟨_, _, _, h0, h1, _⟩ := h.quaternions x
    formNorm_sq_of_alternating (fun u v => (h0 u v).1) h1
  exact ⟨key h, key h.rotate, key h.rotate.rotate⟩

end IsHyperkahler

end Hyperkahler

/-! ### Cohomology with compact supports -/

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

variable (I M) in
/-- **The cohomology with compact supports maps to zero** in the cohomology of `M`, in all
degrees. -/
def CompactCohomologyMapsToZero : Prop :=
  ∀ n, (DeRhamCohomologyCompact.toDeRhamCohomologyOn isOpen_univ :
    DeRhamCohomologyCompact I ℝ n ℝ (univ : Set M) →ₗ[ℝ] DeRhamCohomology I M ℝ n ℝ) = 0

/-- **Coefficients**: if the map from the cohomology with compact supports to the cohomology is zero
for real coefficients, then it is zero for coefficients in every space of finite dimension. -/
theorem DeRhamCohomologyCompact.toDeRhamCohomologyOn_eq_zero {O : Set M} {hO : IsOpen O} {m : ℕ}
    (h : (toDeRhamCohomologyOn hO : DeRhamCohomologyCompact I ℝ m ℝ O →ₗ[ℝ] _) = 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    (toDeRhamCohomologyOn hO : DeRhamCohomologyCompact I F m 𝕜 O →ₗ[𝕜] _) = 0 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨ω, rfl⟩ := mk_surjective c
  refine DeRhamCohomologyOn.mk_eq_zero_iff.2 ?_
  -- the scalars do not matter for exactness
  suffices h1 : ω.1 ∈ exactForms I F ℝ hO m by
    cases m with
    | zero => exact h1
    | succ m => exact h1
  let b := Module.finBasis ℝ F
  let T (i) : F →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let S (i) : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  -- the components of `ω` have compact support
  have h2 (i) : (fun x => (T i).compContinuousAlternatingMap (ω.1 x)) ∈
      compactClosedForms I ℝ m ℝ O := by
    have hs : formSupport (fun x => (T i).compContinuousAlternatingMap (ω.1 x)) ⊆
        formSupport ω.1 := closure_mono fun x hx hx0 => hx <|
      (congrArg (T i).compContinuousAlternatingMap hx0).trans
        (ContinuousAlternatingMap.ext fun _ => map_zero (T i))
    refine ⟨⟨ω.2.1.contMDiffFormOn.clm_comp (T i), ω.2.1.hasCompactFormSupport.of_isClosed_subset
      isClosed_closure hs,
      hs.trans ω.2.1.formSupport_subset⟩, funext fun x => ?_⟩
    rw [mextDeriv_clm_comp (ω.2.1.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp)
      trivial), ω.2.2]
    exact ContinuousAlternatingMap.ext fun _ => map_zero (T i)
  have h3 (i) : (fun x => (T i).compContinuousAlternatingMap (ω.1 x)) ∈ exactForms I ℝ ℝ hO m :=
    DeRhamCohomologyOn.mk_eq_zero_iff.1 (LinearMap.congr_fun h (mk ⟨_, h2 i⟩))
  have h4 : ω.1 = ∑ i, fun x => (S i).compContinuousAlternatingMap
      ((T i).compContinuousAlternatingMap (ω.1 x)) := by
    funext x
    rw [Finset.sum_apply]
    ext v
    rw [sum_apply]
    exact (b.sum_repr (ω.1 x v)).symm
  rw [h4]
  exact Submodule.sum_mem _ fun i _ => clm_comp_mem_exactForms (S i) (h3 i)

/-- On a compact manifold that is not empty the map is not zero: the constant function `1` has
compact support. -/
theorem not_compactCohomologyMapsToZero [CompactSpace M] [Nonempty M] :
    ¬CompactCohomologyMapsToZero I M := by
  intro h
  let u : M → ℝ := fun _ => 1
  have h1 := mzeroForm_mem_closedForms (I := I) (𝕜 := ℝ) (hO := isOpen_univ)
    (u := u) fun _ _ => .of_forall fun _ => rfl
  have h2 : mzeroForm I u ∈ compactClosedForms I ℝ 0 ℝ (univ : Set M) :=
    ⟨⟨h1.1, isClosed_closure.isCompact, subset_univ _⟩, funext fun x => h1.2 x trivial⟩
  have h3 := DeRhamCohomologyOn.mk_zero_eq_zero_iff.1
    (LinearMap.congr_fun (h 0) (DeRhamCohomologyCompact.mk ⟨_, h2⟩))
  obtain ⟨x⟩ := ‹Nonempty M›
  exact one_ne_zero (DFunLike.congr_fun (h3 x trivial) 0)

/-- **The product with a vector space**: for a vector space `V ≠ 0` the cohomology with compact
supports of `V × M` maps to zero in the cohomology. The manifold `M` need not be compact. -/
theorem compactCohomologyMapsToZero_vectorSpace_prod (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] :
    CompactCohomologyMapsToZero (𝓘(ℝ, V).prod I) (V × M) := by
  refine fun n => LinearMap.ext fun c => ?_
  obtain ⟨ω, rfl⟩ := DeRhamCohomologyCompact.mk_surjective c
  have := NormedSpace.noncompactSpace ℝ V
  -- `ω` is zero on `{v} × M`
  have hK : IsCompact (formSupport ω.1) := ω.2.1.hasCompactFormSupport
  obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem _).1 (hK.image continuous_fst).ne_univ
  have h1 (y : M) : ω.1 (v, y) = 0 := by
    by_contra h2
    exact hv ⟨(v, y), subset_closure h2, rfl⟩
  -- the identity is homotopic to the projection to `{v} × M`
  have hj : ContMDiff I (𝓘(ℝ, V).prod I) ∞ fun y : M => (v, y) :=
    contMDiff_const.prodMk contMDiff_id
  have h2 := (SmoothHomotopicOn.of_contMDiff (I := 𝓘(ℝ, V).prod I) (J := 𝓘(ℝ, V).prod I)
    (Φ := fun p : ℝ × V × M => (v + p.1 • (p.2.1 - v), p.2.2))
    ((contMDiff_const.add (contMDiff_fst.smul
      ((contMDiff_fst.comp contMDiff_snd).sub contMDiff_const))).prodMk
        (contMDiff_snd.comp contMDiff_snd))).congr
      (f' := (fun y : M => (v, y)) ∘ Prod.snd) (g' := id)
        (fun x _ => by simp) fun x _ => by simp
  let c := DeRhamCohomologyCompact.toDeRhamCohomologyOn isOpen_univ (DeRhamCohomologyCompact.mk ω)
  have h3 : DeRhamCohomology.map (hj.comp contMDiff_snd) c = DeRhamCohomology.map contMDiff_id c :=
    DeRhamCohomologyOn.map_eq_of_smoothHomotopicOn h2 _ _ _ _ c
  have h4 : DeRhamCohomology.map hj c = 0 :=
    DeRhamCohomologyOn.mk_eq_zero_iff.2 (mem_exactForms_of_eqOn_zero fun y _ =>
      (congrArg (fun α : (V × E) [⋀^Fin n]→L[ℝ] ℝ => α.compContinuousLinearMap _) (h1 y)).trans rfl)
  exact ((DeRhamCohomology.map_id c).symm.trans h3.symm).trans
    ((DeRhamCohomology.map_comp hj contMDiff_snd c).trans ((congrArg _ h4).trans (map_zero _)))

end Compact

/-! ### The vanishing theorem -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LpForm

/-- **A closed form that is exact outside a compact set is exact**, if the cohomology with compact
supports maps to zero in the cohomology of `M` in this degree. The forms are locally in `L²`. -/
theorem mem_locExact_of_mem_locExact_compl {μ : Measure M} (hμ : IsLocallyHaarOn I univ μ) {m : ℕ}
    (hM : (DeRhamCohomologyCompact.toDeRhamCohomologyOn isOpen_univ :
      DeRhamCohomologyCompact I ℝ m ℝ (univ : Set M) →ₗ[ℝ] DeRhamCohomology I M ℝ m ℝ) = 0)
    {w : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F} (hw : w ∈ locClosed I F m μ 𝕜 isOpen_univ)
    {K : Set M} (hK : IsCompact K)
    (h : w ∈ locExact I F μ 𝕜 hK.isClosed.isOpen_compl m) : w ∈ locExact I F μ 𝕜 isOpen_univ m := by
  have := FiniteDimensional.completeSpace 𝕜 F
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ 𝕜 F
  have hM' := DeRhamCohomologyCompact.toDeRhamCohomologyOn_eq_zero hM (F := F) (𝕜 := 𝕜)
  cases m with
  | zero =>
    -- `w` is a smooth function with compact support
    obtain ⟨s, hs, h1, -⟩ := hw.2.exists_contMDiffFormOn_ae_eq hμ subset_rfl .zero
    have h2 : ∀ x ∈ Kᶜ, s x = 0 := (hs.mono (subset_univ Kᶜ)).of_le (by simp) |>.eqOn_of_ae_eq
      (ω' := fun _ => 0) .zero hμ hK.isClosed.isOpen_compl (subset_univ _) (by
        filter_upwards [h, h1] with x h3 h4 hx
        rw [← h4 trivial, h3 hx])
    have h3 := (hw.2.congr_ae hμ subset_rfl h1 (.of_forall fun _ _ => rfl)).mextDeriv_eqOn hμ
      subset_rfl (hs.of_le (by simp)) .zero
    have h4 := LinearMap.congr_fun hM' (.mk ⟨s, hs.isTestForm isOpen_univ hK (subset_univ K) h2,
      funext fun x => h3 x trivial⟩)
    have h5 : ∀ x ∈ univ, s x = 0 := DeRhamCohomologyOn.mk_zero_eq_zero_iff.1 h4
    exact h1.mono fun x hx _ => (hx trivial).trans (h5 x trivial)
  | succ m =>
    obtain ⟨-, v, hv, hvw⟩ := h
    have hO := hK.isClosed.isOpen_compl
    have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    -- `ψ` is `0` near `K` and `1` outside a compact set
    obtain ⟨χ, h1, h2, -, h3, -⟩ := hK.exists_cutoff I isOpen_univ (subset_univ K)
    let ψ : M → ℝ := fun x => 1 - χ x
    have hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := contMDiff_const.sub h1
    have h4 : tsupport ψ ⊆ Kᶜ := by
      intro x hx hxK
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
      exact (h3.filter_mono (nhds_le_nhdsSet hxK)).mono fun y hy => sub_eq_zero.2 hy.symm
    have h5 : ∀ x ∉ tsupport χ, ψ =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
      (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [ψ, hy]
    -- forms on the complement of `K`, multiplied by `ψ`
    have h6 {n : ℕ} {η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
        (h6 : LocMemLpFormOn I η 2 μ Kᶜ) (h7 : ∀ x ∉ tsupport ψ, η x = 0) :
        LocMemLpFormOn I η 2 μ univ := by
      refine .of_locally (fun x _ => ?_) isOpen_univ
      by_cases hx : x ∈ tsupport ψ
      · exact ⟨Kᶜ, hO.mem_nhds (h4 hx), h6.mono inter_subset_left⟩
      · refine ⟨_, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx, ?_⟩
        exact LocMemLpFormOn.zero.congr_ae (.of_forall fun y hy => (h7 y hy.1).symm)
    have h7 := hvw.cutoff_smul hψ h4
    have h8 : LocMemLpFormOn I (fun x => ψ x • v x) 2 μ univ :=
      h6 (hv.smul hψ.continuous.continuousOn) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    have h9 : LocMemLpFormOn I (fun x => oneWedge (mvfderiv I ψ x) (v x) + ψ x • w x) 2 μ univ :=
      h6 ((hv.oneWedge_mvfderiv (hψ.mlocallyLipschitzOn hO) hO).add
        ((hw.1.mono (subset_univ _)).smul hψ.continuous.continuousOn)) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_smul,
            mvfderiv_eq_zero_of_notMem_tsupport hx, add_zero]
          ext
          simp
    -- the difference has compact support, and so it is exact
    obtain ⟨ω, g, hg, -, h10⟩ := DeRhamCohomologyCompact.exists_mhasWeakExtDeriv_sub 𝕜 hμ subset_rfl
      (hw.1.sub h9) ((hw.2.sub h7.weak_dd).congr (fun _ _ => rfl) fun _ _ => sub_zero _) h2
        (subset_univ _) (.of_forall fun x hx => by
          rw [mvfderiv_eq_zero_of_eventually_eq_one (h5 x hx.2), (h5 x hx.2).self_of_nhds, one_smul]
          ext
          simp)
    obtain ⟨α, h11, h12⟩ := DeRhamCohomologyOn.mk_succ_eq_zero_iff.1
      (LinearMap.congr_fun hM' (.mk ω))
    have h13 := ((MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ (h11.of_le (by simp))).add
      h10).add h7
    refine ⟨hw.1, _, (((h11.of_le (by simp)).locMemLpFormOn_of_isLocallyHaarOn hμ isOpen_univ
      subset_rfl 2).add (hg.locMemLpFormOn univ)).add h8, h13.congr (fun _ _ => rfl) fun x _ => ?_⟩
    rw [h12 x trivial]
    change ω.1 x + _ + _ = w x
    abel

variable {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

/-- **Vanishing.** Let `H_c(M; ℝ) ⟶ H(M; ℝ)` be zero in degree `m`, and let `u` be a harmonic form
of degree `l`, `m + l = dim M`, that is a limit in `L²` of closed forms with compact support. If
`*u` is exact outside a compact set, then `u = 0`. -/
theorem eq_zero_of_toDeRhamCohomologyOn_eq_zero [CompleteSpace F] (ho : IsOrientationOn I o univ)
    {m l : ℕ} (hM : (DeRhamCohomologyCompact.toDeRhamCohomologyOn isOpen_univ :
      DeRhamCohomologyCompact I ℝ m ℝ (univ : Set M) →ₗ[ℝ] DeRhamCohomology I M ℝ m ℝ) = 0)
    (h : m + l = finrank ℝ E) {u : LpForm I F l 2 (riemannianVolume I M)}
    (hu : u ∈ harmonic I F (riemannianVolume I M) univ 𝕜 l)
    (hu' : u ∈ (compactlySupportedIn I F l 2 (riemannianVolume I M) univ 𝕜 ⊓
      (extDeriv I F l 2 (riemannianVolume I M) univ 𝕜).ker).topologicalClosure)
    {K : Set M} (hK : IsCompact K)
    (h1 : (hodgeStar 𝕜 ho (by simp) h u : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F) ∈
      locExact I F (riemannianVolume I M) 𝕜 hK.isClosed.isOpen_compl m) : u = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  refine eq_zero_of_mem_closure_of_hodgeStar_mem_locExact ho h hu'
    (mem_locExact_of_mem_locExact_compl hμ hM ⟨(memLpForm _).locMemLpFormOn univ, ?_⟩ hK h1)
  -- `*u` is closed, since `u` is coclosed
  cases l with
  | zero => exact .of_finrank_le ((memLpForm _).locMemLpFormOn univ) one_le_two hμ (by omega)
  | succ l =>
    have h2 := mhasWeakCodiff_of_mem_graph hμ (LinearPMap.mem_ker_iff_mem_graph.1 hu.2)
    have h3 := (mhasWeakCodiff_iff ho ((u.memLpForm.locMemLpFormOn univ).mono_exponent hμ (by simp))
      (((memLpForm 0).locMemLpFormOn univ).mono_exponent hμ (by simp)) h).1 h2
    refine h3.congr_ae hμ subset_rfl
      ((coeFn_hodgeStar (𝕜 := 𝕜) ho (by simp) h u).mono fun x hx _ => hx.symm)
        ((coeFn_zero (I := I) (F := F) (n := l) (p := 2)
          (μ := riemannianVolume I M)).mono fun x hx _ => ?_)
    rw [(formStar_eq_zero_iff _ x).2 hx, smul_zero]

end LpForm
