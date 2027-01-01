/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MonotoneEnumeration
import Geomlib.Hodge.Eigenforms
import Geomlib.Hodge.LocalCompactness
import Geomlib.Manifold.L2.Comparison
import Geomlib.Operators.EigenBasis
import Geomlib.Spectral.Gradient
import Geomlib.Spectral.Parseval

/-!
# The spectral theorem for functions on a closed Riemannian manifold

On a connected compact Riemannian manifold `M` of positive dimension there is an orthonormal basis
of `L²(M)` which consists of smooth eigenfunctions of the Laplacian. The proof applies the spectral
theorem for operators with compact embedding to the closed operator `d` from functions to forms of
degree 1; the regularity theorem for the Laplacian shows that the eigenfunctions are smooth. `M`
need not be orientable.

## Main statements

* `MetricMeasure.exists_isEigenbasis_vol`: the spectral theorem, with the eigenvalues in increasing
  order, `l 0 = 0 < l 1`, where `l 1` is the infimum of the Rayleigh quotients of Lipschitz
  functions, and with the formula `∑ l i * (∫ φ i * u) ^ 2` for the energy of `u`.
* `exists_isEigenbasis`: the case of closed manifolds with `Ric ≥ 0`.
* `MetricMeasure.ae_eq_const_of_energy_eq_zero`: a Lipschitz function with energy zero is almost
  everywhere constant.
-/

open Set Filter MeasureTheory Metric Bundle Module
open scoped Manifold Topology NNReal ENNReal RealInnerProductSpace LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace MetricMeasure

/-! ### Functions and their gradients as forms in `L²` -/

section forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The inner product of two real numbers as forms of degree 0. -/
private theorem formInner_const (a b : ℝ) :
    formInner ℝ (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) a)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) b) = a * b := by
  simp [formInner, mul_comm]

/-- The inner product of two linear forms, as forms of degree 1, is that of the vectors which
represent them. -/
private theorem formInner_linear (a b : V →L[ℝ] ℝ) :
    formInner ℝ (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) a)
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) b) =
      ⟪(InnerProductSpace.toDual ℝ V).symm a, (InnerProductSpace.toDual ℝ V).symm b⟫ := by
  have h1 : ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) a =
      ContinuousAlternatingMap.oneWedge a
        (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ)) := by
    ext w
    simp [ContinuousAlternatingMap.oneWedge_apply]
  have h2 (v : V) : (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) b).curryLeft v =
      ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (b v) := by
    ext w
    rfl
  rw [h1, formInner_oneWedge (v := (InnerProductSpace.toDual ℝ V).symm a) (fun w => by simp), h2,
    formInner_const, one_mul, real_inner_comm, InnerProductSpace.toDual_symm_apply]

end forms

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] {K L : ℝ≥0} {u v : M → ℝ}

variable (n) in
/-- The class of a function in `L²`, as a form of degree 0. -/
private def cls (hu : MemLp u 2 (vol n M)) : LpForm (𝓡 n) ℝ 0 2 (vol n M) :=
  (memLpForm_mzeroForm_iff.2 hu).toLp

omit [IsRiemannianManifold (𝓡 n) M] in
private theorem inner_cls (hu : MemLp u 2 (vol n M)) (hv : MemLp v 2 (vol n M)) :
    ⟪cls n hu, cls n hv⟫ = ∫ x, u x * v x ∂vol n M := by
  rw [cls, cls, LpForm.inner_toLp]
  exact integral_congr_ae (Eventually.of_forall fun x => formInner_const _ _)

variable (n) in
private theorem memLpForm_gradient (hu : LipschitzWith K u) :
    MemLpForm (𝓡 n) (moneForm (𝓡 n) (mvfderiv (𝓡 n) u)) 2 (vol n M) := by
  have := isFiniteMeasure_vol n M
  have h1 : MemLpForm (𝓡 n) (mzeroForm (𝓡 n) fun _ : M => (1 : ℝ)) 2 (vol n M) :=
    memLpForm_mzeroForm_iff.2 (memLp_const 1)
  refine (h1.oneWedge_mvfderiv (χ := u) (C := K)
    (Eventually.of_forall fun x => hu.norm_mvfderiv_le x)).congr_ae
      (Eventually.of_forall fun x => ?_)
  rw [oneWedge_mzeroForm, moneForm]
  congr 1
  ext w
  simp

variable (n) in
/-- The class of the derivative of a Lipschitz function in `L²`, as a form of degree 1. -/
private def dcls (hu : LipschitzWith K u) : LpForm (𝓡 n) ℝ 1 2 (vol n M) :=
  (memLpForm_gradient n hu).toLp

private theorem inner_dcls (hu : LipschitzWith K u) (hv : LipschitzWith L v) :
    ⟪dcls n hu, dcls n hv⟫ = dirichlet (vol n M) u v := by
  rw [dcls, dcls, LpForm.inner_toLp, dirichlet_eq_integral_inner_gradAt hu hv]
  exact integral_congr_ae (Eventually.of_forall fun x => formInner_linear _ _)

variable (n) in
/-- A Lipschitz function on a compact manifold is square integrable. -/
theorem _root_.LipschitzWith.memLp_vol (hu : LipschitzWith K u) : MemLp u 2 (vol n M) := by
  have := isFiniteMeasure_vol n M
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  exact MemLp.of_bound hu.continuous.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC x (mem_univ x))

private theorem cls_mem_graph (hu : LipschitzWith K u) :
    (cls n (hu.memLp_vol n), dcls n hu) ∈
      (LpForm.extDeriv (𝓡 n) ℝ 0 2 (vol n M) univ ℝ).graph :=
  LpForm.toLp_mem_graph_extDeriv (isLocallyHaarOn_vol n M)
    (MHasWeakFDeriv.of_mlocallyLipschitzOn isOpen_univ (hu.mlocallyLipschitzOn_univ n)) _ _

/-! ### The eigenfunctions -/

/-- A Lipschitz function with energy zero is almost everywhere constant. -/
theorem ae_eq_const_of_energy_eq_zero [PreconnectedSpace M] (hu : LipschitzWith K u)
    (h : energy (vol n M) u = 0) : ∃ c, ∀ᵐ x ∂vol n M, u x = c := by
  rw [energy_eq_integral_gradAt hu, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    hu.integrable_norm_gradAt_sq] at h
  obtain ⟨c, hc⟩ := (MHasWeakFDeriv.of_mlocallyLipschitzOn isOpen_univ
    (hu.mlocallyLipschitzOn_univ n)).exists_ae_eq_const (isLocallyHaarOn_vol n M) subset_rfl
      (h.mono fun x hx _ => by
        have h1 : ‖gradAt (𝓡 n) u x‖ = 0 := by simpa using hx
        rwa [norm_gradAt, norm_eq_zero] at h1) isPreconnected_univ
  exact ⟨c, hc.mono fun x hx => hx (mem_univ x)⟩

/-- The spectral theorem for the closed operator `d` on functions, with smooth eigenfunctions. -/
private theorem exists_family
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] :
    ∃ (ι : Type) (φ : ι → M → ℝ) (c : ι → ℝ), (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ i)) ∧
      (∀ i, ∫ x, φ i x * φ i x ∂vol n M = 1) ∧
      (∀ i k, i ≠ k → ∫ x, φ i x * φ k x ∂vol n M = 0) ∧
      (∀ i, ∀ u : M → ℝ, (∃ K, LipschitzWith K u) →
        dirichlet (vol n M) (φ i) u = c i * ∫ x, φ i x * u x ∂vol n M) ∧
      (∀ u : M → ℝ, MemLp u 2 (vol n M) → (∀ i, ∫ x, φ i x * u x ∂vol n M = 0) →
        u =ᵐ[vol n M] 0) ∧
      (∀ i, 0 ≤ c i) ∧ Tendsto c cofinite atTop ∧
      ∀ u : M → ℝ, (∃ K, LipschitzWith K u) →
        HasSum (fun i => c i * (∫ x, φ i x * u x ∂vol n M) ^ 2) (energy (vol n M) u) := by
  have hμ := isLocallyHaarOn_vol n M
  have hd := LpForm.dense_domain_extDeriv (F := ℝ) (n := 0) (p := 2) (𝕜 := ℝ) hμ
    ENNReal.ofNat_ne_top
  have hT := LpForm.isClosed_extDeriv (F := ℝ) (n := 0) (p := 2) (𝕜 := ℝ) hμ
  obtain ⟨ι, b, s, hb, hs0, hs⟩ :=
    (LpForm.hasCompactEmbedding_extDeriv_zero (F := ℝ) (𝕜 := ℝ) hμ).exists_isSingularBasis hT hd
  -- smooth representatives
  have h1 (i : ι) : ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧
      ∃ h : MemLp φ 2 (vol n M), cls n h = b i := by
    have h2 := (LinearPMap.isSingularBasis_iff_adjointCompSelf hd).1 hb i
    obtain ⟨ω, h3, h4, -⟩ := LpForm.exists_contMDiffFormOn_of_adjointCompSelf_eq_smul
      (isContDiffMetric_of_isContMDiffRiemannianBundle le_rfl) isOpen_univ
      (by rw [Measure.restrict_univ, vol_eq_riemannianVolume]) (LinearPMap.mem_eigenspace_iff.1 h2)
    obtain ⟨φ, rfl⟩ := mzeroForm_surjective ω
    have h5 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ :=
      contMDiffOn_univ.1 ((contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).1 h3)
    obtain ⟨K, hK⟩ := (h5.of_le (by simp)).exists_lipschitzWith (𝓡 n)
    refine ⟨φ, h5, hK.memLp_vol n, (LpForm.toLp_eq_iff _).2 ?_⟩
    rw [← vol_eq_riemannianVolume] at h4
    exact h4.mono fun x hx => (hx (mem_univ x)).symm
  choose φ hφ hm hcl using h1
  have hinner (i : ι) {u : M → ℝ} (hu : MemLp u 2 (vol n M)) :
      ⟪b i, cls n hu⟫ = ∫ x, φ i x * u x ∂vol n M := by rw [← hcl, inner_cls]
  have hon := b.orthonormal
  have hval {K : ℝ≥0} {u : M → ℝ} (hu : LipschitzWith K u) :
      ∃ h : cls n (hu.memLp_vol n) ∈ (LpForm.extDeriv (𝓡 n) ℝ 0 2 (vol n M) univ ℝ).domain,
        LpForm.extDeriv (𝓡 n) ℝ 0 2 (vol n M) univ ℝ ⟨_, h⟩ = dcls n hu := by
    obtain ⟨y, h2, h3⟩ := (LinearPMap.mem_graph_iff _).1 (cls_mem_graph (n := n) hu)
    simp only at h2 h3
    exact ⟨h2 ▸ y.2, by rw [← h3]; congr 1; exact Subtype.ext h2.symm⟩
  refine ⟨ι, φ, fun i => s i ^ 2, hφ, fun i => ?_, fun i k hik => ?_, fun i u hu => ?_,
    fun u hu h => ?_, fun i => sq_nonneg _, (tendsto_pow_atTop two_ne_zero).comp hs,
    fun u hu => ?_⟩
  · rw [← hinner i (hm i), hcl, real_inner_self_eq_norm_sq, hon.1, one_pow]
  · rw [← hinner i (hm k), hcl, hon.2 hik]
  · obtain ⟨K, hK⟩ := hu
    obtain ⟨L, hL⟩ := ((hφ i).of_le (by simp)).exists_lipschitzWith (𝓡 n)
    obtain ⟨h2, h3⟩ := hval hK
    obtain ⟨h4, h5⟩ := hval hL
    have h6 := hb.inner_apply i ⟨_, h2⟩
    have h7 : (⟨b i, hb.mem_domain i⟩ :
        (LpForm.extDeriv (𝓡 n) ℝ 0 2 (vol n M) univ ℝ).domain) = ⟨_, h4⟩ :=
      Subtype.ext (hcl i).symm
    rw [h7, h3, h5, inner_dcls, hinner] at h6
    exact h6
  · have h2 := b.hasSum_inner_mul_inner (cls n hu) (cls n hu)
    simp only [hinner, h, mul_zero] at h2
    have h3 := h2.unique hasSum_zero
    rw [inner_cls, integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)] at h3
    · exact h3.mono fun x hx => by simpa using hx
    · simpa only [sq] using hu.integrable_sq
  · obtain ⟨K, hK⟩ := hu
    obtain ⟨h2, h3⟩ := hval hK
    have h4 := hb.hasSum_norm_sq hT ⟨_, h2⟩
    rw [h3, ← real_inner_self_eq_norm_sq, inner_dcls, dirichlet_self_eq_energy hK] at h4
    simpa only [hinner, Real.norm_eq_abs, sq_abs] using h4

/-! ### The eigenvalues in increasing order -/

variable (n M) in
/-- The space of functions on a manifold of positive dimension is not spanned by finitely many. -/
private theorem infinite_of_complete [PreconnectedSpace M] [Nontrivial M] {ι : Type}
    {φ : ι → M → ℝ} (hφ : ∀ i, Continuous (φ i))
    (h : ∀ u : M → ℝ, MemLp u 2 (vol n M) → (∀ i, ∫ x, φ i x * u x ∂vol n M = 0) →
      u =ᵐ[vol n M] 0) : Infinite ι := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  by_contra hι
  rw [not_infinite_iff_finite] at hι
  obtain ⟨p, q, hpq⟩ := exists_pair_ne M
  have hc (P : Polynomial ℝ) : Continuous fun x : M => P.eval (dist x p) :=
    P.continuous.comp (continuous_id.dist continuous_const)
  have hi (i : ι) (P : Polynomial ℝ) :
      Integrable (fun x => φ i x * P.eval (dist x p)) (vol n M) :=
    ((hφ i).mul (hc P)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T : Polynomial ℝ →ₗ[ℝ] ι → ℝ :=
    { toFun := fun P i => ∫ x, φ i x * P.eval (dist x p) ∂vol n M
      map_add' := fun P Q => funext fun i => by
        simp only [Polynomial.eval_add, mul_add, Pi.add_apply]
        exact integral_add (hi i P) (hi i Q)
      map_smul' := fun a P => funext fun i => by
        simp only [Polynomial.eval_smul, smul_eq_mul, Pi.smul_apply, RingHom.id_apply,
          mul_left_comm _ a, integral_const_mul] }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun P hP => ?_
    have h1 := h (fun x => P.eval (dist x p))
      ((hc P).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun i => congrFun hP i
    have h2 := (hc P).ae_eq_iff_eq (vol n M) continuous_zero |>.1 h1
    refine P.eq_zero_of_infinite_isRoot ((Icc_infinite (dist_pos.2 hpq.symm)).mono ?_)
    intro t ht
    obtain ⟨x, rfl⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun x : M => dist x p) (by fun_prop) ⟨p, by simpa using ht.1⟩ ⟨q, ht.2⟩
    exact congrFun h2 x
  exact Polynomial.not_finite (R := ℝ) (Module.Finite.of_injective T hT)

/-- The first two eigenvalues of an eigenbasis in increasing order. -/
private theorem first_eigenvalues [PreconnectedSpace M] [Nonempty M] {ψ : ℕ → M → ℝ} {l : ℕ → ℝ}
    (hb : IsEigenbasis (vol n M) ψ l) (he : Monotone l) (hl0 : ∀ i, 0 ≤ l i)
    (hsum : ∀ u : M → ℝ, (∃ K, LipschitzWith K u) →
      HasSum (fun i => l i * (∫ x, ψ i x * u x ∂vol n M) ^ 2) (energy (vol n M) u)) :
    l 0 = 0 ∧ 0 < l 1 ∧ l 1 = firstEigenvalue (vol n M) := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have hen (i : ℕ) : energy (vol n M) (ψ i) = l i := by
    obtain ⟨K, hK⟩ := hb.lipschitz i
    rw [← dirichlet_self_eq_energy hK, hb.weak i _ ⟨K, hK⟩, hb.orthonormal, ite_eq_left rfl,
      mul_one]
  have hV : 0 < (vol n M).real univ := measureReal_univ_pos
  -- the functions with a positive eigenvalue have mean zero
  have hmean (i : ℕ) (hi : l i ≠ 0) : ∫ x, ψ i x ∂vol n M = 0 := by
    have h8 := hb.weak i (fun _ => 1) ⟨0, LipschitzWith.const 1⟩
    obtain ⟨K, hK⟩ := hb.lipschitz i
    have h9 : dirichlet (vol n M) (ψ i) (fun _ => 1) = 0 := by
      rw [dirichlet_eq_integral_inner_gradAt hK (LipschitzWith.const (1 : ℝ))]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      have h10 : ‖gradAt (𝓡 n) (fun _ : M => (1 : ℝ)) x‖ ≤ (0 : ℝ≥0) :=
        (LipschitzWith.const (1 : ℝ)).norm_gradAt_le n x
      have h11 := norm_eq_zero.1 (le_antisymm h10 (norm_nonneg _))
      simp only [h11, inner_zero_right, Pi.zero_apply]
    rw [h9] at h8
    simpa [hi] using h8.symm
  have hz : l 0 = 0 := by
    by_contra h8
    have h9 (i : ℕ) : l i ≠ 0 :=
      ((lt_of_le_of_ne (hl0 0) (Ne.symm h8)).trans_le (he (Nat.zero_le i))).ne'
    have h10 := hb.complete (fun _ => 1) (memLp_const 1) fun i => by simpa using hmean i (h9 i)
    obtain ⟨x, hx⟩ := h10.exists
    simp at hx
  -- a function with eigenvalue zero is constant
  have hconst (i : ℕ) (hi : l i = 0) : ∃ a, ∀ᵐ x ∂vol n M, ψ i x = a := by
    obtain ⟨K, hK⟩ := hb.lipschitz i
    exact ae_eq_const_of_energy_eq_zero hK ((hen i).trans hi)
  obtain ⟨a, ha⟩ := hconst 0 hz
  have ha2 : (vol n M).real univ * (a * a) = 1 := by
    have h8 := hb.orthonormal 0 0
    rw [ite_eq_left rfl, integral_congr_ae (g := fun _ => a * a) (ha.mono fun x hx => by
      simp only [hx])] at h8
    simpa using h8
  have hpos : 0 < l 1 := by
    refine lt_of_le_of_ne (hl0 1) fun h8 => ?_
    obtain ⟨b, hb'⟩ := hconst 1 h8.symm
    have h9 := hb.orthonormal 0 1
    have h10 := hb.orthonormal 1 1
    rw [ite_eq_left rfl, integral_congr_ae (g := fun _ => b * b) (hb'.mono fun x hx => by
      simp only [hx])] at h10
    rw [ite_eq_right zero_ne_one, integral_congr_ae (g := fun _ => a * b) (by
      filter_upwards [ha, hb'] with x hx1 hx2 using by simp only [hx1, hx2])] at h9
    simp only [integral_const, smul_eq_mul] at h9 h10
    rcases mul_eq_zero.1 h9 with h | h
    · exact hV.ne' h
    · rcases mul_eq_zero.1 h with h | h
      · simp [h] at ha2
      · simp [h] at h10
  obtain ⟨K₁, hK₁⟩ := hb.lipschitz 1
  have hvar : variance (vol n M) (ψ 1) = 1 := by
    have hm := hK₁.memLp_vol n
    have h9 := hb.orthonormal 1 1
    simp only [← sq, ite_true] at h9
    rw [variance_eq (hm.integrable (by norm_num)) hm.integrable_sq, h9, hmean 1 hpos.ne']
    simp
  refine ⟨hz, hpos, le_antisymm (le_csInf ⟨_, ψ 1, ⟨K₁, hK₁⟩, hvar ▸ one_pos, rfl⟩ ?_) ?_⟩
  · -- the energy of every function is at least `l 1` times its variance
    rintro _ ⟨u, ⟨K, hK⟩, hvar, rfl⟩
    rw [le_div_iff₀ hvar]
    have hm := hK.memLp_vol n
    have h8 := hb.hasSum_sq_integral hm
    have h9 : variance (vol n M) u =
        (∫ x, u x ^ 2 ∂vol n M) - (∫ x, ψ 0 x * u x ∂vol n M) ^ 2 := by
      rw [variance_eq (hm.integrable (by norm_num)) hm.integrable_sq,
        integral_congr_ae (f := fun x => ψ 0 x * u x) (g := fun x => a * u x)
          (ha.mono fun x hx => by simp only [hx]), integral_const_mul, mul_pow]
      congr 1
      rw [div_eq_iff hV.ne']
      linear_combination -(∫ x, u x ∂vol n M) ^ 2 * ha2
    have h10 := (hasSum_ite_sub_hasSum h8 0).mul_left (l 1)
    rw [h9]
    refine hasSum_le (fun i => ?_) h10 (hsum u ⟨K, hK⟩)
    split_ifs with hi
    · rw [mul_zero]
      exact mul_nonneg (hl0 i) (sq_nonneg _)
    · gcongr
      exact he (Nat.one_le_iff_ne_zero.2 hi)
  · have h9 := firstEigenvalue_le hK₁ (hvar ▸ one_pos)
    rwa [hvar, div_one, hen] at h9

variable (n M) in
/-- **The spectral theorem for functions on a closed Riemannian manifold.** On a connected compact
Riemannian manifold of positive dimension the Laplacian has an orthonormal basis of smooth
eigenfunctions. In increasing order the eigenvalues are `0 = l 0 < l 1 ≤ l 2 ≤ …`, they tend to
infinity, `l 1` is the infimum of the Rayleigh quotients, and the energy of a Lipschitz function is
the sum of the numbers `l i * (∫ φ i * u) ^ 2`. -/
theorem exists_isEigenbasis_vol [PreconnectedSpace M] [Nontrivial M]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] :
    ∃ φ l, IsEigenbasis (vol n M) φ l ∧ Monotone l ∧ l 0 = 0 ∧ 0 < l 1 ∧
      l 1 = firstEigenvalue (vol n M) ∧ Tendsto l atTop atTop ∧
      (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ i)) ∧
      ∀ u : M → ℝ, (∃ K, LipschitzWith K u) →
        HasSum (fun i => l i * (∫ x, φ i x * u x ∂vol n M) ^ 2) (energy (vol n M) u) := by
  obtain ⟨ι, φ, c, hφ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_family (n := n) (M := M)
  have := infinite_of_complete n M (fun i => (hφ i).continuous) h4
  obtain ⟨e, he⟩ := h6.exists_equiv_monotone
  have hb : IsEigenbasis (vol n M) (φ ∘ e) (c ∘ e) :=
    { lipschitz := fun i => ((hφ (e i)).of_le (by simp)).exists_lipschitzWith (𝓡 n)
      orthonormal := fun i k => by
        split_ifs with hik
        · rw [hik]
          exact h1 _
        · exact h2 _ _ fun h => hik (e.injective h)
      weak := fun i => h3 (e i)
      complete := fun u hu h => h4 u hu fun i => by simpa using h (e.symm i) }
  have hsum (u : M → ℝ) (hu : ∃ K, LipschitzWith K u) :
      HasSum (fun i => (c ∘ e) i * (∫ x, (φ ∘ e) i x * u x ∂vol n M) ^ 2) (energy (vol n M) u) :=
    (e.hasSum_iff (f := fun i => c i * (∫ x, φ i x * u x ∂vol n M) ^ 2)).2 (h7 u hu)
  obtain ⟨hz, hpos, h8⟩ := first_eigenvalues hb he (fun i => h5 (e i)) hsum
  refine ⟨φ ∘ e, c ∘ e, hb, he, hz, hpos, h8, ?_, fun i => hφ (e i), hsum⟩
  rw [← Nat.cofinite_eq_atTop]
  exact h6.comp e.injective.tendsto_cofinite

variable (n M) in
/-- A connected Riemannian manifold of positive dimension has more than one point. -/
theorem nontrivial_of_dim_ne_zero [Nonempty M] (hn : n ≠ 0) : Nontrivial M := by
  have := isOpenPosMeasure_vol n M
  have := nullSingletonClass_vol (Nat.pos_of_ne_zero hn) M
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact isOpen_univ.measure_ne_zero (vol n M) univ_nonempty (subsingleton_univ.measure_zero _)

end MetricMeasure

open MetricMeasure in
/-- **The spectral theorem for functions on a closed manifold with `Ric ≥ 0`**: there is an
orthonormal basis of eigenfunctions with eigenvalues `0 = l 0 ≤ l 1 ≤ …` which tend to infinity, and
`l 1` is the lowest eigenvalue `firstEigenvalue`. -/
theorem exists_isEigenbasis {n : ℕ} (hn : n ≠ 0) {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (hM : IsClosedRicciNonneg n M) :
    ∃ φ l, IsEigenbasis (vol n M) φ l ∧ Monotone l ∧ l 0 = 0 ∧
      l 1 = firstEigenvalue (vol n M) ∧ Tendsto l atTop atTop := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  have := nontrivial_of_dim_ne_zero n M hn
  obtain ⟨φ, l, h1, h2, h3, -, h4, h5, -⟩ := exists_isEigenbasis_vol n M
  exact ⟨φ, l, h1, h2, h3, h4, h5⟩
