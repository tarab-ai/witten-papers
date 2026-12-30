/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CompactEmbedding
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Eigenvectors and singular vectors of operators with compact embedding

## Main definitions

* `LinearPMap.eigenspace T c`: the vectors `x` of the domain with `T x = c • x`.
* `LinearPMap.IsSingularBasis T b s`: the vectors `b i` of a Hilbert basis lie in the domain of
  `T`, and `T† T (b i) = s i ^ 2 • b i` in the weak sense. For a basis of eigenvectors of a
  self-adjoint operator, with eigenvalues `l i`, this holds with `s = l`.

## Main results

* `IsSelfAdjoint.exists_hilbertBasis_eigenvectors`: a self-adjoint operator with compact embedding
  has a Hilbert basis of eigenvectors; the eigenvalues are real and tend to infinity in absolute
  value.
* `LinearPMap.HasCompactEmbedding.exists_isSingularBasis`: the same for `T† T`, where `T` is closed
  and densely defined.
* `LinearPMap.IsSingularBasis.mem_domain_iff_summable`, `LinearPMap.IsSingularBasis.hasSum_apply`,
  `LinearPMap.IsSingularBasis.hasSum_norm_sq`: the domain and the values of `T` in coordinates.
* `LinearPMap.IsSingularBasis.hasCompactEmbedding`: the converse.
* `LinearPMap.compl_resolventSet_eq_range`: the spectrum of a self-adjoint operator with compact
  embedding consists of the eigenvalues.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

namespace LinearPMap

/-! ### Eigenspaces -/

section eigenspace

variable (A : H →ₗ.[𝕜] H) {T : H →ₗ.[𝕜] K}

/-- The eigenspace of `A` for `c`: the vectors `x` of the domain with `A x = c • x`. -/
def eigenspace (c : 𝕜) : Submodule 𝕜 H where
  carrier := {x | (x, c • x) ∈ A.graph}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, smul_add]
    exact A.graph.add_mem hx hy
  zero_mem' := by
    rw [Set.mem_ofPred_eq, smul_zero]
    exact A.graph.zero_mem
  smul_mem' a x hx := by
    rw [Set.mem_ofPred_eq, smul_comm]
    exact A.graph.smul_mem a hx

variable {A}

theorem mem_eigenspace_iff {c : 𝕜} {x : H} : x ∈ A.eigenspace c ↔ (x, c • x) ∈ A.graph := Iff.rfl

theorem mem_eigenspace_iff_exists {c : 𝕜} {x : H} :
    x ∈ A.eigenspace c ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = c • x := by
  rw [mem_eigenspace_iff, mem_graph_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, rfl, h⟩

theorem eigenspace_zero : A.eigenspace 0 = A.ker := by
  ext x
  rw [mem_eigenspace_iff, mem_graph_iff, mem_ker_iff, zero_smul]
  exact exists_congr fun y => and_congr_left' eq_comm

/-- For everywhere defined operators this is Mathlib's eigenspace. -/
theorem eigenspace_toPMap (B : H →ₗ[𝕜] H) (c : 𝕜) :
    (B.toPMap ⊤).eigenspace c = Module.End.eigenspace B c := by
  ext x
  rw [mem_eigenspace_iff_exists, Module.End.mem_eigenspace_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩

theorem HasCompactEmbedding.finiteDimensional_eigenspace (hA : A.HasCompactEmbedding) (c : 𝕜) :
    FiniteDimensional 𝕜 (A.eigenspace c) := by
  refine hA.finiteDimensional_of_norm_apply_le ‖c‖ fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1 hx
  exact ⟨h1, by rw [h2, norm_smul]⟩

/-- The eigenspaces of a symmetric operator are orthogonal to each other. (The eigenvalues are
taken real.) -/
theorem IsFormalAdjoint.orthogonalFamily_eigenspace (hA : A.IsFormalAdjoint A) :
    OrthogonalFamily 𝕜 (fun c : ℝ => A.eigenspace (c : 𝕜))
      fun c => (A.eigenspace (c : 𝕜)).subtypeₗᵢ := by
  intro c d hcd x y
  obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1 x.2
  obtain ⟨h3, h4⟩ := mem_eigenspace_iff_exists.1 y.2
  have h5 := hA ⟨x, h1⟩ ⟨y, h3⟩
  rw [h2, h4, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← sub_eq_zero, ← sub_mul,
    ← RCLike.ofReal_sub] at h5
  refine (mul_eq_zero.1 h5).resolve_left ?_
  exact RCLike.ofReal_ne_zero.2 (sub_ne_zero.2 hcd)

end eigenspace

/-! ### The eigenvectors span -/

section spectral

variable [CompleteSpace H] {A : H →ₗ.[𝕜] H}

/-- A vector `x ≠ 0` with `(1 + A²)⁻¹ x = μ x` lies in the domain of `A`, and `A x` has the same
property. -/
private theorem apply_mem_eigenspace_resolventSq (hA : IsSelfAdjoint A) {μ : 𝕜} (hμ : μ ≠ 0)
    {x : H} (hx : A.resolventSq x = μ • x) :
    ∃ h : x ∈ A.domain, A.resolventSq (A ⟨x, h⟩) = μ • A ⟨x, h⟩ := by
  have hd := hA.dense_domain
  obtain ⟨h1, h2⟩ := (resolventSq_apply_eq_iff hA.isClosed).1 hx
  have hsym : A.IsFormalAdjoint A := by
    have := adjoint_isFormalAdjoint hd
    rwa [isSelfAdjoint_def.1 hA] at this
  have h3 : x ∈ A.domain := by
    have := A.domain.smul_mem μ⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at this
  have h4 : A ⟨μ • x, h1⟩ = μ • A ⟨x, h3⟩ := A.map_smul μ ⟨x, h3⟩
  rw [h4] at h2
  -- `μ A x` lies in the domain of `A`, with value `x - μ x`
  have h5 : (μ • A ⟨x, h3⟩, x - μ • x) ∈ A.graph := by
    have : (μ • A ⟨x, h3⟩, x - μ • x) ∈ A†.graph := by
      rw [mem_graph_adjoint_iff hd]
      intro y
      have h6 := congrArg (starRingEnd 𝕜) (h2 y)
      rw [_root_.map_add, inner_conj_symm, inner_conj_symm, inner_conj_symm] at h6
      rw [inner_sub_right, ← h6, add_sub_cancel_left]
    rwa [isSelfAdjoint_def.1 hA] at this
  obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 h5
  simp only at hu hu'
  refine ⟨h3, (resolventSq_apply_eq_iff hA.isClosed).2 ⟨hu ▸ u.2, fun y => ?_⟩⟩
  have h7 : A ⟨μ • A ⟨x, h3⟩, hu ▸ u.2⟩ = x - μ • x := by
    rw [← hu']
    exact congrArg A (Subtype.ext hu.symm)
  rw [h7, inner_sub_left, hsym ⟨x, h3⟩ y, ← h4, hsym ⟨μ • x, h1⟩ y, add_sub_cancel]

/-- The eigenvectors of a self-adjoint operator with compact embedding span a dense subspace. -/
theorem orthogonal_iSup_eigenspace_eq_bot (hA : IsSelfAdjoint A) (hc : A.HasCompactEmbedding) :
    (⨆ c : ℝ, A.eigenspace (c : 𝕜))ᗮ = ⊥ := by
  have hcl := hA.isClosed
  have hd := hA.dense_domain
  have hsym : A.IsFormalAdjoint A := by
    have := adjoint_isFormalAdjoint hd
    rwa [isSelfAdjoint_def.1 hA] at this
  have hB := (hasCompactEmbedding_iff_resolventSq hcl).1 hc
  have hBs : (A.resolventSq : H →ₗ[𝕜] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 isSelfAdjoint_resolventSq
  have h1 := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hB hBs
  rw [eq_bot_iff, ← h1]
  refine Submodule.orthogonal_le (iSup_le fun μ => ?_)
  by_cases hμ : μ = 0
  · -- the kernel of `(1 + A²)⁻¹` is zero
    intro x hx
    rw [hμ, Module.End.mem_eigenspace_iff, zero_smul] at hx
    have : x = 0 := resolventSq_injective hcl hd (hx.trans (_root_.map_zero _).symm)
    rw [this]
    exact Submodule.zero_mem _
  · -- `A` acts on the eigenspace of `(1 + A²)⁻¹`, which is finite-dimensional
    set E := Module.End.eigenspace (A.resolventSq : H →ₗ[𝕜] H) μ
    have hE : FiniteDimensional 𝕜 E :=
      ContinuousLinearMap.finite_dimensional_eigenspace hB μ hμ
    have h2 (x : E) : ∃ h : (x : H) ∈ A.domain, A ⟨x, h⟩ ∈ E := by
      obtain ⟨h, h'⟩ := apply_mem_eigenspace_resolventSq hA hμ
        (Module.End.mem_eigenspace_iff.1 x.2)
      exact ⟨h, Module.End.mem_eigenspace_iff.2 h'⟩
    choose h3 h4 using h2
    let S : E →ₗ[𝕜] E :=
      { toFun x := ⟨A ⟨x, h3 x⟩, h4 x⟩
        map_add' x y := Subtype.ext (A.map_add ⟨x, h3 x⟩ ⟨y, h3 y⟩)
        map_smul' c x := Subtype.ext (A.map_smul c ⟨x, h3 x⟩) }
    have hS : S.IsSymmetric := fun x y => hsym ⟨x, h3 x⟩ ⟨y, h3 y⟩
    have h5 := hS.orthogonalComplement_iSup_eigenspaces_eq_bot
    rw [Submodule.orthogonal_eq_bot_iff] at h5
    intro x hx
    have h6 : (⟨x, hx⟩ : E) ∈ ⨆ c, Module.End.eigenspace S c := h5 ▸ Submodule.mem_top
    have h7 := Submodule.mem_map_of_mem (f := E.subtype) h6
    rw [Submodule.map_iSup] at h7
    refine (iSup_le fun c => ?_ : ⨆ c, _ ≤ ⨆ c : ℝ, A.eigenspace (c : 𝕜)) h7
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy0 : y = 0
    · rw [hy0, _root_.map_zero]
      exact Submodule.zero_mem _
    have hc' : ((RCLike.re c : ℝ) : 𝕜) = c :=
      RCLike.conj_eq_iff_re.1 (hS.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hy, hy0⟩))
    refine Submodule.mem_iSup_of_mem (RCLike.re c) ?_
    rw [hc']
    exact mem_eigenspace_iff_exists.2
      ⟨h3 y, congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hy)⟩

/-- **Spectral theorem for self-adjoint operators with compact embedding.** There is a Hilbert
basis of eigenvectors, and the eigenvalues tend to infinity in absolute value. -/
theorem _root_.IsSelfAdjoint.exists_hilbertBasis_eigenvectors (hA : IsSelfAdjoint A)
    (hc : A.HasCompactEmbedding) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 H) (l : ι → ℝ),
      (∀ i, b i ∈ A.eigenspace (l i : 𝕜)) ∧ Tendsto (fun i => |l i|) cofinite atTop := by
  have hsym : A.IsFormalAdjoint A := by
    have := adjoint_isFormalAdjoint hA.dense_domain
    rwa [isSelfAdjoint_def.1 hA] at this
  have hfin (c : ℝ) : FiniteDimensional 𝕜 (A.eigenspace (c : 𝕜)) :=
    hc.finiteDimensional_eigenspace _
  let ι : Type := Σ c : ℝ, Fin (Module.finrank 𝕜 (A.eigenspace (c : 𝕜)))
  let v : ι → H := fun i => (stdOrthonormalBasis 𝕜 (A.eigenspace (i.1 : 𝕜)) i.2 : H)
  have hv : Orthonormal 𝕜 v := hsym.orthogonalFamily_eigenspace.orthonormal_sigma_orthonormal
    (v_family := fun c => stdOrthonormalBasis 𝕜 (A.eigenspace (c : 𝕜)))
    fun c => (stdOrthonormalBasis 𝕜 (A.eigenspace (c : 𝕜))).orthonormal
  have hspan : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← orthogonal_iSup_eigenspace_eq_bot hA hc]
    refine Submodule.orthogonal_le (iSup_le fun c x hx => ?_)
    have h1 : (⟨x, hx⟩ : A.eigenspace (c : 𝕜)) ∈
        Submodule.span 𝕜 (Set.range (stdOrthonormalBasis 𝕜 (A.eigenspace (c : 𝕜)))) := by
      rw [← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq]
      exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := (A.eigenspace (c : 𝕜)).subtype) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨c, j⟩, rfl⟩
  have hmem (i : ι) : v i ∈ A.eigenspace (i.1 : 𝕜) := Subtype.property _
  refine ⟨ι, HilbertBasis.mkOfOrthogonalEqBot hv hspan, fun i => i.1, fun i => ?_, ?_⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact hmem i
  · -- only finitely many eigenvalues are bounded by a given number
    refine tendsto_atTop.2 fun C => ?_
    rw [eventually_cofinite]
    have : Finite {i : ι | ¬C ≤ |i.1|} := by
      refine hc.finite_of_orthonormal (v := fun i : {i : ι | ¬C ≤ |i.1|} => v i)
        (hv.comp _ Subtype.val_injective) C fun i => ?_
      obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1 (hmem i)
      refine ⟨h1, ?_⟩
      rw [h2, norm_smul, hv.1, mul_one, RCLike.norm_ofReal]
      exact (not_le.1 i.2).le
    exact Set.toFinite _

end spectral

/-! ### Singular vectors -/

section singular

variable {ι : Type*} {T : H →ₗ.[𝕜] K} {b : HilbertBasis ι 𝕜 H} {s : ι → ℝ}

/-- The Hilbert basis `b` diagonalises `T† T`: the vectors `b i` lie in the domain of `T`, and
`⟪T (b i), T x⟫ = s i ^ 2 * ⟪b i, x⟫` for all `x` in the domain of `T`. No sign is required
of `s i`. -/
def IsSingularBasis (T : H →ₗ.[𝕜] K) (b : HilbertBasis ι 𝕜 H) (s : ι → ℝ) : Prop :=
  ∀ i, ∃ hi : b i ∈ T.domain, ∀ x : T.domain,
    ⟪T ⟨b i, hi⟩, T x⟫_𝕜 = ((s i ^ 2 : ℝ) : 𝕜) * ⟪b i, (x : H)⟫_𝕜

namespace IsSingularBasis

theorem mem_domain (hb : T.IsSingularBasis b s) (i : ι) : b i ∈ T.domain := (hb i).1

theorem inner_apply (hb : T.IsSingularBasis b s) (i : ι) (x : T.domain) :
    ⟪T ⟨b i, hb.mem_domain i⟩, T x⟫_𝕜 = ((s i ^ 2 : ℝ) : 𝕜) * ⟪b i, (x : H)⟫_𝕜 := (hb i).2 x

/-- The square of the norm of `T` on finite linear combinations of the basis. -/
theorem norm_sq_sum (hb : T.IsSingularBasis b s) (c : ι → 𝕜) (F : Finset ι) :
    ‖∑ i ∈ F, c i • T ⟨b i, hb.mem_domain i⟩‖ ^ 2 = ∑ i ∈ F, s i ^ 2 * ‖c i‖ ^ 2 := by
  classical
  set x : T.domain := ∑ i ∈ F, c i • ⟨b i, hb.mem_domain i⟩ with hx
  have h1 : T x = ∑ i ∈ F, c i • T ⟨b i, hb.mem_domain i⟩ := by
    rw [hx, ← toFun_eq_coe, _root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => _root_.map_smul _ _ _
  have h2 : (x : H) = ∑ i ∈ F, c i • b i := by
    rw [hx, Submodule.coe_sum]
    rfl
  have h3 : ⟪∑ i ∈ F, c i • T ⟨b i, hb.mem_domain i⟩, T x⟫_𝕜 =
      ((∑ i ∈ F, s i ^ 2 * ‖c i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [sum_inner, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, hb.inner_apply, h2, b.orthonormal.inner_right_sum c hi]
    push_cast
    rw [← RCLike.conj_mul]
    ring
  have h4 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (T x)
  rw [← h1] at h3
  rw [h3] at h4
  rw [← h1]
  exact_mod_cast h4.symm

/-- The square of the norm of `T` on finite linear combinations of the basis. -/
theorem norm_sq_apply_sum (hb : T.IsSingularBasis b s) (c : ι → 𝕜) (F : Finset ι) :
    ∃ hx : ∑ i ∈ F, c i • b i ∈ T.domain,
      T ⟨_, hx⟩ = ∑ i ∈ F, c i • T ⟨b i, hb.mem_domain i⟩ := by
  refine ⟨Submodule.sum_mem _ fun i _ => T.domain.smul_mem _ (hb.mem_domain i), ?_⟩
  have h : (⟨∑ i ∈ F, c i • b i, Submodule.sum_mem _ fun i _ =>
      T.domain.smul_mem _ (hb.mem_domain i)⟩ : T.domain) =
        ∑ i ∈ F, c i • ⟨b i, hb.mem_domain i⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    rfl
  rw [h, ← toFun_eq_coe, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => _root_.map_smul _ _ _

theorem summable_smul_iff [CompleteSpace K] (hb : T.IsSingularBasis b s) (c : ι → 𝕜) :
    (Summable fun i => c i • T ⟨b i, hb.mem_domain i⟩) ↔
      Summable fun i => s i ^ 2 * ‖c i‖ ^ 2 := by
  rw [summable_iff_vanishing_norm, summable_iff_vanishing_norm]
  have h0 (F : Finset ι) : 0 ≤ ∑ i ∈ F, s i ^ 2 * ‖c i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  constructor
  · intro h ε hε
    refine (h (√ε) (Real.sqrt_pos.2 hε)).imp fun F hF G hG => ?_
    have h1 := hF G hG
    rw [Real.norm_of_nonneg (h0 G), ← hb.norm_sq_sum]
    calc _ < √ε ^ 2 := by gcongr
      _ = ε := Real.sq_sqrt hε.le
  · intro h ε hε
    refine (h (ε ^ 2) (by positivity)).imp fun F hF G hG => ?_
    have h1 := hF G hG
    rw [Real.norm_of_nonneg (h0 G), ← hb.norm_sq_sum] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1

/-- Bessel's inequality. -/
theorem sum_le_norm_sq (hb : T.IsSingularBasis b s) (x : T.domain) (F : Finset ι) :
    ∑ i ∈ F, s i ^ 2 * ‖⟪b i, (x : H)⟫_𝕜‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  set c : ι → 𝕜 := fun i => ⟪b i, (x : H)⟫_𝕜
  set y := ∑ i ∈ F, c i • T ⟨b i, hb.mem_domain i⟩ with hy
  have h1 : ⟪y, T x⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hy, hb.norm_sq_sum, sum_inner, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, hb.inner_apply]
    push_cast
    rw [← RCLike.conj_mul]
    ring
  have h2 : ‖y‖ ^ 2 ≤ ‖y‖ * ‖T x‖ := by
    have := re_inner_le_norm (𝕜 := 𝕜) y (T x)
    rwa [h1, RCLike.ofReal_re] at this
  rw [← hb.norm_sq_sum]
  have h3 : ‖y‖ ≤ ‖T x‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h]
      exact norm_nonneg _
    · rw [sq] at h2
      exact le_of_mul_le_mul_left h2 h
  gcongr

variable [CompleteSpace K]

omit [CompleteSpace K] in
private theorem summable_of_mem_domain (hb : T.IsSingularBasis b s) (x : T.domain) :
    Summable fun i => s i ^ 2 * ‖⟪b i, (x : H)⟫_𝕜‖ ^ 2 :=
  summable_of_sum_le (fun _ => by positivity) (hb.sum_le_norm_sq x)

private theorem mem_graph_of_summable (hb : T.IsSingularBasis b s) (hT : T.IsClosed) {x : H}
    (hx : Summable fun i => s i ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2) :
    (x, ∑' i, ⟪b i, x⟫_𝕜 • T ⟨b i, hb.mem_domain i⟩) ∈ T.graph := by
  have h1 := ((hb.summable_smul_iff fun i => ⟪b i, x⟫_𝕜).2 hx).hasSum
  have h2 : HasSum (fun i => ⟪b i, x⟫_𝕜 • b i) x := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr x
  choose h3 h4 using hb.norm_sq_apply_sum fun i => ⟪b i, x⟫_𝕜
  refine hT.mem_graph_of_tendsto (u := fun F : Finset ι => ⟨_, h3 F⟩) h2 ?_
  exact h1.congr fun F => (h4 F).symm

/-- The domain of `T` in coordinates. -/
theorem mem_domain_iff_summable (hb : T.IsSingularBasis b s) (hT : T.IsClosed) {x : H} :
    x ∈ T.domain ↔ Summable fun i => s i ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2 :=
  ⟨fun hx => hb.summable_of_mem_domain ⟨x, hx⟩,
    fun hx => mem_domain_of_mem_graph (hb.mem_graph_of_summable hT hx)⟩

/-- `T` is applied to an expansion term by term. -/
theorem hasSum_apply (hb : T.IsSingularBasis b s) (hT : T.IsClosed) (x : T.domain) :
    HasSum (fun i => ⟪b i, (x : H)⟫_𝕜 • T ⟨b i, hb.mem_domain i⟩) (T x) := by
  have h1 := hb.summable_of_mem_domain x
  have h2 := hb.mem_graph_of_summable hT h1
  rw [T.mem_graph_snd_inj (T.mem_graph x) h2 rfl]
  exact ((hb.summable_smul_iff _).2 h1).hasSum

/-- The norm of `T x` in coordinates. -/
theorem hasSum_norm_sq (hb : T.IsSingularBasis b s) (hT : T.IsClosed) (x : T.domain) :
    HasSum (fun i => s i ^ 2 * ‖⟪b i, (x : H)⟫_𝕜‖ ^ 2) (‖T x‖ ^ 2) := by
  have h1 : Tendsto _ _ _ := (hb.hasSum_apply hT x).norm.pow 2
  exact h1.congr fun F => hb.norm_sq_sum _ F

/-- An operator with a singular basis for which `|s i|` tends to infinity has compact
embedding. -/
theorem hasCompactEmbedding [CompleteSpace H] (hb : T.IsSingularBasis b s) (hT : T.IsClosed)
    (hs : Tendsto (fun i => |s i|) cofinite atTop) : T.HasCompactEmbedding := by
  classical
  refine hasCompactEmbedding_of_approx fun ε hε => ?_
  have h1 : {i | ¬ε⁻¹ ≤ |s i|}.Finite := eventually_cofinite.1 (tendsto_atTop.1 hs ε⁻¹)
  set F := h1.toFinset with hF
  refine ⟨(∑ i ∈ F, (innerSL 𝕜 (b i)).smulRight (b i)) ∘L T.graphFst, ?_, fun x => ?_⟩
  · -- a sum of operators of rank one
    have h2 (G : Finset ι) : IsCompactOperator
        (∑ i ∈ G, (innerSL 𝕜 (b i)).smulRight (b i) : H →L[𝕜] H) := by
      induction G using Finset.induction_on with
      | empty => exact isCompactOperator_zero
      | insert i G hi ih =>
        rw [Finset.sum_insert hi]
        refine IsCompactOperator.add ?_ ih
        have h3 : IsCompactOperator (id : 𝕜 → 𝕜) :=
          isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance
        exact (h3.comp_clm (innerSL 𝕜 (b i))).clm_comp
          (ContinuousLinearMap.toSpanSingleton 𝕜 (b i))
    exact (h2 F).comp_clm T.graphFst
  · set R : H := ∑ i ∈ F, ⟪b i, (x : H)⟫_𝕜 • b i with hR
    have h2 : (∑ i ∈ F, (innerSL 𝕜 (b i)).smulRight (b i) : H →L[𝕜] H) x = R := by
      simp [hR]
    rw [ContinuousLinearMap.comp_apply, graphFst_toGraph, h2]
    refine le_of_sq_le_sq ?_ (by positivity)
    -- the coordinates of the difference
    have h3 (i : ι) : ‖⟪b i, (x : H) - R⟫_𝕜‖ ^ 2 ≤
        ε ^ 2 * (s i ^ 2 * ‖⟪b i, (x : H)⟫_𝕜‖ ^ 2) := by
      by_cases hi : i ∈ F
      · have : ⟪b i, (x : H) - R⟫_𝕜 = 0 := by
          rw [inner_sub_right, hR, b.orthonormal.inner_right_sum _ hi, sub_self]
        rw [this, norm_zero, zero_pow two_ne_zero]
        positivity
      · have h4 : ⟪b i, R⟫_𝕜 = 0 := by
          rw [hR, inner_sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [inner_smul_right, b.orthonormal.2 (ne_of_mem_of_not_mem hj hi).symm, mul_zero]
        have h5 : ε⁻¹ ≤ |s i| := by
          by_contra h
          exact hi (h1.mem_toFinset.2 h)
        have h6 : 1 ≤ ε ^ 2 * s i ^ 2 := by
          rw [← sq_abs (s i), ← mul_pow]
          refine one_le_pow₀ ?_
          rw [inv_le_iff_one_le_mul₀' hε] at h5
          exact h5
        rw [inner_sub_right, h4, sub_zero, ← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h6
    have h4 := hasSum_le h3 (b.hasSum_norm_inner_sq ((x : H) - R))
      ((hb.hasSum_norm_sq hT x).mul_left (ε ^ 2))
    refine h4.trans ?_
    rw [mul_pow, norm_sq_toGraph]
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)

end IsSingularBasis

/-- A Hilbert basis of eigenvectors of a symmetric operator is a singular basis. -/
theorem IsFormalAdjoint.isSingularBasis {A : H →ₗ.[𝕜] H} (hA : A.IsFormalAdjoint A)
    {l : ι → ℝ} (hb : ∀ i, b i ∈ A.eigenspace (l i : 𝕜)) : A.IsSingularBasis b l := by
  intro i
  obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1 (hb i)
  refine ⟨h1, fun x => ?_⟩
  rw [h2, inner_smul_left, RCLike.conj_ofReal, ← hA ⟨b i, h1⟩ x, h2, inner_smul_left,
    RCLike.conj_ofReal, ← mul_assoc]
  push_cast
  rw [sq]

/-- A singular basis consists of eigenvectors of `T† T`. -/
theorem isSingularBasis_iff_adjointCompSelf [CompleteSpace H] (hd : Dense (T.domain : Set H)) :
    T.IsSingularBasis b s ↔
      ∀ i, b i ∈ T.adjointCompSelf.eigenspace ((s i ^ 2 : ℝ) : 𝕜) := by
  refine forall_congr' fun i => ?_
  rw [mem_eigenspace_iff, mem_graph_adjointCompSelf_iff hd]
  refine exists_congr fun hi => forall_congr' fun x => ?_
  rw [inner_smul_left, RCLike.conj_ofReal]

/-- **Singular vectors.** Let `T` be closed and densely defined, with compact embedding. There is a
Hilbert basis which diagonalises `T† T`, and the singular values `s i ≥ 0` tend to infinity. -/
theorem HasCompactEmbedding.exists_isSingularBasis [CompleteSpace H] [CompleteSpace K]
    (hc : T.HasCompactEmbedding) (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 H) (s : ι → ℝ),
      T.IsSingularBasis b s ∧ (∀ i, 0 ≤ s i) ∧ Tendsto s cofinite atTop := by
  obtain ⟨ι, b, l, hb, hl⟩ := (isSelfAdjoint_adjointCompSelf hT hd).exists_hilbertBasis_eigenvectors
    ((hasCompactEmbedding_adjointCompSelf_iff hT hd).2 hc)
  have h0 (i : ι) : 0 ≤ l i := by
    obtain ⟨h1, h2⟩ := (mem_graph_adjointCompSelf_iff hd).1 (mem_eigenspace_iff.1 (hb i))
    have h3 := h2 ⟨b i, h1⟩
    rw [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1] at h3
    have h4 : ‖T ⟨b i, h1⟩‖ ^ 2 = l i * 1 ^ 2 := by exact_mod_cast h3
    rw [one_pow, mul_one] at h4
    exact h4 ▸ sq_nonneg _
  refine ⟨ι, b, fun i => √(l i), ?_, fun i => Real.sqrt_nonneg _, ?_⟩
  · rw [isSingularBasis_iff_adjointCompSelf hd]
    intro i
    rw [Real.sq_sqrt (h0 i)]
    exact hb i
  · refine Real.tendsto_sqrt_atTop.comp (hl.congr fun i => abs_of_nonneg (h0 i))

end singular

/-! ### The spectrum -/

section spectrum

variable [CompleteSpace H] {ι : Type*} {A : H →ₗ.[𝕜] H} {b : HilbertBasis ι 𝕜 H} {l : ι → ℝ}

omit [CompleteSpace H] in
theorem inner_eigenvector_apply (hA : A.IsFormalAdjoint A)
    (hb : ∀ i, b i ∈ A.eigenspace (l i : 𝕜)) (i : ι) (x : A.domain) :
    ⟪b i, A x⟫_𝕜 = l i * ⟪b i, (x : H)⟫_𝕜 := by
  obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1 (hb i)
  rw [← hA ⟨b i, h1⟩ x, h2, inner_smul_left, RCLike.conj_ofReal]

/-- The complement of the resolvent set of a self-adjoint operator with a basis of eigenvectors,
whose eigenvalues tend to infinity, is the set of the eigenvalues. -/
theorem compl_resolventSet_eq_range (hA : IsSelfAdjoint A)
    (hb : ∀ i, b i ∈ A.eigenspace (l i : 𝕜)) (hl : Tendsto (fun i => |l i|) cofinite atTop) :
    A.resolventSetᶜ = Set.range fun i => (l i : 𝕜) := by
  have hcl := hA.isClosed
  have hsym : A.IsFormalAdjoint A := by
    have := adjoint_isFormalAdjoint hA.dense_domain
    rwa [isSelfAdjoint_def.1 hA] at this
  have hsb := hsym.isSingularBasis hb
  have happly (z : 𝕜) (x : H) (hx : x ∈ A.domain) :
      (z • LinearMap.id (R := 𝕜) (M := H) +ᵥ -A) ⟨x, hx⟩ = z • x - A ⟨x, hx⟩ :=
    (sub_eq_add_neg _ _).symm
  ext z
  rw [Set.mem_compl_iff, mem_resolventSet_iff, Set.mem_range]
  constructor
  · intro h
    by_contra! hz
    refine h ⟨?_, ?_⟩
    · -- injective
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rw [happly, happly] at hxy
      refine Subtype.ext (b.repr.injective (lp.ext (funext fun i => ?_)))
      rw [b.repr_apply_apply, b.repr_apply_apply]
      have h1 := congrArg (fun w => ⟪b i, w⟫_𝕜) hxy
      simp only [inner_sub_right, inner_smul_right, inner_eigenvector_apply hsym hb,
        ← sub_mul] at h1
      exact mul_left_cancel₀ (sub_ne_zero.2 (hz i).symm) h1
    · -- surjective
      intro y
      set c : ι → 𝕜 := fun i => (z - l i)⁻¹ * ⟪b i, y⟫_𝕜 with hc
      have h1 : ∀ᶠ i in cofinite, ‖(1 + l i ^ 2) * ‖c i‖ ^ 2‖ ≤ 8 * ‖⟪b i, y⟫_𝕜‖ ^ 2 := by
        filter_upwards [hl.eventually_ge_atTop (2 * ‖z‖ + 1)] with i hi
        have h2 : |l i| / 2 ≤ ‖z - l i‖ := by
          have := norm_sub_norm_le (l i : 𝕜) z
          rw [RCLike.norm_ofReal, norm_sub_rev] at this
          linarith [norm_nonneg z]
        have h3 : 1 ≤ |l i| := by linarith [norm_nonneg z]
        have h4 : 0 < ‖z - l i‖ := by linarith
        have h5 : 1 + l i ^ 2 ≤ 8 * ‖z - l i‖ ^ 2 := by
          rw [← sq_abs (l i)]
          nlinarith
        rw [Real.norm_of_nonneg (by positivity), hc]
        simp only [norm_mul, norm_inv, mul_pow, inv_pow]
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h2 : Summable fun i => (1 + l i ^ 2) * ‖c i‖ ^ 2 :=
        Summable.of_norm_bounded_eventually ((b.summable_norm_inner_sq y).mul_left 8) h1
      have h3 : Memℓp c 2 := memℓp_gen (by
        refine h2.of_nonneg_of_le (fun i => by positivity) fun i => ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
        exact le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (l i)]))
      set x : H := b.repr.symm ⟨c, h3⟩ with hx
      have h4 (i : ι) : ⟪b i, x⟫_𝕜 = c i := by
        rw [← b.repr_apply_apply, hx, LinearIsometryEquiv.apply_symm_apply]
        rfl
      have h5 : x ∈ A.domain := by
        rw [hsb.mem_domain_iff_summable hcl]
        refine h2.of_nonneg_of_le (fun i => by positivity) fun i => ?_
        rw [h4]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine ⟨⟨x, h5⟩, ?_⟩
      rw [happly]
      refine b.repr.injective (lp.ext (funext fun i => ?_))
      rw [b.repr_apply_apply, b.repr_apply_apply, inner_sub_right, inner_smul_right,
        inner_eigenvector_apply hsym hb, h4, ← sub_mul, hc]
      exact mul_inv_cancel_left₀ (sub_ne_zero.2 (hz i).symm) _
  · rintro ⟨i, rfl⟩ h
    obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1 (hb i)
    have h3 := h.1 (a₁ := ⟨b i, h1⟩) (a₂ := 0) (by
      rw [happly, h2, sub_self]
      exact (LinearPMap.map_zero _).symm)
    exact b.orthonormal.ne_zero i (congrArg Subtype.val h3)

end spectrum

end LinearPMap
