/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamHodge
import Geomlib.Hodge.Eigenforms
import Geomlib.Hodge.LocalCompactness
import Geomlib.Operators.EigenBasis

/-!
# The theorem of Hodge for smooth forms, and the eigenvalues of the Hodge Laplacian

## Main statements

* `DeRhamCohomology.existsUnique_harmonic`: **on a compact manifold with a smooth metric every class
  of the de Rham cohomology contains exactly one smooth form `s` with `ds = 0` and `δs = 0`.**
* `LpForm.exists_hilbertBasis_smooth`, `LpForm.exists_hilbertBasis_smooth_zero`: on a compact
  manifold with a smooth metric, `L²` has an orthonormal basis of smooth eigenforms.
* `LinearPMap.IsFormalAdjoint.eigenspace_eq_span`: for an orthonormal basis of eigenvectors `b i`
  with eigenvalues `l i` which tend to infinity, the eigenspace of `c` is spanned by the vectors
  `b i` with `l i = c`; `LinearPMap.IsFormalAdjoint.finrank_eigenspace`: its dimension is the number
  of these `i`. For `c = 0` this is `LpForm.finrank_harmonic_eq_card`: the number of `i` with
  `l i = 0` is the dimension of the space of harmonic forms.
* `LpForm.hodgeLaplacian_smul_of_extDeriv`, `LpForm.hodgeLaplacian_smul_of_codiff`: `d` and `δ` map
  eigenforms to eigenforms with the same eigenvalue. The manifold is arbitrary.
* `LpForm.exists_subseq_tendsto_of_closed_of_coclosed`: **a sequence of closed and coclosed forms on
  an open set `O` which is bounded in `L²(O)` has a subsequence that converges in `L²` on every
  compact subset of `O`**, and the limit is smooth, closed and coclosed. There is no condition at
  the boundary of `O`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal LinearPMap InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Multiplicities -/

namespace LinearPMap

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {T : X →ₗ.[𝕜] X} {ι : Type*} {b : HilbertBasis ι 𝕜 X} {l : ι → ℝ}

private theorem finite_setOf_eq (hl : Tendsto l cofinite atTop) (c : ℝ) : {i | l i = c}.Finite :=
  (eventually_cofinite.1 (hl.eventually (eventually_gt_atTop c))).subset
    fun _ (hi : _ = c) h => absurd hi h.ne'

/-- **Eigenspaces and orthonormal bases.** Let `b` be an orthonormal basis of eigenvectors of a
symmetric operator, with eigenvalues `l i` that tend to infinity. The eigenspace of `c` is spanned
by the `b i` with `l i = c`. -/
theorem IsFormalAdjoint.eigenspace_eq_span (hT : T.IsFormalAdjoint T)
    (hb : ∀ i, b i ∈ T.eigenspace (l i : 𝕜)) (hl : Tendsto l cofinite atTop) (c : ℝ) :
    T.eigenspace (c : 𝕜) = Submodule.span 𝕜 (b '' {i | l i = c}) := by
  have h1 := finite_setOf_eq hl c
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have h2 (i : ι) (hi : l i ≠ c) : ⟪b i, x⟫_𝕜 = 0 :=
      hT.orthogonalFamily_eigenspace hi ⟨b i, hb i⟩ ⟨x, hx⟩
    have h3 : HasSum (fun i => b.repr x i • b i) (∑ i ∈ h1.toFinset, b.repr x i • b i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        rw [b.repr_apply_apply, h2 i fun h => hi (h1.mem_toFinset.2 h), zero_smul]
    rw [(b.hasSum_repr x).unique h3]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, h1.mem_toFinset.1 hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact (show l i = c from hi) ▸ hb i

/-- **The multiplicity of an eigenvalue** is the number of the vectors of an orthonormal basis of
eigenvectors that belong to it. -/
theorem IsFormalAdjoint.finrank_eigenspace (hT : T.IsFormalAdjoint T)
    (hb : ∀ i, b i ∈ T.eigenspace (l i : 𝕜)) (hl : Tendsto l cofinite atTop) (c : ℝ) :
    finrank 𝕜 (T.eigenspace (c : 𝕜)) = Nat.card {i | l i = c} := by
  have := (finite_setOf_eq hl c).fintype
  have h1 := finrank_span_eq_card (b.orthonormal.linearIndependent.comp
    (Subtype.val : {i | l i = c} → ι) Subtype.val_injective)
  rw [hT.eigenspace_eq_span hb hl, Nat.card_eq_fintype_card, ← h1, image_eq_range]
  rfl

/-- **The dimension of the kernel** of a self-adjoint operator is the number of the vectors of an
orthonormal basis of eigenvectors whose eigenvalue is zero. -/
theorem finrank_ker_eq_card [CompleteSpace X] (hT : IsSelfAdjoint T)
    (hb : ∀ i, (b i, (l i : 𝕜) • b i) ∈ T.graph) (hl : Tendsto l cofinite atTop) :
    finrank 𝕜 T.ker = Nat.card {i | l i = 0} := by
  have h1 := adjoint_isFormalAdjoint hT.dense_domain
  rw [isSelfAdjoint_def.1 hT] at h1
  have h2 := h1.finrank_eigenspace hb hl 0
  rwa [RCLike.ofReal_zero, eigenspace_zero] at h2

/-! ### The maps between the eigenspaces of a Hilbert complex -/

section complex

variable {H₀ H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃]
  {A : H₀ →ₗ.[𝕜] H₁} {B : H₁ →ₗ.[𝕜] H₂} {C : H₂ →ₗ.[𝕜] H₃} {c : 𝕜}

omit [CompleteSpace H₂] in
private theorem mem_graph_adjoint_zero (hA : Dense (A.domain : Set H₀))
    (hB : Dense (B.domain : Set H₁)) (hAB : ∀ x, A x ∈ B.ker) {x : H₁} {y : H₂}
    (h : (y, x) ∈ B†.graph) : (x, (0 : H₀)) ∈ A†.graph := by
  obtain ⟨v, rfl, rfl⟩ := (mem_graph_iff _).1 h
  refine mem_ker_iff_mem_graph.1 ((mem_ker_adjoint_iff hA).2 fun u => ?_)
  obtain ⟨w, hw, hw'⟩ := mem_ker_iff.1 (hAB u)
  rw [hw, adjoint_isFormalAdjoint hB v w, hw', inner_zero_right]

/-- Let `A`, `B`, `C` be closed, densely defined operators with `B A = 0` and `C B = 0`. If `x` is
an eigenvector of `A A† + B† B`, then `B x` is an eigenvector of `B B† + C† C` with the same
eigenvalue, or zero. -/
theorem mem_graph_hodgeLaplacian_smul_of_mem_graph (hA : Dense (A.domain : Set H₀))
    (hA' : A.IsClosed) (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed)
    (hC : Dense (C.domain : Set H₂)) (hC' : C.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    (hBC : ∀ x, B x ∈ C.ker) {x : H₁} {y : H₂} (hx : (x, c • x) ∈ (hodgeLaplacian A B).graph)
    (hxy : (x, y) ∈ B.graph) : (y, c • y) ∈ (hodgeLaplacian B C).graph := by
  obtain ⟨y', w, z₁, z₂, h1, -, h3, h4, h5⟩ :=
    (mem_graph_hodgeLaplacian_iff hA hA' hB hB' hAB).1 hx
  obtain rfl : y = y' := B.mem_graph_snd_inj h1 hxy rfl ▸ rfl
  have h6 : (y, (0 : H₃)) ∈ C.graph := by
    obtain ⟨u, -, rfl⟩ := (mem_graph_iff _).1 hxy
    exact mem_ker_iff_mem_graph.1 (hBC u)
  have h7 : (z₂, (0 : H₂)) ∈ B.graph := by
    obtain ⟨u, -, rfl⟩ := (mem_graph_iff _).1 h4
    exact mem_ker_iff_mem_graph.1 (hAB u)
  have h8 : (z₁, c • y) ∈ B.graph := by
    have h := B.graph.sub_mem (B.graph.smul_mem c hxy) h7
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero, h5, add_sub_cancel_right] at h
  exact (mem_graph_hodgeLaplacian_iff hB hB' hC hC' hBC).2
    ⟨0, z₁, 0, c • y, h6, h3, C†.graph.zero_mem, h8, (zero_add _).symm⟩

/-- Let `A`, `B`, `C` be closed, densely defined operators with `B A = 0` and `C B = 0`. If `y` is
an eigenvector of `B B† + C† C`, then `B† y` is an eigenvector of `A A† + B† B` with the same
eigenvalue, or zero. -/
theorem mem_graph_hodgeLaplacian_smul_of_adjoint (hA : Dense (A.domain : Set H₀))
    (hA' : A.IsClosed) (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed)
    (hC : Dense (C.domain : Set H₂)) (hC' : C.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    (hBC : ∀ x, B x ∈ C.ker) {x : H₁} {y : H₂} (hy : (y, c • y) ∈ (hodgeLaplacian B C).graph)
    (hyx : (y, x) ∈ B†.graph) : (x, c • x) ∈ (hodgeLaplacian A B).graph := by
  obtain ⟨y', w, z₁, z₂, -, h2, h3, h4, h5⟩ :=
    (mem_graph_hodgeLaplacian_iff hB hB' hC hC' hBC).1 hy
  obtain rfl : x = w := B†.mem_graph_snd_inj h2 hyx rfl ▸ rfl
  have h7 := mem_graph_adjoint_zero hB hC hBC h3
  have h8 : (z₂, c • x) ∈ B†.graph := by
    have h := B†.graph.sub_mem (B†.graph.smul_mem c hyx) h7
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero, h5, add_sub_cancel_left] at h
  exact (mem_graph_hodgeLaplacian_iff hA hA' hB hB' hAB).2
    ⟨z₂, 0, c • x, 0, h4, mem_graph_adjoint_zero hA hB hAB hyx, h8, A.graph.zero_mem,
      (add_zero _).symm⟩

end complex

end LinearPMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {O : Set M} {μ : Measure M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {c : 𝕜}

namespace LpForm

/-! ### The exterior derivative of an eigenform -/

section eigen

variable [CompleteSpace F]

/-- **The exterior derivative of an eigenform is an eigenform with the same eigenvalue**, in
positive degree. No compactness is needed. -/
theorem hodgeLaplacian_smul_of_extDeriv (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F (n + 1) 2 μ}
    {v : LpForm I F (n + 2) 2 μ} (hu : (u, c • u) ∈ (LinearPMap.hodgeLaplacian
      (extDeriv I F n 2 μ O 𝕜) (extDeriv I F (n + 1) 2 μ O 𝕜)).graph)
    (huv : (u, v) ∈ (extDeriv I F (n + 1) 2 μ O 𝕜).graph) :
    (v, c • v) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F (n + 1) 2 μ O 𝕜)
      (extDeriv I F (n + 2) 2 μ O 𝕜)).graph :=
  LinearPMap.mem_graph_hodgeLaplacian_smul_of_mem_graph (A := extDeriv I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (C := extDeriv I F (n + 2) 2 μ O 𝕜)
    (dense_domain_extDeriv hμ (by simp))
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (extDeriv_mem_ker_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) hu huv

/-- **The exterior derivative of an eigenfunction is an eigenform with the same eigenvalue.** -/
theorem hodgeLaplacian_smul_of_extDeriv_zero (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F 0 2 μ}
    {v : LpForm I F 1 2 μ} (hu : (u, c • u) ∈ (extDeriv I F 0 2 μ O 𝕜).adjointCompSelf.graph)
    (huv : (u, v) ∈ (extDeriv I F 0 2 μ O 𝕜).graph) :
    (v, c • v) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F 0 2 μ O 𝕜)
      (extDeriv I F 1 2 μ O 𝕜)).graph := by
  obtain ⟨a, h1, h2⟩ := LinearPMap.mem_graph_adjointCompSelf_iff_exists.1 hu
  obtain rfl : v = a := (extDeriv I F 0 2 μ O 𝕜).mem_graph_snd_inj h1 huv rfl ▸ rfl
  have h3 : (v, (0 : LpForm I F 2 2 μ)) ∈ (extDeriv I F 1 2 μ O 𝕜).graph := by
    obtain ⟨y, -, rfl⟩ := (LinearPMap.mem_graph_iff _).1 huv
    exact LinearPMap.mem_ker_iff_mem_graph.1 (extDeriv_mem_ker_extDeriv hμ y)
  exact (LinearPMap.mem_graph_hodgeLaplacian_iff (A := extDeriv I F 0 2 μ O 𝕜)
    (B := extDeriv I F 1 2 μ O 𝕜) (dense_domain_extDeriv hμ (by simp))
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ)).2 ⟨0, c • u, 0, c • v, h3, h2, Submodule.zero_mem _,
      Submodule.smul_mem _ c huv, (zero_add _).symm⟩

/-- **The codifferential of an eigenform is an eigenform with the same eigenvalue**, in degree at
least 2. No compactness is needed. -/
theorem hodgeLaplacian_smul_of_codiff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F (n + 1) 2 μ}
    {v : LpForm I F (n + 2) 2 μ} (hv : (v, c • v) ∈ (LinearPMap.hodgeLaplacian
      (extDeriv I F (n + 1) 2 μ O 𝕜) (extDeriv I F (n + 2) 2 μ O 𝕜)).graph)
    (hvu : (v, u) ∈ (codiff I F (n + 1) μ O 𝕜).graph) :
    (u, c • u) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ O 𝕜)
      (extDeriv I F (n + 1) 2 μ O 𝕜)).graph :=
  LinearPMap.mem_graph_hodgeLaplacian_smul_of_adjoint (A := extDeriv I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (C := extDeriv I F (n + 2) 2 μ O 𝕜)
    (dense_domain_extDeriv hμ (by simp))
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (extDeriv_mem_ker_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) hv hvu

/-- **The codifferential of an eigenform of degree 1 is an eigenfunction with the same
eigenvalue.** -/
theorem hodgeLaplacian_smul_of_codiff_zero (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F 0 2 μ}
    {v : LpForm I F 1 2 μ} (hv : (v, c • v) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F 0 2 μ O 𝕜)
      (extDeriv I F 1 2 μ O 𝕜)).graph) (hvu : (v, u) ∈ (codiff I F 0 μ O 𝕜).graph) :
    (u, c • u) ∈ (extDeriv I F 0 2 μ O 𝕜).adjointCompSelf.graph := by
  obtain ⟨a, w, z₁, z₂, -, h2, h3, h4, h5⟩ := (LinearPMap.mem_graph_hodgeLaplacian_iff
    (A := extDeriv I F 0 2 μ O 𝕜) (B := extDeriv I F 1 2 μ O 𝕜) (dense_domain_extDeriv hμ (by simp))
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ)).1 hv
  obtain rfl : u = w := (codiff I F 0 μ O 𝕜).mem_graph_snd_inj h2 hvu rfl ▸ rfl
  have h6 : (z₁, (0 : LpForm I F 0 2 μ)) ∈ (codiff I F 0 μ O 𝕜).graph := by
    obtain ⟨y, -, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h3
    exact LinearPMap.mem_ker_iff_mem_graph.1 (codiff_mem_ker_codiff hμ y)
  refine LinearPMap.mem_graph_adjointCompSelf_iff_exists.2 ⟨z₂, h4, ?_⟩
  have h := Submodule.sub_mem _ (Submodule.smul_mem _ c hvu) h6
  rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero, h5, add_sub_cancel_left] at h

/-- **The number of the eigenforms with eigenvalue zero is the dimension of the space of harmonic
forms**, for an orthonormal basis `b` of eigenforms with eigenvalues `l i` that tend to infinity, in
positive degree. -/
theorem finrank_harmonic_eq_card (hμ : IsLocallyHaarOn I O μ) {ι : Type*}
    {b : HilbertBasis ι 𝕜 (LpForm I F (n + 1) 2 μ)} {l : ι → ℝ}
    (hb : ∀ i, (b i, (l i : 𝕜) • b i) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ O 𝕜)
      (extDeriv I F (n + 1) 2 μ O 𝕜)).graph) (hl : Tendsto l cofinite atTop) :
    finrank 𝕜 (harmonic I F μ O 𝕜 (n + 1)) = Nat.card {i | l i = 0} := by
  rw [harmonic_succ, ← ker_hodgeLaplacian hμ]
  have h1 := isSelfAdjoint_hodgeLaplacian (F := F) (𝕜 := 𝕜) (n := n) hμ
  exact LinearPMap.finrank_ker_eq_card h1 hb hl

/-- **The number of the eigenfunctions with eigenvalue zero** in an orthonormal basis is the
dimension of the space of harmonic functions, which are the locally constant functions in `L²`. -/
theorem finrank_harmonic_zero_eq_card (hμ : IsLocallyHaarOn I O μ) {ι : Type*}
    {b : HilbertBasis ι 𝕜 (LpForm I F 0 2 μ)} {l : ι → ℝ}
    (hb : ∀ i, (b i, (l i : 𝕜) • b i) ∈ (extDeriv I F 0 2 μ O 𝕜).adjointCompSelf.graph)
    (hl : Tendsto l cofinite atTop) :
    finrank 𝕜 (harmonic I F μ O 𝕜 0) = Nat.card {i | l i = 0} := by
  have h1 := isSelfAdjoint_adjointCompSelf_extDeriv (F := F) (𝕜 := 𝕜) (n := 0) hμ
  have h2 := LinearPMap.ker_adjointCompSelf (T := extDeriv I F 0 2 μ O 𝕜)
    (dense_domain_extDeriv hμ (by simp))
  rw [harmonic_zero, ← h2]
  exact LinearPMap.finrank_ker_eq_card h1 hb hl

end eigen

/-! ### Smooth eigenforms on a compact manifold -/

section compact

variable [CompactSpace M] [FiniteDimensional 𝕜 F] [FiniteDimensional ℝ F]

/-- **On a compact manifold with a smooth metric `L²` has an orthonormal basis of smooth
eigenforms** of the Hodge Laplacian, in positive degree. The eigenvalues `l i ≥ 0` tend to infinity;
by `LpForm.finrank_harmonic_eq_card` the number of `i` with `l i = 0` is the dimension of the space
of harmonic forms. -/
theorem exists_hilbertBasis_smooth (hg : IsContDiffMetric I M ∞) (n : ℕ) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 (LpForm I F (n + 1) 2 (riemannianVolume I M))) (l : ι → ℝ)
      (s : ι → ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F),
      (∀ i, 0 ≤ l i) ∧ Tendsto l cofinite atTop ∧
      (∀ i, (b i, (l i : 𝕜) • b i) ∈ (LinearPMap.hodgeLaplacian
        (extDeriv I F n 2 (riemannianVolume I M) univ 𝕜)
        (extDeriv I F (n + 1) 2 (riemannianVolume I M) univ 𝕜)).graph) ∧
      (∀ i, ContMDiffFormOn I ∞ (s i) univ) ∧ (∀ i, ∀ᵐ x ∂riemannianVolume I M, b i x = s i x) ∧
      ∀ i x, mcodiff I (mextDeriv I (s i)) x + mextDeriv I (mcodiff I (s i)) x =
        (l i : 𝕜) • s i x := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨ι, b, l, h1, h2, h3⟩ := exists_hilbertBasis_hodgeLaplacian (F := F) (𝕜 := 𝕜)
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) n
  choose s hs h4 h5 using fun i => exists_contMDiffFormOn_of_hodgeLaplacian_eq_smul hg isOpen_univ
    Measure.restrict_univ (h2 i)
  exact ⟨ι, b, l, s, h1, h3, h2, hs, fun i => (h4 i).mono fun x hx => hx trivial,
    fun i x => h5 i x trivial⟩

/-- **On a compact manifold with a smooth metric `L²` has an orthonormal basis of smooth
eigenfunctions** of the Laplacian `δd`. -/
theorem exists_hilbertBasis_smooth_zero (hg : IsContDiffMetric I M ∞) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 (LpForm I F 0 2 (riemannianVolume I M))) (l : ι → ℝ)
      (s : ι → ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F),
      (∀ i, 0 ≤ l i) ∧ Tendsto l cofinite atTop ∧
      (∀ i, (b i, (l i : 𝕜) • b i) ∈
        (extDeriv I F 0 2 (riemannianVolume I M) univ 𝕜).adjointCompSelf.graph) ∧
      (∀ i, ContMDiffFormOn I ∞ (s i) univ) ∧ (∀ i, ∀ᵐ x ∂riemannianVolume I M, b i x = s i x) ∧
      ∀ i x, mcodiff I (mextDeriv I (s i)) x = (l i : 𝕜) • s i x := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨ι, b, l, h1, h2, h3⟩ := exists_hilbertBasis_adjointCompSelf (F := F) (𝕜 := 𝕜)
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
  choose s hs h4 h5 using fun i => exists_contMDiffFormOn_of_adjointCompSelf_eq_smul hg isOpen_univ
    Measure.restrict_univ (h2 i)
  exact ⟨ι, b, l, s, h1, h3, h2, hs, fun i => (h4 i).mono fun x hx => hx trivial,
    fun i x => h5 i x trivial⟩

end compact

/-! ### Compactness for closed and coclosed forms on an open set -/

/-- **Local compactness for harmonic forms.** Let the metric be smooth, and let `h j` be a bounded
sequence in `L²(O)` of weakly closed and coclosed forms of positive degree on the open set `O`. A
subsequence converges in `L²(K)` for every compact subset `K` of `O`, and the limit `s` is smooth on
`O` with `ds = 0` and `δs = 0`. There is no condition at the boundary of `O`. -/
theorem exists_subseq_tendsto_of_closed_of_coclosed [FiniteDimensional ℝ F]
    (hg : IsContDiffMetric I M ∞) (hO : IsOpen O)
    {h : ℕ → LpForm I F (n + 1) 2 ((riemannianVolume I M).restrict O)} {C : ℝ}
    (hC : ∀ j, ‖h j‖ ≤ C) (hd : ∀ j, MHasWeakExtDeriv I O (h j) fun _ => 0)
    (hδ : ∀ j, MHasWeakCodiff I O (riemannianVolume I M) (h j) fun _ => 0) :
    ∃ (s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) (φ : ℕ → ℕ), StrictMono φ ∧
      ContMDiffFormOn I ∞ s O ∧ (∀ x ∈ O, mextDeriv I s x = 0) ∧ (∀ x ∈ O, mcodiff I s x = 0) ∧
        ∀ K ⊆ O, IsCompact K → Tendsto (fun j => eLpNorm (fun x => formNorm (h (φ j) x - s x)) 2
          ((riemannianVolume I M).restrict K)) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hL (w : LpForm I F (n + 1) 2 (riemannianVolume I M)) :
      LocMemLpFormOn I w 2 (riemannianVolume I M) O := w.memLpForm.locMemLpFormOn O
  have hz (m : ℕ) : LocBoundedFormOn I (fun (_ : ℕ) x => (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] F)) 2
      (riemannianVolume I M) O := ⟨fun _ => .zero, fun K _ _ => ⟨0, fun _ => by simp⟩⟩
  -- extension by zero
  have h1 (j : ℕ) : ∃ u : LpForm I F (n + 1) 2 (riemannianVolume I M), ‖u‖ ≤ C ∧
      ∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = h j x := by
    have h2 : MemLpForm I (fun x => O.indicator (fun _ => (1 : ℝ)) x • h j x) 2
        (riemannianVolume I M) := by
      suffices h3 : MemLpForm I (fun x => O.indicator (fun _ => (1 : ℝ)) x • h j x) 2
          ((riemannianVolume I M).restrict O + (riemannianVolume I M).restrict Oᶜ) by
        rwa [Measure.restrict_add_restrict_compl hO.measurableSet] at h3
      refine ((h j).memLpForm.congr_ae ?_).add_measure (MemLpForm.zero.congr_ae ?_)
      · refine (ae_restrict_iff' hO.measurableSet).2 (.of_forall fun x hx => ?_)
        rw [indicator_of_mem hx, one_smul]
      · refine (ae_restrict_iff' hO.measurableSet.compl).2 (.of_forall fun x hx => ?_)
        rw [indicator_of_notMem hx, zero_smul]
    refine ⟨h2.toLp, (hC j).trans' (le_of_eq ?_), (coeFn_toLp h2).mono fun x hx hxO => ?_⟩
    · rw [norm_toLp h2, norm_def, ← eLpNorm_indicator_eq_eLpNorm_restrict
        hO.measurableSet.nullMeasurableSet]
      refine congrArg _ (eLpNorm_congr_ae (.of_forall fun x => ?_))
      by_cases hx : x ∈ O
      · simp only [indicator_of_mem hx, one_smul]
      · simp only [indicator_of_notMem hx, zero_smul, formNorm_zero]
    · rw [hx, indicator_of_mem hxO, one_smul]
  choose u hu huh using h1
  have hd' (j : ℕ) : MHasWeakExtDeriv I O (u j) fun _ => 0 :=
    (hd j).congr_ae hμ (subset_univ O) ((huh j).mono fun x hx hxO => (hx hxO).symm)
      (.of_forall fun _ _ => rfl)
  have hδ' (j : ℕ) : MHasWeakCodiff I O (riemannianVolume I M) (u j) fun _ => 0 :=
    (hδ j).congr_ae ((huh j).mono fun x hx hxO => (hx hxO).symm) (.of_forall fun _ _ => rfl)
  obtain ⟨u₀, φ, hφ, hw, hK, -, -⟩ := exists_subseq_tendsto_eLpNorm_restrict ℝ hμ hO hu hd'
    (hz _) hδ' (hz _)
  -- the limit is closed and coclosed on `O`
  have h3 : MHasWeakCodiff I O (riemannianVolume I M) u₀ fun _ => 0 := by
    have h4 := (u₀.memLpForm.locMemLpFormOn univ).mono_exponent hμ one_le_two
    refine ⟨hO, h4.mono (subset_univ O), .zero, fun α hα => ?_⟩
    have hβ := (IsTestForm.mextDeriv
      ⟨hα.contMDiffFormOn, hα.hasCompactFormSupport, subset_univ _⟩).memLpForm hμ 2
    simp only [formInner_zero_right, integral_zero]
    have h4 (w : LpForm I F (n + 1) 2 (riemannianVolume I M)) : ⟪hβ.toLp, w⟫_ℝ =
        ∫ x, formInner ℝ (mextDeriv I α x) (w x) ∂riemannianVolume I M := by
      rw [inner_def]
      exact integral_congr_ae ((coeFn_toLp hβ).mono fun x hx => by beta_reduce; rw [hx])
    have h5 (j : ℕ) : ⟪hβ.toLp, u (φ j)⟫_ℝ = 0 := by
      rw [h4, (hδ' (φ j)).integral_eq α hα]
      simp only [formInner_zero_right, integral_zero]
    rw [← h4]
    refine tendsto_nhds_unique (hw hβ.toLp) ?_
    simp only [h5]
    exact tendsto_const_nhds
  have h4 : MHasWeakExtDeriv I O u₀ fun _ => 0 := by
    refine (mhasWeakExtDeriv_iff_forall_codiff ℝ hμ hO (hL u₀) .zero).2 fun ψ hψ ζ hζ => ?_
    have h4 (j : ℕ) := (mhasWeakExtDeriv_iff_forall_codiff ℝ hμ hO (hL (u (φ j))) .zero).1
      (hd' (φ j)) ψ hψ ζ hζ
    simp only [formInner_zero_left, integral_zero, ← inner_def] at h4 ⊢
    refine tendsto_nhds_unique (f := fun j => ⟪u (φ j), ζ⟫_ℝ) (l := atTop) ?_ ?_
    · simpa only [real_inner_comm] using hw ζ
    · simp only [h4]
      exact tendsto_const_nhds
  obtain ⟨s, hs, h5, h6, h7⟩ := h4.exists_contMDiffFormOn_of_codiff h3 hg
    (hL u₀) .zero .zero
  refine ⟨s, φ, hφ, hs, h6, h7, fun K hKO hKc => (hK K hKO hKc).congr fun j => ?_⟩
  refine eLpNorm_congr_ae ((ae_restrict_iff' hKc.measurableSet).2 ?_)
  filter_upwards [huh (φ j), h5] with x h8 h9 hx
  rw [h8 (hKO hx), h9 (hKO hx)]

end LpForm

/-! ### The harmonic form in a class -/

/-- **The theorem of Hodge**: on a compact manifold with a smooth metric every class of the de Rham
cohomology, in positive degree, contains exactly one smooth form `s` with `ds = 0` and `δs = 0`. -/
theorem DeRhamCohomology.existsUnique_harmonic [CompactSpace M] [FiniteDimensional ℝ F]
    (hg : IsContDiffMetric I M ∞) (c : DeRhamCohomology I M F (n + 1) 𝕜) :
    ∃! s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, (∀ x, mcodiff I s x = 0) ∧
      ∃ (h : ContMDiffFormOn I ∞ s univ) (h' : mextDeriv I s = 0),
        DeRhamCohomology.of 𝕜 h h' = c := by
  have := FiniteDimensional.completeSpace ℝ F
  have : FiniteDimensional 𝕜 F := Module.Finite.of_restrictScalars_finite ℝ 𝕜 F
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨ω, h1, h2, rfl⟩ := DeRhamCohomology.exists_of_eq c
  obtain ⟨s, v, h3, h4, h5, h6, h7⟩ := h1.exists_harmonic_add_mextDeriv (fun x => congrFun h2 x) hg
  have e0 : DeRhamCohomology.of 𝕜 h1 h2 = DeRhamCohomology.of 𝕜 h3 (funext h4) :=
    DeRhamCohomology.of_eq_of_iff.2 ⟨v, h6, funext h7⟩
  refine ⟨s, ⟨h5, h3, funext h4, e0.symm⟩, ?_⟩
  rintro t ⟨ht1, ht, ht2, ht3⟩
  -- two smooth harmonic forms in one class have the same image under the isomorphism
  have hL {w : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hw : ContMDiffFormOn I ∞ w univ) :
      MemLpForm I w 2 (riemannianVolume I M) :=
    ContMDiffFormOn.memLpForm_of_compactSpace (hw.of_le (by simp)) 2
  have hH {w : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hw : ContMDiffFormOn I ∞ w univ)
      (h0 : ∀ x, mextDeriv I w x = 0) (h0' : ∀ x, mcodiff I w x = 0) :
      (hL hw).toLp ∈ LpForm.harmonic I F (riemannianVolume I M) univ 𝕜 (n + 1) :=
    LpForm.toLp_mem_harmonic_succ hasSmallCutoffs_of_compactSpace (hg.of_le (by simp))
      (hw.of_le (by simp)) (hL hw) h0 h0'
  have e1 := DeRhamCohomology.equivHarmonic_of hμ h3 (funext h4) (hL h3) (hH h3 h4 h5)
  have e2 := DeRhamCohomology.equivHarmonic_of hμ ht ht2 (hL ht)
    (hH ht (fun x => congrFun ht2 x) ht1)
  rw [ht3, e0] at e2
  have e3 := (MemLpForm.toLp_eq_toLp_iff _ _).1 (congrArg Subtype.val (e2.symm.trans e1))
  exact funext fun x => (ht.of_le (by simp)).eqOn_of_ae_eq (h3.of_le (by simp)) hμ isOpen_univ
    subset_rfl (e3.mono fun _ h _ => h) x trivial
