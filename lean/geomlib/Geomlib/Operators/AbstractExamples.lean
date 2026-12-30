/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Diagonal
import Geomlib.Operators.FirstOrderExamples
import Geomlib.Operators.LowEnergy
import Geomlib.Operators.Supercharge

/-!
# Sums with bounded operators and sectors: small eigenvalues and the index

This file applies the abstract theorems on the number of small eigenvalues and on the index to two
situations, and then to the operator `D = d/dx + x` on `L²(ℝ)`.

* **Sums with bounded operators.** Let `T` be closed with compact embedding, and let `A n` be
  bounded operators which converge to zero in norm. Then `T + A n` has eventually exactly
  `dim ker T` eigenvalues below some `E > 0`. If `T T† ≥ δ²` and `‖B‖ < δ`, then `T + B` has exactly
  `index T` eigenvalues below `(δ - ‖B‖)²`.
* **Sectors.** If `M`, `N` reduce `T` and contain the kernels of `T` and `T†`, then the index of the
  part of `T` in this sector is the index of `T`; the same for the super-index of the supercharge
  of `T`.

## Main statements

* `LinearPMap.exists_eventually_count_vadd_eq`, `LinearPMap.count_vadd_eq_index`.
* `FirstOrder.count_vadd_oscillator`: if `‖B‖ < √2`, then `d/dx + x + B` has the index `1`, and
  exactly one eigenvalue below `(√2 - ‖B‖)²`.
* `LinearPMap.Reduces.index_part_eq`, `LinearPMap.IsSupercharge.superIndex_part_eq`,
  `LinearPMap.superIndex_offDiag_part_sector`.
* `FirstOrder.index_even_oscillator`: the index of `d/dx + x` from even to odd functions is `1`.
* `LinearPMap.IsSupercharge.norm_sq_add_smul_grading`: `‖Q x + m γ x‖² = ‖Q x‖² + m² ‖x‖²`.
-/

open Filter Topology MeasureTheory WithLp
open scoped LinearPMap InnerProductSpace

namespace LinearPMap

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {T : H →ₗ.[𝕜] K}

/-! ### Sums with bounded operators -/

section vadd

variable {A : ℕ → H →L[𝕜] K}

omit [CompleteSpace H] [CompleteSpace K] in
/-- If `A n → 0` in norm, unit vectors `v k` with `(T + A (φ k)) (v k) → 0` have a subsequence which
converges to a vector in the kernel of `T`. -/
theorem HasCompactEmbedding.exists_seq_vadd (hT : T.IsClosed) (hc : T.HasCompactEmbedding)
    (hA : Tendsto A atTop (𝓝 0)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (v : ∀ k, ((A (φ k) : H →ₗ[𝕜] K) +ᵥ T).domain) (h1 : ∀ k, ‖(v k : H)‖ = 1)
    (h2 : Tendsto (fun k => ‖((A (φ k) : H →ₗ[𝕜] K) +ᵥ T) (v k)‖) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (w : H), StrictMono ψ ∧ w ∈ T.ker ∧
      Tendsto (fun k => (v (ψ k) : H)) atTop (𝓝 w) := by
  let u : ℕ → T.domain := fun k => ⟨v k, (v k).2⟩
  have h3 : Tendsto (fun k => T (u k)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k => A (φ k) (v k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => ‖A (φ k)‖) (fun k => ?_) ?_
      · simpa [h1] using (A (φ k)).le_opNorm (v k)
      · simpa using (hA.comp hφ.tendsto_atTop).norm
    have h5 := (tendsto_zero_iff_norm_tendsto_zero.2 h2).sub h4
    rw [sub_zero] at h5
    refine h5.congr fun k => ?_
    change A (φ k) (v k) + T (u k) - A (φ k) (v k) = T (u k)
    rw [add_sub_cancel_left]
  obtain ⟨C, hC⟩ := h3.norm.bddAbove_range
  obtain ⟨w, ψ, hψ, hw⟩ := hc.exists_seq u (max C 1) (fun n => (h1 n).le.trans (le_max_right _ _))
    fun n => (hC ⟨n, rfl⟩).trans (le_max_left _ _)
  exact ⟨ψ, w, hψ, mem_ker_iff_mem_graph.2 (hT.mem_graph_of_tendsto (u := fun n => u (ψ n)) hw
    (h3.comp hψ.tendsto_atTop)), hw⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- **The number of small eigenvalues.** If `T` is closed with compact embedding and `A n → 0` in
norm, then for some `E > 0` the operators `T + A n` have eventually exactly `dim ker T` eigenvalues
below `E`. -/
theorem exists_eventually_count_vadd_eq (hT : T.IsClosed) (hc : T.HasCompactEmbedding)
    (hA : Tendsto A atTop (𝓝 0)) : ∃ E > 0, ∀ᶠ n in atTop,
      ((A n : H →ₗ[𝕜] K) +ᵥ T).count E = Module.finrank 𝕜 T.ker := by
  have := hc.finiteDimensional_ker
  obtain ⟨E, hE, h1⟩ := eventually_count_le_finrank_ker (T := fun n => (A n : H →ₗ[𝕜] K) +ᵥ T)
    fun φ hφ v h1 h2 => hc.exists_seq_vadd hT hA φ hφ v h1 h2
  -- the vectors of the kernel are test vectors for the lower bound
  have hle : T.ker ≤ T.domain := fun x hx => mem_domain_of_mem_graph (mem_ker_iff_mem_graph.1 hx)
  have h2 := eventually_finrank_le_count (T := fun n => (A n : H →ₗ[𝕜] K) +ᵥ T) (l := atTop)
    (fun _ => Submodule.inclusion hle) (fun v => tendsto_const_nhds (x := ‖v‖)) (fun v => ?_) hE
  · exact ⟨E, hE, h1.mp (h2.mono fun n h3 h4 => le_antisymm h4 h3)⟩
  · refine squeeze_zero (g := fun n => ‖A n‖ * ‖v‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have h3 : T ⟨v, hle v.2⟩ = 0 := by
        obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 (mem_ker_iff_mem_graph.1 v.2)
        exact (congrArg _ (Subtype.ext hu.symm)).trans hu'
      change ‖A n v + T ⟨v, hle v.2⟩‖ ≤ _
      rw [h3, add_zero]
      exact (A n).le_opNorm v
    · simpa using hA.norm.mul_const ‖v‖

/-- The kernel of `T` has finite dimension if unit vectors with `(T + A n) v → 0` have convergent
subsequences: this is `LinearPMap.finiteDimensional_ker_of_tendsto` for sums with bounded operators
which tend to zero, where every vector of the domain satisfies the condition on the limit. -/
example (hT : T.IsClosed) (hc : T.HasCompactEmbedding) (hA : Tendsto A atTop (𝓝 0)) :
    FiniteDimensional 𝕜 T.ker := by
  refine finiteDimensional_ker_of_tendsto (T := fun n => (A n : H →ₗ[𝕜] K) +ᵥ T) hT
    hT.hasCore_domain (fun u hu => ⟨fun n => ((A n : H →ₗ[𝕜] K) +ᵥ T) ⟨u, hu⟩,
      .of_forall fun n => mem_graph _ (⟨u, hu⟩ : ((A n : H →ₗ[𝕜] K) +ᵥ T).domain), ?_⟩)
    fun φ hφ v h1 h2 => ?_
  · have h3 : Tendsto (fun n => A n u + T ⟨u, hu⟩) atTop (𝓝 ((0 : H →L[𝕜] K) u + T ⟨u, hu⟩)) :=
      (((ContinuousLinearMap.apply 𝕜 K u).continuous.tendsto _).comp hA).add_const _
    rwa [_root_.zero_apply, zero_add] at h3
  · obtain ⟨ψ, w, h3, -, h4⟩ := hc.exists_seq_vadd hT hA φ hφ v h1 h2
    exact ⟨ψ, w, h3, h4⟩

/-- **The gap persists.** Let `T` and `T†` have compact embedding, let `δ ‖y‖ ≤ ‖T† y‖` on the
domain of `T†` and `‖B‖ < δ`. Then `T + B` has exactly `index T` eigenvalues below every bound `E`
with `0 < E ≤ (δ - ‖B‖)²`, and this is the dimension of its kernel. -/
theorem count_vadd_eq_index (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (hc : T.HasCompactEmbedding) (hc' : T†.HasCompactEmbedding) {δ : ℝ}
    (hδ : ∀ y : T†.domain, δ * ‖(y : K)‖ ≤ ‖T† y‖) {B : H →L[𝕜] K} (hB : ‖B‖ < δ) {E : ℝ}
    (hE : 0 < E) (hE' : E ≤ (δ - ‖B‖) ^ 2) :
    ((B : H →ₗ[𝕜] K) +ᵥ T).count E = Module.finrank 𝕜 ((B : H →ₗ[𝕜] K) +ᵥ T).ker ∧
      T.index = Module.finrank 𝕜 ((B : H →ₗ[𝕜] K) +ᵥ T).ker := by
  obtain ⟨h1, h2⟩ := hc.isFredholm_and_index_vadd_clm hT hd hc' B
  rw [← h2]
  refine h1.count_eq_index hd (E := (δ - ‖B‖) ^ 2) (count_eq_zero_iff.2 fun y => ?_) hE hE'
  revert y
  rw [adjoint_vadd B hd]
  intro y
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hB.le) (norm_nonneg _)) ?_ 2
  change _ ≤ ‖ContinuousLinearMap.adjoint B y + T† ⟨y, y.2⟩‖
  have h3 := (ContinuousLinearMap.adjoint B).le_opNorm (y : K)
  rw [LinearIsometryEquiv.norm_map] at h3
  have h4 := norm_sub_le_norm_add (T† ⟨y, y.2⟩) (ContinuousLinearMap.adjoint B y)
  rw [add_comm] at h4
  linarith [hδ ⟨y, y.2⟩, sub_mul δ ‖B‖ ‖(y : K)‖]

/-- Compact embedding for a limit in the gap topology: it is enough to know it for the operators
`T + A n`, where `A n → 0` in norm. -/
example (hT : T.IsClosed) (hA : Tendsto A atTop (𝓝 0))
    (h : ∀ n, ((A n : H →ₗ[𝕜] K) +ᵥ T).HasCompactEmbedding) : T.HasCompactEmbedding := by
  refine .of_tendsto_graphProj (l := atTop) h (fun n => hT.vadd_clm (A n)) hT ?_
  simpa using tendsto_graphProj_vadd hT hA

end vadd

/-! ### Sectors -/

section sectors

variable {M : Submodule 𝕜 H} {N : Submodule 𝕜 K}

omit [CompleteSpace H] [CompleteSpace K] in
/-- If the kernel of `T` is contained in `M`, the part of `T` in the complement is injective. -/
theorem ker_part_orthogonal_eq_bot (h : T.ker ≤ M) : (T.part Mᗮ Nᗮ).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
  exact (inner_self_eq_zero (𝕜 := 𝕜)).1 (x.2 _ (h (mem_ker_part_iff.1 hx)))

/-- **The index of a sector.** If `M`, `N` reduce the Fredholm operator `T` and contain the kernels
of `T` and `T†`, the index of the part of `T` in `M`, `N` is the index of `T`. -/
theorem Reduces.index_part_eq [CompleteSpace M] [CompleteSpace N] (h : T.Reduces M N)
    (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) (hM : T.ker ≤ M) (hN : T†.ker ≤ N) :
    (T.part M N).index = T.index := by
  have h1 := ((h.isFredholm_iff hT.isClosed hd).1 hT).2.index_eq (h.orthogonal.dense_domain_part hd)
  rw [h.orthogonal.adjoint_part hd, ker_part_orthogonal_eq_bot hM, ker_part_orthogonal_eq_bot hN,
    finrank_bot, finrank_bot, sub_self] at h1
  rw [h.index_eq_add hT hd, h1, add_zero]

/-- If `M` reduces the Fredholm supercharge `Q`, is invariant under the grading and contains the
kernel of `Q`, the super-index of the part of `Q` in `M` is the super-index of `Q`. -/
theorem IsSupercharge.superIndex_part_eq [CompleteSpace M] {γ : H →L[𝕜] H} {Q : H →ₗ.[𝕜] H}
    (h : IsSupercharge γ Q) (hQ : Q.IsFredholm) (hr : Q.Reduces M M) (hM : ∀ x ∈ M, γ x ∈ M)
    (hk : Q.ker ≤ M) : superIndex (γ.restrict hM) (Q.part M M) = superIndex γ Q := by
  have h1 := (h.part hr.orthogonal (h.isGrading.mem_orthogonal hM)).superIndex_eq_finrank_sub
    ((hr.isFredholm_iff h.isClosed h.dense_domain).1 hQ).2
  rw [ker_part_orthogonal_eq_bot hk, inf_bot_eq, inf_bot_eq, finrank_bot, sub_self] at h1
  rw [h.superIndex_eq_add hQ hr hM, h1, add_zero]

/-- The vectors of the Hilbert sum of `H` and `K` with components in `M` and in `N`. -/
def sector (M : Submodule 𝕜 H) (N : Submodule 𝕜 K) : Submodule 𝕜 (WithLp 2 (H × K)) :=
  (M.prod N).comap (WithLp.linearEquiv 2 𝕜 (H × K)).toLinearMap

omit [CompleteSpace H] [CompleteSpace K] in
theorem mem_sector_iff {z : WithLp 2 (H × K)} : z ∈ sector M N ↔ z.fst ∈ M ∧ z.snd ∈ N := Iff.rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem starProjection_sector [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    [(sector M N).HasOrthogonalProjection] (z : WithLp 2 (H × K)) :
    (sector M N).starProjection z = toLp 2 (M.starProjection z.fst, N.starProjection z.snd) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := sector M N)
    ⟨M.starProjection_apply_mem _, N.starProjection_apply_mem _⟩ fun w hw => ?_
  rw [prod_inner_apply]
  exact (congrArg₂ (· + ·) (M.starProjection_inner_eq_zero _ _ hw.1)
    (N.starProjection_inner_eq_zero _ _ hw.2)).trans (add_zero 0)

instance [CompleteSpace M] [CompleteSpace N] : CompleteSpace (sector M N) := by
  have h1 : _root_.IsClosed (sector M N : Set (WithLp 2 (H × K))) :=
    (((completeSpace_coe_iff_isComplete.1 ‹CompleteSpace M›).isClosed).preimage
      (fstL 2 𝕜 H K).continuous).inter
      (((completeSpace_coe_iff_isComplete.1 ‹CompleteSpace N›).isClosed).preimage
        (sndL 2 𝕜 H K).continuous)
  exact h1.completeSpace_coe

/-- If `M`, `N` reduce `T`, the sector of `M` and `N` reduces the supercharge of `T`. -/
theorem Reduces.offDiag [CompleteSpace M] [CompleteSpace N] (h : T.Reduces M N)
    (hd : Dense (T.domain : Set H)) : (offDiag T).Reduces (sector M N) (sector M N) := by
  intro z w hzw
  rw [starProjection_sector, starProjection_sector]
  exact mem_graph_offDiag_iff.2 ⟨h (mem_graph_offDiag_iff.1 hzw).1,
    h.adjoint hd (mem_graph_offDiag_iff.1 hzw).2⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem prodGrading_mem_sector (z : WithLp 2 (H × K)) (hz : z ∈ sector M N) :
    prodGrading 𝕜 H K z ∈ sector M N := ⟨hz.1, N.neg_mem hz.2⟩

/-- **The super-index of a sector.** If `M`, `N` reduce the Fredholm operator `T` and contain the
kernels of `T` and `T†`, the super-index of the part of the supercharge of `T` in this sector is the
index of `T`. -/
theorem superIndex_offDiag_part_sector [CompleteSpace M] [CompleteSpace N] (h : T.Reduces M N)
    (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) (hM : T.ker ≤ M) (hN : T†.ker ≤ N) :
    superIndex ((prodGrading 𝕜 H K).restrict (prodGrading_mem_sector (M := M) (N := N)))
      ((offDiag T).part (sector M N) (sector M N)) = T.index := by
  have hQ := isSupercharge_offDiag hT.isClosed hd
  rw [← superIndex_offDiag hT hd]
  refine hQ.superIndex_part_eq ((isFredholm_offDiag_iff hT.isClosed hd).2 hT) (h.offDiag hd)
    prodGrading_mem_sector fun z hz => ?_
  rw [mem_ker_iff_mem_graph, mem_graph_offDiag_iff, WithLp.zero_fst, WithLp.zero_snd] at hz
  exact mem_sector_iff.2 ⟨hM (mem_ker_iff_mem_graph.2 hz.1), hN (mem_ker_iff_mem_graph.2 hz.2)⟩

end sectors

/-! ### The supercharge of an operator with compact embedding -/

/-- The supercharge of `T` has compact embedding if `T` and `T†` have it. -/
theorem HasCompactEmbedding.offDiag (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (hc : T.HasCompactEmbedding) (hc' : T†.HasCompactEmbedding) :
    (offDiag T).HasCompactEmbedding := by
  have hQ := isSupercharge_offDiag hT hd
  refine (hasCompactEmbedding_iff_count_lt_top hQ.isClosed).2 fun E => ?_
  rw [hQ.count_eq_add, count_evenToOdd_offDiag hT hd, count_oddToEven_offDiag hT hd]
  exact ENat.add_lt_top.2 ⟨hc.count_lt_top E, hc'.count_lt_top E⟩

/-- The index as a difference of two numbers of eigenvalues, for every `E > 0`, from the theorem
for the supercharge of `T`. -/
theorem HasCompactEmbedding.index_eq_toNat_sub (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (hc : T.HasCompactEmbedding) (hc' : T†.HasCompactEmbedding) {E : ℝ} (hE : 0 < E) :
    T.index = ((T.count E).toNat : ℤ) - (T†.count E).toNat := by
  have h := (isSupercharge_offDiag hT hd).superIndex_eq_toNat_sub (hc.offDiag hT hd hc') hE
  rwa [superIndex_offDiag (hc.isFredholm hT hd hc') hd, count_evenToOdd_offDiag hT hd,
    count_oddToEven_offDiag hT hd] at h

/-- The grading anticommutes with a supercharge `Q`, therefore the square of `Q + m γ` is
`Q² + m²`. -/
theorem IsSupercharge.norm_sq_add_smul_grading {γ : H →L[𝕜] H} {Q : H →ₗ.[𝕜] H}
    (h : IsSupercharge γ Q) (m : ℝ) (x : Q.domain) :
    ‖Q x + (m : 𝕜) • γ x‖ ^ 2 = ‖Q x‖ ^ 2 + m ^ 2 * ‖(x : H)‖ ^ 2 := by
  have h1 : ‖γ x‖ = ‖(x : H)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
      ← inner_self_eq_norm_sq (𝕜 := 𝕜), h.isGrading.inner_apply_left, h.isGrading.apply_apply]
  have h2 : ‖(m : 𝕜) • γ x‖ ^ 2 = m ^ 2 * ‖(x : H)‖ ^ 2 := by
    rw [norm_smul, mul_pow, h1, RCLike.norm_ofReal, sq_abs]
  rw [← h2]
  refine norm_sq_add_of_anticomm (A := Q) (B := (((m : 𝕜) • γ : H →L[𝕜] H) : H →ₗ[𝕜] H).toPMap ⊤)
    (x := x) ?_ (fun a b => ?_) x.2 trivial (Q.domain.smul_mem _ (h.mem_domain x.2)) trivial ?_
  · exact h.isSelfAdjoint.isEssentiallySelfAdjoint.isFormalAdjoint
  · change ⟪(m : 𝕜) • γ a, (b : H)⟫_𝕜 = ⟪(a : H), (m : 𝕜) • γ b⟫_𝕜
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, h.isGrading.inner_apply_left]
  · have h3 : Q ((m : 𝕜) • ⟨γ x, h.mem_domain x.2⟩) = (m : 𝕜) • Q ⟨γ x, h.mem_domain x.2⟩ :=
      map_smul Q _ _
    change Q ((m : 𝕜) • ⟨γ x, h.mem_domain x.2⟩) + (m : 𝕜) • γ (Q x) = 0
    rw [h3, h.apply_grading, smul_neg, neg_add_cancel]

/-! ### The range criterion for a diagonal operator -/

/-- The criterion with the two dense ranges: a diagonal operator with real entries is essentially
self-adjoint on the finite linear combinations of the vectors of the basis. -/
example {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (a : ι → ℝ) :
    ((diagOp b fun i => (a i : ℂ)).domRestrict
      (Submodule.span ℂ (Set.range b))).IsEssentiallySelfAdjoint := by
  set T := diagOp b fun i => (a i : ℂ)
  set S := Submodule.span ℂ (Set.range b)
  have hS : Dense (S : Set H) := Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
  have hb (i : ι) : (b i, (a i : ℂ) • b i) ∈ T.graph :=
    mem_eigenspace_iff.1 (basis_mem_eigenspace_diagOp i)
  have hST : S ≤ T.domain :=
    Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ mem_domain_of_mem_graph (hb i)
  have hsymm : T.IsFormalAdjoint T :=
    (isSelfAdjoint_diagOp fun _ => Complex.conj_ofReal _).isEssentiallySelfAdjoint.isFormalAdjoint
  -- `b i` is in the range of `T + c` if `c` is not real
  have key (c : ℂ) (hc : c.im ≠ 0) :
      Dense (Set.range fun x : (T.domRestrict S).domain => T.domRestrict S x + c • (x : H)) := by
    refine hS.mono (?_ : S ≤ LinearMap.range
      ((T.domRestrict S).toFun + c • (T.domRestrict S).domain.subtype))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have h1 : (a i : ℂ) + c ≠ 0 := fun h0 => hc (by simpa using congrArg Complex.im h0)
    have h2 : b i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 (hb i)
    refine ⟨((a i : ℂ) + c)⁻¹ • ⟨b i, h2, hST h2⟩, ?_⟩
    rw [_root_.map_smul, inv_smul_eq_iff₀ h1, add_smul]
    exact congrArg (· + c • b i) ((congrArg T (Subtype.ext hu.symm)).trans hu')
  refine (isEssentiallySelfAdjoint_iff_dense_range (A := T.domRestrict S)
    (hS.mono fun x hx => ⟨hx, hST hx⟩) fun x y => hsymm ⟨x, x.2.2⟩ ⟨y, y.2.2⟩).2
    ⟨key Complex.I (by simp), ?_⟩
  simpa only [neg_smul, ← sub_eq_add_neg] using key (-Complex.I) (by simp)

end LinearPMap

/-! ### The operator `d/dx + x` -/

namespace FirstOrder

variable {𝕜 : Type*} [RCLike 𝕜]

-- the closed operator `d/dx + x` on `L²(ℝ)`
local notation "𝒟" => closedOp (oscillator 𝕜 1) (volume : Measure ℝ)

local notation "L²" => Lp 𝕜 2 (volume : Measure ℝ)

private theorem isClosed_osc : LinearPMap.IsClosed (𝒟) :=
  isClosed_closedOp (isLocallyBounded_oscillator 1)

private theorem dense_osc : Dense ((𝒟).domain : Set (L²)) :=
  dense_domain_closedOp (isLocallyBounded_oscillator 1)

private theorem compact_adjoint_osc : LinearPMap.HasCompactEmbedding (𝒟).adjoint := by
  rw [adjoint_closedOp_oscillator]
  exact hasCompactEmbedding_oscillator (neg_ne_zero.2 one_ne_zero)

private theorem compact_osc : LinearPMap.HasCompactEmbedding (𝒟) :=
  hasCompactEmbedding_oscillator one_ne_zero

/-- **The ground state is stable.** If `B` is a bounded operator on `L²(ℝ)` with `‖B‖ < √2`, then
the kernel of `D = d/dx + x + B` has the dimension `1`, and `D† D` has no other eigenvalue below
`(√2 - ‖B‖)²`. For `B = 0` the bound `2` is the next eigenvalue. -/
theorem count_vadd_oscillator {B : L² →L[𝕜] L²} (hB : ‖B‖ < √2) {E : ℝ} (hE : 0 < E)
    (hE' : E ≤ (√2 - ‖B‖) ^ 2) :
    ((B : L² →ₗ[𝕜] L²) +ᵥ 𝒟).count E = 1 ∧
      Module.finrank 𝕜 ((B : L² →ₗ[𝕜] L²) +ᵥ 𝒟).ker = 1 := by
  have h0 : ∀ y : (𝒟).adjoint.domain, √2 * ‖(y : L²)‖ ≤ ‖(𝒟).adjoint y‖ := by
    rw [adjoint_closedOp_oscillator]
    exact fun y => sqrt_two_mul_norm_le_oscillator_neg (LinearPMap.mem_graph _ y)
  obtain ⟨h1, h2⟩ := LinearPMap.count_vadd_eq_index (T := 𝒟) isClosed_osc dense_osc compact_osc
    compact_adjoint_osc h0 hB hE hE'
  rw [index_oscillator] at h2
  have h3 : Module.finrank 𝕜 ((B : L² →ₗ[𝕜] L²) +ᵥ 𝒟).ker = 1 := by exact_mod_cast h2.symm
  exact ⟨by rw [h1, h3, Nat.cast_one], h3⟩

/-- A lower bound for the kernel of a limit operator by the index: the operators `d/dx + x + A n`
have the index `1`, and the number of their small eigenvalues is bounded by the dimension of the
kernel of `d/dx + x`. -/
example {A : ℕ → L² →L[𝕜] L²} (hA : Tendsto A atTop (𝓝 0)) :
    (1 : ℤ) ≤ Module.finrank 𝕜 (𝒟).ker := by
  have h1 (n : ℕ) := LinearPMap.HasCompactEmbedding.isFredholm_and_index_vadd_clm (T := 𝒟)
    isClosed_osc dense_osc compact_osc compact_adjoint_osc (A n)
  obtain ⟨E, hE, h2⟩ := LinearPMap.exists_eventually_count_vadd_eq (T := 𝒟) isClosed_osc compact_osc
    hA
  exact LinearPMap.index_le_finrank_ker (T := fun n => (A n : L² →ₗ[𝕜] L²) +ᵥ 𝒟)
    (fun n => (h1 n).1) (fun _ => dense_osc) (fun n => (h1 n).2.trans index_oscillator)
    ⟨E, hE, h2.mono fun _ h => h.le⟩

/-- The kernel of `d/dx + x` consists of even functions. -/
theorem ker_oscillator_le_even : (𝒟).ker ≤
    invariants volume (signAction ℝ ℝ) (1 : ℤˣ →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) := by
  intro u hu
  obtain ⟨c, hc⟩ := mem_ker_oscillator_iff.1 hu
  refine mem_invariants_iff.2 fun g => ?_
  have h1 : MeasurePreserving (signAction ℝ ℝ g⁻¹) volume volume :=
    (signAction ℝ ℝ g⁻¹).measurePreserving
  filter_upwards [hc, h1.quasiMeasurePreserving.ae hc] with x hx hx'
  change u (signAction ℝ ℝ g⁻¹ x) = u x
  rw [hx, hx', signAction_apply]
  obtain h2 | h2 := Int.units_eq_one_or g⁻¹
  · rw [h2, one_smul]
  · rw [h2, Units.neg_smul, one_smul, gaussian, gaussian, neg_sq]

/-- **The index of `d/dx + x` from even to odd functions is `1`.** -/
theorem index_even_oscillator :
    ((𝒟).part (invariants volume (signAction ℝ ℝ) (1 : ℤˣ →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)))
      (invariants volume (signAction ℝ ℝ) (signAction 𝕜 𝕜))).index = 1 := by
  have h1 := reduces_transport (isLocallyBounded_oscillator (𝕜 := 𝕜) 1)
    (isEquivariant_oscillator 1) 1
  rw [← index_oscillator (𝕜 := 𝕜)]
  refine h1.index_part_eq (isFredholm_oscillator one_ne_zero) dense_osc ker_oscillator_le_even ?_
  rw [adjoint_closedOp_oscillator, ker_oscillator_neg_one]
  exact bot_le

/-- The same for the supercharge of `d/dx + x` and the sector of pairs of an even and an odd
function. -/
example : LinearPMap.superIndex ((LinearPMap.prodGrading 𝕜 (L²) (L²)).restrict
      (LinearPMap.prodGrading_mem_sector
        (M := invariants volume (signAction ℝ ℝ) (1 : ℤˣ →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)))
        (N := invariants volume (signAction ℝ ℝ) (signAction 𝕜 𝕜))))
      ((LinearPMap.offDiag (𝒟)).part (LinearPMap.sector _ _) (LinearPMap.sector _ _)) = 1 := by
  have h1 := reduces_transport (isLocallyBounded_oscillator (𝕜 := 𝕜) 1)
    (isEquivariant_oscillator 1) 1
  rw [← index_oscillator (𝕜 := 𝕜)]
  refine LinearPMap.superIndex_offDiag_part_sector h1 (isFredholm_oscillator one_ne_zero) dense_osc
    ker_oscillator_le_even ?_
  rw [adjoint_closedOp_oscillator, ker_oscillator_neg_one]
  exact bot_le

/-- For `d/dx + x` the difference of the two numbers of eigenvalues below `E` is `1` for every
`E > 0`. -/
example {E : ℝ} (hE : 0 < E) :
    (((𝒟).count E).toNat : ℤ) - ((𝒟).adjoint.count E).toNat = 1 := by
  rw [← LinearPMap.HasCompactEmbedding.index_eq_toNat_sub (T := 𝒟) isClosed_osc dense_osc
    compact_osc compact_adjoint_osc hE, index_oscillator]

end FirstOrder
