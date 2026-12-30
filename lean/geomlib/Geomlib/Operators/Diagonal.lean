/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Pairing

/-!
# Diagonal operators and weighted shifts

Let `b` be a Hilbert basis of `H` and `a : ι → 𝕜` any function. The diagonal operator
`LinearPMap.diagOp b a` maps `x = ∑ x i • b i` to `∑ a i * x i • b i`; its domain consists of all
`x` for which the second series converges. It serves as a test for all notions of this part of the
library: each of them has here the expected explicit meaning.

## Main results

* `LinearPMap.isClosed_diagOp`, `LinearPMap.dense_domain_diagOp`, `LinearPMap.adjoint_diagOp`,
  `LinearPMap.isSelfAdjoint_diagOp_iff`, `LinearPMap.adjointCompSelf_diagOp`.
* `LinearPMap.hasCompactEmbedding_diagOp_iff`: compact embedding means that `‖a i‖` tends to
  infinity.
* `LinearPMap.count_diagOp`: the number `T.count E` is the number of the `i` with `‖a i‖ ^ 2 < E`.
* `LinearPMap.reduces_diagOp`: each basis vector spans a reducing subspace.
* `LinearPMap.compl_resolventSet_diagOp`: the spectrum, if `a i` is real and `|a i| → ∞`.
* `LinearPMap.isFredholm_diagOp_iff`, `LinearPMap.index_diagOp`: the Fredholm property; the index of
  a diagonal operator is zero.
* `LinearPMap.shiftOp e w`: the weighted shift `e (n + 1) ↦ w n • e n`, `e 0 ↦ 0`. If the weights
  do not vanish and tend to infinity, its index is one (`LinearPMap.index_shiftOp`).
-/

open Filter Topology
open scoped LinearPMap InnerProductSpace ENNReal

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

namespace LinearPMap

/-! ### Definition -/

/-- The graph of the diagonal operator with the entries `a i`. -/
def diagGraph (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜) : Submodule 𝕜 (H × H) where
  carrier := {p | ∀ i, ⟪b i, p.2⟫_𝕜 = a i * ⟪b i, p.1⟫_𝕜}
  add_mem' {p q} hp hq i := by
    rw [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_right, hp i, hq i, mul_add]
  zero_mem' i := by simp
  smul_mem' c p hp i := by
    rw [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_right, hp i, mul_left_comm]

/-- The diagonal operator with the entries `a i` in the Hilbert basis `b`. -/
noncomputable def diagOp (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜) : H →ₗ.[𝕜] H :=
  (diagGraph b a).toLinearPMap

variable {b : HilbertBasis ι 𝕜 H} {a : ι → 𝕜}

theorem _root_.HilbertBasis.ext_inner {x y : H} (b : HilbertBasis ι 𝕜 H)
    (h : ∀ i, ⟪b i, x⟫_𝕜 = ⟪b i, y⟫_𝕜) : x = y :=
  b.repr.injective (lp.ext (funext fun i => by
    rw [b.repr_apply_apply, b.repr_apply_apply, h i]))

theorem mem_graph_diagOp_iff {x y : H} :
    (x, y) ∈ (diagOp b a).graph ↔ ∀ i, ⟪b i, y⟫_𝕜 = a i * ⟪b i, x⟫_𝕜 := by
  rw [diagOp, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨x, y⟩ h rfl
    refine b.ext_inner fun i => ?_
    have := h i
    simp only [inner_zero_right, mul_zero] at this ⊢
    exact this

theorem inner_diagOp_apply (i : ι) (x : (diagOp b a).domain) :
    ⟪b i, diagOp b a x⟫_𝕜 = a i * ⟪b i, (x : H)⟫_𝕜 :=
  mem_graph_diagOp_iff.1 ((diagOp b a).mem_graph x) i

theorem basis_mem_eigenspace_diagOp (i : ι) : b i ∈ (diagOp b a).eigenspace (a i) := by
  classical
  rw [mem_eigenspace_iff, mem_graph_diagOp_iff]
  intro j
  rw [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- The basis vectors are singular vectors, with the singular values `‖a i‖`. -/
theorem isSingularBasis_diagOp : (diagOp b a).IsSingularBasis b fun i => ‖a i‖ := by
  intro i
  obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1 (basis_mem_eigenspace_diagOp (b := b) (a := a) i)
  refine ⟨h1, fun x => ?_⟩
  rw [h2, inner_smul_left, inner_diagOp_apply, ← mul_assoc, RCLike.conj_mul]
  push_cast
  rfl

theorem isClosed_diagOp : (diagOp b a).IsClosed := by
  have : ((diagOp b a).graph : Set (H × H)) =
      ⋂ i, {p | ⟪b i, p.2⟫_𝕜 = a i * ⟪b i, p.1⟫_𝕜} := by
    ext ⟨x, y⟩
    rw [SetLike.mem_coe, mem_graph_diagOp_iff]
    simp
  rw [LinearPMap.IsClosed, this]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)

theorem dense_domain_diagOp : Dense ((diagOp b a).domain : Set H) := by
  have h1 : Submodule.span 𝕜 (Set.range b) ≤ (diagOp b a).domain :=
    Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ isSingularBasis_diagOp.mem_domain i
  have h2 : Dense (Submodule.span 𝕜 (Set.range b) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
  exact h2.mono h1

theorem mem_ker_diagOp_iff {x : H} :
    x ∈ (diagOp b a).ker ↔ ∀ i, a i = 0 ∨ ⟪b i, x⟫_𝕜 = 0 := by
  rw [← eigenspace_zero, mem_eigenspace_iff, mem_graph_diagOp_iff]
  refine forall_congr' fun i => ?_
  rw [zero_smul, inner_zero_right, eq_comm, mul_eq_zero]

variable [CompleteSpace H]

/-- The domain consists of the vectors for which the series of the images converges. -/
theorem mem_domain_diagOp_iff {x : H} :
    x ∈ (diagOp b a).domain ↔ Summable fun i => ‖a i‖ ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2 :=
  isSingularBasis_diagOp.mem_domain_iff_summable isClosed_diagOp

/-! ### Adjoint -/

/-- The adjoint is the diagonal operator with the conjugate entries. -/
theorem adjoint_diagOp : (diagOp b a)† = diagOp b fun i => (starRingEnd 𝕜) (a i) := by
  apply eq_of_eq_graph
  ext ⟨y, z⟩
  rw [mem_graph_adjoint_iff dense_domain_diagOp, mem_graph_diagOp_iff]
  constructor
  · intro h i
    obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1
      (basis_mem_eigenspace_diagOp (b := b) (a := a) i)
    rw [← h ⟨b i, h1⟩, h2, inner_smul_left]
  · intro h x
    refine (b.hasSum_inner_mul_inner _ y).unique
      ((b.hasSum_inner_mul_inner (x : H) z).congr_fun fun i => ?_)
    rw [h i, ← inner_conj_symm _ (b i), inner_diagOp_apply, _root_.map_mul,
      ← inner_conj_symm (x : H) (b i)]
    ring

theorem isSelfAdjoint_diagOp (ha : ∀ i, (starRingEnd 𝕜) (a i) = a i) :
    IsSelfAdjoint (diagOp b a) := by
  rw [isSelfAdjoint_def, adjoint_diagOp]
  exact congrArg _ (funext ha)

/-- A diagonal operator is self-adjoint if and only if its entries are real. -/
theorem isSelfAdjoint_diagOp_iff :
    IsSelfAdjoint (diagOp b a) ↔ ∀ i, (starRingEnd 𝕜) (a i) = a i := by
  refine ⟨fun h i => ?_, isSelfAdjoint_diagOp⟩
  rw [isSelfAdjoint_def, adjoint_diagOp] at h
  have h1 := mem_eigenspace_iff.1 (basis_mem_eigenspace_diagOp (b := b) (a := a) i)
  rw [← h] at h1
  have h2 := mem_graph_diagOp_iff.1 h1 i
  rwa [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1, RCLike.ofReal_one,
    one_pow, mul_one, mul_one, eq_comm] at h2

/-- `T† T` is the diagonal operator with the entries `‖a i‖ ^ 2`. -/
theorem adjointCompSelf_diagOp :
    (diagOp b a).adjointCompSelf = diagOp b fun i => ((‖a i‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 := isSelfAdjoint_adjointCompSelf (isClosed_diagOp (b := b) (a := a)) dense_domain_diagOp
  have h2 : IsSelfAdjoint (diagOp b fun i => ((‖a i‖ ^ 2 : ℝ) : 𝕜)) :=
    isSelfAdjoint_diagOp fun i => RCLike.conj_ofReal _
  have h3 : (diagOp b a).adjointCompSelf ≤ diagOp b fun i => ((‖a i‖ ^ 2 : ℝ) : 𝕜) := by
    refine le_of_le_graph ?_
    rintro ⟨x, g⟩ hxg
    rw [mem_graph_diagOp_iff]
    intro i
    obtain ⟨hx, h⟩ := (mem_graph_adjointCompSelf_iff dense_domain_diagOp).1 hxg
    obtain ⟨hi, h4⟩ := isSingularBasis_diagOp (b := b) (a := a) i
    rw [← inner_conj_symm, ← h ⟨b i, hi⟩, inner_conj_symm, h4 ⟨x, hx⟩]
  refine le_antisymm h3 ?_
  have h4 := adjoint_mono h1.dense_domain h3
  rwa [isSelfAdjoint_def.1 h1, isSelfAdjoint_def.1 h2] at h4

/-! ### Compact embedding, counting, spectrum -/

/-- A diagonal operator has compact embedding if and only if its entries tend to infinity. -/
theorem hasCompactEmbedding_diagOp_iff :
    (diagOp b a).HasCompactEmbedding ↔ Tendsto (fun i => ‖a i‖) cofinite atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun C => ?_
    rw [eventually_cofinite]
    have : Finite {i | ¬C ≤ ‖a i‖} := by
      refine h.finite_of_orthonormal (v := fun i : {i | ¬C ≤ ‖a i‖} => b i)
        (b.orthonormal.comp _ Subtype.val_injective) C fun i => ?_
      obtain ⟨h1, h2⟩ := mem_eigenspace_iff_exists.1
        (basis_mem_eigenspace_diagOp (b := b) (a := a) i)
      refine ⟨h1, ?_⟩
      rw [h2, norm_smul, b.orthonormal.1, mul_one]
      exact (not_le.1 i.2).le
    exact Set.toFinite _
  · intro h
    refine isSingularBasis_diagOp.hasCompactEmbedding isClosed_diagOp ?_
    simpa only [abs_norm] using h

/-- The number `T.count E` counts the entries with `‖a i‖ ^ 2 < E`. -/
theorem count_diagOp (E : ℝ) : (diagOp b a).count E = {i | ‖a i‖ ^ 2 < E}.encard :=
  isSingularBasis_diagOp.count_eq_encard isClosed_diagOp E

/-- The spectrum of a diagonal operator with real entries which tend to infinity in absolute
value. -/
theorem compl_resolventSet_diagOp {l : ι → ℝ} (hl : Tendsto (fun i => |l i|) cofinite atTop) :
    (diagOp b fun i => (l i : 𝕜)).resolventSetᶜ = Set.range fun i => (l i : 𝕜) :=
  compl_resolventSet_eq_range (isSelfAdjoint_diagOp fun _ => RCLike.conj_ofReal _)
    (basis_mem_eigenspace_diagOp (b := b)) hl

/-! ### Reducing subspaces -/

omit [CompleteSpace H] in
/-- The line spanned by a basis vector reduces a diagonal operator. -/
theorem reduces_diagOp (i : ι) : (diagOp b a).Reduces (𝕜 ∙ b i) (𝕜 ∙ b i) := by
  classical
  intro x y hxy
  rw [mem_graph_diagOp_iff] at hxy ⊢
  intro j
  rw [Submodule.starProjection_unit_singleton 𝕜 (b.orthonormal.1 i),
    Submodule.starProjection_unit_singleton 𝕜 (b.orthonormal.1 i), inner_smul_right,
    inner_smul_right, hxy i, orthonormal_iff_ite.1 b.orthonormal]
  split_ifs with h
  · rw [h, mul_assoc]
  · simp

omit [CompleteSpace H] in
/-- On this line the operator is the multiplication by `a i`. -/
theorem part_diagOp_apply (i : ι)
    (x : ((diagOp b a).part (𝕜 ∙ b i) (𝕜 ∙ b i)).domain) :
    (diagOp b a).part (𝕜 ∙ b i) (𝕜 ∙ b i) x = a i • (x : 𝕜 ∙ b i) := by
  apply Subtype.ext
  rw [coe_part_apply]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (x : 𝕜 ∙ b i).2
  have h1 : ((x : 𝕜 ∙ b i) : H) ∈ (diagOp b a).eigenspace (a i) :=
    hc ▸ Submodule.smul_mem _ c (basis_mem_eigenspace_diagOp i)
  exact (mem_eigenspace_iff_exists.1 h1).2

/-! ### Fredholm property -/

/-- A diagonal operator is Fredholm if and only if its entries, with finitely many exceptions, stay
away from zero. -/
theorem isFredholm_diagOp_iff :
    (diagOp b a).IsFredholm ↔ ∃ δ > 0, {i | ‖a i‖ < δ}.Finite := by
  have h1 (δ : ℝ) (hδ : 0 < δ) : {i | ‖a i‖ ^ 2 < δ ^ 2} = {i | ‖a i‖ < δ} := by
    ext i
    exact pow_lt_pow_iff_left₀ (norm_nonneg (a i)) hδ.le two_ne_zero
  rw [isFredholm_iff_count isClosed_diagOp dense_domain_diagOp, adjoint_diagOp]
  simp only [count_diagOp, RCLike.norm_conj, and_self, Set.encard_lt_top_iff]
  constructor
  · rintro ⟨E, hE, h⟩
    refine ⟨√E, Real.sqrt_pos.2 hE, ?_⟩
    rwa [← h1 _ (Real.sqrt_pos.2 hE), Real.sq_sqrt hE.le]
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ ^ 2, by positivity, by rwa [h1 δ hδ]⟩

/-- The index of a diagonal Fredholm operator is zero. -/
theorem index_diagOp (h : (diagOp b a).IsFredholm) : (diagOp b a).index = 0 := by
  obtain ⟨E, hE, h1, h2⟩ := (isFredholm_iff_count isClosed_diagOp dense_domain_diagOp).1 h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1.ne
  have h3 : (diagOp b a)†.count E = n := by
    rw [hn, adjoint_diagOp, count_diagOp, count_diagOp]
    simp only [RCLike.norm_conj]
  rw [h.index_eq_count_sub_count dense_domain_diagOp hE hn.symm h3, sub_self]

/-! ### Weighted shifts: operators with a non-zero index -/

section shift

variable {e : HilbertBasis ℕ 𝕜 H} {w : ℕ → 𝕜}

/-- The graph of the weighted shift `e (n + 1) ↦ w n • e n`, `e 0 ↦ 0`. -/
def shiftGraph (e : HilbertBasis ℕ 𝕜 H) (w : ℕ → 𝕜) : Submodule 𝕜 (H × H) where
  carrier := {p | ∀ n, ⟪e n, p.2⟫_𝕜 = w n * ⟪e (n + 1), p.1⟫_𝕜}
  add_mem' {p q} hp hq n := by
    rw [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_right, hp n, hq n, mul_add]
  zero_mem' n := by simp
  smul_mem' c p hp n := by
    rw [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_right, hp n, mul_left_comm]

/-- The weighted shift `e (n + 1) ↦ w n • e n`, `e 0 ↦ 0`, on its largest domain. For
`w n = √(n + 1)` it is the annihilation operator of the harmonic oscillator. -/
noncomputable def shiftOp (e : HilbertBasis ℕ 𝕜 H) (w : ℕ → 𝕜) : H →ₗ.[𝕜] H :=
  (shiftGraph e w).toLinearPMap

omit [CompleteSpace H] in
theorem mem_graph_shiftOp_iff {x y : H} :
    (x, y) ∈ (shiftOp e w).graph ↔ ∀ n, ⟪e n, y⟫_𝕜 = w n * ⟪e (n + 1), x⟫_𝕜 := by
  rw [shiftOp, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨x, y⟩ h rfl
    refine e.ext_inner fun n => ?_
    have := h n
    simp only [inner_zero_right, mul_zero] at this ⊢
    exact this

omit [CompleteSpace H] in
theorem isClosed_shiftOp : (shiftOp e w).IsClosed := by
  have : ((shiftOp e w).graph : Set (H × H)) =
      ⋂ n, {p | ⟪e n, p.2⟫_𝕜 = w n * ⟪e (n + 1), p.1⟫_𝕜} := by
    ext ⟨x, y⟩
    rw [SetLike.mem_coe, mem_graph_shiftOp_iff]
    simp
  rw [LinearPMap.IsClosed, this]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)

omit [CompleteSpace H] in
theorem basis_zero_mem_graph_shiftOp : (e 0, (0 : H)) ∈ (shiftOp e w).graph := by
  rw [mem_graph_shiftOp_iff]
  intro n
  rw [inner_zero_right, e.orthonormal.2 n.succ_ne_zero, mul_zero]

omit [CompleteSpace H] in
theorem basis_succ_mem_graph_shiftOp (n : ℕ) :
    (e (n + 1), w n • e n) ∈ (shiftOp e w).graph := by
  classical
  rw [mem_graph_shiftOp_iff]
  intro m
  rw [inner_smul_right, orthonormal_iff_ite.1 e.orthonormal,
    orthonormal_iff_ite.1 e.orthonormal]
  by_cases h : m = n
  · simp [h]
  · simp [h]

omit [CompleteSpace H] in
/-- The singular values of the weighted shift are `0` and the numbers `‖w n‖`. -/
theorem isSingularBasis_shiftOp :
    (shiftOp e w).IsSingularBasis e fun n => Nat.casesOn n 0 fun m => ‖w m‖ := by
  rintro (_ | n)
  · obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 (basis_zero_mem_graph_shiftOp (e := e) (w := w))
    simp only at hu hu'
    refine ⟨hu ▸ u.2, fun x => ?_⟩
    have h1 : shiftOp e w ⟨e 0, hu ▸ u.2⟩ = 0 := by
      rw [← hu']
      exact congrArg _ (Subtype.ext hu.symm)
    rw [h1]
    simp
  · obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 (basis_succ_mem_graph_shiftOp (e := e) (w := w) n)
    simp only at hu hu'
    refine ⟨hu ▸ u.2, fun x => ?_⟩
    have h1 : shiftOp e w ⟨e (n + 1), hu ▸ u.2⟩ = w n • e n := by
      rw [← hu']
      exact congrArg _ (Subtype.ext hu.symm)
    rw [h1, inner_smul_left, mem_graph_shiftOp_iff.1 ((shiftOp e w).mem_graph x) n, ← mul_assoc,
      RCLike.conj_mul]
    push_cast
    rfl

omit [CompleteSpace H] in
theorem dense_domain_shiftOp : Dense ((shiftOp e w).domain : Set H) := by
  have h1 : Submodule.span 𝕜 (Set.range e) ≤ (shiftOp e w).domain := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_ | n, rfl⟩
    exacts [mem_domain_of_mem_graph basis_zero_mem_graph_shiftOp,
      mem_domain_of_mem_graph (basis_succ_mem_graph_shiftOp n)]
  exact (Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span).mono h1

theorem hasCompactEmbedding_shiftOp (hw : Tendsto (fun n => ‖w n‖) atTop atTop) :
    (shiftOp e w).HasCompactEmbedding := by
  refine isSingularBasis_shiftOp.hasCompactEmbedding isClosed_shiftOp ?_
  rw [Nat.cofinite_eq_atTop, ← tendsto_add_atTop_iff_nat 1]
  exact hw.congr fun n => (abs_norm _).symm

omit [CompleteSpace H] in
/-- If the weights do not vanish, the kernel of the shift is the line of `e 0`. -/
theorem ker_shiftOp (hw : ∀ n, w n ≠ 0) : (shiftOp e w).ker = 𝕜 ∙ e 0 := by
  ext x
  rw [← eigenspace_zero, mem_eigenspace_iff, zero_smul, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨⟪e 0, x⟫_𝕜, e.ext_inner fun n => ?_⟩
    rcases n with _ | n
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1, RCLike.ofReal_one,
        one_pow, mul_one]
    · have h1 := mem_graph_shiftOp_iff.1 h n
      rw [inner_zero_right, zero_eq_mul] at h1
      rw [inner_smul_right, e.orthonormal.2 n.succ_ne_zero, mul_zero,
        h1.resolve_left (hw n)]
  · rintro ⟨c, rfl⟩
    have := (shiftOp e w).graph.smul_mem c basis_zero_mem_graph_shiftOp
    rwa [Prod.smul_mk, smul_zero] at this

/-- If the weights do not vanish, the adjoint of the shift is injective. -/
theorem ker_adjoint_shiftOp (hw : ∀ n, w n ≠ 0) : (shiftOp e w)†.ker = ⊥ := by
  rw [ker_adjoint dense_domain_shiftOp, eq_bot_iff]
  intro y hy
  refine (Submodule.mem_bot 𝕜).2 (e.ext_inner fun n => ?_)
  obtain ⟨u, -, hu⟩ := (mem_graph_iff _).1 (basis_succ_mem_graph_shiftOp (e := e) (w := w) n)
  have h1 : ⟪w n • e n, y⟫_𝕜 = 0 := hy _ ⟨u, hu⟩
  rw [inner_smul_left, mul_eq_zero, map_eq_zero] at h1
  rw [h1.resolve_left (hw n), inner_zero_right]

/-- **An operator with index one**: a weighted shift with non-zero weights that tend to infinity. -/
theorem isFredholm_shiftOp (hw : ∀ n, w n ≠ 0) (hw' : Tendsto (fun n => ‖w n‖) atTop atTop) :
    (shiftOp e w).IsFredholm := by
  have h1 := (hasCompactEmbedding_shiftOp (e := e) hw').count_lt_top 1
  refine (isFredholm_iff isClosed_shiftOp).2
    ⟨finiteDimensional_ker_of_count_lt_top one_pos h1,
      isClosed_range_of_count_lt_top isClosed_shiftOp one_pos h1, ?_⟩
  rw [← ker_adjoint dense_domain_shiftOp, ker_adjoint_shiftOp hw]
  infer_instance

theorem index_shiftOp (hw : ∀ n, w n ≠ 0) (hw' : Tendsto (fun n => ‖w n‖) atTop atTop) :
    (shiftOp e w).index = 1 := by
  rw [(isFredholm_shiftOp hw hw').index_eq dense_domain_shiftOp, ker_shiftOp hw,
    ker_adjoint_shiftOp hw, finrank_bot, finrank_span_singleton (e.orthonormal.ne_zero 0)]
  rfl

end shift

/-! ### Examples with numbers -/

variable (𝕜) in
/-- The standard Hilbert basis of `ℓ²(ι)`. -/
noncomputable def standardBasis (ι : Type*) : HilbertBasis ι 𝕜 (lp (fun _ : ι => 𝕜) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)

/-- The operator `e n ↦ n • e n` on `ℓ²(ℕ)` is self-adjoint, has compact embedding, and has
exactly three eigenvalues `l` with `l ^ 2 < 5`. -/
example : let T := diagOp (standardBasis 𝕜 ℕ) (fun n => ((n : ℝ) : 𝕜))
    IsSelfAdjoint T ∧ T.HasCompactEmbedding ∧ T.count 5 = 3 := by
  refine ⟨isSelfAdjoint_diagOp fun n => RCLike.conj_ofReal _, ?_, ?_⟩
  · rw [hasCompactEmbedding_diagOp_iff, Nat.cofinite_eq_atTop]
    refine tendsto_natCast_atTop_atTop.congr fun n => ?_
    rw [RCLike.norm_ofReal, Nat.abs_cast]
  · rw [count_diagOp]
    have : {n : ℕ | ‖(((n : ℝ) : 𝕜))‖ ^ 2 < 5} = ({0, 1, 2} : Finset ℕ) := by
      ext n
      rw [Set.mem_ofPred_eq, RCLike.norm_ofReal, Nat.abs_cast]
      have h : ((n : ℝ) ^ 2 < 5) ↔ n ^ 2 < 5 := by exact_mod_cast Iff.rfl
      rw [h]
      constructor
      · intro h1
        have : n < 3 := by nlinarith
        interval_cases n <;> simp
      · intro h1
        simp at h1
        rcases h1 with rfl | rfl | rfl <;> norm_num
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    rfl

/-- The identity of `ℓ²(ℕ)` does not have compact embedding: there are infinitely many eigenvalues
below `2`, and none below `1`. -/
example : let T := diagOp (standardBasis 𝕜 ℕ) (fun _ => (1 : 𝕜))
    ¬T.HasCompactEmbedding ∧ T.count 2 = ⊤ ∧ T.count 1 = 0 := by
  have h2 : (diagOp (standardBasis 𝕜 ℕ)
      fun _ => (1 : 𝕜)).count 2 = ⊤ := by
    rw [count_diagOp]
    norm_num
  refine ⟨fun h => (h.count_lt_top 2).ne h2, h2, ?_⟩
  rw [count_diagOp]
  norm_num

/-- The annihilation operator `e (n + 1) ↦ √(n + 1) • e n` on `ℓ²(ℕ)` has the index `1`, and its
adjoint, the creation operator, has the index `-1`. -/
example : let A := shiftOp (standardBasis 𝕜 ℕ) (fun n => ((√(n + 1) : ℝ) : 𝕜))
    A.index = 1 ∧ A†.index = -1 := by
  have hw (n : ℕ) : ((√(n + 1) : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 n.cast_add_one_pos).ne'
  have hw' : Tendsto (fun n : ℕ => ‖((√(n + 1) : ℝ) : 𝕜)‖) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  refine ⟨index_shiftOp hw hw', ?_⟩
  rw [(isFredholm_shiftOp hw hw').index_adjoint dense_domain_shiftOp, index_shiftOp hw hw']

end LinearPMap
