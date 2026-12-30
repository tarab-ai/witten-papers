/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Highest-weight vectors in unitary representations

Context (true and complete): pure mathematics, linear algebra. A representation of a compact Lie
algebra on an inner product space `V` is described by its operators: symmetric operators `H i` which
commute, the Cartan generators, and raising operators `e`, with `[H i, e] = α i • e` for a root
`α : ι → ℝ`. The positive roots are those with `0 < ∑ f i α i` for a fixed functional `f`. The space
`V` may have infinite dimension; no Lie algebra is needed for the statements.

Mathlib has primitive vectors for `sl₂` (`IsSl2Triple.HasPrimitiveVectorWith`) and the roots of
semisimple Lie algebras, but no highest-weight vectors for representations of these.

## Main statements

* `LinearMap.IsHighest H R v`: `v` is a joint eigenvector of the `H i`, and all raising operators
  annihilate it.
* `LinearMap.exists_isHighest`: an invariant subspace `N ≠ 0` of finite dimension contains a
  highest-weight vector `v ≠ 0`, and its weight is real.
* `LinearMap.eq_bot_or_eq_of_isHighest`: let `K` be invariant under a set `G` of symmetric
  operators, and let every vector of `K` be in an invariant subspace of finite dimension. If all
  highest-weight vectors in `K` are multiples of one vector, then `K` is irreducible: an invariant
  subspace of `K` is `0` or `K`.
* `LinearMap.finiteDimensional_of_isHighest`: such a `K` has finite dimension.
* `LinearMap.apply_adjoint_eq_zero`: a highest-weight vector of the weight `0` is annihilated by the
  lowering operators too.

The example at the end is the representation of `so(3)` on `ℂ²`.
-/

open Module Module.End InnerProductSpace

namespace LinearMap

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- `v` is a joint eigenvector of all `H i`, and all operators in `R` annihilate it. -/
def IsHighest (H : ι → V →ₗ[𝕜] V) (R : Set (V →ₗ[𝕜] V)) (v : V) : Prop :=
  (∃ l : ι → ℝ, ∀ i, H i v = (l i : 𝕜) • v) ∧ ∀ e ∈ R, e v = 0

/-- The operators in `R` raise the weights: `[H i, e] = α i • e` with `0 < ∑ f i α i`. -/
def IsRaising [Fintype ι] (H : ι → V →ₗ[𝕜] V) (R : Set (V →ₗ[𝕜] V)) (f : ι → ℝ) : Prop :=
  ∀ e ∈ R, ∃ α : ι → ℝ, 0 < ∑ i, f i * α i ∧ ∀ i v, H i (e v) = e (H i v) + (α i : 𝕜) • e v

variable {H : ι → V →ₗ[𝕜] V} {R G : Set (V →ₗ[𝕜] V)}

/-- **Existence of highest-weight vectors**: a subspace `N ≠ 0` of finite dimension which is
invariant under the Cartan generators and the raising operators contains a highest-weight vector
`v ≠ 0`. -/
theorem exists_isHighest [Fintype ι] {f : ι → ℝ} (hH : ∀ i, (H i).IsSymmetric)
    (hc : ∀ i j v, H i (H j v) = H j (H i v)) (hR : IsRaising H R f) {N : Submodule 𝕜 V}
    [FiniteDimensional 𝕜 N] (hN : N ≠ ⊥) (h1 : ∀ i, ∀ v ∈ N, H i v ∈ N)
    (h2 : ∀ e ∈ R, ∀ v ∈ N, e v ∈ N) : ∃ v ∈ N, v ≠ 0 ∧ IsHighest H R v := by
  classical
  have hN' : Nontrivial N := N.nontrivial_iff_ne_bot.2 hN
  set T : V →ₗ[𝕜] V := ∑ i, (f i : 𝕜) • H i with hT
  have hT' (v : V) : T v = ∑ i, (f i : 𝕜) • H i v := by simp [hT]
  have hTN : ∀ v ∈ N, T v ∈ N := fun v hv => by
    rw [hT']
    exact N.sum_mem fun i _ => N.smul_mem _ (h1 i v hv)
  have hTs : (T.restrict hTN).IsSymmetric := fun v w => by
    change ⟪T v, (w : V)⟫_𝕜 = ⟪(v : V), T w⟫_𝕜
    rw [hT', hT', sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hH i]
  -- the largest eigenvalue `μ` of `∑ f i H i` on `N`
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, hTs.eigenvalues rfl j ≤ hTs.eigenvalues rfl m :=
    have : Nonempty (Fin (finrank 𝕜 N)) := ⟨⟨0, finrank_pos⟩⟩
    Finite.exists_max _
  set μ := hTs.eigenvalues rfl m
  have hmax (c : ℝ) (w : V) (hw : w ∈ N) (h : T w = (c : 𝕜) • w) (h0 : w ≠ 0) : c ≤ μ := by
    have h3 : HasEigenvalue (T.restrict hTN) (c : 𝕜) :=
      hasEigenvalue_of_hasEigenvector (x := ⟨w, hw⟩)
        ⟨mem_eigenspace_iff.2 (Subtype.ext h), fun h4 => h0 (congrArg Subtype.val h4)⟩
    obtain ⟨j, hj⟩ := hTs.exists_eigenvalues_eq rfl h3
    exact (RCLike.ofReal_inj.1 hj).symm.trans_le (hm j)
  -- its eigenspace
  set M : Submodule 𝕜 V := N ⊓ eigenspace T (μ : 𝕜)
  have hM (v : V) : v ∈ M ↔ v ∈ N ∧ T v = (μ : 𝕜) • v := by
    rw [Submodule.mem_inf, mem_eigenspace_iff]
  have : FiniteDimensional 𝕜 M := Submodule.finiteDimensional_of_le inf_le_left
  have hM0 : Nontrivial M := by
    have h3 := (hTs.hasEigenvector_eigenvectorBasis rfl m)
    refine ⟨⟨⟨_, (hM _).2 ⟨(hTs.eigenvectorBasis rfl m).2,
      congrArg Subtype.val (mem_eigenspace_iff.1 h3.1)⟩⟩, 0, fun h4 => h3.2 ?_⟩⟩
    have h5 := congrArg Subtype.val h4
    exact Subtype.ext h5
  have hHM (i : ι) : ∀ v ∈ M, H i v ∈ M := fun v hv => by
    obtain ⟨h3, h4⟩ := (hM v).1 hv
    refine (hM _).2 ⟨h1 i v h3, ?_⟩
    rw [← map_smul, ← h4, hT', hT', map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc]
  -- a joint eigenvector
  have h3 := IsSymmetric.iSup_iInf_eq_top_of_commute (T := fun i => (H i).restrict (hHM i))
    (fun i v w => hH i v w) fun i j _ => LinearMap.ext fun v => Subtype.ext (hc i j v)
  obtain ⟨χ, hχ⟩ : ∃ χ : ι → 𝕜, (⨅ i, eigenspace ((H i).restrict (hHM i)) (χ i)) ≠ ⊥ := by
    by_contra! h4
    simp only [h4, iSup_bot] at h3
    exact bot_ne_top h3
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  have hv1 (i : ι) := mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv i)
  have hv0' : (v : V) ≠ 0 := fun h4 => hv0 (Subtype.ext h4)
  have hreal (i : ι) : ((RCLike.re (χ i) : ℝ) : 𝕜) = χ i :=
    RCLike.conj_eq_iff_re.1 (IsSymmetric.conj_eigenvalue_eq_self
      (T := (H i).restrict (hHM i)) (fun v w => hH i v w)
        (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (hv1 i), hv0⟩))
  obtain ⟨hvN, hvT⟩ := (hM v).1 v.2
  refine ⟨v, hvN, hv0', ⟨fun i => RCLike.re (χ i), fun i => ?_⟩, fun e he => ?_⟩
  · rw [hreal]
    exact congrArg Subtype.val (hv1 i)
  -- a raising operator would give a larger eigenvalue
  obtain ⟨α, hα, h4⟩ := hR e he
  by_contra h5
  have h6 : T (e v) = ((μ + ∑ i, f i * α i : ℝ) : 𝕜) • e v := by
    have h7 : e (T v) = ∑ i, (f i : 𝕜) • e (H i v) := by simp only [hT', map_sum, map_smul]
    rw [hT']
    simp only [h4, smul_add, Finset.sum_add_distrib]
    rw [← h7, hvT, map_smul, RCLike.ofReal_add, add_smul, RCLike.ofReal_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_smul, RCLike.ofReal_mul]
  linarith [hmax _ _ (h2 e he v hvN) h6 h5]

section irreducible

variable [Fintype ι] {f : ι → ℝ} {K : Submodule 𝕜 V} {v₀ : V}

/-- The core of the two theorems below: in the situation of `eq_bot_or_eq_of_isHighest` an invariant
subspace `N ≠ 0` contains an invariant subspace of finite dimension which is equal to `K`. -/
private theorem exists_finiteDimensional_eq (hH : ∀ i, (H i).IsSymmetric)
    (hc : ∀ i j v, H i (H j v) = H j (H i v)) (hR : IsRaising H R f) (hG : ∀ T ∈ G, T.IsSymmetric)
    (hHG : ∀ i, H i ∈ G) (hRG : ∀ e ∈ R, e ∈ Submodule.span 𝕜 G) (hK : ∀ T ∈ G, ∀ v ∈ K, T v ∈ K)
    (hfin : ∀ v ∈ K, ∃ N : Submodule 𝕜 V, FiniteDimensional 𝕜 N ∧ v ∈ N ∧ ∀ T ∈ G, ∀ w ∈ N, T w ∈ N)
    (h1 : ∀ v ∈ K, IsHighest H R v → v ∈ 𝕜 ∙ v₀) {N : Submodule 𝕜 V} (hNK : N ≤ K)
    (hN : ∀ T ∈ G, ∀ v ∈ N, T v ∈ N) (hN0 : N ≠ ⊥) : FiniteDimensional 𝕜 K ∧ N = K := by
  -- an invariant subspace `N' ≠ 0` contains `v₀ ≠ 0`, also if we intersect it with a smaller one
  have key (N' : Submodule 𝕜 V) (h2 : N' ≤ K) (h3 : ∀ T ∈ G, ∀ v ∈ N', T v ∈ N') (h4 : N' ≠ ⊥) :
      ∃ N₁ ≤ N', FiniteDimensional 𝕜 N₁ ∧ (∀ T ∈ G, ∀ v ∈ N₁, T v ∈ N₁) ∧ v₀ ∈ N₁ ∧ v₀ ≠ 0 := by
    obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
    obtain ⟨N₂, h5, h6, h7⟩ := hfin ψ (h2 hψ)
    have h8 : ∀ T ∈ G, ∀ v ∈ N₂ ⊓ N', T v ∈ N₂ ⊓ N' :=
      fun T hT v hv => ⟨h7 T hT v hv.1, h3 T hT v hv.2⟩
    have : FiniteDimensional 𝕜 ↥(N₂ ⊓ N') := Submodule.finiteDimensional_of_le inf_le_left
    have h10 : ∀ e ∈ R, ∀ v ∈ N₂ ⊓ N', e v ∈ N₂ ⊓ N' := fun e he v hv =>
      Submodule.span_induction (p := fun T _ => T v ∈ N₂ ⊓ N') (fun T hT => h8 T hT v hv)
        (Submodule.zero_mem _) (fun T T' _ _ h h' => Submodule.add_mem _ h h')
        (fun c T _ h => Submodule.smul_mem _ c h) (hRG e he)
    obtain ⟨v, hv, hv0, h9⟩ := exists_isHighest hH hc hR (N := N₂ ⊓ N')
      (fun h => hψ0 ((Submodule.mem_bot 𝕜).1 (h ▸ ⟨h6, hψ⟩))) (fun i => h8 _ (hHG i)) h10
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h1 v (h2 hv.2) h9)
    have hc0 : c ≠ 0 := fun h => hv0 (by rw [h, zero_smul])
    exact ⟨N₂ ⊓ N', inf_le_right, this, h8, (Submodule.smul_mem_iff _ hc0).1 hv,
      fun h => hv0 (by rw [h, smul_zero])⟩
  obtain ⟨N₁, h2, h3, h4, h5, h6⟩ := key N hNK hN hN0
  have h7 : N₁ᗮ ⊓ K = ⊥ := by
    by_contra h8
    obtain ⟨N₂, h9, -, -, h10, -⟩ := key (N₁ᗮ ⊓ K) inf_le_right (fun T hT v hv =>
      ⟨fun w hw => by rw [← hG T hT]; exact hv.1 _ (h4 T hT w hw), hK T hT v hv.2⟩) h8
    exact h6 (inner_self_eq_zero.1 ((h9 h10).1 v₀ h5))
  have h8 : N₁ = K := by
    have h9 := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (h2.trans hNK)
    rwa [h7, sup_bot_eq] at h9
  exact ⟨h8 ▸ h3, le_antisymm hNK (h8.symm.le.trans h2)⟩

/-- **A criterion for irreducibility.** Let `K` be invariant under a set `G` of symmetric operators
which contains the Cartan generators and spans the raising operators, and let every vector of `K` be
in an invariant subspace of finite dimension. If all highest-weight vectors in `K` are multiples of
one vector, then every invariant subspace of `K` is `0` or `K`. -/
theorem eq_bot_or_eq_of_isHighest (hH : ∀ i, (H i).IsSymmetric)
    (hc : ∀ i j v, H i (H j v) = H j (H i v)) (hR : IsRaising H R f) (hG : ∀ T ∈ G, T.IsSymmetric)
    (hHG : ∀ i, H i ∈ G) (hRG : ∀ e ∈ R, e ∈ Submodule.span 𝕜 G) (hK : ∀ T ∈ G, ∀ v ∈ K, T v ∈ K)
    (hfin : ∀ v ∈ K, ∃ N : Submodule 𝕜 V, FiniteDimensional 𝕜 N ∧ v ∈ N ∧ ∀ T ∈ G, ∀ w ∈ N, T w ∈ N)
    (h1 : ∀ v ∈ K, IsHighest H R v → v ∈ 𝕜 ∙ v₀) {N : Submodule 𝕜 V} (hNK : N ≤ K)
    (hN : ∀ T ∈ G, ∀ v ∈ N, T v ∈ N) : N = ⊥ ∨ N = K :=
  or_iff_not_imp_left.2 fun h =>
    (exists_finiteDimensional_eq hH hc hR hG hHG hRG hK hfin h1 hNK hN h).2

/-- In the situation of `eq_bot_or_eq_of_isHighest` the space `K` has finite dimension. -/
theorem finiteDimensional_of_isHighest (hH : ∀ i, (H i).IsSymmetric)
    (hc : ∀ i j v, H i (H j v) = H j (H i v)) (hR : IsRaising H R f) (hG : ∀ T ∈ G, T.IsSymmetric)
    (hHG : ∀ i, H i ∈ G) (hRG : ∀ e ∈ R, e ∈ Submodule.span 𝕜 G) (hK : ∀ T ∈ G, ∀ v ∈ K, T v ∈ K)
    (hfin : ∀ v ∈ K, ∃ N : Submodule 𝕜 V, FiniteDimensional 𝕜 N ∧ v ∈ N ∧ ∀ T ∈ G, ∀ w ∈ N, T w ∈ N)
    (h1 : ∀ v ∈ K, IsHighest H R v → v ∈ 𝕜 ∙ v₀) : FiniteDimensional 𝕜 K := by
  rcases eq_or_ne K ⊥ with rfl | h
  · infer_instance
  · exact (exists_finiteDimensional_eq hH hc hR hG hHG hRG hK hfin h1 le_rfl hK h).1

end irreducible

/-- **The weight zero.** Let `e` be a raising operator and `e'` its adjoint, a lowering operator. If
`v` is annihilated by `e` and by the commutator `[e, e']`, then also `e' v = 0`. The commutator is a
combination of the Cartan generators; so a highest-weight vector of the weight `0` is annihilated by
all generators, and spans a trivial representation. -/
theorem apply_adjoint_eq_zero {e e' : V →ₗ[𝕜] V} (h : ∀ v w, ⟪e' v, w⟫_𝕜 = ⟪v, e w⟫_𝕜) {v : V}
    (hc : e (e' v) - e' (e v) = 0) (hv : e v = 0) : e' v = 0 := by
  rw [hv, map_zero, sub_zero] at hc
  exact inner_self_eq_zero.1 ((h _ _).trans (by rw [hc, inner_zero_right]))

/-! ### Example -/

/-- The three Pauli matrices, which are twice the generators of the spin representation. -/
private noncomputable def pauli : Fin 3 → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  fun i => Matrix.toEuclideanLin
    (![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] i)

private theorem isSymmetric_pauli (i : Fin 3) : (pauli i).IsSymmetric := by
  refine Matrix.isSymmetric_toEuclideanLin_iff.2 ?_
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp

/-- **The spin representation of `so(3)` is irreducible**: the only subspaces of `ℂ²` which are
invariant under the three Pauli matrices are `0` and `ℂ²`. Here `H = σ₃`, the raising operator is
`σ₁ + i σ₂`, with the root `2`, and the highest-weight vectors are the multiples of `(1, 0)`. -/
example {N : Submodule ℂ (EuclideanSpace ℂ (Fin 2))} (hN : ∀ i, ∀ v ∈ N, pauli i v ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  refine eq_bot_or_eq_of_isHighest (ι := Unit) (H := fun _ => pauli 2)
    (R := {pauli 0 + Complex.I • pauli 1}) (G := Set.range pauli) (f := fun _ => 1) (K := ⊤)
    (v₀ := EuclideanSpace.single 0 1) (fun _ => isSymmetric_pauli 2) (fun _ _ _ => rfl) ?_ ?_
    (fun _ => ⟨2, rfl⟩) ?_ (fun _ _ _ _ => Submodule.mem_top) (fun v _ => ⟨⊤, inferInstance,
      Submodule.mem_top, fun _ _ _ _ => Submodule.mem_top⟩) ?_ le_top ?_
  · rintro _ rfl
    refine ⟨fun _ => 2, by simp, fun _ v => ?_⟩
    ext a
    fin_cases a <;> simp [pauli, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    · ring
    · linear_combination (-4 * v 0) * Complex.I_sq
  · rintro _ ⟨i, rfl⟩
    exact isSymmetric_pauli i
  · rintro _ rfl
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rintro v - ⟨-, h⟩
    have h1 := congrArg (fun w => w 0) (h _ rfl)
    have h2 : v 1 = 0 := by
      simp [pauli, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] at h1
      linear_combination h1 / 2 + v 1 / 2 * Complex.I_sq
    refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
    ext a
    fin_cases a <;> simp [h2]
  · rintro _ ⟨i, rfl⟩
    exact hN i

end LinearMap
