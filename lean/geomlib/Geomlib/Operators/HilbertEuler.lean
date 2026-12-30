/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.GreenOperator
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Euler number of a Hilbert complex and its small eigenvalues

Let `d q : K q → K (q + 1)` be closed densely defined operators between Hilbert spaces with
`d (q + 1) (d q x) = 0`. The operator `x ↦ (d x, d† x)` in the degree `q` is
`LinearPMap.laplaceRoot (d (q - 1)) (d q)`, and `LinearPMap.count E` of this operator is the number
of the eigenvalues of `d† d + d d†` below `E`. If these numbers are finite for one `E > 0`, and zero
in almost all degrees, their alternating sum is the Euler number of the complex. The reason is that
`d` maps the eigenvectors with a positive eigenvalue in the degree `q`, as far as they are
orthogonal to the kernel of `d`, isomorphically to eigenvectors in the degree `q + 1`.

No spectral theorem is used: the numbers are defined by the variational principle, and the vector
`x` orthogonal to the kernel of `T` corresponds to the `y` orthogonal to the kernel of `T†` with
`T† y = x`.

## Main definitions

* `LinearPMap.countPos T E`: the number of the positive eigenvalues of `T† T` below `E`.
* `LinearPMap.Cohomology d q`: the quotient of the kernel of `d q` by the range of `d (q - 1)`.

## Main results

* `LinearPMap.count_eq_add_of_orthogonal`: the number of eigenvalues is additive for a decomposition
  into two orthogonal subspaces which respects the operator.
* `LinearPMap.count_eq_finrank_ker_add`: the eigenvalue zero.
* `LinearPMap.countPos_adjoint`: `T† T` and `T T†` have the same positive eigenvalues.
* `LinearPMap.count_laplaceRoot`: the eigenvalues of `d† d + d d†`.
* `LinearPMap.finiteDimensional_cohomology_and_sum_eq`: the theorem on the Euler number.
-/

open Module
open scoped LinearPMap InnerProductSpace

namespace LinearPMap

section count

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] {T : H →ₗ.[𝕜] K} {E : ℝ}

/-! ### Two orthogonal subspaces -/

private theorem exists_add_eq {a b : ℕ∞} {N : ℕ} (h : (N : ℕ∞) ≤ a + b) :
    ∃ m n : ℕ, m + n = N ∧ (m : ℕ∞) ≤ a ∧ (n : ℕ∞) ≤ b := by
  induction a using ENat.recTopCoe with
  | top => exact ⟨N, 0, rfl, le_top, by simp⟩
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact ⟨0, N, zero_add N, by simp, le_top⟩
    | coe b =>
      have h1 : N ≤ a + b := by exact_mod_cast h
      exact ⟨min N a, N - min N a, by omega, by exact_mod_cast min_le_right N a,
        by exact_mod_cast (show N - min N a ≤ b by omega)⟩

/-- **The number of eigenvalues below `E` is additive**: if the orthogonal projection to `M` maps
the domain of `T` into itself, and `T` maps `M` and its complement to orthogonal vectors, it is the
sum of the numbers for the restrictions of `T` to `M` and to `Mᗮ`. -/
theorem count_eq_add_of_orthogonal (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    (hdom : ∀ u ∈ T.domain, M.starProjection u ∈ T.domain)
    (h : ∀ u v : T.domain, (u : H) ∈ M → (v : H) ∈ Mᗮ → ⟪T u, T v⟫_𝕜 = 0) :
    T.count E = (T.domRestrict M).count E + (T.domRestrict Mᗮ).count E := by
  have hsub (u : H) (hu : u ∈ T.domain) : u - M.starProjection u ∈ T.domain :=
    T.domain.sub_mem hu (hdom u hu)
  have hmem (u : H) : u - M.starProjection u ∈ Mᗮ := M.sub_starProjection_mem_orthogonal u
  have key (u v : T.domain) (hu : (u : H) ∈ M) (hv : (v : H) ∈ Mᗮ) :
      ‖((u + v : T.domain) : H)‖ ^ 2 = ‖(u : H)‖ ^ 2 + ‖(v : H)‖ ^ 2 ∧
        ‖T (u + v)‖ ^ 2 = ‖T u‖ ^ 2 + ‖T v‖ ^ 2 := by
    refine ⟨?_, ?_⟩
    · have h1 := norm_add_pow_two (𝕜 := 𝕜) (u : H) v
      rw [Submodule.inner_right_of_mem_orthogonal hu hv] at h1
      simpa using h1
    · have h1 := norm_add_pow_two (𝕜 := 𝕜) (T u) (T v)
      rw [h u v hu hv] at h1
      simpa [map_add] using h1
  refine le_antisymm ?_ (ENat.forall_natCast_le_iff_le.1 fun N hN => ?_)
  · by_cases htop : (T.domRestrict M).count E = ⊤ ∨ (T.domRestrict Mᗮ).count E = ⊤
    · rcases htop with h0 | h0 <;> simp [h0]
    · rw [not_or] at htop
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop.1
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop.2
      obtain ⟨l, hl⟩ := count_le_natCast_iff.1 hm.ge
      obtain ⟨l', hl'⟩ := count_le_natCast_iff.1 hn.ge
      let P : H →ₗ[𝕜] H := M.starProjection
      let f : T.domain →ₗ[𝕜] (Fin m → 𝕜) × (Fin n → 𝕜) :=
        (l ∘ₗ (P ∘ₗ T.domain.subtype).codRestrict (T.domRestrict M).domain fun u =>
          ⟨M.starProjection_apply_mem _, hdom u u.2⟩).prod
        (l' ∘ₗ ((LinearMap.id - P) ∘ₗ T.domain.subtype).codRestrict (T.domRestrict Mᗮ).domain
          fun u => ⟨hmem u, hsub u u.2⟩)
      refine (count_le_finrank f fun u hu => ?_).trans (le_of_eq ?_)
      · have h1 := hl _ (congrArg Prod.fst hu)
        have h2 := hl' _ (congrArg Prod.snd hu)
        let a : T.domain := ⟨M.starProjection u, hdom u u.2⟩
        let b : T.domain := ⟨u - M.starProjection u, hsub u u.2⟩
        have h3 : a + b = u := Subtype.ext (add_sub_cancel _ _)
        obtain ⟨h4, h5⟩ := key a b (M.starProjection_apply_mem _) (hmem u)
        rw [h3] at h4 h5
        rw [h4, h5, mul_add]
        exact add_le_add h1 h2
      · rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, ← hm, ← hn, Nat.cast_add]
  · obtain ⟨m, n, rfl, hm, hn⟩ := exists_add_eq hN
    obtain ⟨v, hv⟩ := natCast_le_count_iff.1 hm
    obtain ⟨w, hw⟩ := natCast_le_count_iff.1 hn
    let V : Fin m ⊕ Fin n → T.domain :=
      Sum.elim (fun i => ⟨v i, (v i).2.2⟩) fun i => ⟨w i, (w i).2.2⟩
    have h1 := card_le_count (T := T) (E := E) V fun c hc => by
      let a := ∑ i, c (.inl i) • v i
      let b := ∑ i, c (.inr i) • w i
      have h2 : ∑ i, c i • V i = (⟨a, a.2.2⟩ : T.domain) + ⟨b, b.2.2⟩ := by
        refine Subtype.ext ?_
        rw [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_add]
        change _ = (a : H) + b
        simp only [a, b, V, Submodule.coe_sum, Submodule.coe_smul, Sum.elim_inl, Sum.elim_inr]
      obtain ⟨h4, h5⟩ := key ⟨a, a.2.2⟩ ⟨b, b.2.2⟩ a.2.1 b.2.1
      rw [h2, h4, h5, mul_add]
      have h6 (h0 : (fun i => c (.inl i)) ≠ 0) :
          ‖T ⟨a, a.2.2⟩‖ ^ 2 < E * ‖(a : H)‖ ^ 2 := hv _ h0
      have h7 (h0 : (fun i => c (.inr i)) ≠ 0) :
          ‖T ⟨b, b.2.2⟩‖ ^ 2 < E * ‖(b : H)‖ ^ 2 := hw _ h0
      have h8 {x : H} {hx : x ∈ T.domain} (h0 : x = 0) : ‖T ⟨x, hx⟩‖ ^ 2 = E * ‖x‖ ^ 2 := by
        subst h0
        rw [show (⟨0, hx⟩ : T.domain) = 0 from rfl, map_zero]
        simp
      by_cases h0 : (fun i => c (.inl i)) = 0
      · have h9 : (a : H) = 0 := by
          rw [show a = 0 from Finset.sum_eq_zero fun i _ => by
            rw [show c (.inl i) = 0 from congrFun h0 i, zero_smul], Submodule.coe_zero]
        refine add_lt_add_of_le_of_lt (h8 h9).le (h7 fun h10 => hc (funext fun i => ?_))
        rcases i with i | i
        exacts [congrFun h0 i, congrFun h10 i]
      · by_cases h10 : (fun i => c (.inr i)) = 0
        · have h9 : (b : H) = 0 := by
            rw [show b = 0 from Finset.sum_eq_zero fun i _ => by
              rw [show c (.inr i) = 0 from congrFun h10 i, zero_smul], Submodule.coe_zero]
          exact add_lt_add_of_lt_of_le (h6 h0) (h8 h9).le
        · exact add_lt_add (h6 h0) (h7 h10)
    simpa using h1

/-! ### The eigenvalue zero -/

private theorem apply_eq_zero {u : T.domain} (h : (u : H) ∈ T.ker) : T u = 0 := by
  obtain ⟨v, hv, h0⟩ := mem_ker_iff.1 h
  rwa [← show v = u from Subtype.ext hv.symm]

private theorem mem_domain {u : H} (h : u ∈ T.ker) : u ∈ T.domain := by
  obtain ⟨v, rfl, -⟩ := mem_ker_iff.1 h
  exact v.2

/-- If the domain has finite dimension and all eigenvalues are smaller than `E`, their number is the
dimension of the domain. -/
theorem count_eq_finrank_domain [FiniteDimensional 𝕜 T.domain]
    (h : ∀ u : T.domain, u ≠ 0 → ‖T u‖ ^ 2 < E * ‖(u : H)‖ ^ 2) :
    T.count E = finrank 𝕜 T.domain := by
  refine le_antisymm (count_le_finrank LinearMap.id fun u hu => ?_) ?_
  · rw [show u = 0 from hu, map_zero]
    simp
  · have h1 : T.IsBelow E ⊤ := fun x _ hx => h x hx
    have h2 := h1.rank_le_count
    rwa [rank_top, ← finrank_eq_rank, map_natCast] at h2

private theorem count_eq_finrank_domain_of_eq_zero [FiniteDimensional 𝕜 T.domain]
    (h : ∀ u, T u = 0) (hE : 0 < E) : T.count E = finrank 𝕜 T.domain :=
  count_eq_finrank_domain fun x hx => by
    rw [h, norm_zero, zero_pow two_ne_zero]
    exact mul_pos hE (pow_pos (norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)) 2)

/-- Two operators with the same domain and the same norms on two subspaces. -/
private theorem count_domRestrict_eq {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K']
    {T' : H →ₗ.[𝕜] K'} {M M' : Submodule 𝕜 H} (h : M ⊓ T.domain = M' ⊓ T'.domain)
    (h' : ∀ (x : H) (hx : x ∈ T.domain) (hx' : x ∈ T'.domain), x ∈ M →
      ‖T' ⟨x, hx'⟩‖ = ‖T ⟨x, hx⟩‖) :
    (T.domRestrict M).count E = (T'.domRestrict M').count E :=
  count_eq_of_linearEquiv (T := T.domRestrict M) (T' := T'.domRestrict M') (LinearEquiv.ofEq _ _ h)
    (fun _ => rfl) (fun u => h' u u.2.2 (h.le u.2).2 u.2.1) E

variable (T E) in
/-- **The number of the positive eigenvalues of `T† T` below `E`**, by the variational principle:
the number for the restriction of `T` to the orthogonal complement of the kernel. -/
noncomputable def countPos : ℕ∞ := (T.domRestrict T.kerᗮ).count E

/-- The number of all eigenvalues below `E > 0` is the multiplicity of the eigenvalue zero and the
number of the positive ones. -/
theorem count_eq_finrank_ker_add [FiniteDimensional 𝕜 T.ker] (hE : 0 < E) :
    T.count E = finrank 𝕜 T.ker + T.countPos E := by
  have h1 : (T.domRestrict T.ker).domain = T.ker := inf_eq_left.2 fun _ => mem_domain
  have h2 : FiniteDimensional 𝕜 (T.domRestrict T.ker).domain := by rw [h1]; infer_instance
  rw [count_eq_add_of_orthogonal T.ker
    (fun u _ => mem_domain (T.ker.starProjection_apply_mem u))
    fun u v hu _ => by rw [apply_eq_zero hu, inner_zero_left],
    count_eq_finrank_domain_of_eq_zero (T := T.domRestrict T.ker)
      (fun u => apply_eq_zero (T := T) (u := ⟨u, u.2.2⟩) u.2.1) hE, h1, countPos]

/-- Example: for an injective operator all eigenvalues are positive. -/
example (h : T.ker = ⊥) (hE : 0 < E) : T.countPos E = T.count E := by
  have : FiniteDimensional 𝕜 T.ker := by rw [h]; infer_instance
  rw [count_eq_finrank_ker_add hE, h, finrank_bot, Nat.cast_zero, zero_add]

/-! ### The operators `T† T` and `T T†` -/

variable [CompleteSpace H] [CompleteSpace K]

private theorem countPos_le_adjoint (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (hr : _root_.IsClosed (Set.range T)) : T.countPos E ≤ T†.countPos E := by
  have := hT.hasOrthogonalProjection_ker
  let S : H →L[𝕜] K := ContinuousLinearMap.adjoint (pseudoInverse hT hr)
  have h1 (u : H) (hu : u ∈ T.kerᗮ) : (S u, u) ∈ T†.graph := by
    have h2 := adjoint_pseudoInverse_mem_graph hT hr hd u
    rwa [(T.ker.starProjection_apply_eq_zero_iff).2 hu, sub_zero] at h2
  have h2 (u : H) : S u ∈ T†.kerᗮ := by
    rw [ker_adjoint hd]
    exact Submodule.le_orthogonal_orthogonal _ (adjoint_pseudoInverse_mem_range hT hr u)
  have h3 (u : H) (hu : u ∈ T.kerᗮ) : ∃ hu' : S u ∈ T†.domain, T† ⟨S u, hu'⟩ = u := by
    obtain ⟨y, hy, hy'⟩ := (mem_graph_iff _).1 (h1 u hu)
    have h4 : (y : K) = S u := hy
    exact ⟨h4 ▸ y.2, (congrArg _ (Subtype.ext h4.symm)).trans hy'⟩
  let J : (T.domRestrict T.kerᗮ).domain →ₗ[𝕜] (T†.domRestrict T†.kerᗮ).domain :=
    ((S : H →ₗ[𝕜] K) ∘ₗ Submodule.subtype _).codRestrict _ fun u => ⟨h2 u, (h3 u u.2.1).1⟩
  refine count_le_count_of_linearMap J fun u hu => ?_
  obtain ⟨h4, h5⟩ := h3 u u.2.1
  have h6 : ‖(u : H)‖ ^ 2 ≤ ‖T ⟨u, u.2.2⟩‖ * ‖S u‖ := by
    have h7 : ⟪T† ⟨S u, h4⟩, (u : H)⟫_𝕜 = ⟪S u, T ⟨u, u.2.2⟩⟫_𝕜 :=
      adjoint_isFormalAdjoint hd ⟨S u, h4⟩ ⟨u, u.2.2⟩
    rw [h5] at h7
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), h7, mul_comm]
    exact re_inner_le_norm _ _
  change ‖T† ⟨S u, h4⟩‖ ^ 2 < E * ‖S u‖ ^ 2
  change ‖T ⟨u, u.2.2⟩‖ ^ 2 < E * ‖(u : H)‖ ^ 2 at hu
  rw [h5]
  have h8 : 0 < ‖(u : H)‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at hu
    exact absurd hu (by simp)
  have h9 : 0 < ‖S u‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero] at h6
    exact h6.not_gt (pow_pos h8 2)
  refine lt_of_mul_lt_mul_left ?_ (sq_nonneg ‖(u : H)‖)
  calc ‖(u : H)‖ ^ 2 * ‖(u : H)‖ ^ 2 ≤ (‖T ⟨u, u.2.2⟩‖ * ‖S u‖) * (‖T ⟨u, u.2.2⟩‖ * ‖S u‖) := by
        gcongr
    _ = ‖T ⟨u, u.2.2⟩‖ ^ 2 * ‖S u‖ ^ 2 := by ring
    _ < E * ‖(u : H)‖ ^ 2 * ‖S u‖ ^ 2 := by gcongr
    _ = ‖(u : H)‖ ^ 2 * (E * ‖S u‖ ^ 2) := by ring

/-- **`T† T` and `T T†` have the same positive eigenvalues**: the numbers below every `E` agree, if
the range of `T` is closed. -/
theorem countPos_adjoint (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (hr : _root_.IsClosed (Set.range T)) : T†.countPos E = T.countPos E := by
  refine le_antisymm ?_ (countPos_le_adjoint hT hd hr)
  have h1 := countPos_le_adjoint (E := E) (adjoint_isClosed hd) (adjoint_dense hT.isClosable hd)
    (isClosed_range_adjoint hT hd hr)
  rwa [hT.adjoint_adjoint hd] at h1

end count

/-! ### Two consecutive operators -/

section complex

variable {𝕜 H₀ H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂] [CompleteSpace H₀] [CompleteSpace H₁] {A : H₀ →ₗ.[𝕜] H₁}
  {B : H₁ →ₗ.[𝕜] H₂} {E : ℝ}

/-- **The eigenvalues of `B† B + A A†` below `E`**: zero, with the harmonic vectors, the positive
eigenvalues of `A A†` and those of `B† B`. -/
theorem count_laplaceRoot (hA : Dense (A.domain : Set H₀)) (hB' : B.IsClosed)
    (hAB : ∀ x, A x ∈ B.ker) [FiniteDimensional 𝕜 (B.ker ⊓ A†.ker : Submodule 𝕜 H₁)] (hE : 0 < E) :
    (laplaceRoot A B).count E =
      finrank 𝕜 (B.ker ⊓ A†.ker : Submodule 𝕜 H₁) + A†.countPos E + B.countPos E := by
  have := hB'.hasOrthogonalProjection_ker
  have := (adjoint_isClosed hA).hasOrthogonalProjection_ker
  have h1 : B.kerᗮ ≤ A†.ker := orthogonal_ker_le_ker_adjoint hAB hA
  have h2 : A†.kerᗮ ≤ B.ker := by
    have h3 := Submodule.orthogonal_le h1
    rwa [Submodule.orthogonal_orthogonal] at h3
  have hsub {M : Submodule 𝕜 H₁} [M.HasOrthogonalProjection] (u : H₁) :
      u - M.starProjection u ∈ Mᗮ := M.sub_starProjection_mem_orthogonal u
  -- the splitting for `ker B`
  rw [count_eq_add_of_orthogonal (T := laplaceRoot A B) B.ker (fun u hu => ?_)
    fun u v hu hv => ?_]
  rotate_left
  · refine ⟨mem_domain (B.ker.starProjection_apply_mem u), ?_⟩
    rw [← sub_sub_cancel u (B.ker.starProjection u)]
    exact A†.domain.sub_mem hu.2 (mem_domain (h1 (hsub u)))
  · rw [laplaceRoot_apply, laplaceRoot_apply, WithLp.prod_inner_apply]
    have h3 : B ⟨u, u.2.1⟩ = 0 := apply_eq_zero hu
    have h4 : A† ⟨v, v.2.2⟩ = 0 := apply_eq_zero (h1 hv)
    simp [h3, h4]
  -- on `ker B` the operator is `A†`, on the complement it is `B`
  have h5 : ((laplaceRoot A B).domRestrict B.kerᗮ).count E = B.countPos E := by
    refine count_domRestrict_eq (le_antisymm (inf_le_inf_left _ inf_le_left) fun u hu =>
      ⟨hu.1, hu.2, mem_domain (h1 hu.1)⟩) fun u hu hu' h => ?_
    have h4 : A† ⟨u, hu.2⟩ = 0 := apply_eq_zero (h1 h)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_laplaceRoot, h4]
    simp
  have h6 : ((laplaceRoot A B).domRestrict B.ker).count E = (A†.domRestrict B.ker).count E := by
    refine count_domRestrict_eq (le_antisymm (inf_le_inf_left _ inf_le_right) fun u hu =>
      ⟨hu.1, mem_domain hu.1, hu.2⟩) fun u hu hu' h => ?_
    have h4 : B ⟨u, hu.1⟩ = 0 := apply_eq_zero h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_laplaceRoot, h4]
    simp
  -- the splitting of `ker B` for `ker A†`
  have h7 : ((A†.domRestrict B.ker).domRestrict A†.ker).domain = B.ker ⊓ A†.ker :=
    le_antisymm (fun u hu => ⟨hu.2.1, hu.1⟩) fun u hu => ⟨hu.2, hu.1, mem_domain hu.2⟩
  have h8 : FiniteDimensional 𝕜 ((A†.domRestrict B.ker).domRestrict A†.ker).domain := by
    rw [h7]
    infer_instance
  have h9 : ((A†.domRestrict B.ker).domRestrict A†.kerᗮ).count E = A†.countPos E :=
    count_domRestrict_eq (le_antisymm (inf_le_inf_left _ inf_le_right) fun u hu =>
      ⟨hu.1, h2 hu.1, hu.2⟩) fun u hu hu' h => rfl
  rw [h5, h6, count_eq_add_of_orthogonal (T := A†.domRestrict B.ker) A†.ker (fun u hu => ⟨?_, ?_⟩)
    fun u v hu _ => ?_, h9, count_eq_finrank_domain_of_eq_zero (fun u => ?_) hE, h7]
  · exact apply_eq_zero (T := A†) (u := ⟨u, u.2.2.2⟩) u.2.1
  · rw [← sub_sub_cancel u (A†.ker.starProjection u)]
    exact B.ker.sub_mem hu.1 (h2 (hsub u))
  · exact mem_domain (A†.ker.starProjection_apply_mem u)
  · rw [show A†.domRestrict B.ker u = 0 from apply_eq_zero (T := A†) (u := ⟨u, u.2.2⟩) hu,
      inner_zero_left]

end complex

/-! ### The Euler number -/

variable {𝕜 : Type*} [RCLike 𝕜] {K : ℕ → Type*} [∀ q, NormedAddCommGroup (K q)]
  [∀ q, InnerProductSpace 𝕜 (K q)] [∀ q, CompleteSpace (K q)]

/-- The cohomology of a sequence of operators in the degree `q`: `ker d_q / range d_{q-1}`. -/
def Cohomology (d : ∀ q, K q →ₗ.[𝕜] K (q + 1)) : ℕ → Type _
  | 0 => (d 0).ker ⧸ (⊥ : Submodule 𝕜 (d 0).ker)
  | q + 1 => (d (q + 1)).ker ⧸ (LinearMap.range (d q).toFun).submoduleOf (d (q + 1)).ker

noncomputable instance (d : ∀ q, K q →ₗ.[𝕜] K (q + 1)) : ∀ q, AddCommGroup (Cohomology d q)
  | 0 => inferInstanceAs (AddCommGroup (_ ⧸ _))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))

noncomputable instance (d : ∀ q, K q →ₗ.[𝕜] K (q + 1)) : ∀ q, Module 𝕜 (Cohomology d q)
  | 0 => inferInstanceAs (Module 𝕜 (_ ⧸ _))
  | _ + 1 => inferInstanceAs (Module 𝕜 (_ ⧸ _))

omit [∀ q, CompleteSpace (K q)] in
/-- Example: if `d 0` is defined everywhere and is zero, the cohomology in the degree `0` is the
whole space. -/
example (d : ∀ q, K q →ₗ.[𝕜] K (q + 1)) (h : d 0 = (0 : K 0 →ₗ[𝕜] K 1).toPMap ⊤) :
    Nonempty (Cohomology d 0 ≃ₗ[𝕜] K 0) := by
  have h1 : (d 0).ker = ⊤ := by rw [h, ker_toPMap, LinearMap.ker_zero]
  exact ⟨(Submodule.quotEquivOfEqBot _ rfl).trans (LinearEquiv.ofTop _ h1)⟩

/-- In an alternating sum the terms which occur in two consecutive degrees cancel. -/
private theorem finsum_cancel {n h c : ℕ → ℕ} (h0 : n 0 = h 0 + c 0)
    (h1 : ∀ q, n (q + 1) = h (q + 1) + c q + c (q + 1)) (hfin : n.support.Finite) :
    ∑ᶠ q, (-1 : ℤ) ^ q * h q = ∑ᶠ q, (-1 : ℤ) ^ q * n q := by
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have h2 (q : ℕ) (hq : N < q) : n q = 0 := by
    by_contra h3
    exact hq.not_ge (hN h3)
  have h3 (q : ℕ) (hq : N < q) : h q = 0 ∧ c q = 0 := by
    have h4 := h2 q hq
    cases q with
    | zero => omega
    | succ q => rw [h1] at h4; omega
  have h4 (u : ℕ → ℕ) (hu : ∀ q, N < q → u q = 0) :
      ∑ᶠ q, (-1 : ℤ) ^ q * u q = ∑ q ∈ Finset.range (N + 2), (-1 : ℤ) ^ q * u q :=
    finsum_eq_sum_of_support_subset _ fun q hq => by
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h5
      exact hq (by simp [hu q (by omega)])
  have h5 (M : ℕ) : ∑ q ∈ Finset.range (M + 1), (-1 : ℤ) ^ q * n q =
      ∑ q ∈ Finset.range (M + 1), (-1 : ℤ) ^ q * h q + (-1) ^ M * c M := by
    induction M with
    | zero => simp [h0]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M + 1), h1]
      push_cast
      ring
  rw [h4 h fun q hq => (h3 q hq).1, h4 n h2, h5, (h3 (N + 1) (by omega)).2]
  simp

/-- **The Euler number of a Hilbert complex is the alternating sum of the numbers of small
eigenvalues.** `T.count E` is the number of the eigenvalues of `T† T` below `E`, by the variational
principle; for `T x = (d x, d† x)` this operator is `d† d + d d†`. -/
theorem finiteDimensional_cohomology_and_sum_eq (d : ∀ q, K q →ₗ.[𝕜] K (q + 1))
    (hd : ∀ q, Dense ((d q).domain : Set (K q))) (hc : ∀ q, (d q).IsClosed)
    (h2 : ∀ q, LinearMap.range (d q).toFun ≤ (d (q + 1)).ker) {E : ℝ} (hE : 0 < E) (n : ℕ → ℕ)
    (hn0 : (d 0).count E = n 0) (hn : ∀ q, (laplaceRoot (d q) (d (q + 1))).count E = n (q + 1))
    (hfin : n.support.Finite) :
    (∀ q, FiniteDimensional 𝕜 (Cohomology d q)) ∧
      ∑ᶠ q, (-1 : ℤ) ^ q * finrank 𝕜 (Cohomology d q) = ∑ᶠ q, (-1 : ℤ) ^ q * n q := by
  -- the harmonic vectors and the closed ranges
  have hd' (q : ℕ) (x : (d q).domain) : d q x ∈ (d (q + 1)).ker := h2 q ⟨x, rfl⟩
  have hker : FiniteDimensional 𝕜 (d 0).ker :=
    finiteDimensional_ker_of_count_lt_top hE (hn0 ▸ ENat.natCast_lt_top _)
  have hker' (q : ℕ) : FiniteDimensional 𝕜 ((d (q + 1)).ker ⊓ (d q)†.ker : Submodule 𝕜 _) := by
    rw [← ker_laplaceRoot]
    exact finiteDimensional_ker_of_count_lt_top hE (hn q ▸ ENat.natCast_lt_top _)
  have hr (q : ℕ) : _root_.IsClosed (Set.range (d q)) :=
    isClosed_range_of_isClosed_range_laplaceRoot' (hd q) (hc q) (hc (q + 1)) (hd' q)
      (isClosed_range_of_count_lt_top (isClosed_laplaceRoot (hd q) (hc (q + 1))) hE
        (hn q ▸ ENat.natCast_lt_top _))
  -- the numbers `h` of harmonic vectors and `c` of positive eigenvalues of `d† d`
  have h3 : (d 0).count E = finrank 𝕜 (d 0).ker + (d 0).countPos E := count_eq_finrank_ker_add hE
  have h4 (q : ℕ) := count_laplaceRoot (E := E) (hd q) (hc (q + 1)) (hd' q) hE
  simp only [countPos_adjoint (hc _) (hd _) (hr _), hn] at h4
  rw [hn0] at h3
  have h5 (q : ℕ) : (d q).countPos E ≠ ⊤ := by
    intro h0
    cases q with
    | zero => rw [h0, add_top] at h3; exact ENat.natCast_ne_top _ h3
    | succ q => have h6 := h4 q; rw [h0, add_top] at h6; exact ENat.natCast_ne_top _ h6
  choose c hc' using fun q => ENat.ne_top_iff_exists.1 (h5 q)
  simp only [← hc'] at h3 h4
  -- the harmonic vectors represent the cohomology
  let e0 : Cohomology d 0 ≃ₗ[𝕜] (d 0).ker := Submodule.quotEquivOfEqBot _ rfl
  let e (q : ℕ) : ((d (q + 1)).ker ⊓ (d q)†.ker : Submodule 𝕜 _) ≃ₗ[𝕜] Cohomology d (q + 1) :=
    harmonicEquiv (hd q) (hc (q + 1)) (hd' q) (hr q)
  refine ⟨fun q => ?_, finsum_cancel (c := c) ?_ (fun q => ?_) hfin⟩
  · cases q with
    | zero => exact e0.symm.finiteDimensional
    | succ q => exact (e q).finiteDimensional
  · rw [e0.finrank_eq]
    exact_mod_cast h3
  · rw [← (e q).finrank_eq]
    exact_mod_cast h4 q


/-- **Example: the formula of Euler and Poincaré.** Let the spaces `K q` have finite dimension, zero
in almost all degrees, and let the operators be bounded by a constant. For large `E` all eigenvalues
are smaller than `E`, their numbers are the dimensions of the spaces `K q`, and the theorem says
that the alternating sums of `dim K q` and of the dimensions of the cohomology are equal. -/
example [∀ q, FiniteDimensional 𝕜 (K q)] (d : ∀ q, K q →L[𝕜] K (q + 1))
    (h2 : ∀ q x, d (q + 1) (d q x) = 0) {C : ℝ} (hC : ∀ q, ‖d q‖ ≤ C)
    (hfin : (Function.support fun q => finrank 𝕜 (K q)).Finite) :
    ∑ᶠ q, (-1 : ℤ) ^ q *
        finrank 𝕜 (Cohomology (fun q => (d q : K q →ₗ[𝕜] K (q + 1)).toPMap ⊤) q) =
      ∑ᶠ q, (-1 : ℤ) ^ q * finrank 𝕜 (K q) := by
  have hd (q : ℕ) : Dense (((d q : K q →ₗ[𝕜] K (q + 1)).toPMap ⊤).domain : Set (K q)) :=
    dense_univ
  have h1 (q : ℕ) (u : K q) : ‖d q u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]
    have := (d q).le_of_opNorm_le (hC q) u
    gcongr
  have h1' (q : ℕ) (u : K (q + 1)) : ‖ContinuousLinearMap.adjoint (d q) u‖ ^ 2 ≤
      C ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]
    have := (ContinuousLinearMap.adjoint (d q)).le_of_opNorm_le
      ((LinearIsometryEquiv.norm_map _ _).trans_le (hC q)) u
    gcongr
  have h3 {q : ℕ} {u : K q} (hu : u ≠ 0) : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  refine (finiteDimensional_cohomology_and_sum_eq _ hd (fun q => isClosed_toPMap (d q)) ?_
    (E := 2 * C ^ 2 + 1) (by positivity) (fun q => finrank 𝕜 (K q)) ?_ (fun q => ?_) hfin).2
  · rintro q _ ⟨x, rfl⟩
    rw [ker_toPMap]
    exact h2 q x
  · refine (count_eq_finrank_domain fun u hu => ?_).trans (congrArg _ (finrank_top _ _))
    have h4 : ‖d 0 u‖ ^ 2 ≤ _ := h1 0 u
    have h5 := h3 (u := (u : K 0)) fun h => hu (Subtype.ext h)
    change ‖d 0 u‖ ^ 2 < _
    nlinarith [sq_nonneg C]
  · have h6 : ((d q : K q →ₗ[𝕜] K (q + 1)).toPMap ⊤)† =
        (ContinuousLinearMap.adjoint (d q) : K (q + 1) →ₗ[𝕜] K q).toPMap ⊤ :=
      (d q).toPMap_adjoint_eq_adjoint_toPMap_of_dense dense_univ
    have h7 : (laplaceRoot ((d q : K q →ₗ[𝕜] K (q + 1)).toPMap ⊤)
        ((d (q + 1) : K (q + 1) →ₗ[𝕜] K (q + 1 + 1)).toPMap ⊤)).domain = ⊤ :=
      top_inf_eq _ |>.trans (by rw [h6]; rfl)
    have h8 (u : K (q + 1)) (hu : u ∈ ((d q : K q →ₗ[𝕜] K (q + 1)).toPMap ⊤)†.domain) :
        ((d q : K q →ₗ[𝕜] K (q + 1)).toPMap ⊤)† ⟨u, hu⟩ = ContinuousLinearMap.adjoint (d q) u := by
      revert hu
      rw [h6]
      exact fun _ => rfl
    refine (count_eq_finrank_domain fun u hu => ?_).trans (by rw [h7, finrank_top])
    have h4 := h1 (q + 1) u
    have h5 := h3 (u := (u : K (q + 1))) fun h => hu (Subtype.ext h)
    have h9 := h1' q u
    rw [norm_sq_laplaceRoot, h8]
    change ‖d (q + 1) u‖ ^ 2 + _ < _
    linarith

end LinearPMap
