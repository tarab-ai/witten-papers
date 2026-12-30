/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.LowEnergy
import Geomlib.Operators.Supercharge

/-!
# Counting low-energy vectors by the index

Let `Q n` be supercharges for one grading, with compact embedding and all with the same super-index
`d`. Suppose that the even vectors `v n` with `‖v n‖ = 1` and `Q n (v n) → 0` are described, for
large `n`, by linear maps `J n` from a fixed space `L`. The non-zero eigenvalues of `(Q n) ^ 2` come
in pairs of an even and an odd one, so the index gives relations between the dimension of `L`, the
number `d` and the number of odd low-energy vectors.

## Main results

* `LinearPMap.IsSupercharge.finrank_le_superIndex_add`: `dim L ≤ d + dim L'`, if the odd low-energy
  vectors are controlled by a space `L'` and the index is at most `d`. The variant
  `eventually_finrank_le_superIndex_add` needs no bound for the index.
* `LinearPMap.IsSupercharge.exists_equiv_ker`: if there are no odd low-energy vectors, and if every
  even low-energy sequence is asymptotic to some `J n w`, then `dim L = d`, and for large `n` the
  projection to the kernel of `Q n` maps `J n L` isomorphically to this kernel. The variant
  `eventually_equiv_ker` is for an index that depends on `n`.

In `finrank_le_superIndex_add` and `exists_equiv_ker` it is a conclusion that `L` has finite
dimension.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

namespace LinearPMap.IsSupercharge

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {γ : H →L[𝕜] H} {Q : ℕ → H →ₗ.[𝕜] H} {d : ℤ}

/-- **The lower bound for the index.** `Q n` are supercharges with compact embedding. There are
asymptotically isometric maps `J n` from `L` to the even vectors with `Q n (J n v) → 0`. The odd
low-energy sequences are controlled by a space `L'`: no sequence of odd unit vectors in the kernels
of the maps `P n` has `Q n v_n → 0`. Then `dim M ≤ index + dim L'` for large `n`, for every subspace
`M` of `L` of finite dimension. -/
theorem eventually_finrank_le_superIndex_add (h : ∀ n, IsSupercharge γ (Q n))
    (hc : ∀ n, (Q n).HasCompactEmbedding)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] (J : ∀ n, L →ₗ[𝕜] (Q n).domain)
    (heven : ∀ n v, γ (J n v) = J n v)
    (h1 : ∀ v, Tendsto (fun n => ‖(J n v : H)‖) atTop (𝓝 ‖v‖))
    (h2 : ∀ v, Tendsto (fun n => ‖Q n (J n v)‖) atTop (𝓝 0))
    {L' : Type*} [AddCommGroup L'] [Module 𝕜 L'] [FiniteDimensional 𝕜 L'] (P : ℕ → H →ₗ[𝕜] L')
    (h3 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (Q (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      (∀ k, γ (v k) = -v k) → (∀ k, P (φ k) (v k) = 0) →
        ¬Tendsto (fun k => ‖Q (φ k) (v k)‖) atTop (𝓝 0))
    (M : Submodule 𝕜 L) [FiniteDimensional 𝕜 M] :
    ∀ᶠ n in atTop, (Module.finrank 𝕜 M : ℤ) ≤ superIndex γ (Q n) + Module.finrank 𝕜 L' := by
  -- the odd eigenvalues below some `E`
  obtain ⟨E, hE, hodd⟩ := eventually_count_le_finrank (T := fun n => oddToEven γ (Q n))
    (fun n => P n ∘ₗ γ.oddPart.subtype ∘ₗ (oddToEven γ (Q n)).domain.subtype)
    fun φ hφ v hv1 hv2 hv3 => h3 φ hφ
      (fun k => ⟨(v k : γ.oddPart), mem_domain_of_mem_domain_part (v k).2⟩) hv1
      (fun k => (v k : γ.oddPart).2) hv2 hv3
  -- the maps `J n` as maps to the domain of the part from the even to the odd vectors
  let J' (n : ℕ) : L →ₗ[𝕜] (evenToOdd γ (Q n)).domain :=
    LinearMap.codRestrict _ (LinearMap.codRestrict γ.evenPart ((Q n).domain.subtype ∘ₗ J n)
      (heven n)) fun v => (h n).reduces.mem_domain_part_iff.2 (J n v).2
  have heven' := eventually_finrank_le_count (T := fun n => evenToOdd γ (Q n)) (l := atTop)
    (fun n => J' n ∘ₗ M.subtype) (fun v => h1 v) (fun v => h2 v) hE
  filter_upwards [hodd, heven'] with n hn hn'
  have h4 := (hc n).count_lt_top E
  rw [(h n).count_eq_add, ENat.add_lt_top] at h4
  have h5 := (h n).superIndex_eq_toNat_sub (hc n) hE
  have h6 := ENat.toNat_le_toNat hn (ENat.natCast_ne_top _)
  have h7 := ENat.toNat_le_toNat hn' h4.1.ne
  rw [ENat.toNat_natCast] at h6 h7
  lia

/-- **Counting by the index.** `Q n` are supercharges with compact embedding and with super-index at
most `d`. There are asymptotically isometric maps `J n` from `L` to the even vectors with
`Q n (J n v) → 0`. The odd low-energy sequences are controlled by a space `L'`: no sequence of odd
unit vectors in the kernels of the maps `P n` has `Q n v_n → 0`. Then
`dim L ≤ d + dim L'`. -/
theorem finrank_le_superIndex_add (h : ∀ n, IsSupercharge γ (Q n))
    (hc : ∀ n, (Q n).HasCompactEmbedding) (hd : ∀ n, superIndex γ (Q n) ≤ d)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] (J : ∀ n, L →ₗ[𝕜] (Q n).domain)
    (heven : ∀ n v, γ (J n v) = J n v)
    (h1 : ∀ v, Tendsto (fun n => ‖(J n v : H)‖) atTop (𝓝 ‖v‖))
    (h2 : ∀ v, Tendsto (fun n => ‖Q n (J n v)‖) atTop (𝓝 0))
    {L' : Type*} [AddCommGroup L'] [Module 𝕜 L'] [FiniteDimensional 𝕜 L'] (P : ℕ → H →ₗ[𝕜] L')
    (h3 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (Q (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      (∀ k, γ (v k) = -v k) → (∀ k, P (φ k) (v k) = 0) →
        ¬Tendsto (fun k => ‖Q (φ k) (v k)‖) atTop (𝓝 0)) :
    FiniteDimensional 𝕜 L ∧ (Module.finrank 𝕜 L : ℤ) ≤ d + Module.finrank 𝕜 L' := by
  -- every subspace of finite dimension has dimension at most `d + dim L'`
  have key (M : Submodule 𝕜 L) (_ : FiniteDimensional 𝕜 M) :
      (Module.finrank 𝕜 M : ℤ) ≤ d + Module.finrank 𝕜 L' := by
    obtain ⟨n, hn⟩ := (eventually_finrank_le_superIndex_add h hc J heven h1 h2 P h3 M).exists
    exact hn.trans (by linarith [hd n])
  have hfin : FiniteDimensional 𝕜 L := by
    by_contra hinf
    have h8 : Cardinal.aleph0 ≤ Module.rank 𝕜 L := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank
      ((Cardinal.natCast_le_aleph0 (n := Module.finrank 𝕜 L' + d.toNat + 1)).trans h8)
    have h9 := key (Submodule.span 𝕜 (Set.range f)) (.span_of_finite 𝕜 (Set.finite_range f))
    rw [finrank_span_eq_card hf, Fintype.card_fin] at h9
    have := d.self_le_toNat
    push_cast at h9
    lia
  refine ⟨hfin, ?_⟩
  have h8 := key ⊤ inferInstance
  rwa [finrank_top] at h8

/-- **The even zero vectors for large `n`.** Suppose that there are no odd low-energy sequences and
that every even one is, along a subsequence, asymptotic to some `J n w`. If `L` has finite dimension
or the index is bounded, then for large `n` the index is `dim L`, the kernel of `Q n` is even, and
`J n` followed by the projection to it is an isomorphism `e`. The last condition determines `e`; so
`e` commutes with all unitary maps that commute with `J n` and `Q n`. -/
theorem eventually_equiv_ker (h : ∀ n, IsSupercharge γ (Q n))
    (hc : ∀ n, (Q n).HasCompactEmbedding)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] (J : ∀ n, L →ₗ[𝕜] (Q n).domain)
    (heven : ∀ n v, γ (J n v) = J n v)
    (h1 : ∀ v, Tendsto (fun n => ‖(J n v : H)‖) atTop (𝓝 ‖v‖))
    (h2 : ∀ v, Tendsto (fun n => ‖Q n (J n v)‖) atTop (𝓝 0))
    (hodd : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (Q (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      (∀ k, γ (v k) = -v k) → ¬Tendsto (fun k => ‖Q (φ k) (v k)‖) atTop (𝓝 0))
    (hsplit : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (Q (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      (∀ k, γ (v k) = v k) → Tendsto (fun k => ‖Q (φ k) (v k)‖) atTop (𝓝 0) →
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ w : L,
          Tendsto (fun k => ‖(v (j k) : H) - J (φ (j k)) w‖) atTop (𝓝 0))
    (hfin : FiniteDimensional 𝕜 L ∨ ∃ d : ℤ, ∀ n, superIndex γ (Q n) ≤ d) :
    FiniteDimensional 𝕜 L ∧ ∀ᶠ n in atTop, superIndex γ (Q n) = Module.finrank 𝕜 L ∧
      (Q n).ker ≤ γ.evenPart ∧ ∃ e : L ≃ₗ[𝕜] (Q n).ker, ∀ v, (J n v : H) - e v ∈ (Q n).kerᗮ := by
  have hodd' (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : ∀ k, (Q (φ k)).domain)
      (hv1 : ∀ k, ‖(v k : H)‖ = 1) (hv2 : ∀ k, γ (v k) = -v k)
      (_ : ∀ k, (0 : H →ₗ[𝕜] PUnit.{1}) (v k) = 0) := hodd φ hφ v hv1 hv2
  replace hfin : FiniteDimensional 𝕜 L := hfin.elim id fun ⟨d, hd⟩ =>
    (finrank_le_superIndex_add h hc hd J heven h1 h2 (fun _ => 0) hodd').1
  have hle := eventually_finrank_le_superIndex_add h hc J heven h1 h2 (fun _ => 0) hodd' ⊤
  simp only [Module.finrank_zero_of_subsingleton (M := PUnit.{1}), Nat.cast_zero, add_zero,
    finrank_top] at hle
  have hfker (n : ℕ) : FiniteDimensional 𝕜 (Q n).ker := (hc n).finiteDimensional_ker
  -- for large `n` there is no odd zero vector
  have h3 : ∀ᶠ n in atTop, ∀ x ∈ (Q n).ker, γ x = -x → x = 0 := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hcon
    push Not at hφ'
    choose x hx hx' hx0 using hφ'
    have hx1 (k : ℕ) : ((‖x k‖⁻¹ : ℝ) : 𝕜) • x k ∈ (Q (φ k)).ker := Submodule.smul_mem _ _ (hx k)
    choose v hv hv' using fun k => mem_ker_iff.1 (hx1 k)
    refine hodd φ hφ v (fun k => ?_) (fun k => ?_) ?_
    · rw [← hv, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx0 k))]
    · rw [← hv, _root_.map_smul, hx', smul_neg]
    · simp only [hv', norm_zero, tendsto_const_nhds]
  -- for large `n` no unit vector of the kernel is orthogonal to `J n L`
  have h4 : ∀ᶠ n in atTop, ∀ x ∈ (Q n).ker, γ x = x → (∀ v, ⟪(J n v : H), x⟫_𝕜 = 0) → x = 0 := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hcon
    push Not at hφ'
    choose x hx hx' hx2 hx0 using hφ'
    have hx1 (k : ℕ) : ((‖x k‖⁻¹ : ℝ) : 𝕜) • x k ∈ (Q (φ k)).ker := Submodule.smul_mem _ _ (hx k)
    choose v hv hv' using fun k => mem_ker_iff.1 (hx1 k)
    have hv1 (k : ℕ) : ‖(v k : H)‖ = 1 := by
      rw [← hv, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx0 k))]
    obtain ⟨j, hj, w, hw⟩ := hsplit φ hφ v hv1 (fun k => by rw [← hv, _root_.map_smul, hx'])
      (by simp only [hv', norm_zero, tendsto_const_nhds])
    -- the distance to `J n w` is at least one
    have h5 (k : ℕ) : 1 ≤ ‖(v (j k) : H) - J (φ (j k)) w‖ := by
      have h6 : ⟪(v (j k) : H), (v (j k) : H) - J (φ (j k)) w⟫_𝕜 = 1 := by
        have h7 : ⟪(v (j k) : H), (J (φ (j k)) w : H)⟫_𝕜 = 0 := by
          rw [inner_eq_zero_symm, ← hv, inner_smul_right, hx2, mul_zero]
        rw [inner_sub_right, h7, inner_self_eq_norm_sq_to_K, hv1]
        simp
      calc (1 : ℝ) = ‖⟪(v (j k) : H), (v (j k) : H) - J (φ (j k)) w⟫_𝕜‖ := by rw [h6, norm_one]
        _ ≤ _ := by simpa [hv1] using
          norm_inner_le_norm (𝕜 := 𝕜) (v (j k) : H) ((v (j k) : H) - J (φ (j k)) w)
    exact absurd (ge_of_tendsto' hw h5) (by norm_num)
  -- so the projection of `J n L` is the kernel, and the kernel has the dimension `d`
  have h5 : ∀ᶠ n in atTop, (Q n).ker ≤ γ.evenPart ∧
      superIndex γ (Q n) = Module.finrank 𝕜 (Q n).ker ∧
      Function.Surjective ((Q n).ker.orthogonalProjectionOnto.toLinearMap ∘ₗ
        (Q n).domain.subtype ∘ₗ J n) := by
    filter_upwards [h3, h4] with n h3 h4
    have hker : (Q n).ker ≤ γ.evenPart := fun x hx => by
      have h6 : γ x ∈ (Q n).ker := by
        rw [mem_ker_iff_mem_graph] at hx ⊢
        simpa using (h n).mem_graph hx
      have h7 := h3 (x - γ x) (Submodule.sub_mem _ hx h6)
        (by rw [_root_.map_sub, (h n).isGrading.apply_apply, neg_sub])
      exact (sub_eq_zero.1 h7).symm
    refine ⟨hker, ?_, ?_⟩
    · have h6 := (h n).superIndex_eq_finrank_sub ((h n).isFredholm (hc n))
      have h7 : γ.oddPart ⊓ (Q n).ker = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => h3 x hx.2 hx.1
      rw [h7, finrank_bot, Nat.cast_zero, sub_zero, inf_eq_right.2 hker] at h6
      exact h6
    · rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro x hx
      refine Subtype.ext (h4 x x.2 (hker x.2) fun v => ?_)
      have h6 := hx _ (LinearMap.mem_range_self _ v)
      rw [Submodule.coe_inner] at h6
      have h7 := Submodule.starProjection_inner_eq_zero (K := (Q n).ker) (J n v : H) x x.2
      rw [inner_sub_left, sub_eq_zero] at h7
      exact h7.trans h6
  refine ⟨hfin, ?_⟩
  filter_upwards [hle, h5] with n hn ⟨hker, hn1, hn2⟩
  have h6 := LinearMap.finrank_le_finrank_of_surjective hn2
  have h7 : Module.finrank 𝕜 L = Module.finrank 𝕜 (Q n).ker := by lia
  refine ⟨by rw [hn1, h7], hker, ?_⟩
  refine ⟨LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    h7).2 hn2, hn2⟩, fun v => ?_⟩
  exact Submodule.sub_starProjection_mem_orthogonal (J n v : H)

/-- **The even zero vectors for large `n`**, for supercharges with the same index `d`. If there are
no odd low-energy sequences and every even one is, along a subsequence, asymptotic to some `J n w`,
then `L` has the dimension `d`, and for large `n` the kernel of `Q n` is even and `J n` followed by
the projection to it is an isomorphism `e`. The last condition determines `e`; so `e` commutes with
all unitary maps that commute with `J n` and `Q n`. -/
theorem exists_equiv_ker (h : ∀ n, IsSupercharge γ (Q n))
    (hc : ∀ n, (Q n).HasCompactEmbedding) (hd : ∀ n, superIndex γ (Q n) = d)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] (J : ∀ n, L →ₗ[𝕜] (Q n).domain)
    (heven : ∀ n v, γ (J n v) = J n v)
    (h1 : ∀ v, Tendsto (fun n => ‖(J n v : H)‖) atTop (𝓝 ‖v‖))
    (h2 : ∀ v, Tendsto (fun n => ‖Q n (J n v)‖) atTop (𝓝 0))
    (hodd : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (Q (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      (∀ k, γ (v k) = -v k) → ¬Tendsto (fun k => ‖Q (φ k) (v k)‖) atTop (𝓝 0))
    (hsplit : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ k, (Q (φ k)).domain, (∀ k, ‖(v k : H)‖ = 1) →
      (∀ k, γ (v k) = v k) → Tendsto (fun k => ‖Q (φ k) (v k)‖) atTop (𝓝 0) →
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ w : L,
          Tendsto (fun k => ‖(v (j k) : H) - J (φ (j k)) w‖) atTop (𝓝 0)) :
    FiniteDimensional 𝕜 L ∧ (Module.finrank 𝕜 L : ℤ) = d ∧
      ∀ᶠ n in atTop, (Q n).ker ≤ γ.evenPart ∧
        ∃ e : L ≃ₗ[𝕜] (Q n).ker, ∀ v, (J n v : H) - e v ∈ (Q n).kerᗮ := by
  obtain ⟨hfin, hev⟩ := eventually_equiv_ker h hc J heven h1 h2 hodd hsplit
    (.inr ⟨d, fun n => (hd n).le⟩)
  obtain ⟨n, hn, -⟩ := hev.exists
  exact ⟨hfin, by rw [← hn, hd], hev.mono fun _ h => h.2⟩

end LinearPMap.IsSupercharge

/-! ### Examples -/

section examples

open LinearPMap

variable {𝕜 E F L : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]

/-- On a space of finite dimension every operator has compact embedding. -/
theorem LinearPMap.hasCompactEmbedding_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (T : E →ₗ.[𝕜] F) : T.HasCompactEmbedding := by
  have := FiniteDimensional.proper_rclike 𝕜 E
  rw [hasCompactEmbedding_iff_seq]
  intro u C h1 _
  obtain ⟨w, _, φ, hφ, h⟩ := (isCompact_closedBall (0 : E) C).tendsto_subseq
    (x := fun n => (u n : E)) fun n => by simpa using h1 n
  exact ⟨w, φ, hφ, h⟩

variable [CompleteSpace E] (A : E →L[𝕜] F) (e : L →ₗᵢ[𝕜] E)

/-- The supercharge of a bounded operator. -/
private noncomputable def supercharge : WithLp 2 (E × F) →ₗ.[𝕜] WithLp 2 (E × F) :=
  offDiag ((A : E →ₗ[𝕜] F).toPMap ⊤)

private noncomputable def evenMap : L →ₗ[𝕜] (supercharge A).domain where
  toFun v := ⟨toLp 2 (e v, 0), ⟨trivial, ((A : E →ₗ[𝕜] F).toPMap ⊤)†.domain.zero_mem⟩⟩
  map_add' v w := Subtype.ext (congrArg (toLp 2) (Prod.ext (e.map_add v w) (add_zero 0).symm))
  map_smul' c v := Subtype.ext (congrArg (toLp 2) (Prod.ext (e.map_smul c v) (smul_zero c).symm))

private theorem coe_evenMap (v : L) :
    (evenMap A e v : WithLp 2 (E × F)) = toLp 2 (e v, 0) := rfl

private theorem norm_evenMap (v : L) : ‖(evenMap A e v : WithLp 2 (E × F))‖ = ‖v‖ := by
  rw [coe_evenMap, prod_norm_eq_of_L2]
  simp

private theorem supercharge_evenMap (v : L) : supercharge A (evenMap A e v) =
    toLp 2 (0, A (e v)) := by
  have h : ((toLp 2 (e v, 0) : WithLp 2 (E × F)), toLp 2 ((0 : E), A (e v))) ∈
      (supercharge A).graph :=
    mem_graph_offDiag_iff.2 ⟨(mem_graph_iff _).2 ⟨⟨e v, trivial⟩, rfl, rfl⟩, Submodule.zero_mem _⟩
  obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 h
  exact (congrArg _ (Subtype.ext hu.symm)).trans hu'

private theorem norm_supercharge_evenMap (v : L) :
    ‖supercharge A (evenMap A e v)‖ = ‖A (e v)‖ := by
  rw [supercharge_evenMap, prod_norm_eq_of_L2]
  simp

variable (𝕜) in
private theorem tendsto_inv_add_one : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹ : 𝕜)) atTop (𝓝 0) := by
  have h := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0 |>.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [Function.comp_def] using h

variable [CompleteSpace F]

private theorem isSupercharge_supercharge :
    IsSupercharge (prodGrading 𝕜 E F) (supercharge A) :=
  isSupercharge_offDiag (isClosed_toPMap A) (by simp)

private theorem superIndex_supercharge [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] :
    superIndex (prodGrading 𝕜 E F) (supercharge A) = (A : E →ₗ[𝕜] F).index := by
  have h := (hasCompactEmbedding_of_finiteDimensional (supercharge A))
  rw [supercharge, superIndex_offDiag, index_toPMap]
  · exact (isFredholm_offDiag_iff (isClosed_toPMap A) (by simp)).1
      ((isSupercharge_supercharge A).isFredholm h)
  · simp

omit [CompleteSpace F] in
/-- If `A x = y` with `‖x‖ ≤ ‖y‖`, then the value of the supercharge at a vector `v` with the odd
component `y` has the norm at least `‖y‖`. -/
private theorem norm_le_of_odd {v w : WithLp 2 (E × F)} (h : (v, w) ∈ (supercharge A).graph)
    {x : E} (hx : A x = v.snd) (hx' : ‖x‖ ≤ ‖v.snd‖) : ‖v.snd‖ ≤ ‖w.fst‖ := by
  have h1 := (mem_graph_adjoint_iff (by simp)).1 (mem_graph_offDiag_iff.1 h).2 ⟨x, trivial⟩
  change ⟪A x, v.snd⟫_𝕜 = ⟪x, w.fst⟫_𝕜 at h1
  rcases (norm_nonneg v.snd).eq_or_lt with h2 | h2
  · rw [← h2]
    exact norm_nonneg _
  refine le_of_mul_le_mul_left ?_ h2
  calc ‖v.snd‖ * ‖v.snd‖ = ‖⟪x, w.fst⟫_𝕜‖ := by
        rw [← h1, hx, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
          abs_of_nonneg (sq_nonneg _), sq]
    _ ≤ ‖x‖ * ‖w.fst‖ := norm_inner_le_norm _ _
    _ ≤ ‖v.snd‖ * ‖w.fst‖ := by gcongr

/-- **Example** with an even kernel that depends on `n`: `A n (x, y) = y - x / (n + 1)` on `𝕜²`, so
that the kernel is spanned by `(n + 1, 1)`. Here `L = 𝕜` and `J n c = (c, 0)`; the index is `1`. -/
example (A : ℕ → WithLp 2 (𝕜 × 𝕜) →L[𝕜] 𝕜)
    (hA : ∀ n z, A n z = z.snd - ((n + 1 : ℝ)⁻¹ : 𝕜) * z.fst) (e : 𝕜 →ₗᵢ[𝕜] WithLp 2 (𝕜 × 𝕜))
    (he : ∀ c, e c = toLp 2 (c, 0)) :
    ∀ᶠ n in atTop, (supercharge (A n)).ker ≤ (prodGrading 𝕜 _ _).evenPart ∧
      ∃ f : 𝕜 ≃ₗ[𝕜] (supercharge (A n)).ker, ∀ v,
        (evenMap (A n) e v : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)) - f v ∈
          (supercharge (A n)).kerᗮ := by
  refine (IsSupercharge.exists_equiv_ker (d := 1) (fun n => isSupercharge_supercharge (A n))
    (fun n => hasCompactEmbedding_of_finiteDimensional _) (fun n => ?_)
    (fun n => evenMap (A n) e) (fun n v => ?_) (fun v => ?_) (fun v => ?_)
    (fun φ hφ v hv1 hv2 hv3 => ?_) (fun φ hφ v hv1 hv2 hv3 => ?_)).2.2
  · have h : Module.finrank 𝕜 (WithLp 2 (𝕜 × 𝕜)) = 2 := by
      rw [(WithLp.linearEquiv 2 𝕜 (𝕜 × 𝕜)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    rw [superIndex_supercharge, LinearMap.index_eq_of_finiteDimensional, h, Module.finrank_self]
    rfl
  · rw [coe_evenMap, prodGrading_apply]
    simp
  · simp only [norm_evenMap, tendsto_const_nhds]
  · have h : Tendsto (fun n : ℕ => ‖((n + 1 : ℝ)⁻¹ : 𝕜)‖ * ‖v‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_add_one 𝕜).norm.mul_const ‖v‖
    refine h.congr fun n => ?_
    simp [norm_supercharge_evenMap, hA, he]
  · refine absurd (ge_of_tendsto' hv3 (b := 1) fun k => ?_) (by norm_num)
    have h1 : (v k : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).fst = 0 :=
      mem_oddPart_prodGrading_iff.1 (hv2 k)
    have h2 : ‖(v k : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).snd‖ = 1 := by
      have := hv1 k
      rwa [prod_norm_eq_of_L2, h1, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (norm_nonneg _)] at this
    rw [← h2]
    refine (norm_le_of_odd (A (φ k)) ((supercharge (A (φ k))).mem_graph (v k))
      (x := toLp 2 (0, (v k : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).snd)) (by simp [hA])
        (by simp)).trans (WithLp.norm_fst_le _ _)
  · have h1 (k : ℕ) : (v k : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).snd = 0 :=
      mem_evenPart_prodGrading_iff.1 (hv2 k)
    have h2 (k : ℕ) : ‖(v k : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).fst‖ = 1 := by
      have := hv1 k
      rwa [prod_norm_eq_of_L2, h1, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (norm_nonneg _)] at this
    have := FiniteDimensional.proper_rclike 𝕜 (WithLp 2 (𝕜 × 𝕜))
    obtain ⟨x, _, j, hj, h⟩ := (isCompact_closedBall (0 : WithLp 2 (𝕜 × 𝕜)) 1).tendsto_subseq
      (x := fun k => (v k : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).fst) fun k => by simp [h2]
    -- the second component of the limit is `0`
    have h3 : x.snd = 0 := by
      have h4 (k : ℕ) : (supercharge (A (φ k)) (v k)).snd =
          A (φ k) (v k : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).fst := by
        obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1
          (mem_graph_offDiag_iff.1 ((supercharge (A (φ k))).mem_graph (v k))).1
        exact hu'.symm.trans (congrArg (A (φ k)) hu)
      have h5 := (squeeze_zero_norm (fun k => WithLp.norm_snd_le _
        (supercharge (A (φ k)) (v k))) hv3).comp hj.tendsto_atTop
      simp only [Function.comp_def, h4, hA] at h5
      have h6 := ((continuous_snd.comp (prod_continuous_ofLp 2 𝕜 𝕜)).tendsto x).comp h
      have h7 := ((continuous_fst.comp (prod_continuous_ofLp 2 𝕜 𝕜)).tendsto x).comp h
      have h8 := h6.sub (((tendsto_inv_add_one 𝕜).comp (hφ.comp hj).tendsto_atTop).mul h7)
      rw [zero_mul, sub_zero] at h8
      exact tendsto_nhds_unique h8 h5
    refine ⟨j, hj, x.fst, ?_⟩
    refine (tendsto_iff_norm_sub_tendsto_zero.1 h).congr fun k => ?_
    have h9 : e x.fst = x := by
      rw [he]
      exact WithLp.ofLp_injective 2 (Prod.ext rfl h3.symm)
    have h10 : (v (j k) : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)) - toLp 2 (x, 0) =
        toLp 2 ((v (j k) : WithLp 2 (WithLp 2 (𝕜 × 𝕜) × 𝕜)).fst - x, 0) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [h1]))
    rw [coe_evenMap, h9, h10, WithLp.norm_toLp_fst]
    rfl

/-- **Example** in which the odd vectors are needed: multiplication by `1 / (n + 1)` on `𝕜` has the
index `0`, but there is an even low-energy vector. With `L' = 𝕜` the bound is `1 ≤ 0 + 1`. -/
example (A : ℕ → 𝕜 →L[𝕜] 𝕜) (hA : ∀ n z, A n z = ((n + 1 : ℝ)⁻¹ : 𝕜) * z) :
    (∀ n, superIndex (prodGrading 𝕜 𝕜 𝕜) (supercharge (A n)) = 0) ∧
      (∀ v : 𝕜, Tendsto (fun n => ‖supercharge (A n) (evenMap (A n) .id v)‖) atTop (𝓝 0)) ∧
      (Module.finrank 𝕜 𝕜 : ℤ) ≤ 0 + Module.finrank 𝕜 𝕜 := by
  have h1 (n : ℕ) : superIndex (prodGrading 𝕜 𝕜 𝕜) (supercharge (A n)) = 0 := by
    rw [superIndex_supercharge, LinearMap.index_eq_of_finiteDimensional]
    simp
  have h2 (v : 𝕜) : Tendsto (fun n => ‖supercharge (A n) (evenMap (A n) .id v)‖) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ‖((n + 1 : ℝ)⁻¹ : 𝕜)‖ * ‖v‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_add_one 𝕜).norm.mul_const ‖v‖
    refine h.congr fun n => ?_
    simp [norm_supercharge_evenMap, hA]
  refine ⟨h1, h2, (IsSupercharge.finrank_le_superIndex_add
    (fun n => isSupercharge_supercharge (A n))
    (fun n => hasCompactEmbedding_of_finiteDimensional _) (fun n => (h1 n).le)
    (fun n => evenMap (A n) .id) (fun n v => ?_) (fun v => ?_) h2
    (fun _ => (sndL 2 𝕜 𝕜 𝕜 : WithLp 2 (𝕜 × 𝕜) →ₗ[𝕜] 𝕜)) fun φ hφ v hv1 hv2 hv3 => ?_).2⟩
  · rw [coe_evenMap, prodGrading_apply]
    simp
  · simp only [norm_evenMap, tendsto_const_nhds]
  · have h3 : (v 0 : WithLp 2 (𝕜 × 𝕜)).fst = 0 := mem_oddPart_prodGrading_iff.1 (hv2 0)
    have h4 : (v 0 : WithLp 2 (𝕜 × 𝕜)).snd = 0 := hv3 0
    have h5 := hv1 0
    rw [prod_norm_eq_of_L2, h3, h4] at h5
    simp at h5

end examples
