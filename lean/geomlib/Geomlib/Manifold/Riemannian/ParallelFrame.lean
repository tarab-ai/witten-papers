/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ParallelTransport

/-!
# Parallel frames along a curve in an arbitrary manifold

`Geomlib.Manifold.Riemannian.ParallelTransport` has parallel fields along a curve in a compact
manifold, on the interval `[0, 1]`. Here the manifold is arbitrary (Hausdorff), and the interval is
`[0, T]`. Instead of a global Parseval frame there is one near the compact set `γ([0, T])`.

## Main definitions

* `IsParsevalFrameOn I U s`: the vector fields `U i` are smooth on the manifold, and
  `u = ∑ ⟪u, Uᵢ⟫ Uᵢ` for the tangent vectors `u` at the points of `s`.

## Main statements

* `IsCompact.exists_isParsevalFrameOn`: such a family exists for a neighbourhood of a compact set.
  For a compact manifold and the set `univ` this is `exists_isParsevalFrame`; see the example.
* `exists_isParallelOn_Icc`: a parallel field on `[0, T]` with a given initial value.
* `exists_parallel_frame`: a parallel orthonormal frame on `[0, T]`.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

/-- **Linear differential equations** on `[0, T]`: the system `zᵢ' = ∑ⱼ Aᵢⱼ(t) zⱼ` with continuous
coefficients has a solution for every initial value. -/
theorem exists_hasDerivWithinAt_eq_sum_mul_Icc {ι : Type*} [Fintype ι] {A : ℝ → ι → ι → ℝ} {T : ℝ}
    (hT : 0 < T) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T)) (z₀ : ι → ℝ) :
    ∃ z : ℝ → ι → ℝ, z 0 = z₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun t => z t i) (∑ j, A t i j * z t j) (Icc 0 T) t := by
  have h1 : MapsTo (fun s : ℝ => T * s) (Icc 0 1) (Icc 0 T) := fun s hs =>
    ⟨mul_nonneg hT.le hs.1, mul_le_of_le_one_right hT.le hs.2⟩
  have h2 : MapsTo (fun t : ℝ => t / T) (Icc 0 T) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  obtain ⟨z, hz0, hz⟩ := exists_hasDerivWithinAt_eq_sum_mul (A := fun s i j => T * A (T * s) i j)
    (fun i j => continuousOn_const.mul ((hA i j).comp (by fun_prop) h1)) z₀
  refine ⟨fun t => z (t / T), by simpa using hz0, fun t ht i => ?_⟩
  have h3 : HasDerivWithinAt (fun t : ℝ => t / T) (1 / T) (Icc 0 T) t :=
    ((hasDerivAt_id t).div_const T).hasDerivWithinAt
  refine (HasDerivWithinAt.scomp (g₁ := fun s => z s i) (h := fun t => t / T) t
    (hz (t / T) (h2 ht) i) h3 h2).congr_deriv ?_
  have h4 : T * (t / T) = t := by field_simp
  rw [h4, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc T, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]

section frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- **A Parseval frame on the set `s`**: smooth vector fields `Uᵢ` of the manifold with
`u = ∑ ⟪u, Uᵢ⟫ Uᵢ` for all tangent vectors `u` at the points of `s`. -/
structure IsParsevalFrameOn {ι : Type*} [Fintype ι] (U : ι → Π x : M, TangentSpace I x)
    (s : Set M) : Prop where
  contMDiff : ∀ i, CMDiff ∞ (T% (U i))
  sum_smul : ∀ x ∈ s, ∀ u : TangentSpace I x, ∑ i, (inner ℝ u (U i x) : ℝ) • U i x = u

variable {I}
variable {ι : Type*} [Fintype ι] {U : ι → Π x : M, TangentSpace I x} {s : Set M}

omit [FiniteDimensional ℝ E] in
/-- A Parseval frame on the whole manifold is a Parseval frame. -/
theorem isParsevalFrameOn_univ : IsParsevalFrameOn I U univ ↔ IsParsevalFrame I U :=
  ⟨fun h => ⟨h.contMDiff, fun x u => h.sum_smul x (mem_univ x) u⟩,
    fun h => ⟨h.contMDiff, fun x _ u => h.sum_smul x u⟩⟩

omit [FiniteDimensional ℝ E] in
theorem IsParsevalFrameOn.mono {s' : Set M} (hU : IsParsevalFrameOn I U s) (hs : s' ⊆ s) :
    IsParsevalFrameOn I U s' :=
  ⟨hU.contMDiff, fun x hx u => hU.sum_smul x (hs hx) u⟩

omit [FiniteDimensional ℝ E] in
theorem IsParsevalFrameOn.sum_inner_mul_inner (hU : IsParsevalFrameOn I U s) {x : M} (hx : x ∈ s)
    (u v : TangentSpace I x) : ∑ i, (inner ℝ u (U i x) : ℝ) * inner ℝ (U i x) v = inner ℝ u v := by
  conv_rhs => rw [← hU.sum_smul x hx u, sum_inner]
  simp only [real_inner_smul_left]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [T2Space M]

/-- **A Parseval frame near a compact set.** The manifold is arbitrary; for the products of local
orthonormal frames with cut-off functions only finitely many are needed. -/
theorem IsCompact.exists_isParsevalFrameOn {K : Set M} (hK : IsCompact K) :
    ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧
      ∃ (N : ℕ) (U : Fin N → Π x : M, TangentSpace I x), IsParsevalFrameOn I U W := by
  classical
  -- orthonormal frames near the points
  have h1 : ∀ x : M, ∃ (d : ℕ) (W : Fin d → Π y : M, TangentSpace I y),
      (∀ i, CMDiff ∞ (T% (W i))) ∧
      ∀ᶠ y in 𝓝 x, ∃ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I y), ∀ i, b i = W i y := by
    intro x
    obtain ⟨W, -, hW, hW'⟩ :=
      exists_contMDiff_orthonormalFrame x (stdOrthonormalBasis ℝ (TangentSpace I x))
    exact ⟨_, W, hW, hW'⟩
  choose d W hW hW' using h1
  -- functions that are `1` near the points and `0` outside of the domains of the frames
  have h2 : ∀ x : M, ∃ f : SmoothBumpFunction I x, tsupport f ⊆
      {y | ∃ b : OrthonormalBasis (Fin (d x)) ℝ (TangentSpace I y), ∀ i, b i = W x i y} := fun x =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hW' x) |>.imp fun f hf => hf.2
  choose f hf using h2
  choose O hO hOo hxO using fun x => eventually_nhds_iff.1 (f x).eventuallyEq_one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hOo fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  -- the sum of the squares is at least `1` near `K`; `θ` is `1` divided by its root there
  let σ : M → ℝ := fun y => ∑ a : t, f a y ^ 2
  have hσ0 : ∀ y, 0 ≤ σ y := fun y => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hσs : CMDiff ∞ σ := ContMDiff.sum fun a _ => (f a).contMDiff.pow 2
  have hσ1 : ∀ y ∈ ⋃ a ∈ t, O a, 1 ≤ σ y := fun y hy => by
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
    have h3 : f a y = 1 := hO a y hya
    have h4 := Finset.single_le_sum (f := fun a : t => f a y ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ (⟨a, ha⟩ : t))
    simpa only [h3, one_pow] using h4
  let g : ℝ → ℝ := fun r => r + (1 - Real.smoothTransition r)
  have hg0 : ∀ r, 0 ≤ r → 0 < g r := fun r hr => by
    rcases lt_or_ge r 1 with h | h
    · have := Real.smoothTransition.lt_one_of_lt_one h
      simp only [g]
      linarith
    · simp only [g, Real.smoothTransition.one_of_one_le h]
      linarith
  have hgs : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.sub Real.smoothTransition.contDiff)
  let χ : t → M → ℝ := fun a y => (√(g (σ y)))⁻¹ * f a y
  have hχs : ∀ a, CMDiff ∞ (χ a) := by
    intro a y
    refine ContMDiffAt.mul ?_ ((f a).contMDiff y)
    have h3 : ContDiffAt ℝ ∞ (fun r : ℝ => (√(g r))⁻¹) (σ y) :=
      (hgs.contDiffAt.sqrt (hg0 _ (hσ0 y)).ne').inv (Real.sqrt_pos.2 (hg0 _ (hσ0 y))).ne'
    exact h3.contMDiffAt.comp y (hσs y)
  have hχ : ∀ y ∈ ⋃ a ∈ t, O a, ∑ a, χ a y ^ 2 = 1 := by
    intro y hy
    have h3 : g (σ y) = σ y := by
      simp only [g, Real.smoothTransition.one_of_one_le (hσ1 y hy), sub_self, add_zero]
    simp only [χ, h3, mul_pow, inv_pow, Real.sq_sqrt (hσ0 y), ← Finset.mul_sum]
    exact inv_mul_cancel₀ (zero_lt_one.trans_le (hσ1 y hy)).ne'
  let V : (Σ a : t, Fin (d a)) → Π y : M, TangentSpace I y := fun p y => χ p.1 y • W p.1 p.2 y
  have hV : IsParsevalFrameOn I V (⋃ a ∈ t, O a) := by
    refine ⟨fun p => fun y => ContMDiffAt.smul_section (hχs p.1 y) (hW p.1 p.2 y),
      fun y hy u => ?_⟩
    rw [Fintype.sum_sigma]
    have h4 : ∀ a : t, ∑ i, (inner ℝ u (V ⟨a, i⟩ y) : ℝ) • V ⟨a, i⟩ y = χ a y ^ 2 • u := by
      intro a
      by_cases h5 : f a y = 0
      · simp [V, χ, h5]
      · obtain ⟨b, hb⟩ := hf a (subset_tsupport _ h5)
        have h6 := b.sum_repr u
        simp only [b.repr_apply_apply, hb] at h6
        conv_rhs => rw [← h6, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [V, real_inner_smul_right, smul_smul, real_inner_comm u]
        congr 1
        ring
    simp only [h4, ← Finset.sum_smul, hχ y hy, one_smul]
  let e := Fintype.equivFin (Σ a : t, Fin (d a))
  refine ⟨_, isOpen_biUnion fun a _ => hOo a, ht, _, fun i => V (e.symm i),
    fun i => hV.contMDiff _, fun y hy u => ?_⟩
  rw [e.symm.sum_comp fun p => (inner ℝ u (V p y) : ℝ) • V p y]
  exact hV.sum_smul y hy u

/-- The compact set `univ` gives the Parseval frame of a compact manifold. -/
example [CompactSpace M] :
    ∃ (N : ℕ) (U : Fin N → Π x : M, TangentSpace I x), IsParsevalFrame I U := by
  obtain ⟨W, -, hW, N, U, hU⟩ := (isCompact_univ (X := M)).exists_isParsevalFrameOn (I := I)
  exact ⟨N, U, isParsevalFrameOn_univ.1 (hU.mono hW)⟩

end frame

section curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {c : ℝ → M} {T : ℝ}

/-- For a Parseval frame `U` near a smooth curve, the scalar products `⟪∇_{c'} Uᵢ, Uⱼ⟫` are
continuous. -/
theorem IsParsevalFrameOn.continuousOn_connection {ι : Type*} [Fintype ι]
    {U : ι → Π x : M, TangentSpace I x} {s : Set M} (hU : IsParsevalFrameOn I U s)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {J : Set ℝ} (hJ : MapsTo c J s) (i j : ι) :
    ContinuousOn (fun t => (inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t))
      (U j (c t)) : ℝ)) J := by
  have h1 : ∀ t ∈ J,
      (inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t)) (U j (c t)) : ℝ) =
        ∑ k, (inner ℝ (velocity I c t) (U k (c t)) : ℝ) *
          inner ℝ (leviCivitaConnection I M (U i) (c t) (U k (c t))) (U j (c t)) := by
    intro t ht
    conv_lhs => rw [← hU.sum_smul (c t) (hJ ht) (velocity I c t), map_sum, sum_inner]
    simp only [map_smul, real_inner_smul_left]
  refine ContinuousOn.congr (Continuous.continuousOn ?_) h1
  refine continuous_finsetSum _ fun k _ => ?_
  refine (contMDiff_inner_velocity hc (hU.contMDiff k)).continuous.mul ?_
  have h2 : CMDiff ∞ fun y => (inner ℝ (leviCivitaConnection I M (U i) y (U k y)) (U j y) : ℝ) :=
    fun y => contMDiffAt_inner_tangent
      (contMDiff_leviCivitaConnection (hU.contMDiff k) (hU.contMDiff i) y) (hU.contMDiff j y)
  exact h2.continuous.comp hc.continuous

variable [T2Space M]

/-- **The scalar product of two parallel fields is constant**, on `[0, T]`. -/
theorem IsParallelOn.inner_eq_Icc {V W : ∀ t, TangentSpace I (c t)} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hV : IsParallelOn I c V (Icc 0 T)) (hW : IsParallelOn I c W (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : (inner ℝ (V t) (W t) : ℝ) = inner ℝ (V 0) (W 0) := by
  have h : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => (inner ℝ (V r) (W r) : ℝ)) 0 (Icc 0 T) t := fun t ht =>
    hV.hasDerivWithinAt_inner hW (hc.mdifferentiableAt (by simp)) ht
  exact constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    t ht

/-- **Existence of parallel fields** along a smooth curve in an arbitrary manifold, on `[0, T]`. -/
theorem exists_isParallelOn_Icc (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hT : 0 < T)
    (v : TangentSpace I (c 0)) :
    ∃ V : ∀ t, TangentSpace I (c t), IsParallelOn I c V (Icc 0 T) ∧ V 0 = v := by
  obtain ⟨K, -, hK, N, U, hU⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hc.continuous).exists_isParsevalFrameOn (I := I)
  have hcK : MapsTo c (Icc 0 T) K := fun t ht => hK (mem_image_of_mem c ht)
  let Γ : ℝ → Fin N → Fin N → ℝ := fun t i j =>
    inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t)) (U j (c t))
  obtain ⟨z, hz0, hz⟩ := exists_hasDerivWithinAt_eq_sum_mul_Icc (A := fun t m l => -Γ t l m) hT
    (fun m l => (hU.continuousOn_connection hc hcK l m).neg)
    fun i => (inner ℝ v (U i (c 0)) : ℝ)
  refine ⟨fun t => ∑ i, z t i • U i (c t), fun Z hZ t ht => ?_, ?_⟩
  · have hct : MDifferentiableAt 𝓘(ℝ, ℝ) I c t := hc.mdifferentiableAt (by simp)
    have h1 : ∀ i, HasDerivWithinAt (fun r => (inner ℝ (U i (c r)) (Z (c r)) : ℝ))
        (inner ℝ (leviCivitaConnection I M (U i) (c t) (velocity I c t)) (Z (c t)) +
          inner ℝ (U i (c t)) (leviCivitaConnection I M Z (c t) (velocity I c t))) (Icc 0 T) t := by
      intro i
      have h2 := hasDerivAt_comp_velocity (I := I) (f := fun y => (inner ℝ (U i y) (Z y) : ℝ))
        (mdiffAt_function (contMDiffAt_inner_tangent (hU.contMDiff i (c t)) (hZ (c t)))) hct
      rw [mvfderiv_inner_tangent (mdiffAt_vectorField (hU.contMDiff i (c t)))
        (mdiffAt_vectorField (hZ (c t)))] at h2
      exact h2.hasDerivWithinAt
    have h2 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hz t ht i).mul (h1 i)
    have h3 : (fun r => (inner ℝ (∑ i, z r i • U i (c r)) (Z (c r)) : ℝ)) = fun r =>
        ∑ i, z r i * inner ℝ (U i (c r)) (Z (c r)) := by
      funext r
      simp only [sum_inner, real_inner_smul_left]
    rw [h3]
    refine h2.congr_deriv ?_
    have h4 : ∀ l, ∑ m, Γ t l m * inner ℝ (U m (c t)) (Z (c t)) =
        inner ℝ (leviCivitaConnection I M (U l) (c t) (velocity I c t)) (Z (c t)) := fun l =>
      hU.sum_inner_mul_inner (hcK ht) _ _
    have h5 : ∑ m, (∑ l, -Γ t l m * z t l) * inner ℝ (U m (c t)) (Z (c t)) =
        -∑ l, z t l * inner ℝ (leviCivitaConnection I M (U l) (c t) (velocity I c t)) (Z (c t)) :=
      by
      simp only [← h4, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    simp only [sum_inner, real_inner_smul_left]
    rw [Finset.sum_add_distrib, h5, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [hz0]
    exact hU.sum_smul (c 0) (hcK ⟨le_rfl, hT.le⟩) v

/-- **A parallel orthonormal frame** along a smooth curve, with a given initial value. -/
theorem exists_isParallelOn_orthonormal {ι : Type*} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hT : 0 < T)
    {b : ι → TangentSpace I (c 0)} (hb : Orthonormal ℝ b) :
    ∃ P : ι → ∀ t, TangentSpace I (c t), (∀ i, IsParallelOn I c (P i) (Icc 0 T)) ∧
      (∀ i, P i 0 = b i) ∧ ∀ t ∈ Icc 0 T, Orthonormal ℝ fun i => P i t := by
  classical
  choose P hP hP0 using fun i => exists_isParallelOn_Icc hc hT (b i)
  refine ⟨P, hP, hP0, fun t ht => orthonormal_iff_ite.2 fun i j => ?_⟩
  rw [(hP i).inner_eq_Icc hc (hP j) ht, hP0, hP0, orthonormal_iff_ite.1 hb]

end curves

section euclidean

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- **Parallel transport**: a parallel orthonormal frame along a smooth curve. -/
theorem exists_parallel_frame {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) {T : ℝ} (hT : 0 < T) :
    ∃ P : Fin n → ∀ t, TangentSpace (𝓡 n) (γ t),
      (∀ i, IsParallelOn (𝓡 n) γ (P i) (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, Orthonormal ℝ fun i => P i t := by
  have h1 : finrank ℝ (TangentSpace (𝓡 n) (γ 0)) = n := finrank_euclideanSpace_fin
  obtain ⟨P, hP, -, hP'⟩ := exists_isParallelOn_orthonormal hγ hT
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (γ 0))).reindex (finCongr h1)).orthonormal
  exact ⟨P, hP, hP'⟩

end euclidean

end
