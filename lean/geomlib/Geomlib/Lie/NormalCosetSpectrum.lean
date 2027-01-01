/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.NormalCosetLaplacian
import Geomlib.Lie.RepresentationDeriv
import Geomlib.Spectral.ClosedManifold
import Geomlib.Spectral.EigenbasisIsometry

/-!
# The first eigenspace of a normal homogeneous space

`B = G / H` is a compact connected normal homogeneous space. The left translations are isometries,
so `G` acts on the first eigenspace of the Laplacian, which has a finite dimension, by orthogonal
matrices. The vector of the values of an orthonormal basis of eigenfunctions at the base point is
not `0` and is fixed by `H`. The Casimir operator is the number `-c² λ₁`, because the Laplacian of
`B` is the sum of the second derivatives in the directions of an orthonormal basis of the Lie
algebra.

## Main statements

* `IsNormalCoset.exists_translation`: the left translations.
* `IsNormalCoset.map_one_and_map_mul_of_span`, `IsNormalCoset.contDiff_of_span`: matrices that move
  the values of a function `Φ` on `B` like the translations are a representation, smooth in the
  exponential chart, if the values of `Φ` span the space.
* `IsNormalCoset.exists_representation_of_span`: the derivative of this representation.
* `IsNormalCoset.exists_representation`: **the first eigenspace is a spherical representation**.
-/

open Set Filter Module Bundle Manifold MeasureTheory NormedSpace MetricMeasure Matrix
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

/-- Two matrices are equal, if they agree on vectors that span the space. -/
theorem Matrix.eq_of_mulVec_eq_of_span {X m : Type*} [Fintype m] [DecidableEq m] {Φ : X → m → ℝ}
    (hs : Submodule.span ℝ (range Φ) = ⊤) {M N : Matrix m m ℝ} (h : ∀ x, M *ᵥ Φ x = N *ᵥ Φ x) :
    M = N := by
  have h1 : M.mulVecLin = N.mulVecLin := LinearMap.ext_on_range hs fun x => h x
  exact Matrix.toLin'.injective h1

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {G H : Submonoid A} {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A}
  {B : Type*} [MetricSpace B] {c : ℝ≥0} {q : G → B}
  {hG : IsExpChart G ι} {hHG : H ≤ G}
  {Ad : G → WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂)}
  {br : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂)}

namespace IsNormalCoset

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- The left translation by `g`. -/
theorem exists_translation (h : IsNormalCoset hG hHG c q Ad br) (g : G) :
    ∃ τ : B ≃ᵢ B, ∀ a, τ (q a) = q (g * a) := by
  have hq := h.isCosetMap
  choose r hr using h.surjective
  have hwd : ∀ g a, q (g * r (q a)) = q (g * a) := fun g a =>
    dist_eq_zero.1 (by rw [hq.dist_mul, hr, dist_self])
  obtain ⟨g', h1, -⟩ := h.isIsometricGroup.exists_inv' g
  refine ⟨IsometryEquiv.mk' (fun x => q (g * r x)) (fun x => q (g' * r x)) (fun x => ?_)
    (Isometry.of_dist_eq fun x y => ?_), hwd g⟩
  · rw [hwd, ← mul_assoc, h1, one_mul, hr]
  · rw [hq.dist_mul, hr, hr]

/-! ### Matrices that move a function on the space -/

section span

variable {m : Type*} [Fintype m] [DecidableEq m] {Φ : B → m → ℝ} {U : G → Matrix m m ℝ}

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [MetricSpace B] in
/-- Matrices with `U(g) Φ(a) = Φ(g a)`, for a function `Φ` whose values span the space, are a
representation of the group. -/
theorem map_one_and_map_mul_of_span (hs : Submodule.span ℝ (range Φ) = ⊤)
    (hU : ∀ g a, U g *ᵥ Φ (q a) = Φ (q (g * a))) (hq : Function.Surjective q) :
    U 1 = 1 ∧ ∀ g g', U (g * g') = U g * U g' := by
  refine ⟨eq_of_mulVec_eq_of_span hs (hq.forall.2 fun a => ?_), fun g g' =>
    eq_of_mulVec_eq_of_span hs (hq.forall.2 fun a => ?_)⟩
  · rw [hU, one_mul, one_mulVec]
  · rw [hU, ← mulVec_mulVec, hU, hU, mul_assoc]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [MetricSpace B] in
/-- The entries of the representation are smooth in the exponential chart, if this holds for the
functions `z ↦ Φ (exp (z) a)`. -/
theorem contDiff_of_span (hs : Submodule.span ℝ (range Φ) = ⊤)
    (hU : ∀ g a, U g *ᵥ Φ (q a) = Φ (q (g * a))) (hq : Function.Surjective q)
    (hΦ : ∀ a i, ContDiff ℝ ∞ fun z => Φ (q (hG.map z * a)) i) (i j : m) :
    ContDiff ℝ ∞ fun z => U (hG.map z) i j := by
  have h1 : ∀ w : m → ℝ, ∀ i, ContDiff ℝ ∞ fun z => (U (hG.map z) *ᵥ w) i := fun w => by
    have hw : w ∈ Submodule.span ℝ (range Φ) := hs ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      obtain ⟨a, rfl⟩ := hq b
      intro i
      simpa only [hU] using hΦ a i
    | zero => intro i; simpa only [mulVec_zero] using contDiff_const
    | add w w' _ _ h h' =>
      intro i
      simpa only [mulVec_add, Pi.add_apply] using (h i).add (h' i)
    | smul r w _ h =>
      intro i
      simpa only [mulVec_smul, Pi.smul_apply] using (h i).const_smul r
  simpa only [mulVec_single_one, col_apply] using h1 (Pi.single j 1) i

/-- **The derivative of the representation.** `Φ` is a function on a normal homogeneous space whose
values span `ℝᵐ`, and the translations act on `Φ` by orthogonal matrices. If the sum of the second
derivatives of every component of `Φ` in the directions of an orthonormal basis of the Lie algebra
is `-C Φ`, then the Casimir operator of the representation is `-C`. -/
theorem exists_representation_of_span (h : IsNormalCoset hG hHG c q Ad br)
    (hs : Submodule.span ℝ (range Φ) = ⊤) (hU : ∀ g a, U g *ᵥ Φ (q a) = Φ (q (g * a)))
    (ho : ∀ g, (U g)ᵀ * U g = 1) (hΦ : ∀ a i, ContDiff ℝ ∞ fun z => Φ (q (hG.map z * a)) i) {C : ℝ}
    (hC : ∀ i g (D : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] ℝ),
      (∀ z, HasSecondDerivAtZero (fun t => Φ (q (g * hG.map (t • z))) i) (D z z)) →
        ∑ j, D (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) j)
          (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) j) = -(C * Φ (q g) i)) :
    ∃ S : WithLp 2 (F₁ × F₂) →ₗ[ℝ] Matrix m m ℝ,
      (∀ z, (S z)ᵀ = -S z) ∧ (∀ x y, S (br x y) = S x * S y - S y * S x) ∧
      (∀ z, exp (ι z) = 1 → exp (S z) = 1) ∧ (∀ y, S (l2Inr F₁ F₂ y) *ᵥ Φ (q 1) = 0) ∧
      ∀ {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ (WithLp 2 (F₁ × F₂))),
        ∑ i, S (b i) * S (b i) = -C • 1 := by
  obtain ⟨h1, hmul⟩ := map_one_and_map_mul_of_span hs hU h.surjective
  have hd : ∀ i j, DifferentiableAt ℝ (fun z => U (hG.map z) i j) 0 := fun i j =>
    ((contDiff_of_span hs hU h.surjective hΦ i j).differentiable (by simp)).differentiableAt
  have hv : ∀ g, U g *ᵥ Φ (q 1) = Φ (q g) := fun g => by rw [hU, mul_one]
  set S := repDeriv hG U with hS
  have hexp := apply_exp_smul_eq_exp h1 hmul hd
  refine ⟨S, repDeriv_transpose h1 hd ho, repDeriv_br h1 hmul hd h.isAdjoint, fun z hz => ?_,
    fun y => ?_, fun {κ} _ b => ?_⟩
  · have h2 : hG.map z = 1 := Subtype.ext hz
    rw [hS, ← apply_exp_eq_exp h1 hmul hd, h2, h1]
  · funext i
    have h2 := (hasDerivAt_repDeriv hd (l2Inr F₁ F₂ y)).matrix_mulVec_apply (Φ (q 1)) i
    have h3 : ∀ t : ℝ, (U (hG.map (t • l2Inr F₁ F₂ y)) *ᵥ Φ (q 1)) i = Φ (q 1) i := fun t => by
      rw [hv]
      refine congrArg (fun x => Φ x i) ((h.isCosetMap.eq_iff _ _).2 ?_).symm
      refine ⟨exp (ι (l2Inr F₁ F₂ (t • y))), h.isExpChart'.exp_mem (t • y), ?_⟩
      rw [Submonoid.coe_one, one_mul, map_smul (l2Inr F₁ F₂)]
      rfl
    simp only [h3] at h2
    exact h2.unique (hasDerivAt_const (0 : ℝ) (Φ (q 1) i))
  -- the Casimir operator
  have key : ∀ g, (U g * ∑ j, S (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) j) *
      S (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) j)) *ᵥ Φ (q 1) = -C • Φ (q g) := fun g => by
    funext i
    let D : WithLp 2 (F₁ × F₂) →ₗ[ℝ] WithLp 2 (F₁ × F₂) →ₗ[ℝ] ℝ :=
      ((LinearMap.mul ℝ (Matrix m m ℝ)).compl₁₂ S S).compr₂
        (LinearMap.proj i ∘ₗ (mulVecBilin ℝ ℝ).flip (Φ (q 1)) ∘ₗ LinearMap.mulLeft ℝ (U g))
    have hD : ∀ x y, D x y = ((U g * (S x * S y)) *ᵥ Φ (q 1)) i := fun x y => rfl
    have h2 := hC i g D fun z => by
      refine ⟨fun t => ((U g * (exp (t • S z) * S z)) *ᵥ Φ (q 1)) i, .of_forall fun t => ?_, ?_⟩
      · have h3 := ((hasDerivAt_const_matrix (U g) t).matrix_mul
          (hasDerivAt_exp_smul (S z) t)).matrix_mulVec_apply (Φ (q 1)) i
        rw [Matrix.zero_mul, zero_add] at h3
        refine h3.congr_of_eventuallyEq (.of_forall fun t => ?_)
        change Φ (q (g * hG.map (t • z))) i = ((U g * exp (t • S z)) *ᵥ Φ (q 1)) i
        rw [← hexp, ← hmul, hv]
      · have h3 := ((hasDerivAt_const_matrix (U g) 0).matrix_mul
          ((hasDerivAt_exp_smul (S z) 0).matrix_mul
            (hasDerivAt_const_matrix (S z) 0))).matrix_mulVec_apply (Φ (q 1)) i
        rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, zero_smul, exp_zero,
          Matrix.one_mul] at h3
        rw [hD]
        exact h3
    simp only [hD] at h2
    rw [Finset.mul_sum, sum_mulVec, Finset.sum_apply, h2]
    simp
  have h2 := b.sum_apply_apply_eq (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)))
    ((LinearMap.mul ℝ (Matrix m m ℝ)).compl₁₂ S S)
  change ∑ i, S (b i) * S (b i) = _ at h2
  rw [h2]
  refine eq_of_mulVec_eq_of_span hs (h.surjective.forall.2 fun g => ?_)
  have h3 := sum_repDeriv_mul_comm hmul hd h.isAdjoint
    (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂))) g
  change (∑ j, S (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) j) *
      S (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) j)) *ᵥ Φ (q g) = _
  rw [smul_mulVec, one_mulVec, ← key, ← h3, ← mulVec_mulVec, hv]

end span

/-! ### The first eigenspace -/

/-- **The first eigenspace is a spherical representation.** On a compact connected normal
homogeneous space there are a number `s`, skew matrices `S z` that represent the Lie algebra of `G`,
and a vector `v ≠ 0` that is killed by the Lie algebra of `H`; the Casimir operator is `-c² λ₁`; and
`exp (S z) = 1` if `exp (ι z) = 1`. -/
theorem exists_representation [CompactSpace B] [ConnectedSpace B] [Nontrivial B] [MeasurableSpace B]
    [BorelSpace B] (h : IsNormalCoset hG hHG c q Ad br) {n : ℕ}
    (hn : finrank ℝ F₁ = n) {k k₁ : ℝ} (hk₁ : 0 < k₁) (hk : ∀ x : F₁,
      ∑ a, ‖br (l2Inr F₁ F₂ (stdOrthonormalBasis ℝ F₂ a)) (l2Inl F₁ F₂ x)‖ ^ 2 = k₁ * ‖x‖ ^ 2)
    (hk' : ∀ z, ∑ i, ‖br (stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂)) i) z‖ ^ 2 = k * ‖z‖ ^ 2) :
    0 < firstEigenvalue (vol n B) ∧
    ∃ (s : ℕ) (S : WithLp 2 (F₁ × F₂) →ₗ[ℝ] Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ), v ≠ 0 ∧
      (∀ z, (S z)ᵀ = -S z) ∧ (∀ x y, S (br x y) = S x * S y - S y * S x) ∧
      (∀ z, exp (ι z) = 1 → exp (S z) = 1) ∧ (∀ y, S (l2Inr F₁ F₂ y) *ᵥ v = 0) ∧
      ∀ {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ (WithLp 2 (F₁ × F₂))),
        ∑ i, S (b i) * S (b i) = -(c ^ 2 * firstEigenvalue (vol n B)) • 1 := by
  obtain ⟨_, _, _, _, _, -, hsm, -, hΔ⟩ := h.exists_riemannianStructure hn hk₁ hk hk'
  obtain ⟨φ, l, hb, -, -, hpos, hl, htend, hφ, -⟩ := exists_isEigenbasis_vol n B
  have := isFiniteMeasure_vol n B
  have hint : ∀ {u v : B → ℝ}, Continuous u → Continuous v →
      Integrable (fun x => u x * v x) (vol n B) := fun hu hv =>
    (hu.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hl]
  refine ⟨hpos, ?_⟩
  -- the indices of the first eigenspace
  have hfin : {j | l j = l 1}.Finite := by
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (l 1)).exists_forall_of_atTop
    exact (finite_lt_nat N).subset fun j hj => not_le.1 fun hle => (hN j hle).ne' hj
  let t := hfin.toFinset
  have ht : ∀ j, j ∈ t ↔ l j = l 1 := fun j => hfin.mem_toFinset
  let e : Fin t.card ≃ t := t.equivFin.symm
  have hle : ∀ k, l (e k) = l 1 := fun k => (ht _).1 (e k).2
  let Φ : B → Fin t.card → ℝ := fun x k => φ (e k) x
  choose τ hτ using h.exists_translation
  let U : G → Matrix (Fin t.card) (Fin t.card) ℝ := fun g =>
    of fun i j => ∫ y, φ (e j) y * φ (e i) (τ g y) ∂vol n B
  have hU : ∀ g a, U g *ᵥ Φ (q a) = Φ (q (g * a)) := fun g a => by
    funext i
    change ∑ j, (∫ y, φ (e j) y * φ (e i) (τ g y) ∂vol n B) * φ (e j) (q a) = φ (e i) (q (g * a))
    rw [← hτ, hb.comp_isometryEquiv hφ (τ g) ht (e i).2, e.sum_comp fun j : t =>
      (∫ y, φ j y * φ (e i) (τ g y) ∂vol n B) * φ j (q a)]
    exact Finset.sum_coe_sort t fun j => (∫ y, φ j y * φ (e i) (τ g y) ∂vol n B) * φ j (q a)
  -- the values span the space
  have hs : Submodule.span ℝ (range Φ) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h1 : ∀ x, ∑ i, φ (e i) x * f (Pi.single i 1) = 0 := fun x => by
      have h2 : f (Φ x) = 0 := hf' (Submodule.subset_span ⟨x, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ f (Φ x)] at h2
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h2
      rw [smul_eq_mul]
      congr 2
      funext j
      simp only [Pi.single_apply, eq_comm]
    refine hf (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    change f (Pi.single i 1) = 0
    have h2 : ∫ x, φ (e i) x * ∑ j, φ (e j) x * f (Pi.single j 1) ∂vol n B =
        f (Pi.single i 1) := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [integral_finsetSum _ fun j _ =>
        (hint (hφ (e i)).continuous (hφ (e j)).continuous).mul_const _]
      simp only [integral_mul_const, hb.orthonormal, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (e.injective
        (Subtype.ext h)).symm) (by simp), ite_eq_left rfl]
    simpa only [h1, mul_zero, integral_zero] using h2.symm
  have hmul := map_one_and_map_mul_of_span hs hU h.surjective
  have ho : ∀ g, (U g)ᵀ * U g = 1 := fun g => by
    obtain ⟨g', -, hg'⟩ := h.isIsometricGroup.exists_inv' g
    have h1 : U g' = (U g)ᵀ := by
      ext i j
      change ∫ y, φ (e j) y * φ (e i) (τ g' y) ∂vol n B = ∫ y, φ (e i) y * φ (e j) (τ g y) ∂vol n B
      rw [← integral_comp_isometryEquiv n (τ g)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      obtain ⟨a, rfl⟩ := h.surjective x
      change φ (e j) (τ g (q a)) * φ (e i) (τ g' (τ g (q a))) = φ (e i) (q a) * φ (e j) (τ g (q a))
      rw [hτ g, hτ g', ← mul_assoc, hg', one_mul, mul_comm]
    rw [← h1, ← hmul.2, hg', hmul.1]
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := h.exists_representation_of_span (C := c ^ 2 * l 1) hs hU ho
    (fun a i => by
      have h6 := (hφ (e i)).comp (hsm 1 a)
      simp only [one_mul] at h6
      exact h6.contDiff) (fun i g D hD => by
      have h6 := hΔ (φ (e i)) (hφ (e i)) g D hD
      rw [← h6, hb.laplaceAt_eq hφ, hle]
      change _ = -(c ^ 2 * l 1 * φ (e i) (q g))
      ring)
  refine ⟨t.card, S, Φ (q 1), fun h0 => ?_, h1, h2, h3, h4, h5⟩
  -- the value at the base point
  have h6 : ∀ x, Φ x = 0 := h.surjective.forall.2 fun g => by
    rw [← mul_one g, ← hU, h0, mulVec_zero]
  have h7 := hb.orthonormal 1 1
  have h8 : ∀ x, φ 1 x = 0 := fun x => by
    simpa [Φ] using congrFun (h6 x) (e.symm ⟨1, (ht 1).2 rfl⟩)
  simp [h8] at h7

end IsNormalCoset
