/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.HarmonicSmooth

/-!
# Eigenforms of the Hodge Laplacian are smooth

Let `M` be a Riemannian manifold with a smooth metric, and let `u` be a form which is locally in
`L²` on the open set `O` and satisfies `(δd + dδ) u = c u + f` weakly, with a constant `c` and a
smooth form `f`. Then `u` is almost everywhere equal to a form which is smooth on `O`, and the
equation holds there in the classical sense. The case `f = 0` is that of the eigenforms, the case
`c = 0` that of the equation of Poisson.

The proof uses only the regularity of the system `dω = η`, `δω = ζ` in the spaces `H^k`. With
`a = du`, `b = δu`, `p = δa` and `q = db`, the equation is `p + q = c u + f`, and
* `du = a`, `δu = b`;
* `da = 0`, `δa = p`;
* `db = q`, `δb = 0`;
* `dp = c a + df`, `δp = 0`, since `p = c u + f - q` and `dq = 0`;
* `dq = 0`, `δq = c b + δf`, since `q = c u + f - p` and `δp = 0`.

So if the five forms `u`, `a`, `b`, `p`, `q` are locally in `H^k`, they are locally in `H^{k+1}`.

## Main statements

* `exists_contMDiffFormOn_of_laplace_eq`: the theorem for forms of positive degree, on an open set.
* `exists_contMDiffFormOn_of_laplace_eq_zero`: the theorem for functions.
* `LpForm.exists_contMDiffFormOn_of_mem_graph_hodgeLaplacian`: the theorem for the closed operator
  `dδ + δd` on `L²`; `LpForm.exists_contMDiffFormOn_of_hodgeLaplacian_eq_smul`: **the eigenforms are
  smooth**. For functions see `LpForm.exists_contMDiffFormOn_of_adjointCompSelf_eq_smul`.
* `LpForm.exists_contMDiffFormOn_green`, `LpForm.exists_contMDiffFormOn_green_zero`: on a compact
  manifold the Green operator maps smooth forms to smooth forms;
  `ContMDiffFormOn.exists_hodge_decomposition`, `ContMDiffFormOn.exists_hodge_decomposition_zero`:
  the Hodge decomposition of a smooth form consists of smooth forms.

On an open set `O ≠ M` the closed operators contain a boundary condition: the operator `δ` is the
adjoint of the maximal operator `d` on `L²(O)`. So the theorems with the prefix `LpForm` are about
the eigenforms for this boundary condition. The first two theorems have no such condition: they hold
for all weak solutions that are locally in `L²` on `O`.
-/

open MeasureTheory Set Filter Module Bundle
open scoped Manifold Topology

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {O : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {c : 𝕜}

/-! ### Regularity in the spaces `H^k` in a chart -/

section chart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : OpenPartialHomeomorph M E} {A : V ≃L[ℝ] E} {k : ℕ}

variable (I e A O k) in
/-- The expression of `ω` in the chart `A⁻¹ ∘ e` is locally in `H^k`. -/
private def InHk (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) : Prop :=
  MemHkLoc volume (A ⁻¹' chartSet e O) k (formInLinearChart I e A ω)

omit [FiniteDimensional ℝ F] [T2Space M] in
private theorem inHk_zero {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : LocMemLpFormOn I ω 2 (riemannianVolume I M) O) (hO : IsOpen O) (he : IsSmoothChart I e) :
    InHk I O e A 0 ω := h.locMemLpOn_formInLinearChart two_ne_zero hO he A

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem InHk.smul_add {ω f : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : InHk I O e A k ω) (hf : ContMDiffFormOn I ∞ f O) (hO : IsOpen O) (he : IsSmoothChart I e)
    (c : 𝕜) : InHk I O e A k fun x => c • ω x + f x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hD := (isOpen_chartSet e hO).preimage A.continuous
  exact (MemHkLoc.clm_comp h hD (c • ContinuousLinearMap.id ℝ (V [⋀^Fin n]→L[ℝ] F))).add
    (.of_contDiffOn hD (hf.contDiffOn_formInLinearChart he) k)

/-- The step for a form `b = δu`: its codifferential is zero, and in degree 0 there is no second
equation. -/
private theorem InHk.succ_of_codiff_eq : ∀ {n : ℕ}
    {u q : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {b : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F},
    InHk I O e A k q → MHasWeakCodiff I O (riemannianVolume I M) u b → MHasWeakExtDeriv I O b q →
      LocMemLpFormOn I b 2 (riemannianVolume I M) O → IsContDiffMetric I M ∞ →
        IsSmoothChart I e → O ⊆ e.source → InHk I O e A (k + 1) b
  | 0, _, _, _, hq, _, h, hb, _, he, _ => by
    have := FiniteDimensional.completeSpace ℝ F
    exact (h.inLinearChart he A).memHkLoc_succ_of_degree_zero (inHk_zero hb h.isOpen he) hq
  | _ + 1, _, _, _, hq, h1, h, hb, hg, he, hOe =>
    h.memHkLoc_formInLinearChart_succ h1.weak_codiff_codiff hg hb he hOe A hq
      (.of_contDiffOn ((isOpen_chartSet e h.isOpen).preimage A.continuous)
        (ContMDiffFormOn.zero.contDiffOn_formInLinearChart he) k)

/-- **The induction.** In a chart the five forms belong to all spaces `H^k`. -/
private theorem inHk_of_laplace_eq (hg : IsContDiffMetric I M ∞)
    {u p q f : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {a : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    {b : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h1 : MHasWeakExtDeriv I O u a) (h2 : MHasWeakCodiff I O (riemannianVolume I M) u b)
    (h3 : MHasWeakCodiff I O (riemannianVolume I M) a p) (h4 : MHasWeakExtDeriv I O b q)
    (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → p x + q x = c • u x + f x)
    (hu : LocMemLpFormOn I u 2 (riemannianVolume I M) O)
    (ha : LocMemLpFormOn I a 2 (riemannianVolume I M) O)
    (hb : LocMemLpFormOn I b 2 (riemannianVolume I M) O)
    (hp : LocMemLpFormOn I p 2 (riemannianVolume I M) O)
    (hq : LocMemLpFormOn I q 2 (riemannianVolume I M) O) (hf : ContMDiffFormOn I ∞ f O)
    (he : IsSmoothChart I e) (hOe : O ⊆ e.source) (k : ℕ) :
    InHk I O e A k u ∧ InHk I O e A k a ∧ InHk I O e A k b ∧ InHk I O e A k p ∧
      InHk I O e A k q := by
  have := FiniteDimensional.completeSpace ℝ F
  have hO := h1.isOpen
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hμO := hμ.restrict hO (subset_univ O)
  have h0 {m : ℕ} (k : ℕ) :
      InHk I O e A k fun x : M => (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] F) :=
    .of_contDiffOn ((isOpen_chartSet e hO).preimage A.continuous)
      (ContMDiffFormOn.zero.contDiffOn_formInLinearChart he) k
  -- `dp = c a + df` and `δq = c b + δf`
  have h5 : MHasWeakExtDeriv I O p fun x => c • a x + mextDeriv I f x := by
    refine (((h1.const_smul c).add (.of_contMDiffFormOn hO (hf.of_le (by simp)))).sub
      h4.weak_dd).congr_ae hμ (subset_univ O) (h.mono fun x hx hxO => ?_)
        (Eventually.of_forall fun x _ => sub_zero _)
    rw [← hx hxO, add_sub_cancel_right]
  have h6 : MHasWeakCodiff I O (riemannianVolume I M) q fun x => c • b x + mcodiff I f x := by
    refine (mhasWeakCodiff_restrict_iff.1 ((((mhasWeakCodiff_restrict_iff.2 h2).const_smul hμO
      c).add (mhasWeakCodiff_restrict_iff.2 ((hf.of_le (by simp)).mhasWeakCodiff_mcodiff hO
        (hg.of_le (by simp)))) hμO).sub (mhasWeakCodiff_restrict_iff.2 h3.weak_codiff_codiff)
          hμO)).congr_ae (h.mono fun x hx hxO => ?_) (Eventually.of_forall fun x _ => sub_zero _)
    rw [← hx hxO, add_sub_cancel_left]
  induction k with
  | zero =>
    exact ⟨inHk_zero hu hO he, inHk_zero ha hO he, inHk_zero hb hO he, inHk_zero hp hO he,
      inHk_zero hq hO he⟩
  | succ k ih =>
    obtain ⟨iu, ia, ib, ip, iq⟩ := ih
    exact ⟨h1.memHkLoc_formInLinearChart_succ h2 hg hu he hOe A ia ib,
      h1.weak_dd.memHkLoc_formInLinearChart_succ h3 hg ha he hOe A (h0 k) ip,
      iq.succ_of_codiff_eq h2 h4 hb hg he hOe,
      h5.memHkLoc_formInLinearChart_succ h3.weak_codiff_codiff hg hp he hOe A
        (ia.smul_add (hf.mextDeriv hO (by simp)) hO he c) (h0 k),
      h4.weak_dd.memHkLoc_formInLinearChart_succ h6 hg hq he hOe A (h0 k)
        (ib.smul_add (hf.mcodiff hO hg (by simp) le_rfl) hO he c)⟩

end chart

/-! ### The theorems on open sets -/

omit [FiniteDimensional ℝ F] [T2Space M] in
private theorem ae_eq_mextDeriv [CompleteSpace F]
    {ω s : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O ω η)
    (hs : ContMDiffFormOn I ∞ s O) (h1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → ω x = s x) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ O → η x = mextDeriv I s x :=
  (h.congr_ae isLocallyHaarOn_riemannianVolume (subset_univ O) h1
    (Eventually.of_forall fun _ _ => rfl)).unique_ae
      (.of_contMDiffFormOn h.isOpen (hs.of_le (by simp))) isLocallyHaarOn_riemannianVolume

omit [FiniteDimensional ℝ F] in
private theorem ae_eq_mcodiff [CompleteSpace F] (hg : IsContDiffMetric I M ∞)
    {ω s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MHasWeakCodiff I O (riemannianVolume I M) ω ζ) (hs : ContMDiffFormOn I ∞ s O)
    (h1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → ω x = s x) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ O → ζ x = mcodiff I s x := by
  have h2 := (mhasWeakCodiff_restrict_iff.2 (h.congr_ae h1
    (Eventually.of_forall fun _ _ => rfl))).unique_ae (mhasWeakCodiff_restrict_iff.2
      ((hs.of_le (by simp)).mhasWeakCodiff_mcodiff h.isOpen (hg.of_le (by simp))))
        (isLocallyHaarOn_riemannianVolume.restrict h.isOpen (subset_univ O))
  exact ((ae_restrict_iff' h.isOpen.measurableSet).1 h2).mono fun x hx hxO => hx hxO hxO

/-- **Regularity for the Hodge Laplacian**, in positive degree. Let the metric be smooth, and let
`du = a`, `δu = b`, `δa = p`, `db = q` weakly on `O`, where all these forms are locally in `L²`. If
`p + q = c u + f` with a constant `c` and a form `f` which is smooth on `O`, then `u` is almost
everywhere equal to a form `s` which is smooth on `O`, and `δds + dδs = c s + f` on `O`. -/
theorem exists_contMDiffFormOn_of_laplace_eq (hg : IsContDiffMetric I M ∞)
    {u p q f : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {a : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    {b : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h1 : MHasWeakExtDeriv I O u a) (h2 : MHasWeakCodiff I O (riemannianVolume I M) u b)
    (h3 : MHasWeakCodiff I O (riemannianVolume I M) a p) (h4 : MHasWeakExtDeriv I O b q)
    (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → p x + q x = c • u x + f x)
    (hu : LocMemLpFormOn I u 2 (riemannianVolume I M) O)
    (ha : LocMemLpFormOn I a 2 (riemannianVolume I M) O)
    (hb : LocMemLpFormOn I b 2 (riemannianVolume I M) O)
    (hp : LocMemLpFormOn I p 2 (riemannianVolume I M) O)
    (hq : LocMemLpFormOn I q 2 (riemannianVolume I M) O) (hf : ContMDiffFormOn I ∞ f O) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = s x) ∧
        ∀ x ∈ O, mcodiff I (mextDeriv I s) x + mextDeriv I (mcodiff I s) x = c • s x + f x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hO := h1.isOpen
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨s, hs, hus⟩ := exists_contMDiffFormOn_of_formInLinearChart (ω := u)
    (hμ.restrict hO (subset_univ O)) toEuclidean.symm fun e U he hU hUO hUe =>
      MemHkLoc.exists_smooth ((isOpen_chartSet e hU).preimage (ContinuousLinearEquiv.continuous _))
        fun k => (inHk_of_laplace_eq hg (h1.mono hUO hU) (h2.mono hU hUO) (h3.mono hU hUO)
          (h4.mono hUO hU) (h.mono fun x hx hxU => hx (hUO hxU)) (hu.mono hUO) (ha.mono hUO)
          (hb.mono hUO) (hp.mono hUO) (hq.mono hUO) (hf.mono hUO) he hUe k).1
  replace hus := ((ae_restrict_iff' hO.measurableSet).1 hus).mono fun x hx hxO => hx hxO hxO
  refine ⟨s, hs, hus, ?_⟩
  have s1 : ContMDiffFormOn I ∞ (mextDeriv I s) O := hs.mextDeriv hO (by simp)
  have s2 : ContMDiffFormOn I ∞ (mcodiff I s) O := hs.mcodiff hO hg (by simp) le_rfl
  refine ContMDiffFormOn.eqOn_of_ae_eq
    (((s1.mcodiff hO hg (by simp) le_rfl).add (s2.mextDeriv hO (k := ∞) (by simp))).of_le (by simp))
    (((hs.const_smul c).add hf).of_le (by simp)) hμ hO (subset_univ O) ?_
  filter_upwards [h, hus, ae_eq_mcodiff hg h3 s1 (ae_eq_mextDeriv h1 hs hus),
    ae_eq_mextDeriv h4 s2 (ae_eq_mcodiff hg h2 hs hus)] with x hx hx1 hx2 hx3 hxO
  rw [← hx2 hxO, ← hx3 hxO, hx hxO, hx1 hxO]

/-- **Regularity for the Laplacian on functions.** Let the metric be smooth, and let `du = a`,
`δa = p` weakly on `O`, where `u` is a form of degree 0, and `u` and `a` are locally in `L²`. If
`p = c u + f` with a constant `c` and a function `f` which is smooth on `O`, then `u` is almost
everywhere equal to a function `s` which is smooth on `O`, and `δds = c s + f` on `O`. -/
theorem exists_contMDiffFormOn_of_laplace_eq_zero (hg : IsContDiffMetric I M ∞)
    {u p f : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F}
    {a : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    (h1 : MHasWeakExtDeriv I O u a) (h2 : MHasWeakCodiff I O (riemannianVolume I M) a p)
    (h : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → p x = c • u x + f x)
    (hu : LocMemLpFormOn I u 2 (riemannianVolume I M) O)
    (ha : LocMemLpFormOn I a 2 (riemannianVolume I M) O) (hf : ContMDiffFormOn I ∞ f O) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = s x) ∧
        ∀ x ∈ O, mcodiff I (mextDeriv I s) x = c • s x + f x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hO := h1.isOpen
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h3 : MHasWeakCodiff I O (riemannianVolume I M) a fun x => c • u x + f x :=
    h2.congr_ae (Eventually.of_forall fun _ _ => rfl) h
  obtain ⟨s, hs, hus⟩ := exists_contMDiffFormOn_of_formInLinearChart (ω := u)
    (hμ.restrict hO (subset_univ O)) toEuclidean.symm fun e U he hU hUO hUe => by
      refine MemHkLoc.exists_smooth
        ((isOpen_chartSet e hU).preimage (ContinuousLinearEquiv.continuous _)) fun k => ?_
      suffices h4 : InHk I U e toEuclidean.symm k u ∧ InHk I U e toEuclidean.symm k a from h4.1
      induction k with
      | zero => exact ⟨inHk_zero (hu.mono hUO) hU he, inHk_zero (ha.mono hUO) hU he⟩
      | succ k ih =>
        exact ⟨((h1.mono hUO hU).inLinearChart he _).memHkLoc_succ_of_degree_zero
            (inHk_zero (hu.mono hUO) hU he) ih.2,
          (h1.mono hUO hU).weak_dd.memHkLoc_formInLinearChart_succ (h3.mono hU hUO) hg
            (ha.mono hUO) he hUe _ (.of_contDiffOn ((isOpen_chartSet e hU).preimage
              (ContinuousLinearEquiv.continuous _))
                (ContMDiffFormOn.zero.contDiffOn_formInLinearChart he) k)
            (ih.1.smul_add (hf.mono hUO) hU he c)⟩
  replace hus := ((ae_restrict_iff' hO.measurableSet).1 hus).mono fun x hx hxO => hx hxO hxO
  have s1 : ContMDiffFormOn I ∞ (mextDeriv I s) O := hs.mextDeriv hO (by simp)
  refine ⟨s, hs, hus, ContMDiffFormOn.eqOn_of_ae_eq
    ((s1.mcodiff hO hg (r := ∞) (by simp) le_rfl).of_le (by simp))
    (((hs.const_smul c).add hf).of_le (by simp)) hμ hO (subset_univ O) ?_⟩
  filter_upwards [hus, ae_eq_mcodiff hg h3 s1 (ae_eq_mextDeriv h1 hs hus)] with x hx1 hx2 hxO
  rw [← hx2 hxO, hx1 hxO]

/-! ### The closed operators on `L²` -/

namespace LpForm

/-- **Solutions of `(dδ + δd) u = c u + f` are smooth**, for the closed operator on `L²(O)` and a
smooth form `f`. The metric is smooth, but it need not be complete. For `O = M` the hypothesis on
the measure is `Measure.restrict_univ`, otherwise `rfl`. For `O ≠ M` the domain of the closed
operator contains a boundary condition; without it see `exists_contMDiffFormOn_of_laplace_eq`. -/
theorem exists_contMDiffFormOn_of_mem_graph_hodgeLaplacian {μ : Measure M}
    (hg : IsContDiffMetric I M ∞) (hO : IsOpen O) (hv : (riemannianVolume I M).restrict O = μ)
    {u w : LpForm I F (n + 1) 2 μ} (huw : (u, w) ∈ (LinearPMap.hodgeLaplacian
      (extDeriv I F n 2 μ O 𝕜) (extDeriv I F (n + 1) 2 μ O 𝕜)).graph)
    {f : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hf : ContMDiffFormOn I ∞ f O)
    (h : ∀ᵐ x ∂μ, w x = c • u x + f x) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = s x) ∧
        ∀ x ∈ O, mcodiff I (mextDeriv I s) x + mextDeriv I (mcodiff I s) x = c • s x + f x := by
  subst hv
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := (isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict hO (subset_univ O)
  have hL {m : ℕ} (v : LpForm I F m 2 ((riemannianVolume I M).restrict O)) :
      LocMemLpFormOn I v 2 (riemannianVolume I M) O :=
    locMemLpFormOn_restrict_iff.1 (v.memLpForm.locMemLpFormOn O)
  obtain ⟨a, b, p, q, h1, h2, h3, h4, rfl⟩ := (mem_graph_hodgeLaplacian_iff hμ).1 huw
  refine exists_contMDiffFormOn_of_laplace_eq hg h1
    (mhasWeakCodiff_restrict_iff.1 (mhasWeakCodiff_of_mem_graph hμ h2))
    (mhasWeakCodiff_restrict_iff.1 (mhasWeakCodiff_of_mem_graph hμ h3)) h4
    ((ae_restrict_iff' hO.measurableSet).1 ?_) (hL u) (hL a) (hL b) (hL p) (hL q) hf
  filter_upwards [h, coeFn_add p q] with x hx hx1
  rw [← hx1, hx]

/-- **The eigenforms of the Hodge Laplacian are smooth**, in positive degree. For `O ≠ M` these are
the eigenforms for a boundary condition; without it see `exists_contMDiffFormOn_of_laplace_eq`. -/
theorem exists_contMDiffFormOn_of_hodgeLaplacian_eq_smul {μ : Measure M}
    (hg : IsContDiffMetric I M ∞) (hO : IsOpen O) (hv : (riemannianVolume I M).restrict O = μ)
    {u : LpForm I F (n + 1) 2 μ} (hu : (u, c • u) ∈ (LinearPMap.hodgeLaplacian
      (extDeriv I F n 2 μ O 𝕜) (extDeriv I F (n + 1) 2 μ O 𝕜)).graph) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = s x) ∧
        ∀ x ∈ O, mcodiff I (mextDeriv I s) x + mextDeriv I (mcodiff I s) x = c • s x := by
  simpa only [add_zero] using exists_contMDiffFormOn_of_mem_graph_hodgeLaplacian hg hO hv hu
    (f := fun _ => 0) .zero ((coeFn_smul c u).mono fun x hx => hx.trans (add_zero _).symm)

/-- **Solutions of `δd u = c u + f` are smooth**, for functions `u ∈ L²(O)`, the closed operator
`d† d` and a smooth function `f`. -/
theorem exists_contMDiffFormOn_of_mem_graph_adjointCompSelf {μ : Measure M}
    (hg : IsContDiffMetric I M ∞) (hO : IsOpen O) (hv : (riemannianVolume I M).restrict O = μ)
    {u w : LpForm I F 0 2 μ} (huw : (u, w) ∈ (extDeriv I F 0 2 μ O 𝕜).adjointCompSelf.graph)
    {f : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F} (hf : ContMDiffFormOn I ∞ f O)
    (h : ∀ᵐ x ∂μ, w x = c • u x + f x) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = s x) ∧
        ∀ x ∈ O, mcodiff I (mextDeriv I s) x = c • s x + f x := by
  subst hv
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := (isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict hO (subset_univ O)
  obtain ⟨a, h1, h2⟩ := LinearPMap.mem_graph_adjointCompSelf_iff_exists.1 huw
  exact exists_contMDiffFormOn_of_laplace_eq_zero hg ((mem_graph_extDeriv_iff hμ).1 h1)
    (mhasWeakCodiff_restrict_iff.1 (mhasWeakCodiff_of_mem_graph hμ h2))
    ((ae_restrict_iff' hO.measurableSet).1 h)
    (locMemLpFormOn_restrict_iff.1 (u.memLpForm.locMemLpFormOn O))
    (locMemLpFormOn_restrict_iff.1 (a.memLpForm.locMemLpFormOn O)) hf

/-- **The eigenfunctions of the Laplacian are smooth.** For `O ≠ M` these are the eigenfunctions for
a boundary condition; without it see `exists_contMDiffFormOn_of_laplace_eq_zero`. -/
theorem exists_contMDiffFormOn_of_adjointCompSelf_eq_smul {μ : Measure M}
    (hg : IsContDiffMetric I M ∞) (hO : IsOpen O) (hv : (riemannianVolume I M).restrict O = μ)
    {u : LpForm I F 0 2 μ} (hu : (u, c • u) ∈ (extDeriv I F 0 2 μ O 𝕜).adjointCompSelf.graph) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → u x = s x) ∧
        ∀ x ∈ O, mcodiff I (mextDeriv I s) x = c • s x := by
  simpa only [add_zero] using exists_contMDiffFormOn_of_mem_graph_adjointCompSelf hg hO hv hu
    (f := fun _ => 0) .zero ((coeFn_smul c u).mono fun x hx => hx.trans (add_zero _).symm)

end LpForm

/-! ### Compact manifolds -/

section compact

variable [CompactSpace M]

/-- **The Green operator preserves smoothness**, in positive degree: on a compact manifold with a
smooth metric, if `z ∈ L²` is almost everywhere equal to a smooth form, then so is `G z`. The smooth
representative `g` of `G z` satisfies `z = h + δdg + dδg`, where `h` is harmonic and smooth. -/
theorem LpForm.exists_contMDiffFormOn_green (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (hg : IsContDiffMetric I M ∞)
    {z : LpForm I F (n + 1) 2 (riemannianVolume I M)}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hω : ContMDiffFormOn I ∞ ω univ)
    (hz : ∀ᵐ x ∂riemannianVolume I M, z x = ω x) :
    ∃ g h : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ g univ ∧
      (∀ᵐ x ∂riemannianVolume I M,
        green I F (riemannianVolume I M) 𝕜 isLocallyHaarOn_riemannianVolume (n + 1) z x = g x) ∧
      ContMDiffFormOn I ∞ h univ ∧ (∀ x, mextDeriv I h x = 0) ∧ (∀ x, mcodiff I h x = 0) ∧
        ∀ x, ω x = h x + (mcodiff I (mextDeriv I g) x + mextDeriv I (mcodiff I g) x) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hL {m : ℕ} (v : LpForm I F m 2 (riemannianVolume I M)) :
      LocMemLpFormOn I v 2 (riemannianVolume I M) univ := v.memLpForm.locMemLpFormOn univ
  obtain ⟨h, hh, b, a, q, p, h1, h2, h3, h4, h5⟩ :=
    exists_eq_harmonic_add_green (F := F) (𝕜 := 𝕜) hμ z
  obtain ⟨s, hs, h6, h7, h8⟩ := exists_contMDiffFormOn_of_harmonic_succ hg isOpen_univ
    Measure.restrict_univ hh
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_contMDiffFormOn_of_laplace_eq (c := (0 : ℝ))
    (f := fun x => ω x - s x) hg ((mem_graph_extDeriv_iff hμ).1 h2)
    (mhasWeakCodiff_of_mem_graph hμ h1) (mhasWeakCodiff_of_mem_graph hμ h4)
    ((mem_graph_extDeriv_iff hμ).1 h3) (by
      filter_upwards [hz, h6, coeFn_add (h + q) p, coeFn_add h q] with x hx hx1 hx2 hx3 hxO
      rw [zero_smul, zero_add, ← hx, ← hx1 hxO, h5, hx2, hx3]
      abel) (hL _) (hL a) (hL b) (hL p) (hL q) (hω.sub hs)
  refine ⟨g, s, hg1, hg2.mono fun x hx => hx (mem_univ x), hs, fun x => h7 x (mem_univ x),
    fun x => h8 x (mem_univ x), fun x => ?_⟩
  rw [hg3 x (mem_univ x), zero_smul, zero_add, add_sub_cancel]

/-- **The Green operator preserves smoothness**, for functions. -/
theorem LpForm.exists_contMDiffFormOn_green_zero (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (hg : IsContDiffMetric I M ∞)
    {z : LpForm I F 0 2 (riemannianVolume I M)}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F} (hω : ContMDiffFormOn I ∞ ω univ)
    (hz : ∀ᵐ x ∂riemannianVolume I M, z x = ω x) :
    ∃ g h : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F, ContMDiffFormOn I ∞ g univ ∧
      (∀ᵐ x ∂riemannianVolume I M,
        green I F (riemannianVolume I M) 𝕜 isLocallyHaarOn_riemannianVolume 0 z x = g x) ∧
      ContMDiffFormOn I ∞ h univ ∧ (∀ x, mextDeriv I h x = 0) ∧
        ∀ x, ω x = h x + mcodiff I (mextDeriv I g) x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨h, hh, a, p, h1, h2, h3⟩ := exists_eq_harmonic_add_green_zero (F := F) (𝕜 := 𝕜) hμ z
  obtain ⟨s, hs, h4, h5⟩ := exists_contMDiffFormOn_of_mem_harmonic hg isOpen_univ
    Measure.restrict_univ hh
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_contMDiffFormOn_of_laplace_eq_zero (c := (0 : ℝ))
    (f := fun x => ω x - s x) hg ((mem_graph_extDeriv_iff hμ).1 h1)
    (mhasWeakCodiff_of_mem_graph hμ h2) (by
      filter_upwards [hz, h4, coeFn_add h p] with x hx hx1 hx2 hxO
      rw [zero_smul, zero_add, ← hx, ← hx1 hxO, h3, hx2, add_sub_cancel_left])
    ((green I F _ 𝕜 hμ 0 z).memLpForm.locMemLpFormOn univ) (a.memLpForm.locMemLpFormOn univ)
    (hω.sub hs)
  refine ⟨g, s, hg1, hg2.mono fun x hx => hx (mem_univ x), hs, fun x => h5 x (mem_univ x),
    fun x => ?_⟩
  rw [hg3 x (mem_univ x), zero_smul, zero_add, add_sub_cancel]

/-- **The Hodge decomposition of smooth forms**, in positive degree: on a compact manifold with a
smooth metric every smooth form is `ω = h + δdg + dδg` with smooth forms `h` and `g`, where
`dh = 0` and `δh = 0`. So `ω` is the sum of a harmonic form, the exact form `d(δg)` and the coexact
form `δ(dg)`, and all of them are smooth. -/
theorem ContMDiffFormOn.exists_hodge_decomposition (hg : IsContDiffMetric I M ∞)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hω : ContMDiffFormOn I ∞ ω univ) :
    ∃ g h : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ g univ ∧
      ContMDiffFormOn I ∞ h univ ∧ (∀ x, _root_.mextDeriv I h x = 0) ∧
      (∀ x, _root_.mcodiff I h x = 0) ∧ ∀ x, ω x =
        h x + (_root_.mcodiff I (_root_.mextDeriv I g) x +
          _root_.mextDeriv I (_root_.mcodiff I g) x) := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨g, h, h1, -, h2⟩ := LpForm.exists_contMDiffFormOn_green ℝ hg hω
    (LpForm.coeFn_toLp ((hω.of_le (by simp)).memLpForm_of_compactSpace 2))
  exact ⟨g, h, h1, h2⟩

/-- **The Hodge decomposition of smooth functions**: on a compact manifold with a smooth metric
every smooth form of degree 0 is `ω = h + δdg` with smooth `h` and `g`, where `dh = 0`. -/
theorem ContMDiffFormOn.exists_hodge_decomposition_zero (hg : IsContDiffMetric I M ∞)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F} (hω : ContMDiffFormOn I ∞ ω univ) :
    ∃ g h : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F, ContMDiffFormOn I ∞ g univ ∧
      ContMDiffFormOn I ∞ h univ ∧ (∀ x, _root_.mextDeriv I h x = 0) ∧
        ∀ x, ω x = h x + _root_.mcodiff I (_root_.mextDeriv I g) x := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨g, h, h1, -, h2⟩ := LpForm.exists_contMDiffFormOn_green_zero ℝ hg hω
    (LpForm.coeFn_toLp ((hω.of_le (by simp)).memLpForm_of_compactSpace 2))
  exact ⟨g, h, h1, h2⟩

end compact
