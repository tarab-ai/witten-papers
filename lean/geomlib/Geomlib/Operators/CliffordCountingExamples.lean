/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordCounting
import Geomlib.Operators.CliffordOscillator
import Geomlib.Operators.CliffordSquares
import Geomlib.Operators.CliffordTrace

/-!
# Examples for the number of zero vectors

Two examples for `CliffordModel.finrank_zero_add_finrank` and for its hypotheses `IsSector`,
`IsTrial` and `SplitsInto`:

* the oscillator on the line, with `K = 0` and `V` of positive dimension;
* a space `Z` of dimension zero, with `K ≠ 0` and `V = 0`. It is also an example for
  `CliffordModel.finrank_zero_le_numEven` and for `CliffordModel.trace_zero`.

The oscillator on the line is also an example for `CliffordModel.mem_graph_zero_of_apply_apply`: it
has two supercharges with the same square.

An example with `K ≠ 0` and `Z ≠ 0` is described in `Geomlib.Operators.CliffordCounting`, on paper
only.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped LinearPMap ContDiff InnerProductSpace

namespace CliffordModel

/-! ### The oscillator on the line -/

section oscillator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The fermions of the oscillator. -/
private abbrev Θ₂ := WithLp 2 (ℝ × ℝ)

private noncomputable def e₁ : Θ₂ := WithLp.toLp 2 (1, 0)

private noncomputable def e₂ : Θ₂ := WithLp.toLp 2 (0, 1)

private noncomputable def oscE : ℝ →L[ℝ] Θ₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁

private noncomputable def oscL : ℝ →L[ℝ] Θ₂ := -(ContinuousLinearMap.id ℝ ℝ).smulRight e₂

private theorem oscE_apply (y : ℝ) : oscE y = y • e₁ := rfl

private theorem oscL_apply (y : ℝ) : oscL y = -(y • e₂) := rfl

private theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

private theorem norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

variable {θ : Θ₂ →ₗ[ℝ] S →L[ℂ] S}

variable (θ) in
/-- The parity `-2 i θ(e₁) θ(e₂)`. -/
private noncomputable def oscP : S →L[ℂ] S := (-(2 * Complex.I)) • (θ e₁ * θ e₂)

private theorem oscP_apply (s : S) : oscP θ s = -(2 * Complex.I) • θ e₁ (θ e₂ s) := rfl

section rep

variable (hθ : IsCliffordRep θ)
include hθ

private theorem e₂_e₁ (s : S) : θ e₂ (θ e₁ s) = -θ e₁ (θ e₂ s) := by
  have h := hθ.anticomm_apply e₂ e₁ s
  have h0 : ⟪e₂, e₁⟫_ℝ = 0 := by simp [e₁, e₂, WithLp.prod_inner_apply]
  rw [h0, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem e₁_e₁ (s : S) : θ e₁ (θ e₁ s) = (1 / 2 : ℂ) • s := by
  rw [hθ.apply_self_apply, norm_e₁, ← Complex.coe_smul]
  norm_num

private theorem e₂_e₂ (s : S) : θ e₂ (θ e₂ s) = (1 / 2 : ℂ) • s := by
  rw [hθ.apply_self_apply, norm_e₂, ← Complex.coe_smul]
  norm_num

private theorem isParity_oscP : IsParity θ (oscP θ) where
  symm s t := by
    rw [oscP_apply, oscP_apply, inner_smul_left, inner_smul_right, hθ.inner_left, hθ.inner_left,
      e₂_e₁ hθ, inner_neg_right, map_neg, map_mul, Complex.conj_I, Complex.conj_ofNat]
    ring
  sq s := by
    simp only [oscP_apply, map_smul, e₂_e₁ hθ, e₂_e₂ hθ, map_neg, e₁_e₁ hθ, smul_smul, ← smul_neg]
    rw [smul_neg, ← neg_smul]
    convert one_smul ℂ s
    ring_nf
    simp
  anti v s := by
    have h1 : v = v.fst • e₁ + v.snd • e₂ := by
      refine (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext ?_ ?_) <;> simp [e₁, e₂]
    rw [h1]
    simp only [oscP_apply, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.map_smul_of_tower, e₂_e₁ hθ, e₂_e₂ hθ, e₁_e₁ hθ, map_neg]
    module

end rep

variable [FiniteDimensional ℂ S]

variable (θ) in
/-- The supercharge `D(h, m)` of the oscillator, with `B = 0`. -/
private noncomputable abbrev oscD (h m : ℝ) : FirstOrder ℂ ℝ S S :=
  massD θ oscE (fun _ => 0) oscL h m

omit [FiniteDimensional ℂ S] in
private theorem oscD_eq (h m : ℝ) : oscD θ h m = superOp θ oscE fun y => m • oscL y := by
  simp [oscD, massD]

omit [FiniteDimensional ℂ S] in
private theorem symbolVec_oscD (h m v : ℝ) :
    (oscD θ h m).symbolVec v = (v : ℂ) • (-Complex.I) • θ e₁ := by
  rw [oscD_eq, symbolVec_superOp, oscE_apply, map_smul, smul_comm, Complex.coe_smul]

omit [FiniteDimensional ℂ S] in
private theorem potential_oscD (h y : ℝ) : (oscD θ h 1).potential y = -(y : ℂ) • θ e₂ := by
  rw [oscD_eq, superOp_potential, one_smul, oscL_apply, map_neg, map_smul, neg_smul,
    Complex.coe_smul]

private theorem isDiracType_oscD (hθ : IsCliffordRep θ) (h m : ℝ) :
    (oscD θ h m).IsDiracType (1 / 2) := by
  have := FiniteDimensional.completeSpace ℂ S
  exact isDiracType_superOp hθ (fun v => by simp [oscE_apply, norm_smul, norm_e₁]) _

omit [FiniteDimensional ℂ S] in
private theorem potential_oscD_eq (h : ℝ) : (oscD θ h 1).potential =
    ⇑(-(Complex.ofRealCLM.smulRight (θ e₂)) : ℝ →L[ℝ] S →L[ℂ] S) := by
  funext y
  rw [potential_oscD, neg_smul]
  rfl

omit [FiniteDimensional ℂ S] in
private theorem contDiff_potential_oscD (h : ℝ) : ContDiff ℝ 1 (oscD θ h 1).potential := by
  rw [potential_oscD_eq]
  exact ContinuousLinearMap.contDiff _

private theorem adjoint_symbolVec_oscD (hθ : IsCliffordRep θ) (h m v : ℝ) :
    haveI := FiniteDimensional.completeSpace ℂ S
    adjoint ((oscD θ h m).symbolVec v) = (v : ℂ) • Complex.I • θ e₁ := by
  have := FiniteDimensional.completeSpace ℂ S
  rw [symbolVec_oscD, map_smulₛₗ, map_smulₛₗ, hθ.adjoint_apply]
  simp

/-- The commutator term in the square of the supercharge is half of the parity. -/
private theorem comm_oscD (hθ : IsCliffordRep θ) (h x : ℝ) (s : S) :
    haveI := FiniteDimensional.completeSpace ℂ S
    ∑ i, adjoint ((oscD θ h 1).symbolVec (OrthonormalBasis.singleton Unit ℝ i))
      (fderiv ℝ (oscD θ h 1).potential x (OrthonormalBasis.singleton Unit ℝ i) s) =
        (1 / 2 : ℂ) • oscP θ s := by
  have := FiniteDimensional.completeSpace ℂ S
  rw [potential_oscD_eq, ContinuousLinearMap.fderiv, Fintype.sum_unique, adjoint_symbolVec_oscD hθ,
    OrthonormalBasis.singleton_apply]
  simp only [oscP_apply, _root_.neg_apply, _root_.smul_apply, smulRight_apply, map_neg,
    Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, smul_smul, ← smul_neg]
  rw [smul_neg, ← neg_smul]
  congr 1
  ring

private theorem cross_oscD (hθ : IsCliffordRep θ) (h v x : ℝ) :
    haveI := FiniteDimensional.completeSpace ℂ S
    adjoint ((oscD θ h 1).symbolVec v) ∘L (oscD θ h 1).potential x =
      adjoint ((oscD θ h 1).potential x) ∘L (oscD θ h 1).symbolVec v := by
  have := FiniteDimensional.completeSpace ℂ S
  refine ContinuousLinearMap.ext fun s => ?_
  rw [adjoint_symbolVec_oscD hθ, potential_oscD, symbolVec_oscD, map_smulₛₗ, hθ.adjoint_apply]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul, e₂_e₁ hθ, map_neg,
    Complex.conj_ofReal]
  module

omit [FiniteDimensional ℂ S] in
private theorem norm_potential_oscD (hθ : IsCliffordRep θ) (h x : ℝ) (s : S) :
    ‖(oscD θ h 1).potential x s‖ ^ 2 = x ^ 2 / 2 * ‖s‖ ^ 2 := by
  rw [potential_oscD, _root_.smul_apply, norm_smul, mul_pow, hθ.norm_apply_sq, norm_e₂, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

omit [FiniteDimensional ℂ S] in
private theorem norm_oscP (hθ : IsCliffordRep θ) (s : S) : ‖oscP θ s‖ = ‖s‖ := by
  have h1 : ⟪oscP θ s, oscP θ s⟫_ℂ = ⟪s, s⟫_ℂ := by
    rw [(isParity_oscP hθ).symm, (isParity_oscP hθ).sq]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h1)

/-- The oscillator has a second supercharge `D' = p θ(e₂) + y θ(e₁)` with the same square. So the
zero vectors of `D = p θ(e₁) - y θ(e₂)` are zero vectors of `D'`. -/
example (hθ : IsCliffordRep θ) {ψ : States ℝ S}
    (h0 : (ψ, 0) ∈ ((superOp θ oscE oscL).closedOp volume).graph) :
    (ψ, 0) ∈ ((superOp θ ((ContinuousLinearMap.id ℝ ℝ).smulRight e₂)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight e₁)).closedOp volume).graph := by
  have hE (v : ℝ) : ‖oscE v‖ = ‖v‖ := by simp [oscE_apply, norm_smul, norm_e₁]
  have hE' (v : ℝ) : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight e₂ v‖ = ‖v‖ := by
    simp [norm_smul, norm_e₂]
  refine mem_graph_zero_of_apply_apply (E := oscE) (c := 1) hθ hE oscL.contDiff
    (ContinuousLinearMap.contDiff _) h0 fun φ χ hφ _ _ _ _ => ?_
  rw [Complex.ofReal_one, one_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have h2 (e f : Θ₂) (x : ℝ) (hef : ⟪e, f⟫_ℝ = 0) :
      adjoint ((ContinuousLinearMap.id ℝ ℝ).smulRight e) (x • f) = 0 := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.smulRight_apply,
      inner_smul_left, inner_smul_right, real_inner_comm, hef]
    simp
  have h3 : ⟪e₁, e₂⟫_ℝ = 0 := by simp [e₁, e₂, WithLp.prod_inner_apply]
  have h4 : adjoint oscE (oscL y) = 0 := by
    rw [oscL_apply, map_neg, oscE, h2 e₁ e₂ y h3, neg_zero]
  have h5 : cliffordBilin θ ((ContinuousLinearMap.id ℝ ℝ).smulRight e₁ ∘L
      adjoint ((ContinuousLinearMap.id ℝ ℝ).smulRight e₂)) =
        cliffordBilin θ (oscL ∘L adjoint oscE) := by
    rw [cliffordBilin_comp_adjoint θ _ _ (OrthonormalBasis.singleton Unit ℝ),
      cliffordBilin_comp_adjoint θ _ _ (OrthonormalBasis.singleton Unit ℝ)]
    refine ContinuousLinearMap.ext fun s => ?_
    simp only [Fintype.sum_unique, OrthonormalBasis.singleton_apply, oscE_apply, oscL_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    change θ e₂ (θ e₁ s) = θ e₁ (θ (-e₂) s)
    rw [e₂_e₁ hθ, map_neg, _root_.neg_apply, map_neg]
  change ⟪_, _⟫_ℂ = ⟪_, _⟫_ℂ
  rw [superOp_apply_apply _ hθ hE' h1 (ContinuousLinearMap.differentiableAt _),
    superOp_apply_apply _ hθ hE h1 (ContinuousLinearMap.differentiableAt _),
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, h4, h5,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    h2 e₂ e₁ y ((real_inner_comm _ _).trans h3), oscL_apply, norm_neg, norm_smul, norm_smul,
    norm_e₁, norm_e₂]

private theorem hasCompactEmbedding_oscD (hθ : IsCliffordRep θ) (h : ℝ) :
    ((oscD θ h 1).closedOp volume).HasCompactEmbedding := by
  have := FiniteDimensional.completeSpace ℂ S
  refine (isDiracType_oscD hθ h 1).hasCompactEmbedding_closedOp (OrthonormalBasis.singleton Unit ℝ)
    (contDiff_potential_oscD h) (cross_oscD hθ h)
    (W := fun x => x ^ 2 / 2 - 1 / 2) ?_ fun x s => ?_
  · have h1 := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))
    refine tendsto_atTop_add_const_right _ _
      (Tendsto.atTop_div_const two_pos (h1.congr fun x => ?_))
    simp
  · rw [comm_oscD hθ, norm_potential_oscD hθ]
    have h1 : RCLike.re (K := ℂ) ⟪s, (1 / 2 : ℂ) • oscP θ s⟫_ℂ ≤ 1 / 2 * ‖s‖ ^ 2 := by
      refine (re_inner_le_norm (𝕜 := ℂ) _ _).trans_eq ?_
      rw [norm_smul, norm_oscP hθ]
      norm_num
      ring
    linarith

/-- The kernel of the oscillator is even. -/
private theorem ker_oscD_le (hθ : IsCliffordRep θ) (h : ℝ) :
    ((oscD θ h 1).closedOp volume).ker ≤ evenStates (oscP θ) := by
  have := FiniteDimensional.completeSpace ℂ S
  intro ψ hψ
  rw [LinearPMap.mem_ker_iff_mem_graph] at hψ
  set Γ := (oscP θ).compLpL 2 (volume : Measure ℝ)
  have hD : (oscD θ h 1).IsLocallyBounded (volume : Measure ℝ) :=
    isLocallyBounded_massD continuous_const h 1
  have h1 : ‖ψ - Γ ψ‖ ^ 2 ≤ 2 * ‖(0 : States ℝ S) + Γ 0‖ ^ 2 := by
    refine FirstOrder.closedOp_induction hD (P := fun u w => ‖u - Γ u‖ ^ 2 ≤ 2 * ‖w + Γ w‖ ^ 2)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun u w φ hφ hc hu hw => ?_) hψ
    set g : ℝ → S := fun z => φ z - oscP θ (φ z)
    have hPφ : ContDiff ℝ ∞ fun z => oscP θ (φ z) :=
      ((oscP θ).contDiff.restrict_scalars ℝ).comp hφ
    have hg : ContDiff ℝ ∞ g := hφ.sub hPφ
    have hgc : HasCompactSupport g :=
      hc.mono' fun z hz => subset_tsupport _ fun h' => hz (by simp [g, h'])
    have hgP (z : ℝ) : oscP θ (g z) = -g z := by
      simp only [g, _root_.map_sub, (isParity_oscP hθ).sq, neg_sub]
    have hDg (z : ℝ) : (oscD θ h 1).apply g z =
        (oscD θ h 1).apply φ z + oscP θ ((oscD θ h 1).apply φ z) := by
      have h2 := apply_parity (E := oscE) (B := fun _ => 0) (L := oscL) (h := h) (m := 1)
        (isParity_oscP hθ) (hφ.differentiable (by simp) z)
      rw [← sub_neg_eq_add, ← h2, FirstOrder.apply_apply, FirstOrder.apply_apply,
        FirstOrder.apply_apply, fderiv_fun_sub (hφ.differentiable (by simp) z)
          (hPφ.differentiable (by simp) z), _root_.map_sub, _root_.map_sub]
      abel
    have e1 : (u - Γ u : States ℝ S) =ᵐ[volume] g := by
      filter_upwards [Lp.coeFn_sub u (Γ u), (oscP θ).coeFn_compLpL u, hu] with z h2 h3 h4
      rw [h2, Pi.sub_apply, h3, h4]
    have e2 : (w + Γ w : States ℝ S) =ᵐ[volume] (oscD θ h 1).apply g := by
      filter_upwards [Lp.coeFn_add w (Γ w), (oscP θ).coeFn_compLpL w, hw] with z h2 h3 h4
      rw [h2, Pi.add_apply, h3, h4, hDg]
    have h2 := (isDiracType_oscD hθ h 1).integral_norm_sq_apply (μ := volume)
      (OrthonormalBasis.singleton Unit ℝ) (contDiff_potential_oscD h)
      (cross_oscD hθ h) hg hgc
    have h3 (z : ℝ) : RCLike.re (K := ℂ) ⟪g z, (1 / 2 : ℂ) • oscP θ (g z)⟫_ℂ =
        -(1 / 2) * ‖g z‖ ^ 2 := by
      rw [hgP, inner_smul_right, inner_neg_right, inner_self_eq_norm_sq_to_K]
      change (1 / 2 * -((‖g z‖ : ℝ) : ℂ) ^ 2).re = _
      rw [show (1 / 2 * -((‖g z‖ : ℝ) : ℂ) ^ 2) = ((-(1 / 2) * ‖g z‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    simp only [comm_oscD hθ, h3, integral_const_mul] at h2
    rw [← Lp.integral_norm_sq_eq, ← Lp.integral_norm_sq_eq,
      integral_congr_ae (e1.mono fun z hz => congrArg (fun x : S => ‖x‖ ^ 2) hz),
      integral_congr_ae (e2.mono fun z hz => congrArg (fun x : S => ‖x‖ ^ 2) hz), h2]
    have h4 : 0 ≤ ∫ z, ∑ i, ‖fderiv ℝ g z (OrthonormalBasis.singleton Unit ℝ i)‖ ^ 2 :=
      integral_nonneg fun z => by positivity
    have h5 : 0 ≤ ∫ z, ‖(oscD θ h 1).potential z (g z)‖ ^ 2 :=
      integral_nonneg fun z => by positivity
    linarith
  rw [map_zero, add_zero, norm_zero] at h1
  have h2 : ψ - Γ ψ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by simpa using h1) (sq_nonneg _)))
  exact (sub_eq_zero.1 h2).symm

/-- Without the mass there is no zero vector. -/
private theorem ker_oscD_zero (hθ : IsCliffordRep θ) : ((oscD θ 1 0).closedOp volume).ker = ⊥ := by
  have := FiniteDimensional.completeSpace ℂ S
  refine (Submodule.eq_bot_iff _).2 fun ψ hψ => ?_
  rw [LinearPMap.mem_ker_iff_mem_graph] at hψ
  have hD : (oscD θ 1 0).IsLocallyBounded (volume : Measure ℝ) :=
    isLocallyBounded_massD continuous_const 1 0
  obtain ⟨u', h1, h2, -⟩ := (isDiracType_oscD hθ 1 0).isElliptic.exists_hasWeakFDeriv hD hψ
  obtain ⟨c, hc⟩ := h1.exists_ae_eq_const (by
    filter_upwards [h2, Lp.coeFn_zero S 2 volume] with x hx hx0 _
    have h3 : (oscD θ 1 0).symbol (u' x) = 0 := by
      rw [hx0] at hx
      have h4 : (oscD θ 1 0).potential x = 0 := by simp [oscD_eq, superOp_potential]
      have h5 : 0 = (oscD θ 1 0).symbol (u' x) + (oscD θ 1 0).potential x (ψ x) := hx
      rw [h4, _root_.zero_apply, add_zero] at h5
      exact h5.symm
    refine ContinuousLinearMap.ext_ring ?_
    rw [FirstOrder.symbol_eq_sum_symbolVec (OrthonormalBasis.singleton Unit ℝ),
      Fintype.sum_unique, symbolVec_oscD, OrthonormalBasis.singleton_apply] at h3
    have h4 := congrArg (θ e₁) h3
    simpa [e₁_e₁ hθ] using h4) isPreconnected_univ
  have h3 : MemLp (fun _ : ℝ => c) 2 volume :=
    (memLp_congr_ae (hc.mono fun x hx => hx (mem_univ x))).1 (Lp.memLp ψ)
  have h4 : c = 0 := by simpa using (memLp_const_iff ENNReal.ofNat_ne_top).1 h3
  refine Lp.ext ?_
  filter_upwards [hc, Lp.coeFn_zero S 2 volume] with x hx hx0
  rw [hx (mem_univ x), hx0, h4, Pi.zero_apply]

omit [FiniteDimensional ℂ S] in
private theorem oscD_one (h : ℝ) : oscD θ h 1 = oscD θ 1 1 := by rw [oscD_eq, oscD_eq]

private theorem isTrial_oscD (hθ : IsCliffordRep θ) : IsTrial (oscP θ) (fun h => oscD θ h 1) ⊤
    fun _ => ((oscD θ 1 1).closedOp volume).ker.subtype where
  mem := .of_forall fun _ v => ⟨trivial, ker_oscD_le hθ 1 v.2⟩
  norm _ := tendsto_const_nhds
  energy v := ⟨fun _ => 0, .of_forall fun h => by
    rw [oscD_one]
    exact LinearPMap.mem_ker_iff_mem_graph.1 v.2, tendsto_const_nhds⟩
  escape v R := by
    have h1 : Tendsto (fun h : ℝ => volume (Metric.closedBall (0 : ℝ) (R * h ^ (-(1 / 3) : ℝ))))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun h : ℝ => 2 * (R * h ^ (-(1 / 3) : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).const_mul R).const_mul 2
      simpa [Real.volume_closedBall] using ENNReal.tendsto_ofReal h2
    have m1 : MemLp (v : States ℝ S) 2 volume := Lp.memLp _
    have h3 := tendsto_setLIntegral_zero
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        m1.eLpNorm_lt_top).ne h1
    have h4 := h3.ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
    refine h4.congr fun h => ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    · simp
    · exact m1.aestronglyMeasurable.restrict

private theorem splitsInto_oscD (hθ : IsCliffordRep θ) : SplitsInto (fun h => oscD θ h 1) ⊤ ⊥
    fun _ => ((oscD θ 1 1).closedOp volume).ker.subtype := by
  intro h ψ hψ
  obtain ⟨w, hw, hw'⟩ := hψ.energy
  simp only [oscD_one] at hw
  obtain ⟨C, hC⟩ := hw'.norm.bddAbove_range
  choose u hu hu' using fun n => (LinearPMap.mem_graph_iff _).1 (hw n)
  obtain ⟨ψ₀, j, hj, hlim⟩ := (hasCompactEmbedding_oscD hθ 1).exists_seq u (max 1 C)
    (fun n => by simp only [hu, hψ.norm_eq, le_max_left])
    (fun n => by
      rw [hu']
      exact (hC ⟨n, rfl⟩).trans (le_max_right _ _))
  simp only [hu] at hlim
  have h1 : ψ₀ ∈ ((oscD θ 1 1).closedOp volume).ker := by
    refine LinearPMap.mem_ker_iff_mem_graph.2 ?_
    exact IsClosed.mem_of_tendsto (FirstOrder.isClosed_closedOp
      (isLocallyBounded_massD continuous_const 1 1))
      (hlim.prodMk_nhds (hw'.comp hj.tendsto_atTop)) (.of_forall fun n => hw _)
  refine ⟨j, hj, 0, Submodule.zero_mem _, ⟨ψ₀, h1⟩, ?_⟩
  simpa using tendsto_iff_norm_sub_tendsto_zero.1 hlim

/-- **Example** with `K = 0` and `V ≠ 0`: the oscillator on the line. Here `B = 0`, so `D(h, 1)`
does not depend on `h`; `D(1, 0)` has no zero vector, and `V` is the kernel of `D(1, 1)`, which
contains the product of the Gaussian function and a vector of `S`. -/
example [Nontrivial S] (hθ : IsCliffordRep θ) :
    ((oscD θ 1 1).closedOp volume).ker ≠ ⊥ ∧
      (Module.finrank ℂ ((oscD θ 1 1).closedOp volume).ker : ℤ) =
        sectorIndex (oscP θ) ⊤ (oscD θ 1 1) := by
  constructor
  · obtain ⟨s, hs, h⟩ := exists_oscillator_vacuum hθ
    have h1 : ((memLp_gaussian_smul (Z := ℝ) s).toLp _, 0) ∈
        ((oscD θ 1 1).closedOp volume).graph := by
      rw [oscD_eq]
      refine gaussian_smul_mem_graph (by fun_prop) fun z => ?_
      have h2 : θ e₂ s = Complex.I • θ e₁ s := h 1
      simp only [one_smul, oscL_apply, oscE_apply, map_neg, map_smul, _root_.neg_apply,
        _root_.smul_apply, h2, smul_comm z]
    intro h2
    have h3 := LinearPMap.mem_ker_iff_mem_graph.2 h1
    rw [h2, Submodule.mem_bot] at h3
    have h4 := (memLp_gaussian_smul (Z := ℝ) s).coeFn_toLp.symm.trans
      (h3 ▸ Lp.coeFn_zero S 2 volume)
    have h5 := congrFun (((contDiff_gaussian.continuous.smul continuous_const).ae_eq_iff_eq volume
      continuous_zero).1 h4) 0
    exact hs ((smul_eq_zero.1 h5).resolve_left (by simp [(gaussian_pos (0 : ℝ)).ne']))
  · have := (hasCompactEmbedding_oscD hθ 1).finiteDimensional_ker
    have h1 := finrank_zero_add_finrank (K := ⊥) (M := ⊤) (d := sectorIndex (oscP θ) ⊤ (oscD θ 1 1))
      hθ continuous_const (fun _ _ => (smul_zero _).symm) (isParity_oscP hθ) (isSector_top _)
      (by rw [ker_oscD_zero hθ, bot_inf_eq]) bot_le (fun h _ => ?_) (fun h _ => by
        rw [show massD θ oscE (fun _ => 0) oscL h 1 = _ from oscD_one h])
      (isTrial_oscD hθ) (splitsInto_oscD hθ)
    · simpa using h1.2
    · have : CompleteSpace (⊤ : Submodule ℂ (States ℝ S)) := isClosed_univ.completeSpace_coe
      exact (hasCompactEmbedding_oscD hθ h).part

end oscillator

/-! ### The space of dimension zero -/

section point

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [Subsingleton Z] [NormedAddCommGroup Θ]
  [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ}
  {P : S →L[ℂ] S}

omit [FiniteDimensional ℂ S] in
/-- On a point, almost everywhere is everywhere. -/
theorem forall_of_ae_of_subsingleton {p : Z → Prop} (h : ∀ᵐ z, p z) (z : Z) : p z := by
  obtain ⟨z', hz'⟩ := h.exists
  rwa [Subsingleton.elim z z']

/-- The states on a point have finite dimension. -/
theorem finiteDimensional_states_of_subsingleton : FiniteDimensional ℂ (States Z S) := by
  let f : States Z S →ₗ[ℂ] S :=
    { toFun := fun ψ => ψ 0
      map_add' := fun ψ ψ' => forall_of_ae_of_subsingleton (Lp.coeFn_add ψ ψ') 0
      map_smul' := fun c ψ => forall_of_ae_of_subsingleton (Lp.coeFn_smul c ψ) 0 }
  refine .of_injective f fun ψ ψ' h => Lp.ext (.of_forall fun z => ?_)
  rw [Subsingleton.elim z 0]
  exact h

omit [FiniteDimensional ℂ S] in
/-- The dilations of a point are trivial. -/
theorem toScale_eq_of_subsingleton (h : ℝ) (ψ : States Z S) : toScale h ψ = ψ := by
  rcases le_or_gt h 0 with hh | hh
  · rw [toScale, dite_eq_right hh.not_gt]
    rfl
  · refine Lp.ext ((coeFn_toScale hh ψ).trans (.of_forall fun z => ?_))
    simp [Module.finrank_zero_of_subsingleton, Subsingleton.elim _ z]

/-- The supercharges on a point are zero, since `B 0 = 0`. -/
theorem mem_graph_massD_of_subsingleton (hθ : IsCliffordRep θ)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (h m : ℝ) (ψ : States Z S) :
    (ψ, 0) ∈ ((massD θ E B L h m).closedOp volume).graph := by
  have := FiniteDimensional.completeSpace ℂ S
  have hB (z : Z) : B z = 0 := by simpa [Subsingleton.elim z 0] using hB2 0 0
  have hBc : Continuous B := continuous_of_const fun z z' => by rw [hB, hB]
  have h1 (φ : Z → S) (z : Z) : (massD θ E B L h m).apply φ z = 0 := by
    rw [massD, superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z), hB, Subsingleton.elim z 0,
      Finset.sum_eq_zero fun j _ => by
        rw [Subsingleton.elim (stdOrthonormalBasis ℝ Z j) 0, map_zero, map_zero,
          _root_.zero_apply]]
    simp
  refine (FirstOrder.mem_graph_closedOp_iff (isLocallyBounded_massD hBc h m)).2 fun φ _ _ => ?_
  rw [show (massD θ E B L h m).formalAdjoint = massD θ E B L h m from superOp_formalAdjoint E hθ]
  simp only [h1, inner_zero_left, integral_zero]
  exact integral_eq_zero_of_ae ((Lp.coeFn_zero S 2 volume).mono fun z hz => by
    simp only [hz, Pi.zero_apply, inner_zero_right])

private theorem isSector_evenStates (hθ : IsCliffordRep θ)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) : IsSector θ E B L P (evenStates P) where
  isClosed := isClosed_evenPart
  resolvent h m x y hxy := by
    have h1 : y = 0 :=
      LinearPMap.mem_graph_snd_inj _ hxy (mem_graph_massD_of_subsingleton hθ hB2 h m x) rfl
    simp only [h1, zero_add, zero_sub, Submodule.neg_mem_iff]
    exact ⟨((evenStates P).smul_mem_iff Complex.I_ne_zero).1,
      ((evenStates P).smul_mem_iff Complex.I_ne_zero).1⟩
  parity ψ hψ := by rwa [show P.compLpL 2 volume ψ = ψ from hψ]
  scale h ψ := by rw [toScale_eq_of_subsingleton]
  radial χ _ _ ψ hψ ψ' hψ' := by
    refine mem_evenStates_iff.2 ?_
    filter_upwards [hψ', mem_evenStates_iff.1 hψ] with z h1 h2
    rw [h1, ContinuousLinearMap.map_smul_of_tower, h2]

omit [FiniteDimensional ℝ Θ] in
/-- On a point every low-energy sequence of a closed subspace has a limit there. -/
theorem splitsInto_of_subsingleton {D : ℝ → FirstOrder ℂ Z S S} {M : Submodule ℂ (States Z S)}
    (hM : IsClosed (M : Set (States Z S))) :
    SplitsInto (V := EuclideanSpace ℂ (Fin 0)) D M M 0 := by
  intro h ψ hψ
  have := finiteDimensional_states_of_subsingleton (Z := Z) (S := S)
  have := FiniteDimensional.proper ℂ (States Z S)
  obtain ⟨F, -, j, hj, hlim⟩ := (isCompact_closedBall (0 : States Z S) 1).tendsto_subseq
    (x := ψ) fun n => by simp [hψ.norm_eq]
  refine ⟨j, hj, F, hM.mem_of_tendsto hlim (.of_forall fun n => hψ.mem _), 0, ?_⟩
  simpa [toScale_eq_of_subsingleton] using tendsto_iff_norm_sub_tendsto_zero.1 hlim

/-- On a point `K` is the space of all even states. -/
private theorem evenStates_eq_ker_inf (hθ : IsCliffordRep θ)
    (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (h m : ℝ) :
    evenStates (Z := Z) P = ((massD θ E B L h m).closedOp volume).ker ⊓ evenStates P :=
  (inf_eq_right.2 fun ψ _ =>
    LinearPMap.mem_ker_iff_mem_graph.2 (mem_graph_massD_of_subsingleton hθ hB2 h m ψ)).symm

/-- **Example** with `K ≠ 0` and `V = 0`: the space `Z` is a point. Then `D(h, m) = 0`, and `K` is
the space of all even states. -/
example (hθ : IsCliffordRep θ) (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (hP : IsParity θ P)
    {s : S} (hs : s ≠ 0) (hs' : P s = s) : evenStates (Z := Z) P ≠ ⊥ ∧
      (Module.finrank ℂ (evenStates (Z := Z) P) : ℤ) =
        sectorIndex P (evenStates P) (massD θ E B L 1 1) := by
  have hfin : FiniteDimensional ℂ (States Z S) :=
    finiteDimensional_states_of_subsingleton
  have hM := isSector_evenStates (E := E) (L := L) (P := P) hθ hB2
  have hB (z : Z) : B z = 0 := by simpa [Subsingleton.elim z 0] using hB2 0 0
  constructor
  · have m1 : MemLp (fun _ : Z => s) 2 volume :=
      continuous_const.memLp_of_hasCompactSupport (.intro isCompact_univ fun z hz => by simp at hz)
    intro h1
    have h2 : m1.toLp _ ∈ evenStates P := by
      refine mem_evenStates_iff.2 (m1.coeFn_toLp.mono fun z hz => ?_)
      rw [hz, hs']
    rw [h1, Submodule.mem_bot] at h2
    exact hs (forall_of_ae_of_subsingleton
      (m1.coeFn_toLp.symm.trans (h2 ▸ Lp.coeFn_zero S 2 volume)) 0)
  · have key := finrank_zero_add_finrank (K := evenStates P) (E := E) (L := L)
      (d := sectorIndex P (evenStates P) (massD θ E B L 1 1)) (V := EuclideanSpace ℂ (Fin 0))
      (Ψ := fun _ => 0) hθ (continuous_of_const fun z z' => by rw [hB, hB]) hB2 hP hM ?_ le_rfl
      (fun h _ => LinearPMap.hasCompactEmbedding_of_finiteDimensional _) (fun h _ => ?_) ?_ ?_
    · simpa using key.2
    · exact evenStates_eq_ker_inf hθ hB2 1 0
    · refine congrArg (sectorIndex P (evenStates P)) ?_
      simp only [massD, hB, smul_zero]
    · refine ⟨.of_forall fun _ _ => Submodule.zero_mem _, fun v => ?_,
        fun v => ⟨0, .of_forall fun h => Submodule.zero_mem _, tendsto_const_nhds⟩, fun v R => ?_⟩
      · rw [Subsingleton.elim v 0]
        simp
      · refine tendsto_const_nhds.congr fun h => (?_ : _ = _)
        rw [LinearMap.zero_apply, eLpNorm_congr_ae ((Lp.coeFn_zero S 2 volume).filter_mono
          (ae_mono Measure.restrict_le_self)), eLpNorm_zero]
    · exact splitsInto_of_subsingleton hM.isClosed

/-- The lower bound for the number of the small eigenvalues, on a point: the theorem
`finrank_zero_le_numEven` with `V = K`, the space of all even states. -/
example (hθ : IsCliffordRep θ) (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (hP : IsParity θ P) :
    ∀ᶠ h in atTop, (Module.finrank ℂ (evenStates (Z := Z) P) : ℕ∞) ≤
      numEven P (evenStates P) (massD θ E B L h 1) 1 := by
  have : FiniteDimensional ℂ (States Z S) := finiteDimensional_states_of_subsingleton
  have hB (z : Z) : B z = 0 := by simpa [Subsingleton.elim z 0] using hB2 0 0
  exact finrank_zero_le_numEven hθ (continuous_of_const fun z z' => by rw [hB, hB]) hB2 hP
    (isSector_evenStates hθ hB2) (evenStates_eq_ker_inf hθ hB2 1 0) le_rfl _ le_rfl one_pos

/-- **The representation of a symmetry, on a point.** Let `W` be a unitary map of the values that
commutes with the parity, and `U` the symmetry of the states given by `W`. Then `trace_zero`
applies, with the traces for `h = 1`. For `W = 1` the trace on `K` is the dimension of `K`, which is
not zero by the example above. -/
example (hθ : IsCliffordRep θ) (hB2 : ∀ (r : ℝ) z, B (r • z) = r ^ 2 • B z) (hP : IsParity θ P)
    (W : S ≃ₗᵢ[ℂ] S) (hW : ∀ s, P (W s) = W (P s)) {U : States Z S →ₗᵢ[ℂ] States Z S}
    (hU : ∀ F, U F = Lp.transport volume
      (LinearIsometryEquiv.refl ℝ Z).toContinuousLinearEquiv W F) : ∃ hUK h1 h2,
      LinearMap.trace ℂ (evenStates (Z := Z) P) (U.toLinearMap.restrict hUK) =
        LinearMap.trace ℂ (((massD θ E B L 1 1).closedOp volume).ker ⊓ evenStates P ⊓
          evenStates P : Submodule ℂ (States Z S)) (U.toLinearMap.restrict h1) -
        LinearMap.trace ℂ (((massD θ E B L 1 1).closedOp volume).ker ⊓ evenStates P ⊓
          oddStates P : Submodule ℂ (States Z S)) (U.toLinearMap.restrict h2) := by
  have : FiniteDimensional ℂ (States Z S) := finiteDimensional_states_of_subsingleton
  have hB (z : Z) : B z = 0 := by simpa [Subsingleton.elim z 0] using hB2 0 0
  have hUP (F : States Z S) : P.compLpL 2 volume (U F) = U (P.compLpL 2 volume F) := by
    refine Lp.ext ((P.coeFn_compLpL _).trans ?_)
    rw [hU, hU]
    filter_upwards [Lp.coeFn_transport_isometry (.refl ℝ Z) W (ae_eq_refl F),
      Lp.coeFn_transport_isometry (.refl ℝ Z) W (P.coeFn_compLpL (μ := volume) F)] with z h1 h2
    rw [h1, h2, hW]
  have hUK (F) (hF : F ∈ evenStates (Z := Z) P) : U F ∈ evenStates P :=
    (hUP F).trans (congrArg U hF)
  have hUo (F) (hF : F ∈ oddStates (Z := Z) P) : U F ∈ oddStates P :=
    (hUP F).trans ((congrArg U hF).trans (map_neg U F))
  have hker (ψ : States Z S) : ψ ∈ ((massD θ E B L 1 1).closedOp volume).ker :=
    LinearPMap.mem_ker_iff_mem_graph.2 (mem_graph_massD_of_subsingleton hθ hB2 1 1 ψ)
  refine ⟨hUK, fun ψ hψ => ⟨⟨hker _, hUK ψ hψ.2⟩, hUK ψ hψ.2⟩,
    fun ψ hψ => ⟨⟨hker _, hUK ψ hψ.1.2⟩, hUo ψ hψ.2⟩, ?_⟩
  refine trace_zero (E := E) (L := L) hθ (continuous_of_const fun z z' => by rw [hB, hB]) hB2 hP
    (isSector_evenStates hθ hB2) (evenStates_eq_ker_inf hθ hB2 1 0) le_rfl
    (fun h _ => LinearPMap.hasCompactEmbedding_of_finiteDimensional _)
    (splitsInto_of_subsingleton (isSector_evenStates (E := E) (L := L) hθ hB2).isClosed) hU hUK
    (Frequently.of_forall fun h => ?_)
  rw [show massD θ E B L h 1 = massD θ E B L 1 1 by simp only [massD, hB, smul_zero]]
  exact ⟨_, _, rfl⟩

end point

end CliffordModel
