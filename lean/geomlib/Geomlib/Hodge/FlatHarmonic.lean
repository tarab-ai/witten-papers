/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Cone
import Geomlib.Hodge.FormSystem
import Geomlib.Manifold.Star.StarWeak
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Closed and coclosed forms on a Euclidean space have harmonic components

Let `u` be a form of positive degree on an open set `Ω` of a Euclidean space `V`, of class `C²`,
with `du = 0` and `δu = 0`. Then the Laplace operator of `V`, applied to `u` as a function with
values in the space of the alternating maps, gives zero (`harmonicOnNhd_of_extDeriv_flatCodiff`). So
all components of `u` are harmonic functions in the sense of Mathlib. By the theorem on regularity
the same holds for a weak solution in `L²_loc`, up to a set of measure zero
(`HasWeakExtDeriv.exists_harmonicOnNhd`).

The algebra is Cartan's identity `ι_X (dA) = A X - d(ι_X A)` for the linear map `A = D²u(x)(e_i)`
and `X = e_i`. The sum over `i` of the last terms is `d(δu)`, since the second derivative is
symmetric.
-/

open MeasureTheory Set Filter Module InnerProductSpace
open ContinuousAlternatingMap (alternatizeUncurryFinCLM)
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {Ω : Set V}

/-- If the derivative of `v` satisfies a linear equation with constant coefficients, then so do the
derivatives of `fderiv ℝ v`. -/
private theorem clm_apply_snd_fderiv {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Set E}
    {D : E → E'} {T : E →L[ℝ] E'} {y : E} (hT : HasFDerivAt D T y) (hy : Ω ∈ 𝓝 y) (L : E' →L[ℝ] G)
    (h : ∀ x ∈ Ω, L (D x) = 0) (a : E) : L (T a) = 0 := by
  have h3 : HasFDerivAt (fun x => L (D x)) (L ∘L T) y := L.hasFDerivAt.comp y hT
  have h4 : HasFDerivAt (fun x => L (D x)) (0 : E →L[ℝ] G) y :=
    (hasFDerivAt_const (0 : G) y).congr_of_eventuallyEq (Filter.mem_of_superset hy h)
  exact congrArg (fun S => S a) (h3.unique h4)

/-- **A closed and coclosed form of class `C²` on an open set of a Euclidean space is harmonic**, as
a function with values in the alternating maps. By `HarmonicAt.comp_CLM` its components are harmonic
functions. -/
theorem harmonicOnNhd_of_extDeriv_flatCodiff {v : V → V [⋀^Fin (n + 1)]→L[ℝ] F} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (h1 : ∀ x ∈ Ω, extDeriv v x = 0) (h2 : ∀ x ∈ Ω, flatCodiff v x = 0) :
    HarmonicOnNhd v Ω := by
  intro x hx
  refine ⟨hv.contDiffAt (hΩ.mem_nhds hx), Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy => ?_⟩
  have hvy : ContDiffAt ℝ 2 v y := hv.contDiffAt (hΩ.mem_nhds hy)
  set T := fderiv ℝ (fderiv ℝ v) y
  have hT : HasFDerivAt (fderiv ℝ v) T y :=
    ((hvy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hsymm (a b : V) : T a b = T b a := (hvy.isSymmSndFDerivAt (by simp)).eq a b
  let b := stdOrthonormalBasis ℝ V
  -- the derivatives of the two equations
  have e1 (a : V) : ContinuousAlternatingMap.alternatizeUncurryFin (T a) = 0 :=
    clm_apply_snd_fderiv hT (hΩ.mem_nhds hy) (alternatizeUncurryFinCLM ℝ V F) h1 a
  have e2 (a : V) : ∑ i, (T a (b i)).curryLeft (b i) = 0 := by
    have h := clm_apply_snd_fderiv hT (hΩ.mem_nhds hy) (extDerivCodiff.codiffL V F n)
      (fun x hx => (extDerivCodiff.flatCodiff_eq_codiffL v x).symm.trans (h2 x hx)) a
    rwa [extDerivCodiff.codiffL_apply, neg_eq_zero] at h
  -- Cartan's identity
  let L (i) : V →L[ℝ] V [⋀^Fin n]→L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ _ (b i)) ∘L (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := V) (F := F)).toContinuousLinearMap ∘L T (b i)
  have e3 (i) : T (b i) (b i) = ContinuousAlternatingMap.alternatizeUncurryFin (L i) := by
    rw [← ContinuousAlternatingMap.alternatizeUncurryFin_add_curryLeft (T (b i)) (b i) (L i)
      fun _ => rfl, e1]
    ext m
    simp
  have e4 : ∑ i, L i = 0 := by
    ext1 a
    rw [_root_.sum_apply, _root_.zero_apply, ← e2 a]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun c : V [⋀^Fin (n + 1)]→L[ℝ] F => c.curryLeft (b i)) (hsymm (b i) a)
  change Laplacian.laplacian v y = 0
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply]
  change ∑ i, T (b i) (b i) = 0
  simp_rw [e3]
  exact (map_sum (alternatizeUncurryFinCLM ℝ V F) L Finset.univ).symm.trans (by rw [e4, map_zero])

/-- **A weakly closed and coclosed form in `L²_loc` on an open set of a Euclidean space** is almost
everywhere equal to a smooth form whose components are harmonic functions. -/
theorem HasWeakExtDeriv.exists_harmonicOnNhd [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ F] {u : V → V [⋀^Fin (n + 1)]→L[ℝ] F}
    (h1 : HasWeakExtDeriv Ω u (fun _ => 0) volume)
    (h2 : MHasWeakCodiff 𝓘(ℝ, V) Ω volume u fun _ => 0) (hu : LocMemLpOn u 2 volume Ω) :
    ∃ v : V → V [⋀^Fin (n + 1)]→L[ℝ] F, ContDiffOn ℝ ∞ v Ω ∧ (∀ᵐ x, x ∈ Ω → u x = v x) ∧
      (∀ x ∈ Ω, extDeriv v x = 0) ∧ (∀ x ∈ Ω, flatCodiff v x = 0) ∧ HarmonicOnNhd v Ω := by
  have := FiniteDimensional.completeSpace ℝ F
  have hΩ := h1.isOpen
  obtain ⟨v, hv, huv⟩ := h1.exists_contDiffOn_of_codiff (W := fun _ => .id ℝ _)
    (z := fun _ => 0) h2 contDiffOn_const
    (fun _ _ a ha => by
      change 0 < formInner ℝ a a
      rw [formInner_self]
      exact pow_pos ((formNorm_nonneg a).lt_of_ne' (mt formNorm_eq_zero_iff.1 ha)) 2)
    hu contDiffOn_const contDiffOn_const
  have hv1 : ContDiffOn ℝ 1 v Ω := hv.of_le (by simp)
  -- the classical derivatives of `v` are the weak ones of `u`
  have h3 : ∀ x ∈ Ω, extDeriv v x = 0 := by
    have h := (HasWeakExtDeriv.of_contDiffOn hΩ hv1).unique
      (h1.congr_ae huv (Eventually.of_forall fun _ _ => rfl))
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hΩ.measurableSet).2 h) hΩ
      ((alternatizeUncurryFinCLM ℝ V F).continuous.comp_continuousOn
        (hv1.continuousOn_fderiv_of_isOpen hΩ le_rfl)) continuousOn_const
  have h4 : ∀ x ∈ Ω, flatCodiff v x = 0 := by
    have h := (mhasWeakCodiff_restrict_iff.2 (mhasWeakCodiff_flatCodiff hΩ hv1)).unique_ae
      (mhasWeakCodiff_restrict_iff.2 (h2.congr_ae huv (Eventually.of_forall fun _ _ => rfl)))
      ((isLocallyHaarOn_univ_of_isAddHaar volume).restrict hΩ (subset_univ Ω))
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hΩ.measurableSet).2
      ((ae_restrict_iff' hΩ.measurableSet).1 h |>.mono fun x hx hxΩ => hx hxΩ hxΩ)) hΩ
        (continuousOn_flatCodiff hΩ hv1) continuousOn_const
  exact ⟨v, hv, huv, h3, h4, harmonicOnNhd_of_extDeriv_flatCodiff hΩ (hv.of_le (by simp)) h3 h4⟩
