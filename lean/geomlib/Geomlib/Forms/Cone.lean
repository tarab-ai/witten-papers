/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Mollify
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The averaged cone operator

The usual proof of Poincaré's lemma on a domain `D` that is star-shaped with respect to `y` uses the
operator `(K_y ω)(x) = ∫₀¹ t ^ n ι_{x - y} ω(y + t (x - y)) dt` on forms of degree `n + 1`, with
`d K_y + K_y d = 1`. For a convex domain all points `y` are possible, and the formula remains true
for the mean `K` of the operators `K_y` with respect to a probability measure `ρ`. If `ρ` has a
bounded density, `K` is bounded in `L^p` and is a homotopy also for the weak exterior derivative;
this is in the file `Geomlib.Forms.ConeBound`. No singular kernel is needed.

## Main definitions

* `coneForm ρ ω`: the operator `K` for the probability measure `ρ`.
* `coneFormOn ρ T ω`: the part of it with parameters `t ∈ T`.

## Main statements

* `contDiffOn_coneForm`: `K` maps forms of class `C^k` to forms of class `C^k`.
* `extDeriv_coneForm_add_coneForm_extDeriv`: `d (K ω) + K (d ω) = ω` in positive degree.
* `coneForm_extDeriv_zero`: `K (d f) = f - ∫ f dρ` in degree zero.
* `coneForm_const`: the values for constant forms.
* `ContinuousAlternatingMap.alternatizeUncurryFin_of_curryLeft` and
  `ContinuousAlternatingMap.alternatizeUncurryFin_add_curryLeft`: the two identities of multilinear
  algebra behind the formula.
* `IsCompact.convexJoin`: the join of two compact sets is compact.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Two identities of multilinear algebra -/

namespace ContinuousAlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

/-- The alternatization of `v ↦ ι_v ω` is `(n + 1) • ω`. -/
theorem alternatizeUncurryFin_of_curryLeft (ω : E [⋀^Fin (n + 1)]→L[ℝ] F)
    (L : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) (hL : ∀ v, L v = ω.curryLeft v) :
    alternatizeUncurryFin L = ((n : ℝ) + 1) • ω := by
  ext v
  rw [alternatizeUncurryFin_apply]
  have h : ∀ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (L (v i)) (i.removeNth v) = ω v := by
    intro i
    rw [hL, curryLeft_apply_apply]
    have h1 := ω.toAlternatingMap.map_insertNth i (v i) (i.removeNth v)
    simp only [Fin.insertNth_self_removeNth] at h1
    have h1' : ω v = (-1 : ℤ) ^ (i : ℕ) • ω (Matrix.vecCons (v i) (i.removeNth v)) := h1
    rw [h1']
  simp [h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]

/-- **Cartan's formula in one point**: the alternatization of `v ↦ ι_X (A v)` plus `ι_X` of the
alternatization of `A` is `A X`. -/
theorem alternatizeUncurryFin_add_curryLeft (A : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) (X : E)
    (L : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) (hL : ∀ v, L v = (A v).curryLeft X) :
    alternatizeUncurryFin L + (alternatizeUncurryFin A).curryLeft X = A X := by
  ext v
  rw [add_apply, alternatizeUncurryFin_apply, curryLeft_apply_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_succ (n := n + 1)]
  have h0 : (Fin.removeNth 0 (Matrix.vecCons X v) : Fin (n + 1) → E) = v := by
    ext i; simp [Fin.removeNth]
  have h : ∀ i : Fin (n + 1), (-1 : ℤ) ^ ((i.succ : Fin (n + 2)) : ℕ) •
      (A (Matrix.vecCons X v i.succ)) (i.succ.removeNth (Matrix.vecCons X v)) =
      -((-1 : ℤ) ^ (i : ℕ) • (L (v i)) (i.removeNth v)) := by
    intro i
    have h1 : (i.succ.removeNth (Matrix.vecCons X v) : Fin (n + 1) → E) =
        Matrix.vecCons X (i.removeNth v) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Fin.removeNth]
      · simp [Fin.removeNth, Fin.succ_succAbove_succ]
    rw [h1, hL, curryLeft_apply_apply, Matrix.cons_val_succ, Fin.val_succ, pow_succ]
    simp
  simp only [h, h0, Finset.sum_neg_distrib]
  simp

/-- In degree zero, `ι_X` of the alternatization of `A` is `A X`. -/
theorem curryLeft_alternatizeUncurryFin_zero (A : E →L[ℝ] E [⋀^Fin 0]→L[ℝ] F) (X : E) :
    (alternatizeUncurryFin A).curryLeft X = A X := by
  ext v
  rw [curryLeft_apply_apply, alternatizeUncurryFin_apply, Fin.sum_univ_one]
  simp [Subsingleton.elim (Fin.removeNth 0 (Matrix.vecCons X v)) v]

end ContinuousAlternatingMap

/-! ### The join of two compact sets -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

/-- The union of the segments between the points of two compact sets is compact. -/
theorem IsCompact.convexJoin {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  have h : _root_.convexJoin ℝ s t =
      (fun p : E × E × ℝ => p.1 + p.2.2 • (p.2.1 - p.1)) '' (s ×ˢ t ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_convexJoin, segment_eq_image', mem_image, Prod.exists, mem_prod]
    grind
  rw [h]
  exact (hs.prod (ht.prod isCompact_Icc)).image (by fun_prop)

/-- The points `y + t (x - y)`, `0 ≤ t ≤ 1`, lie in the join. -/
theorem add_smul_sub_mem_convexJoin {s u : Set E} {x y : E} (hy : y ∈ s) (hx : x ∈ u) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : y + t • (x - y) ∈ convexJoin ℝ s u :=
  mem_convexJoin.2 ⟨y, hy, x, hx, by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩⟩

/-! ### Definition -/

section definition

variable [MeasurableSpace E]

/-- The integrand of the cone operator: `t ^ n ι_{x - y} ω(y + t (x - y))`, for `p = (y, t)`. -/
noncomputable def coneIntegrand (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) (p : E × ℝ) :
    E [⋀^Fin n]→L[ℝ] F :=
  p.2 ^ n • (ω (p.1 + p.2 • (x - p.1))).curryLeft (x - p.1)

/-- The part of the cone operator with parameters `t ∈ T`. -/
noncomputable def coneFormOn (ρ : Measure E) (T : Set ℝ) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F)
    (x : E) : E [⋀^Fin n]→L[ℝ] F :=
  ∫ p, coneIntegrand ω x p ∂(ρ.prod (volume.restrict T))

/-- **The averaged cone operator** of a probability measure `ρ` on `E`:
`(K ω)(x) = ∫ ∫₀¹ t ^ n ι_{x - y} ω(y + t (x - y)) dt dρ(y)`, for forms `ω` of degree `n + 1`. If
`ρ` is the point mass at `y`, this is the operator of the usual proof of Poincaré's lemma with the
cone over `y`. If `ρ` has a bounded density, the operator is bounded for `L^p` norms. -/
noncomputable def coneForm (ρ : Measure E) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    E [⋀^Fin n]→L[ℝ] F :=
  coneFormOn ρ (Icc 0 1) ω x

end definition

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}
  [IsProbabilityMeasure ρ] {B D : Set E} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}

/-! ### Elementary rules -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure ρ] in
@[simp]
theorem coneForm_zero (ρ : Measure E) :
    coneForm ρ (fun _ => (0 : E [⋀^Fin (n + 1)]→L[ℝ] F)) = 0 := by
  ext1 x
  have h (p : E × ℝ) : coneIntegrand (fun _ => (0 : E [⋀^Fin (n + 1)]→L[ℝ] F)) x p = 0 := by
    rw [coneIntegrand]
    ext v
    simp
  simp [coneForm, coneFormOn, h]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure ρ] in
/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem coneForm_const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (ρ : Measure E) (c : 𝕜) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) :
    coneForm ρ (c • ω) = c • coneForm ρ ω := by
  ext1 x
  rw [Pi.smul_apply, coneForm, coneForm, coneFormOn, coneFormOn, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [coneIntegrand, Pi.smul_apply]
  rw [smul_comm c]
  rfl

omit [BorelSpace E] in
/-- **The cone operator of a constant form** `ω₀`: `(K ω₀)(x) = (n + 1)⁻¹ ι_{x - b} ω₀`, where `b`
is the barycentre of `ρ`. -/
theorem coneForm_const [CompleteSpace F] (hρ : Integrable (fun y => y) ρ)
    (ω₀ : E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    coneForm ρ (fun _ => ω₀) x = ((n : ℝ) + 1)⁻¹ • ω₀.curryLeft (x - ∫ y, y ∂ρ) := by
  have h1 : coneForm ρ (fun _ => ω₀) x = ∫ q : ℝ × E, q.1 ^ n • ω₀.curryLeft (x - q.2)
      ∂((volume.restrict (Icc (0 : ℝ) 1)).prod ρ) :=
    (integral_prod_swap (fun q : ℝ × E => q.1 ^ n • ω₀.curryLeft (x - q.2)))
  have h2 : ∫ y, ω₀.curryLeft (x - y) ∂ρ = ω₀.curryLeft (x - ∫ y, y ∂ρ) := by
    have h3 := ω₀.curryLeft.integral_comp_comm (φ := fun y => x - y) ((integrable_const x).sub hρ)
    rw [integral_sub (integrable_const x) hρ] at h3
    simpa using h3
  rw [h1, integral_prod_smul (fun t : ℝ => t ^ n) fun y => ω₀.curryLeft (x - y), h2,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-! ### Smooth forms -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiffOn_coneIntegrand (hc : Convex ℝ D) (hBD : B ⊆ D) {k : ℕ∞}
    (hω : ContDiffOn ℝ k ω D) :
    ContDiffOn ℝ k (coneIntegrand ω).uncurry (D ×ˢ (B ×ˢ Icc (0 : ℝ) 1)) := by
  have h1 : ContDiffOn ℝ k (fun q : E × E × ℝ => ω (q.2.1 + q.2.2 • (q.1 - q.2.1)))
      (D ×ˢ (B ×ˢ Icc (0 : ℝ) 1)) := by
    refine hω.comp (by fun_prop) ?_
    rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
    exact hc.add_smul_sub_mem (hBD hy) hx ht
  have h2 : ContDiffOn ℝ k (fun q : E × E × ℝ => (ω (q.2.1 + q.2.2 • (q.1 - q.2.1))).curryLeft)
      (D ×ˢ (B ×ˢ Icc (0 : ℝ) 1)) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F)
      (n := n)).contDiff.comp_contDiffOn h1
  have h3 : ContDiff ℝ k fun q : E × E × ℝ => q.2.2 ^ n := by fun_prop
  exact h3.contDiffOn.smul (h2.clm_apply (by fun_prop))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsProbabilityMeasure ρ] in
/-- The measure `dρ(y) dt` on `E × [0, 1]` is carried by `B × [0, 1]`, if `ρ` is carried by `B`. -/
theorem restrict_prod_Icc_eq [SFinite ρ] (hB : ∀ᵐ y ∂ρ, y ∈ B) :
    (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))).restrict (B ×ˢ Icc (0 : ℝ) 1) =
      ρ.prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hB,
    Measure.restrict_restrict measurableSet_Icc, inter_self]

/-- **The cone operator maps forms of class `C^k` to forms of class `C^k`**, on every convex open
set that contains a compact carrier `B` of the measure `ρ`. -/
theorem contDiffOn_coneForm (hD : IsOpen D) (hc : Convex ℝ D) (hBc : IsCompact B) (hBD : B ⊆ D)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {k : ℕ∞} (hω : ContDiffOn ℝ k ω D) :
    ContDiffOn ℝ k (coneForm ρ ω) D := by
  have h1 := ContDiffOn.parametric_integral hD (hBc.prod isCompact_Icc) subset_rfl
    (contDiffOn_coneIntegrand hc hBD hω) (μ := ρ.prod (volume.restrict (Icc (0 : ℝ) 1)))
    (measure_ne_top _ _)
  rwa [restrict_prod_Icc_eq hB] at h1

omit [IsProbabilityMeasure ρ] in
/-- Functions of `(y, t)` that are continuous on `B × [0, 1]` are integrable for `dρ(y) dt`. -/
theorem integrable_prod_Icc_of_continuousOn [IsFiniteMeasure ρ] {G : Type*} [NormedAddCommGroup G]
    (hBc : IsCompact B) (hB : ∀ᵐ y ∂ρ, y ∈ B) {f : E × ℝ → G}
    (hf : ContinuousOn f (B ×ˢ Icc (0 : ℝ) 1)) :
    Integrable f (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have h1 := hf.integrableOn_compact (μ := ρ.prod (volume.restrict (Icc (0 : ℝ) 1)))
    (hBc.prod isCompact_Icc)
  rwa [IntegrableOn, restrict_prod_Icc_eq hB] at h1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsProbabilityMeasure ρ] in
theorem ae_prod_Icc_mem (hB : ∀ᵐ y ∂ρ, y ∈ B) :
    ∀ᵐ p ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))), p.1 ∈ B ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae hB).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))

/-- The mean over `(y, t)` of the derivative of `t ↦ f (y + t (x - y))`, times a weight. -/
private theorem integral_deriv_cone {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hBc : IsCompact B) (hB : ∀ᵐ y ∂ρ, y ∈ B) {f f' : E → ℝ → G}
    (hf : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f y) (f' y t) t)
    (hf' : ContinuousOn (fun p : E × ℝ => f' p.1 p.2) (B ×ˢ Icc (0 : ℝ) 1)) :
    ∫ p, f' p.1 p.2 ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) = ∫ y, (f y 1 - f y 0) ∂ρ := by
  rw [integral_prod _ (integrable_prod_Icc_of_continuousOn hBc hB hf')]
  refine integral_congr_ae (hB.mono fun y hy => ?_)
  have h1 : ContinuousOn (f' y) (Icc 0 1) :=
    hf'.comp (f := fun t => (y, t)) (by fun_prop) fun t ht => ⟨hy, ht⟩
  change ∫ t in Icc (0 : ℝ) 1, f' y t = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · rw [uIcc_of_le zero_le_one]
    exact hf y hy
  · rw [← uIcc_of_le (zero_le_one' ℝ)] at h1
    exact h1.intervalIntegrable

/-- `ω ↦ (v ↦ ι_v ω)` as a bounded linear map. -/
private noncomputable def curryL (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :
    E [⋀^Fin (n + 1)]→L[ℝ] F →L[ℝ] E →L[ℝ] E [⋀^Fin n]→L[ℝ] F :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ)).toContinuousLinearMap

/-- The derivative with respect to `x` of the integrand of the cone operator. -/
private noncomputable def coneDeriv (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) (p : E × ℝ) :
    E →L[ℝ] E [⋀^Fin n]→L[ℝ] F :=
  p.2 ^ n • (p.2 • ((ContinuousLinearMap.apply ℝ (E [⋀^Fin n]→L[ℝ] F) (x - p.1) ∘L curryL E F n) ∘L
    fderiv ℝ ω (p.1 + p.2 • (x - p.1))) + curryL E F n (ω (p.1 + p.2 • (x - p.1))))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coneDeriv_apply (x : E) (p : E × ℝ) (v : E) :
    coneDeriv ω x p v = p.2 ^ n • (p.2 • (fderiv ℝ ω (p.1 + p.2 • (x - p.1)) v).curryLeft (x - p.1)
      + (ω (p.1 + p.2 • (x - p.1))).curryLeft v) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_coneIntegrand {x : E} {p : E × ℝ}
    (h : DifferentiableAt ℝ ω (p.1 + p.2 • (x - p.1))) :
    HasFDerivAt (fun x => coneIntegrand ω x p) (coneDeriv ω x p) x := by
  have h2 : HasFDerivAt (fun x : E => p.1 + p.2 • (x - p.1)) (p.2 • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const p.1).const_smul p.2).const_add p.1
  have h3 := (((curryL E F n).hasFDerivAt.comp x (h.hasFDerivAt.comp x h2)).clm_apply
    ((hasFDerivAt_id x).sub_const p.1)).const_smul (p.2 ^ n)
  refine HasFDerivAt.congr_fderiv (f := fun x => coneIntegrand ω x p) h3 ?_
  ext v : 1
  rw [coneDeriv_apply]
  simp [curryL, add_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuousOn_coneDeriv (hD : IsOpen D) (hc : Convex ℝ D) (hBD : B ⊆ D)
    (hω : ContDiffOn ℝ 1 ω D) {x : E} (hx : x ∈ D) :
    ContinuousOn (coneDeriv ω x) (B ×ˢ Icc (0 : ℝ) 1) := by
  have hz : MapsTo (fun p : E × ℝ => p.1 + p.2 • (x - p.1)) (B ×ˢ Icc (0 : ℝ) 1) D :=
    fun p hp => hc.add_smul_sub_mem (hBD hp.1) hx hp.2
  have hzc : ContinuousOn (fun p : E × ℝ => p.1 + p.2 • (x - p.1)) (B ×ˢ Icc (0 : ℝ) 1) := by
    fun_prop
  have h1 := (hω.continuousOn_fderiv_of_isOpen hD le_rfl).comp hzc hz
  have h2 := (curryL E F n).continuous.comp_continuousOn (hω.continuousOn.comp hzc hz)
  have h3 : ContinuousOn (fun p : E × ℝ => ContinuousLinearMap.apply ℝ (E [⋀^Fin n]→L[ℝ] F)
      (x - p.1)) (B ×ˢ Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ (E [⋀^Fin n]→L[ℝ] F)).continuous.comp_continuousOn (by fun_prop)
  exact (continuousOn_snd.pow n).smul
    ((continuousOn_snd.smul ((h3.clm_comp continuousOn_const).clm_comp h1)).add h2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The integrand of `d (K ω) + K (d ω)` is a derivative with respect to `t`. -/
private theorem alternatize_coneDeriv_add (x : E) (p : E × ℝ) :
    ContinuousAlternatingMap.alternatizeUncurryFin (coneDeriv ω x p) +
      coneIntegrand (extDeriv ω) x p = ((n + 1 : ℝ) * p.2 ^ n) • ω (p.1 + p.2 • (x - p.1)) +
        p.2 ^ (n + 1) • fderiv ℝ ω (p.1 + p.2 • (x - p.1)) (x - p.1) := by
  set A := fderiv ℝ ω (p.1 + p.2 • (x - p.1))
  have h1 := ContinuousAlternatingMap.alternatizeUncurryFin_add_curryLeft A (x - p.1)
    ((ContinuousLinearMap.apply ℝ (E [⋀^Fin n]→L[ℝ] F) (x - p.1) ∘L curryL E F n) ∘L A)
    fun v => rfl
  have h2 := ContinuousAlternatingMap.alternatizeUncurryFin_of_curryLeft
    (ω (p.1 + p.2 • (x - p.1))) (curryL E F n (ω (p.1 + p.2 • (x - p.1)))) fun v => rfl
  rw [coneDeriv, coneIntegrand, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_smul,
    ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul, h2, ← h1]
  module

private theorem fderiv_coneForm (hD : IsOpen D)
    (hc : Convex ℝ D) (hBc : IsCompact B) (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hω : ContDiffOn ℝ 1 ω D) {x : E} (hx : x ∈ D) :
    fderiv ℝ (coneForm ρ ω) x =
      ∫ p, coneDeriv ω x p ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have h1 : ContDiffOn ℝ 1 (coneIntegrand ω).uncurry (D ×ˢ (B ×ˢ Icc (0 : ℝ) 1)) :=
    contDiffOn_coneIntegrand (k := 1) hc hBD hω
  have h2 := hasFDerivAt_integral_of_contDiffOn (f := coneIntegrand ω)
    (μ := ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) (hD.mem_nhds hx) (hBc.prod isCompact_Icc)
    (measure_ne_top _ _) subset_rfl h1
  rw [restrict_prod_Icc_eq hB] at h2
  refine h2.fderiv.trans (integral_congr_ae ?_)
  filter_upwards [ae_prod_Icc_mem hB] with p hp
  exact (hasFDerivAt_coneIntegrand ((hω.differentiableOn one_ne_zero).differentiableAt
    (hD.mem_nhds (hc.add_smul_sub_mem (hBD hp.1) hx hp.2)))).fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuousOn_cone_aux {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E × ℝ → G} {A : E × ℝ → E →L[ℝ] G} {s : Set (E × ℝ)} (hg : ContinuousOn g s)
    (hA : ContinuousOn A s) (x : E) : ContinuousOn (fun p : E × ℝ =>
      ((n + 1 : ℝ) * p.2 ^ n) • g p + p.2 ^ (n + 1) • A p (x - p.1)) s := by
  have h1 : ContinuousOn (fun p : E × ℝ => A p (x - p.1)) s := hA.clm_apply (by fun_prop)
  exact (ContinuousOn.smul (by fun_prop) hg).add (ContinuousOn.smul (by fun_prop) h1)

/-- **The homotopy formula** `d (K ω) + K (d ω) = ω` for forms of positive degree and class `C¹` on
a convex open set that contains a compact carrier `B` of the probability measure `ρ`. -/
theorem extDeriv_coneForm_add_coneForm_extDeriv [CompleteSpace F] (hD : IsOpen D)
    (hc : Convex ℝ D) (hBc : IsCompact B) (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hω : ContDiffOn ℝ 1 ω D) {x : E} (hx : x ∈ D) :
    extDeriv (coneForm ρ ω) x + coneForm ρ (extDeriv ω) x = ω x := by
  have hz : MapsTo (fun p : E × ℝ => p.1 + p.2 • (x - p.1)) (B ×ˢ Icc (0 : ℝ) 1) D :=
    fun p hp => hc.add_smul_sub_mem (hBD hp.1) hx hp.2
  have hzc : ContinuousOn (fun p : E × ℝ => p.1 + p.2 • (x - p.1)) (B ×ˢ Icc (0 : ℝ) 1) := by
    fun_prop
  have h2 := integrable_prod_Icc_of_continuousOn hBc hB (continuousOn_coneDeriv hD hc hBD hω hx)
  have h3 := continuousOn_cone_aux (n := n) (hω.continuousOn.comp hzc hz)
    ((hω.continuousOn_fderiv_of_isOpen hD le_rfl).comp hzc hz) x
  have h4 := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).integrable_comp h2
  have h5 : Integrable (coneIntegrand (extDeriv ω) x)
      (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    refine ((integrable_prod_Icc_of_continuousOn hBc hB h3).sub h4).congr (Eventually.of_forall
      fun p => ?_)
    exact sub_eq_of_eq_add' (alternatize_coneDeriv_add x p).symm
  have h6 : extDeriv (coneForm ρ ω) x = ∫ p, ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F
      (coneDeriv ω x p) ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [ContinuousLinearMap.integral_comp_comm _ h2, ← fderiv_coneForm hD hc hBc hBD hB hω hx]
    rfl
  have h7 : extDeriv (coneForm ρ ω) x + coneForm ρ (extDeriv ω) x =
      ∫ p, (((n + 1 : ℝ) * p.2 ^ n) • ω (p.1 + p.2 • (x - p.1)) +
        p.2 ^ (n + 1) • fderiv ℝ ω (p.1 + p.2 • (x - p.1)) (x - p.1))
          ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [h6, coneForm, coneFormOn, ← integral_add h4 h5]
    exact integral_congr_ae (Eventually.of_forall fun p => alternatize_coneDeriv_add x p)
  rw [h7, integral_deriv_cone hBc hB (f := fun y t => t ^ (n + 1) • ω (y + t • (x - y)))
    (f' := fun y t => ((n + 1 : ℝ) * t ^ n) • ω (y + t • (x - y)) +
      t ^ (n + 1) • fderiv ℝ ω (y + t • (x - y)) (x - y)) (fun y hy t ht => ?_) h3]
  · simp
  · have h6 : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have h7 := (hasDerivAt_pow (n + 1) t).smul
      (((hω.differentiableOn one_ne_zero).differentiableAt
        (hD.mem_nhds (hz (x := (y, t)) ⟨hy, ht⟩))).hasFDerivAt.comp_hasDerivAt t h6)
    refine h7.congr_deriv ?_
    simp [add_comm]

/-- **The homotopy formula in degree zero**: `K (d f) = f - ∫ f dρ`. -/
theorem coneForm_extDeriv_zero [CompleteSpace F] {f : E → E [⋀^Fin 0]→L[ℝ] F} (hD : IsOpen D)
    (hc : Convex ℝ D) (hBc : IsCompact B) (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hf : ContDiffOn ℝ 1 f D) {x : E} (hx : x ∈ D) :
    coneForm ρ (extDeriv f) x = f x - ∫ y, f y ∂ρ := by
  have hz : MapsTo (fun p : E × ℝ => p.1 + p.2 • (x - p.1)) (B ×ˢ Icc (0 : ℝ) 1) D :=
    fun p hp => hc.add_smul_sub_mem (hBD hp.1) hx hp.2
  have hzc : ContinuousOn (fun p : E × ℝ => p.1 + p.2 • (x - p.1)) (B ×ˢ Icc (0 : ℝ) 1) := by
    fun_prop
  have h1 : coneForm ρ (extDeriv f) x = ∫ p, fderiv ℝ f (p.1 + p.2 • (x - p.1)) (x - p.1)
      ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    integral_congr_ae (Eventually.of_forall fun p => by
      dsimp only [coneIntegrand]
      rw [pow_zero, one_smul, extDeriv,
        ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_zero])
  have h3 : ContinuousOn (fun p : E × ℝ => fderiv ℝ f (p.1 + p.2 • (x - p.1)) (x - p.1))
      (B ×ˢ Icc (0 : ℝ) 1) :=
    ((hf.continuousOn_fderiv_of_isOpen hD le_rfl).comp hzc hz).clm_apply (by fun_prop)
  have h4 : Integrable f ρ := by
    have h5 := (hf.continuousOn.mono hBD).integrableOn_compact (μ := ρ) hBc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hB] at h5
  rw [h1, integral_deriv_cone hBc hB (f := fun y t => f (y + t • (x - y)))
    (f' := fun y t => fderiv ℝ f (y + t • (x - y)) (x - y)) (fun y hy t ht => ?_) h3]
  · simp [integral_sub (integrable_const _) h4]
  · have h6 : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    exact ((hf.differentiableOn one_ne_zero).differentiableAt
      (hD.mem_nhds (hz (x := (y, t)) ⟨hy, ht⟩))).hasFDerivAt.comp_hasDerivAt t h6

/-! ### Example -/

/-- For the cone over the origin and a constant form `ω₀` of degree two the primitive is
`(K ω₀)(x) (v) = ω₀ (x, v) / 2`; for `ω₀ = dx₁ ∧ dx₂` it is `(x₁ dx₂ - x₂ dx₁) / 2`. -/
example (ω₀ : E [⋀^Fin 2]→L[ℝ] ℝ) (x v : E) :
    coneForm (Measure.dirac 0) (fun _ => ω₀) x ![v] = ω₀ ![x, v] / 2 ∧
      extDeriv (coneForm (Measure.dirac 0) fun _ => ω₀) x = ω₀ := by
  have h1 : Integrable (fun y : E => y) (Measure.dirac 0) := integrable_dirac (by simp)
  constructor
  · rw [coneForm_const h1, integral_dirac, sub_zero, _root_.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    norm_num
    ring
  · have h2 : extDeriv (fun _ : E => ω₀) = fun _ => 0 := by
      ext1 x
      rw [extDeriv, fderiv_fun_const]
      exact _root_.map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
    simpa [h2] using extDeriv_coneForm_add_coneForm_extDeriv (ρ := Measure.dirac (0 : E))
      isOpen_univ convex_univ isCompact_singleton (subset_univ {0}) (by simp [ae_dirac_eq])
      (contDiffOn_const (c := ω₀)) (mem_univ x)
