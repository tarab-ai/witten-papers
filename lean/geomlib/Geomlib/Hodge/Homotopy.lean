/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRham
import Geomlib.Manifold.FibreIntegral

/-!
# Homotopy invariance of de Rham cohomology

Let `Φ : ℝ × M → N` be smooth near `[0, 1] × U`, and `Φ_t x = Φ (t, x)`. The homotopy operator
`P ω = homotopyOperator I J Φ ω` maps forms on `N` to forms on `M` whose degree is smaller by one:
`(P ω)(x)` is the integral over `t ∈ [0, 1]` of `Φ_t^* (ι_X ω)` at `x`, where `X = ∂Φ/∂t`.

## Main statements

* `mextDeriv_homotopyOperator_add`: **the homotopy formula** `d (P ω) + P (dω) = Φ₁^* ω - Φ₀^* ω`;
  `homotopyOperator_mextDeriv_zero`: in degree 0, `P (df) = f ∘ Φ₁ - f ∘ Φ₀`.
* `SmoothHomotopicOn I J f g U V`: the maps `f` and `g` from the open set `U ⊆ M` to `V ⊆ N` are
  smoothly homotopic. This is an equivalence relation, compatible with composition.
* `DeRhamCohomologyOn.map_eq_of_smoothHomotopicOn`: **smoothly homotopic maps induce the same map on
  de Rham cohomology.**
* `DeRhamCohomologyOn.equivOfSmoothHomotopicOn`: **a smooth homotopy equivalence induces an
  isomorphism.**
* `DeRhamCohomologyOn.subsingleton_of_contraction`: a smoothly contractible open set has no
  cohomology in positive degrees; for example a star-shaped open set in a vector space.
* `DeRhamCohomology.vectorSpaceProdEquiv`: the cohomology of `V × M` is that of `M`, for a vector
  space `V`.
-/

open Set Filter MeasureTheory
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {Φ : ℝ × M → N} {U : Set M} {V : Set N} {W : Set (ℝ × M)} {x : M}

/-! ### The homotopy operator -/

section operator

variable (I J) in
/-- The integrand of the homotopy operator: `Φ^* ω`, contracted with `∂/∂t` and restricted to the
slice `{t} × M`. By `homotopyIntegrand_apply` this is `Φ_t^* (ι_X ω)` with `X = ∂Φ/∂t`. -/
noncomputable def homotopyIntegrand (Φ : ℝ × M → N)
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F) (t : ℝ) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  fibreCLM E F n (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ ω (t, x))

variable (I J) in
/-- **The homotopy operator** of a map `Φ : ℝ × M → N`: the integral over `t ∈ [0, 1]` of `Φ^* ω`,
contracted with `∂/∂t` and restricted to the slice `{t} × M`. -/
noncomputable def homotopyOperator (Φ : ℝ × M → N)
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  mfibreIntegral I (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ ω) x

theorem homotopyOperator_eq_integral (Φ : ℝ × M → N)
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F) (x : M) :
    homotopyOperator I J Φ ω x =
      (∫ t in Icc (0 : ℝ) 1, homotopyIntegrand I J Φ ω t x : E [⋀^Fin n]→L[ℝ] F) := rfl

@[simp]
theorem homotopyOperator_zero (Φ : ℝ × M → N) (x : M) :
    homotopyOperator I J Φ (fun x => (0 : TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F)) x = 0 :=
  (integral_congr_ae (.of_forall fun _ => map_zero (fibreCLM E F n))).trans (integral_zero _ _)

/-- **The integrand is `Φ_t^* (ι_X ω)`** with `X = ∂Φ/∂t`: the first vector is the velocity of the
curve `s ↦ Φ (s, x)`, the others are mapped by the derivative of `Φ_t`. -/
theorem homotopyIntegrand_apply {t : ℝ} (hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) J Φ (t, x))
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F) (v : Fin n → TangentSpace I x) :
    homotopyIntegrand I J Φ ω t x v =
      ω (Φ (t, x)) (Matrix.vecCons (mfderiv 𝓘(ℝ, ℝ) J (fun s => Φ (s, x)) t (1 : ℝ))
        fun i => mfderiv I J (fun y => Φ (t, y)) x (v i)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun s : ℝ => (s, x)) t :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h2 : MDifferentiableAt I (𝓘(ℝ, ℝ).prod I) (fun y : M => (t, y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h3 := mfderiv_comp (g := Φ) t hΦ h1
  have h4 := mfderiv_comp (g := Φ) x hΦ h2
  rw [mfderiv_prod_left] at h3
  rw [mfderiv_prod_right] at h4
  refine congrArg (ω (Φ (t, x))) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (congrArg (fun L : ℝ →L[ℝ] E' => L 1) h3).symm
  · exact (congrArg (fun L : E →L[ℝ] E' => L (v i)) h4).symm

variable {ω : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F}
  {k l : WithTop ℕ∞}

/-- The domain of a homotopy can be made smaller, such that all its values are in the open
set `V`. -/
private theorem exists_isOpen_mapsTo (hW : IsOpen W) (hUW : Icc (0 : ℝ) 1 ×ˢ U ⊆ W)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J l Φ W) (hV : IsOpen V)
    (hUV : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ U) V) :
    ∃ W' ⊆ W, IsOpen W' ∧ Icc (0 : ℝ) 1 ×ˢ U ⊆ W' ∧ MapsTo Φ W' V :=
  ⟨W ∩ Φ ⁻¹' V, inter_subset_left, hΦ.continuousOn.isOpen_inter_preimage hW hV,
    subset_inter hUW hUV, fun _ h => h.2⟩

/-- The pullback under a slice of the pullback under `Φ` is the pullback under `Φ_t`. -/
private theorem mpullbackForm_slice {m : ℕ} (hW : IsOpen W)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J l Φ W) (hl : l ≠ 0) {t : ℝ} (hx : (t, x) ∈ W)
    (α : ∀ x : N, TangentSpace J x [⋀^Fin m]→L[ℝ] F) :
    mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (t, x))
        (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ α) x = mpullbackForm I J (fun x => Φ (t, x)) α x :=
  (mpullbackForm_comp_apply (g := Φ) (f := fun x => (t, x))
    ((hΦ.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt hl)
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) α).symm

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- The operators `P` and `d`: under the integral `Φ^*` commutes with `d`. -/
private theorem homotopyOperator_mextDeriv {m : ℕ}
    {α : ∀ x : N, TangentSpace J x [⋀^Fin m]→L[ℝ] F} (hW : IsOpen W)
    (hUW : Icc (0 : ℝ) 1 ×ˢ U ⊆ W) (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J l Φ W) (hV : IsOpen V)
    (hUV : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ U) V) (hα : ContMDiffFormOn J 1 α V) (hl : 2 ≤ l)
    (hx : x ∈ U) : homotopyOperator I J Φ (mextDeriv J α) x =
      mfibreIntegral I (mextDeriv (𝓘(ℝ, ℝ).prod I) (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ α)) x :=
  setIntegral_congr_fun (E := E [⋀^Fin m]→L[ℝ] F) measurableSet_Icc fun t ht => congrArg
    (fibreCLM E F m)
    (mextDeriv_mpullbackForm (hα.mdifferentiableFormAt hV one_ne_zero (hUV (x := (t, x)) ⟨ht, hx⟩))
      ((hΦ.contMDiffAt (hW.mem_nhds (hUW (a := (t, x)) ⟨ht, hx⟩))).of_le hl)).symm

variable (hW : IsOpen W) (hU : IsOpen U) (hUW : Icc (0 : ℝ) 1 ×ˢ U ⊆ W)
  (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J l Φ W) (hV : IsOpen V)
  (hUV : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ U) V)
include hW hU hUW hΦ hV hUV

/-- The homotopy operator maps smooth forms on `V` to smooth forms on `U`. -/
theorem ContMDiffFormOn.homotopyOperator (hω : ContMDiffFormOn J k ω V) (hkl : k + 1 ≤ l)
    (hl : l ≤ ∞) : ContMDiffFormOn I k (homotopyOperator I J Φ ω) U := by
  obtain ⟨W', hW', h1, h2, h3⟩ := exists_isOpen_mapsTo hW hUW hΦ hV hUV
  exact (hω.mpullbackForm hV h1 (hΦ.mono hW') hkl hl h3).mfibreIntegral hU h2
    ((le_self_add.trans hkl).trans hl)

/-- **The homotopy formula** `d (P ω) + P (dω) = Φ₁^* ω - Φ₀^* ω` at the points of `U`, for a form
`ω` of positive degree and of class `C¹` on `V`. -/
theorem mextDeriv_homotopyOperator_add [CompleteSpace F] (hω : ContMDiffFormOn J 1 ω V)
    (hl : 2 ≤ l) (hl' : l ≤ ∞) (hx : x ∈ U) :
    mextDeriv I (homotopyOperator I J Φ ω) x + homotopyOperator I J Φ (mextDeriv J ω) x =
      mpullbackForm I J (fun x => Φ (1, x)) ω x - mpullbackForm I J (fun x => Φ (0, x)) ω x := by
  obtain ⟨W', hW', h1, h2, h3⟩ := exists_isOpen_mapsTo hW hUW hΦ hV hUV
  have h4 : l ≠ 0 := (zero_lt_two.trans_le hl).ne'
  rw [homotopyOperator_mextDeriv hW hUW hΦ hV hUV hω hl hx,
    ← mpullbackForm_slice hW hΦ h4 (hUW ⟨right_mem_Icc.2 zero_le_one, hx⟩),
    ← mpullbackForm_slice hW hΦ h4 (hUW ⟨left_mem_Icc.2 zero_le_one, hx⟩)]
  exact mextDeriv_mfibreIntegral_add (hω.mpullbackForm hV h1 (hΦ.mono hW')
    (one_add_one_eq_two.trans_le hl) hl' h3) h1 hU h2 hx

omit hU in
/-- **The homotopy formula in degree 0**: `P (df) = f ∘ Φ₁ - f ∘ Φ₀`. -/
theorem homotopyOperator_mextDeriv_zero [CompleteSpace F]
    {f : ∀ x : N, TangentSpace J x [⋀^Fin 0]→L[ℝ] F} (hf : ContMDiffFormOn J 1 f V)
    (hl : 2 ≤ l) (hl' : l ≤ ∞) (hx : x ∈ U) :
    homotopyOperator I J Φ (mextDeriv J f) x =
      mpullbackForm I J (fun x => Φ (1, x)) f x - mpullbackForm I J (fun x => Φ (0, x)) f x := by
  obtain ⟨W', hW', h1, h2, h3⟩ := exists_isOpen_mapsTo hW hUW hΦ hV hUV
  have h4 : l ≠ 0 := (zero_lt_two.trans_le hl).ne'
  rw [homotopyOperator_mextDeriv hW hUW hΦ hV hUV hf hl hx,
    ← mpullbackForm_slice hW hΦ h4 (hUW ⟨right_mem_Icc.2 zero_le_one, hx⟩),
    ← mpullbackForm_slice hW hΦ h4 (hUW ⟨left_mem_Icc.2 zero_le_one, hx⟩)]
  exact mfibreIntegral_mextDeriv_zero (hf.mpullbackForm hV h1 (hΦ.mono hW')
    (one_add_one_eq_two.trans_le hl) hl' h3) h1 h2 hx

end operator

/-! ### Smooth homotopies -/

section homotopic

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P] {f g : M → N} {S : Set P}

variable (I J) in
/-- **Smoothly homotopic maps.** The maps `f` and `g` from `U ⊆ M` to `V ⊆ N` are smoothly homotopic
if there is a map `Φ : ℝ × M → N`, smooth on an open set that contains `[0, 1] × U`, which maps
`[0, 1] × U` to `V` and is equal to `f` for `t = 0` and to `g` for `t = 1` on `U`. -/
def SmoothHomotopicOn (f g : M → N) (U : Set M) (V : Set N) : Prop :=
  ∃ (Φ : ℝ × M → N) (W : Set (ℝ × M)), IsOpen W ∧ Icc (0 : ℝ) 1 ×ˢ U ⊆ W ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ Φ W ∧ MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ U) V ∧
      (∀ x ∈ U, Φ (0, x) = f x) ∧ ∀ x ∈ U, Φ (1, x) = g x

namespace SmoothHomotopicOn

/-- A homotopy that is smooth on `ℝ × U`. -/
theorem of_contMDiffOn (hU : IsOpen U) (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ Φ (univ ×ˢ U))
    (hUV : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ U) V) :
    SmoothHomotopicOn I J (fun x => Φ (0, x)) (fun x => Φ (1, x)) U V :=
  ⟨Φ, _, isOpen_univ.prod hU, prod_mono_left (subset_univ _), hΦ, hUV, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- A homotopy that is smooth on `ℝ × M`. -/
theorem of_contMDiff (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ Φ) :
    SmoothHomotopicOn I J (fun x => Φ (0, x)) (fun x => Φ (1, x)) univ univ :=
  of_contMDiffOn isOpen_univ hΦ.contMDiffOn (mapsTo_univ _ _)

theorem congr (h : SmoothHomotopicOn I J f g U V) {f' g' : M → N} (hf : EqOn f f' U)
    (hg : EqOn g g' U) : SmoothHomotopicOn I J f' g' U V :=
  let ⟨Φ, W, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨Φ, W, h1, h2, h3, h4, fun x hx => (h5 x hx).trans (hf hx), fun x hx => (h6 x hx).trans (hg hx)⟩

theorem mapsTo_left (h : SmoothHomotopicOn I J f g U V) : MapsTo f U V := by
  obtain ⟨Φ, W, -, -, -, h4, h5, -⟩ := h
  exact fun x hx => h5 x hx ▸ h4 (x := (0, x)) ⟨left_mem_Icc.2 zero_le_one, hx⟩

theorem mapsTo_right (h : SmoothHomotopicOn I J f g U V) : MapsTo g U V := by
  obtain ⟨Φ, W, -, -, -, h4, -, h6⟩ := h
  exact fun x hx => h6 x hx ▸ h4 (x := (1, x)) ⟨right_mem_Icc.2 zero_le_one, hx⟩

/-- Each map `Φ_t` of a homotopy is smooth on `U`. -/
private theorem contMDiffOn_slice (h1 : Icc (0 : ℝ) 1 ×ˢ U ⊆ W)
    (h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ Φ W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn I J ∞ (fun x => Φ (t, x)) U :=
  h2.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hx => h1 ⟨ht, hx⟩

theorem contMDiffOn_left (h : SmoothHomotopicOn I J f g U V) : ContMDiffOn I J ∞ f U := by
  obtain ⟨Φ, W, -, h2, h3, -, h5, -⟩ := h
  exact (contMDiffOn_slice h2 h3 (left_mem_Icc.2 zero_le_one)).congr fun x hx => (h5 x hx).symm

theorem contMDiffOn_right (h : SmoothHomotopicOn I J f g U V) : ContMDiffOn I J ∞ g U := by
  obtain ⟨Φ, W, -, h2, h3, -, -, h6⟩ := h
  exact (contMDiffOn_slice h2 h3 (right_mem_Icc.2 zero_le_one)).congr fun x hx => (h6 x hx).symm

theorem refl (hU : IsOpen U) (hf : ContMDiffOn I J ∞ f U) (hUV : MapsTo f U V) :
    SmoothHomotopicOn I J f f U V :=
  of_contMDiffOn (Φ := fun p => f p.2) hU (hf.comp contMDiffOn_snd fun _ hp => hp.2)
    fun _ hp => hUV hp.2

theorem symm (h : SmoothHomotopicOn I J f g U V) : SmoothHomotopicOn I J g f U V := by
  obtain ⟨Φ, W, h1, h2, h3, h4, h5, h6⟩ := h
  have h7 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun p : ℝ × M => (1 - p.1, p.2) :=
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h8 : MapsTo (fun p : ℝ × M => (1 - p.1, p.2)) (Icc (0 : ℝ) 1 ×ˢ U) (Icc (0 : ℝ) 1 ×ˢ U) :=
    fun p hp => ⟨⟨sub_nonneg.2 hp.1.2, sub_le_self 1 hp.1.1⟩, hp.2⟩
  refine ⟨fun p => Φ (1 - p.1, p.2), _, h1.preimage h7.continuous, fun p hp => h2 (h8 hp),
    h3.comp h7.contMDiffOn fun _ hp => hp, fun p hp => h4 (h8 hp), fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [sub_zero, h6 x hx]
  · dsimp only
    rw [sub_self, h5 x hx]

/-- Two homotopies one after the other. They are made constant in `t` near the time at which they
are joined. -/
theorem trans (hU : IsOpen U) (h : SmoothHomotopicOn I J f g U V) {f' : M → N}
    (h' : SmoothHomotopicOn I J g f' U V) : SmoothHomotopicOn I J f f' U V := by
  obtain ⟨Φ₁, W₁, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨Φ₂, W₂, h1', h2', h3', h4', h5', h6'⟩ := h'
  let a (t : ℝ) : ℝ := Real.smoothTransition (3 * t)
  let b (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 2)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hq {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
      ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun p : ℝ × M => (c p.1, p.2) :=
    (hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  let Ψ (p : ℝ × M) : N := if p.1 < 1 / 2 then Φ₁ (a p.1, p.2) else Φ₂ (b p.1, p.2)
  have hΨ (p : ℝ × M) (hp : p.1 < 1 / 2) : Ψ p = Φ₁ (a p.1, p.2) := ite_eq_left hp
  have hΨ' (p : ℝ × M) (hp : ¬p.1 < 1 / 2) : Ψ p = Φ₂ (b p.1, p.2) := ite_eq_right hp
  let S₁ : Set (ℝ × M) := (Iio (1 / 2 : ℝ) ×ˢ U) ∩ (fun p : ℝ × M => (a p.1, p.2)) ⁻¹' W₁
  let S₂ : Set (ℝ × M) := (Ioi (1 / 3 : ℝ) ×ˢ U) ∩ (fun p : ℝ × M => (b p.1, p.2)) ⁻¹' W₂
  have hS₁ : IsOpen S₁ := (isOpen_Iio.prod hU).inter (h1.preimage (hq ha).continuous)
  have hS₂ : IsOpen S₂ := (isOpen_Ioi.prod hU).inter (h1'.preimage (hq hb).continuous)
  have hΨ₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ Ψ S₁ :=
    (h3.comp (hq ha).contMDiffOn (inter_subset_right : S₁ ⊆ _)).congr fun p hp => hΨ p hp.1.1
  have hΨ₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ Ψ S₂ := by
    refine (h3'.comp (hq hb).contMDiffOn (inter_subset_right : S₂ ⊆ _)).congr fun p hp => ?_
    by_cases hp1 : p.1 < 1 / 2
    · have ha1 : a p.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hp.1.1])
      have hb0 : b p.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      change Ψ p = Φ₂ (b p.1, p.2)
      rw [hb0, h5' _ hp.1.2, ← h6 _ hp.1.2, ← ha1]
      exact hΨ p hp1
    · exact hΨ' p hp1
  have hI (c : ℝ) : Real.smoothTransition c ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg c, Real.smoothTransition.le_one c⟩
  refine ⟨Ψ, S₁ ∪ S₂, hS₁.union hS₂, fun p hp => ?_, hΨ₁.union_of_isOpen hΨ₂ hS₁ hS₂,
    fun p hp => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hp1 : p.1 < 1 / 2
    · exact .inl ⟨⟨hp1, hp.2⟩, h2 ⟨hI _, hp.2⟩⟩
    · exact .inr ⟨⟨mem_Ioi.2 (by linarith), hp.2⟩, h2' ⟨hI _, hp.2⟩⟩
  · by_cases hp1 : p.1 < 1 / 2
    · rw [hΨ p hp1]
      exact h4 (x := (a p.1, p.2)) ⟨hI _, hp.2⟩
    · rw [hΨ' p hp1]
      exact h4' (x := (b p.1, p.2)) ⟨hI _, hp.2⟩
  · have ha0 : a 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
    rw [hΨ (0, x) (by norm_num), ← h5 x hx, ha0]
  · have hb1 : b 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [hΨ' (1, x) (by norm_num), ← h6' x hx, hb1]

/-- Homotopies can be composed with a map on the left. -/
theorem comp_left (h : SmoothHomotopicOn I J f g U V) (hV : IsOpen V) {k : N → P}
    (hk : ContMDiffOn J K ∞ k V) (hkV : MapsTo k V S) :
    SmoothHomotopicOn I K (k ∘ f) (k ∘ g) U S := by
  obtain ⟨Φ, W, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨k ∘ Φ, W ∩ Φ ⁻¹' V, h3.continuousOn.isOpen_inter_preimage h1 hV, subset_inter h2 h4,
    hk.comp (h3.mono inter_subset_left) fun _ hp => hp.2, hkV.comp h4,
    fun x hx => congrArg k (h5 x hx), fun x hx => congrArg k (h6 x hx)⟩

/-- Homotopies can be composed with a map on the right. -/
theorem comp_right (h : SmoothHomotopicOn I J f g U V) (hS : IsOpen S) {k : P → M}
    (hk : ContMDiffOn K I ∞ k S) (hkS : MapsTo k S U) :
    SmoothHomotopicOn K J (f ∘ k) (g ∘ k) S V := by
  obtain ⟨Φ, W, h1, h2, h3, h4, h5, h6⟩ := h
  have h7 : ContMDiffOn (𝓘(ℝ, ℝ).prod K) (𝓘(ℝ, ℝ).prod I) ∞ (fun p : ℝ × P => (p.1, k p.2))
      (univ ×ˢ S) := contMDiffOn_fst.prodMk (hk.comp contMDiffOn_snd fun _ hp => hp.2)
  have h8 : MapsTo (fun p : ℝ × P => (p.1, k p.2)) (Icc (0 : ℝ) 1 ×ˢ S) (Icc (0 : ℝ) 1 ×ˢ U) :=
    fun p hp => ⟨hp.1, hkS hp.2⟩
  exact ⟨fun p => Φ (p.1, k p.2), _,
    h7.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hS) h1,
    fun p hp => ⟨⟨trivial, hp.2⟩, h2 (h8 hp)⟩, h3.comp (h7.mono inter_subset_left) fun _ hp => hp.2,
    h4.comp h8, fun x hx => h5 _ (hkS hx), fun x hx => h6 _ (hkS hx)⟩

end SmoothHomotopicOn

end homotopic

/-! ### Homotopy invariance -/

section invariance

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F] {hU : IsOpen U} {hV : IsOpen V} {f g : M → N}

namespace DeRhamCohomologyOn

/-- **Homotopy invariance**: smoothly homotopic maps induce the same map on de Rham cohomology. -/
theorem map_eq_of_smoothHomotopicOn (h : SmoothHomotopicOn I J f g U V)
    (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) (hg : ContMDiffOn I J ∞ g U)
    (hgUV : MapsTo g U V) (c : DeRhamCohomologyOn J F n 𝕜 hV) :
    map (hU := hU) hf hfUV c = map hg hgUV c := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  obtain ⟨Φ, W, h1, h2, h3, h4, h5, h6⟩ := h
  have h12 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : M) (hx : x ∈ U) :
      mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ (mextDeriv J ω.1) (t, x) = 0 := by
    rw [mpullbackForm, ω.2.2 _ (h4 (x := (t, x)) ⟨ht, hx⟩)]
    rfl
  have h7 (x : M) (hx : x ∈ U) : homotopyOperator I J Φ (mextDeriv J ω.1) x = 0 :=
    (setIntegral_congr_fun (E := E [⋀^Fin n]→L[ℝ] F) measurableSet_Icc fun t ht =>
      (congrArg (fibreCLM E F n) (h12 t ht x hx)).trans (map_zero _)).trans (integral_zero _ _)
  have h8 (x : M) (hx : x ∈ U) : mpullbackForm I J (fun x => Φ (0, x)) ω.1 x =
      mpullbackForm I J f ω.1 x := mpullbackForm_congr (eventually_of_mem (hU.mem_nhds hx) h5) _
  have h9 (x : M) (hx : x ∈ U) : mpullbackForm I J (fun x => Φ (1, x)) ω.1 x =
      mpullbackForm I J g ω.1 x := mpullbackForm_congr (eventually_of_mem (hU.mem_nhds hx) h6) _
  have h10 : ContMDiffFormOn J 1 ω.1 V := ω.2.1.of_le (by simp)
  rw [map_mk, map_mk, eq_comm]
  cases n with
  | zero =>
    refine mk_eq_mk_of_eqOn fun x hx => sub_eq_zero.1 ?_
    have h11 := homotopyOperator_mextDeriv_zero h1 h2 h3 hV h4 h10 (by norm_cast) le_rfl hx
    rw [h7 x hx, h8 x hx, h9 x hx] at h11
    exact h11.symm
  | succ n =>
    refine mk_eq_mk_iff.2 ⟨homotopyOperator I J Φ ω.1,
      ω.2.1.homotopyOperator h1 hU h2 h3 hV h4 (by simp) le_rfl, fun x hx => ?_⟩
    have h11 := mextDeriv_homotopyOperator_add h1 hU h2 h3 hV h4 h10 (by norm_cast) le_rfl hx
    rw [h7 x hx, add_zero, h8 x hx, h9 x hx] at h11
    exact h11

variable (F n 𝕜) in
/-- **A smooth homotopy equivalence induces an isomorphism on de Rham cohomology.** The maps `f : U
→ V` and `g : V → U` are inverse to each other up to smooth homotopies. The isomorphism is the
pullback under `f`. -/
noncomputable def equivOfSmoothHomotopicOn (hU : IsOpen U) (hV : IsOpen V) {g : N → M}
    (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) (hg : ContMDiffOn J I ∞ g V)
    (hgVU : MapsTo g V U) (h1 : SmoothHomotopicOn I I (g ∘ f) id U U)
    (h2 : SmoothHomotopicOn J J (f ∘ g) id V V) :
    DeRhamCohomologyOn J F n 𝕜 hV ≃ₗ[𝕜] DeRhamCohomologyOn I F n 𝕜 hU :=
  .ofLinearMap (map hf hfUV) (map hg hgVU)
    (LinearMap.ext fun c => (map_comp hg hgVU hf hfUV c).symm.trans
      ((map_eq_of_smoothHomotopicOn h1 _ _ contMDiffOn_id (mapsTo_id U) c).trans (map_id c)))
    (LinearMap.ext fun c => (map_comp hf hfUV hg hgVU c).symm.trans
      ((map_eq_of_smoothHomotopicOn h2 _ _ contMDiffOn_id (mapsTo_id V) c).trans (map_id c)))

theorem equivOfSmoothHomotopicOn_apply {g : N → M}
    (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) (hg : ContMDiffOn J I ∞ g V)
    (hgVU : MapsTo g V U) (h1 : SmoothHomotopicOn I I (g ∘ f) id U U)
    (h2 : SmoothHomotopicOn J J (f ∘ g) id V V) (c : DeRhamCohomologyOn J F n 𝕜 hV) :
    equivOfSmoothHomotopicOn F n 𝕜 hU hV hf hfUV hg hgVU h1 h2 c = map hf hfUV c := rfl

end DeRhamCohomologyOn

end invariance

/-! ### Contractible sets and vector spaces -/

section contraction

variable [IsManifold I ∞ M] [BoundarylessManifold I M] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F] {x₀ : M}

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A set that is smoothly contractible to a point is connected. So `H⁰` is given by
`DeRhamCohomologyOn.zeroEquivOfIsPreconnected`. -/
theorem SmoothHomotopicOn.isPreconnected (h : SmoothHomotopicOn I I id (fun _ => x₀) U U) :
    IsPreconnected U := by
  obtain ⟨Φ, W, -, h2, h3, h4, h5, h6⟩ := h
  refine isPreconnected_of_forall x₀ fun x hx => ⟨(fun t => Φ (t, x)) '' Icc 0 1, ?_, ?_, ?_, ?_⟩
  · exact image_subset_iff.2 fun t ht => h4 (x := (t, x)) ⟨ht, hx⟩
  · exact ⟨1, right_mem_Icc.2 zero_le_one, h6 x hx⟩
  · exact ⟨0, left_mem_Icc.2 zero_le_one, h5 x hx⟩
  · exact isPreconnected_Icc.image _ (h3.continuousOn.comp (by fun_prop) fun t ht => h2 ⟨ht, hx⟩)

/-- **A smoothly contractible open set has no cohomology in positive degrees.** -/
theorem DeRhamCohomologyOn.subsingleton_of_contraction [CompleteSpace F]
    (h : SmoothHomotopicOn I I id (fun _ => x₀) U U) (hU : IsOpen U) :
    Subsingleton (DeRhamCohomologyOn I F (n + 1) 𝕜 hU) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have h1 := map_eq_of_smoothHomotopicOn h contMDiffOn_id (mapsTo_id U) h.contMDiffOn_right
    h.mapsTo_right (hU := hU) c
  refine (map_id c).symm.trans (h1.trans ?_)
  obtain ⟨ω, rfl⟩ := mk_surjective c
  refine mk_eq_zero_iff.2 (mem_exactForms_of_eqOn_zero fun x _ => ?_)
  ext v
  refine (ω.1 x₀).toAlternatingMap.map_coord_zero (0 : Fin (n + 1)) ?_
  exact congrArg (fun L : E →L[ℝ] E => L (v 0))
    (mfderiv_const (I := I) (I' := I) (c := x₀) (x := x))

/-- A star-shaped open set of a vector space is smoothly contractible. -/
theorem SmoothHomotopicOn.of_starConvex {D : Set E} {y₀ : E} (hD : IsOpen D)
    (hs : StarConvex ℝ y₀ D) :
    SmoothHomotopicOn 𝓘(ℝ, E) 𝓘(ℝ, E) id (fun _ => y₀) D D := by
  let Φ (p : ℝ × E) : E := p.2 + p.1 • (y₀ - p.2)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Φ :=
    contMDiff_snd.add (contMDiff_fst.smul (contMDiff_const.sub contMDiff_snd))
  have h1 : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ D) D := fun p hp => by
    have h2 := hs hp.2 hp.1.1 (sub_nonneg.2 hp.1.2) (add_sub_cancel p.1 1)
    have h3 : Φ p = p.1 • y₀ + (1 - p.1) • p.2 := by simp only [Φ]; module
    rwa [h3]
  exact (of_contMDiffOn hD hΦ.contMDiffOn h1).congr (fun x _ => by simp [Φ]) fun x _ => by simp [Φ]

/-- **Poincaré's lemma for star-shaped open sets** of a vector space. -/
theorem DeRhamCohomologyOn.subsingleton_of_starConvex [CompleteSpace F] {D : Set E} {y₀ : E}
    (hD : IsOpen D) (hs : StarConvex ℝ y₀ D) :
    Subsingleton (DeRhamCohomologyOn 𝓘(ℝ, E) F (n + 1) 𝕜 hD) :=
  subsingleton_of_contraction (.of_starConvex hD hs) hD

end contraction

section product

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [CompleteSpace F]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (I M F n) in
/-- **The cohomology of `V × M` is the cohomology of `M`**, for a vector space `V`. The isomorphism
is the pullback under the projection. -/
noncomputable def DeRhamCohomology.vectorSpaceProdEquiv (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] :
    DeRhamCohomology I M F n 𝕜 ≃ₗ[𝕜] DeRhamCohomology (𝓘(ℝ, V).prod I) (V × M) F n 𝕜 :=
  DeRhamCohomologyOn.equivOfSmoothHomotopicOn F n 𝕜 (f := Prod.snd) (g := fun x => (0, x))
    isOpen_univ isOpen_univ contMDiffOn_snd (mapsTo_univ _ _)
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn (mapsTo_univ _ _)
    ((SmoothHomotopicOn.of_contMDiff (Φ := fun p : ℝ × V × M => (p.1 • p.2.1, p.2.2))
      ((contMDiff_fst.smul (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd))).congr (fun _ _ => Prod.ext (zero_smul ℝ _) rfl)
          fun _ _ => Prod.ext (one_smul ℝ _) rfl)
    (.refl isOpen_univ contMDiffOn_id (mapsTo_univ _ _))

theorem DeRhamCohomology.vectorSpaceProdEquiv_apply {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : DeRhamCohomology I M F n 𝕜) :
    vectorSpaceProdEquiv I M F n V 𝕜 c = map contMDiff_snd c := rfl

end product
