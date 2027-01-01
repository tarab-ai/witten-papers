/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Cone

/-!
# Homotopies for the smooth forms on an open set

A homotopy `k` for the complex of the smooth forms on an open set `O`, with `d k + k d = 1` in
positive degrees and `k d f = f - π f` for functions, is written as a structure. The forms are
functions on the whole space, of which only the values on `O` matter; they may be required to vanish
on an open set `N`, so that operators such as `f ↦ ∫₀ˢ f` are admitted.

## Main definitions

* `IsFormOn O N f`: the form `f` is smooth on `O` and vanishes on `O ∩ N`.
* `constForm X e`: the constant function `e` as a form of degree 0.
* `FormContraction O N F`: the homotopies for the forms on `O` with values in `F`.
* `FormContraction.empty`: the homotopy on the empty set.
* `FormContraction.cone`: the averaged cone operator of a probability measure with a compact carrier
  in the convex open set `O`; the functional `π` is the mean value.

## Main results

* `extDeriv_sum_zsmul`: the exterior derivative of a sum with integral coefficients.
* `coneForm_add`, `coneForm_congr`: rules for the cone operator.
-/

open Set Finset Filter MeasureTheory
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Smooth forms on `O` which vanish on `N`. -/
structure IsFormOn {q : ℕ} (O N : Set X) (f : X → X [⋀^Fin q]→L[ℝ] F) : Prop where
  smooth : ContDiffOn ℝ ∞ f O
  zero : ∀ x ∈ O, x ∈ N → f x = 0

namespace IsFormOn

variable {q : ℕ} {O O' N : Set X} {f g : X → X [⋀^Fin q]→L[ℝ] F}

theorem congr (hf : IsFormOn O N f) (h : ∀ x ∈ O, g x = f x) : IsFormOn O N g :=
  ⟨hf.smooth.congr h, fun x hx hN => (h x hx).trans (hf.zero x hx hN)⟩

theorem mono (hf : IsFormOn O N f) (h : O' ⊆ O) : IsFormOn O' N f :=
  ⟨hf.smooth.mono h, fun x hx => hf.zero x (h hx)⟩

theorem indicator (hf : IsFormOn O N f) : IsFormOn O N (O.indicator f) :=
  hf.congr fun _ hx => indicator_of_mem hx f

theorem fun_zero : IsFormOn O N (0 : X → X [⋀^Fin q]→L[ℝ] F) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

theorem add (hf : IsFormOn O N f) (hg : IsFormOn O N g) : IsFormOn O N (f + g) :=
  ⟨hf.smooth.add hg.smooth, fun x hx hN => by
    rw [Pi.add_apply, hf.zero x hx hN, hg.zero x hx hN, add_zero]⟩

theorem const_smul (hf : IsFormOn O N f) (c : ℝ) : IsFormOn O N (c • f) :=
  ⟨hf.smooth.const_smul c, fun x hx hN => by rw [Pi.smul_apply, hf.zero x hx hN, smul_zero]⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → X [⋀^Fin q]→L[ℝ] F}
    (hf : ∀ i ∈ s, IsFormOn O N (f i)) : IsFormOn O N fun x => ∑ i ∈ s, f i x :=
  ⟨ContDiffOn.sum fun i hi => (hf i hi).smooth, fun x hx hN =>
    Finset.sum_eq_zero fun i hi => (hf i hi).zero x hx hN⟩

theorem extDeriv (hf : IsFormOn O N f) (hO : IsOpen O) (hN : IsOpen N) :
    IsFormOn O N (_root_.extDeriv f) := by
  refine ⟨(ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X F).contDiff.comp_contDiffOn
    (hf.smooth.fderiv_of_isOpen hO (by simp)), fun x hx hxN => ?_⟩
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hO.mem_nhds hx, hN.mem_nhds hxN] with y hy hyN
    exact hf.zero y hy hyN
  rw [h1.extDeriv_eq, _root_.extDeriv, fderiv_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X F)

theorem differentiableAt (hf : IsFormOn O N f) (hO : IsOpen O) {x : X} (hx : x ∈ O) :
    DifferentiableAt ℝ f x :=
  (hf.smooth.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)

end IsFormOn

theorem extDeriv_congr_of_isOpen {q : ℕ} {O : Set X} (hO : IsOpen O)
    {f g : X → X [⋀^Fin q]→L[ℝ] F} (h : ∀ x ∈ O, f x = g x) {x : X} (hx : x ∈ O) :
    extDeriv f x = extDeriv g x :=
  Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem (hO.mem_nhds hx) h)

theorem extDeriv_sum_zsmul {q : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    {f : ι → X → X [⋀^Fin q]→L[ℝ] F} {x : X} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    extDeriv (fun y => ∑ i ∈ s, c i • f i y) x = ∑ i ∈ s, c i • extDeriv (f i) x := by
  have h1 : HasFDerivAt (fun y => ∑ i ∈ s, c i • f i y) (∑ i ∈ s, c i • fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt.fun_const_smul (c i)
  rw [extDeriv, h1.fderiv]
  refine (map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X F) _ _).trans ?_
  exact sum_congr rfl fun i _ =>
    map_zsmul (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X F) _ _

variable (X) in
/-- The constant function `e` as a form of degree 0. -/
noncomputable def constForm (e : F) (_ : X) : X [⋀^Fin 0]→L[ℝ] F :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ X (Fin 0) e

theorem constForm_add (e e' : F) (x : X) :
    constForm X (e + e') x = constForm X e x + constForm X e' x := rfl

theorem constForm_smul (c : ℝ) (e : F) (x : X) : constForm X (c • e) x = c • constForm X e x := rfl

@[simp]
theorem constForm_zero (x : X) : constForm X (0 : F) x = 0 := rfl

theorem extDeriv_constForm (e : F) (x : X) : extDeriv (constForm X e) x = 0 := by
  have h : fderiv ℝ (constForm X e) x = 0 :=
    (hasFDerivAt_const (ContinuousAlternatingMap.constOfIsEmpty ℝ X (Fin 0) e) x).fderiv
  rw [extDeriv, h]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X F)

/-- **A homotopy for the forms on an open set `O`**: the maps `k q` from forms of degree `q + 1` to
forms of degree `q` and the functional `π` satisfy `d k + k d = 1` in positive degrees and
`k d f = f - π f` in degree 0. All forms are smooth on `O` and vanish on `N`. -/
structure FormContraction (O N : Set X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- the homotopy -/
  k (q : ℕ) (f : X → X [⋀^Fin (q + 1)]→L[ℝ] F) (x : X) : X [⋀^Fin q]→L[ℝ] F
  /-- the functional on functions, for example a mean value -/
  π (f : X → X [⋀^Fin 0]→L[ℝ] F) : F
  isFormOn_k {q f} : IsFormOn O N f → IsFormOn O N (k q f)
  k_congr {q f g} : (∀ x ∈ O, f x = g x) → ∀ x ∈ O, k q f x = k q g x
  k_add {q f g} : IsFormOn O N f → IsFormOn O N g → ∀ x ∈ O, k q (f + g) x = k q f x + k q g x
  k_smul {q f} (c : ℝ) : IsFormOn O N f → ∀ x ∈ O, k q (c • f) x = c • k q f x
  π_congr {f g} : (∀ x ∈ O, f x = g x) → π f = π g
  π_add {f g} : IsFormOn O N f → IsFormOn O N g → π (f + g) = π f + π g
  π_smul {f} (c : ℝ) : IsFormOn O N f → π (c • f) = c • π f
  homotopy {q} {f : X → X [⋀^Fin (q + 1)]→L[ℝ] F} : IsFormOn O N f → ∀ x ∈ O,
    extDeriv (k q f) x + k (q + 1) (extDeriv f) x = f x
  homotopy_zero {f} : IsFormOn O N f → ∀ x ∈ O, k 0 (extDeriv f) x = f x - constForm X (π f) x

namespace FormContraction

variable {O N : Set X} (K : FormContraction O N F) {q : ℕ}

theorem π_zero : K.π 0 = 0 := by
  have h := K.π_smul (f := 0) 0 .fun_zero
  rwa [zero_smul, zero_smul] at h

theorem k_zero {x : X} (hx : x ∈ O) : K.k q 0 x = 0 := by
  have h := K.k_smul (f := 0) (q := q) 0 .fun_zero x hx
  rwa [zero_smul, zero_smul] at h

/-- The same homotopy on a set which is equal to the given one. -/
def copy {O' : Set X} (h : O = O') : FormContraction O' N F := h ▸ K

@[simp]
theorem copy_k {O' : Set X} (h : O = O') : (K.copy h).k = K.k := by
  subst h
  rfl

@[simp]
theorem copy_π {O' : Set X} (h : O = O') : (K.copy h).π = K.π := by
  subst h
  rfl

/-- The homotopy on the empty set. -/
def empty (hO : O = ∅) : FormContraction O N F where
  k _ _ := 0
  π _ := 0
  isFormOn_k _ := .fun_zero
  k_congr _ _ _ := rfl
  k_add _ _ _ _ := (add_zero _).symm
  k_smul c _ _ _ := (smul_zero c).symm
  π_congr _ := rfl
  π_add _ _ := (add_zero _).symm
  π_smul c _ := (smul_zero c).symm
  homotopy _ x hx := by simp [hO] at hx
  homotopy_zero _ x hx := by simp [hO] at hx

end FormContraction

section Cone

variable {O N B : Set X} {q : ℕ} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
/-- The cone operator uses the values of a form on a convex set only, if the set contains a carrier
of the measure. -/
theorem coneForm_congr (hc : Convex ℝ O) (hBO : B ⊆ O) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    {f g : X → X [⋀^Fin (q + 1)]→L[ℝ] F} (h : ∀ y ∈ O, f y = g y) {x : X} (hx : x ∈ O) :
    coneForm ρ f x = coneForm ρ g x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_Icc_mem hB] with p hp
  rw [coneIntegrand, coneIntegrand, h _ (hc.add_smul_sub_mem (hBO hp.1) hx hp.2)]

variable [FiniteDimensional ℝ X] [BorelSpace X]

omit [IsProbabilityMeasure ρ] in
theorem integrable_coneIntegrand [IsFiniteMeasure ρ] (hc : Convex ℝ O) (hBc : IsCompact B)
    (hBO : B ⊆ O) (hB : ∀ᵐ y ∂ρ, y ∈ B) {f : X → X [⋀^Fin (q + 1)]→L[ℝ] F} (hf : ContinuousOn f O)
    {x : X} (hx : x ∈ O) :
    Integrable (coneIntegrand f x) (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have h1 := contDiffOn_coneIntegrand (k := 0) hc hBO (contDiffOn_zero.2 hf)
  exact integrable_prod_Icc_of_continuousOn hBc hB (h1.continuousOn.comp (f := fun p => (x, p))
    (by fun_prop) fun p hp => ⟨hx, hp⟩)

omit [IsProbabilityMeasure ρ] in
theorem coneForm_add [IsFiniteMeasure ρ] (hc : Convex ℝ O) (hBc : IsCompact B) (hBO : B ⊆ O)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {f g : X → X [⋀^Fin (q + 1)]→L[ℝ] F} (hf : ContinuousOn f O)
    (hg : ContinuousOn g O) {x : X} (hx : x ∈ O) :
    coneForm ρ (f + g) x = coneForm ρ f x + coneForm ρ g x := by
  refine Eq.trans ?_ (integral_add (integrable_coneIntegrand hc hBc hBO hB hf hx)
    (integrable_coneIntegrand hc hBc hBO hB hg hx))
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change p.2 ^ q • (f _ + g _).curryLeft _ =
    p.2 ^ q • (f _).curryLeft _ + p.2 ^ q • (g _).curryLeft _
  rw [← smul_add]
  rfl

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedSpace ℝ F] [IsProbabilityMeasure ρ] in
theorem ContinuousOn.integrable_of_ae_mem [IsFiniteMeasure ρ] {f : X → F} (hf : ContinuousOn f O)
    (hBc : IsCompact B) (hBO : B ⊆ O) (hB : ∀ᵐ y ∂ρ, y ∈ B) : Integrable f ρ := by
  have h := (hf.mono hBO).integrableOn_compact (μ := ρ) hBc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hB] at h

omit [FiniteDimensional ℝ X] [IsProbabilityMeasure ρ] in
theorem integrable_form_apply [IsFiniteMeasure ρ] (hBc : IsCompact B) (hBO : B ⊆ O)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {f : X → X [⋀^Fin q]→L[ℝ] F} (hf : ContinuousOn f O) {v : Fin q → X} :
    Integrable (fun y => f y v) ρ :=
  (ContinuousAlternatingMap.apply ℝ X F v).integrable_comp (hf.integrable_of_ae_mem hBc hBO hB)

variable [CompleteSpace F]

/-- **The homotopy on a convex open set**: the averaged cone operator of a probability measure with
a compact carrier `B`. The functional on functions is the mean value. -/
noncomputable def FormContraction.cone (hO : IsOpen O) (hc : Convex ℝ O) (hBc : IsCompact B)
    (hBO : B ⊆ O) (hB : ∀ᵐ y ∂ρ, y ∈ B) (hN : Disjoint O N) : FormContraction O N F where
  k _ f := coneForm ρ f
  π f := ∫ y, f y ![] ∂ρ
  isFormOn_k hf := ⟨contDiffOn_coneForm hO hc hBc hBO hB hf.smooth,
    fun _ hx hxN => (disjoint_left.1 hN hx hxN).elim⟩
  k_congr h _ hx := coneForm_congr hc hBO hB h hx
  k_add hf hg _ hx := coneForm_add hc hBc hBO hB hf.smooth.continuousOn hg.smooth.continuousOn hx
  k_smul c _ x _ := congrFun (coneForm_const_smul ρ c _) x
  π_congr h := integral_congr_ae (hB.mono fun y hy => congrArg (· ![]) (h y (hBO hy)))
  π_add hf hg := integral_add (integrable_form_apply hBc hBO hB hf.smooth.continuousOn)
    (integrable_form_apply hBc hBO hB hg.smooth.continuousOn)
  π_smul c _ := integral_smul c _
  homotopy hf x hx := extDeriv_coneForm_add_coneForm_extDeriv hO hc hBc hBO hB
    (hf.smooth.of_le (by simp)) hx
  homotopy_zero {f} hf x hx := by
    rw [coneForm_extDeriv_zero hO hc hBc hBO hB (hf.smooth.of_le (by simp)) hx]
    congr 1
    ext v
    have h1 := (ContinuousAlternatingMap.apply ℝ X F v).integral_comp_comm
      (hf.smooth.continuousOn.integrable_of_ae_mem hBc hBO hB)
    rw [Subsingleton.elim v ![]] at h1 ⊢
    exact h1.symm

variable {hO : IsOpen O} {hc : Convex ℝ O} {hBc : IsCompact B} {hBO : B ⊆ O}
  {hB : ∀ᵐ y ∂ρ, y ∈ B} {hN : Disjoint O N}

theorem FormContraction.cone_k (f : X → X [⋀^Fin (q + 1)]→L[ℝ] F) :
    (FormContraction.cone hO hc hBc hBO hB hN).k q f = coneForm ρ f := rfl

theorem FormContraction.cone_π (f : X → X [⋀^Fin 0]→L[ℝ] F) :
    (FormContraction.cone hO hc hBc hBO hB hN).π f = ∫ y, f y ![] ∂ρ := rfl

/-- The mean value of a constant function. -/
theorem FormContraction.cone_π_constForm (e : F) :
    (FormContraction.cone hO hc hBc hBO hB hN).π (constForm X e) = e := by
  rw [cone_π]
  change ∫ _, e ∂ρ = e
  simp

end Cone
