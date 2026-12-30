/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory,
in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Section 19.7 (Step 2), "The part `Π u`": the projection `Π = 𝖩 Ψ` of `𝒜(O)`
and the operator `𝖩 𝖪_D Ψ`, `𝖪_D` the cone operator with a mean over a convex set `D`.

* `IsFibreBasis.proj`: the projection `Π = 𝖩 Ψ`; it commutes with `d` (`proj_d`), and its image is
  stable under the products with functions of `y` and with their differentials (`proj_mulForm`,
  `proj_wdgForm`).
* `IsFibreBasis.inc`, `IsFibreBasis.coef`, `IsFibreBasis.prim`: `v ↦ ∑ v_S G_S`, the mean values of
  the functions in `Ψ u`, and `𝖩 𝖪_D Ψ`. `proj_sub_inc`: `Π u - inc (coef u) = d prim u + prim d u`.
* `norm_proj_le`, `norm_prim_le`, `norm_coef_le`: the bounds, with explicit constants.
* `IsFibreBasis.mono`, `coef_res`: the restriction to a smaller set `D₁ ⊆ D`; for a closed form the
  coefficients on `D₁` and on `D` are the same.
-/
import LeanBridge.FibreComplex

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {κ : Type*} {D : Set V}

/-! ### Families of forms on a convex set -/

namespace Tup

/-- Differences of weak differentials. -/
theorem IsDeriv.sub {ω ω' η η' : Tup κ D}
    (hD : IsLocallyHaarOn 𝓘(ℝ, V) D ((volume : Measure V).restrict D))
    (h : IsDeriv ω ω') (h' : IsDeriv η η') : IsDeriv (ω - η) (ω' - η') where
  zero S := by rw [Pi.sub_apply, Pi.sub_apply, h.zero, h'.zero, sub_zero]
  succ S p := (LpForm.mem_weakGraph_iff (𝕜 := ℂ) hD).1 (Submodule.sub_mem _
    ((LpForm.mem_weakGraph_iff hD).2 (h.succ S p)) ((LpForm.mem_weakGraph_iff hD).2 (h'.succ S p)))

variable {ρ : Measure V} {K : Set V} {S₀ R₀ : ℝ≥0} (hm : IsConvexMean ρ D K S₀ R₀)

/-- The cone operator for all forms of a family. -/
noncomputable def cone : Tup κ D →ₗ[ℂ] Tup κ D :=
  LinearMap.pi fun S => LinearMap.pi fun p => (hm.coneLp ℂ p ℂ).toLinearMap ∘ₗ
    LinearMap.proj (p + 1) ∘ₗ LinearMap.proj S

/-- The means of the components of degree zero. -/
noncomputable def mean : Tup κ D →ₗ[ℂ] (κ → ℂ) :=
  LinearMap.pi fun S => (hm.meanLp ℂ ℂ).toLinearMap ∘ₗ LinearMap.proj 0 ∘ₗ LinearMap.proj S

/-- The families of constant functions. -/
noncomputable def const : (κ → ℂ) →ₗ[ℂ] Tup κ D :=
  LinearMap.pi fun S => LinearMap.pi fun p => (hm.incl ℂ ℂ p).toLinearMap ∘ₗ LinearMap.proj S

/-- The entries of the cone operator. -/
theorem cone_apply (ω : Tup κ D) (S : κ) (p : ℕ) :
    cone hm ω S p = hm.coneLp ℂ p ℂ (ω S (p + 1)) := rfl
theorem mean_apply (ω : Tup κ D) (S : κ) : mean hm ω S = hm.meanLp ℂ ℂ (ω S 0) := rfl
theorem const_zero (c : κ → ℂ) (S : κ) : const hm c S 0 = hm.constLp ℂ ℂ (c S) := rfl
theorem const_succ (c : κ → ℂ) (S : κ) (p : ℕ) : const hm c S (p + 1) = 0 := rfl

/-- The mean value of a constant. -/
theorem mean_const (c : κ → ℂ) : mean hm (const hm c) = c :=
  funext fun S => hm.meanLp_constLp (c S)

/-- Constant functions are closed. -/
theorem isDeriv_const (c : κ → ℂ) : IsDeriv (const hm c) 0 where
  zero _ := rfl
  succ S p := ((LpForm.mem_l2Closed_iff (𝕜 := ℂ) hm.isLocallyHaarOn).1
    (hm.mem_l2Closed_incl p (c S))).congr_ae hm.isLocallyHaarOn subset_rfl
      (Eventually.of_forall fun _ _ => rfl) (LpForm.coeFn_zero.mono fun _ hx _ => hx.symm)

/-- `ω - ι π ω = d K ω + K dω` -/
theorem isDeriv_cone {ω ω' : Tup κ D} (h : IsDeriv ω ω') :
    IsDeriv (cone hm ω) (ω - const hm (mean hm ω) - cone hm ω') where
  zero S := by
    have h1 := hm.isHomotopy_coneLp (F := ℂ) (𝕜 := ℂ) |>.zero (ω S 0, ω' S 1)
      ((LpForm.mem_weakGraph_iff hm.isLocallyHaarOn).2 (h.succ S 0))
    have h2 : ω S 0 - hm.constLp ℂ ℂ (hm.meanLp ℂ ℂ (ω S 0)) - hm.coneLp ℂ 0 ℂ (ω' S 1) = 0 :=
      sub_eq_zero.2 h1.symm
    exact h2
  succ S p := by
    have h1 := hm.isHomotopy_coneLp (F := ℂ) (𝕜 := ℂ) |>.succ p (ω S (p + 1), ω' S (p + 2))
      ((LpForm.mem_weakGraph_iff hm.isLocallyHaarOn).2 (h.succ S (p + 1)))
    exact (LpForm.mem_weakGraph_iff hm.isLocallyHaarOn).1 h1

end Tup

/-! ### Products with functions -/

section products

variable (O : Opens M) (ρ : boundedLip (I := I) (M := M))

/-- `u ↦ ρ u` in one degree -/
noncomputable def smulL (l : ℕ) : LpForm I ℂ l 2 ((riemannianVolume I M).restrict O) →ₗ[ℂ]
    LpForm I ℂ l 2 ((riemannianVolume I M).restrict O) where
  toFun u := (boundedLip.memLp_smul ℂ ρ u).toLp
  map_add' u v := smul_toLp_add ρ u v
  map_smul' c u := smul_toLp_smul ρ u c

/-- `u ↦ dρ ∧ u` in one degree -/
noncomputable def wdgL (l : ℕ) : LpForm I ℂ l 2 ((riemannianVolume I M).restrict O) →ₗ[ℂ]
    LpForm I ℂ (l + 1) 2 ((riemannianVolume I M).restrict O) where
  toFun u := (boundedLip.memLp_wedge ℂ ρ u).toLp
  map_add' u v := wedge_toLp_add ρ u v
  map_smul' c u := wedge_toLp_smul ρ u c

variable {O}

/-- The components of the product with a function. -/
theorem cmpL_mulForm (u : aForms I ℂ ℂ O) (l : ℕ) :
    cmpL O l (mulForm ρ u).1 = smulL O ρ l (cmpL O l u.1) := by
  by_cases h : l < finrank ℝ E + 1
  · have h1 : ∀ v : AllForms I ℂ O, cmpL O l v = v ⟨l, h⟩ := cmpL_fin ⟨l, h⟩
    rw [h1, h1]
    rfl
  · exact (cmpL_eq_zero (by omega) _).trans (cmpL_eq_zero (by omega) _).symm

/-- The components of the product with the differential of a function. -/
theorem cmpL_wdgForm (u : aForms I ℂ ℂ O) (l : ℕ) :
    cmpL O (l + 1) (wdgForm ρ u).1 = wdgL O ρ l (cmpL O l u.1) := by
  by_cases h : l + 1 < finrank ℝ E + 1
  · have h1 : ∀ v : AllForms I ℂ O, cmpL O (l + 1) v = v ⟨l + 1, h⟩ := cmpL_fin ⟨l + 1, h⟩
    have h2 : ∀ v : AllForms I ℂ O, cmpL O l v = v ⟨l, by omega⟩ := cmpL_fin ⟨l, by omega⟩
    rw [h1, h2]
    rfl
  · exact (cmpL_eq_zero (by omega) _).trans (cmpL_eq_zero (by omega) _).symm

theorem cmpL_wdgForm_zero (u : aForms I ℂ ℂ O) : cmpL O 0 (wdgForm ρ u).1 = 0 := cmpL_fin 0 _

/-- A component of the sum of operators which preserve the degree. -/
theorem cmpL_sglL (l l' : ℕ) (f : ∀ l, LpForm I ℂ l 2 ((riemannianVolume I M).restrict O) →ₗ[ℂ]
    LpForm I ℂ l 2 ((riemannianVolume I M).restrict O))
    (v : LpForm I ℂ l' 2 ((riemannianVolume I M).restrict O)) :
    cmpL O l (sglL O l' (f l' v)) = f l (cmpL O l (sglL O l' v)) := by
  by_cases h : l = l'
  · subst h; rw [cmpL_sglL_self, cmpL_sglL_self]
  · rw [cmpL_sglL_of_ne h, cmpL_sglL_of_ne h, map_zero]

/-- A component of the sum of operators which raise the degree by one. -/
theorem cmpL_sglL_succ (l l' : ℕ) (f : ∀ l, LpForm I ℂ l 2 ((riemannianVolume I M).restrict O) →ₗ[ℂ]
    LpForm I ℂ (l + 1) 2 ((riemannianVolume I M).restrict O))
    (v : LpForm I ℂ l' 2 ((riemannianVolume I M).restrict O)) :
    cmpL O (l + 1) (sglL O (l' + 1) (f l' v)) = f l (cmpL O l (sglL O l' v)) := by
  by_cases h : l = l'
  · subst h; rw [cmpL_sglL_self, cmpL_sglL_self]
  · rw [cmpL_sglL_of_ne (by omega), cmpL_sglL_of_ne h, map_zero]

end products

namespace IsFibreBasis

variable {d d' : κ → ℕ} {O : Opens M} {y : M → V} {G : ∀ S, Form I M ℂ (d S)}
  {G' : ∀ S, Form I M ℂ (d' S)}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {o' : Orientation ℝ V (Fin (finrank ℝ V))} {g : κ → ℂ} {B C : ℝ≥0}
  (h : IsFibreBasis I O D y G G' o o' g B C)

section stable

variable {f : V → ℝ} {Cf : ℝ} (hf : MLocallyLipschitzOn 𝓘(ℝ, V) univ f)
  (hC : ∀ x, ‖f x‖ ≤ Cf ∧ ‖mvfderiv 𝓘(ℝ, V) f x‖ ≤ Cf) (ρ : boundedLip (I := I) (M := M))

include hf hC in
/-- `ρ (y^*ω ∧ G) = y^*(f ω) ∧ G` if `ρ = f ∘ y` where `G ≠ 0` -/
theorem exists_smulL {S : κ} (hρ : ∀ x ∈ O, G S x ≠ 0 → ρ.1 x = f (y x)) (p : ℕ)
    (ω : LpForm 𝓘(ℝ, V) ℂ p 2 ((volume : Measure V).restrict D)) :
    ∃ ω', smulL O ρ (d S + p) ((h.fib S).pullWedgeLp p ω) = (h.fib S).pullWedgeLp p ω' := by
  have m1 : MemLpForm 𝓘(ℝ, V) (fun x => f x • ω x) 2 ((volume : Measure V).restrict D) :=
    ω.memLpForm.bdd_smul (continuousOn_univ.1 hf.continuousOn).aestronglyMeasurable
      (Eventually.of_forall fun x => (hC x).1)
  refine ⟨m1.toLp, LpForm.ext ?_⟩
  filter_upwards [LpForm.coeFn_toLp (boundedLip.memLp_smul ℂ ρ ((h.fib S).pullWedgeLp p ω)),
    (h.fib S).coeFn_pullWedgeLp ω, (h.fib S).coeFn_pullWedgeLp_of_ae m1.toLp
      (ω := fun v => f v • ω.flat v) (LpForm.flat_toLp m1),
    ae_restrict_mem O.isOpen.measurableSet] with x h1 h2 h3 hx
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2, pullWedge_smul_real]
  by_cases hG : G S x = 0
  · rw [pullWedge_of_eq_zero hG, smul_zero, smul_zero]
  · rw [hρ x hx hG]

include hf hC in
/-- `dρ ∧ (y^*ω ∧ G) = y^*(df ∧ ω) ∧ G` if `ρ = f ∘ y` on an open set outside of which `G = 0` -/
theorem exists_wdgL {S : κ} {W : Set M} (hW : IsOpen W) (hρ : ∀ x ∈ O, x ∈ W → ρ.1 x = f (y x))
    (hG : ∀ x ∈ O, x ∉ W → G S x = 0) (p : ℕ)
    (ω : LpForm 𝓘(ℝ, V) ℂ p 2 ((volume : Measure V).restrict D)) :
    ∃ ω', wdgL O ρ (d S + p) ((h.fib S).pullWedgeLp p ω) = (h.fib S).pullWedgeLp (p + 1) ω' := by
  have m1 : MemLpForm 𝓘(ℝ, V) (fun x => ContinuousAlternatingMap.oneWedge
      (mvfderiv 𝓘(ℝ, V) f x) (ω x)) 2 ((volume : Measure V).restrict D) :=
    ω.memLpForm.oneWedge_mvfderiv (Eventually.of_forall fun x => (hC x).2)
  have h0 : ∀ᵐ v ∂(volume : Measure V).restrict D, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f v :=
    ((h.fib S).isLocallyHaarOn_base.ae_mdifferentiableAt isOpen_univ hf).mono fun x hx =>
      hx (mem_univ x)
  let ℓ : V → V →L[ℝ] ℝ := fun v => mvfderiv 𝓘(ℝ, V) f v
  refine ⟨m1.toLp, LpForm.ext ?_⟩
  filter_upwards [LpForm.coeFn_toLp (boundedLip.memLp_wedge ℂ ρ ((h.fib S).pullWedgeLp p ω)),
    (h.fib S).coeFn_pullWedgeLp ω, (h.fib S).coeFn_pullWedgeLp_of_ae m1.toLp
      (ω := fun v => ContinuousAlternatingMap.oneWedge (ℓ v) (ω.flat v)) (LpForm.flat_toLp m1),
    ae_restrict_mem O.isOpen.measurableSet, (h.fib S).ae_of_ae h0] with x h1 h2 h3 hx h4
  refine h1.trans (Eq.trans ?_ (h3.trans (pullWedge_oneWedge ℓ ω.flat x)).symm)
  rw [h2]
  by_cases hG' : G S x = 0
  · rw [pullWedge_of_eq_zero hG', ContinuousAlternatingMap.oneWedge_zero,
      ContinuousAlternatingMap.oneWedge_zero]
  have hxW : x ∈ W := by
    by_contra h5
    exact hG' (hG x hx h5)
  have h6 : ρ.1 =ᶠ[𝓝 x] f ∘ y := by
    filter_upwards [O.isOpen.mem_nhds hx, hW.mem_nhds hxW] with z h7 h8 using hρ z h7 h8
  have h7 : MDifferentiableAt I 𝓘(ℝ, V) y x :=
    ((h.fib S).contMDiffOn.contMDiffAt (O.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have h8 : mvfderiv I ρ.1 x = mvfderiv 𝓘(ℝ, V) f (y x) ∘L mvfderiv I y x :=
    h6.mfderiv_eq.trans (mfderiv_comp x (h4 hG') h7)
  rw [h8]
  rfl

end stable

/-! ### The operators on `𝒜(O)` -/

variable [Fintype κ]

/-- **The projection `Π = 𝖩 Ψ`** of `𝒜(O)` onto the forms `∑ y^*ω_S ∧ G_S`. -/
noncomputable def proj : Module.End ℂ (aForms I ℂ ℂ O) where
  toFun u := ⟨h.jay (h.psi u.1), h.jay_mem (h.isDeriv_psi u)⟩
  map_add' u v := Subtype.ext (by
    change h.jay (h.psi (u.1 + v.1)) = h.jay (h.psi u.1) + h.jay (h.psi v.1)
    rw [map_add, map_add])
  map_smul' c u := Subtype.ext (by
    change h.jay (h.psi (c • u.1)) = c • h.jay (h.psi u.1)
    rw [map_smul, map_smul])

/-- `Π = 𝖩 Ψ`. -/
theorem proj_val (u : aForms I ℂ ℂ O) : (h.proj u).1 = h.jay (h.psi u.1) := rfl

/-- `Π` commutes with `d`. -/
theorem proj_d (u : aForms I ℂ ℂ O) : h.proj ((cx I ℂ ℂ O).d u) = (cx I ℂ ℂ O).d (h.proj u) :=
  Subtype.ext (h.d_jay (h.isDeriv_psi u)).symm

/-- `Π` is the identity on the image of `𝖩`. -/
theorem proj_of_eq_jay {u : aForms I ℂ ℂ O} {ω : Tup κ D} (hu : u.1 = h.jay ω) : h.proj u = u :=
  Subtype.ext (by rw [proj_val, hu, psi_jay])

/-- The image of `Π` is the image of `𝖩`. -/
theorem proj_iff {u : aForms I ℂ ℂ O} : h.proj u = u ↔ ∃ ω, u.1 = h.jay ω :=
  ⟨fun hu => ⟨h.psi u.1, (congrArg Subtype.val hu).symm⟩, fun ⟨_, hω⟩ => h.proj_of_eq_jay hω⟩

section stable

variable {ρ : boundedLip (I := I) (M := M)}
  (hρ : ∃ f ∈ boundedLip (I := 𝓘(ℝ, V)) (M := V), ∃ W : Set M, IsOpen W ∧
    (∀ x ∈ O, x ∈ W → ρ.1 x = f (y x)) ∧ ∀ S, ∀ x ∈ O, x ∉ W → G S x = 0)

include hρ in
/-- The image of `Π` is stable under the product with a function which is, near the
supports of the forms `G_S`, a function of `y`. -/
theorem proj_mulForm {u : aForms I ℂ ℂ O} (hu : h.proj u = u) :
    h.proj (mulForm ρ u) = mulForm ρ u := by
  obtain ⟨f, ⟨hf, Cf, hC⟩, W, hW, h1, h2⟩ := hρ
  obtain ⟨ω, hω⟩ := h.proj_iff.1 hu
  choose ω' hω' using fun S p => h.exists_smulL hf hC ρ (S := S) (fun x hx hG => h1 x hx
    (by_contra fun h3 => hG (h2 S x hx h3))) p (ω S p)
  refine h.proj_iff.2 ⟨ω', AllForms.ext_cmpL fun l => ?_⟩
  rw [cmpL_mulForm, hω, jay_apply, jay_apply]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => ?_
  rw [← hω', cmpL_sglL l _ (smulL O ρ)]

include hρ in
/-- The image of `Π` is stable under the product with the differential of a function which
is, near the supports of the forms `G_S`, a function of `y`. -/
theorem proj_wdgForm {u : aForms I ℂ ℂ O} (hu : h.proj u = u) :
    h.proj (wdgForm ρ u) = wdgForm ρ u := by
  obtain ⟨f, ⟨hf, Cf, hC⟩, W, hW, h1, h2⟩ := hρ
  obtain ⟨ω, hω⟩ := h.proj_iff.1 hu
  choose ω' hω' using fun S p => h.exists_wdgL hf hC ρ (S := S) hW h1 (h2 S) p (ω S p)
  let η : Tup κ D := fun S p => match p with | 0 => 0 | p + 1 => ω' S p
  have hη0 S : η S 0 = 0 := rfl
  have hη1 S p : η S (p + 1) = ω' S p := rfl
  refine h.proj_iff.2 ⟨η, AllForms.ext_cmpL fun l => ?_⟩
  rw [jay_apply]
  simp only [map_sum]
  cases l with
  | zero =>
    rw [cmpL_wdgForm_zero]
    refine (Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun p _ => ?_).symm
    cases p with
    | zero =>
      beta_reduce
      rw [hη0 S, map_zero, map_zero, map_zero]
    | succ p => exact cmpL_sglL_of_ne (by omega) _
  | succ l =>
    rw [cmpL_wdgForm, hω, jay_apply]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h3 : ∑ p ∈ Finset.range (finrank ℝ V + 1), cmpL O (l + 1) (sglL O (d S + p)
        ((h.fib S).pullWedgeLp p (η S p))) = ∑ p ∈ Finset.range (finrank ℝ V + 1),
          cmpL O (l + 1)
            (sglL O (d S + (p + 1)) ((h.fib S).pullWedgeLp (p + 1) (η S (p + 1)))) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ, hη0 S, map_zero, map_zero, map_zero,
        LpForm.eq_zero_of_finrank_lt (Nat.lt_succ_self _) (η S (finrank ℝ V + 1)), map_zero,
        map_zero, map_zero]
    rw [h3]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hη1, ← hω']
    exact (cmpL_sglL_succ l (d S + p) (wdgL O ρ) _).symm

end stable

section mean

variable {μ : Measure V} {K : Set V} {S₀ R₀ : ℝ≥0} (hm : IsConvexMean μ D K S₀ R₀)

/-- **The inclusion `v ↦ ∑ v_S G_S`** -/
noncomputable def inc : (κ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O where
  toFun v := ⟨h.jay (Tup.const hm v), h.jay_mem (Tup.isDeriv_const hm v)⟩
  map_add' u v := Subtype.ext (by
    change h.jay (Tup.const hm (u + v)) = h.jay (Tup.const hm u) + h.jay (Tup.const hm v)
    rw [map_add, map_add])
  map_smul' c u := Subtype.ext (by
    change h.jay (Tup.const hm (c • u)) = c • h.jay (Tup.const hm u)
    rw [map_smul, map_smul])

omit [Fintype κ] in
/-- **The coefficients**: the means of the components of degree zero of `Ψ u`. -/
noncomputable def coef : aForms I ℂ ℂ O →ₗ[ℂ] (κ → ℂ) :=
  Tup.mean hm ∘ₗ h.psi ∘ₗ (aForms I ℂ ℂ O).subtype

/-- **The operator `𝖩 K Ψ`**, where `K` is the cone operator on `D`. -/
noncomputable def prim : Module.End ℂ (aForms I ℂ ℂ O) where
  toFun u := ⟨h.jay (Tup.cone hm (h.psi u.1)), h.jay_mem (Tup.isDeriv_cone hm (h.isDeriv_psi u))⟩
  map_add' u v := Subtype.ext (by
    change h.jay (Tup.cone hm (h.psi (u.1 + v.1))) =
      h.jay (Tup.cone hm (h.psi u.1)) + h.jay (Tup.cone hm (h.psi v.1))
    rw [map_add, map_add, map_add])
  map_smul' c u := Subtype.ext (by
    change h.jay (Tup.cone hm (h.psi (c • u.1))) = c • h.jay (Tup.cone hm (h.psi u.1))
    rw [map_smul, map_smul, map_smul])

omit [Fintype κ] in
/-- The coefficients are the mean values of the functions in `Ψ u`. -/
theorem coef_apply (u : aForms I ℂ ℂ O) (S : κ) :
    h.coef hm u S = hm.meanLp ℂ ℂ (h.psi u.1 S 0) := rfl

/-- `Π` is the identity on the forms `∑ v_S G_S`. -/
theorem proj_inc (v : κ → ℂ) : h.proj (h.inc hm v) = h.inc hm v := h.proj_of_eq_jay rfl

/-- The coefficients of `∑ v_S G_S` are `v`. -/
theorem coef_inc (v : κ → ℂ) : h.coef hm (h.inc hm v) = v := by
  change Tup.mean hm (h.psi (h.jay (Tup.const hm v))) = v
  rw [psi_jay, Tup.mean_const]

/-- The forms `∑ v_S G_S` are closed. -/
theorem d_inc (v : κ → ℂ) : (cx I ℂ ℂ O).d (h.inc hm v) = 0 :=
  Subtype.ext ((h.d_jay (Tup.isDeriv_const hm v)).trans (map_zero h.jay))

/-- **The homotopy** `Π u - ∑ c_S(u) G_S = d N u + N du`, `N = 𝖩 𝖪_D Ψ` (`prim`). -/
theorem proj_sub_inc (u : aForms I ℂ ℂ O) : h.proj u - h.inc hm (h.coef hm u) =
    (cx I ℂ ℂ O).d (h.prim hm u) + h.prim hm ((cx I ℂ ℂ O).d u) := by
  refine Subtype.ext ?_
  have h1 : ((cx I ℂ ℂ O).d (h.prim hm u)).1 = _ :=
    h.d_jay (Tup.isDeriv_cone hm (h.isDeriv_psi u))
  change h.jay (h.psi u.1) - h.jay (Tup.const hm (Tup.mean hm (h.psi u.1))) =
    ((cx I ℂ ℂ O).d (h.prim hm u)).1 + h.jay (Tup.cone hm (h.psi ((cx I ℂ ℂ O).d u).1))
  rw [h1, map_sub, map_sub, sub_add_cancel]

end mean

end IsFibreBasis

/-- A cast of the degree preserves the zeros of a form. -/
theorem mcastDegree_eq_zero {a b : ℕ} (hab : a = b) {ζ : Form I M ℂ a} {x : M} (h : ζ x = 0) :
    mcastDegree hab ζ x = 0 := by
  subst hab
  exact h

/-- The coefficient of a form of top degree is zero where the form is zero. -/
theorem formStar_cast_eq_zero {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {a : ℕ} (hab : a = finrank ℝ E) {ζ : Form I M ℂ a} {x : M} (h : ζ x = 0) :
    formStar o (zero_add _) (mcastDegree hab ζ) x 0 = 0 := by
  have h1 : formStar o (zero_add _) (mcastDegree hab ζ) x = 0 := by
    rw [formStar, mcastDegree_eq_zero hab h, hodgeStar_zero]
  rw [h1]
  rfl

/-! ### Norms -/

variable (E) in
/-- The constant in the bounds of the operators `ω ↦ y^*ω ∧ G` for all degrees. -/
noncomputable def pwConst (C : ℝ) : ℝ := ∑ q ∈ Finset.range (finrank ℝ E + 1),
  ∑ p ∈ Finset.range (finrank ℝ E + 1), pullWedgeConst (finrank ℝ E) q p C

/-- `pwConst` is not negative. -/
theorem pwConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ pwConst E C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pullWedgeConst_nonneg hC

/-- `pwConst` bounds the constants of the operators `ω ↦ y^*ω ∧ G` for all degrees. -/
theorem pullWedgeConst_le {C : ℝ} (hC : 0 ≤ C) {q p : ℕ} (hq : q ≤ finrank ℝ E)
    (hp : p ≤ finrank ℝ E) : pullWedgeConst (finrank ℝ E) q p C ≤ pwConst E C :=
  (Finset.single_le_sum (f := fun p => pullWedgeConst (finrank ℝ E) q p C)
    (fun _ _ => pullWedgeConst_nonneg hC) (Finset.mem_range.2 (Nat.lt_succ_of_le hp))).trans
    (Finset.single_le_sum (f := fun q => ∑ p ∈ Finset.range (finrank ℝ E + 1),
      pullWedgeConst (finrank ℝ E) q p C) (fun _ _ => Finset.sum_nonneg fun _ _ =>
        pullWedgeConst_nonneg hC) (Finset.mem_range.2 (Nat.lt_succ_of_le hq)))

/-- `u` is homogeneous of the degree `l`. -/
def IsHomog {O : Opens M} (l : ℤ) (u : AllForms I ℂ O) : Prop :=
  ∀ m : ℕ, (m : ℤ) ≠ l → cmpL O m u = 0

/-- `IsHomog l` is the condition of the degree `l` for the entries. -/
theorem isHomog_iff {O : Opens M} {l : ℤ} {u : AllForms I ℂ O} :
    IsHomog l u ↔ ∀ m : Fin (finrank ℝ E + 1), (m : ℤ) ≠ l → u m = 0 := by
  refine ⟨fun h m hm => (cmpL_fin m u).symm.trans (h m hm), fun h m hm => ?_⟩
  by_cases hm' : m < finrank ℝ E + 1
  · exact (cmpL_fin ⟨m, hm'⟩ u).trans (h ⟨m, hm'⟩ hm)
  · exact cmpL_eq_zero (by omega) _

namespace IsFibreBasis

variable {d d' : κ → ℕ} {O : Opens M} {y : M → V} {G : ∀ S, Form I M ℂ (d S)}
  {G' : ∀ S, Form I M ℂ (d' S)}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {o' : Orientation ℝ V (Fin (finrank ℝ V))} {g : κ → ℂ} {B C : ℝ≥0}
  (h : IsFibreBasis I O D y G G' o o' g B C) {γ : ℝ}

/-- **The bound of `Ψ`**, for each component; `B` bounds the density of `|G'_S|²`. -/
theorem norm_psi_le (hγ : ∀ S, ‖(g S)⁻¹‖ ≤ γ) (u : AllForms I ℂ O) (S : κ) (p : ℕ) :
    ‖h.psi u S p‖ ≤ γ * (pwConst E C * √B) * ‖u‖ := by
  have h0 : 0 ≤ pwConst E (C : ℝ) := pwConst_nonneg C.2
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hγ S)
  have h1 := h.degree S
  by_cases hp : p ≤ finrank ℝ V
  · rw [psi_apply, h.psiL_apply S (l := finrank ℝ V - p) (by omega) (by omega), norm_smul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, mul_one, mul_assoc]
    refine mul_le_mul (hγ S) ?_ (norm_nonneg _) hγ0
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((h.fib' S).norm_fibreIntLp_le
      h.ori o' _ _) (norm_cmpL_le _ u) (norm_nonneg _) (mul_nonneg (pullWedgeConst_nonneg C.2)
        (Real.sqrt_nonneg _)))).trans ?_
    gcongr
    exact pullWedgeConst_le C.2 (by omega) (by omega)
  · rw [LpForm.eq_zero_of_finrank_lt (by omega) (h.psi u S p), norm_zero]
    positivity

/-- `Ψ` of a form of degree `l` has only the entries of the degrees `l - d_S`. -/
theorem psi_homog {l : ℤ} {u : AllForms I ℂ O} (hu : IsHomog l u) (S : κ) (p : ℕ)
    (hp : (d S + p : ℤ) ≠ l) : h.psi u S p = 0 := by
  rw [psi_apply, hu _ (by exact_mod_cast hp), map_zero]

variable [Fintype κ]

/-- **The bound of `𝖩`.** -/
theorem norm_jay_le {ω : Tup κ D} {a : ℝ} (ha : ∀ S p, ‖ω S p‖ ≤ a) :
    ‖h.jay ω‖ ≤ Fintype.card κ * (finrank ℝ V + 1) * (pwConst E C * √B) * a := by
  have h0 : 0 ≤ pwConst E (C : ℝ) := pwConst_nonneg C.2
  have h2 : ∀ S, ∀ p ∈ Finset.range (finrank ℝ V + 1),
      ‖sglL O (d S + p) ((h.fib S).pullWedgeLp p (ω S p))‖ ≤ pwConst E C * √B * a := by
    intro S p hp
    have h1 := h.degree S
    have hp := Finset.mem_range.1 hp
    refine (norm_sglL_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    refine mul_le_mul (((h.fib S).norm_pullWedgeLp_le).trans ?_) (ha S p) (norm_nonneg _)
      (by positivity)
    gcongr
    exact pullWedgeConst_le C.2 (by omega) (by omega)
  rw [jay_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun S _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (h2 S))).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- `𝖩 ω` has the degree `l` if `ω` has only the entries of the degrees `l - d_S`. -/
theorem jay_homog {l : ℤ} {ω : Tup κ D} (hω : ∀ S (p : ℕ), (d S + p : ℤ) ≠ l → ω S p = 0) :
    IsHomog l (h.jay ω) := by
  intro m hm
  rw [jay_apply]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : m = d S + p
  · rw [hω S p (by rw [← Nat.cast_add, ← h1]; exact hm), map_zero, map_zero, map_zero]
  · exact cmpL_sglL_of_ne h1 _

/-- The constant in the bounds for `Π` and `N = prim`. -/
noncomputable def qConst (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (κ : Type*) [Fintype κ] (C γ : ℝ) : ℝ :=
  Fintype.card κ * (finrank ℝ V + 1) * γ * pwConst E C ^ 2

/-- **The bound of `Π`.** -/
theorem norm_proj_le (hγ : ∀ S, ‖(g S)⁻¹‖ ≤ γ) (u : aForms I ℂ ℂ O) :
    ‖h.proj u‖ ≤ qConst E V κ C γ * B * ‖u‖ := by
  refine (h.norm_jay_le (h.norm_psi_le hγ u.1)).trans (le_of_eq ?_)
  change _ = _ * ‖u.1‖
  have h1 : √(B : ℝ) * √B = B := Real.mul_self_sqrt B.2
  rw [qConst]
  linear_combination (Fintype.card κ * (finrank ℝ V + 1) * γ * pwConst E C ^ 2 * ‖u.1‖) * h1

/-- `Π` preserves the degree. -/
theorem proj_homog {l : ℤ} {u : aForms I ℂ ℂ O} (hu : IsHomog l u.1) : IsHomog l (h.proj u).1 :=
  h.jay_homog (h.psi_homog hu)

section mean

variable {μ : Measure V} {K : Set V} {S₀ R₀ : ℝ≥0} (hm : IsConvexMean μ D K S₀ R₀)

/-- **The bound of `𝖩 𝖪_D Ψ`**: the diameter `R₀` of `D` is gained. -/
theorem norm_prim_le (hγ : ∀ S, ‖(g S)⁻¹‖ ≤ γ) (u : aForms I ℂ ℂ O) : ‖h.prim hm u‖ ≤
    qConst E V κ C γ * B * (R₀ * √(2 ^ finrank ℝ V * (1 + S₀ * (volume D).toReal))) * ‖u‖ := by
  have h2 : ∀ S p, ‖Tup.cone hm (h.psi u.1) S p‖ ≤
      (R₀ * √(2 ^ finrank ℝ V * (1 + S₀ * (volume D).toReal))) *
        (γ * (pwConst E C * √B) * ‖u.1‖) := fun S p =>
    (ContinuousLinearMap.le_opNorm (hm.coneLp ℂ p ℂ) _).trans (mul_le_mul hm.norm_coneLp_le
      (h.norm_psi_le hγ u.1 S (p + 1)) (norm_nonneg _) (by positivity))
  refine (h.norm_jay_le h2).trans (le_of_eq ?_)
  change _ = _ * ‖u.1‖
  have h1 : √(B : ℝ) * √B = B := Real.mul_self_sqrt B.2
  rw [qConst]
  linear_combination (Fintype.card κ * (finrank ℝ V + 1) * γ * pwConst E C ^ 2 * ‖u.1‖ *
    (R₀ * √(2 ^ finrank ℝ V * (1 + S₀ * (volume D).toReal)))) * h1

omit [Fintype κ] in
/-- **The bound of the coefficients.** In `√S₀` the volume of `D` is in the denominator. -/
theorem norm_coef_le (hγ : ∀ S, ‖(g S)⁻¹‖ ≤ γ) (u : aForms I ℂ ℂ O) (S : κ) :
    ‖h.coef hm u S‖ ≤ √S₀ * (γ * (pwConst E C * √B) * ‖u‖) :=
  (ContinuousLinearMap.le_opNorm (hm.meanLp ℂ ℂ) _).trans (mul_le_mul hm.norm_meanLp_le
    (h.norm_psi_le hγ u.1 S 0) (norm_nonneg _) (Real.sqrt_nonneg _))

omit [Fintype κ] in
/-- The coefficients of a form of degree `l` belong to the forms `G_S` of degree `l`. -/
theorem coef_homog {l : ℤ} {u : aForms I ℂ ℂ O} (hu : IsHomog l u.1) (S : κ) (hS : (d S : ℤ) ≠ l) :
    h.coef hm u S = 0 := by
  rw [coef_apply, h.psi_homog hu S 0 (by simpa using hS), map_zero]

/-- `𝖩 𝖪_D Ψ` lowers the degree by one. -/
theorem prim_homog {l : ℤ} {u : aForms I ℂ ℂ O} (hu : IsHomog l u.1) :
    IsHomog (l - 1) (h.prim hm u).1 :=
  h.jay_homog fun S p hp => by
    rw [Tup.cone_apply, h.psi_homog hu S (p + 1) (fun h1 => hp (by push_cast at h1; omega)),
      map_zero]

omit [Fintype κ] in
/-- For a closed form the component of `Ψ u` of degree zero is constant. -/
theorem psi_closed {u : aForms I ℂ ℂ O} (hu : (cx I ℂ ℂ O).d u = 0) (S : κ) :
    h.psi u.1 S 0 = hm.constLp ℂ ℂ (h.coef hm u S) := by
  have h1 := (Tup.isDeriv_cone hm (h.isDeriv_psi u)).zero S
  have h2 : ((cx I ℂ ℂ O).d u).1 = 0 := congrArg Subtype.val hu
  rw [h2, map_zero, map_zero, sub_zero] at h1
  exact sub_eq_zero.1 h1

end mean

/-! ### Smaller sets -/

omit [Fintype κ] in
include h in
/-- **Restriction to smaller sets**: the supports of the forms lie in the closed set `F`, and
`F ∩ y⁻¹(D₁) ⊆ O₁`. -/
theorem mono {O₁ : Opens M} {D₁ : Set V} (hO : O₁ ≤ O) (hD₁ : IsOpen D₁) (hD : D₁ ⊆ D)
    (hy : MapsTo y O₁ D₁) {F : Set M} (hF : IsClosed F) (hG : ∀ S, ∀ x ∈ O, x ∉ F → G S x = 0)
    (hG' : ∀ S, ∀ x ∈ O, x ∉ F → G' S x = 0) (hF₁ : ∀ x ∈ O, y x ∈ D₁ → x ∈ F → x ∈ O₁) :
    IsFibreBasis I O₁ D₁ y G G' o o' g B C := by
  have key : ∀ (S S' : κ) (m : ℕ) (hd : d' S' + (d S + m) = finrank ℝ E)
      (ζ : V → V [⋀^Fin m]→L[ℝ] ℂ), IsTestForm 𝓘(ℝ, V) D₁ ζ →
      ∫ x in (O₁ : Set M), formStar o (zero_add _) (mcastDegree hd (mwedge (mwedge
        (mpullbackForm I 𝓘(ℝ, V) y ζ) (G S)) (G' S'))) x 0 ∂riemannianVolume I M =
      ∫ x in (O : Set M), formStar o (zero_add _) (mcastDegree hd (mwedge (mwedge
        (mpullbackForm I 𝓘(ℝ, V) y ζ) (G S)) (G' S'))) x 0 ∂riemannianVolume I M := by
    intro S S' m hd ζ hζ
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero O.isOpen.measurableSet hO ?_).symm
    intro x hx
    have h1 : mwedge (mwedge (mpullbackForm I 𝓘(ℝ, V) y ζ) (G S)) (G' S') x = 0 := by
      by_cases h2 : y x ∈ D₁
      · rw [mwedge, hG' S' x hx.1 fun h3 => hx.2 (hF₁ x hx.1 h2 h3)]
        exact ContinuousAlternatingMap.wedge_zero _
      · have h3 : ζ (y x) = 0 := by
          by_contra h3
          exact h2 (hζ.formSupport_subset (subset_closure h3))
        have h4 : mpullbackForm I 𝓘(ℝ, V) y ζ x = 0 := by
          change (ζ (y x)).compContinuousLinearMap _ = 0
          rw [h3]
          rfl
        have h5 : mwedge (mpullbackForm I 𝓘(ℝ, V) y ζ) (G S) x = 0 := by
          rw [mwedge, h4]
          exact ContinuousAlternatingMap.zero_wedge _
        rw [mwedge, h5]
        exact ContinuousAlternatingMap.zero_wedge _
    exact formStar_cast_eq_zero hd h1
  have hD' : ∀ {m : ℕ} {ζ : V → V [⋀^Fin m]→L[ℝ] ℂ}, IsTestForm 𝓘(ℝ, V) D₁ ζ →
      IsTestForm 𝓘(ℝ, V) D ζ := fun hζ => { hζ with
    formSupport_subset := hζ.formSupport_subset.trans hD }
  refine ⟨h.degree, fun S => (h.fib S).mono O₁.isOpen hD₁ hO hD hy hF (hG S) hF₁,
    fun S => (h.fib' S).mono O₁.isOpen hD₁ hO hD hy hF (hG' S) hF₁, h.ori.mono hO O₁.isOpen,
    h.ne_zero,
    fun S l p hp hd ζ hζ => ?_, fun S S' hS m hd ζ hζ => ?_⟩
  · rw [key S S _ hd ζ hζ, h.int_self S l p hp hd ζ (hD' hζ)]
    refine congrArg _ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (h.fib S).isOpen_base.measurableSet hD
      fun x hx => ?_)
    refine formStar_cast_eq_zero (I := 𝓘(ℝ, V)) (M := V) hp ?_
    by_contra h3
    exact hx.2 (hζ.formSupport_subset (subset_closure h3))
  · rw [key S S' _ hd ζ hζ, h.int_ne S S' hS m hd ζ (hD' hζ)]

omit [Fintype κ] in
/-- **The coefficients of a closed form do not depend on the domain.** -/
theorem coef_res {O₁ : Opens M} {D₁ : Set V} (h₁ : IsFibreBasis I O₁ D₁ y G G' o o' g B C)
    (hO : O₁ ≤ O) (hD : D₁ ⊆ D) (hG : ∀ S, ∀ x ∈ O, y x ∈ D₁ → x ∉ O₁ → G' S x = 0)
    {μ μ₁ : Measure V} {K K₁ : Set V} {S₀ R₀ S₁ R₁ : ℝ≥0} (hm : IsConvexMean μ D K S₀ R₀)
    (hm₁ : IsConvexMean μ₁ D₁ K₁ S₁ R₁) {u : aForms I ℂ ℂ O} (hu : (cx I ℂ ℂ O).d u = 0) :
    h₁.coef hm₁ (resForm u hO) = h.coef hm u := by
  refine funext fun S => ?_
  have h0 := h.degree S
  have h1 : h₁.psi (resForm u hO).1 S 0 = hm₁.constLp ℂ ℂ (h.coef hm u S) := by
    refine LpForm.ext ?_
    have h2 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O₁ : Set M),
        cmpL O₁ (d S + 0) (resForm u hO).1 x = cmpL O (d S + 0) u.1 x := by
      by_cases h3 : d S + 0 < finrank ℝ E + 1
      · have h4 : ∀ (O : Opens M) (v : AllForms I ℂ O), cmpL O (d S + 0) v = v ⟨d S + 0, h3⟩ :=
          fun O => cmpL_fin (O := O) ⟨d S + 0, h3⟩
        rw [h4, h4]
        exact LpForm.coeFn_ofMeasureLE ℂ (Measure.restrict_mono hO le_rfl) _
      · omega
    have h3 := (h.fib' S).fibreIntLp_restrict (h₁.fib' S) hO hD (hG S) h.ori h₁.ori o'
      (l := finrank ℝ V) (p := 0) (by omega) (by omega) h2
    have h4 := h.psi_closed hm hu S
    rw [psi_apply, h.psiL_apply S (l := finrank ℝ V) (p := 0) (by omega) (by omega)] at h4
    rw [psi_apply, h₁.psiL_apply S (l := finrank ℝ V) (p := 0) (by omega) (by omega)]
    have h5 := hm₁.flat_constLp (𝕜 := ℂ) (h.coef hm u S)
    have h6 := _root_.MeasureTheory.ae_restrict_of_ae_restrict_of_subset hD
      (hm.flat_constLp (𝕜 := ℂ) (h.coef hm u S))
    rw [← h4] at h6
    filter_upwards [h3, h5, h6, LpForm.coeFn_smul ((g S)⁻¹ * (-1) ^ (d S * finrank ℝ V))
      ((h₁.fib' S).fibreIntLp h₁.ori o' (l := finrank ℝ V) (k := d S + 0) (p := 0) (by omega)
        (by omega) (cmpL O₁ (d S + 0) (resForm u hO).1)),
      _root_.MeasureTheory.ae_restrict_of_ae_restrict_of_subset hD (LpForm.coeFn_smul
        ((g S)⁻¹ * (-1) ^ (d S * finrank ℝ V)) ((h.fib' S).fibreIntLp h.ori o' (l := finrank ℝ V)
          (k := d S + 0) (p := 0) (by omega) (by omega) (cmpL O (d S + 0) u.1)))]
      with x a1 a2 a3 a4 a5
    rw [a4, a1, ← a5]
    exact a3.trans a2.symm
  rw [coef_apply, h1, hm₁.meanLp_constLp]

end IsFibreBasis

end LeanBridge.Collation
