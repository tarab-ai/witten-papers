/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory,
in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Section 19.7 (Step 2): all zeros are double.

* `Setting.Cells.coef_le`, `Setting.FormData.coef_le`: the coefficients of a closed form on `Y₊`
  whose class lies in `𝓔`, by the contraction of the pair of a bottom cell.
* `Setting.Cells.pairAt_double`: **Step 2 for given cells**.
* `Setting.DoubleZeros.exists_formData`, `Setting.FormData.exists_change`: the forms of Theorem 10.1
  for an admissible box, and the change (15.3) of `j` with them.
* `Setting.caseResult_double`: **step 8 of claim 4.13**, Theorem 19.1 in this case.

*Differences to the paper.* The paper repeats Step 1 with the complexes `ker Π` in place of `𝒜`, so
with contractions of the pairs `O_I^- ⊂ O_I^+` which are compatible with `Π`. Here the cochains are
those of Step 3, for all of `𝒜`, with the change (15.3) of `j`; `Π` is applied on `Y₋` only, after
the gluing. The reason: no contraction of a cell has to be changed, so that Lemma 15.4 and the
bounds (e:four) can be used as they are; and `Π` is needed on one set only, not on all `O_I^±` with
its restrictions. The bound of `Π_𝖧` on `𝓔` is replaced by a bound of the coefficients of closed
forms: they are the same on `Y₊` and on the set `O_S^-` of one bottom cell `S`, where the
contraction of the cell gives a form with a small norm. The size of the bottom cells is not used.

*The order of the choices.* First `η`, `a`, `c₁`, `θ₁` of the covering, `Cf` of (e:four), `Kq` of
the quotient, the constants of the forms `G_S` and the bound for `R`; then, for a given `ε`, the
number `ε₁`; then the constants that depend on `ε₁`. All are chosen before `c`, `D`, `s`, `θ`.
-/
import LeanBridge.Induction.DoubleForms
import LeanBridge.Induction.Deep

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace Setting

variable {𝒮 : Setting I M} {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
  {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}

/-- **The coefficients of a closed form on `Y₊` whose class lies in `𝓔`.** They are computed on the
set `O_S^-` of a bottom vertex `S`, where the contraction of the pair `O_S^- ⊂ O_S^+` gives a form
in the same class with a small norm. This replaces the bound for `Π j` in the paper. -/
theorem Cells.coef_le (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L) (hs : 0 < s)
    (good_m : c.IsGood A₀ ct (D.dil 1) s) (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s))
    -- a bottom vertex
    {S : (Grid.nerve K.A).S} (hS : Grid.dim S = 0) (hS' : Grid.IsBottom S)
    -- the fibre bases on `Y₊`, `Y₋`, `O_S^-`
    {d d' : Sub τ → ℕ} {G : ∀ S, Form I M ℂ (d S)} {G' : ∀ S, Form I M ℂ (d' S)}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ} {B C : ℝ≥0}
    (hp : IsFibreBasis I K.Yp (D.dil (1 + θ) : Set (Y (𝒮.T τ).n)) c.y G G' o o' g B C)
    (hb : IsFibreBasis I K.Ym (D.dil 1 : Set (Y (𝒮.T τ).n)) c.y G G' o o' g B C)
    {D₂ : Opens (Y (𝒮.T τ).n)}
    (hc : IsFibreBasis I (K.Om S) (D₂ : Set (Y (𝒮.T τ).n)) c.y G G' o o' g B C)
    {μ μ₁ μ₂ : Measure (Y (𝒮.T τ).n)} {K₀ K₁ K₂ : Set (Y (𝒮.T τ).n)} {S₀ R₀ S₁ R₁ S₂ R₂ : ℝ≥0}
    (hm : IsConvexMean μ (D.dil (1 + θ) : Set (Y (𝒮.T τ).n)) K₀ S₀ R₀)
    (hm₁ : IsConvexMean μ₁ (D.dil 1 : Set (Y (𝒮.T τ).n)) K₁ S₁ R₁)
    (hm₂ : IsConvexMean μ₂ (D₂ : Set (Y (𝒮.T τ).n)) K₂ S₂ R₂)
    (hD₁ : D.dil 1 ≤ D.dil (1 + θ)) (hD₂ : D₂ ≤ D.dil (1 + θ))
    -- the supports
    (hG₁ : ∀ S', ∀ x ∈ K.Yp, c.y x ∈ D.dil 1 → x ∉ K.Ym → G' S' x = 0)
    (hG₂ : ∀ S', ∀ x ∈ K.Yp, c.y x ∈ D₂ → x ∉ K.Om S → G' S' x = 0)
    -- the numbers
    {γ b Λ : ℝ} (hγ : ∀ S, ‖(g S)⁻¹‖ ≤ γ) (hb0 : 0 ≤ b)
    (e1 : Grid.size S ^ (𝒮.T τ).n * (√S₂ * (γ * (pwConst E C * √B))) ≤ b) (hL : 0 ≤ L S)
    (e2 : ∀ i : (𝒮.T τ).Pos, L S * Grid.size S ^ (𝒮.T τ).e i.1 ≤ Λ * s ^ (𝒮.T τ).e i.1)
    {u : aForms I ℂ ℂ K.Yp} (hu : (cx I ℂ ℂ K.Yp).d u = 0) {x : (𝒮.T τ).Pos → ℂ}
    (hx : 𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp h) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩)) =
      Sum.elim x fun _ => 0) :
    s ^ (𝒮.T τ).n * ‖hb.coef hm₁ ((formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) u)‖ ≤
      b * Λ * ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x := by
  classical
  have hp' := K.size_pos S
  have hOm : K.Om S ≤ K.Yp := (K.Om_le_Op h S).trans (K.vertex S hS)
  set P := (K.collation h con).contraction S with hP
  let jS : CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] aForms I ℂ ℂ (K.Om S) := P.j
  let kS : aForms I ℂ ℂ (K.Op S) →ₗ[ℂ] aForms I ℂ ℂ (K.Om S) := P.k
  set u₁ := (formSheaf I ℂ ℂ).res (K.vertex S hS) u with hu₁
  have hd₁ : (cx I ℂ ℂ (K.Op S)).d u₁ = 0 :=
    ((formSheaf I ℂ ℂ).res_d (K.vertex S hS) u).symm.trans ((congrArg _ hu).trans (map_zero _))
  -- the coordinates of the class
  have hz : ∀ b, P.p u₁ b = (𝒮.T τ).extBo (Sum.elim x fun _ => 0) b.1 := fun b => by
    have h1 := K.isConst_PP_RY h con (fun _ => 0) good_m good_p u hu S hS b
    rw [hx] at h1
    exact (congrFun (PP_RY_vertex (C := (K.collation h con).coll) (fun _ => 0) hS u)
      b).symm.trans h1
  have hz' : ‖P.p u₁‖ = ∑ i : (𝒮.T τ).Pos,
      Grid.size S ^ ((𝒮.T τ).n + (𝒮.T τ).e i.1) * ‖x i‖ := by
    refine (RuleSpace.norm_def _ _ (P.p u₁)).trans ?_
    have h1 : ruleNorm (fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allExp b)
        (Grid.size S) (P.p u₁) = ruleNorm (𝒮.T τ).boExp (Grid.size S)
          (Sum.elim x fun _ => (0 : ℂ)) := by
      refine Fintype.sum_bijective _ (TypeData.Coord.toBo_bijective hS') _ _ fun b => ?_
      rw [hz b]
      obtain ⟨i | T, hi⟩ := b
      · have h2 : (𝒮.T τ).extBo (Sum.elim x fun _ => (0 : ℂ)) (.inl i) = x ⟨i, hi hS'⟩ :=
          dite_eq_left (hi hS')
        rw [h2]
        rfl
      · rfl
    refine h1.trans ((Fintype.sum_sum_type _).trans ?_)
    have h3 : ∑ S', Grid.size S ^ (𝒮.T τ).boExp (.inr S') *
        ‖(Sum.elim x fun _ => (0 : ℂ) : (𝒮.T τ).Bo → ℂ) (.inr S')‖ = 0 :=
      Finset.sum_eq_zero fun S' _ => by
        change _ * ‖(0 : ℂ)‖ = 0
        rw [norm_zero, mul_zero]
    rw [h3, add_zero]
    rfl
  -- the coefficients can be computed on `O_S^-`
  have h1 : hb.coef hm₁ ((formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) u) = hc.coef hm₂ (jS (P.p u₁)) := by
    have h2 := hp.coef_res hb (K.Ym_le_Yp h) hD₁ hG₁ hm hm₁ hu
    have h3 := hp.coef_res hc hOm hD₂ hG₂ hm hm₂ hu
    refine (h2.trans h3.symm).trans ?_
    have h4 : (formSheaf I ℂ ℂ).res (K.Om_le_Op h S) u₁ - jS (P.p u₁) =
        (cx I ℂ ℂ (K.Om S)).d (kS u₁) := by
      have h5 : kS ((cx I ℂ ℂ (K.Op S)).d u₁) = 0 := by rw [hd₁, map_zero]
      exact (P.htpy u₁).trans ((congrArg (fun v : aForms I ℂ ℂ (K.Om S) =>
        (cx I ℂ ℂ (K.Om S)).d (kS u₁) + v) h5).trans (add_zero _))
    have h5 : resForm u hOm = jS (P.p u₁) + (cx I ℂ ℂ (K.Om S)).d (kS u₁) := by
      refine Eq.trans ?_ (sub_eq_iff_eq_add'.1 h4)
      exact ((formSheaf I ℂ ℂ).res_res (K.vertex S hS) (K.Om_le_Op h S) u).symm
    have h6 : hc.coef hm₂ ((cx I ℂ ℂ (K.Om S)).d (kS u₁)) = 0 := funext fun S' => by
      rw [hc.coef_apply, (hc.isDeriv_psi (kS u₁)).zero S', map_zero]
      rfl
    rw [h5, map_add, h6, add_zero]
  have hjle : ‖jS (P.p u₁)‖ ≤ L S * ‖P.p u₁‖ := P.j_le _
  have h2 : ‖hb.coef hm₁ ((formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) u)‖ ≤
      √S₂ * (γ * (pwConst E C * √B)) * (L S * ‖P.p u₁‖) := by
    have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hγ ∅)
    have h3 : 0 ≤ pwConst E (C : ℝ) := pwConst_nonneg C.2
    rw [h1]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S' => ?_
    refine (hc.norm_coef_le hm₂ hγ _ S').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hjle (by positivity)
  set a₃ := √S₂ * (γ * (pwConst E C * √B)) with ha₃
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hs.le _)).trans ?_
  rw [hz', ruleNorm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h3 : ∀ {r : ℝ}, 0 < r → r ^ (((𝒮.T τ).n : ℤ) + (𝒮.T τ).e i.1) =
      r ^ (𝒮.T τ).n * r ^ (𝒮.T τ).e i.1 := fun hr => by rw [zpow_add₀ hr.ne', zpow_natCast]
  rw [h3 hp', h3 hs]
  have h4 := mul_le_mul e1 (e2 i) (mul_nonneg hL (zpow_nonneg hp'.le _)) hb0
  have h5 := mul_le_mul_of_nonneg_left h4
    (mul_nonneg (pow_nonneg hs.le (𝒮.T τ).n) (norm_nonneg (x i)))
  linarith

/-! ### Closed forms for the classes in `𝓔` and in `𝒦` -/

/-- **The part of degree `l` of a closed form** is closed; its class is the part of degree `l` of
the class. -/
theorem exists_part {O : Opens M} (u : aForms I ℂ ℂ O) (hu : (cx I ℂ ℂ O).d u = 0) (l : ℕ) :
    ∃ (w : aForms I ℂ ℂ O) (hw : (cx I ℂ ℂ O).d w = 0), IsOfDegree l w ∧
      ∀ m : Fin (finrank ℝ E + 1), ((m : ℕ) = l → classOf I ℂ ℂ O ⟨w, hw⟩ m =
        classOf I ℂ ℂ O ⟨u, hu⟩ m) ∧ ((m : ℕ) ≠ l → classOf I ℂ ℂ O ⟨w, hw⟩ m = 0) := by
  set v : AllForms I ℂ O := sglL O l (cmpL O l u.1) with hv
  have h0 : ∀ m, m ≠ l → cmpL O m v = 0 := fun m hm => cmpL_sglL_of_ne hm _
  have h1 : ∀ m, MHasWeakExtDeriv I (O : Set M) (cmpL O m v)
      (cmpL O (m + 1) (0 : AllForms I ℂ O)) := by
    intro m
    by_cases hm : m = l
    · subst hm
      have h2 := hasDeriv_cmpL u m
      rw [hu] at h2
      rw [hv, cmpL_sglL_self]
      exact h2
    · have h2 := hasDeriv_cmpL (0 : aForms I ℂ ℂ O) m
      rw [map_zero] at h2
      rw [h0 m hm]
      have h3 : cmpL O m (0 : aForms I ℂ ℂ O).1 = 0 := map_zero _
      rwa [h3] at h2
  have hmem : v ∈ aForms I ℂ ℂ O := mem_aForms_of_deriv h1
  have hw : (cx I ℂ ℂ O).d ⟨v, hmem⟩ = 0 := Subtype.ext (d_eq_of_deriv (map_zero _) h1)
  refine ⟨⟨v, hmem⟩, hw, isHomog_iff.1 fun m hm => h0 m (by exact_mod_cast hm), fun m =>
    ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · have h2 : v m = u.1 m := by
      rw [← cmpL_fin m v, ← cmpL_fin m u.1, hv, ← hm, cmpL_sglL_self]
    exact cls_congr (Eventually.of_forall fun x => by rw [h2])
  · have h2 : v m = 0 := by rw [← cmpL_fin m v, h0 m hm]
    have h3 : classOf I ℂ ℂ O (0 : LinearMap.ker (cx I ℂ ℂ O).d) m = 0 := by rw [map_zero]; rfl
    refine Eq.trans ?_ h3
    exact cls_congr (Eventually.of_forall fun x => congrArg (fun f : LpForm I ℂ m 2 _ => f x) h2)

/-- **Closed forms for the classes in `𝓔`**, homogeneous for homogeneous coordinates. -/
theorem exists_posForms {O O' : Opens M} (hO : O' ≤ O) {κ : DR I ℂ ℂ O' →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ)}
    (hκ : ∀ z b, (∀ m : Fin _, (m : ℕ) = (𝒮.T τ).boDeg b → z m = 0) → κ z b = 0)
    (forms : ∀ x, ∃ (u : aForms I ℂ ℂ O) (hu : (cx I ℂ ℂ O).d u = 0),
      κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ O ⟨u, hu⟩)) = x) :
    ∃ (R₀ : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O) (hR₀ : ∀ x, (cx I ℂ ℂ O).d (R₀ x) = 0),
      (∀ x, κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ O ⟨R₀ x, hR₀ x⟩)) = Sum.elim x fun _ => 0) ∧
      ∀ (l : ℤ) x, (∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → x i = 0) → IsOfDegree l (R₀ x) := by
  classical
  have key : ∀ i : (𝒮.T τ).Pos, ∃ (w : aForms I ℂ ℂ O) (hw : (cx I ℂ ℂ O).d w = 0),
      IsOfDegree ((𝒮.T τ).deg i.1) w ∧ κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ O ⟨w, hw⟩)) =
        Sum.elim (Pi.single i 1) fun _ => 0 := fun i => by
    obtain ⟨u, hu, h1⟩ := forms (Sum.elim (Pi.single i 1) fun _ => 0)
    obtain ⟨w, hw, h2, h3⟩ := exists_part u hu ((𝒮.T τ).deg i.1)
    refine ⟨w, hw, h2, funext fun b => ?_⟩
    have h4 : ∀ z z' : DR I ℂ ℂ O, ∀ m, z m = z' m → resDR I ℂ ℂ hO z m = resDR I ℂ ℂ hO z' m :=
      fun z z' m h5 =>
        congrArg (DeRhamCohomologyOn.restrict (hV := O.isOpen) (hU := O'.isOpen) hO) h5
    by_cases hb : (𝒮.T τ).boDeg b = (𝒮.T τ).deg i.1
    · rw [← h1, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
      refine hκ _ b fun m hm => sub_eq_zero.2 (h4 _ _ m ((h3 m).1 (hm.trans hb)))
    · have h5 : κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ O ⟨w, hw⟩)) b = 0 := hκ _ b fun m hm => by
        refine (h4 _ 0 m ((h3 m).2 fun h6 => hb (hm.symm.trans h6))).trans ?_
        rw [map_zero]
        rfl
      rw [h5]
      cases b with
      | inl i' =>
        have h6 : i' ≠ i := fun h6 => hb (congrArg (fun i : (𝒮.T τ).Pos => (𝒮.T τ).deg i.1) h6)
        exact (Pi.single_eq_of_ne (M := fun _ => ℂ) h6 1).symm
      | inr S => rfl
  choose w hw h1 h2 using key
  have h3 : ∀ x, Fintype.linearCombination ℂ w x = ∑ i, x i • w i := fun x =>
    Fintype.linearCombination_apply ℂ w x
  have h4 : ∀ x, (cx I ℂ ℂ O).d (Fintype.linearCombination ℂ w x) = 0 := fun x => by
    rw [h3, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hw, smul_zero]
  refine ⟨Fintype.linearCombination ℂ w, h4, fun x => ?_, fun l x hx => ?_⟩
  · have h5 : (⟨Fintype.linearCombination ℂ w x, h4 x⟩ : LinearMap.ker (cx I ℂ ℂ O).d) =
        ∑ i, x i • ⟨w i, hw i⟩ := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact h3 x)
    rw [h5]
    simp only [map_sum, map_smul, h2]
    refine funext fun b => ?_
    rw [Finset.sum_apply]
    cases b with
    | inl i =>
      rw [Finset.sum_eq_single i (fun i' _ hi => ?_) (by simp)]
      · change x i * (Pi.single i 1 : _ → ℂ) i = x i
        rw [Pi.single_eq_same, mul_one]
      · change x i' * (Pi.single i' 1 : _ → ℂ) i = 0
        rw [Pi.single_eq_of_ne hi.symm, mul_zero]
    | inr S => exact Finset.sum_eq_zero fun i _ => mul_zero _
  · rw [h3]
    refine (formsOfDegree I ℂ ℂ O l).sum_mem fun i _ => ?_
    by_cases hi : ((𝒮.T τ).deg i.1 : ℤ) = l
    · exact (formsOfDegree I ℂ ℂ O l).smul_mem _ (hi ▸ h1 i)
    · rw [hx i hi, zero_smul]
      exact zero_mem _

/-- The class of `∑ v_S G_S` in the coordinates. -/
theorem coB_formMap {O O' : Opens M} (hO : O' ≤ O) {κ : DR I ℂ ℂ O' →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ)}
    {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    {F : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O} (hF : IsFormMap O G F)
    {T : (Sub τ → ℂ) ≃ₗ[ℂ] ({_S : Sub τ // (𝒮.T τ).kind ≠ .noK} → ℂ)}
    (hT : ∀ S z, IsClass O' (G S) z → κ z = Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S 1)))
    (v : Sub τ → ℂ) : κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ O ⟨F v, hF.closed v⟩)) =
      Sum.elim (fun _ => (0 : ℂ)) (T v) := by
  let Φ : (Sub τ → ℂ) →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ) :=
    κ ∘ₗ resDR I ℂ ℂ hO ∘ₗ classOf I ℂ ℂ O ∘ₗ
      F.codRestrict (LinearMap.ker (cx I ℂ ℂ O).d) hF.closed
  let Ψ : (Sub τ → ℂ) →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ) :=
    LinearMap.pi (Sum.elim (fun _ => 0) fun S' => LinearMap.proj S' ∘ₗ T.toLinearMap)
  have h1 : ∀ v, Ψ v = Sum.elim (fun _ => (0 : ℂ)) (T v) := fun v => funext fun b => by
    obtain i | i := b <;> rfl
  have h2 : Φ = Ψ := by
    refine LinearMap.pi_ext' fun S₀ => LinearMap.ext_ring ?_
    exact (hT S₀ _ ((hF.isClass S₀).res hO)).trans (h1 _).symm
  rw [← h1, ← h2]
  rfl

end Setting

namespace Setting

variable {𝒮 : Setting I M} {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
  {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ} {R C₀ Cy CL X : ℝ}
  {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ}

/-- **The bound of the coefficients** of a closed form on `Y₊` with a class in `𝓔`, from the
contraction of a pair of bottom cells. -/
theorem FormData.coef_le (Φ : 𝒮.FormData τ c D s θ R C₀ Cy CL X G o o' g)
    (hD : Admissible (𝒮.T τ) Rτ c D s θ) (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) {Cl ε₁ : ℝ}
    (con : K.Con h fun S => Cl * (c.t / Grid.size S) ^ ε₁)
    (good_m : c.IsGood A₀ ct (D.dil 1) s) (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s))
    (hcl : 0 < (𝒮.T τ).cl) (hc₁ : 0 < c₁) (hRτ : 0 < Rτ) (hR : R ≤ Rτ / 2) (ht : 0 < c.t)
    (hCl : 0 ≤ Cl) (hε' : ε₁ ≤ 1)
    (bas_m : IsFibreBasis I (c.bo (D.dil 1) s) (D.dil 1 : Set (Y (𝒮.T τ).n)) c.y G
      (fun S => G Sᶜ) o o' g (C₀ * X ^ C₀).toNNReal Cy.toNNReal)
    {μ₁ : Measure (Y (𝒮.T τ).n)} {K₁ : Set (Y (𝒮.T τ).n)} {S₁ R₁ : ℝ≥0}
    (hm₁ : IsConvexMean μ₁ (D.dil 1 : Set (Y (𝒮.T τ).n)) K₁ S₁ R₁)
    {u : aForms I ℂ ℂ K.Yp} (hu : (cx I ℂ ℂ K.Yp).d u = 0) {x : (𝒮.T τ).Pos → ℂ}
    (hx : 𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp h) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩)) =
      Sum.elim x fun _ => 0) :
    s ^ (𝒮.T τ).n * ‖bas_m.coef hm₁ ((formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) u)‖ ≤
      doubleLoss E (𝒮.T τ).n C₀ Cy ((𝒮.T τ).cτ / 2) CL (c₁ / (4 * (𝒮.T τ).cl)) X *
        (Cl * (c.t / s) ^ ε₁) *
          ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x := by
  have hs := Φ.s_pos
  have hcτ := Φ.cτ_pos
  have hθ := Φ.θ_pos
  have hω := ballVol_pos (𝒮.T τ).n
  have hCLX := Φ.CLX_nonneg
  have hC₀0 : 0 ≤ C₀ := by linarith [Φ.one_le]
  have hB0 := Φ.B_nonneg
  -- the bottom vertex
  obtain ⟨S, hS0, hSb, x₂, hx₂⟩ := K.exists_bottom h hs hc₁ (hD.w_pos hcτ hs) hcl hD hθ.le
  have hp := K.size_pos S
  have hple := K.size_le_s S
  have hRp : Rτ ≤ Grid.size S := Finset.le_inf' _ _ fun v _ => K.size_ge v
  set D₂ : Opens (Y (𝒮.T τ).n) := cellY D θ₁ S (1 / 2) ⊓ D.dil (1 + θ) with hD₂
  have ends := K.ends h S (lam := 1 / 2) le_rfl (by norm_num)
  have good₂ := K.isGood h S (lam := 1 / 2) le_rfl (by norm_num) (s' := Grid.size S)
    (by linarith) (by linarith)
  have sub₂ : D₂ ≤ D.dil (1 + θ) := inf_le_right
  have sub_p := Φ.dil_sub hD (show 0 < 1 + θ by linarith)
  obtain ⟨μ₂, K₂, S₂, hm₂, hS₂⟩ := Φ.exists_mean hD
    (good₂.convex.inter (D.convex_dil (1 + θ))) (by positivity) hx₂
      (Subset.trans (fun x hx => sub₂ hx) sub_p)
  obtain ⟨μ₀, K₀, S₀, hm₀, -⟩ := Φ.exists_mean hD (D.convex_dil (1 + θ)) (by positivity)
    ((Φ.ball_sub hD).trans (Φ.dil_one_le hD)) sub_p
  have hOm : (K.Om S : Opens M) = c.bo D₂ ((1 + 1 / 2 * cellTheta θ₁ S) * cellUp S none) := by
    refine (cellO_bottom hSb _).trans (SetLike.ext fun x => ?_)
    rw [Centre.mem_bo, Centre.mem_bo]
    refine ⟨fun hx => ⟨hx.1, ⟨hx.2.1, ?_⟩, hx.2.2⟩, fun hx => ⟨hx.1, hx.2.1.1, hx.2.2⟩⟩
    have h2 : x ∈ K.Om S := (cellO_bottom hSb (1 / 2)).ge (Centre.mem_bo.2 hx)
    exact (K.vertex S hS0 (K.Om_le_Op h S h2)).2.1
  have hup : cellUp S none = Grid.size S := (K.up S).resolve_right fun h2 => h2.1 hSb
  have hθS := K.theta_pos h S
  have hRs : R < s := Φ.R_lt
  have bas_S : IsFibreBasis I (K.Om S) (D₂ : Set (Y (𝒮.T τ).n)) c.y G (fun S => G Sᶜ) o o' g
      (C₀ * X ^ C₀).toNNReal Cy.toNNReal := by
    rw [hOm]
    refine Φ.basis_bo sub₂ (by linarith [ends.1]) ?_
    rw [hup]
    nlinarith [hθS.1, hθS.2]
  have hbX : √(((c₁ / (4 * (𝒮.T τ).cl)) ^ (2 * (𝒮.T τ).n) * ballVol (𝒮.T τ).n)⁻¹) *
      (C₀ * (pwConst E Cy * √(C₀ * X ^ C₀))) ≤ doubleLoss E (𝒮.T τ).n C₀ Cy
        ((𝒮.T τ).cτ / 2) CL (c₁ / (4 * (𝒮.T τ).cl)) X := by
    have q0 : 0 ≤ IsFibreBasis.qConst E (Y (𝒮.T τ).n) (Finset (Fin (2 * (𝒮.T τ).n))) Cy C₀ :=
      qConst_nonneg hC₀0
    have p0 : 0 ≤ pwConst E Cy := pwConst_nonneg Φ.Cy_nonneg
    rw [doubleLoss]
    refine le_add_of_nonneg_left ?_
    positivity
  have p0 : 0 ≤ pwConst E Cy := pwConst_nonneg Φ.Cy_nonneg
  refine K.coef_le h con hs good_m good_p hS0 hSb
    (Φ.basis_bo le_rfl (by nlinarith) (by nlinarith [Φ.θ_le])) bas_m bas_S hm₀ hm₁ hm₂
    (Φ.dil_one_le hD) sub₂ (fun S' x hx hy hx' => ?_) (fun S' x hx hy hx' => ?_) Φ.inv_le
    (le_trans (by positivity) hbX) ?_ (by positivity) (fun i => ?_) hu hx
  · exact Φ.support S'ᶜ x (Φ.Yp_le hx) (not_lt.1 fun h2 => hx' ⟨hx.1, hy, h2.trans hRs⟩)
  · refine Φ.support S'ᶜ x (Φ.Yp_le hx) (not_lt.1 fun h2 => hx' ?_)
    rw [hOm]
    have h3 : R < (1 + 1 / 2 * cellTheta θ₁ S) * cellUp S none := by linarith [ends.1]
    exact ⟨hx.1, hy, h2.trans h3⟩
  · refine le_trans (le_of_eq ?_) hbX
    rw [Real.coe_toNNReal _ hB0, Real.coe_toNNReal _ Φ.Cy_nonneg, ← mul_assoc, hS₂, mul_sqrt_inv hp]
  · exact loss_mul_zpow_le ht hp hple hCl hε' i.2

/-- **Step 2 for given cells**: the contraction of the pair, for a type with all zeros double. -/
theorem Cells.pairAt_double (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) {Cl ε₁ : ℝ}
    (con : K.Con h fun S => Cl * (c.t / Grid.size S) ^ ε₁)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ} {Λ Λ₁ F η₀ η₁ : ℝ}
    (hyk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀)
    (hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0 (y S))
    (hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S))
    (hF : Cells.FourBounds con y k Λ η₀) (hF0 : 0 ≤ F) (hΛ : 1 ≤ Λ) (hΛ₁ : 1 ≤ Λ₁)
    (h0 : 0 ≤ η₀) (h1 : 0 ≤ η₁) (h01 : 2 * η₀ + η₁ ≤ 1 / 2)
    (good_m : c.IsGood A₀ ct (D.dil 1) s) (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s))
    {pQ : (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S) →ₗ[ℂ] ((𝒮.T τ).Pos → ℂ)}
    {jQ : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    {kQ : Module.End ℂ (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    (hQ : QuotientMaps s ((K.collation h con).coll.DE y k) F η₀ η₁ pQ jQ kQ) (hFle : F ≤ Λ₁)
    (hK : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, (K.collation h con).coll.DE y k z ∈
      cellK (𝒮.T τ) K.A K.grid.pos)
    (hJ : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S,
      (K.collation h con).coll.JJ y k z S = y S (z S))
    (hS : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S, ∃ v : Sub τ → ℂ,
      ∀ F, IsFormMap (K.Om S) G F → ((K.collation h con).contraction S).S (y S (z S)) = F v)
    (forms : ∀ x, ∃ (u : aForms I ℂ ℂ K.Yp) (hu : (cx I ℂ ℂ K.Yp).d u = 0),
      𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp h) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩)) = x)
    -- the box and the forms
    (hD : Admissible (𝒮.T τ) Rτ c D s θ) (hcl : 0 < (𝒮.T τ).cl) (hc₁ : 0 < c₁) (hRτ : 0 < Rτ)
    (hR : R ≤ Rτ / 2) (ht : 0 < c.t) (Φ : 𝒮.FormData τ c D s θ R C₀ Cy CL X G o o' g)
    -- the loss
    (hCl : 0 ≤ Cl) (hε' : ε₁ ≤ 1) (hΛ' : Cl * (c.t / s) ^ ε₁ ≤ Λ) :
    𝒮.PairAt τ c D s θ (5 * (1 + 2 ^ (2 * (𝒮.T τ).n)) * C₀ * (doubleLoss E (𝒮.T τ).n C₀ Cy
      ((𝒮.T τ).cτ / 2) CL (c₁ / (4 * (𝒮.T τ).cl)) X * Λ) ^ 2 * (2 * Λ ^ 2 * Λ₁)) := by
  have hs := Φ.s_pos
  have hYm := K.Ym_le_Yp h
  set bX := doubleLoss E (𝒮.T τ).n C₀ Cy ((𝒮.T τ).cτ / 2) CL (c₁ / (4 * (𝒮.T τ).cl)) X with hbX
  have hbX1 : 1 ≤ bX := Φ.one_le_doubleLoss _
  have hbΛ : bX ≤ bX * Λ := le_mul_of_one_le_right (by linarith) hΛ
  have bas_m := Φ.basis_bo (Φ.dil_one_le hD) Φ.R_lt (by linarith)
  obtain ⟨μ₁, K₁, S₁, R₁, hm₁, Fm, hFm, hsp⟩ := Φ.exists_splitting hD hbΛ bas_m
  obtain ⟨Fp, hFp⟩ := exists_isFormMap Φ.Yp_le Φ.rep.closed (Φ.normOn_ne_top hD)
  -- the classes
  obtain ⟨T, hT1, hT2, hT3⟩ := Φ.rep.classes
  have hT : ∀ S' z, IsClass K.Ym (G S') z → 𝒮.coB τ c (D.dil 1) s z =
      Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S' 1)) :=
    hT3 (D.dil 1) s good_m.nonempty good_m.convex good_m.mem_Ad (hYm.trans Φ.Yp_le)
      (by linarith [Φ.le_r])
      (fun z hz => by
        have hA₂ : 0 < (𝒮.T τ).A₂ := by linarith [h.one_le, h.le_A₂]
        have h2 := hD.small z (Φ.dil_one_le hD hz)
        rw [le_div_iff₀' hA₂] at h2
        linarith) fun z hz => by
          obtain ⟨S, -⟩ := K.exists_bottom h hs hc₁ (hD.w_pos Φ.cτ_pos hs) hcl hD Φ.θ_pos.le
          have hRp : Rτ ≤ Grid.size S := Finset.le_inf' _ _ fun v _ => K.size_ge v
          linarith [K.size_le_s S]
  obtain ⟨R₀, hR₀, hR₀c, hR₀d⟩ := exists_posForms hYm (h.top.coB_degree good_m) forms
  refine K.pairAt_splitting h con hyk hyd hkd hF hF0 hΛ hΛ₁ h0 h1 h01 good_m good_p hQ hFle hK
    Φ.one_le (hbX1.trans hbΛ) hT1 hT2 (fun l => matrix_degree h.top good_m hFm hT l) hFp.closed
    (coB_formMap hYm hFp hT) hsp (fun v => hFp.res hFm _ v)
    (fun w hw => K.proj_SY_eq h con hJ hS Φ.Yp_le Φ.rep.closed (Φ.normOn_ne_top hD) hR
      (fun S' m hm => Φ.support S' m (Φ.Yp_le (hYm hm))) bas_m hm₁ hw) hR₀ hR₀c hR₀d fun x => ?_
  have hr0 : 0 ≤ ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x :=
    ruleNorm_nonneg _ hs.le x
  exact (Φ.coef_le hD K h con good_m good_p hcl hc₁ hRτ hR ht hCl hε' bas_m hm₁ (hR₀ x)
    (hR₀c x)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ' (by linarith)) hr0)

end Setting

/-- **The product of the losses in Step 2**: `Λ = (C X ^ ε₁) ^ Cf` from (e:four), `Cq ρ ^ Cq Λ ^ Kq`
from the quotient, `f Z` from the splitting, where `Z ≤ 1 + log X` and `f` has polynomial growth. -/
theorem exists_double_loss_le {f : ℝ → ℝ} (hf : PolyBdd f) {Cf Kq Cq B C ε₁ ε P : ℝ} (hCf : 1 ≤ Cf)
    (hKq : 1 ≤ Kq) (hCq : 0 ≤ Cq) (hB : 0 ≤ B) (hC : 1 ≤ C) (hε : 0 < ε) (hε₁ : 0 < ε₁)
    (hP : 0 ≤ P) (h1 : ε₁ * (2 * Cf * (2 + Kq)) ≤ ε / 4) :
    ∃ C' : ℝ, ∀ X ≥ (1 : ℝ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ B * (1 + Real.log X) →
      ∀ Z ≥ (1 : ℝ), Z ≤ 1 + Real.log X →
        P * (f Z * (C * X ^ ε₁) ^ Cf) ^ 2 * (2 * ((C * X ^ ε₁) ^ Cf) ^ 2 *
          (1 + Cq * ρ ^ Cq * ((C * X ^ ε₁) ^ Cf) ^ Kq)) ≤ C' * X ^ ε := by
  obtain ⟨N, K, hN, hK, hf⟩ := hf
  obtain ⟨C₁, hC₁⟩ := exists_loss_le (Cf := 2 * Cf) (Kq := Kq) (Cq := Cq) (B := B) (C := C)
    (ε₁ := ε₁) (ε := ε / 2) (by linarith) hKq hCq hB hC (by linarith) hε₁ (by linarith)
  obtain ⟨C₂, hC₂, hlog⟩ := exists_log_pow_le (N * 2) (ε / 2) (by linarith) (by linarith)
  refine ⟨P * (K ^ 2 * C₂) * max C₁ 0, fun X hX ρ hρ hρ' Z hZ hZ' => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlogX := Real.log_nonneg hX
  have h2 : 1 ≤ C * X ^ ε₁ := by nlinarith [Real.one_le_rpow hX hε₁.le]
  have h3 := hC₁ X hX ρ hρ hρ'
  set Λ := (C * X ^ ε₁) ^ Cf with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2 (by linarith)
  have h4 : (C * X ^ ε₁) ^ (2 * Cf) = Λ ^ 2 := by
    rw [mul_comm 2 Cf, Real.rpow_mul (by linarith), hΛ]
    norm_num
  rw [h4] at h3
  have h5 : Λ ^ Kq ≤ (Λ ^ 2) ^ Kq := Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
  have h6 : f Z ^ 2 ≤ K ^ 2 * (C₂ * X ^ (ε / 2)) := by
    obtain ⟨h7, h8⟩ := hf Z hZ
    have h9 : (Z ^ N) ^ 2 ≤ C₂ * X ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact (Real.rpow_le_rpow (by linarith) hZ' (by positivity)).trans
        (by exact_mod_cast hlog X hX)
    calc f Z ^ 2 ≤ (K * Z ^ N) ^ 2 := pow_le_pow_left₀ h7 h8 2
      _ = K ^ 2 * (Z ^ N) ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (sq_nonneg _)
  have h7 : 0 ≤ X ^ (ε / 2) := (Real.rpow_pos_of_pos hX0 _).le
  have h8 : 0 ≤ Cq * ρ ^ Cq := by positivity
  have h9 : 2 * Λ ^ 2 * Λ ^ 2 * (1 + Cq * ρ ^ Cq * Λ ^ Kq) ≤ max C₁ 0 * X ^ (ε / 2) := by
    refine le_trans ?_ (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h7))
    have e1 : 1 + Cq * ρ ^ Cq * Λ ^ Kq ≤ 1 + Cq * ρ ^ Cq * (Λ ^ 2) ^ Kq := by
      linarith [mul_le_mul_of_nonneg_left h5 h8]
    have e2 : 2 * Λ ^ 2 * Λ ^ 2 ≤ 3 * (Λ ^ 2) ^ 2 := by nlinarith [sq_nonneg (Λ ^ 2)]
    have e3 : 0 ≤ Λ ^ Kq := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul e2 e1 (by positivity) (by positivity)
  calc P * (f Z * Λ) ^ 2 * (2 * Λ ^ 2 * (1 + Cq * ρ ^ Cq * Λ ^ Kq))
      = P * f Z ^ 2 * (2 * Λ ^ 2 * Λ ^ 2 * (1 + Cq * ρ ^ Cq * Λ ^ Kq)) := by ring
    _ ≤ P * (K ^ 2 * (C₂ * X ^ (ε / 2))) * (max C₁ 0 * X ^ (ε / 2)) := by
        have e3 : 0 ≤ Λ ^ Kq := Real.rpow_nonneg (by linarith) _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h6 hP) h9 (by positivity) (by positivity)
    _ = P * (K ^ 2 * C₂) * max C₁ 0 * (X ^ (ε / 2) * X ^ (ε / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hX0, add_halves]

namespace Setting

variable {𝒮 : Setting I M} {τ : 𝒮.Ty}

/-- `RepresentsK` for a smaller set, a larger function `g` and a larger constant. -/
theorem RepresentsK.mono {c : Centre (𝒮.T τ).n M} {O O' : Opens M} {g g' : Y (𝒮.T τ).n → ℝ}
    {C C' : ℝ} {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    (h : 𝒮.RepresentsK τ c O g C G) (hO : O' ≤ O) (hg : ∀ y, g y ≤ g' y) (hC : C ≤ C') :
    𝒮.RepresentsK τ c O' g' C' G where
  closed S := closedForms_mono O'.isOpen hO (h.closed S)
  support S m hm h1 := h.support S m (hO hm) ((hg _).trans h1)
  classes := by
    obtain ⟨T, h1, h2, h3⟩ := h.classes
    refine ⟨T, fun x => (h1 x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
      fun x => (h2 x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
      fun D s e1 e2 e3 e4 e5 e6 e7 => h3 D s e1 e2 e3 (e4.trans hO) e5 e6 fun y hy => ?_⟩
    linarith [e7 y hy, hg y]

/-- **The forms of Theorem 10.1 for a box**: `FormData` with `X = 1 + log (t / r)`. All constants
are chosen before the centre and the box. -/
theorem DoubleZeros.exists_formData
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) (hdim : finrank ℝ E = 4 * ((𝒮.T τ).n + (𝒮.T τ).δ))
    (hk : (𝒮.T τ).kind = .double) (constants : 𝒮.Constants) (gradients : 𝒮.Gradients)
    (lipschitz : 𝒮.Lipschitz) (region : 𝒮.Region) (double : 𝒮.DoubleZeros o) :
    ∃ C₀ Cy CL R R₀ : ℝ, 1 ≤ C₀ ∧ 0 ≤ Cy ∧ 0 ≤ CL ∧ ∀ Rτ : ℝ, R₀ ≤ Rτ → R ≤ Rτ / 4 ∧
      ∀ c ∈ 𝒮.𝒵 τ, ∀ (D : Box (𝒮.T τ).n) (s θ : ℝ), 0 < θ → θ ≤ 1 →
        Admissible (𝒮.T τ) Rτ c D s θ → ∃ G g, 𝒮.FormData τ c D s θ R C₀ Cy CL
          (1 + Real.log (c.t / c.r)) G o (stdOri (𝒮.T τ).n) g := by
  obtain ⟨k1, k2, k3, k4, -, -, k6⟩ := constants τ
  obtain ⟨C, Rz, hRz, hdouble⟩ := double τ hk
  obtain ⟨Cy, ry, hgrad⟩ := gradients τ
  obtain ⟨CL, rL, hL⟩ := lipschitz τ
  obtain ⟨rR, hreg⟩ := region τ
  refine ⟨max C 1, max Cy 0, CL, Rz / 16, max (max Rz ry) (max rL (max rR 1)), le_max_right _ _,
    le_max_right _ _, CL.2, fun Rτ hRτ => ?_⟩
  obtain ⟨⟨q1, q2⟩, q3, q4, q5⟩ : (Rz ≤ Rτ ∧ ry ≤ Rτ) ∧ rL ≤ Rτ ∧ rR ≤ Rτ ∧ 1 ≤ Rτ := by
    simpa only [ge_iff_le, max_le_iff] using hRτ
  refine ⟨by linarith, fun c hc D s θ hθ hθ1 hD => ?_⟩
  obtain ⟨hr, hrt, -⟩ := k6 c hc
  have hRr : Rτ ≤ c.r := (hD.le_r k1 k3 hr (by linarith)).2
  have hs : 0 < s := hD.pos k1 (by linarith)
  have hw := hD.w_pos k4 hs
  have hRs : Rτ ≤ s := by nlinarith [hD.lower]
  have hX : 0 ≤ Real.log (c.t / c.r) := Real.log_nonneg ((_root_.one_le_div hr).2 hrt)
  set X := 1 + Real.log (c.t / c.r) with hXdef
  have hX1 : 1 ≤ X := by linarith
  set C₀ := max C 1 with hC₀
  have hC1 : 1 ≤ C₀ := le_max_right _ _
  have hCC : C ≤ C₀ := le_max_left _ _
  have hy₀ : D.y₀ ∈ D.dil (1 + θ) := Box.mem_dil.2 fun i => by
    rw [sub_self, map_zero, PiLp.zero_apply, abs_zero]
    exact mul_pos (by linarith) (hw i)
  obtain ⟨G, hG, dens, g₀, sgn, hg₀, -, int, int'⟩ := hdouble c hc (by linarith [hD.upper])
    (D.dil (1 + θ)) ⟨_, hy₀⟩ (D.convex_dil _) hD.mem_Ad fun y hy =>
      (hD.small y hy).trans (div_le_div_of_nonneg_right hD.upper (by linarith))
  obtain ⟨gr1, -, -, gr2, -⟩ := hgrad c hc (q2.trans hRr)
  have hB : C * X ^ C ≤ C₀ * X ^ C₀ :=
    mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hX1 hCC) (by positivity) (by linarith)
  have hG' := hG.mono le_rfl (fun _ => le_rfl) hCC
  have dens' : ∀ S (f : Y (𝒮.T τ).n → ℝ≥0∞), Measurable f →
      ∫⁻ m in c.bo (D.dil (1 + θ)) (2 * (𝒮.T τ).cp * c.r), f (c.y m) * ‖formNorm (G S m)‖ₑ ^ 2
        ∂riemannianVolume I M ≤ ENNReal.ofReal (C₀ * X ^ C₀) *
          ∫⁻ y in (D.dil (1 + θ) : Set (Y (𝒮.T τ).n)), f y := fun S f hf =>
    (dens S f hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hB) _)
  have hle : 2 * s ≤ 2 * (𝒮.T τ).cp * c.r := by linarith [hD.upper]
  obtain ⟨b1, b2⟩ := isFibreBasis_bo ho hdim hD.mem_Ad (by linarith) hG' dens'
    (hg₀.trans (mul_le_mul_of_nonneg_right hCC (norm_nonneg _))) int int' gr1
    (fun m hm => (gr2 m hm).trans (le_max_left Cy 0)) fun K hK hKc =>
      hreg c hc (q4.trans hRr) K hK hKc _ (by linarith)
  refine ⟨G, _, hG', dens', b1, b2, hC1, le_max_right _ _, CL.2, hX1, fun u => ?_, hs, hθ, hθ1, hle,
    by linarith, k4⟩
  -- the norm of `Y_x` and `|·|_pt`
  have h1 := (hL c hc (q3.trans hRr)).2 u
  have h2 : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : X ^ (1 / 2 : ℝ) ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have h4 : 0 ≤ CL * c.pt u := by
    by_contra h5
    have h6 : CL * X ^ (1 / 2 : ℝ) * c.pt u = CL * c.pt u * X ^ (1 / 2 : ℝ) := by ring
    rw [h6] at h1
    exact absurd ((norm_nonneg u).trans h1) (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 h5) h2))
  calc ‖u‖ ≤ CL * c.pt u * X ^ (1 / 2 : ℝ) := h1.trans_eq (by ring)
    _ ≤ CL * c.pt u * X := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

/-- (ii) of Theorem 20.1 for the forms of `FormData`: the norm over a convex set `D'` of the size
`s' = ŝ (y)`. -/
theorem FormData.normOn_sq_le {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ R C₀ Cy CL ε C₂ : ℝ}
    {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ}
    (Φ : 𝒮.FormData τ c D s θ R C₀ Cy CL (1 + Real.log (c.t / c.r)) G o o' g) (hr : 0 < c.r)
    (hrt : c.r ≤ c.t) (hε : 0 ≤ ε) (hC₂ : 0 ≤ C₂)
    (hlog : ∀ x ≥ (1 : ℝ), (1 + Real.log x) ^ C₀ ≤ C₂ * x ^ ε) {D' : Opens (Y (𝒮.T τ).n)}
    (hD' : D' ≤ D.dil (1 + θ)) {s' : ℝ} (hs' : 0 < s') (hsr : s' ≤ c.r) (S : Sub τ) :
    normOn (c.bo D' ((1 + θ) * s) : Set M) (G S) ^ 2 ≤
      ENNReal.ofReal (C₀ * C₂ * (c.t / s') ^ ε) * volume (D' : Set (Y (𝒮.T τ).n)) := by
  refine (normOn_sq_le_of_density ((Centre.bo_mono hD' le_rfl).trans Φ.Yp_le)
    D'.isOpen.measurableSet (fun x hx => hx.2.1) (Φ.rep.closed S).1 (Φ.dens S)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h1 : 1 ≤ c.t / c.r := (_root_.one_le_div hr).2 hrt
  have h2 : c.t / c.r ≤ c.t / s' := div_le_div_of_nonneg_left (by linarith) hs' hsr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hlog _ h1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith) h2 hε) hC₂)) (by linarith [Φ.one_le])

end Setting

namespace Setting

variable {𝒮 : Setting I M}

/-- **The change (15.3) of `j` with the forms of Theorem 10.1**: the hypotheses of
`Cells.exists_change` follow from the bound of the density. -/
theorem FormData.exists_change {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ A₀ ct R C₀ Cy CL C₂ Cc ε θm : ℝ}
    {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ}
    (Φ : 𝒮.FormData τ c D s θ R C₀ Cy CL (1 + Real.log (c.t / c.r)) G o o' g)
    (hD : Admissible (𝒮.T τ) Rτ c D s θ) (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) (hr : 0 < c.r) (hrt : c.r ≤ c.t) (hsr : s ≤ c.r)
    (hRτ : 0 < Rτ) (hRz : R ≤ Rτ / 4) (hη : 0 ≤ η) (hc : 0 < c₁) (hc' : c₁ < 1)
    (hcl : 1 ≤ (𝒮.T τ).cl) (hθm : 0 < θm) (hθ : θm ≤ θ) {N : ℕ}
    (hN : (10 / c₁) ^ (2 * (𝒮.T τ).n + 1) ≤ N) (hε : 0 ≤ ε) (hC₂ : 0 ≤ C₂)
    (hlog : ∀ x ≥ (1 : ℝ), (1 + Real.log x) ^ C₀ ≤ C₂ * x ^ ε) (hCc : 1 ≤ Cc)
    (hCc' : max C₀ 0 * 2 ^ (2 * (𝒮.T τ).n) * √(max (C₀ * C₂) 0 *
      (volume (Metric.ball (0 : Y (𝒮.T τ).n) 1)).toReal * 4 ^ ε * η ^ (2 * (𝒮.T τ).n)) ≤ Cc)
    (con : K.Con h fun S => Cc * (c.t / Grid.size S) ^ ε) :
    ∃ (y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S)
      (k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)),
      (∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) 5 2) ∧
      (∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
        (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
          (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0
            (y S)) ∧
      (∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
        fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
          (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
            fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S)) ∧
      (∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos,
        (K.collation h con).coll.DE y k z = cellδ (𝒮.T τ) K.A K.grid.pos z) ∧
      (∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S,
        (K.collation h con).coll.JJ y k z S = y S (z S)) ∧
      ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S, ∃ v : Sub τ → ℂ,
        ∀ F, IsFormMap (K.Om S) G F → ((K.collation h con).contraction S).S (y S (z S)) = F v := by
  have hs := Φ.s_pos
  have hcl0 : 0 < (𝒮.T τ).cl := by linarith
  have hst : s ≤ c.t := hsr.trans hrt
  have hA₂ : 0 < (𝒮.T τ).A₂ := by linarith [h.one_le, h.le_A₂]
  have hdim (S : (Grid.nerve K.A).S) : Grid.dim S ≤ N :=
    (Nat.sub_le _ _).trans (Nat.cast_le.1 ((K.grid.card_le hc hc'.le S).trans hN))
  have hGn (S : (Grid.nerve K.A).S) (hS : Grid.IsBottom S) (S₀) :=
    K.normOn_G_le h hc hcl hD.coordinates (div_pos Φ.cτ_pos hcl0) (hD.w_ge hs Φ.cτ_pos hcl) hθm hθ
      hdim hst hη le_rfl hε (Ca := fun _ => C₀ * C₂)
      (fun a _ D' hD' _ s' ⟨y, hy, hs'⟩ _ _ S => by
        have h1 := hD.small y (hD' hy)
        rw [le_div_iff₀' hA₂] at h1
        have h2 : 𝒮.sHat τ c Rτ y ≤ s := max_le h1 (by
          have := hD.lower
          nlinarith [h.one_le, h.le_A₂])
        have h3 : 0 < 𝒮.sHat τ c Rτ y := hRτ.trans_le (le_max_right _ _)
        subst hs'
        exact Φ.normOn_sq_le hr hrt hε hC₂ hlog hD' h3 (h2.trans hsr) S) hS S₀
  have hG := Φ.rep.mono (g' := fun y => 𝒮.sHat τ c Rτ y / 4) Φ.Yp_le (fun y => hRz.trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))) le_rfl
  obtain ⟨g1, g2, g3⟩ := K.good_forms h hst (Real.sqrt_nonneg _) hG hGn hCc'
  have hL (S : (Grid.nerve K.A).S) : 1 ≤ Cc * (c.t / Grid.size S) ^ ε := by
    have h1 : 1 ≤ c.t / Grid.size S :=
      (_root_.one_le_div (K.size_pos S)).2 ((K.size_le_s S).trans hst)
    nlinarith [Real.one_le_rpow h1 hε]
  exact K.exists_change con hL g1 hG g2 g3

/-- **Step 2, all zeros double** (Section 19.7): Theorem 19.1 from Step 0, the contraction modulo
`𝒦`, the bounds (e:four) and the forms `G_S` of Theorem 10.1. -/
theorem caseResult_double {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {τ : 𝒮.Ty}
    (hdim : finrank ℝ E = 4 * ((𝒮.T τ).n + (𝒮.T τ).δ)) (hk : (𝒮.T τ).kind = .double)
    (constants : 𝒮.Constants) (gradients : 𝒮.Gradients) (lipschitz : 𝒮.Lipschitz)
    (region : 𝒮.Region) (topology : 𝒮.Topology) (cells : ∀ R, 𝒮.KnownBelow R τ → 𝒮.CellsExist τ)
    (quot : QuotientStep (𝒮.T τ)) (four : 𝒮.FourBoundsStep τ) (double : 𝒮.DoubleZeros o) :
    𝒮.CaseResult τ := by
  intro R hR
  have hk' : (𝒮.T τ).kind ≠ .regular := by rw [hk]; decide
  obtain ⟨-, -, hcp, hcτ, hcl, -, k6⟩ := constants τ
  obtain ⟨A₀, ct, B, hB, η, hη, -, a, ha, c₁, hc₁, hc₁', θ₁, hθ₁, C₁, R₀, hst⟩ :=
    exists_start hk' constants lipschitz region topology (cells R hR) one_pos
  obtain ⟨Cf, hCf, hfour⟩ := four η a c₁ θ₁ C₁ A₀ ct 5 2 hc₁ hc₁'
  obtain ⟨Kq, hKq, hquot⟩ := quot.exists_bound hc₁ hc₁'
  obtain ⟨C₀, Cy, CL, Rz, R₁, hC₀, hCy, hCL, hforms⟩ :=
    double.exists_formData ho hdim hk constants gradients lipschitz region
  refine ⟨max (max R₀ R₁) 1, fun Rτ hRτ ε hε => ?_⟩
  have hRτ0 : R₀ ≤ Rτ := ((le_max_left _ _).trans (le_max_left _ _)).trans hRτ
  have hRτ1 : R₁ ≤ Rτ := ((le_max_right _ _).trans (le_max_left _ _)).trans hRτ
  have hRτ2 : 1 ≤ Rτ := (le_max_right _ _).trans hRτ
  obtain ⟨hRz, hforms⟩ := hforms Rτ hRτ1
  -- the choice of `ε₁`
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hε'1 : min ε 1 ≤ 1 := min_le_right _ _
  have hCf0 : 0 < Cf := by linarith
  have hP : 0 < Cf * (2 + Kq) := by positivity
  set ε₁ := min ε 1 / (8 * (Cf * (2 + Kq))) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have he : ε₁ * (Cf * (2 + Kq)) = min ε 1 / 8 := by rw [hε₁]; field_simp
  set η₀ := Cf * ε₁ with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  have hη₀K : 0 ≤ Kq * η₀ := by positivity
  have hη₀1 : 2 * η₀ + Kq * η₀ = min ε 1 / 8 := by rw [← he, hη₀]; ring
  have hε₁1 : ε₁ ≤ η₀ := le_mul_of_one_le_left hε₁0.le hCf
  -- the constants
  obtain ⟨Cq, hquot⟩ := hquot η₀ hη₀0
  obtain ⟨C₂, hC₂, hlog⟩ := exists_log_pow_le C₀ ε₁ (by linarith) hε₁0
  obtain ⟨C, hst⟩ := hst Rτ hRτ0 ε₁ hε₁0
  set N := ⌈(10 / c₁) ^ (2 * (𝒮.T τ).n + 1)⌉₊ with hN
  have hcl0 : 0 < (𝒮.T τ).cl := by linarith
  set BG := √(max (C₀ * C₂) 0 * (volume (Metric.ball (0 : Y (𝒮.T τ).n) 1)).toReal * 4 ^ ε₁ *
    η ^ (2 * (𝒮.T τ).n)) with hBG
  set Cc := max (max C 2) (max C₀ 0 * 2 ^ (2 * (𝒮.T τ).n) * BG) with hCc
  have hCc2 : 2 ≤ Cc := (le_max_right _ _).trans (le_max_left _ _)
  set Cq' := max Cq 0 with hCq'
  have hCq0 : 0 ≤ Cq' := le_max_right _ _
  have hdl := polyBdd_doubleLoss (E := E) (n := (𝒮.T τ).n) (C₀ := C₀) (Cy := Cy)
    (r₀ := (𝒮.T τ).cτ / 2) (CL := CL) (a₀ := c₁ / (4 * (𝒮.T τ).cl)) (by linarith) hCy
      (by positivity) hCL
  have hP0 : 0 ≤ 5 * (1 + 2 ^ (2 * (𝒮.T τ).n)) * C₀ := by positivity
  obtain ⟨C', hC'⟩ := exists_double_loss_le hdl (Kq := Kq) (Cq := Cq') (C := Cc) hCf hKq hCq0 hB
    (one_le_two.trans hCc2) hε' hε₁0 hP0 (by linarith)
  refine ⟨max C' 0, fun c hc D s θ hθ hD => ?_⟩
  -- the cells, the forms and the change of `j`
  have h := hst c hc D s θ hθ hD
  obtain ⟨hr, hrt, -⟩ := k6 c hc
  obtain ⟨K⟩ := h.cells
  have hb := h.base
  have hs := h.s_pos
  have hst' : s ≤ c.t := (_root_.one_le_div hs).1 h.one_le
  have hsr : s ≤ c.r := h.adm.upper.trans (by nlinarith)
  obtain ⟨con⟩ := K.exists_con hb (h.con K) (hr.le.trans hrt)
    ((le_max_left C 2).trans (le_max_left _ (max C₀ 0 * 2 ^ (2 * (𝒮.T τ).n) * BG)))
  set X := c.t / s with hX
  have hX1 : 1 ≤ X := h.one_le
  have hθ6 : 1 / 6 ≤ θ / 2 := by rcases hθ with rfl | rfl <;> norm_num
  have hθ1 : θ / 2 ≤ 1 := by rcases hθ with rfl | rfl <;> norm_num
  obtain ⟨G, g, Φ⟩ := hforms c hc D s (θ / 2) (by linarith) hθ1 h.adm
  obtain ⟨y, k, hyk, hyd, hkd, hDK, hJ, hS⟩ := Φ.exists_change h.adm K hb hr hrt hsr (by linarith)
    hRz hη.le hc₁ hc₁' hcl (by norm_num) hθ6 (Nat.le_ceil _) hε₁0.le hC₂.le hlog (by linarith)
    (le_max_right (max C 2) _) con
  have hF := hfour Cc hCc2 ε₁ hε₁0 (by linarith) K hb hs hrt hcp con y k hyk
  have hΛ0 : 1 ≤ Cc * X ^ ε₁ := by nlinarith [Real.one_le_rpow hX1 hε₁0.le]
  have hΛle : Cc * X ^ ε₁ ≤ (Cc * X ^ ε₁) ^ Cf := by
    simpa using Real.rpow_le_rpow_of_exponent_le hΛ0 hCf
  set Λ := (Cc * X ^ ε₁) ^ Cf with hΛ
  have hΛ1 : 1 ≤ Λ := hΛ0.trans hΛle
  have hKK : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, (K.collation hb con).coll.DE y k z ∈
      cellK (𝒮.T τ) K.A K.grid.pos := fun z hz => by rw [hDK z hz]; exact cellδ_mem_cellK hz
  -- the quotient by `C(𝒦)`
  obtain ⟨r₁, r₂, hr₁, hr₁s, hr₂, hw, hρ⟩ := h.radii
  obtain ⟨pQ, jQ, kQ, hQ⟩ := Cells.exists_quotientMaps con hyk hyd hkd hKK hF hΛ1 hη₀0.le hquot
    hr₁ hr₁s hr₂ hw
  set ρ := r₂ / r₁ with hρ'
  have hρ1 : 1 ≤ ρ := (_root_.one_le_div hr₁).2 (hr₁s.trans hr₂)
  have hFle : Cq * ρ ^ Cq * Λ ^ Kq ≤ Cq' * ρ ^ Cq' * Λ ^ Kq :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hρ1 (le_max_left _ _)) (by positivity) hCq0) (by positivity)
  have hF0 : 0 ≤ Cq' * ρ ^ Cq' * Λ ^ Kq := by positivity
  -- the loss
  have hlog0 : 0 ≤ Real.log (c.t / c.r) := Real.log_nonneg ((_root_.one_le_div hr).2 hrt)
  have hlogle : Real.log (c.t / c.r) ≤ Real.log X :=
    Real.log_le_log (div_pos (hr.trans_le hrt) hr)
      (div_le_div_of_nonneg_left (hr.trans_le hrt).le hs hsr)
  refine h.pair ?_ ?_ (K.pairAt_double hb con hyk hyd hkd hF hF0 hΛ1 (by linarith) hη₀0.le hη₀K
    (by linarith) h.good_m h.good_p (hQ.mono hs hFle) (le_add_of_nonneg_left zero_le_one) hKK hJ hS
    (h.forms _) h.adm hcl0 hc₁ (by linarith) (by linarith) (hr.trans_le hrt) Φ (by linarith)
    (by linarith) hΛle)
  · positivity
  refine (hC' X hX1 ρ (by linarith) hρ _ (by linarith) (by linarith)).trans ?_
  refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
  exact Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _)

end Setting

end LeanBridge.Induction
