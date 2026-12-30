/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`, `part2-forms.tex`): **an example in which all the hypotheses hold together**.
The hypotheses are the propositions `Setting.Constants`, …, `Setting.DeepZeros` of `Statement.lean`.

*The values.* `M = ℝ⁴` with the flat metric, and one type of towers, with `𝒦 = 0`:
* kind `noK`, depth 0, `n = 0`, `δ = 1`, so `finrank = 4 = 4 (n + δ)`;
* `𝓔 = H^*(S³)`: degrees `0`, `3` with the exponents `e = 2`, `-1`, since the norms of `1` and of
  the volume form of `S³` on a shell of size `s` are `∼ s²` and `∼ s⁻¹`; `H^*(Bo) = 𝓔_{e ≥ 1} = H⁰`;
* `A₂ = 64`, `c₊ = 1/4`, `c_τ = 1`, `cl = 1`;
* the centres: `U = ℝ⁴`, `Y_x` a point, `s_P = |x|`, `σ_P` a constant `σ₀ ≥ 0`, `Ad = Y_x`,
  `|·|_pt = 0`, all `t ≥ r > 0`. (With `σ_P = 0` only, the part of `Covers` on bottom sets would be
  empty.)

*What is empty here.* `RegularCells`, `DoubleZeros` and `DeepZeros`: there is no type of the kind in
question. Because of `n = 0` all boxes are trivial, and `Covers` holds without followers (`m = 0`).

*The proof.* Shells have the cohomology of `ℝ⁴ ∖ {0}`, balls that of `ℝ⁴`
(`Geomlib.Hodge.Shell`). For the size 1 a contraction exists by Hodge theory. For the size `s` it is
carried over by the unitary dilation `(D_s u) (x) = s² u (s x)` (`Geomlib.Hodge.Dilation`), which
satisfies `d D_s = s D_s d` and multiplies the classes of degree `l` by `s ^ (2 - l)`; these are the
exponents `n + e` of (e:rule).

* `exists_hasContraction`: contractions with degrees for pairs `closure O₋ ⊂ O₊`, on any manifold.
* `Example.dil`, `d_dil`, `classOf_dil`: the dilation, `d`, and classes. `Example.dilate`: a
  contraction of size 1 gives one of size `s`, with the same loss.
* `Example.sameDR_shell`, `sameDR_ball`, `bijective_κP`, `bijective_κT`: the cohomology.
* `Example.S4`: the setting; `Example.constants`, …, `Example.deepZeros`: the ten inputs.
* `exists_setting_hypotheses`: all hypotheses of Theorem 19.1.
* `exists_admissible`: the type is not regular, and there are admissible boxes, for every core size.
-/
import LeanBridge.CollationExample
import LeanBridge.Induction.Assembly
import Geomlib.Hodge.Dilation
import Geomlib.Hodge.Shell

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation

/-! ### Contractions with degrees, of size 1 -/

section general

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem extComp_eq_zero {O : Opens M} {l : ℤ} {u : aForms I ℂ ℂ O} (hu : IsOfDegree l u) {n : ℕ}
    (hn : (n : ℤ) ≠ l) : extComp ℂ ℂ O n u = 0 := by
  have h1 : comp O n u = 0 := by
    by_cases h : n < finrank ℝ E + 1
    · exact (comp_coe u ⟨n, h⟩).trans (hu _ hn)
    · exact dite_eq_right h
  exact (congrArg (LpForm.extendZero ℂ O.isOpen.measurableSet) h1).trans (map_zero _)

/-- **A pair `O₋ ⊂ O₊` with `closure O₋ ⊂ O₊` compact and `H^*(O₊) = H^*(O₋)` has a contraction with
degrees of size 1.** The maps are those of `Collation.exists_pairContraction`. -/
theorem exists_hasContraction {Om Op : Opens M} (h : Om ≤ Op)
    (hc : IsCompact (closure (Om : Set M))) (hcl : closure (Om : Set M) ⊆ Op)
    (hb : Function.Bijective (resDR I ℂ ℂ h)) {B : Type*} [Fintype B]
    {κ : DR I ℂ ℂ Om →ₗ[ℂ] (B → ℂ)} (hκ : Function.Bijective κ) {deg : B → ℕ}
    (hdeg : ∀ z b, (∀ m : Fin (finrank ℝ E + 1), (m : ℕ) = deg b → z m = 0) → κ z b = 0)
    (a : B → ℤ) : ∃ L, 0 ≤ L ∧ HasContraction I Om Op κ deg a 1 L := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hK1, hK2⟩ := exists_compact_between hc Op.isOpen hcl
  obtain ⟨c⟩ := LpForm.nonempty_contraction (F := ℂ) (𝕜 := ℂ) (I := I)
    (isLocallyHaarOn_riemannianVolume (M := M)) Om.isOpen (isOpen_interior (s := K)) Op.isOpen hc
    hK1 (hK.closure_of_subset interior_subset)
    ((closure_minimal interior_subset hK.isClosed).trans hK2)
  let η := (LinearEquiv.ofBijective _ hb).trans (LinearEquiv.ofBijective κ hκ)
  let Φ : Rep c ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.ofBijective _ (repClass_bijective c h hb η)
  have hΦ (y : Rep c) : Φ y = κ (classOf I ℂ ℂ Om (repForm c y)) :=
    congrArg κ ((LinearEquiv.ofBijective _ hb).apply_symm_apply (classOf I ℂ ℂ Om (repForm c y)))
  have hform (y : Rep c) (m : Fin (finrank ℝ E + 1)) (hm : y m = 0) : (repForm c y).1.1 m = 0 :=
    (congrArg (fun z : c.N m => rst ℂ Om m z.1) hm).trans (map_zero _)
  -- the coordinate `b` of `y` depends on the component of the degree `deg b` only
  have hΦ0 (y : Rep c) (b : B) (hy : ∀ m : Fin (finrank ℝ E + 1), (m : ℕ) = deg b → y m = 0) :
      Φ y b = 0 := by
    rw [hΦ]
    refine hdeg _ b fun m hm => (cls_eq_zero_iff _).2 ?_
    rw [hform y m (hy m hm)]
    refine LpForm.mem_locExact_of_ae_eq_zero isLocallyHaarOn_riemannianVolume (subset_univ _) ?_
    exact (ae_restrict_iff' Om.isOpen.measurableSet).1 LpForm.coeFn_zero
  let Φc := LinearMap.toContinuousLinearMap Φ.toLinearMap
  let j : (B → ℂ) →ₗ[ℂ] aForms I ℂ ℂ Om :=
    (LinearMap.ker (cx I ℂ ℂ Om).d).subtype ∘ₗ repForm c ∘ₗ Φ.symm.toLinearMap
  let jc := LinearMap.toContinuousLinearMap j
  obtain ⟨Cp, hCp, hp⟩ := exists_norm_projRep_le c
  obtain ⟨Ck, hCk, hk⟩ := exists_norm_htpyRep_le c
  have hnrm (u : aForms I ℂ ℂ Op) : ‖u‖ + ‖(cx I ℂ ℂ Op).d u‖ = (cx I ℂ ℂ Op).nrm 1 u := by
    rw [LeanCore.FormCx.nrm, one_mul]
  have hrule (x : B → ℂ) : ruleNorm a 1 x = ∑ b, ‖x b‖ := by
    simp only [ruleNorm, one_zpow, one_mul]
  have h0 (u : aForms I ℂ ℂ Op) := nrm_nonneg zero_le_one u
  refine ⟨max (Fintype.card B * (‖Φc‖ * Cp)) (max ‖jc‖ Ck), (norm_nonneg _).trans
    ((le_max_left _ _).trans (le_max_right _ _)), h, ⟨{
      p := Φ.toLinearMap ∘ₗ projRep c
      j := j
      k := htpyRep c
      j_closed := fun x => (repForm c (Φ.symm x)).2
      j_class := fun x => (hΦ (Φ.symm x)).symm.trans (Φ.apply_symm_apply x)
      homotopy := fun u => ?_
      p_degree := fun l u hu b hb => hΦ0 _ b fun m hm => Subtype.ext ?_
      j_degree := fun l x hx m hm => hform _ m ?_
      k_degree := fun l u hu m hm => ?_
      p_le := fun u => ?_
      j_le := fun x => ?_
      k_le := fun u => ?_ }⟩⟩
  · refine Eq.trans ?_ (htpyRep_eq c h u)
    exact congrArg (fun x => (formSheaf I ℂ ℂ).res h u - (repForm c x).1)
      (Φ.symm_apply_apply (projRep c u))
  · have h1 : ((m : ℕ) : ℤ) ≠ l := by rw [hm]; exact hb
    have h2 : IsOfDegree (l + 1) ((cx I ℂ ℂ Op).d u) := (formGrading I ℂ ℂ).d Op l u hu
    refine (congrArg (c.p m) (Prod.ext (extComp_eq_zero hu h1) (extComp_eq_zero h2 ?_))).trans
      (map_zero _)
    push_cast
    omega
  · -- the part of `Φ⁻¹ x` in the degree `l` has the same coordinates
    set y := Φ.symm x with hy
    classical
    let y' : Rep c := fun m => if (m : ℤ) = l then y m else 0
    have h1 : Φ y' = Φ y := by
      funext b
      by_cases hb : (deg b : ℤ) = l
      · refine sub_eq_zero.1 ((congrFun (map_sub Φ y' y) b).symm.trans (hΦ0 _ b fun m hm => ?_))
        exact sub_eq_zero.2 (ite_eq_left (by rw [hm]; exact hb))
      · rw [hΦ0 y' b fun m hm => ite_eq_right (by rw [hm]; exact hb), hy, Φ.apply_symm_apply,
          hx b hb]
    exact (congrFun (Φ.injective h1) m).symm.trans (ite_eq_right hm)
  · have h2 : IsOfDegree (l + 1) ((cx I ℂ ℂ Op).d u) := (formGrading I ℂ ℂ).d Op l u hu
    refine (congrArg (fun v => rst ℂ Om m (c.κ m v)) (Prod.ext (extComp_eq_zero hu ?_)
      (extComp_eq_zero h2 ?_))).trans ((congrArg _ (map_zero _)).trans (map_zero _))
    all_goals push_cast; omega
  · rw [hrule]
    have h1 := (Φc.le_opNorm (projRep c u)).trans (mul_le_mul_of_nonneg_left (hp u) (norm_nonneg _))
    rw [hnrm] at h1
    refine ((Finset.sum_le_card_nsmul _ _ _ fun b _ => (norm_le_pi_norm _ b).trans h1).trans_eq
      ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 u))
    rw [nsmul_eq_mul, Finset.card_univ]
    ring
  · refine (jc.le_opNorm x).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) ?_
      (norm_nonneg _) ((norm_nonneg _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    rw [hrule]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun b =>
      Finset.single_le_sum (f := fun b => ‖x b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  · have h1 := hk u
    rw [hnrm] at h1
    rw [mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (h0 u))

end general

/-! ### Dilations of `ℝ⁴` -/

namespace Example

/-- The manifold of the example. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

local notation "𝓘₄" => 𝓘(ℝ, R4)
local notation "ν" => riemannianVolume 𝓘(ℝ, R4) R4

theorem finrank_R4 : finrank ℝ R4 = 4 := finrank_euclideanSpace_fin

section dilation

variable {s : ℝ} {O O' : Opens R4} {n : ℕ}

/-- **The unitary dilation** `D_s : 𝒜(O') → 𝒜(O)`, `(D_s u) (x) = s² u (s x)`, `O = s⁻¹ O'`. -/
noncomputable def dil (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') :
    aForms 𝓘₄ ℂ ℂ O' →ₗ[ℂ] aForms 𝓘₄ ℂ ℂ O where
  toFun u := ⟨WithLp.toLp 2 fun m => LpForm.dilation ℂ m ℂ hs h (u.1 m), fun m =>
    mem_domain (LpForm.mhasWeakExtDeriv_dilation hs h O.isOpen (exists_deriv u m).choose_spec)⟩
  map_add' _ _ := aForms.ext_iff'.2 fun m => (LpForm.dilation ℂ m ℂ hs h).map_add _ _
  map_smul' c _ := aForms.ext_iff'.2 fun m => (LpForm.dilation ℂ m ℂ hs h).map_smul c _

theorem norm_dil (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') (u : aForms 𝓘₄ ℂ ℂ O') :
    ‖dil hs h u‖ = ‖u‖ := by
  refine (PiLp.norm_eq_of_L2 _).trans (Eq.trans ?_ (PiLp.norm_eq_of_L2 u.1).symm)
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun m _ =>
    congrArg (· ^ 2) ((LpForm.dilation ℂ m ℂ hs h).norm_map (u.1 m)))

theorem d_dil (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') (u : aForms 𝓘₄ ℂ ℂ O') :
    (cx 𝓘₄ ℂ ℂ O).d (dil hs h u) = (s : ℂ) • dil hs h ((cx 𝓘₄ ℂ ℂ O').d u) := by
  refine aForms.ext_cases ?_ fun k => ?_
  · exact ((congrArg _ (map_zero (LpForm.dilation ℂ 0 ℂ hs h))).trans (smul_zero (s : ℂ))).symm
  · exact d_succ_eq (u := dil hs h u) (k := k)
      (LpForm.mhasWeakExtDeriv_dilation hs h O.isOpen (hasDeriv u k))

theorem dil_dil (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') (h' : ∀ x, x ∈ O' ↔ s⁻¹ • x ∈ O)
    (u : aForms 𝓘₄ ℂ ℂ O) : dil hs h (dil (inv_pos.2 hs) h' u) = u :=
  aForms.ext_iff'.2 fun m => LpForm.dilation_dilation_inv hs h h' (u.1 m)

theorem isOfDegree_dil (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') {l : ℤ}
    {u : aForms 𝓘₄ ℂ ℂ O'} (hu : IsOfDegree l u) : IsOfDegree l (dil hs h u) :=
  fun m hm => (congrArg (LpForm.dilation ℂ m ℂ hs h) (hu m hm)).trans (map_zero _)

theorem dil_res (hs : 0 < s) {Om Op Om' Op' : Opens R4} (hm : ∀ x, x ∈ Om ↔ s • x ∈ Om')
    (hp : ∀ x, x ∈ Op ↔ s • x ∈ Op') (h : Om ≤ Op) (h' : Om' ≤ Op') (u : aForms 𝓘₄ ℂ ℂ Op') :
    dil hs hm ((formSheaf 𝓘₄ ℂ ℂ).res h' u) = (formSheaf 𝓘₄ ℂ ℂ).res h (dil hs hp u) := by
  refine aForms.ext_iff'.2 fun m => LpForm.ext ?_
  filter_upwards [LpForm.coeFn_dilation (𝕜 := ℂ) hs hm (((formSheaf 𝓘₄ ℂ ℂ).res h' u).1 m),
    ae_const_smul_restrict hs hm
      (LpForm.coeFn_ofMeasureLE ℂ (Measure.restrict_mono h' le_rfl) (u.1 m)),
    LpForm.coeFn_ofMeasureLE ℂ (Measure.restrict_mono h le_rfl) ((dil hs hp u).1 m),
    ae_restrict_mono h (LpForm.coeFn_dilation (𝕜 := ℂ) hs hp (u.1 m))] with x h1 h2 h3 h4
  exact h1.trans ((congrArg (√(s ^ finrank ℝ R4) • ·) h2).trans (h3.trans h4).symm)

theorem cls_eq_iff {u v : Form 𝓘₄ R4 ℂ n} (hu : u ∈ LpForm.locClosed 𝓘₄ ℂ n (ν) ℂ O.isOpen)
    (hv : v ∈ LpForm.locClosed 𝓘₄ ℂ n (ν) ℂ O.isOpen) :
    cls O u hu = cls O v hv ↔ u - v ∈ LpForm.locExact 𝓘₄ ℂ (ν) ℂ O.isOpen n := by
  rw [← cls_eq_zero_iff (sub_mem hu hv), ← add_eq_right (b := cls O v hv), ← cls_add]
  simp only [sub_add_cancel]

/-- **The class of `D_s u`**: if `u` is the restriction of the class `w` on `Q`, then in the degree
`m` the class of `D_s u` is the restriction of `s ^ (2 - m) w`. -/
theorem classOf_dil (hs : 0 < s) (h : ∀ x, x ∈ O ↔ s • x ∈ O') {Q : Opens R4}
    (hQ : ∀ r : ℝ, 0 < r → ∀ x ∈ Q, r • x ∈ Q) (hO : O ≤ Q) (hO' : O' ≤ Q) {u : aForms 𝓘₄ ℂ ℂ O'}
    (hu : (cx 𝓘₄ ℂ ℂ O').d u = 0) (hu' : (cx 𝓘₄ ℂ ℂ O).d (dil hs h u) = 0) (w : DR 𝓘₄ ℂ ℂ Q)
    (hw : resDR 𝓘₄ ℂ ℂ hO' w = classOf 𝓘₄ ℂ ℂ O' ⟨u, hu⟩) (m : Fin (finrank ℝ R4 + 1)) :
    classOf 𝓘₄ ℂ ℂ O ⟨dil hs h u, hu'⟩ m =
      ((s : ℂ) ^ (2 - (m : ℤ))) • resDR 𝓘₄ ℂ ℂ hO w m := by
  obtain ⟨ω, hω⟩ := DeRhamCohomologyOn.mk_surjective (w m)
  have hc := closedForms_le_locClosed isLocallyHaarOn_riemannianVolume (subset_univ _) Q.isOpen ω.2
  have hwm : w m = cls Q ω.1 hc := hω.symm.trans (mk_eq_cls ω)
  have h1 : cls O' (u.1 m : Form 𝓘₄ R4 ℂ m) (mem_locClosed hu m) = cls O' ω.1 _ :=
    (congrFun hw m).symm.trans ((congrArg _ hwm).trans (restrict_cls hc hO'))
  have h2 := LpForm.dilation_sub_mem_locExact (hO := O.isOpen) hs h hQ hO hc (u.1 m)
    ((cls_eq_iff _ _).1 h1)
  have h3 (k : ℕ) : ((√(s ^ finrank ℝ R4) * (s ^ k)⁻¹ : ℝ) : ℂ) = (s : ℂ) ^ (2 - (k : ℤ)) := by
    rw [finrank_R4, Real.sqrt_pow_four_mul_inv hs, Complex.ofReal_zpow]
  have h4 := LpForm.locClosed_mono O.isOpen hO hc
  refine ((cls_eq_iff (mem_locClosed hu' m) (Submodule.smul_mem _ _ h4)).2 h2).trans ?_
  refine (cls_smul h4 _).trans (congrArg₂ (· • ·) (h3 m) ?_)
  exact (restrict_cls hc hO).symm.trans (congrArg _ hwm).symm

end dilation

/-! ### Coordinates of classes; the contractions of all sizes -/

section coordinates

variable {s L : ℝ} {O Q : Opens R4} {B : Type*} {deg : B → ℕ} {κ : DR 𝓘₄ ℂ ℂ Q →ₗ[ℂ] (B → ℂ)}

/-- `O ⊆ Q`, and the restriction `H^m(Q) → H^m(O)` is bijective in every degree. -/
def SameDR (O Q : Opens R4) : Prop := ∃ h : O ≤ Q, ∀ m : Fin (finrank ℝ R4 + 1),
  Function.Bijective (DeRhamCohomologyOn.restrict (I := 𝓘₄) (F := ℂ) (n := m) (𝕜 := ℂ)
    (hV := Q.isOpen) (hU := O.isOpen) h)

theorem SameDR.bijective (h : SameDR O Q) : Function.Bijective (resDR 𝓘₄ ℂ ℂ h.1) :=
  ⟨fun _ _ hx => funext fun m => (h.2 m).1 (congrFun hx m), fun z =>
    ⟨fun m => ((h.2 m).2 (z m)).choose, funext fun m => ((h.2 m).2 (z m)).choose_spec⟩⟩

open Classical in
/-- The coordinates `κ` of the classes on `Q`, for the classes on `O`. For a set `O` without the
property `SameDR O Q` the value is `0`. -/
noncomputable def viaRes (κ : DR 𝓘₄ ℂ ℂ Q →ₗ[ℂ] (B → ℂ)) (O : Opens R4) :
    DR 𝓘₄ ℂ ℂ O →ₗ[ℂ] (B → ℂ) :=
  if h : SameDR O Q then κ ∘ₗ (LinearEquiv.ofBijective _ h.bijective).symm.toLinearMap else 0

theorem viaRes_res (h : SameDR O Q) (w : DR 𝓘₄ ℂ ℂ Q) :
    viaRes κ O (resDR 𝓘₄ ℂ ℂ h.1 w) = κ w := by
  rw [viaRes, dite_eq_left h]
  exact congrArg κ ((LinearEquiv.ofBijective _ h.bijective).symm_apply_apply w)

theorem bijective_viaRes (h : SameDR O Q) (hκ : Function.Bijective κ) :
    Function.Bijective (viaRes κ O) := by
  rw [viaRes, dite_eq_left h]
  exact hκ.comp (LinearEquiv.bijective _)

/-- The coordinate `b` depends on the component of the degree `deg b` only. -/
def Graded (deg : B → ℕ) {O : Opens R4} (κ : DR 𝓘₄ ℂ ℂ O →ₗ[ℂ] (B → ℂ)) : Prop :=
  ∀ z b, (∀ m : Fin (finrank ℝ R4 + 1), (m : ℕ) = deg b → z m = 0) → κ z b = 0

theorem Graded.viaRes (h : SameDR O Q) (hκ : Graded deg κ) : Graded deg (viaRes κ O) := by
  intro z b hz
  obtain ⟨w, rfl⟩ := h.bijective.2 z
  rw [viaRes_res h]
  exact hκ w b fun m hm => (h.2 m).1 ((hz m hm).trans (map_zero _).symm)

/-- The coordinates of the class of `D_s v`: this is the exponent `2 - deg b` in (e:rule). -/
theorem viaRes_dil (hs : 0 < s) {O' : Opens R4} (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (hQ : ∀ r : ℝ, 0 < r → ∀ x ∈ Q, r • x ∈ Q) (hO : SameDR O Q) (hO' : SameDR O' Q)
    (hκ : Graded deg κ) {v : aForms 𝓘₄ ℂ ℂ O'} (hv : (cx 𝓘₄ ℂ ℂ O').d v = 0)
    {v₀ : aForms 𝓘₄ ℂ ℂ O} (hv₀ : (cx 𝓘₄ ℂ ℂ O).d v₀ = 0) (hvv : dil hs h v = v₀) (b : B) :
    viaRes κ O (classOf 𝓘₄ ℂ ℂ O ⟨v₀, hv₀⟩) b =
      (s : ℂ) ^ (2 - (deg b : ℤ)) * viaRes κ O' (classOf 𝓘₄ ℂ ℂ O' ⟨v, hv⟩) b := by
  subst hvv
  obtain ⟨w, hw⟩ := hO'.bijective.2 (classOf 𝓘₄ ℂ ℂ O' ⟨v, hv⟩)
  obtain ⟨w', hw'⟩ := hO.bijective.2 (classOf 𝓘₄ ℂ ℂ O ⟨_, hv₀⟩)
  rw [← hw, ← hw', viaRes_res hO, viaRes_res hO']
  have h1 := hκ (w' - (s : ℂ) ^ (2 - (deg b : ℤ)) • w) b fun m hm => by
    refine sub_eq_zero.2 ((hO.2 m).1 ?_)
    refine (congrFun hw' m).trans ((classOf_dil hs h hQ hO.1 hO'.1 hv hv₀ w hw m).trans ?_)
    rw [show (2 : ℤ) - (m : ℕ) = 2 - deg b by rw [hm]]
    exact (map_smul (DeRhamCohomologyOn.restrict hO.1) _ (w m)).symm
  rw [map_sub, map_smul] at h1
  exact sub_eq_zero.1 h1

theorem nrm_dil (hs : 0 < s) {O' : Opens R4} (h : ∀ x, x ∈ O ↔ s • x ∈ O')
    (u : aForms 𝓘₄ ℂ ℂ O') : (cx 𝓘₄ ℂ ℂ O).nrm 1 (dil hs h u) = (cx 𝓘₄ ℂ ℂ O').nrm s u := by
  rw [LeanCore.FormCx.nrm, LeanCore.FormCx.nrm, d_dil, norm_smul, norm_dil, norm_dil, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hs.le]

variable [Fintype B]

/-- **A contraction of size 1 gives one of size `s` for the dilated pair, with the same loss**, if
the exponents in (e:rule) are `2 - deg b`. -/
theorem dilate (hs : 0 < s) (hQ : ∀ r : ℝ, 0 < r → ∀ x ∈ Q, r • x ∈ Q) (hκ : Graded deg κ)
    {a : B → ℤ} (ha : ∀ b, a b = 2 - deg b) {Om Op Om' Op' : Opens R4}
    (hm : ∀ x, x ∈ Om ↔ s • x ∈ Om') (hp : ∀ x, x ∈ Op ↔ s • x ∈ Op')
    (gm : SameDR Om Q) (gm' : SameDR Om' Q)
    (hc : HasContraction 𝓘₄ Om Op (viaRes κ Om) deg a 1 L) :
    HasContraction 𝓘₄ Om' Op' (viaRes κ Om') deg a s L := by
  obtain ⟨h, ⟨c⟩⟩ := hc
  have hm' (x : R4) : x ∈ Om' ↔ s⁻¹ • x ∈ Om := by rw [hm, smul_inv_smul₀ hs.ne']
  have h' : Om' ≤ Op' := fun x hx => by
    have h1 := (hp _).1 (h ((hm' x).1 hx))
    rwa [smul_inv_smul₀ hs.ne'] at h1
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let Ψ := dil (inv_pos.2 hs) hm'
  have hΨ (v) : dil hs hm (Ψ v) = v := dil_dil hs hm hm' v
  have hinj : Function.Injective (dil hs hm) := (injective_iff_map_eq_zero _).2 fun u hu =>
    norm_eq_zero.1 ((norm_dil hs hm u).symm.trans (by rw [hu, norm_zero]))
  let D (t : B → ℤ) : (B → ℂ) →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun b =>
    ((s : ℂ) ^ t b) • LinearMap.proj b
  have hD (t : B → ℤ) (x : B → ℂ) (b : B) : D t x b = (s : ℂ) ^ t b * x b := rfl
  have hDD (x : B → ℂ) : D a (D (-a) x) = x := funext fun b => by
    rw [hD, hD, ← mul_assoc, ← zpow_add₀ hsc, Pi.neg_apply, add_neg_cancel, zpow_zero, one_mul]
  have hnorm (k : ℤ) (z : ℂ) : ‖(s : ℂ) ^ k * z‖ = s ^ k * ‖z‖ := by
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hcl (x : B → ℂ) : (cx 𝓘₄ ℂ ℂ Om').d (Ψ (c.j (D a x))) = 0 := by
    rw [d_dil, c.j_closed, map_zero, smul_zero]
  refine ⟨h', ⟨{
    p := D (-a) ∘ₗ c.p ∘ₗ dil hs hp
    j := Ψ ∘ₗ c.j ∘ₗ D a
    k := (s : ℂ) • (Ψ ∘ₗ c.k ∘ₗ dil hs hp)
    j_closed := hcl
    j_class := fun x => funext fun b => ?_
    homotopy := fun u => hinj ?_
    p_degree := fun l u hu b hb => ?_
    j_degree := fun l x hx => isOfDegree_dil _ _ (c.j_degree l _ fun b hb => ?_)
    k_degree := fun l u hu m hm => ?_
    p_le := fun u => ?_
    j_le := fun x => ?_
    k_le := fun u => ?_ }⟩⟩
  · have h1 := viaRes_dil hs hm hQ gm gm' hκ (hcl x) (c.j_closed (D a x)) (hΨ _) b
    rw [c.j_class, hD, ha] at h1
    exact (mul_left_cancel₀ (zpow_ne_zero _ hsc) h1).symm
  · have h1 := c.homotopy (dil hs hp u)
    rw [d_dil, map_smul] at h1
    have h2 : dil hs hm ((cx 𝓘₄ ℂ ℂ Om').d ((s : ℂ) • Ψ (c.k (dil hs hp u)))) =
        (cx 𝓘₄ ℂ ℂ Om).d (c.k (dil hs hp u)) := by
      rw [map_smul, map_smul, ← d_dil, hΨ]
    rw [map_sub, map_add, dil_res hs hm hp h h']
    refine Eq.trans ?_ (h1.trans (congrArg₂ _ h2.symm ?_))
    · exact congrArg _ ((hΨ _).trans (congrArg c.j (hDD _)))
    · exact ((map_smul (dil hs hm) (s : ℂ) _).trans (congrArg _ (hΨ _))).symm
  · exact (congrArg _ (c.p_degree l _ (isOfDegree_dil hs hp hu) b hb)).trans (mul_zero _)
  · rw [hD, hx b hb, mul_zero]
  · exact (congrArg ((s : ℂ) • ·) (isOfDegree_dil _ _
      (c.k_degree l _ (isOfDegree_dil hs hp hu)) m hm)).trans (smul_zero _)
  · have h1 := c.p_le (dil hs hp u)
    rw [nrm_dil] at h1
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [one_zpow, one_mul]
    refine (congrArg (s ^ a b * ·) (hnorm _ _)).trans ?_
    rw [← mul_assoc, ← zpow_add₀ hs.ne', Pi.neg_apply, add_neg_cancel, zpow_zero, one_mul]
    rfl
  · refine (norm_dil _ _ _).trans_le ((c.j_le _).trans_eq (congrArg _ ?_))
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [one_zpow, one_mul]
    exact hnorm _ _
  · have h1 := c.k_le (dil hs hp u)
    rw [nrm_dil, mul_one] at h1
    refine (norm_smul (s : ℂ) _).trans_le ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le, mul_comm L s, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_dil _ _ _).trans_le h1) hs.le

end coordinates

/-! ### The cohomology of shells and balls -/

section cohomology

variable {O Q : Opens R4}

/-- `ℝ⁴ ∖ {0}`. -/
def P4 : Opens R4 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

theorem mem_P4 {x : R4} : x ∈ P4 ↔ x ≠ 0 := Iff.rfl

theorem sameDR_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hO : ∀ x, x ∈ O ↔ a < ‖x‖ ∧ ‖x‖ < b) : SameDR O P4 := by
  have h1 (x : R4) (hx : x ∈ O) : x ≠ 0 := norm_pos_iff.1 (ha.trans_lt ((hO x).1 hx).1)
  exact ⟨h1, fun m => DeRhamCohomologyOn.bijective_restrict_radial (convex_Ioo a b)
    (r₀ := (a + b) / 2) (by linarith) ⟨by linarith, by linarith⟩
    (fun x => ⟨fun hx => ⟨h1 x hx, (hO x).1 hx⟩, fun hx => (hO x).2 hx.2⟩) h1⟩

theorem sameDR_ball {b : ℝ} (hb : 0 < b) (hO : ∀ x, x ∈ O ↔ ‖x‖ < b) : SameDR O ⊤ := by
  have h1 : (O : Set R4) = Metric.ball 0 b := Set.ext fun x => (hO x).trans (by simp)
  have h2 : StarConvex ℝ 0 (O : Set R4) := by
    rw [h1]
    exact (convex_ball 0 b).starConvex (Metric.mem_ball_self hb)
  exact ⟨le_top, fun m => DeRhamCohomologyOn.bijective_restrict_of_starConvex h2
    (starConvex_univ 0) ((hO 0).2 (by rwa [norm_zero])) (subset_univ _)⟩

/-- The degrees of the basis of `H^*(S³)`. -/
def dg : Fin 2 → ℕ := ![0, 3]

theorem finrank_P4 (b : Fin 2) :
    finrank ℂ (DeRhamCohomologyOn 𝓘₄ ℂ (dg b) ℂ P4.isOpen) = 1 := by
  refine (finrank_deRham_compl_zero_eq R4 ℂ ℂ (by rw [finrank_R4]; norm_num) (dg b)).trans ?_
  rw [finrank_R4, finrank_self]
  match b with
  | 0 => rfl
  | 1 => rfl

theorem dg_lt (b : Fin 2) : dg b < finrank ℝ R4 + 1 := by
  rw [finrank_R4]
  match b with
  | 0 => exact Nat.succ_pos 4
  | 1 => exact (by decide : 3 < 5)

/-- Isomorphisms `H⁰(ℝ⁴ ∖ {0}) = ℂ` and `H³(ℝ⁴ ∖ {0}) = ℂ`. -/
noncomputable def coordP (b : Fin 2) : DeRhamCohomologyOn 𝓘₄ ℂ (dg b) ℂ P4.isOpen ≃ₗ[ℂ] ℂ :=
  have : Module.Free ℂ (DeRhamCohomologyOn 𝓘₄ ℂ (dg b) ℂ P4.isOpen) := .of_divisionRing _ _
  have := Module.finite_of_finrank_eq_succ (finrank_P4 b)
  .ofFinrankEq _ ℂ ((finrank_P4 b).trans (finrank_self ℂ).symm)

/-- The coordinates on `H^*(ℝ⁴ ∖ {0}) = H⁰ ⊕ H³`. -/
noncomputable def κP : DR 𝓘₄ ℂ ℂ P4 →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi fun b =>
  (coordP b).toLinearMap ∘ₗ LinearMap.proj (⟨dg b, dg_lt b⟩ : Fin (finrank ℝ R4 + 1))

theorem κP_eq_zero_iff (z : DR 𝓘₄ ℂ ℂ P4) (b : Fin 2) :
    κP z b = 0 ↔ z ⟨dg b, dg_lt b⟩ = 0 := LinearEquiv.map_eq_zero_iff (coordP b)

theorem graded_κP : Graded dg κP := fun z b hz => (κP_eq_zero_iff z b).2 (hz _ rfl)

theorem bijective_κP : Function.Bijective κP := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => funext fun m => ?_
    by_cases h0 : (m : ℕ) = 0
    · obtain rfl : m = ⟨dg 0, dg_lt 0⟩ := Fin.ext h0
      exact (κP_eq_zero_iff z 0).1 (congrFun hz 0)
    by_cases h3 : (m : ℕ) = 3
    · obtain rfl : m = ⟨dg 1, dg_lt 1⟩ := Fin.ext h3
      exact (κP_eq_zero_iff z 1).1 (congrFun hz 1)
    · have := subsingleton_deRham_compl_zero R4 ℂ ℂ (k := m) (by rw [finrank_R4]; norm_num) h0
        fun h => h3 (Nat.succ_injective (h.trans finrank_R4))
      exact this.elim _ _
  · intro x
    let i (b : Fin 2) : Fin (finrank ℝ R4 + 1) := ⟨dg b, dg_lt b⟩
    have h1 : i 0 ≠ i 1 := fun h => absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 3)
    let z₀ : DR 𝓘₄ ℂ ℂ P4 := Pi.single (i 0) ((coordP 0).symm (x 0))
    let z₁ : DR 𝓘₄ ℂ ℂ P4 := Pi.single (i 1) ((coordP 1).symm (x 1))
    have h2 : (z₀ + z₁) (i 0) = (coordP 0).symm (x 0) :=
      (congrArg₂ (· + ·) (Pi.single_eq_same (i 0) _ : z₀ (i 0) = _)
        (Pi.single_eq_of_ne h1 _ : z₁ (i 0) = 0)).trans (add_zero _)
    have h3 : (z₀ + z₁) (i 1) = (coordP 1).symm (x 1) :=
      (congrArg₂ (· + ·) (Pi.single_eq_of_ne h1.symm _ : z₀ (i 1) = 0)
        (Pi.single_eq_same (i 1) _ : z₁ (i 1) = _)).trans (zero_add _)
    exact ⟨z₀ + z₁, funext (Fin.forall_fin_two.2
      ⟨(congrArg (coordP 0) h2).trans ((coordP 0).apply_symm_apply _),
        (congrArg (coordP 1) h3).trans ((coordP 1).apply_symm_apply _)⟩)⟩

theorem bijective_restrict_zero : Function.Bijective (DeRhamCohomologyOn.restrict (I := 𝓘₄)
    (F := ℂ) (n := 0) (𝕜 := ℂ) (hV := (⊤ : Opens R4).isOpen) (hU := P4.isOpen)
    (le_top : P4 ≤ ⊤)) :=
  DeRhamCohomologyOn.bijective_restrict_zero _ (isConnected_compl_singleton_of_one_lt_rank (by
    rw [← finrank_eq_rank, finrank_R4]; exact_mod_cast (by omega : 1 < 4)) 0) isPreconnected_univ

end cohomology

/-! ### The type, the centres, the setting -/

/-- **The type**: `𝒦 = 0`, `n = 0`, `δ = 1`, `𝓔 = H^*(S³)` with the exponents `e = 2, -1`. -/
noncomputable def T4 : TypeData where
  kind := .noK
  depth := 0
  n := 0
  δ := 1
  ι := Fin 2
  deg := dg
  e := ![2, -1]
  A₂ := 64
  cp := 1 / 4
  cτ := 1
  cl := 1

/-- **The centres**: `U = ℝ⁴`, `Y_x` is a point, `s_P = |x|`, and `σ_P` is a constant. -/
noncomputable def c4 (t r σ₀ : ℝ) : Centre T4.n R4 where
  t := t
  r := r
  U := ⊤
  y _ := 0
  sP x := ‖x‖
  σ _ := σ₀
  Ad := univ
  pt _ := 0
  continuousOn_y := continuousOn_const
  continuousOn_sP := continuous_norm.continuousOn

/-- The coordinates on `H^*(ℝ⁴) = H⁰`: those of the restriction to `ℝ⁴ ∖ {0}`. -/
noncomputable def κT : DR 𝓘₄ ℂ ℂ (⊤ : Opens R4) →ₗ[ℂ] (T4.Bo → ℂ) := LinearMap.pi
  (Sum.elim (fun i => LinearMap.proj i.1 ∘ₗ κP ∘ₗ resDR 𝓘₄ ℂ ℂ (le_top : P4 ≤ ⊤)) fun _ => 0)

/-- **The setting of the example**, with one type. -/
noncomputable def S4 : Setting 𝓘₄ R4 where
  Ty := Unit
  T _ := T4
  𝒵 _ := {c | ∃ t r σ₀ : ℝ, 0 < r ∧ r ≤ t ∧ 0 ≤ σ₀ ∧ c = c4 t r σ₀}
  coB _ c D s := viaRes κT (c.bo D s)
  coS _ c D s' s := viaRes κP (c.sh D s' s)

/-- The basis of `H^*(Bo)` has one element, of degree 0. -/
theorem bo_eq (b : T4.Bo) : ∃ h, b = .inl ⟨(0 : Fin 2), h⟩ := by
  obtain ⟨i, hi⟩ | ⟨-, h⟩ := b
  · match i, hi with
    | (0 : Fin 2), hi => exact ⟨hi, rfl⟩
    | (1 : Fin 2), hi => exact absurd hi (by decide : ¬ (1 : ℤ) ≤ -1)
  · exact absurd rfl h

theorem one_le_e : 1 ≤ T4.e (0 : Fin 2) := (by decide : (1 : ℤ) ≤ 2)

theorem κT_eq_zero_iff (z : DR 𝓘₄ ℂ ℂ (⊤ : Opens R4)) (b : T4.Bo) : κT z b = 0 ↔ z 0 = 0 := by
  obtain ⟨h, rfl⟩ := bo_eq b
  refine (κP_eq_zero_iff _ 0).trans
    ⟨fun h1 => bijective_restrict_zero.1 (h1.trans ?_), fun h1 => ?_⟩
  · exact (map_zero _).symm
  · exact (congrArg _ h1).trans (map_zero _)

theorem graded_κT : Graded T4.boDeg κT := fun z b hz => (κT_eq_zero_iff z b).2 (hz 0 (by
  obtain ⟨h, rfl⟩ := bo_eq b
  rfl))

theorem subsingleton_top {m : ℕ} (h0 : m ≠ 0) :
    Subsingleton (DeRhamCohomologyOn 𝓘₄ ℂ m ℂ (⊤ : Opens R4).isOpen) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact DeRhamCohomologyOn.subsingleton_of_starConvex isOpen_univ (starConvex_univ (0 : R4))

theorem bijective_κT : Function.Bijective κT := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => funext fun m => ?_
    by_cases h0 : (m : ℕ) = 0
    · obtain rfl : m = 0 := Fin.ext h0
      exact (κT_eq_zero_iff z (.inl ⟨(0 : Fin 2), one_le_e⟩)).1 (congrFun hz _)
    · have := subsingleton_top h0
      exact Subsingleton.elim _ _
  · intro x
    obtain ⟨z, hz⟩ := bijective_κP.2 fun _ => x (.inl ⟨(0 : Fin 2), one_le_e⟩)
    obtain ⟨y, hy⟩ := bijective_restrict_zero.2 (z 0)
    let w : DR 𝓘₄ ℂ ℂ (⊤ : Opens R4) := Pi.single 0 y
    have hw : w 0 = y := Pi.single_eq_same (0 : Fin (finrank ℝ R4 + 1)) _
    refine ⟨w, funext fun b => ?_⟩
    obtain ⟨h, rfl⟩ := bo_eq b
    refine Eq.trans ?_ (congrFun hz 0)
    refine congrArg (coordP 0) (Eq.trans ?_ hy)
    exact congrArg _ hw

/-- `H³(ℝ⁴) = 0`: the restriction to `ℝ⁴ ∖ {0}` has the coordinates `(κT, 0)`. -/
theorem κP_res (z : DR 𝓘₄ ℂ ℂ (⊤ : Opens R4)) (b : T4.ι) :
    κP (resDR 𝓘₄ ℂ ℂ (le_top : P4 ≤ ⊤) z) b =
      if hb : 1 ≤ T4.e b then κT z (.inl ⟨b, hb⟩) else 0 := by
  match b with
  | (0 : Fin 2) =>
    rw [dite_eq_left one_le_e]
    rfl
  | (1 : Fin 2) =>
    refine Eq.trans ?_ (dite_eq_right (by decide : ¬ (1 : ℤ) ≤ -1)).symm
    have := subsingleton_top (m := 3) (by decide)
    have h1 : z ⟨dg 1, dg_lt 1⟩ = 0 := this.elim _ _
    refine (κP_eq_zero_iff _ 1).2 ?_
    change DeRhamCohomologyOn.restrict (le_top : P4 ≤ ⊤) (z ⟨dg 1, dg_lt 1⟩) = 0
    rw [h1, map_zero]

/-! ### The contractions, uniformly in the size -/

theorem SameDR.bijective_res {Om Op Q : Opens R4} (gm : SameDR Om Q) (gp : SameDR Op Q)
    (h : Om ≤ Op) : Function.Bijective (resDR 𝓘₄ ℂ ℂ h) := by
  refine (Function.Bijective.of_comp_iff _ gp.bijective).1 ?_
  convert gm.bijective using 1
  exact funext fun w => resDR_resDR 𝓘₄ ℂ ℂ gp.1 h w

/-- `{x | a < |x| < b}`. -/
def shell (a b : ℝ) : Opens R4 :=
  ⟨{x | a < ‖x‖ ∧ ‖x‖ < b}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)⟩

/-- `{x | |x| < b}`. -/
def ball (b : ℝ) : Opens R4 := ⟨{x | ‖x‖ < b}, isOpen_lt continuous_norm continuous_const⟩

theorem shExp_eq (b : T4.ι) : T4.shExp b = 2 - T4.deg b := by
  match b with
  | (0 : Fin 2) => rfl
  | (1 : Fin 2) => rfl

theorem boExp_eq (b : T4.Bo) : T4.boExp b = 2 - T4.boDeg b := by
  obtain ⟨h, rfl⟩ := bo_eq b
  rfl

theorem mul_norm_iff {s : ℝ} (hs : 0 < s) (a : ℝ) (x : R4) :
    (a < ‖x‖ ↔ a * s < ‖s • x‖) ∧ (‖x‖ < a ↔ ‖s • x‖ < a * s) := by
  rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm a s]
  exact ⟨(mul_lt_mul_iff_right₀ hs).symm, (mul_lt_mul_iff_right₀ hs).symm⟩

/-- **Pairs of shells**: one constant for all sizes `s`. -/
theorem exists_shell_contraction {u₁ u₂ u₃ u₄ : ℝ} (h0 : 0 ≤ u₁) (h1 : u₁ < u₂) (h2 : u₂ < u₃)
    (h3 : u₃ < u₄) : ∃ L, 0 ≤ L ∧ ∀ s : ℝ, 0 < s → ∀ Om Op : Opens R4,
      (∀ x, x ∈ Om ↔ u₂ * s < ‖x‖ ∧ ‖x‖ < u₃ * s) → (∀ x, x ∈ Op ↔ u₁ * s < ‖x‖ ∧ ‖x‖ < u₄ * s) →
        HasContraction 𝓘₄ Om Op (viaRes κP Om) T4.deg T4.shExp s L := by
  have gm : SameDR (shell u₂ u₃) P4 := sameDR_shell (h0.trans h1.le) h2 fun _ => Iff.rfl
  have gp : SameDR (shell u₁ u₄) P4 := sameDR_shell h0 (h1.trans (h2.trans h3)) fun _ => Iff.rfl
  have h : shell u₂ u₃ ≤ shell u₁ u₄ := fun x hx => ⟨h1.trans hx.1, hx.2.trans h3⟩
  have hK : IsCompact (Metric.closedBall (0 : R4) u₃ ∩ {x | u₂ ≤ ‖x‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : ((shell u₂ u₃ : Opens R4) : Set R4) ⊆
      Metric.closedBall (0 : R4) u₃ ∩ {x | u₂ ≤ ‖x‖} := fun x hx =>
    ⟨mem_closedBall_zero_iff.2 hx.2.le, hx.1.le⟩
  obtain ⟨L, hL, hc⟩ := exists_hasContraction h (hK.closure_of_subset hsub)
    ((closure_minimal hsub hK.isClosed).trans fun x hx =>
      ⟨h1.trans_le hx.2, (mem_closedBall_zero_iff.1 hx.1).trans_lt h3⟩)
    (gm.bijective_res gp h) (bijective_viaRes gm bijective_κP) (graded_κP.viaRes gm) T4.shExp
  refine ⟨L, hL, fun s hs Om Op hm hp => dilate hs (fun r hr x hx => smul_ne_zero hr.ne' hx)
    graded_κP shExp_eq (fun x => ?_) (fun x => ?_) gm ?_ hc⟩
  · rw [hm, ← (mul_norm_iff hs _ x).1, ← (mul_norm_iff hs _ x).2]; rfl
  · rw [hp, ← (mul_norm_iff hs _ x).1, ← (mul_norm_iff hs _ x).2]; rfl
  · exact sameDR_shell (mul_nonneg (h0.trans h1.le) hs.le) (mul_lt_mul_of_pos_right h2 hs) hm

/-- **Pairs of balls**: one constant for all sizes `s`. -/
theorem exists_ball_contraction {u u' : ℝ} (h0 : 0 < u) (h1 : u < u') : ∃ L, 0 ≤ L ∧
    ∀ s : ℝ, 0 < s → ∀ Om Op : Opens R4, (∀ x, x ∈ Om ↔ ‖x‖ < u * s) →
      (∀ x, x ∈ Op ↔ ‖x‖ < u' * s) →
        HasContraction 𝓘₄ Om Op (viaRes κT Om) T4.boDeg T4.boExp s L := by
  have gm : SameDR (ball u) ⊤ := sameDR_ball h0 fun _ => Iff.rfl
  have gp : SameDR (ball u') ⊤ := sameDR_ball (h0.trans h1) fun _ => Iff.rfl
  have h : ball u ≤ ball u' := fun x hx => lt_trans hx h1
  have hsub : ((ball u : Opens R4) : Set R4) ⊆ Metric.closedBall (0 : R4) u :=
    fun x hx => mem_closedBall_zero_iff.2 (le_of_lt hx)
  obtain ⟨L, hL, hc⟩ := exists_hasContraction h ((isCompact_closedBall _ _).closure_of_subset hsub)
    ((closure_minimal hsub Metric.isClosed_closedBall).trans fun x hx =>
      (mem_closedBall_zero_iff.1 hx).trans_lt h1)
    (gm.bijective_res gp h) (bijective_viaRes gm bijective_κT) (graded_κT.viaRes gm) T4.boExp
  refine ⟨L, hL, fun s hs Om Op hm hp => dilate hs (fun _ _ _ _ => trivial) graded_κT boExp_eq
    (fun x => ?_) (fun x => ?_) gm (sameDR_ball (mul_pos h0 hs) hm) hc⟩
  · rw [hm, ← (mul_norm_iff hs _ x).2]; rfl
  · rw [hp, ← (mul_norm_iff hs _ x).2]; rfl

/-! ### The hypotheses -/

section hypotheses

variable {t r σ₀ s s' : ℝ} {D : Opens (Y T4.n)}

theorem mem_of_nonempty (hD : (D : Set (Y T4.n)).Nonempty) (y : Y T4.n) : y ∈ D := by
  obtain ⟨y', hy'⟩ := hD
  have : Subsingleton (Y T4.n) := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  exact Subsingleton.elim y' y ▸ hy'

theorem mem_bo_iff (hD : (D : Set (Y T4.n)).Nonempty) (x : R4) :
    x ∈ (c4 t r σ₀).bo D s ↔ ‖x‖ < s :=
  ⟨fun h => h.2.2, fun h => ⟨trivial, mem_of_nonempty hD _, h⟩⟩

theorem mem_sh_iff (hD : (D : Set (Y T4.n)).Nonempty) (x : R4) :
    x ∈ (c4 t r σ₀).sh D s' s ↔ s' < ‖x‖ ∧ ‖x‖ < s :=
  ⟨fun h => h.2.2, fun h => ⟨trivial, mem_of_nonempty hD _, h⟩⟩

theorem constants : S4.Constants := by
  refine fun _ => ⟨(by norm_num : (1 : ℝ) ≤ 64), (by norm_num : (0 : ℝ) < 1 / 4),
    (by norm_num : (1 / 4 : ℝ) ≤ 1), (one_pos : (0 : ℝ) < 1), (le_rfl : (1 : ℝ) ≤ 1),
    fun h => absurd h (by decide : Kind.noK ≠ .deep), ?_⟩
  rintro _ ⟨t, r, σ₀, h1, h2, -, rfl⟩
  exact ⟨h1, h2, convex_univ⟩

theorem gradients : S4.Gradients := by
  refine fun _ => ⟨1, 0, ?_⟩
  rintro _ ⟨t, r, σ₀, -, -, -, rfl⟩ -
  refine ⟨contMDiffOn_const, fun x hx => ?_, fun x _ => norm_nonneg x, fun x _ => ?_,
    fun x _ _ => ?_⟩
  · exact (contDiffAt_norm ℝ (norm_ne_zero_iff.1 hx.2)).contMDiffAt.contMDiffWithinAt
  · have h : mvfderiv 𝓘₄ (fun _ : R4 => (0 : Y T4.n)) x = 0 := mfderiv_const
    exact (congrArg norm h).trans_le (norm_zero.trans_le zero_le_one)
  · exact (lipschitzWith_one_norm (E := R4)).norm_mvfderiv_le (I := 𝓘₄) x

theorem lipschitz : S4.Lipschitz := by
  refine fun _ => ⟨0, 0, ?_⟩
  rintro _ ⟨t, r, σ₀, -, -, -, rfl⟩ -
  refine ⟨(LipschitzWith.const σ₀).lipschitzOnWith, fun u => ?_⟩
  have h : u = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u 0
  exact ((congrArg norm h).trans norm_zero).trans_le (mul_zero _).symm.le

theorem region : S4.Region := by
  refine fun _ => ⟨0, ?_⟩
  rintro _ ⟨t, r, σ₀, -, -, -, rfl⟩ - K - hK s -
  have h1 : {m : R4 | m ∈ (c4 t r σ₀).U ∧ (c4 t r σ₀).y m ∈ K ∧ (c4 t r σ₀).sP m ≤ s} =
      Metric.closedBall 0 s ∩ {_x : R4 | (0 : Y T4.n) ∈ K} :=
    Set.ext fun x => ⟨fun h => ⟨mem_closedBall_zero_iff.2 h.2.2, h.2.1⟩,
      fun h => ⟨trivial, h.2, mem_closedBall_zero_iff.1 h.1⟩⟩
  exact (congrArg IsCompact h1).mpr ((isCompact_closedBall _ _).inter_right isClosed_const)

theorem topology : S4.Topology := by
  refine ⟨1, le_rfl, fun _ => ⟨(by norm_num : (64 : ℝ) * 1 ≤ 64), 2,
    (by norm_num : (8 : ℝ) * (1 / 4) ≤ 2), ?_⟩⟩
  rintro _ ⟨t, r, σ₀, -, -, -, rfl⟩ D s hD
  have gB {D : Opens (Y T4.n)} {s : ℝ} (hD : (c4 t r σ₀).IsGood 1 2 D s) :
      SameDR ((c4 t r σ₀).bo D s) ⊤ := sameDR_ball hD.pos (mem_bo_iff hD.nonempty)
  have gS {D : Opens (Y T4.n)} {s s₂ : ℝ} (hD : (c4 t r σ₀).IsGood 1 2 D s) (h : s < s₂) :
      SameDR ((c4 t r σ₀).sh D s s₂) P4 := sameDR_shell hD.pos.le h (mem_sh_iff hD.nonempty)
  refine ⟨⟨bijective_viaRes (gB hD) bijective_κT, graded_κT.viaRes (gB hD),
    fun D' s' hD' h z => ?_⟩,
    fun _ s₂ hs₂ _ => ⟨bijective_viaRes (gS hD hs₂) bijective_κP, graded_κP.viaRes (gS hD hs₂),
      fun D' s' s₂' hD' hs₂' _ h z => ?_, fun D' s' hD' h z b => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := (gB hD').bijective.2 z
    refine (congrArg _ (resDR_resDR 𝓘₄ ℂ ℂ (gB hD').1 h w)).trans ?_
    exact (viaRes_res (gB hD) w).trans (viaRes_res (gB hD') w).symm
  · obtain ⟨w, rfl⟩ := (gS hD' hs₂').bijective.2 z
    refine (congrArg _ (resDR_resDR 𝓘₄ ℂ ℂ (gS hD' hs₂').1 h w)).trans ?_
    exact (viaRes_res (gS hD hs₂) w).trans (viaRes_res (gS hD' hs₂') w).symm
  · obtain ⟨w, rfl⟩ := (gB hD').bijective.2 z
    have h1 : resDR 𝓘₄ ℂ ℂ h (resDR 𝓘₄ ℂ ℂ (gB hD').1 w) =
        resDR 𝓘₄ ℂ ℂ (gS hD hs₂).1 (resDR 𝓘₄ ℂ ℂ (le_top : P4 ≤ ⊤) w) :=
      (resDR_resDR 𝓘₄ ℂ ℂ _ _ w).trans (resDR_resDR 𝓘₄ ℂ ℂ _ _ w).symm
    refine (congrFun ((congrArg _ h1).trans (viaRes_res (gS hD hs₂) _)) b).trans ?_
    refine (κP_res w b).trans ?_
    exact congrArg (fun x : T4.Bo → ℂ => if hb : 1 ≤ T4.e b then x (.inl ⟨b, hb⟩) else 0)
      (viaRes_res (gB hD') w).symm

theorem le_mul_rpow {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) : C ≤ C * L ^ C :=
  le_mul_of_one_le_right hC (Real.one_le_rpow hL hC)

/-- Without followers (`m = 0`): `Y_x` is a point, and the contractions are uniform in `s`. -/
theorem covers : S4.Covers := by
  refine fun R _ _ => ⟨1, one_pos, fun a ha u₁ u₂ u₃ u₄ h1 h12 h23 h34 _ => ?_⟩
  have h0 : 0 < u₁ := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨L₁, hL₁, H₁⟩ := exists_shell_contraction h0.le h12 h23 h34
  obtain ⟨L₂, hL₂, H₂⟩ := exists_ball_contraction (h0.trans (h12.trans h23)) h34
  refine ⟨∅, 1, 1, max L₁ L₂, fun _ h => absurd h (Finset.notMem_empty _), one_pos, ?_⟩
  rintro _ ⟨t, r, σ₀, -, -, -, rfl⟩ s hs - (Dm : Opens (Y T4.n)) (Dp : Opens (Y T4.n)) hD -
  have hs0 : 0 < s := one_pos.trans_le hs
  obtain ⟨y, hy⟩ := hD.inradius
  have hm : (Dm : Set (Y T4.n)).Nonempty := ⟨y, hy (Metric.mem_ball_self (mul_pos ha hs0))⟩
  have hp : (Dp : Set (Y T4.n)).Nonempty :=
    hm.mono ((Metric.self_subset_thickening (mul_pos ha hs0) _).trans hD.gap)
  have hC : 0 ≤ max L₁ L₂ := hL₁.trans (le_max_left _ _)
  refine ⟨⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun L hL _ => ?_⟩, fun _ => ⟨0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun L hL _ => ?_⟩⟩
  · exact (H₁ s hs0 _ _ (mem_sh_iff hm) (mem_sh_iff hp)).mono_loss hs0.le
      ((le_max_left _ _).trans (le_mul_rpow hC hL))
  · exact (H₂ s hs0 _ _ (mem_bo_iff hm) (mem_bo_iff hp)).mono_loss hs0.le
      ((le_max_right _ _).trans (le_mul_rpow hC hL))

theorem unitCores : S4.UnitCores := by
  refine fun _ _ => ⟨1, le_rfl, (by norm_num : 4 * 1 * (1 / 4 : ℝ) ≤ 1),
    (by norm_num : 3 * 1 ≤ (64 : ℝ)), fun R hR θ hθ _ ε hε => ?_⟩
  obtain ⟨L, hL, H⟩ := exists_ball_contraction one_pos (lt_add_of_pos_right 1 hθ)
  refine ⟨L, ?_⟩
  rintro _ ⟨t, r, σ₀, -, hrt, -, rfl⟩ hr D hD - - - -
  have hR0 : 0 < R := one_pos.trans_le hR
  have ht : 1 ≤ t := hR.trans ((one_mul R).symm.trans_le (hr.trans hrt))
  refine (H R hR0 _ _ (fun x => ?_) (mem_bo_iff
    (hD.mono (Metric.self_subset_thickening hθ _)))).mono_loss hR0.le
      (le_mul_of_one_le_right hL (Real.one_le_rpow ht hε.le))
  rw [one_mul]
  exact mem_bo_iff hD x

theorem regularCells : S4.RegularCells := fun _ h => absurd h (by decide : Kind.noK ≠ .regular)

theorem doubleZeros (o) : S4.DoubleZeros o := fun _ h => absurd h (by decide : Kind.noK ≠ .double)

theorem deepZeros : S4.DeepZeros := fun _ _ h => absurd h (by decide : Kind.noK ≠ .deep)

end hypotheses

end Example

open Example

/-- **Example for Theorem 19.1 (claim 4.13): all its hypotheses hold together**, for `M = ℝ⁴` with
`𝒦 = 0`. In this order: the orientation, the dimension `4 (n + δ)`, and the ten inputs.

Empty in this example, since there is no type of the kind in question: `RegularCells`,
`DoubleZeros`, `DeepZeros`. In `Covers` there are no followers, and since `n = 0` the space `Y_x` is
a point and all boxes are equal to it; the content of `Covers`, `UnitCores` and `Topology` is in the
shells and balls of `ℝ⁴`, for all sizes `s`. The statement does not say that `𝒮` has a type; the
proof gives `S4`, which has one, and `exists_admissible` and the example in `Main.lean` name it. -/
theorem exists_setting_hypotheses :
    ∃ (𝒮 : Setting 𝓘(ℝ, R4) R4)
      (o : ∀ x : R4, Orientation ℝ (TangentSpace 𝓘(ℝ, R4) x) (Fin (finrank ℝ R4))),
      IsOrientationOn 𝓘(ℝ, R4) o univ ∧ (∀ τ, finrank ℝ R4 = 4 * ((𝒮.T τ).n + (𝒮.T τ).δ)) ∧
      𝒮.Constants ∧ 𝒮.Gradients ∧ 𝒮.Lipschitz ∧ 𝒮.Region ∧ 𝒮.Topology ∧ 𝒮.RegularCells ∧
      𝒮.Covers ∧ 𝒮.UnitCores ∧ 𝒮.DoubleZeros o ∧ 𝒮.DeepZeros :=
  ⟨S4, _, (HodgeExamples.vectorSpaceOrientation R4).isOrientationOn, fun _ =>
    finrank_euclideanSpace_fin, constants, gradients, lipschitz, region, topology, regularCells,
    covers, unitCores, doubleZeros _, deepZeros⟩

/-- **The conclusion of Theorem 19.1 is not empty in the example.** The type is not regular, the
index set of `H^*(Bo)` is not empty, and for all `R`, `θ` there is a centre with an admissible box.
For this centre `σ_P` is so large that the second half of `Covers`, on bottom sets, applies too. -/
theorem exists_admissible (R θ : ℝ) : (S4.T ()).kind ≠ .regular ∧ Nonempty (S4.T ()).Bo ∧
    ∃ c ∈ S4.𝒵 (), ∃ D s, 0 < s ∧ Admissible (S4.T ()) R c D s θ ∧
      ∀ y, s / (16 * (S4.T ()).A₂) ≤ c.σ y := by
  refine ⟨(by decide : Kind.noK ≠ .regular), ⟨.inl ⟨(0 : Fin 2), one_le_e⟩⟩, ?_⟩
  set s : ℝ := max (8 * 64 * R) 1
  have hs : 0 < s := one_pos.trans_le (le_max_right _ _)
  have h1 (lam : ℝ) (D : Box T4.n) (y : Y T4.n) : y ∈ D.dil lam :=
    mem_iInter.2 fun i : Fin 0 => i.elim0
  refine ⟨c4 (4 * s) (4 * s) (s / 64), ⟨_, _, _, by positivity, le_rfl, by positivity, rfl⟩,
    ⟨.refl ℝ _, 0, fun _ => 1⟩, s, hs, ⟨fun u => ?_, le_max_left _ _, ?_, fun u _ => h1 _ _ _,
      fun u _ => hs, subset_univ _, fun y _ => le_rfl⟩, fun y => ?_⟩
  · rw [show (S4.T ()).cl = 1 from rfl, inv_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · exact (by linarith : s ≤ 1 / 4 * (4 * s))
  · exact div_le_div_of_nonneg_left hs.le (by norm_num) (by norm_num : (64 : ℝ) ≤ 16 * 64)

end LeanBridge.Induction
