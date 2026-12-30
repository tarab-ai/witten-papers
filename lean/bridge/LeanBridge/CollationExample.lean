/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Examples for the claims 4.4 (collation, Lemma 15.4) and 4.5 (composition, Lemma 15.5): the hypotheses of the
theorems in `Collation.lean` can hold together. All six theorems are applied in both examples.

* **Contractions exist.** `exists_pairContraction`: a pair `O₋ ⊂ O₊` such that `closure O₋ ⊂ O₊` is compact and
  `H^*(O₊) → H^*(O₋)` is bijective has a contraction (15.1), of every size `s > 0` and of every sufficiently
  large loss `L`. It comes from `LpForm.nonempty_contraction` of the library. The theorem says nothing on the size
  of `L`; in the paper the bound of `L` is the point.
* **Example 1** (`compactData`): any compact manifold `M`, with one vertex, all sets equal to `M`, `ρ = 1`, `s = 1`.
  Here `D_𝖤 = 0` and `𝖧₁ = H^*(M)`. Then 4.4 is a homotopy equivalence of the de Rham complex with `H^*(M)`, and 4.5
  gives a closed form in `L²` in every class, linear in the class. For the circle (`circle_example`)
  `𝖧₁ = H^0 ⊕ H^1 = ℝ²`.
* **Example 2** (`segData`): `Y₋ = (-8, 8)` in the line, covered by `(-8, 4)` and `(-4, 8)`, so that the nerve has two
  vertices and an edge, with the set `O_{01}^- = (-2, 2)`. Here (15.9) and the sum over the nerve are not empty
  conditions, `D_𝖤 = δ` is the map `(x_0, x_1, x_{01}) ↦ (0, 0, x_1 - x_0)`, which is not zero, and `𝖧₁ = ℝ` is its
  cohomology (`interval_example`).
-/
import Geomlib.Hodge.DeRhamExamples
import LeanBridge.Collation

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### Every pair `O₋ ⋐ O₊` with the same cohomology has a contraction -/

section components

variable {O : Opens M}

/-- The component of degree `m` of a form in `𝒜(O)`, for every number `m`. -/
noncomputable def comp (O : Opens M) (m : ℕ) :
    aForms I F 𝕜 O →ₗ[𝕜] LpForm I F m 2 ((riemannianVolume I M).restrict (O : Set M)) where
  toFun u := if h : m < finrank ℝ E + 1 then u.1 ⟨m, h⟩ else 0
  map_add' u v := by
    split_ifs
    exacts [rfl, (add_zero _).symm]
  map_smul' c u := by
    split_ifs
    exacts [rfl, (smul_zero c).symm]

theorem comp_coe (u : aForms I F 𝕜 O) (n : Fin (finrank ℝ E + 1)) : comp O n u = u.1 n := dite_eq_left n.2

theorem norm_comp_le (u : aForms I F 𝕜 O) (m : ℕ) : ‖comp O m u‖ ≤ ‖u‖ := by
  by_cases h : m < finrank ℝ E + 1
  · exact (congrArg norm (comp_coe u ⟨m, h⟩)).trans_le (PiLp.norm_apply_le u.1 ⟨m, h⟩)
  · refine (congrArg norm (dite_eq_right h)).trans_le ?_
    rw [norm_zero]
    exact norm_nonneg _

theorem comp_d_zero (u : aForms I F 𝕜 O) : comp O 0 ((cx I F 𝕜 O).d u) = 0 := comp_coe _ 0

theorem hasDeriv_comp (u : aForms I F 𝕜 O) (m : ℕ) :
    MHasWeakExtDeriv I (O : Set M) (comp O m u) (comp O (m + 1) ((cx I F 𝕜 O).d u)) := by
  rcases lt_trichotomy m (finrank ℝ E) with h | h | h
  · have h1 := hasDeriv u ⟨m, h⟩
    rw [← comp_coe u, ← comp_coe ((cx I F 𝕜 O).d u)] at h1
    exact h1
  · obtain ⟨v, hv⟩ := exists_deriv u ⟨m, h.trans_lt (Nat.lt_succ_self _)⟩
    rw [← comp_coe u] at hv
    exact hv.congr (fun _ _ => rfl) fun x _ => congrFun ((form_eq_zero (h ▸ Nat.lt_succ_self _) _).trans
      (form_eq_zero (h ▸ Nat.lt_succ_self _) _).symm) x
  · exact (MHasWeakExtDeriv.zero O.isOpen).congr (fun x _ => congrFun (form_eq_zero h _).symm x)
      fun x _ => congrFun (form_eq_zero (h.trans (Nat.lt_succ_self _)) _).symm x

variable (F 𝕜) in
/-- Extension by zero of the component of degree `m`. -/
noncomputable def extComp (O : Opens M) (m : ℕ) : aForms I F 𝕜 O →ₗ[𝕜] LpForm I F m 2 (riemannianVolume I M) :=
  (LpForm.extendZero 𝕜 O.isOpen.measurableSet).toLinearMap ∘ₗ comp O m

theorem norm_extComp_le (u : aForms I F 𝕜 O) (m : ℕ) : ‖extComp F 𝕜 O m u‖ ≤ ‖u‖ :=
  ((LpForm.extendZero 𝕜 O.isOpen.measurableSet).norm_map _).trans_le (norm_comp_le u m)

theorem extComp_ae (u : aForms I F 𝕜 O) (m : ℕ) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ O → extComp F 𝕜 O m u x = comp O m u x :=
  (LpForm.coeFn_extendZero (𝕜 := 𝕜) O.isOpen.measurableSet (comp O m u)).mono fun _ hx => hx.1

theorem hasDeriv_extComp (u : aForms I F 𝕜 O) (m : ℕ) :
    MHasWeakExtDeriv I (O : Set M) (extComp F 𝕜 O m u) (extComp F 𝕜 O (m + 1) ((cx I F 𝕜 O).d u)) :=
  (hasDeriv_comp u m).congr_ae isLocallyHaarOn_riemannianVolume (subset_univ _)
    ((extComp_ae u m).mono fun _ h hx => (h hx).symm) ((extComp_ae _ (m + 1)).mono fun _ h hx => (h hx).symm)

theorem extComp_d_zero (u : aForms I F 𝕜 O) : extComp F 𝕜 O 0 ((cx I F 𝕜 O).d u) = 0 :=
  (congrArg (LpForm.extendZero 𝕜 O.isOpen.measurableSet) (comp_d_zero u)).trans (map_zero _)

variable (𝕜) in
/-- The restriction of forms on `M` to `O`. -/
noncomputable def rst (O : Opens M) (m : ℕ) :
    LpForm I F m 2 (riemannianVolume I M) →L[𝕜] LpForm I F m 2 ((riemannianVolume I M).restrict (O : Set M)) :=
  LpForm.ofMeasureLE 𝕜 Measure.restrict_le_self

theorem rst_ae (m : ℕ) (u : LpForm I F m 2 (riemannianVolume I M)) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), rst 𝕜 O m u x = u x :=
  LpForm.coeFn_ofMeasureLE 𝕜 Measure.restrict_le_self u

theorem hasDeriv_rst {m : ℕ} {u : LpForm I F m 2 (riemannianVolume I M)}
    {v : LpForm I F (m + 1) 2 (riemannianVolume I M)} (h : MHasWeakExtDeriv I (O : Set M) u v) :
    MHasWeakExtDeriv I (O : Set M) (rst 𝕜 O m u) (rst 𝕜 O (m + 1) v) :=
  h.congr_restrict ((rst_ae m u).mono fun _ hx => hx.symm) ((rst_ae (m + 1) v).mono fun _ hx => hx.symm)

end components

section contraction

variable {Op Om : Opens M} {A : Set M} {hA : IsOpen A}
  (c : LpForm.Contraction I F (riemannianVolume I M) 𝕜 (Om : Set M) A Op hA Op.isOpen)

/-- The space of the representatives of the cohomology, in all degrees. -/
abbrev Rep : Type _ := ∀ n : Fin (finrank ℝ E + 1), c.N n

instance (n : ℕ) : FiniteDimensional 𝕜 (c.N n) := c.finiteDimensional n

theorem hasDeriv_rep {m : ℕ} (x : c.N m) : MHasWeakExtDeriv I (Om : Set M)
    (rst 𝕜 Om m x.1) (0 : LpForm I F (m + 1) 2 ((riemannianVolume I M).restrict (Om : Set M))) :=
  ((c.closed m x.1 x.2).mono c.subset_middle Om.isOpen).congr_restrict
    ((rst_ae m x.1).mono fun _ hx => hx.symm) (LpForm.coeFn_zero.mono fun _ hx => hx.symm)

/-- The representatives as closed forms in `𝒜(O₋)`. -/
noncomputable def repForm : Rep c →ₗ[𝕜] LinearMap.ker (cx I F 𝕜 Om).d where
  toFun x := ⟨⟨WithLp.toLp 2 fun n => rst 𝕜 Om n (x n).1, fun n => mem_domain (hasDeriv_rep c (x n))⟩,
    aForms.ext_cases rfl fun k => d_succ_eq (hasDeriv_rep c (x k.castSucc))⟩
  map_add' _ _ := Subtype.ext (aForms.ext_iff'.2 fun n => (rst 𝕜 Om n).map_add _ _)
  map_smul' a _ := Subtype.ext (aForms.ext_iff'.2 fun n => (rst 𝕜 Om n).map_smul a _)

variable (h : Om ≤ Op) (hb : Function.Bijective (resDR I F 𝕜 h)) {Hs : Type*} [NormedAddCommGroup Hs]
  [NormedSpace 𝕜 Hs] (η : DR I F 𝕜 Op ≃ₗ[𝕜] Hs)

/-- The class of a representative. -/
noncomputable def repClass : Rep c →ₗ[𝕜] Hs := (pair I F 𝕜 h hb η).clm ∘ₗ repForm c

theorem repClass_eq_iff (x : Rep c) (b : DR I F 𝕜 Op) : repClass c h hb η x = η b ↔
    classOf I F 𝕜 Om (repForm c x) = resDR I F 𝕜 h b := by
  refine (η.injective.eq_iff (a := (LinearEquiv.ofBijective _ hb).symm (classOf I F 𝕜 Om (repForm c x)))).trans ?_
  rw [LinearEquiv.symm_apply_eq]
  rfl

theorem mem_locClosed_of_mem_N {m : ℕ} {x : LpForm I F m 2 (riemannianVolume I M)} (hx : x ∈ c.N m) :
    (x : Form I M F m) ∈ LpForm.locClosed I F m (riemannianVolume I M) 𝕜 hA :=
  ⟨x.memLpForm.locMemLpFormOn A, c.closed m x hx⟩

/-- The class on `O₋` of a representative is the class of every closed form `w` on `O₊` for which `w - x` is
exact on the middle set. -/
theorem classOf_repForm (x : Rep c) {w : ∀ n : Fin (finrank ℝ E + 1), Form I M F n}
    (hw : ∀ n : Fin (finrank ℝ E + 1), w n ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 Op.isOpen)
    (hwx : ∀ n : Fin (finrank ℝ E + 1), (fun y => w n y - (x n).1 y) ∈ LpForm.locExact I F (riemannianVolume I M) 𝕜 hA n) :
    classOf I F 𝕜 Om (repForm c x) = resDR I F 𝕜 h fun n => cls Op (w n) (hw n) := by
  funext n
  refine Eq.trans ?_ (restrict_cls (hw n) h).symm
  have hx : ((x n).1 : Form I M F n) ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 Om.isOpen :=
    LpForm.locClosed_mono Om.isOpen c.subset_middle (mem_locClosed_of_mem_N c (x n).2)
  refine (cls_congr (hv := hx) (rst_ae n (x n).1)).trans ?_
  refine (congrArg _ ((Submodule.Quotient.eq _).2 ?_)).symm
  exact LpForm.locExact_mono Om.isOpen c.subset_middle n (hwx n)

theorem repClass_bijective : Function.Bijective (repClass c h hb η) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    replace hx := (repClass_eq_iff c h hb η x 0).1 (hx.trans (map_zero η).symm)
    choose w hw hwx using fun n : Fin (finrank ℝ E + 1) => c.exists_locClosed n (x n).1 (x n).2
    rw [classOf_repForm c h x hw hwx] at hx
    have h1 := hb.1 hx
    refine funext fun n => Subtype.ext (c.eq_zero_of_exact n _ (x n).2 ?_)
    have h2 := LpForm.locExact_mono hA c.middle_subset n ((cls_eq_zero_iff (hw n)).1 (congrFun h1 n))
    have h3 := sub_mem h2 (hwx n)
    exact (congrArg (· ∈ LpForm.locExact I F (riemannianVolume I M) 𝕜 hA n)
      (funext fun y => sub_sub_cancel (w n y) ((x n).1 y))).mp h3
  · intro y
    obtain ⟨b, rfl⟩ := η.surjective y
    have h0 : ∀ n : Fin (finrank ℝ E + 1), ∃ w, ∃ hw : w ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 Op.isOpen,
        cls Op w hw = b n := fun n => by
      obtain ⟨ω, hω⟩ := DeRhamCohomologyOn.mk_surjective (b n)
      exact ⟨ω.1, _, (mk_eq_cls ω).symm.trans hω⟩
    choose w hw hwb using h0
    choose x hx hwx using fun n : Fin (finrank ℝ E + 1) => c.exists_mem n (w n) (hw n)
    refine ⟨fun n => ⟨x n, hx n⟩, (repClass_eq_iff c h hb η _ _).2 ?_⟩
    rw [classOf_repForm c h _ hw hwx]
    exact congrArg _ (funext hwb)

/-- The projection `p` to the representatives. -/
noncomputable def projRep : aForms I F 𝕜 Op →ₗ[𝕜] Rep c :=
  LinearMap.pi fun n => LinearMap.codRestrict (c.N n)
    ((c.p n).toLinearMap ∘ₗ (extComp F 𝕜 Op n).prod (extComp F 𝕜 Op (n + 1) ∘ₗ (cx I F 𝕜 Op).d))
    fun u => c.p_mem n _ _ (hasDeriv_extComp u n)

/-- The component of degree `m` of the homotopy. -/
noncomputable def htpyComp (m : ℕ) :
    aForms I F 𝕜 Op →ₗ[𝕜] LpForm I F m 2 ((riemannianVolume I M).restrict (Om : Set M)) :=
  (rst 𝕜 Om m).toLinearMap ∘ₗ (c.κ m).toLinearMap ∘ₗ
    (extComp F 𝕜 Op (m + 1)).prod (extComp F 𝕜 Op (m + 2) ∘ₗ (cx I F 𝕜 Op).d)

theorem htpyComp_d (u : aForms I F 𝕜 Op) (m : ℕ) : htpyComp c m ((cx I F 𝕜 Op).d u) =
    rst 𝕜 Om m (c.κ m (extComp F 𝕜 Op (m + 1) ((cx I F 𝕜 Op).d u), 0)) := by
  refine congrArg (fun v => rst 𝕜 Om m (c.κ m (_, v))) ?_
  rw [LinearMap.comp_apply, (cx I F 𝕜 Op).dd, map_zero]

theorem hasDeriv_htpyComp (u : aForms I F 𝕜 Op) (m : ℕ) :
    MHasWeakExtDeriv I (Om : Set M) (htpyComp c m u)
      (rst 𝕜 Om (m + 1) (extComp F 𝕜 Op (m + 1) u) - rst 𝕜 Om (m + 1) (c.p (m + 1)
        (extComp F 𝕜 Op (m + 1) u, extComp F 𝕜 Op (m + 2) ((cx I F 𝕜 Op).d u))) -
          htpyComp c (m + 1) ((cx I F 𝕜 Op).d u) :) := by
  rw [htpyComp_d, ← map_sub, ← map_sub]
  refine hasDeriv_rst ?_
  refine (c.homotopy_succ m _ _ (hasDeriv_extComp u (m + 1))).congr_ae isLocallyHaarOn_riemannianVolume
    (subset_univ _) (Eventually.of_forall fun _ _ => rfl) ?_
  filter_upwards [LpForm.coeFn_sub (extComp F 𝕜 Op (m + 1) u - c.p (m + 1)
      (extComp F 𝕜 Op (m + 1) u, extComp F 𝕜 Op (m + 2) ((cx I F 𝕜 Op).d u)))
      (c.κ (m + 1) (extComp F 𝕜 Op (m + 2) ((cx I F 𝕜 Op).d u), 0)),
    LpForm.coeFn_sub (extComp F 𝕜 Op (m + 1) u) (c.p (m + 1)
      (extComp F 𝕜 Op (m + 1) u, extComp F 𝕜 Op (m + 2) ((cx I F 𝕜 Op).d u)))] with x h1 h2 _
  rw [h1, h2]

/-- The homotopy `k`. -/
noncomputable def htpyRep : aForms I F 𝕜 Op →ₗ[𝕜] aForms I F 𝕜 Om where
  toFun u := ⟨WithLp.toLp 2 fun n => htpyComp c n u, fun n => mem_domain (hasDeriv_htpyComp c u n)⟩
  map_add' u v := aForms.ext_iff'.2 fun n => (htpyComp c n).map_add u v
  map_smul' a u := aForms.ext_iff'.2 fun n => (htpyComp c n).map_smul a u

theorem exists_norm_projRep_le :
    ∃ C, 0 ≤ C ∧ ∀ u : aForms I F 𝕜 Op, ‖projRep c u‖ ≤ C * (‖u‖ + ‖(cx I F 𝕜 Op).d u‖) := by
  refine ⟨∑ n : Fin (finrank ℝ E + 1), ‖c.p n‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun u => ?_⟩
  have h0 : 0 ≤ ‖u‖ + ‖(cx I F 𝕜 Op).d u‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) h0)).2 fun n => ?_
  refine ((c.p n).le_opNorm (extComp F 𝕜 Op n u, extComp F 𝕜 Op (n + 1) ((cx I F 𝕜 Op).d u))).trans ?_
  refine mul_le_mul (Finset.single_le_sum (f := fun n : Fin (finrank ℝ E + 1) => ‖c.p n‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ n)) ?_ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact max_le ((norm_extComp_le u n).trans (le_add_of_nonneg_right (norm_nonneg _)))
    ((norm_extComp_le _ (n + 1)).trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem exists_norm_htpyRep_le :
    ∃ C, 0 ≤ C ∧ ∀ u : aForms I F 𝕜 Op, ‖htpyRep c u‖ ≤ C * (‖u‖ + ‖(cx I F 𝕜 Op).d u‖) := by
  have h1 : ∀ m, ∃ C, 0 ≤ C ∧ ∀ u : aForms I F 𝕜 Op,
      ‖htpyComp c m u‖ ≤ C * (‖u‖ + ‖(cx I F 𝕜 Op).d u‖) := fun m => by
    refine ⟨‖rst 𝕜 Om m ∘L c.κ m‖, norm_nonneg _, fun u => ?_⟩
    refine ((rst 𝕜 Om m ∘L c.κ m).le_opNorm (extComp F 𝕜 Op (m + 1) u,
      extComp F 𝕜 Op (m + 2) ((cx I F 𝕜 Op).d u))).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact max_le ((norm_extComp_le u _).trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((norm_extComp_le _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))
  choose C hC0 hC using h1
  let G := (PiLp.continuousLinearEquiv 2 𝕜 fun n : Fin (finrank ℝ E + 1) =>
    LpForm I F n 2 ((riemannianVolume I M).restrict (Om : Set M))).symm.toContinuousLinearMap
  have hS : 0 ≤ ∑ n : Fin (finrank ℝ E + 1), C n := Finset.sum_nonneg fun n _ => hC0 n
  refine ⟨‖G‖ * ∑ n : Fin (finrank ℝ E + 1), C n, mul_nonneg (norm_nonneg _) hS, fun u => ?_⟩
  have h0 : 0 ≤ ‖u‖ + ‖(cx I F 𝕜 Op).d u‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (G.le_opNorm fun n => htpyComp c n u).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (mul_nonneg hS h0)).2 fun n => ?_)
    (norm_nonneg _)
  exact (hC n u).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun n : Fin (finrank ℝ E + 1) => C n) (fun n _ => hC0 n)
      (Finset.mem_univ n)) h0)

/-- `u - p u = d k u + k d u` on `O₋`. -/
theorem htpyRep_eq (u : aForms I F 𝕜 Op) : (formSheaf I F 𝕜).res h u - (repForm c (projRep c u)).1 =
    (cx I F 𝕜 Om).d (htpyRep c u) + htpyRep c ((cx I F 𝕜 Op).d u) := by
  -- the restriction of `u` to `O₋` is the restriction of its extension by zero
  have hres : ∀ n : Fin (finrank ℝ E + 1), ((formSheaf I F 𝕜).res h u).1 n =
      rst 𝕜 Om n (extComp F 𝕜 Op n u) := fun n => by
    refine LpForm.ext ?_
    filter_upwards [LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono h le_rfl) (u.1 n),
      rst_ae (𝕜 := 𝕜) (O := Om) n (extComp F 𝕜 Op n u), ae_restrict_mem Om.isOpen.measurableSet,
      ae_restrict_of_ae (s := (Om : Set M)) (extComp_ae u n)] with x h1 h2 h3 h4
    exact h1.trans ((congrFun (congrArg _ (comp_coe u n).symm) x).trans ((h4 (h h3)).symm.trans h2.symm))
  refine aForms.ext_cases ?_ fun k => ?_
  · refine (congrArg (· - _) (hres 0)).trans (Eq.trans ?_ (zero_add _).symm)
    refine Eq.trans ?_ (htpyComp_d c u 0).symm
    refine ((rst 𝕜 Om 0).map_sub _ _).symm.trans (LpForm.ext ?_)
    filter_upwards [rst_ae (𝕜 := 𝕜) (O := Om) 0 (extComp F 𝕜 Op 0 u - c.p 0 (extComp F 𝕜 Op 0 u,
        extComp F 𝕜 Op 1 ((cx I F 𝕜 Op).d u))),
      rst_ae (𝕜 := 𝕜) (O := Om) 0 (c.κ 0 (extComp F 𝕜 Op 1 ((cx I F 𝕜 Op).d u), 0)),
      ae_restrict_mem Om.isOpen.measurableSet,
      ae_restrict_of_ae (s := (Om : Set M)) (c.homotopy_zero _ _ (hasDeriv_extComp u 0)),
      ae_restrict_of_ae (s := (Om : Set M)) (LpForm.coeFn_sub (extComp F 𝕜 Op 0 u)
        (c.p 0 (extComp F 𝕜 Op 0 u, extComp F 𝕜 Op 1 ((cx I F 𝕜 Op).d u))))] with x h1 h2 h3 h4 h5
    exact h1.trans (h5.trans ((h4 h3).trans h2.symm))
  · have h1 := d_succ_eq (u := htpyRep c u) (k := k) (hasDeriv_htpyComp c u k)
    refine (congrArg (· - _) (hres k.succ)).trans (Eq.symm ((congrArg (· + _) h1).trans ?_))
    exact sub_add_cancel _ _

end contraction

/-- **Every pair `O₋ ⊂ O₊` with `closure O₋ ⊂ O₊` compact and `H^*(O₊) = H^*(O₋)` has contractions (15.1)**, of
every size `s > 0` and of every sufficiently large loss `L`. The norm on the cohomology is arbitrary. -/
theorem exists_pairContraction [FiniteDimensional 𝕜 F] {Op Om : Opens M} (h : Om ≤ Op)
    (hc : IsCompact (closure (Om : Set M))) (hcl : closure (Om : Set M) ⊆ Op)
    (hb : Function.Bijective (resDR I F 𝕜 h)) {Hs : Type*} [NormedAddCommGroup Hs] [NormedSpace 𝕜 Hs]
    (η : DR I F 𝕜 Op ≃ₗ[𝕜] Hs) {s : ℝ} (hs : 0 < s) :
    ∃ L₀, ∀ L ≥ L₀, Nonempty (LeanCore.PairContraction (pair I F 𝕜 h hb η) s L) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hK1, hK2⟩ := exists_compact_between hc Op.isOpen hcl
  obtain ⟨c⟩ := LpForm.nonempty_contraction (F := F) (𝕜 := 𝕜) (I := I)
    (isLocallyHaarOn_riemannianVolume (M := M)) Om.isOpen (isOpen_interior (s := K)) Op.isOpen hc hK1
    (hK.closure_of_subset interior_subset) ((closure_minimal interior_subset hK.isClosed).trans hK2)
  let Φ : Rep c ≃ₗ[𝕜] Hs := LinearEquiv.ofBijective _ (repClass_bijective c h hb η)
  have hfin : FiniteDimensional 𝕜 Hs := Φ.finiteDimensional
  let Φc := LinearMap.toContinuousLinearMap Φ.toLinearMap
  let j : Hs →ₗ[𝕜] aForms I F 𝕜 Om := (LinearMap.ker (cx I F 𝕜 Om).d).subtype ∘ₗ repForm c ∘ₗ Φ.symm.toLinearMap
  let jc := LinearMap.toContinuousLinearMap j
  obtain ⟨Cp, hCp, hp⟩ := exists_norm_projRep_le c
  obtain ⟨Ck, hCk, hk⟩ := exists_norm_htpyRep_le c
  -- `|u| + |du| ≤ (1 + s⁻¹) |u|_s`
  have hnrm : ∀ u, ‖u‖ + ‖(cx I F 𝕜 Op).d u‖ ≤ (1 + s⁻¹) * (cx I F 𝕜 Op).nrm s u := fun u => by
    have h1 : (1 + s⁻¹) * (cx I F 𝕜 Op).nrm s u =
        ‖u‖ + ‖(cx I F 𝕜 Op).d u‖ + (s⁻¹ * ‖u‖ + s * ‖(cx I F 𝕜 Op).d u‖) := by
      unfold LeanCore.FormCx.nrm
      field_simp
      ring
    rw [h1]
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (inv_nonneg.2 hs.le) (norm_nonneg _))
      (mul_nonneg hs.le (norm_nonneg _)))
  have h0 : ∀ u, 0 ≤ (cx I F 𝕜 Op).nrm s u := LeanCore.PairContraction.nrm_nonneg _ hs.le
  refine ⟨max (‖Φc‖ * Cp * (1 + s⁻¹)) (max ‖jc‖ (Ck * (1 + s⁻¹) * s⁻¹)), fun L hL => ⟨{
    p := Φ.toLinearMap ∘ₗ projRep c
    j := j
    k := htpyRep c
    j_closed := fun x => (repForm c (Φ.symm x)).2
    j_class := fun x => Φ.apply_symm_apply x
    htpy := fun u => ?_
    p_le := fun u => ?_
    j_le := fun x => ?_
    k_le := fun u => ?_ }⟩⟩
  · refine Eq.trans ?_ (htpyRep_eq c h u)
    exact congrArg (fun x => (formSheaf I F 𝕜).res h u - (repForm c x).1) (Φ.symm_apply_apply (projRep c u))
  · refine (Φc.le_opNorm (projRep c u)).trans ?_
    calc ‖Φc‖ * ‖projRep c u‖ ≤ ‖Φc‖ * (Cp * ((1 + s⁻¹) * (cx I F 𝕜 Op).nrm s u)) :=
          mul_le_mul_of_nonneg_left ((hp u).trans (mul_le_mul_of_nonneg_left (hnrm u) hCp)) (norm_nonneg _)
      _ = ‖Φc‖ * Cp * (1 + s⁻¹) * (cx I F 𝕜 Op).nrm s u := by ring
      _ ≤ L * (cx I F 𝕜 Op).nrm s u := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hL) (h0 u)
  · exact (jc.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans hL) (norm_nonneg _))
  · calc ‖htpyRep c u‖ ≤ Ck * ((1 + s⁻¹) * (cx I F 𝕜 Op).nrm s u) :=
          (hk u).trans (mul_le_mul_of_nonneg_left (hnrm u) hCk)
      _ = Ck * (1 + s⁻¹) * s⁻¹ * s * (cx I F 𝕜 Op).nrm s u := by field_simp
      _ ≤ L * s * (cx I F 𝕜 Op).nrm s u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (((le_max_right _ _).trans (le_max_right _ _)).trans hL) hs.le) (h0 u)

/-- If `closure O₋ ⊂ O₊` is compact and `H^*(O₊) = H^*(O₋)`, every class of `H^*(O₋)` contains a closed form of
`𝒜(O₋)`. -/
theorem classOf_surjective [FiniteDimensional 𝕜 F] {Op Om : Opens M} (h : Om ≤ Op)
    (hc : IsCompact (closure (Om : Set M))) (hcl : closure (Om : Set M) ⊆ Op)
    (hb : Function.Bijective (resDR I F 𝕜 h)) : Function.Surjective (classOf I F 𝕜 Om) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hK1, hK2⟩ := exists_compact_between hc Op.isOpen hcl
  obtain ⟨c⟩ := LpForm.nonempty_contraction (F := F) (𝕜 := 𝕜) (I := I)
    (isLocallyHaarOn_riemannianVolume (M := M)) Om.isOpen (isOpen_interior (s := K)) Op.isOpen hc hK1
    (hK.closure_of_subset interior_subset) ((closure_minimal interior_subset hK.isClosed).trans hK2)
  intro y
  obtain ⟨b, rfl⟩ := hb.2 y
  have h0 : ∀ n : Fin (finrank ℝ E + 1), ∃ w, ∃ hw : w ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 Op.isOpen,
      cls Op w hw = b n := fun n => by
    obtain ⟨ω, hω⟩ := DeRhamCohomologyOn.mk_surjective (b n)
    exact ⟨ω.1, _, (mk_eq_cls ω).symm.trans hω⟩
  choose w hw hwb using h0
  choose x hx hwx using fun n : Fin (finrank ℝ E + 1) => c.exists_mem n (w n) (hw n)
  exact ⟨repForm c fun n => ⟨x n, hx n⟩, (classOf_repForm c h _ hw hwx).trans (congrArg _ (funext hwb))⟩

theorem resDR_self (O : Opens M) (c : DR I F 𝕜 O) : resDR I F 𝕜 (le_refl O) c = c :=
  funext fun n => DeRhamCohomologyOn.restrict_self (c n)

theorem resDR_self_bijective (O : Opens M) : Function.Bijective (resDR I F 𝕜 (le_refl O)) :=
  ⟨fun a b h => (resDR_self O a).symm.trans (h.trans (resDR_self O b)), fun c => ⟨c, resDR_self O c⟩⟩

/-! ### Data with sizes 1 -/

section general

variable {V : Type*} [Fintype V] [LinearOrder V] {𝒩 : LeanCore.Nerve V} {Hs : 𝒩.S → Type*}
  [∀ i, NormedAddCommGroup (Hs i)] [∀ i, NormedSpace 𝕜 (Hs i)] (C : CollationData (M := M) I F 𝕜 𝒩 Hs)

/-- The map `j_𝒦` of (15.2). -/
noncomputable abbrev jStd (i : 𝒩.S) : Hs i →ₗ[𝕜] C.coll.T i :=
  LeanCore.PairContraction.jK 𝕜 (aForms I F 𝕜 (C.Op i)) (Hs i)

/-- The map `k_𝒦` of (15.2). -/
noncomputable abbrev kStd (i : 𝒩.S) : Module.End 𝕜 (C.coll.T i) :=
  LeanCore.PairContraction.kK 𝕜 (aForms I F 𝕜 (C.Op i)) (Hs i)

/-- The contractions (15.2) satisfy `KContr` with `c = 1`, `m = 0`. -/
theorem kContr_std (hs : ∀ i, 0 ≤ C.s i) (i : 𝒩.S) :
    LeanCore.KContr (C.contraction i) (jStd C i) (kStd C i) 1 0 :=
  LeanCore.kContr_self _ (hs i)

/-- If the nerve has dimension at most 1, then `D_𝖤 = δ`. This is a consequence of `collation_ii`. -/
theorem DE_eq_δ {L : ℝ} (hs : ∀ i, C.s i = 1) (hL : ∀ i, C.L i = L) (hL1 : 1 ≤ L) (h𝒩 : ∀ i, 𝒩.idx.rk i ≤ 1) :
    C.coll.DE (jStd C) (kStd C) = C.cohRes.dia.δ := by
  have h := C.collation_ii (kContr_std C fun i => (hs i).symm ▸ zero_le_one) zero_le_one le_rfl
    (C₀ := 1) ⟨fun i => (hs i).symm ▸ one_pos, fun i j _ => by rw [hs, hs, one_mul],
      fun i j _ => by rw [hs, hs, one_mul]⟩
    ⟨fun i => (hL i).symm ▸ one_pos.trans_le hL1, fun i j _ => by rw [hL, hL, one_mul],
      fun i j _ => by rw [hL, hL, one_mul]⟩ (fun i => (hL i).symm ▸ hL1)
    (n := Nat.card 𝒩.S) (fun i => Finite.card_subtype_le _) h𝒩
  obtain ⟨-, -, -, -, -, -, -, hD, hmu, -⟩ := h
  have h2 : C.coll.mu (jStd C) (kStd C) 2 = 0 := by
    refine LinearMap.ext fun x => funext fun j => ?_
    rw [LeanCore.apply_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 : LeanCore.cmp (C.coll.mu (jStd C) (kStd C) 2) j i = 0 := by
      by_contra h4
      have h5 := hmu 2 one_le_two i j h4
      have h6 := h𝒩 j
      omega
    rw [h3, LinearMap.zero_apply]
  rw [hD, Finset.Icc_self, Finset.sum_singleton, h2, add_zero]

end general

/-! ### Example 1: a compact manifold, one vertex -/

section compact

/-- The cohomology of a compact manifold has finite dimension. -/
theorem finiteDimensional_DR [CompactSpace M] [FiniteDimensional 𝕜 F] :
    FiniteDimensional 𝕜 (DR I F 𝕜 (⊤ : Opens M)) :=
  have : ∀ n : Fin (finrank ℝ E + 1), FiniteDimensional 𝕜
      (DeRhamCohomologyOn I F n 𝕜 (⊤ : Opens M).isOpen) := fun n =>
    DeRhamCohomology.finiteDimensional I M F n 𝕜
  inferInstance

/-- The nerve with one vertex. -/
def oneVertex : LeanCore.Nerve (Fin 1) where
  simp := {{0}}
  ne := by decide
  down := by decide

instance : Unique oneVertex.S where
  default := ⟨{0}, by decide⟩
  uniq := by decide

variable [CompactSpace M] {Hs : Type*} [NormedAddCommGroup Hs] [NormedSpace 𝕜 Hs]
  (η : DR I F 𝕜 (⊤ : Opens M) ≃ₗ[𝕜] Hs) {L : ℝ}
  (κ : LeanCore.PairContraction (pair I F 𝕜 (le_refl (⊤ : Opens M)) (resDR_self_bijective ⊤) η) 1 L)

theorem one_mem_boundedLip : (fun _ : M => (1 : ℝ)) ∈ boundedLip (I := I) (M := M) :=
  ⟨.const 1, 1, fun x => ⟨norm_one.le, by
    have h : mvfderiv I (fun _ : M => (1 : ℝ)) x = 0 := mfderiv_const
    rw [h, norm_zero]
    exact zero_le_one⟩⟩

/-- **The data of Lemma 15.4 for a compact manifold `M`**: one vertex, all sets are `M`, `ρ = 1`, size 1. -/
noncomputable def compactData : CollationData (M := M) I F 𝕜 oneVertex fun _ => Hs where
  Yp := ⊤
  Ym := ⊤
  Op _ := ⊤
  Om _ := ⊤
  Ym_le := le_rfl
  Om_le _ := le_rfl
  nested i j h := (h.ne (Subsingleton.elim i j)).elim
  Op_le _ _ := le_rfl
  ρ _ _ := 1
  ρ_mem _ := one_mem_boundedLip
  nonneg _ _ _ := zero_le_one
  sum_one _ _ := by simp
  supp_sub _ _ _ _ := trivial
  supp_empty i h h' := (h' (by revert i; decide)).elim
  s _ := 1
  L _ := L
  bijective _ := resDR_self_bijective ⊤
  η _ := η
  contraction _ := κ

/-- The hypotheses `KContr` hold, with the contraction (15.2) and `c = 1`, `m = 0`. -/
theorem compact_kContr (i : oneVertex.S) : LeanCore.KContr ((compactData η κ).contraction i)
    (jStd (compactData η κ) i) (kStd (compactData η κ) i) 1 0 :=
  kContr_std _ (fun _ => zero_le_one) i

/-- The sets `O^{++} = M`. -/
noncomputable def compactEnlargement : Enlargement (compactData η κ) where
  Opp _ := ⊤
  anti _ _ _ := le_rfl
  Op_le _ := le_rfl
  isCompact _ := isClosed_closure.isCompact
  closure_subset _ := subset_univ _
  bijective _ := resDR_self_bijective ⊤

/-- `collation_i`: `𝖲_Y 𝖱_Y = 1` on `𝒜(M)`. -/
theorem compact_collation_i (u : aForms I F 𝕜 (⊤ : Opens M)) :
    (compactData η κ).coll.SY ((compactData η κ).coll.RY u) = u :=
  ((compactData η κ).collation_i.2.2.2.2.1 u).trans ((formSheaf I F 𝕜).res_self u)

/-- `collation_pointwise`: with the constants `K = 0`, `C₀ = C₁ = 1` the bound is `|𝖲_Y z| ≤ |𝖲 z|`. -/
theorem compact_collation_pointwise (z : ∀ i, (compactData η κ).coll.T i) :
    ∀ᵐ x ∂riemannianVolume I M, ptNorm (O := (⊤ : Opens M)) ((compactData η κ).coll.SY z) x ≤
      ptNorm (O := (⊤ : Opens M)) (κ.S (z default)) x := by
  refine ((compactData η κ).collation_pointwise (C₀ := 1) (C₁ := 1) one_pos one_pos
    ⟨fun _ => one_pos, fun _ _ _ => (one_mul (1 : ℝ)).ge, fun _ _ _ => (one_mul (1 : ℝ)).ge⟩ (K := 0)
    (by decide) (fun a h x _ => ?_) z).mono fun x hx => ?_
  · have h : mvfderiv I (fun _ : M => (1 : ℝ)) x = 0 := mfderiv_const
    exact (congrArg norm h).trans_le (norm_zero.trans_le (by simp [compactData]))
  · refine (hx trivial).trans_eq ?_
    have h1 : LeanCore.CoverData.cGlue 0 1 1 = 1 := by simp [LeanCore.CoverData.cGlue]
    rw [h1, one_mul, Fintype.sum_unique, ite_eq_left]
    · exact (congrArg (· * _) (one_zpow _)).trans (one_mul _)
    · intro a _
      exact subset_tsupport _ (one_ne_zero : (1 : ℝ) ≠ 0)

/-- `D_𝖤 = 0`, since there are no edges. -/
theorem compact_DE (hL : 1 ≤ L) :
    (compactData η κ).coll.DE (jStd (compactData η κ)) (kStd (compactData η κ)) = 0 := by
  rw [DE_eq_δ (compactData η κ) (fun _ => rfl) (fun _ => rfl) hL (by decide)]
  refine LinearMap.ext fun x => funext fun j => ?_
  rw [LeanCore.Diagram.δ_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show LeanCore.eps i.1 j.1 = 0 by revert i j; decide, zero_smul]

/-- `collation_ii`: the maps `𝖯, 𝖩, 𝖪` contract `𝒦` onto `H^*(M)` with the differential zero. -/
theorem compact_collation_ii (hL : 1 ≤ L) : LeanCore.IsContraction (compactData η κ).coll.diaK.D 0
    ((compactData η κ).coll.PP (kStd (compactData η κ)))
    ((compactData η κ).coll.JJ (jStd (compactData η κ)) (kStd (compactData η κ)))
    ((compactData η κ).coll.KK (kStd (compactData η κ))) := by
  rw [← compact_DE η κ hL]
  exact ((compactData η κ).collation_ii (compact_kContr η κ) zero_le_one le_rfl
    (C₀ := 1) ⟨fun _ => one_pos, fun _ _ _ => (one_mul (1 : ℝ)).ge, fun _ _ _ => (one_mul (1 : ℝ)).ge⟩
    ⟨fun _ => one_pos.trans_le hL, fun _ _ _ => (one_mul L).ge, fun _ _ _ => (one_mul L).ge⟩ (fun _ => hL)
    (n := 1) (K := 0) (fun i => (Finite.card_subtype_le _).trans_eq Nat.card_unique) (by decide)).1

include η κ in
/-- `collation_iii`: the de Rham complex of the smooth forms on `M` is homotopy equivalent to `H^*(M)` with the
differential zero. -/
theorem compact_collation_iii (hL : 1 ≤ L) : ∃ f g, LeanCore.LocalHtpyEquiv oneVertex.idx
    (deRhamDiagram I F 𝕜 (𝒩 := oneVertex) (fun _ => (⊤ : Opens M)) fun _ _ _ => le_rfl).D
      (0 : Module.End 𝕜 (∀ _ : oneVertex.S, Hs)) f g := by
  obtain ⟨-, -, g, hg⟩ := (compactData η κ).collation_iii (compact_kContr η κ) (compactEnlargement η κ)
  rw [compact_DE η κ hL] at hg
  exact ⟨_, g, hg⟩

/-- The contraction of `(C(𝒩; H^*), 0)` onto `(𝖧₁, 0)`, `𝖧₁ = H^*(M)`: it is an isomorphism. -/
theorem compact_contraction₁ (hL : 1 ≤ L) : LeanCore.IsContraction
    ((compactData η κ).coll.DE (jStd (compactData η κ)) (kStd (compactData η κ))) (0 : Module.End 𝕜 Hs)
      (LinearMap.proj default) (LinearMap.pi fun _ => LinearMap.id) 0 := by
  rw [compact_DE η κ hL]
  refine ⟨fun _ => (map_zero _).symm, fun _ => map_zero _, fun z => ?_⟩
  refine (sub_eq_zero.2 (funext fun i => ?_)).trans (add_zero _).symm
  rw [Unique.eq_default i]
  rfl

/-- The map `ĵ` of Lemma 15.5: the choice of a closed form in every class of `H^*(M)`. -/
noncomputable def compactJ : Hs →ₗ[𝕜] aForms I F 𝕜 (⊤ : Opens M) :=
  (compactData η κ).coll.jHat (jStd (compactData η κ)) (kStd (compactData η κ)) (LinearMap.pi fun _ => LinearMap.id)

/-- The map `p̂` of Lemma 15.5. -/
noncomputable def compactP : aForms I F 𝕜 (⊤ : Opens M) →ₗ[𝕜] Hs :=
  (compactData η κ).coll.pHat (kStd (compactData η κ)) (LinearMap.proj default)

/-- The map `k̂` of Lemma 15.5. -/
noncomputable def compactK : aForms I F 𝕜 (⊤ : Opens M) →ₗ[𝕜] aForms I F 𝕜 (⊤ : Opens M) :=
  (compactData η κ).coll.kHat (jStd (compactData η κ)) (kStd (compactData η κ)) 0

/-- `composition`: `u - ĵ p̂ u = d k̂ u + k̂ d u` on `M`. -/
theorem compact_composition (hL : 1 ≤ L) (u : aForms I F 𝕜 (⊤ : Opens M)) :
    u - compactJ η κ (compactP η κ u) =
      (cx I F 𝕜 (⊤ : Opens M)).d (compactK η κ u) + compactK η κ ((cx I F 𝕜 (⊤ : Opens M)).d u) :=
  (congrArg (· - compactJ η κ (compactP η κ u)) ((formSheaf I F 𝕜).res_self u).symm).trans
    ((compactData η κ).composition (compact_kContr η κ) (compact_contraction₁ η κ hL) u)

theorem compactJ_closed (hL : 1 ≤ L) (x : Hs) : (cx I F 𝕜 (⊤ : Opens M)).d (compactJ η κ x) = 0 :=
  (compactData η κ).coll.jHat_closed (compact_kContr η κ) (compact_contraction₁ η κ hL) x

/-- `composition_iso`: `x ↦ [ĵ x]` is a bijection of `𝖧₁ = H^*(M)` to `H^*(M)`. -/
theorem compact_composition_iso [FiniteDimensional 𝕜 F] (hL : 1 ≤ L) : Function.Bijective fun x : Hs =>
    classOf I F 𝕜 (⊤ : Opens M) ⟨compactJ η κ x, compactJ_closed η κ hL x⟩ := by
  have := finiteDimensional_DR (I := I) (F := F) (𝕜 := 𝕜) (M := M)
  have : FiniteDimensional 𝕜 Hs := η.finiteDimensional
  exact (compactData η κ).composition_iso (compact_kContr η κ) (compact_contraction₁ η κ hL)
    (resDR_self_bijective ⊤).2 (classOf_surjective le_rfl isClosed_closure.isCompact (subset_univ _)
      (resDR_self_bijective ⊤)) η.finrank_eq.symm

/-- **The data exist**: for a compact manifold there is a contraction as it is used above. -/
theorem compact_exists [FiniteDimensional 𝕜 F] : ∃ L, 1 ≤ L ∧ Nonempty (LeanCore.PairContraction
    (pair I F 𝕜 (le_refl (⊤ : Opens M)) (resDR_self_bijective ⊤) η) 1 L) := by
  obtain ⟨L₀, h⟩ := exists_pairContraction (le_refl (⊤ : Opens M)) isClosed_closure.isCompact (subset_univ _)
    (resDR_self_bijective ⊤) η one_pos
  exact ⟨max 1 L₀, le_max_left _ _, h _ (le_max_right _ _)⟩

end compact

section circle

open MetricExamples HodgeExamples

/-- The cohomology of the circle, in all degrees, has dimension 2. -/
theorem finrank_DR_circle : finrank ℝ (DR (𝓡 1) ℝ ℝ (⊤ : Opens Circle)) = 2 := by
  have hf : ∀ n : ℕ, FiniteDimensional ℝ (DeRhamCohomologyOn (𝓡 1) ℝ n ℝ (⊤ : Opens Circle).isOpen) := fun n =>
    DeRhamCohomology.finiteDimensional (𝓡 1) Circle ℝ n ℝ
  refine (Module.finrank_pi_fintype ℝ).trans ?_
  refine (Fin.sum_univ_eq_sum_range (fun n : ℕ => finrank ℝ
    (DeRhamCohomologyOn (𝓡 1) ℝ n ℝ (⊤ : Opens Circle).isOpen)) _).trans ?_
  rw [finrank_euclideanSpace_fin, Finset.sum_range_succ, Finset.sum_range_one]
  exact congrArg₂ (· + ·) finrank_deRham_circle_zero finrank_deRham_circle_one

/-- **The circle**: here `𝖧₁ = H^*(S¹) = ℝ²` is not zero, and the last claim gives closed forms `ĵ x`, linear in
`x ∈ ℝ²`, one in each class of `H^*(S¹)`. -/
theorem circle_example : ∃ (j : (Fin 2 → ℝ) →ₗ[ℝ] aForms (𝓡 1) ℝ ℝ (⊤ : Opens Circle))
    (hj : ∀ x, (cx (𝓡 1) ℝ ℝ (⊤ : Opens Circle)).d (j x) = 0),
      Function.Bijective fun x => classOf (𝓡 1) ℝ ℝ (⊤ : Opens Circle) ⟨j x, hj x⟩ := by
  have := finiteDimensional_DR (I := 𝓡 1) (F := ℝ) (𝕜 := ℝ) (M := Circle)
  have : Module.Free ℝ (DR (𝓡 1) ℝ ℝ (⊤ : Opens Circle)) := Module.Free.of_divisionRing _ _
  let η : DR (𝓡 1) ℝ ℝ (⊤ : Opens Circle) ≃ₗ[ℝ] (Fin 2 → ℝ) := (finBasisOfFinrankEq ℝ _ finrank_DR_circle).equivFun
  obtain ⟨L, hL, ⟨κ⟩⟩ := compact_exists η
  exact ⟨compactJ η κ, compactJ_closed η κ hL, compact_composition_iso η κ hL⟩

end circle

/-! ### Example 2: an interval covered by two intervals -/

section interval

/-- The nerve with the vertices `0`, `1` and the edge `{0, 1}`. -/
def segment : LeanCore.Nerve (Fin 2) where
  simp := {{0}, {1}, {0, 1}}
  ne := by decide
  down := by decide

/-- The vertex `0`. -/
def v₀ : segment.S := ⟨{0}, by decide⟩
/-- The vertex `1`. -/
def v₁ : segment.S := ⟨{1}, by decide⟩
/-- The edge. -/
def e₀₁ : segment.S := ⟨{0, 1}, by decide⟩

theorem segment_cases : ∀ i : segment.S, i = v₀ ∨ i = v₁ ∨ i = e₀₁ := by decide

theorem segment_lt : ∀ i j : segment.S, i < j → (i = v₀ ∨ i = v₁) ∧ j = e₀₁ := by decide

/-- `O_I^- = (-l, r)` with these numbers `l`: `O_0^- = (-8, 4)`, `O_1^- = (-4, 8)`, `O_{01}^- = (-2, 2)`. -/
noncomputable def lft (i : segment.S) : ℝ := if i = v₀ then 8 else if i = v₁ then 4 else 2
@[inherit_doc lft]
noncomputable def rgt (i : segment.S) : ℝ := if i = v₀ then 4 else if i = v₁ then 8 else 2

theorem lft_v₀ : lft v₀ = 8 := ite_eq_left rfl
theorem lft_v₁ : lft v₁ = 4 := (ite_eq_right (by decide)).trans (ite_eq_left rfl)
theorem lft_e₀₁ : lft e₀₁ = 2 := (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
theorem rgt_v₀ : rgt v₀ = 4 := ite_eq_left rfl
theorem rgt_v₁ : rgt v₁ = 8 := (ite_eq_right (by decide)).trans (ite_eq_left rfl)
theorem rgt_e₀₁ : rgt e₀₁ = 2 := (ite_eq_right (by decide)).trans (ite_eq_right (by decide))

theorem ends_bounds (i : segment.S) : 2 ≤ lft i ∧ lft i ≤ 8 ∧ 2 ≤ rgt i ∧ rgt i ≤ 8 := by
  obtain rfl | rfl | rfl := segment_cases i
  · rw [lft_v₀, rgt_v₀]; norm_num
  · rw [lft_v₁, rgt_v₁]; norm_num
  · rw [lft_e₀₁, rgt_e₀₁]; norm_num

theorem ends_lt {i j : segment.S} (h : i < j) : lft j + 2 ≤ lft i ∧ rgt j + 2 ≤ rgt i := by
  obtain ⟨rfl | rfl, rfl⟩ := segment_lt i j h
  · rw [lft_v₀, rgt_v₀, lft_e₀₁, rgt_e₀₁]; norm_num
  · rw [lft_v₁, rgt_v₁, lft_e₀₁, rgt_e₀₁]; norm_num

/-- The interval `(-a, b)`. -/
def ivl (a b : ℝ) : Opens ℝ := ⟨Ioo (-a) b, isOpen_Ioo⟩

theorem ivl_le {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) : ivl a' b' ≤ ivl a b :=
  Ioo_subset_Ioo (neg_le_neg ha) hb

theorem Ym_le_Yp : ivl 8 8 ≤ ivl 9 9 := ivl_le (by norm_num) (by norm_num)

theorem closure_ivl_subset {a b a' b' : ℝ} (ha : a' < a) (hb : b' < b) :
    IsCompact (closure (ivl a' b' : Set ℝ)) ∧ closure (ivl a' b' : Set ℝ) ⊆ ivl a b := by
  have h : closure (ivl a' b' : Set ℝ) ⊆ Icc (-a') b' := closure_minimal Ioo_subset_Icc_self isClosed_Icc
  exact ⟨isCompact_Icc.of_isClosed_subset isClosed_closure h, h.trans (Icc_subset_Ioo (neg_lt_neg ha) hb)⟩

/-- The value at `0` of a class of degree 0. -/
noncomputable def evalZero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : DR 𝓘(ℝ, ℝ) ℝ ℝ (ivl a b) →ₗ[ℝ] ℝ :=
  (DeRhamCohomologyOn.zeroEquivOfIsPreconnected (I := 𝓘(ℝ, ℝ)) (F := ℝ) (𝕜 := ℝ) (ivl a b).isOpen
    isPreconnected_Ioo (x₀ := (0 : ℝ)) ⟨neg_neg_of_pos ha, hb⟩).toLinearMap ∘ₗ LinearMap.proj 0

theorem evalZero_bijective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Function.Bijective (evalZero ha hb) := by
  let e := DeRhamCohomologyOn.zeroEquivOfIsPreconnected (I := 𝓘(ℝ, ℝ)) (F := ℝ) (𝕜 := ℝ) (ivl a b).isOpen
    isPreconnected_Ioo (x₀ := (0 : ℝ)) ⟨neg_neg_of_pos ha, hb⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    refine fun c hc => funext fun n => ?_
    induction n using Fin.cases with
    | zero => exact e.map_eq_zero_iff.1 hc
    | succ k =>
      have h := DeRhamCohomologyOn.subsingleton_of_starConvex (F := ℝ) (𝕜 := ℝ) (n := k) (ivl a b).isOpen
        ((convex_Ioo (-a) b).starConvex (x := (0 : ℝ)) ⟨neg_neg_of_pos ha, hb⟩)
      exact h.elim _ _
  · refine fun x => ⟨Pi.single 0 (e.symm x), ?_⟩
    exact (congrArg e (Pi.single_eq_same (M := fun n : Fin (finrank ℝ ℝ + 1) =>
      DeRhamCohomologyOn 𝓘(ℝ, ℝ) ℝ n ℝ (ivl a b).isOpen) 0 (e.symm x))).trans (e.apply_symm_apply x)

/-- **`H^*((-a, b)) = ℝ`**: the class of a constant function is mapped to the constant. -/
noncomputable def evalEquiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : DR 𝓘(ℝ, ℝ) ℝ ℝ (ivl a b) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective _ (evalZero_bijective ha hb)

theorem evalEquiv_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : DR 𝓘(ℝ, ℝ) ℝ ℝ (ivl a b)}
    {ω : closedForms 𝓘(ℝ, ℝ) ℝ 0 ℝ (ivl a b).isOpen} (h : c 0 = DeRhamCohomologyOn.mk ω) :
    evalEquiv ha hb c = ω.1 0 0 := by
  change DeRhamCohomologyOn.zeroEquivOfIsPreconnected (ivl a b).isOpen isPreconnected_Ioo
    (x₀ := (0 : ℝ)) ⟨neg_neg_of_pos ha, hb⟩ (c 0) = _
  rw [h]
  exact DeRhamCohomologyOn.zeroEquivOfIsPreconnected_mk _ _ _

theorem evalEquiv_res {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : ivl a' b' ≤ ivl a b) (c : DR 𝓘(ℝ, ℝ) ℝ ℝ (ivl a b)) :
    evalEquiv ha' hb' (resDR 𝓘(ℝ, ℝ) ℝ ℝ h c) = evalEquiv ha hb c := by
  obtain ⟨ω, hω⟩ := DeRhamCohomologyOn.mk_surjective (c 0)
  have h1 : resDR 𝓘(ℝ, ℝ) ℝ ℝ h c 0 = DeRhamCohomologyOn.mk ⟨ω.1, closedForms_mono (ivl a' b').isOpen h ω.2⟩ :=
    congrArg (DeRhamCohomologyOn.restrict (hV := (ivl a b).isOpen) (hU := (ivl a' b').isOpen) h) hω.symm
  exact (evalEquiv_eq ha' hb' h1).trans (evalEquiv_eq ha hb hω.symm).symm

theorem resDR_ivl_bijective {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : ivl a' b' ≤ ivl a b) : Function.Bijective (resDR 𝓘(ℝ, ℝ) ℝ ℝ h) := by
  have h1 : resDR 𝓘(ℝ, ℝ) ℝ ℝ h = fun c => (evalEquiv ha' hb').symm (evalEquiv ha hb c) :=
    funext fun c => (LinearEquiv.eq_symm_apply _).2 (evalEquiv_res ha hb ha' hb' h c)
  rw [h1]
  exact (evalEquiv ha' hb').symm.bijective.comp (evalEquiv ha hb).bijective

/-- The functions `ρ_0`, `ρ_1`: `ρ_0 = 1` for `x ≤ -1`, `ρ_0 = 0` for `x ≥ 1`, linear between, and
`ρ_1 = 1 - ρ_0`. -/
noncomputable def ρ₀ (x : ℝ) : ℝ := max 0 (min 1 ((1 - x) / 2))

theorem lipschitzWith_ρ₀ : LipschitzWith 1 ρ₀ := by
  have h : LipschitzWith 1 fun x : ℝ => (1 - x) / 2 := LipschitzWith.mk_one fun x y => by
    rw [Real.dist_eq, Real.dist_eq, show (1 - x) / 2 - (1 - y) / 2 = -((x - y) / 2) by ring, abs_neg, abs_div,
      abs_two]
    linarith [abs_nonneg (x - y)]
  exact (h.const_min 1).const_max 0

theorem ρ₀_nonneg (x : ℝ) : 0 ≤ ρ₀ x := le_max_left _ _
theorem ρ₀_le_one (x : ℝ) : ρ₀ x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem tsupport_ρ₀ : tsupport ρ₀ ⊆ Iic 1 := closure_minimal (fun x hx => by
  by_contra h
  refine hx (max_eq_left ((min_le_right _ _).trans ?_))
  have : 1 < x := not_le.1 h
  linarith) isClosed_Iic

theorem tsupport_ρ₁ : tsupport (fun x => 1 - ρ₀ x) ⊆ Ici (-1) := closure_minimal (fun x hx => by
  by_contra h
  have h1 : x < -1 := not_le.1 h
  have h2 : ρ₀ x = 1 := by
    unfold ρ₀
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  exact hx (sub_eq_zero.2 h2.symm)) isClosed_Ici

theorem mem_boundedLip_of_lipschitz {f : ℝ → ℝ} (h : LipschitzWith 1 f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    f ∈ boundedLip (I := 𝓘(ℝ, ℝ)) (M := ℝ) :=
  ⟨(mlocallyLipschitzOn_iff isOpen_univ).2 h.locallyLipschitz.locallyLipschitzOn, 1, fun x =>
    ⟨(Real.norm_of_nonneg (h0 x)).trans_le (h1 x), h.norm_mvfderiv_le x⟩⟩

/-- The two functions of the partition. -/
noncomputable def part₂ (a : Fin 2) : ℝ → ℝ := if a = 0 then ρ₀ else fun x => 1 - ρ₀ x

theorem part₂_zero : part₂ 0 = ρ₀ := ite_eq_left rfl
theorem part₂_one : part₂ 1 = fun x => 1 - ρ₀ x := ite_eq_right one_ne_zero

theorem lipschitzWith_part₂ (a : Fin 2) : LipschitzWith 1 (part₂ a) := by
  fin_cases a
  · exact lipschitzWith_ρ₀
  · exact (LipschitzWith.const' (K := 0) (1 : ℝ)).sub lipschitzWith_ρ₀ |>.weaken (zero_add 1).le

theorem part₂_mem (a : Fin 2) (x : ℝ) : 0 ≤ part₂ a x ∧ part₂ a x ≤ 1 := by
  fin_cases a
  · exact ⟨ρ₀_nonneg x, ρ₀_le_one x⟩
  · exact ⟨sub_nonneg.2 (ρ₀_le_one x), sub_le_self _ (ρ₀_nonneg x)⟩

theorem ends_pos (i : segment.S) : 0 < lft i ∧ 0 < rgt i ∧ 0 < lft i + 1 ∧ 0 < rgt i + 1 := by
  have h := ends_bounds i
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Om_le_Op (i : segment.S) : ivl (lft i) (rgt i) ≤ ivl (lft i + 1) (rgt i + 1) :=
  ivl_le (by linarith) (by linarith)

theorem Om_Op_bijective (i : segment.S) : Function.Bijective (resDR 𝓘(ℝ, ℝ) ℝ ℝ (Om_le_Op i)) :=
  resDR_ivl_bijective (ends_pos i).2.2.1 (ends_pos i).2.2.2 (ends_pos i).1 (ends_pos i).2.1 _

/-- The pairs of the example, with the norm of `H^*(O_I^+) = ℝ`. -/
noncomputable abbrev segPair (i : segment.S) := pair 𝓘(ℝ, ℝ) ℝ ℝ (Om_le_Op i) (Om_Op_bijective i)
  (evalEquiv (ends_pos i).2.2.1 (ends_pos i).2.2.2)

variable {L : ℝ} (κ : ∀ i, LeanCore.PairContraction (segPair i) 1 L)

/-- **The data of Lemma 15.4 for an interval covered by two intervals**: `Y₋ = (-8, 8)`, `Y₊ = (-9, 9)`,
`O_0^- = (-8, 4)`, `O_1^- = (-4, 8)`, `O_{01}^- = (-2, 2)`, and `O_I^+` is larger by 1 on both sides. -/
noncomputable def segData : CollationData (M := ℝ) 𝓘(ℝ, ℝ) ℝ ℝ segment fun _ => ℝ where
  Yp := ivl 9 9
  Ym := ivl 8 8
  Op i := ivl (lft i + 1) (rgt i + 1)
  Om i := ivl (lft i) (rgt i)
  Ym_le := Ym_le_Yp
  Om_le := Om_le_Op
  nested i j h := ivl_le (by linarith [ends_lt h]) (by linarith [ends_lt h])
  Op_le i _ := ivl_le (by linarith [ends_bounds i]) (by linarith [ends_bounds i])
  ρ := part₂
  ρ_mem a := mem_boundedLip_of_lipschitz (lipschitzWith_part₂ a) (fun x => (part₂_mem a x).1)
    fun x => (part₂_mem a x).2
  nonneg a x _ := (part₂_mem a x).1
  sum_one x _ := by rw [Fin.sum_univ_two, part₂_zero, part₂_one]; exact add_sub_cancel _ _
  supp_sub i x hx h := by
    have h0 : (0 : Fin 2) ∈ i.1 → x ≤ 1 := fun hi => tsupport_ρ₀ (part₂_zero ▸ h 0 hi)
    have h1 : (1 : Fin 2) ∈ i.1 → -1 ≤ x := fun hi => tsupport_ρ₁ (part₂_one ▸ h 1 hi)
    obtain ⟨hx1, hx2⟩ : -8 < x ∧ x < 8 := hx
    change -lft i < x ∧ x < rgt i
    obtain rfl | rfl | rfl := segment_cases i
    · rw [lft_v₀, rgt_v₀]
      exact ⟨hx1, by linarith [h0 (by decide)]⟩
    · rw [lft_v₁, rgt_v₁]
      exact ⟨by linarith [h1 (by decide)], hx2⟩
    · rw [lft_e₀₁, rgt_e₀₁]
      exact ⟨by linarith [h1 (by decide)], by linarith [h0 (by decide)]⟩
  supp_empty i h h' := (h' (by revert i; decide)).elim
  s _ := 1
  L _ := L
  bijective := Om_Op_bijective
  η i := evalEquiv (ends_pos i).2.2.1 (ends_pos i).2.2.2
  contraction := κ

theorem seg_kContr (i : segment.S) : LeanCore.KContr ((segData κ).contraction i)
    (jStd (segData κ) i) (kStd (segData κ) i) 1 0 :=
  kContr_std _ (fun _ => zero_le_one) i

/-- The sets `O_I^{++}`, larger than `O_I^+` by 1 on both sides. -/
noncomputable def segEnlargement : Enlargement (segData κ) where
  Opp i := ivl (lft i + 2) (rgt i + 2)
  anti i j h := ivl_le (by linarith [ends_lt h]) (by linarith [ends_lt h])
  Op_le i := ivl_le (by linarith) (by linarith)
  isCompact i := (closure_ivl_subset (a := lft i + 2) (b := rgt i + 2) (by linarith) (by linarith)).1
  closure_subset i := (closure_ivl_subset (by linarith) (by linarith)).2
  bijective i := resDR_ivl_bijective (by linarith [ends_pos i]) (by linarith [ends_pos i]) (ends_pos i).2.2.1
    (ends_pos i).2.2.2 _

/-- `collation_i`: `𝖲_Y 𝖱_Y u` is the restriction of `u` from `(-9, 9)` to `(-8, 8)`. -/
theorem seg_collation_i (u : aForms 𝓘(ℝ, ℝ) ℝ ℝ (ivl 9 9)) : (segData κ).coll.SY ((segData κ).coll.RY u) =
    (formSheaf 𝓘(ℝ, ℝ) ℝ ℝ).res Ym_le_Yp u :=
  (segData κ).collation_i.2.2.2.2.1 u

open Classical in
/-- `collation_pointwise`: here `K = 1` and `C₀ = C₁ = 1`, and the constant of the bound is 4. -/
theorem seg_collation_pointwise (z : ∀ i, (segData κ).coll.T i) :
    ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℝ) ℝ, x ∈ ivl 8 8 →
      ptNorm (O := ivl 8 8) ((segData κ).coll.SY z) x ≤ 4 * ∑ i : segment.S,
        if ∀ a ∈ i.1, x ∈ tsupport (part₂ a) then ptNorm (O := ivl (lft i) (rgt i)) ((κ i).S (z i)) x else 0 := by
  refine ((segData κ).collation_pointwise (C₀ := 1) (C₁ := 1) one_pos one_pos
    ⟨fun _ => one_pos, fun _ _ _ => (one_mul (1 : ℝ)).ge, fun _ _ _ => (one_mul (1 : ℝ)).ge⟩ (K := 1)
    (by decide) (fun a _ x _ => ?_) z).mono fun x hx hxY => ?_
  · exact ((lipschitzWith_part₂ a).norm_mvfderiv_le x).trans_eq (div_one (1 : ℝ)).symm
  · refine (hx hxY).trans_eq ?_
    have h1 : LeanCore.CoverData.cGlue 1 1 1 = 4 := by norm_num [LeanCore.CoverData.cGlue, Nat.factorial]
    rw [h1]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    exact (congrArg (· * _) (one_zpow _)).trans (one_mul _)

/-- The restriction maps `H^*(O_I^+) → H^*(O_J^+)` are the identity of `ℝ`. -/
theorem seg_cohRes {i j : segment.S} (h : i < j) (a : ℝ) : (segData κ).cohRes.r i j h a = a :=
  (evalEquiv_res (ends_pos i).2.2.1 (ends_pos i).2.2.2 (ends_pos j).2.2.1 (ends_pos j).2.2.2
    (((segData κ).nested i j h).trans (Om_le_Op i)) _).trans
      ((evalEquiv (ends_pos i).2.2.1 (ends_pos i).2.2.2).apply_symm_apply a)

/-- **`D_𝖤 = δ`**: the value on the edge is `x_1 - x_0`, the values on the vertices are zero. -/
theorem seg_DE (hL : 1 ≤ L) (x : segment.S → ℝ) :
    (segData κ).coll.DE (jStd (segData κ)) (kStd (segData κ)) x = fun j => if j = e₀₁ then x v₁ - x v₀ else 0 := by
  rw [DE_eq_δ (segData κ) (fun _ => rfl) (fun _ => rfl) hL (by decide)]
  funext j
  have hu : (Finset.univ : Finset segment.S) = {v₀, v₁, e₀₁} := by decide
  rw [LeanCore.Diagram.δ_apply, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  by_cases hj : j = e₀₁
  · subst hj
    rw [ite_eq_left rfl, show LeanCore.eps v₀.1 e₀₁.1 = -1 by decide, show LeanCore.eps v₁.1 e₀₁.1 = 1 by decide,
      show LeanCore.eps e₀₁.1 e₀₁.1 = 0 by decide, zero_smul, add_zero, one_smul, neg_one_smul,
      LeanCore.Diagram.rr_of_lt _ (show v₀ < e₀₁ by decide), LeanCore.Diagram.rr_of_lt _ (show v₁ < e₀₁ by decide)]
    refine (congrArg₂ (fun a b : ℝ => -a + b) (seg_cohRes κ (i := v₀) (j := e₀₁) (by decide) (x v₀))
      (seg_cohRes κ (i := v₁) (j := e₀₁) (by decide) (x v₁))).trans (neg_add_eq_sub _ _)
  · have h1 : ∀ i j : segment.S, j ≠ e₀₁ → LeanCore.eps i.1 j.1 = 0 := by decide
    rw [ite_eq_right hj, h1 _ j hj, h1 _ j hj, h1 _ j hj, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- `D_𝖤` is not zero. -/
theorem seg_DE_ne_zero (hL : 1 ≤ L) : (segData κ).coll.DE (jStd (segData κ)) (kStd (segData κ)) ≠ 0 := fun h => by
  have h1 := congrFun (seg_DE κ hL (Pi.single v₁ 1)) e₀₁
  rw [h, ite_eq_left rfl, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h1
  exact one_ne_zero ((sub_zero (1 : ℝ)).symm.trans h1.symm)

/-- `collation_ii`: the maps `𝖯, 𝖩, 𝖪` contract `(𝖳, D)` onto the complex `(C(𝒩; H^*), D_𝖤) = (ℝ³, δ)`. -/
theorem seg_collation_ii (hL : 1 ≤ L) : LeanCore.IsContraction (segData κ).coll.diaK.D
    ((segData κ).coll.DE (jStd (segData κ)) (kStd (segData κ))) ((segData κ).coll.PP (kStd (segData κ)))
    ((segData κ).coll.JJ (jStd (segData κ)) (kStd (segData κ))) ((segData κ).coll.KK (kStd (segData κ))) :=
  ((segData κ).collation_ii (seg_kContr κ) zero_le_one le_rfl
    (C₀ := 1) ⟨fun _ => one_pos, fun _ _ _ => (one_mul (1 : ℝ)).ge, fun _ _ _ => (one_mul (1 : ℝ)).ge⟩
    ⟨fun _ => one_pos.trans_le hL, fun _ _ _ => (one_mul L).ge, fun _ _ _ => (one_mul L).ge⟩ (fun _ => hL)
    (n := Nat.card segment.S) (K := 1) (fun i => Finite.card_subtype_le _) (by decide)).1

/-- `collation_iii`: the total complex of the smooth forms on the three intervals `O_I^{++}` is homotopy equivalent,
by local maps, to `(ℝ³, δ)`. -/
theorem seg_collation_iii : ∃ f g, LeanCore.LocalHtpyEquiv segment.idx
    (deRhamDiagram 𝓘(ℝ, ℝ) ℝ ℝ (segEnlargement κ).Opp (segEnlargement κ).anti).D
      ((segData κ).coll.DE (jStd (segData κ)) (kStd (segData κ))) f g := by
  obtain ⟨-, -, g, hg⟩ := (segData κ).collation_iii (seg_kContr κ) (segEnlargement κ)
  exact ⟨_, g, hg⟩

/-- `a ↦ (a, a, 0)` -/
noncomputable def segJ₁ : ℝ →ₗ[ℝ] segment.S → ℝ := LinearMap.pi fun i => if i = e₀₁ then 0 else LinearMap.id
/-- `(x_0, x_1, x_{01}) ↦ (0, x_{01}, 0)` -/
noncomputable def segK₁ : Module.End ℝ (segment.S → ℝ) :=
  LinearMap.pi fun i => if i = v₁ then LinearMap.proj e₀₁ else 0

theorem segJ₁_apply (a : ℝ) (i : segment.S) : segJ₁ a i = if i = e₀₁ then 0 else a := by
  change (if i = e₀₁ then (0 : ℝ →ₗ[ℝ] ℝ) else LinearMap.id) a = _
  split_ifs <;> rfl

theorem segK₁_apply (x : segment.S → ℝ) (i : segment.S) : segK₁ x i = if i = v₁ then x e₀₁ else 0 := by
  change (if i = v₁ then (LinearMap.proj e₀₁ : (segment.S → ℝ) →ₗ[ℝ] ℝ) else 0) x = _
  split_ifs <;> rfl

/-- The contraction of `(ℝ³, δ)` onto `(𝖧₁, 0)`, `𝖧₁ = ℝ`. -/
theorem seg_contraction₁ (hL : 1 ≤ L) :
    LeanCore.IsContraction ((segData κ).coll.DE (jStd (segData κ)) (kStd (segData κ))) (0 : Module.End ℝ ℝ)
      (LinearMap.proj v₀) segJ₁ segK₁ := by
  refine ⟨fun a => ?_, fun x => ?_, fun x => funext fun i => ?_⟩
  · rw [seg_DE κ hL, LinearMap.zero_apply, map_zero]
    funext j
    rw [segJ₁_apply, segJ₁_apply, ite_eq_right (show v₁ ≠ e₀₁ by decide), ite_eq_right (show v₀ ≠ e₀₁ by decide),
      sub_self, ite_self, Pi.zero_apply]
  · rw [seg_DE κ hL]
    change (if v₀ = e₀₁ then x v₁ - x v₀ else 0) = (0 : ℝ)
    rw [ite_eq_right (show v₀ ≠ e₀₁ by decide)]
  · rw [seg_DE κ hL, seg_DE κ hL, Pi.sub_apply, Pi.add_apply, segJ₁_apply, segK₁_apply, segK₁_apply, segK₁_apply]
    obtain rfl | rfl | rfl := segment_cases i
    · simp [show v₀ ≠ e₀₁ by decide, show v₀ ≠ v₁ by decide]
    · simp [show v₁ ≠ e₀₁ by decide]
    · simp [show e₀₁ ≠ v₁ by decide, show v₀ ≠ v₁ by decide]

/-- The map `ĵ` of Lemma 15.5. -/
noncomputable def segJ : ℝ →ₗ[ℝ] aForms 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8) :=
  (segData κ).coll.jHat (jStd (segData κ)) (kStd (segData κ)) segJ₁

/-- The map `p̂` of Lemma 15.5. -/
noncomputable def segP : aForms 𝓘(ℝ, ℝ) ℝ ℝ (ivl 9 9) →ₗ[ℝ] ℝ :=
  (segData κ).coll.pHat (kStd (segData κ)) (LinearMap.proj v₀)

/-- The map `k̂` of Lemma 15.5. -/
noncomputable def segK : aForms 𝓘(ℝ, ℝ) ℝ ℝ (ivl 9 9) →ₗ[ℝ] aForms 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8) :=
  (segData κ).coll.kHat (jStd (segData κ)) (kStd (segData κ)) segK₁

/-- `composition`: `u - ĵ p̂ u = d k̂ u + k̂ d u` on `(-8, 8)`, for `u ∈ 𝒜((-9, 9))`. -/
theorem seg_composition (hL : 1 ≤ L) (u : aForms 𝓘(ℝ, ℝ) ℝ ℝ (ivl 9 9)) :
    (formSheaf 𝓘(ℝ, ℝ) ℝ ℝ).res Ym_le_Yp u - segJ κ (segP κ u) =
      (cx 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8)).d (segK κ u) + segK κ ((cx 𝓘(ℝ, ℝ) ℝ ℝ (ivl 9 9)).d u) :=
  (segData κ).composition (seg_kContr κ) (seg_contraction₁ κ hL) u

theorem segJ_closed (hL : 1 ≤ L) (a : ℝ) : (cx 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8)).d (segJ κ a) = 0 :=
  (segData κ).coll.jHat_closed (seg_kContr κ) (seg_contraction₁ κ hL) a

/-- `composition_iso`: `a ↦ [ĵ a]` is a bijection of `𝖧₁ = ℝ` to `H^*((-8, 8))`. -/
theorem seg_composition_iso (hL : 1 ≤ L) : Function.Bijective fun a : ℝ =>
    classOf 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8) ⟨segJ κ a, segJ_closed κ hL a⟩ := by
  have h9 : (0 : ℝ) < 9 := by norm_num
  have h8 : (0 : ℝ) < 8 := by norm_num
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h := closure_ivl_subset (a := 10) (b := 10) (a' := 9) (b' := 9) (by norm_num) (by norm_num)
  exact (segData κ).composition_iso (seg_kContr κ) (seg_contraction₁ κ hL)
    (resDR_ivl_bijective h9 h9 h8 h8 _).2
    (classOf_surjective (ivl_le (by norm_num) (by norm_num)) h.1 h.2 (resDR_ivl_bijective h10 h10 h9 h9 _))
    (evalEquiv h8 h8).finrank_eq.symm

/-- **The data exist**: there are contractions of the three pairs with a common loss `L ≥ 1`. -/
theorem seg_exists : ∃ L, 1 ≤ L ∧ Nonempty (∀ i, LeanCore.PairContraction (segPair i) 1 L) := by
  have h : ∀ i : segment.S, ∃ L₀, ∀ L ≥ L₀, Nonempty (LeanCore.PairContraction (segPair i) 1 L) := fun i =>
    have hc := closure_ivl_subset (a := lft i + 1) (b := rgt i + 1) (a' := lft i) (b' := rgt i) (by linarith)
      (by linarith)
    exists_pairContraction (Om_le_Op i) hc.1 hc.2 (Om_Op_bijective i) _ one_pos
  choose L₀ hL₀ using h
  obtain ⟨B, hB⟩ := (Set.finite_range L₀).bddAbove
  exact ⟨max 1 B, le_max_left _ _, ⟨fun i => (hL₀ i _ ((hB (mem_range_self i)).trans (le_max_right _ _))).some⟩⟩

/-- **The interval**: the claims 4.4 and 4.5 with a nerve that has an edge, and with `D_𝖤 = δ ≠ 0`, give closed
forms `ĵ a`, linear in `a ∈ ℝ`, one in each class of `H^*((-8, 8)) = ℝ`. -/
theorem interval_example : ∃ (j : ℝ →ₗ[ℝ] aForms 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8))
    (hj : ∀ a, (cx 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8)).d (j a) = 0),
      Function.Bijective fun a => classOf 𝓘(ℝ, ℝ) ℝ ℝ (ivl 8 8) ⟨j a, hj a⟩ := by
  obtain ⟨L, hL, ⟨κ⟩⟩ := seg_exists
  exact ⟨segJ κ, segJ_closed κ hL, seg_composition_iso κ hL⟩

end interval

end Collation

end LeanBridge
