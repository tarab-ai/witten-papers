/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The class of a closed form of `𝒜(O)` in the de Rham cohomology of `O` (`classOf`), its compatibility with the
restrictions, and what `lean-core` needs from it: the pairs `O₋ ⊂ O₊` (`pair`), the data of Lemma 15.4
(`CollationData`), and the restriction maps of the cohomology (`CollationData.cohRes`).
-/
import Geomlib.Hodge.DeRhamRestrict
import LeanBridge.Mixed
import LeanBridge.Sheaf

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### Cohomology -/

/-- The de Rham cohomology `H^*(O)` of all degrees. -/
abbrev DR (O : Opens M) : Type _ := ∀ n : Fin (finrank ℝ E + 1), DeRhamCohomologyOn I F n 𝕜 O.isOpen

/-- The restriction `H^*(O) → H^*(O')`. -/
noncomputable def resDR {O O' : Opens M} (h : O' ≤ O) : DR I F 𝕜 O →ₗ[𝕜] DR I F 𝕜 O' :=
  LinearMap.pi fun n => DeRhamCohomologyOn.restrict (hV := O.isOpen) (hU := O'.isOpen) h ∘ₗ
    LinearMap.proj n

section cls

variable {I F 𝕜} {O : Opens M} {n : ℕ}

/-- The class in `H^n(O)` of a closed form with coefficients in `L²_loc(O)`. -/
noncomputable def cls (O : Opens M) (u : Form I M F n)
    (hu : u ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 O.isOpen) : DeRhamCohomologyOn I F n 𝕜 O.isOpen :=
  (DeRhamCohomologyOn.equivLoc F n 𝕜 (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    (subset_univ (O : Set M)) O.isOpen).symm (Submodule.Quotient.mk ⟨u, hu⟩)

variable {u v : Form I M F n} (hu : u ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 O.isOpen)
  (hv : v ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 O.isOpen)

theorem cls_eq_zero_iff :
    cls O u hu = 0 ↔ u ∈ LpForm.locExact I F (riemannianVolume I M) 𝕜 O.isOpen n :=
  DeRhamCohomologyOn.equivLoc_symm_mk_eq_zero_iff _ _ _ _

theorem cls_add : cls O (u + v) (add_mem hu hv) = cls O u hu + cls O v hv := by
  unfold cls
  rw [← map_add]
  rfl

theorem cls_smul (c : 𝕜) : cls O (c • u) (Submodule.smul_mem _ c hu) = c • cls O u hu := by
  unfold cls
  rw [← map_smul]
  rfl

variable {hu hv} in
/-- The class does not see changes on null sets. -/
theorem cls_congr (h : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), u x = v x) :
    cls O u hu = cls O v hv := by
  refine congrArg _ ((Submodule.Quotient.eq _).2 ?_)
  refine LpForm.mem_locExact_of_ae_eq_zero (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    (subset_univ (O : Set M)) ?_
  exact ((ae_restrict_iff' O.isOpen.measurableSet).1 h).mono fun x hx hxO => sub_eq_zero.2 (hx hxO)

theorem restrict_cls {O' : Opens M} (h : O' ≤ O) :
    DeRhamCohomologyOn.restrict (hV := O.isOpen) (hU := O'.isOpen) h (cls O u hu) =
      cls O' u (LpForm.locClosed_mono O'.isOpen h hu) :=
  DeRhamCohomologyOn.restrict_equivLoc_symm _ _ _ _ h ⟨u, hu⟩

/-- The class of a smooth closed form. -/
theorem mk_eq_cls (ω : closedForms I F n 𝕜 O.isOpen) : DeRhamCohomologyOn.mk ω =
    cls O ω.1 (closedForms_le_locClosed isLocallyHaarOn_riemannianVolume (subset_univ _) O.isOpen ω.2) := by
  rw [cls, LinearEquiv.eq_symm_apply]
  exact DeRhamCohomologyOn.equivLoc_mk _ _ _ _

/-- A closed form of `𝒜(O)` is a closed form with coefficients in `L²_loc(O)`, in every degree. -/
theorem mem_locClosed {u : aForms I F 𝕜 O} (hu : (cx I F 𝕜 O).d u = 0) (n : Fin (finrank ℝ E + 1)) :
    (u.1 n : Form I M F n) ∈ LpForm.locClosed I F n (riemannianVolume I M) 𝕜 O.isOpen := by
  refine ⟨fun K hK _ => (u.1 n).memLpForm.mono_measure (Measure.restrict_mono hK le_rfl), ?_⟩
  induction n using Fin.lastCases with
  | last =>
    obtain ⟨v, hv⟩ := exists_deriv u (Fin.last _)
    exact hv.congr (fun _ _ => rfl) fun x _ =>
      congrFun (form_eq_zero (Nat.lt_succ_self _) (v : Form I M F (finrank ℝ E + 1))) x
  | cast k =>
    have h := hasDeriv u k
    rw [hu] at h
    exact h.congr_restrict (Eventually.of_forall fun _ => rfl) LpForm.coeFn_zero

/-- The class of `dw` is zero, in every degree. -/
theorem d_mem_locExact (w : aForms I F 𝕜 O) (n : Fin (finrank ℝ E + 1)) :
    (((cx I F 𝕜 O).d w).1 n : Form I M F n) ∈
      LpForm.locExact I F (riemannianVolume I M) 𝕜 O.isOpen n := by
  induction n using Fin.cases with
  | zero =>
    have h : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
        (((cx I F 𝕜 O).d w).1 0 : Form I M F 0) x = 0 := LpForm.coeFn_zero
    exact (ae_restrict_iff' O.isOpen.measurableSet).1 h
  | succ k =>
    exact ⟨fun K hK _ => (((cx I F 𝕜 O).d w).1 k.succ).memLpForm.mono_measure
      (Measure.restrict_mono hK le_rfl), w.1 k.castSucc, fun K hK _ =>
      (w.1 k.castSucc).memLpForm.mono_measure (Measure.restrict_mono hK le_rfl), hasDeriv w k⟩

end cls

/-- **The class in `H^*(O)` of a closed form in `𝒜(O)`**, by the theorem that forms with coefficients in
`L²_loc` compute the de Rham cohomology. -/
noncomputable def classOf (O : Opens M) : LinearMap.ker (cx I F 𝕜 O).d →ₗ[𝕜] DR I F 𝕜 O where
  toFun u n := (DeRhamCohomologyOn.equivLoc F n 𝕜 (isLocallyHaarOn_riemannianVolume (I := I) (M := M))
    (subset_univ (O : Set M)) O.isOpen).symm (Submodule.Quotient.mk ⟨u.1.1 n, mem_locClosed u.2 n⟩)
  map_add' u v := funext fun n => (cls_congr (hv := add_mem (mem_locClosed u.2 n) (mem_locClosed v.2 n))
    (LpForm.coeFn_add (u.1.1 n) (v.1.1 n))).trans (cls_add _ _)
  map_smul' c u := funext fun n => (cls_congr (hv := Submodule.smul_mem _ c (mem_locClosed u.2 n))
    (LpForm.coeFn_smul c (u.1.1 n))).trans (cls_smul _ c)

theorem classOf_apply {O : Opens M} (u : LinearMap.ker (cx I F 𝕜 O).d) (n : Fin (finrank ℝ E + 1)) :
    classOf I F 𝕜 O u n = cls O (u.1.1 n) (mem_locClosed u.2 n) := rfl

/-- The class of `dw` is zero. -/
theorem classOf_d {O : Opens M} (w : aForms I F 𝕜 O) :
    classOf I F 𝕜 O ⟨(cx I F 𝕜 O).d w, (cx I F 𝕜 O).dd w⟩ = 0 :=
  funext fun n => (cls_eq_zero_iff _).2 (d_mem_locExact w n)

/-- The class of the restriction is the restriction of the class. -/
theorem classOf_res {O O' : Opens M} (h : O' ≤ O) (u : aForms I F 𝕜 O) (hu : (cx I F 𝕜 O).d u = 0)
    (hu' : (cx I F 𝕜 O').d ((formSheaf I F 𝕜).res h u) = 0) :
    classOf I F 𝕜 O' ⟨(formSheaf I F 𝕜).res h u, hu'⟩ = resDR I F 𝕜 h (classOf I F 𝕜 O ⟨u, hu⟩) :=
  funext fun n => (cls_congr (hv := LpForm.locClosed_mono O'.isOpen h (mem_locClosed hu n))
    (LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono h le_rfl) (u.1 n))).trans
      (restrict_cls (mem_locClosed hu n) h).symm

theorem resDR_resDR {O O' O'' : Opens M} (h : O' ≤ O) (h' : O'' ≤ O') (c : DR I F 𝕜 O) :
    resDR I F 𝕜 h' (resDR I F 𝕜 h c) = resDR I F 𝕜 (h'.trans h) c :=
  funext fun n => DeRhamCohomologyOn.restrict_restrict h' h (c n)

/-- **The pair `O₋ ⊂ O₊`**, for which `H^*(O₊) → H^*(O₋)` is an isomorphism. The common value of the
cohomology is identified by `η` with a normed space `Hs`: this is the choice of a norm on `H^*(O₊)`. -/
noncomputable def pair {Hs : Type*} [NormedAddCommGroup Hs] [NormedSpace 𝕜 Hs] {Op Om : Opens M}
    (h : Om ≤ Op) (hb : Function.Bijective (resDR I F 𝕜 h)) (η : DR I F 𝕜 Op ≃ₗ[𝕜] Hs) :
    LeanCore.Pair (cx I F 𝕜 Op) (cx I F 𝕜 Om) Hs where
  res := (formSheaf I F 𝕜).res h
  res_d := (formSheaf I F 𝕜).res_d h
  res_le := (formSheaf I F 𝕜).res_le h
  clp := η.toLinearMap ∘ₗ classOf I F 𝕜 Op
  clm := η.toLinearMap ∘ₗ (LinearEquiv.ofBijective _ hb).symm.toLinearMap ∘ₗ classOf I F 𝕜 Om
  clm_exact w := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, classOf_d, map_zero, map_zero]
  cl_res u hu := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    refine congrArg η ((congrArg _ (classOf_res I F 𝕜 h u hu _)).trans ?_)
    exact (LinearEquiv.ofBijective _ hb).symm_apply_apply (classOf I F 𝕜 Op ⟨u, hu⟩)

/-! ### The data of Lemma 15.4 -/

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **The data of Lemma 15.4 (collation)**: `Y₋ ⊂ Y₊`; for the simplices `I` of the nerve pairs
`O_I^- ⊂ O_I^+` with contractions of size `s_I` and loss `L_I`, with `O_J^+ ⊂ O_I^-` for `I ⊊ J`;
functions `ρ_a ≥ 0` with sum `1` on `Y₋`, such that `Y₋ ∩ ⋂_{a ∈ I} supp ρ_a` is contained in `O_I^-` if `I`
is a simplex, and is empty if not. -/
structure CollationData (𝒩 : LeanCore.Nerve V) (Hs : 𝒩.S → Type*) [∀ i, NormedAddCommGroup (Hs i)]
    [∀ i, NormedSpace 𝕜 (Hs i)] where
  Yp : Opens M
  Ym : Opens M
  Op : 𝒩.S → Opens M
  Om : 𝒩.S → Opens M
  Ym_le : Ym ≤ Yp
  Om_le : ∀ i, Om i ≤ Op i
  /-- (15.9) -/
  nested : ∀ i j, i < j → Op j ≤ Om i
  Op_le : ∀ i, 𝒩.idx.rk i = 0 → Op i ≤ Yp
  ρ : V → M → ℝ
  ρ_mem : ∀ a, ρ a ∈ boundedLip (I := I) (M := M)
  nonneg : ∀ a, ∀ x ∈ Ym, 0 ≤ ρ a x
  sum_one : ∀ x ∈ Ym, ∑ a, ρ a x = 1
  supp_sub : ∀ i : 𝒩.S, ∀ x ∈ Ym, (∀ a ∈ i.1, x ∈ tsupport (ρ a)) → x ∈ Om i
  supp_empty : ∀ i : Finset V, i.Nonempty → i ∉ 𝒩.simp → ∀ x ∈ Ym, ¬ ∀ a ∈ i, x ∈ tsupport (ρ a)
  s : 𝒩.S → ℝ
  L : 𝒩.S → ℝ
  /-- `H^*(O_I^+) → H^*(O_I^-)` is an isomorphism -/
  bijective : ∀ i, Function.Bijective (resDR I F 𝕜 (Om_le i))
  /-- the choice of a norm on `H^*(O_I^+)` -/
  η : ∀ i, DR I F 𝕜 (Op i) ≃ₗ[𝕜] Hs i
  contraction : ∀ i, LeanCore.PairContraction (pair I F 𝕜 (Om_le i) (bijective i) (η i)) (s i) (L i)

variable {I F 𝕜} {𝒩 : LeanCore.Nerve V} {Hs : 𝒩.S → Type*} [∀ i, NormedAddCommGroup (Hs i)]
  [∀ i, NormedSpace 𝕜 (Hs i)]

namespace CollationData

variable (C : CollationData (M := M) I F 𝕜 𝒩 Hs)

/-- The data in the form of the abstract lemma. -/
noncomputable def coll : LeanCore.CollData (formSheaf (M := M) I F 𝕜) 𝒩 Hs where
  Om := C.Om
  anti i j h := (C.Om_le j).trans (C.nested i j h)
  Y := C.Ym
  ρ a := ⟨C.ρ a, C.ρ_mem a⟩
  nonneg := C.nonneg
  sum_one := C.sum_one
  supp_sub := C.supp_sub
  supp_empty := C.supp_empty
  Op := C.Op
  hpm := C.Om_le
  nested := C.nested
  Yp := C.Yp
  hY := C.Ym_le
  hYv := C.Op_le
  s := C.s
  L := C.L
  P i := pair I F 𝕜 (C.Om_le i) (C.bijective i) (C.η i)
  P_res _ _ := rfl
  k := C.contraction

/-- The restriction maps `H^*(O_I) → H^*(O_J)` for `I ⊊ J`. -/
noncomputable def cohRes : LeanCore.CollData.CohRes C.coll where
  r i j h := (C.η j).toLinearMap ∘ₗ resDR I F 𝕜 ((C.nested i j h).trans (C.Om_le i)) ∘ₗ
    (C.η i).symm.toLinearMap
  cl i j h u hu := by
    have h1 : ∃ c, resDR I F 𝕜 (C.Om_le i) c = classOf I F 𝕜 (C.Om i) ⟨u, hu⟩ ∧
        (C.coll.P i).clm ⟨u, hu⟩ = C.η i c :=
      ⟨(LinearEquiv.ofBijective _ (C.bijective i)).symm (classOf I F 𝕜 (C.Om i) ⟨u, hu⟩),
        (LinearEquiv.ofBijective _ (C.bijective i)).apply_symm_apply _, rfl⟩
    obtain ⟨c, hc, h2⟩ := h1
    rw [h2, LinearMap.comp_apply, LinearMap.comp_apply]
    refine congrArg (C.η j) ((classOf_res I F 𝕜 (C.nested i j h) u hu _).trans ?_)
    rw [← hc, resDR_resDR]
    exact congrArg _ ((C.η i).symm_apply_apply c).symm

end CollationData

end Collation

end LeanBridge
