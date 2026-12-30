/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The diagram of the de Rham complexes of a decreasing family of open sets (`deRhamDiagram`), the larger sets
`O_I^{++}` of Lemma 15.4 (iii) (`Enlargement`), and the restriction of the smooth forms on them to the
complexes `𝒜(O_I^+)` (`Enlargement.toSmooth`): every class of `H^*(O_I^+)` has a smooth representative on
`O_I^{++}`, and a smooth closed form there which is exact on `O_I^+` is exact.
-/
import LeanBridge.Classes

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

variable {I F 𝕜}

variable {V : Type*} [Fintype V] [LinearOrder V]

variable {𝒩 : LeanCore.Nerve V} {Hs : 𝒩.S → Type*} [∀ i, NormedAddCommGroup (Hs i)]
  [∀ i, NormedSpace 𝕜 (Hs i)]

/-! ### The de Rham complexes of the sets `O_I^{++}` -/

variable (I F 𝕜) in
/-- The smooth forms of degree `n` on the open set `O`, extended by zero to `M`. -/
def smoothForms (O : Opens M) (n : ℕ) : Submodule 𝕜 (Form I M F n) where
  carrier := {ω | ContMDiffFormOn I ∞ ω O ∧ ∀ x ∉ O, ω x = 0}
  zero_mem' := ⟨.zero, fun _ _ => rfl⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x hx => (congrArg₂ _ (h.2 x hx) (h'.2 x hx)).trans (add_zero _)⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x hx => (congrArg _ (h.2 x hx)).trans (smul_zero c)⟩

section cut

variable {n : ℕ} {O O' : Opens M}

open Classical in
/-- The form `ω` on `O`, extended by zero. -/
noncomputable def cut (O : Opens M) (ω : Form I M F n) : Form I M F n := fun x => if x ∈ O then ω x else 0

theorem cut_of_mem {ω : Form I M F n} {x : M} (hx : x ∈ O) : cut O ω x = ω x := ite_eq_left hx

theorem cut_of_notMem {ω : Form I M F n} {x : M} (hx : x ∉ O) : cut O ω x = 0 := ite_eq_right hx

theorem cut_mem {ω : Form I M F n} (h : ContMDiffFormOn I ∞ ω (O : Set M)) :
    cut O ω ∈ smoothForms I F 𝕜 O n :=
  ⟨h.congr fun _ hx => cut_of_mem hx, fun _ hx => cut_of_notMem hx⟩

theorem mextDeriv_cut {ω : Form I M F n} {x : M} (hx : x ∈ O) :
    mextDeriv I (cut O ω) x = mextDeriv I ω x :=
  mextDeriv_congr (eventually_of_mem (O.isOpen.mem_nhds hx) fun _ hy => cut_of_mem hy)

/-- Smooth forms on `O` are equal if they are equal at the points of `O`. -/
theorem smoothForms.ext' {ω η : smoothForms I F 𝕜 O n} (h : ∀ x ∈ O, ω.1 x = η.1 x) : ω = η :=
  Subtype.ext (funext fun x => by
    by_cases hx : x ∈ O
    · exact h x hx
    · rw [ω.2.2 x hx, η.2.2 x hx])

theorem smoothForms.contMDiff (ω : smoothForms I F 𝕜 O n) : ContMDiffFormOn I ∞ ω.1 (O : Set M) := ω.2.1

theorem mextDeriv_add_of_mem (ω η : smoothForms I F 𝕜 O n) {x : M} (hx : x ∈ O) :
    mextDeriv I (ω + η).1 x = mextDeriv I ω.1 x + mextDeriv I η.1 x :=
  mextDeriv_add (ω.2.1.mdifferentiableFormAt O.isOpen (by simp) hx)
    (η.2.1.mdifferentiableFormAt O.isOpen (by simp) hx)

end cut

open Classical in
variable (I F 𝕜) in
/-- **The diagram of the de Rham complexes `Ω^*(O_I)`** of a decreasing family of open sets. -/
noncomputable def deRhamDiagram (Opp : 𝒩.S → Opens M) (hOpp : ∀ i j, i < j → Opp j ≤ Opp i) :
    LeanCore.Diagram 𝕜 𝒩 fun i => ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (Opp i) n where
  d i :=
    { toFun := fun ω => Fin.cases 0 fun k =>
        ⟨fun x => if x ∈ Opp i then mextDeriv I (ω k.castSucc).1 x else 0,
          cut_mem ((ω k.castSucc).2.1.mextDeriv (Opp i).isOpen le_rfl)⟩
      map_add' := fun ω η => funext fun n => Fin.cases (add_zero _).symm (fun k => smoothForms.ext' fun x hx =>
        (cut_of_mem hx).trans ((mextDeriv_add_of_mem _ _ hx).trans
          (congrArg₂ _ (cut_of_mem hx).symm (cut_of_mem hx).symm))) n
      map_smul' := fun c ω => funext fun n => Fin.cases (by exact (smul_zero c).symm) (fun k => smoothForms.ext' fun x hx =>
        (cut_of_mem hx).trans ((mextDeriv_const_smul c).trans (congrArg _ (cut_of_mem hx).symm))) n }
  dd i ω := by
    refine funext fun n => ?_
    induction n using Fin.cases with
    | zero => rfl
    | succ k =>
      obtain ⟨k, hk⟩ := k
      refine smoothForms.ext' fun x hx => (cut_of_mem hx).trans ?_
      cases k with
      | zero => exact mextDeriv_zero
      | succ k =>
        exact (mextDeriv_cut hx).trans
          (mextDeriv_mextDeriv (ω ⟨k, by omega⟩).2.1 (Opp i).isOpen (by simp) hx)
  r i j h :=
    { toFun := fun ω n => ⟨fun x => if x ∈ Opp j then (ω n).1 x else 0,
        cut_mem ((ω n).2.1.mono (hOpp i j h))⟩
      map_add' := fun ω η => funext fun n => smoothForms.ext' fun x hx =>
        (cut_of_mem hx).trans (congrArg₂ (· + ·) (cut_of_mem (ω := (ω n).1) hx).symm
          (cut_of_mem (ω := (η n).1) hx).symm)
      map_smul' := fun c ω => funext fun n => smoothForms.ext' fun x hx =>
        (cut_of_mem hx).trans (congrArg (c • ·) (cut_of_mem (ω := (ω n).1) hx).symm) }
  r_d i j h ω := funext fun n => Fin.cases (smoothForms.ext' fun x hx => cut_of_mem hx)
    (fun k => smoothForms.ext' fun x hx => (cut_of_mem hx).trans ((cut_of_mem (hOpp i j h hx)).trans
      ((cut_of_mem hx).trans (mextDeriv_cut hx)).symm)) n
  r_r i j k h h' ω := funext fun n => smoothForms.ext' fun x hx =>
    (cut_of_mem hx).trans ((cut_of_mem (hOpp j k h' hx)).trans (cut_of_mem hx).symm)

/-- The sets `O_I^{++}` of Lemma 15.4 (iii): they contain the closure of `O_I^+` as a compact subset, are
decreasing in `I`, and have the same cohomology. -/
structure Enlargement (C : CollationData (M := M) I F 𝕜 𝒩 Hs) where
  Opp : 𝒩.S → Opens M
  anti : ∀ i j, i < j → Opp j ≤ Opp i
  Op_le : ∀ i, C.Op i ≤ Opp i
  isCompact : ∀ i, IsCompact (closure (C.Op i : Set M))
  closure_subset : ∀ i, closure (C.Op i : Set M) ⊆ Opp i
  bijective : ∀ i, Function.Bijective (resDR I F 𝕜 (Op_le i))

section toSmooth

variable {O O' : Opens M}

theorem smoothForms.locMemLp {n : ℕ} (ω : smoothForms I F 𝕜 O n) :
    LocMemLpFormOn I ω.1 2 (riemannianVolume I M) (O : Set M) :=
  (ω.2.1.of_le (by simp)).locMemLpFormOn_of_isLocallyHaarOn
    (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) O.isOpen (subset_univ _) 2

/-- The weak differential of a smooth form. -/
theorem smoothForms.hasWeakDeriv (h : O' ≤ O) {n : ℕ} (ω : smoothForms I F 𝕜 O n) :
    MHasWeakExtDeriv I (O' : Set M) ω.1 (mextDeriv I ω.1) :=
  (MHasWeakExtDeriv.of_contMDiffFormOn O.isOpen (ω.2.1.of_le (by simp))).mono h O'.isOpen

/-- The differential of a smooth form on `O`, extended by zero. -/
noncomputable def smoothD {n : ℕ} (ω : smoothForms I F 𝕜 O n) : smoothForms I F 𝕜 O (n + 1) :=
  ⟨cut O (mextDeriv I ω.1), cut_mem (ω.2.1.mextDeriv O.isOpen le_rfl)⟩

variable (hc : IsCompact (closure (O' : Set M))) (hs : closure (O' : Set M) ⊆ O)

include hc hs in
/-- A smooth form on `O` is in `L²(O')` if the closure of `O'` is a compact subset of `O`. -/
theorem smoothForms.memLp {n : ℕ} (ω : smoothForms I F 𝕜 O n) :
    MemLpForm I ω.1 2 ((riemannianVolume I M).restrict O') :=
  (smoothForms.locMemLp ω _ hs hc).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- The weak differential of the restriction of a smooth form to `O'`. -/
theorem smoothForms.hasDeriv_toLp {n : ℕ} (ω : smoothForms I F 𝕜 O n) : MHasWeakExtDeriv I (O' : Set M)
    (smoothForms.memLp hc hs ω).toLp (smoothForms.memLp hc hs (smoothD ω)).toLp := by
  refine (smoothForms.hasWeakDeriv (subset_closure.trans hs) ω).congr_restrict
    ((LpForm.coeFn_toLp _).mono fun x hx => hx.symm) ?_
  filter_upwards [LpForm.coeFn_toLp (smoothForms.memLp hc hs (smoothD ω)),
    ae_restrict_mem O'.isOpen.measurableSet] with x hx hxO
  exact (hx.trans (cut_of_mem (hs (subset_closure hxO)))).symm

theorem smoothForms.mem_domain {n : ℕ} (ω : smoothForms I F 𝕜 O n) : (smoothForms.memLp hc hs ω).toLp ∈
    (LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O') O' 𝕜).domain :=
  Collation.mem_domain (smoothForms.hasDeriv_toLp hc hs ω)

end toSmooth

namespace Enlargement

variable {C : CollationData (M := M) I F 𝕜 𝒩 Hs} (X : Enlargement C) (i : 𝒩.S)

/-- The restriction to `𝒜(O_I^+)` of a family of smooth forms on `O_I^{++}`. -/
noncomputable def restr (ω : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n) :
    aForms I F 𝕜 (C.Op i) :=
  ⟨WithLp.toLp 2 fun n => (smoothForms.memLp (X.isCompact i) (X.closure_subset i) (ω n)).toLp,
    fun n => smoothForms.mem_domain (X.isCompact i) (X.closure_subset i) (ω n)⟩

theorem restr_d (ω : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n) :
    X.restr i ((deRhamDiagram I F 𝕜 X.Opp X.anti).d i ω) = (cx I F 𝕜 (C.Op i)).d (X.restr i ω) :=
  aForms.ext_cases rfl fun k => by
    exact (d_succ_eq (u := X.restr i ω) (k := k)
      (smoothForms.hasDeriv_toLp (X.isCompact i) (X.closure_subset i) (ω k.castSucc))).symm

theorem restr_res {i j : 𝒩.S} (h : i < j) (hij : C.Op j ≤ C.Op i)
    (ω : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n) :
    X.restr j ((deRhamDiagram I F 𝕜 X.Opp X.anti).r i j h ω) = (formSheaf I F 𝕜).res hij (X.restr i ω) := by
  refine aForms.ext_iff'.2 fun n => (LpForm.toLp_eq_iff _).2 ?_
  filter_upwards [ae_restrict_mem (C.Op j).isOpen.measurableSet,
    LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono hij le_rfl)
      (smoothForms.memLp (X.isCompact i) (X.closure_subset i) (ω n)).toLp,
    ae_restrict_mono hij (LpForm.coeFn_toLp (smoothForms.memLp (X.isCompact i) (X.closure_subset i) (ω n)))]
    with x hx h1 h2
  exact (cut_of_mem (X.Op_le j hx)).trans (h1.trans h2).symm

/-- The class of the restriction of a closed smooth form is the restriction of its class. -/
theorem classOf_restr (ω : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n)
    (hω : ∀ n : Fin (finrank ℝ E + 1), (ω n).1 ∈ closedForms I F n 𝕜 (X.Opp i).isOpen)
    (h : (cx I F 𝕜 (C.Op i)).d (X.restr i ω) = 0) :
    classOf I F 𝕜 (C.Op i) ⟨X.restr i ω, h⟩ =
      resDR I F 𝕜 (X.Op_le i) fun n => DeRhamCohomologyOn.mk ⟨(ω n).1, hω n⟩ :=
  funext fun n => by
    refine Eq.trans ?_ (mk_eq_cls ⟨(ω n).1, closedForms_mono (C.Op i).isOpen (X.Op_le i) (hω n)⟩).symm
    exact cls_congr (LpForm.coeFn_toLp _)

/-- Every class of `H^*(O_I^+)` is the class of the restriction of a closed smooth form on `O_I^{++}`. -/
theorem exists_smooth (x : Hs i) : ∃ ω : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n,
    (deRhamDiagram I F 𝕜 X.Opp X.anti).d i ω = 0 ∧ ∃ h : (cx I F 𝕜 (C.Op i)).d (X.restr i ω) = 0,
      C.η i (classOf I F 𝕜 (C.Op i) ⟨X.restr i ω, h⟩) = x := by
  obtain ⟨c, hc⟩ := (X.bijective i).2 ((C.η i).symm x)
  choose w hw using fun n : Fin (finrank ℝ E + 1) => DeRhamCohomologyOn.mk_surjective (c n)
  let ω : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n := fun n =>
    ⟨cut (X.Opp i) (w n).1, cut_mem (w n).2.1⟩
  have hω : ∀ n : Fin (finrank ℝ E + 1), (ω n).1 ∈ closedForms I F n 𝕜 (X.Opp i).isOpen := fun n =>
    mem_closedForms_congr (w n).2 fun y hy => cut_of_mem hy
  have h1 : (deRhamDiagram I F 𝕜 X.Opp X.anti).d i ω = 0 :=
    funext fun n => by
      induction n using Fin.cases with
      | zero => rfl
      | succ k => exact smoothForms.ext' fun y hy => (cut_of_mem hy).trans ((hω k.castSucc).2 y hy)
  have h2 : (cx I F 𝕜 (C.Op i)).d (X.restr i ω) = 0 := by
    rw [← X.restr_d, h1]
    exact aForms.ext_iff'.2 fun n => rfl
  refine ⟨ω, h1, h2, ?_⟩
  have h3 : (fun n => DeRhamCohomologyOn.mk ⟨(ω n).1, hω n⟩ : DR I F 𝕜 (X.Opp i)) = c :=
    funext fun n => (DeRhamCohomologyOn.mk_eq_mk_of_eqOn fun y hy => cut_of_mem hy).trans (hw n)
  rw [X.classOf_restr i ω hω, h3, hc, LinearEquiv.apply_symm_apply]

/-- A closed smooth form on `O_I^{++}` whose class on `O_I^+` is zero is exact. -/
theorem exists_primitive (ω : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n)
    (h1 : (deRhamDiagram I F 𝕜 X.Opp X.anti).d i ω = 0) (h : (cx I F 𝕜 (C.Op i)).d (X.restr i ω) = 0)
    (h2 : C.η i (classOf I F 𝕜 (C.Op i) ⟨X.restr i ω, h⟩) = 0) :
    ∃ v, ω = (deRhamDiagram I F 𝕜 X.Opp X.anti).d i v := by
  have hω : ∀ n : Fin (finrank ℝ E + 1), (ω n).1 ∈ closedForms I F n 𝕜 (X.Opp i).isOpen := fun n => by
    refine ⟨(ω n).2.1, fun y hy => ?_⟩
    induction n using Fin.lastCases with
    | last => exact congrFun (form_eq_zero (Nat.lt_succ_self _) _) y
    | cast k =>
      exact (cut_of_mem hy).symm.trans
        (congrFun (congrArg Subtype.val (congrFun h1 k.succ)) y)
  rw [LinearEquiv.map_eq_zero_iff, X.classOf_restr i ω hω] at h2
  have h3 := (injective_iff_map_eq_zero _).1 (X.bijective i).1 _ h2
  have h4 : ∀ n : Fin (finrank ℝ E + 1), (ω n).1 ∈ exactForms I F 𝕜 (X.Opp i).isOpen n := fun n =>
    DeRhamCohomologyOn.mk_eq_zero_iff.1 (congrFun h3 n)
  choose α hα hαω using fun k : Fin (finrank ℝ E) => h4 k.succ
  let v : ∀ n : Fin (finrank ℝ E + 1), smoothForms I F 𝕜 (X.Opp i) n := fun n =>
    Fin.lastCases 0 (fun k => ⟨cut (X.Opp i) (α k), cut_mem (hα k)⟩) n
  have hv : ∀ k : Fin (finrank ℝ E), v k.castSucc = ⟨cut (X.Opp i) (α k), cut_mem (hα k)⟩ := fun k =>
    Fin.lastCases_castSucc ..
  refine ⟨v, funext fun n => ?_⟩
  induction n using Fin.cases with
  | zero => exact smoothForms.ext' (h4 0)
  | succ k =>
    refine smoothForms.ext' fun y hy => (Eq.trans (cut_of_mem hy) ?_).symm
    refine (congrFun (congrArg (fun w : smoothForms I F 𝕜 (X.Opp i) k => mextDeriv I w.1) (hv k)) y).trans ?_
    exact (mextDeriv_cut hy).trans (hαω k y hy)

end Enlargement

/-- The restriction of the smooth forms on `O_I^{++}` to `𝒜(O_I^+)`. -/
noncomputable def Enlargement.toSmooth {C : CollationData (M := M) I F 𝕜 𝒩 Hs} (X : Enlargement C) :
    LeanCore.CollData.SmoothDiagram C.coll (deRhamDiagram I F 𝕜 X.Opp X.anti) where
  φ i :=
    { toFun := fun ω => ⟨WithLp.toLp 2 fun n => MemLpForm.toLp (I := I) (ω := (ω n).1)
        (smoothForms.memLp (X.isCompact i) (X.closure_subset i) (ω n)),
          fun n => smoothForms.mem_domain (X.isCompact i) (X.closure_subset i) (ω n)⟩
      map_add' := fun _ _ => aForms.ext_iff'.2 fun _ => rfl
      map_smul' := fun _ _ => aForms.ext_iff'.2 fun _ => rfl }
  φ_d i ω := X.restr_d i ω
  φ_res i j h ω := X.restr_res h ((C.nested i j h).trans (C.Om_le i)) ω
  surj i x := X.exists_smooth i x
  inj i ω h1 h2 := h2.elim fun h h3 => X.exists_primitive i ω h1 h h3

end Collation

end LeanBridge
