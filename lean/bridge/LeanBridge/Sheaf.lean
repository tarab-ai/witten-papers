/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The complexes `𝒜(O)` of the `L²` forms on the open sets `O` of a Riemannian manifold whose weak differential is
in `L²`, with the restrictions, the gluing over finite open covers and the products with bounded Lipschitz
functions `ρ` and with `dρ`: this is the structure `LeanCore.FormSheaf` for real forms (`formSheaf`), with all
its properties proved. The manifold need not be complete or oriented.
-/
import Geomlib.Hodge.BoundedHomotopy
import Geomlib.Manifold.LipschitzBound
import LeanBridge.Forms
import LeanCore.CollationIII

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

/-! ### The complex `𝒜(O)` -/

/-- The `L²` forms on `O` of all degrees `0, …, dim M`. -/
abbrev AllForms (O : Opens M) : Type _ :=
  PiLp 2 fun n : Fin (finrank ℝ E + 1) => LpForm I F n 2 ((riemannianVolume I M).restrict O)

/-- **The space `𝒜(O)`** of the `L²` forms on `O` whose weak differential is in `L²`. -/
def aForms (O : Opens M) : Submodule 𝕜 (AllForms I F O) where
  carrier := {u | ∀ n : Fin (finrank ℝ E + 1),
    u n ∈ (LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜).domain}
  zero_mem' _ := zero_mem _
  add_mem' h h' n := add_mem (h n) (h' n)
  smul_mem' c _ h n := Submodule.smul_mem _ c (h n)

variable {I F 𝕜}

theorem locHaar (O : Opens M) :
    IsLocallyHaarOn I (O : Set M) ((riemannianVolume I M).restrict (O : Set M)) :=
  isLocallyHaarOn_riemannianVolume.restrict O.isOpen (subset_univ _)

theorem aForms.ext_iff' {O : Opens M} {u v : aForms I F 𝕜 O} : u = v ↔ ∀ n, u.1 n = v.1 n :=
  ⟨fun h _ => h ▸ rfl, fun h => Subtype.ext (PiLp.ext h)⟩

/-- An equation between elements of `𝒜(O)`, in degree 0 and in the degrees `k + 1`. -/
theorem aForms.ext_cases {O : Opens M} {u v : aForms I F 𝕜 O} (h0 : u.1 0 = v.1 0)
    (h : ∀ k : Fin (finrank ℝ E), u.1 k.succ = v.1 k.succ) : u = v :=
  aForms.ext_iff'.2 fun n => Fin.cases h0 h n

theorem mem_domain {O : Opens M} {n : ℕ} {u : LpForm I F n 2 ((riemannianVolume I M).restrict O)}
    {v : LpForm I F (n + 1) 2 ((riemannianVolume I M).restrict O)} (h : MHasWeakExtDeriv I (O : Set M) u v) :
    u ∈ (LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜).domain :=
  (LpForm.mem_domain_extDeriv_iff (locHaar O)).2 ⟨v, h⟩

theorem extDeriv_mem_domain {O : Opens M} {n : ℕ}
    (u : (LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜).domain) :
    LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜 u ∈
      (LpForm.extDeriv I F (n + 1) 2 ((riemannianVolume I M).restrict O) O 𝕜).domain := by
  obtain ⟨x, -, hx⟩ := LpForm.extDeriv_mem_ker_extDeriv (locHaar O) u
  exact hx ▸ x.2

theorem extDeriv_extDeriv {O : Opens M} {n : ℕ}
    (u : (LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜).domain)
    (h : LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜 u ∈
      (LpForm.extDeriv I F (n + 1) 2 ((riemannianVolume I M).restrict O) O 𝕜).domain) :
    LpForm.extDeriv I F (n + 1) 2 ((riemannianVolume I M).restrict O) O 𝕜 ⟨_, h⟩ = 0 := by
  obtain ⟨x, h0, hx⟩ := LpForm.extDeriv_mem_ker_extDeriv (locHaar O) u
  have h1 : (⟨_, h⟩ : (LpForm.extDeriv I F (n + 1) 2 ((riemannianVolume I M).restrict O) O 𝕜).domain) = x :=
    Subtype.ext hx.symm
  rw [h1]
  exact h0

theorem exists_deriv {O : Opens M} (u : aForms I F 𝕜 O) (n : Fin (finrank ℝ E + 1)) :
    ∃ v : LpForm I F (n + 1) 2 ((riemannianVolume I M).restrict O),
      MHasWeakExtDeriv I (O : Set M) (u.1 n) v :=
  (LpForm.mem_domain_extDeriv_iff (locHaar O)).1 (u.2 n)

variable (I F 𝕜)

/-- The complex `𝒜(O)` with the weak differential. -/
noncomputable def cx (O : Opens M) : LeanCore.FormCx 𝕜 (aForms I F 𝕜 O) where
  d :=
    { toFun := fun u => ⟨WithLp.toLp 2 (Fin.cases 0 fun k =>
        LpForm.extDeriv I F k 2 ((riemannianVolume I M).restrict O) O 𝕜 ⟨u.1 k.castSucc, u.2 k.castSucc⟩),
        fun n => Fin.cases (zero_mem _) (fun k =>
          extDeriv_mem_domain _) n⟩
      map_add' := fun u v => aForms.ext_cases (add_zero _).symm fun k => by
        exact LinearPMap.map_add _ ⟨_, u.2 k.castSucc⟩ ⟨_, v.2 k.castSucc⟩
      map_smul' := fun c u => aForms.ext_cases (by exact (smul_zero c).symm) fun k => by
        exact LinearPMap.map_smul _ c ⟨_, u.2 k.castSucc⟩ }
  dd u := aForms.ext_cases rfl fun ⟨k, hk⟩ => by
    cases k with
    | zero => exact LinearPMap.map_zero _
    | succ k => exact extDeriv_extDeriv _ _

section deriv

variable {I F 𝕜} {O : Opens M}

/-- The component of degree `k + 1` of `du` is the weak differential of the component of degree `k`. -/
theorem hasDeriv (u : aForms I F 𝕜 O) (k : Fin (finrank ℝ E)) :
    MHasWeakExtDeriv I (O : Set M) (u.1 k.castSucc) (((cx I F 𝕜 O).d u).1 k.succ) :=
  LpForm.mhasWeakExtDeriv_extDeriv (locHaar O) ⟨_, u.2 k.castSucc⟩

theorem d_succ_eq {u : aForms I F 𝕜 O} {k : Fin (finrank ℝ E)}
    {v : LpForm I F (k + 1) 2 ((riemannianVolume I M).restrict O)}
    (h : MHasWeakExtDeriv I (O : Set M) (u.1 k.castSucc) v) : ((cx I F 𝕜 O).d u).1 k.succ = v :=
  (LpForm.extDeriv_eq_iff (locHaar O) (u := ⟨_, u.2 k.castSucc⟩)).2 h

theorem d_zero_eq (u : aForms I F 𝕜 O) : ((cx I F 𝕜 O).d u).1 0 = 0 := rfl

/-- The weak differential does not see changes on null sets. -/
theorem _root_.MHasWeakExtDeriv.congr_restrict {n : ℕ} {ω ω' : Form I M F n} {η η' : Form I M F (n + 1)}
    (h : MHasWeakExtDeriv I (O : Set M) ω η)
    (h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), ω x = ω' x)
    (h2 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), η x = η' x) :
    MHasWeakExtDeriv I (O : Set M) ω' η' :=
  h.congr_ae (locHaar O) subset_rfl (h1.mono fun _ hx _ => hx) (h2.mono fun _ hx _ => hx)

theorem ae_restrict_mono {O O' : Opens M} (h : O' ≤ O) {P : M → Prop}
    (hP : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), P x) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O' : Set M), P x :=
  ae_restrict_of_ae_restrict_of_subset h hP

end deriv

/-- The bounded, locally Lipschitz functions with bounded derivative. -/
def boundedLip : AddSubgroup (M → ℝ) where
  carrier := {ρ | MLocallyLipschitzOn I univ ρ ∧ ∃ C, ∀ x, ‖ρ x‖ ≤ C ∧ ‖mvfderiv I ρ x‖ ≤ C}
  zero_mem' := ⟨.const 0, 0, fun x => ⟨norm_zero.le, by
    have h : mvfderiv I (0 : M → ℝ) x = 0 := mfderiv_const
    rw [h, norm_zero]⟩⟩
  add_mem' := by
    rintro ρ ρ' ⟨h, C, hC⟩ ⟨h', C', hC'⟩
    exact ⟨h.add h', C + C', fun x => ⟨(norm_add_le _ _).trans (add_le_add (hC x).1 (hC' x).1),
      h.norm_mvfderiv_add_le h' (isLocallyHaarOn_riemannianVolume (I := I) (M := M)) isOpen_univ
        subset_rfl (fun x _ => (hC x).2) (fun x _ => (hC' x).2) (mem_univ x)⟩⟩
  neg_mem' := by
    rintro ρ ⟨h, C, hC⟩
    refine ⟨h.neg, C, fun x => ⟨(norm_neg _).trans_le (hC x).1, ?_⟩⟩
    have h1 : mvfderiv I (-ρ) x = -mvfderiv I ρ x := mfderiv_neg
    rw [h1, norm_neg]
    exact (hC x).2

variable {I} in
theorem boundedLip.memLp_smul (ρ : boundedLip (I := I) (M := M)) {O : Opens M} {n : ℕ}
    (u : LpForm I F n 2 ((riemannianVolume I M).restrict O)) :
    MemLpForm I (fun x => ρ.1 x • u x) 2 ((riemannianVolume I M).restrict O) := by
  obtain ⟨h, C, hC⟩ := ρ.2
  exact u.memLpForm.bdd_smul ((h.mono (subset_univ _)).aestronglyMeasurable (locHaar O))
    (Eventually.of_forall fun x => (hC x).1)

variable {I} in
theorem boundedLip.memLp_wedge (ρ : boundedLip (I := I) (M := M)) {O : Opens M} {n : ℕ}
    (u : LpForm I F n 2 ((riemannianVolume I M).restrict O)) :
    MemLpForm I (fun x => ContinuousAlternatingMap.oneWedge (mvfderiv I ρ.1 x) (u x)) 2
      ((riemannianVolume I M).restrict O) := by
  obtain ⟨h, C, hC⟩ := ρ.2
  exact u.memLpForm.oneWedge_mvfderiv (Eventually.of_forall fun x => (hC x).2)

section products

variable {I F 𝕜} {O : Opens M}

/-- The derivative of a function in `boundedLip` exists almost everywhere. -/
theorem boundedLip.ae_mdifferentiableAt (ρ : boundedLip (I := I) (M := M)) (O : Opens M) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), MDifferentiableAt I 𝓘(ℝ, ℝ) ρ.1 x :=
  ((locHaar O).ae_mdifferentiableAt isOpen_univ ρ.2.1).mono fun x hx => hx (mem_univ x)

theorem boundedLip.hasDeriv_smul (ρ : boundedLip (I := I) (M := M)) (u : aForms I F 𝕜 O)
    (k : Fin (finrank ℝ E)) : MHasWeakExtDeriv I (O : Set M)
      (boundedLip.memLp_smul F ρ (u.1 k.castSucc)).toLp
      ((boundedLip.memLp_wedge (n := k) F ρ (u.1 k.castSucc)).toLp +
        (boundedLip.memLp_smul (n := k + 1) F ρ (((cx I F 𝕜 O).d u).1 k.succ)).toLp :
          LpForm I F (k + 1) 2 ((riemannianVolume I M).restrict O)) := by
  refine ((hasDeriv u k).lipschitz_smul (ρ.2.1.mono (subset_univ _))).congr_restrict ?_ ?_
  · exact (LpForm.coeFn_toLp _).mono fun x hx => hx.symm
  · filter_upwards [LpForm.coeFn_add (boundedLip.memLp_wedge (n := k) F ρ (u.1 k.castSucc)).toLp
      (boundedLip.memLp_smul (n := k + 1) F ρ (((cx I F 𝕜 O).d u).1 k.succ)).toLp,
      LpForm.coeFn_toLp (boundedLip.memLp_wedge (n := k) F ρ (u.1 k.castSucc)),
      LpForm.coeFn_toLp (boundedLip.memLp_smul (n := k + 1) F ρ (((cx I F 𝕜 O).d u).1 k.succ))] with x h1 h2 h3
    rw [h1, h2, h3]

theorem boundedLip.hasDeriv_wedge (ρ : boundedLip (I := I) (M := M)) (u : aForms I F 𝕜 O)
    (k : Fin (finrank ℝ E)) : MHasWeakExtDeriv I (O : Set M)
      (boundedLip.memLp_wedge (n := k) F ρ (u.1 k.castSucc)).toLp
      (-(boundedLip.memLp_wedge (n := k + 1) F ρ (((cx I F 𝕜 O).d u).1 k.succ)).toLp :
          LpForm I F (k + 1 + 1) 2 ((riemannianVolume I M).restrict O)) := by
  refine ((hasDeriv u k).oneWedge_mvfderiv (ρ.2.1.mono (subset_univ _))).congr_restrict ?_ ?_
  · exact (LpForm.coeFn_toLp _).mono fun x hx => hx.symm
  · filter_upwards [LpForm.coeFn_neg (boundedLip.memLp_wedge (n := k + 1) F ρ (((cx I F 𝕜 O).d u).1 k.succ)).toLp,
      LpForm.coeFn_toLp (boundedLip.memLp_wedge (n := k + 1) F ρ (((cx I F 𝕜 O).d u).1 k.succ))] with x h1 h2
    rw [h1, h2]

theorem boundedLip.smul_mem (ρ : boundedLip (I := I) (M := M)) (u : aForms I F 𝕜 O)
    (n : Fin (finrank ℝ E + 1)) : (boundedLip.memLp_smul F ρ (u.1 n)).toLp ∈
      (LpForm.extDeriv I F n 2 ((riemannianVolume I M).restrict O) O 𝕜).domain := by
  obtain ⟨v, hv⟩ := exists_deriv u n
  refine mem_domain (v := ((boundedLip.memLp_wedge F ρ (u.1 n)).add (boundedLip.memLp_smul F ρ v)).toLp) ?_
  exact (hv.lipschitz_smul (ρ.2.1.mono (subset_univ _))).congr_restrict
    ((LpForm.coeFn_toLp _).mono fun x hx => hx.symm) ((LpForm.coeFn_toLp _).mono fun x hx => hx.symm)

theorem boundedLip.wedge_mem (ρ : boundedLip (I := I) (M := M)) (u : aForms I F 𝕜 O)
    (n : Fin (finrank ℝ E + 1)) : (boundedLip.memLp_wedge F ρ (u.1 n)).toLp ∈
      (LpForm.extDeriv I F (n + 1) 2 ((riemannianVolume I M).restrict O) O 𝕜).domain := by
  obtain ⟨v, hv⟩ := exists_deriv u n
  refine mem_domain (v := (boundedLip.memLp_wedge F ρ v).neg.toLp) ?_
  exact (hv.oneWedge_mvfderiv (ρ.2.1.mono (subset_univ _))).congr_restrict
    ((LpForm.coeFn_toLp _).mono fun x hx => hx.symm) ((LpForm.coeFn_toLp _).mono fun x hx => hx.symm)

variable {n : ℕ} (ρ ρ' : boundedLip (I := I) (M := M))
  (u v : LpForm I F n 2 ((riemannianVolume I M).restrict O))

theorem smul_toLp_add : (boundedLip.memLp_smul F ρ (u + v)).toLp =
    (boundedLip.memLp_smul F ρ u).toLp + (boundedLip.memLp_smul F ρ v).toLp := by
  rw [← LpForm.toLp_add, MemLpForm.toLp_eq_toLp_iff]
  filter_upwards [LpForm.coeFn_add u v] with x hx
  rw [hx, smul_add]

theorem smul_toLp_smul (c : 𝕜) : (boundedLip.memLp_smul F ρ (c • u)).toLp =
    c • (boundedLip.memLp_smul F ρ u).toLp := by
  rw [← LpForm.toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
  filter_upwards [LpForm.coeFn_smul c u] with x hx
  rw [hx, smul_comm]

theorem wedge_toLp_add : (boundedLip.memLp_wedge F ρ (u + v)).toLp =
    (boundedLip.memLp_wedge F ρ u).toLp + (boundedLip.memLp_wedge F ρ v).toLp := by
  rw [← LpForm.toLp_add, MemLpForm.toLp_eq_toLp_iff]
  filter_upwards [LpForm.coeFn_add u v] with x hx
  rw [hx, ContinuousAlternatingMap.oneWedge_add]

theorem wedge_toLp_smul (c : 𝕜) : (boundedLip.memLp_wedge F ρ (c • u)).toLp =
    c • (boundedLip.memLp_wedge F ρ u).toLp := by
  rw [← LpForm.toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
  filter_upwards [LpForm.coeFn_smul c u] with x hx
  rw [hx, ContinuousAlternatingMap.oneWedge_smul]

theorem add_smul_toLp : (boundedLip.memLp_smul F (ρ + ρ') u).toLp =
    (boundedLip.memLp_smul F ρ u).toLp + (boundedLip.memLp_smul F ρ' u).toLp := by
  rw [← LpForm.toLp_add, MemLpForm.toLp_eq_toLp_iff]
  exact Eventually.of_forall fun x => add_smul (ρ.1 x) (ρ'.1 x) (u x)

theorem add_wedge_toLp : (boundedLip.memLp_wedge F (ρ + ρ') u).toLp =
    (boundedLip.memLp_wedge F ρ u).toLp + (boundedLip.memLp_wedge F ρ' u).toLp := by
  rw [← LpForm.toLp_add, MemLpForm.toLp_eq_toLp_iff]
  filter_upwards [boundedLip.ae_mdifferentiableAt ρ O, boundedLip.ae_mdifferentiableAt ρ' O] with x h h'
  have h1 : mvfderiv I (ρ + ρ').1 x = mvfderiv I ρ.1 x + mvfderiv I ρ'.1 x := mfderiv_add h h'
  rw [h1, ContinuousAlternatingMap.add_oneWedge]

/-- `ρ u = c u` if `ρ = c` on `O`. -/
theorem smul_toLp_const {c : ℝ} (h : ∀ x ∈ O, ρ.1 x = c) : (boundedLip.memLp_smul F ρ u).toLp = c • u := by
  rw [LpForm.toLp_eq_iff]
  filter_upwards [LpForm.coeFn_smul c u, ae_restrict_mem O.isOpen.measurableSet] with x hx hxO
  rw [hx, h x hxO]

theorem smul_toLp_zero :
    (boundedLip.memLp_smul F ρ (0 : LpForm I F n 2 ((riemannianVolume I M).restrict O))).toLp = 0 := by
  rw [LpForm.toLp_eq_iff]
  filter_upwards [LpForm.coeFn_zero (I := I) (F := F) (n := n) (p := 2)
    (μ := (riemannianVolume I M).restrict O)] with x hx
  rw [hx, smul_zero]

theorem wedge_toLp_zero :
    (boundedLip.memLp_wedge F ρ (0 : LpForm I F n 2 ((riemannianVolume I M).restrict O))).toLp = 0 := by
  rw [LpForm.toLp_eq_iff]
  filter_upwards [LpForm.coeFn_zero (I := I) (F := F) (n := n) (p := 2)
    (μ := (riemannianVolume I M).restrict O), LpForm.coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2)
    (μ := (riemannianVolume I M).restrict O)] with x hx hx'
  rw [hx, hx', ContinuousAlternatingMap.oneWedge_zero]

/-- `dρ ∧ u = 0` if `ρ` is constant on `O`. -/
theorem wedge_toLp_const {c : ℝ} (h : ∀ x ∈ O, ρ.1 x = c) : (boundedLip.memLp_wedge F ρ u).toLp = 0 := by
  rw [LpForm.toLp_eq_iff]
  filter_upwards [LpForm.coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2)
    (μ := (riemannianVolume I M).restrict O), ae_restrict_mem O.isOpen.measurableSet] with x hx hxO
  have h1 : ρ.1 =ᶠ[𝓝 x] fun _ => c := eventually_of_mem (O.isOpen.mem_nhds hxO) h
  have h2 : mvfderiv I ρ.1 x = 0 := IsLocalExtr.mvfderiv_eq_zero
    (Or.inr (h1.mono fun y hy => by rw [hy, h1.self_of_nhds]))
  rw [hx, h2, ContinuousAlternatingMap.zero_oneWedge]

theorem smul_wedge_toLp : (boundedLip.memLp_smul F ρ (boundedLip.memLp_wedge F ρ' u).toLp).toLp =
    (boundedLip.memLp_wedge F ρ' (boundedLip.memLp_smul F ρ u).toLp).toLp := by
  rw [MemLpForm.toLp_eq_toLp_iff]
  filter_upwards [LpForm.coeFn_toLp (boundedLip.memLp_wedge F ρ' u),
    LpForm.coeFn_toLp (boundedLip.memLp_smul F ρ u)] with x h1 h2
  rw [h1, h2, ContinuousAlternatingMap.oneWedge_smul]

theorem wedge_wedge_toLp : (boundedLip.memLp_wedge F ρ (boundedLip.memLp_wedge F ρ' u).toLp).toLp =
    -(boundedLip.memLp_wedge F ρ' (boundedLip.memLp_wedge F ρ u).toLp).toLp := by
  rw [← LpForm.toLp_neg, MemLpForm.toLp_eq_toLp_iff]
  filter_upwards [LpForm.coeFn_toLp (boundedLip.memLp_wedge F ρ' u),
    LpForm.coeFn_toLp (boundedLip.memLp_wedge F ρ u)] with x h1 h2
  rw [h1, h2, ContinuousAlternatingMap.oneWedge_oneWedge_comm]

variable {O' : Opens M} (hO : O' ≤ O)

theorem res_smul_toLp : LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl)
    (boundedLip.memLp_smul F ρ u).toLp =
      (boundedLip.memLp_smul F ρ (LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u)).toLp := by
  refine LpForm.ext ?_
  filter_upwards [LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u,
    LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) (boundedLip.memLp_smul F ρ u).toLp,
    ae_restrict_mono hO (LpForm.coeFn_toLp (boundedLip.memLp_smul F ρ u)),
    LpForm.coeFn_toLp (boundedLip.memLp_smul F ρ (LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u))]
    with x h1 h2 h3 h4
  rw [h2, h3, h4, h1]

theorem res_wedge_toLp : LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl)
    (boundedLip.memLp_wedge F ρ u).toLp =
      (boundedLip.memLp_wedge F ρ (LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u)).toLp := by
  refine LpForm.ext ?_
  filter_upwards [LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u,
    LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) (boundedLip.memLp_wedge F ρ u).toLp,
    ae_restrict_mono hO (LpForm.coeFn_toLp (boundedLip.memLp_wedge F ρ u)),
    LpForm.coeFn_toLp (boundedLip.memLp_wedge F ρ (LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u))]
    with x h1 h2 h3 h4
  rw [h2, h3, h4, h1]

/-- The weak differential of the restriction. -/
theorem hasDeriv_res {v : LpForm I F (n + 1) 2 ((riemannianVolume I M).restrict O)}
    (h : MHasWeakExtDeriv I (O : Set M) u v) : MHasWeakExtDeriv I (O' : Set M)
      (LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u)
      (LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) v) :=
  (h.mono hO O'.isOpen).congr_restrict
    ((LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) u).mono fun _ hx => hx.symm)
    ((LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono hO le_rfl) v).mono fun _ hx => hx.symm)

end products

section glue

variable {I F 𝕜} {O : Opens M} {S : Set (Opens M)}

/-- A form in `𝒜(O)` is zero if its restrictions to the sets of a finite open cover are zero. -/
theorem aForms.sep (hS : S.Finite) (hSO : ∀ B ∈ S, B ≤ O) (hcov : ∀ x ∈ O, ∃ B ∈ S, x ∈ B)
    (u : aForms I F 𝕜 O) (h : ∀ B (hB : B ∈ S) (n : Fin (finrank ℝ E + 1)),
      LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono (hSO B hB) le_rfl) (u.1 n) = 0) : u = 0 := by
  refine aForms.ext_iff'.2 fun n => LpForm.ext ?_
  have h1 : ∀ᵐ x ∂riemannianVolume I M, ∀ B ∈ S, x ∈ B → u.1 n x = 0 := by
    refine (ae_ball_iff hS.countable).2 fun B hB => ?_
    have h2 := LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono (hSO B hB) le_rfl) (u.1 n)
    rw [h B hB n] at h2
    refine (ae_restrict_iff' B.isOpen.measurableSet).1 ?_
    filter_upwards [h2, LpForm.coeFn_zero (I := I) (F := F) (n := n) (p := 2)
      (μ := (riemannianVolume I M).restrict B)] with x hx hx'
    exact hx.symm.trans hx'
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem O.isOpen.measurableSet,
    LpForm.coeFn_zero (I := I) (F := F) (n := n) (p := 2) (μ := (riemannianVolume I M).restrict O)]
    with x hx hxO h0
  obtain ⟨B, hB, hxB⟩ := hcov x hxO
  exact (hx B hB hxB).trans h0.symm

/-- **Gluing over a finite open cover.** -/
theorem aForms.glue (hS : S.Finite) (hSO : ∀ B ∈ S, B ≤ O) (hcov : ∀ x ∈ O, ∃ B ∈ S, x ∈ B)
    (t : ∀ B ∈ S, aForms I F 𝕜 B)
    (h : ∀ B (hB : B ∈ S) B' (hB' : B' ∈ S) (n : Fin (finrank ℝ E + 1)),
      LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono (inf_le_left : B ⊓ B' ≤ B) le_rfl) ((t B hB).1 n) =
        LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono (inf_le_right : B ⊓ B' ≤ B') le_rfl) ((t B' hB').1 n)) :
    ∃ u : aForms I F 𝕜 O, ∀ B (hB : B ∈ S) (n : Fin (finrank ℝ E + 1)),
      LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono (hSO B hB) le_rfl) (u.1 n) = (t B hB).1 n := by
  have : Finite S := hS
  -- gluing of forms in `L²` on the members of the cover
  have glue : ∀ {n : ℕ} (w : ∀ B : S, LpForm I F n 2 ((riemannianVolume I M).restrict B.1)),
      (∀ B B' : S, ∀ᵐ x ∂(riemannianVolume I M).restrict (B.1 ⊓ B'.1 : Opens M), w B x = w B' x) →
      ∃ u : LpForm I F n 2 ((riemannianVolume I M).restrict O), ∀ B : S,
        ∀ᵐ x ∂(riemannianVolume I M).restrict B.1, u x = w B x := by
    intro n w hw
    have hle : ∀ B : S, ((riemannianVolume I M).restrict (O : Set M)).restrict (B.1 : Set M) ≤
        (riemannianVolume I M).restrict (B.1 : Set M) := fun B =>
      (Measure.restrict_restrict_of_subset (hSO B.1 B.2)).le
    have h1 : ∀ B : S, ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), x ∈ (B.1 : Set M) →
        LpForm.ofMeasureLE 𝕜 (hle B) (w B) x = w B x := fun B =>
      (ae_restrict_iff' B.1.isOpen.measurableSet).1 (LpForm.coeFn_ofMeasureLE 𝕜 (hle B) (w B))
    obtain ⟨u, hu, -⟩ := LpForm.existsUnique_forall_ae_eq (I := I) (F := F) (p := 2)
      (μ := (riemannianVolume I M).restrict (O : Set M)) (V := fun B : S => (B.1 : Set M))
      (fun B => B.1.isOpen) ((ae_restrict_mem O.isOpen.measurableSet).mono fun x hx => by
        obtain ⟨B, hB, hxB⟩ := hcov x hx
        exact ⟨⟨B, hB⟩, hxB⟩) (fun B => LpForm.ofMeasureLE 𝕜 (hle B) (w B)) fun B B' => by
      filter_upwards [h1 B, h1 B', ae_restrict_of_ae ((ae_restrict_iff'
        (B.1 ⊓ B'.1).isOpen.measurableSet).1 (hw B B'))] with x h2 h3 h4 hx hx'
      rw [h2 hx, h3 hx', h4 ⟨hx, hx'⟩]
    refine ⟨u, fun B => ?_⟩
    have h2 : ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), x ∈ (B.1 : Set M) → u x = w B x := by
      filter_upwards [hu B, h1 B] with x h3 h4 hx
      rw [h3 hx, h4 hx]
    rw [← ae_restrict_iff' B.1.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset (hSO B.1 B.2)] at h2
    exact h2
  have h1 : ∀ (n : Fin (finrank ℝ E + 1)) (B B' : S),
      ∀ᵐ x ∂(riemannianVolume I M).restrict (B.1 ⊓ B'.1 : Opens M),
        (t B.1 B.2).1 n x = (t B'.1 B'.2).1 n x := fun n B B' => by
    have h2 := LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono
      (inf_le_left : B.1 ⊓ B'.1 ≤ B.1) le_rfl) ((t B.1 B.2).1 n)
    rw [h B.1 B.2 B'.1 B'.2 n] at h2
    filter_upwards [h2, LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono
      (inf_le_right : B.1 ⊓ B'.1 ≤ B'.1) le_rfl) ((t B'.1 B'.2).1 n)] with x h3 h4
    exact h3.symm.trans h4
  choose dt hdt using fun (B : S) (n : Fin (finrank ℝ E + 1)) => exists_deriv (t B.1 B.2) n
  choose u hu using fun n : Fin (finrank ℝ E + 1) => glue (fun B : S => (t B.1 B.2).1 n) (h1 n)
  choose v hv using fun n : Fin (finrank ℝ E + 1) => glue (fun B : S => dt B n) fun B B' => by
    have h3 := ((hdt B n).mono (inf_le_left : B.1 ⊓ B'.1 ≤ B.1) (B.1 ⊓ B'.1).isOpen).congr_restrict
      (h1 n B B') (Eventually.of_forall fun _ => rfl)
    have h4 := (hdt B' n).mono (inf_le_right : B.1 ⊓ B'.1 ≤ B'.1) (B.1 ⊓ B'.1).isOpen
    filter_upwards [h3.unique_ae h4 (locHaar (B.1 ⊓ B'.1)),
      ae_restrict_mem (B.1 ⊓ B'.1).isOpen.measurableSet] with x hx hxB using hx hxB
  refine ⟨⟨WithLp.toLp 2 u, fun n => mem_domain (v := v n) ?_⟩, fun B hB n => LpForm.ext ?_⟩
  · refine LpForm.mhasWeakExtDeriv_of_forall (V := fun B : S => (B.1 : Set M)) O.isOpen
      (fun x hx => ?_) fun B => ?_
    · obtain ⟨B, hB, hxB⟩ := hcov x hx
      exact mem_iUnion.2 ⟨⟨B, hB⟩, hxB⟩
    · exact (hdt B n).congr_restrict ((hu n B).mono fun _ hx => hx.symm)
        ((hv n B).mono fun _ hx => hx.symm)
  · filter_upwards [LpForm.coeFn_ofMeasureLE 𝕜 (Measure.restrict_mono (hSO B hB) le_rfl) (u n),
      hu n ⟨B, hB⟩] with x h2 h3
    exact h2.trans h3

variable (ρ ρ' : boundedLip (I := I) (M := M)) (u : aForms I F 𝕜 O)

/-- The product with `dρ`: the operator `wdg` of `formSheaf`. -/
noncomputable def wdgForm : aForms I F 𝕜 O :=
  ⟨WithLp.toLp 2 (Fin.cases 0 fun k => (boundedLip.memLp_wedge F ρ (u.1 k.castSucc)).toLp),
    fun n => Fin.cases (zero_mem _) (fun k => boundedLip.wedge_mem ρ u k.castSucc) n⟩

/-- The product with `ρ`: the operator `mul` of `formSheaf`. -/
noncomputable def mulForm : aForms I F 𝕜 O :=
  ⟨WithLp.toLp 2 fun n => (boundedLip.memLp_smul F ρ (u.1 n)).toLp, boundedLip.smul_mem ρ u⟩

/-- The restriction: the operator `res` of `formSheaf`. -/
noncomputable def resForm {O' : Opens M} (h : O' ≤ O) : aForms I F 𝕜 O' :=
  ⟨WithLp.toLp 2 fun n => LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono h le_rfl) (u.1 n),
    fun n => mem_domain (hasDeriv_res _ h (exists_deriv u n).choose_spec)⟩

theorem resForm_mulForm {O' : Opens M} (h : O' ≤ O) :
    resForm (mulForm ρ u) h = mulForm ρ (resForm u h) :=
  aForms.ext_iff'.2 fun n => res_smul_toLp ρ (u.1 n) h

theorem resForm_wdgForm {O' : Opens M} (h : O' ≤ O) :
    resForm (wdgForm ρ u) h = wdgForm ρ (resForm u h) :=
  aForms.ext_cases (map_zero _) fun k => res_wedge_toLp ρ (u.1 k.castSucc) h

theorem mulForm_wdgForm : mulForm ρ (wdgForm ρ' u) = wdgForm ρ' (mulForm ρ u) :=
  aForms.ext_cases (smul_toLp_zero ρ) fun k => smul_wedge_toLp ρ ρ' (u.1 k.castSucc)

theorem d_mulForm : (cx I F 𝕜 O).d (mulForm ρ u) = wdgForm ρ u + mulForm ρ ((cx I F 𝕜 O).d u) :=
  aForms.ext_cases ((zero_add _).trans (smul_toLp_zero ρ)).symm fun k =>
    d_succ_eq (boundedLip.hasDeriv_smul ρ u k)

theorem wdgForm_wdgForm : wdgForm ρ (wdgForm ρ' u) = -wdgForm ρ' (wdgForm ρ u) := by
  refine aForms.ext_cases (by exact neg_zero.symm) fun ⟨k, hk⟩ => ?_
  cases k with
  | zero =>
    exact (wedge_toLp_zero _).trans ((congrArg _ (wedge_toLp_zero _)).trans neg_zero).symm
  | succ k => exact wedge_wedge_toLp _ _ _

theorem wdgForm_self : wdgForm ρ (wdgForm ρ u) = 0 := by
  have h : (2 : 𝕜) • wdgForm ρ (wdgForm ρ u) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 (wdgForm_wdgForm ρ ρ u)
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem d_wdgForm : (cx I F 𝕜 O).d (wdgForm ρ u) = -wdgForm ρ ((cx I F 𝕜 O).d u) := by
  refine aForms.ext_cases (by exact neg_zero.symm) fun ⟨k, hk⟩ => ?_
  cases k with
  | zero =>
    exact (LinearPMap.map_zero _).trans ((congrArg _ (wedge_toLp_zero _)).trans neg_zero).symm
  | succ k => exact d_succ_eq (boundedLip.hasDeriv_wedge ρ u ⟨k, by omega⟩)

end glue

/-- **The system of the complexes `𝒜(O)`**, with the restrictions, the products `ρ u` and `dρ ∧ u`. The size
of `dρ` near the point `m` is `limsup |dρ|(x)` for `x → m`. -/
noncomputable def formSheaf : LeanCore.FormSheaf 𝕜 M (fun O : Opens M => aForms I F 𝕜 O) where
  cx := cx I F 𝕜
  res {O O'} h :=
    { toFun := fun u => ⟨WithLp.toLp 2 fun n => LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono h le_rfl) (u.1 n),
        fun n => mem_domain (hasDeriv_res _ h (exists_deriv u n).choose_spec)⟩
      map_add' := fun u v => aForms.ext_iff'.2 fun n => map_add _ _ _
      map_smul' := fun c u => aForms.ext_iff'.2 fun n => by
        exact map_smul (LpForm.ofMeasureLE 𝕜 (Measure.restrict_mono h le_rfl)) c (u.1 n) }
  res_self u := aForms.ext_iff'.2 fun n => LpForm.ofMeasureLE_self _
  res_res h h' u := aForms.ext_iff'.2 fun n => LpForm.ofMeasureLE_ofMeasureLE _ _ _
  res_d h u := (aForms.ext_cases (map_zero _).symm fun k =>
    d_succ_eq (hasDeriv_res _ h (hasDeriv u k))).symm
  res_le h u := by
    refine (PiLp.norm_eq_of_L2 _).trans_le ?_
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _)
      (LpForm.norm_ofMeasureLE_le 𝕜 _ (u.1 n)) 2)).trans_eq (PiLp.norm_eq_of_L2 u.1).symm
  sep O S hS hSO hcov u h := aForms.sep hS hSO hcov u fun B hB n => aForms.ext_iff'.1 (h B hB) n
  glue O S hS hSO hcov t h := by
    obtain ⟨u, hu⟩ := aForms.glue hS hSO hcov t fun B hB B' hB' n => aForms.ext_iff'.1 (h B hB B' hB') n
    exact ⟨u, fun B hB => aForms.ext_iff'.2 (hu B hB)⟩
  Lip := boundedLip (I := I)
  mul O :=
    { toFun := fun ρ =>
        { toFun := fun u => ⟨WithLp.toLp 2 fun n => (boundedLip.memLp_smul F ρ (u.1 n)).toLp, boundedLip.smul_mem ρ u⟩
          map_add' := fun u v => aForms.ext_iff'.2 fun n => smul_toLp_add _ _ _
          map_smul' := fun c u => aForms.ext_iff'.2 fun n => smul_toLp_smul _ _ c }
      map_zero' := LinearMap.ext fun u => aForms.ext_iff'.2 fun n =>
        (smul_toLp_const (c := 0) _ _ fun _ _ => rfl).trans (zero_smul ℝ _)
      map_add' := fun ρ ρ' => LinearMap.ext fun u => aForms.ext_iff'.2 fun n => add_smul_toLp _ _ _ }
  wdg O :=
    { toFun := fun ρ =>
        { toFun := fun u => ⟨WithLp.toLp 2 (Fin.cases 0 fun k =>
            (boundedLip.memLp_wedge F ρ (u.1 k.castSucc)).toLp), fun n => Fin.cases (zero_mem _)
              (fun k => boundedLip.wedge_mem ρ u k.castSucc) n⟩
          map_add' := fun u v => aForms.ext_cases (by exact (add_zero _).symm) fun k => by
            exact wedge_toLp_add _ _ _
          map_smul' := fun c u => aForms.ext_cases (by exact (smul_zero c).symm) fun k => by
            exact wedge_toLp_smul _ _ c }
      map_zero' := LinearMap.ext fun u => aForms.ext_cases rfl fun k =>
        wedge_toLp_const (c := 0) _ _ fun _ _ => rfl
      map_add' := fun ρ ρ' => LinearMap.ext fun u => aForms.ext_cases (by exact (add_zero _).symm) fun k =>
        add_wedge_toLp _ _ _ }
  grad ρ m := limsup (fun x => ‖mvfderiv I ρ.1 x‖) (𝓝 m)
  res_mul h ρ u := resForm_mulForm ρ u h
  res_wdg h ρ u := resForm_wdgForm ρ u h
  mul_const O ρ n h u := aForms.ext_iff'.2 fun k =>
    (smul_toLp_const _ _ h).trans (Int.cast_smul_eq_zsmul ℝ n (u.1 k))
  wdg_const O ρ c h u := aForms.ext_cases rfl fun k => wedge_toLp_const _ _ h
  mul_wdg O ρ ρ' u := mulForm_wdgForm ρ ρ' u
  wdg_wdg O ρ ρ' u := wdgForm_wdgForm ρ ρ' u
  wdg_self O ρ u := wdgForm_self ρ u
  d_mul O ρ u := d_mulForm ρ u
  d_wdg O ρ u := d_wdgForm ρ u


end Collation

end LeanBridge
