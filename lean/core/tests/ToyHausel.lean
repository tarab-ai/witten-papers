/-
Context (true and complete): pure mathematics; a one-point model which satisfies all the assumptions of a theorem
of lean-core, with closed forms which are not 0: the assumptions do not contradict each other.
Written by the reader of the project.   Run: lake env lean tests/ToyHausel.lean
-/
import LeanCore
open LeanCore MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
noncomputable section
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev mu0 : Measure Unit := Measure.dirac ()
/-- `D e₀ = e₁`, `D e₂ = e₃`; degrees 1, 2, 2, 3 -/
def Dm : E4 →ₗ[ℝ] E4 where
  toFun v := !₂[0, v 0, 0, v 2]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp
theorem D_apply (v : E4) : Dm v = !₂[0, v 0, 0, v 2] := rfl
def st0 : E4 →ₗ[ℝ] E4 where
  toFun v := !₂[-v 3, v 2, v 1, v 0]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp
theorem st_apply (v : E4) : st0 v = !₂[-v 3, v 2, v 1, v 0] := rfl
theorem aeU {p : Unit → Prop} : (∀ᵐ x ∂mu0, p x) ↔ p () := by
  rw [ae_dirac_eq]; simp
theorem meas {S : Set Unit} (f : Unit → E4) : AEStronglyMeasurable f (mu0.restrict S) :=
  (StronglyMeasurable.of_discrete).aestronglyMeasurable
def W0 : FormCalculus ℝ mu0 E4 where
  IsD U e θ := IsOpen U ∧ ∀ x ∈ U, θ x = Dm (e x)
  lip := {χ | Continuous χ}
  wdg _ _ := 0
  slope _ _ := 0
  mono h hV hVU := ⟨hV, fun x hx => h.2 x (hVU hx)⟩
  congr h h1 h2 := ⟨h.1, fun x hx => by
    rw [aeU] at h1 h2; rw [← h2 hx, ← h1 hx]; exact h.2 x hx⟩
  glue hU h := ⟨hU, fun x hx => by obtain ⟨V, _, hx', h'⟩ := h x hx; exact h'.2 x hx'⟩
  zero hU := ⟨hU, fun x _ => by simp⟩
  add h h' := ⟨h.1, fun x hx => by simp [h.2 x hx, h'.2 x hx]⟩
  smul c h := ⟨h.1, fun x hx => by simp [h.2 x hx]⟩
  dd h := ⟨h.1, fun x hx => by
    rw [h.2 x hx, D_apply, D_apply]; ext i; fin_cases i <;> simp⟩
  leibniz _ h := ⟨h.1, fun x hx => by simp [h.2 x hx]⟩
  wdg_le _ x v := by simp
  wdg_extr _ _ _ := rfl
  wdg_meas := fun _ _ _ _ => meas _
  lip_cont h := h
  lip_compl _ := continuous_of_discreteTopology
  slope_compl _ _ := rfl
def Deg0 (p : ℕ) : Submodule ℝ E4 where
  carrier := {v | (p ≠ 1 → v 0 = 0) ∧ (p ≠ 2 → v 1 = 0 ∧ v 2 = 0) ∧ (p ≠ 3 → v 3 = 0)}
  add_mem' {a b} ha hb := ⟨fun h => by simp [ha.1 h, hb.1 h],
    fun h => by simp [ha.2.1 h, hb.2.1 h], fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
  zero_mem' := by simp
  smul_mem' c a ha := ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2.1 h],
    fun h => by simp [ha.2.2 h]⟩
theorem mem_Deg {p : ℕ} {v : E4} : v ∈ Deg0 p ↔
  (p ≠ 1 → v 0 = 0) ∧ (p ≠ 2 → v 1 = 0 ∧ v 2 = 0) ∧ (p ≠ 3 → v 3 = 0) := Iff.rfl
theorem closed_exact {v : E4} (h : Dm v = 0) : v = Dm !₂[v 1, 0, v 3, 0] := by
  rw [D_apply] at h
  have h1 := congrFun (congrArg (·.ofLp) h) 1; have h3 := congrFun (congrArg (·.ofLp) h) 3
  simp at h1 h3
  rw [D_apply]; ext i; fin_cases i <;> simp [h1, h3]
def H0 : HodgeStar W0 Deg0 (4 * 1) where
  st := ⟨st0, fun v => by
    rw [st_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; simp [Fin.sum_univ_four]; ring⟩
  st_deg p hp v hv := by
    change st0 v ∈ _
    rw [mem_Deg] at hv ⊢; rw [st_apply]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa using hv.2.2 (by omega)
    · simpa using (hv.2.1 (by omega)).symm
    · simpa using hv.1 (by omega)
  st_st p hp v hv := by
    change st0 (st0 v) = _
    rw [mem_Deg] at hv
    rw [st_apply, st_apply]
    interval_cases p <;> (ext i; fin_cases i <;> simp_all <;> norm_num)
  closed v _ hv β θ _ _ _ hd := by
    have h0 := hv.2 () (mem_univ _); have h1 := hd.2 () (mem_univ _)
    rw [integral_dirac, h1]
    change ⟪st0 (v ()), Dm (β ())⟫_ℝ = 0
    have h0' : Dm (v ()) = 0 := h0.symm
    rw [closed_exact h0', D_apply, D_apply, st_apply]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
theorem memAll (f : Unit → E4) {S : Set Unit} : MemLp f 2 (mu0.restrict S) := by
  refine MemLp.of_bound (meas f) ‖f ()‖ (Eventually.of_forall fun x => le_rfl)
theorem memAll' (f : Unit → E4) : MemLp f 2 mu0 := by
  simpa using memAll f (S := univ)
theorem exh : Exhaustion W0 (fun _ : Unit => (0 : ℝ)) where
  cont := continuous_const
  proper _ := (Set.toFinite _).isCompact
  cut := ⟨1, one_pos, fun s hs => ⟨fun _ => 1, continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩,
    fun _ _ => rfl, fun _ h => absurd h (by push Not; linarith),
    fun _ => by change (0:ℝ) ≤ _; positivity⟩⟩
theorem ex0 {U : Set Unit} (hU : IsOpen U) {α : Unit → E4} (h : W0.IsD univ α 0) : ExactOn W0 U α :=
  ⟨fun _ => !₂[α () 1, 0, α () 3, 0], fun _ _ _ => memLp_iff_N2.mp (memAll _),
    hU, fun x _ => closed_exact (h.2 () (mem_univ _)).symm⟩
def Harm (α : Unit → E4) : Prop := W0.IsD univ α 0 ∧ Coclosed W0 α
theorem harm0 {α : Unit → E4} (h : Harm α) : α () = 0 := by
  have h1 := closed_exact (h.1.2 () (mem_univ _)).symm
  have h2 := h.2 (fun _ => !₂[α () 1, 0, α () 3, 0]) α (Set.toFinite _).isCompact (memAll' _) (memAll' _)
    ⟨isOpen_univ, fun x _ => h1⟩
  rw [integral_dirac] at h2
  exact inner_self_eq_zero.mp h2
theorem shE {s : ℝ} (hs : 1 ≤ s) : {x : Unit | s / 2 < (0:ℝ) ∧ (0:ℝ) < 4 * s} = ∅ := by
  ext x; simp; intro; linarith
theorem shE' {s : ℝ} (hs : 1 ≤ s) : {x : Unit | s < (0:ℝ) ∧ (0:ℝ) < 2 * s} = ∅ := by
  ext x; simp; intro; linarith
/-- all hypotheses of `hausel_odd` hold in the toy model -/
theorem oddS : HauselOdd.Setting W0 Deg0 1 H0 (fun _ => 0) Harm where
  exhaustion := exh
  closed_coclosed α _ h := h
  hitchin α _ h := by
    refine ⟨?_, ?_⟩
    · unfold HasDeg; rw [aeU, harm0 h]; exact Submodule.zero_mem _
    · rw [aeU, harm0 h]; simp
  hausel z _ _ _ h := ex0 isOpen_univ h
  decomposition z _ _ h := by
    refine ⟨0, MemLp.zero, ⟨W0.zero isOpen_univ, fun _ _ _ _ _ _ => by simp⟩,
      fun _ _ => !₂[z () 1, 0, z () 3, 0], fun _ => z, fun n => ⟨(Set.toFinite _).isCompact, memAll' _,
        memAll' _, isOpen_univ, fun x _ => closed_exact (h.2 () (mem_univ _)).symm⟩, ?_⟩
    simp only [sub_zero, sub_self, N2_zero]; exact tendsto_const_nhds
  duality α _ _ h _ := ex0 isOpen_univ h
  primitive := ⟨0, 1, le_rfl, fun s hs α _ _ _ => ⟨0, by
    rw [shE' hs]; exact ⟨isOpen_empty, fun x hx => absurd hx (by simp)⟩, by simp [N2_zero]⟩⟩
def Dat : HauselEven.Data ℝ Unit E4 (fun _ => PUnit.{1}) (fun _ => PUnit.{1}) (fun _ => PUnit.{1})
    (fun _ _ => PUnit.{1}) where
  Yp _ := ∅
  Ym _ := ∅
  incl _ := 0
  res _ := 0
  cl _ _ := 0
  clp _ _ _ := 0
  clm _ _ _ := 0
  q _ _ := 0
  pM _ _ := 0
  pS _ _ := 0
theorem isDe (e θ : Unit → E4) : W0.IsD ∅ e θ := ⟨isOpen_empty, fun x hx => absurd hx (by simp)⟩
/-- all hypotheses of `hausel_even` hold in the toy model -/
theorem evenS : HauselEven.Setting W0 Deg0 1 (fun _ => 0) Dat where
  exhaustion := exh
  shells := ⟨1, fun s hs => ⟨isOpen_empty, isOpen_empty, le_rfl, (shE' hs).le, empty_subset _⟩⟩
  cl_exact l α _ _ h _ := ex0 isOpen_univ h
  clp_res := ⟨0, fun _ _ _ _ _ _ _ => rfl⟩
  clm_clp := ⟨0, fun _ _ _ _ _ => rfl⟩
  clm_sub := ⟨0, fun _ _ _ _ _ _ _ => rfl⟩
  clm_exact := ⟨0, fun _ _ _ _ _ _ => rfl⟩
  contraction := ⟨1, 0, le_rfl, fun s hs => ⟨fun _ => 0, fun _ => 0, 0,
    { j_closed := fun l x => ⟨by simp [Dat], MemLp.zero, MemLp.zero, isDe _ _⟩
      j_class := fun _ _ => rfl
      homotopy := fun _ _ _ _ => isDe _ _
      p_le := fun _ _ _ _ => by simp [HauselEven.snorm, Dat]
      j_le := fun _ _ => by simp [Dat, N2_empty]
      k_le := fun _ _ _ _ => by simp [Dat, N2_empty] }⟩⟩
  vanishing _ := rfl
  kernel _ := by ext x; simp [Dat]
  sum_M _ _ := rfl
  res_split _ _ _ := rfl
  filt _ _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  stalk _ _ _ := rfl
/-- there are closed forms which are not `0` -/
example : ∃ α : Unit → E4, HasDeg mu0 Deg0 2 α ∧ W0.IsD univ α 0 ∧ α () ≠ 0 := by
  refine ⟨fun _ => !₂[0, 1, 0, 0], ?_, ⟨isOpen_univ, fun x _ => ?_⟩, ?_⟩
  · unfold HasDeg; rw [aeU, mem_Deg]; simp
  · change (0 : E4) = _; rw [D_apply]; ext i; fin_cases i <;> simp
  · intro h; have := congrFun (congrArg (·.ofLp) h) 1; simp at this
#print axioms oddS
#print axioms evenS
