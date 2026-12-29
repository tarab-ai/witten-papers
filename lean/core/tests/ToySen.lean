/-
Context (true and complete): pure mathematics; a one-point model which satisfies all the assumptions of a theorem
of lean-core, with a conclusion which is not trivial: the assumptions do not contradict each other.
Written by the reader of the project.   Run: lake env lean tests/ToySen.lean
-/
import LeanCore
open LeanCore MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
noncomputable section
abbrev mu0 : Measure Unit := Measure.dirac ()
theorem aeU {p : Unit → Prop} : (∀ᵐ x ∂mu0, p x) ↔ p () := by
  rw [ae_dirac_eq]; simp
theorem meas {S : Set Unit} (f : Unit → ℝ) : AEStronglyMeasurable f (mu0.restrict S) :=
  (StronglyMeasurable.of_discrete).aestronglyMeasurable
/-- one point, `d = 0`, one class, of degree 2 (`k = 2`, `l = 1`, `2k - 2 = 2`) -/
def W1 : FormCalculus ℝ mu0 ℝ where
  IsD U _ θ := IsOpen U ∧ ∀ x ∈ U, θ x = 0
  lip := {χ | Continuous χ}
  wdg _ _ := 0
  slope _ _ := 0
  mono h hV hVU := ⟨hV, fun x hx => h.2 x (hVU hx)⟩
  congr h _ h2 := ⟨h.1, fun x hx => by rw [aeU] at h2; rw [← h2 hx]; exact h.2 x hx⟩
  glue hU h := ⟨hU, fun x hx => by obtain ⟨V, _, hx', h'⟩ := h x hx; exact h'.2 x hx'⟩
  zero hU := ⟨hU, fun x _ => rfl⟩
  add h h' := ⟨h.1, fun x hx => by simp [h.2 x hx, h'.2 x hx]⟩
  smul c h := ⟨h.1, fun x hx => by simp [h.2 x hx]⟩
  dd h := ⟨h.1, fun _ _ => rfl⟩
  leibniz _ h := ⟨h.1, fun x hx => by simp [h.2 x hx]⟩
  wdg_le _ x v := by simp
  wdg_extr _ _ _ := rfl
  wdg_meas := fun _ _ _ _ => meas _
  lip_cont h := h
  lip_compl _ := continuous_of_discreteTopology
  slope_compl _ _ := rfl
def Deg1 (p : ℕ) : Submodule ℝ ℝ := if p = 2 then ⊤ else ⊥
theorem memAll (f : Unit → ℝ) {S : Set Unit} : MemLp f 2 (mu0.restrict S) :=
  MemLp.of_bound (meas f) ‖f ()‖ (Eventually.of_forall fun _ => le_rfl)
theorem memAll' (f : Unit → ℝ) : MemLp f 2 mu0 := by simpa using memAll f (S := univ)
theorem cocl (α : Unit → ℝ) : Coclosed W1 α := fun β θ _ _ _ h => by
  rw [integral_dirac, h.2 () (mem_univ _)]; simp
def Harm (α : Unit → ℝ) : Prop := W1.IsD univ α 0 ∧ Coclosed W1 α
theorem opU : IsOpen (univ : Set Unit) := isOpen_univ
theorem senS : Sen.Setting W1 Deg1 (fun _ => 0) Harm where
  jump := ⟨0, fun _ => by simp⟩
  bounded _ := ⟨univ, isCompact_univ, subset_univ _⟩
  cut a b ha hb := ⟨0, 1, fun s hs => ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩,
    fun _ _ => rfl, fun _ h => absurd h (not_le.mpr (by nlinarith)), fun _ => by simp [W1]⟩⟩
  complete _ _ := Iff.rfl
  decomposition q z h1 _ h2 := ⟨z, h1, memAll' _, ⟨h2, cocl _⟩, fun _ => 0, fun _ => 0,
    fun _ => ⟨(Set.toFinite _).isCompact, MemLp.zero, MemLp.zero, W1.zero opU⟩, by
      simp only [sub_self, N2_zero]; exact tendsto_const_nhds⟩
  duality q θ _ _ _ h := by
    refine ⟨θ, memAll' _, (Set.toFinite _).isCompact, cocl _, ?_⟩
    rw [integral_dirac]; intro h0
    exact h ⟨0, fun _ _ _ => by rw [N2_zero]; exact ENNReal.zero_lt_top,
      opU, fun x _ => inner_self_eq_zero.mp h0⟩
theorem ball {s : ℝ} (hs : 1 ≤ s) : Sen.Ball (fun _ : Unit => (0 : ℝ)) s = univ := by
  have : {x : Unit | (0:ℝ) < s} = univ := by ext; simp; linarith
  rw [Sen.Ball, this, interior_univ]
theorem g1 : Int.gcd (2 : ℕ) (1 : ℤ) = 1 := by decide
theorem sen52 : Sen.Thm52 W1 Deg1 (fun _ => 0) 2 1 (fun _ => 1) 1 1 where
  deg := by unfold HasDeg; rw [aeU]; simp [Sen.aNum, Deg1]
  closed := ⟨opU, fun _ _ => rfl⟩
  notExact := fun ⟨_, _, h⟩ => one_ne_zero (h.2 () (mem_univ _))
  norm s hs := by
    rw [ball hs, N2_eq (meas _)]; simp [Sen.dNum]
  decomp s hs q θ h1 _ _ := by
    rw [ball hs, ball (by linarith : 1 ≤ 2 * s)] at *
    refine ⟨0, θ (), ⟨opU, fun x _ => by simp⟩, by simp [N2_zero], ?_, fun hq => ?_⟩
    · rw [N2_eq (meas _)]
      have h2 : (‖θ ()‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ)) = ‖θ ()‖ₑ := by
        rw [← ENNReal.rpow_mul]; norm_num
      simp only [Measure.restrict_univ, lintegral_dirac, h2]
      simp [Sen.dNum, Real.enorm_eq_ofReal_abs]
    · rw [Measure.restrict_univ, aeU] at h1
      have : q ≠ 2 := by simpa [Sen.aNum] using hq
      simpa [Deg1, this] using h1
  compact _ := (Set.toFinite _).isCompact
/-- the conclusion is not trivial: a space of harmonic forms of dimension 1 -/
example : Module.finrank ℝ (Sen.harmSpace W1 Deg1 2) = 1 :=
  ((Sen.sen_theorem (le_refl 2) 1 senS sen52).1 g1).1
#print axioms senS
#print axioms sen52
