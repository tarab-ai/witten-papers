/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): the facts about contractions, boxes, bottom sets and shells which all steps of
the proof use.

* `RuleSpace`: the space `B → ℂ` with the norm (e:rule), as a normed space.
* `HasContraction.mono`, `HasContraction.rescale`: a smaller inner set, a larger outer set, a larger
  loss; another size.
* `Contraction.toPair`, `Contraction.pairDegrees`, `Contraction.ofPair`: contractions with degrees
  and the contractions of Lemma 15.4.
* `Box.dil_half`, `Box.convex_dil`, `Box.exists_isCompact`; `Centre.closure_bo`, `closure_sh`.
* `Admissible.isGood`: the convex subsets of `(1 + θ) D` satisfy the hypotheses of the input
  `Topology`.
* `Topology.exists_topAt`, `TopAt.bijective_res_bo`, `bijective_res_sh`, `TopAt.exists_form_bo`: the
  cohomology of bottom sets and shells.
* `exists_closed_form`: classes are represented by closed forms in `𝒜(O')`, `O'` relatively compact.
* `Centre.ext_mem_boundedLip`: cut-off functions on `M` from functions of `y` and `s_P`.
-/
import LeanBridge.CollationDegree
import LeanBridge.DeRhamDiagram
import LeanBridge.Induction.Statement

open Set Filter MeasureTheory Module Bundle TopologicalSpace LinearMap
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

/-! ### The norm (e:rule) -/

section RuleNorm

variable {B : Type*} [Fintype B] {a : B → ℤ} {s : ℝ}

theorem ruleNorm_nonneg (a : B → ℤ) (hs : 0 ≤ s) (x : B → ℂ) : 0 ≤ ruleNorm a s x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (zpow_nonneg hs _) (norm_nonneg _)

theorem ruleNorm_smul (a : B → ℤ) (s : ℝ) (c : ℂ) (x : B → ℂ) :
    ruleNorm a s (c • x) = ‖c‖ * ruleNorm a s x := by
  rw [ruleNorm, ruleNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Pi.smul_apply, norm_smul]; ring

theorem ruleNorm_add_le (a : B → ℤ) (hs : 0 ≤ s) (x y : B → ℂ) :
    ruleNorm a s (x + y) ≤ ruleNorm a s x + ruleNorm a s y := by
  rw [ruleNorm, ruleNorm, ruleNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (zpow_nonneg hs _)

theorem le_ruleNorm (a : B → ℤ) (hs : 0 ≤ s) (x : B → ℂ) (b : B) :
    s ^ a b * ‖x b‖ ≤ ruleNorm a s x :=
  Finset.single_le_sum (f := fun b => s ^ a b * ‖x b‖)
    (fun _ _ => mul_nonneg (zpow_nonneg hs _) (norm_nonneg _)) (Finset.mem_univ b)

theorem ruleNorm_eq_zero (hs : 0 < s) {x : B → ℂ} : ruleNorm a s x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun b => ?_, fun h => ?_⟩
  · have h1 := (le_ruleNorm a hs.le x b).trans h.le
    have h2 : ‖x b‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 (zpow_pos hs _)
    exact norm_le_zero_iff.1 h2
  · rw [h, ruleNorm]
    exact Finset.sum_eq_zero fun b _ => by rw [Pi.zero_apply, norm_zero, mul_zero]

/-- The integral powers of two numbers which are comparable. -/
theorem zpow_le_of_comparable {C s s' : ℝ} {N : ℕ} (hC : 1 ≤ C) (hs : 0 < s) (hs' : 0 < s')
    (h : s ≤ C * s') (h' : s' ≤ C * s) {k : ℤ} (hk : |k| ≤ N) : s ^ k ≤ C ^ N * s' ^ k := by
  have hC0 : 0 < C := by linarith
  have h1 : ∀ m : ℕ, m ≤ N → C ^ m ≤ C ^ N := fun m hm => pow_le_pow_right₀ hC hm
  rcases k.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · have hm : m ≤ N := by simpa using hk
    rw [zpow_natCast, zpow_natCast]
    calc s ^ m ≤ (C * s') ^ m := pow_le_pow_left₀ hs.le h m
      _ = C ^ m * s' ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 m hm) (by positivity)
  · have hm : m ≤ N := by simpa using hk
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc s' ^ m ≤ (C * s) ^ m := pow_le_pow_left₀ hs'.le h' m
      _ = C ^ m * s ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 m hm) (by positivity)

/-- **The norms (e:rule) for two comparable sizes are comparable.** -/
theorem ruleNorm_le_of_comparable {C s s' : ℝ} {N : ℕ} (hC : 1 ≤ C) (hs : 0 < s) (hs' : 0 < s')
    (h : s ≤ C * s') (h' : s' ≤ C * s) (ha : ∀ b, |a b| ≤ N) (x : B → ℂ) :
    ruleNorm a s x ≤ C ^ N * ruleNorm a s' x := by
  rw [ruleNorm, ruleNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (zpow_le_of_comparable hC hs hs' h h' (ha b)) (norm_nonneg _)

theorem exists_abs_le (a : B → ℤ) : ∃ N : ℕ, ∀ b, |a b| ≤ N :=
  ⟨∑ b, (a b).natAbs, fun b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun b => (a b).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)⟩

/-- **The space `B → ℂ` with the norm (e:rule)** of the size `s > 0`. -/
def RuleSpace (_ : B → ℤ) (_ : {s : ℝ // 0 < s}) : Type _ := B → ℂ

namespace RuleSpace

variable (a) (t : {s : ℝ // 0 < s})

instance : AddCommGroup (RuleSpace a t) := inferInstanceAs (AddCommGroup (B → ℂ))
instance : Module ℂ (RuleSpace a t) := inferInstanceAs (Module ℂ (B → ℂ))
instance : FiniteDimensional ℂ (RuleSpace a t) := inferInstanceAs (FiniteDimensional ℂ (B → ℂ))

noncomputable instance : Norm (RuleSpace a t) := ⟨fun x => ruleNorm a t.1 x⟩

theorem core : NormedSpace.Core ℂ (RuleSpace a t) where
  norm_nonneg x := ruleNorm_nonneg a t.2.le x
  norm_smul c x := ruleNorm_smul a t.1 c x
  norm_triangle x y := ruleNorm_add_le a t.2.le x y
  norm_eq_zero_iff _ := ruleNorm_eq_zero t.2

noncomputable instance : NormedAddCommGroup (RuleSpace a t) := .ofCore (core a t)
noncomputable instance : NormedSpace ℂ (RuleSpace a t) := .ofCore (core a t)

theorem norm_def (x : RuleSpace a t) : ‖x‖ = ruleNorm a t.1 x := rfl

end RuleSpace

/-- The grading of `B → ℂ` by the degrees `deg b` of the coordinates. -/
def coordDegree (deg : B → ℕ) (l : ℤ) : Submodule ℂ (B → ℂ) where
  carrier := {x | ∀ b, (deg b : ℤ) ≠ l → x b = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy b hb := (congrArg₂ _ (hx b hb) (hy b hb)).trans (add_zero _)
  smul_mem' c _ hx b hb := (congrArg _ (hx b hb)).trans (smul_zero c)

/-- The grading `coordDegree` on the space with the norm (e:rule). -/
def RuleSpace.degree (a : B → ℤ) (t : {s : ℝ // 0 < s}) (deg : B → ℕ) (l : ℤ) :
    Submodule ℂ (RuleSpace a t) := coordDegree deg l

end RuleNorm

/-! ### Boxes -/

namespace Box

variable {n : ℕ} {D : Box n} {lam lam' : ℝ}

theorem mem_dil {y : Y n} : y ∈ D.dil lam ↔ ∀ i, |D.l (y - D.y₀) i| < lam * D.w i := by
  change y ∈ ⋂ i, {y | |D.l (y - D.y₀) i| < lam * D.w i} ↔ _
  rw [mem_iInter]; rfl

theorem dil_half (D : Box n) (lam : ℝ) : D.half.dil lam = D.dil (lam / 2) := by
  refine SetLike.ext fun y => ?_
  rw [mem_dil, mem_dil]
  refine forall_congr' fun i => ?_
  change _ < lam * (D.w i / 2) ↔ _
  rw [mul_div_assoc', div_mul_eq_mul_div]
  rfl

theorem dil_mono (hw : ∀ i, 0 ≤ D.w i) (h : lam ≤ lam') : D.dil lam ≤ D.dil lam' := fun _ hy =>
  mem_dil.2 fun i => (mem_dil.1 hy i).trans_le (mul_le_mul_of_nonneg_right h (hw i))

theorem convex_dil (D : Box n) (lam : ℝ) : Convex ℝ (D.dil lam : Set (Y n)) := by
  refine convex_iInter fun i => ?_
  have h1 : {y : Y n | |D.l (y - D.y₀) i| < lam * D.w i} =
      {y | D.l y i < lam * D.w i + D.l D.y₀ i} ∩ {y | D.l D.y₀ i - lam * D.w i < D.l y i} := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, map_sub, PiLp.sub_apply, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h2 : IsLinearMap ℝ fun y : Y n => D.l y i :=
    ⟨fun x y => by rw [map_add, PiLp.add_apply], fun c x => by rw [map_smul, PiLp.smul_apply]⟩
  rw [h1]
  exact (convex_halfSpace_lt h2 _).inter (convex_halfSpace_gt h2 _)

theorem center_mem (hw : ∀ i, 0 < D.w i) (h : 0 < lam) : D.y₀ ∈ D.dil lam :=
  mem_dil.2 fun i => by
    rw [sub_self, map_zero, PiLp.zero_apply, abs_zero]; exact mul_pos h (hw i)

/-- A box lies in a compact subset of every larger one. -/
theorem exists_isCompact (hw : ∀ i, 0 < D.w i) (h : lam < lam') :
    ∃ K : Set (Y n), IsCompact K ∧ (D.dil lam : Set (Y n)) ⊆ K ∧ K ⊆ D.dil lam' := by
  refine ⟨(fun z : Fin (2 * n) → ℝ => D.y₀ + D.l.symm (WithLp.toLp 2 z)) ''
    (Set.pi univ fun i => Icc (-(lam * D.w i)) (lam * D.w i)),
    (isCompact_univ_pi fun i => isCompact_Icc).image (by fun_prop), fun y hy => ?_, ?_⟩
  · refine ⟨fun i => D.l (y - D.y₀) i, fun i _ => abs_le.1 (mem_dil.1 hy i).le, ?_⟩
    have h1 : WithLp.toLp 2 (fun i => D.l (y - D.y₀) i) = D.l (y - D.y₀) := rfl
    simp only [h1, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  · rintro _ ⟨z, hz, rfl⟩
    refine mem_dil.2 fun i => ?_
    rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
    exact (abs_le.2 (hz i (mem_univ i))).trans_lt (mul_lt_mul_of_pos_right h (hw i))

theorem isCompact_closure (hw : ∀ i, 0 < D.w i) : IsCompact (closure (D.dil lam : Set (Y n))) := by
  obtain ⟨K, hK, h1, -⟩ := exists_isCompact hw (lt_add_one lam)
  exact hK.closure_of_subset h1

theorem closure_subset (hw : ∀ i, 0 < D.w i) (h : lam < lam') :
    closure (D.dil lam : Set (Y n)) ⊆ D.dil lam' := by
  obtain ⟨K, hK, h1, h2⟩ := exists_isCompact hw h
  exact (closure_minimal h1 hK.isClosed).trans h2

end Box

section Sets

variable {M : Type*} [TopologicalSpace M]

/-! ### Bottom sets and shells -/

namespace Centre

variable {n : ℕ} {c : Centre n M} {D D' : Opens (Y n)} {s s' s₂ s₂' : ℝ} {m : M}

theorem mem_bo : m ∈ c.bo D s ↔ m ∈ c.U ∧ c.y m ∈ D ∧ c.sP m < s := Iff.rfl
theorem mem_sh : m ∈ c.sh D s s₂ ↔ m ∈ c.U ∧ c.y m ∈ D ∧ s < c.sP m ∧ c.sP m < s₂ := Iff.rfl

theorem bo_mono (hD : D ≤ D') (h : s ≤ s') : c.bo D s ≤ c.bo D' s' :=
  fun _ hm => ⟨hm.1, hD hm.2.1, lt_of_lt_of_le hm.2.2 h⟩

theorem sh_mono (hD : D ≤ D') (h : s' ≤ s) (h₂ : s₂ ≤ s₂') : c.sh D s s₂ ≤ c.sh D' s' s₂' :=
  fun _ hm => ⟨hm.1, hD hm.2.1, lt_of_le_of_lt h hm.2.2.1, lt_of_lt_of_le hm.2.2.2 h₂⟩

theorem sh_le_bo (hD : D ≤ D') (h : s₂ ≤ s') : c.sh D s s₂ ≤ c.bo D' s' :=
  fun _ hm => ⟨hm.1, hD hm.2.1, lt_of_lt_of_le hm.2.2.2 h⟩

/-- `O(D', s') ∩ O(D, s)`, for the intersection of the boxes. -/
theorem bo_inf (c : Centre n M) (D D' : Opens (Y n)) (s s' : ℝ) :
    c.bo D s ⊓ c.bo D' s' = c.bo (D ⊓ D') (min s s') := by
  refine SetLike.ext fun m => ?_
  change (m ∈ c.bo D s ∧ m ∈ c.bo D' s') ↔ _
  rw [mem_bo, mem_bo, mem_bo, lt_min_iff]
  change _ ↔ _ ∧ (c.y m ∈ D ∧ c.y m ∈ D') ∧ _
  tauto

/-- The parts of `U` over compact sets, as in Lemma `l:region`. -/
def part (c : Centre n M) (K : Set (Y n)) (s : ℝ) : Set M :=
  {m | m ∈ c.U ∧ c.y m ∈ K ∧ c.sP m ≤ s}

variable {K : Set (Y n)} [T2Space M]

/-- **A bottom set is relatively compact in a larger one.** -/
theorem closure_bo (hK : IsCompact (c.part K s)) (h1 : (D : Set (Y n)) ⊆ K)
    (h2 : K ⊆ D') (h : s < s') : IsCompact (closure (c.bo D s : Set M)) ∧
      closure (c.bo D s : Set M) ⊆ c.bo D' s' := by
  have h3 : (c.bo D s : Set M) ⊆ c.part K s := fun m hm => ⟨hm.1, h1 hm.2.1, le_of_lt hm.2.2⟩
  exact ⟨hK.closure_of_subset h3, (closure_minimal h3 hK.isClosed).trans
    fun m hm => ⟨hm.1, h2 hm.2.1, lt_of_le_of_lt hm.2.2 h⟩⟩

/-- A shell is relatively compact in a larger one. -/
theorem closure_sh (hK : IsCompact (c.part K s₂)) (h1 : (D : Set (Y n)) ⊆ K)
    (h2 : K ⊆ D') (h : s' < s) (h₂ : s₂ < s₂') : IsCompact (closure (c.sh D s s₂ : Set M)) ∧
      closure (c.sh D s s₂ : Set M) ⊆ c.sh D' s' s₂' := by
  have h3 : IsClosed (c.part K s₂ ∩ c.sP ⁻¹' Ici s) :=
    (c.continuousOn_sP.mono fun m (hm : m ∈ c.part K s₂) => hm.1).preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Ici
  have h4 : (c.sh D s s₂ : Set M) ⊆ c.part K s₂ ∩ c.sP ⁻¹' Ici s :=
    fun m hm => ⟨⟨hm.1, h1 hm.2.1, le_of_lt hm.2.2.2⟩, le_of_lt hm.2.2.1⟩
  refine ⟨hK.closure_of_subset (h4.trans inter_subset_left), (closure_minimal h4 h3).trans ?_⟩
  rintro m ⟨hm, hm'⟩
  exact ⟨hm.1, h2 hm.2.1, lt_of_lt_of_le h hm', lt_of_le_of_lt hm.2.2 h₂⟩

end Centre

/-! ### The sets which occur are good -/

section Good

variable {T : TypeData} {R : ℝ} {c : Centre T.n M} {D : Box T.n} {s θ : ℝ}

theorem Admissible.w_pos (h : Admissible T R c D s θ) (hτ : 0 < T.cτ) (hs : 0 < s)
    (i : Fin (2 * T.n)) : 0 < D.w i := by
  have h1 := h.inner 0 (by rw [norm_zero]; exact mul_pos hτ hs)
  have h2 := Box.mem_dil.1 h1 i
  rw [add_zero, sub_self, map_zero, PiLp.zero_apply, abs_zero, one_mul] at h2
  exact h2

/-- The core size is at most `r`. -/
theorem Admissible.le_r (h : Admissible T R c D s θ) (hA : 1 ≤ T.A₂) (hcp : T.cp ≤ 1)
    (hr : 0 < c.r) (hR : 0 ≤ R) : 8 * T.A₂ * R ≤ c.r ∧ R ≤ c.r := by
  have h1 : 8 * T.A₂ * R ≤ c.r := by nlinarith [h.lower, h.upper]
  exact ⟨h1, by nlinarith⟩

/-- `s ≤ t`: so a power `(t / s) ^ ε` is at least 1 and increases with `ε`. -/
theorem Admissible.one_le_div (h : Admissible T R c D s θ) (hs : 0 < s) (hcp : T.cp ≤ 1)
    (hr : 0 < c.r) (hrt : c.r ≤ c.t) : 1 ≤ c.t / s := by
  rw [_root_.one_le_div hs]
  nlinarith [h.upper]

/-- (h2) with a positive core size. -/
theorem Admissible.pos (h : Admissible T R c D s θ) (hA : 1 ≤ T.A₂) (hR : 0 < R) : 0 < s :=
  lt_of_lt_of_le (by positivity) h.lower

/-- (h1)–(h4) for `θ` imply (h1)–(h4) for a smaller `θ'`. -/
theorem Admissible.mono_theta (h : Admissible T R c D s θ) (hw : ∀ i, 0 ≤ D.w i) {θ' : ℝ}
    (hθ : θ' ≤ θ) : Admissible T R c D s θ' :=
  have h1 : D.dil (1 + θ') ≤ D.dil (1 + θ) := Box.dil_mono hw (by linarith)
  { h with
    mem_Ad := fun _ hy => h.mem_Ad (h1 hy)
    small := fun y hy => h.small y (h1 hy) }

/-- **All convex subsets of `(1 + θ) D` are good**, for sizes between `s / 64` and `8 s`. -/
theorem Admissible.isGood (h : Admissible T R c D s θ) (hs : 0 < s) {A₀ ct : ℝ} (hA₀ : 1 ≤ A₀)
    (hA : 64 * A₀ ≤ T.A₂) (hr : 0 < c.r) (hct : 8 * T.cp ≤ ct) {D' : Opens (Y T.n)}
    (hD : D' ≤ D.dil (1 + θ)) (hne : (D' : Set (Y T.n)).Nonempty)
    (hc : Convex ℝ (D' : Set (Y T.n))) {s' : ℝ} (h1 : s ≤ 64 * s') (h2 : s' ≤ 8 * s) :
    c.IsGood A₀ ct D' s' where
  nonempty := hne
  convex := hc
  mem_Ad := fun _ hy => h.mem_Ad (hD hy)
  pos := by linarith
  lower y hy := by
    have h3 := h.small y (hD hy)
    have hA2 : 0 < T.A₂ := by linarith
    rw [le_div_iff₀ hA2] at h3
    rcases le_or_gt (c.σ y) 0 with h4 | h4
    · nlinarith
    · nlinarith
  upper := by
    have h3 := h.upper
    nlinarith

/-- The dilated boxes are good. -/
theorem Admissible.isGood_dil (h : Admissible T R c D s θ) (hs : 0 < s) (hτ : 0 < T.cτ)
    {A₀ ct : ℝ} (hA₀ : 1 ≤ A₀) (hA : 64 * A₀ ≤ T.A₂) (hr : 0 < c.r) (hct : 8 * T.cp ≤ ct) {lam : ℝ}
    (hl : 0 < lam) (hl' : lam ≤ 1 + θ) {s' : ℝ} (h1 : s ≤ 64 * s') (h2 : s' ≤ 8 * s) :
    c.IsGood A₀ ct (D.dil lam) s' :=
  h.isGood hs hA₀ hA hr hct (Box.dil_mono (fun i => (h.w_pos hτ hs i).le) hl')
    ⟨_, Box.center_mem (h.w_pos hτ hs) hl⟩ (D.convex_dil lam) h1 h2

end Good

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### Contractions -/

section Contractions

variable {Om Op : Opens M} {h : Om ≤ Op} {B : Type*} [Fintype B] {κ : DR I ℂ ℂ Om →ₗ[ℂ] (B → ℂ)}
  {deg : B → ℕ} {a : B → ℤ} {s L : ℝ}

theorem isOfDegree_iff {O : Opens M} {l : ℤ} {u : aForms I ℂ ℂ O} :
    IsOfDegree l u ↔ u ∈ formsOfDegree I ℂ ℂ O l := Iff.rfl

theorem isOfDegree_res {O O' : Opens M} (h : O' ≤ O) {l : ℤ} {u : aForms I ℂ ℂ O}
    (hu : IsOfDegree l u) : IsOfDegree l ((formSheaf I ℂ ℂ).res h u) := by
  have h1 := (formGrading I ℂ ℂ).res h l u hu
  rwa [add_zero] at h1

theorem nrm_res_le {O O' : Opens M} (h : O' ≤ O) (hs : 0 ≤ s) (u : aForms I ℂ ℂ O) :
    (cx I ℂ ℂ O').nrm s ((formSheaf I ℂ ℂ).res h u) ≤ (cx I ℂ ℂ O).nrm s u := by
  have h1 : (cx I ℂ ℂ O').d ((formSheaf I ℂ ℂ).res h u) =
      (formSheaf I ℂ ℂ).res h ((cx I ℂ ℂ O).d u) := ((formSheaf I ℂ ℂ).res_d h u).symm
  rw [FormCx.nrm, FormCx.nrm, h1]
  exact add_le_add ((formSheaf I ℂ ℂ).res_le h u)
    (mul_le_mul_of_nonneg_left ((formSheaf I ℂ ℂ).res_le h _) hs)

theorem nrm_nonneg {O : Opens M} (hs : 0 ≤ s) (u : aForms I ℂ ℂ O) : 0 ≤ (cx I ℂ ℂ O).nrm s u :=
  add_nonneg (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))

theorem nrm_le_of_comparable {O : Opens M} {C s s' : ℝ} (hC : 1 ≤ C) (h : s ≤ C * s')
    (u : aForms I ℂ ℂ O) : (cx I ℂ ℂ O).nrm s u ≤ C * (cx I ℂ ℂ O).nrm s' u := by
  rw [FormCx.nrm, FormCx.nrm, mul_add, ← mul_assoc]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hC)
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- **Restriction of a contraction**: to a smaller inner set and a larger outer set, with a larger
loss. The coordinates `κ'` on the new inner set have to be compatible with those on the old one. -/
theorem HasContraction.mono {Om' Op' : Opens M} {κ' : DR I ℂ ℂ Om' →ₗ[ℂ] (B → ℂ)} {L' : ℝ}
    (hc : HasContraction I Om Op κ deg a s L) (hm : Om' ≤ Om) (hp : Op ≤ Op')
    (hκ : ∀ z, κ' (resDR I ℂ ℂ hm z) = κ z) (hs : 0 ≤ s) (hL : 0 ≤ L) (hLL : L ≤ L') :
    HasContraction I Om' Op' κ' deg a s L' := by
  obtain ⟨h, ⟨c⟩⟩ := hc
  let F := formSheaf (M := M) I ℂ ℂ
  have hd : ∀ {O O' : Opens M} (h : O' ≤ O) (u : aForms I ℂ ℂ O),
      (cx I ℂ ℂ O').d (F.res h u) = F.res h ((cx I ℂ ℂ O).d u) := fun h u => (F.res_d h u).symm
  have hcl : ∀ x, (cx I ℂ ℂ Om').d (F.res hm (c.j x)) = 0 := fun x =>
    (hd hm _).trans ((congrArg _ (c.j_closed x)).trans (map_zero _))
  refine ⟨hm.trans (h.trans hp), ⟨{
    p := c.p ∘ₗ F.res hp
    j := F.res hm ∘ₗ c.j
    k := F.res hm ∘ₗ c.k ∘ₗ F.res hp
    j_closed := hcl
    j_class := fun x => ?_
    homotopy := fun u => ?_
    p_degree := fun l u hu => c.p_degree l _ (isOfDegree_res hp hu)
    j_degree := fun l x hx => isOfDegree_res hm (c.j_degree l x hx)
    k_degree := fun l u hu => isOfDegree_res hm (c.k_degree l _ (isOfDegree_res hp hu))
    p_le := fun u => ?_
    j_le := fun x => ?_
    k_le := fun u => ?_ }⟩⟩
  · refine Eq.trans ?_ (c.j_class x)
    rw [← hκ]
    exact congrArg κ' (classOf_res I ℂ ℂ hm (c.j x) (c.j_closed x) _)
  · have h1 := congrArg (F.res hm) (c.homotopy (F.res hp u))
    rw [map_sub, map_add] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · exact congrArg₂ _ (((F.res_res _ _ _).trans (F.res_res _ _ _)).symm) rfl
    · refine congrArg₂ _ (hd hm _).symm ?_
      exact congrArg (fun v => F.res hm (c.k v)) (hd hp u)
  · refine (c.p_le _).trans ?_
    calc _ ≤ L * (cx I ℂ ℂ Op').nrm s u := mul_le_mul_of_nonneg_left (nrm_res_le hp hs u) hL
      _ ≤ _ := mul_le_mul_of_nonneg_right hLL (nrm_nonneg hs u)
  · refine (F.res_le hm _).trans ((c.j_le x).trans ?_)
    exact mul_le_mul_of_nonneg_right hLL (ruleNorm_nonneg a hs x)
  · refine (F.res_le hm _).trans ((c.k_le _).trans ?_)
    calc _ ≤ L * s * (cx I ℂ ℂ Op').nrm s u :=
          mul_le_mul_of_nonneg_left (nrm_res_le hp hs u) (mul_nonneg hL hs)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLL hs) (nrm_nonneg hs u)

/-- **Change of the size** `s` to a comparable size `s'`; the loss `L` becomes `C ^ (N + 2) L`,
where `N` bounds the exponents. -/
theorem HasContraction.rescale (hc : HasContraction I Om Op κ deg a s L) {C s' : ℝ} {N : ℕ}
    (hC : 1 ≤ C) (hs : 0 < s) (hs' : 0 < s') (h1 : s ≤ C * s') (h2 : s' ≤ C * s)
    (ha : ∀ b, |a b| ≤ N) (hL : 0 ≤ L) :
    HasContraction I Om Op κ deg a s' (C ^ (N + 2) * L) := by
  obtain ⟨h, ⟨c⟩⟩ := hc
  have hC0 : 0 ≤ C := by linarith
  have e1 : C ^ N ≤ C ^ (N + 2) := pow_le_pow_right₀ hC (by omega)
  have e2 : C ^ 2 ≤ C ^ (N + 2) := pow_le_pow_right₀ hC (by omega)
  have e3 : C ^ (N + 1) ≤ C ^ (N + 2) := pow_le_pow_right₀ hC (by omega)
  refine ⟨h, ⟨{ c with p_le := fun u => ?_, j_le := fun x => ?_, k_le := fun u => ?_ }⟩⟩
  · have n0 := nrm_nonneg hs'.le u
    calc ruleNorm a s' (c.p u) ≤ C ^ N * ruleNorm a s (c.p u) :=
          ruleNorm_le_of_comparable hC hs' hs h2 h1 ha _
      _ ≤ C ^ N * (L * (C * (cx I ℂ ℂ Op).nrm s' u)) := by
          refine mul_le_mul_of_nonneg_left ((c.p_le u).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (nrm_le_of_comparable hC h1 u) hL
      _ = C ^ (N + 1) * (L * (cx I ℂ ℂ Op).nrm s' u) := by ring
      _ ≤ C ^ (N + 2) * (L * (cx I ℂ ℂ Op).nrm s' u) :=
          mul_le_mul_of_nonneg_right e3 (mul_nonneg hL n0)
      _ = _ := by ring
  · have n0 := ruleNorm_nonneg a hs'.le x
    calc ‖c.j x‖ ≤ L * (C ^ N * ruleNorm a s' x) := (c.j_le x).trans
          (mul_le_mul_of_nonneg_left (ruleNorm_le_of_comparable hC hs hs' h1 h2 ha x) hL)
      _ = C ^ N * (L * ruleNorm a s' x) := by ring
      _ ≤ C ^ (N + 2) * (L * ruleNorm a s' x) := mul_le_mul_of_nonneg_right e1 (mul_nonneg hL n0)
      _ = _ := by ring
  · have n0 := nrm_nonneg hs'.le u
    calc ‖c.k u‖ ≤ L * (C * s') * (C * (cx I ℂ ℂ Op).nrm s' u) := by
          refine (c.k_le u).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hL)
            (nrm_le_of_comparable hC h1 u) (nrm_nonneg hs.le u) ?_)
          exact mul_nonneg hL (mul_nonneg hC0 hs'.le)
      _ = C ^ 2 * (L * s' * (cx I ℂ ℂ Op).nrm s' u) := by ring
      _ ≤ C ^ (N + 2) * (L * s' * (cx I ℂ ℂ Op).nrm s' u) :=
          mul_le_mul_of_nonneg_right e2 (mul_nonneg (mul_nonneg hL hs'.le) n0)
      _ = _ := by ring

/-- The identification of `H^*(O₊)` with the space of coordinates, for the norm (e:rule). -/
noncomputable def ruleEquiv (h : Om ≤ Op) (hb : Function.Bijective (resDR I ℂ ℂ h))
    (hκ : Function.Bijective κ) (a : B → ℤ) (t : {s : ℝ // 0 < s}) :
    DR I ℂ ℂ Op ≃ₗ[ℂ] RuleSpace a t :=
  (LinearEquiv.ofBijective _ hb).trans (LinearEquiv.ofBijective κ hκ)

variable (hb : Function.Bijective (resDR I ℂ ℂ h)) (hκ : Function.Bijective κ)
  {t : {s : ℝ // 0 < s}}

/-- The class of a closed form on `O₋` for the pair is given by its coordinates. -/
theorem pair_clm_apply (w : LinearMap.ker (cx I ℂ ℂ Om).d) :
    (pair I ℂ ℂ h hb (ruleEquiv h hb hκ a t)).clm w = κ (classOf I ℂ ℂ Om w) :=
  congrArg κ ((LinearEquiv.ofBijective _ hb).apply_symm_apply (classOf I ℂ ℂ Om w))

theorem pair_clp_apply (w : LinearMap.ker (cx I ℂ ℂ Op).d) :
    (pair I ℂ ℂ h hb (ruleEquiv h hb hκ a t)).clp w = κ (resDR I ℂ ℂ h (classOf I ℂ ℂ Op w)) :=
  rfl

/-- **A contraction with degrees is a contraction in the sense of Lemma 15.4** (`LeanCore`), for the
norm (e:rule) on the cohomology. -/
noncomputable def Contraction.toPair (c : Contraction I h κ deg a t.1 L) :
    PairContraction (pair I ℂ ℂ h hb (ruleEquiv h hb hκ a t)) t.1 L where
  p := c.p
  j := c.j
  k := c.k
  j_closed := c.j_closed
  j_class x := (pair_clm_apply hb hκ _).trans (c.j_class x)
  htpy := c.homotopy
  p_le := c.p_le
  j_le := c.j_le
  k_le := c.k_le

/-- The degrees of the maps of a contraction. -/
theorem Contraction.pairDegrees (c : Contraction I h κ deg a t.1 L) :
    PairDegrees (formsOfDegree I ℂ ℂ Op) (formsOfDegree I ℂ ℂ Om)
      (RuleSpace.degree a t deg) (c.toPair hb hκ) where
  p l u hu := by rw [add_zero]; exact c.p_degree l u hu
  j l x hx := by rw [add_zero]; exact c.j_degree l x hx
  k l u hu := c.k_degree l u hu

/-- The converse of `Contraction.toPair`. -/
noncomputable def Contraction.ofPair
    (c : PairContraction (pair I ℂ ℂ h hb (ruleEquiv h hb hκ a t)) t.1 L)
    (hc : PairDegrees (formsOfDegree I ℂ ℂ Op) (formsOfDegree I ℂ ℂ Om)
      (RuleSpace.degree a t deg) c) : Contraction I h κ deg a t.1 L where
  p := c.p
  j := c.j
  k := c.k
  j_closed := c.j_closed
  j_class x := (pair_clm_apply hb hκ _).symm.trans (c.j_class x)
  homotopy := c.htpy
  p_degree l u hu := by have h1 := hc.p l u hu; rwa [add_zero] at h1
  j_degree l x hx := by have h1 := hc.j l x hx; rwa [add_zero] at h1
  k_degree l u hu := hc.k l u hu
  p_le := c.p_le
  j_le := c.j_le
  k_le := c.k_le

end Contractions

/-! ### Classes -/

section Classes

variable {O O' : Opens M}

omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem resDR_self (z : DR I ℂ ℂ O) : resDR I ℂ ℂ le_rfl z = z :=
  funext fun n => DeRhamCohomologyOn.restrict_self (z n)

/-- **Every class on `O` is represented on a relatively compact subset `O'` by a closed form in
`𝒜(O')`**; the components of the form are `0` where those of the class are. -/
theorem exists_closed_form (h : O' ≤ O) (hc : IsCompact (closure (O' : Set M)))
    (hs : closure (O' : Set M) ⊆ O) (z : DR I ℂ ℂ O) :
    ∃ (u : aForms I ℂ ℂ O') (hu : (cx I ℂ ℂ O').d u = 0),
      classOf I ℂ ℂ O' ⟨u, hu⟩ = resDR I ℂ ℂ h z ∧ ∀ i, z i = 0 → u.1 i = 0 := by
  classical
  have h0 : ∀ i : Fin (finrank ℝ E + 1), ∃ w : closedForms I ℂ i ℂ O.isOpen,
      DeRhamCohomologyOn.mk w = z i ∧ (z i = 0 → w = 0) := fun i => by
    by_cases hz : z i = 0
    · exact ⟨0, (map_zero _).trans hz.symm, fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := DeRhamCohomologyOn.mk_surjective (z i)
      exact ⟨w, hw, fun h => absurd h hz⟩
  choose w hw hw0 using h0
  let ω : ∀ i : Fin (finrank ℝ E + 1), smoothForms I ℂ ℂ O i := fun i =>
    ⟨cut O (w i).1, cut_mem (w i).2.1⟩
  have hω : ∀ i : Fin (finrank ℝ E + 1), (ω i).1 ∈ closedForms I ℂ i ℂ O.isOpen := fun i =>
    mem_closedForms_congr (w i).2 fun y hy => cut_of_mem hy
  let u : aForms I ℂ ℂ O' := ⟨WithLp.toLp 2 fun i => (smoothForms.memLp hc hs (ω i)).toLp,
    fun i => smoothForms.mem_domain hc hs (ω i)⟩
  have hu : (cx I ℂ ℂ O').d u = 0 := aForms.ext_cases rfl fun k => by
    refine (d_succ_eq (u := u) (k := k) (smoothForms.hasDeriv_toLp hc hs (ω k.castSucc))).trans ?_
    refine (LpForm.toLp_eq_iff _).2 ?_
    filter_upwards [ae_restrict_mem O'.isOpen.measurableSet, LpForm.coeFn_zero (I := I) (F := ℂ)
      (n := k + 1) (p := 2) (μ := (riemannianVolume I M).restrict O')] with x hx h1
    exact ((cut_of_mem (h hx)).trans ((hω k.castSucc).2 x (h hx))).trans h1.symm
  refine ⟨u, hu, funext fun i => ?_, fun i hi => ?_⟩
  · have h1 : z i = DeRhamCohomologyOn.mk ⟨(ω i).1, hω i⟩ :=
      (hw i).symm.trans (DeRhamCohomologyOn.mk_eq_mk_of_eqOn fun y hy => (cut_of_mem hy).symm)
    refine Eq.trans ?_ (congrArg (DeRhamCohomologyOn.restrict (hU := O'.isOpen) h) h1).symm
    refine Eq.trans ?_ (mk_eq_cls ⟨(ω i).1, closedForms_mono O'.isOpen h (hω i)⟩).symm
    exact cls_congr (LpForm.coeFn_toLp _)
  · refine (LpForm.toLp_eq_iff _).2 ?_
    filter_upwards [LpForm.coeFn_zero (I := I) (F := ℂ) (n := i) (p := 2)
      (μ := (riemannianVolume I M).restrict O'), ae_restrict_mem O'.isOpen.measurableSet]
      with x h1 hx
    refine ((cut_of_mem (h hx)).trans ?_).trans h1.symm
    rw [hw0 i hi]; rfl

end Classes

/-! ### What the input `Topology` says about one centre -/

namespace Setting

variable (𝒮 : Setting I M)

/-- The content of `Topology` for one type `τ` and one centre `c`, with names for its parts; see
`Topology.exists_topAt`. -/
structure TopAt (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (A₀ ct : ℝ) : Prop where
  coB_bijective : ∀ {D s}, c.IsGood A₀ ct D s → Function.Bijective (𝒮.coB τ c D s)
  coB_degree : ∀ {D s}, c.IsGood A₀ ct D s → ∀ z b,
    (∀ m : Fin _, (m : ℕ) = (𝒮.T τ).boDeg b → z m = 0) → 𝒮.coB τ c D s z b = 0
  coB_res : ∀ {D s D' s'}, c.IsGood A₀ ct D s → c.IsGood A₀ ct D' s' →
    ∀ (h : c.bo D s ≤ c.bo D' s') z, 𝒮.coB τ c D s (resDR I ℂ ℂ h z) = 𝒮.coB τ c D' s' z
  coS_bijective : (𝒮.T τ).kind ≠ .regular → ∀ {D s s₂}, c.IsGood A₀ ct D s → s < s₂ →
    s₂ ≤ ct * c.r → Function.Bijective (𝒮.coS τ c D s s₂)
  coS_degree : (𝒮.T τ).kind ≠ .regular → ∀ {D s s₂}, c.IsGood A₀ ct D s → s < s₂ →
    s₂ ≤ ct * c.r → ∀ z b, (∀ m : Fin _, (m : ℕ) = (𝒮.T τ).deg b → z m = 0) →
      𝒮.coS τ c D s s₂ z b = 0
  coS_res : (𝒮.T τ).kind ≠ .regular → ∀ {D s s₂ D' s' s₂'}, c.IsGood A₀ ct D s → s < s₂ →
    s₂ ≤ ct * c.r → c.IsGood A₀ ct D' s' → s' < s₂' → s₂' ≤ ct * c.r →
      ∀ (h : c.sh D s s₂ ≤ c.sh D' s' s₂') z,
        𝒮.coS τ c D s s₂ (resDR I ℂ ℂ h z) = 𝒮.coS τ c D' s' s₂' z
  coS_bo : (𝒮.T τ).kind ≠ .regular → ∀ {D s s₂ D' s'}, c.IsGood A₀ ct D s → s < s₂ →
    s₂ ≤ ct * c.r → c.IsGood A₀ ct D' s' → ∀ (h : c.sh D s s₂ ≤ c.bo D' s') z b,
      𝒮.coS τ c D s s₂ (resDR I ℂ ℂ h z) b =
        if hb : 1 ≤ (𝒮.T τ).e b then 𝒮.coB τ c D' s' z (.inl ⟨b, hb⟩) else 0

variable {𝒮}

theorem Topology.exists_topAt (h : 𝒮.Topology) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ τ,
    64 * A₀ ≤ (𝒮.T τ).A₂ ∧ ∃ ct : ℝ, 8 * (𝒮.T τ).cp ≤ ct ∧ ∀ c ∈ 𝒮.𝒵 τ, 𝒮.TopAt τ c A₀ ct := by
  obtain ⟨A₀, h0, h1⟩ := h
  refine ⟨A₀, h0, fun τ => ?_⟩
  obtain ⟨h2, ct, h3, h4⟩ := h1 τ
  exact ⟨h2, ct, h3, fun c hc => {
    coB_bijective := fun hD => (h4 c hc _ _ hD).1.1
    coB_degree := fun hD => (h4 c hc _ _ hD).1.2.1
    coB_res := fun hD hD' => (h4 c hc _ _ hD).1.2.2 _ _ hD'
    coS_bijective := fun hk _ _ _ hD h h' => ((h4 c hc _ _ hD).2 hk _ h h').1
    coS_degree := fun hk _ _ _ hD h h' => ((h4 c hc _ _ hD).2 hk _ h h').2.1
    coS_res := fun hk _ _ _ _ _ _ hD h h' hD' h1 h1' =>
      ((h4 c hc _ _ hD).2 hk _ h h').2.2.1 _ _ _ hD' h1 h1'
    coS_bo := fun hk _ _ _ _ _ hD h h' hD' => ((h4 c hc _ _ hD).2 hk _ h h').2.2.2 _ _ hD' }⟩

namespace TopAt

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {A₀ ct : ℝ} (h : 𝒮.TopAt τ c A₀ ct)
  {D D' : Opens (Y (𝒮.T τ).n)} {s s' s₂ s₂' : ℝ}
include h

/-- **The restriction between good bottom sets is an isomorphism in cohomology.** -/
theorem bijective_res_bo (hD : c.IsGood A₀ ct D s) (hD' : c.IsGood A₀ ct D' s')
    (hO : c.bo D s ≤ c.bo D' s') : Function.Bijective (resDR I ℂ ℂ hO) := by
  have h1 : 𝒮.coB τ c D s ∘ resDR I ℂ ℂ hO = 𝒮.coB τ c D' s' := funext (h.coB_res hD hD' hO)
  have h2 := h.coB_bijective hD'
  rw [← h1] at h2
  exact ⟨h2.1.of_comp, (Function.Surjective.of_comp_iff' (h.coB_bijective hD) _).1 h2.2⟩

/-- The restriction between good shells is an isomorphism in cohomology. -/
theorem bijective_res_sh (hk : (𝒮.T τ).kind ≠ .regular) (hD : c.IsGood A₀ ct D s) (h1 : s < s₂)
    (h2 : s₂ ≤ ct * c.r) (hD' : c.IsGood A₀ ct D' s') (h1' : s' < s₂') (h2' : s₂' ≤ ct * c.r)
    (hO : c.sh D s s₂ ≤ c.sh D' s' s₂') : Function.Bijective (resDR I ℂ ℂ hO) := by
  have h3 : 𝒮.coS τ c D s s₂ ∘ resDR I ℂ ℂ hO = 𝒮.coS τ c D' s' s₂' :=
    funext (h.coS_res hk hD h1 h2 hD' h1' h2' hO)
  have h4 := h.coS_bijective hk hD' h1' h2'
  rw [← h3] at h4
  exact ⟨h4.1.of_comp, (Function.Surjective.of_comp_iff' (h.coS_bijective hk hD h1 h2) _).1 h4.2⟩

/-- **Every vector of coordinates is that of a closed form in `𝒜(O(D, s))`**, if `O(D, s)` is
relatively compact in a good bottom set. -/
theorem exists_form_bo (hD : c.IsGood A₀ ct D s) (hD' : c.IsGood A₀ ct D' s')
    (hO : IsCompact (closure (c.bo D s : Set M)) ∧ closure (c.bo D s : Set M) ⊆ c.bo D' s')
    (x : (𝒮.T τ).Bo → ℂ) : ∃ (u : aForms I ℂ ℂ (c.bo D s)) (hu : (cx I ℂ ℂ _).d u = 0),
      𝒮.coB τ c D s (classOf I ℂ ℂ _ ⟨u, hu⟩) = x := by
  obtain ⟨z, hz⟩ := (h.coB_bijective hD').2 x
  obtain ⟨u, hu, h1, -⟩ := exists_closed_form (subset_closure.trans hO.2) hO.1 hO.2 z
  exact ⟨u, hu, (congrArg _ h1).trans ((h.coB_res hD hD' _ z).trans hz)⟩

end TopAt

/-- The pair `O(D / 2, s) ⊂ O(D, 2 s)`, written with the dilatations of `D`. -/
theorem pairAt_half_iff {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s L : ℝ} :
    𝒮.PairAt τ c D.half s 1 L ↔ HasContraction I (c.bo (D.dil (1 / 2)) s) (c.bo (D.dil 1) (2 * s))
      (𝒮.coB τ c (D.dil (1 / 2)) s) (𝒮.T τ).boDeg (𝒮.T τ).boExp s L := by
  have h1 : D.half.dil (1 + 1) = D.dil 1 := by rw [Box.dil_half]; norm_num
  rw [PairAt, h1, Box.dil_half, one_add_one_eq_two]

end Setting

/-! ### Functions of `y` and `s_P`, extended by zero -/

namespace Centre

variable {n : ℕ} (c : Centre n M)

open Classical in
/-- The function `φ(y, s_P)` on `U`, extended by zero. -/
noncomputable def ext (φ : Y n × ℝ → ℝ) (m : M) : ℝ := if m ∈ c.U then φ (c.y m, c.sP m) else 0

variable {c} {φ : Y n × ℝ → ℝ} {K : Set (Y n)} {s₁ : ℝ}

omit [T2Space M] in
theorem ext_of_mem {m : M} (h : m ∈ c.U) : c.ext φ m = φ (c.y m, c.sP m) := by
  classical exact ite_eq_left h

omit [T2Space M] in
theorem ext_of_notMem {m : M} (h : m ∉ c.U) : c.ext φ m = 0 := by
  classical exact ite_eq_right h

/-- **The support** of `φ(y, s_P)`, if `φ = 0` outside `K × (-∞, s₁]`. -/
theorem tsupport_ext_subset (hsupp : ∀ y s, φ (y, s) ≠ 0 → y ∈ K ∧ s ≤ s₁)
    (hK : IsCompact (c.part K s₁)) {m : M} (hm : m ∈ tsupport (c.ext φ)) :
    m ∈ c.part K s₁ ∧ (c.y m, c.sP m) ∈ tsupport φ := by
  have h1 : IsClosed (c.part K s₁ ∩ (fun m => (c.y m, c.sP m)) ⁻¹' tsupport φ) :=
    ((c.continuousOn_y.prodMk c.continuousOn_sP).mono fun m (hm : m ∈ c.part K s₁) => hm.1)
      |>.preimage_isClosed_of_isClosed hK.isClosed (isClosed_tsupport φ)
  refine closure_minimal (fun m hm => ?_) h1 hm
  have h2 : m ∈ c.U := by
    by_contra h2
    exact hm (ext_of_notMem h2)
  have h3 : φ (c.y m, c.sP m) ≠ 0 := (ext_of_mem h2).symm.trans_ne hm
  exact ⟨⟨h2, hsupp _ _ h3⟩, subset_tsupport φ h3⟩

end Centre

section

omit [T2Space M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The property `MLocallyLipschitzOn` is local. -/
theorem mlocallyLipschitzOn_of_locally {G : Type*} [PseudoEMetricSpace G] {χ : M → G}
    (h : ∀ x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ ψ : M → G, EqOn χ ψ V ∧
      MLocallyLipschitzOn I V ψ) : MLocallyLipschitzOn I univ χ := by
  intro e he y hy
  obtain ⟨V, hV, hxV, ψ, h1, h2⟩ := h (e.symm y)
  have h3 : y ∈ chartSet e V := ⟨hy.1, hxV⟩
  obtain ⟨K, t, ht, hK⟩ := h2 e he h3
  rw [(isOpen_chartSet e hV).nhdsWithin_eq h3] at ht
  refine ⟨K, t ∩ chartSet e V, mem_nhdsWithin_of_mem_nhds
    (inter_mem ht ((isOpen_chartSet e hV).mem_nhds h3)), fun z hz w hw => ?_⟩
  have h4 : ∀ z ∈ chartSet e V, (χ ∘ e.symm) z = (ψ ∘ e.symm) z := fun z hz => h1 hz.2
  rw [h4 z hz.2, h4 w hw.2]
  exact hK hz.1 hw.1

end

omit [T2Space M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The derivative of `(f, g)` for the maximum norm. -/
theorem norm_mvfderiv_prodMk_le {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {f : M → W} {g : M → W'} {x : M} {C : ℝ}
    (hC : 0 ≤ C) (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (hg : MDifferentiableAt I 𝓘(ℝ, W') g x)
    (h : ‖mvfderiv I f x‖ ≤ C) (h' : ‖mvfderiv I g x‖ ≤ C) :
    ‖mvfderiv I (fun x => (f x, g x)) x‖ ≤ C := by
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e := interiorChartAt I x
  have h1 : DifferentiableAt ℝ (f ∘ e.symm) (e x) := by
    have h2 := (mdifferentiableAt_iff_comp_chart_symm he f (e.map_source hx)).1
    rw [e.left_inv hx] at h2
    exact h2 hf
  have h1' : DifferentiableAt ℝ (g ∘ e.symm) (e x) := by
    have h2 := (mdifferentiableAt_iff_comp_chart_symm he g (e.map_source hx)).1
    rw [e.left_inv hx] at h2
    exact h2 hg
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have h3 : mvfderiv I (fun x => (f x, g x)) x v = (mvfderiv I f x v, mvfderiv I g x v) := by
    rw [mvfderiv_eq_fderiv_comp he _ hx, mvfderiv_eq_fderiv_comp he f hx,
      mvfderiv_eq_fderiv_comp he g hx]
    have h4 : fderiv ℝ ((fun x => (f x, g x)) ∘ e.symm) (e x) = _ := h1.fderiv_prodMk h1'
    rw [h4]
    rfl
  rw [h3]
  exact max_le ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg v)))
    ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg v)))

/-- **Cut-off functions on `M`.** Let `φ` be a function of `(y, s)` with the Lipschitz constant `L`
which is independent of `s` for `s ≤ s₀`, where `s₀ > 1/2`, and zero outside `K × (-∞, s₁]`, where
the part of `U` over `K × (-∞, s₁]` is compact. If `|dy| ≤ C`, and `|ds_P| ≤ C` for `s_P ≥ 1/2`,
then `φ(y, s_P)`, extended by zero, is bounded and locally Lipschitz on `M`, and
`|dφ(y, s_P)| ≤ L C`. -/
theorem Centre.ext_mem_boundedLip {n : ℕ} {c : Centre n M}
    (hy : ContMDiffOn I 𝓘(ℝ, Y n) ∞ c.y c.U)
    (hs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ c.sP (c.U ∩ {m | c.sP m ≠ 0})) {C : ℝ} (hC : 0 ≤ C)
    (hy' : ∀ m ∈ c.U, ‖mvfderiv I c.y m‖ ≤ C)
    (hs' : ∀ m ∈ c.U, 1 / 2 ≤ c.sP m → ‖mvfderiv I c.sP m‖ ≤ C) {φ : Y n × ℝ → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) {K : Set (Y n)} {s₀ s₁ : ℝ} (h0 : 1 / 2 < s₀)
    (hflat : ∀ y, ∀ s ≤ s₀, φ (y, s) = φ (y, s₀))
    (hsupp : ∀ y s, φ (y, s) ≠ 0 → y ∈ K ∧ s ≤ s₁) (hK : IsCompact (c.part K s₁)) :
    c.ext φ ∈ boundedLip (I := I) (M := M) ∧ ∀ m, ‖mvfderiv I (c.ext φ) m‖ ≤ L * C := by
  have hU := c.U.isOpen
  have hφ₀ : LipschitzWith L fun y => φ (y, s₀) := by
    have h1 := hφ.comp (LipschitzWith.prodMk_right (α := Y n) s₀)
    rwa [mul_one] at h1
  -- near every point the function is zero, or a composition with a Lipschitz function
  have key : ∀ m, ∃ V : Set M, IsOpen V ∧ m ∈ V ∧ ∃ ψ : M → ℝ, EqOn (c.ext φ) ψ V ∧
      MLocallyLipschitzOn I V ψ ∧ ‖mvfderiv I ψ m‖ ≤ L * C := by
    intro m
    by_cases hm : m ∈ c.U
    swap
    · refine ⟨(c.part K s₁)ᶜ, hK.isClosed.isOpen_compl, fun h => hm h.1, fun _ => 0,
        fun x hx => ?_, .const 0, ?_⟩
      · by_contra h1
        exact hx (tsupport_ext_subset hsupp hK (subset_tsupport _ h1)).1
      · have h1 : mvfderiv I (fun _ : M => (0 : ℝ)) m = 0 := mfderiv_const
        rw [h1, norm_zero]
        positivity
    have h1 : MDifferentiableAt I 𝓘(ℝ, Y n) c.y m :=
      (hy.contMDiffAt (hU.mem_nhds hm)).mdifferentiableAt (by simp)
    rcases lt_or_ge (c.sP m) s₀ with h2 | h2
    · refine ⟨c.U ∩ c.sP ⁻¹' Iio s₀, c.continuousOn_sP.isOpen_inter_preimage hU isOpen_Iio,
        ⟨hm, h2⟩, (fun y => φ (y, s₀)) ∘ c.y, fun x hx => ?_, ?_, ?_⟩
      · exact (ext_of_mem hx.1).trans (hflat _ _ (le_of_lt hx.2))
      · exact (MLocallyLipschitzOn.of_contMDiffOn hU (hy.of_le (by simp))).mono inter_subset_left
          |>.comp hφ₀.locallyLipschitz
      · exact (hφ₀.norm_mvfderiv_comp_le h1).trans
          (mul_le_mul_of_nonneg_left (hy' m hm) L.coe_nonneg)
    · have h3 : IsOpen (c.U ∩ {m | c.sP m ≠ 0}) :=
        c.continuousOn_sP.isOpen_inter_preimage hU isOpen_ne
      have h4 : m ∈ (c.U : Set M) ∩ {m | c.sP m ≠ 0} := ⟨hm, (by linarith : 0 < c.sP m).ne'⟩
      have h5 : MDifferentiableAt I 𝓘(ℝ, ℝ) c.sP m :=
        (hs.contMDiffAt (h3.mem_nhds h4)).mdifferentiableAt (by simp)
      refine ⟨_, h3, h4, φ ∘ fun m => (c.y m, c.sP m), fun x hx => ext_of_mem hx.1, ?_, ?_⟩
      · exact ((MLocallyLipschitzOn.of_contMDiffOn hU (hy.of_le (by simp))).mono
          inter_subset_left).prodMk (.of_contMDiffOn h3 (hs.of_le (by simp)))
          |>.comp hφ.locallyLipschitz
      · exact (hφ.norm_mvfderiv_comp_le (h1.prodMk_space h5)).trans (mul_le_mul_of_nonneg_left
          (norm_mvfderiv_prodMk_le hC h1 h5 (hy' m hm) (hs' m hm (by linarith))) L.coe_nonneg)
  have hd : ∀ m, ‖mvfderiv I (c.ext φ) m‖ ≤ L * C := fun m => by
    obtain ⟨V, hV, hm, ψ, h1, -, h2⟩ := key m
    have h3 : c.ext φ =ᶠ[𝓝 m] ψ := eventually_of_mem (hV.mem_nhds hm) h1
    have h4 : ‖mvfderiv I (c.ext φ) m‖ = ‖mvfderiv I ψ m‖ := by
      have hx := mem_interiorChartAt_source (I := I) m
      have he := isSmoothChart_interiorChartAt (I := I) m
      rw [mvfderiv_eq_fderiv_comp he _ hx, mvfderiv_eq_fderiv_comp he ψ hx]
      have h5 : Tendsto (interiorChartAt I m).symm (𝓝 (interiorChartAt I m m)) (𝓝 m) := by
        simpa [(interiorChartAt I m).left_inv hx] using
          ((interiorChartAt I m).continuousAt_symm ((interiorChartAt I m).map_source hx)).tendsto
      rw [(h3.comp_tendsto h5).fderiv_eq]
    exact h4.trans_le h2
  have hl : MLocallyLipschitzOn I univ (c.ext φ) := mlocallyLipschitzOn_of_locally fun m => by
    obtain ⟨V, hV, hm, ψ, h1, h2, -⟩ := key m
    exact ⟨V, hV, hm, ψ, h1, h2⟩
  refine ⟨⟨hl, ?_⟩, hd⟩
  have hcont : Continuous (c.ext φ) := continuousOn_univ.1 hl.continuousOn
  have hcs : HasCompactSupport (c.ext φ) := hK.of_isClosed_subset (isClosed_tsupport _)
    fun m hm => (tsupport_ext_subset hsupp hK hm).1
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hcont
  exact ⟨max B (L * C), fun m => ⟨(hB m).trans (le_max_left _ _), (hd m).trans (le_max_right _ _)⟩⟩

end LeanBridge.Induction
