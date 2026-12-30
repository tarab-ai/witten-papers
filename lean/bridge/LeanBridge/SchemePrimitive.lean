/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 3.2, part 2: an exact form in `L²` on the union of a covering is the total boundary of a
cochain with bounds in `L²` (`Scheme.exists_total_primitive`), and this gives, with a partition of
unity, a primitive on a shell whose norm is at most `C t` times the norm of the form
(`Scheme.exists_primitive_of_cover`).
-/
import LeanBridge.SchemeCochains
import LeanBridge.Singular

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

open Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {𝒩 : LeanCore.Nerve ι}

namespace Scheme

section

/-! ### Norms -/

section norms

variable {A A' : Set M} {n : ℕ} {u v : Form I M ℂ n}

variable (I) in
/-- The forms in `L²(A)`. -/
noncomputable def l2Forms (A : Set M) (n : ℕ) : Submodule ℂ (Form I M ℂ n) where
  carrier := {u | InL2 A u}
  zero_mem' := .zero
  add_mem' h h' := h.add h'
  smul_mem' c _ h := h.const_smul c

theorem l2Forms_mono (h : A' ⊆ A) (hu : u ∈ l2Forms I A n) : u ∈ l2Forms I A' n :=
  MemLpForm.mono_measure hu (Measure.restrict_mono h le_rfl)

theorem normOn_mono (h : A' ⊆ A) (u : Form I M ℂ n) : normOn A' u ≤ normOn A u :=
  eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

theorem normOn_lt_top (hu : u ∈ l2Forms I A n) : normOn A u < ⊤ :=
  (MemLpForm.memLp_formNorm hu).eLpNorm_lt_top

theorem normOn_add_le (hu : u ∈ l2Forms I A n) (hv : v ∈ l2Forms I A n) :
    normOn A (u + v) ≤ normOn A u + normOn A v := by
  refine le_trans ?_ (eLpNorm_add_le (by norm_num))
  refine eLpNorm_mono_real
    (MemLpForm.memLp_formNorm (add_mem hu hv)).aestronglyMeasurable fun x => ?_
  rw [Real.norm_of_nonneg (formNorm_nonneg _)]
  exact formNorm_add_le _ _

theorem normOn_neg (u : Form I M ℂ n) : normOn A (-u) = normOn A u :=
  congrArg (fun f => eLpNorm f 2 _) (funext fun x => formNorm_neg (u x))

theorem normOn_sub_le (hu : u ∈ l2Forms I A n) (hv : v ∈ l2Forms I A n) :
    normOn A (u - v) ≤ normOn A u + normOn A v := by
  rw [sub_eq_add_neg, ← normOn_neg v]
  exact normOn_add_le hu (neg_mem hv)

theorem normOn_sg_smul (i : 𝒩.S) (u : Form I M ℂ n) : normOn A (sg i • u) = normOn A u := by
  rcases neg_one_pow_eq_or ℤ (𝒩.idx.rk i) with h | h
  · rw [sg, h, one_smul]
  · rw [sg, h, neg_one_smul, normOn_neg]

theorem normOn_sum_le {κ : Type*} (s : Finset κ) {f : κ → Form I M ℂ n}
    (h : ∀ k ∈ s, f k ∈ l2Forms I A n) : normOn A (∑ k ∈ s, f k) ≤ ∑ k ∈ s, normOn A (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Singular.normOn_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have h1 : ∀ k ∈ s, f k ∈ l2Forms I A n := fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (normOn_add_le (h k (Finset.mem_insert_self k s)) (sum_mem h1)).trans
      (add_le_add le_rfl (ih h1))

/-- The norm of `δ a` is at most the sum of the norms of the components of `a`. -/
theorem normOn_cδ_le {U : 𝒩.S → Opens M} (hU : ∀ i j, i ≤ j → U j ≤ U i) {a : 𝒩.S → Form I M ℂ n}
    (h : ∀ i, a i ∈ l2Forms I (U i : Set M) n) (j : 𝒩.S) :
    normOn (U j : Set M) (cδ a j) ≤ ∑ i, normOn (U i : Set M) (a i) := by
  rw [cδ_apply]
  have h1 : ∀ i, LeanCore.eps i.1 j.1 • a i ∈ l2Forms I (U j : Set M) n ∧
      normOn (U j : Set M) (LeanCore.eps i.1 j.1 • a i) ≤ normOn (U i : Set M) (a i) := fun i => by
    by_cases h0 : LeanCore.eps i.1 j.1 = 0
    · rw [h0, zero_smul]
      exact ⟨zero_mem _, (Singular.normOn_zero _).trans_le bot_le⟩
    · have h2 := hU i j (LeanCore.eps_lt h0).le
      refine ⟨zsmul_mem (l2Forms_mono h2 (h i)) _, ?_⟩
      have h3 := LeanCore.abs_eps_le i.1 j.1
      have h4 : LeanCore.eps i.1 j.1 = 1 ∨ LeanCore.eps i.1 j.1 = -1 := by
        rw [abs_le] at h3; omega
      rcases h4 with h4 | h4
      · rw [h4, one_smul]
        exact normOn_mono h2 _
      · rw [h4, neg_one_smul, normOn_neg]
        exact normOn_mono h2 _
  exact (normOn_sum_le _ fun i _ => (h1 i).1).trans (Finset.sum_le_sum fun i _ => (h1 i).2)

end norms

/-! ### The form `β` on the vertices -/

section aug

variable {U : 𝒩.S → Opens M} {A : Opens M} {k : ℕ}

/-- The cochain with the value `β` on all vertices, and `0` on the other simplices. -/
noncomputable def aug (β : Form I M ℂ k) : ∀ n, 𝒩.S → Form I M ℂ n := fun n i =>
  if i.1.card = 1 then (Pi.single k β : ∀ n, Form I M ℂ n) n else 0

theorem aug_mem {β : Form I M ℂ k} {n : ℕ} {S : Submodule ℂ (Form I M ℂ n)}
    (h : ∀ hk : k = n, hk ▸ β ∈ S) (i : 𝒩.S) : aug β n i ∈ S := by
  unfold aug
  split_ifs
  · by_cases hk : k = n
    · subst hk
      rw [Pi.single_eq_same]
      exact h rfl
    · rw [Pi.single_eq_of_ne' hk]
      exact zero_mem _
  · exact zero_mem _

/-- `δ` of a cochain which has the same value on all vertices is zero. -/
theorem cδ_vertices {n : ℕ} (u : Form I M ℂ n) (j : 𝒩.S) :
    cδ (fun i : 𝒩.S => if i.1.card = 1 then u else 0) j = 0 := by
  by_cases hj : j.1.card = 2
  · have h1 : 𝒩.idx.rk j = 1 := by change j.1.card - 1 = 1; omega
    rw [cδ_apply, ← zero_smul ℤ u, ← LeanCore.CollData.sum_eps_edge j h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : LeanCore.eps i.1 j.1 = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [ite_eq_left (by have := LeanCore.eps_card h0; omega)]
  · exact cδ_eq_zero fun i _ hi => ite_eq_right (by omega)

/-- If `β` is exact on a set which contains all the `U i`, then `β` on the vertices is a total
differential. -/
theorem exists_isTot_aug (hA : ∀ i, U i ≤ A) {β : Form I M ℂ k} (hβ : β ∈ exForms I A k) :
    ∃ η, IsTot U η (aug β) := by
  have hloc (n : ℕ) (i : 𝒩.S) : aug β n i ∈ locForms I (U i) n :=
    aug_mem (fun hk => by subst hk; exact locForms_mono (hA i) (exForms_le_clForms hβ).1) i
  cases k with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, hloc, fun i => ?_, fun n i => ?_⟩
    · have h1 : aug β 0 i ∈ nullForms I (U i) 0 :=
        aug_mem (fun _ => nullForms_mono (hA i) (u := β) hβ) i
      have h2 : cδ ((0 : ∀ n, 𝒩.S → Form I M ℂ n) 0) i = 0 := cδ_eq_zero fun _ _ _ => rfl
      rwa [h2, sub_zero]
    · have h1 : aug β (n + 1) i = 0 := by
        unfold aug
        rw [Pi.single_eq_of_ne (Nat.succ_ne_zero n), ite_self]
      have h2 : cδ ((0 : ∀ n, 𝒩.S → Form I M ℂ n) (n + 1)) i = 0 := cδ_eq_zero fun _ _ _ => rfl
      rw [h1, h2, sub_zero, smul_zero]
      exact zero_mem _
  | succ k =>
    obtain ⟨-, η, hη, hη'⟩ := hβ
    refine ⟨aug η, fun n i => aug_mem (fun hk => by subst hk; exact locForms_mono (hA i) hη) i,
      hloc, fun i => ?_, fun n i => ?_⟩
    · have h1 : aug β 0 i = 0 := by
        unfold aug
        rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k).symm, ite_self]
      have h2 : cδ (aug η 0) i = 0 := cδ_vertices _ i
      rw [h1, h2, sub_zero]
      exact zero_mem _
    · rw [show aug η (n + 1) = fun i : 𝒩.S => if i.1.card = 1 then
        (Pi.single k η : ∀ n, Form I M ℂ n) (n + 1) else 0 from rfl, cδ_vertices, sub_zero]
      unfold aug
      split_ifs with hi
      · have h2 : sg i = 1 := by
          rw [sg, show 𝒩.idx.rk i = 0 by change i.1.card - 1 = 0; omega, pow_zero]
        rw [h2, one_smul]
        by_cases hk : k = n
        · subst hk
          rw [Pi.single_eq_same, Pi.single_eq_same]
          exact derivPairs_mono (hA i) hη'
        · rw [Pi.single_eq_of_ne' hk, Pi.single_eq_of_ne' (by omega)]
          exact zero_mem _
      · rw [smul_zero]
        exact zero_mem _

end aug

end

section

/-! ### The construction of a total primitive with bounds -/

variable (U : 𝒩.S → Opens M)

/-- Exact forms in `L²(U i)` have primitives with the bound `T`. -/
def HasBoundedPrimitives (T : ℝ≥0) : Prop :=
  ∀ (i : 𝒩.S) (q : ℕ) (β : Form I M ℂ q), InL2 (U i : Set M) β → IsExactOn (U i : Set M) β →
    HasPrimitive (U i : Set M) (T * normOn (U i : Set M) β) β

/-- If the classes of a cochain `z` of closed forms in `L²` are a boundary, then they are the
boundary of the classes of a cochain `y` in `L²`, with the bound `K`. -/
def HasBoundedCochains (K : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (z : 𝒩.S → Form I M ℂ n), (∀ i, z i ∈ l2Forms I (U i : Set M) n) →
    (∀ i, z i ∈ clForms I (U i) n) →
    (∃ y : 𝒩.S → Form I M ℂ n, (∀ i, y i ∈ clForms I (U i) n) ∧
      ∀ i, z i - cδ y i ∈ exForms I (U i) n) →
    ∃ y : 𝒩.S → Form I M ℂ n, (∀ i, y i ∈ clForms I (U i) n) ∧
      (∀ i, y i ∈ l2Forms I (U i : Set M) n) ∧
      (∀ i, normOn (U i : Set M) (y i) ≤ K * ∑ j, normOn (U j : Set M) (z j)) ∧
      ∀ i, z i - cδ y i ∈ exForms I (U i) n

theorem isExactOn_iff {O : Opens M} : ∀ {n : ℕ} {u : Form I M ℂ n},
    IsExactOn (O : Set M) u ↔ u ∈ exForms I O n
  | 0, _ => ⟨fun h => h.2, fun h => ⟨O.isOpen, h⟩⟩
  | _ + 1, _ => ⟨fun h => h.2, fun h => ⟨O.isOpen, h⟩⟩

variable {U}

theorem IsTot.add {w w' z z' : ∀ n, 𝒩.S → Form I M ℂ n} (h : IsTot U w z) (h' : IsTot U w' z') :
    IsTot U (w + w') (z + z') := by
  have h1 := h.sub (h'.zsmul (-1))
  rwa [neg_one_zsmul, neg_one_zsmul, sub_neg_eq_add, sub_neg_eq_add] at h1

/-- The number of simplices. -/
noncomputable def numS (𝒩 : LeanCore.Nerve ι) : ℝ≥0 := Fintype.card 𝒩.S

/-- The factor of the construction from one Čech degree to the next one. -/
noncomputable def stepC (𝒩 : LeanCore.Nerve ι) (K T : ℝ≥0) : ℝ≥0 :=
  numS 𝒩 * (T * (1 + numS 𝒩 * (K * numS 𝒩)))

/-- The state of the construction in Čech degree `p`: `D w = β - z`, where `w` lives on the
simplices with at most `p` vertices and `z` on those with `p + 1` vertices, with bounds. -/
structure Stage (U : 𝒩.S → Opens M) {k : ℕ} (β : Form I M ℂ k) (K T : ℝ≥0) (B : ℝ≥0∞) (p : ℕ)
    (w z : ∀ n, 𝒩.S → Form I M ℂ n) : Prop where
  tot : IsTot U w (aug β - z)
  z_eq : ∀ n i, i.1.card ≠ p + 1 → z n i = 0
  w_eq : ∀ n i, p < i.1.card → w n i = 0
  z_mem : ∀ n i, z n i ∈ l2Forms I (U i : Set M) n
  w_mem : ∀ n i, w n i ∈ l2Forms I (U i : Set M) n
  z_le : ∀ n i, normOn (U i : Set M) (z n i) ≤ (stepC 𝒩 K T : ℝ≥0∞) ^ p * B
  w_le : ∀ n i, i.1.card < p → normOn (U i : Set M) (w n i) ≤
    (1 + K * numS 𝒩) * ((stepC 𝒩 K T : ℝ≥0∞) ^ i.1.card * B)
  w_le' : ∀ n i, i.1.card = p → normOn (U i : Set M) (w n i) ≤ (stepC 𝒩 K T : ℝ≥0∞) ^ p * B

theorem card_pos (i : 𝒩.S) : 0 < i.1.card := Finset.card_pos.2 (𝒩.ne i.1 i.2)

theorem l2Forms_le_locForms {O : Opens M} {n : ℕ} : l2Forms I (O : Set M) n ≤ locForms I O n :=
  fun _ hu => locMemLpFormOn_restrict_iff.1 (MemLpForm.locMemLpFormOn hu _)

/-- The classes of `z` are a boundary. -/
theorem Stage.exists_cochain (hU : ∀ i j, i ≤ j → U j ≤ U i)
    (s1 : LerayDegenerates (I := I) U hU) {A : Opens M} (hA : ∀ i, U i ≤ A) {k : ℕ}
    {β : Form I M ℂ k} (hβ : β ∈ exForms I A k) {K T : ℝ≥0} {B : ℝ≥0∞} {p : ℕ}
    {w z : ∀ n, 𝒩.S → Form I M ℂ n} (h : Stage U β K T B p w z) :
    ∃ y : ∀ n, 𝒩.S → Form I M ℂ n, (∀ n i, y n i ∈ clForms I (U i) n) ∧
      ∀ n i, z n i - cδ (y n) i ∈ exForms I (U i) n := by
  obtain ⟨η, hη⟩ := exists_isTot_aug hA hβ
  have h1 := hη.sub h.tot
  rw [sub_sub_cancel] at h1
  rcases p with _ | p
  · refine ⟨0, fun _ _ => zero_mem _, fun n i => ?_⟩
    have h2 : z n i = aug β n i - (aug β n i - z n i - cδ (w n) i) := by
      rw [cδ_eq_zero fun j _ _ => h.w_eq n j (card_pos j)]; abel
    have h3 : aug β n i ∈ exForms I (U i) n := aug_mem (fun hk => by
      subst hk; exact LpForm.locExact_mono (U i).isOpen (hA i) _ hβ) i
    rw [show cδ ((0 : ∀ n, 𝒩.S → Form I M ℂ n) n) i = 0 from cδ_eq_zero fun _ _ _ => rfl,
      sub_zero, h2]
    exact sub_mem h3 (h.tot.sub_mem_exForms hU n i)
  · obtain ⟨y, hy, -, hy'⟩ := h1.descent hU s1 h.z_eq p 1 (by omega) le_rfl fun n i hi =>
      absurd hi (by have := card_pos i; omega)
    exact ⟨y, hy, hy'⟩

theorem sum_le_numS_mul {f : 𝒩.S → ℝ≥0∞} {b : ℝ≥0∞} (h : ∀ j, f j ≤ b) :
    ∑ j, f j ≤ numS 𝒩 * b := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq ?_
  rw [nsmul_eq_mul, numS, Finset.card_univ]
  rfl

theorem one_le_numS (i : 𝒩.S) : (1 : ℝ≥0∞) ≤ numS 𝒩 := by
  have : Nonempty 𝒩.S := ⟨i⟩
  have h : (1 : ℝ≥0) ≤ numS 𝒩 := by
    unfold numS
    exact_mod_cast Fintype.card_pos (α := 𝒩.S)
  exact_mod_cast h

/-- **One step of the construction**: `z` is changed by `δ y`, with `y` closed, so that the
components become exact, and then the primitives are added to `w`. -/
theorem Stage.succ (hU : ∀ i j, i ≤ j → U j ≤ U i) (s1 : LerayDegenerates (I := I) U hU) {K T : ℝ≥0}
    (hT : HasBoundedPrimitives (I := I) U T) (hK : HasBoundedCochains (I := I) U K) {A : Opens M}
    (hA : ∀ i, U i ≤ A) {k : ℕ} {β : Form I M ℂ k} (hβ : β ∈ exForms I A k) {B : ℝ≥0∞} (hB : B < ⊤)
    {p : ℕ} {w z : ∀ n, 𝒩.S → Form I M ℂ n} (h : Stage U β K T B p w z) :
    ∃ w' z', Stage U β K T B (p + 1) w' z' := by
  classical
  obtain ⟨y₀, hy₀, hy₀'⟩ := h.exists_cochain hU s1 hA hβ
  have hδ {n : ℕ} {a : 𝒩.S → Form I M ℂ n} (ha : ∀ i, a i ∈ clForms I (U i) n) (j : 𝒩.S) :
      cδ a j ∈ clForms I (U j) n :=
    cδ_mem fun i hi _ => LpForm.locClosed_mono (U j).isOpen (hU i j hi) (ha i)
  have hδ' {n : ℕ} {a : 𝒩.S → Form I M ℂ n} (ha : ∀ i, a i ∈ l2Forms I (U i : Set M) n) (j : 𝒩.S) :
      cδ a j ∈ l2Forms I (U j : Set M) n :=
    cδ_mem fun i hi _ => l2Forms_mono (hU i j hi) (ha i)
  have hz (n : ℕ) (i : 𝒩.S) : z n i ∈ clForms I (U i) n := by
    have h1 := add_mem (exForms_le_clForms (hy₀' n i)) (hδ (hy₀ n) i)
    rwa [sub_add_cancel] at h1
  choose y₁ hy₁ hy₁m hy₁n hy₁e using fun n =>
    hK n (z n) (h.z_mem n) (hz n) ⟨y₀ n, hy₀ n, hy₀' n⟩
  set b : ℝ≥0∞ := (stepC 𝒩 K T : ℝ≥0∞) ^ p * B with hb
  have hb' : b < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hB
  -- the closed forms `y` on the simplices with `p` vertices
  let y : ∀ n, 𝒩.S → Form I M ℂ n := fun n i => if i.1.card = p then y₁ n i else 0
  have hy0 (n : ℕ) (i : 𝒩.S) (hi : i.1.card ≠ p) : y n i = 0 := ite_eq_right hi
  have hyc (n : ℕ) (i : 𝒩.S) : y n i ∈ clForms I (U i) n := by
    simp only [y]
    split_ifs
    exacts [hy₁ n i, zero_mem _]
  have hym (n : ℕ) (i : 𝒩.S) : y n i ∈ l2Forms I (U i : Set M) n := by
    simp only [y]
    split_ifs
    exacts [hy₁m n i, zero_mem _]
  have hyn (n : ℕ) (i : 𝒩.S) : normOn (U i : Set M) (y n i) ≤ K * numS 𝒩 * b := by
    simp only [y]
    split_ifs
    · refine (hy₁n n i).trans ?_
      rw [mul_assoc]
      gcongr
      exact sum_le_numS_mul (h.z_le n)
    · rw [Singular.normOn_zero]
      exact bot_le
  -- `ζ = z - δ y` has exact components
  let ζ : ∀ n, 𝒩.S → Form I M ℂ n := fun n i => z n i - cδ (y n) i
  have hζ0 (n : ℕ) (i : 𝒩.S) (hi : i.1.card ≠ p + 1) : ζ n i = 0 := by
    simp only [ζ, y]
    rw [h.z_eq n i hi, cδ_leading_of_card_ne _ hi, sub_zero]
  have hζe (n : ℕ) (i : 𝒩.S) : ζ n i ∈ exForms I (U i) n := by
    by_cases hi : i.1.card = p + 1
    · simp only [ζ, y]
      rw [cδ_leading_of_card _ hi]
      exact hy₁e n i
    · rw [hζ0 n i hi]
      exact zero_mem _
  have hζm (n : ℕ) (i : 𝒩.S) : ζ n i ∈ l2Forms I (U i : Set M) n :=
    sub_mem (h.z_mem n i) (hδ' (hym n) i)
  have hζn (n : ℕ) (i : 𝒩.S) : normOn (U i : Set M) (ζ n i) ≤
      (1 + numS 𝒩 * (K * numS 𝒩)) * b := by
    refine (normOn_sub_le (h.z_mem n i) (hδ' (hym n) i)).trans ?_
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add (h.z_le n i) ((normOn_cδ_le hU (hym n) i).trans (sum_le_numS_mul (hyn n)))
  -- the primitives
  have hc (n : ℕ) (i : 𝒩.S) : ∃ c, c ∈ l2Forms I (U i : Set M) n ∧
      (c, ζ (n + 1) i) ∈ derivPairs I (U i) n ∧
      normOn (U i : Set M) c ≤ T * ((1 + numS 𝒩 * (K * numS 𝒩)) * b) ∧
      (i.1.card ≠ p + 1 → c = 0) := by
    by_cases hi : i.1.card = p + 1
    · obtain ⟨c, hc, hc'⟩ := hT i (n + 1) (ζ (n + 1) i) (hζm _ i) (isExactOn_iff.2 (hζe _ i))
      have h1 : normOn (U i : Set M) c ≤ T * ((1 + numS 𝒩 * (K * numS 𝒩)) * b) :=
        hc'.trans (by gcongr; exact hζn _ i)
      refine ⟨c, Singular.inL2_of_normOn_lt_top hc (h1.trans_lt ?_), hc, h1, fun h => (h hi).elim⟩
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ?_ hb')
      exact_mod_cast ENNReal.coe_lt_top (r := 1 + numS 𝒩 * (K * numS 𝒩))
    · refine ⟨0, zero_mem _, ?_, (Singular.normOn_zero _).trans_le bot_le, fun _ => rfl⟩
      rw [hζ0 _ i hi]
      exact zero_mem _
  choose c₀ hcm hcd hcn hc0 using hc
  let c : ∀ n, 𝒩.S → Form I M ℂ n := fun n i => sg i • c₀ n i
  have hcm' (n : ℕ) (i : 𝒩.S) : c n i ∈ l2Forms I (U i : Set M) n := zsmul_mem (hcm n i) _
  have hcn' (n : ℕ) (i : 𝒩.S) :
      normOn (U i : Set M) (c n i) ≤ T * ((1 + numS 𝒩 * (K * numS 𝒩)) * b) :=
    (normOn_sg_smul i _).trans_le (hcn n i)
  have hc0' (n : ℕ) (i : 𝒩.S) (hi : i.1.card ≠ p + 1) : c n i = 0 := by
    simp only [c]
    rw [hc0 n i hi, smul_zero]
  let z' : ∀ n, 𝒩.S → Form I M ℂ n := fun n i => -cδ (c n) i
  have hstep : (stepC 𝒩 K T : ℝ≥0∞) ^ (p + 1) * B =
      numS 𝒩 * (T * ((1 + numS 𝒩 * (K * numS 𝒩)) * b)) := by
    rw [hb, stepC, pow_succ]
    push_cast
    ring
  have hz'n (n : ℕ) (i : 𝒩.S) :
      normOn (U i : Set M) (z' n i) ≤ (stepC 𝒩 K T : ℝ≥0∞) ^ (p + 1) * B := by
    rw [normOn_neg, hstep]
    exact (normOn_cδ_le hU (hcm' n) i).trans (sum_le_numS_mul (hcn' n))
  have hyT : IsTot U y fun n i => cδ (y n) i := by
    refine ⟨fun n i => (hyc n i).1, fun n i => (hδ (hyc n) i).1, fun i => ?_, fun n i => ?_⟩
    · rw [sub_self]
      exact zero_mem _
    · rw [sub_self, smul_zero]
      exact (hyc n i).2
  have hcT : IsTot U c (ζ - z') := by
    have h1 (n : ℕ) (i : 𝒩.S) : (ζ - z') n i - cδ (c n) i = ζ n i := by
      simp only [Pi.sub_apply, z', sub_neg_eq_add, add_sub_cancel_right]
    refine ⟨fun n i => l2Forms_le_locForms (hcm' n i), fun n i => l2Forms_le_locForms
      (sub_mem (hζm n i) (neg_mem (hδ' (hcm' n) i))), fun i => ?_, fun n i => ?_⟩
    · rw [h1]
      exact hζe 0 i
    · rw [h1]
      exact zsmul_mem (hcd n i) (sg i)
  refine ⟨w + y + c, z', ?_, fun n i hi => ?_, fun n i hi => ?_, fun n i => ?_, fun n i => ?_, hz'n,
    fun n i hi => ?_, fun n i hi => ?_⟩
  · have h1 := (h.tot.add hyT).add hcT
    rwa [show aug β - z + (fun n i => cδ (y n) i) + (ζ - z') = aug β - z' by
      funext n i
      simp only [Pi.sub_apply, Pi.add_apply, ζ]
      abel] at h1
  · simp only [z']
    rw [cδ_eq_zero fun j _ hj => hc0' n j (by omega), neg_zero]
  · simp only [Pi.add_apply]
    rw [h.w_eq n i (by omega), hy0 n i (by omega), hc0' n i (by omega), add_zero, add_zero]
  · exact neg_mem (hδ' (hcm' n) i)
  · exact add_mem (add_mem (h.w_mem n i) (hym n i)) (hcm' n i)
  · simp only [Pi.add_apply]
    rw [hc0' n i (by omega), add_zero]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | hi
    · rw [hy0 n i hi.ne, add_zero]
      exact h.w_le n i hi
    · rw [hi]
      refine (normOn_add_le (h.w_mem n i) (hym n i)).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add (h.w_le' n i hi) (hyn n i)
  · simp only [Pi.add_apply]
    rw [h.w_eq n i (by omega), hy0 n i (by omega), zero_add, zero_add, hstep]
    refine (hcn' n i).trans ?_
    conv_lhs => rw [← one_mul (_ * _)]
    gcongr
    exact one_le_numS i

/-- **Proposition 3.1 on the covering.** Let `β` be a form in `L²(A)` which is exact on `A`. Then
`β` on the vertices is the total differential of a cochain `w` in `L²`. The component on a
simplex with `c` vertices is bounded by a multiple of `T ^ c ‖β‖`, with a factor which does not
depend on `β`. -/
theorem exists_total_primitive (hU : ∀ i j, i ≤ j → U j ≤ U i)
    (s1 : LerayDegenerates (I := I) U hU) {K T : ℝ≥0}
    (hT : HasBoundedPrimitives (I := I) U T) (hK : HasBoundedCochains (I := I) U K) {A : Opens M}
    (hA : ∀ i, U i ≤ A) {k : ℕ} {β : Form I M ℂ k} (hβ : β ∈ exForms I A k)
    (hβ' : β ∈ l2Forms I (A : Set M) k) :
    ∃ w, IsTot U w (aug β) ∧ (∀ n i, w n i ∈ l2Forms I (U i : Set M) n) ∧
      ∀ n i, normOn (U i : Set M) (w n i) ≤
        (1 + K * numS 𝒩) * ((stepC 𝒩 K T : ℝ≥0∞) ^ i.1.card * normOn (A : Set M) β) := by
  have h (p : ℕ) : ∃ w z, Stage U β K T (normOn (A : Set M) β) p w z := by
    induction p with
    | zero =>
      have h1 (n : ℕ) (i : 𝒩.S) : aug β n i ∈ l2Forms I (U i : Set M) n :=
        aug_mem (fun hk => by subst hk; exact l2Forms_mono (hA i) hβ') i
      refine ⟨0, aug β, ?_, fun n i hi => ite_eq_right hi, fun _ _ _ => rfl, h1,
        fun _ _ => zero_mem _, fun n i => ?_, fun n i hi => (Nat.not_lt_zero _ hi).elim,
        fun n i hi => absurd hi (card_pos i).ne'⟩
      · rw [sub_self]
        exact .sum (∅ : Finset ℕ) (f := fun _ => 0) (by simp)
      · rw [pow_zero, one_mul, aug]
        split_ifs
        · by_cases hk : k = n
          · subst hk
            rw [Pi.single_eq_same]
            exact normOn_mono (hA i) β
          · rw [Pi.single_eq_of_ne' hk, Singular.normOn_zero]
            exact bot_le
        · rw [Singular.normOn_zero]
          exact bot_le
    | succ p ih =>
      obtain ⟨w, z, h⟩ := ih
      exact h.succ hU s1 hT hK hA hβ (normOn_lt_top hβ')
  obtain ⟨w, z, h⟩ := h (Fintype.card ι)
  have h1 (i : 𝒩.S) : i.1.card ≤ Fintype.card ι := Finset.card_le_univ _
  have hz : z = 0 := funext fun n => funext fun i => h.z_eq n i (by have := h1 i; omega)
  refine ⟨w, by simpa only [hz, sub_zero] using h.tot, h.w_mem, fun n i => ?_⟩
  rcases (h1 i).lt_or_eq with hi | hi
  · exact h.w_le n i hi
  · refine (h.w_le' n i hi).trans ?_
    rw [hi, add_mul, one_mul]
    exact le_self_add

end

section

/-! ### Boundaries with bounds -/

/-- A linear map between spaces of finite dimension has preimages with a bound. -/
theorem exists_bounded_preimage {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (L : V →ₗ[ℂ] W) :
    ∃ K : ℝ≥0, ∀ v, ∃ v', L v' = L v ∧ ‖v'‖ ≤ K * ‖L v‖ := by
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  refine ⟨‖LinearMap.toContinuousLinearMap g‖₊, fun v => ⟨g ⟨L v, v, rfl⟩, ?_, ?_⟩⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨L v, v, rfl⟩)
  · exact (LinearMap.toContinuousLinearMap g).le_opNorm ⟨L v, v, rfl⟩

section

variable {𝒮 : Type*} [Fintype 𝒮] (G : 𝒮 → ℕ → 𝒩.S → Type*)
  [∀ S q i, NormedAddCommGroup (G S q i)] [∀ S q i, NormedSpace ℂ (G S q i)]
  (res : ∀ S q (i j : 𝒩.S), i ≤ j → G S q i →ₗ[ℂ] G S q j)

open Classical in
/-- The differential of Čech on the cochains with values in the spaces `G S q i`. -/
noncomputable def cochainD (S : 𝒮) (q : ℕ) : (∀ i, G S q i) →ₗ[ℂ] (∀ j, G S q j) :=
  LinearMap.pi fun j => ∑ i, LeanCore.eps i.1 j.1 •
    if h : i ≤ j then res S q i j h ∘ₗ LinearMap.proj i else 0

variable {G res}

theorem cochainD_apply {U : 𝒩.S → Opens M} {hU : ∀ i j, i ≤ j → U j ≤ U i} {q : ℕ}
    {Φ : ∀ i, DeRhamCohomologyOn I ℂ q ℂ (U i).isOpen ≃ₗ[ℂ] ∀ S, G S q i}
    (hΦ : ∀ i j (hij : i ≤ j) c S,
      Φ j (DeRhamCohomologyOn.restrict (hU i j hij) c) S = res S q i j hij (Φ i c S))
    (x : ∀ i, DeRhamCohomologyOn I ℂ q ℂ (U i).isOpen) (S : 𝒮) (j : 𝒩.S) :
    cochainD G res S q (fun i => Φ i (x i) S) j = Φ j (cechD U hU x j) S := by
  let ψ : DeRhamCohomologyOn I ℂ q ℂ (U j).isOpen →ₗ[ℂ] G S q j :=
    LinearMap.proj S ∘ₗ (Φ j).toLinearMap
  rw [cochainD, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Eq.trans ?_ (map_sum ψ _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (map_zsmul ψ _ _).symm
  rw [LinearMap.smul_apply]
  refine congrArg _ ?_
  split_ifs with h
  · exact (hΦ i j h (x i) S).symm
  · exact (map_zero ψ).symm

variable (G res)

/-- **Boundaries with bounds**, from (S2)(a) and (S2)(c). The constant `K` depends only on the
spaces `G`, their restriction maps, and `C`; it does not depend on `t` and on the covering. The norm
of a class is the *sum* over `S` with the weights `t ^ dS S`: for each `S` the two sides of the
inequality have the same weight. -/
theorem exists_hasBoundedCochains [∀ S q i, FiniteDimensional ℂ (G S q i)] (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ≥0, ∀ (dS : 𝒮 → ℝ) (t : ℝ) (_ : 0 < t) (U : 𝒩.S → Opens M)
      (hU : ∀ i j, i ≤ j → U j ≤ U i)
      (Φ : ∀ q i, DeRhamCohomologyOn I ℂ q ℂ (U i).isOpen ≃ₗ[ℂ] ∀ S, G S q i),
      (∀ q i j (hij : i ≤ j) c S,
        Φ q j (DeRhamCohomologyOn.restrict (hU i j hij) c) S = res S q i j hij (Φ q i c S)) →
      (∀ (i : 𝒩.S) (q : ℕ) (β : Form I M ℂ q)
        (hβ : β ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (U i).isOpen),
        ENNReal.ofReal (∑ S, t ^ dS S * ‖Φ q i (cls _ β hβ) S‖) ≤
          ENNReal.ofReal C * normOn (U i : Set M) β) →
      (∀ (i : 𝒩.S) (q : ℕ) (c : DeRhamCohomologyOn I ℂ q ℂ (U i).isOpen), ∃ (β : Form I M ℂ q)
        (hβ : β ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (U i).isOpen),
        cls _ β hβ = c ∧ InL2 (U i : Set M) β ∧
        normOn (U i : Set M) β ≤ ENNReal.ofReal (C * ∑ S, t ^ dS S * ‖Φ q i c S‖)) →
      HasBoundedCochains (I := I) U K := by
  choose K₀ hK₀ using fun (S : 𝒮) (q : ℕ) => exists_bounded_preimage (cochainD G res S q)
  let K₁ : ℝ≥0 := ∑ q : Fin (finrank ℝ E + 1), ∑ S, K₀ S q
  have hK₁ (S : 𝒮) (q : Fin (finrank ℝ E + 1)) : K₀ S q ≤ K₁ :=
    (Finset.single_le_sum (f := fun S => K₀ S q) (fun _ _ => bot_le) (Finset.mem_univ S)).trans
      (Finset.single_le_sum (f := fun q : Fin (finrank ℝ E + 1) => ∑ S, K₀ S q)
        (fun _ _ => bot_le) (Finset.mem_univ q))
  refine ⟨C.toNNReal * K₁ * C.toNNReal, fun dS t ht U hU Φ s2a s2c s2c' n z hz hzc hy => ?_⟩
  by_cases hn : finrank ℝ E < n
  · refine ⟨0, fun _ => zero_mem _, fun _ => zero_mem _, fun _ => (Singular.normOn_zero _).trans_le
      bot_le, fun i => ?_⟩
    rw [form_eq_zero hn (_ - _)]
    exact zero_mem _
  obtain ⟨y, hyc, hyz⟩ := hy
  have hw (S : 𝒮) : 0 ≤ t ^ dS S := Real.rpow_nonneg ht.le _
  -- the classes of `z` and of `y`
  have h1 (j : 𝒩.S) : cls (U j) (z j) (hzc j) =
      cechD U hU (fun i => cls (U i) (y i) (hyc i)) j := by
    rw [cechD_cls hU hyc j]
    exact cls_eq_of_sub_mem _ _ (hyz j)
  choose y' hy' hy'n using fun S => hK₀ S n fun i => Φ n i (cls (U i) (y i) (hyc i)) S
  have h2 (S : 𝒮) (j : 𝒩.S) : cochainD G res S n (y' S) j = Φ n j (cls (U j) (z j) (hzc j)) S := by
    rw [hy' S, cochainD_apply (s2a n), h1]
  -- the closed forms in the classes `y'`
  choose u huc hucls hum hun using fun i => s2c' i n ((Φ n i).symm fun S => y' S i)
  refine ⟨u, huc, hum, fun i => ?_, fun j => ?_⟩
  · -- the bound for the preimage
    have h3 (S : 𝒮) : ‖y' S i‖ ≤ K₁ * ∑ j, ‖Φ n j (cls (U j) (z j) (hzc j)) S‖ := by
      refine (norm_le_pi_norm (y' S) i).trans ((hy'n S).trans ?_)
      rw [← hy' S]
      refine mul_le_mul (NNReal.coe_le_coe.2 (hK₁ S ⟨n, by omega⟩)) ?_ (norm_nonneg _) K₁.coe_nonneg
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun j => ?_
      rw [h2]
      exact Finset.single_le_sum (f := fun j => ‖Φ n j (cls (U j) (z j) (hzc j)) S‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h4 : C * ∑ S, t ^ dS S * ‖Φ n i ((Φ n i).symm fun S => y' S i) S‖ ≤
        C * K₁ * ∑ j, ∑ S, t ^ dS S * ‖Φ n j (cls (U j) (z j) (hzc j)) S‖ := by
      rw [mul_assoc, Finset.sum_comm, Finset.mul_sum _ _ (K₁ : ℝ)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) hC.le
      rw [LinearEquiv.apply_symm_apply, ← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h3 S) (hw S)
    refine (hun i).trans ((ENNReal.ofReal_le_ofReal h4).trans ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le K₁.coe_nonneg), ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun S _ =>
        mul_nonneg (hw S) (norm_nonneg _), ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [mul_assoc (_ * _), Finset.mul_sum _ _ (C.toNNReal : ℝ≥0∞)]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => s2c j n (z j) (hzc j))
  · have h3 : cls (U j) (z j) (hzc j) = cls (U j) (cδ u j)
        (cδ_mem fun i hi _ => LpForm.locClosed_mono _ (hU i j hi) (huc i)) := by
      rw [← cechD_cls hU huc j]
      refine (Φ n j).injective (funext fun S => ?_)
      rw [← h2, ← cochainD_apply (s2a n)]
      refine congrFun (congrArg _ (funext fun i => ?_)) j
      rw [hucls, LinearEquiv.apply_symm_apply]
    exact sub_mem_exForms_of_cls_eq _ _ h3

end

end

section

/-! ### Gluing -/

section toA

/-- The class of a form in `L²(O)`, as a linear map. -/
noncomputable def tL (O : Opens M) (n : ℕ) : l2Forms I (O : Set M) n →ₗ[ℂ]
    LpForm I ℂ n 2 ((riemannianVolume I M).restrict (O : Set M)) where
  toFun u := MemLpForm.toLp (I := I) (ω := u.1) u.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {O O' : Opens M} {n : ℕ}

theorem coeFn_tL {u : Form I M ℂ n} (hu : u ∈ l2Forms I (O : Set M) n) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M), tL O n ⟨u, hu⟩ x = u x :=
  LpForm.coeFn_toLp (I := I) (ω := u) hu

theorem hasDeriv_tL {u : Form I M ℂ n} {v : Form I M ℂ (n + 1)} (hu : u ∈ l2Forms I (O : Set M) n)
    (hv : v ∈ l2Forms I (O : Set M) (n + 1)) (h : (u, v) ∈ derivPairs I O n) :
    MHasWeakExtDeriv I (O : Set M) (tL O n ⟨u, hu⟩) (tL O (n + 1) ⟨v, hv⟩) :=
  MHasWeakExtDeriv.congr_restrict (ω := u) (η := v) h
    ((coeFn_tL hu).mono fun _ hx => hx.symm) ((coeFn_tL hv).mono fun _ hx => hx.symm)

theorem tL_congr {u v : l2Forms I (O : Set M) n} (h : u.1 - v.1 ∈ nullForms I O n) :
    tL O n u = tL O n v := by
  refine (MemLpForm.toLp_eq_toLp_iff (I := I) (ω := u.1) (η := v.1) u.2 v.2).2 ?_
  exact (ae_restrict_iff' O.isOpen.measurableSet).2
    ((mem_nullForms.1 h).mono fun x hx hxO => sub_eq_zero.1 (hx hxO))

theorem tL_mk_eq_zero {u : Form I M ℂ n} (hu : u ∈ l2Forms I (O : Set M) n) (h : u = 0) :
    tL O n ⟨u, hu⟩ = 0 := by
  subst h
  exact map_zero (tL O n)

/-- A family of forms in `L²(O)` with weak derivatives in `L²(O)`, as an element of `𝒜(O)`. -/
noncomputable def toA (O : Opens M) (u v : ∀ n, Form I M ℂ n)
    (hu : ∀ n, u n ∈ l2Forms I (O : Set M) n) (hv : ∀ n, v n ∈ l2Forms I (O : Set M) n)
    (h : ∀ n, (u n, v (n + 1)) ∈ derivPairs I O n) : aForms I ℂ ℂ O :=
  ⟨WithLp.toLp 2 fun n : Fin (finrank ℝ E + 1) => tL O n ⟨u n, hu n⟩, fun n =>
    mem_domain (hasDeriv_tL (hu n) (hv (n + 1)) (h n))⟩

variable {u v : ∀ n, Form I M ℂ n} {hu : ∀ n, u n ∈ l2Forms I (O : Set M) n}
  {hv : ∀ n, v n ∈ l2Forms I (O : Set M) n} {h : ∀ n, (u n, v (n + 1)) ∈ derivPairs I O n}

theorem toA_apply (n : Fin (finrank ℝ E + 1)) :
    (toA O u v hu hv h).1 n = tL O n ⟨u n, hu n⟩ := rfl

theorem toA_d (k : Fin (finrank ℝ E)) : ((cx I ℂ ℂ O).d (toA O u v hu hv h)).1 k.succ =
    tL O (k + 1) ⟨v (k + 1), hv (k + 1)⟩ :=
  d_succ_eq (hasDeriv_tL (hu k) (hv (k + 1)) (h k))

theorem toA_res (hO : O' ≤ O) (n : Fin (finrank ℝ E + 1)) :
    ((formSheaf I ℂ ℂ).res hO (toA O u v hu hv h)).1 n =
      tL O' n ⟨u n, l2Forms_mono hO (hu n)⟩ := by
  refine LpForm.ext ?_
  filter_upwards [LpForm.coeFn_ofMeasureLE ℂ (Measure.restrict_mono hO le_rfl)
    (tL O n ⟨u n, hu n⟩), coeFn_tL (l2Forms_mono hO (hu n)),
    ae_restrict_mono hO (coeFn_tL (hu n))] with x h1 h2 h3
  exact h1.trans (h3.trans h2.symm)

/-- The component of degree `n`. -/
def prjA (O : Opens M) (n : Fin (finrank ℝ E + 1)) : aForms I ℂ ℂ O →ₗ[ℂ]
    LpForm I ℂ n 2 ((riemannianVolume I M).restrict (O : Set M)) where
  toFun u := u.1 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end toA

variable (C : LeanCore.CoverData (formSheaf (M := M) I ℂ ℂ) 𝒩)

section chain

variable {w z : ∀ n, 𝒩.S → Form I M ℂ n} (hU : ∀ i j, i ≤ j → C.Om j ≤ C.Om i)
  (hw : IsTot C.Om w z) (hwm : ∀ n i, w n i ∈ l2Forms I (C.Om i : Set M) n)
  (hzm : ∀ n i, z n i ∈ l2Forms I (C.Om i : Set M) n)
  (hz0 : ∀ n i, (z n i, 0) ∈ derivPairs I (C.Om i) n)

include hU hwm hzm in
theorem deriv_mem (n : ℕ) (i : 𝒩.S) :
    sg i • (z n i - cδ (w n) i) ∈ l2Forms I (C.Om i : Set M) n :=
  zsmul_mem (sub_mem (hzm n i) (cδ_mem fun k hk _ => l2Forms_mono (hU k i hk) (hwm n k))) _

/-- The cochain `w` with values in the complexes `𝒜`. -/
noncomputable def cochainA (i : 𝒩.S) : aForms I ℂ ℂ (C.Om i) :=
  toA (C.Om i) (fun n => w n i) (fun n => sg i • (z n i - cδ (w n) i)) (fun n => hwm n i)
    (fun n => deriv_mem C hU hwm hzm n i) fun n => hw.succ n i

/-- The cochain `z` of closed forms with values in the complexes `𝒜`. -/
noncomputable def closedA (i : 𝒩.S) : aForms I ℂ ℂ (C.Om i) :=
  toA (C.Om i) (fun n => z n i) 0 (fun n => hzm n i) (fun _ => zero_mem _) fun n => hz0 n i

/-- The equation `D w = z` in the complex of the cochains with values in `𝒜`. -/
theorem dia_D_cochainA :
    C.dia.D (cochainA C hU hw hwm hzm) = closedA C hzm hz0 := by
  classical
  funext i
  refine aForms.ext_iff'.2 fun n => ?_
  have hδ : cδ (w n) i ∈ l2Forms I (C.Om i : Set M) n :=
    cδ_mem fun k hk _ => l2Forms_mono (hU k i hk) (hwm n k)
  have h1 : (∑ j, LeanCore.eps j.1 i.1 • prjA (C.Om i) n
      (C.dia.rr j i (cochainA C hU hw hwm hzm j))) = tL (C.Om i) n ⟨cδ (w n) i, hδ⟩ := by
    let b : 𝒩.S → l2Forms I (C.Om i : Set M) n := fun j =>
      if h : j ≤ i then ⟨w n j, l2Forms_mono (hU j i h) (hwm n j)⟩ else 0
    have h2 : (⟨cδ (w n) i, hδ⟩ : l2Forms I (C.Om i : Set M) n) =
        ∑ j, LeanCore.eps j.1 i.1 • b j := by
      refine Subtype.ext ?_
      refine (cδ_apply (w n) i).trans (Eq.trans ?_ (AddSubmonoidClass.coe_finsetSum _ _).symm)
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : LeanCore.eps j.1 i.1 = 0
      · rw [h0, zero_smul, zero_smul]; rfl
      · have h : j ≤ i := (LeanCore.eps_lt h0).le
        simp [b, h]
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    by_cases h0 : LeanCore.eps j.1 i.1 = 0
    · rw [h0, zero_smul, zero_smul]
    · have h : j < i := LeanCore.eps_lt h0
      rw [LeanCore.Diagram.rr_of_lt _ h]
      simp only [b, dite_eq_left h.le]
      exact congrArg _ (toA_res (C.anti j i h) n)
  have h2 : prjA (C.Om i) n (C.dia.D (cochainA C hU hw hwm hzm) i) =
      sg i • prjA (C.Om i) n ((cx I ℂ ℂ (C.Om i)).d (cochainA C hU hw hwm hzm i)) +
        tL (C.Om i) n ⟨cδ (w n) i, hδ⟩ := by
    rw [LeanCore.Diagram.D_apply, map_add, map_zsmul, map_sum, ← h1]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => map_zsmul _ _ _)
  refine h2.trans ?_
  induction n using Fin.cases with
  | zero =>
    have h3 : prjA (C.Om i) 0 ((cx I ℂ ℂ (C.Om i)).d (cochainA C hU hw hwm hzm i)) = 0 := rfl
    rw [h3, smul_zero, zero_add]
    refine tL_congr ?_
    rw [← neg_sub]
    exact neg_mem (hw.zero i)
  | succ k =>
    have h3 : prjA (C.Om i) k.succ ((cx I ℂ ℂ (C.Om i)).d (cochainA C hU hw hwm hzm i)) =
      tL (C.Om i) (k + 1) ⟨_, deriv_mem C hU hwm hzm (k + 1) i⟩ := toA_d k
    rw [h3, ← map_zsmul]
    refine (map_add (tL (C.Om i) (k + 1)) _ _).symm.trans (congrArg _ (Subtype.ext ?_))
    change sg i • sg i • (z (k + 1) i - cδ (w (k + 1)) i) + cδ (w (k + 1)) i = z (k + 1) i
    rw [sg_smul_sg, sub_add_cancel]

end chain

section vertices

variable {A : Opens M} {k : ℕ} {β : Form I M ℂ k}

theorem single_mem {S : ∀ n, Submodule ℂ (Form I M ℂ n)} (h : β ∈ S k) (n : ℕ) :
    (Pi.single k β : ∀ n, Form I M ℂ n) n ∈ S n := by
  by_cases hk : k = n
  · subst hk
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne' hk]
    exact zero_mem _

theorem single_mem_derivPairs (h : β ∈ clForms I A k) (n : ℕ) :
    ((Pi.single k β : ∀ n, Form I M ℂ n) n, 0) ∈ derivPairs I A n := by
  by_cases hk : k = n
  · subst hk
    rw [Pi.single_eq_same]
    exact h.2
  · rw [Pi.single_eq_of_ne' hk]
    exact zero_mem _

variable (hA : ∀ i, C.Om i ≤ A) (hβ : β ∈ l2Forms I (A : Set M) k) (hβ' : β ∈ clForms I A k)

include hA hβ in
theorem aug_mem_l2Forms (n : ℕ) (i : 𝒩.S) : aug β n i ∈ l2Forms I (C.Om i : Set M) n :=
  aug_mem (fun hk => by subst hk; exact l2Forms_mono (hA i) hβ) i

include hA hβ' in
theorem aug_mem_derivPairs (n : ℕ) (i : 𝒩.S) : (aug β n i, 0) ∈ derivPairs I (C.Om i) n := by
  unfold aug
  split_ifs
  · exact derivPairs_mono (hA i) (single_mem_derivPairs hβ' n)
  · exact zero_mem _

/-- The form `β` as an element of `𝒜(A)`. -/
noncomputable def formA : aForms I ℂ ℂ A :=
  toA A (Pi.single k β) 0 (single_mem (S := fun n => l2Forms I (A : Set M) n) hβ)
    (fun _ => zero_mem _) (single_mem_derivPairs hβ')

/-- Gluing the form `β` on the vertices gives `β`. -/
theorem S_closedA_aug (hY : C.Y ≤ A) :
    C.S (closedA C (aug_mem_l2Forms C hA hβ) (aug_mem_derivPairs C hA hβ')) =
      (formSheaf I ℂ ℂ).res hY (formA hβ hβ') := by
  refine C.S_vertices hY _ _ (fun i hi => ?_) fun i hi B hB hB' => ?_
  · refine aForms.ext_iff'.2 fun n => tL_mk_eq_zero _ (ite_eq_right fun h => hi ?_)
    change i.1.card - 1 = 0
    omega
  · have h1 : i.1.card = 1 := by
      have h2 := card_pos i
      change i.1.card - 1 = 0 at hi
      omega
    refine aForms.ext_iff'.2 fun n => ?_
    refine (toA_res hB n).trans (Eq.trans ?_ (toA_res hB' n).symm)
    exact congrArg _ (Subtype.ext (ite_eq_left h1))

end vertices

/-! ### The norm of the glued form -/

theorem ptNorm_le_sum {O : Opens M} (u : aForms I ℂ ℂ O) (x : M) :
    ptNorm u x ≤ ∑ n : Fin (finrank ℝ E + 1), formNorm ((u.1 n : Form I M ℂ n) x) := by
  have h0 : ∀ n ∈ (Finset.univ : Finset (Fin (finrank ℝ E + 1))),
      0 ≤ formNorm ((u.1 n : Form I M ℂ n) x) := fun _ _ => formNorm_nonneg _
  unfold ptNorm
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg h0, ?_⟩
  rw [sq (∑ n, _), Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum h0 hn) (h0 n hn)

theorem formNorm_le_ptNorm {O : Opens M} (u : aForms I ℂ ℂ O) (x : M)
    (n : Fin (finrank ℝ E + 1)) : formNorm ((u.1 n : Form I M ℂ n) x) ≤ ptNorm u x := by
  unfold ptNorm
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun n : Fin (finrank ℝ E + 1) =>
    formNorm ((u.1 n : Form I M ℂ n) x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ n)

open Classical in
/-- The pointwise bound for the glued form, `LeanCore.CoverData.S_pointwise`, almost everywhere, for
functions `ρ` with `|dρ| ≤ C₁ / t`. -/
theorem ae_ptNorm_S_le {t C₁ : ℝ} (ht : 0 < t) (hC₁ : 0 < C₁)
    (hgrad : ∀ a, ∀ x ∈ C.Y, ‖mvfderiv I (C.ρ a).1 x‖ ≤ C₁ / t) {K : ℕ}
    (hK : ∀ i, 𝒩.idx.rk i ≤ K) (c : ∀ i, aForms I ℂ ℂ (C.Om i)) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ C.Y → ptNorm (C.S c) x ≤
      LeanCore.CoverData.cGlue K 1 C₁ * ∑ i : 𝒩.S, if ∀ a ∈ i.1, x ∈ tsupport (C.ρ a).1 then
        t ^ (-(𝒩.idx.rk i) : ℤ) * ptNorm (c i) x else 0 := by
  refine (ae_exists_filter (riemannianVolume I M) (ptNorm (C.S c))
    fun i => ptNorm (c i)).mono fun x hx hxY => ?_
  obtain ⟨l, hl0, hl1, hl2, hl3, hl4⟩ := hx
  have hs : LeanCore.Comparable (1 : ℝ) fun _ : 𝒩.S => t :=
    ⟨fun _ => ht, fun _ _ _ => (one_mul t).ge, fun _ _ _ => (one_mul t).ge⟩
  have hgrad' : ∀ (a : ι) (h : {a} ∈ 𝒩.simp), ∀ x ∈ C.Y,
      (formSheaf I ℂ ℂ).grad (C.ρ a) x ≤ C₁ / t := fun a h y hy =>
    limsup_le_of_le (isCoboundedUnder_le_of_le (𝓝 y) (x := 0) fun _ => norm_nonneg _)
      (eventually_of_mem (C.Y.isOpen.mem_nhds hy) (hgrad a))
  have h3 := C.S_pointwise hC₁ one_pos hs hK hgrad' hxY (pointNorm I ℂ ℂ hl1 hl2) c
  refine le_mul_sum_of_ofReal (cGlue_nonneg one_pos hC₁ K) (fun i => mul_nonneg
    (zpow_nonneg ht.le _) (ptNorm_nonneg _ x)) ((limsup_ptNorm hl3).symm.trans_le (h3.trans_eq
      (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))))
  by_cases h : ∀ a ∈ i.1, x ∈ tsupport (C.ρ a).1
  · refine (dite_eq_left h).trans ?_
    rw [ite_eq_left h, ENNReal.ofReal_mul (zpow_nonneg ht.le _), ← limsup_ptNorm (hl4 i)]
    rfl
  · rw [ite_eq_right h]
    exact dite_eq_right h

/-- **The glued primitive.** If `β` on the vertices is the total differential of the cochain `w` in
`L²`, then `β` has on `Y` a primitive with the bound `∑ t ^ (-p) ‖w_i‖`. -/
theorem exists_glued_primitive (hU : ∀ i j, i ≤ j → C.Om j ≤ C.Om i) {A : Opens M} (hY : C.Y ≤ A)
    (hA : ∀ i, C.Om i ≤ A) {k : ℕ} {β : Form I M ℂ k} (hβ : β ∈ l2Forms I (A : Set M) k)
    (hβ' : β ∈ exForms I A k) {w : ∀ n, 𝒩.S → Form I M ℂ n} (hw : IsTot C.Om w (aug β))
    (hwm : ∀ n i, w n i ∈ l2Forms I (C.Om i : Set M) n) {t C₁ : ℝ} (ht : 0 < t) (hC₁ : 0 < C₁)
    (hgrad : ∀ a, ∀ x ∈ C.Y, ‖mvfderiv I (C.ρ a).1 x‖ ≤ C₁ / t) {K : ℕ}
    (hK : ∀ i, 𝒩.idx.rk i ≤ K) :
    HasPrimitive (C.Y : Set M) (∑ i : 𝒩.S, ∑ n : Fin (finrank ℝ E + 1),
      ENNReal.ofReal (LeanCore.CoverData.cGlue K 1 C₁ * t ^ (-(𝒩.idx.rk i) : ℤ)) *
        normOn (C.Om i : Set M) (w n i)) β := by
  classical
  cases k with
  | zero => exact nullForms_mono hY hβ'
  | succ k =>
  by_cases hk : finrank ℝ E < k + 1
  · refine ⟨0, ?_, (Singular.normOn_zero _).trans_le bot_le⟩
    rw [form_eq_zero hk β]
    exact MHasWeakExtDeriv.zero C.Y.isOpen
  let k' : Fin (finrank ℝ E) := ⟨k, by omega⟩
  have hβc := exForms_le_clForms hβ'
  let c := cochainA C hU hw hwm (aug_mem_l2Forms C hA hβ)
  have h1 : (cx I ℂ ℂ C.Y).d (C.S c) = (formSheaf I ℂ ℂ).res hY (formA hβ hβc) := by
    refine (C.S_chain c).trans ?_
    rw [← S_closedA_aug C hA hβ hβc hY]
    exact congrArg C.S (dia_D_cochainA C hU hw hwm _ (aug_mem_derivPairs C hA hβc))
  refine ⟨(C.S c).1 k'.castSucc, ?_, ?_⟩
  · refine (hasDeriv (C.S c) k').congr_restrict (.of_forall fun _ => rfl) ?_
    have h2 : ((cx I ℂ ℂ C.Y).d (C.S c)).1 k'.succ = tL C.Y (k + 1)
        ⟨(Pi.single (k + 1) β : ∀ n, Form I M ℂ n) (k + 1), _⟩ :=
      (aForms.ext_iff'.1 h1 k'.succ).trans (toA_res hY k'.succ)
    rw [h2]
    refine (coeFn_tL _).mono fun x hx => hx.trans ?_
    rw [Pi.single_eq_same]
  · let κ : 𝒩.S → ℝ := fun i => LeanCore.CoverData.cGlue K 1 C₁ * t ^ (-(𝒩.idx.rk i) : ℤ)
    have hκ (i : 𝒩.S) : 0 ≤ κ i := mul_nonneg (cGlue_nonneg one_pos hC₁ K) (zpow_nonneg ht.le _)
    let f : 𝒩.S → Fin (finrank ℝ E + 1) → M → ℝ := fun i n =>
      κ i • (C.Om i : Set M).indicator fun x => formNorm (w n i x)
    have hf (i : 𝒩.S) (n : Fin (finrank ℝ E + 1)) (x : M) : 0 ≤ f i n x :=
      mul_nonneg (hκ i) (indicator_nonneg (fun _ _ => formNorm_nonneg _) x)
    have h2 : ∀ᵐ x ∂riemannianVolume I M, ∀ i : 𝒩.S, x ∈ C.Om i →
        ptNorm (c i) x ≤ ∑ n : Fin (finrank ℝ E + 1), formNorm (w n i x) := by
      refine ae_all_iff.2 fun i => ?_
      have h3 : ∀ᵐ x ∂(riemannianVolume I M).restrict (C.Om i : Set M),
          ∀ n : Fin (finrank ℝ E + 1), ((c i).1 n : Form I M ℂ n) x = w n i x :=
        ae_all_iff.2 fun n => coeFn_tL (hwm n i)
      refine ((ae_restrict_iff' (C.Om i).isOpen.measurableSet).1 h3).mono fun x hx hxi => ?_
      refine (ptNorm_le_sum (c i) x).trans_eq (Finset.sum_congr rfl fun n _ => ?_)
      rw [hx hxi n]
    have h3 : ∀ᵐ x ∂(riemannianVolume I M).restrict (C.Y : Set M),
        ‖formNorm (((C.S c).1 k'.castSucc : Form I M ℂ k) x)‖ ≤ (∑ i, ∑ n, f i n) x := by
      rw [ae_restrict_iff' C.Y.isOpen.measurableSet]
      filter_upwards [ae_ptNorm_S_le C ht hC₁ hgrad hK c, h2] with x hx hx' hxY
      rw [Real.norm_of_nonneg (formNorm_nonneg _), Finset.sum_apply]
      refine (formNorm_le_ptNorm (C.S c) x k'.castSucc).trans ((hx hxY).trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_apply]
      split_ifs with h
      · have hxi : x ∈ C.Om i := C.supp_sub i x hxY h
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hx' i hxi) (hκ i)).trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        exact congrArg (κ i * ·)
          (indicator_of_mem (s := (C.Om i : Set M)) hxi fun x => formNorm (w n i x)).symm
      · rw [mul_zero]
        exact Finset.sum_nonneg fun n _ => hf i n x
    refine (eLpNorm_mono_ae_real
      ((C.S c).1 k'.castSucc).memLpForm.memLp_formNorm.aestronglyMeasurable h3).trans ?_
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (hκ i),
      eLpNorm_indicator_eq_eLpNorm_restrict (C.Om i).isOpen.measurableSet.nullMeasurableSet]
    exact mul_le_mul' le_rfl (eLpNorm_mono_measure _
      (Measure.restrict_mono le_rfl Measure.restrict_le_self))

end

section

/-! ### The estimate on a shell for one covering -/

/-- The constant of `exists_primitive_of_cover`. -/
noncomputable def glueC (d : ℕ) (𝒩 : LeanCore.Nerve ι) (K C₀ : ℝ≥0) (C₁ : ℝ) : ℝ :=
  ∑ i : 𝒩.S, ∑ _n : Fin (d + 1), LeanCore.CoverData.cGlue (Fintype.card ι) 1 C₁ *
    ((1 + K * numS 𝒩) * (stepC 𝒩 K C₀) ^ i.1.card)

theorem stepC_mul (K C₀ t : ℝ≥0) : stepC 𝒩 K (C₀ * t) = stepC 𝒩 K C₀ * t := by
  unfold stepC
  ring

theorem HasPrimitive.mono_bound {U : Set M} {B B' : ℝ≥0∞} (hB : B ≤ B') :
    ∀ {n : ℕ} {θ : Form I M ℂ n}, HasPrimitive U B θ → HasPrimitive U B' θ
  | 0, _, h => h
  | _ + 1, _, ⟨e, h1, h2⟩ => ⟨e, h1, h2.trans hB⟩

/-- **An exact form in `L²(A)` has a primitive on `Y` whose norm is at most `C t` times the norm
of the form**, if the spectral sequence of the covering degenerates and the constants of the
covering are those of the scale `t`. -/
theorem exists_primitive_of_cover (C : LeanCore.CoverData (formSheaf (M := M) I ℂ ℂ) 𝒩)
    (hU : ∀ i j, i ≤ j → C.Om j ≤ C.Om i) (s1 : LerayDegenerates (I := I) C.Om hU) {K C₀ t : ℝ≥0}
    (ht : 0 < t) (hT : HasBoundedPrimitives (I := I) C.Om (C₀ * t))
    (hK : HasBoundedCochains (I := I) C.Om K) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hgrad : ∀ a, ∀ x ∈ C.Y, ‖mvfderiv I (C.ρ a).1 x‖ ≤ C₁ / t) {A : Opens M} (hY : C.Y ≤ A)
    (hA : ∀ i, C.Om i ≤ A) {k : ℕ} {β : Form I M ℂ k} (hβ : β ∈ exForms I A k)
    (hβ' : β ∈ l2Forms I (A : Set M) k) :
    HasPrimitive (C.Y : Set M) (ENNReal.ofReal (glueC (finrank ℝ E) 𝒩 K C₀ C₁ * t) *
      normOn (A : Set M) β) β := by
  obtain ⟨w, h1, h2, h3⟩ := exists_total_primitive hU s1 hT hK hA hβ hβ'
  have hc := cGlue_nonneg one_pos hC₁ (Fintype.card ι)
  have ht' : (0 : ℝ) < t := ht
  refine HasPrimitive.mono_bound ?_ (exists_glued_primitive C hU hY hA hβ' hβ h1 h2 ht' hC₁ hgrad
    (K := Fintype.card ι) fun i => (Nat.sub_le _ _).trans (Finset.card_le_univ _))
  have h4 (i : 𝒩.S) (n : Fin (finrank ℝ E + 1)) :
      ENNReal.ofReal (LeanCore.CoverData.cGlue (Fintype.card ι) 1 C₁ *
          (t : ℝ) ^ (-(𝒩.idx.rk i) : ℤ)) * normOn (C.Om i : Set M) (w n i) ≤
        ENNReal.ofReal (LeanCore.CoverData.cGlue (Fintype.card ι) 1 C₁ *
          ((1 + K * numS 𝒩) * (stepC 𝒩 K C₀) ^ i.1.card) * t) * normOn (A : Set M) β := by
    refine (mul_le_mul_right (h3 n i) _).trans_eq ?_
    have h5 : (1 + K * numS 𝒩 : ℝ≥0∞) * ((stepC 𝒩 K (C₀ * t) : ℝ≥0∞) ^ i.1.card) =
        ENNReal.ofReal ((1 + K * numS 𝒩) * (stepC 𝒩 K C₀ * t) ^ i.1.card) := by
      rw [stepC_mul, ← ENNReal.ofReal_coe_nnreal (p := stepC 𝒩 K C₀ * t),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal (p := K),
        ← ENNReal.ofReal_coe_nnreal (p := numS 𝒩), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      rfl
    rw [← mul_assoc (1 + K * numS 𝒩 : ℝ≥0∞), h5, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hc (by positivity))]
    congr 2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos i).ne'
    have h6 : (𝒩.idx.rk i : ℤ) = m := by
      change ((i.1.card - 1 : ℕ) : ℤ) = m
      omega
    rw [h6, hm, zpow_neg, zpow_natCast, mul_pow, pow_succ (t : ℝ)]
    field_simp
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun n _ => h4 i n).trans_eq ?_
  have h7 (i : 𝒩.S) : 0 ≤ LeanCore.CoverData.cGlue (Fintype.card ι) 1 C₁ *
      ((1 + K * numS 𝒩) * (stepC 𝒩 K C₀) ^ i.1.card) * t :=
    mul_nonneg (mul_nonneg hc (by positivity)) t.2
  simp_rw [← Finset.sum_mul]
  refine congrArg (· * _) (Eq.symm ?_)
  rw [glueC, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun n _ => h7 i]
  · rw [Finset.sum_mul]
    exact Finset.sum_nonneg fun n _ => h7 i

end

end Scheme

end LeanBridge
